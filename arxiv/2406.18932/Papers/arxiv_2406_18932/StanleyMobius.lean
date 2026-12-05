module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2406_18932.RLabeling

import Mathlib.Algebra.BigOperators.Fin

/-!
# Stanley's $(-1)^d \mu(u, v) = \#\mathcal{D}(u, v)$ Theorem

This module proves Stanley's Möbius theorem (`MR0354473`) for finite `ℕ`-graded posets equipped
with an $R$-labeling: on every interval `[u, v]` (`u ≤ v`), the signed Möbius value
`(-1)^(grade ℕ v - grade ℕ u) * posetMu u v` equals the number of strictly decreasing interval
maximal chains from `u` to `v`.

## Main declarations

- `Papers.«arxiv-2406.18932».neg_one_pow_mul_posetMu_eq_card_isStrictlyDec`: signed Möbius count
  via `Finset.filter`.
- `Papers.«arxiv-2406.18932».neg_one_pow_mul_posetMu_eq_ncard_isStrictlyDec`: classical
  `Set.ncard` form without `Fintype` or `DecidablePred` binders.
- `Papers.«arxiv-2406.18932».posetMu_eq_neg_one_pow_mul_card_isStrictlyDec`: unwrapped formula
  `posetMu u v = (-1)^d * #{c | c.IsStrictlyDec lam}`.

## Source correspondence

In `24-06_Stu.tex`:

- Lines 193--194, 267, 327 (Möbius function and $R$-labelings, underlying Theorem 2.4 via
  `\cite{poincareextended}` and Stanley `\cite{MR0354473}`):
  `neg_one_pow_mul_posetMu_eq_card_isStrictlyDec`,
  `neg_one_pow_mul_posetMu_eq_ncard_isStrictlyDec`,
  `posetMu_eq_neg_one_pow_mul_card_isStrictlyDec`.

-/

public section

open Finset

namespace Papers.arxiv_2406_18932

/-! ### 1. Stanley's $(-1)^d \mu(u, v) = \#\mathcal{D}(u, v)$ Theorem -/

section StanleyMobius

section Helpers

private lemma edgeLabel_eq_of_eq {P : Type*} [PartialOrder P] (lam : EdgeLabeling P)
    {u₁ u₂ v₁ v₂ : P} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : u₁ ⋖ v₁) (h₂ : u₂ ⋖ v₂) :
    lam h₁ = lam h₂ := by
  subst hu hv; rfl

variable {P : Type*} [PartialOrder P] [GradeOrder ℕ P]

private lemma eq_of_le_of_grade_eq {x y : P} (hxy : x ≤ y) (hg : grade ℕ x = grade ℕ y) :
    x = y :=
  hxy.eq_or_lt.elim id fun hlt ↦ absurd hg (grade_strictMono hlt).ne

private def spliceChain {u x v : P} (hux : u ≤ x) (hxv : x ≤ v)
    (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v) :
    IntervalMaxChain P u v :=
  have hgu : grade ℕ u ≤ grade ℕ x := grade_mono (𝕆 := ℕ) hux
  have hgv : grade ℕ x ≤ grade ℕ v := grade_mono (𝕆 := ℕ) hxv
  ⟨fun i ↦ if hi : i.1 ≤ grade ℕ x - grade ℕ u then c₁.1 ⟨i.1, Nat.lt_succ_of_le hi⟩
    else c₂.1 ⟨i.1 - (grade ℕ x - grade ℕ u), by omega⟩,
   by simp,
   by
     dsimp only
     split_ifs with hdk
     · have hxv_eq : x = v := eq_of_le_of_grade_eq hxv (by omega)
       have h1 : (⟨grade ℕ v - grade ℕ u, Nat.lt_succ_of_le hdk⟩ :
           Fin (grade ℕ x - grade ℕ u + 1)) = ⟨grade ℕ x - grade ℕ u, Nat.lt_succ_self _⟩ :=
         Fin.ext (by dsimp only; omega)
       exact (congrArg c₁.1 h1).trans (c₁.apply_last.trans hxv_eq)
     · have h2 : (⟨grade ℕ v - grade ℕ u - (grade ℕ x - grade ℕ u), by omega⟩ :
           Fin (grade ℕ v - grade ℕ x + 1)) = ⟨grade ℕ v - grade ℕ x, Nat.lt_succ_self _⟩ :=
         Fin.ext (by dsimp only; omega)
       exact (congrArg c₂.1 h2).trans c₂.apply_last,
   fun i ↦ by
     rcases i with ⟨m, hm⟩
     dsimp only [Fin.castSucc_mk, Fin.succ_mk]
     split_ifs with h1 h2 h3
     · exact c₁.covBy ⟨m, by omega⟩
     · have h1e : (⟨m, Nat.lt_succ_of_le h1⟩ : Fin (grade ℕ x - grade ℕ u + 1)) =
           ⟨grade ℕ x - grade ℕ u, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
       have h2e : (⟨m + 1 - (grade ℕ x - grade ℕ u), by omega⟩ :
           Fin (grade ℕ v - grade ℕ x + 1)) = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
       have hcov := c₂.covBy ⟨0, by omega⟩
       rw [congrArg c₁.1 h1e, c₁.apply_last, congrArg c₂.1 h2e]
       simpa [c₂.apply_zero] using hcov
     · exfalso; omega
     · have hcov := c₂.covBy ⟨m - (grade ℕ x - grade ℕ u), by omega⟩
       have h1e : (⟨m + 1 - (grade ℕ x - grade ℕ u), by omega⟩ :
           Fin (grade ℕ v - grade ℕ x + 1)) = ⟨m - (grade ℕ x - grade ℕ u) + 1, by omega⟩ :=
         Fin.ext (by dsimp only; omega)
       simpa [Fin.castSucc_mk, Fin.succ_mk, congrArg c₂.1 h1e] using hcov⟩

private lemma spliceChain_apply_le {u x v : P} (hux : u ≤ x) (hxv : x ≤ v)
    (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v)
    (i : Fin (grade ℕ v - grade ℕ u + 1)) (hi : i.1 ≤ grade ℕ x - grade ℕ u) :
    (spliceChain hux hxv c₁ c₂).1 i = c₁.1 ⟨i.1, Nat.lt_succ_of_le hi⟩ :=
  dite_eq_left hi

private lemma spliceChain_apply_ge {u x v : P} (hux : u ≤ x) (hxv : x ≤ v)
    (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v)
    (i : Fin (grade ℕ v - grade ℕ u + 1)) (hi : grade ℕ x - grade ℕ u ≤ i.1)
    (hbd : i.1 - (grade ℕ x - grade ℕ u) < grade ℕ v - grade ℕ x + 1) :
    (spliceChain hux hxv c₁ c₂).1 i = c₂.1 ⟨i.1 - (grade ℕ x - grade ℕ u), hbd⟩ := by
  dsimp only [spliceChain]
  split_ifs with hle
  · have h1 : (⟨i.1, Nat.lt_succ_of_le hle⟩ : Fin (grade ℕ x - grade ℕ u + 1)) =
        ⟨grade ℕ x - grade ℕ u, Nat.lt_succ_self _⟩ := Fin.ext (le_antisymm hle hi)
    have h2 : (⟨i.1 - (grade ℕ x - grade ℕ u), hbd⟩ : Fin (grade ℕ v - grade ℕ x + 1)) = 0 :=
      Fin.ext (Nat.sub_eq_zero_of_le hle)
    rw [congrArg c₁.1 h1, congrArg c₂.1 h2, c₁.apply_last, c₂.apply_zero]
  · rfl

private lemma spliceChain_edgeLabel_lt {u x v : P} (hux : u ≤ x) (hxv : x ≤ v)
    (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v) (lam : EdgeLabeling P)
    {j : ℕ} (hj : j < grade ℕ x - grade ℕ u) (hjv : j < grade ℕ v - grade ℕ u) :
    (spliceChain hux hxv c₁ c₂).edgeLabel lam ⟨j, hjv⟩ = c₁.edgeLabel lam ⟨j, hj⟩ := by
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def]
  exact edgeLabel_eq_of_eq lam
    (spliceChain_apply_le hux hxv c₁ c₂ ⟨j, Nat.lt_succ_of_lt hjv⟩ hj.le)
    (spliceChain_apply_le hux hxv c₁ c₂ ⟨j + 1, Nat.succ_lt_succ hjv⟩ hj) _ _

private lemma spliceChain_edgeLabel_ge {u x v : P} (hux : u ≤ x) (hxv : x ≤ v)
    (c₁ : IntervalMaxChain P u x) (c₂ : IntervalMaxChain P x v) (lam : EdgeLabeling P)
    {j : ℕ} (hj : grade ℕ x - grade ℕ u ≤ j) (hjv : j < grade ℕ v - grade ℕ u)
    (hjm : j - (grade ℕ x - grade ℕ u) < grade ℕ v - grade ℕ x) :
    (spliceChain hux hxv c₁ c₂).edgeLabel lam ⟨j, hjv⟩ =
      c₂.edgeLabel lam ⟨j - (grade ℕ x - grade ℕ u), hjm⟩ := by
  have hgu : grade ℕ u ≤ grade ℕ x := grade_mono (𝕆 := ℕ) hux
  have hgv : grade ℕ x ≤ grade ℕ v := grade_mono (𝕆 := ℕ) hxv
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def]
  have h1 := spliceChain_apply_ge hux hxv c₁ c₂ ⟨j, Nat.lt_succ_of_lt hjv⟩ hj
    (Nat.lt_succ_of_lt hjm)
  have h2 := spliceChain_apply_ge hux hxv c₁ c₂ ⟨j + 1, Nat.succ_lt_succ hjv⟩
    (hj.trans (Nat.le_succ j)) (by omega)
  have hidx : (⟨j + 1 - (grade ℕ x - grade ℕ u), by omega⟩ :
      Fin (grade ℕ v - grade ℕ x + 1)) = ⟨j - (grade ℕ x - grade ℕ u) + 1, Nat.succ_lt_succ hjm⟩ :=
    Fin.ext (by dsimp only; omega)
  exact edgeLabel_eq_of_eq lam h1 (h2.trans (congrArg c₂.1 hidx)) _ _

private def prefixChain {u v : P} (c : IntervalMaxChain P u v)
    (k : Fin (grade ℕ v - grade ℕ u + 1)) : IntervalMaxChain P u (c.1 k) :=
  have hk : grade ℕ (c.1 k) - grade ℕ u = k.1 := by rw [c.grade_apply]; omega
  ⟨fun i ↦ c.1 ⟨i.1, by omega⟩,
   by simp,
   congrArg c.1 (Fin.ext hk),
   fun i ↦ c.covBy ⟨i.1, by omega⟩⟩

private lemma prefixChain_edgeLabel {u v : P} (c : IntervalMaxChain P u v)
    (k : Fin (grade ℕ v - grade ℕ u + 1)) (lam : EdgeLabeling P)
    (i : Fin (grade ℕ (c.1 k) - grade ℕ u)) :
    (prefixChain c k).edgeLabel lam i =
      c.edgeLabel lam ⟨i.1, by have := c.grade_apply k; omega⟩ := by
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def]
  rfl

private def suffixChain {u v : P} (c : IntervalMaxChain P u v)
    (k : Fin (grade ℕ v - grade ℕ u + 1)) : IntervalMaxChain P (c.1 k) v :=
  have hgv : grade ℕ u ≤ grade ℕ v := grade_mono (𝕆 := ℕ) c.le
  have hgc := c.grade_apply k
  ⟨fun i ↦ c.1 ⟨k.1 + i.1, by omega⟩,
   congrArg c.1 (Fin.ext (Nat.add_zero k.1)),
   (congrArg c.1 (Fin.ext (by dsimp only; omega))).trans c.apply_last,
   fun i ↦ by
     have hcov := c.covBy ⟨k.1 + i.1, by omega⟩
     have hidx : (⟨k.1 + (i.1 + 1), by omega⟩ : Fin (grade ℕ v - grade ℕ u + 1)) =
         ⟨k.1 + i.1 + 1, by omega⟩ := Fin.ext (Nat.add_assoc k.1 i.1 1).symm
     simpa [Fin.castSucc_mk, Fin.succ_mk, congrArg c.1 hidx] using hcov⟩

private lemma suffixChain_edgeLabel {u v : P} (c : IntervalMaxChain P u v)
    (k : Fin (grade ℕ v - grade ℕ u + 1)) (lam : EdgeLabeling P)
    (i : Fin (grade ℕ v - grade ℕ (c.1 k))) :
    (suffixChain c k).edgeLabel lam i =
      c.edgeLabel lam ⟨k.1 + i.1, by
        have := c.grade_apply k; have := grade_mono (𝕆 := ℕ) c.le; omega⟩ := by
  have hgv : grade ℕ u ≤ grade ℕ v := grade_mono (𝕆 := ℕ) c.le
  have hgc := c.grade_apply k
  rw [IntervalMaxChain.edgeLabel_def, IntervalMaxChain.edgeLabel_def]
  have hidx : (⟨k.1 + (i.1 + 1), by omega⟩ : Fin (grade ℕ v - grade ℕ u + 1)) =
      ⟨k.1 + i.1 + 1, by omega⟩ := Fin.ext (Nat.add_assoc k.1 i.1 1).symm
  exact edgeLabel_eq_of_eq lam rfl (congrArg c.1 hidx) _ _

private lemma splice_prefix_suffix {u v : P} (c : IntervalMaxChain P u v)
    (k : Fin (grade ℕ v - grade ℕ u + 1)) :
    spliceChain (c.mem_Icc k).1 (c.mem_Icc k).2 (prefixChain c k) (suffixChain c k) = c := by
  ext i
  rcases i with ⟨i, hi⟩
  have hk : grade ℕ (c.1 k) - grade ℕ u = k.1 := by rw [c.grade_apply]; omega
  by_cases hik : i ≤ k.1
  · exact spliceChain_apply_le _ _ _ _ ⟨i, hi⟩ (hk ▸ hik)
  · have hgv : grade ℕ u ≤ grade ℕ v := grade_mono (𝕆 := ℕ) c.le
    have hbd : i - (grade ℕ (c.1 k) - grade ℕ u) < grade ℕ v - grade ℕ (c.1 k) + 1 := by
      have := c.grade_apply k; omega
    have h := spliceChain_apply_ge (c.mem_Icc k).1 (c.mem_Icc k).2
      (prefixChain c k) (suffixChain c k) ⟨i, hi⟩ (by dsimp only; omega) hbd
    exact h.trans (congrArg c.1 (Fin.ext (by dsimp only; omega)))

private def SplitPair {u v : P} (lam : EdgeLabeling P) (F : IntervalMaxChain P u v)
    (k : Fin (grade ℕ v - grade ℕ u + 1)) : Prop :=
  (∀ (i : ℕ), i + 1 < k.1 → ∀ (hi2 : i + 1 < grade ℕ v - grade ℕ u),
    F.edgeLabel lam ⟨i + 1, hi2⟩ < F.edgeLabel lam ⟨i, Nat.lt_of_succ_lt hi2⟩) ∧
  (∀ (i : ℕ), k.1 ≤ i → ∀ (hi2 : i + 1 < grade ℕ v - grade ℕ u),
    F.edgeLabel lam ⟨i, Nat.lt_of_succ_lt hi2⟩ ≤ F.edgeLabel lam ⟨i + 1, hi2⟩)

private lemma splitPair_prefix_strictlyDec {u v : P} {lam : EdgeLabeling P}
    {F : IntervalMaxChain P u v} {k : Fin (grade ℕ v - grade ℕ u + 1)}
    (hs : SplitPair lam F k) : (prefixChain F k).IsStrictlyDec lam := by
  rw [IntervalMaxChain.isStrictlyDec_iff_adj]
  rintro ⟨i, hi⟩
  have hk : grade ℕ (F.1 k) - grade ℕ u = k.1 := by rw [F.grade_apply]; omega
  have h1 := prefixChain_edgeLabel F k lam ⟨i + 1, Nat.add_lt_of_lt_sub hi⟩
  have h2 := prefixChain_edgeLabel F k lam ⟨i, Nat.lt_of_lt_pred hi⟩
  exact h1 ▸ h2 ▸ hs.1 i (by omega) (by omega)

private lemma splitPair_suffix_weaklyInc {u v : P} {lam : EdgeLabeling P}
    {F : IntervalMaxChain P u v} {k : Fin (grade ℕ v - grade ℕ u + 1)}
    (hs : SplitPair lam F k) : (suffixChain F k).IsWeaklyInc lam := by
  rw [IntervalMaxChain.isWeaklyInc_iff_adj]
  rintro ⟨i, hi⟩
  have hgv : grade ℕ u ≤ grade ℕ v := grade_mono (𝕆 := ℕ) F.le
  have hk : grade ℕ v - grade ℕ (F.1 k) = grade ℕ v - grade ℕ u - k.1 := by
    have := F.grade_apply k; omega
  have h1 := suffixChain_edgeLabel F k lam ⟨i, Nat.lt_of_lt_pred hi⟩
  have h2 := suffixChain_edgeLabel F k lam ⟨i + 1, Nat.add_lt_of_lt_sub hi⟩
  have hidx : (⟨k.1 + (i + 1), by omega⟩ : Fin (grade ℕ v - grade ℕ u)) =
      ⟨k.1 + i + 1, by omega⟩ := Fin.ext (Nat.add_assoc k.1 i 1).symm
  rw [h1, h2, congrArg (F.edgeLabel lam) hidx]
  exact hs.2 (k.1 + i) (Nat.le_add_right _ _) (by omega)

private lemma splitPair_splice {u x v : P} {lam : EdgeLabeling P} (hux : u ≤ x) (hxv : x ≤ v)
    {c₁ : IntervalMaxChain P u x} {c₂ : IntervalMaxChain P x v}
    (hc₁ : c₁.IsStrictlyDec lam) (hc₂ : c₂.IsWeaklyInc lam) :
    SplitPair lam (spliceChain hux hxv c₁ c₂)
      ⟨grade ℕ x - grade ℕ u, by
        have := grade_mono (𝕆 := ℕ) hux; have := grade_mono (𝕆 := ℕ) hxv; omega⟩ := by
  rw [IntervalMaxChain.isStrictlyDec_iff_adj] at hc₁
  rw [IntervalMaxChain.isWeaklyInc_iff_adj] at hc₂
  have hgu : grade ℕ u ≤ grade ℕ x := grade_mono (𝕆 := ℕ) hux
  have hgv : grade ℕ x ≤ grade ℕ v := grade_mono (𝕆 := ℕ) hxv
  refine ⟨fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
  · dsimp only at hi1
    rw [spliceChain_edgeLabel_lt hux hxv c₁ c₂ lam hi1 hi2,
      spliceChain_edgeLabel_lt hux hxv c₁ c₂ lam (by omega) (Nat.lt_of_succ_lt hi2)]
    exact hc₁ ⟨i, Nat.lt_sub_of_add_lt hi1⟩
  · dsimp only at hi1
    have hm : i - (grade ℕ x - grade ℕ u) < grade ℕ v - grade ℕ x - 1 := by omega
    rw [spliceChain_edgeLabel_ge hux hxv c₁ c₂ lam hi1 (Nat.lt_of_succ_lt hi2) (by omega),
      spliceChain_edgeLabel_ge hux hxv c₁ c₂ lam (by omega) hi2 (by omega)]
    have hidx : (⟨i + 1 - (grade ℕ x - grade ℕ u), by omega⟩ : Fin (grade ℕ v - grade ℕ x)) =
        ⟨i - (grade ℕ x - grade ℕ u) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [congrArg (c₂.edgeLabel lam) hidx]
    exact hc₂ ⟨i - (grade ℕ x - grade ℕ u), hm⟩

private def toggleIdx {u v : P} (lam : EdgeLabeling P) (F : IntervalMaxChain P u v)
    (hd : 1 ≤ grade ℕ v - grade ℕ u) (k : Fin (grade ℕ v - grade ℕ u + 1)) :
    Fin (grade ℕ v - grade ℕ u + 1) :=
  if hk0 : k.1 = 0 then ⟨1, Nat.succ_lt_succ hd⟩
  else if hkd : k.1 = grade ℕ v - grade ℕ u then ⟨grade ℕ v - grade ℕ u - 1, by omega⟩
  else if F.edgeLabel lam ⟨k.1 - 1, by omega⟩ ≤ F.edgeLabel lam ⟨k.1, by omega⟩ then
    ⟨k.1 - 1, by omega⟩
  else ⟨k.1 + 1, by omega⟩

private lemma toggleIdx_zero {u v : P} (lam : EdgeLabeling P) (F : IntervalMaxChain P u v)
    (hd : 1 ≤ grade ℕ v - grade ℕ u) {k : Fin (grade ℕ v - grade ℕ u + 1)} (hk0 : k.1 = 0) :
    toggleIdx lam F hd k = ⟨1, Nat.succ_lt_succ hd⟩ := by
  dsimp only [toggleIdx]
  rw [dite_eq_left hk0]

private lemma toggleIdx_last {u v : P} (lam : EdgeLabeling P) (F : IntervalMaxChain P u v)
    (hd : 1 ≤ grade ℕ v - grade ℕ u) {k : Fin (grade ℕ v - grade ℕ u + 1)} (hk0 : k.1 ≠ 0)
    (hkd : k.1 = grade ℕ v - grade ℕ u) :
    toggleIdx lam F hd k = ⟨grade ℕ v - grade ℕ u - 1, by omega⟩ := by
  dsimp only [toggleIdx]
  rw [dite_eq_right hk0, dite_eq_left hkd]

private lemma toggleIdx_of_le {u v : P} (lam : EdgeLabeling P) (F : IntervalMaxChain P u v)
    (hd : 1 ≤ grade ℕ v - grade ℕ u) {k : Fin (grade ℕ v - grade ℕ u + 1)} (hk0 : k.1 ≠ 0)
    (hkd : k.1 ≠ grade ℕ v - grade ℕ u)
    (hcmp : F.edgeLabel lam ⟨k.1 - 1, by omega⟩ ≤ F.edgeLabel lam ⟨k.1, by omega⟩) :
    toggleIdx lam F hd k = ⟨k.1 - 1, by omega⟩ := by
  dsimp only [toggleIdx]
  rw [dite_eq_right hk0, dite_eq_right hkd]
  simp only [hcmp, ↓reduceIte]

private lemma toggleIdx_of_lt {u v : P} (lam : EdgeLabeling P) (F : IntervalMaxChain P u v)
    (hd : 1 ≤ grade ℕ v - grade ℕ u) {k : Fin (grade ℕ v - grade ℕ u + 1)} (hk0 : k.1 ≠ 0)
    (hkd : k.1 ≠ grade ℕ v - grade ℕ u)
    (hcmp : F.edgeLabel lam ⟨k.1, by omega⟩ < F.edgeLabel lam ⟨k.1 - 1, by omega⟩) :
    toggleIdx lam F hd k = ⟨k.1 + 1, by omega⟩ := by
  dsimp only [toggleIdx]
  rw [dite_eq_right hk0, dite_eq_right hkd]
  simp only [Nat.not_le.mpr hcmp, ↓reduceIte]

private lemma toggleIdx_splitPair {u v : P} (lam : EdgeLabeling P) (F : IntervalMaxChain P u v)
    (hd : 1 ≤ grade ℕ v - grade ℕ u) {k : Fin (grade ℕ v - grade ℕ u + 1)}
    (hp : SplitPair lam F k) : SplitPair lam F (toggleIdx lam F hd k) := by
  rcases k with ⟨k, hk⟩
  dsimp only [SplitPair, Fin.val_mk] at hp
  dsimp only [toggleIdx]
  split_ifs with hk0 hkd hcmp
  · refine ⟨fun i hi _ ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · dsimp only at hi; exact absurd hi (by omega)
    · dsimp only at hi1; exact hp.2 i (by omega) hi2
  · refine ⟨fun i hi hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · dsimp only at hi; exact hp.1 i (by omega) hi2
    · dsimp only at hi1; exact absurd hi2 (by omega)
  · refine ⟨fun i hi hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · dsimp only at hi; exact hp.1 i (by omega) hi2
    · dsimp only at hi1
      by_cases heq : i = k - 1
      · subst heq
        have hidx : (⟨k - 1 + 1, hi2⟩ : Fin (grade ℕ v - grade ℕ u)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [congrArg (F.edgeLabel lam) hidx]
        exact hcmp
      · exact hp.2 i (by omega) hi2
  · refine ⟨fun i hi hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · dsimp only at hi
      by_cases heq : i + 1 = k
      · have hidx : (⟨i, Nat.lt_of_succ_lt hi2⟩ : Fin (grade ℕ v - grade ℕ u)) =
            ⟨k - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hidx2 : (⟨i + 1, hi2⟩ : Fin (grade ℕ v - grade ℕ u)) = ⟨k, by omega⟩ :=
          Fin.ext heq
        rw [congrArg (F.edgeLabel lam) hidx, congrArg (F.edgeLabel lam) hidx2]
        exact Nat.lt_of_not_ge hcmp
      · exact hp.1 i (by omega) hi2
    · dsimp only at hi1; exact hp.2 i (by omega) hi2

private lemma toggleIdx_involutive {u v : P} (lam : EdgeLabeling P) (F : IntervalMaxChain P u v)
    (hd : 1 ≤ grade ℕ v - grade ℕ u) {k : Fin (grade ℕ v - grade ℕ u + 1)}
    (hp : SplitPair lam F k) : toggleIdx lam F hd (toggleIdx lam F hd k) = k := by
  have hk := k.2
  dsimp only [SplitPair] at hp
  by_cases hk0 : k.1 = 0
  · have h1 := toggleIdx_zero lam F hd hk0
    rw [h1]
    by_cases hd1 : 1 = grade ℕ v - grade ℕ u
    · rw [toggleIdx_last lam F hd (by dsimp only; omega) hd1]
      ext; dsimp only; omega
    · have hle : F.edgeLabel lam ⟨0, by omega⟩ ≤ F.edgeLabel lam ⟨1, by omega⟩ :=
        hp.2 0 (by omega) (by omega)
      have h2 := toggleIdx_of_le lam F hd (k := ⟨1, Nat.succ_lt_succ hd⟩)
        (by dsimp only; omega) (by dsimp only; exact hd1) hle
      rw [h2]
      ext; dsimp only; omega
  · by_cases hkd : k.1 = grade ℕ v - grade ℕ u
    · have h1 := toggleIdx_last lam F hd hk0 hkd
      rw [h1]
      by_cases hd1 : grade ℕ v - grade ℕ u - 1 = 0
      · rw [toggleIdx_zero lam F hd hd1]
        ext; dsimp only; omega
      · have hlt := hp.1 (grade ℕ v - grade ℕ u - 2) (by omega) (by omega)
        have hidx1 : (⟨grade ℕ v - grade ℕ u - 2 + 1, by omega⟩ :
            Fin (grade ℕ v - grade ℕ u)) = ⟨grade ℕ v - grade ℕ u - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hidx2 : (⟨grade ℕ v - grade ℕ u - 1 - 1, by omega⟩ :
            Fin (grade ℕ v - grade ℕ u)) = ⟨grade ℕ v - grade ℕ u - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [congrArg (F.edgeLabel lam) hidx1, ← congrArg (F.edgeLabel lam) hidx2] at hlt
        rw [toggleIdx_of_lt lam F hd (by dsimp only; exact hd1) (by dsimp only; omega) hlt]
        ext; dsimp only; omega
    · by_cases hcmp : F.edgeLabel lam ⟨k.1 - 1, by omega⟩ ≤ F.edgeLabel lam ⟨k.1, by omega⟩
      · have h1 := toggleIdx_of_le lam F hd hk0 hkd hcmp
        rw [h1]
        by_cases hk1 : k.1 - 1 = 0
        · rw [toggleIdx_zero lam F hd hk1]
          ext; dsimp only; omega
        · have hlt := hp.1 (k.1 - 2) (by omega) (by omega)
          have hidx1 : (⟨k.1 - 2 + 1, by omega⟩ : Fin (grade ℕ v - grade ℕ u)) =
              ⟨k.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hidx2 : (⟨k.1 - 1 - 1, by omega⟩ : Fin (grade ℕ v - grade ℕ u)) =
              ⟨k.1 - 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [congrArg (F.edgeLabel lam) hidx1, ← congrArg (F.edgeLabel lam) hidx2] at hlt
          rw [toggleIdx_of_lt lam F hd (by dsimp only; exact hk1) (by dsimp only; omega) hlt]
          ext; dsimp only; omega
      · have hlt := Nat.lt_of_not_le hcmp
        have h1 := toggleIdx_of_lt lam F hd hk0 hkd hlt
        rw [h1]
        by_cases hkd1 : k.1 + 1 = grade ℕ v - grade ℕ u
        · rw [toggleIdx_last lam F hd (by dsimp only; omega) hkd1]
          ext; dsimp only; omega
        · have hle := hp.2 k.1 (by omega) (by omega)
          have hidx : (⟨k.1 + 1 - 1, by omega⟩ : Fin (grade ℕ v - grade ℕ u)) =
              ⟨k.1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [← congrArg (F.edgeLabel lam) hidx] at hle
          rw [toggleIdx_of_le lam F hd (by dsimp only; omega) (by dsimp only; exact hkd1) hle]
          ext; dsimp only; omega

private lemma toggleIdx_neg_one_pow {u v : P} (lam : EdgeLabeling P) (F : IntervalMaxChain P u v)
    (hd : 1 ≤ grade ℕ v - grade ℕ u) (k : Fin (grade ℕ v - grade ℕ u + 1)) :
    (-1 : ℤ) ^ (toggleIdx lam F hd k).1 = - (-1 : ℤ) ^ k.1 := by
  rcases k with ⟨k, hk⟩
  dsimp only [toggleIdx]
  split_ifs with hk0 hkd hcmp
  · simp [hk0]
  · dsimp only
    have heq : grade ℕ v - grade ℕ u = (grade ℕ v - grade ℕ u - 1) + 1 := by omega
    conv_rhs => rw [hkd, heq, pow_succ]
    ring
  · dsimp only
    have heq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [heq, pow_succ]
    ring
  · dsimp only
    rw [pow_succ]; ring

end Helpers

private lemma sigma_intervalMaxChain_ext {P : Type*} [PartialOrder P] [GradeOrder ℕ P] {a : P}
    {x₁ x₂ : P} {c₁ : IntervalMaxChain P a x₁} {c₂ : IntervalMaxChain P a x₂}
    (hx : x₁ = x₂)
    (hc : ∀ (i : ℕ) (hi1 : i < grade ℕ x₁ - grade ℕ a + 1)
      (hi2 : i < grade ℕ x₂ - grade ℕ a + 1), c₁.1 ⟨i, hi1⟩ = c₂.1 ⟨i, hi2⟩) :
    (⟨x₁, c₁⟩ : Σ x : P, IntervalMaxChain P a x) = ⟨x₂, c₂⟩ := by
  subst hx
  congr 1
  exact IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ hc i hi hi)

/-- **Stanley's Möbius Theorem** (`MR0354473`): in any finite `ℕ`-graded poset `P` equipped with an
$R$-labeling `lam`, for `u ≤ v` the signed Möbius value `(-1)^(grade ℕ v - grade ℕ u) * posetMu u v`
counts the strictly decreasing maximal chains from `u` to `v`. -/
theorem neg_one_pow_mul_posetMu_eq_card_isStrictlyDec {P : Type*} [PartialOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) {u v : P} (huv : u ≤ v)
    [Fintype (IntervalMaxChain P u v)]
    [DecidablePred (fun c : IntervalMaxChain P u v ↦ c.IsStrictlyDec lam)] :
    (-1 : ℤ) ^ (grade ℕ v - grade ℕ u) * posetMu u v =
      (#(Finset.univ.filter fun c : IntervalMaxChain P u v ↦ c.IsStrictlyDec lam) : ℤ) := by
  classical
  rw [isRLabeling_def] at hlam
  let instLF : LocallyFiniteOrder P := LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _
  let _ := instLF
  let _ : ∀ x y : P, Fintype (IntervalMaxChain P x y) := fun x y ↦ Fintype.ofFinite _
  let f : P → P → ℤ := fun a b ↦
    if a ≤ b then
      (-1 : ℤ) ^ (grade ℕ b - grade ℕ a) *
        (#(Finset.univ.filter fun c : IntervalMaxChain P a b ↦ c.IsStrictlyDec lam) : ℤ)
    else 0
  have hdiag : ∀ a : P, f a a = 1 := fun a ↦ by
    simp only [f, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
    have hfilt : (Finset.univ.filter fun c : IntervalMaxChain P a a ↦ c.IsStrictlyDec lam) =
        {IntervalMaxChain.refl a} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun _ ↦ IntervalMaxChain.ext (funext fun ⟨i, hi⟩ ↦ ?_), fun h ↦ h ▸ by
        rw [IntervalMaxChain.isStrictlyDec_iff_adj]
        intro i; exact absurd i.2 (by simp)⟩
      have hi0 : i = 0 := by simp only [Nat.sub_self, Nat.zero_add] at hi; omega
      subst hi0
      rw [IntervalMaxChain.refl_apply]
      exact c.apply_zero
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  have hsum : ∀ ⦃a b : P⦄, a < b → ∑ x ∈ Finset.Icc a b, f a x = 0 := fun a b hab ↦ by
    have hd : 1 ≤ grade ℕ b - grade ℕ a := Nat.sub_pos_of_lt (grade_strictMono hab)
    have hf_eq : ∑ x ∈ Finset.Icc a b, f a x =
        ∑ x ∈ Finset.Icc a b,
          ∑ _c ∈ Finset.univ.filter (fun c : IntervalMaxChain P a x ↦ c.IsStrictlyDec lam),
            (-1 : ℤ) ^ (grade ℕ x - grade ℕ a) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hax : a ≤ x := (Finset.mem_Icc.mp hx).1
      simp only [f, hax, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hf_eq, Finset.sum_sigma']
    let S : Finset (IntervalMaxChain P a b × Fin (grade ℕ b - grade ℕ a + 1)) :=
      Finset.univ.filter fun p ↦ SplitPair lam p.1 p.2
    have hbij : (∑ p ∈ (Finset.Icc a b).sigma
        (fun x ↦ Finset.univ.filter (fun c : IntervalMaxChain P a x ↦ c.IsStrictlyDec lam)),
        (-1 : ℤ) ^ (grade ℕ p.1 - grade ℕ a)) =
        ∑ q ∈ S, (-1 : ℤ) ^ q.2.1 := by
      refine Finset.sum_bij'
        (fun p hp ↦
          let hx := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
          (spliceChain hx.1 hx.2 p.2 (hlam hx.2).choose,
            ⟨grade ℕ p.1 - grade ℕ a, by
              have := grade_mono (𝕆 := ℕ) hx.1; have := grade_mono (𝕆 := ℕ) hx.2; omega⟩))
        (fun q _ ↦ ⟨q.1.1 q.2, prefixChain q.1 q.2⟩)
        (fun p hp ↦ by
          have hp' := Finset.mem_sigma.mp hp
          have hx := Finset.mem_Icc.mp hp'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            splitPair_splice hx.1 hx.2 (Finset.mem_filter.mp hp'.2).2
              (hlam hx.2).choose_spec.1⟩)
        (fun q hq ↦ Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr (q.1.mem_Icc q.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            splitPair_prefix_strictlyDec (Finset.mem_filter.mp hq).2⟩⟩)
        (fun p hp ↦ by
          have hx := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
          have hg1 := grade_mono (𝕆 := ℕ) hx.1
          have hg2 := grade_mono (𝕆 := ℕ) hx.2
          have hval : (spliceChain hx.1 hx.2 p.2 (hlam hx.2).choose).1
              ⟨grade ℕ p.1 - grade ℕ a, by omega⟩ = p.1 :=
            (spliceChain_apply_le hx.1 hx.2 p.2 _ _ le_rfl).trans p.2.apply_last
          refine sigma_intervalMaxChain_ext hval fun i hi1 hi2 ↦ ?_
          exact spliceChain_apply_le hx.1 hx.2 p.2 _ ⟨i, by omega⟩ (Nat.lt_succ_iff.mp hi2))
        (fun q hq ↦ by
          have hq' := Finset.mem_filter.mp hq |>.2
          have hsuf : suffixChain q.1 q.2 = (hlam (q.1.mem_Icc q.2).2).choose :=
            (hlam (q.1.mem_Icc q.2).2).choose_spec.2 _ (splitPair_suffix_weaklyInc hq')
          ext
          · dsimp only; rw [← hsuf, splice_prefix_suffix]
          · dsimp only; rw [q.1.grade_apply q.2]; omega)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hneg : ∑ q ∈ S, (-1 : ℤ) ^ q.2.1 = - ∑ q ∈ S, (-1 : ℤ) ^ q.2.1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij' (fun q _ ↦ (q.1, toggleIdx lam q.1 hd q.2))
        (fun q _ ↦ (q.1, toggleIdx lam q.1 hd q.2))
        (fun q hq ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, toggleIdx_splitPair lam q.1 hd (Finset.mem_filter.mp hq).2⟩)
        (fun q hq ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, toggleIdx_splitPair lam q.1 hd (Finset.mem_filter.mp hq).2⟩)
        (fun q hq ↦ Prod.ext rfl (toggleIdx_involutive lam q.1 hd (Finset.mem_filter.mp hq).2))
        (fun q hq ↦ Prod.ext rfl (toggleIdx_involutive lam q.1 hd (Finset.mem_filter.mp hq).2))
        (fun q _ ↦ by dsimp only; rw [toggleIdx_neg_one_pow lam q.1 hd q.2]; ring)
    omega
  have hmu := posetMu_eq_of_eq_one_of_sum_Icc_eq_zero f hdiag hsum huv
  simp only [f, huv, ↓reduceIte] at hmu
  have hsq : (-1 : ℤ) ^ (grade ℕ v - grade ℕ u) * (-1 : ℤ) ^ (grade ℕ v - grade ℕ u) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hmu, ← mul_assoc, hsq, one_mul]
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext c
  simp

/-- Classical `Set.ncard` form of Stanley's Möbius theorem without explicit `Fintype` or
`DecidablePred` arguments. -/
theorem neg_one_pow_mul_posetMu_eq_ncard_isStrictlyDec {P : Type*} [PartialOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) {u v : P} (huv : u ≤ v) :
    (-1 : ℤ) ^ (grade ℕ v - grade ℕ u) * posetMu u v =
      ({c : IntervalMaxChain P u v | c.IsStrictlyDec lam}.ncard : ℤ) := by
  classical
  let instFT : Fintype (IntervalMaxChain P u v) := Fintype.ofFinite _
  let _ := instFT
  rw [neg_one_pow_mul_posetMu_eq_card_isStrictlyDec hlam huv]
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  simp

/-- Unwrapped Möbius formula `posetMu u v = (-1)^d * #{c | c.IsStrictlyDec lam}` for `R`-labeled
posets. -/
theorem posetMu_eq_neg_one_pow_mul_card_isStrictlyDec {P : Type*} [PartialOrder P] [Finite P]
    [GradeOrder ℕ P] {lam : EdgeLabeling P} (hlam : IsRLabeling P lam) {u v : P} (huv : u ≤ v)
    [Fintype (IntervalMaxChain P u v)]
    [DecidablePred (fun c : IntervalMaxChain P u v ↦ c.IsStrictlyDec lam)] :
    posetMu u v =
      (-1 : ℤ) ^ (grade ℕ v - grade ℕ u) *
        (#(Finset.univ.filter fun c : IntervalMaxChain P u v ↦ c.IsStrictlyDec lam) : ℤ) := by
  have h := neg_one_pow_mul_posetMu_eq_card_isStrictlyDec hlam huv
  have hsq : (-1 : ℤ) ^ (grade ℕ v - grade ℕ u) * (-1 : ℤ) ^ (grade ℕ v - grade ℕ u) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    posetMu u v =
        ((-1 : ℤ) ^ (grade ℕ v - grade ℕ u) *
          (-1 : ℤ) ^ (grade ℕ v - grade ℕ u)) * posetMu u v := by rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ (grade ℕ v - grade ℕ u) *
        ((-1 : ℤ) ^ (grade ℕ v - grade ℕ u) * posetMu u v) := by ring
    _ = (-1 : ℤ) ^ (grade ℕ v - grade ℕ u) *
        (#(Finset.univ.filter fun c : IntervalMaxChain P u v ↦ c.IsStrictlyDec lam) : ℤ) := by
      rw [h]

end StanleyMobius

end Papers.arxiv_2406_18932
