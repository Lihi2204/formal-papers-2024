module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Jany, Alberto Ravagnani,
   "$t$-Balanced Codes with the Kendall-$\tau$ Metric", arXiv:2405.14228 (arXiv:2405.14228v1,
   2024-05-23), https://arxiv.org/abs/2405.14228v1. Original paper copyright (c) 2024 Benjamin Jany,
   Alberto Ravagnani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14228.BalancedStructure
public import Papers.arxiv_2405_14228.ExtremalWeight

/-!
# Non-Existence of $t$-Balanced Codes for $t \ge 3$ (`arXiv:2405.14228v1`)

This module formalizes Section 4 (`lines 408–481`) of Benjamin Jany and Alberto Ravagnani,
*$t$-Balanced Codes with the Kendall-$\tau$ Metric* (`arXiv:2405.14228v1`), constructing the
canonical prefix-pinned codewords $\sigma_s \in \mathcal{C}$ ($0 \le s \le t$), determining their
suffix entries via induction and the extremal weight characterization, computing the exact distance
$d_\mathrm{K}(\sigma_t, \sigma_{t - 2}) = 2t - 4 < \binom{t}{2} + 1$ for $t \ge 3$, and concluding
that no $t$-balanced code exists for $t \ge 3$.

## Main declarations

* `Papers.arxiv_2405_14228.balancedPrefixCodeword`,
  `Papers.arxiv_2405_14228.balancedPrefixCodeword_mem`,
  `Papers.arxiv_2405_14228.balancedPrefixCodeword_apply_lt`,
  `Papers.arxiv_2405_14228.val_balancedPrefixCodeword_apply_pivot`,
  `Papers.arxiv_2405_14228.eq_balancedPrefixCodeword_of_spec`,
  `Papers.arxiv_2405_14228.balancedPrefixCodeword_zero`:
  the unique codeword $\sigma_s \in \mathcal{C}$ ($0 \le s \le t$) fixing `< n - t - 1` and sending
  `n - t - 1` to `(n - t - 1) + s`, together with $\sigma_0 = 1$ when $1 \in \mathcal{C}$.
* `Papers.arxiv_2405_14228.balancedPrefixCodeword_last_and_strictAnti`:
  inductive determination of the last entry and interior strict decrease of $\sigma_s$ for
  $1 \le s \le t$.
* `Papers.arxiv_2405_14228.kendallTauDist_balancedPrefixCodeword_top_sub_two`,
  `Papers.arxiv_2405_14228.kendallTauDist_balancedPrefixCodeword_top_sub_two_lt`:
  exact distance $d_\mathrm{K}(\sigma_t, \sigma_{t - 2}) = 2t - 4 < \binom{t}{2} + 1$ for
  $t \ge 3$.
* `Papers.arxiv_2405_14228.not_isTBalancedCode_of_three_le`:
  non-existence of $t$-balanced codes in `Perm (Fin n)` for all $t \ge 3$.

## Source correspondence

* `main.tex` (`arXiv:2405.14228v1`, Section 4, `lines 408–481`):
  - Prefix codeword family $\sigma_s$ & $\sigma_0 = \epsilon$ (`lines 416–425`):
    `balancedPrefixCodeword`, `eq_balancedPrefixCodeword_of_spec`, `balancedPrefixCodeword_zero`
  - Claim 1 (`lines 431–452`): `balancedPrefixCodeword_last_and_strictAnti`
  - Claim 2 (`lines 458–478`): `kendallTauDist_balancedPrefixCodeword_top_sub_two`,
    `kendallTauDist_balancedPrefixCodeword_top_sub_two_lt`
  - Theorem (`\label{thm:BOMB1}`, `lines 410–480`): `not_isTBalancedCode_of_three_le`

## Formalization Notes

* Claim 1 in the proof of Theorem `\label{thm:BOMB1}` (`lines 431, 445, 447, 451`): inherits the
  upper endpoint $i \le n - 1$ from Lemma `\label{lem:emo}`, whereas $\sigma_s(n - 1) = n - t <
  \sigma_s(n) = n - t + s - 1$ whenever $s \ge 2$ (and `line 447` writes $l \le n$ for $l \le t$).
  Using the sharp interior range $n - t + 1 \le i \le n - 2$ (`n - t ≤ i.val` and
  `i.val + 2 < n`), $\sigma_s$ is still uniquely determined on all coordinates and Claim 2 yields
  $d_\mathrm{K}(\sigma_t, \sigma_{t - 2}) = 2t - 4 < \binom{t}{2} + 1$ for all $t \ge 3$.
-/

public section

namespace Papers.arxiv_2405_14228

open Equiv Equiv.Perm

section ExtremalPermutations

private lemma strictAnti_middle_lt {m : ℕ} {ρ : Perm (Fin (m + 1))}
    (hdec : ∀ i : Fin (m + 1), 1 ≤ i.val → ∀ hi : i.val + 2 < m + 1,
      ρ ⟨i.val + 1, by omega⟩ < ρ i)
    {a b : Fin (m + 1)} (ha : 1 ≤ a.val) (hab : a < b) (hb : b.val < m) :
    ρ b < ρ a := by
  have hsub : ∀ d : ℕ, ∀ x y : Fin (m + 1), 1 ≤ x.val → x < y → y.val < m →
      y.val - x.val = d → ρ y < ρ x := by
    intro d
    induction d with
    | zero =>
      intro x y _ hxy _ h0
      have := Fin.lt_def.mp hxy
      omega
    | succ d ih =>
      intro x y hx hxy hy hd
      have hlt := Fin.lt_def.mp hxy
      by_cases hd0 : d = 0
      · have hy_eq : y = ⟨x.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hy_eq]
        exact hdec x hx (by omega)
      · let mid : Fin (m + 1) := ⟨x.val + 1, by omega⟩
        have h1 : ρ mid < ρ x := hdec x hx (by omega)
        have h2 : ρ y < ρ mid := ih mid y (by dsimp [mid]; omega)
          (Fin.lt_def.mpr (by dsimp [mid]; omega)) hy (by dsimp [mid]; omega)
        exact lt_trans h2 h1
  exact hsub (b.val - a.val) a b ha hab hb rfl

private lemma eq_of_strictAnti_middle_aux {m : ℕ} {ρ₁ ρ₂ : Perm (Fin (m + 1))}
    (h0 : ρ₁ 0 = ρ₂ 0) (hlast : ρ₁ (Fin.last m) = ρ₂ (Fin.last m))
    (hdec₁ : ∀ i : Fin (m + 1), 1 ≤ i.val → ∀ hi : i.val + 2 < m + 1,
      ρ₁ ⟨i.val + 1, by omega⟩ < ρ₁ i)
    (k : Fin (m + 1))
    (hmin : ∀ j : Fin (m + 1), j.val < k.val → ρ₁ j = ρ₂ j) :
    ¬ ρ₁ k < ρ₂ k := by
  intro hlt
  have hk0 : k.val ≠ 0 := by
    intro hc
    have hk_eq : k = 0 := Fin.ext hc
    rw [hk_eq, h0] at hlt
    exact lt_irrefl _ hlt
  have hk_last : k.val ≠ m := by
    intro hc
    have hk_eq : k = Fin.last m := Fin.ext hc
    rw [hk_eq, hlast] at hlt
    exact lt_irrefl _ hlt
  let j : Fin (m + 1) := ρ₁⁻¹ (ρ₂ k)
  have hj_eq : ρ₁ j = ρ₂ k := by simp [j]
  by_cases hj0 : j.val = 0
  · have hjz : j = 0 := Fin.ext hj0
    rw [hjz, h0] at hj_eq
    have hk_zero := ρ₂.injective hj_eq.symm
    have := congrArg Fin.val hk_zero
    exact hk0 (by simpa using this)
  · by_cases hjlast : j.val = m
    · have hjl : j = Fin.last m := Fin.ext hjlast
      rw [hjl, hlast] at hj_eq
      have hk_l := ρ₂.injective hj_eq.symm
      have := congrArg Fin.val hk_l
      exact hk_last (by simpa [Fin.last] using this)
    · rcases lt_trichotomy j.val k.val with hjk | hjk | hkj
      · have heq := hmin j hjk
        rw [heq] at hj_eq
        have hj_k := ρ₂.injective hj_eq
        have := congrArg Fin.val hj_k
        omega
      · have hjk_eq : j = k := Fin.ext hjk
        rw [hjk_eq] at hj_eq
        rw [hj_eq] at hlt
        exact lt_irrefl _ hlt
      · have hdec := strictAnti_middle_lt hdec₁ (by omega) (Fin.lt_def.mpr hkj) (by omega)
        rw [hj_eq] at hdec
        exact lt_asymm hlt hdec

private lemma eq_of_strictAnti_middle {m : ℕ} {ρ₁ ρ₂ : Perm (Fin (m + 1))}
    (h0 : ρ₁ 0 = ρ₂ 0) (hlast : ρ₁ (Fin.last m) = ρ₂ (Fin.last m))
    (hdec₁ : ∀ i : Fin (m + 1), 1 ≤ i.val → ∀ hi : i.val + 2 < m + 1,
      ρ₁ ⟨i.val + 1, by omega⟩ < ρ₁ i)
    (hdec₂ : ∀ i : Fin (m + 1), 1 ≤ i.val → ∀ hi : i.val + 2 < m + 1,
      ρ₂ ⟨i.val + 1, by omega⟩ < ρ₂ i) :
    ρ₁ = ρ₂ := by
  classical
  by_contra hne
  have hex : ∃ d : ℕ, ∃ hd : d < m + 1, ρ₁ ⟨d, hd⟩ ≠ ρ₂ ⟨d, hd⟩ := by
    by_contra hall
    apply hne
    ext i
    have hi : ¬ ρ₁ i ≠ ρ₂ i := fun hc ↦ hall ⟨i.val, i.isLt, hc⟩
    exact congrArg Fin.val (not_not.mp hi)
  let d₀ := Nat.find hex
  have hd₀_spec := Nat.find_spec hex
  have hd₀_lt : d₀ < m + 1 := hd₀_spec.1
  have hd₀_ne : ρ₁ ⟨d₀, hd₀_lt⟩ ≠ ρ₂ ⟨d₀, hd₀_lt⟩ := hd₀_spec.2
  have hmin₁ : ∀ j : Fin (m + 1), j.val < d₀ → ρ₁ j = ρ₂ j := by
    intro j hj
    by_contra hc
    have hle := Nat.find_min' hex ⟨j.isLt, hc⟩
    omega
  have hmin₂ : ∀ j : Fin (m + 1), j.val < d₀ → ρ₂ j = ρ₁ j :=
    fun j hj ↦ (hmin₁ j hj).symm
  have hlt1 := eq_of_strictAnti_middle_aux h0 hlast hdec₁ ⟨d₀, hd₀_lt⟩ hmin₁
  have hlt2 := eq_of_strictAnti_middle_aux h0.symm hlast.symm hdec₂ ⟨d₀, hd₀_lt⟩ hmin₂
  rcases lt_trichotomy (ρ₁ ⟨d₀, hd₀_lt⟩) (ρ₂ ⟨d₀, hd₀_lt⟩) with h | h | h
  · exact hlt1 h
  · exact hd₀_ne h
  · exact hlt2 h

private def extremalTopPerm (t : ℕ) (ht : 2 ≤ t) : Perm (Fin (t + 1)) where
  toFun k :=
    if k.val = 0 then ⟨t, by omega⟩
    else if k.val = t then ⟨t - 1, by omega⟩
    else ⟨t - 1 - k.val, by omega⟩
  invFun y :=
    if y.val = t then 0
    else if y.val = t - 1 then Fin.last t
    else ⟨t - 1 - y.val, by omega⟩
  left_inv k := by
    apply Fin.ext; dsimp only
    have ht0 : t ≠ 0 := by omega
    have hsub_ne : t - 1 ≠ t := by omega
    by_cases h0 : k.val = 0
    · simp [h0]
    · by_cases ht' : k.val = t
      · simp [ht', ht0, hsub_ne]
      · have h1 : t - 1 - k.val ≠ t := by omega
        have h2 : t - 1 - k.val ≠ t - 1 := by omega
        simp [h0, ht', h1, h2]; omega
  right_inv y := by
    apply Fin.ext; dsimp only
    have ht0 : t ≠ 0 := by omega
    have hsub_ne : t - 1 ≠ t := by omega
    by_cases yt : y.val = t
    · simp [yt]
    · by_cases yt1 : y.val = t - 1
      · simp [yt1, hsub_ne, ht0]
      · have h0 : t - 1 - y.val ≠ 0 := by omega
        have h1 : t - 1 - y.val ≠ t := by omega
        simp [yt, yt1, h0, h1]; omega

private lemma extremalTopPerm_zero {t : ℕ} (ht : 2 ≤ t) :
    extremalTopPerm t ht 0 = ⟨t, by omega⟩ := by dsimp [extremalTopPerm]

private lemma extremalTopPerm_last {t : ℕ} (ht : 2 ≤ t) :
    extremalTopPerm t ht (Fin.last t) = ⟨t - 1, by omega⟩ := by
  dsimp [extremalTopPerm]
  have hne : t ≠ 0 := by omega
  simp [hne]

private lemma extremalTopPerm_mid {t : ℕ} (ht : 2 ≤ t) {k : Fin (t + 1)}
    (hk1 : 1 ≤ k.val) (hkt : k.val < t) :
    extremalTopPerm t ht k = ⟨t - 1 - k.val, by omega⟩ := by
  dsimp [extremalTopPerm]
  have h1 : k.val ≠ 0 := by omega
  have h2 : k.val ≠ t := by omega
  simp [h1, h2]

private lemma extremalTopPerm_strictAnti {t : ℕ} (ht : 2 ≤ t) :
    ∀ i : Fin (t + 1), 1 ≤ i.val → ∀ hi : i.val + 2 < t + 1,
      extremalTopPerm t ht ⟨i.val + 1, by omega⟩ < extremalTopPerm t ht i := by
  intro i hi₁ hi₂
  rw [extremalTopPerm_mid ht (by dsimp; omega) (by dsimp; omega),
    extremalTopPerm_mid ht hi₁ (by omega), Fin.lt_def]
  dsimp; omega

private def bombDelta (t : ℕ) : Perm (Fin (t + 1)) :=
  Equiv.swap (0 : Fin (t + 1)) 1 * Equiv.swap 2 (Fin.last t)

private lemma fin_val_one_two {t : ℕ} (ht : 3 ≤ t) :
    (0 : Fin (t + 1)).val = 0 ∧ (1 : Fin (t + 1)).val = 1 ∧
      (2 : Fin (t + 1)).val = 2 ∧ (Fin.last t).val = t :=
  ⟨rfl, by simp; omega, by simp; omega, rfl⟩

private lemma bombDelta_apply_zero {t : ℕ} (ht : 3 ≤ t) : bombDelta t 0 = 1 := by
  obtain ⟨h0v, _, h2v, htv⟩ := fin_val_one_two ht
  have h02 : (0 : Fin (t + 1)) ≠ 2 := Fin.ne_of_val_ne (by rw [h0v, h2v]; omega)
  have h0t : (0 : Fin (t + 1)) ≠ Fin.last t := Fin.ne_of_val_ne (by rw [h0v, htv]; omega)
  change Equiv.swap (0 : Fin (t + 1)) 1 (Equiv.swap (2 : Fin (t + 1)) (Fin.last t) 0) = 1
  rw [Equiv.swap_apply_of_ne_of_ne h02 h0t, Equiv.swap_apply_left]

private lemma bombDelta_apply_one {t : ℕ} (ht : 3 ≤ t) : bombDelta t 1 = 0 := by
  obtain ⟨_, h1v, h2v, htv⟩ := fin_val_one_two ht
  have h12 : (1 : Fin (t + 1)) ≠ 2 := Fin.ne_of_val_ne (by rw [h1v, h2v]; omega)
  have h1t : (1 : Fin (t + 1)) ≠ Fin.last t := Fin.ne_of_val_ne (by rw [h1v, htv]; omega)
  change Equiv.swap (0 : Fin (t + 1)) 1 (Equiv.swap (2 : Fin (t + 1)) (Fin.last t) 1) = 0
  rw [Equiv.swap_apply_of_ne_of_ne h12 h1t, Equiv.swap_apply_right]

private lemma bombDelta_apply_two {t : ℕ} (ht : 3 ≤ t) : bombDelta t 2 = Fin.last t := by
  obtain ⟨h0v, h1v, _, htv⟩ := fin_val_one_two ht
  have ht0 : Fin.last t ≠ (0 : Fin (t + 1)) := Fin.ne_of_val_ne (by rw [htv, h0v]; omega)
  have ht1 : Fin.last t ≠ (1 : Fin (t + 1)) := Fin.ne_of_val_ne (by rw [htv, h1v]; omega)
  change Equiv.swap (0 : Fin (t + 1)) 1 (Equiv.swap (2 : Fin (t + 1)) (Fin.last t) 2) = Fin.last t
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ht0 ht1]

private lemma bombDelta_apply_last {t : ℕ} (ht : 3 ≤ t) : bombDelta t (Fin.last t) = 2 := by
  obtain ⟨h0v, h1v, h2v, _⟩ := fin_val_one_two ht
  have h20 : (2 : Fin (t + 1)) ≠ 0 := Fin.ne_of_val_ne (by rw [h2v, h0v]; omega)
  have h21 : (2 : Fin (t + 1)) ≠ 1 := Fin.ne_of_val_ne (by rw [h2v, h1v]; omega)
  change Equiv.swap (0 : Fin (t + 1)) 1
    (Equiv.swap (2 : Fin (t + 1)) (Fin.last t) (Fin.last t)) = 2
  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h20 h21]

private lemma bombDelta_apply_mid {t : ℕ} (ht : 3 ≤ t) {k : Fin (t + 1)}
    (hk3 : 3 ≤ k.val) (hkt : k.val < t) : bombDelta t k = k := by
  obtain ⟨h0v, h1v, h2v, htv⟩ := fin_val_one_two ht
  have hk2 : k ≠ 2 := Fin.ne_of_val_ne (by rw [h2v]; omega)
  have hkt' : k ≠ Fin.last t := Fin.ne_of_val_ne (by rw [htv]; omega)
  have hk0 : k ≠ 0 := Fin.ne_of_val_ne (by rw [h0v]; omega)
  have hk1 : k ≠ 1 := Fin.ne_of_val_ne (by rw [h1v]; omega)
  change Equiv.swap (0 : Fin (t + 1)) 1 (Equiv.swap (2 : Fin (t + 1)) (Fin.last t) k) = k
  rw [Equiv.swap_apply_of_ne_of_ne hk2 hkt', Equiv.swap_apply_of_ne_of_ne hk0 hk1]

private lemma kendallWeight_bombDelta {t : ℕ} (ht : 3 ≤ t) :
    kendallWeight (bombDelta t) = 2 * t - 4 := by
  classical
  obtain ⟨h0v, h1v, h2v, hlastv⟩ := fin_val_one_two ht
  rw [kendallWeight_eq_card_inversions, Finset.inversions_univ]
  let S₀ : Finset (Fin (t + 1) × Fin (t + 1)) := {((0 : Fin (t + 1)), (1 : Fin (t + 1)))}
  let S₂ : Finset (Fin (t + 1) × Fin (t + 1)) :=
    (Finset.univ.filter fun j : Fin (t + 1) ↦ 3 ≤ j.val).map
      ⟨fun j ↦ ((2 : Fin (t + 1)), j), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  let S₃ : Finset (Fin (t + 1) × Fin (t + 1)) :=
    (Finset.univ.filter fun i : Fin (t + 1) ↦ 3 ≤ i.val ∧ i.val < t).map
      ⟨fun i ↦ (i, Fin.last t), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hdisj₀₂ : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_left]; intro p hp₀ hp₂; rw [Finset.mem_singleton] at hp₀
    rcases Finset.mem_map.mp hp₂ with ⟨j, _, h⟩
    have hv := congrArg (fun q : Fin (t + 1) × Fin (t + 1) ↦ q.1.val) (h.trans hp₀)
    change (2 : Fin (t + 1)).val = (0 : Fin (t + 1)).val at hv; rw [h2v, h0v] at hv; omega
  have hdisj₀₃ : Disjoint S₀ S₃ := by
    rw [Finset.disjoint_left]; intro p hp₀ hp₃; rw [Finset.mem_singleton] at hp₀
    rcases Finset.mem_map.mp hp₃ with ⟨i, hi, h⟩
    have hi' := (Finset.mem_filter.mp hi).2
    have hv := congrArg (fun q : Fin (t + 1) × Fin (t + 1) ↦ q.1.val) (h.trans hp₀)
    change i.val = (0 : Fin (t + 1)).val at hv; rw [h0v] at hv; omega
  have hdisj₂₃ : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]; intro p hp₂ hp₃
    rcases Finset.mem_map.mp hp₂ with ⟨j, _, hj⟩
    rcases Finset.mem_map.mp hp₃ with ⟨i, hi, hi_eq⟩
    have hi' := (Finset.mem_filter.mp hi).2
    have hv := congrArg (fun q : Fin (t + 1) × Fin (t + 1) ↦ q.1.val) (hj.trans hi_eq.symm)
    change (2 : Fin (t + 1)).val = i.val at hv; rw [h2v] at hv; omega
  have hinvs : (Finset.univ.filter fun p : Fin (t + 1) × Fin (t + 1) ↦
      p.1 < p.2 ∧ bombDelta t p.2 < bombDelta t p.1) = S₀ ∪ S₂ ∪ S₃ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₀, S₂, S₃,
      Finset.mem_singleton, Finset.mem_map]
    constructor
    · rintro ⟨hij, hinv⟩
      have hij_val : i.val < j.val := Fin.lt_def.mp hij
      by_cases hi0 : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi0
        by_cases hj1 : j.val = 1
        · rw [show j = 1 from Fin.ext (by rw [h1v]; exact hj1)]; exact Or.inl (Or.inl rfl)
        · exfalso; rw [bombDelta_apply_zero ht] at hinv
          by_cases hj2 : j.val = 2
          · rw [show j = 2 from Fin.ext (by rw [h2v]; exact hj2), bombDelta_apply_two ht,
              Fin.lt_def, h1v, hlastv] at hinv; omega
          · by_cases hjt : j.val = t
            · rw [show j = Fin.last t from Fin.ext hjt, bombDelta_apply_last ht, Fin.lt_def, h1v,
                h2v] at hinv; omega
            · rw [bombDelta_apply_mid ht (by omega) (by omega), Fin.lt_def, h1v] at hinv; omega
      · by_cases hi1 : i.val = 1
        · exfalso
          rw [show i = 1 from Fin.ext (by rw [h1v]; exact hi1), bombDelta_apply_one ht] at hinv
          exact Fin.not_lt_zero _ hinv
        · by_cases hi2 : i.val = 2
          · rw [show i = 2 from Fin.ext (by rw [h2v]; exact hi2)]
            exact Or.inl (Or.inr ⟨j, by omega, rfl⟩)
          · have hi3 : 3 ≤ i.val := by omega
            have hit : i.val < t := by omega
            by_cases hjt : j.val = t
            · rw [show j = Fin.last t from Fin.ext hjt]; exact Or.inr ⟨i, ⟨hi3, hit⟩, rfl⟩
            · exfalso
              rw [bombDelta_apply_mid ht hi3 hit,
                bombDelta_apply_mid ht (by omega) (by omega)] at hinv
              exact lt_asymm hij hinv
    · rintro ((h0 | ⟨j', hj', heq⟩) | ⟨i', ⟨hi3, hit⟩, heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
        rw [bombDelta_apply_zero ht, bombDelta_apply_one ht]
        exact ⟨Fin.lt_def.mpr (by rw [h0v, h1v]; omega),
          Fin.lt_def.mpr (by rw [h0v, h1v]; omega)⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨Fin.lt_def.mpr (by rw [h2v]; omega), ?_⟩
        rw [bombDelta_apply_two ht]
        by_cases hjt : j'.val = t
        · have hj_eq : j' = Fin.last t := Fin.ext hjt
          rw [hj_eq, bombDelta_apply_last ht, Fin.lt_def, h2v, hlastv]
          omega
        · rw [bombDelta_apply_mid ht hj' (by omega), Fin.lt_def, hlastv]
          omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨Fin.lt_def.mpr (by rw [hlastv]; omega), ?_⟩
        rw [bombDelta_apply_last ht, bombDelta_apply_mid ht hi3 hit, Fin.lt_def, h2v]
        omega
  have hS₂_card : S₂.card = t - 2 := by
    dsimp only [S₂]
    rw [Finset.card_map]
    have hcomp : (Finset.univ.filter fun j : Fin (t + 1) ↦ 3 ≤ j.val).card +
        (Finset.univ.filter fun j : Fin (t + 1) ↦ j.val < 3).card = t + 1 := by
      have hnot : (Finset.univ.filter fun j : Fin (t + 1) ↦ ¬ 3 ≤ j.val) =
          Finset.univ.filter fun j : Fin (t + 1) ↦ j.val < 3 := by
        ext j; simp
      rw [← hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    rw [Fin.card_filter_val_lt, Nat.min_eq_right (by omega)] at hcomp
    omega
  have hS₃_card : S₃.card = t - 3 := by
    dsimp only [S₃]
    rw [Finset.card_map]
    have hbij : (Finset.univ.filter fun i : Fin (t + 1) ↦ 3 ≤ i.val ∧ i.val < t).card =
        (Finset.Ico 3 t).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        have := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr this
      · intro a _ b _ h
        exact Fin.ext h
      · intro x hx
        have hx' := Finset.mem_Ico.mp hx
        exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [hinvs, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj₀₃, hdisj₂₃⟩),
    Finset.card_union_of_disjoint hdisj₀₂, Finset.card_singleton, hS₂_card, hS₃_card]
  omega

private lemma two_mul_sub_four_lt_choose_add_one {t : ℕ} (ht : 3 ≤ t) :
    2 * t - 4 < t.choose 2 + 1 := by
  have hc : 2 * t.choose 2 = t * (t - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd]
  have ht1 : 1 ≤ t := by omega
  have h4 : 4 ≤ 2 * t := by omega
  zify [ht1, h4] at hc ⊢
  nlinarith only [hc, (by exact_mod_cast ht : (3 : ℤ) ≤ t)]

end ExtremalPermutations

section NonexistenceThreeLe

private def prefixSeqEmb {n t : ℕ} {C : Finset (Perm (Fin n))} (hC : IsTBalancedCode t C)
    {s : ℕ} (hs : s ≤ t) : Fin (n - t) ↪ Fin n :=
  let hlt := hC.lt_length
  let p := n - t - 1
  ⟨fun j ↦ if j.val < p then ⟨j.val, by omega⟩ else ⟨p + s, by omega⟩,
    fun j₁ j₂ heq ↦ by
      have hv := congrArg Fin.val heq
      dsimp only at hv
      by_cases h1 : j₁.val < p <;> by_cases h2 : j₂.val < p <;>
        simp only [h1, h2, ↓reduceIte] at hv
      · exact Fin.ext hv
      · omega
      · omega
      · exact Fin.ext (by omega)⟩

private lemma existsUnique_balancedPrefixCodeword {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) {s : ℕ} (hs : s ≤ t) :
    ∃! σ : Perm (Fin n), σ ∈ C ∧
      (∀ i : Fin n, i.val < n - t - 1 → σ i = i) ∧
      (σ ⟨n - t - 1, by have := hC.lt_length; omega⟩).val = (n - t - 1) + s := by
  have hlt := hC.lt_length
  set p := n - t - 1
  have hequiv : ∀ σ : Perm (Fin n),
      ((∀ (j : Fin n) (hj : j.val < n - t), σ j = prefixSeqEmb hC hs ⟨j.val, by omega⟩) ∧
        (∀ (j : Fin n) (hj : t + (n - t) ≤ j.val),
          σ j = prefixSeqEmb hC hs ⟨j.val - t, by omega⟩)) ↔
      ((∀ i : Fin n, i.val < p → σ i = i) ∧
        (σ ⟨p, by omega⟩).val = p + s) := by
    intro σ
    constructor
    · rintro ⟨h1, -⟩
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hv := h1 i (by omega)
        change σ i = (if i.val < p then (⟨i.val, by omega⟩ : Fin n) else ⟨p + s, by omega⟩) at hv
        simp only [hi, ↓reduceIte] at hv
        exact hv
      · have hv := h1 ⟨p, by omega⟩ (by dsimp; omega)
        change σ ⟨p, by omega⟩ =
          (if p < p then (⟨p, by omega⟩ : Fin n) else ⟨p + s, by omega⟩) at hv
        simp only [lt_irrefl p, ↓reduceIte] at hv
        exact congrArg Fin.val hv
    · rintro ⟨hfix, hpiv⟩
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ absurd hj (by have := j.isLt; omega)⟩
      change σ j = (if j.val < p then (⟨j.val, by omega⟩ : Fin n) else ⟨p + s, by omega⟩)
      split_ifs with hjp
      · exact hfix j hjp
      · have hj_eq : j = ⟨p, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq]
        exact Fin.ext hpiv
  obtain ⟨σ₀, ⟨hσ₀C, hσ₀spec⟩, huniq⟩ :=
    existsUnique_mem_isTBalancedCode_eq hC (s := n - t) le_rfl (prefixSeqEmb hC hs)
  refine ⟨σ₀, ⟨hσ₀C, (hequiv σ₀).mp hσ₀spec⟩, fun σ ⟨hσC, hσspec⟩ ↦ ?_⟩
  exact huniq σ ⟨hσC, (hequiv σ).mpr hσspec⟩

/-- For a $t$-balanced code `C ⊆ Perm (Fin n)` and `s ≤ t`, `balancedPrefixCodeword hC hs`
($\sigma_s$) is the unique codeword in `C` fixing every coordinate `< n - t - 1` and mapping
`n - t - 1` to `(n - t - 1) + s`. -/
noncomputable def balancedPrefixCodeword {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) {s : ℕ} (hs : s ≤ t) : Perm (Fin n) :=
  (existsUnique_balancedPrefixCodeword hC hs).choose

/-- `balancedPrefixCodeword hC hs` belongs to `C`. -/
theorem balancedPrefixCodeword_mem {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) {s : ℕ} (hs : s ≤ t) :
    balancedPrefixCodeword hC hs ∈ C :=
  (existsUnique_balancedPrefixCodeword hC hs).choose_spec.1.1

/-- `balancedPrefixCodeword hC hs` fixes all coordinates `< n - t - 1`. -/
theorem balancedPrefixCodeword_apply_lt {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) {s : ℕ} (hs : s ≤ t) {i : Fin n} (hi : i.val < n - t - 1) :
    balancedPrefixCodeword hC hs i = i :=
  (existsUnique_balancedPrefixCodeword hC hs).choose_spec.1.2.1 i hi

/-- `balancedPrefixCodeword hC hs` maps the pivot coordinate `n - t - 1` to `(n - t - 1) + s`. -/
theorem val_balancedPrefixCodeword_apply_pivot {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) {s : ℕ} (hs : s ≤ t) :
    (balancedPrefixCodeword hC hs ⟨n - t - 1, by have := hC.lt_length; omega⟩).val =
      (n - t - 1) + s :=
  (existsUnique_balancedPrefixCodeword hC hs).choose_spec.1.2.2

/-- Uniqueness of `balancedPrefixCodeword hC hs`: any codeword in `C` fixing `< n - t - 1` and
mapping `n - t - 1` to `(n - t - 1) + s` equals `balancedPrefixCodeword hC hs`. -/
theorem eq_balancedPrefixCodeword_of_spec {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) {s : ℕ} (hs : s ≤ t) {σ : Perm (Fin n)} (hσC : σ ∈ C)
    (hfix : ∀ i : Fin n, i.val < n - t - 1 → σ i = i)
    (hpiv : (σ ⟨n - t - 1, by have := hC.lt_length; omega⟩).val = (n - t - 1) + s) :
    σ = balancedPrefixCodeword hC hs :=
  (existsUnique_balancedPrefixCodeword hC hs).choose_spec.2 σ ⟨hσC, hfix, hpiv⟩

/-- When `1 ∈ C`, the base codeword `balancedPrefixCodeword hC (Nat.zero_le t)` ($\sigma_0$) equals
the identity permutation `1`. -/
theorem balancedPrefixCodeword_zero {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) (h1 : (1 : Perm (Fin n)) ∈ C) :
    balancedPrefixCodeword hC (Nat.zero_le t) = 1 :=
  (eq_balancedPrefixCodeword_of_spec hC (Nat.zero_le t) h1 (fun _ _ ↦ rfl) (by simp)).symm

private lemma balancedPrefixCodeword_last_ne {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ t) (hs₂ : s₂ ≤ t) (hne : s₁ ≠ s₂) :
    balancedPrefixCodeword hC hs₁ ⟨n - 1, by have := hC.lt_length; omega⟩ ≠
      balancedPrefixCodeword hC hs₂ ⟨n - 1, by have := hC.lt_length; omega⟩ := by
  intro hlast_eq
  have hlt := hC.lt_length
  set p := n - t - 1
  set σ₁ := balancedPrefixCodeword hC hs₁
  set σ₂ := balancedPrefixCodeword hC hs₂
  have hfix₁ : ∀ i : Fin n, i.val < p → σ₁ i = i := fun _ hi ↦
    balancedPrefixCodeword_apply_lt hC hs₁ hi
  have hfix₂ : ∀ i : Fin n, i.val < p → σ₂ i = i := fun _ hi ↦
    balancedPrefixCodeword_apply_lt hC hs₂ hi
  have hnot : ¬ (σ₁ ⟨n - 1, by omega⟩).val < p := by
    intro hlt'
    have hinj := congrArg Fin.val (σ₁.injective (hfix₁ (σ₁ ⟨n - 1, by omega⟩) hlt').symm)
    dsimp at hinj; omega
  let w : Fin (n - t) ↪ Fin n :=
    ⟨fun j ↦ if j.val < p then ⟨j.val, by omega⟩ else σ₁ ⟨n - 1, by omega⟩,
      fun j₁ j₂ heq ↦ by
        by_cases h1' : j₁.val < p <;> by_cases h2' : j₂.val < p <;>
          simp only [h1', h2', ↓reduceIte] at heq
        · exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · have := congrArg Fin.val heq; dsimp at this; omega
        · have := congrArg Fin.val heq; dsimp at this; omega
        · exact Fin.ext (by omega)⟩
  have hw_lt : ∀ (k : Fin (n - t)) (hk : k.val < p), w k = ⟨k.val, by omega⟩ := fun k hk ↦ by
    change (if k.val < p then (⟨k.val, by omega⟩ : Fin n) else σ₁ ⟨n - 1, by omega⟩) = _
    simp only [hk, ↓reduceIte]
  have hw_ge : ∀ (k : Fin (n - t)) (hk : ¬ k.val < p), w k = σ₁ ⟨n - 1, by omega⟩ :=
    fun k hk ↦ by
      change (if k.val < p then (⟨k.val, by omega⟩ : Fin n) else σ₁ ⟨n - 1, by omega⟩) = _
      simp only [hk, ↓reduceIte]
  obtain ⟨ρ, -, huniq⟩ := existsUnique_mem_isTBalancedCode_eq hC (s := p) (by omega) w
  have hm₁ : σ₁ = ρ := by
    refine huniq σ₁ ⟨balancedPrefixCodeword_mem hC hs₁, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hfix₁ j hj, hw_lt _ (by dsimp; omega)]
    · rw [congrArg σ₁ (Fin.ext (by dsimp; omega) : j = ⟨n - 1, by omega⟩),
        hw_ge _ (by dsimp; omega)]
  have hm₂ : σ₂ = ρ := by
    refine huniq σ₂ ⟨balancedPrefixCodeword_mem hC hs₂, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hfix₂ j hj, hw_lt _ (by dsimp; omega)]
    · rw [congrArg σ₂ (Fin.ext (by dsimp; omega) : j = ⟨n - 1, by omega⟩),
        hw_ge _ (by dsimp; omega), hlast_eq]
  have hp₁ := val_balancedPrefixCodeword_apply_pivot hC hs₁
  have hp₂ := val_balancedPrefixCodeword_apply_pivot hC hs₂
  have hσ_eq := congrArg (fun τ : Perm (Fin n) ↦ (τ ⟨n - t - 1, by omega⟩).val) (hm₁.trans hm₂.symm)
  dsimp only [σ₁, σ₂] at hσ_eq
  rw [hp₁, hp₂] at hσ_eq
  omega

private lemma tailPerm_balancedPrefixCodeword_spec {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) (h1 : (1 : Perm (Fin n)) ∈ C) {s : ℕ} (hs₁ : 1 ≤ s) (hst : s ≤ t) :
    let hpn : (n - t - 1) + (t + 1) = n := by have := hC.lt_length; omega
    let σ' := tailPerm hpn (balancedPrefixCodeword hC hst)
      (fun _ hi ↦ balancedPrefixCodeword_apply_lt hC hst hi)
    (σ' (Fin.last t)).val = s - 1 ∧
      ∀ i : Fin (t + 1), 1 ≤ i.val → ∀ hi : i.val + 2 < t + 1,
        σ' ⟨i.val + 1, by omega⟩ < σ' i := by
  have hlt : t < n := hC.lt_length
  set p := n - t - 1
  have hpn : p + (t + 1) = n := by omega
  have hind : ∀ k : ℕ, k ≤ t → ∀ r : ℕ, 1 ≤ r → (hrt : r ≤ t) → r ≤ k →
      let σ' := tailPerm hpn (balancedPrefixCodeword hC hrt)
        (fun _ hi ↦ balancedPrefixCodeword_apply_lt hC hrt hi)
      (σ' (Fin.last t)).val = r - 1 ∧
        ∀ i : Fin (t + 1), 1 ≤ i.val → ∀ hi : i.val + 2 < t + 1,
          σ' ⟨i.val + 1, by omega⟩ < σ' i := by
    intro k
    induction k with
    | zero => intro _ r hr₁ _ hr0; omega
    | succ k ih =>
      intro hkt r hr₁ hrt hrk
      by_cases hrk' : r ≤ k
      · exact ih (by omega) r hr₁ hrt hrk'
      · obtain rfl : r = k + 1 := by omega
        set σ := balancedPrefixCodeword hC hrt
        have hfix : ∀ i : Fin n, i.val < p → σ i = i :=
          fun _ hi ↦ balancedPrefixCodeword_apply_lt hC hrt hi
        have hp_val : (σ ⟨p, by omega⟩).val = p + (k + 1) :=
          val_balancedPrefixCodeword_apply_pivot hC hrt
        let σ' := tailPerm hpn σ hfix
        have hσ'0 : (σ' ⟨0, by omega⟩).val = k + 1 := by
          change (tailPerm hpn σ hfix 0).val = k + 1
          rw [val_tailPerm_apply]
          have h0_eq : (⟨p + (0 : Fin (t + 1)).val, by omega⟩ : Fin n) = ⟨p, by omega⟩ :=
            Fin.ext rfl
          rw [h0_eq, hp_val]; omega
        have hσ'last : k + 1 - 1 ≤ (σ' ⟨t + 1 - 1, by omega⟩).val := by
          change k ≤ (σ' (Fin.last t)).val
          by_contra hlt_k; rw [not_le] at hlt_k
          let s₀ := (σ' (Fin.last t)).val + 1
          have hs₀t : s₀ ≤ t := by omega
          have hlast₀ := (ih (by omega) s₀ (by omega) hs₀t (by omega)).1
          set σ₀ := balancedPrefixCodeword hC hs₀t
          have hfix₀ : ∀ i : Fin n, i.val < p → σ₀ i = i :=
            fun _ hi ↦ balancedPrefixCodeword_apply_lt hC hs₀t hi
          have heq_last : σ ⟨n - 1, by omega⟩ = σ₀ ⟨n - 1, by omega⟩ := by
            apply Fin.ext
            have h1' : (⟨p + (Fin.last t).val, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp [Fin.last]; omega)
            have h2a := add_val_tailPerm_apply hpn σ hfix (Fin.last t)
            have h2b := add_val_tailPerm_apply hpn σ₀ hfix₀ (Fin.last t)
            have hlast₀' : (tailPerm hpn σ₀ hfix₀ (Fin.last t)).val = (σ' (Fin.last t)).val := by
              simpa [s₀, σ₀] using hlast₀
            rw [h1'] at h2a h2b
            change p + (σ' (Fin.last t)).val = (σ ⟨n - 1, by omega⟩).val at h2a
            rw [hlast₀'] at h2b
            exact h2a.symm.trans h2b
          exact balancedPrefixCodeword_last_ne hC hrt hs₀t (by omega) heq_last
        have hw_le : kendallWeight σ' ≤ (t + 1 - 1).choose 2 + 1 :=
          kendallWeight_le_choose_two_add_one_of_apply_zero_le_last (by omega) (by omega) hσ'0
            hσ'last
        have ht1 : t + 1 - 1 = t := rfl
        rw [ht1] at hw_le
        have hσ_ne_one : σ ≠ 1 := by
          intro hc
          have hv := congrArg (fun τ : Perm (Fin n) ↦ (τ ⟨p, by omega⟩).val) hc
          simp only [Perm.coe_one, id_eq] at hv; omega
        have hdist_ge : t.choose 2 + 1 ≤ kendallWeight σ' := by
          rw [kendallWeight_tailPerm, kendallWeight_def]
          have hmin := codeMinKendallDist_le_of_ne (balancedPrefixCodeword_mem hC hrt) h1 hσ_ne_one
          rwa [codeMinKendallDist_eq_choose_add_one hC] at hmin
        have hw_eq : kendallWeight σ' = (t + 1 - 1).choose 2 + 1 := by rw [ht1]; omega
        rw [kendallWeight_eq_choose_two_add_one_iff (by omega) (by omega) hσ'0 hσ'last] at hw_eq
        exact ⟨hw_eq.1, hw_eq.2⟩
  exact hind t le_rfl s hs₁ hst hst

/-- For any $t$-balanced code `C ⊆ Perm (Fin n)` containing `1` and any `1 ≤ s ≤ t`, the codeword
`σ_s = balancedPrefixCodeword hC hst` takes value `(n - t - 1) + (s - 1)` (`n - t + s - 1` in
$1$-based notation) at `n - 1` and is strictly decreasing across the interior suffix positions
`n - t ≤ i.val` with `i.val + 2 < n` (`n - t + 1 ≤ i ≤ n - 2` in $1$-based notation). -/
theorem balancedPrefixCodeword_last_and_strictAnti {n t : ℕ} {C : Finset (Perm (Fin n))}
    (hC : IsTBalancedCode t C) (h1 : (1 : Perm (Fin n)) ∈ C) {s : ℕ}
    (hs₁ : 1 ≤ s) (hst : s ≤ t) :
    (balancedPrefixCodeword hC hst ⟨n - 1, by have := hC.lt_length; omega⟩).val =
        (n - t - 1) + (s - 1) ∧
      ∀ i : Fin n, n - t ≤ i.val → ∀ hi : i.val + 2 < n,
        balancedPrefixCodeword hC hst ⟨i.val + 1, by omega⟩ < balancedPrefixCodeword hC hst i := by
  have hlt : t < n := hC.lt_length
  set p := n - t - 1
  have hpn : p + (t + 1) = n := by omega
  set σ := balancedPrefixCodeword hC hst
  have hfix : ∀ i : Fin n, i.val < p → σ i = i :=
    fun _ hi ↦ balancedPrefixCodeword_apply_lt hC hst hi
  obtain ⟨hlast, hdec⟩ := tailPerm_balancedPrefixCodeword_spec hC h1 hs₁ hst
  refine ⟨?_, ?_⟩
  · have hadd := add_val_tailPerm_apply hpn σ hfix (Fin.last t)
    have hidx : (⟨p + (Fin.last t).val, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp [Fin.last]; omega)
    rw [hidx, hlast] at hadd
    exact hadd.symm
  · intro i hi₁ hi₂
    let k : Fin (t + 1) := ⟨i.val - p, by omega⟩
    have hstep : (tailPerm hpn σ hfix ⟨k.val + 1, by dsimp [k]; omega⟩).val <
        (tailPerm hpn σ hfix k).val :=
      Fin.lt_def.mp (hdec k (by dsimp [k]; omega) (by dsimp [k]; omega))
    have ha := add_val_tailPerm_apply hpn σ hfix ⟨k.val + 1, by dsimp [k]; omega⟩
    have hb := add_val_tailPerm_apply hpn σ hfix k
    have hia : (⟨p + (⟨k.val + 1, by dsimp [k]; omega⟩ : Fin (t + 1)).val, by omega⟩ : Fin n) =
        ⟨i.val + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
    have hib : (⟨p + k.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [k]; omega)
    rw [hia] at ha; rw [hib] at hb
    exact Fin.lt_def.mpr (by omega)

/-- For `3 ≤ t` and any $t$-balanced code `C ⊆ Perm (Fin n)` containing `1`, the codewords
`σ_t = balancedPrefixCodeword hC le_rfl` and
`σ_{t - 2} = balancedPrefixCodeword hC (Nat.sub_le t 2)` lie at exact Kendall-$\tau$ distance
`2 * t - 4`. -/
theorem kendallTauDist_balancedPrefixCodeword_top_sub_two {n t : ℕ} (ht : 3 ≤ t)
    {C : Finset (Perm (Fin n))} (hC : IsTBalancedCode t C) (h1 : (1 : Perm (Fin n)) ∈ C) :
    kendallTauDist (balancedPrefixCodeword hC (le_rfl : t ≤ t))
        (balancedPrefixCodeword hC (Nat.sub_le t 2)) = 2 * t - 4 := by
  have hlt : t < n := hC.lt_length
  set p := n - t - 1
  have hpn : p + (t + 1) = n := by omega
  set σt := balancedPrefixCodeword hC (le_rfl : t ≤ t)
  set σt2 := balancedPrefixCodeword hC (Nat.sub_le t 2)
  have hfix_t : ∀ i : Fin n, i.val < p → σt i = i :=
    fun _ hi ↦ balancedPrefixCodeword_apply_lt hC le_rfl hi
  have hfix_t2 : ∀ i : Fin n, i.val < p → σt2 i = i :=
    fun _ hi ↦ balancedPrefixCodeword_apply_lt hC (Nat.sub_le t 2) hi
  have hpt : (σt ⟨p, by omega⟩).val = p + t := val_balancedPrefixCodeword_apply_pivot hC le_rfl
  have hpt2 : (σt2 ⟨p, by omega⟩).val = p + (t - 2) :=
    val_balancedPrefixCodeword_apply_pivot hC (Nat.sub_le t 2)
  obtain ⟨hlast_t, hdec_t⟩ := tailPerm_balancedPrefixCodeword_spec hC h1 (by omega) le_rfl
  obtain ⟨hlast_t2, hdec_t2⟩ :=
    tailPerm_balancedPrefixCodeword_spec hC h1 (by omega) (Nat.sub_le t 2)
  let ρt : Perm (Fin (t + 1)) := tailPerm hpn σt hfix_t
  let ρt2 : Perm (Fin (t + 1)) := tailPerm hpn σt2 hfix_t2
  have hρt_zero : ρt 0 = extremalTopPerm t (by omega) 0 := by
    apply Fin.ext; rw [extremalTopPerm_zero (by omega)]; dsimp only [ρt]; rw [val_tailPerm_apply]
    have h0_eq : (⟨p + (0 : Fin (t + 1)).val, by omega⟩ : Fin n) = ⟨p, by omega⟩ := Fin.ext rfl
    rw [h0_eq, hpt]; omega
  have hρt_last : ρt (Fin.last t) = extremalTopPerm t (by omega) (Fin.last t) :=
    Fin.ext (by rw [extremalTopPerm_last (by omega), hlast_t])
  have hρt_eq : ρt = extremalTopPerm t (by omega) :=
    eq_of_strictAnti_middle hρt_zero hρt_last hdec_t (extremalTopPerm_strictAnti (by omega))
  let δ := bombDelta t
  let η : Perm (Fin (t + 1)) := extremalTopPerm t (by omega) * δ
  obtain ⟨_, h1v, h2v, _⟩ := fin_val_one_two ht
  have hη_zero : ρt2 0 = η 0 := by
    apply Fin.ext; dsimp only [η, δ, ρt2]
    rw [Perm.mul_apply, bombDelta_apply_zero ht,
      extremalTopPerm_mid (by omega) (by rw [h1v]) (by rw [h1v]; omega), val_tailPerm_apply]
    have h0_eq : (⟨p + (0 : Fin (t + 1)).val, by omega⟩ : Fin n) = ⟨p, by omega⟩ := Fin.ext rfl
    rw [h0_eq, hpt2]; dsimp only; rw [h1v]; omega
  have hη_last : ρt2 (Fin.last t) = η (Fin.last t) := by
    apply Fin.ext; dsimp only [η, δ]
    rw [Perm.mul_apply, bombDelta_apply_last ht,
      extremalTopPerm_mid (by omega) (by rw [h2v]; omega) (by rw [h2v]; omega), hlast_t2]
    dsimp only; rw [h2v]; omega
  have hη_dec : ∀ i : Fin (t + 1), 1 ≤ i.val → ∀ hi : i.val + 2 < t + 1,
      η ⟨i.val + 1, by omega⟩ < η i := by
    intro i hi₁ hi₂; dsimp only [η, δ]; rw [Perm.mul_apply, Perm.mul_apply, Fin.lt_def]
    by_cases hi1 : i.val = 1
    · have hi_eq : i = 1 := Fin.ext (by rw [h1v]; exact hi1)
      have his_eq : (⟨i.val + 1, by omega⟩ : Fin (t + 1)) = 2 :=
        Fin.ext (by rw [h2v]; dsimp; omega)
      rw [show bombDelta t i = 0 by rw [hi_eq, bombDelta_apply_one ht],
        show bombDelta t ⟨i.val + 1, by omega⟩ = Fin.last t by rw [his_eq, bombDelta_apply_two ht],
        extremalTopPerm_zero (by omega), extremalTopPerm_last (by omega)]
      dsimp only; omega
    · by_cases hi2 : i.val = 2
      · have hi_eq : i = 2 := Fin.ext (by rw [h2v]; exact hi2)
        rw [show bombDelta t i = Fin.last t by rw [hi_eq, bombDelta_apply_two ht],
          bombDelta_apply_mid ht (by dsimp; omega) (by dsimp; omega),
          extremalTopPerm_last (by omega),
          extremalTopPerm_mid (by omega) (by dsimp; omega) (by dsimp; omega)]
        dsimp only; omega
      · rw [bombDelta_apply_mid ht (by dsimp; omega) (by dsimp; omega),
          bombDelta_apply_mid ht (by omega) (by omega),
          extremalTopPerm_mid (by omega) (by dsimp; omega) (by dsimp; omega),
          extremalTopPerm_mid (by omega) (by omega) (by omega)]
        dsimp only; omega
  have hρt2_eq : ρt2 = η := eq_of_strictAnti_middle hη_zero hη_last hdec_t2 hη_dec
  rw [kendallTauDist_comm, ← kendallTauDist_tailPerm hpn hfix_t2 hfix_t]
  change kendallTauDist ρt2 ρt = 2 * t - 4
  rw [hρt_eq, hρt2_eq, kendallTauDist_eq_card_inversions]
  dsimp only [η]
  rw [show (extremalTopPerm t (by omega))⁻¹ * (extremalTopPerm t (by omega) * δ) = δ by simp,
    ← kendallWeight_eq_card_inversions]
  exact kendallWeight_bombDelta ht

/-- For `3 ≤ t` and any $t$-balanced code `C ⊆ Perm (Fin n)` containing `1`,
`kendallTauDist σ_t σ_{t - 2} < t.choose 2 + 1`. -/
theorem kendallTauDist_balancedPrefixCodeword_top_sub_two_lt {n t : ℕ} (ht : 3 ≤ t)
    {C : Finset (Perm (Fin n))} (hC : IsTBalancedCode t C) (h1 : (1 : Perm (Fin n)) ∈ C) :
    kendallTauDist (balancedPrefixCodeword hC (le_rfl : t ≤ t))
        (balancedPrefixCodeword hC (Nat.sub_le t 2)) < t.choose 2 + 1 := by
  rw [kendallTauDist_balancedPrefixCodeword_top_sub_two ht hC h1]
  exact two_mul_sub_four_lt_choose_add_one ht

/-- For every `n : ℕ` and `3 ≤ t`, there exists no $t$-balanced code `C ⊆ Perm (Fin n)`. -/
theorem not_isTBalancedCode_of_three_le {n t : ℕ} (ht : 3 ≤ t)
    (C : Finset (Perm (Fin n))) : ¬ IsTBalancedCode t C := by
  intro hC
  have hlt : t < n := hC.lt_length
  have h2C : 2 ≤ C.card := (isTBalancedCode_iff.mp hC).1
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  let C' : Finset (Perm (Fin n)) := C.map (Equiv.mulLeft σ₀⁻¹).toEmbedding
  have hC' : IsTBalancedCode t C' := hC.map_mulLeft σ₀⁻¹
  have h1 : (1 : Perm (Fin n)) ∈ C' := Finset.mem_map.mpr ⟨σ₀, hσ₀, by simp⟩
  set σt := balancedPrefixCodeword hC' (le_rfl : t ≤ t)
  set σt2 := balancedPrefixCodeword hC' (Nat.sub_le t 2)
  have hne : σt ≠ σt2 := by
    intro hc
    have hpt := val_balancedPrefixCodeword_apply_pivot hC' (le_rfl : t ≤ t)
    have hpt2 := val_balancedPrefixCodeword_apply_pivot hC' (Nat.sub_le t 2)
    have hv := congrArg (fun τ : Perm (Fin n) ↦ (τ ⟨n - t - 1, by omega⟩).val) hc
    dsimp only [σt, σt2] at hv
    rw [hpt, hpt2] at hv
    omega
  have hmin := codeMinKendallDist_le_of_ne
    (balancedPrefixCodeword_mem hC' le_rfl)
    (balancedPrefixCodeword_mem hC' (Nat.sub_le t 2)) hne
  rw [codeMinKendallDist_eq_choose_add_one hC'] at hmin
  have hlt_dist := kendallTauDist_balancedPrefixCodeword_top_sub_two_lt ht hC' h1
  omega

end NonexistenceThreeLe

end Papers.arxiv_2405_14228
