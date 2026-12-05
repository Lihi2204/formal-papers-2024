module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brigt Håvardstun, Jan Kratochvíl, Joakim
   Sunde, Jan Arne Telle, "On a Combinatorial Problem Arising in Machine Teaching",
   arXiv:2402.04907, https://arxiv.org/abs/2402.04907. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04907.Basic
public import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.SpecialBijection

/-!
# Hamming-Weight Bijections in Section 4

This module formalizes the Hamming-weight bijection machinery from Section 4 of *On a Combinatorial
Problem Arising in Machine Teaching* (`arXiv:2402.04907`): Graham's interval bijection lemma, the
reverse-triangle inequality for binary Hamming weight under subtraction, and the shifted-interval
Hamming-weight bijection for `t ∈ {1, 2}` together with an explicit counterexample showing that the
paper's general statement for arbitrary `t ≥ 1` fails.

## Main declarations

* `Papers.arxiv_2402_04907.graham_bijection_Ico`, `Papers.arxiv_2402_04907.graham_bijection`:
  Graham's popcount-nondecreasing bijections `[0, length) ≃ [s, s + length)` and
  `[0, r] ≃ [s, s + r]`.
* `Papers.arxiv_2402_04907.hammingWeight_shift_bijection_Ico`,
  `Papers.arxiv_2402_04907.hammingWeight_shift_bijection_of_le_two`,
  `Papers.arxiv_2402_04907.hammingWeight_shift_bijection_of_le_two_popcount`,
  `Papers.arxiv_2402_04907.hammingWeight_shift_bijection_one`,
  `Papers.arxiv_2402_04907.hammingWeight_shift_bijection_two`: shifted-interval Hamming-weight
  bijections `[s, s + r - 1] ≃ [s - (r + t - 1), s - t]` for `t = 1` and `t = 2` with
  `|θ(x)| ≥ |x| - 1`.
* `Papers.arxiv_2402_04907.not_hammingWeight_shift_bijection_general`,
  `Papers.arxiv_2402_04907.not_forall_hammingWeight_shift_bijection`: explicit counterexample at
  `(s, r, t) = (5, 2, 4)` refuting the general `t ≥ 1` statement.

## Source correspondence

* `main.tex`:
  * `\label{graham}` — `graham_bijection_Ico`, `graham_bijection`.
  * `\label{number_theory}` — `hammingWeight_shift_bijection_of_le_two`,
    `hammingWeight_shift_bijection_one`, `hammingWeight_shift_bijection_two`,
    `not_hammingWeight_shift_bijection_general`.

## Formalization Notes

* In `\label{graham}` (`main.tex`), the hypothesis introduces
  "Let $s, t$ be non-negative integers" while the conclusion uses $s$ and $r$.
* In `\label{number_theory}` (`main.tex`), the lemma is stated for
  all integers $r, t \ge 1$ and $s \ge r + t - 1$. That general statement is false: at
  $(s, r, t) = (5, 2, 4)$, the hypotheses $r, t \ge 1$ and $s \ge r + t - 1$ hold, every element of
  $T = [5, 6]$ satisfies $|x| - |4| = 2 - 1 = 1$, yet $0 \in B = [0, 1]$ has $|0| = 0 < 1$
  (`not_hammingWeight_shift_bijection_general`). In Case 1 of the proof, when a power of two $2^m$
  lies strictly in the gap $(s - t, s)$ between $B$ and $T$, the bottom row of $T_1 = M_T$ is $s >
  2^m$ rather than $10\dots 0$, so dropping the leading column does not count from $0$. For
  $t \in \{1, 2\}$ (the only values invoked later in `\label{finally}`), the statement holds and is
  proved constructively in `hammingWeight_shift_bijection_of_le_two`.
-/

@[expose] public section

namespace Papers.arxiv_2402_04907

open PaperLib

section GrahamsLemma

/-- Graham's interval bijection on half-open intervals: for all `s, length : ℕ`, there exists a
bijection `θ : Finset.Ico 0 length ≃ Finset.Ico s (s + length)` satisfying
`k.1.popcount ≤ (θ k).1.popcount` for all `k`. -/
theorem graham_bijection_Ico (s length : ℕ) :
    ∃ θ : Finset.Ico 0 length ≃ Finset.Ico s (s + length),
      ∀ k : Finset.Ico 0 length, k.1.popcount ≤ (θ k).1.popcount := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨Equiv.subtypeEquivRight (fun k ↦ by simp), fun k ↦ le_rfl⟩
  · obtain ⟨P, hP⟩ := Nat.exists_isSpecialBijection_zero (j₀ := s) (s := length) hs
    let e : Finset.Ico 0 length ≃ Finset.Ico 0 (0 + length) :=
      Equiv.subtypeEquivRight (fun k ↦ by simp)
    refine ⟨e.trans P, fun k ↦ ?_⟩
    exact (Nat.isSpecialBijection_iff.mp hP).1 (e k)

/-- Graham's interval bijection on closed intervals: for all `s, r : ℕ`, there exists a bijection
`θ : Finset.Icc 0 r ≃ Finset.Icc s (s + r)` satisfying `k.1.popcount ≤ (θ k).1.popcount` for all
`k`. -/
theorem graham_bijection (s r : ℕ) :
    ∃ θ : Finset.Icc 0 r ≃ Finset.Icc s (s + r),
      ∀ k : Finset.Icc 0 r, k.1.popcount ≤ (θ k).1.popcount := by
  obtain ⟨θ₀, hθ₀⟩ := graham_bijection_Ico s (r + 1)
  let eL : Finset.Icc 0 r ≃ Finset.Ico 0 (r + 1) :=
    Equiv.subtypeEquivRight (fun k ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico]; omega)
  let eR : Finset.Ico s (s + (r + 1)) ≃ Finset.Icc s (s + r) :=
    Equiv.subtypeEquivRight (fun k ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
  refine ⟨(eL.trans θ₀).trans eR, fun k ↦ ?_⟩
  exact hθ₀ (eL k)

end GrahamsLemma

section ReverseTriangle

private lemma popcount_le_popcount_sub_add {x t : ℕ} (ht : t ≤ x) :
    x.popcount ≤ (x - t).popcount + t.popcount := by
  have h := Nat.popcount_add_le (x - t) t
  rwa [Nat.sub_add_cancel ht] at h

end ReverseTriangle

section ShiftedBijection

private lemma shift_base_one {s t : ℕ} (ht : t = 1 ∨ t = 2) (hs : 1 + t - 1 ≤ s) :
    ∃ θ : Finset.Ico s (s + 1) ≃ Finset.Ico (s - (1 + t - 1)) (s - t + 1),
      ∀ x, x.1.popcount ≤ (θ x).1.popcount + 1 := by
  let θ : Finset.Ico s (s + 1) ≃ Finset.Ico (s - (1 + t - 1)) (s - t + 1) :=
    { toFun := fun x ↦ ⟨x.1 - t, Finset.mem_Ico.mpr ⟨by
        have hx := Finset.mem_Ico.mp x.2; omega, by
        have hx := Finset.mem_Ico.mp x.2; omega⟩⟩
      invFun := fun y ↦ ⟨y.1 + t, Finset.mem_Ico.mpr ⟨by
        have hy := Finset.mem_Ico.mp y.2; omega, by
        have hy := Finset.mem_Ico.mp y.2; omega⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hx := Finset.mem_Ico.mp x.2
        dsimp only
        omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hy := Finset.mem_Ico.mp y.2
        dsimp only
        omega }
  refine ⟨θ, fun x ↦ ?_⟩
  have htx : t ≤ x.1 := by
    have hx := (Finset.mem_Ico.mp x.2).1
    omega
  have htp : t.popcount = 1 := by
    rcases ht with rfl | rfl
    · exact Nat.popcount_one
    · simpa using Nat.popcount_two_pow 1
  have hsub := popcount_le_popcount_sub_add htx
  rw [htp] at hsub
  exact hsub

private lemma shift_upper_case {m s r t : ℕ} (hr : 1 ≤ r) (hs : r + t - 1 ≤ s) (ht1 : 1 ≤ t)
    (hpw : 2 ^ m ≤ s - (r + t - 1)) (hupper : s + r ≤ 2 * 2 ^ m)
    (θ' : Finset.Ico (s - 2 ^ m) (s - 2 ^ m + r) ≃
      Finset.Ico (s - 2 ^ m - (r + t - 1)) (s - 2 ^ m - t + 1))
    (hθ' : ∀ u, u.1.popcount ≤ (θ' u).1.popcount + 1) :
    ∃ θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1),
      ∀ x, x.1.popcount ≤ (θ x).1.popcount + 1 := by
  have hx_mem : ∀ x : Finset.Ico s (s + r),
      x.1 - 2 ^ m ∈ Finset.Ico (s - 2 ^ m) (s - 2 ^ m + r) := by
    intro x
    have hx := Finset.mem_Ico.mp x.2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hy_mem : ∀ y : Finset.Ico (s - (r + t - 1)) (s - t + 1),
      y.1 - 2 ^ m ∈ Finset.Ico (s - 2 ^ m - (r + t - 1)) (s - 2 ^ m - t + 1) := by
    intro y
    have hy := Finset.mem_Ico.mp y.2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1) :=
    { toFun := fun x ↦ ⟨2 ^ m + (θ' ⟨x.1 - 2 ^ m, hx_mem x⟩).1, Finset.mem_Ico.mpr ⟨by
        have hp := (Finset.mem_Ico.mp (θ' ⟨x.1 - 2 ^ m, hx_mem x⟩).2).1; omega, by
        have hp := (Finset.mem_Ico.mp (θ' ⟨x.1 - 2 ^ m, hx_mem x⟩).2).2; omega⟩⟩
      invFun := fun y ↦ ⟨2 ^ m + (θ'.symm ⟨y.1 - 2 ^ m, hy_mem y⟩).1, Finset.mem_Ico.mpr ⟨by
        have hp := (Finset.mem_Ico.mp (θ'.symm ⟨y.1 - 2 ^ m, hy_mem y⟩).2).1; omega, by
        have hp := (Finset.mem_Ico.mp (θ'.symm ⟨y.1 - 2 ^ m, hy_mem y⟩).2).2; omega⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        dsimp only
        have hsub : ∀ h, (⟨2 ^ m + (θ' ⟨x.1 - 2 ^ m, hx_mem x⟩).1 - 2 ^ m, h⟩ :
            Finset.Ico (s - 2 ^ m - (r + t - 1)) (s - 2 ^ m - t + 1)) =
            θ' ⟨x.1 - 2 ^ m, hx_mem x⟩ := fun _ ↦ by
          apply Subtype.ext
          dsimp only
          omega
        rw [hsub, θ'.symm_apply_apply]
        have hx := (Finset.mem_Ico.mp x.2).1
        dsimp only
        omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        have hsub : ∀ h, (⟨2 ^ m + (θ'.symm ⟨y.1 - 2 ^ m, hy_mem y⟩).1 - 2 ^ m, h⟩ :
            Finset.Ico (s - 2 ^ m) (s - 2 ^ m + r)) =
            θ'.symm ⟨y.1 - 2 ^ m, hy_mem y⟩ := fun _ ↦ by
          apply Subtype.ext
          dsimp only
          omega
        rw [hsub, θ'.apply_symm_apply]
        have hy := (Finset.mem_Ico.mp y.2).1
        dsimp only
        omega }
  refine ⟨θ, fun x ↦ ?_⟩
  let u : Finset.Ico (s - 2 ^ m) (s - 2 ^ m + r) := ⟨x.1 - 2 ^ m, hx_mem x⟩
  have hu_lt : u.1 < 2 ^ m := by
    have hu := (Finset.mem_Ico.mp u.2).2
    omega
  have hv_lt : (θ' u).1 < 2 ^ m := by
    have hv := (Finset.mem_Ico.mp (θ' u).2).2
    omega
  have hx_eq : x.1 = 2 ^ m + u.1 := by
    have hx := (Finset.mem_Ico.mp x.2).1
    dsimp only [u]
    omega
  have hθx_eq : (θ x).1 = 2 ^ m + (θ' u).1 := rfl
  rw [hx_eq, hθx_eq, Nat.popcount_two_pow_add hu_lt, Nat.popcount_two_pow_add hv_lt]
  have hle := hθ' u
  omega

private lemma shift_split_top_case {m s r t : ℕ} (hs : r + t - 1 ≤ s) (ht1 : 1 ≤ t)
    (hs_lt : s < 2 ^ m) (hm_le : 2 ^ m ≤ s + r - 1) (hupper : s + r ≤ 2 * 2 ^ m)
    (θ₂ : Finset.Ico s (s + (2 ^ m - s)) ≃
      Finset.Ico (s - ((2 ^ m - s) + t - 1)) (s - t + 1))
    (hθ₂ : ∀ x, x.1.popcount ≤ (θ₂ x).1.popcount + 1)
    (P : Finset.Ico 0 (r - (2 ^ m - s)) ≃
      Finset.Ico (s - (r + t - 1)) (s - (r + t - 1) + (r - (2 ^ m - s))))
    (hP : ∀ u, u.1.popcount ≤ (P u).1.popcount) :
    ∃ θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1),
      ∀ x, x.1.popcount ≤ (θ x).1.popcount + 1 := by
  let d : ℕ := 2 ^ m - s
  let c : ℕ := r - d
  let j₀ : ℕ := s - (r + t - 1)
  have hcut_eq : j₀ + c = s - (d + t - 1) := by omega
  have hx_lo : ∀ x : ℕ, s ≤ x → x < 2 ^ m → x ∈ Finset.Ico s (s + d) := fun x h1 h2 ↦
    Finset.mem_Ico.mpr ⟨h1, by omega⟩
  have hx_hi : ∀ x : ℕ, 2 ^ m ≤ x → x < s + r → x - 2 ^ m ∈ Finset.Ico 0 c := fun x h1 h2 ↦
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hy_lo : ∀ y : ℕ, j₀ ≤ y → y < j₀ + c → y ∈ Finset.Ico j₀ (j₀ + c) := fun y h1 h2 ↦
    Finset.mem_Ico.mpr ⟨h1, h2⟩
  have hy_hi : ∀ y : ℕ, j₀ + c ≤ y → y < s - t + 1 →
      y ∈ Finset.Ico (s - (d + t - 1)) (s - t + 1) := fun y h1 h2 ↦
    Finset.mem_Ico.mpr ⟨by omega, h2⟩
  let fVal : Finset.Ico s (s + r) → ℕ := fun x ↦
    if hx : x.1 < 2 ^ m then
      (θ₂ ⟨x.1, hx_lo x.1 (Finset.mem_Ico.mp x.2).1 hx⟩).1
    else
      (P ⟨x.1 - 2 ^ m, hx_hi x.1 (Nat.le_of_not_lt hx) (Finset.mem_Ico.mp x.2).2⟩).1
  have hfMem : ∀ x, fVal x ∈ Finset.Ico j₀ (s - t + 1) := by
    intro x
    have hx := Finset.mem_Ico.mp x.2
    dsimp only [fVal]
    split_ifs with hlt
    · have hp := Finset.mem_Ico.mp (θ₂ ⟨x.1, hx_lo x.1 hx.1 hlt⟩).2
      exact Finset.mem_Ico.mpr ⟨by omega, hp.2⟩
    · have hp := Finset.mem_Ico.mp
        (P ⟨x.1 - 2 ^ m, hx_hi x.1 (Nat.le_of_not_lt hlt) hx.2⟩).2
      exact Finset.mem_Ico.mpr ⟨hp.1, by omega⟩
  let gVal : Finset.Ico j₀ (s - t + 1) → ℕ := fun y ↦
    if hy : y.1 < j₀ + c then
      2 ^ m + (P.symm ⟨y.1, hy_lo y.1 (Finset.mem_Ico.mp y.2).1 hy⟩).1
    else
      (θ₂.symm ⟨y.1, hy_hi y.1 (Nat.le_of_not_lt hy) (Finset.mem_Ico.mp y.2).2⟩).1
  have hgMem : ∀ y, gVal y ∈ Finset.Ico s (s + r) := by
    intro y
    have hy := Finset.mem_Ico.mp y.2
    dsimp only [gVal]
    split_ifs with hlt
    · have hp := Finset.mem_Ico.mp (P.symm ⟨y.1, hy_lo y.1 hy.1 hlt⟩).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have hp := Finset.mem_Ico.mp (θ₂.symm ⟨y.1, hy_hi y.1 (Nat.le_of_not_lt hlt) hy.2⟩).2
      exact Finset.mem_Ico.mpr ⟨hp.1, by omega⟩
  let θ : Finset.Ico s (s + r) ≃ Finset.Ico j₀ (s - t + 1) :=
    { toFun := fun x ↦ ⟨fVal x, hfMem x⟩
      invFun := fun y ↦ ⟨gVal y, hgMem y⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hx := Finset.mem_Ico.mp x.2
        change gVal ⟨fVal x, hfMem x⟩ = x.1
        dsimp only [gVal]
        by_cases hlt : x.1 < 2 ^ m
        · let x₀ : Finset.Ico s (s + d) := ⟨x.1, hx_lo x.1 hx.1 hlt⟩
          have hf_eq : fVal x = (θ₂ x₀).1 := by simp [fVal, hlt, x₀]
          have hp1 := (Finset.mem_Ico.mp (θ₂ x₀).2).1
          split_ifs with hy
          · exfalso; omega
          · have hsub : (⟨fVal x, hy_hi (fVal x) (Nat.le_of_not_lt hy)
                (Finset.mem_Ico.mp (hfMem x)).2⟩ :
                Finset.Ico (s - (d + t - 1)) (s - t + 1)) = θ₂ x₀ :=
              Subtype.ext hf_eq
            rw [hsub, θ₂.symm_apply_apply]
        · let u : Finset.Ico 0 c := ⟨x.1 - 2 ^ m, hx_hi x.1 (Nat.le_of_not_lt hlt) hx.2⟩
          have hf_eq : fVal x = (P u).1 := by simp [fVal, hlt, u]
          have hp2 := (Finset.mem_Ico.mp (P u).2).2
          split_ifs with hy
          · have hsub : (⟨fVal x, hy_lo (fVal x) (Finset.mem_Ico.mp (hfMem x)).1 hy⟩ :
                Finset.Ico j₀ (j₀ + c)) = P u :=
              Subtype.ext hf_eq
            rw [hsub, P.symm_apply_apply]
            change 2 ^ m + (x.1 - 2 ^ m) = x.1
            omega
          · exfalso; omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hy := Finset.mem_Ico.mp y.2
        change fVal ⟨gVal y, hgMem y⟩ = y.1
        dsimp only [fVal]
        by_cases hlt : y.1 < j₀ + c
        · let y₀ : Finset.Ico j₀ (j₀ + c) := ⟨y.1, hy_lo y.1 hy.1 hlt⟩
          have hg_eq : gVal y = 2 ^ m + (P.symm y₀).1 := by simp [gVal, hlt, y₀]
          have hp := Finset.mem_Ico.mp (P.symm y₀).2
          split_ifs with hx
          · exfalso; omega
          · have hsub : (⟨gVal y - 2 ^ m, hx_hi (gVal y) (Nat.le_of_not_lt hx)
                (Finset.mem_Ico.mp (hgMem y)).2⟩ : Finset.Ico 0 c) = P.symm y₀ := by
              apply Subtype.ext
              dsimp only
              omega
            rw [hsub, P.apply_symm_apply]
        · let y₁ : Finset.Ico (s - (d + t - 1)) (s - t + 1) :=
            ⟨y.1, hy_hi y.1 (Nat.le_of_not_lt hlt) hy.2⟩
          have hg_eq : gVal y = (θ₂.symm y₁).1 := by simp [gVal, hlt, y₁]
          have hp2 := (Finset.mem_Ico.mp (θ₂.symm y₁).2).2
          split_ifs with hx
          · have hsub : (⟨gVal y, hx_lo (gVal y) (Finset.mem_Ico.mp (hgMem y)).1 hx⟩ :
                Finset.Ico s (s + d)) = θ₂.symm y₁ :=
              Subtype.ext hg_eq
            rw [hsub, θ₂.apply_symm_apply]
          · exfalso; omega }
  refine ⟨θ, fun x ↦ ?_⟩
  have hx := Finset.mem_Ico.mp x.2
  change x.1.popcount ≤ (fVal x).popcount + 1
  dsimp only [fVal]
  split_ifs with hlt
  · exact hθ₂ ⟨x.1, hx_lo x.1 hx.1 hlt⟩
  · let u : Finset.Ico 0 c := ⟨x.1 - 2 ^ m, hx_hi x.1 (Nat.le_of_not_lt hlt) hx.2⟩
    have hu_lt : u.1 < 2 ^ m := by
      have hu := (Finset.mem_Ico.mp u.2).2
      omega
    have hx_eq : x.1 = 2 ^ m + u.1 := by
      dsimp only [u]
      omega
    have hle := hP u
    have hxpop : x.1.popcount = 1 + u.1.popcount := by
      rw [hx_eq, Nat.popcount_two_pow_add hu_lt]
    change x.1.popcount ≤ (P u).1.popcount + 1
    omega

private lemma shift_eq_pow_case {m s r t : ℕ} (hr : 1 ≤ r) (hs : r + t - 1 ≤ s) (ht1 : 1 ≤ t)
    (hs_eq : s = 2 ^ m) (hupper : s + r ≤ 2 * 2 ^ m)
    (P : Finset.Ico 0 r ≃ Finset.Ico (s - (r + t - 1)) (s - (r + t - 1) + r))
    (hP : ∀ u, u.1.popcount ≤ (P u).1.popcount) :
    ∃ θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1),
      ∀ x, x.1.popcount ≤ (θ x).1.popcount + 1 := by
  have hx_mem : ∀ x : Finset.Ico s (s + r), x.1 - 2 ^ m ∈ Finset.Ico 0 r := by
    intro x
    have hx := Finset.mem_Ico.mp x.2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hy_mem : ∀ y : Finset.Ico (s - (r + t - 1)) (s - t + 1),
      y.1 ∈ Finset.Ico (s - (r + t - 1)) (s - (r + t - 1) + r) := by
    intro y
    have hy := Finset.mem_Ico.mp y.2
    exact Finset.mem_Ico.mpr ⟨hy.1, by omega⟩
  let θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1) :=
    { toFun := fun x ↦ ⟨(P ⟨x.1 - 2 ^ m, hx_mem x⟩).1, Finset.mem_Ico.mpr ⟨by
        have hp := (Finset.mem_Ico.mp (P ⟨x.1 - 2 ^ m, hx_mem x⟩).2).1; exact hp, by
        have hp := (Finset.mem_Ico.mp (P ⟨x.1 - 2 ^ m, hx_mem x⟩).2).2; omega⟩⟩
      invFun := fun y ↦ ⟨2 ^ m + (P.symm ⟨y.1, hy_mem y⟩).1, Finset.mem_Ico.mpr ⟨by
        omega, by
        have hp := (Finset.mem_Ico.mp (P.symm ⟨y.1, hy_mem y⟩).2).2; omega⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        dsimp only
        have hsub : ∀ h, (⟨(P ⟨x.1 - 2 ^ m, hx_mem x⟩).1, h⟩ :
            Finset.Ico (s - (r + t - 1)) (s - (r + t - 1) + r)) =
            P ⟨x.1 - 2 ^ m, hx_mem x⟩ := fun _ ↦ Subtype.ext rfl
        rw [hsub, P.symm_apply_apply]
        have hx := (Finset.mem_Ico.mp x.2).1
        dsimp only
        omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        have hsub : ∀ h, (⟨2 ^ m + (P.symm ⟨y.1, hy_mem y⟩).1 - 2 ^ m, h⟩ :
            Finset.Ico 0 r) = P.symm ⟨y.1, hy_mem y⟩ := fun _ ↦ by
          apply Subtype.ext
          dsimp only
          omega
        rw [hsub, P.apply_symm_apply] }
  refine ⟨θ, fun x ↦ ?_⟩
  let u : Finset.Ico 0 r := ⟨x.1 - 2 ^ m, hx_mem x⟩
  have hu_lt : u.1 < 2 ^ m := by
    have hu := (Finset.mem_Ico.mp u.2).2
    omega
  have hx_eq : x.1 = 2 ^ m + u.1 := by
    have hx := (Finset.mem_Ico.mp x.2).1
    dsimp only [u]
    omega
  have hle := hP u
  change x.1.popcount ≤ (P u).1.popcount + 1
  rw [hx_eq, Nat.popcount_two_pow_add hu_lt]
  omega

private lemma shift_gap_case {m s r t : ℕ} (ht : t = 1 ∨ t = 2) (hr : 2 ≤ r)
    (hs : r + t - 1 ≤ s) (hgap : s - t < 2 ^ m) (hlt : 2 ^ m < s)
    (hhigh : s + r - 1 < 2 * 2 ^ m)
    (ψ : Finset.Ico 0 r ≃ Finset.Ico (2 ^ m - 1 - r) (2 ^ m - 1 - r + r))
    (hψ : ∀ v, v.1.popcount ≤ (ψ v).1.popcount) :
    ∃ θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1),
      ∀ x, x.1.popcount ≤ (θ x).1.popcount + 1 := by
  have ht2 : t = 2 := by rcases ht with rfl | rfl <;> omega
  subst ht2
  have hs_eq : s = 2 ^ m + 1 := by omega
  have hr_lt : r < 2 ^ m := by omega
  have hpow_ge : 2 ≤ 2 ^ m := by omega
  have hw_mem : ∀ x : ℕ, s ≤ x → x < s + r →
      2 ^ m - 1 - (x - 2 ^ m) ∈ Finset.Ico (2 ^ m - 1 - r) (2 ^ m - 1 - r + r) := by
    intro x h1 h2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hv_mem : ∀ y : ℕ, s - (r + 2 - 1) ≤ y → y < s - 2 + 1 →
      2 ^ m - 1 - y ∈ Finset.Ico 0 r := by
    intro y h1 h2
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + 2 - 1)) (s - 2 + 1) :=
    { toFun := fun x ↦ ⟨2 ^ m - 1 - (ψ.symm ⟨2 ^ m - 1 - (x.1 - 2 ^ m),
        hw_mem x.1 (Finset.mem_Ico.mp x.2).1 (Finset.mem_Ico.mp x.2).2⟩).1, by
        have hv := Finset.mem_Ico.mp (ψ.symm ⟨2 ^ m - 1 - (x.1 - 2 ^ m),
          hw_mem x.1 (Finset.mem_Ico.mp x.2).1 (Finset.mem_Ico.mp x.2).2⟩).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      invFun := fun y ↦ ⟨2 ^ m + (2 ^ m - 1 - (ψ ⟨2 ^ m - 1 - y.1,
        hv_mem y.1 (Finset.mem_Ico.mp y.2).1 (Finset.mem_Ico.mp y.2).2⟩).1), by
        have hw := Finset.mem_Ico.mp (ψ ⟨2 ^ m - 1 - y.1,
          hv_mem y.1 (Finset.mem_Ico.mp y.2).1 (Finset.mem_Ico.mp y.2).2⟩).2
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        dsimp only
        have hx := Finset.mem_Ico.mp x.2
        let w : Finset.Ico (2 ^ m - 1 - r) (2 ^ m - 1 - r + r) :=
          ⟨2 ^ m - 1 - (x.1 - 2 ^ m), hw_mem x.1 hx.1 hx.2⟩
        let v := ψ.symm w
        have hv2 := (Finset.mem_Ico.mp v.2).2
        have hsub : (⟨2 ^ m - 1 - (2 ^ m - 1 - v.1),
            hv_mem (2 ^ m - 1 - v.1) (by omega) (by omega)⟩ : Finset.Ico 0 r) = v := by
          apply Subtype.ext
          dsimp only
          omega
        rw [hsub]
        have hψv : ψ v = w := ψ.apply_symm_apply w
        rw [hψv]
        dsimp only [w]
        omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        have hy := Finset.mem_Ico.mp y.2
        let v : Finset.Ico 0 r := ⟨2 ^ m - 1 - y.1, hv_mem y.1 hy.1 hy.2⟩
        let w := ψ v
        have hw := Finset.mem_Ico.mp w.2
        have hsub : (⟨2 ^ m - 1 - (2 ^ m + (2 ^ m - 1 - w.1) - 2 ^ m),
            hw_mem (2 ^ m + (2 ^ m - 1 - w.1)) (by omega) (by omega)⟩ :
            Finset.Ico (2 ^ m - 1 - r) (2 ^ m - 1 - r + r)) = w := by
          apply Subtype.ext
          dsimp only
          omega
        rw [hsub]
        have hψw : ψ.symm w = v := ψ.symm_apply_apply v
        rw [hψw]
        dsimp only [v]
        omega }
  refine ⟨θ, fun x ↦ ?_⟩
  have hx := Finset.mem_Ico.mp x.2
  let u : ℕ := x.1 - 2 ^ m
  have hu_lt : u < 2 ^ m := by omega
  let w : Finset.Ico (2 ^ m - 1 - r) (2 ^ m - 1 - r + r) :=
    ⟨2 ^ m - 1 - u, hw_mem x.1 hx.1 hx.2⟩
  let v := ψ.symm w
  have hv_lt : v.1 < 2 ^ m := by
    have hv := (Finset.mem_Ico.mp v.2).2
    omega
  have hle : v.1.popcount ≤ (2 ^ m - 1 - u).popcount := by
    have h1 := hψ v
    have h2 : ψ v = w := ψ.apply_symm_apply w
    simpa [h2, w] using h1
  have hcu := Nat.popcount_two_pow_sub_one_sub hu_lt
  have hcv := Nat.popcount_two_pow_sub_one_sub hv_lt
  have hx_eq : x.1 = 2 ^ m + u := by omega
  change x.1.popcount ≤ (2 ^ m - 1 - v.1).popcount + 1
  rw [hx_eq, Nat.popcount_two_pow_add hu_lt]
  omega

private lemma shift_split_bot_case {m s r t : ℕ} (hs : r + t - 1 ≤ s) (ht1 : 1 ≤ t)
    (hj₀ : s - (r + t - 1) < 2 ^ m) (hpw : 2 ^ m ≤ s - t) (hhigh : s + r - 1 < 2 * 2 ^ m)
    (θ₂ : Finset.Ico s (s + (s - t + 1 - 2 ^ m)) ≃
      Finset.Ico (s - ((s - t + 1 - 2 ^ m) + t - 1)) (s - t + 1))
    (hθ₂ : ∀ x, x.1.popcount ≤ (θ₂ x).1.popcount + 1)
    (P : Finset.Ico 0 (2 ^ m - (s - (r + t - 1))) ≃
      Finset.Ico (2 * 2 ^ m - (s + r)) (2 * 2 ^ m - (s + r) + (2 ^ m - (s - (r + t - 1)))))
    (hP : ∀ u, u.1.popcount ≤ (P u).1.popcount) :
    ∃ θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1),
      ∀ x, x.1.popcount ≤ (θ x).1.popcount + 1 := by
  let c : ℕ := s - t + 1 - 2 ^ m
  let d : ℕ := 2 ^ m - (s - (r + t - 1))
  let k₀ : ℕ := 2 * 2 ^ m - (s + r)
  have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hcut_eq : s - (c + t - 1) = 2 ^ m := by omega
  have hcd_eq : c + d = r := by omega
  have hk₀_eq : k₀ + d = 2 * 2 ^ m - (s + c) := by omega
  have hx_lo : ∀ x : ℕ, s ≤ x → x < s + c → x ∈ Finset.Ico s (s + c) := fun x h1 h2 ↦
    Finset.mem_Ico.mpr ⟨h1, h2⟩
  have hx_hi : ∀ x : ℕ, s + c ≤ x → x < s + r →
      2 * 2 ^ m - 1 - x ∈ Finset.Ico k₀ (k₀ + d) := fun x h1 h2 ↦
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hy_hi : ∀ y : ℕ, 2 ^ m ≤ y → y < s - t + 1 →
      y ∈ Finset.Ico (s - (c + t - 1)) (s - t + 1) := fun y h1 h2 ↦
    Finset.mem_Ico.mpr ⟨by omega, h2⟩
  have hy_lo : ∀ y : ℕ, s - (r + t - 1) ≤ y → y < 2 ^ m →
      2 ^ m - 1 - y ∈ Finset.Ico 0 d := fun y h1 h2 ↦
    Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let fVal : Finset.Ico s (s + r) → ℕ := fun x ↦
    if hx : x.1 < s + c then
      (θ₂ ⟨x.1, hx_lo x.1 (Finset.mem_Ico.mp x.2).1 hx⟩).1
    else
      2 ^ m - 1 - (P.symm ⟨2 * 2 ^ m - 1 - x.1,
        hx_hi x.1 (Nat.le_of_not_lt hx) (Finset.mem_Ico.mp x.2).2⟩).1
  have hfMem : ∀ x, fVal x ∈ Finset.Ico (s - (r + t - 1)) (s - t + 1) := by
    intro x
    have hx := Finset.mem_Ico.mp x.2
    dsimp only [fVal]
    split_ifs with hlt
    · have hp := Finset.mem_Ico.mp (θ₂ ⟨x.1, hx_lo x.1 hx.1 hlt⟩).2
      exact Finset.mem_Ico.mpr ⟨by omega, hp.2⟩
    · have hp := Finset.mem_Ico.mp
        (P.symm ⟨2 * 2 ^ m - 1 - x.1, hx_hi x.1 (Nat.le_of_not_lt hlt) hx.2⟩).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let gVal : Finset.Ico (s - (r + t - 1)) (s - t + 1) → ℕ := fun y ↦
    if hy : 2 ^ m ≤ y.1 then
      (θ₂.symm ⟨y.1, hy_hi y.1 hy (Finset.mem_Ico.mp y.2).2⟩).1
    else
      2 * 2 ^ m - 1 - (P ⟨2 ^ m - 1 - y.1,
        hy_lo y.1 (Finset.mem_Ico.mp y.2).1 (Nat.lt_of_not_ge hy)⟩).1
  have hgMem : ∀ y, gVal y ∈ Finset.Ico s (s + r) := by
    intro y
    have hy := Finset.mem_Ico.mp y.2
    dsimp only [gVal]
    split_ifs with hge
    · have hp := Finset.mem_Ico.mp (θ₂.symm ⟨y.1, hy_hi y.1 hge hy.2⟩).2
      exact Finset.mem_Ico.mpr ⟨hp.1, by omega⟩
    · have hp := Finset.mem_Ico.mp
        (P ⟨2 ^ m - 1 - y.1, hy_lo y.1 hy.1 (Nat.lt_of_not_ge hge)⟩).2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  let θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1) :=
    { toFun := fun x ↦ ⟨fVal x, hfMem x⟩
      invFun := fun y ↦ ⟨gVal y, hgMem y⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have hx := Finset.mem_Ico.mp x.2
        change gVal ⟨fVal x, hfMem x⟩ = x.1
        dsimp only [gVal]
        by_cases hlt : x.1 < s + c
        · let x₀ : Finset.Ico s (s + c) := ⟨x.1, hx_lo x.1 hx.1 hlt⟩
          have hf_eq : fVal x = (θ₂ x₀).1 := by simp [fVal, hlt, x₀]
          have hp1 := (Finset.mem_Ico.mp (θ₂ x₀).2).1
          split_ifs with hy
          · have hsub : (⟨fVal x, hy_hi (fVal x) hy (Finset.mem_Ico.mp (hfMem x)).2⟩ :
                Finset.Ico (s - (c + t - 1)) (s - t + 1)) = θ₂ x₀ :=
              Subtype.ext hf_eq
            rw [hsub, θ₂.symm_apply_apply]
          · exfalso; omega
        · let w : Finset.Ico k₀ (k₀ + d) :=
            ⟨2 * 2 ^ m - 1 - x.1, hx_hi x.1 (Nat.le_of_not_lt hlt) hx.2⟩
          let u := P.symm w
          have hf_eq : fVal x = 2 ^ m - 1 - u.1 := by simp [fVal, hlt, w, u]
          have hu2 := (Finset.mem_Ico.mp u.2).2
          split_ifs with hy
          · exfalso; omega
          · have hsub : (⟨2 ^ m - 1 - fVal x,
                hy_lo (fVal x) (Finset.mem_Ico.mp (hfMem x)).1 (Nat.lt_of_not_ge hy)⟩ :
                Finset.Ico 0 d) = u := by
              apply Subtype.ext
              dsimp only
              omega
            rw [hsub]
            have hpu : P u = w := P.apply_symm_apply w
            rw [hpu]
            dsimp only [w]
            omega
      right_inv := fun y ↦ by
        apply Subtype.ext
        have hy := Finset.mem_Ico.mp y.2
        change fVal ⟨gVal y, hgMem y⟩ = y.1
        dsimp only [fVal]
        by_cases hge : 2 ^ m ≤ y.1
        · let y₀ : Finset.Ico (s - (c + t - 1)) (s - t + 1) := ⟨y.1, hy_hi y.1 hge hy.2⟩
          have hg_eq : gVal y = (θ₂.symm y₀).1 := by simp [gVal, hge, y₀]
          have hp2 := (Finset.mem_Ico.mp (θ₂.symm y₀).2).2
          split_ifs with hx
          · have hsub : (⟨gVal y, hx_lo (gVal y) (Finset.mem_Ico.mp (hgMem y)).1 hx⟩ :
                Finset.Ico s (s + c)) = θ₂.symm y₀ :=
              Subtype.ext hg_eq
            rw [hsub, θ₂.apply_symm_apply]
          · exfalso; omega
        · let u : Finset.Ico 0 d := ⟨2 ^ m - 1 - y.1, hy_lo y.1 hy.1 (Nat.lt_of_not_ge hge)⟩
          let w := P u
          have hg_eq : gVal y = 2 * 2 ^ m - 1 - w.1 := by simp [gVal, hge, u, w]
          have hw := Finset.mem_Ico.mp w.2
          split_ifs with hx
          · exfalso; omega
          · have hsub : (⟨2 * 2 ^ m - 1 - gVal y,
                hx_hi (gVal y) (Nat.le_of_not_lt hx) (Finset.mem_Ico.mp (hgMem y)).2⟩ :
                Finset.Ico k₀ (k₀ + d)) = w := by
              apply Subtype.ext
              dsimp only
              omega
            rw [hsub]
            have hpw : P.symm w = u := P.symm_apply_apply u
            rw [hpw]
            dsimp only [u]
            omega }
  refine ⟨θ, fun x ↦ ?_⟩
  have hx := Finset.mem_Ico.mp x.2
  change x.1.popcount ≤ (fVal x).popcount + 1
  dsimp only [fVal]
  split_ifs with hlt
  · exact hθ₂ ⟨x.1, hx_lo x.1 hx.1 hlt⟩
  · let w : Finset.Ico k₀ (k₀ + d) :=
      ⟨2 * 2 ^ m - 1 - x.1, hx_hi x.1 (Nat.le_of_not_lt hlt) hx.2⟩
    let u := P.symm w
    have hu_lt : u.1 < 2 ^ m := by
      have hu := (Finset.mem_Ico.mp u.2).2
      omega
    have hx_lt : x.1 < 2 ^ (m + 1) := by
      rw [pow_succ']
      omega
    have hle : u.1.popcount ≤ (2 ^ (m + 1) - 1 - x.1).popcount := by
      have h1 := hP u
      have h2 : P u = w := P.apply_symm_apply w
      rw [pow_succ']
      simpa [h2, w] using h1
    have hcx := Nat.popcount_two_pow_sub_one_sub hx_lt
    have hcu := Nat.popcount_two_pow_sub_one_sub hu_lt
    change x.1.popcount ≤ (2 ^ m - 1 - u.1).popcount + 1
    omega

/-- Half-open interval version of the shifted Hamming-weight bijection for `t ∈ {1, 2}`: if
`t = 1 ∨ t = 2`, `1 ≤ r`, and `r + t - 1 ≤ s`, then there exists a bijection
`θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1)` such that
`x.1.popcount ≤ (θ x).1.popcount + 1` for every `x`. -/
theorem hammingWeight_shift_bijection_Ico {s r t : ℕ}
    (ht : t = 1 ∨ t = 2) (hr : 1 ≤ r) (hs : r + t - 1 ≤ s) :
    ∃ θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1),
      ∀ x, x.1.popcount ≤ (θ x).1.popcount + 1 := by
  suffices hall : ∀ M s r : ℕ, s + r = M → 1 ≤ r → r + t - 1 ≤ s →
      ∃ θ : Finset.Ico s (s + r) ≃ Finset.Ico (s - (r + t - 1)) (s - t + 1),
        ∀ x, x.1.popcount ≤ (θ x).1.popcount + 1 from
    hall (s + r) s r rfl hr hs
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro s r hM hr hs
    have ht1 : 1 ≤ t := by rcases ht with rfl | rfl <;> omega
    rcases Nat.eq_or_lt_of_le hr with rfl | hr2
    · exact shift_base_one ht hs
    · have hne : s + r - 1 ≠ 0 := by omega
      let m : ℕ := Nat.log 2 (s + r - 1)
      have hm_low : 2 ^ m ≤ s + r - 1 := Nat.pow_log_le_self 2 hne
      have hm_high : s + r - 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (s + r - 1)
      have hm_high' : s + r - 1 < 2 * 2 ^ m := by
        rw [← pow_succ']
        exact hm_high
      have hupper : s + r ≤ 2 * 2 ^ m := by omega
      have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
      rcases lt_trichotomy s (2 ^ m) with hs_lt | hs_eq | hs_gt
      · let d : ℕ := 2 ^ m - s
        let c : ℕ := r - d
        have hd1 : 1 ≤ d := by omega
        have hd_lt : d < r := by omega
        have hltM : s + d < M := by omega
        obtain ⟨θ₂, hθ₂⟩ := ih (s + d) hltM s d rfl hd1 (by omega)
        obtain ⟨P, hP⟩ := graham_bijection_Ico (s - (r + t - 1)) c
        exact shift_split_top_case hs ht1 hs_lt hm_low hupper θ₂ hθ₂ P hP
      · obtain ⟨P, hP⟩ := graham_bijection_Ico (s - (r + t - 1)) r
        exact shift_eq_pow_case hr hs ht1 hs_eq hupper P hP
      · by_cases hgap : s - t < 2 ^ m
        · obtain ⟨ψ, hψ⟩ := graham_bijection_Ico (2 ^ m - 1 - r) r
          exact shift_gap_case ht hr2 hs hgap hs_gt hm_high' ψ hψ
        · have hpw_le : 2 ^ m ≤ s - t := Nat.le_of_not_lt hgap
          by_cases hpow_bot : 2 ^ m ≤ s - (r + t - 1)
          · have hltM : (s - 2 ^ m) + r < M := by omega
            obtain ⟨θ', hθ'⟩ :=
              ih ((s - 2 ^ m) + r) hltM (s - 2 ^ m) r rfl hr (by omega)
            exact shift_upper_case hr hs ht1 hpow_bot hupper θ' hθ'
          · have hj₀_lt : s - (r + t - 1) < 2 ^ m := Nat.lt_of_not_ge hpow_bot
            let c : ℕ := s - t + 1 - 2 ^ m
            let d : ℕ := 2 ^ m - (s - (r + t - 1))
            have hc1 : 1 ≤ c := by omega
            have hc_lt : c < r := by omega
            have hltM : s + c < M := by omega
            obtain ⟨θ₂, hθ₂⟩ := ih (s + c) hltM s c rfl hc1 (by omega)
            obtain ⟨P, hP⟩ := graham_bijection_Ico (2 * 2 ^ m - (s + r)) d
            exact shift_split_bot_case hs ht1 hj₀_lt hpw_le hm_high' θ₂ hθ₂ P hP

/-- Shifted-interval Hamming-weight bijection for `t ∈ {1, 2}`: if `t = 1 ∨ t = 2`, `1 ≤ r`, and
`r + t - 1 ≤ s`, then there exists a bijection
`θ : Finset.Icc s (s + r - 1) ≃ Finset.Icc (s - (r + t - 1)) (s - t)` satisfying
`(x.1.popcount : ℤ) - 1 ≤ ((θ x).1.popcount : ℤ)` for every `x`. -/
theorem hammingWeight_shift_bijection_of_le_two {s r t : ℕ}
    (ht : t = 1 ∨ t = 2) (hr : 1 ≤ r) (hs : r + t - 1 ≤ s) :
    ∃ θ : Finset.Icc s (s + r - 1) ≃ Finset.Icc (s - (r + t - 1)) (s - t),
      ∀ x, (x.1.popcount : ℤ) - 1 ≤ ((θ x).1.popcount : ℤ) := by
  have ht1 : 1 ≤ t := by rcases ht with rfl | rfl <;> omega
  obtain ⟨θ₀, hθ₀⟩ := hammingWeight_shift_bijection_Ico ht hr hs
  let eL : Finset.Icc s (s + r - 1) ≃ Finset.Ico s (s + r) :=
    Equiv.subtypeEquivRight (fun x ↦ by simp only [Finset.mem_Icc, Finset.mem_Ico]; omega)
  let eR : Finset.Ico (s - (r + t - 1)) (s - t + 1) ≃ Finset.Icc (s - (r + t - 1)) (s - t) :=
    Equiv.subtypeEquivRight (fun y ↦ by simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)
  refine ⟨(eL.trans θ₀).trans eR, fun x ↦ ?_⟩
  have h : x.1.popcount ≤ ((eL.trans θ₀).trans eR x).1.popcount + 1 := hθ₀ (eL x)
  omega

/-- Shifted-interval Hamming-weight bijection specialized to `t = 1`: for `1 ≤ r ≤ s`, there
exists a bijection `θ : Finset.Icc s (s + r - 1) ≃ Finset.Icc (s - r) (s - 1)` satisfying
`(x.1.popcount : ℤ) - 1 ≤ ((θ x).1.popcount : ℤ)` for every `x`. -/
theorem hammingWeight_shift_bijection_one {s r : ℕ} (hr : 1 ≤ r) (hs : r ≤ s) :
    ∃ θ : Finset.Icc s (s + r - 1) ≃ Finset.Icc (s - r) (s - 1),
      ∀ x, (x.1.popcount : ℤ) - 1 ≤ ((θ x).1.popcount : ℤ) := by
  simpa using hammingWeight_shift_bijection_of_le_two (t := 1) (Or.inl rfl) hr (by omega)

/-- Shifted-interval Hamming-weight bijection specialized to `t = 2`: for `1 ≤ r` and `r + 1 ≤ s`,
there exists a bijection `θ : Finset.Icc s (s + r - 1) ≃ Finset.Icc (s - r - 1) (s - 2)`
satisfying `(x.1.popcount : ℤ) - 1 ≤ ((θ x).1.popcount : ℤ)` for every `x`. -/
theorem hammingWeight_shift_bijection_two {s r : ℕ} (hr : 1 ≤ r) (hs : r + 1 ≤ s) :
    ∃ θ : Finset.Icc s (s + r - 1) ≃ Finset.Icc (s - r - 1) (s - 2),
      ∀ x, (x.1.popcount : ℤ) - 1 ≤ ((θ x).1.popcount : ℤ) := by
  have h :=
    hammingWeight_shift_bijection_of_le_two (s := s) (t := 2) (Or.inr rfl) hr (by omega)
  rwa [show s - (r + 2 - 1) = s - r - 1 by omega] at h

/-- Shifted-interval Hamming-weight bijection for `t ∈ {1, 2}` expressed directly in terms of
`t.popcount`, matching `|θ(x)| ≥ |x| - |t|`. -/
theorem hammingWeight_shift_bijection_of_le_two_popcount {s r t : ℕ}
    (ht : t = 1 ∨ t = 2) (hr : 1 ≤ r) (hs : r + t - 1 ≤ s) :
    ∃ θ : Finset.Icc s (s + r - 1) ≃ Finset.Icc (s - (r + t - 1)) (s - t),
      ∀ x, (x.1.popcount : ℤ) - (t.popcount : ℤ) ≤ ((θ x).1.popcount : ℤ) := by
  have htp : t.popcount = 1 := by
    rcases ht with rfl | rfl
    · exact Nat.popcount_one
    · simpa using Nat.popcount_two_pow 1
  simpa [htp] using hammingWeight_shift_bijection_of_le_two ht hr hs

/-- Positive intended-domain witness at `(s, r, t) = (5, 2, 2)` (which hits the gap case
`s - t < 2 ^ 2 < s`): `Finset.Icc 5 6` maps bijectively onto `Finset.Icc 2 3` with
`|θ(x)| ≥ |x| - |2|`. -/
theorem hammingWeight_shift_bijection_five_two_two :
    ∃ θ : Finset.Icc 5 6 ≃ Finset.Icc 2 3,
      ∀ x, (x.1.popcount : ℤ) - ((2 : ℕ).popcount : ℤ) ≤ ((θ x).1.popcount : ℤ) := by
  simpa using hammingWeight_shift_bijection_of_le_two_popcount (s := 5) (r := 2) (t := 2)
    (Or.inr rfl) (by omega) (by omega)

/-- Explicit counterexample at `(s, r, t) = (5, 2, 4)` refuting the general `t ≥ 1` shift
bijection claim: `1 ≤ r`, `1 ≤ t`, and `r + t - 1 ≤ s` all hold, yet no bijection
`θ : Finset.Icc 5 6 ≃ Finset.Icc 0 1` satisfies
`(x.1.popcount : ℤ) - ((4 : ℕ).popcount : ℤ) ≤ ((θ x).1.popcount : ℤ)` for all `x`. -/
theorem not_hammingWeight_shift_bijection_general :
    (1 : ℕ) ≤ 2 ∧ (1 : ℕ) ≤ 4 ∧ 2 + 4 - 1 ≤ 5 ∧
      ¬ ∃ θ : Finset.Icc 5 6 ≃ Finset.Icc 0 1,
        ∀ x, (x.1.popcount : ℤ) - ((4 : ℕ).popcount : ℤ) ≤ ((θ x).1.popcount : ℤ) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  rintro ⟨θ, hθ⟩
  let y₀ : Finset.Icc 0 1 := ⟨0, by decide⟩
  let x := θ.symm y₀
  have hbound := hθ x
  have hθx : (θ x).1 = 0 := congrArg Subtype.val (θ.apply_symm_apply y₀)
  have hxmem : x.1 = 5 ∨ x.1 = 6 := by
    have hx := Finset.mem_Icc.mp x.2
    omega
  have hp4 : (4 : ℕ).popcount = 1 := by
    simpa using Nat.popcount_two_pow 2
  have hp5 : (5 : ℕ).popcount = 2 := by
    rw [show (5 : ℕ) = 2 ^ 2 + 1 from rfl, Nat.popcount_two_pow_add (by decide),
      Nat.popcount_one]
  have hp6 : (6 : ℕ).popcount = 2 := by
    rw [show (6 : ℕ) = 2 ^ 2 + 2 ^ 1 from rfl, Nat.popcount_two_pow_add (by decide),
      Nat.popcount_two_pow]
  rw [hθx, Nat.popcount_zero, hp4] at hbound
  rcases hxmem with hx5 | hx6
  · rw [hx5, hp5] at hbound
    omega
  · rw [hx6, hp6] at hbound
    omega

/-- Universal negation form of `not_hammingWeight_shift_bijection_general`. -/
theorem not_forall_hammingWeight_shift_bijection :
    ¬ ∀ s r t : ℕ, 1 ≤ r → 1 ≤ t → r + t - 1 ≤ s →
      ∃ θ : Finset.Icc s (s + r - 1) ≃ Finset.Icc (s - (r + t - 1)) (s - t),
        ∀ x, (x.1.popcount : ℤ) - (t.popcount : ℤ) ≤ ((θ x).1.popcount : ℤ) := by
  intro hall
  obtain ⟨hr, ht, hs, hno⟩ := not_hammingWeight_shift_bijection_general
  exact hno (hall 5 2 4 hr ht hs)

end ShiftedBijection

end Papers.arxiv_2402_04907
