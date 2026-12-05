module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asish Mukhopadhyay, Daniel John, Lucas
   Sarweh, "On generating $k$-factorable graphic sequences with connected (resp.no connected)
   $k$-factors", arXiv:2410.18999 (v1), https://arxiv.org/abs/2410.18999. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18999.Defs

/-!
# Theorem 1 (Erdős–Gallai) and Theorem 3 (Zverovich–Zverovich) (`arXiv:2410.18999v1`)

This module formalizes **Theorem 1** (the Erdős–Gallai characterization of graphic degree
sequences, `arXiv:2410.18999v1`, Section 1, lines 46–55) via the canonical `PaperLib` theorem
`SimpleGraph.isErdosGallai_iff_isGraphical`, together with **Theorem 3** (the Zverovich–Zverovich
sufficient length bound for sequences in $K(a, b)$ to be graphical, `arXiv:2410.18999v1`,
Section 1, lines 101–103):

1. **Theorem 1 (`isGraphical_of_satisfiesErdosGallai`, `erdos_gallai_iff`)**: a nonincreasing
   sequence `d : Fin n → ℕ` is graphical (`SimpleGraph.IsGraphical d`) if and only if its sum is
   even and `SatisfiesErdosGallai d` holds.
2. **Theorem 3 (`satisfiesErdosGallai_of_inClassK`, `zverovich_zverovich_isGraphical`)**: any
   even-sum sequence `d : Fin n → ℕ` in $K(a, b)$ (`InClassK a b d`) of length
   $n \ge l = (a + b + 1)^2 / (4b)$ (`zverovichLength a b ≤ n`) satisfies the Erdős–Gallai
   inequalities and is therefore graphical.
3. **Concrete non-vacuity witnesses (`erdos_gallai_fin8_witness`,
   `zverovich_zverovich_fin8_witness`)**: verification on the concrete 8-vertex degree sequence
   `![6, 6, 6, 6, 5, 5, 5, 5]` in $K(6, 5)$ with $l = 144 / 20 = 36 / 5 \le 8$.
-/

@[expose] public section

namespace Papers.arxiv_2410_18999

open Finset SimpleGraph

/-! ### 1. Theorem 1: Erdős–Gallai Theorem (Section 1, lines 46–55) -/

/-- For an antitone sequence `d : Fin n → ℕ`, the $k = 1$ Erdős–Gallai prefix bound already forces
`d i < n` for every vertex `i`. -/
private lemma lt_of_antitone_of_satisfiesErdosGallai {n : ℕ} {d : Fin n → ℕ}
    (hant : Antitone d) (hegi : SatisfiesErdosGallai d) (i : Fin n) : d i < n := by
  have hn : 1 ≤ n := Nat.one_le_of_lt i.isLt
  have hk1 := hegi 1 le_rfl hn
  rw [SimpleGraph.isErdosGallaiPrefix_iff] at hk1
  have hfilt_lt : (univ.filter fun j : Fin n ↦ j.val < 1) = {⟨0, hn⟩} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]
    omega
  have hfilt_ge : (univ.filter fun j : Fin n ↦ 1 ≤ j.val) = univ.erase ⟨0, hn⟩ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, ne_eq, Fin.ext_iff, and_true]
    omega
  have hlhs : (∑ j : Fin n with j.val < 1, d j) = d ⟨0, hn⟩ := by
    rw [hfilt_lt, sum_singleton]
  have hrhs : ∑ j : Fin n with 1 ≤ j.val, min 1 (d j) ≤ n - 1 := by
    calc
      ∑ j : Fin n with 1 ≤ j.val, min 1 (d j)
          ≤ ∑ _j : Fin n with 1 ≤ _j.val, 1 := sum_le_sum fun _ _ ↦ min_le_left _ _
      _ = #(univ.filter fun j : Fin n ↦ 1 ≤ j.val) := by rw [sum_const, smul_eq_mul, mul_one]
      _ = n - 1 := by
            rw [hfilt_ge, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hd0 : d ⟨0, hn⟩ ≤ n - 1 := by omega
  have hle : d i ≤ d ⟨0, hn⟩ := hant (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  omega

/-- **Sufficiency half of Theorem 1 (`arXiv:2410.18999v1`, Section 1, lines 46–55)**:
if a nonincreasing sequence `d : Fin n → ℕ` has even total sum and satisfies the Erdős–Gallai
inequalities, then `d` is graphical (`SimpleGraph.IsGraphical d`). -/
theorem isGraphical_of_satisfiesErdosGallai {n : ℕ} {d : Fin n → ℕ}
    (hant : Antitone d) (heven : Even (∑ i : Fin n, d i))
    (hegi : SatisfiesErdosGallai d) : SimpleGraph.IsGraphical d :=
  (SimpleGraph.isErdosGallai_iff_isGraphical hant).mp
    ⟨hant, heven, lt_of_antitone_of_satisfiesErdosGallai hant hegi, hegi⟩

/-- **Theorem 1 (`arXiv:2410.18999v1`, Section 1, lines 46–55 — Erdős–Gallai 1960)**:
A nonincreasing sequence `d : Fin n → ℕ` is graphical if and only if:
(a) `∑ i, d i` is even, and
(b) `SatisfiesErdosGallai d` holds ($\sum_{i < k} d_i \le k(k - 1) + \sum_{i \ge k} \min(k, d_i)$
for every $1 \le k \le n$). -/
theorem erdos_gallai_iff {n : ℕ} {d : Fin n → ℕ} (hant : Antitone d) :
    SimpleGraph.IsGraphical d ↔ Even (∑ i : Fin n, d i) ∧ SatisfiesErdosGallai d :=
  ⟨fun hd ↦ ⟨hd.even_sum, IsGraphical.satisfiesErdosGallai hd⟩,
   fun ⟨heven, hegi⟩ ↦ isGraphical_of_satisfiesErdosGallai hant heven hegi⟩

/-! ### 2. Theorem 3: Zverovich–Zverovich Theorem (Section 1, lines 101–103) -/

/-- Any sequence `d : Fin n → ℕ` in the Zverovich–Zverovich class $K(a, b)$ (`InClassK a b d`)
of length $n \ge (a + b + 1)^2 / (4b)$ (`zverovichLength a b ≤ n`) satisfies all Erdős–Gallai
inequalities. -/
theorem satisfiesErdosGallai_of_inClassK {a b n : ℕ} {d : Fin n → ℕ}
    (hd : InClassK a b d) (hlen : zverovichLength a b ≤ (n : ℚ)) :
    SatisfiesErdosGallai d := by
  rcases hd with ⟨hb, hba, _, hbounds⟩
  have h4bn : (a + b + 1) ^ 2 ≤ 4 * b * n := (zverovichLength_le_iff hb).mp hlen
  have han : a + 1 ≤ n := by
    have hsq : 4 * b * (a + 1) ≤ (a + b + 1) ^ 2 := by
      rw [← Int.ofNat_le]
      push_cast
      have hdiff : (a + b + 1 : ℤ) ^ 2 - 4 * (b : ℤ) * (a + 1 : ℤ) =
          ((a : ℤ) + 1 - (b : ℤ)) ^ 2 := by ring
      have hnn : 0 ≤ ((a : ℤ) + 1 - (b : ℤ)) ^ 2 := sq_nonneg _
      linarith
    have hle : 4 * b * (a + 1) ≤ 4 * b * n := le_trans hsq h4bn
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  intro k hk1 hkn
  rw [SimpleGraph.isErdosGallaiPrefix_iff]
  let S : Finset (Fin n) := univ.filter (fun i : Fin n ↦ i.val < k)
  let S' : Finset (Fin n) := univ.filter (fun i : Fin n ↦ k ≤ i.val)
  have hScard : #S = k := card_filter_val_lt hkn
  have hS'card : #S' = n - k := by
    have hcompl : S' = Sᶜ := by
      ext i
      simp [S, S']
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hScard]
  have hlhs : ∑ i ∈ S, d i ≤ k * a := by
    calc
      ∑ i ∈ S, d i ≤ ∑ _i ∈ S, a := sum_le_sum fun i _ ↦ (hbounds i).2
      _ = k * a := by rw [sum_const, smul_eq_mul, hScard]
  have hrhs : (n - k) * min k b ≤ ∑ i ∈ S', min k (d i) := by
    calc
      (n - k) * min k b = ∑ _i ∈ S', min k b := by rw [sum_const, smul_eq_mul, hS'card]
      _ ≤ ∑ i ∈ S', min k (d i) :=
        sum_le_sum fun i _ ↦ min_le_min_left k (hbounds i).1
  suffices hmid : k * a ≤ k * (k - 1) + (n - k) * min k b by
    change ∑ i ∈ S, d i ≤ k * (k - 1) + ∑ i ∈ S', min k (d i)
    omega
  rcases le_total k b with hkb | hbk
  · rw [Nat.min_eq_left hkb]
    have h1 : k * a ≤ k * (n - 1) := Nat.mul_le_mul_left k (by omega)
    have h2 : k * (n - 1) = k * (k - 1) + (n - k) * k := by
      calc
        k * (n - 1) = k * ((k - 1) + (n - k)) := by congr 1; omega
        _ = k * (k - 1) + (n - k) * k := by ring
    omega
  · rw [Nat.min_eq_right hbk]
    rw [← Int.ofNat_le]
    have hk_cast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := Int.ofNat_sub hk1
    have hnk_cast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hkn
    push_cast [hk_cast, hnk_cast]
    have h4bn_int : ((a : ℤ) + (b : ℤ) + 1) ^ 2 ≤ 4 * (b : ℤ) * (n : ℤ) := by
      exact_mod_cast h4bn
    have hident : 4 * ((k : ℤ) * ((k : ℤ) - 1) + ((n : ℤ) - (k : ℤ)) * (b : ℤ) -
        (k : ℤ) * (a : ℤ)) =
        (2 * (k : ℤ) - ((a : ℤ) + (b : ℤ) + 1)) ^ 2 +
          (4 * (b : ℤ) * (n : ℤ) - ((a : ℤ) + (b : ℤ) + 1) ^ 2) := by ring
    have hsq : 0 ≤ (2 * (k : ℤ) - ((a : ℤ) + (b : ℤ) + 1)) ^ 2 := sq_nonneg _
    linarith

/-- **Theorem 3 (`arXiv:2410.18999v1`, Section 1, lines 101–103, `\label{zzThm}` —
Zverovich–Zverovich 1992)**:
Let `d : Fin n → ℕ` be a nonincreasing sequence of positive integers with even sum in $K(a, b)$
(`InClassK a b d`). If $n \ge l = (a + b + 1)^2 / (4b)$ (`zverovichLength a b ≤ (n : ℚ)`), then
`d` is graphical (`SimpleGraph.IsGraphical d`). -/
theorem zverovich_zverovich_isGraphical {a b n : ℕ} {d : Fin n → ℕ}
    (hd : InClassK a b d) (heven : Even (∑ i : Fin n, d i))
    (hlen : zverovichLength a b ≤ (n : ℚ)) : SimpleGraph.IsGraphical d :=
  isGraphical_of_satisfiesErdosGallai hd.2.2.1 heven (satisfiesErdosGallai_of_inClassK hd hlen)

/-! ### 3. Concrete non-vacuity witnesses on `Fin 8` -/

/-- The 8-vertex degree sequence `(6, 6, 6, 6, 5, 5, 5, 5)` in $K(6, 5)$ with sum `44` and
Zverovich–Zverovich threshold $l = (6 + 5 + 1)^2 / (4 \cdot 5) = 144 / 20 \le 8$. -/
def zzFin8Seq : Fin 8 → ℕ := ![6, 6, 6, 6, 5, 5, 5, 5]

theorem inClassK_zzFin8Seq : InClassK 6 5 zzFin8Seq := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  · intro i
    fin_cases i <;> decide

/-- Concrete non-vacuity witness for Theorem 3 (`zverovich_zverovich_isGraphical`) on `Fin 8`. -/
theorem zverovich_zverovich_fin8_witness : SimpleGraph.IsGraphical zzFin8Seq := by
  refine zverovich_zverovich_isGraphical inClassK_zzFin8Seq (by decide) ?_
  rw [zverovichLength_def]
  norm_num

/-- Concrete non-vacuity witness for Theorem 1 (`erdos_gallai_iff`) on `Fin 8`. -/
theorem erdos_gallai_fin8_witness :
    SimpleGraph.IsGraphical zzFin8Seq ∧
      Even (∑ i : Fin 8, zzFin8Seq i) ∧ SatisfiesErdosGallai zzFin8Seq := by
  have hG := zverovich_zverovich_fin8_witness
  exact ⟨hG, (erdos_gallai_iff inClassK_zzFin8Seq.2.2.1).mp hG⟩

end Papers.arxiv_2410_18999
