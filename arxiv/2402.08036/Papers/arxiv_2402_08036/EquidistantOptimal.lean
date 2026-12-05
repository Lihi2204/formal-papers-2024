module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Tsianna
   Dominguez, Mrinal Kanti Roychowdhury, "Conditional quantization for uniform distributions on
   line segments and regular polygons", arXiv:2402.08036, https://arxiv.org/abs/2402.08036.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08036.Equidistant

/-!
# Optimal Point Count Allocation for Equidistant Conditional Sets on `[0, 1]`

Formalization of Lemmas 4.2–4.3, Theorem 4.4, and Example 4.7
of Biteng–Caguiat–Dominguez–Roychowdhury (`arXiv:2402.08036`) for the uniform distribution
`uniformIcc 0 1` with respect to the equidistant conditional set
$\beta_k = \{j / k : 1 \le j \le k\}$.

## Main declarations

- `Papers.arxiv_2402_08036.equidist_optimal_interior_counts_diff_le_one`:
  Lemma 4.2, $|n_i - n_j| \le 1$ for $2 \le i, j \le k$.
- `Papers.arxiv_2402_08036.equidist_optimal_first_vs_interior_counts`:
  Lemma 4.3, $n_1 \le n_j \le n_1 + 1$ for $2 \le j \le k$.
- `Papers.arxiv_2402_08036.equidistOptimalCounts`,
  `Papers.arxiv_2402_08036.theo2_equidist_optimal_necessity`,
  `Papers.arxiv_2402_08036.theo2_equidist_optimal_sufficiency`:
  Theorem 4.4, necessary and sufficient subinterval point count allocation for
  $n = m k + \ell \ge k$.
- `Papers.arxiv_2402_08036.exam1Counts`, `Papers.arxiv_2402_08036.exam1Alpha19`,
  `Papers.arxiv_2402_08036.exam1_beta5`, `Papers.arxiv_2402_08036.exam1_alpha19`:
  Example 4.7 for $k = 5$ and $n = 19$.

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 563–628):
- Lemma `\label{lemma2}`: `equidist_optimal_interior_counts_diff_le_one`.
- Lemma `\label{lemma3}`: `equidist_optimal_first_vs_interior_counts`.
- Theorem `\label{Theo2}`: `equidistOptimalCounts`, `theo2_equidist_optimal_necessity`,
  `theo2_equidist_optimal_sufficiency`.
- Example `\label{exam1}`: `exam1Counts`, `exam1Alpha19`, `exam1_beta5`, `exam1_alpha19`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_08036

section OptimalCounts

private lemma inv_sq_add_inv_sq_shift2_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    1 / y ^ 2 + 1 / (x + 2) ^ 2 < 1 / (y + 2) ^ 2 + 1 / x ^ 2 := by
  have hy : 0 < y := hx.trans hxy
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_add_div _ _ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : ((1 * x ^ 2 + (y + 2) ^ 2 * 1) * (y ^ 2 * (x + 2) ^ 2)) -
      ((1 * (x + 2) ^ 2 + y ^ 2 * 1) * ((y + 2) ^ 2 * x ^ 2)) =
      4 * (y - x) * (x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + x ^ 3 + 5 * x ^ 2 * y +
        5 * x * y ^ 2 + y ^ 3 + 4 * x ^ 2 + 8 * x * y + 4 * y ^ 2 + 4 * x + 4 * y) := by
    ring
  have hpos : 0 < 4 * (y - x) * (x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + x ^ 3 + 5 * x ^ 2 * y +
      5 * x * y ^ 2 + y ^ 3 + 4 * x ^ 2 + 8 * x * y + 4 * y ^ 2 + 4 * x + 4 * y) := by
    have : 0 < y - x := sub_pos.mpr hxy
    positivity
  linarith

private noncomputable def equidistTerm (k : ℕ) (c : Fin k → ℕ) (j : Fin k) : ℝ :=
  if j.1 = 0 then 1 / (3 * (k : ℝ) ^ 3 * (2 * (c j : ℝ) - 1) ^ 2)
  else 1 / (12 * (k : ℝ) ^ 3 * ((c j : ℝ) - 1) ^ 2)

private lemma equidistDistortion_eq_sum_term {k : ℕ} (hk : 1 ≤ k) (c : Fin k → ℕ) :
    equidistDistortion k c = ∑ j : Fin k, equidistTerm k c j := by
  rw [equidistDistortion_of_pos hk]
  have hsp := Finset.add_sum_erase Finset.univ (equidistTerm k c)
    (Finset.mem_univ (⟨0, hk⟩ : Fin k))
  rw [← hsp]
  refine congrArg₂ (· + ·) ?_ ?_
  · dsimp only [equidistTerm]; simp
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_ne : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
    dsimp only [equidistTerm]; simp [hj_ne]

private lemma equidist_two_piece_swap_strict_lt {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    {counts : Fin k → ℕ} (hsum : ∑ j : Fin k, counts j = n + k - 1)
    {p q : Fin k} (hpq : p ≠ q) (hcp : 1 ≤ counts p)
    (hc0' : 1 ≤ Function.update (Function.update counts p (counts p - 1)) q (counts q + 1) ⟨0, hk⟩)
    (hc1' : ∀ j : Fin k, j.1 ≠ 0 →
      2 ≤ Function.update (Function.update counts p (counts p - 1)) q (counts q + 1) j)
    (hlt_pair :
      equidistTerm k
        (Function.update (Function.update counts p (counts p - 1)) q (counts q + 1)) p +
      equidistTerm k
        (Function.update (Function.update counts p (counts p - 1)) q (counts q + 1)) q <
      equidistTerm k counts p + equidistTerm k counts q) :
    condQuantError (uniformIcc 0 1) (equidistBeta k) n < equidistDistortion k counts := by
  let counts' := Function.update (Function.update counts p (counts p - 1)) q (counts q + 1)
  have hsum' : ∑ j : Fin k, counts' j = n + k - 1 := by
    have h1 := Finset.add_sum_erase Finset.univ counts' (Finset.mem_univ q)
    have h2 := Finset.add_sum_erase (Finset.univ.erase q) counts'
      (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)
    have h3 := Finset.add_sum_erase Finset.univ counts (Finset.mem_univ q)
    have h4 := Finset.add_sum_erase (Finset.univ.erase q) counts
      (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)
    have her : ∑ j ∈ (Finset.univ.erase q).erase p, counts' j =
        ∑ j ∈ (Finset.univ.erase q).erase p, counts j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
      have hjq : j ≠ q := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      dsimp only [counts']
      rw [Function.update_of_ne hjq, Function.update_of_ne hjp]
    dsimp only [counts'] at h1 h2 her ⊢
    rw [Function.update_self] at h1
    rw [Function.update_of_ne hpq, Function.update_self] at h2
    omega
  have hdist_lt : equidistDistortion k counts' < equidistDistortion k counts := by
    rw [equidistDistortion_eq_sum_term hk counts', equidistDistortion_eq_sum_term hk counts]
    have h1 := Finset.add_sum_erase Finset.univ (equidistTerm k counts') (Finset.mem_univ q)
    have h2 := Finset.add_sum_erase (Finset.univ.erase q) (equidistTerm k counts')
      (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)
    have h3 := Finset.add_sum_erase Finset.univ (equidistTerm k counts) (Finset.mem_univ q)
    have h4 := Finset.add_sum_erase (Finset.univ.erase q) (equidistTerm k counts)
      (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)
    have her : ∑ j ∈ (Finset.univ.erase q).erase p, equidistTerm k counts' j =
        ∑ j ∈ (Finset.univ.erase q).erase p, equidistTerm k counts j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
      have hjq : j ≠ q := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
      dsimp only [equidistTerm, counts']
      rw [Function.update_of_ne hjq, Function.update_of_ne hjp]
    linarith
  have hc0'_fn : ∀ j : Fin k, j.1 = 0 → 1 ≤ counts' j := fun j hj ↦ by
    have : j = ⟨0, hk⟩ := Fin.ext hj; rwa [this]
  have hle_err :
      condQuantError (uniformIcc 0 1) (equidistBeta k) n ≤ equidistDistortion k counts' := by
    rw [← distortion_equidistCodebook hk counts' hc0'_fn hc1']
    exact condQuantError_le_distortion_of_subset (uniformIcc 0 1) (equidistBeta k)
      (by rw [card_equidistBeta hk]; omega)
      (equidistBeta_subset_equidistCodebook counts' hc0'_fn hc1')
      (by have hc := card_equidistCodebook_add hk counts' hc0'_fn hc1'; omega)
  exact hle_err.trans_lt hdist_lt

/-- Lemma 4.2: for any conditional optimal set of `n`-points (`n ≥ k`) and any
two interior subintervals $J_{k, i}, J_{k, j}$ ($2 \le i, j \le k$), $|n_i - n_j| \le 1$. -/
theorem equidist_optimal_interior_counts_diff_le_one {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    {γ : Finset ℝ} (hopt : IsCondOptimalSet (uniformIcc 0 1) (equidistBeta k) n γ)
    {i j : Fin k} (hi : i.1 ≠ 0) (hj : j.1 ≠ 0) :
    |((@Finset.filter ℝ (· ∈ equidistSubIcc k (i.1 + 1)) (Classical.decPred _) γ).card : ℤ) -
      ((@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) γ).card : ℤ)| ≤
      1 := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨hc0, hc1, hsum, _, _, _, hdist_eq⟩ := equidist_optimalSet_eq hk hn hopt
  let counts : Fin k → ℕ := fun r ↦ (γ.filter (· ∈ equidistSubIcc k (r.1 + 1))).card
  change |((counts i : ℤ) - (counts j : ℤ))| ≤ 1
  have hstep : ∀ {p q : Fin k}, p.1 ≠ 0 → q.1 ≠ 0 → counts q + 2 ≤ counts p → False := by
    intro p q hp hq hpq_le
    have hpq : p ≠ q := by intro h; subst h; omega
    have hcp : 2 ≤ counts p := hc1 p hp
    have hcq : 2 ≤ counts q := hc1 q hq
    let counts' := Function.update (Function.update counts p (counts p - 1)) q (counts q + 1)
    have hc0' : 1 ≤ counts' ⟨0, hk⟩ := by
      have hp0 : (⟨0, hk⟩ : Fin k) ≠ p := fun h ↦ hp (congrArg Fin.val h).symm
      have hq0 : (⟨0, hk⟩ : Fin k) ≠ q := fun h ↦ hq (congrArg Fin.val h).symm
      dsimp only [counts']
      rw [Function.update_of_ne hq0, Function.update_of_ne hp0]
      exact hc0
    have hc1' : ∀ r : Fin k, r.1 ≠ 0 → 2 ≤ counts' r := by
      intro r hr
      by_cases hrq : r = q
      · subst hrq; dsimp only [counts']; rw [Function.update_self]; omega
      · by_cases hrp : r = p
        · subst hrp
          dsimp only [counts']
          rw [Function.update_of_ne hpq, Function.update_self]
          omega
        · dsimp only [counts']
          rw [Function.update_of_ne hrq, Function.update_of_ne hrp]
          exact hc1 r hr
    have hlt_pair : equidistTerm k counts' p + equidistTerm k counts' q <
        equidistTerm k counts p + equidistTerm k counts q := by
      dsimp only [equidistTerm, counts']
      rw [Function.update_of_ne hpq, Function.update_self, Function.update_self]
      simp only [hp, hq, ↓reduceIte]
      have hcast_p : ((counts p - 1 : ℕ) : ℝ) = (counts p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast_q : ((counts q + 1 : ℕ) : ℝ) = (counts q : ℝ) + 1 := by push_cast; rfl
      rw [hcast_p, hcast_q]
      let x : ℝ := 2 * (counts q : ℝ) - 2
      let y : ℝ := 2 * (counts p : ℝ) - 4
      have hx : 0 < x := by
        have : (2 : ℝ) ≤ (counts q : ℝ) := by exact_mod_cast hcq
        dsimp only [x]; linarith
      have hxy : x < y := by
        have : (counts q : ℝ) + 2 ≤ (counts p : ℝ) := by exact_mod_cast hpq_le
        dsimp only [x, y]; linarith
      have h1 : 1 / (12 * (k : ℝ) ^ 3 * ((counts p : ℝ) - 1 - 1) ^ 2) +
          1 / (12 * (k : ℝ) ^ 3 * ((counts q : ℝ) + 1 - 1) ^ 2) =
          1 / (3 * (k : ℝ) ^ 3) * (1 / y ^ 2 + 1 / (x + 2) ^ 2) := by
        have hA : (counts p : ℝ) - 1 - 1 = y / 2 := by dsimp only [y]; ring
        have hB : (counts q : ℝ) + 1 - 1 = (x + 2) / 2 := by dsimp only [x]; ring
        rw [hA, hB]; field_simp; ring
      have h2 : 1 / (12 * (k : ℝ) ^ 3 * ((counts p : ℝ) - 1) ^ 2) +
          1 / (12 * (k : ℝ) ^ 3 * ((counts q : ℝ) - 1) ^ 2) =
          1 / (3 * (k : ℝ) ^ 3) * (1 / (y + 2) ^ 2 + 1 / x ^ 2) := by
        have hA : (counts p : ℝ) - 1 = (y + 2) / 2 := by dsimp only [y]; ring
        have hB : (counts q : ℝ) - 1 = x / 2 := by dsimp only [x]; ring
        rw [hA, hB]; field_simp; ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left (inv_sq_add_inv_sq_shift2_lt hx hxy) (by positivity)
    dsimp only [counts'] at hc0'
    have herr_lt := equidist_two_piece_swap_strict_lt hk hn hsum hpq
      (by dsimp only [counts] at hcp; omega) hc0' hc1' hlt_pair
    linarith [hopt.2.2.1]
  by_contra hnot
  rw [abs_le, not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · exact hstep hj hi (by omega)
  · exact hstep hi hj (by omega)

/-- Lemma 4.3: for any conditional optimal set of `n`-points (`n ≥ k`) and any
$2 \le j \le k$, $n_1 \le n_j \le n_1 + 1$. -/
theorem equidist_optimal_first_vs_interior_counts {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    {γ : Finset ℝ} (hopt : IsCondOptimalSet (uniformIcc 0 1) (equidistBeta k) n γ)
    {j : Fin k} (hj : j.1 ≠ 0) :
    (@Finset.filter ℝ (· ∈ equidistSubIcc k 1) (Classical.decPred _) γ).card ≤
        (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) γ).card ∧
      (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) γ).card ≤
        (@Finset.filter ℝ (· ∈ equidistSubIcc k 1) (Classical.decPred _) γ).card + 1 := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨hc0, hc1, hsum, _, _, _, hdist_eq⟩ := equidist_optimalSet_eq hk hn hopt
  let counts : Fin k → ℕ := fun r ↦ (γ.filter (· ∈ equidistSubIcc k (r.1 + 1))).card
  let i0 : Fin k := ⟨0, hk⟩
  have hi0j : i0 ≠ j := fun h ↦ hj (congrArg Fin.val h).symm
  have hcj : 2 ≤ counts j := hc1 j hj
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    let counts' := Function.update (Function.update counts i0 (counts i0 - 1)) j (counts j + 1)
    have hc0' : 1 ≤ counts' i0 := by
      dsimp only [counts', counts, i0] at hlt hcj ⊢
      simp only [zero_add] at hlt hcj ⊢
      rw [Function.update_of_ne hi0j, Function.update_self]
      omega
    have hc1' : ∀ r : Fin k, r.1 ≠ 0 → 2 ≤ counts' r := by
      intro r hr
      by_cases hrj : r = j
      · subst hrj; dsimp only [counts']; rw [Function.update_self]; omega
      · have hri0 : r ≠ i0 := fun h ↦ hr (congrArg Fin.val h)
        dsimp only [counts']
        rw [Function.update_of_ne hrj, Function.update_of_ne hri0]
        exact hc1 r hr
    have hlt_pair : equidistTerm k counts' i0 + equidistTerm k counts' j <
        equidistTerm k counts i0 + equidistTerm k counts j := by
      dsimp only [equidistTerm, counts']
      rw [Function.update_of_ne hi0j, Function.update_self, Function.update_self]
      simp only [i0, hj, ↓reduceIte]
      have hcast_0 : ((counts ⟨0, hk⟩ - 1 : ℕ) : ℝ) = (counts ⟨0, hk⟩ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast_j : ((counts j + 1 : ℕ) : ℝ) = (counts j : ℝ) + 1 := by push_cast; rfl
      rw [hcast_0, hcast_j]
      let x : ℝ := 2 * (counts j : ℝ) - 2
      let y : ℝ := 2 * (counts ⟨0, hk⟩ : ℝ) - 3
      have hx : 0 < x := by
        have : (2 : ℝ) ≤ (counts j : ℝ) := by exact_mod_cast hcj
        dsimp only [x]; linarith
      have hxy : x < y := by
        have : (counts j : ℝ) + 1 ≤ (counts ⟨0, hk⟩ : ℝ) := by exact_mod_cast hlt
        dsimp only [x, y]; linarith
      have h1 : 1 / (3 * (k : ℝ) ^ 3 * (2 * ((counts ⟨0, hk⟩ : ℝ) - 1) - 1) ^ 2) +
          1 / (12 * (k : ℝ) ^ 3 * ((counts j : ℝ) + 1 - 1) ^ 2) =
          1 / (3 * (k : ℝ) ^ 3) * (1 / y ^ 2 + 1 / (x + 2) ^ 2) := by
        have hA : 2 * ((counts ⟨0, hk⟩ : ℝ) - 1) - 1 = y := by dsimp only [y]; ring
        have hB : (counts j : ℝ) + 1 - 1 = (x + 2) / 2 := by dsimp only [x]; ring
        rw [hA, hB]; field_simp; ring
      have h2 : 1 / (3 * (k : ℝ) ^ 3 * (2 * (counts ⟨0, hk⟩ : ℝ) - 1) ^ 2) +
          1 / (12 * (k : ℝ) ^ 3 * ((counts j : ℝ) - 1) ^ 2) =
          1 / (3 * (k : ℝ) ^ 3) * (1 / (y + 2) ^ 2 + 1 / x ^ 2) := by
        have hA : 2 * (counts ⟨0, hk⟩ : ℝ) - 1 = y + 2 := by dsimp only [y]; ring
        have hB : (counts j : ℝ) - 1 = x / 2 := by dsimp only [x]; ring
        rw [hA, hB]; field_simp; ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left (inv_sq_add_inv_sq_shift2_lt hx hxy) (by positivity)
    have herr_lt := equidist_two_piece_swap_strict_lt hk hn hsum hi0j
      (by omega) hc0' hc1' hlt_pair
    linarith [hopt.2.2.1]
  · by_contra hlt
    push Not at hlt
    let counts' := Function.update (Function.update counts j (counts j - 1)) i0 (counts i0 + 1)
    have hc0' : 1 ≤ counts' i0 := by
      dsimp only [counts', counts, i0] at hc0 ⊢
      simp only [zero_add] at hc0 ⊢
      rw [Function.update_self]
      omega
    have hc1' : ∀ r : Fin k, r.1 ≠ 0 → 2 ≤ counts' r := by
      intro r hr
      have hri0 : r ≠ i0 := fun h ↦ hr (congrArg Fin.val h)
      by_cases hrj : r = j
      · subst hrj
        dsimp only [counts']
        rw [Function.update_of_ne hri0, Function.update_self]
        dsimp only [counts] at hcj hc0 ⊢
        simp only [zero_add] at hc0
        omega
      · dsimp only [counts']
        rw [Function.update_of_ne hri0, Function.update_of_ne hrj]
        exact hc1 r hr
    have hlt_pair : equidistTerm k counts' j + equidistTerm k counts' i0 <
        equidistTerm k counts j + equidistTerm k counts i0 := by
      dsimp only [equidistTerm, counts']
      rw [Function.update_of_ne hi0j.symm, Function.update_self, Function.update_self]
      simp only [i0, hj, ↓reduceIte]
      have hcast_j : ((counts j - 1 : ℕ) : ℝ) = (counts j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcast_0 : ((counts ⟨0, hk⟩ + 1 : ℕ) : ℝ) = (counts ⟨0, hk⟩ : ℝ) + 1 := by
        push_cast; rfl
      rw [hcast_j, hcast_0]
      let x : ℝ := 2 * (counts ⟨0, hk⟩ : ℝ) - 1
      let y : ℝ := 2 * (counts j : ℝ) - 4
      have hx : 0 < x := by
        have : (1 : ℝ) ≤ (counts ⟨0, hk⟩ : ℝ) := by exact_mod_cast hc0
        dsimp only [x]; linarith
      have hxy : x < y := by
        have : (counts ⟨0, hk⟩ : ℝ) + 2 ≤ (counts j : ℝ) := by exact_mod_cast hlt
        dsimp only [x, y]; linarith
      have h1 : 1 / (12 * (k : ℝ) ^ 3 * ((counts j : ℝ) - 1 - 1) ^ 2) +
          1 / (3 * (k : ℝ) ^ 3 * (2 * ((counts ⟨0, hk⟩ : ℝ) + 1) - 1) ^ 2) =
          1 / (3 * (k : ℝ) ^ 3) * (1 / y ^ 2 + 1 / (x + 2) ^ 2) := by
        have hA : (counts j : ℝ) - 1 - 1 = y / 2 := by dsimp only [y]; ring
        have hB : 2 * ((counts ⟨0, hk⟩ : ℝ) + 1) - 1 = x + 2 := by dsimp only [x]; ring
        rw [hA, hB]; field_simp; ring
      have h2 : 1 / (12 * (k : ℝ) ^ 3 * ((counts j : ℝ) - 1) ^ 2) +
          1 / (3 * (k : ℝ) ^ 3 * (2 * (counts ⟨0, hk⟩ : ℝ) - 1) ^ 2) =
          1 / (3 * (k : ℝ) ^ 3) * (1 / (y + 2) ^ 2 + 1 / x ^ 2) := by
        have hA : (counts j : ℝ) - 1 = (y + 2) / 2 := by dsimp only [y]; ring
        have hB : 2 * (counts ⟨0, hk⟩ : ℝ) - 1 = x := rfl
        rw [hA, hB]; field_simp; ring
      rw [h1, h2]
      exact mul_lt_mul_of_pos_left (inv_sq_add_inv_sq_shift2_lt hx hxy) (by positivity)
    have herr_lt := equidist_two_piece_swap_strict_lt hk hn hsum hi0j.symm
      (by dsimp only [counts] at hcj; omega) hc0' hc1' hlt_pair
    linarith [hopt.2.2.1]

/-- Optimal subinterval point count assignment for $n = m k + \ell$ ($0 \le \ell < k$) and
chosen subset $I \subseteq \{1, \dots, k - 1\}$ of excess interior subintervals. -/
def equidistOptimalCounts (k m l : ℕ) (I : Finset (Fin k)) (j : Fin k) : ℕ :=
  if j.1 = 0 then (if l = 0 then m else m + 1)
  else if j ∈ I then m + 2 else m + 1

/-- Definitional unfolding of `equidistOptimalCounts`. -/
theorem equidistOptimalCounts_def (k m l : ℕ) (I : Finset (Fin k)) (j : Fin k) :
    equidistOptimalCounts k m l I j =
      if j.1 = 0 then (if l = 0 then m else m + 1)
      else if j ∈ I then m + 2 else m + 1 := rfl

private lemma equidistOptimalCounts_props {k n m l : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    (hdiv : n = m * k + l) (hl : l < k) {I : Finset (Fin k)}
    (hI_sub : I ⊆ Finset.univ.erase ⟨0, hk⟩)
    (hI_card : I.card = if l = 0 then 0 else l - 1) :
    (∀ j : Fin k, j.1 = 0 → 1 ≤ equidistOptimalCounts k m l I j) ∧
      (∀ j : Fin k, j.1 ≠ 0 → 2 ≤ equidistOptimalCounts k m l I j) ∧
      ∑ j : Fin k, equidistOptimalCounts k m l I j = n + k - 1 := by
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    push Not at hm0
    have : m = 0 := by omega
    subst this
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    dsimp only [equidistOptimalCounts]
    rw [ite_eq_left hj]
    split_ifs <;> omega
  · intro j hj
    dsimp only [equidistOptimalCounts]
    rw [ite_eq_right hj]
    split_ifs <;> omega
  · have hsp := Finset.add_sum_erase Finset.univ (equidistOptimalCounts k m l I)
      (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    rw [← hsp]
    have h0 : equidistOptimalCounts k m l I ⟨0, hk⟩ = if l = 0 then m else m + 1 := by
      simp [equidistOptimalCounts]
    have herase : ∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k), equidistOptimalCounts k m l I j =
        (k - 1) * (m + 1) + I.card := by
      have hdecomp := Finset.sum_sdiff hI_sub (f := equidistOptimalCounts k m l I)
      have hsum_I : ∑ j ∈ I, equidistOptimalCounts k m l I j = I.card * (m + 2) := by
        have ht : ∀ j ∈ I, equidistOptimalCounts k m l I j = m + 2 := by
          intro j hj
          have hj_ne : j.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp (hI_sub hj)).1 (Fin.ext h0')
          simp [equidistOptimalCounts, hj_ne, hj]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
      have hsum_rest : ∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k) \ I,
          equidistOptimalCounts k m l I j = (k - 1 - I.card) * (m + 1) := by
        have ht : ∀ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k) \ I,
            equidistOptimalCounts k m l I j = m + 1 := by
          intro j hj
          have hmem := Finset.mem_sdiff.mp hj
          have hj_ne : j.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hmem.1).1 (Fin.ext h0')
          simp [equidistOptimalCounts, hj_ne, hmem.2]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul,
          Finset.card_sdiff_of_subset hI_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      have hI_le : I.card ≤ k - 1 := by
        calc I.card ≤ (Finset.univ.erase (⟨0, hk⟩ : Fin k)).card := Finset.card_le_card hI_sub
          _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin]
      rw [← hdecomp, hsum_I, hsum_rest]
      zify [hI_le, hk]
      ring
    rw [h0, herase, hI_card]
    have hnk : 1 ≤ n + k := by omega
    by_cases hl0 : l = 0
    · subst hl0
      simp only [↓reduceIte, add_zero]
      zify [hk, hnk] at hdiv ⊢
      have hring : (m : ℤ) + ((k : ℤ) - 1) * ((m : ℤ) + 1) =
          (m : ℤ) * (k : ℤ) + (k : ℤ) - 1 := by ring
      linarith
    · simp only [hl0, ↓reduceIte]
      have h1 : 1 ≤ l := by omega
      zify [hk, h1, hnk] at hdiv ⊢
      nlinarith

private lemma equidistDistortion_optimalCounts_eq {k m l : ℕ} (hk : 1 ≤ k) (hl : l < k)
    {I : Finset (Fin k)} (hI_sub : I ⊆ Finset.univ.erase ⟨0, hk⟩)
    (hI_card : I.card = if l = 0 then 0 else l - 1) :
    equidistDistortion k (equidistOptimalCounts k m l I) =
      if l = 0 then
        1 / (3 * (k : ℝ) ^ 3 * (2 * (m : ℝ) - 1) ^ 2) +
          ((k - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 3 * (m : ℝ) ^ 2)
      else
        1 / (3 * (k : ℝ) ^ 3 * (2 * (m : ℝ) + 1) ^ 2) +
          ((l - 1 : ℕ) : ℝ) / (12 * (k : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 2) +
          ((k - l : ℕ) : ℝ) / (12 * (k : ℝ) ^ 3 * (m : ℝ) ^ 2) := by
  rw [equidistDistortion_of_pos hk]
  have h0 : equidistOptimalCounts k m l I ⟨0, hk⟩ = if l = 0 then m else m + 1 := by
    simp [equidistOptimalCounts]
  have hdecomp := Finset.sum_sdiff hI_sub
    (f := fun j : Fin k ↦
      1 / (12 * (k : ℝ) ^ 3 * ((equidistOptimalCounts k m l I j : ℝ) - 1) ^ 2))
  have hsum_I : ∑ j ∈ I,
      1 / (12 * (k : ℝ) ^ 3 * ((equidistOptimalCounts k m l I j : ℝ) - 1) ^ 2) =
      (I.card : ℝ) / (12 * (k : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 2) := by
    have ht : ∀ j ∈ I,
        1 / (12 * (k : ℝ) ^ 3 * ((equidistOptimalCounts k m l I j : ℝ) - 1) ^ 2) =
          1 / (12 * (k : ℝ) ^ 3 * ((m : ℝ) + 1) ^ 2) := by
      intro j hj
      have hj_ne : j.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp (hI_sub hj)).1 (Fin.ext h0')
      have hc : equidistOptimalCounts k m l I j = m + 2 := by
        simp [equidistOptimalCounts, hj_ne, hj]
      rw [hc]; push_cast; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hsum_rest : ∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k) \ I,
      1 / (12 * (k : ℝ) ^ 3 * ((equidistOptimalCounts k m l I j : ℝ) - 1) ^ 2) =
      ((k - 1 - I.card : ℕ) : ℝ) / (12 * (k : ℝ) ^ 3 * (m : ℝ) ^ 2) := by
    have ht : ∀ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k) \ I,
        1 / (12 * (k : ℝ) ^ 3 * ((equidistOptimalCounts k m l I j : ℝ) - 1) ^ 2) =
          1 / (12 * (k : ℝ) ^ 3 * (m : ℝ) ^ 2) := by
      intro j hj
      have hmem := Finset.mem_sdiff.mp hj
      have hj_ne : j.1 ≠ 0 := fun h0' ↦ (Finset.mem_erase.mp hmem.1).1 (Fin.ext h0')
      have hc : equidistOptimalCounts k m l I j = m + 1 := by
        simp [equidistOptimalCounts, hj_ne, hmem.2]
      rw [hc]; push_cast; ring
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hI_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, mul_one_div]
  rw [h0, ← hdecomp, hsum_I, hsum_rest, hI_card]
  by_cases hl0 : l = 0
  · subst hl0
    simp only [↓reduceIte, Nat.sub_zero, Nat.cast_zero, zero_div, add_zero]
  · simp only [hl0, ↓reduceIte]
    have h1 : k - 1 - (l - 1) = k - l := by omega
    rw [h1]; push_cast; ring

/-- Theorem 4.4, necessity: for $n = m k + \ell \ge k$ ($0 \le \ell < k$), any
conditional optimal set $\gamma$ of $n$-points has the exact subinterval counts in `(i)` or
`(ii)`. -/
theorem theo2_equidist_optimal_necessity {k n m l : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    (hdiv : n = m * k + l) (hl : l < k) {γ : Finset ℝ}
    (hopt : IsCondOptimalSet (uniformIcc 0 1) (equidistBeta k) n γ) :
    (l = 0 →
      (@Finset.filter ℝ (· ∈ equidistSubIcc k 1) (Classical.decPred _) γ).card = m ∧
      (∀ j : Fin k, j.1 ≠ 0 →
        (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) γ).card =
          m + 1) ∧
      γ = equidistCodebook k (equidistOptimalCounts k m 0 ∅)) ∧
    (1 ≤ l →
      ∃ I ⊆ Finset.univ.erase (⟨0, hk⟩ : Fin k),
        I.card = l - 1 ∧
        (@Finset.filter ℝ (· ∈ equidistSubIcc k 1) (Classical.decPred _) γ).card = m + 1 ∧
        (∀ j ∈ I,
          (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) γ).card =
            m + 2) ∧
        (∀ j ∈ (Finset.univ.erase (⟨0, hk⟩ : Fin k)) \ I,
          (@Finset.filter ℝ (· ∈ equidistSubIcc k (j.1 + 1)) (Classical.decPred _) γ).card =
            m + 1) ∧
        γ = equidistCodebook k (equidistOptimalCounts k m l I)) := by
  classical
  obtain ⟨_, _, hsum, _, _, hγ_eq, _⟩ := equidist_optimalSet_eq hk hn hopt
  let counts : Fin k → ℕ := fun j ↦ (γ.filter (· ∈ equidistSubIcc k (j.1 + 1))).card
  let a := counts ⟨0, hk⟩
  let I : Finset (Fin k) := (Finset.univ.erase ⟨0, hk⟩).filter (fun j ↦ counts j = a + 1)
  have hI_sub : I ⊆ Finset.univ.erase ⟨0, hk⟩ := Finset.filter_subset _ _
  have hI_le : I.card ≤ k - 1 := by
    calc I.card ≤ (Finset.univ.erase (⟨0, hk⟩ : Fin k)).card := Finset.card_le_card hI_sub
      _ = k - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
  have hsum_decomp : ∑ j : Fin k, counts j = k * a + I.card := by
    have h1 := Finset.add_sum_erase Finset.univ counts (Finset.mem_univ (⟨0, hk⟩ : Fin k))
    have h2 := Finset.sum_sdiff hI_sub (f := counts)
    have hsum_I : ∑ j ∈ I, counts j = I.card * (a + 1) := by
      have ht : ∀ j ∈ I, counts j = a + 1 := fun j hj ↦ (Finset.mem_filter.mp hj).2
      rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
    have hsum_rest : ∑ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k) \ I, counts j =
        (k - 1 - I.card) * a := by
      have ht : ∀ j ∈ Finset.univ.erase (⟨0, hk⟩ : Fin k) \ I, counts j = a := by
        intro j hj
        have hmem := Finset.mem_sdiff.mp hj
        have hj_ne : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hmem.1).1 (Fin.ext h0)
        have hbounds := equidist_optimal_first_vs_interior_counts hk hn hopt hj_ne
        have hnot_eq : counts j ≠ a + 1 := fun heq ↦
          hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, heq⟩)
        dsimp only [a, counts] at hbounds hnot_eq ⊢
        simp only [zero_add] at hbounds hnot_eq ⊢
        omega
      rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul,
        Finset.card_sdiff_of_subset hI_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [← h1, ← h2, hsum_I, hsum_rest]
    change a + ((k - 1 - I.card) * a + I.card * (a + 1)) = k * a + I.card
    zify [hk, hI_le]
    ring
  refine ⟨?_, ?_⟩
  · intro hl0
    subst hl0
    have hI_nonneg : (0 : ℤ) ≤ (I.card : ℤ) := Nat.cast_nonneg _
    have hI_le_z : (I.card : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hmk_comm : m * k = k * m := Nat.mul_comm m k
    have hsum' : ∑ j, counts j = n + k - 1 := hsum
    have ha_eq : a = m := by
      have htot : k * a + I.card = k * m + (k - 1) := by
        change ∑ j, counts j = k * a + I.card at hsum_decomp
        omega
      zify [hk, hI_le] at htot ⊢
      by_cases hlt : (a : ℤ) < (m : ℤ)
      · have hka : (k : ℤ) * ((a : ℤ) + 1) ≤ (k : ℤ) * (m : ℤ) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith [show (k : ℤ) * ((a : ℤ) + 1) = (k : ℤ) * (a : ℤ) + (k : ℤ) by ring]
      · by_cases hgt : (m : ℤ) < (a : ℤ)
        · have hka : (k : ℤ) * ((m : ℤ) + 1) ≤ (k : ℤ) * (a : ℤ) :=
            mul_le_mul_of_nonneg_left (by omega) (by positivity)
          linarith [show (k : ℤ) * ((m : ℤ) + 1) = (k : ℤ) * (m : ℤ) + (k : ℤ) by ring]
        · omega
    have hI_card : I.card = k - 1 := by
      have htot : k * a + I.card = k * m + (k - 1) := by
        change ∑ j, counts j = k * a + I.card at hsum_decomp
        omega
      rw [ha_eq] at htot
      zify [hk] at htot ⊢
      linarith
    have hI_eq : I = Finset.univ.erase ⟨0, hk⟩ :=
      Finset.eq_of_subset_of_card_le hI_sub (by
        rw [hI_card, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin])
    have hcnt0 : (γ.filter (· ∈ equidistSubIcc k 1)).card = m := ha_eq
    have hcntj : ∀ j : Fin k, j.1 ≠ 0 →
        (γ.filter (· ∈ equidistSubIcc k (j.1 + 1))).card = m + 1 := by
      intro j hj
      have hj_mem : j ∈ I := by
        rw [hI_eq]
        exact Finset.mem_erase.mpr ⟨fun h0 ↦ hj (congrArg Fin.val h0), Finset.mem_univ j⟩
      have h := (Finset.mem_filter.mp hj_mem).2
      dsimp only [counts, a] at h ha_eq ⊢
      simp only [zero_add] at h ha_eq ⊢
      omega
    have hcounts_fn : counts = equidistOptimalCounts k m 0 ∅ := by
      ext j
      by_cases hj : j.1 = 0
      · have hj_eq : j = ⟨0, hk⟩ := Fin.ext hj
        rw [hj_eq]
        simpa [equidistOptimalCounts] using ha_eq
      · rw [equidistOptimalCounts_def, ite_eq_right hj, ite_eq_right (Finset.notMem_empty j)]
        exact hcntj j hj
    refine ⟨hcnt0, hcntj, ?_⟩
    rw [hγ_eq]
    change equidistCodebook k counts = _
    rw [hcounts_fn]
  · intro hl1
    have hI_nonneg : (0 : ℤ) ≤ (I.card : ℤ) := Nat.cast_nonneg _
    have hI_le_z : (I.card : ℤ) ≤ (k : ℤ) - 1 := by omega
    have hl1_z : (1 : ℤ) ≤ (l : ℤ) := by exact_mod_cast hl1
    have hmk_comm : m * k = k * m := Nat.mul_comm m k
    have hsum' : ∑ j, counts j = n + k - 1 := hsum
    have ha_eq : a = m + 1 := by
      have htot : k * a + I.card = k * m + l + (k - 1) := by
        change ∑ j, counts j = k * a + I.card at hsum_decomp
        omega
      zify [hk, hI_le] at htot hl ⊢
      by_cases hlt : (a : ℤ) < (m : ℤ) + 1
      · have hka : (k : ℤ) * ((a : ℤ) + 1) ≤ (k : ℤ) * ((m : ℤ) + 1) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith [show (k : ℤ) * ((a : ℤ) + 1) = (k : ℤ) * (a : ℤ) + (k : ℤ) by ring]
      · by_cases hgt : (m : ℤ) + 1 < (a : ℤ)
        · have hka : (k : ℤ) * ((m : ℤ) + 2) ≤ (k : ℤ) * (a : ℤ) :=
            mul_le_mul_of_nonneg_left (by omega) (by positivity)
          linarith [show (k : ℤ) * ((m : ℤ) + 2) = (k : ℤ) * (m : ℤ) + 2 * (k : ℤ) by ring]
        · omega
    have hI_card : I.card = l - 1 := by
      have htot : k * a + I.card = k * m + l + (k - 1) := by
        change ∑ j, counts j = k * a + I.card at hsum_decomp
        omega
      rw [ha_eq] at htot
      zify [hk, hl1] at htot ⊢
      linarith
    have hcnt0 : (γ.filter (· ∈ equidistSubIcc k 1)).card = m + 1 := ha_eq
    have hcnt_I : ∀ j ∈ I, (γ.filter (· ∈ equidistSubIcc k (j.1 + 1))).card = m + 2 := by
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      dsimp only [counts, a] at h ha_eq ⊢
      simp only [zero_add] at h ha_eq ⊢
      omega
    have hcnt_rest : ∀ j ∈ (Finset.univ.erase (⟨0, hk⟩ : Fin k)) \ I,
        (γ.filter (· ∈ equidistSubIcc k (j.1 + 1))).card = m + 1 := by
      intro j hj
      have hmem := Finset.mem_sdiff.mp hj
      have hj_ne : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hmem.1).1 (Fin.ext h0)
      have hbounds := equidist_optimal_first_vs_interior_counts hk hn hopt hj_ne
      have hnot_eq : counts j ≠ a + 1 := fun heq ↦
        hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, heq⟩)
      dsimp only [counts, a] at hbounds hnot_eq ha_eq ⊢
      simp only [zero_add] at hbounds hnot_eq ha_eq ⊢
      omega
    have hcounts_fn : counts = equidistOptimalCounts k m l I := by
      ext j
      by_cases hj : j.1 = 0
      · have hj_eq : j = ⟨0, hk⟩ := Fin.ext hj
        have hl0 : l ≠ 0 := by omega
        rw [hj_eq]
        simpa [equidistOptimalCounts, hl0] using ha_eq
      · by_cases hjI : j ∈ I
        · rw [equidistOptimalCounts_def, ite_eq_right hj, ite_eq_left hjI]
          exact hcnt_I j hjI
        · have hj_rest : j ∈ (Finset.univ.erase (⟨0, hk⟩ : Fin k)) \ I :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
              ⟨fun h0 ↦ hj (congrArg Fin.val h0), Finset.mem_univ j⟩, hjI⟩
          rw [equidistOptimalCounts_def, ite_eq_right hj, ite_eq_right hjI]
          exact hcnt_rest j hj_rest
    refine ⟨I, hI_sub, hI_card, hcnt0, hcnt_I, hcnt_rest, ?_⟩
    rw [hγ_eq]
    change equidistCodebook k counts = _
    rw [hcounts_fn]

/-- Theorem 4.4, sufficiency: every codebook built from the count
assignments in `(i)` or `(ii)` is a conditional optimal set of `n`-points. -/
theorem theo2_equidist_optimal_sufficiency {k n m l : ℕ} (hk : 1 ≤ k) (hn : k ≤ n)
    (hdiv : n = m * k + l) (hl : l < k) :
    (l = 0 →
      IsCondOptimalSet (uniformIcc 0 1) (equidistBeta k) n
        (equidistCodebook k (equidistOptimalCounts k m 0 ∅))) ∧
    (1 ≤ l → ∀ {I : Finset (Fin k)},
      I ⊆ Finset.univ.erase (⟨0, hk⟩ : Fin k) → I.card = l - 1 →
        IsCondOptimalSet (uniformIcc 0 1) (equidistBeta k) n
          (equidistCodebook k (equidistOptimalCounts k m l I))) := by
  classical
  obtain ⟨γ0, hopt0⟩ := exists_isCondOptimalSet_equidist hk hn
  have hnec := theo2_equidist_optimal_necessity hk hn hdiv hl hopt0
  refine ⟨?_, ?_⟩
  · intro hl0
    obtain ⟨_, _, hγ0_eq⟩ := hnec.1 hl0
    rwa [← hγ0_eq]
  · intro hl1 I hI_sub hI_card
    obtain ⟨I0, hI0_sub, hI0_card, _, _, _, hγ0_eq⟩ := hnec.2 hl1
    have hl0 : l ≠ 0 := by omega
    obtain ⟨hc0, hc1, hsum⟩ := equidistOptimalCounts_props hk hn hdiv hl hI_sub
      (by simp [hl0, hI_card])
    obtain ⟨hc0', hc1', _⟩ := equidistOptimalCounts_props hk hn hdiv hl hI0_sub
      (by simp [hl0, hI0_card])
    let γ := equidistCodebook k (equidistOptimalCounts k m l I)
    have hβγ : equidistBeta k ⊆ γ := equidistBeta_subset_equidistCodebook _ hc0 hc1
    have hcard_le : γ.card ≤ n := by
      have hc := card_equidistCodebook_add hk _ hc0 hc1
      dsimp only [γ]
      omega
    have hdist_eq : distortion (uniformIcc 0 1) γ =
        condQuantError (uniformIcc 0 1) (equidistBeta k) n := by
      dsimp only [γ]
      rw [distortion_equidistCodebook hk _ hc0 hc1,
        equidistDistortion_optimalCounts_eq hk hl hI_sub (by simp [hl0, hI_card]),
        ← equidistDistortion_optimalCounts_eq hk hl hI0_sub (by simp [hl0, hI0_card]),
        ← distortion_equidistCodebook hk _ hc0' hc1',
        ← hγ0_eq, hopt0.2.2.1]
    exact ⟨hβγ, hcard_le, hdist_eq,
      fun b hb ↦ uniformIcc01_voronoiRegion_pos (equidistBeta_subset_Icc hk hb) (hβγ hb)⟩

end OptimalCounts

section Examples

/-- Optimal subinterval counts `(4, 5, 4, 5, 5)` for `k = 5, n = 19` in Example 4.7. -/
def exam1Counts : Fin 5 → ℕ :=
  equidistOptimalCounts 5 3 4 {1, 3, 4}

/-- Explicit 19-point conditional optimal set $\alpha_{19}$ in Example 4.7. -/
noncomputable def exam1Alpha19 : Finset ℝ :=
  {1 / 35, 3 / 35, 1 / 7, 1 / 5, 1 / 4, 3 / 10, 7 / 20, 2 / 5, 7 / 15, 8 / 15, 3 / 5,
    13 / 20, 7 / 10, 3 / 4, 4 / 5, 17 / 20, 9 / 10, 19 / 20, 1}

/-- Example 4.7, part 1: for $k = 5$, $\beta_5 = \{1/5, 2/5, 3/5, 4/5, 1\}$ and
$V_5 = 2 / 375$. -/
theorem exam1_beta5 :
    equidistBeta 5 = {1 / 5, 2 / 5, 3 / 5, 4 / 5, 1} ∧
      condQuantError (uniformIcc 0 1) (equidistBeta 5) 5 = 2 / 375 := by
  refine ⟨?_, ?_⟩
  · have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [equidistBeta_def, hIcc]
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨m, rfl | rfl | rfl | rfl | rfl, rfl⟩ <;> norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, by norm_num⟩
      · exact ⟨2, Or.inr (Or.inl rfl), by norm_num⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
      · exact ⟨4, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by norm_num⟩
      · exact ⟨5, Or.inr (Or.inr (Or.inr (Or.inr rfl))), by norm_num⟩
  · rw [condQuantError_equidistBeta (by omega)]
    norm_num

private lemma gridRightSet_four (u v : ℝ) :
    gridRightSet u v 4 =
      {gridRight u v 4 0, gridRight u v 4 1, gridRight u v 4 2, gridRight u v 4 3} := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [gridRightSet_def, huniv]
  simp only [Finset.image_insert, Finset.image_singleton]

private lemma gridBothSet_four (u v : ℝ) :
    gridBothSet u v 4 =
      {gridBoth u v 4 0, gridBoth u v 4 1, gridBoth u v 4 2, gridBoth u v 4 3} := by
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [gridBothSet_def, huniv]
  simp only [Finset.image_insert, Finset.image_singleton]

private lemma gridBothSet_five (u v : ℝ) :
    gridBothSet u v 5 =
      {gridBoth u v 5 0, gridBoth u v 5 1, gridBoth u v 5 2,
        gridBoth u v 5 3, gridBoth u v 5 4} := by
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [gridBothSet_def, huniv]
  simp only [Finset.image_insert, Finset.image_singleton]

/-- Example 4.7, part 2: for $k = 5$ and $n = 19$ ($m = 3, \ell = 4$) with
$I = \{2, 4, 5\}$, the codebook equals `exam1Alpha19`, is a conditional optimal set of
19-points, and $V_{19} = 2683 / 10584000$. -/
theorem exam1_alpha19 :
    equidistCodebook 5 exam1Counts = exam1Alpha19 ∧
      IsCondOptimalSet (uniformIcc 0 1) (equidistBeta 5) 19 exam1Alpha19 ∧
      condQuantError (uniformIcc 0 1) (equidistBeta 5) 19 = 2683 / 10584000 := by
  classical
  have huniv5 :
      (Finset.univ : Finset (Fin 5)) = insert 0 (insert 1 (insert 2 (insert 3 (insert 4 ∅)))) := by
    decide
  have hc0 : exam1Counts 0 = 4 := by decide
  have hc1 : exam1Counts 1 = 5 := by decide
  have hc2 : exam1Counts 2 = 4 := by decide
  have hc3 : exam1Counts 3 = 5 := by decide
  have hc4 : exam1Counts 4 = 5 := by decide
  have hp0 : equidistPiece 5 exam1Counts 0 = gridRightSet 0 (1 / (5 : ℝ)) 4 := by
    rw [equidistPiece_zero _ rfl, hc0]; norm_num
  have hp1 : equidistPiece 5 exam1Counts 1 =
      gridBothSet ((1 : ℝ) / 5) (((1 : ℝ) + 1) / 5) 5 := by
    rw [equidistPiece_of_ne_zero _ (by decide), hc1]; norm_num
  have hp2 : equidistPiece 5 exam1Counts 2 =
      gridBothSet ((2 : ℝ) / 5) (((2 : ℝ) + 1) / 5) 4 := by
    rw [equidistPiece_of_ne_zero _ (by decide), hc2]; norm_num
  have hp3 : equidistPiece 5 exam1Counts 3 =
      gridBothSet ((3 : ℝ) / 5) (((3 : ℝ) + 1) / 5) 5 := by
    rw [equidistPiece_of_ne_zero _ (by decide), hc3]; norm_num
  have hp4 : equidistPiece 5 exam1Counts 4 =
      gridBothSet ((4 : ℝ) / 5) (((4 : ℝ) + 1) / 5) 5 := by
    rw [equidistPiece_of_ne_zero _ (by decide), hc4]; norm_num
  have hcode : equidistCodebook 5 exam1Counts = exam1Alpha19 := by
    rw [equidistCodebook_def, huniv5]
    simp only [Finset.biUnion_insert, Finset.biUnion_empty, Finset.union_empty,
      hp0, hp1, hp2, hp3, hp4, gridRightSet_four, gridBothSet_four, gridBothSet_five]
    norm_num [gridRight_def, gridBoth_def]
    ext x
    simp only [exam1Alpha19, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hI_sub : ({1, 3, 4} : Finset (Fin 5)) ⊆ Finset.univ.erase ⟨0, by omega⟩ := by decide
  have hI_card : ({1, 3, 4} : Finset (Fin 5)).card = 3 := by decide
  have hopt19 : IsCondOptimalSet (uniformIcc 0 1) (equidistBeta 5) 19 exam1Alpha19 := by
    have h := (theo2_equidist_optimal_sufficiency (k := 5) (n := 19) (m := 3) (l := 4)
      (by omega) (by omega) rfl (by omega)).2 (by omega) hI_sub hI_card
    change IsCondOptimalSet (uniformIcc 0 1) (equidistBeta 5) 19
      (equidistCodebook 5 exam1Counts) at h
    rwa [hcode] at h
  have herr19 : condQuantError (uniformIcc 0 1) (equidistBeta 5) 19 = 2683 / 10584000 := by
    rw [← hopt19.2.2.1, ← hcode,
      distortion_equidistCodebook (by omega) exam1Counts
        (fun j hj ↦ by fin_cases j <;> decide)
        (fun j hj ↦ by fin_cases j <;> decide),
      equidistDistortion_of_pos (by omega)]
    have h0_eq : (⟨0, by omega⟩ : Fin 5) = 0 := rfl
    have herase : Finset.univ.erase (⟨0, by omega⟩ : Fin 5) = {1, 2, 3, 4} := by decide
    rw [herase, h0_eq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true]
    rw [hc0, hc1, hc2, hc3, hc4]
    norm_num
  exact ⟨hcode, hopt19, herr19⟩

end Examples

end Papers.arxiv_2402_08036
