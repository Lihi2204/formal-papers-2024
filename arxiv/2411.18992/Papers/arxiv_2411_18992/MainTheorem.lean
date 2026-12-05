module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irena Hrastnik Ladinek, "Optimal
   $L(2,1)$-labeling of certain strong graph bundles cycles over cycles", arXiv:2411.18992,
   https://arxiv.org/abs/2411.18992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18992.ModularArithmetic
public import Papers.arxiv_2411_18992.BundlePreliminaries
public import Papers.arxiv_2411_18992.SpanningProductLabeling

import Mathlib.Tactic.Ring

/-!
# Main Theorem: Optimal $L(2, 1)$-Labeling of Cyclic Cycle Bundles

Formalization of Step 2 and the main theorem from Irena Hrastnik Ladinek's
*Optimal $L(2,1)$-labeling of certain strong graph bundles cycles over cycles* (`arXiv:2411.18992`),
establishing $\lambda(C_m \boxtimes^{\sigma_\ell} C_n) = 10$ whenever $m \ge 3$, $11 \mid n$,
and $\ell \equiv 11k + (-1)^a 4m \pmod n$ or $\ell \equiv 11k + (-1)^a 3m \pmod n$ for
$a \in \{1, 2\}$, together with the corresponding general single-twist normal-form theorem over
cycles and the $C_{13} \boxtimes^{\sigma_\ell} C_{11}$ benchmark instances. All results are
proved under standard Lean axioms.

## Main declarations

* **Step 2(a) seam and full adjacency separation**: `fLabel_seam_adj`,
  `fLabel_adj_cyclicCycleBundle`, `gLabel_seam_adj`, `gLabel_adj_cyclicCycleBundle`.
* **Step 2(b) distance-2 separation, $L(2,1)$-labelings, and upper bounds**:
  `fLabel_dist2_cyclicCycleBundle`, `fLabel_isL21Labeling_cyclicCycleBundle`,
  `fLabel_hasL21Span_cyclicCycleBundle`, `cyclicCycleBundle_lambda_le_ten_of_fForm`,
  `gLabel_dist2_cyclicCycleBundle`, `gLabel_isL21Labeling_cyclicCycleBundle`,
  `gLabel_hasL21Span_cyclicCycleBundle`, `cyclicCycleBundle_lambda_le_ten_of_gForm`.
* **Main Theorem**: `theorem_one_lambda_eq_ten`,
  `theorem_one_lambda_eq_ten_nat`, `strongBundle_cycle_lambda_eq_ten`.
* **Concrete $C_{13} \boxtimes^{\sigma_\ell} C_{11}$ and untwisted $C_{11} \boxtimes C_{11}$
  instances**: `cycle13_bundle11_shift3_isL21Labeling`,
  `cycle13_bundle11_shift8_isL21Labeling`, `cycle13_bundle11_shift5_isL21Labeling`,
  `cycle13_bundle11_shift6_isL21Labeling`, `cycle13_bundle11_shift3_lambdaNumber_eq_ten`,
  `cycle13_bundle11_shift8_lambdaNumber_eq_ten`, `cycle13_bundle11_shift5_lambdaNumber_eq_ten`,
  `cycle13_bundle11_shift6_lambdaNumber_eq_ten`, `cycle11_strongProd_cycle11_lambdaNumber_eq_ten`.

## Source correspondence

`main.tex`:
* Section 3, Step 2(a) (`main.tex` lines 219--265): `fLabel_seam_adj`,
  `fLabel_adj_cyclicCycleBundle`, `gLabel_seam_adj`, `gLabel_adj_cyclicCycleBundle`.
* Section 3, Step 2(b) (`main.tex` lines 267--290): `fLabel_dist2_cyclicCycleBundle`,
  `fLabel_isL21Labeling_cyclicCycleBundle`, `fLabel_hasL21Span_cyclicCycleBundle`,
  `cyclicCycleBundle_lambda_le_ten_of_fForm`, `gLabel_dist2_cyclicCycleBundle`,
  `gLabel_isL21Labeling_cyclicCycleBundle`, `gLabel_hasL21Span_cyclicCycleBundle`,
  `cyclicCycleBundle_lambda_le_ten_of_gForm`.
* Section 3, Theorem `\label{izrek1}` (`main.tex` lines 170--173, 291--293) and normal form
  (Section 2, lines 132--135): `theorem_one_lambda_eq_ten`, `theorem_one_lambda_eq_ten_nat`,
  `strongBundle_cycle_lambda_eq_ten`.
* Section 3, Example and Figure `\ref{slika1}` (`main.tex` lines 295--298):
  `cycle13_bundle11_shift*_isL21Labeling` and `cycle13_bundle11_shift*_lambdaNumber_eq_ten`.

## Formalization Notes

None for the theorem statements formalized in this module; the proofs avoid the false forward
implication of Section 2 and the Step 2(b)(i) misprint in `main.tex`
line 275 by invoking `corollary_one_sufficient` and `step2_seam_dist2_same_g_diff_bounds` from
`ModularArithmetic`.
-/

public section

namespace Papers.arxiv_2411_18992

open SimpleGraph

/-! ### 1. Private Seam-Separation Helpers -/

private lemma two_le_of_pos_of_eleven_dvd {n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n) :
    2 ≤ n := by
  obtain ⟨q, rfl⟩ := hn_dvd
  omega

private lemma three_le_of_pos_of_eleven_dvd {n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n) :
    3 ≤ n := by
  obtain ⟨q, rfl⟩ := hn_dvd
  omega

private lemma fin_coe_sub_of_add {m : ℕ} {i : Fin m} {c : ℕ} (h : i.val + c = m) :
    (i : ℤ) = (m : ℤ) - (c : ℤ) := by
  have h' : (i : ℤ) + (c : ℤ) = (m : ℤ) := by exact_mod_cast h
  omega

private lemma natAbs_sub_comm_le {p : ℕ} {x y : ℤ} (h : p ≤ (x - y).natAbs) :
    p ≤ (y - x).natAbs := by
  rwa [← Int.natAbs_neg, neg_sub]

private lemma seam_label_natAbs_sub_ge {n p : ℕ} (hn_dvd : 11 ∣ n)
    {u w : ℕ} {c₁ c₂ i₁ i₂ j₁ j₂ s d : ℤ}
    (hu : (u : ℤ) = (c₁ * i₁ + c₂ * j₁) % 11)
    (hw : (w : ℤ) = (c₁ * i₂ + c₂ * j₂) % 11)
    (hj : j₂ = (j₁ + s) % (n : ℤ)) (hp : 1 ≤ p)
    (hd : c₁ * i₁ - c₁ * i₂ - c₂ * s = d)
    (hlo : (p : ℤ) ≤ |d| % 11) (hhi : |d| % 11 ≤ 11 - (p : ℤ)) :
    p ≤ ((u : ℤ) - (w : ℤ)).natAbs := by
  let x : ℤ := c₁ * i₁ + c₂ * j₁
  let y : ℤ := c₁ * i₂ + c₂ * (j₁ + s)
  have hu' : (u : ℤ) = x % 11 := hu
  have hw' : (w : ℤ) = y % 11 := by
    rw [hw, hj, Int.add_emod, Int.mul_emod c₂, emod_eleven_eq_of_dvd hn_dvd,
      ← Int.mul_emod, ← Int.add_emod]
  have hxy : x - y = d := by dsimp [x, y]; rw [← hd]; ring
  have hcor := corollary_one_sufficient x y 11 p (by decide) (by exact_mod_cast hp)
    (hxy ▸ hlo) (hxy ▸ hhi)
  rw [← hu', ← hw', ← Int.natCast_natAbs] at hcor
  exact Int.ofNat_le.mp hcor

private lemma fLabel_seam_natAbs_sub_ge {m n p : ℕ} (hn_dvd : 11 ∣ n) (a : ℕ)
    {u w : Fin m × Fin n} {s d : ℤ}
    (hs : (w.2 : ℤ) = ((u.2 : ℤ) + s) % (n : ℤ)) (hp : 1 ≤ p)
    (hd : 2 * (u.1 : ℤ) - 2 * (w.1 : ℤ) - (4 + (a : ℤ)) * s = d)
    (hlo : (p : ℤ) ≤ |d| % 11) (hhi : |d| % 11 ≤ 11 - (p : ℤ)) :
    p ≤ ((fLabel a u : ℤ) - (fLabel a w : ℤ)).natAbs :=
  seam_label_natAbs_sub_ge hn_dvd (coe_fLabel a u) (coe_fLabel a w) hs hp hd hlo hhi

private lemma gLabel_seam_natAbs_sub_ge {m n p : ℕ} (hn_dvd : 11 ∣ n) (a : ℕ)
    {u w : Fin m × Fin n} {s d : ℤ}
    (hs : (w.2 : ℤ) = ((u.2 : ℤ) + s) % (n : ℤ)) (hp : 1 ≤ p)
    (hd : (4 + (a : ℤ)) * (u.1 : ℤ) - (4 + (a : ℤ)) * (w.1 : ℤ) - 2 * s = d)
    (hlo : (p : ℤ) ≤ |d| % 11) (hhi : |d| % 11 ≤ 11 - (p : ℤ)) :
    p ≤ ((gLabel a u : ℤ) - (gLabel a w : ℤ)).natAbs :=
  seam_label_natAbs_sub_ge hn_dvd (coe_gLabel a u) (coe_gLabel a w) hs hp hd hlo hhi

/-! ### 2. Step 2(a): Seam and Full Adjacency Separation -/

section StepTwoAdj

/-- Seam adjacency separation for `fLabel a`: vertices across fibers `m - 1` and `0` related by
a seam shift `j' ∈ {-1, 0, 1}` with `11 ∣ n` and `ℓ = (11 * k + (-1) ^ a * 4 * m) % n` receive
`fLabel a` labels differing by at least `2`. -/
theorem fLabel_seam_adj {m n : ℕ} (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 4 * (m : ℤ)) % (n : ℤ))
    {v w : Fin m × Fin n} (hv : v.1.val + 1 = m) (hw : w.1.val = 0)
    {j' : ℤ} (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1)
    (hw2 : (w.2 : ℤ) = ((v.2 : ℤ) + j' + ℓ) % (n : ℤ)) :
    2 ≤ ((fLabel a v : ℤ) - (fLabel a w : ℤ)).natAbs := by
  obtain ⟨k', hk'⟩ := exists_shift_rep_of_mod hn_dvd k hℓ
  obtain ⟨hlo, hhi⟩ := step2_seam_adj_f_diff_bounds ha hj' hk'
  refine fLabel_seam_natAbs_sub_ge hn_dvd a (by rw [hw2, add_assoc]) (by decide) ?_
    hlo (by omega)
  rw [fin_coe_sub_of_add hv, (by exact_mod_cast hw : (w.1 : ℤ) = 0)]
  ring

/-- Full adjacency separation for `fLabel a` on `cyclicCycleBundle m hm n ℓ` when
`ℓ = (11 * k + (-1) ^ a * 4 * m) % n`. -/
theorem fLabel_adj_cyclicCycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 4 * (m : ℤ)) % (n : ℤ))
    {v w : Fin m × Fin n} (hadj : (cyclicCycleBundle m hm n ℓ).Adj v w) :
    2 ≤ ((fLabel a v : ℤ) - (fLabel a w : ℤ)).natAbs := by
  rcases (cyclicCycleBundle_adj_iff_path_or_seam hm ℓ).mp hadj with
      hpath | ⟨hv, hw, j', hj', hw2⟩ | ⟨hv, hw, j', hj', hv2⟩
  · exact fLabel_adj_pathProd_cycle hn_pos hn_dvd ha hpath
  · exact fLabel_seam_adj hn_dvd ha k hℓ hv hw hj' hw2
  · exact natAbs_sub_comm_le (fLabel_seam_adj hn_dvd ha k hℓ hw hv hj' hv2)

/-- Seam adjacency separation for `gLabel a`: vertices across fibers `m - 1` and `0` related by
a seam shift `j' ∈ {-1, 0, 1}` with `11 ∣ n` and `ℓ = (11 * k + (-1) ^ a * 3 * m) % n` receive
`gLabel a` labels differing by at least `2`. -/
theorem gLabel_seam_adj {m n : ℕ} (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 3 * (m : ℤ)) % (n : ℤ))
    {v w : Fin m × Fin n} (hv : v.1.val + 1 = m) (hw : w.1.val = 0)
    {j' : ℤ} (hj' : j' = -1 ∨ j' = 0 ∨ j' = 1)
    (hw2 : (w.2 : ℤ) = ((v.2 : ℤ) + j' + ℓ) % (n : ℤ)) :
    2 ≤ ((gLabel a v : ℤ) - (gLabel a w : ℤ)).natAbs := by
  obtain ⟨k', hk'⟩ := exists_shift_rep_of_mod hn_dvd k hℓ
  obtain ⟨hlo, hhi⟩ := step2_seam_adj_g_diff_bounds ha hj' hk'
  refine gLabel_seam_natAbs_sub_ge hn_dvd a (by rw [hw2, add_assoc]) (by decide) ?_
    hlo (by omega)
  rw [fin_coe_sub_of_add hv, (by exact_mod_cast hw : (w.1 : ℤ) = 0)]
  ring

/-- Full adjacency separation for `gLabel a` on `cyclicCycleBundle m hm n ℓ` when
`ℓ = (11 * k + (-1) ^ a * 3 * m) % n`. -/
theorem gLabel_adj_cyclicCycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 3 * (m : ℤ)) % (n : ℤ))
    {v w : Fin m × Fin n} (hadj : (cyclicCycleBundle m hm n ℓ).Adj v w) :
    2 ≤ ((gLabel a v : ℤ) - (gLabel a w : ℤ)).natAbs := by
  rcases (cyclicCycleBundle_adj_iff_path_or_seam hm ℓ).mp hadj with
      hpath | ⟨hv, hw, j', hj', hw2⟩ | ⟨hv, hw, j', hj', hv2⟩
  · exact gLabel_adj_pathProd_cycle hn_pos hn_dvd ha hpath
  · exact gLabel_seam_adj hn_dvd ha k hℓ hv hw hj' hw2
  · exact natAbs_sub_comm_le (gLabel_seam_adj hn_dvd ha k hℓ hw hv hj' hv2)

end StepTwoAdj

/-! ### 3. Step 2(b): Distance-2 Separation and $L(2, 1)$-Labeling Upper Bounds -/

section StepTwoDist2AndUpper

/-- Distance-2 separation for `fLabel a` on `cyclicCycleBundle m hm n ℓ` when
`ℓ = (11 * k + (-1) ^ a * 4 * m) % n`. -/
theorem fLabel_dist2_cyclicCycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n)
    (hn_dvd : 11 ∣ n) {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 4 * (m : ℤ)) % (n : ℤ))
    {v z : Fin m × Fin n} (hd : (cyclicCycleBundle m hm n ℓ).edist v z = 2) :
    1 ≤ ((fLabel a v : ℤ) - (fLabel a z : ℤ)).natAbs := by
  rcases cyclicCycleBundle_edist_eq_two_cases hm (two_le_of_pos_of_eleven_dvd hn_pos hn_dvd) ℓ hd
      with hpath | ⟨u, w, huv, j'', hj'', hw2, hpos⟩
  · exact fLabel_dist2_pathProd_cycle hn_pos hn_dvd ha hpath
  · obtain ⟨k', hk'⟩ := exists_shift_rep_of_mod hn_dvd k hℓ
    have hseam : 1 ≤ ((fLabel a u : ℤ) - (fLabel a w : ℤ)).natAbs := by
      rcases hpos with ⟨hu1, hw1, hj''_two⟩ | ⟨hu1, hw1⟩ | ⟨hu1, hw1⟩
      · obtain ⟨hlo, hhi⟩ := step2_seam_dist2_same_f_diff_bounds ha hj''_two hk'
        refine fLabel_seam_natAbs_sub_ge hn_dvd a (by rw [hw2, add_assoc]) (by decide) ?_
          hlo (by omega)
        rw [fin_coe_sub_of_add hu1, (by exact_mod_cast hw1 : (w.1 : ℤ) = 0)]
        ring
      · obtain ⟨hlo, hhi⟩ := step2_seam_dist2_cross_f_diff_bounds ha hj'' hk'
        refine fLabel_seam_natAbs_sub_ge hn_dvd a (by rw [hw2, add_assoc]) (by decide) ?_
          hlo (by omega)
        rw [fin_coe_sub_of_add hu1, (by exact_mod_cast hw1 : (w.1 : ℤ) = 1)]
        ring
      · obtain ⟨hlo, hhi⟩ := step2_seam_dist2_cross_f_diff_bounds ha hj'' hk'
        refine fLabel_seam_natAbs_sub_ge hn_dvd a (by rw [hw2, add_assoc]) (by decide) ?_
          hlo (by omega)
        rw [fin_coe_sub_of_add hu1, (by exact_mod_cast hw1 : (w.1 : ℤ) = 0)]
        ring
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hseam
    · exact natAbs_sub_comm_le hseam

/-- `fLabel a` is an $L(2, 1)$-labeling of `cyclicCycleBundle m hm n ℓ` whenever
`ℓ = (11 * k + (-1) ^ a * 4 * m) % n`. -/
theorem fLabel_isL21Labeling_cyclicCycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n)
    (hn_dvd : 11 ∣ n) {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 4 * (m : ℤ)) % (n : ℤ)) :
    (cyclicCycleBundle m hm n ℓ).IsL21Labeling (fLabel a) :=
  isL21Labeling_iff_edist.mpr
    ⟨fun _ _ hadj ↦ fLabel_adj_cyclicCycleBundle hm hn_pos hn_dvd ha k hℓ hadj,
     fun _ _ hd ↦ fLabel_dist2_cyclicCycleBundle hm hn_pos hn_dvd ha k hℓ hd⟩

/-- `fLabel a` witnesses `HasL21Span 10` on `cyclicCycleBundle m hm n ℓ` whenever
`ℓ = (11 * k + (-1) ^ a * 4 * m) % n`. -/
theorem fLabel_hasL21Span_cyclicCycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n)
    (hn_dvd : 11 ∣ n) {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 4 * (m : ℤ)) % (n : ℤ)) :
    (cyclicCycleBundle m hm n ℓ).HasL21Span 10 :=
  hasL21Span_iff_exists.mpr
    ⟨fLabel a, fLabel_isL21Labeling_cyclicCycleBundle hm hn_pos hn_dvd ha k hℓ, fLabel_le_ten a⟩

/-- Upper bound $\lambda(C_m \boxtimes^{\sigma_\ell} C_n) \le 10$ in the `fLabel` twist family
`ℓ = (11 * k + (-1) ^ a * 4 * m) % n`. -/
theorem cyclicCycleBundle_lambda_le_ten_of_fForm {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n)
    (hn_dvd : 11 ∣ n) {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 4 * (m : ℤ)) % (n : ℤ)) :
    (cyclicCycleBundle m hm n ℓ).lambdaNumber ≤ 10 :=
  lambdaNumber_le_of_isL21Labeling
    (fLabel_isL21Labeling_cyclicCycleBundle hm hn_pos hn_dvd ha k hℓ) (fLabel_le_ten a)

/-- Distance-2 separation for `gLabel a` on `cyclicCycleBundle m hm n ℓ` when
`ℓ = (11 * k + (-1) ^ a * 3 * m) % n`. -/
theorem gLabel_dist2_cyclicCycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n)
    (hn_dvd : 11 ∣ n) {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 3 * (m : ℤ)) % (n : ℤ))
    {v z : Fin m × Fin n} (hd : (cyclicCycleBundle m hm n ℓ).edist v z = 2) :
    1 ≤ ((gLabel a v : ℤ) - (gLabel a z : ℤ)).natAbs := by
  rcases cyclicCycleBundle_edist_eq_two_cases hm (two_le_of_pos_of_eleven_dvd hn_pos hn_dvd) ℓ hd
      with hpath | ⟨u, w, huv, j'', hj'', hw2, hpos⟩
  · exact gLabel_dist2_pathProd_cycle hn_pos hn_dvd ha hpath
  · obtain ⟨k', hk'⟩ := exists_shift_rep_of_mod hn_dvd k hℓ
    have hseam : 1 ≤ ((gLabel a u : ℤ) - (gLabel a w : ℤ)).natAbs := by
      rcases hpos with ⟨hu1, hw1, hj''_two⟩ | ⟨hu1, hw1⟩ | ⟨hu1, hw1⟩
      · obtain ⟨hlo, hhi⟩ := step2_seam_dist2_same_g_diff_bounds ha hj''_two hk'
        refine gLabel_seam_natAbs_sub_ge hn_dvd a (by rw [hw2, add_assoc]) (by decide) ?_
          hlo (by omega)
        rw [fin_coe_sub_of_add hu1, (by exact_mod_cast hw1 : (w.1 : ℤ) = 0)]
        ring
      · obtain ⟨hlo, hhi⟩ := step2_seam_dist2_cross_g_diff_bounds ha hj'' hk'
        refine gLabel_seam_natAbs_sub_ge hn_dvd a (by rw [hw2, add_assoc]) (by decide) ?_
          hlo (by omega)
        rw [fin_coe_sub_of_add hu1, (by exact_mod_cast hw1 : (w.1 : ℤ) = 1)]
        ring
      · obtain ⟨hlo, hhi⟩ := step2_seam_dist2_cross_g_diff_bounds ha hj'' hk'
        refine gLabel_seam_natAbs_sub_ge hn_dvd a (by rw [hw2, add_assoc]) (by decide) ?_
          hlo (by omega)
        rw [fin_coe_sub_of_add hu1, (by exact_mod_cast hw1 : (w.1 : ℤ) = 0)]
        ring
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hseam
    · exact natAbs_sub_comm_le hseam

/-- `gLabel a` is an $L(2, 1)$-labeling of `cyclicCycleBundle m hm n ℓ` whenever
`ℓ = (11 * k + (-1) ^ a * 3 * m) % n`. -/
theorem gLabel_isL21Labeling_cyclicCycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n)
    (hn_dvd : 11 ∣ n) {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 3 * (m : ℤ)) % (n : ℤ)) :
    (cyclicCycleBundle m hm n ℓ).IsL21Labeling (gLabel a) :=
  isL21Labeling_iff_edist.mpr
    ⟨fun _ _ hadj ↦ gLabel_adj_cyclicCycleBundle hm hn_pos hn_dvd ha k hℓ hadj,
     fun _ _ hd ↦ gLabel_dist2_cyclicCycleBundle hm hn_pos hn_dvd ha k hℓ hd⟩

/-- `gLabel a` witnesses `HasL21Span 10` on `cyclicCycleBundle m hm n ℓ` whenever
`ℓ = (11 * k + (-1) ^ a * 3 * m) % n`. -/
theorem gLabel_hasL21Span_cyclicCycleBundle {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n)
    (hn_dvd : 11 ∣ n) {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 3 * (m : ℤ)) % (n : ℤ)) :
    (cyclicCycleBundle m hm n ℓ).HasL21Span 10 :=
  hasL21Span_iff_exists.mpr
    ⟨gLabel a, gLabel_isL21Labeling_cyclicCycleBundle hm hn_pos hn_dvd ha k hℓ, gLabel_le_ten a⟩

/-- Upper bound $\lambda(C_m \boxtimes^{\sigma_\ell} C_n) \le 10$ in the `gLabel` twist family
`ℓ = (11 * k + (-1) ^ a * 3 * m) % n`. -/
theorem cyclicCycleBundle_lambda_le_ten_of_gForm {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n)
    (hn_dvd : 11 ∣ n) {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ) {ℓ : ℤ}
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 3 * (m : ℤ)) % (n : ℤ)) :
    (cyclicCycleBundle m hm n ℓ).lambdaNumber ≤ 10 :=
  lambdaNumber_le_of_isL21Labeling
    (gLabel_isL21Labeling_cyclicCycleBundle hm hn_pos hn_dvd ha k hℓ) (gLabel_le_ten a)

end StepTwoDist2AndUpper

/-! ### 4. Main Theorem -/

section MainTheorem

/-- Optimal $L(2, 1)$-labeling number $\lambda(C_m \boxtimes^{\sigma_\ell} C_n) = 10$ for
`3 ≤ m`, `0 < n`, `11 ∣ n`, and `ℓ = (11 * k + (-1) ^ a * 4 * m) % n` or
`ℓ = (11 * k + (-1) ^ a * 3 * m) % n` with `a ∈ {1, 2}` and `k : ℤ`. -/
theorem theorem_one_lambda_eq_ten {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {ℓ : ℤ} {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ)
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 4 * (m : ℤ)) % (n : ℤ) ∨
      ℓ = (11 * k + (-1 : ℤ) ^ a * 3 * (m : ℤ)) % (n : ℤ)) :
    (cyclicCycleBundle m hm n ℓ).lambdaNumber = 10 := by
  refine le_antisymm ?_
    (cyclicCycleBundle_lambda_ge_ten hm (three_le_of_pos_of_eleven_dvd hn_pos hn_dvd) ℓ)
  exact hℓ.elim (cyclicCycleBundle_lambda_le_ten_of_fForm hm hn_pos hn_dvd ha k)
    (cyclicCycleBundle_lambda_le_ten_of_gForm hm hn_pos hn_dvd ha k)

/-- Natural-number shift specialization of `theorem_one_lambda_eq_ten` for `ℓ : ℕ`. -/
theorem theorem_one_lambda_eq_ten_nat {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {ℓ : ℕ} {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ)
    (hℓ : (ℓ : ℤ) = (11 * k + (-1 : ℤ) ^ a * 4 * (m : ℤ)) % (n : ℤ) ∨
      (ℓ : ℤ) = (11 * k + (-1 : ℤ) ^ a * 3 * (m : ℤ)) % (n : ℤ)) :
    (cyclicCycleBundle m hm n (ℓ : ℤ)).lambdaNumber = 10 :=
  theorem_one_lambda_eq_ten hm hn_pos hn_dvd ha k hℓ

/-- Any strong graph bundle `(cycleGraph m).strongBundle (cycleGraph n) σ hσ` (`3 ≤ m`,
`0 < n`, `11 ∣ n`) whose monodromy `cycleMonodromy m hm σ` equals `cycleShiftIso n ℓ` for an
admissible twist `ℓ` has $\lambda$-number `10`. -/
theorem strongBundle_cycle_lambda_eq_ten {m n : ℕ} (hm : 3 ≤ m) (hn_pos : 0 < n)
    (hn_dvd : 11 ∣ n) (σ : Fin m → Fin m → (cycleGraph n ≃g cycleGraph n))
    (hσ : ∀ ⦃u v : Fin m⦄, (cycleGraph m).Adj u v → σ v u = (σ u v).symm)
    {ℓ : ℤ} (hmono : cycleMonodromy m hm σ = cycleShiftIso n ℓ)
    {a : ℕ} (ha : a = 1 ∨ a = 2) (k : ℤ)
    (hℓ : ℓ = (11 * k + (-1 : ℤ) ^ a * 4 * (m : ℤ)) % (n : ℤ) ∨
      ℓ = (11 * k + (-1 : ℤ) ^ a * 3 * (m : ℤ)) % (n : ℤ)) :
    ((cycleGraph m).strongBundle (cycleGraph n) σ hσ).lambdaNumber = 10 := by
  rw [cyclicCycleBundle_normalForm_lambdaNumber_eq m hm n ℓ σ hσ hmono]
  exact theorem_one_lambda_eq_ten hm hn_pos hn_dvd ha k hℓ

end MainTheorem

/-! ### 5. Concrete Cycle-Bundle Instances -/

section BenchmarkInstances

/-- `fLabel 1` is an $L(2, 1)$-labeling of `cyclicCycleBundle 13 _ 11 3`. -/
theorem cycle13_bundle11_shift3_isL21Labeling :
    (cyclicCycleBundle 13 (by decide) 11 3).IsL21Labeling (fLabel 1) :=
  fLabel_isL21Labeling_cyclicCycleBundle (by decide) (by decide) (dvd_refl 11)
    (Or.inl rfl) 5 (by decide)

/-- `fLabel 2` is an $L(2, 1)$-labeling of `cyclicCycleBundle 13 _ 11 8`. -/
theorem cycle13_bundle11_shift8_isL21Labeling :
    (cyclicCycleBundle 13 (by decide) 11 8).IsL21Labeling (fLabel 2) :=
  fLabel_isL21Labeling_cyclicCycleBundle (by decide) (by decide) (dvd_refl 11)
    (Or.inr rfl) (-4) (by decide)

/-- `gLabel 1` is an $L(2, 1)$-labeling of `cyclicCycleBundle 13 _ 11 5`. -/
theorem cycle13_bundle11_shift5_isL21Labeling :
    (cyclicCycleBundle 13 (by decide) 11 5).IsL21Labeling (gLabel 1) :=
  gLabel_isL21Labeling_cyclicCycleBundle (by decide) (by decide) (dvd_refl 11)
    (Or.inl rfl) 4 (by decide)

/-- `gLabel 2` is an $L(2, 1)$-labeling of `cyclicCycleBundle 13 _ 11 6`. -/
theorem cycle13_bundle11_shift6_isL21Labeling :
    (cyclicCycleBundle 13 (by decide) 11 6).IsL21Labeling (gLabel 2) :=
  gLabel_isL21Labeling_cyclicCycleBundle (by decide) (by decide) (dvd_refl 11)
    (Or.inr rfl) (-3) (by decide)

/-- Exact $\lambda$-number $\lambda(C_{13} \boxtimes^{\sigma_3} C_{11}) = 10$. -/
theorem cycle13_bundle11_shift3_lambdaNumber_eq_ten :
    (cyclicCycleBundle 13 (by decide) 11 3).lambdaNumber = 10 :=
  theorem_one_lambda_eq_ten (by decide) (by decide) (dvd_refl 11)
    (Or.inl rfl) 5 (Or.inl (by decide))

/-- Exact $\lambda$-number $\lambda(C_{13} \boxtimes^{\sigma_8} C_{11}) = 10$. -/
theorem cycle13_bundle11_shift8_lambdaNumber_eq_ten :
    (cyclicCycleBundle 13 (by decide) 11 8).lambdaNumber = 10 :=
  theorem_one_lambda_eq_ten (by decide) (by decide) (dvd_refl 11)
    (Or.inr rfl) (-4) (Or.inl (by decide))

/-- Exact $\lambda$-number $\lambda(C_{13} \boxtimes^{\sigma_5} C_{11}) = 10$. -/
theorem cycle13_bundle11_shift5_lambdaNumber_eq_ten :
    (cyclicCycleBundle 13 (by decide) 11 5).lambdaNumber = 10 :=
  theorem_one_lambda_eq_ten (by decide) (by decide) (dvd_refl 11)
    (Or.inl rfl) 4 (Or.inr (by decide))

/-- Exact $\lambda$-number $\lambda(C_{13} \boxtimes^{\sigma_6} C_{11}) = 10$. -/
theorem cycle13_bundle11_shift6_lambdaNumber_eq_ten :
    (cyclicCycleBundle 13 (by decide) 11 6).lambdaNumber = 10 :=
  theorem_one_lambda_eq_ten (by decide) (by decide) (dvd_refl 11)
    (Or.inr rfl) (-3) (Or.inr (by decide))

/-- Untwisted strong product instance $\lambda(C_{11} \boxtimes C_{11}) = 10$. -/
theorem cycle11_strongProd_cycle11_lambdaNumber_eq_ten :
    (cycleGraph 11 ⊠ cycleGraph 11).lambdaNumber = 10 := by
  have hbundle : cyclicCycleBundle 11 (by decide) 11 0 = cycleGraph 11 ⊠ cycleGraph 11 := by
    rw [cyclicCycleBundle_def, cycleShiftIso_zero, cycleStrongBundle_refl]
  rw [← hbundle]
  exact theorem_one_lambda_eq_ten (by decide) (by decide) (dvd_refl 11)
    (Or.inl rfl) 4 (Or.inl (by decide))

end BenchmarkInstances

end Papers.arxiv_2411_18992
