module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v1),
   https://arxiv.org/abs/2412.01805v1, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01805.SingletR4Constraints

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singlet Spectral Polytope H-Representation and Hierarchy Reduction (`S = 0`, `r = 4`)

Formalization of the singlet (`S = 0`) spectral polytope H-representation (`Eq. (38)`), the
eight-cone dual V-rep/H-rep equivalence (`singlet_r4_vrep_iff_hrep`), the `w 3 = 0` hierarchy
reduction to `r = 3`, and the witness for the `w-spin-v5quantum.tex:609` typographic error in
`v^{(5)}` from Section 4.4 and Appendix A.2 of Liebert–Castillo–Labbé–Maciazek–Schilling
(`arXiv:2412.01805v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **H-representation (`Eq. (38)`)**: `SatisfiesSingletR4Constraints`, its `_def` API lemma, and
   the three weighted-coordinate identities `three_mul_prefixSum_add_two_eq`,
   `two_mul_prefixSum_add_eq`, and `three_mul_prefixSum_sub_two_eq`.
2. **V-rep = H-rep (`singlet_r4_vrep_iff_hrep`)**: equivalence between membership in
   `spectralPolytopeVRep N 0 d 4 w` and `SatisfiesSingletR4Constraints N d w lam` via an
   exhaustive 8-cone dual ray decomposition over the 5 fundamental dual rays.
3. **Hierarchy reduction (`w 3 = 0`)**: `satisfiesSingletR4Constraints_zero_last_iff` and
   `spectralPolytopeVRep_singlet_four_zero_last_eq_three`.
4. **Source erratum witness**: `erratum_singletV4_5_typo_witness` for `w-spin-v5quantum.tex:609`.

## Main declarations

* `Papers.arxiv_2412_01805.SatisfiesSingletR4Constraints`,
  `Papers.arxiv_2412_01805.satisfiesSingletR4Constraints_def`.
* `Papers.arxiv_2412_01805.three_mul_prefixSum_add_two_eq`,
  `Papers.arxiv_2412_01805.two_mul_prefixSum_add_eq`,
  `Papers.arxiv_2412_01805.three_mul_prefixSum_sub_two_eq`.
* `Papers.arxiv_2412_01805.singlet_r4_vrep_iff_hrep`.
* `Papers.arxiv_2412_01805.satisfiesSingletR4Constraints_zero_last_iff`,
  `Papers.arxiv_2412_01805.spectralPolytopeVRep_singlet_four_zero_last_eq_three`.
* `Papers.arxiv_2412_01805.erratum_singletV4_5_typo_witness`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v1`), Section 4.4
  (`\label{sec:singlet}`, Eq. (38)) and Appendix A.2.

## Formalization Notes

* `w-spin-v5quantum.tex:609` prints `2-2w_1-w-2-w_3` for the third nonzero entry of `v^{(5)}`;
  `erratum_singletV4_5_typo_witness` witnesses at `N = d = 6` that the literal expression gives
  a negative coordinate and invalid sum whereas `singletV4_5` is valid.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset

section SingletR4HRep

/-- Singlet `r = 4` H-representation constraints on `TauCeti.decSort lam`: the `r = 3`
constraints (with `w 0, w 1`) together with the three additional linear prefix-sum inequalities
of `Eq. (38)`. -/
def SatisfiesSingletR4Constraints (N d : ℕ) (w : Fin 4 → ℝ) (lam : Fin d → ℝ) : Prop :=
  let x := TauCeti.decSort lam
  SatisfiesSingletR3Constraints N d ![w 0, w 1, 1 - w 0 - w 1] lam ∧
    TauCeti.prefixSum (N / 2 - 1) x + TauCeti.prefixSum (N / 2) x +
        TauCeti.prefixSum (N / 2 + 2) x ≤
      3 * (N : ℝ) - 4 + 2 * w 0 + w 1 + w 2 ∧
    TauCeti.prefixSum (N / 2 - 1) x + TauCeti.prefixSum (N / 2 + 1) x ≤
      2 * (N : ℝ) - 3 + w 0 + w 1 + w 2 ∧
    TauCeti.prefixSum (N / 2 - 2) x + TauCeti.prefixSum (N / 2) x +
        TauCeti.prefixSum (N / 2 + 1) x ≤
      3 * (N : ℝ) - 6 + 2 * w 0 + w 1 + w 2

/-- Definitional expansion of `SatisfiesSingletR4Constraints`. -/
theorem satisfiesSingletR4Constraints_def (N d : ℕ) (w : Fin 4 → ℝ) (lam : Fin d → ℝ) :
    SatisfiesSingletR4Constraints N d w lam ↔
      SatisfiesSingletR3Constraints N d ![w 0, w 1, 1 - w 0 - w 1] lam ∧
        TauCeti.prefixSum (N / 2 - 1) (TauCeti.decSort lam) +
            TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) +
            TauCeti.prefixSum (N / 2 + 2) (TauCeti.decSort lam) ≤
          3 * (N : ℝ) - 4 + 2 * w 0 + w 1 + w 2 ∧
        TauCeti.prefixSum (N / 2 - 1) (TauCeti.decSort lam) +
            TauCeti.prefixSum (N / 2 + 1) (TauCeti.decSort lam) ≤
          2 * (N : ℝ) - 3 + w 0 + w 1 + w 2 ∧
        TauCeti.prefixSum (N / 2 - 2) (TauCeti.decSort lam) +
            TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) +
            TauCeti.prefixSum (N / 2 + 1) (TauCeti.decSort lam) ≤
          3 * (N : ℝ) - 6 + 2 * w 0 + w 1 + w 2 := by
  delta SatisfiesSingletR4Constraints; rfl

/-- First `r = 4` weighted-coordinate identity (`Eq. (38)`):
`3 ∑_{i < N/2 - 1} x_i + 2 x_{N/2 - 1} + x_{N/2} + x_{N/2 + 1} =
prefixSum (N/2 - 1) x + prefixSum (N/2) x + prefixSum (N/2 + 2) x`. -/
theorem three_mul_prefixSum_add_two_eq {N d : ℕ} (hN2 : 2 ≤ N) (hd : N / 2 + 2 ≤ d)
    (x : Fin d → ℝ) :
    3 * (∑ i : Fin d with i.1 < N / 2 - 1, x i) + 2 * x ⟨N / 2 - 1, by omega⟩ +
        x ⟨N / 2, by omega⟩ + x ⟨N / 2 + 1, by omega⟩ =
      TauCeti.prefixSum (N / 2 - 1) x + TauCeti.prefixSum (N / 2) x +
        TauCeti.prefixSum (N / 2 + 2) x := by
  have h1 := prefixSum_succ_eq x (N / 2 - 1)
  have h2 := prefixSum_succ_eq x (N / 2)
  have h3 := prefixSum_succ_eq x (N / 2 + 1)
  have hN1 : N / 2 - 1 + 1 = N / 2 := by omega
  have hlt1 : N / 2 - 1 < d := by omega
  have hlt2 : N / 2 < d := by omega
  have hlt3 : N / 2 + 1 < d := by omega
  rw [hN1] at h1
  simp only [hlt1, ↓reduceDIte] at h1
  simp only [hlt2, ↓reduceDIte] at h2
  simp only [hlt3, ↓reduceDIte] at h3
  rw [← TauCeti.prefixSum_def, h3, h2, h1]; ring

/-- Second `r = 4` weighted-coordinate identity (`Eq. (38)`):
`2 ∑_{i < N/2 - 1} x_i + x_{N/2 - 1} + x_{N/2} =
prefixSum (N/2 - 1) x + prefixSum (N/2 + 1) x`. -/
theorem two_mul_prefixSum_add_eq {N d : ℕ} (hN2 : 2 ≤ N) (hd : N / 2 + 1 ≤ d)
    (x : Fin d → ℝ) :
    2 * (∑ i : Fin d with i.1 < N / 2 - 1, x i) + x ⟨N / 2 - 1, by omega⟩ +
        x ⟨N / 2, by omega⟩ =
      TauCeti.prefixSum (N / 2 - 1) x + TauCeti.prefixSum (N / 2 + 1) x := by
  have h1 := prefixSum_succ_eq x (N / 2 - 1)
  have h2 := prefixSum_succ_eq x (N / 2)
  have hN1 : N / 2 - 1 + 1 = N / 2 := by omega
  have hlt1 : N / 2 - 1 < d := by omega
  have hlt2 : N / 2 < d := by omega
  rw [hN1] at h1
  simp only [hlt1, ↓reduceDIte] at h1
  simp only [hlt2, ↓reduceDIte] at h2
  rw [← TauCeti.prefixSum_def, h2, h1]; ring

/-- Third `r = 4` weighted-coordinate identity (`Eq. (38)`):
`3 ∑_{i < N/2 - 2} x_i + 2 x_{N/2 - 2} + 2 x_{N/2 - 1} + x_{N/2} =
prefixSum (N/2 - 2) x + prefixSum (N/2) x + prefixSum (N/2 + 1) x`. -/
theorem three_mul_prefixSum_sub_two_eq {N d : ℕ} (hN4 : 4 ≤ N) (hd : N / 2 + 1 ≤ d)
    (x : Fin d → ℝ) :
    3 * (∑ i : Fin d with i.1 < N / 2 - 2, x i) + 2 * x ⟨N / 2 - 2, by omega⟩ +
        2 * x ⟨N / 2 - 1, by omega⟩ + x ⟨N / 2, by omega⟩ =
      TauCeti.prefixSum (N / 2 - 2) x + TauCeti.prefixSum (N / 2) x +
        TauCeti.prefixSum (N / 2 + 1) x := by
  have h0 := prefixSum_succ_eq x (N / 2 - 2)
  have h1 := prefixSum_succ_eq x (N / 2 - 1)
  have h2 := prefixSum_succ_eq x (N / 2)
  have hN0 : N / 2 - 2 + 1 = N / 2 - 1 := by omega
  have hN1 : N / 2 - 1 + 1 = N / 2 := by omega
  have hlt0 : N / 2 - 2 < d := by omega
  have hlt1 : N / 2 - 1 < d := by omega
  have hlt2 : N / 2 < d := by omega
  rw [hN0] at h0
  rw [hN1] at h1
  simp only [hlt0, ↓reduceDIte] at h0
  simp only [hlt1, ↓reduceDIte] at h1
  simp only [hlt2, ↓reduceDIte] at h2
  rw [← TauCeti.prefixSum_def, h2, h1, h0]; ring

private lemma two_mul_half_sub_one {N : ℕ} (hN : Even N) (hN2 : 2 ≤ N) :
    2 * ((N / 2 - 1 : ℕ) : ℝ) = (N : ℝ) - 2 := by
  obtain ⟨k, hk⟩ := hN
  have hNcast : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by exact_mod_cast (by omega : N / 2 * 2 = N)
  rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith

private lemma two_mul_half_sub_two {N : ℕ} (hN : Even N) (hN4 : 4 ≤ N) :
    2 * ((N / 2 - 2 : ℕ) : ℝ) = (N : ℝ) - 4 := by
  obtain ⟨k, hk⟩ := hN
  have hNcast : ((N / 2 : ℕ) : ℝ) * 2 = (N : ℝ) := by exact_mod_cast (by omega : N / 2 * 2 = N)
  rw [Nat.cast_sub (by omega)]; norm_num; linarith

private lemma singletV4_1_vals {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) :
    let v := singletV4_1 N d w
    TauCeti.prefixSum (N / 2 - 2) v = (N : ℝ) - 4 ∧
    TauCeti.prefixSum (N / 2 - 1) v = (N : ℝ) - 2 ∧
    TauCeti.prefixSum (N / 2) v = (N : ℝ) - 1 + w 0 ∧
    TauCeti.prefixSum (N / 2 + 1) v = (N : ℝ) - 1 + w 0 + w 1 ∧
    TauCeti.prefixSum (N / 2 + 2) v = (N : ℝ) - 1 + w 0 + w 1 + w 2 := by
  have hs1 := two_mul_half_sub_one hN (by omega)
  have hs2 := two_mul_half_sub_two hN (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [singletV4_1_prefixSum hN hN6 hd w]; split_ifs <;> first | omega | linarith)

private lemma singletV4_2_vals {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) :
    let v := singletV4_2 N d w
    TauCeti.prefixSum (N / 2 - 2) v = (N : ℝ) - 4 ∧
    TauCeti.prefixSum (N / 2 - 1) v = (N : ℝ) - 2 ∧
    TauCeti.prefixSum (N / 2) v = (N : ℝ) - 2 + 2 * w 0 + w 1 + w 2 ∧
    TauCeti.prefixSum (N / 2 + 1) v = (N : ℝ) - w 2 ∧
    TauCeti.prefixSum (N / 2 + 2) v = (N : ℝ) := by
  have hs1 := two_mul_half_sub_one hN (by omega)
  have hs2 := two_mul_half_sub_two hN (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [singletV4_2_prefixSum hN hN6 hd w]; split_ifs <;> first | omega | linarith)

private lemma singletV4_3_vals {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) :
    let v := singletV4_3 N d w
    TauCeti.prefixSum (N / 2 - 2) v = (N : ℝ) - 4 ∧
    TauCeti.prefixSum (N / 2 - 1) v = (N : ℝ) - 2 ∧
    TauCeti.prefixSum (N / 2) v = (N : ℝ) - 1 + w 0 - w 2 ∧
    TauCeti.prefixSum (N / 2 + 1) v = (N : ℝ) - 1 + w 0 + w 1 + w 2 ∧
    TauCeti.prefixSum (N / 2 + 2) v = (N : ℝ) := by
  have hs1 := two_mul_half_sub_one hN (by omega)
  have hs2 := two_mul_half_sub_two hN (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [singletV4_3_prefixSum hN hN6 hd w]; split_ifs <;> first | omega | linarith)

private lemma singletV4_4_vals {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) :
    let v := singletV4_4 N d w
    TauCeti.prefixSum (N / 2 - 2) v = (N : ℝ) - 4 ∧
    TauCeti.prefixSum (N / 2 - 1) v = (N : ℝ) - 3 + w 0 + w 1 + w 2 ∧
    TauCeti.prefixSum (N / 2) v = (N : ℝ) - 1 + w 0 - w 2 ∧
    TauCeti.prefixSum (N / 2 + 1) v = (N : ℝ) ∧
    TauCeti.prefixSum (N / 2 + 2) v = (N : ℝ) := by
  have hs2 := two_mul_half_sub_two hN (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [singletV4_4_prefixSum hN hN6 hd w]; split_ifs <;> first | omega | linarith)

private lemma singletV4_5_vals {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) :
    let v := singletV4_5 N d w
    TauCeti.prefixSum (N / 2 - 2) v = (N : ℝ) - 4 ∧
    TauCeti.prefixSum (N / 2 - 1) v = (N : ℝ) - 2 - w 2 ∧
    TauCeti.prefixSum (N / 2) v = (N : ℝ) - 2 + 2 * w 0 + w 1 + w 2 ∧
    TauCeti.prefixSum (N / 2 + 1) v = (N : ℝ) ∧
    TauCeti.prefixSum (N / 2 + 2) v = (N : ℝ) := by
  have hs2 := two_mul_half_sub_two hN (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [singletV4_5_prefixSum hN hN6 hd w]; split_ifs <;> first | omega | linarith)

private lemma singletV4_6_vals {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) :
    let v := singletV4_6 N d w
    TauCeti.prefixSum (N / 2 - 2) v = (N : ℝ) - 4 ∧
    TauCeti.prefixSum (N / 2 - 1) v = (N : ℝ) - 3 + w 0 + w 1 + w 2 ∧
    TauCeti.prefixSum (N / 2) v = (N : ℝ) - 1 + w 0 ∧
    TauCeti.prefixSum (N / 2 + 1) v = (N : ℝ) - w 2 ∧
    TauCeti.prefixSum (N / 2 + 2) v = (N : ℝ) := by
  have hs2 := two_mul_half_sub_two hN (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [singletV4_6_prefixSum hN hN6 hd w]; split_ifs <;> first | omega | linarith)

private lemma singletV4_7_vals {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) :
    let v := singletV4_7 N d w
    TauCeti.prefixSum (N / 2 - 2) v = (N : ℝ) - 4 ∧
    TauCeti.prefixSum (N / 2 - 1) v = (N : ℝ) - 2 - w 2 ∧
    TauCeti.prefixSum (N / 2) v = (N : ℝ) - 1 + w 0 ∧
    TauCeti.prefixSum (N / 2 + 1) v = (N : ℝ) - 1 + w 0 + w 1 + w 2 ∧
    TauCeti.prefixSum (N / 2 + 2) v = (N : ℝ) := by
  have hs2 := two_mul_half_sub_two hN (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [singletV4_7_prefixSum hN hN6 hd w]; split_ifs <;> first | omega | linarith)

private lemma singletV4_8_vals {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) :
    let v := singletV4_8 N d w
    TauCeti.prefixSum (N / 2 - 2) v = (N : ℝ) - 5 + w 0 + w 1 + w 2 ∧
    TauCeti.prefixSum (N / 2 - 1) v = (N : ℝ) - 3 + w 0 + w 1 ∧
    TauCeti.prefixSum (N / 2) v = (N : ℝ) - 1 + w 0 ∧
    TauCeti.prefixSum (N / 2 + 1) v = (N : ℝ) ∧
    TauCeti.prefixSum (N / 2 + 2) v = (N : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [singletV4_8_prefixSum hN hN6 hd w]; split_ifs <;> first | omega | linarith)

private lemma singletV4_1_off_bad_le {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) {x : Fin d → ℝ}
    (h2 : ∀ m : ℕ, TauCeti.prefixSum m x ≤ 2 * (m : ℝ))
    (hN_le : ∀ m : ℕ, TauCeti.prefixSum m x ≤ (N : ℝ))
    {m : ℕ} (hm0 : m ≠ N / 2) (hm1 : m ≠ N / 2 + 1) (hm2 : m ≠ N / 2 + 2) :
    TauCeti.prefixSum m x ≤ TauCeti.prefixSum m (singletV4_1 N d w) := by
  rw [singletV4_1_prefixSum hN hN6 hd w m]
  split_ifs <;> first | omega | exact h2 m | exact hN_le m

private lemma singletV4_2_off_bad_le {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) {x : Fin d → ℝ}
    (h2 : ∀ m : ℕ, TauCeti.prefixSum m x ≤ 2 * (m : ℝ))
    (hN_le : ∀ m : ℕ, TauCeti.prefixSum m x ≤ (N : ℝ))
    {m : ℕ} (hm0 : m ≠ N / 2) (hm1 : m ≠ N / 2 + 1) :
    TauCeti.prefixSum m x ≤ TauCeti.prefixSum m (singletV4_2 N d w) := by
  rw [singletV4_2_prefixSum hN hN6 hd w m]
  split_ifs <;> first | omega | exact h2 m | exact hN_le m

private lemma singletV4_3_off_bad_le {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) {x : Fin d → ℝ}
    (h2 : ∀ m : ℕ, TauCeti.prefixSum m x ≤ 2 * (m : ℝ))
    (hN_le : ∀ m : ℕ, TauCeti.prefixSum m x ≤ (N : ℝ))
    {m : ℕ} (hm0 : m ≠ N / 2) (hm1 : m ≠ N / 2 + 1) :
    TauCeti.prefixSum m x ≤ TauCeti.prefixSum m (singletV4_3 N d w) := by
  rw [singletV4_3_prefixSum hN hN6 hd w m]
  split_ifs <;> first | omega | exact h2 m | exact hN_le m

private lemma singletV4_4_off_bad_le {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) {x : Fin d → ℝ}
    (h2 : ∀ m : ℕ, TauCeti.prefixSum m x ≤ 2 * (m : ℝ))
    (hN_le : ∀ m : ℕ, TauCeti.prefixSum m x ≤ (N : ℝ))
    {m : ℕ} (hm1 : m ≠ N / 2 - 1) (hm0 : m ≠ N / 2) :
    TauCeti.prefixSum m x ≤ TauCeti.prefixSum m (singletV4_4 N d w) := by
  rw [singletV4_4_prefixSum hN hN6 hd w m]
  split_ifs <;> first | omega | exact h2 m | exact hN_le m

private lemma singletV4_5_off_bad_le {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) {x : Fin d → ℝ}
    (h2 : ∀ m : ℕ, TauCeti.prefixSum m x ≤ 2 * (m : ℝ))
    (hN_le : ∀ m : ℕ, TauCeti.prefixSum m x ≤ (N : ℝ))
    {m : ℕ} (hm1 : m ≠ N / 2 - 1) (hm0 : m ≠ N / 2) :
    TauCeti.prefixSum m x ≤ TauCeti.prefixSum m (singletV4_5 N d w) := by
  rw [singletV4_5_prefixSum hN hN6 hd w m]
  split_ifs <;> first | omega | exact h2 m | exact hN_le m

private lemma singletV4_6_off_bad_le {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) {x : Fin d → ℝ}
    (h2 : ∀ m : ℕ, TauCeti.prefixSum m x ≤ 2 * (m : ℝ))
    (hN_le : ∀ m : ℕ, TauCeti.prefixSum m x ≤ (N : ℝ))
    {m : ℕ} (hm1 : m ≠ N / 2 - 1) (hm0 : m ≠ N / 2) (hp1 : m ≠ N / 2 + 1) :
    TauCeti.prefixSum m x ≤ TauCeti.prefixSum m (singletV4_6 N d w) := by
  rw [singletV4_6_prefixSum hN hN6 hd w m]
  split_ifs <;> first | omega | exact h2 m | exact hN_le m

private lemma singletV4_7_off_bad_le {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) {x : Fin d → ℝ}
    (h2 : ∀ m : ℕ, TauCeti.prefixSum m x ≤ 2 * (m : ℝ))
    (hN_le : ∀ m : ℕ, TauCeti.prefixSum m x ≤ (N : ℝ))
    {m : ℕ} (hm1 : m ≠ N / 2 - 1) (hm0 : m ≠ N / 2) (hp1 : m ≠ N / 2 + 1) :
    TauCeti.prefixSum m x ≤ TauCeti.prefixSum m (singletV4_7 N d w) := by
  rw [singletV4_7_prefixSum hN hN6 hd w m]
  split_ifs <;> first | omega | exact h2 m | exact hN_le m

private lemma singletV4_8_off_bad_le {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    (w : Fin 4 → ℝ) {x : Fin d → ℝ}
    (h2 : ∀ m : ℕ, TauCeti.prefixSum m x ≤ 2 * (m : ℝ))
    (hN_le : ∀ m : ℕ, TauCeti.prefixSum m x ≤ (N : ℝ))
    {m : ℕ} (hm2 : m ≠ N / 2 - 2) (hm1 : m ≠ N / 2 - 1) (hm0 : m ≠ N / 2) :
    TauCeti.prefixSum m x ≤ TauCeti.prefixSum m (singletV4_8 N d w) := by
  rw [singletV4_8_prefixSum hN hN6 hd w m]
  split_ifs <;> first | omega | exact h2 m | exact hN_le m

private lemma singletV4_sat {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d)
    {w : Fin 4 → ℝ} (hw2 : 0 ≤ w 2) (hw3 : 0 ≤ w 3) (h32 : w 3 ≤ w 2)
    (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    ∀ v ∈ ({singletV4_1 N d w, singletV4_2 N d w, singletV4_3 N d w, singletV4_4 N d w,
      singletV4_5 N d w, singletV4_6 N d w, singletV4_7 N d w, singletV4_8 N d w} :
      Finset (Fin d → ℝ)),
      TauCeti.prefixSum (N / 2) v ≤ (N : ℝ) - 1 + w 0 ∧
      TauCeti.prefixSum (N / 2 - 1) v + TauCeti.prefixSum (N / 2) v +
        TauCeti.prefixSum (N / 2 + 1) v ≤ 3 * (N : ℝ) - 4 + 2 * w 0 + w 1 ∧
      TauCeti.prefixSum (N / 2 - 1) v + TauCeti.prefixSum (N / 2) v +
        TauCeti.prefixSum (N / 2 + 2) v ≤ 3 * (N : ℝ) - 4 + 2 * w 0 + w 1 + w 2 ∧
      TauCeti.prefixSum (N / 2 - 1) v + TauCeti.prefixSum (N / 2 + 1) v ≤
        2 * (N : ℝ) - 3 + w 0 + w 1 + w 2 ∧
      TauCeti.prefixSum (N / 2 - 2) v + TauCeti.prefixSum (N / 2) v +
        TauCeti.prefixSum (N / 2 + 1) v ≤ 3 * (N : ℝ) - 6 + 2 * w 0 + w 1 + w 2 := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨hm2, hm1, h0, hp1, hp2⟩ := singletV4_1_vals hN hN6 hd w
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hm2, hm1, h0, hp1, hp2⟩ := singletV4_2_vals hN hN6 hd w
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hm2, hm1, h0, hp1, hp2⟩ := singletV4_3_vals hN hN6 hd w
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hm2, hm1, h0, hp1, hp2⟩ := singletV4_4_vals hN hN6 hd w
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hm2, hm1, h0, hp1, hp2⟩ := singletV4_5_vals hN hN6 hd w
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hm2, hm1, h0, hp1, hp2⟩ := singletV4_6_vals hN hN6 hd w
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hm2, hm1, h0, hp1, hp2⟩ := singletV4_7_vals hN hN6 hd w
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨hm2, hm1, h0, hp1, hp2⟩ := singletV4_8_vals hN hN6 hd w
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma ray_decomp_three_le {d' : ℕ} {c P Q : Fin d' → ℝ} {bad : Finset (Fin d')}
    (hPQ_good : ∀ j, j ∉ bad → P j ≤ Q j) {r₁ r₂ r₃ : Fin d' → ℝ} {α₁ α₂ α₃ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃)
    (hrem_nonneg : ∀ j, 0 ≤ c j - (α₁ * r₁ j + α₂ * r₂ j + α₃ * r₃ j))
    (hrem_bad : ∀ j ∈ bad, c j - (α₁ * r₁ j + α₂ * r₂ j + α₃ * r₃ j) = 0)
    (hr₁ : ∑ j, r₁ j * P j ≤ ∑ j, r₁ j * Q j)
    (hr₂ : ∑ j, r₂ j * P j ≤ ∑ j, r₂ j * Q j)
    (hr₃ : ∑ j, r₃ j * P j ≤ ∑ j, r₃ j * Q j) :
    ∑ j, c j * P j ≤ ∑ j, c j * Q j := by
  let rem : Fin d' → ℝ := fun j ↦ c j - (α₁ * r₁ j + α₂ * r₂ j + α₃ * r₃ j)
  have hrem_le : ∑ j, rem j * P j ≤ ∑ j, rem j * Q j := Finset.sum_le_sum fun j _ ↦ by
    by_cases hj : j ∈ bad
    · dsimp only [rem]; rw [hrem_bad j hj, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hPQ_good j hj) (hrem_nonneg j)
  have hsum_id : ∀ X : Fin d' → ℝ, ∑ j, c j * X j =
      ∑ j, rem j * X j + α₁ * ∑ j, r₁ j * X j + α₂ * ∑ j, r₂ j * X j +
        α₃ * ∑ j, r₃ j * X j := fun X ↦ by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, rem]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_id P, hsum_id Q]
  exact add_le_add (add_le_add (add_le_add hrem_le (mul_le_mul_of_nonneg_left hr₁ hα₁))
    (mul_le_mul_of_nonneg_left hr₂ hα₂)) (mul_le_mul_of_nonneg_left hr₃ hα₃)

private lemma cone_eight_split (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    (c₃ + c₄ ≤ c₁ ∧ c₃ + c₄ ≤ c₂) ∨
    (c₃ ≤ c₂ ∧ c₂ ≤ c₃ + c₄ ∧ c₂ ≤ c₁) ∨
    (c₂ ≤ c₃ ∧ c₃ ≤ c₁) ∨
    (c₂ ≤ c₁ ∧ c₁ ≤ c₃) ∨
    (c₁ ≤ c₂ ∧ c₂ ≤ c₃ ∧ c₂ ≤ c₀ + c₁) ∨
    (c₃ ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₁ ≤ c₃ + c₄) ∨
    (c₁ ≤ c₃ ∧ c₃ ≤ c₂ ∧ c₃ ≤ c₀ + c₁) ∨
    (c₀ + c₁ ≤ c₂ ∧ c₀ + c₁ ≤ c₃) := by
  rcases le_total c₃ c₂ with h32 | h23
  · rcases le_total c₂ c₁ with h21 | h12
    · rcases le_total (c₃ + c₄) c₂ with h342 | h234
      · exact Or.inl ⟨h342.trans h21, h342⟩
      · exact Or.inr (Or.inl ⟨h32, h234, h21⟩)
    · rcases le_total c₃ c₁ with h31 | h13
      · rcases le_total (c₃ + c₄) c₁ with h341 | h134
        · exact Or.inl ⟨h341, h341.trans h12⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h31, h12, h134⟩)))))
      · rcases le_total c₃ (c₀ + c₁) with h301 | h013
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h13, h32, h301⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h013.trans h32, h013⟩))))))
  · rcases le_total c₃ c₁ with h31 | h13
    · exact Or.inr (Or.inr (Or.inl ⟨h23, h31⟩))
    · rcases le_total c₂ c₁ with h21 | h12
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h21, h13⟩)))
      · rcases le_total c₂ (c₀ + c₁) with h201 | h012
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h12, h23, h201⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h012, h012.trans h23⟩))))))

private lemma singlet_r4_dual_dom {N d' : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d' + 1) {w : Fin 4 → ℝ}
    (hsum : w 0 + w 1 + w 2 + w 3 = 1) {lam : Fin (d' + 1) → ℝ}
    (hbounds : ∀ i : Fin (d' + 1), 0 ≤ TauCeti.decSort lam i ∧ TauCeti.decSort lam i ≤ 2)
    (hsum_dec : ∑ i : Fin (d' + 1), TauCeti.decSort lam i = (N : ℝ))
    (hr2 : TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) ≤ (N : ℝ) - 1 + w 0)
    (hr3 : TauCeti.prefixSum (N / 2 - 1) (TauCeti.decSort lam) +
      TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) +
      TauCeti.prefixSum (N / 2 + 1) (TauCeti.decSort lam) ≤ 3 * (N : ℝ) - 4 + 2 * w 0 + w 1)
    (hr4a : TauCeti.prefixSum (N / 2 - 1) (TauCeti.decSort lam) +
      TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) +
      TauCeti.prefixSum (N / 2 + 2) (TauCeti.decSort lam) ≤
      3 * (N : ℝ) - 4 + 2 * w 0 + w 1 + w 2)
    (hr4b : TauCeti.prefixSum (N / 2 - 1) (TauCeti.decSort lam) +
      TauCeti.prefixSum (N / 2 + 1) (TauCeti.decSort lam) ≤
      2 * (N : ℝ) - 3 + w 0 + w 1 + w 2)
    (hr4c : TauCeti.prefixSum (N / 2 - 2) (TauCeti.decSort lam) +
      TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) +
      TauCeti.prefixSum (N / 2 + 1) (TauCeti.decSort lam) ≤
      3 * (N : ℝ) - 6 + 2 * w 0 + w 1 + w 2)
    {η : Fin (d' + 1) → ℝ} (hη : Antitone η) :
    ∃ v ∈ ({singletV4_1 N (d' + 1) w, singletV4_2 N (d' + 1) w, singletV4_3 N (d' + 1) w,
        singletV4_4 N (d' + 1) w, singletV4_5 N (d' + 1) w, singletV4_6 N (d' + 1) w,
        singletV4_7 N (d' + 1) w, singletV4_8 N (d' + 1) w} : Finset (Fin (d' + 1) → ℝ)),
      ∑ i, η i * TauCeti.decSort lam i ≤ ∑ i, η i * v i := by
  let V : Finset (Fin (d' + 1) → ℝ) :=
    {singletV4_1 N (d' + 1) w, singletV4_2 N (d' + 1) w, singletV4_3 N (d' + 1) w,
     singletV4_4 N (d' + 1) w, singletV4_5 N (d' + 1) w, singletV4_6 N (d' + 1) w,
     singletV4_7 N (d' + 1) w, singletV4_8 N (d' + 1) w}
  have hwsum' : ∑ J : Fin 4, w J = 1 := by simpa only [Fin.sum_univ_four] using hsum
  have hVcoe : (V : Set (Fin (d' + 1) → ℝ)) = generatingVertices N 0 (d' + 1) 4 w := by
    rw [generatingVertices_singlet_four hN hN6 hd hsum]
    simp only [V, Finset.coe_insert, Finset.coe_singleton]
  have hVs : ∀ v ∈ V, ∑ i, v i = (N : ℝ) := fun v hv ↦ by
    have hv' : v ∈ generatingVertices N 0 (d' + 1) 4 w := by
      rw [← hVcoe]; exact Finset.mem_coe.mpr hv
    rw [generatingVertices_def, Set.mem_ofPred_eq] at hv'
    obtain ⟨l, _, rfl⟩ := hv'
    exact sum_lineupVertex hwsum' l
  let c : Fin d' → ℝ := fun j ↦ η j.castSucc - η j.succ
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ sub_nonneg.mpr (hη (Fin.castSucc_le_succ j))
  let j₀ : Fin d' := ⟨N / 2 - 3, by omega⟩
  let j₁ : Fin d' := ⟨N / 2 - 2, by omega⟩
  let j₂ : Fin d' := ⟨N / 2 - 1, by omega⟩
  let j₃ : Fin d' := ⟨N / 2, by omega⟩
  let j₄ : Fin d' := ⟨N / 2 + 1, by omega⟩
  have hj₀ : ∀ j : Fin d', j.1 + 1 = N / 2 - 2 → j = j₀ := fun j h ↦
    Fin.ext (by dsimp only [j₀]; omega)
  have hj₁ : ∀ j : Fin d', j.1 + 1 = N / 2 - 1 → j = j₁ := fun j h ↦
    Fin.ext (by dsimp only [j₁]; omega)
  have hj₂ : ∀ j : Fin d', j.1 + 1 = N / 2 → j = j₂ := fun j h ↦
    Fin.ext (by dsimp only [j₂]; omega)
  have hj₃ : ∀ j : Fin d', j.1 + 1 = N / 2 + 1 → j = j₃ := fun j h ↦
    Fin.ext (by dsimp only [j₃]; omega)
  have hj₄ : ∀ j : Fin d', j.1 + 1 = N / 2 + 2 → j = j₄ := fun j h ↦
    Fin.ext (by dsimp only [j₄]; omega)
  let R₀ : Fin d' → ℝ := fun _ ↦ 0
  let R₁ : Fin d' → ℝ := fun j ↦ if j.1 = N / 2 - 1 then 1 else 0
  let R₂ : Fin d' → ℝ := fun j ↦
    (if j.1 = N / 2 - 2 then (1 : ℝ) else 0) + (if j.1 = N / 2 - 1 then 1 else 0) +
      (if j.1 = N / 2 then 1 else 0)
  let R₃ : Fin d' → ℝ := fun j ↦
    (if j.1 = N / 2 - 2 then (1 : ℝ) else 0) + (if j.1 = N / 2 - 1 then 1 else 0) +
      (if j.1 = N / 2 + 1 then 1 else 0)
  let R₄ : Fin d' → ℝ := fun j ↦
    (if j.1 = N / 2 - 2 then (1 : ℝ) else 0) + (if j.1 = N / 2 then 1 else 0)
  let R₅ : Fin d' → ℝ := fun j ↦
    (if j.1 = N / 2 - 3 then (1 : ℝ) else 0) + (if j.1 = N / 2 - 1 then 1 else 0) +
      (if j.1 = N / 2 then 1 else 0)
  have hR₀_vals : R₀ j₀ = 0 ∧ R₀ j₁ = 0 ∧ R₀ j₂ = 0 ∧ R₀ j₃ = 0 ∧ R₀ j₄ = 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hR₁_vals : R₁ j₀ = 0 ∧ R₁ j₁ = 0 ∧ R₁ j₂ = 1 ∧ R₁ j₃ = 0 ∧ R₁ j₄ = 0 := by
    dsimp [R₁, j₀, j₁, j₂, j₃, j₄]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | norm_num
  have hR₂_vals : R₂ j₀ = 0 ∧ R₂ j₁ = 1 ∧ R₂ j₂ = 1 ∧ R₂ j₃ = 1 ∧ R₂ j₄ = 0 := by
    dsimp [R₂, j₀, j₁, j₂, j₃, j₄]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | norm_num
  have hR₃_vals : R₃ j₀ = 0 ∧ R₃ j₁ = 1 ∧ R₃ j₂ = 1 ∧ R₃ j₃ = 0 ∧ R₃ j₄ = 1 := by
    dsimp [R₃, j₀, j₁, j₂, j₃, j₄]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | norm_num
  have hR₄_vals : R₄ j₀ = 0 ∧ R₄ j₁ = 1 ∧ R₄ j₂ = 0 ∧ R₄ j₃ = 1 ∧ R₄ j₄ = 0 := by
    dsimp [R₄, j₀, j₁, j₂, j₃, j₄]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | norm_num
  have hR₅_vals : R₅ j₀ = 1 ∧ R₅ j₁ = 0 ∧ R₅ j₂ = 1 ∧ R₅ j₃ = 1 ∧ R₅ j₄ = 0 := by
    dsimp [R₅, j₀, j₁, j₂, j₃, j₄]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | norm_num
  have hR_zero : ∀ j : Fin d', j ≠ j₀ → j ≠ j₁ → j ≠ j₂ → j ≠ j₃ → j ≠ j₄ →
      R₀ j = 0 ∧ R₁ j = 0 ∧ R₂ j = 0 ∧ R₃ j = 0 ∧ R₄ j = 0 ∧ R₅ j = 0 :=
    fun j h0 h1 h2 h3 h4 ↦ by
      have hn0 : j.1 ≠ N / 2 - 3 := fun h ↦ h0 (Fin.ext h)
      have hn1 : j.1 ≠ N / 2 - 2 := fun h ↦ h1 (Fin.ext h)
      have hn2 : j.1 ≠ N / 2 - 1 := fun h ↦ h2 (Fin.ext h)
      have hn3 : j.1 ≠ N / 2 := fun h ↦ h3 (Fin.ext h)
      have hn4 : j.1 ≠ N / 2 + 1 := fun h ↦ h4 (Fin.ext h)
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact ite_eq_right_iff.mpr fun h ↦ absurd h hn2
      · dsimp only [R₂]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn3), add_zero, add_zero]
      · dsimp only [R₃]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn4), add_zero, add_zero]
      · dsimp only [R₄]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn3), add_zero]
      · dsimp only [R₅]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn3), add_zero, add_zero]
  have hrem_split : ∀ (rA rB rC : Fin d' → ℝ) (α₁ α₂ α₃ : ℝ),
      (∀ j : Fin d', j ≠ j₀ → j ≠ j₁ → j ≠ j₂ → j ≠ j₃ → j ≠ j₄ →
        rA j = 0 ∧ rB j = 0 ∧ rC j = 0) →
      0 ≤ c j₀ - (α₁ * rA j₀ + α₂ * rB j₀ + α₃ * rC j₀) →
      0 ≤ c j₁ - (α₁ * rA j₁ + α₂ * rB j₁ + α₃ * rC j₁) →
      0 ≤ c j₂ - (α₁ * rA j₂ + α₂ * rB j₂ + α₃ * rC j₂) →
      0 ≤ c j₃ - (α₁ * rA j₃ + α₂ * rB j₃ + α₃ * rC j₃) →
      0 ≤ c j₄ - (α₁ * rA j₄ + α₂ * rB j₄ + α₃ * rC j₄) →
      ∀ j : Fin d', 0 ≤ c j - (α₁ * rA j + α₂ * rB j + α₃ * rC j) :=
    fun rA rB rC α₁ α₂ α₃ hz s0 s1 s2 s3 s4 j ↦ by
      by_cases h0 : j = j₀; · rwa [h0]
      by_cases h1 : j = j₁; · rwa [h1]
      by_cases h2 : j = j₂; · rwa [h2]
      by_cases h3 : j = j₃; · rwa [h3]
      by_cases h4 : j = j₄; · rwa [h4]
      obtain ⟨hA, hB, hC⟩ := hz j h0 h1 h2 h3 h4
      rw [hA, hB, hC]; simp only [mul_zero, add_zero, sub_zero]; exact hc0 j
  have hr₀_zero : ∀ y : Fin (d' + 1) → ℝ,
      ∑ j : Fin d', R₀ j * TauCeti.prefixSum (j.1 + 1) y = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun _ _ ↦ zero_mul _
  have hr₁_eval : ∀ y : Fin (d' + 1) → ℝ,
      ∑ j : Fin d', R₁ j * TauCeti.prefixSum (j.1 + 1) y =
        TauCeti.prefixSum (N / 2) y := fun y ↦ by
    rw [sum_eRay (by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
    dsimp; rw [show N / 2 - 1 + 1 = N / 2 by omega]
  have hr₂_eval : ∀ y : Fin (d' + 1) → ℝ,
      ∑ j : Fin d', R₂ j * TauCeti.prefixSum (j.1 + 1) y =
        TauCeti.prefixSum (N / 2 - 1) y + TauCeti.prefixSum (N / 2) y +
          TauCeti.prefixSum (N / 2 + 1) y := fun y ↦ by
    simp only [R₂, add_mul, Finset.sum_add_distrib,
      sum_eRay (show N / 2 - 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
      sum_eRay (show N / 2 - 1 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
      sum_eRay (show N / 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
    rw [show N / 2 - 2 + 1 = N / 2 - 1 by omega, show N / 2 - 1 + 1 = N / 2 by omega]
  have hr₃_eval : ∀ y : Fin (d' + 1) → ℝ,
      ∑ j : Fin d', R₃ j * TauCeti.prefixSum (j.1 + 1) y =
        TauCeti.prefixSum (N / 2 - 1) y + TauCeti.prefixSum (N / 2) y +
          TauCeti.prefixSum (N / 2 + 2) y := fun y ↦ by
    simp only [R₃, add_mul, Finset.sum_add_distrib,
      sum_eRay (show N / 2 - 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
      sum_eRay (show N / 2 - 1 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
      sum_eRay (show N / 2 + 1 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
    rw [show N / 2 - 2 + 1 = N / 2 - 1 by omega, show N / 2 - 1 + 1 = N / 2 by omega,
      show N / 2 + 1 + 1 = N / 2 + 2 by omega]
  have hr₄_eval : ∀ y : Fin (d' + 1) → ℝ,
      ∑ j : Fin d', R₄ j * TauCeti.prefixSum (j.1 + 1) y =
        TauCeti.prefixSum (N / 2 - 1) y + TauCeti.prefixSum (N / 2 + 1) y := fun y ↦ by
    simp only [R₄, add_mul, Finset.sum_add_distrib,
      sum_eRay (show N / 2 - 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
      sum_eRay (show N / 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
    rw [show N / 2 - 2 + 1 = N / 2 - 1 by omega]
  have hr₅_eval : ∀ y : Fin (d' + 1) → ℝ,
      ∑ j : Fin d', R₅ j * TauCeti.prefixSum (j.1 + 1) y =
        TauCeti.prefixSum (N / 2 - 2) y + TauCeti.prefixSum (N / 2) y +
          TauCeti.prefixSum (N / 2 + 1) y := fun y ↦ by
    simp only [R₅, add_mul, Finset.sum_add_distrib,
      sum_eRay (show N / 2 - 3 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
      sum_eRay (show N / 2 - 1 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y),
      sum_eRay (show N / 2 < d' by omega) (fun j ↦ TauCeti.prefixSum (j.1 + 1) y)]
    rw [show N / 2 - 3 + 1 = N / 2 - 2 by omega, show N / 2 - 1 + 1 = N / 2 by omega]
  have hP_le_2 : ∀ m : ℕ, TauCeti.prefixSum m (TauCeti.decSort lam) ≤ 2 * (m : ℝ) :=
    prefixSum_le_two_mul_of_le_two (fun i ↦ (hbounds i).2)
  have hP_le_N : ∀ m : ℕ, TauCeti.prefixSum m (TauCeti.decSort lam) ≤ (N : ℝ) := fun m ↦
    (prefixSum_le_sum_of_nonneg (fun i ↦ (hbounds i).1) m).trans_eq hsum_dec
  have hmV : ∀ v ∈ V, ∑ i, TauCeti.decSort lam i = ∑ i, v i := fun v hv ↦ by
    rw [hsum_dec, hVs v hv]
  have habel : ∀ {v : Fin (d' + 1) → ℝ}, v ∈ V →
      (∑ j : Fin d', c j * TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        ∑ j : Fin d', c j * TauCeti.prefixSum (j.1 + 1) v) →
      ∃ v' ∈ V, ∑ i, η i * TauCeti.decSort lam i ≤ ∑ i, η i * v' i :=
    fun {v} hv hle ↦ ⟨v, hv, by
      refine abel_sum_le_of_cone (hmV v hv) ?_
      simp_rw [prefixSum_castSucc_eq_sum_Iic]
      exact hle⟩
  have hcone123 : ∀ {v : Fin (d' + 1) → ℝ}, v ∈ V → ∀ {bad : Finset (Fin d')},
      (∀ j ∉ bad, TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        TauCeti.prefixSum (j.1 + 1) v) →
      ∀ (α₁ α₂ α₃ : ℝ), 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
      α₂ + α₃ ≤ c j₁ → α₁ + α₂ + α₃ ≤ c j₂ → α₂ ≤ c j₃ → α₃ ≤ c j₄ →
      (∀ j ∈ bad, c j - (α₁ * R₁ j + α₂ * R₂ j + α₃ * R₃ j) = 0) →
      (α₁ = 0 ∨ TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) ≤
        TauCeti.prefixSum (N / 2) v) →
      (∑ j, R₂ j * TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        ∑ j, R₂ j * TauCeti.prefixSum (j.1 + 1) v) →
      (∑ j, R₃ j * TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        ∑ j, R₃ j * TauCeti.prefixSum (j.1 + 1) v) →
      ∃ v' ∈ V, ∑ i, η i * TauCeti.decSort lam i ≤ ∑ i, η i * v' i := by
    intro v hv bad hbad α₁ α₂ α₃ hα₁ hα₂ hα₃ hc1 hc2 hc3 hc4 hrem_bad hr₁ hr₂ hr₃
    refine habel hv ?_
    rcases hr₁ with rfl | hr₁
    · refine ray_decomp_three_le (bad := bad) (r₁ := R₀) (r₂ := R₂) (r₃ := R₃)
        hbad le_rfl hα₂ hα₃
        (hrem_split R₀ R₂ R₃ 0 α₂ α₃
          (fun j h0' h1' h2' h3' h4' ↦ let h := hR_zero j h0' h1' h2' h3' h4'
            ⟨h.1, h.2.2.1, h.2.2.2.1⟩)
          (by simp only [hR₀_vals, hR₂_vals, hR₃_vals]; linarith only [hc0 j₀])
          (by simp only [hR₀_vals, hR₂_vals, hR₃_vals]; linarith only [hc1])
          (by simp only [hR₀_vals, hR₂_vals, hR₃_vals]; linarith only [hc2])
          (by simp only [hR₀_vals, hR₂_vals, hR₃_vals]; linarith only [hc3])
          (by simp only [hR₀_vals, hR₂_vals, hR₃_vals]; linarith only [hc4]))
        (fun j hj ↦ by have h := hrem_bad j hj; rw [zero_mul] at h ⊢; exact h)
        (by rw [hr₀_zero, hr₀_zero]) hr₂ hr₃
    · refine ray_decomp_three_le (bad := bad) (r₁ := R₁) (r₂ := R₂) (r₃ := R₃)
        hbad hα₁ hα₂ hα₃
        (hrem_split R₁ R₂ R₃ α₁ α₂ α₃
          (fun j h0' h1' h2' h3' h4' ↦ let h := hR_zero j h0' h1' h2' h3' h4'
            ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)
          (by simp only [hR₁_vals, hR₂_vals, hR₃_vals]; linarith only [hc0 j₀])
          (by simp only [hR₁_vals, hR₂_vals, hR₃_vals]; linarith only [hc1])
          (by simp only [hR₁_vals, hR₂_vals, hR₃_vals]; linarith only [hc2])
          (by simp only [hR₁_vals, hR₂_vals, hR₃_vals]; linarith only [hc3])
          (by simp only [hR₁_vals, hR₂_vals, hR₃_vals]; linarith only [hc4]))
        hrem_bad (by rw [hr₁_eval, hr₁_eval]; exact hr₁) hr₂ hr₃
  have hcone24 : ∀ {v : Fin (d' + 1) → ℝ}, v ∈ V → ∀ {bad : Finset (Fin d')},
      (∀ j ∉ bad, TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        TauCeti.prefixSum (j.1 + 1) v) →
      ∀ (α₂ α₃ : ℝ), 0 ≤ α₂ → 0 ≤ α₃ →
      α₂ + α₃ ≤ c j₁ → α₂ ≤ c j₂ → α₂ + α₃ ≤ c j₃ →
      (∀ j ∈ bad, c j - (0 * R₀ j + α₂ * R₂ j + α₃ * R₄ j) = 0) →
      (∑ j, R₂ j * TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        ∑ j, R₂ j * TauCeti.prefixSum (j.1 + 1) v) →
      (∑ j, R₄ j * TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        ∑ j, R₄ j * TauCeti.prefixSum (j.1 + 1) v) →
      ∃ v' ∈ V, ∑ i, η i * TauCeti.decSort lam i ≤ ∑ i, η i * v' i := by
    intro v hv bad hbad α₂ α₃ hα₂ hα₃ hc1 hc2 hc3 hrem_bad hr₂ hr₄
    refine habel hv ?_
    refine ray_decomp_three_le (bad := bad) (r₁ := R₀) (r₂ := R₂) (r₃ := R₄)
      hbad le_rfl hα₂ hα₃
      (hrem_split R₀ R₂ R₄ 0 α₂ α₃
        (fun j h0' h1' h2' h3' h4' ↦ let h := hR_zero j h0' h1' h2' h3' h4'
          ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩)
        (by simp only [hR₀_vals, hR₂_vals, hR₄_vals]; linarith only [hc0 j₀])
        (by simp only [hR₀_vals, hR₂_vals, hR₄_vals]; linarith only [hc1])
        (by simp only [hR₀_vals, hR₂_vals, hR₄_vals]; linarith only [hc2])
        (by simp only [hR₀_vals, hR₂_vals, hR₄_vals]; linarith only [hc3])
        (by simp only [hR₀_vals, hR₂_vals, hR₄_vals]; linarith only [hc0 j₄]))
      hrem_bad (by rw [hr₀_zero, hr₀_zero]) hr₂ hr₄
  have hcone125 : ∀ {v : Fin (d' + 1) → ℝ}, v ∈ V → ∀ {bad : Finset (Fin d')},
      (∀ j ∉ bad, TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        TauCeti.prefixSum (j.1 + 1) v) →
      ∀ (α₁ α₂ α₃ : ℝ), 0 ≤ α₁ → 0 ≤ α₂ → 0 ≤ α₃ →
      α₃ ≤ c j₀ → α₂ ≤ c j₁ → α₁ + α₂ + α₃ ≤ c j₂ → α₂ + α₃ ≤ c j₃ →
      (∀ j ∈ bad, c j - (α₁ * R₁ j + α₂ * R₂ j + α₃ * R₅ j) = 0) →
      (α₁ = 0 ∨ TauCeti.prefixSum (N / 2) (TauCeti.decSort lam) ≤
        TauCeti.prefixSum (N / 2) v) →
      (∑ j, R₂ j * TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        ∑ j, R₂ j * TauCeti.prefixSum (j.1 + 1) v) →
      (∑ j, R₅ j * TauCeti.prefixSum (j.1 + 1) (TauCeti.decSort lam) ≤
        ∑ j, R₅ j * TauCeti.prefixSum (j.1 + 1) v) →
      ∃ v' ∈ V, ∑ i, η i * TauCeti.decSort lam i ≤ ∑ i, η i * v' i := by
    intro v hv bad hbad α₁ α₂ α₃ hα₁ hα₂ hα₃ hc0' hc1 hc2 hc3 hrem_bad hr₁ hr₂ hr₅
    refine habel hv ?_
    rcases hr₁ with rfl | hr₁
    · refine ray_decomp_three_le (bad := bad) (r₁ := R₀) (r₂ := R₂) (r₃ := R₅)
        hbad le_rfl hα₂ hα₃
        (hrem_split R₀ R₂ R₅ 0 α₂ α₃
          (fun j h0' h1' h2' h3' h4' ↦ let h := hR_zero j h0' h1' h2' h3' h4'
            ⟨h.1, h.2.2.1, h.2.2.2.2.2⟩)
          (by simp only [hR₀_vals, hR₂_vals, hR₅_vals]; linarith only [hc0'])
          (by simp only [hR₀_vals, hR₂_vals, hR₅_vals]; linarith only [hc1])
          (by simp only [hR₀_vals, hR₂_vals, hR₅_vals]; linarith only [hc2])
          (by simp only [hR₀_vals, hR₂_vals, hR₅_vals]; linarith only [hc3])
          (by simp only [hR₀_vals, hR₂_vals, hR₅_vals]; linarith only [hc0 j₄]))
        (fun j hj ↦ by have h := hrem_bad j hj; rw [zero_mul] at h ⊢; exact h)
        (by rw [hr₀_zero, hr₀_zero]) hr₂ hr₅
    · refine ray_decomp_three_le (bad := bad) (r₁ := R₁) (r₂ := R₂) (r₃ := R₅)
        hbad hα₁ hα₂ hα₃
        (hrem_split R₁ R₂ R₅ α₁ α₂ α₃
          (fun j h0' h1' h2' h3' h4' ↦ let h := hR_zero j h0' h1' h2' h3' h4'
            ⟨h.2.1, h.2.2.1, h.2.2.2.2.2⟩)
          (by simp only [hR₁_vals, hR₂_vals, hR₅_vals]; linarith only [hc0'])
          (by simp only [hR₁_vals, hR₂_vals, hR₅_vals]; linarith only [hc1])
          (by simp only [hR₁_vals, hR₂_vals, hR₅_vals]; linarith only [hc2])
          (by simp only [hR₁_vals, hR₂_vals, hR₅_vals]; linarith only [hc3])
          (by simp only [hR₁_vals, hR₂_vals, hR₅_vals]; linarith only [hc0 j₄]))
        hrem_bad (by rw [hr₁_eval, hr₁_eval]; exact hr₁) hr₂ hr₅
  have hv1 : singletV4_1 N (d' + 1) w ∈ V := Finset.mem_insert_self _ _
  have hv2 : singletV4_2 N (d' + 1) w ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hv3 : singletV4_3 N (d' + 1) w ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hv4 : singletV4_4 N (d' + 1) w ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hv5 : singletV4_5 N (d' + 1) w ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
  have hv6 : singletV4_6 N (d' + 1) w ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
  have hv7 : singletV4_7 N (d' + 1) w ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_self _ _))))))
  have hv8 : singletV4_8 N (d' + 1) w ∈ V :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))))
  rcases cone_eight_split (c j₀) (c j₁) (c j₂) (c j₃) (c j₄) with
    ⟨h34_1, h34_2⟩ | ⟨h32, h2_34, h21⟩ | ⟨h23, h31⟩ | ⟨h21, h13⟩ |
    ⟨h12, h23, h2_01⟩ | ⟨h31, h12, h1_34⟩ | ⟨h13, h32, h3_01⟩ | ⟨h01_2, h01_3⟩
  · obtain ⟨_, hm1, h0, hp1, hp2⟩ := singletV4_1_vals hN hN6 hd w
    exact hcone123 hv1 (bad := {j₂, j₃, j₄})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact singletV4_1_off_bad_le hN hN6 hd w hP_le_2 hP_le_N
          (fun h ↦ hj (Or.inl (hj₂ j h))) (fun h ↦ hj (Or.inr (Or.inl (hj₃ j h))))
          (fun h ↦ hj (Or.inr (Or.inr (hj₄ j h)))))
      (c j₂ - c j₃ - c j₄) (c j₃) (c j₄)
      (by linarith only [h34_2]) (hc0 j₃) (hc0 j₄) h34_1 (by linarith only []) le_rfl le_rfl
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp only [hR₁_vals, hR₂_vals, hR₃_vals] <;> ring)
      (Or.inr (by rw [h0]; exact hr2))
      (by rw [hr₂_eval, hr₂_eval, hm1, h0, hp1]; linarith only [hr3])
      (by rw [hr₃_eval, hr₃_eval, hm1, h0, hp2]; linarith only [hr4a])
  · obtain ⟨_, hm1, h0, hp1, hp2⟩ := singletV4_2_vals hN hN6 hd w
    exact hcone123 hv2 (bad := {j₂, j₃})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact singletV4_2_off_bad_le hN hN6 hd w hP_le_2 hP_le_N
          (fun h ↦ hj (Or.inl (hj₂ j h))) (fun h ↦ hj (Or.inr (hj₃ j h))))
      0 (c j₃) (c j₂ - c j₃)
      le_rfl (hc0 j₃) (by linarith only [h32]) (by linarith only [h21]) (by linarith only [])
      le_rfl (by linarith only [h2_34])
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp only [hR₁_vals, hR₂_vals, hR₃_vals] <;> ring)
      (Or.inl rfl)
      (by rw [hr₂_eval, hr₂_eval, hm1, h0, hp1]; linarith only [hr3])
      (by rw [hr₃_eval, hr₃_eval, hm1, h0, hp2]; linarith only [hr4a])
  · obtain ⟨_, hm1, h0, hp1, _⟩ := singletV4_3_vals hN hN6 hd w
    exact hcone24 hv3 (bad := {j₂, j₃})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact singletV4_3_off_bad_le hN hN6 hd w hP_le_2 hP_le_N
          (fun h ↦ hj (Or.inl (hj₂ j h))) (fun h ↦ hj (Or.inr (hj₃ j h))))
      (c j₂) (c j₃ - c j₂)
      (hc0 j₂) (by linarith only [h23]) (by linarith only [h31]) le_rfl (by linarith only [])
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp only [hR₀_vals, hR₂_vals, hR₄_vals] <;> ring)
      (by rw [hr₂_eval, hr₂_eval, hm1, h0, hp1]; linarith only [hr3])
      (by rw [hr₄_eval, hr₄_eval, hm1, hp1]; linarith only [hr4b])
  · obtain ⟨_, hm1, h0, hp1, _⟩ := singletV4_4_vals hN hN6 hd w
    exact hcone24 hv4 (bad := {j₁, j₂})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact singletV4_4_off_bad_le hN hN6 hd w hP_le_2 hP_le_N
          (fun h ↦ hj (Or.inl (hj₁ j h))) (fun h ↦ hj (Or.inr (hj₂ j h))))
      (c j₂) (c j₁ - c j₂)
      (hc0 j₂) (by linarith only [h21]) (by linarith only []) le_rfl (by linarith only [h13])
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp only [hR₀_vals, hR₂_vals, hR₄_vals] <;> ring)
      (by rw [hr₂_eval, hr₂_eval, hm1, h0, hp1]; linarith only [hr3])
      (by rw [hr₄_eval, hr₄_eval, hm1, hp1]; linarith only [hr4b])
  · obtain ⟨hm2, hm1, h0, hp1, _⟩ := singletV4_5_vals hN hN6 hd w
    exact hcone125 hv5 (bad := {j₁, j₂})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact singletV4_5_off_bad_le hN hN6 hd w hP_le_2 hP_le_N
          (fun h ↦ hj (Or.inl (hj₁ j h))) (fun h ↦ hj (Or.inr (hj₂ j h))))
      0 (c j₁) (c j₂ - c j₁)
      le_rfl (hc0 j₁) (by linarith only [h12]) (by linarith only [h2_01]) le_rfl
      (by linarith only []) (by linarith only [h23])
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp only [hR₁_vals, hR₂_vals, hR₅_vals] <;> ring)
      (Or.inl rfl)
      (by rw [hr₂_eval, hr₂_eval, hm1, h0, hp1]; linarith only [hr3])
      (by rw [hr₅_eval, hr₅_eval, hm2, h0, hp1]; linarith only [hr4c])
  · obtain ⟨_, hm1, h0, hp1, hp2⟩ := singletV4_6_vals hN hN6 hd w
    exact hcone123 hv6 (bad := {j₁, j₂, j₃})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact singletV4_6_off_bad_le hN hN6 hd w hP_le_2 hP_le_N
          (fun h ↦ hj (Or.inl (hj₁ j h))) (fun h ↦ hj (Or.inr (Or.inl (hj₂ j h))))
          (fun h ↦ hj (Or.inr (Or.inr (hj₃ j h)))))
      (c j₂ - c j₁) (c j₃) (c j₁ - c j₃)
      (by linarith only [h12]) (hc0 j₃) (by linarith only [h31]) (by linarith only [])
      (by linarith only []) le_rfl (by linarith only [h1_34])
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp only [hR₁_vals, hR₂_vals, hR₃_vals] <;> ring)
      (Or.inr (by rw [h0]; exact hr2))
      (by rw [hr₂_eval, hr₂_eval, hm1, h0, hp1]; linarith only [hr3])
      (by rw [hr₃_eval, hr₃_eval, hm1, h0, hp2]; linarith only [hr4a])
  · obtain ⟨hm2, hm1, h0, hp1, _⟩ := singletV4_7_vals hN hN6 hd w
    exact hcone125 hv7 (bad := {j₁, j₂, j₃})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact singletV4_7_off_bad_le hN hN6 hd w hP_le_2 hP_le_N
          (fun h ↦ hj (Or.inl (hj₁ j h))) (fun h ↦ hj (Or.inr (Or.inl (hj₂ j h))))
          (fun h ↦ hj (Or.inr (Or.inr (hj₃ j h)))))
      (c j₂ - c j₃) (c j₁) (c j₃ - c j₁)
      (by linarith only [h32]) (hc0 j₁) (by linarith only [h13]) (by linarith only [h3_01]) le_rfl
      (by linarith only []) (by linarith only [])
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp only [hR₁_vals, hR₂_vals, hR₅_vals] <;> ring)
      (Or.inr (by rw [h0]; exact hr2))
      (by rw [hr₂_eval, hr₂_eval, hm1, h0, hp1]; linarith only [hr3])
      (by rw [hr₅_eval, hr₅_eval, hm2, h0, hp1]; linarith only [hr4c])
  · obtain ⟨hm2, hm1, h0, hp1, _⟩ := singletV4_8_vals hN hN6 hd w
    exact hcone125 hv8 (bad := {j₀, j₁, j₂})
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        exact singletV4_8_off_bad_le hN hN6 hd w hP_le_2 hP_le_N
          (fun h ↦ hj (Or.inl (hj₀ j h))) (fun h ↦ hj (Or.inr (Or.inl (hj₁ j h))))
          (fun h ↦ hj (Or.inr (Or.inr (hj₂ j h)))))
      (c j₂ - c j₀ - c j₁) (c j₁) (c j₀)
      (by linarith only [h01_2]) (hc0 j₁) (hc0 j₀) le_rfl le_rfl (by linarith only [])
      (by linarith only [h01_3])
      (fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl | rfl <;> simp only [hR₁_vals, hR₂_vals, hR₅_vals] <;> ring)
      (Or.inr (by rw [h0]; exact hr2))
      (by rw [hr₂_eval, hr₂_eval, hm1, h0, hp1]; linarith only [hr3])
      (by rw [hr₅_eval, hr₅_eval, hm2, h0, hp1]; linarith only [hr4c])

/-- **Singlet `r = 4` V-rep = H-rep (`§4.4`, `Eq. (38)`, `App. A.2`)**:
`lam ∈ spectralPolytopeVRep N 0 d 4 w` if and only if `SatisfiesSingletR4Constraints N d w lam`. -/
theorem singlet_r4_vrep_iff_hrep {N d : ℕ} (hN : Even N) (hN6 : 6 ≤ N)
    (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J)
    (hsum : w 0 + w 1 + w 2 + w 3 = 1) {lam : Fin d → ℝ} :
    lam ∈ spectralPolytopeVRep N 0 d 4 w ↔ SatisfiesSingletR4Constraints N d w lam := by
  let V : Finset (Fin d → ℝ) :=
    {singletV4_1 N d w, singletV4_2 N d w, singletV4_3 N d w, singletV4_4 N d w,
     singletV4_5 N d w, singletV4_6 N d w, singletV4_7 N d w, singletV4_8 N d w}
  have hVcoe : (V : Set (Fin d → ℝ)) = generatingVertices N 0 d 4 w := by
    rw [generatingVertices_singlet_four hN hN6 hd hsum]
    simp only [V, Finset.coe_insert, Finset.coe_singleton]
  have hwsum' : ∑ J : Fin 4, w J = 1 := by simpa only [Fin.sum_univ_four] using hsum
  have hv_lineup : ∀ v ∈ V, ∃ l : Fin 4 → SpinConfigState N 0 d,
      IsValidLineup l ∧ v = lineupVertex w l := fun v hv ↦ by
    have hv' : v ∈ generatingVertices N 0 d 4 w := by
      rw [← hVcoe]; exact Finset.mem_coe.mpr hv
    rw [generatingVertices_def, Set.mem_ofPred_eq] at hv'; exact hv'
  have hVanti : ∀ v ∈ V, Antitone v := fun v hv ↦ by
    obtain ⟨l, hl, rfl⟩ := hv_lineup v hv; exact lineupVertex_antitone hw hw0 hl
  have hVb : ∀ v ∈ V, ∀ i, 0 ≤ v i ∧ v i ≤ 2 := fun v hv i ↦ by
    obtain ⟨l, _, rfl⟩ := hv_lineup v hv; exact lineupVertex_bounds hw0 hwsum' l i
  have hVs : ∀ v ∈ V, ∑ i, v i = (N : ℝ) := fun v hv ↦ by
    obtain ⟨l, _, rfl⟩ := hv_lineup v hv; exact sum_lineupVertex hwsum' l
  rw [spectralPolytopeVRep_def, ← hVcoe, Convex.mem_permOrbitHull_iff_antitone_support hVanti,
    satisfiesSingletR4Constraints_def, satisfiesSingletR3Constraints_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsat := singletV4_sat hN hN6 hd (hw0 2) (hw0 3) (hw (by decide)) hsum
  refine ⟨fun hsupp ↦ ?_, fun ⟨⟨hbounds, hsum_dec, hr2, hr3⟩, hr4a, hr4b, hr4c⟩ η hη ↦ ?_⟩
  · obtain ⟨hbounds, hsum_dec⟩ := decSort_sum_and_bounds_of_support hVb hVs hsupp
    refine ⟨⟨hbounds, hsum_dec, ?_, ?_⟩, ?_, ?_, ?_⟩
    · let η₂ := Convex.fundamentalDualVec d ⟨N / 2 - 1, by omega⟩
      obtain ⟨v, hv, hle⟩ := hsupp η₂ (Convex.fundamentalDualVec_antitone d _)
      have hpair : ∀ y : Fin d → ℝ, ∑ i, η₂ i * y i = TauCeti.prefixSum (N / 2) y := fun y ↦ by
        have h := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 1, by omega⟩ : Fin d) y
        dsimp at h; rwa [show N / 2 - 1 + 1 = N / 2 by omega] at h
      rw [hpair, hpair] at hle; exact hle.trans (hsat v hv).1
    · let η₃ := Convex.fundamentalDualVec d ⟨N / 2 - 2, by omega⟩ +
        Convex.fundamentalDualVec d ⟨N / 2 - 1, by omega⟩ +
        Convex.fundamentalDualVec d ⟨N / 2, by omega⟩
      have hη₃ : Antitone η₃ := ((Convex.fundamentalDualVec_antitone d _).add
        (Convex.fundamentalDualVec_antitone d _)).add (Convex.fundamentalDualVec_antitone d _)
      obtain ⟨v, hv, hle⟩ := hsupp η₃ hη₃
      have hpair : ∀ y : Fin d → ℝ, ∑ i, η₃ i * y i =
          TauCeti.prefixSum (N / 2 - 1) y + TauCeti.prefixSum (N / 2) y +
            TauCeti.prefixSum (N / 2 + 1) y := fun y ↦ by
        simp only [η₃, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have ha := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 2, by omega⟩ : Fin d) y
        have hb := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 1, by omega⟩ : Fin d) y
        have hc := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2, by omega⟩ : Fin d) y
        dsimp at ha hb hc
        rw [show N / 2 - 2 + 1 = N / 2 - 1 by omega] at ha
        rw [show N / 2 - 1 + 1 = N / 2 by omega] at hb
        rw [ha, hb, hc]
      rw [hpair, hpair] at hle; exact hle.trans (hsat v hv).2.1
    · let ηa := Convex.fundamentalDualVec d ⟨N / 2 - 2, by omega⟩ +
        Convex.fundamentalDualVec d ⟨N / 2 - 1, by omega⟩ +
        Convex.fundamentalDualVec d ⟨N / 2 + 1, by omega⟩
      have hηa : Antitone ηa := ((Convex.fundamentalDualVec_antitone d _).add
        (Convex.fundamentalDualVec_antitone d _)).add (Convex.fundamentalDualVec_antitone d _)
      obtain ⟨v, hv, hle⟩ := hsupp ηa hηa
      have hpair : ∀ y : Fin d → ℝ, ∑ i, ηa i * y i =
          TauCeti.prefixSum (N / 2 - 1) y + TauCeti.prefixSum (N / 2) y +
            TauCeti.prefixSum (N / 2 + 2) y := fun y ↦ by
        simp only [ηa, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have ha := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 2, by omega⟩ : Fin d) y
        have hb := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 1, by omega⟩ : Fin d) y
        have hc := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 + 1, by omega⟩ : Fin d) y
        dsimp at ha hb hc
        rw [show N / 2 - 2 + 1 = N / 2 - 1 by omega] at ha
        rw [show N / 2 - 1 + 1 = N / 2 by omega] at hb
        rw [show N / 2 + 1 + 1 = N / 2 + 2 by omega] at hc
        rw [ha, hb, hc]
      rw [hpair, hpair] at hle; exact hle.trans (hsat v hv).2.2.1
    · let ηb := Convex.fundamentalDualVec d ⟨N / 2 - 2, by omega⟩ +
        Convex.fundamentalDualVec d ⟨N / 2, by omega⟩
      have hηb : Antitone ηb := (Convex.fundamentalDualVec_antitone d _).add
        (Convex.fundamentalDualVec_antitone d _)
      obtain ⟨v, hv, hle⟩ := hsupp ηb hηb
      have hpair : ∀ y : Fin d → ℝ, ∑ i, ηb i * y i =
          TauCeti.prefixSum (N / 2 - 1) y + TauCeti.prefixSum (N / 2 + 1) y := fun y ↦ by
        simp only [ηb, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have ha := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 2, by omega⟩ : Fin d) y
        have hb := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2, by omega⟩ : Fin d) y
        dsimp at ha hb
        rw [show N / 2 - 2 + 1 = N / 2 - 1 by omega] at ha
        rw [ha, hb]
      rw [hpair, hpair] at hle; exact hle.trans (hsat v hv).2.2.2.1
    · let ηc := Convex.fundamentalDualVec d ⟨N / 2 - 3, by omega⟩ +
        Convex.fundamentalDualVec d ⟨N / 2 - 1, by omega⟩ +
        Convex.fundamentalDualVec d ⟨N / 2, by omega⟩
      have hηc : Antitone ηc := ((Convex.fundamentalDualVec_antitone d _).add
        (Convex.fundamentalDualVec_antitone d _)).add (Convex.fundamentalDualVec_antitone d _)
      obtain ⟨v, hv, hle⟩ := hsupp ηc hηc
      have hpair : ∀ y : Fin d → ℝ, ∑ i, ηc i * y i =
          TauCeti.prefixSum (N / 2 - 2) y + TauCeti.prefixSum (N / 2) y +
            TauCeti.prefixSum (N / 2 + 1) y := fun y ↦ by
        simp only [ηc, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        have ha := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 3, by omega⟩ : Fin d) y
        have hb := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2 - 1, by omega⟩ : Fin d) y
        have hc := Convex.sum_fundamentalDualVec_mul_eq_prefixSum
          (⟨N / 2, by omega⟩ : Fin d) y
        dsimp at ha hb hc
        rw [show N / 2 - 3 + 1 = N / 2 - 2 by omega] at ha
        rw [show N / 2 - 1 + 1 = N / 2 by omega] at hb
        rw [ha, hb, hc]
      rw [hpair, hpair] at hle; exact hle.trans (hsat v hv).2.2.2.2
  · cases d with
    | zero => omega
    | succ d' =>
      exact singlet_r4_dual_dom hN hN6 hd hsum hbounds hsum_dec hr2 hr3 hr4a hr4b hr4c hη

/-- **Hierarchy reduction (`r = 4` to `r = 3`)**: when `w 3 = 0` and `w 0 + w 1 + w 2 + w 3 = 1`,
`SatisfiesSingletR4Constraints` is equivalent to `SatisfiesSingletR3Constraints` for
`![w 0, w 1, w 2]`. -/
theorem satisfiesSingletR4Constraints_zero_last_iff {N d : ℕ} (hN : Even N) (hN4 : 4 ≤ N)
    {w : Fin 4 → ℝ} (hw3 : w 3 = 0) (hsum : w 0 + w 1 + w 2 + w 3 = 1) {lam : Fin d → ℝ} :
    SatisfiesSingletR4Constraints N d w lam ↔
      SatisfiesSingletR3Constraints N d ![w 0, w 1, w 2] lam := by
  rw [satisfiesSingletR4Constraints_def, satisfiesSingletR3Constraints_def,
    satisfiesSingletR3Constraints_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨h3, _⟩ ↦ h3, fun ⟨hb, hs, hr2, hr3⟩ ↦ ⟨⟨hb, hs, hr2, hr3⟩, ?_, ?_, ?_⟩⟩
  · have hm1 : TauCeti.prefixSum (N / 2 - 1) (TauCeti.decSort lam) ≤ (N : ℝ) - 2 := by
      have hle := prefixSum_le_two_mul_of_le_two (fun i ↦ (hb i).2) (N / 2 - 1)
      have hc := two_mul_half_sub_one hN (by omega)
      linarith
    have hp2 : TauCeti.prefixSum (N / 2 + 2) (TauCeti.decSort lam) ≤ (N : ℝ) :=
      (prefixSum_le_sum_of_nonneg (fun i ↦ (hb i).1) (N / 2 + 2)).trans_eq hs
    linarith
  · have hm1 : TauCeti.prefixSum (N / 2 - 1) (TauCeti.decSort lam) ≤ (N : ℝ) - 2 := by
      have hle := prefixSum_le_two_mul_of_le_two (fun i ↦ (hb i).2) (N / 2 - 1)
      have hc := two_mul_half_sub_one hN (by omega)
      linarith
    have hp1 : TauCeti.prefixSum (N / 2 + 1) (TauCeti.decSort lam) ≤ (N : ℝ) :=
      (prefixSum_le_sum_of_nonneg (fun i ↦ (hb i).1) (N / 2 + 1)).trans_eq hs
    linarith
  · have hm2 : TauCeti.prefixSum (N / 2 - 2) (TauCeti.decSort lam) ≤ (N : ℝ) - 4 := by
      have hle := prefixSum_le_two_mul_of_le_two (fun i ↦ (hb i).2) (N / 2 - 2)
      have hc := two_mul_half_sub_two hN hN4
      linarith
    have hp1 : TauCeti.prefixSum (N / 2 + 1) (TauCeti.decSort lam) ≤ (N : ℝ) :=
      (prefixSum_le_sum_of_nonneg (fun i ↦ (hb i).1) (N / 2 + 1)).trans_eq hs
    linarith

/-- **Polytope hierarchy reduction (`r = 4` to `r = 3`)**: when `w 3 = 0`, the `r = 4` singlet
spectral polytope `spectralPolytopeVRep N 0 d 4 w` coincides with the `r = 3` polytope
`spectralPolytopeVRep N 0 d 3 ![w 0, w 1, w 2]`. -/
theorem spectralPolytopeVRep_singlet_four_zero_last_eq_three {N d : ℕ} (hN : Even N)
    (hN6 : 6 ≤ N) (hd : N / 2 + 3 ≤ d) {w : Fin 4 → ℝ} (hw : Antitone w)
    (hw0 : ∀ J, 0 ≤ w J) (hw3 : w 3 = 0) (hsum : w 0 + w 1 + w 2 + w 3 = 1) :
    spectralPolytopeVRep N 0 d 4 w = spectralPolytopeVRep N 0 d 3 ![w 0, w 1, w 2] := by
  have hw' : Antitone (![w 0, w 1, w 2] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hw (by decide)
  have hw0' : ∀ J : Fin 3, 0 ≤ (![w 0, w 1, w 2] : Fin 3 → ℝ) J := fun J ↦ by
    fin_cases J <;> exact hw0 _
  have hsum' : (![w 0, w 1, w 2] : Fin 3 → ℝ) 0 + ![w 0, w 1, w 2] 1 +
      ![w 0, w 1, w 2] 2 = 1 := by
    dsimp; linarith
  ext lam
  rw [singlet_r4_vrep_iff_hrep hN hN6 hd hw hw0 hsum,
    satisfiesSingletR4Constraints_zero_last_iff hN (by omega) hw3 hsum,
    ← singlet_r3_vrep_iff_hrep hN (by omega) (by omega) hw' hw0' hsum']

/-- **Source erratum witness (`w-spin-v5quantum.tex:609`)**: at `N = 6, d = 6` and
`w = ![1 / 2, 1 / 4, 1 / 8, 1 / 8]`, the literal typo expression `2 - 2*w 0 - w 1 - 2 - w 2`
from `2-2w_1-w-2-w_3` gives a negative coordinate and coordinate sum `≠ 6`, whereas
`singletV4_5 6 6 w` has nonnegative coordinates, sum `6`, and lies in both
`generatingVertices 6 0 6 4 w` and `spectralPolytopeVRep 6 0 6 4 w`. -/
theorem erratum_singletV4_5_typo_witness :
    let w : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 8, 1 / 8]
    let vTypo : Fin 6 → ℝ :=
      ![2, 2 - w 2, 2 * w 0 + w 1 + 2 * w 2, 2 - 2 * w 0 - w 1 - 2 - w 2, 0, 0]
    vTypo 3 < 0 ∧ (∑ i : Fin 6, vTypo i ≠ (6 : ℝ)) ∧
      (∀ i : Fin 6, 0 ≤ singletV4_5 6 6 w i) ∧
      (∑ i : Fin 6, singletV4_5 6 6 w i = (6 : ℝ)) ∧
      singletV4_5 6 6 w ∈ generatingVertices 6 0 6 4 w ∧
      singletV4_5 6 6 w ∈ spectralPolytopeVRep 6 0 6 4 w := by
  intro w vTypo
  have hgen : singletV4_5 6 6 w ∈ generatingVertices 6 0 6 4 w := by
    rw [generatingVertices_singlet_four ⟨3, rfl⟩ (by decide) (by decide) (by norm_num [w])]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
  refine ⟨?_, ?_, ?_, ?_, hgen, ?_⟩
  · norm_num [vTypo, w]
  · norm_num [Fin.sum_univ_six, vTypo, w]
  · intro i; fin_cases i <;> norm_num [singletV4_5_apply, w]
  · norm_num [Fin.sum_univ_six, singletV4_5_apply, w]
  · rw [spectralPolytopeVRep_def]; exact Convex.subset_permOrbitHull _ hgen

end SingletR4HRep

end Papers.arxiv_2412_01805
