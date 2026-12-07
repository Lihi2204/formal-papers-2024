module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01805.LineupPolytope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spin-Adapted Pauli Constraints and Minkowski Sum (`r = 1`)

Formalization of Section 4.1, Eqs. (35)–(39), and Figure 6 of
Liebert–Castillo–Labbé–Maciazek–Schilling (`arXiv:2412.01805v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Reusable prefix-sum and configuration helpers**: cardinality bounds for `Fin` intervals
   (`card_filter_Ico_eq`, `card_filter_lt_eq`, `card_filter_lt_le`), `prefixSum_nat_cast`,
   prefix-sum splitting and upper bounds for spin-valid configurations, and
   `orbitalConfig_le_iff_forall_prefixSum_occ_ge`.
2. **Spin-adapted Pauli polytope and Minkowski sum (`Sec. 4.1`, Eqs. (36)–(39))**:
   `spinPauliVertex`, `pauliBetaVertex`, `pauliAlphaVertex`, `SatisfiesSpinPauliConstraints`,
   `generatingVertices_one`, `spectralPolytopeVRep_one_eq_permOrbitHull`,
   `permOrbitHull_spinPauliVertex_eq_minkowski`, `permOrbitHull_spinPauliVertex_eq_set_add`,
   `mem_permOrbitHull_spinPauliVertex_iff_satisfiesSpinPauli`,
   `mem_spectralPolytopeVRep_one_iff_satisfiesSpinPauli`, and
   `satisfiesSpinPauli_of_mem_spectralPolytopeVRep`.
3. **Figure 6 witness (`fig6_minkowski_witness`)**: `N = 4, twoS = 2, d = 4` (`S = 1`)
   verification of the Minkowski vertices, a point inside `spectralPolytopeVRep 4 2 4 1 ![1]`,
   and strict refinement inside `[0, 2]^4`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 4.1
  and Figure 6.

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

namespace Papers.arxiv_2412_01805

open Finset Function
open scoped Pointwise

section Helpers

/-- Cardinality of the half-open `Fin d` interval `{i | a ≤ i.1 ∧ i.1 < b}` for `a ≤ b ≤ d`. -/
theorem card_filter_Ico_eq {d a b : ℕ} (hab : a ≤ b) (hb : b ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b).card = b - a := by
  let f : Fin (b - a) → Fin d := fun j ↦ ⟨a + j.1, by have := j.2; omega⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have hsub : (Finset.univ.filter fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b) =
      Finset.univ.map ⟨f, hf⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨j.1 - a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩,
      fun ⟨l, hl⟩ ↦ hl ▸ ⟨by dsimp [f]; omega, by dsimp [f]; have := l.2; omega⟩⟩
  rw [hsub, Finset.card_map, Finset.card_fin]

/-- Cardinality of `{i : Fin d | i.1 < m}` equals `m` when `m ≤ d`. -/
theorem card_filter_lt_eq {d m : ℕ} (hm : m ≤ d) :
    (Finset.univ.filter fun i : Fin d ↦ i.1 < m).card = m := by
  have hset : (Finset.univ.filter fun i : Fin d ↦ i.1 < m) =
      Finset.univ.filter fun i : Fin d ↦ 0 ≤ i.1 ∧ i.1 < m := by
    ext i
    simp
  calc (Finset.univ.filter fun i : Fin d ↦ i.1 < m).card
      = (Finset.univ.filter fun i : Fin d ↦ 0 ≤ i.1 ∧ i.1 < m).card := by rw [hset]
    _ = m - 0 := card_filter_Ico_eq (Nat.zero_le m) hm
    _ = m := Nat.sub_zero m

/-- Cardinality of `{i : Fin d | i.1 < m}` is at most `m`. -/
theorem card_filter_lt_le {d m : ℕ} :
    (Finset.univ.filter fun i : Fin d ↦ i.1 < m).card ≤ m := by
  calc (Finset.univ.filter fun i : Fin d ↦ i.1 < m).card
      ≤ (Finset.univ.filter fun i : Fin d ↦ i.1 < min m d).card :=
        Finset.card_le_card fun i hi ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_min (Finset.mem_filter.mp hi).2 i.2⟩
    _ = min m d := card_filter_lt_eq (min_le_right m d)
    _ ≤ m := min_le_left m d

/-- Upper bound for a sum over `F` using uniform bound `M` away from a distinguished `i₀ ∈ F`. -/
theorem sum_le_mul_card_sub_add {d : ℕ} (F : Finset (Fin d)) (f : Fin d → ℕ)
    (M : ℕ) (hM : ∀ j ∈ F, f j ≤ M) {i₀ : Fin d} (hi₀ : i₀ ∈ F) :
    ∑ j ∈ F, f j ≤ M * (F.card - 1) + f i₀ := by
  rw [← Finset.add_sum_erase F f hi₀]
  have h1 : ∑ j ∈ F.erase i₀, f j ≤ ∑ _j ∈ F.erase i₀, M :=
    Finset.sum_le_sum fun j hj ↦ hM j (Finset.mem_erase.mp hj).2
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hi₀, Nat.mul_comm] at h1
  omega

/-- Prefix sum of the indicator `fun i ↦ if i.1 < k then 1 else 0`. -/
theorem prefixSum_ite_lt_one {d m : ℕ} (k : ℕ) :
    TauCeti.prefixSum m (fun i : Fin d ↦ if i.1 < k then (1 : ℝ) else 0) =
      ((min m (min k d) : ℕ) : ℝ) := by
  let f : ℕ → ℝ := fun j ↦ if j < k then 1 else 0
  change TauCeti.prefixSum m (fun i : Fin d ↦ f i.1) = _
  rw [TauCeti.prefixSum_eq_sum_range m f,
    show ∑ i ∈ range (min m d), f i = ∑ _ ∈ (range (min m d)).filter (· < k), (1 : ℝ) from
      (Finset.sum_filter (· < k) (fun _ ↦ (1 : ℝ))).symm,
    show (range (min m d)).filter (· < k) = range (min m (min k d)) from by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Natural-number prefix sums commute with casting to `ℝ`. -/
theorem prefixSum_nat_cast {d : ℕ} (m : ℕ) (f : Fin d → ℕ) :
    TauCeti.prefixSum m (fun i ↦ (f i : ℝ)) = ((TauCeti.prefixSum m f : ℕ) : ℝ) := by
  have hl : TauCeti.prefixSum m (fun i ↦ (f i : ℝ)) =
      ∑ i : Fin d with i.1 < m, (f i : ℝ) :=
    TauCeti.prefixSum_def m (fun i ↦ (f i : ℝ))
  have hr : ((TauCeti.prefixSum m f : ℕ) : ℝ) =
      ((∑ i : Fin d with i.1 < m, f i : ℕ) : ℝ) := by
    rw [TauCeti.prefixSum_def]
  rw [hl, hr, Nat.cast_sum]

/-- Prefix sum of length `k.1 + 1` expressed as a sum over `Finset.Iic k`. -/
theorem prefixSum_eq_sum_Iic {d : ℕ} (k : Fin d) (f : Fin d → ℕ) :
    TauCeti.prefixSum (k.1 + 1) f = ∑ i ∈ Finset.Iic k, f i := by
  have hset : (Finset.univ.filter fun i : Fin d ↦ i.1 < k.1 + 1) = Finset.Iic k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    omega
  calc TauCeti.prefixSum (k.1 + 1) f
      = ∑ i : Fin d with i.1 < k.1 + 1, f i := TauCeti.prefixSum_def _ _
    _ = ∑ i ∈ Finset.Iic k, f i := by rw [hset]

/-- Poset order `c₁ ≤ c₂` in terms of all natural-number `TauCeti.prefixSum` bounds. -/
theorem orbitalConfig_le_iff_forall_prefixSum_occ_ge {N d : ℕ} {c₁ c₂ : OrbitalConfig N d} :
    c₁ ≤ c₂ ↔ ∀ m : ℕ, TauCeti.prefixSum m c₂.occ ≤ TauCeti.prefixSum m c₁.occ := by
  rw [orbitalConfig_le_iff_prefixSum_occ_ge]
  refine ⟨fun h m ↦ ?_, fun h k ↦ by simpa [prefixSum_eq_sum_Iic] using h (k.1 + 1)⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp
  · rcases lt_or_ge m (d + 1) with hmd | hdm
    · let k : Fin d := ⟨m - 1, by omega⟩
      have hk1 : k.1 + 1 = m := by dsimp [k]; omega
      simpa only [← hk1, prefixSum_eq_sum_Iic] using h k
    · rw [TauCeti.prefixSum_of_le (by omega), TauCeti.prefixSum_of_le (by omega),
        c₂.sum_occ, c₁.sum_occ]

/-- Split `TauCeti.prefixSum b f` at `a ≤ b` into `TauCeti.prefixSum a f` and the `Ico` sum. -/
theorem prefixSum_split_Ico {d : ℕ} {a b : ℕ} (hab : a ≤ b) (f : Fin d → ℕ) :
    TauCeti.prefixSum b f =
      TauCeti.prefixSum a f + ∑ i : Fin d with a ≤ i.1 ∧ i.1 < b, f i := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin d ↦ i.1 < a)
      (Finset.univ.filter fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : (Finset.univ.filter fun i : Fin d ↦ i.1 < a) ∪
      (Finset.univ.filter fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b) =
      Finset.univ.filter fun i : Fin d ↦ i.1 < b := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  calc TauCeti.prefixSum b f
      = ∑ i : Fin d with i.1 < b, f i := TauCeti.prefixSum_def _ _
    _ = ∑ i ∈ (Finset.univ.filter fun i : Fin d ↦ i.1 < a) ∪
          (Finset.univ.filter fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b), f i := by rw [hunion]
    _ = TauCeti.prefixSum a f + ∑ i : Fin d with a ≤ i.1 ∧ i.1 < b, f i := by
        rw [Finset.sum_union hdisj, TauCeti.prefixSum_def]

/-- Prefix sum of a single-coordinate indicator vector. -/
theorem prefixSum_single_indicator {d : ℕ} (m : ℕ) (a : Fin d) :
    TauCeti.prefixSum m (fun i : Fin d ↦ if i = a then (1 : ℝ) else 0) =
      if a.1 < m then 1 else 0 := by
  rw [TauCeti.prefixSum_def]
  by_cases ha : a.1 < m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), Finset.sum_eq_single a
      (fun i _ hi ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hi))
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    exact Finset.sum_eq_zero fun i hi ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (Finset.mem_filter.mp hi).2) ha

/-- Spin-valid configurations have at most `(N - twoS) / 2` doubly occupied orbitals. -/
theorem spinValid_card_occ_two_le {N twoS d : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) {c : OrbitalConfig N d} (hc : c.IsSpinValid twoS) :
    (Finset.univ.filter fun i : Fin d ↦ c.occ i = 2).card ≤ (N - twoS) / 2 := by
  have hdec := c.occ_decomposition; have h1 := hc.1; obtain ⟨k, hk⟩ := id heven; omega

/-- Every occupation prefix sum is bounded above by the particle number `N`. -/
theorem prefixSum_occ_le_N {N d : ℕ} (c : OrbitalConfig N d) (m : ℕ) :
    TauCeti.prefixSum m c.occ ≤ N := by
  have hdef : TauCeti.prefixSum m c.occ = ∑ i : Fin d with i.1 < m, c.occ i :=
    TauCeti.prefixSum_def m c.occ
  have hle : ∑ i : Fin d with i.1 < m, c.occ i ≤ ∑ i : Fin d, c.occ i :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hsum : ∑ i : Fin d, c.occ i = N := c.sum_occ
  calc TauCeti.prefixSum m c.occ
      = ∑ i : Fin d with i.1 < m, c.occ i := hdef
    _ ≤ ∑ i : Fin d, c.occ i := hle
    _ = N := hsum

/-- When the first `m` occupations already sum to `N`, all indices `i ≥ m` have `c.occ i = 0`. -/
theorem occ_tail_zero_of_prefixSum_eq_N {N d : ℕ} (c : OrbitalConfig N d) {m : ℕ}
    (hm : TauCeti.prefixSum m c.occ = N) {i : Fin d} (hi : m ≤ i.1) : c.occ i = 0 := by
  have hsp : ∑ j : Fin d, c.occ j =
      TauCeti.prefixSum m c.occ + ∑ j : Fin d with m ≤ j.1, c.occ j := by
    rw [TauCeti.prefixSum_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ j.1 < m) c.occ]
    refine congrArg (_ + ·) (Finset.sum_congr (by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]) fun _ _ ↦ rfl)
  have htail : ∑ j : Fin d with m ≤ j.1, c.occ j = 0 := by have := c.sum_occ; omega
  exact (Finset.sum_eq_zero_iff.mp htail) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- If the first `(N - twoS) / 2` orbitals are all doubly occupied, later ones have `occ ≤ 1`. -/
theorem occ_le_one_of_forall_lt_eq_two {N twoS d : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N - twoS) / 2 ≤ d) {c : OrbitalConfig N d}
    (hc : c.IsSpinValid twoS) (hlow : ∀ i : Fin d, i.1 < (N - twoS) / 2 → c.occ i = 2)
    {i : Fin d} (hi : (N - twoS) / 2 ≤ i.1) : c.occ i ≤ 1 := by
  by_contra hgt
  have hocc2 : c.occ i = 2 := by have := c.occ_le_two i; omega
  let S₂ := Finset.univ.filter fun j : Fin d ↦ c.occ j = 2
  have hnotmem : i ∉ Finset.univ.filter fun j : Fin d ↦ j.1 < (N - twoS) / 2 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsub : insert i (Finset.univ.filter fun j : Fin d ↦ j.1 < (N - twoS) / 2) ⊆ S₂ := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, S₂] at hj ⊢
    rcases hj with rfl | hjK <;> [exact hocc2; exact hlow j hjK]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem, card_filter_lt_eq hd] at hcard
  have hleK := spinValid_card_occ_two_le hle heven hc; dsimp only [S₂] at hcard; omega

/-- Prefix sum upper bound `2 * m` for vectors bounded coordinatewise by `2`. -/
theorem prefixSum_le_two_mul_of_le_two {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ i, x i ≤ 2) (m : ℕ) : TauCeti.prefixSum m x ≤ 2 * (m : ℝ) := by
  rw [TauCeti.prefixSum_def]
  have h1 : ∑ i : Fin d with i.1 < m, x i ≤ ∑ i : Fin d with i.1 < m, (2 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ hx i
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have hcr : ((Finset.univ.filter fun i : Fin d ↦ i.1 < m).card : ℝ) ≤ (m : ℝ) :=
    Nat.cast_le.mpr (card_filter_lt_le (d := d) (m := m))
  linarith

/-- Any prefix sum of a nonnegative vector is at most the total sum. -/
theorem prefixSum_le_sum_of_nonneg {d : ℕ} {x : Fin d → ℝ}
    (hx : ∀ i, 0 ≤ x i) (m : ℕ) :
    TauCeti.prefixSum m x ≤ ∑ i : Fin d, x i := by
  have hdef : TauCeti.prefixSum m x = ∑ i : Fin d with i.1 < m, x i :=
    TauCeti.prefixSum_def m x
  have hle : ∑ i : Fin d with i.1 < m, x i ≤ ∑ i : Fin d, x i :=
    Finset.sum_le_univ_sum_of_nonneg hx
  calc TauCeti.prefixSum m x
      = ∑ i : Fin d with i.1 < m, x i := hdef
    _ ≤ ∑ i : Fin d, x i := hle

/-- Exact prefix sum `2 * m` when `c.occ i = 2` for all `i < m ≤ d`. -/
theorem prefixSum_eq_two_mul_of_forall {N d m : ℕ} (c : OrbitalConfig N d) (hm : m ≤ d)
    (h : ∀ i : Fin d, i.1 < m → c.occ i = 2) :
    TauCeti.prefixSum m c.occ = 2 * m := by
  have hsum : ∑ i : Fin d with i.1 < m, c.occ i = ∑ i : Fin d with i.1 < m, 2 :=
    Finset.sum_congr rfl fun i hi ↦ h i (Finset.mem_filter.mp hi).2
  have hcard : (Finset.univ.filter fun i : Fin d ↦ i.1 < m).card = m := card_filter_lt_eq hm
  calc TauCeti.prefixSum m c.occ
      = ∑ i : Fin d with i.1 < m, c.occ i := TauCeti.prefixSum_def m c.occ
    _ = ∑ i : Fin d with i.1 < m, 2 := hsum
    _ = (Finset.univ.filter fun i : Fin d ↦ i.1 < m).card * 2 := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * m := by rw [hcard, Nat.mul_comm]

/-- Sum of `c.occ` over `[a, b)` equals `b - a` when `c.occ i = 1` on `[a, b)`. -/
theorem sum_Ico_eq_one_mul {N d a b : ℕ} (c : OrbitalConfig N d) (hab : a ≤ b) (hb : b ≤ d)
    (h : ∀ i : Fin d, a ≤ i.1 → i.1 < b → c.occ i = 1) :
    (∑ i : Fin d with a ≤ i.1 ∧ i.1 < b, c.occ i) = b - a := by
  have hsum : ∑ i : Fin d with a ≤ i.1 ∧ i.1 < b, c.occ i =
      ∑ i : Fin d with a ≤ i.1 ∧ i.1 < b, 1 :=
    Finset.sum_congr rfl fun i hi ↦
      h i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2
  calc (∑ i : Fin d with a ≤ i.1 ∧ i.1 < b, c.occ i)
      = ∑ i : Fin d with a ≤ i.1 ∧ i.1 < b, 1 := hsum
    _ = (Finset.univ.filter fun i : Fin d ↦ a ≤ i.1 ∧ i.1 < b).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ = b - a := card_filter_Ico_eq hab hb

/-- Prefix sum bound `2 * m - 1` when some orbital `i₀ < m` has occupation at most `1`. -/
theorem prefixSum_le_two_mul_sub_one_of_lt {N d m : ℕ} (c : OrbitalConfig N d) (hm : m ≤ d)
    {i₀ : Fin d} (hi₀m : i₀.1 < m) (hi₀1 : c.occ i₀ ≤ 1) :
    TauCeti.prefixSum m c.occ ≤ 2 * m - 1 := by
  let F := Finset.univ.filter fun j : Fin d ↦ j.1 < m
  have hi₀mem : i₀ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀m⟩
  have hle := sum_le_mul_card_sub_add F c.occ 2 (fun j _ ↦ c.occ_le_two j) hi₀mem
  have hcard : F.card = m := card_filter_lt_eq hm
  rw [TauCeti.prefixSum_def]
  change ∑ j ∈ F, c.occ j ≤ 2 * m - 1
  rw [hcard] at hle
  omega

/-- Interval sum bound `b - a - 1` when `c.occ ≤ 1` on `[a, b)` and vanishes at `i₀ ∈ [a, b)`. -/
theorem sum_Ico_le_sub_one_of_zero {N d a b : ℕ} (c : OrbitalConfig N d) (hab : a ≤ b)
    (hb : b ≤ d) (h1 : ∀ j : Fin d, a ≤ j.1 → j.1 < b → c.occ j ≤ 1)
    {i₀ : Fin d} (ha : a ≤ i₀.1) (hb0 : i₀.1 < b) (hi₀ : c.occ i₀ = 0) :
    (∑ j : Fin d with a ≤ j.1 ∧ j.1 < b, c.occ j) ≤ b - a - 1 := by
  let F := Finset.univ.filter fun j : Fin d ↦ a ≤ j.1 ∧ j.1 < b
  have hle := sum_le_mul_card_sub_add F c.occ 1
    (fun j hj ↦ h1 j (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hb0⟩)
  rw [card_filter_Ico_eq hab hb] at hle
  dsimp only [F] at hle
  omega

end Helpers

section SpinPauliSection

/-- The unique spin-adapted highest-weight generating vertex `v = (2,...,2, 1,...,1, 0,...,0)`
with `(N - twoS)/2` entries equal to `2` and `twoS` entries equal to `1` (`Eq. (35)`). -/
def spinPauliVertex (N twoS d : ℕ) : Fin d → ℝ :=
  fun i ↦ if i.1 < (N - twoS) / 2 then 2 else if i.1 < (N + twoS) / 2 then 1 else 0

/-- Definitional expansion of `spinPauliVertex`. -/
theorem spinPauliVertex_def (N twoS d : ℕ) :
    spinPauliVertex N twoS d =
      fun i ↦ if i.1 < (N - twoS) / 2 then 2 else if i.1 < (N + twoS) / 2 then 1 else 0 := by
  delta spinPauliVertex; rfl

/-- Coordinate evaluation of `spinPauliVertex`. -/
@[simp, grind =]
theorem spinPauliVertex_apply (N twoS d : ℕ) (i : Fin d) :
    spinPauliVertex N twoS d i =
      if i.1 < (N - twoS) / 2 then 2 else if i.1 < (N + twoS) / 2 then 1 else 0 := by
  rw [spinPauliVertex_def]

/-- The spin-`β` Pauli hypersimplex vertex `p⁽¹⁾ = (1,...,1, 0,...,0)` with `(N - twoS)/2` ones
(`Eq. (37)`). -/
def pauliBetaVertex (N twoS d : ℕ) : Fin d → ℝ :=
  fun i ↦ if i.1 < (N - twoS) / 2 then 1 else 0

/-- Definitional expansion of `pauliBetaVertex`. -/
theorem pauliBetaVertex_def (N twoS d : ℕ) :
    pauliBetaVertex N twoS d = fun i ↦ if i.1 < (N - twoS) / 2 then 1 else 0 := by
  delta pauliBetaVertex; rfl

/-- Coordinate evaluation of `pauliBetaVertex`. -/
@[simp, grind =]
theorem pauliBetaVertex_apply (N twoS d : ℕ) (i : Fin d) :
    pauliBetaVertex N twoS d i = if i.1 < (N - twoS) / 2 then 1 else 0 := by
  rw [pauliBetaVertex_def]

/-- The spin-`α` Pauli hypersimplex vertex `p⁽²⁾ = (1,...,1, 0,...,0)` with `(N + twoS)/2` ones
(`Eq. (37)`). -/
def pauliAlphaVertex (N twoS d : ℕ) : Fin d → ℝ :=
  fun i ↦ if i.1 < (N + twoS) / 2 then 1 else 0

/-- Definitional expansion of `pauliAlphaVertex`. -/
theorem pauliAlphaVertex_def (N twoS d : ℕ) :
    pauliAlphaVertex N twoS d = fun i ↦ if i.1 < (N + twoS) / 2 then 1 else 0 := by
  delta pauliAlphaVertex; rfl

/-- Coordinate evaluation of `pauliAlphaVertex`. -/
@[simp, grind =]
theorem pauliAlphaVertex_apply (N twoS d : ℕ) (i : Fin d) :
    pauliAlphaVertex N twoS d i = if i.1 < (N + twoS) / 2 then 1 else 0 := by
  rw [pauliAlphaVertex_def]

/-- `pauliBetaVertex` is antitone. -/
theorem pauliBetaVertex_antitone (N twoS d : ℕ) : Antitone (pauliBetaVertex N twoS d) := by
  intro i j hij
  simp only [pauliBetaVertex_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) h1) h2
  · exact zero_le_one
  · exact le_rfl

/-- `pauliAlphaVertex` is antitone. -/
theorem pauliAlphaVertex_antitone (N twoS d : ℕ) : Antitone (pauliAlphaVertex N twoS d) := by
  intro i j hij
  simp only [pauliAlphaVertex_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hij) h1) h2
  · exact zero_le_one
  · exact le_rfl

/-- `spinPauliVertex` decomposes as the pointwise sum `pauliBetaVertex + pauliAlphaVertex`. -/
theorem spinPauliVertex_eq_add {N twoS d : ℕ} (hle : twoS ≤ N) :
    spinPauliVertex N twoS d = pauliBetaVertex N twoS d + pauliAlphaVertex N twoS d := by
  ext i
  simp only [Pi.add_apply, spinPauliVertex_apply, pauliBetaVertex_apply, pauliAlphaVertex_apply]
  have hKJ : (N - twoS) / 2 ≤ (N + twoS) / 2 := Nat.div_le_div_right (by omega)
  split_ifs with h1 h2
  · norm_num
  · exact absurd (lt_of_lt_of_le h1 hKJ) h2
  · norm_num
  · norm_num

/-- `spinPauliVertex` is antitone. -/
theorem spinPauliVertex_antitone {N twoS d : ℕ} (hle : twoS ≤ N) :
    Antitone (spinPauliVertex N twoS d) := by
  rw [spinPauliVertex_eq_add hle]
  exact (pauliBetaVertex_antitone N twoS d).add (pauliAlphaVertex_antitone N twoS d)

/-- The highest-weight occupation vector equals `spinPauliVertex`. -/
theorem highestWeightConfig_occVec_eq (N twoS d : ℕ) (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    (highestWeightConfig N twoS d hle heven hd).occVec = spinPauliVertex N twoS d := by
  ext i
  simp only [OrbitalConfig.occVec_apply, highestWeightConfig_occ, spinPauliVertex_apply]
  split_ifs <;> norm_num

/-- Prefix sums of `spinPauliVertex N twoS d`. -/
theorem prefixSum_spinPauliVertex {N twoS d : ℕ} (hle : twoS ≤ N) (hd : (N + twoS) / 2 ≤ d)
    (m : ℕ) :
    TauCeti.prefixSum m (spinPauliVertex N twoS d) =
      ((min m ((N - twoS) / 2) + min m ((N + twoS) / 2) : ℕ) : ℝ) := by
  rw [spinPauliVertex_eq_add hle, TauCeti.prefixSum_add, pauliBetaVertex_def, pauliAlphaVertex_def]
  rw [prefixSum_ite_lt_one, prefixSum_ite_lt_one]
  have hKd : (N - twoS) / 2 ≤ d := (Nat.div_le_div_right (by omega)).trans hd
  rw [min_eq_left hKd, min_eq_left hd]
  push_cast
  rfl

/-- Coordinate sum of `spinPauliVertex N twoS d` equals `N`. -/
theorem spinPauliVertex_sum {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) :
    ∑ i : Fin d, spinPauliVertex N twoS d i = (N : ℝ) := by
  rw [← highestWeightConfig_occVec_eq N twoS d hle heven hd]
  exact OrbitalConfig.sum_occVec _

/-- The spin-adapted Pauli constraints (`Eq. (36)`) for `(N, twoS, d)` on the decreasing
rearrangement `λ↓ = TauCeti.decSort lam`. -/
def SatisfiesSpinPauliConstraints (N twoS d : ℕ) (lam : Fin d → ℝ) : Prop :=
  let x := TauCeti.decSort lam
  (∀ i : Fin d, 0 ≤ x i ∧ x i ≤ 2) ∧
    (∑ i : Fin d, x i = (N : ℝ)) ∧
    (∀ k : ℕ, (N - twoS) / 2 ≤ k → k ≤ (N + twoS) / 2 →
      (∑ i : Fin d with i.1 < k, x i) ≤ (((N - twoS) / 2 : ℕ) : ℝ) + (k : ℝ))

/-- Definitional expansion of `SatisfiesSpinPauliConstraints`. -/
theorem satisfiesSpinPauliConstraints_def (N twoS d : ℕ) (lam : Fin d → ℝ) :
    SatisfiesSpinPauliConstraints N twoS d lam ↔
      (∀ i : Fin d, 0 ≤ TauCeti.decSort lam i ∧ TauCeti.decSort lam i ≤ 2) ∧
        (∑ i : Fin d, TauCeti.decSort lam i = (N : ℝ)) ∧
        (∀ k : ℕ, (N - twoS) / 2 ≤ k → k ≤ (N + twoS) / 2 →
          TauCeti.prefixSum k (TauCeti.decSort lam) ≤ (((N - twoS) / 2 : ℕ) : ℝ) + (k : ℝ)) := by
  constructor
  · rintro ⟨hb, hs, hp⟩
    refine ⟨hb, hs, fun k hkK hkJ ↦ ?_⟩
    rw [TauCeti.prefixSum_def]
    exact hp k hkK hkJ
  · rintro ⟨hb, hs, hp⟩
    refine ⟨hb, hs, fun k hkK hkJ ↦ ?_⟩
    rw [← TauCeti.prefixSum_def]
    exact hp k hkK hkJ

/-- Total sum identity for vectors satisfying `SatisfiesSpinPauliConstraints`. -/
theorem SatisfiesSpinPauliConstraints.sum_eq {N twoS d : ℕ} {lam : Fin d → ℝ}
    (h : SatisfiesSpinPauliConstraints N twoS d lam) :
    ∑ i : Fin d, lam i = (N : ℝ) := by
  have hdec : ∑ i : Fin d, lam i = ∑ i : Fin d, TauCeti.decSort lam i :=
    (TauCeti.sum_decSort lam).symm
  have hN : ∑ i : Fin d, TauCeti.decSort lam i = (N : ℝ) :=
    ((satisfiesSpinPauliConstraints_def N twoS d lam).mp h).2.1
  calc ∑ i : Fin d, lam i
      = ∑ i : Fin d, TauCeti.decSort lam i := hdec
    _ = (N : ℝ) := hN

/-- For `r = 1`, `generatingVertices` is the singleton `{spinPauliVertex N twoS d}`. -/
theorem generatingVertices_one {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) :
    generatingVertices N twoS d 1 (![1]) = {spinPauliVertex N twoS d} := by
  let c₀ := highestWeightConfig N twoS d hle heven hd
  let s₀ : SpinConfigState N twoS d :=
    ⟨⟨c₀, highestWeightConfig_isSpinValid N twoS d hle heven hd⟩,
      ⟨0, by rw [spinMultiplicity_highestWeightConfig_eq_one]; exact Nat.one_pos⟩⟩
  have hvalid0 : IsValidLineup (fun _ : Fin 1 ↦ s₀) := by
    let η : Fin d → ℝ := fun i ↦ -(i.1 : ℝ)
    have hη_strict : StrictAnti η := fun i j hij ↦ by
      simp only [η, neg_lt_neg_iff]
      exact Nat.cast_lt.mpr hij
    rw [isValidLineup_def]
    refine ⟨η, ?_⟩
    rw [isEnforcedBy_def]
    refine ⟨fun a b _ ↦ Subsingleton.elim a b, hη_strict.antitone,
      fun a b hab _ ↦ absurd (Subsingleton.elim a b) hab.ne, fun a s _ hne ↦ ?_⟩
    have hlt : c₀ < s.1.1 :=
      lt_of_le_of_ne (highestWeightConfig_le hle heven hd s.1.2) hne.symm
    exact sum_occVec_mul_lt_of_lt_of_strictAnti hlt hη_strict
  ext v
  simp only [generatingVertices_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, rfl⟩
    have hl0 : (l 0).1.1 = c₀ := by
      by_contra hne
      have hlt : c₀ < (l 0).1.1 :=
        lt_of_le_of_ne (highestWeightConfig_le hle heven hd (l 0).1.2) (Ne.symm hne)
      obtain ⟨a, ha, _⟩ := hl.respects_le (s₁ := s₀) (s₂ := l 0) hlt rfl
      have : a = 0 := Subsingleton.elim a 0
      subst this
      exact ha.false
    ext i
    simp only [lineupVertex_apply, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul,
      ← highestWeightConfig_occVec_eq N twoS d hle heven hd]
    rw [hl0]
  · rintro rfl
    refine ⟨fun _ ↦ s₀, hvalid0, ?_⟩
    rw [← highestWeightConfig_occVec_eq N twoS d hle heven hd]
    ext i
    simp [lineupVertex_apply, s₀, c₀]

/-- For `r = 1`, `spectralPolytopeVRep N twoS d 1 (![1])` equals
`Convex.permOrbitHull d {spinPauliVertex N twoS d}`. -/
theorem spectralPolytopeVRep_one_eq_permOrbitHull {N twoS d : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) :
    spectralPolytopeVRep N twoS d 1 (![1]) =
      Convex.permOrbitHull d {spinPauliVertex N twoS d} := by
  rw [spectralPolytopeVRep_def, generatingVertices_one hle heven hd]

/-- **Minkowski sum characterization (`Eq. (39)`)**: the spin-adapted Pauli polytope equals the
Minkowski sum of the `N_β = (N - 2S)/2` and `N_α = (N + 2S)/2` Pauli hypersimplices. -/
theorem permOrbitHull_spinPauliVertex_eq_minkowski {N twoS d : ℕ} (hle : twoS ≤ N) :
    Convex.permOrbitHull d {spinPauliVertex N twoS d} =
      Convex.permOrbitHull d {pauliBetaVertex N twoS d} +
        Convex.permOrbitHull d {pauliAlphaVertex N twoS d} := by
  apply Set.Subset.antisymm
  · rw [Convex.permOrbitHull_singleton]
    refine convexHull_min ?_ ((Convex.convex_permOrbitHull d _).add
      (Convex.convex_permOrbitHull d _))
    rintro _ ⟨σ, rfl⟩
    refine ⟨pauliBetaVertex N twoS d ∘ σ, ?_, pauliAlphaVertex N twoS d ∘ σ, ?_, ?_⟩
    · exact Convex.comp_perm_mem_permOrbitHull (Convex.subset_permOrbitHull _ rfl) σ
    · exact Convex.comp_perm_mem_permOrbitHull (Convex.subset_permOrbitHull _ rfl) σ
    · ext i
      simp [spinPauliVertex_eq_add hle]
  · rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rw [Convex.mem_permOrbitHull_singleton_iff_majorizedBy] at hx₁ hx₂ ⊢
    rw [spinPauliVertex_eq_add hle]
    exact TauCeti.MajorizedBy.add_of_antitone (pauliBetaVertex_antitone N twoS d)
      (pauliAlphaVertex_antitone N twoS d) hx₁ hx₂

/-- Explicit elementwise Minkowski sum form of `Eq. (39)`:
`Σ_{N,S}(w₀) = { x₁ + x₂ | x₁ ∈ P^{(1)}_{N,S}, x₂ ∈ P^{(2)}_{N,S} }`. -/
theorem permOrbitHull_spinPauliVertex_eq_set_add {N twoS d : ℕ} (hle : twoS ≤ N) :
    Convex.permOrbitHull d {spinPauliVertex N twoS d} =
      { x | ∃ x₁ ∈ Convex.permOrbitHull d {pauliBetaVertex N twoS d},
            ∃ x₂ ∈ Convex.permOrbitHull d {pauliAlphaVertex N twoS d}, x = x₁ + x₂ } := by
  rw [permOrbitHull_spinPauliVertex_eq_minkowski hle]
  ext x
  simp only [Set.mem_add, Set.mem_ofPred_eq, eq_comm]

/-- **Spin-adapted Pauli V-rep = H-rep**: membership in `permOrbitHull d {spinPauliVertex}`
is equivalent to `SatisfiesSpinPauliConstraints`. -/
theorem mem_permOrbitHull_spinPauliVertex_iff_satisfiesSpinPauli {N twoS d : ℕ}
    (hle : twoS ≤ N) (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d)
    {lam : Fin d → ℝ} :
    lam ∈ Convex.permOrbitHull d {spinPauliVertex N twoS d} ↔
      SatisfiesSpinPauliConstraints N twoS d lam := by
  rw [Convex.mem_permOrbitHull_singleton_iff_majorizedBy,
    TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    satisfiesSpinPauliConstraints_def]
  have hv_anti := spinPauliVertex_antitone (d := d) hle
  have hv_sum := spinPauliVertex_sum (d := d) hle heven hd
  constructor
  · rintro ⟨hsub, hsum⟩
    have hmaj : TauCeti.MajorizedBy lam (spinPauliVertex N twoS d) :=
      TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq.mpr ⟨hsub, hsum⟩
    have hlam_bounds : ∀ i : Fin d, 0 ≤ TauCeti.decSort lam i ∧ TauCeti.decSort lam i ≤ 2 := by
      intro i
      obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort lam
      have hmaj' : TauCeti.MajorizedBy (TauCeti.decSort lam) (spinPauliVertex N twoS d) := by
        rw [hσ]
        exact hmaj.comp_perm_left σ
      refine ⟨hmaj'.weaklySupermajorizedBy.le_of_forall_le (fun j ↦ ?_) i,
        hmaj'.weaklySubmajorizedBy.le_of_forall_le (fun j ↦ ?_) i⟩
      · simp only [spinPauliVertex_apply]; split_ifs <;> norm_num
      · simp only [spinPauliVertex_apply]; split_ifs <;> norm_num
    refine ⟨hlam_bounds, by rw [TauCeti.sum_decSort, hsum, hv_sum], fun k hkK hkJ ↦ ?_⟩
    have hk := TauCeti.weaklySubmajorizedBy_def.mp hsub k
    rw [TauCeti.decSort_eq_self_of_antitone hv_anti, prefixSum_spinPauliVertex hle hd k] at hk
    have hminK : min k ((N - twoS) / 2) = (N - twoS) / 2 := min_eq_right hkK
    have hminJ : min k ((N + twoS) / 2) = k := min_eq_left hkJ
    rw [hminK, hminJ] at hk
    simpa only [Nat.cast_add] using hk
  · rintro ⟨hbounds, hsum_dec, hpauli⟩
    have hsum : ∑ i : Fin d, lam i = ∑ i : Fin d, spinPauliVertex N twoS d i := by
      rw [← TauCeti.sum_decSort lam, hsum_dec, hv_sum]
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun m ↦ ?_, hsum⟩
    rw [TauCeti.decSort_eq_self_of_antitone hv_anti, prefixSum_spinPauliVertex hle hd m]
    rcases lt_or_ge m ((N - twoS) / 2) with hmK | hmK
    · have hminK : min m ((N - twoS) / 2) = m := min_eq_left hmK.le
      have hminJ : min m ((N + twoS) / 2) = m := min_eq_left (by omega)
      rw [hminK, hminJ]
      have hle2 := prefixSum_le_two_mul_of_le_two (fun i ↦ (hbounds i).2) m
      push_cast
      linarith
    · rcases le_or_gt m ((N + twoS) / 2) with hmJ | hmJ
      · have hminK : min m ((N - twoS) / 2) = (N - twoS) / 2 := min_eq_right hmK
        have hminJ : min m ((N + twoS) / 2) = m := min_eq_left hmJ
        rw [hminK, hminJ]
        push_cast
        exact hpauli m hmK hmJ
      · have hminK : min m ((N - twoS) / 2) = (N - twoS) / 2 := min_eq_right hmK
        have hminJ : min m ((N + twoS) / 2) = (N + twoS) / 2 := min_eq_right hmJ.le
        rw [hminK, hminJ]
        obtain ⟨k, hk⟩ := id heven
        have hKN : ((N - twoS) / 2 + (N + twoS) / 2 : ℕ) = N := by omega
        rw [hKN, ← hsum_dec]
        exact prefixSum_le_sum_of_nonneg (fun i ↦ (hbounds i).1) m

/-- **Exact `r = 1` V-rep = H-rep**: `lam ∈ spectralPolytopeVRep N twoS d 1 (![1])` if and only if
`lam` satisfies the spin-adapted Pauli constraints (`Eq. (36)`). -/
theorem mem_spectralPolytopeVRep_one_iff_satisfiesSpinPauli {N twoS d : ℕ}
    (hle : twoS ≤ N) (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d)
    {lam : Fin d → ℝ} :
    lam ∈ spectralPolytopeVRep N twoS d 1 (![1]) ↔
      SatisfiesSpinPauliConstraints N twoS d lam := by
  rw [spectralPolytopeVRep_one_eq_permOrbitHull hle heven hd]
  exact mem_permOrbitHull_spinPauliVertex_iff_satisfiesSpinPauli hle heven hd

/-- Prefix sum of a lineup vertex expands as the `w`-weighted combination of state prefix sums. -/
theorem prefixSum_lineupVertex {N twoS d r : ℕ} (w : Fin r → ℝ)
    (l : Fin r → SpinConfigState N twoS d) (m : ℕ) :
    TauCeti.prefixSum m (lineupVertex w l) =
      ∑ J : Fin r, w J * TauCeti.prefixSum m (l J).1.1.occVec := by
  have hterm : ∀ i : Fin d, lineupVertex w l i = ∑ J : Fin r, w J * (l J).1.1.occVec i :=
    fun i ↦ lineupVertex_apply w l i
  calc TauCeti.prefixSum m (lineupVertex w l)
      = ∑ i : Fin d with i.1 < m, lineupVertex w l i := TauCeti.prefixSum_def _ _
    _ = ∑ i : Fin d with i.1 < m, ∑ J : Fin r, w J * (l J).1.1.occVec i :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ J : Fin r, ∑ i : Fin d with i.1 < m, w J * (l J).1.1.occVec i := Finset.sum_comm
    _ = ∑ J : Fin r, w J * TauCeti.prefixSum m (l J).1.1.occVec :=
        Finset.sum_congr rfl fun J _ ↦ by rw [← Finset.mul_sum, TauCeti.prefixSum_def]

/-- Every point in `spectralPolytopeVRep N twoS d r w` satisfies `SatisfiesSpinPauliConstraints`
for nonnegative antitone normalized weights `w`. -/
theorem satisfiesSpinPauli_of_mem_spectralPolytopeVRep {N twoS d r : ℕ}
    (hle : twoS ≤ N) (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d)
    {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J : Fin r, 0 ≤ w J)
    (hwsum : ∑ J : Fin r, w J = 1) {lam : Fin d → ℝ}
    (hlam : lam ∈ spectralPolytopeVRep N twoS d r w) :
    SatisfiesSpinPauliConstraints N twoS d lam := by
  rw [← mem_permOrbitHull_spinPauliVertex_iff_satisfiesSpinPauli hle heven hd,
    Convex.mem_permOrbitHull_singleton_iff_majorizedBy,
    Convex.majorizedBy_iff_forall_antitone_sum_mul_le]
  intro η hη
  rw [TauCeti.decSort_eq_self_of_antitone (spinPauliVertex_antitone hle)]
  obtain ⟨l, hl, hle_v⟩ :=
    (mem_spectralPolytopeVRep_iff_forall_validLineup_support hw hw0).mp hlam η hη
  have hmaj_v : TauCeti.MajorizedBy (lineupVertex w l) (spinPauliVertex N twoS d) := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun m ↦ ?_, ?_⟩
    · rw [TauCeti.decSort_eq_self_of_antitone (lineupVertex_antitone hw hw0 hl),
        TauCeti.decSort_eq_self_of_antitone (spinPauliVertex_antitone hle),
        prefixSum_lineupVertex]
      calc ∑ J : Fin r, w J * TauCeti.prefixSum m (l J).1.1.occVec
          ≤ ∑ J : Fin r, w J * TauCeti.prefixSum m (spinPauliVertex N twoS d) := by
            refine Finset.sum_le_sum fun J _ ↦ mul_le_mul_of_nonneg_left ?_ (hw0 J)
            have hc := orbitalConfig_le_iff_forall_prefixSum_occ_ge.mp
              (highestWeightConfig_le hle heven hd (l J).1.2) m
            have hcR : ((TauCeti.prefixSum m (l J).1.1.occ : ℕ) : ℝ) ≤
                ((TauCeti.prefixSum m
                  (highestWeightConfig N twoS d hle heven hd).occ : ℕ) : ℝ) :=
              Nat.cast_le.mpr hc
            simp only [← prefixSum_nat_cast] at hcR
            have hlJ : (fun i ↦ ((l J).1.1.occ i : ℝ)) = (l J).1.1.occVec :=
              funext fun i ↦ (OrbitalConfig.occVec_apply _ i).symm
            have hhw : (fun i ↦ ((highestWeightConfig N twoS d hle heven hd).occ i : ℝ)) =
                (highestWeightConfig N twoS d hle heven hd).occVec :=
              funext fun i ↦ (OrbitalConfig.occVec_apply _ i).symm
            rwa [hlJ, hhw, highestWeightConfig_occVec_eq] at hcR
        _ = TauCeti.prefixSum m (spinPauliVertex N twoS d) := by
            rw [← Finset.sum_mul, hwsum, one_mul]
    · calc ∑ i : Fin d, lineupVertex w l i
          = ∑ J : Fin r, w J * ∑ i : Fin d, (l J).1.1.occVec i := by
            simp only [lineupVertex_apply, Finset.mul_sum]; exact Finset.sum_comm
        _ = ∑ J : Fin r, w J * (N : ℝ) := by
            refine Finset.sum_congr rfl fun J _ ↦ by rw [(l J).1.1.sum_occVec]
        _ = (N : ℝ) := by rw [← Finset.sum_mul, hwsum, one_mul]
        _ = ∑ i : Fin d, spinPauliVertex N twoS d i := (spinPauliVertex_sum hle heven hd).symm
  have hmaj_le := Convex.majorizedBy_iff_forall_antitone_sum_mul_le.mp hmaj_v η hη
  rw [TauCeti.decSort_eq_self_of_antitone (lineupVertex_antitone hw hw0 hl),
    TauCeti.decSort_eq_self_of_antitone (spinPauliVertex_antitone hle)] at hmaj_le
  exact hle_v.trans hmaj_le

/-- Concrete Figure 6 (`N = 4, twoS = 2, d = 4`) witness: exact Minkowski vertices, an
explicit point in `spectralPolytopeVRep 4 2 4 1 (![1])`, and strict refinement of `[0, 2]^4`. -/
theorem fig6_minkowski_witness :
    pauliBetaVertex 4 2 4 = ![(1 : ℝ), 0, 0, 0] ∧
      pauliAlphaVertex 4 2 4 = ![(1 : ℝ), 1, 1, 0] ∧
      spinPauliVertex 4 2 4 = ![(2 : ℝ), 1, 1, 0] ∧
      (![(3 : ℝ) / 2, 3 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) ∈
        spectralPolytopeVRep 4 2 4 1 (![1]) ∧
      (![(2 : ℝ), 2, 0, 0] : Fin 4 → ℝ) ∉ spectralPolytopeVRep 4 2 4 1 (![1]) := by
  have hx_anti : Antitone (![(3 : ℝ) / 2, 3 / 2, 1 / 2, 1 / 2] : Fin 4 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num)
  have hy_anti : Antitone (![(2 : ℝ), 2, 0, 0] : Fin 4 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; norm_num)
  refine ⟨by ext i; fin_cases i <;> norm_num [pauliBetaVertex_apply],
    by ext i; fin_cases i <;> norm_num [pauliAlphaVertex_apply],
    by ext i; fin_cases i <;> norm_num [spinPauliVertex_apply], ?_, ?_⟩
  · rw [mem_spectralPolytopeVRep_one_iff_satisfiesSpinPauli (by decide) ⟨1, rfl⟩ (by decide),
      satisfiesSpinPauliConstraints_def, TauCeti.decSort_eq_self_of_antitone hx_anti]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_four], ?_⟩
    intro k hk1 hk3
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;>
      · simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four]
        norm_num
  · rw [mem_spectralPolytopeVRep_one_iff_satisfiesSpinPauli (by decide) ⟨1, rfl⟩ (by decide),
      satisfiesSpinPauliConstraints_def, TauCeti.decSort_eq_self_of_antitone hy_anti]
    intro h
    have h2 := h.2.2 2 (by decide) (by decide)
    simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four] at h2
    norm_num at h2

end SpinPauliSection

end Papers.arxiv_2412_01805
