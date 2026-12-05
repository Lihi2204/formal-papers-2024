module

public import Papers.arxiv_2406_10825.Engines

import PaperLib.InformationTheory.Coding.BinaryHamming
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Codimension-1/2 Subcodes and Punctured Griesmer Codes (`arXiv:2406.10825`, §§7–8)

Formalizes Sections 7–8 of Hao Chen, *Griesmer and Optimal Linear Codes from the Affine
Solomon-Stiffler Construction* (`main.tex`, lines 519–584):
distance-optimal codimension-1 and codimension-2 subcodes of binary and `q`-ary Griesmer codes,
Solomon-Stiffler subcode corollaries, punctured Griesmer codes, and errata disproofs/repairs.

## Main declarations

* Sec. 7: `Papers.arxiv_2406_10825.theorem_nine`,
  `Papers.arxiv_2406_10825.line_526_binary_ss_subcode`,
  `Papers.arxiv_2406_10825.corollary_eight`,
  `Papers.arxiv_2406_10825.corollary_eight_realization`,
  `Papers.arxiv_2406_10825.theorem_ten_counterexample`,
  `Papers.arxiv_2406_10825.corollary_nine_counterexample`,
  `Papers.arxiv_2406_10825.theorem_eleven_part2_counterexample`,
  `Papers.arxiv_2406_10825.theorem_ten_repaired`,
  `Papers.arxiv_2406_10825.corollary_nine_repaired`,
  `Papers.arxiv_2406_10825.corollary_nine_witness_16_5_8`,
  `Papers.arxiv_2406_10825.theorem_eleven_part1`,
  `Papers.arxiv_2406_10825.theorem_eleven_part2_repaired`.
* Sec. 8: `Papers.arxiv_2406_10825.theorem_twelve_part1`,
  `Papers.arxiv_2406_10825.theorem_twelve_part2_counterexample`,
  `Papers.arxiv_2406_10825.theorem_twelve_part2_optimal_of_griesmer`,
  `Papers.arxiv_2406_10825.theorem_twelve_part2_repaired`,
  `Papers.arxiv_2406_10825.corollary_ten_repaired`,
  `Papers.arxiv_2406_10825.corollary_ten_counterexample`,
  `Papers.arxiv_2406_10825.corollary_ten_d_one_counterexample`,
  `Papers.arxiv_2406_10825.punctured_griesmer_witnesses`.

## Source correspondence

* `main.tex` (Sections 7–8, lines 519–584):
  `main.tex:523–556` (Theorems 9–11 and Corollaries 8–9), and `565–583` (Theorem 12 and
  Corollary 10).

## Formalization Notes

* **Theorem 10, Corollary 9, Theorem 11(2) (`main.tex:539–556`)**: fail at `k = 4` (`[8, 4, 4]_2`
  subcodes are `[8, 2, 4]_2` whereas `[8, 2, 5]_2` exists); Corollary 9 also misprints `k - 1`
  for subcode dimension `k - 2`; repaired with `5 ≤ k`.
* **Theorem 12(2) and Corollary 10 (`main.tex:570–583`)**: Theorem 12(2) requires `1 ≤ d' % q`
  (disproved at `[10, 3, 5]_2 → [9, 3, 4]_2`, defect `2`); Corollary 10 misprints length `n` for
  `n - 1` and defect `1` for `≥ 2`, and requires `2 ≤ d_C` to preserve dimension `k`.
-/

public section

open Finset Function TauCeti CodingTheory

namespace Papers.arxiv_2406_10825

section FiniteFieldFacts

local instance instFactPrimeThreeSubcodes : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma qarySimplexLength_two (k : ℕ) : qarySimplexLength 2 k = 2 ^ k - 1 := by
  have := sub_one_mul_qarySimplexLength_add_one (by decide : 1 ≤ 2) k; omega

private lemma qarySimplexLength_three (k : ℕ) : qarySimplexLength 3 k = (3 ^ k - 1) / 2 := by
  have := sub_one_mul_qarySimplexLength_add_one (by decide : 1 ≤ 3) k; omega

/-! ### Section 7: Codimension-1 and codimension-2 subcodes of Griesmer codes -/

private lemma exists_subcode_finrank_eq_local {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin n)) {m : ℕ} (hm : m ≤ Module.finrank F C) :
    ∃ D : LinearCode F (Fin n), D ≤ C ∧ Module.finrank F D = m := by
  let b := Module.finBasis F C
  refine ⟨(Submodule.span F (Set.range (b ∘ Fin.castLE hm))).map C.subtype,
    Submodule.map_subtype_le C _, ?_⟩
  rw [Submodule.finrank_map_subtype_eq,
    finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective hm)), Fintype.card_fin]

private lemma hammingMinDist_eq_of_griesmer {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k d : ℕ} (hk : 1 ≤ k) (C : LinearCode F (Fin n)) (hdim : Module.finrank F C = k)
    (hdist : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c)
    (hg : n = griesmerBound (Fintype.card F) k d) :
    (C : Set (Fin n → F)).hammingMinDist = d := by
  have h1 : d ≤ (C : Set (Fin n → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm (fun hbot ↦ by
      have : C = ⊥ := Submodule.toAddSubgroup_injective hbot
      rw [this, finrank_bot] at hdim; omega)]
    exact hdist
  by_contra hne; exact not_hasLinearCodeParams_of_lt_griesmerBound hk
    (hg ▸ griesmerBound_lt_griesmerBound_succ (Fintype.card F) hk d) (hasLinearCodeParams_iff.mpr
      ⟨C, hdim, fun c hc hc0 ↦ by
        have := Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0; omega⟩)

private lemma sum_pow_two_sub_lt {h m : ℕ} {f : Fin h → ℕ} (hf : StrictMono f)
    (hfm : ∀ i : Fin h, f i < m) : ∑ i : Fin h, 2 ^ (f i) < 2 ^ m := by
  have hsum_rng : ∀ n : ℕ, ∑ j ∈ Finset.range n, 2 ^ j = 2 ^ n - 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]; have := Nat.one_le_pow n 2 (by decide); omega
  calc ∑ i : Fin h, 2 ^ (f i) = ∑ y ∈ (Finset.univ : Finset (Fin h)).image f, 2 ^ y :=
        (Finset.sum_image fun _ _ _ _ h ↦ hf.injective h).symm
    _ ≤ ∑ y ∈ Finset.range m, 2 ^ y := Finset.sum_le_sum_of_subset fun y hy ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact Finset.mem_range.mpr (hfm i)
    _ = 2 ^ m - 1 := hsum_rng m
    _ < 2 ^ m := Nat.sub_lt (Nat.pow_pos (by decide)) one_pos

private lemma ceilDiv_eq_one_of_le {a m : ℕ} (ha : 1 ≤ a) (hm : a ≤ m) : (a + m - 1) / m = 1 :=
  le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
    (Nat.div_pos (by omega) (by omega))

private lemma subcode_hammingMinDist_eq_of_isOptimal {F : Type*} [Field F] [DecidableEq F]
    {n m d : ℕ} (hm : 1 ≤ m) {C D : LinearCode F (Fin n)} (hDC : D ≤ C)
    (hDdim : Module.finrank F D = m) (hCmin : (C : Set (Fin n → F)).hammingMinDist = d)
    (hopt : IsOptimalCodeParams F n m d) : (D : Set (Fin n → F)).hammingMinDist = d := by
  have h1 : d ≤ (D : Set (Fin n → F)).hammingMinDist := by
    rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm (fun h ↦ by
      have : D = ⊥ := Submodule.toAddSubgroup_injective h; rw [this, finrank_bot] at hDdim; omega)]
    exact fun x hx hx0 ↦ hCmin ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem (hDC hx) hx0
  by_contra hne; exact (isOptimalCodeParams_iff.mp hopt).2 (hasLinearCodeParams_iff.mpr ⟨D, hDdim,
    fun x hx hx0 ↦ by have := Set.hammingMinDist_le_hammingNorm D.zero_mem hx hx0; omega⟩)

/-- Dimension `k - 1` subcodes of `[n, k, q * d]_q` (`3 ≤ k`, `1 ≤ d ≤ q ^ (k - 2)`) are
distance-optimal with defect `1`. -/
theorem theorem_eleven_part1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k d : ℕ}
    (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hdu : d ≤ Fintype.card F ^ (k - 2)) (C : LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hmin : (C : Set (Fin n → F)).hammingMinDist = Fintype.card F * d)
    (hgriesmer : n = griesmerBound (Fintype.card F) k (Fintype.card F * d)) :
    ∀ D : LinearCode F (Fin n), D ≤ C → Module.finrank F D = k - 1 →
      (D : Set (Fin n → F)).hammingMinDist = Fintype.card F * d ∧
      IsOptimalCodeParams F n (k - 1) (Fintype.card F * d) ∧
      griesmerDefect (Fintype.card F) (k - 1) (Fintype.card F * d) n = 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hlast : (Fintype.card F * d + Fintype.card F ^ (k - 1) - 1) / Fintype.card F ^ (k - 1) =
      1 := ceilDiv_eq_one_of_le (Nat.mul_pos (by omega) hd1)
    (by rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']; exact Nat.mul_le_mul_left _ hdu)
  have hgr_eq : griesmerBound (Fintype.card F) k (Fintype.card F * d) =
      griesmerBound (Fintype.card F) (k - 1) (Fintype.card F * d) + 1 := by
    conv_lhs => rw [griesmerBound_def, show k = (k - 1) + 1 by omega, Finset.sum_range_succ,
      ← griesmerBound_def, hlast]
  intro D hDC hDdim; have hopt : IsOptimalCodeParams F n (k - 1) (Fintype.card F * d) :=
    isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd (by decide : 1 ≤ 2) (by omega : 2 ≤ k - 1)
      ⟨d, by simp⟩ (hasLinearCodeParams_iff.mpr ⟨D, hDdim, fun x hx hx0 ↦
        hmin ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem (hDC hx) hx0⟩)
      (by rw [griesmerDefect_def, hgriesmer, hgr_eq]; omega)
  exact ⟨subcode_hammingMinDist_eq_of_isOptimal (by omega) hDC hDdim hmin hopt, hopt,
    by rw [griesmerDefect_def, hgriesmer, hgr_eq]; omega⟩

/-- Repaired to `5 ≤ k`: `(k - 2)`-dim subcodes of `[n, k, q ^ 2 * d]_q` (`1 ≤ d ≤ q ^ (k - 4)`)
are distance-optimal with Griesmer defect `2`. -/
theorem theorem_eleven_part2_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k d : ℕ} (hk : 5 ≤ k) (hd1 : 1 ≤ d) (hdu : d ≤ Fintype.card F ^ (k - 4))
    (C : LinearCode F (Fin n)) (hdim : Module.finrank F C = k)
    (hmin : (C : Set (Fin n → F)).hammingMinDist = Fintype.card F ^ 2 * d)
    (hgriesmer : n = griesmerBound (Fintype.card F) k (Fintype.card F ^ 2 * d)) :
    ∀ D : LinearCode F (Fin n), D ≤ C → Module.finrank F D = k - 2 →
      (D : Set (Fin n → F)).hammingMinDist = Fintype.card F ^ 2 * d ∧
      IsOptimalCodeParams F n (k - 2) (Fintype.card F ^ 2 * d) ∧
      griesmerDefect (Fintype.card F) (k - 2) (Fintype.card F ^ 2 * d) n = 2 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hmul2 : Fintype.card F ^ 2 * d ≤ Fintype.card F ^ (k - 2) := by
    rw [show k - 2 = 2 + (k - 4) by omega, pow_add]; exact Nat.mul_le_mul_left _ hdu
  have hmul1 : Fintype.card F ^ 2 * d ≤ Fintype.card F ^ (k - 1) :=
    hmul2.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hpos2 : 1 ≤ Fintype.card F ^ 2 * d := Nat.mul_pos (Nat.pow_pos (by omega)) hd1
  have hterm2 := ceilDiv_eq_one_of_le hpos2 hmul2; have hterm1 := ceilDiv_eq_one_of_le hpos2 hmul1
  have hgr_eq : griesmerBound (Fintype.card F) k (Fintype.card F ^ 2 * d) =
      griesmerBound (Fintype.card F) (k - 2) (Fintype.card F ^ 2 * d) + 2 := by
    conv_lhs => rw [griesmerBound_def, show k = (k - 1) + 1 by omega, Finset.sum_range_succ,
      show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ, ← griesmerBound_def, hterm2,
      show k - 2 + 1 = k - 1 by omega, hterm1]
  intro D hDC hDdim; have hopt : IsOptimalCodeParams F n (k - 2) (Fintype.card F ^ 2 * d) :=
    isOptimalCodeParams_of_griesmerDefect_lt_of_pow_dvd (by decide : 1 ≤ 3) (by omega : 3 ≤ k - 2)
      ⟨d, by simp⟩ (hasLinearCodeParams_iff.mpr ⟨D, hDdim, fun x hx hx0 ↦
        hmin ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem (hDC hx) hx0⟩)
      (by rw [griesmerDefect_def, hgriesmer, hgr_eq]; omega)
  exact ⟨subcode_hammingMinDist_eq_of_isOptimal (by omega) hDC hDdim hmin hopt, hopt,
    by rw [griesmerDefect_def, hgriesmer, hgr_eq]; omega⟩

/-- Dimension `k - 1` subcodes of `[n, k, 2 * d]_2` (`3 ≤ k`, `1 ≤ d ≤ 2 ^ (k - 2)`) are
distance-optimal with defect `1`. -/
theorem theorem_nine {n k d : ℕ} (hk : 3 ≤ k) (hd1 : 1 ≤ d) (hdu : d ≤ 2 ^ (k - 2))
    (C : LinearCode (ZMod 2) (Fin n)) (hdim : Module.finrank (ZMod 2) C = k)
    (hmin : (C : Set (Fin n → ZMod 2)).hammingMinDist = 2 * d)
    (hgriesmer : n = griesmerBound 2 k (2 * d)) :
    ∀ D : LinearCode (ZMod 2) (Fin n), D ≤ C → Module.finrank (ZMod 2) D = k - 1 →
      (D : Set (Fin n → ZMod 2)).hammingMinDist = 2 * d ∧
      IsOptimalCodeParams (ZMod 2) n (k - 1) (2 * d) ∧
      griesmerDefect 2 (k - 1) (2 * d) n = 1 := by
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  exact by simpa only [hq2] using
    theorem_eleven_part1 hk hd1 (by rwa [hq2]) C hdim (by rwa [hq2]) (by rwa [hq2])

private lemma binary_ss_griesmer_eq {k h : ℕ} (hk : 2 ≤ k) {u : Fin h → ℕ}
    (hstrict : StrictMono u) (hu_lo : ∀ i, 1 ≤ u i) (hu_hi : ∀ i, u i < k) :
    2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1) =
      griesmerBound 2 k (2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1)) := by
  have hpow_sum : ∑ i : Fin h, 2 ^ (u i - 1) < 2 ^ (k - 1) := sum_pow_two_sub_lt
    (fun i j hij ↦ by have := hstrict hij; have := hu_lo i; omega)
    (fun i ↦ by have := hu_hi i; omega)
  have hdef0 := griesmerDefect_ss_eq_zero_of_strictMono (q := 2) (e := 1) (k := k) (h := h)
    (by decide) (by omega) (by decide) hstrict hu_lo (fun i ↦ (hu_hi i).le) hpow_sum.le
  have hadd := griesmerDefect_ss_add (q := 2) (e := 1) (h := h) (by decide) (by omega)
    hu_lo (fun i ↦ (hu_hi i).le) hpow_sum.le
  simp only [one_mul, qarySimplexLength_two] at hdef0 hadd; rw [griesmerDefect_def] at hdef0; omega

/-- Every `(k - 1)`-dim subcode of a binary Solomon–Stiffler Griesmer code (`3 ≤ k`, `2 ≤ u_0 < ...
< u_{h-1} < k`) is distance-optimal with Griesmer defect `1`. -/
theorem corollary_eight {k h : ℕ} (hk : 3 ≤ k) {u : Fin h → ℕ} (hstrict : StrictMono u)
    (hu : ∀ i : Fin h, 2 ≤ u i ∧ u i < k)
    (C : LinearCode (ZMod 2) (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1))))
    (hdim : Module.finrank (ZMod 2) C = k)
    (hmin : (C : Set (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) → ZMod 2)).hammingMinDist =
      2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1)) :
    ∀ D : LinearCode (ZMod 2) (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1))),
      D ≤ C → Module.finrank (ZMod 2) D = k - 1 →
      (D : Set (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) → ZMod 2)).hammingMinDist =
        2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1) ∧
      IsOptimalCodeParams (ZMod 2) (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) (k - 1)
        (2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1)) ∧
      griesmerDefect 2 (k - 1) (2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1))
        (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) = 1 := by
  have hgriesmer := binary_ss_griesmer_eq (by omega) hstrict
    (fun i ↦ by have := (hu i).1; omega) (fun i ↦ (hu i).2)
  let d' := 2 ^ (k - 2) - ∑ i : Fin h, 2 ^ (u i - 2)
  have hpow2 : ∑ i : Fin h, 2 ^ (u i - 2) < 2 ^ (k - 2) := sum_pow_two_sub_lt
    (fun i j hij ↦ by have := hstrict hij; have := (hu i).1; omega)
    (fun i ↦ by have := (hu i).2; omega)
  have hd_eq : 2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1) = 2 * d' := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ', show ∑ i : Fin h, 2 ^ (u i - 1) =
        2 * ∑ i : Fin h, 2 ^ (u i - 2) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        have := (hu i).1; rw [show u i - 1 = (u i - 2) + 1 by omega, pow_succ'],
      ← Nat.mul_sub_left_distrib]
  rw [hd_eq] at hmin hgriesmer ⊢
  exact theorem_nine hk (by omega) (Nat.sub_le _ _) C hdim hmin hgriesmer

/-- Realizes a binary Solomon–Stiffler Griesmer code (`∑ i, u i ≤ k`, `2 ≤ u i < k`) with a `(k -
1)`-dimensional subcode. -/
theorem corollary_eight_realization {k h : ℕ} (hk : 3 ≤ k) (hh : 1 ≤ h) {u : Fin h → ℕ}
    (hstrict : StrictMono u) (hu : ∀ i : Fin h, 2 ≤ u i ∧ u i < k)
    (hsum : ∑ i : Fin h, u i ≤ k) :
    ∃ C : LinearCode (ZMod 2) (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1))),
      Module.finrank (ZMod 2) C = k ∧
      (C : Set (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) → ZMod 2)).hammingMinDist =
        2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1) ∧
      (∃ D : LinearCode (ZMod 2) (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1))),
        D ≤ C ∧ Module.finrank (ZMod 2) D = k - 1) := by
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := ZMod 2) hsum
  have hcond2 : ∑ i : Fin h, (Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) (S i) - 1) <
      Fintype.card (ZMod 2) ^ k - Fintype.card (ZMod 2) ^ (k - 1) := by
    rw [hq2]; simp_rw [hSdim]; rw [show 2 ^ k - 2 ^ (k - 1) = 2 ^ (k - 1) by
      have : 2 ^ k = 2 * 2 ^ (k - 1) := (by rw [← pow_succ', Nat.sub_add_cancel (by omega)]); omega]
    rcases eq_or_lt_of_le hh with rfl | hh2
    · rw [Fin.sum_univ_one]
      have : 2 ^ u 0 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by have := (hu 0).2; omega)
      have : 1 ≤ 2 ^ u 0 := Nat.one_le_pow _ _ (by decide); omega
    · refine (sum_le_sum fun i _ ↦ Nat.sub_le _ _).trans_lt (sum_pow_two_sub_lt hstrict fun i ↦ ?_)
      let i_other : Fin h := if i.1 = 0 then ⟨1, hh2⟩ else ⟨0, by omega⟩
      have hne : i ≠ i_other := fun heq ↦ by
        by_cases hi0 : i.1 = 0 <;> simp [i_other, Fin.ext_iff, hi0] at heq
      have := add_sum_erase (univ : Finset (Fin h)) u (mem_univ i)
      have := single_le_sum (f := u) (fun _ _ ↦ Nat.zero_le _)
        (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)
      have := (hu i_other).1; omega
  obtain ⟨hcard, hfinrank, hdist_ge, -, -⟩ := subspaceComplementCode_params (by omega : 1 ≤ k)
    hiSup.pairwiseDisjoint (fun i ↦ by rw [hSdim i]; have := (hu i).1; omega) hcond2
  let e : Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) ≃ SubspaceComplementCoord S :=
    (Fintype.equivFinOfCardEq (by rw [hcard, hq2]; simp_rw [hSdim])).symm
  let C := reindex (subspaceComplementCode S) e
  have hCdim : Module.finrank (ZMod 2) C = k := by rw [finrank_reindex, hfinrank]
  have hgriesmer := binary_ss_griesmer_eq (by omega) hstrict
    (fun i ↦ by have := (hu i).1; omega) (fun i ↦ (hu i).2)
  exact ⟨C, hCdim, hammingMinDist_eq_of_griesmer (by omega) C hCdim (fun c hc hc0 ↦ by
    obtain ⟨x, hx, hxe⟩ := mem_reindex.mp hc; have hceq : c = x ∘ e := funext fun j ↦ (hxe j).symm
    have h1 := hdist_ge x hx (fun h0 ↦ hc0 (by rw [hceq, h0]; rfl))
    rw [hq2] at h1; simp_rw [hSdim] at h1; simpa [hceq, Equiv.hammingNorm_comp] using h1)
    (by rwa [hq2]), exists_subcode_finrank_eq_local C (by omega)⟩

/-- Binary Solomon–Stiffler Griesmer `[2 ^ k - 2 ^ u, k, 2 ^ (k - 1) - 2 ^ (u - 1)]` code (`3 ≤ u <
k`), whose `(k - 1)`-dim subcodes are distance-optimal with defect `1`. -/
theorem line_526_binary_ss_subcode {u k : ℕ} (hu : 3 ≤ u) (huk : u < k) :
    ∃ C : LinearCode (ZMod 2) (Fin (2 ^ k - 2 ^ u)), Module.finrank (ZMod 2) C = k ∧
      (C : Set (Fin (2 ^ k - 2 ^ u) → ZMod 2)).hammingMinDist = 2 ^ (k - 1) - 2 ^ (u - 1) ∧
      2 ^ k - 2 ^ u = griesmerBound 2 k (2 ^ (k - 1) - 2 ^ (u - 1)) ∧
      (∃ D : LinearCode (ZMod 2) (Fin (2 ^ k - 2 ^ u)), D ≤ C ∧ Module.finrank (ZMod 2) D = k - 1) ∧
      (∀ D : LinearCode (ZMod 2) (Fin (2 ^ k - 2 ^ u)),
        D ≤ C → Module.finrank (ZMod 2) D = k - 1 →
        (D : Set (Fin (2 ^ k - 2 ^ u) → ZMod 2)).hammingMinDist = 2 ^ (k - 1) - 2 ^ (u - 1) ∧
        IsOptimalCodeParams (ZMod 2) (2 ^ k - 2 ^ u) (k - 1) (2 ^ (k - 1) - 2 ^ (u - 1)) ∧
        griesmerDefect 2 (k - 1) (2 ^ (k - 1) - 2 ^ (u - 1)) (2 ^ k - 2 ^ u) = 1) := by
  let uf : Fin 1 → ℕ := fun _ ↦ u
  have hsm : StrictMono uf := fun i j hij ↦ by fin_cases i; fin_cases j; omega
  obtain ⟨C₀, hdim₀, hmin₀, _⟩ := corollary_eight_realization (k := k) (h := 1) (by omega)
    (by decide) hsm (fun _ ↦ by dsimp [uf]; exact ⟨by omega, huk⟩)
    (by dsimp [uf]; simp only [Fin.sum_univ_one]; omega)
  have hlen_eq : 2 ^ k - 1 - ∑ i : Fin 1, (2 ^ (uf i) - 1) = 2 ^ k - 2 ^ u := by
    have := Nat.one_le_pow u 2 (by decide); have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) huk.le
    dsimp [uf]; simp only [Fin.sum_univ_one]; omega
  have hd_eq : 2 ^ (k - 1) - ∑ i : Fin 1, 2 ^ (uf i - 1) = 2 ^ (k - 1) - 2 ^ (u - 1) := by
    dsimp [uf]; simp only [Fin.sum_univ_one]
  let C := reindex C₀ (finCongr hlen_eq.symm)
  have hCdim : Module.finrank (ZMod 2) C = k := by rw [finrank_reindex, hdim₀]
  have hCmin : (C : Set (Fin (2 ^ k - 2 ^ u) → ZMod 2)).hammingMinDist =
      2 ^ (k - 1) - 2 ^ (u - 1) := by rw [hammingMinDist_reindex, hmin₀, hd_eq]
  have hgriesmer := binary_ss_griesmer_eq (k := k) (by omega) hsm
    (fun _ ↦ by dsimp [uf]; omega) (fun _ ↦ huk)
  rw [hlen_eq, hd_eq] at hgriesmer; let d' := 2 ^ (k - 2) - 2 ^ (u - 2)
  have hd_mul : 2 ^ (k - 1) - 2 ^ (u - 1) = 2 * d' := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ', show u - 1 = (u - 2) + 1 by omega,
      pow_succ', ← Nat.mul_sub_left_distrib]
  have hd1 : 1 ≤ d' := by
    have : 2 ^ (u - 2) < 2 ^ (k - 2) := Nat.pow_lt_pow_right (by decide) (by omega); omega
  refine ⟨C, hCdim, hCmin, hgriesmer, exists_subcode_finrank_eq_local C (by rw [hCdim]; omega), ?_⟩
  rw [hd_mul] at hCmin hgriesmer ⊢
  exact theorem_nine (by omega) hd1 (Nat.sub_le _ _) C hCdim hCmin hgriesmer

/-- Disproof of codimension-2 subcode optimality at `k = 4, d = 1` via `[8, 4, 4]_2`. -/
theorem theorem_ten_counterexample :
    ∃ C : LinearCode (ZMod 2) (Fin 8), Module.finrank (ZMod 2) C = 4 ∧
      (C : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 * 1 ∧ 8 = griesmerBound 2 4 (4 * 1) ∧
      (∃ D : LinearCode (ZMod 2) (Fin 8), D ≤ C ∧ Module.finrank (ZMod 2) D = 2) ∧
      (∀ D : LinearCode (ZMod 2) (Fin 8), D ≤ C → Module.finrank (ZMod 2) D = 2 →
        (D : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 * 1 ∧
        ¬ IsOptimalCodeParams (ZMod 2) 8 2 (4 * 1)) := by
  let e : Fin 8 ≃ (Fin 3 → ZMod 2) := (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm
  let C := reindex (extendedBinaryHammingCode 3) e
  have hCdim : Module.finrank (ZMod 2) C = 4 := by
    rw [finrank_reindex, finrank_extendedBinaryHammingCode]; decide
  have hCmin : (C : Set (Fin 8 → ZMod 2)).hammingMinDist = 4 := by
    rw [hammingMinDist_reindex, hammingMinDist_extendedBinaryHammingCode (by decide)]
  refine ⟨C, hCdim, hCmin, by
      rw [griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]; decide,
    exists_subcode_finrank_eq_local C (by omega), fun D hDC hDdim ↦ ⟨le_antisymm (by
      by_contra hgt; have hp6 : HasLinearCodeParams (ZMod 2) 8 2 6 := hasLinearCodeParams_iff.mpr
        ⟨D, hDdim, fun x hx hx0 ↦ by
          obtain ⟨y, hy, hye⟩ := mem_reindex.mp (hDC hx); have heven : Even (hammingNorm x) := by
            rw [show x = y ∘ e from funext fun j ↦ (hye j).symm, Equiv.hammingNorm_comp]
            exact (BinaryCode.isEven_iff.mp (isEven_extendedBinaryHammingCode 3)) y hy
          have := Set.hammingMinDist_le_hammingNorm D.zero_mem hx hx0; obtain ⟨t, ht⟩ := heven
          omega⟩
      exact not_hasLinearCodeParams_of_lt_griesmerBound (by decide : 1 ≤ 2) (by
        rw [ZMod.card, griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]; decide) hp6)
    (by
      rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm (fun h ↦ by
        have : D = ⊥ := Submodule.toAddSubgroup_injective h
        rw [this, finrank_bot] at hDdim; omega)]
      exact fun x hx hx0 ↦ by
        have h := Set.hammingMinDist_le_hammingNorm C.zero_mem (hDC hx) hx0; omega),
    fun hopt ↦ (isOptimalCodeParams_iff.mp hopt).2 (hasLinearCodeParams_fin_two_of_le (F := ZMod 2)
      (n := 8) (d := 5) (by decide) (by decide) (by simp [ZMod.card]))⟩⟩

/-- Disproof at `k = 4, h = 1, u = ![3]` via `[8, 4, 4]_2`. -/
theorem corollary_nine_counterexample : let u : Fin 1 → ℕ := ![3]
    ∃ C : LinearCode (ZMod 2) (Fin (2 ^ 4 - 1 - ∑ i : Fin 1, (2 ^ (u i) - 1))),
      Module.finrank (ZMod 2) C = 4 ∧
      (C : Set (Fin (2 ^ 4 - 1 - ∑ i : Fin 1, (2 ^ (u i) - 1)) → ZMod 2)).hammingMinDist =
        2 ^ (4 - 1) - ∑ i : Fin 1, 2 ^ (u i - 1) ∧
      (∃ D : LinearCode (ZMod 2) (Fin (2 ^ 4 - 1 - ∑ i : Fin 1, (2 ^ (u i) - 1))),
        D ≤ C ∧ Module.finrank (ZMod 2) D = 4 - 2) ∧
      (∀ D : LinearCode (ZMod 2) (Fin (2 ^ 4 - 1 - ∑ i : Fin 1, (2 ^ (u i) - 1))),
        D ≤ C → Module.finrank (ZMod 2) D = 4 - 2 → ¬ IsOptimalCodeParams (ZMod 2)
          (2 ^ 4 - 1 - ∑ i : Fin 1, (2 ^ (u i) - 1)) (4 - 2)
          (2 ^ (4 - 1) - ∑ i : Fin 1, 2 ^ (u i - 1))) := by
  intro u; obtain ⟨C₀, h1, h2, -, ⟨D₀, hD₀C, hD₀dim⟩, h5⟩ := theorem_ten_counterexample
  have hlen8 : 2 ^ 4 - 1 - ∑ i : Fin 1, (2 ^ (u i) - 1) = 8 := by decide
  have hd4 : 2 ^ (4 - 1) - ∑ i : Fin 1, 2 ^ (u i - 1) = 4 := by decide
  let e : Fin (2 ^ 4 - 1 - ∑ i : Fin 1, (2 ^ (u i) - 1)) ≃ Fin 8 := finCongr hlen8
  refine ⟨reindex C₀ e, by rw [finrank_reindex, h1], by rw [hammingMinDist_reindex, h2, hd4],
    ⟨reindex D₀ e, reindex_mono hD₀C e, by rw [finrank_reindex, hD₀dim]⟩, fun D hDC hDdim ↦ ?_⟩
  have hsub : reindex D e.symm ≤ C₀ := by
    have h1' := reindex_mono hDC e.symm
    rwa [reindex_reindex, Equiv.symm_trans_self, reindex_refl] at h1'
  rw [hd4, show (4 : ℕ) - 2 = 2 from rfl, hlen8]
  exact (h5 (reindex D e.symm) hsub (by rw [finrank_reindex]; omega)).2

/-- Disproof of `q`-ary codimension-2 subcode optimality at `k = 4, q = 2, d = 1`. -/
theorem theorem_eleven_part2_counterexample :
    ∃ C : LinearCode (ZMod 2) (Fin 8), Module.finrank (ZMod 2) C = 4 ∧
      (C : Set (Fin 8 → ZMod 2)).hammingMinDist = Fintype.card (ZMod 2) ^ 2 * 1 ∧
      8 = griesmerBound (Fintype.card (ZMod 2)) 4 (Fintype.card (ZMod 2) ^ 2 * 1) ∧
      (∃ D : LinearCode (ZMod 2) (Fin 8), D ≤ C ∧ Module.finrank (ZMod 2) D = 2) ∧
      (∀ D : LinearCode (ZMod 2) (Fin 8), D ≤ C → Module.finrank (ZMod 2) D = 2 →
        ¬ IsOptimalCodeParams (ZMod 2) 8 2 (Fintype.card (ZMod 2) ^ 2 * 1)) := by
  obtain ⟨C, h1, h2, h3, h4, h5⟩ := theorem_ten_counterexample
  rw [ZMod.card]; exact ⟨C, h1, h2, h3, h4, fun D hDC hDdim ↦ (h5 D hDC hDdim).2⟩

/-- Repaired to `5 ≤ k`: `(k - 2)`-dim subcodes of `[n, k, 4 * d]_2` (`1 ≤ d ≤ 2 ^ (k - 4)`) are
distance-optimal with Griesmer defect `2`. -/
theorem theorem_ten_repaired {n k d : ℕ} (hk : 5 ≤ k) (hd1 : 1 ≤ d) (hdu : d ≤ 2 ^ (k - 4))
    (C : LinearCode (ZMod 2) (Fin n)) (hdim : Module.finrank (ZMod 2) C = k)
    (hmin : (C : Set (Fin n → ZMod 2)).hammingMinDist = 4 * d)
    (hgriesmer : n = griesmerBound 2 k (4 * d)) :
    ∀ D : LinearCode (ZMod 2) (Fin n), D ≤ C → Module.finrank (ZMod 2) D = k - 2 →
      (D : Set (Fin n → ZMod 2)).hammingMinDist = 4 * d ∧
      IsOptimalCodeParams (ZMod 2) n (k - 2) (4 * d) ∧
      griesmerDefect 2 (k - 2) (4 * d) n = 2 := by
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hpow4 : (Fintype.card (ZMod 2)) ^ 2 = 4 := by rw [hq2]; decide
  have h2pow : (2 : ℕ) ^ 2 = 4 := by decide
  simpa only [hq2, h2pow] using
    theorem_eleven_part2_repaired hk hd1 (by rwa [hq2]) C hdim (by rwa [hpow4]) (by rwa [hpow4])

/-- Repaired to `5 ≤ k` and `k - 2` dim (`3 ≤ u_0 < ... < u_{h-1} = k - 1`): every `(k - 2)`-dim
subcode is distance-optimal with Griesmer defect `2`. -/
theorem corollary_nine_repaired {k h : ℕ} (hk : 5 ≤ k) (hh : 1 ≤ h) {u : Fin h → ℕ}
    (hstrict : StrictMono u) (hu_lo : ∀ i : Fin h, 3 ≤ u i) (hu_hi : ∀ i : Fin h, u i < k)
    (hlast : u ⟨h - 1, Nat.sub_lt hh one_pos⟩ = k - 1)
    (C : LinearCode (ZMod 2) (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1))))
    (hdim : Module.finrank (ZMod 2) C = k)
    (hmin : (C : Set (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) → ZMod 2)).hammingMinDist =
      2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1)) :
    ∀ D : LinearCode (ZMod 2) (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1))),
      D ≤ C → Module.finrank (ZMod 2) D = k - 2 →
      (D : Set (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) → ZMod 2)).hammingMinDist =
        2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1) ∧
      IsOptimalCodeParams (ZMod 2) (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) (k - 2)
        (2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1)) ∧
      griesmerDefect 2 (k - 2) (2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1))
        (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) = 2 := by
  have hgriesmer := binary_ss_griesmer_eq (k := k) (by omega) hstrict
    (fun i ↦ by have := hu_lo i; omega) hu_hi
  let ilast : Fin h := ⟨h - 1, Nat.sub_lt hh one_pos⟩
  have hsum_split : ∑ i : Fin h, 2 ^ (u i - 1) =
      2 ^ (k - 2) + ∑ i ∈ univ.erase ilast, 2 ^ (u i - 1) := by
    rw [← add_sum_erase _ _ (mem_univ ilast), hlast, show k - 1 - 1 = k - 2 by omega]
  have hpow_tot : ∑ i : Fin h, 2 ^ (u i - 1) < 2 ^ (k - 1) := sum_pow_two_sub_lt
    (fun i j hij ↦ by have := hstrict hij; have := hu_lo i; omega)
    (fun i ↦ by have := hu_hi i; omega)
  have hk1 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := (by rw [show k - 1 = (k - 2) + 1 by omega, pow_succ'])
  have hk2 : 2 ^ (k - 2) = 4 * 2 ^ (k - 4) := by
    rw [show k - 2 = 2 + (k - 4) by omega, pow_add]; norm_num
  obtain ⟨t, ht⟩ : 4 ∣ ∑ i ∈ univ.erase ilast, 2 ^ (u i - 1) := dvd_sum fun i _ ↦ by
    have := hu_lo i; rw [show u i - 1 = 2 + (u i - 3) by omega, pow_add]; exact dvd_mul_right 4 _
  have htail_lt : 4 * t < 4 * 2 ^ (k - 4) := by rw [← ht, ← hk2]; omega
  let d' := 2 ^ (k - 4) - t; have hd_eq : 2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1) = 4 * d' := by
    rw [hsum_split, ht, hk1, hk2]; dsimp only [d']; omega
  rw [hd_eq] at hmin hgriesmer ⊢
  exact theorem_ten_repaired hk (by omega) (Nat.sub_le _ _) C hdim hmin hgriesmer

/-- Concrete `[16, 5, 8]_2` witness whose `3`-dim subcodes are optimal `[16, 3, 8]_2` codes. -/
theorem corollary_nine_witness_16_5_8 :
    ∃ C : LinearCode (ZMod 2) (Fin 16), Module.finrank (ZMod 2) C = 5 ∧
      (C : Set (Fin 16 → ZMod 2)).hammingMinDist = 8 ∧
      (∃ D : LinearCode (ZMod 2) (Fin 16), D ≤ C ∧ Module.finrank (ZMod 2) D = 3) ∧
      (∀ D : LinearCode (ZMod 2) (Fin 16), D ≤ C → Module.finrank (ZMod 2) D = 3 →
        (D : Set (Fin 16 → ZMod 2)).hammingMinDist = 8 ∧
        IsOptimalCodeParams (ZMod 2) 16 3 8 ∧ griesmerDefect 2 3 8 16 = 2) := by
  obtain ⟨C, hdim, hmin, hgr, -, -⟩ := line_526_binary_ss_subcode (u := 4) (k := 5) (by decide)
    (by decide)
  have hgr' : 16 = griesmerBound 2 5 (4 * 2) := by simpa using hgr
  exact ⟨C, hdim, hmin, exists_subcode_finrank_eq_local C (by rw [hdim]; decide),
    theorem_ten_repaired (by decide) (by decide) (by decide) C hdim hmin hgr'⟩

/-! ### Section 8: Punctured Griesmer codes -/

private lemma punctureAt_params {F : Type*} [Field F] [DecidableEq F] {n d : ℕ} (hd2 : 2 ≤ d)
    (C : LinearCode F (Fin n)) (hmin : (C : Set (Fin n → F)).hammingMinDist = d)
    {c : Fin n → F} (hc : c ∈ C) (hcw : hammingNorm c = d) {i : Fin n} (hci : c i ≠ 0) :
    Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 ∧
      Module.finrank F (punctureAt C i) = Module.finrank F C ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin n)) → F)).hammingMinDist = d - 1 ∧
      HasLinearCodeParams F (n - 1) (Module.finrank F C) (d - 1) := by
  have hcard : Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 := by
    rw [Fintype.card_compl_set, Fintype.card_fin]; simp
  have hCdim_p := finrank_punctureAt_eq C i (by omega : 2 ≤ (C : Set (Fin n → F)).hammingMinDist)
  have hCmin_p : (punctureAt C i : Set (↥({i}ᶜ : Set (Fin n)) → F)).hammingMinDist = d - 1 := by
    have h := hammingMinDist_punctureAt_add_one_eq C i
      (by omega : 2 ≤ (C : Set (Fin n → F)).hammingMinDist) hc (hcw.trans hmin.symm) hci; omega
  let C' := reindex (punctureAt C i) (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨hcard, hCdim_p, hCmin_p, hasLinearCodeParams_iff.mpr ⟨C', by rw [finrank_reindex, hCdim_p],
    fun x hx hx0 ↦ (by rw [hammingMinDist_reindex, hCmin_p] :
      (C' : Set (Fin (n - 1) → F)).hammingMinDist = d - 1) ▸
        Set.hammingMinDist_le_hammingNorm C'.zero_mem hx hx0⟩⟩

private lemma reindex_griesmer_minWeight_coord {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {n k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (C₀ : LinearCode F ι)
    (hcard : Fintype.card ι = n) (hdim₀ : Module.finrank F C₀ = k)
    (hdist₀ : ∀ y ∈ C₀, y ≠ 0 → d ≤ hammingNorm y) (hg : n = griesmerBound (Fintype.card F) k d) :
    ∃ (C : LinearCode F (Fin n)) (c : Fin n → F) (i : Fin n),
      Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d ∧
      c ∈ C ∧ hammingNorm c = d ∧ c i ≠ 0 := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm; let C := reindex C₀ e
  have hCdim : Module.finrank F C = k := by rw [finrank_reindex, hdim₀]
  have hCmin : (C : Set (Fin n → F)).hammingMinDist = d := hammingMinDist_eq_of_griesmer hk C hCdim
    (fun x hx hx0 ↦ by
      obtain ⟨y, hy, hye⟩ := mem_reindex.mp hx; have hxeq : x = y ∘ e := funext fun j ↦ (hye j).symm
      simpa [hxeq, Equiv.hammingNorm_comp] using hdist₀ y hy (fun h0 ↦ hx0 (by rw [hxeq, h0]; rfl)))
    hg
  obtain ⟨c, hc, _, hcw⟩ := Set.exists_hammingNorm_eq_hammingMinDist (fun hbot ↦ by
    have : C = ⊥ := Submodule.toAddSubgroup_injective hbot; rw [this, finrank_bot] at hCdim; omega)
  rw [Submodule.coe_toAddSubgroup, hCmin] at hcw
  obtain ⟨i, hi⟩ := card_pos.mp (by rw [← hammingNorm, hcw]; omega :
    0 < (univ.filter fun j : Fin n ↦ c j ≠ 0).card)
  exact ⟨C, c, i, hCdim, hCmin, hc, hcw, (mem_filter.mp hi).2⟩

private lemma griesmerBound_mul_sub_one {q k d' : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hd' : 1 < q * d') :
    griesmerBound q k (q * d' - 1) + 1 = griesmerBound q k (q * d') := by
  have h0 : 0 ∈ range k := mem_range.mpr hk
  rw [griesmerBound_def, griesmerBound_def, ← add_sum_erase _ _ h0, ← add_sum_erase _ _ h0]
  have hrest : ∑ j ∈ (range k).erase 0, (q * d' - 1 + q ^ j - 1) / q ^ j =
      ∑ j ∈ (range k).erase 0, (q * d' + q ^ j - 1) / q ^ j :=
    sum_congr rfl fun j hj ↦ by
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero (mem_erase.mp hj).1
      have hM2 : 2 ≤ q ^ j := hq.trans (Nat.le_self_pow (by omega) q)
      have hdvd : q ∣ q ^ j := dvd_pow_self q (by omega)
      set M := q ^ j; set t := (q * d') / M; set r := (q * d') % M
      have hdiv_eq : q * d' = M * t + r := (Nat.div_add_mod (q * d') M).symm
      have hrlt : r < M := Nat.mod_lt _ (by omega); rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun ht0 ↦ by
          rw [ht0, mul_zero, hr0, zero_add] at hdiv_eq; omega
        have hMt : 2 ≤ M * t := hM2.trans (Nat.le_mul_of_pos_right M ht1)
        rw [show q * d' - 1 + M - 1 = M * t + (M - 2) by rw [hdiv_eq, hr0, add_zero]; omega,
          show q * d' + M - 1 = M * t + (M - 1) by rw [hdiv_eq, hr0, add_zero]; omega,
          Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
          Nat.div_eq_of_lt (by omega)]
      · obtain ⟨s, hs⟩ := (Nat.dvd_mod_iff hdvd).mpr (dvd_mul_right q d')
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h ↦ hrpos.ne'
          (by rw [h, mul_zero] at hs; exact hs)
        have hr2 : 2 ≤ r := by
          calc 2 ≤ q := hq
            _ ≤ q * s := Nat.le_mul_of_pos_right q hs1
            _ = r := hs.symm
        rw [show q * d' - 1 + M - 1 = M * (t + 1) + (r - 2) by rw [hdiv_eq, mul_add_one]; omega,
          show q * d' + M - 1 = M * (t + 1) + (r - 1) by rw [hdiv_eq, mul_add_one]; omega,
          Nat.mul_add_div (by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega),
          Nat.div_eq_of_lt (by omega)]
  simp only [pow_zero, Nat.add_sub_cancel, Nat.div_one]; rw [hrest]; omega

/-- Puncturing `[n, k, q * d']_q` (`1 ≤ k`, `1 < q * d'`) yields `[n - 1, k, q * d' - 1]_q`. -/
theorem theorem_twelve_part1 {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k d' : ℕ}
    (hk : 1 ≤ k) (hd' : 1 < Fintype.card F * d') (C : LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hmin : (C : Set (Fin n → F)).hammingMinDist = Fintype.card F * d')
    (hgriesmer : n = griesmerBound (Fintype.card F) k (Fintype.card F * d')) {c : Fin n → F}
    (hc : c ∈ C) (hcw : hammingNorm c = Fintype.card F * d') {i : Fin n} (hci : c i ≠ 0) :
    Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 ∧
      Module.finrank F (punctureAt C i) = k ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin n)) → F)).hammingMinDist =
        Fintype.card F * d' - 1 ∧
      n - 1 = griesmerBound (Fintype.card F) k (Fintype.card F * d' - 1) ∧
      griesmerDefect (Fintype.card F) k (Fintype.card F * d' - 1) (n - 1) = 0 ∧
      IsOptimalCodeParams F (n - 1) k (Fintype.card F * d' - 1) := by
  obtain ⟨hcard, hCdim_p, hCmin_p, hp⟩ := punctureAt_params hd' C hmin hc hcw hci
  rw [hdim] at hCdim_p hp; have hgb := griesmerBound_mul_sub_one Fintype.one_lt_card hk hd'
  have hn_eq : n - 1 = griesmerBound (Fintype.card F) k (Fintype.card F * d' - 1) := by omega
  exact ⟨hcard, hCdim_p, hCmin_p, hn_eq, by rw [griesmerDefect_def, ← hn_eq, Nat.sub_self],
    by rw [hn_eq]; exact isOptimalCodeParams_of_griesmer hk (hn_eq ▸ hp)⟩

/-- Disproof of punctured defect-1 when `d'' = 0` (`[10, 3, 5]_2` -> `[9, 3, 4]_2`, defect `2`). -/
theorem theorem_twelve_part2_counterexample :
    2 % 2 < 2 - 1 ∧ ∃ (C : LinearCode (ZMod 2) (Fin 10)) (c : Fin 10 → ZMod 2) (i : Fin 10),
      Module.finrank (ZMod 2) C = 3 ∧ (C : Set (Fin 10 → ZMod 2)).hammingMinDist = 5 ∧
      10 = griesmerBound 2 3 5 ∧ c ∈ C ∧ hammingNorm c = 5 ∧ c i ≠ 0 ∧
      Fintype.card ↥({i}ᶜ : Set (Fin 10)) = 9 ∧ Module.finrank (ZMod 2) (punctureAt C i) = 3 ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin 10)) → ZMod 2)).hammingMinDist = 4 ∧
      griesmerDefect 2 3 4 9 = 2 ∧ griesmerDefect 2 3 4 9 ≠ 1 := by
  refine ⟨by decide, ?_⟩
  let f : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (NonzeroBitVec 3 ⊕ Fin 3 → ZMod 2) :=
    { toFun := fun a ↦ Sum.elim (fun v ↦ a ⬝ᵥ v.1) a
      map_add' := fun a b ↦ funext fun x ↦ by rcases x with v | j <;> simp [add_dotProduct]
      map_smul' := fun r a ↦ funext fun x ↦ by rcases x with v | j <;> simp [smul_dotProduct] }
  have hinj : Injective f := by
    rw [injective_iff_map_eq_zero]; intro a ha; ext j; exact congrFun ha (Sum.inr j)
  let e : Fin 10 ≃ (NonzeroBitVec 3 ⊕ Fin 3) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, card_nonzeroBitVec, Fintype.card_fin]; decide)).symm
  let C := reindex (LinearMap.range f) e; have hCdim : Module.finrank (ZMod 2) C = 3 := by
    rw [finrank_reindex, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hsim : ∀ a : Fin 3 → ZMod 2, a ≠ 0 →
      hammingNorm (fun v : NonzeroBitVec 3 ↦ a ⬝ᵥ v.1) = 4 := by decide
  have hCmin : (C : Set (Fin 10 → ZMod 2)).hammingMinDist = 5 :=
    hammingMinDist_eq_of_griesmer (by decide) C hCdim (fun w hw hw0 ↦ by
      obtain ⟨y, hy, hye⟩ := mem_reindex.mp hw; obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hy
      have hweq : w = f a ∘ e := funext fun j ↦ (hye j).symm
      have ha0 : a ≠ 0 := fun h0 ↦ hw0 (by rw [hweq, h0, map_zero]; rfl)
      rw [hweq, Equiv.hammingNorm_comp]
      change 5 ≤ hammingNorm (Sum.elim (fun v : NonzeroBitVec 3 ↦ a ⬝ᵥ v.1) a)
      rw [hammingNorm_sumElim, hsim a ha0]; have := Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr ha0)
      omega) (by
      rw [ZMod.card, griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]; decide)
  let a₀ : Fin 3 → ZMod 2 := Pi.single 0 1; let c : Fin 10 → ZMod 2 := f a₀ ∘ e
  have hc_mem : c ∈ C := mem_reindex.mpr ⟨f a₀, LinearMap.mem_range.mpr ⟨a₀, rfl⟩, fun _ ↦ rfl⟩
  have hc_wt : hammingNorm c = 5 := by
    rw [Equiv.hammingNorm_comp]
    change hammingNorm (Sum.elim (fun v : NonzeroBitVec 3 ↦ a₀ ⬝ᵥ v.1) a₀) = 5
    rw [hammingNorm_sumElim, hsim a₀ (by decide), show hammingNorm a₀ = 1 by decide]
  let i₀ : Fin 10 := e.symm (Sum.inr 0); have hci₀ : c i₀ ≠ 0 := by
    change (Sum.elim (fun v : NonzeroBitVec 3 ↦ a₀ ⬝ᵥ v.1) a₀) (e i₀) ≠ 0; simp [i₀, a₀]
  obtain ⟨hcard_p, hdim_p, hmin_p, -⟩ :=
    punctureAt_params (d := 5) (by decide) C hCmin hc_mem hc_wt hci₀
  rw [hCdim] at hdim_p; have hdef : griesmerDefect 2 3 4 9 = 2 := by
    rw [griesmerDefect_def, griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]; decide
  exact ⟨C, c, i₀, hCdim, hCmin, by
    rw [griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]; decide, hc_mem, hc_wt,
    hci₀, hcard_p, hdim_p, hmin_p, hdef, by omega⟩

private lemma griesmerBound_puncture_add_two {q k d' : ℕ} (hq : 2 ≤ q) (hk : 3 ≤ k)
    (hmod_lo : 1 ≤ d' % q) (hmod_hi : d' % q < q - 1) :
    griesmerBound q k (q * d') + 2 = griesmerBound q k (q * d' + 1) := by
  have hsplit : range k = insert 0 (insert 1 (Ico 2 k)) := by
    ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [griesmerBound_def, griesmerBound_def, hsplit, sum_insert (by simp), sum_insert (by simp),
    sum_insert (by simp), sum_insert (by simp)]
  have hrest : ∑ j ∈ Ico 2 k, (q * d' + q ^ j - 1) / q ^ j =
      ∑ j ∈ Ico 2 k, (q * d' + 1 + q ^ j - 1) / q ^ j :=
    sum_congr rfl fun j hj ↦ by
      have hj2 : 2 ≤ j := (mem_Ico.mp hj).1; have hM_pos : 0 < q ^ (j - 1) := Nat.pow_pos (by omega)
      have hqj : q ^ j = q * q ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      set Q := d' / q ^ (j - 1); set R := d' % q ^ (j - 1)
      have hd'_eq : d' = q ^ (j - 1) * Q + R := (Nat.div_add_mod d' (q ^ (j - 1))).symm
      have hRlt : R < q ^ (j - 1) := Nat.mod_lt _ hM_pos
      have hdvd : q ∣ q ^ (j - 1) := dvd_pow_self q (by omega)
      have hRmod : R % q = d' % q := Nat.mod_mod_of_dvd d' hdvd
      have hR1 : 1 ≤ R := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.zero_mod] at hRmod; omega
      have hR_le : R ≤ q ^ (j - 1) - 2 := by
        by_contra hgt; have hReq : R = q ^ (j - 1) - 1 := by omega
        obtain ⟨t, ht⟩ := hdvd; have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h ↦
          hM_pos.ne' (by rw [h, mul_zero] at ht; exact ht)
        have hqm1 : (q ^ (j - 1) - 1) % q = q - 1 := by
          rw [ht, show q * t = q * (t - 1) + q by
              conv_lhs => rw [show t = (t - 1) + 1 by omega, mul_add_one],
            show q * (t - 1) + q - 1 = q * (t - 1) + (q - 1) by omega, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega)]
        rw [hReq, hqm1] at hRmod; omega
      have hqd : q * d' = q ^ j * Q + q * R := by rw [hd'_eq, mul_add, ← mul_assoc, ← hqj]
      have hqR_lt : q * R < q ^ j := by rw [hqj]; exact Nat.mul_lt_mul_of_pos_left hRlt (by omega)
      have hqj_pos : 0 < q ^ j := Nat.pow_pos (by omega)
      have hqR_pos : 1 ≤ q * R := Nat.mul_pos (by omega) hR1
      rw [show q * d' + q ^ j - 1 = q ^ j * (Q + 1) + (q * R - 1) by rw [hqd, mul_add_one]; omega,
        show q * d' + 1 + q ^ j - 1 = q ^ j * (Q + 1) + q * R by rw [hqd, mul_add_one]; omega,
        Nat.mul_add_div hqj_pos, Nat.mul_add_div hqj_pos, Nat.div_eq_of_lt (by omega),
        Nat.div_eq_of_lt hqR_lt]
  rw [hrest, pow_one, show (q * d' + q - 1) / q = d' by
      rw [show q * d' + q - 1 = q * d' + (q - 1) by omega, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (by omega), add_zero],
    show (q * d' + 1 + q - 1) / q = d' + 1 by
      rw [show q * d' + 1 + q - 1 = q * (d' + 1) by rw [mul_add_one]; omega,
        Nat.mul_div_right _ (by omega)]]
  simp only [pow_zero, Nat.add_sub_cancel, Nat.div_one]; omega

/-- Optimality of puncturing `[n, k, q * d' + 1]_q` holds unconditionally (`1 ≤ k, 1 ≤ d'`). -/
theorem theorem_twelve_part2_optimal_of_griesmer {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k d' : ℕ} (hk : 1 ≤ k) (hd' : 1 ≤ d') (C : LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hmin : (C : Set (Fin n → F)).hammingMinDist = Fintype.card F * d' + 1)
    (hgriesmer : n = griesmerBound (Fintype.card F) k (Fintype.card F * d' + 1))
    {c : Fin n → F} (hc : c ∈ C) (hcw : hammingNorm c = Fintype.card F * d' + 1)
    {i : Fin n} (hci : c i ≠ 0) :
    Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 ∧
      Module.finrank F (punctureAt C i) = k ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin n)) → F)).hammingMinDist = Fintype.card F * d' ∧
      IsOptimalCodeParams F (n - 1) k (Fintype.card F * d') := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have h2le : 2 ≤ Fintype.card F * d' + 1 := by
    have := hq.trans (Nat.le_mul_of_pos_right (Fintype.card F) hd'); omega
  obtain ⟨hcard, hCdim_p, hCmin_p, hp⟩ := punctureAt_params h2le C hmin hc hcw hci
  rw [hdim] at hCdim_p hp; rw [Nat.add_sub_cancel] at hCmin_p hp; have hn_pos : 1 ≤ n := by
    rw [hgriesmer, griesmerBound_def]; calc 1 ≤ Fintype.card F * d' + 1 := by omega
      _ = (Fintype.card F * d' + 1 + (Fintype.card F) ^ 0 - 1) / (Fintype.card F) ^ 0 := by simp
      _ ≤ ∑ j ∈ range k, (Fintype.card F * d' + 1 + Fintype.card F ^ j - 1) / Fintype.card F ^ j :=
          single_le_sum (f := fun j ↦ (Fintype.card F * d' + 1 + Fintype.card F ^ j - 1) /
            Fintype.card F ^ j) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hk)
  exact ⟨hcard, hCdim_p, hCmin_p, isOptimalCodeParams_of_lt_griesmerBound hk hp (by omega)⟩

/-- Repaired with `1 ≤ d' % q`: puncturing `[n, k, q * d' + 1]_q` (`3 ≤ k`, `1 ≤ d' % q < q - 1`)
gives a distance-optimal `[n - 1, k, q * d']_q` code of Griesmer defect `1`. -/
theorem theorem_twelve_part2_repaired {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k d' : ℕ} (hk : 3 ≤ k) (hd' : 1 ≤ d') (hmod_lo : 1 ≤ d' % Fintype.card F)
    (hmod_hi : d' % Fintype.card F < Fintype.card F - 1) (C : LinearCode F (Fin n))
    (hdim : Module.finrank F C = k)
    (hmin : (C : Set (Fin n → F)).hammingMinDist = Fintype.card F * d' + 1)
    (hgriesmer : n = griesmerBound (Fintype.card F) k (Fintype.card F * d' + 1))
    {c : Fin n → F} (hc : c ∈ C) (hcw : hammingNorm c = Fintype.card F * d' + 1)
    {i : Fin n} (hci : c i ≠ 0) :
    Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 ∧
      Module.finrank F (punctureAt C i) = k ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin n)) → F)).hammingMinDist = Fintype.card F * d' ∧
      griesmerDefect (Fintype.card F) k (Fintype.card F * d') (n - 1) = 1 ∧
      IsOptimalCodeParams F (n - 1) k (Fintype.card F * d') := by
  obtain ⟨hcard, hCdim_p, hCmin_p, hopt⟩ := theorem_twelve_part2_optimal_of_griesmer (by omega)
    hd' C hdim hmin hgriesmer hc hcw hci
  have hgb := griesmerBound_puncture_add_two Fintype.one_lt_card hk hmod_lo hmod_hi
  exact ⟨hcard, hCdim_p, hCmin_p, by rw [griesmerDefect_def, hgriesmer, ← hgb]; omega, hopt⟩

private lemma zmod_puncture_part2_aux (p : ℕ) [Fact (Nat.Prime p)] {ι : Type*} [Fintype ι]
    (C₀ : LinearCode (ZMod p) ι) {n k d' : ℕ} (hk : 1 ≤ k) (hd' : 1 ≤ d')
    (hlen : Fintype.card ι = n) (hdim₀ : Module.finrank (ZMod p) C₀ = k)
    (hdist₀ : ∀ y ∈ C₀, y ≠ 0 → p * d' + 1 ≤ hammingNorm y)
    (hgr : n = griesmerBound p k (p * d' + 1)) :
    ∃ (C : LinearCode (ZMod p) (Fin n)) (c : Fin n → ZMod p) (i : Fin n),
      Module.finrank (ZMod p) C = k ∧
      (C : Set (Fin n → ZMod p)).hammingMinDist = p * d' + 1 ∧
      c ∈ C ∧ hammingNorm c = p * d' + 1 ∧ c i ≠ 0 ∧
      Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 ∧
      Module.finrank (ZMod p) (punctureAt C i) = k ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin n)) → ZMod p)).hammingMinDist = p * d' ∧
      IsOptimalCodeParams (ZMod p) (n - 1) k (p * d') := by
  have hqp : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨C, c, i, hCdim, hCmin, hc, hcw, hci⟩ := reindex_griesmer_minWeight_coord hk (by omega)
    C₀ hlen hdim₀ hdist₀ (by rwa [hqp])
  obtain ⟨hcard_p, hdim_p, hmin_p, hopt⟩ := theorem_twelve_part2_optimal_of_griesmer hk hd' C hCdim
    (by rwa [hqp]) (by rwa [hqp]) hc (by rwa [hqp]) hci
  rw [hqp] at hmin_p hopt
  exact ⟨C, c, i, hCdim, hCmin, hc, hcw, hci, hcard_p, hdim_p, hmin_p, hopt⟩

/-- Repaired punctured Solomon–Stiffler statement (`u 0 = 1`, `u 1 = 2`, `3 ≤ u 2 < ... < u (h-1) ≤
k - 1`, `2 ≤ d_C`): yields optimal `[n - 1, k, d_C - 1]_2` with `2 ≤ griesmerDefect 2 k (d_C - 1)
(n - 1)`. -/
theorem corollary_ten_repaired {k h : ℕ} (hk : 3 ≤ k) (hh : 2 ≤ h) {u : Fin h → ℕ}
    (hu0 : u ⟨0, by omega⟩ = 1) (hu1 : u ⟨1, by omega⟩ = 2) (hstrict : StrictMono u)
    (huk : ∀ i : Fin h, u i ≤ k - 1) (hd2 : 2 ≤ 2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1))
    (C : LinearCode (ZMod 2) (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1))))
    (hdim : Module.finrank (ZMod 2) C = k)
    (hmin : (C : Set (Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) → ZMod 2)).hammingMinDist =
      2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1))
    {c : Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)) → ZMod 2} (hc : c ∈ C)
    (hcw : hammingNorm c = 2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1))
    {i : Fin (2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1))} (hci : c i ≠ 0) :
    let n := 2 ^ k - 1 - ∑ i : Fin h, (2 ^ (u i) - 1)
    let d_C := 2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1)
    Fintype.card ↥({i}ᶜ : Set (Fin n)) = n - 1 ∧
      Module.finrank (ZMod 2) (punctureAt C i) = k ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin n)) → ZMod 2)).hammingMinDist = d_C - 1 ∧
      IsOptimalCodeParams (ZMod 2) (n - 1) k (d_C - 1) ∧
      2 ≤ griesmerDefect 2 k (d_C - 1) (n - 1) := by
  intro n d_C
  have hgriesmer := binary_ss_griesmer_eq (k := k) (by omega) hstrict (fun j ↦ by
    rcases Nat.eq_zero_or_pos j.1 with h0 | hjpos
    · have : j = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hu0]
    · have := hstrict (show (⟨0, by omega⟩ : Fin h) < j from hjpos); rw [hu0] at this; omega)
    (fun j ↦ by have := huk j; omega)
  have hk4 : 4 ≤ k := by
    by_contra hlt4; have hk3 : k = 3 := by omega
    have hh2 : h = 2 := by
      by_contra hgt2
      have := hstrict (show (⟨1, by omega⟩ : Fin h) < ⟨2, by omega⟩ from Nat.one_lt_two)
      have := huk ⟨2, by omega⟩; have := hu1; omega
    subst hk3 hh2; have hsum : ∑ j : Fin 2, 2 ^ (u j - 1) = 3 := by
      rw [Fin.sum_univ_two, show u 0 = 1 from hu0, show u 1 = 2 from hu1]; decide
    change 2 ≤ 2 ^ (3 - 1) - ∑ j : Fin 2, 2 ^ (u j - 1) at hd2; rw [hsum] at hd2; omega
  let i0 : Fin h := ⟨0, by omega⟩; let i1 : Fin h := ⟨1, by omega⟩
  have hsum_split : ∑ j : Fin h, 2 ^ (u j - 1) =
      3 + ∑ j ∈ (univ.erase i0).erase i1, 2 ^ (u j - 1) := by
    rw [← add_sum_erase _ _ (mem_univ i0), ← add_sum_erase _ _ (mem_erase.mpr
      ⟨by simp [i0, i1, Fin.ext_iff], mem_univ i1⟩), show u i0 = 1 from hu0,
      show u i1 = 2 from hu1]; ring
  obtain ⟨t, ht⟩ : 4 ∣ ∑ j ∈ (univ.erase i0).erase i1, 2 ^ (u j - 1) := dvd_sum fun j hj ↦ by
    have hj_ge2 : 2 ≤ j.1 := by
      have : j.1 ≠ 0 := fun h0 ↦ (mem_erase.mp (mem_erase.mp hj).2).1 (Fin.ext h0)
      have : j.1 ≠ 1 := fun h1 ↦ (mem_erase.mp hj).1 (Fin.ext h1); omega
    have hu_ge3 : 3 ≤ u j := by have := hstrict (show i1 < j from hj_ge2); rw [hu1] at this; omega
    rw [show u j - 1 = 2 + (u j - 3) by omega, pow_add]; exact dvd_mul_right 4 _
  obtain ⟨s, hs⟩ : 4 ∣ 2 ^ (k - 1) := by
    rw [show k - 1 = 2 + (k - 3) by omega, pow_add]; exact dvd_mul_right 4 _
  obtain ⟨m, hm1, hdm⟩ : ∃ m : ℕ, 1 ≤ m ∧ d_C = 4 * m + 1 := ⟨s - t - 1, by
    change 2 ≤ 2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1) at hd2
    rw [hsum_split, ht, hs] at hd2; omega, by
    change 2 ^ (k - 1) - ∑ i : Fin h, 2 ^ (u i - 1) = 4 * (s - t - 1) + 1
    rw [hsum_split, ht, hs]; omega⟩
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  obtain ⟨hcard, hdim_p, hmin_p, hopt⟩ := theorem_twelve_part2_optimal_of_griesmer (by omega)
    (show 1 ≤ 2 * m by omega) C hdim (by rw [hq2]; exact hmin.trans (by omega))
    (by rw [hq2]; exact hgriesmer.trans (by change griesmerBound 2 k d_C = _; rw [hdm]; ring_nf))
    hc (by rw [hq2]; exact hcw.trans (by omega)) hci
  rw [hq2, show 2 * (2 * m) = d_C - 1 by omega] at hmin_p hopt
  have hgb_ge : griesmerBound 2 k (4 * m) + 3 ≤ griesmerBound 2 k (4 * m + 1) := by
    rw [griesmerBound_def, griesmerBound_def, show range k = insert 0 (insert 1 (insert 2
        (Ico 3 k))) by ext j; simp only [mem_range, mem_insert, mem_Ico]; omega,
      sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_insert (by simp),
      sum_insert (by simp), sum_insert (by simp)]
    have hrest : ∑ j ∈ Ico 3 k, (4 * m + 2 ^ j - 1) / 2 ^ j ≤
        ∑ j ∈ Ico 3 k, (4 * m + 1 + 2 ^ j - 1) / 2 ^ j :=
      sum_le_sum fun j _ ↦ Nat.div_le_div_right (by omega)
    simp only [pow_zero, Nat.add_sub_cancel, Nat.div_one, show (4 * m + 2 ^ 1 - 1) / 2 ^ 1 = 2 * m
      by omega, show (4 * m + 1 + 2 ^ 1 - 1) / 2 ^ 1 = 2 * m + 1 by omega, show (4 * m + 2 ^ 2 -
      1) / 2 ^ 2 = m by omega, show (4 * m + 1 + 2 ^ 2 - 1) / 2 ^ 2 = m + 1 by omega]; omega
  exact ⟨hcard, hdim_p, hmin_p, hopt, by rw [griesmerDefect_def, show n = griesmerBound 2 k d_C
    from hgriesmer, show d_C - 1 = 4 * m by omega, show d_C = 4 * m + 1 from hdm]; omega⟩

/-- Disproof at `k = 4, u = ![1, 2]` (`[11, 4, 5]_2` -> `[10, 4, 4]_2`, defect `2 ≠ 1`). -/
theorem corollary_ten_counterexample : let u : Fin 2 → ℕ := ![1, 2]
    let n := 2 ^ 4 - 1 - ∑ i : Fin 2, (2 ^ (u i) - 1)
    let d_C := 2 ^ (4 - 1) - ∑ i : Fin 2, 2 ^ (u i - 1)
    n = 11 ∧ d_C = 5 ∧ ∃ (C : LinearCode (ZMod 2) (Fin 11)) (c : Fin 11 → ZMod 2) (i : Fin 11),
      Module.finrank (ZMod 2) C = 4 ∧ (C : Set (Fin 11 → ZMod 2)).hammingMinDist = 5 ∧ c ∈ C ∧
      hammingNorm c = 5 ∧ c i ≠ 0 ∧ Fintype.card ↥({i}ᶜ : Set (Fin 11)) = 10 ∧
      Fintype.card ↥({i}ᶜ : Set (Fin 11)) ≠ 11 ∧ Module.finrank (ZMod 2) (punctureAt C i) = 4 ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin 11)) → ZMod 2)).hammingMinDist = 4 ∧
      IsOptimalCodeParams (ZMod 2) 10 4 4 ∧ griesmerDefect 2 4 4 10 = 2 ∧
      griesmerDefect 2 4 4 10 ≠ 1 := by
  intro u n d_C; have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  obtain ⟨S, hiSup, hSdim⟩ := exists_iSupIndep_subspaces (F := ZMod 2) (k := 4) (u := u) (by decide)
  obtain ⟨hcard, hfinrank, hdist_ge, -, -⟩ := subspaceComplementCode_params (by decide : 1 ≤ 4)
    hiSup.pairwiseDisjoint (fun j ↦ by rw [hSdim j]; fin_cases j <;> decide)
    (by rw [hq2, Fin.sum_univ_two, hSdim 0, hSdim 1]; decide)
  obtain ⟨C, c, i, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := zmod_puncture_part2_aux 2
    (subspaceComplementCode S) (n := 11) (k := 4) (d' := 2) (by decide) (by decide)
    (by rw [hcard, hq2, Fin.sum_univ_two, hSdim 0, hSdim 1]; decide) hfinrank (fun y hy hy0 ↦ by
      have h := hdist_ge y hy hy0; rw [hq2, Fin.sum_univ_two, hSdim 0, hSdim 1] at h
      change 2 ^ 3 - (2 ^ (1 - 1) + 2 ^ (2 - 1)) ≤ hammingNorm y at h; omega)
    (by rw [griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]; decide)
  have hdef : griesmerDefect 2 4 4 10 = 2 := by
    rw [griesmerDefect_def, griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]; decide
  exact ⟨by decide, by decide, C, c, i, h1, h2, h3, h4, h5, h6, by omega, h7, h8, h9, hdef,
    by rw [hdef]; decide⟩

private lemma hammingNorm_pi_single {ι A : Type*} [Fintype ι] [DecidableEq ι] [Zero A]
    [DecidableEq A] {i : ι} {a : A} (ha : a ≠ 0) :
    hammingNorm (Pi.single i a : ι → A) = 1 := by
  rw [hammingNorm, show (univ.filter fun j : ι ↦ (Pi.single i a : ι → A) j ≠ 0) = {i} by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_singleton, Pi.single_apply]
    constructor
    · intro h; by_contra hne; simp [hne] at h
    · rintro rfl; simpa using ha, card_singleton]

/-- Sharpness of `2 ≤ d_C` in `corollary_ten_repaired`: at `d_C = 1`, puncturing at a weight-`1`
coordinate drops the dimension (`[4, 4, 1]_2 → [3, 3, 1]_2` at `k = 4, u = ![1, 2, 3]`, and
constructively `[3, 3, 1]_2 → [2, 2, 1]_2` via `subspaceComplementCode` at `k = 3, u = ![1, 2]`).
-/
theorem corollary_ten_d_one_counterexample :
    (let u : Fin 3 → ℕ := ![1, 2, 3]
     let n := 2 ^ 4 - 1 - ∑ i : Fin 3, (2 ^ (u i) - 1)
     let d_C := 2 ^ (4 - 1) - ∑ i : Fin 3, 2 ^ (u i - 1)
     StrictMono u ∧ u 0 = 1 ∧ u 1 = 2 ∧ (∀ i : Fin 3, u i ≤ 4 - 1) ∧ n = 4 ∧ d_C = 1 ∧
       ∃ (C : LinearCode (ZMod 2) (Fin 4)) (c : Fin 4 → ZMod 2) (i : Fin 4),
         Module.finrank (ZMod 2) C = 4 ∧ (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 1 ∧
         c ∈ C ∧ hammingNorm c = 1 ∧ c i ≠ 0 ∧
         Fintype.card ↥({i}ᶜ : Set (Fin 4)) = 3 ∧
         Module.finrank (ZMod 2) (punctureAt C i) = 3 ∧
         Module.finrank (ZMod 2) (punctureAt C i) ≠ 4 ∧
         (punctureAt C i : Set (↥({i}ᶜ : Set (Fin 4)) → ZMod 2)).hammingMinDist = 1 ∧
         (punctureAt C i : Set (↥({i}ᶜ : Set (Fin 4)) → ZMod 2)).hammingMinDist ≠ 0) ∧
    (let u' : Fin 2 → ℕ := ![1, 2]
     let n' := 2 ^ 3 - 1 - ∑ i : Fin 2, (2 ^ (u' i) - 1)
     let d' := 2 ^ (3 - 1) - ∑ i : Fin 2, 2 ^ (u' i - 1)
     StrictMono u' ∧ u' 0 = 1 ∧ u' 1 = 2 ∧ (∀ i : Fin 2, u' i ≤ 3 - 1) ∧ n' = 3 ∧ d' = 1 ∧
       ∃ (S : Fin 2 → Submodule (ZMod 2) (Fin 3 → ZMod 2))
         (c' : SubspaceComplementCoord S → ZMod 2) (i' : SubspaceComplementCoord S),
         Pairwise (fun a b ↦ Disjoint (S a) (S b)) ∧
         (∀ a : Fin 2, Module.finrank (ZMod 2) (S a) = u' a) ∧
         Fintype.card (SubspaceComplementCoord S) = 3 ∧
         Module.finrank (ZMod 2) (subspaceComplementCode S) = 3 ∧
         (subspaceComplementCode S : Set (SubspaceComplementCoord S → ZMod 2)).hammingMinDist =
           1 ∧
         c' ∈ subspaceComplementCode S ∧ hammingNorm c' = 1 ∧ c' i' ≠ 0 ∧
         Fintype.card ↥({i'}ᶜ : Set (SubspaceComplementCoord S)) = 2 ∧
         Module.finrank (ZMod 2) (punctureAt (subspaceComplementCode S) i') = 2 ∧
         Module.finrank (ZMod 2) (punctureAt (subspaceComplementCode S) i') ≠ 3 ∧
         (punctureAt (subspaceComplementCode S) i' :
           Set (↥({i'}ᶜ : Set (SubspaceComplementCoord S)) → ZMod 2)).hammingMinDist = 1 ∧
         (punctureAt (subspaceComplementCode S) i' :
           Set (↥({i'}ᶜ : Set (SubspaceComplementCoord S)) → ZMod 2)).hammingMinDist ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro u n d_C
    let C : LinearCode (ZMod 2) (Fin 4) := ⊤
    let c : Fin 4 → ZMod 2 := Pi.single 0 1
    have hc_mem : c ∈ C := Submodule.mem_top
    have hc_wt : hammingNorm c = 1 := hammingNorm_pi_single one_ne_zero
    have hc0 : c ≠ 0 := fun h0 ↦ by simp [c] at h0
    have hCdim : Module.finrank (ZMod 2) C = 4 := by simp [C]
    have hCmin : (C : Set (Fin 4 → ZMod 2)).hammingMinDist = 1 := by
      refine le_antisymm ?_ ?_
      · exact hc_wt ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hc_mem hc0
      · rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm (fun hbot ↦ by
          have : C = ⊥ := Submodule.toAddSubgroup_injective hbot
          rw [this, finrank_bot] at hCdim; omega)]
        exact fun x _ hx0 ↦ Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hx0)
    have hcard_p : Fintype.card ↥({(0 : Fin 4)}ᶜ : Set (Fin 4)) = 3 := by
      rw [Fintype.card_compl_set, Fintype.card_fin]; simp
    have hdim_p : Module.finrank (ZMod 2) (punctureAt C (0 : Fin 4)) = 3 := by
      have h := finrank_punctureAt_add_one_of_single_mem C (i := (0 : Fin 4)) Submodule.mem_top
      omega
    let j₁ : ↥({(0 : Fin 4)}ᶜ : Set (Fin 4)) := ⟨1, by decide⟩
    let c₁ : ↥({(0 : Fin 4)}ᶜ : Set (Fin 4)) → ZMod 2 := Pi.single j₁ 1
    have hc₁_mem : c₁ ∈ punctureAt C (0 : Fin 4) := by
      refine mem_punctureAt.mpr ⟨Pi.single (1 : Fin 4) (1 : ZMod 2), Submodule.mem_top, fun j ↦ ?_⟩
      by_cases hj : j = j₁
      · subst hj; simp [c₁, j₁]
      · have hj1 : j.1 ≠ (1 : Fin 4) := fun h ↦ hj (Subtype.ext h)
        simp [c₁, hj, hj1]
    have hc₁_wt : hammingNorm c₁ = 1 := hammingNorm_pi_single one_ne_zero
    have hc₁0 : c₁ ≠ 0 := fun h0 ↦ by simp [c₁] at h0
    have hmin_p : (punctureAt C (0 : Fin 4) :
        Set (↥({(0 : Fin 4)}ᶜ : Set (Fin 4)) → ZMod 2)).hammingMinDist = 1 := by
      refine le_antisymm (hc₁_wt ▸ Set.hammingMinDist_le_hammingNorm (punctureAt C 0).zero_mem
        hc₁_mem hc₁0) ?_
      rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm (fun hbot ↦ by
        have : punctureAt C (0 : Fin 4) = ⊥ := Submodule.toAddSubgroup_injective hbot
        rw [this, finrank_bot] at hdim_p; omega)]
      exact fun x _ hx0 ↦ Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hx0)
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u], rfl, rfl,
      fun i ↦ by fin_cases i <;> decide, by dsimp only [n, u]; decide,
      by dsimp only [d_C, u]; decide, C, c, 0, hCdim, hCmin, hc_mem, hc_wt, by simp [c],
      hcard_p, hdim_p, by omega, hmin_p, by omega⟩
  · intro u' n' d'
    let S0 : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
      Submodule.pi Set.univ fun t : Fin 3 ↦ if t = 0 then ⊤ else ⊥
    let S1 : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
      Submodule.pi Set.univ fun t : Fin 3 ↦ if t = 0 then ⊥ else ⊤
    let S : Fin 2 → Submodule (ZMod 2) (Fin 3 → ZMod 2) := ![S0, S1]
    have hS0_span : S0 = Submodule.span (ZMod 2) {Pi.single (0 : Fin 3) (1 : ZMod 2)} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (Submodule.mem_pi.mpr fun t _ ↦ by by_cases ht : t = 0 <;> simp [ht])))
      intro x hx
      have hx_eq : x = x 0 • Pi.single (0 : Fin 3) (1 : ZMod 2) := by
        ext t; by_cases ht : t = 0
        · subst ht; simp
        · have hm := Submodule.mem_pi.mp hx t (Set.mem_univ t)
          simp only [ht, ↓reduceIte, Submodule.mem_bot] at hm; simp [ht, hm]
      rw [hx_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hS0_dim : Module.finrank (ZMod 2) S0 = 1 := by
      rw [hS0_span]; exact finrank_span_singleton (by decide)
    have hS1_ker : S1 = LinearMap.ker (LinearMap.proj (0 : Fin 3) :
        (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
      ext x; simp only [S1, Submodule.mem_pi, Set.mem_univ, forall_true_left, LinearMap.mem_ker,
        LinearMap.proj_apply]
      exact ⟨fun h ↦ by simpa using h 0, fun h t ↦ by by_cases ht : t = 0 <;> simp [ht, h]⟩
    have hS1_dim : Module.finrank (ZMod 2) S1 = 2 := by
      have hrange : LinearMap.range (LinearMap.proj (0 : Fin 3) :
          (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2) = ⊤ :=
        LinearMap.range_eq_top.mpr fun r ↦ ⟨Pi.single 0 r, by simp⟩
      have hsum := LinearMap.finrank_range_add_finrank_ker
        (LinearMap.proj (0 : Fin 3) : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2)
      rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_self, ← hS1_ker] at hsum
      omega
    have hdisj : Pairwise (fun a b ↦ Disjoint (S a) (S b)) := fun a b hab ↦ by
      have h01 : Disjoint S0 S1 := by
        rw [Submodule.disjoint_def]; intro x hx0 hx1; ext t; by_cases ht : t = 0
        · have hm := Submodule.mem_pi.mp hx1 0 (Set.mem_univ 0)
          simp only [↓reduceIte, Submodule.mem_bot] at hm; simpa [ht] using hm
        · have hm := Submodule.mem_pi.mp hx0 t (Set.mem_univ t)
          simp only [ht, ↓reduceIte, Submodule.mem_bot] at hm; exact hm
      fin_cases a <;> fin_cases b <;> simp_all [S, Disjoint.symm]
    have hSdim : ∀ a : Fin 2, Module.finrank (ZMod 2) (S a) = u' a := fun a ↦ by
      fin_cases a
      · exact hS0_dim
      · exact hS1_dim
    have hcard : Fintype.card (SubspaceComplementCoord S) = 3 := by
      have hc := card_subspaceComplementCoord hdisj
      rw [ZMod.card, Fin.sum_univ_two, hSdim 0, hSdim 1] at hc
      change Fintype.card (SubspaceComplementCoord S) + ((2 ^ 1 - 1) + (2 ^ 2 - 1)) = 2 ^ 3 - 1
        at hc
      omega
    have hv_mem : ∀ v : Fin 3 → ZMod 2, v 0 = 1 → (v 1 = 1 ∨ v 2 = 1) →
        v ≠ 0 ∧ ∀ i : Fin 2, v ∉ S i := fun v hv0 hv12 ↦
      ⟨fun h0 ↦ one_ne_zero (hv0 ▸ congrFun h0 0), fun i ↦ by
        fin_cases i
        · intro hmem; rcases hv12 with h1 | h2
          · have hm := Submodule.mem_pi.mp hmem 1 (Set.mem_univ 1); simp [h1] at hm
          · have hm := Submodule.mem_pi.mp hmem 2 (Set.mem_univ 2); simp [h2] at hm
        · intro hmem; have hm := Submodule.mem_pi.mp hmem 0 (Set.mem_univ 0); simp [hv0] at hm⟩
    let v₀ : SubspaceComplementCoord S := ⟨![1, 1, 0], hv_mem _ rfl (Or.inl rfl)⟩
    let v₁ : SubspaceComplementCoord S := ⟨![1, 0, 1], hv_mem _ rfl (Or.inr rfl)⟩
    let v₂ : SubspaceComplementCoord S := ⟨![1, 1, 1], hv_mem _ rfl (Or.inl rfl)⟩
    have hv_cases : ∀ v : SubspaceComplementCoord S, v = v₀ ∨ v = v₁ ∨ v = v₂ := fun v ↦ by
      have hv1 : v.1 ∉ S 1 := v.2.2 1
      have hv0 : v.1 ∉ S 0 := v.2.2 0
      have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> [left; right] <;> rfl
      have h0 : v.1 0 = 1 := by
        rcases hz2 (v.1 0) with h | h
        · exfalso; apply hv1; refine Submodule.mem_pi.mpr fun t _ ↦ ?_
          by_cases ht : t = 0 <;> simp [ht, h]
        · exact h
      have h12 : ¬ (v.1 1 = 0 ∧ v.1 2 = 0) := fun ⟨h1, h2⟩ ↦
        hv0 <| Submodule.mem_pi.mpr fun t _ ↦ by fin_cases t <;> simp [h1, h2]
      rcases hz2 (v.1 1) with h1 | h1 <;> rcases hz2 (v.1 2) with h2 | h2
      · exact absurd ⟨h1, h2⟩ h12
      · exact Or.inr (Or.inl (Subtype.ext (funext fun t ↦ by
          fin_cases t <;> simp [v₁, h0, h1, h2])))
      · exact Or.inl (Subtype.ext (funext fun t ↦ by fin_cases t <;> simp [v₀, h0, h1, h2]))
      · exact Or.inr (Or.inr (Subtype.ext (funext fun t ↦ by
          fin_cases t <;> simp [v₂, h0, h1, h2])))
    have hv0_val : v₀.1 = ![1, 1, 0] := rfl
    have hv1_val : v₁.1 = ![1, 0, 1] := rfl
    have hv2_val : v₂.1 = ![1, 1, 1] := rfl
    have hCtop : subspaceComplementCode S = ⊤ := by
      rw [subspaceComplementCode_def, LinearMap.range_eq_top]
      intro y
      refine ⟨![y v₀ + y v₁ + y v₂, y v₁ + y v₂, y v₀ + y v₂], funext fun v ↦ ?_⟩
      have h2 : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
      rcases hv_cases v with rfl | rfl | rfl
      · rw [subspaceComplementEvalMap_apply, hv0_val, dotProduct, Fin.sum_univ_three]
        change (y v₀ + y v₁ + y v₂) * 1 + (y v₁ + y v₂) * 1 + (y v₀ + y v₂) * 0 = y v₀
        calc (y v₀ + y v₁ + y v₂) * 1 + (y v₁ + y v₂) * 1 + (y v₀ + y v₂) * 0
            = y v₀ + (y v₁ + y v₁) + (y v₂ + y v₂) := by ring
          _ = y v₀ := by rw [h2 (y v₁), h2 (y v₂), add_zero, add_zero]
      · rw [subspaceComplementEvalMap_apply, hv1_val, dotProduct, Fin.sum_univ_three]
        change (y v₀ + y v₁ + y v₂) * 1 + (y v₁ + y v₂) * 0 + (y v₀ + y v₂) * 1 = y v₁
        calc (y v₀ + y v₁ + y v₂) * 1 + (y v₁ + y v₂) * 0 + (y v₀ + y v₂) * 1
            = (y v₀ + y v₀) + (y v₂ + y v₂) + y v₁ := by ring
          _ = y v₁ := by rw [h2 (y v₀), h2 (y v₂), zero_add, zero_add]
      · rw [subspaceComplementEvalMap_apply, hv2_val, dotProduct, Fin.sum_univ_three]
        change (y v₀ + y v₁ + y v₂) * 1 + (y v₁ + y v₂) * 1 + (y v₀ + y v₂) * 1 = y v₂
        calc (y v₀ + y v₁ + y v₂) * 1 + (y v₁ + y v₂) * 1 + (y v₀ + y v₂) * 1
            = (y v₀ + y v₀) + (y v₁ + y v₁) + (y v₂ + y v₂) + y v₂ := by ring
          _ = y v₂ := by rw [h2 (y v₀), h2 (y v₁), h2 (y v₂), zero_add, zero_add, zero_add]
    have hCdim : Module.finrank (ZMod 2) (subspaceComplementCode S) = 3 := by
      rw [hCtop, finrank_top, Module.finrank_fintype_fun_eq_card, hcard]
    let c' : SubspaceComplementCoord S → ZMod 2 := Pi.single v₀ 1
    have hc'_mem : c' ∈ subspaceComplementCode S := by rw [hCtop]; exact Submodule.mem_top
    have hc'_wt : hammingNorm c' = 1 := hammingNorm_pi_single one_ne_zero
    have hc'0 : c' ≠ 0 := fun h0 ↦ by simp [c'] at h0
    have hCmin : (subspaceComplementCode S :
        Set (SubspaceComplementCoord S → ZMod 2)).hammingMinDist = 1 := by
      refine le_antisymm ((Set.hammingMinDist_le_hammingNorm
        (subspaceComplementCode S).zero_mem hc'_mem hc'0).trans_eq hc'_wt) ?_
      rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm (fun hbot ↦ by
        have : subspaceComplementCode S = ⊥ := Submodule.toAddSubgroup_injective hbot
        rw [this, finrank_bot] at hCdim; omega)]
      exact fun x _ hx0 ↦ Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hx0)
    have hv₁_ne : v₁ ≠ v₀ := fun h ↦ by
      have h1 := congrFun (congrArg Subtype.val h) (1 : Fin 3)
      rw [hv1_val, hv0_val] at h1
      exact one_ne_zero h1.symm
    have hcard_p : Fintype.card ↥({v₀}ᶜ : Set (SubspaceComplementCoord S)) = 2 := by
      rw [Fintype.card_compl_set, hcard]; simp
    have hdim_p : Module.finrank (ZMod 2) (punctureAt (subspaceComplementCode S) v₀) = 2 := by
      have h := finrank_punctureAt_add_one_of_single_mem (subspaceComplementCode S) (i := v₀)
        (by rw [hCtop]; exact Submodule.mem_top)
      omega
    let j₁ : ↥({v₀}ᶜ : Set (SubspaceComplementCoord S)) := ⟨v₁, hv₁_ne⟩
    let c₁ : ↥({v₀}ᶜ : Set (SubspaceComplementCoord S)) → ZMod 2 := Pi.single j₁ 1
    have hc₁_mem : c₁ ∈ punctureAt (subspaceComplementCode S) v₀ := by
      refine mem_punctureAt.mpr ⟨Pi.single v₁ (1 : ZMod 2),
        by rw [hCtop]; exact Submodule.mem_top, fun j ↦ ?_⟩
      by_cases hj : j = j₁
      · subst hj; simp [c₁, j₁]
      · have hj1 : j.1 ≠ v₁ := fun h ↦ hj (Subtype.ext h)
        simp [c₁, hj, hj1]
    have hc₁_wt : hammingNorm c₁ = 1 := hammingNorm_pi_single one_ne_zero
    have hc₁0 : c₁ ≠ 0 := fun h0 ↦ by simp [c₁] at h0
    have hmin_p : (punctureAt (subspaceComplementCode S) v₀ :
        Set (↥({v₀}ᶜ : Set (SubspaceComplementCoord S)) → ZMod 2)).hammingMinDist = 1 := by
      refine le_antisymm ((Set.hammingMinDist_le_hammingNorm
        (punctureAt (subspaceComplementCode S) v₀).zero_mem hc₁_mem hc₁0).trans_eq hc₁_wt) ?_
      rw [← Submodule.coe_toAddSubgroup, Set.le_hammingMinDist_iff_hammingNorm (fun hbot ↦ by
        have : punctureAt (subspaceComplementCode S) v₀ = ⊥ :=
          Submodule.toAddSubgroup_injective hbot
        rw [this, finrank_bot] at hdim_p; omega)]
      exact fun x _ hx0 ↦ Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr hx0)
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [u'], rfl, rfl,
      fun i ↦ by fin_cases i <;> decide, by dsimp only [n', u']; decide,
      by dsimp only [d', u']; decide, S, c', v₀, hdisj, hSdim, hcard, hCdim, hCmin, hc'_mem,
      hc'_wt, by simp [c'], hcard_p, hdim_p, by omega, hmin_p, by omega⟩

/-- Concrete non-vacuity witnesses for Theorem 12(1) and Theorem 12(2): `[7,3,4]_2 -> [6,3,3]_2`
(defect `0`) and `[7,3,4]_3 -> [6,3,3]_3` (defect `1`). -/
theorem punctured_griesmer_witnesses :
    (∃ (C : LinearCode (ZMod 2) (Fin 7)) (c : Fin 7 → ZMod 2) (i : Fin 7),
      Module.finrank (ZMod 2) C = 3 ∧ (C : Set (Fin 7 → ZMod 2)).hammingMinDist = 4 ∧
      7 = griesmerBound 2 3 4 ∧ c ∈ C ∧ hammingNorm c = 4 ∧ c i ≠ 0 ∧
      Fintype.card ↥({i}ᶜ : Set (Fin 7)) = 6 ∧ Module.finrank (ZMod 2) (punctureAt C i) = 3 ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin 7)) → ZMod 2)).hammingMinDist = 3 ∧
      griesmerDefect 2 3 3 6 = 0 ∧ IsOptimalCodeParams (ZMod 2) 6 3 3) ∧
    (∃ (C : LinearCode (ZMod 3) (Fin 7)) (c : Fin 7 → ZMod 3) (i : Fin 7),
      Module.finrank (ZMod 3) C = 3 ∧ (C : Set (Fin 7 → ZMod 3)).hammingMinDist = 4 ∧
      7 = griesmerBound 3 3 4 ∧ c ∈ C ∧ hammingNorm c = 4 ∧ c i ≠ 0 ∧
      Fintype.card ↥({i}ᶜ : Set (Fin 7)) = 6 ∧ Module.finrank (ZMod 3) (punctureAt C i) = 3 ∧
      (punctureAt C i : Set (↥({i}ᶜ : Set (Fin 7)) → ZMod 3)).hammingMinDist = 3 ∧
      griesmerDefect 3 3 3 6 = 1 ∧ IsOptimalCodeParams (ZMod 3) 6 3 3) := by
  have hq2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hq3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3; refine ⟨?_, ?_⟩
  · obtain ⟨hcard, hfinrank, hdist_ge, -, -⟩ := subspaceComplementCode_params (F := ZMod 2) (k := 3)
      (h := 0) (S := Fin.elim0) (by decide) (fun i ↦ i.elim0) (fun i ↦ i.elim0) (by simp [hq2])
    have hlen : Fintype.card (SubspaceComplementCoord (Fin.elim0 : Fin 0 →
        Submodule (ZMod 2) (Fin 3 → ZMod 2))) = 7 := by rw [hcard, hq2]; simp
    have hgr : 7 = griesmerBound 2 3 4 := by
      rw [griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]; decide
    obtain ⟨C, c, i, hCdim, hCmin, hc, hcw, hci⟩ := reindex_griesmer_minWeight_coord (k := 3)
      (d := 4) (by decide) (by decide) (subspaceComplementCode (Fin.elim0 : Fin 0 →
        Submodule (ZMod 2) (Fin 3 → ZMod 2))) hlen hfinrank
      (fun y hy hy0 ↦ by simpa [hq2] using hdist_ge y hy hy0) (by rwa [hq2])
    have ht := theorem_twelve_part1 (F := ZMod 2) (n := 7) (k := 3) (d' := 2) (by decide)
      (by rw [hq2]; decide) C hCdim (by rwa [hq2]) (by rwa [hq2]) hc (by rwa [hq2]) hci
    rw [hq2] at ht; exact ⟨C, c, i, hCdim, hCmin, hgr, hc, hcw, hci, ht.1, ht.2.1, ht.2.2.1,
      ht.2.2.2.2.1, ht.2.2.2.2.2⟩
  · obtain ⟨S, hdisj, hS0, hS1⟩ := exists_pairwise_disjoint_plane_and_lines (F := ZMod 3) (r := 2)
      (by rw [hq3]; decide)
    have hSdim : ∀ j : Fin 3, Module.finrank (ZMod 3) (S j) = if j = 0 then 2 else 1 := fun j ↦ by
      fin_cases j <;>
        [simpa using hS0; simpa using hS1 ⟨0, by decide⟩; simpa using hS1 ⟨1, by decide⟩]
    obtain ⟨hcard, hfinrank, hdist_ge, -, -, -⟩ := subgroupComplementCode_params (by decide : 1 ≤ 3)
      (⊥ : Subgroup (ZMod 3)ˣ) hdisj (fun j ↦ by rw [hSdim j]; split_ifs <;> decide)
      (by rw [hq3, Fin.sum_univ_three, hSdim 0, hSdim 1, hSdim 2]; decide)
    have hbot : Nat.card (⊥ : Subgroup (ZMod 3)ˣ) = 1 := by simp
    have hs3_3 : qarySimplexLength 3 3 = 13 := by rw [qarySimplexLength_three]; decide
    have hs3_2 : qarySimplexLength 3 2 = 4 := by rw [qarySimplexLength_three]; decide
    have hgr : 7 = griesmerBound 3 3 4 := by
      rw [griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]; decide
    obtain ⟨C, c, i, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := zmod_puncture_part2_aux 3
      (subgroupComplementCode (⊥ : Subgroup (ZMod 3)ˣ) S) (n := 7) (k := 3) (d' := 1) (by decide)
      (by decide) (by
        rw [hcard, hbot, one_mul, hq3, hs3_3, Fin.sum_univ_three, hSdim 0, hSdim 1, hSdim 2]
        simp [qarySimplexLength_one, hs3_2])
      hfinrank (fun y hy hy0 ↦ by
        have h := hdist_ge y hy hy0
        rw [hbot, one_mul, hq3, Fin.sum_univ_three, hSdim 0, hSdim 1, hSdim 2] at h; simpa using h)
      hgr
    exact ⟨C, c, i, h1, h2, hgr, h3, h4, h5, h6, h7, h8, by
      rw [griesmerDefect_def, griesmerBound_def]; simp only [sum_range_succ, sum_range_zero]
      decide, h9⟩

end FiniteFieldFacts

end Papers.arxiv_2406_10825
