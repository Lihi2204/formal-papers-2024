module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi--Qiang Chen, Yuchen Ding, "On a problem
   of Nathanson on non-minimal additive complements", arXiv:2407.04388,
   https://arxiv.org/abs/2407.04388. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04388.GapCriterion

import Mathlib.Data.Int.Interval

/-!
# Examples and Sharpness of the Gap Criterion (`arXiv:2407.04388`, Section 1)

Formalization of Example 1 (demonstrating a subset of $\mathbb{Z}^+$ without a minimal additive
complement that falls outside both parts of Chen–Yang's Theorem B) and Remark 1 together with the
Kiss–Sándor–Yang remark (demonstrating that the bounded-interval-count condition in Theorem 1
cannot be omitted).

## Main declarations

- `Papers.arxiv_2407_04388.example1Set`, `Papers.arxiv_2407_04388.example1Set_def`:
  the set $W = \{1\} \cup \bigcup_{k \ge 4} [2^k + 9, 2^{k+1})$.
- `Papers.arxiv_2407_04388.example1_complement_eq`:
  $\mathbb{Z}^+ \setminus W = \bigcup_{k \ge 1} [2^k, 2^k + 8]$.
- `Papers.arxiv_2407_04388.example1_gap_bounds`: gap bounds $\limsup (w_{i+1} - w_i) \le 10$,
  $\liminf (\overline{w_{i+1}} - \overline{w_i}) \le 1$, and witnessing subsequence
  $\overline{w_{i_k}} = 2^{k+4} + 8$ with interval counts equal to `8`.
- `Papers.arxiv_2407_04388.example1_not_hasMinimalAddComplement`:
  `¬ MinimalComplement.HasMinimalAddComplement example1Set`.
- `Papers.arxiv_2407_04388.theorem1_implies_limsup_complement_gaps_eq_top`: unbounded subsequence
  gaps force $\limsup_i (\overline{w_{i+1}} - \overline{w_i}) = \infty$.
- `Papers.arxiv_2407_04388.remark1Set`, `Papers.arxiv_2407_04388.remark1Set_def`:
  the set $\bigcup_{k=0}^{\infty} [10^k, 2 \cdot 10^k]$.
- `Papers.arxiv_2407_04388.remark1_sharpness`: verifies that `remark1Set` satisfies
  $\overline{w_{i_t+1}} - \overline{w_{i_t}} \to +\infty$,
  $\limsup_i (\overline{w_{i+1}} - \overline{w_i}) = \infty$, and
  $\limsup_t |\overline{W} \cap (\overline{w_{i_t}}, \overline{w_{i_{t+1}}})| = \infty$, yet
  $\limsup_i (w_{i+1} - w_i) = \infty$ and `MinimalComplement.HasMinimalAddComplement remark1Set`.
- `Papers.arxiv_2407_04388.remark1Set_hasMinimalAddComplement`:
  `MinimalComplement.HasMinimalAddComplement remark1Set`.

## Source correspondence

All references are to `main.tex` (`arXiv:2407.04388`, submitted
2024-07-05):
- Section 1 (Kiss–Sándor–Yang remark, lines 157–165): `Papers.arxiv_2407_04388.remark1Set`,
  `Papers.arxiv_2407_04388.remark1_sharpness`.
- Section 1 (`Example 1`, lines 190–214): `Papers.arxiv_2407_04388.example1Set`,
  `Papers.arxiv_2407_04388.example1_complement_eq`,
  `Papers.arxiv_2407_04388.example1_gap_bounds`,
  `Papers.arxiv_2407_04388.example1_not_hasMinimalAddComplement`.
- Section 1 (`Remark 1`, lines 216–231):
  `Papers.arxiv_2407_04388.theorem1_implies_limsup_complement_gaps_eq_top`,
  `Papers.arxiv_2407_04388.remark1Set`, `Papers.arxiv_2407_04388.remark1_sharpness`,
  `Papers.arxiv_2407_04388.remark1Set_hasMinimalAddComplement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_04388

/-! ### 1. Dyadic-interval example -/

section Example1

/-- The dyadic-interval subset $\{1\} \cup \bigcup_{k \ge 4} [2^k + 9, 2^{k+1})$ of $\mathbb{Z}$. -/
def example1Set : Set ℤ :=
  {1} ∪ ⋃ k ∈ Set.Ici (4 : ℕ), Set.Ico ((2 : ℤ) ^ k + 9) ((2 : ℤ) ^ (k + 1))

/-- Definitional unfolding of `example1Set`. -/
theorem example1Set_def :
    example1Set = {1} ∪ ⋃ k ∈ Set.Ici (4 : ℕ), Set.Ico ((2 : ℤ) ^ k + 9) ((2 : ℤ) ^ (k + 1)) :=
  rfl

private lemma two_pow_ge_one (k : ℕ) : (1 : ℤ) ≤ (2 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

private lemma two_pow_mono : Monotone (fun k : ℕ ↦ (2 : ℤ) ^ k) := by
  intro a b hab
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 : (2 : ℤ) ^ a ≤ (2 : ℤ) ^ b := ih (Nat.lt_succ_iff.mp hlt)
      dsimp only
      rw [pow_succ]
      have hpos := two_pow_ge_one b
      omega

private lemma two_pow_strictMono : StrictMono (fun k : ℕ ↦ (2 : ℤ) ^ k) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [pow_succ]
    have hpos := two_pow_ge_one k
    omega

private lemma two_pow_ge_16 {k : ℕ} (hk : 4 ≤ k) : (16 : ℤ) ≤ (2 : ℤ) ^ k := by
  have h : (2 : ℤ) ^ 4 ≤ (2 : ℤ) ^ k := two_pow_mono hk
  have h4 : (2 : ℤ) ^ 4 = 16 := by decide
  omega

private lemma nat_le_two_pow (n : ℕ) : (n : ℤ) < (2 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos := two_pow_ge_one n
    omega

private lemma exists_two_pow_interval {n : ℕ} (hn : 16 ≤ n) :
    ∃ k : ℕ, 4 ≤ k ∧ (2 : ℤ) ^ k ≤ (n : ℤ) ∧ (n : ℤ) < (2 : ℤ) ^ (k + 1) := by
  have hnat : ∃ k : ℕ, 4 ≤ k ∧ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n 32 with h32 | h32
      · exact ⟨4, le_rfl, by omega, by omega⟩
      · obtain ⟨k, hk4, hklo, hkhi⟩ := ih (n / 2) (by omega) (by omega)
        refine ⟨k + 1, by omega, ?_, ?_⟩
        · have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
          omega
        · have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) * 2 := pow_succ _ _
          omega
  obtain ⟨k, hk4, hklo, hkhi⟩ := hnat
  exact ⟨k, hk4, by exact_mod_cast hklo, by exact_mod_cast hkhi⟩

/-- Exact description of the positive complement `{n : ℤ | 0 < n} \ example1Set`. -/
theorem example1_complement_eq :
    {n : ℤ | 0 < n} \ example1Set =
      ⋃ k ∈ Set.Ici (1 : ℕ), Set.Icc ((2 : ℤ) ^ k) ((2 : ℤ) ^ k + 8) := by
  ext n
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, example1Set_def, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ici, Set.mem_Ico, Set.mem_Icc,
    not_or, not_exists, not_and, not_lt]
  constructor
  · rintro ⟨hn_pos, hn_ne1, hn_not_ico⟩
    have hn2 : 2 ≤ n := by omega
    rcases le_or_gt n 16 with hn16 | hn16
    · by_cases hn10 : n ≤ 10
      · have h21 : (2 : ℤ) ^ 1 = 2 := by decide
        exact ⟨1, le_rfl, by omega, by omega⟩
      · by_cases hn12 : n ≤ 12
        · have h22 : (2 : ℤ) ^ 2 = 4 := by decide
          exact ⟨2, by decide, by omega, by omega⟩
        · have h23 : (2 : ℤ) ^ 3 = 8 := by decide
          exact ⟨3, by decide, by omega, by omega⟩
    · obtain ⟨k, hk4, hk_lo, hk_hi⟩ := exists_two_pow_interval (by omega : 16 ≤ n.toNat)
      have hn_eq : (n.toNat : ℤ) = n := by omega
      rw [hn_eq] at hk_lo hk_hi
      have hnot_lo : ¬ (2 : ℤ) ^ k + 9 ≤ n := by
        intro hge
        exact absurd hk_hi (not_lt.mpr (hn_not_ico k hk4 hge))
      exact ⟨k, by omega, hk_lo, by omega⟩
  · rintro ⟨k, hk1, hk_lo, hk_hi⟩
    have hpos_k := two_pow_ge_one k
    have h21 : (2 : ℤ) ^ 1 = 2 := by decide
    have h2_k : (2 : ℤ) ≤ (2 : ℤ) ^ k := (two_pow_mono hk1).trans_eq' h21.symm
    refine ⟨by omega, by omega, fun j _ hj_lo ↦ ?_⟩
    rcases le_or_gt k j with hkj | hjk
    · have hpow : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ j := two_pow_mono hkj
      omega
    · have hpow : (2 : ℤ) ^ (j + 1) ≤ (2 : ℤ) ^ k := two_pow_mono hjk
      omega

private lemma strictMono_succ_le_of_lt_mem {f : ℕ → ℤ} {S : Set ℤ}
    (hf : StrictMono f) (hSr : Set.range f = S) {i : ℕ} {x : ℤ}
    (hx : x ∈ S) (hfx : f i < x) : f (i + 1) ≤ x := by
  rw [← hSr] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hf.monotone (hf.lt_iff_lt.mp hfx)

private lemma mem_example1Set_ge_one {x : ℤ} (hx : x ∈ example1Set) : 1 ≤ x := by
  rw [example1Set_def] at hx
  rcases hx with rfl | hmem
  · exact le_rfl
  · simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_Ico] at hmem
    obtain ⟨k, hk4, hlo, _⟩ := hmem
    have h16 := two_pow_ge_16 hk4
    omega

private lemma example1Set_enum_zero {w : ℕ → ℤ}
    (hw : StrictMono w) (hWr : Set.range w = example1Set) : w 0 = 1 := by
  have h1 : (1 : ℤ) ∈ example1Set := by rw [example1Set_def]; exact Or.inl rfl
  rw [← hWr] at h1
  obtain ⟨j, hj⟩ := h1
  have hge : 1 ≤ w 0 := mem_example1Set_ge_one (hWr ▸ Set.mem_range_self 0)
  have hle : w 0 ≤ 1 := hj ▸ hw.monotone (Nat.zero_le j)
  omega

/-- Gap bounds for `example1Set` and its positive complement:
$\limsup_{i \to \infty} (w_{i+1} - w_i) \le 10$ and
$\liminf_{i \to \infty} (\overline{w_{i+1}} - \overline{w_i}) \le 1$ (measured in `ℕ∞` via
`.natAbs`, lossless since `w` and `wbar` are strictly increasing), together with a witnessing
subsequence `wbar (idx k) = 2 ^ (k + 4) + 8` satisfying `wbar (idx k + 1) - wbar (idx k) → +∞`
and having `8` complement elements strictly between `wbar (idx k)` and `wbar (idx (k + 1))`. -/
theorem example1_gap_bounds {w wbar : ℕ → ℤ}
    (hw : StrictMono w) (hWr : Set.range w = example1Set)
    (hwbar : StrictMono wbar)
    (hWbar : Set.range wbar = {n : ℤ | 0 < n} \ example1Set) :
    (Filter.limsup (fun i : ℕ ↦ ((w (i + 1) - w i).natAbs : ENat)) Filter.atTop ≤ 10) ∧
      (Filter.liminf (fun i : ℕ ↦ ((wbar (i + 1) - wbar i).natAbs : ENat))
        Filter.atTop ≤ 1) ∧
      ∃ idx : ℕ → ℕ, StrictMono idx ∧
        (∀ k : ℕ, wbar (idx k) = (2 : ℤ) ^ (k + 4) + 8) ∧
        Filter.Tendsto (fun k ↦ wbar (idx k + 1) - wbar (idx k))
          Filter.atTop Filter.atTop ∧
        (∀ k : ℕ, (({n : ℤ | 0 < n} \ example1Set) ∩
          Set.Ioo (wbar (idx k)) (wbar (idx (k + 1)))).encard = 8) := by
  classical
  let Wbar : Set ℤ := {n : ℤ | 0 < n} \ example1Set
  have hw0 : w 0 = 1 := example1Set_enum_zero hw hWr
  have hlimsup :
      Filter.limsup (fun i : ℕ ↦ ((w (i + 1) - w i).natAbs : ENat)) Filter.atTop ≤ 10 := by
    refine Filter.limsup_le_of_le (h := ?_)
    refine Filter.eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩
    have hwi_gt1 : 1 < w i := hw0 ▸ hw hi
    have hwi_mem : w i ∈ example1Set := hWr ▸ Set.mem_range_self i
    rw [example1Set_def] at hwi_mem
    rcases hwi_mem with h1 | hmem
    · exfalso
      rw [Set.mem_singleton_iff] at h1
      omega
    · simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_Ico] at hmem
      obtain ⟨k, hk4, hlo, hhi⟩ := hmem
      have hstep_le : w (i + 1) ≤ w i + 10 := by
        by_cases hlast : w i + 1 < (2 : ℤ) ^ (k + 1)
        · have hnext_mem : w i + 1 ∈ example1Set := by
            rw [example1Set_def]
            exact Or.inr (Set.mem_biUnion hk4 ⟨by omega, hlast⟩)
          have hle := strictMono_succ_le_of_lt_mem hw hWr (i := i) hnext_mem (by omega)
          omega
        · have hwi_eq : w i + 1 = (2 : ℤ) ^ (k + 1) := by omega
          have hk16 : (16 : ℤ) ≤ (2 : ℤ) ^ (k + 1) := two_pow_ge_16 (by omega)
          have hnext_lt : (2 : ℤ) ^ (k + 1) + 9 < (2 : ℤ) ^ (k + 1 + 1) := by
            have hpow : (2 : ℤ) ^ (k + 1 + 1) = (2 : ℤ) ^ (k + 1) * 2 := pow_succ _ _
            omega
          have hnext_mem : (2 : ℤ) ^ (k + 1) + 9 ∈ example1Set := by
            rw [example1Set_def]
            exact Or.inr (Set.mem_biUnion (by omega : 4 ≤ k + 1) ⟨le_rfl, hnext_lt⟩)
          have hle := strictMono_succ_le_of_lt_mem hw hWr (i := i) hnext_mem (by omega)
          omega
      have hgt : w i < w (i + 1) := hw (Nat.lt_succ_self i)
      have hnat : (w (i + 1) - w i).natAbs ≤ 10 := by omega
      exact_mod_cast hnat
  have hliminf :
      Filter.liminf (fun i : ℕ ↦ ((wbar (i + 1) - wbar i).natAbs : ENat))
        Filter.atTop ≤ 1 := by
    refine Filter.liminf_le_of_frequently_le' ?_
    rw [Filter.frequently_atTop]
    intro N
    let k : ℕ := max 1 (wbar N).toNat + 1
    have hk1 : 1 ≤ k := by omega
    have hpow_gt : wbar N < (2 : ℤ) ^ k := by
      have h1 : (k : ℤ) < (2 : ℤ) ^ k := nat_le_two_pow k
      omega
    have hpow_mem : (2 : ℤ) ^ k ∈ Wbar := by
      change (2 : ℤ) ^ k ∈ {n : ℤ | 0 < n} \ example1Set
      rw [example1_complement_eq]
      exact Set.mem_biUnion hk1 ⟨le_rfl, by omega⟩
    have hpow1_mem : (2 : ℤ) ^ k + 1 ∈ Wbar := by
      change (2 : ℤ) ^ k + 1 ∈ {n : ℤ | 0 < n} \ example1Set
      rw [example1_complement_eq]
      exact Set.mem_biUnion hk1 ⟨by omega, by omega⟩
    have hpow_range : (2 : ℤ) ^ k ∈ Set.range wbar := by
      rw [hWbar]
      exact hpow_mem
    obtain ⟨i, hi_eq⟩ := hpow_range
    have hNi : N ≤ i := (hwbar.lt_iff_lt.mp (hi_eq.symm ▸ hpow_gt)).le
    have hi1_le : wbar (i + 1) ≤ wbar i + 1 := by
      have hmem' : wbar i + 1 ∈ {n : ℤ | 0 < n} \ example1Set := by
        rw [hi_eq]
        exact hpow1_mem
      exact strictMono_succ_le_of_lt_mem hwbar hWbar (i := i) hmem' (lt_add_one _)
    have hgt : wbar i < wbar (i + 1) := hwbar (Nat.lt_succ_self i)
    have hnat : (wbar (i + 1) - wbar i).natAbs ≤ 1 := by omega
    exact ⟨i, hNi, by exact_mod_cast hnat⟩
  have hidx_mem : ∀ k : ℕ, ∃ i : ℕ, wbar i = (2 : ℤ) ^ (k + 4) + 8 := by
    intro k
    have hmem : (2 : ℤ) ^ (k + 4) + 8 ∈ {n : ℤ | 0 < n} \ example1Set := by
      rw [example1_complement_eq]
      exact Set.mem_biUnion (by omega : 1 ≤ k + 4) ⟨by omega, le_rfl⟩
    rw [← hWbar] at hmem
    exact hmem
  choose idx hidx_eq using hidx_mem
  have hidx_mono : StrictMono idx := by
    intro a b hab
    refine hwbar.lt_iff_lt.mp ?_
    rw [hidx_eq a, hidx_eq b]
    have hpow : (2 : ℤ) ^ (a + 4) < (2 : ℤ) ^ (b + 4) := two_pow_strictMono (by omega)
    omega
  have hidx_succ : ∀ k : ℕ, wbar (idx k + 1) = (2 : ℤ) ^ (k + 5) := by
    intro k
    have hpow16 : (16 : ℤ) ≤ (2 : ℤ) ^ (k + 4) := two_pow_ge_16 (by omega)
    have hpow_double : (2 : ℤ) ^ (k + 5) = (2 : ℤ) ^ (k + 4) * 2 := pow_succ _ _
    have hmem_hi : (2 : ℤ) ^ (k + 5) ∈ Wbar := by
      change (2 : ℤ) ^ (k + 5) ∈ {n : ℤ | 0 < n} \ example1Set
      rw [example1_complement_eq]
      exact Set.mem_biUnion (by omega : 1 ≤ k + 5) ⟨le_rfl, by omega⟩
    have hle : wbar (idx k + 1) ≤ (2 : ℤ) ^ (k + 5) :=
      strictMono_succ_le_of_lt_mem hwbar hWbar (i := idx k) hmem_hi (by rw [hidx_eq k]; omega)
    have hgt : wbar (idx k) < wbar (idx k + 1) := hwbar (Nat.lt_succ_self (idx k))
    rw [hidx_eq k] at hgt
    by_contra hne
    have hlt : wbar (idx k + 1) < (2 : ℤ) ^ (k + 5) := lt_of_le_of_ne hle hne
    have hin_W : wbar (idx k + 1) ∈ example1Set := by
      rw [example1Set_def]
      exact Or.inr (Set.mem_biUnion (by omega : 4 ≤ k + 4) ⟨by omega, hlt⟩)
    have hmem_Wbar : wbar (idx k + 1) ∈ {n : ℤ | 0 < n} \ example1Set :=
      hWbar ▸ Set.mem_range_self (idx k + 1)
    exact hmem_Wbar.2 hin_W
  have hgap_tendsto :
      Filter.Tendsto (fun k ↦ wbar (idx k + 1) - wbar (idx k)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨(M + 8).toNat, fun k hk ↦ ?_⟩
    rw [hidx_succ k, hidx_eq k]
    have hpow_double : (2 : ℤ) ^ (k + 5) = (2 : ℤ) ^ (k + 4) * 2 := pow_succ _ _
    have hpow_ge : (k : ℤ) + 4 < (2 : ℤ) ^ (k + 4) := nat_le_two_pow (k + 4)
    omega
  have hencard8 : ∀ k : ℕ,
      (Wbar ∩ Set.Ioo (wbar (idx k)) (wbar (idx (k + 1)))).encard = 8 := by
    intro k
    have hinter : Wbar ∩ Set.Ioo (wbar (idx k)) (wbar (idx (k + 1))) =
        Set.Ico ((2 : ℤ) ^ (k + 5)) ((2 : ℤ) ^ (k + 5) + 8) := by
      rw [hidx_eq k, hidx_eq (k + 1)]
      have hpow16 : (16 : ℤ) ≤ (2 : ℤ) ^ (k + 4) := two_pow_ge_16 (by omega)
      have hpow_double : (2 : ℤ) ^ (k + 5) = (2 : ℤ) ^ (k + 4) * 2 := pow_succ _ _
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico]
      constructor
      · rintro ⟨hxWbar, hxlo, hxhi⟩
        have hnotW : x ∉ example1Set := hxWbar.2
        have hnot_ico : ¬ ((2 : ℤ) ^ (k + 4) + 9 ≤ x ∧ x < (2 : ℤ) ^ (k + 5)) := by
          rintro ⟨h1, h2⟩
          exact hnotW (by
            rw [example1Set_def]
            exact Or.inr (Set.mem_biUnion (by omega : 4 ≤ k + 4) ⟨h1, h2⟩))
        have hx_ge : (2 : ℤ) ^ (k + 5) ≤ x := by omega
        exact ⟨hx_ge, by omega⟩
      · rintro ⟨hxlo, hxhi⟩
        have hxWbar : x ∈ Wbar := by
          change x ∈ {n : ℤ | 0 < n} \ example1Set
          rw [example1_complement_eq]
          exact Set.mem_biUnion (by omega : 1 ≤ k + 5) ⟨hxlo, by omega⟩
        exact ⟨hxWbar, by omega, by omega⟩
    rw [hinter]
    have hcoe : ((Finset.Ico ((2 : ℤ) ^ (k + 5)) ((2 : ℤ) ^ (k + 5) + 8) : Finset ℤ) : Set ℤ) =
        Set.Ico ((2 : ℤ) ^ (k + 5)) ((2 : ℤ) ^ (k + 5) + 8) := by
      ext x
      simp
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, Int.card_Ico]
    simp
  exact ⟨hlimsup, hliminf, idx, hidx_mono, hidx_eq, hgap_tendsto, hencard8⟩

/-- `example1Set` admits no minimal additive complement in `ℤ`. -/
theorem example1_not_hasMinimalAddComplement :
    ¬ MinimalComplement.HasMinimalAddComplement example1Set := by
  have hW_bdd : BddBelow example1Set := ⟨1, fun _ hx ↦ mem_example1Set_ge_one hx⟩
  have hW_unb : ¬ BddAbove example1Set := by
    rintro ⟨M, hM⟩
    let k : ℕ := max 4 (M.toNat + 1)
    have hk4 : 4 ≤ k := le_max_left _ _
    have hmem : (2 : ℤ) ^ k + 9 ∈ example1Set := by
      rw [example1Set_def]
      refine Or.inr (Set.mem_biUnion hk4 ⟨le_rfl, ?_⟩)
      have hk16 : (16 : ℤ) ≤ (2 : ℤ) ^ k := two_pow_ge_16 hk4
      have hpow : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * 2 := pow_succ _ _
      omega
    have hgt : M < (2 : ℤ) ^ k + 9 := by
      have hk_gt : (k : ℤ) < (2 : ℤ) ^ k := nat_le_two_pow k
      omega
    exact absurd (hM hmem) (not_le.mpr hgt)
  let Wbar : Set ℤ := {n : ℤ | 0 < n} \ example1Set
  have hWbar_bdd : BddBelow Wbar := ⟨1, fun _ hx ↦ hx.1⟩
  have hWbar_unb : ¬ BddAbove Wbar := by
    rintro ⟨M, hM⟩
    let k : ℕ := max 1 (M.toNat + 1)
    have hk1 : 1 ≤ k := le_max_left _ _
    have hmem : (2 : ℤ) ^ k ∈ Wbar := by
      change (2 : ℤ) ^ k ∈ {n : ℤ | 0 < n} \ example1Set
      rw [example1_complement_eq]
      exact Set.mem_biUnion hk1 ⟨le_rfl, by omega⟩
    have hgt : M < (2 : ℤ) ^ k := by
      have hk_gt : (k : ℤ) < (2 : ℤ) ^ k := nat_le_two_pow k
      omega
    exact absurd (hM hmem) (not_le.mpr hgt)
  have hW_inf : example1Set.Infinite := fun hfin ↦ hW_unb hfin.bddAbove
  have hWbar_inf : Wbar.Infinite := fun hfin ↦ hWbar_unb hfin.bddAbove
  have hw : StrictMono (PaperLib.MinimalAddComplement.enumInt example1Set) :=
    PaperLib.MinimalAddComplement.enumInt_strictMono hW_bdd hW_inf
  have hWr : Set.range (PaperLib.MinimalAddComplement.enumInt example1Set) = example1Set :=
    PaperLib.MinimalAddComplement.range_enumInt hW_bdd hW_inf
  have hwbar : StrictMono (PaperLib.MinimalAddComplement.enumInt Wbar) :=
    PaperLib.MinimalAddComplement.enumInt_strictMono hWbar_bdd hWbar_inf
  have hWbar : Set.range (PaperLib.MinimalAddComplement.enumInt Wbar) =
      {n : ℤ | 0 < n} \ example1Set :=
    PaperLib.MinimalAddComplement.range_enumInt hWbar_bdd hWbar_inf
  have hw0 : PaperLib.MinimalAddComplement.enumInt example1Set 0 = 1 :=
    example1Set_enum_zero hw hWr
  obtain ⟨_, _, idx, hidx, _, hgap, hencard⟩ := example1_gap_bounds hw hWr hwbar hWbar
  have hcard : Filter.limsup (fun t ↦
      (({n : ℤ | 0 < n} \ example1Set) ∩
        Set.Ioo (PaperLib.MinimalAddComplement.enumInt Wbar (idx t))
          (PaperLib.MinimalAddComplement.enumInt Wbar (idx (t + 1)))).encard)
      Filter.atTop < ⊤ := by
    have hle : Filter.limsup (fun t ↦
        (({n : ℤ | 0 < n} \ example1Set) ∩
          Set.Ioo (PaperLib.MinimalAddComplement.enumInt Wbar (idx t))
            (PaperLib.MinimalAddComplement.enumInt Wbar (idx (t + 1)))).encard)
        Filter.atTop ≤ 8 :=
      Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun k ↦ (hencard k).le)
    exact hle.trans_lt (ENat.natCast_lt_top 8)
  exact chen_ding_theorem1 hw hw0 hWr hwbar hWbar hidx hgap hcard

end Example1

/-! ### 2. Sharpness of the gap criterion -/

section Remark1

/-- If `wbar : ℕ → ℤ` is strictly increasing and admits a strictly increasing subsequence
`idx : ℕ → ℕ` along which `wbar (idx t + 1) - wbar (idx t) → +∞`, then the full consecutive gap
sequence satisfies `Filter.limsup (fun i ↦ ((wbar (i + 1) - wbar i).natAbs : ENat)) atTop = ⊤`. -/
theorem theorem1_implies_limsup_complement_gaps_eq_top {wbar : ℕ → ℤ} {idx : ℕ → ℕ}
    (hwbar : StrictMono wbar) (hidx : StrictMono idx)
    (hgap : Filter.Tendsto (fun t ↦ wbar (idx t + 1) - wbar (idx t))
      Filter.atTop Filter.atTop) :
    Filter.limsup (fun i : ℕ ↦ ((wbar (i + 1) - wbar i).natAbs : ENat)) Filter.atTop = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.mpr fun m ↦ ?_
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hgap (Filter.Ici_mem_atTop (m : ℤ)))
  refine ⟨idx (max N T), (le_max_left N T).trans (hidx.id_le (max N T)), ?_⟩
  have hdiff_ge : (m : ℤ) ≤ wbar (idx (max N T) + 1) - wbar (idx (max N T)) :=
    hT (max N T) (le_max_right N T)
  have hdiff_nonneg : 0 ≤ wbar (idx (max N T) + 1) - wbar (idx (max N T)) :=
    sub_nonneg.mpr (hwbar (Nat.lt_succ_self _)).le
  have hnat : m ≤ (wbar (idx (max N T) + 1) - wbar (idx (max N T))).natAbs := by
    rw [← Int.natAbs_of_nonneg hdiff_nonneg] at hdiff_ge
    exact Int.ofNat_le.mp hdiff_ge
  exact Nat.cast_le.mpr hnat

/-- The union of decimal intervals $\bigcup_{k=0}^{\infty} [10^k, 2 \cdot 10^k]$ in `ℤ`. -/
def remark1Set : Set ℤ :=
  ⋃ k : ℕ, Set.Icc ((10 : ℤ) ^ k) (2 * (10 : ℤ) ^ k)

/-- Definitional unfolding of `remark1Set`. -/
theorem remark1Set_def :
    remark1Set = ⋃ k : ℕ, Set.Icc ((10 : ℤ) ^ k) (2 * (10 : ℤ) ^ k) :=
  rfl

private lemma ten_pow_ge_one (k : ℕ) : (1 : ℤ) ≤ (10 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

private lemma ten_pow_mono : Monotone (fun k : ℕ ↦ (10 : ℤ) ^ k) := by
  intro a b hab
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 : (10 : ℤ) ^ a ≤ (10 : ℤ) ^ b := ih (Nat.lt_succ_iff.mp hlt)
      dsimp only
      rw [pow_succ]
      have hpos := ten_pow_ge_one b
      omega

private lemma ten_pow_strictMono : StrictMono (fun k : ℕ ↦ (10 : ℤ) ^ k) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [pow_succ]
    have hpos := ten_pow_ge_one k
    omega

private lemma nat_lt_ten_pow (n : ℕ) : (n : ℤ) < (10 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hpos := ten_pow_ge_one n
    omega

private lemma mem_remark1Set_gap_complement {k : ℕ} {x : ℤ}
    (hlo : 2 * (10 : ℤ) ^ k < x) (hhi : x < (10 : ℤ) ^ (k + 1)) :
    x ∈ {n : ℤ | 0 < n} \ remark1Set := by
  have hpos := ten_pow_ge_one k
  refine ⟨Set.mem_ofPred_eq.mpr (by omega), ?_⟩
  simp only [remark1Set_def, Set.mem_iUnion, Set.mem_Icc, not_exists, not_and]
  intro j hj_lo hj_hi
  rcases le_or_gt j k with hjk | hkj
  · have hpow : (10 : ℤ) ^ j ≤ (10 : ℤ) ^ k := ten_pow_mono hjk
    omega
  · have hpow : (10 : ℤ) ^ (k + 1) ≤ (10 : ℤ) ^ j := ten_pow_mono hkj
    omega

/-- Sharpness witness for the finite-interval-count condition: for any strictly increasing
enumerations `w` of `remark1Set` and `wbar` of `{n : ℤ | 0 < n} \ remark1Set`, the subsequence
`wbar (idx t) = 10 ^ (t + 1) - 1` satisfies `wbar (idx t + 1) - wbar (idx t) → +∞` while the
intermediate complement counts have `Filter.limsup ... atTop = ⊤`; moreover both the complement
gaps and the gaps of `w` satisfy `Filter.limsup ... atTop = ⊤`, and `remark1Set` admits a minimal
additive complement. -/
theorem remark1_sharpness {w wbar : ℕ → ℤ}
    (hw : StrictMono w) (hWr : Set.range w = remark1Set)
    (hwbar : StrictMono wbar)
    (hWbar : Set.range wbar = {n : ℤ | 0 < n} \ remark1Set) :
    (∃ idx : ℕ → ℕ, StrictMono idx ∧
      (∀ t : ℕ, wbar (idx t) = (10 : ℤ) ^ (t + 1) - 1) ∧
      Filter.Tendsto (fun t ↦ wbar (idx t + 1) - wbar (idx t))
        Filter.atTop Filter.atTop ∧
      Filter.limsup (fun t ↦
        (({n : ℤ | 0 < n} \ remark1Set) ∩ Set.Ioo (wbar (idx t)) (wbar (idx (t + 1)))).encard)
        Filter.atTop = ⊤) ∧
      Filter.limsup (fun i : ℕ ↦ ((wbar (i + 1) - wbar i).natAbs : ENat)) Filter.atTop = ⊤ ∧
      Filter.limsup (fun i : ℕ ↦ ((w (i + 1) - w i).natAbs : ENat)) Filter.atTop = ⊤ ∧
      MinimalComplement.HasMinimalAddComplement remark1Set := by
  classical
  let Wbar : Set ℤ := {n : ℤ | 0 < n} \ remark1Set
  have hidx_mem : ∀ t : ℕ, ∃ i : ℕ, wbar i = (10 : ℤ) ^ (t + 1) - 1 := by
    intro t
    have hpow := ten_pow_ge_one t
    have hsucc : (10 : ℤ) ^ (t + 1) = (10 : ℤ) ^ t * 10 := pow_succ _ _
    have hmem : (10 : ℤ) ^ (t + 1) - 1 ∈ {n : ℤ | 0 < n} \ remark1Set :=
      mem_remark1Set_gap_complement (k := t) (by omega) (by omega)
    rw [← hWbar] at hmem
    exact hmem
  choose idx hidx_eq using hidx_mem
  have hidx_mono : StrictMono idx := by
    intro a b hab
    refine hwbar.lt_iff_lt.mp ?_
    rw [hidx_eq a, hidx_eq b]
    have hpow : (10 : ℤ) ^ (a + 1) < (10 : ℤ) ^ (b + 1) := ten_pow_strictMono (by omega)
    omega
  have hidx_succ : ∀ t : ℕ, wbar (idx t + 1) = 2 * (10 : ℤ) ^ (t + 1) + 1 := by
    intro t
    have hpow := ten_pow_ge_one (t + 1)
    have hsucc : (10 : ℤ) ^ (t + 2) = (10 : ℤ) ^ (t + 1) * 10 := pow_succ _ _
    have hmem_hi : 2 * (10 : ℤ) ^ (t + 1) + 1 ∈ Wbar :=
      mem_remark1Set_gap_complement (k := t + 1) (by omega) (by omega)
    have hle : wbar (idx t + 1) ≤ 2 * (10 : ℤ) ^ (t + 1) + 1 :=
      strictMono_succ_le_of_lt_mem hwbar hWbar (i := idx t) hmem_hi (by rw [hidx_eq t]; omega)
    have hgt : wbar (idx t) < wbar (idx t + 1) := hwbar (Nat.lt_succ_self (idx t))
    rw [hidx_eq t] at hgt
    by_contra hne
    have hlt : wbar (idx t + 1) < 2 * (10 : ℤ) ^ (t + 1) + 1 := lt_of_le_of_ne hle hne
    have hin_W : wbar (idx t + 1) ∈ remark1Set := by
      rw [remark1Set_def]
      exact Set.mem_iUnion.mpr ⟨t + 1, by omega, by omega⟩
    have hmem_Wbar : wbar (idx t + 1) ∈ {n : ℤ | 0 < n} \ remark1Set :=
      hWbar ▸ Set.mem_range_self (idx t + 1)
    exact hmem_Wbar.2 hin_W
  have hgap_tendsto :
      Filter.Tendsto (fun t ↦ wbar (idx t + 1) - wbar (idx t)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M.toNat, fun t ht ↦ ?_⟩
    rw [hidx_succ t, hidx_eq t]
    have hlt : (t + 1 : ℤ) < (10 : ℤ) ^ (t + 1) := nat_lt_ten_pow (t + 1)
    omega
  have hcard_top :
      Filter.limsup (fun t ↦
        (Wbar ∩ Set.Ioo (wbar (idx t)) (wbar (idx (t + 1)))).encard) Filter.atTop = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun m ↦ ?_
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    let t : ℕ := max N m
    have hsub :
        Set.Ico (2 * (10 : ℤ) ^ (t + 1) + 1) ((10 : ℤ) ^ (t + 2) - 1) ⊆
          Wbar ∩ Set.Ioo (wbar (idx t)) (wbar (idx (t + 1))) := by
      intro x hx
      rcases Set.mem_Ico.mp hx with ⟨hxlo, hxhi⟩
      have hpow1 := ten_pow_ge_one (t + 1)
      have hxWbar : x ∈ Wbar :=
        mem_remark1Set_gap_complement (k := t + 1) (by omega) (by omega : x < (10 : ℤ) ^ (t + 2))
      refine ⟨hxWbar, ?_, ?_⟩
      · rw [hidx_eq t]; omega
      · rw [hidx_eq (t + 1)]; exact hxhi
    have hcoe :
        ((Finset.Ico (2 * (10 : ℤ) ^ (t + 1) + 1) ((10 : ℤ) ^ (t + 2) - 1) : Finset ℤ) :
          Set ℤ) = Set.Ico (2 * (10 : ℤ) ^ (t + 1) + 1) ((10 : ℤ) ^ (t + 2) - 1) := by
      ext x
      simp
    have hcard_eq :
        (Set.Ico (2 * (10 : ℤ) ^ (t + 1) + 1) ((10 : ℤ) ^ (t + 2) - 1)).encard =
          (((10 : ℤ) ^ (t + 2) - 1 - (2 * (10 : ℤ) ^ (t + 1) + 1)).toNat : ENat) := by
      rw [← hcoe, Set.encard_coe_eq_coe_finsetCard, Int.card_Ico]
    have hlt_pow : ((t + 1 : ℕ) : ℤ) < (10 : ℤ) ^ (t + 1) := nat_lt_ten_pow (t + 1)
    have hsucc : (10 : ℤ) ^ (t + 2) = (10 : ℤ) ^ (t + 1) * 10 := pow_succ _ _
    have hm_le : m ≤ ((10 : ℤ) ^ (t + 2) - 1 - (2 * (10 : ℤ) ^ (t + 1) + 1)).toNat := by omega
    refine ⟨t, le_max_left N m, ?_⟩
    exact (Nat.cast_le.mpr hm_le).trans (hcard_eq ▸ Set.encard_le_encard hsub)
  have hlimsup_wbar :
      Filter.limsup (fun i : ℕ ↦ ((wbar (i + 1) - wbar i).natAbs : ENat)) Filter.atTop = ⊤ :=
    theorem1_implies_limsup_complement_gaps_eq_top hwbar hidx_mono hgap_tendsto
  have hlimsup_w :
      Filter.limsup (fun i : ℕ ↦ ((w (i + 1) - w i).natAbs : ENat)) Filter.atTop = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr fun m ↦ ?_
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    let k : ℕ := max (w N).toNat m + 1
    have hpow := ten_pow_ge_one k
    have hmem : 2 * (10 : ℤ) ^ k ∈ remark1Set := by
      rw [remark1Set_def]
      exact Set.mem_iUnion.mpr ⟨k, by omega, le_rfl⟩
    have hrange : 2 * (10 : ℤ) ^ k ∈ Set.range w := hWr.symm ▸ hmem
    obtain ⟨i, hi_eq⟩ := hrange
    have hpow_gt : w N < 2 * (10 : ℤ) ^ k := by
      have h1 : (k : ℤ) < (10 : ℤ) ^ k := nat_lt_ten_pow k
      omega
    have hNi : N ≤ i := (hw.lt_iff_lt.mp (hi_eq.symm ▸ hpow_gt)).le
    have hsucc_ge : (10 : ℤ) ^ (k + 1) ≤ w (i + 1) := by
      by_contra hlt
      push Not at hlt
      have hgt : w i < w (i + 1) := hw (Nat.lt_succ_self i)
      have hgap_mem := mem_remark1Set_gap_complement (k := k) (hi_eq ▸ hgt) hlt
      have hmem_W : w (i + 1) ∈ remark1Set := hWr ▸ Set.mem_range_self (i + 1)
      exact hgap_mem.2 hmem_W
    have hsucc : (10 : ℤ) ^ (k + 1) = (10 : ℤ) ^ k * 10 := pow_succ _ _
    have hlt_k : (k : ℤ) < (10 : ℤ) ^ k := nat_lt_ten_pow k
    have hnat : m ≤ (w (i + 1) - w i).natAbs := by omega
    exact ⟨i, hNi, Nat.cast_le.mpr hnat⟩
  exact ⟨⟨idx, hidx_mono, hidx_eq, hgap_tendsto, hcard_top⟩, hlimsup_wbar, hlimsup_w,
    PaperLib.MinimalAddComplement.HasMinimalAddComplement.of_strictMono_limsup_gaps
      hw hWr hlimsup_w⟩

/-- `remark1Set` admits a minimal additive complement in `ℤ`. -/
theorem remark1Set_hasMinimalAddComplement :
    MinimalComplement.HasMinimalAddComplement remark1Set := by
  have hW_bdd : BddBelow remark1Set := by
    refine ⟨1, fun x hx ↦ ?_⟩
    simp only [remark1Set_def, Set.mem_iUnion, Set.mem_Icc] at hx
    obtain ⟨k, hlo, _⟩ := hx
    have hpow := ten_pow_ge_one k
    omega
  have hW_unb : ¬ BddAbove remark1Set := by
    rintro ⟨M, hM⟩
    let k : ℕ := M.toNat + 1
    have hpow := ten_pow_ge_one k
    have hmem : (10 : ℤ) ^ k ∈ remark1Set := by
      rw [remark1Set_def]
      exact Set.mem_iUnion.mpr ⟨k, le_rfl, by omega⟩
    have hlt := nat_lt_ten_pow k
    have hle := hM hmem
    omega
  let Wbar : Set ℤ := {n : ℤ | 0 < n} \ remark1Set
  have hWbar_bdd : BddBelow Wbar := ⟨1, fun _ hx ↦ hx.1⟩
  have hWbar_unb : ¬ BddAbove Wbar := by
    rintro ⟨M, hM⟩
    let k : ℕ := M.toNat + 1
    have hpow := ten_pow_ge_one k
    have hsucc : (10 : ℤ) ^ (k + 1) = (10 : ℤ) ^ k * 10 := pow_succ _ _
    have hmem : (10 : ℤ) ^ (k + 1) - 1 ∈ Wbar :=
      mem_remark1Set_gap_complement (k := k) (by omega) (by omega)
    have hlt := nat_lt_ten_pow k
    have hle := hM hmem
    omega
  have hW_inf : remark1Set.Infinite := fun hfin ↦ hW_unb hfin.bddAbove
  have hWbar_inf : Wbar.Infinite := fun hfin ↦ hWbar_unb hfin.bddAbove
  exact (remark1_sharpness (PaperLib.MinimalAddComplement.enumInt_strictMono hW_bdd hW_inf)
    (PaperLib.MinimalAddComplement.range_enumInt hW_bdd hW_inf)
    (PaperLib.MinimalAddComplement.enumInt_strictMono hWbar_bdd hWbar_inf)
    (PaperLib.MinimalAddComplement.range_enumInt hWbar_bdd hWbar_inf)).2.2.2

end Remark1

end Papers.arxiv_2407_04388
