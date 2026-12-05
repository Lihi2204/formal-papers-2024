module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, "Completely greedy coin
   sets", arXiv:2407.19137, https://arxiv.org/abs/2407.19137v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2407_19137.Defs

import Mathlib.Tactic

/-!
# Complete Greediness and Uniqueness

This module formalizes Section 3 of Andrew J. Young, *"Completely greedy coin sets"*
(`arXiv:2407.19137`), covering cardinality-2 greediness, the one-step greediness criterion of
Magazine–Nemhauser–Trotter, the three-coin greediness criterion and remainder bound, separating
counterexamples for greediness, uniqueness, total greediness, and complete greediness, the
three-coin characterization of complete greediness, exponential lower bounds and logarithmic
counting bounds, divisibility-implied complete greediness and uniqueness, and the binary
characterization of single-coin-per-denomination sets.

## Main declarations

* `Papers.arxiv_2407_19137.isGreedy_of_ncard_le_two`: every coin set of cardinality at most `2`
  is greedy.
* `Papers.arxiv_2407_19137.thm_opt`, `Papers.arxiv_2407_19137.thm_opt_iff_eq`,
  `Papers.arxiv_2407_19137.thm_opt_iff_le`: Magazine–Nemhauser–Trotter criterion for greediness
  after adjoining a new largest coin `c_{n+1} > c_n`.
* `Papers.arxiv_2407_19137.cor_3pt`, `Papers.arxiv_2407_19137.cor_3pt_le`,
  `Papers.arxiv_2407_19137.cor_3pt_real`, `Papers.arxiv_2407_19137.rem_ge_sub_div_of_isGreedy`:
  characterization of greediness for three-coin sets `{1, a, b}` and remainder lower bound.
* `Papers.arxiv_2407_19137.not_isUnique_123`, `Papers.arxiv_2407_19137.isGreedy_12458`,
  `Papers.arxiv_2407_19137.not_isTotallyGreedy_12458`,
  `Papers.arxiv_2407_19137.isTotallyGreedy_1357`,
  `Papers.arxiv_2407_19137.not_isCompletelyGreedy_1357`: separating examples among greedy,
  unique, totally greedy, and completely greedy coin sets.
* `Papers.arxiv_2407_19137.prop_3pt_gc`, `Papers.arxiv_2407_19137.prop_3pt_gc_infinite`:
  equivalence of complete greediness with greediness of all 3-element sub-coin sets and of all
  consecutive triples `{1, coin C (k - 1), coin C k}`.
* `Papers.arxiv_2407_19137.lemma_bin_lb`, `Papers.arxiv_2407_19137.two_pow_sub_one_le_coin`,
  `Papers.arxiv_2407_19137.coinCount_le_clog_of_totallyUnique`,
  `Papers.arxiv_2407_19137.two_pow_sub_two_add_one_le_coin`,
  `Papers.arxiv_2407_19137.coinCount_le_log_add_two`: exponential lower bounds on `coin C k`
  and logarithmic upper bounds on `coinCount C N` with and without uniqueness.
* `Papers.arxiv_2407_19137.prop_div_unique`, `Papers.arxiv_2407_19137.prop_div_unique_infinite`,
  `Papers.arxiv_2407_19137.binaryCoinSet_completelyGreedy_completelyUnique`,
  `Papers.arxiv_2407_19137.eq_binaryCoinSet_of_greedyRep_le_one_finite`,
  `Papers.arxiv_2407_19137.eq_binaryCoinSet_of_greedyRep_le_one_infinite`: divisibility implies
  complete greediness and uniqueness, and `binaryCoinSet` is the unique completely greedy, totally
  unique coin set using at most one coin per denomination.

## Source correspondence

* Section 3, remarks & examples: `not_isUnique_123`, `isGreedy_12458`, `not_isGreedy_1245`,
  `not_isTotallyGreedy_12458`, `isTotallyGreedy_1357`, `not_isGreedy_157`,
  `not_isCompletelyGreedy_1357`, `isGreedy_of_ncard_le_two`.
* Section 3, Magazine–Nemhauser–Trotter theorem: `thm_opt`, `thm_opt_iff_eq`, `thm_opt_iff_le`.
* Section 3, three-coin corollary & remainder bound: `cor_3pt`, `cor_3pt_le`, `cor_3pt_real`,
  `rem_ge_sub_div_of_isGreedy`.
* Section 3, three-coin characterization: `prop_3pt_gc`, `prop_3pt_gc_infinite`.
* Section 3, binary lower bound & growth bounds: `lemma_bin_lb`, `lemma_bin_lb_infinite`,
  `two_pow_sub_one_le_coin`, `coinCount_le_clog_of_totallyUnique`,
  `two_pow_sub_two_add_one_le_coin`, `coinCount_le_log_add_two`.
* Section 3, divisibility & binary uniqueness: `prop_div_unique`, `prop_div_unique_infinite`,
  `binaryCoinSet_completelyGreedy_completelyUnique`, `eq_binaryCoinSet_of_greedyRep_le_one_finite`,
  `eq_binaryCoinSet_of_greedyRep_le_one_infinite`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_19137

open Finset

/-! ### Cardinality-2 greediness and one-step extension criterion -/

/-- Every finite coin set of cardinality at most `2` is greedy. -/
theorem isGreedy_of_ncard_le_two {C : Set ℕ} (hC : IsCoinSet C) (hf : C.Finite)
    (hcard : C.ncard ≤ 2) : IsGreedy C := by
  by_cases hsub : C ⊆ ({1} : Set ℕ)
  · have hsingleton : C = {1} :=
      Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hC.one_mem)
    simpa [hsingleton] using isGreedy_singleton_one
  · obtain ⟨a, haC, ha1⟩ := Set.not_subset.mp hsub
    have ha1' : a ≠ 1 := by simpa using ha1
    have hpair_sub : ({1, a} : Set ℕ) ⊆ C := by
      rintro x (rfl | rfl)
      · exact hC.one_mem
      · exact haC
    have hpair_card : ({1, a} : Set ℕ).ncard = 2 := Set.ncard_pair ha1'.symm
    have heq : ({1, a} : Set ℕ) = C :=
      Set.eq_of_subset_of_ncard_le hpair_sub (by omega) hf
    rw [← heq]
    exact isGreedy_pair (hC.pos_of_mem haC)

/-- Ceiling division `(a + b - 1) / b` in `ℕ` equals `⌈(a : ℝ) / b⌉₊` for `b > 0`. -/
theorem ceil_div_eq_nat_ceil {a b : ℕ} (hb : 0 < b) :
    (a + b - 1) / b = ⌈(a : ℝ) / b⌉₊ := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hlt : b - 1 < b := Nat.sub_lt hb Nat.one_pos
    simp [Nat.div_eq_of_lt hlt]
  · set m := (a + b - 1) / b
    have hm_pos : 0 < m := Nat.div_pos (by omega) hb
    have hdiv : m * b + (a + b - 1) % b = a + b - 1 := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt (a + b - 1) hb
    have hlow : (m - 1) * b < a := by
      have hmul : (m - 1) * b + b = m * b := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hm_pos]
      omega
    have hhigh : a ≤ m * b := by omega
    have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hlowR : ((m - 1 : ℕ) : ℝ) < (a : ℝ) / b := by
      rw [lt_div_iff₀ hbR]
      exact_mod_cast hlow
    have hhighR : (a : ℝ) / b ≤ (m : ℝ) := by
      rw [div_le_iff₀ hbR]
      exact_mod_cast hhigh
    symm
    exact (Nat.ceil_eq_iff hm_pos.ne').mpr ⟨hlowR, hhighR⟩

private theorem mem_insert_iff_of_lt {a x : ℕ} {C : Set ℕ} (hx : x < a) :
    ∀ y ≤ x, y ∈ insert a C ↔ y ∈ C := by
  intro y hy
  simp only [Set.mem_insert_iff, or_iff_right_iff_imp]
  rintro rfl
  omega

private theorem div_ceil_le_of_le_mul {a b M : ℕ} (hb : 0 < b) (h : a ≤ M * b) :
    (a + b - 1) / b ≤ M := by
  calc
    (a + b - 1) / b ≤ ((b - 1) + M * b) / b := Nat.div_le_div_right (by omega)
    _ = (b - 1) / b + M := Nat.add_mul_div_right (b - 1) M hb
    _ = M := by rw [Nat.div_eq_of_lt (by omega : b - 1 < b), zero_add]

private theorem le_mul_div_ceil {a b : ℕ} (hb : 0 < b) :
    a ≤ ((a + b - 1) / b) * b := by
  have hdiv : ((a + b - 1) / b) * b + (a + b - 1) % b = a + b - 1 := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  omega

private theorem two_le_div_ceil_of_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    2 ≤ (b + a - 1) / a := by
  rw [Nat.le_div_iff_mul_le ha]; omega

private theorem thm_opt_aux {C : Set ℕ} (hC : IsCoinSet C) (hgreedy : IsGreedy C)
    {c_n c_np1 : ℕ} (hm : c_n ∈ C) (hmax : ∀ c ∈ C, c ≤ c_n) (hlt : c_n < c_np1)
    (hle : grdCost (insert c_np1 C) (((c_np1 + c_n - 1) / c_n) * c_n) ≤
      (c_np1 + c_n - 1) / c_n) :
    IsGreedy (insert c_np1 C) := by
  set C' := insert c_np1 C
  set m := (c_np1 + c_n - 1) / c_n
  have hcn_pos : 0 < c_n := hC.pos_of_mem hm
  have hcnp1_pos : 0 < c_np1 := lt_trans hcn_pos hlt
  have hC' : IsCoinSet C' := isCoinSet_insert hC hcnp1_pos
  have hm_pos : 1 ≤ m := Nat.div_pos (by omega) hcn_pos
  have hcnp1_le_mcn : c_np1 ≤ m * c_n := le_mul_div_ceil hcn_pos
  set d := m * c_n - c_np1
  have hd_lt_cn : d < c_n := by
    have hdiv : m * c_n + (c_np1 + c_n - 1) % c_n = c_np1 + c_n - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (c_np1 + c_n - 1) c_n
    have hmod : (c_np1 + c_n - 1) % c_n < c_n := Nat.mod_lt (c_np1 + c_n - 1) hcn_pos
    omega
  have hd_lt_cnp1 : d < c_np1 := lt_trans hd_lt_cn hlt
  have hmaxC' : ∀ c ∈ C', c ≤ c_np1 :=
    fun c hc ↦ hc.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hmax c h).trans hlt.le
  have hcnp1_mem : c_np1 ∈ C' := Set.mem_insert c_np1 C
  have hgrd_mcn : grdCost C' (m * c_n) = 1 + grdCost C' d := by
    rw [grdCost_of_pos hC'.1 (Nat.mul_pos hm_pos hcn_pos),
      greatestCoin_eq_max hC' hcnp1_mem hmaxC' hcnp1_le_mcn]
  have hagree_d : ∀ y ≤ d, y ∈ C' ↔ y ∈ C := mem_insert_iff_of_lt hd_lt_cnp1
  have hgrd_d_eq : grdCost C' d = grdCost C d := grdCost_eq_of_le d hagree_d
  have hgrd_d_le : grdCost C d ≤ m - 1 := by omega
  rw [isGreedy_iff_forall_le hC']
  intro x hx
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    obtain ⟨α, hα_rep, hα_cost⟩ := exists_minimal_rep hC' x
    by_cases hα_cnp1 : 1 ≤ α c_np1
    · have hcnp1_le_x : c_np1 ≤ x :=
        hα_rep.le_of_mem_support (Finsupp.mem_support_iff.mpr (by omega))
      have hsub_rep : IsRep C' (x - c_np1) (Finsupp.update α c_np1 (α c_np1 - 1)) :=
        hα_rep.sub_single hα_cnp1
      have hsub_cost := repCost_update_sub_one hα_cnp1
      have hpos_opt : 1 ≤ optCost C' x := by rw [← hα_cost]; omega
      have hopt_sub : optCost C' (x - c_np1) ≤ optCost C' x - 1 := by
        have := optCost_le hsub_rep; omega
      have hgrd_sub : grdCost C' (x - c_np1) ≤ optCost C' (x - c_np1) :=
        (Nat.eq_zero_or_pos (x - c_np1)).elim (fun h0 ↦ by simp [h0])
          fun hpos ↦ ih (x - c_np1) (Nat.sub_lt hx hcnp1_pos) hpos
      have hgrd_x : grdCost C' x = 1 + grdCost C' (x - c_np1) := by
        rw [grdCost_of_pos hC'.1 hx, greatestCoin_eq_max hC' hcnp1_mem hmaxC' hcnp1_le_x]
      omega
    · rw [← hα_cost]
      have hα_zero : α c_np1 = 0 := Nat.eq_zero_of_not_pos hα_cnp1
      have hα_C : IsRep C x α :=
        ⟨fun c hc ↦ (hα_rep.1 hc).elim
          (fun h ↦ absurd (h ▸ hα_zero) (Finsupp.mem_support_iff.mp hc)) id, hα_rep.2⟩
      have hoptC_le : optCost C x ≤ repCost α := optCost_le hα_C
      rcases lt_or_ge x c_np1 with hx_lt | hcnp1_le_x
      · rw [grdCost_eq_of_le x (mem_insert_iff_of_lt hx_lt), hgreedy x hx]
        exact hoptC_le
      · have hgrd_x : grdCost C' x = 1 + grdCost C' (x - c_np1) := by
          rw [grdCost_of_pos hC'.1 hx, greatestCoin_eq_max hC' hcnp1_mem hmaxC' hcnp1_le_x]
        rcases lt_or_ge x (m * c_n) with hx_lt_mcn | hmcn_le_x
        · set z := x - c_np1
          have hz_lt_cnp1 : z < c_np1 := lt_trans (by omega : z < d) hd_lt_cnp1
          have hsum_eq : d + x = m * c_n + z := by omega
          have hrep_sum : IsRep C (m * c_n + z) (greedyRep C d + α) := by
            rw [← hsum_eq]; exact (isRep_greedyRep hC d).add hα_C
          have hmcn_z_pos : 1 ≤ m * c_n + z := by nlinarith
          have hopt_sum : optCost C (m * c_n + z) ≤ grdCost C d + repCost α := by
            simpa [grdCost_def, repCost_add] using optCost_le hrep_sum
          rw [← hgreedy (m * c_n + z) hmcn_z_pos, grdCost_add_max hC hm hmax m z] at hopt_sum
          rw [hgrd_x, grdCost_eq_of_le z (mem_insert_iff_of_lt hz_lt_cnp1)]
          omega
        · have hgrd_sub : grdCost C' (x - c_np1) ≤ optCost C' (x - c_np1) :=
            (Nat.eq_zero_or_pos (x - c_np1)).elim (fun h0 ↦ by simp [h0])
              fun hpos ↦ ih (x - c_np1) (Nat.sub_lt hx hcnp1_pos) hpos
          have hdecomp : x - c_np1 = d + (x - m * c_n) := by omega
          have hopt_add : optCost C' (x - c_np1) ≤ optCost C' d + optCost C' (x - m * c_n) := by
            rw [hdecomp]; exact optCost_add_le hC' d (x - m * c_n)
          have hopt_d : optCost C' d ≤ grdCost C d := by
            rw [← grdCost_eq_of_le d hagree_d]; exact optCost_le_grdCost hC' d
          have hopt_rem : optCost C' (x - m * c_n) ≤ optCost C (x - m * c_n) :=
            optCost_mono_set (Set.subset_insert c_np1 C) hC (x - m * c_n)
          have hrem_le := optCost_le_grdCost hC (x - m * c_n)
          have hgrd_C_x : grdCost C x = m + grdCost C (x - m * c_n) := by
            have hmul : m * c_n + (x - m * c_n) = x := by omega
            have hstep := grdCost_add_max hC hm hmax m (x - m * c_n)
            rwa [hmul] at hstep
          rw [hgreedy x hx] at hgrd_C_x
          omega

/-- Magazine–Nemhauser–Trotter theorem: when adjoining a new largest coin `c_{n+1} > c_n` to a
greedy coin set `C` with maximum `c_n`, `insert c_{n+1} C` is greedy iff
`optCost (insert c_{n+1} C) (m * c_n) = grdCost (insert c_{n+1} C) (m * c_n)` iff
`grdCost (insert c_{n+1} C) (m * c_n) ≤ m`, where `m = (c_{n+1} + c_n - 1) / c_n`. -/
theorem thm_opt {C : Set ℕ} (hC : IsCoinSet C) (hgreedy : IsGreedy C)
    {c_n c_np1 : ℕ} (hm : c_n ∈ C) (hmax : ∀ c ∈ C, c ≤ c_n) (hlt : c_n < c_np1) :
    let C' := insert c_np1 C
    let m := (c_np1 + c_n - 1) / c_n
    [IsGreedy C', optCost C' (m * c_n) = grdCost C' (m * c_n),
      grdCost C' (m * c_n) ≤ m].TFAE := by
  intro C' m
  have hcn_pos : 0 < c_n := hC.pos_of_mem hm
  have hmcn_pos : 1 ≤ m * c_n := Nat.mul_pos (Nat.div_pos (by omega) hcn_pos) hcn_pos
  tfae_have 1 → 2 := fun h ↦ (h (m * c_n) hmcn_pos).symm
  tfae_have 2 → 3 := fun heq ↦ by
    rw [← heq]
    have hrep : IsRep C' (m * c_n) (Finsupp.single c_n m) :=
      ⟨fun x hx ↦ by
        rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hx) with rfl
        exact Set.mem_insert_of_mem c_np1 hm,
       by simp⟩
    simpa using optCost_le hrep
  tfae_have 3 → 1 := thm_opt_aux hC hgreedy hm hmax hlt
  tfae_finish

/-- Equivalence between greediness of `insert c_{n+1} C` and optimality at `m * c_n`. -/
theorem thm_opt_iff_eq {C : Set ℕ} (hC : IsCoinSet C) (hgreedy : IsGreedy C)
    {c_n c_np1 : ℕ} (hm : c_n ∈ C) (hmax : ∀ c ∈ C, c ≤ c_n) (hlt : c_n < c_np1) :
    let C' := insert c_np1 C
    let m := (c_np1 + c_n - 1) / c_n
    IsGreedy C' ↔ optCost C' (m * c_n) = grdCost C' (m * c_n) :=
  (thm_opt hC hgreedy hm hmax hlt).out 1 2

/-- Equivalence between greediness of `insert c_{n+1} C` and `grdCost C' (m * c_n) ≤ m`. -/
theorem thm_opt_iff_le {C : Set ℕ} (hC : IsCoinSet C) (hgreedy : IsGreedy C)
    {c_n c_np1 : ℕ} (hm : c_n ∈ C) (hmax : ∀ c ∈ C, c ≤ c_n) (hlt : c_n < c_np1) :
    let C' := insert c_np1 C
    let m := (c_np1 + c_n - 1) / c_n
    IsGreedy C' ↔ grdCost C' (m * c_n) ≤ m :=
  (thm_opt hC hgreedy hm hmax hlt).out 1 3

/-! ### Three-coin greediness criterion and remainder lower bound -/

private theorem greatestCoin_singleton_one {n : ℕ} (hn : 0 < n) :
    greatestCoin ({1} : Set ℕ) n = 1 :=
  greatestCoin_eq_max isCoinSet_singleton_one (Set.mem_singleton 1) (fun _ hc ↦ hc ▸ le_rfl) hn

private theorem grdCost_singleton_one (r : ℕ) : grdCost ({1} : Set ℕ) r = r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [grdCost_of_pos (Set.mem_singleton 1) (Nat.succ_pos r),
      greatestCoin_singleton_one (Nat.succ_pos r), Nat.succ_sub_one, ih]
    omega

/-- Three-coin greediness criterion: for `1 < a < b`, `{1, a, b}` is greedy iff
`((b + a - 1) / a) * (a - 1) + 1 ≤ b`. -/
theorem cor_3pt {a b : ℕ} (ha : 1 < a) (hab : a < b) :
    IsGreedy ({1, a, b} : Set ℕ) ↔ ((b + a - 1) / a) * (a - 1) + 1 ≤ b := by
  have ha_pos : 0 < a := lt_trans Nat.zero_lt_one ha
  have hb_pos : 0 < b := lt_trans ha_pos hab
  have hC2 := isCoinSet_pair ha_pos
  have hg2 := isGreedy_pair ha_pos
  have ha_mem : a ∈ ({1, a} : Set ℕ) := Set.mem_insert_of_mem 1 (Set.mem_singleton a)
  have hmax2 : ∀ c ∈ ({1, a} : Set ℕ), c ≤ a := by rintro c (rfl | rfl) <;> omega
  have hset : insert b ({1, a} : Set ℕ) = ({1, a, b} : Set ℕ) := by
    ext x; simp only [Set.mem_insert_iff]; tauto
  set m := (b + a - 1) / a
  have hopt := thm_opt_iff_le hC2 hg2 ha_mem hmax2 hab
  dsimp only at hopt
  rw [hset] at hopt
  have hC3 : IsCoinSet ({1, a, b} : Set ℕ) := hset ▸ isCoinSet_insert hC2 hb_pos
  have hb_mem : b ∈ ({1, a, b} : Set ℕ) :=
    Set.mem_insert_of_mem 1 (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hmax3 : ∀ c ∈ ({1, a, b} : Set ℕ), c ≤ b := by rintro c (rfl | rfl | rfl) <;> omega
  have hb_le_ma : b ≤ m * a := le_mul_div_ceil ha_pos
  have hgrd : grdCost ({1, a, b} : Set ℕ) (m * a) = 1 + (m * a - b) := by
    rw [grdCost_of_pos hC3.1 (by omega : 0 < m * a),
      greatestCoin_eq_max hC3 hb_mem hmax3 hb_le_ma]
    have hlt_a : m * a - b < a := by
      have hdiv : m * a + (b + a - 1) % a = b + a - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod (b + a - 1) a
      have hmod : (b + a - 1) % a < a := Nat.mod_lt (b + a - 1) ha_pos
      omega
    have hagree : ∀ x ≤ m * a - b, x ∈ ({1, a, b} : Set ℕ) ↔ x ∈ ({1} : Set ℕ) := fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    rw [grdCost_eq_of_le (m * a - b) hagree, grdCost_singleton_one]
  rw [hopt, hgrd]
  have hma_eq : m * (a - 1) + m = m * a := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ha_pos]
  omega

/-- Extended three-coin greediness criterion covering all `1 ≤ a ≤ b`. -/
theorem cor_3pt_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IsGreedy ({1, a, b} : Set ℕ) ↔ ((b + a - 1) / a) * (a - 1) + 1 ≤ b := by
  rcases eq_or_lt_of_le ha with rfl | ha1
  · have hset : ({1, 1, b} : Set ℕ) = ({1, b} : Set ℕ) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    simp only [Nat.sub_self, mul_zero, zero_add]
    exact iff_of_true (isGreedy_pair (by omega)) hab
  · rcases eq_or_lt_of_le hab with rfl | hab1
    · have hset : ({1, a, a} : Set ℕ) = ({1, a} : Set ℕ) := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hset]
      have hdiv : (a + a - 1) / a = 1 := by
        have hdecomp : a + a - 1 = (a - 1) + 1 * a := by omega
        rw [hdecomp, Nat.add_mul_div_right (a - 1) 1 (by omega),
          Nat.div_eq_of_lt (by omega : a - 1 < a), zero_add]
      rw [hdiv, one_mul, Nat.sub_add_cancel ha]
      exact iff_of_true (isGreedy_pair (by omega)) le_rfl
    · exact cor_3pt ha1 hab1

/-- Real-ceiling formulation of the three-coin greediness criterion for `1 ≤ a ≤ b`. -/
theorem cor_3pt_real {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IsGreedy ({1, a, b} : Set ℕ) ↔ ⌈(b : ℝ) / a⌉₊ * (a - 1) + 1 ≤ b := by
  rw [cor_3pt_le ha hab, ceil_div_eq_nat_ceil (by omega : 0 < a)]

/-- Remainder lower bound for greedy three-coin sets: if `{1, a, b}` is greedy with `1 ≤ a < b`
and `b % a > 0`, then `a - b / a ≤ b % a`. -/
theorem rem_ge_sub_div_of_isGreedy {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hg : IsGreedy ({1, a, b} : Set ℕ)) (hr : 0 < b % a) : a - b / a ≤ b % a := by
  have hle := (cor_3pt_le ha hab.le).mp hg
  set q := b / a
  set r := b % a
  have hqr : q * a + r = b := by rw [Nat.mul_comm]; exact Nat.div_add_mod b a
  have hr_lt : r < a := Nat.mod_lt b (by omega)
  have hdiv_eq : (b + a - 1) / a = q + 1 := by
    have hdecomp : b + a - 1 = (r - 1) + (q + 1) * a := by
      have : (q + 1) * a = q * a + a := by ring
      omega
    rw [hdecomp, Nat.add_mul_div_right (r - 1) (q + 1) (by omega),
      Nat.div_eq_of_lt (by omega : r - 1 < a), zero_add]
  rw [hdiv_eq] at hle
  have hmul : (q + 1) * (a - 1) + 1 + q = q * a + a := by zify [ha]; ring
  omega

/-- Sharp remainder lower bound `a - min (b / a) (a - 1) ≤ b % a` for greedy three-coin sets
when `b % a > 0`. -/
theorem rem_ge_sub_min_div_of_isGreedy {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hg : IsGreedy ({1, a, b} : Set ℕ)) (hr : 0 < b % a) :
    a - min (b / a) (a - 1) ≤ b % a := by
  have h := rem_ge_sub_div_of_isGreedy ha hab hg hr
  omega

/-! ### Separating examples in Section 3 -/

/-- `{1, 2, 3}` is not unique: at `4`, both `2 + 2` and `3 + 1` have minimal cost `2`. -/
theorem not_isUnique_123 : ¬ IsUnique ({1, 2, 3} : Set ℕ) := by
  rw [isUnique_iff]
  push Not
  refine ⟨4, by omega, fun huniq ↦ ?_⟩
  set C : Set ℕ := {1, 2, 3}
  set α : ℕ →₀ ℕ := Finsupp.single 2 2
  set β : ℕ →₀ ℕ := Finsupp.single 3 1 + Finsupp.single 1 1
  have hα_rep : IsRep C 4 α :=
    ⟨fun x hx ↦ by
      rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hx) with rfl; simp [C],
     by simp [α]⟩
  have hβ_rep : IsRep C 4 β :=
    ⟨fun x hx ↦ by
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h <;>
        rcases Finset.mem_singleton.mp (Finsupp.support_single_subset h) with rfl <;> simp [C],
     by rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]; simp⟩
  have hC : IsCoinSet C := ⟨by simp [C], by rintro c (rfl | rfl | rfl) <;> omega⟩
  have hopt_ge : 2 ≤ optCost C 4 := le_optCost hC fun γ hγ ↦ by
    have hsupp : γ.support ⊆ {1, 2, 3} := fun x hx ↦ by
      rcases hγ.1 hx with rfl | rfl | rfl <;> simp
    have hsum := hγ.2
    rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp)] at hsum
    have hcost : repCost γ = γ 1 + γ 2 + γ 3 := by
      rw [repCost_def, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl)]
      simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, mul_one] at hsum
    omega
  have hopt : optCost C 4 = 2 := le_antisymm (by simpa [α] using optCost_le hα_rep) hopt_ge
  have heq : α = β := huniq.unique ⟨hα_rep, by simp [α, hopt]⟩ ⟨hβ_rep, by simp [β, hopt]⟩
  have h2 := DFunLike.congr_fun heq 2; simp [α, β] at h2

private theorem greatestCoin_12458 {n : ℕ} (hn : 0 < n) (hn8 : n < 8) :
    greatestCoin ({1, 2, 4, 5, 8} : Set ℕ) n =
      if 5 ≤ n then 5 else if 4 ≤ n then 4 else if 2 ≤ n then 2 else 1 := by
  rw [greatestCoin_eq_iff ⟨by simp, by rintro c (rfl | rfl | rfl | rfl | rfl) <;> omega⟩ hn]
  split_ifs <;>
    exact ⟨by simp, by omega, by rintro x (rfl | rfl | rfl | rfl | rfl) hx <;> omega⟩

private theorem grdCost_12458_lt_eight {r : ℕ} (hr : r < 8) :
    grdCost ({1, 2, 4, 5, 8} : Set ℕ) r =
      if r = 0 then 0 else if r ∈ ({1, 2, 4, 5} : Set ℕ) then 1 else 2 := by
  have h1 : (1 : ℕ) ∈ ({1, 2, 4, 5, 8} : Set ℕ) := by simp
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp
  · rw [grdCost_of_pos h1 hrpos, greatestCoin_12458 hrpos hr]
    interval_cases r <;> simp [grdCost_of_pos h1, greatestCoin_12458]

private theorem sum_cost_12458 {n : ℕ} {α : ℕ →₀ ℕ}
    (hα : IsRep ({1, 2, 4, 5, 8} : Set ℕ) n α) :
    α 1 + 2 * α 2 + 4 * α 4 + 5 * α 5 + 8 * α 8 = n ∧
      repCost α = α 1 + α 2 + α 4 + α 5 + α 8 := by
  have hsupp : α.support ⊆ {1, 2, 4, 5, 8} := fun x hx ↦ by
    rcases hα.1 hx with rfl | rfl | rfl | rfl | rfl <;> simp
  have hsum := hα.2
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ by simp)] at hsum
  have hcost : repCost α = α 1 + α 2 + α 4 + α 5 + α 8 := by
    rw [repCost_def, Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl)]
    simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, mul_one] at hsum
  exact ⟨by omega, hcost⟩

/-- `{1, 2, 4, 5, 8}` is greedy. -/
theorem isGreedy_12458 : IsGreedy ({1, 2, 4, 5, 8} : Set ℕ) := by
  set C : Set ℕ := {1, 2, 4, 5, 8}
  have hC : IsCoinSet C := ⟨by simp [C], by rintro c (rfl | rfl | rfl | rfl | rfl) <;> omega⟩
  have h8 : 8 ∈ C := by simp [C]
  have hmax : ∀ c ∈ C, c ≤ 8 := by rintro c (rfl | rfl | rfl | rfl | rfl) <;> omega
  rw [isGreedy_iff_forall_le hC]
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨α, hα_rep, hα_cost⟩ := exists_minimal_rep hC n
    rw [← hα_cost]
    obtain ⟨hsum, hcost⟩ := sum_cost_12458 hα_rep
    rcases lt_or_ge n 8 with hn8 | hn8
    · rw [grdCost_12458_lt_eight hn8]
      split_ifs with h0 hmem
      · omega
      · exact optCost_pos hC hn |>.trans_eq hα_cost.symm
      · by_contra hlt
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α 8 ≤ 1) with h8 | h8 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α 5 ≤ 1) with h5 | h5 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α 4 ≤ 1) with h4 | h4 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α 2 ≤ 1) with h2 | h2 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : α 1 ≤ 1) with h1 | h1 <;>
        · rw [h8, h5, h4, h2, h1] at hsum hcost
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          omega
    · by_cases hα8 : 1 ≤ α 8
      · have hsub_cost := repCost_update_sub_one hα8
        have hopt_sub : optCost C (n - 8) ≤ repCost α - 1 := by
          have := optCost_le (hα_rep.sub_single hα8); omega
        have hgrd_sub : grdCost C (n - 8) ≤ optCost C (n - 8) := by
          rcases Nat.eq_zero_or_pos (n - 8) with h0 | hpos
          · simp [h0]
          · exact ih (n - 8) (by omega) hpos
        have hgrd_n : grdCost C n = 1 + grdCost C (n - 8) := by
          rw [grdCost_of_pos hC.1 hn, greatestCoin_eq_max hC h8 hmax hn8]
        omega
      · have hα8_zero : α 8 = 0 := Nat.eq_zero_of_not_pos hα8
        have hn_le_cost : n ≤ 5 * repCost α := by omega
        obtain ⟨q, r, hqr, hr⟩ : ∃ q r, q * 8 + r = n ∧ r < 8 :=
          ⟨n / 8, n % 8, by rw [Nat.mul_comm]; exact Nat.div_add_mod n 8, Nat.mod_lt n (by omega)⟩
        have hq : 1 ≤ q := by omega
        have hgrd_n : grdCost C n = q + grdCost C r := by
          rw [← hqr, grdCost_add_max hC h8 hmax q r]
        rw [hgrd_n, grdCost_12458_lt_eight hr]
        split_ifs with hr0 hrmem
        · omega
        · omega
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hrmem; omega

private theorem greatestCoin_1245 {n : ℕ} (hn : 0 < n) (hn8 : n ≤ 8) :
    greatestCoin ({1, 2, 4, 5} : Set ℕ) n =
      if 5 ≤ n then 5 else if 4 ≤ n then 4 else if 2 ≤ n then 2 else 1 := by
  rw [greatestCoin_eq_iff ⟨by simp, by rintro c (rfl | rfl | rfl | rfl) <;> omega⟩ hn]
  split_ifs <;> exact ⟨by simp, by omega, by rintro x (rfl | rfl | rfl | rfl) hx <;> omega⟩

/-- `{1, 2, 4, 5}` is not greedy: at `8`, greedy uses `5 + 2 + 1` (cost `3`) while `4 + 4` has
cost `2`. -/
theorem not_isGreedy_1245 : ¬ IsGreedy ({1, 2, 4, 5} : Set ℕ) := by
  intro hg
  set C : Set ℕ := {1, 2, 4, 5}
  have h1 : 1 ∈ C := by simp [C]
  have hgrd8 : grdCost C 8 = 3 := by
    rw [grdCost_of_pos h1 (by omega), greatestCoin_1245 (by omega) (by omega)]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    rw [grdCost_of_pos h1 (by omega), greatestCoin_1245 (by omega) (by omega)]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    rw [grdCost_of_pos h1 (by omega), greatestCoin_1245 (by omega) (by omega)]; simp
  have hrep : IsRep C 8 (Finsupp.single 4 2) :=
    ⟨fun x hx ↦ by
      rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hx) with rfl; simp [C],
     by simp⟩
  have hopt : optCost C 8 ≤ 2 := by simpa using optCost_le hrep
  have := hg 8 (by omega); omega

private theorem prefixCoinSet_eq_of_filter {C : Set ℕ} (hf : C.Finite)
    (a k : ℕ) (ha : a ∈ C) (hk : 1 ≤ k) (hcard : ({c ∈ C | c ≤ a}).ncard = k) :
    prefixCoinSet C k = {c ∈ C | c ≤ a} ∧ k ≤ hf.toFinset.card := by
  obtain ⟨j, hj1, hjc, hj_eq⟩ := exists_coin_eq ha
  have hpref : prefixCoinSet C j = {c ∈ C | c ≤ a} := by
    ext c; rw [mem_prefixCoinSet_iff_le_coin hj1 hjc, hj_eq]; rfl
  have hjk : j = k := by
    have hnc := ncard_prefixCoinSet (C := C) hjc
    rw [hpref, hcard] at hnc; exact hnc.symm
  subst hjk
  exact ⟨hpref, hjc hf⟩

/-- `{1, 2, 4, 5, 8}` is not totally greedy because its 4-element prefix `{1, 2, 4, 5}` is not
greedy. -/
theorem not_isTotallyGreedy_12458 : ¬ IsTotallyGreedy ({1, 2, 4, 5, 8} : Set ℕ) := by
  intro htg
  set C : Set ℕ := {1, 2, 4, 5, 8}
  have hf : C.Finite := Set.Finite.insert 1 (Set.Finite.insert 2
    (Set.Finite.insert 4 (Set.Finite.insert 5 (Set.finite_singleton 8))))
  have hfilt : {c ∈ C | c ≤ 5} = ({1, 2, 4, 5} : Set ℕ) := by
    ext x; change (x ∈ ({1, 2, 4, 5, 8} : Set ℕ) ∧ x ≤ 5) ↔ (x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 5)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hcard4 : ({c ∈ C | c ≤ 5}).ncard = 4 := by
    rw [hfilt, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_pair (by omega)]
  obtain ⟨hpref4, h4le⟩ := prefixCoinSet_eq_of_filter hf 5 4 (by simp [C]) (by omega) hcard4
  have hg4 := htg 4 (by omega) (fun hf' ↦ by convert h4le)
  rw [hpref4, hfilt] at hg4
  exact not_isGreedy_1245 hg4

private theorem greatestCoin_1357 {n : ℕ} (hn : 0 < n) (hn10 : n ≤ 10) :
    greatestCoin ({1, 3, 5, 7} : Set ℕ) n =
      if 7 ≤ n then 7 else if 5 ≤ n then 5 else if 3 ≤ n then 3 else 1 := by
  rw [greatestCoin_eq_iff ⟨by simp, by rintro c (rfl | rfl | rfl | rfl) <;> omega⟩ hn]
  split_ifs <;> exact ⟨by simp, by omega, by rintro x (rfl | rfl | rfl | rfl) hx <;> omega⟩

/-- `{1, 3, 5, 7}` is totally greedy: all four prefixes `{1}`, `{1, 3}`, `{1, 3, 5}`, and
`{1, 3, 5, 7}` are greedy. -/
theorem isTotallyGreedy_1357 : IsTotallyGreedy ({1, 3, 5, 7} : Set ℕ) := by
  set C : Set ℕ := {1, 3, 5, 7}
  have hf : C.Finite := Set.Finite.insert 1
    (Set.Finite.insert 3 (Set.Finite.insert 5 (Set.finite_singleton 7)))
  have hC_card : hf.toFinset.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card C hf, Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by omega)]
  have hfilt1 : {c ∈ C | c ≤ 1} = ({1} : Set ℕ) := by
    ext x; change (x ∈ ({1, 3, 5, 7} : Set ℕ) ∧ x ≤ 1) ↔ x = 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hfilt2 : {c ∈ C | c ≤ 3} = ({1, 3} : Set ℕ) := by
    ext x; change (x ∈ ({1, 3, 5, 7} : Set ℕ) ∧ x ≤ 3) ↔ (x = 1 ∨ x = 3)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hfilt3 : {c ∈ C | c ≤ 5} = ({1, 3, 5} : Set ℕ) := by
    ext x; change (x ∈ ({1, 3, 5, 7} : Set ℕ) ∧ x ≤ 5) ↔ (x = 1 ∨ x = 3 ∨ x = 5)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  have hp1 := (prefixCoinSet_eq_of_filter hf 1 1 (by simp [C]) (by omega)
    (by rw [hfilt1, Set.ncard_singleton])).1
  have hp2 := (prefixCoinSet_eq_of_filter hf 3 2 (by simp [C]) (by omega)
    (by rw [hfilt2, Set.ncard_pair (by omega)])).1
  have hp3 := (prefixCoinSet_eq_of_filter hf 5 3 (by simp [C]) (by omega)
    (by rw [hfilt3, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by omega)])).1
  have hg135 : IsGreedy ({1, 3, 5} : Set ℕ) := by rw [cor_3pt (by omega) (by omega)]
  have hg1357 : IsGreedy C := by
    have hC3 : IsCoinSet ({1, 3, 5} : Set ℕ) :=
      ⟨by simp, by rintro c (rfl | rfl | rfl) <;> omega⟩
    have hmax3 : ∀ c ∈ ({1, 3, 5} : Set ℕ), c ≤ 5 := by rintro c (rfl | rfl | rfl) <;> omega
    have hopt := thm_opt_iff_le hC3 hg135 (by simp : 5 ∈ ({1, 3, 5} : Set ℕ))
      hmax3 (by omega : 5 < 7)
    dsimp only at hopt
    have hset : insert 7 ({1, 3, 5} : Set ℕ) = C := by
      ext x; simp only [C, Set.mem_insert_iff]; tauto
    rw [hset, (by decide : (7 + 5 - 1) / 5 = 2), (by decide : 2 * 5 = 10)] at hopt
    rw [hopt]
    have h1 : 1 ∈ C := by simp [C]
    have hgrd10 : grdCost C 10 = 2 := by
      rw [grdCost_of_pos h1 (by omega), greatestCoin_1357 (by omega) (by omega)]
      simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
      rw [grdCost_of_pos h1 (by omega), greatestCoin_1357 (by omega) (by omega)]; simp
    simpa using hgrd10.le
  rw [isTotallyGreedy_iff]
  intro k hk1 hkcard
  have hk4 : k ≤ 4 := by have := hkcard hf; omega
  interval_cases k
  · rw [hp1, hfilt1]; exact isGreedy_singleton_one
  · rw [hp2, hfilt2]; exact isGreedy_pair (by omega)
  · rw [hp3, hfilt3]; exact hg135
  · have hpref : prefixCoinSet C 4 = C := by
      have heq := prefixCoinSet_ncard hf
      rwa [Set.ncard_eq_toFinset_card C hf, hC_card] at heq
    rw [hpref]; exact hg1357

private theorem greatestCoin_157 {n : ℕ} (hn : 0 < n) (hn10 : n ≤ 10) :
    greatestCoin ({1, 5, 7} : Set ℕ) n =
      if 7 ≤ n then 7 else if 5 ≤ n then 5 else 1 := by
  rw [greatestCoin_eq_iff ⟨by simp, by rintro c (rfl | rfl | rfl) <;> omega⟩ hn]
  split_ifs <;> exact ⟨by simp, by omega, by rintro x (rfl | rfl | rfl) hx <;> omega⟩

/-- `{1, 5, 7}` is not greedy: at `10`, greedy uses `7 + 1 + 1 + 1` (cost `4`) while `5 + 5` has
cost `2`. -/
theorem not_isGreedy_157 : ¬ IsGreedy ({1, 5, 7} : Set ℕ) := by
  intro hg
  set C : Set ℕ := {1, 5, 7}
  have h1 : 1 ∈ C := by simp [C]
  have hgrd10 : grdCost C 10 = 4 := by
    rw [grdCost_of_pos h1 (by omega), greatestCoin_157 (by omega) (by omega)]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    rw [grdCost_of_pos h1 (by omega), greatestCoin_157 (by omega) (by omega)]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    rw [grdCost_of_pos h1 (by omega), greatestCoin_157 (by omega) (by omega)]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.reduceSub]
    rw [grdCost_of_pos h1 (by omega), greatestCoin_157 (by omega) (by omega)]; simp
  have hrep : IsRep C 10 (Finsupp.single 5 2) :=
    ⟨fun x hx ↦ by
      rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hx) with rfl; simp [C],
     by simp⟩
  have hopt : optCost C 10 ≤ 2 := by simpa using optCost_le hrep
  have := hg 10 (by omega); omega

/-- `{1, 3, 5, 7}` is not completely greedy because its sub-coin set `{1, 5, 7}` is not greedy. -/
theorem not_isCompletelyGreedy_1357 : ¬ IsCompletelyGreedy ({1, 3, 5, 7} : Set ℕ) :=
  fun hcg ↦ not_isGreedy_157
    (hcg {1, 5, 7} ⟨by rintro x (rfl | rfl | rfl) <;> simp, by simp⟩)

/-! ### Three-coin characterization of complete greediness -/

private theorem three_pt_greedy_of_consecutive {C : Set ℕ} (hC : IsCoinSet C) {n : ℕ}
    (hcard : ∀ hf : C.Finite, n ≤ hf.toFinset.card)
    (h3 : ∀ k, 3 ≤ k → k ≤ n → IsGreedy ({1, coin C (k - 1), coin C k} : Set ℕ))
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n) :
    IsGreedy ({1, coin C i, coin C j} : Set ℕ) := by
  rcases eq_or_lt_of_le hi1 with rfl | hi2
  · rw [coin_one hC]
    have hset : ({1, 1, coin C j} : Set ℕ) = ({1, coin C j} : Set ℕ) := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact isGreedy_pair (coin_pos hC (by omega) fun hf ↦ le_trans hjn (hcard hf))
  · have hci_pos : 0 < coin C i := coin_pos hC hi1 fun hf ↦ le_trans (by omega) (hcard hf)
    have hci_gt1 : 1 < coin C i := by
      rw [← coin_one hC]
      exact coin_lt_coin le_rfl hi2 fun hf ↦ le_trans (by omega) (hcard hf)
    have hbound : ∀ m, i < m → m ≤ n →
        ((coin C m + coin C i - 1) / coin C i) * (coin C i - 1) + 1 ≤ coin C m := by
      intro m him hmn
      induction m with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp him) with rfl | him'
        · exact (cor_3pt hci_gt1 (coin_lt_coin hi1 (Nat.lt_succ_self i)
            fun hf ↦ le_trans hmn (hcard hf))).mp (h3 (i + 1) (by omega) hmn)
        · have hm_le := ih him' (by omega)
          have hm_mul : coin C m ≤ ((coin C m + coin C i - 1) / coin C i) * coin C i :=
            le_mul_div_ceil hci_pos
          set q₁ := (coin C m + coin C i - 1) / coin C i
          set q₂ := (coin C (m + 1) + coin C m - 1) / coin C m
          have hcm_pos : 0 < coin C m :=
            coin_pos hC (by omega) fun hf ↦ le_trans (by omega) (hcard hf)
          have hcm_gt1 : 1 < coin C m := by
            rw [← coin_one hC]
            exact coin_lt_coin le_rfl (by omega) fun hf ↦ le_trans (by omega) (hcard hf)
          have hlt_m : coin C m < coin C (m + 1) :=
            coin_lt_coin (by omega) (Nat.lt_succ_self m) fun hf ↦ le_trans hmn (hcard hf)
          have hg_m := (cor_3pt hcm_gt1 hlt_m).mp (h3 (m + 1) (by omega) hmn)
          have hmp1_mul : coin C (m + 1) ≤ q₂ * coin C m := le_mul_div_ceil hcm_pos
          have hle_prod : coin C (m + 1) ≤ (q₂ * q₁) * coin C i :=
            hmp1_mul.trans ((Nat.mul_le_mul_left q₂ hm_mul).trans_eq
              (Nat.mul_assoc q₂ q₁ (coin C i)).symm)
          have hq_le := div_ceil_le_of_le_mul hci_pos hle_prod
          calc
            ((coin C (m + 1) + coin C i - 1) / coin C i) * (coin C i - 1) + 1
                ≤ (q₂ * q₁) * (coin C i - 1) + 1 :=
                  Nat.add_le_add_right (Nat.mul_le_mul_right _ hq_le) 1
            _ = q₂ * (q₁ * (coin C i - 1)) + 1 := by rw [Nat.mul_assoc]
            _ ≤ q₂ * (coin C m - 1) + 1 :=
                  Nat.add_le_add_right (Nat.mul_le_mul_left q₂ (by omega)) 1
            _ ≤ coin C (m + 1) := hg_m
    exact (cor_3pt hci_gt1 (coin_lt_coin hi1 hij fun hf ↦ le_trans hjn (hcard hf))).mpr
      (hbound j hij hjn)

/-- If every consecutive triple `{1, coin C (k - 1), coin C k}` for `3 ≤ k ≤ n` is greedy, then
the `n`-element prefix `prefixCoinSet C n` is completely greedy. -/
theorem isCompletelyGreedy_prefixCoinSet_of_three_pt {C : Set ℕ} (hC : IsCoinSet C)
    {n : ℕ} (hn : 1 ≤ n) (hcard : ∀ hf : C.Finite, n ≤ hf.toFinset.card)
    (h3 : ∀ k, 3 ≤ k → k ≤ n → IsGreedy ({1, coin C (k - 1), coin C k} : Set ℕ)) :
    IsCompletelyGreedy (prefixCoinSet C n) := by
  have hprefix : ∀ k, 1 ≤ k → k ≤ n → IsCompletelyGreedy (prefixCoinSet C k) := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with h1 | hk1'
      · obtain rfl : k = 0 := by omega
        intro S hS
        have hS_eq : S = ({1} : Set ℕ) := by
          apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hS.2)
          intro c hc
          have hc_pref := hS.1 hc
          have hc_le := le_coin_of_mem_prefixCoinSet (fun hf ↦ le_trans hkn (hcard hf)) hc_pref
          rw [coin_one hC] at hc_le
          have hc_ge := hC.one_le_of_mem (prefixCoinSet_subset C 1 hc_pref)
          simp only [Set.mem_singleton_iff]; omega
        rw [hS_eq]; exact isGreedy_singleton_one
      · have ihk := ih (by omega) (by omega)
        have hk1_card : ∀ hf : C.Finite, k + 1 ≤ hf.toFinset.card :=
          fun hf ↦ le_trans hkn (hcard hf)
        intro S hS
        by_cases hck : coin C (k + 1) ∈ S
        · set S' := S \ {coin C (k + 1)}
          have hck_gt1 : 1 < coin C (k + 1) := by
            have h := coin_lt_coin le_rfl (by omega : 1 < k + 1) hk1_card; rwa [coin_one hC] at h
          have h1S' : 1 ∈ S' := ⟨hS.2, by simp; omega⟩
          have hS'_sub : S' ⊆ prefixCoinSet C k := fun x hx ↦ by
            have hx_pref := hS.1 hx.1
            rw [prefixCoinSet_succ k hk1_card, Set.mem_insert_iff] at hx_pref
            exact hx_pref.elim (fun h ↦ absurd h hx.2) id
          have hS'_sub_coin : IsSubCoinSet S' (prefixCoinSet C k) := ⟨hS'_sub, h1S'⟩
          have hgS' : IsGreedy S' := ihk S' hS'_sub_coin
          have hS'_coin : IsCoinSet S' :=
            hS'_sub_coin.isCoinSet (isCoinSet_prefixCoinSet hC (by omega))
          have hfS' : S'.Finite := (finite_prefixCoinSet C k).subset hS'_sub
          have hneS' : hfS'.toFinset.Nonempty := ⟨1, hfS'.mem_toFinset.mpr h1S'⟩
          set c_star := hfS'.toFinset.max' hneS'
          have hc_star_mem : c_star ∈ S' := hfS'.mem_toFinset.mp (Finset.max'_mem _ hneS')
          have hmaxS' : ∀ c ∈ S', c ≤ c_star :=
            fun c hc ↦ Finset.le_max' _ c (hfS'.mem_toFinset.mpr hc)
          have hc_star_lt : c_star < coin C (k + 1) :=
            mem_prefixCoinSet_lt_succ hk1_card (hS'_sub hc_star_mem)
          have hS_ins : insert (coin C (k + 1)) S' = S := by
            rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hck]
          have hopt := thm_opt_iff_le hS'_coin hgS' hc_star_mem hmaxS' hc_star_lt
          dsimp only at hopt
          rw [hS_ins] at hopt
          rw [hopt]
          have hS_coin : IsCoinSet S := hS.isCoinSet (isCoinSet_prefixCoinSet hC (by omega))
          have hmaxS : ∀ c ∈ S, c ≤ coin C (k + 1) := fun c hc ↦
            if hceq : c = coin C (k + 1) then hceq.le else (hmaxS' c ⟨hc, hceq⟩).trans hc_star_lt.le
          set m := (coin C (k + 1) + c_star - 1) / c_star
          have hc_star_pos : 0 < c_star := hS'_coin.pos_of_mem hc_star_mem
          have hm_pos : 1 ≤ m := Nat.div_pos (by omega) hc_star_pos
          have hck_le : coin C (k + 1) ≤ m * c_star := le_mul_div_ceil hc_star_pos
          have hgrd_m : grdCost S (m * c_star) ≤ 1 + (m * c_star - coin C (k + 1)) := by
            rw [grdCost_of_pos hS_coin.1 (Nat.mul_pos hm_pos hc_star_pos),
              greatestCoin_eq_max hS_coin hck hmaxS hck_le]
            exact Nat.add_le_add_left (grdCost_le_self hS_coin.1 _) 1
          obtain ⟨_, i, hi1, hik, hc_star_eq⟩ := hS'_sub hc_star_mem
          have hg3 : IsGreedy ({1, c_star, coin C (k + 1)} : Set ℕ) :=
            hc_star_eq ▸ three_pt_greedy_of_consecutive hC hcard h3 hi1 (by omega) hkn
          have hcor : m * (c_star - 1) + 1 ≤ coin C (k + 1) :=
            (cor_3pt_le hc_star_pos hc_star_lt.le).mp hg3
          have hm_eq : m * (c_star - 1) + m = m * c_star := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hc_star_pos]
          omega
        · exact ihk S ⟨fun x hx ↦ by
            have hx_pref := hS.1 hx
            rw [prefixCoinSet_succ k hk1_card, Set.mem_insert_iff] at hx_pref
            exact hx_pref.elim (fun h ↦ absurd (h ▸ hx) hck) id, hS.2⟩
  exact hprefix n hn le_rfl

private theorem subCoinSet_triple_of_consecutive {C : Set ℕ} (hC : IsCoinSet C)
    {k : ℕ} (hk3 : 3 ≤ k) (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) :
    IsSubCoinSet ({1, coin C (k - 1), coin C k} : Set ℕ) C ∧
      ({1, coin C (k - 1), coin C k} : Set ℕ).ncard = 3 := by
  have hk1_card : ∀ hf : C.Finite, k - 1 ≤ hf.toFinset.card :=
    fun hf ↦ le_trans (by omega) (hcard hf)
  have hsub : IsSubCoinSet ({1, coin C (k - 1), coin C k} : Set ℕ) C := by
    refine ⟨?_, by simp⟩
    rintro x (rfl | rfl | rfl)
    · exact hC.1
    · exact coin_mem (by omega) hk1_card
    · exact coin_mem (by omega) hcard
  have hlt1 : 1 < coin C (k - 1) := by
    have h := coin_lt_coin le_rfl (by omega : 1 < k - 1) hk1_card
    rwa [coin_one hC] at h
  have hlt2 : coin C (k - 1) < coin C k := coin_lt_coin (by omega) (by omega) hcard
  have hnc : ({1, coin C (k - 1), coin C k} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp; omega), Set.ncard_pair (by omega)]
  exact ⟨hsub, hnc⟩

/-- Three-coin characterization of complete greediness for finite coin sets. -/
theorem prop_3pt_gc {C : Set ℕ} (hC : IsCoinSet C) (hf : C.Finite) :
    [IsCompletelyGreedy C,
      ∀ S, IsSubCoinSet S C → S.ncard = 3 → IsGreedy S,
      ∀ k, 3 ≤ k → k ≤ C.ncard → IsGreedy ({1, coin C (k - 1), coin C k} : Set ℕ)].TFAE := by
  have hcard : ∀ hf' : C.Finite, C.ncard ≤ hf'.toFinset.card :=
    fun hf' ↦ by rw [Set.ncard_eq_toFinset_card C hf']
  tfae_have 1 → 2 := fun hcg S hSC _ ↦ hcg S hSC
  tfae_have 2 → 3 := fun h3 k hk3 hkn ↦
    let ⟨hsub, hnc⟩ := subCoinSet_triple_of_consecutive hC hk3 (fun hf' ↦ le_trans hkn (hcard hf'))
    h3 _ hsub hnc
  tfae_have 3 → 1 := by
    intro h3
    have h1le : 1 ≤ C.ncard := by
      rw [Set.ncard_eq_toFinset_card C hf]
      exact Finset.card_pos.mpr ⟨1, hf.mem_toFinset.mpr hC.1⟩
    have hcg := isCompletelyGreedy_prefixCoinSet_of_three_pt hC h1le hcard h3
    rwa [prefixCoinSet_ncard hf] at hcg
  tfae_finish

/-- Three-coin characterization of complete greediness for infinite coin sets. -/
theorem prop_3pt_gc_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite) :
    [IsCompletelyGreedy C,
      ∀ S, IsSubCoinSet S C → S.ncard = 3 → IsGreedy S,
      ∀ k ≥ 3, IsGreedy ({1, coin C (k - 1), coin C k} : Set ℕ)].TFAE := by
  tfae_have 1 → 2 := fun hcg S hSC _ ↦ hcg S hSC
  tfae_have 2 → 3 := fun h3 k hk3 ↦
    let ⟨hsub, hnc⟩ := subCoinSet_triple_of_consecutive hC hk3 (fun hf ↦ absurd hf hinf)
    h3 _ hsub hnc
  tfae_have 3 → 1 := by
    intro h3
    rw [isCompletelyGreedy_iff_forall_prefix hC hinf]
    intro n hn
    exact isCompletelyGreedy_prefixCoinSet_of_three_pt hC hn
      (fun hf ↦ absurd hf hinf) (fun k hk3 _ ↦ h3 k hk3)
  tfae_finish

/-! ### Exponential lower bounds and logarithmic counting bounds -/

private theorem two_le_optCost_of_lt {P : Set ℕ} (hP : IsCoinSet P) {N : ℕ} (hN : 0 < N)
    (hlt : ∀ c ∈ P, c < N) : 2 ≤ optCost P N := by
  refine le_optCost hP fun γ hγ ↦ ?_
  by_contra hlt2
  have hne0 : γ ≠ 0 := by rintro rfl; have hsum := hγ.2; rw [Finsupp.sum_zero_index] at hsum; omega
  obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.mpr hne0
  have hc_pos : 1 ≤ γ c := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hc)
  have hc_le : γ c ≤ repCost γ := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (γ x)) hc
  have hsupp : γ.support = {c} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hc, fun x hx ↦ ?_⟩
    by_contra hxc
    have hx_pos : 1 ≤ γ x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    have hadd : γ c + γ x ≤ repCost γ :=
      Finset.add_le_sum (fun y _ ↦ Nat.zero_le (γ y)) hc hx (Ne.symm hxc)
    omega
  have hsum := hγ.2
  rw [Finsupp.sum, hsupp, Finset.sum_singleton] at hsum
  have hc_eq : γ c = 1 := by omega
  rw [hc_eq, one_mul] at hsum
  exact absurd (hlt c (hγ.1 hc)) (by omega)

private theorem two_mul_coin_le_coin_succ {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    {m : ℕ} (hm1 : 1 ≤ m) (hcard : ∀ hf : C.Finite, m + 1 ≤ hf.toFinset.card) :
    2 * coin C m ≤ coin C (m + 1) := by
  have hm_card : ∀ hf : C.Finite, m ≤ hf.toFinset.card := fun hf ↦ le_trans (by omega) (hcard hf)
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · have hlt12 := coin_lt_coin le_rfl (by omega : 1 < 1 + 1) hcard
    rw [coin_one hC] at hlt12 ⊢; omega
  · have hcm_pos : 0 < coin C m := coin_pos hC hm1 hm_card
    have hcm_gt1 : 1 < coin C m := by
      have h := coin_lt_coin le_rfl hm2 hm_card; rwa [coin_one hC] at h
    have hlt_m : coin C m < coin C (m + 1) := coin_lt_coin hm1 (Nat.lt_succ_self m) hcard
    have hsub : IsSubCoinSet ({1, coin C m, coin C (m + 1)} : Set ℕ) C :=
      ⟨fun x hx ↦ by
        rcases hx with rfl | rfl | rfl
        · exact hC.1
        · exact coin_mem hm1 hm_card
        · exact coin_mem (by omega) hcard,
       by simp⟩
    have hcor := (cor_3pt hcm_gt1 hlt_m).mp (hcg _ hsub)
    have hdiv2 := two_le_div_ceil_of_lt hcm_pos hlt_m
    have hge_sub : 2 * coin C m - 1 ≤ coin C (m + 1) := by
      have := Nat.mul_le_mul_right (coin C m - 1) hdiv2; omega
    by_contra hlt_double
    have hcn_eq : coin C (m + 1) = 2 * coin C m - 1 := by omega
    set P := prefixCoinSet C (m + 1)
    set N := 2 * coin C m
    have hP_coin : IsCoinSet P := isCoinSet_prefixCoinSet hC (by omega)
    have hcm_P : coin C m ∈ P := ⟨coin_mem hm1 hm_card, m, hm1, by omega, rfl⟩
    have hcmp1_P : coin C (m + 1) ∈ P := ⟨coin_mem (by omega) hcard, m + 1, by omega, le_rfl, rfl⟩
    have hopt_ge : 2 ≤ optCost P N := two_le_optCost_of_lt hP_coin (by omega)
      fun c hc ↦ by have := le_coin_of_mem_prefixCoinSet hcard hc; omega
    set α : ℕ →₀ ℕ := Finsupp.single (coin C m) 2
    set β : ℕ →₀ ℕ := Finsupp.single (coin C (m + 1)) 1 + Finsupp.single 1 1
    have hα_rep : IsRep P N α :=
      ⟨fun x hx ↦ by
        rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hx) with rfl; exact hcm_P,
       by simp [α, N, mul_comm]⟩
    have hβ_rep : IsRep P N β :=
      ⟨fun x hx ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h <;>
          rcases Finset.mem_singleton.mp (Finsupp.support_single_subset h) with rfl
        · exact hcmp1_P
        · exact hP_coin.1,
       by rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
          simp [hcn_eq, N]; omega⟩
    have hopt_eq : optCost (prefixCoinSet C (m + 1)) N = 2 :=
      le_antisymm (by simpa [α] using optCost_le hα_rep) hopt_ge
    obtain ⟨w, _, huniq⟩ := htu (m + 1) (by omega) hcard N (by omega)
    have heq : α = β :=
      (huniq α ⟨hα_rep, by simp [α, hopt_eq]⟩).trans (huniq β ⟨hβ_rep, by simp [β, hopt_eq]⟩).symm
    have hcm_eval := DFunLike.congr_fun heq (coin C m)
    have hne1 : coin C (m + 1) ≠ coin C m := hlt_m.ne'
    have hne2 : (1 : ℕ) ≠ coin C m := hcm_gt1.ne
    simp [α, β, hne1, hne2] at hcm_eval

private theorem lemma_bin_lb_aux {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    {k i : ℕ} (hk1 : 1 ≤ k) (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card)
    (hi : i ≤ k - 1) : 2 ^ i * coin C (k - i) ≤ coin C k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ih' := ih (by omega)
    have hkmi : 1 ≤ k - i - 1 := by omega
    have hsub_eq : k - i - 1 + 1 = k - i := by omega
    have h2 := two_mul_coin_le_coin_succ hC hcg htu hkmi (fun hf ↦ le_trans (by omega) (hcard hf))
    rw [hsub_eq] at h2
    have hsub1 : k - (i + 1) = k - i - 1 := by omega
    rw [hsub1, pow_succ]
    calc
      2 ^ i * 2 * coin C (k - i - 1) = 2 ^ i * (2 * coin C (k - i - 1)) := by ring
      _ ≤ 2 ^ i * coin C (k - i) := Nat.mul_le_mul_left _ h2
      _ ≤ coin C k := ih'

/-- Binary lower bound for finite completely greedy, totally unique coin sets: for `1 ≤ k ≤ C.ncard`
and `i ≤ k - 1`, `2 ^ i * coin C (k - i) ≤ coin C k`. -/
theorem lemma_bin_lb {C : Set ℕ} (hC : IsCoinSet C) (hf : C.Finite)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    {k i : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ C.ncard) (hi : i ≤ k - 1) :
    2 ^ i * coin C (k - i) ≤ coin C k :=
  lemma_bin_lb_aux hC hcg htu hk1
    (fun _ ↦ by rw [← Set.ncard_eq_toFinset_card C hf]; exact hk) hi

/-- Binary lower bound for infinite completely greedy, totally unique coin sets: for `1 ≤ k` and
`i ≤ k - 1`, `2 ^ i * coin C (k - i) ≤ coin C k`. -/
theorem lemma_bin_lb_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    {k i : ℕ} (hk1 : 1 ≤ k) (hi : i ≤ k - 1) :
    2 ^ i * coin C (k - i) ≤ coin C k :=
  lemma_bin_lb_aux hC hcg htu hk1 (fun hf ↦ absurd hf hinf) hi

private theorem two_pow_sub_one_le_coin_aux {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    {k : ℕ} (hk1 : 1 ≤ k) (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) :
    2 ^ (k - 1) ≤ coin C k := by
  have h := lemma_bin_lb_aux hC hcg htu hk1 hcard (le_rfl : k - 1 ≤ k - 1)
  have h1 : k - (k - 1) = 1 := by omega
  rwa [h1, coin_one hC, mul_one] at h

/-- Exponential lower bound `2 ^ (k - 1) ≤ coin C k` for finite completely greedy, totally unique
coin sets. -/
theorem two_pow_sub_one_le_coin {C : Set ℕ} (hC : IsCoinSet C) (hf : C.Finite)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ C.ncard) : 2 ^ (k - 1) ≤ coin C k :=
  two_pow_sub_one_le_coin_aux hC hcg htu hk1
    (fun _ ↦ by rw [← Set.ncard_eq_toFinset_card C hf]; exact hk)

/-- Exponential lower bound `2 ^ (k - 1) ≤ coin C k` for infinite completely greedy, totally unique
coin sets. -/
theorem two_pow_sub_one_le_coin_of_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    {k : ℕ} (hk1 : 1 ≤ k) : 2 ^ (k - 1) ≤ coin C k :=
  two_pow_sub_one_le_coin_aux hC hcg htu hk1 (fun hf ↦ absurd hf hinf)

private theorem coin_coinCount_le_of_pos {C : Set ℕ} {N : ℕ} (hk : 1 ≤ coinCount C N) :
    (∀ hf : C.Finite, coinCount C N ≤ hf.toFinset.card) ∧ coin C (coinCount C N) ≤ N := by
  classical
  set k := coinCount C N
  have hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card := fun hf ↦ by
    change coinCount C N ≤ hf.toFinset.card; rw [coinCount_eq_card]
    exact Finset.card_le_card fun x hx ↦ hf.mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  refine ⟨hcard, ?_⟩
  by_contra hlt
  have hsub : (Finset.Icc 1 N).filter (· ∈ C) ⊆ (Finset.Icc 1 (k - 1)).image (coin C) := by
    intro x hx
    obtain ⟨hxIcc, hxC⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hxN⟩ := Finset.mem_Icc.mp hxIcc
    obtain ⟨j, hj1, hjc, rfl⟩ := exists_coin_eq hxC
    refine Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj1, ?_⟩)
    by_contra hjk; have hle := coin_le_coin hk (by omega) hjc; omega
  have hle_card : k ≤ ((Finset.Icc 1 (k - 1)).image (coin C)).card := by
    change coinCount C N ≤ ((Finset.Icc 1 (k - 1)).image (coin C)).card
    rw [coinCount_eq_card]; exact Finset.card_le_card hsub
  have himg : ((Finset.Icc 1 (k - 1)).image (coin C)).card ≤ k - 1 :=
    Finset.card_image_le.trans_eq (by simp)
  omega

/-- Logarithmic upper bound `coinCount C N ≤ Nat.clog 2 (N + 1)` for completely greedy,
totally unique coin sets (both finite and infinite). -/
theorem coinCount_le_clog_of_totallyUnique {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C) (N : ℕ) :
    coinCount C N ≤ Nat.clog 2 (N + 1) := by
  rcases Nat.eq_zero_or_pos (coinCount C N) with h0 | hk1
  · simp [h0]
  · obtain ⟨hk_card, hck_le⟩ := coin_coinCount_le_of_pos hk1
    have hpow := (two_pow_sub_one_le_coin_aux hC hcg htu hk1 hk_card).trans hck_le
    have hlt :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega : 2 ^ (coinCount C N - 1) < N + 1)
    omega

/-- Real-ceiling logarithmic counting bound `(coinCount C N : ℝ) ≤ ⌈Real.log (N + 1) / Real.log 2⌉₊`
for completely greedy, totally unique coin sets (both finite and infinite). -/
theorem coinCount_le_ceil_log_of_totallyUnique {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C) (N : ℕ) :
    (coinCount C N : ℝ) ≤ ⌈Real.log (N + 1) / Real.log 2⌉₊ := by
  rcases Nat.eq_zero_or_pos (coinCount C N) with h0 | hk1
  · simp [h0]
  · obtain ⟨hk_card, hck_le⟩ := coin_coinCount_le_of_pos hk1
    have hpow := (two_pow_sub_one_le_coin_aux hC hcg htu hk1 hk_card).trans hck_le
    have hltR : ((2 : ℝ) ^ (coinCount C N - 1)) < (N : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 ^ (coinCount C N - 1) < N + 1)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt : ((coinCount C N - 1 : ℕ) : ℝ) * Real.log 2 < Real.log ((N : ℝ) + 1) := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) hltR
    have hceil := Nat.lt_ceil.mpr ((lt_div_iff₀ hlog2).mpr hlog_lt)
    exact_mod_cast (by omega : coinCount C N ≤ ⌈Real.log ((N : ℝ) + 1) / Real.log 2⌉₊)

private theorem two_pow_sub_two_add_one_le_coin_aux {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) {k : ℕ} (hk2 : 2 ≤ k)
    (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) : 2 ^ (k - 2) + 1 ≤ coin C k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk2 with h2 | hk2'
    · obtain rfl : k = 1 := by omega
      have hlt := coin_lt_coin le_rfl (by omega : 1 < 1 + 1) hcard
      rw [coin_one hC] at hlt; omega
    · have hk_card : ∀ hf : C.Finite, k ≤ hf.toFinset.card :=
        fun hf ↦ le_trans (by omega) (hcard hf)
      have ihk := ih (by omega) hk_card
      have hck_pos : 0 < coin C k := coin_pos hC (by omega) hk_card
      have hck_gt1 : 1 < coin C k := by
        have h := coin_lt_coin le_rfl (by omega : 1 < k) hk_card; rwa [coin_one hC] at h
      have hlt : coin C k < coin C (k + 1) := coin_lt_coin (by omega) (Nat.lt_succ_self k) hcard
      have hsub : IsSubCoinSet ({1, coin C k, coin C (k + 1)} : Set ℕ) C :=
        ⟨fun x hx ↦ by
          rcases hx with rfl | rfl | rfl
          · exact hC.1
          · exact coin_mem (by omega) hk_card
          · exact coin_mem (by omega) hcard,
         by simp⟩
      have hcor := (cor_3pt hck_gt1 hlt).mp (hcg _ hsub)
      have hdiv2 := two_le_div_ceil_of_lt hck_pos hlt
      have h2le : 2 * (coin C k - 1) + 1 ≤ coin C (k + 1) := by
        have := Nat.mul_le_mul_right (coin C k - 1) hdiv2; omega
      have hpow : 2 ^ ((k + 1) - 2) + 1 = 2 * 2 ^ (k - 2) + 1 := by
        rw [show (k + 1) - 2 = (k - 2) + 1 by omega, pow_succ']
      omega

/-- Exponential lower bound `2 ^ (k - 2) + 1 ≤ coin C k` (`k ≥ 2`) for finite completely greedy
coin sets without uniqueness. -/
theorem two_pow_sub_two_add_one_le_coin {C : Set ℕ} (hC : IsCoinSet C) (hf : C.Finite)
    (hcg : IsCompletelyGreedy C) {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ C.ncard) :
    2 ^ (k - 2) + 1 ≤ coin C k :=
  two_pow_sub_two_add_one_le_coin_aux hC hcg hk2
    (fun _ ↦ by rw [← Set.ncard_eq_toFinset_card C hf]; exact hk)

/-- Exponential lower bound `2 ^ (k - 2) + 1 ≤ coin C k` (`k ≥ 2`) for infinite completely greedy
coin sets without uniqueness. -/
theorem two_pow_sub_two_add_one_le_coin_of_infinite {C : Set ℕ} (hC : IsCoinSet C)
    (hinf : C.Infinite) (hcg : IsCompletelyGreedy C) {k : ℕ} (hk2 : 2 ≤ k) :
    2 ^ (k - 2) + 1 ≤ coin C k :=
  two_pow_sub_two_add_one_le_coin_aux hC hcg hk2 (fun hf ↦ absurd hf hinf)

/-- Exponential lower bound `2 ^ (k - 2) ≤ coin C k` (`k ≥ 1`) for finite completely greedy coin
sets. -/
theorem two_pow_sub_two_le_coin {C : Set ℕ} (hC : IsCoinSet C) (hf : C.Finite)
    (hcg : IsCompletelyGreedy C) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ C.ncard) :
    2 ^ (k - 2) ≤ coin C k :=
  (eq_or_lt_of_le hk1).elim (fun h ↦ by subst h; simp [coin_one hC])
    fun hk2 ↦ le_trans (Nat.le_succ _) (two_pow_sub_two_add_one_le_coin hC hf hcg hk2 hk)

/-- Exponential lower bound `2 ^ (k - 2) ≤ coin C k` (`k ≥ 1`) for infinite completely greedy coin
sets. -/
theorem two_pow_sub_two_le_coin_of_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {k : ℕ} (hk1 : 1 ≤ k) :
    2 ^ (k - 2) ≤ coin C k :=
  (eq_or_lt_of_le hk1).elim (fun h ↦ by subst h; simp [coin_one hC])
    fun hk2 ↦ le_trans (Nat.le_succ _) (two_pow_sub_two_add_one_le_coin_of_infinite hC hinf hcg hk2)

/-- Logarithmic upper bound `coinCount C N ≤ Nat.log 2 (N - 1) + 2` (`N ≥ 2`) for completely
greedy coin sets (both finite and infinite). -/
theorem coinCount_le_log_add_two {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) {N : ℕ} (hN : 2 ≤ N) :
    coinCount C N ≤ Nat.log 2 (N - 1) + 2 := by
  rcases le_or_gt (coinCount C N) 2 with hk2 | hk3
  · omega
  · obtain ⟨hk_card, hck_le⟩ := coin_coinCount_le_of_pos (by omega : 1 ≤ coinCount C N)
    have hpow := (two_pow_sub_two_add_one_le_coin_aux hC hcg (by omega) hk_card).trans hck_le
    have hlog := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : N - 1 ≠ 0)).mpr
      (by omega : 2 ^ (coinCount C N - 2) ≤ N - 1)
    omega

/-- Real-floor logarithmic counting bound
`(coinCount C N : ℝ) ≤ ⌊Real.log (N - 1) / Real.log 2⌋₊ + 2` (`N ≥ 2`) for completely greedy
coin sets (both finite and infinite). -/
theorem coinCount_le_log_add_two_real {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) {N : ℕ} (hN : 2 ≤ N) :
    (coinCount C N : ℝ) ≤ ⌊Real.log (N - 1) / Real.log 2⌋₊ + 2 := by
  rcases le_or_gt (coinCount C N) 2 with hk2 | hk3
  · have hkR : (coinCount C N : ℝ) ≤ 2 := by exact_mod_cast hk2
    have hfl : (0 : ℝ) ≤ ⌊Real.log ((N : ℝ) - 1) / Real.log 2⌋₊ := Nat.cast_nonneg _
    linarith
  · obtain ⟨hk_card, hck_le⟩ := coin_coinCount_le_of_pos (by omega : 1 ≤ coinCount C N)
    have hpow := (two_pow_sub_two_add_one_le_coin_aux hC hcg (by omega) hk_card).trans hck_le
    have hleR : ((2 : ℝ) ^ (coinCount C N - 2)) ≤ (N : ℝ) - 1 := by
      have hcast : ((2 ^ (coinCount C N - 2) : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_le : ((coinCount C N - 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((N : ℝ) - 1) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hleR
    have hfl := Nat.le_floor ((le_div_iff₀ hlog2).mpr hlog_le)
    exact_mod_cast (by omega : coinCount C N ≤ ⌊Real.log ((N : ℝ) - 1) / Real.log 2⌋₊ + 2)

/-! ### Divisibility uniqueness and binary characterization -/

private theorem coin_dvd_of_le {C : Set ℕ}
    (hdiv : ∀ k, 1 ≤ k → (∀ hf : C.Finite, k + 1 ≤ hf.toFinset.card) →
      coin C k ∣ coin C (k + 1))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hcard : ∀ hf : C.Finite, b ≤ hf.toFinset.card) :
    coin C a ∣ coin C b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    exact dvd_trans (ih (by omega) fun hf ↦ le_trans (by omega) (hcard hf))
      (hdiv (a + d) (by omega) fun hf ↦ by have := hcard hf; omega)

private theorem subCoinSet_div_of_div {S C : Set ℕ} (hSC : IsSubCoinSet S C)
    (hdiv : ∀ k, 1 ≤ k → (∀ hf : C.Finite, k + 1 ≤ hf.toFinset.card) →
      coin C k ∣ coin C (k + 1))
    {k : ℕ} (hk1 : 1 ≤ k) (hkS : ∀ hf : S.Finite, k + 1 ≤ hf.toFinset.card) :
    coin S k ∣ coin S (k + 1) := by
  have hmem1 := hSC.1 (coin_mem hk1 fun hf ↦ le_trans (by omega) (hkS hf))
  have hmem2 := hSC.1 (coin_mem (by omega) hkS)
  obtain ⟨a, ha1, hac, ha_eq⟩ := exists_coin_eq hmem1
  obtain ⟨b, hb1, hbc, hb_eq⟩ := exists_coin_eq hmem2
  have hlt : coin C a < coin C b := by
    rw [ha_eq, hb_eq]; exact coin_lt_coin hk1 (Nat.lt_succ_self k) hkS
  have hab : a ≤ b := by
    by_contra hba
    have hlt' := coin_lt_coin hb1 (Nat.not_le.mp hba) fun hf ↦ le_trans (by omega) (hac hf)
    omega
  rw [← ha_eq, ← hb_eq]
  exact coin_dvd_of_le hdiv ha1 hab hbc

private theorem isGreedy_of_div_finite {D : Set ℕ} (hD : IsCoinSet D) (hf : D.Finite)
    (hdiv : ∀ k, 1 ≤ k → k + 1 ≤ D.ncard → coin D k ∣ coin D (k + 1)) :
    IsGreedy D := by
  have hcg : IsCompletelyGreedy D := ((prop_3pt_gc hD hf).out 1 3).mpr fun k hk3 hkn ↦ ?_
  · exact hcg.isGreedy hD
  · have hk1_card : ∀ hf' : D.Finite, k - 1 ≤ hf'.toFinset.card :=
      fun _ ↦ by rw [← Set.ncard_eq_toFinset_card D hf]; omega
    have hk_card : ∀ hf' : D.Finite, k ≤ hf'.toFinset.card :=
      fun _ ↦ by rw [← Set.ncard_eq_toFinset_card D hf]; exact hkn
    have hcm_pos : 0 < coin D (k - 1) := coin_pos hD (by omega) hk1_card
    have hcm_gt1 : 1 < coin D (k - 1) := by
      have h := coin_lt_coin le_rfl (by omega : 1 < k - 1) hk1_card; rwa [coin_one hD] at h
    have hlt : coin D (k - 1) < coin D k := coin_lt_coin (by omega) (by omega) hk_card
    obtain ⟨q, hq⟩ := hdiv (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at hq
    have hq2 : 2 ≤ q := by
      by_contra hq1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : q ≤ 1) with rfl | rfl <;> omega
    have hdiv_eq : (coin D k + coin D (k - 1) - 1) / coin D (k - 1) = q := by
      have hdecomp : coin D k + coin D (k - 1) - 1 =
          (coin D (k - 1) - 1) + q * coin D (k - 1) := by rw [hq, Nat.mul_comm]; omega
      rw [hdecomp, Nat.add_mul_div_right _ _ hcm_pos,
        Nat.div_eq_of_lt (by omega : coin D (k - 1) - 1 < coin D (k - 1)), zero_add]
    rw [cor_3pt hcm_gt1 hlt, hdiv_eq]
    have h2le : 2 * (coin D (k - 1) - 1) + 1 ≤ q * (coin D (k - 1) - 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hq2) 1
    have hmul : (coin D (k - 1) - 1) * q + q = coin D k := by
      rw [hq, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hcm_pos]
    have hcomm : q * (coin D (k - 1) - 1) = (coin D (k - 1) - 1) * q := Nat.mul_comm _ _
    omega

private theorem mul_coin_lt_succ_of_minimal {D : Set ℕ} (hD : IsCoinSet D) (hf : D.Finite)
    (hdiv : ∀ k, 1 ≤ k → k + 1 ≤ D.ncard → coin D k ∣ coin D (k + 1))
    {N : ℕ} {γ : ℕ →₀ ℕ} (hγ_rep : IsRep D N γ) (hγ_cost : repCost γ = optCost D N)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 ≤ D.ncard) :
    γ (coin D k) * coin D k < coin D (k + 1) := by
  have hcard : ∀ hf' : D.Finite, D.ncard ≤ hf'.toFinset.card :=
    fun _ ↦ by rw [← Set.ncard_eq_toFinset_card D hf]
  by_contra hle
  have hle' : coin D (k + 1) ≤ γ (coin D k) * coin D k := Nat.not_lt.mp hle
  obtain ⟨q, hq⟩ := hdiv k hk1 hkn
  have hck_pos : 0 < coin D k := coin_pos hD hk1 fun hf' ↦ le_trans (by omega) (hcard hf')
  have hlt_k : coin D k < coin D (k + 1) :=
    coin_lt_coin hk1 (Nat.lt_succ_self k) fun hf' ↦ le_trans hkn (hcard hf')
  have hq2 : 2 ≤ q := by
    by_contra hq1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : q ≤ 1) with rfl | rfl <;> omega
  have hq_le : q ≤ γ (coin D k) := Nat.le_of_mul_le_mul_left (by nlinarith) hck_pos
  set γ' : ℕ →₀ ℕ :=
    Finsupp.update γ (coin D k) (γ (coin D k) - q) + Finsupp.single (coin D (k + 1)) 1
  have hdecomp : γ' + Finsupp.single (coin D k) q = γ + Finsupp.single (coin D (k + 1)) 1 := by
    ext x; by_cases hx1 : x = coin D k
    · subst hx1; simp [γ', hlt_k.ne', hq_le]
    · by_cases hx2 : x = coin D (k + 1)
      · subst hx2; simp [γ', hx1]
      · simp [γ', hx1, hx2]
  have hγ'_supp : (↑γ'.support : Set ℕ) ⊆ D := fun x hx ↦ by
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx' | hx'
    · rw [Finsupp.mem_support_iff, Finsupp.update_apply] at hx'
      split_ifs at hx' with hxc
      · subst hxc; exact coin_mem hk1 fun hf' ↦ le_trans (by omega) (hcard hf')
      · exact hγ_rep.1 (Finsupp.mem_support_iff.mpr hx')
    · rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hx') with rfl
      exact coin_mem (by omega) fun hf' ↦ le_trans hkn (hcard hf')
  have hsum_rhs : (γ + Finsupp.single (coin D (k + 1)) 1).sum (fun x m ↦ m * x) =
      N + coin D (k + 1) := by
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), hγ_rep.2]; simp
  have hsum_eq := congrArg (fun δ : ℕ →₀ ℕ ↦ δ.sum fun x m ↦ m * x) hdecomp
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring), hsum_rhs] at hsum_eq
  simp only [Finsupp.sum_single_index, zero_mul] at hsum_eq
  have hγ'_sum : γ'.sum (fun x m ↦ m * x) = N := by
    rw [hq, mul_comm (coin D k) q] at hsum_eq; omega
  have hcost_eq := congrArg repCost hdecomp
  simp only [repCost_add, repCost_single] at hcost_eq
  have hopt_le := optCost_le ⟨hγ'_supp, hγ'_sum⟩; omega

private theorem sum_Icc_coin_eq {D : Set ℕ} (hf : D.Finite) {N : ℕ} {γ : ℕ →₀ ℕ}
    (hγ_rep : IsRep D N γ) : ∑ j ∈ Finset.Icc 1 D.ncard, γ (coin D j) * coin D j = N := by
  have hcard : ∀ hf' : D.Finite, D.ncard ≤ hf'.toFinset.card :=
    fun _ ↦ by rw [← Set.ncard_eq_toFinset_card D hf]
  have hinj : Set.InjOn (coin D) (Finset.Icc 1 D.ncard : Set ℕ) := fun a ha b hb hab ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (coin_lt_coin ha.1 h fun hf' ↦ le_trans hb.2 (hcard hf')).ne
    · rfl
    · exact absurd hab.symm (coin_lt_coin hb.1 h fun hf' ↦ le_trans ha.2 (hcard hf')).ne
  have himg : (Finset.Icc 1 D.ncard).image (coin D) = hf.toFinset := by
    ext c; simp only [Finset.mem_image, Finset.mem_Icc, Set.Finite.mem_toFinset]
    refine ⟨?_, fun hc ↦ ?_⟩
    · rintro ⟨j, ⟨hj1, hjn⟩, rfl⟩; exact coin_mem hj1 fun hf' ↦ le_trans hjn (hcard hf')
    · obtain ⟨j, hj1, hjc, hj_eq⟩ := exists_coin_eq hc
      exact ⟨j, ⟨hj1, by rw [Set.ncard_eq_toFinset_card D hf]; exact hjc hf⟩, hj_eq⟩
  have hsupp_sub : γ.support ⊆ hf.toFinset := fun c hc ↦ hf.mem_toFinset.mpr (hγ_rep.1 hc)
  rw [← Finset.sum_image (f := fun c ↦ γ c * c) (fun x hx y hy h ↦ hinj hx hy h), himg,
    ← Finset.sum_subset hsupp_sub (fun c _ hc ↦ by simp [Finsupp.notMem_support_iff.mp hc])]
  exact hγ_rep.2

private theorem isUnique_of_div_finite {D : Set ℕ} (hD : IsCoinSet D) (hf : D.Finite)
    (hdiv : ∀ k, 1 ≤ k → k + 1 ≤ D.ncard → coin D k ∣ coin D (k + 1)) :
    IsUnique D := by
  classical
  rw [isUnique_iff]
  intro N _
  obtain ⟨α₀, hα₀_rep, hα₀_cost⟩ := exists_minimal_rep hD N
  refine ⟨α₀, ⟨hα₀_rep, hα₀_cost⟩, fun β ⟨hβ_rep, hβ_cost⟩ ↦ ?_⟩
  have prefix_sum_lt_succ : ∀ γ : ℕ →₀ ℕ, IsRep D N γ → repCost γ = optCost D N →
      ∀ k, 1 ≤ k → k + 1 ≤ D.ncard →
        ∑ j ∈ Finset.Icc 1 k, γ (coin D j) * coin D j < coin D (k + 1) := by
    intro γ hγ_rep hγ_cost k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with h1 | hk1'
      · obtain rfl : k = 0 := by omega
        simpa using mul_coin_lt_succ_of_minimal hD hf hdiv hγ_rep hγ_cost 1 le_rfl hkn
      · have ih' := ih (by omega) (by omega)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
        obtain ⟨q, hq⟩ := hdiv (k + 1) (by omega) hkn
        have hlt_mul := mul_coin_lt_succ_of_minimal hD hf hdiv hγ_rep hγ_cost (k + 1) (by omega) hkn
        have hq_ge : γ (coin D (k + 1)) + 1 ≤ q := by
          rw [hq, mul_comm (coin D (k + 1)) q] at hlt_mul; by_contra hltq
          have := Nat.mul_le_mul_right (coin D (k + 1)) (by omega : q ≤ γ (coin D (k + 1))); omega
        have hle_q := Nat.mul_le_mul_right (coin D (k + 1)) hq_ge
        have hring : (γ (coin D (k + 1)) + 1) * coin D (k + 1) =
            coin D (k + 1) + γ (coin D (k + 1)) * coin D (k + 1) := by ring
        rw [mul_comm q, ← hq] at hle_q; omega
  by_contra hne
  have hex : ∃ j ∈ Finset.Icc 1 D.ncard, β (coin D j) ≠ α₀ (coin D j) := by
    by_contra hno; push Not at hno; apply hne; ext c
    by_cases hcD : c ∈ D
    · obtain ⟨j, hj1, hjc, rfl⟩ := exists_coin_eq hcD
      exact hno j (Finset.mem_Icc.mpr ⟨hj1, by rw [Set.ncard_eq_toFinset_card D hf]; exact hjc hf⟩)
    · rw [Finsupp.notMem_support_iff.mp fun h ↦ hcD (hβ_rep.1 h),
        Finsupp.notMem_support_iff.mp fun h ↦ hcD (hα₀_rep.1 h)]
  set S := (Finset.Icc 1 D.ncard).filter (fun j ↦ β (coin D j) ≠ α₀ (coin D j))
  have hSne : S.Nonempty := let ⟨j, hj, hne_j⟩ := hex; ⟨j, Finset.mem_filter.mpr ⟨hj, hne_j⟩⟩
  set k := S.max' hSne
  have hkS : k ∈ S := Finset.max'_mem S hSne
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1
  have hne_k : β (coin D k) ≠ α₀ (coin D k) := (Finset.mem_filter.mp hkS).2
  have absurd_of_lt : ∀ γ₁ γ₂ : ℕ →₀ ℕ, IsRep D N γ₁ → repCost γ₁ = optCost D N →
      IsRep D N γ₂ → γ₁ (coin D k) < γ₂ (coin D k) →
      (∀ j ∈ Finset.Icc (k + 1) D.ncard, γ₁ (coin D j) = γ₂ (coin D j)) → False := by
    intro γ₁ γ₂ hγ₁_rep hγ₁_cost hγ₂_rep hlt12 htail_eq
    have sum_split (f : ℕ → ℕ) : ∑ j ∈ Finset.Icc 1 D.ncard, f j =
        (∑ j ∈ Finset.Icc 1 (k - 1), f j) + f k + ∑ j ∈ Finset.Icc (k + 1) D.ncard, f j := by
      rw [show Finset.Icc 1 D.ncard = Finset.Icc 1 k ∪ Finset.Icc (k + 1) D.ncard by
          ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega),
        show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp; omega), add_comm (f k)]
    have hp₁ : ∑ j ∈ Finset.Icc 1 (k - 1), γ₁ (coin D j) * coin D j < coin D k := by
      rcases eq_or_lt_of_le hk1 with hk_eq | hk2
      · rw [← hk_eq]; simp [coin_one hD]
      · have hlt_p := prefix_sum_lt_succ γ₁ hγ₁_rep hγ₁_cost (k - 1) (by omega) (by omega)
        rwa [show (k - 1) + 1 = k by omega] at hlt_p
    have htail : (∑ j ∈ Finset.Icc (k + 1) D.ncard, γ₁ (coin D j) * coin D j) =
        ∑ j ∈ Finset.Icc (k + 1) D.ncard, γ₂ (coin D j) * coin D j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [htail_eq j hj]
    have hs1 := (sum_Icc_coin_eq hf hγ₁_rep).symm.trans (sum_split _)
    have hs2 := (sum_Icc_coin_eq hf hγ₂_rep).symm.trans (sum_split _)
    have hle_k := Nat.mul_le_mul_right (coin D k) hlt12
    rw [Nat.succ_eq_add_one] at hle_k
    have hring : (γ₁ (coin D k) + 1) * coin D k = coin D k + γ₁ (coin D k) * coin D k := by ring
    omega
  have htail_ba : ∀ j ∈ Finset.Icc (k + 1) D.ncard, β (coin D j) = α₀ (coin D j) := by
    intro j hj; rw [Finset.mem_Icc] at hj; by_contra hne_j
    have hjle := Finset.le_max' S j
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj.2⟩, hne_j⟩)
    omega
  rcases lt_trichotomy (β (coin D k)) (α₀ (coin D k)) with hlt | heq | hgt
  · exact absurd_of_lt β α₀ hβ_rep hβ_cost hα₀_rep hlt htail_ba
  · exact hne_k heq
  · exact absurd_of_lt α₀ β hα₀_rep hα₀_cost hβ_rep hgt fun j hj ↦ (htail_ba j hj).symm

/-- Divisibility implies complete greediness and complete uniqueness for finite coin sets:
if `coin C k ∣ coin C (k + 1)` for all `1 ≤ k < C.ncard`, then `C` is both completely greedy and
completely unique. -/
theorem prop_div_unique {C : Set ℕ} (hC : IsCoinSet C) (hf : C.Finite)
    (hdiv : ∀ k, 1 ≤ k → k + 1 ≤ C.ncard → coin C k ∣ coin C (k + 1)) :
    IsCompletelyGreedy C ∧ IsCompletelyUnique C := by
  have hdiv' : ∀ k, 1 ≤ k → (∀ hf' : C.Finite, k + 1 ≤ hf'.toFinset.card) →
      coin C k ∣ coin C (k + 1) :=
    fun k hk1 hk ↦ hdiv k hk1 (by rw [Set.ncard_eq_toFinset_card C hf]; exact hk hf)
  refine ⟨fun S hSC ↦ isGreedy_of_div_finite (hSC.isCoinSet hC) (hf.subset hSC.1) fun k hk1 hk ↦
      subCoinSet_div_of_div hSC hdiv' hk1
        (fun hf' ↦ by rw [← Set.ncard_eq_toFinset_card S hf']; exact hk),
    fun S hSC ↦ isUnique_of_div_finite (hSC.isCoinSet hC) (hf.subset hSC.1) fun k hk1 hk ↦
      subCoinSet_div_of_div hSC hdiv' hk1
        (fun hf' ↦ by rw [← Set.ncard_eq_toFinset_card S hf']; exact hk)⟩

/-- Divisibility implies complete greediness and complete uniqueness for infinite coin sets:
if `coin C k ∣ coin C (k + 1)` for all `k ≥ 1`, then `C` is both completely greedy and completely
unique. -/
theorem prop_div_unique_infinite {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hdiv : ∀ k ≥ 1, coin C k ∣ coin C (k + 1)) :
    IsCompletelyGreedy C ∧ IsCompletelyUnique C := by
  have hpref : ∀ n ≥ 1, IsCompletelyGreedy (prefixCoinSet C n) ∧
      IsCompletelyUnique (prefixCoinSet C n) := fun n hn ↦
    prop_div_unique (isCoinSet_prefixCoinSet hC hn) (finite_prefixCoinSet C n) fun k hk1 hk ↦
      subCoinSet_div_of_div (isSubCoinSet_prefixCoinSet hC hn) (fun j hj1 _ ↦ hdiv j hj1) hk1
        (fun hf' ↦ by rw [← Set.ncard_eq_toFinset_card _ hf']; exact hk)
  exact ⟨(isCompletelyGreedy_iff_forall_prefix hC hinf).mpr fun n hn ↦ (hpref n hn).1,
    (isCompletelyUnique_iff_forall_prefix hC hinf).mpr fun n hn ↦ (hpref n hn).2⟩

/-- The infinite binary coin set `{1, 2, 4, …, 2^k, …}` is completely greedy and completely
unique. -/
theorem binaryCoinSet_completelyGreedy_completelyUnique :
    IsCompletelyGreedy binaryCoinSet ∧ IsCompletelyUnique binaryCoinSet := by
  refine prop_div_unique_infinite isCoinSet_binaryCoinSet binaryCoinSet_infinite fun k hk ↦ ?_
  rw [coin_binaryCoinSet hk, coin_binaryCoinSet (by omega), Nat.add_sub_cancel]
  exact ⟨2, by rw [← pow_succ, Nat.sub_add_cancel hk]⟩

private theorem coin_eq_two_pow_of_greedyRep_le_one {C : Set ℕ} (hC : IsCoinSet C)
    (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    (hle : ∀ N ≥ 1, ∀ c ∈ C, greedyRep C N c ≤ 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hcard : ∀ hf : C.Finite, k ≤ hf.toFinset.card) :
    coin C k = 2 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk1 with h1 | hk1'
    · obtain rfl : k = 0 := by omega
      simp [coin_one hC]
    · have hk_card : ∀ hf : C.Finite, k ≤ hf.toFinset.card :=
        fun hf ↦ le_trans (by omega) (hcard hf)
      have ihk := ih (by omega) hk_card
      have h2le := two_mul_coin_le_coin_succ hC hcg htu (by omega) hcard
      have hle2 : coin C (k + 1) ≤ 2 * coin C k := by
        by_contra hlt
        have hlt' : 2 * coin C k < coin C (k + 1) := Nat.not_le.mp hlt
        have hgrep := greedyRep_mul_coin_of_lt hC (by omega) hk_card (fun _ _ ↦ hlt') (fun _ ↦ hlt')
        have hpos : 1 ≤ 2 * coin C k := by have := coin_pos hC (by omega) hk_card; omega
        have h1 := hle (2 * coin C k) hpos (coin C k) (coin_mem (by omega) hk_card)
        rw [hgrep, Finsupp.single_eq_same] at h1; omega
      have heq : coin C (k + 1) = 2 * coin C k := le_antisymm hle2 h2le
      rw [heq, ihk, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]; rfl

/-- Any finite completely greedy, totally unique coin set using at most one coin of each
denomination in greedy representations equals the `C.ncard`-element prefix of `binaryCoinSet`. -/
theorem eq_binaryCoinSet_of_greedyRep_le_one_finite {C : Set ℕ} (hC : IsCoinSet C)
    (hf : C.Finite) (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    (hle : ∀ N ≥ 1, ∀ c ∈ C, greedyRep C N c ≤ 1) :
    C = prefixCoinSet binaryCoinSet C.ncard := by
  ext c; rw [mem_prefixCoinSet]
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨k, hk1, hkc, rfl⟩ := exists_coin_eq hc
    have hck := coin_eq_two_pow_of_greedyRep_le_one hC hcg htu hle hk1 hkc
    exact ⟨⟨k - 1, hck.symm⟩, k, hk1,
      by rw [Set.ncard_eq_toFinset_card C hf]; exact hkc hf,
      hck.trans (coin_binaryCoinSet hk1).symm⟩
  · rintro ⟨_, k, hk1, hk_ncard, rfl⟩
    have hkc : ∀ hf' : C.Finite, k ≤ hf'.toFinset.card :=
      fun _ ↦ by rw [← Set.ncard_eq_toFinset_card C hf]; exact hk_ncard
    have hck := coin_eq_two_pow_of_greedyRep_le_one hC hcg htu hle hk1 hkc
    rw [coin_binaryCoinSet hk1, ← hck]; exact coin_mem hk1 hkc

/-- The infinite binary coin set is the unique infinite completely greedy, totally unique coin set
using at most one coin of each denomination in greedy representations. -/
theorem eq_binaryCoinSet_of_greedyRep_le_one_infinite {C : Set ℕ} (hC : IsCoinSet C)
    (hinf : C.Infinite) (hcg : IsCompletelyGreedy C) (htu : IsTotallyUnique C)
    (hle : ∀ N ≥ 1, ∀ c ∈ C, greedyRep C N c ≤ 1) :
    C = binaryCoinSet := by
  ext c; refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨k, hk1, _, rfl⟩ := exists_coin_eq hc
    rw [coin_eq_two_pow_of_greedyRep_le_one hC hcg htu hle hk1 (fun hf ↦ absurd hf hinf)]
    exact ⟨k - 1, rfl⟩
  · rintro ⟨k, rfl⟩
    have hck := coin_eq_two_pow_of_greedyRep_le_one hC hcg htu hle (by omega : 1 ≤ k + 1)
      (fun hf ↦ absurd hf hinf)
    simp only [Nat.add_sub_cancel] at hck
    change 2 ^ k ∈ C; rw [← hck]; exact coin_mem_of_infinite hinf (by omega)

end Papers.arxiv_2407_19137
