module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Faber, Adalat Jabrayilov, Petra
   Mutzel, "SAT Encoding of Partial Ordering Models for Graph Coloring Problems",
   arXiv:2403.15961, https://arxiv.org/abs/2403.15961. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15961.ILPModels

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Symmetry-Breaking Lemma for Partial-Ordering Models

This module formalizes the symmetry-breaking lemma of Section 3.1
(`main.tex`, Lemma at lines 652–666) of Faber, Jabrayilov, and
Mutzel (`arXiv:2403.15961`), together with its boundary analysis for excluding the last vertex
`|V|` from (`eq:Asymm_POP2`).

## Main definitions

* `Papers.arxiv_2403_15961.popDecodedColor`: the `Fin k`-valued coloring decoded from a valid
  partial-ordering assignment `y`.
* `Papers.arxiv_2403_15961.PopAsymSimplifiedAll`: the variant of (`eq:Asymm_POP2`) including
  the final vertex `v = |V|`.

## Main results

* `pop_symBreak_min_vertex_strictMono`: **Lemma (`main.tex:652-654`)** — inequalities
  (`eq:weakAsym_POP`) and (`eq:Asymm_POP2`) guarantee that for all `i = 2, ..., k`, whenever
  color classes `i - 1` and `i` are nonempty, the smallest vertex in color class `i` is strictly
  larger than the smallest vertex in color class `i - 1`.
* `pop_symBreak_isCanonical_of_surjective`: when all `k` colors are used (e.g., at the chromatic
  number `k = χ(G)`), the decoded coloring is canonical and color-relabeling symmetries are
  completely eliminated.
* `pop_symBreak_excl_last_allows_gap`: boundary witness (`n = 3, k = 3`, colors `(1, 1, 3)`)
  showing that excluding `v = |V|` in (`eq:Asymm_POP2`) still allows a skipped empty color class
  when `k > χ(G)`.
* `pop_symBreak_incl_last_isCanonical`: extending (`eq:Asymm_POP2`) to include `v = |V|` forbids
  empty intermediate color classes and unconditionally forces `IsCanonicalColoring`.
-/

public section

namespace Papers.arxiv_2403_15961

/-- The `Fin k`-valued coloring decoded from a valid partial-ordering assignment
`y : Fin n → Fin k → ℤ` (for `0 < k`). -/
def popDecodedColor {n k : ℕ} (y : Fin n → Fin k → ℤ) (hy : ∀ v, IsPopVec (y v))
    (hk : 0 < k) (v : Fin n) : Fin k :=
  ⟨popCount y v, popCount_lt (hy v) hk⟩

/-- The value of `popDecodedColor` equals `popCount y v`. -/
@[simp]
theorem val_popDecodedColor {n k : ℕ} (y : Fin n → Fin k → ℤ) (hy : ∀ v, IsPopVec (y v))
    (hk : 0 < k) (v : Fin n) : (popDecodedColor y hy hk v).val = popCount y v := by rfl

private lemma pop_first_vertex_color_zero {n k : ℕ} {y : Fin n → Fin k → ℤ}
    (hy : ∀ v, IsPopVec (y v)) (hweak : PopWeakAsym y) (hn : 0 < n) (hk : 0 < k) :
    popDecodedColor y hy hk ⟨0, hn⟩ = ⟨0, hk⟩ := by
  ext
  change popCount y ⟨0, hn⟩ = 0
  have h0 : y ⟨0, hn⟩ ⟨0, hk⟩ = 0 := hweak.apply ⟨0, hn⟩ hk
  by_contra hne
  have h1 : y ⟨0, hn⟩ ⟨0, hk⟩ = 1 :=
    (eq_one_iff_lt_popCount (hy ⟨0, hn⟩) ⟨0, hk⟩).mpr (Nat.pos_of_ne_zero hne)
  omega

private lemma exists_earlier_one_of_popAsym {n k : ℕ} {y : Fin n → Fin k → ℤ}
    (hy : ∀ v, IsPopVec (y v)) {v : Fin n} {j : Fin k} (hj : 0 < j.val)
    (hsum : y v j ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j.val - 1 ≤ u.val ∧ u.val < v.val),
      y u ⟨j.val - 1, by omega⟩)
    (hyvj : y v j = 1) :
    ∃ u : Fin n, j.val - 1 ≤ u.val ∧ u.val < v.val ∧ y u ⟨j.val - 1, by omega⟩ = 1 := by
  have hjLt := j.isLt
  rw [hyvj] at hsum
  by_contra hall
  push Not at hall
  have hzero : ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ j.val - 1 ≤ u.val ∧ u.val < v.val),
      y u ⟨j.val - 1, by omega⟩ = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact ((hy u).binary ⟨j.val - 1, by omega⟩).eq_zero_of_ne_one (hall u hu.1 hu.2)
  omega

/-- **Lemma (`main.tex:652-654`)**: Inequalities (`eq:weakAsym_POP`) and (`eq:Asymm_POP2`)
guarantee that for all `i = 2, ..., k` (0-based `0 < i.val`), whenever color classes `i - 1` and
`i` are nonempty, the smallest vertex in color class `i` is strictly larger than the smallest
vertex in color class `i - 1`. -/
theorem pop_symBreak_min_vertex_strictMono {n k : ℕ} {y : Fin n → Fin k → ℤ}
    (hy : ∀ v, IsPopVec (y v)) (hweak : PopWeakAsym y) (hasym : PopAsymSimplified y)
    (i : Fin k) (hi : 0 < i.val)
    (hprev : (colorClassFinset (popDecodedColor y hy (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
      ⟨i.val - 1, by omega⟩).Nonempty)
    (hcurr : (colorClassFinset (popDecodedColor y hy (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
      i).Nonempty) :
    (colorClassFinset (popDecodedColor y hy (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
      ⟨i.val - 1, by omega⟩).min' hprev <
    (colorClassFinset (popDecodedColor y hy (lt_of_le_of_lt (Nat.zero_le _) i.isLt))
      i).min' hcurr := by
  classical
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let c := popDecodedColor y hy hk
  let Bad (m : ℕ) : Prop :=
    ∃ (hm : m < k) (hpos : 0 < m)
      (hp : (colorClassFinset c ⟨m - 1, by omega⟩).Nonempty)
      (hc : (colorClassFinset c ⟨m, hm⟩).Nonempty),
      (colorClassFinset c ⟨m, hm⟩).min' hc <
        (colorClassFinset c ⟨m - 1, by omega⟩).min' hp
  have hnoBad : ∀ m < k, ¬ Bad m := by
    by_contra hex
    push Not at hex
    let badSet : Finset ℕ := (Finset.range k).filter Bad
    have hbad_ne : badSet.Nonempty := by
      obtain ⟨m, hm, hbm⟩ := hex
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, hbm⟩⟩
    let m := badSet.max' hbad_ne
    have hm_mem : m ∈ badSet := Finset.max'_mem badSet hbad_ne
    have hm_bad : Bad m := (Finset.mem_filter.mp hm_mem).2
    obtain ⟨hm_lt, hm_pos, hp, hc, hlt_min⟩ := hm_bad
    let v := (colorClassFinset c ⟨m, hm_lt⟩).min' hc
    let u := (colorClassFinset c ⟨m - 1, by omega⟩).min' hp
    have hv_col : c v = ⟨m, hm_lt⟩ := mem_colorClassFinset.mp (Finset.min'_mem _ hc)
    have hu_col : c u = ⟨m - 1, by omega⟩ := mem_colorClassFinset.mp (Finset.min'_mem _ hp)
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) u.isLt
    have hc0 : c ⟨0, hn⟩ = ⟨0, hk⟩ := pop_first_vertex_color_zero hy hweak hn hk
    have hv_lt_u : v < u := hlt_min
    have hv_lt_n : v.val + 1 < n := by have := u.isLt; have : v.val < u.val := hv_lt_u; omega
    -- Case `m = 1` (1-based `i = 2`): `min(C_0) = 0 < v`.
    by_cases hm1 : m = 1
    · have hu0 : u = ⟨0, hn⟩ := by
        have hmem0 : (⟨0, hn⟩ : Fin n) ∈ colorClassFinset c ⟨m - 1, by omega⟩ := by
          rw [mem_colorClassFinset, hc0]; exact Fin.ext (show 0 = m - 1 by omega)
        have hle0 : u ≤ (⟨0, hn⟩ : Fin n) :=
          Finset.min'_le (colorClassFinset c ⟨m - 1, by omega⟩) ⟨0, hn⟩ hmem0
        exact Fin.ext (Nat.le_zero.mp hle0)
      rw [hu0] at hv_lt_u
      exact absurd hv_lt_u (Nat.not_lt_zero v.val)
    -- Case `m ≥ 2` (1-based `i > 2`): apply (`eq:Asymm_POP2`) at `(v, m - 1)`.
    · have hm_ge2 : 2 ≤ m := by omega
      have hv_pos : 0 < v.val := by
        by_contra h0
        have hv0 : v = ⟨0, hn⟩ := Fin.ext (show v.val = 0 by omega)
        rw [hv0, hc0] at hv_col
        have hval0 : (⟨0, hk⟩ : Fin k).val = (⟨m, hm_lt⟩ : Fin k).val :=
          congrArg (Fin.val : Fin k → ℕ) hv_col
        dsimp at hval0
        omega
      have hv_cnt : popCount y v = m := congrArg (Fin.val : Fin k → ℕ) hv_col
      have hyv : y v ⟨m - 1, by omega⟩ = 1 :=
        (eq_one_iff_lt_popCount (hy v) ⟨m - 1, by omega⟩).mpr
          (by change m - 1 < popCount y v; omega)
      have hsum_v := hasym.apply v hv_pos hv_lt_n ⟨m - 1, by omega⟩ (by change 0 < m - 1; omega)
      obtain ⟨w₀, _, hw₀_lt, hyw₀⟩ :=
        exists_earlier_one_of_popAsym hy (by change 0 < m - 1; omega) hsum_v hyv
      -- Let `w` be the smallest vertex with `y w (m - 2) = 1` (i.e. `c w ≥ m - 1`).
      let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ y x ⟨m - 2, by omega⟩ = 1
      have hS_ne : S.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hyw₀⟩⟩
      let w := S.min' hS_ne
      have hw_mem : w ∈ S := Finset.min'_mem S hS_ne
      have hyw : y w ⟨m - 2, by omega⟩ = 1 := (Finset.mem_filter.mp hw_mem).2
      have hw_le_w₀ : w ≤ w₀ :=
        Finset.min'_le S w₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hyw₀⟩)
      have hw_lt_v : w < v := lt_of_le_of_lt hw_le_w₀ hw₀_lt
      have hw_lt_u : w < u := lt_trans hw_lt_v hv_lt_u
      have hcw_ge : m - 1 ≤ (c w).val := by
        have := (eq_one_iff_lt_popCount (hy w) ⟨m - 2, by omega⟩).mp hyw
        change m - 2 < popCount y w at this
        change m - 1 ≤ popCount y w
        omega
      have hcw_ne_prev : (c w).val ≠ m - 1 := by
        intro heq
        have hw_in : w ∈ colorClassFinset c ⟨m - 1, by omega⟩ :=
          mem_colorClassFinset.mpr (Fin.ext heq)
        exact not_lt_of_ge (Finset.min'_le _ w hw_in) hw_lt_u
      have hcw_ne_curr : (c w).val ≠ m := by
        intro heq
        have hw_in : w ∈ colorClassFinset c ⟨m, hm_lt⟩ :=
          mem_colorClassFinset.mpr (Fin.ext heq)
        exact not_lt_of_ge (Finset.min'_le _ w hw_in) hw_lt_v
      have hcw_ge_succ : m + 1 ≤ (c w).val := by omega
      -- Show `(c w).val = m + 1`; if `(c w).val ≥ m + 2`, (`eq:Asymm_POP2`) yields `z < w` in `S`.
      have hcw_eq_succ : (c w).val = m + 1 := by
        by_contra hne
        have hcw_ge2 : m + 2 ≤ (c w).val := by omega
        have hw_pos : 0 < w.val := by
          by_contra h0
          have hw0 : w = ⟨0, hn⟩ := Fin.ext (show w.val = 0 by omega)
          have hcw0 : (c w).val = 0 := by rw [hw0, hc0]
          omega
        have hw_lt_n : w.val + 1 < n := by
          have : w.val < v.val := hw_lt_v; omega
        have hcw_lt_k : (c w).val < k := (c w).isLt
        have hyw_top : y w ⟨(c w).val - 1, by omega⟩ = 1 :=
          (eq_one_iff_lt_popCount (hy w) ⟨(c w).val - 1, by omega⟩).mpr (by
            change (c w).val - 1 < popCount y w
            have : (c w).val = popCount y w := val_popDecodedColor y hy hk w
            omega)
        have hsum_w := hasym.apply w hw_pos hw_lt_n ⟨(c w).val - 1, by omega⟩
          (by change 0 < (c w).val - 1; omega)
        obtain ⟨z, _, hz_lt, hyz⟩ :=
          exists_earlier_one_of_popAsym hy (by change 0 < (c w).val - 1; omega) hsum_w hyw_top
        have hyz_m2 : y z ⟨m - 2, by omega⟩ = 1 := by
          have hanti := (hy z).anti (Fin.le_def.mpr
            (show (⟨m - 2, by omega⟩ : Fin k).val ≤ (⟨(c w).val - 2, by omega⟩ : Fin k).val by
              change m - 2 ≤ (c w).val - 2; omega))
          have hstep_eq : (⟨(⟨(c w).val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
              ⟨(c w).val - 2, by omega⟩ :=
            Fin.ext (by change (c w).val - 1 - 1 = (c w).val - 2; omega)
          rw [hstep_eq] at hyz
          rcases ((hy z).binary ⟨m - 2, by omega⟩).zero_or_one with h0 | h1 <;> omega
        have hz_mem : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hyz_m2⟩
        exact not_lt_of_ge (Finset.min'_le S z hz_mem) hz_lt
      have hm1_lt : m + 1 < k := by rw [← hcw_eq_succ]; exact (c w).isLt
      have hsucc_ne : (colorClassFinset c ⟨m + 1, hm1_lt⟩).Nonempty :=
        ⟨w, mem_colorClassFinset.mpr (Fin.ext hcw_eq_succ)⟩
      have hmin_succ_lt : (colorClassFinset c ⟨m + 1, hm1_lt⟩).min' hsucc_ne < v :=
        lt_of_le_of_lt (Finset.min'_le _ w (mem_colorClassFinset.mpr (Fin.ext hcw_eq_succ)))
          hw_lt_v
      have hbad_succ : Bad (m + 1) :=
        ⟨hm1_lt, Nat.succ_pos m, hc, hsucc_ne, hmin_succ_lt⟩
      have hmem_succ : m + 1 ∈ badSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1_lt, hbad_succ⟩
      have hle_max := Finset.le_max' badSet (m + 1) hmem_succ
      omega
  have hnot_lt := hnoBad i.val i.isLt
  have hle : (colorClassFinset c ⟨i.val - 1, by omega⟩).min' hprev ≤
      (colorClassFinset c i).min' hcurr := by
    by_contra hgt
    push Not at hgt
    exact hnot_lt ⟨i.isLt, hi, hprev, hcurr, hgt⟩
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h1 : c ((colorClassFinset c ⟨i.val - 1, by omega⟩).min' hprev) = ⟨i.val - 1, by omega⟩ :=
    mem_colorClassFinset.mp (Finset.min'_mem _ hprev)
  have h2 : c ((colorClassFinset c i).min' hcurr) = i :=
    mem_colorClassFinset.mp (Finset.min'_mem _ hcurr)
  rw [heq] at h1
  have : i.val - 1 = i.val := congrArg (Fin.val : Fin k → ℕ) (h1.symm.trans h2)
  omega

/-- When all `k` color classes are nonempty (for instance when `k = χ(G)`), (`eq:weakAsym_POP`)
and (`eq:Asymm_POP2`) force the decoded coloring to be canonical, completely eliminating all
color-permutation symmetries (`main.tex:648-654`). -/
theorem pop_symBreak_isCanonical_of_surjective {n k : ℕ} {y : Fin n → Fin k → ℤ}
    (hy : ∀ v, IsPopVec (y v)) (hweak : PopWeakAsym y) (hasym : PopAsymSimplified y)
    (hk : 0 < k)
    (hsurj : Function.Surjective (popDecodedColor y hy hk)) :
    IsCanonicalColoring (popDecodedColor y hy hk) := by
  let c := popDecodedColor y hy hk
  have hne : ∀ j : Fin k, (colorClassFinset c j).Nonempty := fun j ↦ by
    obtain ⟨v, hv⟩ := hsurj j
    exact ⟨v, mem_colorClassFinset.mpr hv⟩
  constructor
  · intro i _ _ _; exact hne i
  · intro i j hi hj hij
    obtain ⟨a, ha⟩ := i
    obtain ⟨b, hb⟩ := j
    have hab : a + 1 ≤ b := hij
    clear hij
    revert hb hj
    refine Nat.le_induction (m := a + 1) ?_ ?_ b hab
    · intro hb hj
      exact pop_symBreak_min_vertex_strictMono hy hweak hasym ⟨a + 1, hb⟩ (Nat.succ_pos a) hi hj
    · intro m hm ih hmb hj
      have hmlt : m < k := by omega
      have hstep := pop_symBreak_min_vertex_strictMono hy hweak hasym ⟨m + 1, hmb⟩
        (Nat.succ_pos m) (hne ⟨m, hmlt⟩) hj
      exact lt_trans (ih hmlt (hne ⟨m, hmlt⟩)) hstep

/-- Boundary witness for excluding `v = |V|` in (`eq:Asymm_POP2`, `main.tex:650`): for `n = 3`
and `k = 3`, assigning 1-based colors `(1, 1, 3)` (0-based `(0, 0, 2)`) satisfies
(`eq:weakAsym_POP`) and (`eq:Asymm_POP2`), leaving color class 2 empty while color class 3 is
nonempty. -/
theorem pop_symBreak_excl_last_allows_gap :
    let c : Fin 3 → Fin 3 := fun v ↦ if v.val < 2 then ⟨0, by omega⟩ else ⟨2, by omega⟩
    let y := popOfColor c
    (∀ v, IsPopVec (y v)) ∧ PopWeakAsym y ∧ PopAsymSimplified y ∧
      colorClassFinset c ⟨1, by omega⟩ = ∅ ∧
      (colorClassFinset c ⟨2, by omega⟩).Nonempty := by
  intro c y
  refine ⟨fun v ↦ isPopVec_popOfColor c v, PopWeakAsym.of_forall ?_,
    PopAsymSimplified.of_forall ?_, ?_, ?_⟩
  · intro v hv
    fin_cases v <;> simp [y, c, popOfColor_eq_ite]
  · intro v hv1 hv2 i hi
    have hv_eq : v = ⟨1, by omega⟩ := Fin.ext (show v.val = 1 by omega)
    rw [hv_eq]
    have h0 : y ⟨1, by omega⟩ i = 0 := by
      simp only [y, c, popOfColor_eq_ite]
      have : ¬ (i.val < 0) := Nat.not_lt_zero i.val
      simp [this]
    rw [h0]
    exact Finset.sum_nonneg fun u _ ↦ by
      simp only [y, popOfColor_eq_ite]
      split_ifs <;> norm_num
  · ext v
    fin_cases v <;> simp [c]
  · exact ⟨⟨2, by omega⟩, by simp [c]⟩

/-- Variant of (`eq:Asymm_POP2`) including the final vertex `v = |V|` (i.e. all `v ∈ V \ {1}`). -/
def PopAsymSimplifiedAll {n H : ℕ} (y : Fin n → Fin H → ℤ) : Prop :=
  ∀ (v : Fin n), 0 < v.val →
    ∀ (i : Fin H) (hi : 0 < i.val),
      y v i ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin n ↦ i.val - 1 ≤ u.val ∧ u.val < v.val),
        y u ⟨i.val - 1, by omega⟩

/-- Extending (`eq:Asymm_POP2`) to all `v ∈ V \ {1}` (including `v = |V|`) eliminates empty
intermediate color classes and unconditionally enforces `IsCanonicalColoring`. -/
theorem pop_symBreak_incl_last_isCanonical {n k : ℕ} {y : Fin n → Fin k → ℤ}
    (hy : ∀ v, IsPopVec (y v)) (hweak : PopWeakAsym y) (hasymAll : PopAsymSimplifiedAll y)
    (hk : 0 < k) :
    IsCanonicalColoring (popDecodedColor y hy hk) := by
  have hasym : PopAsymSimplified y := PopAsymSimplified.of_forall fun v hv1 _ i hi ↦
    hasymAll v hv1 i hi
  let c := popDecodedColor y hy hk
  have hstep_ne : ∀ (m : ℕ) (hm : m < k) (hpos : 0 < m),
      (colorClassFinset c ⟨m, hm⟩).Nonempty →
      (colorClassFinset c ⟨m - 1, by omega⟩).Nonempty := by
    intro m hm hpos hne
    obtain ⟨v₀, hv₀⟩ := hne
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) v₀.isLt
    have hc0 : c ⟨0, hn⟩ = ⟨0, hk⟩ := pop_first_vertex_color_zero hy hweak hn hk
    by_cases hm1 : m = 1
    · refine ⟨⟨0, hn⟩, mem_colorClassFinset.mpr ?_⟩
      rw [hc0]; exact Fin.ext (show 0 = m - 1 by omega)
    · have hm_ge2 : 2 ≤ m := by omega
      by_contra hempty
      let v := (colorClassFinset c ⟨m, hm⟩).min' ⟨v₀, hv₀⟩
      have hv_col : c v = ⟨m, hm⟩ := mem_colorClassFinset.mp (Finset.min'_mem _ ⟨v₀, hv₀⟩)
      have hv_pos : 0 < v.val := by
        by_contra h0
        have hv0 : v = ⟨0, hn⟩ := Fin.ext (show v.val = 0 by omega)
        rw [hv0, hc0] at hv_col
        have hval0 : (⟨0, hk⟩ : Fin k).val = (⟨m, hm⟩ : Fin k).val :=
          congrArg (Fin.val : Fin k → ℕ) hv_col
        dsimp at hval0
        omega
      have hv_cnt : popCount y v = m := congrArg (Fin.val : Fin k → ℕ) hv_col
      have hyv : y v ⟨m - 1, by omega⟩ = 1 :=
        (eq_one_iff_lt_popCount (hy v) ⟨m - 1, by omega⟩).mpr
          (by change m - 1 < popCount y v; omega)
      have hsum_v := hasymAll v hv_pos ⟨m - 1, by omega⟩ (by change 0 < m - 1; omega)
      obtain ⟨w, _, hw_lt, hyw⟩ :=
        exists_earlier_one_of_popAsym hy (by change 0 < m - 1; omega) hsum_v hyv
      let S : Finset (Fin n) := Finset.univ.filter fun x : Fin n ↦ y x ⟨m - 2, by omega⟩ = 1
      have hS_ne : S.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hyw⟩⟩
      let wmin := S.min' hS_ne
      have hywmin : y wmin ⟨m - 2, by omega⟩ = 1 :=
        (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
      have hwmin_lt : wmin < v :=
        lt_of_le_of_lt (Finset.min'_le S w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hyw⟩)) hw_lt
      have hcwmin_ge : m - 1 ≤ (c wmin).val := by
        have := (eq_one_iff_lt_popCount (hy wmin) ⟨m - 2, by omega⟩).mp hywmin
        change m - 2 < popCount y wmin at this
        change m - 1 ≤ popCount y wmin
        omega
      have hcwmin_ne_prev : (c wmin).val ≠ m - 1 := fun heq ↦
        hempty ⟨wmin, mem_colorClassFinset.mpr (Fin.ext heq)⟩
      have hcwmin_ne_curr : (c wmin).val ≠ m := fun heq ↦
        not_lt_of_ge (Finset.min'_le _ wmin (mem_colorClassFinset.mpr (Fin.ext heq))) hwmin_lt
      have hcwmin_eq_succ : (c wmin).val = m + 1 := by
        by_contra hne2
        have hge2 : m + 2 ≤ (c wmin).val := by omega
        have hwmin_pos : 0 < wmin.val := by
          by_contra h0
          have hw0 : wmin = ⟨0, hn⟩ := Fin.ext (show wmin.val = 0 by omega)
          have hcw0 : (c wmin).val = 0 := by rw [hw0, hc0]
          omega
        have hcwmin_lt_k : (c wmin).val < k := (c wmin).isLt
        have hy_top : y wmin ⟨(c wmin).val - 1, by omega⟩ = 1 :=
          (eq_one_iff_lt_popCount (hy wmin) ⟨(c wmin).val - 1, by omega⟩).mpr (by
            change (c wmin).val - 1 < popCount y wmin
            have : (c wmin).val = popCount y wmin := val_popDecodedColor y hy hk wmin
            omega)
        have hsum_w := hasymAll wmin hwmin_pos ⟨(c wmin).val - 1, by omega⟩
          (by change 0 < (c wmin).val - 1; omega)
        obtain ⟨z, _, hz_lt, hyz⟩ :=
          exists_earlier_one_of_popAsym hy (by change 0 < (c wmin).val - 1; omega) hsum_w hy_top
        have hyz_m2 : y z ⟨m - 2, by omega⟩ = 1 := by
          have hanti := (hy z).anti (Fin.le_def.mpr
            (show (⟨m - 2, by omega⟩ : Fin k).val ≤ (⟨(c wmin).val - 2, by omega⟩ : Fin k).val by
              change m - 2 ≤ (c wmin).val - 2; omega))
          have hstep_eq :
              (⟨(⟨(c wmin).val - 1, by omega⟩ : Fin k).val - 1, by omega⟩ : Fin k) =
              ⟨(c wmin).val - 2, by omega⟩ :=
            Fin.ext (by change (c wmin).val - 1 - 1 = (c wmin).val - 2; omega)
          rw [hstep_eq] at hyz
          rcases ((hy z).binary ⟨m - 2, by omega⟩).zero_or_one with h0 | h1 <;> omega
        exact not_lt_of_ge (Finset.min'_le S z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hyz_m2⟩))
          hz_lt
      have hm1_lt : m + 1 < k := by rw [← hcwmin_eq_succ]; exact (c wmin).isLt
      have hne_succ : (colorClassFinset c ⟨m + 1, hm1_lt⟩).Nonempty :=
        ⟨wmin, mem_colorClassFinset.mpr (Fin.ext hcwmin_eq_succ)⟩
      have hstrict := pop_symBreak_min_vertex_strictMono hy hweak hasym ⟨m + 1, hm1_lt⟩
        (Nat.succ_pos m) ⟨v₀, hv₀⟩ hne_succ
      have hle_wmin : (colorClassFinset c ⟨m + 1, hm1_lt⟩).min' hne_succ ≤ wmin :=
        Finset.min'_le _ wmin (mem_colorClassFinset.mpr (Fin.ext hcwmin_eq_succ))
      exact not_lt_of_ge hle_wmin (lt_trans hwmin_lt hstrict)
  have hcontig : ∀ {i j : Fin k}, i < j →
      (colorClassFinset c j).Nonempty → (colorClassFinset c i).Nonempty := by
    intro i j hij hj
    obtain ⟨a, ha⟩ := i
    obtain ⟨b, hb⟩ := j
    have hab : a ≤ b := le_of_lt hij
    clear hij
    revert hb hj
    refine Nat.le_induction (m := a) (fun _ h ↦ h) (fun m hm ih hmb hj ↦ ?_) b hab
    exact ih (by omega) (hstep_ne (m + 1) hmb (Nat.succ_pos m) hj)
  constructor
  · exact hcontig
  · intro i j hi hj hij
    obtain ⟨a, ha⟩ := i
    obtain ⟨b, hb⟩ := j
    have hab : a + 1 ≤ b := hij
    clear hij
    revert hb hj
    refine Nat.le_induction (m := a + 1) ?_ ?_ b hab
    · intro hb hj
      exact pop_symBreak_min_vertex_strictMono hy hweak hasym ⟨a + 1, hb⟩ (Nat.succ_pos a) hi hj
    · intro m hm ih hmb hj
      have hmlt : m < k := by omega
      have hne_m : (colorClassFinset c ⟨m, hmlt⟩).Nonempty :=
        hcontig (Fin.lt_def.mpr (Nat.lt_succ_self m)) hj
      have hstep := pop_symBreak_min_vertex_strictMono hy hweak hasym ⟨m + 1, hmb⟩
        (Nat.succ_pos m) hne_m hj
      exact lt_trans (ih hmlt hne_m) hstep

end Papers.arxiv_2403_15961
