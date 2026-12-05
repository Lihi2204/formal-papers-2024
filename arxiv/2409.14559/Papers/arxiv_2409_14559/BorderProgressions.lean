module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.Periodicity
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Dyadic Border Progressions and Cover Cut-Off Structure (`arXiv:2409.14559`)

Proves the combinatorial structure of borders and covers in dyadic length intervals used in
Section 1 and Section 3 (`main.tex:102-103, 298, 310-323`) of Jakub Radoszewski and Wiktor Zuba,
*"Computing String Covers in Sublinear Time"* (`arXiv:2409.14559`):

* `borders_dyadic_arithProg`: all border lengths of `T` in `[d, 2 * d]` form a single arithmetic
  progression whose step (when `count ≥ 3`) is the common shortest period of every border in it.
* `covers_in_border_ap_cutoff`: within a progression `B_0, ..., B_{r-1}` of borders with step `p`
  equal to the shortest period of `B_0`, `B_t` is a cover of `T` iff `t < Δ`, where `Δ` is the
  minimum length of a maximal step-`p` arithmetic progression of occurrences of `B_0` in `T`.
* `exists_covers_representation_log_aps`: every string `T` of length `n` has a disjoint
  arithmetic-progression representation of `coverLengths T` of size `≤ Nat.log 2 n + 1`.

## Main results

* `Papers.arxiv_2409_14559.isPeriod_of_dvd_of_take`: lifting a divisor period from a prefix.
* `Papers.arxiv_2409_14559.borders_dyadic_arithProg`: dyadic border progression theorem.
* `Papers.arxiv_2409_14559.covers_in_border_ap_cutoff`: exact `Δ`-cutoff for long covers.
* `Papers.arxiv_2409_14559.exists_covers_representation_log_aps`: `O(log n)` AP representation.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.Algorithms.Lean.KMP (IsPeriod minPeriod isPeriod_minPeriod minPeriod_pos
  minPeriod_le_of_isPeriod)

variable {α : Type*}

/-- If `U` has period `p > 0` and its length-`p` prefix has period `g ∣ p`, then `U` has
period `g`. -/
theorem isPeriod_of_dvd_of_take {U : List α} {p g : ℕ} (hp_pos : 0 < p) (hg : 0 < g)
    (hp : p ≤ U.length) (hdvd : g ∣ p) (hper_p : IsPeriod U p) (hper_g : IsPeriod (U.take p) g) :
    IsPeriod U g := by
  have hgp : g ≤ p := Nat.le_of_dvd hp_pos hdvd
  intro i hi
  have h1 : U[i]'(by omega) = U[i % p]'(Nat.lt_of_lt_of_le (Nat.mod_lt i hp_pos) hp) :=
    isPeriod_getElem_mod hper_p (by omega) (Nat.lt_of_lt_of_le (Nat.mod_lt i hp_pos) hp)
      (by rw [Nat.mod_mod])
  have h2 : U[i + g]'hi = U[(i + g) % p]'(Nat.lt_of_lt_of_le (Nat.mod_lt _ hp_pos) hp) :=
    isPeriod_getElem_mod hper_p hi (Nat.lt_of_lt_of_le (Nat.mod_lt _ hp_pos) hp)
      (by rw [Nat.mod_mod])
  have hmod_eq : (i % p) % g = ((i + g) % p) % g := by
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
  have h3 := isPeriod_getElem_mod hper_g
    (i := i % p) (j := (i + g) % p)
    (by rw [List.length_take_of_le hp]; exact Nat.mod_lt i hp_pos)
    (by rw [List.length_take_of_le hp]; exact Nat.mod_lt (i + g) hp_pos) hmod_eq
  simp only [List.getElem_take] at h3
  rw [h1, h2, h3]

private theorem isBorder_take_of_isBorder_of_le {T : List α} {x y : ℕ}
    (hx : x ≤ y) (hy : y ≤ T.length)
    (hbx : IsBorder (T.take x) T) (hby : IsBorder (T.take y) T) :
    IsBorder ((T.take y).take x) (T.take y) := by
  refine ⟨List.take_prefix x (T.take y), ?_⟩
  rw [List.take_take, Nat.min_eq_left hx]
  have hx_suf : T.take x <:+ T := hbx.2
  have hy_suf : T.take y <:+ T := hby.2
  rw [List.suffix_iff_eq_drop] at hx_suf hy_suf ⊢
  have hlen_x : (T.take x).length = x := List.length_take_of_le (by omega)
  have hlen_y : (T.take y).length = y := List.length_take_of_le hy
  rw [hlen_x] at hx_suf
  rw [hlen_y] at hy_suf
  rw [hlen_x, hlen_y, hy_suf, List.drop_drop, show T.length - y + (y - x) = T.length - x by omega,
    ← hx_suf]

/-- Dyadic Border Progression Theorem (`main.tex:298`): for any `d > 0`, the set of border lengths
of `T` in `[d, 2 * d]` is represented by a single arithmetic progression `ap`. Moreover, if
`3 ≤ ap.count`, then `ap.step` is positive and equals the common shortest period `minPeriod` of
every border of `T` represented by `ap`. -/
theorem borders_dyadic_arithProg [DecidableEq α] (T : List α) {d : ℕ} (hd : 0 < d) :
    ∃ ap : ArithProg,
      ap.toFinset = (Finset.Icc d (min (2 * d) T.length)).filter (fun ℓ ↦ IsBorder (T.take ℓ) T) ∧
      (2 ≤ ap.count → 0 < ap.step) ∧
      (3 ≤ ap.count → ∀ ℓ ∈ ap.toFinset, minPeriod (T.take ℓ) = ap.step) := by
  set S := (Finset.Icc d (min (2 * d) T.length)).filter (fun ℓ ↦ IsBorder (T.take ℓ) T)
  by_cases hS : S.card ≤ 1
  · rcases Finset.card_le_one_iff_subset_singleton.mp hS with ⟨a, ha⟩
    by_cases hne : S.Nonempty
    · obtain ⟨b, hb⟩ := hne
      have hba : b = a := Finset.mem_singleton.mp (ha hb)
      subst hba
      have hSeq : S = {b} := Finset.Subset.antisymm ha (Finset.singleton_subset_iff.mpr hb)
      refine ⟨⟨b, 0, 1⟩, ?_, by simp, by simp⟩
      rw [ArithProg.toFinset_singleton, hSeq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨⟨0, 0, 0⟩, ?_, by simp, by simp⟩
      rw [ArithProg.toFinset_empty, hne]
  · have hcard2 : 2 ≤ S.card := by omega
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set bMin := S.min' hne
    set bMax := S.max' hne
    have hbMin_mem : bMin ∈ S := Finset.min'_mem S hne
    have hbMax_mem : bMax ∈ S := Finset.max'_mem S hne
    have hbMin_lt_bMax : bMin < bMax := by
      by_contra hge
      have heq : bMin = bMax := le_antisymm (Finset.min'_le S bMax hbMax_mem) (by omega)
      have hsub : S ⊆ {bMin} := fun x hx ↦ Finset.mem_singleton.mpr (le_antisymm
        (heq ▸ Finset.le_max' S x hx) (Finset.min'_le S x hx))
      have := Finset.card_le_card hsub
      simp at this; omega
    set S' := S.erase bMin
    have hS'_ne : S'.Nonempty := by
      have : 1 ≤ S'.card := by rw [Finset.card_erase_of_mem hbMin_mem]; omega
      exact Finset.card_pos.mp (by omega)
    set bNext := S'.min' hS'_ne
    have hbNext_mem : bNext ∈ S := Finset.mem_of_mem_erase (Finset.min'_mem S' hS'_ne)
    have hbMin_lt_bNext : bMin < bNext := by
      have hne' : bNext ≠ bMin := (Finset.mem_erase.mp (Finset.min'_mem S' hS'_ne)).1
      have hle : bMin ≤ bNext := Finset.min'_le S bNext hbNext_mem
      omega
    set p := bNext - bMin
    have hp_pos : 0 < p := by omega
    have h_isBorder : ∀ x ∈ S, d ≤ x ∧ x ≤ 2 * d ∧ x ≤ T.length ∧ IsBorder (T.take x) T := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hx
      exact ⟨hx.1.1, by omega, by omega, hx.2⟩
    have hbMin_info := h_isBorder bMin hbMin_mem
    have hbNext_info := h_isBorder bNext hbNext_mem
    have hbMax_info := h_isBorder bMax hbMax_mem
    have hborder_per : ∀ {x y : ℕ}, x ∈ S → y ∈ S → x < y → IsPeriod (T.take y) (y - x) := by
      intro x y hx hy hxy
      have hxi := h_isBorder x hx
      have hyi := h_isBorder y hy
      have hbd := isBorder_take_of_isBorder_of_le hxy.le hyi.2.2.1 hxi.2.2.2 hyi.2.2.2
      have hper := (isBorder_take_iff_isPeriod (T := T.take y) (k := x)
        (by rw [List.length_take_of_le hyi.2.2.1]; omega)).mp hbd
      rwa [List.length_take_of_le hyi.2.2.1] at hper
    by_cases hcard2_eq : S.card = 2
    · have hSeq : S = {bMin, bNext} := by
        have hsub : ({bMin, bNext} : Finset ℕ) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hcard_eq : ({bMin, bNext} : Finset ℕ).card = S.card := by
          rw [Finset.card_pair (by omega), hcard2_eq]
        exact (Finset.eq_of_subset_of_card_le hsub hcard_eq.ge).symm
      refine ⟨⟨bMin, p, 2⟩, ?_, fun _ ↦ hp_pos, by dsimp only; omega⟩
      ext x
      rw [ArithProg.mem_toFinset, hSeq]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        interval_cases i
        · left; omega
        · right; omega
      · rintro (rfl | rfl)
        · exact ⟨0, by omega, by omega⟩
        · exact ⟨1, by omega, by omega⟩
    · have hcard3 : 3 ≤ S.card := by omega
      set q := minPeriod (T.take bMax)
      have hbMax_pos : 0 < (T.take bMax).length := by
        rw [List.length_take_of_le hbMax_info.2.2.1]; omega
      have hq_pos : 0 < q := minPeriod_pos hbMax_pos
      have hq_per : IsPeriod (T.take bMax) q := isPeriod_minPeriod hbMax_pos
      have hq_le_half : 2 * q ≤ bMin := by
        have hbNext_lt_bMax : bNext < bMax := by
          have hS''_ne : (S'.erase bNext).Nonempty := by
            have : 1 ≤ (S'.erase bNext).card := by
              rw [Finset.card_erase_of_mem (Finset.min'_mem S' hS'_ne),
                Finset.card_erase_of_mem hbMin_mem]
              omega
            exact Finset.card_pos.mp (by omega)
          obtain ⟨c, hc⟩ := hS''_ne
          have hne1 : c ≠ bNext := (Finset.mem_erase.mp hc).1
          have hle1 : bNext ≤ c := Finset.min'_le S' c (Finset.mem_of_mem_erase hc)
          have hle2 : c ≤ bMax :=
            Finset.le_max' S c (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
          omega
        have hp1 : IsPeriod (T.take bMax) (bMax - bMin) :=
          hborder_per hbMin_mem hbMax_mem hbMin_lt_bMax
        have hp2 : IsPeriod (T.take bMax) (bMax - bNext) :=
          hborder_per hbNext_mem hbMax_mem hbNext_lt_bMax
        have hsum_le : (bMax - bMin) + (bMax - bNext) ≤ (T.take bMax).length := by
          rw [List.length_take_of_le hbMax_info.2.2.1]
          omega
        have hgcd_per : IsPeriod (T.take bMax) (Nat.gcd (bMax - bMin) (bMax - bNext)) :=
          fine_and_wilf (by omega) (by omega) hsum_le hp1 hp2
        have hg_pos : 0 < Nat.gcd (bMax - bMin) (bMax - bNext) :=
          Nat.gcd_pos_of_pos_left _ (by omega)
        have hq_le_g : q ≤ Nat.gcd (bMax - bMin) (bMax - bNext) :=
          minPeriod_le_of_isPeriod hg_pos hgcd_per
        have hg_dvd1 : Nat.gcd (bMax - bMin) (bMax - bNext) ∣ bMax - bMin := Nat.gcd_dvd_left _ _
        have hg_dvd2 : Nat.gcd (bMax - bMin) (bMax - bNext) ∣ bMax - bNext := Nat.gcd_dvd_right _ _
        have hg_dvd_diff : Nat.gcd (bMax - bMin) (bMax - bNext) ∣ bNext - bMin := by
          have h := Nat.dvd_sub hg_dvd1 hg_dvd2
          simpa [show (bMax - bMin) - (bMax - bNext) = bNext - bMin by omega] using h
        have h1 : Nat.gcd (bMax - bMin) (bMax - bNext) ≤ bNext - bMin :=
          Nat.le_of_dvd (by omega) hg_dvd_diff
        have h2 : Nat.gcd (bMax - bMin) (bMax - bNext) ≤ bMax - bNext :=
          Nat.le_of_dvd (by omega) hg_dvd2
        omega
      have hq_dvd_all : ∀ x ∈ S, q ∣ (bMax - x) := by
        intro x hx
        rcases eq_or_lt_of_le (Finset.le_max' S x hx) with hxeq | hxlt
        · have : bMax - x = 0 := by omega
          rw [this]; exact dvd_zero q
        · have hpx : IsPeriod (T.take bMax) (bMax - x) := hborder_per hx hbMax_mem hxlt
          have hsum : q + (bMax - x) ≤ (T.take bMax).length := by
            rw [List.length_take_of_le hbMax_info.2.2.1]
            have := (h_isBorder x hx).1
            omega
          have hg := fine_and_wilf hq_pos (by omega) hsum hq_per hpx
          have hq_le : q ≤ Nat.gcd q (bMax - x) :=
            minPeriod_le_of_isPeriod (Nat.gcd_pos_of_pos_left _ hq_pos) hg
          have hg_le : Nat.gcd q (bMax - x) ≤ q := Nat.gcd_le_left (bMax - x) hq_pos
          have heq : Nat.gcd q (bMax - x) = q := le_antisymm hg_le hq_le
          exact heq ▸ Nat.gcd_dvd_right q (bMax - x)
      have hmem_of_dvd : ∀ x, bMin ≤ x → x ≤ bMax → q ∣ (bMax - x) → x ∈ S := by
        intro x hx1 hx2 hdvd
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        obtain ⟨k, hk⟩ := hdvd
        have hper_k : IsPeriod (T.take bMax) (bMax - x) := by
          rw [hk, Nat.mul_comm]
          exact isPeriod_mul hq_per k
        have hbd_in : IsBorder ((T.take bMax).take x) (T.take bMax) := by
          rw [isBorder_take_iff_isPeriod (by rw [List.length_take_of_le hbMax_info.2.2.1]; omega)]
          rwa [List.length_take_of_le hbMax_info.2.2.1]
        have htake_eq : (T.take bMax).take x = T.take x := by
          rw [List.take_take, Nat.min_eq_left hx2]
        rw [htake_eq] at hbd_in
        exact hbd_in.trans hbMax_info.2.2.2
      obtain ⟨m, hm⟩ := hq_dvd_all bMin hbMin_mem
      have hq_le_bMax_sub : q ≤ bMax - bMin := Nat.le_of_dvd (by omega) ⟨m, hm⟩
      have hAP_eq : (ArithProg.mk bMin q (m + 1)).toFinset = S := by
        ext x
        rw [ArithProg.mem_toFinset]
        dsimp only
        constructor
        · rintro ⟨i, hi, rfl⟩
          have himul : i * q ≤ m * q := Nat.mul_le_mul_right q (by omega)
          have hqm : q * m = m * q := Nat.mul_comm q m
          apply hmem_of_dvd (bMin + i * q) (by omega) (by omega)
          refine ⟨m - i, ?_⟩
          rw [Nat.mul_sub, Nat.mul_comm q m, Nat.mul_comm q i]
          omega
        · intro hx
          have hle1 : bMin ≤ x := Finset.min'_le S x hx
          have hle2 : x ≤ bMax := Finset.le_max' S x hx
          have hdvd_x : q ∣ x - bMin := by
            have h := Nat.dvd_sub (hq_dvd_all bMin hbMin_mem) (hq_dvd_all x hx)
            simpa [show (bMax - bMin) - (bMax - x) = x - bMin by omega] using h
          obtain ⟨i, hi⟩ := hdvd_x
          have him : i ≤ m := Nat.le_of_mul_le_mul_left (by omega : q * i ≤ q * m) hq_pos
          exact ⟨i, by omega, by rw [Nat.mul_comm]; omega⟩
      refine ⟨⟨bMin, q, m + 1⟩, hAP_eq, fun _ ↦ hq_pos, fun _ ℓ hℓ ↦ ?_⟩
      dsimp only
      have hℓ_mem : ℓ ∈ S := hAP_eq ▸ hℓ
      have hℓ_ge : bMin ≤ ℓ := Finset.min'_le S ℓ hℓ_mem
      have hℓ_le : ℓ ≤ bMax := Finset.le_max' S ℓ hℓ_mem
      have hℓ_len : (T.take ℓ).length = ℓ := List.length_take_of_le (by omega)
      have hℓ_pos : 0 < (T.take ℓ).length := by omega
      have hper_ℓq : IsPeriod (T.take ℓ) q := by
        have htake : (T.take bMax).take ℓ = T.take ℓ := by
          rw [List.take_take, Nat.min_eq_left hℓ_le]
        rw [← htake]
        exact isPeriod_take hq_per
      set r := minPeriod (T.take ℓ)
      have hr_pos : 0 < r := minPeriod_pos hℓ_pos
      have hr_le : r ≤ q := minPeriod_le_of_isPeriod hq_pos hper_ℓq
      have hr_per : IsPeriod (T.take ℓ) r := isPeriod_minPeriod hℓ_pos
      have hg_per : IsPeriod (T.take ℓ) (Nat.gcd q r) :=
        fine_and_wilf hq_pos hr_pos (by omega) hper_ℓq hr_per
      have hg_pos : 0 < Nat.gcd q r := Nat.gcd_pos_of_pos_left r hq_pos
      have hr_le_g : r ≤ Nat.gcd q r := minPeriod_le_of_isPeriod hg_pos hg_per
      have hg_eq_r : Nat.gcd q r = r := le_antisymm (Nat.gcd_le_right q hr_pos) hr_le_g
      have hr_dvd_q : r ∣ q := hg_eq_r ▸ Nat.gcd_dvd_left q r
      have hper_bMax_r : IsPeriod (T.take bMax) r := by
        apply isPeriod_of_dvd_of_take hq_pos hr_pos
          (by rw [List.length_take_of_le hbMax_info.2.2.1]; omega) hr_dvd_q hq_per
        have htake : (T.take bMax).take q = (T.take ℓ).take q := by
          rw [List.take_take, List.take_take, Nat.min_eq_left (by omega),
            Nat.min_eq_left (by omega)]
        rw [htake]
        exact isPeriod_take hr_per
      have hq_le_r : q ≤ r := minPeriod_le_of_isPeriod hr_pos hper_bMax_r
      omega

/-- Maximal step-`p` arithmetic progression of occurrences of `B` in `T` starting at `i` of length
`k`: `B` occurs at `i + t * p` for all `t < k`, and does not occur at `i - p` (if `p ≤ i`) nor
at `i + k * p`. -/
@[expose] def IsMaxOccAP (B T : List α) (p i k : ℕ) : Prop :=
  0 < k ∧
  (∀ t < k, OccursAt B T (i + t * p)) ∧
  (p ≤ i → ¬ OccursAt B T (i - p)) ∧
  ¬ OccursAt B T (i + k * p)

/-- Step-`p` progression cover cut-off theorem (`main.tex:310-323`):
Let `B_t = T[0 .. ℓ₀ + t * p)` (`0 ≤ t < r`) be borders of `T` with common smallest period `p`
(`2 * p ≤ ℓ₀`). Suppose `B_0` is a cover of `T` and `Δ ≥ 1` is the minimum length of a maximal
step-`p` arithmetic progression of occurrences of `B_0` in `T`. Then for every `t < r`:
`B_t` is a cover of `T` if and only if `t < Δ`. -/
theorem covers_in_border_ap_cutoff [DecidableEq α] {T : List α} {ℓ₀ p r Δ : ℕ}
    (hp : 0 < p) (h2p : 2 * p ≤ ℓ₀) (hbound : ℓ₀ + (r - 1) * p ≤ T.length)
    (hborders : ∀ t < r, IsBorder (T.take (ℓ₀ + t * p)) T)
    (hminPer : minPeriod (T.take ℓ₀) = p)
    (hcov0 : IsCover (T.take ℓ₀) T)
    (hΔ_min : ∀ i k, IsMaxOccAP (T.take ℓ₀) T p i k → Δ ≤ k)
    (hΔ_att : ∃ i, IsMaxOccAP (T.take ℓ₀) T p i Δ) :
    ∀ t < r, IsCover (T.take (ℓ₀ + t * p)) T ↔ t < Δ := by
  have hTpos : 0 < T.length := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have := hcov0.pos; rw [List.length_take] at this; omega
    · omega
  have hB0_len : (T.take ℓ₀).length = ℓ₀ := List.length_take_of_le (by
    have := hcov0.length_le hTpos; rw [List.length_take] at this; omega)
  have hper_B0 : IsPeriod (T.take ℓ₀) p := hminPer ▸ isPeriod_minPeriod (by omega)
  have hper_Bt : ∀ t < r, IsPeriod (T.take (ℓ₀ + t * p)) p := by
    intro t ht
    induction t with
    | zero => simpa using hper_B0
    | succ t _ =>
      have hlen_st : ℓ₀ + (t + 1) * p ≤ T.length := by
        have : (t + 1) * p ≤ (r - 1) * p := Nat.mul_le_mul_right p (by omega)
        omega
      have hbd1 := hborders t (by omega)
      have hbd2 := hborders (t + 1) ht
      have hbd_in := isBorder_take_of_isBorder_of_le (by rw [Nat.succ_mul]; omega) hlen_st hbd1 hbd2
      have hper := (isBorder_take_iff_isPeriod (by
        rw [List.length_take_of_le hlen_st, Nat.succ_mul]; omega)).mp hbd_in
      rw [List.length_take_of_le hlen_st,
        show ℓ₀ + (t + 1) * p - (ℓ₀ + t * p) = p by rw [Nat.succ_mul]; omega] at hper
      exact hper
  have hoccs_Bt_iff : ∀ t < r, ∀ pos,
      OccursAt (T.take (ℓ₀ + t * p)) T pos ↔ ∀ s ≤ t, OccursAt (T.take ℓ₀) T (pos + s * p) := by
    intro t ht pos
    have hlen_t : ℓ₀ + t * p ≤ T.length := by
      have : t * p ≤ (r - 1) * p := Nat.mul_le_mul_right p (by omega)
      omega
    have hlen_eq : (T.take (ℓ₀ + t * p)).length = ℓ₀ + t * p := List.length_take_of_le hlen_t
    have hpt := hper_Bt t ht
    constructor
    · intro ho s hs
      rcases occursAt_iff_getElem.mp ho with ⟨hle, hget⟩
      rw [hlen_eq] at hle
      rw [occursAt_iff_getElem]
      have hsle : s * p ≤ t * p := Nat.mul_le_mul_right p hs
      refine ⟨by rw [hB0_len]; omega, fun j hj ↦ ?_⟩
      rw [hB0_len] at hj
      have h1 := hget (s * p + j) (by rw [hlen_eq]; omega)
      have h2 := isPeriod_mul hpt s j (by rw [hlen_eq]; omega)
      simp only [List.getElem_take] at h1 h2 ⊢
      calc T[pos + s * p + j]'(by omega)
          = T[pos + (s * p + j)]'(by omega) := by congr 1; omega
        _ = T[s * p + j]'(by omega) := h1
        _ = T[j + s * p]'(by omega) := by congr 1; omega
        _ = T[j]'(by omega) := h2.symm
    · intro hall
      rw [occursAt_iff_getElem]
      have hlast := (hall t le_rfl).1
      rw [hB0_len] at hlast
      refine ⟨by rw [hlen_eq]; omega, fun j hj ↦ ?_⟩
      rw [hlen_eq] at hj
      by_cases hj0 : j < ℓ₀
      · have h0 := (hall 0 (Nat.zero_le t)).getElem (by rw [hB0_len]; exact hj0)
        simp only [Nat.zero_mul, Nat.add_zero, List.getElem_take] at h0 ⊢
        exact h0
      · set s := min t ((j - (ℓ₀ - p)) / p)
        have hs_le : s ≤ t := Nat.min_le_left _ _
        have hrem_ge : s * p ≤ j := by
          have : s ≤ (j - (ℓ₀ - p)) / p := Nat.min_le_right _ _
          have hmul : s * p ≤ ((j - (ℓ₀ - p)) / p) * p := Nat.mul_le_mul_right p this
          have hdiv := Nat.div_mul_le_self (j - (ℓ₀ - p)) p
          omega
        have hrem_lt : j - s * p < ℓ₀ := by
          by_cases hmin : t ≤ (j - (ℓ₀ - p)) / p
          · have : s = t := Nat.min_eq_left hmin
            rw [this]; omega
          · have : s = (j - (ℓ₀ - p)) / p := Nat.min_eq_right (Nat.le_of_not_ge hmin)
            rw [this]
            have hmod := Nat.div_add_mod (j - (ℓ₀ - p)) p
            have hmlt := Nat.mod_lt (j - (ℓ₀ - p)) hp
            rw [Nat.mul_comm] at hmod
            omega
        have hs_occ := (hall s hs_le).getElem (j := j - s * p) (by rw [hB0_len]; exact hrem_lt)
        have hper_s := isPeriod_mul hpt s (j - s * p) (by rw [hlen_eq]; omega)
        simp only [List.getElem_take] at hs_occ hper_s ⊢
        calc T[pos + j]'(by omega)
            = T[pos + s * p + (j - s * p)]'(by omega) := by congr 1; omega
          _ = T[j - s * p]'(by omega) := hs_occ
          _ = T[j - s * p + s * p]'(by omega) := hper_s
          _ = T[j]'(by omega) := by congr 1; omega
  have hex_max_ap : ∀ pos, OccursAt (T.take ℓ₀) T pos →
      ∃ i k, IsMaxOccAP (T.take ℓ₀) T p i k ∧ ∃ s < k, pos = i + s * p := by
    intro pos hpos
    have hleft : ∀ n, ∀ a, a ≤ n → OccursAt (T.take ℓ₀) T a →
        ∃ i s, a = i + s * p ∧ (∀ u ≤ s, OccursAt (T.take ℓ₀) T (i + u * p)) ∧
          (p ≤ i → ¬ OccursAt (T.take ℓ₀) T (i - p)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro a ha hoa
        by_cases hprev : p ≤ a ∧ OccursAt (T.take ℓ₀) T (a - p)
        · obtain ⟨i, s, heq, hall, hstop⟩ := ih (a - p) (by omega) (a - p) le_rfl hprev.2
          refine ⟨i, s + 1, ?_, ?_, hstop⟩
          · rw [Nat.succ_mul]; omega
          · intro u hu
            rcases eq_or_lt_of_le hu with rfl | hult
            · have : i + (s + 1) * p = a := by rw [Nat.succ_mul]; omega
              rwa [this]
            · exact hall u (by omega)
        · refine ⟨a, 0, by simp, fun u hu ↦ by
            have : u = 0 := by omega
            subst this; simpa using hoa, fun hpa ho ↦ hprev ⟨hpa, ho⟩⟩
    obtain ⟨i, s, rfl, hleft_all, hleft_stop⟩ := hleft pos pos le_rfl hpos
    have hright : ∀ m, ∀ k, k ≤ T.length + 1 → T.length + 1 - k = m →
        (∀ u < k, OccursAt (T.take ℓ₀) T (i + u * p)) →
        ∃ k', k ≤ k' ∧ (∀ u < k', OccursAt (T.take ℓ₀) T (i + u * p)) ∧
          ¬ OccursAt (T.take ℓ₀) T (i + k' * p) := by
      intro m
      induction m with
      | zero =>
        intro k hk hm hall
        refine ⟨k, le_rfl, hall, fun ho ↦ ?_⟩
        have h1 := ho.1
        have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k hp
        omega
      | succ m ih =>
        intro k hk hm hall
        by_cases hnext : OccursAt (T.take ℓ₀) T (i + k * p)
        · have hk1 : k + 1 ≤ T.length + 1 := by omega
          obtain ⟨k', hk', hall', hstop'⟩ := ih (k + 1) hk1 (by omega) fun u hu ↦ by
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hu) with rfl | hult
            · exact hnext
            · exact hall u hult
          exact ⟨k', by omega, hall', hstop'⟩
        · exact ⟨k, le_rfl, hall, hnext⟩
    have hs1_le : s + 1 ≤ T.length + 1 := by
      have h1 := hpos.1
      have hsp : s ≤ s * p := Nat.le_mul_of_pos_right s hp
      omega
    obtain ⟨k, hk_ge, hall_k, hstop_k⟩ := hright (T.length + 1 - (s + 1)) (s + 1) hs1_le rfl
      (fun u hu ↦ hleft_all u (by omega))
    exact ⟨i, k, ⟨by omega, hall_k, hleft_stop, hstop_k⟩, s, by omega, rfl⟩
  intro t ht
  have hlen_t : ℓ₀ + t * p ≤ T.length := by
    have : t * p ≤ (r - 1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  constructor
  · intro hcov_t
    by_contra hge
    have hΔ_le_t : Δ ≤ t := Nat.le_of_not_lt hge
    obtain ⟨i, hmax⟩ := hΔ_att
    have hΔ_pos : 0 < Δ := hmax.1
    have ho0 : OccursAt (T.take ℓ₀) T i := by simpa using hmax.2.1 0 hΔ_pos
    have hip_lt : i + p < T.length := by
      have := ho0.1; rw [hB0_len] at this; omega
    obtain ⟨j, hj_occ, hj_le, hj_gt⟩ := hcov_t.2 (i + p) hip_lt
    rw [List.length_take_of_le hlen_t] at hj_gt
    have hj_ap : ∀ s ≤ t, OccursAt (T.take ℓ₀) T (j + s * p) :=
      (hoccs_Bt_iff t ht j).mp hj_occ
    have hbridge : ∀ a b, a < b → b - a ≤ ℓ₀ - p →
        OccursAt (T.take ℓ₀) T a → OccursAt (T.take ℓ₀) T b →
        p ∣ (b - a) ∧ ∀ m, m * p ≤ b - a → OccursAt (T.take ℓ₀) T (a + m * p) := by
      intro a b hab hdiff hoa hob
      set q := b - a
      have hq_pos : 0 < q := by omega
      have hper_q : IsPeriod (T.take ℓ₀) q := isPeriod_of_two_occursAt hab.le hoa hob
      have hg_per : IsPeriod (T.take ℓ₀) (Nat.gcd p q) :=
        fine_and_wilf hp hq_pos (by omega) hper_B0 hper_q
      have hg_pos : 0 < Nat.gcd p q := Nat.gcd_pos_of_pos_left q hp
      have hp_le_g : p ≤ Nat.gcd p q := by
        have h1 := minPeriod_le_of_isPeriod hg_pos hg_per
        rwa [hminPer] at h1
      have hg_eq_p : Nat.gcd p q = p := le_antisymm (Nat.gcd_le_left q hp) hp_le_g
      have hp_dvd : p ∣ q := hg_eq_p ▸ Nat.gcd_dvd_right p q
      refine ⟨hp_dvd, fun m hm ↦ ?_⟩
      have hblen : b + ℓ₀ ≤ T.length := by have := hob.1; rwa [hB0_len] at this
      have hsub_per : IsPeriod (subword T a (b + ℓ₀)) p := by
        intro u hu
        rw [length_subword_of_le hblen] at hu
        rw [getElem_subword (by rw [length_subword_of_le hblen]; omega),
            getElem_subword (by rw [length_subword_of_le hblen]; omega)]
        by_cases hu1 : u + p < ℓ₀
        · have e1 := hoa.getElem (j := u) (by rw [hB0_len]; omega)
          have e2 := hoa.getElem (j := u + p) (by rw [hB0_len]; omega)
          have e3 := hper_B0 u (by rw [hB0_len]; omega)
          rw [e1, e2]; exact e3
        · have hu2 : q ≤ u := by omega
          have e1 := hob.getElem (j := u - q) (by rw [hB0_len]; omega)
          have e2 := hob.getElem (j := u - q + p) (by rw [hB0_len]; omega)
          have e3 := hper_B0 (u - q) (by rw [hB0_len]; omega)
          rw [show T[a + u]'(by omega) = T[b + (u - q)]'(by omega) by congr 1; omega,
              show T[a + (u + p)]'(by omega) = T[b + (u - q + p)]'(by omega) by congr 1; omega,
              e1, e2]
          exact e3
      rw [occursAt_iff_getElem]
      refine ⟨by rw [hB0_len]; omega, fun u hu ↦ ?_⟩
      rw [hB0_len] at hu
      have hper_m := isPeriod_mul hsub_per m u (by rw [length_subword_of_le hblen]; omega)
      rw [getElem_subword (by rw [length_subword_of_le hblen]; omega),
          getElem_subword (by rw [length_subword_of_le hblen]; omega)] at hper_m
      have e0 := hoa.getElem (j := u) (by rw [hB0_len]; exact hu)
      simp only [List.getElem_take] at e0 ⊢
      rw [show T[a + m * p + u]'(by omega) = T[a + (u + m * p)]'(by omega) by congr 1; omega,
        ← hper_m, e0]
    by_cases hlast_lt : j + t * p < i
    · have hdiff_le : i - (j + t * p) ≤ ℓ₀ - p := by omega
      obtain ⟨⟨m, hm⟩, hfill⟩ := hbridge (j + t * p) i hlast_lt hdiff_le (hj_ap t le_rfl) ho0
      have hm_pos : 1 ≤ m := by
        rcases m with _ | m
        · simp at hm; omega
        · omega
      have hmp_eq : m * p = i - (j + t * p) := by rw [Nat.mul_comm, ← hm]
      have hp_le_mp : p ≤ m * p := by nlinarith
      have hsub_mp : (m - 1) * p = m * p - p := by rw [Nat.sub_mul, Nat.one_mul]
      have hocc_prev := hfill (m - 1) (by omega)
      have heq_prev : j + t * p + (m - 1) * p = i - p := by omega
      rw [heq_prev] at hocc_prev
      exact hmax.2.2.1 (by omega) hocc_prev
    · by_cases hfirst_gt : i + (Δ - 1) * p < j
      · have hdiff_le : j - (i + (Δ - 1) * p) ≤ ℓ₀ - p := by omega
        have ho_last : OccursAt (T.take ℓ₀) T (i + (Δ - 1) * p) := hmax.2.1 (Δ - 1) (by omega)
        obtain ⟨⟨m, hm⟩, hfill⟩ :=
          hbridge (i + (Δ - 1) * p) j hfirst_gt hdiff_le ho_last
            (by simpa using hj_ap 0 (Nat.zero_le t))
        have hm_pos : 1 ≤ m := by
          rcases m with _ | m
          · simp at hm; omega
          · omega
        have hocc_next := hfill 1 (by rw [Nat.one_mul, hm]; exact Nat.le_mul_of_pos_right p hm_pos)
        have hΔp : (Δ - 1) * p + p = Δ * p := by
          rw [Nat.sub_mul, Nat.one_mul]
          have : p ≤ Δ * p := Nat.le_mul_of_pos_left p hΔ_pos
          omega
        have heq_next : i + (Δ - 1) * p + 1 * p = i + Δ * p := by rw [Nat.one_mul]; omega
        rw [heq_next] at hocc_next
        exact hmax.2.2.2 hocc_next
      · have hj_le_last : j ≤ i + (Δ - 1) * p := Nat.le_of_not_lt hfirst_gt
        have hi_le_last : i ≤ j + t * p := Nat.le_of_not_lt hlast_lt
        by_cases hj_ge_i : i ≤ j
        · set u := (j - i) / p with hu_def
          have hdiv_le : u ≤ Δ - 1 := by
            have h1 := Nat.div_le_div_right (c := p) (show j - i ≤ (Δ - 1) * p by omega)
            rwa [Nat.mul_div_cancel _ hp] at h1
          have hu_lt : u < Δ := by omega
          have hmod_eq : u * p + (j - i) % p = j - i := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod (j - i) p
          have hmod_lt : (j - i) % p < p := Nat.mod_lt (j - i) hp
          have hrem_ge : i + u * p ≤ j := by omega
          have hrem_lt : j - (i + u * p) < p := by omega
          by_cases heq : j = i + u * p
          · have hΔu_le : Δ - u ≤ t := (Nat.sub_le Δ u).trans (by omega)
            have hocc := hj_ap (Δ - u) hΔu_le
            have heq_end : j + (Δ - u) * p = i + Δ * p := by
              rw [heq, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
            rw [heq_end] at hocc
            exact hmax.2.2.2 hocc
          · have hho := hmax.2.1 u hu_lt
            have hq_per := isPeriod_of_two_occursAt hrem_ge hho
              (by simpa using hj_ap 0 (Nat.zero_le t))
            have hle := minPeriod_le_of_isPeriod (by omega) hq_per
            rw [hminPer] at hle
            omega
        · have hj_lt_i : j < i := Nat.lt_of_not_ge hj_ge_i
          set s := (i - j) / p with hs_def
          have hmod_eq : s * p + (i - j) % p = i - j := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod (i - j) p
          have hmod_lt : (i - j) % p < p := Nat.mod_lt (i - j) hp
          have hge : j + s * p ≤ i := by omega
          have hlt : i - (j + s * p) < p := by omega
          have hs_le_t : s ≤ t := by
            have h1 := Nat.div_le_div_right (c := p) (show i - j ≤ t * p by omega)
            rwa [Nat.mul_div_cancel _ hp] at h1
          by_cases heq : j + s * p = i
          · have hs_pos : 1 ≤ s := by
              rcases s with _ | s
              · simp at heq; omega
              · omega
            have hocc := hj_ap (s - 1) (by omega)
            have hp_le_sp : p ≤ s * p := Nat.le_mul_of_pos_left p hs_pos
            have hsub_sp : (s - 1) * p = s * p - p := by rw [Nat.sub_mul, Nat.one_mul]
            have heq_prev : j + (s - 1) * p = i - p := by omega
            rw [heq_prev] at hocc
            exact hmax.2.2.1 (by omega) hocc
          · have hq_per := isPeriod_of_two_occursAt hge (hj_ap s hs_le_t) ho0
            have hle := minPeriod_le_of_isPeriod (by omega) hq_per
            rw [hminPer] at hle
            omega
  · intro ht_lt
    refine ⟨by rw [List.length_take_of_le hlen_t]; omega, fun pos hpos ↦ ?_⟩
    obtain ⟨a, ha_occ, ha_le, ha_gt⟩ := hcov0.2 pos hpos
    rw [hB0_len] at ha_gt
    obtain ⟨i, k, hmax, s, hs_lt, rfl⟩ := hex_max_ap a ha_occ
    have hk_ge : Δ ≤ k := hΔ_min i k hmax
    set s' := min s (k - 1 - t)
    have hs'_occ : OccursAt (T.take (ℓ₀ + t * p)) T (i + s' * p) := by
      rw [hoccs_Bt_iff t ht]
      intro u hu
      have hu_lt : s' + u < k := by omega
      have h := hmax.2.1 (s' + u) hu_lt
      simpa [Nat.add_mul, Nat.add_assoc] using h
    refine ⟨i + s' * p, hs'_occ, ?_, ?_⟩
    · have : s' * p ≤ s * p := Nat.mul_le_mul_right p (Nat.min_le_left _ _)
      omega
    · rw [List.length_take_of_le hlen_t]
      by_cases hmin : s ≤ k - 1 - t
      · have : s' = s := Nat.min_eq_left hmin
        rw [this]; omega
      · have : s' = k - 1 - t := Nat.min_eq_right (Nat.le_of_not_ge hmin)
        rw [this]
        have hmul : s * p ≤ (k - 1 - t) * p + t * p := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right p (by omega)
        omega

/-- Every string `T` of length `n` has a disjoint arithmetic-progression representation of
`coverLengths T` with at most `Nat.log 2 n + 1` progressions (`main.tex:102-103`). -/
theorem exists_covers_representation_log_aps [DecidableEq α] (T : List α) :
    ∃ aps : List ArithProg,
      RepresentsSet (coverLengths T) aps ∧ aps.length ≤ Nat.log 2 T.length + 1 := by
  by_cases hT : T.length = 0
  · refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, by simp⟩
    ext x
    simp only [ArithProg.listUnion_nil, Finset.notMem_empty, mem_coverLengths, hT, false_iff]
    omega
  · have hbucket : ∀ k : ℕ, ∃ ap : ArithProg,
        ap.toFinset = (coverLengths T).filter (fun ℓ ↦ 2 ^ k ≤ ℓ ∧ ℓ < 2 ^ (k + 1)) := by
      intro k
      set d := 2 ^ k
      have hd : 0 < d := Nat.two_pow_pos k
      obtain ⟨ap, hap_eq, hap_step, _⟩ := borders_dyadic_arithProg T hd
      set ap' : ArithProg :=
        if 0 < ap.count ∧ ap.start + (ap.count - 1) * ap.step = 2 * d then
          ⟨ap.start, ap.step, ap.count - 1⟩
        else ap
      have hap'_sub : ap'.toFinset =
          (Finset.Icc d (min (2 * d - 1) T.length)).filter (fun ℓ ↦ IsBorder (T.take ℓ) T) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc]
        by_cases h : 0 < ap.count ∧ ap.start + (ap.count - 1) * ap.step = 2 * d
        · have hap'_eq : ap' = ⟨ap.start, ap.step, ap.count - 1⟩ := by simp [ap', h]
          rw [hap'_eq, ArithProg.mem_toFinset]
          dsimp only
          constructor
          · rintro ⟨i, hi, rfl⟩
            have hmem : ap.start + i * ap.step ∈ ap.toFinset :=
              ArithProg.mem_toFinset.mpr ⟨i, by omega, rfl⟩
            rw [hap_eq, Finset.mem_filter, Finset.mem_Icc] at hmem
            have hstep_pos : 0 < ap.step := hap_step (by omega)
            have hlt : ap.start + i * ap.step < 2 * d := by
              have : i * ap.step < (ap.count - 1) * ap.step :=
                Nat.mul_lt_mul_of_pos_right hi hstep_pos
              omega
            exact ⟨⟨hmem.1.1, by omega⟩, hmem.2⟩
          · rintro ⟨⟨hx1, hx2⟩, hbd⟩
            have hmem : x ∈ ap.toFinset := by
              rw [hap_eq, Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨hx1, by omega⟩, hbd⟩
            obtain ⟨i, hi, rfl⟩ := ArithProg.mem_toFinset.mp hmem
            refine ⟨i, ?_, rfl⟩
            by_contra hi_ge
            have hieq : i = ap.count - 1 := by omega
            subst hieq
            omega
        · have hap'_eq : ap' = ap := by simp [ap', h]
          rw [hap'_eq, hap_eq, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hx1, hx2⟩, hbd⟩
            refine ⟨⟨hx1, ?_⟩, hbd⟩
            by_contra hgt
            have hx2d : x = 2 * d := by omega
            have hmem : x ∈ ap.toFinset := by
              rw [hap_eq, Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨hx1, hx2⟩, hbd⟩
            obtain ⟨i, hi, heqi⟩ := ArithProg.mem_toFinset.mp hmem
            have hmax_mem : ap.start + (ap.count - 1) * ap.step ∈ ap.toFinset :=
              ArithProg.mem_toFinset.mpr ⟨ap.count - 1, by omega, rfl⟩
            rw [hap_eq, Finset.mem_filter, Finset.mem_Icc] at hmax_mem
            have : i * ap.step ≤ (ap.count - 1) * ap.step := Nat.mul_le_mul_right _ (by omega)
            exact h ⟨by omega, by omega⟩
          · rintro ⟨⟨hx1, hx2⟩, hbd⟩
            exact ⟨⟨hx1, by omega⟩, hbd⟩
      have hdown : ∀ {i j : ℕ}, i ≤ j → j < ap'.count →
          IsCover (T.take (ap'.start + j * ap'.step)) T →
          IsCover (T.take (ap'.start + i * ap'.step)) T := by
        intro i j hij hj hcovj
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact hcovj
        · have hmem_i : ap'.start + i * ap'.step ∈ ap'.toFinset :=
            ArithProg.mem_toFinset.mpr ⟨i, by omega, rfl⟩
          have hmem_j : ap'.start + j * ap'.step ∈ ap'.toFinset :=
            ArithProg.mem_toFinset.mpr ⟨j, hj, rfl⟩
          rw [hap'_sub, Finset.mem_filter, Finset.mem_Icc] at hmem_i hmem_j
          have hle_ij : ap'.start + i * ap'.step ≤ ap'.start + j * ap'.step := by
            have := Nat.mul_le_mul_right ap'.step hij; omega
          have hbd_in := isBorder_take_of_isBorder_of_le hle_ij (by omega) hmem_i.2 hmem_j.2
          rw [List.take_take, Nat.min_eq_left hle_ij] at hbd_in
          set Bi := T.take (ap'.start + i * ap'.step)
          set Bj := T.take (ap'.start + j * ap'.step)
          have hBi_len : Bi.length = ap'.start + i * ap'.step :=
            List.length_take_of_le (by omega)
          have hBj_len : Bj.length = ap'.start + j * ap'.step :=
            List.length_take_of_le (by omega)
          have hBi_cov_Bj : IsCover Bi Bj := by
            refine ⟨by omega, fun pos hpos ↦ ?_⟩
            by_cases h1 : pos < Bi.length
            · exact ⟨0, occursAt_zero_iff.mpr hbd_in.1, Nat.zero_le _, by omega⟩
            · exact ⟨Bj.length - Bi.length, (occursAt_sub_iff (by omega)).mpr hbd_in.2,
                by omega, by omega⟩
          exact hBi_cov_Bj.trans hcovj
      set good := (Finset.range ap'.count).filter
        (fun i ↦ IsCover (T.take (ap'.start + i * ap'.step)) T)
      refine ⟨⟨ap'.start, ap'.step, good.card⟩, ?_⟩
      have hgood_eq : good = Finset.range good.card := by
        apply Finset.eq_of_subset_of_card_le _ (by simp)
        intro i hi
        rw [Finset.mem_range]
        have hsub : Finset.range (i + 1) ⊆ good := by
          intro u hu
          rw [Finset.mem_range] at hu
          simp only [good, Finset.mem_filter, Finset.mem_range] at hi ⊢
          exact ⟨by omega, hdown (by omega) hi.1 hi.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle
        omega
      ext x
      rw [ArithProg.mem_toFinset]
      dsimp only
      simp only [Finset.mem_filter, mem_coverLengths, Nat.pow_succ, Nat.mul_comm _ 2]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hmem_g : i ∈ good := by rw [hgood_eq]; exact Finset.mem_range.mpr hi
        simp only [good, Finset.mem_filter, Finset.mem_range] at hmem_g
        have hmem_ap : ap'.start + i * ap'.step ∈ ap'.toFinset :=
          ArithProg.mem_toFinset.mpr ⟨i, hmem_g.1, rfl⟩
        rw [hap'_sub, Finset.mem_filter, Finset.mem_Icc] at hmem_ap
        exact ⟨⟨by omega, by omega, hmem_g.2⟩, hmem_ap.1.1, by omega⟩
      · rintro ⟨⟨hx1, hxT, hcov⟩, hxd, hx2d⟩
        have hbd : IsBorder (T.take x) T := hcov.isBorder (by omega)
        have hmem_ap : x ∈ ap'.toFinset := by
          rw [hap'_sub, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hxd, by omega⟩, hbd⟩
        obtain ⟨i, hi, rfl⟩ := ArithProg.mem_toFinset.mp hmem_ap
        have hmem_g : i ∈ good := by
          simp only [good, Finset.mem_filter, Finset.mem_range]
          exact ⟨hi, hcov⟩
        rw [hgood_eq, Finset.mem_range] at hmem_g
        exact ⟨i, hmem_g, rfl⟩
    choose f hf using hbucket
    refine ⟨(List.range (Nat.log 2 T.length + 1)).map f, ⟨?_, ?_⟩, by simp⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
      intro k₁ k₂ _ _ hlt
      rw [hf k₁, hf k₂, Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by decide) hlt
      omega
    · ext x
      rw [ArithProg.mem_listUnion]
      constructor
      · rintro ⟨ap, hap, hx⟩
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hap
        rw [hf k, Finset.mem_filter] at hx
        exact hx.1
      · intro hx
        have hx_info := mem_coverLengths.mp hx
        set k := Nat.log 2 x
        have hk_le : k ≤ Nat.log 2 T.length := Nat.log_mono_right hx_info.2.1
        refine ⟨f k, List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
        rw [hf k, Finset.mem_filter]
        exact ⟨hx, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) x⟩

end Papers.arxiv_2409_14559

end
