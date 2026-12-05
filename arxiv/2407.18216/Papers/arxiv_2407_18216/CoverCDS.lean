module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Lecroq, Francesco Pio Marino,
   "Efficient Computation of Periods and Covers Using Sampling", arXiv:2407.18216,
   https://arxiv.org/abs/2407.18216. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18216.SamplingPeriod

/-!
# Computing Non-Periodic Borders and Shortest Covers from `CDS` Representations

This module formalizes the cover theory, periodic border reduction, non-periodic border enumeration
algorithm `bordersCDS`, and `CDS`-based shortest-cover algorithm from Sections 2, 3.2, 4 (Figure 5),
and 5 of Thierry Lecroq and Francesco Pio Marino,
*Efficient Computation of Periods and Covers Using Sampling* (`arXiv:2407.18216`,
`main.tex:832-842, 949-1000, 1232-1287`).

## Main definitions

* `shrinkMbar`: cumulative-sum index decrement loop updating $\bar{m}$ after shortening a prefix to
  a border length `b` (Figure 5, `main.tex:1257-1260`).
* `bordersCDSLoop`, `bordersCDS`: `CDS`-based computation of non-empty non-periodic border lengths
  in strictly decreasing order (corrected Figure 5, `main.tex:1237-1273`).
* `shortestCoverScan`, `shortestCoverCDS`: stack-based shortest-cover algorithm operating on the
  candidate border lengths produced by `bordersCDS` and exact occurrence positions from KMP
  (`main.tex:961-967, 1275-1287`).

## Main results

* `IsCover.boundary_occPositions` (`main.tex:838`): every cover `w` of non-empty `x` satisfies
  `0 ∈ occPositions w x` and `x.length - w.length ∈ occPositions w x` (hence is a prefix and suffix
  of `x`).
* `IsCover.trans` and `IsCover.of_isProperBorderLen`: transitivity of covering and inheritance of
  covers to all longer borders (`main.tex:961`).
* `isCover_iterBorder_iff`: characterization of covering via the iterated border sequence
  $\mathrm{Border}^0(x), \mathrm{Border}^1(x), \dots$ (`main.tex:954-961`).
* `mod_sub_eq_of_border_periodic` and `periodic_border_reduction` (`main.tex:963-967`): Fine–Wilf
  congruence $m \bmod (n - \ell) = n \bmod (n - \ell)$ and invariance of the shortest cover under
  periodic reduction $\ell \mapsto (n - \ell) + (n \bmod (n - \ell))$.
* `bordersCDS_spec`: `bordersCDS x` returns strictly decreasing non-empty proper border lengths of
  `x` containing `(shortestCover x).length` (together with `x.length`).
* `shortestCoverCDS_spec`: for every string `x` over any `[DecidableEq α]`, `shortestCoverCDS x`
  is the unique shortest cover of `x`, and `IsSuperprimitive x ↔ shortestCoverCDS x = x`.
* Worked example (`example_abaababaaba_shortest_cover`, `main.tex:989-999`), non-degenerate
  superprimitive witness (`example_abacaba_superprimitive`), and compiling counterexample to the
  literal Figure 5 formula typos (`bordersCDS_literal_formula_counterexample`,
  `main.tex:1255, 1261`).
-/

public section

namespace Papers.arxiv_2407_18216

open Cslib.Algorithms.Lean.KMP

/-! ## Foundational Properties of String Covers (Sections 2 and 3.2) -/

/-- A cover `w` of a non-empty string `x` is both a prefix and a suffix of `x`, and its starting
positions include both `0` and `x.length - w.length` (`main.tex:838`). -/
theorem IsCover.boundary_occPositions {α : Type*} [DecidableEq α] {w x : List α}
    (hw : IsCover w x) (hx : x ≠ []) :
    0 ∈ occPositions w x ∧ x.length - w.length ∈ occPositions w x ∧ w <+: x ∧ w <:+ x := by
  have hxpos : 0 < x.length := List.length_pos_iff.mpr hx
  obtain ⟨i0, hi0_le, hi0_pref, hi0_le0, _⟩ := hw.2 0 hxpos
  obtain rfl : i0 = 0 := by omega
  have hpref : w <+: x := by simpa only [List.drop_zero] using hi0_pref
  obtain ⟨il, hil_le, hil_pref, hil_le_last, hlast_lt⟩ := hw.2 (x.length - 1) (by omega)
  have hil_eq : il = x.length - w.length := by omega
  subst hil_eq
  have hsuf : w <:+ x := by
    rw [List.suffix_iff_eq_drop]
    rcases hil_pref with ⟨t, ht⟩
    have ht0 : t.length = 0 := by
      have := congrArg List.length ht
      rw [List.length_append, List.length_drop] at this
      omega
    rw [List.eq_nil_of_length_eq_zero ht0, List.append_nil] at ht
    exact ht
  have hmem0 : 0 ∈ occPositions w x :=
    (mem_kmpMatchesList_iff w x 0).mpr ⟨Nat.zero_le _, by simpa only [List.drop_zero] using hpref⟩
  have hmemLast : x.length - w.length ∈ occPositions w x :=
    (mem_kmpMatchesList_iff w x (x.length - w.length)).mpr ⟨Nat.sub_le _ _, hil_pref⟩
  exact ⟨hmem0, hmemLast, hpref, hsuf⟩

/-- Every proper cover of `x` is a non-empty border of `x` (`main.tex:951`). -/
theorem IsCover.isBorder_of_ne {α : Type*} {w x : List α} (hw : IsCover w x) (hne : w ≠ x) :
    IsBorder w x ∧ w ≠ [] := by
  have hxne : x ≠ [] := by
    intro hx0
    subst hx0
    exact hne (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw.1))
  exact ⟨⟨hw.prefix_and_suffix.1, hw.prefix_and_suffix.2, hne⟩, hw.ne_nil hxne⟩

/-- Covering is transitive: if `u` covers `w` and `w` covers `x`, then `u` covers `x`. -/
theorem IsCover.trans {α : Type*} {u w x : List α} (huw : IsCover u w) (hwx : IsCover w x) :
    IsCover u x := by
  refine ⟨le_trans huw.1 hwx.1, fun j hj => ?_⟩
  obtain ⟨i1, hi1_le, hi1_pref, hi1_j, hj_lt1⟩ := hwx.2 j hj
  obtain ⟨i2, hi2_le, hi2_pref, hi2_j, hj_lt2⟩ := huw.2 (j - i1) (by omega)
  refine ⟨i1 + i2, by omega, ?_, by omega, by omega⟩
  have hdrop : w.drop i2 <+: x.drop (i1 + i2) := by
    rw [← List.drop_drop]
    exact hi1_pref.drop i2
  exact hi2_pref.trans hdrop

/-- Cover inheritance to borders: if `w` covers `x` and `k` is a proper border length of `x`
with `w.length ≤ k` (or `k = x.length`), then `w` covers `x.take k` (`main.tex:961`). -/
theorem IsCover.of_eq_or_isProperBorderLen {α : Type*} {w x : List α} {k : ℕ}
    (hw : IsCover w x) (hk : k = x.length ∨ IsProperBorderLen x k) (hwk : w.length ≤ k) :
    IsCover w (x.take k) := by
  rcases hk with rfl | hpb
  · simpa only [List.take_length] using hw
  · have hk_lt : k < x.length := hpb.1
    have htake_len : (x.take k).length = k := List.length_take_of_le hk_lt.le
    refine ⟨by rw [htake_len]; exact hwk, fun j hj => ?_⟩
    rw [htake_len] at hj
    by_cases htail : k - w.length ≤ j
    · -- Covered by the suffix occurrence of `w` in `x.take k`.
      have hwsuf_k : w <:+ x.take k :=
        List.suffix_of_suffix_length_le hw.prefix_and_suffix.2 hpb.2 (by rw [htake_len]; exact hwk)
      have hdrop_eq : (x.take k).drop (k - w.length) = w := by
        have := List.suffix_iff_eq_drop.mp hwsuf_k
        simpa only [htake_len] using this.symm
      exact ⟨k - w.length, by rw [htake_len]; omega, by rw [hdrop_eq], htail, by omega⟩
    · -- Covered by an occurrence of `w` in `x` that lies strictly within `[0, k)`.
      obtain ⟨i, hi_le, hi_pref, hij, hj_lt⟩ := hw.2 j (Nat.lt_trans hj hk_lt)
      refine ⟨i, by rw [htake_len]; omega, ?_, hij, hj_lt⟩
      rw [List.drop_take]
      rw [List.prefix_iff_eq_take] at hi_pref ⊢
      rw [List.take_take, Nat.min_eq_left (by omega)]
      exact hi_pref

/-- Iterated-border covering characterization (`main.tex:961`): for any non-empty string `x` and
`j : ℕ`, `iterBorder x j` covers `x` iff `iterBorder x j` covers `iterBorder x g` for all `g < j`.
-/
theorem isCover_iterBorder_iff {α : Type*} [DecidableEq α] {x : List α} (j : ℕ) :
    IsCover (iterBorder x j) x ↔ ∀ g < j, IsCover (iterBorder x j) (iterBorder x g) := by
  have hmono : ∀ a b, a ≤ b → (iterBorder x b).length ≤ (iterBorder x a).length := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      refine le_trans ?_ ih
      rw [iterBorder_succ, length_longestBorder]
      exact (maxBorderLen_le_pred _).trans (Nat.sub_le _ _)
  have hbor_of_pos : ∀ g, g = 0 ∨ (iterBorder x g).length = 0 ∨
      IsProperBorderLen x (iterBorder x g).length := by
    intro g
    induction g with
    | zero => exact Or.inl rfl
    | succ g ih =>
      rcases ih with rfl | h0 | hpb
      · by_cases hx0 : x.length = 0
        · right; left; rw [iterBorder_succ, iterBorder_zero, length_longestBorder,
            List.eq_nil_of_length_eq_zero hx0]; rfl
        · right; right
          rw [iterBorder_succ, iterBorder_zero, length_longestBorder]
          exact isProperBorderLen_maxBorderLen (Nat.pos_of_ne_zero hx0)
      · right; left
        rw [iterBorder_succ, length_longestBorder, List.eq_nil_of_length_eq_zero h0]; rfl
      · by_cases hlen0 : (iterBorder x g).length = 0
        · right; left
          rw [iterBorder_succ, length_longestBorder, List.eq_nil_of_length_eq_zero hlen0]; rfl
        · right; right
          have hstep : IsProperBorderLen (x.take (iterBorder x g).length)
              (iterBorder x (g + 1)).length := by
            rw [iterBorder_succ, length_longestBorder, ← iterBorder_eq_take]
            exact isProperBorderLen_maxBorderLen (Nat.pos_of_ne_zero hlen0)
          exact hstep.trans hpb
  cases j with
  | zero =>
    simp only [iterBorder_zero, Nat.not_lt_zero, false_implies, implies_true, iff_true]
    exact isCover_self x
  | succ j =>
    constructor
    · intro hcov g hg
      have hlen_le : (iterBorder x (j + 1)).length ≤ (iterBorder x g).length :=
        hmono g (j + 1) (Nat.le_of_lt hg)
      rw [iterBorder_eq_take x g]
      rcases hbor_of_pos g with rfl | h0 | hpb
      · rw [iterBorder_zero]
        exact hcov.of_eq_or_isProperBorderLen (Or.inl rfl) hlen_le
      · rw [h0, List.take_zero]
        have hj0 : (iterBorder x (j + 1)).length = 0 := Nat.le_zero.mp (h0 ▸ hlen_le)
        rw [List.eq_nil_of_length_eq_zero hj0]
        exact isCover_self []
      · exact hcov.of_eq_or_isProperBorderLen (Or.inr hpb) hlen_le
    · intro hall
      simpa only [iterBorder_zero] using hall 0 (Nat.zero_lt_succ j)

/-- Superprimitivity equivalence: `x` is superprimitive iff `shortestCover x = x` (`main.tex:842`).
-/
theorem isSuperprimitive_iff_shortestCover_eq_self {α : Type*} [DecidableEq α] (x : List α) :
    IsSuperprimitive x ↔ shortestCover x = x := by
  have hsc := shortestCover_spec x
  constructor
  · intro hsp
    exact hsp (shortestCover x) hsc.1
  · intro heq w hw
    have hle : x.length ≤ w.length := heq ▸ hsc.2 w hw
    have hlen : w.length = x.length := le_antisymm hw.1 hle
    exact (List.prefix_iff_eq_take.mp hw.prefix_and_suffix.1).trans (hlen ▸ List.take_length)

/-! ## Fine–Wilf Congruence and Periodic Border Reduction (Section 3.2, `main.tex:963-967`) -/

/-- Fine–Wilf congruence justifying the periodic border adjustment formula (`main.tex:965`):
if `n ≤ x.length`, `x.take n` is a border of `x` (or `n = x.length`), and
`ℓ = maxBorderLen (x.take n)` satisfies `x.length < 2 * ℓ` (i.e. `ℓ > |x| / 2`), then
`x.length % (n - ℓ) = n % (n - ℓ)`. -/
theorem mod_sub_eq_of_border_periodic {α : Type*} [DecidableEq α] {x : List α} {n : ℕ}
    (hn : n ≤ x.length) (hbor : n = x.length ∨ IsProperBorderLen x n)
    (hper_len : x.length < 2 * maxBorderLen (x.take n)) :
    x.length % (n - maxBorderLen (x.take n)) = n % (n - maxBorderLen (x.take n)) := by
  rcases hbor with rfl | hpb
  · rfl
  · have htake_len : (x.take n).length = n := List.length_take_of_le hn
    set ℓ := maxBorderLen (x.take n)
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn0' : n = 0 := by omega
      have hℓ0 : ℓ = 0 := by
        change maxBorderLen (x.take n) = 0
        rw [hn0', List.take_zero]; rfl
      omega
    set p := x.length - n
    set q := n - ℓ
    have hℓ_lt : ℓ < n := by
      have := maxBorderLen_lt_length (w := x.take n) (by rw [htake_len]; omega)
      rwa [htake_len] at this
    have hp_pos : 0 < p := by have := hpb.1; omega
    have hq_pos : 0 < q := by omega
    have hper_x : x.HasPeriod p :=
      isPeriod_iff_hasPeriod.mp (isProperBorderLen_iff_isPeriod.mp hpb).2
    have hper_p : (x.take n).HasPeriod p := hper_x.infix (List.take_prefix n x).isInfix
    have hq_eq : q = minPeriod (x.take n) := by
      change n - maxBorderLen (x.take n) = (x.take n).length - maxBorderLen (x.take n)
      rw [htake_len]
    have hper_q : (x.take n).HasPeriod q := by
      rw [hq_eq]
      exact isPeriod_iff_hasPeriod.mp (isPeriod_minPeriod (by rw [htake_len]; omega))
    have hfw_len : p + q - p.gcd q ≤ (x.take n).length := by
      rw [htake_len]
      omega
    have hper_gcd : IsPeriod (x.take n) (p.gcd q) :=
      isPeriod_iff_hasPeriod.mpr (hper_p.gcd hper_q hfw_len)
    have hgcd_pos : 0 < p.gcd q := Nat.gcd_pos_of_pos_right p hq_pos
    have hq_le_gcd : q ≤ p.gcd q := by
      have h1 : minPeriod (x.take n) ≤ p.gcd q := minPeriod_le_of_isPeriod hgcd_pos hper_gcd
      rwa [← hq_eq] at h1
    have hgcd_eq : p.gcd q = q := le_antisymm (Nat.gcd_le_right p hq_pos) hq_le_gcd
    have hdvd : q ∣ p := hgcd_eq ▸ Nat.gcd_dvd_left p q
    have hxm : x.length = n + p := by omega
    rw [hxm, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]

/-- Periodic border reduction theorem (`main.tex:963-967`): for a non-empty string `y` with
`ℓ = maxBorderLen y` satisfying `y.length < 2 * ℓ` (i.e. `ℓ > |y| / 2`), letting
`ℓ' = (y.length - ℓ) + y.length % (y.length - ℓ)`:
1. `0 < ℓ'`, `ℓ' ≤ ℓ`, and `ℓ' < y.length`,
2. `IsProperBorderLen y ℓ'`,
3. `IsCover (y.take ℓ') y`,
4. `shortestCover y = shortestCover (y.take ℓ')`. -/
theorem periodic_border_reduction {α : Type*} [DecidableEq α] {y : List α}
    (hy_per : y.length < 2 * maxBorderLen y) :
    let ℓ := maxBorderLen y
    let ℓ' := (y.length - ℓ) + y.length % (y.length - ℓ)
    0 < ℓ' ∧ ℓ' ≤ ℓ ∧ ℓ' < y.length ∧
      IsProperBorderLen y ℓ' ∧
      IsCover (y.take ℓ') y ∧
      shortestCover y = shortestCover (y.take ℓ') := by
  set ℓ := maxBorderLen y
  have hy_pos : 0 < y.length := by
    have hle : ℓ ≤ y.length - 1 := maxBorderLen_le_pred y
    omega
  have hℓ_lt : ℓ < y.length := maxBorderLen_lt_length hy_pos
  set p := y.length - ℓ
  have hp_pos : 0 < p := by omega
  have h2p_lt : 2 * p < y.length := by omega
  set q := y.length / p
  set r := y.length % p
  have hdiv : p * q + r = y.length := Nat.div_add_mod y.length p
  have hr_lt : r < p := Nat.mod_lt y.length hp_pos
  have hq_ge2 : 2 ≤ q := by
    by_contra hlt
    have hq1 : q ≤ 1 := by omega
    have hmul : p * q ≤ p * 1 := Nat.mul_le_mul_left p hq1
    rw [Nat.mul_one] at hmul
    omega
  set ℓ' := p + r
  have hℓ'_pos : 0 < ℓ' := by omega
  have hℓ'_le : ℓ' ≤ ℓ := by
    have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq_ge2
    have hcomm : p * 2 = 2 * p := Nat.mul_comm p 2
    omega
  have hℓ'_lt : ℓ' < y.length := Nat.lt_of_le_of_lt hℓ'_le hℓ_lt
  have hper_p : y.HasPeriod p := by
    have hp_eq : p = minPeriod y := rfl
    rw [hp_eq]
    exact isPeriod_iff_hasPeriod.mp (isPeriod_minPeriod hy_pos)
  have hmod_y : ∀ i < y.length, y[i]? = y[i % p]? :=
    List.hasPeriod_iff_forall_getElem?_mod.mp hper_p
  -- Show `IsProperBorderLen y ℓ'` via periodicity with period `y.length - ℓ' = p * (q - 1)`.
  have hpb_ℓ' : IsProperBorderLen y ℓ' := by
    refine isProperBorderLen_iff_isPeriod.mpr ⟨hℓ'_lt, isPeriod_iff_hasPeriod.mpr ?_⟩
    rw [List.hasPeriod_iff_getElem?]
    intro i hi
    have hsub_eq : y.length - ℓ' = p * (q - 1) := by
      have : p * (q - 1) + p = p * q := by
        have := Nat.mul_sub_left_distrib p q 1
        omega
      omega
    have h1 : i < y.length := by omega
    have h2 : i + (y.length - ℓ') < y.length := by omega
    rw [hmod_y i h1, hmod_y (i + (y.length - ℓ')) h2, hsub_eq, Nat.add_mul_mod_self_left]
  -- Show `IsCover (y.take ℓ') y` using shifts `s * p` for `0 ≤ s ≤ q - 1`.
  have hcov_ℓ' : IsCover (y.take ℓ') y := by
    have htake_len : (y.take ℓ').length = ℓ' := List.length_take_of_le hℓ'_lt.le
    refine ⟨by rw [htake_len]; exact hℓ'_lt.le, fun j hj => ?_⟩
    set s := min (j / p) (q - 1)
    have hs_le_q : s ≤ q - 1 := Nat.min_le_right _ _
    have hs_le_j : s ≤ j / p := Nat.min_le_left _ _
    have hsp_add : s * p + ℓ' ≤ y.length := by
      have h1 : (s + 1) * p ≤ q * p := Nat.mul_le_mul_right p (by omega)
      have h2 : q * p = p * q := Nat.mul_comm q p
      have h3 : (s + 1) * p = s * p + p := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hsp_le_j : s * p ≤ j := by
      calc s * p ≤ (j / p) * p := Nat.mul_le_mul_right p hs_le_j
        _ = p * (j / p) := Nat.mul_comm _ _
        _ ≤ j := Nat.mul_div_le j p
    have hj_lt_end : j < s * p + ℓ' := by
      by_cases hcase : j / p ≤ q - 1
      · have hs_eq : s = j / p := Nat.min_eq_left hcase
        rw [hs_eq]
        have hdm := Nat.div_add_mod j p
        have hjm := Nat.mod_lt j hp_pos
        have hcomm : (j / p) * p = p * (j / p) := Nat.mul_comm _ _
        omega
      · have hs_eq : s = q - 1 := Nat.min_eq_right (by omega)
        rw [hs_eq]
        have hp_le_qp : p ≤ q * p := by
          have := Nat.mul_le_mul_right p (show 1 ≤ q by omega)
          simpa only [Nat.one_mul] using this
        have h1 : (q - 1) * p + p = q * p := by
          rw [Nat.sub_mul, Nat.one_mul]
          omega
        have h2 : q * p = p * q := Nat.mul_comm q p
        omega
    refine ⟨s * p, by rw [htake_len]; exact hsp_add, ?_, hsp_le_j,
      by rw [htake_len]; exact hj_lt_end⟩
    rw [List.prefix_iff_getElem?]
    intro t ht
    rw [htake_len] at ht
    have hty : t < y.length := Nat.lt_trans ht hℓ'_lt
    have hspt : s * p + t < y.length := by omega
    rw [List.getElem_take, List.getElem?_drop, ← List.getElem?_eq_getElem hty, hmod_y t hty,
      hmod_y (s * p + t) hspt, Nat.mul_add_mod_self_right]
  -- Show `shortestCover y = shortestCover (y.take ℓ')`.
  have hsc_eq : shortestCover y = shortestCover (y.take ℓ') := by
    have hsc_y := shortestCover_spec y
    have hsc_le : (shortestCover y).length ≤ ℓ' := by
      have := hsc_y.2 (y.take ℓ') hcov_ℓ'
      rwa [List.length_take_of_le hℓ'_lt.le] at this
    have hcov_sub : IsCover (shortestCover y) (y.take ℓ') :=
      hsc_y.1.of_eq_or_isProperBorderLen (Or.inr hpb_ℓ') hsc_le
    have hsc_sub : IsShortestCover (shortestCover y) (y.take ℓ') :=
      ⟨hcov_sub, fun u hu => hsc_y.2 u (hu.trans hcov_ℓ')⟩
    exact isShortestCover_unique hsc_sub (shortestCover_spec (y.take ℓ'))
  exact ⟨hℓ'_pos, hℓ'_le, hℓ'_lt, hpb_ℓ', hcov_ℓ', hsc_eq⟩

/-! ## Prefix-`CDS` Invariant and `bordersCDS` Algorithm (Figure 5, `main.tex:1232-1273`) -/

/-- Border invariance of `trailingNonPivot`: if `x[0] = a` and `b` is a non-empty proper border
length of `x`, then `x.take b` has the exact same trailing non-`a` suffix length as `x`. -/
theorem trailingNonPivot_take_of_isProperBorderLen {α : Type*} [DecidableEq α] {a : α}
    {x : List α} {b : ℕ} (hx : 0 < x.length) (h0 : x[0]'hx = a) (hb0 : 0 < b)
    (hb : IsProperBorderLen x b) :
    trailingNonPivot a (x.take b) = trailingNonPivot a x := by
  have hb_lt : b < x.length := hb.1
  have htake_len : (x.take b).length = b := List.length_take_of_le hb_lt.le
  have hx0_b : (x.take b)[0]'(by rw [htake_len]; omega) = a := by
    rw [List.getElem_take]; exact h0
  have hne_x : 0 < (posSampleChar a x).length := (posSampleChar_head_zero hx h0).1
  have hne_b : 0 < (posSampleChar a (x.take b)).length :=
    (posSampleChar_head_zero (by rw [htake_len]; omega) hx0_b).1
  rw [trailingNonPivot_eq_sub_last hne_b, trailingNonPivot_eq_sub_last hne_x, htake_len]
  set lx := (posSampleChar a x)[(posSampleChar a x).length - 1]'(by omega)
  set lb := (posSampleChar a (x.take b))[(posSampleChar a (x.take b)).length - 1]'(by omega)
  have hlx_lt : lx < x.length := posSampleChar_getElem_lt _
  have hlb_lt : lb < b := by
    have h := posSampleChar_getElem_lt (a := a) (x := x.take b)
      (i := (posSampleChar a (x.take b)).length - 1) (by omega)
    simpa only [htake_len] using h
  have hsuf_eq : x.take b = x.drop (x.length - b) := (isProperBorderLen_iff_take_eq_drop.mp hb).2
  -- Show `x[x.length - b + lb] = a`, hence `x.length - b + lb ≤ lx`.
  have h1 : x.length - b + lb ≤ lx := by
    have hget : x[x.length - b + lb]'(by omega) = a := by
      have hxb : (x.take b)[lb]'(by rw [htake_len]; exact hlb_lt) = a :=
        getElem_posSampleChar_eq (a := a) (x := x.take b)
          (i := (posSampleChar a (x.take b)).length - 1) (by omega)
      have hdrop : (x.drop (x.length - b))[lb]'(by rw [List.length_drop]; omega) =
          x[x.length - b + lb]'(by omega) := List.getElem_drop
      have hsame : (x.take b)[lb]'(by rw [htake_len]; exact hlb_lt) =
          (x.drop (x.length - b))[lb]'(by rw [List.length_drop]; omega) := by
        simp only [hsuf_eq]
      rw [← hdrop, ← hsame, hxb]
    have hmem : x.length - b + lb ∈ posSampleChar a x :=
      mem_posSampleChar_iff.mpr ⟨by omega, hget⟩
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem
    have hmono := posSampleChar_mono (Nat.le_sub_one_of_lt hr)
      (by omega : (posSampleChar a x).length - 1 < (posSampleChar a x).length)
    omega
  -- Show `x.length - b ≤ lx` (already from `h1`) and `(x.take b)[lx - (x.length - b)] = a`.
  have h2 : lx - (x.length - b) ≤ lb := by
    have hidx_b : lx - (x.length - b) < (x.take b).length := by rw [htake_len]; omega
    have hget_b : (x.take b)[lx - (x.length - b)]'hidx_b = a := by
      have hdrop_eq : (x.drop (x.length - b))[lx - (x.length - b)]'(by
          rw [List.length_drop]; omega) = x[lx]'hlx_lt := by
        rw [List.getElem_drop]
        congr 1; omega
      have hxa : x[lx]'hlx_lt = a := getElem_posSampleChar_eq _
      rw [← hxa, ← hdrop_eq]
      simp only [hsuf_eq]
    have hmem_b : lx - (x.length - b) ∈ posSampleChar a (x.take b) :=
      mem_posSampleChar_iff.mpr ⟨hidx_b, hget_b⟩
    obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem_b
    have hmono := posSampleChar_mono (Nat.le_sub_one_of_lt hr)
      (by omega : (posSampleChar a (x.take b)).length - 1 < (posSampleChar a (x.take b)).length)
    omega
  omega

/-- Prefix-`CDS` lemma: for any `b ≤ x.length`, `posSampleChar a (x.take b)` is a prefix of
`posSampleChar a x`, and `cdsChar a (x.take b)` is the prefix of `cdsChar a x` of length
`(posSampleChar a (x.take b)).length - 1`. -/
theorem posSampleChar_take_eq_take {α : Type*} [DecidableEq α] (a : α) (x : List α) {b : ℕ}
    (hb : b ≤ x.length) :
    posSampleChar a (x.take b) = (posSampleChar a x).take (posSampleChar a (x.take b)).length ∧
      (posSampleChar a (x.take b)).length ≤ (posSampleChar a x).length ∧
      cdsChar a (x.take b) = (cdsChar a x).take (cdsChar a (x.take b)).length := by
  have hfilt : posSampleChar a (x.take b) =
      (posSampleChar a x).filter (fun p => decide (p < b)) :=
    posSample_take (fun c => decide (c = a)) x hb
  have hlen_le : (posSampleChar a (x.take b)).length ≤ (posSampleChar a x).length := by
    rw [hfilt]; exact List.length_filter_le _ _
  -- Since `posSampleChar a x` is strictly increasing, filtering by `(< b)` produces a prefix.
  have hps_pref : posSampleChar a (x.take b) =
      (posSampleChar a x).take (posSampleChar a (x.take b)).length := by
    refine List.ext_getElem (by rw [List.length_take, Nat.min_eq_left hlen_le]) fun i h1 h2 => ?_
    rw [List.getElem_take]
    -- Show by strong induction on `i` that `(posSampleChar a (x.take b))[i]` equals
    -- `(posSampleChar a x)[i]`.
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hmem_b : (posSampleChar a (x.take b))[i]'h1 ∈ posSampleChar a x := by
        have hm : (posSampleChar a (x.take b))[i]'h1 ∈ posSampleChar a (x.take b) :=
          List.getElem_mem h1
        have hm' : (posSampleChar a (x.take b))[i]'h1 ∈
            (posSampleChar a x).filter (fun p => decide (p < b)) := hfilt ▸ hm
        exact (List.mem_filter.mp hm').1
      obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem_b
      have hi_le_r : i ≤ r := by
        cases i with
        | zero => exact Nat.zero_le r
        | succ i' =>
          have hlt := posSampleChar_strictMono (Nat.lt_add_one i') h1
          have hprev := ih i' (Nat.lt_add_one i') (by omega) (by omega)
          by_contra hgt
          have hmono := posSampleChar_mono (by omega : r ≤ i')
            (by omega : i' < (posSampleChar a x).length)
          omega
      have hr_le_i : r ≤ i := by
        by_contra hgt
        have hi_lt_x : i < (posSampleChar a x).length := by omega
        have hlt_r := posSampleChar_strictMono (by omega : i < r) hr
        have hlt_b : (posSampleChar a x)[i]'hi_lt_x < b := by
          have hm : (posSampleChar a (x.take b))[i]'h1 ∈ posSampleChar a (x.take b) :=
            List.getElem_mem h1
          have hm' : (posSampleChar a (x.take b))[i]'h1 ∈
              (posSampleChar a x).filter (fun p => decide (p < b)) := hfilt ▸ hm
          have := of_decide_eq_true (List.mem_filter.mp hm').2
          omega
        have hmem_i : (posSampleChar a x)[i]'hi_lt_x ∈ posSampleChar a (x.take b) := by
          rw [hfilt, List.mem_filter, decide_eq_true_eq]
          exact ⟨List.getElem_mem hi_lt_x, hlt_b⟩
        obtain ⟨s, hs, hseq⟩ := List.getElem_of_mem hmem_i
        have hsi : s < i := by
          by_contra hge
          have hmono := posSampleChar_mono (by omega : i ≤ s) hs
          omega
        have hprev := ih s hsi hs (by omega)
        have hst := posSampleChar_strictMono hsi hi_lt_x
        omega
      obtain rfl : r = i := le_antisymm hr_le_i hi_le_r
      exact hreq.symm
  have hcds_le : (cdsChar a (x.take b)).length ≤ (cdsChar a x).length := by
    rw [length_cdsChar, length_cdsChar]; omega
  have hcds_eq : cdsChar a (x.take b) = (cdsChar a x).take (cdsChar a (x.take b)).length := by
    refine List.ext_getElem (by rw [List.length_take, Nat.min_eq_left hcds_le]) fun i h1 h2 => ?_
    rw [List.getElem_take, getElem_cdsChar h1, getElem_cdsChar (by omega)]
    have hidx1 : (posSampleChar a (x.take b))[i + 1]'(by rw [length_cdsChar] at h1; omega) =
        (posSampleChar a x)[i + 1]'(by rw [length_cdsChar] at h1; omega) := by
      have := congrArg (fun l => l[i + 1]?) hps_pref
      rw [List.getElem?_take_of_lt (by rw [length_cdsChar] at h1; omega),
        List.getElem?_eq_getElem (by rw [length_cdsChar] at h1; omega),
        List.getElem?_eq_getElem (by rw [length_cdsChar] at h1; omega)] at this
      exact Option.some.inj this
    have hidx0 : (posSampleChar a (x.take b))[i]'(by rw [length_cdsChar] at h1; omega) =
        (posSampleChar a x)[i]'(by rw [length_cdsChar] at h1; omega) := by
      have := congrArg (fun l => l[i]?) hps_pref
      rw [List.getElem?_take_of_lt (by rw [length_cdsChar] at h1; omega),
        List.getElem?_eq_getElem (by rw [length_cdsChar] at h1; omega),
        List.getElem?_eq_getElem (by rw [length_cdsChar] at h1; omega)] at this
      exact Option.some.inj this
    rw [hidx1, hidx0]
  exact ⟨hps_pref, hlen_le, hcds_eq⟩

/-- Decrements the `CDS` prefix length `cur` while `cumsum[cur - 1] ≥ b`
(Figure 5, `main.tex:1257-1260`). -/
@[expose] def shrinkMbar (cumsum : List ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if cumsum.getD j 0 < b then j + 1 else shrinkMbar cumsum b j

/-- Specification of `shrinkMbar`: if `x[0] = a`, `0 < b ≤ x.length`, and
`(cdsChar a (x.take b)).length ≤ start ≤ (cdsChar a x).length`, then
`shrinkMbar (prefixSums (cdsChar a x)) b start = (cdsChar a (x.take b)).length`. -/
theorem shrinkMbar_spec {α : Type*} [DecidableEq α] {a : α} {x : List α} {b start : ℕ}
    (hx : 0 < x.length) (h0 : x[0]'hx = a) (hb0 : 0 < b) (hb : b ≤ x.length)
    (hlo : (cdsChar a (x.take b)).length ≤ start) (hhi : start ≤ (cdsChar a x).length) :
    shrinkMbar (prefixSums (cdsChar a x)) b start = (cdsChar a (x.take b)).length := by
  have htake_len : (x.take b).length = b := List.length_take_of_le hb
  have hx0_b : (x.take b)[0]'(by rw [htake_len]; omega) = a := by rw [List.getElem_take]; exact h0
  have hne_b : 0 < (posSampleChar a (x.take b)).length :=
    (posSampleChar_head_zero (by rw [htake_len]; omega) hx0_b).1
  have hpref := posSampleChar_take_eq_take a x hb
  have hlen_cb := length_cdsChar a (x.take b)
  have hlen_cx := length_cdsChar a x
  -- Characterize `cumsum[j] < b ↔ j < (cdsChar a (x.take b)).length`.
  have hlt_iff : ∀ j (hj : j < (cdsChar a x).length),
      (prefixSums (cdsChar a x)).getD j 0 < b ↔ j < (cdsChar a (x.take b)).length := by
    intro j hj
    have hj_cs : j < (prefixSums (cdsChar a x)).length := by rw [length_prefixSums]; exact hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_cs, Option.getD_some,
      getElem_prefixSums_cdsChar hx h0 hj_cs]
    constructor
    · intro hlt_b
      have hmem_b : (posSampleChar a x)[j + 1]'(by omega) ∈ posSampleChar a (x.take b) := by
        change _ ∈ posSample (fun c => decide (c = a)) (x.take b)
        rw [posSample_take (fun c => decide (c = a)) x hb, List.mem_filter, decide_eq_true_eq]
        have hj1_lt : j + 1 < (posSampleChar a x).length := by omega
        exact ⟨List.getElem_mem hj1_lt, hlt_b⟩
      obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem_b
      have hidx_r : (posSampleChar a (x.take b))[r]'hr = (posSampleChar a x)[r]'(by omega) := by
        have := congrArg (fun l => l[r]?) hpref.1
        rw [List.getElem?_take_of_lt hr, List.getElem?_eq_getElem hr,
          List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      have hr_lt_x : r < (posSampleChar a x).length := Nat.lt_of_lt_of_le hr hpref.2.1
      have hj1_lt_x : j + 1 < (posSampleChar a x).length := by omega
      have hr_eq : r = j + 1 := posSample_getElem_inj hr_lt_x hj1_lt_x (hidx_r.symm.trans hreq)
      omega
    · intro hj_cb
      have hj1 : j + 1 < (posSampleChar a (x.take b)).length := by omega
      have hidx : (posSampleChar a (x.take b))[j + 1]'hj1 =
          (posSampleChar a x)[j + 1]'(by omega) := by
        have := congrArg (fun l => l[j + 1]?) hpref.1
        rw [List.getElem?_take_of_lt hj1, List.getElem?_eq_getElem hj1,
          List.getElem?_eq_getElem (by omega)] at this
        exact Option.some.inj this
      rw [← hidx]
      simpa only [htake_len] using posSampleChar_getElem_lt hj1
  induction start with
  | zero =>
    simp only [shrinkMbar]
    omega
  | succ j ih =>
    simp only [shrinkMbar]
    have hj_lt : j < (cdsChar a x).length := by omega
    by_cases hcond : (prefixSums (cdsChar a x)).getD j 0 < b
    · simp only [hcond, ↓reduceIte]
      have := (hlt_iff j hj_lt).mp hcond
      omega
    · simp only [hcond, ↓reduceIte]
      have hge : (cdsChar a (x.take b)).length ≤ j := by
        by_contra hlt
        exact hcond ((hlt_iff j hj_lt).mpr (by omega))
      exact ih hge (by omega)

/-- Core recursive loop for `bordersCDS` (corrected Figure 5, `main.tex:1239-1267`):
starting from prefix length `m` and `CDS` prefix length `mbar`, computes the longest border `b0`
via `borderCDSLoop true`, applies the periodic border reduction `b ← (m - b0) + m % (m - b0)` when
`m < 2 * b0`, updates `mbar` via `shrinkMbar`, and recurses on `m ← b`. -/
@[expose] def bordersCDSLoop {α : Type*} [DecidableEq α] (x : List α) (xbar : List ℕ) (k : ℕ)
    (cumsum : List ℕ) (bor : Array ℕ) (m mbar : ℕ) : List ℕ :=
  let res := borderCDSLoop true x m xbar mbar k cumsum bor mbar
  let b0 := res.1
  if hb : 0 < b0 ∧ b0 < m then
    let b := if m < 2 * b0 then (m - b0) + m % (m - b0) else b0
    let start := min (res.2.toNat + 1) mbar
    let mbar' := shrinkMbar cumsum b start
    b :: bordersCDSLoop x xbar k cumsum bor b mbar'
  else
    []
termination_by m
decreasing_by
  split_ifs with hper
  · have hb_lt : (borderCDSLoop true x m xbar mbar k cumsum bor mbar).1 < m := hb.2
    have hrm :
        m % (m - (borderCDSLoop true x m xbar mbar k cumsum bor mbar).1) <
          m - (borderCDSLoop true x m xbar mbar k cumsum bor mbar).1 :=
      Nat.mod_lt m (by omega)
    omega
  · exact hb.2

/-- Computes the strictly decreasing list of non-empty non-periodic border lengths of `x` using its
`CDS` representation (corrected Figure 5, `main.tex:1237-1273`). -/
@[expose] def bordersCDS {α : Type*} [DecidableEq α] (x : List α) : List ℕ :=
  match x with
  | [] => []
  | a :: _ =>
    let xbar := cdsChar a x
    let mbar := xbar.length
    let k := trailingNonPivot a x
    let cumsum := prefixSums xbar
    let bor := computePrefix xbar.toArray
    bordersCDSLoop x xbar k cumsum bor x.length mbar

/-- Helper bounding `(cdsChar a (x.take b)).length ≤ i + 1` where `(b0, i)` was returned by
`borderCDSLoop true` on `x.take m` and `b ≤ b0`. -/
private theorem cdsChar_take_length_le_of_borderCDS {α : Type*} [DecidableEq α] {a : α}
    {x : List α} {m b0 b i : ℕ}
    (hm : m ≤ x.length) (hm_pos : 0 < m) (h0 : x[0]'(by omega) = a)
    (hb0_pos : 0 < b0) (hb0_pb : IsProperBorderLen (x.take m) b0)
    (hb_le : b ≤ b0)
    (hi_lt : i < (cdsChar a (x.take m)).length)
    (hi_pb : IsProperBorderLen (cdsChar a (x.take m)) i)
    (hb0_eq : b0 = m - (posSampleChar a (x.take m))[(cdsChar a (x.take m)).length - i]'(by
      have hlen := length_cdsChar a (x.take m); omega)) :
    (cdsChar a (x.take b)).length ≤ i + 1 := by
  have htake_m_len : (x.take m).length = m := List.length_take_of_le hm
  have hx0_m : (x.take m)[0]'(by rw [htake_m_len]; omega) = a := by rw [List.getElem_take]; exact h0
  have hlen_m := length_cdsChar a (x.take m)
  have hne_m : 0 < (posSampleChar a (x.take m)).length :=
    (posSampleChar_head_zero (by rw [htake_m_len]; omega) hx0_m).1
  set q := (cdsChar a (x.take m)).length - i
  have hq_def : q = (cdsChar a (x.take m)).length - i := rfl
  have hq1 : 1 ≤ q := by omega
  have hqlen : q ≤ (cdsChar a (x.take m)).length := by omega
  have hper_cds : IsPeriod (cdsChar a (x.take m)) q := (isProperBorderLen_iff_isPeriod.mp hi_pb).2
  have hdif : (posSampleChar a (x.take m))[i + q]'(by omega) -
      (posSampleChar a (x.take m))[i]'(by omega) =
      (posSampleChar a (x.take m))[q]'(by omega) -
      (posSampleChar a (x.take m))[0]'hne_m :=
    posSample_shift_of_isPeriod_cds (P := fun c => decide (c = a)) (x := x.take m)
      hper_cds hq1 hqlen (by omega : i ≤ (cdsChar a (x.take m)).length - q)
  have hzero := (posSampleChar_head_zero (by rw [htake_m_len]; omega) hx0_m).2 hne_m
  have hiq : (posSampleChar a (x.take m))[i + q]'(by omega) =
      (posSampleChar a (x.take m))[(posSampleChar a (x.take m)).length - 1]'(by omega) := by
    congr 1; omega
  have hmono_iq := posSampleChar_mono (by omega : i ≤ i + q)
    (by omega : i + q < (posSampleChar a (x.take m)).length)
  have hlast_lt : (posSampleChar a (x.take m))[(posSampleChar a (x.take m)).length - 1]'(by omega) <
      m := by
    simpa only [htake_m_len] using posSampleChar_getElem_lt (a := a) (x := x.take m)
      (i := (posSampleChar a (x.take m)).length - 1) (by omega)
  have hb0_eq_q : b0 = m - (posSampleChar a (x.take m))[q]'(by omega) := hb0_eq
  have hdi_lt : (posSampleChar a (x.take m))[i]'(by omega) < b0 := by
    omega
  have hdi1_ge : b0 ≤ (posSampleChar a (x.take m))[i + 1]'(by omega) := by
    by_contra hlt
    have hper_xm : IsPeriod (x.take m) (m - b0) := by
      have h1 := (isProperBorderLen_iff_isPeriod.mp hb0_pb).2
      simpa only [htake_m_len] using h1
    have hlt_m : (posSampleChar a (x.take m))[i + 1]'(by omega) + (m - b0) < (x.take m).length := by
      rw [htake_m_len]; omega
    have hxa : (x.take m)[(posSampleChar a (x.take m))[i + 1]'(by omega) + (m - b0)]'hlt_m = a := by
      have := hper_xm ((posSampleChar a (x.take m))[i + 1]'(by omega)) hlt_m
      rw [← this]
      exact getElem_posSampleChar_eq _
    have hgt_last :
        (posSampleChar a (x.take m))[(posSampleChar a (x.take m)).length - 1]'(by omega) <
        (posSampleChar a (x.take m))[i + 1]'(by omega) + (m - b0) := by
      have hst := posSampleChar_strictMono (Nat.lt_add_one i)
        (by omega : i + 1 < (posSampleChar a (x.take m)).length)
      have hq_lt_m : (posSampleChar a (x.take m))[q]'(by omega) < m := by
        simpa only [htake_m_len] using posSampleChar_getElem_lt (a := a) (x := x.take m)
          (i := q) (by omega)
      omega
    exact getElem_ne_of_gt_last_posSampleChar hne_m hlt_m hgt_last hxa
  -- Since `x.take b = (x.take m).take b`, every entry of `posSampleChar a (x.take b)` is `< b`.
  have htake_eq : x.take b = (x.take m).take b := by
    rw [List.take_take, Nat.min_eq_left (by have := hb0_pb.1; rw [htake_m_len] at this; omega)]
  have hpref_bm := posSampleChar_take_eq_take a (x.take m)
    (by rw [htake_m_len]; have := hb0_pb.1; rw [htake_m_len] at this; omega : b ≤ (x.take m).length)
  have hlen_cb := length_cdsChar a (x.take b)
  by_contra hgt
  have hi1_lt_b : i + 1 < (posSampleChar a (x.take b)).length := by omega
  have hidx_eq : (posSampleChar a (x.take b))[i + 1]'hi1_lt_b =
      (posSampleChar a (x.take m))[i + 1]'(by omega) := by
    have hpref' : posSampleChar a (x.take b) =
        (posSampleChar a (x.take m)).take (posSampleChar a (x.take b)).length := by
      simpa only [← htake_eq] using hpref_bm.1
    have := congrArg (fun l => l[i + 1]?) hpref'
    rw [List.getElem?_take_of_lt hi1_lt_b, List.getElem?_eq_getElem hi1_lt_b,
      List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hlt_b : (posSampleChar a (x.take b))[i + 1]'hi1_lt_b < b := by
    have hlen_b : (x.take b).length = b := by
      have := hb0_pb.1; rw [htake_m_len] at this
      exact List.length_take_of_le (by omega)
    simpa only [hlen_b] using posSampleChar_getElem_lt hi1_lt_b
  omega

/-- Specification of `bordersCDSLoop`: for any valid prefix `(m, mbar)` of `x`
(`0 < m ≤ x.length`, `m = x.length ∨ IsProperBorderLen x m`,
`mbar = (cdsChar a (x.take m)).length`), `bordersCDSLoop` returns a strictly decreasing list `L`
such that:
1. Every `b ∈ L` satisfies `0 < b ∧ b < m ∧ IsProperBorderLen (x.take m) b`,
2. `L.Pairwise (· > ·)`,
3. `(shortestCover (x.take m)).length ∈ m :: L`. -/
theorem bordersCDSLoop_spec {α : Type*} [DecidableEq α] {a : α} {x : List α}
    (hx : 0 < x.length) (h0 : x[0]'hx = a) :
    let xbar := cdsChar a x
    let k := trailingNonPivot a x
    let cumsum := prefixSums xbar
    let bor := computePrefix xbar.toArray
    ∀ m, m ≤ x.length → 0 < m → (m = x.length ∨ IsProperBorderLen x m) →
      let mbar := (cdsChar a (x.take m)).length
      let L := bordersCDSLoop x xbar k cumsum bor m mbar
      (∀ b ∈ L, 0 < b ∧ b < m ∧ IsProperBorderLen (x.take m) b) ∧
      L.Pairwise (· > ·) ∧
      (shortestCover (x.take m)).length ∈ m :: L := by
  intro xbar k cumsum bor m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hm_pos hbor_m
    have htake_len : (x.take m).length = m := List.length_take_of_le hm
    have hpref_m := posSampleChar_take_eq_take a x hm
    set mbar := (cdsChar a (x.take m)).length
    have hmbar_le : mbar ≤ xbar.length := by
      have := hpref_m.2.1
      have h1 := length_cdsChar a (x.take m)
      have h2 := length_cdsChar a x
      have hxbar_len : xbar.length = (cdsChar a x).length := rfl
      omega
    have hxbar_eq : xbar.take mbar = cdsChar a (x.take m) := hpref_m.2.2.symm
    have hk_eq : trailingNonPivot a (x.take m) = k := by
      rcases hbor_m with rfl | hpb
      · simp only [List.take_length, k]
      · exact trailingNonPivot_take_of_isProperBorderLen hx h0 hm_pos hpb
    have hres_spec := borderCDSLoop_true_eq_maxBorderLen hm hm_pos h0 hmbar_le hxbar_eq
      (cumsum := cumsum) (bor := bor) rfl rfl
    rw [hk_eq] at hres_spec
    set res := borderCDSLoop true x m xbar mbar k cumsum bor mbar
    set b0 := res.1
    have hb0_eq : b0 = maxBorderLen (x.take m) := hres_spec.1
    have hb0_lt : b0 < m := by
      rw [hb0_eq]
      have := maxBorderLen_lt_length (w := x.take m) (by rw [htake_len]; omega)
      rwa [htake_len] at this
    by_cases hb0_zero : b0 = 0
    · -- Borderless prefix: `bordersCDSLoop` returns `[]` and `x.take m` is superprimitive.
      have hcond : ¬ (0 < b0 ∧ b0 < m) := by omega
      have hL : bordersCDSLoop x xbar k cumsum bor m mbar = [] := by
        conv_lhs => unfold bordersCDSLoop
        change (if hb : 0 < b0 ∧ b0 < m then _ else []) = []
        simp only [hcond, ↓reduceDIte]
      dsimp only
      rw [hL]
      refine ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, ?_⟩
      simp only [List.mem_singleton]
      have hsp : IsSuperprimitive (x.take m) := by
        intro w hw
        by_contra hne
        obtain ⟨hbor_w, hw_ne⟩ := hw.isBorder_of_ne hne
        have hle := length_le_longestBorder hbor_w
        rw [length_longestBorder, ← hb0_eq, hb0_zero] at hle
        exact hw_ne (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle))
      rw [(isSuperprimitive_iff_shortestCover_eq_self (x.take m)).mp hsp, htake_len]
    · have hb0_pos : 0 < b0 := Nat.pos_of_ne_zero hb0_zero
      have hb_cond : 0 < b0 ∧ b0 < m := ⟨hb0_pos, hb0_lt⟩
      have hpb_b0 : IsProperBorderLen (x.take m) b0 := by
        rw [hb0_eq]; exact isProperBorderLen_maxBorderLen (by rw [htake_len]; omega)
      obtain ⟨i, hi_lt, hi_eq, hi_pb, hb0_pos_eq⟩ := hres_spec.2.2 hb0_pos
      set b := if m < 2 * b0 then (m - b0) + m % (m - b0) else b0
      have hb_props : 0 < b ∧ b ≤ b0 ∧ b < m ∧ IsProperBorderLen (x.take m) b ∧
          ((shortestCover (x.take m)).length = m ∨
            (shortestCover (x.take m)).length = (shortestCover (x.take b)).length) := by
        dsimp only [b]
        split_ifs with hper
        · have hred := periodic_border_reduction (y := x.take m)
            (by rw [htake_len, ← hb0_eq]; exact hper)
          have htake_b : (x.take m).take ((m - b0) + m % (m - b0)) =
              x.take ((m - b0) + m % (m - b0)) := by
            rw [List.take_take, Nat.min_eq_left (by
              have := hred.2.2.1; rw [htake_len, ← hb0_eq] at this; omega)]
          rw [htake_len, ← hb0_eq] at hred
          refine ⟨hred.1, hred.2.1, hred.2.2.1, hred.2.2.2.1, Or.inr ?_⟩
          have hsc := hred.2.2.2.2.2
          rw [htake_b] at hsc
          exact congrArg List.length hsc
        · refine ⟨hb0_pos, le_rfl, hb0_lt, hpb_b0, ?_⟩
          have hsc := shortestCover_spec (x.take m)
          by_cases hsc_eq : shortestCover (x.take m) = x.take m
          · exact Or.inl (by rw [hsc_eq, htake_len])
          · obtain ⟨hbor_sc, _⟩ := hsc.1.isBorder_of_ne hsc_eq
            have hle_b0 : (shortestCover (x.take m)).length ≤ b0 := by
              have := length_le_longestBorder hbor_sc
              rwa [length_longestBorder, ← hb0_eq] at this
            have hcov_b0 : IsCover (shortestCover (x.take m)) (x.take b0) := by
              have h1 := hsc.1.of_eq_or_isProperBorderLen (Or.inr hpb_b0) hle_b0
              rwa [List.take_take, Nat.min_eq_left hb0_lt.le] at h1
            -- Any shorter cover `u` of `x.take b0` covers the border `shortestCover (x.take m)`
            -- of `x.take b0`, hence covers `x.take m` by transitivity, contradicting minimality.
            have hsc_b0 : IsShortestCover (shortestCover (x.take m)) (x.take b0) := by
              refine ⟨hcov_b0, fun u hu => ?_⟩
              by_contra hult
              have hu_lt : u.length < (shortestCover (x.take m)).length := Nat.lt_of_not_ge hult
              have hsc_border_b0 : (shortestCover (x.take m)).length = b0 ∨
                  IsProperBorderLen (x.take b0) (shortestCover (x.take m)).length := by
                rcases Nat.eq_or_lt_of_le hle_b0 with heq | hlt
                · exact Or.inl heq
                · right
                  have hpb_sc : IsProperBorderLen (x.take m) (shortestCover (x.take m)).length :=
                    (isBorder_iff_isProperBorderLen.mp hbor_sc).1
                  have hto := hpb_sc.to_take hpb_b0 hlt
                  rwa [List.take_take, Nat.min_eq_left hb0_lt.le] at hto
              have htake_sc : (x.take b0).take (shortestCover (x.take m)).length =
                  shortestCover (x.take m) := by
                rw [List.take_take, Nat.min_eq_left hle_b0]
                have hpref_sc : shortestCover (x.take m) <+: x.take m :=
                  hsc.1.prefix_and_suffix.1
                have h1 := List.prefix_iff_eq_take.mp hpref_sc
                rw [List.take_take, Nat.min_eq_left (le_trans hle_b0 hb0_lt.le)] at h1
                exact h1.symm
              have hu_cov_sc : IsCover u (shortestCover (x.take m)) := by
                have h1 := hu.of_eq_or_isProperBorderLen
                  (by
                    rw [List.length_take_of_le (le_trans hb0_lt.le hm)]
                    exact hsc_border_b0)
                  hu_lt.le
                rwa [htake_sc] at h1
              have hu_cov_xm : IsCover u (x.take m) := hu_cov_sc.trans hsc.1
              have := hsc.2 u hu_cov_xm
              omega
            exact Or.inr (congrArg List.length (isShortestCover_unique hsc_b0
              (shortestCover_spec (x.take b0))))
      have hb_bor_x : IsProperBorderLen x b := by
        rcases hbor_m with rfl | hpb_m
        · simpa only [List.take_length] using hb_props.2.2.2.1
        · exact hb_props.2.2.2.1.trans hpb_m
      have hstart_lo : (cdsChar a (x.take b)).length ≤ min (res.2.toNat + 1) mbar := by
        have hle_i1 : (cdsChar a (x.take b)).length ≤ i + 1 :=
          cdsChar_take_length_le_of_borderCDS hm hm_pos h0 hb0_pos hpb_b0
            hb_props.2.1 (by exact hi_lt) hi_pb hb0_pos_eq
        have hle_mbar : (cdsChar a (x.take b)).length ≤ mbar := by
          have htake_bm : x.take b = (x.take m).take b := by
            rw [List.take_take, Nat.min_eq_left hb_props.2.2.1.le]
          have hpref_bm := posSampleChar_take_eq_take a (x.take m) (b := b)
            (by rw [htake_len]; exact hb_props.2.2.1.le)
          have h1 := length_cdsChar a (x.take b)
          have h2 := length_cdsChar a (x.take m)
          have h3 := hpref_bm.2.1
          rw [← htake_bm] at h3
          omega
        have htoNat : res.2.toNat = i := by rw [hi_eq]; rfl
        rw [htoNat]
        exact le_min hle_i1 hle_mbar
      have hmbar'_eq : shrinkMbar cumsum b (min (res.2.toNat + 1) mbar) =
          (cdsChar a (x.take b)).length :=
        shrinkMbar_spec hx h0 hb_props.1 (le_trans hb_props.2.2.1.le hm) hstart_lo
          (le_trans (Nat.min_le_right _ _) hmbar_le)
      have hL_unfold : bordersCDSLoop x xbar k cumsum bor m mbar =
          b :: bordersCDSLoop x xbar k cumsum bor b (cdsChar a (x.take b)).length := by
        conv_lhs => unfold bordersCDSLoop
        change (if hb : 0 < b0 ∧ b0 < m then
            b :: bordersCDSLoop x xbar k cumsum bor b
              (shrinkMbar cumsum b (min (res.2.toNat + 1) mbar))
          else []) = _
        rw [dite_eq_left hb_cond, hmbar'_eq]
      dsimp only
      rw [hL_unfold]
      obtain ⟨hsub_mem, hsub_pw, hsub_sc⟩ :=
        ih b hb_props.2.2.1 (le_trans hb_props.2.2.1.le hm) hb_props.1 (Or.inr hb_bor_x)
      refine ⟨?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨hb_props.1, hb_props.2.2.1, hb_props.2.2.2.1⟩
        · obtain ⟨hc0, hcb, hcpb⟩ := hsub_mem c hc'
          have htake_bm : (x.take m).take b = x.take b := by
            rw [List.take_take, Nat.min_eq_left hb_props.2.2.1.le]
          exact ⟨hc0, Nat.lt_trans hcb hb_props.2.2.1,
            (htake_bm.symm ▸ hcpb).trans hb_props.2.2.2.1⟩
      · exact List.Pairwise.cons (fun c hc => (hsub_mem c hc).2.1) hsub_pw
      · rcases hb_props.2.2.2.2 with hfull | hsub_eq
        · rw [hfull]; exact List.mem_cons_self
        · rw [hsub_eq]; exact List.mem_cons_of_mem m hsub_sc

/-- Specification of `bordersCDS` (corrected Figure 5, `main.tex:1237-1273`):
for every non-empty string `x` over any `[DecidableEq α]`:
1. Every `b ∈ bordersCDS x` is a non-empty proper border length of `x`,
2. `bordersCDS x` is strictly decreasing (`Pairwise (· > ·)`),
3. `(shortestCover x).length ∈ x.length :: bordersCDS x`. -/
theorem bordersCDS_spec {α : Type*} [DecidableEq α] {x : List α} (hx : x ≠ []) :
    (∀ b ∈ bordersCDS x, 0 < b ∧ IsProperBorderLen x b) ∧
    (bordersCDS x).Pairwise (· > ·) ∧
    (shortestCover x).length ∈ x.length :: bordersCDS x := by
  cases x with
  | nil => exact absurd rfl hx
  | cons a tl =>
    have hpos : 0 < (a :: tl).length := by simp
    have hspec := bordersCDSLoop_spec hpos rfl (a :: tl).length le_rfl hpos (Or.inl rfl)
    simp only [List.take_length] at hspec
    change (∀ b ∈ bordersCDS (a :: tl), 0 < b ∧ b < (a :: tl).length ∧
        IsProperBorderLen (a :: tl) b) ∧
      (bordersCDS (a :: tl)).Pairwise (· > ·) ∧
      (shortestCover (a :: tl)).length ∈ (a :: tl).length :: bordersCDS (a :: tl) at hspec
    exact ⟨fun b hb => ⟨(hspec.1 b hb).1, (hspec.1 b hb).2.2⟩, hspec.2.1, hspec.2.2⟩

/-! ## Shortest Cover Computation from `CDS` (Section 5, `main.tex:1275-1287`) -/

/-- Stack scan verifying candidate border lengths in strictly increasing order using KMP
occurrence positions and `isCovering` (Sections 3.2 and 5, `main.tex:961-963, 1284`). -/
@[expose] def shortestCoverScan {α : Type*} [DecidableEq α] (x : List α) (c : ℕ) :
    List ℕ → ℕ
  | [] => c
  | t :: rest =>
    if isCovering (occPositions (x.take c) (x.take t)) c t then
      shortestCoverScan x c rest
    else
      shortestCoverScan x t rest

/-- Computes the shortest cover of `x` from its `CDS` representation (`main.tex:1275-1287`):
extracts non-empty non-periodic border candidates via `bordersCDS`, reverses them into strictly
increasing order, and scans them with `shortestCoverScan`. -/
@[expose] def shortestCoverCDS {α : Type*} [DecidableEq α] (x : List α) : List α :=
  match x with
  | [] => []
  | _ :: _ =>
    match (x.length :: bordersCDS x).reverse with
    | [] => x
    | c :: rest => x.take (shortestCoverScan x c rest)

/-- Core invariant proof for `shortestCoverScan`: if `s = (shortestCover x).length`,
`c ≤ s`, `c = s ∨ s ∈ rest`, `c :: rest` is strictly increasing, and every element of `rest` is
either `x.length` or a proper border length of `x`, then `shortestCoverScan x c rest = s`. -/
private theorem shortestCoverScan_eq {α : Type*} [DecidableEq α] {x : List α}
    {c : ℕ} {rest : List ℕ}
    (hc_le : c ≤ (shortestCover x).length)
    (hmem : c = (shortestCover x).length ∨ (shortestCover x).length ∈ rest)
    (hpw : (c :: rest).Pairwise (· < ·))
    (hbor : ∀ t ∈ rest, t ≤ x.length ∧ (t = x.length ∨ IsProperBorderLen x t)) :
    shortestCoverScan x c rest = (shortestCover x).length := by
  have hsc := shortestCover_spec x
  have hs_le : (shortestCover x).length ≤ x.length := hsc.1.1
  have htake_s : x.take (shortestCover x).length = shortestCover x :=
    (List.prefix_iff_eq_take.mp hsc.1.prefix_and_suffix.1).symm
  induction rest generalizing c with
  | nil =>
    simp only [shortestCoverScan]
    rcases hmem with rfl | hnil
    · rfl
    · exact absurd hnil List.not_mem_nil
  | cons t rest ih =>
    simp only [shortestCoverScan]
    have hpw_cons := List.pairwise_cons.mp hpw
    have hct : c < t := hpw_cons.1 t List.mem_cons_self
    have ht_prop := hbor t List.mem_cons_self
    have htake_c_len : (x.take c).length = c := List.length_take_of_le (by omega)
    have htake_t_len : (x.take t).length = t := List.length_take_of_le ht_prop.1
    have hcov_iff : isCovering (occPositions (x.take c) (x.take t)) c t = true ↔
        IsCover (x.take c) (x.take t) := by
      have h1 := isCovering_occPositions_iff (w := x.take c) (x := x.take t)
      rwa [htake_c_len, htake_t_len] at h1
    have hpw_c_rest : (c :: rest).Pairwise (· < ·) :=
      List.pairwise_cons.mpr ⟨fun u hu => hpw_cons.1 u (List.mem_cons_of_mem t hu),
        (List.pairwise_cons.mp hpw_cons.2).2⟩
    have hbor_rest : ∀ u ∈ rest, u ≤ x.length ∧ (u = x.length ∨ IsProperBorderLen x u) :=
      fun u hu => hbor u (List.mem_cons_of_mem t hu)
    by_cases hcs : c = (shortestCover x).length
    · -- `c = s`: `x.take s = shortestCover x` covers `x`, hence covers every border `x.take t`.
      have hcov_ct : IsCover (x.take c) (x.take t) := by
        rw [hcs, htake_s]
        exact hsc.1.of_eq_or_isProperBorderLen ht_prop.2 (by omega)
      simp only [hcov_iff.mpr hcov_ct, ↓reduceIte]
      exact ih hc_le (Or.inl hcs) hpw_c_rest hbor_rest
    · -- `c < s`: so `s ∈ t :: rest`.
      have hs_in : (shortestCover x).length ∈ t :: rest := hmem.resolve_left hcs
      by_cases hchk : isCovering (occPositions (x.take c) (x.take t)) c t = true
      · simp only [hchk, ↓reduceIte]
        have hcov_ct : IsCover (x.take c) (x.take t) := hcov_iff.mp hchk
        have hts : t ≠ (shortestCover x).length := by
          intro hteq
          have hcov_cs : IsCover (x.take c) (shortestCover x) := by
            rwa [hteq, htake_s] at hcov_ct
          have hcov_cx : IsCover (x.take c) x := hcov_cs.trans hsc.1
          have hle := hsc.2 (x.take c) hcov_cx
          rw [htake_c_len] at hle
          omega
        have hs_rest : (shortestCover x).length ∈ rest :=
          (List.mem_cons.mp hs_in).resolve_left (Ne.symm hts)
        exact ih hc_le (Or.inr hs_rest) hpw_c_rest hbor_rest
      · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
        have ht_le_s : t ≤ (shortestCover x).length := by
          rcases List.mem_cons.mp hs_in with rfl | hs_rest
          · exact le_rfl
          · exact Nat.le_of_lt ((List.pairwise_cons.mp hpw_cons.2).1 _ hs_rest)
        have ht_mem : t = (shortestCover x).length ∨ (shortestCover x).length ∈ rest := by
          rcases List.mem_cons.mp hs_in with rfl | hs_rest
          · exact Or.inl rfl
          · exact Or.inr hs_rest
        exact ih ht_le_s ht_mem hpw_cons.2 hbor_rest

/-- Main shortest-cover theorem (Section 5, `main.tex:1275-1287`):
for every string `x` over any `[DecidableEq α]`, `shortestCoverCDS x` equals the unique shortest
cover `shortestCover x`, satisfies `IsShortestCover (shortestCoverCDS x) x`, and characterizes
superprimitivity via `IsSuperprimitive x ↔ shortestCoverCDS x = x`. -/
theorem shortestCoverCDS_spec {α : Type*} [DecidableEq α] (x : List α) :
    shortestCoverCDS x = shortestCover x ∧
    IsShortestCover (shortestCoverCDS x) x ∧
    (IsSuperprimitive x ↔ shortestCoverCDS x = x) := by
  have heq : shortestCoverCDS x = shortestCover x := by
    cases x with
    | nil =>
      simp only [shortestCoverCDS, shortestCover_nil]
    | cons a tl =>
      set x := a :: tl
      have hx : x ≠ [] := List.cons_ne_nil a tl
      obtain ⟨hbor, hpw_gt, hsc_mem⟩ := bordersCDS_spec hx
      have hpw_all_gt : (x.length :: bordersCDS x).Pairwise (· > ·) :=
        List.pairwise_cons.mpr ⟨fun b hb => (hbor b hb).2.1, hpw_gt⟩
      have hpw_rev : (x.length :: bordersCDS x).reverse.Pairwise (· < ·) :=
        List.pairwise_reverse.mpr hpw_all_gt
      have hrev_ne : (x.length :: bordersCDS x).reverse ≠ [] := by simp
      obtain ⟨c, rest, hrev_eq⟩ := List.exists_cons_of_ne_nil hrev_ne
      have hpw_cr : (c :: rest).Pairwise (· < ·) := hrev_eq ▸ hpw_rev
      have hsc_in_cr : (shortestCover x).length ∈ c :: rest := by
        rw [← hrev_eq, List.mem_reverse]
        exact hsc_mem
      have hc_le_s : c ≤ (shortestCover x).length := by
        rcases List.mem_cons.mp hsc_in_cr with heq_c | hs_rest
        · exact heq_c.symm.le
        · exact Nat.le_of_lt ((List.pairwise_cons.mp hpw_cr).1 _ hs_rest)
      have hc_mem : c = (shortestCover x).length ∨ (shortestCover x).length ∈ rest := by
        rcases List.mem_cons.mp hsc_in_cr with heq_c | hs_rest
        · exact Or.inl heq_c.symm
        · exact Or.inr hs_rest
      have hbor_rest : ∀ t ∈ rest, t ≤ x.length ∧ (t = x.length ∨ IsProperBorderLen x t) := by
        intro t ht
        have ht_in : t ∈ x.length :: bordersCDS x := by
          rw [← List.mem_reverse, hrev_eq]
          exact List.mem_cons_of_mem c ht
        rcases List.mem_cons.mp ht_in with rfl | ht_b
        · exact ⟨le_rfl, Or.inl rfl⟩
        · exact ⟨(hbor t ht_b).2.1.le, Or.inr (hbor t ht_b).2⟩
      have hscan := shortestCoverScan_eq hc_le_s hc_mem hpw_cr hbor_rest
      have htake_s : x.take (shortestCover x).length = shortestCover x :=
        (List.prefix_iff_eq_take.mp (shortestCover_spec x).1.prefix_and_suffix.1).symm
      change (match (x.length :: bordersCDS x).reverse with
        | [] => x
        | c :: rest => x.take (shortestCoverScan x c rest)) = shortestCover x
      rw [hrev_eq]
      dsimp only
      rw [hscan, htake_s]
  refine ⟨heq, heq ▸ shortestCover_spec x, ?_⟩
  rw [heq]
  exact isSuperprimitive_iff_shortestCover_eq_self x

/-! ## Worked Paper Examples, Superprimitive Witness, and Figure 5 Note -/

/-- Worked shortest-cover example (`main.tex:989-999`): for `x = "abaababaaba"` of length `11`,
the iterated non-empty borders are `"abaaba"`, `"aba"`, `"a"` (lengths `6, 3, 1`), `"a"` does not
cover `"aba"`, `"aba"` covers both `"abaaba"` and `x`, and `shortestCoverCDS x = "aba"`. -/
theorem example_abaababaaba_shortest_cover :
    let x := "abaababaaba".toList
    iterBorder x 1 = "abaaba".toList ∧
    iterBorder x 2 = "aba".toList ∧
    iterBorder x 3 = "a".toList ∧
    iterBorder x 4 = [] ∧
    ¬ IsCover "a".toList "aba".toList ∧
    IsCover "aba".toList "abaaba".toList ∧
    IsCover "aba".toList x ∧
    shortestCoverCDS x = "aba".toList ∧
    IsQuasiperiodic x := by
  have hstr : "abaababaaba".toList = ['a', 'b', 'a', 'a', 'b', 'a', 'b', 'a', 'a', 'b', 'a'] := rfl
  have hcov_a : ¬ IsCover "a".toList "aba".toList := by
    rw [← isCovering_occPositions_iff]
    rw [occPositions_eq_filter_range]
    decide
  have hcov_aba1 : IsCover "aba".toList "abaaba".toList := by
    rw [← isCovering_occPositions_iff]
    rw [occPositions_eq_filter_range]
    decide
  have hcov_aba2 : IsCover "aba".toList "abaababaaba".toList := by
    rw [← isCovering_occPositions_iff]
    rw [occPositions_eq_filter_range]
    decide
  have hsc : shortestCover "abaababaaba".toList = "aba".toList := by
    refine isShortestCover_unique (shortestCover_spec _) ⟨hcov_aba2, fun u hu => ?_⟩
    have hlen_u : u = "abaababaaba".toList.take u.length :=
      List.prefix_iff_eq_take.mp hu.prefix_and_suffix.1
    by_contra hlt
    have hlt3 : u.length < 3 := by
      have : ("aba".toList).length = 3 := rfl
      omega
    have hu_pos : 0 < u.length := List.length_pos_iff.mpr (hu.ne_nil (by decide))
    have hcov_k := isCovering_occPositions_iff.mpr hu
    rw [hlen_u] at hcov_k
    have hlen_take : ("abaababaaba".toList.take u.length).length = u.length :=
      List.length_take_of_le (by have : ("abaababaaba".toList).length = 11 := rfl; omega)
    rw [hlen_take] at hcov_k
    rw [occPositions_eq_filter_range] at hcov_k
    match hu_len : u.length, hu_pos, hlt3 with
    | 1, _, _ => rw [hu_len] at hcov_k; exact absurd hcov_k (by decide)
    | 2, _, _ => rw [hu_len] at hcov_k; exact absurd hcov_k (by decide)
    | _ + 3, _, h => omega
  have hsc_cds : shortestCoverCDS "abaababaaba".toList = "aba".toList := by
    rw [(shortestCoverCDS_spec _).1, hsc]
  refine ⟨by decide, by decide, by decide, by decide, hcov_a, hcov_aba1, hcov_aba2, hsc_cds,
    ⟨"aba".toList, hcov_aba2, by decide⟩⟩

/-- Non-degenerate superprimitive witness with a non-empty proper border (`"abacaba"` has border
`"aba"` of length `3`, yet is superprimitive because no proper border covers position `3`). -/
theorem example_abacaba_superprimitive :
    let x := "abacaba".toList
    longestBorder x = "aba".toList ∧
    IsSuperprimitive x ∧
    shortestCoverCDS x = x := by
  have hsp : IsSuperprimitive "abacaba".toList := by
    intro w hw
    by_contra hne
    obtain ⟨hbor, hw_ne⟩ := hw.isBorder_of_ne hne
    have hle := length_le_longestBorder hbor
    have hlb : (longestBorder "abacaba".toList).length = 3 := by decide
    have hw_pref : w = "abacaba".toList.take w.length :=
      List.prefix_iff_eq_take.mp hw.prefix_and_suffix.1
    have hpos : 0 < w.length := List.length_pos_iff.mpr hw_ne
    have hcov_k := isCovering_occPositions_iff.mpr hw
    rw [hw_pref] at hcov_k
    have hlt_take : ("abacaba".toList.take w.length).length = w.length :=
      List.length_take_of_le (by have : ("abacaba".toList).length = 7 := rfl; omega)
    rw [hlt_take] at hcov_k
    rw [occPositions_eq_filter_range] at hcov_k
    match hwl : w.length, hpos, hle with
    | 1, _, _ => rw [hwl] at hcov_k; exact absurd hcov_k (by decide)
    | 2, _, _ => rw [hwl] at hcov_k; exact absurd hcov_k (by decide)
    | 3, _, _ => rw [hwl] at hcov_k; exact absurd hcov_k (by decide)
    | _ + 4, _, h => omega
  have hsc : shortestCoverCDS "abacaba".toList = "abacaba".toList :=
    (shortestCoverCDS_spec _).2.2.mp hsp
  exact ⟨by decide, hsp, hsc⟩

/-- Counterexample to the literal periodic-reduction expression `M - b + M mod (M - i)` in Figure 5
(`main.tex:1255`) and `m ← i` (`main.tex:1261`):
on `x = "abababababa"` (`M = 11`, `x̄ = [2, 2, 2, 2, 2]`, `m̄ = 5`, `b = 9`, `i = 4`),
the literal expression evaluates to `11 - 9 + 11 % (11 - 4) = 6`, which is NOT a border of `x`,
whereas the corrected reduction `M - b + M % (M - b) = 3` yields the shortest cover `"aba"`. -/
theorem bordersCDS_literal_formula_counterexample :
    let x := "abababababa".toList
    let M := x.length
    let b := maxBorderLen x
    let i := maxBorderLen (cdsChar 'a' x)
    M = 11 ∧ b = 9 ∧ i = 4 ∧
    (M - b + M % (M - i) = 6) ∧
    ¬ IsProperBorderLen x (M - b + M % (M - i)) ∧
    (M - b + M % (M - b) = 3) ∧
    IsProperBorderLen x (M - b + M % (M - b)) ∧
    shortestCoverCDS x = "aba".toList := by
  have hcov : IsCover "aba".toList "abababababa".toList := by
    rw [← isCovering_occPositions_iff]
    rw [occPositions_eq_filter_range]
    decide
  have hsc : shortestCover "abababababa".toList = "aba".toList := by
    refine isShortestCover_unique (shortestCover_spec _) ⟨hcov, fun u hu => ?_⟩
    have hlen_u : u = "abababababa".toList.take u.length :=
      List.prefix_iff_eq_take.mp hu.prefix_and_suffix.1
    by_contra hlt
    have hlt3 : u.length < 3 := by
      have : ("aba".toList).length = 3 := rfl
      omega
    have hu_pos : 0 < u.length := List.length_pos_iff.mpr (hu.ne_nil (by decide))
    have hcov_k := isCovering_occPositions_iff.mpr hu
    rw [hlen_u] at hcov_k
    have hlt_take : ("abababababa".toList.take u.length).length = u.length :=
      List.length_take_of_le (by have : ("abababababa".toList).length = 11 := rfl; omega)
    rw [hlt_take] at hcov_k
    rw [occPositions_eq_filter_range] at hcov_k
    match hu_len : u.length, hu_pos, hlt3 with
    | 1, _, _ => rw [hu_len] at hcov_k; exact absurd hcov_k (by decide)
    | 2, _, _ => rw [hu_len] at hcov_k; exact absurd hcov_k (by decide)
    | _ + 3, _, h => omega
  have hsc_cds : shortestCoverCDS "abababababa".toList = "aba".toList := by
    rw [(shortestCoverCDS_spec _).1, hsc]
  refine ⟨rfl, by decide, by decide, by decide, ?_, by decide, ?_, hsc_cds⟩
  · change ¬ Cslib.Algorithms.Lean.KMP.IsProperBorderLen _ _
    rw [isProperBorderLen_iff_take_eq_drop]
    decide
  · change Cslib.Algorithms.Lean.KMP.IsProperBorderLen _ _
    rw [isProperBorderLen_iff_take_eq_drop]
    decide

end Papers.arxiv_2407_18216
