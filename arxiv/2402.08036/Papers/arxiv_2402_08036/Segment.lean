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

public import Papers.arxiv_2402_08036.IntervalQuant

/-!
# Two-Point Conditional Quantization on a Compact Interval

Basic structural properties of conditional optimal sets for `uniformIcc a b` and the general
two-point conditional quantization characterization on $[a, b]$ with $\beta = \{c, d\}$
(`a < c < d < b`).

## Main declarations

- `Papers.arxiv_2402_08036.isCondOptimalSet_uniformIcc_props`: any conditional optimal set
  `γ` of `n`-points for `uniformIcc a b` (`a < b`) with respect to nonempty `β ⊆ [a, b]`
  (`β.card ≤ n`) satisfies `(γ : Set ℝ) ⊆ Set.Icc a b` and `γ.card = n`.
- `Papers.arxiv_2402_08036.threeSegCodebook`,
  `Papers.arxiv_2402_08036.threeSegDistortion`: candidate three-segment codebook
  $\alpha_n = (\alpha_n \cap [a, c]) \cup (\alpha_n \cap [c, d]) \cup (\alpha_n \cap [d, b])$
  and distortion formula $V_{k,\ell,m}(P)$.
- `Papers.arxiv_2402_08036.prop0_optimalSet_eq`,
  `Papers.arxiv_2402_08036.condQuantError_twoPts_eq_sInf`: formalization of Proposition 2.2.

## Source correspondence

Corresponds to `main.tex` (Section 2):
- Proposition `\label{prop0}`: `threeSegCodebook`, `threeSegDistortion`,
  `distortion_threeSegCodebook`, `prop0_optimalSet_eq`, `condQuantError_twoPts_eq_sInf`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_08036

section OptimalOnIcc

private lemma exists_mem_Icc_not_mem {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ w ∈ Set.Icc a b, w ∉ S := by
  have hinf : (Set.Icc a b \ (S : Set ℝ)).Infinite :=
    (Set.Icc_infinite hab).sdiff S.finite_toSet
  obtain ⟨w, hw⟩ := hinf.nonempty
  exact ⟨w, hw.1, hw.2⟩

private lemma distortion_uniformIcc_lt_of_pointwise {a b : ℝ} (hab : a < b)
    {S S' : Finset ℝ} (hle : ∀ x ∈ Set.Icc a b, minSqDist S' x ≤ minSqDist S x)
    {x0 : ℝ} (hx0 : x0 ∈ Set.Icc a b) (hlt0 : minSqDist S' x0 < minSqDist S x0) :
    distortion (uniformIcc a b) S' < distortion (uniformIcc a b) S := by
  rw [distortion_uniformIcc hab S', distortion_uniformIcc hab S]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (sub_pos.mpr hab))
  have hpos : 0 < ∫ x in a..b, (minSqDist S x - minSqDist S' x) :=
    intervalIntegral.integral_pos hab
      ((continuous_minSqDist S).sub (continuous_minSqDist S')).continuousOn
      (fun x hx ↦ sub_nonneg.mpr (hle x (Set.Ioc_subset_Icc_self hx)))
      ⟨x0, hx0, sub_pos.mpr hlt0⟩
  rw [intervalIntegral.integral_sub
    ((continuous_minSqDist S).intervalIntegrable a b)
    ((continuous_minSqDist S').intervalIntegrable a b)] at hpos
  linarith

private lemma minSqDist_pos_of_not_mem {S : Finset ℝ} (hS : S.Nonempty) {w : ℝ} (hw : w ∉ S) :
    0 < minSqDist S w := by
  obtain ⟨p, hp, heq⟩ := exists_eq_minSqDist hS w
  rw [heq]
  exact sq_pos_of_pos (dist_pos.mpr fun h ↦ hw (h ▸ hp))

/-- Every conditional optimal set of `n`-points for `uniformIcc a b` (`a < b`) with respect to
a nonempty conditional set `β ⊆ [a, b]` (`β.card ≤ n`) has cardinality `n` and is contained
in `Set.Icc a b`. -/
theorem isCondOptimalSet_uniformIcc_props {a b : ℝ} (hab : a < b) {β : Finset ℝ}
    (hβ_ne : β.Nonempty) (hβ_sub : (β : Set ℝ) ⊆ Set.Icc a b) {n : ℕ} (hn : β.card ≤ n)
    {γ : Finset ℝ} (hopt : IsCondOptimalSet (uniformIcc a b) β n γ) :
    (γ : Set ℝ) ⊆ Set.Icc a b ∧ γ.card = n := by
  classical
  rcases hopt with ⟨hβγ, hcard_le, hdist_eq, _⟩
  have hγ_ne : γ.Nonempty := hβ_ne.mono hβγ
  have hsub : (γ : Set ℝ) ⊆ Set.Icc a b := by
    intro z hz
    by_contra hz_not
    have hz_not_β : z ∉ β := fun hzβ ↦ hz_not (hβ_sub hzβ)
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz_not
    let w := if z < a then a else b
    have hw_mem : w ∈ Set.Icc a b := by
      dsimp only [w]
      split_ifs
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
    have hw_not_z : w ≠ z := by
      intro hwz
      rw [hwz] at hw_mem
      rcases hz_not with h1 | h2 <;> linarith [hw_mem.1, hw_mem.2]
    have hw_strict : ∀ x ∈ Set.Icc a b, dist x w ^ 2 < dist x z ^ 2 := by
      intro x hx
      rw [Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
      rcases hz_not with hza | hbz
      · have hw_eq : w = a := ite_eq_left hza
        rw [hw_eq]; nlinarith [hx.1, hx.2]
      · have hw_eq : w = b := ite_eq_right (by linarith)
        rw [hw_eq]; nlinarith [hx.1, hx.2]
    have h_erase_le : ∀ x ∈ Set.Icc a b, minSqDist (insert w (γ.erase z)) x ≤ minSqDist γ x := by
      intro x hx
      obtain ⟨p, hp, heq⟩ := exists_eq_minSqDist ⟨z, hz⟩ x
      rw [heq]
      by_cases hpz : p = z
      · subst hpz
        exact (minSqDist_le (Finset.mem_insert_self w _) x).trans (hw_strict x hx).le
      · exact minSqDist_le (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hpz, hp⟩)) x
    by_cases hwγ : w ∈ γ
    · obtain ⟨w', hw'_mem, hw'_not⟩ := exists_mem_Icc_not_mem hab γ
      let γ' := insert w' (γ.erase z)
      have hβγ' : β ⊆ γ' := fun p hp ↦
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hpz ↦ hz_not_β (hpz ▸ hp), hβγ hp⟩)
      have hcardγ' : γ'.card ≤ n := by
        calc γ'.card ≤ (γ.erase z).card + 1 := Finset.card_insert_le _ _
          _ = γ.card := Finset.card_erase_add_one hz
          _ ≤ n := hcard_le
      have hle' : ∀ x ∈ Set.Icc a b, minSqDist γ' x ≤ minSqDist γ x := by
        intro x hx
        have hw_er : w ∈ γ.erase z := Finset.mem_erase.mpr ⟨hw_not_z, hwγ⟩
        have h1 := h_erase_le x hx
        rw [Finset.insert_eq_of_mem hw_er] at h1
        exact (minSqDist_mono ⟨w, hw_er⟩ (Finset.subset_insert w' _) x).trans h1
      have hlt0 : minSqDist γ' w' < minSqDist γ w' := by
        have h0 : minSqDist γ' w' = 0 :=
          le_antisymm ((minSqDist_le (Finset.mem_insert_self w' _) w').trans (by simp))
            (minSqDist_nonneg _ _)
        rw [h0]
        exact minSqDist_pos_of_not_mem hγ_ne hw'_not
      have hlt := distortion_uniformIcc_lt_of_pointwise hab hle' hw'_mem hlt0
      have hge := condQuantError_le_distortion_of_subset (uniformIcc a b) β hn hβγ' hcardγ'
      linarith
    · let γ' := insert w (γ.erase z)
      have hβγ' : β ⊆ γ' := fun p hp ↦
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hpz ↦ hz_not_β (hpz ▸ hp), hβγ hp⟩)
      have hcardγ' : γ'.card ≤ n := by
        calc γ'.card ≤ (γ.erase z).card + 1 := Finset.card_insert_le _ _
          _ = γ.card := Finset.card_erase_add_one hz
          _ ≤ n := hcard_le
      have hlt0 : minSqDist γ' w < minSqDist γ w := by
        have h0 : minSqDist γ' w = 0 :=
          le_antisymm ((minSqDist_le (Finset.mem_insert_self w _) w).trans (by simp))
            (minSqDist_nonneg _ _)
        rw [h0]
        exact minSqDist_pos_of_not_mem hγ_ne hwγ
      have hlt := distortion_uniformIcc_lt_of_pointwise hab h_erase_le hw_mem hlt0
      have hge := condQuantError_le_distortion_of_subset (uniformIcc a b) β hn hβγ' hcardγ'
      linarith
  refine ⟨hsub, le_antisymm hcard_le ?_⟩
  by_contra hlt_n
  push Not at hlt_n
  obtain ⟨w', hw'_mem, hw'_not⟩ := exists_mem_Icc_not_mem hab γ
  let γ' := insert w' γ
  have hβγ' : β ⊆ γ' := hβγ.trans (Finset.subset_insert w' γ)
  have hcardγ' : γ'.card ≤ n := by
    rw [Finset.card_insert_of_notMem hw'_not]
    omega
  have hle' : ∀ x ∈ Set.Icc a b, minSqDist γ' x ≤ minSqDist γ x := fun x _ ↦
    minSqDist_mono hγ_ne (Finset.subset_insert w' γ) x
  have hlt0 : minSqDist γ' w' < minSqDist γ w' := by
    have h0 : minSqDist γ' w' = 0 :=
      le_antisymm ((minSqDist_le (Finset.mem_insert_self w' _) w').trans (by simp))
        (minSqDist_nonneg _ _)
    rw [h0]
    exact minSqDist_pos_of_not_mem hγ_ne hw'_not
  have hlt := distortion_uniformIcc_lt_of_pointwise hab hle' hw'_mem hlt0
  have hge := condQuantError_le_distortion_of_subset (uniformIcc a b) β hn hβγ' hcardγ'
  linarith

end OptimalOnIcc

section TwoPointSegment

/-- Candidate three-segment codebook for `[a, b]` with conditional set `{c, d}` (`a < c < d < b`)
and segment counts `(k, l, m)`:
`gridRightSet a c k ∪ gridBothSet c d l ∪ gridLeftSet d b m`. -/
noncomputable def threeSegCodebook (a c d b : ℝ) (k l m : ℕ) : Finset ℝ :=
  gridRightSet a c k ∪ gridBothSet c d l ∪ gridLeftSet d b m

/-- Definitional unfolding of `threeSegCodebook`. -/
theorem threeSegCodebook_def (a c d b : ℝ) (k l m : ℕ) :
    threeSegCodebook a c d b k l m =
      gridRightSet a c k ∪ gridBothSet c d l ∪ gridLeftSet d b m := rfl

/-- Distortion value $V_{k,\ell,m}(P)$ in Proposition 2.2. -/
noncomputable def threeSegDistortion (a c d b : ℝ) (k l m : ℕ) : ℝ :=
  1 / (3 * (b - a)) * ((c - a) ^ 3 / (2 * (k : ℝ) - 1) ^ 2 +
    (1 / 4) * ((d - c) ^ 3 / ((l : ℝ) - 1) ^ 2) +
    (b - d) ^ 3 / (2 * (m : ℝ) - 1) ^ 2)

/-- Definitional unfolding of `threeSegDistortion`. -/
theorem threeSegDistortion_def (a c d b : ℝ) (k l m : ℕ) :
    threeSegDistortion a c d b k l m =
      1 / (3 * (b - a)) * ((c - a) ^ 3 / (2 * (k : ℝ) - 1) ^ 2 +
        (1 / 4) * ((d - c) ^ 3 / ((l : ℝ) - 1) ^ 2) +
        (b - d) ^ 3 / (2 * (m : ℝ) - 1) ^ 2) := rfl

/-- Conditional set `{c, d}` is contained in `threeSegCodebook a c d b k l m`. -/
theorem pair_subset_threeSegCodebook (a c d b : ℝ) {k l m : ℕ}
    (hk : 1 ≤ k) (_hl : 2 ≤ l) (hm : 1 ≤ m) :
    ({c, d} : Finset ℝ) ⊆ threeSegCodebook a c d b k l m := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rw [threeSegCodebook_def]
  rcases hx with hx | hx
  · rw [hx]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (right_mem_gridRightSet a c hk))
  · rw [hx]; exact Finset.mem_union_right _ (left_mem_gridLeftSet d b hm)

/-- Cardinality of `threeSegCodebook a c d b k l m` is `k + l + m - 2`. -/
theorem card_threeSegCodebook {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {k l m : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) :
    (threeSegCodebook a c d b k l m).card = k + l + m - 2 := by
  classical
  have h12 : gridRightSet a c k ∩ gridBothSet c d l = {c} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hx1 := (gridRightSet_subset_Icc hac.le hk h1).2
      have hx2 := (gridBothSet_subset_Icc hcd.le hl h2).1
      linarith
    · intro hx
      rw [hx]; exact ⟨right_mem_gridRightSet a c hk, left_mem_gridBothSet c d (by omega)⟩
  have h123 : (gridRightSet a c k ∪ gridBothSet c d l) ∩ gridLeftSet d b m = {d} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2, h3⟩
      · have hx1 := (gridRightSet_subset_Icc hac.le hk h1).2
        have hx3 := (gridLeftSet_subset_Icc hdb.le hm h3).1
        linarith
      · have hx2 := (gridBothSet_subset_Icc hcd.le hl h2).2
        have hx3 := (gridLeftSet_subset_Icc hdb.le hm h3).1
        linarith
    · intro hx
      rw [hx]; exact ⟨Or.inr (right_mem_gridBothSet c d hl), left_mem_gridLeftSet d b hm⟩
  have hc1 := Finset.card_union_add_card_inter (gridRightSet a c k) (gridBothSet c d l)
  rw [h12, card_gridRightSet hac hk, card_gridBothSet hcd hl, Finset.card_singleton] at hc1
  have hc2 := Finset.card_union_add_card_inter
    (gridRightSet a c k ∪ gridBothSet c d l) (gridLeftSet d b m)
  rw [h123, card_gridLeftSet hdb hm, Finset.card_singleton] at hc2
  rw [threeSegCodebook_def]
  omega

private lemma minSqDist_eq_filter_Icc_left {S : Finset ℝ} {a b c t : ℝ}
    (hc : c ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc a b) (ht : t ∈ Set.Icc a c) :
    minSqDist S t = minSqDist (S.filter (· ∈ Set.Icc a c)) t := by
  classical
  have hfilt_ne : (S.filter (· ∈ Set.Icc a c)).Nonempty :=
    ⟨c, Finset.mem_filter.mpr ⟨hc, ⟨(hsub hc).1, le_rfl⟩⟩⟩
  refine le_antisymm
    (minSqDist_mono hfilt_ne (Finset.filter_subset _ S) t) ?_
  rw [le_minSqDist_iff ⟨c, hc⟩]
  intro p hp
  by_cases hpc : p ≤ c
  · exact minSqDist_le (Finset.mem_filter.mpr ⟨hp, ⟨(hsub hp).1, hpc⟩⟩) t
  · push Not at hpc
    have htc : dist t c ^ 2 ≤ dist t p ^ 2 := by
      rw [Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
      nlinarith [ht.2]
    exact (minSqDist_le (Finset.mem_filter.mpr ⟨hc, ⟨(hsub hc).1, le_rfl⟩⟩) t).trans htc

private lemma minSqDist_eq_filter_Icc_mid {S : Finset ℝ} {c d t : ℝ}
    (hc : c ∈ S) (hd : d ∈ S) (ht : t ∈ Set.Icc c d) :
    minSqDist S t = minSqDist (S.filter (· ∈ Set.Icc c d)) t := by
  classical
  have hcd : c ≤ d := ht.1.trans ht.2
  have hfilt_ne : (S.filter (· ∈ Set.Icc c d)).Nonempty :=
    ⟨c, Finset.mem_filter.mpr ⟨hc, ⟨le_rfl, hcd⟩⟩⟩
  refine le_antisymm
    (minSqDist_mono hfilt_ne (Finset.filter_subset _ S) t) ?_
  rw [le_minSqDist_iff ⟨c, hc⟩]
  intro p hp
  by_cases hpc : p < c
  · have htc : dist t c ^ 2 ≤ dist t p ^ 2 := by
      rw [Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
      nlinarith [ht.1]
    exact (minSqDist_le (Finset.mem_filter.mpr ⟨hc, ⟨le_rfl, hcd⟩⟩) t).trans htc
  · push Not at hpc
    by_cases hpd : p ≤ d
    · exact minSqDist_le (Finset.mem_filter.mpr ⟨hp, ⟨hpc, hpd⟩⟩) t
    · push Not at hpd
      have htd : dist t d ^ 2 ≤ dist t p ^ 2 := by
        rw [Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
        nlinarith [ht.2]
      exact (minSqDist_le (Finset.mem_filter.mpr ⟨hd, ⟨hcd, le_rfl⟩⟩) t).trans htd

private lemma minSqDist_eq_filter_Icc_right {S : Finset ℝ} {a d b t : ℝ}
    (hd : d ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc a b) (ht : t ∈ Set.Icc d b) :
    minSqDist S t = minSqDist (S.filter (· ∈ Set.Icc d b)) t := by
  classical
  have hfilt_ne : (S.filter (· ∈ Set.Icc d b)).Nonempty :=
    ⟨d, Finset.mem_filter.mpr ⟨hd, ⟨le_rfl, (hsub hd).2⟩⟩⟩
  refine le_antisymm
    (minSqDist_mono hfilt_ne (Finset.filter_subset _ S) t) ?_
  rw [le_minSqDist_iff ⟨d, hd⟩]
  intro p hp
  by_cases hdp : d ≤ p
  · exact minSqDist_le (Finset.mem_filter.mpr ⟨hp, ⟨hdp, (hsub hp).2⟩⟩) t
  · push Not at hdp
    have htd : dist t d ^ 2 ≤ dist t p ^ 2 := by
      rw [Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
      nlinarith [ht.1]
    exact (minSqDist_le (Finset.mem_filter.mpr ⟨hd, ⟨le_rfl, (hsub hd).2⟩⟩) t).trans htd

private lemma distortion_uniformIcc_split3 {a c d b : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b) {S : Finset ℝ}
    (hc : c ∈ S) (hd : d ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc a b) :
    distortion (uniformIcc a b) S =
      (b - a)⁻¹ *
        ((∫ t in a..c, minSqDist (S.filter (· ∈ Set.Icc a c)) t) +
         (∫ t in c..d, minSqDist (S.filter (· ∈ Set.Icc c d)) t) +
         (∫ t in d..b, minSqDist (S.filter (· ∈ Set.Icc d b)) t)) := by
  have hab : a < b := hac.trans (hcd.trans hdb)
  rw [distortion_uniformIcc hab S]
  congr 1
  rw [← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_minSqDist S).intervalIntegrable a c)
      ((continuous_minSqDist S).intervalIntegrable c b),
    ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_minSqDist S).intervalIntegrable c d)
      ((continuous_minSqDist S).intervalIntegrable d b)]
  have h1 : ∫ t in a..c, minSqDist S t =
      ∫ t in a..c, minSqDist (S.filter (· ∈ Set.Icc a c)) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hac.le] at ht
    exact minSqDist_eq_filter_Icc_left hc hsub ht
  have h2 : ∫ t in c..d, minSqDist S t =
      ∫ t in c..d, minSqDist (S.filter (· ∈ Set.Icc c d)) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hcd.le] at ht
    exact minSqDist_eq_filter_Icc_mid hc hd ht
  have h3 : ∫ t in d..b, minSqDist S t =
      ∫ t in d..b, minSqDist (S.filter (· ∈ Set.Icc d b)) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hdb.le] at ht
    exact minSqDist_eq_filter_Icc_right hd hsub ht
  rw [h1, h2, h3]
  ring

private lemma threeSegCodebook_filter_left {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {k l m : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) :
    (threeSegCodebook a c d b k l m).filter (· ∈ Set.Icc a c) = gridRightSet a c k := by
  ext x
  simp only [Finset.mem_filter, threeSegCodebook_def, Finset.mem_union]
  constructor
  · rintro ⟨(h1 | h2) | h3, hx⟩
    · exact h1
    · have hxc : x = c := le_antisymm hx.2 (gridBothSet_subset_Icc hcd.le hl h2).1
      rw [hxc]; exact right_mem_gridRightSet a c hk
    · have hxd := (gridLeftSet_subset_Icc hdb.le hm h3).1
      linarith [hx.2]
  · intro hx
    exact ⟨Or.inl (Or.inl hx), gridRightSet_subset_Icc hac.le hk hx⟩

private lemma threeSegCodebook_filter_mid {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {k l m : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) :
    (threeSegCodebook a c d b k l m).filter (· ∈ Set.Icc c d) = gridBothSet c d l := by
  ext x
  simp only [Finset.mem_filter, threeSegCodebook_def, Finset.mem_union]
  constructor
  · rintro ⟨(h1 | h2) | h3, hx⟩
    · have hxc : x = c := le_antisymm (gridRightSet_subset_Icc hac.le hk h1).2 hx.1
      rw [hxc]; exact left_mem_gridBothSet c d (by omega)
    · exact h2
    · have hxd : x = d := le_antisymm hx.2 (gridLeftSet_subset_Icc hdb.le hm h3).1
      rw [hxd]; exact right_mem_gridBothSet c d hl
  · intro hx
    exact ⟨Or.inl (Or.inr hx), gridBothSet_subset_Icc hcd.le hl hx⟩

private lemma threeSegCodebook_filter_right {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {k l m : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) :
    (threeSegCodebook a c d b k l m).filter (· ∈ Set.Icc d b) = gridLeftSet d b m := by
  ext x
  simp only [Finset.mem_filter, threeSegCodebook_def, Finset.mem_union]
  constructor
  · rintro ⟨(h1 | h2) | h3, hx⟩
    · have hxc := (gridRightSet_subset_Icc hac.le hk h1).2
      linarith [hx.1]
    · have hxd : x = d := le_antisymm (gridBothSet_subset_Icc hcd.le hl h2).2 hx.1
      rw [hxd]; exact left_mem_gridLeftSet d b hm
    · exact h3
  · intro hx
    exact ⟨Or.inr hx, gridLeftSet_subset_Icc hdb.le hm hx⟩

/-- Distortion of `threeSegCodebook a c d b k l m` equals `threeSegDistortion a c d b k l m`. -/
theorem distortion_threeSegCodebook {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {k l m : ℕ} (hk : 1 ≤ k) (hl : 2 ≤ l) (hm : 1 ≤ m) :
    distortion (uniformIcc a b) (threeSegCodebook a c d b k l m) =
      threeSegDistortion a c d b k l m := by
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hpair := pair_subset_threeSegCodebook a c d b hk hl hm
  have hc : c ∈ threeSegCodebook a c d b k l m := hpair (by simp)
  have hd : d ∈ threeSegCodebook a c d b k l m := hpair (by simp)
  have hsub : (threeSegCodebook a c d b k l m : Set ℝ) ⊆ Set.Icc a b := by
    intro x hx
    simp only [Finset.mem_coe, threeSegCodebook_def, Finset.mem_union] at hx
    rcases hx with (h1 | h2) | h3
    · have h := gridRightSet_subset_Icc hac.le hk h1
      exact ⟨h.1, h.2.trans (hcd.le.trans hdb.le)⟩
    · have h := gridBothSet_subset_Icc hcd.le hl h2
      exact ⟨hac.le.trans h.1, h.2.trans hdb.le⟩
    · have h := gridLeftSet_subset_Icc hdb.le hm h3
      exact ⟨hac.le.trans (hcd.le.trans h.1), h.2⟩
  rw [distortion_uniformIcc_split3 hac hcd hdb hc hd hsub,
    threeSegCodebook_filter_left hac hcd hdb hk hl hm,
    threeSegCodebook_filter_mid hac hcd hdb hk hl hm,
    threeSegCodebook_filter_right hac hcd hdb hk hl hm,
    (integral_minSqDist_eq_right_iff hac (right_mem_gridRightSet a c hk)
      (gridRightSet_subset_Icc hac.le hk) hk (card_gridRightSet hac hk)).mpr rfl,
    (integral_minSqDist_eq_both_iff hcd (left_mem_gridBothSet c d (by omega))
      (right_mem_gridBothSet c d hl) (gridBothSet_subset_Icc hcd.le hl) hl
      (card_gridBothSet hcd hl)).mpr rfl,
    (integral_minSqDist_eq_left_iff hdb (left_mem_gridLeftSet d b hm)
      (gridLeftSet_subset_Icc hdb.le hm) hm (card_gridLeftSet hdb hm)).mpr rfl,
    threeSegDistortion_def]
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

private lemma split3_union_and_card {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {S : Finset ℝ} (hc : c ∈ S) (hd : d ∈ S) (hsub : (S : Set ℝ) ⊆ Set.Icc a b) :
    (S.filter (· ∈ Set.Icc a c)) ∪ (S.filter (· ∈ Set.Icc c d)) ∪
        (S.filter (· ∈ Set.Icc d b)) = S ∧
      (S.filter (· ∈ Set.Icc a c)).card + (S.filter (· ∈ Set.Icc c d)).card +
        (S.filter (· ∈ Set.Icc d b)).card = S.card + 2 := by
  classical
  set S₁ := S.filter (· ∈ Set.Icc a c)
  set S₂ := S.filter (· ∈ Set.Icc c d)
  set S₃ := S.filter (· ∈ Set.Icc d b)
  have hunion : S₁ ∪ S₂ ∪ S₃ = S := by
    ext x
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Set.mem_Icc]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      obtain ⟨hxa, hxb⟩ := hsub hx
      by_cases hxc : x ≤ c
      · exact Or.inl (Or.inl ⟨hx, hxa, hxc⟩)
      · by_cases hxd : x ≤ d
        · exact Or.inl (Or.inr ⟨hx, by linarith, hxd⟩)
        · exact Or.inr ⟨hx, by linarith, hxb⟩
  have hinter12 : S₁ ∩ S₂ = {c} := by
    ext x
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Set.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _, hxc⟩, ⟨_, hcx, _⟩⟩; linarith
    · rintro rfl; exact ⟨⟨hc, hac.le, le_rfl⟩, ⟨hc, le_rfl, hcd.le⟩⟩
  have hinter123 : (S₁ ∪ S₂) ∩ S₃ = {d} := by
    ext x
    simp only [S₁, S₂, S₃, Finset.mem_inter, Finset.mem_union, Finset.mem_filter, Set.mem_Icc,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, _, hxc⟩ | ⟨_, _, hxd⟩, ⟨_, hdx, _⟩⟩ <;> linarith
    · rintro rfl; exact ⟨Or.inr ⟨hd, hcd.le, le_rfl⟩, ⟨hd, le_rfl, hdb.le⟩⟩
  have c1 := Finset.card_union_add_card_inter S₁ S₂
  rw [hinter12, Finset.card_singleton] at c1
  have c2 := Finset.card_union_add_card_inter (S₁ ∪ S₂) S₃
  rw [hinter123, hunion, Finset.card_singleton] at c2
  exact ⟨hunion, by omega⟩

/-- Proposition 2.2: structure and distortion of any conditional optimal set
`γ` of `n`-points (`n ≥ 2`) for `uniformIcc a b` with respect to `{c, d}` (`a < c < d < b`). -/
theorem prop0_optimalSet_eq {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {n : ℕ} (hn : 2 ≤ n) {γ : Finset ℝ}
    (hopt : IsCondOptimalSet (uniformIcc a b) {c, d} n γ) :
    let k := (γ.filter (· ∈ Set.Icc a c)).card
    let l := (γ.filter (· ∈ Set.Icc c d)).card
    let m := (γ.filter (· ∈ Set.Icc d b)).card
    1 ≤ k ∧ 2 ≤ l ∧ 1 ≤ m ∧ k + l + m = n + 2 ∧
      γ.filter (· ∈ Set.Icc a c) = gridRightSet a c k ∧
      γ.filter (· ∈ Set.Icc c d) = gridBothSet c d l ∧
      γ.filter (· ∈ Set.Icc d b) = gridLeftSet d b m ∧
      γ = threeSegCodebook a c d b k l m ∧
      distortion (uniformIcc a b) γ = threeSegDistortion a c d b k l m := by
  classical
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hpair_sub : (({c, d} : Finset ℝ) : Set ℝ) ⊆ Set.Icc a b := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨hac.le, hcd.le.trans hdb.le⟩
    · exact ⟨hac.le.trans hcd.le, hdb.le⟩
  have hpair_card : ({c, d} : Finset ℝ).card = 2 := Finset.card_pair hcd.ne
  obtain ⟨hγ_sub, hγ_card⟩ := isCondOptimalSet_uniformIcc_props hab
    ⟨c, Finset.mem_insert_self c {d}⟩ hpair_sub (by omega) hopt
  rcases hopt with ⟨hpair_γ, _, hdist_eq, _⟩
  have hc : c ∈ γ := hpair_γ (by simp)
  have hd : d ∈ γ := hpair_γ (by simp)
  set γ₁ := γ.filter (· ∈ Set.Icc a c)
  set γ₂ := γ.filter (· ∈ Set.Icc c d)
  set γ₃ := γ.filter (· ∈ Set.Icc d b)
  set k := γ₁.card
  set l := γ₂.card
  set m := γ₃.card
  have hc1 : c ∈ γ₁ := Finset.mem_filter.mpr ⟨hc, ⟨hac.le, le_rfl⟩⟩
  have hc2 : c ∈ γ₂ := Finset.mem_filter.mpr ⟨hc, ⟨le_rfl, hcd.le⟩⟩
  have hd2 : d ∈ γ₂ := Finset.mem_filter.mpr ⟨hd, ⟨hcd.le, le_rfl⟩⟩
  have hd3 : d ∈ γ₃ := Finset.mem_filter.mpr ⟨hd, ⟨le_rfl, hdb.le⟩⟩
  have hk : 1 ≤ k := Finset.card_pos.mpr ⟨c, hc1⟩
  have hl : 2 ≤ l := by
    have hsub2 : ({c, d} : Finset ℝ) ⊆ γ₂ := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hc2
      · exact hd2
    calc 2 = ({c, d} : Finset ℝ).card := hpair_card.symm
      _ ≤ γ₂.card := Finset.card_le_card hsub2
  have hm : 1 ≤ m := Finset.card_pos.mpr ⟨d, hd3⟩
  obtain ⟨hunion, hcard_sum⟩ := split3_union_and_card hac hcd hdb hc hd hγ_sub
  have hsum_card : k + l + m = n + 2 := by
    dsimp only [k, l, m, γ₁, γ₂, γ₃]
    omega
  have hγ₁_sub : (γ₁ : Set ℝ) ⊆ Set.Icc a c := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hγ₂_sub : (γ₂ : Set ℝ) ⊆ Set.Icc c d := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hγ₃_sub : (γ₃ : Set ℝ) ⊆ Set.Icc d b := fun x hx ↦ (Finset.mem_filter.mp hx).2
  have hge1 := integral_minSqDist_ge_right hc1 hγ₁_sub hk (rfl : γ₁.card = k)
  have hge2 := integral_minSqDist_ge_both hc2 hd2 hγ₂_sub hl (rfl : γ₂.card = l)
  have hge3 := integral_minSqDist_ge_left hd3 hγ₃_sub hm (rfl : γ₃.card = m)
  have hsplit := distortion_uniformIcc_split3 hac hcd hdb hc hd hγ_sub
  have hcand_le : distortion (uniformIcc a b) γ ≤ threeSegDistortion a c d b k l m := by
    rw [hdist_eq, ← distortion_threeSegCodebook hac hcd hdb hk hl hm]
    exact condQuantError_le_distortion_of_subset (uniformIcc a b) {c, d}
      (by omega) (pair_subset_threeSegCodebook a c d b hk hl hm)
      (by rw [card_threeSegCodebook hac hcd hdb hk hl hm]; omega)
  have hba_pos : (0 : ℝ) < b - a := sub_pos.mpr hab
  have hsum_eq :
      (∫ t in a..c, minSqDist γ₁ t) +
      (∫ t in c..d, minSqDist γ₂ t) +
      (∫ t in d..b, minSqDist γ₃ t) =
        (c - a) ^ 3 / (3 * (2 * (k : ℝ) - 1) ^ 2) +
        (d - c) ^ 3 / (12 * ((l : ℝ) - 1) ^ 2) +
        (b - d) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) := by
    have h1 : (b - a)⁻¹ *
        ((∫ t in a..c, minSqDist γ₁ t) +
         (∫ t in c..d, minSqDist γ₂ t) +
         (∫ t in d..b, minSqDist γ₃ t)) ≤
        (b - a)⁻¹ *
        ((c - a) ^ 3 / (3 * (2 * (k : ℝ) - 1) ^ 2) +
         (d - c) ^ 3 / (12 * ((l : ℝ) - 1) ^ 2) +
         (b - d) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2)) := by
      calc (b - a)⁻¹ *
            ((∫ t in a..c, minSqDist γ₁ t) +
             (∫ t in c..d, minSqDist γ₂ t) +
             (∫ t in d..b, minSqDist γ₃ t))
          = distortion (uniformIcc a b) γ := hsplit.symm
        _ ≤ threeSegDistortion a c d b k l m := hcand_le
        _ = (b - a)⁻¹ *
              ((c - a) ^ 3 / (3 * (2 * (k : ℝ) - 1) ^ 2) +
               (d - c) ^ 3 / (12 * ((l : ℝ) - 1) ^ 2) +
               (b - d) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2)) := by
            rw [threeSegDistortion_def]; field_simp [hba_pos.ne']; ring
    have h2 := mul_le_mul_of_nonneg_left h1 hba_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hba_pos.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ hba_pos.ne', one_mul] at h2
    exact le_antisymm h2 (by linarith)
  have heq1 : ∫ t in a..c, minSqDist γ₁ t = (c - a) ^ 3 / (3 * (2 * (k : ℝ) - 1) ^ 2) := by
    linarith
  have heq2 : ∫ t in c..d, minSqDist γ₂ t = (d - c) ^ 3 / (12 * ((l : ℝ) - 1) ^ 2) := by
    linarith
  have heq3 : ∫ t in d..b, minSqDist γ₃ t = (b - d) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) := by
    linarith
  have hset1 : γ₁ = gridRightSet a c k :=
    (integral_minSqDist_eq_right_iff hac hc1 hγ₁_sub hk (rfl : γ₁.card = k)).mp heq1
  have hset2 : γ₂ = gridBothSet c d l :=
    (integral_minSqDist_eq_both_iff hcd hc2 hd2 hγ₂_sub hl (rfl : γ₂.card = l)).mp heq2
  have hset3 : γ₃ = gridLeftSet d b m :=
    (integral_minSqDist_eq_left_iff hdb hd3 hγ₃_sub hm (rfl : γ₃.card = m)).mp heq3
  have hγ_eq : γ = threeSegCodebook a c d b k l m := by
    dsimp only [γ₁, γ₂, γ₃] at hset1 hset2 hset3
    rw [← hunion, hset1, hset2, hset3, threeSegCodebook_def]
  refine ⟨hk, hl, hm, hsum_card, hset1, hset2, hset3, hγ_eq, ?_⟩
  rw [hγ_eq, distortion_threeSegCodebook hac hcd hdb hk hl hm]

private lemma uniformIcc_voronoiRegion_pos {a b x : ℝ} (hab : a < b)
    (hx_sub : x ∈ Set.Icc a b) {γ : Finset ℝ} (hx_mem : x ∈ γ) :
    0 < uniformIcc a b (voronoiRegion γ x) := by
  classical
  let δ : ℝ := if h : (γ.erase x).Nonempty then
    ((γ.erase x).inf' h fun y ↦ dist x y) / 3 else (b - a) / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · refine div_pos ((Finset.lt_inf'_iff h).mpr fun y hy ↦ ?_) (by norm_num)
      exact dist_pos.mpr (Finset.ne_of_mem_erase hy).symm
    · linarith
  let u := max a (x - δ)
  let v := min b (x + δ)
  have huv : u < v := by
    simp only [u, v, max_lt_iff, lt_min_iff]
    refine ⟨⟨hab, ?_⟩, ⟨?_, by linarith⟩⟩ <;> linarith [hx_sub.1, hx_sub.2]
  have huv_sub : Set.Icc u v ⊆ Set.Icc a b :=
    fun t ht ↦ ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have huv_vor : Set.Icc u v ⊆ voronoiRegion γ x := by
    intro t ht
    rw [mem_voronoiRegion_iff]
    refine ⟨hx_mem, fun y hy ↦ ?_⟩
    by_cases hyx : y = x
    · subst hyx; exact le_rfl
    · have hy_er : y ∈ γ.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
      have hne_er : (γ.erase x).Nonempty := ⟨y, hy_er⟩
      have hδ_eq : δ = ((γ.erase x).inf' hne_er fun z ↦ dist x z) / 3 := dite_eq_left hne_er
      have hxy : 3 * δ ≤ dist x y := by
        have := Finset.inf'_le (fun z ↦ dist x z) hy_er
        linarith
      have htx : dist t x ≤ δ := by
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [(le_max_right a (x - δ)).trans ht.1],
          by linarith [ht.2.trans (min_le_right b (x + δ))]⟩
      have htri : dist x y ≤ dist t x + dist t y := by
        calc dist x y ≤ dist x t + dist t y := dist_triangle x t y
          _ = dist t x + dist t y := by rw [dist_comm]
      linarith
  have hmeas_pos : 0 < uniformIcc a b (Set.Icc u v) := by
    rw [uniformIcc_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr huv_sub,
      Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne'
  exact hmeas_pos.trans_le (measure_mono huv_vor)

/-- Existence of a conditional optimal set of `n`-points (`n ≥ 2`) and `sInf` formula for
`condQuantError (uniformIcc a b) {c, d} n` (`a < c < d < b`). -/
theorem condQuantError_twoPts_eq_sInf {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    {n : ℕ} (hn : 2 ≤ n) :
    (∃ γ, IsCondOptimalSet (uniformIcc a b) {c, d} n γ) ∧
    condQuantError (uniformIcc a b) {c, d} n =
      sInf { v : ℝ | ∃ (k l m : ℕ), 1 ≤ k ∧ 2 ≤ l ∧ 1 ≤ m ∧ k + l + m = n + 2 ∧
        v = threeSegDistortion a c d b k l m } := by
  classical
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hpair_card : ({c, d} : Finset ℝ).card = 2 := Finset.card_pair hcd.ne
  let triples := (Finset.Icc 1 n ×ˢ (Finset.Icc 2 (n + 1) ×ˢ Finset.Icc 1 n)).filter
    fun t : ℕ × ℕ × ℕ ↦ t.1 + t.2.1 + t.2.2 = n + 2
  have hne_tr : triples.Nonempty := by
    refine ⟨(1, 2, n - 1), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by dsimp only; omega⟩,
          Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩⟩⟩,
        by dsimp only; omega⟩⟩
  obtain ⟨t0, ht0, ht0_min⟩ := Finset.exists_min_image triples
    (fun t ↦ threeSegDistortion a c d b t.1 t.2.1 t.2.2) hne_tr
  have ht0_mem := Finset.mem_filter.mp ht0
  have ht0_p := Finset.mem_product.mp ht0_mem.1
  have ht0_q := Finset.mem_product.mp ht0_p.2
  have hk0 : 1 ≤ t0.1 := (Finset.mem_Icc.mp ht0_p.1).1
  have hl0 : 2 ≤ t0.2.1 := (Finset.mem_Icc.mp ht0_q.1).1
  have hm0 : 1 ≤ t0.2.2 := (Finset.mem_Icc.mp ht0_q.2).1
  have hsum0 : t0.1 + t0.2.1 + t0.2.2 = n + 2 := ht0_mem.2
  let γ0 := threeSegCodebook a c d b t0.1 t0.2.1 t0.2.2
  have hγ0_pair : ({c, d} : Finset ℝ) ⊆ γ0 := pair_subset_threeSegCodebook a c d b hk0 hl0 hm0
  have hγ0_card : γ0.card ≤ n := by
    rw [card_threeSegCodebook hac hcd hdb hk0 hl0 hm0]; omega
  have herr_le : condQuantError (uniformIcc a b) {c, d} n ≤
      threeSegDistortion a c d b t0.1 t0.2.1 t0.2.2 := by
    rw [← distortion_threeSegCodebook hac hcd hdb hk0 hl0 hm0]
    exact condQuantError_le_distortion_of_subset (uniformIcc a b) {c, d}
      (by omega) hγ0_pair hγ0_card
  have herr_ge : threeSegDistortion a c d b t0.1 t0.2.1 t0.2.2 ≤
      condQuantError (uniformIcc a b) {c, d} n := by
    rw [condQuantError_def]
    refine le_csInf ⟨_, ⟨γ0, hγ0_pair, hγ0_card.trans (le_max_left _ _), rfl⟩⟩ ?_
    rintro _ ⟨γ, hpair_γ, hcard_γ, rfl⟩
    let proj : ℝ → ℝ := fun x ↦ max a (min b x)
    have hproj_mem : ∀ x, proj x ∈ Set.Icc a b := fun x ↦
      ⟨le_max_left a _, max_le hab.le (min_le_left b x)⟩
    have hproj_id : ∀ x ∈ Set.Icc a b, proj x = x := by
      intro x hx
      dsimp only [proj]
      rw [min_eq_right hx.2, max_eq_right hx.1]
    let γ' := γ.image proj
    have hc' : c ∈ γ' :=
      Finset.mem_image.mpr ⟨c, hpair_γ (by simp), hproj_id c ⟨hac.le, hcd.le.trans hdb.le⟩⟩
    have hd' : d ∈ γ' :=
      Finset.mem_image.mpr ⟨d, hpair_γ (by simp), hproj_id d ⟨hac.le.trans hcd.le, hdb.le⟩⟩
    have hγ'_sub : (γ' : Set ℝ) ⊆ Set.Icc a b := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      exact hproj_mem x
    have hdist_le : distortion (uniformIcc a b) γ' ≤ distortion (uniformIcc a b) γ := by
      rw [distortion_uniformIcc hab γ', distortion_uniformIcc hab γ]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_nonneg.mpr hab.le))
      refine intervalIntegral.integral_mono_on hab.le
        ((continuous_minSqDist γ').intervalIntegrable a b)
        ((continuous_minSqDist γ).intervalIntegrable a b) fun t ht ↦ ?_
      obtain ⟨p, hp, heq⟩ := exists_eq_minSqDist ⟨c, hpair_γ (by simp)⟩ t
      rw [heq]
      have hp_dist : dist t (proj p) ^ 2 ≤ dist t p ^ 2 := by
        rw [Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
        dsimp only [proj]
        by_cases hpb : b ≤ p
        · have hmin : min b p = b := min_eq_left hpb
          have hmax : max a b = b := max_eq_right hab.le
          rw [hmin, hmax]; nlinarith [ht.2]
        · push Not at hpb
          rw [min_eq_right hpb.le]
          by_cases hpa : p ≤ a
          · rw [max_eq_left hpa]; nlinarith [ht.1]
          · push Not at hpa
            rw [max_eq_right hpa.le]
      exact (minSqDist_le (Finset.mem_image_of_mem proj hp) t).trans hp_dist
    set γ₁ := γ'.filter (· ∈ Set.Icc a c)
    set γ₂ := γ'.filter (· ∈ Set.Icc c d)
    set γ₃ := γ'.filter (· ∈ Set.Icc d b)
    set k := γ₁.card
    set l := γ₂.card
    set m := γ₃.card
    have hc1 : c ∈ γ₁ := Finset.mem_filter.mpr ⟨hc', ⟨hac.le, le_rfl⟩⟩
    have hc2 : c ∈ γ₂ := Finset.mem_filter.mpr ⟨hc', ⟨le_rfl, hcd.le⟩⟩
    have hd2 : d ∈ γ₂ := Finset.mem_filter.mpr ⟨hd', ⟨hcd.le, le_rfl⟩⟩
    have hd3 : d ∈ γ₃ := Finset.mem_filter.mpr ⟨hd', ⟨le_rfl, hdb.le⟩⟩
    have hk : 1 ≤ k := Finset.card_pos.mpr ⟨c, hc1⟩
    have hl : 2 ≤ l := by
      have hsub2 : ({c, d} : Finset ℝ) ⊆ γ₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hc2
        · exact hd2
      calc 2 = ({c, d} : Finset ℝ).card := hpair_card.symm
        _ ≤ γ₂.card := Finset.card_le_card hsub2
    have hm : 1 ≤ m := Finset.card_pos.mpr ⟨d, hd3⟩
    obtain ⟨_, hcard_sum⟩ := split3_union_and_card hac hcd hdb hc' hd' hγ'_sub
    have hsum_le : k + l + m ≤ n + 2 := by
      have hcard' : γ'.card ≤ n :=
        (Finset.card_image_le).trans (hcard_γ.trans_eq (Nat.max_eq_left (by omega)))
      dsimp only [k, l, m, γ₁, γ₂, γ₃]
      omega
    have hge1 := integral_minSqDist_ge_right hc1
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) hk (rfl : γ₁.card = k)
    have hge2 := integral_minSqDist_ge_both hc2 hd2
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) hl (rfl : γ₂.card = l)
    have hge3 := integral_minSqDist_ge_left hd3
      (fun x hx ↦ (Finset.mem_filter.mp hx).2) hm (rfl : γ₃.card = m)
    have hba_pos : (0 : ℝ) < b - a := sub_pos.mpr hab
    have hthree_le : threeSegDistortion a c d b k l m ≤ distortion (uniformIcc a b) γ' := by
      rw [distortion_uniformIcc_split3 hac hcd hdb hc' hd' hγ'_sub, threeSegDistortion_def]
      have hsum_ineq :
          (c - a) ^ 3 / (3 * (2 * (k : ℝ) - 1) ^ 2) +
          (d - c) ^ 3 / (12 * ((l : ℝ) - 1) ^ 2) +
          (b - d) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2) ≤
            (∫ t in a..c, minSqDist γ₁ t) +
            (∫ t in c..d, minSqDist γ₂ t) +
            (∫ t in d..b, minSqDist γ₃ t) := by linarith
      calc 1 / (3 * (b - a)) * ((c - a) ^ 3 / (2 * (k : ℝ) - 1) ^ 2 +
            (1 / 4) * ((d - c) ^ 3 / ((l : ℝ) - 1) ^ 2) +
            (b - d) ^ 3 / (2 * (m : ℝ) - 1) ^ 2)
          = (b - a)⁻¹ * ((c - a) ^ 3 / (3 * (2 * (k : ℝ) - 1) ^ 2) +
              (d - c) ^ 3 / (12 * ((l : ℝ) - 1) ^ 2) +
              (b - d) ^ 3 / (3 * (2 * (m : ℝ) - 1) ^ 2)) := by
            field_simp [hba_pos.ne']; ring
        _ ≤ (b - a)⁻¹ * ((∫ t in a..c, minSqDist γ₁ t) +
              (∫ t in c..d, minSqDist γ₂ t) +
              (∫ t in d..b, minSqDist γ₃ t)) :=
            mul_le_mul_of_nonneg_left hsum_ineq (inv_nonneg.mpr hba_pos.le)
    let m' := n + 2 - k - l
    have hm'_ge : m ≤ m' := by dsimp only [m']; omega
    have hm'1 : 1 ≤ m' := by dsimp only [m']; omega
    have ht_mem : (k, l, m') ∈ triples := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk, by omega⟩,
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hl, by dsimp only; omega⟩,
            Finset.mem_Icc.mpr ⟨hm'1, by dsimp only; omega⟩⟩⟩, by dsimp only; omega⟩
    have hmin_tr := ht0_min (k, l, m') ht_mem
    have hmono_m : threeSegDistortion a c d b k l m' ≤ threeSegDistortion a c d b k l m := by
      rw [threeSegDistortion_def, threeSegDistortion_def]
      have hbd_nonneg : 0 ≤ (b - d) ^ 3 := by positivity [sub_nonneg.mpr hdb.le]
      have hm_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hm'_le : (2 * (m : ℝ) - 1) ^ 2 ≤ (2 * (m' : ℝ) - 1) ^ 2 := by
        have hmm' : (m : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_ge
        nlinarith
      have hdiv_le : (b - d) ^ 3 / (2 * (m' : ℝ) - 1) ^ 2 ≤
          (b - d) ^ 3 / (2 * (m : ℝ) - 1) ^ 2 :=
        div_le_div_of_nonneg_left hbd_nonneg (by positivity) hm'_le
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have herr_eq : condQuantError (uniformIcc a b) {c, d} n =
      threeSegDistortion a c d b t0.1 t0.2.1 t0.2.2 := le_antisymm herr_le herr_ge
  refine ⟨⟨γ0, hγ0_pair, hγ0_card,
    (distortion_threeSegCodebook hac hcd hdb hk0 hl0 hm0).trans herr_eq.symm, fun x hx ↦ ?_⟩, ?_⟩
  · have hx_sub : x ∈ Set.Icc a b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hac.le, hcd.le.trans hdb.le⟩
      · exact ⟨hac.le.trans hcd.le, hdb.le⟩
    exact uniformIcc_voronoiRegion_pos hab hx_sub (hγ0_pair hx)
  · rw [herr_eq]
    let S_vals := triples.image fun t ↦ threeSegDistortion a c d b t.1 t.2.1 t.2.2
    have hset_eq :
        { v : ℝ | ∃ (k l m : ℕ), 1 ≤ k ∧ 2 ≤ l ∧ 1 ≤ m ∧ k + l + m = n + 2 ∧
          v = threeSegDistortion a c d b k l m } = (S_vals : Set ℝ) := by
      ext v
      simp only [S_vals, triples, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, l, m, hk, hl, hm, hsum, rfl⟩
        exact ⟨(k, l, m), ⟨⟨⟨hk, by omega⟩, ⟨hl, by dsimp only; omega⟩,
          ⟨hm, by dsimp only; omega⟩⟩, by dsimp only; omega⟩, rfl⟩
      · rintro ⟨⟨k, l, m⟩, ⟨⟨⟨hk, _⟩, ⟨hl, _⟩, ⟨hm, _⟩⟩, hsum⟩, rfl⟩
        exact ⟨k, l, m, hk, hl, hm, hsum, rfl⟩
    rw [hset_eq]
    refine le_antisymm ?_ (csInf_le S_vals.bddBelow (Finset.mem_image_of_mem _ ht0))
    refine le_csInf (Finset.Nonempty.to_set (hne_tr.image _)) ?_
    intro _ hv
    rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
    exact ht0_min t ht

end TwoPointSegment

end Papers.arxiv_2402_08036
