module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake A. Soloff, Rina Foygel Barber, Rebecca Willett, "Building a stable classifier with the
inflated argmax", arXiv:2405.14064 (v2), https://arxiv.org/abs/2405.14064. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2405_14064.StabilityFramework

import Mathlib.Topology.Order.IntermediateValue

/-!
# Margin-Cone Projection and Order-Statistic Cutoff for the Inflated Argmax

Formalizes the Euclidean projection onto margin cones, the order-statistic prefix-sum
characterization, and the closed-form cutoff and threshold for the inflated argmax from
Soloff, Barber, and Willett (`arXiv:2405.14064v2`).

## Main declarations

- `projGapFn`, `existsUnique_projGapFn_eq`, `projThreshold`, `projVec`: KKT gap equation and
  explicit Euclidean projection onto $R_j^\varepsilon$.
- `projVec_mem_marginRegion`, `norm_sq_sub_projVec_add_le`, `dist_projVec_le`,
  `infDist_marginRegion_eq_dist_projVec`: obtuse-angle Hilbert projection inequality and distance
  formula for $R_j^\varepsilon$.
- `tailMassFn`, `orderStat`, `tailMassFn_orderStat_eq_prefix_sum`, `activeTopIdx`,
  `activeTopIdx_eq_max_prefix`, `activeTopCount`, `topMean`, `topSqMean`: tail-mass function,
  descending order statistics, and prefix-sum characterization of the active top-index count
  $\hat{k}(w)$.
- `inflationCutoff`, `inflationThreshold`, `tailMassFn_inflationCutoff`, `inflationCutoff_unique`,
  `inflationThreshold_eq_closedForm`: existence, uniqueness, and closed-form order-statistic
  formulas for $c_\varepsilon(w)$ and $t_\varepsilon(w)$.

## Source correspondence

Source: `arXiv:2405.14064v2` (`src/body.tex`, `src/appendix.tex`).

- Lemma 16 (`lem:projection`, Appendix A.5 & A.6.3): `projGapFn`,
  `existsUnique_projGapFn_eq`, `projThreshold`, `projThreshold_spec`, `projThreshold_eq`,
  `projVec`, `projVec_mem_marginRegion`, `norm_sq_sub_projVec_add_le`, `dist_projVec_le`,
  `infDist_marginRegion_eq_dist_projVec`.
- Proposition 11 (`prop:computing-stable-argmax`, Section 3.2.2 & Appendix A.3):
  `tailMassFn`, `orderStat`, `tailMassFn_orderStat_eq_prefix_sum`,
  `activeTopIdx`, `activeTopIdx_eq_max_prefix`, `activeTopCount`, `topMean`, `topSqMean`,
  `inflationCutoff`, `tailMassFn_inflationCutoff`, `sum_posPart_sub_inflationCutoff`,
  `inflationThreshold_eq_closedForm`.
- Theorem 13, Step 1 (`thm:characterize_sargmax`, Appendix A & A.5): `inflationThreshold`,
  `inflationCutoff_unique`.

## Formalization Notes

None in this module (see `InflatedArgmaxProperties.lean` and `README.md#formalization-notes` for
Step 3 of Theorem 13).
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2405_14064

/-! ### Euclidean projection onto margin cones (Lemma 16, Appendix A.6.3) -/

section MarginProjection

variable {L : ℕ}

/-- Monotone decreasing gap function
$g_{w,j}(a) = w_j - a + \sum_{k \neq j} (w_k - a)_+$ used to locate the KKT dual scalar for
projecting $w \in \mathbb{R}^L$ onto the margin cone $R_j^\varepsilon$. -/
@[expose] def projGapFn (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) (a : ℝ) : ℝ :=
  w j - a + ∑ k ∈ Finset.univ.erase j, max (w k - a) 0

/-- Unfolding formula for `projGapFn`. -/
theorem projGapFn_def (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) (a : ℝ) :
    projGapFn w j a = w j - a + ∑ k ∈ Finset.univ.erase j, max (w k - a) 0 :=
  rfl

/-- `projGapFn w j` is strictly decreasing on `ℝ`. -/
theorem strictAnti_projGapFn (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    StrictAnti (projGapFn w j) := by
  intro a₁ a₂ ha
  rw [projGapFn_def, projGapFn_def]
  have h1 : w j - a₂ < w j - a₁ := by linarith
  have h2 : ∑ k ∈ Finset.univ.erase j, max (w k - a₂) 0 ≤
      ∑ k ∈ Finset.univ.erase j, max (w k - a₁) 0 :=
    Finset.sum_le_sum fun k _ ↦ max_le_max_right 0 (by linarith)
  linarith

/-- `projGapFn w j` is continuous on `ℝ`. -/
theorem continuous_projGapFn (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    Continuous (projGapFn w j) := by
  unfold projGapFn
  fun_prop

/-- For every $w \in \mathbb{R}^L$, $j \in [L]$, and target margin $r \in \mathbb{R}$, there exists
a unique $a \in \mathbb{R}$ solving `projGapFn w j a = r`. -/
theorem existsUnique_projGapFn_eq (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) (r : ℝ) :
    ∃! a : ℝ, projGapFn w j a = r := by
  refine existsUnique_of_exists_of_unique ?_ fun a₁ a₂ h₁ h₂ ↦
    (strictAnti_projGapFn w j).injective (h₁.trans h₂.symm)
  let B : ℝ := Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ fun k ↦ |w k|
  have hB : ∀ k : Fin L, |w k| ≤ B := fun k ↦
    Finset.le_sup' (fun k ↦ |w k|) (Finset.mem_univ k)
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (w j)) (hB j)
  let alo : ℝ := -B - |r|
  let ahi : ℝ := B + |r|
  have hle : alo ≤ ahi := by
    have hr0 : 0 ≤ |r| := abs_nonneg r
    linarith
  have hlo : r ≤ projGapFn w j alo := by
    rw [projGapFn_def]
    have hwj : -B ≤ w j := (abs_le.mp (hB j)).1
    have hr : r ≤ |r| := le_abs_self r
    have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase j, max (w k - alo) 0 :=
      Finset.sum_nonneg fun k _ ↦ le_max_right _ _
    linarith
  have hhi : projGapFn w j ahi ≤ r := by
    rw [projGapFn_def]
    have hwj : w j ≤ B := (abs_le.mp (hB j)).2
    have hr : -|r| ≤ r := neg_abs_le r
    have hsum : ∑ k ∈ Finset.univ.erase j, max (w k - ahi) 0 = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ max_eq_right ?_
      have hwk : w k ≤ B := (abs_le.mp (hB k)).2
      have hr0 : 0 ≤ |r| := abs_nonneg r
      linarith
    linarith
  have hcont : ContinuousOn (fun a ↦ -projGapFn w j a) (Set.Icc alo ahi) :=
    (continuous_projGapFn w j).neg.continuousOn
  have hmem : -r ∈ Set.Icc (-projGapFn w j alo) (-projGapFn w j ahi) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc hle hcont hmem
  exact ⟨a, by linarith⟩

/-- Unique scalar $a \in \mathbb{R}$ solving $w_j = a + \varepsilon/\sqrt{2} -
\sum_{k \neq j} (w_k - a)_+$. -/
noncomputable def projThreshold (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) : ℝ :=
  Classical.choose (existsUnique_projGapFn_eq w j (ε / Real.sqrt 2)).exists

/-- Defining equation for `projThreshold`: `projGapFn w j (projThreshold ε w j) = ε / √2`. -/
theorem projThreshold_spec (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    projGapFn w j (projThreshold ε w j) = ε / Real.sqrt 2 :=
  Classical.choose_spec (existsUnique_projGapFn_eq w j (ε / Real.sqrt 2)).exists

/-- Uniqueness characterization for `projThreshold`. -/
theorem projThreshold_eq (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) {a : ℝ}
    (ha : projGapFn w j a = ε / Real.sqrt 2) :
    a = projThreshold ε w j :=
  (existsUnique_projGapFn_eq w j (ε / Real.sqrt 2)).unique ha (projThreshold_spec ε w j)

/-- Candidate Euclidean projection `v` of $w$ onto the margin cone $R_j^\varepsilon$:
$v_j = a + \varepsilon/\sqrt{2}$ and $v_k = \min(a, w_k)$ for $k \neq j$, where
$a = \mathrm{projThreshold}\, \varepsilon\, w\, j$. -/
@[expose] noncomputable def projVec (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 fun k ↦
    if k = j then projThreshold ε w j + ε / Real.sqrt 2 else min (projThreshold ε w j) (w k)

/-- Unfolding formula for `projVec`. -/
theorem projVec_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    projVec ε w j = WithLp.toLp 2 fun k ↦
      if k = j then projThreshold ε w j + ε / Real.sqrt 2
      else min (projThreshold ε w j) (w k) :=
  rfl

/-- Evaluation of `projVec` at the distinguished coordinate `j`. -/
@[simp]
theorem projVec_apply_self (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    projVec ε w j j = projThreshold ε w j + ε / Real.sqrt 2 := by
  simp [projVec_def]

/-- Evaluation of `projVec` at any coordinate `k ≠ j`. -/
@[simp]
theorem projVec_apply_ne (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) {j k : Fin L} (hk : k ≠ j) :
    projVec ε w j k = min (projThreshold ε w j) (w k) := by
  simp [projVec_def, hk]

/-- `projVec ε w j` always lies in `marginRegion ε j`. -/
theorem projVec_mem_marginRegion (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    projVec ε w j ∈ marginRegion ε j := by
  rw [mem_marginRegion_iff]
  intro ℓ hℓ
  rw [projVec_apply_self, projVec_apply_ne ε w hℓ]
  linarith [min_le_left (projThreshold ε w j) (w ℓ)]

/-- Orthogonal projection inequality onto the convex cone `marginRegion ε j`: for every
$u \in R_j^\varepsilon$, $\|w - v\|^2 + \|u - v\|^2 \le \|w - u\|^2$ where
$v = \mathrm{projVec}$. -/
theorem norm_sq_sub_projVec_add_le (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L)
    {u : EuclideanSpace ℝ (Fin L)} (hu : u ∈ marginRegion ε j) :
    ‖w - projVec ε w j‖ ^ 2 + ‖u - projVec ε w j‖ ^ 2 ≤ ‖w - u‖ ^ 2 := by
  let a := projThreshold ε w j
  let v := projVec ε w j
  let lam : Fin L → ℝ := fun k ↦ max (w k - a) 0
  have haSpec : w j - a + ∑ k ∈ Finset.univ.erase j, lam k = ε / Real.sqrt 2 :=
    projThreshold_spec ε w j
  have hvj : v j - w j = ∑ k ∈ Finset.univ.erase j, lam k := by
    change projVec ε w j j - w j = _
    rw [projVec_apply_self]
    linarith
  have hvk : ∀ k ∈ Finset.univ.erase j, v k - w k = -lam k := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    change projVec ε w j k - w k = -max (w k - a) 0
    rw [projVec_apply_ne ε w hkj]
    rcases le_total a (w k) with hak | hka
    · rw [min_eq_left hak, max_eq_left (sub_nonneg.mpr hak)]
      ring
    · rw [min_eq_right hka, max_eq_right (sub_nonpos.mpr hka)]
      ring
  have hterm : ∀ k ∈ Finset.univ.erase j,
      0 ≤ lam k * ((u j - u k) - (v j - v k)) := by
    intro k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have huk : u k + ε / Real.sqrt 2 ≤ u j := hu k hkj
    rcases le_total (w k) a with hka | hak
    · have hlam : lam k = 0 := max_eq_right (sub_nonpos.mpr hka)
      rw [hlam, zero_mul]
    · have hlam : 0 ≤ lam k := le_max_right _ _
      have hv_diff : v j - v k = ε / Real.sqrt 2 := by
        change projVec ε w j j - projVec ε w j k = ε / Real.sqrt 2
        rw [projVec_apply_self, projVec_apply_ne ε w hkj, min_eq_left hak]
        ring
      have hgap : 0 ≤ (u j - u k) - (v j - v k) := by linarith
      exact mul_nonneg hlam hgap
  have hinner : 0 ≤ ∑ k : Fin L, (v k - w k) * (u k - v k) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hvj, Finset.sum_mul]
    have hsum_eq : ∑ k ∈ Finset.univ.erase j, (v k - w k) * (u k - v k) =
        ∑ k ∈ Finset.univ.erase j, -(lam k * (u k - v k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hvk k hk]
      ring
    rw [hsum_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hrew : lam k * (u j - v j) + -(lam k * (u k - v k)) =
        lam k * ((u j - u k) - (v j - v k)) := by ring
    rw [hrew]
    exact hterm k hk
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]
  have hid : ∑ k : Fin L, (w k - u k) ^ 2 =
      (∑ k : Fin L, (w k - v k) ^ 2 + ∑ k : Fin L, (u k - v k) ^ 2) +
        2 * ∑ k : Fin L, (v k - w k) * (u k - v k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  linarith

/-- `projVec ε w j` minimizes the Euclidean distance from $w$ over all points
$u \in R_j^\varepsilon$. -/
theorem dist_projVec_le (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L)
    {u : EuclideanSpace ℝ (Fin L)} (hu : u ∈ marginRegion ε j) :
    dist w (projVec ε w j) ≤ dist w u := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm]
  have h := norm_sq_sub_projVec_add_le ε w j hu
  have hnonneg : 0 ≤ ‖u - projVec ε w j‖ ^ 2 := sq_nonneg _
  linarith

/-- The distance from $w$ to the margin cone $R_j^\varepsilon$ equals `dist w (projVec ε w j)`. -/
theorem infDist_marginRegion_eq_dist_projVec (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    Metric.infDist w (marginRegion ε j) = dist w (projVec ε w j) := by
  refine le_antisymm ?_ ?_
  · exact Metric.infDist_le_dist_of_mem (projVec_mem_marginRegion ε w j)
  · exact (Metric.le_infDist (marginRegion_nonempty ε j)).mpr fun u hu ↦ dist_projVec_le ε w j hu

end MarginProjection

/-! ### Tail mass function, order statistics, and closed-form cutoff
(Proposition 11 & Theorem 13) -/

section TailMassAndCutoff

variable {L : ℕ}

/-- Tail mass function $f_w(c) = \big(\sum_{j \in [L]} (w_j - c)_+\big)^2 +
\sum_{j \in [L]} (w_j - c)_+^2$. -/
@[expose] def tailMassFn (w : EuclideanSpace ℝ (Fin L)) (c : ℝ) : ℝ :=
  (∑ j : Fin L, max (w j - c) 0) ^ 2 + ∑ j : Fin L, (max (w j - c) 0) ^ 2

/-- Unfolding formula for `tailMassFn`. -/
theorem tailMassFn_def (w : EuclideanSpace ℝ (Fin L)) (c : ℝ) :
    tailMassFn w c =
      (∑ j : Fin L, max (w j - c) 0) ^ 2 + ∑ j : Fin L, (max (w j - c) 0) ^ 2 :=
  rfl

/-- `tailMassFn w c` is always nonnegative. -/
theorem tailMassFn_nonneg (w : EuclideanSpace ℝ (Fin L)) (c : ℝ) :
    0 ≤ tailMassFn w c := by
  rw [tailMassFn_def]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `tailMassFn w` is antitone (nonincreasing) on `ℝ`. -/
theorem tailMassFn_antitone (w : EuclideanSpace ℝ (Fin L)) :
    Antitone (tailMassFn w) := by
  intro c₁ c₂ hc
  rw [tailMassFn_def, tailMassFn_def]
  have hle : ∀ j : Fin L, max (w j - c₂) 0 ≤ max (w j - c₁) 0 := fun j ↦
    max_le_max_right 0 (by linarith)
  have hsum : ∑ j : Fin L, max (w j - c₂) 0 ≤ ∑ j : Fin L, max (w j - c₁) 0 :=
    Finset.sum_le_sum fun j _ ↦ hle j
  have hsum0 : 0 ≤ ∑ j : Fin L, max (w j - c₂) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hsum1 : 0 ≤ ∑ j : Fin L, max (w j - c₁) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hsq : ∑ j : Fin L, (max (w j - c₂) 0) ^ 2 ≤ ∑ j : Fin L, (max (w j - c₁) 0) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦
      sq_le_sq' (by linarith [le_max_right (w j - c₁) 0, le_max_right (w j - c₂) 0]) (hle j)
  exact add_le_add (sq_le_sq' (by linarith) hsum) hsq

/-- Whenever $c_1 < c_2$ and some coordinate satisfies $c_1 < w_{j_0}$, `tailMassFn w` strictly
decreases: $f_w(c_2) < f_w(c_1)$. -/
theorem tailMassFn_strictAnti_of_lt (w : EuclideanSpace ℝ (Fin L)) {c₁ c₂ : ℝ} (hc : c₁ < c₂)
    (hj₀ : ∃ j₀ : Fin L, c₁ < w j₀) :
    tailMassFn w c₂ < tailMassFn w c₁ := by
  obtain ⟨j₀, hj₀⟩ := hj₀
  rw [tailMassFn_def, tailMassFn_def]
  have hle : ∀ j : Fin L, max (w j - c₂) 0 ≤ max (w j - c₁) 0 := fun j ↦
    max_le_max_right 0 (by linarith)
  have hlt0 : max (w j₀ - c₂) 0 < max (w j₀ - c₁) 0 := by
    rw [max_eq_left (sub_pos.mpr hj₀).le]
    exact max_lt (by linarith) (sub_pos.mpr hj₀)
  have hsum_lt : ∑ j : Fin L, max (w j - c₂) 0 < ∑ j : Fin L, max (w j - c₁) 0 :=
    Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨j₀, Finset.mem_univ j₀, hlt0⟩
  have hsum0 : 0 ≤ ∑ j : Fin L, max (w j - c₂) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hsum1 : 0 ≤ ∑ j : Fin L, max (w j - c₁) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hsq : ∑ j : Fin L, (max (w j - c₂) 0) ^ 2 ≤ ∑ j : Fin L, (max (w j - c₁) 0) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦
      sq_le_sq' (by linarith [le_max_right (w j - c₁) 0, le_max_right (w j - c₂) 0]) (hle j)
  have hsq_lt : (∑ j : Fin L, max (w j - c₂) 0) ^ 2 <
      (∑ j : Fin L, max (w j - c₁) 0) ^ 2 :=
    sq_lt_sq' (by linarith) hsum_lt
  linarith

/-- `tailMassFn w c` is monotone in coordinatewise inequalities on $w$. -/
theorem tailMassFn_mono_weights {w w' : EuclideanSpace ℝ (Fin L)} (hww' : ∀ j, w j ≤ w' j)
    (c : ℝ) :
    tailMassFn w c ≤ tailMassFn w' c := by
  rw [tailMassFn_def, tailMassFn_def]
  have hle : ∀ j : Fin L, max (w j - c) 0 ≤ max (w' j - c) 0 := fun j ↦
    max_le_max_right 0 (sub_le_sub_right (hww' j) c)
  have hsum : ∑ j : Fin L, max (w j - c) 0 ≤ ∑ j : Fin L, max (w' j - c) 0 :=
    Finset.sum_le_sum fun j _ ↦ hle j
  have hsum0 : 0 ≤ ∑ j : Fin L, max (w j - c) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hsum1 : 0 ≤ ∑ j : Fin L, max (w' j - c) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hsq : ∑ j : Fin L, (max (w j - c) 0) ^ 2 ≤ ∑ j : Fin L, (max (w' j - c) 0) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦
      sq_le_sq' (by linarith [le_max_right (w' j - c) 0, le_max_right (w j - c) 0]) (hle j)
  exact add_le_add (sq_le_sq' (by linarith) hsum) hsq

/-- `tailMassFn` is invariant under coordinate permutations `permuteEuclidean`. -/
@[simp]
theorem tailMassFn_permuteEuclidean (σ : Equiv.Perm (Fin L))
    (w : EuclideanSpace ℝ (Fin L)) (c : ℝ) :
    tailMassFn (permuteEuclidean σ w) c = tailMassFn w c := by
  rw [tailMassFn_def, tailMassFn_def]
  simp only [permuteEuclidean_apply]
  congr 1
  · rw [Equiv.sum_comp σ fun j ↦ max (w j - c) 0]
  · exact Equiv.sum_comp σ fun j ↦ (max (w j - c) 0) ^ 2

/-- Order statistics $w_{[0]} \ge w_{[1]} \ge \dots \ge w_{[L-1]}$ of $w \in \mathbb{R}^L$
(0-indexed so `orderStat w i` is the `(i + 1)`-th largest coordinate). -/
@[expose] noncomputable def orderStat (w : EuclideanSpace ℝ (Fin L)) (i : Fin L) : ℝ :=
  w (Tuple.sortDesc (w : Fin L → ℝ) i)

/-- Unfolding formula for `orderStat`. -/
theorem orderStat_def (w : EuclideanSpace ℝ (Fin L)) (i : Fin L) :
    orderStat w i = w (Tuple.sortDesc (w : Fin L → ℝ) i) :=
  rfl

/-- `orderStat w` is antitone (nonincreasing): `i ≤ j → orderStat w j ≤ orderStat w i`. -/
theorem orderStat_antitone (w : EuclideanSpace ℝ (Fin L)) :
    Antitone (orderStat w) :=
  Tuple.antitone_sortDesc (w : Fin L → ℝ)

/-- `orderStat` is invariant under coordinate permutations `permuteEuclidean`. -/
@[simp]
theorem orderStat_permuteEuclidean (σ : Equiv.Perm (Fin L)) (w : EuclideanSpace ℝ (Fin L)) :
    orderStat (permuteEuclidean σ w) = orderStat w := by
  ext i
  change (fun j ↦ w (σ j)) (Tuple.sortDesc (fun j ↦ w (σ j)) i) =
    w (Tuple.sortDesc (w : Fin L → ℝ) i)
  have h1 : Antitone ((w : Fin L → ℝ) ∘ (σ * Tuple.sortDesc (fun j ↦ w (σ j)))) := by
    intro a b hab
    exact Tuple.antitone_sortDesc (fun j ↦ w (σ j)) hab
  exact congrArg (fun f : Fin L → ℝ ↦ f i) (Tuple.unique_antitone h1 (Tuple.antitone_sortDesc w))

/-- Expressing `tailMassFn w c` via the sorted order statistics `orderStat w`. -/
theorem tailMassFn_eq_sum_orderStat (w : EuclideanSpace ℝ (Fin L)) (c : ℝ) :
    tailMassFn w c =
      (∑ i : Fin L, max (orderStat w i - c) 0) ^ 2 +
        ∑ i : Fin L, (max (orderStat w i - c) 0) ^ 2 := by
  rw [tailMassFn_def]
  have h1 : ∑ j : Fin L, max (w j - c) 0 = ∑ i : Fin L, max (orderStat w i - c) 0 := by
    simp only [orderStat_def]
    exact (Equiv.sum_comp (Tuple.sortDesc (w : Fin L → ℝ)) fun j ↦ max (w j - c) 0).symm
  have h2 : ∑ j : Fin L, (max (w j - c) 0) ^ 2 = ∑ i : Fin L, (max (orderStat w i - c) 0) ^ 2 := by
    simp only [orderStat_def]
    exact (Equiv.sum_comp (Tuple.sortDesc (w : Fin L → ℝ)) fun j ↦ (max (w j - c) 0) ^ 2).symm
  rw [h1, h2]

private lemma tailMassFn_eq_quadratic_of_between (w : EuclideanSpace ℝ (Fin L)) (k : Fin L)
    {c : ℝ} (hc_le : c ≤ orderStat w k) (hgt_le : ∀ j : Fin L, k < j → orderStat w j ≤ c) :
    let m : ℝ := (k.val + 1 : ℕ)
    let a1 : ℝ := m⁻¹ * ∑ i ∈ Finset.Iic k, orderStat w i
    let a2 : ℝ := m⁻¹ * ∑ i ∈ Finset.Iic k, (orderStat w i) ^ 2
    tailMassFn w c = m * (m + 1) * (a1 - c) ^ 2 + m * (a2 - a1 ^ 2) := by
  intro m a1 a2
  rw [tailMassFn_eq_sum_orderStat]
  have hpos : ∀ i : Fin L,
      max (orderStat w i - c) 0 = if i ∈ Finset.Iic k then orderStat w i - c else 0 := by
    intro i
    split_ifs with hi
    · rw [Finset.mem_Iic] at hi
      exact max_eq_left (sub_nonneg.mpr (le_trans hc_le (orderStat_antitone w hi)))
    · rw [Finset.mem_Iic, not_le] at hi
      exact max_eq_right (sub_nonpos.mpr (hgt_le i hi))
  have hpos_sq : ∀ i : Fin L,
      (max (orderStat w i - c) 0) ^ 2 =
        if i ∈ Finset.Iic k then (orderStat w i - c) ^ 2 else 0 := by
    intro i
    rw [hpos i]
    split_ifs <;> simp
  have hsumA : ∑ i : Fin L, max (orderStat w i - c) 0 =
      ∑ i ∈ Finset.Iic k, (orderStat w i - c) := by
    simp only [hpos, Finset.sum_ite_mem, Finset.univ_inter]
  have hsumB : ∑ i : Fin L, (max (orderStat w i - c) 0) ^ 2 =
      ∑ i ∈ Finset.Iic k, (orderStat w i - c) ^ 2 := by
    simp only [hpos_sq, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsumA, hsumB]
  have hcard : (Finset.Iic k).card = k.val + 1 := Fin.card_Iic k
  have hm_ne : m ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k.val)
  have hS1 : ∑ i ∈ Finset.Iic k, orderStat w i = m * a1 := by
    dsimp [a1]
    rw [mul_inv_cancel_left₀ hm_ne]
  have hS2 : ∑ i ∈ Finset.Iic k, (orderStat w i) ^ 2 = m * a2 := by
    dsimp [a2]
    rw [mul_inv_cancel_left₀ hm_ne]
  have hsum1 : ∑ i ∈ Finset.Iic k, (orderStat w i - c) = m * (a1 - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, hS1]
    change m * a1 - m * c = m * (a1 - c)
    ring
  have hsum2 : ∑ i ∈ Finset.Iic k, (orderStat w i - c) ^ 2 =
      m * (a2 - 2 * a1 * c + c ^ 2) := by
    have hexp : ∀ i : Fin L, (orderStat w i - c) ^ 2 =
        (orderStat w i) ^ 2 - 2 * c * orderStat w i + c ^ 2 := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, hcard, nsmul_eq_mul, hS1, hS2]
    change m * a2 - 2 * c * (m * a1) + m * c ^ 2 = m * (a2 - 2 * a1 * c + c ^ 2)
    ring
  rw [hsum1, hsum2]
  ring

/-- At the $k$-th descending order statistic $w_{[k]}$, `tailMassFn w (orderStat w k)` equals the
prefix-sum expression $\big(\sum_{i \le k} (w_{[i]} - w_{[k]})\big)^2 +
\sum_{i \le k} (w_{[i]} - w_{[k]})^2$ without positive-part truncation. -/
theorem tailMassFn_orderStat_eq_prefix_sum (w : EuclideanSpace ℝ (Fin L)) (k : Fin L) :
    tailMassFn w (orderStat w k) =
      (∑ i ∈ Finset.Iic k, (orderStat w i - orderStat w k)) ^ 2 +
        ∑ i ∈ Finset.Iic k, (orderStat w i - orderStat w k) ^ 2 := by
  rw [tailMassFn_eq_sum_orderStat]
  have hpos : ∀ i : Fin L,
      max (orderStat w i - orderStat w k) 0 =
        if i ∈ Finset.Iic k then orderStat w i - orderStat w k else 0 := by
    intro i
    split_ifs with hi
    · rw [Finset.mem_Iic] at hi
      exact max_eq_left (sub_nonneg.mpr (orderStat_antitone w hi))
    · rw [Finset.mem_Iic, not_le] at hi
      exact max_eq_right (sub_nonpos.mpr (orderStat_antitone w hi.le))
  have hpos_sq : ∀ i : Fin L,
      (max (orderStat w i - orderStat w k) 0) ^ 2 =
        if i ∈ Finset.Iic k then (orderStat w i - orderStat w k) ^ 2 else 0 := by
    intro i
    rw [hpos i]
    split_ifs <;> simp
  have hsum1 : ∑ i : Fin L, max (orderStat w i - orderStat w k) 0 =
      ∑ i ∈ Finset.Iic k, (orderStat w i - orderStat w k) := by
    simp only [hpos, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum2 : ∑ i : Fin L, (max (orderStat w i - orderStat w k) 0) ^ 2 =
      ∑ i ∈ Finset.Iic k, (orderStat w i - orderStat w k) ^ 2 := by
    simp only [hpos_sq, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum1, hsum2]

section PositiveClasses

variable [NeZero L]

private lemma tailMassFn_orderStat_zero (w : EuclideanSpace ℝ (Fin L)) :
    tailMassFn w (orderStat w 0) = 0 := by
  rw [tailMassFn_eq_sum_orderStat]
  have h0 : ∀ i : Fin L, max (orderStat w i - orderStat w 0) 0 = 0 := fun i ↦
    max_eq_right (sub_nonpos.mpr (orderStat_antitone w (Fin.zero_le i)))
  simp [h0]

/-- Active 0-indexed cutoff position $\hat{k}_{\mathrm{idx}}(w) \in \mathrm{Fin}\, L$ maximizing
$k$ subject to $f_w(w_{[k]}) \le \varepsilon^2$. -/
@[expose] noncomputable def activeTopIdx (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) : Fin L :=
  (Finset.univ.filter fun k : Fin L ↦ tailMassFn w (orderStat w k) ≤ ε ^ 2).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
      rw [tailMassFn_orderStat_zero]
      exact sq_nonneg ε⟩⟩

/-- Unfolding formula for `activeTopIdx`. -/
theorem activeTopIdx_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    activeTopIdx ε w =
      (Finset.univ.filter fun k : Fin L ↦ tailMassFn w (orderStat w k) ≤ ε ^ 2).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
          rw [tailMassFn_orderStat_zero]
          exact sq_nonneg ε⟩⟩ :=
  rfl

/-- Prefix-sum characterization of `activeTopIdx ε w` as the largest index $k \in \mathrm{Fin}\, L$
satisfying $\big(\sum_{i \le k} (w_{[i]} - w_{[k]})\big)^2 +
\sum_{i \le k} (w_{[i]} - w_{[k]})^2 \le \varepsilon^2$. -/
theorem activeTopIdx_eq_max_prefix (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    activeTopIdx ε w =
      (Finset.univ.filter fun k : Fin L ↦
        (∑ i ∈ Finset.Iic k, (orderStat w i - orderStat w k)) ^ 2 +
          ∑ i ∈ Finset.Iic k, (orderStat w i - orderStat w k) ^ 2 ≤ ε ^ 2).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
          rw [← tailMassFn_orderStat_eq_prefix_sum, tailMassFn_orderStat_zero]
          exact sq_nonneg ε⟩⟩ := by
  have hfilter :
      (Finset.univ.filter fun k : Fin L ↦ tailMassFn w (orderStat w k) ≤ ε ^ 2) =
        Finset.univ.filter fun k : Fin L ↦
          (∑ i ∈ Finset.Iic k, (orderStat w i - orderStat w k)) ^ 2 +
            ∑ i ∈ Finset.Iic k, (orderStat w i - orderStat w k) ^ 2 ≤ ε ^ 2 := by
    ext k
    simp [tailMassFn_orderStat_eq_prefix_sum]
  simp only [activeTopIdx_def, hfilter]

/-- Active top-index count $\hat{k}(w) \in \{1, \dots, L\}$, equal to the number of top
coordinates exceeding $c_\varepsilon(w)$. -/
@[expose] noncomputable def activeTopCount (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) : ℕ :=
  (activeTopIdx ε w).val + 1

/-- Unfolding formula for `activeTopCount`. -/
theorem activeTopCount_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    activeTopCount ε w = (activeTopIdx ε w).val + 1 :=
  rfl

/-- `activeTopCount ε w` is always at least `1`. -/
theorem one_le_activeTopCount (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    1 ≤ activeTopCount ε w :=
  Nat.succ_le_succ (Nat.zero_le _)

/-- `activeTopCount ε w` is at most `L`. -/
theorem activeTopCount_le (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    activeTopCount ε w ≤ L :=
  (activeTopIdx ε w).isLt

/-- Mean $\hat{A}_1(w) = \frac{1}{\hat{k}(w)} \sum_{\ell=1}^{\hat{k}(w)} w_{[\ell]}$ of the top
$\hat{k}(w)$ coordinates of $w$. -/
@[expose] noncomputable def topMean (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) : ℝ :=
  (activeTopCount ε w : ℝ)⁻¹ * ∑ i ∈ Finset.Iic (activeTopIdx ε w), orderStat w i

/-- Unfolding formula for `topMean`. -/
theorem topMean_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    topMean ε w =
      (activeTopCount ε w : ℝ)⁻¹ * ∑ i ∈ Finset.Iic (activeTopIdx ε w), orderStat w i :=
  rfl

/-- Second moment $\hat{A}_2(w) = \frac{1}{\hat{k}(w)} \sum_{\ell=1}^{\hat{k}(w)} w_{[\ell]}^2$ of
the top $\hat{k}(w)$ coordinates of $w$. -/
@[expose] noncomputable def topSqMean (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) : ℝ :=
  (activeTopCount ε w : ℝ)⁻¹ * ∑ i ∈ Finset.Iic (activeTopIdx ε w), (orderStat w i) ^ 2

/-- Unfolding formula for `topSqMean`. -/
theorem topSqMean_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    topSqMean ε w =
      (activeTopCount ε w : ℝ)⁻¹ * ∑ i ∈ Finset.Iic (activeTopIdx ε w), (orderStat w i) ^ 2 :=
  rfl

/-- Unique cutoff scalar $c_\varepsilon(w)$ solving
$\big(\sum_{j \in [L]} (w_j - c)_+\big)^2 + \sum_{j \in [L]} (w_j - c)_+^2 = \varepsilon^2$,
defined via the closed-form quadratic formula over the top $\hat{k}(w)$ order statistics. -/
@[expose] noncomputable def inflationCutoff (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) : ℝ :=
  topMean ε w -
    Real.sqrt
      ((ε ^ 2 / (activeTopCount ε w : ℝ) + (topMean ε w) ^ 2 - topSqMean ε w) /
        ((activeTopCount ε w : ℝ) + 1))

/-- Unfolding formula for `inflationCutoff`. -/
theorem inflationCutoff_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    inflationCutoff ε w =
      topMean ε w -
        Real.sqrt
          ((ε ^ 2 / (activeTopCount ε w : ℝ) + (topMean ε w) ^ 2 - topSqMean ε w) /
            ((activeTopCount ε w : ℝ) + 1)) :=
  rfl

/-- Cutoff threshold $t_\varepsilon(w) = c_\varepsilon(w) + \varepsilon/\sqrt{2} -
\sum_{j \in [L]} (w_j - c_\varepsilon(w))_+$. -/
@[expose] noncomputable def inflationThreshold (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) : ℝ :=
  inflationCutoff ε w + ε / Real.sqrt 2 - ∑ j : Fin L, max (w j - inflationCutoff ε w) 0

/-- Unfolding formula for `inflationThreshold`. -/
theorem inflationThreshold_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    inflationThreshold ε w =
      inflationCutoff ε w + ε / Real.sqrt 2 - ∑ j : Fin L, max (w j - inflationCutoff ε w) 0 :=
  rfl

private lemma tailMassFn_activeTopIdx_le (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    tailMassFn w (orderStat w (activeTopIdx ε w)) ≤ ε ^ 2 := by
  have hmem := Finset.max'_mem
    (Finset.univ.filter fun k : Fin L ↦ tailMassFn w (orderStat w k) ≤ ε ^ 2)
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by
      rw [tailMassFn_orderStat_zero]
      exact sq_nonneg ε⟩⟩
  exact (Finset.mem_filter.mp hmem).2

private lemma activeTopIdx_lt_imp_lt_tailMassFn (ε : ℝ) (w : EuclideanSpace ℝ (Fin L))
    {j : Fin L} (hj : activeTopIdx ε w < j) :
    ε ^ 2 < tailMassFn w (orderStat w j) := by
  by_contra! hle
  have hmem : j ∈ Finset.univ.filter fun k : Fin L ↦ tailMassFn w (orderStat w k) ≤ ε ^ 2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
  exact hj.not_ge (Finset.le_max' _ j hmem)

private lemma topMean_sub_orderStat_nonneg (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    0 ≤ topMean ε w - orderStat w (activeTopIdx ε w) := by
  let k := activeTopIdx ε w
  let m : ℝ := (activeTopCount ε w : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (one_le_activeTopCount ε w)
  have hm_eq : ((k.val + 1 : ℕ) : ℝ) = m := rfl
  have hsum : ∑ _i ∈ Finset.Iic k, orderStat w k = m * orderStat w k := by
    rw [Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, hm_eq]
  have hle : ∑ _i ∈ Finset.Iic k, orderStat w k ≤ ∑ i ∈ Finset.Iic k, orderStat w i :=
    Finset.sum_le_sum fun i hi ↦ orderStat_antitone w (Finset.mem_Iic.mp hi)
  rw [sub_nonneg, ← mul_le_mul_iff_right₀ hm, ← hsum, topMean_def,
    mul_inv_cancel_left₀ hm.ne']
  exact hle

private lemma discriminant_nonneg_and_cutoff_le (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    0 ≤ (ε ^ 2 / (activeTopCount ε w : ℝ) + (topMean ε w) ^ 2 - topSqMean ε w) /
      ((activeTopCount ε w : ℝ) + 1) ∧
    inflationCutoff ε w ≤ orderStat w (activeTopIdx ε w) := by
  let k := activeTopIdx ε w
  let m : ℝ := (activeTopCount ε w : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (one_le_activeTopCount ε w)
  have hquad := tailMassFn_eq_quadratic_of_between w k (le_refl (orderStat w k))
    fun j hj ↦ orderStat_antitone w hj.le
  change tailMassFn w (orderStat w k) =
    m * (m + 1) * (topMean ε w - orderStat w k) ^ 2 + m * (topSqMean ε w - (topMean ε w) ^ 2)
    at hquad
  have hle : tailMassFn w (orderStat w k) ≤ ε ^ 2 := tailMassFn_activeTopIdx_le ε w
  have hbound : (topMean ε w - orderStat w k) ^ 2 ≤
      (ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w) / (m + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : m * ((topMean ε w - orderStat w k) ^ 2 * (m + 1)) ≤
        m * (ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w) := by
      have h1 : m * (ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w) =
          ε ^ 2 - m * (topSqMean ε w - (topMean ε w) ^ 2) := by
        field_simp [hm.ne']
        ring
      linarith
    exact (mul_le_mul_iff_right₀ hm).mp hmul
  have hdisc : 0 ≤ (ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w) / (m + 1) :=
    le_trans (sq_nonneg _) hbound
  refine ⟨hdisc, ?_⟩
  rw [inflationCutoff_def, sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  have hnonneg := topMean_sub_orderStat_nonneg ε w
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hbound

private lemma orderStat_lt_cutoff_of_gt (ε : ℝ) (w : EuclideanSpace ℝ (Fin L))
    {j : Fin L} (hj : activeTopIdx ε w < j) :
    orderStat w j < inflationCutoff ε w := by
  let k := activeTopIdx ε w
  let m : ℝ := (activeTopCount ε w : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (one_le_activeTopCount ε w)
  let k' : Fin L := ⟨k.val + 1, lt_of_le_of_lt hj j.isLt⟩
  have hk_lt_k' : k < k' := Nat.lt_succ_self k.val
  have hk'_le_j : k' ≤ j := hj
  have hquad := tailMassFn_eq_quadratic_of_between w k (orderStat_antitone w hk_lt_k'.le)
    fun i hi ↦ orderStat_antitone w (Nat.succ_le_of_lt hi)
  change tailMassFn w (orderStat w k') =
    m * (m + 1) * (topMean ε w - orderStat w k') ^ 2 + m * (topSqMean ε w - (topMean ε w) ^ 2)
    at hquad
  have hlt : ε ^ 2 < tailMassFn w (orderStat w k') := activeTopIdx_lt_imp_lt_tailMassFn ε w hk_lt_k'
  have hbound : (ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w) / (m + 1) <
      (topMean ε w - orderStat w k') ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hmul : m * (ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w) <
        m * ((topMean ε w - orderStat w k') ^ 2 * (m + 1)) := by
      have h1 : m * (ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w) =
          ε ^ 2 - m * (topSqMean ε w - (topMean ε w) ^ 2) := by
        field_simp [hm.ne']
        ring
      linarith
    exact (mul_lt_mul_iff_right₀ hm).mp hmul
  have hnonneg : 0 ≤ topMean ε w - orderStat w k' :=
    le_trans (topMean_sub_orderStat_nonneg ε w)
      (sub_le_sub_left (orderStat_antitone w hk_lt_k'.le) _)
  have hsqrt_lt : Real.sqrt ((ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w) / (m + 1)) <
      topMean ε w - orderStat w k' := by
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_lt_sqrt (discriminant_nonneg_and_cutoff_le ε w).1 hbound
  have hk'_lt : orderStat w k' < inflationCutoff ε w := by
    rw [inflationCutoff_def]
    linarith
  exact lt_of_le_of_lt (orderStat_antitone w hk'_le_j) hk'_lt

/-- `inflationCutoff ε w` solves the tail-mass equation $f_w(c) = \varepsilon^2$. -/
theorem tailMassFn_inflationCutoff (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    tailMassFn w (inflationCutoff ε w) = ε ^ 2 := by
  let k := activeTopIdx ε w
  let m : ℝ := (activeTopCount ε w : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (one_le_activeTopCount ε w)
  obtain ⟨hdisc, hle⟩ := discriminant_nonneg_and_cutoff_le ε w
  have hlt : ∀ j : Fin L, k < j → orderStat w j ≤ inflationCutoff ε w := fun j hj ↦
    (orderStat_lt_cutoff_of_gt ε w hj).le
  have hquad := tailMassFn_eq_quadratic_of_between w k hle hlt
  change tailMassFn w (inflationCutoff ε w) =
    m * (m + 1) * (topMean ε w - inflationCutoff ε w) ^ 2 +
      m * (topSqMean ε w - (topMean ε w) ^ 2) at hquad
  have hdiff : topMean ε w - inflationCutoff ε w =
      Real.sqrt ((ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w) / (m + 1)) := by
    rw [inflationCutoff_def]
    ring
  rw [hquad, hdiff, Real.sq_sqrt hdisc, mul_assoc,
    mul_div_cancel₀ _ (show m + 1 ≠ 0 by positivity)]
  have hm_ne : (activeTopCount ε w : ℝ) ≠ 0 := hm.ne'
  dsimp only [m]
  field_simp [hm_ne]
  ring

/-- For $\varepsilon \neq 0$, `inflationCutoff ε w` is the unique $c \in \mathbb{R}$ solving
`tailMassFn w c = ε ^ 2`. -/
theorem inflationCutoff_unique {ε : ℝ} (hε : ε ≠ 0) (w : EuclideanSpace ℝ (Fin L)) {c : ℝ}
    (hc : tailMassFn w c = ε ^ 2) :
    c = inflationCutoff ε w := by
  rcases lt_trichotomy c (inflationCutoff ε w) with hlt | rfl | hgt
  · have hpos : 0 < tailMassFn w c := by rw [hc]; exact sq_pos_of_ne_zero hε
    have hex : ∃ j₀ : Fin L, c < w j₀ := by
      by_contra! hle
      have hzero : tailMassFn w c = 0 := by
        rw [tailMassFn_def]
        have h0 : ∀ j : Fin L, max (w j - c) 0 = 0 := fun j ↦
          max_eq_right (sub_nonpos.mpr (hle j))
        simp [h0]
      linarith
    have hstrict := tailMassFn_strictAnti_of_lt w hlt hex
    rw [hc, tailMassFn_inflationCutoff] at hstrict
    exact absurd hstrict (lt_irrefl _)
  · rfl
  · have hpos : 0 < tailMassFn w (inflationCutoff ε w) := by
      rw [tailMassFn_inflationCutoff]
      exact sq_pos_of_ne_zero hε
    have hex : ∃ j₀ : Fin L, inflationCutoff ε w < w j₀ := by
      by_contra! hle
      have hzero : tailMassFn w (inflationCutoff ε w) = 0 := by
        rw [tailMassFn_def]
        have h0 : ∀ j : Fin L, max (w j - inflationCutoff ε w) 0 = 0 := fun j ↦
          max_eq_right (sub_nonpos.mpr (hle j))
        simp [h0]
      linarith
    have hstrict := tailMassFn_strictAnti_of_lt w hgt hex
    rw [hc, tailMassFn_inflationCutoff] at hstrict
    exact absurd hstrict (lt_irrefl _)

/-- Positive excess mass above `inflationCutoff ε w`:
$\sum_{j \in [L]} (w_j - c_\varepsilon(w))_+ = \hat{k}(w)(\hat{A}_1(w) - c_\varepsilon(w))$. -/
theorem sum_posPart_sub_inflationCutoff (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    ∑ j : Fin L, max (w j - inflationCutoff ε w) 0 =
      (activeTopCount ε w : ℝ) * (topMean ε w - inflationCutoff ε w) := by
  let k := activeTopIdx ε w
  let c := inflationCutoff ε w
  have hle : c ≤ orderStat w k := (discriminant_nonneg_and_cutoff_le ε w).2
  have hlt : ∀ j : Fin L, k < j → orderStat w j ≤ c := fun j hj ↦
    (orderStat_lt_cutoff_of_gt ε w hj).le
  rw [← Equiv.sum_comp (Tuple.sortDesc (w : Fin L → ℝ)) fun j ↦ max (w j - c) 0]
  simp only [← orderStat_def]
  have hpos : ∀ i : Fin L,
      max (orderStat w i - c) 0 = if i ∈ Finset.Iic k then orderStat w i - c else 0 := by
    intro i
    split_ifs with hi
    · rw [Finset.mem_Iic] at hi
      exact max_eq_left (sub_nonneg.mpr (le_trans hle (orderStat_antitone w hi)))
    · rw [Finset.mem_Iic, not_le] at hi
      exact max_eq_right (sub_nonpos.mpr (hlt i hi))
  simp_rw [hpos, ← Finset.sum_filter, Finset.filter_univ_mem]
  have hcard : (Finset.Iic k).card = activeTopCount ε w := Fin.card_Iic k
  have hm_ne : (activeTopCount ε w : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (one_le_activeTopCount ε w))
  have hS1 : ∑ i ∈ Finset.Iic k, orderStat w i = (activeTopCount ε w : ℝ) * topMean ε w := by
    rw [topMean_def, mul_inv_cancel_left₀ hm_ne]
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, hS1]
  change (activeTopCount ε w : ℝ) * topMean ε w - (activeTopCount ε w : ℝ) * c =
    (activeTopCount ε w : ℝ) * (topMean ε w - c)
  ring

/-- Closed-form order-statistic expression for the cutoff threshold:
$t_\varepsilon(w) = \frac{\varepsilon}{\sqrt{2}} + \hat{A}_1(w) -
\sqrt{\hat{k}(w) + 1} \sqrt{\frac{\varepsilon^2}{\hat{k}(w)} + \hat{A}_1(w)^2 - \hat{A}_2(w)}$. -/
theorem inflationThreshold_eq_closedForm (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    inflationThreshold ε w =
      ε / Real.sqrt 2 + topMean ε w -
        Real.sqrt ((activeTopCount ε w : ℝ) + 1) *
          Real.sqrt (ε ^ 2 / (activeTopCount ε w : ℝ) + (topMean ε w) ^ 2 - topSqMean ε w) := by
  let m : ℝ := (activeTopCount ε w : ℝ)
  let Δ : ℝ := ε ^ 2 / m + (topMean ε w) ^ 2 - topSqMean ε w
  have hm1 : 0 < m + 1 := by positivity
  have hdisc : 0 ≤ Δ / (m + 1) := (discriminant_nonneg_and_cutoff_le ε w).1
  have hΔ : 0 ≤ Δ := by
    have h1 := mul_nonneg hdisc hm1.le
    rwa [div_mul_cancel₀ _ hm1.ne'] at h1
  rw [inflationThreshold_def, sum_posPart_sub_inflationCutoff]
  have hlin : inflationCutoff ε w + ε / Real.sqrt 2 -
      m * (topMean ε w - inflationCutoff ε w) =
      ε / Real.sqrt 2 + topMean ε w - (m + 1) * (topMean ε w - inflationCutoff ε w) := by
    ring
  rw [hlin]
  have hdiff : topMean ε w - inflationCutoff ε w = Real.sqrt (Δ / (m + 1)) := by
    rw [inflationCutoff_def]
    ring
  rw [hdiff]
  have hsqrt_mul : (m + 1) * Real.sqrt (Δ / (m + 1)) = Real.sqrt (m + 1) * Real.sqrt Δ := by
    rw [Real.sqrt_div hΔ, ← mul_div_assoc, div_eq_mul_inv]
    calc
      (m + 1) * Real.sqrt Δ * (Real.sqrt (m + 1))⁻¹
        = Real.sqrt Δ * ((Real.sqrt (m + 1) * Real.sqrt (m + 1)) * (Real.sqrt (m + 1))⁻¹) := by
            rw [Real.mul_self_sqrt hm1.le]
            ring
      _ = Real.sqrt Δ * Real.sqrt (m + 1) := by
            rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hm1), mul_one]
      _ = Real.sqrt (m + 1) * Real.sqrt Δ := mul_comm _ _
  rw [hsqrt_mul]

/-- `inflationCutoff` is invariant under coordinate permutations `permuteEuclidean`. -/
@[simp]
theorem inflationCutoff_permuteEuclidean {ε : ℝ} (hε : ε ≠ 0) (σ : Equiv.Perm (Fin L))
    (w : EuclideanSpace ℝ (Fin L)) :
    inflationCutoff ε (permuteEuclidean σ w) = inflationCutoff ε w := by
  refine (inflationCutoff_unique hε (permuteEuclidean σ w) ?_).symm
  rw [tailMassFn_permuteEuclidean, tailMassFn_inflationCutoff]

/-- `inflationThreshold` is invariant under coordinate permutations `permuteEuclidean`. -/
@[simp]
theorem inflationThreshold_permuteEuclidean {ε : ℝ} (hε : ε ≠ 0) (σ : Equiv.Perm (Fin L))
    (w : EuclideanSpace ℝ (Fin L)) :
    inflationThreshold ε (permuteEuclidean σ w) = inflationThreshold ε w := by
  rw [inflationThreshold_def, inflationThreshold_def, inflationCutoff_permuteEuclidean hε]
  congr 1
  simp only [permuteEuclidean_apply]
  exact Equiv.sum_comp σ fun j ↦ max (w j - inflationCutoff ε w) 0

end PositiveClasses

end TailMassAndCutoff

end Papers.arxiv_2405_14064

