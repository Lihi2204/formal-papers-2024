module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake A. Soloff, Rina Foygel Barber, Rebecca Willett, "Building a stable classifier with the
inflated argmax", arXiv:2405.14064 (v1), https://arxiv.org/abs/2405.14064. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2405_14064.ProjectionAndCutoff
public import Papers.arxiv_2405_14064.StabilityFramework

/-!
# Characterization, Closed-Form Computation, and Properties of the Inflated Argmax

Formalizes the threshold characterization, closed-form order-statistic formula, and structural
properties of the $\varepsilon$-inflated argmax from Soloff, Barber, and Willett
(`arXiv:2405.14064v1`).

## Main declarations

- `inflationThreshold_le_inflationCutoff`, `mem_inflatedArgmax_iff_threshold_lt`,
  `inflatedArgmax_eq_setOf_gt_threshold`: threshold characterization
  $\argmax^\varepsilon(w) = \{j \in [L] : t_\varepsilon(w) < w_j\}$ and $t_\varepsilon(w) \le
  c_\varepsilon(w)$.
- `inflationCutoff_mono_weights`, `inflationThreshold_mono_weights`: coordinatewise monotonicity of
  $c_\varepsilon(w)$ and $t_\varepsilon(w)$ in $w$.
- `inflationCutoff_strictAntiOn_pos`, `inflationThreshold_antiOn_pos`,
  `exists_counterexample_theorem12_eps_nondecreasing`: repaired antitone dependence of
  $c_\varepsilon(w)$ and $t_\varepsilon(w)$ in $\varepsilon > 0$ together with a simplex
  counterexample to the reversed monotonicity statement.
- `inflatedArgmax_eq_closedForm`: closed-form order-statistic formula for $\argmax^\varepsilon(w)$.
- `argmaxSet_subset_inflatedArgmax`, `iInter_inflatedArgmax_eq_argmaxSet`,
  `inflatedArgmax_mono_eps`, `mem_inflatedArgmax_of_le`, `permuteEuclidean_mem_inflatedArgmax_iff`,
  `isPermInvariantRule_inflatedArgmax`: inclusion/intersection with $\argmax(w)$, monotonicity in
  $\varepsilon$ and $w$, and permutation equivariance.

## Source correspondence

Source: `arXiv:2405.14064v1` (`src/body.tex`, `src/appendix.tex`).

- Theorem 12 (`\label{thm:characterize_sargmax}`, Appendix A & A.5):
  `inflationThreshold_le_inflationCutoff`, `mem_inflatedArgmax_iff_threshold_lt`,
  `inflatedArgmax_eq_setOf_gt_threshold`, `inflationCutoff_mono_weights`,
  `inflationThreshold_mono_weights`, `inflationCutoff_strictAntiOn_pos`,
  `inflationThreshold_antiOn_pos`, `exists_counterexample_theorem12_eps_nondecreasing`.
- Proposition 10 (`\label{prop:computing-stable-argmax}`, Section 3.2.2 & Appendix A.3):
  `inflatedArgmax_eq_closedForm`.
- Proposition 9 (`\label{prop:properties}`, Section 3.2.2 & Appendix A.2):
  `argmaxSet_subset_inflatedArgmax`, `iInter_inflatedArgmax_eq_argmaxSet`,
  `inflatedArgmax_mono_eps`, `mem_inflatedArgmax_of_le`, `permuteEuclidean_mem_inflatedArgmax_iff`,
  `isPermInvariantRule_inflatedArgmax`.

## Formalization Notes

Theorem 12 (`\label{thm:characterize_sargmax}`, `src/appendix.tex`, lines 12–13 and 129) writes
that $t_\varepsilon(w)$ and $c_\varepsilon(w)$ are nondecreasing in $\varepsilon$, whereas Step 3
(`src/appendix.tex`, lines 127–128) and Proposition 9(2) require them to be nonincreasing
(antitone) in $\varepsilon > 0$. `exists_counterexample_theorem12_eps_nondecreasing` disproves
nondecreasingness on $w = (1/2, 1/2) \in \Delta_1$, and `inflationCutoff_strictAntiOn_pos` and
`inflationThreshold_antiOn_pos` prove the sharp decreasing/antitone statements (see
`README.md#formalization-notes`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2405_14064

section AuxiliaryAlgebra

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) :
    ∑ i ∈ s, (u i) ^ 2 ≤ (∑ i ∈ s, u i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
      have hus : ∀ i ∈ s, 0 ≤ u i := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
      have hsum : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg hus
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ih' := ih hus
      nlinarith

end AuxiliaryAlgebra

section CharacterizeInflatedArgmax

variable {L : ℕ} [NeZero L]

/-- For every $\varepsilon \in \mathbb{R}$ and $w \in \mathbb{R}^L$, the threshold never exceeds
the cutoff: $t_\varepsilon(w) \le c_\varepsilon(w)$. -/
theorem inflationThreshold_le_inflationCutoff (ε : ℝ) (w : EuclideanSpace ℝ (Fin L)) :
    inflationThreshold ε w ≤ inflationCutoff ε w := by
  rw [inflationThreshold_def]
  let S₁ : ℝ := ∑ j : Fin L, max (w j - inflationCutoff ε w) 0
  let S₂ : ℝ := ∑ j : Fin L, (max (w j - inflationCutoff ε w) 0) ^ 2
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hS₂ : S₂ ≤ S₁ ^ 2 := sum_sq_le_sq_sum Finset.univ _ fun j _ ↦ le_max_right _ _
  have htail : S₁ ^ 2 + S₂ = ε ^ 2 := tailMassFn_inflationCutoff ε w
  have hsq : ε ^ 2 ≤ 2 * S₁ ^ 2 := by linarith
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hdiv : (ε / Real.sqrt 2) ^ 2 ≤ S₁ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hle : ε / Real.sqrt 2 ≤ S₁ := by
    rcases le_total ε 0 with hε0 | hε0
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg hε0 hsqrt2.le) hS₁
    · exact (sq_le_sq₀ (div_nonneg hε0 hsqrt2.le) hS₁).mp hdiv
  change inflationCutoff ε w + ε / Real.sqrt 2 - S₁ ≤ inflationCutoff ε w
  linarith

/-- For any $\varepsilon > 0$ and $w \in \mathbb{R}^L$, $j \in \argmax^\varepsilon(w)$ if and only
if $t_\varepsilon(w) < w_j$. -/
theorem mem_inflatedArgmax_iff_threshold_lt {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    j ∈ inflatedArgmax ε w ↔ inflationThreshold ε w < w j := by
  let c := inflationCutoff ε w
  let t := inflationThreshold ε w
  have htc : t ≤ c := inflationThreshold_le_inflationCutoff ε w
  have htail : tailMassFn w c = ε ^ 2 := tailMassFn_inflationCutoff ε w
  constructor
  · intro hj
    by_contra! hwj
    have hwjc : w j ≤ c := le_trans hwj htc
    have hmaxj : max (w j - c) 0 = 0 := max_eq_right (sub_nonpos.mpr hwjc)
    let a := projThreshold ε w j
    let v := projVec ε w j
    let hfun : ℝ → ℝ := fun x ↦ x + ε / Real.sqrt 2 - ∑ k ∈ Finset.univ.erase j, max (w k - x) 0
    have ha_eq : hfun a = w j := by
      have hspec : w j - a + ∑ k ∈ Finset.univ.erase j, max (w k - a) 0 = ε / Real.sqrt 2 :=
        projThreshold_spec ε w j
      dsimp [hfun]
      linarith
    have hc_eq : hfun c = t := by
      have hsum_eq : ∑ k : Fin L, max (w k - c) 0 =
          ∑ k ∈ Finset.univ.erase j, max (w k - c) 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hmaxj, zero_add]
      change c + ε / Real.sqrt 2 - ∑ k ∈ Finset.univ.erase j, max (w k - c) 0 =
        c + ε / Real.sqrt 2 - ∑ k : Fin L, max (w k - c) 0
      rw [hsum_eq]
    have ha_le_c : a ≤ c := by
      by_contra! hca
      have hsum_le : ∑ k ∈ Finset.univ.erase j, max (w k - a) 0 ≤
          ∑ k ∈ Finset.univ.erase j, max (w k - c) 0 :=
        Finset.sum_le_sum fun k _ ↦ max_le_max_right 0 (by linarith)
      have hlt : hfun c < hfun a := by
        dsimp [hfun]
        linarith
      linarith
    have hdist_sq : dist w v ^ 2 =
        (∑ k ∈ Finset.univ.erase j, max (w k - a) 0) ^ 2 +
          ∑ k ∈ Finset.univ.erase j, (max (w k - a) 0) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hspec : w j - a + ∑ k ∈ Finset.univ.erase j, max (w k - a) 0 = ε / Real.sqrt 2 :=
        projThreshold_spec ε w j
      have hj_term : dist (w j) (v j) ^ 2 =
          (∑ k ∈ Finset.univ.erase j, max (w k - a) 0) ^ 2 := by
        rw [Real.dist_eq, sq_abs]
        have hvj : v j = a + ε / Real.sqrt 2 := projVec_apply_self ε w j
        rw [hvj]
        have hdiff : w j - (a + ε / Real.sqrt 2) =
            -(∑ k ∈ Finset.univ.erase j, max (w k - a) 0) := by linarith
        rw [hdiff, neg_sq]
      have hk_sum : ∑ k ∈ Finset.univ.erase j, dist (w k) (v k) ^ 2 =
          ∑ k ∈ Finset.univ.erase j, (max (w k - a) 0) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        rw [Real.dist_eq, sq_abs]
        have hvk : v k = min a (w k) := projVec_apply_ne ε w hkj
        rw [hvk]
        rcases le_total a (w k) with hak | hka
        · rw [min_eq_left hak, max_eq_left (sub_nonneg.mpr hak)]
        · rw [min_eq_right hka, max_eq_right (sub_nonpos.mpr hka), sub_self]
      rw [hj_term, hk_sum]
    have hle_sum : ∑ k ∈ Finset.univ.erase j, max (w k - c) 0 ≤
        ∑ k ∈ Finset.univ.erase j, max (w k - a) 0 :=
      Finset.sum_le_sum fun k _ ↦ max_le_max_right 0 (by linarith)
    have hsum_c0 : 0 ≤ ∑ k ∈ Finset.univ.erase j, max (w k - c) 0 :=
      Finset.sum_nonneg fun k _ ↦ le_max_right _ _
    have hsum_a0 : 0 ≤ ∑ k ∈ Finset.univ.erase j, max (w k - a) 0 :=
      Finset.sum_nonneg fun k _ ↦ le_max_right _ _
    have hsq1 : (∑ k ∈ Finset.univ.erase j, max (w k - c) 0) ^ 2 ≤
        (∑ k ∈ Finset.univ.erase j, max (w k - a) 0) ^ 2 :=
      sq_le_sq' (by linarith) hle_sum
    have hsq2 : ∑ k ∈ Finset.univ.erase j, (max (w k - c) 0) ^ 2 ≤
        ∑ k ∈ Finset.univ.erase j, (max (w k - a) 0) ^ 2 := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_le : max (w k - c) 0 ≤ max (w k - a) 0 := max_le_max_right 0 (by linarith)
      exact sq_le_sq' (by linarith [le_max_right (w k - c) 0, le_max_right (w k - a) 0]) hk_le
    have htail_erase : (∑ k ∈ Finset.univ.erase j, max (w k - c) 0) ^ 2 +
        ∑ k ∈ Finset.univ.erase j, (max (w k - c) 0) ^ 2 = ε ^ 2 := by
      rw [tailMassFn_def] at htail
      have hs1 : ∑ k : Fin L, max (w k - c) 0 =
          ∑ k ∈ Finset.univ.erase j, max (w k - c) 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hmaxj, zero_add]
      have hs2 : ∑ k : Fin L, (max (w k - c) 0) ^ 2 =
          ∑ k ∈ Finset.univ.erase j, (max (w k - c) 0) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hmaxj]
        ring
      rw [← hs1, ← hs2]
      exact htail
    have hdist_ge_sq : ε ^ 2 ≤ dist w v ^ 2 := by
      rw [hdist_sq]
      linarith
    have hdist_ge : ε ≤ dist w v := (sq_le_sq₀ hε.le dist_nonneg).mp hdist_ge_sq
    rw [inflatedArgmax_def, Set.mem_ofPred_eq, infDist_marginRegion_eq_dist_projVec] at hj
    exact hj.not_ge hdist_ge
  · intro hwj
    let v : EuclideanSpace ℝ (Fin L) :=
      WithLp.toLp 2 fun k ↦ if k = j then max (c + ε / Real.sqrt 2) (w j) else min c (w k)
    have hv_mem : v ∈ marginRegion ε j := by
      rw [mem_marginRegion_iff]
      intro ℓ hℓ
      have hvℓ : v ℓ = min c (w ℓ) := by simp [v, hℓ]
      have hvj : v j = max (c + ε / Real.sqrt 2) (w j) := by simp [v]
      rw [hvℓ, hvj]
      linarith [min_le_left c (w ℓ), le_max_left (c + ε / Real.sqrt 2) (w j)]
    have hterm_lt : (max (c + ε / Real.sqrt 2 - w j) 0) ^ 2 <
        (c + ε / Real.sqrt 2 - t) ^ 2 := by
      have hsqrt2 : (0 : ℝ) < ε / Real.sqrt 2 := div_pos hε (by positivity)
      have hpos_t : 0 < c + ε / Real.sqrt 2 - t := by linarith
      have hlt_abs : max (c + ε / Real.sqrt 2 - w j) 0 < c + ε / Real.sqrt 2 - t :=
        max_lt (by linarith) hpos_t
      exact sq_lt_sq' (by linarith [le_max_right (c + ε / Real.sqrt 2 - w j) 0]) hlt_abs
    have hdist_lt_sq : dist w v ^ 2 < ε ^ 2 := by
      have hdist_eq : dist w v ^ 2 =
          dist (w j) (v j) ^ 2 + ∑ k ∈ Finset.univ.erase j, dist (w k) (v k) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hj_term : dist (w j) (v j) ^ 2 = (max (c + ε / Real.sqrt 2 - w j) 0) ^ 2 := by
        have hvj : v j = max (c + ε / Real.sqrt 2) (w j) := by simp [v]
        rw [Real.dist_eq, sq_abs, hvj]
        rcases le_total (c + ε / Real.sqrt 2) (w j) with hle | hge
        · rw [max_eq_right hle, max_eq_right (sub_nonpos.mpr hle), sub_self]
        · rw [max_eq_left hge, max_eq_left (sub_nonneg.mpr hge)]
          ring
      have hk_sum : ∑ k ∈ Finset.univ.erase j, dist (w k) (v k) ^ 2 =
          ∑ k ∈ Finset.univ.erase j, (max (w k - c) 0) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hvk : v k = min c (w k) := by simp [v, hkj]
        rw [Real.dist_eq, sq_abs, hvk]
        rcases le_total c (w k) with hle | hge
        · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]
        · rw [min_eq_right hge, max_eq_right (sub_nonpos.mpr hge), sub_self]
      have ht_sum : c + ε / Real.sqrt 2 - t = ∑ k : Fin L, max (w k - c) 0 := by
        change c + ε / Real.sqrt 2 - (c + ε / Real.sqrt 2 - ∑ k : Fin L, max (w k - c) 0) = _
        ring
      have hterm_sum : max (c + ε / Real.sqrt 2 - w j) 0 ^ 2 <
          (∑ k : Fin L, max (w k - c) 0) ^ 2 := by
        rwa [ht_sum] at hterm_lt
      have herase2 : ∑ k ∈ Finset.univ.erase j, (max (w k - c) 0) ^ 2 ≤
          ∑ k : Fin L, (max (w k - c) 0) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
        linarith [sq_nonneg (max (w j - c) 0)]
      have htail' : (∑ k : Fin L, max (w k - c) 0) ^ 2 +
          ∑ k : Fin L, (max (w k - c) 0) ^ 2 = ε ^ 2 := htail
      rw [hdist_eq, hj_term, hk_sum]
      linarith
    have hdist_lt : dist w v < ε := (sq_lt_sq₀ dist_nonneg hε.le).mp hdist_lt_sq
    exact (mem_inflatedArgmax_iff ε w j).mpr ⟨v, hv_mem, hdist_lt⟩

/-- For any $\varepsilon > 0$ and $w \in \mathbb{R}^L$,
$\argmax^\varepsilon(w) = \{j \in \mathrm{Fin}\, L \mid t_\varepsilon(w) < w_j\}$. -/
theorem inflatedArgmax_eq_setOf_gt_threshold {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin L)) :
    inflatedArgmax ε w = {j | inflationThreshold ε w < w j} := by
  ext j
  exact mem_inflatedArgmax_iff_threshold_lt hε w j

/-- If $w \le w'$ coordinatewise and $\varepsilon > 0$, then
$c_\varepsilon(w) \le c_\varepsilon(w')$. -/
theorem inflationCutoff_mono_weights {ε : ℝ} (hε : 0 < ε) {w w' : EuclideanSpace ℝ (Fin L)}
    (hww' : ∀ j, w j ≤ w' j) :
    inflationCutoff ε w ≤ inflationCutoff ε w' := by
  by_contra! hlt
  have hpos : 0 < tailMassFn w (inflationCutoff ε w) := by
    rw [tailMassFn_inflationCutoff]
    exact sq_pos_of_ne_zero hε.ne'
  have hex : ∃ j₀ : Fin L, inflationCutoff ε w < w j₀ := by
    by_contra! hle
    have hzero : tailMassFn w (inflationCutoff ε w) = 0 := by
      rw [tailMassFn_def]
      have h0 : ∀ j : Fin L, max (w j - inflationCutoff ε w) 0 = 0 := fun j ↦
        max_eq_right (sub_nonpos.mpr (hle j))
      simp [h0]
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  have hex' : ∃ j₀ : Fin L, inflationCutoff ε w' < w' j₀ :=
    ⟨j₀, lt_of_lt_of_le (lt_trans hlt hj₀) (hww' j₀)⟩
  have hstrict := tailMassFn_strictAnti_of_lt w' hlt hex'
  have hmono := tailMassFn_mono_weights hww' (inflationCutoff ε w)
  rw [tailMassFn_inflationCutoff] at hstrict
  rw [tailMassFn_inflationCutoff] at hmono
  linarith

private lemma inflationThreshold_mono_single {ε : ℝ} (hε : 0 < ε)
    {w w' : EuclideanSpace ℝ (Fin L)} (i₀ : Fin L)
    (hi₀ : w i₀ ≤ w' i₀) (hother : ∀ j, j ≠ i₀ → w j = w' j) :
    inflationThreshold ε w ≤ inflationThreshold ε w' := by
  have hww' : ∀ j, w j ≤ w' j := fun j ↦ by
    rcases eq_or_ne j i₀ with rfl | hj
    · exact hi₀
    · exact (hother j hj).le
  let c := inflationCutoff ε w
  let c' := inflationCutoff ε w'
  have hcc' : c ≤ c' := inflationCutoff_mono_weights hε hww'
  let δ : ℝ := c' - c
  have hδ : 0 ≤ δ := sub_nonneg.mpr hcc'
  let x : Fin L → ℝ := fun j ↦ max (w j - c) 0
  let y : Fin L → ℝ := fun j ↦ max (w' j - c') 0
  have hx0 : ∀ j, 0 ≤ x j := fun j ↦ le_max_right _ _
  have hy0 : ∀ j, 0 ≤ y j := fun j ↦ le_max_right _ _
  have hy_le_other : ∀ j ≠ i₀, y j ≤ x j := fun j hj ↦
    max_le_max_right 0 (by rw [hother j hj]; linarith)
  rw [inflationThreshold_def, inflationThreshold_def]
  change c + ε / Real.sqrt 2 - ∑ j : Fin L, x j ≤ c' + ε / Real.sqrt 2 - ∑ j : Fin L, y j
  suffices hsum_bound : ∑ j : Fin L, y j ≤ ∑ j : Fin L, x j + δ by linarith
  by_cases hyi₀ : y i₀ ≤ 0
  · have hyi₀_eq : y i₀ = 0 := le_antisymm hyi₀ (hy0 i₀)
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀), hyi₀_eq, zero_add]
    have hsum_er : ∑ j ∈ Finset.univ.erase i₀, y j ≤ ∑ j ∈ Finset.univ.erase i₀, x j :=
      Finset.sum_le_sum fun j hj ↦ hy_le_other j (Finset.mem_erase.mp hj).1
    linarith [hx0 i₀]
  · push Not at hyi₀
    let A : ℝ := ∑ j ∈ Finset.univ.erase i₀, x j
    let A' : ℝ := ∑ j ∈ Finset.univ.erase i₀, y j
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ hx0 j
    have hA'0 : 0 ≤ A' := Finset.sum_nonneg fun j _ ↦ hy0 j
    have hA'_le : A' ≤ A :=
      Finset.sum_le_sum fun j hj ↦ hy_le_other j (Finset.mem_erase.mp hj).1
    have hsq_er_le : ∑ j ∈ Finset.univ.erase i₀, (y j) ^ 2 ≤
        ∑ j ∈ Finset.univ.erase i₀, (x j) ^ 2 := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hle := hy_le_other j (Finset.mem_erase.mp hj).1
      exact sq_le_sq' (by linarith [hy0 j, hx0 j]) hle
    have hsq_diff_le : ∑ j ∈ Finset.univ.erase i₀, ((x j) ^ 2 - (y j) ^ 2) ≤ δ * (A + A') := by
      have hterm : ∀ j ∈ Finset.univ.erase i₀, (x j) ^ 2 - (y j) ^ 2 ≤ δ * (x j + y j) := by
        intro j hj
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        have hle := hy_le_other j hne
        have hsub : x j - y j ≤ δ := by
          rcases le_total (w j) c with hwc | hcw
          · have hx_eq : x j = 0 := max_eq_right (sub_nonpos.mpr hwc)
            linarith [hy0 j]
          · have hx_eq : x j = w j - c := max_eq_left (sub_nonneg.mpr hcw)
            have hy_ge : w j - c' ≤ y j := by
              dsimp [y]
              rw [hother j hne]
              exact le_max_left _ _
            linarith
        have hfac : (x j) ^ 2 - (y j) ^ 2 = (x j - y j) * (x j + y j) := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right hsub (add_nonneg (hx0 j) (hy0 j))
      calc
        ∑ j ∈ Finset.univ.erase i₀, ((x j) ^ 2 - (y j) ^ 2)
          ≤ ∑ j ∈ Finset.univ.erase i₀, δ * (x j + y j) := Finset.sum_le_sum hterm
        _ = δ * (A + A') := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have htail_x :
        (x i₀ + A) ^ 2 + (x i₀) ^ 2 + ∑ j ∈ Finset.univ.erase i₀, (x j) ^ 2 = ε ^ 2 := by
      have h := tailMassFn_inflationCutoff ε w
      rw [tailMassFn_def, ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ (x j) ^ 2) (Finset.mem_univ i₀)] at h
      linarith
    have htail_y :
        (y i₀ + A') ^ 2 + (y i₀) ^ 2 + ∑ j ∈ Finset.univ.erase i₀, (y j) ^ 2 = ε ^ 2 := by
      have h := tailMassFn_inflationCutoff ε w'
      rw [tailMassFn_def, ← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₀),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ (y j) ^ 2) (Finset.mem_univ i₀)] at h
      linarith
    have hxi_le_yi : x i₀ ≤ y i₀ := by
      by_contra! hyx
      have h1 : (y i₀ + A) ^ 2 < (x i₀ + A) ^ 2 :=
        sq_lt_sq' (by linarith [hy0 i₀]) (by linarith)
      have h2 : (y i₀) ^ 2 < (x i₀) ^ 2 :=
        sq_lt_sq' (by linarith [hy0 i₀]) hyx
      have h3 : (y i₀ + A') ^ 2 ≤ (y i₀ + A) ^ 2 :=
        sq_le_sq' (by linarith [hy0 i₀]) (by linarith)
      linarith
    by_contra! hgt
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₀),
      ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)] at hgt
    change x i₀ + A + δ < y i₀ + A' at hgt
    have hS_sq : (y i₀ + A') ^ 2 - (x i₀ + A) ^ 2 >
        (x i₀ + A + δ) ^ 2 - (x i₀ + A) ^ 2 := by
      have hlt_sq : (x i₀ + A + δ) ^ 2 < (y i₀ + A') ^ 2 :=
        sq_lt_sq' (by linarith [hx0 i₀]) hgt
      linarith
    have hyx_diff : δ + (A - A') < y i₀ - x i₀ := by linarith
    have hyx_sq : δ * (y i₀ + x i₀) < (y i₀) ^ 2 - (x i₀) ^ 2 := by
      have h1 : δ * (y i₀ + x i₀) ≤ (δ + (A - A')) * (y i₀ + x i₀) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith [hx0 i₀])
      have h2 : (δ + (A - A')) * (y i₀ + x i₀) < (y i₀ - x i₀) * (y i₀ + x i₀) :=
        mul_lt_mul_of_pos_right hyx_diff (by linarith [hx0 i₀])
      have hfac : (y i₀ - x i₀) * (y i₀ + x i₀) = (y i₀) ^ 2 - (x i₀) ^ 2 := by ring
      linarith
    have hsum_er_eq : ∑ j ∈ Finset.univ.erase i₀, ((x j) ^ 2 - (y j) ^ 2) =
        ∑ j ∈ Finset.univ.erase i₀, (x j) ^ 2 - ∑ j ∈ Finset.univ.erase i₀, (y j) ^ 2 :=
      Finset.sum_sub_distrib (f := fun j ↦ (x j) ^ 2) (g := fun j ↦ (y j) ^ 2)
    have hdiff_id : (y i₀ + A') ^ 2 - (x i₀ + A) ^ 2 =
        ((x i₀) ^ 2 - (y i₀) ^ 2) + ∑ j ∈ Finset.univ.erase i₀, ((x j) ^ 2 - (y j) ^ 2) := by
      linarith
    have hupper : (y i₀ + A') ^ 2 - (x i₀ + A) ^ 2 < δ * (A + A' - y i₀ - x i₀) := by
      have h1 : δ * (A + A') - δ * (y i₀ + x i₀) = δ * (A + A' - y i₀ - x i₀) := by ring
      linarith
    have hlower : δ * (2 * x i₀ + 2 * A + δ) < (y i₀ + A') ^ 2 - (x i₀ + A) ^ 2 := by
      have h1 : (x i₀ + A + δ) ^ 2 - (x i₀ + A) ^ 2 = δ * (2 * x i₀ + 2 * A + δ) := by ring
      linarith
    have hcomp : δ * (A + A' - y i₀ - x i₀) ≤ δ * (2 * x i₀ + 2 * A + δ) :=
      mul_le_mul_of_nonneg_left (by linarith [hx0 i₀, hy0 i₀]) hδ
    linarith

/-- If $w \le w'$ coordinatewise and $\varepsilon > 0$, then
$t_\varepsilon(w) \le t_\varepsilon(w')$. -/
theorem inflationThreshold_mono_weights {ε : ℝ} (hε : 0 < ε) {w w' : EuclideanSpace ℝ (Fin L)}
    (hww' : ∀ j, w j ≤ w' j) :
    inflationThreshold ε w ≤ inflationThreshold ε w' := by
  classical
  let s : Finset (Fin L) := Finset.univ.filter fun j ↦ w j ≠ w' j
  have hs : ∀ (t : Finset (Fin L)) (u v : EuclideanSpace ℝ (Fin L)),
      (∀ j, u j ≤ v j) → (∀ j ∉ t, u j = v j) →
      inflationThreshold ε u ≤ inflationThreshold ε v := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro u v _ huv
        have heq : u = v := by
          ext j
          exact huv j (Finset.notMem_empty j)
        rw [heq]
    | @insert a t ha ih =>
        intro u v huv huv_eq
        let mid : EuclideanSpace ℝ (Fin L) := WithLp.toLp 2 fun j ↦ if j = a then v a else u j
        have hum : u a ≤ mid a := by
          change u a ≤ if a = a then v a else u a
          simp [huv a]
        have hm1 : inflationThreshold ε u ≤ inflationThreshold ε mid :=
          inflationThreshold_mono_single hε a hum fun j hja ↦ by simp [mid, hja]
        have hmv : ∀ j, mid j ≤ v j := fun j ↦ by
          dsimp [mid]
          split_ifs with hja
          · subst hja; exact le_rfl
          · exact huv j
        have hmv_eq : ∀ j ∉ t, mid j = v j := fun j hj ↦ by
          dsimp [mid]
          split_ifs with hja
          · subst hja; rfl
          · exact huv_eq j fun hm ↦ (Finset.mem_insert.mp hm).elim hja hj
        exact le_trans hm1 (ih mid v hmv hmv_eq)
  exact hs s w w' hww' fun j hj ↦ by
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)

/-- For $L \ge 1$ and $w \in \mathbb{R}^L$, the cutoff map $\varepsilon \mapsto c_\varepsilon(w)$
is strictly decreasing on $(0, \infty)$. -/
theorem inflationCutoff_strictAntiOn_pos (w : EuclideanSpace ℝ (Fin L)) :
    StrictAntiOn (fun ε ↦ inflationCutoff ε w) (Set.Ioi 0) := by
  intro ε₁ (hε₁ : 0 < ε₁) ε₂ (hε₂ : 0 < ε₂) hlt
  by_contra! hle
  have hex : ∃ j₀ : Fin L, inflationCutoff ε₂ w < w j₀ := by
    by_contra! hle_w
    have hzero : tailMassFn w (inflationCutoff ε₂ w) = 0 := by
      rw [tailMassFn_def]
      have h0 : ∀ j : Fin L, max (w j - inflationCutoff ε₂ w) 0 = 0 := fun j ↦
        max_eq_right (sub_nonpos.mpr (hle_w j))
      simp [h0]
    rw [tailMassFn_inflationCutoff] at hzero
    nlinarith
  have htail_le : tailMassFn w (inflationCutoff ε₂ w) ≤ tailMassFn w (inflationCutoff ε₁ w) :=
    tailMassFn_antitone w hle
  rw [tailMassFn_inflationCutoff, tailMassFn_inflationCutoff] at htail_le
  nlinarith

/-- For $L \ge 1$ and $w \in \mathbb{R}^L$, the threshold map
$\varepsilon \mapsto t_\varepsilon(w)$ is antitone (nonincreasing) on $(0, \infty)$. -/
theorem inflationThreshold_antiOn_pos (w : EuclideanSpace ℝ (Fin L)) :
    AntitoneOn (fun ε ↦ inflationThreshold ε w) (Set.Ioi 0) := by
  intro ε (hε : 0 < ε) ε' (hε' : 0 < ε') hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have hc_lt : inflationCutoff ε' w < inflationCutoff ε w :=
    inflationCutoff_strictAntiOn_pos w hε hε' hlt
  let c := inflationCutoff ε w
  let c' := inflationCutoff ε' w
  let δ : ℝ := c - c'
  have hδ : 0 < δ := sub_pos.mpr hc_lt
  let x : Fin L → ℝ := fun j ↦ max (w j - c) 0
  let y : Fin L → ℝ := fun j ↦ max (w j - c') 0
  have hx0 : ∀ j, 0 ≤ x j := fun j ↦ le_max_right _ _
  have hy0 : ∀ j, 0 ≤ y j := fun j ↦ le_max_right _ _
  have hxy : ∀ j, x j ≤ y j := fun j ↦ max_le_max_right 0 (by linarith)
  have hyx_sub : ∀ j, y j - x j ≤ δ := fun j ↦ by
    rcases le_total (w j) c' with hwc' | hc'w
    · have hy_eq : y j = 0 := max_eq_right (sub_nonpos.mpr hwc')
      linarith [hx0 j]
    · have hy_eq : y j = w j - c' := max_eq_left (sub_nonneg.mpr hc'w)
      have hx_ge : w j - c ≤ x j := le_max_left _ _
      linarith
  let Sx : ℝ := ∑ j : Fin L, x j
  let Sy : ℝ := ∑ j : Fin L, y j
  let D : ℝ := Sy - Sx
  have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun j _ ↦ hx0 j
  have hD0 : 0 ≤ D := sub_nonneg.mpr (Finset.sum_le_sum fun j _ ↦ hxy j)
  have hSx_le_eps : Sx ≤ ε := by
    have htail : Sx ^ 2 + ∑ j : Fin L, (x j) ^ 2 = ε ^ 2 := tailMassFn_inflationCutoff ε w
    have hsq_nonneg : 0 ≤ ∑ j : Fin L, (x j) ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    exact (sq_le_sq₀ hSx0 hε.le).mp (by linarith)
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hSx_le_sqrt2_eps : Sx ≤ Real.sqrt 2 * ε :=
    le_trans hSx_le_eps (le_mul_of_one_le_left hε.le hsqrt2_ge)
  have hsum1_diff : Sy ^ 2 - Sx ^ 2 = 2 * Sx * D + D ^ 2 := by
    dsimp [D]
    ring
  have hsum2_diff : ∑ j : Fin L, ((y j) ^ 2 - (x j) ^ 2) ≤ 2 * Sx * δ + δ * D := by
    have hterm : ∀ j : Fin L, (y j) ^ 2 - (x j) ^ 2 ≤ δ * (y j + x j) := fun j ↦ by
      have hfac : (y j) ^ 2 - (x j) ^ 2 = (y j - x j) * (y j + x j) := by ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right (hyx_sub j) (add_nonneg (hy0 j) (hx0 j))
    calc
      ∑ j : Fin L, ((y j) ^ 2 - (x j) ^ 2)
        ≤ ∑ j : Fin L, δ * (y j + x j) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = δ * (Sy + Sx) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = 2 * Sx * δ + δ * D := by dsimp [D]; ring
  have htail_diff : (ε') ^ 2 - ε ^ 2 =
      (Sy ^ 2 - Sx ^ 2) + ∑ j : Fin L, ((y j) ^ 2 - (x j) ^ 2) := by
    have hx_eq : Sx ^ 2 + ∑ j : Fin L, (x j) ^ 2 = ε ^ 2 := tailMassFn_inflationCutoff ε w
    have hy_eq : Sy ^ 2 + ∑ j : Fin L, (y j) ^ 2 = (ε') ^ 2 := tailMassFn_inflationCutoff ε' w
    rw [Finset.sum_sub_distrib]
    linarith
  have heps_sq : (ε') ^ 2 ≤ (ε + Real.sqrt 2 * (δ + D)) ^ 2 := by
    have h1 : 2 * Sx * (δ + D) ≤ 2 * (Real.sqrt 2 * ε) * (δ + D) :=
      mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hδ.le hD0)
    have h2 : D ^ 2 + δ * D ≤ 2 * (δ + D) ^ 2 := by nlinarith
    have h3 : (ε + Real.sqrt 2 * (δ + D)) ^ 2 =
        ε ^ 2 + 2 * (Real.sqrt 2 * ε) * (δ + D) + 2 * (δ + D) ^ 2 := by
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    linarith
  have heps_le : ε' ≤ ε + Real.sqrt 2 * (δ + D) :=
    (sq_le_sq₀ hε'.le (by positivity)).mp heps_sq
  have hdiv_le : (ε' - ε) / Real.sqrt 2 ≤ δ + D := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hmain : c' + ε' / Real.sqrt 2 - Sy ≤ c + ε / Real.sqrt 2 - Sx := by
    have h1 : ε' / Real.sqrt 2 - ε / Real.sqrt 2 = (ε' - ε) / Real.sqrt 2 := by ring
    dsimp [δ, D] at hdiv_le
    linarith
  exact hmain

/-- Concrete simplex witness ($L = 2$, $w = (1/2, 1/2) \in \Delta_1$, and
$0 < \varepsilon = 1 < 2 = \varepsilon'$) showing that neither $c_\varepsilon(w)$ nor
$t_\varepsilon(w)$ is nondecreasing in $\varepsilon$: both strictly decrease from $\varepsilon = 1$
to $\varepsilon' = 2$. -/
theorem exists_counterexample_theorem12_eps_nondecreasing :
    ∃ (w : Convexity.StdSimplex ℝ (Fin 2)) (ε ε' : ℝ),
      0 < ε ∧ ε < ε' ∧
      ¬(inflationCutoff ε (simplexToEuclidean w) ≤ inflationCutoff ε' (simplexToEuclidean w)) ∧
      ¬(inflationThreshold ε (simplexToEuclidean w) ≤
        inflationThreshold ε' (simplexToEuclidean w)) := by
  let w : Convexity.StdSimplex ℝ (Fin 2) :=
    Convexity.StdSimplex.duple (0 : Fin 2) 1 (by norm_num) (by norm_num)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hw0 : simplexToEuclidean w 0 = 1 / 2 := by
    simp [w, Convexity.StdSimplex.duple]
  have hw1 : simplexToEuclidean w 1 = 1 / 2 := by
    simp [w, Convexity.StdSimplex.duple]
  refine ⟨w, 1, 2, by norm_num, by norm_num, ?_, ?_⟩
  · have hstrict : inflationCutoff 2 (simplexToEuclidean w) <
        inflationCutoff 1 (simplexToEuclidean w) :=
      inflationCutoff_strictAntiOn_pos (simplexToEuclidean w) (by norm_num) (by norm_num)
        (by norm_num)
    exact not_le_of_gt hstrict
  · have hc1 : inflationCutoff 1 (simplexToEuclidean w) = 1 / 2 - 1 / Real.sqrt 6 := by
      refine (inflationCutoff_unique (by norm_num) (simplexToEuclidean w) ?_).symm
      rw [tailMassFn_def, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]
      have hdiff : (1 : ℝ) / 2 - (1 / 2 - 1 / Real.sqrt 6) = 1 / Real.sqrt 6 := by ring
      rw [hdiff, max_eq_left (by positivity)]
      ring_nf
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hc2 : inflationCutoff 2 (simplexToEuclidean w) = 1 / 2 - 2 / Real.sqrt 6 := by
      refine (inflationCutoff_unique (by norm_num) (simplexToEuclidean w) ?_).symm
      rw [tailMassFn_def, Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]
      have hdiff : (1 : ℝ) / 2 - (1 / 2 - 2 / Real.sqrt 6) = 2 / Real.sqrt 6 := by ring
      rw [hdiff, max_eq_left (by positivity)]
      ring_nf
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have ht1 : inflationThreshold 1 (simplexToEuclidean w) =
        1 / 2 + 1 / Real.sqrt 2 - 3 / Real.sqrt 6 := by
      rw [inflationThreshold_def, hc1, Fin.sum_univ_two, hw0, hw1]
      have hdiff : (1 : ℝ) / 2 - (1 / 2 - 1 / Real.sqrt 6) = 1 / Real.sqrt 6 := by ring
      rw [hdiff, max_eq_left (by positivity)]
      ring
    have ht2 : inflationThreshold 2 (simplexToEuclidean w) =
        1 / 2 + 2 / Real.sqrt 2 - 6 / Real.sqrt 6 := by
      rw [inflationThreshold_def, hc2, Fin.sum_univ_two, hw0, hw1]
      have hdiff : (1 : ℝ) / 2 - (1 / 2 - 2 / Real.sqrt 6) = 2 / Real.sqrt 6 := by ring
      rw [hdiff, max_eq_left (by positivity)]
      ring
    have hsqrt_cmp : 1 / Real.sqrt 2 < 3 / Real.sqrt 6 := by
      have hpos1 : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
      have hpos2 : (0 : ℝ) < 3 / Real.sqrt 6 := by positivity
      rw [← sq_lt_sq₀ hpos1.le hpos2.le, div_pow, div_pow, one_pow,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    have ht_lt : inflationThreshold 2 (simplexToEuclidean w) <
        inflationThreshold 1 (simplexToEuclidean w) := by
      rw [ht1, ht2]
      have h1 : 1 / 2 + 2 / Real.sqrt 2 - 6 / Real.sqrt 6 =
          (1 / 2 + 1 / Real.sqrt 2 - 3 / Real.sqrt 6) + (1 / Real.sqrt 2 - 3 / Real.sqrt 6) := by
        ring
      linarith
    exact not_le_of_gt ht_lt

end CharacterizeInflatedArgmax

/-! ### Closed-form order-statistic computation (Proposition 10, Section 3.2.2) -/

section ClosedFormComputation

/-- For $L \ge 1$, $w \in \mathbb{R}^L$, and $\varepsilon > 0$, $\argmax^\varepsilon(w)$ equals the
set of indices $j \in [L]$ exceeding the closed-form order-statistic threshold
$\frac{\varepsilon}{\sqrt{2}} + \hat{A}_1(w) -
\sqrt{\hat{k}(w) + 1}\sqrt{\frac{\varepsilon^2}{\hat{k}(w)} + \hat{A}_1(w)^2 - \hat{A}_2(w)}$. -/
theorem inflatedArgmax_eq_closedForm {L : ℕ} [NeZero L] {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin L)) :
    inflatedArgmax ε w =
      {j | ε / Real.sqrt 2 + topMean ε w -
        Real.sqrt ((activeTopCount ε w : ℝ) + 1) *
          Real.sqrt (ε ^ 2 / (activeTopCount ε w : ℝ) + (topMean ε w) ^ 2 - topSqMean ε w) <
        w j} := by
  rw [inflatedArgmax_eq_setOf_gt_threshold hε w, inflationThreshold_eq_closedForm ε w]

end ClosedFormComputation

/-! ### Basic properties of the inflated argmax (Proposition 9, Section 3.2.2) -/

section BasicProperties

/-- For any $\varepsilon > 0$ and $w \in \mathbb{R}^L$,
$\argmax(w) \subseteq \argmax^\varepsilon(w)$. -/
theorem argmaxSet_subset_inflatedArgmax {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    (w : EuclideanSpace ℝ (Fin L)) :
    argmaxSet w ⊆ inflatedArgmax ε w := by
  classical
  intro j hj
  rw [mem_argmaxSet_iff] at hj
  let v : EuclideanSpace ℝ (Fin L) :=
    WithLp.toLp 2 fun k ↦ if k = j then w j + ε / Real.sqrt 2 else w k
  have hv_mem : v ∈ marginRegion ε j := by
    rw [mem_marginRegion_iff]
    intro ℓ hℓ
    have hvℓ : v ℓ = w ℓ := by simp [v, hℓ]
    have hvj : v j = w j + ε / Real.sqrt 2 := by simp [v]
    rw [hvℓ, hvj]
    linarith [hj ℓ]
  have hdist_sq : dist w v ^ 2 = (ε / Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hj_term : dist (w j) (v j) ^ 2 = (ε / Real.sqrt 2) ^ 2 := by
      have hvj : v j = w j + ε / Real.sqrt 2 := by simp [v]
      rw [Real.dist_eq, sq_abs, hvj]
      ring
    have hk_zero : ∑ k ∈ Finset.univ.erase j, dist (w k) (v k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hvk : v k = w k := by simp [v, hkj]
      simp [hvk]
    rw [hj_term, hk_zero, add_zero]
  have hdist_eq : dist w v = ε / Real.sqrt 2 := by
    rw [← sq_eq_sq₀ dist_nonneg (div_nonneg hε.le (by positivity)), hdist_sq]
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdist_lt : dist w v < ε := by
    rw [hdist_eq]
    exact div_lt_self hε hsqrt2_gt
  exact (mem_inflatedArgmax_iff ε w j).mpr ⟨v, hv_mem, hdist_lt⟩

/-- For every $w \in \mathbb{R}^L$,
$\bigcap_{\varepsilon > 0} \argmax^\varepsilon(w) = \argmax(w)$. -/
theorem iInter_inflatedArgmax_eq_argmaxSet {L : ℕ} (w : EuclideanSpace ℝ (Fin L)) :
    (⋂ ε > (0 : ℝ), inflatedArgmax ε w) = argmaxSet w := by
  ext j
  simp only [Set.mem_iInter, mem_argmaxSet_iff]
  constructor
  · intro hj ℓ
    by_contra! hlt
    let ε : ℝ := Real.sqrt 2 * (w ℓ - w j)
    have hε : 0 < ε := mul_pos (by positivity) (sub_pos.mpr hlt)
    have hjε := hj ε hε
    rw [mem_inflatedArgmax_iff] at hjε
    obtain ⟨v, hv_mem, hdist⟩ := hjε
    have hkj : ℓ ≠ j := fun hEq ↦ hlt.ne (hEq ▸ rfl)
    have hv_gap : ε / Real.sqrt 2 ≤ v j - v ℓ := by linarith [hv_mem ℓ hkj]
    have hgap_eq : ε / Real.sqrt 2 = w ℓ - w j := by
      dsimp [ε]
      field_simp
    have hsq_bound : ε ^ 2 ≤ (w j - v j) ^ 2 + (w ℓ - v ℓ) ^ 2 := by
      have hsum : 2 * (ε / Real.sqrt 2) ≤ (w ℓ - v ℓ) - (w j - v j) := by linarith
      have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := by positivity
      have hid : 2 * ((w j - v j) ^ 2 + (w ℓ - v ℓ) ^ 2) =
          ((w ℓ - v ℓ) - (w j - v j)) ^ 2 + ((w ℓ - v ℓ) + (w j - v j)) ^ 2 := by ring
      have hsq1 : (2 * (ε / Real.sqrt 2)) ^ 2 ≤ ((w ℓ - v ℓ) - (w j - v j)) ^ 2 :=
        (sq_le_sq₀ (by positivity) (le_trans (by positivity) hsum)).mpr hsum
      have hsq2 : 0 ≤ ((w ℓ - v ℓ) + (w j - v j)) ^ 2 := sq_nonneg _
      have hdiv2 : (2 * (ε / Real.sqrt 2)) ^ 2 = 2 * ε ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
        ring
      linarith
    have hdist_sq : dist w v ^ 2 < ε ^ 2 :=
      (sq_lt_sq₀ dist_nonneg hε.le).mpr hdist
    have htwo_le : (w j - v j) ^ 2 + (w ℓ - v ℓ) ^ 2 ≤ dist w v ^ 2 := by
      have hdist_eq : dist w v ^ 2 = (w j - v j) ^ 2 + (w ℓ - v ℓ) ^ 2 +
          ∑ m ∈ (Finset.univ.erase j).erase ℓ, dist (w m) (v m) ^ 2 := by
        have hmem_erase : ℓ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ ℓ⟩
        rw [EuclideanSpace.dist_sq_eq,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase (Finset.univ.erase j) _ hmem_erase]
        simp only [Real.dist_eq, sq_abs]
        ring
      have hnonneg : 0 ≤ ∑ m ∈ (Finset.univ.erase j).erase ℓ, dist (w m) (v m) ^ 2 :=
        Finset.sum_nonneg fun m _ ↦ sq_nonneg _
      linarith
    linarith
  · intro hj ε hε
    exact argmaxSet_subset_inflatedArgmax hε w (mem_argmaxSet_iff w j |>.mpr hj)

/-- For any $0 < \varepsilon \le \varepsilon'$ and $w \in \mathbb{R}^L$,
$\argmax^\varepsilon(w) \subseteq \argmax^{\varepsilon'}(w)$. -/
theorem inflatedArgmax_mono_eps {L : ℕ} {ε ε' : ℝ} (hε : 0 < ε) (hle : ε ≤ ε')
    (w : EuclideanSpace ℝ (Fin L)) :
    inflatedArgmax ε w ⊆ inflatedArgmax ε' w := by
  cases L with
  | zero =>
      intro j
      exact Fin.elim0 j
  | succ n =>
      have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      have hε' : 0 < ε' := lt_of_lt_of_le hε hle
      rw [inflatedArgmax_eq_setOf_gt_threshold hε w, inflatedArgmax_eq_setOf_gt_threshold hε' w]
      intro j hj
      have ht : inflationThreshold ε' w ≤ inflationThreshold ε w :=
        inflationThreshold_antiOn_pos w hε hε' hle
      exact lt_of_le_of_lt ht hj

/-- For any $\varepsilon > 0$ and $w \in \mathbb{R}^L$, if $w_j \le w_k$ and
$j \in \argmax^\varepsilon(w)$, then $k \in \argmax^\varepsilon(w)$. -/
theorem mem_inflatedArgmax_of_le {L : ℕ} {ε : ℝ} (hε : 0 < ε)
    {w : EuclideanSpace ℝ (Fin L)} {j k : Fin L} (hjk : w j ≤ w k)
    (hj : j ∈ inflatedArgmax ε w) :
    k ∈ inflatedArgmax ε w := by
  cases L with
  | zero => exact Fin.elim0 j
  | succ n =>
      have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      rw [mem_inflatedArgmax_iff_threshold_lt hε] at hj ⊢
      exact lt_of_lt_of_le hj hjk

/-- Permutation equivariance of `inflatedArgmax` on $\mathbb{R}^L$: for any $\sigma \in S_L$ and
$w \in \mathbb{R}^L$, $j \in \argmax^\varepsilon(\sigma \cdot w) \iff
\sigma(j) \in \argmax^\varepsilon(w)$. -/
theorem permuteEuclidean_mem_inflatedArgmax_iff (ε : ℝ) {L : ℕ} (σ : Equiv.Perm (Fin L))
    (w : EuclideanSpace ℝ (Fin L)) (j : Fin L) :
    j ∈ inflatedArgmax ε (permuteEuclidean σ w) ↔ σ j ∈ inflatedArgmax ε w := by
  simp only [mem_inflatedArgmax_iff]
  constructor
  · rintro ⟨v, hv, hdist⟩
    refine ⟨permuteEuclidean σ.symm v, ?_, ?_⟩
    · rw [mem_marginRegion_iff]
      intro ℓ hℓ
      have h1 := hv (σ.symm ℓ) fun hEq ↦ hℓ (by rw [← hEq, Equiv.apply_symm_apply])
      simpa [permuteEuclidean_apply] using h1
    · have hperm : permuteEuclidean σ (permuteEuclidean σ.symm v) = v := by
        ext k
        simp
      rw [← (isometry_permuteEuclidean σ).dist_eq w (permuteEuclidean σ.symm v), hperm]
      exact hdist
  · rintro ⟨v, hv, hdist⟩
    refine ⟨permuteEuclidean σ v, (permuteEuclidean_mem_marginRegion_iff ε σ j v).mpr hv, ?_⟩
    rw [(isometry_permuteEuclidean σ).dist_eq w v]
    exact hdist

/-- Permutation invariance of `inflatedArgmax` restricted to the probability simplex $\Delta_{L-1}$.
-/
theorem isPermInvariantRule_inflatedArgmax (ε : ℝ) (L : ℕ) :
    IsPermInvariantRule fun w : Convexity.StdSimplex ℝ (Fin L) ↦
      inflatedArgmax ε (simplexToEuclidean w) := by
  intro σ w j
  change j ∈ inflatedArgmax ε (simplexToEuclidean (permuteSimplex σ w)) ↔
    σ j ∈ inflatedArgmax ε (simplexToEuclidean w)
  rw [simplexToEuclidean_permuteSimplex, permuteEuclidean_mem_inflatedArgmax_iff]

end BasicProperties

end Papers.arxiv_2405_14064
