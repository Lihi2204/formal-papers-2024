module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14723.Theorem1Part1AndRedWins
public import Papers.arxiv_2405_14723.ThreeColorModel

import TauCeti.Probability.Independence.InfinitePi

/-!
# Three-Color Green-Box Win, Red/Blue Fences, and Rectangle Enclosure

Formalizes the deterministic and fence-geometry ingredients for `thm:3-color` from
`main.tex` (Section 5, lines 1233–1322) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-color neighborhoods (`ThreeColorNeighborhoods`)**: `B3`, `R3`, `G3`,
   `maxBound_B3_R3_G3`, and equivalence `stateAt_B3_R3_eq` with `(horizNbhd 1, vertNbhd 1)`.
2. **Disjoint-block independence (`InitConfigBlockIndependence`)**:
   `initConfigMeasure_iIndepSet_of_disjoint` and `measurableSet_blockSigma_finset_siteColor`.
3. **Deterministic green-box win (`GreenBoxDeterministic`)**: `stateAt3_green_of_box` and
   `eventuallyGreen3_of_box`.
4. **Red/blue fences & crossing obstruction (`FencesAndCrossingObstruction`)**: `fenceSide`,
   `fenceBox`, `fenceNbhd`, disjointness at grid distance `≥ 3`, `isRedFence`, `isBlueFence`,
   column/row blocking `exists_col_red_of_isRedFence` and `exists_row_blue_of_isBlueFence`, and
   `allFencesGood` with measurability.
5. **2-color rectangle enclosure & 3-color transfer (`RectangleEnclosureAndTransfer`)**:
   `stateAt_one_red_chain_time`, `stateAt_one_blue_chain_time`, `T_fence`,
   `foreverEmpty_rectBox_enclosure`, `foreverEmpty3_of_allFencesGood_and_no_green`, and a joint
   non-vacuity witness `exists_threeColorFences_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex` (Section 5, lines 1233–1322).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section ThreeColorNeighborhoods

/-- Horizontal nearest-neighbor blue neighborhood `{±e₁}` for the 3-color model (`r = 1`). -/
def B3 : Finset (ℤ × ℤ) := {unitE1, -unitE1}
/-- Vertical nearest-neighbor red neighborhood `{±e₂}` for the 3-color model (`r = 1`). -/
def R3 : Finset (ℤ × ℤ) := {unitE2, -unitE2}
/-- Two-dimensional nearest-neighbor green neighborhood `{±e₁, ±e₂}`. -/
def G3 : Finset (ℤ × ℤ) := {unitE1, -unitE1, unitE2, -unitE2}

lemma B3_def : B3 = {unitE1, -unitE1} := by rfl
lemma R3_def : R3 = {unitE2, -unitE2} := by rfl
lemma G3_def : G3 = {unitE1, -unitE1, unitE2, -unitE2} := by rfl

@[simp] lemma mem_B3_iff {x : ℤ × ℤ} : x ∈ B3 ↔ x = unitE1 ∨ x = -unitE1 := by simp [B3_def]
@[simp] lemma mem_R3_iff {x : ℤ × ℤ} : x ∈ R3 ↔ x = unitE2 ∨ x = -unitE2 := by simp [R3_def]
@[simp] lemma mem_G3_iff {x : ℤ × ℤ} :
    x ∈ G3 ↔ x = unitE1 ∨ x = -unitE1 ∨ x = unitE2 ∨ x = -unitE2 := by
  simp [G3_def]

lemma B3_eq_erase_horizNbhd : B3 = (horizNbhd 1).erase (0, 0) := by
  ext ⟨a, b⟩
  simp only [mem_B3_iff, Finset.mem_erase, mem_horizNbhd_iff, unitE1_def, Prod.neg_mk, neg_zero,
    Prod.mk.injEq, ne_eq]
  omega

lemma R3_eq_erase_vertNbhd : R3 = (vertNbhd 1).erase (0, 0) := by
  ext ⟨a, b⟩
  simp only [mem_R3_iff, Finset.mem_erase, mem_vertNbhd_iff, unitE2_def, Prod.neg_mk, neg_zero,
    Prod.mk.injEq, ne_eq]
  omega

lemma B3_image_swap : B3.image Prod.swap = R3 := by
  ext ⟨a, b⟩
  simp only [Finset.mem_image, mem_B3_iff, mem_R3_iff, unitE1_def, unitE2_def, Prod.neg_mk,
    neg_zero, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨by rintro ⟨x, y, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl⟩ <;> simp,
    by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [⟨1, 0, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩,
      ⟨-1, 0, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩]⟩

lemma R3_image_swap : R3.image Prod.swap = B3 := by
  ext ⟨a, b⟩
  simp only [Finset.mem_image, mem_R3_iff, mem_B3_iff, unitE1_def, unitE2_def, Prod.neg_mk,
    neg_zero, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨by rintro ⟨x, y, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), rfl, rfl⟩ <;> simp,
    by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [⟨0, 1, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩,
      ⟨0, -1, Or.inr ⟨rfl, rfl⟩, rfl, rfl⟩]⟩

lemma maxBound_B3_R3_G3 : maxBound (B3 ∪ R3 ∪ G3) = 1 := by
  refine le_antisymm ?_ ?_
  · refine maxBound_le_iff.mpr fun v hv ↦ ?_
    simp only [Finset.mem_union, mem_B3_iff, mem_R3_iff, mem_G3_iff, unitE1_def, unitE2_def,
      Prod.neg_mk, neg_zero] at hv
    rcases hv with ((rfl | rfl) | (rfl | rfl)) | (rfl | rfl | rfl | rfl) <;> decide
  · have h := maxBound_le_iff.mp (le_refl (maxBound (B3 ∪ R3 ∪ G3))) unitE1
      (Finset.mem_union_left G3 (Finset.mem_union_left R3 (by simp)))
    simp only [unitE1_def, Int.natAbs_one] at h
    exact h.1

@[simp] lemma maxBound_B3_R3_G3_assoc : maxBound (B3 ∪ (R3 ∪ G3)) = 1 := by
  simpa [Finset.union_assoc] using maxBound_B3_R3_G3

lemma stateAt_B3_R3_eq (r : ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt B3 R3 r ω coin t = stateAt (horizNbhd 1) (vertNbhd 1) r ω coin t := by
  rw [B3_eq_erase_horizNbhd, R3_eq_erase_vertNbhd, stateAt_erase_zero_left,
    stateAt_erase_zero_right]

lemma eventuallyBlue_B3_R3_iff (r : ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool)
    (x : ℤ × ℤ) :
    eventuallyBlue B3 R3 r ω coin x ↔ eventuallyBlue (horizNbhd 1) (vertNbhd 1) r ω coin x := by
  simp only [eventuallyBlue_def, stateAt_B3_R3_eq]

lemma eventuallyRed_B3_R3_iff (r : ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool)
    (x : ℤ × ℤ) :
    eventuallyRed B3 R3 r ω coin x ↔ eventuallyRed (horizNbhd 1) (vertNbhd 1) r ω coin x := by
  simp only [eventuallyRed_def, stateAt_B3_R3_eq]

lemma foreverEmpty_B3_R3_iff (r : ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool)
    (x : ℤ × ℤ) :
    foreverEmpty B3 R3 r ω coin x ↔ foreverEmpty (horizNbhd 1) (vertNbhd 1) r ω coin x := by
  simp only [foreverEmpty_def, stateAt_B3_R3_eq]

end ThreeColorNeighborhoods

section InitConfigBlockIndependence

private lemma initConfigMeasure_biInter_blockSigma {κ : Type*} (p q : ℝ) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hpq : p + q ≤ 1) (S : κ → Set (ℤ × ℤ))
    (hS : Pairwise fun i j ↦ Disjoint (S i) (S j)) (A : κ → Set (ℤ × ℤ → SiteColor)) :
    ∀ s : Finset κ,
      (∀ k ∈ s, MeasurableSet[TauCeti.Probability.blockSigma
        (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (S k)] (A k)) →
      (initConfigMeasure p q) (⋂ k ∈ s, A k) = ∏ k ∈ s, (initConfigMeasure p q) (A k)
  | s, hA => by
    classical
    have := isProbabilityMeasure_siteColorLaw hp hq hpq
    have hZ : iIndepFun (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (initConfigMeasure p q) := by
      rw [initConfigMeasure_def]
      exact TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ siteColorLaw p q
    induction s using Finset.induction_on with
    | empty =>
      have := isProbabilityMeasure_initConfigMeasure hp hq hpq
      simp
    | @insert a s ha ih =>
      have hdisj : Disjoint (S a) (⋃ k ∈ s, S k) :=
        Set.disjoint_iUnion₂_right.mpr fun k hk ↦ hS fun heq ↦ ha (heq ▸ hk)
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ
        (fun _ ↦ measurable_pi_apply _) hdisj
      have hAs : MeasurableSet[TauCeti.Probability.blockSigma
          (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (⋃ k ∈ s, S k)] (⋂ k ∈ s, A k) :=
        MeasurableSet.biInter s.countable_toSet fun k hk ↦
          (TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hk)) _
            (hA k (Finset.mem_insert_of_mem hk))
      have hmul := (hind.indepSet_of_measurableSet (hA a (Finset.mem_insert_self a s))
        hAs).measure_inter_eq_mul
      rw [show (⋂ k ∈ insert a s, A k) = A a ∩ ⋂ k ∈ s, A k from by ext ω; simp, hmul,
        ih fun k hk ↦ hA k (Finset.mem_insert_of_mem hk), Finset.prod_insert ha]

/-- Events measurable with respect to pairwise disjoint lattice coordinate blocks `S k ⊆ ℤ × ℤ`
are mutually independent under `initConfigMeasure p q`. -/
theorem initConfigMeasure_iIndepSet_of_disjoint {κ : Type*} (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (S : κ → Set (ℤ × ℤ)) (hS : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (A : κ → Set (ℤ × ℤ → SiteColor))
    (hA : ∀ k, MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (S k)] (A k)) :
    iIndepSet A (initConfigMeasure p q) := by
  have := isProbabilityMeasure_initConfigMeasure hp hq hpq
  rw [iIndepSet_iff_meas_biInter fun k ↦
    (TauCeti.Probability.blockSigma_le (S k) fun _ _ ↦ measurable_pi_apply _) _ (hA k)]
  exact fun s ↦ initConfigMeasure_biInter_blockSigma p q hp hq hpq S hS A s fun k _ ↦ hA k

/-- Any event on `ℤ × ℤ → SiteColor` determined by the restriction to a finite set `F` is
measurable with respect to `blockSigma ... ↑F`. -/
lemma measurableSet_blockSigma_finset_siteColor {F : Finset (ℤ × ℤ)}
    {A : Set (ℤ × ℤ → SiteColor)}
    (hdep : ∀ ω₁ ω₂ : ℤ × ℤ → SiteColor, (∀ z ∈ F, ω₁ z = ω₂ z) → (ω₁ ∈ A ↔ ω₂ ∈ A)) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (F : Set (ℤ × ℤ))] A := by
  classical
  rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  let E : Set (↥F → SiteColor) :=
    {q | (fun z : ℤ × ℤ ↦ if hz : z ∈ F then q ⟨z, hz⟩ else .empty) ∈ A}
  have hE_meas : MeasurableSet E := by
    rw [show E = ⋃ q ∈ E.toFinset, ({q} : Set (↥F → SiteColor)) from by ext q; simp]
    refine Finset.measurableSet_biUnion E.toFinset fun q _ ↦ ?_
    rw [show ({q} : Set (↥F → SiteColor)) = Set.pi Set.univ fun z ↦ {q z} from by
      ext f; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun z ↦ measurableSet_singleton (q z)
  refine ⟨E, hE_meas, ?_⟩
  ext ω
  change (fun z : ℤ × ℤ ↦ if hz : z ∈ F then F.restrict ω ⟨z, hz⟩ else .empty) ∈ A ↔ ω ∈ A
  exact hdep _ ω fun z hz ↦ by simp [hz, Finset.restrict]

end InitConfigBlockIndependence

section GreenBoxDeterministic

private lemma stateAt3_ne_blue_red_of_clear {m : ℕ} {ω : ℤ × ℤ → SiteColor3}
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3))
    (hclear : ∀ z ∈ rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m),
      ω z ≠ .blue ∧ ω z ≠ .red) :
    ∀ (t : ℕ) (w : ℤ × ℤ), w.1.natAbs + t ≤ 2 * m → w.2.natAbs + t ≤ 2 * m →
      stateAt3 B3 R3 G3 ω tie t w ≠ .blue ∧ stateAt3 B3 R3 G3 ω tie t w ≠ .red
  | 0, w, hw1, hw2 => by
    simpa [stateAt3_zero] using hclear w (by rw [mem_rectBox_iff]; omega)
  | t + 1, w, hw1, hw2 => by
    have ihw := stateAt3_ne_blue_red_of_clear tie hclear t w (by omega) (by omega)
    have hnb : ¬ ∃ b ∈ B3, stateAt3 B3 R3 G3 ω tie t (w + b) = .blue := by
      rintro ⟨b, hb, hcb⟩
      rw [mem_B3_iff, unitE1_def] at hb
      have ihb := stateAt3_ne_blue_red_of_clear tie hclear t (w + b)
        (by rcases hb with rfl | rfl <;> simp <;> omega)
        (by rcases hb with rfl | rfl <;> simp <;> omega)
      exact ihb.1 hcb
    have hnr : ¬ ∃ u ∈ R3, stateAt3 B3 R3 G3 ω tie t (w + u) = .red := by
      rintro ⟨u, hu, hcr⟩
      rw [mem_R3_iff, unitE2_def] at hu
      have ihu := stateAt3_ne_blue_red_of_clear tie hclear t (w + u)
        (by rcases hu with rfl | rfl <;> simp <;> omega)
        (by rcases hu with rfl | rfl <;> simp <;> omega)
      exact ihu.2 hcr
    rw [stateAt3_succ]
    cases hw : stateAt3 B3 R3 G3 ω tie t w
    · exact absurd hw ihw.1
    · rw [growthTick3_of_empty hw, decide_eq_false hnb, decide_eq_false hnr]
      exact ⟨fun h ↦ absurd (hasB_of_chooseColor3_eq_blue h) (by decide),
        fun h ↦ absurd (hasR_of_chooseColor3_eq_red h) (by decide)⟩
    · exact absurd hw ihw.2
    · rw [growthTick3_of_green hw]; exact ⟨by decide, by decide⟩

private lemma stateAt3_green_reach_origin {m : ℕ} {ω : ℤ × ℤ → SiteColor3}
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3))
    (hclear : ∀ z ∈ rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m),
      ω z ≠ .blue ∧ ω z ≠ .red) :
    ∀ (d k : ℕ) (w : ℤ × ℤ), w.1.natAbs + w.2.natAbs = d → k + d ≤ 2 * m →
      stateAt3 B3 R3 G3 ω tie k w = .green → stateAt3 B3 R3 G3 ω tie (k + d) (0, 0) = .green
  | 0, k, w, hd, _, hw => by
    have hw0 : w = (0, 0) := by ext <;> omega
    simpa [hw0] using hw
  | d + 1, k, w, hd, hkd, hw => by
    have hstep : ∃ (w' : ℤ × ℤ) (g : ℤ × ℤ),
        g ∈ G3 ∧ w' + g = w ∧ w'.1.natAbs + w'.2.natAbs = d := by
      by_cases hx0 : w.1 = 0
      · by_cases hy : 0 < w.2
        · exact ⟨(0, w.2 - 1), unitE2, by simp [G3_def],
            by ext <;> simp [unitE2_def, hx0], by dsimp; omega⟩
        · exact ⟨(0, w.2 + 1), -unitE2, by simp [G3_def],
            by ext <;> simp [unitE2_def, hx0], by dsimp; omega⟩
      · by_cases hx : 0 < w.1
        · exact ⟨(w.1 - 1, w.2), unitE1, by simp [G3_def],
            by ext <;> simp [unitE1_def], by dsimp; omega⟩
        · exact ⟨(w.1 + 1, w.2), -unitE1, by simp [G3_def],
            by ext <;> simp [unitE1_def], by dsimp; omega⟩
    rcases hstep with ⟨w', g, hgG, hwg, hd'⟩
    have hnbr := stateAt3_ne_blue_red_of_clear tie hclear k w' (by omega) (by omega)
    have hnext_nbr := stateAt3_ne_blue_red_of_clear tie hclear (k + 1) w' (by omega) (by omega)
    have hnext_ne : stateAt3 B3 R3 G3 ω tie (k + 1) w' ≠ .empty := by
      cases hk : stateAt3 B3 R3 G3 ω tie k w'
      · exact absurd hk hnbr.1
      · rw [stateAt3_succ, growthTick3_of_empty hk]
        intro he
        rcases chooseColor3_eq_empty_iff.mp he with ⟨_, _, hg⟩
        rw [decide_eq_false_iff_not] at hg
        exact hg ⟨g, hgG, hwg ▸ hw⟩
      · exact absurd hk hnbr.2
      · rw [stateAt3_succ, growthTick3_of_green hk]; decide
    have hgreen' : stateAt3 B3 R3 G3 ω tie (k + 1) w' = .green := by
      cases hval : stateAt3 B3 R3 G3 ω tie (k + 1) w'
      · exact absurd hval hnext_nbr.1
      · exact absurd hval hnext_ne
      · exact absurd hval hnext_nbr.2
      · rfl
    rw [show k + (d + 1) = (k + 1) + d by omega]
    exact stateAt3_green_reach_origin tie hclear d (k + 1) w' hd' (by omega) hgreen'

/-- Deterministic Part 1 criterion for `thm:3-color` (`main.tex` lines 1259–1261): if `[-m, m]²`
contains an initially `.green` site and `[-2m, 2m]²` has no initial `.blue` or `.red` sites, then
the origin is `.green` at time `2 * m`. -/
theorem stateAt3_green_of_box {m : ℕ} {ω : ℤ × ℤ → SiteColor3}
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3))
    (hgreen : ∃ z₀ ∈ rectBox (-(m : ℤ)) m (-(m : ℤ)) m, ω z₀ = .green)
    (hclear : ∀ z ∈ rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m),
      ω z ≠ .blue ∧ ω z ≠ .red) :
    stateAt3 B3 R3 G3 ω tie (2 * m) (0, 0) = .green := by
  rcases hgreen with ⟨z₀, hz₀, hz₀_green⟩
  have hzm := mem_rectBox_iff.mp hz₀
  have hreach := stateAt3_green_reach_origin tie hclear (z₀.1.natAbs + z₀.2.natAbs) 0 z₀ rfl
    (by omega) (by simpa [stateAt3_zero] using hz₀_green)
  rw [zero_add] at hreach
  have hle : z₀.1.natAbs + z₀.2.natAbs ≤ 2 * m := by omega
  rw [stateAt3_mono_time hle (by rw [hreach]; decide), hreach]

/-- Under the hypotheses of `stateAt3_green_of_box`, the origin is eventually `.green`. -/
theorem eventuallyGreen3_of_box {m : ℕ} {ω : ℤ × ℤ → SiteColor3}
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3))
    (hgreen : ∃ z₀ ∈ rectBox (-(m : ℤ)) m (-(m : ℤ)) m, ω z₀ = .green)
    (hclear : ∀ z ∈ rectBox (-(2 * (m : ℤ))) (2 * m) (-(2 * (m : ℤ))) (2 * m),
      ω z ≠ .blue ∧ ω z ≠ .red) :
    eventuallyGreen3 B3 R3 G3 ω tie (0, 0) :=
  (eventuallyGreen3_def B3 R3 G3 ω tie (0, 0)).mpr
    ⟨2 * m, stateAt3_green_of_box tie hgreen hclear⟩

end GreenBoxDeterministic

section FencesAndCrossingObstruction

/-- Side length `2 * M + 1` of a fence box centered at `(i * (2 * M + 1), j * (2 * M + 1))`. -/
def fenceSide (M : ℕ) : ℕ := 2 * M + 1

lemma fenceSide_def (M : ℕ) : fenceSide M = 2 * M + 1 := by rfl
lemma fenceSide_pos (M : ℕ) : 0 < fenceSide M := by simp [fenceSide_def]
lemma fenceSide_eq (M : ℕ) : fenceSide M = 2 * M + 1 := by rfl

/-- Rescaled `(2M + 1) × (2M + 1)` fence box indexed by `(i, j) : ℤ × ℤ`. -/
def fenceBox (M : ℕ) (i j : ℤ) : Finset (ℤ × ℤ) :=
  rectBox (i * fenceSide M - M) (i * fenceSide M + M)
    (j * fenceSide M - M) (j * fenceSide M + M)

lemma fenceBox_def (M : ℕ) (i j : ℤ) :
    fenceBox M i j =
      rectBox (i * fenceSide M - M) (i * fenceSide M + M)
        (j * fenceSide M - M) (j * fenceSide M + M) := by rfl

@[simp, grind =] lemma mem_fenceBox_iff {M : ℕ} {i j : ℤ} {z : ℤ × ℤ} :
    z ∈ fenceBox M i j ↔
      i * fenceSide M - M ≤ z.1 ∧ z.1 ≤ i * fenceSide M + M ∧
      j * fenceSide M - M ≤ z.2 ∧ z.2 ≤ j * fenceSide M + M := by
  simp only [fenceBox_def, mem_rectBox_iff]

lemma fenceBox_disjoint {M : ℕ} {i₁ j₁ i₂ j₂ : ℤ} (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (fenceBox M i₁ j₁) (fenceBox M i₂ j₂) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_fenceBox_iff] at hz1 hz2
  have hsep : ∀ a b : ℤ, a < b → a * (fenceSide M : ℤ) + M < b * (fenceSide M : ℤ) - M :=
    fun a b hab ↦ by
      have hN : (fenceSide M : ℤ) = 2 * M + 1 := by simp [fenceSide_def]
      have hM : (0 : ℤ) ≤ M := Int.natCast_nonneg M
      nlinarith
  by_cases hi : i₁ = i₂
  · rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext hi h)) with h | h
    · exact absurd hz2.2.2.1 (not_le.mpr (lt_of_le_of_lt hz1.2.2.2 (hsep j₁ j₂ h)))
    · exact absurd hz1.2.2.1 (not_le.mpr (lt_of_le_of_lt hz2.2.2.2 (hsep j₂ j₁ h)))
  · rcases lt_or_gt_of_ne hi with h | h
    · exact absurd hz2.1 (not_le.mpr (lt_of_le_of_lt hz1.2.1 (hsep i₁ i₂ h)))
    · exact absurd hz1.1 (not_le.mpr (lt_of_le_of_lt hz2.2.1 (hsep i₂ i₁ h)))

lemma card_fenceBox (M : ℕ) (i j : ℤ) : (fenceBox M i j).card = (fenceSide M) ^ 2 := by
  rw [fenceBox_def, rectBox_def, Finset.card_product, Int.card_Icc, Int.card_Icc, fenceSide_def]
  have h1 : (i * ↑(2 * M + 1) + ↑M + 1 - (i * ↑(2 * M + 1) - ↑M)).toNat = 2 * M + 1 := by omega
  have h2 : (j * ↑(2 * M + 1) + ↑M + 1 - (j * ↑(2 * M + 1) - ↑M)).toNat = 2 * M + 1 := by omega
  rw [h1, h2, sq]

lemma image_swap_fenceBox (M : ℕ) (i j : ℤ) :
    (fenceBox M i j).image Prod.swap = fenceBox M j i := by
  rw [fenceBox_def, fenceBox_def, image_swap_rectBox]

private lemma exists_tile_index_of_mem_Icc {L M : ℕ} {x : ℤ}
    (hx : -((L * fenceSide M + M : ℕ) : ℤ) ≤ x ∧ x ≤ ((L * fenceSide M + M : ℕ) : ℤ)) :
    ∃ i ∈ Finset.Icc (-(L : ℤ)) L,
      i * fenceSide M - M ≤ x ∧ x ≤ i * fenceSide M + M := by
  let N : ℤ := (fenceSide M : ℤ)
  have hN_eq : N = 2 * M + 1 := by simp [N, fenceSide_def]
  have hN_pos : 0 < N := by simp [N, fenceSide_def]
  let i : ℤ := (x + M) / N
  have hdiv : N * i + (x + M) % N = x + M := Int.mul_ediv_add_emod (x + M) N
  have hmod0 : 0 ≤ (x + M) % N := Int.emod_nonneg (x + M) hN_pos.ne'
  have hmodN : (x + M) % N < N := Int.emod_lt_of_pos (x + M) hN_pos
  have h1 : i * N - M ≤ x := by nlinarith
  have h2 : x ≤ i * N + M := by nlinarith
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  have hL_hi : i < (L : ℤ) + 1 := by
    by_contra hge
    have hge' : (L : ℤ) + 1 ≤ i := not_lt.mp hge
    have : ((L : ℤ) + 1) * N ≤ i * N := mul_le_mul_of_nonneg_right hge' hN_pos.le
    push_cast at hx; nlinarith
  have hL_lo : -(L : ℤ) - 1 < i := by
    by_contra hle
    have hle' : i ≤ -(L : ℤ) - 1 := not_lt.mp hle
    have : i * N ≤ (-(L : ℤ) - 1) * N := mul_le_mul_of_nonneg_right hle' hN_pos.le
    push_cast at hx; nlinarith
  exact ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h1, h2⟩

/-- Every lattice point in `[- (L*N + M), L*N + M]^2` belongs to `fenceBox M i j` for some
`(i, j) ∈ [-L, L]^2`. -/
lemma mem_fenceBox_of_mem_rectBox {L M : ℕ} {z : ℤ × ℤ}
    (hz : z ∈ rectBox (-((L * fenceSide M + M : ℕ) : ℤ)) ((L * fenceSide M + M : ℕ) : ℤ)
      (-((L * fenceSide M + M : ℕ) : ℤ)) ((L * fenceSide M + M : ℕ) : ℤ)) :
    ∃ i ∈ Finset.Icc (-(L : ℤ)) L, ∃ j ∈ Finset.Icc (-(L : ℤ)) L, z ∈ fenceBox M i j := by
  rw [mem_rectBox_iff] at hz
  obtain ⟨i, hi, hxi⟩ := exists_tile_index_of_mem_Icc (L := L) (M := M) ⟨hz.1, hz.2.1⟩
  obtain ⟨j, hj, hyj⟩ := exists_tile_index_of_mem_Icc (L := L) (M := M) ⟨hz.2.2.1, hz.2.2.2⟩
  exact ⟨i, hi, j, hj, mem_fenceBox_iff.mpr ⟨hxi.1, hxi.2, hyj.1, hyj.2⟩⟩

/-- Plus-shaped 5-box neighborhood `fenceBox M i j` with its four orthogonal neighbors. -/
def fenceNbhd (M : ℕ) (i j : ℤ) : Finset (ℤ × ℤ) :=
  fenceBox M i j ∪ fenceBox M (i + 1) j ∪ fenceBox M (i - 1) j ∪
    fenceBox M i (j + 1) ∪ fenceBox M i (j - 1)

lemma fenceNbhd_def (M : ℕ) (i j : ℤ) :
    fenceNbhd M i j =
      fenceBox M i j ∪ fenceBox M (i + 1) j ∪ fenceBox M (i - 1) j ∪
        fenceBox M i (j + 1) ∪ fenceBox M i (j - 1) := by rfl

@[simp, grind =] lemma mem_fenceNbhd_iff {M : ℕ} {i j : ℤ} {z : ℤ × ℤ} :
    z ∈ fenceNbhd M i j ↔
      z ∈ fenceBox M i j ∨ z ∈ fenceBox M (i + 1) j ∨ z ∈ fenceBox M (i - 1) j ∨
        z ∈ fenceBox M i (j + 1) ∨ z ∈ fenceBox M i (j - 1) := by
  simp only [fenceNbhd_def, Finset.mem_union, or_assoc]

lemma fenceBox_subset_fenceNbhd (M : ℕ) (i j : ℤ) : fenceBox M i j ⊆ fenceNbhd M i j :=
  fun _ hz ↦ mem_fenceNbhd_iff.mpr (Or.inl hz)

lemma image_swap_fenceNbhd (M : ℕ) (i j : ℤ) :
    (fenceNbhd M i j).image Prod.swap = fenceNbhd M j i := by
  simp only [fenceNbhd_def, Finset.image_union, image_swap_fenceBox]
  ext z; simp only [Finset.mem_union]; tauto

lemma card_fenceNbhd_le (M : ℕ) (i j : ℤ) : (fenceNbhd M i j).card ≤ 5 * (fenceSide M) ^ 2 := by
  rw [fenceNbhd_def]
  have hle : ∀ (A B : Finset (ℤ × ℤ)) {m n}, A.card ≤ m → B.card ≤ n →
      (A ∪ B).card ≤ m + n := fun A B _ _ ha hb ↦
    le_trans (Finset.card_union_le A B) (Nat.add_le_add ha hb)
  have h1 := hle _ _ (hle _ _ (hle _ _ (hle _ _ (card_fenceBox M i j).le
    (card_fenceBox M (i + 1) j).le) (card_fenceBox M (i - 1) j).le)
    (card_fenceBox M i (j + 1)).le) (card_fenceBox M i (j - 1)).le
  linarith

private lemma exists_nbhd_box_of_mem_fenceNbhd {M : ℕ} {i j : ℤ} {z : ℤ × ℤ}
    (hz : z ∈ fenceNbhd M i j) :
    ∃ a b : ℤ, max (a - i).natAbs (b - j).natAbs ≤ 1 ∧ z ∈ fenceBox M a b := by
  rw [mem_fenceNbhd_iff] at hz
  rcases hz with h | h | h | h | h <;> exact ⟨_, _, by simp, h⟩

/-- Fence neighborhoods at `ℓ∞` grid distance `≥ 3` are pairwise disjoint. -/
lemma fenceNbhd_disjoint_of_max_ge_three {M : ℕ} {i₁ j₁ i₂ j₂ : ℤ}
    (hdist : 3 ≤ max (i₁ - i₂).natAbs (j₁ - j₂).natAbs) :
    Disjoint (fenceNbhd M i₁ j₁ : Set (ℤ × ℤ)) (fenceNbhd M i₂ j₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨a₁, b₁, h1, hzb1⟩ := exists_nbhd_box_of_mem_fenceNbhd (Finset.mem_coe.mp hz1)
  obtain ⟨a₂, b₂, h2, hzb2⟩ := exists_nbhd_box_of_mem_fenceNbhd (Finset.mem_coe.mp hz2)
  have hne : (a₁, b₁) ≠ (a₂, b₂) := by
    intro heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    omega
  exact Finset.disjoint_left.mp (fenceBox_disjoint hne) hzb1 hzb2

/-- Box `(i, j)` is a red fence if it contains an initial `.red` site and `fenceNbhd M i j` has no
initial `.blue` sites (`main.tex` lines 1264–1266). -/
def isRedFence (M : ℕ) (i j : ℤ) (ω : ℤ × ℤ → SiteColor) : Prop :=
  (∃ z ∈ fenceBox M i j, ω z = .red) ∧ ∀ z ∈ fenceNbhd M i j, ω z ≠ .blue

/-- Box `(i, j)` is a blue fence if it contains an initial `.blue` site and `fenceNbhd M i j` has
no initial `.red` sites. -/
def isBlueFence (M : ℕ) (i j : ℤ) (ω : ℤ × ℤ → SiteColor) : Prop :=
  (∃ z ∈ fenceBox M i j, ω z = .blue) ∧ ∀ z ∈ fenceNbhd M i j, ω z ≠ .red

lemma isRedFence_def (M : ℕ) (i j : ℤ) (ω : ℤ × ℤ → SiteColor) :
    isRedFence M i j ω ↔
      (∃ z ∈ fenceBox M i j, ω z = .red) ∧ ∀ z ∈ fenceNbhd M i j, ω z ≠ .blue := Iff.rfl

lemma isBlueFence_def (M : ℕ) (i j : ℤ) (ω : ℤ × ℤ → SiteColor) :
    isBlueFence M i j ω ↔
      (∃ z ∈ fenceBox M i j, ω z = .blue) ∧ ∀ z ∈ fenceNbhd M i j, ω z ≠ .red := Iff.rfl

lemma isBlueFence_iff_isRedFence_swap (M : ℕ) (i j : ℤ) (ω : ℤ × ℤ → SiteColor) :
    isBlueFence M i j ω ↔ isRedFence M j i (fun z ↦ (ω z.swap).swap) := by
  rw [isBlueFence_def, isRedFence_def]
  constructor
  · rintro ⟨⟨z, hz, hzb⟩, hnr⟩
    refine ⟨⟨z.swap, image_swap_fenceBox M i j ▸ Finset.mem_image_of_mem _ hz,
      by simp [hzb]⟩, fun w hw hwb ↦ ?_⟩
    have hws : w.swap ∈ fenceNbhd M i j := by
      have hw' : w ∈ (fenceNbhd M i j).image Prod.swap := (image_swap_fenceNbhd M i j).symm ▸ hw
      rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
      simpa using hu
    exact hnr w.swap hws (SiteColor.swap_eq_blue_iff.mp hwb)
  · rintro ⟨⟨w, hw, hwr⟩, hnb⟩
    refine ⟨⟨w.swap, ?_, SiteColor.swap_eq_red_iff.mp hwr⟩, fun z hz hzr ↦ ?_⟩
    · have hw' : w ∈ (fenceBox M i j).image Prod.swap := (image_swap_fenceBox M i j).symm ▸ hw
      rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
      simpa using hu
    · refine hnb z.swap (image_swap_fenceNbhd M i j ▸ Finset.mem_image_of_mem _ hz) ?_
      simp [hzr]

lemma measurableSet_blockSigma_isRedFence (M : ℕ) (i j : ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (fenceNbhd M i j : Set (ℤ × ℤ))]
      {ω | isRedFence M i j ω} := by
  refine measurableSet_blockSigma_finset_siteColor fun ω₁ ω₂ h ↦ ?_
  simp only [Set.mem_ofPred_eq, isRedFence_def]
  refine and_congr
    (exists_congr fun z ↦ and_congr_right fun hz ↦ by
      rw [h z (fenceBox_subset_fenceNbhd M i j hz)])
    (forall₂_congr fun z hz ↦ by rw [h z hz])

lemma measurableSet_blockSigma_isBlueFence (M : ℕ) (i j : ℤ) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun z (ω : ℤ × ℤ → SiteColor) ↦ ω z) (fenceNbhd M i j : Set (ℤ × ℤ))]
      {ω | isBlueFence M i j ω} := by
  refine measurableSet_blockSigma_finset_siteColor fun ω₁ ω₂ h ↦ ?_
  simp only [Set.mem_ofPred_eq, isBlueFence_def]
  refine and_congr
    (exists_congr fun z ↦ and_congr_right fun hz ↦ by
      rw [h z (fenceBox_subset_fenceNbhd M i j hz)])
    (forall₂_congr fun z hz ↦ by rw [h z hz])

lemma measurableSet_isRedFence (M : ℕ) (i j : ℤ) :
    MeasurableSet {ω : ℤ × ℤ → SiteColor | isRedFence M i j ω} :=
  (TauCeti.Probability.blockSigma_le (fenceNbhd M i j : Set (ℤ × ℤ))
    fun _ _ ↦ measurable_pi_apply _) _ (measurableSet_blockSigma_isRedFence M i j)

lemma measurableSet_isBlueFence (M : ℕ) (i j : ℤ) :
    MeasurableSet {ω : ℤ × ℤ → SiteColor | isBlueFence M i j ω} :=
  (TauCeti.Probability.blockSigma_le (fenceNbhd M i j : Set (ℤ × ℤ))
    fun _ _ ↦ measurable_pi_apply _) _ (measurableSet_blockSigma_isBlueFence M i j)

private lemma isChain_B3_head_last : ∀ (l : List (ℤ × ℤ)) (hl : l ≠ []),
    l.IsChain (fun a b ↦ a - b ∈ B3) →
    (l.head hl).2 = (l.getLast hl).2 ∧
      |(l.head hl).1 - (l.getLast hl).1| ≤ ((l.length - 1 : ℕ) : ℤ)
  | [], hl, _ => absurd rfl hl
  | [_], _, _ => by simp
  | a :: b :: tl, _, hcl => by
    rw [List.isChain_cons_cons] at hcl
    obtain ⟨hy, hx⟩ := isChain_B3_head_last (b :: tl) (List.cons_ne_nil b tl) hcl.2
    have hba : (b :: tl).head (List.cons_ne_nil b tl) = b := rfl
    have hlast_eq : (a :: b :: tl).getLast (List.cons_ne_nil a _) =
        (b :: tl).getLast (List.cons_ne_nil b tl) := rfl
    rw [hba] at hy hx; rw [List.head_cons, hlast_eq]
    have h1 : a.2 = b.2 ∧ |a.1 - b.1| ≤ 1 := by
      rcases mem_B3_iff.mp hcl.1 with h | h
      · have hf : a.1 - b.1 = 1 := by simpa [unitE1_def] using congrArg Prod.fst h
        have hs : a.2 - b.2 = 0 := by simpa [unitE1_def] using congrArg Prod.snd h
        exact ⟨by omega, by rw [hf]; norm_num⟩
      · have hf : a.1 - b.1 = -1 := by simpa [unitE1_def] using congrArg Prod.fst h
        have hs : a.2 - b.2 = 0 := by simpa [unitE1_def] using congrArg Prod.snd h
        exact ⟨by omega, by rw [hf]; norm_num⟩
    have htri : |a.1 - ((b :: tl).getLast (List.cons_ne_nil b tl)).1| ≤
        |a.1 - b.1| + |b.1 - ((b :: tl).getLast (List.cons_ne_nil b tl)).1| := by
      simpa [sub_eq_add_neg, add_assoc] using
        abs_sub_le a.1 b.1 (((b :: tl).getLast (List.cons_ne_nil b tl)).1)
    have hlen_c : ((a :: b :: tl).length - 1 : ℕ) = (b :: tl).length - 1 + 1 := by
      simp [List.length_cons]
    refine ⟨h1.1.trans hy, ?_⟩
    rw [hlen_c]; push_cast; linarith

private lemma stateAt_B3_R3_ne_blue_of_isRedFence {M : ℕ} {i j : ℤ} {ω : ℤ × ℤ → SiteColor}
    (coin : ℤ × ℤ → Bool) (hf : isRedFence M i j ω) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s ≤ (2 * M : ℝ)) {z : ℤ × ℤ}
    (hz1 : i * fenceSide M - M - 1 ≤ z.1 ∧ z.1 ≤ i * fenceSide M + M + 1)
    (hz2 : j * fenceSide M - M ≤ z.2 ∧ z.2 ≤ j * fenceSide M + M) :
    stateAt B3 R3 1 ω coin s z ≠ .blue := by
  intro hblue
  obtain ⟨γ, hγ, hhead, hlast, hch, hlen, _⟩ :=
    exists_blue_chain_of_stateAt_eq_blue one_pos hs0 hblue
  have hlen_le : γ.length - 1 ≤ 2 * M :=
    le_trans hlen (Nat.floor_le_of_le (by exact_mod_cast hs))
  have hlen_z : ((γ.length - 1 : ℕ) : ℤ) ≤ 2 * M := by omega
  obtain ⟨hy_eq, hx_diff⟩ := isChain_B3_head_last γ hγ hch
  rw [hlast] at hy_eq hx_diff
  have hx_abs := abs_le.mp (le_trans hx_diff hlen_z)
  have hN : (fenceSide M : ℤ) = 2 * M + 1 := by simp [fenceSide_def]
  rw [hN] at hz1
  have h_im : (i - 1) * (2 * (M : ℤ) + 1) = i * (2 * M + 1) - (2 * M + 1) := by ring
  have h_ip : (i + 1) * (2 * (M : ℤ) + 1) = i * (2 * M + 1) + (2 * M + 1) := by ring
  have hhead_mem : γ.head hγ ∈ fenceNbhd M i j := by
    rw [mem_fenceNbhd_iff]
    by_cases hlt : (γ.head hγ).1 < i * (2 * M + 1) - M
    · refine Or.inr (Or.inr (Or.inl (mem_fenceBox_iff.mpr ?_)))
      rw [hN, hy_eq]; exact ⟨by linarith, by linarith, hz2.1, hz2.2⟩
    · by_cases hle : (γ.head hγ).1 ≤ i * (2 * M + 1) + M
      · refine Or.inl (mem_fenceBox_iff.mpr ?_)
        rw [hN, hy_eq]; exact ⟨not_lt.mp hlt, hle, hz2.1, hz2.2⟩
      · refine Or.inr (Or.inl (mem_fenceBox_iff.mpr ?_))
        rw [hN, hy_eq]; exact ⟨by linarith, by linarith, hz2.1, hz2.2⟩
  exact hf.2 (γ.head hγ) hhead_mem hhead

private lemma red_col_reach_of_isRedFence {M : ℕ} {i j : ℤ} {ω : ℤ × ℤ → SiteColor}
    (coin : ℤ × ℤ → Bool) (hf : isRedFence M i j ω) {xR y₀ : ℤ}
    (hxR : i * fenceSide M - M ≤ xR ∧ xR ≤ i * fenceSide M + M)
    (hy₀ : j * fenceSide M - M ≤ y₀ ∧ y₀ ≤ j * fenceSide M + M) (hω_red : ω (xR, y₀) = .red)
    {dy : ℤ} (hdy : dy = 1 ∨ dy = -1) :
    ∀ d : ℕ, j * fenceSide M - M ≤ y₀ + d * dy → y₀ + d * dy ≤ j * fenceSide M + M →
      stateAt B3 R3 1 ω coin (d : ℝ) (xR, y₀ + d * dy) = .red
  | 0, _, _ => by simpa [stateAt_zero] using hω_red
  | k + 1, hk1, hk2 => by
    have ihk := red_col_reach_of_isRedFence coin hf hxR hy₀ hω_red hdy k
      (by rcases hdy with rfl | rfl <;> omega) (by rcases hdy with rfl | rfl <;> omega)
    have hkd : k + 1 ≤ 2 * M := by rcases hdy with rfl | rfl <;> omega
    have hs_lt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) * 1 := by
      rw [mul_one]; exact_mod_cast Nat.lt_succ_self k
    have hmem_R3 : (0, -dy) ∈ R3 := by
      rcases hdy with rfl | rfl <;> simp [mem_R3_iff, unitE2_def]
    have hstep_eq : (xR, y₀ + ((k + 1 : ℕ) : ℤ) * dy) + (0, -dy) = (xR, y₀ + (k : ℤ) * dy) := by
      ext <;> simp; ring
    have hred := stateAt_eq_red_of_no_blue_step one_pos (Nat.succ_pos k) hs_lt le_rfl hmem_R3
      (hstep_eq ▸ ihk) ?_ ?_
    · simpa using hred
    · exact hf.2 _ (fenceBox_subset_fenceNbhd M i j
        (mem_fenceBox_iff.mpr ⟨hxR.1, hxR.2, hk1, hk2⟩))
    · intro b hb s' hs0 hs'
      have hs'_le : s' ≤ (2 * M : ℝ) :=
        le_trans hs'.le (by rw [mul_one]; exact_mod_cast hkd)
      rw [mem_B3_iff, unitE1_def] at hb
      refine stateAt_B3_R3_ne_blue_of_isRedFence coin hf hs0 hs'_le ?_ ?_
      · rcases hb with rfl | rfl <;> exact ⟨by simp; omega, by simp; omega⟩
      · rcases hb with rfl | rfl <;> exact ⟨by simpa using hk1, by simpa using hk2⟩

/-- A red fence `isRedFence M i j ω` blocks horizontal blue crossing: there exists a column
`xR` in the box `[i * fenceSide M - M, i * fenceSide M + M]` such that every site `(xR, y)` across
the box height becomes `.red` by time `2 * M` and never turns `.blue`. -/
theorem exists_col_red_of_isRedFence {M : ℕ} {i j : ℤ} {ω : ℤ × ℤ → SiteColor}
    (coin : ℤ × ℤ → Bool) (hf : isRedFence M i j ω) :
    ∃ xR ∈ Finset.Icc (i * fenceSide M - M) (i * fenceSide M + M),
      ∀ y ∈ Finset.Icc (j * fenceSide M - M) (j * fenceSide M + M),
        (∀ t : ℝ, (2 * M : ℝ) ≤ t → stateAt B3 R3 1 ω coin t (xR, y) = .red) ∧
        (∀ t : ℝ, stateAt B3 R3 1 ω coin t (xR, y) ≠ .blue) := by
  rcases hf.1 with ⟨⟨xR, y₀⟩, hz₀, hω_red⟩
  rw [mem_fenceBox_iff] at hz₀
  dsimp at hz₀
  refine ⟨xR, Finset.mem_Icc.mpr ⟨hz₀.1, hz₀.2.1⟩, fun y hy ↦ ?_⟩
  rw [Finset.mem_Icc] at hy
  have h2M : stateAt B3 R3 1 ω coin (2 * M : ℝ) (xR, y) = .red := by
    let dy : ℤ := if y₀ ≤ y then 1 else -1
    let d : ℕ := if y₀ ≤ y then (y - y₀).toNat else (y₀ - y).toNat
    have hdy : dy = 1 ∨ dy = -1 := by dsimp [dy]; split_ifs <;> simp
    have hd_eq : y₀ + d * dy = y := by dsimp [dy, d]; split_ifs <;> omega
    have hd_le : (d : ℝ) ≤ (2 * M : ℝ) := by
      exact_mod_cast show d ≤ 2 * M by dsimp [d]; split_ifs <;> omega
    have hred_d := hd_eq ▸ red_col_reach_of_isRedFence coin hf ⟨hz₀.1, hz₀.2.1⟩
      ⟨hz₀.2.2.1, hz₀.2.2.2⟩ hω_red hdy d (by rw [hd_eq]; exact hy.1) (by rw [hd_eq]; exact hy.2)
    rw [stateAt_mono_time one_pos hd_le (by rw [hred_d]; decide), hred_d]
  have hge : ∀ t : ℝ, (2 * M : ℝ) ≤ t → stateAt B3 R3 1 ω coin t (xR, y) = .red :=
    fun t ht ↦ by rw [stateAt_mono_time one_pos ht (by rw [h2M]; decide), h2M]
  refine ⟨hge, fun t hblue ↦ ?_⟩
  by_cases ht0 : t ≤ 0
  · rw [stateAt_of_nonpos B3 R3 one_pos _ _ ht0] at hblue
    exact hf.2 (xR, y) (fenceBox_subset_fenceNbhd M i j
      (mem_fenceBox_iff.mpr ⟨hz₀.1, hz₀.2.1, hy.1, hy.2⟩)) hblue
  · have hmax := stateAt_mono_time one_pos (le_max_left t (2 * M : ℝ)) (by rw [hblue]; decide)
    rw [hblue, hge (max t (2 * M : ℝ)) (le_max_right _ _)] at hmax
    cases hmax

/-- Dual of `exists_col_red_of_isRedFence`: a blue fence `isBlueFence M i j ω` creates a solid
blue row across the box width by time `2 * M` that never turns `.red`. -/
theorem exists_row_blue_of_isBlueFence {M : ℕ} {i j : ℤ} {ω : ℤ × ℤ → SiteColor}
    (coin : ℤ × ℤ → Bool) (hf : isBlueFence M i j ω) :
    ∃ yB ∈ Finset.Icc (j * fenceSide M - M) (j * fenceSide M + M),
      ∀ x ∈ Finset.Icc (i * fenceSide M - M) (i * fenceSide M + M),
        (∀ t : ℝ, (2 * M : ℝ) ≤ t → stateAt B3 R3 1 ω coin t (x, yB) = .blue) ∧
        (∀ t : ℝ, stateAt B3 R3 1 ω coin t (x, yB) ≠ .red) := by
  let ω' : ℤ × ℤ → SiteColor := fun z ↦ (ω z.swap).swap
  let coin' : ℤ × ℤ → Bool := fun z ↦ !coin z.swap
  have hf' : isRedFence M j i ω' := (isBlueFence_iff_isRedFence_swap M i j ω).mp hf
  obtain ⟨yB, hyB, hprop⟩ := exists_col_red_of_isRedFence coin' hf'
  refine ⟨yB, hyB, fun x hx ↦ ?_⟩
  have hsw (t : ℝ) :
      stateAt B3 R3 1 ω' coin' t (yB, x) = (stateAt B3 R3 1 ω coin t (x, yB)).swap := by
    have h := stateAt_colorSwap_div (B := B3) (R := R3) one_pos ω coin t (x, yB)
    simpa [B3_image_swap, R3_image_swap, ω', coin'] using h
  refine ⟨fun t ht ↦ ?_, fun t hred ↦ ?_⟩
  · have h := (hprop x hx).1 t ht
    rw [hsw t, SiteColor.swap_eq_red_iff] at h
    exact h
  · have h := (hprop x hx).2 t
    rw [hsw t, hred, SiteColor.swap_red] at h
    exact h rfl

/-- Good fence configuration enclosing the origin component and its outer box boundary:
four fences along the coordinate axes inside `[-L, L]`, and surrounding red/blue fences at grid
coordinates `[-(2L+1), -(L+2)]` and `[L+2, 2L+1]` for all strips in `[-L, L]`. -/
def allFencesGood (L M : ℕ) (ω : ℤ × ℤ → SiteColor) : Prop :=
  (∃ i ∈ Finset.Icc (1 : ℤ) L, isRedFence M i 0 ω) ∧
  (∃ i ∈ Finset.Icc (-(L : ℤ)) (-1), isRedFence M i 0 ω) ∧
  (∃ j ∈ Finset.Icc (1 : ℤ) L, isBlueFence M 0 j ω) ∧
  (∃ j ∈ Finset.Icc (-(L : ℤ)) (-1), isBlueFence M 0 j ω) ∧
  (∀ j ∈ Finset.Icc (-(L : ℤ)) L,
    (∃ i ∈ Finset.Icc ((L : ℤ) + 2) (2 * L + 1), isRedFence M i j ω) ∧
    (∃ i ∈ Finset.Icc (-(2 * (L : ℤ) + 1)) (-((L : ℤ) + 2)), isRedFence M i j ω)) ∧
  (∀ i ∈ Finset.Icc (-(L : ℤ)) L,
    (∃ j ∈ Finset.Icc ((L : ℤ) + 2) (2 * L + 1), isBlueFence M i j ω) ∧
    (∃ j ∈ Finset.Icc (-(2 * (L : ℤ) + 1)) (-((L : ℤ) + 2)), isBlueFence M i j ω))

lemma allFencesGood_def (L M : ℕ) (ω : ℤ × ℤ → SiteColor) :
    allFencesGood L M ω ↔
      (∃ i ∈ Finset.Icc (1 : ℤ) L, isRedFence M i 0 ω) ∧
      (∃ i ∈ Finset.Icc (-(L : ℤ)) (-1), isRedFence M i 0 ω) ∧
      (∃ j ∈ Finset.Icc (1 : ℤ) L, isBlueFence M 0 j ω) ∧
      (∃ j ∈ Finset.Icc (-(L : ℤ)) (-1), isBlueFence M 0 j ω) ∧
      (∀ j ∈ Finset.Icc (-(L : ℤ)) L,
        (∃ i ∈ Finset.Icc ((L : ℤ) + 2) (2 * L + 1), isRedFence M i j ω) ∧
        (∃ i ∈ Finset.Icc (-(2 * (L : ℤ) + 1)) (-((L : ℤ) + 2)), isRedFence M i j ω)) ∧
      (∀ i ∈ Finset.Icc (-(L : ℤ)) L,
        (∃ j ∈ Finset.Icc ((L : ℤ) + 2) (2 * L + 1), isBlueFence M i j ω) ∧
        (∃ j ∈ Finset.Icc (-(2 * (L : ℤ) + 1)) (-((L : ℤ) + 2)), isBlueFence M i j ω)) :=
  Iff.rfl

lemma measurableSet_allFencesGood (L M : ℕ) :
    MeasurableSet {ω : ℤ × ℤ → SiteColor | allFencesGood L M ω} := by
  have hand : ∀ (P Q : (ℤ × ℤ → SiteColor) → Prop), MeasurableSet {ω | P ω} →
      MeasurableSet {ω | Q ω} → MeasurableSet {ω | P ω ∧ Q ω} := fun P Q hP hQ ↦ by
    rw [Set.ofPred_and]; exact hP.inter hQ
  have hbi : ∀ (S : Finset ℤ) (P : ℤ → (ℤ × ℤ → SiteColor) → Prop),
      (∀ k, MeasurableSet {ω | P k ω}) → MeasurableSet {ω | ∃ k ∈ S, P k ω} := fun S P hP ↦ by
    rw [show {ω | ∃ k ∈ S, P k ω} = ⋃ k ∈ S, {ω | P k ω} by ext ω; simp]
    exact Finset.measurableSet_biUnion S fun k _ ↦ hP k
  have hba : ∀ (S : Finset ℤ) (P : ℤ → (ℤ × ℤ → SiteColor) → Prop),
      (∀ k, MeasurableSet {ω | P k ω}) → MeasurableSet {ω | ∀ k ∈ S, P k ω} := fun S P hP ↦ by
    rw [show {ω | ∀ k ∈ S, P k ω} = ⋂ k ∈ S, {ω | P k ω} by ext ω; simp]
    exact Finset.measurableSet_biInter S fun k _ ↦ hP k
  simp only [allFencesGood_def]
  exact hand _ _ (hbi _ _ fun i ↦ measurableSet_isRedFence M i 0)
    (hand _ _ (hbi _ _ fun i ↦ measurableSet_isRedFence M i 0)
    (hand _ _ (hbi _ _ fun j ↦ measurableSet_isBlueFence M 0 j)
    (hand _ _ (hbi _ _ fun j ↦ measurableSet_isBlueFence M 0 j)
    (hand _ _ (hba _ _ fun j ↦ hand _ _ (hbi _ _ fun i ↦ measurableSet_isRedFence M i j)
        (hbi _ _ fun i ↦ measurableSet_isRedFence M i j))
      (hba _ _ fun i ↦ hand _ _ (hbi _ _ fun j ↦ measurableSet_isBlueFence M i j)
        (hbi _ _ fun j ↦ measurableSet_isBlueFence M i j))))))

end FencesAndCrossingObstruction

section RectangleEnclosureAndTransfer

/-- Exact integer-step chain lemma for `r = 1` (red): any `.red` site at time `t ≥ 0` is reached
by a `Nodup` causal chain `γ` in `R` at exact integer step `γ.length - 1 ≤ t`. -/
theorem stateAt_one_red_chain_time {B R : Finset (ℤ × ℤ)} {ω : ℤ × ℤ → SiteColor}
    {coin : ℤ × ℤ → Bool} {t : ℝ} (ht : 0 ≤ t) {x : ℤ × ℤ}
    (hx : stateAt B R 1 ω coin t x = .red) :
    ∃ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
      γ.Nodup ∧ ω (γ.head hγ) = .red ∧ γ.getLast hγ = x ∧
      γ.IsChain (fun u v ↦ u - v ∈ R) ∧ ((γ.length - 1 : ℕ) : ℝ) ≤ t ∧
      stateAt B R 1 ω coin ((γ.length - 1 : ℕ) : ℝ) x = .red ∧
      (∀ i : Fin γ.length, stateAt B R 1 ω coin (i : ℝ) (γ[i]) = .red) ∧
      (∀ z ∈ γ, ∀ s : ℝ, stateAt B R 1 ω coin s z ≠ .blue) := by
  obtain ⟨γ, hγ, hhead, hlast, hch, _, ks, hk0, hkmono, hkb, hkred, hkemp, hnb⟩ :=
    exists_red_chain_of_stateAt_eq_red one_pos ht hx
  have hks_eq : ∀ (i : ℕ) (hi : i < γ.length), ks ⟨i, hi⟩ = i := by
    intro i
    induction i with
    | zero => intro _; exact hk0
    | succ j ih =>
      intro hj1
      have hj : j < γ.length := Nat.lt_of_succ_lt hj1
      have ihj := ih hj
      have hlt : ks ⟨j, hj⟩ < ks ⟨j + 1, hj1⟩ :=
        hkmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      have hge : j + 1 ≤ ks ⟨j + 1, hj1⟩ := by omega
      by_contra hne
      have hlt_k : ((j + 1 : ℕ) : ℝ) < (ks ⟨j + 1, hj1⟩ : ℝ) * 1 := by
        rw [mul_one]; exact_mod_cast Nat.lt_of_le_of_ne hge (Ne.symm hne)
      have hemp := hkemp ⟨j + 1, hj1⟩ ((j + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) hlt_k
      simp only [Fin.getElem_fin] at hemp
      rw [stateAt_one_succ, growthTick_eq_empty_iff] at hemp
      refine hemp.2.2 ⟨⟨j + 1, Nat.succ_pos j, by simp⟩, γ[j] - γ[j + 1],
        (List.isChain_iff_getElem.mp hch) j hj1, ?_⟩
      rw [show γ[j + 1] + (γ[j] - γ[j + 1]) = γ[j] by abel]
      have hjred := hkred ⟨j, hj⟩
      simpa [ihj] using hjred
  have hnodup : γ.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hne : ∀ u v : Fin γ.length, u.1 < v.1 → γ[u.1] ≠ γ[v.1] := fun u v huv heq ↦ by
      have hred := hkred u
      rw [Fin.getElem_fin, hks_eq u.1 u.2, mul_one] at hred
      have hemp := hkemp v (u.1 : ℝ) (Nat.cast_nonneg u.1)
        (by rw [mul_one, hks_eq v.1 v.2]; exact_mod_cast huv)
      simp only [Fin.getElem_fin, heq] at hred hemp
      rw [hred] at hemp; cases hemp
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact absurd hij (hne i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (hne j i h)
  have hpos := List.length_pos_iff_ne_nil.mpr hγ
  let last : Fin γ.length := ⟨γ.length - 1, Nat.sub_lt hpos one_pos⟩
  have hlast_t := hkb last
  rw [hks_eq last.1 last.2, mul_one] at hlast_t
  have hlast_red := hkred last
  rw [hks_eq last.1 last.2, mul_one, Fin.getElem_fin, ← List.getLast_eq_getElem hγ, hlast]
    at hlast_red
  refine ⟨γ, hγ, hnodup, hhead, hlast, hch, hlast_t, hlast_red, fun i ↦ ?_, hnb⟩
  have hi := hkred i
  rwa [hks_eq i.1 i.2, mul_one] at hi

/-- Exact integer-step chain lemma for `r = 1` (blue): dual of `stateAt_one_red_chain_time`. -/
theorem stateAt_one_blue_chain_time {B R : Finset (ℤ × ℤ)} {ω : ℤ × ℤ → SiteColor}
    {coin : ℤ × ℤ → Bool} {t : ℝ} (ht : 0 ≤ t) {x : ℤ × ℤ}
    (hx : stateAt B R 1 ω coin t x = .blue) :
    ∃ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
      γ.Nodup ∧ ω (γ.head hγ) = .blue ∧ γ.getLast hγ = x ∧
      γ.IsChain (fun u v ↦ u - v ∈ B) ∧ ((γ.length - 1 : ℕ) : ℝ) ≤ t ∧
      stateAt B R 1 ω coin ((γ.length - 1 : ℕ) : ℝ) x = .blue ∧
      (∀ i : Fin γ.length, stateAt B R 1 ω coin (i : ℝ) (γ[i]) = .blue) ∧
      (∀ z ∈ γ, ∀ s : ℝ, stateAt B R 1 ω coin s z ≠ .red) := by
  have hsw := stateAt_colorSwap_div (B := B) (R := R) one_pos ω coin t x
  rw [div_one, div_one, hx, SiteColor.swap_blue] at hsw
  obtain ⟨γ', hγ', hnd', hhead', hlast', hch', hlen', hst', hsteps', hnb'⟩ :=
    stateAt_one_red_chain_time ht hsw
  let γ := γ'.map Prod.swap
  have hγ : γ ≠ [] := by simpa [γ] using hγ'
  have hst_sw : stateAt B R 1 ω coin ((γ.length - 1 : ℕ) : ℝ) x = .blue := by
    have h := stateAt_colorSwap_div (B := B) (R := R) one_pos ω coin
      ((γ'.length - 1 : ℕ) : ℝ) x
    rw [div_one, div_one, hst'] at h
    simpa [γ, SiteColor.swap_eq_red_iff] using h.symm
  refine ⟨γ, hγ, hnd'.map Prod.swap_injective, by simpa [γ] using hhead',
    by simp [γ, hlast'], ?_, by simpa [γ] using hlen', hst_sw, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]; intro i hi
    have hi' : i + 1 < γ'.length := by simpa [γ] using hi
    simp only [γ, List.getElem_map]
    rcases Finset.mem_image.mp ((List.isChain_iff_getElem.mp hch') i hi') with ⟨b, hbB, hbeq⟩
    rwa [show (γ'[i]).swap - (γ'[i + 1]).swap = (γ'[i] - γ'[i + 1]).swap by ext <;> simp,
      ← hbeq, Prod.swap_swap]
  · intro i
    have hi' : i.1 < γ'.length := by simpa [γ] using i.2
    have hsi := stateAt_colorSwap_div (B := B) (R := R) one_pos ω coin (i.1 : ℝ)
      (γ'[i.1]'hi').swap
    rw [div_one, div_one, Prod.swap_swap] at hsi
    have hstep := hsteps' ⟨i.1, hi'⟩
    rw [Fin.getElem_fin] at hstep
    rw [hstep] at hsi
    simpa [γ] using (SiteColor.swap_eq_red_iff.mp hsi.symm)
  · intro z hz s hred
    simp only [γ, List.mem_map] at hz
    rcases hz with ⟨w, hw, rfl⟩
    have hsi := stateAt_colorSwap_div (B := B) (R := R) one_pos ω coin s w.swap
    rw [div_one, div_one, Prod.swap_swap, hred, SiteColor.swap_red] at hsi
    exact hnb' w hw s hsi

/-- Deterministic time horizon `(4 * L + 5) * fenceSide M` by which all four outer boundary edges
of the origin's `foreverEmpty` rectangle reach their final colors. -/
def T_fence (L M : ℕ) : ℕ := (4 * L + 5) * fenceSide M

lemma T_fence_def (L M : ℕ) : T_fence L M = (4 * L + 5) * fenceSide M := by rfl
lemma T_fence_eq (L M : ℕ) : T_fence L M = (4 * L + 5) * (2 * M + 1) := by rfl

private lemma foreverEmpty_corner_step {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    {x y dx dy : ℤ} (hdx : dx = 1 ∨ dx = -1) (hdy : dy = 1 ∨ dy = -1)
    (hx : foreverEmpty B3 R3 1 ω coin (x + dx, y))
    (hy : foreverEmpty B3 R3 1 ω coin (x, y + dy)) :
    foreverEmpty B3 R3 1 ω coin (x + dx, y + dy) := by
  rw [foreverEmpty_iff_forall_nat one_pos]
  intro N
  have hnb : stateAt B3 R3 1 ω coin (N : ℝ) (x + dx, y + dy) ≠ .blue := fun hb ↦ by
    have hdx_mem : (dx, 0) ∈ B3 := by
      rcases hdx with rfl | rfl <;> simp [mem_B3_iff, unitE1_def]
    have hadd : (x, y + dy) + (dx, 0) = (x + dx, y + dy) := by ext <;> simp
    have hne := stateAt_ne_empty_of_blue_step one_pos (Nat.succ_pos N)
      (by exact_mod_cast Nat.lt_succ_self N) le_rfl hdx_mem (hadd.symm ▸ hb)
    exact hne (hy ((N + 1 : ℕ) : ℝ) (Nat.cast_nonneg _))
  have hnr : stateAt B3 R3 1 ω coin (N : ℝ) (x + dx, y + dy) ≠ .red := fun hr ↦ by
    have hdy_mem : (0, dy) ∈ R3 := by
      rcases hdy with rfl | rfl <;> simp [mem_R3_iff, unitE2_def]
    have hadd : (x + dx, y) + (0, dy) = (x + dx, y + dy) := by ext <;> simp
    have hs : (N : ℝ) < ((N + 1 : ℕ) : ℝ) * 1 := by
      rw [mul_one]; exact_mod_cast Nat.lt_succ_self N
    have hne := stateAt_ne_empty_of_red_step one_pos (Nat.succ_pos N) hs le_rfl
      hdy_mem (hadd.symm ▸ hr)
    exact hne (hx (((N + 1 : ℕ) : ℝ) * 1) (by positivity))
  cases h : stateAt B3 R3 1 ω coin (N : ℝ) (x + dx, y + dy) <;> simp_all

private lemma foreverEmpty_quadrant {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    {dx dy : ℤ} (hdx : dx = 1 ∨ dx = -1) (hdy : dy = 1 ∨ dy = -1)
    {Nx Ny : ℕ}
    (hx_ax : ∀ a : ℕ, a ≤ Nx → foreverEmpty B3 R3 1 ω coin ((a : ℤ) * dx, 0))
    (hy_ax : ∀ b : ℕ, b ≤ Ny → foreverEmpty B3 R3 1 ω coin (0, (b : ℤ) * dy)) :
    ∀ a b : ℕ, a ≤ Nx → b ≤ Ny → foreverEmpty B3 R3 1 ω coin ((a : ℤ) * dx, (b : ℤ) * dy) := by
  intro a
  induction a with
  | zero => intro b _ hb; simpa using hy_ax b hb
  | succ i iha =>
    intro b hi hb
    induction b with
    | zero => simpa using hx_ax (i + 1) hi
    | succ j ihb =>
      have h1 : foreverEmpty B3 R3 1 ω coin ((i : ℤ) * dx, (j : ℤ) * dy + dy) := by
        have h := iha (j + 1) (Nat.le_of_succ_le hi) hb
        rwa [show ((j + 1 : ℕ) : ℤ) * dy = (j : ℤ) * dy + dy by push_cast; ring] at h
      have h2 : foreverEmpty B3 R3 1 ω coin ((i : ℤ) * dx + dx, (j : ℤ) * dy) := by
        have h := ihb (Nat.le_of_succ_le hb)
        rwa [show ((i + 1 : ℕ) : ℤ) * dx = (i : ℤ) * dx + dx by push_cast; ring] at h
      have hc := foreverEmpty_corner_step hdx hdy h2 h1
      rwa [← show ((i + 1 : ℕ) : ℤ) * dx = (i : ℤ) * dx + dx by push_cast; ring,
        ← show ((j + 1 : ℕ) : ℤ) * dy = (j : ℤ) * dy + dy by push_cast; ring] at hc

private lemma foreverEmpty_rectBox_of_axes {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    {xL xR yB yT : ℤ} (hxL : xL ≤ 0) (hxR : 0 ≤ xR) (hyB : yB ≤ 0) (hyT : 0 ≤ yT)
    (hx : ∀ u ∈ Finset.Icc xL xR, foreverEmpty B3 R3 1 ω coin (u, 0))
    (hy : ∀ v ∈ Finset.Icc yB yT, foreverEmpty B3 R3 1 ω coin (0, v)) :
    ∀ z ∈ rectBox xL xR yB yT, foreverEmpty B3 R3 1 ω coin z := by
  rintro ⟨u, v⟩ hz
  rw [mem_rectBox_iff] at hz
  have h1d : ∀ (a lo hi : ℤ), lo ≤ 0 → 0 ≤ hi → lo ≤ a → a ≤ hi →
      ∃ (d : ℤ) (n : ℕ), (d = 1 ∨ d = -1) ∧ (n : ℤ) * d = a ∧
        ∀ k : ℕ, k ≤ n → (k : ℤ) * d ∈ Finset.Icc lo hi := fun a lo hi hlo hhi hla hah ↦ by
    by_cases ha : 0 ≤ a
    · refine ⟨1, a.toNat, Or.inl rfl, by rw [Int.toNat_of_nonneg ha, mul_one], fun k hk ↦ ?_⟩
      have hk' : (k : ℤ) ≤ a := Int.toNat_of_nonneg ha ▸ Int.ofNat_le.mpr hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · refine ⟨-1, (-a).toNat, Or.inr rfl,
        by rw [Int.toNat_of_nonneg (by omega), mul_neg_one, neg_neg], fun k hk ↦ ?_⟩
      have hk' : (k : ℤ) ≤ -a := Int.toNat_of_nonneg (by omega : 0 ≤ -a) ▸ Int.ofNat_le.mpr hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨dx, nx, hdx, hnx, hax⟩ := h1d u xL xR hxL hxR hz.1 hz.2.1
  obtain ⟨dy, ny, hdy, hny, hay⟩ := h1d v yB yT hyB hyT hz.2.2.1 hz.2.2.2
  have huv : ((nx : ℤ) * dx, (ny : ℤ) * dy) = (u, v) := Prod.ext hnx hny
  rw [← huv]
  exact foreverEmpty_quadrant hdx hdy (fun k hk ↦ hx _ (hax k hk)) (fun k hk ↦ hy _ (hay k hk))
    nx ny le_rfl le_rfl

private lemma outer_red_edge_time_le {L M : ℕ} {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    {xE yB yT : ℤ}
    (hxE : xE ∈ Finset.Icc (-((L * fenceSide M + M : ℕ) : ℤ)) ((L * fenceSide M + M : ℕ) : ℤ))
    (hyB_box : -((L * fenceSide M + M : ℕ) : ℤ) ≤ yB) (hyB0 : yB ≤ 0)
    (hyT0 : 0 ≤ yT) (hyT_box : yT ≤ ((L * fenceSide M + M : ℕ) : ℤ))
    (hfence : ∀ i ∈ Finset.Icc (-(L : ℤ)) L,
      (∃ j ∈ Finset.Icc ((L : ℤ) + 2) (2 * L + 1), isBlueFence M i j ω) ∧
      (∃ j ∈ Finset.Icc (-(2 * (L : ℤ) + 1)) (-((L : ℤ) + 2)), isBlueFence M i j ω))
    (hnot0 : ¬ foreverEmpty B3 R3 1 ω coin (xE, 0))
    (hnoblue : ∀ y ∈ Finset.Icc yB yT, ∀ t : ℝ, 0 ≤ t →
      stateAt B3 R3 1 ω coin t (xE, y) ≠ .blue) :
    ∀ y ∈ Finset.Icc yB yT, stateAt B3 R3 1 ω coin (T_fence L M : ℝ) (xE, y) = .red := by
  have hev0 : eventuallyRed B3 R3 1 ω coin (xE, 0) := by
    rcases eventuallyBlue_or_eventuallyRed_or_foreverEmpty B3 R3 1 ω coin (xE, 0) with
      ⟨t, ht, hb⟩ | hr | hemp
    · exact absurd hb (hnoblue 0 (Finset.mem_Icc.mpr ⟨hyB0, hyT0⟩) t ht)
    · exact hr
    · exact absurd hemp hnot0
  have hev_step : ∀ dy : ℤ, dy = 1 ∨ dy = -1 → ∀ d : ℕ,
      yB ≤ (d : ℤ) * dy → (d : ℤ) * dy ≤ yT →
      eventuallyRed B3 R3 1 ω coin (xE, (d : ℤ) * dy) := by
    intro dy hdy d
    induction d with
    | zero => intro _ _; simpa using hev0
    | succ k ih =>
      intro hk1 hk2
      obtain ⟨K, hred⟩ := (eventuallyRed_iff_exists_nat one_pos).mp
        (ih (by rcases hdy with rfl | rfl <;> omega) (by rcases hdy with rfl | rfl <;> omega))
      have hlt : (K : ℝ) * 1 < ((K + 1 : ℕ) : ℝ) * 1 := by
        rw [mul_one, mul_one]; exact_mod_cast Nat.lt_succ_self K
      have hmem : (0, -dy) ∈ R3 := by
        rcases hdy with rfl | rfl <;> simp [mem_R3_iff, unitE2_def]
      have hpt : (xE, ((k + 1 : ℕ) : ℤ) * dy) + (0, -dy) = (xE, (k : ℤ) * dy) := by
        ext <;> simp; ring
      have hne := stateAt_ne_empty_of_red_step one_pos (Nat.succ_pos K) hlt le_rfl hmem
        (hpt ▸ hred)
      have hnb := hnoblue (((k + 1 : ℕ) : ℤ) * dy) (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
        (((K + 1 : ℕ) : ℝ) * 1) (by positivity)
      refine ⟨((K + 1 : ℕ) : ℝ) * 1, by positivity, ?_⟩
      cases hval : stateAt B3 R3 1 ω coin (((K + 1 : ℕ) : ℝ) * 1) (xE, ((k + 1 : ℕ) : ℤ) * dy)
      · exact absurd hval hnb
      · exact absurd hval hne
      · rfl
  have hev_all : ∀ y ∈ Finset.Icc yB yT, eventuallyRed B3 R3 1 ω coin (xE, y) := fun y hy ↦ by
    rw [Finset.mem_Icc] at hy
    by_cases hy0 : 0 ≤ y
    · simpa [Int.toNat_of_nonneg hy0] using hev_step 1 (Or.inl rfl) y.toNat (by omega) (by omega)
    · have hy' : 0 ≤ -y := by omega
      simpa [Int.toNat_of_nonneg hy'] using
        hev_step (-1) (Or.inr rfl) (-y).toNat (by omega) (by omega)
  have hxE_mem := Finset.mem_Icc.mp hxE
  obtain ⟨i₀, hi₀, hi₀_x⟩ := exists_tile_index_of_mem_Icc (L := L) (M := M) hxE_mem
  obtain ⟨⟨j_top, hj_top, hf_top⟩, ⟨j_bot, hj_bot, hf_bot⟩⟩ := hfence i₀ hi₀
  obtain ⟨y_top, hy_top, hcol_top⟩ := exists_row_blue_of_isBlueFence coin hf_top
  obtain ⟨y_bot, hy_bot, hcol_bot⟩ := exists_row_blue_of_isBlueFence coin hf_bot
  rw [Finset.mem_Icc] at hj_top hj_bot hy_top hy_bot
  have hN : (fenceSide M : ℤ) = 2 * M + 1 := by simp [fenceSide_def]
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  have htop_lb : ((L * fenceSide M + M : ℕ) : ℤ) < y_top := by
    have : ((L : ℤ) + 2) * fenceSide M ≤ j_top * fenceSide M :=
      mul_le_mul_of_nonneg_right hj_top.1 (Int.natCast_nonneg _)
    push_cast [hN] at *; nlinarith
  have htop_ub : y_top ≤ ((2 * L + 1 : ℕ) : ℤ) * fenceSide M + M := by
    have : j_top * fenceSide M ≤ (2 * (L : ℤ) + 1) * fenceSide M :=
      mul_le_mul_of_nonneg_right hj_top.2 (Int.natCast_nonneg _)
    push_cast at *; linarith
  have hbot_ub : y_bot < -((L * fenceSide M + M : ℕ) : ℤ) := by
    have : j_bot * fenceSide M ≤ (-((L : ℤ) + 2)) * fenceSide M :=
      mul_le_mul_of_nonneg_right hj_bot.2 (Int.natCast_nonneg _)
    push_cast [hN] at *; nlinarith
  have hbot_lb : -(((2 * L + 1 : ℕ) : ℤ) * fenceSide M + M) ≤ y_bot := by
    have : (-(2 * (L : ℤ) + 1)) * fenceSide M ≤ j_bot * fenceSide M :=
      mul_le_mul_of_nonneg_right hj_bot.1 (Int.natCast_nonneg _)
    push_cast at *; linarith
  intro y hy
  obtain ⟨t, ht, hred⟩ := hev_all y hy
  obtain ⟨γ, hγ, hnd, _, hlast, hch, _, hst, _, hnb⟩ := stateAt_one_red_chain_time ht hred
  have hpos := List.length_pos_iff_ne_nil.mpr hγ
  have hback : ∀ (d : ℕ) (hd : d < γ.length),
      γ[γ.length - 1 - d].1 = xE ∧
      y_bot < γ[γ.length - 1 - d].2 ∧ γ[γ.length - 1 - d].2 < y_top := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : γ[γ.length - 1 - 0] = (xE, y) := by
        simpa [List.getLast_eq_getElem hγ] using hlast
      have hym := Finset.mem_Icc.mp hy
      rw [heq]; exact ⟨rfl, by omega, by omega⟩
    | succ d' ih =>
      intro hd'
      have ih' := ih (Nat.lt_of_succ_lt hd')
      let a := γ.length - 1 - (d' + 1)
      let b := γ.length - 1 - d'
      have hba_lt : b < γ.length := by omega
      have ha1_lt : a + 1 < γ.length := by omega
      have hstep := (List.isChain_iff_getElem.mp hch) a ha1_lt
      have hget : γ[a + 1]'ha1_lt = γ[b]'hba_lt := by congr 1; omega
      rw [hget] at hstep
      have ha_mem : γ[a] ∈ γ := List.getElem_mem (by omega)
      have hm := mem_R3_iff.mp hstep
      have hx_eq : γ[a].1 = xE := by
        have h1 : γ[a].1 - γ[b].1 = 0 := by
          rcases hm with h | h <;> simpa [unitE2_def] using congrArg Prod.fst h
        have ihb : γ[b].1 = xE := ih'.1
        omega
      have hy_diff : |γ[a].2 - γ[b].2| ≤ 1 := by
        rcases hm with h | h
        · have : γ[a].2 - γ[b].2 = 1 := by simpa [unitE2_def] using congrArg Prod.snd h
          rw [this]; norm_num
        · have : γ[a].2 - γ[b].2 = -1 := by simpa [unitE2_def] using congrArg Prod.snd h
          rw [this]; norm_num
      have hne_top : γ[a].2 ≠ y_top := fun hyeq ↦ hnb γ[a] ha_mem (2 * M : ℝ)
        (by
          have hpt : γ[a] = (xE, y_top) := Prod.ext hx_eq hyeq
          rw [hpt]; exact (hcol_top xE (Finset.mem_Icc.mpr hi₀_x)).1 _ le_rfl)
      have hne_bot : γ[a].2 ≠ y_bot := fun hyeq ↦ hnb γ[a] ha_mem (2 * M : ℝ)
        (by
          have hpt : γ[a] = (xE, y_bot) := Prod.ext hx_eq hyeq
          rw [hpt]; exact (hcol_bot xE (Finset.mem_Icc.mpr hi₀_x)).1 _ le_rfl)
      have hy_ab := abs_le.mp hy_diff
      have ih1 : y_bot < γ[b].2 := ih'.2.1
      have ih2 : γ[b].2 < y_top := ih'.2.2
      exact ⟨hx_eq, by change y_bot < γ[a].2; omega, by change γ[a].2 < y_top; omega⟩
  have hchain_prop : ∀ (k : ℕ) (hk : k < γ.length),
      γ[k].1 = xE ∧ y_bot < γ[k].2 ∧ γ[k].2 < y_top := fun k hk ↦ by
    simpa [show γ.length - 1 - (γ.length - 1 - k) = k by omega] using
      hback (γ.length - 1 - k) (by omega)
  let box : Finset (ℤ × ℤ) := ({xE} : Finset ℤ) ×ˢ Finset.Icc y_bot y_top
  have hsub : ∀ z ∈ γ, z ∈ box := fun z hz ↦ by
    rcases List.getElem_of_mem hz with ⟨k, hk, rfl⟩
    have hp := hchain_prop k hk
    simp only [box, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
    exact ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
  have hlen_le_box : γ.length ≤ box.card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun z hz ↦ hsub z (List.mem_toFinset.mp hz)
  have hbox_card : box.card ≤ (4 * L + 3) * fenceSide M := by
    rw [Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
    have : y_top + 1 - y_bot ≤ ((4 * L + 3 : ℕ) : ℤ) * fenceSide M := by
      push_cast [hN] at *; nlinarith
    omega
  have hlen_le : γ.length - 1 ≤ T_fence L M := by
    have : γ.length - 1 ≤ (4 * L + 3) * fenceSide M := by omega
    rw [T_fence_def]
    exact le_trans this (Nat.mul_le_mul_right _ (by omega))
  rw [stateAt_mono_time one_pos (Nat.cast_le.mpr hlen_le) (by rw [hst]; decide), hst]

private lemma outer_blue_edge_time_le {L M : ℕ} {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    {yE xL xR : ℤ}
    (hyE : yE ∈ Finset.Icc (-((L * fenceSide M + M : ℕ) : ℤ)) ((L * fenceSide M + M : ℕ) : ℤ))
    (hxL_box : -((L * fenceSide M + M : ℕ) : ℤ) ≤ xL) (hxL0 : xL ≤ 0)
    (hxR0 : 0 ≤ xR) (hxR_box : xR ≤ ((L * fenceSide M + M : ℕ) : ℤ))
    (hfence : ∀ j ∈ Finset.Icc (-(L : ℤ)) L,
      (∃ i ∈ Finset.Icc ((L : ℤ) + 2) (2 * L + 1), isRedFence M i j ω) ∧
      (∃ i ∈ Finset.Icc (-(2 * (L : ℤ) + 1)) (-((L : ℤ) + 2)), isRedFence M i j ω))
    (hnot0 : ¬ foreverEmpty B3 R3 1 ω coin (0, yE))
    (hnored : ∀ x ∈ Finset.Icc xL xR, ∀ t : ℝ, 0 ≤ t → stateAt B3 R3 1 ω coin t (x, yE) ≠ .red) :
    ∀ x ∈ Finset.Icc xL xR, stateAt B3 R3 1 ω coin (T_fence L M : ℝ) (x, yE) = .blue := by
  let ω' : ℤ × ℤ → SiteColor := fun z ↦ (ω z.swap).swap
  let coin' : ℤ × ℤ → Bool := fun z ↦ !coin z.swap
  have hsw (t : ℝ) (z : ℤ × ℤ) :
      stateAt B3 R3 1 ω' coin' t z.swap = (stateAt B3 R3 1 ω coin t z).swap := by
    have h := stateAt_colorSwap_div (B := B3) (R := R3) one_pos ω coin t z
    simpa [B3_image_swap, R3_image_swap, ω', coin'] using h
  have hfence' : ∀ i ∈ Finset.Icc (-(L : ℤ)) L,
      (∃ j ∈ Finset.Icc ((L : ℤ) + 2) (2 * L + 1), isBlueFence M i j ω') ∧
      (∃ j ∈ Finset.Icc (-(2 * (L : ℤ) + 1)) (-((L : ℤ) + 2)), isBlueFence M i j ω') := by
    intro i hi
    rcases hfence i hi with ⟨⟨j1, hj1, h1⟩, ⟨j2, hj2, h2⟩⟩
    have hswap_iff : ∀ a b, isBlueFence M a b ω' ↔ isRedFence M b a ω := fun a b ↦ by
      rw [isBlueFence_iff_isRedFence_swap]; simp [ω']
    exact ⟨⟨j1, hj1, (hswap_iff i j1).mpr h1⟩, ⟨j2, hj2, (hswap_iff i j2).mpr h2⟩⟩
  have hnot0' : ¬ foreverEmpty B3 R3 1 ω' coin' (yE, 0) := fun hemp ↦ hnot0 fun t ht ↦ by
    have h := hsw t (0, yE)
    rw [Prod.swap_prod_mk, hemp t ht] at h
    exact SiteColor.swap_eq_empty_iff.mp h.symm
  have hnoblue' : ∀ x ∈ Finset.Icc xL xR, ∀ t : ℝ, 0 ≤ t →
      stateAt B3 R3 1 ω' coin' t (yE, x) ≠ .blue := fun x hx t ht hb ↦ by
    have h := hsw t (x, yE)
    rw [Prod.swap_prod_mk, hb, eq_comm, SiteColor.swap_eq_blue_iff] at h
    exact hnored x hx t ht h
  intro x hx
  have hr := outer_red_edge_time_le hyE hxL_box hxL0 hxR0 hxR_box hfence' hnot0' hnoblue' x hx
  have h := hsw (T_fence L M : ℝ) (x, yE)
  rw [Prod.swap_prod_mk, hr, eq_comm, SiteColor.swap_eq_red_iff] at h
  exact h

private lemma exists_first_exit {P : ℤ × ℤ → Prop} {f : ℕ → ℤ × ℤ} {b : ℕ}
    (h0 : P (f 0)) (hnot : ¬ P (f b)) :
    ∃ n : ℕ, n < b ∧ (∀ u ≤ n, P (f u)) ∧ ¬ P (f (n + 1)) := by
  classical
  let k := Nat.find (⟨b, hnot⟩ : ∃ m, ¬ P (f m))
  have hk_spec : ¬ P (f k) := Nat.find_spec (⟨b, hnot⟩ : ∃ m, ¬ P (f m))
  have hk_le : k ≤ b := Nat.find_min' _ hnot
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h ↦ hk_spec (h ▸ h0)
  refine ⟨k - 1, by omega, fun u hu ↦ by_contra fun hnu ↦ ?_, by rwa [Nat.sub_add_cancel hk_pos]⟩
  exact Nat.find_min (⟨b, hnot⟩ : ∃ m, ¬ P (f m)) (by omega : u < k) hnu

/-- `q = 0` rectangle enclosure (`main.tex` lines 1276–1300): when `1 ≤ L`, `allFencesGood L M ω`,
and `(0, 0)` is forever empty under `(B3, R3, r = 1)`, the forever-empty component containing
`(0, 0)` contains a rectangle `[xL, xR] × [yB, yT]` strictly inside `[-(L*N+M), L*N+M]^2` whose
four outer edges are completely filled with blue (top/bottom) and red (left/right) by time
`T_fence L M`. -/
theorem foreverEmpty_rectBox_enclosure {L M : ℕ} (hL : 1 ≤ L)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool}
    (hfence : allFencesGood L M ω) (h0 : foreverEmpty B3 R3 1 ω coin (0, 0)) :
    ∃ (xL xR yB yT : ℤ),
      xL ≤ 0 ∧ 0 ≤ xR ∧ yB ≤ 0 ∧ 0 ≤ yT ∧
      -((L * fenceSide M + M : ℕ) : ℤ) < xL ∧ xR < ((L * fenceSide M + M : ℕ) : ℤ) ∧
      -((L * fenceSide M + M : ℕ) : ℤ) < yB ∧ yT < ((L * fenceSide M + M : ℕ) : ℤ) ∧
      (∀ z ∈ rectBox xL xR yB yT, foreverEmpty B3 R3 1 ω coin z) ∧
      (∀ x ∈ Finset.Icc xL xR,
        stateAt B3 R3 1 ω coin (T_fence L M : ℝ) (x, yT + 1) = .blue ∧
        stateAt B3 R3 1 ω coin (T_fence L M : ℝ) (x, yB - 1) = .blue) ∧
      (∀ y ∈ Finset.Icc yB yT,
        stateAt B3 R3 1 ω coin (T_fence L M : ℝ) (xR + 1, y) = .red ∧
        stateAt B3 R3 1 ω coin (T_fence L M : ℝ) (xL - 1, y) = .red) := by
  let Rbox : ℤ := ((L * fenceSide M + M : ℕ) : ℤ)
  have hN : (fenceSide M : ℤ) = 2 * M + 1 := by simp [fenceSide_def]
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  obtain ⟨⟨iRp, hiRp, hfRp⟩, ⟨iRm, hiRm, hfRm⟩, ⟨jBp, hjBp, hfBp⟩, ⟨jBm, hjBm, hfBm⟩,
    hf_vert, hf_horiz⟩ := hfence
  obtain ⟨xRp, hxRp, hcolRp⟩ := exists_col_red_of_isRedFence coin hfRp
  obtain ⟨xRm, hxRm, hcolRm⟩ := exists_col_red_of_isRedFence coin hfRm
  obtain ⟨yTp, hyTp, hrowTp⟩ := exists_row_blue_of_isBlueFence coin hfBp
  obtain ⟨yBm, hyBm, hrowBm⟩ := exists_row_blue_of_isBlueFence coin hfBm
  rw [Finset.mem_Icc] at hiRp hiRm hjBp hjBm hxRp hxRm hyTp hyBm
  have hL_pos : (1 : ℤ) ≤ L := by exact_mod_cast hL
  have hmul : ∀ {a b : ℤ}, a ≤ b → a * (fenceSide M : ℤ) ≤ b * (fenceSide M : ℤ) := fun h ↦
    mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)
  have hxRp_pos : 0 < xRp ∧ xRp ≤ Rbox := by
    have h1 := hmul hiRp.1; have h2 := hmul hiRp.2
    push_cast [Rbox, hN] at *; exact ⟨by linarith, by linarith⟩
  have hxRm_neg : -Rbox ≤ xRm ∧ xRm < 0 := by
    have h1 := hmul hiRm.1; have h2 := hmul hiRm.2
    push_cast [Rbox, hN] at *; exact ⟨by linarith, by linarith⟩
  have hyTp_pos : 0 < yTp ∧ yTp ≤ Rbox := by
    have h1 := hmul hjBp.1; have h2 := hmul hjBp.2
    push_cast [Rbox, hN] at *; exact ⟨by linarith, by linarith⟩
  have hyBm_neg : -Rbox ≤ yBm ∧ yBm < 0 := by
    have h1 := hmul hjBm.1; have h2 := hmul hjBm.2
    push_cast [Rbox, hN] at *; exact ⟨by linarith, by linarith⟩
  have hnot_xRp : ¬ foreverEmpty B3 R3 1 ω coin (xRp, 0) := fun h ↦ by
    have hr := (hcolRp 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 (2 * M : ℝ) le_rfl
    rw [h (2 * M : ℝ) (by positivity)] at hr; cases hr
  have hnot_xRm : ¬ foreverEmpty B3 R3 1 ω coin (xRm, 0) := fun h ↦ by
    have hr := (hcolRm 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 (2 * M : ℝ) le_rfl
    rw [h (2 * M : ℝ) (by positivity)] at hr; cases hr
  have hnot_yTp : ¬ foreverEmpty B3 R3 1 ω coin (0, yTp) := fun h ↦ by
    have hb := (hrowTp 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 (2 * M : ℝ) le_rfl
    rw [h (2 * M : ℝ) (by positivity)] at hb; cases hb
  have hnot_yBm : ¬ foreverEmpty B3 R3 1 ω coin (0, yBm) := fun h ↦ by
    have hb := (hrowBm 0 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1 (2 * M : ℝ) le_rfl
    rw [h (2 * M : ℝ) (by positivity)] at hb; cases hb
  obtain ⟨nR, hnR_lt, hxR_emp, hxR_not⟩ := exists_first_exit (b := xRp.toNat)
    (P := foreverEmpty B3 R3 1 ω coin) (f := fun u ↦ ((u : ℤ), 0))
    (by simpa using h0) (by simpa [Int.toNat_of_nonneg hxRp_pos.1.le] using hnot_xRp)
  obtain ⟨nL, hnL_lt, hxL_emp, hxL_not⟩ := exists_first_exit (b := (-xRm).toNat)
    (P := foreverEmpty B3 R3 1 ω coin) (f := fun u ↦ (-(u : ℤ), 0))
    (by simpa using h0) (by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -xRm)] using hnot_xRm)
  obtain ⟨nT, hnT_lt, hyT_emp, hyT_not⟩ := exists_first_exit (b := yTp.toNat)
    (P := foreverEmpty B3 R3 1 ω coin) (f := fun v ↦ (0, (v : ℤ)))
    (by simpa using h0) (by simpa [Int.toNat_of_nonneg hyTp_pos.1.le] using hnot_yTp)
  obtain ⟨nB, hnB_lt, hyB_emp, hyB_not⟩ := exists_first_exit (b := (-yBm).toNat)
    (P := foreverEmpty B3 R3 1 ω coin) (f := fun v ↦ (0, -(v : ℤ)))
    (by simpa using h0) (by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -yBm)] using hnot_yBm)
  let xR : ℤ := (nR : ℤ)
  let xL : ℤ := -(nL : ℤ)
  let yT : ℤ := (nT : ℤ)
  let yB : ℤ := -(nB : ℤ)
  obtain ⟨hxL_le, hxR_ge, hyB_le, hyT_ge, hxL_gt, hxR_lt, hyB_gt, hyT_lt⟩ :
      xL ≤ 0 ∧ 0 ≤ xR ∧ yB ≤ 0 ∧ 0 ≤ yT ∧
      -Rbox < xL ∧ xR < Rbox ∧ -Rbox < yB ∧ yT < Rbox := by omega
  have hxR_not' : ¬ foreverEmpty B3 R3 1 ω coin (xR + 1, 0) := by
    simpa [xR, Int.natCast_add] using hxR_not
  have hxL_not' : ¬ foreverEmpty B3 R3 1 ω coin (xL - 1, 0) := by
    simpa [xL, sub_eq_add_neg, add_comm] using hxL_not
  have hyT_not' : ¬ foreverEmpty B3 R3 1 ω coin (0, yT + 1) := by
    simpa [yT, Int.natCast_add] using hyT_not
  have hyB_not' : ¬ foreverEmpty B3 R3 1 ω coin (0, yB - 1) := by
    simpa [yB, sub_eq_add_neg, add_comm] using hyB_not
  have hx_ax : ∀ u ∈ Finset.Icc xL xR, foreverEmpty B3 R3 1 ω coin (u, 0) := fun u hu ↦ by
    rw [Finset.mem_Icc] at hu
    by_cases hu0 : 0 ≤ u
    · simpa [Int.toNat_of_nonneg hu0] using hxR_emp u.toNat (by omega)
    · simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -u)] using hxL_emp (-u).toNat (by omega)
  have hy_ax : ∀ v ∈ Finset.Icc yB yT, foreverEmpty B3 R3 1 ω coin (0, v) := fun v hv ↦ by
    rw [Finset.mem_Icc] at hv
    by_cases hv0 : 0 ≤ v
    · simpa [Int.toNat_of_nonneg hv0] using hyT_emp v.toNat (by omega)
    · simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -v)] using hyB_emp (-v).toNat (by omega)
  have hbox_emp := foreverEmpty_rectBox_of_axes hxL_le hxR_ge hyB_le hyT_ge hx_ax hy_ax
  have hnb_side : ∀ x₀ dx : ℤ, x₀ ∈ Finset.Icc xL xR → (dx, 0) ∈ B3 →
      ∀ y ∈ Finset.Icc yB yT, ∀ t : ℝ, 0 ≤ t →
        stateAt B3 R3 1 ω coin t (x₀ + dx, y) ≠ .blue := fun x₀ dx hx₀ hdx y hy t ht hb ↦ by
    rw [Finset.mem_Icc] at hx₀ hy
    have hs_lt : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one t
    have hpt : (x₀, y) + (dx, 0) = (x₀ + dx, y) := by ext <;> simp
    have hne := stateAt_ne_empty_of_blue_step one_pos (Nat.succ_pos _) hs_lt le_rfl hdx (hpt ▸ hb)
    exact hne (hbox_emp (x₀, y) (mem_rectBox_iff.mpr ⟨hx₀.1, hx₀.2, hy.1, hy.2⟩)
      ((⌊t⌋₊ + 1 : ℕ) : ℝ) (Nat.cast_nonneg _))
  have hnr_side : ∀ y₀ dy : ℤ, y₀ ∈ Finset.Icc yB yT → (0, dy) ∈ R3 →
      ∀ x ∈ Finset.Icc xL xR, ∀ t : ℝ, 0 ≤ t →
        stateAt B3 R3 1 ω coin t (x, y₀ + dy) ≠ .red := fun y₀ dy hy₀ hdy x hx t ht hr ↦ by
    rw [Finset.mem_Icc] at hx hy₀
    have hs_lt : t < ((⌊t⌋₊ + 1 : ℕ) : ℝ) * 1 := by
      rw [mul_one]; push_cast; exact Nat.lt_floor_add_one t
    have hpt : (x, y₀) + (0, dy) = (x, y₀ + dy) := by ext <;> simp
    have hne := stateAt_ne_empty_of_red_step one_pos (Nat.succ_pos _) hs_lt le_rfl hdy (hpt ▸ hr)
    exact hne (hbox_emp (x, y₀) (mem_rectBox_iff.mpr ⟨hx.1, hx.2, hy₀.1, hy₀.2⟩)
      (((⌊t⌋₊ + 1 : ℕ) : ℝ) * 1) (by positivity))
  have hR_edge := outer_red_edge_time_le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    hyB_gt.le hyB_le hyT_ge hyT_lt.le hf_horiz hxR_not'
    (hnb_side xR 1 (Finset.mem_Icc.mpr ⟨hxL_le.trans hxR_ge, le_rfl⟩) (by simp [unitE1_def]))
  have hL_edge := outer_red_edge_time_le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    hyB_gt.le hyB_le hyT_ge hyT_lt.le hf_horiz hxL_not' (fun y hy t ht hb ↦
      hnb_side xL (-1) (Finset.mem_Icc.mpr ⟨le_rfl, hxL_le.trans hxR_ge⟩)
        (by simp [unitE1_def]) y hy t ht (by simpa [sub_eq_add_neg] using hb))
  have hT_edge := outer_blue_edge_time_le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    hxL_gt.le hxL_le hxR_ge hxR_lt.le hf_vert hyT_not'
    (hnr_side yT 1 (Finset.mem_Icc.mpr ⟨hyB_le.trans hyT_ge, le_rfl⟩) (by simp [unitE2_def]))
  have hB_edge := outer_blue_edge_time_le (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    hxL_gt.le hxL_le hxR_ge hxR_lt.le hf_vert hyB_not' (fun x hx t ht hr ↦
      hnr_side yB (-1) (Finset.mem_Icc.mpr ⟨le_rfl, hyB_le.trans hyT_ge⟩)
        (by simp [unitE2_def]) x hx t ht (by simpa [sub_eq_add_neg] using hr))
  exact ⟨xL, xR, yB, yT, hxL_le, hxR_ge, hyB_le, hyT_ge, hxL_gt, hxR_lt, hyB_gt, hyT_lt,
    hbox_emp, fun x hx ↦ ⟨hT_edge x hx, hB_edge x hx⟩, fun y hy ↦ ⟨hR_edge y hy, hL_edge y hy⟩⟩

/-- Two-stage `(R, B)`-then-`G` enclosure transfer (`main.tex` lines 1310–1321): if `1 ≤ L`,
`allFencesGood L M ω₂`, `(0, 0)` is forever empty in the `q = 0` 2-color evolution under
`perm3ToCoin ∘ tie`, and `βG` is `false` on the `3 * T_fence L M` box around `(0, 0)`, then
`(0, 0)` remains forever empty in the 3-color evolution `stateAt3 B3 R3 G3`. -/
theorem foreverEmpty3_of_allFencesGood_and_no_green {L M : ℕ} (hL : 1 ≤ L)
    {ω₂ : ℤ × ℤ → SiteColor} {βG : ℤ × ℤ → Bool}
    {tie : ℤ × ℤ → Equiv.Perm (Fin 3)}
    (hfence : allFencesGood L M ω₂)
    (h0 : foreverEmpty B3 R3 1 ω₂ (fun z ↦ perm3ToCoin (tie z)) (0, 0))
    (hnogreen : ∀ z ∈ rectBox (-(3 * (T_fence L M : ℤ))) (3 * (T_fence L M : ℤ))
      (-(3 * (T_fence L M : ℤ))) (3 * (T_fence L M : ℤ)), βG z = false) :
    foreverEmpty3 B3 R3 G3 (redBlueThenGreenCombine ω₂ βG) tie (0, 0) := by
  let T := T_fence L M
  let ω₃ := redBlueThenGreenCombine ω₂ βG
  obtain ⟨xL, xR, yB, yT, hxL0, hxR0, hyB0, hyT0, hxL_bd, hxR_bd, hyB_bd, hyT_bd,
    hbox_emp, hTB, hRL⟩ := foreverEmpty_rectBox_enclosure hL hfence h0
  have hT_ge : ((L * fenceSide M + M : ℕ) : ℤ) ≤ (T : ℤ) := by
    have h1 : M < fenceSide M := by simp [fenceSide_def]; omega
    have h2 : L * fenceSide M + M ≤ (L + 1) * fenceSide M := by rw [Nat.add_mul, one_mul]; omega
    have h3 : (L + 1) * fenceSide M ≤ T := by
      dsimp only [T]; rw [T_fence_def]; exact Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast le_trans h2 h3
  have hT_pos : (1 : ℤ) ≤ (T : ℤ) := by
    have h1 : 1 ≤ L * fenceSide M + M := by have := fenceSide_pos M; nlinarith
    exact le_trans (by exact_mod_cast h1) hT_ge
  have hagree : ∀ z ∈ rectBox ((xL - 1) - ((T * maxBound (B3 ∪ R3 ∪ G3) : ℕ) : ℤ))
      ((xR + 1) + ((T * maxBound (B3 ∪ R3 ∪ G3) : ℕ) : ℤ))
      ((yB - 1) - ((T * maxBound (B3 ∪ R3 ∪ G3) : ℕ) : ℤ))
      ((yT + 1) + ((T * maxBound (B3 ∪ R3 ∪ G3) : ℕ) : ℤ)),
      ω₃ z = (ω₂ z).toSiteColor3 := fun z hz ↦ by
    rw [maxBound_B3_R3_G3, mul_one, mem_rectBox_iff] at hz
    have hsub : z ∈ rectBox (-(3 * (T : ℤ))) (3 * (T : ℤ)) (-(3 * (T : ℤ))) (3 * (T : ℤ)) := by
      rw [mem_rectBox_iff]; omega
    exact redBlueThenGreenCombine_eq_toSiteColor3_of_false (hnogreen z hsub)
  have hcmp := stateAt3_eqOn_rectBox_toSiteColor3_stateAt_of_no_green B3 R3 G3 ω₃ ω₂ tie T
    (xL - 1) (xR + 1) (yB - 1) (yT + 1) hagree T le_rfl
  have hbox_T : ∀ z ∈ rectBox xL xR yB yT, stateAt3 B3 R3 G3 ω₃ tie T z = .empty := fun z hz ↦ by
    have hsub : z ∈ rectBox (xL - 1) (xR + 1) (yB - 1) (yT + 1) :=
      rectBox_subset_rectBox (by omega) (by omega) (by omega) (by omega) hz
    rw [hcmp z hsub, hbox_emp z hz (T : ℝ) (Nat.cast_nonneg T), SiteColor.toSiteColor3_empty]
  have hT_edge : ∀ x ∈ Finset.Icc xL xR, ∀ k : ℕ,
      stateAt3 B3 R3 G3 ω₃ tie (T + k) (x, yT + 1) = .blue ∧
      stateAt3 B3 R3 G3 ω₃ tie (T + k) (x, yB - 1) = .blue := fun x hx k ↦ by
    have hxm := Finset.mem_Icc.mp hx
    have hT1 := hcmp (x, yT + 1) (mem_rectBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩)
    have hT2 := hcmp (x, yB - 1) (mem_rectBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩)
    rw [(hTB x hx).1, SiteColor.toSiteColor3_blue] at hT1
    rw [(hTB x hx).2, SiteColor.toSiteColor3_blue] at hT2
    exact ⟨by rw [stateAt3_mono_time (Nat.le_add_right T k) (by rw [hT1]; decide), hT1],
      by rw [stateAt3_mono_time (Nat.le_add_right T k) (by rw [hT2]; decide), hT2]⟩
  have hR_edge : ∀ y ∈ Finset.Icc yB yT, ∀ k : ℕ,
      stateAt3 B3 R3 G3 ω₃ tie (T + k) (xR + 1, y) = .red ∧
      stateAt3 B3 R3 G3 ω₃ tie (T + k) (xL - 1, y) = .red := fun y hy k ↦ by
    have hym := Finset.mem_Icc.mp hy
    have hT1 := hcmp (xR + 1, y) (mem_rectBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩)
    have hT2 := hcmp (xL - 1, y) (mem_rectBox_iff.mpr ⟨by omega, by omega, by omega, by omega⟩)
    rw [(hRL y hy).1, SiteColor.toSiteColor3_red] at hT1
    rw [(hRL y hy).2, SiteColor.toSiteColor3_red] at hT2
    exact ⟨by rw [stateAt3_mono_time (Nat.le_add_right T k) (by rw [hT1]; decide), hT1],
      by rw [stateAt3_mono_time (Nat.le_add_right T k) (by rw [hT2]; decide), hT2]⟩
  have hbox_after : ∀ k : ℕ, ∀ z ∈ rectBox xL xR yB yT,
      stateAt3 B3 R3 G3 ω₃ tie (T + k) z = .empty := by
    intro k
    induction k with
    | zero => exact hbox_T
    | succ k ih =>
      intro z hz
      have hzm := mem_rectBox_iff.mp hz
      have hB3 : ∀ b ∈ B3, stateAt3 B3 R3 G3 ω₃ tie (T + k) (z + b) ≠ .blue ∧
          stateAt3 B3 R3 G3 ω₃ tie (T + k) (z + b) ≠ .green := fun b hb ↦ by
        rw [mem_B3_iff, unitE1_def] at hb
        rcases hb with rfl | rfl
        · by_cases h : z.1 + 1 ≤ xR
          · rw [ih _ (mem_rectBox_iff.mpr ⟨by simp; omega, by simp; omega, by simp; omega,
              by simp; omega⟩)]; exact ⟨by decide, by decide⟩
          · rw [show z + (1, 0) = (xR + 1, z.2) by ext <;> simp [show z.1 = xR by omega],
              (hR_edge z.2 (Finset.mem_Icc.mpr ⟨hzm.2.2.1, hzm.2.2.2⟩) k).1]
            exact ⟨by decide, by decide⟩
        · by_cases h : xL ≤ z.1 - 1
          · rw [ih _ (mem_rectBox_iff.mpr ⟨by simp; omega, by simp; omega, by simp; omega,
              by simp; omega⟩)]; exact ⟨by decide, by decide⟩
          · rw [show z + -(1, 0) = (xL - 1, z.2) by
              ext <;> simp [show z.1 = xL by omega, sub_eq_add_neg],
              (hR_edge z.2 (Finset.mem_Icc.mpr ⟨hzm.2.2.1, hzm.2.2.2⟩) k).2]
            exact ⟨by decide, by decide⟩
      have hR3 : ∀ u ∈ R3, stateAt3 B3 R3 G3 ω₃ tie (T + k) (z + u) ≠ .red ∧
          stateAt3 B3 R3 G3 ω₃ tie (T + k) (z + u) ≠ .green := fun u hu ↦ by
        rw [mem_R3_iff, unitE2_def] at hu
        rcases hu with rfl | rfl
        · by_cases h : z.2 + 1 ≤ yT
          · rw [ih _ (mem_rectBox_iff.mpr ⟨by simp; omega, by simp; omega, by simp; omega,
              by simp; omega⟩)]; exact ⟨by decide, by decide⟩
          · rw [show z + (0, 1) = (z.1, yT + 1) by ext <;> simp [show z.2 = yT by omega],
              (hT_edge z.1 (Finset.mem_Icc.mpr ⟨hzm.1, hzm.2.1⟩) k).1]
            exact ⟨by decide, by decide⟩
        · by_cases h : yB ≤ z.2 - 1
          · rw [ih _ (mem_rectBox_iff.mpr ⟨by simp; omega, by simp; omega, by simp; omega,
              by simp; omega⟩)]; exact ⟨by decide, by decide⟩
          · rw [show z + -(0, 1) = (z.1, yB - 1) by
              ext <;> simp [show z.2 = yB by omega, sub_eq_add_neg],
              (hT_edge z.1 (Finset.mem_Icc.mpr ⟨hzm.1, hzm.2.1⟩) k).2]
            exact ⟨by decide, by decide⟩
      rw [show T + (k + 1) = (T + k) + 1 by omega, stateAt3_succ, growthTick3_eq_empty_iff]
      refine ⟨ih z hz, fun b hb ↦ (hB3 b hb).1, fun u hu ↦ (hR3 u hu).1, fun g hg ↦ ?_⟩
      rw [mem_G3_iff] at hg
      rcases hg with h | h | h | h
      · exact (hB3 g (mem_B3_iff.mpr (Or.inl h))).2
      · exact (hB3 g (mem_B3_iff.mpr (Or.inr h))).2
      · exact (hR3 g (mem_R3_iff.mpr (Or.inl h))).2
      · exact (hR3 g (mem_R3_iff.mpr (Or.inr h))).2
  rw [foreverEmpty3_def]
  intro t
  have h0_mem : (0, 0) ∈ rectBox xL xR yB yT := mem_rectBox_iff.mpr ⟨hxL0, hxR0, hyB0, hyT0⟩
  by_cases ht : T ≤ t
  · rw [show t = T + (t - T) by omega]
    exact hbox_after (t - T) (0, 0) h0_mem
  · by_contra hne
    have hm := stateAt3_mono_time (Nat.le_of_lt (not_le.mp ht)) hne
    rw [hbox_T (0, 0) h0_mem] at hm
    exact absurd hm.symm hne

/-- Joint non-vacuity witness verifying that the deterministic green-box criterion
(`eventuallyGreen3_of_box`), the good fence event (`allFencesGood 1 0`), and the enclosed
two-stage forever-empty conclusion (`foreverEmpty3_of_allFencesGood_and_no_green`) are realized on
explicit configurations. -/
theorem exists_threeColorFences_nonvacuity_witness :
    (∃ ωg : ℤ × ℤ → SiteColor3, eventuallyGreen3 B3 R3 G3 ωg (fun _ ↦ Equiv.refl _) (0, 0)) ∧
    (∃ ω₂ : ℤ × ℤ → SiteColor, allFencesGood 1 0 ω₂ ∧
      foreverEmpty B3 R3 1 ω₂ (fun _ ↦ false) (0, 0) ∧
      foreverEmpty3 B3 R3 G3 (redBlueThenGreenCombine ω₂ fun _ ↦ false)
        (fun _ ↦ Equiv.refl _) (0, 0)) := by
  let ωg : ℤ × ℤ → SiteColor3 := fun z ↦ if z = (0, 0) then .green else .empty
  have hg : eventuallyGreen3 B3 R3 G3 ωg (fun _ ↦ Equiv.refl _) (0, 0) :=
    eventuallyGreen3_of_box (m := 0) (fun _ ↦ Equiv.refl _)
      ⟨(0, 0), mem_rectBox_iff.mpr ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, rfl⟩
      (fun z _ ↦ by dsimp [ωg]; split_ifs <;> decide)
  let isR : ℤ × ℤ → Prop := fun z ↦
    (z.1 = 1 ∧ z.2 = 0) ∨ (z.1 = -1 ∧ z.2 = 0) ∨
    (z.1 = 3 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1) ∨ (z.1 = -3 ∧ -1 ≤ z.2 ∧ z.2 ≤ 1)
  let isB : ℤ × ℤ → Prop := fun z ↦
    (z.1 = 0 ∧ z.2 = 1) ∨ (z.1 = 0 ∧ z.2 = -1) ∨
    (-1 ≤ z.1 ∧ z.1 ≤ 1 ∧ z.2 = 3) ∨ (-1 ≤ z.1 ∧ z.1 ≤ 1 ∧ z.2 = -3)
  let ω₂ : ℤ × ℤ → SiteColor := fun z ↦
    if isR z then .red else if isB z then .blue else .empty
  have hωR : ∀ z, isR z → ω₂ z = .red := fun z hz ↦ ite_eq_left_iff.mpr fun h ↦ absurd hz h
  have hωB : ∀ z, ¬ isR z → isB z → ω₂ z = .blue := fun z hr hb ↦ by
    dsimp only [ω₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hb h
  have hωE : ∀ z, ¬ isR z → ¬ isB z → ω₂ z = .empty := fun z hr hb ↦ by
    dsimp only [ω₂]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hb
  have hbox_mem : ∀ (i j : ℤ) {z : ℤ × ℤ}, z ∈ fenceNbhd 0 i j →
      (z.1 = i ∧ j - 1 ≤ z.2 ∧ z.2 ≤ j + 1) ∨
      (z.2 = j ∧ i - 1 ≤ z.1 ∧ z.1 ≤ i + 1) := fun i j z hz ↦ by
    simp only [mem_fenceNbhd_iff, mem_fenceBox_iff, fenceSide_eq, Nat.mul_zero, Nat.zero_add,
      Nat.cast_one, mul_one, Nat.cast_zero, sub_zero, add_zero] at hz
    omega
  have mkR : ∀ i j, isR (i, j) → (∀ z ∈ fenceNbhd 0 i j, ¬ isB z) → isRedFence 0 i j ω₂ :=
    fun i j hr hnb ↦ ⟨⟨(i, j), mem_fenceBox_iff.mpr (by simp [fenceSide_eq]), hωR (i, j) hr⟩,
      fun z hz ↦ by
        dsimp [ω₂]; split_ifs with h1 h2
        · decide
        · exact absurd h2 (hnb z hz)
        · decide⟩
  have mkB : ∀ i j, ¬ isR (i, j) → isB (i, j) → (∀ z ∈ fenceNbhd 0 i j, ¬ isR z) →
      isBlueFence 0 i j ω₂ := fun i j hnr hb hnr' ↦
    ⟨⟨(i, j), mem_fenceBox_iff.mpr (by simp [fenceSide_eq]), hωB (i, j) hnr hb⟩,
      fun z hz ↦ by
        dsimp [ω₂]; split_ifs with h1
        · exact absurd h1 (hnr' z hz)
        · decide
        · decide⟩
  have hfg : allFencesGood 1 0 ω₂ := by
    refine ⟨⟨1, Finset.mem_Icc.mpr (by omega), mkR 1 0 (by dsimp [isR]; omega)
        fun z hz ↦ by have := hbox_mem 1 0 hz; dsimp [isB]; omega⟩,
      ⟨-1, Finset.mem_Icc.mpr (by omega), mkR (-1) 0 (by dsimp [isR]; omega)
        fun z hz ↦ by have := hbox_mem (-1) 0 hz; dsimp [isB]; omega⟩,
      ⟨1, Finset.mem_Icc.mpr (by omega), mkB 0 1 (by dsimp [isR]; omega)
        (by dsimp [isB]; omega) fun z hz ↦ by have := hbox_mem 0 1 hz; dsimp [isR]; omega⟩,
      ⟨-1, Finset.mem_Icc.mpr (by omega), mkB 0 (-1) (by dsimp [isR]; omega)
        (by dsimp [isB]; omega) fun z hz ↦ by have := hbox_mem 0 (-1) hz; dsimp [isR]; omega⟩,
      fun j hj ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Finset.mem_Icc] at hj
      exact ⟨⟨3, Finset.mem_Icc.mpr (by omega), mkR 3 j (by dsimp [isR]; omega)
          fun z hz ↦ by have := hbox_mem 3 j hz; dsimp [isB]; omega⟩,
        ⟨-3, Finset.mem_Icc.mpr (by omega), mkR (-3) j (by dsimp [isR]; omega)
          fun z hz ↦ by have := hbox_mem (-3) j hz; dsimp [isB]; omega⟩⟩
    · rw [Finset.mem_Icc] at hi
      exact ⟨⟨3, Finset.mem_Icc.mpr (by omega), mkB i 3 (by dsimp [isR]; omega)
          (by dsimp [isB]; omega) fun z hz ↦ by have := hbox_mem i 3 hz; dsimp [isR]; omega⟩,
        ⟨-3, Finset.mem_Icc.mpr (by omega), mkB i (-3) (by dsimp [isR]; omega)
          (by dsimp [isB]; omega) fun z hz ↦ by have := hbox_mem i (-3) hz; dsimp [isR]; omega⟩⟩
  have h0_2c : foreverEmpty B3 R3 1 ω₂ (fun _ ↦ false) (0, 0) := by
    rw [foreverEmpty_iff_forall_nat one_pos]
    intro N; induction N with
    | zero =>
      rw [Nat.cast_zero, stateAt_zero]
      exact hωE (0, 0) (by dsimp [isR]; omega) (by dsimp [isB]; omega)
    | succ k ih =>
      rw [stateAt_one_succ, growthTick_eq_empty_iff]
      refine ⟨ih, ?_, ?_⟩
      · rintro ⟨_, b, hb, hcb⟩
        rw [mem_B3_iff, unitE1_def] at hb
        have hinit : ω₂ ((0, 0) + b) = .red :=
          hωR _ (by rcases hb with rfl | rfl <;> simp [isR])
        have hst : stateAt B3 R3 1 ω₂ (fun _ ↦ false) (k : ℝ) ((0, 0) + b) =
            stateAt B3 R3 1 ω₂ (fun _ ↦ false) 0 ((0, 0) + b) :=
          stateAt_mono_time one_pos (Nat.cast_nonneg k) (by rw [stateAt_zero, hinit]; decide)
        rw [hst, stateAt_zero, hinit] at hcb; cases hcb
      · rintro ⟨_, u, hu, hcu⟩
        rw [mem_R3_iff, unitE2_def] at hu
        have hinit : ω₂ ((0, 0) + u) = .blue := hωB _
          (by rcases hu with rfl | rfl <;> simp [isR])
          (by rcases hu with rfl | rfl <;> simp [isB])
        have hst : stateAt B3 R3 1 ω₂ (fun _ ↦ false) (k : ℝ) ((0, 0) + u) =
            stateAt B3 R3 1 ω₂ (fun _ ↦ false) 0 ((0, 0) + u) :=
          stateAt_mono_time one_pos (Nat.cast_nonneg k) (by rw [stateAt_zero, hinit]; decide)
        rw [hst, stateAt_zero, hinit] at hcu; cases hcu
  have hcoin_eq : (fun z : ℤ × ℤ ↦ perm3ToCoin (Equiv.refl (Fin 3))) = fun _ ↦ false := by
    ext z; rw [perm3ToCoin_def]; simp
  have h0_perm : foreverEmpty B3 R3 1 ω₂ (fun z ↦ perm3ToCoin (Equiv.refl (Fin 3))) (0, 0) := by
    simpa [hcoin_eq] using h0_2c
  exact ⟨⟨ωg, hg⟩, ⟨ω₂, hfg, h0_2c,
    foreverEmpty3_of_allFencesGood_and_no_green (L := 1) (M := 0) le_rfl hfg h0_perm
      fun _ _ ↦ rfl⟩⟩

end RectangleEnclosureAndTransfer

end Papers.arxiv_2405_14723
