module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, "A note on Erd\H{o}s's
   mysterious remark", arXiv:2412.05190 (v1), https://arxiv.org/abs/2412.05190v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05190.VarietyBridge
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Six-Point Uniqueness and Seven-Point Impossibility (Erdős Problem E735)

Formalization of Section 4 of Zoltán Kovács, *A note on Erdős's mysterious remark*
(`arXiv:2412.05190v1`, lines 179--255):

* **Non-extendability of $\dice{5}$ configurations** (`not_exists_diceFive_extension_coords`,
  `not_exists_six_point_superset_diceFiveSet`, and `not_exists_six_point_superset_diceFiveConfigs`):
  using the Section 3 elimination ideal polynomials (`elimPoly_of_mem_fivePtIsosceles`) and the
  contradictory Section 4 polynomial system (`diceFiveExtSystem_no_real_zero`), none of the five
  normalized $\dice{5}$ configurations can be extended by a sixth planar point to an isosceles
  point set.
* **Normalized six-point classification** (`normalized_six_point_classification`): every $6$-point
  planar isosceles point set containing `(-1, 0)` and `(1, 0)` coincides with one of the six
  regular-pentagon-with-center configurations `pentagonCenterConfigs j`.
* **Uniqueness of the six-point planar isosceles set**
  (`six_point_isosceles_areSimilar_regularPentagonWithCenter`): every $6$-point planar isosceles
  point set is similar (`Set.AreSimilar`) to `regularPentagonWithCenterSet`.
* **Impossibility for seven points** (`no_seven_point_isosceles_set`): no $7$-point subset of
  $\mathbb{R}^2$ has the property that every triple of distinct points forms an isosceles triangle
  (Erdős Problem E735 in $\mathbb{R}^2$).

## Main declarations

* `Papers.arxiv_2412_05190.not_exists_diceFive_extension_coords`,
  `Papers.arxiv_2412_05190.not_exists_six_point_superset_diceFiveSet`,
  `Papers.arxiv_2412_05190.not_exists_six_point_superset_diceFiveConfigs`
* `Papers.arxiv_2412_05190.normalized_six_point_classification`
* `Papers.arxiv_2412_05190.exists_six_point_isosceles_set`
* `Papers.arxiv_2412_05190.six_point_isosceles_areSimilar_regularPentagonWithCenter`
* `Papers.arxiv_2412_05190.no_seven_point_isosceles_set`

## Source correspondence

* `Erdos91.tex`, Section 4 (lines 179--255).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_05190

open Set

/-! ### Non-Extendability of All Five Normalized `\dice{5}` Configurations -/

/-- No point `p` distinct from the five points of `diceFiveSet` can be added so that every
triple in `insert p diceFiveSet` is isosceles, proved via the Section 3 elimination ideal
(`elimPoly_of_mem_fivePtIsosceles`) and the contradictory Section 4 extension system
(`diceFiveExtSystem_no_real_zero`). -/
theorem not_exists_diceFive_extension_coords :
    ¬ ∃ p : EuclideanSpace ℝ (Fin 2),
      p ≠ pt (-1) 0 ∧ p ≠ pt 1 0 ∧ p ≠ pt 0 0 ∧ p ≠ pt 0 1 ∧ p ≠ pt 0 (-1) ∧
        ∀ ⦃u⦄, u ∈ insert p diceFiveSet → ∀ ⦃v⦄, v ∈ insert p diceFiveSet →
          ∀ ⦃w⦄, w ∈ insert p diceFiveSet →
            u ≠ v → u ≠ w → v ≠ w → IsIsoscelesTriple u v w := by
  rintro ⟨p, hp1, hp2, hp4, hp5, hp6, hiso⟩
  have hiso_all : IsIsoscelesSet (insert p diceFiveSet) := hiso
  have hfin : (insert p diceFiveSet).Finite := diceFiveSet_finite.insert p
  have hp_notMem : p ∉ diceFiveSet := by
    simp only [diceFiveSet_def, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨hp1, hp2, hp4, hp5, hp6⟩
  have hcard6 : (insert p diceFiveSet).ncard = 6 := by
    rw [ncard_insert_of_notMem hp_notMem diceFiveSet_finite, diceFiveSet_ncard]
  have hm1_in : pt (-1) 0 ∈ insert p diceFiveSet :=
    mem_insert_of_mem p (by simp [diceFiveSet_def])
  have hp1_in : pt 1 0 ∈ insert p diceFiveSet :=
    mem_insert_of_mem p (by simp [diceFiveSet_def])
  obtain ⟨hr1, hr2, hr3, hr4⟩ :=
    elimPoly_of_mem_fivePtIsosceles hfin (by omega) hm1_in hp1_in hiso_all
      (mem_insert _ _) hp1 hp2
  have hq :
      dist (pt (-1) 0) p ^ 2 * dist (pt 1 0) p ^ 2 * dist p (pt 0 0) ^ 2 *
        dist p (pt 0 1) ^ 2 * dist p (pt 0 (-1)) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (dist_ne_zero.mpr hp1.symm))
      (pow_ne_zero 2 (dist_ne_zero.mpr hp2.symm)))
      (pow_ne_zero 2 (dist_ne_zero.mpr hp4)))
      (pow_ne_zero 2 (dist_ne_zero.mpr hp5)))
      (pow_ne_zero 2 (dist_ne_zero.mpr hp6))
  let t : ℝ :=
    (dist (pt (-1) 0) p ^ 2 * dist (pt 1 0) p ^ 2 * dist p (pt 0 0) ^ 2 *
      dist p (pt 0 1) ^ 2 * dist p (pt 0 (-1)) ^ 2)⁻¹
  let v : Fin 3 → ℝ := ![p 0, p 1, t]
  apply diceFiveExtSystem_no_real_zero
  refine ⟨v, (forall_aeval_diceFiveExtGenerators_iff v).mpr ?_⟩
  have hmem : ∀ q ∈ diceFiveSet, q ∈ insert p diceFiveSet := fun q hq' ↦ mem_insert_of_mem p hq'
  have hp_mem : p ∈ insert p diceFiveSet := mem_insert _ _
  have hA1 : pt (-1) 0 ∈ diceFiveSet := by simp [diceFiveSet_def]
  have hA2 : pt 1 0 ∈ diceFiveSet := by simp [diceFiveSet_def]
  have hA4 : pt 0 0 ∈ diceFiveSet := by simp [diceFiveSet_def]
  have hA5 : pt 0 1 ∈ diceFiveSet := by simp [diceFiveSet_def]
  have hA6 : pt 0 (-1) ∈ diceFiveSet := by simp [diceFiveSet_def]
  have h12 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
  have h45 : pt 0 0 ≠ pt 0 1 := by simp [pt_inj]
  have h46 : pt 0 0 ≠ pt 0 (-1) := by simp [pt_inj]
  have h56 : pt 0 1 ≠ pt 0 (-1) := by simp [pt_inj]; norm_num
  have ht_eq :
      dist (pt (-1) 0) (pt (v 0) (v 1)) ^ 2 * dist (pt 1 0) (pt (v 0) (v 1)) ^ 2 *
        dist (pt (v 0) (v 1)) (pt 0 0) ^ 2 * dist (pt (v 0) (v 1)) (pt 0 1) ^ 2 *
        dist (pt (v 0) (v 1)) (pt 0 (-1)) ^ 2 * v 2 - 1 = 0 := by
    have hv_pt : pt (v 0) (v 1) = p := by
      change pt (p 0) (p 1) = p
      exact (eq_pt_self p).symm
    have hv2 : v 2 = t := rfl
    rw [hv_pt, hv2]
    dsimp only [t]
    rw [mul_inv_cancel₀ hq, sub_self]
  have hv_pt : pt (v 0) (v 1) = p := by
    change pt (p 0) (p 1) = p
    exact (eq_pt_self p).symm
  have hv0 : v 0 = p 0 := rfl
  have hv1 : v 1 = p 1 := rfl
  dsimp only
  rw [hv_pt, hv0, hv1]
  exact ⟨hiso (hmem _ hA1) (hmem _ hA2) hp_mem h12 hp1.symm hp2.symm,
    hiso (hmem _ hA1) hp_mem (hmem _ hA4) hp1.symm (by simp [pt_inj]) hp4,
    hiso (hmem _ hA1) hp_mem (hmem _ hA5) hp1.symm (by simp [pt_inj]) hp5,
    hiso (hmem _ hA1) hp_mem (hmem _ hA6) hp1.symm (by simp [pt_inj]) hp6,
    hiso (hmem _ hA2) hp_mem (hmem _ hA4) hp2.symm (by simp [pt_inj]) hp4,
    hiso (hmem _ hA2) hp_mem (hmem _ hA5) hp2.symm (by simp [pt_inj]) hp5,
    hiso (hmem _ hA2) hp_mem (hmem _ hA6) hp2.symm (by simp [pt_inj]) hp6,
    hiso hp_mem (hmem _ hA4) (hmem _ hA5) hp4 hp5 h45,
    hiso hp_mem (hmem _ hA4) (hmem _ hA6) hp4 hp6 h46,
    hiso hp_mem (hmem _ hA5) (hmem _ hA6) hp5 hp6 h56,
    by rw [← hv_pt]; exact ht_eq, hr1, hr2, hr3, hr4⟩

/-- No $6$-point planar isosceles set can contain `diceFiveSet`. -/
theorem not_exists_six_point_superset_diceFiveSet {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : S.Finite) (hcard : S.ncard = 6) (hsub : diceFiveSet ⊆ S) (hiso : IsIsoscelesSet S) :
    False := by
  have hdiff_card : (S \ diceFiveSet).ncard = 1 := by
    have h1 := ncard_sdiff_add_ncard_of_subset hsub hfin
    rw [diceFiveSet_ncard, hcard] at h1
    omega
  obtain ⟨p, hp_eq⟩ := Set.ncard_eq_one.mp hdiff_card
  have hp_notMem : p ∉ diceFiveSet := by
    have hp_in : p ∈ S \ diceFiveSet := hp_eq ▸ mem_singleton p
    exact hp_in.2
  have hS_eq : insert p diceFiveSet = S := by
    rw [insert_eq, ← hp_eq]
    exact sdiff_union_of_subset hsub
  simp only [diceFiveSet_def, mem_insert_iff, mem_singleton_iff, not_or] at hp_notMem
  obtain ⟨hp1, hp2, hp4, hp5, hp6⟩ := hp_notMem
  exact not_exists_diceFive_extension_coords
    ⟨p, hp1, hp2, hp4, hp5, hp6, fun u hu v hv w hw huv huw hvw ↦
      hiso (hS_eq ▸ hu) (hS_eq ▸ hv) (hS_eq ▸ hw) huv huw hvw⟩

private noncomputable def mapToDice0From1 (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pt ((p 0 + p 1 - 1) / 2) ((-p 0 + p 1 - 1) / 2)

private noncomputable def mapFromDice0To1 (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pt (q 0 - q 1) (q 0 + q 1 + 1)

private lemma mapToDice0From1_inv (p : EuclideanSpace ℝ (Fin 2)) :
    mapFromDice0To1 (mapToDice0From1 p) = p := by
  conv_rhs => rw [eq_pt_self p]
  simp only [mapFromDice0To1, mapToDice0From1, pt_zero, pt_one, pt_inj]
  constructor <;> ring

private lemma dist_mapToDice0From1_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (mapToDice0From1 p) (mapToDice0From1 q) ^ 2 = (1 / 2 : ℝ) * dist p q ^ 2 := by
  rw [dist_sq_eq_coord p q]
  simp only [mapToDice0From1, dist_pt_sq]
  ring

private lemma isIsoscelesSet_image_mapToDice0From1 {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsIsoscelesSet S) : IsIsoscelesSet (mapToDice0From1 '' S) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ huv huw hvw
  have huv' : u ≠ v := fun h ↦ huv (congrArg mapToDice0From1 h)
  have huw' : u ≠ w := fun h ↦ huw (congrArg mapToDice0From1 h)
  have hvw' : v ≠ w := fun h ↦ hvw (congrArg mapToDice0From1 h)
  have ht := hS hu hv hw huv' huw' hvw'
  rw [Set.isIsoscelesTriple_iff_sq] at ht ⊢
  simp only [dist_mapToDice0From1_sq]
  rcases ht with h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

private lemma image_mapToDice0From1_diceFiveConfigs_one :
    mapToDice0From1 '' diceFiveConfigs 1 = diceFiveSet := by
  simp only [diceFiveConfigs_one_eq, diceFiveSet_def, Set.image_insert_eq, Set.image_singleton,
    mapToDice0From1, pt_zero, pt_one]
  norm_num
  ext x; simp; tauto

private noncomputable def mapToDice0From3 (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pt ((p 0 + 1) / 2) (p 1 / 2)

private noncomputable def mapFromDice0To3 (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pt (2 * q 0 - 1) (2 * q 1)

private lemma mapToDice0From3_inv (p : EuclideanSpace ℝ (Fin 2)) :
    mapFromDice0To3 (mapToDice0From3 p) = p := by
  conv_rhs => rw [eq_pt_self p]
  simp only [mapFromDice0To3, mapToDice0From3, pt_zero, pt_one, pt_inj]
  constructor <;> ring

private lemma dist_mapToDice0From3_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (mapToDice0From3 p) (mapToDice0From3 q) ^ 2 = (1 / 4 : ℝ) * dist p q ^ 2 := by
  rw [dist_sq_eq_coord p q]
  simp only [mapToDice0From3, dist_pt_sq]
  ring

private lemma isIsoscelesSet_image_mapToDice0From3 {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsIsoscelesSet S) : IsIsoscelesSet (mapToDice0From3 '' S) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ huv huw hvw
  have huv' : u ≠ v := fun h ↦ huv (congrArg mapToDice0From3 h)
  have huw' : u ≠ w := fun h ↦ huw (congrArg mapToDice0From3 h)
  have hvw' : v ≠ w := fun h ↦ hvw (congrArg mapToDice0From3 h)
  have ht := hS hu hv hw huv' huw' hvw'
  rw [Set.isIsoscelesTriple_iff_sq] at ht ⊢
  simp only [dist_mapToDice0From3_sq]
  rcases ht with h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

private lemma image_mapToDice0From3_diceFiveConfigs_three :
    mapToDice0From3 '' diceFiveConfigs 3 = diceFiveSet := by
  simp only [diceFiveConfigs_three_eq, diceFiveSet_def, Set.image_insert_eq, Set.image_singleton,
    mapToDice0From3, pt_zero, pt_one]
  norm_num
  ext x; simp; tauto

private noncomputable def reflXMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (p 0) (-p 1)

private noncomputable def reflYMap (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (-p 0) (p 1)

private lemma reflXMap_involutive (p : EuclideanSpace ℝ (Fin 2)) : reflXMap (reflXMap p) = p := by
  conv_rhs => rw [eq_pt_self p]
  simp [reflXMap]

private lemma reflYMap_involutive (p : EuclideanSpace ℝ (Fin 2)) : reflYMap (reflYMap p) = p := by
  conv_rhs => rw [eq_pt_self p]
  simp [reflYMap]

private lemma isIsoscelesSet_image_reflXMap {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsIsoscelesSet S) : IsIsoscelesSet (reflXMap '' S) := by
  have hisom : Isometry reflXMap := Isometry.of_dist_eq fun p q ↦ by
    have hsq : dist (reflXMap p) (reflXMap q) ^ 2 = dist p q ^ 2 := by
      rw [dist_sq_eq_coord p q]; simp only [reflXMap, dist_pt_sq]; ring
    nlinarith [dist_nonneg (x := reflXMap p) (y := reflXMap q), dist_nonneg (x := p) (y := q)]
  exact hS.of_areCongruent (Set.AreCongruent.of_isometry hisom hisom.injective)

private lemma isIsoscelesSet_image_reflYMap {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsIsoscelesSet S) : IsIsoscelesSet (reflYMap '' S) := by
  have hisom : Isometry reflYMap := Isometry.of_dist_eq fun p q ↦ by
    have hsq : dist (reflYMap p) (reflYMap q) ^ 2 = dist p q ^ 2 := by
      rw [dist_sq_eq_coord p q]; simp only [reflYMap, dist_pt_sq]; ring
    nlinarith [dist_nonneg (x := reflYMap p) (y := reflYMap q), dist_nonneg (x := p) (y := q)]
  exact hS.of_areCongruent (Set.AreCongruent.of_isometry hisom hisom.injective)

private lemma image_reflXMap_diceFiveConfigs_two :
    reflXMap '' diceFiveConfigs 2 = diceFiveConfigs 1 := by
  simp only [diceFiveConfigs_two_eq, diceFiveConfigs_one_eq, Set.image_insert_eq,
    Set.image_singleton, reflXMap, pt_zero, pt_one]
  norm_num

private lemma image_reflYMap_diceFiveConfigs_four :
    reflYMap '' diceFiveConfigs 4 = diceFiveConfigs 3 := by
  simp only [diceFiveConfigs_four_eq, diceFiveConfigs_three_eq, Set.image_insert_eq,
    Set.image_singleton, reflYMap, pt_zero, pt_one]
  norm_num
  rw [Set.insert_comm]

/-- None of the five normalized $\dice{5}$ configurations `diceFiveConfigs i` can be extended to
a $6$-point planar isosceles set (Section 4, line 250). -/
theorem not_exists_six_point_superset_diceFiveConfigs (i : Fin 5)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hfin : S.Finite) (hcard : S.ncard = 6)
    (hsub : diceFiveConfigs i ⊆ S) (hiso : IsIsoscelesSet S) : False := by
  have h1 : ∀ T : Set (EuclideanSpace ℝ (Fin 2)),
      T.Finite → T.ncard = 6 → diceFiveConfigs 1 ⊆ T → IsIsoscelesSet T → False := by
    intro T hTf hTc hTs hTi
    have hinj : Function.Injective mapToDice0From1 := fun p q h ↦ by
      have h' := congrArg mapFromDice0To1 h
      rwa [mapToDice0From1_inv, mapToDice0From1_inv] at h'
    exact not_exists_six_point_superset_diceFiveSet (hTf.image mapToDice0From1)
      ((Set.ncard_image_of_injective T hinj).trans hTc)
      (image_mapToDice0From1_diceFiveConfigs_one ▸ image_mono hTs)
      (isIsoscelesSet_image_mapToDice0From1 hTi)
  have h3 : ∀ T : Set (EuclideanSpace ℝ (Fin 2)),
      T.Finite → T.ncard = 6 → diceFiveConfigs 3 ⊆ T → IsIsoscelesSet T → False := by
    intro T hTf hTc hTs hTi
    have hinj : Function.Injective mapToDice0From3 := fun p q h ↦ by
      have h' := congrArg mapFromDice0To3 h
      rwa [mapToDice0From3_inv, mapToDice0From3_inv] at h'
    exact not_exists_six_point_superset_diceFiveSet (hTf.image mapToDice0From3)
      ((Set.ncard_image_of_injective T hinj).trans hTc)
      (image_mapToDice0From3_diceFiveConfigs_three ▸ image_mono hTs)
      (isIsoscelesSet_image_mapToDice0From3 hTi)
  fin_cases i
  · exact not_exists_six_point_superset_diceFiveSet hfin hcard (diceFiveConfigs_zero ▸ hsub) hiso
  · exact h1 S hfin hcard hsub hiso
  · have hinj : Function.Injective reflXMap := fun p q h ↦ by
      have h' := congrArg reflXMap h; rwa [reflXMap_involutive, reflXMap_involutive] at h'
    exact h1 (reflXMap '' S) (hfin.image reflXMap)
      ((Set.ncard_image_of_injective S hinj).trans hcard)
      (image_reflXMap_diceFiveConfigs_two ▸ image_mono hsub) (isIsoscelesSet_image_reflXMap hiso)
  · exact h3 S hfin hcard hsub hiso
  · have hinj : Function.Injective reflYMap := fun p q h ↦ by
      have h' := congrArg reflYMap h; rwa [reflYMap_involutive, reflYMap_involutive] at h'
    exact h3 (reflYMap '' S) (hfin.image reflYMap)
      ((Set.ncard_image_of_injective S hinj).trans hcard)
      (image_reflYMap_diceFiveConfigs_four ▸ image_mono hsub) (isIsoscelesSet_image_reflYMap hiso)

/-! ### Uniqueness of the Normalized Six-Point Configuration and Seven-Point Impossibility -/

private def pentagonConfigRegion (j : Fin 6) (z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  match j with
  | 0 => (z 0 = 0 ∧ 1 < z 1) ∨
      ((z 0 = (Real.sqrt 5 + 1) / 2 ∨ z 0 = -(Real.sqrt 5 + 1) / 2) ∧ 0 < z 1)
  | 1 => (z 0 = 0 ∧ z 1 < -1) ∨
      ((z 0 = (Real.sqrt 5 + 1) / 2 ∨ z 0 = -(Real.sqrt 5 + 1) / 2) ∧ z 1 < 0)
  | 2 => (z 0 = 0 ∧
        (z 1 = -Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) ∨ z 1 = Real.sqrt (5 - 2 * Real.sqrt 5))) ∨
      ((z 0 = (Real.sqrt 5 - 1) / 2 ∨ z 0 = -(Real.sqrt 5 - 1) / 2) ∧ z 1 < 0)
  | 3 => (z 0 = 0 ∧
        (z 1 = Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) ∨ z 1 = -Real.sqrt (5 - 2 * Real.sqrt 5))) ∨
      ((z 0 = (Real.sqrt 5 - 1) / 2 ∨ z 0 = -(Real.sqrt 5 - 1) / 2) ∧ 0 < z 1)
  | 4 => z 0 = (Real.sqrt 5 - 3) / 2 ∨ z 0 = (-Real.sqrt 5 - 3) / 2
  | 5 => z 0 = (-Real.sqrt 5 + 3) / 2 ∨ z 0 = (Real.sqrt 5 + 3) / 2

private lemma pentagonConfigRegion_of_mem {j : Fin 6} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ pentagonCenterConfigs j) (hm1 : z ≠ pt (-1) 0) (hp1 : z ≠ pt 1 0) :
    pentagonConfigRegion j z := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have hlt3 : Real.sqrt 5 < 3 := by nlinarith
  have hqp5 : 1 < Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) := by
    have hsq : (1 : ℝ) ^ 2 < Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < (5 + 2 * Real.sqrt 5) / 5)]
  have hqp : 1 < Real.sqrt (5 + 2 * Real.sqrt 5) := by
    have hsq : (1 : ℝ) ^ 2 < Real.sqrt (5 + 2 * Real.sqrt 5) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]; linarith
    nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < 5 + 2 * Real.sqrt 5)]
  have hrp_pos : 0 < Real.sqrt ((5 + Real.sqrt 5) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hrm_pos : 0 < Real.sqrt ((5 - Real.sqrt 5) / 2) := Real.sqrt_pos.mpr (by nlinarith)
  fin_cases j <;> dsimp only [pentagonConfigRegion]
  · rw [show (⟨0, by decide⟩ : Fin 6) = 0 by rfl, pentagonCenterConfigs_zero_eq] at hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hm1
    · exact absurd rfl hp1
    · exact Or.inl ⟨pt_zero _ _, by rw [pt_one]; exact hqp5⟩
    · exact Or.inl ⟨pt_zero _ _, by rw [pt_one]; exact hqp⟩
    · exact Or.inr ⟨Or.inl (pt_zero _ _), by rw [pt_one]; exact hrp_pos⟩
    · exact Or.inr ⟨Or.inr (pt_zero _ _), by rw [pt_one]; exact hrp_pos⟩
  · rw [show (⟨1, by decide⟩ : Fin 6) = 1 by rfl, pentagonCenterConfigs_one_eq] at hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hm1
    · exact absurd rfl hp1
    · exact Or.inl ⟨pt_zero _ _, by rw [pt_one]; linarith⟩
    · exact Or.inl ⟨pt_zero _ _, by rw [pt_one]; linarith⟩
    · exact Or.inr ⟨Or.inl (pt_zero _ _), by rw [pt_one]; linarith⟩
    · exact Or.inr ⟨Or.inr (pt_zero _ _), by rw [pt_one]; linarith⟩
  · rw [show (⟨2, by decide⟩ : Fin 6) = 2 by rfl, pentagonCenterConfigs_two_eq] at hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hm1
    · exact absurd rfl hp1
    · exact Or.inl ⟨pt_zero _ _, Or.inl (pt_one _ _)⟩
    · exact Or.inl ⟨pt_zero _ _, Or.inr (pt_one _ _)⟩
    · exact Or.inr ⟨Or.inl (pt_zero _ _), by rw [pt_one]; linarith⟩
    · exact Or.inr ⟨Or.inr (pt_zero _ _), by rw [pt_one]; linarith⟩
  · rw [show (⟨3, by decide⟩ : Fin 6) = 3 by rfl, pentagonCenterConfigs_three_eq] at hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hm1
    · exact absurd rfl hp1
    · exact Or.inl ⟨pt_zero _ _, Or.inl (pt_one _ _)⟩
    · exact Or.inl ⟨pt_zero _ _, Or.inr (pt_one _ _)⟩
    · exact Or.inr ⟨Or.inl (pt_zero _ _), by rw [pt_one]; exact hrm_pos⟩
    · exact Or.inr ⟨Or.inr (pt_zero _ _), by rw [pt_one]; exact hrm_pos⟩
  · rw [show (⟨4, by decide⟩ : Fin 6) = 4 by rfl, pentagonCenterConfigs_four_eq] at hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hm1
    · exact absurd rfl hp1
    · exact Or.inl (pt_zero _ _)
    · exact Or.inl (pt_zero _ _)
    · exact Or.inr (pt_zero _ _)
    · exact Or.inr (pt_zero _ _)
  · rw [show (⟨5, by decide⟩ : Fin 6) = 5 by rfl, pentagonCenterConfigs_five_eq] at hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hm1
    · exact absurd rfl hp1
    · exact Or.inl (pt_zero _ _)
    · exact Or.inl (pt_zero _ _)
    · exact Or.inr (pt_zero _ _)
    · exact Or.inr (pt_zero _ _)

private lemma eq_of_mem_pentagonCenterConfigs {j₁ j₂ : Fin 6} {z : EuclideanSpace ℝ (Fin 2)}
    (hz₁ : z ∈ pentagonCenterConfigs j₁) (hz₂ : z ∈ pentagonCenterConfigs j₂)
    (hm1 : z ≠ pt (-1) 0) (hp1 : z ≠ pt 1 0) : j₁ = j₂ := by
  have h1 := pentagonConfigRegion_of_mem hz₁ hm1 hp1
  have h2 := pentagonConfigRegion_of_mem hz₂ hm1 hp1
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have hlt3 : Real.sqrt 5 < 3 := by nlinarith
  have hqm5_pos : 0 < Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) := Real.sqrt_pos.mpr (by nlinarith)
  have hqm_pos : 0 < Real.sqrt (5 - 2 * Real.sqrt 5) := Real.sqrt_pos.mpr (by nlinarith)
  have hqm5_lt : Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) < 1 := by
    have hsq : Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) ^ 2 < 1 ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; linarith
    nlinarith
  have hqm_lt : Real.sqrt (5 - 2 * Real.sqrt 5) < 1 := by
    have hsq : Real.sqrt (5 - 2 * Real.sqrt 5) ^ 2 < 1 ^ 2 := by
      rw [Real.sq_sqrt (by nlinarith)]; linarith
    nlinarith
  have hqm_ne : Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) ≠ Real.sqrt (5 - 2 * Real.sqrt 5) := by
    intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)] at hsq
    nlinarith [hsq5, hpos5]
  have x_ne_zero : ∀ j : Fin 6, pentagonConfigRegion j z → z 0 ≠ 0 →
      (j = 0 ∧ (z 0 = (Real.sqrt 5 + 1) / 2 ∨ z 0 = -(Real.sqrt 5 + 1) / 2) ∧ 0 < z 1) ∨
      (j = 1 ∧ (z 0 = (Real.sqrt 5 + 1) / 2 ∨ z 0 = -(Real.sqrt 5 + 1) / 2) ∧ z 1 < 0) ∨
      (j = 2 ∧ (z 0 = (Real.sqrt 5 - 1) / 2 ∨ z 0 = -(Real.sqrt 5 - 1) / 2) ∧ z 1 < 0) ∨
      (j = 3 ∧ (z 0 = (Real.sqrt 5 - 1) / 2 ∨ z 0 = -(Real.sqrt 5 - 1) / 2) ∧ 0 < z 1) ∨
      (j = 4 ∧ (z 0 = (Real.sqrt 5 - 3) / 2 ∨ z 0 = (-Real.sqrt 5 - 3) / 2)) ∨
      (j = 5 ∧ (z 0 = (-Real.sqrt 5 + 3) / 2 ∨ z 0 = (Real.sqrt 5 + 3) / 2)) := by
    intro j hj hx0
    fin_cases j <;> dsimp only [pentagonConfigRegion] at hj
    · exact Or.inl ⟨rfl, hj.resolve_left (fun h ↦ hx0 h.1)⟩
    · exact Or.inr (Or.inl ⟨rfl, hj.resolve_left (fun h ↦ hx0 h.1)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hj.resolve_left (fun h ↦ hx0 h.1)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj.resolve_left (fun h ↦ hx0 h.1)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hj⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hj⟩))))
  by_cases hx0 : z 0 = 0
  · have y_case : ∀ j : Fin 6, pentagonConfigRegion j z →
        (j = 0 ∧ 1 < z 1) ∨ (j = 1 ∧ z 1 < -1) ∨
        (j = 2 ∧ (z 1 = -Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) ∨
          z 1 = Real.sqrt (5 - 2 * Real.sqrt 5))) ∨
        (j = 3 ∧ (z 1 = Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) ∨
          z 1 = -Real.sqrt (5 - 2 * Real.sqrt 5))) := by
      intro j hj
      fin_cases j <;> dsimp only [pentagonConfigRegion] at hj
      · rcases hj with ⟨_, hy⟩ | ⟨hx | hx, _⟩ <;>
          [exact Or.inl ⟨rfl, hy⟩; linarith; linarith]
      · rcases hj with ⟨_, hy⟩ | ⟨hx | hx, _⟩ <;>
          [exact Or.inr (Or.inl ⟨rfl, hy⟩); linarith; linarith]
      · rcases hj with ⟨_, hy⟩ | ⟨hx | hx, _⟩ <;>
          [exact Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩)); linarith; linarith]
      · rcases hj with ⟨_, hy⟩ | ⟨hx | hx, _⟩ <;>
          [exact Or.inr (Or.inr (Or.inr ⟨rfl, hy⟩)); linarith; linarith]
      · rcases hj with hx | hx <;> linarith
      · rcases hj with hx | hx <;> linarith
    rcases y_case j₁ h1 with ⟨rfl, hy1⟩ | ⟨rfl, hy1⟩ | ⟨rfl, hy1 | hy1⟩ | ⟨rfl, hy1 | hy1⟩ <;>
      rcases y_case j₂ h2 with ⟨rfl, hy2⟩ | ⟨rfl, hy2⟩ | ⟨rfl, hy2 | hy2⟩ | ⟨rfl, hy2 | hy2⟩ <;>
      first
      | rfl
      | linarith
      | exact absurd (by linarith :
          Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) = Real.sqrt (5 - 2 * Real.sqrt 5)) hqm_ne
  · rcases x_ne_zero j₁ h1 hx0 with ⟨rfl, hx1 | hx1, hy1⟩ | ⟨rfl, hx1 | hx1, hy1⟩ |
        ⟨rfl, hx1 | hx1, hy1⟩ | ⟨rfl, hx1 | hx1, hy1⟩ | ⟨rfl, hx1 | hx1⟩ | ⟨rfl, hx1 | hx1⟩ <;>
      rcases x_ne_zero j₂ h2 hx0 with ⟨rfl, hx2 | hx2, hy2⟩ | ⟨rfl, hx2 | hx2, hy2⟩ |
        ⟨rfl, hx2 | hx2, hy2⟩ | ⟨rfl, hx2 | hx2, hy2⟩ | ⟨rfl, hx2 | hx2⟩ | ⟨rfl, hx2 | hx2⟩ <;>
      first | rfl | linarith

private lemma exists_two_mem_of_ncard_ge_two {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hge : 2 ≤ S.ncard) :
    ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ := by
  obtain ⟨u₁, hu₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have hne2 : (S \ {u₁}).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_sdiff (singleton_subset_iff.mpr hu₁), ncard_singleton]
    omega
  obtain ⟨u₂, hu₂, hu₂1⟩ := hne2
  exact ⟨u₁, hu₁, u₂, hu₂, fun h ↦ hu₂1 (mem_singleton_iff.mpr h.symm)⟩

/-- **Normalized six-point classification** (Section 4, lines 181--250): every $6$-point planar
isosceles point set `S'` containing `(-1, 0)` and `(1, 0)` equals `pentagonCenterConfigs j` for
some `j : Fin 6`. -/
theorem normalized_six_point_classification {S' : Set (EuclideanSpace ℝ (Fin 2))}
    (hfin : S'.Finite) (hcard : S'.ncard = 6) (hm1 : pt (-1) 0 ∈ S') (hp1 : pt 1 0 ∈ S')
    (hiso : IsIsoscelesSet S') :
    ∃ j : Fin 6, S' = pentagonCenterConfigs j := by
  have hm1p1 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
  have hbase : ({pt (-1) 0, pt 1 0} : Set _) ⊆ S' := by rintro x (rfl | rfl) <;> assumption
  have hrem_card : (S' \ {pt (-1) 0, pt 1 0}).ncard = 4 := by
    have h1 := ncard_sdiff_add_ncard_of_subset hbase hfin
    rw [ncard_pair hm1p1, hcard] at h1
    omega
  have hrem_ne : (S' \ {pt (-1) 0, pt 1 0}).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨x, hx⟩ := hrem_ne
  have hrem2_ne : ((S' \ {pt (-1) 0, pt 1 0}) \ {x}).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_sdiff (singleton_subset_iff.mpr hx), hrem_card, ncard_singleton]
    omega
  obtain ⟨y, hy⟩ := hrem2_ne
  have hrem3_ne : (((S' \ {pt (-1) 0, pt 1 0}) \ {x}) \ {y}).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_sdiff (singleton_subset_iff.mpr hy),
      ncard_sdiff (singleton_subset_iff.mpr hx), hrem_card, ncard_singleton,
      ncard_singleton]
    omega
  obtain ⟨z, hz⟩ := hrem3_ne
  have hxy : x ≠ y := fun h ↦ hy.2 (mem_singleton_iff.mpr h.symm)
  have hxz : x ≠ z := fun h ↦ hz.1.2 (mem_singleton_iff.mpr h.symm)
  have hyz : y ≠ z := fun h ↦ hz.2 (mem_singleton_iff.mpr h.symm)
  have hsub_of : ∀ p ∈ S' \ {pt (-1) 0, pt 1 0},
      ∃ j : Fin 6, S' \ {p} ⊆ pentagonCenterConfigs j := by
    intro p hp
    have hcard5 : (S' \ {p}).ncard = 5 := by
      rw [ncard_sdiff (singleton_subset_iff.mpr hp.1), hcard, ncard_singleton]
    have hm1' : pt (-1) 0 ∈ S' \ {p} := ⟨hm1, fun h ↦ hp.2 (Or.inl (mem_singleton_iff.mp h).symm)⟩
    have hp1' : pt 1 0 ∈ S' \ {p} := ⟨hp1, fun h ↦ hp.2 (Or.inr (mem_singleton_iff.mp h).symm)⟩
    rcases normalized_five_point_classification hfin.sdiff hcard5 hm1' hp1'
        (hiso.subset sdiff_subset) with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact absurd (hi ▸ sdiff_subset)
        (not_exists_six_point_superset_diceFiveConfigs i hfin hcard · hiso)
    · exact ⟨j, hj⟩
  obtain ⟨j₁, hj₁⟩ := hsub_of x hx
  obtain ⟨j₂, hj₂⟩ := hsub_of y hy.1
  have hz_in₁ : z ∈ pentagonCenterConfigs j₁ :=
    hj₁ ⟨hz.1.1.1, fun h ↦ hxz (mem_singleton_iff.mp h).symm⟩
  have hz_in₂ : z ∈ pentagonCenterConfigs j₂ :=
    hj₂ ⟨hz.1.1.1, fun h ↦ hyz (mem_singleton_iff.mp h).symm⟩
  have hz_m1 : z ≠ pt (-1) 0 := fun h ↦ hz.1.1.2 (Or.inl h)
  have hz_p1 : z ≠ pt 1 0 := fun h ↦ hz.1.1.2 (Or.inr h)
  have hj_eq : j₁ = j₂ := eq_of_mem_pentagonCenterConfigs hz_in₁ hz_in₂ hz_m1 hz_p1
  have hS_sub : S' ⊆ pentagonCenterConfigs j₁ := by
    intro w hw
    by_cases hwx : w = x
    · subst hwx; exact hj_eq ▸ hj₂ ⟨hx.1, fun h ↦ hxy (mem_singleton_iff.mp h)⟩
    · exact hj₁ ⟨hw, fun h ↦ hwx (mem_singleton_iff.mp h)⟩
  exact ⟨j₁, Set.eq_of_subset_of_ncard_le hS_sub (by rw [hcard, pentagonCenterConfigs_ncard])
    (pentagonCenterConfigs_finite j₁)⟩

/-- **Existence of a six-point planar isosceles set** (Section 1, lines 20 & 25; Erdős Problem
E735): `regularPentagonWithCenterSet` is a finite $6$-point planar isosceles point set, witnessing
non-vacuity of `six_point_isosceles_areSimilar_regularPentagonWithCenter`. -/
theorem exists_six_point_isosceles_set :
    ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧ S.ncard = 6 ∧ IsIsoscelesSet S :=
  ⟨regularPentagonWithCenterSet, regularPentagonWithCenterSet_finite,
    regularPentagonWithCenterSet_ncard, isIsoscelesSet_regularPentagonWithCenterSet⟩

/-- **Main Theorem 1 (Erdős Problem E735, six-point uniqueness)** (Section 4, line 250):
every $6$-point subset $S \subset \mathbb{R}^2$ such that every triple of distinct points in $S$
forms an isosceles triangle is similar (`Set.AreSimilar`) to the regular pentagon with its
center `regularPentagonWithCenterSet`. -/
theorem six_point_isosceles_areSimilar_regularPentagonWithCenter
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hfin : S.Finite) (hcard : S.ncard = 6)
    (hiso : IsIsoscelesSet S) :
    S.AreSimilar regularPentagonWithCenterSet := by
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := exists_two_mem_of_ncard_ge_two (S := S) (by omega)
  obtain ⟨S', hsim, hm1, hp1⟩ := exists_similar_normalized_pair hu₁ hu₂ hne
  have hfin' : S'.Finite := by
    have : Finite S := hfin
    obtain ⟨e, -, -, -⟩ := hsim
    exact Finite.of_equiv S e
  have hcard' : S'.ncard = 6 := hsim.ncard_eq.symm.trans hcard
  obtain ⟨j, rfl⟩ :=
    normalized_six_point_classification hfin' hcard' hm1 hp1 (hiso.of_areSimilar hsim)
  exact hsim.trans (areSimilar_pentagonCenterConfigs j)

/-- **Main Theorem 2 (Erdős Problem E735, seven-point impossibility)** (Section 4, lines 252--254):
there does not exist a $7$-point subset $S \subset \mathbb{R}^2$ such that every triple of
distinct points in $S$ forms an isosceles triangle. -/
theorem no_seven_point_isosceles_set :
    ¬ ∃ S : Set (EuclideanSpace ℝ (Fin 2)), S.Finite ∧ S.ncard = 7 ∧ IsIsoscelesSet S := by
  rintro ⟨S, hfin, hcard, hiso⟩
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := exists_two_mem_of_ncard_ge_two (S := S) (by omega)
  obtain ⟨S', hsim, hm1, hp1⟩ := exists_similar_normalized_pair hu₁ hu₂ hne
  have hfin' : S'.Finite := by
    have : Finite S := hfin
    obtain ⟨e, -, -, -⟩ := hsim
    exact Finite.of_equiv S e
  have hcard' : S'.ncard = 7 := hsim.ncard_eq.symm.trans hcard
  have hiso' : IsIsoscelesSet S' := hiso.of_areSimilar hsim
  have hm1p1 : pt (-1) 0 ≠ pt 1 0 := by simp [pt_inj]; norm_num
  have hbase : ({pt (-1) 0, pt 1 0} : Set _) ⊆ S' := by rintro x (rfl | rfl) <;> assumption
  have hrem_card : (S' \ {pt (-1) 0, pt 1 0}).ncard = 5 := by
    have h1 := ncard_sdiff_add_ncard_of_subset hbase hfin'
    rw [ncard_pair hm1p1, hcard'] at h1
    omega
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S' \ {pt (-1) 0, pt 1 0}).ncard ≠ 0)
  have hrem2_ne : ((S' \ {pt (-1) 0, pt 1 0}) \ {x}).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_sdiff (singleton_subset_iff.mpr hx), hrem_card, ncard_singleton]
    omega
  obtain ⟨y, hy⟩ := hrem2_ne
  have hrem3_ne : (((S' \ {pt (-1) 0, pt 1 0}) \ {x}) \ {y}).Nonempty := by
    refine Set.nonempty_of_ncard_ne_zero ?_
    rw [ncard_sdiff (singleton_subset_iff.mpr hy),
      ncard_sdiff (singleton_subset_iff.mpr hx), hrem_card, ncard_singleton,
      ncard_singleton]
    omega
  obtain ⟨z, hz⟩ := hrem3_ne
  have hxy : x ≠ y := fun h ↦ hy.2 (mem_singleton_iff.mpr h.symm)
  have hxz : x ≠ z := fun h ↦ hz.1.2 (mem_singleton_iff.mpr h.symm)
  have hyz : y ≠ z := fun h ↦ hz.2 (mem_singleton_iff.mpr h.symm)
  have hsub_of : ∀ p ∈ S' \ {pt (-1) 0, pt 1 0},
      ∃ j : Fin 6, S' \ {p} = pentagonCenterConfigs j := by
    intro p hp
    have hcard6 : (S' \ {p}).ncard = 6 := by
      rw [ncard_sdiff (singleton_subset_iff.mpr hp.1), hcard', ncard_singleton]
    have hm1' : pt (-1) 0 ∈ S' \ {p} := ⟨hm1, fun h ↦ hp.2 (Or.inl (mem_singleton_iff.mp h).symm)⟩
    have hp1' : pt 1 0 ∈ S' \ {p} := ⟨hp1, fun h ↦ hp.2 (Or.inr (mem_singleton_iff.mp h).symm)⟩
    exact normalized_six_point_classification hfin'.sdiff hcard6 hm1' hp1'
      (hiso'.subset sdiff_subset)
  obtain ⟨j₁, hj₁⟩ := hsub_of x hx
  obtain ⟨j₂, hj₂⟩ := hsub_of y hy.1
  have hz_in₁ : z ∈ pentagonCenterConfigs j₁ :=
    hj₁ ▸ ⟨hz.1.1.1, fun h ↦ hxz (mem_singleton_iff.mp h).symm⟩
  have hz_in₂ : z ∈ pentagonCenterConfigs j₂ :=
    hj₂ ▸ ⟨hz.1.1.1, fun h ↦ hyz (mem_singleton_iff.mp h).symm⟩
  have hj_eq : j₁ = j₂ := eq_of_mem_pentagonCenterConfigs hz_in₁ hz_in₂
    (fun h ↦ hz.1.1.2 (Or.inl h)) (fun h ↦ hz.1.1.2 (Or.inr h))
  have hx_in : x ∈ S' \ {y} := ⟨hx.1, fun h ↦ hxy (mem_singleton_iff.mp h)⟩
  rw [hj₂, ← hj_eq, ← hj₁] at hx_in
  exact hx_in.2 (mem_singleton x)

end Papers.arxiv_2412_05190
