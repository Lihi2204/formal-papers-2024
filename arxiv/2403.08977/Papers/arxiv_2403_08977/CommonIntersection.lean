module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Chacón-Rivera, Pablo Pérez-Lantero,
   "On maximum-sum matchings of bichromatic points", arXiv:2403.08977,
   https://arxiv.org/abs/2403.08977. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08977.Characterization

import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common Intersection of Diametral Disks for Euclidean Quadrance

This module formalizes Section 3 (`sec:proof`) of Chacón-Rivera and Pérez-Lantero,
*On maximum-sum matchings of bichromatic points* (`arXiv:2403.08977`), proving Helly's theorem in
`ℝᵐ`, Propositions 3.2 and 3.3 (`prop:1`, `prop:2`), the 3-point common-intersection theorem
(collinear and non-collinear Cases 1--3), and Huemer et al.'s common-intersection theorem for
max-sum bichromatic matchings under squared Euclidean distance (`quadrance`).

## Main results

- `Papers.arxiv_2403_08977.theorem_helly`: Theorem 3.1 (`thm:helly`), Helly's theorem for finite
  families of convex sets in `ℝᵐ` (via `Convex.helly_theorem_set`).
- `Papers.arxiv_2403_08977.strip_inter_nonempty_of_isMaxSumTriple`: for Euclidean quadrance,
  a 6-point max-sum matching has nonempty triple strip intersection `S(a,b) ∩ S(b,c) ∩ S(c,a)`.
- `Papers.arxiv_2403_08977.prop_one`: Proposition 3.2 (`prop:1`).
- `Papers.arxiv_2403_08977.prop_two`: Proposition 3.3 (`prop:2`).
- `Papers.arxiv_2403_08977.common_intersection_two`,
  `Papers.arxiv_2403_08977.common_intersection_three`: common intersection for 2 and 3 pairs.
- `Papers.arxiv_2403_08977.theorem_huemer`,
  `Papers.arxiv_2403_08977.theorem_huemer_indexed`: Theorem 3.4 (Huemer et al.), common
  intersection of all diametral disks induced by any max-sum bichromatic matching under quadrance.
- `Papers.arxiv_2403_08977.case3_obtuse_counterexample`: concrete 6-point counterexample showing
  that the intermediate projection claim in Case 3 (`main.tex:337`) requires an extra subcase when
  `∠acb` is obtuse (resolved cleanly in `common_intersection_three_noncollinear`).
-/

public section

namespace Papers.arxiv_2403_08977

/-! ### Theorem 3.1: Helly's Theorem -/

/-- **Theorem 3.1 (Helly, `thm:helly`)**: Let `F` be a finite family of at least `m + 1` convex
sets in `ℝᵐ` (`EuclideanSpace ℝ (Fin m)`) such that every subfamily of `m + 1` sets has nonempty
intersection. Then all sets in `F` have nonempty common intersection. -/
theorem theorem_helly {m : ℕ} {F : Finset (Set (EuclideanSpace ℝ (Fin m)))}
    (hcard : m + 1 ≤ F.card)
    (hconv : ∀ X ∈ F, Convex ℝ X)
    (hinter : ∀ G : Finset (Set (EuclideanSpace ℝ (Fin m))),
      G ⊆ F → G.card = m + 1 → (⋂₀ (G : Set (Set (EuclideanSpace ℝ (Fin m))))).Nonempty) :
    (⋂₀ (F : Set (Set (EuclideanSpace ℝ (Fin m))))).Nonempty := by
  have hcard' : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 ≤ F.card := by
    rwa [finrank_euclideanSpace_fin]
  have hinter' : ∀ G : Finset (Set (EuclideanSpace ℝ (Fin m))),
      G ⊆ F → G.card = Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 →
        (⋂₀ (G : Set (Set (EuclideanSpace ℝ (Fin m))))).Nonempty := by
    intro G hG hGc
    exact hinter G hG (by rwa [finrank_euclideanSpace_fin] at hGc)
  exact Convex.helly_theorem_set hcard' hconv hinter'

/-! ### Triple strip intersection for squared Euclidean distance -/

/-- The 2D determinant `(v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)` of two planar vectors. -/
private def det2 (v₁ v₂ : Point) : ℝ :=
  v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0

/-- Helper: when `det2 v₁ v₂ = 0` and `v₁ ≠ 0`, `v₂` is a real scalar multiple of `v₁`. -/
private lemma exists_smul_eq_of_det2_eq_zero {v₁ v₂ : Point} (hv₁ : v₁ ≠ 0)
    (hdet : det2 v₁ v₂ = 0) : ∃ t : ℝ, v₂ = t • v₁ := by
  have hcoord : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv₁
    ext i; fin_cases i <;> simp [h.1, h.2]
  unfold det2 at hdet
  rcases hcoord with h0 | h1
  · refine ⟨v₂ 0 / v₁ 0, ?_⟩
    ext i; fin_cases i
    · change v₂ 0 = v₂ 0 / v₁ 0 * v₁ 0; field_simp
    · change v₂ 1 = v₂ 0 / v₁ 0 * v₁ 1; field_simp; linarith
  · refine ⟨v₂ 1 / v₁ 1, ?_⟩
    ext i; fin_cases i
    · change v₂ 0 = v₂ 1 / v₁ 1 * v₁ 0; field_simp; linarith
    · change v₂ 1 = v₂ 1 / v₁ 1 * v₁ 1; field_simp

/-- Helper: if `det2 v₁ v₂ ≠ 0`, the linear map `z ↦ (⟪v₁, z⟫, ⟪v₂, z⟫)` is surjective. -/
private lemma exists_inner_eq_of_det2_ne_zero {v₁ v₂ : Point} (hdet : det2 v₁ v₂ ≠ 0)
    (u₁ u₂ : ℝ) : ∃ z : Point, inner ℝ v₁ z = u₁ ∧ inner ℝ v₂ z = u₂ := by
  let D : ℝ := det2 v₁ v₂
  have hD_ne : D ≠ 0 := hdet
  have hD : D = v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 := rfl
  let z : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![(u₁ * v₂ 1 - u₂ * v₁ 1) / D, (v₁ 0 * u₂ - v₂ 0 * u₁) / D]
  have hz0 : z 0 = (u₁ * v₂ 1 - u₂ * v₁ 1) / D := rfl
  have hz1 : z 1 = (v₁ 0 * u₂ - v₂ 0 * u₁) / D := rfl
  refine ⟨z, ?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two]
    change z 0 * v₁ 0 + z 1 * v₁ 1 = u₁
    rw [hz0, hz1]
    field_simp
    linear_combination -u₁ * hD
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two]
    change z 0 * v₂ 0 + z 1 * v₂ 1 = u₂
    rw [hz0, hz1]
    field_simp
    linear_combination -u₂ * hD

/-- For squared Euclidean distance (`quadrance`), every 6-point max-sum matching has a nonempty
triple strip intersection `S(a, b) ∩ S(b, c) ∩ S(c, a)` (Section 3, `main.tex:258`). -/
theorem strip_inter_nonempty_of_isMaxSumTriple {a b c a' b' c' : Point}
    (hmax : IsMaxSumTriple quadrance a b c a' b' c') :
    (strip quadrance a b a' b' ∩ strip quadrance b c b' c' ∩ strip quadrance c a c' a').Nonempty :=
  by
  obtain ⟨⟨z₁, ⟨hz₁ab, hz₁bc⟩, hz₁ca⟩, ⟨z₂, ⟨hz₂ab, hz₂bc⟩, hz₂ca⟩,
    ⟨z₃, hz₃H, hz₃h⟩, ⟨z₄, hz₄H, hz₄h⟩, ⟨z₅, hz₅H, hz₅h⟩⟩ :=
    (theorem_characterization quadrance_isAdmissibleSemiMetric a b c a' b' c').mp hmax
  rw [mem_upperRegion_quadrance_iff] at hz₁ab hz₁bc hz₁ca hz₃H hz₄H hz₅H
  rw [mem_lowerRegion_quadrance_iff] at hz₂ab hz₂bc hz₂ca hz₃h hz₄h hz₅h
  have hsum_vec : (b - a) + (c - b) + (a - c) = 0 := by abel
  have hsum_inner : ∀ x : Point,
      inner ℝ (b - a) x + inner ℝ (c - b) x + inner ℝ (a - c) x = 0 := by
    intro x
    rw [← inner_add_left, ← inner_add_left, hsum_vec, inner_zero_left]
  have hαβ₁ : inner ℝ (b - a) b' ≤ inner ℝ (b - a) a' := le_trans hz₃H hz₃h
  have hαβ₂ : inner ℝ (c - b) c' ≤ inner ℝ (c - b) b' := le_trans hz₄H hz₄h
  have hαβ₃ : inner ℝ (a - c) a' ≤ inner ℝ (a - c) c' := le_trans hz₅H hz₅h
  have hsumα :
      inner ℝ (b - a) b' + inner ℝ (c - b) c' + inner ℝ (a - c) a' ≤ 0 := by
    linarith [hsum_inner z₁]
  have hsumβ :
      0 ≤ inner ℝ (b - a) a' + inner ℝ (c - b) b' + inner ℝ (a - c) c' := by
    linarith [hsum_inner z₂]
  by_cases hdet : det2 (b - a) (c - b) ≠ 0
  · set α₁ : ℝ := inner ℝ (b - a) b'
    set β₁ : ℝ := inner ℝ (b - a) a'
    set α₂ : ℝ := inner ℝ (c - b) c'
    set β₂ : ℝ := inner ℝ (c - b) b'
    set α₃ : ℝ := inner ℝ (a - c) a'
    set β₃ : ℝ := inner ℝ (a - c) c'
    let s : ℝ := max (α₁ + α₂) (-β₃)
    let u₁ : ℝ := min β₁ (s - α₂)
    let u₂ : ℝ := s - u₁
    have hs₁ : α₁ + α₂ ≤ s := le_max_left _ _
    have hs₂ : -β₃ ≤ s := le_max_right _ _
    have hs₃ : s ≤ β₁ + β₂ := max_le (by linarith) (by linarith)
    have hs₄ : s ≤ -α₃ := max_le (by linarith) (by linarith)
    have hu₁_ge : α₁ ≤ u₁ := le_min hαβ₁ (by linarith)
    have hu₁_le : u₁ ≤ β₁ := min_le_left _ _
    have hu₂_ge : α₂ ≤ u₂ := by
      have : u₁ ≤ s - α₂ := min_le_right _ _
      linarith
    have hu₂_le : u₂ ≤ β₂ := by
      rcases min_cases β₁ (s - α₂) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    obtain ⟨z, hz1, hz2⟩ := exists_inner_eq_of_det2_ne_zero hdet u₁ u₂
    have hz3 : inner ℝ (a - c) z = -(u₁ + u₂) := by linarith [hsum_inner z]
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_strip_quadrance_iff]; exact ⟨by linarith, by linarith⟩
    · rw [mem_strip_quadrance_iff]; exact ⟨by linarith, by linarith⟩
    · rw [mem_strip_quadrance_iff]; exact ⟨by linarith, by linarith⟩
  · push Not at hdet
    by_cases hab : b - a = 0
    · refine ⟨c', ⟨?_, ?_⟩, ?_⟩
      · rw [mem_strip_quadrance_iff, hab, inner_zero_left, inner_zero_left, inner_zero_left]
        exact ⟨le_rfl, le_rfl⟩
      · rw [mem_strip_quadrance_iff]; exact ⟨le_rfl, hαβ₂⟩
      · rw [mem_strip_quadrance_iff]; exact ⟨hαβ₃, le_rfl⟩
    by_cases hbc : c - b = 0
    · refine ⟨a', ⟨?_, ?_⟩, ?_⟩
      · rw [mem_strip_quadrance_iff]; exact ⟨hαβ₁, le_rfl⟩
      · rw [mem_strip_quadrance_iff, hbc, inner_zero_left, inner_zero_left, inner_zero_left]
        exact ⟨le_rfl, le_rfl⟩
      · rw [mem_strip_quadrance_iff]; exact ⟨le_rfl, hαβ₃⟩
    by_cases hca : a - c = 0
    · refine ⟨b', ⟨?_, ?_⟩, ?_⟩
      · rw [mem_strip_quadrance_iff]; exact ⟨le_rfl, hαβ₁⟩
      · rw [mem_strip_quadrance_iff]; exact ⟨hαβ₂, le_rfl⟩
      · rw [mem_strip_quadrance_iff, hca, inner_zero_left, inner_zero_left, inner_zero_left]
        exact ⟨le_rfl, le_rfl⟩
    obtain ⟨t, ht⟩ := exists_smul_eq_of_det2_eq_zero hab hdet
    have ht_ne0 : t ≠ 0 := by
      rintro rfl
      exact hbc (by simpa using ht)
    have hac : a - c = (-(1 + t)) • (b - a) := by
      calc
        a - c = -((b - a) + (c - b)) := by abel
        _ = -((b - a) + t • (b - a)) := by rw [ht]
        _ = (-(1 + t)) • (b - a) := by
          ext i; simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have ht_nem1 : t ≠ -1 := by
      rintro rfl
      exact hca (by simpa using hac)
    have hcb_inner : ∀ x : Point, inner ℝ (c - b) x = t * inner ℝ (b - a) x := by
      intro x; rw [ht, inner_smul_left, RCLike.conj_to_real]
    have hac_inner : ∀ x : Point, inner ℝ (a - c) x = -(1 + t) * inner ℝ (b - a) x := by
      intro x; rw [hac, inner_smul_left, RCLike.conj_to_real]
    rw [hcb_inner c', hcb_inner b'] at hαβ₂
    rw [hac_inner a', hac_inner c'] at hαβ₃
    by_cases ht_pos : 0 < t
    · have hcb' : inner ℝ (b - a) c' ≤ inner ℝ (b - a) b' := by nlinarith
      refine ⟨b', ⟨?_, ?_⟩, ?_⟩
      · rw [mem_strip_quadrance_iff]; exact ⟨le_rfl, hαβ₁⟩
      · rw [mem_strip_quadrance_iff, hcb_inner c', hcb_inner b']; exact ⟨hαβ₂, le_rfl⟩
      · rw [mem_strip_quadrance_iff, hac_inner a', hac_inner b', hac_inner c']
        exact ⟨by nlinarith, by nlinarith⟩
    · have ht_neg : t < 0 := lt_of_le_of_ne (le_of_not_gt ht_pos) ht_ne0
      by_cases ht_lt : t < -1
      · have hac' : inner ℝ (b - a) a' ≤ inner ℝ (b - a) c' := by nlinarith
        refine ⟨a', ⟨?_, ?_⟩, ?_⟩
        · rw [mem_strip_quadrance_iff]; exact ⟨hαβ₁, le_rfl⟩
        · rw [mem_strip_quadrance_iff, hcb_inner c', hcb_inner a', hcb_inner b']
          exact ⟨by nlinarith, by nlinarith⟩
        · rw [mem_strip_quadrance_iff, hac_inner a', hac_inner c']; exact ⟨le_rfl, hαβ₃⟩
      · have ht_gt : -1 < t := lt_of_le_of_ne (le_of_not_gt ht_lt) (Ne.symm ht_nem1)
        have hbc' : inner ℝ (b - a) b' ≤ inner ℝ (b - a) c' := by nlinarith
        have hca' : inner ℝ (b - a) c' ≤ inner ℝ (b - a) a' := by nlinarith
        refine ⟨c', ⟨?_, ?_⟩, ?_⟩
        · rw [mem_strip_quadrance_iff]; exact ⟨hbc', hca'⟩
        · rw [mem_strip_quadrance_iff, hcb_inner c', hcb_inner b']; exact ⟨le_rfl, hαβ₂⟩
        · rw [mem_strip_quadrance_iff, hac_inner a', hac_inner c']; exact ⟨hαβ₃, le_rfl⟩

/-! ### Proposition 3.2 (`prop:1`) and Proposition 3.3 (`prop:2`) -/

/-- Helper: inner product along the parameterized line `a + s • (b - a)` with `a` and `a'`. -/
private lemma inner_line_left {a b a' : Point} (hab : a ≠ b) (s : ℝ) :
    inner ℝ (a + s • (b - a) - a) (a + s • (b - a) - a') =
      s * (s - inner ℝ (a' - a) (b - a) / ‖b - a‖ ^ 2) * ‖b - a‖ ^ 2 := by
  have hnorm_ne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  have h1 : a + s • (b - a) - a = s • (b - a) := by abel
  have h2 : a + s • (b - a) - a' = s • (b - a) - (a' - a) := by abel
  rw [h1, h2, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm (a' - a) (b - a)]
  field_simp

/-- Helper: inner product along the parameterized line `a + s • (b - a)` with `b` and `b'`. -/
private lemma inner_line_right {a b b' : Point} (hab : a ≠ b) (s : ℝ) :
    inner ℝ (a + s • (b - a) - b) (a + s • (b - a) - b') =
      (s - 1) * (s - inner ℝ (b' - a) (b - a) / ‖b - a‖ ^ 2) * ‖b - a‖ ^ 2 := by
  have hnorm_ne : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab.symm)
  have h1 : a + s • (b - a) - b = (s - 1) • (b - a) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : a + s • (b - a) - b' = s • (b - a) - (b' - a) := by abel
  rw [h1, h2, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm (b' - a) (b - a)]
  field_simp

/-- **Proposition 3.2 (`prop:1`)**: For distinct `a, b ∈ ℝ²` and `z ∈ S(a, b)` (with respect to
Euclidean quadrance), let `z* = projOntoLine a b z` be the orthogonal projection of `z` onto the
line `ℓ(ab)`. Then:
(i) if `z* ∈ ab`, then `z* ∈ ℬ(aa') ∩ ℬ(bb')`;
(ii) if `z* ∈ τ(ab) \ ab`, then `z*, b ∈ ℬ(aa')`;
(iii) if `z* ∈ τ(ba) \ ab`, then `z*, a ∈ ℬ(bb')`. -/
theorem prop_one {a b a' b' z : Point} (hab : a ≠ b) (hz : z ∈ strip quadrance a b a' b') :
    (projOntoLine a b z ∈ segment ℝ a b →
      projOntoLine a b z ∈ diametralDisk a a' ∩ diametralDisk b b') ∧
    (projOntoLine a b z ∈ ray a b \ segment ℝ a b →
      projOntoLine a b z ∈ diametralDisk a a' ∧ b ∈ diametralDisk a a') ∧
    (projOntoLine a b z ∈ ray b a \ segment ℝ a b →
      projOntoLine a b z ∈ diametralDisk b b' ∧ a ∈ diametralDisk b b') := by
  have hnorm_pos : 0 < ‖b - a‖ ^ 2 := by
    have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    positivity
  set t : ℝ := inner ℝ (z - a) (b - a) / ‖b - a‖ ^ 2
  set ta : ℝ := inner ℝ (a' - a) (b - a) / ‖b - a‖ ^ 2
  set tb : ℝ := inner ℝ (b' - a) (b - a) / ‖b - a‖ ^ 2
  have hproj : projOntoLine a b z = a + t • (b - a) := projOntoLine_eq_add_smul hab z
  rw [mem_strip_quadrance_iff] at hz
  have htb_le_t : tb ≤ t := by
    apply div_le_div_of_nonneg_right _ hnorm_pos.le
    rw [inner_sub_left, inner_sub_left, real_inner_comm (b - a) b', real_inner_comm (b - a) z]
    linarith [hz.1]
  have ht_le_ta : t ≤ ta := by
    apply div_le_div_of_nonneg_right _ hnorm_pos.le
    rw [inner_sub_left, inner_sub_left, real_inner_comm (b - a) z, real_inner_comm (b - a) a']
    linarith [hz.2]
  have hmem_a : ∀ s : ℝ, s * (s - ta) ≤ 0 → a + s • (b - a) ∈ diametralDisk a a' := by
    intro s hs
    rw [mem_diametralDisk_iff_inner_nonpos, inner_line_left hab s]
    exact mul_nonpos_of_nonpos_of_nonneg hs hnorm_pos.le
  have hmem_b : ∀ s : ℝ, (s - 1) * (s - tb) ≤ 0 → a + s • (b - a) ∈ diametralDisk b b' := by
    intro s hs
    rw [mem_diametralDisk_iff_inner_nonpos, inner_line_right hab s]
    exact mul_nonpos_of_nonpos_of_nonneg hs hnorm_pos.le
  refine ⟨?_, ?_, ?_⟩
  · intro hseg
    rw [hproj, add_smul_mem_segment_iff hab] at hseg
    rw [hproj]
    exact ⟨hmem_a t (by nlinarith), hmem_b t (by nlinarith)⟩
  · intro hray
    rw [hproj, add_smul_mem_ray_diff_segment_iff hab] at hray
    rw [hproj]
    refine ⟨hmem_a t (by nlinarith), ?_⟩
    have hb_eq : a + (1 : ℝ) • (b - a) = b := by simp
    rw [← hb_eq]
    exact hmem_a 1 (by nlinarith)
  · intro hray
    rw [hproj, add_smul_mem_ray_symm_diff_segment_iff hab] at hray
    rw [hproj]
    refine ⟨hmem_b t (by nlinarith), ?_⟩
    have ha_eq : a + (0 : ℝ) • (b - a) = a := by simp
    rw [← ha_eq]
    exact hmem_b 0 (by nlinarith)

/-- Core single-wedge step of Proposition 3.3. -/
private lemma mem_diametralDisk_of_mem_wedge {p q r p' z : Point}
    (h1 : z ∈ lowerRegion quadrance p q p') (h2 : z ∈ upperRegion quadrance r p p')
    (hw : z ∈ wedge p q r) : z ∈ diametralDisk p p' := by
  rw [mem_lowerRegion_quadrance_iff] at h1
  rw [mem_upperRegion_quadrance_iff] at h2
  rw [mem_wedge_iff] at hw
  obtain ⟨s, t, hs, ht, hz⟩ := hw
  rw [mem_diametralDisk_iff_inner_nonpos]
  have hzp : z - p = s • (q - p) + t • (r - p) := by rw [hz]; abel
  have hq_le : inner ℝ (q - p) (z - p') ≤ 0 := by
    rw [inner_sub_right]; linarith
  have hr_le : inner ℝ (r - p) (z - p') ≤ 0 := by
    have : r - p = -(p - r) := by abel
    rw [this, inner_neg_left, inner_sub_right]
    linarith
  rw [hzp, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  nlinarith

/-- **Proposition 3.3 (`prop:2`)**: If `z ∈ S(a, b) ∩ S(b, c) ∩ S(c, a)` (with respect to Euclidean
quadrance), then:
- if `z ∈ ω(abc)`, then `z ∈ ℬ(aa')`;
- if `z ∈ ω(bca)`, then `z ∈ ℬ(bb')`;
- if `z ∈ ω(cab)`, then `z ∈ ℬ(cc')`. -/
theorem prop_two {a b c a' b' c' z : Point}
    (hz : z ∈ strip quadrance a b a' b' ∩ strip quadrance b c b' c' ∩ strip quadrance c a c' a') :
    (z ∈ wedge a b c → z ∈ diametralDisk a a') ∧
    (z ∈ wedge b c a → z ∈ diametralDisk b b') ∧
    (z ∈ wedge c a b → z ∈ diametralDisk c c') := by
  have hab := (mem_strip_iff_inter quadrance a b a' b' z).mp hz.1.1
  have hbc := (mem_strip_iff_inter quadrance b c b' c' z).mp hz.1.2
  have hca := (mem_strip_iff_inter quadrance c a c' a' z).mp hz.2
  exact ⟨mem_diametralDisk_of_mem_wedge hab.2 hca.1,
    mem_diametralDisk_of_mem_wedge hbc.2 hab.1,
    mem_diametralDisk_of_mem_wedge hca.2 hbc.1⟩

/-! ### Common intersection for 2 points and 3 points -/

/-- Pairwise intersection (`n = 2`): if `{(a, a'), (b, b')}` is a max-sum matching for Euclidean
quadrance, then `ℬ(aa') ∩ ℬ(bb')` is nonempty. -/
theorem common_intersection_two {a b a' b' : Point}
    (hmax : quadrance a b' + quadrance b a' ≤ quadrance a a' + quadrance b b') :
    (diametralDisk a a' ∩ diametralDisk b b').Nonempty := by
  by_cases hab : a = b
  · subst hab
    exact ⟨a, left_mem_diametralDisk a a', left_mem_diametralDisk a b'⟩
  · have ha'_strip : a' ∈ strip quadrance a b a' b' := by
      rw [mem_strip_iff]
      exact ⟨by linarith, le_rfl⟩
    have hp1 := prop_one hab ha'_strip
    set t : ℝ := inner ℝ (a' - a) (b - a) / ‖b - a‖ ^ 2
    have hproj : projOntoLine a b a' = a + t • (b - a) := projOntoLine_eq_add_smul hab a'
    by_cases ht0 : t < 0
    · have hray : projOntoLine a b a' ∈ ray b a \ segment ℝ a b := by
        rw [hproj, add_smul_mem_ray_symm_diff_segment_iff hab]; exact ht0
      exact ⟨a, left_mem_diametralDisk a a', (hp1.2.2 hray).2⟩
    · by_cases ht1 : t ≤ 1
      · have hseg : projOntoLine a b a' ∈ segment ℝ a b := by
          rw [hproj, add_smul_mem_segment_iff hab]; exact ⟨le_of_not_gt ht0, ht1⟩
        exact ⟨projOntoLine a b a', hp1.1 hseg⟩
      · have hray : projOntoLine a b a' ∈ ray a b \ segment ℝ a b := by
          rw [hproj, add_smul_mem_ray_diff_segment_iff hab]; exact lt_of_not_ge ht1
        exact ⟨b, (hp1.2.1 hray).2, left_mem_diametralDisk b b'⟩

/-- Helper for the collinear case when `b` lies on the closed segment `ac` with `a ≠ c`. -/
private lemma common_intersection_three_collinear_between {a b c a' b' c' : Point}
    (hac : a ≠ c) (hb : b ∈ segment ℝ a c)
    (hmax : IsMaxSumTriple quadrance a b c a' b' c') :
    (diametralDisk a a' ∩ diametralDisk b b' ∩ diametralDisk c c').Nonempty := by
  rw [segment_eq_image'] at hb
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hb
  rw [isMaxSumTriple_iff] at hmax
  obtain ⟨_, _, hswap_ab, hswap_bc, hswap_ca⟩ := hmax
  have hnorm_ne : ‖c - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hac.symm)
  have hba : a + s • (c - a) - a = s • (c - a) := by abel
  have hcb : c - (a + s • (c - a)) = (1 - s) • (c - a) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hca_ineq : inner ℝ (c - a) c' ≤ inner ℝ (c - a) a' := by
    have h2 : (quadrance c c' - quadrance a c') - (quadrance c a' - quadrance a a') =
        2 * inner ℝ (a - c) (c' - a') := quadrance_sub_sub_eq_inner c a c' a'
    have h3 : inner ℝ (a - c) (c' - a') = -(inner ℝ (c - a) c' - inner ℝ (c - a) a') := by
      have : a - c = -(c - a) := by abel
      rw [this, inner_neg_left, inner_sub_right]
    linarith [hswap_ca, h2, h3]
  have hab_ineq : s * inner ℝ (c - a) b' ≤ s * inner ℝ (c - a) a' := by
    have h2 := quadrance_sub_sub_eq_inner a (a + s • (c - a)) a' b'
    rw [hba, inner_smul_left, RCLike.conj_to_real, inner_sub_right] at h2
    linarith [hswap_ab, h2]
  have hbc_ineq : (1 - s) * inner ℝ (c - a) c' ≤ (1 - s) * inner ℝ (c - a) b' := by
    have h2 := quadrance_sub_sub_eq_inner (a + s • (c - a)) c b' c'
    rw [hcb, inner_smul_left, RCLike.conj_to_real, inner_sub_right] at h2
    linarith [hswap_bc, h2]
  by_cases hs0_eq : s = 0
  · subst hs0_eq
    simp only [zero_smul, add_zero] at hbc_ineq ⊢
    set t : ℝ := inner ℝ (c' - a) (c - a) / ‖c - a‖ ^ 2
    set zStar : Point := projOntoLine a c c'
    have hproj : zStar = a + t • (c - a) := projOntoLine_eq_add_smul hac c'
    have hca_s : c' ∈ strip quadrance a c a' c' := by
      rw [mem_strip_quadrance_iff]; exact ⟨le_rfl, hca_ineq⟩
    have hcb_s : c' ∈ strip quadrance a c b' c' := by
      rw [mem_strip_quadrance_iff]; exact ⟨le_rfl, by linarith⟩
    have hp_ac := prop_one hac hca_s
    have hp_bc := prop_one hac hcb_s
    by_cases ht0 : t < 0
    · have hray : zStar ∈ ray c a \ segment ℝ a c := by
        rw [hproj, add_smul_mem_ray_symm_diff_segment_iff hac]; exact ht0
      exact ⟨a, ⟨left_mem_diametralDisk a a', left_mem_diametralDisk a b'⟩, (hp_ac.2.2 hray).2⟩
    · by_cases ht1 : t ≤ 1
      · have hseg : zStar ∈ segment ℝ a c := by
          rw [hproj, add_smul_mem_segment_iff hac]; exact ⟨le_of_not_gt ht0, ht1⟩
        exact ⟨zStar, ⟨(hp_ac.1 hseg).1, (hp_bc.1 hseg).1⟩, (hp_ac.1 hseg).2⟩
      · have hray : zStar ∈ ray a c \ segment ℝ a c := by
          rw [hproj, add_smul_mem_ray_diff_segment_iff hac]; exact lt_of_not_ge ht1
        exact ⟨c, ⟨(hp_ac.2.1 hray).2, (hp_bc.2.1 hray).2⟩, left_mem_diametralDisk c c'⟩
  · by_cases hs1_eq : s = 1
    · subst hs1_eq
      simp only [one_smul, add_sub_cancel] at hab_ineq ⊢
      set t : ℝ := inner ℝ (a' - a) (c - a) / ‖c - a‖ ^ 2
      set zStar : Point := projOntoLine a c a'
      have hproj : zStar = a + t • (c - a) := projOntoLine_eq_add_smul hac a'
      have hca_s : a' ∈ strip quadrance a c a' c' := by
        rw [mem_strip_quadrance_iff]; exact ⟨hca_ineq, le_rfl⟩
      have hba_s : a' ∈ strip quadrance a c a' b' := by
        rw [mem_strip_quadrance_iff]; exact ⟨by linarith, le_rfl⟩
      have hp_ac := prop_one hac hca_s
      have hp_ab := prop_one hac hba_s
      by_cases ht0 : t < 0
      · have hray : zStar ∈ ray c a \ segment ℝ a c := by
          rw [hproj, add_smul_mem_ray_symm_diff_segment_iff hac]; exact ht0
        exact ⟨a, ⟨left_mem_diametralDisk a a', (hp_ab.2.2 hray).2⟩, (hp_ac.2.2 hray).2⟩
      · by_cases ht1 : t ≤ 1
        · have hseg : zStar ∈ segment ℝ a c := by
            rw [hproj, add_smul_mem_segment_iff hac]; exact ⟨le_of_not_gt ht0, ht1⟩
          exact ⟨zStar, ⟨(hp_ac.1 hseg).1, (hp_ab.1 hseg).2⟩, (hp_ac.1 hseg).2⟩
        · have hray : zStar ∈ ray a c \ segment ℝ a c := by
            rw [hproj, add_smul_mem_ray_diff_segment_iff hac]; exact lt_of_not_ge ht1
          exact ⟨c, ⟨(hp_ac.2.1 hray).2, left_mem_diametralDisk c b'⟩, left_mem_diametralDisk c c'⟩
    · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs0_eq)
      have h1s_pos : 0 < 1 - s :=
        lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hs1_eq)))
      have hb'_strip : b' ∈ strip quadrance a c a' c' := by
        rw [mem_strip_quadrance_iff]
        exact ⟨by nlinarith, by nlinarith⟩
      have hp_ac := prop_one hac hb'_strip
      set t : ℝ := inner ℝ (b' - a) (c - a) / ‖c - a‖ ^ 2
      set zStar : Point := projOntoLine a c b'
      have hproj : zStar = a + t • (c - a) := projOntoLine_eq_add_smul hac b'
      have hinner_b : ∀ u : ℝ,
          inner ℝ (a + u • (c - a) - (a + s • (c - a))) (a + u • (c - a) - b') =
            (u - s) * (u - t) * ‖c - a‖ ^ 2 := by
        intro u
        have h1 : a + u • (c - a) - (a + s • (c - a)) = (u - s) • (c - a) := by
          ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have h2 : a + u • (c - a) - b' = u • (c - a) - (b' - a) := by abel
        rw [h1, h2, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm (b' - a) (c - a)]
        dsimp only [t]
        field_simp
      by_cases ht0 : t < 0
      · have hray : zStar ∈ ray c a \ segment ℝ a c := by
          rw [hproj, add_smul_mem_ray_symm_diff_segment_iff hac]; exact ht0
        have ha_b : a ∈ diametralDisk (a + s • (c - a)) b' := by
          rw [mem_diametralDisk_iff_inner_nonpos]
          have h0 := hinner_b 0
          simp only [zero_smul, add_zero] at h0
          rw [h0]
          have hst : (0 - s) * (0 - t) ≤ 0 := by nlinarith
          exact mul_nonpos_of_nonpos_of_nonneg hst (sq_nonneg _)
        exact ⟨a, ⟨left_mem_diametralDisk a a', ha_b⟩, (hp_ac.2.2 hray).2⟩
      · by_cases ht1 : t ≤ 1
        · have hseg : zStar ∈ segment ℝ a c := by
            rw [hproj, add_smul_mem_segment_iff hac]; exact ⟨le_of_not_gt ht0, ht1⟩
          have hz_b : zStar ∈ diametralDisk (a + s • (c - a)) b' := by
            rw [mem_diametralDisk_iff_inner_nonpos, hproj, hinner_b t]
            simp only [sub_self, mul_zero, zero_mul, le_refl]
          exact ⟨zStar, ⟨(hp_ac.1 hseg).1, hz_b⟩, (hp_ac.1 hseg).2⟩
        · have hray : zStar ∈ ray a c \ segment ℝ a c := by
            rw [hproj, add_smul_mem_ray_diff_segment_iff hac]; exact lt_of_not_ge ht1
          have hc_b : c ∈ diametralDisk (a + s • (c - a)) b' := by
            rw [mem_diametralDisk_iff_inner_nonpos]
            have h1 := hinner_b 1
            simp only [one_smul, add_sub_cancel] at h1
            rw [h1]
            have hst : (1 - s) * (1 - t) ≤ 0 := by nlinarith
            exact mul_nonpos_of_nonpos_of_nonneg hst (sq_nonneg _)
          exact ⟨c, ⟨(hp_ac.2.1 hray).2, hc_b⟩, left_mem_diametralDisk c c'⟩

/-- Shared opposite-side projection lemma used in both Case 2 and Case 3: if
`z = l₀ • o + l₁ • p + l₂ • q` with `l₀ + l₁ + l₂ = 1`, `l₀ < 0`,
`z ∈ h(o, p) ∩ H(q, o)`, and `projOntoLine p q z ∈ pq`, then `projOntoLine p q z ∈ ℬ(oo')`. -/
private lemma projOntoLine_mem_diametralDisk_of_oppSide {o p q o' z : Point}
    {l₀ l₁ l₂ : ℝ} (hl₀ : l₀ < 0) (hsum : l₀ + l₁ + l₂ = 1)
    (hz_eq : z = l₀ • o + l₁ • p + l₂ • q)
    (h1 : z ∈ lowerRegion quadrance o p o') (h2 : z ∈ upperRegion quadrance q o o')
    (hseg : projOntoLine p q z ∈ segment ℝ p q) :
    projOntoLine p q z ∈ diametralDisk o o' := by
  rw [mem_lowerRegion_quadrance_iff] at h1
  rw [mem_upperRegion_quadrance_iff] at h2
  rw [segment_eq_image'] at hseg
  obtain ⟨s, ⟨hs0, hs1⟩, hs_eq⟩ := hseg
  dsimp only at hs_eq
  set zStar : Point := projOntoLine p q z
  set oPerp : Point := projOntoLine p q o
  have horth_z : inner ℝ (z - zStar) (q - p) = 0 := inner_sub_projOntoLine_eq_zero p q z
  have horth_o : inner ℝ (o - oPerp) (q - p) = 0 := inner_sub_projOntoLine_eq_zero p q o
  obtain ⟨r, hr⟩ := (mem_lineThrough_iff p q oPerp).mp (projOntoLine_mem p q o)
  have hzStar_sub_p : zStar - p = s • (q - p) := by rw [← hs_eq]; abel
  have hzStar_sub_oPerp : zStar - oPerp = (s - r) • (q - p) := by
    calc
      zStar - oPerp = (zStar - p) - (oPerp - p) := by abel
      _ = s • (q - p) - r • (q - p) := by rw [hzStar_sub_p, ← hr]
      _ = (s - r) • (q - p) := by rw [sub_smul]
  have hz_sub_zStar : z - zStar = l₀ • (o - oPerp) + (l₀ * r + l₂ - s) • (q - p) := by
    have ho_sub_p : o - p = (o - oPerp) + r • (q - p) := by
      calc
        o - p = (o - oPerp) + (oPerp - p) := by abel
        _ = (o - oPerp) + r • (q - p) := by rw [← hr]
    have hz_sub_p : z - p = l₀ • (o - p) + l₂ • (q - p) := by
      ext i
      rw [hz_eq]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (p i) * hsum
    calc
      z - zStar = (z - p) - (zStar - p) := by abel
      _ = l₀ • ((o - oPerp) + r • (q - p)) + l₂ • (q - p) - s • (q - p) := by
        rw [hz_sub_p, ho_sub_p, hzStar_sub_p]
      _ = l₀ • (o - oPerp) + (l₀ * r + l₂ - s) • (q - p) := by
        ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hterm1 : inner ℝ (zStar - o) (zStar - z) ≤ 0 := by
    have hsplit : zStar - o = (zStar - oPerp) - (o - oPerp) := by abel
    have hneg : zStar - z = -(z - zStar) := by abel
    rw [hsplit, hneg, inner_neg_right, inner_sub_left, hzStar_sub_oPerp, inner_smul_left,
      RCLike.conj_to_real, real_inner_comm (z - zStar) (q - p), horth_z, mul_zero, zero_sub,
      neg_neg, hz_sub_zStar, inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, horth_o, mul_zero, add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hl₀.le (sq_nonneg _)
  have hterm2 : inner ℝ (zStar - o) (z - o') ≤ 0 := by
    have hzo : zStar - o = (1 - s) • (p - o) + s • (q - o) := by
      ext i
      rw [← hs_eq]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hp_le : inner ℝ (p - o) (z - o') ≤ 0 := by rw [inner_sub_right]; linarith
    have hq_le : inner ℝ (q - o) (z - o') ≤ 0 := by
      have : q - o = -(o - q) := by abel
      rw [this, inner_neg_left, inner_sub_right]
      linarith
    rw [hzo, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
    nlinarith
  rw [mem_diametralDisk_iff_inner_nonpos]
  have hdecomp : zStar - o' = (zStar - z) + (z - o') := by abel
  rw [hdecomp, inner_add_right]
  linarith

/-- Helper for Case 2 (`la < 0`, `0 ≤ lb`, `0 ≤ lc`): finds a point in
`ℬ(aa') ∩ ℬ(bb') ∩ ℬ(cc')`. -/
private lemma common_intersection_case_two {a b c a' b' c' z : Point}
    {la lb lc : ℝ} (hbc : b ≠ c) (hla : la < 0) (hlb : 0 ≤ lb) (hlc : 0 ≤ lc)
    (hsum : la + lb + lc = 1) (hz_eq : z = la • a + lb • b + lc • c)
    (hz : z ∈ strip quadrance a b a' b' ∩ strip quadrance b c b' c' ∩ strip quadrance c a c' a') :
    (diametralDisk a a' ∩ diametralDisk b b' ∩ diametralDisk c c').Nonempty := by
  have hab_s := (mem_strip_iff_inter quadrance a b a' b' z).mp hz.1.1
  have hca_s := (mem_strip_iff_inter quadrance c a c' a' z).mp hz.2
  have hp1 := prop_one hbc hz.1.2
  set t : ℝ := inner ℝ (z - b) (c - b) / ‖c - b‖ ^ 2
  set zStar : Point := projOntoLine b c z
  have hproj : zStar = b + t • (c - b) := projOntoLine_eq_add_smul hbc z
  have hnorm_pos : 0 < ‖c - b‖ ^ 2 := by
    have : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
    positivity
  have hinner_t : inner ℝ (z - b) (c - b) = t * ‖c - b‖ ^ 2 :=
    (div_mul_cancel₀ _ (ne_of_gt hnorm_pos)).symm
  by_cases ht0 : t < 0
  · -- Subcase 2c: `z* ∈ τ(cb) \ bc`, yields `b ∈ ℬ(aa') ∩ ℬ(bb') ∩ ℬ(cc')`.
    have hray : zStar ∈ ray c b \ segment ℝ b c := by
      rw [hproj, add_smul_mem_ray_symm_diff_segment_iff hbc]; exact ht0
    have hb_c : b ∈ diametralDisk c c' := (hp1.2.2 hray).2
    have hinner_neg : inner ℝ (z - b) (c - b) < 0 := by nlinarith
    have hzb : z - b = (-la) • (b - a) - lc • (b - c) := by
      ext i; rw [hz_eq]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (b i) * hsum
    have hdot_pos : 0 < (-la) * inner ℝ (b - a) (b - c) - lc * ‖b - c‖ ^ 2 := by
      have h1 : inner ℝ (z - b) (b - c) = (-la) * inner ℝ (b - a) (b - c) - lc * ‖b - c‖ ^ 2 := by
        rw [hzb, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have h2 : inner ℝ (z - b) (b - c) = -inner ℝ (z - b) (c - b) := by
        have : b - c = -(c - b) := by abel
        rw [this, inner_neg_right]
      linarith
    have huv_pos : 0 < inner ℝ (b - a) (b - c) := by
      have : 0 ≤ lc * ‖b - c‖ ^ 2 := mul_nonneg hlc (sq_nonneg _)
      nlinarith
    have hcs : inner ℝ (b - a) (b - c) ^ 2 ≤ ‖b - a‖ ^ 2 * ‖b - c‖ ^ 2 := by
      have h := abs_real_inner_le_norm (b - a) (b - c)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa only [sq_abs, mul_pow] using hsq
    have hba_zb : 0 < inner ℝ (b - a) (z - b) := by
      have h1 : inner ℝ (b - a) (z - b) = (-la) * ‖b - a‖ ^ 2 - lc * inner ℝ (b - a) (b - c) := by
        rw [hzb, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hbc_sq_pos : 0 < ‖b - c‖ ^ 2 := by rwa [norm_sub_rev]
      have hmul : 0 < ‖b - c‖ ^ 2 * inner ℝ (b - a) (z - b) := by
        rw [h1]
        have hlt : lc * ‖b - c‖ ^ 2 * inner ℝ (b - a) (b - c) <
            (-la) * inner ℝ (b - a) (b - c) ^ 2 := by nlinarith
        nlinarith
      nlinarith [hbc_sq_pos, hmul]
    have hb_a : b ∈ diametralDisk a a' := by
      rw [mem_diametralDisk_iff_inner_nonpos]
      have h1 : inner ℝ (b - a) (z - a') ≤ 0 := by
        have h := (mem_lowerRegion_quadrance_iff a b a' z).mp hab_s.2
        rw [inner_sub_right]; linarith
      have h2 : b - a' = -(z - b) + (z - a') := by abel
      rw [h2, inner_add_right, inner_neg_right]
      linarith
    exact ⟨b, ⟨hb_a, left_mem_diametralDisk b b'⟩, hb_c⟩
  · by_cases ht1 : t ≤ 1
    · -- Subcase 2a: `z* ∈ bc`, yields `z* ∈ ℬ(aa') ∩ ℬ(bb') ∩ ℬ(cc')`.
      have hseg : zStar ∈ segment ℝ b c := by
        rw [hproj, add_smul_mem_segment_iff hbc]; exact ⟨le_of_not_gt ht0, ht1⟩
      have hza : zStar ∈ diametralDisk a a' :=
        projOntoLine_mem_diametralDisk_of_oppSide hla hsum hz_eq hab_s.2 hca_s.1 hseg
      exact ⟨zStar, ⟨hza, (hp1.1 hseg).1⟩, (hp1.1 hseg).2⟩
    · -- Subcase 2b: `z* ∈ τ(bc) \ bc`, yields `c ∈ ℬ(aa') ∩ ℬ(bb') ∩ ℬ(cc')`.
      have hray : zStar ∈ ray b c \ segment ℝ b c := by
        rw [hproj, add_smul_mem_ray_diff_segment_iff hbc]; exact lt_of_not_ge ht1
      have hc_b : c ∈ diametralDisk b b' := (hp1.2.1 hray).2
      have hinner_pos : 0 < inner ℝ (z - c) (c - b) := by
        have h2 : z - c = (z - b) - (c - b) := by abel
        rw [h2, inner_sub_left, real_inner_self_eq_norm_sq, hinner_t]
        nlinarith
      have hzc : z - c = (-la) • (c - a) - lb • (c - b) := by
        ext i; rw [hz_eq]
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (c i) * hsum
      have hdot_pos : 0 < (-la) * inner ℝ (c - a) (c - b) - lb * ‖c - b‖ ^ 2 := by
        have h1 : inner ℝ (z - c) (c - b) = (-la) * inner ℝ (c - a) (c - b) - lb * ‖c - b‖ ^ 2 := by
          rw [hzc, inner_sub_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        linarith
      have huv_pos : 0 < inner ℝ (c - a) (c - b) := by
        have : 0 ≤ lb * ‖c - b‖ ^ 2 := mul_nonneg hlb (sq_nonneg _)
        nlinarith
      have hcs : inner ℝ (c - a) (c - b) ^ 2 ≤ ‖c - a‖ ^ 2 * ‖c - b‖ ^ 2 := by
        have h := abs_real_inner_le_norm (c - a) (c - b)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
        simpa only [sq_abs, mul_pow] using hsq
      have hca_zc : 0 < inner ℝ (c - a) (z - c) := by
        have h1 : inner ℝ (c - a) (z - c) = (-la) * ‖c - a‖ ^ 2 - lb * inner ℝ (c - a) (c - b) := by
          rw [hzc, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq]
        have hmul : 0 < ‖c - b‖ ^ 2 * inner ℝ (c - a) (z - c) := by
          rw [h1]
          have hlt : lb * ‖c - b‖ ^ 2 * inner ℝ (c - a) (c - b) <
              (-la) * inner ℝ (c - a) (c - b) ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have hc_a : c ∈ diametralDisk a a' := by
        rw [mem_diametralDisk_iff_inner_nonpos]
        have h1 : inner ℝ (c - a) (z - a') ≤ 0 := by
          have h := (mem_upperRegion_quadrance_iff c a a' z).mp hca_s.1
          have hneg : c - a = -(a - c) := by abel
          rw [hneg, inner_neg_left, inner_sub_right]
          linarith
        have h2 : c - a' = -(z - c) + (z - a') := by abel
        rw [h2, inner_add_right, inner_neg_right]
        linarith
      exact ⟨c, ⟨hc_a, hc_b⟩, left_mem_diametralDisk c c'⟩

/-- Helper for Case 3 obtuse subcase (`la < 0`, `lb < 0`, `inner (z - c) (c - a) ≤ 0`):
yields either `a` or `projOntoLine a c z` in `ℬ(aa') ∩ ℬ(bb') ∩ ℬ(cc')`. -/
private lemma common_intersection_case_three_obtuse {a b c a' b' c' z : Point}
    {la lb lc : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hla : la < 0) (hlb : lb < 0)
    (hz_eq : z = la • a + lb • b + lc • c) (hsum : la + lb + lc = 1)
    (hz : z ∈ strip quadrance a b a' b' ∩ strip quadrance b c b' c' ∩ strip quadrance c a c' a')
    (hle : inner ℝ (z - c) (c - a) ≤ 0) :
    (diametralDisk a a' ∩ diametralDisk b b' ∩ diametralDisk c c').Nonempty := by
  have hab_s := (mem_strip_iff_inter quadrance a b a' b' z).mp hz.1.1
  have hbc_s := (mem_strip_iff_inter quadrance b c b' c' z).mp hz.1.2
  have hz_ac : z ∈ strip quadrance a c a' c' := by
    rw [mem_strip_quadrance_iff]
    have hca := (mem_strip_quadrance_iff c a c' a' z).mp hz.2
    have hneg : c - a = -(a - c) := by abel
    rw [hneg, inner_neg_left, inner_neg_left, inner_neg_left]
    exact ⟨by linarith [hca.2], by linarith [hca.1]⟩
  have hp1_ac := prop_one hac hz_ac
  have hnorm_ac_pos : 0 < ‖c - a‖ ^ 2 := by
    have : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
    positivity
  set t : ℝ := inner ℝ (z - a) (c - a) / ‖c - a‖ ^ 2
  set zStar : Point := projOntoLine a c z
  have hproj : zStar = a + t • (c - a) := projOntoLine_eq_add_smul hac z
  have hinner_t : inner ℝ (z - a) (c - a) = t * ‖c - a‖ ^ 2 :=
    (div_mul_cancel₀ _ (ne_of_gt hnorm_ac_pos)).symm
  have ht_le1 : t ≤ 1 := by
    have h1 : inner ℝ (z - a) (c - a) = inner ℝ (z - c) (c - a) + ‖c - a‖ ^ 2 := by
      have : z - a = (z - c) + (c - a) := by abel
      rw [this, inner_add_left, real_inner_self_eq_norm_sq]
    dsimp only [t]
    rw [div_le_one hnorm_ac_pos]
    linarith
  by_cases ht0 : t < 0
  · -- `zStar ∈ τ(ca) \ ac`: `a ∈ ℬ(cc')`, and Cauchy–Schwarz forces `a ∈ ℬ(bb')`.
    have hray_ac : zStar ∈ ray c a \ segment ℝ a c := by
      rw [hproj, add_smul_mem_ray_symm_diff_segment_iff hac]; exact ht0
    have ha_c : a ∈ diametralDisk c c' := (hp1_ac.2.2 hray_ac).2
    have hza_ca_neg : inner ℝ (z - a) (c - a) < 0 := by nlinarith
    have hza : z - a = (1 - la) • (c - a) + (-lb) • (c - b) := by
      ext i; rw [hz_eq]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (c i) * hsum
    have hdot_neg : (1 - la) * ‖c - a‖ ^ 2 + (-lb) * inner ℝ (c - a) (c - b) < 0 := by
      have h1 : inner ℝ (z - a) (c - a) =
          (1 - la) * ‖c - a‖ ^ 2 + (-lb) * inner ℝ (c - a) (c - b) := by
        rw [hza, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm (c - a) (c - b)]
      linarith
    have hneg_dot : 0 < -inner ℝ (c - a) (c - b) := by
      have hpos1 : 0 < (1 - la) * ‖c - a‖ ^ 2 := mul_pos (by linarith) hnorm_ac_pos
      nlinarith [hpos1, hdot_neg, hlb]
    have hcs : inner ℝ (c - a) (c - b) ^ 2 ≤ ‖c - a‖ ^ 2 * ‖c - b‖ ^ 2 := by
      have h := abs_real_inner_le_norm (c - a) (c - b)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa only [sq_abs, mul_pow] using hsq
    have hza_cb_pos : 0 < inner ℝ (z - a) (c - b) := by
      have h1 : inner ℝ (z - a) (c - b) =
          (1 - la) * inner ℝ (c - a) (c - b) + (-lb) * ‖c - b‖ ^ 2 := by
        rw [hza, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      have hmul : 0 < ‖c - a‖ ^ 2 * inner ℝ (z - a) (c - b) := by
        rw [h1]
        have hlt : (1 - la) * ‖c - a‖ ^ 2 * (-inner ℝ (c - a) (c - b)) <
            (-lb) * (-inner ℝ (c - a) (c - b)) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have hza_ba_neg : inner ℝ (z - a) (b - a) < 0 := by
      have hba : b - a = (c - a) - (c - b) := by abel
      rw [hba, inner_sub_right]
      linarith
    have hp1_ab := prop_one hab hz.1.1
    have hnorm_ab_pos : 0 < ‖b - a‖ ^ 2 := by
      have : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
      positivity
    have hray_ab : projOntoLine a b z ∈ ray b a \ segment ℝ a b := by
      rw [projOntoLine_eq_add_smul hab z, add_smul_mem_ray_symm_diff_segment_iff hab]
      exact div_neg_of_neg_of_pos hza_ba_neg hnorm_ab_pos
    exact ⟨a, ⟨left_mem_diametralDisk a a', (hp1_ab.2.2 hray_ab).2⟩, ha_c⟩
  · -- `zStar ∈ ac`: `zStar ∈ ℬ(aa') ∩ ℬ(cc')`, opposite-side projection gives `zStar ∈ ℬ(bb')`.
    have hseg : zStar ∈ segment ℝ a c := by
      rw [hproj, add_smul_mem_segment_iff hac]; exact ⟨le_of_not_gt ht0, ht_le1⟩
    have hz_eq' : z = lb • b + lc • c + la • a := by rw [hz_eq]; abel
    have hseg' : projOntoLine c a z ∈ segment ℝ c a := by
      rw [projOntoLine_comm, segment_symm]; exact hseg
    have hzb : zStar ∈ diametralDisk b b' := by
      dsimp only [zStar]
      rw [projOntoLine_comm]
      exact projOntoLine_mem_diametralDisk_of_oppSide hlb (by linarith) hz_eq'
        hbc_s.2 hab_s.1 hseg'
    exact ⟨zStar, ⟨(hp1_ac.1 hseg).1, hzb⟩, (hp1_ac.1 hseg).2⟩

/-- Helper for Case 3 (`la < 0`, `lb < 0`, `0 < lc`): finds a point in
`ℬ(aa') ∩ ℬ(bb') ∩ ℬ(cc')`. -/
private lemma common_intersection_case_three {a b c a' b' c' z : Point}
    {la lb lc : ℝ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hla : la < 0) (hlb : lb < 0)
    (hz_eq : z = la • a + lb • b + lc • c) (hsum : la + lb + lc = 1)
    (hz : z ∈ strip quadrance a b a' b' ∩ strip quadrance b c b' c' ∩ strip quadrance c a c' a') :
    (diametralDisk a a' ∩ diametralDisk b b' ∩ diametralDisk c c').Nonempty := by
  by_cases hpa : inner ℝ (z - c) (c - a) ≤ 0
  · exact common_intersection_case_three_obtuse hab hac hla hlb hz_eq hsum hz hpa
  · by_cases hpb : inner ℝ (z - c) (c - b) ≤ 0
    · have hz_swap : z ∈ strip quadrance b a b' a' ∩ strip quadrance a c a' c' ∩
          strip quadrance c b c' b' := by
        have hflip : ∀ (p q p' q' : Point),
            z ∈ strip quadrance p q p' q' → z ∈ strip quadrance q p q' p' := by
          intro p q p' q' h
          rw [mem_strip_quadrance_iff] at h ⊢
          have hneg : p - q = -(q - p) := by abel
          rw [hneg, inner_neg_left, inner_neg_left, inner_neg_left]
          exact ⟨by linarith [h.2], by linarith [h.1]⟩
        exact ⟨⟨hflip _ _ _ _ hz.1.1, hflip _ _ _ _ hz.2⟩, hflip _ _ _ _ hz.1.2⟩
      have hres := common_intersection_case_three_obtuse hab.symm hbc hlb hla
        (by rw [hz_eq]; abel) (by linarith) hz_swap hpb
      obtain ⟨w, ⟨hwb, hwa⟩, hwc⟩ := hres
      exact ⟨w, ⟨hwa, hwb⟩, hwc⟩
    · push Not at hpa hpb
      have hnorm_ac_pos : 0 < ‖c - a‖ ^ 2 := by
        have : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
        positivity
      have hnorm_bc_pos : 0 < ‖c - b‖ ^ 2 := by
        have : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
        positivity
      have hz_ac : z ∈ strip quadrance a c a' c' := by
        rw [mem_strip_quadrance_iff]
        have hca := (mem_strip_quadrance_iff c a c' a' z).mp hz.2
        have hneg : c - a = -(a - c) := by abel
        rw [hneg, inner_neg_left, inner_neg_left, inner_neg_left]
        exact ⟨by linarith [hca.2], by linarith [hca.1]⟩
      have hp1_ac := prop_one hac hz_ac
      have hp1_bc := prop_one hbc hz.1.2
      have hray_ac : projOntoLine a c z ∈ ray a c \ segment ℝ a c := by
        rw [projOntoLine_eq_add_smul hac z, add_smul_mem_ray_diff_segment_iff hac,
          one_lt_div hnorm_ac_pos]
        have : z - a = (z - c) + (c - a) := by abel
        rw [this, inner_add_left, real_inner_self_eq_norm_sq]
        linarith
      have hray_bc : projOntoLine b c z ∈ ray b c \ segment ℝ b c := by
        rw [projOntoLine_eq_add_smul hbc z, add_smul_mem_ray_diff_segment_iff hbc,
          one_lt_div hnorm_bc_pos]
        have : z - b = (z - c) + (c - b) := by abel
        rw [this, inner_add_left, real_inner_self_eq_norm_sq]
        linarith
      exact ⟨c, ⟨(hp1_ac.2.1 hray_ac).2, (hp1_bc.2.1 hray_bc).2⟩, left_mem_diametralDisk c c'⟩

/-- Helper: cyclic permutation of a triple strip intersection. -/
private lemma strip_inter_cycle {a b c a' b' c' z : Point}
    (hz : z ∈ strip quadrance a b a' b' ∩ strip quadrance b c b' c' ∩ strip quadrance c a c' a') :
    z ∈ strip quadrance b c b' c' ∩ strip quadrance c a c' a' ∩ strip quadrance a b a' b' :=
  ⟨⟨hz.1.2, hz.2⟩, hz.1.1⟩

/-- Common intersection for 3 non-collinear red points (`det2 (b - a) (c - b) ≠ 0`), proving Cases
1, 2, and 3 of Section 3 (`main.tex:301--339`). -/
private lemma common_intersection_three_noncollinear {a b c a' b' c' : Point}
    (hdet : det2 (b - a) (c - b) ≠ 0) (hmax : IsMaxSumTriple quadrance a b c a' b' c') :
    (diametralDisk a a' ∩ diametralDisk b b' ∩ diametralDisk c c').Nonempty := by
  have hab : a ≠ b := by
    rintro rfl; apply hdet; simp [det2]
  have hbc : b ≠ c := by
    rintro rfl; apply hdet; simp [det2]
  have hac : a ≠ c := by
    rintro rfl; apply hdet
    unfold det2
    simp only [PiLp.sub_apply]
    ring
  obtain ⟨z, hz⟩ := strip_inter_nonempty_of_isMaxSumTriple hmax
  -- Compute barycentric coordinates of `z` with respect to `(a, b, c)`.
  let D : ℝ := det2 (b - a) (c - a)
  have hD_eq : D = det2 (b - a) (c - b) := by
    dsimp only [D, det2]
    simp only [PiLp.sub_apply]
    ring
  have hD_ne : D ≠ 0 := hD_eq.symm ▸ hdet
  let lb : ℝ := det2 (z - a) (c - a) / D
  let lc : ℝ := det2 (b - a) (z - a) / D
  let la : ℝ := 1 - lb - lc
  have hsum : la + lb + lc = 1 := by dsimp only [la]; ring
  have hz_eq : z = la • a + lb • b + lc • c := by
    ext i
    fin_cases i
    · change z 0 = la * a 0 + lb * b 0 + lc * c 0
      dsimp only [la, lb, lc]
      field_simp
      dsimp only [D, det2]
      simp only [PiLp.sub_apply]
      ring
    · change z 1 = la * a 1 + lb * b 1 + lc * c 1
      dsimp only [la, lb, lc]
      field_simp
      dsimp only [D, det2]
      simp only [PiLp.sub_apply]
      ring
  -- Case 1: all three barycentric coordinates nonnegative (`z ∈ Δabc`).
  by_cases h1 : 0 ≤ la ∧ 0 ≤ lb ∧ 0 ≤ lc
  · have htri : z ∈ triangle a b c := by
      rw [mem_triangle_iff]
      exact ⟨la, lb, lc, h1.1, h1.2.1, h1.2.2, hsum, hz_eq⟩
    have hp2 := prop_two hz
    have hw1 : z ∈ wedge a b c := triangle_subset_wedge a b c htri
    have hw2 : z ∈ wedge b c a := by
      have htri2 : z ∈ triangle b c a := by
        rw [mem_triangle_iff]
        exact ⟨lb, lc, la, h1.2.1, h1.2.2, h1.1, by linarith, by rw [hz_eq]; abel⟩
      exact triangle_subset_wedge b c a htri2
    have hw3 : z ∈ wedge c a b := by
      have htri3 : z ∈ triangle c a b := by
        rw [mem_triangle_iff]
        exact ⟨lc, la, lb, h1.2.2, h1.1, h1.2.1, by linarith, by rw [hz_eq]; abel⟩
      exact triangle_subset_wedge c a b htri3
    exact ⟨z, ⟨hp2.1 hw1, hp2.2.1 hw2⟩, hp2.2.2 hw3⟩
  -- Case 2: exactly one barycentric coordinate negative.
  by_cases h2a : la < 0 ∧ 0 ≤ lb ∧ 0 ≤ lc
  · exact common_intersection_case_two hbc h2a.1 h2a.2.1 h2a.2.2 hsum hz_eq hz
  by_cases h2b : lb < 0 ∧ 0 ≤ lc ∧ 0 ≤ la
  · obtain ⟨w, ⟨hwb, hwc⟩, hwa⟩ := common_intersection_case_two hac.symm h2b.1 h2b.2.1 h2b.2.2
      (by linarith) (by rw [hz_eq]; abel) (strip_inter_cycle hz)
    exact ⟨w, ⟨hwa, hwb⟩, hwc⟩
  by_cases h2c : lc < 0 ∧ 0 ≤ la ∧ 0 ≤ lb
  · obtain ⟨w, ⟨hwc, hwa⟩, hwb⟩ := common_intersection_case_two hab h2c.1 h2c.2.1 h2c.2.2
      (by linarith) (by rw [hz_eq]; abel) (strip_inter_cycle (strip_inter_cycle hz))
    exact ⟨w, ⟨hwa, hwb⟩, hwc⟩
  -- Case 3: exactly two barycentric coordinates negative.
  by_cases h3c : la < 0 ∧ lb < 0
  · exact common_intersection_case_three hab hbc hac h3c.1 h3c.2 hz_eq hsum hz
  by_cases h3a : lb < 0 ∧ lc < 0
  · obtain ⟨w, ⟨hwb, hwc⟩, hwa⟩ := common_intersection_case_three hbc hac.symm hab.symm
      h3a.1 h3a.2 (by rw [hz_eq]; abel) (by linarith) (strip_inter_cycle hz)
    exact ⟨w, ⟨hwa, hwb⟩, hwc⟩
  · have h3b : lc < 0 ∧ la < 0 := by
      by_contra h
      rcases lt_or_ge la 0 with hla | hla <;>
        rcases lt_or_ge lb 0 with hlb | hlb <;>
        rcases lt_or_ge lc 0 with hlc | hlc
      · linarith
      · exact h3c ⟨hla, hlb⟩
      · exact h ⟨hlc, hla⟩
      · exact h2a ⟨hla, hlb, hlc⟩
      · exact h3a ⟨hlb, hlc⟩
      · exact h2b ⟨hlb, hlc, hla⟩
      · exact h2c ⟨hlc, hla, hlb⟩
      · exact h1 ⟨hla, hlb, hlc⟩
    obtain ⟨w, ⟨hwc, hwa⟩, hwb⟩ := common_intersection_case_three hac.symm hab hbc.symm
      h3b.1 h3b.2 (by rw [hz_eq]; abel) (by linarith) (strip_inter_cycle (strip_inter_cycle hz))
    exact ⟨w, ⟨hwa, hwb⟩, hwc⟩

/-- Common intersection for 3 pairs (`n = 3`) under squared Euclidean distance (`quadrance`),
covering both collinear and non-collinear configurations. -/
theorem common_intersection_three {a b c a' b' c' : Point}
    (hmax : IsMaxSumTriple quadrance a b c a' b' c') :
    (diametralDisk a a' ∩ diametralDisk b b' ∩ diametralDisk c c').Nonempty := by
  by_cases hdet : det2 (b - a) (c - b) ≠ 0
  · exact common_intersection_three_noncollinear hdet hmax
  · push Not at hdet
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        exact ⟨a, ⟨left_mem_diametralDisk a a', left_mem_diametralDisk a b'⟩,
          left_mem_diametralDisk a c'⟩
      · exact common_intersection_three_collinear_between hac (left_mem_segment ℝ a c) hmax
    · have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      obtain ⟨t, ht⟩ := exists_smul_eq_of_det2_eq_zero hba_ne hdet
      by_cases ht0 : 0 ≤ t
      · -- `b ∈ segment a c` with `a ≠ c`.
        have hac : a ≠ c := by
          intro h
          have h1 : c - b = -(b - a) := by rw [← h]; abel
          have h2 : (1 + t) • (b - a) = 0 := by
            calc
              (1 + t) • (b - a) = (b - a) + t • (b - a) := by rw [add_smul, one_smul]
              _ = (b - a) + (c - b) := by rw [← ht]
              _ = 0 := by rw [h1]; abel
          have h3 : (1 + t : ℝ) = 0 := by
            rcases smul_eq_zero.mp h2 with h | h
            · exact h
            · exact absurd h hba_ne
          linarith
        have hb_seg : b ∈ segment ℝ a c := by
          rw [segment_eq_image']
          refine ⟨1 / (1 + t), ⟨by positivity, by
            rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
          dsimp only
          have hca : c - a = (1 + t) • (b - a) := by
            calc
              c - a = (b - a) + (c - b) := by abel
              _ = (b - a) + t • (b - a) := by rw [ht]
              _ = (1 + t) • (b - a) := by rw [add_smul, one_smul]
          rw [hca, smul_smul, one_div_mul_cancel (by linarith), one_smul]
          abel
        exact common_intersection_three_collinear_between hac hb_seg hmax
      · push Not at ht0
        by_cases htm1 : t ≤ -1
        · -- `a ∈ segment b c` with `b ≠ c`.
          have hbc : b ≠ c := by
            intro h
            have hcb : c - b = 0 := sub_eq_zero.mpr h.symm
            rw [hcb] at ht
            rcases smul_eq_zero.mp ht.symm with h0 | h0
            · linarith
            · exact hba_ne h0
          have ha_seg : a ∈ segment ℝ b c := by
            rw [segment_eq_image']
            refine ⟨1 / (-t), ⟨div_nonneg zero_le_one (by linarith), by
              rw [div_le_one (by linarith)]; linarith⟩, ?_⟩
            dsimp only
            rw [ht, smul_smul]
            have hne : t ≠ 0 := by linarith
            have hcoeff : 1 / (-t) * t = -1 := by field_simp
            rw [hcoeff]
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
          have hmax_perm : IsMaxSumTriple quadrance b a c b' a' c' := by
            rw [isMaxSumTriple_iff] at hmax ⊢
            obtain ⟨h1, h2, h3, h4, h5⟩ := hmax
            exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
          obtain ⟨w, ⟨hwb, hwa⟩, hwc⟩ :=
            common_intersection_three_collinear_between hbc ha_seg hmax_perm
          exact ⟨w, ⟨hwa, hwb⟩, hwc⟩
        · push Not at htm1
          -- `c ∈ segment a b` with `a ≠ b`.
          have hc_seg : c ∈ segment ℝ a b := by
            rw [segment_eq_image']
            refine ⟨1 + t, ⟨by linarith, by linarith⟩, ?_⟩
            dsimp only
            calc
              a + (1 + t) • (b - a) = a + (b - a) + t • (b - a) := by
                rw [add_smul, one_smul, add_assoc]
              _ = b + (c - b) := by rw [← ht]; abel
              _ = c := by abel
          have hmax_perm : IsMaxSumTriple quadrance a c b a' c' b' := by
            rw [isMaxSumTriple_iff] at hmax ⊢
            obtain ⟨h1, h2, h3, h4, h5⟩ := hmax
            exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
          obtain ⟨w, ⟨hwa, hwc⟩, hwb⟩ :=
            common_intersection_three_collinear_between hab hc_seg hmax_perm
          exact ⟨w, ⟨hwa, hwb⟩, hwc⟩

/-! ### Theorem 3.4: Huemer et al.'s Common-Intersection Theorem -/

/-- **Theorem 3.4 (Huemer et al., indexed form)**: For any finite indexed bichromatic point sets
`r, b : ι → ℝ²` and any max-sum matching `σ : Equiv.Perm ι` with respect to squared Euclidean
distance (`quadrance`), all diametral disks `ℬ(r_i, b_{σ(i)})` have a nonempty common
intersection. -/
theorem theorem_huemer_indexed {ι : Type*} [Fintype ι] {r b : ι → Point} {σ : Equiv.Perm ι}
    (hM : IsMaxSumMatchingFin quadrance r b σ) :
    (⋂ i : ι, diametralDisk (r i) (b (σ i))).Nonempty := by
  classical
  let F : Finset (Set Point) := Finset.univ.image (fun i : ι ↦ diametralDisk (r i) (b (σ i)))
  have hF_inter : ⋂₀ (F : Set (Set Point)) = ⋂ i : ι, diametralDisk (r i) (b (σ i)) := by
    ext x
    simp [F]
  rw [← hF_inter]
  have hF_conv : ∀ X ∈ F, Convex ℝ X := by
    intro X hX
    rcases Finset.mem_image.mp hX with ⟨i, _, rfl⟩
    exact convex_diametralDisk (r i) (b (σ i))
  have hsub_le3 : ∀ G : Finset (Set Point), G ⊆ F → G.card ≤ 3 →
      (⋂₀ (G : Set (Set Point))).Nonempty := by
    intro G hGF hGcard
    have hcard_cases : G.card = 0 ∨ G.card = 1 ∨ G.card = 2 ∨ G.card = 3 := by omega
    rcases hcard_cases with h0 | h1 | h2 | h3
    · rw [Finset.card_eq_zero.mp h0]
      exact ⟨0, by simp⟩
    · obtain ⟨X, rfl⟩ := Finset.card_eq_one.mp h1
      rcases Finset.mem_image.mp (hGF (Finset.mem_singleton_self X)) with ⟨i, _, rfl⟩
      exact ⟨r i, by simp⟩
    · obtain ⟨X, Y, hXY, rfl⟩ := Finset.card_eq_two.mp h2
      have hXF : X ∈ F := hGF (Finset.mem_insert_self X {Y})
      have hYF : Y ∈ F := hGF (Finset.mem_insert_of_mem (Finset.mem_singleton_self Y))
      rcases Finset.mem_image.mp hXF with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hYF with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hXY (by rw [h])
      obtain ⟨w, hwi, hwj⟩ := common_intersection_two (hM.pair_le hij)
      exact ⟨w, by simp [hwi, hwj]⟩
    · obtain ⟨X, Y, Z, hXY, hXZ, hYZ, rfl⟩ := Finset.card_eq_three.mp h3
      have hXF : X ∈ F := hGF (Finset.mem_insert_self X {Y, Z})
      have hYF : Y ∈ F := hGF (Finset.mem_insert_of_mem (Finset.mem_insert_self Y {Z}))
      have hZF : Z ∈ F :=
        hGF (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self Z)))
      rcases Finset.mem_image.mp hXF with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hYF with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hZF with ⟨k, _, rfl⟩
      have hij : i ≠ j := fun h ↦ hXY (by rw [h])
      have hjk : j ≠ k := fun h ↦ hYZ (by rw [h])
      have hki : k ≠ i := fun h ↦ hXZ (by rw [h])
      obtain ⟨w, ⟨hwi, hwj⟩, hwk⟩ := common_intersection_three (hM.triple hij hjk hki)
      exact ⟨w, by simp [hwi, hwj, hwk]⟩
  by_cases hcard3 : 3 ≤ F.card
  · exact theorem_helly (m := 2) hcard3 hF_conv (fun G hG hGc ↦ hsub_le3 G hG (le_of_eq hGc))
  · exact hsub_le3 F Finset.Subset.rfl (by omega)

/-- **Theorem 3.4 (Huemer et al., `main.tex:388--390`)**: For any two finite planar point sets `R`
and `B` with `|R| = |B|` and any max-sum matching `M : R ≃ B` with respect to squared Euclidean
distance (`quadrance`), all diametral disks in `ℬ_M` have a nonempty common intersection. -/
theorem theorem_huemer {R B : Finset Point} {M : R ≃ B}
    (hM : IsMaxSumMatching quadrance M) :
    (⋂₀ matchingDisks M).Nonempty := by
  rw [sInter_matchingDisks_eq]
  exact theorem_huemer_indexed ((isMaxSumMatching_iff_fin quadrance M).mp hM)

/-! ### Non-degenerate witness and obtuse-angle Case 3 formalization note -/

/-- Non-degenerate intended-domain witness for `theorem_huemer`: a 4-pair max-sum matching on
four distinct non-collinear red points (vertices of a square) and four distinct blue points
(opposite vertices of the square), where `|R| = |B| = 4 > 3` exercises Helly's theorem. -/
theorem theorem_huemer_witness :
    ∃ (R B : Finset Point) (M : R ≃ B),
      R.card = 4 ∧ B.card = 4 ∧ IsMaxSumMatching quadrance M := by
  let p0 : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let p1 : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  let p2 : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 0]
  let p3 : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, -1]
  let r : Fin 4 → Point := ![p0, p1, p2, p3]
  let b : Fin 4 → Point := ![p2, p3, p0, p1]
  have hr_inj : Function.Injective r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; have h0 := congrArg (fun p : Point ↦ p 0) hij;
          norm_num [r, p0, p1, p2, p3] at h0; done)
      | (exfalso; have h1 := congrArg (fun p : Point ↦ p 1) hij;
          norm_num [r, p0, p1, p2, p3] at h1)
  have hb_inj : Function.Injective b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso; have h0 := congrArg (fun p : Point ↦ p 0) hij;
          norm_num [b, p0, p1, p2, p3] at h0; done)
      | (exfalso; have h1 := congrArg (fun p : Point ↦ p 1) hij;
          norm_num [b, p0, p1, p2, p3] at h1)
  let R : Finset Point := Finset.univ.image r
  let B : Finset Point := Finset.univ.image b
  have hR_card : R.card = 4 := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  have hB_card : B.card = 4 := by
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
  let eR : Fin 4 ≃ R :=
    Equiv.ofBijective (fun i ↦ ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ hr_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let eB : Fin 4 ≃ B :=
    Equiv.ofBijective (fun i ↦ ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ hb_inj (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩⟩
  let M : R ≃ B := eR.symm.trans eB
  refine ⟨R, B, M, hR_card, hB_card, ?_⟩
  rw [isMaxSumMatching_iff]
  intro M'
  have hq_le4 : ∀ x y : Point, x ∈ R → y ∈ B → quadrance x y ≤ 4 := by
    intro x y hx hy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have hnorm_le : ∀ p q : Point, ‖p‖ ≤ 1 → ‖q‖ ≤ 1 → quadrance p q ≤ 4 := by
      intro p q hp hq
      rw [quadrance_eq_dist_sq, dist_eq_norm]
      have htri : ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le p q
      nlinarith [norm_nonneg (p - q)]
    have h1 : ∀ k : Fin 4, ‖r k‖ ≤ 1 := by
      intro k
      fin_cases k <;>
      · rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        norm_num [r, p0, p1, p2, p3]
    have h2 : ∀ k : Fin 4, ‖b k‖ ≤ 1 := by
      intro k
      fin_cases k <;>
      · rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        norm_num [b, p0, p1, p2, p3]
    exact hnorm_le (r i) (b j) (h1 i) (h2 j)
  have hM_eq4 : ∀ p : R, quadrance p.1 (M p).1 = 4 := by
    intro p
    obtain ⟨i, rfl⟩ := eR.surjective p
    have hMp : (M (eR i)).1 = b i := by
      simp only [M, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    have hp : (eR i).1 = r i := rfl
    rw [hMp, hp, quadrance_eq_dist_sq, dist_eq_norm, EuclideanSpace.norm_sq_eq]
    fin_cases i <;>
    · simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      change _ = 4
      norm_num [r, b, p0, p1, p2, p3]
  calc
    ∑ p : R, quadrance p.1 (M' p).1 ≤ ∑ _p : R, (4 : ℝ) :=
      Finset.sum_le_sum (fun p _ ↦ hq_le4 p.1 (M' p).1 p.2 (M' p).2)
    _ = ∑ p : R, quadrance p.1 (M p).1 :=
      Finset.sum_congr rfl (fun p _ ↦ (hM_eq4 p).symm)

/-- Counterexample to the intermediate projection claim in Case 3 (`main.tex:337`): for the
obtuse triangle `a = (1, 0)`, `b = (-1, 1)`, `c = (0, 0)` matched to `a' = (1, -3)`,
`b' = (4, -1)`, `c' = (3, -2)`, the matching is max-sum under `quadrance`, the point
`z = (2, -3)` lies in `S(a, b) ∩ S(b, c) ∩ S(c, a)` outside all three wedges with `c ∈ Δabz`, yet
`projOntoLine a c z ∉ τ(ac) \ ac` and indeed `c ∉ ℬ(aa')` (while `a ∈ ℬ(aa') ∩ ℬ(bb') ∩ ℬ(cc')`).
-/
theorem case3_obtuse_counterexample :
    ∃ a b c a' b' c' z : Point,
      IsMaxSumTriple quadrance a b c a' b' c' ∧
      z ∈ strip quadrance a b a' b' ∩ strip quadrance b c b' c' ∩ strip quadrance c a c' a' ∧
      c ∈ triangle a b z ∧
      z ∉ wedge a b c ∧ z ∉ wedge b c a ∧ z ∉ wedge c a b ∧
      projOntoLine a c z ∉ ray a c \ segment ℝ a c ∧
      c ∉ diametralDisk a a' ∧
      a ∈ diametralDisk a a' ∩ diametralDisk b b' ∩ diametralDisk c c' := by
  let a : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let b : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-1, 1]
  let c : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 0]
  let a' : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, -3]
  let b' : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![4, -1]
  let c' : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, -2]
  let z : Point := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![2, -3]
  have hinner : ∀ (p q : Point), inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
    intro p q
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two]
    ring
  have hz_strip :
      z ∈ strip quadrance a b a' b' ∩ strip quadrance b c b' c' ∩ strip quadrance c a c' a' := by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    · rw [mem_strip_quadrance_iff, hinner, hinner, hinner]
      simp only [PiLp.sub_apply]
      norm_num [a, b, c, a', b', c', z]
  have hab_s := (mem_strip_iff_inter quadrance a b a' b' z).mp hz_strip.1.1
  have hbc_s := (mem_strip_iff_inter quadrance b c b' c' z).mp hz_strip.1.2
  have hca_s := (mem_strip_iff_inter quadrance c a c' a' z).mp hz_strip.2
  have hmax : IsMaxSumTriple quadrance a b c a' b' c' :=
    lemma_one quadrance a b c a' b' c'
      ⟨z, ⟨hab_s.1, hbc_s.1⟩, hca_s.1⟩
      ⟨z, ⟨hab_s.2, hbc_s.2⟩, hca_s.2⟩
      ⟨z, hab_s⟩ ⟨z, hbc_s⟩ ⟨z, hca_s⟩
  refine ⟨a, b, c, a', b', c', z, hmax, hz_strip, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_triangle_iff]
    refine ⟨1 / 5, 3 / 5, 1 / 5, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i
    · change (0 : ℝ) = 1 / 5 * 1 + 3 / 5 * (-1) + 1 / 5 * 2; norm_num
    · change (0 : ℝ) = 1 / 5 * 0 + 3 / 5 * 1 + 1 / 5 * (-3); norm_num
  · rw [mem_wedge_iff]
    rintro ⟨s, t, hs, _, h⟩
    have h1 := congrArg (fun p : Point ↦ p 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1
    change (-3 : ℝ) = 0 + s * (1 - 0) + t * (0 - 0) at h1
    linarith [hs, h1]
  · rw [mem_wedge_iff]
    rintro ⟨s, t, _, ht, h⟩
    have h0 := congrArg (fun p : Point ↦ p 0) h
    have h1 := congrArg (fun p : Point ↦ p 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
    change (2 : ℝ) = -1 + s * (0 - -1) + t * (1 - -1) at h0
    change (-3 : ℝ) = 1 + s * (0 - 1) + t * (0 - 1) at h1
    linarith [ht, h0, h1]
  · rw [mem_wedge_iff]
    rintro ⟨s, t, _, ht, h⟩
    have h1 := congrArg (fun p : Point ↦ p 1) h
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h1
    change (-3 : ℝ) = 0 + s * (0 - 0) + t * (1 - 0) at h1
    linarith [ht, h1]
  · have hac : a ≠ c := by
      intro h; have h0 := congrArg (fun p : Point ↦ p 0) h; norm_num [a, c] at h0
    rw [projOntoLine_eq_add_smul hac z, add_smul_mem_ray_diff_segment_iff hac, not_lt]
    have hnum : inner ℝ (z - a) (c - a) = -1 := by
      rw [hinner]; simp only [PiLp.sub_apply]; norm_num [a, c, z]
    have hden : ‖c - a‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      norm_num [a, c]
    rw [hnum, hden]
    norm_num
  · rw [mem_diametralDisk_iff_inner_nonpos, hinner, not_le]
    simp only [PiLp.sub_apply]
    norm_num [a, c, a']
  · refine ⟨⟨left_mem_diametralDisk a a', ?_⟩, ?_⟩
    · rw [mem_diametralDisk_iff_inner_nonpos, hinner]
      simp only [PiLp.sub_apply]; norm_num [a, b, b']
    · rw [mem_diametralDisk_iff_inner_nonpos, hinner]
      simp only [PiLp.sub_apply]; norm_num [a, c, c']

end Papers.arxiv_2403_08977
