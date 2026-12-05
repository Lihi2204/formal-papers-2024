module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07112.HypercubeArrangement

import Papers.arxiv_2408_07112.HypercubeHalfInt

/-!
# Explicit Dimension-Four Skew-Line Arrangement

Explicit $8$-direction skew-line arrangement in $\mathbb{R}^4$ attaining pairwise minimal
skew-line distance $\sqrt{5} / 6$, proved under standard Lean axioms:

* Definition of `hypercubeAnchorFour` for the $2^3 = 8$ hypercube directions in $\mathbb{R}^4$.
* Proof that every distinct pair of direction families has minimal skew-line distance at least
  $\sqrt{5} / 6$ (with exact squared-distance spectrum $\{5/36, 1/6, 2/9\}$), attained at
  $\sqrt{5} / 6$.

## Main declarations

* `Papers.arxiv_2408_07112.hypercubeAnchorFour`,
  `Papers.arxiv_2408_07112.hypercubeAnchorFour_le_minDist`,
  `Papers.arxiv_2408_07112.exists_hypercubeAnchorFour_minDist_eq`,
  `Papers.arxiv_2408_07112.hypercubeAnchorFour_max_min_dist`.

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`, Section 5,
  *Another possible generalization*).
-/

public section

namespace Papers.arxiv_2408_07112

open Finset Module Submodule
open scoped EuclideanSpace RealInnerProductSpace

section DimensionFour

/-- Explicit anchor assignment `u^{(i)} ∈ ℝ^4` (`i : Fin (2 ^ 3)`) attaining minimal skew-line
distance `√5 / 6` in dimension `4`. -/
noncomputable def hypercubeAnchorFour (i : Fin (2 ^ 3)) : EuclideanSpace ℝ (Fin 4) :=
  let v := hypercubeDirection 4 i
  WithLp.toLp 2 ![v 1 / 4 - v 0 / 6, -(v 1 * (3 * v 2 + 1)) / 12, v 0 / 4, 0]

/-- Definitional unfolding of `hypercubeAnchorFour`. -/
theorem hypercubeAnchorFour_def (i : Fin (2 ^ 3)) :
    hypercubeAnchorFour i =
      let v := hypercubeDirection 4 i
      WithLp.toLp 2 ![v 1 / 4 - v 0 / 6, -(v 1 * (3 * v 2 + 1)) / 12, v 0 / 4, 0] := by rfl

/-- Coordinate `0` of `hypercubeAnchorFour i`. -/
@[simp, grind =]
theorem hypercubeAnchorFour_apply_zero (i : Fin (2 ^ 3)) :
    hypercubeAnchorFour i 0 =
      hypercubeDirection 4 i 1 / 4 - hypercubeDirection 4 i 0 / 6 := by rfl

/-- Coordinate `1` of `hypercubeAnchorFour i`. -/
@[simp, grind =]
theorem hypercubeAnchorFour_apply_one (i : Fin (2 ^ 3)) :
    hypercubeAnchorFour i 1 =
      -(hypercubeDirection 4 i 1 * (3 * hypercubeDirection 4 i 2 + 1)) / 12 := by rfl

/-- Coordinate `2` of `hypercubeAnchorFour i`. -/
@[simp, grind =]
theorem hypercubeAnchorFour_apply_two (i : Fin (2 ^ 3)) :
    hypercubeAnchorFour i 2 = hypercubeDirection 4 i 0 / 4 := by rfl

/-- Coordinate `3` of `hypercubeAnchorFour i`. -/
@[simp, grind =]
theorem hypercubeAnchorFour_apply_three (i : Fin (2 ^ 3)) :
    hypercubeAnchorFour i 3 = 0 := by rfl

private theorem permutohedralLatticeDist_one_meanCenterProj_eq
    (w : EuclideanSpace ℝ (Fin 2)) (k : ℤ) (hk : |w 0 - w 1 - (k : ℝ)| ≤ 1 / 2) :
    Euclidean.permutohedralLatticeDist 1 (Euclidean.meanCenterProj 1 w) ^ 2 =
      (w 0 - w 1 - (k : ℝ)) ^ 2 / 2 := by
  let x : Euclidean.zeroSumHyperplane 1 := Euclidean.meanCenterProj 1 w
  let y₀ : Euclidean.zeroSumHyperplane 1 :=
    Euclidean.meanCenterProj 1 (WithLp.toLp 2 fun r : Fin 2 ↦ ((![k, 0] r : ℤ) : ℝ))
  have hy₀_mem : y₀ ∈ Euclidean.permutohedralLattice 1 :=
    Euclidean.meanCenterProj_intCast_mem_permutohedralLattice 1 ![k, 0]
  have hxy₀ : ‖x - y₀‖ ^ 2 = (w 0 - w 1 - (k : ℝ)) ^ 2 / 2 := by
    change ‖((x - y₀ : Euclidean.zeroSumHyperplane 1) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : ((x - y₀ : Euclidean.zeroSumHyperplane 1) : EuclideanSpace ℝ (Fin 2)) 0 =
        (w 0 - w 1 - (k : ℝ)) / 2 := by
      simp only [x, y₀, Submodule.coe_sub, PiLp.sub_apply, Euclidean.coe_meanCenterProj_apply]
      simp [Int.cast_zero]; ring
    have h1 : ((x - y₀ : Euclidean.zeroSumHyperplane 1) : EuclideanSpace ℝ (Fin 2)) 1 =
        -(w 0 - w 1 - (k : ℝ)) / 2 := by
      simp only [x, y₀, Submodule.coe_sub, PiLp.sub_apply, Euclidean.coe_meanCenterProj_apply]
      simp [Int.cast_zero]; ring
    rw [h0, h1]; ring
  have hle : Euclidean.permutohedralLatticeDist 1 x ^ 2 ≤ (w 0 - w 1 - (k : ℝ)) ^ 2 / 2 := by
    rw [← hxy₀]
    exact (sq_le_sq₀ (Euclidean.permutohedralLatticeDist_nonneg 1 x) (norm_nonneg _)).2
      (Euclidean.permutohedralLatticeDist_le_norm_sub 1 x ⟨y₀, hy₀_mem⟩)
  obtain ⟨y, hy⟩ := Euclidean.exists_mem_permutohedralLattice_norm_sub_eq 1 x
  obtain ⟨m, hm⟩ := Euclidean.exists_mem_permutohedralLattice_coords_eq y.2
  let m' : ℤ := m 0 - m 1
  have hxy : ‖x - (y : Euclidean.zeroSumHyperplane 1)‖ ^ 2 = (w 0 - w 1 - (m' : ℝ)) ^ 2 / 2 := by
    change ‖((x - (y : Euclidean.zeroSumHyperplane 1) : Euclidean.zeroSumHyperplane 1) :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = _
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : ((x - (y : Euclidean.zeroSumHyperplane 1) : Euclidean.zeroSumHyperplane 1) :
        EuclideanSpace ℝ (Fin 2)) 0 = (w 0 - w 1 - (m' : ℝ)) / 2 := by
      simp only [x, Submodule.coe_sub, PiLp.sub_apply, Euclidean.coe_meanCenterProj_apply,
        hm 0, m', Int.cast_sub, Fin.sum_univ_succ]; norm_num; ring
    have h1 : ((x - (y : Euclidean.zeroSumHyperplane 1) : Euclidean.zeroSumHyperplane 1) :
        EuclideanSpace ℝ (Fin 2)) 1 = -(w 0 - w 1 - (m' : ℝ)) / 2 := by
      simp only [x, Submodule.coe_sub, PiLp.sub_apply, Euclidean.coe_meanCenterProj_apply,
        hm 1, m', Int.cast_sub, Fin.sum_univ_succ]; norm_num; ring
    rw [h0, h1]; ring
  have habs : |w 0 - w 1 - (k : ℝ)| ≤ |w 0 - w 1 - (m' : ℝ)| := by
    rcases eq_or_ne m' k with rfl | hne
    · exact le_rfl
    · have h1 : (1 : ℝ) ≤ |(m' : ℝ) - (k : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      have htri : |(m' : ℝ) - (k : ℝ)| ≤ |w 0 - w 1 - (k : ℝ)| + |w 0 - w 1 - (m' : ℝ)| := by
        have hsub : (m' : ℝ) - (k : ℝ) =
            (w 0 - w 1 - (k : ℝ)) - (w 0 - w 1 - (m' : ℝ)) := by ring
        rw [hsub]; exact abs_sub _ _
      linarith
  have hge : (w 0 - w 1 - (k : ℝ)) ^ 2 / 2 ≤ Euclidean.permutohedralLatticeDist 1 x ^ 2 := by
    rw [← hy, hxy]; have hsq := sq_le_sq.2 habs; linarith
  exact le_antisymm hle hge

private theorem orderEmb_pair {a b : Fin 4} (hab : a < b)
    (hc : ({a, b} : Finset (Fin 4)).card = 2) :
    ({a, b} : Finset (Fin 4)).orderEmbOfFin hc 0 = a ∧
      ({a, b} : Finset (Fin 4)).orderEmbOfFin hc 1 = b := by
  have h0 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 4)) hc 0
  have h1 := Finset.orderEmbOfFin_mem ({a, b} : Finset (Fin 4)) hc 1
  have h01 :=
    (({a, b} : Finset (Fin 4)).orderEmbOfFin hc).strictMono (by decide : (0 : Fin 2) < 1)
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0 h1 ⊢
  rw [Fin.lt_def] at hab h01; omega

private theorem orderEmb_triple {a b c : Fin 4} (hab : a < b) (hbc : b < c)
    (hc : ({a, b, c} : Finset (Fin 4)).card = 3) :
    ({a, b, c} : Finset (Fin 4)).orderEmbOfFin hc 0 = a ∧
      ({a, b, c} : Finset (Fin 4)).orderEmbOfFin hc 1 = b ∧
      ({a, b, c} : Finset (Fin 4)).orderEmbOfFin hc 2 = c := by
  have h0 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin 4)) hc 0
  have h1 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin 4)) hc 1
  have h2 := Finset.orderEmbOfFin_mem ({a, b, c} : Finset (Fin 4)) hc 2
  have h01 :=
    (({a, b, c} : Finset (Fin 4)).orderEmbOfFin hc).strictMono (by decide : (0 : Fin 3) < 1)
  have h12 :=
    (({a, b, c} : Finset (Fin 4)).orderEmbOfFin hc).strictMono (by decide : (1 : Fin 3) < 2)
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h0 h1 h2 ⊢
  rw [Fin.lt_def] at hab hbc h01 h12; omega

private theorem sign_cases_four (i : Fin (2 ^ 3)) (r : Fin 4) :
    hypercubeDirection 4 i r = 1 ∨ hypercubeDirection 4 i r = -1 := by
  rw [hypercubeDirection_apply]; split_ifs <;> simp

private theorem dist_sq_four_halfInt_three (w : EuclideanSpace ℝ (Fin 3)) (r₀ : Fin 3)
    (hw : ∀ r : Fin 3, ∃ q : ℤ, w r = (q : ℝ) + if r = r₀ then (1 / 2 : ℝ) else 0) :
    Euclidean.permutohedralLatticeDist 2 (Euclidean.meanCenterProj 2 w) ^ 2 = 1 / 6 := by
  have h := permutohedralLatticeDist_meanCenterProj_bool_sq 2 w (fun r ↦ decide (r = r₀))
    (fun r ↦ by simpa using hw r)
  have hcard : (Finset.univ.filter fun r : Fin 3 ↦ decide (r = r₀) = true).card = 1 := by
    fin_cases r₀ <;> decide
  rw [hcard] at h; norm_num at h; exact h

private theorem dist_sq_four_halfInt_two (w : EuclideanSpace ℝ (Fin 2))
    (hw : ∀ r : Fin 2, ∃ q : ℤ, w r = (q : ℝ) + if r = 0 then (1 / 2 : ℝ) else 0) :
    Euclidean.permutohedralLatticeDist 1 (Euclidean.meanCenterProj 1 w) ^ 2 = 1 / 8 := by
  have h := permutohedralLatticeDist_meanCenterProj_bool_sq 1 w (fun r ↦ decide (r = 0))
    (fun r ↦ by simpa using hw r)
  have hcard : (Finset.univ.filter fun r : Fin 2 ↦ decide (r = 0) = true).card = 1 := by decide
  rw [hcard] at h; norm_num at h; exact h

private theorem dist_sq_four_two_diff (w : EuclideanSpace ℝ (Fin 2))
    (hw : ∃ k : ℤ, |w 0 - w 1 - (k : ℝ)| = 1 / 6) :
    Euclidean.permutohedralLatticeDist 1 (Euclidean.meanCenterProj 1 w) ^ 2 = 1 / 72 := by
  obtain ⟨k, hk⟩ := hw
  rw [permutohedralLatticeDist_one_meanCenterProj_eq w k (by rw [hk]; norm_num),
    show (w 0 - w 1 - (k : ℝ)) ^ 2 / 2 = |w 0 - w 1 - (k : ℝ)| ^ 2 / 2 by rw [sq_abs], hk]
  norm_num

private theorem dist_sq_four_zero_dim (w : EuclideanSpace ℝ (Fin 1)) :
    Euclidean.permutohedralLatticeDist 0 (Euclidean.meanCenterProj 0 w) ^ 2 = 0 := by
  have h0 : Euclidean.meanCenterProj 0 w = 0 := by
    ext r; rw [Fin.eq_zero r, Euclidean.coe_meanCenterProj_apply]; simp
  have hle := Euclidean.permutohedralLatticeDist_le_norm_sub 0 (Euclidean.meanCenterProj 0 w)
    ⟨0, (Euclidean.permutohedralLattice 0).zero_mem⟩
  rw [h0, sub_zero, norm_zero] at hle
  have heq : Euclidean.permutohedralLatticeDist 0 (Euclidean.meanCenterProj 0 w) = 0 :=
    le_antisymm (h0 ▸ hle) (Euclidean.permutohedralLatticeDist_nonneg 0 _)
  rw [heq]; norm_num

private theorem not_iff_not_bool_eq_true {P : Prop} {b : Bool} (h : P ↔ b = true) :
    ¬ P ↔ (!b) = true := by cases b <;> simp [h]

private theorem hypercubeSameIndices_four_eq (i j : Fin (2 ^ 3)) (b0 b1 b2 : Bool)
    (h0 : hypercubeDirection 4 i 0 = hypercubeDirection 4 j 0 ↔ b0 = true)
    (h1 : hypercubeDirection 4 i 1 = hypercubeDirection 4 j 1 ↔ b1 = true)
    (h2 : hypercubeDirection 4 i 2 = hypercubeDirection 4 j 2 ↔ b2 = true) :
    hypercubeSameIndices 4 i j =
      Finset.univ.filter (fun k : Fin 4 ↦ ![b0, b1, b2, true] k = true) := by
  ext k; simp only [mem_hypercubeSameIndices_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · simp [hypercubeDirection_apply]

private theorem hypercubeDiffIndices_four_eq (i j : Fin (2 ^ 3)) (b0 b1 b2 : Bool)
    (h0 : hypercubeDirection 4 i 0 = hypercubeDirection 4 j 0 ↔ b0 = true)
    (h1 : hypercubeDirection 4 i 1 = hypercubeDirection 4 j 1 ↔ b1 = true)
    (h2 : hypercubeDirection 4 i 2 = hypercubeDirection 4 j 2 ↔ b2 = true) :
    hypercubeDiffIndices 4 i j =
      Finset.univ.filter (fun k : Fin 4 ↦ !(![b0, b1, b2, true] k) = true) := by
  ext k; simp only [mem_hypercubeDiffIndices_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases k
  · exact not_iff_not_bool_eq_true h0
  · exact not_iff_not_bool_eq_true h1
  · exact not_iff_not_bool_eq_true h2
  · simp [hypercubeDirection_apply]

private theorem dist_sq_four_case_three {i j : Fin (2 ^ 3)}
    (h0 : hypercubeDirection 4 i 0 ≠ hypercubeDirection 4 j 0)
    (h1 : hypercubeDirection 4 i 1 ≠ hypercubeDirection 4 j 1)
    (h2 : hypercubeDirection 4 i 2 ≠ hypercubeDirection 4 j 2)
    (hc₂ : ({0, 1, 2} : Finset (Fin 4)).card = 3) :
    Euclidean.permutohedralLatticeDist 2
        (Euclidean.meanCenterProj 2
          (WithLp.toLp 2 fun r : Fin 3 ↦
            let k := ({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hc₂ r
            hypercubeDirection 4 i k *
              (hypercubeAnchorFour i k - hypercubeAnchorFour j k))) ^ 2 = 2 / 9 := by
  let w : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun r : Fin 3 ↦
      let k := ({0, 1, 2} : Finset (Fin 4)).orderEmbOfFin hc₂ r
      hypercubeDirection 4 i k * (hypercubeAnchorFour i k - hypercubeAnchorFour j k)
  obtain ⟨he0, he1, he2⟩ :=
    orderEmb_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) hc₂
  have hopp : ∀ r : Fin 4,
      hypercubeDirection 4 i r ≠ hypercubeDirection 4 j r →
      hypercubeDirection 4 j r = -hypercubeDirection 4 i r := fun r hr ↦ by
    rcases sign_cases_four i r with hi | hi <;> rcases sign_cases_four j r with hj | hj <;>
      first | exact absurd (hi.trans hj.symm) hr | linarith
  have hj0 := hopp 0 h0
  have hj1 := hopp 1 h1
  have hj2 := hopp 2 h2
  set a : ℝ := hypercubeDirection 4 i 0 * hypercubeDirection 4 i 1
  set b : ℝ := hypercubeDirection 4 i 0 * hypercubeDirection 4 i 2
  have ha : a = 1 ∨ a = -1 := by
    rcases sign_cases_four i 0 with h | h <;> rcases sign_cases_four i 1 with g | g <;>
      · dsimp [a]; rw [h, g]; norm_num
  have hb : b = 1 ∨ b = -1 := by
    rcases sign_cases_four i 0 with h | h <;> rcases sign_cases_four i 2 with g | g <;>
      · dsimp [b]; rw [h, g]; norm_num
  have hw0 : w 0 = a / 2 - 1 / 3 := by
    have hs0 := hypercubeDirection_mul_self 4 i 0
    dsimp [w]; rw [he0, hypercubeAnchorFour_apply_zero, hypercubeAnchorFour_apply_zero, hj0, hj1]
    linear_combination (-(1 : ℝ) / 3) * hs0
  have hw1 : w 1 = -1 / 6 := by
    have hs1 := hypercubeDirection_mul_self 4 i 1
    dsimp [w]; rw [he1, hypercubeAnchorFour_apply_one, hypercubeAnchorFour_apply_one, hj1, hj2]
    linear_combination (-(1 : ℝ) / 6) * hs1
  have hw2 : w 2 = b / 2 := by
    dsimp [w]; rw [he2, hypercubeAnchorFour_apply_two, hypercubeAnchorFour_apply_two, hj0]; ring
  have hsum : (∑ s : Fin 3, w s) = a / 2 - 1 / 2 + b / 2 := by
    rw [Fin.sum_univ_three, hw0, hw1, hw2]; ring
  have hperm : ∃ k : Fin 3 → Fin (Fintype.card (Fin 3)), Function.Injective k ∧
      (∃ m₀ : ℤ, (a / 2 - 1 / 3) - (a / 2 - 1 / 2 + b / 2) / 3 = m₀ + (k 0 : ℝ) / 3) ∧
      (∃ m₁ : ℤ, -1 / 6 - (a / 2 - 1 / 2 + b / 2) / 3 = m₁ + (k 1 : ℝ) / 3) ∧
      (∃ m₂ : ℤ, b / 2 - (a / 2 - 1 / 2 + b / 2) / 3 = m₂ + (k 2 : ℝ) / 3) := by
    rcases ha with ha1 | ha1 <;> rcases hb with hb1 | hb1 <;> rw [ha1, hb1]
    · exact ⟨![0, 2, 1], by decide, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩⟩
    · exact ⟨![1, 0, 2], by decide, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨-1, by norm_num⟩⟩
    · exact ⟨![1, 0, 2], by decide, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
    · exact ⟨![2, 1, 0], by decide, ⟨-1, by norm_num⟩, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩
  obtain ⟨k, hk_inj, hm0, hm1, hm2⟩ := hperm
  have hunif : Euclidean.IsUniformModOne
      (Euclidean.meanCenterProj 2 w : EuclideanSpace ℝ (Fin 3)) := by
    rw [Euclidean.isUniformModOne_iff]
    refine ⟨0,
      Equiv.ofBijective k ((Fintype.bijective_iff_injective_and_card k).2 ⟨hk_inj, by simp⟩),
      fun r ↦ ?_⟩
    have hcoe : (Euclidean.meanCenterProj 2 w : EuclideanSpace ℝ (Fin 3)) r =
        w r - (∑ s : Fin 3, w s) / 3 := by
      rw [Euclidean.coe_meanCenterProj_apply]; norm_num
    rw [hcoe, hsum]
    fin_cases r
    · obtain ⟨m₀, h⟩ := hm0; refine ⟨m₀, ?_⟩
      change w 0 - (a / 2 - 1 / 2 + b / 2) / 3 -
        (0 + ↑((Equiv.ofBijective k _ 0 : Fin (Fintype.card (Fin 3))) : ℕ) /
          ↑(Fintype.card (Fin 3))) = m₀
      rw [hw0, h]; simp
    · obtain ⟨m₁, h⟩ := hm1; refine ⟨m₁, ?_⟩
      change w 1 - (a / 2 - 1 / 2 + b / 2) / 3 -
        (0 + ↑((Equiv.ofBijective k _ 1 : Fin (Fintype.card (Fin 3))) : ℕ) /
          ↑(Fintype.card (Fin 3))) = m₁
      rw [hw1, h]; simp
    · obtain ⟨m₂, h⟩ := hm2; refine ⟨m₂, ?_⟩
      change w 2 - (a / 2 - 1 / 2 + b / 2) / 3 -
        (0 + ↑((Equiv.ofBijective k _ 2 : Fin (Fintype.card (Fin 3))) : ℕ) /
          ↑(Fintype.card (Fin 3))) = m₂
      rw [hw2, h]; simp
  have hsq := (Euclidean.permutohedralLatticeDist_sq_eq_iff 2
    (Euclidean.meanCenterProj 2 w)).2 hunif
  norm_num at hsq; exact hsq

private theorem halfInt_of_sign_diff {s a b : ℝ} (hs : s = 1 ∨ s = -1)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hab : a ≠ b) :
    ∃ q : ℤ, s * ((a - b) / 4) = (q : ℝ) + 1 / 2 := by
  rcases hs with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first
      | exact absurd rfl hab
      | (refine ⟨(0 : ℤ), ?_⟩; norm_num; done)
      | (refine ⟨(-1 : ℤ), ?_⟩; norm_num)

private theorem anchorFour_coord1_diff {i j : Fin (2 ^ 3)}
    (h1 : hypercubeDirection 4 i 1 = hypercubeDirection 4 j 1)
    (h2 : hypercubeDirection 4 i 2 ≠ hypercubeDirection 4 j 2) :
    ∃ q : ℤ, hypercubeDirection 4 i 1 * (hypercubeAnchorFour i 1 - hypercubeAnchorFour j 1) =
      (q : ℝ) + 1 / 2 := by
  rw [h1, hypercubeAnchorFour_apply_one, hypercubeAnchorFour_apply_one, h1]
  have hrew : hypercubeDirection 4 j 1 *
      (-(hypercubeDirection 4 j 1 * (3 * hypercubeDirection 4 i 2 + 1)) / 12 -
        -(hypercubeDirection 4 j 1 * (3 * hypercubeDirection 4 j 2 + 1)) / 12) =
      (-1) * ((hypercubeDirection 4 i 2 - hypercubeDirection 4 j 2) / 4) := by
    have hsq1 := hypercubeDirection_mul_self 4 j 1
    linear_combination -((hypercubeDirection 4 i 2 - hypercubeDirection 4 j 2) / 4) * hsq1
  rw [hrew]
  exact halfInt_of_sign_diff (Or.inr rfl) (sign_cases_four i 2) (sign_cases_four j 2) h2

private theorem anchorFour_coord0_diff {i j : Fin (2 ^ 3)}
    (h0 : hypercubeDirection 4 i 0 = hypercubeDirection 4 j 0)
    (h1 : hypercubeDirection 4 i 1 ≠ hypercubeDirection 4 j 1) :
    ∃ q : ℤ, hypercubeDirection 4 i 0 * (hypercubeAnchorFour i 0 - hypercubeAnchorFour j 0) =
      (q : ℝ) + 1 / 2 := by
  rw [h0, hypercubeAnchorFour_apply_zero, hypercubeAnchorFour_apply_zero, h0]
  have hrew : hypercubeDirection 4 j 0 *
      (hypercubeDirection 4 i 1 / 4 - hypercubeDirection 4 j 0 / 6 -
        (hypercubeDirection 4 j 1 / 4 - hypercubeDirection 4 j 0 / 6)) =
      hypercubeDirection 4 j 0 * ((hypercubeDirection 4 i 1 - hypercubeDirection 4 j 1) / 4) := by
    ring
  rw [hrew]
  exact halfInt_of_sign_diff (sign_cases_four j 0) (sign_cases_four i 1) (sign_cases_four j 1) h1

private theorem four_one_diff_sq {i j : Fin (2 ^ 3)} (hij : i ≠ j)
    (b0 b1 b2 : Bool) (S₁ S₂ : Finset (Fin 4))
    (hb0 : hypercubeDirection 4 i 0 = hypercubeDirection 4 j 0 ↔ b0 = true)
    (hb1 : hypercubeDirection 4 i 1 = hypercubeDirection 4 j 1 ↔ b1 = true)
    (hb2 : hypercubeDirection 4 i 2 = hypercubeDirection 4 j 2 ↔ b2 = true)
    (hS₁ : Finset.univ.filter (fun k : Fin 4 ↦ ![b0, b1, b2, true] k = true) = S₁)
    (hS₂ : Finset.univ.filter (fun k : Fin 4 ↦ !(![b0, b1, b2, true] k) = true) = S₂)
    (hc₁ : S₁.card = 3) (hc₂ : S₂.card = 1) (r₀ : Fin 3)
    (hhalf : ∀ r : Fin 3, ∃ q : ℤ,
      hypercubeDirection 4 i (S₁.orderEmbOfFin hc₁ r) *
        (hypercubeAnchorFour i (S₁.orderEmbOfFin hc₁ r) -
          hypercubeAnchorFour j (S₁.orderEmbOfFin hc₁ r)) =
        (q : ℝ) + if r = r₀ then (1 / 2 : ℝ) else 0) :
    hypercubePairMinDist 4 hypercubeAnchorFour i j hij ^ 2 = 1 / 6 := by
  have h1 := (hypercubeSameIndices_four_eq i j b0 b1 b2 hb0 hb1 hb2).trans hS₁
  have h2 := (hypercubeDiffIndices_four_eq i j b0 b1 b2 hb0 hb1 hb2).trans hS₂
  rw [hypercubePairMinDist_sq_eq_of_eq hypercubeAnchorFour hij S₁ S₂ 2 0 h1 h2 hc₁ hc₂,
    dist_sq_four_halfInt_three _ r₀ hhalf, dist_sq_four_zero_dim, add_zero]

private theorem four_two_diff_sq {i j : Fin (2 ^ 3)} (hij : i ≠ j)
    (b0 b1 b2 : Bool) (S₁ S₂ : Finset (Fin 4))
    (hb0 : hypercubeDirection 4 i 0 = hypercubeDirection 4 j 0 ↔ b0 = true)
    (hb1 : hypercubeDirection 4 i 1 = hypercubeDirection 4 j 1 ↔ b1 = true)
    (hb2 : hypercubeDirection 4 i 2 = hypercubeDirection 4 j 2 ↔ b2 = true)
    (hS₁ : Finset.univ.filter (fun k : Fin 4 ↦ ![b0, b1, b2, true] k = true) = S₁)
    (hS₂ : Finset.univ.filter (fun k : Fin 4 ↦ !(![b0, b1, b2, true] k) = true) = S₂)
    (hc₁ : S₁.card = 2) (hc₂ : S₂.card = 2)
    (hhalf : ∀ r : Fin 2, ∃ q : ℤ,
      hypercubeDirection 4 i (S₁.orderEmbOfFin hc₁ r) *
        (hypercubeAnchorFour i (S₁.orderEmbOfFin hc₁ r) -
          hypercubeAnchorFour j (S₁.orderEmbOfFin hc₁ r)) =
        (q : ℝ) + if r = 0 then (1 / 2 : ℝ) else 0)
    (hdiff : ∃ k : ℤ, |(let k₀ := S₂.orderEmbOfFin hc₂ 0; let k₁ := S₂.orderEmbOfFin hc₂ 1
      hypercubeDirection 4 i k₀ * (hypercubeAnchorFour i k₀ - hypercubeAnchorFour j k₀) -
        hypercubeDirection 4 i k₁ * (hypercubeAnchorFour i k₁ - hypercubeAnchorFour j k₁)) -
      (k : ℝ)| = 1 / 6) :
    hypercubePairMinDist 4 hypercubeAnchorFour i j hij ^ 2 = 5 / 36 := by
  have h1 := (hypercubeSameIndices_four_eq i j b0 b1 b2 hb0 hb1 hb2).trans hS₁
  have h2 := (hypercubeDiffIndices_four_eq i j b0 b1 b2 hb0 hb1 hb2).trans hS₂
  rw [hypercubePairMinDist_sq_eq_of_eq hypercubeAnchorFour hij S₁ S₂ 1 1 h1 h2 hc₁ hc₂,
    dist_sq_four_halfInt_two _ hhalf, dist_sq_four_two_diff _ hdiff]
  norm_num

private theorem four_case_01_diff {i j : Fin (2 ^ 3)} (hij : i ≠ j)
    (h0 : hypercubeDirection 4 i 0 ≠ hypercubeDirection 4 j 0)
    (h1 : hypercubeDirection 4 i 1 ≠ hypercubeDirection 4 j 1)
    (h2 : hypercubeDirection 4 i 2 = hypercubeDirection 4 j 2) :
    hypercubePairMinDist 4 hypercubeAnchorFour i j hij ^ 2 = 5 / 36 := by
  have hc₁ : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  have hc₂ : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  obtain ⟨he10, he11⟩ := orderEmb_pair (by decide : (2 : Fin 4) < 3) hc₁
  obtain ⟨he20, he21⟩ := orderEmb_pair (by decide : (0 : Fin 4) < 1) hc₂
  refine four_two_diff_sq hij false false true {2, 3} {0, 1}
    (iff_of_false h0 Bool.false_ne_true) (iff_of_false h1 Bool.false_ne_true) (iff_of_true h2 rfl)
    (by decide) (by decide) hc₁ hc₂ (fun r ↦ ?_) ?_
  · fin_cases r
    · change ∃ q : ℤ, hypercubeDirection 4 i (({2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) *
          (hypercubeAnchorFour i (({2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) -
            hypercubeAnchorFour j (({2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0)) =
        (q : ℝ) + if (0 : Fin 2) = 0 then (1 / 2 : ℝ) else 0
      rw [he10]; simp only [↓reduceIte, hypercubeAnchorFour_apply_two, ← sub_div]
      exact halfInt_of_sign_diff (sign_cases_four i 2) (sign_cases_four i 0)
        (sign_cases_four j 0) h0
    · exact ⟨0, by simp [he11]⟩
  · dsimp only
    simp only [he20, he21, hypercubeAnchorFour_apply_zero, hypercubeAnchorFour_apply_one, h2]
    rcases sign_cases_four i 0 with hi0 | hi0 <;> rcases sign_cases_four j 0 with hj0 | hj0 <;>
      rcases sign_cases_four i 1 with hi1 | hi1 <;> rcases sign_cases_four j 1 with hj1 | hj1 <;>
      rcases sign_cases_four j 2 with hj2 | hj2 <;>
      first
        | exact absurd (hi0.trans hj0.symm) h0
        | exact absurd (hi1.trans hj1.symm) h1
        | (rw [hi0, hj0, hi1, hj1, hj2]
           first
             | (refine ⟨(0 : ℤ), ?_⟩; norm_num; done)
             | (refine ⟨(-1 : ℤ), ?_⟩; norm_num; done)
             | (refine ⟨(1 : ℤ), ?_⟩; norm_num))

private theorem hypercubeAnchorFour_pair_cases (i j : Fin (2 ^ 3)) (hij : i ≠ j) :
    hypercubePairMinDist 4 hypercubeAnchorFour i j hij ^ 2 = 5 / 36 ∨
      hypercubePairMinDist 4 hypercubeAnchorFour i j hij ^ 2 = 1 / 6 ∨
      hypercubePairMinDist 4 hypercubeAnchorFour i j hij ^ 2 = 2 / 9 := by
  by_cases h0 : hypercubeDirection 4 i 0 = hypercubeDirection 4 j 0 <;>
    by_cases h1 : hypercubeDirection 4 i 1 = hypercubeDirection 4 j 1 <;>
    by_cases h2 : hypercubeDirection 4 i 2 = hypercubeDirection 4 j 2
  · exfalso; apply hij; apply hypercubeDirection_injective 4
    ext k; fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · simp [hypercubeDirection_apply]
  · right; left
    have hc₁ : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
    obtain ⟨he0, he1, he2⟩ :=
      orderEmb_triple (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3) hc₁
    refine four_one_diff_sq hij true true false {0, 1, 3} {2}
      (iff_of_true h0 rfl) (iff_of_true h1 rfl) (iff_of_false h2 Bool.false_ne_true)
      (by decide) (by decide) hc₁ (by decide) 1 fun r ↦ ?_
    fin_cases r
    · change ∃ q : ℤ, hypercubeDirection 4 i (({0, 1, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) *
          (hypercubeAnchorFour i (({0, 1, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) -
            hypercubeAnchorFour j (({0, 1, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0)) =
        (q : ℝ) + if (0 : Fin 3) = 1 then (1 / 2 : ℝ) else 0
      rw [he0]; refine ⟨0, ?_⟩; simp only [hypercubeAnchorFour_apply_zero, h0, h1]; norm_num
    · change ∃ q : ℤ, hypercubeDirection 4 i (({0, 1, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 1) *
          (hypercubeAnchorFour i (({0, 1, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 1) -
            hypercubeAnchorFour j (({0, 1, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 1)) =
        (q : ℝ) + if (1 : Fin 3) = 1 then (1 / 2 : ℝ) else 0
      rw [he1]; simp only [↓reduceIte]; exact anchorFour_coord1_diff h1 h2
    · exact ⟨0, by simp [he2]⟩
  · right; left
    have hc₁ : ({0, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    obtain ⟨he0, he1, he2⟩ :=
      orderEmb_triple (by decide : (0 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) hc₁
    refine four_one_diff_sq hij true false true {0, 2, 3} {1}
      (iff_of_true h0 rfl) (iff_of_false h1 Bool.false_ne_true) (iff_of_true h2 rfl)
      (by decide) (by decide) hc₁ (by decide) 0 fun r ↦ ?_
    fin_cases r
    · change ∃ q : ℤ, hypercubeDirection 4 i (({0, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) *
          (hypercubeAnchorFour i (({0, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) -
            hypercubeAnchorFour j (({0, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0)) =
        (q : ℝ) + if (0 : Fin 3) = 0 then (1 / 2 : ℝ) else 0
      rw [he0]; simp only [↓reduceIte]; exact anchorFour_coord0_diff h0 h1
    · change ∃ q : ℤ, hypercubeDirection 4 i (({0, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 1) *
          (hypercubeAnchorFour i (({0, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 1) -
            hypercubeAnchorFour j (({0, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 1)) =
        (q : ℝ) + if (1 : Fin 3) = 0 then (1 / 2 : ℝ) else 0
      rw [he1]; refine ⟨0, ?_⟩; simp only [hypercubeAnchorFour_apply_two, h0]; norm_num
    · exact ⟨0, by simp [he2]⟩
  · left
    have hc₁ : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
    have hc₂ : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
    obtain ⟨he10, he11⟩ := orderEmb_pair (by decide : (0 : Fin 4) < 3) hc₁
    obtain ⟨he20, he21⟩ := orderEmb_pair (by decide : (1 : Fin 4) < 2) hc₂
    refine four_two_diff_sq hij true false false {0, 3} {1, 2}
      (iff_of_true h0 rfl) (iff_of_false h1 Bool.false_ne_true)
      (iff_of_false h2 Bool.false_ne_true)
      (by decide) (by decide) hc₁ hc₂ (fun r ↦ ?_) ?_
    · fin_cases r
      · change ∃ q : ℤ, hypercubeDirection 4 i (({0, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) *
            (hypercubeAnchorFour i (({0, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) -
              hypercubeAnchorFour j (({0, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0)) =
          (q : ℝ) + if (0 : Fin 2) = 0 then (1 / 2 : ℝ) else 0
        rw [he10]; simp only [↓reduceIte]; exact anchorFour_coord0_diff h0 h1
      · exact ⟨0, by simp [he11]⟩
    · dsimp only
      simp only [he20, he21, hypercubeAnchorFour_apply_one, hypercubeAnchorFour_apply_two, h0]
      rcases sign_cases_four i 1 with hi1 | hi1 <;> rcases sign_cases_four j 1 with hj1 | hj1 <;>
        rcases sign_cases_four i 2 with hi2 | hi2 <;>
        rcases sign_cases_four j 2 with hj2 | hj2 <;>
        first
          | exact absurd (hi1.trans hj1.symm) h1
          | exact absurd (hi2.trans hj2.symm) h2
          | (rw [hi1, hj1, hi2, hj2]; refine ⟨(0 : ℤ), ?_⟩; norm_num)
  · right; left
    have hc₁ : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
    obtain ⟨he0, he1, he2⟩ :=
      orderEmb_triple (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3) hc₁
    refine four_one_diff_sq hij false true true {1, 2, 3} {0}
      (iff_of_false h0 Bool.false_ne_true) (iff_of_true h1 rfl) (iff_of_true h2 rfl)
      (by decide) (by decide) hc₁ (by decide) 1 fun r ↦ ?_
    fin_cases r
    · change ∃ q : ℤ, hypercubeDirection 4 i (({1, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) *
          (hypercubeAnchorFour i (({1, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) -
            hypercubeAnchorFour j (({1, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0)) =
        (q : ℝ) + if (0 : Fin 3) = 1 then (1 / 2 : ℝ) else 0
      rw [he0]; refine ⟨0, ?_⟩; simp only [hypercubeAnchorFour_apply_one, h1, h2]; norm_num
    · change ∃ q : ℤ, hypercubeDirection 4 i (({1, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 1) *
          (hypercubeAnchorFour i (({1, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 1) -
            hypercubeAnchorFour j (({1, 2, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 1)) =
        (q : ℝ) + if (1 : Fin 3) = 1 then (1 / 2 : ℝ) else 0
      rw [he1]; simp only [↓reduceIte, hypercubeAnchorFour_apply_two, ← sub_div]
      exact halfInt_of_sign_diff (sign_cases_four i 2) (sign_cases_four i 0)
        (sign_cases_four j 0) h0
    · exact ⟨0, by simp [he2]⟩
  · left
    have hc₁ : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
    have hc₂ : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    obtain ⟨he10, he11⟩ := orderEmb_pair (by decide : (1 : Fin 4) < 3) hc₁
    obtain ⟨he20, he21⟩ := orderEmb_pair (by decide : (0 : Fin 4) < 2) hc₂
    refine four_two_diff_sq hij false true false {1, 3} {0, 2}
      (iff_of_false h0 Bool.false_ne_true) (iff_of_true h1 rfl)
      (iff_of_false h2 Bool.false_ne_true)
      (by decide) (by decide) hc₁ hc₂ (fun r ↦ ?_) ?_
    · fin_cases r
      · change ∃ q : ℤ, hypercubeDirection 4 i (({1, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) *
            (hypercubeAnchorFour i (({1, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0) -
              hypercubeAnchorFour j (({1, 3} : Finset (Fin 4)).orderEmbOfFin hc₁ 0)) =
          (q : ℝ) + if (0 : Fin 2) = 0 then (1 / 2 : ℝ) else 0
        rw [he10]; simp only [↓reduceIte]; exact anchorFour_coord1_diff h1 h2
      · exact ⟨0, by simp [he11]⟩
    · dsimp only
      simp only [he20, he21, hypercubeAnchorFour_apply_zero, hypercubeAnchorFour_apply_two, h1]
      rcases sign_cases_four i 0 with hi0 | hi0 <;> rcases sign_cases_four j 0 with hj0 | hj0 <;>
        rcases sign_cases_four i 2 with hi2 | hi2 <;>
        rcases sign_cases_four j 2 with hj2 | hj2 <;>
        rcases sign_cases_four j 1 with hj1 | hj1 <;>
        first
          | exact absurd (hi0.trans hj0.symm) h0
          | exact absurd (hi2.trans hj2.symm) h2
          | (rw [hi0, hj0, hi2, hj1]
             first
               | (refine ⟨(0 : ℤ), ?_⟩; norm_num; done)
               | (refine ⟨(-1 : ℤ), ?_⟩; norm_num))
  · exact Or.inl (four_case_01_diff hij h0 h1 h2)
  · right; right
    have hc₂ : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    have hS₁ : hypercubeSameIndices 4 i j = {3} :=
      (hypercubeSameIndices_four_eq i j false false false (iff_of_false h0 Bool.false_ne_true)
        (iff_of_false h1 Bool.false_ne_true) (iff_of_false h2 Bool.false_ne_true)).trans
        (by decide)
    have hS₂ : hypercubeDiffIndices 4 i j = {0, 1, 2} :=
      (hypercubeDiffIndices_four_eq i j false false false (iff_of_false h0 Bool.false_ne_true)
        (iff_of_false h1 Bool.false_ne_true) (iff_of_false h2 Bool.false_ne_true)).trans
        (by decide)
    rw [hypercubePairMinDist_sq_eq_of_eq hypercubeAnchorFour hij {3} {0, 1, 2} 0 2
      hS₁ hS₂ (by decide) hc₂, dist_sq_four_zero_dim, zero_add,
      dist_sq_four_case_three h0 h1 h2 hc₂]

/-- Every pair of distinct line families in `hypercubeAnchorFour` has minimal skew-line distance
at least `√5 / 6`. -/
theorem hypercubeAnchorFour_le_minDist (i j : Fin (2 ^ 3)) (hij : i ≠ j) :
    Real.sqrt 5 / 6 ≤ hypercubePairMinDist 4 hypercubeAnchorFour i j hij := by
  have hsq : 5 / 36 ≤ hypercubePairMinDist 4 hypercubeAnchorFour i j hij ^ 2 := by
    rcases hypercubeAnchorFour_pair_cases i j hij with h | h | h <;> linarith
  have hrt : Real.sqrt (5 / 36) = Real.sqrt 5 / 6 := by
    rw [Real.sqrt_div (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [← hrt]
  exact Real.sqrt_le_iff.2 ⟨hypercubePairMinDist_nonneg 4 hypercubeAnchorFour i j hij, hsq⟩

/-- Exact attainment of `√5 / 6` for `hypercubeAnchorFour` (attained by `i = 0`, `j = 3`). -/
theorem exists_hypercubeAnchorFour_minDist_eq :
    ∃ i j : Fin (2 ^ 3), ∃ hij : i ≠ j,
      hypercubePairMinDist 4 hypercubeAnchorFour i j hij = Real.sqrt 5 / 6 := by
  have hij : (0 : Fin (2 ^ 3)) ≠ 3 := by decide
  have h0 : hypercubeDirection 4 0 0 ≠ hypercubeDirection 4 3 0 := by
    simp [hypercubeDirection_apply]; norm_num
  have h1 : hypercubeDirection 4 0 1 ≠ hypercubeDirection 4 3 1 := by
    simp [hypercubeDirection_apply, Nat.testBit]; norm_num
  have h2 : hypercubeDirection 4 0 2 = hypercubeDirection 4 3 2 := by
    simp [hypercubeDirection_apply, Nat.testBit]
  refine ⟨0, 3, hij, ?_⟩
  rw [← Real.sqrt_sq (hypercubePairMinDist_nonneg 4 hypercubeAnchorFour 0 3 hij),
    four_case_01_diff hij h0 h1 h2, Real.sqrt_div (by norm_num),
    show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The minimum skew-line distance across all distinct direction pairs for `hypercubeAnchorFour`
equals `√5 / 6`. -/
theorem hypercubeAnchorFour_max_min_dist :
    sInf {d : ℝ | ∃ i j : Fin (2 ^ 3), ∃ hij : i ≠ j,
      d = hypercubePairMinDist 4 hypercubeAnchorFour i j hij} = Real.sqrt 5 / 6 := by
  obtain ⟨i₀, j₀, hij₀, h₀⟩ := exists_hypercubeAnchorFour_minDist_eq
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨i₀, j₀, hij₀, h₀.symm⟩
    rintro _ ⟨i, j, hij, rfl⟩
    exact hypercubePairMinDist_nonneg 4 hypercubeAnchorFour i j hij
  · refine le_csInf ⟨Real.sqrt 5 / 6, i₀, j₀, hij₀, h₀.symm⟩ ?_
    rintro _ ⟨i, j, hij, rfl⟩
    exact hypercubeAnchorFour_le_minDist i j hij

end DimensionFour

end Papers.arxiv_2408_07112

end
