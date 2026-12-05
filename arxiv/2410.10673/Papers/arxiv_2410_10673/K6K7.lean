module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Lorand, "K5 and K3,3 are Toroidal
   Penny Graphs", arXiv:2410.10673, https://arxiv.org/abs/2410.10673. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.FlatTorusDrawing
public import PaperLib.Geometry.SpherePacking.PennyGraph
public import Papers.arxiv_2410_10673.K5

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Non-Penny Impossibility for $K_6$ and $K_n$ ($n \ge 6$) and Geodesic Embeddings of $K_6, K_7$

Formalizes Section 6 of Cédric Lorand,
*"$K_5$ and $K_{3,3}$ are Toroidal Penny Graphs"* (`arXiv:2410.10673`):
1. $K_6$, $K_7$, and in general every complete graph $K_n$ with $n \ge 6$ is **not** a toroidal
   penny graph on `Dynamics.EuclideanTorus 2`.
2. $K_7$ and $K_6$ admit crossing-free geodesic drawings on `Dynamics.EuclideanTorus 2`, realized
   explicitly on a tilted $7$-point triangular lattice (`k7Lift`).

## Main declarations

- **Toroidal non-penny impossibility ($n \ge 6$)**:
  `Papers.arxiv_2410_10673.not_isToroidalPennyGraph_completeGraph_fin6`,
  `Papers.arxiv_2410_10673.not_isToroidalPennyGraph_completeGraph_of_six_le`,
  `Papers.arxiv_2410_10673.not_isToroidalPennyGraph_completeGraph_fin7`.
- **Tilted triangular lattice geodesic drawings ($K_7$ and $K_6$)**:
  `Papers.arxiv_2410_10673.k7Lift`, `Papers.arxiv_2410_10673.k7Points`,
  `Papers.arxiv_2410_10673.k7DiffVec`, `Papers.arxiv_2410_10673.k7EdgeVec`,
  `Papers.arxiv_2410_10673.k7Points_add_k7EdgeVec`,
  `Papers.arxiv_2410_10673.isTorusGeodesicDrawing_k7`,
  `Papers.arxiv_2410_10673.isToroidalGeodesicEmbeddable_completeGraph_fin7`,
  `Papers.arxiv_2410_10673.isTorusGeodesicDrawing_k7_deleteVertex`,
  `Papers.arxiv_2410_10673.isToroidalGeodesicEmbeddable_k7_induce_compl`,
  `Papers.arxiv_2410_10673.isToroidalGeodesicEmbeddable_completeGraph_fin6`,
  `Papers.arxiv_2410_10673.isToroidalGeodesicEmbeddable_completeGraph_of_le_seven`,
  `Papers.arxiv_2410_10673.triangularLattice_degree_six`,
  `Papers.arxiv_2410_10673.completeGraph_fin6_five_regular`,
  `Papers.arxiv_2410_10673.completeGraph_fin6_edgeSet_ncard`,
  `Papers.arxiv_2410_10673.completeGraph_fin7_six_regular`,
  `Papers.arxiv_2410_10673.completeGraph_fin7_edgeSet_ncard`.

## Source correspondence

Corresponds to `k33penny.tex` (`arXiv:2410.10673`, Section 6 /
`\label{sec8}`).

## Formalization Notes

None in Section 6.
-/

@[expose] public section

namespace Papers.arxiv_2410_10673

open Dynamics EuclideanGeometry Function Metric Set SimpleGraph
open scoped Real

/-! ### 1. Non-penny impossibility for `K₆` and `Kₙ` (`n ≥ 6`) on the flat torus -/

section NonPennyK6

private lemma fin2_circle_inter_card_le_two {l : ℝ} {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0)
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : ∀ p ∈ S, ‖p‖ = l ∧ ‖p - a‖ = l) :
    S.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hgt
  have ha_sq_pos : 0 < a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 := by
    have hna : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs] at hna
  have hnorm_sq : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ = l →
      p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 = l ^ 2 := fun p hp ↦ by
    have h := congrArg (· ^ 2) hp
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs] at h
  have hsub_sq : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p - a‖ = l →
      (p.ofLp 0 - a.ofLp 0) ^ 2 + (p.ofLp 1 - a.ofLp 1) ^ 2 = l ^ 2 := fun p hp ↦ by
    have h := congrArg (· ^ 2) hp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using h
  have hdot : ∀ p ∈ S, 2 * (p.ofLp 0 * a.ofLp 0 + p.ofLp 1 * a.ofLp 1) =
      a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2 := fun p hp ↦ by
    have h1 := hnorm_sq p (hS p hp).1
    have h2 := hsub_sq p (hS p hp).2
    linarith
  let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ p.ofLp 0 * (-a.ofLp 1) + p.ofLp 1 * a.ofLp 0
  have hα_sq : ∀ p ∈ S, α p ^ 2 =
      (a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2) * l ^ 2 -
        (p.ofLp 0 * a.ofLp 0 + p.ofLp 1 * a.ofLp 1) ^ 2 := fun p hp ↦ by
    have h1 := hnorm_sq p (hS p hp).1
    dsimp [α]
    linear_combination (a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2) * h1
  have hα_eq_sq : ∀ p ∈ S, ∀ q ∈ S, α p ^ 2 = α q ^ 2 := fun p hp q hq ↦ by
    rw [hα_sq p hp, hα_sq q hq, show p.ofLp 0 * a.ofLp 0 + p.ofLp 1 * a.ofLp 1 =
      q.ofLp 0 * a.ofLp 0 + q.ofLp 1 * a.ofLp 1 by linarith [hdot p hp, hdot q hq]]
  have hα_inj : ∀ p ∈ S, ∀ q ∈ S, α p = α q → p = q := by
    intro p hp q hq hα
    have hd_eq : p.ofLp 0 * a.ofLp 0 + p.ofLp 1 * a.ofLp 1 =
        q.ofLp 0 * a.ofLp 0 + q.ofLp 1 * a.ofLp 1 := by linarith [hdot p hp, hdot q hq]
    have hx_zero : (a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2) * (p.ofLp 0 - q.ofLp 0) = 0 := by
      dsimp [α] at hα
      linear_combination a.ofLp 0 * hd_eq - a.ofLp 1 * hα
    have hy_zero : (a.ofLp 0 ^ 2 + a.ofLp 1 ^ 2) * (p.ofLp 1 - q.ofLp 1) = 0 := by
      dsimp [α] at hα
      linear_combination a.ofLp 1 * hd_eq + a.ofLp 0 * hα
    have hx : p.ofLp 0 = q.ofLp 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hx_zero).resolve_left ha_sq_pos.ne')
    have hy : p.ofLp 1 = q.ofLp 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hy_zero).resolve_left ha_sq_pos.ne')
    exact PiLp.ext fun i ↦ by fin_cases i <;> assumption
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hα_eq_sq p₁ hp₁ p₂ hp₂) with h12α | h12α
  · exact h12 (hα_inj p₁ hp₁ p₂ hp₂ h12α)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hα_eq_sq p₁ hp₁ p₃ hp₃) with h13α | h13α
    · exact h13 (hα_inj p₁ hp₁ p₃ hp₃ h13α)
    · exact h23 (hα_inj p₂ hp₂ p₃ hp₃ (by linarith))

private lemma int_unit_vec_eq_of_sub_sq_lt_two {a b : Fin 2 → ℤ}
    (ha : a = ![1, 0] ∨ a = ![-1, 0] ∨ a = ![0, 1] ∨ a = ![0, -1])
    (hb : b = ![1, 0] ∨ b = ![-1, 0] ∨ b = ![0, 1] ∨ b = ![0, -1])
    (hsq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 < 2) : a = b := by
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp_all

/-- **`K₆` is not a toroidal penny graph** (`arXiv:2410.10673`, Section 6): no radius-`r` sphere
packing of `6` points on `Dynamics.EuclideanTorus 2` can realize `completeGraph (Fin 6)` as its
contact graph. -/
theorem not_isToroidalPennyGraph_completeGraph_fin6 :
    ¬ IsToroidalPennyGraph (completeGraph (Fin 6)) := by
  classical
  rintro ⟨r, g, hg⟩
  let l : ℝ := 2 * r
  have hl_pos : 0 < l := by linarith [hg.pos]
  have hcard6 : 6 ≤ (Set.range g).ncard := by
    rw [Set.ncard_range_of_injective hg.injective, Nat.card_fin]
  have hl_sq_le : l ^ 2 ≤ 2 / (3 * Real.pi) :=
    hg.isSpherePacking.diameter_sq_le_two_div_three_pi_of_six_le (Set.finite_range g) hcard6
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2_lt : 2 / (3 * Real.pi) < 2 / 9 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hl_sq_lt : l ^ 2 < 2 / 9 := hl_sq_le.trans_lt h2_lt
  have hl_half : l < 1 / 2 := by nlinarith
  have h3l_sq_lt : (3 * l) ^ 2 < 2 := by nlinarith
  have hex_v : ∀ i : Fin 5,
      ∃ vi : EuclideanSpace ℝ (Fin 2),
        euclideanTorusMk 2 vi = g i.succ - g 0 ∧ ‖vi‖ = l := by
    intro i
    have hd : dist (g i.succ) (g 0) = l :=
      hg.dist_eq_of_adj (by simp [Fin.succ_ne_zero])
    have hlt : ‖g i.succ - g 0‖ < 1 / 2 := by rwa [← dist_eq_norm, hd]
    rw [← (surjective_euclideanTorusMk 2 (g i.succ - g 0)).choose_spec,
      euclideanTorusMk_apply] at hlt
    obtain ⟨vi, hvi_eq, hvi_lt⟩ := QuotientAddGroup.norm_lt_iff.mp hlt
    have hvi_mk : euclideanTorusMk 2 vi = g i.succ - g 0 := by
      rw [euclideanTorusMk_apply, hvi_eq, ← euclideanTorusMk_apply,
        (surjective_euclideanTorusMk 2 (g i.succ - g 0)).choose_spec]
    have hvi_norm : ‖vi‖ = l := by
      have heq := torusDist_eq_of_norm_lt_half (x := vi) (y := 0) (m := 0) (by simpa using hvi_lt)
      simp only [sub_zero, map_zero, _root_.dist_zero_right] at heq
      rw [← heq, hvi_mk, ← dist_eq_norm, hd]
    exact ⟨vi, hvi_mk, hvi_norm⟩
  choose v hv_mk hv_norm using hex_v
  have hv_inj : Injective v := fun i j hEq ↦ by
    have h1 : g i.succ - g 0 = g j.succ - g 0 := by rw [← hv_mk i, ← hv_mk j, hEq]
    exact Fin.succ_injective _ (hg.injective (sub_left_injective h1))
  have hex_m : ∀ i j : Fin 5, i ≠ j →
      ∃ mij : Fin 2 → ℤ, ‖v i - v j - euclideanIntCastHom 2 mij‖ = l := by
    intro i j hij
    have hd : dist (g i.succ) (g j.succ) = l :=
      hg.dist_eq_of_adj (by simp [(Fin.succ_injective _).ne hij])
    have hmk_diff : euclideanTorusMk 2 (v i - v j) = g i.succ - g j.succ := by
      rw [map_sub, hv_mk i, hv_mk j]
      abel
    have hlt : ‖euclideanTorusMk 2 (v i - v j)‖ < 1 / 2 := by
      rw [hmk_diff, ← dist_eq_norm, hd]
      exact hl_half
    rw [euclideanTorusMk_apply] at hlt
    obtain ⟨d, hd_eq, hd_lt⟩ := QuotientAddGroup.norm_lt_iff.mp hlt
    have hd_mk : euclideanTorusMk 2 d = euclideanTorusMk 2 (v i - v j) := by
      rw [euclideanTorusMk_apply, euclideanTorusMk_apply, hd_eq]
    obtain ⟨k, hk⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp hd_mk.symm)
    have hd_sub : d = v i - v j - euclideanIntCastHom 2 k := by rw [hk]; abel
    have hd_norm : ‖d‖ = l := by
      have heq := torusDist_eq_of_norm_lt_half (x := d) (y := 0) (m := 0) (by simpa using hd_lt)
      simp only [sub_zero, map_zero, _root_.dist_zero_right] at heq
      rw [← heq, hd_mk, hmk_diff, ← dist_eq_norm, hd]
    exact ⟨k, hd_sub ▸ hd_norm⟩
  let m : Fin 5 → Fin 5 → Fin 2 → ℤ := fun i j ↦
    if hij : i = j then ![0, 0] else (hex_m i j hij).choose
  have hm_norm : ∀ {i j : Fin 5}, i ≠ j →
      ‖v i - v j - euclideanIntCastHom 2 (m i j)‖ = l := fun {i j} hij ↦ by
    dsimp [m]
    split_ifs with h'
    · exact absurd h' hij
    · exact (hex_m i j h').choose_spec
  have hm_uniq : ∀ {i j : Fin 5}, i ≠ j → ∀ {k : Fin 2 → ℤ},
      ‖v i - v j - euclideanIntCastHom 2 k‖ = l → k = m i j := by
    intro i j hij k hk
    have hlt1 : ‖euclideanIntCastHom 2 (k - m i j)‖ < 1 := by
      rw [map_sub, show euclideanIntCastHom 2 k - euclideanIntCastHom 2 (m i j) =
          (v i - v j - euclideanIntCastHom 2 (m i j)) -
            (v i - v j - euclideanIntCastHom 2 k) by abel]
      calc ‖(v i - v j - euclideanIntCastHom 2 (m i j)) -
              (v i - v j - euclideanIntCastHom 2 k)‖
          ≤ ‖v i - v j - euclideanIntCastHom 2 (m i j)‖ +
              ‖v i - v j - euclideanIntCastHom 2 k‖ := norm_sub_le _ _
        _ = l + l := by rw [hm_norm hij, hk]
        _ < 1 := by linarith
    have hzero : k - m i j = 0 := by
      by_contra hne
      have hge := one_le_norm_of_mem_euclideanIntLattice_ne_zero
        (euclideanIntCastHom_mem_euclideanIntLattice 2 (k - m i j))
        (fun h0 ↦ hne ((injective_euclideanIntCastHom 2) (h0.trans (map_zero _).symm)))
      linarith
    exact sub_eq_zero.mp hzero
  have hm_symm : ∀ {i j : Fin 5}, i ≠ j → m j i = -m i j := by
    intro i j hij
    symm
    refine hm_uniq hij.symm ?_
    rw [map_neg, show v j - v i - -euclideanIntCastHom 2 (m i j) =
        -(v i - v j - euclideanIntCastHom 2 (m i j)) by abel, norm_neg]
    exact hm_norm hij
  have hm_cases : ∀ {i j : Fin 5}, i ≠ j →
      m i j = ![0, 0] ∨ m i j = ![1, 0] ∨ m i j = ![-1, 0] ∨
        m i j = ![0, 1] ∨ m i j = ![0, -1] := by
    intro i j hij
    have hle3 : ‖euclideanIntCastHom 2 (m i j)‖ ≤ 3 * l := by
      rw [show euclideanIntCastHom 2 (m i j) =
          (v i - v j) - (v i - v j - euclideanIntCastHom 2 (m i j)) by abel]
      calc ‖(v i - v j) - (v i - v j - euclideanIntCastHom 2 (m i j))‖
          ≤ ‖v i - v j‖ + ‖v i - v j - euclideanIntCastHom 2 (m i j)‖ := norm_sub_le _ _
        _ ≤ (‖v i‖ + ‖v j‖) + l := by
            gcongr
            · exact norm_sub_le _ _
            · exact (hm_norm hij).le
        _ = 3 * l := by rw [hv_norm i, hv_norm j]; ring
    have hsq_r : (m i j 0 : ℝ) ^ 2 + (m i j 1 : ℝ) ^ 2 < 2 := by
      have hsq : ‖euclideanIntCastHom 2 (m i j)‖ ^ 2 ≤ (3 * l) ^ 2 := by
        nlinarith [norm_nonneg (euclideanIntCastHom 2 (m i j))]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simp only [euclideanIntCastHom_apply, Real.norm_eq_abs, sq_abs] at hsq
      linarith
    have hsq_z : m i j 0 ^ 2 + m i j 1 ^ 2 < 2 := by exact_mod_cast hsq_r
    have h0_bd : -1 ≤ m i j 0 ∧ m i j 0 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (m i j 1)]
    have h1_bd : -1 ≤ m i j 1 ∧ m i j 1 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg (m i j 0)]
    have h0_cases : m i j 0 = -1 ∨ m i j 0 = 0 ∨ m i j 0 = 1 := by omega
    have h1_cases : m i j 1 = -1 ∨ m i j 1 = 0 ∨ m i j 1 = 1 := by omega
    rcases h0_cases with h0 | h0 | h0 <;> rcases h1_cases with h1 | h1 | h1
    · exfalso; rw [h0, h1] at hsq_z; omega
    · right; right; left; ext k; fin_cases k <;> simp [h0, h1]
    · exfalso; rw [h0, h1] at hsq_z; omega
    · right; right; right; right; ext k; fin_cases k <;> simp [h0, h1]
    · left; ext k; fin_cases k <;> simp [h0, h1]
    · right; right; right; left; ext k; fin_cases k <;> simp [h0, h1]
    · exfalso; rw [h0, h1] at hsq_z; omega
    · right; left; ext k; fin_cases k <;> simp [h0, h1]
    · exfalso; rw [h0, h1] at hsq_z; omega
  have hunit_card : ∀ c : Fin 2,
      (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
        p.1 ≠ p.2 ∧ m p.1 p.2 = (fun k : Fin 2 ↦ if k = c then (1 : ℤ) else 0)).card ≤ 4 := by
    intro c
    let e : Fin 2 → ℤ := fun k ↦ if k = c then 1 else 0
    let P := Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 ≠ p.2 ∧ m p.1 p.2 = e
    let A := Finset.univ.filter fun i : Fin 5 ↦ 0 < (v i).ofLp c
    let B := Finset.univ.filter fun j : Fin 5 ↦ (v j).ofLp c < 0
    have hsign : ∀ {i j : Fin 5}, i ≠ j → m i j = e →
        0 < (v i).ofLp c ∧ (v j).ofLp c < 0 := by
      intro i j hij hm
      have hcoord_sub : |(v i).ofLp c - (v j).ofLp c - 1| ≤ l := by
        have hle := PiLp.norm_apply_le (v i - v j - euclideanIntCastHom 2 (m i j)) c
        rw [hm_norm hij] at hle
        simpa [PiLp.sub_apply, euclideanIntCastHom_apply, hm, e, Real.norm_eq_abs] using hle
      have hvi_bd : |(v i).ofLp c| ≤ l := by
        have hle := PiLp.norm_apply_le (v i) c
        rwa [hv_norm i, Real.norm_eq_abs] at hle
      have hvj_bd : |(v j).ofLp c| ≤ l := by
        have hle := PiLp.norm_apply_le (v j) c
        rwa [hv_norm j, Real.norm_eq_abs] at hle
      rw [abs_le] at hcoord_sub hvi_bd hvj_bd
      constructor <;> linarith
    have hout_le : ∀ i : Fin 5,
        (Finset.univ.filter fun j : Fin 5 ↦ i ≠ j ∧ m i j = e).card ≤ 2 := by
      intro i
      let S := Finset.univ.filter fun j : Fin 5 ↦ i ≠ j ∧ m i j = e
      have ha_ne : v i - euclideanIntCastHom 2 e ≠ 0 := by
        intro h0
        have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp c) h0
        simp only [PiLp.sub_apply, euclideanIntCastHom_apply, e, ↓reduceIte, Int.cast_one,
          PiLp.zero_apply] at hc
        have hvi_bd : |(v i).ofLp c| ≤ l := by
          have hle := PiLp.norm_apply_le (v i) c
          rwa [hv_norm i, Real.norm_eq_abs] at hle
        rw [abs_le] at hvi_bd
        linarith
      have hS_le : (S.image v).card ≤ 2 := by
        refine fin2_circle_inter_card_le_two (l := l) ha_ne (S.image v) ?_
        intro p hp
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_filter] at hj
        refine ⟨hv_norm j, ?_⟩
        rw [show v j - (v i - euclideanIntCastHom 2 e) =
            -(v i - v j - euclideanIntCastHom 2 (m i j)) by rw [hj.2.2]; abel, norm_neg]
        exact hm_norm hj.2.1
      rwa [Finset.card_image_of_injective S hv_inj] at hS_le
    have hin_le : ∀ j : Fin 5,
        (Finset.univ.filter fun i : Fin 5 ↦ i ≠ j ∧ m i j = e).card ≤ 2 := by
      intro j
      let S := Finset.univ.filter fun i : Fin 5 ↦ i ≠ j ∧ m i j = e
      have ha_ne : v j + euclideanIntCastHom 2 e ≠ 0 := by
        intro h0
        have hc := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp c) h0
        simp only [PiLp.add_apply, euclideanIntCastHom_apply, e, ↓reduceIte, Int.cast_one,
          PiLp.zero_apply] at hc
        have hvj_bd : |(v j).ofLp c| ≤ l := by
          have hle := PiLp.norm_apply_le (v j) c
          rwa [hv_norm j, Real.norm_eq_abs] at hle
        rw [abs_le] at hvj_bd
        linarith
      have hS_le : (S.image v).card ≤ 2 := by
        refine fin2_circle_inter_card_le_two (l := l) ha_ne (S.image v) ?_
        intro p hp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
        rw [Finset.mem_filter] at hi
        refine ⟨hv_norm i, ?_⟩
        rw [show v i - (v j + euclideanIntCastHom 2 e) =
            v i - v j - euclideanIntCastHom 2 (m i j) by rw [hi.2.2]; abel]
        exact hm_norm hi.2.1
      rwa [Finset.card_image_of_injective S hv_inj] at hS_le
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i hiA hiB ↦ by
      rw [Finset.mem_filter] at hiA hiB
      linarith [hiA.2, hiB.2]
    have hsum_le : A.card + B.card ≤ 5 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ (A ∪ B)).trans (by simp)
    rcases (by omega : A.card ≤ 2 ∨ B.card ≤ 2) with hA | hB
    · have hsub : P ⊆ A.biUnion fun i ↦
          (Finset.univ.filter fun j : Fin 5 ↦ i ≠ j ∧ m i j = e).image (fun j ↦ (i, j)) := by
        rintro ⟨i, j⟩ hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_biUnion]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsign hp.2.1 hp.2.2).1⟩,
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩⟩
      calc P.card ≤ (A.biUnion fun i ↦
            (Finset.univ.filter fun j : Fin 5 ↦ i ≠ j ∧ m i j = e).image (fun j ↦ (i, j))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ i ∈ A,
            ((Finset.univ.filter fun j : Fin 5 ↦ i ≠ j ∧ m i j = e).image
              (fun j ↦ (i, j))).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ A, (2 : ℕ) :=
            Finset.sum_le_sum fun i _ ↦ Finset.card_image_le.trans (hout_le i)
        _ = 2 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 4 := by omega
    · have hsub : P ⊆ B.biUnion fun j ↦
          (Finset.univ.filter fun i : Fin 5 ↦ i ≠ j ∧ m i j = e).image (fun i ↦ (i, j)) := by
        rintro ⟨i, j⟩ hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_biUnion]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsign hp.2.1 hp.2.2).2⟩,
          Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩⟩
      calc P.card ≤ (B.biUnion fun j ↦
            (Finset.univ.filter fun i : Fin 5 ↦ i ≠ j ∧ m i j = e).image (fun i ↦ (i, j))).card :=
          Finset.card_le_card hsub
        _ ≤ ∑ j ∈ B,
            ((Finset.univ.filter fun i : Fin 5 ↦ i ≠ j ∧ m i j = e).image
              (fun i ↦ (i, j))).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ B, (2 : ℕ) :=
            Finset.sum_le_sum fun j _ ↦ Finset.card_image_le.trans (hin_le j)
        _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 4 := by omega
  have he₀ : (fun k : Fin 2 ↦ if k = (0 : Fin 2) then (1 : ℤ) else 0) = ![1, 0] := by
    ext k; fin_cases k <;> rfl
  have he₁ : (fun k : Fin 2 ↦ if k = (1 : Fin 2) then (1 : ℤ) else 0) = ![0, 1] := by
    ext k; fin_cases k <;> rfl
  let PX := Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 ≠ p.2 ∧ m p.1 p.2 = ![1, 0]
  let PY := Finset.univ.filter fun p : Fin 5 × Fin 5 ↦ p.1 ≠ p.2 ∧ m p.1 p.2 = ![0, 1]
  have hPX_card : PX.card ≤ 4 := by simpa [PX, he₀] using hunit_card 0
  have hPY_card : PY.card ≤ 4 := by simpa [PY, he₁] using hunit_card 1
  have hex_zero : ∃ u₁ u₂ : Fin 5, u₁ ≠ u₂ ∧ m u₁ u₂ = ![0, 0] := by
    by_contra! hno
    let Pairs := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p ↦ p.1 < p.2
    have hPairs_card : Pairs.card = 10 := by decide
    let φ : Fin 5 × Fin 5 → Fin 5 × Fin 5 := fun p ↦
      if m p.1 p.2 = ![1, 0] ∨ m p.1 p.2 = ![0, 1] then p else (p.2, p.1)
    have hφ_mem : ∀ p ∈ Pairs, φ p ∈ PX ∪ PY := by
      intro p hp
      have hplt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hpne : p.1 ≠ p.2 := hplt.ne
      dsimp [φ]
      split_ifs with hpos
      · rcases hpos with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne, h⟩)
      · have hcases := hm_cases hpne
        have hnz := hno p.1 p.2 hpne
        rcases hcases with h0 | h1 | h2 | h3 | h4
        · exact absurd h0 hnz
        · exact absurd (Or.inl h1) hpos
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne.symm, ?_⟩)
          rw [hm_symm hpne, h2]
          ext k; fin_cases k <;> simp
        · exact absurd (Or.inr h3) hpos
        · refine Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpne.symm, ?_⟩)
          rw [hm_symm hpne, h4]
          ext k; fin_cases k <;> simp
    have hφ_inj : Set.InjOn φ (Pairs : Set (Fin 5 × Fin 5)) := by
      intro p hp q hq hEq
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      dsimp [φ] at hEq
      split_ifs at hEq with hp_pos hq_pos
      · exact hEq
      · exfalso
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        dsimp at h1 h2
        omega
      · exfalso
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        dsimp at h1 h2
        omega
      · exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    have hle8 : Pairs.card ≤ 8 := by
      calc Pairs.card = (Pairs.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ (PX ∪ PY).card := Finset.card_le_card (Finset.image_subset_iff.mpr hφ_mem)
        _ ≤ PX.card + PY.card := Finset.card_union_le _ _
        _ ≤ 4 + 4 := Nat.add_le_add hPX_card hPY_card
    omega
  obtain ⟨u₁, u₂, hu₁₂, hm_u₁₂⟩ := hex_zero
  let A : EuclideanSpace ℝ (Fin 2) := v u₁ - v u₂
  let S : EuclideanSpace ℝ (Fin 2) := v u₁ + v u₂
  have hnorm_sq : ∀ p : EuclideanSpace ℝ (Fin 2),
      p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 = ‖p‖ ^ 2 := fun p ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      Real.norm_eq_abs, sq_abs]
  have hA_norm : ‖A‖ = l := by
    have hm := hm_norm hu₁₂
    rw [hm_u₁₂, show euclideanIntCastHom 2 ![0, 0] = 0 from by
      ext k; fin_cases k <;> simp, sub_zero] at hm
    exact hm
  have hvu1_sq : (v u₁).ofLp 0 ^ 2 + (v u₁).ofLp 1 ^ 2 = l ^ 2 := by
    rw [hnorm_sq, hv_norm u₁]
  have hvu2_sq : (v u₂).ofLp 0 ^ 2 + (v u₂).ofLp 1 ^ 2 = l ^ 2 := by
    rw [hnorm_sq, hv_norm u₂]
  have hA_sq : A.ofLp 0 ^ 2 + A.ofLp 1 ^ 2 = l ^ 2 := by rw [hnorm_sq, hA_norm]
  have hS_sq : S.ofLp 0 ^ 2 + S.ofLp 1 ^ 2 = 3 * l ^ 2 := by
    have hA_expand : ((v u₁).ofLp 0 - (v u₂).ofLp 0) ^ 2 +
        ((v u₁).ofLp 1 - (v u₂).ofLp 1) ^ 2 = l ^ 2 := by
      simpa [A, PiLp.sub_apply] using hA_sq
    have hS_expand : S.ofLp 0 ^ 2 + S.ofLp 1 ^ 2 =
        ((v u₁).ofLp 0 + (v u₂).ofLp 0) ^ 2 + ((v u₁).ofLp 1 + (v u₂).ofLp 1) ^ 2 := by
      simp [S, PiLp.add_apply]
    linarith
  have hAS_dot : A.ofLp 0 * S.ofLp 0 + A.ofLp 1 * S.ofLp 1 = 0 := by
    have hAS_expand : A.ofLp 0 * S.ofLp 0 + A.ofLp 1 * S.ofLp 1 =
        ((v u₁).ofLp 0 ^ 2 + (v u₁).ofLp 1 ^ 2) -
          ((v u₂).ofLp 0 ^ 2 + (v u₂).ofLp 1 ^ 2) := by
      simp only [A, S, PiLp.sub_apply, PiLp.add_apply]; ring
    linarith
  have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hA_norm; linarith
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    have hzero : S.ofLp 0 ^ 2 + S.ofLp 1 ^ 2 = 0 := by simp [h0]
    nlinarith
  have hvu1_ne : v u₁ ≠ 0 := fun h0 ↦ by have := hv_norm u₁; rw [h0, norm_zero] at this; linarith
  have hvu2_ne : v u₂ ≠ 0 := fun h0 ↦ by have := hv_norm u₂; rw [h0, norm_zero] at this; linarith
  have hw_classify : ∀ w : Fin 5, w ≠ u₁ → w ≠ u₂ →
      v w = A ∨ v w = -A ∨
        ∃ m₀ : Fin 2 → ℤ,
          (m₀ = ![1, 0] ∨ m₀ = ![-1, 0] ∨ m₀ = ![0, 1] ∨ m₀ = ![0, -1]) ∧
            v w = S + euclideanIntCastHom 2 m₀ := by
    intro w hw1 hw2
    by_cases hm1 : m w u₁ = ![0, 0]
    · by_cases hm2 : m w u₂ = ![0, 0]
      · exfalso
        have hw_sq : (v w).ofLp 0 ^ 2 + (v w).ofLp 1 ^ 2 = l ^ 2 := by
          rw [hnorm_sq, hv_norm w]
        have hw1_sq : ((v w).ofLp 0 - (v u₁).ofLp 0) ^ 2 +
            ((v w).ofLp 1 - (v u₁).ofLp 1) ^ 2 = l ^ 2 := by
          have hm := hm_norm hw1
          rw [hm1, show euclideanIntCastHom 2 ![0, 0] = 0 from by
            ext k; fin_cases k <;> simp, sub_zero] at hm
          have h := congrArg (· ^ 2) hm
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
          simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using h
        have hw2_sq : ((v w).ofLp 0 - (v u₂).ofLp 0) ^ 2 +
            ((v w).ofLp 1 - (v u₂).ofLp 1) ^ 2 = l ^ 2 := by
          have hm := hm_norm hw2
          rw [hm2, show euclideanIntCastHom 2 ![0, 0] = 0 from by
            ext k; fin_cases k <;> simp, sub_zero] at hm
          have h := congrArg (· ^ 2) hm
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
          simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using h
        have hdotA : (v w).ofLp 0 * A.ofLp 0 + (v w).ofLp 1 * A.ofLp 1 = 0 := by
          simp only [A, PiLp.sub_apply]; linarith
        have hdotS : (v w).ofLp 0 * S.ofLp 0 + (v w).ofLp 1 * S.ofLp 1 = l ^ 2 := by
          simp only [S, PiLp.add_apply]; linarith
        have hid : ((A.ofLp 0 ^ 2 + A.ofLp 1 ^ 2) * (S.ofLp 0 ^ 2 + S.ofLp 1 ^ 2) -
              (A.ofLp 0 * S.ofLp 0 + A.ofLp 1 * S.ofLp 1) ^ 2) *
              ((v w).ofLp 0 ^ 2 + (v w).ofLp 1 ^ 2) =
            (S.ofLp 0 ^ 2 + S.ofLp 1 ^ 2) *
              ((v w).ofLp 0 * A.ofLp 0 + (v w).ofLp 1 * A.ofLp 1) ^ 2 -
              2 * (A.ofLp 0 * S.ofLp 0 + A.ofLp 1 * S.ofLp 1) *
                ((v w).ofLp 0 * A.ofLp 0 + (v w).ofLp 1 * A.ofLp 1) *
                ((v w).ofLp 0 * S.ofLp 0 + (v w).ofLp 1 * S.ofLp 1) +
              (A.ofLp 0 ^ 2 + A.ofLp 1 ^ 2) *
                ((v w).ofLp 0 * S.ofLp 0 + (v w).ofLp 1 * S.ofLp 1) ^ 2 := by ring
        rw [hA_sq, hS_sq, hAS_dot, hw_sq, hdotA, hdotS] at hid
        have hl6 : 0 < l ^ 6 := pow_pos hl_pos 6
        linarith
      · left
        have hT : ∀ p ∈ ({v w, v u₂, A} : Finset (EuclideanSpace ℝ (Fin 2))),
            ‖p‖ = l ∧ ‖p - v u₁‖ = l := by
          rintro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · refine ⟨hv_norm w, ?_⟩
            have hm := hm_norm hw1
            rwa [hm1, show euclideanIntCastHom 2 ![0, 0] = 0 from by
              ext k; fin_cases k <;> simp, sub_zero] at hm
          · refine ⟨hv_norm u₂, ?_⟩
            rwa [show v u₂ - v u₁ = -A by dsimp [A]; abel, norm_neg]
          · refine ⟨hA_norm, ?_⟩
            rw [show A - v u₁ = -v u₂ by dsimp [A]; abel, norm_neg]
            exact hv_norm u₂
        have hcard2 := fin2_circle_inter_card_le_two hvu1_ne {v w, v u₂, A} hT
        by_contra hneA
        have hwu2 : v w ≠ v u₂ := hv_inj.ne hw2
        have hu2A : v u₂ ≠ A := fun hEq ↦ by
          have h1 : v u₁ = (2 : ℝ) • v u₂ := by
            have : v u₂ = v u₁ - v u₂ := hEq
            ext k
            have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp k) this
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
            linarith
          have hn1 := hv_norm u₁
          rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num), hv_norm u₂] at hn1
          linarith
        have hcard3 : ({v w, v u₂, A} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hwu2, hneA]), Finset.card_pair hu2A]
        omega
    · by_cases hm2 : m w u₂ = ![0, 0]
      · right; left
        have hT : ∀ p ∈ ({v w, v u₁, -A} : Finset (EuclideanSpace ℝ (Fin 2))),
            ‖p‖ = l ∧ ‖p - v u₂‖ = l := by
          rintro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · refine ⟨hv_norm w, ?_⟩
            have hm := hm_norm hw2
            rwa [hm2, show euclideanIntCastHom 2 ![0, 0] = 0 from by
              ext k; fin_cases k <;> simp, sub_zero] at hm
          · exact ⟨hv_norm u₁, hA_norm⟩
          · refine ⟨by rw [norm_neg]; exact hA_norm, ?_⟩
            rw [show -A - v u₂ = -v u₁ by dsimp [A]; abel, norm_neg]
            exact hv_norm u₁
        have hcard2 := fin2_circle_inter_card_le_two hvu2_ne {v w, v u₁, -A} hT
        by_contra hneA
        have hwu1 : v w ≠ v u₁ := hv_inj.ne hw1
        have hu1A : v u₁ ≠ -A := fun hEq ↦ by
          have h2 : v u₂ = (2 : ℝ) • v u₁ := by
            have : v u₁ = -(v u₁ - v u₂) := hEq
            ext k
            have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp k) this
            simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
            linarith
          have hn2 := hv_norm u₂
          rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num), hv_norm u₁] at hn2
          linarith
        have hcard3 : ({v w, v u₁, -A} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hwu1, hneA]), Finset.card_pair hu1A]
        omega
      · right; right
        have hm1_u : m w u₁ = ![1, 0] ∨ m w u₁ = ![-1, 0] ∨
            m w u₁ = ![0, 1] ∨ m w u₁ = ![0, -1] := (hm_cases hw1).resolve_left hm1
        have hm2_u : m w u₂ = ![1, 0] ∨ m w u₂ = ![-1, 0] ∨
            m w u₂ = ![0, 1] ∨ m w u₂ = ![0, -1] := (hm_cases hw2).resolve_left hm2
        have hdiff_le3 : ‖euclideanIntCastHom 2 (m w u₂ - m w u₁)‖ ≤ 3 * l := by
          rw [map_sub, show euclideanIntCastHom 2 (m w u₂) - euclideanIntCastHom 2 (m w u₁) =
              (v w - v u₁ - euclideanIntCastHom 2 (m w u₁)) -
                (v w - v u₂ - euclideanIntCastHom 2 (m w u₂)) + (v u₁ - v u₂) by abel]
          calc ‖(v w - v u₁ - euclideanIntCastHom 2 (m w u₁)) -
                  (v w - v u₂ - euclideanIntCastHom 2 (m w u₂)) + (v u₁ - v u₂)‖
              ≤ ‖(v w - v u₁ - euclideanIntCastHom 2 (m w u₁)) -
                  (v w - v u₂ - euclideanIntCastHom 2 (m w u₂))‖ + ‖v u₁ - v u₂‖ := norm_add_le _ _
            _ ≤ (‖v w - v u₁ - euclideanIntCastHom 2 (m w u₁)‖ +
                  ‖v w - v u₂ - euclideanIntCastHom 2 (m w u₂)‖) + ‖A‖ := by
                gcongr; exact norm_sub_le _ _
            _ = 3 * l := by rw [hm_norm hw1, hm_norm hw2, hA_norm]; ring
        have hdiff_sq_r : ((m w u₂ 0 - m w u₁ 0 : ℤ) : ℝ) ^ 2 +
            ((m w u₂ 1 - m w u₁ 1 : ℤ) : ℝ) ^ 2 < 2 := by
          have hsq : ‖euclideanIntCastHom 2 (m w u₂ - m w u₁)‖ ^ 2 ≤ (3 * l) ^ 2 := by
            nlinarith [norm_nonneg (euclideanIntCastHom 2 (m w u₂ - m w u₁))]
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
          simp only [euclideanIntCastHom_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs] at hsq
          push_cast at hsq ⊢
          linarith
        have hdiff_sq_z : (m w u₂ 0 - m w u₁ 0) ^ 2 + (m w u₂ 1 - m w u₁ 1) ^ 2 < 2 := by
          exact_mod_cast hdiff_sq_r
        have hm_eq : m w u₁ = m w u₂ := int_unit_vec_eq_of_sub_sq_lt_two hm1_u hm2_u hdiff_sq_z
        refine ⟨m w u₁, hm1_u, ?_⟩
        let q := v w - euclideanIntCastHom 2 (m w u₁)
        let q' := q - v u₁
        have hT : ∀ p ∈ ({q', -v u₁, v u₂} : Finset (EuclideanSpace ℝ (Fin 2))),
            ‖p‖ = l ∧ ‖p - (-A)‖ = l := by
          rintro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · refine ⟨?_, ?_⟩
            · rw [show q' = v w - v u₁ - euclideanIntCastHom 2 (m w u₁) by
                dsimp [q', q]; abel]
              exact hm_norm hw1
            · rw [show q' - (-A) = v w - v u₂ - euclideanIntCastHom 2 (m w u₁) by
                dsimp [q', q, A]; abel, hm_eq]
              exact hm_norm hw2
          · refine ⟨by rw [norm_neg]; exact hv_norm u₁, ?_⟩
            rw [show -v u₁ - (-A) = -v u₂ by dsimp [A]; abel, norm_neg]
            exact hv_norm u₂
          · refine ⟨hv_norm u₂, ?_⟩
            rw [show v u₂ - (-A) = v u₁ by dsimp [A]; abel]
            exact hv_norm u₁
        have hcard2 := fin2_circle_inter_card_le_two (neg_ne_zero.mpr hA_ne) {q', -v u₁, v u₂} hT
        have hu12_neg : -v u₁ ≠ v u₂ := fun hEq ↦ hS_ne (by
          dsimp [S]; rw [← hEq]; abel)
        have hq'_ne : q' ≠ -v u₁ := fun hEq ↦ by
          have hq0 : q = 0 := by
            have : q - v u₁ = -v u₁ := hEq
            calc q = (q - v u₁) + v u₁ := by abel
              _ = -v u₁ + v u₁ := by rw [this]
              _ = 0 := by abel
          have hvw_eq : v w = euclideanIntCastHom 2 (m w u₁) := sub_eq_zero.mp hq0
          have hm1_ne : euclideanIntCastHom 2 (m w u₁) ≠ 0 := by
            intro h0
            apply hm1
            have hmz : m w u₁ = 0 := (injective_euclideanIntCastHom 2)
              (h0.trans (map_zero (euclideanIntCastHom 2)).symm)
            rw [hmz]
            ext k; fin_cases k <;> rfl
          have hge1 := one_le_norm_of_mem_euclideanIntLattice_ne_zero
            (euclideanIntCastHom_mem_euclideanIntLattice 2 (m w u₁)) hm1_ne
          rw [← hvw_eq, hv_norm w] at hge1
          linarith
        have hq'_eq : q' = v u₂ := by
          by_contra hne2
          have hcard3 : ({q', -v u₁, v u₂} : Finset (EuclideanSpace ℝ (Fin 2))).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hq'_ne, hne2]), Finset.card_pair hu12_neg]
          omega
        have hq_eq : q = S := by
          calc q = q' + v u₁ := by dsimp [q']; abel
            _ = v u₂ + v u₁ := by rw [hq'_eq]
            _ = S := by dsimp [S]; abel
        calc v w = q + euclideanIntCastHom 2 (m w u₁) := by dsimp [q]; abel
          _ = S + euclideanIntCastHom 2 (m w u₁) := by rw [hq_eq]
  let R := (Finset.univ : Finset (Fin 5)).filter fun w ↦ w ≠ u₁ ∧ w ≠ u₂
  have hR_eq : R = Finset.univ \ {u₁, u₂} := by ext w; simp [R, Finset.mem_sdiff]
  have hR_card : R.card = 3 := by
    rw [hR_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hu₁₂]
  let R₁ := R.filter fun w ↦ v w = A
  let R₂ := R.filter fun w ↦ v w = -A
  let R₃ := R.filter fun w ↦ ∃ m₀ : Fin 2 → ℤ,
    (m₀ = ![1, 0] ∨ m₀ = ![-1, 0] ∨ m₀ = ![0, 1] ∨ m₀ = ![0, -1]) ∧
      v w = S + euclideanIntCastHom 2 m₀
  have hR₁_le : R₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    hv_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hR₂_le : R₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    hv_inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hR₃_le : R₃.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    obtain ⟨ma, _, ha_eq⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨mb, _, hb_eq⟩ := (Finset.mem_filter.mp hb).2
    have hmk_a : g a.succ - g 0 = euclideanTorusMk 2 S := by
      rw [← hv_mk a, ha_eq, map_add,
        show euclideanTorusMk 2 (euclideanIntCastHom 2 ma) = 0 from
          euclideanTorusMk_eq_iff.mpr (by
            rw [sub_zero]; exact euclideanIntCastHom_mem_euclideanIntLattice 2 ma),
        add_zero]
    have hmk_b : g b.succ - g 0 = euclideanTorusMk 2 S := by
      rw [← hv_mk b, hb_eq, map_add,
        show euclideanTorusMk 2 (euclideanIntCastHom 2 mb) = 0 from
          euclideanTorusMk_eq_iff.mpr (by
            rw [sub_zero]; exact euclideanIntCastHom_mem_euclideanIntLattice 2 mb),
        add_zero]
    exact Fin.succ_injective _ (hg.injective (sub_left_injective (hmk_a.trans hmk_b.symm)))
  have hR_cov : R ⊆ R₁ ∪ (R₂ ∪ R₃) := fun w hw ↦ by
    have hwf := Finset.mem_filter.mp hw
    rcases hw_classify w hwf.2.1 hwf.2.2 with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h3⟩))
  have hsum_R : 3 ≤ R₁.card + R₂.card + R₃.card := by
    have h1 := Finset.card_le_card hR_cov
    have h2 := Finset.card_union_le R₁ (R₂ ∪ R₃)
    have h3 := Finset.card_union_le R₂ R₃
    omega
  have hR₁_ne : R₁.Nonempty := Finset.card_pos.mp (by omega)
  have hR₂_ne : R₂.Nonempty := Finset.card_pos.mp (by omega)
  have hR₃_ne : R₃.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨wA, hwA⟩ := hR₁_ne
  obtain ⟨wB, hwB⟩ := hR₂_ne
  obtain ⟨wC, hwC⟩ := hR₃_ne
  have hvA : v wA = A := (Finset.mem_filter.mp hwA).2
  have hvB : v wB = -A := (Finset.mem_filter.mp hwB).2
  obtain ⟨m₀, hm₀_u, hvC⟩ := (Finset.mem_filter.mp hwC).2
  have hwAB : wA ≠ wB := fun hEq ↦ hA_ne (by
    have h1 : A = -A := hvA.symm.trans ((congrArg v hEq).trans hvB)
    have h2 : (2 : ℝ) • A = 0 := by
      ext k
      have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp k) h1
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hk ⊢
      linarith only [hk]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hdist_AB : dist (euclideanTorusMk 2 A) (euclideanTorusMk 2 (-A)) = l := by
    rw [show -A = v wB from hvB.symm, ← hvA, hv_mk wA, hv_mk wB, dist_eq_norm,
      show (g wA.succ - g 0) - (g wB.succ - g 0) = g wA.succ - g wB.succ by abel, ← dist_eq_norm]
    exact hg.dist_eq_of_adj (by simp [(Fin.succ_injective _).ne hwAB])
  let k₁ : Fin 2 → ℤ := ![-m₀ 1, m₀ 0]
  let k₂ : Fin 2 → ℤ := ![m₀ 1, -m₀ 0]
  have hle_k₁ : l ^ 2 ≤ ‖A - -A - euclideanIntCastHom 2 k₁‖ ^ 2 := by
    have hle := torusDist_le_norm A (-A) k₁
    rw [hdist_AB] at hle
    exact pow_le_pow_left₀ hl_pos.le hle 2
  have hle_k₂ : l ^ 2 ≤ ‖A - -A - euclideanIntCastHom 2 k₂‖ ^ 2 := by
    have hle := torusDist_le_norm A (-A) k₂
    rw [hdist_AB] at hle
    exact pow_le_pow_left₀ hl_pos.le hle 2
  let α : ℝ := A.ofLp 0 * (-(m₀ 1 : ℝ)) + A.ofLp 1 * (m₀ 0 : ℝ)
  let σ : ℝ := S.ofLp 0 * (m₀ 0 : ℝ) + S.ofLp 1 * (m₀ 1 : ℝ)
  have hm₀_norm_sq : (m₀ 0 : ℝ) ^ 2 + (m₀ 1 : ℝ) ^ 2 = 1 := by
    rcases hm₀_u with rfl | rfl | rfl | rfl <;> norm_num
  have hvC_sq : (S.ofLp 0 + (m₀ 0 : ℝ)) ^ 2 + (S.ofLp 1 + (m₀ 1 : ℝ)) ^ 2 = l ^ 2 := by
    have h := congrArg (· ^ 2) (hvC ▸ hv_norm wC)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [PiLp.add_apply, euclideanIntCastHom_apply, Real.norm_eq_abs, sq_abs] using h
  have hσ_eq : 2 * σ = -(2 * l ^ 2 + 1) := by
    have hexp :
        (S.ofLp 0 ^ 2 + S.ofLp 1 ^ 2) + 2 * σ + ((m₀ 0 : ℝ) ^ 2 + (m₀ 1 : ℝ) ^ 2) = l ^ 2 := by
      dsimp [σ]
      linear_combination hvC_sq
    linarith only [hexp, hS_sq, hm₀_norm_sq]
  have hσα : σ ^ 2 = 3 * α ^ 2 := by
    have hid_l : l ^ 2 * (σ ^ 2 - 3 * α ^ 2) = 0 := by
      rcases hm₀_u with rfl | rfl | rfl | rfl
      · simp only [σ, α, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one]
        linear_combination -S.ofLp 0 ^ 2 * hA_sq + A.ofLp 1 ^ 2 * hS_sq +
          (A.ofLp 0 * S.ofLp 0 - A.ofLp 1 * S.ofLp 1) * hAS_dot
      · simp only [σ, α, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
          Int.cast_one, Int.cast_neg]
        linear_combination -S.ofLp 0 ^ 2 * hA_sq + A.ofLp 1 ^ 2 * hS_sq +
          (A.ofLp 0 * S.ofLp 0 - A.ofLp 1 * S.ofLp 1) * hAS_dot
      · simp only [σ, α, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one]
        linear_combination -S.ofLp 1 ^ 2 * hA_sq + A.ofLp 0 ^ 2 * hS_sq +
          (A.ofLp 1 * S.ofLp 1 - A.ofLp 0 * S.ofLp 0) * hAS_dot
      · simp only [σ, α, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
          Int.cast_one, Int.cast_neg]
        linear_combination -S.ofLp 1 ^ 2 * hA_sq + A.ofLp 0 ^ 2 * hS_sq +
          (A.ofLp 1 * S.ofLp 1 - A.ofLp 0 * S.ofLp 0) * hAS_dot
    rcases mul_eq_zero.mp hid_l with hl2 | hzero
    · exact absurd hl2 (pow_ne_zero 2 hl_pos.ne')
    · exact sub_eq_zero.mp hzero
  have h12α : 12 * α ^ 2 = (2 * l ^ 2 + 1) ^ 2 := by
    calc 12 * α ^ 2 = 4 * (3 * α ^ 2) := by ring
      _ = 4 * σ ^ 2 := by rw [hσα]
      _ = (2 * σ) ^ 2 := by ring
      _ = (2 * l ^ 2 + 1) ^ 2 := by rw [hσ_eq]; ring
  have hk₁_bd : 4 * α ≤ 3 * l ^ 2 + 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hle_k₁
    simp only [PiLp.sub_apply, PiLp.neg_apply, euclideanIntCastHom_apply, k₁,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Real.norm_eq_abs, sq_abs] at hle_k₁
    have hid :
        4 * (A.ofLp 0 ^ 2 + A.ofLp 1 ^ 2) - 4 * α + ((m₀ 0 : ℝ) ^ 2 + (m₀ 1 : ℝ) ^ 2) =
          (A.ofLp 0 - -A.ofLp 0 - -(m₀ 1 : ℝ)) ^ 2 +
            (A.ofLp 1 - -A.ofLp 1 - (m₀ 0 : ℝ)) ^ 2 := by
      dsimp [α]; ring
    linarith only [hle_k₁, hid, hA_sq, hm₀_norm_sq]
  have hk₂_bd : -(3 * l ^ 2 + 1) ≤ 4 * α := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hle_k₂
    simp only [PiLp.sub_apply, PiLp.neg_apply, euclideanIntCastHom_apply, k₂,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Real.norm_eq_abs, sq_abs] at hle_k₂
    have hid :
        4 * (A.ofLp 0 ^ 2 + A.ofLp 1 ^ 2) + 4 * α + ((m₀ 0 : ℝ) ^ 2 + (m₀ 1 : ℝ) ^ 2) =
          (A.ofLp 0 - -A.ofLp 0 - (m₀ 1 : ℝ)) ^ 2 +
            (A.ofLp 1 - -A.ofLp 1 - -(m₀ 0 : ℝ)) ^ 2 := by
      dsimp [α]; ring
    linarith only [hle_k₂, hid, hA_sq, hm₀_norm_sq]
  have h16α : 16 * α ^ 2 ≤ (3 * l ^ 2 + 1) ^ 2 := by nlinarith only [hk₁_bd, hk₂_bd]
  have hpoly : 1 ≤ 11 * l ^ 4 + 2 * l ^ 2 := by
    have h4 : 4 * (2 * l ^ 2 + 1) ^ 2 ≤ 3 * (3 * l ^ 2 + 1) ^ 2 := by linarith only [h12α, h16α]
    have hdiff : 11 * l ^ 4 + 2 * l ^ 2 - 1 =
        (3 * (3 * l ^ 2 + 1) ^ 2 - 4 * (2 * l ^ 2 + 1) ^ 2) := by ring
    linarith only [h4, hdiff]
  have hcontra : 11 * l ^ 4 + 2 * l ^ 2 < 80 / 81 := by
    have hl2_nn : 0 ≤ l ^ 2 := sq_nonneg l
    have hl4_lt : l ^ 4 < (2 / 9) ^ 2 := by nlinarith only [hl2_nn, hl_sq_lt]
    linarith only [hl_sq_lt, hl4_lt]
  linarith only [hpoly, hcontra]

/-- Every complete graph `Kₙ` with `n ≥ 6` fails to be a toroidal penny graph (`arXiv:2410.10673`,
Section 6). -/
theorem not_isToroidalPennyGraph_completeGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsToroidalPennyGraph (completeGraph (Fin n)) := by
  rintro ⟨r, f, hf⟩
  apply not_isToroidalPennyGraph_completeGraph_fin6
  refine ⟨r, f ∘ Fin.castLE hn, hf.pos, hf.injective.comp (Fin.castLE_injective hn),
    fun u v huv ↦ hf.two_mul_le_dist ((Fin.castLE_injective hn).ne huv), fun u v ↦ ?_⟩
  rw [completeGraph_eq_top, top_adj]
  exact ⟨fun huv ↦ ⟨huv, hf.dist_eq_of_adj (by simp [huv, (Fin.castLE_injective hn).ne])⟩,
    fun h ↦ h.1⟩

/-- **`K₇` is not a toroidal penny graph** (`arXiv:2410.10673`, Section 6). -/
theorem not_isToroidalPennyGraph_completeGraph_fin7 :
    ¬ IsToroidalPennyGraph (completeGraph (Fin 7)) :=
  not_isToroidalPennyGraph_completeGraph_of_six_le (by norm_num)

end NonPennyK6

/-! ### 2. Tilted triangular-lattice geodesic embeddings of `K₇` and `K₆` (Section 6) -/

section K6K7Geodesic

/-- Euclidean lift of the `7` vertices `(u / 7, 2u / 7)` of the tilted triangular lattice in `ℝ²`
(`arXiv:2410.10673`, Section 6 / Figure 7). -/
noncomputable def k7Lift (u : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  torusVec ((u.val : ℝ) / 7) (2 * (u.val : ℝ) / 7)

/-- Definitional unfolding of `k7Lift`. -/
theorem k7Lift_def (u : Fin 7) :
    k7Lift u = torusVec ((u.val : ℝ) / 7) (2 * (u.val : ℝ) / 7) := rfl

/-- Flat-torus vertex placement of `K₇` on `Dynamics.EuclideanTorus 2`. -/
noncomputable def k7Points (u : Fin 7) : EuclideanTorus 2 :=
  euclideanTorusMk 2 (k7Lift u)

/-- Definitional unfolding of `k7Points`. -/
theorem k7Points_def (u : Fin 7) : k7Points u = euclideanTorusMk 2 (k7Lift u) := rfl

/-- Integer lattice-step vectors for cyclic differences `d = v - u` in `Fin 7`: the `6` nearest
tilted triangular-lattice directions `(±1, ±2)`, `(±2, ∓3)`, and `(±3, ∓1)`. -/
def k7DiffVec : Fin 7 → ℤ × ℤ
  | 0 => (0, 0)
  | 1 => (1, 2)
  | 2 => (2, -3)
  | 3 => (3, -1)
  | 4 => (-3, 1)
  | 5 => (-2, 3)
  | 6 => (-1, -2)

/-- Definitional unfolding of `k7DiffVec`. -/
theorem k7DiffVec_def (d : Fin 7) :
    k7DiffVec d = match d with
      | 0 => (0, 0) | 1 => (1, 2) | 2 => (2, -3) | 3 => (3, -1)
      | 4 => (-3, 1) | 5 => (-2, 3) | 6 => (-1, -2) := by
  fin_cases d <;> rfl

/-- Straight-line displacement vector in `ℝ²` for the edge `(u, v)` of `K₇`. -/
noncomputable def k7EdgeVec (u v : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  torusVec (((k7DiffVec (v - u)).1 : ℝ) / 7) (((k7DiffVec (v - u)).2 : ℝ) / 7)

/-- Definitional unfolding of `k7EdgeVec`. -/
theorem k7EdgeVec_def (u v : Fin 7) :
    k7EdgeVec u v =
      torusVec (((k7DiffVec (v - u)).1 : ℝ) / 7) (((k7DiffVec (v - u)).2 : ℝ) / 7) := rfl

private def k7InvSlope (d : Fin 7) : ℤ :=
  (2 * (k7DiffVec d).1 - (k7DiffVec d).2) / 7

private lemma k7DiffVec_neg (d : Fin 7) :
    k7DiffVec (-d) = (-(k7DiffVec d).1, -(k7DiffVec d).2) := by
  fin_cases d <;> rfl

private lemma k7DiffVec_inv (d : Fin 7) :
    2 * (k7DiffVec d).1 - (k7DiffVec d).2 = 7 * k7InvSlope d := by
  fin_cases d <;> decide

private lemma k7DiffVec_bounds {d : Fin 7} (hd : d ≠ 0) :
    (k7DiffVec d).1 ≠ 0 ∧ |(k7DiffVec d).1| ≤ 3 ∧ |(k7DiffVec d).2| ≤ 3 ∧
      (|(k7DiffVec d).1| = 1 ∨ |k7InvSlope d| = 1) := by
  revert d hd
  decide

private lemma k7DiffVec_mod_x (u v : Fin 7) :
    ((u.val : ℤ) + (k7DiffVec (v - u)).1 - (v.val : ℤ)) % 7 = 0 := by
  revert u v
  decide

private lemma k7DiffVec_mod_y (u v : Fin 7) :
    (2 * (u.val : ℤ) + (k7DiffVec (v - u)).2 - 2 * (v.val : ℤ)) % 7 = 0 := by
  revert u v
  decide

private lemma k7DiffVec_nonparallel_det {d₁ d₂ : Fin 7} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (hne₁ : d₁ ≠ d₂) (hne₂ : d₁ ≠ -d₂) :
    |(k7DiffVec d₂).1 * k7InvSlope d₁ - (k7DiffVec d₁).1 * k7InvSlope d₂| = 1 := by
  revert d₁ d₂ hd₁ hd₂ hne₁ hne₂
  decide

private lemma k7DiffVec_inv_neg (d : Fin 7) : k7InvSlope (-d) = -k7InvSlope d := by
  fin_cases d <;> rfl

private lemma injective_k7Points : Injective k7Points := by
  intro u v hEq
  obtain ⟨m, hm⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp hEq)
  have hx := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hm
  simp only [PiLp.sub_apply, k7Lift, torusVec_apply_zero, euclideanIntCastHom_apply] at hx
  have hxz_r : (((u.val : ℤ) - (v.val : ℤ) : ℤ) : ℝ) = ((7 * m 0 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hxz : (u.val : ℤ) - (v.val : ℤ) = 7 * m 0 := Int.cast_injective hxz_r
  have huv : u.val = v.val := by omega
  exact Fin.ext huv

private lemma k7EdgeVec_ne {u v : Fin 7} (h : (completeGraph (Fin 7)).Adj u v) :
    k7EdgeVec u v ≠ 0 := by
  intro h0
  have hx := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) h0
  simp only [k7EdgeVec, torusVec_apply_zero, PiLp.zero_apply] at hx
  have hdx := (k7DiffVec_bounds (sub_ne_zero.mpr h.ne.symm)).1
  have hxz : (k7DiffVec (v - u)).1 = 0 := by
    exact_mod_cast (by linarith : ((k7DiffVec (v - u)).1 : ℝ) = 0)
  exact hdx hxz

/-- Torus edge-endpoint relation `π₂(k7Lift u) + π₂(k7EdgeVec u v) = π₂(k7Lift v)`. -/
theorem k7Points_add_k7EdgeVec (u v : Fin 7) :
    euclideanTorusMk 2 (k7Lift u) + euclideanTorusMk 2 (k7EdgeVec u v) =
      euclideanTorusMk 2 (k7Lift v) := by
  rw [← map_add, euclideanTorusMk_eq_iff, mem_euclideanIntLattice_iff]
  let qx : ℤ := ((u.val : ℤ) + (k7DiffVec (v - u)).1 - (v.val : ℤ)) / 7
  let qy : ℤ := (2 * (u.val : ℤ) + (k7DiffVec (v - u)).2 - 2 * (v.val : ℤ)) / 7
  have hmx := k7DiffVec_mod_x u v
  have hmy := k7DiffVec_mod_y u v
  have hx_div : 7 * qx = (u.val : ℤ) + (k7DiffVec (v - u)).1 - (v.val : ℤ) := by
    dsimp [qx]; omega
  have hy_div : 7 * qy = 2 * (u.val : ℤ) + (k7DiffVec (v - u)).2 - 2 * (v.val : ℤ) := by
    dsimp [qy]; omega
  refine ⟨![qx, qy], ?_⟩
  ext i
  match i with
  | 0 =>
    simp only [euclideanIntCastHom_apply, Matrix.cons_val_zero, PiLp.sub_apply, PiLp.add_apply,
      k7Lift, k7EdgeVec, torusVec_apply_zero]
    have hrx : ((7 * qx : ℤ) : ℝ) =
        (((u.val : ℤ) + (k7DiffVec (v - u)).1 - (v.val : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hx_div
    push_cast at hrx ⊢
    linarith
  | 1 =>
    simp only [euclideanIntCastHom_apply, Matrix.cons_val_one, PiLp.sub_apply, PiLp.add_apply,
      k7Lift, k7EdgeVec, torusVec_apply_one]
    have hry : ((7 * qy : ℤ) : ℝ) =
        ((2 * (u.val : ℤ) + (k7DiffVec (v - u)).2 - 2 * (v.val : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast hy_div
    push_cast at hry ⊢
    linarith

private lemma k7EdgeVec_symm (u v : Fin 7) : k7EdgeVec v u = -k7EdgeVec u v := by
  have hneg : u - v = -(v - u) := by abel
  ext i
  match i with
  | 0 =>
    simp only [k7EdgeVec, hneg, k7DiffVec_neg, torusVec_apply_zero, PiLp.neg_apply]
    push_cast; ring
  | 1 =>
    simp only [k7EdgeVec, hneg, k7DiffVec_neg, torusVec_apply_one, PiLp.neg_apply]
    push_cast; ring

private lemma k7_arc_injective {u v : Fin 7} (h : (completeGraph (Fin 7)).Adj u v) :
    Injective fun t : Set.Icc (0 : ℝ) 1 ↦
      euclideanTorusMk 2 (k7Lift u + (t : ℝ) • k7EdgeVec u v) := by
  intro t₁ t₂ hEq
  obtain ⟨m, hm⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp hEq)
  have hx := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hm
  have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hm
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    euclideanIntCastHom_apply, k7EdgeVec, torusVec_apply_zero, torusVec_apply_one] at hx hy
  obtain ⟨hdx_ne, hdx_bd, hdy_bd, _⟩ := k7DiffVec_bounds (sub_ne_zero.mpr h.ne.symm)
  have ht_abs : |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2]
  have hm0_lt : |(m 0 : ℝ)| < 1 := by
    have hxm : (m 0 : ℝ) = ((t₁ : ℝ) - (t₂ : ℝ)) * (((k7DiffVec (v - u)).1 : ℝ) / 7) := by
      linarith
    rw [hxm, abs_mul]
    have hdx_r : |((k7DiffVec (v - u)).1 : ℝ) / 7| ≤ 3 / 7 := by
      have : |((k7DiffVec (v - u)).1 : ℝ)| ≤ 3 := by exact_mod_cast hdx_bd
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7)]
      linarith
    nlinarith [abs_nonneg ((t₁ : ℝ) - (t₂ : ℝ))]
  have hm0_z : m 0 = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hm0_lt)
  have hxm : ((t₁ : ℝ) - (t₂ : ℝ)) * (((k7DiffVec (v - u)).1 : ℝ) / 7) = (m 0 : ℝ) := by linarith
  rw [hm0_z, Int.cast_zero] at hxm
  have hdx_r_ne : ((k7DiffVec (v - u)).1 : ℝ) / 7 ≠ 0 :=
    div_ne_zero (Int.cast_ne_zero.mpr hdx_ne) (by norm_num)
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hxm).resolve_right hdx_r_ne))

private lemma k7_avoid_vertices {u v : Fin 7} (h : (completeGraph (Fin 7)).Adj u v) (x : Fin 7)
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (m : Fin 2 → ℤ) :
    k7Lift u + t • k7EdgeVec u v ≠ k7Lift x + euclideanIntCastHom 2 m := by
  intro hEq
  have hx := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hEq
  have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hEq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanIntCastHom_apply,
    k7Lift, k7EdgeVec, torusVec_apply_zero, torusVec_apply_one] at hx hy
  have hd_ne : v - u ≠ 0 := sub_ne_zero.mpr h.ne.symm
  have hinv := k7DiffVec_inv (v - u)
  have hslope_eq : t * (k7InvSlope (v - u) : ℝ) = ((2 * m 0 - m 1 : ℤ) : ℝ) := by
    have hinv_r : 2 * ((k7DiffVec (v - u)).1 : ℝ) - ((k7DiffVec (v - u)).2 : ℝ) =
        7 * (k7InvSlope (v - u) : ℝ) := by exact_mod_cast hinv
    push_cast
    linear_combination (2 : ℝ) * hx - hy - (t / 7) * hinv_r
  obtain ⟨_, _, _, h1_or_slope⟩ := k7DiffVec_bounds hd_ne
  rcases h1_or_slope with hdx1 | hc1
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdx1 with hpos1 | hneg1
    · have htz : t = (((x.val : ℤ) + 7 * m 0 - (u.val : ℤ) : ℤ) : ℝ) := by
        have hrx1 : ((k7DiffVec (v - u)).1 : ℝ) = 1 := by exact_mod_cast hpos1
        push_cast; rw [hrx1] at hx; linarith
      have h0 : 0 < (x.val : ℤ) + 7 * m 0 - (u.val : ℤ) := by
        exact_mod_cast (htz ▸ ht.1 : (0 : ℝ) < (((x.val : ℤ) + 7 * m 0 - (u.val : ℤ) : ℤ) : ℝ))
      have h1 : (x.val : ℤ) + 7 * m 0 - (u.val : ℤ) < 1 := by
        exact_mod_cast (htz ▸ ht.2 : (((x.val : ℤ) + 7 * m 0 - (u.val : ℤ) : ℤ) : ℝ) < 1)
      omega
    · have htz : t = (((u.val : ℤ) - (x.val : ℤ) - 7 * m 0 : ℤ) : ℝ) := by
        have hrx1 : ((k7DiffVec (v - u)).1 : ℝ) = -1 := by exact_mod_cast hneg1
        push_cast; rw [hrx1] at hx; linarith
      have h0 : 0 < (u.val : ℤ) - (x.val : ℤ) - 7 * m 0 := by
        exact_mod_cast (htz ▸ ht.1 : (0 : ℝ) < (((u.val : ℤ) - (x.val : ℤ) - 7 * m 0 : ℤ) : ℝ))
      have h1 : (u.val : ℤ) - (x.val : ℤ) - 7 * m 0 < 1 := by
        exact_mod_cast (htz ▸ ht.2 : (((u.val : ℤ) - (x.val : ℤ) - 7 * m 0 : ℤ) : ℝ) < 1)
      omega
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc1 with hc_pos | hc_neg
    · have hc_r : (k7InvSlope (v - u) : ℝ) = 1 := by exact_mod_cast hc_pos
      rw [hc_r, mul_one] at hslope_eq
      have h0 : 0 < 2 * m 0 - m 1 := by exact_mod_cast (hslope_eq ▸ ht.1)
      have h1 : 2 * m 0 - m 1 < 1 := by exact_mod_cast (hslope_eq ▸ ht.2)
      omega
    · have hc_r : (k7InvSlope (v - u) : ℝ) = -1 := by exact_mod_cast hc_neg
      rw [hc_r, mul_neg_one] at hslope_eq
      have h_neg : ((-(2 * m 0 - m 1) : ℤ) : ℝ) = t := by
        rw [Int.cast_neg, ← hslope_eq, neg_neg]
      have h0 : 0 < -(2 * m 0 - m 1) := by exact_mod_cast (h_neg ▸ ht.1)
      have h1 : -(2 * m 0 - m 1) < 1 := by exact_mod_cast (h_neg ▸ ht.2)
      omega

private lemma k7_disjoint_edges {u v u' v' : Fin 7} (h : (completeGraph (Fin 7)).Adj u v)
    (h' : (completeGraph (Fin 7)).Adj u' v') (hne : s(u, v) ≠ s(u', v'))
    (t s : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) (m : Fin 2 → ℤ) :
    k7Lift u + t • k7EdgeVec u v ≠
      k7Lift u' + s • k7EdgeVec u' v' + euclideanIntCastHom 2 m := by
  intro hEq
  have hx := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) hEq
  have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 1) hEq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclideanIntCastHom_apply,
    k7Lift, k7EdgeVec, torusVec_apply_zero, torusVec_apply_one] at hx hy
  let d₁ := v - u
  let d₂ := v' - u'
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr h.ne.symm
  have hd₂ : d₂ ≠ 0 := sub_ne_zero.mpr h'.ne.symm
  have hx7 : t * ((k7DiffVec d₁).1 : ℝ) - s * ((k7DiffVec d₂).1 : ℝ) =
      (((u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 : ℤ) : ℝ) := by
    push_cast; linarith
  have hslope_eq : t * (k7InvSlope d₁ : ℝ) - s * (k7InvSlope d₂ : ℝ) =
      ((2 * m 0 - m 1 : ℤ) : ℝ) := by
    have h1 := (by exact_mod_cast k7DiffVec_inv d₁ :
      2 * ((k7DiffVec d₁).1 : ℝ) - ((k7DiffVec d₁).2 : ℝ) = 7 * (k7InvSlope d₁ : ℝ))
    have h2 := (by exact_mod_cast k7DiffVec_inv d₂ :
      2 * ((k7DiffVec d₂).1 : ℝ) - ((k7DiffVec d₂).2 : ℝ) = 7 * (k7InvSlope d₂ : ℝ))
    push_cast
    linear_combination (2 : ℝ) * hx - hy - (t / 7) * h1 + (s / 7) * h2
  by_cases h_eq : d₁ = d₂
  · rw [← h_eq] at hx7 hslope_eq
    have hts : t = s := by
      rcases (k7DiffVec_bounds hd₁).2.2.2 with hdx1 | hc1
      · have hdx1_r : |((k7DiffVec d₁).1 : ℝ)| = 1 := by exact_mod_cast hdx1
        have hlt1 : |t * ((k7DiffVec d₁).1 : ℝ) - s * ((k7DiffVec d₁).1 : ℝ)| < 1 := by
          rw [← sub_mul, abs_mul, hdx1_r, mul_one, abs_lt]
          constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
        rw [hx7] at hlt1
        have hz0 : (u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 = 0 :=
          Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
        have hdz : ((k7DiffVec d₁).1 : ℝ) ≠ 0 :=
          Int.cast_ne_zero.mpr (k7DiffVec_bounds hd₁).1
        rw [hz0, Int.cast_zero] at hx7
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hx7 :
          (t - s) * ((k7DiffVec d₁).1 : ℝ) = 0)).resolve_right hdz)
      · have hc1_r : |(k7InvSlope d₁ : ℝ)| = 1 := by exact_mod_cast hc1
        have hlt1 : |t * (k7InvSlope d₁ : ℝ) - s * (k7InvSlope d₁ : ℝ)| < 1 := by
          rw [← sub_mul, abs_mul, hc1_r, mul_one, abs_lt]
          constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
        rw [hslope_eq] at hlt1
        have hz0 : 2 * m 0 - m 1 = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt1)
        have hcz : (k7InvSlope d₁ : ℝ) ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at hc1_r
          norm_num at hc1_r
        rw [hz0, Int.cast_zero] at hslope_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hslope_eq :
          (t - s) * (k7InvSlope d₁ : ℝ) = 0)).resolve_right hcz)
    rw [hts, sub_self] at hx7
    have hu_z : (u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 = 0 := by
      exact_mod_cast hx7.symm
    have hu_eq : u = u' := Fin.ext (by omega)
    have hv_eq : v = v' := by
      have : v - u = v' - u' := h_eq
      rw [← hu_eq] at this
      exact sub_left_injective this
    exact hne (by rw [hu_eq, hv_eq])
  · by_cases h_neg : d₁ = -d₂
    · have hd₂_eq : d₂ = -d₁ := by rw [h_neg, neg_neg]
      have hdx2 : ((k7DiffVec d₂).1 : ℝ) = -((k7DiffVec d₁).1 : ℝ) := by
        rw [hd₂_eq, k7DiffVec_neg]; push_cast; ring
      have hc2 : (k7InvSlope d₂ : ℝ) = -(k7InvSlope d₁ : ℝ) := by
        rw [hd₂_eq, k7DiffVec_inv_neg]; push_cast; ring
      rw [hdx2] at hx7
      rw [hc2] at hslope_eq
      have hts : t + s = 1 := by
        rcases (k7DiffVec_bounds hd₁).2.2.2 with hdx1 | hc1
        · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdx1 with hp1 | hn1
          · have hr1 : ((k7DiffVec d₁).1 : ℝ) = 1 := by exact_mod_cast hp1
            rw [hr1] at hx7
            have h0 : 0 < (u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 := by
              exact_mod_cast (by linarith [ht.1, hs.1] :
                (0 : ℝ) < (((u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 : ℤ) : ℝ))
            have h2 : (u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 < 2 := by
              exact_mod_cast (by linarith [ht.2, hs.2] :
                (((u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 : ℤ) : ℝ) < 2)
            have hz1 : (u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 = 1 := by omega
            rw [hz1, Int.cast_one] at hx7
            linarith
          · have hr1 : ((k7DiffVec d₁).1 : ℝ) = -1 := by exact_mod_cast hn1
            rw [hr1] at hx7
            have h0 : -2 < (u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 := by
              exact_mod_cast (by linarith [ht.2, hs.2] :
                (-2 : ℝ) < (((u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 : ℤ) : ℝ))
            have h2 : (u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 < 0 := by
              exact_mod_cast (by linarith [ht.1, hs.1] :
                (((u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 : ℤ) : ℝ) < 0)
            have hz1 : (u'.val : ℤ) - (u.val : ℤ) + 7 * m 0 = -1 := by omega
            rw [hz1, Int.cast_neg, Int.cast_one] at hx7
            linarith
        · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hc1 with hp1 | hn1
          · have hr1 : (k7InvSlope d₁ : ℝ) = 1 := by exact_mod_cast hp1
            rw [hr1] at hslope_eq
            have h0 : 0 < 2 * m 0 - m 1 := by
              exact_mod_cast (by linarith [ht.1, hs.1] :
                (0 : ℝ) < ((2 * m 0 - m 1 : ℤ) : ℝ))
            have h2 : 2 * m 0 - m 1 < 2 := by
              exact_mod_cast (by linarith [ht.2, hs.2] :
                ((2 * m 0 - m 1 : ℤ) : ℝ) < 2)
            have hz1 : 2 * m 0 - m 1 = 1 := by omega
            rw [hz1, Int.cast_one] at hslope_eq
            linarith
          · have hr1 : (k7InvSlope d₁ : ℝ) = -1 := by exact_mod_cast hn1
            rw [hr1] at hslope_eq
            have h0 : -2 < 2 * m 0 - m 1 := by
              exact_mod_cast (by linarith [ht.2, hs.2] :
                (-2 : ℝ) < ((2 * m 0 - m 1 : ℤ) : ℝ))
            have h2 : 2 * m 0 - m 1 < 0 := by
              exact_mod_cast (by linarith [ht.1, hs.1] :
                ((2 * m 0 - m 1 : ℤ) : ℝ) < 0)
            have hz1 : 2 * m 0 - m 1 = -1 := by omega
            rw [hz1, Int.cast_neg, Int.cast_one] at hslope_eq
            linarith
      have hxu : ((u.val : ℤ) + (k7DiffVec d₁).1 - (u'.val : ℤ) - 7 * m 0 : ℤ) = 0 := by
        exact_mod_cast (by
          push_cast at hx7 ⊢
          linear_combination hx7 - ((k7DiffVec d₁).1 : ℝ) * hts :
          (((u.val : ℤ) + (k7DiffVec d₁).1 - (u'.val : ℤ) - 7 * m 0 : ℤ) : ℝ) = 0)
      dsimp only [d₁] at hxu
      have hmod := k7DiffVec_mod_x u v
      have hvu'_mod : ((v.val : ℤ) - (u'.val : ℤ)) % 7 = 0 := by
        have hid : (v.val : ℤ) - (u'.val : ℤ) =
            ((u.val : ℤ) + (k7DiffVec (v - u)).1 - (u'.val : ℤ) - 7 * m 0) -
              ((u.val : ℤ) + (k7DiffVec (v - u)).1 - (v.val : ℤ)) + 7 * m 0 := by ring
        rw [hid, hxu, zero_sub]
        omega
      have hvu' : v = u' := Fin.ext (by omega)
      have huv' : u = v' := by
        have hdiff : v - u = -(v' - u') := h_neg
        rw [hvu'] at hdiff
        calc u = u' - (u' - u) := by abel
          _ = u' + (v' - u') := by rw [hdiff]; abel
          _ = v' := by abel
      exact hne (by rw [hvu', huv', Sym2.eq_swap])
    · let detZ : ℤ := (k7DiffVec d₂).1 * k7InvSlope d₁ - (k7DiffVec d₁).1 * k7InvSlope d₂
      let numZ : ℤ := (k7DiffVec d₂).1 * (2 * m 0 - m 1) -
        k7InvSlope d₂ * ((u'.val : ℤ) - (u.val : ℤ) + 7 * m 0)
      have hdet1 := k7DiffVec_nonparallel_det hd₁ hd₂ h_eq h_neg
      have ht_int : t * (detZ : ℝ) = (numZ : ℝ) := by
        dsimp [detZ, numZ]
        push_cast at hx7 hslope_eq ⊢
        linear_combination ((k7DiffVec d₂).1 : ℝ) * hslope_eq - (k7InvSlope d₂ : ℝ) * hx7
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet1 with hdet_p | hdet_n
      · have hdet_r : (detZ : ℝ) = 1 := by exact_mod_cast hdet_p
        rw [hdet_r, mul_one] at ht_int
        have h0 : 0 < numZ := by exact_mod_cast (ht_int ▸ ht.1)
        have h1 : numZ < 1 := by exact_mod_cast (ht_int ▸ ht.2)
        omega
      · have hdet_r : (detZ : ℝ) = -1 := by exact_mod_cast hdet_n
        rw [hdet_r, mul_neg_one] at ht_int
        have h_neg_t : ((-numZ : ℤ) : ℝ) = t := by
          rw [Int.cast_neg, ← ht_int, neg_neg]
        have h0 : 0 < -numZ := by exact_mod_cast (h_neg_t ▸ ht.1)
        have h1 : -numZ < 1 := by exact_mod_cast (h_neg_t ▸ ht.2)
        omega

/-- Explicit crossing-free geodesic drawing of `K₇` on `Dynamics.EuclideanTorus 2` realized
on the tilted `7`-point triangular lattice `k7Lift`. -/
theorem isTorusGeodesicDrawing_k7 :
    IsTorusGeodesicDrawing (completeGraph (Fin 7)) k7Points
      (fun u v _h ↦ (torusSegmentPath (k7Points u) (k7EdgeVec u v)).cast rfl
        (k7Points_add_k7EdgeVec u v).symm) :=
  IsTorusGeodesicDrawing.isGeodesic_of_lifts (completeGraph (Fin 7)) k7Lift
    (fun u v _ ↦ k7EdgeVec u v) injective_k7Points (fun _ _ h ↦ k7EdgeVec_ne h)
    (fun u v _ ↦ k7Points_add_k7EdgeVec u v) (fun u v _ ↦ k7EdgeVec_symm u v)
    (fun _ _ h ↦ k7_arc_injective h) (fun _ _ h ↦ k7_avoid_vertices h)
    (fun _ _ _ _ h h' hne ↦ k7_disjoint_edges h h' hne)

/-- **`K₇` admits a crossing-free geodesic drawing on the flat square torus**
(`arXiv:2410.10673`, Section 6). -/
theorem isToroidalGeodesicEmbeddable_completeGraph_fin7 :
    IsToroidalGeodesicEmbeddable (completeGraph (Fin 7)) :=
  ⟨k7Points, _, isTorusGeodesicDrawing_k7⟩

/-- Deleting any single vertex `w : Fin 7` from `isTorusGeodesicDrawing_k7` restricts `k7Points`
and its geodesic edge paths to an explicit crossing-free geodesic drawing of `K₆` on
`Dynamics.EuclideanTorus 2` (`arXiv:2410.10673`, Section 6). -/
theorem isTorusGeodesicDrawing_k7_deleteVertex (w : Fin 7) :
    IsTorusGeodesicDrawing (completeGraph (Fin 6)) (k7Points ∘ w.succAbove)
      (fun u v _ ↦ (torusSegmentPath (k7Points (w.succAbove u))
          (k7EdgeVec (w.succAbove u) (w.succAbove v))).cast rfl
        (k7Points_add_k7EdgeVec (w.succAbove u) (w.succAbove v)).symm) := by
  let c : (completeGraph (Fin 6)).Copy (completeGraph (Fin 7)) :=
    ⟨⟨w.succAbove, fun hne ↦ (Fin.strictMono_succAbove w).injective.ne hne⟩,
      (Fin.strictMono_succAbove w).injective⟩
  exact isTorusGeodesicDrawing_k7.comap_copy c

/-- Induced-subgraph formulation of single-vertex deletion from `isTorusGeodesicDrawing_k7`:
for every `w : Fin 7`, `(completeGraph (Fin 7)).induce ({w}ᶜ)` is isomorphic to `K₆` and
geodesically embeddable on the flat square torus. -/
theorem isToroidalGeodesicEmbeddable_k7_induce_compl (w : Fin 7) :
    Nonempty (((completeGraph (Fin 7)).induce ({w}ᶜ)) ≃g completeGraph (Fin 6)) ∧
      IsToroidalGeodesicEmbeddable ((completeGraph (Fin 7)).induce ({w}ᶜ)) := by
  let φ : Fin 6 → ({w}ᶜ : Set (Fin 7)) := fun u ↦ ⟨w.succAbove u, Fin.succAbove_ne w u⟩
  have hbij : Bijective φ := by
    refine ⟨fun a b hEq ↦ (Fin.strictMono_succAbove w).injective (congrArg Subtype.val hEq), ?_⟩
    rintro ⟨u, hu⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (mem_compl_singleton_iff.mp hu)
    exact ⟨j, rfl⟩
  let iso : completeGraph (Fin 6) ≃g (completeGraph (Fin 7)).induce ({w}ᶜ) :=
    { toEquiv := Equiv.ofBijective φ hbij
      map_rel_iff' := fun {a b} ↦ by
        change (w.succAbove a ≠ w.succAbove b) ↔ a ≠ b
        exact (Fin.strictMono_succAbove w).injective.ne_iff }
  exact ⟨⟨iso.symm⟩, isToroidalGeodesicEmbeddable_completeGraph_fin7.induce ({w}ᶜ)⟩

/-- Every complete graph `Kₙ` with `n ≤ 7` admits a crossing-free geodesic drawing on the flat
square torus, obtained by deleting `7 - n` vertices from `isTorusGeodesicDrawing_k7`. -/
theorem isToroidalGeodesicEmbeddable_completeGraph_of_le_seven {n : ℕ} (hn : n ≤ 7) :
    IsToroidalGeodesicEmbeddable (completeGraph (Fin n)) := by
  let c : (completeGraph (Fin n)).Copy (completeGraph (Fin 7)) :=
    ⟨⟨Fin.castLE hn, fun hne ↦ (Fin.castLE_injective hn).ne hne⟩, Fin.castLE_injective hn⟩
  exact ⟨_, _, isTorusGeodesicDrawing_k7.comap_copy c⟩

/-- **`K₆` admits a crossing-free geodesic drawing on the flat square torus**, obtained by removing
any single vertex from the `K₇` drawing (`arXiv:2410.10673`, Section 6). -/
theorem isToroidalGeodesicEmbeddable_completeGraph_fin6 :
    IsToroidalGeodesicEmbeddable (completeGraph (Fin 6)) :=
  isToroidalGeodesicEmbeddable_completeGraph_of_le_seven (by norm_num)

/-- Every vertex of the planar triangular (hexagonal) close-packing lattice `planarHexLattice` has
contact degree `6` (`arXiv:2410.10673`, Section 6). -/
theorem triangularLattice_degree_six {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ planarHexLattice) :
    contactDegree 1 planarHexLattice x = 6 := by
  rw [contactDegree_def]
  exact ncard_contactNeighbors_planarHexLattice hx

/-- `K₆` is `5`-regular on `6` vertices. -/
theorem completeGraph_fin6_five_regular :
    (completeGraph (Fin 6)).IsRegularOfDegree 5 := fun v ↦ by
  rw [← (completeGraph (Fin 6)).card_neighborFinset_eq_degree]
  fin_cases v <;> decide

/-- `K₆` has `15` edges. -/
theorem completeGraph_fin6_edgeSet_ncard :
    (completeGraph (Fin 6)).edgeSet.ncard = 15 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- `K₇` is `6`-regular on `7` vertices. -/
theorem completeGraph_fin7_six_regular :
    (completeGraph (Fin 7)).IsRegularOfDegree 6 := fun v ↦ by
  rw [← (completeGraph (Fin 7)).card_neighborFinset_eq_degree]
  fin_cases v <;> decide

/-- `K₇` has `21` edges. -/
theorem completeGraph_fin7_edgeSet_ncard :
    (completeGraph (Fin 7)).edgeSet.ncard = 21 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

end K6K7Geodesic

end Papers.arxiv_2410_10673
