module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11385.FeasibleSetExamples
public import Papers.arxiv_2408_11385.StationaryPoints
public import Papers.arxiv_2408_11385.SteinerTrees

/-!
# Nonexistence of Stationary Points and Singular Length Minimizers

Explicit 3-leaf witnesses (`treeThree` in `ℝ²`) illustrating existence and nonexistence
phenomena for stationary points of `totalLen` on `feasibleSet`:

1. **Empty feasible set precludes stationary points**: collinear leaves `emptyFeasibleLeaves a`
   (`a ≠ 0`) admit no stationary points.
2. **Properly forked stationary point**: for `(-1, 0)`, `(1, 0)`, `(0, 2)`, the global minimizer
   `beta3 !₂[0, 1 - 1 / (2 * √3)] !₂[0, 1 / √3]` is a properly forked stationary point.
3. **Moving the apex leaf closer eliminates all stationary points**: for
   `singularMinLeaves := leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 1]`, regular feasible trees still exist,
   `beta3 !₂[0, 0] !₂[0, 0]` is the unique global minimizer (length `3`) and is singular, and no
   stationary point exists anywhere on `feasibleSet singularMinLeaves`.

## Main declarations

- `Papers.«arxiv-2408.11385».no_stationaryPoint_emptyFeasibleLeaves`,
  `Papers.«arxiv-2408.11385».no_stationaryPoint_collinear_two`,
  `Papers.«arxiv-2408.11385».no_stationaryPoint_collinear_one`.
- `Papers.«arxiv-2408.11385».isStationaryPoint_isosceles`,
  `Papers.«arxiv-2408.11385».isProperlyForked_isosceles`,
  `Papers.«arxiv-2408.11385».exists_isProperlyForked_treeThree`.
- `Papers.«arxiv-2408.11385».singularMinLeaves`,
  `Papers.«arxiv-2408.11385».isRegular_singularMinLeaves_witness`,
  `Papers.«arxiv-2408.11385».exists_isRegular_singularMinLeaves`,
  `Papers.«arxiv-2408.11385».mem_feasibleSet_singularMinLeaves_zero`,
  `Papers.«arxiv-2408.11385».totalLen_singularMinLeaves_zero`,
  `Papers.«arxiv-2408.11385».totalLen_ge_three_of_mem_feasibleSet_singularMinLeaves`,
  `Papers.«arxiv-2408.11385».isLengthMinimizer_singularMinLeaves`,
  `Papers.«arxiv-2408.11385».eq_of_isLengthMinimizer_singularMinLeaves`,
  `Papers.«arxiv-2408.11385».existsUnique_isLengthMinimizer_singularMinLeaves`,
  `Papers.«arxiv-2408.11385».not_isRegular_singularMinLeaves_zero`,
  `Papers.«arxiv-2408.11385».not_isStationaryPoint_singularMinLeaves`,
  `Papers.«arxiv-2408.11385».exists_regular_feasible_minimizer_without_stationaryPoint`.

## Source correspondence

Anchored to `Length-minimizing_LED_Trees_0824.tex`
(`arXiv:2408.11385v1`, `\label{remNoStationaryPoint}`, `\label{FigNoStationaryPoint}`):

- `\label{remNoStationaryPoint}`: `no_stationaryPoint_emptyFeasibleLeaves`,
  `no_stationaryPoint_collinear_two`, `no_stationaryPoint_collinear_one`.
- `\label{FigNoStationaryPoint}` (first picture): `isStationaryPoint_isosceles`,
  `isProperlyForked_isosceles`, `exists_isProperlyForked_treeThree`.
- `\label{FigNoStationaryPoint}` (second and third pictures): `singularMinLeaves`,
  `exists_isRegular_singularMinLeaves`, `existsUnique_isLengthMinimizer_singularMinLeaves`,
  `not_isRegular_singularMinLeaves_zero`, `not_isStationaryPoint_singularMinLeaves`,
  `exists_regular_feasible_minimizer_without_stationaryPoint`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_11385

open Finset Set
open scoped RealInnerProductSpace

/-! ### 1. Empty Feasible Set Precludes Stationary Points -/

section EmptyFeasibleStationary

/-- An empty feasible set precludes stationary points: for collinear leaves `emptyFeasibleLeaves a`
with `a ≠ 0`, no configuration is stationary. -/
theorem no_stationaryPoint_emptyFeasibleLeaves {a : ℝ} (ha : a ≠ 0)
    (β : ConfigSpace treeThree 2) : ¬ IsStationaryPoint (emptyFeasibleLeaves a) β := by
  intro hstat
  have hmem : β ∈ feasibleSet (emptyFeasibleLeaves a) :=
    ((isRegular_iff _ _).1 ((isStationaryPoint_iff _ _).1 hstat).1).1
  rw [feasibleSet_emptyFeasibleLeaves_eq_empty ha] at hmem
  exact hmem

/-- Concrete nonexistence of stationary points on `emptyFeasibleLeaves 2`. -/
theorem no_stationaryPoint_collinear_two (β : ConfigSpace treeThree 2) :
    ¬ IsStationaryPoint (emptyFeasibleLeaves 2) β :=
  no_stationaryPoint_emptyFeasibleLeaves (by norm_num) β

/-- Concrete nonexistence of stationary points on `emptyFeasibleLeaves 1`. -/
theorem no_stationaryPoint_collinear_one (β : ConfigSpace treeThree 2) :
    ¬ IsStationaryPoint (emptyFeasibleLeaves 1) β :=
  no_stationaryPoint_emptyFeasibleLeaves one_ne_zero β

end EmptyFeasibleStationary

/-! ### 2. Properly Forked Stationary Point on the Tall Isosceles Triangle -/

section IsoscelesProperlyForked

/-- On `treeThree` with leaves `(-1, 0)`, `(1, 0)`, `(0, 2)`, the configuration
`beta3 (0, 1 - 1 / (2 √3)) (0, 1 / √3)` is a stationary point of `totalLen`. -/
theorem isStationaryPoint_isosceles :
    IsStationaryPoint (leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 2])
      (beta3 !₂[0, 1 - 1 / (2 * √3)] !₂[0, 1 / √3]) := by
  obtain ⟨hreg, _, _, hmin⟩ := isosceles_led_eq_steiner
  exact isStationaryPoint_of_isLengthMinimizer hreg hmin

/-- On `treeThree` with leaves `(-1, 0)`, `(1, 0)`, `(0, 2)`, the configuration
`beta3 (0, 1 - 1 / (2 √3)) (0, 1 / √3)` is a properly forked stationary point. -/
theorem isProperlyForked_isosceles :
    IsProperlyForked (leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 2])
      (beta3 !₂[0, 1 - 1 / (2 * √3)] !₂[0, 1 / √3]) := by
  set L := leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 2]
  set β := beta3 !₂[0, 1 - 1 / (2 * √3)] !₂[0, 1 / √3]
  obtain ⟨hreg, hstein, _, hmin⟩ := isosceles_led_eq_steiner
  obtain ⟨_, hpos, hdir⟩ := (isRegular_iff L β).1 hreg
  refine (isProperlyForked_iff L β).2 ⟨isStationaryPoint_of_isLengthMinimizer hreg hmin,
    fun i hi ↦ ⟨hdir i, fun hLU ↦ ?_, fun hRU ↦ ?_⟩⟩
  · have hin := steiner_inner_uLeft_uUp hstein hi
    rw [← hLU, real_inner_self_eq_norm_sq, norm_uLeft (hpos (i, false))] at hin; norm_num at hin
  · have hin := steiner_inner_uRight_uUp hstein hi
    rw [← hRU, real_inner_self_eq_norm_sq, norm_uRight (hpos (i, true))] at hin; norm_num at hin

/-- Existence witness of a properly forked stationary point on `treeThree` in `ℝ²`. -/
theorem exists_isProperlyForked_treeThree :
    ∃ (leaves : LeafVertex treeThree → EuclideanSpace ℝ (Fin 2))
      (β : ConfigSpace treeThree 2), IsProperlyForked leaves β :=
  ⟨leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 2], beta3 !₂[0, 1 - 1 / (2 * √3)] !₂[0, 1 / √3],
    isProperlyForked_isosceles⟩

end IsoscelesProperlyForked

/-! ### 3. Singular Minimizer and Nonexistence of Stationary Points -/

section SingularMinimizerNoStationary

/-- Three-leaf configuration `A = (-1, 0)`, `B = (1, 0)`, `C = (0, 1)` on `treeThree`. -/
def singularMinLeaves : LeafVertex treeThree → EuclideanSpace ℝ (Fin 2) :=
  leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 1]

/-- Definitional unfolding of `singularMinLeaves`. -/
theorem singularMinLeaves_def :
    singularMinLeaves = leaves3 !₂[-1, 0] !₂[1, 0] !₂[0, 1] := by rfl

/-- Leftmost leaf of `singularMinLeaves` is `(-1, 0)`. -/
@[simp] theorem singularMinLeaves_left_left :
    singularMinLeaves (.left (.left .here)) = !₂[-1, 0] := by rfl

/-- Middle leaf of `singularMinLeaves` is `(1, 0)`. -/
@[simp] theorem singularMinLeaves_left_right :
    singularMinLeaves (.left (.right .here)) = !₂[1, 0] := by rfl

/-- Right leaf of `singularMinLeaves` is `(0, 1)`. -/
@[simp] theorem singularMinLeaves_right :
    singularMinLeaves (.right .here) = !₂[0, 1] := by rfl

private lemma treeThree_inner_elim {P : InnerVertex treeThree → Prop}
    (h0 : P .root) (h1 : P (.left .root)) : ∀ i, P i
  | .root => h0
  | .left .root => h1

private lemma fin2_eq_vec {x : EuclideanSpace ℝ (Fin 2)} {u v : ℝ}
    (h0 : x 0 = u) (h1 : x 1 = v) : x = !₂[u, v] := by
  ext i; fin_cases i <;> assumption

private lemma dist_fin2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma dist_vec2_eq {x₁ x₂ y₁ y₂ d : ℝ} (hd : 0 ≤ d)
    (h : (x₁ - y₁) ^ 2 + (x₂ - y₂) ^ 2 = d ^ 2) :
    dist (!₂[x₁, x₂] : EuclideanSpace ℝ (Fin 2)) !₂[y₁, y₂] = d := by
  rw [dist_fin2_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h, Real.sqrt_sq hd]

private lemma dist_zero_s_sides (s : ℝ) :
    dist (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) !₂[-1, 0] = √(1 + s ^ 2) ∧
      dist (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = √(1 + s ^ 2) ∧
      dist (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] = |1 - s| := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [dist_fin2_eq]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, zero_pow two_ne_zero, zero_add]
    rw [Real.sqrt_sq_eq_abs, abs_sub_comm]

private lemma inner_fin2_e2 (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))⟫ = v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]

/-- Regular feasible configurations exist on `singularMinLeaves`:
`beta3 !₂[0, -√2 / 2] !₂[0, -1]` is regular. -/
theorem isRegular_singularMinLeaves_witness :
    IsRegular singularMinLeaves (beta3 !₂[0, -√2 / 2] !₂[0, -1]) := by
  set r₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, -√2 / 2]
  set x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
  set β := beta3 r₀ x₀
  have hs2_pos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs2_lt : √2 < 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  have hs2_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd_RX_pos : 0 < 1 - √2 / 2 := by linarith
  have hd_RC_pos : 0 < 1 + √2 / 2 := by positivity
  have hd_XA : dist x₀ !₂[-1, 0] = √2 := dist_vec2_eq hs2_pos.le (by rw [hs2_sq]; ring)
  have hd_XB : dist x₀ !₂[1, 0] = √2 := dist_vec2_eq hs2_pos.le (by rw [hs2_sq]; ring)
  have hd_RX : dist r₀ x₀ = 1 - √2 / 2 := dist_vec2_eq hd_RX_pos.le (by ring)
  have hd_RC : dist r₀ !₂[0, 1] = 1 + √2 / 2 := dist_vec2_eq hd_RC_pos.le (by ring)
  have hβ_root : β .root = r₀ := rfl
  have hβ_left : β (.left .root) = x₀ := rfl
  have hfeas : β ∈ feasibleSet singularMinLeaves := by
    rw [singularMinLeaves_def, mem_feasibleSet_treeThree_iff, hβ_root, hβ_left,
      hd_XA, hd_XB, hd_RX, hd_RC]
    exact ⟨rfl, by ring⟩
  have hpos : ∀ e : TreeEdge treeThree, 0 < edgeLen singularMinLeaves β e := by
    rintro ⟨i, b⟩
    refine treeThree_inner_elim (P := fun i ↦ ∀ b, 0 < edgeLen singularMinLeaves β (i, b))
      ?_ ?_ i b
    · intro b; cases b
      · rw [edgeLen_left, hβ_root, show fullPos singularMinLeaves β (leftChild .root) = x₀
          from rfl, hd_RX]; exact hd_RX_pos
      · rw [edgeLen_right, hβ_root, show fullPos singularMinLeaves β (rightChild .root) = !₂[0, 1]
          from rfl, hd_RC]; exact hd_RC_pos
    · intro b; cases b
      · rw [edgeLen_left, hβ_left, show fullPos singularMinLeaves β (leftChild (.left .root)) =
          !₂[-1, 0] from rfl, hd_XA]; exact hs2_pos
      · rw [edgeLen_right, hβ_left, show fullPos singularMinLeaves β (rightChild (.left .root)) =
          !₂[1, 0] from rfl, hd_XB]; exact hs2_pos
  have hdir : ∀ i : InnerVertex treeThree,
      uLeft singularMinLeaves β i ≠ uRight singularMinLeaves β i := by
    refine treeThree_inner_elim ?_ ?_
    · intro heq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
      rw [uLeft_def, uRight_def, hβ_root, show fullPos singularMinLeaves β (leftChild .root) = x₀
        from rfl, show fullPos singularMinLeaves β (rightChild .root) = !₂[0, 1] from rfl,
        unitDir_def, unitDir_def, ← dist_eq_norm, ← dist_eq_norm, hd_RX, hd_RC] at h1
      simp only [PiLp.smul_apply, PiLp.sub_apply, r₀, x₀, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul] at h1
      linarith [mul_pos (inv_pos.2 hd_RX_pos) (by linarith : 0 < -√2 / 2 - -1),
        mul_neg_of_pos_of_neg (inv_pos.2 hd_RC_pos) (by linarith : -√2 / 2 - 1 < 0)]
    · intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      rw [uLeft_def, uRight_def, hβ_left, show fullPos singularMinLeaves β (leftChild (.left .root))
        = !₂[-1, 0] from rfl, show fullPos singularMinLeaves β (rightChild (.left .root)) =
        !₂[1, 0] from rfl, unitDir_def, unitDir_def, ← dist_eq_norm, ← dist_eq_norm,
        hd_XA, hd_XB] at h0
      simp only [PiLp.smul_apply, PiLp.sub_apply, x₀, Matrix.cons_val_zero, smul_eq_mul] at h0
      linarith [mul_pos (inv_pos.2 hs2_pos) (by norm_num : (0 : ℝ) < 0 - -1),
        mul_neg_of_pos_of_neg (inv_pos.2 hs2_pos) (by norm_num : (0 : ℝ) - 1 < 0)]
  exact (isRegular_iff _ _).2 ⟨hfeas, hpos, hdir⟩

/-- Existence of a regular feasible configuration on `singularMinLeaves`. -/
theorem exists_isRegular_singularMinLeaves :
    ∃ β : ConfigSpace treeThree 2, IsRegular singularMinLeaves β :=
  ⟨beta3 !₂[0, -√2 / 2] !₂[0, -1], isRegular_singularMinLeaves_witness⟩

private lemma singularMinLeaves_feasible_coords {β : ConfigSpace treeThree 2}
    (hβ : β ∈ feasibleSet singularMinLeaves) :
    ∃ s ≤ (0 : ℝ),
      β (.left .root) = !₂[0, s] ∧
      dist (β .root) !₂[0, s] + √(1 + s ^ 2) = dist (β .root) !₂[0, 1] ∧
      totalLen singularMinLeaves β =
        dist (β .root) !₂[0, s] + dist (β .root) !₂[0, 1] + 2 * √(1 + s ^ 2) := by
  rw [singularMinLeaves_def, mem_feasibleSet_treeThree_iff] at hβ
  rcases hβ with ⟨hAB, hR⟩
  have hx0 : β (.left .root) 0 = 0 := bisector_vertical_eq_zero one_ne_zero hAB
  set s : ℝ := β (.left .root) 1
  have hX : β (.left .root) = !₂[0, s] := fin2_eq_vec hx0 rfl
  rcases dist_zero_s_sides s with ⟨dXA, dXB, dXC⟩
  rw [hX, dXA] at hR
  have hle_abs : √(1 + s ^ 2) ≤ |1 - s| := by
    have htri := dist_triangle (β .root) !₂[0, s] !₂[0, 1]; linarith [dXC]
  have hs_nonpos : s ≤ 0 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_abs 2
    rw [Real.sq_sqrt (by positivity), sq_abs] at hsq; linarith
  have htot : totalLen singularMinLeaves β =
      dist (β .root) !₂[0, s] + dist (β .root) !₂[0, 1] + 2 * √(1 + s ^ 2) := by
    rw [singularMinLeaves_def, totalLen_treeThree, hX, dXA, dXB]; ring
  exact ⟨s, hs_nonpos, hX, hR, htot⟩

/-- The degenerate tree `beta3 !₂[0, 0] !₂[0, 0]` belongs to `feasibleSet singularMinLeaves`. -/
theorem mem_feasibleSet_singularMinLeaves_zero :
    beta3 !₂[0, 0] !₂[0, 0] ∈ feasibleSet singularMinLeaves := by
  rw [singularMinLeaves_def, mem_feasibleSet_treeThree_iff, beta3_root, beta3_left]
  rcases dist_zero_s_sides 0 with ⟨dA, dB, dC⟩
  simp only [sq, mul_zero, add_zero, Real.sqrt_one, sub_zero, abs_one] at dA dB dC
  rw [dA, dB, dC, dist_self, zero_add]; exact ⟨rfl, rfl⟩

/-- The total length of `beta3 !₂[0, 0] !₂[0, 0]` on `singularMinLeaves` is `3`. -/
theorem totalLen_singularMinLeaves_zero :
    totalLen singularMinLeaves (beta3 !₂[0, 0] !₂[0, 0]) = 3 := by
  rw [singularMinLeaves_def, totalLen_treeThree, beta3_root, beta3_left]
  rcases dist_zero_s_sides 0 with ⟨dA, dB, dC⟩
  simp only [sq, mul_zero, add_zero, Real.sqrt_one, sub_zero, abs_one] at dA dB dC
  rw [dA, dB, dC, dist_self]; norm_num

private lemma singularMinLeaves_root_sum_ge (r : EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hs : s ≤ 0) :
    1 - s ≤ dist r !₂[0, s] + dist r !₂[0, 1] ∧ 1 ≤ √(1 + s ^ 2) := by
  rcases dist_zero_s_sides s with ⟨_, _, dXC⟩
  have h1 : |1 - s| = 1 - s := abs_of_nonneg (by linarith)
  have ht := dist_triangle_left !₂[0, s] !₂[0, 1] r
  exact ⟨by linarith [dXC, h1], Real.one_le_sqrt.2 (by linarith [sq_nonneg s])⟩

/-- Every feasible configuration on `singularMinLeaves` has total length at least `3`. -/
theorem totalLen_ge_three_of_mem_feasibleSet_singularMinLeaves
    {β : ConfigSpace treeThree 2} (hβ : β ∈ feasibleSet singularMinLeaves) :
    3 ≤ totalLen singularMinLeaves β := by
  obtain ⟨s, hs, _, _, htot⟩ := singularMinLeaves_feasible_coords hβ
  obtain ⟨htri, hsqrt_ge⟩ := singularMinLeaves_root_sum_ge (β .root) hs
  linarith

/-- `beta3 !₂[0, 0] !₂[0, 0]` is a global length minimizer on `feasibleSet singularMinLeaves`. -/
theorem isLengthMinimizer_singularMinLeaves :
    IsLengthMinimizer singularMinLeaves (beta3 !₂[0, 0] !₂[0, 0]) := by
  refine ⟨mem_feasibleSet_singularMinLeaves_zero, fun β' hβ' ↦ ?_⟩
  rw [totalLen_singularMinLeaves_zero]
  exact totalLen_ge_three_of_mem_feasibleSet_singularMinLeaves hβ'

/-- Uniqueness of the global length minimizer on `singularMinLeaves`. -/
theorem eq_of_isLengthMinimizer_singularMinLeaves {β : ConfigSpace treeThree 2}
    (hmin : IsLengthMinimizer singularMinLeaves β) :
    β = beta3 !₂[0, 0] !₂[0, 0] := by
  obtain ⟨s, hs, hX, hR, htot⟩ := singularMinLeaves_feasible_coords hmin.1
  have hle : totalLen singularMinLeaves β ≤ 3 := by
    simpa only [totalLen_singularMinLeaves_zero] using
      hmin.2 _ mem_feasibleSet_singularMinLeaves_zero
  obtain ⟨htri, hsqrt_ge⟩ := singularMinLeaves_root_sum_ge (β .root) hs
  have hs0 : s = 0 := by linarith
  subst hs0
  simp only [sq, mul_zero, add_zero, Real.sqrt_one] at hR htot
  have hRX_zero : dist (β .root) !₂[0, 0] = 0 := le_antisymm (by linarith) dist_nonneg
  exact funext (treeThree_inner_elim (dist_eq_zero.1 hRX_zero) hX)

/-- `beta3 !₂[0, 0] !₂[0, 0]` is the unique global length minimizer on `singularMinLeaves`. -/
theorem existsUnique_isLengthMinimizer_singularMinLeaves :
    ∃! β : ConfigSpace treeThree 2, IsLengthMinimizer singularMinLeaves β :=
  ⟨beta3 !₂[0, 0] !₂[0, 0], isLengthMinimizer_singularMinLeaves,
    fun _ hmin ↦ eq_of_isLengthMinimizer_singularMinLeaves hmin⟩

/-- The unique global length minimizer `beta3 !₂[0, 0] !₂[0, 0]` on `singularMinLeaves` is not
regular, since its edge `(.root, false)` has length `0`. -/
theorem not_isRegular_singularMinLeaves_zero :
    ¬ IsRegular singularMinLeaves (beta3 !₂[0, 0] !₂[0, 0]) := by
  intro hreg
  have hpos := ((isRegular_iff _ _).1 hreg).2.1 (.root, false)
  change 0 < dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] at hpos
  rw [dist_self] at hpos; exact lt_irrefl 0 hpos

/-- Nonexistence of stationary points on `singularMinLeaves`: no configuration
`β : ConfigSpace treeThree 2` is a stationary point of `totalLen singularMinLeaves` on
`feasibleSet singularMinLeaves`. -/
theorem not_isStationaryPoint_singularMinLeaves (β : ConfigSpace treeThree 2) :
    ¬ IsStationaryPoint singularMinLeaves β := by
  intro hstat
  obtain ⟨hreg, hzero_fun⟩ := (isStationaryPoint_iff _ _).1 hstat
  obtain ⟨hfeas, hpos, _⟩ := (isRegular_iff _ _).1 hreg
  obtain ⟨s, _, hX, hR, _⟩ := singularMinLeaves_feasible_coords hfeas
  rcases dist_zero_s_sides s with ⟨dXA, dXB, dXC⟩
  obtain ⟨_, hroot_dist⟩ := root_mem_openSegment_children hstat
  have hfl_r : fullPos singularMinLeaves β (leftChild .root) = !₂[0, s] := hX
  have hfr_r : fullPos singularMinLeaves β (rightChild .root) = !₂[0, 1] := rfl
  have hRX_pos : 0 < dist (β .root) !₂[0, s] := by
    have h := hpos (.root, false); rwa [edgeLen_left, hfl_r] at h
  have hs_neg : s < 0 := by
    have hroot_sum : dist (β .root) !₂[0, s] + dist (β .root) !₂[0, 1] =
        dist (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] := by
      simpa only [edgeLen_left, edgeLen_right, hfl_r, hfr_r] using hroot_dist
    have hlt_abs : √(1 + s ^ 2) < |1 - s| := by linarith [dXC]
    have hsq := pow_lt_pow_left₀ hlt_abs (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity), sq_abs] at hsq; linarith
  let i : InnerVertex treeThree := .left .root
  let w₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hsqrt_pos : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have huL_y : uLeft singularMinLeaves β i 1 = s / √(1 + s ^ 2) := by
    rw [uLeft_def, show fullPos singularMinLeaves β (leftChild i) = !₂[-1, 0] from rfl, hX,
      unitDir_def, ← dist_eq_norm, dXA, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have huR_y : uRight singularMinLeaves β i 1 = s / √(1 + s ^ 2) := by
    rw [uRight_def, show fullPos singularMinLeaves β (rightChild i) = !₂[1, 0] from rfl, hX,
      unitDir_def, ← dist_eq_norm, dXB, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  have hw₀ : ⟪uLeft singularMinLeaves β i - uRight singularMinLeaves β i, w₀⟫ = 0 := by
    dsimp only [w₀]; rw [inner_fin2_e2, PiLp.sub_apply, huL_y, huR_y, sub_self]
  let τ := tauH singularMinLeaves β i w₀
  have hzero : fderiv ℝ (totalLen singularMinLeaves) β τ = 0 :=
    hzero_fun τ (tauH_mem_tangentSpace hreg hw₀)
  have hstep_r : rootPathStep .root i = some (false, i) :=
    (rootPathStep_eq_some_iff .root i false i).2 ⟨rfl, Or.inl rfl⟩
  have hinter : ∀ k b c, k ≠ .root → rootPathStep k i = some (b, c) →
      uPlus singularMinLeaves β k b ≠ -uMinus singularMinLeaves β k b := by
    refine treeThree_inner_elim (P := fun k ↦ ∀ b c, k ≠ .root → rootPathStep k i = some (b, c) →
        uPlus singularMinLeaves β k b ≠ -uMinus singularMinLeaves β k b)
      (fun _ _ hk _ ↦ absurd rfl hk) (fun _ _ _ hst ↦ ?_)
    have hlt := innerDepth_lt_of_rootPathStep hst; simp [i] at hlt
  have htot := fderiv_totalLen_tauH hreg (lemma1 hstat) hstep_r hinter hw₀
  simp only [↓reduceIte] at htot
  have hlam_pos : 0 < lambda0 singularMinLeaves β := by
    rw [lambda0_def, ← hroot_dist]; exact add_pos (hpos (.root, false)) (hpos (.root, true))
  have hderiv_lam : fderiv ℝ (lambda0 singularMinLeaves) β τ = -1 := by
    rw [(hasFDerivAt_lambda0 hlam_pos).fderiv]
    simp only [ContinuousLinearMap.comp_apply, sub_apply, innerSL_apply_apply, dFullPos_apply,
      child_true, child_false]
    rw [hfl_r, hfr_r,
      show rightChild (.root : InnerVertex treeThree) = Sum.inr (.right .here) from rfl,
      show leftChild (.root : InnerVertex treeThree) = Sum.inl i from rfl]
    simp only [sub_zero, sub_sub_cancel, show τ i = w₀ from tauH_self singularMinLeaves β i w₀]
    have h1ms_pos : 0 < 1 - s := by linarith
    have hdXC : dist (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] = 1 - s := by
      rw [dXC, abs_of_pos h1ms_pos]
    have hunit : unitDir (!₂[0, s] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] = !₂[0, -1] := by
      rw [unitDir_def, ← dist_eq_norm, hdXC]
      ext k; fin_cases k
      · simp
      · change (1 - s)⁻¹ * (s - 1) = -1; field_simp [h1ms_pos.ne']; ring
    rw [hunit]; dsimp only [w₀]; rw [inner_fin2_e2]; simp
  have huR_w0 : ⟪uRight singularMinLeaves β i, w₀⟫ = s / √(1 + s ^ 2) := by
    dsimp only [w₀]; rw [inner_fin2_e2, huR_y]
  have hdiv_neg : s / √(1 + s ^ 2) < 0 := div_neg_of_neg_of_pos hs_neg hsqrt_pos
  linarith

/-- Packaged phenomenon: there exist 3-leaf coordinates in `ℝ²` for which regular feasible trees
exist and a unique global length minimizer exists, yet no stationary point exists. -/
theorem exists_regular_feasible_minimizer_without_stationaryPoint :
    ∃ leaves : LeafVertex treeThree → EuclideanSpace ℝ (Fin 2),
      (∃ β : ConfigSpace treeThree 2, IsRegular leaves β) ∧
        (∃! β : ConfigSpace treeThree 2, IsLengthMinimizer leaves β) ∧
        (∀ β : ConfigSpace treeThree 2, ¬ IsStationaryPoint leaves β) :=
  ⟨singularMinLeaves, exists_isRegular_singularMinLeaves,
    existsUnique_isLengthMinimizer_singularMinLeaves, not_isStationaryPoint_singularMinLeaves⟩

end SingularMinimizerNoStationary

end Papers.arxiv_2408_11385
