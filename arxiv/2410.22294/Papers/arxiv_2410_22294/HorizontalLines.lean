module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dymond, Vojtěch Kaluža, "Planar
   bilipschitz extension from separated nets", arXiv:2410.22294,
   https://arxiv.org/abs/2410.22294, DOI: https://doi.org/10.1112/jlms.70540. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22294.HorizontalLineGlue

import PaperLib.Analysis.PlanarBiLipschitz.CoarseSurjectivity
import PaperLib.Analysis.Holder.PlanarBiLipschitz.Kovalev
import PaperLib.Analysis.PlanarBiLipschitz.LineSeparation
import PaperLib.Analysis.PlanarBiLipschitz.Switching
import Papers.arxiv_2410_22294.CurveSeparation
import Papers.arxiv_2410_22294.InitialShore

/-!
# Extension to Horizontal Lines (`arXiv:2410.22294`, Section 5)

This module formalizes the single horizontal-line separation extension (`lemma:one_horizontal_line`)
and the full multi-strip horizontal-grid extension theorem (`thm:strips`) from Section 5 of Dymond
and Kaluža (`arXiv:2410.22294`, `2d_p.tex`).

Starting from a symmetrically `L`-bi-Lipschitz map `f : ℤ² → ℝ²`, we construct the piecewise-linear
approximation `μ` on `ℝ`, obtain the `(40 * L)`-bi-Lipschitz initial shore `ξ` via Proposition 1.6
(`exists_initial_red_shore`), verify via coarse surjectivity (`CoarseSurjectivity`) that the upper
and lower far lattice half-planes `ℤ × ℤ_{≥ P}` and `ℤ × ℤ_{≤ -P}` lie in distinct complementary
components of `ξ(ℝ)`, straighten `ξ` to the horizontal axis via Kovalev's line-extension theorem
(`exists_kovalev_straightening`), clear narrow strips around `y = ±R` using simultaneous switching
(`exists_simultaneousSwitch`), separate the red and green lattice points inside `ℝ × [-R, R]` via
Theorem 1.7 (`exists_separating_bilipschitz_curve`), pull the separating curve back through `Υ⁻¹`,
glue with `f` via `symmBiLipschitzOnWith_gluePair_horizShiftLine_zero`, and invoke the multi-strip
reduction (`exists_strips_extension_of_one_horizontal_line`).

## Main declarations

- `Papers.arxiv_2410_22294.exists_one_horizontal_line_extension`: single shifted horizontal line
  extension preserving complementary connected components of `ℤ²`.
- `Papers.arxiv_2410_22294.exists_strips_extension`: simultaneous extension to
  `ℤ² ∪ (ℝ × (T ℤ + 1/2))` partitioning `f(ℤ²)` into pairwise disjoint open connected topological
  strips.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  Section 5 (`2d_p.tex:872`),
  Section 5, Eq. (35) (`2d_p.tex:1002-1004`).

## Formalization Notes

None.
-/

public section

open EuclideanSpace Function Metric PaperLib.EuclideanSpace Set Topology

namespace Papers.arxiv_2410_22294

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_eq (x : R2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma abs_coord_le_norm (x : R2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq]
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private lemma norm_le_add_abs (x : R2) : ‖x‖ ≤ |x 0| + |x 1| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_sq_eq]; nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]

private lemma norm_vec2_zero_left (b : ℝ) : ‖(!₂[(0 : ℝ), b] : R2)‖ = |b| :=
  sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _) |>.mp (by rw [norm_sq_eq]; simp [sq_abs])

private lemma norm_vec2_zero_right (a : ℝ) : ‖(!₂[a, (0 : ℝ)] : R2)‖ = |a| :=
  sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _) |>.mp (by rw [norm_sq_eq]; simp [sq_abs])

private lemma intLattice2_eq_range_pair :
    intLattice2 = range (fun z : ℤ × ℤ ↦ (!₂[(z.1 : ℝ), (z.2 : ℝ)] : R2)) := by
  ext x
  simp only [mem_intLattice2_iff, mem_range, Prod.exists]
  constructor
  · rintro ⟨m, n, h0, h1⟩; exact ⟨m, n, by ext i; fin_cases i <;> simp [h0, h1]⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, rfl, rfl⟩

private lemma intPt_mem_lat (m n : ℤ) : (!₂[(m : ℝ), (n : ℝ)] : R2) ∈ intLattice2 :=
  mem_intLattice2_iff.mpr ⟨m, n, rfl, rfl⟩

private lemma intPt_mem_lat_zero_right (m : ℤ) : (!₂[(m : ℝ), (0 : ℝ)] : R2) ∈ intLattice2 :=
  mem_intLattice2_iff.mpr ⟨m, 0, rfl, by simp⟩

private lemma intPt_mem_lat_zero_left (n : ℤ) : (!₂[(0 : ℝ), (n : ℝ)] : R2) ∈ intLattice2 :=
  mem_intLattice2_iff.mpr ⟨0, n, by simp, rfl⟩

/-- Vertical translation `z ↦ (z 0, z 1 + c)` as an isometric homeomorphism of `ℝ²`. -/
private noncomputable def vShift (c : ℝ) : R2 ≃ₜ R2 where
  toFun z := !₂[z 0, z 1 + c]
  invFun z := !₂[z 0, z 1 - c]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma vShift_apply_zero (c : ℝ) (z : R2) : (vShift c z) 0 = z 0 := rfl

private lemma vShift_apply_one (c : ℝ) (z : R2) : (vShift c z) 1 = z 1 + c := rfl

private lemma vShift_symm_apply_zero (c : ℝ) (z : R2) : ((vShift c).symm z) 0 = z 0 := rfl

private lemma vShift_symm_apply_one (c : ℝ) (z : R2) : ((vShift c).symm z) 1 = z 1 - c := rfl

private lemma isometry_vShift (c : ℝ) : Isometry (vShift c) := by
  rw [isometry_iff_dist_eq]; intro x y
  refine sq_eq_sq₀ dist_nonneg dist_nonneg |>.mp ?_
  rw [dist_eq_norm, dist_eq_norm, norm_sq_eq, norm_sq_eq]; simp [vShift]

private lemma isometry_vShift_symm (c : ℝ) : Isometry (vShift c).symm := by
  rw [isometry_iff_dist_eq]; intro x y
  refine sq_eq_sq₀ dist_nonneg dist_nonneg |>.mp ?_
  rw [dist_eq_norm, dist_eq_norm, norm_sq_eq, norm_sq_eq]
  simp only [PiLp.sub_apply, vShift_symm_apply_zero, vShift_symm_apply_one]; ring

private lemma image_connectedComponentIn_homeomorph (h : R2 ≃ₜ R2) (S : Set R2) (x : R2) :
    h '' connectedComponentIn S x = connectedComponentIn (h '' S) (h x) := by
  by_cases hx : x ∈ S
  · refine Subset.antisymm ?_ ?_
    · exact (isPreconnected_connectedComponentIn.image h
        h.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem h (mem_connectedComponentIn hx))
        (image_mono (connectedComponentIn_subset S x))
    · have hinv : h.symm '' connectedComponentIn (h '' S) (h x) ⊆ connectedComponentIn S x := by
        refine (isPreconnected_connectedComponentIn.image h.symm
          h.symm.continuous.continuousOn).subset_connectedComponentIn ?_ ?_
        · exact ⟨h x, mem_connectedComponentIn (mem_image_of_mem h hx), h.symm_apply_apply x⟩
        · rintro z ⟨w, hw, rfl⟩
          obtain ⟨u, hu, rfl⟩ := connectedComponentIn_subset (h '' S) (h x) hw
          rwa [h.symm_apply_apply]
      intro z hz
      exact ⟨h.symm z, hinv (mem_image_of_mem h.symm hz), h.apply_symm_apply z⟩
  · have hnx : h x ∉ h '' S := fun ⟨u, hu, heq⟩ ↦ hx (h.injective heq ▸ hu)
    rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty hnx, image_empty]

private lemma connectedComponentIn_compl_homeomorph_iff (h : R2 ≃ₜ R2) (A : Set R2) (x y : R2) :
    connectedComponentIn Aᶜ x = connectedComponentIn Aᶜ y ↔
      connectedComponentIn (h '' A)ᶜ (h x) = connectedComponentIn (h '' A)ᶜ (h y) := by
  have hcompl : h '' Aᶜ = (h '' A)ᶜ := by
    ext z; simp only [mem_image, mem_compl_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩; exact hu (h.injective heq ▸ hv)
    · intro hz; exact ⟨h.symm z, fun hmem ↦ hz ⟨h.symm z, hmem, h.apply_symm_apply z⟩,
        h.apply_symm_apply z⟩
  rw [← hcompl, ← image_connectedComponentIn_homeomorph, ← image_connectedComponentIn_homeomorph]
  exact ⟨fun heq ↦ congrArg (h '' ·) heq, fun heq ↦ h.injective.image_injective heq⟩

private lemma same_component_of_step {ξ : ℝ → R2} {f : R2 → R2} {L P : ℝ}
    (hL : 1 ≤ L) (hf : SymmBiLipschitzOnWith L f intLattice2)
    (hfar : ∀ x ∈ intLattice2, P ≤ |x 1| → ∀ t : ℝ, L < ‖f x - ξ t‖)
    {x x' : R2} (hx : x ∈ intLattice2) (hx' : x' ∈ intLattice2)
    (hxP : P ≤ |x 1|) (hstep : ‖x' - x‖ ≤ 1) :
    connectedComponentIn (range ξ)ᶜ (f x) = connectedComponentIn (range ξ)ᶜ (f x') := by
  have hseg : segment ℝ (f x) (f x') ⊆ (range ξ)ᶜ := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ ⟨t, ht⟩
    have hzx : ‖(a • f x + b • f x') - f x‖ ≤ L := by
      have hsub : (a • f x + b • f x') - f x = b • (f x' - f x) := by
        have ha' : a = 1 - b := by linarith
        rw [ha']; module
      rw [hsub, norm_smul, Real.norm_of_nonneg hb]
      have hff : ‖f x' - f x‖ ≤ L := by
        have h1 := (symmBiLipschitzOnWith_iff_norm.mp hf).2 hx' hx
        exact h1.2.trans (mul_le_of_le_one_right (by linarith) hstep)
      have hb1 : b ≤ 1 := by linarith
      calc b * ‖f x' - f x‖ ≤ 1 * L := mul_le_mul hb1 hff (norm_nonneg _) zero_le_one
        _ = L := one_mul L
    have hlt := hfar x hx hxP t
    rw [norm_sub_rev, ht] at hlt
    linarith
  have hmem : f x' ∈ connectedComponentIn (range ξ)ᶜ (f x) :=
    (convex_segment (f x) (f x')).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ (f x) (f x')) hseg (right_mem_segment ℝ (f x) (f x'))
  exact connectedComponentIn_eq hmem

/-- Straightening the initial shore `ξ` so that `Φ(ξ(t)) = (t, 0)`, the upper far lattice
`ℤ × ℤ_{≥ P}` maps into the open upper half-plane, the lower far lattice `ℤ × ℤ_{≤ -P}` maps into
the open lower half-plane, and the middle band `ℤ × (ℤ ∩ [-P, P])` lands inside `ℝ × [-R, R]`. -/
private lemma exists_straightened_shore {L : ℝ} (hL : 1 ≤ L)
    {f : R2 → R2} (hf : SymmBiLipschitzOnWith L f intLattice2) :
    let P : ℝ := 100 * L ^ 6
    let R : ℝ := 2 * 10 ^ 7 * L ^ 8
    ∃ (ξ : ℝ → R2) (Φ : R2 ≃ₜ R2),
      SymmBiLipschitzWith (40 * L) ξ ∧
      (∀ i : ℤ, ‖ξ i - f !₂[(i : ℝ), 0]‖ ≤ 8 * L ^ 5) ∧
      SymmBiLipschitzWith (10 ^ 5 * L) Φ ∧
      SymmBiLipschitzWith (10 ^ 5 * L) Φ.symm ∧
      (∀ t : ℝ, Φ (ξ t) = !₂[t, 0]) ∧
      (∀ m n : ℤ, P ≤ (n : ℝ) → 0 < (Φ (f !₂[(m : ℝ), (n : ℝ)])) 1) ∧
      (∀ m n : ℤ, (n : ℝ) ≤ -P → (Φ (f !₂[(m : ℝ), (n : ℝ)])) 1 < 0) ∧
      (∀ m n : ℤ, |(n : ℝ)| ≤ P → |(Φ (f !₂[(m : ℝ), (n : ℝ)])) 1| ≤ R) := by
  dsimp only
  set P : ℝ := 100 * L ^ 6
  set R : ℝ := 2 * 10 ^ 7 * L ^ 8
  have hL_pos : 0 < L := by linarith
  have hL1_5 : L ≤ L ^ 5 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 5 := pow_le_pow_right₀ hL (by decide)
  have hL5_7 : L ^ 5 ≤ L ^ 7 := pow_le_pow_right₀ hL (by decide)
  -- Step 1: Construct `μ` and initial shore `ξ`.
  have hg_lip : ∀ m n : ℤ, ‖f !₂[(m : ℝ), 0] - f !₂[(n : ℝ), 0]‖ ≤ L * |(m : ℝ) - (n : ℝ)| := by
    intro m n
    have h := (symmBiLipschitzOnWith_iff_norm.mp hf).2
      (intPt_mem_lat_zero_right m) (intPt_mem_lat_zero_right n)
    have hd : ‖(!₂[(m : ℝ), 0] : R2) - !₂[(n : ℝ), 0]‖ = |(m : ℝ) - (n : ℝ)| := by
      rw [show (!₂[(m : ℝ), 0] : R2) - !₂[(n : ℝ), 0] = !₂[(m : ℝ) - (n : ℝ), 0] by
        ext i; fin_cases i <;> simp, norm_vec2_zero_right]
    simpa only [hd] using h.2
  obtain ⟨μ, hμ_int, hμ_lip⟩ := piecewiseLinear_int_extension hg_lip
  have hμ_bi : SymmBiLipschitzOnWith L μ (range ((↑) : ℤ → ℝ)) := by
    rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨hL_pos, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rw [hμ_int m, hμ_int n]
    have h := (symmBiLipschitzOnWith_iff_norm.mp hf).2
      (intPt_mem_lat_zero_right m) (intPt_mem_lat_zero_right n)
    have hd : ‖(!₂[(m : ℝ), 0] : R2) - !₂[(n : ℝ), 0]‖ = ‖(m : ℝ) - (n : ℝ)‖ := by
      rw [show (!₂[(m : ℝ), 0] : R2) - !₂[(n : ℝ), 0] = !₂[(m : ℝ) - (n : ℝ), 0] by
        ext i; fin_cases i <;> simp, norm_vec2_zero_right, Real.norm_eq_abs]
    simpa only [hd] using h
  obtain ⟨ξ, hξ_bi, hξ_close⟩ := exists_initial_red_shore hL hμ_lip hμ_bi
  have hξ_lat : ∀ i : ℤ, ‖ξ i - f !₂[(i : ℝ), 0]‖ ≤ 8 * L ^ 5 := fun i ↦ by
    rw [norm_sub_rev, ← hμ_int i]; exact hξ_close i
  -- Step 2: Distance bound `‖f x - ξ t‖ ≥ 50 * L ^ 5 > L` whenever `|x 1| ≥ P`.
  have hfar : ∀ x ∈ intLattice2, P ≤ |x 1| → ∀ t : ℝ, L < ‖f x - ξ t‖ := by
    intro x hx hxP t
    let m : ℤ := ⌊t⌋
    have htm : |t - (m : ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith [Int.floor_le t], by linarith [Int.lt_floor_add_one t]⟩
    have h1 : P ≤ ‖x - !₂[(m : ℝ), 0]‖ := by
      have hcoord : |x 1| ≤ ‖x - !₂[(m : ℝ), 0]‖ := by
        simpa [PiLp.sub_apply] using abs_coord_le_norm (x - !₂[(m : ℝ), 0]) 1
      exact hxP.trans hcoord
    have h2 : P / L ≤ ‖f x - f !₂[(m : ℝ), 0]‖ := by
      have hlo := (symmBiLipschitzOnWith_iff_norm.mp hf).2 hx (intPt_mem_lat_zero_right m)
      rw [div_eq_inv_mul]; exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hlo.1
    have h3 : ‖ξ t - ξ m‖ ≤ 40 * L := by
      have hhi := (symmBiLipschitzWith_iff_norm.mp hξ_bi).2 t (m : ℝ)
      rw [Real.norm_eq_abs] at hhi
      exact hhi.2.trans (mul_le_of_le_one_right (by positivity) htm)
    have h4 : ‖ξ m - f !₂[(m : ℝ), 0]‖ ≤ 8 * L ^ 5 := hξ_lat m
    have htri : ‖f x - f !₂[(m : ℝ), 0]‖ ≤
        ‖f x - ξ t‖ + ‖ξ t - ξ m‖ + ‖ξ m - f !₂[(m : ℝ), 0]‖ := by
      have ha := norm_sub_le_norm_sub_add_norm_sub (f x) (ξ t) (f !₂[(m : ℝ), 0])
      have hb := norm_sub_le_norm_sub_add_norm_sub (ξ t) (ξ m) (f !₂[(m : ℝ), 0])
      linarith
    have hPL : P / L = 100 * L ^ 5 := by dsimp only [P]; field_simp [hL_pos.ne']
    linarith
  -- Step 3: Connected components of `(range ξ)ᶜ` and constancy on `ℤ × ℤ_{≥ P}` / `ℤ × ℤ_{≤ -P}`.
  obtain ⟨_, _, W₁, W₂, _, _, hO₁, hO₂, hC₁, hC₂, _, _, _, _, hD₁₂, hU₁₂, _, _⟩ :=
    EuclideanSpace.exists_compl_components_of_symmBiLipschitzWith hξ_bi
  have hcomp_eq : ∀ z ∈ (range ξ)ᶜ,
      connectedComponentIn (range ξ)ᶜ z = W₁ ∨ connectedComponentIn (range ξ)ᶜ z = W₂ := by
    intro z hz
    rcases (hU₁₂.symm ▸ hz) with hz₁ | hz₂
    · left; exact subset_antisymm
        (isPreconnected_connectedComponentIn.subset_left_of_subset_union hO₁ hO₂ hD₁₂
          (hU₁₂ ▸ connectedComponentIn_subset _ _) ⟨z, mem_connectedComponentIn hz, hz₁⟩)
        (hC₁.isPreconnected.subset_connectedComponentIn hz₁ (hU₁₂ ▸ subset_union_left))
    · right; exact subset_antisymm
        (isPreconnected_connectedComponentIn.subset_left_of_subset_union hO₂ hO₁ hD₁₂.symm
          (by rw [union_comm, hU₁₂]; exact connectedComponentIn_subset _ _)
          ⟨z, mem_connectedComponentIn hz, hz₂⟩)
        (hC₂.isPreconnected.subset_connectedComponentIn hz₂ (hU₁₂ ▸ subset_union_right))
  let N : ℤ := ⌈P⌉
  have hPN : P ≤ (N : ℝ) := Int.le_ceil P
  have hP_pos : 0 < P := by positivity
  have hstep_eq : ∀ (m₁ n₁ m₂ n₂ : ℤ), P ≤ |(n₁ : ℝ)| → |m₂ - m₁| + |n₂ - n₁| ≤ 1 →
      connectedComponentIn (range ξ)ᶜ (f !₂[(m₁ : ℝ), (n₁ : ℝ)]) =
        connectedComponentIn (range ξ)ᶜ (f !₂[(m₂ : ℝ), (n₂ : ℝ)]) := by
    intro m₁ n₁ m₂ n₂ hn₁ h1
    refine same_component_of_step hL hf hfar (intPt_mem_lat m₁ n₁) (intPt_mem_lat m₂ n₂) hn₁ ?_
    refine (norm_le_add_abs _).trans ?_
    have h1R : |(m₂ : ℝ) - (m₁ : ℝ)| + |(n₂ : ℝ) - (n₁ : ℝ)| ≤ 1 := by exact_mod_cast h1
    simpa [PiLp.sub_apply] using h1R
  have htop_const : ∀ m n : ℤ, P ≤ (n : ℝ) →
      connectedComponentIn (range ξ)ᶜ (f !₂[(m : ℝ), (n : ℝ)]) =
        connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), (N : ℝ)]) := by
    have hvert : ∀ k : ℕ, connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), ((N + k : ℤ) : ℝ)]) =
        connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), (N : ℝ)]) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hP' : P ≤ |((N + k : ℤ) : ℝ)| :=
          le_trans (by push_cast; linarith) (le_abs_self _)
        rw [← ih]
        have hs := hstep_eq 0 (N + k) 0 (N + ↑(k + 1)) hP'
          (by rw [sub_self, abs_zero, zero_add]; push_cast
              rw [show N + ((k : ℤ) + 1) - (N + k) = 1 by ring]; norm_num)
        simpa only [Int.cast_zero] using hs.symm
    have hhoriz : ∀ (n : ℤ), P ≤ (n : ℝ) → ∀ m : ℤ,
        connectedComponentIn (range ξ)ᶜ (f !₂[(m : ℝ), (n : ℝ)]) =
          connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), (n : ℝ)]) := by
      intro n hn m
      have hPn : P ≤ |(n : ℝ)| := hn.trans (le_abs_self _)
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [← ih]
        have hs := hstep_eq (k : ℤ) n ((k : ℤ) + 1) n hPn
          (by rw [sub_self, abs_zero, add_zero, add_sub_cancel_left]; norm_num)
        simpa only [Int.cast_add, Int.cast_one] using hs.symm
      | pred k ih =>
        rw [← ih]
        have hs := hstep_eq (-(k : ℤ)) n (-(k : ℤ) - 1) n hPn (by
          rw [sub_self, abs_zero, add_zero, show -(k : ℤ) - 1 - -(k : ℤ) = -1 by ring]; norm_num)
        simpa only [Int.cast_sub, Int.cast_neg, Int.cast_one] using hs.symm
    intro m n hn
    have hNn : N ≤ n := Int.ceil_le.mpr hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = N + k := ⟨(n - N).toNat, by omega⟩
    rw [hhoriz (N + k) hn m, hvert k]
  have hbot_const : ∀ m n : ℤ, (n : ℝ) ≤ -P →
      connectedComponentIn (range ξ)ᶜ (f !₂[(m : ℝ), (n : ℝ)]) =
        connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), ((-N : ℤ) : ℝ)]) := by
    have hvert : ∀ k : ℕ, connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), ((-N - k : ℤ) : ℝ)]) =
        connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), ((-N : ℤ) : ℝ)]) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hP' : P ≤ |((-N - k : ℤ) : ℝ)| :=
          le_trans (by push_cast; linarith) (neg_le_abs _)
        rw [← ih]
        have hs := hstep_eq 0 (-N - k) 0 (-N - ↑(k + 1)) hP'
          (by rw [sub_self, abs_zero, zero_add]; push_cast
              rw [show -N - ((k : ℤ) + 1) - (-N - k) = -1 by ring]; norm_num)
        simpa only [Int.cast_zero] using hs.symm
    have hhoriz : ∀ (n : ℤ), (n : ℝ) ≤ -P → ∀ m : ℤ,
        connectedComponentIn (range ξ)ᶜ (f !₂[(m : ℝ), (n : ℝ)]) =
          connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), (n : ℝ)]) := by
      intro n hn m
      have hPn : P ≤ |(n : ℝ)| := (by linarith : P ≤ -(n : ℝ)).trans (neg_le_abs _)
      induction m using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [← ih]
        have hs := hstep_eq (k : ℤ) n ((k : ℤ) + 1) n hPn
          (by rw [sub_self, abs_zero, add_zero, add_sub_cancel_left]; norm_num)
        simpa only [Int.cast_add, Int.cast_one] using hs.symm
      | pred k ih =>
        rw [← ih]
        have hs := hstep_eq (-(k : ℤ)) n (-(k : ℤ) - 1) n hPn (by
          rw [sub_self, abs_zero, add_zero, show -(k : ℤ) - 1 - -(k : ℤ) = -1 by ring]; norm_num)
        simpa only [Int.cast_sub, Int.cast_neg, Int.cast_one] using hs.symm
    intro m n hn
    have hNn : n ≤ -N := by
      have : N ≤ -n := Int.ceil_le.mpr (by push_cast; linarith)
      omega
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -N - k := ⟨(-N - n).toNat, by omega⟩
    rw [hhoriz (-N - k) hn m, hvert k]
  let W_plus := connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), (N : ℝ)])
  let W_minus := connectedComponentIn (range ξ)ᶜ (f !₂[(0 : ℝ), ((-N : ℤ) : ℝ)])
  have htop_not_rng : f !₂[(0 : ℝ), (N : ℝ)] ∈ (range ξ)ᶜ := by
    rintro ⟨t, ht⟩
    have hlt := hfar !₂[(0 : ℝ), (N : ℝ)] (intPt_mem_lat_zero_left N)
      (by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact hPN.trans (le_abs_self _)) t
    rw [ht, sub_self, norm_zero] at hlt; linarith
  have hbot_not_rng : f !₂[(0 : ℝ), ((-N : ℤ) : ℝ)] ∈ (range ξ)ᶜ := by
    rintro ⟨t, ht⟩
    have hlt := hfar !₂[(0 : ℝ), ((-N : ℤ) : ℝ)] (intPt_mem_lat_zero_left (-N))
      (by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg, abs_neg]
          exact hPN.trans (le_abs_self _)) t
    rw [ht, sub_self, norm_zero] at hlt; linarith
  have hband_bound : ∀ (Ψ : R2 ≃ₜ R2), SymmBiLipschitzWith (10 ^ 5 * L) Ψ →
      (∀ t : ℝ, Ψ (ξ t) = !₂[t, 0]) →
      ∀ m n : ℤ, |(n : ℝ)| ≤ P → |(Ψ (f !₂[(m : ℝ), (n : ℝ)])) 1| ≤ R := by
    intro Ψ hΨ hΨ_line m n hmn
    have h1 : |(Ψ (f !₂[(m : ℝ), (n : ℝ)])) 1| ≤ ‖Ψ (f !₂[(m : ℝ), (n : ℝ)]) - Ψ (ξ m)‖ := by
      simpa [PiLp.sub_apply, hΨ_line m] using
        abs_coord_le_norm (Ψ (f !₂[(m : ℝ), (n : ℝ)]) - Ψ (ξ m)) 1
    have h2 : ‖Ψ (f !₂[(m : ℝ), (n : ℝ)]) - Ψ (ξ m)‖ ≤
        (10 ^ 5 * L) * ‖f !₂[(m : ℝ), (n : ℝ)] - ξ m‖ :=
      ((symmBiLipschitzWith_iff_norm.mp hΨ).2 _ _).2
    have h3 : ‖f !₂[(m : ℝ), (n : ℝ)] - f !₂[(m : ℝ), 0]‖ ≤ L * P := by
      have hf' := ((symmBiLipschitzOnWith_iff_norm.mp hf).2
        (intPt_mem_lat m n) (intPt_mem_lat_zero_right m)).2
      have hd : ‖(!₂[(m : ℝ), (n : ℝ)] : R2) - !₂[(m : ℝ), 0]‖ = |(n : ℝ)| := by
        rw [show (!₂[(m : ℝ), (n : ℝ)] : R2) - !₂[(m : ℝ), 0] = !₂[0, (n : ℝ)] by
          ext i; fin_cases i <;> simp, norm_vec2_zero_left]
      rw [hd] at hf'
      exact hf'.trans (mul_le_mul_of_nonneg_left hmn hL_pos.le)
    have h4 : ‖f !₂[(m : ℝ), (n : ℝ)] - ξ m‖ ≤ L * P + 8 * L ^ 5 := by
      have htri := norm_sub_le_norm_sub_add_norm_sub
        (f !₂[(m : ℝ), (n : ℝ)]) (f !₂[(m : ℝ), 0]) (ξ m)
      rw [norm_sub_rev (f !₂[(m : ℝ), 0])] at htri
      linarith [hξ_lat m]
    have h5 : (10 ^ 5 * L) * (L * P + 8 * L ^ 5) ≤ R := by
      dsimp only [P, R]
      have h6 : L ^ 6 ≤ L ^ 8 := pow_le_pow_right₀ hL (by decide)
      nlinarith
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans h5))
  -- Step 4: Prove `W_plus ≠ W_minus` via coarse surjectivity (`CoarseSurjectivity`).
  have hW_ne : W_plus ≠ W_minus := by
    intro heq
    obtain ⟨Φ₀, hΦ₀_bi, -, hΦ₀_line, hΦ₀_m, hΦ₀_p⟩ :=
      exists_kovalev_straightening hξ_bi hC₁ hC₂ hU₁₂
    have hΦ₀_105 : SymmBiLipschitzWith (10 ^ 5 * L) Φ₀ :=
      hΦ₀_bi.mono (by linarith)
    have hΦ₀f_bi : SymmBiLipschitzOnWith (L * (10 ^ 5 * L)) (Φ₀ ∘ f)
        (range (fun z : ℤ × ℤ ↦ (!₂[(z.1 : ℝ), (z.2 : ℝ)] : R2))) := by
      rw [← intLattice2_eq_range_pair]
      exact (hΦ₀_105.symmBiLipschitzOnWith _).comp hf (mapsTo_image f intLattice2)
    have hmem_top : ∀ m n : ℤ, P ≤ (n : ℝ) → f !₂[(m : ℝ), (n : ℝ)] ∈ W_plus := by
      intro m n hn
      have hnot : f !₂[(m : ℝ), (n : ℝ)] ∈ (range ξ)ᶜ := by
        rintro ⟨t, ht⟩
        have hlt := hfar !₂[(m : ℝ), (n : ℝ)] (intPt_mem_lat m n)
          (by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
              exact hn.trans (le_abs_self _)) t
        rw [ht, sub_self, norm_zero] at hlt; linarith
      rw [show W_plus = connectedComponentIn (range ξ)ᶜ (f !₂[(m : ℝ), (n : ℝ)]) from
        (htop_const m n hn).symm]
      exact mem_connectedComponentIn hnot
    have hmem_bot : ∀ m n : ℤ, (n : ℝ) ≤ -P → f !₂[(m : ℝ), (n : ℝ)] ∈ W_plus := by
      intro m n hn
      have hnot : f !₂[(m : ℝ), (n : ℝ)] ∈ (range ξ)ᶜ := by
        rintro ⟨t, ht⟩
        have hlt := hfar !₂[(m : ℝ), (n : ℝ)] (intPt_mem_lat m n)
          (by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
              exact (by linarith : P ≤ -(n : ℝ)).trans (neg_le_abs _)) t
        rw [ht, sub_self, norm_zero] at hlt; linarith
      rw [heq, show W_minus = connectedComponentIn (range ξ)ᶜ (f !₂[(m : ℝ), (n : ℝ)]) from
        (hbot_const m n hn).symm]
      exact mem_connectedComponentIn hnot
    rcases hcomp_eq _ htop_not_rng with hW1 | hW2
    · refine not_image_intLattice_subset_lowerHalfPlane hΦ₀f_bi R fun m n ↦ ?_
      change (Φ₀ (f !₂[(m : ℝ), (n : ℝ)])) 1 ≤ R
      by_cases h1 : P ≤ (n : ℝ)
      · have hlt : (Φ₀ (f !₂[(m : ℝ), (n : ℝ)])) 1 < 0 :=
          mem_planarLowerHalfPlane_iff.mp (hΦ₀_m ▸ mem_image_of_mem Φ₀ (hW1 ▸ hmem_top m n h1))
        linarith [show (0 : ℝ) < R by positivity]
      · by_cases h2 : (n : ℝ) ≤ -P
        · have hlt : (Φ₀ (f !₂[(m : ℝ), (n : ℝ)])) 1 < 0 :=
            mem_planarLowerHalfPlane_iff.mp (hΦ₀_m ▸ mem_image_of_mem Φ₀ (hW1 ▸ hmem_bot m n h2))
          linarith [show (0 : ℝ) < R by positivity]
        · exact (abs_le.mp (hband_bound Φ₀ hΦ₀_105 hΦ₀_line m n
            (abs_le.mpr ⟨by linarith, by linarith⟩))).2
    · refine not_image_intLattice_subset_upperHalfPlane hΦ₀f_bi (-R) fun m n ↦ ?_
      change -R ≤ (Φ₀ (f !₂[(m : ℝ), (n : ℝ)])) 1
      by_cases h1 : P ≤ (n : ℝ)
      · have hgt : 0 < (Φ₀ (f !₂[(m : ℝ), (n : ℝ)])) 1 :=
          mem_planarUpperHalfPlane_iff.mp (hΦ₀_p ▸ mem_image_of_mem Φ₀ (hW2 ▸ hmem_top m n h1))
        linarith [show (0 : ℝ) < R by positivity]
      · by_cases h2 : (n : ℝ) ≤ -P
        · have hgt : 0 < (Φ₀ (f !₂[(m : ℝ), (n : ℝ)])) 1 :=
            mem_planarUpperHalfPlane_iff.mp (hΦ₀_p ▸ mem_image_of_mem Φ₀ (hW2 ▸ hmem_bot m n h2))
          linarith [show (0 : ℝ) < R by positivity]
        · exact (abs_le.mp (hband_bound Φ₀ hΦ₀_105 hΦ₀_line m n
            (abs_le.mpr ⟨by linarith, by linarith⟩))).1
  -- Step 5: Straighten `ξ` with `W_minus ↦ planarLowerHalfPlane`, `W_plus ↦ planarUpperHalfPlane`.
  have hW_pair : IsConnected W_minus ∧ IsConnected W_plus ∧ W_minus ∪ W_plus = (range ξ)ᶜ := by
    rcases hcomp_eq _ hbot_not_rng with hbm | hbm <;> rcases hcomp_eq _ htop_not_rng with htp | htp
    · exact (hW_ne (htp.trans hbm.symm)).elim
    · exact ⟨by dsimp only [W_minus]; rw [hbm]; exact hC₁,
        by dsimp only [W_plus]; rw [htp]; exact hC₂,
        by dsimp only [W_minus, W_plus]; rw [hbm, htp, hU₁₂]⟩
    · exact ⟨by dsimp only [W_minus]; rw [hbm]; exact hC₂,
        by dsimp only [W_plus]; rw [htp]; exact hC₁,
        by dsimp only [W_minus, W_plus]; rw [hbm, htp, union_comm, hU₁₂]⟩
    · exact (hW_ne (htp.trans hbm.symm)).elim
  obtain ⟨Φ, hΦ_bi, hΦs_bi, hΦ_line, hΦ_m, hΦ_p⟩ :=
    exists_kovalev_straightening hξ_bi hW_pair.1 hW_pair.2.1 hW_pair.2.2
  have hΦ_105 : SymmBiLipschitzWith (10 ^ 5 * L) Φ := hΦ_bi.mono (by linarith)
  have hΦs_105 : SymmBiLipschitzWith (10 ^ 5 * L) Φ.symm := hΦs_bi.mono (by linarith)
  refine ⟨ξ, Φ, hξ_bi, hξ_lat, hΦ_105, hΦs_105, hΦ_line, ?_, ?_, hband_bound Φ hΦ_105 hΦ_line⟩
  · intro m n hn
    have hnot : f !₂[(m : ℝ), (n : ℝ)] ∈ (range ξ)ᶜ := by
      rintro ⟨t, ht⟩
      have hlt := hfar !₂[(m : ℝ), (n : ℝ)] (intPt_mem_lat m n)
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
            exact hn.trans (le_abs_self _)) t
      rw [ht, sub_self, norm_zero] at hlt; linarith
    have hmem : f !₂[(m : ℝ), (n : ℝ)] ∈ W_plus := by
      dsimp only [W_plus]; rw [← htop_const m n hn]; exact mem_connectedComponentIn hnot
    exact mem_planarUpperHalfPlane_iff.mp (hΦ_p ▸ mem_image_of_mem Φ hmem)
  · intro m n hn
    have hnot : f !₂[(m : ℝ), (n : ℝ)] ∈ (range ξ)ᶜ := by
      rintro ⟨t, ht⟩
      have hlt := hfar !₂[(m : ℝ), (n : ℝ)] (intPt_mem_lat m n)
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
            exact (by linarith : P ≤ -(n : ℝ)).trans (neg_le_abs _)) t
      rw [ht, sub_self, norm_zero] at hlt; linarith
    have hmem : f !₂[(m : ℝ), (n : ℝ)] ∈ W_minus := by
      dsimp only [W_minus]; rw [← hbot_const m n hn]; exact mem_connectedComponentIn hnot
    exact mem_planarLowerHalfPlane_iff.mp (hΦ_m ▸ mem_image_of_mem Φ hmem)

/-- Simultaneous switching perturbation clearing the thin strips `(-R - η/5, -R + η/5)` and
`(R - η/5, R + η/5)` around `y = ±R` while preserving the horizontal axis, sign splits, and
`[-R, R]` containment. -/
private lemma exists_boundary_clearing_switch {L : ℝ} (hL : 1 ≤ L)
    {f : R2 → R2} (hf : SymmBiLipschitzOnWith L f intLattice2)
    {Φ : R2 ≃ₜ R2} (hΦ : SymmBiLipschitzWith (10 ^ 5 * L) Φ) :
    let R : ℝ := 2 * 10 ^ 7 * L ^ 8
    let η : ℝ := 1 / (10 ^ 6 * L ^ 2)
    ∃ Γ : R2 ≃ₜ R2,
      SymmBiLipschitzWith 16 Γ ∧
      SymmBiLipschitzWith 16 Γ.symm ∧
      (∀ t : ℝ, Γ !₂[t, 0] = !₂[t, 0]) ∧
      (∀ x ∈ intLattice2, ‖Γ (Φ (f x)) - Φ (f x)‖ ≤ η / 5) ∧
      (∀ x ∈ intLattice2, 0 < (Φ (f x)) 1 → 0 < (Γ (Φ (f x))) 1) ∧
      (∀ x ∈ intLattice2, (Φ (f x)) 1 < 0 → (Γ (Φ (f x))) 1 < 0) ∧
      (∀ x ∈ intLattice2, |(Φ (f x)) 1| ≤ R → |(Γ (Φ (f x))) 1| ≤ R) ∧
      (∀ x ∈ intLattice2,
        (-R + η / 5 ≤ (Γ (Φ (f x))) 1 ∧ (Γ (Φ (f x))) 1 ≤ R - η / 5) ∨
        (Γ (Φ (f x))) 1 ≤ -R - η / 5 ∨ R + η / 5 ≤ (Γ (Φ (f x))) 1) := by
  dsimp only
  set R : ℝ := 2 * 10 ^ 7 * L ^ 8
  set η : ℝ := 1 / (10 ^ 6 * L ^ 2)
  have hL_pos : 0 < L := by linarith
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 10 ^ 6 := by
    dsimp only [η]
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hR_ge : (2 : ℝ) * 10 ^ 7 ≤ R := by
    dsimp only [R]; nlinarith [one_le_pow₀ hL (n := 8)]
  let X₀ : Set R2 := (Φ ∘ f) '' intLattice2
  let y : R2 → R2 := fun z ↦
    if (-R ≤ z 1 ∧ z 1 ≤ -R + η / 5) ∨ (R < z 1 ∧ z 1 ≤ R + η / 5) then z + !₂[0, η / 5]
    else if (-R - η / 5 ≤ z 1 ∧ z 1 < -R) ∨ (R - η / 5 ≤ z 1 ∧ z 1 ≤ R) then z - !₂[0, η / 5]
    else z
  let r : R2 → ℝ := fun _ ↦ η / 10
  have hy_norm : ∀ z : R2, (y z = z ∧ ‖y z - z‖ = 0) ∨ ‖y z - z‖ = η / 5 := by
    intro z; dsimp only [y]; split_ifs
    · right; rw [add_sub_cancel_left, norm_vec2_zero_left, abs_of_pos (by positivity)]
    · right; rw [sub_sub_cancel_left, norm_neg, norm_vec2_zero_left, abs_of_pos (by positivity)]
    · left; exact ⟨rfl, by simp⟩
  have hy_le : ∀ z : R2, ‖y z - z‖ ≤ η / 5 := fun z ↦ by
    rcases hy_norm z with ⟨_, h0⟩ | h1 <;> linarith
  have hX₀_sep : IsSeparatedBy (10 * η) X₀ := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg (Φ ∘ f) h)
    have hx_ge : (1 : ℝ) ≤ ‖x₁ - x₂‖ := by
      obtain ⟨m₁, n₁, hx₁0, hx₁1⟩ := mem_intLattice2_iff.mp hx₁
      obtain ⟨m₂, n₂, hx₂0, hx₂1⟩ := mem_intLattice2_iff.mp hx₂
      have hne_z : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
        by_contra hall; push Not at hall
        exact hx_ne (by ext i; fin_cases i <;> simp [hx₁0, hx₁1, hx₂0, hx₂1, hall.1, hall.2])
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [norm_sq_eq]; simp only [PiLp.sub_apply, hx₁0, hx₁1, hx₂0, hx₂1]
      rcases hne_z with hm | hn
      · have h1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
          exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr hm))
        nlinarith [sq_abs ((m₁ : ℝ) - (m₂ : ℝ)), sq_nonneg ((n₁ : ℝ) - (n₂ : ℝ))]
      · have h1 : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
          exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr hn))
        nlinarith [sq_abs ((n₁ : ℝ) - (n₂ : ℝ)), sq_nonneg ((m₁ : ℝ) - (m₂ : ℝ))]
    have hf_lo := ((symmBiLipschitzOnWith_iff_norm.mp hf).2 hx₁ hx₂).1
    have hΦ_lo := ((symmBiLipschitzWith_iff_norm.mp hΦ).2 (f x₁) (f x₂)).1
    rw [dist_eq_norm]; change 10 * η ≤ ‖Φ (f x₁) - Φ (f x₂)‖
    have h10η : 10 * η = (10 ^ 5 * L)⁻¹ * (L⁻¹ * 1) := by
      dsimp only [η]; field_simp [hL_pos.ne']
    rw [h10η]
    calc (10 ^ 5 * L)⁻¹ * (L⁻¹ * 1) ≤ (10 ^ 5 * L)⁻¹ * (L⁻¹ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hx_ge (by positivity)) (by positivity)
      _ ≤ (10 ^ 5 * L)⁻¹ * ‖f x₁ - f x₂‖ := mul_le_mul_of_nonneg_left hf_lo (by positivity)
      _ ≤ ‖Φ (f x₁) - Φ (f x₂)‖ := hΦ_lo
  have hdisj : X₀.PairwiseDisjoint (fun z ↦ segmentThickening z (y z) (r z)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    change Disjoint (segmentThickening z₁ (y z₁) (r z₁)) (segmentThickening z₂ (y z₂) (r z₂))
    rw [Set.disjoint_left]; intro p hp₁ hp₂
    have h1 : dist p z₁ < 3 * η / 10 := by
      have hb := segmentThickening_subset_ball_left z₁ (y z₁) (r z₁) hp₁
      rw [mem_ball] at hb
      have hnorm : ‖y z₁ - z₁‖ = dist (y z₁) z₁ := (dist_eq_norm _ _).symm
      rw [dist_comm] at hnorm
      linarith [hy_le z₁, show r z₁ = η / 10 from rfl]
    have h2 : dist p z₂ < 3 * η / 10 := by
      have hb := segmentThickening_subset_ball_left z₂ (y z₂) (r z₂) hp₂
      rw [mem_ball] at hb
      have hnorm : ‖y z₂ - z₂‖ = dist (y z₂) z₂ := (dist_eq_norm _ _).symm
      rw [dist_comm] at hnorm
      linarith [hy_le z₂, show r z₂ = η / 10 from rfl]
    have htri := dist_triangle_left z₁ z₂ p
    have hsep := hX₀_sep hz₁ hz₂ hne
    linarith
  obtain ⟨Γ, hΓ_bi, hΓs_bi, hΓ_swap, -, hΓ_fix, -⟩ :=
    exists_simultaneousSwitch (X := X₀) (y := y) (r := r) (M := 16)
      (fun _ _ ↦ by dsimp only [r]; positivity) hdisj
      (fun z _ hne ↦ by
        rcases hy_norm z with ⟨heq, _⟩ | h1
        · exact (hne heq).elim
        · dsimp only [r]; rw [h1]; linarith)
      (by norm_num)
      (fun z _ hne ↦ by
        rcases hy_norm z with ⟨heq, _⟩ | h1
        · exact (hne heq).elim
        · dsimp only [r]; rw [h1]; field_simp [hη_pos.ne']; norm_num)
  refine ⟨Γ, hΓ_bi, hΓs_bi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    refine hΓ_fix !₂[t, 0] fun hmem ↦ ?_
    obtain ⟨z, ⟨-, hne⟩, hp⟩ := mem_iUnion₂.mp hmem
    have hb := segmentThickening_subset_ball_left z (y z) (r z) hp
    rw [mem_ball, dist_eq_norm] at hb
    have hz1_far : R - η / 5 ≤ |z 1| := by
      dsimp only [y] at hne
      by_contra hlt; push Not at hlt
      have habs := abs_lt.mp hlt
      have h1 : ¬ ((-R ≤ z 1 ∧ z 1 ≤ -R + η / 5) ∨ (R < z 1 ∧ z 1 ≤ R + η / 5)) := by
        rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
      have h2 : ¬ ((-R - η / 5 ≤ z 1 ∧ z 1 < -R) ∨ (R - η / 5 ≤ z 1 ∧ z 1 ≤ R)) := by
        rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
      exact hne (by rw [ite_eq_right h1, ite_eq_right h2])
    have hc1 : |z 1| ≤ ‖(!₂[t, 0] : R2) - z‖ := by
      simpa [PiLp.sub_apply] using abs_coord_le_norm ((!₂[t, 0] : R2) - z) 1
    have hnorm : dist (y z) z = ‖y z - z‖ := dist_eq_norm _ _
    rw [dist_comm] at hnorm
    linarith [hy_le z, show r z = η / 10 from rfl]
  · intro x hx
    rw [(hΓ_swap (Φ (f x)) (mem_image_of_mem (Φ ∘ f) hx)).1]; exact hy_le _
  · intro x hx hpos
    rw [(hΓ_swap (Φ (f x)) (mem_image_of_mem (Φ ∘ f) hx)).1]
    dsimp only [y]; split_ifs with h1 h2
    · simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    · exact hpos
  · intro x hx hneg
    rw [(hΓ_swap (Φ (f x)) (mem_image_of_mem (Φ ∘ f) hx)).1]
    dsimp only [y]; split_ifs with h1 h2
    · simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    · simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
    · exact hneg
  · intro x hx habs
    rw [(hΓ_swap (Φ (f x)) (mem_image_of_mem (Φ ∘ f) hx)).1]
    have hle := abs_le.mp habs
    dsimp only [y]; split_ifs with h1 h2
    · simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
      · linarith
    · simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases h2 with ⟨_, h⟩ | ⟨h, _⟩
      · linarith
      · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact habs
  · intro x hx
    rw [(hΓ_swap (Φ (f x)) (mem_image_of_mem (Φ ∘ f) hx)).1]
    set z := Φ (f x)
    dsimp only [y]; split_ifs with h1 h2
    · simp only [PiLp.add_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inr (by linarith))
    · simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl ⟨by linarith, by linarith⟩
    · rcases not_or.mp h1 with ⟨hA, hB⟩
      rcases not_or.mp h2 with ⟨hC, hD⟩
      by_cases hlo : z 1 < -R - η / 5
      · exact Or.inr (Or.inl hlo.le)
      · by_cases hhi : R + η / 5 < z 1
        · exact Or.inr (Or.inr hhi.le)
        · push Not at hlo hhi
          refine Or.inl ⟨?_, ?_⟩
          · by_contra h
            exact (lt_or_ge (z 1) (-R)).elim
              (fun h' ↦ hC ⟨hlo, h'⟩) (fun h' ↦ hA ⟨h', by linarith⟩)
          · by_contra h
            exact (le_or_gt (z 1) R).elim
              (fun h' ↦ hD ⟨by linarith, h'⟩) (fun h' ↦ hB ⟨h', hhi⟩)

/-- Base case `k = 0` of Lemma `lemma:one_horizontal_line`: extends `f` on `ℤ²` to
`ℤ² ∪ (ℝ × {1/2})` with constants `10 ^ 39 * L ^ 15` (total) and `10 ^ 24 * L ^ 11` (on the line)
while preserving complementary connected components of `ℤ²`. -/
private lemma exists_one_horizontal_line_zero {L : ℝ} (hL : 1 ≤ L)
    {f : R2 → R2} (hf : SymmBiLipschitzOnWith L f intLattice2) :
    ∃ F : R2 → R2,
      SymmBiLipschitzOnWith (10 ^ 39 * L ^ 15) F (intLattice2 ∪ horizShiftLine 0) ∧
      EqOn F f intLattice2 ∧
      SymmBiLipschitzOnWith (10 ^ 24 * L ^ 11) F (horizShiftLine 0) ∧
      ∀ x ∈ intLattice2, ∀ y ∈ intLattice2,
        (connectedComponentIn (horizShiftLine 0)ᶜ x =
            connectedComponentIn (horizShiftLine 0)ᶜ y ↔
          connectedComponentIn (F '' horizShiftLine 0)ᶜ (f x) =
            connectedComponentIn (F '' horizShiftLine 0)ᶜ (f y)) := by
  set P : ℝ := 100 * L ^ 6
  set R : ℝ := 2 * 10 ^ 7 * L ^ 8
  set η : ℝ := 1 / (10 ^ 6 * L ^ 2)
  set s : ℝ := η / 5
  set w : ℝ := 2 * R
  have hL_pos : 0 < L := by linarith
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have : η ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    dsimp only [s]; linarith
  have hw1 : 1 ≤ w := by dsimp only [w, R]; nlinarith [one_le_pow₀ hL (n := 8)]
  obtain ⟨ξ, Φ, -, hξ_lat, hΦ_bi, hΦs_bi, hΦ_line, hΦ_pos, hΦ_neg, hΦ_band⟩ :=
    exists_straightened_shore hL hf
  obtain ⟨Γ, hΓ_bi, hΓs_bi, hΓ_line, hΓ_disp, hΓ_pos, hΓ_neg, hΓ_band, hΓ_clear⟩ :=
    exists_boundary_clearing_switch hL hf hΦ_bi
  let Υ : R2 ≃ₜ R2 := Φ.trans Γ
  have hΥ_bi : SymmBiLipschitzWith (16 * 10 ^ 5 * L) Υ := by
    have hcomp := hΓ_bi.comp hΦ_bi
    rw [show (10 ^ 5 * L) * 16 = 16 * 10 ^ 5 * L by ring] at hcomp
    exact hcomp
  have hΥs_bi : SymmBiLipschitzWith (16 * 10 ^ 5 * L) Υ.symm := by
    have hcomp := hΦs_bi.comp hΓs_bi
    rw [show (16 : ℝ) * (10 ^ 5 * L) = 16 * 10 ^ 5 * L by ring] at hcomp
    exact hcomp
  have hΥ_line : ∀ t : ℝ, Υ (ξ t) = !₂[t, 0] := fun t ↦ by
    change Γ (Φ (ξ t)) = !₂[t, 0]; rw [hΦ_line t, hΓ_line t]
  have hΥ_pos : ∀ m n : ℤ, P ≤ (n : ℝ) → 0 < (Υ (f !₂[(m : ℝ), (n : ℝ)])) 1 := fun m n hn ↦
    hΓ_pos _ (intPt_mem_lat m n) (hΦ_pos m n hn)
  have hΥ_neg : ∀ m n : ℤ, (n : ℝ) ≤ -P → (Υ (f !₂[(m : ℝ), (n : ℝ)])) 1 < 0 := fun m n hn ↦
    hΓ_neg _ (intPt_mem_lat m n) (hΦ_neg m n hn)
  have hΥ_band : ∀ m n : ℤ, |(n : ℝ)| ≤ P → |(Υ (f !₂[(m : ℝ), (n : ℝ)])) 1| ≤ R := fun m n hn ↦
    hΓ_band _ (intPt_mem_lat m n) (hΦ_band m n hn)
  -- Separation of `Υ(f(ℤ²))` by `s = η / 5`.
  have hΥf_sep : IsSeparatedBy s ((Υ ∘ f) '' intLattice2) := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hne
    have hx_ne : x₁ ≠ x₂ := fun h ↦ hne (congrArg (Υ ∘ f) h)
    have hΦ_sep : 10 * η ≤ ‖Φ (f x₁) - Φ (f x₂)‖ := by
      have hx_ge : (1 : ℝ) ≤ ‖x₁ - x₂‖ := by
        obtain ⟨m₁, n₁, hx₁0, hx₁1⟩ := mem_intLattice2_iff.mp hx₁
        obtain ⟨m₂, n₂, hx₂0, hx₂1⟩ := mem_intLattice2_iff.mp hx₂
        have hne_z : m₁ ≠ m₂ ∨ n₁ ≠ n₂ := by
          by_contra hall; push Not at hall
          exact hx_ne (by ext i; fin_cases i <;> simp [hx₁0, hx₁1, hx₂0, hx₂1, hall.1, hall.2])
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [norm_sq_eq]; simp only [PiLp.sub_apply, hx₁0, hx₁1, hx₂0, hx₂1]
        rcases hne_z with hm | hn
        · have h1 : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
            exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr hm))
          nlinarith [sq_abs ((m₁ : ℝ) - (m₂ : ℝ)), sq_nonneg ((n₁ : ℝ) - (n₂ : ℝ))]
        · have h1 : (1 : ℝ) ≤ |(n₁ : ℝ) - (n₂ : ℝ)| := by
            exact_mod_cast (Int.one_le_abs (sub_ne_zero.mpr hn))
          nlinarith [sq_abs ((n₁ : ℝ) - (n₂ : ℝ)), sq_nonneg ((m₁ : ℝ) - (m₂ : ℝ))]
      have hf_lo := ((symmBiLipschitzOnWith_iff_norm.mp hf).2 hx₁ hx₂).1
      have hΦ_lo := ((symmBiLipschitzWith_iff_norm.mp hΦ_bi).2 (f x₁) (f x₂)).1
      have h10η : 10 * η = (10 ^ 5 * L)⁻¹ * (L⁻¹ * 1) := by
        dsimp only [η]; field_simp [hL_pos.ne']
      rw [h10η]
      calc (10 ^ 5 * L)⁻¹ * (L⁻¹ * 1) ≤ (10 ^ 5 * L)⁻¹ * (L⁻¹ * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_ge (by positivity))
              (by positivity)
        _ ≤ (10 ^ 5 * L)⁻¹ * ‖f x₁ - f x₂‖ := mul_le_mul_of_nonneg_left hf_lo (by positivity)
        _ ≤ ‖Φ (f x₁) - Φ (f x₂)‖ := hΦ_lo
    have hd1 : ‖Γ (Φ (f x₁)) - Φ (f x₁)‖ ≤ η / 5 := hΓ_disp x₁ hx₁
    have hd2 : ‖Γ (Φ (f x₂)) - Φ (f x₂)‖ ≤ η / 5 := hΓ_disp x₂ hx₂
    rw [dist_eq_norm]; change s ≤ ‖Γ (Φ (f x₁)) - Γ (Φ (f x₂))‖
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (Φ (f x₁)) (Γ (Φ (f x₁))) (Φ (f x₂))
    have htri2 := norm_sub_le_norm_sub_add_norm_sub (Γ (Φ (f x₁))) (Γ (Φ (f x₂))) (Φ (f x₂))
    rw [norm_sub_rev (Φ (f x₁)) (Γ (Φ (f x₁)))] at htri1
    have hη_pos : 0 < η := by positivity
    dsimp only [s]; linarith
  -- Shift vertically by `+R` and apply `exists_separating_bilipschitz_curve` (Theorem 1.6).
  let X : Set R2 := vShift R '' ((Υ ∘ f) '' intLattice2 ∩ {z | -R ≤ z 1 ∧ z 1 ≤ R})
  let Y : Set R2 := vShift R ''
    ((Υ ∘ f) '' {z ∈ intLattice2 | z 1 ≤ 0} ∩ {z | -R ≤ z 1 ∧ z 1 ≤ R})
  have hYX : Y ⊆ X :=
    image_mono (inter_subset_inter_left _ (image_mono fun _ h ↦ h.1))
  have hX_strip : X ⊆ {z : R2 | s ≤ z 1 ∧ z 1 ≤ w - s} := by
    rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, hlo, hhi⟩, rfl⟩
    change -R ≤ (Υ (f x)) 1 at hlo
    change (Υ (f x)) 1 ≤ R at hhi
    change s ≤ (Υ (f x)) 1 + R ∧ (Υ (f x)) 1 + R ≤ 2 * R - s
    have hcl : (-R + η / 5 ≤ (Υ (f x)) 1 ∧ (Υ (f x)) 1 ≤ R - η / 5) ∨
        (Υ (f x)) 1 ≤ -R - η / 5 ∨ R + η / 5 ≤ (Υ (f x)) 1 := hΓ_clear x hx
    rcases hcl with ⟨ha, hb⟩ | ha | hb
    · exact ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
    · linarith [show (0 : ℝ) < η / 5 by positivity]
    · linarith [show (0 : ℝ) < η / 5 by positivity]
  have hX_sep : IsSeparatedBy s X := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hne
    rw [(isometry_vShift R).dist_eq]
    exact hΥf_sep hp₁.1 hp₂.1 fun h ↦ hne (congrArg (vShift R) h)
  obtain ⟨γ₀, hγ₀_bi, hγ₀_strip, hγ₀_away, hW₀_p, hW₀_m, hD₀, hU₀, hY₀, hXY₀⟩ :=
    exists_separating_bilipschitz_curve hs0 hs1 hw1 hX_strip hX_sep hYX
  let γ : ℝ → R2 := fun t ↦ (vShift R).symm (γ₀ t)
  have hγ_bi_raw : SymmBiLipschitzWith (1200 * w / s) γ := by
    have hinv : SymmBiLipschitzWith 1 (vShift R).symm :=
      (isometry_vShift_symm R).symmBiLipschitzWith
    have hcomp := hinv.comp hγ₀_bi
    rw [mul_one] at hcomp
    exact hcomp
  have hγ_bi : SymmBiLipschitzWith ((1 / 4) * 10 ^ 18 * L ^ 10) γ := by
    refine hγ_bi_raw.mono ?_
    have hcalc : 1200 * w / s = 24 * 10 ^ 16 * L ^ 10 := by
      dsimp only [w, R, s, η]; field_simp [hL_pos.ne']; ring
    rw [hcalc]; nlinarith [pow_pos hL_pos 10]
  have hγ_coords : ∀ t : ℝ, |γ t 0 - t| ≤ s / 4 ∧ |γ t 1| ≤ R := fun t ↦ by
    obtain ⟨h0, h1, h2⟩ := hγ₀_strip t
    have hγ1 : γ t 1 = γ₀ t 1 - R := vShift_symm_apply_one R (γ₀ t)
    exact ⟨h0, abs_le.mpr ⟨by rw [hγ1]; linarith, by rw [hγ1]; dsimp only [w] at h2; linarith⟩⟩
  have hγ_away : ∀ t : ℝ, ∀ x ∈ intLattice2, 4 / (10 ^ 9 * L ^ 2) ≤ dist (Υ (f x)) (γ t) := by
    intro t x hx
    have h4 : 4 / (10 ^ 9 * L ^ 2) = 2 * s / 100 := by
      dsimp only [s, η]; field_simp [hL_pos.ne']; ring
    rw [h4]
    by_cases hband : -R ≤ (Υ (f x)) 1 ∧ (Υ (f x)) 1 ≤ R
    · have hmemX : vShift R (Υ (f x)) ∈ X :=
        ⟨Υ (f x), ⟨⟨x, hx, rfl⟩, hband⟩, rfl⟩
      have hdist := hγ₀_away t _ hmemX
      have heq : dist (vShift R (Υ (f x))) (γ₀ t) = dist (Υ (f x)) (γ t) := by
        have hγ0 : γ₀ t = vShift R (γ t) := ((vShift R).apply_symm_apply (γ₀ t)).symm
        rw [hγ0, (isometry_vShift R).dist_eq]
      exact heq ▸ hdist
    · have hcl : (-R + η / 5 ≤ (Υ (f x)) 1 ∧ (Υ (f x)) 1 ≤ R - η / 5) ∨
          (Υ (f x)) 1 ≤ -R - η / 5 ∨ R + η / 5 ≤ (Υ (f x)) 1 := hΓ_clear x hx
      have hη5_pos : 0 < η / 5 := by positivity
      rcases hcl with ⟨ha, hb⟩ | ha | hb
      · exact (hband ⟨by linarith, by linarith⟩).elim
      · have h1 := abs_coord_le_norm (Υ (f x) - γ t) 1
        have h2 := (abs_le.mp (hγ_coords t).2).1
        rw [dist_eq_norm]; simp only [PiLp.sub_apply] at h1
        have h3 : s ≤ |(Υ (f x)) 1 - γ t 1| := by
          rw [abs_of_nonpos (by linarith)]; dsimp only [s]; linarith
        linarith
      · have h1 := abs_coord_le_norm (Υ (f x) - γ t) 1
        have h2 := (abs_le.mp (hγ_coords t).2).2
        rw [dist_eq_norm]; simp only [PiLp.sub_apply] at h1
        have h3 : s ≤ |(Υ (f x)) 1 - γ t 1| := by
          rw [abs_of_nonneg (by linarith)]; dsimp only [s]; linarith
        linarith
  -- Pull back `γ` via `Υ.symm` and glue with `f` on `ℤ² ∪ horizShiftLine 0`.
  let γ' : ℝ → R2 := fun t ↦ Υ.symm (γ t)
  let M : ℝ := 10 ^ 24 * L ^ 11
  let K : ℝ := 10 ^ 14 * L ^ 9
  let θ : ℝ := 1 / (10 ^ 15 * L ^ 3)
  have hγ'_bi : SymmBiLipschitzWith M γ' := by
    refine (hΥs_bi.comp hγ_bi).mono ?_
    dsimp only [M]; nlinarith [pow_pos hL_pos 11]
  have hγ'_sep : ∀ t : ℝ, ∀ x ∈ intLattice2, θ ≤ ‖γ' t - f x‖ := by
    intro t x hx
    have h1 := ((symmBiLipschitzWith_iff_norm.mp hΥ_bi).2 (γ' t) (f x)).2
    have h2 : Υ (γ' t) = γ t := Υ.apply_symm_apply (γ t)
    rw [h2, norm_sub_rev (γ t)] at h1
    have h3 : 4 / (10 ^ 9 * L ^ 2) ≤ (16 * 10 ^ 5 * L) * ‖γ' t - f x‖ := by
      rw [← dist_eq_norm]; exact (hγ_away t x hx).trans h1
    have h4 : θ * (16 * 10 ^ 5 * L) ≤ 4 / (10 ^ 9 * L ^ 2) := by
      dsimp only [θ]; field_simp [hL_pos.ne']; norm_num
    nlinarith [show (0 : ℝ) < 16 * 10 ^ 5 * L by positivity]
  have hγ'_close : ∀ i : ℤ, ‖γ' (i : ℝ) - f !₂[(i : ℝ), 0]‖ ≤ K := by
    intro i
    have htri := norm_sub_le_norm_sub_add_norm_sub (γ' i) (ξ i) (f !₂[(i : ℝ), 0])
    have hξ_eq : ξ i = Υ.symm !₂[(i : ℝ), 0] := by
      rw [← hΥ_line i, Υ.symm_apply_apply]
    have h1 : ‖γ' i - ξ i‖ ≤ (16 * 10 ^ 5 * L) * (|γ i 0 - i| + |γ i 1|) := by
      rw [hξ_eq]
      have hbi := ((symmBiLipschitzWith_iff_norm.mp hΥs_bi).2 (γ i) !₂[(i : ℝ), 0]).2
      have hnorm : ‖γ i - !₂[(i : ℝ), 0]‖ ≤ |γ i 0 - i| + |γ i 1| := by
        simpa [PiLp.sub_apply] using norm_le_add_abs (γ i - !₂[(i : ℝ), 0])
      exact hbi.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
    have hc := hγ_coords i
    have h2 : |γ i 0 - i| + |γ i 1| ≤ 1 + R := by linarith [hc.1, hc.2]
    have h3 : (16 * 10 ^ 5 * L) * (1 + R) + 8 * L ^ 5 ≤ K := by
      dsimp only [R, K]
      have hL1 : L ≤ L ^ 9 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 9 := pow_le_pow_right₀ hL (by decide)
      have hL5 : L ^ 5 ≤ L ^ 9 := pow_le_pow_right₀ hL (by decide)
      nlinarith
    linarith [hξ_lat i, mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * 10 ^ 5 * L)]
  have hLK : L ≤ K := by
    dsimp only [K]
    have hL1 : L ≤ L ^ 9 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 9 := pow_le_pow_right₀ hL (by decide)
    nlinarith
  have hMK : 10 * K ≤ M := by
    dsimp only [K, M]
    have hL9 : L ^ 9 ≤ L ^ 11 := pow_le_pow_right₀ hL (by decide)
    nlinarith [pow_pos hL_pos 9]
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 / 10 := by
    dsimp only [θ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [one_le_pow₀ hL (n := 3)]
  let F : R2 → R2 := gluePair intLattice2 f (fun z ↦ γ' (z 0))
  have hF_all : SymmBiLipschitzOnWith (10 ^ 39 * L ^ 15) F (intLattice2 ∪ horizShiftLine 0) := by
    have hconst : M * L / θ = 10 ^ 39 * L ^ 15 := by
      dsimp only [M, θ]; field_simp [hL_pos.ne']
    rw [← hconst]
    exact symmBiLipschitzOnWith_gluePair_horizShiftLine_zero hL hLK hMK hθ0 hθ1 hf hγ'_bi
      hγ'_close hγ'_sep
  have hF_eq : EqOn F f intLattice2 := eqOn_gluePair_left intLattice2 f _
  have hF_line_eq : ∀ z ∈ horizShiftLine 0, F z = γ' (z 0) := fun z hz ↦
    gluePair_of_notMem_left fun hlat ↦
      disjoint_left.mp (disjoint_intLattice2_horizShiftLine 0) hlat hz
  have hF_line : SymmBiLipschitzOnWith (10 ^ 24 * L ^ 11) F (horizShiftLine 0) := by
    rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨by positivity, fun x hx y hy ↦ ?_⟩
    rw [hF_line_eq x hx, hF_line_eq y hy]
    have hxy : ‖x - y‖ = ‖x 0 - y 0‖ := by
      have h1x : x 1 = 1 / 2 := by simpa using mem_horizShiftLine_iff.mp hx
      have h1y : y 1 = 1 / 2 := by simpa using mem_horizShiftLine_iff.mp hy
      rw [show x - y = !₂[x 0 - y 0, 0] by ext i; fin_cases i <;> simp [h1x, h1y],
        norm_vec2_zero_right, Real.norm_eq_abs]
    simpa only [hxy] using (symmBiLipschitzWith_iff_norm.mp hγ'_bi).2 (x 0) (y 0)
  have hF_img : F '' horizShiftLine 0 = range γ' := by
    ext p; simp only [mem_image, mem_range]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z 0, (hF_line_eq z hz).symm⟩
    · rintro ⟨t, rfl⟩
      have hmem : (!₂[t, 1 / 2] : R2) ∈ horizShiftLine 0 := by simp [mem_horizShiftLine_iff]
      exact ⟨!₂[t, 1 / 2], hmem, hF_line_eq _ hmem⟩
  -- Connected-component separation via `Ψ := Υ.trans (vShift R)` mapping `range γ'` to `range γ₀`.
  let Ψ : R2 ≃ₜ R2 := Υ.trans (vShift R)
  have hΨ_img : Ψ '' (F '' horizShiftLine 0) = range γ₀ := by
    rw [hF_img]; ext p; simp only [mem_image, mem_range, Ψ, Homeomorph.trans_apply]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, by dsimp only [γ', γ]; rw [Υ.apply_symm_apply, (vShift R).apply_symm_apply]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨γ' t, ⟨t, rfl⟩, by
        dsimp only [γ', γ]; rw [Υ.apply_symm_apply, (vShift R).apply_symm_apply]⟩
  let W_plus₀ := connectedComponentIn (range γ₀)ᶜ !₂[0, w + 1]
  let W_minus₀ := connectedComponentIn (range γ₀)ᶜ !₂[0, -1]
  have hW_ne₀ : W_minus₀ ≠ W_plus₀ := fun heq ↦ by
    have hmem : (!₂[0, -1] : R2) ∈ W_minus₀ := hW₀_m (by simp)
    have hmem' : (!₂[0, -1] : R2) ∈ W_plus₀ := heq ▸ hmem
    exact disjoint_left.mp hD₀ hmem hmem'
  have hside : ∀ x ∈ intLattice2,
      (x 1 ≤ 0 → Ψ (f x) ∈ W_minus₀) ∧ (1 ≤ x 1 → Ψ (f x) ∈ W_plus₀) := by
    intro x hx
    obtain ⟨m, n, hx0, hx1⟩ := mem_intLattice2_iff.mp hx
    have hx_eq : x = !₂[(m : ℝ), (n : ℝ)] := by ext i; fin_cases i <;> simp [hx0, hx1]
    constructor
    · intro hle0
      by_cases hband : -R ≤ (Υ (f x)) 1 ∧ (Υ (f x)) 1 ≤ R
      · exact hY₀ ⟨Υ (f x), ⟨⟨x, ⟨hx, hle0⟩, rfl⟩, hband⟩, rfl⟩
      · have hn_le : (n : ℝ) ≤ -P := by
          by_contra hgt; push Not at hgt
          have hP' : |(n : ℝ)| ≤ P := abs_le.mpr ⟨by linarith, by rw [hx1] at hle0; linarith⟩
          exact hband (abs_le.mp (hx_eq ▸ hΥ_band m n hP'))
        have hneg : (Υ (f x)) 1 < 0 := hx_eq ▸ hΥ_neg m n hn_le
        have hlt_mR : (Υ (f x)) 1 < -R := by
          by_contra hge; exact hband ⟨not_lt.mp hge, by linarith [show (0 : ℝ) < R by positivity]⟩
        exact hW₀_m (by change (Υ (f x)) 1 + R < 0; linarith)
    · intro hge1
      by_cases hband : -R ≤ (Υ (f x)) 1 ∧ (Υ (f x)) 1 ≤ R
      · refine hXY₀ ⟨⟨Υ (f x), ⟨⟨x, hx, rfl⟩, hband⟩, rfl⟩, ?_⟩
        rintro ⟨_, ⟨⟨x', ⟨hx', hx'0⟩, heq'⟩, -⟩, hsh⟩
        have heq_f : f x' = f x := Υ.injective (heq'.trans ((vShift R).injective hsh))
        have hxx : x' = x := hf.injOn hx' hx heq_f
        linarith [hxx ▸ hx'0]
      · have hn_ge : P ≤ (n : ℝ) := by
          by_contra hlt; push Not at hlt
          have hP' : |(n : ℝ)| ≤ P := abs_le.mpr ⟨by rw [hx1] at hge1; linarith, by linarith⟩
          exact hband (abs_le.mp (hx_eq ▸ hΥ_band m n hP'))
        have hpos : 0 < (Υ (f x)) 1 := hx_eq ▸ hΥ_pos m n hn_ge
        have hgt_R : R < (Υ (f x)) 1 := by
          by_contra hle; exact hband ⟨by linarith [show (0 : ℝ) < R by positivity], not_lt.mp hle⟩
        exact hW₀_p (by change 2 * R < (Υ (f x)) 1 + R; linarith)
  refine ⟨F, hF_all, hF_eq, hF_line, fun x hx y hy ↦ ?_⟩
  rw [connectedComponentIn_compl_horizShiftLine_eq_iff_of_mem_intLattice2 hx hy,
    connectedComponentIn_compl_homeomorph_iff Ψ (F '' horizShiftLine 0) (f x) (f y), hΨ_img]
  obtain ⟨mx, nx, -, hx1⟩ := mem_intLattice2_iff.mp hx
  obtain ⟨my, ny, -, hy1⟩ := mem_intLattice2_iff.mp hy
  have hx_cases : (x 1 < (0 : ℤ) + 1 / 2 ∧ x 1 ≤ 0) ∨ ((0 : ℤ) + 1 / 2 < x 1 ∧ 1 ≤ x 1) := by
    rw [hx1]; rcases le_or_gt nx 0 with h | h
    · left; exact ⟨by push_cast; linarith [show (nx : ℝ) ≤ 0 by exact_mod_cast h],
        by exact_mod_cast h⟩
    · right; have h1 : (1 : ℝ) ≤ (nx : ℝ) := by exact_mod_cast (by omega : 1 ≤ nx)
      exact ⟨by push_cast; linarith, h1⟩
  have hy_cases : (y 1 < (0 : ℤ) + 1 / 2 ∧ y 1 ≤ 0) ∨ ((0 : ℤ) + 1 / 2 < y 1 ∧ 1 ≤ y 1) := by
    rw [hy1]; rcases le_or_gt ny 0 with h | h
    · left; exact ⟨by push_cast; linarith [show (ny : ℝ) ≤ 0 by exact_mod_cast h],
        by exact_mod_cast h⟩
    · right; have h1 : (1 : ℝ) ≤ (ny : ℝ) := by exact_mod_cast (by omega : 1 ≤ ny)
      exact ⟨by push_cast; linarith, h1⟩
  rcases hx_cases with ⟨hxl, hx0⟩ | ⟨hxg, hx1'⟩ <;> rcases hy_cases with ⟨hyl, hy0⟩ | ⟨hyg, hy1'⟩
  · have hcx : connectedComponentIn (range γ₀)ᶜ (Ψ (f x)) = W_minus₀ :=
      (connectedComponentIn_eq ((hside x hx).1 hx0)).symm
    have hcy : connectedComponentIn (range γ₀)ᶜ (Ψ (f y)) = W_minus₀ :=
      (connectedComponentIn_eq ((hside y hy).1 hy0)).symm
    rw [hcx, hcy]; exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inl ⟨hxl, hyl⟩⟩
  · have hcx : connectedComponentIn (range γ₀)ᶜ (Ψ (f x)) = W_minus₀ :=
      (connectedComponentIn_eq ((hside x hx).1 hx0)).symm
    have hcy : connectedComponentIn (range γ₀)ᶜ (Ψ (f y)) = W_plus₀ :=
      (connectedComponentIn_eq ((hside y hy).2 hy1')).symm
    rw [hcx, hcy]
    exact ⟨fun h ↦ by rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> linarith, fun h ↦ (hW_ne₀ h).elim⟩
  · have hcx : connectedComponentIn (range γ₀)ᶜ (Ψ (f x)) = W_plus₀ :=
      (connectedComponentIn_eq ((hside x hx).2 hx1')).symm
    have hcy : connectedComponentIn (range γ₀)ᶜ (Ψ (f y)) = W_minus₀ :=
      (connectedComponentIn_eq ((hside y hy).1 hy0)).symm
    rw [hcx, hcy]
    exact ⟨fun h ↦ by rcases h with ⟨h, -⟩ | ⟨-, h⟩ <;> linarith, fun h ↦ (hW_ne₀ h.symm).elim⟩
  · have hcx : connectedComponentIn (range γ₀)ᶜ (Ψ (f x)) = W_plus₀ :=
      (connectedComponentIn_eq ((hside x hx).2 hx1')).symm
    have hcy : connectedComponentIn (range γ₀)ᶜ (Ψ (f y)) = W_plus₀ :=
      (connectedComponentIn_eq ((hside y hy).2 hy1')).symm
    rw [hcx, hcy]; exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inr ⟨hxg, hyg⟩⟩

/-- **Single horizontal line extension**. For `L ≥ 1`,
`k : ℤ`, and any symmetrically `L`-bi-Lipschitz mapping `f : ℝ² → ℝ²` on `ℤ²`, there exists an
extension `F` on `ℤ² ∪ (ℝ × {k + 1/2})` that is `(10 ^ 39 * L ^ 15)`-bi-Lipschitz on
`ℤ² ∪ (ℝ × {k + 1/2})`, `(10 ^ 24 * L ^ 11)`-bi-Lipschitz on `ℝ × {k + 1/2}`, agrees with `f` on
`ℤ²`, and satisfies that `x, y ∈ ℤ²` lie in the same connected component of `(ℝ × {k + 1/2})ᶜ` if
and only if `f x` and `f y` lie in the same connected component of `(F '' (ℝ × {k + 1/2}))ᶜ`. -/
theorem exists_one_horizontal_line_extension {L : ℝ} (hL : 1 ≤ L) (k : ℤ)
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f intLattice2) :
    ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzOnWith (10 ^ 39 * L ^ 15) F (intLattice2 ∪ horizShiftLine k) ∧
      EqOn F f intLattice2 ∧
      SymmBiLipschitzOnWith (10 ^ 24 * L ^ 11) F (horizShiftLine k) ∧
      ∀ x ∈ intLattice2, ∀ y ∈ intLattice2,
        (connectedComponentIn (horizShiftLine k)ᶜ x =
            connectedComponentIn (horizShiftLine k)ᶜ y ↔
          connectedComponentIn (F '' horizShiftLine k)ᶜ (f x) =
            connectedComponentIn (F '' horizShiftLine k)ᶜ (f y)) := by
  let τ : R2 ≃ₜ R2 := vShift (k : ℝ)
  have hτ_iso : Isometry τ := isometry_vShift (k : ℝ)
  have hτs_iso : Isometry τ.symm := isometry_vShift_symm (k : ℝ)
  have hτ_lat : MapsTo τ intLattice2 intLattice2 := by
    intro z hz; obtain ⟨m, n, h0, h1⟩ := mem_intLattice2_iff.mp hz
    exact mem_intLattice2_iff.mpr ⟨m, n + k, by simp [τ, vShift, h0],
      by simp [τ, vShift, h1]⟩
  have hτs_lat : MapsTo τ.symm intLattice2 intLattice2 := by
    intro z hz; obtain ⟨m, n, h0, h1⟩ := mem_intLattice2_iff.mp hz
    exact mem_intLattice2_iff.mpr ⟨m, n - k, by simp [τ, vShift, h0],
      by simp [τ, vShift, h1]⟩
  have hτs_line : MapsTo τ.symm (horizShiftLine k) (horizShiftLine 0) := by
    intro z hz; rw [mem_horizShiftLine_iff] at hz ⊢
    simp [τ, vShift, hz]
  have hf₀ : SymmBiLipschitzOnWith L (f ∘ τ) intLattice2 := by
    simpa [mul_one] using hf.comp (hτ_iso.symmBiLipschitzOnWith intLattice2) hτ_lat
  obtain ⟨F₀, hF₀_all, hF₀_eq, hF₀_line, hF₀_comp⟩ := exists_one_horizontal_line_zero hL hf₀
  let F : R2 → R2 := F₀ ∘ τ.symm
  have hF_all : SymmBiLipschitzOnWith (10 ^ 39 * L ^ 15) F (intLattice2 ∪ horizShiftLine k) := by
    simpa [mul_one] using hF₀_all.comp
      (hτs_iso.symmBiLipschitzOnWith (intLattice2 ∪ horizShiftLine k))
      (fun z hz ↦ hz.elim (fun h ↦ Or.inl (hτs_lat h)) (fun h ↦ Or.inr (hτs_line h)))
  have hF_eq : EqOn F f intLattice2 := fun z hz ↦ by
    change F₀ (τ.symm z) = f z
    rw [hF₀_eq (hτs_lat hz)]; exact congrArg f (τ.apply_symm_apply z)
  have hF_line : SymmBiLipschitzOnWith (10 ^ 24 * L ^ 11) F (horizShiftLine k) := by
    simpa [mul_one] using hF₀_line.comp (hτs_iso.symmBiLipschitzOnWith (horizShiftLine k)) hτs_line
  have himg_eq : F '' horizShiftLine k = F₀ '' horizShiftLine 0 := by
    have hτs_img : τ.symm '' horizShiftLine k = horizShiftLine 0 := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; exact hτs_line hw
      · intro hz; refine ⟨τ z, ?_, τ.symm_apply_apply z⟩
        rw [mem_horizShiftLine_iff] at hz ⊢; simp [τ, vShift, hz]; linarith
    change (F₀ ∘ τ.symm) '' horizShiftLine k = _
    rw [image_comp, hτs_img]
  refine ⟨F, hF_all, hF_eq, hF_line, fun x hx y hy ↦ ?_⟩
  rw [himg_eq, connectedComponentIn_compl_horizShiftLine_eq_iff_of_mem_intLattice2 hx hy]
  have hcomp := hF₀_comp (τ.symm x) (hτs_lat hx) (τ.symm y) (hτs_lat hy)
  rw [connectedComponentIn_compl_horizShiftLine_eq_iff_of_mem_intLattice2
    (hτs_lat hx) (hτs_lat hy)] at hcomp
  have hfx : (f ∘ τ) (τ.symm x) = f x := congrArg f (τ.apply_symm_apply x)
  have hfy : (f ∘ τ) (τ.symm y) = f y := congrArg f (τ.apply_symm_apply y)
  rw [hfx, hfy] at hcomp
  rw [← hcomp]
  have hx1 : (τ.symm x) 1 = x 1 - (k : ℝ) := vShift_symm_apply_one (k : ℝ) x
  have hy1 : (τ.symm y) 1 = y 1 - (k : ℝ) := vShift_symm_apply_one (k : ℝ) y
  rw [hx1, hy1, Int.cast_zero, zero_add]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- **Multi-strip horizontal-line extension theorem**. For `L ≥ 1`,
`T : ℕ` with `10 ^ 40 * L ^ 16 ≤ T`, and any symmetrically `L`-bi-Lipschitz mapping `f : ℝ² → ℝ²`
on `ℤ²`, there exist an extension `F` on `ℤ² ∪ (ℝ × (T ℤ + 1/2))` and pairwise disjoint open
connected subsets `V i ⊆ ℝ²` such that `F` is `(10 ^ 39 * L ^ 15)`-bi-Lipschitz on
`ℤ² ∪ (ℝ × (T ℤ + 1/2))`, `(10 ^ 24 * L ^ 11)`-bi-Lipschitz on `ℝ × (T ℤ + 1/2)`, each `V i` is
the unique open connected subset of `ℝ²` with boundary `F '' stripBoundaryLines T i`, and
`f '' (ℤ² ∩ horizClosedStrip T i) ⊆ V i` for every `i : ℤ`. -/
theorem exists_strips_extension {L : ℝ} {T : ℕ} (hL : 1 ≤ L)
    (hT : (10 : ℝ) ^ 40 * L ^ 16 ≤ (T : ℝ))
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : SymmBiLipschitzOnWith L f intLattice2) :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (V : ℤ → Set (EuclideanSpace ℝ (Fin 2))),
      SymmBiLipschitzOnWith (10 ^ 39 * L ^ 15) F (intLattice2 ∪ horizGridLines T) ∧
      EqOn F f intLattice2 ∧
      SymmBiLipschitzOnWith (10 ^ 24 * L ^ 11) F (horizGridLines T) ∧
      (∀ i : ℤ,
        IsOpen (V i) ∧ IsConnected (V i) ∧
        frontier (V i) = F '' stripBoundaryLines T i ∧
        ∀ W : Set (EuclideanSpace ℝ (Fin 2)),
          IsOpen W → IsConnected W → frontier W = F '' stripBoundaryLines T i → W = V i) ∧
      Pairwise (fun i j : ℤ ↦ Disjoint (V i) (V j)) ∧
      (∀ i : ℤ, f '' (intLattice2 ∩ horizClosedStrip T i) ⊆ V i) :=
  exists_strips_extension_of_one_horizontal_line hL hT hf fun k ↦
    exists_one_horizontal_line_extension hL k hf

end Papers.arxiv_2410_22294
