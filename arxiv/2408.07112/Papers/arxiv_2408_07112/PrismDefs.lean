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

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Volume
public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2408_07112.LineArrangement
public import Papers.arxiv_2408_07112.PrimePowerFamily

/-!
# Parallel-Line Distances, Extended Cyclic Permutations, and Generalized Prism Definitions

Formalization of the parallel-line minimal distance, extended cyclic permutations, and generalized
prisms, Voronoi cross-sections, and asymptotic coverage density from Sections 2 and 4 of
Jan Kristian Haugland, *"A generalization of the hexastix arrangement to higher dimensions"*,
`arXiv:2408.07112v1`, verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.07112».parallelLinePairMinDist_eq`,
  `Papers.«arxiv-2408.07112».parallelLineMinDist_eq`,
  `Papers.«arxiv-2408.07112».parallelLineMinDist_lt_maxSkewDist`,
  `Papers.«arxiv-2408.07112».extendedCyclicPerm`
* `Papers.«arxiv-2408.07112».skewCompetitorSlice`,
  `Papers.«arxiv-2408.07112».skewCompetitorUnion`,
  `Papers.«arxiv-2408.07112».unclippedPrismCrossSection`,
  `Papers.«arxiv-2408.07112».prismCrossSection`, `Papers.«arxiv-2408.07112».centralPrism`,
  `Papers.«arxiv-2408.07112».prismProjectedCompetitors`,
  `Papers.«arxiv-2408.07112».generalizedPrism`, `Papers.«arxiv-2408.07112».prismDirectionUnion`,
  `Papers.«arxiv-2408.07112».prismArrangement`,
  `Papers.«arxiv-2408.07112».HasAsymptoticBallDensity`

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`):
  - Section 2 ("Preliminaries"), parallel-line distance, $n \ge 13$ remark, & Definition 2.1:
    `parallelLinePairMinDist_eq`, `parallelLineMinDist_eq`, `sqrt_parallelLineDist_formula`,
    `parallelLineMinDist_lt_maxSkewDist`, `extendedCyclicPerm`.
  - Section 4 ("Generalized prisms"), Voronoi cross-section $V$, generalized prisms, and coverage
    proportion: `skewCompetitorSlice`, `skewCompetitorUnion`, `unclippedPrismCrossSection`,
    `prismCrossSection`, `centralPrism`, `generalizedPrism`, `prismArrangement`,
    `HasAsymptoticBallDensity`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset MeasureTheory Module Submodule
open scoped EuclideanSpace Pointwise RealInnerProductSpace

private lemma coe_coe_shortestVec_apply (d : ℕ) (i j : Fin (d + 1)) :
    ((Euclidean.permutohedralLatticeShortestVec d i : Euclidean.zeroSumHyperplane d) :
      EuclideanSpace ℝ (Fin (d + 1))) j = (if j = i then 1 else 0) - 1 / (d + 1 : ℝ) :=
  Euclidean.coe_permutohedralLatticeShortestVec_apply d i j

/-! ### 1. Parallel line distance, `n ≥ 13` comparison, and extended cyclic permutations -/

section ParallelLinesAndCyclic

private lemma sInf_dist_set_eq_comm {α : Type*} [NormedAddCommGroup α] (A B : Set α) :
    sInf {d : ℝ | ∃ p ∈ A, ∃ q ∈ B, d = ‖p - q‖} = sInf {‖p - q‖ | (p ∈ A) (q ∈ B)} := by
  congr 1; ext d
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm

/-- Minimal Euclidean distance between `prismLine n u i a₁` and `prismLine n u i a₂`. -/
theorem parallelLinePairMinDist_eq (n : ℕ) [NeZero n] (u : Euclidean.zeroSumHyperplane n)
    (i : Fin (n + 1)) (a₁ a₂ : Euclidean.rootLatticeA n) :
    sInf {d : ℝ | ∃ p ∈ prismLine n u i a₁, ∃ q ∈ prismLine n u i a₂, d = ‖p - q‖} =
      ‖Euclidean.projectAlongShortestVec n i ((a₁ : Euclidean.zeroSumHyperplane n) - a₂)‖ := by
  let diff : Euclidean.zeroSumHyperplane n := (a₁ : Euclidean.zeroSumHyperplane n) - a₂
  let t₀ : ℝ := -(((n : ℝ) + 1) / n) * (diff : EuclideanSpace ℝ (Fin (n + 1))) i
  let seg : ℝ → ℝ → Euclidean.zeroSumHyperplane n := fun t s ↦
    diff + (t - s) •
      (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)
  have hseg_eq : ∀ t s : ℝ,
      (u + (a₁ : Euclidean.zeroSumHyperplane n) +
        t • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)) -
      (u + (a₂ : Euclidean.zeroSumHyperplane n) +
        s • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)) =
      seg t s := fun t s ↦ by dsimp only [seg, diff]; module
  have hproj_seg : ∀ t s : ℝ, Euclidean.projectAlongShortestVec n i (seg t s) =
      Euclidean.projectAlongShortestVec n i diff := fun t s ↦ by
    rw [map_add, map_smul, Euclidean.projectAlongShortestVec_shortestVec, smul_zero, add_zero]
  let p₀ := u + (a₁ : Euclidean.zeroSumHyperplane n) +
    t₀ • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)
  let q₀ := u + (a₂ : Euclidean.zeroSumHyperplane n) +
    (0 : ℝ) • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpq₀_orth : p₀ - q₀ ∈
      (ℝ ∙ (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      Euclidean.inner_permutohedralLatticeShortestVec]
    change ((p₀ - q₀ : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) i = 0
    rw [hseg_eq t₀ 0]
    simp only [seg, Submodule.coe_add, SetLike.val_smul, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, coe_coe_shortestVec_apply, ↓reduceIte]
    dsimp only [t₀]; field_simp; ring
  have hnorm_pq₀ : ‖p₀ - q₀‖ = ‖Euclidean.projectAlongShortestVec n i diff‖ := by
    rw [← Euclidean.norm_projectAlongShortestVec_of_mem_orthogonal n i hpq₀_orth, hseg_eq t₀ 0]
    exact congrArg norm (hproj_seg t₀ 0)
  have hglb : IsGLB {d : ℝ | ∃ p ∈ prismLine n u i a₁, ∃ q ∈ prismLine n u i a₂, d = ‖p - q‖}
      ‖Euclidean.projectAlongShortestVec n i diff‖ := by
    refine ⟨?_, fun _ hb ↦ hnorm_pq₀ ▸ hb
      ⟨p₀, mem_prismLine_iff.2 ⟨t₀, rfl⟩, q₀, mem_prismLine_iff.2 ⟨0, rfl⟩, rfl⟩⟩
    rintro d ⟨p, hp, q, hq, rfl⟩
    obtain ⟨t, rfl⟩ := mem_prismLine_iff.1 hp
    obtain ⟨s, rfl⟩ := mem_prismLine_iff.1 hq
    rw [hseg_eq t s]
    have hsq := Euclidean.norm_sq_projectAlongShortestVec n i (seg t s)
    rw [hproj_seg t s] at hsq
    have : (0 : ℝ) ≤ ((n : ℝ) + 1) / n *
        ((seg t s : Euclidean.zeroSumHyperplane n) : EuclideanSpace ℝ (Fin (n + 1))) i ^ 2 := by
      positivity
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  exact hglb.csInf_eq ⟨_, ⟨p₀, mem_prismLine_iff.2 ⟨t₀, rfl⟩, q₀,
    mem_prismLine_iff.2 ⟨0, rfl⟩, rfl⟩⟩

/-- Parallel lines `prismLine n u i a₁` and `prismLine n u i a₂` are distinct iff
`Euclidean.projectAlongShortestVec n i (a₁ - a₂) ≠ 0`. -/
theorem prismLine_ne_iff_projectAlongShortestVec_ne (n : ℕ) [NeZero n]
    (u : Euclidean.zeroSumHyperplane n) (i : Fin (n + 1)) (a₁ a₂ : Euclidean.rootLatticeA n) :
    prismLine n u i a₁ ≠ prismLine n u i a₂ ↔
      Euclidean.projectAlongShortestVec n i ((a₁ : Euclidean.zeroSumHyperplane n) - a₂) ≠ 0 := by
  rw [not_iff_not, ← LinearMap.mem_ker, Euclidean.ker_projectAlongShortestVec,
    Submodule.mem_span_singleton]
  constructor
  · intro heq
    have hmem : u + (a₁ : Euclidean.zeroSumHyperplane n) ∈ prismLine n u i a₂ := by
      rw [← heq, mem_prismLine_iff]; exact ⟨0, by simp⟩
    obtain ⟨t, ht⟩ := mem_prismLine_iff.1 hmem
    exact ⟨t, by rw [show (a₁ : Euclidean.zeroSumHyperplane n) - a₂ =
      (u + (a₁ : Euclidean.zeroSumHyperplane n)) - (u + (a₂ : Euclidean.zeroSumHyperplane n)) by
        module, ht]; module⟩
  · rintro ⟨c, hc⟩; ext y; simp only [mem_prismLine_iff]
    refine ⟨fun ⟨t, h⟩ ↦ ⟨t + c, ?_⟩, fun ⟨t, h⟩ ↦ ⟨t - c, ?_⟩⟩
    · rw [h, eq_add_of_sub_eq' hc.symm]; module
    · rw [h, show (a₂ : Euclidean.zeroSumHyperplane n) = a₁ - c •
        (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n) by
          rw [hc]; module]; module

private lemma pred_div_self_eq (n : ℕ) (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) + 1) = 1 - 1 / (n : ℝ) := by
  have hn_subR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [hn_subR, show ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 by linarith]; field_simp

/-- Attainment of the minimal distance `√(1 - 1 / n)` between distinct parallel lines in `L_i`. -/
theorem exists_prismLine_dist_eq_parallelLineMinDist (n : ℕ) (hn : 2 ≤ n)
    (u : Euclidean.zeroSumHyperplane n) (i : Fin (n + 1)) :
    ∃ a₁ a₂ : Euclidean.rootLatticeA n,
      prismLine n u i a₁ ≠ prismLine n u i a₂ ∧
      sInf {‖p - q‖ | (p ∈ prismLine n u i a₁) (q ∈ prismLine n u i a₂)} =
        Real.sqrt (1 - 1 / (n : ℝ)) := by
  let _instPred : NeZero (n - 1) := ⟨by omega⟩
  let v₀ : Euclidean.zeroSumHyperplane (n - 1) :=
    (Euclidean.permutohedralLatticeShortestVec (n - 1) 0 : Euclidean.zeroSumHyperplane (n - 1))
  have hv₀_ne : v₀ ≠ 0 := Euclidean.permutohedralLatticeShortestVec_ne_zero (n - 1) 0
  have hv₀_norm : ‖v₀‖ = Real.sqrt (1 - 1 / (n : ℝ)) := by
    rw [← Real.sqrt_sq (norm_nonneg v₀), Euclidean.norm_coe_permutohedralLatticeShortestVec_sq,
      pred_div_self_eq n hn]
  have _instN : NeZero n := ⟨by omega⟩
  have ha₁_ex : ∃ a₁ ∈ (Euclidean.rootLatticeA n : Set (Euclidean.zeroSumHyperplane n)),
      Euclidean.projectAlongShortestVec n i a₁ = v₀ := by
    rw [← Set.mem_image, projectAlongShortestVec_image_rootLatticeA n i]
    exact (Euclidean.permutohedralLatticeShortestVec (n - 1) 0).2
  obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := ha₁_ex
  refine ⟨⟨a₁, ha₁_mem⟩, 0, ?_, ?_⟩
  · rw [prismLine_ne_iff_projectAlongShortestVec_ne]; simpa [ha₁_eq] using hv₀_ne
  · rw [← sInf_dist_set_eq_comm, parallelLinePairMinDist_eq]; simpa [ha₁_eq] using hv₀_norm

/-- Minimal distance between distinct parallel lines in `lineFamily n u i` equals
`√(1 - 1 / n)`. -/
theorem parallelLineMinDist_eq (n : ℕ) [NeZero n] (u : Euclidean.zeroSumHyperplane n)
    (i : Fin (n + 1)) :
    sInf {d : ℝ | ∃ a₁ a₂ : Euclidean.rootLatticeA n,
        prismLine n u i a₁ ≠ prismLine n u i a₂ ∧
        d = sInf {‖p - q‖ | (p ∈ prismLine n u i a₁) (q ∈ prismLine n u i a₂)}} =
      Real.sqrt (1 - 1 / (n : ℝ)) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hempty : {d : ℝ | ∃ a₁ a₂ : Euclidean.rootLatticeA 1,
        prismLine 1 u i a₁ ≠ prismLine 1 u i a₂ ∧
        d = sInf {‖p - q‖ | (p ∈ prismLine 1 u i a₁) (q ∈ prismLine 1 u i a₂)}} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a₁ a₂ hne _; rw [prismLine_ne_iff_projectAlongShortestVec_ne] at hne
      apply hne; ext j
      have hsum := Euclidean.sum_coe_zeroSumHyperplane
        (Euclidean.projectAlongShortestVec 1 i ((a₁ : Euclidean.zeroSumHyperplane 1) - a₂))
      rw [Fin.sum_univ_one] at hsum; rw [Fin.eq_zero j]; exact hsum
    rw [hempty, Real.sInf_empty]; norm_num
  · have hn2 : 2 ≤ n := by have := NeZero.pos n; omega
    obtain ⟨a₁, a₂, hne_lines, hdist_att⟩ :=
      exists_prismLine_dist_eq_parallelLineMinDist n hn2 u i
    have hmem_set : Real.sqrt (1 - 1 / (n : ℝ)) ∈
        {d : ℝ | ∃ a₁ a₂ : Euclidean.rootLatticeA n, prismLine n u i a₁ ≠ prismLine n u i a₂ ∧
          d = sInf {‖p - q‖ | (p ∈ prismLine n u i a₁) (q ∈ prismLine n u i a₂)}} :=
      ⟨a₁, a₂, hne_lines, hdist_att.symm⟩
    refine le_antisymm (csInf_le ⟨0, ?_⟩ hmem_set) (le_csInf ⟨_, hmem_set⟩ ?_)
    · rintro d ⟨b₁, b₂, -, rfl⟩
      rw [← sInf_dist_set_eq_comm, parallelLinePairMinDist_eq]; exact norm_nonneg _
    · rintro d ⟨b₁, b₂, hne, rfl⟩
      rw [← sInf_dist_set_eq_comm, parallelLinePairMinDist_eq]
      rw [prismLine_ne_iff_projectAlongShortestVec_ne] at hne
      have hlat : Euclidean.projectAlongShortestVec n i
          ((b₁ : Euclidean.zeroSumHyperplane n) - b₂) ∈
          Euclidean.permutohedralLattice (n - 1) := by
        rw [← SetLike.mem_coe, ← projectAlongShortestVec_image_rootLatticeA n i]
        exact ⟨_, (Euclidean.rootLatticeA n).sub_mem b₁.2 b₂.2, rfl⟩
      have hsq := Euclidean.norm_sq_ge_of_mem_permutohedralLattice hlat hne
      rw [pred_div_self_eq n hn2] at hsq
      rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Coordinate norm identity `√((1 - 1/n)² + (n - 1)(1/n)²) = √(1 - 1/n)` for positive `n`. -/
theorem sqrt_parallelLineDist_formula (n : ℕ) [NeZero n] :
    Real.sqrt ((1 - 1 / (n : ℝ)) ^ 2 + ((n : ℝ) - 1) * (1 / (n : ℝ)) ^ 2) =
      Real.sqrt (1 - 1 / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  congr 1; field_simp; ring

/-- For `n ≥ 13`, `√(1 - 1/n) < √(n(n - 2) / (12(n - 1)))`. -/
theorem parallelLineMinDist_lt_maxSkewDist (n : ℕ) (hn : 13 ≤ n) :
    Real.sqrt (1 - 1 / (n : ℝ)) < Real.sqrt ((n : ℝ) * (n - 2) / (12 * (n - 1))) := by
  have hnR : (13 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnonneg : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  refine Real.sqrt_lt_sqrt hnonneg ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  rw [show (1 : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) by field_simp,
    div_lt_div_iff₀ hn_pos (by positivity)]
  set m : ℝ := (n : ℝ) - 13
  have hm : 0 ≤ m := by linarith
  rw [show (n : ℝ) = m + 13 by simp [m]]; nlinarith [sq_nonneg m]

/-- Extended cyclic permutation on `Fin d` mapping 1-based index `k` to `a * k + b` modulo `d`. -/
def extendedCyclicPerm (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d) : Equiv.Perm (Fin d) :=
  Euclidean.extendedCyclicPerm d a b ha

/-- Definitional unfolding of `extendedCyclicPerm`. -/
theorem extendedCyclicPerm_def (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d) :
    (extendedCyclicPerm d a b ha : Fin d → Fin d) =
      fun i ↦ ⟨Int.natMod (a * ((i : ℕ) + 1) + b - 1) d, Int.natMod_lt (Fin.pos i).ne'⟩ := by
  change (Euclidean.extendedCyclicPerm d a b ha : Fin d → Fin d) = _
  exact Euclidean.extendedCyclicPerm_def d a b ha

/-- Evaluation formula for `extendedCyclicPerm`. -/
@[simp, grind =]
theorem extendedCyclicPerm_apply (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d) (i : Fin d) :
    extendedCyclicPerm d a b ha i =
      ⟨Int.natMod (a * ((i : ℕ) + 1) + b - 1) d, Int.natMod_lt (Fin.pos i).ne'⟩ := by
  change Euclidean.extendedCyclicPerm d a b ha i = _
  exact Euclidean.extendedCyclicPerm_apply d a b ha i

/-- Composition closure for `extendedCyclicPerm`. -/
theorem extendedCyclicPerm_mul (d : ℕ) (a₁ b₁ a₂ b₂ : ℤ)
    (ha₁ : Nat.Coprime a₁.natAbs d) (ha₂ : Nat.Coprime a₂.natAbs d) :
    extendedCyclicPerm d a₁ b₁ ha₁ * extendedCyclicPerm d a₂ b₂ ha₂ =
      extendedCyclicPerm d (a₁ * a₂) (a₁ * b₂ + b₁)
        (Int.natAbs_mul a₁ a₂ ▸ ha₁.mul_left ha₂) := by
  change Euclidean.extendedCyclicPerm d a₁ b₁ ha₁ * Euclidean.extendedCyclicPerm d a₂ b₂ ha₂ = _
  exact Euclidean.extendedCyclicPerm_mul d a₁ b₁ a₂ b₂ ha₁ ha₂

/-- Inverse formula for `extendedCyclicPerm`. -/
theorem extendedCyclicPerm_inv (d : ℕ) (a b : ℤ) (ha : Nat.Coprime a.natAbs d) :
    (extendedCyclicPerm d a b ha)⁻¹ =
      extendedCyclicPerm d (((a : ZMod d)⁻¹).val : ℤ) (-(((a : ZMod d)⁻¹).val : ℤ) * b)
        (ZMod.val_coe_unit_coprime
          (ZMod.unitOfIsCoprime a (Int.isCoprime_iff_gcd_eq_one.2 ha))⁻¹) := by
  change (Euclidean.extendedCyclicPerm d a b ha)⁻¹ = _
  exact Euclidean.extendedCyclicPerm_inv d a b ha

end ParallelLinesAndCyclic

/-! ### 2. Generalized prism cross-sections, cylinders, and asymptotic ball density -/

section GeneralizedPrismDefs

/-- When `x ∈ H_n` has vanishing `i`-th and `j`-th coordinates, `doubleDeleteProj` coincides as a
vector with `doubleDelete`. -/
theorem coe_doubleDeleteProj_eq_doubleDelete_of_coords_zero (n : ℕ) (hn : 2 ≤ n)
    (i j : Fin (n + 1)) (hij : i ≠ j) (x : Euclidean.zeroSumHyperplane n)
    (hxi : (x : EuclideanSpace ℝ (Fin (n + 1))) i = 0)
    (hxj : (x : EuclideanSpace ℝ (Fin (n + 1))) j = 0) :
    (doubleDeleteProj n hn i j hij x : EuclideanSpace ℝ (Fin (n - 2 + 1))) =
      doubleDelete hn hij (x : EuclideanSpace ℝ (Fin (n + 1))) := by
  ext r
  rw [coe_doubleDeleteProj_apply, doubleDelete_apply, hxi, hxj, add_zero, zero_div, add_zero]

/-- The `i`-th skew-competitor slice in `H_{n-1}` (`i : Fin n`, `n ≥ 2`), consisting of points
`x ∈ H_{n-1}` with `x_i = 0` whose remaining coordinates have the form `P + Q` with `P ∈ A*_{n-2}`
and `Q = doubleDelete(u^{(i)})`. -/
def skewCompetitorSlice (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin n) :
    Set (Euclidean.zeroSumHyperplane (n - 1)) :=
  {x : Euclidean.zeroSumHyperplane (n - 1) |
    (x : EuclideanSpace ℝ (Fin (n - 1 + 1)))
      (i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm) = 0 ∧
    ∃ P ∈ Euclidean.permutohedralLattice (n - 2),
      WithLp.toLp 2 (fun r : Fin (n - 2 + 1) ↦
        Euclidean.deleteCoord (n - 1)
          (i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm)
          (x : EuclideanSpace ℝ (Fin (n - 1 + 1)))
          (r.cast (by omega : n - 2 + 1 = n - 1))) =
        (P : EuclideanSpace ℝ (Fin (n - 2 + 1))) +
          doubleDelete hn (Fin.ne_of_lt (Fin.castSucc_lt_last i))
            (u i.castSucc : EuclideanSpace ℝ (Fin (n + 1)))}

/-- Definitional unfolding of `skewCompetitorSlice`. -/
theorem skewCompetitorSlice_def (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin n) :
    skewCompetitorSlice n hn u i =
      {x : Euclidean.zeroSumHyperplane (n - 1) |
        (x : EuclideanSpace ℝ (Fin (n - 1 + 1)))
          (i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm) = 0 ∧
        ∃ P ∈ Euclidean.permutohedralLattice (n - 2),
          WithLp.toLp 2 (fun r : Fin (n - 2 + 1) ↦
            Euclidean.deleteCoord (n - 1)
              (i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm)
              (x : EuclideanSpace ℝ (Fin (n - 1 + 1)))
              (r.cast (by omega : n - 2 + 1 = n - 1))) =
            (P : EuclideanSpace ℝ (Fin (n - 2 + 1))) +
              doubleDelete hn (Fin.ne_of_lt (Fin.castSucc_lt_last i))
                (u i.castSucc : EuclideanSpace ℝ (Fin (n + 1)))} := by rfl

/-- Membership characterization for `skewCompetitorSlice`. -/
@[simp, grind =]
theorem mem_skewCompetitorSlice_iff {n : ℕ} {hn : 2 ≤ n}
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n} {i : Fin n}
    {x : Euclidean.zeroSumHyperplane (n - 1)} :
    x ∈ skewCompetitorSlice n hn u i ↔
      (x : EuclideanSpace ℝ (Fin (n - 1 + 1)))
        (i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm) = 0 ∧
      ∃ P ∈ Euclidean.permutohedralLattice (n - 2),
        WithLp.toLp 2 (fun r : Fin (n - 2 + 1) ↦
          Euclidean.deleteCoord (n - 1)
            (i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm)
            (x : EuclideanSpace ℝ (Fin (n - 1 + 1)))
            (r.cast (by omega : n - 2 + 1 = n - 1))) =
          (P : EuclideanSpace ℝ (Fin (n - 2 + 1))) +
            doubleDelete hn (Fin.ne_of_lt (Fin.castSucc_lt_last i))
              (u i.castSucc : EuclideanSpace ℝ (Fin (n + 1))) := by rfl

/-- Coordinatewise membership characterization for `skewCompetitorSlice`. -/
theorem mem_skewCompetitorSlice_iff_coords {n : ℕ} {hn : 2 ≤ n}
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n} {i : Fin n}
    {x : Euclidean.zeroSumHyperplane (n - 1)} :
    x ∈ skewCompetitorSlice n hn u i ↔
      (x : EuclideanSpace ℝ (Fin (n - 1 + 1)))
        (i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm) = 0 ∧
      ∃ P ∈ Euclidean.permutohedralLattice (n - 2),
        ∀ r : Fin (n - 2 + 1),
          Euclidean.deleteCoord (n - 1)
            (i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm)
            (x : EuclideanSpace ℝ (Fin (n - 1 + 1)))
            (r.cast (by omega : n - 2 + 1 = n - 1)) =
            (P : EuclideanSpace ℝ (Fin (n - 2 + 1))) r +
              doubleDelete hn (Fin.ne_of_lt (Fin.castSucc_lt_last i))
                (u i.castSucc : EuclideanSpace ℝ (Fin (n + 1))) r := by
  rw [mem_skewCompetitorSlice_iff]
  refine and_congr_right fun _ ↦ exists_congr fun P ↦ and_congr_right fun _ ↦
    ⟨fun h r ↦ by
      simpa only [PiLp.add_apply] using
        congrArg (fun v : EuclideanSpace ℝ (Fin (n - 2 + 1)) ↦ v r) h,
     fun h ↦ by ext r; exact h r⟩

/-- Union `⋃_{i < n} skewCompetitorSlice n hn u i` of all skew competitor slices in `H_{n-1}`. -/
def skewCompetitorUnion (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    Set (Euclidean.zeroSumHyperplane (n - 1)) :=
  ⋃ i : Fin n, skewCompetitorSlice n hn u i

/-- Definitional unfolding of `skewCompetitorUnion`. -/
theorem skewCompetitorUnion_def (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    skewCompetitorUnion n hn u = ⋃ i : Fin n, skewCompetitorSlice n hn u i := by rfl

/-- Membership characterization for `skewCompetitorUnion`. -/
@[simp, grind =]
theorem mem_skewCompetitorUnion_iff {n : ℕ} {hn : 2 ≤ n}
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n}
    {x : Euclidean.zeroSumHyperplane (n - 1)} :
    x ∈ skewCompetitorUnion n hn u ↔ ∃ i : Fin n, x ∈ skewCompetitorSlice n hn u i := by
  simp only [skewCompetitorUnion_def, Set.mem_iUnion]

/-- Unclipped skew-only Voronoi cross-section `{x ∈ H_{n-1} | ∀ y ∈ skewCompetitorUnion, ‖x‖ ≤
‖x - y‖}` around the origin in `H_{n-1}`. -/
def unclippedPrismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    Set (Euclidean.zeroSumHyperplane (n - 1)) :=
  {x | ∀ y ∈ skewCompetitorUnion n hn u, ‖x‖ ≤ ‖x - y‖}

/-- Definitional unfolding of `unclippedPrismCrossSection`. -/
theorem unclippedPrismCrossSection_def (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    unclippedPrismCrossSection n hn u =
      {x | ∀ y ∈ skewCompetitorUnion n hn u, ‖x‖ ≤ ‖x - y‖} := by rfl

/-- Membership characterization for `unclippedPrismCrossSection`. -/
@[simp, grind =]
theorem mem_unclippedPrismCrossSection_iff {n : ℕ} {hn : 2 ≤ n}
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n}
    {x : Euclidean.zeroSumHyperplane (n - 1)} :
    x ∈ unclippedPrismCrossSection n hn u ↔
      ∀ y ∈ skewCompetitorUnion n hn u, ‖x‖ ≤ ‖x - y‖ := by rfl

/-- Full Voronoi cross-section `V ⊆ H_{n-1}` of the origin against both skew-line competitors and
parallel-line competitors in `A*_{n-1}`. -/
noncomputable def prismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    Set (Euclidean.zeroSumHyperplane (n - 1)) :=
  unclippedPrismCrossSection n hn u ∩
    ZLattice.voronoiCell (Euclidean.permutohedralLattice (n - 1))

/-- Definitional unfolding of `prismCrossSection`. -/
theorem prismCrossSection_def (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    prismCrossSection n hn u =
      unclippedPrismCrossSection n hn u ∩
        ZLattice.voronoiCell (Euclidean.permutohedralLattice (n - 1)) := by rfl

/-- Membership characterization for `prismCrossSection`. -/
@[simp, grind =]
theorem mem_prismCrossSection_iff {n : ℕ} {hn : 2 ≤ n}
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n}
    {x : Euclidean.zeroSumHyperplane (n - 1)} :
    x ∈ prismCrossSection n hn u ↔
      x ∈ unclippedPrismCrossSection n hn u ∧
        x ∈ ZLattice.voronoiCell (Euclidean.permutohedralLattice (n - 1)) := by rfl

/-- Whenever `unclippedPrismCrossSection ⊆ voronoiCell (A*_{n-1})`, `prismCrossSection` equals
`unclippedPrismCrossSection`. -/
theorem prismCrossSection_eq_unclipped_of_subset {n : ℕ} {hn : 2 ≤ n}
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n}
    (hsub : unclippedPrismCrossSection n hn u ⊆
      ZLattice.voronoiCell (Euclidean.permutohedralLattice (n - 1))) :
    prismCrossSection n hn u = unclippedPrismCrossSection n hn u := by
  rw [prismCrossSection_def, Set.inter_eq_left.2 hsub]

private lemma norm_le_norm_sub_iff_halfspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) : ‖x‖ ≤ ‖x - y‖ ↔ 2 * ⟪x, y⟫ ≤ ‖y‖ ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg (x - y)), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

private lemma convex_voronoi_against {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Set E) : Convex ℝ {x : E | ∀ y ∈ S, ‖x‖ ≤ ‖x - y‖} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab y hy
  rw [norm_le_norm_sub_iff_halfspace]
  have h1 := (norm_le_norm_sub_iff_halfspace x₁ y).1 (hx₁ y hy)
  have h2 := (norm_le_norm_sub_iff_halfspace x₂ y).1 (hx₂ y hy)
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  nlinarith

private lemma isClosed_voronoi_against {E : Type*} [NormedAddCommGroup E] (S : Set E) :
    IsClosed {x : E | ∀ y ∈ S, ‖x‖ ≤ ‖x - y‖} := by
  have heq : {x : E | ∀ y ∈ S, ‖x‖ ≤ ‖x - y‖} = ⋂ y ∈ S, {x : E | ‖x‖ ≤ ‖x - y‖} := by
    ext x; simp
  rw [heq]
  exact isClosed_biInter fun y _ ↦
    isClosed_le continuous_norm (continuous_id.sub continuous_const).norm

/-- The origin belongs to `unclippedPrismCrossSection`. -/
theorem zero_mem_unclippedPrismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    (0 : Euclidean.zeroSumHyperplane (n - 1)) ∈ unclippedPrismCrossSection n hn u :=
  fun _ _ ↦ by simp

/-- The origin belongs to `prismCrossSection`. -/
theorem zero_mem_prismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    (0 : Euclidean.zeroSumHyperplane (n - 1)) ∈ prismCrossSection n hn u :=
  ⟨zero_mem_unclippedPrismCrossSection n hn u,
    ZLattice.zero_mem_voronoiCell (Euclidean.permutohedralLattice (n - 1))⟩

/-- `unclippedPrismCrossSection` is convex. -/
theorem convex_unclippedPrismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    Convex ℝ (unclippedPrismCrossSection n hn u) := by
  rw [unclippedPrismCrossSection_def]; exact convex_voronoi_against _

/-- `prismCrossSection` is convex. -/
theorem convex_prismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    Convex ℝ (prismCrossSection n hn u) := by
  rw [prismCrossSection_def]
  exact (convex_unclippedPrismCrossSection n hn u).inter
    (ZLattice.convex_voronoiCell (Euclidean.permutohedralLattice (n - 1)))

/-- `unclippedPrismCrossSection` is closed. -/
theorem isClosed_unclippedPrismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    IsClosed (unclippedPrismCrossSection n hn u) := by
  rw [unclippedPrismCrossSection_def]; exact isClosed_voronoi_against _

/-- `prismCrossSection` is closed. -/
theorem isClosed_prismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    IsClosed (prismCrossSection n hn u) := by
  rw [prismCrossSection_def]
  exact (isClosed_unclippedPrismCrossSection n hn u).inter
    (ZLattice.isClosed_voronoiCell (Euclidean.permutohedralLattice (n - 1)))

/-- `prismCrossSection` is compact. -/
theorem isCompact_prismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    IsCompact (prismCrossSection n hn u) :=
  IsCompact.of_isClosed_subset
    (ZLattice.isCompact_voronoiCell (Euclidean.permutohedralLattice (n - 1)))
    (isClosed_prismCrossSection n hn u)
    (by rw [prismCrossSection_def]; exact Set.inter_subset_right)

/-- `unclippedPrismCrossSection` is Borel-measurable. -/
theorem measurableSet_unclippedPrismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    MeasurableSet (unclippedPrismCrossSection n hn u) :=
  (isClosed_unclippedPrismCrossSection n hn u).measurableSet

/-- `prismCrossSection` is Borel-measurable. -/
theorem measurableSet_prismCrossSection (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    MeasurableSet (prismCrossSection n hn u) :=
  (isClosed_prismCrossSection n hn u).measurableSet

/-- Central cylindrical generalized prism around `ℝ v^{(n+1)}` in `H_n` (`n ≥ 2`). -/
noncomputable def centralPrism (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) : Set (Euclidean.zeroSumHyperplane n) :=
  @Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n) ⁻¹' prismCrossSection n hn u

/-- Definitional unfolding of `centralPrism`. -/
theorem centralPrism_def (n : ℕ) (hn : 2 ≤ n)
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    centralPrism n hn u =
      @Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n) ⁻¹'
        prismCrossSection n hn u := by rfl

/-- Membership characterization for `centralPrism`. -/
@[simp, grind =]
theorem mem_centralPrism_iff {n : ℕ} {hn : 2 ≤ n}
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n} {x : Euclidean.zeroSumHyperplane n} :
    x ∈ centralPrism n hn u ↔
      @Euclidean.projectAlongShortestVec n ⟨by omega⟩ (Fin.last n) x ∈
        prismCrossSection n hn u := by rfl

/-- Projected Voronoi competitors in `H_{n-1}` (orthogonal to `v^{(i)}`) for the generalized prism
around `prismLine n (u i) i a`. -/
noncomputable def prismProjectedCompetitors (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) : Set (Euclidean.zeroSumHyperplane (n - 1)) :=
  {y : Euclidean.zeroSumHyperplane (n - 1) |
    (y ∈ Euclidean.permutohedralLattice (n - 1) ∧ y ≠ 0) ∨
    ∃ (j : Fin (n + 1)) (_ : j ≠ i) (b : Euclidean.rootLatticeA n)
      (p q : Euclidean.zeroSumHyperplane n),
      p ∈ prismLine n (u j) j b ∧ q ∈ prismLine n (u i) i a ∧
      (∀ p' ∈ prismLine n (u j) j b, ∀ q' ∈ prismLine n (u i) i a, ‖p - q‖ ≤ ‖p' - q'‖) ∧
      y = Euclidean.projectAlongShortestVec n i (p - q)}

/-- Definitional unfolding of `prismProjectedCompetitors`. -/
theorem prismProjectedCompetitors_def (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) :
    prismProjectedCompetitors n u i a =
      {y : Euclidean.zeroSumHyperplane (n - 1) |
        (y ∈ Euclidean.permutohedralLattice (n - 1) ∧ y ≠ 0) ∨
        ∃ (j : Fin (n + 1)) (_ : j ≠ i) (b : Euclidean.rootLatticeA n)
          (p q : Euclidean.zeroSumHyperplane n),
          p ∈ prismLine n (u j) j b ∧ q ∈ prismLine n (u i) i a ∧
          (∀ p' ∈ prismLine n (u j) j b, ∀ q' ∈ prismLine n (u i) i a, ‖p - q‖ ≤ ‖p' - q'‖) ∧
          y = Euclidean.projectAlongShortestVec n i (p - q)} := by rfl

/-- Membership characterization for `prismProjectedCompetitors`. -/
@[grind =]
theorem mem_prismProjectedCompetitors_iff {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n} {i : Fin (n + 1)}
    {a : Euclidean.rootLatticeA n} {y : Euclidean.zeroSumHyperplane (n - 1)} :
    y ∈ prismProjectedCompetitors n u i a ↔
      (y ∈ Euclidean.permutohedralLattice (n - 1) ∧ y ≠ 0) ∨
      ∃ (j : Fin (n + 1)) (_ : j ≠ i) (b : Euclidean.rootLatticeA n)
        (p q : Euclidean.zeroSumHyperplane n),
        p ∈ prismLine n (u j) j b ∧ q ∈ prismLine n (u i) i a ∧
        (∀ p' ∈ prismLine n (u j) j b, ∀ q' ∈ prismLine n (u i) i a, ‖p - q‖ ≤ ‖p' - q'‖) ∧
        y = Euclidean.projectAlongShortestVec n i (p - q) := by rfl

private lemma prismProjectedCompetitors_subset_add (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a c : Euclidean.rootLatticeA n) :
    prismProjectedCompetitors n u i a ⊆ prismProjectedCompetitors n u i (a + c) := by
  rintro y (hlat | ⟨j, hji, b, p, q, hp, hq, hmin, rfl⟩)
  · exact Or.inl hlat
  · have hcoords := (prismLine_skew_min_iff n (u j) (u i) j i b a hp hq).1 hmin
    obtain ⟨t, rfl⟩ := mem_prismLine_iff.1 hp
    obtain ⟨s, rfl⟩ := mem_prismLine_iff.1 hq
    let p' := u j + ((b + c : Euclidean.rootLatticeA n) : Euclidean.zeroSumHyperplane n) +
      t • (Euclidean.permutohedralLatticeShortestVec n j : Euclidean.zeroSumHyperplane n)
    let q' := u i + ((a + c : Euclidean.rootLatticeA n) : Euclidean.zeroSumHyperplane n) +
      s • (Euclidean.permutohedralLatticeShortestVec n i : Euclidean.zeroSumHyperplane n)
    have hdiff : p' - q' =
        (u j + (b : Euclidean.zeroSumHyperplane n) +
          t • (Euclidean.permutohedralLatticeShortestVec n j : Euclidean.zeroSumHyperplane n)) -
        (u i + (a : Euclidean.zeroSumHyperplane n) +
          s • (Euclidean.permutohedralLatticeShortestVec n i :
            Euclidean.zeroSumHyperplane n)) := by
      simp only [p', q', Submodule.coe_add]; module
    have hp' : p' ∈ prismLine n (u j) j (b + c) := mem_prismLine_iff.2 ⟨t, rfl⟩
    have hq' : q' ∈ prismLine n (u i) i (a + c) := mem_prismLine_iff.2 ⟨s, rfl⟩
    exact Or.inr ⟨j, hji, b + c, p', q', hp', hq',
      (prismLine_skew_min_iff n (u j) (u i) j i (b + c) (a + c) hp' hq').2
        (hdiff.symm ▸ hcoords),
      congrArg (Euclidean.projectAlongShortestVec n i) hdiff.symm⟩

/-- By `A_n`-translation invariance, `prismProjectedCompetitors n u i a` is independent of `a`. -/
theorem prismProjectedCompetitors_eq_zero_offset (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) :
    prismProjectedCompetitors n u i a = prismProjectedCompetitors n u i 0 := by
  refine Set.Subset.antisymm ?_ ?_
  · simpa using prismProjectedCompetitors_subset_add n u i a (-a)
  · simpa using prismProjectedCompetitors_subset_add n u i 0 a

/-- The infinite generalized prism in `H_n` surrounding `prismLine n (u i) i a`. -/
noncomputable def generalizedPrism (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) : Set (Euclidean.zeroSumHyperplane n) :=
  {x : Euclidean.zeroSumHyperplane n |
    ∀ y ∈ prismProjectedCompetitors n u i a,
      ‖Euclidean.projectAlongShortestVec n i (x - (u i + (a : Euclidean.zeroSumHyperplane n)))‖ ≤
        ‖Euclidean.projectAlongShortestVec n i
          (x - (u i + (a : Euclidean.zeroSumHyperplane n))) - y‖}

/-- Definitional unfolding of `generalizedPrism`. -/
theorem generalizedPrism_def (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) :
    generalizedPrism n u i a =
      {x : Euclidean.zeroSumHyperplane n |
        ∀ y ∈ prismProjectedCompetitors n u i a,
          ‖Euclidean.projectAlongShortestVec n i
            (x - (u i + (a : Euclidean.zeroSumHyperplane n)))‖ ≤
          ‖Euclidean.projectAlongShortestVec n i
            (x - (u i + (a : Euclidean.zeroSumHyperplane n))) - y‖} := by rfl

/-- Membership characterization for `generalizedPrism`. -/
@[grind =]
theorem mem_generalizedPrism_iff {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n} {i : Fin (n + 1)}
    {a : Euclidean.rootLatticeA n} {x : Euclidean.zeroSumHyperplane n} :
    x ∈ generalizedPrism n u i a ↔
      ∀ y ∈ prismProjectedCompetitors n u i a,
        ‖Euclidean.projectAlongShortestVec n i
          (x - (u i + (a : Euclidean.zeroSumHyperplane n)))‖ ≤
        ‖Euclidean.projectAlongShortestVec n i
          (x - (u i + (a : Euclidean.zeroSumHyperplane n))) - y‖ := by rfl

/-- Every generalized prism `generalizedPrism n u i a` is the `a`-translate of
`generalizedPrism n u i 0`. -/
theorem generalizedPrism_eq_vadd_zero_offset (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) :
    generalizedPrism n u i a =
      (a : Euclidean.zeroSumHyperplane n) +ᵥ generalizedPrism n u i 0 := by
  ext x
  simp only [mem_generalizedPrism_iff, prismProjectedCompetitors_eq_zero_offset n u i a,
    Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, ZeroMemClass.coe_zero, add_zero]
  refine forall₂_congr fun y _ ↦ ?_
  rw [show x - (u i + (a : Euclidean.zeroSumHyperplane n)) =
    (-(a : Euclidean.zeroSumHyperplane n) + x) - u i by module]

/-- `generalizedPrism n u i a` is convex. -/
theorem convex_generalizedPrism (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) : Convex ℝ (generalizedPrism n u i a) := by
  intro x₁ hx₁ x₂ hx₂ α β hα hβ hαβ
  rw [mem_generalizedPrism_iff] at hx₁ hx₂ ⊢
  have hlin : Euclidean.projectAlongShortestVec n i
      (α • x₁ + β • x₂ - (u i + (a : Euclidean.zeroSumHyperplane n))) =
      α • Euclidean.projectAlongShortestVec n i (x₁ - (u i + a)) +
      β • Euclidean.projectAlongShortestVec n i (x₂ - (u i + a)) := by
    rw [show α • x₁ + β • x₂ - (u i + (a : Euclidean.zeroSumHyperplane n)) =
        α • (x₁ - (u i + a)) + β • (x₂ - (u i + a)) by
      calc α • x₁ + β • x₂ - (u i + (a : Euclidean.zeroSumHyperplane n))
          = α • x₁ + β • x₂ - (α + β) • (u i + (a : Euclidean.zeroSumHyperplane n)) := by
            rw [hαβ, one_smul]
        _ = α • (x₁ - (u i + a)) + β • (x₂ - (u i + a)) := by module,
      map_add, map_smul, map_smul]
  rw [hlin]
  exact convex_voronoi_against (prismProjectedCompetitors n u i a) hx₁ hx₂ hα hβ hαβ

/-- `generalizedPrism n u i a` is closed. -/
theorem isClosed_generalizedPrism (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) : IsClosed (generalizedPrism n u i a) := by
  let f : Euclidean.zeroSumHyperplane n → Euclidean.zeroSumHyperplane (n - 1) := fun x ↦
    Euclidean.projectAlongShortestVec n i (x - (u i + (a : Euclidean.zeroSumHyperplane n)))
  have hf : Continuous f :=
    (LinearMap.continuous_of_finiteDimensional _).comp (continuous_id.sub continuous_const)
  rw [generalizedPrism_def]; simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_le hf.norm (show Continuous fun x ↦ f x - y from hf.sub continuous_const).norm

/-- `generalizedPrism n u i a` is Borel-measurable. -/
theorem measurableSet_generalizedPrism (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1))
    (a : Euclidean.rootLatticeA n) : MeasurableSet (generalizedPrism n u i a) :=
  (isClosed_generalizedPrism n u i a).measurableSet

/-- Union of all generalized prisms oriented in direction `i`. -/
noncomputable def prismDirectionUnion (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1)) :
    Set (Euclidean.zeroSumHyperplane n) :=
  ⋃ a : Euclidean.rootLatticeA n, generalizedPrism n u i a

/-- Definitional unfolding of `prismDirectionUnion`. -/
theorem prismDirectionUnion_def (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) (i : Fin (n + 1)) :
    prismDirectionUnion n u i = ⋃ a : Euclidean.rootLatticeA n, generalizedPrism n u i a := by rfl

/-- Membership characterization for `prismDirectionUnion`. -/
@[simp, grind =]
theorem mem_prismDirectionUnion_iff {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n} {i : Fin (n + 1)}
    {x : Euclidean.zeroSumHyperplane n} :
    x ∈ prismDirectionUnion n u i ↔
      ∃ a : Euclidean.rootLatticeA n, x ∈ generalizedPrism n u i a := by
  simp only [prismDirectionUnion_def, Set.mem_iUnion]

/-- Full arrangement `⋃_{i, a} generalizedPrism n u i a` across all `n + 1` directions in
`H_n`. -/
noncomputable def prismArrangement (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) : Set (Euclidean.zeroSumHyperplane n) :=
  ⋃ i : Fin (n + 1), prismDirectionUnion n u i

/-- Definitional unfolding of `prismArrangement`. -/
theorem prismArrangement_def (n : ℕ) [NeZero n]
    (u : Fin (n + 1) → Euclidean.zeroSumHyperplane n) :
    prismArrangement n u = ⋃ i : Fin (n + 1), prismDirectionUnion n u i := by rfl

/-- Membership characterization for `prismArrangement`. -/
@[simp, grind =]
theorem mem_prismArrangement_iff {n : ℕ} [NeZero n]
    {u : Fin (n + 1) → Euclidean.zeroSumHyperplane n} {x : Euclidean.zeroSumHyperplane n} :
    x ∈ prismArrangement n u ↔
      ∃ (i : Fin (n + 1)) (a : Euclidean.rootLatticeA n), x ∈ generalizedPrism n u i a := by
  simp only [prismArrangement_def, Set.mem_iUnion, mem_prismDirectionUnion_iff]

/-- Asymptotic Euclidean ball coverage density: `S ⊆ E` covers proportion `δ` of `E` if the volume
ratio `volume.real (S ∩ closedBall 0 R) / volume.real (closedBall 0 R)` tends to `δ` as
`R → +∞`. -/
def HasAsymptoticBallDensity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (S : Set E) (δ : ℝ) : Prop :=
  Filter.Tendsto (fun R : ℝ ↦
    volume.real (S ∩ Metric.closedBall (0 : E) R) / volume.real (Metric.closedBall (0 : E) R))
    Filter.atTop (nhds δ)

/-- Definitional unfolding of `HasAsymptoticBallDensity`. -/
theorem hasAsymptoticBallDensity_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (S : Set E) (δ : ℝ) :
    HasAsymptoticBallDensity S δ = Filter.Tendsto (fun R : ℝ ↦
      volume.real (S ∩ Metric.closedBall (0 : E) R) / volume.real (Metric.closedBall (0 : E) R))
      Filter.atTop (nhds δ) := by rfl

/-- Equivalence characterization for `HasAsymptoticBallDensity`. -/
@[simp, grind =]
theorem hasAsymptoticBallDensity_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : Set E} {δ : ℝ} :
    HasAsymptoticBallDensity S δ ↔ Filter.Tendsto (fun R : ℝ ↦
      volume.real (S ∩ Metric.closedBall (0 : E) R) / volume.real (Metric.closedBall (0 : E) R))
      Filter.atTop (nhds δ) := by rfl

end GeneralizedPrismDefs

end Papers.arxiv_2408_07112

end
