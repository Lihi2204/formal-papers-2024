module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Form Convex Hull to
   Concavity: Surface Contraction Around a Point Set", arXiv:2401.14189v1,
   https://arxiv.org/abs/2401.14189v1. Original paper copyright (c) 2024 Netzer Moriya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2401_14189.Defs

/-!
# Metric, Hausdorff, and Variational Discrepancy Counterexamples

Compiling 3D and $d$-dimensional counterexamples on genuine Euclidean/normed-space carriers
witnessing the metric-convergence, two-sided Hausdorff, open-interior volume, and unconstrained
closest-point statement discrepancies in Netzer Moriya, *Form Convex Hull to Concavity: Surface
Contraction Around a Point Set* (`arXiv:2401.14189v1`, `CC11.tex`).

## Main declarations

- `Papers.arxiv_2401_14189.exists_strictDecrease_positive_limit_counterexample`:
  strict monotone decrease `pointCloudDistSq (S (k + 1)) P < pointCloudDistSq (S k) P` from
  `S 0 = hullSurface P` on a 5-point 3D point cloud need not converge to `0` or capture all points
  of `P` (`CC11.tex:317, 380, 401`).
- `Papers.arxiv_2401_14189.hausdorffEDist_pos_of_segment_subset_of_finite`,
  `Papers.arxiv_2401_14189.hausdorffDist_pos_of_segment_subset_of_finite`, and
  `Papers.arxiv_2401_14189.exists_hullSurface_hausdorffDist_pos_three`:
  two-sided `Metric.hausdorffDist S (P : Set E)` is strictly positive whenever `S` contains a
  non-degenerate line segment and `P` is finite (`CC11.tex:386`).
- `Papers.arxiv_2401_14189.exists_open_superset_volume_lt` and
  `Papers.arxiv_2401_14189.subset_interior_disjoint_frontier`:
  unconstrained `min Vol(Int(S'))` over `P ⊆ Int(S')` has infimum `0` and is incompatible with
  `P ⊆ frontier K` for nonempty `P` (`CC11.tex:302-304`).
- `Papers.arxiv_2401_14189.forall_exists_closest_of_isCompact_nonempty`,
  `Papers.arxiv_2401_14189.exists_singleton_closest_witness`, and
  `Papers.arxiv_2401_14189.hausdorffMeasure_discretePointCloud_eq_zero`:
  the closest-point condition `∀ p ∈ P, ∃ x ∈ S' closest to p` holds for every nonempty compact
  set, including a singleton 0-simplex surface `surfaceOfFacets {{x₀}} = {x₀}` of zero
  `(d - 1)`-dimensional Hausdorff surface area (`2 ≤ d`), while discrete 0-simplex point unions also
  have `(d - 1)`-area `0` (`CC11.tex:264-268`).

## Source correspondence

- `CC11.tex` (`arXiv:2401.14189v1`):
  `CC11.tex:265, 302-304, 317, 380, 386, 401`.

## Formalization Notes

See `README.md#formalization-notes` for full prose commentary pairing each witness below with
its repaired positive counterpart in `MetricConvergence.lean` and `ContractionTheorem.lean`.
-/

public section

namespace Papers.arxiv_2401_14189

open Set Finset Filter Metric MeasureTheory
open scoped Pointwise Topology ENNReal

private noncomputable def e3Basis (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma e3Basis_apply (i j : Fin 3) :
    e3Basis i j = if i = j then (1 : ℝ) else 0 := by
  simp [e3Basis, PiLp.single_apply, eq_comm]

private lemma norm_e3Basis (i : Fin 3) : ‖e3Basis i‖ = 1 := by
  simp [e3Basis]

private lemma hullSurface_sub_nonneg_of_simplex5
    (p₀ p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin 3))
    (hp₀ : p₀ = 0) (hp₁ : p₁ = e3Basis 0) (hp₂ : p₂ = e3Basis 1) (hp₃ : p₃ = e3Basis 2)
    (hp₄ : p₄ = (1 / 4 : ℝ) • (e3Basis 0 + e3Basis 1 + e3Basis 2))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ convexHull ℝ ({p₀, p₁, p₂, p₃, p₄} : Set (EuclideanSpace ℝ (Fin 3)))) :
    (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 ≤ 1 := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {y | (∀ i, 0 ≤ y i) ∧ y 0 + y 1 + y 2 ≤ 1}
  have hKconv : Convex ℝ K := by
    intro a ha b hb u v hu hv huv
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hu (ha.1 i)) (mul_nonneg hv (hb.1 i))
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [ha.2, hb.2]
  have hsub : ({p₀, p₁, p₂, p₃, p₄} : Set (EuclideanSpace ℝ (Fin 3))) ⊆ K := by
    intro y hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · simp [K, hp₀]
    · simp only [K, hp₁, Set.mem_ofPred_eq, e3Basis_apply]
      refine ⟨fun i ↦ by split_ifs <;> norm_num, by norm_num⟩
    · simp only [K, hp₂, Set.mem_ofPred_eq, e3Basis_apply]
      refine ⟨fun i ↦ by split_ifs <;> norm_num, by norm_num⟩
    · simp only [K, hp₃, Set.mem_ofPred_eq, e3Basis_apply]
      refine ⟨fun i ↦ by split_ifs <;> norm_num, by norm_num⟩
    · simp only [K, hp₄, Set.mem_ofPred_eq, PiLp.smul_apply, PiLp.add_apply, e3Basis_apply,
        smul_eq_mul]
      refine ⟨fun i ↦ ?_, by norm_num⟩
      fin_cases i <;> norm_num
  exact convexHull_min hsub hKconv hx

private lemma notMem_interior_of_coord_zero
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : ∀ x ∈ K, ∀ i, 0 ≤ x i)
    {y : EuclideanSpace ℝ (Fin 3)} {i : Fin 3} (hy : y i = 0) :
    y ∉ interior K := by
  intro hyint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hyint
  let z : EuclideanSpace ℝ (Fin 3) := y - (r / 2) • e3Basis i
  have hzball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - y = -((r / 2) • e3Basis i) := by simp only [z]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), norm_e3Basis, mul_one]
    linarith
  have hzK := hK z (interior_subset (hball hzball)) i
  have hzi : z i = -(r / 2) := by
    simp [z, hy, e3Basis_apply]
  linarith

private lemma notMem_interior_of_sum_one
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : ∀ x ∈ K, x 0 + x 1 + x 2 ≤ 1)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 + y 1 + y 2 = 1) :
    y ∉ interior K := by
  intro hyint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hyint
  let z : EuclideanSpace ℝ (Fin 3) := y + (r / 2) • e3Basis 0
  have hzball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - y = (r / 2) • e3Basis 0 := by simp [z]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), norm_e3Basis, mul_one]
    linarith
  have hzK := hK z (interior_subset (hball hzball))
  have hsum : z 0 + z 1 + z 2 = 1 + r / 2 := by
    simp only [z, PiLp.add_apply, PiLp.smul_apply, e3Basis_apply, smul_eq_mul]
    norm_num
    linarith
  linarith


private lemma fivePointCounterexample_hull_geometry [DecidableEq (EuclideanSpace ℝ (Fin 3))] :
    let p₀ : EuclideanSpace ℝ (Fin 3) := 0
    let p₁ : EuclideanSpace ℝ (Fin 3) := e3Basis 0
    let p₂ : EuclideanSpace ℝ (Fin 3) := e3Basis 1
    let p₃ : EuclideanSpace ℝ (Fin 3) := e3Basis 2
    let p₄ : EuclideanSpace ℝ (Fin 3) := (1 / 4 : ℝ) • (e3Basis 0 + e3Basis 1 + e3Basis 2)
    let P : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁, p₂, p₃, p₄}
    let b : EuclideanSpace ℝ (Fin 3) := (1 / 4 : ℝ) • (e3Basis 0 + e3Basis 1)
    P.card = 5 ∧ p₀ ∈ hullSurface P ∧ p₁ ∈ hullSurface P ∧ p₂ ∈ hullSurface P ∧
      p₃ ∈ hullSurface P ∧ b ∈ hullSurface P ∧
      ∀ y ∈ hullSurface P, (1 / 16 : ℝ) ≤ dist p₄ y := by
  intro p₀ p₁ p₂ p₃ p₄ P b
  have hPcoe : (P : Set (EuclideanSpace ℝ (Fin 3))) = {p₀, p₁, p₂, p₃, p₄} := by simp [P]
  have hp01 : p₀ ≠ p₁ := fun h ↦ by simpa [p₀, p₁, e3Basis_apply] using congrArg (· 0) h
  have hp02 : p₀ ≠ p₂ := fun h ↦ by simpa [p₀, p₂, e3Basis_apply] using congrArg (· 1) h
  have hp03 : p₀ ≠ p₃ := fun h ↦ by simpa [p₀, p₃, e3Basis_apply] using congrArg (· 2) h
  have hp04 : p₀ ≠ p₄ := fun h ↦ by simpa [p₀, p₄, e3Basis_apply] using congrArg (· 0) h
  have hp12 : p₁ ≠ p₂ := fun h ↦ by simpa [p₁, p₂, e3Basis_apply] using congrArg (· 0) h
  have hp13 : p₁ ≠ p₃ := fun h ↦ by simpa [p₁, p₃, e3Basis_apply] using congrArg (· 0) h
  have hp14 : p₁ ≠ p₄ := fun h ↦ by simpa [p₁, p₄, e3Basis_apply] using congrArg (· 0) h
  have hp23 : p₂ ≠ p₃ := fun h ↦ by simpa [p₂, p₃, e3Basis_apply] using congrArg (· 1) h
  have hp24 : p₂ ≠ p₄ := fun h ↦ by simpa [p₂, p₄, e3Basis_apply] using congrArg (· 1) h
  have hp34 : p₃ ≠ p₄ := fun h ↦ by simpa [p₃, p₄, e3Basis_apply] using congrArg (· 2) h
  have hPcard : P.card = 5 := by
    simp only [P]
    rw [Finset.card_insert_of_notMem (by simp [hp01, hp02, hp03, hp04]),
      Finset.card_insert_of_notMem (by simp [hp12, hp13, hp14]),
      Finset.card_insert_of_notMem (by simp [hp23, hp24]),
      Finset.card_insert_of_notMem (by simp [hp34]), Finset.card_singleton]
  have hPbounds : ∀ x ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))),
      (∀ i, 0 ≤ x i) ∧ x 0 + x 1 + x 2 ≤ 1 := fun x hx ↦ by
    rw [hPcoe] at hx
    exact hullSurface_sub_nonneg_of_simplex5 p₀ p₁ p₂ p₃ p₄ rfl rfl rfl rfl rfl hx
  have hp_mem_hull {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ P) :
      q ∈ closure (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) :=
    subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hq))
  have hp₀_surf : p₀ ∈ hullSurface P := mem_hullSurface_iff.mpr ⟨hp_mem_hull (by simp [P]),
    notMem_interior_of_coord_zero (fun x hx ↦ (hPbounds x hx).1) (i := 0) (by simp [p₀])⟩
  have hp₁_surf : p₁ ∈ hullSurface P := mem_hullSurface_iff.mpr ⟨hp_mem_hull (by simp [P]),
    notMem_interior_of_sum_one (fun x hx ↦ (hPbounds x hx).2) (by simp [p₁, e3Basis_apply])⟩
  have hp₂_surf : p₂ ∈ hullSurface P := mem_hullSurface_iff.mpr ⟨hp_mem_hull (by simp [P]),
    notMem_interior_of_sum_one (fun x hx ↦ (hPbounds x hx).2) (by simp [p₂, e3Basis_apply])⟩
  have hp₃_surf : p₃ ∈ hullSurface P := mem_hullSurface_iff.mpr ⟨hp_mem_hull (by simp [P]),
    notMem_interior_of_sum_one (fun x hx ↦ (hPbounds x hx).2) (by simp [p₃, e3Basis_apply])⟩
  have hb_hull : b ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine mem_convexHull_of_exists_fintype ![1 / 2, 1 / 4, 1 / 4] ![p₀, p₁, p₂]
      (fun i ↦ by fin_cases i <;> norm_num) (by rw [Fin.sum_univ_three]; norm_num)
      (fun i ↦ by fin_cases i <;> simp [P]) ?_
    rw [Fin.sum_univ_three]; ext i
    simp only [b, p₀, p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      smul_zero, zero_add, PiLp.add_apply, PiLp.smul_apply, e3Basis_apply, smul_eq_mul]
    fin_cases i <;> norm_num
  have hb_surf : b ∈ hullSurface P := mem_hullSurface_iff.mpr ⟨subset_closure hb_hull,
    notMem_interior_of_coord_zero (fun x hx ↦ (hPbounds x hx).1) (i := 2)
      (by simp [b, e3Basis_apply])⟩
  have hball_int : Metric.ball p₄ (1 / 16 : ℝ) ⊆
      interior (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) := by
    refine interior_maximal (fun y hy ↦ ?_) Metric.isOpen_ball
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hcoord (i : Fin 3) : 3 / 16 < y i ∧ y i < 5 / 16 := by
      have hle : |y i - p₄ i| ≤ ‖y - p₄‖ := PiLp.norm_apply_le (y - p₄) i
      have hp4i : p₄ i = 1 / 4 := by
        simp only [p₄, PiLp.smul_apply, PiLp.add_apply, e3Basis_apply, smul_eq_mul]
        fin_cases i <;> norm_num
      obtain ⟨hl, hu⟩ := abs_lt.mp (hp4i ▸ hle.trans_lt hy)
      exact ⟨by linarith, by linarith⟩
    refine mem_convexHull_of_exists_fintype ![1 - (y 0 + y 1 + y 2), y 0, y 1, y 2]
      ![p₀, p₁, p₂, p₃] ?_ ?_ (fun i ↦ by fin_cases i <;> simp [P]) ?_
    · intro i; fin_cases i
      · dsimp; linarith [(hcoord 0).2, (hcoord 1).2, (hcoord 2).2]
      · dsimp; linarith [(hcoord 0).1]
      · dsimp; linarith [(hcoord 1).1]
      · dsimp; linarith [(hcoord 2).1]
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ext i
      simp only [p₀, p₁, p₂, p₃, smul_zero, zero_add, PiLp.add_apply, PiLp.smul_apply,
        e3Basis_apply, smul_eq_mul]
      fin_cases i <;> norm_num
  refine ⟨hPcard, hp₀_surf, hp₁_surf, hp₂_surf, hp₃_surf, hb_surf, fun y hy ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hyball : y ∈ Metric.ball p₄ (1 / 16 : ℝ) := by rwa [Metric.mem_ball, dist_comm]
  exact (mem_hullSurface_iff.mp hy).2 (hball_int hyball)

/-- Counterexample showing strict monotone decrease does not force convergence to `0`: there exist
a 5-point cloud `P` in `EuclideanSpace ℝ (Fin 3)` (a non-degenerate tetrahedron plus an interior
point) and a sequence of closed nonempty surfaces `S : ℕ → Set (EuclideanSpace ℝ (Fin 3))` starting
at `S 0 = hullSurface P` such that `∀ k, pointCloudDistSq (S (k + 1)) P < pointCloudDistSq (S k) P`,
yet `0 < ⨅ k, pointCloudDistSq (S k) P` and `∀ m, ¬ ((P : Set _) ⊆ S m)`. -/
theorem exists_strictDecrease_positive_limit_counterexample :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3)))
      (S : ℕ → Set (EuclideanSpace ℝ (Fin 3))),
      P.card = 5 ∧ S 0 = hullSurface P ∧
      (∀ k, IsClosed (S k) ∧ (S k).Nonempty) ∧
      (∀ k, pointCloudDistSq (S (k + 1)) P < pointCloudDistSq (S k) P) ∧
      0 < ⨅ k, pointCloudDistSq (S k) P ∧
      ∀ m, ¬ ((P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ S m) := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 3) := 0
  let p₁ : EuclideanSpace ℝ (Fin 3) := e3Basis 0
  let p₂ : EuclideanSpace ℝ (Fin 3) := e3Basis 1
  let p₃ : EuclideanSpace ℝ (Fin 3) := e3Basis 2
  let p₄ : EuclideanSpace ℝ (Fin 3) := (1 / 4 : ℝ) • (e3Basis 0 + e3Basis 1 + e3Basis 2)
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := {p₀, p₁, p₂, p₃, p₄}
  let b : EuclideanSpace ℝ (Fin 3) := (1 / 4 : ℝ) • (e3Basis 0 + e3Basis 1)
  obtain ⟨hPcard, hp₀_surf, hp₁_surf, hp₂_surf, hp₃_surf, -, hsurf_dist⟩ :=
    fivePointCounterexample_hull_geometry
  let r : ℕ → ℝ := fun k ↦ (1 / 32 : ℝ) + (1 / 32 : ℝ) / (2 : ℝ) ^ k
  have hr_gt : ∀ k, (1 / 32 : ℝ) < r k := fun k ↦ by
    dsimp [r]
    have : (0 : ℝ) < (1 / 32 : ℝ) / (2 : ℝ) ^ k := by positivity
    linarith
  have hr_le : ∀ k, 1 ≤ k → r k ≤ 3 / 64 := fun k hk ↦ by
    dsimp [r]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k := by gcongr; norm_num
      simpa using this
    have hdiv : (1 / 32 : ℝ) / (2 : ℝ) ^ k ≤ (1 / 32 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow
    linarith
  have hr_dec : ∀ k, r (k + 1) < r k := fun k ↦ by
    dsimp [r]
    have hpow : (2 : ℝ) ^ k < (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      linarith
    have hdiv : (1 / 32 : ℝ) / (2 : ℝ) ^ (k + 1) < (1 / 32 : ℝ) / (2 : ℝ) ^ k :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hpow
    linarith
  let q : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ p₄ - r k • e3Basis 2
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun k ↦ if k = 0 then hullSurface P else hullSurface P ∪ segment ℝ b (q k)
  have hS0 : S 0 = hullSurface P := rfl
  have hS_closed : ∀ k, IsClosed (S k) ∧ (S k).Nonempty := by
    intro k
    by_cases hk : k = 0
    · subst hk
      exact ⟨isClosed_hullSurface P, ⟨p₀, hp₀_surf⟩⟩
    · have hSk : S k = hullSurface P ∪ segment ℝ b (q k) := by simp [S, hk]
      rw [hSk]
      refine ⟨(isClosed_hullSurface P).union ?_, ⟨p₀, Or.inl hp₀_surf⟩⟩
      rw [← convexHull_pair]
      exact (({b, q k} : Set _).toFinite.isCompact_convexHull ℝ).isClosed
  have hinfDist_hull_eq_zero : ∀ k, ∀ p ∈ ({p₀, p₁, p₂, p₃} : Finset _),
      Metric.infDist p (S k) = 0 := by
    intro k p hp
    have hpsurf : p ∈ hullSurface P := by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hp₀_surf
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hp₁_surf
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hp₂_surf
      rw [Finset.mem_singleton] at hp
      exact hp ▸ hp₃_surf
    have hpSk : p ∈ S k := by
      by_cases hk : k = 0
      · simp [S, hk, hpsurf]
      · simp [S, hk, hpsurf]
    exact Metric.infDist_zero_of_mem hpSk
  have hdistSq_eq : ∀ k, pointCloudDistSq (S k) P = (Metric.infDist p₄ (S k)) ^ 2 := by
    intro k
    rw [pointCloudDistSq_def]
    refine Finset.sum_eq_single p₄ (fun p hpP hpne ↦ ?_) (fun hnot ↦ ?_)
    · have hp4' : p ∈ ({p₀, p₁, p₂, p₃} : Finset _) := by
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hpP ⊢
        rcases hpP with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact False.elim (hpne rfl)
      rw [hinfDist_hull_eq_zero k p hp4', sq, mul_zero]
    · exact False.elim (hnot (by simp [P]))
  have hinf_pos : ∀ k, 1 ≤ k → Metric.infDist p₄ (S k) = r k := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hSk_eq : S k = hullSurface P ∪ segment ℝ b (q k) := by simp [S, hk0]
    have hq_dist : dist p₄ (q k) = r k := by
      rw [dist_eq_norm]
      have hsub : p₄ - q k = r k • e3Basis 2 := by simp [q]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [hr_gt k]), norm_e3Basis, mul_one]
    have hq_mem : q k ∈ S k := by
      rw [hSk_eq]
      exact Or.inr (right_mem_segment ℝ b (q k))
    refine le_antisymm ?_ ?_
    · exact hq_dist ▸ Metric.infDist_le_dist_of_mem hq_mem
    · rw [Metric.le_infDist (hS_closed k).2]
      intro y hy
      rw [hSk_eq] at hy
      rcases hy with hy_surf | hy_seg
      · exact (hr_le k hk).trans (by linarith [hsurf_dist y hy_surf])
      · obtain ⟨u, v, hu, hv, huv, rfl⟩ := hy_seg
        have hv1 : v ≤ 1 := by linarith
        have hy2 : (u • b + v • q k) 2 = v * (1 / 4 - r k) := by
          simp only [b, q, p₄, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
            e3Basis_apply, smul_eq_mul]
          norm_num
        have hp42 : p₄ 2 = 1 / 4 := by
          simp [p₄, e3Basis_apply]
        have hpos_coeff : 0 ≤ 1 / 4 - r k := by linarith [hr_le k hk]
        have hle_coord : (u • b + v • q k) 2 ≤ 1 / 4 - r k := by
          rw [hy2]
          nlinarith
        have hdiff_le : r k ≤ |p₄ 2 - (u • b + v • q k) 2| := by
          have : r k ≤ p₄ 2 - (u • b + v • q k) 2 := by linarith
          exact this.trans (le_abs_self _)
        have hnorm_le : |p₄ 2 - (u • b + v • q k) 2| ≤ ‖p₄ - (u • b + v • q k)‖ :=
          PiLp.norm_apply_le (p₄ - (u • b + v • q k)) 2
        simpa [dist_eq_norm] using hdiff_le.trans hnorm_le
  have hinf_zero : (1 / 16 : ℝ) ≤ Metric.infDist p₄ (S 0) := by
    rw [hS0, Metric.le_infDist (by rw [← hS0]; exact (hS_closed 0).2)]
    exact hsurf_dist
  have hstrict : ∀ k, pointCloudDistSq (S (k + 1)) P < pointCloudDistSq (S k) P := by
    intro k
    rw [hdistSq_eq (k + 1), hdistSq_eq k, hinf_pos (k + 1) (by omega)]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hr1 : r 1 = 3 / 64 := by simp [r]; norm_num
      rw [hr1]
      have h0 : 0 ≤ Metric.infDist p₄ (S 0) := Metric.infDist_nonneg
      nlinarith
    · rw [hinf_pos k hkpos]
      have hpos1 : 0 < r (k + 1) := (hr_gt (k + 1)).trans' (by norm_num)
      have hlt := hr_dec k
      nlinarith
  have hlower : ∀ k, (1 / 32 : ℝ) ^ 2 ≤ pointCloudDistSq (S k) P := by
    intro k
    rw [hdistSq_eq k]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have : (1 / 32 : ℝ) ≤ Metric.infDist p₄ (S 0) := by linarith
      nlinarith
    · rw [hinf_pos k hkpos]
      have : (1 / 32 : ℝ) ≤ r k := (hr_gt k).le
      nlinarith
  have hinf_pos_lim : 0 < ⨅ k, pointCloudDistSq (S k) P := by
    have hne : Nonempty ℕ := ⟨0⟩
    have hle : (1 / 32 : ℝ) ^ 2 ≤ ⨅ k, pointCloudDistSq (S k) P := le_ciInf hlower
    linarith [show (0 : ℝ) < (1 / 32 : ℝ) ^ 2 by norm_num]
  refine ⟨P, S, hPcard, hS0, hS_closed, hstrict, hinf_pos_lim, fun m hsub ↦ ?_⟩
  have hp4m : p₄ ∈ S m := hsub (by simp [P])
  have h0 : Metric.infDist p₄ (S m) = 0 := Metric.infDist_zero_of_mem hp4m
  have hle := hlower m
  rw [hdistSq_eq m, h0] at hle
  norm_num at hle

/-- In any real normed space, the Hausdorff edistance from any set `S` containing a non-degenerate
line segment `segment ℝ a b` (`a ≠ b`) to a finite set `P` is strictly positive. -/
theorem hausdorffEDist_pos_of_segment_subset_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Finset E} {S : Set E} {a b : E} (hab : a ≠ b)
    (hseg : segment ℝ a b ⊆ S) :
    0 < Metric.hausdorffEDist S (P : Set E) := by
  have hinf_seg : (segment ℝ a b).Infinite := by
    have hinj : Function.Injective (AffineMap.lineMap (k := ℝ) a b) := by
      intro t s hts
      have h : a = b ∨ t = s := by simpa using congrArg (fun v ↦ v - a) hts
      exact h.resolve_left hab
    rw [segment_eq_image_lineMap]
    exact (Set.Icc_infinite zero_lt_one).image hinj.injOn
  have hdiff : (segment ℝ a b \ (P : Set E)).Nonempty :=
    (hinf_seg.sdiff P.finite_toSet).nonempty
  obtain ⟨x, hxseg, hxP⟩ := hdiff
  have hxS : x ∈ S := hseg hxseg
  have hpos : 0 < Metric.infEDist x (P : Set E) :=
    Metric.infEDist_pos_iff_notMem_closure.mpr (by rwa [P.finite_toSet.isClosed.closure_eq])
  exact hpos.trans_le (Metric.infEDist_le_hausdorffEDist_of_mem hxS)

/-- Lower bound on two-sided Hausdorff distance for any nonempty finite point cloud `P` and any
bounded set `S` containing a non-degenerate line segment `segment ℝ a b` (`a ≠ b`):
`0 < Metric.hausdorffDist S (P : Set E)`. (Both `P.Nonempty` and `Bornology.IsBounded S` are
required because Mathlib totalizes `hausdorffDist _ ∅ = 0` and `ENNReal.toReal ⊤ = 0`.) -/
theorem hausdorffDist_pos_of_segment_subset_of_finite {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Finset E} (hP : P.Nonempty) {S : Set E}
    (hSbd : Bornology.IsBounded S) {a b : E} (hab : a ≠ b) (hseg : segment ℝ a b ⊆ S) :
    0 < Metric.hausdorffDist S (P : Set E) := by
  have hSne : S.Nonempty := ⟨a, hseg (left_mem_segment ℝ a b)⟩
  have hfin : Metric.hausdorffEDist S (P : Set E) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hSne (Finset.coe_nonempty.mpr hP)
      hSbd P.finite_toSet.isBounded
  have hpos : 0 < Metric.hausdorffEDist S (P : Set E) :=
    hausdorffEDist_pos_of_segment_subset_of_finite hab hseg
  rw [Metric.hausdorffDist]
  exact ENNReal.toReal_pos hpos.ne' hfin

/-- Concrete 3D witness showing that the standard tetrahedron `P` in `EuclideanSpace ℝ (Fin 3)`
satisfies `0 < Metric.hausdorffDist (hullSurface P) (P : Set _)`. -/
theorem exists_hullSurface_hausdorffDist_pos_three :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 3)),
      P.Nonempty ∧
      0 < Metric.hausdorffDist (hullSurface P) (P : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  let P : Finset (EuclideanSpace ℝ (Fin 3)) := {0, e3Basis 0, e3Basis 1, e3Basis 2}
  have hP : P.Nonempty := ⟨0, by simp [P]⟩
  have hbd : Bornology.IsBounded (hullSurface P) := (isCompact_hullSurface P).isBounded
  have hne : (0 : EuclideanSpace ℝ (Fin 3)) ≠ e3Basis 0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
    simp [e3Basis_apply] at this
  have hseg : segment ℝ (0 : EuclideanSpace ℝ (Fin 3)) (e3Basis 0) ⊆ hullSurface P := by
    intro y hy
    rw [mem_hullSurface_iff]
    have hy_hull : y ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) :=
      segment_subset_convexHull (by simp [P]) (by simp [P]) hy
    have hnonneg : ∀ x ∈ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))), ∀ i, 0 ≤ x i := by
      intro x hx
      refine (hullSurface_sub_nonneg_of_simplex5 0 (e3Basis 0) (e3Basis 1) (e3Basis 2)
        ((1 / 4 : ℝ) • (e3Basis 0 + e3Basis 1 + e3Basis 2)) rfl rfl rfl rfl rfl ?_).1
      exact convexHull_mono (by
        intro z hz
        simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
        tauto) hx
    have hy2 : y 2 = 0 := by
      obtain ⟨u, v, _, _, _, rfl⟩ := hy
      simp [e3Basis_apply]
    exact ⟨subset_closure hy_hull, notMem_interior_of_coord_zero hnonneg hy2⟩
  exact ⟨P, hP, hausdorffDist_pos_of_segment_subset_of_finite hP hbd hne hseg⟩


/-- For any finite point cloud `P` in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`) and any `ε > 0`, there
exists a bounded open set `U` containing `P` with `MeasureTheory.volume U < ENNReal.ofReal ε`. -/
theorem exists_open_superset_volume_lt {d : ℕ} (hd : 1 ≤ d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ Bornology.IsBounded U ∧ (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ U ∧
      MeasureTheory.volume U < ENNReal.ofReal ε := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · refine ⟨∅, isOpen_empty, Bornology.isBounded_empty, by simp, ?_⟩
    simpa using ENNReal.ofReal_pos.mpr hε
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let c : ENNReal := MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    have hc_top : c ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
    let V : ℝ := c.toReal + 1
    have hV_pos : 0 < V := by dsimp [V]; positivity
    have hc_le : c ≤ ENNReal.ofReal V := by
      rw [← ENNReal.ofReal_toReal hc_top]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    let r : ℝ := min 1 (ε / (2 * (P.card : ℝ) * V))
    have hcard_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
    have hr_pos : 0 < r := lt_min zero_lt_one (by positivity)
    have hr_le_one : r ≤ 1 := min_le_left _ _
    have hr_pow : r ^ d ≤ r := by
      simpa using pow_le_pow_of_le_one hr_pos.le hr_le_one hd
    let U : Set (EuclideanSpace ℝ (Fin d)) := ⋃ p ∈ P, Metric.ball p r
    refine ⟨U, isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, ?_, ?_, ?_⟩
    · exact (Bornology.isBounded_biUnion_finset P).mpr fun _ _ ↦ Metric.isBounded_ball
    · intro p hp
      exact Set.mem_biUnion (Finset.mem_coe.mp hp) (Metric.mem_ball_self hr_pos)
    · have hc_eq : c = ENNReal.ofReal (√Real.pi ^ Fintype.card (Fin d) /
          Real.Gamma ((Fintype.card (Fin d) : ℝ) / 2 + 1)) := by
        simpa [c] using EuclideanSpace.volume_ball (Fin d) 0 1
      have hvol_ball (p : EuclideanSpace ℝ (Fin d)) :
          MeasureTheory.volume (Metric.ball p r) = ENNReal.ofReal (r ^ d) * c := by
        rw [EuclideanSpace.volume_ball (Fin d) p r, hc_eq, Fintype.card_fin,
          ENNReal.ofReal_pow hr_pos.le]
      have hvol_le : MeasureTheory.volume U ≤
          (P.card : ENNReal) * (ENNReal.ofReal r * ENNReal.ofReal V) := by
        calc MeasureTheory.volume U
            ≤ ∑ p ∈ P, MeasureTheory.volume (Metric.ball p r) :=
              MeasureTheory.measure_biUnion_finset_le P (fun p ↦ Metric.ball p r)
          _ = ∑ _ ∈ P, ENNReal.ofReal (r ^ d) * c := by
              refine Finset.sum_congr rfl fun p _ ↦ hvol_ball p
          _ ≤ ∑ _ ∈ P, ENNReal.ofReal r * ENNReal.ofReal V := by
              refine Finset.sum_le_sum fun _ _ ↦ ?_
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal hr_pow) hc_le
          _ = (P.card : ENNReal) * (ENNReal.ofReal r * ENNReal.ofReal V) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hr_bound : (P.card : ℝ) * r * V ≤ ε / 2 := by
        have hle : r ≤ ε / (2 * (P.card : ℝ) * V) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hle hcard_pos.le
        have hmul2 := mul_le_mul_of_nonneg_right hmul hV_pos.le
        have heq : (P.card : ℝ) * (ε / (2 * (P.card : ℝ) * V)) * V = ε / 2 := by
          field_simp [hcard_pos.ne', hV_pos.ne']
        linarith
      have henn_eq : (P.card : ENNReal) * (ENNReal.ofReal r * ENNReal.ofReal V) =
          ENNReal.ofReal ((P.card : ℝ) * r * V) := by
        rw [← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
      rw [henn_eq] at hvol_le
      exact hvol_le.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith))

/-- Simultaneously requiring `(P : Set E) ⊆ interior K` and `(P : Set E) ⊆ frontier K` is
impossible for any nonempty point cloud `P`. -/
theorem subset_interior_disjoint_frontier {E : Type*} [TopologicalSpace E] {P : Finset E}
    (hP : P.Nonempty) {K : Set E} (hint : (P : Set E) ⊆ interior K) :
    ¬ ((P : Set E) ⊆ frontier K) := by
  intro hfr
  obtain ⟨p, hp⟩ := hP
  exact (hfr (Finset.mem_coe.mpr hp)).2 (hint (Finset.mem_coe.mpr hp))

/-- Every nonempty compact set `S'` satisfies `∀ p ∈ P, ∃ x ∈ S', ∀ y ∈ S', dist p x ≤ dist p y`,
showing that existence of a closest point in `S'` does not force `P ⊆ S'`. -/
theorem forall_exists_closest_of_isCompact_nonempty {E : Type*} [PseudoMetricSpace E]
    (P : Finset E) {S' : Set E} (hS' : IsCompact S') (hS'ne : S'.Nonempty) :
    ∀ p ∈ P, ∃ x ∈ S', ∀ y ∈ S', dist p x ≤ dist p y := by
  intro p _
  obtain ⟨x, hxS', hx⟩ :=
    hS'.exists_isMinOn hS'ne (continuous_const.dist continuous_id).continuousOn
  exact ⟨x, hxS', fun y hy ↦ hx hy⟩

/-- Concrete zero-area singleton surface witness in `EuclideanSpace ℝ (Fin d)` (`2 ≤ d`): the
1-facet family `{{x₀}}` is a non-crossing facet family assembling `surfaceOfFacets {{x₀}} = {x₀}`,
has `(d - 1)`-dimensional Hausdorff surface area `0` and `d`-dimensional Lebesgue volume `0`, and
satisfies the unconstrained closest-point condition for every point cloud `P`. -/
theorem exists_singleton_closest_witness {d : ℕ} (hd : 2 ≤ d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let ℱ₀ : Finset (Set (EuclideanSpace ℝ (Fin d))) := {{x₀}}
    IsNonCrossingFacetFamily ℱ₀ ∧
      surfaceOfFacets ℱ₀ = {x₀} ∧
      IsCompact (surfaceOfFacets ℱ₀) ∧
      (surfaceOfFacets ℱ₀).Nonempty ∧
      μH[((d - 1 : ℕ) : ℝ)] (surfaceOfFacets ℱ₀) = 0 ∧
      MeasureTheory.volume (surfaceOfFacets ℱ₀) = 0 ∧
      (∀ p ∈ P, ∃ x ∈ surfaceOfFacets ℱ₀,
        ∀ y ∈ surfaceOfFacets ℱ₀, dist p x ≤ dist p y) := by
  intro ℱ₀
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd_pos : 0 < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsurf : surfaceOfFacets ℱ₀ = {x₀} := surfaceOfFacets_singleton {x₀}
  refine ⟨isNonCrossingFacetFamily_singleton (Set.singleton_nonempty x₀) ⟨{x₀}, by simp⟩,
    hsurf, hsurf ▸ isCompact_singleton, hsurf ▸ Set.singleton_nonempty x₀, ?_, ?_,
    hsurf ▸ forall_exists_closest_of_isCompact_nonempty P isCompact_singleton
      (Set.singleton_nonempty x₀)⟩
  · rw [hsurf]
    exact (MeasureTheory.Measure.nullSingletonClass_hausdorff _ hd_pos).measure_singleton x₀
  · rw [hsurf]
    simp

/-- Degenerate 0-simplex point-union witness (`CC11.tex:264-268`): in `EuclideanSpace ℝ (Fin d)`
(`2 ≤ d`), if facets are not required to be `(d - 1)`-simplices forming a closed `(d - 1)`-sphere,
the discrete 0-simplex family `P.image ({·})` is non-crossing, interpolates `P`, and has
`(d - 1)`-dimensional Hausdorff surface area `0`. -/
theorem hausdorffMeasure_discretePointCloud_eq_zero {d : ℕ} (hd : 2 ≤ d)
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    let ℱ_pts : Finset (Set (EuclideanSpace ℝ (Fin d))) := P.image (fun p ↦ ({p} : Set _))
    IsNonCrossingFacetFamily ℱ_pts ∧
      (P : Set (EuclideanSpace ℝ (Fin d))) ⊆ surfaceOfFacets ℱ_pts ∧
      μH[((d - 1 : ℕ) : ℝ)] (surfaceOfFacets ℱ_pts) = 0 := by
  classical
  intro ℱ_pts
  have hd_pos : 0 < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨isNonCrossingFacetFamily_iff.mpr ⟨fun F hF ↦ ?_, fun F₁ h₁ F₂ h₂ hne ↦ ?_⟩,
    fun p hp ↦ ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hF
    exact ⟨Set.singleton_nonempty p, ⟨{p}, by simp⟩⟩
  · obtain ⟨p₁, -, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨p₂, -, rfl⟩ := Finset.mem_image.mp h₂
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg _ h)
    intro x ⟨hx₁, hx₂⟩
    exact False.elim (hpne ((Set.mem_singleton_iff.mp hx₁).symm.trans
      (Set.mem_singleton_iff.mp hx₂)))
  · exact mem_surfaceOfFacets_iff.mpr
      ⟨{p}, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hp), Set.mem_singleton p⟩
  · rw [surfaceOfFacets_def, ← nonpos_iff_eq_zero]
    refine (MeasureTheory.measure_biUnion_finset_le ℱ_pts id).trans ?_
    rw [nonpos_iff_eq_zero, Finset.sum_eq_zero_iff]
    intro F hF
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hF
    exact (MeasureTheory.Measure.nullSingletonClass_hausdorff _ hd_pos).measure_singleton p

end Papers.arxiv_2401_14189
