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
public import Papers.arxiv_2401_14189.ContractionTheorem
public import Papers.arxiv_2401_14189.MetricConvergence

/-!
# Unconditional Variational Existence, 3D Concave Witnesses, and 1D Sharpness

Unconditional existence of a minimal-Hausdorff-area sphere-homeomorphic `(d - 1)`-simplicial
surface (`CC11.tex:264-268`), intended-domain 3D witnesses in `EuclideanSpace ℝ (Fin 3)`
instantiating both the discrete and continuous *Point Cloud Contraction Theorems* of Netzer Moriya,
*Form Convex Hull to Concavity: Surface Contraction Around a Point Set* (`arXiv:2401.14189v1`,
`CC11.tex`), and one-dimensional sphere-topology sharpness results in `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

- **Intended-domain 3D concave contraction witnesses**:
  - `Papers.arxiv_2401_14189.exists_threeDim_concave_contraction_witness`: constructs the
    explicit 5-point cloud `P = {0, e₀, e₁, e₂, (1/4, 1/4, 1/4)}` in `EuclideanSpace ℝ (Fin 3)` and
    instantiates `pointCloud_contraction_theorem` to exhibit a compact star-shaped body
    `B₁ ⊆ convexHull ℝ P` and a non-crossing triangular facet family `ℱ₁` such that
    `surfaceOfFacets ℱ₁ = frontier B₁`, `frontier B₁ ≃ₜ S²`, `(P : Set _) ⊆ frontier B₁`,
    `volume B₁ < volume (convexHull ℝ P)`, and `¬ Convex ℝ B₁`.
  - `Papers.arxiv_2401_14189.exists_threeDim_continuous_concave_witness`: instantiates
    `continuous_pointCloud_contraction_theorem` on the same 5-point 3D cloud `P`, exhibiting a
    continuous deformation `(B_t, S_t, ℱ_t, H)` with `ContinuousOn` homotopy `H`, strict Lebesgue
    volume decrease `volume (B_t t₂) < volume (B_t t₁)` for all `0 ≤ t₁ < t₂ ≤ 1`, and a non-convex
    terminal body `¬ Convex ℝ (B_t 1)`.
- **One-dimensional sphere-topology sharpness (`2 ≤ Module.finrank ℝ E`)**:
  - `Papers.arxiv_2401_14189.not_exists_sphere_homeomorph_containing_three_dim_one`: proves
    `Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1` and shows that no subset homeomorphic to the
    unit 0-sphere can contain a finite point cloud of cardinality `≥ 3`.
  - `Papers.arxiv_2401_14189.exists_fullDim_dim_one_without_sphere_contraction`: exhibits an
    explicit 3-point cloud `P = {0, e₀, 2 • e₀}` in `EuclideanSpace ℝ (Fin 1)` with nonempty
    convex-hull interior for which no sphere-homeomorphic subset contains `P`.
- **Unconditional Hausdorff-area variational existence (`CC11.tex:264-268`)**:
  - `Papers.arxiv_2401_14189.exists_min_hausdorffArea_admissible_surface`: proves without any
    caller-supplied candidate-pool binder that over all closed sphere-homeomorphic non-crossing
    `(d - 1)`-simplicial surfaces with vertices in `P` (`IsAdmissiblePointCloudSurface P ℱ`), there
    exists an area-minimizing `ℱ_opt` with finite `(d - 1)`-dimensional Hausdorff surface measure.

## Source correspondence

- `CC11.tex` (`arXiv:2401.14189v1`):
  - Section 2 (`CC11.tex:206-274`) & Section 3,
    `\label{thm:Contraction to Point Cloud Envelope}` (`CC11.tex:282-323`).

## Formalization Notes

Demonstrates non-vacuity of the repaired hypotheses (`2 ≤ Module.finrank ℝ E` and
`(interior (convexHull ℝ P)).Nonempty`) in `ContractionTheorem.lean` and topological sharpness of
the dimension bound `d ≥ 2`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_14189

open Set Finset Filter Metric MeasureTheory
open scoped Pointwise Topology

/-! ### 1. Intended-domain 3D concave contraction witnesses -/

section ThreeDimConcaveWitness

private noncomputable def e3Single (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma e3Single_apply (i j : Fin 3) :
    e3Single i j = if i = j then (1 : ℝ) else 0 := by
  simp [e3Single, PiLp.single_apply, eq_comm]

private noncomputable def fivePointCloud3D : Finset (EuclideanSpace ℝ (Fin 3)) := by
  classical
  exact Finset.univ.image
    ![0, e3Single 0, e3Single 1, e3Single 2,
      (1 / 4 : ℝ) • (e3Single 0 + e3Single 1 + e3Single 2)]

private noncomputable def interiorCenter3D : EuclideanSpace ℝ (Fin 3) :=
  (1 / 4 : ℝ) • (e3Single 0 + e3Single 1 + e3Single 2)

private lemma card_fivePointCloud3D_and_mem_interior :
    fivePointCloud3D.card = 5 ∧
      interiorCenter3D ∈ fivePointCloud3D ∧
      interiorCenter3D ∈
        interior (convexHull ℝ (fivePointCloud3D : Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 3) := 0
  let p₁ : EuclideanSpace ℝ (Fin 3) := e3Single 0
  let p₂ : EuclideanSpace ℝ (Fin 3) := e3Single 1
  let p₃ : EuclideanSpace ℝ (Fin 3) := e3Single 2
  let p₄ : EuclideanSpace ℝ (Fin 3) := interiorCenter3D
  let pts : Fin 5 → EuclideanSpace ℝ (Fin 3) := ![p₀, p₁, p₂, p₃, p₄]
  have hP_eq : fivePointCloud3D = Finset.univ.image pts := rfl
  have hpts_inj : Function.Injective pts := by
    intro i j hij
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hij
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hij
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hij
    fin_cases i <;> fin_cases j <;>
      simp [pts, p₀, p₁, p₂, p₃, p₄, interiorCenter3D, e3Single_apply] at h0 h1 h2 ⊢
  have hPcard : fivePointCloud3D.card = 5 := by
    rw [hP_eq, Finset.card_image_of_injective _ hpts_inj, Finset.card_fin]
  have hmemP (i : Fin 5) : pts i ∈ fivePointCloud3D := by
    rw [hP_eq]
    exact Finset.mem_image_of_mem pts (Finset.mem_univ i)
  have hp₄_int :
      p₄ ∈ interior (convexHull ℝ (fivePointCloud3D : Set (EuclideanSpace ℝ (Fin 3)))) := by
    have hball : Metric.ball p₄ (1 / 16 : ℝ) ⊆
        convexHull ℝ (fivePointCloud3D : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hcoord : ∀ i : Fin 3, |z i - 1 / 4| < 1 / 16 := fun i ↦ by
        have hle : |z i - p₄ i| ≤ ‖z - p₄‖ := by
          simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - p₄) i
        have hp₄i : p₄ i = 1 / 4 := by
          fin_cases i <;> simp [p₄, interiorCenter3D, e3Single_apply]
        exact (hp₄i ▸ hle).trans_lt hz
      have hz0 := abs_sub_lt_iff.mp (hcoord 0)
      have hz1 := abs_sub_lt_iff.mp (hcoord 1)
      have hz2 := abs_sub_lt_iff.mp (hcoord 2)
      refine mem_convexHull_of_exists_fintype ![1 - z 0 - z 1 - z 2, z 0, z 1, z 2]
        ![p₀, p₁, p₂, p₃] (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
        (by rw [Fin.sum_univ_four]; simp; ring)
        (fun i ↦ by
          fin_cases i
          · exact Finset.mem_coe.mpr (hmemP 0)
          · exact Finset.mem_coe.mpr (hmemP 1)
          · exact Finset.mem_coe.mpr (hmemP 2)
          · exact Finset.mem_coe.mpr (hmemP 3)) ?_
      ext j
      rw [Fin.sum_univ_four]
      fin_cases j <;> simp [p₀, p₁, p₂, p₃, e3Single_apply]
    exact mem_interior.mpr ⟨Metric.ball p₄ (1 / 16), hball, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
  exact ⟨hPcard, hmemP 4, hp₄_int⟩

/-- **Intended-domain 3D concave contraction witness**: in `EuclideanSpace ℝ (Fin 3)`, the explicit
5-point cloud `P = {0, e₀, e₁, e₂, (1/4, 1/4, 1/4)}` admits a compact star-shaped contracted body
`B₁ ⊆ convexHull ℝ (P : Set _)` and a finite non-crossing family `ℱ₁` of triangular 2-simplices
such that `surfaceOfFacets ℱ₁ = frontier B₁`, `frontier B₁` is homeomorphic to the unit 2-sphere,
every point of `P` lies on `frontier B₁`, `volume B₁ < volume (convexHull ℝ P)`, and `B₁` is
genuinely non-convex (`¬ Convex ℝ B₁`). -/
theorem exists_threeDim_concave_contraction_witness :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3)))
      (B₁ : Set (EuclideanSpace ℝ (Fin 3)))
      (ℱ₁ : Finset (Set (EuclideanSpace ℝ (Fin 3)))),
      P.card = 5 ∧
      IsCompact B₁ ∧
      (∃ c ∈ interior (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))), StarConvex ℝ c B₁) ∧
      B₁ ⊆ convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) ∧
      IsNonCrossingFacetFamily ℱ₁ ∧
      (∀ F ∈ ℱ₁, ∃ V : Finset (EuclideanSpace ℝ (Fin 3)),
        V.card = 3 ∧ AffineIndependent ℝ (Subtype.val : V → EuclideanSpace ℝ (Fin 3)) ∧
        F = convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      surfaceOfFacets ℱ₁ = frontier B₁ ∧
      Nonempty (frontier B₁ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      (P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier B₁ ∧
      MeasureTheory.volume B₁ <
        MeasureTheory.volume (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ¬ Convex ℝ B₁ := by
  obtain ⟨hPcard, hp₄_P, hp₄_int⟩ := card_fivePointCloud3D_and_mem_interior
  let P := fivePointCloud3D
  have hrank3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨m, B, S, K, ℱ, ⟨hm_eq, -⟩, ⟨hB0, -, -⟩, ⟨c, hc_int, hstar⟩, hstep, hmono, hactive,
    ⟨-, -, hP_Sm, -, -⟩⟩ := pointCloud_contraction_theorem (by omega) ⟨interiorCenter3D, hp₄_int⟩
  have hm_pos : 0 < m := by
    rw [hm_eq]
    exact (Set.ncard_pos P.finite_toSet.sdiff).mpr
      ⟨interiorCenter3D, Finset.mem_coe.mpr hp₄_P,
        Set.disjoint_left.mp (interior_disjoint_hullSurface P) hp₄_int⟩
  have hB_le : ∀ k, B k ⊆ B 0 := fun k ↦ by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (hmono k).2.2.1.trans ih
  have hBm_le_B1 : B m ⊆ B 1 := by
    have hanti_step : ∀ d, B (1 + d) ⊆ B 1 := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih => rw [Nat.add_succ]; exact (hmono (1 + d)).2.2.1.trans ih
    simpa [Nat.add_sub_of_le (Nat.succ_le_of_lt hm_pos)] using hanti_step (m - 1)
  obtain ⟨hBm_comp, hSm_fr, -, hSm_fac, hSm_hom, -, hℱm_nc, hℱm_simp⟩ := hstep m
  have hP_fr : (P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier (B m) := hSm_fr ▸ hP_Sm
  have hvol_lt : MeasureTheory.volume (B m) <
      MeasureTheory.volume (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) := by
    calc MeasureTheory.volume (B m)
        ≤ MeasureTheory.volume (B 1) := MeasureTheory.measure_mono hBm_le_B1
      _ < MeasureTheory.volume (B 0) := (hactive 0 hm_pos).2 MeasureTheory.volume
      _ = MeasureTheory.volume (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3)))) := by rw [hB0]
  have hnot_conv : ¬ Convex ℝ (B m) := fun hconv ↦
    (hP_fr (Finset.mem_coe.mpr hp₄_P)).2
      (interior_mono (convexHull_minimal_enclosing (hmono m).1 hconv) hp₄_int)
  refine ⟨P, B m, ℱ m, hPcard, hBm_comp, ⟨c, hc_int, (hstar m).2⟩, hB0 ▸ hB_le m, hℱm_nc,
    fun F hF ↦ ?_, (hSm_fr ▸ hSm_fac).symm, hSm_fr ▸ hSm_hom, hP_fr, hvol_lt, hnot_conv⟩
  obtain ⟨V, hV, hVcard, hVF⟩ := hℱm_simp F hF
  exact ⟨V, hVcard.trans hrank3, (K m).indep hV, hVF⟩

/-- **Intended-domain 3D continuous contraction witness**: on the 5-point cloud `P` in
`EuclideanSpace ℝ (Fin 3)`, `continuous_pointCloud_contraction_theorem` produces a family
`(B_t, S_t, ℱ_t)` together with a jointly continuous deformation `H` on `Set.Icc 0 1 ×ˢ S_t 0`
carrying `S_t 0` injectively onto `S_t t`, with strict Lebesgue volume decrease
`volume (B_t t₂) < volume (B_t t₁)` for all `0 ≤ t₁ < t₂ ≤ 1` and a non-convex terminal body
`¬ Convex ℝ (B_t 1)` whose boundary contains `P`. -/
theorem exists_threeDim_continuous_concave_witness :
    ∃ (P : Finset (EuclideanSpace ℝ (Fin 3)))
      (B_t S_t : ℝ → Set (EuclideanSpace ℝ (Fin 3)))
      (ℱ_t : ℝ → Finset (Set (EuclideanSpace ℝ (Fin 3))))
      (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      P.card = 5 ∧
      B_t 0 = convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 3))) ∧
      S_t 0 = hullSurface P ∧
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3) ↦ H q.1 q.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ S_t 0) ∧
      (∀ x ∈ S_t 0, H 0 x = x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (H t) (S_t 0) ∧ H t '' S_t 0 = S_t t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsCompact (B_t t) ∧ S_t t = frontier (B_t t) ∧ S_t t = surfaceOfFacets (ℱ_t t) ∧
        IsNonCrossingFacetFamily (ℱ_t t) ∧
        Nonempty (S_t t ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ < t₂ →
        MeasureTheory.volume (B_t t₂) < MeasureTheory.volume (B_t t₁)) ∧
      (P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier (B_t 1) ∧
      ¬ Convex ℝ (B_t 1) := by
  obtain ⟨hPcard, hp₄_P, hp₄_int⟩ := card_fivePointCloud3D_and_mem_interior
  let P := fivePointCloud3D
  have hrank3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨B_t, S_t, ℱ_t, H, ⟨hB0, -, hS0⟩, ⟨hH_cont, hH0, hH_t⟩, -, hstep, ⟨hP_S1, -, -⟩,
    hmono⟩ := continuous_pointCloud_contraction_theorem (by omega) ⟨interiorCenter3D, hp₄_int⟩
  have hnsub : ¬ ((P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ hullSurface P) := fun hsub ↦
    Set.disjoint_left.mp (interior_disjoint_hullSurface P) hp₄_int
      (hsub (Finset.mem_coe.mpr hp₄_P))
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hS1_fr : S_t 1 = frontier (B_t 1) := (hstep 1 h1_mem).2.1
  have hP_fr : (P : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier (B_t 1) := hS1_fr ▸ hP_S1
  have hnot_conv : ¬ Convex ℝ (B_t 1) := fun hconv ↦
    (hP_fr (Finset.mem_coe.mpr hp₄_P)).2
      (interior_mono (convexHull_minimal_enclosing (hstep 1 h1_mem).2.2.2.2.2 hconv) hp₄_int)
  refine ⟨P, B_t, S_t, ℱ_t, H, hPcard, hB0, hS0, hH_cont, hH0, hH_t, fun t ht ↦ ?_,
    fun t₁ ht₁ t₂ ht₂ hlt ↦ (hmono t₁ ht₁ t₂ ht₂ hlt).2 hnsub MeasureTheory.volume,
    hP_fr, hnot_conv⟩
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hstep t ht
  exact ⟨h1, h2, h3, h4, h5⟩

end ThreeDimConcaveWitness

/-! ### 2. One-dimensional sphere-topology sharpness -/

section OneDimSharpness

private noncomputable def e1Unit : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)

private lemma mem_sphere_fin_one_iff {u : EuclideanSpace ℝ (Fin 1)} :
    u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ u = e1Unit ∨ u = -e1Unit := by
  have hu_smul : u = u 0 • e1Unit := by ext i; fin_cases i; simp [e1Unit]
  have he1_norm : ‖e1Unit‖ = 1 := by simp [e1Unit]
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro hnorm
    have habs : |u 0| = 1 := by
      rw [hu_smul, norm_smul, Real.norm_eq_abs, he1_norm, mul_one] at hnorm
      exact hnorm
    rcases (abs_eq zero_le_one).mp habs with h1 | hm1
    · exact Or.inl (by rw [hu_smul, h1, one_smul])
    · exact Or.inr (by rw [hu_smul, hm1, neg_one_smul])
  · rintro (rfl | rfl)
    · exact he1_norm
    · rw [norm_neg]; exact he1_norm

/-- **1D Sphere-Topology Sharpness**: `EuclideanSpace ℝ (Fin 1)` has dimension `1`, and for every
finite point cloud `P : Finset (EuclideanSpace ℝ (Fin 1))` with `3 ≤ P.card`, no subset `S`
homeomorphic to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` can contain `P`. -/
theorem not_exists_sphere_homeomorph_containing_three_dim_one :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 1)), 3 ≤ P.card →
        ¬ ∃ S : Set (EuclideanSpace ℝ (Fin 1)),
          Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
          (P : Set (EuclideanSpace ℝ (Fin 1))) ⊆ S := by
  refine ⟨finrank_euclideanSpace_fin, fun P hcard ⟨S, ⟨φ⟩, hPS⟩ ↦ ?_⟩
  classical
  let T : Finset (EuclideanSpace ℝ (Fin 1)) := {e1Unit, -e1Unit}
  let g : P → T := fun p ↦
    ⟨(φ ⟨p.1, hPS p.2⟩).1, by
      rcases mem_sphere_fin_one_iff.mp (φ ⟨p.1, hPS p.2⟩).2 with h1 | h2
      · simp [T, h1]
      · simp [T, h2]⟩
  have hg_inj : Function.Injective g := by
    intro p q hpq
    have hval := congrArg (Subtype.val : T → EuclideanSpace ℝ (Fin 1)) hpq
    dsimp [g] at hval
    have hφeq : (⟨p.1, hPS p.2⟩ : S) = ⟨q.1, hPS q.2⟩ := φ.injective (Subtype.ext hval)
    exact Subtype.ext (congrArg (Subtype.val : S → EuclideanSpace ℝ (Fin 1)) hφeq)
  have hle : P.card ≤ T.card := by
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hg_inj
  have hT : T.card ≤ 2 := Finset.card_le_two
  omega

/-- Joint sharpness in dimension `1`: there exists a 3-point cloud `P` in `EuclideanSpace ℝ (Fin 1)`
whose convex hull has nonempty interior, yet no subset homeomorphic to the unit sphere contains
`P`. -/
theorem exists_fullDim_dim_one_without_sphere_contraction :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 1)),
      P.card = 3 ∧
      (interior (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 1))))).Nonempty ∧
      ¬ ∃ S : Set (EuclideanSpace ℝ (Fin 1)),
        Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) ∧
        (P : Set (EuclideanSpace ℝ (Fin 1))) ⊆ S := by
  classical
  let p₀ : EuclideanSpace ℝ (Fin 1) := 0
  let p₁ : EuclideanSpace ℝ (Fin 1) := e1Unit
  let p₂ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e1Unit
  let P : Finset (EuclideanSpace ℝ (Fin 1)) := {p₀, p₁, p₂}
  have hp01 : p₀ ≠ p₁ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [p₀, p₁, e1Unit] at this
  have hp02 : p₀ ≠ p₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [p₀, p₂, e1Unit] at this
  have hp12 : p₁ ≠ p₂ := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h; simp [p₁, p₂, e1Unit] at this
  have hPcard : P.card = 3 := by
    simp only [P]
    rw [Finset.card_insert_of_notMem (by simp [hp01, hp02]),
      Finset.card_insert_of_notMem (by simp [hp12]),
      Finset.card_singleton]
  have hint : (interior (convexHull ℝ (P : Set (EuclideanSpace ℝ (Fin 1))))).Nonempty := by
    refine ⟨p₁, mem_interior.mpr ⟨Metric.ball p₁ (1 / 2 : ℝ), ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩⟩
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hle : |z 0 - 1| < 1 / 2 := by
      have h1 : |z 0 - p₁ 0| ≤ ‖z - p₁‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z - p₁) 0
      have hp10 : p₁ 0 = 1 := by simp [p₁, e1Unit]
      exact (hp10 ▸ h1).trans_lt hz
    have hz0 := abs_sub_lt_iff.mp hle
    refine mem_convexHull_of_exists_fintype ![1 - z 0 / 2, z 0 / 2] ![p₀, p₂]
      (fun i ↦ by fin_cases i <;> dsimp <;> linarith)
      (by rw [Fin.sum_univ_two]; simp)
      (fun i ↦ by fin_cases i <;> simp [P]) ?_
    ext j
    rw [Fin.sum_univ_two]
    fin_cases j
    simp [p₀, p₂, e1Unit]
  exact ⟨P, hPcard, hint,
    not_exists_sphere_homeomorph_containing_three_dim_one.2 P (by omega)⟩

end OneDimSharpness

/-! ### 3. Unconditional Hausdorff-area variational existence (`CC11.tex:264-268`) -/

section VariationalExistence

open scoped ENNReal

/-- **Unconditional Minimal-Area Variational Theorem** (`CC11.tex:264-268`): for every finite point
cloud `P` with full-dimensional convex hull in a real normed space `E` of dimension `d ≥ 2`, there
exists an admissible closed sphere-homeomorphic `(d - 1)`-simplicial surface `ℱ_opt` with vertices
in `P` and finite `(d - 1)`-dimensional Hausdorff surface area minimizing
`μH[(d - 1 : ℝ)] (surfaceOfFacets ℱ)` over all `ℱ` satisfying `IsAdmissiblePointCloudSurface P ℱ`.
-/
theorem exists_min_hausdorffArea_admissible_surface {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) {P : Finset E}
    (hint : (interior (convexHull ℝ (P : Set E))).Nonempty) :
    let k := Module.finrank ℝ E - 1
    ∃ ℱ_opt : Finset (Set E),
      IsAdmissiblePointCloudSurface P ℱ_opt ∧
      MeasureTheory.Measure.hausdorffMeasure (k : ℝ) (surfaceOfFacets ℱ_opt) ≠ ⊤ ∧
      ∀ ℱ : Finset (Set E), IsAdmissiblePointCloudSurface P ℱ →
        MeasureTheory.Measure.hausdorffMeasure (k : ℝ) (surfaceOfFacets ℱ_opt) ≤
          MeasureTheory.Measure.hausdorffMeasure (k : ℝ) (surfaceOfFacets ℱ) := by
  classical
  intro k
  let d := Module.finrank ℝ E
  let allSimplices : Finset (Set E) :=
    (P.powersetCard d).image fun V : Finset E ↦ convexHull ℝ (V : Set E)
  let 𝒞 : Finset (Finset (Set E)) :=
    allSimplices.powerset.filter (IsAdmissiblePointCloudSurface P)
  have hmem_𝒞_iff : ∀ {ℱ : Finset (Set E)}, ℱ ∈ 𝒞 ↔ IsAdmissiblePointCloudSurface P ℱ := by
    intro ℱ
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun h ↦ h.2, fun hadm ↦ ⟨fun F hF ↦ ?_, hadm⟩⟩
    obtain ⟨V, hVP, hVd, -, rfl⟩ := (isAdmissiblePointCloudSurface_iff.mp hadm).2.2.2 F hF
    exact Finset.mem_image_of_mem _ (Finset.mem_powersetCard.mpr ⟨hVP, hVd⟩)
  obtain ⟨m, _, _, K, ℱ_seq, -, -, -, hstep, -, -, ⟨-, hKm_vert, hP_Sm, -, -⟩⟩ :=
    pointCloud_contraction_theorem hdim hint
  obtain ⟨-, -, -, hSm_fac, hSm_hom, -, hℱm_nc, hℱm_simp⟩ := hstep m
  have hadm_m : IsAdmissiblePointCloudSurface P (ℱ_seq m) :=
    isAdmissiblePointCloudSurface_iff.mpr ⟨hℱm_nc, hSm_fac ▸ hP_Sm, hSm_fac ▸ hSm_hom,
      fun F hF ↦ by
        obtain ⟨V, hV, hVcard, hVF⟩ := hℱm_simp F hF
        have hVP : V ⊆ P := Finset.coe_subset.mp
          (((K m).vertices_eq ▸ Set.subset_biUnion_of_mem hV).trans hKm_vert.le)
        exact ⟨V, hVP, hVcard, (K m).indep hV, hVF⟩⟩
  obtain ⟨ℱ_opt, hℱ_mem, hℱ_min⟩ :=
    𝒞.exists_min_image
      (fun ℱ ↦ MeasureTheory.Measure.hausdorffMeasure (k : ℝ) (surfaceOfFacets ℱ))
      ⟨ℱ_seq m, hmem_𝒞_iff.mpr hadm_m⟩
  have hadm_opt : IsAdmissiblePointCloudSurface P ℱ_opt := hmem_𝒞_iff.mp hℱ_mem
  have hfin_opt :
      MeasureTheory.Measure.hausdorffMeasure (k : ℝ) (surfaceOfFacets ℱ_opt) ≠ ⊤ := by
    refine hausdorffMeasure_surfaceOfFacets_ne_top k fun F hF ↦ ?_
    obtain ⟨V, -, hVd, -, hVF⟩ := (isAdmissiblePointCloudSurface_iff.mp hadm_opt).2.2.2 F hF
    exact ⟨V, by omega, hVF⟩
  exact ⟨ℱ_opt, hadm_opt, hfin_opt, fun ℱ hadm ↦ hℱ_min ℱ (hmem_𝒞_iff.mpr hadm)⟩

end VariationalExistence

end Papers.arxiv_2401_14189
