module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pigar Biteng, Mathieu Caguiat, Tsianna
   Dominguez, Mrinal Kanti Roychowdhury, "Conditional quantization for uniform distributions on
   line segments and regular polygons", arXiv:2402.08036, https://arxiv.org/abs/2402.08036.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08036.Polygon
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Boundary-Supported Polygon Codebooks and Proposition 5.1

Formalization of boundary-supported conditional optimal configurations, side-wise distortion
decomposition, and Proposition 5.1 of Biteng–Caguiat–Dominguez–Roychowdhury
(`arXiv:2402.08036`, Section 5) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_08036.IsBoundaryCondOptimalSet`: predicate for boundary-supported
  conditional optimal $n$-point sets with respect to the polygon vertices `polyBeta m`.
- `Papers.arxiv_2402_08036.polyCodebook`, `Papers.arxiv_2402_08036.polySideDistortionSum`,
  `Papers.arxiv_2402_08036.polyDistortion`: union of optimal side grids and theoretical
  sum-of-sides distortion formula.
- `Papers.arxiv_2402_08036.distortion_polyMeasure_eq_polySideDistortionSum`,
  `Papers.arxiv_2402_08036.distortion_polyCodebook`,
  `Papers.arxiv_2402_08036.distortion_polyCodebook_balanced`: side-separation and exact
  distortion identities for boundary-supported codebooks ($m \ge 4$, and balanced $m = 3$).
- `Papers.arxiv_2402_08036.prop01_side_zero_eq_and_distortion`: Proposition 5.1.

## Source correspondence

Corresponds to `main.tex` (Section 5, lines 673–717):
- Proposition 5.1 (`\label{prop01}`, `\eqref{eqMe44}`, `\eqref{eqMe451}`):
  `prop01_side_zero_eq_and_distortion`.

## Formalization Notes

See `README.md#formalization-notes` and `poly_offBoundary_counterexample_m3_n4` in
`Papers/arxiv_2402_08036/PolygonOptimal.lean` regarding boundary support in Eq. `(6)`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2402_08036

/-- Classical decidability of membership in side `i` of the regular `m`-gon. -/
noncomputable local instance instDecidablePredMemPolySideQuant (m : ℕ) (i : Fin m) :
    DecidablePred (· ∈ polySide m i) :=
  Classical.decPred _

section BoundaryCodebooks

/-- Boundary-supported conditional optimal $n$-point set predicate for `polyMeasure m`
with respect to the vertex set `polyBeta m`. -/
def IsBoundaryCondOptimalSet (m n : ℕ) (γ : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  polyBeta m ⊆ γ ∧ (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m ∧ γ.card ≤ n ∧
    (∀ γ' : Finset (EuclideanSpace ℝ (Fin 2)),
      polyBeta m ⊆ γ' → (γ' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m →
      γ'.card ≤ n → distortion (polyMeasure m) γ ≤ distortion (polyMeasure m) γ') ∧
    ∀ b ∈ polyBeta m, 0 < polyMeasure m (voronoiRegion γ b)

/-- Definitional unfolding of `IsBoundaryCondOptimalSet`. -/
theorem isBoundaryCondOptimalSet_def (m n : ℕ) (γ : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsBoundaryCondOptimalSet m n γ ↔ polyBeta m ⊆ γ ∧
      (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m ∧ γ.card ≤ n ∧
      (∀ γ' : Finset (EuclideanSpace ℝ (Fin 2)),
        polyBeta m ⊆ γ' → (γ' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m →
        γ'.card ≤ n → distortion (polyMeasure m) γ ≤ distortion (polyMeasure m) γ') ∧
      ∀ b ∈ polyBeta m, 0 < polyMeasure m (voronoiRegion γ b) := Iff.rfl

/-- Characterization of `IsBoundaryCondOptimalSet`. -/
@[simp, grind =]
theorem isBoundaryCondOptimalSet_iff (m n : ℕ) (γ : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsBoundaryCondOptimalSet m n γ ↔ polyBeta m ⊆ γ ∧
      (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m ∧ γ.card ≤ n ∧
      (∀ γ' : Finset (EuclideanSpace ℝ (Fin 2)),
        polyBeta m ⊆ γ' → (γ' : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m →
        γ'.card ≤ n → distortion (polyMeasure m) γ ≤ distortion (polyMeasure m) γ') ∧
      ∀ b ∈ polyBeta m, 0 < polyMeasure m (voronoiRegion γ b) := Iff.rfl

/-- Union of optimal side grids `polySideGrid m i (counts i)` across all $m$ sides. -/
@[expose] noncomputable def polyCodebook (m : ℕ) (counts : Fin m → ℕ) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.biUnion fun i : Fin m ↦ polySideGrid m i (counts i)

/-- Definitional unfolding of `polyCodebook`. -/
theorem polyCodebook_def (m : ℕ) (counts : Fin m → ℕ) :
    polyCodebook m counts = Finset.univ.biUnion fun i : Fin m ↦ polySideGrid m i (counts i) := rfl

/-- `polyCodebook m counts` contains `polyBeta m` when `3 ≤ m` and `∀ i, 1 ≤ counts i`. -/
theorem polyBeta_subset_polyCodebook {m : ℕ} (hm : 3 ≤ m) {counts : Fin m → ℕ}
    (hc : ∀ i : Fin m, 1 ≤ counts i) : polyBeta m ⊆ polyCodebook m counts := by
  intro p hp; simp only [polyBeta_def, Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨k, rfl⟩ := hp; rw [polyCodebook_def, Finset.mem_biUnion]
  exact ⟨k, Finset.mem_univ k, polyVertex_left_mem_polySideGrid hm k (hc k)⟩

/-- `polyCodebook m counts` lies in `polyBoundary m` when `3 ≤ m` and `∀ i, 2 ≤ counts i`. -/
theorem polyCodebook_subset_polyBoundary {m : ℕ} (hm : 3 ≤ m) {counts : Fin m → ℕ}
    (hc : ∀ i : Fin m, 2 ≤ counts i) :
    (polyCodebook m counts : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m := by
  intro p hp; rw [Finset.mem_coe, polyCodebook_def, Finset.mem_biUnion] at hp
  obtain ⟨i, _, hi⟩ := hp; rw [polyBoundary_def]
  exact Set.mem_iUnion.mpr ⟨i, polySideGrid_subset_polySide hm i (hc i) hi⟩

/-- Filtering `polyCodebook m counts` onto side `i` recovers `polySideGrid m i (counts i)`. -/
theorem polyCodebook_filter_polySide {m : ℕ} (hm : 3 ≤ m) {counts : Fin m → ℕ}
    (hc : ∀ i : Fin m, 2 ≤ counts i) (i : Fin m) :
    (polyCodebook m counts).filter (· ∈ polySide m i) = polySideGrid m i (counts i) := by
  ext p
  simp only [Finset.mem_filter, polyCodebook_def, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj⟩, hpi⟩; by_cases hji : j = i
    · rwa [hji] at hj
    · have hbeta := polySide_inter_subset_polyBeta hm hji
        ⟨polySideGrid_subset_polySide hm j (hc j) hj, hpi⟩
      simp only [Finset.mem_coe, polyBeta_def, Finset.mem_image, Finset.mem_univ,
        true_and] at hbeta
      obtain ⟨k, rfl⟩ := hbeta; rcases (polyVertex_mem_polySide_iff hm i k).mp hpi with hki | hki
      · rw [hki]; have := hc i; exact polyVertex_left_mem_polySideGrid hm i (by omega)
      · rw [hki]; exact polyVertex_right_mem_polySideGrid hm i (hc i)
  · intro hp; exact ⟨⟨i, hp⟩, polySideGrid_subset_polySide hm i (hc i) hp⟩

/-- Cardinality of `polyCodebook m counts` equals `(∑ i, counts i) - m` (`3 ≤ m`,
`∀ i, 2 ≤ counts i`). -/
theorem card_polyCodebook {m : ℕ} (hm : 3 ≤ m) {counts : Fin m → ℕ}
    (hc : ∀ i : Fin m, 2 ≤ counts i) :
    (polyCodebook m counts).card = (∑ i : Fin m, counts i) - m := by
  have hsum := sum_card_filter_polySide_eq hm
    (polyBeta_subset_polyCodebook hm fun i ↦ by have := hc i; omega)
    (polyCodebook_subset_polyBoundary hm hc)
  simp_rw [polyCodebook_filter_polySide hm hc, fun i ↦ card_polySideGrid hm i (hc i)] at hsum
  omega

/-- Sum of single-side distortions using only the points of `γ` lying on each side. -/
@[expose] noncomputable def polySideDistortionSum (m : ℕ)
    (γ : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∑ i : Fin m, setDistortion (polyMeasure m) (γ.filter (· ∈ polySide m i)) (polySide m i)

/-- Definitional unfolding of `polySideDistortionSum`. -/
theorem polySideDistortionSum_def (m : ℕ) (γ : Finset (EuclideanSpace ℝ (Fin 2))) :
    polySideDistortionSum m γ =
      ∑ i : Fin m, setDistortion (polyMeasure m) (γ.filter (· ∈ polySide m i)) (polySide m i) :=
  rfl

/-- Total distortion under `polyMeasure m` is bounded above by `polySideDistortionSum m γ`
whenever each side contains at least one point of `γ`. -/
theorem distortion_polyMeasure_le_polySideDistortionSum {m : ℕ} (hm : 3 ≤ m)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hne : ∀ i : Fin m, (γ.filter (· ∈ polySide m i)).Nonempty) :
    distortion (polyMeasure m) γ ≤ polySideDistortionSum m γ := by
  rw [distortion_polyMeasure_eq_sum_sides hm γ, polySideDistortionSum_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [setDistortion_polySide_eq_integral hm γ i,
    setDistortion_polySide_eq_integral hm (γ.filter (· ∈ polySide m i)) i]
  have hs : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos hm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set s : ℝ := Real.sin (Real.pi / m); refine intervalIntegral.integral_mono_on (by linarith)
    (((continuous_minSqDist γ).comp (isometry_polySideIsom m i).continuous).intervalIntegrable
      (-s) s)
    (((continuous_minSqDist (γ.filter (· ∈ polySide m i))).comp
      (isometry_polySideIsom m i).continuous).intervalIntegrable (-s) s)
    fun u _ ↦ minSqDist_mono (hne i) (Finset.filter_subset _ γ) _

/-- Theoretical sum-of-sides distortion formula for side counts `counts : Fin m → ℕ`. -/
@[expose] noncomputable def polyDistortion (m : ℕ) (counts : Fin m → ℕ) : ℝ :=
  ∑ i : Fin m, Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((counts i : ℝ) - 1) ^ 2)

/-- Definitional unfolding of `polyDistortion`. -/
theorem polyDistortion_def (m : ℕ) (counts : Fin m → ℕ) :
    polyDistortion m counts =
      ∑ i : Fin m, Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((counts i : ℝ) - 1) ^ 2) := rfl

/-- `polySideDistortionSum` of `polyCodebook m counts` equals `polyDistortion m counts`. -/
theorem polySideDistortionSum_polyCodebook {m : ℕ} (hm : 3 ≤ m) {counts : Fin m → ℕ}
    (hc : ∀ i : Fin m, 2 ≤ counts i) :
    polySideDistortionSum m (polyCodebook m counts) = polyDistortion m counts := by
  rw [polySideDistortionSum_def, polyDistortion_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [polyCodebook_filter_polySide hm hc i, setDistortion_polySideGrid hm i (hc i)]

private lemma polyRot_pow_add (m a b : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (polyRot m ^ a) ((polyRot m ^ b) p) = (polyRot m ^ (a + b)) p := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, pow_succ', pow_succ', IsometryEquiv.coe_mul, Function.comp_apply, ih,
      IsometryEquiv.coe_mul, Function.comp_apply]

/-- Inverse rotation `(polyRot m ^ i.1).symm` shifts polygon vertex indices by `-i` modulo `m`. -/
theorem polyRot_symm_polyVertex {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (r : ℕ) :
    (polyRot m ^ i.1).symm (polyVertex m ⟨(i.1 + r) % m, Nat.mod_lt _ (by omega)⟩) =
      polyVertex m ⟨r % m, Nat.mod_lt _ (by omega)⟩ := by
  apply (polyRot m ^ i.1).injective
  rw [(polyRot m ^ i.1).apply_symm_apply, polyRot_pow_polyVertex hm]
  congr 1; ext; dsimp only; rw [add_comm i.1 r, Nat.mod_add_mod]

/-- Inverse rotation `(polyRot m ^ i.1).symm` shifts side isometries `polySideIsom m k u` to
side `(k - i) mod m`. -/
theorem polyRot_symm_polySideIsom {m : ℕ} (hm : 3 ≤ m) (i k : Fin m) (u : ℝ) :
    (polyRot m ^ i.1).symm (polySideIsom m k u) =
      polySideIsom m ⟨(k.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩ u := by
  let j : Fin m := ⟨(k.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩
  apply (polyRot m ^ i.1).injective
  rw [(polyRot m ^ i.1).apply_symm_apply, ← polyRot_pow_polySideIsom hm k u,
    ← polyRot_pow_polySideIsom hm j u, polyRot_pow_add]
  have hi := i.isLt; have hk := k.isLt; by_cases hik : i.1 ≤ k.1
  · rw [show i.1 + j.1 = k.1 by dsimp [j]; rw [show k.1 + m - i.1 = (k.1 - i.1) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - i.1 < m)]; omega]
  · rw [show i.1 + j.1 = k.1 + m by
      dsimp [j]; rw [Nat.mod_eq_of_lt (by omega : k.1 + m - i.1 < m)]; omega,
      pow_add, polyRot_pow_m hm, mul_one]

/-- When `j ≠ i` in `Fin m`, `(j - i) mod m` is nonzero. -/
theorem mod_sub_ne_zero {m : ℕ} (hm : 0 < m) {i j : Fin m} (hji : j ≠ i) :
    (⟨(j.1 + m - i.1) % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨0, hm⟩ := by
  intro h; have hv : (j.1 + m - i.1) % m = 0 := congr_arg Fin.val h
  have hi := i.isLt; have hj := j.isLt; by_cases hij : i.1 ≤ j.1
  · rw [show j.1 + m - i.1 = (j.1 - i.1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : j.1 - i.1 < m)] at hv; exact hji (Fin.ext (by omega))
  · rw [Nat.mod_eq_of_lt (by omega : j.1 + m - i.1 < m)] at hv; omega

/-- Left vertex `polyVertex m i` belongs to `γ.filter (· ∈ polySide m i)` when `polyBeta m ⊆ γ`. -/
theorem mem_filter_polySide_left {m : ℕ} {γ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hβ : polyBeta m ⊆ γ) (i : Fin m) : polyVertex m i ∈ γ.filter (· ∈ polySide m i) :=
  Finset.mem_filter.mpr ⟨hβ (polyVertex_mem_polyBeta m i), polyVertex_mem_polySide_left m i⟩

/-- Right vertex `polyVertex m ((i+1) mod m)` belongs to `γ.filter (· ∈ polySide m i)` when
`polyBeta m ⊆ γ`. -/
theorem mem_filter_polySide_right {m : ℕ} {γ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hβ : polyBeta m ⊆ γ) (i : Fin m) :
    polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ ∈ γ.filter (· ∈ polySide m i) :=
  Finset.mem_filter.mpr ⟨hβ (polyVertex_mem_polyBeta m _), polyVertex_mem_polySide_right m i⟩

private lemma side_endpoints_subset_filter {m : ℕ} {γ : Finset (EuclideanSpace ℝ (Fin 2))}
    (hβ : polyBeta m ⊆ γ) (i : Fin m) :
    ({polyVertex m i, polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩} :
      Finset (EuclideanSpace ℝ (Fin 2))) ⊆ γ.filter (· ∈ polySide m i) := by
  intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv
  · exact mem_filter_polySide_left hβ i
  · rw [Finset.mem_singleton.mp hv]; exact mem_filter_polySide_right hβ i

/-- Every codebook containing `polyBeta m` has at least two points on each side (`3 ≤ m`). -/
theorem side_filter_card_ge_two {m : ℕ} (hm : 3 ≤ m)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))} (hβ : polyBeta m ⊆ γ) (i : Fin m) :
    2 ≤ (γ.filter (· ∈ polySide m i)).card := by
  have hne : polyVertex m i ≠ polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩ := by
    intro heq; have hv := congr_arg Fin.val (polyVertex_injective hm heq)
    dsimp only at hv; have hi := i.isLt; by_cases hi1 : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi1] at hv; omega
    · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hv; omega
  simpa [Finset.card_pair hne] using Finset.card_le_card (side_endpoints_subset_filter hβ i)

/-- Squared distance from `polySideIsom m i u` to the left vertex of side `i`. -/
theorem sq_dist_polySideIsom_left {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (u : ℝ) :
    dist (polySideIsom m i u) (polyVertex m i) ^ 2 = (u + Real.sin (Real.pi / m)) ^ 2 := by
  have hrot : (polyRot m ^ i.1).symm (polyVertex m i) = polyVertex m ⟨0, by omega⟩ := by
    simpa [Nat.mod_eq_of_lt i.isLt, Nat.zero_mod] using polyRot_symm_polyVertex hm i 0
  rw [← (polyRot m ^ i.1).symm.dist_eq, hrot, polySideIsom_def,
    (polyRot m ^ i.1).symm_apply_apply, polyVertex_zero_eq hm,
    EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

/-- Squared distance from `polySideIsom m i u` to the right vertex of side `i`. -/
theorem sq_dist_polySideIsom_right {m : ℕ} (hm : 3 ≤ m) (i : Fin m) (u : ℝ) :
    dist (polySideIsom m i u) (polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩) ^ 2 =
      (u - Real.sin (Real.pi / m)) ^ 2 := by
  have hrot : (polyRot m ^ i.1).symm (polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩) =
      polyVertex m ⟨1, by omega⟩ := by
    simpa [Nat.mod_eq_of_lt (by omega : 1 < m)] using polyRot_symm_polyVertex hm i 1
  rw [← (polyRot m ^ i.1).symm.dist_eq, hrot, polySideIsom_def,
    (polyRot m ^ i.1).symm_apply_apply, polyVertex_one_eq hm,
    EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

/-- Every nontrivial open subsegment `polySideIsom m i '' Set.Ioo a b` has positive `polyMeasure m`
measure (`3 ≤ m`). -/
theorem polyMeasure_Ioo_side_pos {m : ℕ} (hm : 3 ≤ m) (i : Fin m) {a b : ℝ}
    (ha : -Real.sin (Real.pi / m) ≤ a) (hab : a < b) (hb : b ≤ Real.sin (Real.pi / m)) :
    0 < polyMeasure m (polySideIsom m i '' Set.Ioo a b) := by
  set s : ℝ := Real.sin (Real.pi / m); have hs : 0 < s := sin_pi_div_pos hm
  refine lt_of_lt_of_le ?_ (Measure.restrict_le_self (s := polySide m i) _)
  have hmeas : MeasurableSet (polySideIsom m i '' Set.Ioo a b) :=
    (isometry_polySideIsom m i).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      isOpen_Ioo.measurableSet
  rw [polyMeasure_restrict_polySide hm i, smul_apply,
    Measure.map_apply (continuous_polySideParam m i).measurable hmeas,
    Measure.restrict_apply ((continuous_polySideParam m i).measurable hmeas), smul_eq_mul]
  have hpre : Set.Ioo ((a + s) / (2 * s)) ((b + s) / (2 * s)) ⊆
      (polySideParam m i ⁻¹' (polySideIsom m i '' Set.Ioo a b)) ∩ Set.Icc 0 1 := by
    intro t ⟨ht0, ht1⟩
    rw [div_lt_iff₀ (by positivity)] at ht0; rw [lt_div_iff₀ (by positivity)] at ht1
    refine ⟨⟨(2 * t - 1) * s, ⟨by linarith, by linarith⟩,
      (polySideParam_eq_polySideIsom hm i t).symm⟩, ?_, ?_⟩
    · nlinarith [show 0 ≤ a + s by linarith]
    · nlinarith [show b + s ≤ 2 * s by linarith]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (measure_mono hpre) (by positivity))
  rw [Real.volume_Ioo, ENNReal.mul_pos_iff]
  refine ⟨pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top m)), ?_⟩
  simp only [ENNReal.ofReal_pos]
  exact sub_pos.mpr (div_lt_div_of_pos_right (by linarith : a + s < b + s) (by positivity))

private lemma four_le_side_zero_point_cases {m : ℕ} (hm : 4 ≤ m) {j : Fin m}
    (hj0 : j ≠ ⟨0, by omega⟩) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ polySide m j) :
    q 0 ≤ -Real.sin (Real.pi / m) ∨ Real.sin (Real.pi / m) ≤ q 0 ∨
      Real.sin (Real.pi / m) ≤ q 1 + Real.cos (Real.pi / m) := by
  set α : ℝ := Real.pi / m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hα_pos : 0 < α := div_pos Real.pi_pos hm_pos
  have hα_le : α ≤ Real.pi / 4 := by
    have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp [α]; rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 4)]; nlinarith [Real.pi_pos]
  have hmα : (m : ℝ) * α = Real.pi := by dsimp [α]; field_simp [hm_pos.ne']
  have hsin_ge : ∀ x : ℝ, α ≤ x → x ≤ Real.pi - α → Real.sin α ≤ Real.sin x := by
    intro x hx1 hx2; by_cases hx : x ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx hx1
    · push Not at hx; rw [← Real.sin_pi_sub x]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  rcases hq with ⟨t, ⟨ht0, ht1⟩, rfl⟩; let j' : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ j.pos⟩
  have hvertex_prop : ∀ k : Fin m, k ≠ ⟨0, by omega⟩ →
      (k.1 ≤ m / 2 → Real.sin α ≤ polyVertex m k 0) ∧
      (m + 2 ≤ 2 * k.1 → polyVertex m k 0 ≤ -Real.sin α) := by
    intro k hk0; have hk_pos : 1 ≤ k.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
    set ψ : ℝ := (2 * (k : ℝ) - 1) * α
    rw [polyVertex_apply_zero, show polyTheta m k = (ψ - Real.pi / 2) + 2 * Real.pi by
      simp only [polyTheta_def, ψ, α]; ring, Real.cos_add_two_pi, Real.cos_sub_pi_div_two]
    constructor
    · intro hk_half
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hk2r : 2 * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * k.1 ≤ m)
      exact hsin_ge ψ (by dsimp [ψ]; nlinarith) (by dsimp [ψ]; nlinarith)
    · intro hk_half
      have hk2r : (m : ℝ) + 2 ≤ 2 * (k : ℝ) := by exact_mod_cast hk_half
      have hk_le : (k : ℝ) ≤ (m : ℝ) - 1 := by
        have h1 : (k.1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt k.isLt
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h1; linarith
      rw [show Real.sin ψ = -Real.sin (2 * Real.pi - ψ) by rw [Real.sin_two_pi_sub]; ring,
        neg_le_neg_iff]
      exact hsin_ge (2 * Real.pi - ψ) (by dsimp [ψ]; nlinarith) (by dsimp [ψ]; nlinarith)
  by_cases hj1 : j.1 + 1 ≤ m / 2
  · right; left; have h1 := (hvertex_prop j hj0).1 (by omega)
    have hj'_ne : j' ≠ ⟨0, by omega⟩ := fun h ↦ by
      have hv := congr_arg Fin.val h; dsimp [j'] at hv
      rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < m)] at hv; omega
    have h2 := (hvertex_prop j' hj'_ne).1
      (by dsimp [j']; rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < m)]; exact hj1)
    simp only [polySideParam_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [show 0 ≤ 1 - t by linarith]
  · by_cases hj2 : m + 2 ≤ 2 * j.1
    · left; have h1 := (hvertex_prop j hj0).2 hj2; have hj_lt := j.isLt
      have h2 : polyVertex m j' 0 ≤ -Real.sin α := by
        by_cases hj'0 : j' = ⟨0, by omega⟩
        · rw [hj'0, polyVertex_zero_eq (by omega)]; simp [α]
        · have hj'_v : j'.1 ≠ 0 := Fin.val_ne_of_ne hj'0
          have hj_m : j.1 + 1 < m := by
            by_contra hge; have heq : j.1 + 1 = m := by omega
            dsimp [j'] at hj'_v; rw [heq, Nat.mod_self] at hj'_v; exact hj'_v rfl
          refine (hvertex_prop j' hj'0).2 ?_; dsimp [j']
          rw [Nat.mod_eq_of_lt hj_m]; omega
      simp only [polySideParam_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [show 0 ≤ 1 - t by linarith]
    · right; right
      have hy_nonneg : ∀ k : Fin m, j.1 = k.1 ∨ j'.1 = k.1 → 0 ≤ polyVertex m k 1 := by
        intro k hk_eq; have hj_lt := j.isLt; have hj0v := Fin.val_ne_of_ne hj0
        have hk_range : m + 2 ≤ 4 * k.1 ∧ 4 * k.1 ≤ 3 * m + 2 := by
          rcases hk_eq with h | h
          · omega
          · have hmod : j'.1 ≤ j.1 + 1 := Nat.mod_le _ _
            have hge : m / 2 ≤ j'.1 := by
              by_cases hj_m : j.1 + 1 < m
              · dsimp [j'] at h ⊢; rw [Nat.mod_eq_of_lt hj_m] at h ⊢; omega
              · omega
            omega
        set ψ : ℝ := (2 * (k : ℝ) - 1) * α
        rw [polyVertex_apply_one, show polyTheta m k = (ψ + Real.pi / 2) + Real.pi by
          simp only [polyTheta_def, ψ, α]; ring, Real.sin_add_pi, Real.sin_add_pi_div_two,
          Right.nonneg_neg_iff]
        have hk4r : (m : ℝ) + 2 ≤ 4 * (k : ℝ) := by exact_mod_cast hk_range.1
        have hcast : ((4 * k.1 : ℕ) : ℝ) ≤ ((3 * m + 2 : ℕ) : ℝ) := by exact_mod_cast hk_range.2
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add] at hcast
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by dsimp [ψ]; nlinarith)
          (by dsimp [ψ]; nlinarith)
      have hy1 := hy_nonneg j (Or.inl rfl); have hy2 := hy_nonneg j' (Or.inr rfl)
      have hsin_le_cos : Real.sin α ≤ Real.cos α := by
        rw [← Real.cos_pi_div_two_sub]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hα_pos.le (by linarith) (by linarith)
      simp only [polySideParam_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [show 0 ≤ 1 - t by linarith]

/-- For `4 ≤ m`, any point `q` on another side `j ≠ i` is at least as far from `p ∈ polySide m i`
as the closer endpoint of side `i`. -/
theorem four_le_side_separation {m : ℕ} (hm : 4 ≤ m) {i j : Fin m} (hji : j ≠ i)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ polySide m i)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ polySide m j) :
    minSqDist ({polyVertex m i, polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩} :
      Finset (EuclideanSpace ℝ (Fin 2))) p ≤ dist p q ^ 2 := by
  have hm3 : 3 ≤ m := by omega
  rw [polySide_eq_image_polySideIsom hm3 i] at hp; obtain ⟨u, ⟨hu1, hu2⟩, rfl⟩ := hp
  rw [polySide_eq_image_polySideIsom hm3 j] at hq; obtain ⟨v, hv, rfl⟩ := hq
  let j_rot : Fin m := ⟨(j.1 + m - i.1) % m, Nat.mod_lt _ (by omega)⟩
  have hq0 : (polyRot m ^ i.1).symm (polySideIsom m j v) ∈ polySide m j_rot := by
    rw [polySide_eq_image_polySideIsom hm3 j_rot]
    exact ⟨v, hv, (polyRot_symm_polySideIsom hm3 i j v).symm⟩
  have hdist_sq : dist (polySideIsom m i u) (polySideIsom m j v) ^ 2 =
      (u - ((polyRot m ^ i.1).symm (polySideIsom m j v)) 0) ^ 2 +
      (((polyRot m ^ i.1).symm (polySideIsom m j v)) 1 + Real.cos (Real.pi / m)) ^ 2 := by
    rw [sq_dist_polySideIsom_eq]
    simp only [polySideCoord_def, PiLp.sub_apply, polyBaseOffset_apply_zero,
      polyBaseOffset_apply_one, sub_zero, sub_neg_eq_add]
  simp only [minSqDist_of_nonempty, Finset.insert_nonempty, Finset.singleton_nonempty,
    Finset.inf'_insert, Finset.inf'_singleton]
  change min (dist (polySideIsom m i u) (polyVertex m i) ^ 2)
    (dist (polySideIsom m i u) (polyVertex m ⟨(i.1 + 1) % m, Nat.mod_lt _ i.pos⟩) ^ 2) ≤ _
  rw [sq_dist_polySideIsom_left hm3 i u, sq_dist_polySideIsom_right hm3 i u, hdist_sq]
  have hy_sq :
      0 ≤ (((polyRot m ^ i.1).symm (polySideIsom m j v)) 1 + Real.cos (Real.pi / m)) ^ 2 :=
    sq_nonneg _
  rcases four_le_side_zero_point_cases hm (mod_sub_ne_zero (by omega) hji) hq0 with
    hx_lo | hx_hi | hy_hi
  · exact min_le_of_left_le (by nlinarith)
  · exact min_le_of_right_le (by nlinarith)
  · have hs := sin_pi_div_pos hm3
    have hend : min ((u + Real.sin (Real.pi / m)) ^ 2) ((u - Real.sin (Real.pi / m)) ^ 2) ≤
        Real.sin (Real.pi / m) ^ 2 := by
      by_cases hu0 : u ≤ 0
      · exact min_le_of_left_le (by nlinarith)
      · exact min_le_of_right_le (by nlinarith)
    exact le_trans hend
      (by nlinarith [sq_nonneg (u - ((polyRot m ^ i.1).symm (polySideIsom m j v)) 0)])

/-- For `4 ≤ m`, `distortion (polyMeasure m) γ = polySideDistortionSum m γ` holds for every
boundary-supported codebook `γ ⊇ polyBeta m`. -/
theorem distortion_polyMeasure_eq_polySideDistortionSum {m : ℕ} (hm : 4 ≤ m)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))} (hβ : polyBeta m ⊆ γ)
    (hsub : (γ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ polyBoundary m) :
    distortion (polyMeasure m) γ = polySideDistortionSum m γ := by
  have hm3 : 3 ≤ m := by omega
  rw [distortion_polyMeasure_eq_sum_sides hm3 γ, polySideDistortionSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setDistortion_polySide_eq_integral hm3 γ i,
    setDistortion_polySide_eq_integral hm3 (γ.filter (· ∈ polySide m i)) i]
  congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le (by linarith [sin_pi_div_pos hm3])] at hu
  have hp_mem : polySideIsom m i u ∈ polySide m i := by
    rw [polySide_eq_image_polySideIsom hm3 i]; exact ⟨u, hu, rfl⟩
  have hne_i : (γ.filter (· ∈ polySide m i)).Nonempty :=
    ⟨polyVertex m i, mem_filter_polySide_left hβ i⟩
  refine le_antisymm (minSqDist_mono hne_i (Finset.filter_subset _ γ) _) ?_
  rw [minSqDist_of_nonempty (hne_i.mono (Finset.filter_subset _ γ)), Finset.le_inf'_iff]
  intro q hq; by_cases hqi : q ∈ polySide m i
  · exact minSqDist_le (Finset.mem_filter.mpr ⟨hq, hqi⟩) _
  · obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp (hsub hq)
    exact le_trans (minSqDist_mono (by simp) (side_endpoints_subset_filter hβ i) _)
      (four_le_side_separation hm (fun h : j = i ↦ hqi (h ▸ hqj)) hp_mem hqj)

/-- For `4 ≤ m` and `∀ i, 2 ≤ counts i`, `distortion (polyMeasure m) (polyCodebook m counts)`
equals `polyDistortion m counts`. -/
theorem distortion_polyCodebook {m : ℕ} (hm : 4 ≤ m) {counts : Fin m → ℕ}
    (hc : ∀ i : Fin m, 2 ≤ counts i) :
    distortion (polyMeasure m) (polyCodebook m counts) = polyDistortion m counts := by
  have hm3 : 3 ≤ m := by omega
  rw [distortion_polyMeasure_eq_polySideDistortionSum hm
    (polyBeta_subset_polyCodebook hm3 fun i ↦ by have := hc i; omega)
    (polyCodebook_subset_polyBoundary hm3 hc), polySideDistortionSum_polyCodebook hm3 hc]

private lemma exists_gridBoth_dist_le {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 2 ≤ k)
    {u : ℝ} (hua : a ≤ u) (hub : u ≤ b) :
    ∃ x ∈ gridBothSet a b k, (u - x) ^ 2 ≤ ((b - a) / (2 * ((k : ℝ) - 1))) ^ 2 := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set δ : ℝ := (b - a) / ((k : ℝ) - 1); have hδ : 0 < δ := div_pos (sub_pos.mpr hab) hk1
  set r : ℝ := (u - a) / δ; have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hua) hδ.le
  have hr_top : r ≤ (k : ℝ) - 1 := by
    dsimp [r, δ]; rw [div_div_eq_mul_div, div_le_iff₀ (sub_pos.mpr hab)]; nlinarith
  let n₀ : ℕ := min (k - 1) (Nat.floor (r + 1 / 2)); have hn₀_lt : n₀ < k :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt (by omega) zero_lt_one)
  refine ⟨gridBoth a b k ⟨n₀, hn₀_lt⟩, ?_, ?_⟩
  · rw [gridBothSet_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · have hgrid : gridBoth a b k ⟨n₀, hn₀_lt⟩ = a + (n₀ : ℝ) * δ := by
      simp only [gridBoth_def, δ]; ring
    have hdiff_eq : u - (a + (n₀ : ℝ) * δ) = (r - (n₀ : ℝ)) * δ := by
      dsimp [r]; field_simp [hδ.ne']; ring
    have hhalf : |(b - a) / (2 * ((k : ℝ) - 1))| = δ / 2 := by
      rw [abs_of_pos (by positivity)]; dsimp [δ]; field_simp [hk1.ne']
    rw [hgrid, sq_le_sq, hdiff_eq, abs_mul, abs_of_pos hδ, hhalf, ← abs_of_pos hδ, ← abs_mul,
      abs_le, abs_of_pos hδ]
    by_cases hcap : k - 1 ≤ Nat.floor (r + 1 / 2)
    · have hn₀_eq : (n₀ : ℝ) = (k : ℝ) - 1 := by
        rw [show n₀ = k - 1 from Nat.min_eq_left hcap, Nat.cast_sub (by omega), Nat.cast_one]
      have hfloor : (k : ℝ) - 1 ≤ r + 1 / 2 := by
        have h1 : ((k - 1 : ℕ) : ℝ) ≤ (Nat.floor (r + 1 / 2) : ℝ) := by exact_mod_cast hcap
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h1
        exact le_trans h1 (Nat.floor_le (by linarith))
      constructor <;> nlinarith
    · push Not at hcap; have hn₀_eq : (n₀ : ℝ) = (Nat.floor (r + 1 / 2) : ℝ) := by
        rw [show n₀ = Nat.floor (r + 1 / 2) from Nat.min_eq_right hcap.le]
      have hfl1 : (Nat.floor (r + 1 / 2) : ℝ) ≤ r + 1 / 2 := Nat.floor_le (by linarith)
      have hfl2 : r + 1 / 2 < (Nat.floor (r + 1 / 2) : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor <;> nlinarith

private lemma sin_pi_div_three_sq : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
  rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- First coordinate of the top vertex $A_3 = (0, 1)$ of the equilateral triangle ($m = 3$). -/
theorem tri_vertex_two_apply_zero : polyVertex 3 ⟨2, by omega⟩ 0 = 0 := by
  simp only [polyVertex_apply_zero, polyTheta_def, Nat.cast_ofNat]
  rw [show 3 * Real.pi / 2 - Real.pi / 3 + 2 * (2 * Real.pi / 3) =
      Real.pi / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi_div_two]

/-- Second coordinate of the top vertex $A_3 = (0, 1)$ of the equilateral triangle ($m = 3$). -/
theorem tri_vertex_two_apply_one : polyVertex 3 ⟨2, by omega⟩ 1 = 1 := by
  simp only [polyVertex_apply_one, polyTheta_def, Nat.cast_ofNat]
  rw [show 3 * Real.pi / 2 - Real.pi / 3 + 2 * (2 * Real.pi / 3) =
      Real.pi / 2 + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_pi_div_two]

private lemma distortion_polyCodebook_three {k : ℕ} (hk : 1 ≤ k) {counts : Fin 3 → ℕ}
    (hbal : ∀ i : Fin 3, k + 1 ≤ counts i ∧ counts i ≤ k + 2) :
    distortion (polyMeasure 3) (polyCodebook 3 counts) = polyDistortion 3 counts := by
  have hc : ∀ i : Fin 3, 2 ≤ counts i := fun i ↦ by have := (hbal i).1; omega
  rw [distortion_polyMeasure_eq_sum_sides (le_refl 3) _, polyDistortion_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← setDistortion_polySideGrid (le_refl 3) i (hc i),
    setDistortion_polySide_eq_integral (le_refl 3) _ i,
    setDistortion_polySide_eq_integral (le_refl 3) _ i]
  congr 1; refine intervalIntegral.integral_congr fun u hu ↦ ?_
  set s : ℝ := Real.sin (Real.pi / 3); have hs : 0 < s := sin_pi_div_pos (le_refl 3)
  have hs2 : s ^ 2 = 3 / 4 := sin_pi_div_three_sq
  rw [Set.uIcc_of_le (by linarith)] at hu; simp only [Nat.cast_ofNat] at hu
  change -s ≤ u ∧ u ≤ s at hu
  have hne_grid : (polySideGrid 3 i (counts i)).Nonempty :=
    ⟨polyVertex 3 i, polyVertex_left_mem_polySideGrid (le_refl 3) i (by have := hc i; omega)⟩
  have hsub_grid : polySideGrid 3 i (counts i) ⊆ polyCodebook 3 counts := fun p hp ↦ by
    rw [polyCodebook_def]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
  refine le_antisymm (minSqDist_mono hne_grid hsub_grid _) ?_
  rw [minSqDist_of_nonempty (hne_grid.mono hsub_grid), Finset.le_inf'_iff]; intro q hq
  rw [polyCodebook_def, Finset.mem_biUnion] at hq; obtain ⟨j, _, hqj⟩ := hq
  by_cases hji : j = i
  · rw [hji] at hqj; exact minSqDist_le hqj _
  · have hgrid_bound : minSqDist (polySideGrid 3 i (counts i)) (polySideIsom 3 i u) ≤
        (s / ((counts i : ℝ) - 1)) ^ 2 := by
      obtain ⟨x, hx, hxu⟩ := exists_gridBoth_dist_le (by linarith : -s < s) (hc i) hu.1 hu.2
      refine le_trans (minSqDist_le (Finset.mem_image_of_mem _ hx) _) ?_
      rw [(isometry_polySideIsom 3 i).dist_eq, Real.dist_eq, sq_abs]
      convert hxu using 2; field_simp; norm_num
    have hci1 : (1 : ℝ) ≤ (counts i : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (counts i : ℝ) := by exact_mod_cast hc i
      linarith
    have hle_s2 : (s / ((counts i : ℝ) - 1)) ^ 2 ≤ s ^ 2 := by
      rw [div_pow]; exact div_le_self (sq_nonneg s) (by nlinarith)
    have h_all : ∀ (j' : Fin 3) (hj'0 : j' ≠ ⟨0, by omega⟩) (c_j' : ℕ)
        (hc_j' : k + 1 ≤ c_j' ∧ c_j' ≤ k + 2) (q' : EuclideanSpace ℝ (Fin 2)),
        q' ∈ polySideGrid 3 j' c_j' →
        minSqDist (polySideGrid 3 i (counts i)) (polySideIsom 3 i u) ≤
          dist (polySideIsom 3 ⟨0, by omega⟩ u) q' ^ 2 := by
      intro j' hj'0 c_j' hc_j' q' hq'
      rw [polySideGrid_def, Finset.mem_image] at hq'; obtain ⟨v, hv, rfl⟩ := hq'
      rw [gridBothSet_def, Finset.mem_image] at hv; obtain ⟨r, _, rfl⟩ := hv
      have hj'12 : j'.1 = 1 ∨ j'.1 = 2 := by
        have := j'.isLt; have h0 := Fin.val_ne_of_ne hj'0; dsimp only at h0; omega
      have hcj1 : (0 : ℝ) < (c_j' : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (c_j' : ℝ) := by exact_mod_cast (by omega : 2 ≤ c_j')
        linarith
      set t : ℝ := (r : ℝ) / ((c_j' : ℝ) - 1)
      have ht0 : 0 ≤ t := by positivity
      have ht_le1 : t ≤ 1 := by
        dsimp [t]; rw [div_le_one hcj1]
        have hcast : (r.1 : ℝ) ≤ ((c_j' - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_pred_of_lt r.isLt
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast; linarith
      have hv_eq : polySideIsom 3 j'
          (gridBoth (-Real.sin (Real.pi / 3)) (Real.sin (Real.pi / 3)) c_j' r) =
            polySideParam 3 j' t := by
        rw [polySideParam_eq_polySideIsom (le_refl 3) j' t]; congr 1
        simp only [gridBoth_def, t, Nat.cast_ofNat]; field_simp [hcj1.ne']; ring
      simp only [Nat.cast_ofNat]; rw [hv_eq]
      have h_end : ∀ {w τ : ℝ} {v_end : EuclideanSpace ℝ (Fin 2)},
          v_end ∈ polySideGrid 3 i (counts i) →
          dist (polySideIsom 3 i u) v_end ^ 2 = w ^ 2 →
          0 ≤ w → w ≤ 2 * s → 0 ≤ τ → τ ≤ 1 → (τ = 0 ∨ 1 / ((c_j' : ℝ) - 1) ≤ τ) →
          dist (polySideIsom 3 ⟨0, by omega⟩ u) (polySideParam 3 j' t) ^ 2 =
            w ^ 2 - 2 * w * τ * s + 3 * τ ^ 2 →
          minSqDist (polySideGrid 3 i (counts i)) (polySideIsom 3 i u) ≤
            dist (polySideIsom 3 ⟨0, by omega⟩ u) (polySideParam 3 j' t) ^ 2 := by
        intro w τ v_end hv_end hdv hw0 hw2s hτ0 hτ1 hτ_pos hdist_eq; rw [hdist_eq]
        rcases hτ_pos with rfl | hτ_ge
        · refine le_trans (minSqDist_le hv_end _) ?_; rw [hdv]; ring_nf; exact le_rfl
        · by_cases hcase : w ≤ 2 * s * τ
          · refine le_trans (minSqDist_le hv_end _) ?_; rw [hdv]
            have hrem : 0 ≤ 3 * τ - 2 * w * s := by nlinarith [hs2]
            nlinarith [mul_nonneg hτ0 hrem]
          · push Not at hcase; refine le_trans hgrid_bound ?_; by_cases hτ_half : τ < 1 / 2
            · have hcj_ge4 : 4 ≤ c_j' := by
                by_contra hlt4; push Not at hlt4
                have h3 : (c_j' : ℝ) ≤ 3 := by exact_mod_cast (by omega : c_j' ≤ 3)
                have : 1 / 2 ≤ 1 / ((c_j' : ℝ) - 1) := by
                  rw [div_le_div_iff₀ (by norm_num) hcj1]; linarith
                linarith
              have hci_ge2' : (2 : ℝ) ≤ (counts i : ℝ) - 1 := by
                have h3 : (3 : ℝ) ≤ (counts i : ℝ) := by
                  exact_mod_cast (by have := (hbal i).1; have := hc_j'.2; omega : 3 ≤ counts i)
                linarith
              have hrel : (c_j' : ℝ) - 1 ≤ 2 * ((counts i : ℝ) - 1) := by
                have hi_ge : (k : ℝ) + 1 ≤ (counts i : ℝ) := by exact_mod_cast (hbal i).1
                have hj_le : (c_j' : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hc_j'.2
                have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                linarith
              have h1 : (s / ((counts i : ℝ) - 1)) ^ 2 ≤ 3 / ((c_j' : ℝ) - 1) ^ 2 := by
                rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [sq_nonneg ((counts i : ℝ) - 1), hs2]
              have h2 : 1 / ((c_j' : ℝ) - 1) ^ 2 ≤ τ ^ 2 := by
                rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hτ_ge 2
              nlinarith [mul_nonneg hw0 (show 0 ≤ w - 2 * s * τ by linarith),
                show 3 / ((c_j' : ℝ) - 1) ^ 2 = 3 * (1 / ((c_j' : ℝ) - 1) ^ 2) by ring]
            · push Not at hτ_half; refine le_trans hle_s2 ?_
              nlinarith [sq_nonneg (w - s),
                mul_nonneg (show 0 ≤ 2 * s - w by linarith) (show 0 ≤ s * (1 - τ) by nlinarith),
                mul_nonneg (show 0 ≤ τ - 1 / 2 by linarith) hτ0, hs2]
      rcases hj'12 with hj'1 | hj'2
      · rw [show j' = ⟨1, by omega⟩ from Fin.ext hj'1] at h_end ⊢
        have hparam1 : polySideParam 3 ⟨1, by omega⟩ t =
            (1 - t) • polyVertex 3 ⟨1, by omega⟩ + t • polyVertex 3 ⟨2, by omega⟩ := by
          rw [polySideParam_def]; congr 2
        refine h_end (w := s - u) (τ := t)
          (polyVertex_right_mem_polySideGrid (le_refl 3) i (hc i))
          (by rw [sq_dist_polySideIsom_right (le_refl 3) i u]; dsimp [s]; ring)
          (by dsimp [s]; linarith [hu.2]) (by dsimp [s]; linarith [hu.1])
          ht0 ht_le1 (by
            by_cases hr0 : r.1 = 0
            · exact Or.inl (by simp [t, hr0])
            · right; exact div_le_div_of_nonneg_right
                (by exact_mod_cast (Nat.pos_of_ne_zero hr0)) hcj1.le) ?_
        rw [hparam1, polySideIsom_zero (le_refl 3) u, polyVertex_one_eq (le_refl 3),
          EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
        simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          embedReal_apply_zero, embedReal_apply_one, polyBaseOffset_apply_zero,
          polyBaseOffset_apply_one, tri_vertex_two_apply_zero, tri_vertex_two_apply_one,
          Nat.cast_ofNat, Real.cos_pi_div_three, Real.dist_eq, sq_abs]
        dsimp [s]; linear_combination t ^ 2 * hs2
      · rw [show j' = ⟨2, by omega⟩ from Fin.ext hj'2] at h_end ⊢
        have hparam2 : polySideParam 3 ⟨2, by omega⟩ t =
            (1 - t) • polyVertex 3 ⟨2, by omega⟩ + t • polyVertex 3 ⟨0, by omega⟩ := by
          rw [polySideParam_def]; congr 1; congr 1; congr 1; exact Fin.ext (by simp)
        refine h_end (w := u + s) (τ := 1 - t)
          (polyVertex_left_mem_polySideGrid (le_refl 3) i (by have := hc i; omega))
          (sq_dist_polySideIsom_left (le_refl 3) i u) (by dsimp [s]; linarith [hu.1])
          (by dsimp [s]; linarith [hu.2]) (by linarith)
          (by linarith) (by
            by_cases hr_last : r.1 = c_j' - 1
            · left; dsimp [t]
              rw [hr_last, Nat.cast_sub (by omega), Nat.cast_one, div_self hcj1.ne', sub_self]
            · right; have hr_le2 : r.1 + 1 ≤ c_j' - 1 := by have := r.isLt; omega
              dsimp [t]; rw [one_sub_div hcj1.ne']; refine div_le_div_of_nonneg_right ?_ hcj1.le
              have hcast : ((r.1 + 1 : ℕ) : ℝ) ≤ ((c_j' - 1 : ℕ) : ℝ) := by exact_mod_cast hr_le2
              rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one] at hcast
              linarith) ?_
        rw [hparam2, polySideIsom_zero (le_refl 3) u, polyVertex_zero_eq (le_refl 3),
          EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
        simp only [Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          embedReal_apply_zero, embedReal_apply_one, polyBaseOffset_apply_zero,
          polyBaseOffset_apply_one, tri_vertex_two_apply_zero, tri_vertex_two_apply_one,
          Nat.cast_ofNat, Real.cos_pi_div_three, Real.dist_eq, sq_abs]
        dsimp [s]; linear_combination (1 - t) ^ 2 * hs2
    let j_rot : Fin 3 := ⟨(j.1 + 3 - i.1) % 3, Nat.mod_lt _ (by omega)⟩
    have hq_rot : (polyRot 3 ^ i.1).symm q ∈ polySideGrid 3 j_rot (counts j) := by
      rw [polySideGrid_def, Finset.mem_image] at hqj ⊢; obtain ⟨v, hv, rfl⟩ := hqj
      exact ⟨v, hv, (polyRot_symm_polySideIsom (le_refl 3) i j v).symm⟩
    rw [← polyRot_pow_polySideIsom (le_refl 3) i u, ← (polyRot 3 ^ i.1).symm.dist_eq,
      (polyRot 3 ^ i.1).symm_apply_apply]
    exact h_all j_rot (mod_sub_ne_zero (by omega) hji) (counts j) (hbal j)
      ((polyRot 3 ^ i.1).symm q) hq_rot

/-- For all `3 ≤ m` (including `m = 3`) and balanced side counts `k + 1 ≤ counts i ≤ k + 2`
(`1 ≤ k`), `distortion (polyMeasure m) (polyCodebook m counts) = polyDistortion m counts`. -/
theorem distortion_polyCodebook_balanced {m k : ℕ} (hm : 3 ≤ m) (hk : 1 ≤ k)
    {counts : Fin m → ℕ} (hbal : ∀ i : Fin m, k + 1 ≤ counts i ∧ counts i ≤ k + 2) :
    distortion (polyMeasure m) (polyCodebook m counts) = polyDistortion m counts := by
  by_cases hm4 : 4 ≤ m
  · exact distortion_polyCodebook hm4 fun i ↦ by have := (hbal i).1; omega
  · have hm3 : m = 3 := by omega
    subst hm3; exact distortion_polyCodebook_three hk hbal

end BoundaryCodebooks

section Proposition51

/-- Proposition 5.1: for any boundary-supported conditional optimal
$n$-point set $\gamma$ on a regular $m$-sided polygon ($m \ge 4$, $n \ge m$), the points on side
$0$ are equally spaced with Cartesian coordinates `\eqref{eqMe44}`, side $i$ is the rotational
image $T^i(\gamma \cap A_1 A_2(n_i))$, and the side and total distortions satisfy
`\eqref{eqMe451}`. -/
theorem prop01_side_zero_eq_and_distortion {m n : ℕ} (hm : 4 ≤ m) (_hmn : m ≤ n)
    {γ : Finset (EuclideanSpace ℝ (Fin 2))} (hopt : IsBoundaryCondOptimalSet m n γ) :
    let counts : Fin m → ℕ := fun i ↦ (γ.filter (· ∈ polySide m i)).card
    let n₁ : ℕ := counts ⟨0, by omega⟩
    (∀ i : Fin m, 2 ≤ counts i) ∧
    ∑ i : Fin m, counts i = γ.card + m ∧
    γ.filter (· ∈ polySide m ⟨0, by omega⟩) = polySideGrid m ⟨0, by omega⟩ n₁ ∧
    γ.filter (· ∈ polySide m ⟨0, by omega⟩) = Finset.univ.image (fun j : Fin n₁ ↦
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-Real.sin (Real.pi / m) +
              2 * (j : ℝ) * Real.sin (Real.pi / m) / ((n₁ : ℝ) - 1),
            -Real.cos (Real.pi / m)]) ∧
    (∀ i : Fin m, γ.filter (· ∈ polySide m i) = polySideGrid m i (counts i) ∧
      γ.filter (· ∈ polySide m i) =
        (polySideGrid m ⟨0, by omega⟩ (counts i)).image ((polyAffineT m)^[i.1])) ∧
    (∀ i : Fin m, setDistortion (polyMeasure m) (γ.filter (· ∈ polySide m i)) (polySide m i) =
        Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((counts i : ℝ) - 1) ^ 2)) ∧
    distortion (polyMeasure m) γ = polyDistortion m counts := by
  have hm3 : 3 ≤ m := by omega
  rcases hopt with ⟨hβ, hsub, hcard, hmin, _⟩; dsimp only
  set counts : Fin m → ℕ := fun i ↦ (γ.filter (· ∈ polySide m i)).card
  have hcounts_ge2 : ∀ i : Fin m, 2 ≤ counts i := fun i ↦ side_filter_card_ge_two hm3 hβ i
  have hsum_counts : ∑ i : Fin m, counts i = γ.card + m := sum_card_filter_polySide_eq hm3 hβ hsub
  have hside_eq : ∀ i : Fin m, γ.filter (· ∈ polySide m i) = polySideGrid m i (counts i) := by
    intro i
    have hge_iff := setDistortion_polySide_ge_and_eq_iff hm3 i (mem_filter_polySide_left hβ i)
      (mem_filter_polySide_right hβ i) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
      (hcounts_ge2 i) rfl
    rw [← hge_iff.2]; refine le_antisymm ?_ hge_iff.1; let γ' := polyCodebook m counts
    have hcard' : γ'.card ≤ n := by rw [card_polyCodebook hm3 hcounts_ge2, hsum_counts]; omega
    have hle := hmin γ'
      (polyBeta_subset_polyCodebook hm3 fun r ↦ by have := hcounts_ge2 r; omega)
      (polyCodebook_subset_polyBoundary hm3 hcounts_ge2) hcard'
    rw [distortion_polyMeasure_eq_polySideDistortionSum hm hβ hsub,
      distortion_polyCodebook hm hcounts_ge2, polySideDistortionSum_def,
      polyDistortion_def] at hle
    have hother : ∀ j ∈ (Finset.univ.erase i : Finset (Fin m)),
        Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((counts j : ℝ) - 1) ^ 2) ≤
          setDistortion (polyMeasure m) (γ.filter (· ∈ polySide m j)) (polySide m j) := fun j _ ↦
      (setDistortion_polySide_ge_and_eq_iff hm3 j (mem_filter_polySide_left hβ j)
        (mem_filter_polySide_right hβ j) (fun p hp ↦ (Finset.mem_filter.mp hp).2)
        (hcounts_ge2 j) rfl).1
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ setDistortion (polyMeasure m) (γ.filter (· ∈ polySide m j)) (polySide m j))
      (Finset.mem_univ i)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ Real.sin (Real.pi / m) ^ 2 / (3 * (m : ℝ) * ((counts j : ℝ) - 1) ^ 2))
      (Finset.mem_univ i)
    have hsum_er := Finset.sum_le_sum hother; linarith
  have hrot_img : ∀ i : Fin m, polySideGrid m i (counts i) =
        (polySideGrid m ⟨0, by omega⟩ (counts i)).image ((polyAffineT m)^[i.1]) := by
    intro i; rw [polySideGrid_def, polySideGrid_def, Finset.image_image]
    congr 1; ext u; simp only [Function.comp_apply]
    have hT : ∀ (r : ℕ) (w : EuclideanSpace ℝ (Fin 2)),
        (polyAffineT m)^[r] w = (polyRot m ^ r) w := by
      intro r; induction r with
      | zero => intro w; rfl
      | succ r ih => intro w; rw [Function.iterate_succ_apply', pow_succ', IsometryEquiv.coe_mul,
          Function.comp_apply, ih, polyAffineT_eq_polyRot hm3]
    rw [hT, polyRot_pow_polySideIsom hm3 i u]
  refine ⟨hcounts_ge2, hsum_counts, hside_eq ⟨0, by omega⟩, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [hside_eq ⟨0, by omega⟩]; exact polySideGrid_zero_eq hm3 (counts ⟨0, by omega⟩)
  · intro i; refine ⟨hside_eq i, ?_⟩; conv_lhs => rw [hside_eq i]; exact hrot_img i
  · intro i; conv_lhs => rw [hside_eq i]; exact setDistortion_polySideGrid hm3 i (hcounts_ge2 i)
  · rw [distortion_polyMeasure_eq_polySideDistortionSum hm hβ hsub, polySideDistortionSum_def,
      polyDistortion_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hside_eq i]; exact setDistortion_polySideGrid hm3 i (hcounts_ge2 i)

end Proposition51

end Papers.arxiv_2402_08036
