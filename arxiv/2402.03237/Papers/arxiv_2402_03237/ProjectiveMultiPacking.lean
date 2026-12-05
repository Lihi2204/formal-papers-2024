module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wedad Alharbi, Daniel Freeman, Dorsa
   Ghoreishi, Brody Johnson, N. Lovasoa Randrianarivony, "Declipping and the recovery of vectors
   from saturated measurements", arXiv:2402.03237 (arXiv:2402.03237v1),
   https://arxiv.org/abs/2402.03237, DOI: https://doi.org/10.1007/s00041-025-10194-3. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import PaperLib.Analysis.EquiangularTightFrame.WelchBound
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Papers.arxiv_2402_03237.Defs

import Papers.arxiv_2402_03237.SaturationCharacterization
public import PaperLib.LinearAlgebra.Projectivization.AngularMetricExt

/-!
# Projective Multi-Packings and Full-Spark Saturation Recovery Bounds

Minimal frame redundancy for `λ`-saturation recovery via projective angular multi-packings,
full-spark sub-frame characterizations, exact critical saturation formulas for `(n + 1)`-vector
unit-norm frames via mutual coherence and the Welch / Strohmer–Heath bound, and two-sided
subfamily coherence bounds for general full-spark unit-norm frames, proved under standard Lean
axioms.

## Main declarations

- Full-spark frames & matrix bridges: `IsFullSparkFrame`, `isFullSparkFrame_def`,
  `isFullSparkFrame_iff`, `IsFullSparkFrame.finrank_le_card`,
  `IsFullSparkFrame.isFrame_subtype_iff_finrank_le_ncard`,
  `isFullSparkFrame_iff_inGeneralLinearPosition`, `isFullSparkFrame_iff_isFullSpark`,
  `isFullSparkFrame_simplexETF`, `isFullSparkFrame_icosahedralEquiangularFrame`.
- Projective line families & multi-packing equivalence: `projLine`, `unitProjLine`,
  `mercedesLine_isBallPacking_and_gt_count_gt_one`, `doesSaturationRecovery_iff_isMultiPacking`,
  `doesSaturationRecovery_euclidean_iff_isMultiPacking`.
- Full-spark sphere characterization & minimax formula:
  `doesSaturationRecovery_fullSpark_iff_forall_sphere`,
  `isGreatest_criticalSaturationLevel_fullSpark`.
- Critical saturation for `(n + 1)`-element unit-norm frames:
  `criticalSaturationLevel_eq_sqrt_maxCoherence`,
  `sqrt_one_add_inv_finrank_le_criticalSaturationLevel`,
  `criticalSaturationLevel_eq_sqrt_one_add_inv_finrank_iff`,
  `criticalSaturationLevel_eq_sqrt_one_add_inv_finrank_iff_exists`,
  `criticalSaturationLevel_simplexETF`, `criticalSaturationLevel_eq_one_of_not_isFullSparkFrame`,
  `icosahedralEquiangularFrame_criticalSaturationLevel_gt`,
  `not_doesSaturationRecovery_const_single`.
- General full-spark coherence bounds: `subfamilyMinCoherence`, `subfamilyMinCoherence_def`,
  `isGreatest_subfamilyMinCoherence`,
  `subfamilyMinCoherence_le_and_criticalSaturationLevel_le_sqrt`.

## Source correspondence

From `AFGJR_saturation_recovery.tex` (`arXiv:2402.03237v1`):

- `\label{S:Min}` (Section 3, projective lines, packings, full-spark frames): `IsFullSparkFrame`,
  `IsFullSparkFrame.isFrame_subtype_iff_finrank_le_ncard`, `projLine`, `unitProjLine`,
  `mercedesLine_isBallPacking_and_gt_count_gt_one`.
- `\label{P:pack}` (Section 3): `doesSaturationRecovery_iff_isMultiPacking`,
  `doesSaturationRecovery_euclidean_iff_isMultiPacking`.
- Section 3 (arbitrary-norm full-spark characterization and minimax formula):
  `doesSaturationRecovery_fullSpark_iff_forall_sphere`,
  `isGreatest_criticalSaturationLevel_fullSpark`.
- `\label{E:Welch}`, `\label{C:MB}` (Section 3): `criticalSaturationLevel_eq_sqrt_maxCoherence`,
  `sqrt_one_add_inv_finrank_le_criticalSaturationLevel`,
  `criticalSaturationLevel_eq_sqrt_one_add_inv_finrank_iff`,
  `criticalSaturationLevel_simplexETF`, `criticalSaturationLevel_eq_one_of_not_isFullSparkFrame`.
- `\label{E:a}` (Section 3): `subfamilyMinCoherence`, `isGreatest_subfamilyMinCoherence`,
  `subfamilyMinCoherence_le_and_criticalSaturationLevel_le_sqrt`.

## Formalization Notes

In `AFGJR_saturation_recovery.tex` (`arXiv:2402.03237v1`), Section 3 contains two minor statement
discrepancies noted in `README.md#formalization-notes`:

1. Line 289 defines an `L`-fold multi-packing by `d(x, x_j) > \varepsilon` for at most `L`
   indices, whereas the proof of `\label{P:pack}` (line 318) and the `L = 1` ball-packing
   equivalence use `d(x, x_j) < \varepsilon`; `mercedesLine_isBallPacking_and_gt_count_gt_one`
   illustrates the distinction on the planar Mercedes-Benz configuration at `\varepsilon = \pi/6`.
2. In `\label{C:MB}` (lines 345, 347), equality `\lambda_c = 2^{-1/2}(1 + 1/n)^{1/2}` requires
   tightness in addition to equiangularity (as stated in the proof on line 353 citing Strohmer and
   Heath), witnessed by `icosahedralEquiangularFrame_criticalSaturationLevel_gt`, and the
   non-full-spark clause `\lambda_c = 1` retains the standing frame hypothesis, witnessed by
   `not_doesSaturationRecovery_const_single`.
-/

public section

namespace Papers.arxiv_2402_03237

open Filter Set Topology
open scoped LinearAlgebra.Projectivization Projectivization.Angular InnerProductSpace

/-! ### Full-spark frames and synthesis-matrix bridges -/

section FullSparkBasic

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A family `x : J → H` in a real inner product space is a full-spark frame if it is a frame of
`H` and every finite subfamily of cardinality at most `Module.finrank ℝ H` is linearly
independent over `ℝ`. -/
def IsFullSparkFrame (x : J → H) : Prop :=
  IsFrame x ∧ ∀ s : Finset J, s.card ≤ Module.finrank ℝ H → LinearIndependent ℝ (fun j : s ↦ x j)

/-- Definitional unfolding of `IsFullSparkFrame`. -/
theorem isFullSparkFrame_def (x : J → H) :
    IsFullSparkFrame x =
      (IsFrame x ∧
        ∀ s : Finset J, s.card ≤ Module.finrank ℝ H → LinearIndependent ℝ (fun j : s ↦ x j)) := by
  rfl

@[simp, grind =]
theorem isFullSparkFrame_iff {x : J → H} :
    IsFullSparkFrame x ↔
      IsFrame x ∧
        ∀ s : Finset J, s.card ≤ Module.finrank ℝ H → LinearIndependent ℝ (fun j : s ↦ x j) := by
  rfl

/-- Every full-spark frame is a frame. -/
theorem IsFullSparkFrame.isFrame {x : J → H} (hx : IsFullSparkFrame x) : IsFrame x :=
  (isFullSparkFrame_iff.mp hx).1

/-- Every subfamily of size at most `Module.finrank ℝ H` of a full-spark frame is linearly
independent. -/
theorem IsFullSparkFrame.linearIndependent {x : J → H} (hx : IsFullSparkFrame x) (s : Finset J)
    (hs : s.card ≤ Module.finrank ℝ H) : LinearIndependent ℝ (fun j : s ↦ x j) :=
  (isFullSparkFrame_iff.mp hx).2 s hs

/-- Any finite full-spark frame of a finite-dimensional real Hilbert space has at least
`Module.finrank ℝ H` elements. -/
theorem IsFullSparkFrame.finrank_le_card [Fintype J] [FiniteDimensional ℝ H] {x : J → H}
    (hx : IsFullSparkFrame x) : Module.finrank ℝ H ≤ Fintype.card J := by
  classical
  have hspan : Submodule.span ℝ (Set.range x) = ⊤ :=
    FiniteFrame.isFrame_iff_span_range_eq_top.mp (isFrame_iff_finiteFrame.mp hx.isFrame)
  calc Module.finrank ℝ H = Module.finrank ℝ (⊤ : Submodule ℝ H) := by simp
    _ = Module.finrank ℝ (Submodule.span ℝ (Set.range x)) := by rw [hspan]
    _ ≤ (Set.range x).toFinset.card := finrank_span_le_card (Set.range x)
    _ ≤ Fintype.card J := by
      rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq Finset.card_univ

/-- For a finite full-spark frame `x : J → H` of a finite-dimensional real Hilbert space, a
subfamily `(x j)_{j ∈ S}` is a frame of `H` if and only if `Module.finrank ℝ H ≤ S.ncard`. -/
theorem IsFullSparkFrame.isFrame_subtype_iff_finrank_le_ncard [Finite J] [FiniteDimensional ℝ H]
    {x : J → H} (hx : IsFullSparkFrame x) (S : Set J) :
    IsFrame (fun j : S ↦ x j) ↔ Module.finrank ℝ H ≤ S.ncard := by
  classical
  let _ : Fintype J := Fintype.ofFinite J
  obtain ⟨B, hv⟩ := hx.isFrame.exists_isBesselFamily
  rw [isFrame_subtype_iff_span_eq_top hv]
  refine ⟨fun hspan ↦ ?_, fun hle ↦ ?_⟩
  · have himg_eq : (x '' S).toFinset = S.toFinset.image x := by ext w; simp
    calc Module.finrank ℝ H = Module.finrank ℝ (⊤ : Submodule ℝ H) := by simp
      _ = Module.finrank ℝ (Submodule.span ℝ (x '' S)) := by rw [hspan]
      _ ≤ (x '' S).toFinset.card := finrank_span_le_card (x '' S)
      _ = (S.toFinset.image x).card := by rw [himg_eq]
      _ ≤ S.toFinset.card := Finset.card_image_le
      _ = S.ncard := (Set.ncard_eq_toFinset_card' S).symm
  · have hcard : Module.finrank ℝ H ≤ S.toFinset.card := by
      rwa [← Set.ncard_eq_toFinset_card' S]
    obtain ⟨t, htS, htcard⟩ := Finset.exists_subset_card_eq hcard
    have hli : LinearIndependent ℝ (fun j : t ↦ x j) := hx.linearIndependent t htcard.le
    have hfinrank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : t ↦ x j)) =
        Module.finrank ℝ H := by
      simpa [Set.finrank, htcard] using (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
    rw [eq_top_iff, ← Submodule.eq_top_of_finrank_eq hfinrank]
    exact Submodule.span_mono
      (by rintro _ ⟨j, rfl⟩; exact ⟨j.1, Set.mem_toFinset.mp (htS j.2), rfl⟩)

end FullSparkBasic

section FullSparkMatrixBridges

/-- On `EuclideanSpace ℝ (Fin n)`, a finite family `x : J → EuclideanSpace ℝ (Fin n)` is a
full-spark frame if and only if `n ≤ Fintype.card J` and its synthesis matrix is in General
Linear Position. -/
theorem isFullSparkFrame_iff_inGeneralLinearPosition {J : Type*} [Fintype J] {n : ℕ}
    {x : J → EuclideanSpace ℝ (Fin n)} :
    IsFullSparkFrame x ↔
      n ≤ Fintype.card J ∧ (Matrix.of fun i j ↦ x j i).InGeneralLinearPosition := by
  let M : Matrix (Fin n) J ℝ := Matrix.of fun i j ↦ x j i
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hli_iff (s : Finset J) :
      LinearIndependent ℝ (fun j : s ↦ x j) ↔ LinearIndependent ℝ (fun j : s ↦ M.col j) := by
    rw [show (fun j : s ↦ x j) = e.toLinearMap ∘ (fun j : s ↦ M.col j) from
      funext fun _ ↦ PiLp.ext fun _ ↦ rfl, LinearMap.linearIndependent_iff e.toLinearMap e.ker]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  refine ⟨fun hx ↦ ⟨hdim ▸ hx.finrank_le_card, (Matrix.inGeneralLinearPosition_iff M).mpr
    fun s hs ↦ (hli_iff s).mp (hx.linearIndependent s (by rw [Fintype.card_fin] at hs; omega))⟩,
    fun ⟨hn, hglp⟩ ↦ ?_⟩
  have hall (s : Finset J) (hs : s.card ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :
      LinearIndependent ℝ (fun j : s ↦ x j) :=
    (hli_iff s).mpr ((Matrix.inGeneralLinearPosition_iff M).mp hglp s
      (by rw [Fintype.card_fin]; omega))
  obtain ⟨t, _, htcard⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset J)) (by simpa using hn)
  have hfinrank : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : t ↦ x j)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    have h := linearIndependent_iff_card_eq_finrank_span.mp (hall t (by omega))
    simpa [Set.finrank, htcard, hdim] using h.symm
  have htop : Submodule.span ℝ (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← Submodule.eq_top_of_finrank_eq hfinrank]
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩)
  exact isFullSparkFrame_iff.mpr
    ⟨isFrame_iff_finiteFrame.mpr (FiniteFrame.isFrame_iff_span_range_eq_top.mpr htop), hall⟩

/-- When `n < Fintype.card J`, `IsFullSparkFrame x` is equivalent to `Matrix.IsFullSpark` of the
synthesis matrix of `x`. -/
theorem isFullSparkFrame_iff_isFullSpark {J : Type*} [Fintype J] {n : ℕ}
    {x : J → EuclideanSpace ℝ (Fin n)} (hmn : n < Fintype.card J) :
    IsFullSparkFrame x ↔ Matrix.IsFullSpark (Matrix.of fun i j ↦ x j i) := by
  rw [isFullSparkFrame_iff_inGeneralLinearPosition,
    Matrix.isFullSpark_iff_inGeneralLinearPosition, Fintype.card_fin]
  exact ⟨fun h ↦ ⟨hmn, h.2⟩, fun h ↦ ⟨hmn.le, h.2⟩⟩

/-- The regular simplex ETF `FiniteFrame.simplexETF n` (`n ≥ 1`) is a full-spark frame. -/
theorem isFullSparkFrame_simplexETF (n : ℕ) [NeZero n] :
    IsFullSparkFrame (FiniteFrame.simplexETF n) :=
  isFullSparkFrame_iff_inGeneralLinearPosition.mpr
    ⟨by simp, FiniteFrame.inGeneralLinearPosition_simplexETF n⟩

/-- The four-vector icosahedral equiangular frame in `EuclideanSpace ℝ (Fin 3)` is a full-spark
frame. -/
theorem isFullSparkFrame_icosahedralEquiangularFrame :
    IsFullSparkFrame FiniteFrame.icosahedralEquiangularFrame :=
  isFullSparkFrame_iff_inGeneralLinearPosition.mpr
    ⟨by decide, FiniteFrame.inGeneralLinearPosition_icosahedralEquiangularFrame⟩

end FullSparkMatrixBridges

/-! ### Projective line families and multi-packing convention counterexample -/

section ProjectiveLines

variable {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The family of projective lines `[x j] ∈ ℙ ℝ H` spanned by a family `x : J → H` of nonzero
vectors. -/
noncomputable def projLine (x : J → H) (hx_ne : ∀ j, x j ≠ 0) : J → ℙ ℝ H :=
  fun j ↦ Projectivization.mk ℝ (x j) (hx_ne j)

/-- Definitional unfolding of `projLine`. -/
theorem projLine_def (x : J → H) (hx_ne : ∀ j, x j ≠ 0) :
    projLine x hx_ne = fun j ↦ Projectivization.mk ℝ (x j) (hx_ne j) := by rfl

@[simp, grind =]
theorem projLine_apply (x : J → H) (hx_ne : ∀ j, x j ≠ 0) (j : J) :
    projLine x hx_ne j = Projectivization.mk ℝ (x j) (hx_ne j) := by rfl

/-- The family of projective lines `[x j] ∈ ℙ ℝ H` spanned by a family `x : J → H` of unit
vectors. -/
noncomputable def unitProjLine (x : J → H) (hx_unit : ∀ j, ‖x j‖ = 1) : J → ℙ ℝ H :=
  projLine x fun j ↦ norm_ne_zero_iff.mp (by rw [hx_unit j]; exact one_ne_zero)

/-- Definitional unfolding of `unitProjLine`. -/
theorem unitProjLine_def (x : J → H) (hx_unit : ∀ j, ‖x j‖ = 1) :
    unitProjLine x hx_unit =
      projLine x fun j ↦ norm_ne_zero_iff.mp (by rw [hx_unit j]; exact one_ne_zero) := by
  rfl

@[simp, grind =]
theorem unitProjLine_apply (x : J → H) (hx_unit : ∀ j, ‖x j‖ = 1) (j : J) :
    unitProjLine x hx_unit j =
      Projectivization.mk ℝ (x j)
        (norm_ne_zero_iff.mp (by rw [hx_unit j]; exact one_ne_zero)) := by
  rfl

/-- At radius `π / 6`, the planar Mercedes-Benz projective line family `mercedesLine` is both an
open-ball packing and a `1`-fold multi-packing under `<`, whereas `2` centers lie at angular
distance strictly greater than `π / 6` from `mercedesLine 0`. -/
theorem mercedesLine_isBallPacking_and_gt_count_gt_one :
    Metric.IsBallPacking Projectivization.mercedesLine (Real.pi / 6) ∧
      Metric.IsMultiPacking Projectivization.mercedesLine (Real.pi / 6) 1 ∧
      {j : Fin 3 | Real.pi / 6 <
        dist (Projectivization.mercedesLine 0) (Projectivization.mercedesLine j)}.ncard =
        2 := by
  have hpack : Metric.IsBallPacking Projectivization.mercedesLine (Real.pi / 6) :=
    Projectivization.Angular.isGreatest_isBallPacking_mercedesLine.1.2
  refine ⟨hpack, Metric.isMultiPacking_one_iff_isBallPacking.mpr hpack, ?_⟩
  have hset :
      {j : Fin 3 |
        Real.pi / 6 <
          dist (Projectivization.mercedesLine 0) (Projectivization.mercedesLine j)} =
        (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext j
    refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
    · fin_cases j
      · exfalso
        have hj' : Real.pi / 6 <
            dist (Projectivization.mercedesLine 0) (Projectivization.mercedesLine 0) := hj
        rw [dist_self] at hj'
        linarith [Real.pi_pos]
      · decide
      · decide
    · rw [Finset.mem_coe] at hj
      fin_cases hj <;>
      · change Real.pi / 6 < (Projectivization.mercedesLine 0).angleDist _
        rw [Projectivization.angleDist_mercedesLine_of_ne (by decide)]
        linarith [Real.pi_pos]
  rw [hset, Set.ncard_coe_finset]
  decide

end ProjectiveLines

/-! ### Projective multi-packing equivalence and full-spark minimax formula -/

section MultiPackingAndSphere

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [Nontrivial H]

private lemma recovery_fullSpark_iff_sphere_ncard {x : J → H} (hx : IsFullSparkFrame x)
    {lam : ℝ} (hlam0 : 0 < lam) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1) ↔
      ∀ u ∈ Metric.sphere (0 : H) 1,
        {j : J | lam < |⟪u, x j⟫_ℝ|}.ncard ≤ Fintype.card J - Module.finrank ℝ H := by
  obtain ⟨B, hv⟩ := hx.isFrame.exists_isBesselFamily
  have hdim_le : Module.finrank ℝ H ≤ Fintype.card J := hx.finrank_le_card
  have hcompl_eq (u : H) : {j : J | lam < |⟪u, x j⟫_ℝ|} = (unsatSet x lam u)ᶜ := by ext j; simp
  have hadd_card (u : H) :
      (unsatSet x lam u).ncard + {j : J | lam < |⟪u, x j⟫_ℝ|}.ncard = Fintype.card J := by
    have h := Set.ncard_add_ncard_compl (unsatSet x lam u)
    rwa [← hcompl_eq u, Nat.card_eq_fintype_card] at h
  rw [doesSaturationRecovery_closedBall_iff_forall_le_isFrame_unsatSet hx.isFrame hlam0
    zero_lt_one]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right] at hu
    have hncard := (hx.isFrame_subtype_iff_finrank_le_ncard (unsatSet x lam u)).mp (h u hu.le)
    have hadd := hadd_card u
    omega
  · rcases eq_or_ne u 0 with rfl | hu0
    · obtain ⟨w, hw⟩ :=
        (NormedSpace.sphere_nonempty (x := (0 : H)) (r := 1)).mpr zero_le_one
      have hw_le := h w hw
      have hw_add := hadd_card w
      have hw_frame : IsFrame (fun j : unsatSet x lam w ↦ x j) :=
        (hx.isFrame_subtype_iff_finrank_le_ncard (unsatSet x lam w)).mpr (by omega)
      exact hw_frame.mono_set hv fun j _ ↦ by simp [hlam0.le]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let w : H := ‖u‖⁻¹ • u
      have hw_sphere : w ∈ Metric.sphere (0 : H) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
      have hw_le := h w hw_sphere
      have hw_add := hadd_card w
      have hw_frame : IsFrame (fun j : unsatSet x lam w ↦ x j) :=
        (hx.isFrame_subtype_iff_finrank_le_ncard (unsatSet x lam w)).mpr (by omega)
      refine hw_frame.mono_set hv fun j hj ↦ ?_
      rw [mem_unsatSet_iff] at hj ⊢
      have huv : u = ‖u‖ • w := by simp [w, smul_inv_smul₀ hu_pos.ne']
      calc |⟪u, x j⟫_ℝ| = ‖u‖ * |⟪w, x j⟫_ℝ| := by
            conv_lhs => rw [huv]
            rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos hu_pos]
        _ ≤ 1 * lam := mul_le_mul hu hj (abs_nonneg _) zero_le_one
        _ = lam := one_mul lam

/-- A full-spark frame of unit vectors in `H` does `lam`-saturation recovery (`0 < lam < 1`) on
`Metric.closedBall 0 1` if and only if its projective line family `unitProjLine x hx_unit` forms a
`(Fintype.card J - Module.finrank ℝ H)`-fold open-ball multi-packing of radius `Real.arccos lam`
in `ℙ ℝ H`. -/
theorem doesSaturationRecovery_iff_isMultiPacking {x : J → H} (hx : IsFullSparkFrame x)
    (hx_unit : ∀ j, ‖x j‖ = 1) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1) ↔
      Metric.IsMultiPacking (unitProjLine x hx_unit) (Real.arccos lam)
        (Fintype.card J - Module.finrank ℝ H) := by
  rw [recovery_fullSpark_iff_sphere_ncard hx hlam0, Metric.isMultiPacking_iff_ncard]
  have hlam_mem : lam ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hlam1.le⟩
  have hset_eq : ∀ {u : H} (hu0 : u ≠ 0), ‖u‖ = 1 →
      {j : J |
        dist (Projectivization.mk ℝ u hu0) (unitProjLine x hx_unit j) < Real.arccos lam} =
        {j : J | lam < |⟪u, x j⟫_ℝ|} := by
    intro u hu0 hu1; ext j
    have habs_le : |⟪u, x j⟫_ℝ| ≤ 1 := by
      calc |⟪u, x j⟫_ℝ| ≤ ‖u‖ * ‖x j‖ := abs_real_inner_le_norm u (x j)
        _ = 1 := by rw [hu1, hx_unit j, mul_one]
    simp only [Set.mem_ofPred_eq, Projectivization.Angular.dist_eq_angleDist, unitProjLine_apply,
      Projectivization.angleDist_mk_of_norm_eq_one hu0 _ hu1 (hx_unit j), Real.norm_eq_abs]
    exact Real.strictAntiOn_arccos.lt_iff_gt ⟨by linarith [abs_nonneg ⟪u, x j⟫_ℝ], habs_le⟩
      hlam_mem
  refine ⟨fun h p ↦ ?_, fun h u hu ↦ ?_⟩
  · have hp_set := hset_eq p.unitRep_ne_zero p.norm_unitRep
    rw [p.mk_unitRep] at hp_set
    rw [hp_set]
    exact h p.unitRep (by simp [p.norm_unitRep])
  · rw [Metric.mem_sphere, dist_zero_right] at hu
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    rw [← hset_eq hu0 hu]
    exact h (Projectivization.mk ℝ u hu0)

/-- Euclidean specialization of `doesSaturationRecovery_iff_isMultiPacking` for a full-spark
unit-norm frame `x : Fin m → EuclideanSpace ℝ (Fin n)` (`n ≥ 1`): `lam`-saturation recovery on
the unit ball is equivalent to an `(m - n)`-fold projective multi-packing of radius
`Real.arccos lam`. -/
theorem doesSaturationRecovery_euclidean_iff_isMultiPacking {m n : ℕ} [NeZero n]
    {x : Fin m → EuclideanSpace ℝ (Fin n)} (hx : IsFullSparkFrame x) (hx_unit : ∀ j, ‖x j‖ = 1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ↔
      Metric.IsMultiPacking (unitProjLine x hx_unit) (Real.arccos lam) (m - n) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  simpa [Fintype.card_fin] using doesSaturationRecovery_iff_isMultiPacking hx hx_unit hlam0 hlam1

/-- A full-spark frame `x : J → H` (with arbitrary vector norms) does `lam`-saturation recovery
(`0 < lam`) on `Metric.closedBall 0 1` if and only if for every unit vector `u` on the unit sphere
`Metric.sphere 0 1`, at most `Fintype.card J - Module.finrank ℝ H` frame coefficients exceed `lam`
in magnitude. -/
theorem doesSaturationRecovery_fullSpark_iff_forall_sphere {x : J → H} (hx : IsFullSparkFrame x)
    {lam : ℝ} (hlam0 : 0 < lam) :
    DoesSaturationRecovery x lam (Metric.closedBall (0 : H) 1) ↔
      ∀ u ∈ Metric.sphere (0 : H) 1,
        {j : J | lam < |⟪u, x j⟫_ℝ|}.ncard ≤ Fintype.card J - Module.finrank ℝ H :=
  recovery_fullSpark_iff_sphere_ncard hx hlam0

/-- Minimax characterization of the critical saturation level of any full-spark frame `x : J → H`:
`criticalSaturationLevel x` is the greatest value over all unit vectors `u ∈ Metric.sphere 0 1`
and all `(Fintype.card J - Module.finrank ℝ H + 1)`-element subsets `S` of `J` of
`min_{j ∈ S} |⟪u, x j⟫_ℝ|`. -/
theorem isGreatest_criticalSaturationLevel_fullSpark {x : J → H} (hx : IsFullSparkFrame x) :
    IsGreatest
      {t : ℝ | ∃ u ∈ Metric.sphere (0 : H) 1, ∃ S : Finset J,
        S.card = Fintype.card J - Module.finrank ℝ H + 1 ∧
          ∃ hS : S.Nonempty, t = S.inf' hS fun j ↦ |⟪u, x j⟫_ℝ|}
      (criticalSaturationLevel x) := by
  classical
  have hdim_le : Module.finrank ℝ H ≤ Fintype.card J := hx.finrank_le_card
  have hsphere := (doesSaturationRecovery_fullSpark_iff_forall_sphere hx
    (criticalSaturationLevel_pos hx.isFrame)).mp
    (doesSaturationRecovery_criticalSaturationLevel hx.isFrame)
  set lam_c := criticalSaturationLevel x
  set L := Fintype.card J - Module.finrank ℝ H
  have hub : ∀ t ∈ {t : ℝ | ∃ u ∈ Metric.sphere (0 : H) 1, ∃ S : Finset J,
      S.card = L + 1 ∧ ∃ hS : S.Nonempty, t = S.inf' hS fun j ↦ |⟪u, x j⟫_ℝ|}, t ≤ lam_c := by
    rintro t ⟨u, hu, S, hScard, hS, rfl⟩
    by_contra hgt; push Not at hgt
    have hsub : (S : Set J) ⊆ {j : J | lam_c < |⟪u, x j⟫_ℝ|} :=
      fun j hj ↦ hgt.trans_le (Finset.inf'_le (fun k ↦ |⟪u, x k⟫_ℝ|) hj)
    have hle_ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, hScard] at hle_ncard
    have hu_le := hsphere u hu; omega
  refine ⟨?_, hub⟩
  obtain ⟨u₀, hu₀_norm, hnot_frame⟩ :=
    exists_norm_eq_one_not_isFrame_strictUnsatSet_criticalSaturationLevel hx.isFrame
  have hu₀_sphere : u₀ ∈ Metric.sphere (0 : H) 1 := by simp [hu₀_norm]
  have hlt_n : (strictUnsatSet x lam_c u₀).ncard < Module.finrank ℝ H :=
    not_le.mp fun hge ↦ hnot_frame ((hx.isFrame_subtype_iff_finrank_le_ncard _).mpr hge)
  let F : Finset J := Finset.univ.filter fun j ↦ lam_c ≤ |⟪u₀, x j⟫_ℝ|
  have hF_coe : (F : Set J) = (strictUnsatSet x lam_c u₀)ᶜ := by ext j; simp [F]
  have hF_card : L + 1 ≤ F.card := by
    have hadd := Set.ncard_add_ncard_compl (strictUnsatSet x lam_c u₀)
    rw [← hF_coe, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at hadd; omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hF_card
  have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by omega)
  let t₀ : ℝ := S₀.inf' hS₀_ne fun j ↦ |⟪u₀, x j⟫_ℝ|
  have ht₀_ge : lam_c ≤ t₀ :=
    (Finset.le_inf'_iff hS₀_ne (fun j ↦ |⟪u₀, x j⟫_ℝ|)).mpr
      fun j hj ↦ (Finset.mem_filter.mp (hS₀_sub hj)).2
  exact ⟨u₀, hu₀_sphere, S₀, hS₀_card, hS₀_ne,
    le_antisymm ht₀_ge (hub t₀ ⟨u₀, hu₀_sphere, S₀, hS₀_card, hS₀_ne, rfl⟩)⟩

end MultiPackingAndSphere

/-! ### Critical saturation level of `(n + 1)`-element unit-norm frames -/

section SimplexRedundancy

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [Nontrivial H]

/-- For a full-spark frame `x : J → H` of `Module.finrank ℝ H + 1` unit vectors, the critical
saturation level equals `√((1 + FiniteFrame.maxCoherence ℝ x) / 2)`. -/
theorem criticalSaturationLevel_eq_sqrt_maxCoherence
    (hcard : Fintype.card J = Module.finrank ℝ H + 1) {x : J → H} (hx : IsFullSparkFrame x)
    (hx_unit : ∀ j, ‖x j‖ = 1) :
    criticalSaturationLevel x = √((1 + FiniteFrame.maxCoherence ℝ x) / 2) := by
  have hn_pos : 1 ≤ Module.finrank ℝ H := Module.finrank_pos
  have hJ : 1 < Fintype.card J := by omega
  let p : J → ℙ ℝ H := unitProjLine x hx_unit
  let θ : ℝ := Metric.minPairwiseDist p
  let r : ℝ := √((1 + FiniteFrame.maxCoherence ℝ x) / 2)
  have hcos_θ : Real.cos θ = FiniteFrame.maxCoherence ℝ x :=
    FiniteFrame.cos_minPairwiseDist_eq_maxCoherence hJ hx_unit
  have hcos_half : Real.cos (θ / 2) = r := by
    rw [Projectivization.Angular.cos_half_minPairwiseDist p, hcos_θ]
  have harccos_r : Real.arccos r = θ / 2 := by
    rw [← hcos_half]
    exact Real.arccos_cos (by linarith [Metric.minPairwiseDist_nonneg p])
      (by linarith [Projectivization.Angular.minPairwiseDist_le_pi_div_two p, Real.pi_pos])
  have hr_pos : 0 < r :=
    Real.sqrt_pos.mpr (by linarith [FiniteFrame.maxCoherence_nonneg ℝ x])
  have hr_le_one : r ≤ 1 := hcos_half ▸ Real.cos_le_one (θ / 2)
  have hsub : Fintype.card J - Module.finrank ℝ H = 1 := by omega
  have hle_crit : r ≤ criticalSaturationLevel x := by
    rw [criticalSaturationLevel_def]
    refine le_csInf (nonempty_doesSaturationRecovery_closedBall hx.isFrame)
      fun lam ⟨hlam_pos, hrec⟩ ↦ ?_
    by_contra hlt; push Not at hlt
    have hmp := (doesSaturationRecovery_iff_isMultiPacking hx hx_unit hlam_pos
      (hlt.trans_le hr_le_one)).mp hrec
    rw [hsub, Metric.isMultiPacking_one_iff_isBallPacking] at hmp
    have hle_half : Real.arccos lam ≤ θ / 2 :=
      (Projectivization.Angular.isBallPacking_mk_iff_le_half_minPairwiseDist hJ _ _).mp hmp
    linarith [Real.arccos_lt_arccos (by linarith) hlt hr_le_one, harccos_r]
  have hcrit_le : criticalSaturationLevel x ≤ r := by
    rcases hr_le_one.lt_or_eq with hr_lt | hr_eq
    · have hpack : Metric.IsBallPacking p (Real.arccos r) :=
        (Projectivization.Angular.isBallPacking_mk_iff_le_half_minPairwiseDist hJ _ _).mpr
          harccos_r.le
      have hmp : Metric.IsMultiPacking p (Real.arccos r) (Fintype.card J - Module.finrank ℝ H) :=
        hsub.symm ▸ Metric.isMultiPacking_one_iff_isBallPacking.mpr hpack
      exact criticalSaturationLevel_le hr_pos
        ((doesSaturationRecovery_iff_isMultiPacking hx hx_unit hr_pos hr_lt).mpr hmp)
    · exact hr_eq ▸ criticalSaturationLevel_le zero_lt_one
        (doesSaturationRecovery_closedBall_of_forall_norm_le hx.isFrame zero_le_one
          fun j ↦ (hx_unit j).le)
  exact le_antisymm hcrit_le hle_crit

/-- Welch lower bound on the critical saturation level of a full-spark unit-norm frame of
`Module.finrank ℝ H + 1` vectors:
`√((1 + (Module.finrank ℝ H : ℝ)⁻¹) / 2) ≤ criticalSaturationLevel x`. -/
theorem sqrt_one_add_inv_finrank_le_criticalSaturationLevel
    (hcard : Fintype.card J = Module.finrank ℝ H + 1) {x : J → H} (hx : IsFullSparkFrame x)
    (hx_unit : ∀ j, ‖x j‖ = 1) :
    √((1 + (Module.finrank ℝ H : ℝ)⁻¹) / 2) ≤ criticalSaturationLevel x := by
  rw [criticalSaturationLevel_eq_sqrt_maxCoherence hcard hx hx_unit]
  have hwelch := FiniteFrame.inv_finrank_le_maxCoherence Module.finrank_pos hcard hx_unit
  exact Real.sqrt_le_sqrt (by linarith)

/-- Equality characterization in the `(n + 1)`-vector critical saturation bound: for a full-spark
unit-norm frame `x : J → H` of `n + 1` vectors (`n = Module.finrank ℝ H`),
`criticalSaturationLevel x = √((1 + n⁻¹) / 2)` holds if and only if `x` is an
`((n + 1) / n)`-tight equiangular frame with constant off-diagonal coherence `n⁻¹`. -/
theorem criticalSaturationLevel_eq_sqrt_one_add_inv_finrank_iff
    (hcard : Fintype.card J = Module.finrank ℝ H + 1) {x : J → H} (hx : IsFullSparkFrame x)
    (hx_unit : ∀ j, ‖x j‖ = 1) :
    criticalSaturationLevel x = √((1 + (Module.finrank ℝ H : ℝ)⁻¹) / 2) ↔
      FiniteFrame.IsTight ℝ (((Module.finrank ℝ H : ℝ) + 1) / Module.finrank ℝ H) x ∧
        InnerProductSpace.HasConstantCoherence ℝ x (Module.finrank ℝ H : ℝ)⁻¹ := by
  rw [criticalSaturationLevel_eq_sqrt_maxCoherence hcard hx hx_unit,
    ← FiniteFrame.maxCoherence_eq_inv_finrank_iff Module.finrank_pos hcard hx_unit,
    Real.sqrt_inj (by linarith [FiniteFrame.maxCoherence_nonneg ℝ x]) (by positivity)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Existential constant-coherence form of
`criticalSaturationLevel_eq_sqrt_one_add_inv_finrank_iff`. -/
theorem criticalSaturationLevel_eq_sqrt_one_add_inv_finrank_iff_exists
    (hcard : Fintype.card J = Module.finrank ℝ H + 1) {x : J → H} (hx : IsFullSparkFrame x)
    (hx_unit : ∀ j, ‖x j‖ = 1) :
    criticalSaturationLevel x = √((1 + (Module.finrank ℝ H : ℝ)⁻¹) / 2) ↔
      ∃ a, FiniteFrame.IsTight ℝ (((Module.finrank ℝ H : ℝ) + 1) / Module.finrank ℝ H) x ∧
        InnerProductSpace.HasConstantCoherence ℝ x a := by
  rw [criticalSaturationLevel_eq_sqrt_one_add_inv_finrank_iff hcard hx hx_unit]
  refine ⟨fun h ↦ ⟨(Module.finrank ℝ H : ℝ)⁻¹, h⟩, fun ⟨a, hT, ha⟩ ↦ ?_⟩
  have hn : 1 ≤ Module.finrank ℝ H := Module.finrank_pos
  have hn_pos : (0 : ℝ) < Module.finrank ℝ H := Nat.cast_pos.mpr hn
  have hcard_r : (Fintype.card J : ℝ) = (Module.finrank ℝ H : ℝ) + 1 := by exact_mod_cast hcard
  have hwelch := (FiniteFrame.maxCoherence_eq_welch_iff_exists hn (by omega) hx_unit).mpr
    ⟨a, hcard_r ▸ hT, ha⟩
  have ha_eq : FiniteFrame.maxCoherence ℝ x = a :=
    FiniteFrame.maxCoherence_eq_of_hasConstantCoherence (by omega) ha
  have hrhs : √(((Fintype.card J : ℝ) - Module.finrank ℝ H) /
      ((Module.finrank ℝ H : ℝ) * ((Fintype.card J : ℝ) - 1))) =
        (Module.finrank ℝ H : ℝ)⁻¹ := by
    rw [show ((Fintype.card J : ℝ) - Module.finrank ℝ H) /
          ((Module.finrank ℝ H : ℝ) * ((Fintype.card J : ℝ) - 1)) =
            ((Module.finrank ℝ H : ℝ)⁻¹) ^ 2 by
        rw [hcard_r, add_sub_cancel_left, add_sub_cancel_right]; field_simp [hn_pos.ne'],
      Real.sqrt_sq (inv_nonneg.mpr hn_pos.le)]
  exact ⟨hT, (ha_eq.symm.trans (hwelch.trans hrhs)) ▸ ha⟩

end SimplexRedundancy

section SimplexRedundancyNonFullSpark

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H]

/-- If `x : J → H` is a unit-norm frame of `Module.finrank ℝ H + 1` vectors that is not full
spark, then `criticalSaturationLevel x = 1`. -/
theorem criticalSaturationLevel_eq_one_of_not_isFullSparkFrame
    (hcard : Fintype.card J = Module.finrank ℝ H + 1) {x : J → H} (hx_unit : ∀ j, ‖x j‖ = 1)
    (hx_frame : IsFrame x) (hnot : ¬ IsFullSparkFrame x) :
    criticalSaturationLevel x = 1 := by
  classical
  obtain ⟨B, hv⟩ := hx_frame.exists_isBesselFamily
  have hle_one : criticalSaturationLevel x ≤ 1 :=
    criticalSaturationLevel_le zero_lt_one
      (doesSaturationRecovery_closedBall_of_forall_norm_le hx_frame zero_le_one
        fun j ↦ (hx_unit j).le)
  have hex_dep : ∃ s : Finset J,
      s.card ≤ Module.finrank ℝ H ∧ ¬ LinearIndependent ℝ (fun j : s ↦ x j) := by
    by_contra hall; push Not at hall; exact hnot (isFullSparkFrame_iff.mpr ⟨hx_frame, hall⟩)
  obtain ⟨s, hs_le, hs_dep⟩ := hex_dep
  obtain ⟨u_ext, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ \ s) (n := Module.finrank ℝ H - s.card) (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ]; omega)
  let t : Finset J := s ∪ u_ext
  have hdisj : Disjoint s u_ext :=
    Finset.disjoint_left.mpr fun j hjs hju ↦ (Finset.mem_sdiff.mp (hu_sub hju)).2 hjs
  have ht_card : t.card = Module.finrank ℝ H := by
    rw [Finset.card_union_of_disjoint hdisj, hu_card]; omega
  have ht_dep : ¬ LinearIndependent ℝ (fun j : t ↦ x j) := by
    intro hli_t
    let inc : s → t := fun j ↦ ⟨j.1, Finset.mem_union_left u_ext j.2⟩
    exact hs_dep (hli_t.comp inc fun _ _ h ↦ Subtype.ext (congr_arg (Subtype.val : t → J) h))
  obtain ⟨k, hk_mem⟩ : (Finset.univ \ t).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ]
    omega
  have hk_not_t : k ∉ t := (Finset.mem_sdiff.mp hk_mem).2
  have ht_eq_erase : t = Finset.univ.erase k := Finset.eq_of_subset_of_card_le
    (fun j hj ↦ Finset.mem_erase.mpr ⟨fun hjk ↦ hk_not_t (hjk ▸ hj), Finset.mem_univ j⟩)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ]; omega)
  have hnot_frame_t : ¬ IsFrame (fun j : (t : Set J) ↦ x j) := fun hft ↦ by
    have hspan_t : Submodule.span ℝ (Set.range fun j : t ↦ x j) = ⊤ := by
      rw [show (Set.range fun j : t ↦ x j) = x '' (t : Set J) by ext w; simp]
      exact (isFrame_subtype_iff_span_eq_top hv).mp hft
    exact ht_dep (linearIndependent_of_top_le_span_of_card_eq_finrank hspan_t.ge
      (by simp [ht_card]))
  have hsub_unsat : strictUnsatSet x 1 (x k) ⊆ (t : Set J) := fun j hj ↦ by
    rw [ht_eq_erase]
    refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun hjk ↦ ?_, Finset.mem_univ j⟩)
    have hj_lt : |⟪x k, x j⟫_ℝ| < 1 := mem_strictUnsatSet_iff.mp hj
    rw [hjk, real_inner_self_eq_norm_sq, hx_unit k, one_pow, abs_one] at hj_lt
    exact lt_irrefl 1 hj_lt
  have hge_one : 1 ≤ criticalSaturationLevel x := by
    by_contra hlt_one; push Not at hlt_one
    exact hnot_frame_t ((isFrame_strictUnsatSet_of_gt_criticalSaturationLevel hx_frame hlt_one
      (hx_unit k).le).mono_set hv hsub_unsat)
  exact le_antisymm hle_one hge_one

end SimplexRedundancyNonFullSpark

section SimplexExamplesAndCounterexamples

/-- The regular simplex ETF `FiniteFrame.simplexETF n` (`n ≥ 1`) in `EuclideanSpace ℝ (Fin n)` has
critical saturation level `√((1 + (n : ℝ)⁻¹) / 2)`. -/
theorem criticalSaturationLevel_simplexETF (n : ℕ) [NeZero n] :
    criticalSaturationLevel (FiniteFrame.simplexETF n) = √((1 + (n : ℝ)⁻¹) / 2) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [criticalSaturationLevel_eq_sqrt_maxCoherence (by simp) (isFullSparkFrame_simplexETF n)
    (FiniteFrame.norm_simplexETF n), FiniteFrame.maxCoherence_simplexETF]

/-- Counterexample showing that equiangularity without tightness does not attain the simplex
critical saturation lower bound: `FiniteFrame.icosahedralEquiangularFrame` in
`EuclideanSpace ℝ (Fin 3)` is a full-spark unit-norm equiangular frame with constant coherence
`(√5)⁻¹`, yet `√((1 + (3 : ℝ)⁻¹) / 2) < criticalSaturationLevel icosahedralEquiangularFrame`. -/
theorem icosahedralEquiangularFrame_criticalSaturationLevel_gt :
    IsFullSparkFrame FiniteFrame.icosahedralEquiangularFrame ∧
      (∀ j, ‖FiniteFrame.icosahedralEquiangularFrame j‖ = 1) ∧
      InnerProductSpace.HasConstantCoherence ℝ
        FiniteFrame.icosahedralEquiangularFrame (√5)⁻¹ ∧
      √((1 + (3 : ℝ)⁻¹) / 2) <
        criticalSaturationLevel FiniteFrame.icosahedralEquiangularFrame := by
  refine ⟨isFullSparkFrame_icosahedralEquiangularFrame,
    FiniteFrame.norm_icosahedralEquiangularFrame,
    FiniteFrame.hasConstantCoherence_icosahedralEquiangularFrame, ?_⟩
  rw [criticalSaturationLevel_eq_sqrt_maxCoherence (by simp)
    isFullSparkFrame_icosahedralEquiangularFrame FiniteFrame.norm_icosahedralEquiangularFrame]
  have hlt := FiniteFrame.inv_three_lt_maxCoherence_icosahedralEquiangularFrame
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-- Counterexample confirming the standing frame hypothesis in the non-full-spark `(n + 1)`-vector
clause: three copies of `e₀` in `EuclideanSpace ℝ (Fin 2)` form a non-full-spark family of unit
vectors that fails `lam`-saturation recovery on the unit ball for every `lam > 0`. -/
theorem not_doesSaturationRecovery_const_single :
    let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
    (∀ j, ‖x j‖ = 1) ∧ ¬ IsFullSparkFrame x ∧
      ∀ lam > 0,
        ¬ DoesSaturationRecovery x lam
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro x
  refine ⟨fun _ ↦ by simp [x], fun hx ↦ ?_, fun lam hlam hrec ↦ ?_⟩
  · let s : Finset (Fin 3) := {0, 1}
    have hinj := (hx.linearIndependent s (by simp [s])).injective
    have heq : (⟨(0 : Fin 3), by decide⟩ : s) = ⟨(1 : Fin 3), by decide⟩ := hinj rfl
    exact absurd (congr_arg Subtype.val heq) (by decide)
  · let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hcoord (j : Fin 3) : saturate lam ⟪(0 : EuclideanSpace ℝ (Fin 2)), x j⟫_ℝ =
        saturate lam ⟪v, x j⟫_ℝ := by
      simp [v, x, EuclideanSpace.inner_single_left]
    have hv0 : (0 : EuclideanSpace ℝ (Fin 2)) = v :=
      (doesSaturationRecovery_iff_forall_finite hlam.le).mp hrec (by simp) (by simp [v]) hcoord
    have h01 : (0 : ℝ) = 1 := by
      simpa [v] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hv0
    norm_num at h01

end SimplexExamplesAndCounterexamples

/-! ### Subfamily minimum coherence and general full-spark critical saturation bounds -/

section SubfamilyCoherenceBounds

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The `(L + 1)`-subfamily minimum pairwise coherence `α` of `x : J → H`, where
`L = Fintype.card J - Module.finrank ℝ H`: when `1 ≤ L` and `L + 1 ≤ Fintype.card J`, the maximum
over all `(L + 1)`-element subsets `S` of `J` of `min_{i ≠ j ∈ S} |⟪x i, x j⟫_ℝ|`, and `0`
otherwise. -/
noncomputable def subfamilyMinCoherence (x : J → H) : ℝ :=
  let L : ℕ := Fintype.card J - Module.finrank ℝ H
  let P : Finset (Finset J) := (Finset.univ : Finset J).powersetCard (L + 1)
  if h : 1 ≤ L ∧ P.Nonempty then
    P.sup' h.2 fun S ↦
      if hS : S.offDiag.Nonempty then
        S.offDiag.inf' hS fun p ↦ |⟪x p.1, x p.2⟫_ℝ|
      else 0
  else 0

/-- Definitional unfolding of `subfamilyMinCoherence`. -/
theorem subfamilyMinCoherence_def (x : J → H) :
    subfamilyMinCoherence x =
      let L : ℕ := Fintype.card J - Module.finrank ℝ H
      let P : Finset (Finset J) := (Finset.univ : Finset J).powersetCard (L + 1)
      if h : 1 ≤ L ∧ P.Nonempty then
        P.sup' h.2 fun S ↦
          if hS : S.offDiag.Nonempty then
            S.offDiag.inf' hS fun p ↦ |⟪x p.1, x p.2⟫_ℝ|
          else 0
      else 0 := by rfl

variable [FiniteDimensional ℝ H] [Nontrivial H]

/-- When `Module.finrank ℝ H < Fintype.card J`, `subfamilyMinCoherence x` is the greatest value
over all `(Fintype.card J - Module.finrank ℝ H + 1)`-element subsets `S` of `J` of the minimum
off-diagonal coherence `min_{i ≠ j ∈ S} |⟪x i, x j⟫_ℝ|`. -/
theorem isGreatest_subfamilyMinCoherence (hcard : Module.finrank ℝ H < Fintype.card J)
    (x : J → H) :
    IsGreatest
      {t : ℝ | ∃ S : Finset J, S.card = Fintype.card J - Module.finrank ℝ H + 1 ∧
        IsLeast {c : ℝ | ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ c = |⟪x i, x j⟫_ℝ|} t}
      (subfamilyMinCoherence x) := by
  have hn_pos : 1 ≤ Module.finrank ℝ H := Module.finrank_pos
  set L : ℕ := Fintype.card J - Module.finrank ℝ H
  let P : Finset (Finset J) := (Finset.univ : Finset J).powersetCard (L + 1)
  have hL1 : 1 ≤ L := by omega
  have hP_ne : P.Nonempty := by rw [Finset.powersetCard_nonempty, Finset.card_univ]; omega
  let f : Finset J → ℝ := fun S ↦
    if hS : S.offDiag.Nonempty then S.offDiag.inf' hS fun p ↦ |⟪x p.1, x p.2⟫_ℝ| else 0
  have hval : subfamilyMinCoherence x = P.sup' hP_ne f := by
    rw [subfamilyMinCoherence_def]
    dsimp only
    split_ifs with h
    · rfl
    · exact absurd ⟨hL1, hP_ne⟩ h
  have hf_isLeast (S : Finset J) (hScard : S.card = L + 1) :
      IsLeast {c : ℝ | ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ c = |⟪x i, x j⟫_ℝ|} (f S) := by
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have hS_off : S.offDiag.Nonempty := ⟨(a₀, b₀), Finset.mem_offDiag.mpr ⟨ha₀, hb₀, hab₀⟩⟩
    have hfS : f S = S.offDiag.inf' hS_off fun p ↦ |⟪x p.1, x p.2⟫_ℝ| := by
      dsimp only [f]; split_ifs; rfl
    rw [hfS]
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hS_off fun p ↦ |⟪x p.1, x p.2⟫_ℝ|
    obtain ⟨hp₀1, hp₀2, hp₀_ne⟩ := Finset.mem_offDiag.mp hp₀
    refine ⟨⟨p₀.1, hp₀1, p₀.2, hp₀2, hp₀_ne, hp₀_eq⟩, ?_⟩
    rintro c ⟨i, hi, j, hj, hij, rfl⟩
    exact Finset.inf'_le (fun p ↦ |⟪x p.1, x p.2⟫_ℝ|)
      (show (i, j) ∈ S.offDiag from Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩)
  rw [hval]
  refine ⟨?_, ?_⟩
  · obtain ⟨S₀, hS₀P, hS₀_eq⟩ := Finset.exists_mem_eq_sup' hP_ne f
    have hS₀_card : S₀.card = L + 1 := (Finset.mem_powersetCard.mp hS₀P).2
    exact ⟨S₀, hS₀_card, hS₀_eq ▸ hf_isLeast S₀ hS₀_card⟩
  · rintro t ⟨S, hScard, ht_least⟩
    have hSP : S ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
    exact (ht_least.unique (hf_isLeast S hScard)) ▸ Finset.le_sup' f hSP

omit [FiniteDimensional ℝ H] [Nontrivial H] in
private lemma two_mul_sq_sub_one_le_abs_inner {u a b : H} (hu : ‖u‖ = 1) (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) {lam : ℝ} (hlam : 0 ≤ lam) (hua : lam ≤ |⟪u, a⟫_ℝ|)
    (hub : lam ≤ |⟪u, b⟫_ℝ|) :
    2 * lam ^ 2 - 1 ≤ |⟪a, b⟫_ℝ| := by
  let sa : ℝ := if 0 ≤ ⟪u, a⟫_ℝ then 1 else -1
  let sb : ℝ := if 0 ≤ ⟪u, b⟫_ℝ then 1 else -1
  have hsa_abs : |sa| = 1 := by dsimp only [sa]; split_ifs <;> norm_num
  have hsb_abs : |sb| = 1 := by dsimp only [sb]; split_ifs <;> norm_num
  let va : H := sa • a
  let vb : H := sb • b
  have hva_norm : ‖va‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hsa_abs, ha, mul_one]
  have hvb_norm : ‖vb‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hsb_abs, hb, mul_one]
  let ca : ℝ := ⟪u, va⟫_ℝ
  let cb : ℝ := ⟪u, vb⟫_ℝ
  have hca : ca = |⟪u, a⟫_ℝ| := by
    change ⟪u, sa • a⟫_ℝ = |⟪u, a⟫_ℝ|; rw [inner_smul_right]; dsimp only [sa]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hcb : cb = |⟪u, b⟫_ℝ| := by
    change ⟪u, sb • b⟫_ℝ = |⟪u, b⟫_ℝ|; rw [inner_smul_right]; dsimp only [sb]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have hab_abs : |⟪va, vb⟫_ℝ| = |⟪a, b⟫_ℝ| := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, abs_mul, abs_mul, hsa_abs,
      hsb_abs, one_mul, one_mul]
  let wa : H := va - ca • u
  let wb : H := vb - cb • u
  have hu_self : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hva_self : ⟪va, va⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hva_norm, one_pow]
  have hvb_self : ⟪vb, vb⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hvb_norm, one_pow]
  have hvau : ⟪va, u⟫_ℝ = ca := real_inner_comm u va
  have hvbu : ⟪vb, u⟫_ℝ = cb := real_inner_comm u vb
  have hwa_sq : ‖wa‖ ^ 2 = 1 - ca ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [wa, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hva_self, hvau, hu_self]
    change 1 - ca * ca - ca * (ca - ca * 1) = 1 - ca ^ 2
    ring
  have hwb_sq : ‖wb‖ ^ 2 = 1 - cb ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [wb, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, hvb_self, hvbu, hu_self]
    change 1 - cb * cb - cb * (cb - cb * 1) = 1 - cb ^ 2
    ring
  have hdecomp : ⟪va, vb⟫_ℝ = ca * cb + ⟪wa, wb⟫_ℝ := by
    have hwab : ⟪wa, wb⟫_ℝ = ⟪va, vb⟫_ℝ - ca * cb := by
      simp only [wa, wb, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hvau, hu_self]
      change ⟪va, vb⟫_ℝ - ca * cb - cb * (ca - ca * 1) = ⟪va, vb⟫_ℝ - ca * cb
      ring
    linarith
  have hcs : -⟪wa, wb⟫_ℝ ≤ ‖wa‖ * ‖wb‖ := (neg_le_abs _).trans (abs_real_inner_le_norm wa wb)
  have hamgm : 2 * (‖wa‖ * ‖wb‖) ≤ ‖wa‖ ^ 2 + ‖wb‖ ^ 2 := by nlinarith [sq_nonneg (‖wa‖ - ‖wb‖)]
  rw [← hab_abs]
  nlinarith [le_abs_self ⟪va, vb⟫_ℝ, hca ▸ hua, hcb ▸ hub]

/-- Two-sided critical saturation bounds for any redundant full-spark unit-norm frame `x : J → H`
(`Module.finrank ℝ H < Fintype.card J`):
`subfamilyMinCoherence x ≤ criticalSaturationLevel x` and
`criticalSaturationLevel x ≤ √((1 + subfamilyMinCoherence x) / 2)`. -/
theorem subfamilyMinCoherence_le_and_criticalSaturationLevel_le_sqrt
    (hcard : Module.finrank ℝ H < Fintype.card J) {x : J → H} (hx : IsFullSparkFrame x)
    (hx_unit : ∀ j, ‖x j‖ = 1) :
    subfamilyMinCoherence x ≤ criticalSaturationLevel x ∧
      criticalSaturationLevel x ≤ √((1 + subfamilyMinCoherence x) / 2) := by
  classical
  have hn_pos : 1 ≤ Module.finrank ℝ H := Module.finrank_pos
  have hgreat_α := isGreatest_subfamilyMinCoherence hcard x
  set α := subfamilyMinCoherence x
  set lam_c := criticalSaturationLevel x
  set L := Fintype.card J - Module.finrank ℝ H
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hScard, hα_least⟩ := hgreat_α.1
    obtain ⟨i₀, hi₀, j₀, hj₀, _, hα_eq⟩ := hα_least.1
    have hα_le_one : α ≤ 1 := by
      rw [show α = |⟪x i₀, x j₀⟫_ℝ| from hα_eq]
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hx_unit i₀, hx_unit j₀, mul_one])
    have hsub_compl : strictUnsatSet x α (x i₀) ⊆ (S : Set J)ᶜ := by
      intro j hj_unsat hjS
      have hj_lt : |⟪x i₀, x j⟫_ℝ| < α := mem_strictUnsatSet_iff.mp hj_unsat
      rcases eq_or_ne j i₀ with rfl | hjne
      · rw [real_inner_self_eq_norm_sq, hx_unit j, one_pow, abs_one] at hj_lt; linarith
      · linarith [hα_least.2 ⟨i₀, hi₀, j, hjS, hjne.symm, rfl⟩]
    have hncard_lt : (strictUnsatSet x α (x i₀)).ncard < Module.finrank ℝ H := by
      have hle_c := Set.ncard_le_ncard hsub_compl (Set.toFinite _)
      have hadd := Set.ncard_add_ncard_compl (S : Set J)
      rw [Set.ncard_coe_finset, hScard, Nat.card_eq_fintype_card] at hadd; omega
    by_contra hlt; push Not at hlt
    exact hncard_lt.not_ge ((hx.isFrame_subtype_iff_finrank_le_ncard _).mp
      (isFrame_strictUnsatSet_of_gt_criticalSaturationLevel hx.isFrame hlt (hx_unit i₀).le))
  · obtain ⟨u, hu_sphere, S, hScard, hS_ne, hlam_eq⟩ :=
      (isGreatest_criticalSaturationLevel_fullSpark hx).1
    rw [Metric.mem_sphere, dist_zero_right] at hu_sphere
    have hlam_ge (j : J) (hj : j ∈ S) : lam_c ≤ |⟪u, x j⟫_ℝ| := by
      rw [show lam_c = S.inf' hS_ne fun k ↦ |⟪u, x k⟫_ℝ| from hlam_eq]
      exact Finset.inf'_le (fun k ↦ |⟪u, x k⟫_ℝ|) hj
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
    have hS_off : S.offDiag.Nonempty := ⟨(a₀, b₀), Finset.mem_offDiag.mpr ⟨ha₀, hb₀, hab₀⟩⟩
    let t_S : ℝ := S.offDiag.inf' hS_off fun p ↦ |⟪x p.1, x p.2⟫_ℝ|
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := Finset.exists_mem_eq_inf' hS_off fun p ↦ |⟪x p.1, x p.2⟫_ℝ|
    obtain ⟨hp₀1, hp₀2, hp₀_ne⟩ := Finset.mem_offDiag.mp hp₀
    have ht_least : IsLeast {c : ℝ | ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ c = |⟪x i, x j⟫_ℝ|} t_S :=
      ⟨⟨p₀.1, hp₀1, p₀.2, hp₀2, hp₀_ne, hp₀_eq⟩, fun c ⟨i, hi, j, hj, hij, hc⟩ ↦
        hc ▸ Finset.inf'_le (fun p ↦ |⟪x p.1, x p.2⟫_ℝ|)
          (show (i, j) ∈ S.offDiag from Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩)⟩
    have ht_le_α : t_S ≤ α := hgreat_α.2 ⟨S, hScard, ht_least⟩
    have hlamc_nn : 0 ≤ lam_c := criticalSaturationLevel_nonneg x
    have htwo_le : 2 * lam_c ^ 2 - 1 ≤ t_S :=
      (two_mul_sq_sub_one_le_abs_inner hu_sphere (hx_unit p₀.1) (hx_unit p₀.2) hlamc_nn
        (hlam_ge p₀.1 hp₀1) (hlam_ge p₀.2 hp₀2)).trans_eq hp₀_eq.symm
    rw [← Real.sqrt_sq hlamc_nn]
    exact Real.sqrt_le_sqrt (by linarith)

end SubfamilyCoherenceBounds

end Papers.arxiv_2402_03237
