module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01773.MorseAndBounds

import PaperLib.Optimization.Conic.PolyhedralDecomposition
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.LocallyConnected
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Average Number of Concurrent Normals and Chambers

Formalization of the general polytope results of Section 6 (`\label{SecAverage}`, lines 882–910)
of Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and Euclidean distance
degree* (`arXiv:2406.01773v2`), under standard Lean axioms:

- **Average normal count and active-region sum** (lines 892–893): `averageNormalCount`,
  `integrableOn_normalCount`, `averageNormalCount_eq_sum_volume_activeRegion_div`.
- **Repaired upper bound (lines 901–903) and erratum counterexample**:
  `averageNormalCount_le_maxNormalCount`, `averageNormalCount_le_numProperFaces`, and
  `prop_averageNormalCount_upper_counterexample` on `[0, 3]^3 ⊂ ℝ³`.
- **Chamber decomposition (lines 894–895, 907–909)**: `chambers`, `finite_chambers`,
  `chamberNormalCount`, `normalCount_eq_chamberNormalCount`, `averageNormalCount_eq_sum_chambers`.

## Formalization Notes

- **Line 901–903**: `ConcNormals.tex` writes
  $\mathcal{EN}(P) \le \frac{1}{\mathrm{Vol}(P)}(\text{Total number of faces})$, dividing twice by
  $\mathrm{Vol}(P)$. For $[0, 3]^3 \subset \mathbb{R}^3$, $\mathrm{Vol}(P) = 27$, there are $26$
  proper faces, and $\mathcal{EN}(P) = 26 > 26/27$ (`prop_averageNormalCount_upper_counterexample`).
-/

public section

open Set Filter Topology Real InnerProductGeometry MeasureTheory
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

section AverageNormalCountGeneral

variable {n : ℕ}

/-- The **average number of normals** (`\mathcal{EN}(P)`, `ConcNormals.tex`, line 892) of a set
`P ⊂ ℝ^n`: `(volume P).toReal⁻¹ * ∫ y in P, (normalCount P y : ℝ)`. -/
noncomputable def averageNormalCount (P : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (volume P).toReal⁻¹ * ∫ y in P, (normalCount P y : ℝ)

/-- Definitional unfolding of `averageNormalCount`. -/
theorem averageNormalCount_def (P : Set (EuclideanSpace ℝ (Fin n))) :
    averageNormalCount P = (volume P).toReal⁻¹ * ∫ y in P, (normalCount P y : ℝ) := by rfl

/-- The interior of a compact convex set in `ℝ^n` has the same Lebesgue volume as the set. -/
theorem volume_interior_eq_of_isCompact_convex
    {P : Set (EuclideanSpace ℝ (Fin n))} (hPc : IsCompact P) (hPx : Convex ℝ P) :
    volume (interior P) = volume P := by
  have hnull : volume (P \ interior P) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left subset_closure) (hPx.addHaar_frontier volume)
  have hdisj : AEDisjoint volume (interior P) (P \ interior P) := by
    change volume (interior P ∩ (P \ interior P)) = 0; simp
  have hnm : NullMeasurableSet (P \ interior P) volume :=
    (hPc.measurableSet.diff isOpen_interior.measurableSet).nullMeasurableSet
  have hPeq : interior P ∪ (P \ interior P) = P := Set.union_sdiff_cancel interior_subset
  nth_rw 2 [← hPeq]
  rw [measure_union₀ hnm hdisj, hnull, add_zero]

/-- Any affine hyperplane defined by a nonzero linear functional has Lebesgue measure zero. -/
theorem hyperplane_null_of_linearMap_ne_zero {f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}
    (hf : f ≠ 0) (c : ℝ) : volume {x : EuclideanSpace ℝ (Fin n) | f x = c} = 0 := by
  by_cases hne : {x : EuclideanSpace ℝ (Fin n) | f x = c}.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) := AffineSubspace.mk' x₀ (LinearMap.ker f)
    have hA_eq : (A : Set (EuclideanSpace ℝ (Fin n))) = {x | f x = c} := by
      ext x; rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub,
        map_sub, show f x₀ = c from hx₀, sub_eq_zero, mem_ofPred_eq]
    have hA_top : A ≠ ⊤ := fun htop ↦ hf <| LinearMap.ext fun v ↦ by
      rw [LinearMap.zero_apply, ← LinearMap.mem_ker,
        ← AffineSubspace.direction_mk' x₀ (LinearMap.ker f)]
      change v ∈ A.direction; rw [htop, AffineSubspace.direction_top]; trivial
    rw [← hA_eq]; exact Measure.addHaar_affineSubspace volume A hA_top
  · rw [not_nonempty_iff_eq_empty] at hne; rw [hne, measure_empty]

private lemma measurableSet_activeRegion' {P F : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex.IsPolytope P) (hF : Convex.IsFace P F) : MeasurableSet (activeRegion P F) := by
  rw [activeRegion_eq_activeRegionHull_inter_interior]
  exact (isClosed_activeRegionHull P (hF.isCompact hP.isCompact)).measurableSet.inter
    isOpen_interior.measurableSet

/-- Almost every point of a convex polytope `P` (under `volume.restrict P`) is generic interior. -/
theorem ae_mem_interior_sdiff_bifurcationSet_restrict
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    ∀ᵐ x ∂(volume.restrict P), x ∈ interior P \ bifurcationSet P := by
  rw [ae_iff, Measure.restrict_apply' hP.isCompact.measurableSet]
  refine measure_mono_null (fun x ⟨hx, hxP⟩ ↦ ?_)
    (measure_union_null (hP.convex.addHaar_frontier volume) (measure_bifurcationSet_eq_zero hP))
  by_cases hxint : x ∈ interior P
  · exact Or.inr (by by_contra hnb; exact hx ⟨hxint, hnb⟩)
  · exact Or.inl ⟨subset_closure hxP, hxint⟩

private lemma ae_eq_sum_indicator_restrict
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    (fun x ↦ (normalCount P x : ℝ)) =ᵐ[volume.restrict P]
      fun x ↦ ∑ F ∈ (finite_properFaces hP).toFinset,
        (activeRegion P F).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  filter_upwards [ae_mem_interior_sdiff_bifurcationSet_restrict hP] with x hx
  rw [normalCount_eq_ncard_active_properFaces hP hx]
  have hset : {F ∈ properFaces P | x ∈ activeRegion P F} =
      (((finite_properFaces hP).toFinset.filter (fun F ↦ x ∈ activeRegion P F) :
        Finset (Set (EuclideanSpace ℝ (Fin n)))) :
        Set (Set (EuclideanSpace ℝ (Fin n)))) := by
    ext F; simp [(finite_properFaces hP).mem_toFinset]
  rw [hset, Set.ncard_coe_finset]; simp only [Set.indicator_apply, Finset.sum_boole]

/-- For every convex polytope `P ⊂ ℝ^n`, `y ↦ (normalCount P y : ℝ)` is integrable on `P`. -/
theorem integrableOn_normalCount {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    IntegrableOn (fun y ↦ (normalCount P y : ℝ)) P volume :=
  IntegrableOn.congr_fun_ae
    (integrable_finsetSum (finite_properFaces hP).toFinset fun _ hF ↦
      (integrableOn_const (C := (1 : ℝ)) hP.isCompact.measure_lt_top.ne (by simp)).indicator
        (measurableSet_activeRegion' hP
          (mem_properFaces_iff.mp ((finite_properFaces hP).mem_toFinset.mp hF)).1))
    (ae_eq_sum_indicator_restrict hP).symm

/-- **Active-region volume sum formula**: for every convex polytope `P ⊂ ℝ^n`,
`averageNormalCount P` equals `(volume P).toReal⁻¹` times the sum of
`(volume (activeRegion P F)).toReal` over all proper faces `F ∈ properFaces P`. -/
theorem averageNormalCount_eq_sum_volume_activeRegion_div
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    averageNormalCount P = (volume P).toReal⁻¹ *
      ∑ F ∈ (finite_properFaces hP).toFinset, (volume (activeRegion P F)).toReal := by
  rw [averageNormalCount_def]; congr 1
  rw [integral_congr_ae (ae_eq_sum_indicator_restrict hP),
    integral_finsetSum (finite_properFaces hP).toFinset fun _ hF ↦
      (integrableOn_const (C := (1 : ℝ)) hP.isCompact.measure_lt_top.ne (by simp)).indicator
        (measurableSet_activeRegion' hP
          (mem_properFaces_iff.mp ((finite_properFaces hP).mem_toFinset.mp hF)).1)]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hFface := (mem_properFaces_iff.mp ((finite_properFaces hP).mem_toFinset.mp hF)).1
  have hinter : P ∩ activeRegion P F = activeRegion P F :=
    inter_eq_right.mpr fun _ hy ↦ interior_subset (mem_activeRegion_iff.mp hy).1
  rw [setIntegral_indicator (measurableSet_activeRegion' hP hFface),
    setIntegral_one_eq_measureReal, Measure.real_def, hinter]

private lemma averageNormalCount_eq_zero_of_interior_empty
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) (hemp : interior P = ∅) :
    averageNormalCount P = 0 := by
  have hvol0 : volume P = 0 :=
    measure_mono_null (fun x hxP ↦ show x ∈ frontier P from ⟨subset_closure hxP, by simp [hemp]⟩)
      (hP.convex.addHaar_frontier volume)
  rw [averageNormalCount_def, hvol0, ENNReal.toReal_zero, inv_zero, zero_mul]

/-- **Repaired upper bound (1) (`ConcNormals.tex`, lines 901–903)**:
for every convex polytope `P ⊂ ℝ^n`, `averageNormalCount P ≤ maxNormalCount P`. -/
theorem averageNormalCount_le_maxNormalCount
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    averageNormalCount P ≤ (maxNormalCount P : ℝ) := by
  by_cases hPint : (interior P).Nonempty
  · have hvol_pos : 0 < (volume P).toReal := ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hPint).trans_le (measure_mono interior_subset)).ne'
      hP.isCompact.measure_lt_top.ne
    have hae : ∀ᵐ y ∂(volume.restrict P), (normalCount P y : ℝ) ≤ (maxNormalCount P : ℝ) := by
      filter_upwards [ae_mem_interior_sdiff_bifurcationSet_restrict hP] with y hy
      exact Nat.cast_le.mpr (le_maxNormalCount hP hy.1)
    have hint_le := setIntegral_mono_ae_restrict (integrableOn_normalCount hP)
      (integrableOn_const (C := (maxNormalCount P : ℝ)) hP.isCompact.measure_lt_top.ne (by simp))
      hae
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hint_le; rw [averageNormalCount_def]
    calc (volume P).toReal⁻¹ * ∫ y in P, (normalCount P y : ℝ)
        ≤ (volume P).toReal⁻¹ * ((volume P).toReal * (maxNormalCount P : ℝ)) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = (maxNormalCount P : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul]
  · rw [averageNormalCount_eq_zero_of_interior_empty hP (not_nonempty_iff_eq_empty.mp hPint)]
    exact Nat.cast_nonneg _

/-- **Repaired upper bound (2) (`ConcNormals.tex`, lines 901–903)**:
for every convex polytope `P ⊂ ℝ^n`, `averageNormalCount P ≤ (properFaces P).ncard`. -/
theorem averageNormalCount_le_numProperFaces
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    averageNormalCount P ≤ ((properFaces P).ncard : ℝ) := by
  by_cases hPint : (interior P).Nonempty
  · exact (averageNormalCount_le_maxNormalCount hP).trans
      (Nat.cast_le.mpr (maxNormalCount_le_numProperFaces hP hPint))
  · rw [averageNormalCount_eq_zero_of_interior_empty hP (not_nonempty_iff_eq_empty.mp hPint)]
    exact Nat.cast_nonneg _

section CubeCounterexample

private lemma inner3 (a b : EuclideanSpace ℝ (Fin 3)) : ⟪a, b⟫ = ∑ i : Fin 3, a i * b i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private def cube3Box : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 3}

private def cube3Face (σ : Fin 3 → Option Bool) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ cube3Box | ∀ i b, σ i = some b → x i = if b then 3 else 0}

private noncomputable def cube3Witness (σ : Fin 3 → Option Bool) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ match σ i with | none => 1 | some false => 0 | some true => 3

private lemma cube3Witness_mem (σ : Fin 3 → Option Bool) : cube3Witness σ ∈ cube3Face σ := by
  refine ⟨fun i ↦ ?_, fun i b hb ↦ ?_⟩
  · cases h : σ i with
    | none => simp [cube3Witness, h]
    | some c => cases c <;> simp [cube3Witness, h]
  · cases b <;> simp [cube3Witness, hb]

private lemma isPolytope_cube3Box : Convex.IsPolytope cube3Box := by
  have heq : cube3Box = Convex.zonotope Finset.univ
      (fun i : Fin 3 ↦ WithLp.toLp 2 (Pi.single i (3 : ℝ))) := by
    ext x; simp only [cube3Box, mem_ofPred_eq, Convex.mem_zonotope_iff, Set.mem_Icc]
    refine ⟨fun hx ↦ ⟨fun i ↦ x i / 3, fun i _ ↦ ⟨div_nonneg (hx i).1 (by norm_num),
        div_le_one_of_le₀ (hx i).2 (by norm_num)⟩, by
        ext k; rw [Fin.sum_univ_three]; fin_cases k <;> simp⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩ i; rw [Fin.sum_univ_three]
    have h0 := ht 0 (Finset.mem_univ 0); have h1 := ht 1 (Finset.mem_univ 1)
    have h2 := ht 2 (Finset.mem_univ 2)
    fin_cases i <;> simp <;> constructor <;> nlinarith
  rw [heq]; exact Convex.isPolytope_zonotope Finset.univ _

private lemma interior_cube3Box_eq :
    interior cube3Box = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Ioo (0 : ℝ) 3} := by
  let e := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hpre : cube3Box = e ⁻¹' ((Set.univ : Set (Fin 3)).pi fun _ ↦ Set.Icc (0 : ℝ) 3) := by
    ext x; simp [cube3Box, e, Pi.le_def, forall_and]
  rw [hpre, ← Homeomorph.preimage_interior, interior_pi_set Set.finite_univ]
  ext x; simp [e, interior_Icc]

private lemma volume_cube3Box_toReal : (volume cube3Box).toReal = 27 := by
  have hpre : cube3Box = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.Icc 0 (fun _ ↦ 3) := by
    ext x; simp [cube3Box, Pi.le_def, Set.mem_Icc, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi_toReal (fun _ ↦ by norm_num : (0 : Fin 3 → ℝ) ≤ fun _ ↦ 3)]
  simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_fin]; norm_num

private lemma cube3_supportFaceSet_eq (u : EuclideanSpace ℝ (Fin 3)) :
    Convex.supportFaceSet cube3Box u =
      cube3Face fun i ↦ if 0 < u i then some true else if u i < 0 then some false else none := by
  ext x; rw [Convex.mem_supportFaceSet_iff]; constructor
  · rintro ⟨hx, hmax⟩; refine ⟨hx, fun i b hb ↦ ?_⟩
    let c : ℝ := if b then 3 else 0
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦ if j = i then c else x j
    have hy : y ∈ cube3Box := fun j ↦ by
      by_cases hj : j = i; · subst hj; cases b <;> simp [y, c]
      · simpa [y, hj] using hx j
    have hdiff : 0 ≤ ∑ j : Fin 3, (x j - y j) * u j := by
      simpa [inner3, sub_mul, Finset.sum_sub_distrib] using sub_nonneg.mpr (hmax y hy)
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [y, hji]) (by simp)] at hdiff
    simp only [y, ↓reduceIte] at hdiff; have hxi := Set.mem_Icc.mp (hx i)
    cases b <;> simp only [c, ↓reduceIte, Bool.false_eq_true] at hb hdiff ⊢ <;>
      split_ifs at hb with h1 h2 <;> simp at hb <;> nlinarith
  · rintro ⟨hx, hσ⟩; refine ⟨hx, fun y hy ↦ ?_⟩; rw [inner3, inner3]
    refine Finset.sum_le_sum fun i _ ↦ ?_; have hyi := Set.mem_Icc.mp (hy i)
    by_cases hpos : 0 < u i
    · have h3 := hσ i true (by simp [hpos]); simp only [↓reduceIte] at h3; rw [h3]; nlinarith
    · by_cases hneg : u i < 0
      · have h0 := hσ i false (by simp [hpos, hneg])
        simp only [Bool.false_eq_true, ↓reduceIte] at h0; rw [h0]; nlinarith
      · simp [le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)]

private lemma cube3Face_eq_supportFaceSet (σ : Fin 3 → Option Bool) :
    cube3Face σ = Convex.supportFaceSet cube3Box
      (WithLp.toLp 2 fun i ↦ match σ i with | none => 0 | some false => -1 | some true => 1) := by
  rw [cube3_supportFaceSet_eq]; congr 1; ext i
  cases h : σ i with | none => simp [h] | some b => cases b <;> simp [h]; norm_num

private lemma cube3Face_inj : Function.Injective cube3Face := by
  intro σ₁ σ₂ heq; ext i
  have h1 := (heq ▸ cube3Witness_mem σ₁).2 i; have h2 := (heq.symm ▸ cube3Witness_mem σ₂).2 i
  rcases hσ₁ : σ₁ i with _ | b₁ <;> rcases hσ₂ : σ₂ i with _ | b₂
  · rfl
  · have hb := h1 b₂ hσ₂; cases b₂ <;> simp [cube3Witness, hσ₁] at hb
  · have hb := h2 b₁ hσ₁; cases b₁ <;> simp [cube3Witness, hσ₂] at hb
  · have hb := h1 b₂ hσ₂; cases b₁ <;> cases b₂ <;> simp [cube3Witness, hσ₁] at hb <;> rfl

private lemma cube3Face_eq_box_iff (σ : Fin 3 → Option Bool) :
    cube3Face σ = cube3Box ↔ σ = fun _ ↦ none :=
  ⟨fun heq ↦ cube3Face_inj (heq.trans (by ext x; simp [cube3Face])),
    fun h ↦ by subst h; ext x; simp [cube3Face]⟩

private lemma properFaces_cube3Box_eq :
    properFaces cube3Box = cube3Face '' {σ : Fin 3 → Option Bool | σ ≠ fun _ ↦ none} := by
  ext F; simp only [mem_properFaces_iff, mem_image, mem_ofPred_eq]; constructor
  · rintro ⟨hFace, hFne, hFneP⟩
    obtain ⟨u, rfl⟩ := (Convex.isFace_iff_exists_supportFaceSet hFne).mp hFace
    exact ⟨_, fun hσ ↦ hFneP (by rwa [cube3_supportFaceSet_eq u, cube3Face_eq_box_iff]),
      (cube3_supportFaceSet_eq u).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨cube3Face_eq_supportFaceSet σ ▸ Convex.isFace_supportFaceSet cube3Box _,
      ⟨cube3Witness σ, cube3Witness_mem σ⟩, (cube3Face_eq_box_iff σ).not.mpr hσ⟩

private lemma ncard_properFaces_cube3Box : (properFaces cube3Box).ncard = 26 := by
  classical
  rw [properFaces_cube3Box_eq, Set.ncard_image_of_injective _ cube3Face_inj]
  have hset : {σ : Fin 3 → Option Bool | σ ≠ fun _ ↦ none} =
      ((Finset.univ.erase (fun _ : Fin 3 ↦ (none : Option Bool)) :
        Finset (Fin 3 → Option Bool)) : Set (Fin 3 → Option Bool)) := by ext σ; simp
  rw [hset, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_bool, Fintype.card_fin]
  norm_num

private lemma activeRegion_cube3Face (σ : Fin 3 → Option Bool) :
    activeRegion cube3Box (cube3Face σ) = interior cube3Box := by
  refine Subset.antisymm (fun _ hy ↦ (mem_activeRegion_iff.mp hy).1) fun y hy ↦ ?_
  have hy_oo : ∀ i : Fin 3, y i ∈ Set.Ioo (0 : ℝ) 3 := fun i ↦ (interior_cube3Box_eq ▸ hy) i
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦
    match σ i with | none => y i | some false => 0 | some true => 3
  have hz : z ∈ cube3Face σ := ⟨fun i ↦ by cases h : σ i with
    | none => simp [z, h, (hy_oo i).1.le, (hy_oo i).2.le]
    | some c => cases c <;> simp [z, h], fun i b hb ↦ by cases b <;> simp [z, hb]⟩
  have hFace : Convex.IsFace cube3Box (cube3Face σ) :=
    cube3Face_eq_supportFaceSet σ ▸ Convex.isFace_supportFaceSet cube3Box _
  refine mem_activeRegion_iff.mpr ⟨hy, z, hz, (mem_innerNormalCone_iff hFace.subset).mpr ?_⟩
  intro x hx p hp; rw [inner3]; refine Finset.sum_nonneg fun i _ ↦ ?_
  have hpi := Set.mem_Icc.mp (hp i); have hyi := Set.mem_Ioo.mp (hy_oo i)
  cases h : σ i with
  | none => simp [z, h]
  | some b =>
    have hxb := hx.2 i b h
    cases b <;> simp only [PiLp.sub_apply, z, h, hxb, ↓reduceIte, Bool.false_eq_true, sub_zero]
    · exact mul_nonneg hpi.1 hyi.1.le
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hpi.2) (sub_nonpos.mpr hyi.2.le)

/-- **Erratum L901–903 counterexample (`ConcNormals.tex`, lines 901–903)**:
on `P = [0, 3]^3 ⊂ ℝ³`, `(volume P).toReal = 27`, `(properFaces P).ncard = 26`, and
`averageNormalCount P = 26`, refuting `averageNormalCount P ≤ (volume P).toReal⁻¹ * 26`. -/
theorem prop_averageNormalCount_upper_counterexample :
    let P : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i : Fin 3, x i ∈ Set.Icc (0 : ℝ) 3}
    Convex.IsPolytope P ∧ (interior P).Nonempty ∧
      (volume P).toReal = 27 ∧ (properFaces P).ncard = 26 ∧
      averageNormalCount P = 26 ∧
      ¬ (averageNormalCount P ≤ (volume P).toReal⁻¹ * ((properFaces P).ncard : ℝ)) := by
  change Convex.IsPolytope cube3Box ∧ (interior cube3Box).Nonempty ∧
    (volume cube3Box).toReal = 27 ∧ (properFaces cube3Box).ncard = 26 ∧
    averageNormalCount cube3Box = 26 ∧
    ¬ (averageNormalCount cube3Box ≤
      (volume cube3Box).toReal⁻¹ * ((properFaces cube3Box).ncard : ℝ))
  have hP := isPolytope_cube3Box
  have hPint : (interior cube3Box).Nonempty := ⟨WithLp.toLp 2 (fun _ : Fin 3 ↦ (3 / 2 : ℝ)), by
    rw [interior_cube3Box_eq]; intro _; simp only [Set.mem_Ioo]; norm_num⟩
  have hvol := volume_cube3Box_toReal; have hncard := ncard_properFaces_cube3Box
  have hvol_int := volume_interior_eq_of_isCompact_convex hP.isCompact hP.convex
  have havg : averageNormalCount cube3Box = 26 := by
    rw [averageNormalCount_eq_sum_volume_activeRegion_div hP]
    have hterm : ∀ F ∈ (finite_properFaces hP).toFinset,
        (volume (activeRegion cube3Box F)).toReal = (volume cube3Box).toReal := fun F hF ↦ by
      obtain ⟨σ, _, rfl⟩ := properFaces_cube3Box_eq ▸ (finite_properFaces hP).mem_toFinset.mp hF
      rw [activeRegion_cube3Face σ, hvol_int]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← Set.ncard_eq_toFinset_card _ (finite_properFaces hP), hncard, hvol]; norm_num
  refine ⟨hP, hPint, hvol, hncard, havg, ?_⟩; rw [havg, hvol, hncard]; norm_num

end CubeCounterexample

end AverageNormalCountGeneral

section Chambers

variable {n : ℕ}

/-- The **chambers** of a convex polytope `P` (`ConcNormals.tex`, lines 894–895): the connected
components of the open generic locus `interior P \ bifurcationSet P`. -/
noncomputable def chambers {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Set E) : Set (Set E) :=
  connectedComponentIn (interior P \ bifurcationSet P) '' (interior P \ bifurcationSet P)

/-- Definitional unfolding of `chambers`. -/
theorem chambers_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (P : Set E) :
    chambers P =
      connectedComponentIn (interior P \ bifurcationSet P) '' (interior P \ bifurcationSet P) :=
  by rfl

/-- Membership characterization for `chambers P`. -/
@[simp, grind =]
theorem mem_chambers_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P σ : Set E} :
    σ ∈ chambers P ↔
      ∃ y ∈ interior P \ bifurcationSet P,
        σ = connectedComponentIn (interior P \ bifurcationSet P) y := by
  simp [chambers_def, eq_comm]

private lemma innerNormalCone_eq_polyhedron
    {P F : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) (hF : F ∈ properFaces P) :
    ∃ (m : ℕ) (f : Fin m → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ),
      innerNormalCone P F = Optimization.polyhedron f 0 := by
  classical
  obtain ⟨hFace, -, -⟩ := mem_properFaces_iff.mp hF
  obtain ⟨S_F, hSF⟩ := Convex.IsPolytope.of_isFace hP hFace; obtain ⟨S_P, hSP⟩ := hP
  let pairs := S_F ×ˢ S_P; let e := pairs.equivFin
  let f : Fin pairs.card → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    fun k ↦ (innerSL ℝ ((e.symm k).1.1 - (e.symm k).1.2)).toLinearMap
  refine ⟨pairs.card, f, ?_⟩
  ext u; rw [mem_innerNormalCone_iff hFace.subset, Optimization.mem_polyhedron_iff]; constructor
  · intro h k
    have hk := Finset.mem_product.mp (e.symm k).2
    have h0 := h _ (hSF ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hk.1))
      _ (hSP ▸ subset_convexHull ℝ _ (Finset.mem_coe.mpr hk.2))
    change ⟪(e.symm k).1.1 - (e.symm k).1.2, u⟫ ≤ 0
    rw [show (e.symm k).1.1 - (e.symm k).1.2 = -((e.symm k).1.2 - (e.symm k).1.1) by abel,
      inner_neg_left, neg_nonpos]; exact h0
  · intro h z hz p hp
    have hFsub : ∀ z₀ ∈ S_F, ∀ p₀ ∈ S_P, 0 ≤ ⟪p₀ - z₀, u⟫ := fun z₀ hz₀ p₀ hp₀ ↦ by
      have hk := h (e ⟨(z₀, p₀), Finset.mem_product.mpr ⟨hz₀, hp₀⟩⟩)
      dsimp only [f] at hk; rw [Equiv.symm_apply_apply] at hk
      change ⟪z₀ - p₀, u⟫ ≤ 0 at hk
      rw [show p₀ - z₀ = -(z₀ - p₀) by abel, inner_neg_left, neg_nonneg]; exact hk
    have hconv_half (w v : EuclideanSpace ℝ (Fin n)) :
        Convex ℝ {q : EuclideanSpace ℝ (Fin n) | 0 ≤ ⟪q - w, v⟫} :=
      fun a ha b hb s t hs ht hst ↦ by
        simp only [mem_ofPred_eq] at ha hb ⊢
        rw [show s • a + t • b - w = s • (a - w) + t • (b - w) by
          nth_rw 1 [show w = (s + t) • w by rw [hst, one_smul]]; module,
          inner_add_left, real_inner_smul_left, real_inner_smul_left]
        nlinarith
    have hP_of_SF : ∀ z₀ ∈ S_F, ∀ q ∈ P, 0 ≤ ⟪q - z₀, u⟫ := fun z₀ hz₀ q hq ↦
      mem_ofPred_eq.mp <| (hSP ▸ convexHull_min (fun p₀ hp₀ ↦ mem_ofPred_eq.mpr <|
        hFsub z₀ hz₀ p₀ (Finset.mem_coe.mp hp₀)) (hconv_half z₀ u)) hq
    have hz' : 0 ≤ ⟪z - p, -u⟫ := mem_ofPred_eq.mp <|
      (hSF ▸ convexHull_min (fun z₀ hz₀ ↦ mem_ofPred_eq.mpr <| by
        rw [inner_neg_right, show z₀ - p = -(p - z₀) by abel, inner_neg_left, neg_neg]
        exact hP_of_SF z₀ (Finset.mem_coe.mp hz₀) p hp) (hconv_half p (-u))) hz
    rwa [inner_neg_right, show z - p = -(p - z) by abel, inner_neg_left, neg_neg] at hz'

private lemma activeRegionHull_frontier_hyperplanes
    {P F : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) (hF : F ∈ properFaces P) :
    ∃ S : Finset ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ), (∀ p ∈ S, p.1 ≠ 0) ∧
      frontier (activeRegionHull P F) ⊆ ⋃ p ∈ S, {x : EuclideanSpace ℝ (Fin n) | p.1 x = p.2} := by
  classical
  obtain ⟨hFace, hFne, -⟩ := mem_properFaces_iff.mp hF
  obtain ⟨_, fN, hN_eq⟩ := innerNormalCone_eq_polyhedron hP hF
  obtain ⟨pN, _, yN, zN, hN_mw⟩ := Optimization.minkowskiWeyl_polyhedron fN 0
  obtain ⟨SF, hSF⟩ := Convex.IsPolytope.of_isFace hP hFace
  let vF : Fin SF.card → EuclideanSpace ℝ (Fin n) := fun j ↦ (SF.equivFin.symm j).1
  have hF_range : F = convexHull ℝ (Set.range vF) := by
    rw [← hSF]; congr 1; ext x; simp only [Finset.mem_coe, Set.mem_range, vF]
    exact ⟨fun hx ↦ ⟨SF.equivFin ⟨x, hx⟩, by simp⟩, fun ⟨j, hj⟩ ↦ hj ▸ (SF.equivFin.symm j).2⟩
  let yProd : Fin (pN * SF.card) → EuclideanSpace ℝ (Fin n) :=
    fun k ↦ yN (finProdFinEquiv.symm k).1 + vF (finProdFinEquiv.symm k).2
  have h_sum_conv : convexHull ℝ (Set.range yN) + convexHull ℝ (Set.range vF) =
      convexHull ℝ (Set.range yProd) := by
    rw [← convexHull_add]; congr 1; ext x; simp only [Set.mem_add, Set.mem_range, yProd]
    exact ⟨by rintro ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact ⟨finProdFinEquiv (i, j), by simp⟩,
      by rintro ⟨k, rfl⟩; exact ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩⟩
  have hHull_eq : activeRegionHull P F = convexHull ℝ (Set.range yProd) +
      (PointedCone.hull ℝ (Set.range zN) : Set (EuclideanSpace ℝ (Fin n))) := by
    rw [activeRegionHull_def, hN_eq, hN_mw, hF_range, add_comm (convexHull ℝ _ + _), ← add_assoc,
      add_comm (convexHull ℝ (Set.range vF)), h_sum_conv]
  obtain ⟨m, f, b, hPoly⟩ := Optimization.exists_polyhedron_eq_convexHull_add_cone yProd zN
  rw [← hHull_eq] at hPoly
  have hHull_ne : (activeRegionHull P F).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hFne
    exact ⟨0 + z₀, mem_activeRegionHull_iff.mpr ⟨0, by
      rw [innerNormalCone_def, Set.mem_neg, neg_zero]
      exact Convex.zero_mem_normalCone hFace.subset, z₀, hz₀, rfl⟩⟩
  let S : Finset ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℝ) :=
    (Finset.univ.filter (fun i : Fin m ↦ f i ≠ 0)).image (fun i ↦ (f i, b i))
  refine ⟨S, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hi).2
  have hxQ : x ∈ activeRegionHull P F :=
    (isClosed_activeRegionHull P (hFace.isCompact hP.isCompact)).closure_eq ▸ hx.1
  have hQ_eq : activeRegionHull P F = ⋂ p ∈ S, {y | p.1 y ≤ p.2} := by
    rw [hPoly]; ext y; simp only [Optimization.mem_polyhedron_iff, mem_iInter, mem_ofPred_eq,
      S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hy p ⟨i, _, hi⟩ ↦ hi ▸ hy i, fun hy i ↦ ?_⟩
    by_cases hfi : f i = 0
    · obtain ⟨x₀, hx₀⟩ := hHull_ne; rw [hPoly, Optimization.mem_polyhedron_iff] at hx₀
      have h0b := hx₀ i; simp only [hfi, LinearMap.zero_apply] at h0b ⊢; exact h0b
    · exact hy (f i, b i) ⟨i, hfi, rfl⟩
  have hnot : ¬ x ∈ ⋂ p ∈ S, {y : EuclideanSpace ℝ (Fin n) | p.1 y < p.2} := fun hmem ↦
    hx.2 (interior_maximal (by
      rw [hQ_eq]; exact iInter₂_mono fun _ _ ↦ Set.ofPred_subset_ofPred.mpr fun _ hy ↦ hy.le)
      (isOpen_biInter_finset fun p _ ↦
        isOpen_lt p.1.continuous_of_finiteDimensional continuous_const) hmem)
  simp only [mem_iInter, mem_ofPred_eq, not_forall, not_lt] at hnot
  obtain ⟨p, hpS, hp_ge⟩ := hnot
  exact mem_iUnion₂.mpr ⟨p, hpS, le_antisymm (mem_iInter₂.mp (hQ_eq ▸ hxQ) p hpS) hp_ge⟩

/-- Every convex polytope `P ⊂ ℝ^n` has only finitely many chambers. -/
theorem finite_chambers {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    (chambers P).Finite := by
  classical
  let E := EuclideanSpace ℝ (Fin n); let U : Set E := interior P \ bifurcationSet P
  let Pf := (finite_properFaces hP).toFinset
  have hex_S : ∀ F ∈ Pf, ∃ S : Finset ((E →ₗ[ℝ] ℝ) × ℝ), (∀ p ∈ S, p.1 ≠ 0) ∧
      frontier (activeRegionHull P F) ⊆ ⋃ p ∈ S, {x : E | p.1 x = p.2} := fun F hF ↦
    activeRegionHull_frontier_hyperplanes hP ((finite_properFaces hP).mem_toFinset.mp hF)
  choose S_of hS_ne hS_sub using hex_S
  let S_all : Finset ((E →ₗ[ℝ] ℝ) × ℝ) :=
    Pf.biUnion fun F ↦ if hF : F ∈ Pf then S_of F hF else ∅
  have hS_all_ne : ∀ p ∈ S_all, p.1 ≠ 0 := fun p hp ↦ by
    obtain ⟨F, hF, hpF⟩ := Finset.mem_biUnion.mp hp
    simp only [hF, ↓reduceDIte] at hpF; exact hS_ne F hF p hpF
  let H : Set E := ⋃ p ∈ S_all, {x : E | p.1 x = p.2}
  have hH_null : volume H = 0 := (measure_biUnion_null_iff S_all.countable_toSet).mpr fun p hp ↦
    hyperplane_null_of_linearMap_ne_zero (hS_all_ne p hp) p.2
  let V : Set E := interior P \ H
  have hVU : V ⊆ U := fun x ⟨hxint, hxnH⟩ ↦ ⟨hxint, fun hxbif ↦ hxnH <| by
    obtain ⟨F, hF, hxfr⟩ := mem_bifurcationSet_iff.mp hxbif
    have hFpf : F ∈ Pf := (finite_properFaces hP).mem_toFinset.mpr hF
    obtain ⟨p, hpF, hpx⟩ := mem_iUnion₂.mp
      (hS_sub F hFpf ((frontier_activeRegion_inter_interior hP hF hxint).2.mp hxfr))
    exact mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨F, hFpf, by simp [hFpf, hpF]⟩, hpx⟩⟩
  let signVec (x : E) : S_all → Bool := fun p ↦ decide (p.1.1 x < p.1.2)
  let fiber (ε : S_all → Bool) : Set E := interior P ∩ ⋂ p : S_all,
    if ε p then {x : E | p.1.1 x < p.1.2} else {x : E | p.1.2 < p.1.1 x}
  have hfiber_conv (ε : S_all → Bool) : Convex ℝ (fiber ε) :=
    hP.convex.interior.inter (convex_iInter fun p ↦ by
      by_cases hε : ε p
      · simp only [hε, ↓reduceIte]; exact (convex_Iio p.1.2).linear_preimage p.1.1
      · simp only [hε, Bool.false_eq_true, ↓reduceIte]
        exact (convex_Ioi p.1.2).linear_preimage p.1.1)
  have hfiber_sub (ε : S_all → Bool) : fiber ε ⊆ V := fun x ⟨hxint, hxinter⟩ ↦
    ⟨hxint, fun hxH ↦ by
      obtain ⟨p, hpS, hpx⟩ := mem_iUnion₂.mp hxH
      have hp := mem_iInter.mp hxinter ⟨p, hpS⟩
      by_cases hε : ε ⟨p, hpS⟩
      · simp only [hε, ↓reduceIte, mem_ofPred_eq] at hp; exact hp.ne hpx
      · simp only [hε, Bool.false_eq_true, ↓reduceIte, mem_ofPred_eq] at hp; exact hp.ne' hpx⟩
  have hmem_fiber (x : E) (hx : x ∈ V) : x ∈ fiber (signVec x) :=
    ⟨hx.1, mem_iInter.mpr fun p ↦ by
      by_cases hlt : p.1.1 x < p.1.2
      · simp [signVec, hlt]
      · have hne : p.1.1 x ≠ p.1.2 := fun heq ↦ hx.2 (mem_iUnion₂.mpr ⟨p.1, p.2, heq⟩)
        simp [signVec, hlt, lt_of_le_of_ne (not_lt.mp hlt) hne.symm]⟩
  have hV_comps_fin : (connectedComponentIn V '' V).Finite :=
    (Set.finite_range
        (fun ε : {ε : S_all → Bool // (fiber ε).Nonempty} ↦
          connectedComponentIn V ε.2.some)).subset fun σ ⟨x, hxV, hσ⟩ ↦ by
      let ε : {ε : S_all → Bool // (fiber ε).Nonempty} := ⟨signVec x, ⟨x, hmem_fiber x hxV⟩⟩
      have h1 : fiber ε.1 ⊆ connectedComponentIn V x :=
        (hfiber_conv ε.1).isPreconnected.subset_connectedComponentIn (hmem_fiber x hxV)
          (hfiber_sub ε.1)
      exact ⟨ε, (connectedComponentIn_eq (h1 ε.2.some_mem)).symm.trans hσ⟩
  let lift : Set E → Set E := fun τ ↦ if h : τ.Nonempty then connectedComponentIn U h.some else ∅
  have hU_open : IsOpen U := isOpen_interior_sdiff_bifurcationSet hP
  refine (hV_comps_fin.image lift).subset fun σ hσ ↦ ?_
  obtain ⟨x, hxU, rfl⟩ := mem_chambers_iff.mp hσ
  have hWV : (connectedComponentIn U x ∩ V).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hW_sub_H : connectedComponentIn U x ⊆ H := fun z hz ↦ by
      by_contra hznH; exact Set.eq_empty_iff_forall_notMem.mp hemp z
        ⟨hz, (connectedComponentIn_subset U x hz).1, hznH⟩
    exact (lt_of_lt_of_le
      (hU_open.connectedComponentIn.measure_pos volume ⟨x, mem_connectedComponentIn hxU⟩)
      ((measure_mono hW_sub_H).trans hH_null.le)).false
  obtain ⟨y, hyW, hyV⟩ := hWV
  have hne : (connectedComponentIn V y).Nonempty := ⟨y, mem_connectedComponentIn hyV⟩
  refine ⟨connectedComponentIn V y, ⟨y, hyV, rfl⟩, ?_⟩
  simp only [lift, hne, ↓reduceDIte]
  change connectedComponentIn U hne.some = connectedComponentIn U x
  exact (connectedComponentIn_eq (connectedComponentIn_mono y hVU hne.some_mem)).symm.trans
    (connectedComponentIn_eq hyW).symm

/-- The constant normal count `n(P, σ)` on a chamber `σ` of `P`. -/
noncomputable def chamberNormalCount (P σ : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  sSup (normalCount P '' σ)

/-- Definitional unfolding of `chamberNormalCount`. -/
theorem chamberNormalCount_def (P σ : Set (EuclideanSpace ℝ (Fin n))) :
    chamberNormalCount P σ = sSup (normalCount P '' σ) := by rfl

/-- `normalCount P` takes the constant value `chamberNormalCount P σ` on every chamber
`σ ∈ chambers P`. -/
theorem normalCount_eq_chamberNormalCount {P σ : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex.IsPolytope P) (hσ : σ ∈ chambers P) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ σ) : normalCount P y = chamberNormalCount P σ := by
  let U := interior P \ bifurcationSet P; obtain ⟨x, _, rfl⟩ := mem_chambers_iff.mp hσ
  have hS_sub : connectedComponentIn U x ⊆ U := connectedComponentIn_subset U x
  have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn U x : Set ↑U) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hS_sub]; exact isPreconnected_connectedComponentIn
  have heq : ∀ z ∈ connectedComponentIn U x, normalCount P z = normalCount P y := fun z hz ↦
    (isLocallyConstant_normalCount_generic hP).apply_eq_of_isPreconnected hpre
      (x := ⟨z, hS_sub hz⟩) (y := ⟨y, hS_sub hy⟩) hz hy
  have himg : normalCount P '' connectedComponentIn U x = {normalCount P y} := by
    ext k; exact ⟨by rintro ⟨z, hz, rfl⟩; exact Set.mem_singleton_iff.mpr (heq z hz),
      fun hk ↦ Set.mem_singleton_iff.mp hk ▸ ⟨y, hy, rfl⟩⟩
  rw [chamberNormalCount_def, himg, csSup_singleton]

/-- **Chamber volume formula (`ConcNormals.tex`, Proposition lines 907–909)**:
for every convex polytope `P ⊂ ℝ^n`,
`averageNormalCount P = (volume P).toReal⁻¹ * ∑ σ ∈ chambers P, vol σ * chamberNormalCount P σ`.
-/
theorem averageNormalCount_eq_sum_chambers
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P) :
    averageNormalCount P = (volume P).toReal⁻¹ *
      ∑ σ ∈ (finite_chambers hP).toFinset,
        (volume σ).toReal * (chamberNormalCount P σ : ℝ) := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := interior P \ bifurcationSet P
  let Cf := (finite_chambers hP).toFinset
  have hU_eq : ⋃ σ ∈ Cf, σ = U := by
    ext y; simp only [mem_iUnion, exists_prop, Cf, Set.Finite.mem_toFinset, mem_chambers_iff]
    exact ⟨by rintro ⟨σ, ⟨x, _, rfl⟩, hy⟩; exact connectedComponentIn_subset U x hy,
      fun hy ↦ ⟨connectedComponentIn U y, ⟨y, hy, rfl⟩, mem_connectedComponentIn hy⟩⟩
  have hae_eq : U =ᵐ[volume] P := by
    refine ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr
      (Set.sdiff_subset.trans interior_subset), measure_empty], ?_⟩
    refine measure_mono_null (fun x ⟨hxP, hxU⟩ ↦ ?_) (measure_union_null
      (hP.convex.addHaar_frontier volume) (measure_bifurcationSet_eq_zero hP))
    by_cases hxint : x ∈ interior P
    · exact Or.inr (by by_contra hnb; exact hxU ⟨hxint, hnb⟩)
    · exact Or.inl ⟨subset_closure hxP, hxint⟩
  have hU_open : IsOpen U := isOpen_interior_sdiff_bifurcationSet hP
  have hmeas : ∀ σ ∈ Cf, MeasurableSet σ := fun σ hσ ↦ by
    obtain ⟨x, _, rfl⟩ := mem_chambers_iff.mp ((finite_chambers hP).mem_toFinset.mp hσ)
    exact hU_open.connectedComponentIn.measurableSet
  have hdisj : (Cf : Set (Set (EuclideanSpace ℝ (Fin n)))).Pairwise (Function.onFun Disjoint id) :=
    fun σ₁ hσ₁ σ₂ hσ₂ hne ↦ Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
      obtain ⟨x₁, _, rfl⟩ := mem_chambers_iff.mp ((finite_chambers hP).mem_toFinset.mp hσ₁)
      obtain ⟨x₂, _, rfl⟩ := mem_chambers_iff.mp ((finite_chambers hP).mem_toFinset.mp hσ₂)
      exact hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have hint_on : ∀ σ ∈ Cf, IntegrableOn (fun y ↦ (normalCount P y : ℝ)) σ volume := fun σ hσ ↦ by
    obtain ⟨x, _, rfl⟩ := mem_chambers_iff.mp ((finite_chambers hP).mem_toFinset.mp hσ)
    exact (integrableOn_normalCount hP).mono_set
      ((connectedComponentIn_subset U x).trans (Set.sdiff_subset.trans interior_subset))
  rw [averageNormalCount_def, ← setIntegral_congr_set hae_eq, ← hU_eq,
    integral_biUnion_finset Cf hmeas hdisj hint_on]
  congr 1; refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hcon : Set.EqOn (fun y ↦ (normalCount P y : ℝ))
      (fun _ ↦ (chamberNormalCount P σ : ℝ)) σ := fun y hy ↦ by
    dsimp only
    rw [normalCount_eq_chamberNormalCount hP ((finite_chambers hP).mem_toFinset.mp hσ) hy]
  rw [setIntegral_congr_fun (hmeas σ hσ) hcon, setIntegral_const, smul_eq_mul, Measure.real_def]

end Chambers

end Papers.arxiv_2406_01773
