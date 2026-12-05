module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_09214.HyperplaneGoodSets
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cauchy Flux Localization on Cubes and Generic $2$-Skeletons

This module formalizes Lemmas 7.11 and 7.12 (`\label{lem:cube_localisation}` and
`\label{lem:good_cubes}`) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres, *Extended
Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes* (`arXiv:2410.09214v1`),
building on `HyperplaneGoodSets` under standard Lean axioms.

## Main declarations & source correspondence

- **Localization of the Cauchy flux to cube faces** (Lemma 7.11, `\label{lem:cube_localisation}`,
  `\label{eq:cube_faces}`, `\label{eq:cube_faces_complement}`, lines 3045–3118):
  `cauchyFluxMeasure_openCube_eq_sum_faces`, `complementCauchyFluxMeasure_openCube_eq_sum_faces`,
  `cauchyFlux_openCube_eq_sum_faces`, `complementCauchyFluxMeasure_openCube_apply_eq_sum_faces`.
- **Almost-everywhere vanishing of collar limits on translated cube $2$-skeletons** (Lemma 7.12,
  `\label{lem:good_cubes}`, lines 3127–3135 and 3366–3522):
  `volume_preimage_proj_add_eq_zero`, `ae_translate_hasNullCubeTwoSkeleton`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

local notation "Euc" => EuclideanSpace ℝ
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))

/-! ### 1. Lemma 7.11: Localization of the Cauchy flux to cube faces -/

section CubeLocalization

variable {n : ℕ}

private lemma exists_mem_Ioo_of_ae_Ioi_cube {P : ℝ → Prop}
    (hae : ∀ᵐ δ ∂(volume.restrict (Set.Ioi (0 : ℝ))), P δ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) : ∃ δ ∈ Set.Ioo a b, P δ := by
  by_contra! hnone
  refine (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    (measure_mono_null ?_ (ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp hae)))
  exact fun δ hδ himp ↦ hnone δ hδ (himp (ha.trans_lt hδ.1))

private lemma signedMeasure_finset_sum_eval {ι : Type*} (s : Finset ι) (τ : ι → SignM n)
    (B : Set (Euc (Fin n))) : (∑ i ∈ s, τ i) B = ∑ i ∈ s, τ i B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, add_apply, ih, Finset.sum_insert hat]

private lemma signedMeasure_eq_sum_openFaces_of_collar_restrict {a b : Fin n → ℝ}
    (hab : ∀ i : Fin n, a i < b i) {τ : SignM n} {τSide : Fin n × Bool → SignM n}
    {r : Fin n → ℝ} (hr_pos : ∀ i, 0 < r i) (hr_le : ∀ i, r i ≤ b i - a i)
    (hτ_conc : IsConcentratedOn τ (frontier (openCube a b)))
    (hτ_skel : τ.variation (cubeTwoSkeleton a b) = 0)
    (hSide_skel : ∀ p : Fin n × Bool, (τSide p).variation (cubeTwoSkeleton a b) = 0)
    (hSide_rest : ∀ p : Fin n × Bool,
      τ.restrict (openCube (Function.update a p.1 ((if p.2 then b p.1 else a p.1) - r p.1))
        (Function.update b p.1 ((if p.2 then b p.1 else a p.1) + r p.1))) =
      (τSide p).restrict (openCube
        (Function.update a p.1 ((if p.2 then b p.1 else a p.1) - r p.1))
        (Function.update b p.1 ((if p.2 then b p.1 else a p.1) + r p.1)))) :
    τ = ∑ i : Fin n,
      ((τSide (i, false)).restrict (frontier (openCube a b) ∩ coordHyperplane i (a i)) +
        (τSide (i, true)).restrict (frontier (openCube a b) ∩ coordHyperplane i (b i))) := by
  classical
  let Q := openCube a b
  have hfr_m : MeasurableSet (frontier Q) := isClosed_frontier.measurableSet
  have hsk_m : MeasurableSet (cubeTwoSkeleton a b) := measurableSet_cubeTwoSkeleton a b
  have hF_m : MeasurableSet (frontier Q \ cubeTwoSkeleton a b) := hfr_m.diff hsk_m
  ext B hB
  have h0_compl : τ (B \ frontier Q) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hfr_m.compl).mp (isConcentratedOn_iff.mp hτ_conc)
      (B \ frontier Q) (fun _ hx ↦ hx.2) (hB.diff hfr_m)
  have hfr_B : τ B = τ (B ∩ frontier Q) := by
    conv_lhs => rw [← Set.inter_union_sdiff B (frontier Q)]
    rw [τ.of_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hB.inter hfr_m)
      (hB.diff hfr_m), h0_compl, add_zero]
  have hpart : B ∩ frontier Q =
      (B ∩ (frontier Q \ cubeTwoSkeleton a b)) ∪ (B ∩ (frontier Q ∩ cubeTwoSkeleton a b)) := by
    ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
  have h0_sk : τ (B ∩ (frontier Q ∩ cubeTwoSkeleton a b)) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hsk_m).mp hτ_skel _
      (inter_subset_right.trans inter_subset_right) (hB.inter (hfr_m.inter hsk_m))
  have hdisj_sk : Disjoint (B ∩ (frontier Q \ cubeTwoSkeleton a b))
      (B ∩ (frontier Q ∩ cubeTwoSkeleton a b)) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.2 hx₂.2.2
  have hτ_B : τ B = τ (B ∩ (frontier Q \ cubeTwoSkeleton a b)) := by
    rw [hfr_B, hpart, τ.of_union hdisj_sk (hB.inter hF_m) (hB.inter (hfr_m.inter hsk_m)),
      h0_sk, add_zero]
  have hBF_eq : B ∩ (frontier Q \ cubeTwoSkeleton a b) =
      ⋃ p ∈ (Finset.univ : Finset (Fin n × Bool)), (B ∩ cubeOpenFace a b p) := by
    rw [← biUnion_cubeOpenFace_eq hab, inter_iUnion₂]
  have hdisj_BF : ((Finset.univ : Finset (Fin n × Bool)) : Set (Fin n × Bool)).PairwiseDisjoint
      fun p ↦ B ∩ cubeOpenFace a b p := fun p hp q hq hpq ↦
    (pairwiseDisjoint_cubeOpenFace hab hp hq hpq).mono inter_subset_right inter_subset_right
  rw [hτ_B, hBF_eq, τ.of_biUnion_finset hdisj_BF
    fun p _ ↦ hB.inter (measurableSet_cubeOpenFace a b p),
    Fintype.sum_prod_type, signedMeasure_finset_sum_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_apply, add_comm]
  have hface_eval (side : Bool) : τ (B ∩ cubeOpenFace a b (i, side)) =
      (τSide (i, side)).restrict
        (frontier Q ∩ coordHyperplane i (if side then b i else a i)) B := by
    let C := openCube (Function.update a i ((if side then b i else a i) - r i))
      (Function.update b i ((if side then b i else a i) + r i))
    have hCm : MeasurableSet C := measurableSet_openCube _ _
    have hsub_C : B ∩ cubeOpenFace a b (i, side) ⊆ C :=
      inter_subset_right.trans ((cubeCollar_inter_frontier_eq hab hr_pos hr_le (i, side)) ▸
        inter_subset_left)
    rw [← VectorMeasure.restrict_eq_self τ hCm (hB.inter (measurableSet_cubeOpenFace a b _)) hsub_C,
      hSide_rest (i, side),
      VectorMeasure.restrict_eq_self (τSide (i, side)) hCm
        (hB.inter (measurableSet_cubeOpenFace a b _)) hsub_C,
      VectorMeasure.restrict_apply _
        (hfr_m.inter (measurableSet_coordHyperplane i (if side then b i else a i))) hB]
    have hpart' : B ∩ (frontier Q ∩ coordHyperplane i (if side then b i else a i)) =
        (B ∩ cubeOpenFace a b (i, side)) ∪
          (B ∩ (frontier Q ∩ coordHyperplane i (if side then b i else a i) ∩
            cubeTwoSkeleton a b)) := by
      ext x; simp only [cubeOpenFace_def, mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
    have hm2 : MeasurableSet (B ∩ (frontier Q ∩ coordHyperplane i (if side then b i else a i) ∩
        cubeTwoSkeleton a b)) :=
      hB.inter ((hfr_m.inter (measurableSet_coordHyperplane i _)).inter hsk_m)
    have h0 : τSide (i, side) (B ∩ (frontier Q ∩ coordHyperplane i (if side then b i else a i) ∩
        cubeTwoSkeleton a b)) = 0 :=
      (VectorMeasure.variation_apply_eq_zero hsk_m).mp (hSide_skel (i, side)) _
        (inter_subset_right.trans inter_subset_right) hm2
    have hdisj_face : Disjoint (B ∩ cubeOpenFace a b (i, side))
        (B ∩ (frontier Q ∩ coordHyperplane i (if side then b i else a i) ∩
          cubeTwoSkeleton a b)) := by
      refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [mem_inter_iff, cubeOpenFace_def] at hx₁
      exact hx₁.2.1.2 hx₂.2.2
    rw [hpart', (τSide (i, side)).of_union hdisj_face
      (hB.inter (measurableSet_cubeOpenFace a b _)) hm2, h0, add_zero]
  have h1 := hface_eval false; have h2 := hface_eval true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
  rw [h1, h2]

private lemma collarCube_subset_thickening {a b : Fin n → ℝ} (hab : ∀ j : Fin n, a j < b j)
    (i : Fin n) {r η : ℝ} (hr_lt : r < η) (c : ℝ) (hc : c = a i ∨ c = b i) :
    openCube (Function.update a i (c - r)) (Function.update b i (c + r)) ⊆
      Metric.thickening η (closure (openCube a b)) := by
  intro x hx
  rw [closure_openCube hab, Metric.mem_thickening_iff]
  let p : Euc (Fin n) := WithLp.toLp 2 (Function.update (WithLp.ofLp x) i c)
  refine ⟨p, mem_closedCube.mpr fun j ↦ ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji; rw [show p j = c from Function.update_self j c (WithLp.ofLp x)]
      rcases hc with rfl | rfl <;> [exact ⟨le_rfl, (hab j).le⟩; exact ⟨(hab j).le, le_rfl⟩]
    · have hxj := mem_openCube.mp hx j; simp only [Function.update_of_ne hji] at hxj
      rw [show p j = x j from Function.update_of_ne hji c (WithLp.ofLp x)]
      exact Ioo_subset_Icc_self hxj
  · have hxp : x - p = (x i - c) • EuclideanSpace.single i 1 := by
      ext j; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
      by_cases hji : j = i
      · subst hji; rw [show p j = c from Function.update_self j c (WithLp.ofLp x)]; simp
      · rw [show p j = x j from Function.update_of_ne hji c (WithLp.ofLp x), ite_eq_right hji]; ring
    have hxi := mem_openCube.mp hx i; simp only [Function.update_self, mem_Ioo] at hxi
    rw [dist_eq_norm, hxp, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    exact (abs_lt.mpr ⟨by linarith [hxi.1], by linarith [hxi.2]⟩).trans hr_lt

private lemma restrict_collarCube_eq_extendedCauchyFluxMeasure {Ω W H C : Set (Euc (Fin n))}
    {σ : SignM n} {μ ν : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {δ : ℝ} (hδ : 0 < δ)
    (hE_str : exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ)
    (hW_ad : W ∈ adaptedOpenClass Ω μ) (hH : IsOpen H)
    (htend : TendstoWeakStarOn Ω (𝓝[>] 0) (collarScaledMeasure Ω μ H) ν)
    (hC_open : IsOpen C) (hCE : C ⊆ exhaustionDomain Ω δ) (heq : C ∩ W = C ∩ H) :
    (cauchyFluxMeasure Ω ℱ W).restrict C = (extendedCauchyFluxMeasure Ω ℱ H).restrict C := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain; let E := exhaustionDomain Ω δ
  have hEΩ : IsCompactlyContained E Ω := isCompactlyContained_exhaustionDomain hΩ hδ
  have hloc := cauchyFluxMeasure_restrict_open_eq hℱ hW_ad
    (inter_exhaustionDomain_mem_adaptedOpenClass hΩ hH htend hδ hE_str)
    hC_open (hCE.trans hEΩ.subset) (by
      ext x; simp only [mem_inter_iff]
      exact ⟨fun ⟨hxC, hxW⟩ ↦ ⟨hxC, ((heq ▸ ⟨hxC, hxW⟩ : x ∈ C ∩ H)).2, hCE hxC⟩,
        fun ⟨hxC, hxH, _⟩ ↦ ⟨hxC, ((heq.symm ▸ ⟨hxC, hxH⟩ : x ∈ C ∩ W)).2⟩⟩)
  have hrest := extendedCauchyFluxMeasure_restrict_exhaustionDomain hℱ hH htend hδ hE_str
  rw [hloc]
  ext B hB
  have hCm : MeasurableSet C := hC_open.measurableSet
  have hEm : MeasurableSet E := (isOpen_exhaustionDomain hΩ δ).measurableSet
  have hBC : B ∩ C ⊆ E := inter_subset_right.trans hCE
  rw [VectorMeasure.restrict_apply _ hCm hB, VectorMeasure.restrict_apply _ hCm hB,
    ← VectorMeasure.restrict_eq_self _ hEm (hB.inter hCm) hBC, ← hrest,
    VectorMeasure.restrict_eq_self _ hEm (hB.inter hCm) hBC]

private lemma exists_exhaustionDomain_and_collarRadius {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω) :
    ∃ δ > 0, ∃ r : Fin n → ℝ,
      exhaustionDomain Ω δ ∈ strongAdaptedOpenClass Ω μ ∧
      IsCompactlyContained (openCube a b) (exhaustionDomain Ω δ) ∧
      (∀ i, 0 < r i) ∧ (∀ i, r i ≤ b i - a i) ∧
      ∀ i (c : ℝ), c = a i ∨ c = b i →
        openCube (Function.update a i (c - r i)) (Function.update b i (c + r i)) ⊆
          exhaustionDomain Ω δ := by
  obtain ⟨δ₀, hδ₀, hsub₀⟩ := exists_pos_isCompactlyContained_exhaustionDomain hΩ hQΩ
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hE_str, -⟩ := exists_mem_Ioo_of_ae_Ioi_cube
    (ae_exhaustionDomain_mem_strongAdaptedOpenClass hΩ hμΩ) le_rfl hδ₀
  have hQE := hsub₀ δ hδ_pos hδ_lt.le
  obtain ⟨η, hη_pos, hη_sub⟩ := hQΩ.isCompact_closure.exists_thickening_subset_open
    (isOpen_exhaustionDomain hΩ δ) hQE.closure_subset
  let r : Fin n → ℝ := fun i ↦ min ((b i - a i) / 2) (η / 2)
  exact ⟨δ, hδ_pos, r, hE_str, hQE,
    fun i ↦ lt_min (half_pos (sub_pos.mpr (hab i))) (half_pos hη_pos),
    fun i ↦ (min_le_left _ _).trans (half_le_self (sub_pos.mpr (hab i)).le),
    fun i c hc ↦ (collarCube_subset_thickening hab i
      ((min_le_right _ _).trans_lt (half_lt_self hη_pos)) c hc).trans hη_sub⟩

/-- **Measure-level cube face localization** (Lemma 7.11, `\label{eq:cube_faces}`). -/
theorem cauchyFluxMeasure_openCube_eq_sum_faces {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) :
    cauchyFluxMeasure Ω ℱ (openCube a b) = ∑ i : Fin n,
      ((extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))).restrict
          (frontier (openCube a b) ∩ coordHyperplane i (a i)) +
        (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))).restrict
          (frontier (openCube a b) ∩ coordHyperplane i (b i))) := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  obtain ⟨δ, hδ_pos, r, hE_str, _, hr_pos, hr_le, hCE_sub⟩ :=
    exists_exhaustionDomain_and_collarRadius hΩ hℱ.isMeasureConcentratedOn_mu hab hQΩ
  have hQ_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ
    (openCube_mem_strongAdaptedOpenClass hΩ hQΩ hgood)
  have hQ_var : (cauchyFluxMeasure Ω ℱ (openCube a b)).variation (cubeTwoSkeleton a b) = 0 :=
    nonpos_iff_eq_zero.mp ((variation_cauchyFluxMeasure_le hℱ hQ_ad
      (.of_tendstoWeakStarOn_nhdsWithin (tendstoWeakStarOn_openCube hΩ hab hQΩ hgood hskel))
      (cubeTwoSkeleton a b)).trans_eq (cubeCollarLimit_cubeTwoSkeleton hskel))
  let τSide : Fin n × Bool → SignM n := fun p ↦ extendedCauchyFluxMeasure Ω ℱ
    (if p.2 then coordHalfSpaceNeg p.1 (b p.1) else coordHalfSpacePos p.1 (a p.1))
  refine signedMeasure_eq_sum_openFaces_of_collar_restrict hab (τSide := τSide) hr_pos hr_le
    (isConcentratedOn_cauchyFluxMeasure Ω ℱ (openCube a b)) hQ_var (fun ⟨i, side⟩ ↦ ?_)
    fun ⟨i, side⟩ ↦ ?_
  · cases side
    · exact nonpos_iff_eq_zero.mp
        ((variation_extendedCauchyFluxMeasure_coordHalfSpacePos_le hℱ (hgood i).1 _).trans_eq
          ((hasNullCubeTwoSkeleton_iff.mp hskel) i).1)
    · exact nonpos_iff_eq_zero.mp
        ((variation_extendedCauchyFluxMeasure_coordHalfSpaceNeg_le hℱ (hgood i).2 _).trans_eq
          ((hasNullCubeTwoSkeleton_iff.mp hskel) i).2)
  · cases side
    · exact restrict_collarCube_eq_extendedCauchyFluxMeasure hℱ hδ_pos hE_str hQ_ad
        (isOpen_coordHalfSpacePos i (a i)) (tendstoWeakStarOn_coordHalfSpacePos_of_notMem
          (hgood i).1) (isOpen_openCube _ _) (hCE_sub i (a i) (Or.inl rfl))
        (collarPos_inter_openCube i (hr_le i))
    · exact restrict_collarCube_eq_extendedCauchyFluxMeasure hℱ hδ_pos hE_str hQ_ad
        (isOpen_coordHalfSpaceNeg i (b i)) (tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem
          (hgood i).2) (isOpen_openCube _ _) (hCE_sub i (b i) (Or.inr rfl))
        (collarNeg_inter_openCube i (hr_le i))

/-- **Measure-level exterior cube face localization** (Lemma 7.11,
`\label{eq:cube_faces_complement}`). -/
theorem complementCauchyFluxMeasure_openCube_eq_sum_faces {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) :
    complementCauchyFluxMeasure Ω ℱ (openCube a b) = ∑ i : Fin n,
      ((extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (a i))).restrict
          (frontier (openCube a b) ∩ coordHyperplane i (a i)) +
        (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (b i))).restrict
          (frontier (openCube a b) ∩ coordHyperplane i (b i))) := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  obtain ⟨δ, hδ_pos, r, hE_str, hQE, hr_pos, hr_le, hCE_sub⟩ :=
    exists_exhaustionDomain_and_collarRadius hΩ hℱ.isMeasureConcentratedOn_mu hab hQΩ
  have hQc_ad : (closure (openCube a b))ᶜ ∈ globalAdaptedOpenClass Ω μ :=
    globalStrongAdaptedOpenClass_subset_globalAdaptedOpenClass Ω μ
      (compl_closure_openCube_mem_globalStrongAdaptedOpenClass hΩ hab hQΩ hgood)
  have hQc_var : (complementCauchyFluxMeasure Ω ℱ (openCube a b)).variation
      (cubeTwoSkeleton a b) = 0 :=
    nonpos_iff_eq_zero.mp ((variation_complementCauchyFluxMeasure_le hℱ hQΩ hQc_ad
      (.of_tendstoWeakStarOn_nhdsWithin
        (tendstoWeakStarOn_compl_closure_openCube hΩ hab hQΩ hgood hskel))
      (cubeTwoSkeleton a b)).trans_eq (cubeCollarLimit_cubeTwoSkeleton hskel))
  have hW_ad := exhaustionDomain_sdiff_closure_mem_adaptedOpenClass hQc_ad hE_str
  have hcomp_rest := (complementCauchyFluxMeasure_eq_restrict hℱ hQΩ hQc_ad hδ_pos hQE hE_str).1
  have hEm : MeasurableSet (exhaustionDomain Ω δ) := (isOpen_exhaustionDomain hΩ δ).measurableSet
  let τSide : Fin n × Bool → SignM n := fun p ↦ extendedCauchyFluxMeasure Ω ℱ
    (if p.2 then coordHalfSpacePos p.1 (b p.1) else coordHalfSpaceNeg p.1 (a p.1))
  refine signedMeasure_eq_sum_openFaces_of_collar_restrict hab (τSide := τSide) hr_pos hr_le
    (isConcentratedOn_complementCauchyFluxMeasure Ω ℱ (openCube a b)) hQc_var (fun ⟨i, side⟩ ↦ ?_)
    fun ⟨i, side⟩ ↦ ?_
  · cases side
    · exact nonpos_iff_eq_zero.mp
        ((variation_extendedCauchyFluxMeasure_coordHalfSpaceNeg_le hℱ (hgood i).1 _).trans_eq
          ((hasNullCubeTwoSkeleton_iff.mp hskel) i).1)
    · exact nonpos_iff_eq_zero.mp
        ((variation_extendedCauchyFluxMeasure_coordHalfSpacePos_le hℱ (hgood i).2 _).trans_eq
          ((hasNullCubeTwoSkeleton_iff.mp hskel) i).2)
  · let c := if side then b i else a i
    let C := openCube (Function.update a i (c - r i)) (Function.update b i (c + r i))
    have hCE : C ⊆ exhaustionDomain Ω δ :=
      hCE_sub i c (by cases side <;> [exact Or.inl rfl; exact Or.inr rfl])
    have h1 : C ∩ (exhaustionDomain Ω δ \ closure (openCube a b)) =
        C ∩ (closure (openCube a b))ᶜ := by
      ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_compl_iff]
      exact ⟨fun ⟨hxC, _, hxcl⟩ ↦ ⟨hxC, hxcl⟩, fun ⟨hxC, hxcl⟩ ↦ ⟨hxC, hCE hxC, hxcl⟩⟩
    have hstep :
        (cauchyFluxMeasure Ω ℱ (exhaustionDomain Ω δ \ closure (openCube a b))).restrict C =
        (τSide (i, side)).restrict C := by
      cases side
      · exact restrict_collarCube_eq_extendedCauchyFluxMeasure hℱ hδ_pos hE_str hW_ad
          (isOpen_coordHalfSpaceNeg i (a i))
          (tendstoWeakStarOn_coordHalfSpaceNeg_of_notMem (hgood i).1)
          (isOpen_openCube _ _) hCE
          (h1.trans (collarPos_inter_compl_closure_openCube hab i (hr_le i)))
      · exact restrict_collarCube_eq_extendedCauchyFluxMeasure hℱ hδ_pos hE_str hW_ad
          (isOpen_coordHalfSpacePos i (b i))
          (tendstoWeakStarOn_coordHalfSpacePos_of_notMem (hgood i).2)
          (isOpen_openCube _ _) hCE
          (h1.trans (collarNeg_inter_compl_closure_openCube hab i (hr_le i)))
    ext B hB; have hCm : MeasurableSet C := measurableSet_openCube _ _
    rw [hcomp_rest, VectorMeasure.restrict_apply _ hCm hB,
      VectorMeasure.restrict_eq_self _ hEm (hB.inter hCm) (inter_subset_right.trans hCE),
      ← VectorMeasure.restrict_apply _ hCm hB, hstep]

private lemma eval_face_sum_subset_frontier {a b : Fin n → ℝ} {S : Set (Euc (Fin n))}
    (hS : MeasurableSet S) (hSQ : S ⊆ frontier (openCube a b)) (τLow τUpp : Fin n → SignM n) :
    (∑ i : Fin n,
      ((τLow i).restrict (frontier (openCube a b) ∩ coordHyperplane i (a i)) +
        (τUpp i).restrict (frontier (openCube a b) ∩ coordHyperplane i (b i)))) S =
    ∑ i : Fin n, (τLow i (S ∩ coordHyperplane i (a i)) +
      τUpp i (S ∩ coordHyperplane i (b i))) := by
  rw [signedMeasure_finset_sum_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq (t : ℝ) : S ∩ (frontier (openCube a b) ∩ coordHyperplane i t) =
      S ∩ coordHyperplane i t := by rw [← inter_assoc, inter_eq_self_of_subset_left hSQ]
  rw [add_apply, VectorMeasure.restrict_apply _ (isClosed_frontier.measurableSet.inter
      (measurableSet_coordHyperplane i (a i))) hS,
    VectorMeasure.restrict_apply _ (isClosed_frontier.measurableSet.inter
      (measurableSet_coordHyperplane i (b i))) hS, heq (a i), heq (b i)]

/-- **Localization of the Cauchy flux to cube faces** (Lemma 7.11, `\label{lem:cube_localisation}`,
`\label{eq:cube_faces}`). -/
theorem cauchyFlux_openCube_eq_sum_faces {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (hS : MeasurableSet S)
    (hSQ : S ⊆ frontier (openCube a b)) :
    ℱ (openCube a b) S = ∑ i : Fin n,
      (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i)) (S ∩ coordHyperplane i (a i)) +
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i))
          (S ∩ coordHyperplane i (b i))) := by
  let _ := hℱ.isFiniteMeasure_mu
  have hQ_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ
    (openCube_mem_strongAdaptedOpenClass hℱ.isOpen_domain hQΩ hgood)
  rw [← cauchyFluxMeasure_apply hℱ hQ_ad hS hSQ,
    cauchyFluxMeasure_openCube_eq_sum_faces hℱ hab hQΩ hgood hskel,
    eval_face_sum_subset_frontier hS hSQ]

/-- **Localization of the exterior Cauchy flux to cube faces** (Lemma 7.11,
`\label{eq:cube_faces_complement}`). -/
theorem complementCauchyFluxMeasure_openCube_apply_eq_sum_faces {Ω S : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgood : ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (hS : MeasurableSet S)
    (hSQ : S ⊆ frontier (openCube a b)) :
    complementCauchyFluxMeasure Ω ℱ (openCube a b) S = ∑ i : Fin n,
      (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (a i)) (S ∩ coordHyperplane i (a i)) +
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (b i))
          (S ∩ coordHyperplane i (b i))) := by
  rw [complementCauchyFluxMeasure_openCube_eq_sum_faces hℱ hab hQΩ hgood hskel,
    eval_face_sum_subset_frontier hS hSQ]

end CubeLocalization

/-! ### 2. Lemma 7.12: Almost-everywhere null $2$-skeletons of translated cubes -/

section GenericGoodCubes

variable {n : ℕ}

/-- Coordinate projection shifted by a constant maps Lebesgue null sets on `ℝ` to Lebesgue null sets
on `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_preimage_proj_add_eq_zero (i : Fin n) (c : ℝ) {N : Set ℝ} (hN : volume N = 0) :
    (volume : Measure (Euc (Fin n))) {x : Euc (Fin n) | x i + c ∈ N} = 0 := by
  rcases n with _ | m
  · exact Fin.elim0 i
  · let N' : Set ℝ := (fun t : ℝ ↦ t + c) ⁻¹' N
    have hN' : volume N' = 0 :=
      (measurePreserving_add_right volume c).quasiMeasurePreserving.preimage_null hN
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i
    let f : Euc (Fin (m + 1)) → ℝ := fun x ↦ (e (WithLp.ofLp x)).1
    have hqmp : QuasiMeasurePreserving f volume volume :=
      Measure.quasiMeasurePreserving_fst.comp
        ((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ)
          i).quasiMeasurePreserving.comp
          (PiLp.volume_preserving_ofLp (ι := Fin (m + 1))).quasiMeasurePreserving)
    have hpre : {x : Euc (Fin (m + 1)) | x i + c ∈ N} = f ⁻¹' N' := by
      ext x; simp [f, e, N']
    rw [hpre]; exact hqmp.preimage_null hN'

private lemma measurable_measure_image_add_left {μAc : ℝ → Measure (Euc (Fin n))}
    (hfin : ∀ t, IsFiniteMeasure (μAc t)) (hmeas : Measurable μAc)
    {K : Set (Euc (Fin n))} (hK : MeasurableSet K) :
    Measurable (fun p : ℝ × Euc (Fin n) ↦ μAc p.1 ((p.2 + ·) '' K)) := by
  let _ := hfin
  let ν : ℝ × Euc (Fin n) → Measure (Euc (Fin n) × Euc (Fin n)) :=
    fun p ↦ (Measure.dirac p.2).prod (μAc p.1)
  have hν_meas : Measurable ν := by
    refine Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod ?_ ?_
    · rintro _ ⟨A, hA, B, hB, rfl⟩
      simp_rw [ν, Measure.prod_prod]
      exact ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp measurable_snd)).mul
        ((Measure.measurable_coe hB).comp (hmeas.comp measurable_fst))
    · simp_rw [ν, ← univ_prod_univ, Measure.prod_prod, Measure.dirac_apply_of_mem (mem_univ _),
        one_mul]
      exact (Measure.measurable_coe MeasurableSet.univ).comp (hmeas.comp measurable_fst)
  let E : Set (Euc (Fin n) × Euc (Fin n)) := {q | q.2 - q.1 ∈ K}
  have hE_meas : MeasurableSet E := hK.preimage (continuous_snd.sub continuous_fst).measurable
  have heval (p : ℝ × Euc (Fin n)) : ν p E = μAc p.1 ((p.2 + ·) '' K) := by
    dsimp [ν]
    rw [Measure.prod_apply hE_meas, lintegral_dirac' _ (measurable_measure_prodMk_left hE_meas)]
    congr 1; ext y; simp only [E, mem_preimage, Set.mem_ofPred_eq, mem_image]
    exact ⟨fun hy ↦ ⟨y - p.2, hy, by abel⟩,
      fun ⟨z, hz, hzy⟩ ↦ by rw [← hzy, add_sub_cancel_left]; exact hz⟩
  exact (show (fun p : ℝ × Euc (Fin n) ↦ μAc p.1 ((p.2 + ·) '' K)) = fun p ↦ ν p E from
    funext fun p ↦ (heval p).symm) ▸ (Measure.measurable_coe hE_meas).comp hν_meas

private lemma ae_iterated_plane_hasNullCubeTwoSkeleton {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (a' b' : Fin n → ℝ) :
    ∀ᵐ α : ℝ ∂volume, ∀ᵐ β : ℝ ∂volume,
      let z := α • goodDirV n + β • goodDirW n
      HasNullCubeTwoSkeleton Ω μ (fun i ↦ z i + a' i) (fun i ↦ z i + b' i) := by
  let v := goodDirV n; let w := goodDirW n
  let T : ℝ → Set (Euc (Fin n)) := fun α ↦ (fun z ↦ α • v + z) '' skeletonSweep a' b' w
  have hT_meas (α : ℝ) : MeasurableSet (T α) := by
    have heq : T α = (fun z ↦ -(α • v) + z) ⁻¹' skeletonSweep a' b' w := by
      ext x; simp [T]
    exact heq ▸ (measurableSet_skeletonSweep a' b' w).preimage
      (continuous_const.add continuous_id).measurable
  have hae_α : ∀ᵐ α : ℝ ∂volume, μ (T α) = 0 := by
    rw [ae_iff]; exact volume_translate_skeletonSweep_measure_ne_zero μ a' b'
  have hskel_sub (α β : ℝ) :
      cubeTwoSkeleton (fun i ↦ (α • v + β • w) i + a' i)
        (fun i ↦ (α • v + β • w) i + b' i) ⊆ T α := by
    rw [← image_add_left_cubeTwoSkeleton]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨β • w + q, mem_skeletonSweep.mpr ⟨β, q, hq, rfl⟩, by abel_nf⟩
  filter_upwards [hae_α] with α hα0
  have hper_i (i : Fin n) : ∀ᵐ β : ℝ ∂volume,
      hyperplaneCollarLimit Ω μ i ((α • v + β • w) i + a' i) (T α) = 0 ∧
      hyperplaneCollarLimit Ω μ i ((α • v + β • w) i + b' i) (T α) = 0 := by
    have hae_s := ae_hyperplaneCollarLimit_eq_zero_of_measure_eq_zero hΩ hμΩ i (hT_meas α) hα0
    have hwi : w i ≠ 0 := goodDirW_ne_zero n i
    let fa : ℝ → ℝ := fun β ↦ (α * v i + a' i) + w i • β
    let fb : ℝ → ℝ := fun β ↦ (α * v i + b' i) + w i • β
    have hqa : QuasiMeasurePreserving fa volume volume :=
      (measurePreserving_add_left volume _).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hwi)
    have hqb : QuasiMeasurePreserving fb volume volume :=
      (measurePreserving_add_left volume _).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure ℝ)) hwi)
    filter_upwards [hqa.ae hae_s, hqb.ae hae_s] with β hβa hβb
    have heqa : (α • v + β • w) i + a' i = fa β := by
      simp [fa, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have heqb : (α • v + β • w) i + b' i = fb β := by
      simp [fb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact ⟨heqa ▸ hβa, heqb ▸ hβb⟩
  filter_upwards [ae_all_iff.mpr hper_i] with β hβ
  exact hasNullCubeTwoSkeleton_iff.mpr fun i ↦
    ⟨measure_mono_null (hskel_sub α β) (hβ i).1, measure_mono_null (hskel_sub α β) (hβ i).2⟩

private noncomputable def goodDirShearEquiv {n : ℕ} (hn : 2 ≤ n) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let v := goodDirV n; let w := goodDirW n
  let Δ : ℝ := v i₀ * w i₁ - v i₁ * w i₀
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr (goodDirV_mul_goodDirW_ne n (by simp [i₀, i₁]))
  refine
    { toFun := fun u j ↦ u i₀ * v j + u i₁ * w j + (if (j : ℕ) < 2 then 0 else u j)
      map_add' := fun u₁ u₂ ↦ by ext j; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun r u ↦ by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
      invFun := fun x j ↦
        let α := (w i₁ * x i₀ - w i₀ * x i₁) / Δ
        let β := (-v i₁ * x i₀ + v i₀ * x i₁) / Δ
        if (j : ℕ) = 0 then α else if (j : ℕ) = 1 then β else x j - α * v j - β * w j
      left_inv := fun u ↦ by
        ext j; have hi₀ : (i₀ : ℕ) = 0 := rfl; have hi₁ : (i₁ : ℕ) = 1 := rfl
        have hα : (w i₁ * (u i₀ * v i₀ + u i₁ * w i₀ + 0) -
            w i₀ * (u i₀ * v i₁ + u i₁ * w i₁ + 0)) / Δ = u i₀ := by
          rw [show w i₁ * (u i₀ * v i₀ + u i₁ * w i₀ + 0) -
              w i₀ * (u i₀ * v i₁ + u i₁ * w i₁ + 0) = u i₀ * Δ by dsimp [Δ]; ring,
            mul_div_cancel_right₀ _ hΔ]
        have hβ : (-v i₁ * (u i₀ * v i₀ + u i₁ * w i₀ + 0) +
            v i₀ * (u i₀ * v i₁ + u i₁ * w i₁ + 0)) / Δ = u i₁ := by
          rw [show -v i₁ * (u i₀ * v i₀ + u i₁ * w i₀ + 0) +
              v i₀ * (u i₀ * v i₁ + u i₁ * w i₁ + 0) = u i₁ * Δ by dsimp [Δ]; ring,
            mul_div_cancel_right₀ _ hΔ]
        simp only [hi₀, hi₁, Nat.ofNat_pos, Nat.one_lt_ofNat, ↓reduceIte]; rw [hα, hβ]
        split_ifs with hj0 hj1 hj2
        · exact congrArg u (Fin.ext (hi₀.trans hj0.symm))
        · exact congrArg u (Fin.ext (hi₁.trans hj1.symm))
        · exact absurd hj2 (by omega)
        · ring
      right_inv := fun x ↦ by
        ext j; have hi₀ : (i₀ : ℕ) = 0 := rfl; have hi₁ : (i₁ : ℕ) = 1 := rfl
        set α := (w i₁ * x i₀ - w i₀ * x i₁) / Δ
        set β := (-v i₁ * x i₀ + v i₀ * x i₁) / Δ
        simp only [hi₀, hi₁, ↓reduceIte, one_ne_zero]
        by_cases hj2 : (j : ℕ) < 2
        · simp only [hj2, ↓reduceIte, add_zero]
          rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj0 | hj1
          · rw [show j = i₀ from Fin.ext hj0]
            have hm : (w i₁ * x i₀ - w i₀ * x i₁) * v i₀ +
                (-v i₁ * x i₀ + v i₀ * x i₁) * w i₀ = x i₀ * Δ := by dsimp [Δ]; ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hm,
              mul_div_cancel_right₀ _ hΔ]
          · rw [show j = i₁ from Fin.ext hj1]
            have hm : (w i₁ * x i₀ - w i₀ * x i₁) * v i₁ +
                (-v i₁ * x i₀ + v i₀ * x i₁) * w i₁ = x i₁ * Δ := by dsimp [Δ]; ring
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, hm,
              mul_div_cancel_right₀ _ hΔ]
        · have hj0 : (j : ℕ) ≠ 0 := by omega
          have hj1 : (j : ℕ) ≠ 1 := by omega
          simp only [hj2, hj0, hj1, ↓reduceIte]; ring }

/-- **Almost-everywhere good hyperplanes and null $2$-skeletons under translation** (Lemma 7.12,
`\label{lem:good_cubes}`). -/
theorem ae_translate_hasNullCubeTwoSkeleton {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (a b : Fin n → ℝ) :
    ∀ᵐ x : Euc (Fin n) ∂volume,
      (∀ i : Fin n, x i + a i ∉ badHyperplaneSetMu Ω μ i ∧
        x i + b i ∉ badHyperplaneSetMu Ω μ i) ∧
      HasNullCubeTwoSkeleton Ω μ (fun i ↦ x i + a i) (fun i ↦ x i + b i) := by
  have hae_hyp : ∀ᵐ x : Euc (Fin n) ∂volume, ∀ i : Fin n,
      x i + a i ∉ badHyperplaneSetMu Ω μ i ∧ x i + b i ∉ badHyperplaneSetMu Ω μ i := by
    rw [ae_all_iff]; intro i; have hN := volume_badHyperplaneSetMu hΩ hμΩ i
    exact (ae_iff.mpr (by
        simpa only [not_not] using volume_preimage_proj_add_eq_zero i (a i) hN)).and
      (ae_iff.mpr (by simpa only [not_not] using volume_preimage_proj_add_eq_zero i (b i) hN))
  by_cases hn : n < 2
  · filter_upwards [hae_hyp] with x hx
    refine ⟨hx, hasNullCubeTwoSkeleton_iff.mpr fun i ↦ ?_⟩
    have hemp : cubeTwoSkeleton (fun j ↦ x j + a j) (fun j ↦ x j + b j) = ∅ := by
      ext y; simp only [mem_cubeTwoSkeleton, mem_empty_iff_false, iff_false, not_and, not_exists]
      intro _ j₁ j₂ hjne; exact absurd (Fin.ext (by omega) : j₁ = j₂) hjne
    simp [hemp]
  · push Not at hn
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hn
    subst hm_eq
    choose N νRep hN_m hN_null _ hν_fin hν_m hν_eq using
      exists_measurable_badHyperplane_superset hΩ hμΩ
    have hae_N : ∀ᵐ x : Euc (Fin (m + 2)) ∂volume, ∀ i : Fin (m + 2),
        x i + a i ∉ N i ∧ x i + b i ∉ N i := by
      rw [ae_all_iff]; intro i
      exact (ae_iff.mpr
          (by simpa only [not_not] using volume_preimage_proj_add_eq_zero i (a i) (hN_null i))).and
        (ae_iff.mpr
          (by simpa only [not_not] using volume_preimage_proj_add_eq_zero i (b i) (hN_null i)))
    have hD_null (i : Fin (m + 2)) (c : ℝ) (hc_side : c = a i ∨ c = b i) :
        (volume : Measure (Euc (Fin (m + 2)))) {x : Euc (Fin (m + 2)) | x i + c ∉ N i ∧
          νRep i (x i + c) ((x + ·) '' cubeTwoSkeleton a b) ≠ 0} = 0 := by
      let D : Set (Euc (Fin (m + 2))) := {x : Euc (Fin (m + 2)) | x i + c ∉ N i ∧
        νRep i (x i + c) ((x + ·) '' cubeTwoSkeleton a b) ≠ 0}
      have hD_m : MeasurableSet D :=
        ((hN_m i).compl.preimage ((EuclideanSpace.proj i).continuous.measurable.add_const c)).inter
          ((measurableSet_singleton (0 : ℝ≥0∞)).compl.preimage
            ((measurable_measure_image_add_left (hν_fin i) (hν_m i)
              (measurableSet_cubeTwoSkeleton a b)).comp
                (((EuclideanSpace.proj i).continuous.measurable.add_const c).prodMk measurable_id)))
      let L := goodDirShearEquiv (n := m + 2) hn
      have hL_cont : Continuous L := L.toLinearMap.continuous_of_finiteDimensional
      have htoLp_mp := PiLp.volume_preserving_toLp (ι := Fin (m + 2))
      rw [← htoLp_mp.map_eq, Measure.map_apply htoLp_mp.measurable hD_m]
      let D' : Set (Fin (m + 2) → ℝ) := (@WithLp.toLp 2 (Fin (m + 2) → ℝ)) ⁻¹' D
      have hD'_m : MeasurableSet D' := hD_m.preimage htoLp_mp.measurable
      suffices hL_null : (volume : Measure (Fin (m + 2) → ℝ)) (L ⁻¹' D') = 0 by
        have hhaar := Measure.addHaar_preimage_linearEquiv
          (μ := (volume : Measure (Fin (m + 2) → ℝ))) L.symm (L ⁻¹' D')
        have hsymm_pre : L.symm ⁻¹' (L ⁻¹' D') = D' := by ext u; simp
        rw [hsymm_pre, hL_null, mul_zero] at hhaar; exact hhaar
      let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0
      let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
      let ψ : (Fin (m + 2) → ℝ) ≃ᵐ ((ℝ × ℝ) × (Fin m → ℝ)) :=
        e0.trans (((MeasurableEquiv.refl ℝ).prodCongr e1).trans
          (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := Fin m → ℝ)).symm)
      have hψ_mp : MeasurePreserving ψ volume volume :=
        ((MeasureTheory.volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ)
            (γ₁ := Fin m → ℝ)).symm.comp ((MeasurePreserving.id volume).prod
          (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0))).comp
          (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0)
      let S_bad : Set ((ℝ × ℝ) × (Fin m → ℝ)) := ψ.symm ⁻¹' (L ⁻¹' D')
      have hS_m : MeasurableSet S_bad :=
        (hD'_m.preimage hL_cont.measurable).preimage hψ_mp.symm.measurable
      rw [← hψ_mp.symm.map_eq,
        Measure.map_apply hψ_mp.symm.measurable (hD'_m.preimage hL_cont.measurable)]
      change (volume.prod volume) S_bad = 0
      rw [Measure.prod_apply_symm hS_m]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_m)).mpr
        (ae_of_all _ fun y ↦ ?_)
      let yVec : Euc (Fin (m + 2)) :=
        WithLp.toLp 2 (fun j : Fin (m + 2) ↦ if hj : (j : ℕ) < 2 then 0 else y ⟨j - 2, by omega⟩)
      have hL_eval (α β : ℝ) :
          WithLp.toLp 2 (L (ψ.symm ((α, β), y))) =
            α • goodDirV (m + 2) + β • goodDirW (m + 2) + yVec := by
        ext j; let u := ψ.symm ((α, β), y)
        have hu_def : u = Fin.insertNth (α := fun _ ↦ ℝ) 0 α
            (Fin.insertNth (α := fun _ ↦ ℝ) 0 β y) := rfl
        have hu0 : u 0 = α := by rw [hu_def, Fin.insertNth_apply_same]
        have hu1 : u 1 = β := by
          rw [hu_def, show (1 : Fin (m + 2)) = Fin.succAbove 0 0 from rfl,
            Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
        have huj : (if (j : ℕ) < 2 then 0 else u j) = yVec j := by
          by_cases hj : (j : ℕ) < 2
          · simp [hj, yVec]
          · obtain ⟨k, rfl⟩ : ∃ k : Fin m, j = Fin.succAbove 0 (Fin.succAbove 0 k) :=
              ⟨⟨j - 2, by omega⟩, Fin.ext (by simp [Fin.succAbove]; omega)⟩
            have huk : u (Fin.succAbove 0 (Fin.succAbove 0 k)) = y k := by
              rw [hu_def, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
            simp only [hj, ↓reduceIte, yVec]
            rw [huk]; exact congrArg y (Fin.ext (by simp))
        change L u j = (α • goodDirV (m + 2) + β • goodDirW (m + 2) + yVec) j
        simp only [L, goodDirShearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          show (⟨0, by omega⟩ : Fin (m + 2)) = 0 from rfl,
          show (⟨1, by omega⟩ : Fin (m + 2)) = 1 from rfl,
          hu0, hu1, huj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change (volume : Measure (ℝ × ℝ)) ((fun x ↦ (x, y)) ⁻¹' S_bad) = 0
      have hSy_m : MeasurableSet ((fun x : ℝ × ℝ ↦ (x, y)) ⁻¹' S_bad) :=
        hS_m.preimage (measurable_id.prodMk measurable_const)
      rw [Measure.volume_eq_prod, Measure.prod_apply hSy_m,
        lintegral_eq_zero_iff (measurable_measure_prodMk_left hSy_m)]
      filter_upwards [ae_iterated_plane_hasNullCubeTwoSkeleton hΩ hμΩ
        (fun k ↦ yVec k + a k) (fun k ↦ yVec k + b k)] with α hα
      refine measure_mono_null (fun β (hmem : ((α, β), y) ∈ S_bad) ↦ ?_) (ae_iff.mp hα)
      intro hβ
      change WithLp.toLp 2 (L (ψ.symm ((α, β), y))) ∈ D at hmem
      rw [hL_eval α β] at hmem
      let x := α • goodDirV (m + 2) + β • goodDirW (m + 2) + yVec
      obtain ⟨hx_notN, hx_ne0⟩ := hmem
      let v := goodDirV (m + 2); let w := goodDirW (m + 2)
      rw [← hν_eq i (x i + c) hx_notN, image_add_left_cubeTwoSkeleton,
        show cubeTwoSkeleton (fun k ↦ x k + a k) (fun k ↦ x k + b k) =
          cubeTwoSkeleton (fun k ↦ (α • v + β • w) k + (yVec k + a k))
            (fun k ↦ (α • v + β • w) k + (yVec k + b k)) by
          congr 1 <;> (ext k; simp [x, v, w, PiLp.add_apply]; ring)] at hx_ne0
      have hbad : hyperplaneCollarLimit Ω μ i (x i + c)
          (cubeTwoSkeleton (fun k ↦ (α • v + β • w) k + (yVec k + a k))
            (fun k ↦ (α • v + β • w) k + (yVec k + b k))) = 0 := by
        rcases hc_side with rfl | rfl
        · exact (show x i + a i = (α • v + β • w) i + (yVec i + a i) by
            simp [x, v, w, PiLp.add_apply]; ring) ▸ ((hasNullCubeTwoSkeleton_iff.mp hβ) i).1
        · exact (show x i + b i = (α • v + β • w) i + (yVec i + b i) by
            simp [x, v, w, PiLp.add_apply]; ring) ▸ ((hasNullCubeTwoSkeleton_iff.mp hβ) i).2
      exact hx_ne0 hbad
    have hae_D : ∀ᵐ x : Euc (Fin (m + 2)) ∂volume, ∀ i : Fin (m + 2),
        (x i + a i ∉ N i → νRep i (x i + a i) ((x + ·) '' cubeTwoSkeleton a b) = 0) ∧
        (x i + b i ∉ N i → νRep i (x i + b i) ((x + ·) '' cubeTwoSkeleton a b) = 0) := by
      rw [ae_all_iff]; intro i
      have ha0 : ∀ᵐ x : Euc (Fin (m + 2)) ∂volume, ¬ (x i + a i ∉ N i ∧
          νRep i (x i + a i) ((x + ·) '' cubeTwoSkeleton a b) ≠ 0) :=
        ae_iff.mpr (by simpa only [not_not] using hD_null i (a i) (Or.inl rfl))
      have hb0 : ∀ᵐ x : Euc (Fin (m + 2)) ∂volume, ¬ (x i + b i ∉ N i ∧
          νRep i (x i + b i) ((x + ·) '' cubeTwoSkeleton a b) ≠ 0) :=
        ae_iff.mpr (by simpa only [not_not] using hD_null i (b i) (Or.inr rfl))
      filter_upwards [ha0, hb0] with x hxa hxb
      exact ⟨fun hnot ↦ by_contra fun hne ↦ hxa ⟨hnot, hne⟩,
        fun hnot ↦ by_contra fun hne ↦ hxb ⟨hnot, hne⟩⟩
    filter_upwards [hae_hyp, hae_N, hae_D] with x hx hxN hxD
    refine ⟨hx, hasNullCubeTwoSkeleton_iff.mpr fun i ↦ ?_⟩
    rw [← image_add_left_cubeTwoSkeleton, hν_eq i (x i + a i) (hxN i).1,
      hν_eq i (x i + b i) (hxN i).2]
    exact ⟨(hxD i).1 (hxN i).1, (hxD i).2 (hxN i).2⟩

end GenericGoodCubes

end Papers.arxiv_2410_09214
