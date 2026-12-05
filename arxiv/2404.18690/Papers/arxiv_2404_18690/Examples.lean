module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yali Zheng, Yingqing Xiao, "On the
   spectrality of a class of Moran measures", arXiv:2404.18690,
   https://arxiv.org/abs/2404.18690. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18690.Defs
public import Papers.arxiv_2404_18690.Preliminaries
public import Papers.arxiv_2404_18690.Estimates
public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Analysis.Fourier.SpectralMeasure.PairMeasure
public import PaperLib.MeasureTheory.Integral.PeriodicCube

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Examples 4.1, 4.3, and Unit-Cube Tiling-Set Uniqueness

Formalizes the concrete examples and tiling-set uniqueness results from Section 4 of Yali Zheng
and Yingqing Xiao, *"On the spectrality of a class of Moran measures"* (`arXiv:2404.18690`),
entirely under standard Lean axioms:

1. **Elementary Parseval non-uniformity obstruction and Example 4.1**:
   `not_isSpectralMeasure_of_density_two_constants`, explicit identification of
   `moranMeasure ex41P ex41D` as `volume.withDensity ex41Density`, and
   `example4_1_not_isSpectralMeasure`.
2. **Example 4.3**: `example4_3_isSpectralMeasure` proving spectrality for
   every $k > 0$ via Hadamard-tower spectrality and a uniform tail lower bound.
3. **Unit-cube `[0, 1]` tiling-set uniqueness (for Example 4.5)**: counterexample
   `counterexample_example4_5_unique_tiling_unnormalized` without the normalization $0 \in T$,
   and the repaired uniqueness theorem `tilesSpaceBy_unitCube_eq_zLattice_of_zero_mem`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace BigOperators Pointwise

namespace Papers.arxiv_2404_18690

/-! ### 0. Volume Preservation for `vec1` -/

private lemma vec1_coord (x : EuclideanSpace ℝ (Fin 1)) : vec1 (x 0) = x := by
  rw [← vec1Equiv_apply, ← vec1Equiv_symm_apply]
  exact vec1Equiv.apply_symm_apply x

private lemma measurePreserving_vec1 :
    MeasurePreserving vec1 (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm
  have hcomp := h2.comp h1
  have hfn : ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm) = vec1 := by
    funext x; ext i; simp [vec1_apply]
  rwa [hfn] at hcomp

private lemma measurableEmbedding_vec1 : MeasurableEmbedding vec1 := by
  have hfn : (vec1Equiv.toHomeomorph.toMeasurableEquiv : ℝ → EuclideanSpace ℝ (Fin 1)) = vec1 :=
    funext fun x ↦ vec1Equiv_apply x
  rw [← hfn]
  exact vec1Equiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding

private lemma measurableSet_vec1_image {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet (vec1 '' s) := by
  have himg : vec1 '' s = vec1Equiv.symm ⁻¹' s := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, vec1Equiv_symm_apply]
    exact ⟨fun ⟨t, ht, htx⟩ ↦ by simpa [← htx] using ht, fun hx ↦ ⟨x 0, hx, vec1_coord x⟩⟩
  rw [himg]
  exact hs.preimage vec1Equiv.symm.continuous.measurable

private lemma volume_vec1_image_of_measurableSet {s : Set ℝ} (hs : MeasurableSet s) :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (vec1 '' s) = (volume : Measure ℝ) s := by
  rw [← measurePreserving_vec1.map_eq,
    Measure.map_apply measurable_vec1 (measurableSet_vec1_image hs),
    Set.preimage_image_eq s vec1_injective]

private lemma setIntegral_vec1_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (g : EuclideanSpace ℝ (Fin 1) → E) :
    ∫ x in vec1 '' s, g x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))) =
      ∫ t in s, g (vec1 t) ∂(volume : Measure ℝ) := by
  rw [← measurePreserving_vec1.map_eq, measurableEmbedding_vec1.setIntegral_map,
    Set.preimage_image_eq s vec1_injective]

/-! ### 1. Elementary Parseval Non-Uniformity Obstruction and Example 4.1 -/

/-- Elementary Parseval density-uniformity obstruction: if a measure $\mu = f \, dx$ on
$\mathbb{R}$ takes two distinct positive constant values $c_1 \ne c_2$ on equal-length intervals
$[a, a + \delta)$ and $[b, b + \delta)$, then $\mu$ is not a spectral measure. -/
theorem not_isSpectralMeasure_of_density_two_constants
    {μ : Measure (EuclideanSpace ℝ (Fin 1))} {f : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞}
    (hf : Measurable f) (hμ : μ = volume.withDensity f)
    {a b δ c₁ c₂ : ℝ} (hδ : 0 < δ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hne : c₁ ≠ c₂)
    (h₁ : ∀ x ∈ vec1 '' Set.Ico a (a + δ), f x = ENNReal.ofReal c₁)
    (h₂ : ∀ x ∈ vec1 '' Set.Ico b (b + δ), f x = ENNReal.ofReal c₂) :
    ¬ IsSpectralMeasure μ := by
  rintro ⟨Λ, hsp⟩
  have hprob : IsProbabilityMeasure μ := hsp.isProbabilityMeasure
  obtain ⟨bΛ, hbΛ⟩ := (isSpectralPair_iff_exists_hilbertBasis μ Λ).mp hsp
  have hlt_top : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), f x < ⊤ := by
    refine ae_lt_top hf ?_
    have h1 : (∫⁻ x, f x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1)))) = μ Set.univ := by
      rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, measure_univ]
    exact ENNReal.one_ne_top
  let mkLp : ∀ (t c : ℝ), 0 < c → Lp ℂ 2 μ := fun t c _ ↦
    let s := vec1 '' Set.Ico t (t + δ)
    let φ : EuclideanSpace ℝ (Fin 1) → ℂ := s.indicator (fun _ ↦ (c⁻¹ : ℂ))
    have hs : MeasurableSet s := measurableSet_vec1_image measurableSet_Ico
    have hmem : MemLp φ 2 μ :=
      MemLp.of_bound (measurable_const.indicator hs).aestronglyMeasurable |c⁻¹|
        (ae_of_all μ fun x ↦ by
          by_cases hx : x ∈ s
          · simp [φ, hx, Complex.norm_real]
          · simp [φ, hx])
    hmem.toLp φ
  have hnorm_sq : ∀ (t c : ℝ) (hc : 0 < c),
      (∀ x ∈ vec1 '' Set.Ico t (t + δ), f x = ENNReal.ofReal c) →
      ‖mkLp t c hc‖ ^ 2 = δ / c := fun t c hc ht ↦ by
    set s := vec1 '' Set.Ico t (t + δ)
    have hs : MeasurableSet s := measurableSet_vec1_image measurableSet_Ico
    let φ : EuclideanSpace ℝ (Fin 1) → ℂ := s.indicator (fun _ ↦ (c⁻¹ : ℂ))
    have hcoe : (mkLp t c hc : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[μ] φ := MemLp.coeFn_toLp _
    have hinner : ⟪mkLp t c hc, mkLp t c hc⟫_ℂ = ((δ / c : ℝ) : ℂ) := by
      rw [L2.inner_def]
      have hae : (fun x ↦ ⟪(mkLp t c hc : EuclideanSpace ℝ (Fin 1) → ℂ) x,
          (mkLp t c hc : EuclideanSpace ℝ (Fin 1) → ℂ) x⟫_ℂ) =ᵐ[μ]
          fun x ↦ s.indicator (fun _ ↦ ((c⁻¹ * c⁻¹ : ℝ) : ℂ)) x := by
        filter_upwards [hcoe] with x hx
        rw [hx, RCLike.inner_apply]
        by_cases hxs : x ∈ s <;> simp [φ, hxs]
      rw [integral_congr_ae hae, hμ, integral_withDensity_eq_integral_toReal_smul hf hlt_top]
      have heq : (fun x ↦ (f x).toReal • s.indicator (fun _ ↦ ((c⁻¹ * c⁻¹ : ℝ) : ℂ)) x) =
          s.indicator (fun _ ↦ ((c⁻¹ : ℝ) : ℂ)) := by
        ext x
        by_cases hxs : x ∈ s
        · simp only [Set.indicator_of_mem hxs, ht x hxs, ENNReal.toReal_ofReal hc.le,
            Complex.real_smul]
          push_cast
          field_simp [hc.ne']
        · simp [hxs]
      rw [heq, integral_indicator hs, setIntegral_const, Complex.real_smul,
        Measure.real_def, volume_vec1_image_of_measurableSet measurableSet_Ico,
        Real.volume_Ico, ENNReal.toReal_ofReal (by linarith : 0 ≤ t + δ - t),
        show t + δ - t = δ by ring]
      push_cast; ring
    have hsq : ((‖mkLp t c hc‖ ^ 2 : ℝ) : ℂ) = ⟪mkLp t c hc, mkLp t c hc⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    exact Complex.ofReal_injective (hsq.trans hinner)
  have hinner_exp : ∀ (t c : ℝ) (hc : 0 < c),
      (∀ x ∈ vec1 '' Set.Ico t (t + δ), f x = ENNReal.ofReal c) →
      ∀ l : EuclideanSpace ℝ (Fin 1),
      ⟪expCharLp μ l, mkLp t c hc⟫_ℂ =
        ∫ u in Set.Ico t (t + δ), star (expChar l (vec1 u)) ∂(volume : Measure ℝ) := by
    intro t c hc ht l
    set s := vec1 '' Set.Ico t (t + δ)
    have hs : MeasurableSet s := measurableSet_vec1_image measurableSet_Ico
    let φ : EuclideanSpace ℝ (Fin 1) → ℂ := s.indicator (fun _ ↦ (c⁻¹ : ℂ))
    have hcoe : (mkLp t c hc : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[μ] φ := MemLp.coeFn_toLp _
    rw [L2.inner_def]
    have hae : (fun x ↦ ⟪(expCharLp μ l : EuclideanSpace ℝ (Fin 1) → ℂ) x,
        (mkLp t c hc : EuclideanSpace ℝ (Fin 1) → ℂ) x⟫_ℂ) =ᵐ[μ]
        fun x ↦ s.indicator (fun y ↦ ((c⁻¹ : ℝ) : ℂ) * star (expChar l y)) x := by
      filter_upwards [expCharLp_ae_eq μ l, hcoe] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, ← Complex.star_def]
      by_cases hxs : x ∈ s <;> simp [φ, hxs]
    rw [integral_congr_ae hae, hμ, integral_withDensity_eq_integral_toReal_smul hf hlt_top]
    have heq : (fun x ↦ (f x).toReal •
          s.indicator (fun y ↦ ((c⁻¹ : ℝ) : ℂ) * star (expChar l y)) x) =
        s.indicator (fun y ↦ star (expChar l y)) := by
      ext x
      by_cases hxs : x ∈ s
      · simp only [Set.indicator_of_mem hxs, ht x hxs, ENNReal.toReal_ofReal hc.le,
          Complex.real_smul]
        rw [← mul_assoc]
        have hcc : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
          push_cast; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne')
        rw [hcc, one_mul]
      · simp [hxs]
    rw [heq, integral_indicator hs, setIntegral_vec1_image]
  set g₁ := mkLp a c₁ hc₁
  set g₂ := mkLp b c₂ hc₂
  have hinner_eq : ∀ l : Λ, ‖⟪bΛ l, g₁⟫_ℂ‖ ^ 2 = ‖⟪bΛ l, g₂⟫_ℂ‖ ^ 2 := fun l ↦ by
    rw [hbΛ l, hinner_exp a c₁ hc₁ h₁ l.1, hinner_exp b c₂ hc₂ h₂ l.1]
    have htrans : ∫ u in Set.Ico b (b + δ), star (expChar l.1 (vec1 u)) ∂(volume : Measure ℝ) =
        star (expChar l.1 (vec1 (b - a))) *
          ∫ u in Set.Ico a (a + δ), star (expChar l.1 (vec1 u)) ∂(volume : Measure ℝ) := by
      have hpre : (fun u : ℝ ↦ u + (b - a)) ⁻¹' Set.Ico b (b + δ) = Set.Ico a (a + δ) := by
        ext u; simp only [Set.mem_preimage, Set.mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
          constructor <;> linarith
      have hmp : MeasurePreserving (fun u : ℝ ↦ u + (b - a)) (volume : Measure ℝ) volume :=
        measurePreserving_add_right volume (b - a)
      have hemb : MeasurableEmbedding (fun u : ℝ ↦ u + (b - a)) :=
        measurableEmbedding_addRight (b - a)
      conv_lhs => rw [← hmp.map_eq]
      rw [hemb.setIntegral_map, hpre]
      have hfac : ∀ u : ℝ, star (expChar l.1 (vec1 (u + (b - a)))) =
          star (expChar l.1 (vec1 (b - a))) * star (expChar l.1 (vec1 u)) := fun u ↦ by
        rw [vec1_add, expChar_add_right, star_mul]
      simp_rw [hfac, integral_const_mul]
    rw [htrans, norm_mul, norm_star, norm_expChar, one_mul]
  have hparseval_one : ∀ g : Lp ℂ 2 μ, ‖g‖ ^ 2 = ∑' l : Λ, ‖⟪bΛ l, g⟫_ℂ‖ ^ 2 := fun g ↦ by
    have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (bΛ.repr g)
    rw [h2, Real.rpow_two, bΛ.repr.norm_map] at h
    rw [h]; congr 1; ext l
    rw [Real.rpow_two, bΛ.repr_apply_apply]
  have hparseval : ‖g₁‖ ^ 2 = ‖g₂‖ ^ 2 := by
    rw [hparseval_one g₁, hparseval_one g₂]
    congr 1; ext l; exact hinner_eq l
  rw [hnorm_sq a c₁ hc₁ h₁, hnorm_sq b c₂ hc₂ h₂] at hparseval
  have heq : c₁⁻¹ = c₂⁻¹ := mul_left_cancel₀ hδ.ne' (by simpa [div_eq_mul_inv] using hparseval)
  exact hne (inv_injective heq)

/-- Scaling sequence $p_n = 2$ for Example 4.1 (`\label{ex 5.3}`, `main.tex:796`). -/
def ex41P (_ : ℕ) : ℤ := 2

@[simp] lemma ex41P_apply (n : ℕ) : ex41P n = 2 := by rfl

/-- Digit sequence $\mathcal{D}_0 = \{0,1,2\}$, $\mathcal{D}_1 = \{0,5,6\}$,
$\mathcal{D}_n = \{0,3\}$ ($n \ge 2$) for Example 4.1 (`\label{ex 5.3}`, `main.tex:796`). -/
def ex41D : ℕ → Finset ℤ
  | 0 => {0, 1, 2}
  | 1 => {0, 5, 6}
  | _ + 2 => {0, 3}

@[simp] lemma ex41D_zero : ex41D 0 = {0, 1, 2} := by rfl
@[simp] lemma ex41D_one : ex41D 1 = {0, 5, 6} := by rfl
@[simp] lemma ex41D_add_two (n : ℕ) : ex41D (n + 2) = {0, 3} := by rfl

/-- Explicit piecewise-constant Lebesgue density of the Moran measure in Example 4.1
(`main.tex:805`). -/
def ex41Density (x : EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  if x 0 ∈ Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (3 / 4) 1 ∪ Set.Ico 3 (13 / 4) then
    ENNReal.ofReal (4 / 27)
  else if x 0 ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) ∪ Set.Ico 1 (3 / 2) ∪ Set.Ico (11 / 4) 3 then
    ENNReal.ofReal (8 / 27)
  else if x 0 ∈ Set.Ico (3 / 2 : ℝ) (11 / 4) then
    ENNReal.ofReal (4 / 9)
  else 0

lemma ex41Density_def (x : EuclideanSpace ℝ (Fin 1)) :
    ex41Density x =
      if x 0 ∈ Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (3 / 4) 1 ∪ Set.Ico 3 (13 / 4) then
        ENNReal.ofReal (4 / 27)
      else if x 0 ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) ∪ Set.Ico 1 (3 / 2) ∪ Set.Ico (11 / 4) 3 then
        ENNReal.ofReal (8 / 27)
      else if x 0 ∈ Set.Ico (3 / 2 : ℝ) (11 / 4) then
        ENNReal.ofReal (4 / 9)
      else 0 := by rfl

private lemma measurable_ex41Density : Measurable ex41Density := by
  have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
  have hm1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) |
      x 0 ∈ Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (3 / 4) 1 ∪ Set.Ico 3 (13 / 4)} :=
    ((measurableSet_Ico.union measurableSet_Ico).union measurableSet_Ico).preimage hproj
  have hm2 : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) |
      x 0 ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) ∪ Set.Ico 1 (3 / 2) ∪ Set.Ico (11 / 4) 3} :=
    ((measurableSet_Ico.union measurableSet_Ico).union measurableSet_Ico).preimage hproj
  have hm3 : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (3 / 2 : ℝ) (11 / 4)} :=
    measurableSet_Ico.preimage hproj
  exact Measurable.ite hm1 measurable_const
    (Measurable.ite hm2 measurable_const (Measurable.ite hm3 measurable_const measurable_const))

private lemma ex41Density_eq_4_27 {t : ℝ}
    (ht : t ∈ Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (3 / 4) 1 ∪ Set.Ico 3 (13 / 4)) :
    ex41Density (vec1 t) = ENNReal.ofReal (4 / 27) := by
  rw [ex41Density_def, vec1_apply]
  simp only [ht, ↓reduceIte]

private lemma ex41Density_eq_8_27 {t : ℝ}
    (ht : t ∈ Set.Ico (1 / 2 : ℝ) (3 / 4) ∪ Set.Ico 1 (3 / 2) ∪ Set.Ico (11 / 4) 3) :
    ex41Density (vec1 t) = ENNReal.ofReal (8 / 27) := by
  have hnot1 : t ∉ Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (3 / 4) 1 ∪ Set.Ico 3 (13 / 4) := by
    simp only [Set.mem_union, Set.mem_Ico] at ht ⊢
    rcases ht with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;>
      rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) <;> linarith
  rw [ex41Density_def, vec1_apply]
  simp only [hnot1, ht, ↓reduceIte]

private lemma ex41Density_eq_4_9 {t : ℝ} (ht : t ∈ Set.Ico (3 / 2 : ℝ) (11 / 4)) :
    ex41Density (vec1 t) = ENNReal.ofReal (4 / 9) := by
  have hnot1 : t ∉ Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (3 / 4) 1 ∪ Set.Ico 3 (13 / 4) := by
    rcases ht with ⟨h1, h2⟩
    simp only [Set.mem_union, Set.mem_Ico]
    rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) <;> linarith
  have hnot2 : t ∉ Set.Ico (1 / 2 : ℝ) (3 / 4) ∪ Set.Ico 1 (3 / 2) ∪ Set.Ico (11 / 4) 3 := by
    rcases ht with ⟨h1, h2⟩
    simp only [Set.mem_union, Set.mem_Ico]
    rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) <;> linarith
  rw [ex41Density_def, vec1_apply]
  simp only [hnot1, hnot2, ht, ↓reduceIte]

private lemma ex41Density_eq_zero {t : ℝ} (ht : t < 0 ∨ 13 / 4 ≤ t) :
    ex41Density (vec1 t) = 0 := by
  have hnot1 : t ∉ Set.Ico (0 : ℝ) (1 / 2) ∪ Set.Ico (3 / 4) 1 ∪ Set.Ico 3 (13 / 4) := by
    simp only [Set.mem_union, Set.mem_Ico]
    rcases ht with h | h <;> rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) <;> linarith
  have hnot2 : t ∉ Set.Ico (1 / 2 : ℝ) (3 / 4) ∪ Set.Ico 1 (3 / 2) ∪ Set.Ico (11 / 4) 3 := by
    simp only [Set.mem_union, Set.mem_Ico]
    rcases ht with h | h <;> rintro ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) <;> linarith
  have hnot3 : t ∉ Set.Ico (3 / 2 : ℝ) (11 / 4) := by
    simp only [Set.mem_Ico]
    rcases ht with h | h <;> rintro ⟨a, b⟩ <;> linarith
  rw [ex41Density_def, vec1_apply]
  simp only [hnot1, hnot2, hnot3, ↓reduceIte]

private lemma scaleProd_ex41P (n : ℕ) : scaleProd ex41P n = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [scaleProd_succ, ih, ex41P_apply, pow_succ]

private lemma ex41_bounds :
    (∀ k, 2 ≤ |ex41P k|) ∧ (∀ k, (ex41D k).Nonempty) ∧
      (∀ k, ∀ d ∈ ex41D k, |(d : ℝ)| / |(ex41P k : ℝ)| ≤ 3) := by
  refine ⟨fun _ ↦ by simp, fun k ↦ ?_, fun k d hd ↦ ?_⟩
  · match k with
    | 0 => simp
    | 1 => simp
    | _ + 2 => simp
  · rw [ex41P_apply]
    match k with
    | 0 =>
      simp only [ex41D_zero, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> norm_num
    | 1 =>
      simp only [ex41D_one, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> norm_num
    | _ + 2 =>
      simp only [ex41D_add_two, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> norm_num

private lemma telescoping_one_add_exp_prod (c : ℂ) (m : ℕ) :
    (1 - Complex.exp (c / (2 : ℂ) ^ m)) *
      ∏ j ∈ Finset.range m, (1 + Complex.exp (c / (2 : ℂ) ^ (j + 1))) = 1 - Complex.exp c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hsq : (1 - Complex.exp (c / (2 : ℂ) ^ (m + 1))) *
        (1 + Complex.exp (c / (2 : ℂ) ^ (m + 1))) = 1 - Complex.exp (c / (2 : ℂ) ^ m) := by
      have hadd : c / (2 : ℂ) ^ (m + 1) + c / (2 : ℂ) ^ (m + 1) = c / (2 : ℂ) ^ m := by
        rw [pow_succ]; field_simp; ring
      calc (1 - Complex.exp (c / (2 : ℂ) ^ (m + 1))) * (1 + Complex.exp (c / (2 : ℂ) ^ (m + 1)))
          = 1 - Complex.exp (c / (2 : ℂ) ^ (m + 1)) * Complex.exp (c / (2 : ℂ) ^ (m + 1)) := by ring
        _ = 1 - Complex.exp (c / (2 : ℂ) ^ m) := by rw [← Complex.exp_add, hadd]
    calc (1 - Complex.exp (c / (2 : ℂ) ^ (m + 1))) *
          ((∏ j ∈ Finset.range m, (1 + Complex.exp (c / (2 : ℂ) ^ (j + 1)))) *
            (1 + Complex.exp (c / (2 : ℂ) ^ (m + 1))))
        = ((1 - Complex.exp (c / (2 : ℂ) ^ (m + 1))) *
            (1 + Complex.exp (c / (2 : ℂ) ^ (m + 1)))) *
            ∏ j ∈ Finset.range m, (1 + Complex.exp (c / (2 : ℂ) ^ (j + 1))) := by ring
      _ = (1 - Complex.exp (c / (2 : ℂ) ^ m)) *
            ∏ j ∈ Finset.range m, (1 + Complex.exp (c / (2 : ℂ) ^ (j + 1))) := by rw [hsq]
      _ = 1 - Complex.exp c := ih

private lemma tendsto_prod_half_one_add_exp (c : ℂ) (hc : c ≠ 0) :
    Tendsto (fun m ↦ ∏ j ∈ Finset.range m, ((1 + Complex.exp (c / (2 : ℂ) ^ (j + 1))) / 2))
      atTop (𝓝 ((Complex.exp c - 1) / c)) := by
  have hpow0 : Tendsto (fun m : ℕ ↦ c / (2 : ℂ) ^ m) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmul : Tendsto (fun m : ℕ ↦ ‖c‖ * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using hnorm.const_mul ‖c‖
    refine hmul.congr fun m ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_ofNat, one_div, inv_pow, div_eq_mul_inv]
  have hderiv : Tendsto (fun z : ℂ ↦ (Complex.exp z - 1) / z) (𝓝[≠] 0) (𝓝 1) := by
    have h0 : Tendsto (fun t : ℂ ↦ t⁻¹ * (Complex.exp t - 1)) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope_def_field, Complex.exp_zero] using (Complex.hasDerivAt_exp 0).tendsto_slope_zero
    exact h0.congr fun t ↦ (div_eq_inv_mul (Complex.exp t - 1) t).symm
  have hne : ∀ m : ℕ, c / (2 : ℂ) ^ m ≠ 0 := fun m ↦
    div_ne_zero hc (pow_ne_zero m (by norm_num))
  have hcomp : Tendsto (fun m : ℕ ↦ (Complex.exp (c / (2 : ℂ) ^ m) - 1) / (c / (2 : ℂ) ^ m))
      atTop (𝓝 1) :=
    hderiv.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0
      (Eventually.of_forall hne))
  have hden : Tendsto (fun m : ℕ ↦ (2 : ℂ) ^ m * (1 - Complex.exp (c / (2 : ℂ) ^ m)))
      atTop (𝓝 (-c)) := by
    have hmul := hcomp.const_mul (-c)
    rw [mul_one] at hmul
    refine hmul.congr fun m ↦ ?_
    have h2 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [hc, h2]; ring
  have hquot : Tendsto (fun m : ℕ ↦ (1 - Complex.exp c) /
      ((2 : ℂ) ^ m * (1 - Complex.exp (c / (2 : ℂ) ^ m)))) atTop (𝓝 ((1 - Complex.exp c) / (-c))) :=
    tendsto_const_nhds.div hden (neg_ne_zero.mpr hc)
  have hlim_eq : (1 - Complex.exp c) / (-c) = (Complex.exp c - 1) / c := by
    rw [div_neg, ← neg_div]; congr 1; ring
  rw [hlim_eq] at hquot
  have hev : ∀ᶠ m : ℕ in atTop, (2 : ℂ) ^ m * (1 - Complex.exp (c / (2 : ℂ) ^ m)) ≠ 0 :=
    hden.eventually_ne (neg_ne_zero.mpr hc)
  refine hquot.congr' ?_
  filter_upwards [hev] with m hm
  have hprod : ∏ j ∈ Finset.range m, ((1 + Complex.exp (c / (2 : ℂ) ^ (j + 1))) / 2) =
      (∏ j ∈ Finset.range m, (1 + Complex.exp (c / (2 : ℂ) ^ (j + 1)))) / (2 : ℂ) ^ m := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
  rw [hprod, div_eq_iff hm]
  have h2 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  calc (1 - Complex.exp c)
      = (1 - Complex.exp (c / (2 : ℂ) ^ m)) *
          ∏ j ∈ Finset.range m, (1 + Complex.exp (c / (2 : ℂ) ^ (j + 1))) :=
        (telescoping_one_add_exp_prod c m).symm
    _ = ((∏ j ∈ Finset.range m, (1 + Complex.exp (c / (2 : ℂ) ^ (j + 1)))) / (2 : ℂ) ^ m) *
          ((2 : ℂ) ^ m * (1 - Complex.exp (c / (2 : ℂ) ^ m))) := by
        field_simp [h2]

private lemma fourierMeasure_uniform_interval (a b ξ : ℝ) (hab : a ≤ b) :
    ∫ t in Set.Ico a b, expChar (vec1 ξ) (vec1 t) ∂(volume : Measure ℝ) =
      if ξ = 0 then ((b - a : ℝ) : ℂ)
      else (Complex.exp (-(2 * Real.pi * Complex.I) * (ξ : ℂ) * (b : ℂ)) -
        Complex.exp (-(2 * Real.pi * Complex.I) * (ξ : ℂ) * (a : ℂ))) /
        (-(2 * Real.pi * Complex.I) * (ξ : ℂ)) := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  split_ifs with hξ
  · subst hξ
    simp only [vec1_zero, expChar_zero_left, intervalIntegral.integral_const, Complex.real_smul,
      mul_one]
  · have hcoeff : (-(2 * Real.pi * Complex.I) * (ξ : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hξ]
    have hcongr : ∀ t : ℝ, expChar (vec1 ξ) (vec1 t) =
        Complex.exp ((-(2 * Real.pi * Complex.I) * (ξ : ℂ)) * (t : ℂ)) := fun t ↦ by
      rw [expChar_vec1]; push_cast; ring
    simp_rw [hcongr]
    exact integral_exp_mul_complex hcoeff

private lemma fourierMeasure_moranTail_ex41 (ξ : ℝ) :
    fourierMeasure (moranTail ex41P ex41D 2) (vec1 ξ) =
      ((4 / 3 : ℝ) : ℂ) *
        ∫ t in Set.Ico (0 : ℝ) (3 / 4), expChar (vec1 ξ) (vec1 t) ∂(volume : Measure ℝ) := by
  obtain ⟨hp, hD, hbd⟩ := ex41_bounds
  have ht := tendsto_prod_maskPoly_moranTail hp hD (by norm_num) hbd 2 ξ
  rw [fourierMeasure_uniform_interval 0 (3 / 4) ξ (by norm_num)]
  split_ifs with hξ
  · subst hξ
    have hprob := isProbabilityMeasure_moranTail hp hD (by norm_num) hbd 2
    rw [vec1_zero, fourierMeasure_zero_eq_one]
    push_cast; norm_num
  · set c : ℂ := -(2 * Real.pi * Complex.I) * (ξ : ℂ) * ((3 / 4 : ℝ) : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, hξ, not_or]
      norm_num
    have hlim := tendsto_prod_half_one_add_exp c hc
    have hmatch : ∀ m : ℕ,
        ∏ j ∈ Finset.range m,
          maskPoly (ex41D (2 + j)) (ξ / (scaleProd ex41P (2 + j + 1) : ℝ)) =
        ∏ j ∈ Finset.range m, ((1 + Complex.exp (c / (2 : ℂ) ^ (j + 1))) / 2) := fun m ↦ by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hDj : ex41D (2 + j) = {0, 3} := by rw [add_comm 2 j]; exact ex41D_add_two j
      rw [hDj, maskPoly_def, Finset.card_pair (by norm_num : (0 : ℤ) ≠ 3),
        Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 3), scaleProd_ex41P]
      simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Nat.cast_ofNat, inv_mul_eq_div]
      congr 2
      have h2j : (2 : ℂ) ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) (by norm_num)
      simp only [c]
      push_cast
      rw [show (2 : ℂ) ^ (2 + j + 1) = (4 : ℂ) * (2 : ℂ) ^ (j + 1) by
        rw [show 2 + j + 1 = (j + 1) + 2 by omega, pow_add]; norm_num; ring]
      field_simp [h2j]
    have heq := tendsto_nhds_unique ht (hlim.congr fun m ↦ (hmatch m).symm)
    rw [heq]
    have hcoeff : (-(2 * Real.pi * Complex.I) * (ξ : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hξ]
    simp only [c, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast
    field_simp [hcoeff]

private lemma ind_Ico_pos {t a b : ℝ} (h1 : a ≤ t) (h2 : t < b) :
    (if t ∈ Set.Ico a b then (1 : ℝ) else 0) = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h

private lemma ind_Ico_lt {t a b : ℝ} (h : t < a) :
    (if t ∈ Set.Ico a b then (1 : ℝ) else 0) = 0 :=
  ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ by linarith

private lemma ind_Ico_ge {t a b : ℝ} (h : b ≤ t) :
    (if t ∈ Set.Ico a b then (1 : ℝ) else 0) = 0 :=
  ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ by linarith

private lemma ex41Density_toReal_eq_sum (t : ℝ) :
    (ex41Density (vec1 t)).toReal =
      (4 / 27 : ℝ) *
        ((if t ∈ Set.Ico (0 : ℝ) (3 / 4) then (1 : ℝ) else 0) +
         (if t ∈ Set.Ico (1 / 2 : ℝ) (5 / 4) then 1 else 0) +
         (if t ∈ Set.Ico (1 : ℝ) (7 / 4) then 1 else 0) +
         (if t ∈ Set.Ico (5 / 4 : ℝ) 2 then 1 else 0) +
         (if t ∈ Set.Ico (3 / 2 : ℝ) (9 / 4) then 1 else 0) +
         (if t ∈ Set.Ico (7 / 4 : ℝ) (5 / 2) then 1 else 0) +
         (if t ∈ Set.Ico (2 : ℝ) (11 / 4) then 1 else 0) +
         (if t ∈ Set.Ico (9 / 4 : ℝ) 3 then 1 else 0) +
         (if t ∈ Set.Ico (5 / 2 : ℝ) (13 / 4) then 1 else 0)) := by
  by_cases h0 : t < 0
  · rw [ex41Density_eq_zero (Or.inl h0), ind_Ico_lt h0, ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith)]
    norm_num
  by_cases h1 : t < 1 / 2
  · rw [ex41Density_eq_4_27 (Or.inl (Or.inl ⟨by linarith, h1⟩)),
      ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_pos (by linarith) (by linarith), ind_Ico_lt h1, ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith)]
    norm_num
  by_cases h2 : t < 3 / 4
  · rw [ex41Density_eq_8_27 (Or.inl (Or.inl ⟨by linarith, h2⟩)),
      ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_pos (by linarith) h2, ind_Ico_pos (by linarith) (by linarith),
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith)]
    norm_num
  by_cases h3 : t < 1
  · rw [ex41Density_eq_4_27 (Or.inl (Or.inr ⟨by linarith, h3⟩)),
      ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_pos (by linarith) (by linarith), ind_Ico_lt h3,
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith)]
    norm_num
  by_cases h4 : t < 5 / 4
  · rw [ex41Density_eq_8_27 (Or.inl (Or.inr ⟨by linarith, by linarith⟩)),
      ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_pos (by linarith) h4,
      ind_Ico_pos (by linarith) (by linarith), ind_Ico_lt h4, ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith)]
    norm_num
  by_cases h5 : t < 3 / 2
  · rw [ex41Density_eq_8_27 (Or.inl (Or.inr ⟨by linarith, h5⟩)),
      ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_pos (by linarith) (by linarith), ind_Ico_pos (by linarith) (by linarith),
      ind_Ico_lt h5, ind_Ico_lt (by linarith), ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith), ind_Ico_lt (by linarith)]
    norm_num
  by_cases h6 : t < 7 / 4
  · rw [ex41Density_eq_4_9 ⟨by linarith, by linarith⟩, ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_pos (by linarith) h6,
      ind_Ico_pos (by linarith) (by linarith), ind_Ico_pos (by linarith) (by linarith),
      ind_Ico_lt h6, ind_Ico_lt (by linarith), ind_Ico_lt (by linarith), ind_Ico_lt (by linarith)]
    norm_num
  by_cases h7 : t < 2
  · rw [ex41Density_eq_4_9 ⟨by linarith, by linarith⟩, ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_pos (by linarith) h7, ind_Ico_pos (by linarith) (by linarith),
      ind_Ico_pos (by linarith) (by linarith), ind_Ico_lt h7, ind_Ico_lt (by linarith),
      ind_Ico_lt (by linarith)]
    norm_num
  by_cases h8 : t < 9 / 4
  · rw [ex41Density_eq_4_9 ⟨by linarith, by linarith⟩, ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_ge (by linarith), ind_Ico_pos (by linarith) h8,
      ind_Ico_pos (by linarith) (by linarith), ind_Ico_pos (by linarith) (by linarith),
      ind_Ico_lt h8, ind_Ico_lt (by linarith)]
    norm_num
  by_cases h9 : t < 5 / 2
  · rw [ex41Density_eq_4_9 ⟨by linarith, by linarith⟩, ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_pos (by linarith) h9,
      ind_Ico_pos (by linarith) (by linarith), ind_Ico_pos (by linarith) (by linarith),
      ind_Ico_lt h9]
    norm_num
  by_cases h10 : t < 11 / 4
  · rw [ex41Density_eq_4_9 ⟨by linarith, h10⟩, ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_pos (by linarith) h10, ind_Ico_pos (by linarith) (by linarith),
      ind_Ico_pos (by linarith) (by linarith)]
    norm_num
  by_cases h11 : t < 3
  · rw [ex41Density_eq_8_27 (Or.inr ⟨by linarith, h11⟩), ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_ge (by linarith), ind_Ico_pos (by linarith) h11,
      ind_Ico_pos (by linarith) (by linarith)]
    norm_num
  by_cases h12 : t < 13 / 4
  · rw [ex41Density_eq_4_27 (Or.inr ⟨by linarith, h12⟩), ENNReal.toReal_ofReal (by norm_num),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_pos (by linarith) h12]
    norm_num
  · rw [ex41Density_eq_zero (Or.inr (by linarith)),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith),
      ind_Ico_ge (by linarith), ind_Ico_ge (by linarith), ind_Ico_ge (by linarith)]
    norm_num

private lemma isFiniteMeasure_withDensity_ex41Density :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity ex41Density) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : ∀ x : EuclideanSpace ℝ (Fin 1),
      ex41Density x ≤ (vec1 '' Set.Ico (0 : ℝ) (13 / 4)).indicator
        (fun _ ↦ ENNReal.ofReal (4 / 9)) x := fun x ↦ by
    by_cases hx : x ∈ vec1 '' Set.Ico (0 : ℝ) (13 / 4)
    · rw [Set.indicator_of_mem hx, ex41Density_def]
      split_ifs <;> first | exact ENNReal.ofReal_le_ofReal (by norm_num) | exact bot_le
    · rw [Set.indicator_of_notMem hx, ← vec1_coord x]
      have hx0 : x 0 < 0 ∨ 13 / 4 ≤ x 0 := by
        by_contra hnot
        push Not at hnot
        exact hx ⟨x 0, hnot, vec1_coord x⟩
      rw [ex41Density_eq_zero hx0]
  calc ∫⁻ x, ex41Density x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1)))
      ≤ ∫⁻ x, (vec1 '' Set.Ico (0 : ℝ) (13 / 4)).indicator
          (fun _ ↦ ENNReal.ofReal (4 / 9)) x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
        lintegral_mono hle
    _ = ENNReal.ofReal (4 / 9) * volume (vec1 '' Set.Ico (0 : ℝ) (13 / 4)) :=
        lintegral_indicator_const (measurableSet_vec1_image measurableSet_Ico) _
    _ < ⊤ := by
        rw [volume_vec1_image_of_measurableSet measurableSet_Ico, Real.volume_Ico]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Explicit density identification for Example 4.1 (`main.tex:805`): `moranMeasure ex41P ex41D`
equals `volume.withDensity ex41Density`. -/
theorem moranMeasure_ex41_eq_withDensity :
    moranMeasure ex41P ex41D =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity ex41Density := by
  obtain ⟨hp, hD, hbd⟩ := ex41_bounds
  have hpne : ∀ k, ex41P k ≠ 0 := fun _ ↦ by simp
  have := isProbabilityMeasure_moranMeasure hp hD (by norm_num) hbd
  have := isFiniteMeasure_withDensity_ex41Density
  refine Measure.ext_of_fourierMeasure (funext fun ξ ↦ ?_)
  rw [← vec1_coord ξ]
  set x : ℝ := ξ 0
  have hLHS : fourierMeasure (moranMeasure ex41P ex41D) (vec1 x) =
      ((4 / 27 : ℝ) : ℂ) *
        ((∫ t in Set.Ico (0 : ℝ) (3 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (1 / 2 : ℝ) (5 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (1 : ℝ) (7 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (5 / 4 : ℝ) 2, expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (3 / 2 : ℝ) (9 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (7 / 4 : ℝ) (5 / 2), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (2 : ℝ) (11 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (9 / 4 : ℝ) 3, expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (5 / 2 : ℝ) (13 / 4), expChar (vec1 x) (vec1 t))) := by
    rw [fourierMeasure_moranMeasure_eq_mul_tail hp hD (by norm_num) hbd 2 (vec1 x),
      fourierMeasure_moranPartial hpne hD 2 x, fourierMeasure_moranTail_ex41 x]
    rw [Finset.prod_range_succ, Finset.prod_range_one, scaleProd_ex41P, scaleProd_ex41P]
    have hm0 : maskPoly (ex41D 0) (x / (((2 : ℤ) ^ 1 : ℤ) : ℝ)) =
        (3 : ℂ)⁻¹ * (expChar (vec1 x) (vec1 0) + expChar (vec1 x) (vec1 (1 / 2)) +
          expChar (vec1 x) (vec1 1)) := by
      rw [ex41D_zero, maskPoly_def]
      have hc : (({0, 1, 2} : Finset ℤ).card : ℂ) = 3 := by
        exact_mod_cast (by decide : ({0, 1, 2} : Finset ℤ).card = 3)
      rw [hc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      congr 1
      simp only [expChar_vec1]
      norm_num; ring_nf
    have hm1 : maskPoly (ex41D 1) (x / (((2 : ℤ) ^ 2 : ℤ) : ℝ)) =
        (3 : ℂ)⁻¹ * (expChar (vec1 x) (vec1 0) + expChar (vec1 x) (vec1 (5 / 4)) +
          expChar (vec1 x) (vec1 (3 / 2))) := by
      rw [ex41D_one, maskPoly_def]
      have hc : (({0, 5, 6} : Finset ℤ).card : ℂ) = 3 := by
        exact_mod_cast (by decide : ({0, 5, 6} : Finset ℤ).card = 3)
      rw [hc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      congr 1
      simp only [expChar_vec1]
      norm_num; ring_nf
    set I0 := ∫ t in Set.Ico (0 : ℝ) (3 / 4), expChar (vec1 x) (vec1 t)
    have hshift : ∀ a : ℝ, expChar (vec1 x) (vec1 a) * I0 =
        ∫ t in Set.Ico a (a + 3 / 4), expChar (vec1 x) (vec1 t) := fun a ↦ by
      have hpre : (fun u : ℝ ↦ u + a) ⁻¹' Set.Ico a (a + 3 / 4) = Set.Ico 0 (3 / 4) := by
        ext u; simp only [Set.mem_preimage, Set.mem_Ico]; constructor <;> intro ⟨h1, h2⟩ <;>
          constructor <;> linarith
      have hmp : MeasurePreserving (fun u : ℝ ↦ u + a) (volume : Measure ℝ) volume :=
        measurePreserving_add_right volume a
      have hemb : MeasurableEmbedding (fun u : ℝ ↦ u + a) := measurableEmbedding_addRight a
      conv_rhs => rw [← hmp.map_eq]
      rw [hemb.setIntegral_map, hpre, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ico fun u _ ↦ ?_
      rw [vec1_add, expChar_add_right, mul_comm]
    have hcomb : ∀ a b : ℝ,
        expChar (vec1 x) (vec1 a) * expChar (vec1 x) (vec1 b) = expChar (vec1 x) (vec1 (a + b)) :=
      fun a b ↦ by rw [vec1_add, expChar_add_right]
    rw [hm0, hm1]
    have hprod_expand :
        ((3 : ℂ)⁻¹ * (expChar (vec1 x) (vec1 0) + expChar (vec1 x) (vec1 (1 / 2)) +
          expChar (vec1 x) (vec1 1))) *
        ((3 : ℂ)⁻¹ * (expChar (vec1 x) (vec1 0) + expChar (vec1 x) (vec1 (5 / 4)) +
          expChar (vec1 x) (vec1 (3 / 2)))) * (((4 / 3 : ℝ) : ℂ) * I0) =
        ((4 / 27 : ℝ) : ℂ) *
          (expChar (vec1 x) (vec1 0) * I0 +
           expChar (vec1 x) (vec1 (1 / 2)) * I0 +
           expChar (vec1 x) (vec1 1) * I0 +
           expChar (vec1 x) (vec1 (5 / 4)) * I0 +
           expChar (vec1 x) (vec1 (3 / 2)) * I0 +
           expChar (vec1 x) (vec1 (7 / 4)) * I0 +
           expChar (vec1 x) (vec1 2) * I0 +
           expChar (vec1 x) (vec1 (9 / 4)) * I0 +
           expChar (vec1 x) (vec1 (5 / 2)) * I0) := by
      have h00 : expChar (vec1 x) (vec1 0) * expChar (vec1 x) (vec1 0) =
          expChar (vec1 x) (vec1 0) := by rw [hcomb]; norm_num
      have h05 : expChar (vec1 x) (vec1 0) * expChar (vec1 x) (vec1 (5 / 4)) =
          expChar (vec1 x) (vec1 (5 / 4)) := by rw [hcomb]; norm_num
      have h06 : expChar (vec1 x) (vec1 0) * expChar (vec1 x) (vec1 (3 / 2)) =
          expChar (vec1 x) (vec1 (3 / 2)) := by rw [hcomb]; norm_num
      have h10 : expChar (vec1 x) (vec1 (1 / 2)) * expChar (vec1 x) (vec1 0) =
          expChar (vec1 x) (vec1 (1 / 2)) := by rw [hcomb]; norm_num
      have h15 : expChar (vec1 x) (vec1 (1 / 2)) * expChar (vec1 x) (vec1 (5 / 4)) =
          expChar (vec1 x) (vec1 (7 / 4)) := by rw [hcomb]; norm_num
      have h16 : expChar (vec1 x) (vec1 (1 / 2)) * expChar (vec1 x) (vec1 (3 / 2)) =
          expChar (vec1 x) (vec1 2) := by rw [hcomb]; norm_num
      have h20 : expChar (vec1 x) (vec1 1) * expChar (vec1 x) (vec1 0) =
          expChar (vec1 x) (vec1 1) := by rw [hcomb]; norm_num
      have h25 : expChar (vec1 x) (vec1 1) * expChar (vec1 x) (vec1 (5 / 4)) =
          expChar (vec1 x) (vec1 (9 / 4)) := by rw [hcomb]; norm_num
      have h26 : expChar (vec1 x) (vec1 1) * expChar (vec1 x) (vec1 (3 / 2)) =
          expChar (vec1 x) (vec1 (5 / 2)) := by rw [hcomb]; norm_num
      push_cast
      linear_combination (4 / 27 : ℂ) * I0 *
        (h00 + h05 + h06 + h10 + h15 + h16 + h20 + h25 + h26)
    rw [hprod_expand]
    simp_rw [hshift]
    norm_num
    rfl
  have hRHS : fourierMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity ex41Density) (vec1 x) =
      ((4 / 27 : ℝ) : ℂ) *
        ((∫ t in Set.Ico (0 : ℝ) (3 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (1 / 2 : ℝ) (5 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (1 : ℝ) (7 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (5 / 4 : ℝ) 2, expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (3 / 2 : ℝ) (9 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (7 / 4 : ℝ) (5 / 2), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (2 : ℝ) (11 / 4), expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (9 / 4 : ℝ) 3, expChar (vec1 x) (vec1 t)) +
         (∫ t in Set.Ico (5 / 2 : ℝ) (13 / 4), expChar (vec1 x) (vec1 t))) := by
    have hlt_top : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ex41Density y < ⊤ :=
      ae_of_all _ fun y ↦ by
        rw [ex41Density_def]
        split_ifs <;> first | exact ENNReal.ofReal_lt_top | exact ENNReal.zero_lt_top
    rw [fourierMeasure_def, integral_withDensity_eq_integral_toReal_smul measurable_ex41Density
      hlt_top, ← measurePreserving_vec1.map_eq, measurableEmbedding_vec1.integral_map]
    simp_rw [ex41Density_toReal_eq_sum, Complex.real_smul, Complex.ofReal_mul]
    have hterm_int : ∀ a b : ℝ, Integrable
        (fun t : ℝ ↦ (if t ∈ Set.Ico a b then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t))
        (volume : Measure ℝ) := fun a b ↦ by
      have hcongr : (fun t : ℝ ↦ (if t ∈ Set.Ico a b then (1 : ℂ) else 0) *
          expChar (vec1 x) (vec1 t)) =
          (Set.Ico a b).indicator (fun t ↦ expChar (vec1 x) (vec1 t)) := by
        ext t; by_cases ht : t ∈ Set.Ico a b <;> simp [ht]
      rw [hcongr, integrable_indicator_iff measurableSet_Ico]
      have hcont := (continuous_expChar (vec1 x)).comp continuous_vec1
      exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    have hterm_eq : ∀ a b : ℝ,
        ∫ t : ℝ, (if t ∈ Set.Ico a b then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t) =
          ∫ t in Set.Ico a b, expChar (vec1 x) (vec1 t) := fun a b ↦ by
      have hcongr : (fun t : ℝ ↦ (if t ∈ Set.Ico a b then (1 : ℂ) else 0) *
          expChar (vec1 x) (vec1 t)) =
          (Set.Ico a b).indicator (fun t ↦ expChar (vec1 x) (vec1 t)) := by
        ext t; by_cases ht : t ∈ Set.Ico a b <;> simp [ht]
      rw [hcongr, integral_indicator measurableSet_Ico]
    have hpush : ∀ t : ℝ,
        (((4 / 27 : ℝ) : ℂ) *
          (((if t ∈ Set.Ico (0 : ℝ) (3 / 4) then (1 : ℝ) else 0) +
            (if t ∈ Set.Ico (1 / 2 : ℝ) (5 / 4) then 1 else 0) +
            (if t ∈ Set.Ico (1 : ℝ) (7 / 4) then 1 else 0) +
            (if t ∈ Set.Ico (5 / 4 : ℝ) 2 then 1 else 0) +
            (if t ∈ Set.Ico (3 / 2 : ℝ) (9 / 4) then 1 else 0) +
            (if t ∈ Set.Ico (7 / 4 : ℝ) (5 / 2) then 1 else 0) +
            (if t ∈ Set.Ico (2 : ℝ) (11 / 4) then 1 else 0) +
            (if t ∈ Set.Ico (9 / 4 : ℝ) 3 then 1 else 0) +
            (if t ∈ Set.Ico (5 / 2 : ℝ) (13 / 4) then 1 else 0) : ℝ) : ℂ)) *
          expChar (vec1 x) (vec1 t) =
        ((4 / 27 : ℝ) : ℂ) *
          ((if t ∈ Set.Ico (0 : ℝ) (3 / 4) then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t) +
           (if t ∈ Set.Ico (1 / 2 : ℝ) (5 / 4) then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t) +
           (if t ∈ Set.Ico (1 : ℝ) (7 / 4) then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t) +
           (if t ∈ Set.Ico (5 / 4 : ℝ) 2 then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t) +
           (if t ∈ Set.Ico (3 / 2 : ℝ) (9 / 4) then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t) +
           (if t ∈ Set.Ico (7 / 4 : ℝ) (5 / 2) then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t) +
           (if t ∈ Set.Ico (2 : ℝ) (11 / 4) then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t) +
           (if t ∈ Set.Ico (9 / 4 : ℝ) 3 then (1 : ℂ) else 0) * expChar (vec1 x) (vec1 t) +
           (if t ∈ Set.Ico (5 / 2 : ℝ) (13 / 4) then (1 : ℂ) else 0) *
             expChar (vec1 x) (vec1 t)) := by
      intro t
      simp only [Complex.ofReal_add, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero]
      ring
    simp_rw [hpush, integral_const_mul]
    congr 1
    repeat rw [integral_add (by fun_prop) (hterm_int _ _)]
    simp_rw [hterm_eq]
  rw [hLHS, hRHS]

/-- Example 4.1 (`\label{ex 5.3}`, `main.tex:795-809`): the Moran measure with $p_n = 2$,
$\mathcal{D}_0 = \{0,1,2\}$, $\mathcal{D}_1 = \{0,5,6\}$, and $\mathcal{D}_n = \{0,3\}$
($n \ge 2$) is not a spectral measure. -/
theorem example4_1_not_isSpectralMeasure : ¬ IsSpectralMeasure (moranMeasure ex41P ex41D) := by
  refine not_isSpectralMeasure_of_density_two_constants measurable_ex41Density
    moranMeasure_ex41_eq_withDensity (a := 0) (b := 3 / 2) (δ := 1 / 4)
    (c₁ := 4 / 27) (c₂ := 4 / 9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ex41Density_eq_4_27 (Or.inl (Or.inl ⟨ht1, by linarith⟩))
  · rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ex41Density_eq_4_9 ⟨ht1, by linarith⟩

/-! ### 2. Example 4.3 -/

/-- Scaling sequence for Example 4.3 (`\label{ex 5.5}`, `main.tex:832`):
$p_0 = 4$, $p_1 = 3k$, and $p_{j+2} = 2(j+4)$. -/
def ex43P (k : ℕ) : ℕ → ℤ
  | 0 => 4
  | 1 => 3 * (k : ℤ)
  | j + 2 => 2 * ((j + 4 : ℕ) : ℤ)

@[simp] lemma ex43P_zero (k : ℕ) : ex43P k 0 = 4 := by rfl
@[simp] lemma ex43P_one (k : ℕ) : ex43P k 1 = 3 * (k : ℤ) := by rfl
@[simp] lemma ex43P_add_two (k j : ℕ) : ex43P k (j + 2) = 2 * ((j + 4 : ℕ) : ℤ) := by rfl

/-- Digit sequence for Example 4.3 (`\label{ex 5.5}`, `main.tex:832`):
$\mathcal{D}_0 = \{0, 2\}$, $\mathcal{D}_1 = \{0, 1, 2\}$, and
$\mathcal{D}_{j+2} = \{0, 1, \dots, j+3\}$. -/
def ex43D : ℕ → Finset ℤ
  | 0 => {0, 2}
  | 1 => {0, 1, 2}
  | j + 2 => (Finset.range (j + 4)).image Int.ofNat

@[simp] lemma ex43D_zero : ex43D 0 = {0, 2} := by rfl
@[simp] lemma ex43D_one : ex43D 1 = {0, 1, 2} := by rfl
@[simp] lemma ex43D_add_two (j : ℕ) : ex43D (j + 2) = (Finset.range (j + 4)).image Int.ofNat := by
  rfl

private def ex43L (k : ℕ) : ℕ → Finset ℤ
  | 0 => {0, 1}
  | 1 => {0, (k : ℤ), -(k : ℤ)}
  | j + 2 => (centeredDigits (j + 4)).image (· * 2)

private lemma ex43P_ge_two {k : ℕ} (hk : 0 < k) (m : ℕ) : 2 ≤ ex43P k m := by
  match m with
  | 0 => simp
  | 1 => simp; omega
  | j + 2 => simp; omega

private lemma ex43_hadamard {k : ℕ} (hk : 0 < k) (m : ℕ) :
    IsHadamardTriple (mat1 (ex43P k m)) (finset1 (ex43D m)) (finset1 (ex43L k m)) := by
  match m with
  | 0 =>
    have h3 : SatisfiesT3 4 {0, 2} := satisfiesT3_iff.mpr
      ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, ⟨0, by norm_num⟩, by decide, rfl⟩
    have hH := isHadamardTriple_t3_odd h3 (a := 1) ⟨0, by norm_num⟩
    have hval : twoPowVal ({0, 2} : Finset ℤ) = 1 :=
      twoPowVal_pair (d := 2) (l := 1) (d' := 1) (by norm_num) (by norm_num) ⟨0, by norm_num⟩
    simpa [ex43P_zero, ex43D_zero, ex43L, hval] using hH
  | 1 =>
    have h2 : SatisfiesT2Step (3 * (k : ℤ)) {0, 1, 2} := satisfiesT2Step_iff.mpr
      ⟨1, 2, by norm_num, by norm_num, by decide, Or.inl ⟨by decide, by decide⟩, ⟨k, rfl⟩, rfl⟩
    have hH := isHadamardTriple_t2 (by omega : (3 * (k : ℤ)) ≠ 0) h2
    have hdiv : 3 * (k : ℤ) / 3 = (k : ℤ) := Int.mul_ediv_cancel_left (k : ℤ) (by norm_num)
    simpa [ex43P_one, ex43D_one, ex43L, hdiv] using hH
  | j + 2 =>
    have h1 : SatisfiesT1 (2 * ((j + 4 : ℕ) : ℤ)) ((Finset.range (j + 4)).image Int.ofNat) :=
      satisfiesT1_iff.mpr ⟨j + 4, by omega, rfl, ⟨2, by ring⟩, by omega⟩
    have hH := isHadamardTriple_t1 h1
    dsimp only at hH
    have hcard : ((Finset.range (j + 4)).image Int.ofNat).card = j + 4 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h), Finset.card_range]
    have hdiv : 2 * ((j + 4 : ℕ) : ℤ) / ((j + 4 : ℕ) : ℤ) = 2 := by
      rw [mul_comm]; exact Int.mul_ediv_cancel_left 2 (by omega)
    rw [hcard, hdiv] at hH
    exact hH

private lemma ex43_zero_mem_L (k m : ℕ) : (0 : ℤ) ∈ ex43L k m := by
  match m with
  | 0 => simp [ex43L]
  | 1 => simp [ex43L]
  | j + 2 =>
    exact Finset.mem_image.mpr ⟨0, zero_mem_centeredDigits (by omega), by simp⟩

private lemma ex43_digit_bound {k : ℕ} (hk : 0 < k) (m : ℕ) (d : ℤ) (hd : d ∈ ex43D m) :
    |(d : ℝ)| / |(ex43P k m : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (ex43P k m : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < ex43P k m by linarith [ex43P_ge_two hk m])
  rw [abs_of_pos hp_pos, div_le_one hp_pos]
  match m with
  | 0 =>
    simp only [ex43D_zero, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> norm_num
  | 1 =>
    simp only [ex43D_one, Finset.mem_insert, Finset.mem_singleton] at hd
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rcases hd with rfl | rfl | rfl <;> simp <;> linarith
  | j + 2 =>
    rw [ex43D_add_two] at hd
    rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    rw [ex43P_add_two]
    have hr' : (r : ℝ) < ((j + 4 : ℕ) : ℝ) := by exact_mod_cast hr
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
    push_cast at hr' ⊢; linarith

private lemma ex43_dual_bound {k : ℕ} (hk : 0 < k) (m : ℕ) {l : ℤ} (hl : l ∈ ex43L k m) :
    |(l : ℝ)| / (ex43P k m : ℝ) ≤ 1 / 2 := by
  have hp_pos : (0 : ℝ) < (ex43P k m : ℝ) := by
    exact_mod_cast (show (0 : ℤ) < ex43P k m by linarith [ex43P_ge_two hk m])
  rw [div_le_iff₀ hp_pos]
  match m with
  | 0 =>
    simp only [ex43L, Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> norm_num
  | 1 =>
    simp only [ex43L, Finset.mem_insert, Finset.mem_singleton] at hl
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    rcases hl with rfl | rfl | rfl
    · simp
    · rw [ex43P_one]; push_cast; rw [abs_of_pos hk_pos]; linarith
    · rw [ex43P_one]; push_cast; rw [abs_neg, abs_of_pos hk_pos]; linarith
  | j + 2 =>
    rcases Finset.mem_image.mp hl with ⟨a, ha, rfl⟩
    rw [ex43P_add_two]
    have ha_le := abs_le_half_of_mem_centeredDigits ha
    push_cast at ha_le ⊢
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

private lemma ex43_abs_lam_div_scaleProd_le {k : ℕ} (hk : 0 < k) (n : ℕ) {lam : ℤ}
    (hlam : lam ∈ towerSpectrumFinset (ex43P k) (ex43L k) n) :
    |(lam : ℝ)| / (scaleProd (ex43P k) n : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ n := by
  induction n generalizing lam with
  | zero =>
    rw [towerSpectrumFinset_zero, Finset.mem_singleton] at hlam
    subst hlam; simp
  | succ n ih =>
    rw [towerSpectrumFinset_succ, Finset.mem_biUnion] at hlam
    rcases hlam with ⟨lam', hlam', hl⟩
    rcases Finset.mem_image.mp hl with ⟨l, hlL, rfl⟩
    have hPn_pos : (0 : ℝ) < (scaleProd (ex43P k) n : ℝ) := by
      exact_mod_cast scaleProd_pos (fun j ↦ by linarith [ex43P_ge_two hk j]) n
    have hpn_ge2 : (2 : ℝ) ≤ (ex43P k n : ℝ) := by exact_mod_cast ex43P_ge_two hk n
    have hpn_pos : (0 : ℝ) < (ex43P k n : ℝ) := by linarith
    have hih := ih hlam'
    have hl_bd := ex43_dual_bound hk n hlL
    have hsplit :
        |((lam' + scaleProd (ex43P k) n * l : ℤ) : ℝ)| / (scaleProd (ex43P k) (n + 1) : ℝ) ≤
          (|(lam' : ℝ)| / (scaleProd (ex43P k) n : ℝ)) / (ex43P k n : ℝ) +
            |(l : ℝ)| / (ex43P k n : ℝ) := by
      rw [scaleProd_succ, Int.cast_mul, Int.cast_add, Int.cast_mul]
      have htri :
          |(lam' : ℝ) + (scaleProd (ex43P k) n : ℝ) * (l : ℝ)| ≤
            |(lam' : ℝ)| + (scaleProd (ex43P k) n : ℝ) * |(l : ℝ)| := by
        calc |(lam' : ℝ) + (scaleProd (ex43P k) n : ℝ) * (l : ℝ)|
            ≤ |(lam' : ℝ)| + |(scaleProd (ex43P k) n : ℝ) * (l : ℝ)| := abs_add_le _ _
          _ = |(lam' : ℝ)| + (scaleProd (ex43P k) n : ℝ) * |(l : ℝ)| := by
              rw [abs_mul, abs_of_pos hPn_pos]
      calc |(lam' : ℝ) + (scaleProd (ex43P k) n : ℝ) * (l : ℝ)| /
              ((scaleProd (ex43P k) n : ℝ) * (ex43P k n : ℝ))
          ≤ (|(lam' : ℝ)| + (scaleProd (ex43P k) n : ℝ) * |(l : ℝ)|) /
              ((scaleProd (ex43P k) n : ℝ) * (ex43P k n : ℝ)) :=
            div_le_div_of_nonneg_right htri (mul_pos hPn_pos hpn_pos).le
        _ = (|(lam' : ℝ)| / (scaleProd (ex43P k) n : ℝ)) / (ex43P k n : ℝ) +
              |(l : ℝ)| / (ex43P k n : ℝ) := by
            field_simp [hPn_pos.ne', hpn_pos.ne']
    have hfirst :
        (|(lam' : ℝ)| / (scaleProd (ex43P k) n : ℝ)) / (ex43P k n : ℝ) ≤
          (1 - (1 / 2 : ℝ) ^ n) / 2 := by
      have h1 := div_le_div_of_nonneg_right hih hpn_pos.le
      have hnn : 0 ≤ 1 - (1 / 2 : ℝ) ^ n := (div_nonneg (abs_nonneg _) hPn_pos.le).trans hih
      exact h1.trans (div_le_div_of_nonneg_left hnn (by norm_num) hpn_ge2)
    calc |((lam' + scaleProd (ex43P k) n * l : ℤ) : ℝ)| / (scaleProd (ex43P k) (n + 1) : ℝ)
        ≤ (1 - (1 / 2 : ℝ) ^ n) / 2 + 1 / 2 := hsplit.trans (add_le_add hfirst hl_bd)
      _ = 1 - (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma one_sub_sum_le_prod_one_sub {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j)
    (ha1 : ∀ j, a j ≤ 1) (m : ℕ) :
    1 - ∑ j ∈ Finset.range m, a j ≤ ∏ j ∈ Finset.range m, (1 - a j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - a m := sub_nonneg.mpr (ha1 m)
    have h2 : (1 - ∑ j ∈ Finset.range m, a j) * (1 - a m) ≤
        (∏ j ∈ Finset.range m, (1 - a j)) * (1 - a m) :=
      mul_le_mul_of_nonneg_right ih h1
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, a j := Finset.sum_nonneg fun j _ ↦ ha0 j
    nlinarith [ha0 m]

/-- Example 4.3 (`\label{ex 5.5}`, `main.tex:831-843`): for every $k > 0$, the Moran measure
with $(\mathcal{D}_0, p_0) = (\{0, 2\}, 4)$, $(\mathcal{D}_1, p_1) = (\{0, 1, 2\}, 3k)$, and
$(\mathcal{D}_{j+2}, p_{j+2}) = (\{0, \dots, j+3\}, 2(j+4))$ is a spectral measure. -/
theorem example4_3_isSpectralMeasure {k : ℕ} (hk : 0 < k) :
    IsSpectralMeasure (moranMeasure (ex43P k) ex43D) := by
  refine ⟨towerSpectrum (ex43P k) (ex43L k), ?_⟩
  refine isSpectralPair_towerSpectrum_of_tail_lower_bound (ex43_hadamard hk)
    (ex43_zero_mem_L k) zero_le_one (ex43_digit_bound hk)
    (nk := fun r ↦ r + 2) (fun _ _ h ↦ Nat.add_lt_add_right h 2)
    (ε := 1 / 4) (δ := 1) (by norm_num) (by norm_num) ?_
  intro r x hx lam hlam
  have hp_pos : ∀ j, 0 < ex43P k j := fun j ↦ by linarith [ex43P_ge_two hk j]
  have hP_r2_ge : (12 : ℝ) ≤ (scaleProd (ex43P k) (r + 2) : ℝ) := by
    have h12 : (12 : ℤ) ≤ scaleProd (ex43P k) 2 := by
      rw [scaleProd_succ, scaleProd_succ, scaleProd_zero, one_mul, ex43P_zero, ex43P_one]
      omega
    have htail_ge : (1 : ℤ) ≤ scaleProd (fun j ↦ ex43P k (2 + j)) r :=
      scaleProd_pos (fun j ↦ hp_pos (2 + j)) r
    have hsplit : scaleProd (ex43P k) (2 + r) =
        scaleProd (ex43P k) 2 * scaleProd (fun j ↦ ex43P k (2 + j)) r := scaleProd_add _ 2 r
    rw [add_comm r 2]
    exact_mod_cast (by nlinarith : (12 : ℤ) ≤ scaleProd (ex43P k) (2 + r))
  have hP_r2_pos : (0 : ℝ) < (scaleProd (ex43P k) (r + 2) : ℝ) := by linarith
  have hratio : |x + (lam : ℝ)| / (scaleProd (ex43P k) (r + 2) : ℝ) ≤ 13 / 12 := by
    have hlam_bd := ex43_abs_lam_div_scaleProd_le hk (r + 2) hlam
    have hx_bd : |x| / (scaleProd (ex43P k) (r + 2) : ℝ) ≤ 1 / 12 := by
      calc |x| / (scaleProd (ex43P k) (r + 2) : ℝ)
          ≤ 1 / (scaleProd (ex43P k) (r + 2) : ℝ) :=
            div_le_div_of_nonneg_right hx.le hP_r2_pos.le
        _ ≤ 1 / 12 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hP_r2_ge
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (r + 2) := by positivity
    calc |x + (lam : ℝ)| / (scaleProd (ex43P k) (r + 2) : ℝ)
        ≤ (|x| + |(lam : ℝ)|) / (scaleProd (ex43P k) (r + 2) : ℝ) :=
          div_le_div_of_nonneg_right (abs_add_le x (lam : ℝ)) hP_r2_pos.le
      _ = |x| / (scaleProd (ex43P k) (r + 2) : ℝ) +
            |(lam : ℝ)| / (scaleProd (ex43P k) (r + 2) : ℝ) := add_div _ _ _
      _ ≤ 13 / 12 := by linarith
  have htail_scale : ∀ t : ℕ,
      (8 : ℝ) ^ t * (scaleProd (ex43P k) (r + 2) : ℝ) ≤
        (scaleProd (ex43P k) (r + 2 + t) : ℝ) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have hsucc_eq : scaleProd (ex43P k) (r + 2 + (t + 1)) =
          scaleProd (ex43P k) (r + 2 + t) * ex43P k (r + 2 + t) := by
        rw [show r + 2 + (t + 1) = (r + 2 + t) + 1 by omega, scaleProd_succ]
      rw [hsucc_eq, Int.cast_mul, pow_succ]
      have hge8 : (8 : ℝ) ≤ (ex43P k (r + 2 + t) : ℝ) := by
        have heq : r + 2 + t = (r + t) + 2 := by omega
        rw [heq, ex43P_add_two]
        push_cast; linarith
      have hP_nn : (0 : ℝ) ≤ (scaleProd (ex43P k) (r + 2 + t) : ℝ) := by
        exact_mod_cast (scaleProd_pos hp_pos (r + 2 + t)).le
      nlinarith
  have hfactor : ∀ t : ℕ,
      1 - (1 / 2 : ℝ) * (1 / 64 : ℝ) ^ t ≤
        ‖maskPoly (ex43D (r + 2 + t))
          ((x + (lam : ℝ)) / (scaleProd (ex43P k) (r + 2 + t + 1) : ℝ))‖ := fun t ↦ by
    have heq : r + 2 + t = (r + t) + 2 := by omega
    rw [heq, ex43D_add_two]
    have hPne : scaleProd (ex43P k) ((r + t) + 2 + 1) ≠ 0 :=
      scaleProd_ne_zero (fun j ↦ (hp_pos j).ne') _
    have hge := norm_maskPoly_consecutive_ge (N := r + t + 4) (by omega) hPne (x + (lam : ℝ))
    have hsq_le : (1 / 6 : ℝ) *
        (((r + t + 4 : ℕ) : ℝ) * Real.pi * (x + (lam : ℝ)) /
          (scaleProd (ex43P k) ((r + t) + 2 + 1) : ℝ)) ^ 2 ≤
        (1 / 2 : ℝ) * (1 / 64 : ℝ) ^ t := by
      have hP_split : (scaleProd (ex43P k) ((r + t) + 2 + 1) : ℝ) =
          (scaleProd (ex43P k) (r + 2 + t) : ℝ) * (2 * ((r + t + 4 : ℕ) : ℝ)) := by
        rw [scaleProd_succ, Int.cast_mul, ex43P_add_two, ← heq]; push_cast; ring
      have hN_pos : (0 : ℝ) < ((r + t + 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hPt_pos : (0 : ℝ) < (scaleProd (ex43P k) (r + 2 + t) : ℝ) := by
        exact_mod_cast scaleProd_pos hp_pos (r + 2 + t)
      have hsimp : (((r + t + 4 : ℕ) : ℝ) * Real.pi * (x + (lam : ℝ)) /
            (scaleProd (ex43P k) ((r + t) + 2 + 1) : ℝ)) =
          (Real.pi / 2) * ((x + (lam : ℝ)) / (scaleProd (ex43P k) (r + 2 + t) : ℝ)) := by
        rw [hP_split]; field_simp [hN_pos.ne', hPt_pos.ne']
      rw [hsimp]
      have habs_le : |(Real.pi / 2) * ((x + (lam : ℝ)) / (scaleProd (ex43P k) (r + 2 + t) : ℝ))| ≤
          (13 * (3.15 : ℝ) / 24) / (8 : ℝ) ^ t := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2), abs_div,
          abs_of_pos hPt_pos]
        have h1 : |x + (lam : ℝ)| / (scaleProd (ex43P k) (r + 2 + t) : ℝ) ≤
            (|x + (lam : ℝ)| / (scaleProd (ex43P k) (r + 2) : ℝ)) / (8 : ℝ) ^ t := by
          rw [div_div, mul_comm ((scaleProd (ex43P k) (r + 2) : ℝ))]
          exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (by positivity) hP_r2_pos)
            (htail_scale t)
        have h2 : |x + (lam : ℝ)| / (scaleProd (ex43P k) (r + 2 + t) : ℝ) ≤
            (13 / 12 : ℝ) / (8 : ℝ) ^ t :=
          h1.trans (div_le_div_of_nonneg_right hratio (by positivity))
        have hpi : Real.pi / 2 ≤ 3.15 / 2 := by linarith [Real.pi_lt_d2]
        calc (Real.pi / 2) * (|x + (lam : ℝ)| / (scaleProd (ex43P k) (r + 2 + t) : ℝ))
            ≤ (3.15 / 2) * ((13 / 12 : ℝ) / (8 : ℝ) ^ t) :=
              mul_le_mul hpi h2 (by positivity) (by norm_num)
          _ = (13 * (3.15 : ℝ) / 24) / (8 : ℝ) ^ t := by ring
      have hsq : ((Real.pi / 2) * ((x + (lam : ℝ)) / (scaleProd (ex43P k) (r + 2 + t) : ℝ))) ^ 2 ≤
          ((13 * (3.15 : ℝ) / 24) / (8 : ℝ) ^ t) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      have hpow64 : ((8 : ℝ) ^ t) ^ 2 = (64 : ℝ) ^ t := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      calc (1 / 6 : ℝ) *
            ((Real.pi / 2) * ((x + (lam : ℝ)) / (scaleProd (ex43P k) (r + 2 + t) : ℝ))) ^ 2
          ≤ (1 / 6 : ℝ) * (((13 * (3.15 : ℝ) / 24) / (8 : ℝ) ^ t) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = ((1 / 6 : ℝ) * (13 * (3.15 : ℝ) / 24) ^ 2) * (1 / 64 : ℝ) ^ t := by
            rw [div_pow, hpow64, one_div (64 : ℝ), inv_pow, div_eq_mul_inv _ ((64 : ℝ) ^ t),
              ← mul_assoc]
        _ ≤ (1 / 2 : ℝ) * (1 / 64 : ℝ) ^ t := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            norm_num
    linarith
  have htend := (tendsto_prod_maskPoly_moranTail
    (fun j ↦ by rw [abs_of_pos (hp_pos j)]; exact ex43P_ge_two hk j)
    (fun j ↦ match j with
      | 0 => by simp
      | 1 => by simp
      | n + 2 => (Finset.nonempty_range_iff.mpr (by omega)).image _)
    zero_le_one (ex43_digit_bound hk) (r + 2) (x + (lam : ℝ))).norm
  refine ge_of_tendsto htend (Eventually.of_forall fun m ↦ ?_)
  rw [norm_prod]
  have ha0 : ∀ t : ℕ, 0 ≤ (1 / 2 : ℝ) * (1 / 64 : ℝ) ^ t := fun _ ↦ by positivity
  have ha1 : ∀ t : ℕ, (1 / 2 : ℝ) * (1 / 64 : ℝ) ^ t ≤ 1 := fun t ↦ by
    have hpow : (1 / 64 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hprod_ge : ∏ t ∈ Finset.range m, (1 - (1 / 2 : ℝ) * (1 / 64 : ℝ) ^ t) ≤
      ∏ t ∈ Finset.range m,
        ‖maskPoly (ex43D (r + 2 + t))
          ((x + (lam : ℝ)) / (scaleProd (ex43P k) (r + 2 + t + 1) : ℝ))‖ :=
    Finset.prod_le_prod₀ (fun t _ ↦ sub_nonneg.mpr (ha1 t)) (fun t _ ↦ hfactor t)
  have hsum_le : ∑ t ∈ Finset.range m, (1 / 2 : ℝ) * (1 / 64 : ℝ) ^ t ≤ 32 / 63 := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 64 : ℝ) ≠ 1)]
    have hsub : (1 / 64 : ℝ) - 1 = -(63 / 64 : ℝ) := by norm_num
    have hnn : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ m := by positivity
    rw [hsub]
    linarith
  linarith [one_sub_sum_le_prod_one_sub ha0 ha1 m]

/-! ### 3. Unit-Cube `[0, 1]` Tiling-Set Uniqueness (for Example 4.5) -/

private lemma tilesSpaceBy_unitCube_zLattice :
    TilesSpaceBy (unitCube 1) (Set.range (zLatticeVec (d := 1))) := by
  have hfund := isAddFundamentalDomain_unitCubeIco 1
  have hIco : TilesSpaceBy (unitCubeIco 1) (Set.range (zLatticeVec (d := 1))) := by
    rw [tilesSpaceBy_iff_sdiff_null]
    refine ⟨measurableSet_unitCubeIco 1, Set.countable_range _, ?_, ?_⟩
    · intro t₁ ht₁ t₂ ht₂ hne
      rw [← zLattice_def 1] at ht₁ ht₂
      exact hfund.aedisjoint (show (⟨t₁, ht₁⟩ : zLattice 1) ≠ ⟨t₂, ht₂⟩ from
        fun heq ↦ hne (congrArg Subtype.val heq))
    · refine measure_mono_null ?_ (mem_ae_iff.mp hfund.ae_covers)
      rintro x ⟨_, hnot⟩ ⟨g, hgx⟩
      apply hnot
      refine Set.mem_iUnion₂.mpr ⟨((-g : zLattice 1) : EuclideanSpace ℝ (Fin 1)),
        (zLattice_def 1) ▸ (-g).2, ?_⟩
      change (g : EuclideanSpace ℝ (Fin 1)) + x ∈ unitCubeIco 1 at hgx
      simpa [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hgx
  exact hIco.congr_ae (measurableSet_unitCube 1) (unitCubeIco_ae_eq_unitCube 1)

/-- Any translate $c + \mathbb{Z}$ is a tiling set of $[0, 1]$ in $\mathbb{R}$. -/
theorem tilesSpaceBy_unitCube_vadd (c : EuclideanSpace ℝ (Fin 1)) :
    TilesSpaceBy (unitCube 1) (c +ᵥ Set.range (zLatticeVec (d := 1))) := by
  have h0 := tilesSpaceBy_unitCube_zLattice
  rw [tilesSpaceBy_iff_sdiff_null] at h0 ⊢
  obtain ⟨hmeas, hcnt, hdisj, hcov⟩ := h0
  refine ⟨hmeas, hcnt.image (c +ᵥ ·), ?_, ?_⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
    have hsne : s₁ ≠ s₂ := fun heq ↦ hne (by rw [heq])
    have hinter : ((c +ᵥ s₁) +ᵥ unitCube 1) ∩ ((c +ᵥ s₂) +ᵥ unitCube 1) =
        c +ᵥ ((s₁ +ᵥ unitCube 1) ∩ (s₂ +ᵥ unitCube 1)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      constructor <;> rintro ⟨h1, h2⟩ <;>
        exact ⟨by convert h1 using 1; abel, by convert h2 using 1; abel⟩
    rw [hinter, measure_vadd]
    exact hdisj s₁ hs₁ s₂ hs₂ hsne
  · have hsdiff : (Set.univ \ ⋃ t ∈ c +ᵥ Set.range (zLatticeVec (d := 1)), t +ᵥ unitCube 1) =
        c +ᵥ (Set.univ \ ⋃ s ∈ Set.range (zLatticeVec (d := 1)), s +ᵥ unitCube 1) := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, exists_prop,
        Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      constructor
      · intro hnot ⟨s, hs, hx⟩
        exact hnot ⟨c + s, by simpa [add_comm] using hs, by convert hx using 1; abel⟩
      · rintro hnot ⟨t, ht, hx⟩
        exact hnot ⟨-c + t, ht, by convert hx using 1; abel⟩
    rw [hsdiff, measure_vadd]
    exact hcov

/-- Counterexample showing that without the standard normalization $0 \in T$, the tiling set of
$[0, 1]$ is not unique: $1/2 + \mathbb{Z}$ also tiles $\mathbb{R}$ by $[0, 1]$. -/
theorem counterexample_example4_5_unique_tiling_unnormalized :
    ∃ T : Set (EuclideanSpace ℝ (Fin 1)),
      TilesSpaceBy (unitCube 1) T ∧ T ≠ Set.range (zLatticeVec (d := 1)) := by
  refine ⟨vec1 (1 / 2) +ᵥ Set.range (zLatticeVec (d := 1)),
    tilesSpaceBy_unitCube_vadd (vec1 (1 / 2)), ?_⟩
  intro heq
  have hmem : vec1 (1 / 2) ∈ vec1 (1 / 2) +ᵥ Set.range (zLatticeVec (d := 1)) :=
    ⟨0, ⟨0, zLatticeVec_zero 1⟩, by simp⟩
  rw [heq] at hmem
  rcases hmem with ⟨k, hk⟩
  have h0 : (k 0 : ℝ) = 1 / 2 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hk
    simpa [zLatticeVec_apply, vec1_apply] using this
  have h2 : (2 * k 0 : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k 0 : ℝ) = 1)
  omega

private lemma mem_vadd_unitCube_one_iff {t x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ t +ᵥ unitCube 1 ↔ x 0 ∈ Set.Icc (t 0) (t 0 + 1) := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, mem_unitCube_iff]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.neg_apply, Set.mem_Icc]
  constructor
  · intro h; have := h 0; constructor <;> linarith
  · rintro ⟨h1, h2⟩ i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    constructor <;> linarith

private lemma one_le_abs_sub_of_tilesSpaceBy_unitCube {T : Set (EuclideanSpace ℝ (Fin 1))}
    (hT : TilesSpaceBy (unitCube 1) T) {t₁ t₂ : EuclideanSpace ℝ (Fin 1)}
    (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hne : t₁ ≠ t₂) : 1 ≤ |t₁ 0 - t₂ 0| := by
  by_contra hlt
  push Not at hlt
  rw [abs_lt] at hlt
  set u : ℝ := max (t₁ 0) (t₂ 0)
  set v : ℝ := min (t₁ 0 + 1) (t₂ 0 + 1)
  have huv : u < v := by
    simp only [u, v, max_lt_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hsub : vec1 '' Set.Ioo u v ⊆ (t₁ +ᵥ unitCube 1) ∩ (t₂ +ᵥ unitCube 1) := by
    rintro _ ⟨r, ⟨hru, hrv⟩, rfl⟩
    rw [Set.mem_inter_iff, mem_vadd_unitCube_one_iff, mem_vadd_unitCube_one_iff, vec1_apply]
    simp only [Set.mem_Icc]
    exact ⟨⟨(le_max_left _ _).trans hru.le, hrv.le.trans (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans hru.le, hrv.le.trans (min_le_right _ _)⟩⟩
  have hpos : (0 : ℝ≥0∞) < volume (vec1 '' Set.Ioo u v) := by
    rw [volume_vec1_image_of_measurableSet measurableSet_Ioo, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  have hle : volume (vec1 '' Set.Ioo u v) ≤ 0 :=
    (measure_mono hsub).trans_eq (hT.aedisjoint ht₁ ht₂ hne)
  exact (lt_of_lt_of_le hpos hle).false

/-- Repaired tiling-set uniqueness for `[0, 1]` (Example 4.5, `main.tex:863-880`): under the
standard normalization $0 \in T$, $\mathbb{Z}$ is the unique tiling set of $[0, 1]$ in
$\mathbb{R}$. -/
theorem tilesSpaceBy_unitCube_eq_zLattice_of_zero_mem {T : Set (EuclideanSpace ℝ (Fin 1))}
    (hT : TilesSpaceBy (unitCube 1) T) (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ T) :
    T = Set.range (zLatticeVec (d := 1)) := by
  have hsep : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ → 1 ≤ |t₁ 0 - t₂ 0| := fun _ ht₁ _ ht₂ hne ↦
    one_le_abs_sub_of_tilesSpaceBy_unitCube hT ht₁ ht₂ hne
  have hsucc : ∀ n : ℤ, vec1 (n : ℝ) ∈ T → vec1 ((n + 1 : ℤ) : ℝ) ∈ T := fun n hn ↦ by
    by_contra hnot
    have hno_mid : ∀ t ∈ T, ¬ ((n : ℝ) < t 0 ∧ t 0 ≤ (n : ℝ) + 1) := by
      rintro t ht ⟨h1, h2⟩
      by_cases heq : t 0 = (n : ℝ) + 1
      · apply hnot
        have : t = vec1 ((n + 1 : ℤ) : ℝ) := by
          rw [← vec1_coord t, heq]; push_cast; rfl
        rwa [← this]
      · have hlt : t 0 < (n : ℝ) + 1 := lt_of_le_of_ne h2 heq
        have htne : t ≠ vec1 (n : ℝ) := fun h ↦ by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
          simp only [vec1_apply] at this; linarith
        have h1le := hsep t ht (vec1 (n : ℝ)) hn htne
        rw [vec1_apply, abs_of_pos (by linarith)] at h1le
        linarith
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ T, ¬ ((n : ℝ) < t 0 ∧ t 0 < (n : ℝ) + 1 + ε) := by
      by_cases hS : ∃ t₀ ∈ T, (n : ℝ) + 1 < t₀ 0 ∧ t₀ 0 < (n : ℝ) + 3 / 2
      · rcases hS with ⟨t₀, ht₀, hlo, hhi⟩
        refine ⟨t₀ 0 - ((n : ℝ) + 1), by linarith, fun t ht ⟨h1, h2⟩ ↦ ?_⟩
        have hgt : (n : ℝ) + 1 < t 0 := by
          by_contra hle; push Not at hle; exact hno_mid t ht ⟨h1, hle⟩
        have htne : t ≠ t₀ := fun h ↦ by rw [h] at h2; linarith
        have h1le := hsep t₀ ht₀ t ht htne.symm
        rw [abs_of_pos (by linarith)] at h1le
        linarith
      · push Not at hS
        refine ⟨1 / 2, by norm_num, fun t ht ⟨h1, h2⟩ ↦ ?_⟩
        have hgt : (n : ℝ) + 1 < t 0 := by
          by_contra hle; push Not at hle; exact hno_mid t ht ⟨h1, hle⟩
        linarith [hS t ht hgt]
    rcases hex_eps with ⟨ε, hε, hgap⟩
    have hsub : vec1 '' Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 1 + ε) ⊆
        Set.univ \ ⋃ t ∈ T, t +ᵥ unitCube 1 := by
      rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      refine ⟨Set.mem_univ _, fun hmem ↦ ?_⟩
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hmem
      rw [mem_vadd_unitCube_one_iff, vec1_apply, Set.mem_Icc] at hxt
      exact hgap t ht ⟨by linarith, by linarith⟩
    have hpos : (0 : ℝ≥0∞) < volume (vec1 '' Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 1 + ε)) := by
      rw [volume_vec1_image_of_measurableSet measurableSet_Ioo, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hle : volume (vec1 '' Set.Ioo ((n : ℝ) + 1) ((n : ℝ) + 1 + ε)) ≤ 0 :=
      (measure_mono hsub).trans_eq hT.volume_univ_sdiff
    exact (lt_of_lt_of_le hpos hle).false
  have hpred : ∀ n : ℤ, vec1 (n : ℝ) ∈ T → vec1 ((n - 1 : ℤ) : ℝ) ∈ T := fun n hn ↦ by
    by_contra hnot
    have hno_mid : ∀ t ∈ T, ¬ ((n : ℝ) - 1 ≤ t 0 ∧ t 0 < (n : ℝ)) := by
      rintro t ht ⟨h1, h2⟩
      by_cases heq : t 0 = (n : ℝ) - 1
      · apply hnot
        have : t = vec1 ((n - 1 : ℤ) : ℝ) := by
          rw [← vec1_coord t, heq]; push_cast; rfl
        rwa [← this]
      · have hgt : (n : ℝ) - 1 < t 0 := lt_of_le_of_ne h1 (Ne.symm heq)
        have htne : t ≠ vec1 (n : ℝ) := fun h ↦ by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
          simp only [vec1_apply] at this; linarith
        have h1le := hsep (vec1 (n : ℝ)) hn t ht htne.symm
        rw [vec1_apply, abs_of_pos (by linarith)] at h1le
        linarith
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ T, ¬ ((n : ℝ) - 1 - ε < t 0 ∧ t 0 < (n : ℝ)) := by
      by_cases hS : ∃ t₀ ∈ T, (n : ℝ) - 3 / 2 < t₀ 0 ∧ t₀ 0 < (n : ℝ) - 1
      · rcases hS with ⟨t₀, ht₀, hlo, hhi⟩
        refine ⟨((n : ℝ) - 1) - t₀ 0, by linarith, fun t ht ⟨h1, h2⟩ ↦ ?_⟩
        have hlt : t 0 < (n : ℝ) - 1 := by
          by_contra hge; push Not at hge; exact hno_mid t ht ⟨hge, h2⟩
        have htne : t ≠ t₀ := fun h ↦ by rw [h] at h1; linarith
        have h1le := hsep t ht t₀ ht₀ htne
        rw [abs_of_pos (by linarith)] at h1le
        linarith
      · push Not at hS
        refine ⟨1 / 2, by norm_num, fun t ht ⟨h1, h2⟩ ↦ ?_⟩
        have hlt : t 0 < (n : ℝ) - 1 := by
          by_contra hge; push Not at hge; exact hno_mid t ht ⟨hge, h2⟩
        linarith [hS t ht (by linarith)]
    rcases hex_eps with ⟨ε, hε, hgap⟩
    have hsub : vec1 '' Set.Ioo ((n : ℝ) - ε) (n : ℝ) ⊆
        Set.univ \ ⋃ t ∈ T, t +ᵥ unitCube 1 := by
      rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      refine ⟨Set.mem_univ _, fun hmem ↦ ?_⟩
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.mp hmem
      rw [mem_vadd_unitCube_one_iff, vec1_apply, Set.mem_Icc] at hxt
      exact hgap t ht ⟨by linarith, by linarith⟩
    have hpos : (0 : ℝ≥0∞) < volume (vec1 '' Set.Ioo ((n : ℝ) - ε) (n : ℝ)) := by
      rw [volume_vec1_image_of_measurableSet measurableSet_Ioo, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hle : volume (vec1 '' Set.Ioo ((n : ℝ) - ε) (n : ℝ)) ≤ 0 :=
      (measure_mono hsub).trans_eq hT.volume_univ_sdiff
    exact (lt_of_lt_of_le hpos hle).false
  have hall : ∀ n : ℤ, vec1 (n : ℝ) ∈ T := fun n ↦ by
    refine Int.induction_on n (by simpa using h0) ?_ ?_
    · intro k ih; exact_mod_cast hsucc (k : ℤ) ih
    · intro k ih; exact_mod_cast hpred (-(k : ℤ)) ih
  ext t
  rw [range_zLatticeVec_one]
  constructor
  · intro ht
    set n : ℤ := ⌊t 0⌋
    have hlo : (n : ℝ) ≤ t 0 := Int.floor_le (t 0)
    have hhi : t 0 < (n : ℝ) + 1 := Int.lt_floor_add_one (t 0)
    have heq : t = vec1 (n : ℝ) := by
      by_contra hne
      have h1le := hsep t ht (vec1 (n : ℝ)) (hall n) hne
      rw [vec1_apply, abs_of_nonneg (by linarith)] at h1le
      linarith
    exact ⟨n, trivial, heq.symm⟩
  · rintro ⟨n, -, rfl⟩
    exact hall n

end Papers.arxiv_2404_18690
