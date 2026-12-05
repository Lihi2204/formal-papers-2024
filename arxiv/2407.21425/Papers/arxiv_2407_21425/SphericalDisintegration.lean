module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Barski, Rafał Łochowski, "On the reducibility of affine models with dependent Lévy
factors", arXiv:2407.21425 (v1), https://arxiv.org/abs/2407.21425. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2407_21425.PolarCoordinates

import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# `d`-Dimensional Polar Integration and Spherical Disintegration

Inductive `d`-dimensional Lebesgue polar change of variables on `EuclideanSpace ℝ (Fin d)`,
open-positivity and proper-subspace nullity of `polarSphereMeasure`, spherical disintegration of
jump measures with densities `g(x) dx`, and the `(0, 1]` first-moment divergence equivalence for
`arXiv:2407.21425v1` (`\label{sec o Laplacach dla gestosci wiki}`).

## Main declarations

* `Papers.«arxiv-2407.21425».lintegral_euclidean_polar`
* `Papers.«arxiv-2407.21425».polarSphereMeasure`
* `Papers.«arxiv-2407.21425».polarSphereMeasure_open_pos`
* `Papers.«arxiv-2407.21425».ae_polarSphereMeasure_spherePolarWeight_pos`
* `Papers.«arxiv-2407.21425».polarSphereMeasure_subspace_inter_eq_zero`
* `Papers.«arxiv-2407.21425».polarRadialMeasure`
* `Papers.«arxiv-2407.21425».lintegral_withDensity_polarSphereMeasure`
* `Papers.«arxiv-2407.21425».integral_withDensity_polarSphereMeasure`
* `Papers.«arxiv-2407.21425».setLIntegral_Ioc_polarRadialMeasure_eq_top_iff`
* `Papers.«arxiv-2407.21425».sphericalSurfaceMeasure`
* `Papers.«arxiv-2407.21425».surfaceRadialMeasure`
* `Papers.«arxiv-2407.21425».lintegral_withDensity_sphericalSurfaceMeasure`
* `Papers.«arxiv-2407.21425».setLIntegral_Ioc_surfaceRadialMeasure_eq_top_iff`
* `Papers.«arxiv-2407.21425».support_restrict_sphericalSurfaceMeasure_eq_of_regularClosed`

## Source correspondence

* `arXiv:2407.21425v1`, Section 3.1.1 (`\label{sec o Laplacach dla gestosci wiki}`), equations
  `\label{wzorek wiki}`, `\label{rozkład sferyczny z gestoscia}`, `\label{mathcal G}`, and
  `\label{wzor na gamma wiki}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2407_21425

section PolarIntegration

private lemma setLIntegral_Ioo_neg_pi_pi_eq_Icc_two_pi {F : ℝ → ℝ≥0∞}
    (hper : ∀ θ, F (θ + 2 * Real.pi) = F θ) :
    ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, F θ = ∫⁻ θ in Set.Icc 0 (2 * Real.pi), F θ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hae₁ : (Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi : Set ℝ) =ᵐ[volume]
      Set.Ioo (-Real.pi) Real.pi := by
    symm
    rw [ae_eq_set]
    refine ⟨?_,
      measure_mono_null (t := ∅) (fun x ⟨hx_u, hx_not⟩ ↦ hx_not
        (by rcases hx_u with hx | hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
        measure_empty⟩
    refine measure_mono_null (t := {0}) (fun x ⟨⟨hx1, hx2⟩, hnot⟩ ↦ ?_) Real.volume_singleton
    simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
    exact Set.mem_singleton_iff.mpr
      (le_antisymm (hnot.2.resolve_right (by linarith)) (hnot.1.resolve_left (by linarith)))
  have hae₂ : (Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) : Set ℝ) =ᵐ[volume]
      Set.Icc 0 (2 * Real.pi) := by
    symm
    rw [ae_eq_set]
    refine ⟨?_,
      measure_mono_null (t := ∅) (fun x ⟨hx_u, hx_not⟩ ↦ hx_not
        (by rcases hx_u with hx | hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩))
        measure_empty⟩
    refine measure_mono_null (t := {0, Real.pi, 2 * Real.pi}) (fun x ⟨⟨hx1, hx2⟩, hnot⟩ ↦ ?_)
      ((Set.toFinite _).countable.measure_zero volume)
    simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
    rcases lt_trichotomy x Real.pi with hlt | rfl | hgt
    · simp [le_antisymm (hnot.1.resolve_right (by linarith)) hx1]
    · simp
    · simp [le_antisymm hx2 (hnot.2.resolve_left (by linarith))]
  have hdisj₁ : Disjoint (Set.Ioo (-Real.pi) 0) (Set.Ioo 0 Real.pi) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ lt_irrefl (0 : ℝ) (lt_trans hx₂.1 hx₁.2)
  have hdisj₂ : Disjoint (Set.Ioo 0 Real.pi) (Set.Ioo Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ lt_irrefl Real.pi (lt_trans hx₂.1 hx₁.2)
  have hshift : ∫⁻ θ in Set.Ioo (-Real.pi) 0, F θ = ∫⁻ θ in Set.Ioo Real.pi (2 * Real.pi), F θ := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_add_right_eq_self
        (fun θ ↦ (Set.Ioo Real.pi (2 * Real.pi)).indicator F θ) (2 * Real.pi)]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) 0
    · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem
        (show θ + 2 * Real.pi ∈ Set.Ioo Real.pi (2 * Real.pi) from
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩), hper θ]
    · rw [Set.indicator_of_notMem hθ, Set.indicator_of_notMem
        (show θ + 2 * Real.pi ∉ Set.Ioo Real.pi (2 * Real.pi) from
          fun hm ↦ hθ ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
  rw [← setLIntegral_congr hae₁, ← setLIntegral_congr hae₂,
    lintegral_union measurableSet_Ioo hdisj₁, lintegral_union measurableSet_Ioo hdisj₂,
    hshift, add_comm]

private lemma lintegral_polarCoord_slice {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ p : ℝ × ℝ, G p = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal r * G (r * Real.cos θ, r * Real.sin θ) := by
  rw [← lintegral_comp_polarCoord_symm]
  let T : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hT : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioo
  change ∫⁻ q in T, ENNReal.ofReal q.1 * G (polarCoord.symm q) = _
  have hm : Measurable (T.indicator fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * G (polarCoord.symm q)) :=
    (measurable_fst.ennreal_ofReal.mul (hG.comp continuous_polarCoord_symm.measurable)).indicator hT
  rw [← lintegral_indicator hT, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    lintegral_prod_symm _ hm.aemeasurable, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
  · rw [Set.indicator_of_mem hθ, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : 0 < r
    · rw [Set.indicator_of_mem (⟨hr, hθ⟩ : (r, θ) ∈ T), Set.indicator_of_mem hr]; rfl
    · rw [Set.indicator_of_notMem (fun hm : (r, θ) ∈ T ↦ hr hm.1), Set.indicator_of_notMem hr]
  · rw [Set.indicator_of_notMem hθ]
    exact lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun r ↦
      Set.indicator_of_notMem (fun hm : (r, θ) ∈ T ↦ hθ hm.2) _)

private lemma lintegral_upperHalfPlane_polar {G : ℝ × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x₀ : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ), G (x₀, ρ) = ∫⁻ θ in Set.Icc 0 Real.pi,
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal r * G (r * Real.cos θ, r * Real.sin θ) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hprod : ∫⁻ x₀ : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ), G (x₀, ρ) = ∫⁻ p : ℝ × ℝ, S.indicator G p := by
    symm; rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod _ (hG.indicator hS).aemeasurable]
    refine lintegral_congr fun x₀ ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioi]; refine lintegral_congr fun ρ ↦ ?_
    by_cases hρ : 0 < ρ
    · rw [Set.indicator_of_mem (⟨trivial, hρ⟩ : (x₀, ρ) ∈ S), Set.indicator_of_mem hρ]
    · rw [Set.indicator_of_notMem (fun h : (x₀, ρ) ∈ S ↦ hρ h.2), Set.indicator_of_notMem hρ]
  rw [hprod, lintegral_polarCoord_slice (hG.indicator hS),
    ← setLIntegral_congr (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := Real.pi)),
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun θ ↦ ?_
  by_cases hθ : θ ∈ Set.Ioo 0 Real.pi
  · rw [Set.indicator_of_mem (⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩ :
      θ ∈ Set.Ioo (-Real.pi) Real.pi), Set.indicator_of_mem hθ]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [Set.indicator_of_mem (⟨trivial, mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)⟩ :
      (r * Real.cos θ, r * Real.sin θ) ∈ S)]
  · rw [Set.indicator_of_notMem hθ]
    by_cases hθ_wide : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hθ_wide]
      refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
      have hsin_le : Real.sin θ ≤ 0 := by
        by_contra hpos; push Not at hpos; apply hθ; refine ⟨?_, hθ_wide.2⟩
        by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with rfl | hneg
        · simp at hpos
        · linarith [Real.sin_neg_of_neg_of_neg_pi_lt hneg hθ_wide.1]
      simp [Set.indicator_of_notMem (fun hm : (r * Real.cos θ, r * Real.sin θ) ∈ S ↦
        not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hr) hsin_le) hm.2)]
    · rw [Set.indicator_of_notMem hθ_wide]

private def euclideanConsEquiv (n : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  (MeasurableEquiv.refl ℝ |>.prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))

private lemma euclideanConsEquiv_apply_zero {n : ℕ} (x₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    euclideanConsEquiv n (x₀, y) 0 = x₀ := rfl

private lemma euclideanConsEquiv_apply_succ {n : ℕ} (x₀ : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (k : Fin n) : euclideanConsEquiv n (x₀, y) k.succ = y k := rfl

private lemma measurePreserving_euclideanConsEquiv (n : ℕ) :
    MeasurePreserving (euclideanConsEquiv n) volume volume :=
  ((MeasurePreserving.id volume).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))).trans
      (((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm).trans
        (PiLp.volume_preserving_toLp (Fin (n + 1))))

private lemma euclideanConsEquiv_polar {m : ℕ} (r θ : ℝ) (β : Fin (m + 1) → ℝ) :
    euclideanConsEquiv (m + 2)
        (r * Real.cos θ, (r * Real.sin θ) • hypersphericalToEuclidean (d := m + 2) β) =
      r • hypersphericalToEuclidean (d := m + 3) (Fin.cons θ β) := by
  ext i; refine Fin.cases ?_ (fun k ↦ ?_) i
  · rw [euclideanConsEquiv_apply_zero]
    change r * Real.cos θ = r * hypersphericalToEuclidean (d := (m + 1) + 2) (Fin.cons θ β) 0
    rw [hypersphericalToEuclidean_zero, Fin.cons_zero]
  · rw [euclideanConsEquiv_apply_succ]
    change (r * Real.sin θ) * hypersphericalToEuclidean (d := m + 2) β k =
      r * hypersphericalToEuclidean (d := (m + 1) + 2) (Fin.cons θ β) k.succ
    rw [hypersphericalToEuclidean_succ (m := m + 1)]
    simp only [Fin.cons_zero, Fin.cons_succ]; ring

/-- **`d`-dimensional Lebesgue polar change of variables** (`d ≥ 2`): for any nonnegative
measurable function `h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞`, the Lebesgue integral of `h` equals
the iterated integral over `α ∈ polarAngleBox d` and `r ∈ (0, ∞)` against the Jacobian weight
`r ^ (d - 1) * polarSineWeight α`. -/
theorem lintegral_euclidean_polar {d : ℕ} (hd : 2 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), h x =
      ∫⁻ α in polarAngleBox d, ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1) * polarSineWeight α) *
          h (r • hypersphericalToEuclidean α) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  induction m with
  | zero =>
    let e₂ : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
      (MeasurableEquiv.finTwoArrow.symm).trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
    have hmp₂ : MeasurePreserving e₂ volume volume :=
      (volume_preserving_finTwoArrow ℝ).symm.trans (PiLp.volume_preserving_toLp (Fin 2))
    rw [← hmp₂.lintegral_comp_emb e₂.measurableEmbedding,
      lintegral_polarCoord_slice (G := fun p ↦ h (e₂ p)) (hh.comp e₂.measurable),
      setLIntegral_Ioo_neg_pi_pi_eq_Icc_two_pi (fun θ ↦ by
        simp [Real.cos_add_two_pi, Real.sin_add_two_pi])]
    let e₁ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp₁ : MeasurePreserving e₁ volume volume := volume_preserving_funUnique (Fin 1) ℝ
    have hbox₂ : polarAngleBox 2 = e₁ ⁻¹' Set.Icc 0 (2 * Real.pi) := by
      ext α; simp only [mem_polarAngleBox, Set.mem_preimage, e₁, MeasurableEquiv.funUnique_apply]
      exact ⟨fun ⟨_, h2⟩ ↦ h2 0 rfl, fun h0 ↦ ⟨fun _ hk ↦ by omega, fun k _ ↦ by
        fin_cases k; exact h0⟩⟩
    conv_lhs =>
      rw [← hmp₁.setLIntegral_comp_preimage_emb e₁.measurableEmbedding, ← hbox₂]
    refine setLIntegral_congr_fun (measurableSet_polarAngleBox 2) fun α _ ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have heq_vec : e₂ (r * Real.cos (α 0), r * Real.sin (α 0)) =
        r • hypersphericalToEuclidean (d := 2) α := by
      ext i; fin_cases i
      · simp [e₂]
      · change (e₂ (r * Real.cos (α 0), r * Real.sin (α 0))) 1 =
          r * hypersphericalToEuclidean (d := 2) α ((0 : Fin 1).succ)
        rw [hypersphericalToEuclidean_succ (m := 0)]; simp [e₂]
    simp [e₁, heq_vec]
  | succ m ih =>
    change ∫⁻ x : EuclideanSpace ℝ (Fin (m + 3)), h x =
      ∫⁻ α : Fin (m + 2) → ℝ in polarAngleBox (m + 3), ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (m + 2) * polarSineWeight (d := m + 3) α) *
          h (r • hypersphericalToEuclidean (d := m + 3) α)
    have hmp := measurePreserving_euclideanConsEquiv (m + 2)
    rw [← hmp.lintegral_comp_emb (euclideanConsEquiv (m + 2)).measurableEmbedding,
      show (volume : Measure (ℝ × EuclideanSpace ℝ (Fin (m + 2)))) = volume.prod volume from rfl,
      lintegral_prod (fun a ↦ h (euclideanConsEquiv (m + 2) a))
        (hh.comp (euclideanConsEquiv (m + 2)).measurable).aemeasurable]
    have hinner : ∀ x₀ : ℝ,
        ∫⁻ y : EuclideanSpace ℝ (Fin (m + 2)), h (euclideanConsEquiv (m + 2) (x₀, y)) =
          ∫⁻ β in polarAngleBox (m + 2), ∫⁻ ρ in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (ρ ^ (m + 1) * polarSineWeight (d := m + 2) β) *
              h (euclideanConsEquiv (m + 2) (x₀, ρ • hypersphericalToEuclidean (d := m + 2) β)) :=
      fun x₀ ↦ ih (by omega) (hh.comp ((euclideanConsEquiv (m + 2)).measurable.comp
        (Measurable.prodMk measurable_const measurable_id)))
    simp_rw [hinner]
    have hswap_meas : Measurable fun p : ℝ × (Fin (m + 1) → ℝ) ↦
        ∫⁻ ρ in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (ρ ^ (m + 1) * polarSineWeight (d := m + 2) p.2) *
            h (euclideanConsEquiv (m + 2)
              (p.1, ρ • hypersphericalToEuclidean (d := m + 2) p.2)) := by
      refine Measurable.lintegral_prod_right'
        (f := fun q : (ℝ × (Fin (m + 1) → ℝ)) × ℝ ↦
          ENNReal.ofReal (q.2 ^ (m + 1) * polarSineWeight (d := m + 2) q.1.2) *
            h (euclideanConsEquiv (m + 2)
              (q.1.1, q.2 • hypersphericalToEuclidean (d := m + 2) q.1.2)))
        (Measurable.mul ?_ ?_)
      · exact ((measurable_snd.pow_const (m + 1)).mul
          ((measurable_polarSineWeight (d := m + 2)).comp
            (measurable_snd.comp measurable_fst))).ennreal_ofReal
      · exact hh.comp ((euclideanConsEquiv (m + 2)).measurable.comp (Measurable.prodMk
          (measurable_fst.comp measurable_fst)
          (measurable_snd.smul ((measurable_hypersphericalToEuclidean (d := m + 2)).comp
            (measurable_snd.comp measurable_fst)))))
    rw [lintegral_lintegral_swap hswap_meas.aemeasurable]
    let e_ang : ℝ × (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 2) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0).symm
    have he_ang (θ : ℝ) (β : Fin (m + 1) → ℝ) : e_ang (θ, β) = Fin.cons θ β := by simp [e_ang]
    have hmp_ang : MeasurePreserving e_ang volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0).symm
    have hbox_succ :
        e_ang ⁻¹' polarAngleBox (m + 3) = Set.Icc 0 Real.pi ×ˢ polarAngleBox (m + 2) := by
      ext ⟨θ, β⟩; simp only [Set.mem_preimage, Set.mem_prod, he_ang]
      rw [mem_polarAngleBox_succ (m := m)]; simp
    have hRHS_split :
        (∫⁻ α : Fin (m + 2) → ℝ in polarAngleBox (m + 3), ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (m + 2) * polarSineWeight (d := m + 3) α) *
              h (r • hypersphericalToEuclidean (d := m + 3) α)) =
          ∫⁻ β in polarAngleBox (m + 2), ∫⁻ θ in Set.Icc 0 Real.pi, ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (m + 2) * polarSineWeight (d := m + 3) (Fin.cons θ β)) *
              h (r • hypersphericalToEuclidean (d := m + 3) (Fin.cons θ β)) := by
      rw [← hmp_ang.setLIntegral_comp_preimage_emb e_ang.measurableEmbedding, hbox_succ]
      have hm_rhs : Measurable fun p : ℝ × (Fin (m + 1) → ℝ) ↦
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (m + 2) * polarSineWeight (d := m + 3) (e_ang p)) *
              h (r • hypersphericalToEuclidean (d := m + 3) (e_ang p)) :=
        Measurable.lintegral_prod_right'
          (f := fun q : (ℝ × (Fin (m + 1) → ℝ)) × ℝ ↦
            ENNReal.ofReal (q.2 ^ (m + 2) * polarSineWeight (d := m + 3) (e_ang q.1)) *
              h (q.2 • hypersphericalToEuclidean (d := m + 3) (e_ang q.1)))
          (Measurable.mul
            (((measurable_snd.pow_const (m + 2)).mul
              ((measurable_polarSineWeight (d := m + 3)).comp
                (e_ang.measurable.comp measurable_fst))).ennreal_ofReal)
            (hh.comp (measurable_snd.smul ((measurable_hypersphericalToEuclidean (d := m + 3)).comp
              (e_ang.measurable.comp measurable_fst)))))
      rw [show (volume : Measure (ℝ × (Fin (m + 1) → ℝ))) = volume.prod volume from rfl,
        ← Measure.prod_restrict,
        lintegral_prod_symm (fun p ↦ ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (m + 2) * polarSineWeight (d := m + 3) (e_ang p)) *
            h (r • hypersphericalToEuclidean (d := m + 3) (e_ang p))) hm_rhs.aemeasurable]
      refine setLIntegral_congr_fun (measurableSet_polarAngleBox (m + 2)) fun β _ ↦ ?_
      refine setLIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
      simp only [he_ang]
    rw [hRHS_split]
    refine setLIntegral_congr_fun (measurableSet_polarAngleBox (m + 2)) fun β _ ↦ ?_
    have hm_G : Measurable fun q : ℝ × ℝ ↦
        ENNReal.ofReal (q.2 ^ (m + 1) * polarSineWeight (d := m + 2) β) *
          h (euclideanConsEquiv (m + 2)
            (q.1, q.2 • hypersphericalToEuclidean (d := m + 2) β)) :=
      Measurable.mul ((measurable_snd.pow_const (m + 1)).mul measurable_const).ennreal_ofReal
        (hh.comp ((euclideanConsEquiv (m + 2)).measurable.comp
          (Measurable.prodMk measurable_fst (measurable_snd.smul measurable_const))))
    rw [lintegral_upperHalfPlane_polar hm_G]
    refine setLIntegral_congr_fun measurableSet_Icc fun θ _ ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [euclideanConsEquiv_polar r θ β, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hr)]
    congr 2; rw [polarSineWeight_succ (m := m)]; simp only [Fin.cons_zero, Fin.cons_succ]
    change r * ((r * Real.sin θ) ^ (m + 1) * polarSineWeight (d := m + 2) β) =
      r ^ (m + 2) * (Real.sin θ ^ (m + 1) * polarSineWeight (d := m + 2) β)
    ring

/-- The spherical pushforward measure on `𝕊^{d-1}` (`d ≥ 2`) defined as the image of Lebesgue
measure restricted to `polarAngleBox d` under `hypersphericalMap hd`. -/
noncomputable def polarSphereMeasure (d : ℕ) (hd : 2 ≤ d) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  Measure.map (hypersphericalMap hd) (volume.restrict (polarAngleBox d))

theorem polarSphereMeasure_def (d : ℕ) (hd : 2 ≤ d) :
    polarSphereMeasure d hd =
      Measure.map (hypersphericalMap hd) (volume.restrict (polarAngleBox d)) := by
  unfold polarSphereMeasure; rfl

@[simp, grind =]
theorem polarSphereMeasure_apply {d : ℕ} (hd : 2 ≤ d)
    {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hs : MeasurableSet s) :
    polarSphereMeasure d hd s = volume (polarAngleBox d ∩ hypersphericalMap hd ⁻¹' s) := by
  rw [polarSphereMeasure_def, Measure.map_apply (measurable_hypersphericalMap hd) hs,
    Measure.restrict_apply ((measurable_hypersphericalMap hd) hs), Set.inter_comm]

/-- `polarSphereMeasure d hd` is a finite measure on `𝕊^{d-1}`. -/
instance instIsFiniteMeasurePolarSphereMeasure {d : ℕ} (hd : 2 ≤ d) :
    IsFiniteMeasure (polarSphereMeasure d hd) := by
  rw [polarSphereMeasure_def]
  have : Fact (volume (polarAngleBox d) < ⊤) := ⟨volume_polarAngleBox_lt_top d⟩
  exact Measure.isFiniteMeasure_map _ _

/-- Every nonempty open subset of `𝕊^{d-1}` (`d ≥ 2`) has strictly positive
`polarSphereMeasure`. -/
theorem polarSphereMeasure_open_pos {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < polarSphereMeasure d hd U := by
  rw [pos_iff_ne_zero]; intro hzero
  rcases isOpen_induced_iff.mp hU with ⟨V, hV_open, rfl⟩
  rcases hne with ⟨⟨ξ₀, hξ₀_sph⟩, hξ₀_mem⟩
  have hξ₀_norm : ‖ξ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hξ₀_sph
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ₀_norm; norm_num at hξ₀_norm
  let W : Set (EuclideanSpace ℝ (Fin d)) := {x | x ≠ 0 ∧ ‖x‖⁻¹ • x ∈ V}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨hx_ne, hx_V⟩
    have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖⁻¹ • y) x :=
      (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx_ne)).smul continuousAt_id
    exact Filter.inter_mem (isOpen_compl_singleton.mem_nhds hx_ne)
      (hcont.preimage_mem_nhds (hV_open.mem_nhds hx_V))
  have hW_pos : 0 < volume W :=
    hW_open.measure_pos volume ⟨ξ₀, hξ₀_ne, by simpa [hξ₀_norm] using hξ₀_mem⟩
  rw [← lintegral_indicator_one hW_open.measurableSet,
    lintegral_euclidean_polar hd (measurable_one.indicator hW_open.measurableSet)] at hW_pos
  have hpre_zero : (volume.restrict (polarAngleBox d))
      (hypersphericalMap hd ⁻¹' (Subtype.val ⁻¹' V)) = 0 := by
    rwa [polarSphereMeasure_def, Measure.map_apply (measurable_hypersphericalMap hd)
      (hV_open.measurableSet.preimage measurable_subtype_coe)] at hzero
  refine hW_pos.ne' (lintegral_eq_zero_of_ae_eq_zero ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hpre_zero] with α hα_not
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  have hnotW : r • hypersphericalToEuclidean α ∉ W := fun hm ↦ hα_not (by
    have hnorm_smul : ‖r • hypersphericalToEuclidean α‖ = r := by
      rw [norm_smul, norm_hypersphericalToEuclidean hd α, mul_one, Real.norm_of_nonneg hr.le]
    simpa [hnorm_smul, inv_smul_smul₀ hr.ne'] using hm.2)
  simp [Set.indicator_of_notMem hnotW]

/-- `polarSphereMeasure d hd` is an open-positive measure on `𝕊^{d-1}`. -/
instance instIsOpenPosMeasurePolarSphereMeasure {d : ℕ} (hd : 2 ≤ d) :
    (polarSphereMeasure d hd).IsOpenPosMeasure :=
  ⟨fun _ hU hne ↦ (polarSphereMeasure_open_pos hd hU hne).ne'⟩

/-- `spherePolarWeight` is strictly positive `polarSphereMeasure`-almost everywhere on
`𝕊^{d-1}`. -/
theorem ae_polarSphereMeasure_spherePolarWeight_pos {d : ℕ} (hd : 2 ≤ d) :
    ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂polarSphereMeasure d hd,
      0 < spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d)) := by
  rw [ae_iff]
  have hm_set : MeasurableSet {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ¬ 0 < spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))} := by
    have heq : {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ¬ 0 < spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))} =
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) ⁻¹' Set.Iic (0 : ℝ) := by ext; simp
    rw [heq]
    exact measurableSet_Iic.preimage (measurable_spherePolarWeight.comp measurable_subtype_coe)
  rw [polarSphereMeasure_apply hd hm_set]
  have hsub : polarAngleBox d ∩ hypersphericalMap hd ⁻¹'
        {ξ | ¬ 0 < spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))} ⊆
      ⋃ k : Fin (d - 2),
        {α : Fin (d - 1) → ℝ | α ⟨k.1, by omega⟩ = 0 ∨ α ⟨k.1, by omega⟩ = Real.pi} := by
    rintro α ⟨hα_box, hα_le⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_lt, coe_hypersphericalMap,
      ← polarSineWeight_eq_spherePolarWeight hd hα_box] at hα_le
    have hzero : polarSineWeight α = 0 :=
      le_antisymm hα_le (polarSineWeight_nonneg_of_mem_polarAngleBox hα_box)
    rw [polarSineWeight_def] at hzero
    rcases Finset.prod_eq_zero_iff.mp hzero with ⟨k, _, hk0⟩
    have hsin0 : Real.sin (α ⟨k.1, by omega⟩) = 0 := (pow_eq_zero_iff (by omega)).mp hk0
    have hk_mem := hα_box.1 ⟨k.1, by omega⟩ (by simp; omega)
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    by_contra hne_end; rcases not_or.mp hne_end with ⟨hne0, hnepi⟩
    exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hk_mem.1 (Ne.symm hne0))
      (lt_of_le_of_ne hk_mem.2 hnepi)).ne' hsin0
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  let i₀ : Fin (d - 1) := ⟨k.1, by omega⟩
  have hpi : {α : Fin (d - 1) → ℝ | α i₀ = 0 ∨ α i₀ = Real.pi} =
      Set.univ.pi fun j : Fin (d - 1) ↦ if j = i₀ then ({0, Real.pi} : Set ℝ) else Set.univ := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i₀⟩
    split_ifs with hj
    · subst hj; simpa using h
    · trivial
  rw [hpi, volume_pi_pi]
  exact Finset.prod_eq_zero (i := i₀) (Finset.mem_univ _)
    (by simp [(Set.toFinite ({0, Real.pi} : Set ℝ)).countable.measure_zero volume])

/-- Every proper linear subspace `V ⊊ EuclideanSpace ℝ (Fin d)` (`d ≥ 2`) intersects the unit
sphere in a `polarSphereMeasure`-null set. -/
theorem polarSphereMeasure_subspace_inter_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hV : V ≠ ⊤) :
    polarSphereMeasure d hd
      {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        (ξ : EuclideanSpace ℝ (Fin d)) ∈ V} = 0 := by
  have hV_closed : IsClosed (V : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.isClosed_of_finiteDimensional V
  have hV_vol : volume (V : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume V hV
  have hmeas_set : MeasurableSet
      {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | (ξ : EuclideanSpace ℝ (Fin d)) ∈ V} :=
    (hV_closed.preimage continuous_subtype_val).measurableSet
  rw [polarSphereMeasure_apply hd hmeas_set]
  let S_box : Set (Fin (d - 1) → ℝ) :=
    polarAngleBox d ∩ hypersphericalMap hd ⁻¹'
      {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 | (ξ : EuclideanSpace ℝ (Fin d)) ∈ V}
  have hS_meas : MeasurableSet S_box :=
    (measurableSet_polarAngleBox d).inter (hmeas_set.preimage (measurable_hypersphericalMap hd))
  rw [← lintegral_indicator_one hV_closed.measurableSet,
    lintegral_euclidean_polar hd (measurable_one.indicator hV_closed.measurableSet)] at hV_vol
  have hae_box : ∀ᵐ α ∂volume.restrict (polarAngleBox d),
      (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (d - 1) * polarSineWeight α) *
        (V : Set (EuclideanSpace ℝ (Fin d))).indicator 1 (r • hypersphericalToEuclidean α)) = 0 :=
    (lintegral_eq_zero_iff (Measurable.lintegral_prod_right'
      (f := fun p : (Fin (d - 1) → ℝ) × ℝ ↦
        ENNReal.ofReal (p.2 ^ (d - 1) * polarSineWeight p.1) *
          (V : Set (EuclideanSpace ℝ (Fin d))).indicator 1 (p.2 • hypersphericalToEuclidean p.1))
      (((measurable_snd.pow_const _).mul
        ((measurable_polarSineWeight (d := d)).comp measurable_fst)).ennreal_ofReal.mul
        ((measurable_one.indicator hV_closed.measurableSet).comp
          (measurable_snd.smul ((measurable_hypersphericalToEuclidean (d := d)).comp
            measurable_fst)))))).mp hV_vol
  have hae_w : ∀ᵐ α ∂volume.restrict (polarAngleBox d),
      0 < spherePolarWeight (hypersphericalToEuclidean (d := d) α) :=
    (ae_map_iff (measurable_hypersphericalMap hd).aemeasurable
      (measurableSet_lt measurable_const
        (measurable_spherePolarWeight.comp measurable_subtype_coe))).mp
      (ae_polarSphereMeasure_spherePolarWeight_pos hd)
  have hS_sub : S_box ⊆ polarAngleBox d := Set.inter_subset_left
  have hS_eq : volume S_box = (volume.restrict (polarAngleBox d)) S_box := by
    rw [Measure.restrict_apply hS_meas, Set.inter_eq_left.mpr hS_sub]
  change volume S_box = 0
  rw [hS_eq]
  refine measure_mono_null (s := S_box) ?_
    (measure_union_null (ae_iff.mp hae_box) (ae_iff.mp hae_w))
  rintro α ⟨hα_box, hα_V⟩
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_lt]
  by_cases hw : spherePolarWeight (hypersphericalToEuclidean (d := d) α) ≤ 0
  · exact Or.inr hw
  · push Not at hw
    left
    have hsin_pos : 0 < polarSineWeight (d := d) α := by
      rw [polarSineWeight_eq_spherePolarWeight hd hα_box]; exact hw
    have hrad_pos : 0 < ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (d - 1) * polarSineWeight (d := d) α) *
          (V : Set (EuclideanSpace ℝ (Fin d))).indicator 1
            (r • hypersphericalToEuclidean (d := d) α) := by
      have hm_rad : Measurable fun r : ℝ ↦
          ENNReal.ofReal (r ^ (d - 1) * polarSineWeight (d := d) α) *
            (V : Set (EuclideanSpace ℝ (Fin d))).indicator 1
              (r • hypersphericalToEuclidean (d := d) α) :=
        (((measurable_id.pow_const _).mul measurable_const).ennreal_ofReal).mul
          ((measurable_one.indicator hV_closed.measurableSet).comp
            (measurable_id.smul measurable_const))
      rw [pos_iff_ne_zero, ne_eq, lintegral_eq_zero_iff hm_rad]
      intro hae0
      have hne0 : volume.restrict (Set.Ioi (0 : ℝ)) ≠ 0 := by
        simp [Measure.restrict_eq_zero]
      have : Filter.NeBot (ae (volume.restrict (Set.Ioi (0 : ℝ)))) := ae_neBot.mpr hne0
      have h1 : ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)), (0 : ℝ) < r :=
        ae_restrict_mem measurableSet_Ioi
      have hex : ∃ r : ℝ,
          ENNReal.ofReal (r ^ (d - 1) * polarSineWeight (d := d) α) *
            (V : Set (EuclideanSpace ℝ (Fin d))).indicator 1
              (r • hypersphericalToEuclidean (d := d) α) = 0 ∧ 0 < r :=
        (hae0.and h1).exists
      rcases hex with ⟨r, hr_eq, hr_pos⟩
      have hmemV : r • hypersphericalToEuclidean (d := d) α ∈ V := V.smul_mem r hα_V
      rw [Set.indicator_of_mem hmemV, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hr_eq
      linarith [mul_pos (pow_pos hr_pos (d - 1)) hsin_pos]
    exact hrad_pos.ne'

/-- The radial measure `γ_ξ(dr) = g(r ξ) r^{d-1} spherePolarWeight(ξ) dr` on `(0, ∞)`. -/
noncomputable def polarRadialMeasure {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun r ↦
    ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1) *
      spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d)))

theorem polarRadialMeasure_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    polarRadialMeasure g ξ = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun r ↦
      ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1) *
        spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) := by unfold polarRadialMeasure; rfl

/-- `polarRadialMeasure g ξ` assigns measure `0` to `(-∞, 0]`. -/
@[simp]
theorem polarRadialMeasure_Iic_zero {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    polarRadialMeasure g ξ (Set.Iic 0) = 0 := by
  rw [polarRadialMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]; simp

/-- Lower Lebesgue integral over `(0, ∞)` against `polarRadialMeasure g ξ`. -/
theorem setLIntegral_polarRadialMeasure_Ioi {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioi (0 : ℝ), φ r ∂polarRadialMeasure g ξ =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1) *
          spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) * φ r := by
  have hw : Measurable fun r : ℝ ↦ ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) *
      r ^ (d - 1) * spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) :=
    (((hg.comp (measurable_id.smul measurable_const)).mul
      (measurable_id.pow_const _)).mul measurable_const).ennreal_ofReal
  rw [polarRadialMeasure_def, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict_of_subset Subset.rfl,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]

/-- Measurability of `ξ ↦ ∫⁻ r in (0, ∞), h(r ξ) ∂(polarRadialMeasure g ξ)`. -/
theorem measurable_lintegral_polarRadialMeasure {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ),
        h (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂polarRadialMeasure g ξ := by
  have hcongr : (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ), h (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂polarRadialMeasure g ξ) =
    fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1) *
        spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) *
        h (r • (ξ : EuclideanSpace ℝ (Fin d))) :=
    funext fun ξ ↦ setLIntegral_polarRadialMeasure_Ioi hg ξ _
  rw [hcongr]
  have hsmul : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      p.2 • (p.1 : EuclideanSpace ℝ (Fin d)) :=
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable
  exact Measurable.lintegral_prod_right'
    (f := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      ENNReal.ofReal (g (p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) * p.2 ^ (d - 1) *
        spherePolarWeight (p.1 : EuclideanSpace ℝ (Fin d))) *
        h (p.2 • (p.1 : EuclideanSpace ℝ (Fin d)))) <| Measurable.mul
    ((((hg.comp hsmul).mul (measurable_snd.pow_const _)).mul
      (measurable_spherePolarWeight.comp
        (measurable_subtype_coe.comp measurable_fst))).ennreal_ofReal) (hh.comp hsmul)

/-- **Lower Lebesgue spherical disintegration for jump measures with density**. -/
theorem lintegral_withDensity_polarSphereMeasure {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hS : MeasurableSet S)
    (hS_supp : {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) *
        r ^ (d - 1) * spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) ≠ 0} ⊆ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), h x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      ∫⁻ ξ, (∫⁻ r in Set.Ioi (0 : ℝ),
        h (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂polarRadialMeasure g ξ)
        ∂(polarSphereMeasure d hd).restrict S := by
  have h1 := lintegral_withDensity_eq_lintegral_mul volume hg_meas.ennreal_ofReal hh
  simp only [Pi.mul_apply] at h1
  have hgh : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (g x) * h x :=
    hg_meas.ennreal_ofReal.mul hh
  rw [h1, lintegral_euclidean_polar hd hgh]
  let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ≥0∞ := fun ξ ↦
    ∫⁻ r in Set.Ioi (0 : ℝ), h (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂polarRadialMeasure g ξ
  have hΦ_meas : Measurable Φ := measurable_lintegral_polarRadialMeasure hg_meas hh
  have hbox_eq : (∫⁻ α in polarAngleBox d, ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (d - 1) * polarSineWeight α) *
        (ENNReal.ofReal (g (r • hypersphericalToEuclidean α)) *
          h (r • hypersphericalToEuclidean α))) =
      ∫⁻ α in polarAngleBox d, Φ (hypersphericalMap hd α) := by
    refine setLIntegral_congr_fun (measurableSet_polarAngleBox d) fun α hα ↦ ?_
    dsimp [Φ]; rw [setLIntegral_polarRadialMeasure_Ioi hg_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [coe_hypersphericalMap, ← polarSineWeight_eq_spherePolarWeight hd hα, ← mul_assoc,
      mul_comm (ENNReal.ofReal (r ^ (d - 1) * polarSineWeight α)),
      ← ENNReal.ofReal_mul (hg_nn (r • hypersphericalToEuclidean α)), ← mul_assoc]
  rw [hbox_eq, polarSphereMeasure_def, ← lintegral_map hΦ_meas (measurable_hypersphericalMap hd)]
  have hΦ_ind : Φ = S.indicator Φ := by
    ext ξ; by_cases hξ : ξ ∈ S
    · exact (Set.indicator_of_mem hξ Φ).symm
    · rw [Set.indicator_of_notMem hξ]
      let u : EuclideanSpace ℝ (Fin d) := ξ
      have hzero : ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (g (r • u) * r ^ (d - 1) * spherePolarWeight u) = 0 := by
        by_contra hne; exact hξ (hS_supp hne)
      have hw_m : Measurable fun r : ℝ ↦
          ENNReal.ofReal (g (r • u) * r ^ (d - 1) * spherePolarWeight u) :=
        (((hg_meas.comp (measurable_id.smul measurable_const)).mul
          (measurable_id.pow_const _)).mul measurable_const).ennreal_ofReal
      dsimp only [Φ]; rw [setLIntegral_polarRadialMeasure_Ioi hg_meas]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [(lintegral_eq_zero_iff hw_m).mp hzero] with r hr0
      change ENNReal.ofReal (g (r • u) * r ^ (d - 1) * spherePolarWeight u) = 0 at hr0
      change ENNReal.ofReal (g (r • u) * r ^ (d - 1) * spherePolarWeight u) * h (r • u) = 0
      rw [hr0, zero_mul]
  conv_lhs => rw [hΦ_ind]
  exact lintegral_indicator hS Φ

/-- **Bochner spherical integration formula for jump measures with density**. -/
theorem integral_withDensity_polarSphereMeasure {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hS : MeasurableSet S)
    (hS_supp : {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) *
        r ^ (d - 1) * spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) ≠ 0} ⊆ S)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f (volume.withDensity fun x ↦ ENNReal.ofReal (g x))) :
    ∫ x, f x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      ∫ ξ, (∫ r in Set.Ioi (0 : ℝ), f (r • (ξ : EuclideanSpace ℝ (Fin d))) *
        g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1) *
        spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d)))
        ∂(polarSphereMeasure d hd).restrict S := by
  set ν : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  set lam : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (polarSphereMeasure d hd).restrict S
  let f₀ : EuclideanSpace ℝ (Fin d) → ℝ := hf.aemeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf.aemeasurable.measurable_mk
  have hf_ae : f =ᵐ[ν] f₀ := hf.aemeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ ν := hf.congr hf_ae
  rw [integral_congr_ae hf_ae]
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null hf_ae
  have hN_polar : ∫⁻ ξ, (∫⁻ r in Set.Ioi (0 : ℝ),
      N.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
        (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂polarRadialMeasure g ξ) ∂lam = 0 := by
    rw [← lintegral_withDensity_polarSphereMeasure hd hg_meas hg_nn hS hS_supp
      (measurable_one.indicator hN_meas), lintegral_indicator_one hN_meas]; exact hN_null
  have hae_ray_eq : ∀ᵐ (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂lam,
      (∫ r in Set.Ioi (0 : ℝ), f₀ (r • (ξ : EuclideanSpace ℝ (Fin d))) *
          g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1) *
          spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) =
        ∫ r in Set.Ioi (0 : ℝ), f (r • (ξ : EuclideanSpace ℝ (Fin d))) *
          g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1) *
          spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d)) := by
    filter_upwards [(lintegral_eq_zero_iff (measurable_lintegral_polarRadialMeasure hg_meas
      (measurable_one.indicator hN_meas))).mp hN_polar] with ξ hξ_zero
    let u : EuclideanSpace ℝ (Fin d) := ξ
    rw [setLIntegral_polarRadialMeasure_Ioi hg_meas] at hξ_zero
    have hw_meas : Measurable fun r : ℝ ↦
        ENNReal.ofReal (g (r • u) * r ^ (d - 1) * spherePolarWeight u) * N.indicator 1 (r • u) :=
      ((((hg_meas.comp (measurable_id.smul measurable_const)).mul
        (measurable_id.pow_const _)).mul measurable_const).ennreal_ofReal).mul
          ((measurable_one.indicator hN_meas).comp (measurable_id.smul measurable_const))
    refine integral_congr_ae ?_
    filter_upwards [(lintegral_eq_zero_iff hw_meas).mp hξ_zero,
      ae_restrict_mem measurableSet_Ioi] with r hr0 (hr_gt : 0 < r)
    change f₀ (r • u) * g (r • u) * r ^ (d - 1) * spherePolarWeight u =
      f (r • u) * g (r • u) * r ^ (d - 1) * spherePolarWeight u
    by_cases hmem : r • u ∈ N
    · have hr0' : ENNReal.ofReal (g (r • u) * r ^ (d - 1) * spherePolarWeight u) *
          N.indicator 1 (r • u) = 0 := hr0
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hr0'
      have hw_eq : g (r • u) * r ^ (d - 1) * spherePolarWeight u = 0 :=
        le_antisymm hr0' (mul_nonneg (mul_nonneg (hg_nn _) (pow_nonneg hr_gt.le _))
          (spherePolarWeight_nonneg _))
      have hmul_zero (c : ℝ) : c * g (r • u) * r ^ (d - 1) * spherePolarWeight u = 0 := by
        rw [show c * g (r • u) * r ^ (d - 1) * spherePolarWeight u =
          c * (g (r • u) * r ^ (d - 1) * spherePolarWeight u) by ring, hw_eq, mul_zero]
      rw [hmul_zero, hmul_zero]
    · rw [show f (r • u) = f₀ (r • u) by by_contra hne; exact hmem (hN_sub hne)]
  rw [← integral_congr_ae hae_ray_eq]
  let Φ (s : ℝ) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ≥0∞ :=
    ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (s * f₀ (r • (ξ : EuclideanSpace ℝ (Fin d)))) ∂polarRadialMeasure g ξ
  have hΦ_meas (s : ℝ) : Measurable (Φ s) :=
    measurable_lintegral_polarRadialMeasure hg_meas (measurable_const.mul hf₀_meas).ennreal_ofReal
  have hΦ_eq (s : ℝ) : ∫⁻ x, ENNReal.ofReal (s * f₀ x) ∂ν = ∫⁻ ξ, Φ s ξ ∂lam :=
    lintegral_withDensity_polarSphereMeasure hd hg_meas hg_nn hS hS_supp
      (measurable_const.mul hf₀_meas).ennreal_ofReal
  have hlt (s : ℝ) (hs : ∀ y : ℝ, s * y ≤ |y|) : ∫⁻ ξ, Φ s ξ ∂lam < ⊤ := by
    rw [← hΦ_eq s]; refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hf₀_int.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hs _)
  have hpos_lt : ∫⁻ ξ, Φ 1 ξ ∂lam < ⊤ := hlt 1 fun y ↦ by rw [one_mul]; exact le_abs_self y
  have hneg_lt : ∫⁻ ξ, Φ (-1) ξ ∂lam < ⊤ := hlt (-1) fun y ↦ by rw [neg_one_mul]; exact neg_le_abs y
  have hae_pos : ∀ᵐ ξ ∂lam, Φ 1 ξ < ⊤ := ae_lt_top (hΦ_meas 1) hpos_lt.ne
  have hae_neg : ∀ᵐ ξ ∂lam, Φ (-1) ξ < ⊤ := ae_lt_top (hΦ_meas (-1)) hneg_lt.ne
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf₀_int,
    show ∫⁻ x, ENNReal.ofReal (f₀ x) ∂ν = ∫⁻ ξ, Φ 1 ξ ∂lam by simpa only [one_mul] using hΦ_eq 1,
    show ∫⁻ x, ENNReal.ofReal (-f₀ x) ∂ν = ∫⁻ ξ, Φ (-1) ξ ∂lam by
      simpa only [neg_one_mul] using hΦ_eq (-1),
    ← integral_toReal (hΦ_meas 1).aemeasurable hae_pos,
    ← integral_toReal (hΦ_meas (-1)).aemeasurable hae_neg,
    ← integral_sub (integrable_toReal_of_lintegral_ne_top (hΦ_meas 1).aemeasurable hpos_lt.ne)
      (integrable_toReal_of_lintegral_ne_top (hΦ_meas (-1)).aemeasurable hneg_lt.ne)]
  refine integral_congr_ae ?_
  filter_upwards [hae_pos, hae_neg] with ξ hξ_pos hξ_neg
  let u : EuclideanSpace ℝ (Fin d) := ξ
  let ψ : ℝ → ℝ := fun r ↦ f₀ (r • u) * g (r • u) * r ^ (d - 1) * spherePolarWeight u
  have hψ_meas : Measurable ψ :=
    (((hf₀_meas.comp (measurable_id.smul measurable_const)).mul
      (hg_meas.comp (measurable_id.smul measurable_const))).mul
      (measurable_id.pow_const _)).mul measurable_const
  have hΦ_ψ (s : ℝ) : Φ s ξ = ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (s * ψ r) := by
    dsimp only [Φ]; rw [setLIntegral_polarRadialMeasure_Ioi hg_meas]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr_gt : 0 < r) ↦ ?_
    have hw_nn : 0 ≤ g (r • u) * r ^ (d - 1) * spherePolarWeight u :=
      mul_nonneg (mul_nonneg (hg_nn _) (pow_nonneg hr_gt.le _)) (spherePolarWeight_nonneg _)
    change ENNReal.ofReal (g (r • u) * r ^ (d - 1) * spherePolarWeight u) *
      ENNReal.ofReal (s * f₀ (r • u)) = ENNReal.ofReal (s * ψ r)
    rw [mul_comm, ← ENNReal.ofReal_mul' hw_nn]; dsimp only [ψ]; congr 1; ring
  have hψ_int : Integrable ψ (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ⟨hψ_meas.aestronglyMeasurable, lt_of_le_of_lt ?_
      (ENNReal.add_lt_top.mpr ⟨hξ_pos, hξ_neg⟩)⟩
    rw [hΦ_ψ 1, hΦ_ψ (-1)]
    simp only [one_mul, neg_one_mul, ← lintegral_add_left hψ_meas.ennreal_ofReal]
    refine lintegral_mono fun r ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    rcases le_total 0 (ψ r) with hle | hle
    · rw [abs_of_nonneg hle]; exact le_self_add
    · rw [abs_of_nonpos hle]; exact le_add_self
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hψ_int, hΦ_ψ 1, hΦ_ψ (-1)]
  simp only [one_mul, neg_one_mul]

/-- Exact factorization of `∫⁻ r in (0, 1], r ∂(polarRadialMeasure g ξ)`. -/
theorem setLIntegral_Ioc_polarRadialMeasure_ofReal {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂polarRadialMeasure g ξ =
      ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) *
        ∫⁻ r in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (r ^ d * g (r • (ξ : EuclideanSpace ℝ (Fin d)))) := by
  let u : EuclideanSpace ℝ (Fin d) := ξ
  have hd1 : d - 1 + 1 = d := by omega
  have hw_meas : Measurable fun r : ℝ ↦
      ENNReal.ofReal (g (r • u) * r ^ (d - 1) * spherePolarWeight u) :=
    (((hg_meas.comp (measurable_id.smul measurable_const)).mul
      (measurable_id.pow_const _)).mul measurable_const).ennreal_ofReal
  have hr_meas : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ d * g (r • u)) :=
    ((measurable_id.pow_const d).mul
      (hg_meas.comp (measurable_id.smul measurable_const))).ennreal_ofReal
  have hwd := lintegral_withDensity_eq_lintegral_mul
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) hw_meas measurable_id.ennreal_ofReal
  simp only [Pi.mul_apply, id_eq] at hwd
  rw [polarRadialMeasure_def, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self, hwd,
    ← lintegral_const_mul (ENNReal.ofReal (spherePolarWeight u)) hr_meas]
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  have hw_nn : 0 ≤ g (r • u) * r ^ (d - 1) * spherePolarWeight u :=
    mul_nonneg (mul_nonneg (hg_nn _) (pow_nonneg hr.1.le _)) (spherePolarWeight_nonneg _)
  rw [← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul (spherePolarWeight_nonneg _)]
  congr 1; calc g (r • u) * r ^ (d - 1) * spherePolarWeight u * r
      = spherePolarWeight u * ((r ^ (d - 1) * r) * g (r • u)) := by ring
    _ = spherePolarWeight u * (r ^ d * g (r • u)) := by rw [← pow_succ, hd1]

/-- At any unit direction `ξ ∈ 𝕊^{d-1}` (`d ≥ 2`) where `0 < spherePolarWeight ξ`,
`∫⁻_{(0, 1]} r ∂(polarRadialMeasure g ξ) = ⊤` iff `∫⁻_{(0, 1]} r^d g(r ξ) dr = ⊤`. -/
theorem setLIntegral_Ioc_polarRadialMeasure_eq_top_iff {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hξ : 0 < spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) :
    ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂polarRadialMeasure g ξ = ⊤ ↔
      ∫⁻ r in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (r ^ d * g (r • (ξ : EuclideanSpace ℝ (Fin d)))) = ⊤ := by
  rw [setLIntegral_Ioc_polarRadialMeasure_ofReal hd hg_meas hg_nn ξ, ENNReal.mul_eq_top]
  simp [(ENNReal.ofReal_pos.mpr hξ).ne', ENNReal.ofReal_ne_top]

/-- The canonical spherical surface measure `σ` on `𝕊^{d-1}` (`d ≥ 2`), obtained by absorbing
the polar Jacobian weight `spherePolarWeight ξ` into `polarSphereMeasure d hd`. -/
noncomputable def sphericalSurfaceMeasure (d : ℕ) (hd : 2 ≤ d) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (polarSphereMeasure d hd).withDensity fun ξ ↦
    ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d)))

theorem sphericalSurfaceMeasure_def (d : ℕ) (hd : 2 ≤ d) :
    sphericalSurfaceMeasure d hd =
      (polarSphereMeasure d hd).withDensity fun ξ ↦
        ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) := rfl

/-- In dimension `d = 2`, `sphericalSurfaceMeasure 2 hd` coincides with `polarSphereMeasure 2 hd`
since `spherePolarWeight ≡ 1`. -/
@[simp]
theorem sphericalSurfaceMeasure_two (hd : 2 ≤ 2) :
    sphericalSurfaceMeasure 2 hd = polarSphereMeasure 2 hd := by
  rw [sphericalSurfaceMeasure_def]
  have h1 : (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin 2)))) = 1 := by
    ext ξ; simp [spherePolarWeight_two]
  rw [h1, withDensity_one]

/-- `sphericalSurfaceMeasure d hd` is bounded above by `polarSphereMeasure d hd`. -/
theorem sphericalSurfaceMeasure_le_polarSphereMeasure {d : ℕ} (hd : 2 ≤ d) :
    sphericalSurfaceMeasure d hd ≤ polarSphereMeasure d hd := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [sphericalSurfaceMeasure_def, withDensity_apply _ hs]
  calc ∫⁻ ξ in s, ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d)))
        ∂polarSphereMeasure d hd
      ≤ ∫⁻ _ in s, (1 : ℝ≥0∞) ∂polarSphereMeasure d hd :=
        setLIntegral_mono' hs fun ξ _ ↦
          ENNReal.ofReal_le_one.mpr (spherePolarWeight_le_one_of_mem_sphere ξ.2)
    _ = polarSphereMeasure d hd s := by simp

/-- `sphericalSurfaceMeasure d hd` is a finite measure on `𝕊^{d-1}`. -/
instance instIsFiniteMeasureSphericalSurfaceMeasure {d : ℕ} (hd : 2 ≤ d) :
    IsFiniteMeasure (sphericalSurfaceMeasure d hd) :=
  isFiniteMeasure_of_le (polarSphereMeasure d hd)
    (sphericalSurfaceMeasure_le_polarSphereMeasure hd)

/-- `sphericalSurfaceMeasure d hd` has the exact same null measurable sets as
`polarSphereMeasure d hd`. -/
theorem sphericalSurfaceMeasure_eq_zero_iff {d : ℕ} (hd : 2 ≤ d)
    {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hs : MeasurableSet s) :
    sphericalSurfaceMeasure d hd s = 0 ↔ polarSphereMeasure d hd s = 0 := by
  have hw_meas : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) :=
    (measurable_spherePolarWeight.comp measurable_subtype_coe).ennreal_ofReal
  rw [sphericalSurfaceMeasure_def, withDensity_apply _ hs, lintegral_eq_zero_iff hw_meas]
  constructor
  · intro hae0
    rw [Filter.EventuallyEq, ae_restrict_iff' hs] at hae0
    refine measure_mono_null (fun ξ hξ ↦ ?_)
      (measure_union_null (ae_iff.mp hae0)
        (ae_iff.mp (ae_polarSphereMeasure_spherePolarWeight_pos hd)))
    by_cases hw : 0 < spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))
    · left
      intro himp
      exact (ENNReal.ofReal_pos.mpr hw).ne' (himp hξ)
    · exact Or.inr hw
  · intro h0
    rw [Measure.restrict_eq_zero.mpr h0]; rfl

/-- Every nonempty open subset of `𝕊^{d-1}` (`d ≥ 2`) has strictly positive
`sphericalSurfaceMeasure`. -/
theorem sphericalSurfaceMeasure_open_pos {d : ℕ} (hd : 2 ≤ d)
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < sphericalSurfaceMeasure d hd U := by
  rw [pos_iff_ne_zero]
  exact mt (sphericalSurfaceMeasure_eq_zero_iff hd hU.measurableSet).mp
    (polarSphereMeasure_open_pos hd hU hne).ne'

/-- `sphericalSurfaceMeasure d hd` is an open-positive measure on `𝕊^{d-1}`. -/
instance instIsOpenPosMeasureSphericalSurfaceMeasure {d : ℕ} (hd : 2 ≤ d) :
    (sphericalSurfaceMeasure d hd).IsOpenPosMeasure :=
  ⟨fun _ hU hne ↦ (sphericalSurfaceMeasure_open_pos hd hU hne).ne'⟩

/-- Every proper linear subspace `V ⊊ EuclideanSpace ℝ (Fin d)` (`d ≥ 2`) intersects the unit
sphere in a `sphericalSurfaceMeasure`-null set. -/
theorem sphericalSurfaceMeasure_subspace_inter_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hV : V ≠ ⊤) :
    sphericalSurfaceMeasure d hd
      {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        (ξ : EuclideanSpace ℝ (Fin d)) ∈ V} = 0 := by
  have hV_closed : IsClosed (V : Set (EuclideanSpace ℝ (Fin d))) :=
    Submodule.isClosed_of_finiteDimensional V
  exact (sphericalSurfaceMeasure_eq_zero_iff hd
    (hV_closed.preimage continuous_subtype_val).measurableSet).mpr
    (polarSphereMeasure_subspace_inter_eq_zero hd hV)

/-- For any regular-closed subset `S ⊆ 𝕊^{d-1}` (`closure (interior S) = S`), the topological
support of `(sphericalSurfaceMeasure d hd).restrict S` equals `S`. -/
theorem support_restrict_sphericalSurfaceMeasure_eq_of_regularClosed {d : ℕ} (hd : 2 ≤ d)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hS_reg : closure (interior S) = S) :
    ((sphericalSurfaceMeasure d hd).restrict S).support = S := by
  have hS_closed : IsClosed S := by rw [← hS_reg]; exact isClosed_closure
  refine Set.Subset.antisymm (fun ξ hξ_supp ↦ ?_) (fun ξ hξ_S ↦ ?_)
  · by_contra hnotS
    refine (MeasureTheory.Measure.mem_support_iff.mp hξ_supp)
      (Filter.eventually_smallSets.mpr ⟨Sᶜ, hS_closed.isOpen_compl.mem_nhds hnotS, fun u hu ↦ ?_⟩)
    have h0 : ((sphericalSurfaceMeasure d hd).restrict S) Sᶜ = 0 := by
      rw [Measure.restrict_apply hS_closed.isOpen_compl.measurableSet, Set.compl_inter_self,
        measure_empty]
    exact not_lt_of_ge (le_of_eq (measure_mono_null hu h0))
  · rw [MeasureTheory.Measure.mem_support_iff]
    intro h_ev
    obtain ⟨W, hW_nhds, hW_zero⟩ := Filter.eventually_smallSets.mp h_ev
    obtain ⟨V, hV_sub, hV_open, hξ_V⟩ := _root_.mem_nhds_iff.mp hW_nhds
    have hξ_cl : ξ ∈ closure (interior S) := hS_reg.symm ▸ hξ_S
    obtain ⟨η, hη_V, hη_int⟩ := mem_closure_iff.mp hξ_cl V hV_open hξ_V
    let O : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := V ∩ interior S
    have hO_open : IsOpen O := hV_open.inter isOpen_interior
    have hO_sub_S : O ⊆ S := Set.inter_subset_right.trans interior_subset
    have hO_sub_W : O ⊆ W := Set.inter_subset_left.trans hV_sub
    have hO_pos : 0 < ((sphericalSurfaceMeasure d hd).restrict S) O := by
      rw [Measure.restrict_apply hO_open.measurableSet, Set.inter_eq_left.mpr hO_sub_S]
      exact sphericalSurfaceMeasure_open_pos hd hO_open ⟨η, hη_V, hη_int⟩
    exact lt_irrefl _ (hO_pos.trans_le (not_lt.mp (hW_zero O hO_sub_W)))

/-- Singularity-free radial measure `γ_ξ(dr) = g(r ξ) r^{d-1} dr` on `(0, ∞)` associated with
spherical disintegration against `sphericalSurfaceMeasure`. -/
noncomputable def surfaceRadialMeasure {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun r ↦
    ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1))

theorem surfaceRadialMeasure_def {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    surfaceRadialMeasure g ξ = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun r ↦
      ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) := rfl

/-- `surfaceRadialMeasure g ξ` assigns measure `0` to `(-∞, 0]`. -/
@[simp]
theorem surfaceRadialMeasure_Iic_zero {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    surfaceRadialMeasure g ξ (Set.Iic 0) = 0 := by
  rw [surfaceRadialMeasure_def]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Ioi]; simp

/-- Lower Lebesgue integral over `(0, ∞)` against `surfaceRadialMeasure g ξ`. -/
theorem setLIntegral_surfaceRadialMeasure_Ioi {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable g) (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ r in Set.Ioi (0 : ℝ), φ r ∂surfaceRadialMeasure g ξ =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) * φ r := by
  have hw : Measurable fun r : ℝ ↦
      ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) :=
    ((hg.comp (measurable_id.smul measurable_const)).mul
      (measurable_id.pow_const _)).ennreal_ofReal
  rw [surfaceRadialMeasure_def, restrict_withDensity measurableSet_Ioi,
    Measure.restrict_restrict_of_subset Subset.rfl,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]

/-- Measurability of `ξ ↦ ∫⁻ r in (0, ∞), h(r ξ) ∂(surfaceRadialMeasure g ξ)`. -/
theorem measurable_lintegral_surfaceRadialMeasure {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g)
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ),
        h (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂surfaceRadialMeasure g ξ := by
  have hcongr : (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ∫⁻ r in Set.Ioi (0 : ℝ), h (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂surfaceRadialMeasure g ξ) =
    fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ∫⁻ r in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) *
        h (r • (ξ : EuclideanSpace ℝ (Fin d))) :=
    funext fun ξ ↦ setLIntegral_surfaceRadialMeasure_Ioi hg ξ _
  rw [hcongr]
  have hsmul : Measurable fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      p.2 • (p.1 : EuclideanSpace ℝ (Fin d)) :=
    (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).measurable
  exact Measurable.lintegral_prod_right'
    (f := fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      ENNReal.ofReal (g (p.2 • (p.1 : EuclideanSpace ℝ (Fin d))) * p.2 ^ (d - 1)) *
        h (p.2 • (p.1 : EuclideanSpace ℝ (Fin d)))) <|
    Measurable.mul (((hg.comp hsmul).mul (measurable_snd.pow_const _)).ennreal_ofReal)
      (hh.comp hsmul)

/-- **Singularity-free spherical disintegration for jump measures with density** against
`sphericalSurfaceMeasure d hd`. -/
theorem lintegral_withDensity_sphericalSurfaceMeasure {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)} (hS : MeasurableSet S)
    (hS_supp : {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) *
        r ^ (d - 1)) ≠ 0} ⊆ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), h x ∂volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) =
      ∫⁻ ξ, (∫⁻ r in Set.Ioi (0 : ℝ),
        h (r • (ξ : EuclideanSpace ℝ (Fin d))) ∂surfaceRadialMeasure g ξ)
        ∂(sphericalSurfaceMeasure d hd).restrict S := by
  have hS_supp_polar : {ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) *
        r ^ (d - 1) * spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) ≠ 0} ⊆ S := by
    intro ξ hne
    refine hS_supp fun h0 ↦ hne ?_
    have hpull : ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1) *
          spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) =
        ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) *
          ∫⁻ r in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) := by
      have hm1 : Measurable fun r : ℝ ↦
          ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) :=
        ((hg_meas.comp (measurable_id.smul measurable_const)).mul
          (measurable_id.pow_const _)).ennreal_ofReal
      rw [← lintegral_const_mul (ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))))
        hm1]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      rw [← ENNReal.ofReal_mul (spherePolarWeight_nonneg _), mul_comm]
    rw [hpull, h0, mul_zero]
  have hw_m : Measurable fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))) :=
    (measurable_spherePolarWeight.comp measurable_subtype_coe).ennreal_ofReal
  have hwd := lintegral_withDensity_eq_lintegral_mul
    ((polarSphereMeasure d hd).restrict S) hw_m
    (measurable_lintegral_surfaceRadialMeasure hg_meas hh)
  simp only [Pi.mul_apply] at hwd
  rw [lintegral_withDensity_polarSphereMeasure hd hg_meas hg_nn hS hS_supp_polar hh,
    sphericalSurfaceMeasure_def, restrict_withDensity hS, hwd]
  refine lintegral_congr fun ξ ↦ ?_
  have hm_rh : Measurable fun r : ℝ ↦
      ENNReal.ofReal (g (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (d - 1)) *
        h (r • (ξ : EuclideanSpace ℝ (Fin d))) :=
    (((hg_meas.comp (measurable_id.smul measurable_const)).mul
      (measurable_id.pow_const _)).ennreal_ofReal).mul
      (hh.comp (measurable_id.smul measurable_const))
  rw [setLIntegral_polarRadialMeasure_Ioi hg_meas, setLIntegral_surfaceRadialMeasure_Ioi hg_meas,
    ← lintegral_const_mul (ENNReal.ofReal (spherePolarWeight (ξ : EuclideanSpace ℝ (Fin d))))
      hm_rh]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (spherePolarWeight_nonneg _),
    mul_comm (spherePolarWeight _)]

/-- Exact identity `∫⁻ r in (0, 1], r ∂(surfaceRadialMeasure g ξ) = ∫⁻ r in (0, 1], r^d g(r ξ) dr`
at **every** direction `ξ ∈ 𝕊^{d-1}` (`d ≥ 2`), with zero pole singularity. -/
theorem setLIntegral_Ioc_surfaceRadialMeasure_ofReal {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂surfaceRadialMeasure g ξ =
      ∫⁻ r in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (r ^ d * g (r • (ξ : EuclideanSpace ℝ (Fin d)))) := by
  let u : EuclideanSpace ℝ (Fin d) := ξ
  have hd1 : d - 1 + 1 = d := by omega
  have hw_meas : Measurable fun r : ℝ ↦ ENNReal.ofReal (g (r • u) * r ^ (d - 1)) :=
    ((hg_meas.comp (measurable_id.smul measurable_const)).mul
      (measurable_id.pow_const _)).ennreal_ofReal
  have hwd := lintegral_withDensity_eq_lintegral_mul
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) hw_meas measurable_id.ennreal_ofReal
  simp only [Pi.mul_apply, id_eq] at hwd
  rw [surfaceRadialMeasure_def, restrict_withDensity measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self, hwd]
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (hg_nn _) (pow_nonneg hr.1.le _))]
  congr 1
  calc g (r • u) * r ^ (d - 1) * r = (r ^ (d - 1) * r) * g (r • u) := by ring
    _ = r ^ d * g (r • u) := by rw [← pow_succ, hd1]

/-- For **every** direction `ξ ∈ 𝕊^{d-1}` (`d ≥ 2`),
`∫⁻_{(0, 1]} r ∂(surfaceRadialMeasure g ξ) = ⊤` iff `∫⁻_{(0, 1]} r^d g(r ξ) dr = ⊤`. -/
theorem setLIntegral_Ioc_surfaceRadialMeasure_eq_top_iff {d : ℕ} (hd : 2 ≤ d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r ∂surfaceRadialMeasure g ξ = ⊤ ↔
      ∫⁻ r in Set.Ioc (0 : ℝ) 1,
        ENNReal.ofReal (r ^ d * g (r • (ξ : EuclideanSpace ℝ (Fin d)))) = ⊤ := by
  rw [setLIntegral_Ioc_surfaceRadialMeasure_ofReal hd hg_meas hg_nn ξ]

end PolarIntegration

end Papers.arxiv_2407_21425
