module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.PappusPolygonConeGeom

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Non-Euclidean Right Cones with Regular Polygonal Bases (Subsection 5.4.4)

Exact polar boundary realization `polygonConePappusSolid` (`NonEuclideanPappusSolid G 2`) of
`rightPolygonCone G hG n a h` along `coneAxisCurve G 2`, and the spherical and
hyperbolic closed-form volume integrals under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.polyCosFactor`,
  `Papers.arxiv_2412_03080.polygonConePolarRadius`,
  `Papers.arxiv_2412_03080.polygonConeDomain`,
  `Papers.arxiv_2412_03080.polygonConePappusSolid`,
  `Papers.arxiv_2412_03080.solid_polygonConePappusSolid`:
  verified `NonEuclideanPappusSolid G 2` realization of `rightPolygonCone`.
* `Papers.arxiv_2412_03080.manifoldTotalMass_rightPolygonCone_spherical_smooth`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightPolygonCone_spherical`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightPolygonCone_hyperbolic_smooth`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightPolygonCone_hyperbolic`:
  spherical and hyperbolic regular-polygon right-cone volume formulas.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`,
  Subsection 5.4.4 (`\label{cone2}`, lines 2391–2428) and `pyramid.pdf_tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Polar Boundary Realization as a `NonEuclideanPappusSolid G 2` -/

/-- Dihedral angular cosine factor $\max_{k < n} \cos(\varphi - 2\pi k / n)$ governing the exact
polar boundary of a regular $n$-gon for all $\varphi \in \mathbb{R}$. -/
def polyCosFactor (n : ℕ) (φ : ℝ) : ℝ :=
  if hn : n = 0 then 1
  else (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    fun k ↦ Real.cos (φ - 2 * Real.pi * (k : ℝ) / n)

theorem polyCosFactor_def (n : ℕ) (φ : ℝ) :
    polyCosFactor n φ =
      if hn : n = 0 then 1
      else (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
        fun k ↦ Real.cos (φ - 2 * Real.pi * (k : ℝ) / n) := by rfl

private lemma continuous_finset_sup' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a t ha ih =>
      by_cases ht : t.Nonempty
      · have hsub : ∀ i ∈ t, Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
        have hcont : Continuous (fun x ↦ max (f a x) (t.sup' ht fun i ↦ f i x)) :=
          (hf a (Finset.mem_insert_self a t)).max (ih ht hsub)
        refine hcont.congr fun x ↦ ?_
        rw [Finset.sup'_insert]
      · rw [Finset.not_nonempty_iff_eq_empty] at ht
        subst ht
        refine (hf a (Finset.mem_insert_self a ∅)).congr fun x ↦ ?_
        simp

private lemma continuous_polyCosFactor (n : ℕ) : Continuous (polyCosFactor n) := by
  by_cases hn : n = 0
  · subst hn
    have hfun : polyCosFactor 0 = fun _ ↦ 1 := funext fun φ ↦ by simp [polyCosFactor_def]
    rw [hfun]; exact continuous_const
  · have hfun : polyCosFactor n = fun φ ↦
        (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
          fun k ↦ Real.cos (φ - 2 * Real.pi * (k : ℝ) / n) :=
      funext fun φ ↦ by simp [polyCosFactor_def, hn]
    rw [hfun]
    exact continuous_finset_sup' Finset.univ ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩ _
      fun k _ ↦ Real.continuous_cos.comp (continuous_id.sub continuous_const)

private lemma polyCosFactor_mem_Icc {n : ℕ} (hm : 3 ≤ n) (φ : ℝ) :
    polyCosFactor n φ ∈ Icc (Real.cos (Real.pi / n)) 1 := by
  have hn0 : n ≠ 0 := by omega
  have hθ := pi_div_mem_Ioo hm
  rw [polyCosFactor_def]; split_ifs with h_n0
  · exact False.elim (hn0 h_n0)
  refine ⟨?_, Finset.sup'_le _ _ fun k _ ↦ Real.cos_le_one _⟩
  obtain ⟨k, δφ, hδφ, hsin, hcos⟩ :=
    exists_sector_angle_coords (by omega : 0 < n) (Real.sin φ) (Real.cos φ)
  have hsqrt1 : Real.sqrt (Real.sin φ ^ 2 + Real.cos φ ^ 2) = 1 := by
    rw [Real.sin_sq_add_cos_sq, Real.sqrt_one]
  rw [hsqrt1, one_mul] at hsin hcos
  have hcos_eq : Real.cos (φ - 2 * Real.pi * (k : ℝ) / n) = Real.cos δφ := by
    rw [Real.cos_sub, hcos, hsin, ← Real.cos_sub]
    congr 1; ring
  have hcos_ge : Real.cos (Real.pi / n) ≤ Real.cos δφ := by
    rw [← Real.cos_abs δφ]
    exact Real.antitoneOn_cos
      ⟨abs_nonneg _, le_trans (abs_le.mpr hδφ) (by linarith [hθ.2, Real.pi_pos])⟩
      ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩ (abs_le.mpr hδφ)
  exact (hcos_ge.trans_eq hcos_eq.symm).trans
    (Finset.le_sup' (f := fun j : Fin n ↦ Real.cos (φ - 2 * Real.pi * (j : ℝ) / n))
      (Finset.mem_univ k))

/-- Exact polar boundary radius $r_t(\varphi)$ of the slice regular $n$-gon at height `t` and
polar angle `φ`. -/
def polygonConePolarRadius (G : GeometryKind) (n : ℕ) (a h t φ : ℝ) : ℝ :=
  match G with
  | .euclidean => conePolygonSliceApothem .euclidean n a h t / polyCosFactor n φ
  | .spherical => Real.arctan
      (Real.tan (conePolygonSliceApothem .spherical n a h t) / polyCosFactor n φ)
  | .hyperbolic => Real.artanh
      (Real.tanh (conePolygonSliceApothem .hyperbolic n a h t) / polyCosFactor n φ)

theorem polygonConePolarRadius_def (G : GeometryKind) (n : ℕ) (a h t φ : ℝ) :
    polygonConePolarRadius G n a h t φ =
      match G with
      | .euclidean => conePolygonSliceApothem .euclidean n a h t / polyCosFactor n φ
      | .spherical => Real.arctan
          (Real.tan (conePolygonSliceApothem .spherical n a h t) / polyCosFactor n φ)
      | .hyperbolic => Real.artanh
          (Real.tanh (conePolygonSliceApothem .hyperbolic n a h t) / polyCosFactor n φ) := by rfl

/-- Exact 2D polar parameter domain `D_t ⊆ Fin 2 → ℝ` for the slice polygon at height `t`. -/
def polygonConeDomain (G : GeometryKind) (n : ℕ) (a h t : ℝ) : Set (Fin 2 → ℝ) :=
  {φ : Fin 2 → ℝ | φ 1 ∈ Icc 0 (2 * Real.pi) ∧ φ 0 ∈ Icc 0 (polygonConePolarRadius G n a h t (φ 1))}

theorem polygonConeDomain_def (G : GeometryKind) (n : ℕ) (a h t : ℝ) :
    polygonConeDomain G n a h t = {φ : Fin 2 → ℝ |
      φ 1 ∈ Icc 0 (2 * Real.pi) ∧ φ 0 ∈ Icc 0 (polygonConePolarRadius G n a h t (φ 1))} := by rfl

private lemma polygonConePolarRadius_bounds {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (hm : 3 ≤ n) {a h t : ℝ} (ha0 : 0 < a) (ha : G = .spherical → a < 2 * Real.pi / n)
    (hh0 : 0 < h) (hh_le : G = .spherical → h ≤ Real.pi / 2) (ht0 : 0 ≤ t) (hth : t ≤ h)
    (φ : ℝ) :
    0 ≤ polygonConePolarRadius G n a h t φ ∧
      (G = .spherical → polygonConePolarRadius G n a h t φ < Real.pi / 2) := by
  have hθ := pi_div_mem_Ioo hm
  have hcos_θ_pos : 0 < Real.cos (Real.pi / n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hcosF := polyCosFactor_mem_Icc hm φ
  have hcosF_pos : 0 < polyCosFactor n φ := hcos_θ_pos.trans_le hcosF.1
  cases G
  · exact False.elim (hG rfl)
  · obtain ⟨hb0, hb_lt, _, _, _⟩ := sphApothem_props hm ha0 (ha rfl)
    have hα_nn : 0 ≤ conePolygonSliceApothem .spherical n a h t := by
      rw [conePolygonSliceApothem_spherical]
      exact coneSliceRadius_nonneg hb0.le (fun _ ↦ hb_lt) hh0
        (fun _ ↦ by linarith [hh_le rfl]) ht0 hth
    have hα_lt : conePolygonSliceApothem .spherical n a h t < Real.pi / 2 := by
      rw [conePolygonSliceApothem_spherical]
      exact (coneSliceRadius_le hb0.le (fun _ ↦ hb_lt) hh0 (fun _ ↦ hh_le rfl)
        ht0 hth).trans_lt hb_lt
    have htan_nn : 0 ≤ Real.tan (conePolygonSliceApothem .spherical n a h t) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα_nn hα_lt.le
    rw [polygonConePolarRadius_def]
    exact ⟨Real.arctan_nonneg.mpr (div_nonneg htan_nn hcosF_pos.le),
      fun _ ↦ Real.arctan_lt_pi_div_two _⟩
  · obtain ⟨hb0, _, _, htb_lt, _⟩ := hypApothem_props hm ha0
    have hα_nn : 0 ≤ conePolygonSliceApothem .hyperbolic n a h t := by
      rw [conePolygonSliceApothem_hyperbolic]
      exact coneSliceRadius_nonneg (G := .hyperbolic) hb0.le (fun hc ↦ by cases hc) hh0
        (fun hc ↦ by cases hc) ht0 hth
    have hα_le : conePolygonSliceApothem .hyperbolic n a h t ≤ hypApothem n a := by
      rw [conePolygonSliceApothem_hyperbolic]
      exact coneSliceRadius_le (G := .hyperbolic) hb0.le (fun hc ↦ by cases hc) hh0
        (fun hc ↦ by cases hc) ht0 hth
    have hth_nn : 0 ≤ Real.tanh (conePolygonSliceApothem .hyperbolic n a h t) :=
      Real.tanh_nonneg hα_nn
    have hth_lt : Real.tanh (conePolygonSliceApothem .hyperbolic n a h t) < polyCosFactor n φ :=
      ((le_iff_le_iff_lt_iff_lt.mpr Real.tanh_lt_tanh_iff).mpr hα_le).trans_lt
        (htb_lt.trans_le hcosF.1)
    have hq_lt : Real.tanh (conePolygonSliceApothem .hyperbolic n a h t) / polyCosFactor n φ < 1 :=
      (div_lt_one hcosF_pos).mpr hth_lt
    have hq_nn : 0 ≤ Real.tanh (conePolygonSliceApothem .hyperbolic n a h t) / polyCosFactor n φ :=
      div_nonneg hth_nn hcosF_pos.le
    rw [polygonConePolarRadius_def]
    refine ⟨?_, fun hc ↦ by cases hc⟩
    rcases eq_or_lt_of_le hq_nn with hq0 | hq_pos
    · rw [← hq0, Real.artanh_zero]
    · exact (Real.artanh_pos ⟨hq_pos, hq_lt⟩).le

private lemma polygonConePolarRadius_measurable {G : GeometryKind} (hG : G ≠ .euclidean) (n : ℕ)
    (a h : ℝ) :
    Measurable (uncurry fun t φ ↦
      if t ∈ Icc 0 h then polygonConePolarRadius G n a h t φ else 0) := by
  let b : ℝ := conePolygonApothem G n a
  let α₀ : ℝ → ℝ := fun t ↦ if t ∈ Icc 0 h then coneSliceRadius G b h t else 0
  have hα₀ : Measurable α₀ := by
    have hraw : Measurable (fun t ↦ coneSliceRadius G b h t) := by
      cases G
      · exact False.elim (hG rfl)
      · simp_rw [fun t ↦ coneSliceRadius_spherical b h t]
        exact Real.continuous_arctan.measurable.comp
          (measurable_const.mul Real.continuous_sin.measurable)
      · simp_rw [fun t ↦ coneSliceRadius_hyperbolic b h t]
        have hart : Measurable Real.artanh := by
          have heq : Real.artanh = fun x ↦ Real.log (Real.sqrt ((1 + x) / (1 - x))) := rfl
          rw [heq]
          exact Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp
            ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))
        exact hart.comp (measurable_const.mul Real.continuous_sinh.measurable)
    exact Measurable.ite measurableSet_Icc hraw measurable_const
  have hm_eq : (uncurry fun t φ ↦
      if t ∈ Icc 0 h then polygonConePolarRadius G n a h t φ else 0) =
      fun p : ℝ × ℝ ↦ if p.1 ∈ Icc 0 h then
        match G with
        | .euclidean => 0
        | .spherical => Real.arctan (Real.tan (α₀ p.1) / polyCosFactor n p.2)
        | .hyperbolic => Real.artanh (Real.tanh (α₀ p.1) / polyCosFactor n p.2)
      else 0 := by
    ext ⟨t, φ⟩
    dsimp only [uncurry_apply_pair]
    split_ifs with ht
    · cases G
      · exact False.elim (hG rfl)
      · simp only [polygonConePolarRadius_def, conePolygonSliceApothem_spherical, α₀, b,
          conePolygonApothem_spherical, ht, ↓reduceIte]
      · simp only [polygonConePolarRadius_def, conePolygonSliceApothem_hyperbolic, α₀, b,
          conePolygonApothem_hyperbolic, ht, ↓reduceIte]
    · rfl
  rw [hm_eq]
  refine Measurable.ite (measurable_fst measurableSet_Icc) ?_ measurable_const
  have hcos_m : Measurable (fun p : ℝ × ℝ ↦ polyCosFactor n p.2) :=
    (continuous_polyCosFactor n).measurable.comp measurable_snd
  cases G
  · exact measurable_const
  · have htan_m : Measurable Real.tan := by
      rw [show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
      exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
    exact Real.continuous_arctan.measurable.comp
      ((htan_m.comp (hα₀.comp measurable_fst)).div hcos_m)
  · have htanh_m : Measurable Real.tanh := Real.continuous_tanh.measurable
    have hart : Measurable Real.artanh := by
      have heq : Real.artanh = fun x ↦ Real.log (Real.sqrt ((1 + x) / (1 - x))) := rfl
      rw [heq]
      exact Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp
        ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))
    exact hart.comp ((htanh_m.comp (hα₀.comp measurable_fst)).div hcos_m)

private lemma stdParamModel_polygonConeDomain {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (hm : 3 ≤ n) {a h t : ℝ} (ha0 : 0 < a) (ha : G = .spherical → a < 2 * Real.pi / n)
    (hh0 : 0 < h) (hh_le : G = .spherical → h ≤ Real.pi / 2) (ht0 : 0 ≤ t) (hth : t ≤ h) :
    stdParamModel G 2 '' polygonConeDomain G n a h t = conePolygonSlice G hG n a h t := by
  have hpi := Real.pi_pos
  have hθ := pi_div_mem_Ioo hm
  have hcosθ_pos : 0 < Real.cos (Real.pi / n) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hpol_eq (r φ₁ : ℝ) : stdParamModel G 2 ![r, φ₁] = polarPoint G hG r φ₁ :=
    (polarPoint_def G hG r φ₁).symm
  have hpair (φ : Fin 2 → ℝ) : φ = ![φ 0, φ 1] := by ext i; fin_cases i <;> rfl
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · have hrad0 (φ₁ : ℝ) : polygonConePolarRadius G n a h 0 φ₁ = 0 := by
      cases G <;> [exact False.elim (hG rfl);
        simp [polygonConePolarRadius_def, conePolygonSliceApothem_def];
        simp [polygonConePolarRadius_def, conePolygonSliceApothem_def]]
    rw [conePolygonSlice_zero G hG]
    ext x; simp only [Set.mem_image, Set.mem_singleton_iff, polygonConeDomain_def,
      Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨φ, ⟨_, hr⟩, rfl⟩
      rw [hrad0] at hr
      have h0 : φ 0 = 0 := le_antisymm hr.2 hr.1
      rw [hpair φ, h0, hpol_eq, polarPoint_zero G hG]
    · rintro rfl
      refine ⟨![0, 0], ⟨⟨le_rfl, by positivity⟩, ?_⟩, ?_⟩
      · rw [hrad0]; simp
      · rw [hpol_eq, polarPoint_zero G hG]
  · rw [conePolygonSlice_of_ne_zero G hG n a h htp.ne']
    have hγ_apo : (G = .spherical ∧ 0 < conePolygonSliceSide .spherical n a h t ∧
        conePolygonSliceSide .spherical n a h t < 2 * Real.pi / n ∧
        sphApothem n (conePolygonSliceSide .spherical n a h t) =
          conePolygonSliceApothem .spherical n a h t) ∨
        (G = .hyperbolic ∧ 0 < conePolygonSliceSide .hyperbolic n a h t ∧
          hypApothem n (conePolygonSliceSide .hyperbolic n a h t) =
            conePolygonSliceApothem .hyperbolic n a h t) := by
      cases G
      · exact False.elim (hG rfl)
      · obtain ⟨_, _, _, hγ0, _, hγ_lt, hapo, _⟩ :=
          conePolygonSliceSide_bounds_spherical hm ha0 (ha rfl) hh0 (hh_le rfl) htp hth
        exact Or.inl ⟨rfl, hγ0, hγ_lt, hapo⟩
      · obtain ⟨_, _, hγ0, _, hapo, _⟩ :=
          conePolygonSliceSide_bounds_hyperbolic hm ha0 hh0 htp hth
        exact Or.inr ⟨rfl, hγ0, hapo⟩
    have hiff (r φ₁ : ℝ) (hr0 : 0 ≤ r) (hr_lt : G = .spherical → r < Real.pi / 2) :
        r ≤ polygonConePolarRadius G n a h t φ₁ ↔
          ∀ k : Fin n, 0 ≤ ambientBilin G 2 (polarPoint G hG r φ₁).val
            (regularPolygonEdgeNormal G n (conePolygonSliceSide G n a h t) k) := by
      have hcosF := polyCosFactor_mem_Icc hm φ₁
      have hcosF_pos : 0 < polyCosFactor n φ₁ := hcosθ_pos.trans_le hcosF.1
      have hR_bd := polygonConePolarRadius_bounds hG hm ha0 ha hh0 hh_le htp.le hth φ₁
      have hsub_le (k : Fin n) :
          Real.cos (φ₁ - 2 * Real.pi * (k : ℝ) / n) ≤ polyCosFactor n φ₁ := by
        rw [polyCosFactor_def]; split_ifs with hn0
        · exact False.elim (by omega)
        · exact Finset.le_sup' (f := fun j : Fin n ↦ Real.cos (φ₁ - 2 * Real.pi * (j : ℝ) / n))
            (Finset.mem_univ k)
      have hex_k : ∃ k₀ : Fin n, polyCosFactor n φ₁ =
          Real.cos (φ₁ - 2 * Real.pi * (k₀ : ℝ) / n) := by
        rw [polyCosFactor_def]; split_ifs with hn0
        · exact False.elim (by omega)
        · obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup'
            ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _⟩
            fun k : Fin n ↦ Real.cos (φ₁ - 2 * Real.pi * (k : ℝ) / n)
          exact ⟨k₀, hk₀⟩
      have hapo_eq : regularPolygonApothem G n (conePolygonSliceSide G n a h t) =
          conePolygonSliceApothem G n a h t := by
        rcases hγ_apo with ⟨rfl, _, _, h⟩ | ⟨rfl, _, h⟩ <;> simpa using h
      have hbilin (k : Fin n) :
          ambientBilin G 2 (polarPoint G hG r φ₁).val
            (regularPolygonEdgeNormal G n (conePolygonSliceSide G n a h t) k) =
            cosX G r * sinX G (conePolygonSliceApothem G n a h t) -
              sinX G r * cosX G (conePolygonSliceApothem G n a h t) *
                Real.cos (φ₁ - 2 * Real.pi * (k : ℝ) / n) := by
        rw [ambientBilin_polarPoint_edgeNormal hG, hapo_eq]
      have hprod_nn : 0 ≤ sinX G r * cosX G (conePolygonSliceApothem G n a h t) := by
        cases G
        · exact False.elim (hG rfl)
        · obtain ⟨hb0, hb_lt, _, _, _⟩ := sphApothem_props hm ha0 (ha rfl)
          have hα_nn : 0 ≤ coneSliceRadius .spherical (sphApothem n a) h t :=
            coneSliceRadius_nonneg (G := .spherical) hb0.le (fun _ ↦ hb_lt) hh0
              (fun _ ↦ by linarith [hh_le rfl]) htp.le hth
          have hα_lt := (coneSliceRadius_le (G := .spherical) hb0.le (fun _ ↦ hb_lt) hh0
            (fun _ ↦ hh_le rfl) htp.le hth).trans_lt hb_lt
          rw [sinX_spherical, cosX_spherical, conePolygonSliceApothem_spherical]
          exact mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hr0, by linarith [hr_lt rfl]⟩)
            (Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_nn, Real.pi_pos], hα_lt⟩).le
        · rw [sinX_hyperbolic, cosX_hyperbolic]
          exact mul_nonneg (Real.sinh_nonneg_iff.mpr hr0) (Real.cosh_pos _).le
      have htan_iff : r ≤ polygonConePolarRadius G n a h t φ₁ ↔
          0 ≤ cosX G r * sinX G (conePolygonSliceApothem G n a h t) -
            sinX G r * cosX G (conePolygonSliceApothem G n a h t) * polyCosFactor n φ₁ := by
        cases G
        · exact False.elim (hG rfl)
        · obtain ⟨hb0, hb_lt, _, _, _⟩ := sphApothem_props hm ha0 (ha rfl)
          have hα_nn : 0 ≤ coneSliceRadius .spherical (sphApothem n a) h t :=
            coneSliceRadius_nonneg (G := .spherical) hb0.le (fun _ ↦ hb_lt) hh0
              (fun _ ↦ by linarith [hh_le rfl]) htp.le hth
          have hα_lt := (coneSliceRadius_le (G := .spherical) hb0.le (fun _ ↦ hb_lt) hh0
            (fun _ ↦ hh_le rfl) htp.le hth).trans_lt hb_lt
          have hcr := Real.cos_pos_of_mem_Ioo ⟨by linarith [hr_lt rfl], hr_lt rfl⟩
          have hcα := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα_nn, Real.pi_pos], hα_lt⟩
          rw [← Real.strictMonoOn_tan.le_iff_le ⟨by linarith, hr_lt rfl⟩
              ⟨by linarith [hR_bd.1], hR_bd.2 rfl⟩,
            polygonConePolarRadius_def]
          dsimp only
          rw [conePolygonSliceApothem_spherical, Real.tan_arctan, le_div_iff₀ hcosF_pos]
          simp_rw [cosX_spherical, sinX_spherical]
          rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_mul_eq_mul_div,
            div_le_div_iff₀ hcr hcα]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        · have hcr := Real.cosh_pos r
          have hcα := Real.cosh_pos (conePolygonSliceApothem .hyperbolic n a h t)
          obtain ⟨hb0, _, _, htb_lt, _⟩ := hypApothem_props hm ha0
          have hα_le : conePolygonSliceApothem .hyperbolic n a h t ≤ hypApothem n a := by
            rw [conePolygonSliceApothem_hyperbolic]
            exact coneSliceRadius_le (G := .hyperbolic) hb0.le (fun hc ↦ by cases hc) hh0
              (fun hc ↦ by cases hc) htp.le hth
          have hα_nn : 0 ≤ conePolygonSliceApothem .hyperbolic n a h t := by
            rw [conePolygonSliceApothem_hyperbolic]
            exact coneSliceRadius_nonneg (G := .hyperbolic) hb0.le (fun hc ↦ by cases hc) hh0
              (fun hc ↦ by cases hc) htp.le hth
          have hth_lt : Real.tanh (conePolygonSliceApothem .hyperbolic n a h t) /
              polyCosFactor n φ₁ < 1 :=
            (div_lt_one hcosF_pos).mpr
              (((le_iff_le_iff_lt_iff_lt.mpr Real.tanh_lt_tanh_iff).mpr hα_le).trans_lt
                (htb_lt.trans_le hcosF.1))
          have hth_gt : -1 < Real.tanh (conePolygonSliceApothem .hyperbolic n a h t) /
              polyCosFactor n φ₁ := by
            have hnn := div_nonneg (Real.tanh_nonneg hα_nn) hcosF_pos.le
            linarith
          rw [← (le_iff_le_iff_lt_iff_lt.mpr Real.tanh_lt_tanh_iff), polygonConePolarRadius_def]
          dsimp only
          rw [Real.tanh_artanh ⟨hth_gt, hth_lt⟩, le_div_iff₀ hcosF_pos]
          simp_rw [cosX_hyperbolic, sinX_hyperbolic]
          rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, div_mul_eq_mul_div,
            div_le_div_iff₀ hcr hcα]
          exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [htan_iff]
      refine ⟨fun h k ↦ ?_, fun hall ↦ ?_⟩
      · rw [hbilin k]
        linarith [mul_le_mul_of_nonneg_left (hsub_le k) hprod_nn]
      · obtain ⟨k₀, hk₀⟩ := hex_k
        have := hall k₀
        rwa [hbilin k₀, ← hk₀] at this
    ext x; simp only [Set.mem_image, polygonConeDomain_def, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨φ, ⟨hφ1, hr0, hrup⟩, rfl⟩
      have hR_bd := polygonConePolarRadius_bounds hG hm ha0 ha hh0 hh_le htp.le hth (φ 1)
      have hr_lt : G = .spherical → φ 0 < Real.pi / 2 := fun hGs ↦ hrup.trans_lt (hR_bd.2 hGs)
      rw [hpair φ, hpol_eq, mem_regularPolygonDisk_nonEuclidean_iff hG]
      exact (hiff (φ 0) (φ 1) hr0 hr_lt).mp hrup
    · intro hx
      obtain ⟨ψ, hψ, hq_eq⟩ := exists_mem_angularBox_stdParamModel_eq_of_ne_euclidean hG
        (le_refl 1) x
      let φ : Fin 2 → ℝ := Fin.cons (dist x (ModelSpace.basePoint G 2)) ψ
      have hφ1 : φ 1 ∈ Icc 0 (2 * Real.pi) := by
        have hm := mem_angularBox.mp hψ 0
        rwa [angularUpper_def] at hm
      have hr_lt : G = .spherical → φ 0 < Real.pi / 2 := fun hGs ↦ by
        subst hGs
        rcases hγ_apo with ⟨_, hγ0, hγ_lt, _⟩ | ⟨hc, _⟩
        · have hx2 : 0 < x.val 2 :=
            last_val_pos_of_mem_regularPolygonDisk_spherical hm hγ0 hγ_lt hx
          have hcos_eq : Real.cos (dist x (ModelSpace.basePoint .spherical 2)) = x.val 2 := by
            have h := cosX_dist_basePoint_eq_last (by decide) x
            rw [cosX_spherical, show (Fin.last 2 : Fin 3) = 2 by decide] at h
            exact h
          have hlt : φ 0 ≤ Real.pi := (ModelSpace.dist_spherical_mem_Icc _ _).2
          by_contra hge; push Not at hge
          have hc := Real.antitoneOn_cos ⟨by positivity, by linarith⟩ ⟨dist_nonneg, hlt⟩ hge
          rw [Real.cos_pi_div_two, hcos_eq] at hc; linarith
        · cases hc
      have hφ_eq : stdParamModel G 2 φ = x := hq_eq
      rw [hpair φ, hpol_eq] at hφ_eq
      rw [← hφ_eq, mem_regularPolygonDisk_nonEuclidean_iff hG] at hx
      refine ⟨φ, ⟨hφ1, dist_nonneg, (hiff (φ 0) (φ 1) dist_nonneg hr_lt).mpr hx⟩, hq_eq⟩

private lemma polygonCone_paramVolumeElem_ne_zero {G : GeometryKind} (hG : G ≠ .euclidean)
    {φ : Fin 2 → ℝ} (h0 : 0 < φ 0) (h0_lt : G = .spherical → φ 0 < Real.pi / 2)
    (h1 : φ 1 ∈ Ioo 0 (2 * Real.pi)) :
    paramVolumeElem G (jacobianMatrix (stdParam G 2) φ) ≠ 0 := by
  have hop : (fun j : Fin 1 ↦ φ j.succ) ∈ angularOpenBox 1 :=
    mem_angularOpenBox.mpr fun j ↦ by
      fin_cases j
      simpa [angularUpper_def] using h1
  have hjs : ∀ j : Fin 1, 1 - 1 - j.1 ≠ 0 → φ j.succ ∈ Icc 0 Real.pi := fun j hj ↦ by
    omega
  have hpi := Real.pi_pos
  cases G
  · exact False.elim (hG rfl)
  · rw [paramVolumeElem_stdParam_spherical_of_mem_Icc ⟨h0.le, (h0_lt rfl).le.trans (by linarith)⟩
      hjs]
    have hsin0 : 0 < Real.sin (φ 0) :=
      Real.sin_pos_of_pos_of_lt_pi h0 ((h0_lt rfl).trans (by linarith))
    exact (mul_pos (pow_pos hsin0 1) (prod_sin_angularOpenBox_pos hop)).ne'
  · rw [paramVolumeElem_stdParam_hyperbolic_of_nonneg_mem_Icc h0.le hjs]
    have hsin0 : 0 < Real.sinh (φ 0) := Real.sinh_pos_iff.mpr h0
    exact (mul_pos (pow_pos hsin0 1) (prod_sin_angularOpenBox_pos hop)).ne'

private lemma polygonCone_injOn {G : GeometryKind} (hG : G ≠ .euclidean) :
    InjOn (stdParamModel G 2)
      {φ : Fin 2 → ℝ | 0 < φ 0 ∧ (G = .spherical → φ 0 < Real.pi / 2) ∧
        φ 1 ∈ Ioo 0 (2 * Real.pi)} := by
  rintro φ₁ ⟨h₁0, h₁_lt, h₁1⟩ φ₂ ⟨h₂0, h₂_lt, h₂1⟩ heq
  have hv := congrArg ModelSpace.val heq
  rw [val_stdParamModel, val_stdParamModel] at hv
  have hpi := Real.pi_pos
  have hcos : cosX G (φ₁ 0) = cosX G (φ₂ 0) := by
    have hl := congrArg (fun v : Ambient 2 ↦ v (Fin.last 2)) hv
    rwa [stdParam_ne_euclidean_last hG, stdParam_ne_euclidean_last hG] at hl
  have h0_eq : φ₁ 0 = φ₂ 0 := by
    cases G
    · exact False.elim (hG rfl)
    · exact Real.injOn_cos ⟨h₁0.le, (h₁_lt rfl).le.trans (by linarith)⟩
        ⟨h₂0.le, (h₂_lt rfl).le.trans (by linarith)⟩ (by simpa using hcos)
    · simp only [cosX_hyperbolic] at hcos
      rw [← Real.arcosh_cosh h₁0.le, hcos, Real.arcosh_cosh h₂0.le]
  have hsin0 : 0 < sinX G (φ₁ 0) := by
    cases G
    · exact False.elim (hG rfl)
    · rw [sinX_spherical]; exact Real.sin_pos_of_pos_of_lt_pi h₁0 ((h₁_lt rfl).trans (by linarith))
    · rw [sinX_hyperbolic]; exact Real.sinh_pos_iff.mpr h₁0
  have hop₁ : (fun j : Fin 1 ↦ φ₁ j.succ) ∈ angularOpenBox 1 :=
    mem_angularOpenBox.mpr fun j ↦ by fin_cases j; simpa [angularUpper_def] using h₁1
  have hop₂ : (fun j : Fin 1 ↦ φ₂ j.succ) ∈ angularOpenBox 1 :=
    mem_angularOpenBox.mpr fun j ↦ by fin_cases j; simpa [angularUpper_def] using h₂1
  have htail := injOn_unitSphereParam_angularOpenBox (le_refl 1) hop₁ hop₂ <| funext fun i ↦
    mul_left_cancel₀ hsin0.ne' (by
      have hi := congrArg (fun v : Ambient 2 ↦ v i.castSucc) hv
      rwa [stdParam_ne_euclidean_castSucc hG, stdParam_ne_euclidean_castSucc hG, ← h0_eq] at hi)
  ext i; exact Fin.cases h0_eq (fun j ↦ congrFun htail j) i

/-- Non-Euclidean `NonEuclideanPappusSolid G 2` realization of `rightPolygonCone G hG n a h` along
`coneAxisCurve G 2` for `G ∈ {.spherical, .hyperbolic}`. -/
def polygonConePappusSolid {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ} (hm : 3 ≤ n)
    {a h : ℝ} (ha0 : 0 < a) (ha : G = .spherical → a < 2 * Real.pi / n) (hh0 : 0 < h)
    (hh_lt : G = .spherical → h < Real.pi / 2) :
    NonEuclideanPappusSolid G 2 where
  hG := hG
  a := 0
  b := h
  hab := hh0.le
  c := coneAxisCurve G 2
  hc_inj := injOn_coneAxisCurve 2 fun hGs t ht ↦
    ⟨ht.1.le, ht.2.le.trans (by linarith [hh_lt hGs, Real.pi_pos])⟩
  F := coneAxisFrame G 2
  FDeriv := coneAxisFrameDeriv G 2
  hF_deriv := fun t _ i j ↦ hasDerivWithinAt_coneAxisFrame G 2 _ t i j
  hFDeriv_cont := continuousOn_coneAxisFrameDeriv G 2 _
  hF_orth := fun t _ ↦ isJOrthonormal_coneAxisFrame G 2 t
  hF_last := fun t _ ↦ colVec_coneAxisFrame_last_of_ne_euclidean hG 2 t
  ht_tan := fun t _ ↦ by
    rw [colVec_coneAxisFrameDeriv_last_of_ne_euclidean hG]
    exact coneAxisNormal_mem_tangentSpaceAt G 2 t
  ht_unit := fun t _ ↦ by
    rw [colVec_coneAxisFrameDeriv_last_of_ne_euclidean hG]
    exact ambientBilin_coneAxisNormal_self G 2 t
  hpolar_nonneg := fun t _ ↦ by
    rw [cosSlant_coneAxisFrame_eq_one hG]; exact zero_le_one
  D := fun t ↦ polygonConeDomain G n a h t
  hΩ_meas := by
    let R₀ : ℝ → ℝ → ℝ :=
      fun t φ ↦ if t ∈ Icc 0 h then polygonConePolarRadius G n a h t φ else 0
    have hR₀ : Measurable (uncurry R₀) := polygonConePolarRadius_measurable hG n a h
    have hrew : {u : Fin 3 → ℝ | u 0 ∈ Icc 0 h ∧
          (fun i ↦ u i.succ) ∈ polygonConeDomain G n a h (u 0)} =
        ({u : Fin 3 → ℝ | u 0 ∈ Icc 0 h} ∩ {u | u 2 ∈ Icc 0 (2 * Real.pi)}) ∩
          ({u | 0 ≤ u 1} ∩ {u | u 1 ≤ R₀ (u 0) (u 2)}) := by
      ext u; simp only [polygonConeDomain_def, Set.mem_inter_iff, Set.mem_ofPred_eq,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mem_Icc]
      refine ⟨fun ⟨hu0, hu2, hu1_0, hu1_r⟩ ↦ ⟨⟨hu0, hu2⟩, hu1_0, by
          dsimp only [R₀]; split_ifs with h0
          · exact hu1_r
          · exact False.elim (h0 hu0)⟩,
        fun ⟨⟨hu0, hu2⟩, hu1_0, hu1_r⟩ ↦ ⟨hu0, hu2, hu1_0, by
          dsimp only [R₀] at hu1_r; split_ifs at hu1_r with h0
          · exact hu1_r
          · exact False.elim (h0 hu0)⟩⟩
    rw [hrew]
    have hmR : Measurable (fun u : Fin 3 → ℝ ↦ R₀ (u 0) (u 2)) := by
      change Measurable (uncurry R₀ ∘ fun u : Fin 3 → ℝ ↦ (u 0, u 2))
      exact hR₀.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2))
    exact (((measurable_pi_apply 0) measurableSet_Icc).inter
      ((measurable_pi_apply 2) measurableSet_Icc)).inter
      ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
        (measurableSet_le (measurable_pi_apply 1) hmR))
  Z_leaf := fun _ ↦ {φ : Fin 2 → ℝ | φ 0 = 0 ∨ φ 1 = 0 ∨ φ 1 = 2 * Real.pi}
  hZ_leaf_meas := fun _ _ ↦
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).union
      ((measurableSet_eq_fun (measurable_pi_apply 1) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const))
  hZ_leaf_vol := fun _ _ ↦ measure_mono_null Set.inter_subset_right <|
    measure_union_null (volume_coord_eq_zero 0 0)
      (measure_union_null (volume_coord_eq_zero 1 0) (volume_coord_eq_zero 1 (2 * Real.pi)))
  hleaf_reg := fun t ht φ hφ ↦ by
    rw [injective_fderiv_stdParam_iff_paramVolumeElem_ne_zero]
    have h0_pos : 0 < φ 0 :=
      lt_of_le_of_ne hφ.1.2.1 (Ne.symm fun h0 ↦ hφ.2 (Or.inl h0))
    have h0_lt : G = .spherical → φ 0 < Real.pi / 2 := fun hGs ↦
      hφ.1.2.2.trans_lt ((polygonConePolarRadius_bounds hG hm ha0 ha hh0
        (fun hc ↦ (hh_lt hc).le) ht.1.le ht.2.le (φ 1)).2 hGs)
    have h1_oo : φ 1 ∈ Ioo 0 (2 * Real.pi) :=
      ⟨lt_of_le_of_ne hφ.1.1.1 (Ne.symm fun h0 ↦ hφ.2 (Or.inr (Or.inl h0))),
        lt_of_le_of_ne hφ.1.1.2 fun h0 ↦ hφ.2 (Or.inr (Or.inr h0))⟩
    exact polygonCone_paramVolumeElem_ne_zero hG h0_pos h0_lt h1_oo
  hleaf_inj := fun t ht ↦ (polygonCone_injOn hG).mono fun φ hφ ↦ by
    have h0_pos : 0 < φ 0 :=
      lt_of_le_of_ne hφ.1.2.1 (Ne.symm fun h0 ↦ hφ.2 (Or.inl h0))
    have h0_lt : G = .spherical → φ 0 < Real.pi / 2 := fun hGs ↦
      hφ.1.2.2.trans_lt ((polygonConePolarRadius_bounds hG hm ha0 ha hh0
        (fun hc ↦ (hh_lt hc).le) ht.1.le ht.2.le (φ 1)).2 hGs)
    have h1_oo : φ 1 ∈ Ioo 0 (2 * Real.pi) :=
      ⟨lt_of_le_of_ne hφ.1.1.1 (Ne.symm fun h0 ↦ hφ.2 (Or.inr (Or.inl h0))),
        lt_of_le_of_ne hφ.1.1.2 fun h0 ↦ hφ.2 (Or.inr (Or.inr h0))⟩
    exact ⟨h0_pos, h0_lt, h1_oo⟩
  Z_solid := {u : Fin 3 → ℝ | u 1 = 0 ∨ u 2 = 0 ∨ u 2 = 2 * Real.pi}
  hZ_solid_meas :=
    (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const).union
      ((measurableSet_eq_fun (measurable_pi_apply 2) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply 2) measurable_const))
  hZ_solid_vol := measure_mono_null Set.inter_subset_right <|
    measure_union_null (volume_coord_eq_zero 1 0)
      (measure_union_null (volume_coord_eq_zero 2 0) (volume_coord_eq_zero 2 (2 * Real.pi)))
  hsolid_reg := fun u hu ↦ by
    have hmem_oo : u 0 ∈ Ioo 0 h := hu.1.1
    rw [← Fin.cons_self_tail u]
    refine (injective_fderiv_pappusAmbientParam_cons_iff hG (Icc_mem_nhds hmem_oo.1 hmem_oo.2)
      (fun s _ ↦ isJOrthonormal_coneAxisFrame G 2 s)
      (fun s _ ↦ colVec_coneAxisFrame_last_of_ne_euclidean hG 2 s ▸
        (coneAxisCurve G 2 s).property)
      (fun i j ↦ hasDerivAt_coneAxisFrame G 2 (u 0) i j) _).mpr ⟨?_, ?_⟩
    · rw [frameNormalSpeed_coneAxisFrame_eq hG]
      cases G
      · exact False.elim (hG rfl)
      · rw [cosX_spherical]
        have hu1_nn : 0 ≤ (Fin.tail u) 0 := hu.1.2.2.1
        have hu1_lt : (Fin.tail u) 0 < Real.pi / 2 := hu.1.2.2.2.trans_lt
          ((polygonConePolarRadius_bounds hG hm ha0 ha hh0 (fun hc ↦ (hh_lt hc).le)
            hmem_oo.1.le hmem_oo.2.le (u 2)).2 rfl)
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu1_lt⟩).ne'
      · rw [cosX_hyperbolic]; exact (Real.cosh_pos _).ne'
    · rw [injective_fderiv_stdParam_iff_paramVolumeElem_ne_zero]
      have h0_pos : 0 < (Fin.tail u) 0 :=
        lt_of_le_of_ne hu.1.2.2.1 (Ne.symm fun h0 ↦ hu.2 (Or.inl h0))
      have h0_lt : G = .spherical → (Fin.tail u) 0 < Real.pi / 2 := fun hGs ↦
        hu.1.2.2.2.trans_lt ((polygonConePolarRadius_bounds hG hm ha0 ha hh0
          (fun hc ↦ (hh_lt hc).le) hmem_oo.1.le hmem_oo.2.le (u 2)).2 hGs)
      have h1_oo : (Fin.tail u) 1 ∈ Ioo 0 (2 * Real.pi) :=
        ⟨lt_of_le_of_ne hu.1.2.1.1 (Ne.symm fun h0 ↦ hu.2 (Or.inr (Or.inl h0))),
          lt_of_le_of_ne hu.1.2.1.2 fun h0 ↦ hu.2 (Or.inr (Or.inr h0))⟩
      exact polygonCone_paramVolumeElem_ne_zero hG h0_pos h0_lt h1_oo
  hsolid_inj := by
    have hcos_pos : ∀ t ∈ Ioo 0 h, ∀ φ ∈ {φ : Fin 2 → ℝ |
        0 < φ 0 ∧ (G = .spherical → φ 0 < Real.pi / 2) ∧ φ 1 ∈ Ioo 0 (2 * Real.pi)},
        0 < cosX G (φ 0) := fun t _ φ ⟨h0, h0_lt, _⟩ ↦ by
      cases G
      · exact False.elim (hG rfl)
      · rw [cosX_spherical]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h0_lt rfl⟩
      · rw [cosX_hyperbolic]; exact Real.cosh_pos _
    have hlt_pi : G = .spherical → Ioo 0 h ⊆ Icc 0 Real.pi := fun hGs t ht ↦
      ⟨ht.1.le, ht.2.le.trans (by linarith [hh_lt hGs, Real.pi_pos])⟩
    have hinj_base := injOn_pappusSolidParam_coneAxisFrame hG (k := 1) hlt_pi
      (S := fun _ ↦ {φ : Fin 2 → ℝ | 0 < φ 0 ∧ (G = .spherical → φ 0 < Real.pi / 2) ∧
        φ 1 ∈ Ioo 0 (2 * Real.pi)})
      hcos_pos fun _ _ ↦ polygonCone_injOn hG
    refine hinj_base.mono fun u hu ↦ ?_
    refine ⟨hu.1.1, ?_⟩
    have h0_pos : 0 < u 1 := lt_of_le_of_ne hu.1.2.2.1 (Ne.symm fun h0 ↦ hu.2 (Or.inl h0))
    have h0_lt : G = .spherical → u 1 < Real.pi / 2 := fun hGs ↦
      hu.1.2.2.2.trans_lt ((polygonConePolarRadius_bounds hG hm ha0 ha hh0
        (fun hc ↦ (hh_lt hc).le) hu.1.1.1.le hu.1.1.2.le (u 2)).2 hGs)
    have h1_oo : u 2 ∈ Ioo 0 (2 * Real.pi) :=
      ⟨lt_of_le_of_ne hu.1.2.1.1 (Ne.symm fun h0 ↦ hu.2 (Or.inr (Or.inl h0))),
        lt_of_le_of_ne hu.1.2.1.2 fun h0 ↦ hu.2 (Or.inr (Or.inr h0))⟩
    exact ⟨h0_pos, h0_lt, h1_oo⟩
  hspeed_sign := fun t ht ↦ Or.inl fun φ hφ ↦ by
    rw [frameNormalSpeed_coneAxisFrame_eq hG]
    cases G
    · exact False.elim (hG rfl)
    · rw [cosX_spherical]
      have h0_lt : φ 0 < Real.pi / 2 := hφ.1.2.2.trans_lt
        ((polygonConePolarRadius_bounds hG hm ha0 ha hh0 (fun hc ↦ (hh_lt hc).le)
          ht.1.le ht.2.le (φ 1)).2 rfl)
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hφ.1.2.1], h0_lt⟩).le
    · rw [cosX_hyperbolic]; exact (Real.cosh_pos _).le
  ρ := 1
  hρ_nonneg := fun _ _ ↦ zero_le_one
  hsolid_bdd := by
    have heq : (⋃ t ∈ Icc 0 h, pappusLeafParam hG (coneAxisFrame G 2 t) ''
        polygonConeDomain G n a h t) = rightPolygonCone G hG n a h := by
      rw [rightPolygonCone_def G hG]
      refine Set.iUnion₂_congr fun t ht ↦ ?_
      rw [← stdParamModel_polygonConeDomain hG hm ha0 ha hh0 (fun hc ↦ (hh_lt hc).le)
        ht.1 ht.2, Set.image_image]
      exact Set.image_congr fun φ _ ↦ (coneLeafEmbed_stdParamModel_ne_euclidean hG 2 t φ).symm
    rw [heq]
    exact isBounded_rightPolygonCone hG hm ha0 ha hh0 fun hc ↦ (hh_lt hc).le
  hρ_solid_int := by
    have heq : (⋃ t ∈ Icc 0 h, pappusLeafParam hG (coneAxisFrame G 2 t) ''
        polygonConeDomain G n a h t) = rightPolygonCone G hG n a h := by
      rw [rightPolygonCone_def G hG]
      refine Set.iUnion₂_congr fun t ht ↦ ?_
      rw [← stdParamModel_polygonConeDomain hG hm ha0 ha hh0 (fun hc ↦ (hh_lt hc).le)
        ht.1 ht.2, Set.image_image]
      exact Set.image_congr fun φ _ ↦ (coneLeafEmbed_stdParamModel_ne_euclidean hG 2 t φ).symm
    rw [heq]
    exact integrableOn_one_rightPolygonCone hG hm ha0 ha hh0 fun hc ↦ (hh_lt hc).le
  hρ_leaf_int := fun t ht ↦ by
    have heq : pappusLeafParam hG (coneAxisFrame G 2 t) '' polygonConeDomain G n a h t =
        coneLeafEmbed G 2 t '' regularPolygonDisk G hG n (conePolygonSliceSide G n a h t) := by
      rw [← conePolygonSlice_of_ne_zero G hG n a h ht.1.ne',
        ← stdParamModel_polygonConeDomain hG hm ha0 ha hh0 (fun hc ↦ (hh_lt hc).le)
          ht.1.le ht.2.le, Set.image_image]
      exact Set.image_congr fun φ _ ↦ (coneLeafEmbed_stdParamModel_ne_euclidean hG 2 t φ).symm
    rw [heq, integrableOn_one_coneLeafEmbed_image]
    cases G
    · exact False.elim (hG rfl)
    · obtain ⟨_, _, _, hγ0, _, hγ_lt, _, _⟩ :=
        conePolygonSliceSide_bounds_spherical hm ha0 (ha rfl) hh0 (hh_lt rfl).le ht.1 ht.2.le
      exact integrableOn_one_regularPolygonDisk (by decide) hm hγ0 (Or.inl ⟨rfl, hγ_lt⟩)
    · obtain ⟨_, _, hγ0, _, _, _⟩ :=
        conePolygonSliceSide_bounds_hyperbolic hm ha0 hh0 ht.1 ht.2.le
      exact integrableOn_one_regularPolygonDisk (by decide) hm hγ0 (Or.inr rfl)
  hleaf_centroid := fun t ht ↦ by
    have heq : pappusLeafParam hG (coneAxisFrame G 2 t) '' polygonConeDomain G n a h t =
        coneLeafEmbed G 2 t '' regularPolygonDisk G hG n (conePolygonSliceSide G n a h t) := by
      rw [← conePolygonSlice_of_ne_zero G hG n a h ht.1.ne',
        ← stdParamModel_polygonConeDomain hG hm ha0 ha hh0 (fun hc ↦ (hh_lt hc).le)
          ht.1.le ht.2.le, Set.image_image]
      exact Set.image_congr fun φ _ ↦ (coneLeafEmbed_stdParamModel_ne_euclidean hG 2 t φ).symm
    rw [heq]
    have hθ := pi_div_mem_Ioo hm
    have htθ_pos : 0 < Real.tan (Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    cases G
    · exact False.elim (hG rfl)
    · obtain ⟨_, _, _, hγ0, _, hγ_lt, _, _⟩ :=
        conePolygonSliceSide_bounds_spherical hm ha0 (ha rfl) hh0 (hh_lt rfl).le ht.1 ht.2.le
      have hvec := manifoldIntegralVec_regularPolygonDisk_spherical hm hγ0 hγ_lt
      have hM_nn : 0 ≤ (n : ℝ) * conePolygonSliceSide .spherical n a h t / 2 *
          Real.tan (conePolygonSliceSide .spherical n a h t / 2) / Real.tan (Real.pi / n) := by
        have hhalf_lt : conePolygonSliceSide .spherical n a h t / 2 < Real.pi / 2 :=
          (sph_params_bounds hm hγ0 hγ_lt).2.1.trans hθ.2
        have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hγ0) hhalf_lt
        positivity
      rw [manifoldIntegralVec_coneLeafEmbed_image_of_eq_smul 2 2 t hvec,
        manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul 2 2 t hM_nn hvec]
    · obtain ⟨_, _, hγ0, _, _, _⟩ :=
        conePolygonSliceSide_bounds_hyperbolic hm ha0 hh0 ht.1 ht.2.le
      have hvec := manifoldIntegralVec_regularPolygonDisk_hyperbolic hm hγ0
      have hM_nn : 0 ≤ (n : ℝ) * conePolygonSliceSide .hyperbolic n a h t / 2 *
          Real.tanh (conePolygonSliceSide .hyperbolic n a h t / 2) / Real.tan (Real.pi / n) := by
        have htanh_pos : 0 < Real.tanh (conePolygonSliceSide .hyperbolic n a h t / 2) := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_pos (Real.sinh_pos_iff.mpr (half_pos hγ0)) (Real.cosh_pos _)
        positivity
      rw [manifoldIntegralVec_coneLeafEmbed_image_of_eq_smul 2 2 t hvec,
        manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul 2 2 t hM_nn hvec]

theorem solid_polygonConePappusSolid {G : GeometryKind} (hG : G ≠ .euclidean) {n : ℕ}
    (hm : 3 ≤ n) {a h : ℝ} (ha0 : 0 < a) (ha : G = .spherical → a < 2 * Real.pi / n)
    (hh0 : 0 < h) (hh_lt : G = .spherical → h < Real.pi / 2) :
    (polygonConePappusSolid hG hm ha0 ha hh0 hh_lt).solid = rightPolygonCone G hG n a h := by
  rw [NonEuclideanPappusSolid.solid_def, rightPolygonCone_def G hG]
  simp_rw [NonEuclideanPappusSolid.leafParam_def]
  refine Set.iUnion₂_congr fun t ht ↦ ?_
  rw [← stdParamModel_polygonConeDomain hG hm ha0 ha hh0 (fun hc ↦ (hh_lt hc).le) ht.1 ht.2,
    Set.image_image]
  exact Set.image_congr fun φ _ ↦ (coneLeafEmbed_stdParamModel_ne_euclidean hG 2 t φ).symm

/-! ### 2. Volume Formulas for Spherical and Hyperbolic Regular-Polygon Cones -/

/-- Smooth Pappus integral formula for a spherical 3D right regular $n$-gonal cone:
$\int_0^h \frac{n \gamma(t)}{2} \tan(\gamma(t)/2) \cot(\pi/n)\,\mathrm{d}t$. -/
theorem manifoldTotalMass_rightPolygonCone_spherical_smooth {n : ℕ} (hm : 3 ≤ n) {a h : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / n) (hh0 : 0 < h) (hh_lt : h < Real.pi / 2) :
    manifoldTotalMass .spherical 3 (rightPolygonCone .spherical (by decide) n a h) 1 =
      ∫ t in (0 : ℝ)..h, (n : ℝ) * conePolygonSliceSide .spherical n a h t / 2 *
        Real.tan (conePolygonSliceSide .spherical n a h t / 2) / Real.tan (Real.pi / n) := by
  let P := polygonConePappusSolid (G := .spherical) (by decide) hm ha0 (fun _ ↦ ha) hh0
    (fun _ ↦ hh_lt)
  have htot := P.totalMass_solid_eq_intervalIntegral
  have ha_eq : P.a = 0 := rfl
  have hb_eq : P.b = h := rfl
  have hρ_eq : P.ρ = 1 := rfl
  rw [solid_polygonConePappusSolid (by decide) hm ha0 (fun _ ↦ ha) hh0 (fun _ ↦ hh_lt),
    ha_eq, hb_eq] at htot
  have htot_lhs :
      manifoldTotalMass .spherical 3 (rightPolygonCone .spherical (by decide) n a h) 1 =
      manifoldTotalMass .spherical 3 (rightPolygonCone .spherical (by decide) n a h) P.ρ := by
    rw [hρ_eq]
  rw [htot_lhs, htot]
  refine intervalIntegral.integral_congr_ae ?_
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne0] with t ht0 ht
  rw [Set.uIoc_of_le hh0.le] at ht
  have htp : 0 < t := lt_of_le_of_ne ht.1.le (Ne.symm ht0)
  have hleaf : P.leaf t =
      coneLeafEmbed .spherical 2 t '' regularPolygonDisk .spherical (by decide) n
        (conePolygonSliceSide .spherical n a h t) := by
    rw [NonEuclideanPappusSolid.leaf_of_mem_Icc _ ⟨ht.1.le, ht.2⟩]
    simp_rw [NonEuclideanPappusSolid.leafParam_def]
    dsimp only [P, polygonConePappusSolid]
    rw [← conePolygonSlice_of_ne_zero .spherical (by decide) n a h htp.ne',
      ← stdParamModel_polygonConeDomain (by decide) hm ha0 (fun _ ↦ ha) hh0
        (fun _ ↦ hh_lt.le) ht.1.le ht.2, Set.image_image]
    exact Set.image_congr fun φ _ ↦
      (coneLeafEmbed_stdParamModel_ne_euclidean (by decide) 2 t φ).symm
  have hcos : P.cosSlant t = 1 := by
    rw [NonEuclideanPappusSolid.cosSlant_def, NonEuclideanPappusSolid.tVec_def,
      NonEuclideanPappusSolid.pVec_def]
    change ambientBilin .spherical 3 (colVec (coneAxisFrameDeriv .spherical 2 t) (Fin.last 3))
      (colVec (coneAxisFrame .spherical 2 t) 0) = 1
    exact cosSlant_coneAxisFrame_eq_one (by decide) 2 t
  obtain ⟨_, _, _, hγ0, _, hγ_lt, _, _⟩ :=
    conePolygonSliceSide_bounds_spherical hm ha0 ha hh0 hh_lt.le htp ht.2
  have hcen' : manifoldCenteredMass .spherical 2 (P.leaf t) 1 (fun _ _ ↦ zero_le_one) =
      (n : ℝ) * conePolygonSliceSide .spherical n a h t / 2 *
        Real.tan (conePolygonSliceSide .spherical n a h t / 2) / Real.tan (Real.pi / n) := by
    rw [hleaf, manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul 2 2 t (by
        have hθ := pi_div_mem_Ioo hm
        have htan_p := Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hγ0)
          ((sph_params_bounds hm hγ0 hγ_lt).2.1.trans hθ.2)
        have htanθ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
        positivity) (manifoldIntegralVec_regularPolygonDisk_spherical hm hγ0 hγ_lt)]
  have hcen : manifoldCenteredMass .spherical 2 (P.leaf t) P.ρ (P.rho_nonneg_leaf t) =
      (n : ℝ) * conePolygonSliceSide .spherical n a h t / 2 *
        Real.tan (conePolygonSliceSide .spherical n a h t / 2) / Real.tan (Real.pi / n) := by
    rw [← hcen', manifoldCenteredMass_def, manifoldCenteredMass_def]
    congr 2
  rw [hcen, hcos, mul_one]

/-- **Spherical 3D right regular $n$-gonal cone volume (`\label{cone2}`, Subsection 5.4.4)**:
$\int_0^h \frac{n}{\sqrt{1 + \cot^2 b \sin^2 h \csc^2 t}} \arctan\!\left(
\frac{\tan(\pi/n)}{\sqrt{1 + \cot^2 b \sin^2 h \csc^2 t}}\right)\,\mathrm{d}t$,
with $\cot^2 b = \tan^2(\pi/n) \cot^2(a/2) - 1$. -/
theorem manifoldTotalMass_rightPolygonCone_spherical {n : ℕ} (hm : 3 ≤ n) {a h : ℝ}
    (ha0 : 0 < a) (ha : a < 2 * Real.pi / n) (hh0 : 0 < h) (hh_lt : h < Real.pi / 2) :
    let b := sphApothem n a
    let cotSqB := (Real.tan b)⁻¹ ^ 2
    cotSqB = Real.tan (Real.pi / n) ^ 2 * (Real.tan (a / 2))⁻¹ ^ 2 - 1 ∧
      manifoldTotalMass .spherical 3 (rightPolygonCone .spherical (by decide) n a h) 1 =
        ∫ t in (0 : ℝ)..h,
          ((n : ℝ) / Real.sqrt (1 + cotSqB * Real.sin h ^ 2 * (Real.sin t)⁻¹ ^ 2)) *
            Real.arctan (Real.tan (Real.pi / n) /
              Real.sqrt (1 + cotSqB * Real.sin h ^ 2 * (Real.sin t)⁻¹ ^ 2)) := by
  dsimp only
  obtain ⟨hb0, hb_lt, _, _, hcotb⟩ := sphApothem_props hm ha0 ha
  refine ⟨(by rw [hcotb]; ring), ?_⟩
  rw [manifoldTotalMass_rightPolygonCone_spherical_smooth hm ha0 ha hh0 hh_lt]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 ∧ t ≠ h :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hne] with t ⟨ht0, hth⟩ ht
  rw [Set.uIoc_of_le hh0.le] at ht
  have htp : 0 < t := ht.1
  have hpi := Real.pi_pos
  have hθ := pi_div_mem_Ioo hm
  have htθ_pos : 0 < Real.tan (Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  obtain ⟨hα0, hα_lt, _, _, _, _, _, htan_γ⟩ :=
    conePolygonSliceSide_bounds_spherical hm ha0 ha hh0 hh_lt.le htp ht.2
  have hsin_pos : 0 < Real.sin (conePolygonSliceApothem .spherical n a h t) :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  have hrad_pos : 0 < 1 + (Real.tan (sphApothem n a))⁻¹ ^ 2 * Real.sin h ^ 2 * (Real.sin t)⁻¹ ^ 2 :=
    by positivity
  have hsin_sq : Real.sin (conePolygonSliceApothem .spherical n a h t) ^ 2 =
      (1 + (Real.tan (sphApothem n a))⁻¹ ^ 2 * Real.sin h ^ 2 * (Real.sin t)⁻¹ ^ 2)⁻¹ := by
    have ht_oo : t ∈ Ioo 0 (Real.pi / 2) := ⟨htp, ht.2.trans_lt hh_lt⟩
    rw [conePolygonSliceApothem_spherical, sin_sq_coneSliceRadius_spherical hb0 hb_lt hh0
      (by linarith), sin_sq_div_sin_sq_add_sq_eq_inv (by linarith) ht_oo]
    congr 1; ring
  have hsin_eq : Real.sin (conePolygonSliceApothem .spherical n a h t) =
      (Real.sqrt (1 + (Real.tan (sphApothem n a))⁻¹ ^ 2 *
        Real.sin h ^ 2 * (Real.sin t)⁻¹ ^ 2))⁻¹ := by
    refine (sq_eq_sq₀ hsin_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp ?_
    rw [hsin_sq]
    conv_rhs => rw [inv_pow, Real.sq_sqrt hrad_pos.le]
  have hγ_half : conePolygonSliceSide .spherical n a h t / 2 =
      Real.arctan (Real.tan (Real.pi / n) / Real.sqrt (1 + (Real.tan (sphApothem n a))⁻¹ ^ 2 *
        Real.sin h ^ 2 * (Real.sin t)⁻¹ ^ 2)) := by
    rw [conePolygonSliceSide_spherical, show 2 * Real.arctan _ / 2 = Real.arctan _ by ring,
      hsin_eq, ← div_eq_mul_inv]
  rw [mul_div_assoc ((n : ℝ)), htan_γ, hγ_half, hsin_eq]
  field_simp [htθ_pos.ne']

/-- Smooth Pappus integral formula for a hyperbolic 3D right regular $n$-gonal cone:
$\int_0^h \frac{n \gamma(t)}{2} \tanh(\gamma(t)/2) \cot(\pi/n)\,\mathrm{d}t$. -/
theorem manifoldTotalMass_rightPolygonCone_hyperbolic_smooth {n : ℕ} (hm : 3 ≤ n) {a h : ℝ}
    (ha0 : 0 < a) (hh0 : 0 < h) :
    manifoldTotalMass .hyperbolic 3 (rightPolygonCone .hyperbolic (by decide) n a h) 1 =
      ∫ t in (0 : ℝ)..h, (n : ℝ) * conePolygonSliceSide .hyperbolic n a h t / 2 *
        Real.tanh (conePolygonSliceSide .hyperbolic n a h t / 2) / Real.tan (Real.pi / n) := by
  let P := polygonConePappusSolid (G := .hyperbolic) (by decide) hm ha0 (fun hc ↦ by cases hc) hh0
    (fun hc ↦ by cases hc)
  have htot := P.totalMass_solid_eq_intervalIntegral
  have ha_eq : P.a = 0 := rfl
  have hb_eq : P.b = h := rfl
  have hρ_eq : P.ρ = 1 := rfl
  rw [solid_polygonConePappusSolid (by decide) hm ha0 (fun hc ↦ by cases hc) hh0
    (fun hc ↦ by cases hc), ha_eq, hb_eq] at htot
  have htot_lhs :
      manifoldTotalMass .hyperbolic 3 (rightPolygonCone .hyperbolic (by decide) n a h) 1 =
      manifoldTotalMass .hyperbolic 3 (rightPolygonCone .hyperbolic (by decide) n a h) P.ρ := by
    rw [hρ_eq]
  rw [htot_lhs, htot]
  refine intervalIntegral.integral_congr_ae ?_
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [hne0] with t ht0 ht
  rw [Set.uIoc_of_le hh0.le] at ht
  have htp : 0 < t := lt_of_le_of_ne ht.1.le (Ne.symm ht0)
  have hleaf : P.leaf t =
      coneLeafEmbed .hyperbolic 2 t '' regularPolygonDisk .hyperbolic (by decide) n
        (conePolygonSliceSide .hyperbolic n a h t) := by
    rw [NonEuclideanPappusSolid.leaf_of_mem_Icc _ ⟨ht.1.le, ht.2⟩]
    simp_rw [NonEuclideanPappusSolid.leafParam_def]
    dsimp only [P, polygonConePappusSolid]
    rw [← conePolygonSlice_of_ne_zero .hyperbolic (by decide) n a h htp.ne',
      ← stdParamModel_polygonConeDomain (by decide) hm ha0 (fun hc ↦ by cases hc) hh0
        (fun hc ↦ by cases hc) ht.1.le ht.2, Set.image_image]
    exact Set.image_congr fun φ _ ↦
      (coneLeafEmbed_stdParamModel_ne_euclidean (by decide) 2 t φ).symm
  have hcos : P.cosSlant t = 1 := by
    rw [NonEuclideanPappusSolid.cosSlant_def, NonEuclideanPappusSolid.tVec_def,
      NonEuclideanPappusSolid.pVec_def]
    change ambientBilin .hyperbolic 3 (colVec (coneAxisFrameDeriv .hyperbolic 2 t) (Fin.last 3))
      (colVec (coneAxisFrame .hyperbolic 2 t) 0) = 1
    exact cosSlant_coneAxisFrame_eq_one (by decide) 2 t
  obtain ⟨_, _, hγ0, _, _, _⟩ := conePolygonSliceSide_bounds_hyperbolic hm ha0 hh0 htp ht.2
  have hcen' : manifoldCenteredMass .hyperbolic 2 (P.leaf t) 1 (fun _ _ ↦ zero_le_one) =
      (n : ℝ) * conePolygonSliceSide .hyperbolic n a h t / 2 *
        Real.tanh (conePolygonSliceSide .hyperbolic n a h t / 2) / Real.tan (Real.pi / n) := by
    rw [hleaf, manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul 2 2 t (by
        have hθ := pi_div_mem_Ioo hm
        have htanθ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
        have htanh_p : 0 < Real.tanh (conePolygonSliceSide .hyperbolic n a h t / 2) := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_pos (Real.sinh_pos_iff.mpr (half_pos hγ0)) (Real.cosh_pos _)
        positivity) (manifoldIntegralVec_regularPolygonDisk_hyperbolic hm hγ0)]
  have hcen : manifoldCenteredMass .hyperbolic 2 (P.leaf t) P.ρ (P.rho_nonneg_leaf t) =
      (n : ℝ) * conePolygonSliceSide .hyperbolic n a h t / 2 *
        Real.tanh (conePolygonSliceSide .hyperbolic n a h t / 2) / Real.tan (Real.pi / n) := by
    rw [← hcen', manifoldCenteredMass_def, manifoldCenteredMass_def]
    congr 2
  rw [hcen, hcos, mul_one]

/-- **Hyperbolic 3D right regular $n$-gonal cone volume (Subsection 5.4.4)**:
$\int_0^h \frac{n}{\sqrt{-1 + \coth^2 b \sinh^2 h\,\mathrm{csch}^2 t}}\,\mathrm{artanh}\!\left(
\frac{\tan(\pi/n)}{\sqrt{-1 + \coth^2 b \sinh^2 h\,\mathrm{csch}^2 t}}\right)\,\mathrm{d}t$,
with $\coth^2 b = \tan^2(\pi/n) \coth^2(a/2) + 1$. -/
theorem manifoldTotalMass_rightPolygonCone_hyperbolic {n : ℕ} (hm : 3 ≤ n) {a h : ℝ}
    (ha0 : 0 < a) (hh0 : 0 < h) :
    let b := hypApothem n a
    let cothSqB := (Real.tanh b)⁻¹ ^ 2
    cothSqB = Real.tan (Real.pi / n) ^ 2 * (Real.tanh (a / 2))⁻¹ ^ 2 + 1 ∧
      manifoldTotalMass .hyperbolic 3 (rightPolygonCone .hyperbolic (by decide) n a h) 1 =
        ∫ t in (0 : ℝ)..h,
          ((n : ℝ) / Real.sqrt (-1 + cothSqB * Real.sinh h ^ 2 * (Real.sinh t)⁻¹ ^ 2)) *
            Real.artanh (Real.tan (Real.pi / n) /
              Real.sqrt (-1 + cothSqB * Real.sinh h ^ 2 * (Real.sinh t)⁻¹ ^ 2)) := by
  dsimp only
  obtain ⟨hb0, _, _, _, hcothb⟩ := hypApothem_props hm ha0
  refine ⟨(by rw [hcothb]; ring), ?_⟩
  rw [manifoldTotalMass_rightPolygonCone_hyperbolic_smooth hm ha0 hh0]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 ∧ t ≠ h :=
    (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
  filter_upwards [hne] with t ⟨ht0, hth⟩ ht
  rw [Set.uIoc_of_le hh0.le] at ht
  have htp : 0 < t := ht.1
  have ht_lt : t < h := lt_of_le_of_ne ht.2 hth
  have hθ := pi_div_mem_Ioo hm
  have htθ_pos : 0 < Real.tan (Real.pi / n) := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  obtain ⟨hα0, _, _, _, _, htanh_γ⟩ :=
    conePolygonSliceSide_bounds_hyperbolic hm ha0 hh0 htp ht.2
  have hsh_pos : 0 < Real.sinh (conePolygonSliceApothem .hyperbolic n a h t) :=
    Real.sinh_pos_iff.mpr hα0
  have htb_pos : 0 < Real.tanh (hypApothem n a) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hb0) (Real.cosh_pos _)
  have hinv_gt : 1 < (Real.tanh (hypApothem n a))⁻¹ :=
    (one_lt_inv₀ htb_pos).mpr (Real.tanh_lt_one _)
  have ha_gt : Real.sinh h < (Real.tanh (hypApothem n a))⁻¹ * Real.sinh h := by
    nlinarith [Real.sinh_pos_iff.mpr hh0]
  have hsht_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr htp
  have hsht_lt : Real.sinh t < (Real.tanh (hypApothem n a))⁻¹ * Real.sinh h :=
    (Real.sinh_lt_sinh.mpr ht_lt).trans ha_gt
  have hrad_pos : 0 < -1 + (Real.tanh (hypApothem n a))⁻¹ ^ 2 *
      Real.sinh h ^ 2 * (Real.sinh t)⁻¹ ^ 2 := by
    have h1 : 1 < ((Real.tanh (hypApothem n a))⁻¹ * Real.sinh h) ^ 2 * (Real.sinh t)⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv]
      exact (one_lt_div (sq_pos_of_pos hsht_pos)).mpr (by nlinarith)
    linarith [show ((Real.tanh (hypApothem n a))⁻¹ * Real.sinh h) ^ 2 * (Real.sinh t)⁻¹ ^ 2 =
      (Real.tanh (hypApothem n a))⁻¹ ^ 2 * Real.sinh h ^ 2 * (Real.sinh t)⁻¹ ^ 2 by ring]
  have hsh_sq : Real.sinh (conePolygonSliceApothem .hyperbolic n a h t) ^ 2 =
      (-1 + (Real.tanh (hypApothem n a))⁻¹ ^ 2 * Real.sinh h ^ 2 * (Real.sinh t)⁻¹ ^ 2)⁻¹ := by
    rw [conePolygonSliceApothem_hyperbolic,
      sinh_sq_coneSliceRadius_hyperbolic hb0 hh0 htp.le ht.2,
      sinh_sq_div_sq_sub_sinh_sq_eq_inv ha_gt ⟨htp, ht_lt⟩]
    congr 1; ring
  have hsh_eq : Real.sinh (conePolygonSliceApothem .hyperbolic n a h t) =
      (Real.sqrt (-1 + (Real.tanh (hypApothem n a))⁻¹ ^ 2 *
        Real.sinh h ^ 2 * (Real.sinh t)⁻¹ ^ 2))⁻¹ := by
    refine (sq_eq_sq₀ hsh_pos.le (inv_nonneg.mpr (Real.sqrt_nonneg _))).mp ?_
    rw [hsh_sq]
    conv_rhs => rw [inv_pow, Real.sq_sqrt hrad_pos.le]
  have hγ_half : conePolygonSliceSide .hyperbolic n a h t / 2 =
      Real.artanh (Real.tan (Real.pi / n) / Real.sqrt (-1 + (Real.tanh (hypApothem n a))⁻¹ ^ 2 *
        Real.sinh h ^ 2 * (Real.sinh t)⁻¹ ^ 2)) := by
    rw [conePolygonSliceSide_hyperbolic, show 2 * Real.artanh _ / 2 = Real.artanh _ by ring,
      hsh_eq, ← div_eq_mul_inv]
  rw [mul_div_assoc ((n : ℝ)), htanh_γ, hγ_half, hsh_eq]
  field_simp [htθ_pos.ne']

end Papers.arxiv_2412_03080
