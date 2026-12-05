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

public import Papers.arxiv_2412_03080.PappusConeLeaf

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Right Ball Cones in Three Geometries (Subsections 5.4.2–5.4.3)

Intrinsic right ball cones `rightBallCone G m r h` along `coneAxisCurve G m`, their Pappus-solid
realizations `ballConeEuclideanPappusSolid`, `ballConeNonEuclideanPappusSolid`, and
`ballConePappusSolid`, geodesic right-triangle slice laws, general
`n`-dimensional right cone volume formulas, and closed-form 3D right
circular cone volumes across $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$ under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.rightBallCone`,
  `Papers.arxiv_2412_03080.rightBallCone_subset_closedBall`,
  `Papers.arxiv_2412_03080.isBounded_rightBallCone`,
  `Papers.arxiv_2412_03080.integrableOn_one_rightBallCone`:
  right cone over a geodesic ball, ambient ball containment, boundedness, and integrability.
* `Papers.arxiv_2412_03080.ballConeEuclideanPappusSolid`,
  `Papers.arxiv_2412_03080.ballConeNonEuclideanPappusSolid`,
  `Papers.arxiv_2412_03080.solid_ballConeEuclideanPappusSolid`,
  `Papers.arxiv_2412_03080.solid_ballConeNonEuclideanPappusSolid`,
  `Papers.arxiv_2412_03080.ballConePappusSolid`:
  verified `PappusSolid` realizations of `rightBallCone`.
* `Papers.arxiv_2412_03080.rightBallCone_triangle_laws_spherical`,
  `Papers.arxiv_2412_03080.rightBallCone_triangle_laws_hyperbolic`:
  geodesic right-triangle slice laws inside `rightBallCone`.
* `Papers.arxiv_2412_03080.manifoldTotalMass_rightBallCone_euclidean`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightBallCone_euclidean_of_two_le`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightBallCone_spherical_smooth`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightBallCone_spherical_csc`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightBallCone_spherical`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightBallCone_hyperbolic_smooth`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightBallCone_hyperbolic`:
  general $n$-dimensional right ball-cone volumes (`\label{general cone}`, Subsection 5.4.3).
* `Papers.arxiv_2412_03080.manifoldTotalMass_rightCircularCone_euclidean`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightCircularCone_spherical_integral`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightCircularCone_spherical`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightCircularCone_hyperbolic_integral`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_rightCircularCone_hyperbolic`:
  3D right circular cone volumes (`\label{cone}`, Subsection 5.4.2).

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`,
  Subsections 5.4.2–5.4.3 (`\label{cone}`,
  lines 2317–2387) and `triangle4.pdf_tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Right Ball Cone Definition and Basic Properties -/

/-- Right cone over an `m`-dimensional geodesic ball of base radius `r` and height `h` along
`coneAxisCurve G m` in $\mathbb{E}^{m+1}, \mathbb{S}^{m+1}$, or $\mathbb{H}^{m+1}$. -/
def rightBallCone (G : GeometryKind) (m : ℕ) (r h : ℝ) : Set (ModelSpace G (m + 1)) :=
  ⋃ t ∈ Icc 0 h,
    Metric.closedBall (coneAxisCurve G m t) (coneSliceRadius G r h t) ∩ coneHyperplane G m t

theorem rightBallCone_def (G : GeometryKind) (m : ℕ) (r h : ℝ) :
    rightBallCone G m r h = ⋃ t ∈ Icc 0 h,
      Metric.closedBall (coneAxisCurve G m t) (coneSliceRadius G r h t) ∩ coneHyperplane G m t :=
  by rfl

theorem rightBallCone_subset_closedBall {G : GeometryKind} (m : ℕ) {r h : ℝ} (hr : 0 ≤ r)
    (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_le : G = .spherical → h ≤ Real.pi / 2) :
    rightBallCone G m r h ⊆ Metric.closedBall (ModelSpace.basePoint G (m + 1)) (r + h) := by
  rintro q hq
  rw [rightBallCone_def, Set.mem_iUnion₂] at hq
  rcases hq with ⟨t, ht, hqb, _⟩
  rw [Metric.mem_closedBall] at hqb ⊢
  have hα := coneSliceRadius_le hr hr_lt hh hh_le ht.1 ht.2
  have hc : dist (coneAxisCurve G m t) (ModelSpace.basePoint G (m + 1)) = t := by
    rw [dist_comm]
    refine dist_basePoint_coneAxisCurve m ?_
    cases G
    · exact Or.inr ⟨by decide, ht.1⟩
    · exact Or.inl ⟨rfl, ht.1, ht.2.trans ((hh_le rfl).trans (by linarith [Real.pi_pos]))⟩
    · exact Or.inr ⟨by decide, ht.1⟩
  exact (dist_triangle q (coneAxisCurve G m t) _).trans (by linarith [ht.2])

theorem isBounded_rightBallCone {G : GeometryKind} (m : ℕ) {r h : ℝ} (hr : 0 ≤ r)
    (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_le : G = .spherical → h ≤ Real.pi / 2) :
    IsBounded (rightBallCone G m r h) :=
  Metric.isBounded_closedBall.subset (rightBallCone_subset_closedBall m hr hr_lt hh hh_le)

theorem integrableOn_one_rightBallCone {G : GeometryKind} (m : ℕ) {r h : ℝ} (hr : 0 ≤ r)
    (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_le : G = .spherical → h ≤ Real.pi / 2) :
    IntegrableOn (1 : ModelSpace G (m + 1) → ℝ) (rightBallCone G m r h) μHE[m + 1] :=
  (isBounded_and_integrableOn_one_of_subset_closedBall (Nat.succ_pos m)
    (rightBallCone_subset_closedBall m hr hr_lt hh hh_le)).2

/-! ### 2. `PappusSolid` Realizations of Right Ball Cones -/

private lemma coneSliceRadius_measurable (G : GeometryKind) (r h : ℝ) :
    Measurable (fun t : ℝ ↦ if t ∈ Icc 0 h then coneSliceRadius G r h t else 0) := by
  have hraw : Measurable (fun t ↦ coneSliceRadius G r h t) := by
    cases G
    · simp_rw [fun t ↦ coneSliceRadius_euclidean r h t]; exact measurable_const.mul measurable_id
    · simp_rw [fun t ↦ coneSliceRadius_spherical r h t]
      exact Real.continuous_arctan.measurable.comp
        (measurable_const.mul Real.continuous_sin.measurable)
    · simp_rw [fun t ↦ coneSliceRadius_hyperbolic r h t]
      have hart : Measurable Real.artanh := by
        have heq : Real.artanh = fun x ↦ Real.log (Real.sqrt ((1 + x) / (1 - x))) := rfl
        rw [heq]
        exact Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp
          ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))
      exact hart.comp (measurable_const.mul Real.continuous_sinh.measurable)
  exact Measurable.ite measurableSet_Icc hraw measurable_const

private def coneBallDomain (k : ℕ) (R : ℝ) : Set (Fin (k + 1) → ℝ) :=
  match k with
  | 0 => {φ : Fin 1 → ℝ | φ 0 ∈ Icc (-R) R}
  | l + 1 => {φ : Fin (l + 2) → ℝ | φ 0 ∈ Icc 0 R ∧ (fun j ↦ φ j.succ) ∈ angularBox (l + 1)}

private lemma stdParamModel_coneBallDomain {G : GeometryKind} (hG : G ≠ .euclidean) (k : ℕ)
    {R : ℝ} (_hR : 0 ≤ R) (hRpi : G = .spherical → R ≤ Real.pi) :
    stdParamModel G (k + 1) '' coneBallDomain k R =
      Metric.closedBall (ModelSpace.basePoint G (k + 1)) R := by
  cases k with
  | zero =>
      ext q; simp only [coneBallDomain, Set.mem_image, Set.mem_ofPred_eq, Metric.mem_closedBall]
      refine ⟨?_, ?_⟩
      · rintro ⟨φ, hφ, rfl⟩
        rw [dist_stdParamModel_one_basePoint hG]
        · exact abs_le.mpr hφ
        · cases G
          · exact False.elim (hG rfl)
          · exact Or.inl ⟨rfl, (abs_le.mpr hφ).trans (hRpi rfl)⟩
          · exact Or.inr ⟨rfl, trivial⟩
      · intro hq
        obtain ⟨t, ht_abs, hq_eq⟩ := exists_abs_eq_dist_stdParamModel_one_eq hG q
        exact ⟨fun _ ↦ t, abs_le.mp (ht_abs.trans_le hq), hq_eq⟩
  | succ l =>
      ext q; simp only [coneBallDomain, Set.mem_image, Set.mem_ofPred_eq, Metric.mem_closedBall]
      refine ⟨?_, ?_⟩
      · rintro ⟨φ, hφ, rfl⟩
        rw [dist_stdParamModel_basePoint_of_ne_euclidean hG]
        · exact hφ.1.2
        · cases G
          · exact False.elim (hG rfl)
          · exact Or.inl ⟨rfl, hφ.1.1, hφ.1.2.trans (hRpi rfl)⟩
          · exact Or.inr ⟨rfl, hφ.1.1⟩
      · intro hq
        obtain ⟨ψ, hψ, hq_eq⟩ := exists_mem_angularBox_stdParamModel_eq_of_ne_euclidean hG
          (Nat.succ_le_succ (Nat.zero_le l)) q
        exact ⟨Fin.cons (dist q (ModelSpace.basePoint G (l + 2))) ψ,
          ⟨⟨dist_nonneg, hq⟩, by simpa using hψ⟩, hq_eq⟩

private def coneBallZLeaf (k : ℕ) (R : ℝ) : Set (Fin (k + 1) → ℝ) :=
  match k with
  | 0 => {φ : Fin 1 → ℝ | φ 0 = -R ∨ φ 0 = R}
  | l + 1 => {φ : Fin (l + 2) → ℝ | φ 0 = 0 ∨ φ 0 = R} ∪
      ⋃ j : Fin (l + 1), {φ | φ j.succ = 0 ∨ φ j.succ = angularUpper (l + 1) j}

private lemma measurableSet_coneBallZLeaf (k : ℕ) (R : ℝ) : MeasurableSet (coneBallZLeaf k R) := by
  cases k with
  | zero =>
      exact (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
  | succ l =>
      refine ((measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)).union ?_
      exact MeasurableSet.iUnion fun j ↦
        (measurableSet_eq_fun (measurable_pi_apply j.succ) measurable_const).union
          (measurableSet_eq_fun (measurable_pi_apply j.succ) measurable_const)

private lemma volume_coneBallZLeaf (k : ℕ) (R : ℝ) : volume (coneBallZLeaf k R) = 0 := by
  cases k with
  | zero =>
      exact measure_union_null (volume_coord_eq_zero 0 (-R)) (volume_coord_eq_zero 0 R)
  | succ l =>
      refine measure_union_null
        (measure_union_null (volume_coord_eq_zero 0 0) (volume_coord_eq_zero 0 R)) ?_
      exact measure_iUnion_null fun j ↦ measure_union_null (volume_coord_eq_zero j.succ 0)
        (volume_coord_eq_zero j.succ (angularUpper (l + 1) j))

private def coneBallZSolid (k : ℕ) (f : ℝ → ℝ) : Set (Fin (k + 2) → ℝ) :=
  match k with
  | 0 => {u : Fin 2 → ℝ | u 1 = -(f (u 0)) ∨ u 1 = f (u 0)}
  | l + 1 => {u : Fin (l + 3) → ℝ | u 1 = 0 ∨ u 1 = f (u 0)} ∪
      ⋃ j : Fin (l + 1), {u | u j.succ.succ = 0 ∨ u j.succ.succ = angularUpper (l + 1) j}

private lemma measurableSet_coneBallZSolid (k : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    MeasurableSet (coneBallZSolid k f) := by
  have hf0 : Measurable (fun u : Fin (k + 2) → ℝ ↦ f (u 0)) := hf.comp (measurable_pi_apply 0)
  cases k with
  | zero =>
      exact (measurableSet_eq_fun (measurable_pi_apply 1) hf0.neg).union
        (measurableSet_eq_fun (measurable_pi_apply 1) hf0)
  | succ l =>
      refine ((measurableSet_eq_fun (measurable_pi_apply 1) measurable_const).union
        (measurableSet_eq_fun (measurable_pi_apply 1) hf0)).union ?_
      exact MeasurableSet.iUnion fun j ↦
        (measurableSet_eq_fun (measurable_pi_apply j.succ.succ) measurable_const).union
          (measurableSet_eq_fun (measurable_pi_apply j.succ.succ) measurable_const)

private lemma volume_coneBallZSolid (k : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    volume (coneBallZSolid k f) = 0 := by
  cases k with
  | zero =>
      exact measure_union_null (volume_graph_coord_one_eq_zero hf.neg)
        (volume_graph_coord_one_eq_zero hf)
  | succ l =>
      refine measure_union_null
        (measure_union_null (volume_coord_eq_zero 1 0) (volume_graph_coord_one_eq_zero hf)) ?_
      exact measure_iUnion_null fun j ↦ measure_union_null (volume_coord_eq_zero j.succ.succ 0)
        (volume_coord_eq_zero j.succ.succ (angularUpper (l + 1) j))

private lemma coneBall_paramVolumeElem_ne_zero {G : GeometryKind} (hG : G ≠ .euclidean) (k : ℕ)
    {R : ℝ} (hR_lt : G = .spherical → R < Real.pi / 2) {φ : Fin (k + 1) → ℝ}
    (hφ : φ ∈ coneBallDomain k R \ coneBallZLeaf k R) :
    paramVolumeElem G (jacobianMatrix (stdParam G (k + 1)) φ) ≠ 0 := by
  cases k with
  | zero =>
      cases G <;> [exact False.elim (hG rfl);
        simpa using (by rw [paramVolumeElem_stdParam_spherical_succ 0]; simp :
          paramVolumeElem .spherical (jacobianMatrix (stdParam .spherical 1) φ) ≠ 0);
        simpa using (by rw [paramVolumeElem_stdParam_hyperbolic_succ 0]; simp :
          paramVolumeElem .hyperbolic (jacobianMatrix (stdParam .hyperbolic 1) φ) ≠ 0)]
  | succ l =>
      have h0_oo : φ 0 ∈ Ioo 0 R :=
        ⟨lt_of_le_of_ne hφ.1.1.1 (Ne.symm fun h0 ↦ hφ.2 (Or.inl (Or.inl h0))),
          lt_of_le_of_ne hφ.1.1.2 fun h0 ↦ hφ.2 (Or.inl (Or.inr h0))⟩
      have hop : (fun j : Fin (l + 1) ↦ φ j.succ) ∈ angularOpenBox (l + 1) :=
        mem_angularOpenBox.mpr fun j ↦
          ⟨lt_of_le_of_ne (mem_angularBox.mp hφ.1.2 j).1
              (Ne.symm fun h0 ↦ hφ.2 (Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inl h0⟩))),
            lt_of_le_of_ne (mem_angularBox.mp hφ.1.2 j).2
              fun h0 ↦ hφ.2 (Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inr h0⟩))⟩
      have hsin0 : 0 < sinX G (φ 0) := by
        have hpi := Real.pi_pos
        cases G
        · exact False.elim (hG rfl)
        · rw [sinX_spherical]
          exact Real.sin_pos_of_pos_of_lt_pi h0_oo.1 (h0_oo.2.trans (by linarith [hR_lt rfl]))
        · rw [sinX_hyperbolic]; exact Real.sinh_pos_iff.mpr h0_oo.1
      have hjs : ∀ j : Fin (l + 1), l + 1 - 1 - j.1 ≠ 0 → φ j.succ ∈ Icc 0 Real.pi :=
        fun j hj ↦ by
          have hm := mem_angularBox.mp hφ.1.2 j
          rwa [angularUpper_def, ite_eq_right_iff.mpr fun h0 ↦ by omega] at hm
      have hpi := Real.pi_pos
      cases G
      · exact False.elim (hG rfl)
      · rw [paramVolumeElem_stdParam_spherical_of_mem_Icc
          ⟨h0_oo.1.le, h0_oo.2.le.trans (by linarith [hR_lt rfl])⟩ hjs]
        rw [sinX_spherical] at hsin0
        exact (mul_pos (pow_pos hsin0 (l + 1)) (prod_sin_angularOpenBox_pos hop)).ne'
      · rw [paramVolumeElem_stdParam_hyperbolic_of_nonneg_mem_Icc h0_oo.1.le hjs]
        rw [sinX_hyperbolic] at hsin0
        exact (mul_pos (pow_pos hsin0 (l + 1)) (prod_sin_angularOpenBox_pos hop)).ne'

private lemma coneBall_injOn {G : GeometryKind} (hG : G ≠ .euclidean) (k : ℕ) {R : ℝ}
    (hR_lt : G = .spherical → R < Real.pi / 2) :
    InjOn (stdParamModel G (k + 1)) (coneBallDomain k R \ coneBallZLeaf k R) := by
  intro φ₁ h₁ φ₂ h₂ heq
  have hv := congrArg ModelSpace.val heq; rw [val_stdParamModel, val_stdParamModel] at hv
  have hpi := Real.pi_pos
  cases k with
  | zero =>
      cases G
      · exact False.elim (hG rfl)
      · have h₁0 : φ₁ 0 ∈ Ioo (-R) R :=
          ⟨lt_of_le_of_ne h₁.1.1 (Ne.symm fun h0 ↦ h₁.2 (Or.inl h0)),
            lt_of_le_of_ne h₁.1.2 fun h0 ↦ h₁.2 (Or.inr h0)⟩
        have h₂0 : φ₂ 0 ∈ Ioo (-R) R :=
          ⟨lt_of_le_of_ne h₂.1.1 (Ne.symm fun h0 ↦ h₂.2 (Or.inl h0)),
            lt_of_le_of_ne h₂.1.2 fun h0 ↦ h₂.2 (Or.inr h0)⟩
        have hsin : Real.sin (φ₁ 0) = Real.sin (φ₂ 0) := by
          simpa [stdParam_def] using congrArg (fun v : Ambient 1 ↦ v (0 : Fin 1).castSucc) hv
        have hcos : Real.cos (φ₁ 0) = Real.cos (φ₂ 0) := by
          simpa only [stdParam_def, WithLp.ofLp_toLp, Fin.snoc_last] using
            congrArg (fun v : Ambient 1 ↦ v (Fin.last 1)) hv
        have habs := Real.injOn_cos
          ⟨abs_nonneg _, (abs_lt.mpr h₁0).le.trans (by linarith [hR_lt rfl])⟩
          ⟨abs_nonneg _, (abs_lt.mpr h₂0).le.trans (by linarith [hR_lt rfl])⟩
          (by rw [Real.cos_abs, Real.cos_abs, hcos])
        have h0 : φ₁ 0 = φ₂ 0 := by
          rcases abs_eq_abs.mp habs with h0 | h0
          · exact h0
          · rw [h0, Real.sin_neg] at hsin
            have hsin0 : Real.sin (φ₂ 0) = 0 := by linarith
            have hsin_abs : Real.sin |φ₂ 0| = 0 := by
              rcases abs_cases (φ₂ 0) with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp [ha, hsin0]
            by_contra hne
            have hsp := Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr fun hu ↦ hne (by linarith))
              ((abs_lt.mpr h₂0).trans (by linarith [hR_lt rfl]))
            linarith
        ext j; fin_cases j; exact h0
      · ext j; fin_cases j
        refine Real.sinh_injective ?_
        simpa [stdParam_def] using congrArg (fun v : Ambient 1 ↦ v (0 : Fin 1).castSucc) hv
  | succ l =>
      have h₁0 : φ₁ 0 ∈ Ioo 0 R :=
        ⟨lt_of_le_of_ne h₁.1.1.1 (Ne.symm fun h0 ↦ h₁.2 (Or.inl (Or.inl h0))),
          lt_of_le_of_ne h₁.1.1.2 fun h0 ↦ h₁.2 (Or.inl (Or.inr h0))⟩
      have h₂0 : φ₂ 0 ∈ Ioo 0 R :=
        ⟨lt_of_le_of_ne h₂.1.1.1 (Ne.symm fun h0 ↦ h₂.2 (Or.inl (Or.inl h0))),
          lt_of_le_of_ne h₂.1.1.2 fun h0 ↦ h₂.2 (Or.inl (Or.inr h0))⟩
      have hcos : cosX G (φ₁ 0) = cosX G (φ₂ 0) := by
        have hl := congrArg (fun v : Ambient (l + 2) ↦ v (Fin.last (l + 2))) hv
        rwa [stdParam_ne_euclidean_last hG, stdParam_ne_euclidean_last hG] at hl
      have h0 : φ₁ 0 = φ₂ 0 := by
        cases G
        · exact False.elim (hG rfl)
        · exact Real.injOn_cos ⟨h₁0.1.le, h₁0.2.le.trans (by linarith [hR_lt rfl])⟩
            ⟨h₂0.1.le, h₂0.2.le.trans (by linarith [hR_lt rfl])⟩ (by simpa using hcos)
        · simp only [cosX_hyperbolic] at hcos
          rw [← Real.arcosh_cosh h₁0.1.le, hcos, Real.arcosh_cosh h₂0.1.le]
      have hsin0 : 0 < sinX G (φ₁ 0) := by
        cases G
        · exact False.elim (hG rfl)
        · rw [sinX_spherical]
          exact Real.sin_pos_of_pos_of_lt_pi h₁0.1 (h₁0.2.trans (by linarith [hR_lt rfl]))
        · rw [sinX_hyperbolic]; exact Real.sinh_pos_iff.mpr h₁0.1
      have hop₁ : (fun j : Fin (l + 1) ↦ φ₁ j.succ) ∈ angularOpenBox (l + 1) :=
        mem_angularOpenBox.mpr fun j ↦
          ⟨lt_of_le_of_ne (mem_angularBox.mp h₁.1.2 j).1
              (Ne.symm fun h0 ↦ h₁.2 (Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inl h0⟩))),
            lt_of_le_of_ne (mem_angularBox.mp h₁.1.2 j).2
              fun h0 ↦ h₁.2 (Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inr h0⟩))⟩
      have hop₂ : (fun j : Fin (l + 1) ↦ φ₂ j.succ) ∈ angularOpenBox (l + 1) :=
        mem_angularOpenBox.mpr fun j ↦
          ⟨lt_of_le_of_ne (mem_angularBox.mp h₂.1.2 j).1
              (Ne.symm fun h0 ↦ h₂.2 (Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inl h0⟩))),
            lt_of_le_of_ne (mem_angularBox.mp h₂.1.2 j).2
              fun h0 ↦ h₂.2 (Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inr h0⟩))⟩
      have htail := injOn_unitSphereParam_angularOpenBox (Nat.succ_le_succ (Nat.zero_le l))
        hop₁ hop₂ <| funext fun i ↦ mul_left_cancel₀ hsin0.ne' (by
          have hi := congrArg (fun v : Ambient (l + 2) ↦ v i.castSucc) hv
          rwa [stdParam_ne_euclidean_castSucc hG, stdParam_ne_euclidean_castSucc hG, ← h0] at hi)
      ext i; exact Fin.cases h0 (fun j ↦ congrFun htail j) i

private lemma eucBallCone_leaf_eq (k : ℕ) {r h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) {t : ℝ}
    (ht : t ∈ Icc 0 h) :
    eucLeafParam (coneAxisCurve .euclidean (k + 1) t)
        (coneAxisFrame .euclidean (k + 1) t) ''
        {x : Fin (k + 1) → ℝ | ∑ i, x i ^ 2 ≤ coneSliceRadius .euclidean r h t ^ 2} =
      coneLeafEmbed .euclidean (k + 1) t ''
        Metric.closedBall (ModelSpace.basePoint .euclidean (k + 1))
          (coneSliceRadius .euclidean r h t) := by
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Metric.mem_closedBall]
  have hnorm (q : ModelSpace .euclidean (k + 1)) :
      ‖q.val - (ModelSpace.basePoint .euclidean (k + 1)).val‖ =
        Real.sqrt (∑ i : Fin (k + 1), q.val i.castSucc ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
    simp [PiLp.sub_apply, ModelSpace.val_basePoint, q.last_val_euclidean, Fin.castSucc_ne_last]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨stdParamModel .euclidean (k + 1) x, ?_, coneLeafEmbed_stdParamModel_euclidean _ _ _⟩
    rw [ModelSpace.dist_euclidean_eq, hnorm]
    have hsum : (∑ i : Fin (k + 1), (stdParamModel .euclidean (k + 1) x).val i.castSucc ^ 2) =
        ∑ i : Fin (k + 1), x i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        simp [val_stdParamModel, stdParam_def]
    rw [hsum]
    exact Real.sqrt_le_iff.mpr ⟨coneSliceRadius_nonneg (G := .euclidean) hr (fun h0 ↦ by cases h0)
      hh (fun h0 ↦ by cases h0) ht.1 ht.2, hx⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨fun i ↦ q.val i.castSucc, ?_, ?_⟩
    · rw [ModelSpace.dist_euclidean_eq, hnorm] at hq
      exact (Real.sqrt_le_iff.mp hq).2
    · rw [← coneLeafEmbed_stdParamModel_euclidean]
      congr 1; apply ModelSpace.ext
      ext i; refine Fin.lastCases ?_ (fun a ↦ ?_) i
      · simp [stdParam_def, q.last_val_euclidean]
      · simp [stdParam_def]

private lemma nonEucBallCone_leaf_eq {G : GeometryKind} (hG : G ≠ .euclidean) (k : ℕ) {r h : ℝ}
    (hr : 0 ≤ r) (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_lt : G = .spherical → h < Real.pi / 2) {t : ℝ} (ht : t ∈ Icc 0 h) :
    pappusLeafParam hG (coneAxisFrame G (k + 1) t) ''
        coneBallDomain k (coneSliceRadius G r h t) =
      coneLeafEmbed G (k + 1) t ''
        Metric.closedBall (ModelSpace.basePoint G (k + 1)) (coneSliceRadius G r h t) := by
  have hα_nn := coneSliceRadius_nonneg hr hr_lt hh (fun h0 ↦ by linarith [hh_lt h0]) ht.1 ht.2
  have hα_pi : G = .spherical → coneSliceRadius G r h t ≤ Real.pi := fun hGs ↦
    (coneSliceRadius_le hr hr_lt hh (fun h0 ↦ (hh_lt h0).le) ht.1 ht.2).trans
      (by linarith [hr_lt hGs])
  rw [← stdParamModel_coneBallDomain hG k hα_nn hα_pi, Set.image_image]
  exact Set.image_congr fun φ _ ↦ (coneLeafEmbed_stdParamModel_ne_euclidean hG _ _ _).symm

/-- Euclidean `EuclideanPappusSolid (k + 1)` realization of `rightBallCone .euclidean (k + 1) r h`
along `coneAxisCurve .euclidean (k + 1)`. -/
def ballConeEuclideanPappusSolid {k : ℕ} {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    EuclideanPappusSolid (k + 1) where
  a := 0
  b := h
  hab := hh.le
  c := coneAxisCurve .euclidean (k + 1)
  cDeriv := coneAxisNormal .euclidean (k + 1)
  hc_deriv := fun t _ ↦ hasDerivWithinAt_coneAxisCurve_euclidean (k + 1) _ t
  hcDeriv_cont := by
    have hconst : coneAxisNormal .euclidean (k + 1) =
        fun _ ↦ coneAxisNormal .euclidean (k + 1) 0 := by
      ext t i; simp [coneAxisNormal_def, cosX_euclidean]
    rw [hconst]; exact continuousOn_const
  hc_inj := injOn_coneAxisCurve (k + 1) (fun h0 ↦ by cases h0)
  F := coneAxisFrame .euclidean (k + 1)
  FDeriv := coneAxisFrameDeriv .euclidean (k + 1)
  hF_deriv := fun t _ i j ↦ (hasDerivAt_coneAxisFrame .euclidean (k + 1) t i j).hasDerivWithinAt
  hFDeriv_cont := continuousOn_coneAxisFrameDeriv .euclidean (k + 1) _
  hF_orth := fun t _ ↦ isJOrthonormal_coneAxisFrame .euclidean (k + 1) t
  hF_last := fun t _ ↦ colVec_coneAxisFrame_last_euclidean (k + 1) t
  ht_tan := fun t _ ↦ coneAxisNormal_mem_tangentSpaceAt .euclidean (k + 1) t
  ht_unit := fun t _ ↦ by
    rw [← ambientBilin_euclidean]
    exact ambientBilin_coneAxisNormal_self .euclidean (k + 1) t
  hpolar_nonneg := fun t _ ↦ by
    rw [colVec_coneAxisFrame_zero, ← ambientBilin_euclidean, ambientBilin_coneAxisNormal_self]
    exact zero_le_one
  D := fun t ↦ {x : Fin (k + 1) → ℝ | ∑ i, x i ^ 2 ≤ coneSliceRadius .euclidean r h t ^ 2}
  hΩ_meas := by
    let S₁ : Set (Fin (k + 2) → ℝ) := {u | u 0 ∈ Icc 0 h}
    let S₂ : Set (Fin (k + 2) → ℝ) :=
      {u | ∑ i : Fin (k + 1), u i.succ ^ 2 ≤ coneSliceRadius .euclidean r h (u 0) ^ 2}
    change MeasurableSet (S₁ ∩ S₂)
    refine ((measurable_pi_apply 0) measurableSet_Icc).inter ?_
    simp_rw [S₂, coneSliceRadius_euclidean]
    exact measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i.succ).pow_const 2)
      ((measurable_const.mul (measurable_pi_apply 0)).pow_const 2)
  Z_leaf := fun _ ↦ ∅
  hZ_leaf_meas := fun _ _ ↦ MeasurableSet.empty
  hZ_leaf_vol := fun _ _ ↦ by simp
  Z_solid := ∅
  hZ_solid_meas := MeasurableSet.empty
  hZ_solid_vol := by simp
  hsolid_reg := fun u _ ↦ by
    have heq : eucPappusAmbientParam (coneAxisCurve .euclidean (k + 1))
        (coneAxisFrame .euclidean (k + 1)) =
        fun v ↦ (coneAxisCurve .euclidean (k + 1) 0).val +
          WithLp.toLp 2 (Fin.snoc (Fin.snoc (fun i : Fin (k + 1) ↦ v i.succ) (v 0)) 0) := by
      ext v i
      have h1 : eucPappusAmbientParam (coneAxisCurve .euclidean (k + 1))
          (coneAxisFrame .euclidean (k + 1)) v =
          (eucLeafParam (coneAxisCurve .euclidean (k + 1) (v 0))
            (coneAxisFrame .euclidean (k + 1) (v 0)) (fun j ↦ v j.succ)).val := by
        rw [eucPappusAmbientParam_def,
          val_eucLeafParam_of_isJOrthonormal _
            (isJOrthonormal_coneAxisFrame .euclidean (k + 1) (v 0))
            (colVec_coneAxisFrame_last_euclidean (k + 1) (v 0))]
      rw [h1, val_eucLeafParam_coneAxisFrame]
      refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_) i <;>
        simp [ModelSpace.val_basePoint]
    let L : (Fin (k + 2) → ℝ) →L[ℝ] Ambient (k + 2) := LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (Fin.snoc (Fin.snoc (fun i : Fin (k + 1) ↦ v i.succ)
          (v 0)) 0)
        map_add' := fun x y ↦ by
          ext i; refine Fin.lastCases (by simp) (Fin.lastCases (by simp) fun j ↦ by simp) i
        map_smul' := fun a x ↦ by
          ext i; refine Fin.lastCases (by simp) (Fin.lastCases (by simp) fun j ↦ by simp) i }
    have hd_eq : eucPappusAmbientParam (coneAxisCurve .euclidean (k + 1))
        (coneAxisFrame .euclidean (k + 1)) = fun v ↦
        (coneAxisCurve .euclidean (k + 1) 0).val + L v := heq
    rw [hd_eq, fderiv_const_add, L.fderiv]
    intro v₁ v₂ hv
    have hc := fun i ↦ congrArg (fun w : Ambient (k + 2) ↦ w i) hv
    ext j; refine Fin.cases (by simpa [L] using hc (Fin.last (k + 1)).castSucc)
      (fun a ↦ by simpa [L] using hc a.castSucc.castSucc) j
  hsolid_inj := (injOn_eucPappusSolidParam_coneAxisFrame (k + 1) 0 h
    (fun t ↦ {x : Fin (k + 1) → ℝ | ∑ i, x i ^ 2 ≤ coneSliceRadius .euclidean r h t ^ 2})).mono
    fun u hu ↦ hu.1
  hspeed_sign := fun t _ ↦ Or.inl fun x _ ↦ by
    rw [eucNormalSpeed_coneAxisFrame_eq_one]; exact zero_le_one
  ρ := 1
  hρ_nonneg := fun _ _ ↦ zero_le_one
  hsolid_bdd := by
    have heq : (⋃ t ∈ Icc 0 h, eucLeafParam (coneAxisCurve .euclidean (k + 1) t)
        (coneAxisFrame .euclidean (k + 1) t) ''
          {x : Fin (k + 1) → ℝ | ∑ i, x i ^ 2 ≤ coneSliceRadius .euclidean r h t ^ 2}) =
        rightBallCone .euclidean (k + 1) r h :=
      Set.iUnion₂_congr fun t ht ↦ by
        rw [eucBallCone_leaf_eq k hr.le hh ht, coneLeafEmbed_closedBall]
    rw [heq]
    exact isBounded_rightBallCone (k + 1) hr.le (fun h0 ↦ by cases h0) hh (fun h0 ↦ by cases h0)
  hρ_solid_int := by
    have heq : (⋃ t ∈ Icc 0 h, eucLeafParam (coneAxisCurve .euclidean (k + 1) t)
        (coneAxisFrame .euclidean (k + 1) t) ''
          {x : Fin (k + 1) → ℝ | ∑ i, x i ^ 2 ≤ coneSliceRadius .euclidean r h t ^ 2}) =
        rightBallCone .euclidean (k + 1) r h :=
      Set.iUnion₂_congr fun t ht ↦ by
        rw [eucBallCone_leaf_eq k hr.le hh ht, coneLeafEmbed_closedBall]
    rw [heq]
    exact integrableOn_one_rightBallCone (k + 1) hr.le (fun h0 ↦ by cases h0) hh
      (fun h0 ↦ by cases h0)
  hρ_leaf_int := fun t ht ↦ by
    rw [eucBallCone_leaf_eq k hr.le hh (Ioo_subset_Icc_self ht),
      integrableOn_one_coneLeafEmbed_image]
    exact (isBounded_and_integrableOn_one_of_subset_closedBall (Nat.succ_pos k) Subset.rfl).2
  hleaf_centroid := fun t ht ↦ by
    rw [eucBallCone_leaf_eq k hr.le hh (Ioo_subset_Icc_self ht)]
    have hα_nn := coneSliceRadius_nonneg (G := .euclidean) hr.le (fun h0 ↦ by cases h0) hh
      (fun h0 ↦ by cases h0) ht.1.le ht.2.le
    have hvec := manifoldIntegralVec_closedBall_euclidean
      (ModelSpace.basePoint .euclidean (k + 1)) hα_nn
    change manifoldIntegralVec .euclidean (k + 1) _ 1 = _ at hvec
    rw [manifoldIntegralVec_coneLeafEmbed_image_of_eq_smul (k + 1) (k + 1) t hvec,
      manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul (k + 1) (k + 1) t
        (mul_nonneg (unitBallVolConst_pos (k + 1)).le (pow_nonneg hα_nn (k + 1))) hvec]

/-- Non-Euclidean `NonEuclideanPappusSolid G (k + 1)` realization of `rightBallCone G (k + 1) r h`
along `coneAxisCurve G (k + 1)` for `G ∈ {.spherical, .hyperbolic}`. -/
def ballConeNonEuclideanPappusSolid {G : GeometryKind} (hG : G ≠ .euclidean) {k : ℕ}
    {r h : ℝ} (hr : 0 < r) (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_lt : G = .spherical → h < Real.pi / 2) :
    NonEuclideanPappusSolid G (k + 1) where
  hG := hG
  a := 0
  b := h
  hab := hh.le
  c := coneAxisCurve G (k + 1)
  hc_inj := injOn_coneAxisCurve (k + 1) fun hGs t ht ↦
    ⟨ht.1.le, ht.2.le.trans (by linarith [hh_lt hGs, Real.pi_pos])⟩
  F := coneAxisFrame G (k + 1)
  FDeriv := coneAxisFrameDeriv G (k + 1)
  hF_deriv := fun t _ i j ↦ hasDerivWithinAt_coneAxisFrame G (k + 1) _ t i j
  hFDeriv_cont := continuousOn_coneAxisFrameDeriv G (k + 1) _
  hF_orth := fun t _ ↦ isJOrthonormal_coneAxisFrame G (k + 1) t
  hF_last := fun t _ ↦ colVec_coneAxisFrame_last_of_ne_euclidean hG (k + 1) t
  ht_tan := fun t _ ↦ by
    rw [colVec_coneAxisFrameDeriv_last_of_ne_euclidean hG]
    exact coneAxisNormal_mem_tangentSpaceAt G (k + 1) t
  ht_unit := fun t _ ↦ by
    rw [colVec_coneAxisFrameDeriv_last_of_ne_euclidean hG]
    exact ambientBilin_coneAxisNormal_self G (k + 1) t
  hpolar_nonneg := fun t _ ↦ by
    rw [cosSlant_coneAxisFrame_eq_one hG]; exact zero_le_one
  D := fun t ↦ coneBallDomain k (coneSliceRadius G r h t)
  hΩ_meas := by
    let α₀ : ℝ → ℝ := fun t ↦ if t ∈ Icc 0 h then coneSliceRadius G r h t else 0
    have hα₀ : Measurable α₀ := coneSliceRadius_measurable G r h
    have hΩ_eq : {u : Fin (k + 2) → ℝ | u 0 ∈ Icc 0 h ∧
          (fun i ↦ u i.succ) ∈ coneBallDomain k (coneSliceRadius G r h (u 0))} =
        {u | u 0 ∈ Icc 0 h ∧ (fun i ↦ u i.succ) ∈ coneBallDomain k (α₀ (u 0))} := by
      ext u; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hu; dsimp only [α₀]; split_ifs; rfl
    rw [hΩ_eq]
    have hm0 : Measurable (fun u : Fin (k + 2) → ℝ ↦ α₀ (u 0)) := hα₀.comp (measurable_pi_apply 0)
    cases k with
    | zero =>
        simp only [coneBallDomain]
        exact ((measurable_pi_apply 0) measurableSet_Icc).inter
          ((measurableSet_le hm0.neg (measurable_pi_apply 1)).inter
            (measurableSet_le (measurable_pi_apply 1) hm0))
    | succ l =>
        have hrew : {u : Fin (l + 3) → ℝ |
              u 0 ∈ Icc 0 h ∧ (fun i ↦ u i.succ) ∈ coneBallDomain (l + 1) (α₀ (u 0))} =
            ({u : Fin (l + 3) → ℝ | u 0 ∈ Icc 0 h} ∩
              ({u | 0 ≤ u 1} ∩ {u | u 1 ≤ α₀ (u 0)})) ∩
              ⋂ j : Fin (l + 1), {u | u j.succ.succ ∈ Icc 0 (angularUpper (l + 1) j)} := by
          ext u; simp only [coneBallDomain, mem_angularBox, Set.mem_inter_iff, Set.mem_iInter,
            Set.mem_ofPred_eq, Fin.succ_zero_eq_one, mem_Icc]
          tauto
        rw [hrew]
        exact (((measurable_pi_apply 0) measurableSet_Icc).inter
          ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
            (measurableSet_le (measurable_pi_apply 1) hm0))).inter
          (MeasurableSet.iInter fun j ↦ (measurable_pi_apply j.succ.succ) measurableSet_Icc)
  Z_leaf := fun t ↦ coneBallZLeaf k (coneSliceRadius G r h t)
  hZ_leaf_meas := fun t _ ↦ measurableSet_coneBallZLeaf k _
  hZ_leaf_vol := fun t _ ↦ measure_mono_null Set.inter_subset_right (volume_coneBallZLeaf k _)
  hleaf_reg := fun t ht φ hφ ↦ by
    rw [injective_fderiv_stdParam_iff_paramVolumeElem_ne_zero]
    have hα_lt : G = .spherical → coneSliceRadius G r h t < Real.pi / 2 := fun hGs ↦
      (coneSliceRadius_le hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le) ht.1.le ht.2.le).trans_lt
        (hr_lt hGs)
    exact coneBall_paramVolumeElem_ne_zero hG k hα_lt hφ
  hleaf_inj := fun t ht ↦ coneBall_injOn hG k fun hGs ↦
    (coneSliceRadius_le hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le) ht.1.le ht.2.le).trans_lt
      (hr_lt hGs)
  Z_solid := coneBallZSolid k (fun t ↦ if t ∈ Icc 0 h then coneSliceRadius G r h t else 0)
  hZ_solid_meas := measurableSet_coneBallZSolid k (coneSliceRadius_measurable G r h)
  hZ_solid_vol := measure_mono_null Set.inter_subset_right
    (volume_coneBallZSolid k (coneSliceRadius_measurable G r h))
  hsolid_reg := fun u hu ↦ by
    have hmem_oo : u 0 ∈ Ioo 0 h := hu.1.1
    have hmem_cc : u 0 ∈ Icc 0 h := Ioo_subset_Icc_self hmem_oo
    have hpi := Real.pi_pos
    rw [← Fin.cons_self_tail u]
    refine (injective_fderiv_pappusAmbientParam_cons_iff hG (Icc_mem_nhds hmem_oo.1 hmem_oo.2)
      (fun s _ ↦ isJOrthonormal_coneAxisFrame G (k + 1) s)
      (fun s _ ↦ colVec_coneAxisFrame_last_of_ne_euclidean hG (k + 1) s ▸
        (coneAxisCurve G (k + 1) s).property)
      (fun i j ↦ hasDerivAt_coneAxisFrame G (k + 1) (u 0) i j) _).mpr ⟨?_, ?_⟩
    · rw [frameNormalSpeed_coneAxisFrame_eq hG]
      have hα_le : coneSliceRadius G r h (u 0) ≤ r :=
        coneSliceRadius_le hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le) hmem_cc.1 hmem_cc.2
      cases G
      · exact False.elim (hG rfl)
      · rw [cosX_spherical]
        have habs : |(Fin.tail u) 0| ≤ coneSliceRadius .spherical r h (u 0) := by
          cases k with
          | zero => exact abs_le.mpr hu.1.2
          | succ l =>
              have hu1 : (Fin.tail u) 0 ∈ Icc 0 (coneSliceRadius .spherical r h (u 0)) :=
                hu.1.2.1
              rw [mem_Icc] at hu1
              exact abs_le.mpr ⟨by linarith [hu1.1, hu1.2], hu1.2⟩
        have habs' := abs_le.mp habs
        exact (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [habs'.1, hα_le, hr_lt rfl, hpi],
           by linarith [habs'.2, hα_le, hr_lt rfl, hpi]⟩).ne'
      · rw [cosX_hyperbolic]; exact (Real.cosh_pos _).ne'
    · rw [injective_fderiv_stdParam_iff_paramVolumeElem_ne_zero]
      have hφ_in : Fin.tail u ∈ coneBallDomain k (coneSliceRadius G r h (u 0)) \
          coneBallZLeaf k (coneSliceRadius G r h (u 0)) := by
        refine ⟨hu.1.2, fun hbad ↦ hu.2 ?_⟩
        cases k with
        | zero =>
            dsimp only [coneBallZSolid]
            rw [Set.mem_ofPred_eq]; split_ifs with h_in
            · exact hbad
            · exact False.elim (h_in hmem_cc)
        | succ l =>
            dsimp only [coneBallZSolid]
            rcases hbad with (h0 | h0) | hU
            · exact Or.inl (Or.inl h0)
            · refine Or.inl (Or.inr ?_); split_ifs with h_in
              · exact h0
              · exact False.elim (h_in hmem_cc)
            · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
              exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)
      have hα_lt : G = .spherical → coneSliceRadius G r h (u 0) < Real.pi / 2 := fun hGs ↦
        (coneSliceRadius_le hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le)
          hmem_cc.1 hmem_cc.2).trans_lt (hr_lt hGs)
      exact coneBall_paramVolumeElem_ne_zero hG k hα_lt hφ_in
  hsolid_inj := by
    have hpi := Real.pi_pos
    have hcos_pos : ∀ t ∈ Ioo 0 h, ∀ φ ∈ coneBallDomain k (coneSliceRadius G r h t) \
        coneBallZLeaf k (coneSliceRadius G r h t), 0 < cosX G (φ 0) := fun t ht φ hφ ↦ by
      have hα_le := coneSliceRadius_le hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le) ht.1.le ht.2.le
      cases G
      · exact False.elim (hG rfl)
      · rw [cosX_spherical]
        have habs : |φ 0| ≤ coneSliceRadius .spherical r h t := by
          cases k with
          | zero => exact abs_le.mpr hφ.1
          | succ l =>
              have h0 : φ 0 ∈ Icc 0 (coneSliceRadius .spherical r h t) := hφ.1.1
              rw [mem_Icc] at h0
              exact abs_le.mpr ⟨by linarith [h0.1, h0.2], h0.2⟩
        have habs' := abs_le.mp habs
        exact Real.cos_pos_of_mem_Ioo
          ⟨by linarith [habs'.1, hα_le, hr_lt rfl, hpi],
           by linarith [habs'.2, hα_le, hr_lt rfl, hpi]⟩
      · rw [cosX_hyperbolic]; exact Real.cosh_pos _
    have hlt_pi : G = .spherical → Ioo 0 h ⊆ Icc 0 Real.pi := fun hGs t ht ↦
      ⟨ht.1.le, ht.2.le.trans (by linarith [hh_lt hGs])⟩
    have hinj_base := injOn_pappusSolidParam_coneAxisFrame hG (k := k) hlt_pi
      (S := fun t ↦ coneBallDomain k (coneSliceRadius G r h t) \
        coneBallZLeaf k (coneSliceRadius G r h t))
      hcos_pos fun t ht ↦ coneBall_injOn hG k fun hGs ↦
        (coneSliceRadius_le hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le) ht.1.le ht.2.le).trans_lt
          (hr_lt hGs)
    refine hinj_base.mono fun u hu ↦ ?_
    refine ⟨hu.1.1, ⟨hu.1.2, fun hbad ↦ hu.2 ?_⟩⟩
    have hmem_cc : u 0 ∈ Icc 0 h := Ioo_subset_Icc_self hu.1.1
    cases k with
    | zero =>
        dsimp only [coneBallZSolid]; rw [Set.mem_ofPred_eq]; split_ifs with h_in
        · exact hbad
        · exact False.elim (h_in hmem_cc)
    | succ l =>
        dsimp only [coneBallZSolid]
        rcases hbad with (h0 | h0) | hU
        · exact Or.inl (Or.inl h0)
        · refine Or.inl (Or.inr ?_); split_ifs with h_in
          · exact h0
          · exact False.elim (h_in hmem_cc)
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
          exact Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)
  hspeed_sign := fun t ht ↦ Or.inl fun φ hφ ↦ by
    rw [frameNormalSpeed_coneAxisFrame_eq hG]
    have hα_le := coneSliceRadius_le hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le) ht.1.le ht.2.le
    have hpi := Real.pi_pos
    cases G
    · exact False.elim (hG rfl)
    · rw [cosX_spherical]
      have habs : |φ 0| ≤ coneSliceRadius .spherical r h t := by
        cases k with
        | zero => exact abs_le.mpr hφ.1
        | succ l =>
            have h0 : φ 0 ∈ Icc 0 (coneSliceRadius .spherical r h t) := hφ.1.1
            rw [mem_Icc] at h0
            exact abs_le.mpr ⟨by linarith [h0.1, h0.2], h0.2⟩
      have habs' := abs_le.mp habs
      exact (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [habs'.1, hα_le, hr_lt rfl, hpi],
         by linarith [habs'.2, hα_le, hr_lt rfl, hpi]⟩).le
    · rw [cosX_hyperbolic]; exact (Real.cosh_pos _).le
  ρ := 1
  hρ_nonneg := fun _ _ ↦ zero_le_one
  hsolid_bdd := by
    have heq : (⋃ t ∈ Icc 0 h, pappusLeafParam hG (coneAxisFrame G (k + 1) t) ''
        coneBallDomain k (coneSliceRadius G r h t)) = rightBallCone G (k + 1) r h :=
      Set.iUnion₂_congr fun t ht ↦ by
        rw [nonEucBallCone_leaf_eq hG k hr.le hr_lt hh hh_lt ht, coneLeafEmbed_closedBall]
    rw [heq]
    exact isBounded_rightBallCone (k + 1) hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le)
  hρ_solid_int := by
    have heq : (⋃ t ∈ Icc 0 h, pappusLeafParam hG (coneAxisFrame G (k + 1) t) ''
        coneBallDomain k (coneSliceRadius G r h t)) = rightBallCone G (k + 1) r h :=
      Set.iUnion₂_congr fun t ht ↦ by
        rw [nonEucBallCone_leaf_eq hG k hr.le hr_lt hh hh_lt ht, coneLeafEmbed_closedBall]
    rw [heq]
    exact integrableOn_one_rightBallCone (k + 1) hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le)
  hρ_leaf_int := fun t ht ↦ by
    rw [nonEucBallCone_leaf_eq hG k hr.le hr_lt hh hh_lt (Ioo_subset_Icc_self ht),
      integrableOn_one_coneLeafEmbed_image]
    exact (isBounded_and_integrableOn_one_of_subset_closedBall (Nat.succ_pos k) Subset.rfl).2
  hleaf_centroid := fun t ht ↦ by
    rw [nonEucBallCone_leaf_eq hG k hr.le hr_lt hh hh_lt (Ioo_subset_Icc_self ht)]
    have hα_nn := coneSliceRadius_nonneg hr.le hr_lt hh (fun h0 ↦ by linarith [hh_lt h0])
      ht.1.le ht.2.le
    have hα_pi : G = .spherical → coneSliceRadius G r h t ≤ Real.pi := fun hGs ↦
      (coneSliceRadius_le hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le) ht.1.le ht.2.le).trans
        (by linarith [hr_lt hGs])
    cases G
    · exact False.elim (hG rfl)
    · have hvec := manifoldIntegralVec_closedBall_spherical (Nat.succ_pos k)
        (ModelSpace.basePoint .spherical (k + 1)) hα_nn (hα_pi rfl)
      change manifoldIntegralVec .spherical (k + 1) _ 1 = _ at hvec
      have hM : 0 ≤ unitBallVolConst (k + 1) *
          Real.sin (coneSliceRadius .spherical r h t) ^ (k + 1) :=
        mul_nonneg (unitBallVolConst_pos (k + 1)).le
          (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hα_nn, hα_pi rfl⟩) _)
      rw [manifoldIntegralVec_coneLeafEmbed_image_of_eq_smul (k + 1) (k + 1) t hvec,
        manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul (k + 1) (k + 1) t hM hvec]
    · have hvec := manifoldIntegralVec_closedBall_hyperbolic (Nat.succ_pos k)
        (ModelSpace.basePoint .hyperbolic (k + 1)) hα_nn
      change manifoldIntegralVec .hyperbolic (k + 1) _ 1 = _ at hvec
      have hM : 0 ≤ unitBallVolConst (k + 1) *
          Real.sinh (coneSliceRadius .hyperbolic r h t) ^ (k + 1) :=
        mul_nonneg (unitBallVolConst_pos (k + 1)).le
          (pow_nonneg (Real.sinh_nonneg_iff.mpr hα_nn) _)
      rw [manifoldIntegralVec_coneLeafEmbed_image_of_eq_smul (k + 1) (k + 1) t hvec,
        manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul (k + 1) (k + 1) t hM hvec]

theorem solid_ballConeEuclideanPappusSolid {k : ℕ} {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    (ballConeEuclideanPappusSolid (k := k) hr hh).solid = rightBallCone .euclidean (k + 1) r h := by
  rw [EuclideanPappusSolid.solid_def]
  simp_rw [EuclideanPappusSolid.leafParam_def]
  change (⋃ t ∈ Icc 0 h, eucLeafParam (coneAxisCurve .euclidean (k + 1) t)
      (coneAxisFrame .euclidean (k + 1) t) ''
      {x : Fin (k + 1) → ℝ | ∑ i, x i ^ 2 ≤ coneSliceRadius .euclidean r h t ^ 2}) =
    rightBallCone .euclidean (k + 1) r h
  exact Set.iUnion₂_congr fun t ht ↦ by
    rw [eucBallCone_leaf_eq k hr.le hh ht, coneLeafEmbed_closedBall]

theorem solid_ballConeNonEuclideanPappusSolid {G : GeometryKind} (hG : G ≠ .euclidean) {k : ℕ}
    {r h : ℝ} (hr : 0 < r) (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_lt : G = .spherical → h < Real.pi / 2) :
    (ballConeNonEuclideanPappusSolid hG (k := k) hr hr_lt hh hh_lt).solid =
      rightBallCone G (k + 1) r h := by
  rw [NonEuclideanPappusSolid.solid_def]
  simp_rw [NonEuclideanPappusSolid.leafParam_def]
  change (⋃ t ∈ Icc 0 h, pappusLeafParam hG (coneAxisFrame G (k + 1) t) ''
      coneBallDomain k (coneSliceRadius G r h t)) = rightBallCone G (k + 1) r h
  exact Set.iUnion₂_congr fun t ht ↦ by
    rw [nonEucBallCone_leaf_eq hG k hr.le hr_lt hh hh_lt ht, coneLeafEmbed_closedBall]

/-- Unified three-geometry `PappusSolid G (k + 1)` realization of `rightBallCone G (k + 1) r h`.
-/
def ballConePappusSolid (G : GeometryKind) {k : ℕ} {r h : ℝ} (hr : 0 < r)
    (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_lt : G = .spherical → h < Real.pi / 2) : PappusSolid G (k + 1) :=
  match G with
  | .euclidean => .euclidean (ballConeEuclideanPappusSolid hr hh)
  | .spherical => .nonEuclidean (ballConeNonEuclideanPappusSolid (by decide) hr hr_lt hh hh_lt)
  | .hyperbolic => .nonEuclidean (ballConeNonEuclideanPappusSolid (by decide) hr hr_lt hh hh_lt)

/-! ### 3. Right-Triangle Slice Laws on `rightBallCone` -/

private lemma pappusLeafParam_cons_mem_rightBallCone {G : GeometryKind} (hG : G ≠ .euclidean)
    {k : ℕ} {r h t α : ℝ} (ht0 : 0 ≤ t) (hth : t ≤ h)
    (hα_nn : 0 ≤ α) (hα_le : α ≤ coneSliceRadius G r h t)
    (hα_pi : G = .spherical → α ≤ Real.pi) (ψ : Fin k → ℝ) :
    pappusLeafParam hG (coneAxisFrame G (k + 1) t) (Fin.cons α ψ) ∈
      rightBallCone G (k + 1) r h := by
  rw [← coneLeafEmbed_stdParamModel_ne_euclidean hG]
  refine Set.mem_biUnion ⟨ht0, hth⟩ ?_
  rw [← coneLeafEmbed_closedBall]
  refine Set.mem_image_of_mem _ (Metric.mem_closedBall.mpr ?_)
  have hdom : (G = .spherical ∧ (Fin.cons α ψ : Fin (k + 1) → ℝ) 0 ∈ Icc 0 Real.pi) ∨
      (G = .hyperbolic ∧ 0 ≤ (Fin.cons α ψ : Fin (k + 1) → ℝ) 0) := by
    cases G
    · exact False.elim (hG rfl)
    · exact Or.inl ⟨rfl, hα_nn, hα_pi rfl⟩
    · exact Or.inr ⟨rfl, hα_nn⟩
  rw [dist_stdParamModel_basePoint_of_ne_euclidean hG hdom, Fin.cons_zero]
  exact hα_le

/-- Geodesic right-triangle slice laws for a spherical right ball cone. -/
theorem rightBallCone_triangle_laws_spherical {k : ℕ} {r h t : ℝ} (hr0 : 0 < r)
    (hr_lt : r < Real.pi / 2) (hh0 : 0 < h) (hh_lt : h < Real.pi / 2) (ht0 : 0 < t) (hth : t ≤ h)
    (ψ : Fin k → ℝ) :
    let A := coneAxisCurve .spherical (k + 1) 0
    let C := coneAxisCurve .spherical (k + 1) t
    let B := pappusLeafParam (G := .spherical) (by decide)
      (coneAxisFrame .spherical (k + 1) t) (Fin.cons (coneSliceRadius .spherical r h t) ψ)
    let C_h := coneAxisCurve .spherical (k + 1) h
    let B_h := pappusLeafParam (G := .spherical) (by decide)
      (coneAxisFrame .spherical (k + 1) h) (Fin.cons r ψ)
    let α := coneSliceRadius .spherical r h t
    let φ := coneApexAngle .spherical r h
    B ∈ rightBallCone .spherical (k + 1) r h ∧ B_h ∈ rightBallCone .spherical (k + 1) r h ∧
    IsRightAngleAt A C B ∧ IsRightAngleAt A C_h B_h ∧ dist B C = α ∧ dist A C = t ∧
    dist B_h C_h = r ∧ dist A C_h = h ∧ (0 < φ ∧ φ < Real.pi / 2) ∧ geodesicAngle B A C = φ ∧
    geodesicAngle B_h A C_h = φ ∧ (Real.tan φ)⁻¹ = (Real.tan r)⁻¹ * Real.sin h ∧
    (Real.tan φ)⁻¹ = (Real.tan α)⁻¹ * Real.sin t := by
  have hpi := Real.pi_pos
  have hα_nn := coneSliceRadius_nonneg (G := .spherical) hr0.le (fun _ ↦ hr_lt) hh0
    (fun _ ↦ by linarith) ht0.le hth
  have hα_pi : coneSliceRadius .spherical r h t ≤ Real.pi :=
    (coneSliceRadius_le hr0.le (fun _ ↦ hr_lt) hh0 (fun _ ↦ hh_lt.le) ht0.le hth).trans
      (by linarith)
  have hr_self : r ≤ coneSliceRadius .spherical r h h :=
    (coneSliceRadius_self (G := .spherical) (fun _ ↦ ⟨by linarith, hr_lt⟩)
      (fun _ ↦ ⟨hh0, by linarith⟩) hh0.ne').ge
  have hB := pappusLeafParam_cons_mem_rightBallCone (G := .spherical) (by decide)
    ht0.le hth hα_nn le_rfl (fun _ ↦ hα_pi) ψ
  have hBh := pappusLeafParam_cons_mem_rightBallCone (G := .spherical) (by decide)
    hh0.le le_rfl hr0.le hr_self (fun _ ↦ by linarith) ψ
  exact ⟨hB, hBh, right_cone_triangle_laws_spherical hr0 hr_lt hh0 hh_lt ht0 hth ψ⟩

/-- Geodesic right-triangle slice laws for a hyperbolic right ball cone. -/
theorem rightBallCone_triangle_laws_hyperbolic {k : ℕ} {r h t : ℝ} (hr0 : 0 < r) (hh0 : 0 < h)
    (ht0 : 0 < t) (hth : t ≤ h) (ψ : Fin k → ℝ) :
    let A := coneAxisCurve .hyperbolic (k + 1) 0
    let C := coneAxisCurve .hyperbolic (k + 1) t
    let B := pappusLeafParam (G := .hyperbolic) (by decide)
      (coneAxisFrame .hyperbolic (k + 1) t) (Fin.cons (coneSliceRadius .hyperbolic r h t) ψ)
    let C_h := coneAxisCurve .hyperbolic (k + 1) h
    let B_h := pappusLeafParam (G := .hyperbolic) (by decide)
      (coneAxisFrame .hyperbolic (k + 1) h) (Fin.cons r ψ)
    let α := coneSliceRadius .hyperbolic r h t
    let φ := coneApexAngle .hyperbolic r h
    B ∈ rightBallCone .hyperbolic (k + 1) r h ∧ B_h ∈ rightBallCone .hyperbolic (k + 1) r h ∧
    IsRightAngleAt A C B ∧ IsRightAngleAt A C_h B_h ∧ dist B C = α ∧ dist A C = t ∧
    dist B_h C_h = r ∧ dist A C_h = h ∧ (0 < φ ∧ φ < Real.pi / 2) ∧ geodesicAngle B A C = φ ∧
    geodesicAngle B_h A C_h = φ ∧ (Real.tan φ)⁻¹ = (Real.tanh r)⁻¹ * Real.sinh h ∧
    (Real.tan φ)⁻¹ = (Real.tanh α)⁻¹ * Real.sinh t := by
  have hα_nn := coneSliceRadius_nonneg (G := .hyperbolic) hr0.le (fun hc ↦ by cases hc) hh0
    (fun hc ↦ by cases hc) ht0.le hth
  have hr_self : r ≤ coneSliceRadius .hyperbolic r h h :=
    (coneSliceRadius_self (G := .hyperbolic) (fun hc ↦ by cases hc) (fun hc ↦ by cases hc)
      hh0.ne').ge
  have hB := pappusLeafParam_cons_mem_rightBallCone (G := .hyperbolic) (by decide)
    ht0.le hth hα_nn le_rfl (fun hc ↦ by cases hc) ψ
  have hBh := pappusLeafParam_cons_mem_rightBallCone (G := .hyperbolic) (by decide)
    hh0.le le_rfl hr0.le hr_self (fun hc ↦ by cases hc) ψ
  exact ⟨hB, hBh, right_cone_triangle_laws_hyperbolic hr0 hh0 ht0 hth ψ⟩

/-! ### 4. General `(n)`-Dimensional Cone Volumes (Subsection 5.4.3) -/

/-- Volume of a Euclidean `(k + 2)`-dimensional right ball cone of radius `r > 0` and height
`h > 0`. -/
theorem manifoldTotalMass_rightBallCone_euclidean (k : ℕ) {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    manifoldTotalMass .euclidean (k + 2) (rightBallCone .euclidean (k + 1) r h) 1 =
      unitBallVolConst (k + 1) * r ^ (k + 1) * h / ((k : ℝ) + 2) := by
  let P := ballConeEuclideanPappusSolid (k := k) hr hh
  have htot := P.totalMass_solid_eq_intervalIntegral
  have ha0 : P.a = 0 := rfl
  have hb0 : P.b = h := rfl
  have hρ0 : P.ρ = 1 := rfl
  rw [solid_ballConeEuclideanPappusSolid hr hh, ha0, hb0] at htot
  have htot_lhs : manifoldTotalMass .euclidean (k + 2) (rightBallCone .euclidean (k + 1) r h) 1 =
      manifoldTotalMass .euclidean (k + 2) (rightBallCone .euclidean (k + 1) r h) P.ρ := by
    rw [hρ0]
  rw [htot_lhs, htot]
  have hcongr : ∀ t ∈ Set.uIcc 0 h,
      manifoldCenteredMass .euclidean (k + 1) (P.leaf t) P.ρ (P.rho_nonneg_leaf t) *
        P.cosSlant t =
      unitBallVolConst (k + 1) * (r / h) ^ (k + 1) * t ^ (k + 1) := by
    intro t ht
    rw [Set.uIcc_of_le hh.le] at ht
    have hleaf : P.leaf t = coneLeafEmbed .euclidean (k + 1) t ''
        Metric.closedBall (ModelSpace.basePoint .euclidean (k + 1)) (r / h * t) := by
      rw [EuclideanPappusSolid.leaf_of_mem_Icc _ (by rwa [ha0, hb0])]
      simp_rw [EuclideanPappusSolid.leafParam_def]
      dsimp only [P, ballConeEuclideanPappusSolid]
      simpa [coneSliceRadius_euclidean] using eucBallCone_leaf_eq k hr.le hh ht
    have hα_nn : 0 ≤ r / h * t := mul_nonneg (div_pos hr hh).le ht.1
    have hvec := manifoldIntegralVec_closedBall_euclidean
      (ModelSpace.basePoint .euclidean (k + 1)) hα_nn
    change manifoldIntegralVec .euclidean (k + 1) _ 1 = _ at hvec
    have hcos : P.cosSlant t = 1 := by
      rw [EuclideanPappusSolid.cosSlant_def, EuclideanPappusSolid.tVec_def,
        EuclideanPappusSolid.nVec_def]
      change ⟪coneAxisNormal .euclidean (k + 1) t,
        colVec (coneAxisFrame .euclidean (k + 1) t) 0⟫ = 1
      rw [colVec_coneAxisFrame_zero, ← ambientBilin_euclidean, ambientBilin_coneAxisNormal_self]
    have hcen' : manifoldCenteredMass .euclidean (k + 1) (P.leaf t) 1 (fun _ _ ↦ zero_le_one) =
        unitBallVolConst (k + 1) * (r / h * t) ^ (k + 1) := by
      rw [hleaf]
      exact manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul (k + 1) (k + 1) t
        (mul_nonneg (unitBallVolConst_pos (k + 1)).le (pow_nonneg hα_nn _)) hvec
    have hcen : manifoldCenteredMass .euclidean (k + 1) (P.leaf t) P.ρ (P.rho_nonneg_leaf t) =
        unitBallVolConst (k + 1) * (r / h * t) ^ (k + 1) := by
      rw [← hcen', manifoldCenteredMass_def, manifoldCenteredMass_def]
      congr 2
    rw [hcen, hcos, mul_one, mul_pow, mul_assoc]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_pow, zero_pow (Nat.succ_ne_zero (k + 1)), sub_zero]
  push_cast
  have hne : ((k : ℝ) + 1 + 1) ≠ 0 := by positivity
  have hhk : h ^ (k + 1) ≠ 0 := pow_ne_zero _ hh.ne'
  rw [div_pow, pow_succ h (k + 1)]
  field_simp [hh.ne', hhk, hne]
  ring

/-- Volume of a Euclidean `n`-dimensional right cone (`2 ≤ n`) over `B^{n-1}(r)` of height `h`:
$\frac{1}{n} \frac{\pi^{(n-1)/2}}{\Gamma((n+1)/2)} r^{n-1} h$. -/
theorem manifoldTotalMass_rightBallCone_euclidean_of_two_le {n : ℕ} (hn : 2 ≤ n) {r h : ℝ}
    (hr : 0 < r) (hh : 0 < h) :
    manifoldTotalMass .euclidean n (rightBallCone .euclidean (n - 1) r h) 1 =
      (Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) * r ^ (n - 1) * h / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 from rfl, manifoldTotalMass_rightBallCone_euclidean k hr hh,
    unitBallVolConst_def]
  push_cast
  have hexp : (((k : ℝ) + 2 - 1) / 2) = ((k : ℝ) + 1) / 2 := by ring
  have hgam : ((k : ℝ) + 1) / 2 + 1 = ((k : ℝ) + 2 + 1) / 2 := by ring
  rw [hexp, hgam]

private lemma nonEuc_ballCone_smooth_integral {G : GeometryKind} (hG : G ≠ .euclidean) (k : ℕ)
    {r h : ℝ} (hr : 0 < r) (hr_lt : G = .spherical → r < Real.pi / 2) (hh : 0 < h)
    (hh_lt : G = .spherical → h < Real.pi / 2) :
    manifoldTotalMass G (k + 2) (rightBallCone G (k + 1) r h) 1 =
      unitBallVolConst (k + 1) *
        ∫ t in (0 : ℝ)..h, sinX G (coneSliceRadius G r h t) ^ (k + 1) := by
  let P := ballConeNonEuclideanPappusSolid hG (k := k) hr hr_lt hh hh_lt
  have htot := P.totalMass_solid_eq_intervalIntegral
  have ha0 : P.a = 0 := rfl
  have hb0 : P.b = h := rfl
  have hρ0 : P.ρ = 1 := rfl
  rw [solid_ballConeNonEuclideanPappusSolid hG hr hr_lt hh hh_lt, ha0, hb0] at htot
  have htot_lhs : manifoldTotalMass G (k + 2) (rightBallCone G (k + 1) r h) 1 =
      manifoldTotalMass G (k + 2) (rightBallCone G (k + 1) r h) P.ρ := by
    rw [hρ0]
  rw [htot_lhs, htot, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hh.le] at ht
  have hpi := Real.pi_pos
  have hα_nn := coneSliceRadius_nonneg hr.le hr_lt hh (fun h0 ↦ by linarith [hh_lt h0])
    ht.1 ht.2
  have hα_pi : G = .spherical → coneSliceRadius G r h t ≤ Real.pi := fun hGs ↦
    (coneSliceRadius_le hr.le hr_lt hh (fun h0 ↦ (hh_lt h0).le) ht.1 ht.2).trans
      (by linarith [hr_lt hGs])
  have hleaf : P.leaf t = coneLeafEmbed G (k + 1) t ''
      Metric.closedBall (ModelSpace.basePoint G (k + 1)) (coneSliceRadius G r h t) := by
    rw [NonEuclideanPappusSolid.leaf_of_mem_Icc _ (by rwa [ha0, hb0])]
    simp_rw [NonEuclideanPappusSolid.leafParam_def]
    exact nonEucBallCone_leaf_eq hG k hr.le hr_lt hh hh_lt ht
  have hcos : P.cosSlant t = 1 := by
    rw [NonEuclideanPappusSolid.cosSlant_def, NonEuclideanPappusSolid.tVec_def,
      NonEuclideanPappusSolid.pVec_def]
    change ambientBilin G (k + 2) (colVec (coneAxisFrameDeriv G (k + 1) t) (Fin.last (k + 2)))
      (colVec (coneAxisFrame G (k + 1) t) 0) = 1
    exact cosSlant_coneAxisFrame_eq_one hG (k + 1) t
  have hcen' : manifoldCenteredMass G (k + 1) (P.leaf t) 1 (fun _ _ ↦ zero_le_one) =
      unitBallVolConst (k + 1) * sinX G (coneSliceRadius G r h t) ^ (k + 1) := by
    cases G
    · exact False.elim (hG rfl)
    · rw [hleaf, sinX_spherical]
      have hvec := manifoldIntegralVec_closedBall_spherical (Nat.succ_pos k)
        (ModelSpace.basePoint .spherical (k + 1)) hα_nn (hα_pi rfl)
      change manifoldIntegralVec .spherical (k + 1) _ 1 = _ at hvec
      exact manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul (k + 1) (k + 1) t
        (mul_nonneg (unitBallVolConst_pos (k + 1)).le
          (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hα_nn, hα_pi rfl⟩) _)) hvec
    · rw [hleaf, sinX_hyperbolic]
      have hvec := manifoldIntegralVec_closedBall_hyperbolic (Nat.succ_pos k)
        (ModelSpace.basePoint .hyperbolic (k + 1)) hα_nn
      change manifoldIntegralVec .hyperbolic (k + 1) _ 1 = _ at hvec
      exact manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul (k + 1) (k + 1) t
        (mul_nonneg (unitBallVolConst_pos (k + 1)).le
          (pow_nonneg (Real.sinh_nonneg_iff.mpr hα_nn) _)) hvec
  have hcen : manifoldCenteredMass G (k + 1) (P.leaf t) P.ρ (P.rho_nonneg_leaf t) =
      unitBallVolConst (k + 1) * sinX G (coneSliceRadius G r h t) ^ (k + 1) := by
    rw [← hcen', manifoldCenteredMass_def, manifoldCenteredMass_def]
    congr 2
  rw [hcen, hcos, mul_one]

/-- Spherical right ball cone volume (smooth `sin^{k+1} α(t)` form). -/
theorem manifoldTotalMass_rightBallCone_spherical_smooth (k : ℕ) {r h : ℝ} (hr : 0 < r)
    (hr_lt : r < Real.pi / 2) (hh : 0 < h) (hh_lt : h < Real.pi / 2) :
    manifoldTotalMass .spherical (k + 2) (rightBallCone .spherical (k + 1) r h) 1 =
      unitBallVolConst (k + 1) *
        ∫ t in (0 : ℝ)..h, Real.sin (coneSliceRadius .spherical r h t) ^ (k + 1) := by
  simpa only [sinX_spherical] using
    nonEuc_ballCone_smooth_integral (G := .spherical) (by decide) k hr (fun _ ↦ hr_lt) hh
      (fun _ ↦ hh_lt)

/-- Spherical right ball cone volume (`\label{general cone}`, `(k + 2)`-dim `csc` form). -/
theorem manifoldTotalMass_rightBallCone_spherical_csc (k : ℕ) {r h : ℝ} (hr : 0 < r)
    (hr_lt : r < Real.pi / 2) (hh : 0 < h) (hh_lt : h < Real.pi / 2) :
    let a := (Real.tan r)⁻¹ * Real.sin h
    manifoldTotalMass .spherical (k + 2) (rightBallCone .spherical (k + 1) r h) 1 =
      unitBallVolConst (k + 1) *
        ∫ t in (0 : ℝ)..h, ((a ^ 2 * (Real.sin t)⁻¹ ^ 2 + 1) ^ (((k : ℝ) + 1) / 2))⁻¹ := by
  dsimp only
  set a := (Real.tan r)⁻¹ * Real.sin h
  rw [manifoldTotalMass_rightBallCone_spherical_smooth k hr hr_lt hh hh_lt]
  congr 1
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ h := ae_iff.mpr (by simp)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with t hth ht
  rw [Set.uIoc_of_le hh.le] at ht
  have ht_oo : t ∈ Ioo 0 h := ⟨ht.1, lt_of_le_of_ne ht.2 hth⟩
  have hpi := Real.pi_pos
  have hα_nn := coneSliceRadius_nonneg (G := .spherical) hr.le (fun _ ↦ hr_lt) hh
    (fun _ ↦ by linarith) ht_oo.1.le ht_oo.2.le
  have hα_lt := (coneSliceRadius_le (G := .spherical) hr.le (fun _ ↦ hr_lt) hh
    (fun _ ↦ hh_lt.le) ht_oo.1.le ht_oo.2.le).trans_lt hr_lt
  have hsin_nn : 0 ≤ Real.sin (coneSliceRadius .spherical r h t) :=
    Real.sin_nonneg_of_mem_Icc ⟨hα_nn, by linarith⟩
  have hd_pos : 0 < a ^ 2 * (Real.sin t)⁻¹ ^ 2 + 1 := by positivity
  have hsq : (a ^ 2 * (Real.sin t)⁻¹ ^ 2 + 1)⁻¹ =
      Real.sin (coneSliceRadius .spherical r h t) ^ 2 := by
    rw [add_comm, ← sin_sq_div_sin_sq_add_sq_eq_inv (by linarith) ht_oo,
      ← sin_sq_coneSliceRadius_spherical hr hr_lt hh (by linarith)]
  rw [← Real.inv_rpow hd_pos.le, hsq, ← Real.rpow_two (Real.sin _),
    ← Real.rpow_mul hsin_nn, show (2 : ℝ) * (((k : ℝ) + 1) / 2) = ((k + 1 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast]

/-- **General spherical right ball cone volume (`\label{general cone}`, `2 ≤ n`)**:
$\frac{\pi^{(n-1)/2}}{\Gamma((n+1)/2)} \int_0^h \frac{\mathrm{d}t}{(a^2 \csc^2 t + 1)^{(n-1)/2}}$
with $a = \cot r \sin h$. -/
theorem manifoldTotalMass_rightBallCone_spherical {n : ℕ} (hn : 2 ≤ n) {r h : ℝ} (hr : 0 < r)
    (hr_lt : r < Real.pi / 2) (hh : 0 < h) (hh_lt : h < Real.pi / 2) :
    let a := (Real.tan r)⁻¹ * Real.sin h
    manifoldTotalMass .spherical n (rightBallCone .spherical (n - 1) r h) 1 =
      (Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) *
        ∫ t in (0 : ℝ)..h, ((a ^ 2 * (Real.sin t)⁻¹ ^ 2 + 1) ^ (((n : ℝ) - 1) / 2))⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 from rfl, manifoldTotalMass_rightBallCone_spherical_csc k hr hr_lt hh
    hh_lt, unitBallVolConst_def]
  push_cast
  have hexp : (((k : ℝ) + 2 - 1) / 2) = ((k : ℝ) + 1) / 2 := by ring
  have hgam : ((k : ℝ) + 1) / 2 + 1 = ((k : ℝ) + 2 + 1) / 2 := by ring
  simp_rw [hexp, hgam]

/-- Hyperbolic right ball cone volume (smooth `sinh^{k+1} α(t)` form). -/
theorem manifoldTotalMass_rightBallCone_hyperbolic_smooth (k : ℕ) {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) :
    manifoldTotalMass .hyperbolic (k + 2) (rightBallCone .hyperbolic (k + 1) r h) 1 =
      unitBallVolConst (k + 1) *
        ∫ t in (0 : ℝ)..h, Real.sinh (coneSliceRadius .hyperbolic r h t) ^ (k + 1) := by
  simpa only [sinX_hyperbolic] using
    nonEuc_ballCone_smooth_integral (G := .hyperbolic) (by decide) k hr (fun hc ↦ by cases hc) hh
      (fun hc ↦ by cases hc)

/-- Hyperbolic right ball cone volume (`(k + 2)`-dim `csch` form). -/
theorem manifoldTotalMass_rightBallCone_hyperbolic_csch (k : ℕ) {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) :
    let a := (Real.tanh r)⁻¹ * Real.sinh h
    manifoldTotalMass .hyperbolic (k + 2) (rightBallCone .hyperbolic (k + 1) r h) 1 =
      unitBallVolConst (k + 1) *
        ∫ t in (0 : ℝ)..h, ((a ^ 2 * (Real.sinh t)⁻¹ ^ 2 - 1) ^ (((k : ℝ) + 1) / 2))⁻¹ := by
  dsimp only
  set a := (Real.tanh r)⁻¹ * Real.sinh h
  rw [manifoldTotalMass_rightBallCone_hyperbolic_smooth k hr hh]
  congr 1
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ h := ae_iff.mpr (by simp)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne] with t hth ht
  rw [Set.uIoc_of_le hh.le] at ht
  have ht_oo : t ∈ Ioo 0 h := ⟨ht.1, lt_of_le_of_ne ht.2 hth⟩
  have hα_nn := coneSliceRadius_nonneg (G := .hyperbolic) hr.le (fun hc ↦ by cases hc) hh
    (fun hc ↦ by cases hc) ht_oo.1.le ht_oo.2.le
  have hsin_nn : 0 ≤ Real.sinh (coneSliceRadius .hyperbolic r h t) :=
    Real.sinh_nonneg_iff.mpr hα_nn
  have htanhr_pos : 0 < Real.tanh r := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr hr) (Real.cosh_pos r)
  have hinv_gt : 1 < (Real.tanh r)⁻¹ := (one_lt_inv₀ htanhr_pos).mpr (Real.tanh_lt_one r)
  have ha_gt : Real.sinh h < a := by
    dsimp only [a]; nlinarith [Real.sinh_pos_iff.mpr hh]
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_oo.1
  have hsh_lt : Real.sinh t < a := lt_trans (Real.sinh_lt_sinh.mpr ht_oo.2) ha_gt
  have hd_pos : 0 < a ^ 2 * (Real.sinh t)⁻¹ ^ 2 - 1 := by
    have h1 : 1 < a ^ 2 * (Real.sinh t)⁻¹ ^ 2 := by
      have hsq : Real.sinh t ^ 2 < a ^ 2 := by nlinarith
      rw [inv_pow, ← div_eq_mul_inv]
      exact (one_lt_div (sq_pos_of_pos hsh_pos)).mpr hsq
    linarith
  have hsq : (a ^ 2 * (Real.sinh t)⁻¹ ^ 2 - 1)⁻¹ =
      Real.sinh (coneSliceRadius .hyperbolic r h t) ^ 2 := by
    rw [← sinh_sq_div_sq_sub_sinh_sq_eq_inv ha_gt ht_oo,
      ← sinh_sq_coneSliceRadius_hyperbolic hr hh ht_oo.1.le ht_oo.2.le]
  rw [← Real.inv_rpow hd_pos.le, hsq, ← Real.rpow_two (Real.sinh _),
    ← Real.rpow_mul hsin_nn, show (2 : ℝ) * (((k : ℝ) + 1) / 2) = ((k + 1 : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_natCast]

/-- **General hyperbolic right ball cone volume (`2 ≤ n`, Subsection 5.4.3)**:
$\frac{\pi^{(n-1)/2}}{\Gamma((n+1)/2)} \int_0^h
\frac{\mathrm{d}t}{(a^2\,\mathrm{csch}^2 t - 1)^{(n-1)/2}}$ with $a = \coth r \sinh h$. -/
theorem manifoldTotalMass_rightBallCone_hyperbolic {n : ℕ} (hn : 2 ≤ n) {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) :
    let a := (Real.tanh r)⁻¹ * Real.sinh h
    manifoldTotalMass .hyperbolic n (rightBallCone .hyperbolic (n - 1) r h) 1 =
      (Real.pi ^ (((n : ℝ) - 1) / 2) / Real.Gamma (((n : ℝ) + 1) / 2)) *
        ∫ t in (0 : ℝ)..h, ((a ^ 2 * (Real.sinh t)⁻¹ ^ 2 - 1) ^ (((n : ℝ) - 1) / 2))⁻¹ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show k + 2 - 1 = k + 1 from rfl, manifoldTotalMass_rightBallCone_hyperbolic_csch k hr hh,
    unitBallVolConst_def]
  push_cast
  have hexp : (((k : ℝ) + 2 - 1) / 2) = ((k : ℝ) + 1) / 2 := by ring
  have hgam : ((k : ℝ) + 1) / 2 + 1 = ((k : ℝ) + 2 + 1) / 2 := by ring
  simp_rw [hexp, hgam]

/-! ### 5. 3D Right Circular Cone Volumes (Subsection 5.4.2) -/

/-- Classical volume of a Euclidean 3D right circular cone: $\frac{1}{3} \pi r^2 h$. -/
theorem manifoldTotalMass_rightCircularCone_euclidean {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    manifoldTotalMass .euclidean 3 (rightBallCone .euclidean 2 r h) 1 =
      Real.pi * r ^ 2 * h / 3 := by
  have h1 := manifoldTotalMass_rightBallCone_euclidean 1 hr hh
  rw [unitBallVolConst_two] at h1
  norm_num at h1
  exact h1

/-- Spherical 3D right circular cone volume (`csc` integral form):
$\pi \int_0^h (1 + a^2 \csc^2 t)^{-1}\,\mathrm{d}t$ with $a = \cot r \sin h$. -/
theorem manifoldTotalMass_rightCircularCone_spherical_integral {r h : ℝ} (hr : 0 < r)
    (hr_lt : r < Real.pi / 2) (hh : 0 < h) (hh_lt : h < Real.pi / 2) :
    let a := (Real.tan r)⁻¹ * Real.sin h
    manifoldTotalMass .spherical 3 (rightBallCone .spherical 2 r h) 1 =
      Real.pi * ∫ t in (0 : ℝ)..h, (1 + a ^ 2 * (Real.sin t)⁻¹ ^ 2)⁻¹ := by
  dsimp only
  simpa [unitBallVolConst_two, add_comm] using
    manifoldTotalMass_rightBallCone_spherical_csc 1 hr hr_lt hh hh_lt

/-- **Spherical 3D right circular cone volume (`\label{cone}`, Subsection 5.4.2)**:
$\pi \bigl(h - \frac{\sin h}{\sqrt{\tan^2 r + \sin^2 h}}
\arctan(\frac{\sqrt{\tan^2 r + \sin^2 h}}{\cos h})\bigr)$. -/
theorem manifoldTotalMass_rightCircularCone_spherical {r h : ℝ} (hr : 0 < r)
    (hr_lt : r < Real.pi / 2) (hh : 0 < h) (hh_lt : h < Real.pi / 2) :
    manifoldTotalMass .spherical 3 (rightBallCone .spherical 2 r h) 1 =
      Real.pi * (h - Real.sin h / Real.sqrt (Real.tan r ^ 2 + Real.sin h ^ 2) *
        Real.arctan (Real.sqrt (Real.tan r ^ 2 + Real.sin h ^ 2) / Real.cos h)) := by
  have hpi := Real.pi_pos
  rw [manifoldTotalMass_rightBallCone_spherical_smooth 1 hr hr_lt hh hh_lt, unitBallVolConst_two]
  have hcongr : ∀ t ∈ Set.uIcc 0 h,
      Real.sin (coneSliceRadius .spherical r h t) ^ 2 =
        Real.sin t ^ 2 / (Real.sin t ^ 2 + ((Real.tan r)⁻¹ * Real.sin h) ^ 2) := fun t _ ↦
    sin_sq_coneSliceRadius_spherical hr hr_lt hh (by linarith)
  rw [intervalIntegral.integral_congr hcongr]
  exact integral_spherical_right_cone hr hr_lt hh hh_lt

/-- Hyperbolic 3D right circular cone volume (`csch` integral form):
$\pi \int_0^h (a^2\,\mathrm{csch}^2 t - 1)^{-1}\,\mathrm{d}t$ with $a = \coth r \sinh h$. -/
theorem manifoldTotalMass_rightCircularCone_hyperbolic_integral {r h : ℝ} (hr : 0 < r)
    (hh : 0 < h) :
    let a := (Real.tanh r)⁻¹ * Real.sinh h
    manifoldTotalMass .hyperbolic 3 (rightBallCone .hyperbolic 2 r h) 1 =
      Real.pi * ∫ t in (0 : ℝ)..h, (a ^ 2 * (Real.sinh t)⁻¹ ^ 2 - 1)⁻¹ := by
  dsimp only
  simpa [unitBallVolConst_two] using manifoldTotalMass_rightBallCone_hyperbolic_csch 1 hr hh

/-- **Hyperbolic 3D right circular cone volume (Subsection 5.4.2)**:
$\pi \bigl(-h + \frac{\sinh h}{\sqrt{\tanh^2 r + \sinh^2 h}}
\mathrm{artanh}(\frac{\sqrt{\tanh^2 r + \sinh^2 h}}{\cosh h})\bigr)$. -/
theorem manifoldTotalMass_rightCircularCone_hyperbolic {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    manifoldTotalMass .hyperbolic 3 (rightBallCone .hyperbolic 2 r h) 1 =
      Real.pi * (-h + Real.sinh h / Real.sqrt (Real.tanh r ^ 2 + Real.sinh h ^ 2) *
        Real.artanh (Real.sqrt (Real.tanh r ^ 2 + Real.sinh h ^ 2) / Real.cosh h)) := by
  rw [manifoldTotalMass_rightBallCone_hyperbolic_smooth 1 hr hh, unitBallVolConst_two]
  have hcongr : ∀ t ∈ Set.uIcc 0 h,
      Real.sinh (coneSliceRadius .hyperbolic r h t) ^ 2 =
        Real.sinh t ^ 2 / (((Real.tanh r)⁻¹ * Real.sinh h) ^ 2 - Real.sinh t ^ 2) := by
    intro t ht
    rw [Set.uIcc_of_le hh.le] at ht
    exact sinh_sq_coneSliceRadius_hyperbolic hr hh ht.1 ht.2
  rw [intervalIntegral.integral_congr hcongr]
  exact integral_hyperbolic_right_cone hr hh

end Papers.arxiv_2412_03080
