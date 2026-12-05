module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2402_16589.GradedMeshes

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Aspect Ratios, Grading Parameters, and Hierarchical Meshes on Circular Sectors

Formalization of anisotropic parametric and physical element aspect ratios (Section 4.4.2),
optimal, concrete, and mode-adapted grading parameter rules (Section 4.4.3), and hierarchical
graded meshes with dyadic ringwise angular subdivision and constant conical-point adjacency
(Section 5.4, Figures 7 and 8) of Thomas Apel and Philipp Zilk (`arXiv:2402.16589`).

## Main declarations

* Anisotropic aspect ratios: `paramInnerAspectRatio`, `paramInnerAspectRatio_diag`,
  `tendsto_paramInnerAspectRatio_diag`, `paramInnerAspectRatio_one_bounds`,
  `physInnerAspectRatio`, `physInnerAspectRatio_eq_inv`, `tendsto_physInnerAspectRatio_diag`.
* Grading parameters: `IsOptimalGradingParam`, `concreteGradingParam`,
  `isOptimalGradingParam_concreteGradingParam`, `modeGradingParam`, `modeGradingParam_properties`,
  `slitDisk_gradingParam_examples`.
* Hierarchical graded meshes: `hierAngularSubdiv`, `hierAngularSubdiv_zero`,
  `hierAngularSubdiv_fig7`, `hierParamMesh`, `hierPhysMesh`, `pairwise_disjoint_hierMeshes`,
  `card_hierPhysMesh_origin_closure`, `card_gradedPhysMesh_origin_closure`,
  `hierInnerAngularStep`, `hierPhysInnerAspectRatio`, `hierPhysInnerAspectRatio_eq_one`.
* Innermost physical geometry, closure cover, and cell-count reduction:
  `dist_zero_polarPoint_of_nonneg`, `dist_polarPoint_add_pi_div_two`,
  `hierPhysMesh_inner_eq_polarSector`, `hierPhysMesh_inner_edge_lengths`,
  `hierPhysMesh_inner_radial_div_arc_eq`, `hierPhysMesh_inner_radial_div_chord_eq`,
  `sum_gradedPhysCell_inner_angularWidth`, `exists_gradedPhysCell_inner_radial_div_arc_ge`,
  `iUnion_closure_hierParamMesh`, `continuousOn_diskParam`, `diskParam_image_unitSquare`,
  `iUnion_closure_hierPhysMesh`, `hierMeshCard`, `hierMeshCard_eq_sigma_card`,
  `hierMeshCard_le`, `hierMeshCard_lt`.

## Source correspondence

`2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):
* Sections 4.4.2–4.4.3 (`\label{eq: aspect ratio parametric domain}`,
  `\label{eq: aspect ratio physical domain}`, `\label{eq: grading parameter simplified}`,
  `\label{eq: grading parameter concrete}`,
  `\label{eq: choice of grading parameter for known eigenfunction}`, lines 1350–1393).
* Section 5.4 (`\label{subsec: hierarchical refinement}`, `\label{fig: Graded hierarchical mesh}`,
  Figures 7–8, lines 1513–1805).

## Formalization notes

None.
-/

public section

open Filter Function Set Topology

namespace Papers.arxiv_2402_16589

/-! ### 1. Anisotropic Element Aspect Ratios -/

/-- Aspect ratio `h₂ / h₁^{1/μ}` of innermost graded parametric elements (eq. (4.11)). -/
noncomputable def paramInnerAspectRatio (h₁ h₂ μ : ℝ) : ℝ := h₂ / (h₁ ^ (1 / μ))
@[simp, grind =] theorem paramInnerAspectRatio_apply (h₁ h₂ μ : ℝ) :
    paramInnerAspectRatio h₁ h₂ μ = h₂ / (h₁ ^ (1 / μ)) := by rfl

/-- Diagonal identity `paramInnerAspectRatio h h μ = h^{1 - 1/μ}` for `h > 0` (eq. (4.11)). -/
theorem paramInnerAspectRatio_diag {h : ℝ} (hh : 0 < h) (μ : ℝ) :
    paramInnerAspectRatio h h μ = h ^ (1 - 1 / μ) := by
  rw [paramInnerAspectRatio_apply, Real.rpow_sub hh, Real.rpow_one]

/-- Blow-up `paramInnerAspectRatio h h μ → ∞` as `h → 0⁺` for `0 < μ < 1` (eq. (4.11)). -/
theorem tendsto_paramInnerAspectRatio_diag {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    Tendsto (fun h ↦ paramInnerAspectRatio h h μ) (𝓝[>] 0) atTop := by
  refine (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr ((one_lt_div hμ0).mpr hμ1))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh using (paramInnerAspectRatio_diag hh μ).symm

/-- Isotropy bounds `1 / C ≤ paramInnerAspectRatio h₁ h₂ 1 ≤ C` under `h₂ / C ≤ h₁ ≤ C * h₂`. -/
theorem paramInnerAspectRatio_one_bounds {C h₁ h₂ : ℝ} (hC : 0 < C) (hh₁ : 0 < h₁)
    (h : h₂ / C ≤ h₁ ∧ h₁ ≤ C * h₂) :
    1 / C ≤ paramInnerAspectRatio h₁ h₂ 1 ∧ paramInnerAspectRatio h₁ h₂ 1 ≤ C := by
  rw [paramInnerAspectRatio_apply, div_one, Real.rpow_one]
  exact ⟨(div_le_div_iff₀ hC hh₁).mpr (by linarith [h.2]),
    (div_le_iff₀ hh₁).mpr (by linarith [(div_le_iff₀ hC).mp h.1])⟩

/-- Aspect ratio `h₁^{1/μ} / (h₁^{1/μ} * h₂)` of innermost physical Bézier elements (eq. (4.12)). -/
noncomputable def physInnerAspectRatio (h₁ h₂ μ : ℝ) : ℝ :=
  (h₁ ^ (1 / μ)) / (h₁ ^ (1 / μ) * h₂)
@[simp, grind =] theorem physInnerAspectRatio_apply (h₁ h₂ μ : ℝ) :
    physInnerAspectRatio h₁ h₂ μ = (h₁ ^ (1 / μ)) / (h₁ ^ (1 / μ) * h₂) := by rfl

/-- Cancellation `physInnerAspectRatio h₁ h₂ μ = 1 / h₂` for `0 < h₁` (eq. (4.12)). -/
theorem physInnerAspectRatio_eq_inv {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (μ : ℝ) :
    physInnerAspectRatio h₁ h₂ μ = 1 / h₂ := by
  simpa [physInnerAspectRatio_apply] using
    mul_div_mul_left (1 : ℝ) h₂ (Real.rpow_pos_of_pos hh₁ (1 / μ)).ne'

/-- Blow-up `physInnerAspectRatio h h μ → ∞` as `h → 0⁺` for every `μ : ℝ` (eq. (4.12)). -/
theorem tendsto_physInnerAspectRatio_diag (μ : ℝ) :
    Tendsto (fun h ↦ physInnerAspectRatio h h μ) (𝓝[>] 0) atTop := by
  refine (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-1 : ℝ) < 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [physInnerAspectRatio_eq_inv hh μ, one_div, Real.rpow_neg_one]

/-! ### 2. Choice of Grading Parameter -/

/-- Optimal grading-parameter condition `0 < μ ∧ μ < ν₁ / min(p₁, p₂) ∧ μ ≤ 1` (eq. (4.13)). -/
def IsOptimalGradingParam (ω : ℝ) (p₁ p₂ : ℕ) (μ : ℝ) : Prop :=
  0 < μ ∧ μ < sectorOrder ω 1 / (min p₁ p₂ : ℝ) ∧ μ ≤ 1
@[simp, grind =] theorem isOptimalGradingParam_iff (ω : ℝ) (p₁ p₂ : ℕ)
    (μ : ℝ) : IsOptimalGradingParam ω p₁ p₂ μ ↔
      0 < μ ∧ μ < sectorOrder ω 1 / (min p₁ p₂ : ℝ) ∧ μ ≤ 1 := by rfl

/-- Concrete practical grading rule `μ = (9 / 10) * (ν₁ / p)` (eq. (4.14)). -/
noncomputable def concreteGradingParam (ω : ℝ) (p : ℕ) : ℝ :=
  (9 / 10 : ℝ) * (sectorOrder ω 1 / p)
@[simp, grind =] theorem concreteGradingParam_apply (ω : ℝ) (p : ℕ) :
    concreteGradingParam ω p = (9 / 10 : ℝ) * (sectorOrder ω 1 / (p : ℝ)) := by rfl

/-- Optimality of `concreteGradingParam ω p` when `0 < ω`, `1 ≤ p`, and `ν₁ / p ≤ 10 / 9`. -/
theorem isOptimalGradingParam_concreteGradingParam {ω : ℝ} (hω : 0 < ω) {p : ℕ} (hp : 1 ≤ p)
    (hle : sectorOrder ω 1 / (p : ℝ) ≤ 10 / 9) :
    IsOptimalGradingParam ω p p (concreteGradingParam ω p) := by
  have hpos_q := div_pos (sectorOrder_pos hω zero_lt_one) (by positivity : (0 : ℝ) < p)
  rw [isOptimalGradingParam_iff, min_self, concreteGradingParam_apply]
  exact ⟨by positivity, by linarith, by linarith⟩

/-- Optimality of `concreteGradingParam ω p` whenever `π < ω * p`. -/
theorem isOptimalGradingParam_concreteGradingParam_of_pi_lt_mul {ω : ℝ} (hω : 0 < ω) {p : ℕ}
    (hp : 1 ≤ p) (hpi : Real.pi < ω * (p : ℝ)) :
    sectorOrder ω 1 / (p : ℝ) < 1 ∧ IsOptimalGradingParam ω p p (concreteGradingParam ω p) := by
  have hlt1 : sectorOrder ω 1 / (p : ℝ) < 1 := by
    rwa [sectorOrder_apply, Nat.cast_one, one_mul, div_div, div_lt_one (mul_pos hω (by positivity))]
  exact ⟨hlt1, isOptimalGradingParam_concreteGradingParam hω hp (by linarith)⟩

/-- Optimality of `concreteGradingParam ω p` on non-convex sectors `ω ∈ (π, 2π]` for `1 ≤ p`. -/
theorem isOptimalGradingParam_concreteGradingParam_of_mem_Ioc {ω : ℝ}
    (hω : ω ∈ Ioc Real.pi (2 * Real.pi)) {p : ℕ} (hp : 1 ≤ p) :
    IsOptimalGradingParam ω p p (concreteGradingParam ω p) :=
  (isOptimalGradingParam_concreteGradingParam_of_pi_lt_mul (Real.pi_pos.trans hω.1) hp
    (by have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp; nlinarith [hω.1, Real.pi_pos])).2

/-- Mode-adapted grading parameter `μ` for a target eigenmode `u_{ν_k, m}` (eq. (4.15)). -/
noncomputable def modeGradingParam (ω : ℝ) (k p : ℕ) : ℝ := by
  classical exact if (∃ n : ℕ, sectorOrder ω k = (n : ℝ)) ∨ (p : ℝ) ≤ sectorOrder ω k then 1
    else (9 / 10 : ℝ) * (sectorOrder ω k / (p : ℝ))

/-- Regular/high-regularity branch `modeGradingParam ω k p = 1` (eq. (4.15)). -/
theorem modeGradingParam_of_cond {ω : ℝ} {k p : ℕ}
    (h : (∃ n : ℕ, sectorOrder ω k = (n : ℝ)) ∨ (p : ℝ) ≤ sectorOrder ω k) :
    modeGradingParam ω k p = 1 := by classical exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Singular low-regularity branch `modeGradingParam ω k p = (9 / 10) * (ν_k / p)` (eq. (4.15)). -/
theorem modeGradingParam_of_not_cond {ω : ℝ} {k p : ℕ}
    (h : ¬ ((∃ n : ℕ, sectorOrder ω k = (n : ℝ)) ∨ (p : ℝ) ≤ sectorOrder ω k)) :
    modeGradingParam ω k p = (9 / 10 : ℝ) * (sectorOrder ω k / (p : ℝ)) := by
  classical exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

/-- Positivity `(0, 1]` bounds, `= 1` iff, and singular-branch bound for `modeGradingParam`. -/
theorem modeGradingParam_properties {ω : ℝ} (hω : 0 < ω) (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (0 < modeGradingParam ω k p ∧ modeGradingParam ω k p ≤ 1) ∧
    (modeGradingParam ω k p = 1 ↔
      (∃ n : ℕ, sectorOrder ω k = (n : ℝ)) ∨ (p : ℝ) ≤ sectorOrder ω k) ∧
    ((¬ ∃ n : ℕ, sectorOrder ω k = (n : ℝ)) → sectorOrder ω k < (p : ℝ) →
      modeGradingParam ω k p < sectorOrder ω k / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  refine ⟨?_, ?_, fun hnot hlt ↦ ?_⟩
  · by_cases hcond : (∃ n : ℕ, sectorOrder ω k = (n : ℝ)) ∨ (p : ℝ) ≤ sectorOrder ω k
    · rw [modeGradingParam_of_cond hcond]; exact ⟨zero_lt_one, le_rfl⟩
    · rw [modeGradingParam_of_not_cond hcond]; push Not at hcond
      have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hcond.1 0 (by rw [hk0]; simp)
      have hqpos := div_pos (sectorOrder_pos hω hkpos) hp_pos
      exact ⟨by positivity, by linarith [(div_lt_one hp_pos).mpr hcond.2]⟩
  · by_cases hcond : (∃ n : ℕ, sectorOrder ω k = (n : ℝ)) ∨ (p : ℝ) ≤ sectorOrder ω k
    · exact ⟨fun _ ↦ hcond, fun _ ↦ modeGradingParam_of_cond hcond⟩
    · rw [modeGradingParam_of_not_cond hcond]; push Not at hcond
      exact ⟨fun h1 ↦ False.elim (by linarith [(div_lt_one hp_pos).mpr hcond.2]),
        fun hc ↦ False.elim (hc.elim (fun ⟨n, hn⟩ ↦ hcond.1 n hn) (not_lt_of_ge · hcond.2))⟩
  · rw [modeGradingParam_of_not_cond fun h ↦ h.elim hnot (not_lt_of_ge · hlt)]
    have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hnot ⟨0, by rw [hk0]; simp⟩
    linarith [div_pos (sectorOrder_pos hω hkpos) hp_pos]

/-- Slit-disk (`ω = 2π`) benchmark grading parameters from Section 5 (`0.45`, `0.1125`, `1`). -/
theorem slitDisk_gradingParam_examples :
    (∀ k : ℕ, sectorOrder (2 * Real.pi) k = (k : ℝ) / 2) ∧
      concreteGradingParam (2 * Real.pi) 1 = 9 / 20 ∧
      concreteGradingParam (2 * Real.pi) 4 = 9 / 80 ∧
      (∀ p : ℕ, modeGradingParam (2 * Real.pi) 2 p = 1) := by
  have hnu (k : ℕ) : sectorOrder (2 * Real.pi) k = (k : ℝ) / 2 := by
    rw [sectorOrder_apply]; field_simp [Real.pi_pos.ne']
  exact ⟨hnu, by rw [concreteGradingParam_apply, hnu 1]; norm_num,
    by rw [concreteGradingParam_apply, hnu 1]; norm_num,
    fun p ↦ modeGradingParam_of_cond (Or.inl ⟨1, by rw [hnu 2]; norm_num⟩)⟩

/-! ### 3. Hierarchical Graded Meshes and Conical-Point Element Count -/

/-- Ring-dependent dyadic angular subdivision count `4 * min (2 ^ j₁) (J₂ / 4)` for
hierarchical meshes (Section 5.4, Figures 7 and 8(a)). -/
def hierAngularSubdiv (J₁ J₂ : ℕ) (j₁ : Fin J₁) : ℕ := 4 * min (2 ^ j₁.1) (J₂ / 4)
@[simp, grind =] theorem hierAngularSubdiv_apply (J₁ J₂ : ℕ) (j₁ : Fin J₁) :
    hierAngularSubdiv J₁ J₂ j₁ = 4 * min (2 ^ j₁.1) (J₂ / 4) := by rfl

/-- At the innermost ring `j₁ = 0` with `4 ≤ J₂`, `hierAngularSubdiv` always equals `4`. -/
theorem hierAngularSubdiv_zero {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (hJ₂ : 4 ≤ J₂) :
    hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩ = 4 := by
  rw [hierAngularSubdiv_apply, pow_zero, min_eq_left (by omega : 1 ≤ J₂ / 4), mul_one]

/-- Exact Figure 7 dyadic ringwise subdivision counts `![4, 8, 16, 16, 16, 16]` for
`J₁ = 6, J₂ = 16`. -/
theorem hierAngularSubdiv_fig7 :
    (fun j₁ : Fin 6 ↦ hierAngularSubdiv 6 16 j₁) = ![4, 8, 16, 16, 16, 16] := by
  ext j₁; fin_cases j₁ <;> decide

/-- Hierarchical graded parametric Bézier element on `(j₁, k)`. -/
noncomputable def hierParamMesh (J₁ J₂ : ℕ) (μ : ℝ)
    (idx : Σ j₁ : Fin J₁, Fin (hierAngularSubdiv J₁ J₂ j₁)) : Set (ℝ × ℝ) :=
  Ioo (gradedBreakpoint J₁ μ idx.1.1) (gradedBreakpoint J₁ μ (idx.1.1 + 1)) ×ˢ
    Ioo (uniformBreakpoint (hierAngularSubdiv J₁ J₂ idx.1) idx.2.1)
      (uniformBreakpoint (hierAngularSubdiv J₁ J₂ idx.1) (idx.2.1 + 1))

/-- Hierarchical graded physical Bézier element `F(hierParamMesh J₁ J₂ μ idx)`. -/
noncomputable def hierPhysMesh (J₁ J₂ : ℕ) (μ : ℝ)
    (idx : Σ j₁ : Fin J₁, Fin (hierAngularSubdiv J₁ J₂ j₁)) :
    Set (EuclideanSpace ℝ (Fin 2)) := diskParam '' hierParamMesh J₁ J₂ μ idx

/-- Pairwise disjointness of `hierParamMesh J₁ J₂ μ` and `hierPhysMesh J₁ J₂ μ` for `0 < μ`. -/
theorem pairwise_disjoint_hierMeshes {J₁ J₂ : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    Pairwise (Disjoint on hierParamMesh J₁ J₂ μ) ∧ Pairwise (Disjoint on hierPhysMesh J₁ J₂ μ) :=
  ⟨(sigmaMesh_properties (hierAngularSubdiv J₁ J₂) (gradedBreakpoint_meshCond hμ)).2.1,
    (sigmaMesh_properties (hierAngularSubdiv J₁ J₂) (gradedBreakpoint_meshCond hμ)).2.2.1⟩

private lemma origin_mem_closure_gradedRect_iff {J₁ M : ℕ} (hJ₁ : 1 ≤ J₁) (hM : 1 ≤ M)
    {μ : ℝ} (hμ : 0 < μ) (i₁ : Fin J₁) (k : Fin M) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (diskParam ''
      (Ioo (gradedBreakpoint J₁ μ i₁.1) (gradedBreakpoint J₁ μ (i₁.1 + 1)) ×ˢ
        Ioo (uniformBreakpoint M k.1) (uniformBreakpoint M (k.1 + 1)))) ↔ i₁ = ⟨0, hJ₁⟩ := by
  let hrI {j} := gradedBreakpoint_mem_Icc (j := j) hJ₁ hμ
  let huI {j} := uniformBreakpoint_mem_Icc (j := j) hM
  have hr := strictMono_gradedBreakpoint hJ₁ hμ (Nat.lt_succ_self i₁.1)
  have hab := strictMono_uniformBreakpoint hM (Nat.lt_succ_self k.1)
  refine ⟨fun hcl ↦ Fin.ext (by
    by_contra hne; have hpos := (gradedBreakpoint_zero (J₁ := J₁) hμ).symm.trans_lt
      (strictMono_gradedBreakpoint hJ₁ hμ (Nat.pos_of_ne_zero hne))
    have h0 := closure_minimal (t := {x | gradedBreakpoint J₁ μ i₁.1 ≤ ‖x‖})
      (by rintro _ ⟨⟨r, ζ₂⟩, ⟨hr_m, hz_m⟩, rfl⟩
          rw [Set.mem_ofPred_eq, norm_diskParam_eq
            ⟨(hrI i₁.isLt.le).1.trans hr_m.1.le, hr_m.2.le.trans (hrI i₁.isLt).2⟩
            ⟨(huI k.isLt.le).1.trans hz_m.1.le, hz_m.2.le.trans (huI k.isLt).2⟩]; exact hr_m.1.le)
      (isClosed_le continuous_const continuous_norm) hcl
    simp only [Set.mem_ofPred_eq, norm_zero] at h0; linarith), ?_⟩
  rintro rfl; rw [gradedBreakpoint_zero hμ] at hr ⊢; rw [Metric.mem_closure_iff]; intro ε hε
  let r := min (gradedBreakpoint J₁ μ 1 / 2) (ε / 2)
  have hr_m : r ∈ Ioo 0 (gradedBreakpoint J₁ μ 1) :=
    ⟨lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith)⟩
  let ζ₂ := (uniformBreakpoint M k.1 + uniformBreakpoint M (k.1 + 1)) / 2
  have hζ₂ : ζ₂ ∈ Ioo (uniformBreakpoint M k.1) (uniformBreakpoint M (k.1 + 1)) :=
    ⟨by dsimp only [ζ₂]; linarith, by dsimp only [ζ₂]; linarith⟩
  refine ⟨diskParam (r, ζ₂), ⟨(r, ζ₂), ⟨hr_m, hζ₂⟩, rfl⟩, ?_⟩
  rw [dist_zero_left, norm_diskParam_eq ⟨hr_m.1.le, hr_m.2.le.trans (hrI (by omega)).2⟩
    ⟨(huI k.isLt.le).1.trans hζ₂.1.le, hζ₂.2.le.trans (huI k.isLt).2⟩]
  exact (min_le_right _ _).trans_lt (by linarith)

private lemma ncard_sigma_origin_closure {J₁ : ℕ} (M : Fin J₁ → ℕ) (hJ₁ : 1 ≤ J₁)
    {μ : ℝ} (hμ : 0 < μ) :
    let K : (Σ i₁ : Fin J₁, Fin (M i₁)) → Set (EuclideanSpace ℝ (Fin 2)) := fun idx ↦
      diskParam '' (Ioo (gradedBreakpoint J₁ μ idx.1.1) (gradedBreakpoint J₁ μ (idx.1.1 + 1)) ×ˢ
        Ioo (uniformBreakpoint (M idx.1) idx.2.1) (uniformBreakpoint (M idx.1) (idx.2.1 + 1)))
    {S ∈ range K | (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure S}.ncard = M ⟨0, hJ₁⟩ := by
  classical
  intro K
  have hinj : Injective K := (sigmaMesh_properties M (gradedBreakpoint_meshCond hμ)).2.2.2.2
  have hset : {S ∈ range K | (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure S} =
      ((Finset.univ.image K).filter fun S ↦ (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure S :
        Set (Set (EuclideanSpace ℝ (Fin 2)))) := by ext S; simp
  rw [hset, Set.ncard_coe_finset, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  let emb : Fin (M ⟨0, hJ₁⟩) ↪ Σ i₁ : Fin J₁, Fin (M i₁) :=
    ⟨fun k ↦ ⟨⟨0, hJ₁⟩, k⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2⟩
  have hfilt : (Finset.univ.filter fun idx ↦ (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (K idx)) =
      Finset.univ.map emb := by
    ext ⟨j₁, k⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, K,
      origin_mem_closure_gradedRect_iff hJ₁ (Nat.one_le_of_lt k.isLt) hμ j₁ k, Finset.mem_map]
    exact ⟨fun hj ↦ by subst hj; exact ⟨k, rfl⟩, fun ⟨_, h⟩ ↦ (Sigma.mk.inj h).1.symm⟩
  rw [hfilt, Finset.card_map, Finset.card_fin]

/-- **Constant conical-point adjacency count for hierarchical meshes** (Section 5.4, line 1522). -/
theorem card_hierPhysMesh_origin_closure {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (hJ₂ : 4 ≤ J₂)
    {μ : ℝ} (hμ : 0 < μ) :
    {K ∈ range (hierPhysMesh J₁ J₂ μ) | (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure K}.ncard = 4 :=
  (ncard_sigma_origin_closure (hierAngularSubdiv J₁ J₂) hJ₁ hμ).trans
    (hierAngularSubdiv_zero hJ₁ hJ₂)

/-- **Unbounded conical-point adjacency count (`J₂`) for tensor-product graded meshes**. -/
theorem card_gradedPhysMesh_origin_closure {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) {μ : ℝ} (hμ : 0 < μ) :
    {K ∈ range (gradedPhysCell J₁ J₂ μ) |
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure K}.ncard = J₂ := by
  have hrng : range (gradedPhysCell J₁ J₂ μ) =
      range (fun idx : Σ _ : Fin J₁, Fin J₂ ↦ diskParam ''
        (Ioo (gradedBreakpoint J₁ μ idx.1.1) (gradedBreakpoint J₁ μ (idx.1.1 + 1)) ×ˢ
          Ioo (uniformBreakpoint J₂ idx.2.1) (uniformBreakpoint J₂ (idx.2.1 + 1)))) := by
    ext S; simp [gradedPhysCell_apply, gradedParamCell_apply, Prod.exists, Sigma.exists]
  rw [hrng]; exact ncard_sigma_origin_closure (fun _ ↦ J₂) hJ₁ hμ

/-- Effective innermost angular step `4 * meshStep (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩)` on ring
`j₁ = 0` of the hierarchical mesh, matching the paper's normalized formula
`(h₁^{1/μ}) / (h₁^{1/μ}) = 1` (Section 5.4, `.tex:1520`); see
`hierPhysMesh_inner_radial_div_arc_eq` (`2 / π`) and `hierPhysMesh_inner_radial_div_chord_eq`
(`1 / √2`) for the exact physical ratios directly on `hierPhysMesh`. -/
noncomputable def hierInnerAngularStep (J₁ J₂ : ℕ) (hJ₁ : 1 ≤ J₁) : ℝ :=
  4 * meshStep (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩)
@[simp, grind =] theorem hierInnerAngularStep_apply (J₁ J₂ : ℕ) (hJ₁ : 1 ≤ J₁) :
    hierInnerAngularStep J₁ J₂ hJ₁ = 4 * meshStep (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩) := by rfl

/-- Innermost physical aspect ratio `physInnerAspectRatio h₁ (hierInnerAngularStep J₁ J₂ hJ₁) μ`
matching the paper's normalized formula `(h₁^{1/μ}) / (h₁^{1/μ}) = 1` (Section 5.4, `.tex:1520`),
complemented by the exact radial-to-arc (`2 / π`) and radial-to-chord (`1 / √2`) ratios on
`hierPhysMesh`. -/
noncomputable def hierPhysInnerAspectRatio (J₁ J₂ : ℕ) (hJ₁ : 1 ≤ J₁) (h₁ μ : ℝ) : ℝ :=
  physInnerAspectRatio h₁ (hierInnerAngularStep J₁ J₂ hJ₁) μ
@[simp, grind =] theorem hierPhysInnerAspectRatio_apply (J₁ J₂ : ℕ) (hJ₁ : 1 ≤ J₁) (h₁ μ : ℝ) :
    hierPhysInnerAspectRatio J₁ J₂ hJ₁ h₁ μ =
      physInnerAspectRatio h₁ (hierInnerAngularStep J₁ J₂ hJ₁) μ := by rfl

/-- Isotropic innermost physical aspect ratio `hierPhysInnerAspectRatio J₁ J₂ hJ₁ h₁ μ = 1`
(Section 5.4, `(h₁^{1/μ}) / (h₁^{1/μ}) = 1`). -/
theorem hierPhysInnerAspectRatio_eq_one {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (hJ₂ : 4 ≤ J₂)
    {h₁ : ℝ} (hh₁ : 0 < h₁) (μ : ℝ) : hierPhysInnerAspectRatio J₁ J₂ hJ₁ h₁ μ = 1 := by
  rw [hierPhysInnerAspectRatio_apply, hierInnerAngularStep_apply,
    hierAngularSubdiv_zero hJ₁ hJ₂, meshStep_apply, physInnerAspectRatio_eq_inv hh₁ μ]
  norm_num

/-! ### 4. Innermost Physical Geometry, Closure Cover, and Cell-Count Reduction -/

/-- Radial edge length `dist 0 (polarPoint R φ) = R` for `0 ≤ R`. -/
theorem dist_zero_polarPoint_of_nonneg {R : ℝ} (hR : 0 ≤ R) (φ : ℝ) :
    dist (0 : EuclideanSpace ℝ (Fin 2)) (polarPoint R φ) = R := by
  rw [dist_zero_left, norm_polarPoint_of_nonneg hR]

/-- Quarter-circle chord length `dist (polarPoint R φ) (polarPoint R (φ + π / 2)) = √2 * R`
for `0 ≤ R`. -/
theorem dist_polarPoint_add_pi_div_two {R : ℝ} (hR : 0 ≤ R) (φ : ℝ) :
    dist (polarPoint R φ) (polarPoint R (φ + Real.pi / 2)) = Real.sqrt 2 * R := by
  rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 2) hR),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, polarPoint_apply_zero, polarPoint_apply_one,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.norm_eq_abs, sq_abs]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.cos_sq_add_sin_sq φ, hsq]

private lemma nurbsPolarAngle_quarter_zero (q : Fin 4) :
    nurbsPolarAngle ((q : ℝ) / 4) = (q : ℝ) * Real.pi / 2 := by
  have hq : (q : ℝ) / 4 ∈ Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) := ⟨le_rfl, by linarith⟩
  rw [nurbsPolarAngle_quarter q hq, show 4 * ((q : ℝ) / 4) - (q : ℝ) = 0 by ring,
    quarterCos_zero, Real.arccos_one, add_zero]

private lemma nurbsPolarAngle_quarter_one (q : Fin 4) :
    nurbsPolarAngle (((q : ℝ) + 1) / 4) = ((q : ℝ) + 1) * Real.pi / 2 := by
  have hq : ((q : ℝ) + 1) / 4 ∈ Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) := ⟨by linarith, le_rfl⟩
  rw [nurbsPolarAngle_quarter q hq, show 4 * (((q : ℝ) + 1) / 4) - (q : ℝ) = 1 by ring,
    quarterCos_one, Real.arccos_zero]
  ring

/-- Exact polar-sector characterization of each innermost hierarchical physical element
`hierPhysMesh J₁ J₂ μ ⟨⟨0, hJ₁⟩, k⟩` (`1 ≤ J₁`, `4 ≤ J₂`, `0 < μ`) with outer radius
`R = (meshStep J₁) ^ (1 / μ)` and exact quadrant angular span `(k π / 2, (k + 1) π / 2)`. -/
theorem hierPhysMesh_inner_eq_polarSector {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (hJ₂ : 4 ≤ J₂)
    {μ : ℝ} (hμ : 0 < μ) (k : Fin (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩)) :
    let R := (meshStep J₁) ^ (1 / μ)
    hierPhysMesh J₁ J₂ μ ⟨⟨0, hJ₁⟩, k⟩ =
      {x | ∃ r ∈ Ioo 0 R,
        ∃ φ ∈ Ioo ((k.1 : ℝ) * Real.pi / 2) (((k.1 : ℝ) + 1) * Real.pi / 2),
          x = polarPoint r φ} := by
  dsimp only
  have hsub : hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩ = 4 := hierAngularSubdiv_zero hJ₁ hJ₂
  have hk4 : k.1 < 4 := hsub ▸ k.isLt
  let q : Fin 4 := ⟨k.1, hk4⟩
  have hR1 : gradedBreakpoint J₁ μ 1 ≤ 1 := (gradedBreakpoint_mem_Icc hJ₁ hμ hJ₁).2
  have hu0 : uniformBreakpoint (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩) k.1 ∈ Icc (0 : ℝ) 1 :=
    uniformBreakpoint_mem_Icc (by omega) k.isLt.le
  have hu1 : uniformBreakpoint (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩) (k.1 + 1) ∈ Icc (0 : ℝ) 1 :=
    uniformBreakpoint_mem_Icc (by omega) k.isLt
  have hrec := diskParam_image_rect_eq_polar le_rfl hR1 hu0 hu1
  have hsubR : ((hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩ : ℕ) : ℝ) = 4 := by exact_mod_cast hsub
  have hu0_eq : uniformBreakpoint (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩) k.1 = (q : ℝ) / 4 := by
    rw [uniformBreakpoint_apply, hsubR]
  have hu1_eq : uniformBreakpoint (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩) (k.1 + 1) =
      ((q : ℝ) + 1) / 4 := by
    rw [uniformBreakpoint_apply, hsubR]; simp [q]
  have hr0 : gradedBreakpoint J₁ μ 0 = 0 := gradedBreakpoint_zero hμ
  have hr1 : gradedBreakpoint J₁ μ 1 = (meshStep J₁) ^ (1 / μ) := by
    simp [gradedBreakpoint_apply, meshStep_apply]
  rw [hierPhysMesh, hierParamMesh]
  dsimp only
  rw [hr1] at hrec
  rw [Nat.zero_add, hr0, hr1, hrec, hu0_eq, hu1_eq, nurbsPolarAngle_quarter_zero q,
    nurbsPolarAngle_quarter_one q]
  ext x
  simp only [Set.mem_image, Set.mem_prod, Prod.exists, polarParam_eq_polarPoint, Set.mem_ofPred_eq]
  exact ⟨fun ⟨r, φ, hmem, heq⟩ ↦ ⟨r, hmem.1, φ, hmem.2, heq.symm⟩,
    fun ⟨r, hr, φ, hφ, heq⟩ ↦ ⟨r, φ, ⟨hr, hφ⟩, heq.symm⟩⟩

/-- Exact radial edge length and outer chord length of an innermost hierarchical physical cell. -/
theorem hierPhysMesh_inner_edge_lengths {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (μ : ℝ)
    (k : Fin (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩)) (φ : ℝ) :
    let R := (meshStep J₁) ^ (1 / μ)
    dist (0 : EuclideanSpace ℝ (Fin 2)) (polarPoint R φ) = R ∧
      dist (polarPoint R ((k.1 : ℝ) * Real.pi / 2))
        (polarPoint R (((k.1 : ℝ) + 1) * Real.pi / 2)) = Real.sqrt 2 * R := by
  dsimp only
  have hR : 0 ≤ (meshStep J₁) ^ (1 / μ) := (Real.rpow_pos_of_pos (meshStep_pos hJ₁) _).le
  refine ⟨dist_zero_polarPoint_of_nonneg hR φ, ?_⟩
  rw [show (((k.1 : ℝ) + 1) * Real.pi / 2) = (k.1 : ℝ) * Real.pi / 2 + Real.pi / 2 by ring]
  exact dist_polarPoint_add_pi_div_two hR _

/-- Constant radial-to-arc aspect ratio `R / (R * (π / 2)) = 2 / π` of every innermost
hierarchical physical cell, independent of `J₁, J₂, μ`. -/
theorem hierPhysMesh_inner_radial_div_arc_eq {J₁ : ℕ} (hJ₁ : 1 ≤ J₁) (μ : ℝ) :
    let R := (meshStep J₁) ^ (1 / μ)
    R / (R * (Real.pi / 2)) = 2 / Real.pi := by
  dsimp only
  have hR : (meshStep J₁) ^ (1 / μ) ≠ 0 := (Real.rpow_pos_of_pos (meshStep_pos hJ₁) _).ne'
  field_simp [hR, Real.pi_pos.ne']

/-- Constant radial-to-chord aspect ratio `1 / √2` of every innermost hierarchical physical cell,
independent of `J₁, J₂, μ`. -/
theorem hierPhysMesh_inner_radial_div_chord_eq {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (μ : ℝ)
    (k : Fin (hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩)) :
    let R := (meshStep J₁) ^ (1 / μ)
    R / dist (polarPoint R ((k.1 : ℝ) * Real.pi / 2))
      (polarPoint R (((k.1 : ℝ) + 1) * Real.pi / 2)) = 1 / Real.sqrt 2 := by
  dsimp only
  rw [(hierPhysMesh_inner_edge_lengths hJ₁ μ k 0).2]
  have hR : (meshStep J₁) ^ (1 / μ) ≠ 0 := (Real.rpow_pos_of_pos (meshStep_pos hJ₁) _).ne'
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hR, hs]

/-- Total angular width of the `J₂` innermost tensor-product graded physical cells equals `2π`. -/
theorem sum_gradedPhysCell_inner_angularWidth {J₂ : ℕ} (hJ₂ : 1 ≤ J₂) :
    ∑ k : Fin J₂, (nurbsPolarAngle (uniformBreakpoint J₂ (k.1 + 1)) -
      nurbsPolarAngle (uniformBreakpoint J₂ k.1)) = 2 * Real.pi := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
      nurbsPolarAngle (uniformBreakpoint J₂ (k + 1)) - nurbsPolarAngle (uniformBreakpoint J₂ k)),
    Finset.sum_range_sub (fun j ↦ nurbsPolarAngle (uniformBreakpoint J₂ j)),
    uniformBreakpoint_self hJ₂, uniformBreakpoint_zero, nurbsPolarAngle_one, nurbsPolarAngle_zero,
    sub_zero]

/-- For every tensor-product graded mesh (`1 ≤ J₁`, `1 ≤ J₂`, `0 < μ`), some innermost physical
cell `gradedPhysCell J₁ J₂ μ (⟨0, hJ₁⟩, k)` has angular width `Δφ_k > 0` and radial-to-arc
aspect ratio `R / (R * Δφ_k) ≥ J₂ / (2π)`, diverging as `J₂ → ∞` independently of `J₁, μ`. -/
theorem exists_gradedPhysCell_inner_radial_div_arc_ge {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁)
    (hJ₂ : 1 ≤ J₂) {μ : ℝ} (hμ : 0 < μ) :
    let R := (meshStep J₁) ^ (1 / μ)
    ∃ k : Fin J₂,
      let φ₀ := nurbsPolarAngle (uniformBreakpoint J₂ k.1)
      let φ₁ := nurbsPolarAngle (uniformBreakpoint J₂ (k.1 + 1))
      gradedPhysCell J₁ J₂ μ (⟨0, hJ₁⟩, k) =
        {x | ∃ r ∈ Ioo 0 R, ∃ φ ∈ Ioo φ₀ φ₁, x = polarPoint r φ} ∧
        0 < φ₁ - φ₀ ∧ (J₂ : ℝ) / (2 * Real.pi) ≤ R / (R * (φ₁ - φ₀)) := by
  dsimp only
  let w : Fin J₂ → ℝ := fun k ↦
    nurbsPolarAngle (uniformBreakpoint J₂ (k.1 + 1)) - nurbsPolarAngle (uniformBreakpoint J₂ k.1)
  have hsum : ∑ k : Fin J₂, w k = 2 * Real.pi := sum_gradedPhysCell_inner_angularWidth hJ₂
  have hk_ex : ∃ k : Fin J₂, w k ≤ 2 * Real.pi / (J₂ : ℝ) := by
    by_contra hnot
    push Not at hnot
    have hlt : ∑ _k : Fin J₂, (2 * Real.pi / (J₂ : ℝ)) < ∑ k : Fin J₂, w k :=
      Finset.sum_lt_sum (fun k _ ↦ (hnot k).le)
        ⟨⟨0, hJ₂⟩, Finset.mem_univ _, hnot ⟨0, hJ₂⟩⟩
    have hJpos : (J₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hJpos] at hlt
    linarith
  obtain ⟨k, hk_le⟩ := hk_ex
  have hw_pos : 0 < w k := sub_pos.mpr (strictMonoOn_nurbsPolarAngle
    (uniformBreakpoint_mem_Icc hJ₂ k.isLt.le) (uniformBreakpoint_mem_Icc hJ₂ k.isLt)
    (strictMono_uniformBreakpoint hJ₂ (Nat.lt_succ_self k.1)))
  have hcell : gradedPhysCell J₁ J₂ μ (⟨0, hJ₁⟩, k) =
      {x | ∃ r ∈ Ioo 0 ((meshStep J₁) ^ (1 / μ)),
        ∃ φ ∈ Ioo (nurbsPolarAngle (uniformBreakpoint J₂ k.1))
          (nurbsPolarAngle (uniformBreakpoint J₂ (k.1 + 1))), x = polarPoint r φ} := by
    have hgp := (gradedMesh_properties (J₁ := J₁) (J₂ := J₂) hμ).2.2.2.2.2 (⟨0, hJ₁⟩, k)
    dsimp only at hgp
    rw [gradedBreakpoint_zero hμ, show gradedBreakpoint J₁ μ 1 = (meshStep J₁) ^ (1 / μ) by
      simp [gradedBreakpoint_apply, meshStep_apply]] at hgp
    rw [hgp]
    ext x
    simp only [Set.mem_image, Set.mem_prod, Prod.exists, polarParam_eq_polarPoint,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨r, φ, hmem, heq⟩ ↦ ⟨r, hmem.1, φ, hmem.2, heq.symm⟩,
      fun ⟨r, hr, φ, hφ, heq⟩ ↦ ⟨r, φ, ⟨hr, hφ⟩, heq.symm⟩⟩
  have hR_pos : 0 < (meshStep J₁) ^ (1 / μ) := Real.rpow_pos_of_pos (meshStep_pos hJ₁) _
  have hJpos : (0 : ℝ) < (J₂ : ℝ) := by positivity
  have hdiv_eq : (meshStep J₁) ^ (1 / μ) / ((meshStep J₁) ^ (1 / μ) * w k) = 1 / w k := by
    field_simp [hR_pos.ne']
  refine ⟨k, hcell, hw_pos, ?_⟩
  rw [show nurbsPolarAngle (uniformBreakpoint J₂ (k.1 + 1)) -
      nurbsPolarAngle (uniformBreakpoint J₂ k.1) = w k from rfl, hdiv_eq,
    le_div_iff₀ hw_pos, div_mul_eq_mul_div, div_le_one (by positivity : (0 : ℝ) < 2 * Real.pi)]
  exact (mul_le_mul_of_nonneg_left hk_le hJpos.le).trans_eq (mul_div_cancel₀ _ hJpos.ne')

private lemma exists_mem_Icc_of_mem_Icc {n : ℕ} (hn : 1 ≤ n) {f : ℕ → ℝ} {x : ℝ}
    (hx0 : f 0 ≤ x) (hxn : x ≤ f n) : ∃ j : Fin n, x ∈ Icc (f j.1) (f (j.1 + 1)) := by
  classical
  let S := (Finset.range n).filter fun j ↦ f j ≤ x
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hx0⟩⟩
  let j₀ := S.max' hS
  have hj₀_mem := Finset.mem_filter.mp (S.max'_mem hS)
  have hj₀_lt : j₀ < n := Finset.mem_range.mp hj₀_mem.1
  refine ⟨⟨j₀, hj₀_lt⟩, hj₀_mem.2, ?_⟩
  change x ≤ f (j₀ + 1)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj₀_lt) with htop | hlt
  · rw [show j₀ + 1 = n from htop]; exact hxn
  · by_contra hgt
    have hj1_mem : j₀ + 1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (not_le.mp hgt).le⟩
    exact absurd (S.le_max' (j₀ + 1) hj1_mem) (Nat.not_succ_le_self j₀)

/-- The closures of the hierarchical parametric Bézier elements cover `[0, 1]²`. -/
theorem iUnion_closure_hierParamMesh {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (hJ₂ : 4 ≤ J₂)
    {μ : ℝ} (hμ : 0 < μ) :
    (⋃ idx : Σ j₁ : Fin J₁, Fin (hierAngularSubdiv J₁ J₂ j₁),
      closure (hierParamMesh J₁ J₂ μ idx)) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext ζ
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨idx, hζ⟩
    have hsub : hierParamMesh J₁ J₂ μ idx ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      have hp := ((sigmaMesh_properties (hierAngularSubdiv J₁ J₂)
        (gradedBreakpoint_meshCond hμ)).1 idx).2.2.1
      exact hp.trans (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact closure_minimal hsub (isClosed_Icc.prod isClosed_Icc) hζ
  · rintro ⟨hζ₁, hζ₂⟩
    have hr0 : gradedBreakpoint J₁ μ 0 ≤ ζ.1 := (gradedBreakpoint_zero hμ).symm ▸ hζ₁.1
    have hrn : ζ.1 ≤ gradedBreakpoint J₁ μ J₁ := (gradedBreakpoint_self hJ₁ μ).symm ▸ hζ₁.2
    obtain ⟨j₁, hj₁⟩ := exists_mem_Icc_of_mem_Icc hJ₁ hr0 hrn
    have hM1 : 1 ≤ hierAngularSubdiv J₁ J₂ j₁ := by
      rw [hierAngularSubdiv_apply]
      have hpow : 1 ≤ 2 ^ j₁.1 := Nat.one_le_pow _ _ (by omega)
      have hdiv : 1 ≤ J₂ / 4 := by omega
      omega
    have hu0 : uniformBreakpoint (hierAngularSubdiv J₁ J₂ j₁) 0 ≤ ζ.2 := by
      simpa [uniformBreakpoint_zero] using hζ₂.1
    have hun : ζ.2 ≤ uniformBreakpoint (hierAngularSubdiv J₁ J₂ j₁) (hierAngularSubdiv J₁ J₂ j₁) :=
      (uniformBreakpoint_self hM1).symm ▸ hζ₂.2
    obtain ⟨k, hk⟩ := exists_mem_Icc_of_mem_Icc hM1 hu0 hun
    refine ⟨⟨j₁, k⟩, ?_⟩
    have hne1 : gradedBreakpoint J₁ μ j₁.1 ≠ gradedBreakpoint J₁ μ (j₁.1 + 1) :=
      (strictMono_gradedBreakpoint hJ₁ hμ (Nat.lt_succ_self j₁.1)).ne
    have hne2 : uniformBreakpoint (hierAngularSubdiv J₁ J₂ j₁) k.1 ≠
        uniformBreakpoint (hierAngularSubdiv J₁ J₂ j₁) (k.1 + 1) :=
      (strictMono_uniformBreakpoint hM1 (Nat.lt_succ_self k.1)).ne
    rw [hierParamMesh, closure_prod_eq, closure_Ioo hne1, closure_Ioo hne2]
    exact ⟨hj₁, hk⟩

private lemma continuous_quarterCos : Continuous quarterCos := by
  have h : quarterCos = fun t ↦
      ((1 - t) ^ 2 + Real.sqrt 2 * t * (1 - t)) /
        (1 - (2 - Real.sqrt 2) * t * (1 - t)) := by
    ext t; exact quarterCos_apply t
  rw [h]
  exact Continuous.div (by fun_prop) (by fun_prop) (fun t ↦ (quarterDenom_pos t).ne')

private lemma continuous_quarterSin : Continuous quarterSin := by
  have h : quarterSin = fun t ↦ quarterCos (1 - t) := by
    ext t; exact quarterSin_eq_quarterCos_one_sub t
  rw [h]
  exact continuous_quarterCos.comp (continuous_const.sub continuous_id)

private lemma continuousOn_g_quarter (q : Fin 4) :
    ContinuousOn g1 (Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) ∧
      ContinuousOn g2 (Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) := by
  have ht : Continuous (fun ζ₂ : ℝ ↦ 4 * ζ₂ - (q : ℝ)) := by fun_prop
  fin_cases q <;> constructor <;>
  · first
      | exact (continuous_quarterCos.comp ht).continuousOn.congr fun ζ₂ hζ₂ ↦ by
          simpa using (g1_quarter _ hζ₂)
      | exact (continuous_quarterSin.comp ht).neg.continuousOn.congr fun ζ₂ hζ₂ ↦ by
          simpa using (g1_quarter _ hζ₂)
      | exact (continuous_quarterCos.comp ht).neg.continuousOn.congr fun ζ₂ hζ₂ ↦ by
          simpa using (g1_quarter _ hζ₂)
      | exact (continuous_quarterSin.comp ht).continuousOn.congr fun ζ₂ hζ₂ ↦ by
          simpa using (g1_quarter _ hζ₂)
      | exact (continuous_quarterSin.comp ht).continuousOn.congr fun ζ₂ hζ₂ ↦ by
          simpa using (g2_quarter _ hζ₂)
      | exact (continuous_quarterCos.comp ht).continuousOn.congr fun ζ₂ hζ₂ ↦ by
          simpa using (g2_quarter _ hζ₂)
      | exact (continuous_quarterSin.comp ht).neg.continuousOn.congr fun ζ₂ hζ₂ ↦ by
          simpa using (g2_quarter _ hζ₂)
      | exact (continuous_quarterCos.comp ht).neg.continuousOn.congr fun ζ₂ hζ₂ ↦ by
          simpa using (g2_quarter _ hζ₂)

/-- Continuity of the NURBS geometry map `diskParam` on `[0, 1]²`. -/
theorem continuousOn_diskParam :
    ContinuousOn diskParam (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  have hg1 : ContinuousOn g1 (Icc (0 : ℝ) 1) := by
    have h0 := (continuousOn_g_quarter 0).1
    have h1 := (continuousOn_g_quarter 1).1
    have h2 := (continuousOn_g_quarter 2).1
    have h3 := (continuousOn_g_quarter 3).1
    norm_num at h0 h1 h2 h3
    have hu01 := h0.union_of_isClosed h1 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hu01
    have hu23 := h2.union_of_isClosed h3 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hu23
    have hu := hu01.union_of_isClosed hu23 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hu
  have hg2 : ContinuousOn g2 (Icc (0 : ℝ) 1) := by
    have h0 := (continuousOn_g_quarter 0).2
    have h1 := (continuousOn_g_quarter 1).2
    have h2 := (continuousOn_g_quarter 2).2
    have h3 := (continuousOn_g_quarter 3).2
    norm_num at h0 h1 h2 h3
    have hu01 := h0.union_of_isClosed h1 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hu01
    have hu23 := h2.union_of_isClosed h3 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hu23
    have hu := hu01.union_of_isClosed hu23 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at hu
  have hvec : ContinuousOn (fun ζ : ℝ × ℝ ↦ !₂[g1 ζ.2, g2 ζ.2])
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hsnd : ContinuousOn (fun ζ : ℝ × ℝ ↦ ζ.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuous_snd.continuousOn
    have hg1' := hg1.comp hsnd (fun _ h ↦ (Set.mem_prod.mp h).2)
    have hg2' := hg2.comp hsnd (fun _ h ↦ (Set.mem_prod.mp h).2)
    have hcx : ContinuousOn (fun ζ : ℝ × ℝ ↦ (g1 ζ.2 : ℂ) + (g2 ζ.2 : ℂ) * Complex.I)
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp_continuousOn hg1').add
        ((Complex.continuous_ofReal.comp_continuousOn hg2').mul continuousOn_const)
    refine (toComplexEquiv.symm.continuous.comp_continuousOn hcx).congr fun ζ _ ↦ ?_
    ext k; fin_cases k <;> simp [toComplexEquiv_symm_apply]
  exact (continuousOn_fst.smul hvec).congr fun ζ hζ ↦ diskParam_eq_radial_mul_g hζ

/-- Exact image `diskParam '' ([0, 1] × [0, 1]) = Metric.closedBall 0 1`. -/
theorem diskParam_image_unitSquare :
    diskParam '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x; constructor
  · rintro ⟨ζ, hζ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_diskParam_eq hζ.1 hζ.2]
    exact hζ.1.2
  · intro hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    set r := ‖x‖
    rcases eq_or_lt_of_le (norm_nonneg x) with hr0 | hrpos
    · have hx0 : x = 0 := norm_eq_zero.mp hr0.symm
      exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩,
        (diskParam_singularEdge ⟨le_rfl, zero_le_one⟩).trans hx0.symm⟩
    · by_cases hcrack : 0 ≤ x 0 ∧ x 1 = 0
      · refine ⟨(r, 0), ⟨⟨hrpos.le, hx⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
        rw [diskParam_eq_radial_mul_g ⟨⟨hrpos.le, hx⟩, ⟨le_rfl, zero_le_one⟩⟩]
        have hg := g_quarter_param 0 (t := 0) ⟨le_rfl, zero_le_one⟩
        rw [show ((0 : Fin 4) + (0 : ℝ)) / 4 = 0 by simp, quarterCos_zero, quarterSin_zero] at hg
        dsimp only at hg
        have hx0_eq : x 0 = r := by
          have hsq : x 0 ^ 2 = r ^ 2 := by
            have := EuclideanSpace.norm_sq_eq x
            rw [Fin.sum_univ_two, hcrack.2] at this
            simpa [Real.norm_eq_abs, sq_abs, r] using this.symm
          nlinarith [hcrack.1, hrpos]
        rw [hg.1, hg.2]
        ext k; fin_cases k <;> simp [hx0_eq, hcrack.2, r]
      · set y : EuclideanSpace ℝ (Fin 2) := (1 / (2 * r)) • x
        have hy_norm : ‖y‖ = 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), ← show r = ‖x‖ from rfl]
          field_simp [hrpos.ne']
          exact div_self hrpos.ne'
        have hy_mem : y ∈ diskWithCrack := by
          refine ⟨by linarith [hy_norm], fun ⟨hy0, hy1⟩ ↦ hcrack ⟨?_, ?_⟩⟩
          · exact nonneg_of_mul_nonneg_right hy0 (by positivity)
          · exact (mul_eq_zero.mp hy1).resolve_left (by positivity)
        have hζ := diskParamInv_mem_paramUnitSquare hy_mem
        have hζ2 : (diskParamInv y).2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hζ.2
        have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨hrpos.le, hx⟩
        have hdp := diskParam_diskParamInv hy_mem
        have hnorm1 : (diskParamInv y).1 = 1 / 2 := by
          have hnm := congrArg norm hdp
          rwa [norm_diskParam_eq (Ioo_subset_Icc_self hζ.1) hζ2, hy_norm] at hnm
        rw [diskParam_eq_radial_mul_g ⟨Ioo_subset_Icc_self hζ.1, hζ2⟩, hnorm1] at hdp
        refine ⟨(r, (diskParamInv y).2), ⟨hr_mem, hζ2⟩, ?_⟩
        rw [diskParam_eq_radial_mul_g (ζ := (r, (diskParamInv y).2)) ⟨hr_mem, hζ2⟩]
        have hvec := congrArg (fun v ↦ (2 * r) • v) hdp
        dsimp only [y] at hvec
        rw [smul_smul, smul_smul, show (2 * r) * (1 / 2 : ℝ) = r by ring,
          show (2 * r) * (1 / (2 * r)) = 1 by field_simp [hrpos.ne']; exact div_self hrpos.ne',
          one_smul] at hvec
        exact hvec

/-- The closures of the hierarchical physical Bézier elements cover the closed unit disk. -/
theorem iUnion_closure_hierPhysMesh {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (hJ₂ : 4 ≤ J₂)
    {μ : ℝ} (hμ : 0 < μ) :
    (⋃ idx : Σ j₁ : Fin J₁, Fin (hierAngularSubdiv J₁ J₂ j₁),
      closure (hierPhysMesh J₁ J₂ μ idx)) = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hcl : IsClosed (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isClosed_Icc.prod isClosed_Icc
  have hcl_eq : ∀ idx : Σ j₁ : Fin J₁, Fin (hierAngularSubdiv J₁ J₂ j₁),
      closure (hierPhysMesh J₁ J₂ μ idx) = diskParam '' closure (hierParamMesh J₁ J₂ μ idx) := by
    intro idx
    have hsub : hierParamMesh J₁ J₂ μ idx ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ((sigmaMesh_properties (hierAngularSubdiv J₁ J₂)
        (gradedBreakpoint_meshCond hμ)).1 idx).2.2.1.trans
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    have hcl_sub : closure (hierParamMesh J₁ J₂ μ idx) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      closure_minimal hsub hcl
    have hcont_cl : ContinuousOn diskParam (closure (hierParamMesh J₁ J₂ μ idx)) :=
      continuousOn_diskParam.mono hcl_sub
    have hcomp_cl : IsCompact (closure (hierParamMesh J₁ J₂ μ idx)) :=
      hcomp.of_isClosed_subset isClosed_closure hcl_sub
    have him_closed : IsClosed (diskParam '' closure (hierParamMesh J₁ J₂ μ idx)) :=
      (hcomp_cl.image_of_continuousOn hcont_cl).isClosed
    exact le_antisymm
      (closure_minimal (Set.image_mono subset_closure) him_closed)
      hcont_cl.image_closure
  simp_rw [hcl_eq]
  rw [← Set.image_iUnion, iUnion_closure_hierParamMesh hJ₁ hJ₂ hμ, diskParam_image_unitSquare]

/-- Total element count of the hierarchical graded mesh `(J₁, J₂)`. -/
def hierMeshCard (J₁ J₂ : ℕ) : ℕ := ∑ j₁ : Fin J₁, hierAngularSubdiv J₁ J₂ j₁
@[simp, grind =] theorem hierMeshCard_apply (J₁ J₂ : ℕ) :
    hierMeshCard J₁ J₂ = ∑ j₁ : Fin J₁, hierAngularSubdiv J₁ J₂ j₁ := by rfl

/-- Equivalence between `hierMeshCard J₁ J₂` and the cardinality of the sigma index type. -/
theorem hierMeshCard_eq_sigma_card (J₁ J₂ : ℕ) :
    hierMeshCard J₁ J₂ = Fintype.card (Σ j₁ : Fin J₁, Fin (hierAngularSubdiv J₁ J₂ j₁)) := by
  simp [hierMeshCard_apply, Fintype.card_sigma]

/-- Total hierarchical element count never exceeds the `J₁ * J₂` tensor-product element count. -/
theorem hierMeshCard_le (J₁ J₂ : ℕ) : hierMeshCard J₁ J₂ ≤ J₁ * J₂ := by
  rw [hierMeshCard_apply]
  calc
    ∑ j₁ : Fin J₁, hierAngularSubdiv J₁ J₂ j₁
        ≤ ∑ _j₁ : Fin J₁, J₂ := Finset.sum_le_sum fun j₁ _ ↦ by
          rw [hierAngularSubdiv_apply]
          exact (Nat.mul_le_mul_left 4 (min_le_right _ _)).trans (Nat.mul_div_le J₂ 4)
    _ = J₁ * J₂ := by simp

/-- Strict element-count reduction `hierMeshCard J₁ J₂ < J₁ * J₂` relative to the tensor-product
mesh whenever `1 ≤ J₁` and `8 ≤ J₂`. -/
theorem hierMeshCard_lt {J₁ J₂ : ℕ} (hJ₁ : 1 ≤ J₁) (hJ₂ : 8 ≤ J₂) :
    hierMeshCard J₁ J₂ < J₁ * J₂ := by
  rw [hierMeshCard_apply]
  have hle : ∀ j₁ ∈ (Finset.univ : Finset (Fin J₁)), hierAngularSubdiv J₁ J₂ j₁ ≤ J₂ :=
    fun j₁ _ ↦ by
      rw [hierAngularSubdiv_apply]
      exact (Nat.mul_le_mul_left 4 (min_le_right _ _)).trans (Nat.mul_div_le J₂ 4)
  have h0 : hierAngularSubdiv J₁ J₂ ⟨0, hJ₁⟩ < J₂ := by
    rw [hierAngularSubdiv_zero hJ₁ (by omega)]
    omega
  calc
    ∑ j₁ : Fin J₁, hierAngularSubdiv J₁ J₂ j₁
        < ∑ _j₁ : Fin J₁, J₂ :=
          Finset.sum_lt_sum hle ⟨⟨0, hJ₁⟩, Finset.mem_univ _, h0⟩
    _ = J₁ * J₂ := by simp

end Papers.arxiv_2402_16589

end
