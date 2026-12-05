module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Fréchet Distance on Curves and Graph Walks

This module develops the metric theory of continuous Fréchet distance `frechetDist` used across
`arXiv:2407.19304`:

* Point-to-segment distance `distPointToSegment` (attainment, nonnegativity, triangle inequality).
* Metric axioms for `frechetDist`: nonnegativity, reflexivity, symmetry, reparameterization
  invariance, and the triangle inequality (proved via strictly monotone perturbations and uniform
  continuity on the compact unit interval).
* Exact segment-to-segment formula `frechetDist (segmentCurve a b) (segmentCurve c d) = max ‖a-c‖
  ‖b-d‖`, curve concatenation, polygonal curve continuity, and walk-append splitting lemmas.
-/

public section

open scoped unitInterval

namespace Papers.arxiv_2407_19304

/-! ### Point-to-segment distance -/

theorem segmentCurve_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : E) (t : unitInterval) :
    segmentCurve p q t ∈ segment ℝ p q := by
  rw [segmentCurve_apply, segment_eq_image_lineMap]
  exact ⟨(t : ℝ), t.2, rfl⟩

theorem mem_segment_iff_exists_unitInterval {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p q x : E} :
    x ∈ segment ℝ p q ↔ ∃ t : unitInterval, segmentCurve p q t = x := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, segmentCurve_apply p q ⟨t, ht⟩⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t : ℝ), t.2, (segmentCurve_apply p q t).symm⟩

theorem continuous_segmentCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q : E) : Continuous (segmentCurve p q) := by
  have h : segmentCurve p q = fun t : unitInterval ↦ (1 - (t : ℝ)) • p + (t : ℝ) • q := by
    ext t
    rw [segmentCurve_apply, AffineMap.lineMap_apply_module]
  rw [h]
  fun_prop

theorem dist_segmentCurve_le_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p q x : E) (t : unitInterval) :
    dist (segmentCurve p q t) x ≤ max (dist p x) (dist q x) := by
  rw [segmentCurve_apply, AffineMap.lineMap_apply_module, dist_eq_norm]
  have hsub : (1 - (t : ℝ)) • p + (t : ℝ) • q - x =
      (1 - (t : ℝ)) • (p - x) + (t : ℝ) • (q - x) := by
    have hx : (1 - (t : ℝ)) • x + (t : ℝ) • x = x := by
      rw [← add_smul]; simp
    rw [smul_sub, smul_sub]
    calc (1 - (t : ℝ)) • p + (t : ℝ) • q - x
        = (1 - (t : ℝ)) • p + (t : ℝ) • q - ((1 - (t : ℝ)) • x + (t : ℝ) • x) := by rw [hx]
      _ = (1 - (t : ℝ)) • p - (1 - (t : ℝ)) • x + ((t : ℝ) • q - (t : ℝ) • x) := by abel
  rw [hsub]
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h2 : 0 ≤ (t : ℝ) := t.2.1
  calc ‖(1 - (t : ℝ)) • (p - x) + (t : ℝ) • (q - x)‖
      ≤ ‖(1 - (t : ℝ)) • (p - x)‖ + ‖(t : ℝ) • (q - x)‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * dist p x + (t : ℝ) * dist q x := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg h1, abs_of_nonneg h2, dist_eq_norm, dist_eq_norm]
    _ ≤ (1 - (t : ℝ)) * max (dist p x) (dist q x) +
          (t : ℝ) * max (dist p x) (dist q x) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max (dist p x) (dist q x) := by ring

theorem distPointToSegment_nonneg (s p q : Point2) : 0 ≤ distPointToSegment s p q := by
  rw [distPointToSegment_eq_sInf]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨x, -, rfl⟩
  exact dist_nonneg

theorem distPointToSegment_le {s p q x : Point2} (hx : x ∈ segment ℝ p q) :
    distPointToSegment s p q ≤ dist s x := by
  rw [distPointToSegment_eq_sInf]
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, -, rfl⟩
  exact dist_nonneg

theorem distPointToSegment_le_left (s p q : Point2) :
    distPointToSegment s p q ≤ dist s p :=
  distPointToSegment_le (left_mem_segment ℝ p q)

theorem distPointToSegment_le_right (s p q : Point2) :
    distPointToSegment s p q ≤ dist s q :=
  distPointToSegment_le (right_mem_segment ℝ p q)

theorem exists_mem_segment_dist_eq (s p q : Point2) :
    ∃ x ∈ segment ℝ p q, dist s x = distPointToSegment s p q := by
  have hne : (segment ℝ p q).Nonempty := ⟨p, left_mem_segment ℝ p q⟩
  have hcomp : IsCompact (segment ℝ p q) := by
    rw [segment_eq_image_lineMap]
    refine isCompact_Icc.image ?_
    have hfun : (AffineMap.lineMap p q : ℝ → Point2) = fun t ↦ (1 - t) • p + t • q :=
      funext fun t ↦ AffineMap.lineMap_apply_module p q t
    rw [hfun]
    fun_prop
  have hcont : ContinuousOn (fun x ↦ dist s x) (segment ℝ p q) :=
    (continuous_const.dist continuous_id).continuousOn
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne hcont
  refine ⟨x, hx, le_antisymm ?_ (distPointToSegment_le hx)⟩
  rw [distPointToSegment_eq_sInf]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hmin hy

theorem distPointToSegment_triangle (s₁ s₂ p q : Point2) :
    distPointToSegment s₁ p q ≤ dist s₁ s₂ + distPointToSegment s₂ p q := by
  obtain ⟨x, hx, hxeq⟩ := exists_mem_segment_dist_eq s₂ p q
  rw [← hxeq]
  exact (distPointToSegment_le hx).trans (dist_triangle s₁ s₂ x)

theorem distPointToSegment_eq_zero_of_mem {s p q : Point2} (hs : s ∈ segment ℝ p q) :
    distPointToSegment s p q = 0 :=
  le_antisymm ((distPointToSegment_le hs).trans_eq (dist_self s)) (distPointToSegment_nonneg s p q)

theorem distPointToSegment_comm (s p q : Point2) :
    distPointToSegment s p q = distPointToSegment s q p := by
  simp only [distPointToSegment_eq_sInf, segment_symm]

/-! ### Core metric properties of continuous Fréchet distance -/

section MetricTheory

variable {E : Type*} [PseudoMetricSpace E]

theorem frechetDist_nonneg (f g : unitInterval → E) : 0 ≤ frechetDist f g := by
  rw [frechetDist_eq_sInf]
  refine Real.sInf_nonneg ?_
  rintro d ⟨hd, -⟩
  exact hd

theorem frechetDist_le_of_reparam {f g : unitInterval → E} {d : ℝ} (hd : 0 ≤ d)
    {α β : unitInterval → unitInterval} (hα : IsReparam α) (hβ : IsReparam β)
    (hdist : ∀ t : unitInterval, dist (f (α t)) (g (β t)) ≤ d) :
    frechetDist f g ≤ d := by
  rw [frechetDist_eq_sInf]
  refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hd, α, β, hα, hβ, hdist⟩

@[simp]
theorem frechetDist_self (f : unitInterval → E) : frechetDist f f = 0 :=
  le_antisymm
    (frechetDist_le_of_reparam le_rfl isReparam_id isReparam_id fun t ↦ by simp)
    (frechetDist_nonneg f f)

theorem frechetDist_comm (f g : unitInterval → E) : frechetDist f g = frechetDist g f := by
  rw [frechetDist_eq_sInf, frechetDist_eq_sInf]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hd, α, β, hα, hβ, h⟩
    exact ⟨hd, β, α, hβ, hα, fun t ↦ by rw [dist_comm]; exact h t⟩
  · rintro ⟨hd, α, β, hα, hβ, h⟩
    exact ⟨hd, β, α, hβ, hα, fun t ↦ by rw [dist_comm]; exact h t⟩

private theorem frechetDist_set_nonempty {f g : unitInterval → E}
    (hf : Continuous f) (hg : Continuous g) :
    { d : ℝ | 0 ≤ d ∧ ∃ α β, IsReparam α ∧ IsReparam β ∧
      ∀ t : unitInterval, dist (f (α t)) (g (β t)) ≤ d }.Nonempty := by
  have hcont : Continuous (fun t : unitInterval ↦ dist (f t) (g t)) := hf.dist hg
  obtain ⟨t₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  exact ⟨dist (f t₀) (g t₀), dist_nonneg, id, id, isReparam_id, isReparam_id,
    fun t ↦ hmax (Set.mem_univ t)⟩

theorem exists_reparam_of_frechetDist_lt {f g : unitInterval → E}
    (hf : Continuous f) (hg : Continuous g) {d : ℝ} (hd : frechetDist f g < d) :
    ∃ α β, IsReparam α ∧ IsReparam β ∧ ∀ t : unitInterval, dist (f (α t)) (g (β t)) ≤ d := by
  rw [frechetDist_eq_sInf] at hd
  obtain ⟨d', ⟨-, α, β, hα, hβ, h'⟩, hd'⟩ :=
    exists_lt_of_csInf_lt (frechetDist_set_nonempty hf hg) hd
  exact ⟨α, β, hα, hβ, fun t ↦ (h' t).trans hd'.le⟩

theorem frechetDist_endpoints_le_left {f g : unitInterval → E}
    (hf : Continuous f) (hg : Continuous g) :
    dist (f 0) (g 0) ≤ frechetDist f g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨α, β, hα, hβ, h⟩ :=
    exists_reparam_of_frechetDist_lt hf hg (lt_add_of_pos_right _ hε)
  have h0 := h 0
  rw [hα.map_zero, hβ.map_zero] at h0
  exact h0

theorem frechetDist_endpoints_le_right {f g : unitInterval → E}
    (hf : Continuous f) (hg : Continuous g) :
    dist (f 1) (g 1) ≤ frechetDist f g := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨α, β, hα, hβ, h⟩ :=
    exists_reparam_of_frechetDist_lt hf hg (lt_add_of_pos_right _ hε)
  have h1 := h 1
  rw [hα.map_one, hβ.map_one] at h1
  exact h1

/-- Perturbing a continuous monotone surjection `α` by `(1 - η) α(t) + η t` yields a strictly
increasing homeomorphism of `[0, 1]` uniformly within `η` of `α`. -/
private theorem exists_strictMono_reparam_close {α : unitInterval → unitInterval}
    (hα : IsReparam α) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (φ : unitInterval ≃ₜ unitInterval),
      StrictMono φ ∧ IsReparam φ ∧ IsReparam φ.symm ∧
      ∀ t : unitInterval, dist (φ t) (α t) ≤ η := by
  let f : unitInterval → unitInterval := fun t ↦
    ⟨(1 - η) * (α t : ℝ) + η * (t : ℝ), by
      constructor
      · nlinarith [(α t).2.1, t.2.1]
      · nlinarith [(α t).2.2, t.2.2]⟩
  have hf_cont : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul (continuous_subtype_val.comp hα.continuous)).add
      (continuous_const.mul continuous_subtype_val)
  have hf_strict : StrictMono f := by
    intro s t hst
    have hst' : (s : ℝ) < (t : ℝ) := hst
    have hαst : (α s : ℝ) ≤ (α t : ℝ) := hα.monotone hst.le
    change (1 - η) * (α s : ℝ) + η * (s : ℝ) < (1 - η) * (α t : ℝ) + η * (t : ℝ)
    nlinarith
  have hf0 : f 0 = 0 := Subtype.ext (by simp [f, hα.map_zero])
  have hf1 : f 1 = 1 := Subtype.ext (by simp [f, hα.map_one])
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : y ∈ Set.Icc (f 0) (f 1) := by rw [hf0, hf1]; exact ⟨y.2.1, y.2.2⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
      hf_cont.continuousOn hy
    exact ⟨t, ht⟩
  let e : unitInterval ≃ unitInterval := Equiv.ofBijective f ⟨hf_strict.injective, hf_surj⟩
  let φ : unitInterval ≃ₜ unitInterval :=
    hf_cont.homeoOfEquivCompactToT2 (f := e)
  have hφ_apply : ∀ t, φ t = f t := fun _ ↦ rfl
  have hφ_strict : StrictMono φ := hf_strict
  have hφ_symm_mono : Monotone φ.symm := by
    intro x y hxy
    by_contra hlt
    push Not at hlt
    have := hφ_strict hlt
    rw [φ.apply_symm_apply, φ.apply_symm_apply] at this
    exact not_lt_of_ge hxy this
  have hφ_symm0 : φ.symm 0 = 0 := by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ_apply, hf0]
  have hφ_symm1 : φ.symm 1 = 1 := by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ_apply, hf1]
  refine ⟨φ, hφ_strict, ⟨φ.continuous, hφ_strict.monotone, hf0, hf1⟩,
    ⟨φ.symm.continuous, hφ_symm_mono, hφ_symm0, hφ_symm1⟩, fun t ↦ ?_⟩
  rw [hφ_apply, Subtype.dist_eq, Real.dist_eq]
  change |(1 - η) * (α t : ℝ) + η * (t : ℝ) - (α t : ℝ)| ≤ η
  have hdiff : (1 - η) * (α t : ℝ) + η * (t : ℝ) - (α t : ℝ) = η * ((t : ℝ) - (α t : ℝ)) := by ring
  rw [hdiff, abs_mul, abs_of_pos hη0]
  have habs : |(t : ℝ) - (α t : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [t.2.1, t.2.2, (α t).2.1, (α t).2.2]
  nlinarith

/-- Triangle inequality for continuous Fréchet distance on continuous curves. -/
theorem frechetDist_triangle {f g h : unitInterval → E}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    frechetDist f h ≤ frechetDist f g + frechetDist g h := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨α₁, β₁, hα₁, hβ₁, h1⟩ :=
    exists_reparam_of_frechetDist_lt hf hg (lt_add_of_pos_right _ hε4)
  obtain ⟨α₂, β₂, hα₂, hβ₂, h2⟩ :=
    exists_reparam_of_frechetDist_lt hg hh (lt_add_of_pos_right _ hε4)
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous hg
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 4) hε4
  set η : ℝ := min (δ / 2) (1 / 2)
  have hηpos : 0 < η := lt_min (half_pos hδpos) (by norm_num)
  have hηlt1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hηltδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  obtain ⟨φ₁, -, hφ₁, -, hclose₁⟩ := exists_strictMono_reparam_close hβ₁ hηpos hηlt1
  obtain ⟨φ₂, -, -, hφ₂_symm, hclose₂⟩ := exists_strictMono_reparam_close hα₂ hηpos hηlt1
  let rho : unitInterval → unitInterval := φ₂.symm ∘ φ₁
  have hrho : IsReparam rho := hφ₂_symm.comp hφ₁
  have hbound : 0 ≤ frechetDist f g + frechetDist g h + ε := by
    linarith [frechetDist_nonneg f g, frechetDist_nonneg g h]
  refine frechetDist_le_of_reparam hbound hα₁ (hβ₂.comp hrho) fun t ↦ ?_
  have hd1 : dist (g (φ₁ t)) (g (β₁ t)) < ε / 4 :=
    hδ (lt_of_le_of_lt (hclose₁ t) hηltδ)
  have hd2 : dist (g (φ₂ (rho t))) (g (α₂ (rho t))) < ε / 4 :=
    hδ (lt_of_le_of_lt (hclose₂ (rho t)) hηltδ)
  have heq : φ₂ (rho t) = φ₁ t := φ₂.apply_symm_apply (φ₁ t)
  rw [heq] at hd2
  have htri1 := dist_triangle (f (α₁ t)) (g (β₁ t)) (h (β₂ (rho t)))
  have htri2 := dist_triangle (g (β₁ t)) (g (φ₁ t)) (h (β₂ (rho t)))
  have htri3 := dist_triangle (g (φ₁ t)) (g (α₂ (rho t))) (h (β₂ (rho t)))
  rw [dist_comm (g (β₁ t)) (g (φ₁ t))] at htri2
  have h1t := h1 t
  have h2t := h2 (rho t)
  change dist (f (α₁ t)) (h (β₂ (rho t))) ≤ frechetDist f g + frechetDist g h + ε
  linarith

theorem frechetDist_comp_reparam_self {f : unitInterval → E} {α : unitInterval → unitInterval}
    (hα : IsReparam α) : frechetDist (f ∘ α) f = 0 :=
  le_antisymm
    (frechetDist_le_of_reparam le_rfl isReparam_id hα fun t ↦ by simp)
    (frechetDist_nonneg _ _)

theorem frechetDist_reparam_left {f g : unitInterval → E} {α : unitInterval → unitInterval}
    (hf : Continuous f) (hg : Continuous g) (hα : IsReparam α) :
    frechetDist (f ∘ α) g = frechetDist f g := by
  refine le_antisymm ?_ ?_
  · calc frechetDist (f ∘ α) g
        ≤ frechetDist (f ∘ α) f + frechetDist f g :=
          frechetDist_triangle (hf.comp hα.continuous) hf hg
      _ = frechetDist f g := by rw [frechetDist_comp_reparam_self hα, zero_add]
  · calc frechetDist f g
        ≤ frechetDist f (f ∘ α) + frechetDist (f ∘ α) g :=
          frechetDist_triangle hf (hf.comp hα.continuous) hg
      _ = frechetDist (f ∘ α) g := by
          rw [frechetDist_comm, frechetDist_comp_reparam_self hα, zero_add]

theorem frechetDist_reparam_right {f g : unitInterval → E} {β : unitInterval → unitInterval}
    (hf : Continuous f) (hg : Continuous g) (hβ : IsReparam β) :
    frechetDist f (g ∘ β) = frechetDist f g := by
  rw [frechetDist_comm, frechetDist_reparam_left hg hf hβ, frechetDist_comm]

end MetricTheory

/-! ### Exact segment-to-segment Fréchet distance -/

theorem frechetDist_segmentCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b c d : E) :
    frechetDist (segmentCurve a b) (segmentCurve c d) = max (dist a c) (dist b d) := by
  refine le_antisymm ?_ ?_
  · refine frechetDist_le_of_reparam (le_trans dist_nonneg (le_max_left _ _))
      isReparam_id isReparam_id fun t ↦ ?_
    rw [id_eq, segmentCurve_apply, segmentCurve_apply,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, dist_eq_norm]
    have hsub :
        ((1 - (t : ℝ)) • a + (t : ℝ) • b) - ((1 - (t : ℝ)) • c + (t : ℝ) • d) =
        (1 - (t : ℝ)) • (a - c) + (t : ℝ) • (b - d) := by
      rw [smul_sub, smul_sub]
      abel
    rw [hsub]
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have h2 : 0 ≤ (t : ℝ) := t.2.1
    calc ‖(1 - (t : ℝ)) • (a - c) + (t : ℝ) • (b - d)‖
        ≤ ‖(1 - (t : ℝ)) • (a - c)‖ + ‖(t : ℝ) • (b - d)‖ := norm_add_le _ _
      _ = (1 - (t : ℝ)) * dist a c + (t : ℝ) * dist b d := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1, abs_of_nonneg h2, dist_eq_norm, dist_eq_norm]
      _ ≤ (1 - (t : ℝ)) * max (dist a c) (dist b d) +
            (t : ℝ) * max (dist a c) (dist b d) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max (dist a c) (dist b d) := by ring
  · refine max_le ?_ ?_
    · simpa using frechetDist_endpoints_le_left (continuous_segmentCurve a b)
        (continuous_segmentCurve c d)
    · simpa using frechetDist_endpoints_le_right (continuous_segmentCurve a b)
        (continuous_segmentCurve c d)

/-! ### Curve concatenation and splitting -/

/-- Concatenation of two curves `f₁, f₂ : [0, 1] → E` at parameter `1/2`. -/
noncomputable def concatCurve {E : Type*} (f₁ f₂ : unitInterval → E) (t : unitInterval) : E :=
  if h : (t : ℝ) ≤ 1 / 2 then
    f₁ ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
  else
    f₂ ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩

theorem concatCurve_of_le_half {E : Type*} (f₁ f₂ : unitInterval → E) {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2) :
    concatCurve f₁ f₂ t = f₁ ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ := by
  simp only [concatCurve, ht, ↓reduceDIte]

theorem concatCurve_of_half_le {E : Type*} {f₁ f₂ : unitInterval → E}
    (hmatch : f₁ 1 = f₂ 0) {t : unitInterval} (ht : 1 / 2 ≤ (t : ℝ)) :
    concatCurve f₁ f₂ t = f₂ ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ := by
  by_cases hle : (t : ℝ) ≤ 1 / 2
  · have hhalf : (t : ℝ) = 1 / 2 := le_antisymm hle ht
    rw [concatCurve_of_le_half _ _ hle]
    have h1 : (⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩ : unitInterval) = 1 :=
      Subtype.ext (by change 2 * (t : ℝ) = 1; linarith)
    have h0 : (⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩ : unitInterval) = 0 :=
      Subtype.ext (by change 2 * (t : ℝ) - 1 = 0; linarith)
    rw [h1, h0, hmatch]
  · simp only [concatCurve, hle, ↓reduceDIte]

@[simp]
theorem concatCurve_zero {E : Type*} (f₁ f₂ : unitInterval → E) :
    concatCurve f₁ f₂ 0 = f₁ 0 := by
  rw [concatCurve_of_le_half _ _ (by norm_num)]
  congr 1; exact Subtype.ext (by simp)

@[simp]
theorem concatCurve_one {E : Type*} (f₁ f₂ : unitInterval → E) :
    concatCurve f₁ f₂ 1 = f₂ 1 := by
  have h : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  simp only [concatCurve, h, ↓reduceDIte]
  congr 1; exact Subtype.ext (by norm_num)

theorem continuous_concatCurve {E : Type*} [TopologicalSpace E]
    {f₁ f₂ : unitInterval → E} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hmatch : f₁ 1 = f₂ 0) : Continuous (concatCurve f₁ f₂) := by
  let S₁ : Set unitInterval := { t | (t : ℝ) ≤ 1 / 2 }
  let S₂ : Set unitInterval := { t | 1 / 2 ≤ (t : ℝ) }
  have hclosed₁ : IsClosed S₁ := isClosed_le continuous_subtype_val continuous_const
  have hclosed₂ : IsClosed S₂ := isClosed_le continuous_const continuous_subtype_val
  have hunion : S₁ ∪ S₂ = Set.univ := by
    ext t; simp [S₁, S₂, le_total]
  have h1 : ContinuousOn (concatCurve f₁ f₂) S₁ := by
    refine ContinuousOn.congr (f := fun t : unitInterval ↦
      f₁ ⟨min (2 * (t : ℝ)) 1, ⟨le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩⟩)
      ?_ (fun t ht ↦ ?_)
    · exact (hf₁.comp (Continuous.subtype_mk
        ((continuous_const.mul continuous_subtype_val).min continuous_const) _)).continuousOn
    · rw [concatCurve_of_le_half _ _ ht]
      congr 1; exact Subtype.ext (min_eq_left (by linarith [show (t : ℝ) ≤ 1 / 2 from ht])).symm
  have h2 : ContinuousOn (concatCurve f₁ f₂) S₂ := by
    refine ContinuousOn.congr (f := fun t : unitInterval ↦
      f₂ ⟨max (2 * (t : ℝ) - 1) 0,
        ⟨le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩⟩)
      ?_ (fun t ht ↦ ?_)
    · exact (hf₂.comp (Continuous.subtype_mk
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
          continuous_const) _)).continuousOn
    · rw [concatCurve_of_half_le hmatch ht]
      congr 1; exact Subtype.ext (max_eq_left (by linarith [show 1 / 2 ≤ (t : ℝ) from ht])).symm
  rw [← continuousOn_univ, ← hunion]
  exact h1.union_of_isClosed h2 hclosed₁ hclosed₂

/-- Piecewise-linear reparameterization mapping `[0, 1/2]` onto `[0, r]` and `[1/2, 1]` onto
`[r, 1]`. -/
noncomputable def splitReparam (r : unitInterval) (t : unitInterval) : unitInterval :=
  if h : (t : ℝ) ≤ 1 / 2 then
    ⟨2 * (t : ℝ) * (r : ℝ), by
      constructor
      · nlinarith [t.2.1, r.2.1]
      · nlinarith [t.2.1, r.2.1, r.2.2]⟩
  else
    ⟨(r : ℝ) + (2 * (t : ℝ) - 1) * (1 - (r : ℝ)), by
      constructor
      · nlinarith [r.2.1, r.2.2]
      · nlinarith [t.2.2, r.2.1, r.2.2]⟩

theorem isReparam_splitReparam (r : unitInterval) : IsReparam (splitReparam r) := by
  let g₁ : unitInterval → unitInterval := fun s ↦
    ⟨(s : ℝ) * (r : ℝ), ⟨mul_nonneg s.2.1 r.2.1, by nlinarith [s.2.1, s.2.2, r.2.1, r.2.2]⟩⟩
  let g₂ : unitInterval → unitInterval := fun s ↦
    ⟨(r : ℝ) + (s : ℝ) * (1 - (r : ℝ)),
      ⟨by nlinarith [s.2.1, r.2.1, r.2.2], by nlinarith [s.2.2, r.2.1, r.2.2]⟩⟩
  have hmatch : g₁ 1 = g₂ 0 := Subtype.ext (by simp [g₁, g₂])
  have heq : splitReparam r = concatCurve g₁ g₂ := by
    ext t
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [splitReparam, ht, ↓reduceDIte, concatCurve_of_le_half _ _ ht, g₁]
    · simp only [splitReparam, ht, ↓reduceDIte,
        concatCurve_of_half_le hmatch (le_of_not_ge ht), g₂]
  have hcont : Continuous (splitReparam r) := by
    rw [heq]
    refine continuous_concatCurve ?_ ?_ hmatch
    · exact Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
    · exact Continuous.subtype_mk
        (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
  have hmono : Monotone (splitReparam r) := by
    intro a b hab
    have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    by_cases ha : (a : ℝ) ≤ 1 / 2 <;> by_cases hb : (b : ℝ) ≤ 1 / 2
    · simp only [splitReparam, ha, hb, ↓reduceDIte]
      change 2 * (a : ℝ) * (r : ℝ) ≤ 2 * (b : ℝ) * (r : ℝ)
      nlinarith [r.2.1]
    · simp only [splitReparam, ha, hb, ↓reduceDIte]
      change 2 * (a : ℝ) * (r : ℝ) ≤ (r : ℝ) + (2 * (b : ℝ) - 1) * (1 - (r : ℝ))
      nlinarith [r.2.1, r.2.2]
    · exfalso; linarith
    · simp only [splitReparam, ha, hb, ↓reduceDIte]
      change (r : ℝ) + (2 * (a : ℝ) - 1) * (1 - (r : ℝ)) ≤
        (r : ℝ) + (2 * (b : ℝ) - 1) * (1 - (r : ℝ))
      nlinarith [r.2.2]
  have h0 : splitReparam r 0 = 0 := Subtype.ext (by
    have hle : (0 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [splitReparam, Set.Icc.coe_zero, hle, ↓reduceDIte]; ring)
  have h1 : splitReparam r 1 = 1 := Subtype.ext (by
    have hnot : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [splitReparam, Set.Icc.coe_one, hnot, ↓reduceDIte]; ring)
  exact ⟨hcont, hmono, h0, h1⟩

/-- Gluing two reparameterizations `α₁, α₂` on `[0, 1/2]` and `[1/2, 1]` yields a
reparameterization of `[0, 1]` via `concatCurve`. -/
noncomputable def concatReparam (α₁ α₂ : unitInterval → unitInterval) :
    unitInterval → unitInterval :=
  concatCurve
    (fun s ↦ ⟨(α₁ s : ℝ) / 2, ⟨by linarith [(α₁ s).2.1], by linarith [(α₁ s).2.2]⟩⟩)
    (fun s ↦ ⟨1 / 2 + (α₂ s : ℝ) / 2, ⟨by linarith [(α₂ s).2.1], by linarith [(α₂ s).2.2]⟩⟩)

theorem isReparam_concatReparam {α₁ α₂ : unitInterval → unitInterval}
    (h₁ : IsReparam α₁) (h₂ : IsReparam α₂) : IsReparam (concatReparam α₁ α₂) := by
  let g₁ : unitInterval → unitInterval :=
    fun s ↦ ⟨(α₁ s : ℝ) / 2, ⟨by linarith [(α₁ s).2.1], by linarith [(α₁ s).2.2]⟩⟩
  let g₂ : unitInterval → unitInterval :=
    fun s ↦ ⟨1 / 2 + (α₂ s : ℝ) / 2, ⟨by linarith [(α₂ s).2.1], by linarith [(α₂ s).2.2]⟩⟩
  have hmatch : g₁ 1 = g₂ 0 := Subtype.ext (by simp [g₁, g₂, h₁.map_one, h₂.map_zero])
  have hcont : Continuous (concatReparam α₁ α₂) := by
    refine continuous_concatCurve ?_ ?_ hmatch
    · exact Continuous.subtype_mk ((continuous_subtype_val.comp h₁.continuous).div_const 2) _
    · exact Continuous.subtype_mk
        (continuous_const.add ((continuous_subtype_val.comp h₂.continuous).div_const 2)) _
  have hmono : Monotone (concatReparam α₁ α₂) := by
    intro a b hab
    have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    by_cases ha : (a : ℝ) ≤ 1 / 2 <;> by_cases hb : (b : ℝ) ≤ 1 / 2
    · rw [concatReparam, concatCurve_of_le_half _ _ ha, concatCurve_of_le_half _ _ hb]
      change (α₁ _ : ℝ) / 2 ≤ (α₁ _ : ℝ) / 2
      have hle : (⟨2 * (a : ℝ), by constructor <;> linarith [a.2.1]⟩ : unitInterval) ≤
          ⟨2 * (b : ℝ), by constructor <;> linarith [b.2.1]⟩ := by
        change 2 * (a : ℝ) ≤ 2 * (b : ℝ); linarith
      linarith [show (α₁ _ : ℝ) ≤ (α₁ _ : ℝ) from h₁.monotone hle]
    · rw [concatReparam, concatCurve_of_le_half _ _ ha,
        concatCurve_of_half_le hmatch (le_of_not_ge hb)]
      let a' : unitInterval := ⟨2 * (a : ℝ), by constructor <;> linarith [a.2.1]⟩
      let b' : unitInterval := ⟨2 * (b : ℝ) - 1, by constructor <;> linarith [b.2.2]⟩
      change (α₁ a' : ℝ) / 2 ≤ 1 / 2 + (α₂ b' : ℝ) / 2
      linarith [(α₁ a').2.2, (α₂ b').2.1]
    · exfalso; linarith
    · rw [concatReparam, concatCurve_of_half_le hmatch (le_of_not_ge ha),
        concatCurve_of_half_le hmatch (le_of_not_ge hb)]
      change 1 / 2 + (α₂ _ : ℝ) / 2 ≤ 1 / 2 + (α₂ _ : ℝ) / 2
      have hle : (⟨2 * (a : ℝ) - 1, by constructor <;> linarith [a.2.2]⟩ : unitInterval) ≤
          ⟨2 * (b : ℝ) - 1, by constructor <;> linarith [b.2.2]⟩ := by
        change 2 * (a : ℝ) - 1 ≤ 2 * (b : ℝ) - 1; linarith
      linarith [show (α₂ _ : ℝ) ≤ (α₂ _ : ℝ) from h₂.monotone hle]
  have h0 : concatReparam α₁ α₂ 0 = 0 := by
    rw [concatReparam, concatCurve_zero]
    apply Subtype.ext; simp [h₁.map_zero]
  have h1 : concatReparam α₁ α₂ 1 = 1 := by
    rw [concatReparam, concatCurve_one]
    apply Subtype.ext; simp [h₂.map_one]; ring
  exact ⟨hcont, hmono, h0, h1⟩

theorem frechetDist_concat_le {E : Type*} [PseudoMetricSpace E]
    {f₁ f₂ g₁ g₂ : unitInterval → E}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hf : f₁ 1 = f₂ 0) (hg : g₁ 1 = g₂ 0) :
    frechetDist (concatCurve f₁ f₂) (concatCurve g₁ g₂) ≤
      max (frechetDist f₁ g₁) (frechetDist f₂ g₂) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set M := max (frechetDist f₁ g₁) (frechetDist f₂ g₂)
  obtain ⟨α₁, β₁, hα₁, hβ₁, h1⟩ := exists_reparam_of_frechetDist_lt hf₁ hg₁
    (lt_of_le_of_lt (le_max_left _ _) (lt_add_of_pos_right M hε))
  obtain ⟨α₂, β₂, hα₂, hβ₂, h2⟩ := exists_reparam_of_frechetDist_lt hf₂ hg₂
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_of_pos_right M hε))
  have hM0 : 0 ≤ M + ε := by
    have hnn := frechetDist_nonneg f₁ g₁
    have hle := le_max_left (frechetDist f₁ g₁) (frechetDist f₂ g₂)
    linarith
  refine frechetDist_le_of_reparam hM0 (isReparam_concatReparam hα₁ hα₂)
    (isReparam_concatReparam hβ₁ hβ₂) fun t ↦ ?_
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · let u : unitInterval := ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
    have hA : concatReparam α₁ α₂ t =
        ⟨(α₁ u : ℝ) / 2, ⟨by linarith [(α₁ u).2.1], by linarith [(α₁ u).2.2]⟩⟩ := by
      rw [concatReparam, concatCurve_of_le_half _ _ ht]
    have hB : concatReparam β₁ β₂ t =
        ⟨(β₁ u : ℝ) / 2, ⟨by linarith [(β₁ u).2.1], by linarith [(β₁ u).2.2]⟩⟩ := by
      rw [concatReparam, concatCurve_of_le_half _ _ ht]
    rw [hA, hB]
    have hAle : (α₁ u : ℝ) / 2 ≤ 1 / 2 := by linarith [(α₁ u).2.2]
    have hBle : (β₁ u : ℝ) / 2 ≤ 1 / 2 := by linarith [(β₁ u).2.2]
    rw [concatCurve_of_le_half f₁ f₂ hAle, concatCurve_of_le_half g₁ g₂ hBle]
    have hA' : (⟨2 * ((α₁ u : ℝ) / 2), by constructor <;> linarith [(α₁ u).2.1]⟩ : unitInterval) =
        α₁ u := Subtype.ext (by ring)
    have hB' : (⟨2 * ((β₁ u : ℝ) / 2), by constructor <;> linarith [(β₁ u).2.1]⟩ : unitInterval) =
        β₁ u := Subtype.ext (by ring)
    rw [hA', hB']
    exact h1 u
  · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
    let u : unitInterval := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩
    have hmatchα : (⟨(α₁ 1 : ℝ) / 2, ⟨by linarith [(α₁ 1).2.1], by linarith [(α₁ 1).2.2]⟩⟩ :
        unitInterval) =
        ⟨1 / 2 + (α₂ 0 : ℝ) / 2, ⟨by linarith [(α₂ 0).2.1], by linarith [(α₂ 0).2.2]⟩⟩ :=
      Subtype.ext (by simp [hα₁.map_one, hα₂.map_zero])
    have hmatchβ : (⟨(β₁ 1 : ℝ) / 2, ⟨by linarith [(β₁ 1).2.1], by linarith [(β₁ 1).2.2]⟩⟩ :
        unitInterval) =
        ⟨1 / 2 + (β₂ 0 : ℝ) / 2, ⟨by linarith [(β₂ 0).2.1], by linarith [(β₂ 0).2.2]⟩⟩ :=
      Subtype.ext (by simp [hβ₁.map_one, hβ₂.map_zero])
    have hA : concatReparam α₁ α₂ t =
        ⟨1 / 2 + (α₂ u : ℝ) / 2, ⟨by linarith [(α₂ u).2.1], by linarith [(α₂ u).2.2]⟩⟩ := by
      rw [concatReparam, concatCurve_of_half_le hmatchα ht']
    have hB : concatReparam β₁ β₂ t =
        ⟨1 / 2 + (β₂ u : ℝ) / 2, ⟨by linarith [(β₂ u).2.1], by linarith [(β₂ u).2.2]⟩⟩ := by
      rw [concatReparam, concatCurve_of_half_le hmatchβ ht']
    rw [hA, hB]
    have hAge : 1 / 2 ≤ 1 / 2 + (α₂ u : ℝ) / 2 := by linarith [(α₂ u).2.1]
    have hBge : 1 / 2 ≤ 1 / 2 + (β₂ u : ℝ) / 2 := by linarith [(β₂ u).2.1]
    rw [concatCurve_of_half_le hf hAge, concatCurve_of_half_le hg hBge]
    have hA' : (⟨2 * (1 / 2 + (α₂ u : ℝ) / 2) - 1,
        by constructor <;> linarith [(α₂ u).2.2]⟩ : unitInterval) = α₂ u :=
      Subtype.ext (by ring)
    have hB' : (⟨2 * (1 / 2 + (β₂ u : ℝ) / 2) - 1,
        by constructor <;> linarith [(β₂ u).2.2]⟩ : unitInterval) = β₂ u :=
      Subtype.ext (by ring)
    rw [hA', hB']
    exact h2 u

theorem segmentCurve_comp_splitReparam {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p q : E) (r : unitInterval) :
    segmentCurve p q ∘ splitReparam r =
      concatCurve (segmentCurve p (segmentCurve p q r)) (segmentCurve (segmentCurve p q r) q) := by
  ext t
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [Function.comp_apply, concatCurve_of_le_half _ _ ht]
    simp only [splitReparam, ht, ↓reduceDIte, segmentCurve_apply, AffineMap.lineMap_apply_module]
    rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 1; congr 1; ring
  · have hmatch : segmentCurve p (segmentCurve p q r) 1 =
        segmentCurve (segmentCurve p q r) q 0 := by simp
    rw [Function.comp_apply, concatCurve_of_half_le hmatch (le_of_not_ge ht)]
    simp only [splitReparam, ht, ↓reduceDIte, segmentCurve_apply, AffineMap.lineMap_apply_module]
    rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
    congr 1
    · congr 1; ring
    · congr 1; ring

theorem frechetDist_concat_segment_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : unitInterval → E} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hf : f₁ 1 = f₂ 0) (p q : E) {x : E} (hx : x ∈ segment ℝ p q) :
    frechetDist (concatCurve f₁ f₂) (segmentCurve p q) ≤
      max (frechetDist f₁ (segmentCurve p x)) (frechetDist f₂ (segmentCurve x q)) := by
  obtain ⟨r, rfl⟩ := mem_segment_iff_exists_unitInterval.mp hx
  rw [← frechetDist_reparam_right (continuous_concatCurve hf₁ hf₂ hf)
    (continuous_segmentCurve p q) (isReparam_splitReparam r),
    segmentCurve_comp_splitReparam]
  exact frechetDist_concat_le hf₁ hf₂ (continuous_segmentCurve _ _)
    (continuous_segmentCurve _ _) hf (by simp)

/-! ### Polygonal curves and walk curves -/

namespace PolygonalCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eval_zero (Q : PolygonalCurve E) :
    Q.eval 0 = Q.vert ⟨0, Nat.zero_lt_succ _⟩ := by
  by_cases h : Q.numSegs = 0
  · exact Q.eval_of_numSegs_zero h 0
  · rw [Q.eval_of_numSegs_ne_zero h 0]
    simp

theorem eval_one (Q : PolygonalCurve E) :
    Q.eval 1 = Q.vert ⟨Q.numSegs, Nat.lt_succ_self _⟩ := by
  by_cases h : Q.numSegs = 0
  · rw [Q.eval_of_numSegs_zero h 1]
    congr 1; exact Fin.ext h.symm
  · rw [Q.eval_of_numSegs_ne_zero h 1]
    simp only [Set.Icc.coe_one, one_mul, Nat.floor_natCast]
    have hmin : min Q.numSegs (Q.numSegs - 1) = Q.numSegs - 1 := Nat.min_eq_right (Nat.sub_le _ _)
    have hsub : (Q.numSegs : ℝ) - ((Q.numSegs - 1 : ℕ) : ℝ) = 1 := by
      have h1 : 1 ≤ Q.numSegs := Nat.pos_of_ne_zero h
      rw [Nat.cast_sub h1, Nat.cast_one]; ring
    have hidx : Q.numSegs - 1 + 1 = Q.numSegs := Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
    simp only [hmin, hsub, AffineMap.lineMap_apply_one]
    congr 1; exact Fin.ext hidx

theorem ofSegment_eval (p q : E) :
    (PolygonalCurve.ofSegment p q).eval = segmentCurve p q := by
  ext t
  rw [PolygonalCurve.eval_of_numSegs_ne_zero _ (by simp), segmentCurve_apply]
  have hv0 : (PolygonalCurve.ofSegment p q).vert ⟨0, by simp⟩ = p := rfl
  have hv1 : (PolygonalCurve.ofSegment p q).vert ⟨1, by simp⟩ = q := rfl
  simp only [PolygonalCurve.ofSegment_numSegs, Nat.sub_self, min_zero, Nat.cast_one, mul_one,
    Nat.cast_zero, sub_zero, zero_add]
  rw [hv0, hv1]

/-- Value of `Q.eval` on the `j`-th subinterval `[j / m, (j + 1) / m]`. -/
theorem eval_on_seg (Q : PolygonalCurve E) (hm : Q.numSegs ≠ 0)
    {j : ℕ} (hj : j < Q.numSegs) {t : unitInterval}
    (hlo : (j : ℝ) ≤ (t : ℝ) * (Q.numSegs : ℝ))
    (hhi : (t : ℝ) * (Q.numSegs : ℝ) ≤ ((j + 1 : ℕ) : ℝ)) :
    Q.eval t = AffineMap.lineMap (Q.vert ⟨j, Nat.lt_succ_of_lt hj⟩)
      (Q.vert ⟨j + 1, Nat.succ_lt_succ hj⟩) ((t : ℝ) * (Q.numSegs : ℝ) - (j : ℝ)) := by
  rw [Q.eval_of_numSegs_ne_zero hm t]
  set s := (t : ℝ) * (Q.numSegs : ℝ)
  by_cases hlt : s < ((j + 1 : ℕ) : ℝ)
  · have hfl : Nat.floor s = j := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hlo)]
      exact ⟨hlo, by simpa using hlt⟩
    have hmin : min (Nat.floor s) (Q.numSegs - 1) = j := by
      rw [hfl, min_eq_left]; omega
    simp only [hmin]
  · have heq : s = ((j + 1 : ℕ) : ℝ) := le_antisymm hhi (le_of_not_gt hlt)
    have hfl : Nat.floor s = j + 1 := by rw [heq, Nat.floor_natCast]
    by_cases hlast : j + 1 = Q.numSegs
    · have hmin : min (Nat.floor s) (Q.numSegs - 1) = j := by
        rw [hfl]; omega
      simp only [hmin]
    · have hj1 : j + 1 < Q.numSegs := lt_of_le_of_ne (Nat.succ_le_of_lt hj) hlast
      have hmin : min (Nat.floor s) (Q.numSegs - 1) = j + 1 := by
        rw [hfl, min_eq_left]; omega
      have hfrac0 : s - ((j + 1 : ℕ) : ℝ) = 0 := by linarith
      have hfrac1 : s - (j : ℝ) = 1 := by
        rw [heq, Nat.cast_add, Nat.cast_one]; ring
      simp only [hmin, hfrac0, hfrac1, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]

theorem eval_vertex_param (Q : PolygonalCurve E) (hm : Q.numSegs ≠ 0)
    (j : Fin (Q.numSegs + 1)) :
    Q.eval ⟨(j.1 : ℝ) / (Q.numSegs : ℝ), by
      have hmpos : (0 : ℝ) < Q.numSegs := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      refine ⟨div_nonneg (Nat.cast_nonneg _) hmpos.le, (div_le_one hmpos).mpr ?_⟩
      exact_mod_cast Nat.le_of_lt_succ j.2⟩ = Q.vert j := by
  have hmpos : (0 : ℝ) < Q.numSegs := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  by_cases hj : j.1 < Q.numSegs
  · rw [Q.eval_on_seg hm hj (by rw [div_mul_cancel₀ _ hmpos.ne'])
      (by rw [div_mul_cancel₀ _ hmpos.ne']; exact_mod_cast Nat.le_succ j.1)]
    rw [div_mul_cancel₀ _ hmpos.ne', sub_self, AffineMap.lineMap_apply_zero]
  · have hjeq : j.1 = Q.numSegs := by omega
    have ht1 : (⟨(j.1 : ℝ) / (Q.numSegs : ℝ), by
        refine ⟨div_nonneg (Nat.cast_nonneg _) hmpos.le, (div_le_one hmpos).mpr ?_⟩
        exact_mod_cast Nat.le_of_lt_succ j.2⟩ : unitInterval) = 1 := by
      apply Subtype.ext; change (j.1 : ℝ) / (Q.numSegs : ℝ) = 1
      rw [hjeq, div_self hmpos.ne']
    rw [ht1, Q.eval_one]
    congr 1; exact Fin.ext hjeq.symm

theorem continuous_eval (Q : PolygonalCurve E) : Continuous Q.eval := by
  by_cases hm : Q.numSegs = 0
  · have hfun : Q.eval = fun _ ↦ Q.vert ⟨0, Nat.zero_lt_succ _⟩ :=
      funext fun t ↦ Q.eval_of_numSegs_zero hm t
    rw [hfun]; exact continuous_const
  · let S : Fin Q.numSegs → Set unitInterval := fun j ↦
      { t | (j.1 : ℝ) ≤ (t : ℝ) * (Q.numSegs : ℝ) ∧
        (t : ℝ) * (Q.numSegs : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) }
    have hclosed : ∀ j, IsClosed (S j) := fun j ↦
      (isClosed_le continuous_const (continuous_subtype_val.mul continuous_const)).inter
        (isClosed_le (continuous_subtype_val.mul continuous_const) continuous_const)
    have hcontOn : ∀ j, ContinuousOn Q.eval (S j) := fun j ↦ by
      refine ContinuousOn.congr (f := fun t : unitInterval ↦
        (1 - ((t : ℝ) * (Q.numSegs : ℝ) - (j.1 : ℝ))) • Q.vert ⟨j.1, Nat.lt_succ_of_lt j.2⟩ +
          ((t : ℝ) * (Q.numSegs : ℝ) - (j.1 : ℝ)) • Q.vert ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
        (by fun_prop) (fun t ht ↦ ?_)
      rw [Q.eval_on_seg hm j.2 ht.1 ht.2, AffineMap.lineMap_apply_module]
    have hcover : (⋃ j : Fin Q.numSegs, S j) = Set.univ := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      set s := (t : ℝ) * (Q.numSegs : ℝ)
      have hs0 : 0 ≤ s := mul_nonneg t.2.1 (Nat.cast_nonneg _)
      have hsm : s ≤ Q.numSegs := by
        simpa using mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg Q.numSegs)
      set j := min (Nat.floor s) (Q.numSegs - 1)
      have hj : j < Q.numSegs := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt hm)
      refine ⟨⟨j, hj⟩, ?_, ?_⟩
      · exact le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _)) (Nat.floor_le hs0)
      · dsimp only
        by_cases hfl : Nat.floor s ≤ Q.numSegs - 1
        · have hj' : j = Nat.floor s := Nat.min_eq_left hfl
          rw [hj', Nat.cast_add, Nat.cast_one]
          exact (Nat.lt_floor_add_one s).le
        · have hj' : j = Q.numSegs - 1 := Nat.min_eq_right (by omega)
          rw [hj', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)]
          exact hsm
    rw [← continuousOn_univ, ← hcover]
    have hfin : ∀ (A : Finset (Fin Q.numSegs)),
        ContinuousOn Q.eval (⋃ j ∈ A, S j) ∧ IsClosed (⋃ j ∈ A, S j) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | @insert a B _ ih =>
        rw [Finset.set_biUnion_insert]
        exact ⟨(hcontOn a).union_of_isClosed ih.1 (hclosed a) ih.2, (hclosed a).union ih.2⟩
    have huniv : (⋃ j : Fin Q.numSegs, S j) = ⋃ j ∈ (Finset.univ : Finset (Fin Q.numSegs)), S j :=
      by simp
    rw [huniv]
    exact (hfin Finset.univ).1

end PolygonalCurve

theorem ofWalk_eval_zero {V : Type*} (P : GeometricGraph V) {u v : V} (π : P.graph.Walk u v) :
    (PolygonalCurve.ofWalk P π).eval 0 = P.pos u := by
  rw [PolygonalCurve.eval_zero]
  change P.pos (π.getVert 0) = P.pos u
  simp

theorem ofWalk_eval_one {V : Type*} (P : GeometricGraph V) {u v : V} (π : P.graph.Walk u v) :
    (PolygonalCurve.ofWalk P π).eval 1 = P.pos v := by
  rw [PolygonalCurve.eval_one]
  change P.pos (π.getVert π.length) = P.pos v
  simp

/-- Reparameterization of a concatenated walk curve `ofWalk P (π₁.append π₂)` onto
`concatCurve (ofWalk P π₁).eval (ofWalk P π₂).eval`. -/
theorem frechetDist_ofWalk_append {V : Type*} (P : GeometricGraph V) {u s v : V}
    (π₁ : P.graph.Walk u s) (π₂ : P.graph.Walk s v) {g : unitInterval → Point2}
    (hg : Continuous g) :
    frechetDist (PolygonalCurve.ofWalk P (π₁.append π₂)).eval g =
      frechetDist (concatCurve (PolygonalCurve.ofWalk P π₁).eval
        (PolygonalCurve.ofWalk P π₂).eval) g := by
  have hmatch : (PolygonalCurve.ofWalk P π₁).eval 1 = (PolygonalCurve.ofWalk P π₂).eval 0 := by
    rw [ofWalk_eval_one, ofWalk_eval_zero]
  have hcont_app : Continuous (PolygonalCurve.ofWalk P (π₁.append π₂)).eval :=
    PolygonalCurve.continuous_eval _
  by_cases h1 : π₁.length = 0
  · cases π₁ with
    | nil =>
      have hreparam : (PolygonalCurve.ofWalk P π₂).eval ∘ splitReparam 0 =
          concatCurve (PolygonalCurve.ofWalk P (SimpleGraph.Walk.nil : P.graph.Walk u u)).eval
            (PolygonalCurve.ofWalk P π₂).eval := by
        funext t
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [Function.comp_apply, concatCurve_of_le_half _ _ ht,
            PolygonalCurve.eval_of_numSegs_zero
              (PolygonalCurve.ofWalk P (SimpleGraph.Walk.nil : P.graph.Walk u u)) rfl]
          have h0 : splitReparam 0 t = 0 := Subtype.ext (by
            simp only [splitReparam, ht, ↓reduceDIte, Set.Icc.coe_zero, mul_zero])
          rw [h0, ofWalk_eval_zero]
          change P.pos u = P.pos ((SimpleGraph.Walk.nil : P.graph.Walk u u).getVert 0)
          simp
        · rw [Function.comp_apply, concatCurve_of_half_le hmatch (le_of_not_ge ht)]
          congr 1
          apply Subtype.ext
          simp only [splitReparam, ht, ↓reduceDIte, Set.Icc.coe_zero, zero_add, sub_zero, mul_one]
      simpa only [SimpleGraph.Walk.nil_append, ← hreparam] using
        (frechetDist_reparam_left (PolygonalCurve.continuous_eval _) hg
          (isReparam_splitReparam 0)).symm
    | cons _ _ => simp at h1
  · by_cases h2 : π₂.length = 0
    · cases π₂ with
      | nil =>
        have hreparam : (PolygonalCurve.ofWalk P π₁).eval ∘ splitReparam 1 =
            concatCurve (PolygonalCurve.ofWalk P π₁).eval
              (PolygonalCurve.ofWalk P (SimpleGraph.Walk.nil : P.graph.Walk s s)).eval := by
          funext t
          by_cases ht : (t : ℝ) ≤ 1 / 2
          · rw [Function.comp_apply, concatCurve_of_le_half _ _ ht]
            congr 1
            apply Subtype.ext
            simp only [splitReparam, ht, ↓reduceDIte, Set.Icc.coe_one, mul_one]
          · rw [Function.comp_apply, concatCurve_of_half_le hmatch (le_of_not_ge ht),
              PolygonalCurve.eval_of_numSegs_zero
                (PolygonalCurve.ofWalk P (SimpleGraph.Walk.nil : P.graph.Walk s s)) rfl]
            have h1' : splitReparam 1 t = 1 := Subtype.ext (by
              simp only [splitReparam, ht, ↓reduceDIte, Set.Icc.coe_one, sub_self, mul_zero,
                add_zero])
            rw [h1', ofWalk_eval_one]
            change P.pos s = P.pos ((SimpleGraph.Walk.nil : P.graph.Walk s s).getVert 0)
            simp
        simpa only [SimpleGraph.Walk.append_nil, ← hreparam] using
          (frechetDist_reparam_left (PolygonalCurve.continuous_eval _) hg
            (isReparam_splitReparam 1)).symm
      | cons _ _ => simp at h2
    · set m₁ := π₁.length
      set m₂ := π₂.length
      have hmpos : (0 : ℝ) < (m₁ + m₂ : ℕ) := by
        exact_mod_cast Nat.add_pos_left (Nat.pos_of_ne_zero h1) m₂
      let r : unitInterval := ⟨(m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ), by
        refine ⟨div_nonneg (Nat.cast_nonneg _) hmpos.le, (div_le_one hmpos).mpr ?_⟩
        exact_mod_cast Nat.le_add_right m₁ m₂⟩
      have hcomp : (PolygonalCurve.ofWalk P (π₁.append π₂)).eval ∘ splitReparam r =
          concatCurve (PolygonalCurve.ofWalk P π₁).eval (PolygonalCurve.ofWalk P π₂).eval := by
        funext t
        have hlen : (π₁.append π₂).length = m₁ + m₂ := SimpleGraph.Walk.length_append π₁ π₂
        have hne : (PolygonalCurve.ofWalk P (π₁.append π₂)).numSegs ≠ 0 := by
          simp only [PolygonalCurve.ofWalk_numSegs, hlen]; omega
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [Function.comp_apply, concatCurve_of_le_half _ _ ht]
          set u₀ : unitInterval := ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
          set s₁ : ℝ := (u₀ : ℝ) * (m₁ : ℝ)
          have hs₁_nonneg : 0 ≤ s₁ := mul_nonneg u₀.2.1 (Nat.cast_nonneg _)
          have hs₁_le : s₁ ≤ m₁ := by
            simpa [s₁] using mul_le_mul_of_nonneg_right u₀.2.2 (Nat.cast_nonneg m₁)
          set j := min (Nat.floor s₁) (m₁ - 1)
          have hj1 : j < m₁ := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt h1)
          have hj12 : j < (PolygonalCurve.ofWalk P (π₁.append π₂)).numSegs := by
            simp only [PolygonalCurve.ofWalk_numSegs, hlen]; omega
          have hlo : (j : ℝ) ≤ s₁ :=
            le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _)) (Nat.floor_le hs₁_nonneg)
          have hhi : s₁ ≤ ((j + 1 : ℕ) : ℝ) := by
            by_cases hfl : Nat.floor s₁ ≤ m₁ - 1
            · have : j = Nat.floor s₁ := Nat.min_eq_left hfl
              rw [this, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one s₁).le
            · have : j = m₁ - 1 := Nat.min_eq_right (by omega)
              rw [this, Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)]; exact hs₁_le
          have hs_eq : (splitReparam r t : ℝ) *
              ((PolygonalCurve.ofWalk P (π₁.append π₂)).numSegs : ℝ) = s₁ := by
            simp only [splitReparam, ht, ↓reduceDIte, r, PolygonalCurve.ofWalk_numSegs, hlen, s₁,
              u₀]
            rw [← mul_div_assoc, div_mul_cancel₀ _ hmpos.ne']
          rw [PolygonalCurve.eval_on_seg _ hne hj12 (by rw [hs_eq]; exact hlo)
              (by rw [hs_eq]; exact hhi),
            PolygonalCurve.eval_on_seg _ h1 hj1 hlo hhi, hs_eq]
          have hv1 : (PolygonalCurve.ofWalk P (π₁.append π₂)).vert ⟨j, Nat.lt_succ_of_lt hj12⟩ =
              (PolygonalCurve.ofWalk P π₁).vert ⟨j, Nat.lt_succ_of_lt hj1⟩ := by
            change P.pos ((π₁.append π₂).getVert j) = P.pos (π₁.getVert j)
            rw [SimpleGraph.Walk.getVert_append]
            simp only [show j < π₁.length from hj1, ↓reduceIte]
          have hv2 : (PolygonalCurve.ofWalk P (π₁.append π₂)).vert
              ⟨j + 1, Nat.succ_lt_succ hj12⟩ =
              (PolygonalCurve.ofWalk P π₁).vert ⟨j + 1, Nat.succ_lt_succ hj1⟩ := by
            change P.pos ((π₁.append π₂).getVert (j + 1)) = P.pos (π₁.getVert (j + 1))
            rw [SimpleGraph.Walk.getVert_append]
            by_cases hlt : j + 1 < π₁.length
            · simp only [hlt, ↓reduceIte]
            · have heq : j + 1 = π₁.length := by omega
              simp only [heq, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
                SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
          rw [hv1, hv2]
          simp only [s₁, m₁, PolygonalCurve.ofWalk_numSegs]
        · have ht' : 1 / 2 ≤ (t : ℝ) := le_of_not_ge ht
          rw [Function.comp_apply, concatCurve_of_half_le hmatch ht']
          set u₀ : unitInterval := ⟨2 * (t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩
          set s₂ : ℝ := (u₀ : ℝ) * (m₂ : ℝ)
          have hs₂_nonneg : 0 ≤ s₂ := mul_nonneg u₀.2.1 (Nat.cast_nonneg _)
          have hs₂_le : s₂ ≤ m₂ := by
            simpa [s₂] using mul_le_mul_of_nonneg_right u₀.2.2 (Nat.cast_nonneg m₂)
          set j := min (Nat.floor s₂) (m₂ - 1)
          have hj2 : j < m₂ := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt h2)
          have hj12 : m₁ + j < (PolygonalCurve.ofWalk P (π₁.append π₂)).numSegs := by
            simp only [PolygonalCurve.ofWalk_numSegs, hlen]; omega
          have hlo : (j : ℝ) ≤ s₂ :=
            le_trans (Nat.cast_le.mpr (Nat.min_le_left _ _)) (Nat.floor_le hs₂_nonneg)
          have hhi : s₂ ≤ ((j + 1 : ℕ) : ℝ) := by
            by_cases hfl : Nat.floor s₂ ≤ m₂ - 1
            · have : j = Nat.floor s₂ := Nat.min_eq_left hfl
              rw [this, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one s₂).le
            · have : j = m₂ - 1 := Nat.min_eq_right (by omega)
              rw [this, Nat.sub_add_cancel (Nat.pos_of_ne_zero h2)]; exact hs₂_le
          have hs_eq : (splitReparam r t : ℝ) *
              ((PolygonalCurve.ofWalk P (π₁.append π₂)).numSegs : ℝ) = (m₁ : ℝ) + s₂ := by
            simp only [splitReparam, ht, ↓reduceDIte, r, PolygonalCurve.ofWalk_numSegs, hlen, s₂,
              u₀]
            have h1sub : (1 : ℝ) - (m₁ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) =
                (m₂ : ℝ) / ((m₁ + m₂ : ℕ) : ℝ) := by
              rw [eq_div_iff hmpos.ne']
              push_cast
              field_simp [hmpos.ne']
              ring
            rw [h1sub, add_mul, div_mul_cancel₀ _ hmpos.ne', ← mul_div_assoc,
              div_mul_cancel₀ _ hmpos.ne']
          have hhi' : s₂ ≤ (j : ℝ) + 1 := by exact_mod_cast hhi
          rw [PolygonalCurve.eval_on_seg _ hne hj12
              (by rw [hs_eq, Nat.cast_add]; linarith)
              (by rw [hs_eq, Nat.cast_add, Nat.cast_add, Nat.cast_one]; linarith),
            PolygonalCurve.eval_on_seg _ h2 hj2 hlo hhi, hs_eq]
          have hfrac : (m₁ : ℝ) + s₂ - ((m₁ + j : ℕ) : ℝ) = s₂ - (j : ℝ) := by
            rw [Nat.cast_add]; ring
          rw [hfrac]
          have hg1 : (π₁.append π₂).getVert (m₁ + j) = π₂.getVert j := by
            rw [SimpleGraph.Walk.getVert_append]
            have hnot : ¬ (m₁ + j < π₁.length) := by omega
            simp only [hnot, ↓reduceIte, m₁, Nat.add_sub_cancel_left]
          have hg2 : (π₁.append π₂).getVert (m₁ + j + 1) = π₂.getVert (j + 1) := by
            rw [SimpleGraph.Walk.getVert_append]
            have hnot : ¬ (m₁ + j + 1 < π₁.length) := by omega
            have hsub : m₁ + j + 1 - π₁.length = j + 1 := by omega
            simp only [hnot, ↓reduceIte, hsub]
          have hv1 : (PolygonalCurve.ofWalk P (π₁.append π₂)).vert
              ⟨m₁ + j, Nat.lt_succ_of_lt hj12⟩ =
              (PolygonalCurve.ofWalk P π₂).vert ⟨j, Nat.lt_succ_of_lt hj2⟩ := by
            change P.pos ((π₁.append π₂).getVert (m₁ + j)) = P.pos (π₂.getVert j)
            rw [hg1]
          have hv2 : (PolygonalCurve.ofWalk P (π₁.append π₂)).vert
              ⟨m₁ + j + 1, Nat.succ_lt_succ hj12⟩ =
              (PolygonalCurve.ofWalk P π₂).vert ⟨j + 1, Nat.succ_lt_succ hj2⟩ := by
            change P.pos ((π₁.append π₂).getVert (m₁ + j + 1)) = P.pos (π₂.getVert (j + 1))
            rw [hg2]
          rw [hv1, hv2]
          simp only [s₂, m₂, PolygonalCurve.ofWalk_numSegs]
      rw [← hcomp]
      exact (frechetDist_reparam_left hcont_app hg (isReparam_splitReparam r)).symm

/-- Concatenation upper bound for two graph walks matched to a split segment `p x` and `x q`. -/
theorem frechetDist_ofWalk_append_segment_le {V : Type*} (P : GeometricGraph V) {u s v : V}
    (π₁ : P.graph.Walk u s) (π₂ : P.graph.Walk s v) (p q : Point2)
    {x : Point2} (hx : x ∈ segment ℝ p q) :
    frechetDist (PolygonalCurve.ofWalk P (π₁.append π₂)).eval (segmentCurve p q) ≤
      max (frechetDist (PolygonalCurve.ofWalk P π₁).eval (segmentCurve p x))
        (frechetDist (PolygonalCurve.ofWalk P π₂).eval (segmentCurve x q)) := by
  rw [frechetDist_ofWalk_append P π₁ π₂ (continuous_segmentCurve p q)]
  have hmatch : (PolygonalCurve.ofWalk P π₁).eval 1 = (PolygonalCurve.ofWalk P π₂).eval 0 := by
    rw [ofWalk_eval_one, ofWalk_eval_zero]
  exact frechetDist_concat_segment_le (PolygonalCurve.continuous_eval _)
    (PolygonalCurve.continuous_eval _) hmatch p q hx

/-- Splitting a Fréchet alignment of a concatenated walk `π₁.append π₂` against a segment `p q`
at the shared vertex `s`. -/
theorem exists_split_of_frechetDist_append_segment_lt {V : Type*} (P : GeometricGraph V)
    {u s v : V} (π₁ : P.graph.Walk u s) (π₂ : P.graph.Walk s v) (p q : Point2) {d : ℝ}
    (hd : frechetDist (PolygonalCurve.ofWalk P (π₁.append π₂)).eval (segmentCurve p q) < d) :
    ∃ r : unitInterval,
      dist (P.pos s) (segmentCurve p q r) ≤ d ∧
      frechetDist (PolygonalCurve.ofWalk P π₁).eval (segmentCurve p (segmentCurve p q r)) ≤ d ∧
      frechetDist (PolygonalCurve.ofWalk P π₂).eval (segmentCurve (segmentCurve p q r) q) ≤ d := by
  rw [frechetDist_ofWalk_append P π₁ π₂ (continuous_segmentCurve p q)] at hd
  have hmatch : (PolygonalCurve.ofWalk P π₁).eval 1 = (PolygonalCurve.ofWalk P π₂).eval 0 := by
    rw [ofWalk_eval_one, ofWalk_eval_zero]
  have hcont_cat := continuous_concatCurve (PolygonalCurve.continuous_eval _)
    (PolygonalCurve.continuous_eval _) hmatch
  have hd0 : 0 ≤ d := le_trans (frechetDist_nonneg _ _) hd.le
  obtain ⟨α, β, hα, hβ, hdist⟩ :=
    exists_reparam_of_frechetDist_lt hcont_cat (continuous_segmentCurve p q) hd
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hhalf_mem : half ∈ Set.Icc (α 0) (α 1) := by
    rw [hα.map_zero, hα.map_one]; exact ⟨half.2.1, half.2.2⟩
  obtain ⟨t₀, -, ht₀⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
    hα.continuous.continuousOn hhalf_mem
  refine ⟨β t₀, ?_, ?_, ?_⟩
  · have h0 := hdist t₀
    rw [ht₀, concatCurve_of_le_half _ _ (le_refl (1 / 2 : ℝ))] at h0
    have h1 : (⟨2 * (half : ℝ), by constructor <;> norm_num [half]⟩ : unitInterval) = 1 :=
      Subtype.ext (by norm_num [half])
    rw [h1, ofWalk_eval_one] at h0
    exact h0
  · let γ₁ : unitInterval → unitInterval := fun t ↦
      ⟨(t : ℝ) * (t₀ : ℝ), ⟨mul_nonneg t.2.1 t₀.2.1, by nlinarith [t.2.1, t.2.2, t₀.2.1, t₀.2.2]⟩⟩
    have hγ₁_cont : Continuous γ₁ :=
      Continuous.subtype_mk (continuous_subtype_val.mul continuous_const) _
    have hγ₁_mono : Monotone γ₁ := fun a b hab ↦
      mul_le_mul_of_nonneg_right hab t₀.2.1
    have hα₁_le : ∀ t : unitInterval, (α (γ₁ t) : ℝ) ≤ 1 / 2 := fun t ↦ by
      have : γ₁ t ≤ t₀ := by
        change (t : ℝ) * (t₀ : ℝ) ≤ (t₀ : ℝ)
        nlinarith [t.2.2, t₀.2.1]
      have hle := hα.monotone this
      rw [ht₀] at hle
      exact hle
    let α₁ : unitInterval → unitInterval := fun t ↦
      ⟨2 * (α (γ₁ t) : ℝ), ⟨by linarith [(α (γ₁ t)).2.1], by linarith [hα₁_le t]⟩⟩
    have hα₁ : IsReparam α₁ := by
      refine ⟨Continuous.subtype_mk (continuous_const.mul (continuous_subtype_val.comp
        (hα.continuous.comp hγ₁_cont))) _, fun a b hab ↦ ?_, ?_, ?_⟩
      · change 2 * (α (γ₁ a) : ℝ) ≤ 2 * (α (γ₁ b) : ℝ)
        linarith [show (α (γ₁ a) : ℝ) ≤ (α (γ₁ b) : ℝ) from hα.monotone (hγ₁_mono hab)]
      · apply Subtype.ext
        have hγ0 : γ₁ 0 = 0 := Subtype.ext (by simp [γ₁])
        simp [α₁, hγ0, hα.map_zero]
      · apply Subtype.ext
        have hγ1 : γ₁ 1 = t₀ := Subtype.ext (by simp [γ₁])
        simp [α₁, hγ1, ht₀, half]
    by_cases hr0 : (β t₀ : ℝ) = 0
    · have hr0' : β t₀ = 0 := Subtype.ext hr0
      refine frechetDist_le_of_reparam hd0 hα₁ isReparam_id fun t ↦ ?_
      have hβle : (β (γ₁ t) : ℝ) ≤ 0 := by
        have hle : γ₁ t ≤ t₀ := by
          change (t : ℝ) * (t₀ : ℝ) ≤ (t₀ : ℝ); nlinarith [t.2.2, t₀.2.1]
        have := hβ.monotone hle
        rw [hr0'] at this
        exact this
      have hβeq : β (γ₁ t) = 0 := Subtype.ext (le_antisymm hβle (β (γ₁ t)).2.1)
      have hdt := hdist (γ₁ t)
      rw [concatCurve_of_le_half _ _ (hα₁_le t), hβeq, segmentCurve_zero] at hdt
      have hseg : segmentCurve p (segmentCurve p q (β t₀)) t = p := by
        rw [hr0', segmentCurve_zero, segmentCurve_apply, AffineMap.lineMap_same_apply]
      simpa [α₁, hseg] using hdt
    · have hrpos : 0 < (β t₀ : ℝ) := lt_of_le_of_ne (β t₀).2.1 (Ne.symm hr0)
      have hβle : ∀ t : unitInterval, (β (γ₁ t) : ℝ) ≤ (β t₀ : ℝ) := fun t ↦ by
        have : γ₁ t ≤ t₀ := by change (t : ℝ) * (t₀ : ℝ) ≤ (t₀ : ℝ); nlinarith [t.2.2, t₀.2.1]
        exact hβ.monotone this
      let β₁ : unitInterval → unitInterval := fun t ↦
        ⟨(β (γ₁ t) : ℝ) / (β t₀ : ℝ),
          ⟨div_nonneg (β (γ₁ t)).2.1 hrpos.le, (div_le_one hrpos).mpr (hβle t)⟩⟩
      have hβ₁ : IsReparam β₁ := by
        refine ⟨Continuous.subtype_mk ((continuous_subtype_val.comp
          (hβ.continuous.comp hγ₁_cont)).div_const _) _, fun a b hab ↦ ?_, ?_, ?_⟩
        · exact div_le_div_of_nonneg_right (hβ.monotone (hγ₁_mono hab)) hrpos.le
        · apply Subtype.ext
          have hγ0 : γ₁ 0 = 0 := Subtype.ext (by simp [γ₁])
          simp [β₁, hγ0, hβ.map_zero]
        · apply Subtype.ext
          have hγ1 : γ₁ 1 = t₀ := Subtype.ext (by simp [γ₁])
          simp [β₁, hγ1, div_self hrpos.ne']
      refine frechetDist_le_of_reparam hd0 hα₁ hβ₁ fun t ↦ ?_
      have hdt := hdist (γ₁ t)
      rw [concatCurve_of_le_half _ _ (hα₁_le t)] at hdt
      have hseg : segmentCurve p (segmentCurve p q (β t₀)) (β₁ t) =
          segmentCurve p q (β (γ₁ t)) := by
        simp only [segmentCurve_apply, AffineMap.lineMap_apply_module, β₁]
        rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        congr 1
        · congr 1; field_simp [hrpos.ne']; ring
        · congr 1; field_simp [hrpos.ne']
      simpa [α₁, hseg] using hdt
  · let γ₂ : unitInterval → unitInterval := fun t ↦
      ⟨(t₀ : ℝ) + (t : ℝ) * (1 - (t₀ : ℝ)),
        ⟨by nlinarith [t.2.1, t₀.2.1, t₀.2.2], by nlinarith [t.2.2, t₀.2.1, t₀.2.2]⟩⟩
    have hγ₂_cont : Continuous γ₂ :=
      Continuous.subtype_mk
        (continuous_const.add (continuous_subtype_val.mul continuous_const)) _
    have hγ₂_mono : Monotone γ₂ := fun a b hab ↦ by
      change (t₀ : ℝ) + (a : ℝ) * (1 - (t₀ : ℝ)) ≤ (t₀ : ℝ) + (b : ℝ) * (1 - (t₀ : ℝ))
      nlinarith [t₀.2.2, show (a : ℝ) ≤ (b : ℝ) from hab]
    have hα₂_ge : ∀ t : unitInterval, 1 / 2 ≤ (α (γ₂ t) : ℝ) := fun t ↦ by
      have : t₀ ≤ γ₂ t := by
        change (t₀ : ℝ) ≤ (t₀ : ℝ) + (t : ℝ) * (1 - (t₀ : ℝ))
        nlinarith [t.2.1, t₀.2.2]
      have hle := hα.monotone this
      rw [ht₀] at hle
      exact hle
    let α₂ : unitInterval → unitInterval := fun t ↦
      ⟨2 * (α (γ₂ t) : ℝ) - 1, ⟨by linarith [hα₂_ge t], by linarith [(α (γ₂ t)).2.2]⟩⟩
    have hα₂ : IsReparam α₂ := by
      refine ⟨Continuous.subtype_mk ((continuous_const.mul (continuous_subtype_val.comp
        (hα.continuous.comp hγ₂_cont))).sub continuous_const) _, fun a b hab ↦ ?_, ?_, ?_⟩
      · change 2 * (α (γ₂ a) : ℝ) - 1 ≤ 2 * (α (γ₂ b) : ℝ) - 1
        linarith [show (α (γ₂ a) : ℝ) ≤ (α (γ₂ b) : ℝ) from hα.monotone (hγ₂_mono hab)]
      · apply Subtype.ext
        have hγ0 : γ₂ 0 = t₀ := Subtype.ext (by simp [γ₂])
        simp [α₂, hγ0, ht₀, half]
      · apply Subtype.ext
        have hγ1 : γ₂ 1 = 1 := Subtype.ext (by simp [γ₂])
        change 2 * (α (γ₂ 1) : ℝ) - 1 = 1
        rw [hγ1, hα.map_one]; norm_num
    by_cases hr1 : (β t₀ : ℝ) = 1
    · have hr1' : β t₀ = 1 := Subtype.ext hr1
      refine frechetDist_le_of_reparam hd0 hα₂ isReparam_id fun t ↦ ?_
      have hβge : 1 ≤ (β (γ₂ t) : ℝ) := by
        have hle : t₀ ≤ γ₂ t := by
          change (t₀ : ℝ) ≤ (t₀ : ℝ) + (t : ℝ) * (1 - (t₀ : ℝ)); nlinarith [t.2.1, t₀.2.2]
        have := hβ.monotone hle
        rw [hr1'] at this
        exact this
      have hβeq : β (γ₂ t) = 1 := Subtype.ext (le_antisymm (β (γ₂ t)).2.2 hβge)
      have hdt := hdist (γ₂ t)
      rw [concatCurve_of_half_le hmatch (hα₂_ge t), hβeq, segmentCurve_one] at hdt
      have hseg : segmentCurve (segmentCurve p q (β t₀)) q t = q := by
        rw [hr1', segmentCurve_one, segmentCurve_apply, AffineMap.lineMap_same_apply]
      simpa [α₂, hseg] using hdt
    · have hrpos : 0 < 1 - (β t₀ : ℝ) :=
        sub_pos.mpr (lt_of_le_of_ne (β t₀).2.2 hr1)
      have hβge : ∀ t : unitInterval, (β t₀ : ℝ) ≤ (β (γ₂ t) : ℝ) := fun t ↦ by
        have : t₀ ≤ γ₂ t := by
          change (t₀ : ℝ) ≤ (t₀ : ℝ) + (t : ℝ) * (1 - (t₀ : ℝ)); nlinarith [t.2.1, t₀.2.2]
        exact hβ.monotone this
      let β₂ : unitInterval → unitInterval := fun t ↦
        ⟨((β (γ₂ t) : ℝ) - (β t₀ : ℝ)) / (1 - (β t₀ : ℝ)),
          ⟨div_nonneg (sub_nonneg.mpr (hβge t)) hrpos.le,
            (div_le_one hrpos).mpr (by linarith [(β (γ₂ t)).2.2])⟩⟩
      have hβ₂ : IsReparam β₂ := by
        refine ⟨Continuous.subtype_mk (((continuous_subtype_val.comp
          (hβ.continuous.comp hγ₂_cont)).sub continuous_const).div_const _) _, fun a b hab ↦ ?_,
          ?_, ?_⟩
        · exact div_le_div_of_nonneg_right
            (sub_le_sub_right
              (show (β (γ₂ a) : ℝ) ≤ (β (γ₂ b) : ℝ) from hβ.monotone (hγ₂_mono hab)) _) hrpos.le
        · apply Subtype.ext
          have hγ0 : γ₂ 0 = t₀ := Subtype.ext (by simp [γ₂])
          simp [β₂, hγ0]
        · apply Subtype.ext
          have hγ1 : γ₂ 1 = 1 := Subtype.ext (by simp [γ₂])
          simp [β₂, hγ1, hβ.map_one, div_self hrpos.ne']
      refine frechetDist_le_of_reparam hd0 hα₂ hβ₂ fun t ↦ ?_
      have hdt := hdist (γ₂ t)
      rw [concatCurve_of_half_le hmatch (hα₂_ge t)] at hdt
      have hseg : segmentCurve (segmentCurve p q (β t₀)) q (β₂ t) =
          segmentCurve p q (β (γ₂ t)) := by
        simp only [segmentCurve_apply, AffineMap.lineMap_apply_module, β₂]
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
        congr 1
        · congr 1; field_simp [hrpos.ne']; ring
        · congr 1; field_simp [hrpos.ne']; ring
      simpa [α₂, hseg] using hdt

end Papers.arxiv_2407_19304
