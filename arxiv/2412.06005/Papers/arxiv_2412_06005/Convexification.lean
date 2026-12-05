module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The Gauss image problem
   for pseudo-cones", arXiv:2412.06005, https://arxiv.org/abs/2412.06005, DOI:
   https://doi.org/10.1016/j.aim.2025.110461. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06005.Defs
public import PaperLib.Geometry.Convex.PseudoCone.Wulff

import Mathlib.Analysis.Convex.Combination
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Convexification, Wulff-Copolar Duality, and $C$-Defined Pseudo-Cones

Formalizes convexification $\langle f \rangle$ (`convexification`), its representation
$\mathrm{conv}(f \cdot \eta) + C$, equations `\eqref{4.1}`–`\eqref{4.3}`, Lemma `L4.a`,
$C$-defined pseudo-cones $\mathcal{K}^*(C, \eta)$ (`IsCDefinedBy`), duality `\eqref{4.3b}`, and
concentration Lemma `4.0a` for `arXiv:2412.06005v1`.

## Main declarations

- `convexification`, `convexification_eq_convexHull_add_cone`, `isCPseudoCone_convexification`,
  `subset_interior_convexification`, `isInternalCPseudoCone_convexification`,
  `convexification_smul_pos`, `pseudoRadialFun_convexification_le` (`\eqref{4.1}`).
- `isLeast_absPseudoSupportFun_convexification`, `absPseudoSupportFun_convexification_eq`
  (`\eqref{4.2}`), `continuousOn_absPseudoSupportFun_convexification`,
  `exists_pos_le_absPseudoSupportFun_convexification`.
- `coneWulffShape_eq_copolar_convexification_inv`,
  `copolar_coneWulffShape_eq_convexification_inv`,
  `copolar_convexification_eq_coneWulffShape_inv` (`\eqref{4.3}`).
- `tendstoPseudoCone_convexification_of_tendstoUniformlyOn` (Lemma `L4.a`).
- `IsCDefinedBy`, `isCDetermined_copolar_iff_isCDefinedBy` (`\eqref{4.3b}`),
  `isCDefinedBy_convexification`, `isInternalCPseudoCone_of_isCDefinedBy`,
  `radialGaussImage_compl_subset_of_isCDefinedBy`,
  `gaussImageMeasure_compl_eq_zero_of_isCDefinedBy` (Lemma `4.0a`).

## Source correspondence & errata

`main.tex` (`arXiv:2412.06005v1`): Section `\label{sec2}`
(`L285–337`) and Section `\label{sec3}` (`L362–368`). In `L324`, the identity
$\langle \rho_K|_\eta \rangle = r_K(\eta) + C$ omits the convex hull around $r_K(\eta)$, which
fails for disconnected compact sets such as two-point sets; the corrected statement with
`convexHull ℝ` is `convexification_eq_convexHull_add_cone`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2412_06005

open Convex

/-! ### Private analytic and geometric helpers -/

private lemma smul_mem_interior_cone_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ} (hc : 0 < c) (hx : x ∈ interior (C : Set E)) :
    c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

private lemma add_mem_interior_cone_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} {x y : E} (hx : x ∈ interior (C : Set E)) (hy : y ∈ C) :
    x + y ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.add_mem hy (interior_subset hz))
    (isOpen_interior.vadd y) ⟨x, hx, add_comm y x⟩

private lemma sphere_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    u.1 ≠ 0 := fun h0 ↦ by have hnorm := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at hnorm

private lemma zero_notMem_interior_of_salient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ProperCone ℝ E} (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {v : Metric.sphere (0 : E) 1} : (0 : E) ∉ interior (C : Set E) := by
  intro h0; obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
  have hw_norm : ‖(r / 2) • v.1‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le, mem_sphere_zero_iff_norm.mp v.2, mul_one]
  exact hsal ((r / 2) • v.1) (interior_subset (hball (by
    simpa [Metric.mem_ball, dist_zero_right, hw_norm] using half_lt_self hr)))
    (smul_ne_zero (half_pos hr).ne' (sphere_ne_zero v)) (interior_subset (hball (by
      simpa [Metric.mem_ball, dist_zero_right, norm_neg, hw_norm] using half_lt_self hr)))

private lemma recessionCone_subset_properCone_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : ProperCone ℝ E} {S : Set E} (hne : S.Nonempty)
    (hSC : S ⊆ (C : Set E)) : (Set.recessionCone ℝ S : Set E) ⊆ (C : Set E) := by
  intro w hw; obtain ⟨x₀, hx₀⟩ := hne
  have hray : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • x₀ + w ∈ (C : Set E) := fun n ↦ by
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    have hCmem := C.smul_mem (hSC (Set.mem_recessionCone.mp hw x₀ hx₀ ((n : ℝ) + 1) hpos.le))
      (inv_nonneg.mpr hpos.le)
    rwa [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] at hCmem
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x₀ + w) atTop (nhds w) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (hinv.smul_const x₀).add tendsto_const_nhds
  exact C.isClosed.mem_of_tendsto hlim (Eventually.of_forall hray)

private lemma isClosed_compact_add_closed {E : Type*} [NormedAddCommGroup E] {H K : Set E}
    (hH : IsCompact H) (hK : IsClosed K) : IsClosed (H + K) := by
  refine IsSeqClosed.isClosed fun x x₀ hx hlim ↦ ?_
  choose h hh c hc hsum using fun n ↦ Set.mem_add.mp (hx n)
  obtain ⟨h₀, hh₀, φ, hφ, hh_lim⟩ := hH.isSeqCompact hh
  have hc_lim : Tendsto (c ∘ φ) atTop (nhds (x₀ - h₀)) := by
    have heq : c ∘ φ = fun n ↦ x (φ n) - h (φ n) := funext fun n ↦ eq_sub_of_add_eq' (hsum (φ n))
    rw [heq]; exact (hlim.comp hφ.tendsto_atTop).sub hh_lim
  exact ⟨h₀, hh₀, x₀ - h₀, hK.mem_of_tendsto hc_lim (Eventually.of_forall fun n ↦ hc (φ n)),
    add_sub_cancel h₀ x₀⟩

private lemma exists_nonzero_mem_interior_polarCone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_sub : η ⊆ omegaCone C) :
    ∃ p ∈ interior (polarCone C : Set E), p ≠ 0 := by
  obtain ⟨p, hp⟩ := interior_polarCone_nonempty_of_salient hsal; obtain ⟨v₀, hv₀⟩ := hη_ne
  refine ⟨p, hp, fun hp0 ↦ ?_⟩
  have hlt := (interior_polarCone_iff C p).mp hp v₀.1
    (interior_subset (mem_omegaCone.mp (hη_sub hv₀))) (sphere_ne_zero v₀)
  simp [hp0] at hlt

private lemma tendstoUniformlyOn_inv_of_pos {X : Type*} [TopologicalSpace X] {η : Set X}
    (hη_ne : η.Nonempty) (hη_cpt : IsCompact η) {fseq : ℕ → X → ℝ} {f₀ : X → ℝ}
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ x ∈ η, 0 < f₀ x)
    (hunif : TendstoUniformlyOn fseq f₀ atTop η) :
    TendstoUniformlyOn (fun j x ↦ (fseq j x)⁻¹) (fun x ↦ (f₀ x)⁻¹) atTop η := by
  obtain ⟨x₀, hx₀, hmin⟩ := hη_cpt.exists_isMinOn hη_ne hf₀_cont
  set m : ℝ := f₀ x₀; have hm : 0 < m := hf₀_pos x₀ hx₀
  have hlow : ∀ᶠ j in atTop, ∀ x ∈ η, m / 2 < fseq j x := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (m / 2) (half_pos hm)] with j hj x hx
    have hd : |f₀ x - fseq j x| < m / 2 := by simpa [Real.dist_eq] using hj x hx
    have hxm : m ≤ f₀ x := hmin hx; linarith [(abs_lt.mp hd).2]
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set δ : ℝ := min (m / 2) (ε * (m ^ 2 / 2))
  have hδ : 0 < δ := lt_min (half_pos hm) (by positivity)
  filter_upwards [hlow, (Metric.tendstoUniformlyOn_iff.mp hunif) δ hδ] with j hj_low hj_unif x hx
  have hfj : m / 2 < fseq j x := hj_low x hx; have hfj_pos : 0 < fseq j x := by linarith
  have hf₀_x_pos : 0 < f₀ x := hf₀_pos x hx; have hxm : m ≤ f₀ x := hmin hx
  have hprod : m ^ 2 / 2 ≤ f₀ x * fseq j x := by
    nlinarith [mul_le_mul hxm hfj.le (half_pos hm).le hf₀_x_pos.le]
  have hd : |fseq j x - f₀ x| < δ := by simpa [Real.dist_eq, abs_sub_comm] using hj_unif x hx
  rw [Real.dist_eq, inv_sub_inv hf₀_x_pos.ne' hfj_pos.ne', abs_div,
    abs_of_pos (mul_pos hf₀_x_pos hfj_pos), div_lt_iff₀ (mul_pos hf₀_x_pos hfj_pos)]
  exact (hd.trans_le (min_le_right _ _)).trans_le (mul_le_mul_of_nonneg_left hprod hε.le)

/-! ### Section 1: Convexification, structural properties, and equations (4.1)–(4.3) -/

section ConvexificationCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **convexification** $\langle f \rangle$ associated with `(C, η, f)`: the intersection of
all $C$-pseudo-cones `K` containing `f v • v.1` for every `v ∈ η`. -/
def convexification (C : ProperCone ℝ E) (η : Set (Metric.sphere (0 : E) 1))
    (f : Metric.sphere (0 : E) 1 → ℝ) : Set E :=
  ⋂ (K : Set E) (_ : IsCPseudoCone C K ∧ ∀ v ∈ η, f v • v.1 ∈ K), K

/-- Definitional unfolding of `convexification`. -/
theorem convexification_def (C : ProperCone ℝ E) (η : Set (Metric.sphere (0 : E) 1))
    (f : Metric.sphere (0 : E) 1 → ℝ) : convexification C η f =
      ⋂ (K : Set E) (_ : IsCPseudoCone C K ∧ ∀ v ∈ η, f v • v.1 ∈ K), K := by rfl

@[simp, grind =]
theorem mem_convexification {C : ProperCone ℝ E} {η : Set (Metric.sphere (0 : E) 1)}
    {f : Metric.sphere (0 : E) 1 → ℝ} {y : E} : y ∈ convexification C η f ↔
      ∀ K : Set E, IsCPseudoCone C K → (∀ v ∈ η, f v • v.1 ∈ K) → y ∈ K := by
  simp only [convexification_def, Set.mem_iInter, and_imp]

/-- Every generator `f v • v.1` with `v ∈ η` belongs to `convexification C η f`. -/
theorem smul_mem_convexification {C : ProperCone ℝ E} {η : Set (Metric.sphere (0 : E) 1)}
    {f : Metric.sphere (0 : E) 1 → ℝ} {v : Metric.sphere (0 : E) 1} (hv : v ∈ η) :
    f v • v.1 ∈ convexification C η f := mem_convexification.mpr fun _ _ hmem ↦ hmem v hv

/-- Positive homogeneity of convexification: $\langle c f \rangle = c \langle f \rangle$ for
$c > 0$. -/
theorem convexification_smul_pos (C : ProperCone ℝ E) (η : Set (Metric.sphere (0 : E) 1))
    (f : Metric.sphere (0 : E) 1 → ℝ) {c : ℝ} (hc : 0 < c) :
    convexification C η (c • f) = c • convexification C η f := by
  ext y; rw [mem_convexification, Set.mem_smul_set]; constructor
  · intro hy; refine ⟨c⁻¹ • y, mem_convexification.mpr fun K hK hKf ↦ ?_, smul_inv_smul₀ hc.ne' y⟩
    obtain ⟨z, hzK, hzy⟩ := hy (c • K) (hK.smul_pos hc) fun v hv ↦
      ⟨f v • v.1, hKf v hv, by simp [Pi.smul_apply, smul_smul]⟩
    rwa [← hzy, inv_smul_smul₀ hc.ne']
  · rintro ⟨z, hz, rfl⟩ K hK hKcf
    obtain ⟨w, hwK, hwz⟩ := mem_convexification.mp hz (c⁻¹ • K) (hK.smul_pos (inv_pos.mpr hc))
      fun v hv ↦ ⟨(c • f) v • v.1, hKcf v hv, by
        simp [Pi.smul_apply, smul_smul, inv_mul_cancel_left₀ hc.ne']⟩
    rwa [← hwz, smul_inv_smul₀ hc.ne']

/-- Equation `(4.1)`: $\rho_{\langle f \rangle}(v) \le f(v)$ for $v \in \eta$ with $f(v) > 0$. -/
theorem pseudoRadialFun_convexification_le (C : ProperCone ℝ E)
    (η : Set (Metric.sphere (0 : E) 1)) (f : Metric.sphere (0 : E) 1 → ℝ)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ η) (hfv : 0 < f v) :
    pseudoRadialFun (convexification C η f) v.1 ≤ f v := by
  rw [pseudoRadialFun_def]
  exact csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩ ⟨hfv, smul_mem_convexification hv⟩

end ConvexificationCore

section ConvexificationFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma convexHull_add_cone_props {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) :
    let S := convexHull ℝ ((fun v : Metric.sphere (0 : E) 1 ↦ f v • v.1) '' η) + (C : Set E)
    S ⊆ interior (C : Set E) ∧ IsCPseudoCone C S := by
  set G : Set E := (fun v : Metric.sphere (0 : E) 1 ↦ f v • v.1) '' η
  set H : Set E := convexHull ℝ G; set S : Set E := H + (C : Set E)
  have hH_int : H ⊆ interior (C : Set E) := convexHull_min (by
    rintro _ ⟨v, hv, rfl⟩
    exact smul_mem_interior_cone_local (hf_pos v hv) (mem_omegaCone.mp (hη_sub hv)))
    C.convex.interior
  have hS_int : S ⊆ interior (C : Set E) := by
    rintro _ ⟨z, hz, c, hc, rfl⟩; exact add_mem_interior_cone_local (hH_int hz) hc
  have hH_cpt : IsCompact H :=
    (hη_cpt.image_of_continuousOn (hf_cont.smul continuous_subtype_val.continuousOn)).convexHull
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := hη_ne
    exact ⟨f v₀ • v₀.1 + 0, f v₀ • v₀.1, subset_convexHull ℝ G ⟨v₀, hv₀, rfl⟩, 0, C.zero_mem, rfl⟩
  refine ⟨hS_int, ⟨⟨hS_ne, isClosed_compact_add_closed hH_cpt C.isClosed,
    (convex_convexHull ℝ G).add C.convex, fun h0 ↦ by
      obtain ⟨v₀, _⟩ := hη_ne; exact zero_notMem_interior_of_salient hsal (v := v₀) (hS_int h0),
    by rintro _ ⟨h, hh, c, hc, rfl⟩ r hr
       exact ⟨h, hh, (r - 1) • h + r • c, C.add_mem (C.smul_mem (interior_subset (hH_int hh))
         (sub_nonneg.mpr hr)) (C.smul_mem hc (by linarith)), by module⟩⟩, ?_⟩⟩
  ext w; refine ⟨fun hw ↦ recessionCone_subset_properCone_local hS_ne
    (hS_int.trans interior_subset) hw, fun hw ↦ ?_⟩
  rw [Set.mem_recessionCone]; rintro _ ⟨h, hh, c, hc, rfl⟩ t ht
  exact ⟨h, hh, c + t • w, C.add_mem hc (C.smul_mem hw ht), by module⟩

/-- Representation of the convexification as $\mathrm{conv}(\{f(v)v : v \in \eta\}) + C$. -/
theorem convexification_eq_convexHull_add_cone {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) : convexification C η f =
      convexHull ℝ ((fun v : Metric.sphere (0 : E) 1 ↦ f v • v.1) '' η) + (C : Set E) := by
  set G : Set E := (fun v : Metric.sphere (0 : E) 1 ↦ f v • v.1) '' η
  set S : Set E := convexHull ℝ G + (C : Set E)
  have hS_pseudo := (convexHull_add_cone_props hsal hη_ne hη_cpt hη_sub hf_cont hf_pos).2
  refine subset_antisymm (fun _ hy ↦ mem_convexification.mp hy S hS_pseudo fun v hv ↦
    ⟨f v • v.1, subset_convexHull ℝ G ⟨v, hv, rfl⟩, 0, C.zero_mem, add_zero _⟩) ?_
  rintro _ ⟨h, hh, c, hc, rfl⟩; rw [mem_convexification]; intro K hK hKgen
  exact hK.add_mem_of_mem_cone
    (convexHull_min (by rintro _ ⟨v, hv, rfl⟩; exact hKgen v hv) hK.convex hh) hc

/-- The convexification $\langle f \rangle$ is a $C$-pseudo-cone. -/
theorem isCPseudoCone_convexification {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) : IsCPseudoCone C (convexification C η f) := by
  rw [convexification_eq_convexHull_add_cone hsal hη_ne hη_cpt hη_sub hf_cont hf_pos]
  exact (convexHull_add_cone_props hsal hη_ne hη_cpt hη_sub hf_cont hf_pos).2

/-- The convexification $\langle f \rangle$ is contained in `interior (C : Set E)`. -/
theorem subset_interior_convexification {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) : convexification C η f ⊆ interior (C : Set E) := by
  rw [convexification_eq_convexHull_add_cone hsal hη_ne hη_cpt hη_sub hf_cont hf_pos]
  exact (convexHull_add_cone_props hsal hη_ne hη_cpt hη_sub hf_cont hf_pos).1

end ConvexificationFiniteDim

section ConvexificationInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every convexification $\langle f \rangle$ is an internal $C$-pseudo-cone. -/
theorem isInternalCPseudoCone_convexification {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) :
    IsInternalCPseudoCone C (convexification C η f) :=
  isInternalCPseudoCone_of_subset_interior
    (isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos)
    (subset_interior_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos)

private lemma absPseudoSupportFun_convexification_aux {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ closure (omegaDualCone C)) :
    0 < absPseudoSupportFun (convexification C η f) u.1 ∧
      IsLeast ((fun v : Metric.sphere (0 : E) 1 ↦ |⟪u.1, v.1⟫| * f v) '' η)
        (absPseudoSupportFun (convexification C η f) u.1) := by
  have huP : u.1 ∈ polarCone C := by rw [closure_omegaDualCone_eq hsal] at hu; exact hu
  set g : Metric.sphere (0 : E) 1 → ℝ := fun v ↦ |⟪u.1, v.1⟫| * f v
  obtain ⟨v₀, hv₀, hv₀_min⟩ := hη_cpt.exists_isMinOn hη_ne
    (((continuous_const.inner continuous_subtype_val).abs.continuousOn).mul hf_cont)
  have hv_neg : ∀ v ∈ η, ⟪u.1, v.1⟫ < 0 := fun v hv ↦ by
    have hv_int : v.1 ∈ interior (polarCone (polarCone C) : Set E) := by
      rw [polarCone_polarCone]; exact mem_omegaCone.mp (hη_sub hv)
    rw [real_inner_comm]
    exact (interior_polarCone_iff (polarCone C) v.1).mp hv_int u.1 huP (sphere_ne_zero u)
  have ht_pos : 0 < g v₀ := mul_pos (abs_pos.mpr (hv_neg v₀ hv₀).ne) (hf_pos v₀ hv₀)
  set L : Set E := (C : Set E) ∩ {y : E | ⟪y, u.1⟫ ≤ -g v₀}
  have hL_gen : ∀ v ∈ η, f v • v.1 ∈ L := fun v hv ↦ by
    refine ⟨C.smul_mem (interior_subset (mem_omegaCone.mp (hη_sub hv))) (hf_pos v hv).le, ?_⟩
    change ⟪f v • v.1, u.1⟫ ≤ -g v₀; rw [real_inner_smul_left, real_inner_comm]
    have hle := hv₀_min hv; dsimp [g] at hle; rw [abs_of_neg (hv_neg v hv)] at hle; nlinarith
  have hL_pseudo : IsCPseudoCone C L := by
    have hL_ne : L.Nonempty := ⟨f v₀ • v₀.1, hL_gen v₀ hv₀⟩
    refine ⟨⟨hL_ne, C.isClosed.inter (isClosed_le (continuous_id.inner continuous_const)
      continuous_const), C.convex.inter fun x hx y hy a b ha hb _ ↦ by
        change ⟪a • x + b • y, u.1⟫ ≤ -g v₀
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hx' : ⟪x, u.1⟫ ≤ -g v₀ := hx; have hy' : ⟪y, u.1⟫ ≤ -g v₀ := hy; nlinarith,
      fun h0 ↦ by have h1 : ⟪(0 : E), u.1⟫ ≤ -g v₀ := h0.2; simp at h1; linarith,
      fun y hy r hr ↦ by
        have hyu : ⟪y, u.1⟫ ≤ -g v₀ := hy.2
        refine ⟨C.smul_mem hy.1 (by linarith), ?_⟩
        change ⟪r • y, u.1⟫ ≤ -g v₀; rw [real_inner_smul_left]; nlinarith⟩, ?_⟩
    ext z; refine ⟨fun hz ↦ recessionCone_subset_properCone_local hL_ne (fun _ hy ↦ hy.1) hz,
      fun hz ↦ ?_⟩
    rw [Set.mem_recessionCone]; intro y hy s hs
    have hzu : ⟪z, u.1⟫ ≤ 0 := by rw [real_inner_comm]; exact mem_polarCone.mp huP z hz
    have hyu : ⟪y, u.1⟫ ≤ -g v₀ := hy.2
    refine ⟨C.add_mem hy.1 (C.smul_mem hz hs), ?_⟩
    change ⟪y + s • z, u.1⟫ ≤ -g v₀; rw [inner_add_left, real_inner_smul_left]; nlinarith
  have hK_pseudo := isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos
  have hge : g v₀ ≤ absPseudoSupportFun (convexification C η f) u.1 := by
    rw [absPseudoSupportFun_def, le_neg]
    exact (pseudoSupportFun_le_iff hK_pseudo.nonempty hK_pseudo.subset huP).mpr fun y hy ↦ by
      rw [real_inner_comm]; exact (mem_convexification.mp hy L hL_pseudo hL_gen).2
  have hle : absPseudoSupportFun (convexification C η f) u.1 ≤ g v₀ := by
    have hsupp := inner_le_pseudoSupportFun hK_pseudo.subset huP (smul_mem_convexification hv₀)
    rw [real_inner_smul_right] at hsupp
    rw [absPseudoSupportFun_def]; dsimp [g]; rw [abs_of_neg (hv_neg v₀ hv₀)]; linarith
  have heq : absPseudoSupportFun (convexification C η f) u.1 = g v₀ := le_antisymm hle hge
  refine ⟨heq ▸ ht_pos, ?_⟩; rw [heq]
  exact ⟨⟨v₀, hv₀, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hv₀_min hv⟩

/-- Attainment form of equation `(4.2)`: `absPseudoSupportFun (convexification C η f) u.1` is
the least element of `{|⟪u.1, v.1⟫| * f v | v ∈ η}` for every `u ∈ closure (omegaDualCone C)`. -/
theorem isLeast_absPseudoSupportFun_convexification {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ closure (omegaDualCone C)) :
    IsLeast ((fun v : Metric.sphere (0 : E) 1 ↦ |⟪u.1, v.1⟫| * f v) '' η)
      (absPseudoSupportFun (convexification C η f) u.1) :=
  (absPseudoSupportFun_convexification_aux hsal hη_ne hη_cpt hη_sub hf_cont hf_pos hu).2

/-- Equation `(4.2)`: for $u \in \mathrm{cl}\,\Omega_{C^\circ}$,
$\overline{h}_{\langle f \rangle}(u) = \inf_{v \in \eta} |\langle u, v \rangle| f(v)$. -/
theorem absPseudoSupportFun_convexification_eq {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ closure (omegaDualCone C)) :
    absPseudoSupportFun (convexification C η f) u.1 =
      sInf ((fun v : Metric.sphere (0 : E) 1 ↦ |⟪u.1, v.1⟫| * f v) '' η) :=
  (isLeast_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos
    hu).csInf_eq.symm

/-- Continuity of `u ↦ absPseudoSupportFun (convexification C η f) u.1` on
`closure (omegaDualCone C)`. -/
theorem continuousOn_absPseudoSupportFun_convexification {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) :
    ContinuousOn
      (fun u : Metric.sphere (0 : E) 1 ↦ absPseudoSupportFun (convexification C η f) u.1)
      (closure (omegaDualCone C)) := by
  obtain ⟨v_max, hv_max, hf_max⟩ := hη_cpt.exists_isMaxOn hη_ne hf_cont
  set M : ℝ := f v_max; have hM : 0 < M := hf_pos v_max hv_max
  refine (LipschitzOnWith.of_dist_le_mul
    (K := Real.toNNReal M) fun u₁ hu₁ u₂ hu₂ ↦ ?_).continuousOn
  obtain ⟨⟨v₁, hv₁, hv₁_eq⟩, hle₁⟩ :=
    isLeast_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos hu₁
  obtain ⟨⟨v₂, hv₂, hv₂_eq⟩, hle₂⟩ :=
    isLeast_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos hu₂
  have hdiff : ∀ u a : Metric.sphere (0 : E) 1, ∀ v ∈ η,
      |⟪u.1, v.1⟫| * f v - |⟪a.1, v.1⟫| * f v ≤ M * dist u a := fun u a v hv ↦ by
    have h1 : |⟪u.1, v.1⟫| - |⟪a.1, v.1⟫| ≤ ‖u.1 - a.1‖ := calc
      |⟪u.1, v.1⟫| - |⟪a.1, v.1⟫| ≤ |⟪u.1, v.1⟫ - ⟪a.1, v.1⟫| := abs_sub_abs_le_abs_sub _ _
      _ = |⟪u.1 - a.1, v.1⟫| := by rw [inner_sub_left]
      _ ≤ ‖u.1 - a.1‖ := by
          have hcs := abs_real_inner_le_norm (u.1 - a.1) v.1
          rwa [mem_sphere_zero_iff_norm.mp v.2, mul_one] at hcs
    calc |⟪u.1, v.1⟫| * f v - |⟪a.1, v.1⟫| * f v
        = (|⟪u.1, v.1⟫| - |⟪a.1, v.1⟫|) * f v := by ring
      _ ≤ ‖u.1 - a.1‖ * f v := mul_le_mul_of_nonneg_right h1 (hf_pos v hv).le
      _ ≤ ‖u.1 - a.1‖ * M := mul_le_mul_of_nonneg_left (hf_max hv) (norm_nonneg _)
      _ = M * dist u a := by rw [Subtype.dist_eq, dist_eq_norm, mul_comm]
  have h12 : absPseudoSupportFun (convexification C η f) u₁.1 -
      absPseudoSupportFun (convexification C η f) u₂.1 ≤ M * dist u₁ u₂ := by
    have := hle₁ ⟨v₂, hv₂, rfl⟩; linarith [hv₂_eq, hdiff u₁ u₂ v₂ hv₂]
  have h21 : absPseudoSupportFun (convexification C η f) u₂.1 -
      absPseudoSupportFun (convexification C η f) u₁.1 ≤ M * dist u₁ u₂ := by
    have := hle₂ ⟨v₁, hv₁, rfl⟩; have hd := hdiff u₂ u₁ v₁ hv₁
    rw [dist_comm] at hd; linarith [hv₁_eq]
  rw [Real.dist_eq, Real.coe_toNNReal M hM.le]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform positive lower and upper bounds for `absPseudoSupportFun (convexification C η f)` on
`closure (omegaDualCone C)`. -/
theorem exists_pos_le_absPseudoSupportFun_convexification {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) :
    ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧ ∀ u ∈ closure (omegaDualCone C),
      m ≤ absPseudoSupportFun (convexification C η f) u.1 ∧
        absPseudoSupportFun (convexification C η f) u.1 ≤ M := by
  obtain ⟨p, hp, hp0⟩ := exists_nonzero_mem_interior_polarCone hsal hη_ne hη_sub
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  let u₀ : Metric.sphere (0 : E) 1 := ⟨‖p‖⁻¹ • p, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpn.le), inv_mul_cancel₀ hpn.ne'])⟩
  have hu₀_cl : u₀ ∈ closure (omegaDualCone C) :=
    subset_closure (mem_omegaDualCone.mpr (smul_mem_interior_cone_local (inv_pos.mpr hpn) hp))
  have hcl_cpt : IsCompact (closure (omegaDualCone C)) := isCompact_of_isClosed_isBounded
    isClosed_closure ((Metric.isBounded_closedBall (x := u₀) (r := 2)).subset fun u _ ↦
      Metric.mem_closedBall.mpr (by
        rw [Subtype.dist_eq, dist_eq_norm]
        calc ‖u.1 - u₀.1‖ ≤ ‖u.1‖ + ‖u₀.1‖ := norm_sub_le u.1 u₀.1
          _ = 2 := by
              rw [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp u₀.2]; norm_num))
  have hcont := continuousOn_absPseudoSupportFun_convexification hsal hη_ne hη_cpt hη_sub
    hf_cont hf_pos
  obtain ⟨u_min, hu_min, hmin⟩ := hcl_cpt.exists_isMinOn ⟨u₀, hu₀_cl⟩ hcont
  obtain ⟨u_max, hu_max, hmax⟩ := hcl_cpt.exists_isMaxOn ⟨u₀, hu₀_cl⟩ hcont
  exact ⟨_, _, (absPseudoSupportFun_convexification_aux hsal hη_ne hη_cpt hη_sub hf_cont hf_pos
    hu_min).1, hmin hu_max, fun u hu ↦ ⟨hmin hu, hmax hu⟩⟩

/-- Equation `(4.3)` (Wulff form): `[f] = \langle 1/f \rangle^\circ` where `[f]` is the
`(polarCone C)`-Wulff shape over `η`. -/
theorem coneWulffShape_eq_copolar_convexification_inv {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) :
    coneWulffShape (polarCone C) η f = copolar (convexification C η (fun v ↦ (f v)⁻¹)) := by
  have hinv_cont : ContinuousOn (fun v ↦ (f v)⁻¹) η := hf_cont.inv₀ fun v hv ↦ (hf_pos v hv).ne'
  have hinv_pos : ∀ v ∈ η, 0 < (f v)⁻¹ := fun v hv ↦ inv_pos.mpr (hf_pos v hv)
  have hconv_eq :=
    convexification_eq_convexHull_add_cone hsal hη_ne hη_cpt hη_sub hinv_cont hinv_pos
  have hK_pseudo := isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hinv_cont hinv_pos
  ext x; rw [mem_coneWulffShape, mem_copolar]; constructor
  · rintro ⟨hxP, hxη⟩ z hz; rw [hconv_eq] at hz; obtain ⟨h, hh, c, hc, rfl⟩ := hz
    have hconv_half : Convex ℝ {w : E | ⟪x, w⟫ ≤ -1} := fun a ha b hb r s hr hs _ ↦ by
      change ⟪x, r • a + s • b⟫ ≤ -1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have ha' : ⟪x, a⟫ ≤ -1 := ha; have hb' : ⟪x, b⟫ ≤ -1 := hb; nlinarith
    have hhc : ⟪x, h⟫ ≤ -1 := convexHull_min (by
      rintro _ ⟨v, hv, rfl⟩; change ⟪x, (f v)⁻¹ • v.1⟫ ≤ -1
      rw [real_inner_smul_right]; have hfv := hf_pos v hv
      calc (f v)⁻¹ * ⟪x, v.1⟫ ≤ (f v)⁻¹ * (-f v) :=
            mul_le_mul_of_nonneg_left (hxη v hv) (inv_nonneg.mpr hfv.le)
        _ = -1 := by field_simp [hfv.ne']) hconv_half hh
    have hxc : ⟪x, c⟫ ≤ 0 := mem_polarCone.mp hxP c hc
    rw [inner_add_right]; linarith
  · intro hcop; refine ⟨mem_polarCone.mpr fun c hc ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨v₀, hv₀⟩ := hη_ne
      have hy₀ : (f v₀)⁻¹ • v₀.1 ∈ convexification C η (fun v ↦ (f v)⁻¹) :=
        smul_mem_convexification hv₀
      by_contra hpos; push Not at hpos
      have hle : ∀ t : ℝ, 0 ≤ t → ⟪x, (f v₀)⁻¹ • v₀.1⟫ + t * ⟪x, c⟫ ≤ -1 := fun t ht ↦ by
        have h1 := hcop _ (hK_pseudo.add_mem_of_mem_cone hy₀ (C.smul_mem hc ht))
        rwa [inner_add_right, real_inner_smul_right (x := x) (y := c)] at h1
      set t : ℝ := (-⟪x, (f v₀)⁻¹ • v₀.1⟫) / ⟪x, c⟫
      rcases le_or_gt (-⟪x, (f v₀)⁻¹ • v₀.1⟫) 0 with hnum | hnum
      · linarith [hle 0 le_rfl]
      · have ht_val := hle t (div_nonneg hnum.le hpos.le)
        have hmul : t * ⟪x, c⟫ = -⟪x, (f v₀)⁻¹ • v₀.1⟫ := by dsimp [t]; field_simp [hpos.ne']
        linarith
    · have h1 := hcop _ (smul_mem_convexification (C := C) (η := η) (f := fun v ↦ (f v)⁻¹) hv)
      rw [real_inner_smul_right] at h1; have hfv := hf_pos v hv
      have hmul := mul_le_mul_of_nonneg_left h1 hfv.le
      rwa [← mul_assoc, mul_inv_cancel₀ hfv.ne', one_mul, mul_neg_one] at hmul

/-- Equation `(4.3)` (copolar of Wulff form): `[f]^\circ = \langle 1/f \rangle`. -/
theorem copolar_coneWulffShape_eq_convexification_inv {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) :
    copolar (coneWulffShape (polarCone C) η f) = convexification C η (fun v ↦ (f v)⁻¹) := by
  rw [coneWulffShape_eq_copolar_convexification_inv hsal hη_ne hη_cpt hη_sub hf_cont hf_pos]
  exact copolar_copolar hsal (isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub
    (hf_cont.inv₀ fun v hv ↦ (hf_pos v hv).ne') fun v hv ↦ inv_pos.mpr (hf_pos v hv))

/-- Equation `(4.3)` (copolar of convexification form): `\langle f \rangle^\circ = [1/f]`. -/
theorem copolar_convexification_eq_coneWulffShape_inv {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) :
    copolar (convexification C η f) = coneWulffShape (polarCone C) η (fun v ↦ (f v)⁻¹) := by
  have h := coneWulffShape_eq_copolar_convexification_inv hsal hη_ne hη_cpt hη_sub
    (hf_cont.inv₀ fun v hv ↦ (hf_pos v hv).ne') (fun v hv ↦ inv_pos.mpr (hf_pos v hv))
  simp only [Pi.inv_apply, inv_inv] at h
  exact h.symm

/-! ### Section 2: Lemma L4.a (continuity of convexification) -/

/-- **Lemma `L4.a`**: if `fseq j` and `f₀` are continuous positive functions on a nonempty compact
subset `η ⊆ omegaCone C` and `fseq` converges uniformly to `f₀` on `η`, then
`convexification C η (fseq j)` converges to `convexification C η f₀` as $C$-pseudo-cones. -/
theorem tendstoPseudoCone_convexification_of_tendstoUniformlyOn {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {v : E}
    (hv : -v ∈ interior (polarCone C : Set E))
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C)
    {fseq : ℕ → Metric.sphere (0 : E) 1 → ℝ} {f₀ : Metric.sphere (0 : E) 1 → ℝ}
    (hfseq_cont : ∀ j, ContinuousOn (fseq j) η) (hfseq_pos : ∀ j, ∀ u ∈ η, 0 < fseq j u)
    (hf₀_cont : ContinuousOn f₀ η) (hf₀_pos : ∀ u ∈ η, 0 < f₀ u)
    (hunif : TendstoUniformlyOn fseq f₀ atTop η) :
    TendstoPseudoCone C v (fun j ↦ convexification C η (fseq j)) (convexification C η f₀) := by
  obtain ⟨v₀, hv₀⟩ := hη_ne; set w : E := -v₀.1
  have hw : -w ∈ interior (polarCone (polarCone C) : Set E) := by
    rw [polarCone_polarCone]; simpa [w] using mem_omegaCone.mp (hη_sub hv₀)
  have hC_pol : ∃ p ∈ polarCone C, p ≠ 0 := by
    obtain ⟨p, hp, hp0⟩ := exists_nonzero_mem_interior_polarCone hsal ⟨v₀, hv₀⟩ hη_sub
    exact ⟨p, interior_subset hp, hp0⟩
  have hη_dual : η ⊆ omegaDualCone (polarCone C) := fun u hu ↦ by
    rw [omegaDualCone_eq_omegaCone_polarCone, polarCone_polarCone]; exact hη_sub hu
  have hwulff_lim := tendstoPseudoCone_coneWulffShape hC_pol hw ⟨v₀, hv₀⟩ hη_cpt hη_dual
    (fun j ↦ (hfseq_cont j).inv₀ fun u hu ↦ (hfseq_pos j u hu).ne')
    (fun j u hu ↦ inv_pos.mpr (hfseq_pos j u hu))
    (hf₀_cont.inv₀ fun u hu ↦ (hf₀_pos u hu).ne')
    (fun u hu ↦ inv_pos.mpr (hf₀_pos u hu))
    (tendstoUniformlyOn_inv_of_pos ⟨v₀, hv₀⟩ hη_cpt hf₀_cont hf₀_pos hunif)
  have hcop_lim : TendstoPseudoCone (polarCone C) w
      (fun j ↦ copolar (convexification C η (fseq j))) (copolar (convexification C η f₀)) := by
    have hfun : (fun j ↦ copolar (convexification C η (fseq j))) =
        fun j ↦ coneWulffShape (polarCone C) η (fun u ↦ (fseq j u)⁻¹) := funext fun j ↦
      copolar_convexification_eq_coneWulffShape_inv hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub
        (hfseq_cont j) (hfseq_pos j)
    rwa [hfun, copolar_convexification_eq_coneWulffShape_inv hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub
      hf₀_cont hf₀_pos]
  exact (tendstoPseudoCone_copolar_iff hsal hint hv hw
    (fun j ↦ isCPseudoCone_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub (hfseq_cont j)
      (hfseq_pos j))
    (isCPseudoCone_convexification hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hf₀_cont hf₀_pos)).mpr hcop_lim

end ConvexificationInner

/-! ### Section 3: C-defined pseudo-cones, duality (4.3b), and Lemma 4.0a -/

section CDefinedPseudoCones

variable {E : Type*} [NormedAddCommGroup E]

/-- A $C$-pseudo-cone `K` is **$C$-defined by `η`** ($K \in \mathcal{K}^*(C, \eta)$) if `K`
equals the convexification associated with `(C, η, fun v ↦ pseudoRadialFun K v.1)`. -/
def IsCDefinedBy [NormedSpace ℝ E] (C : ProperCone ℝ E)
    (η : Set (Metric.sphere (0 : E) 1)) (K : Set E) : Prop :=
  IsCPseudoCone C K ∧ K = convexification C η (fun v ↦ pseudoRadialFun K v.1)

/-- Definitional unfolding of `IsCDefinedBy`. -/
theorem isCDefinedBy_def [NormedSpace ℝ E] (C : ProperCone ℝ E)
    (η : Set (Metric.sphere (0 : E) 1)) (K : Set E) : IsCDefinedBy C η K =
      (IsCPseudoCone C K ∧ K = convexification C η (fun v ↦ pseudoRadialFun K v.1)) := by rfl

@[simp, grind =]
theorem isCDefinedBy_iff [NormedSpace ℝ E] {C : ProperCone ℝ E}
    {η : Set (Metric.sphere (0 : E) 1)} {K : Set E} : IsCDefinedBy C η K ↔
      IsCPseudoCone C K ∧ K = convexification C η (fun v ↦ pseudoRadialFun K v.1) := by rfl

/-- A set $C$-defined by `η` is a $C$-pseudo-cone. -/
theorem IsCDefinedBy.isCPseudoCone [NormedSpace ℝ E] {C : ProperCone ℝ E}
    {η : Set (Metric.sphere (0 : E) 1)} {K : Set E} (hK : IsCDefinedBy C η K) :
    IsCPseudoCone C K := hK.1

/-- A set $C$-defined by `η` equals the convexification of its radial function on `η`. -/
theorem IsCDefinedBy.eq_convexification [NormedSpace ℝ E] {C : ProperCone ℝ E}
    {η : Set (Metric.sphere (0 : E) 1)} {K : Set E} (hK : IsCDefinedBy C η K) :
    K = convexification C η (fun v ↦ pseudoRadialFun K v.1) := hK.2

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Equation `(4.3b)`: for a $C$-pseudo-cone `K`, `K` is $C$-defined by `η` iff `copolar K` is
`(polarCone C)`-determined by `η`. -/
theorem isCDetermined_copolar_iff_isCDefinedBy {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {K : Set E} (hK : IsCPseudoCone C K) :
    IsCDefinedBy C η K ↔ IsCDetermined (polarCone C) η (copolar K) := by
  have hf_cont : ContinuousOn (fun v : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K v.1) η :=
    (continuousOn_pseudoRadialFun_omegaCone hK).mono hη_sub
  have hf_pos : ∀ v ∈ η, 0 < pseudoRadialFun K v.1 := fun v hv ↦
    (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (omegaCone_subset_omegaConeSet hK (hη_sub hv))).1
  have hconv_cop : copolar (convexification C η (fun v ↦ pseudoRadialFun K v.1)) =
      coneTrunc (polarCone C) η (copolar K) := by
    rw [copolar_convexification_eq_coneWulffShape_inv hsal hη_ne hη_cpt hη_sub hf_cont hf_pos,
      coneTrunc_eq_coneWulffShape]
    ext y; simp only [mem_coneWulffShape]
    refine and_congr_right fun _ ↦ forall₂_congr fun v hv ↦ ?_
    rw [absPseudoSupportFun_copolar_eq_inv_pseudoRadialFun hsal hK (hη_sub hv)]
  constructor
  · intro hdef; refine ⟨isCPseudoCone_copolar hsal hK, ?_⟩
    rw [← coneTrunc_def, ← hconv_cop, ← hdef.eq_convexification]
  · intro hdet; refine ⟨hK, ?_⟩
    have hcop_eq : copolar K = copolar (convexification C η (fun v ↦ pseudoRadialFun K v.1)) := by
      rw [hconv_cop, ← hdet.eq_coneTrunc]
    have hbip := congrArg copolar hcop_eq
    have hK_conv := isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos
    rwa [copolar_copolar hsal hK, copolar_copolar hsal hK_conv] at hbip

/-- Every convexification `convexification C η f` is $C$-defined by `η`. -/
theorem isCDefinedBy_convexification {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {f : Metric.sphere (0 : E) 1 → ℝ} (hf_cont : ContinuousOn f η)
    (hf_pos : ∀ v ∈ η, 0 < f v) :
    IsCDefinedBy C η (convexification C η f) := by
  have hK := isCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos
  refine ⟨hK, subset_antisymm ?_ ?_⟩
  · intro y hy; rw [mem_convexification]; intro K' hK' hK'gen
    refine mem_convexification.mp hy K' hK' fun v hv ↦ ?_
    have hrpos := (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
      (omegaCone_subset_omegaConeSet hK (hη_sub hv))).1
    have hr_le := pseudoRadialFun_convexification_le C η f hv (hf_pos v hv)
    have hsmul := hK'.isPseudoCone.smul_mem_of_one_le (hK'gen v hv) ((one_le_div hrpos).mpr hr_le)
    rwa [smul_smul, div_mul_cancel₀ _ hrpos.ne'] at hsmul
  · exact fun y hy ↦ mem_convexification.mp hy (convexification C η f) hK fun v hv ↦
      (exists_smul_eq_pseudoRadialFun hK.isPseudoCone
        (omegaCone_subset_omegaConeSet hK (hη_sub hv))).2.1

/-- Every $C$-pseudo-cone $C$-defined by a nonempty compact `η ⊆ omegaCone C` is internal. -/
theorem isInternalCPseudoCone_of_isCDefinedBy {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {K : Set E} (hK : IsCDefinedBy C η K) :
    IsInternalCPseudoCone C K := by
  have hf_cont := (continuousOn_pseudoRadialFun_omegaCone hK.isCPseudoCone).mono hη_sub
  have hf_pos : ∀ v ∈ η, 0 < pseudoRadialFun K v.1 := fun v hv ↦
    (exists_smul_eq_pseudoRadialFun hK.isCPseudoCone.isPseudoCone
      (omegaCone_subset_omegaConeSet hK.isCPseudoCone (hη_sub hv))).1
  rw [hK.eq_convexification]
  exact isInternalCPseudoCone_convexification hsal hη_ne hη_cpt hη_sub hf_cont hf_pos

/-- **Lemma `4.0a` (support-direction inclusion)**: for a $C$-pseudo-cone `K` $C$-defined by a
nonempty compact `η ⊆ omegaCone C`, every outer unit normal at $r_K(v)$ for $v \in \eta^c$ lies
either in $\partial C^\circ$ or in `singularDualDirections C K`. -/
theorem radialGaussImage_compl_subset_of_isCDefinedBy {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {K : Set E} (hK : IsCDefinedBy C η K) :
    radialGaussImage C K ηᶜ ⊆
      {u : Metric.sphere (0 : E) 1 | u.1 ∈ frontier (polarCone C : Set E)} ∪
        singularDualDirections C K := by
  intro u hu; obtain ⟨v, ⟨hv_not, hv_om⟩, hnor⟩ := mem_radialGaussImage.mp hu
  have hK_pseudo := hK.isCPseudoCone
  have hu_cl : u ∈ closure (omegaDualCone C) := by
    simpa using hnor.mem_closure_omegaDualCone hsal hK_pseudo
  by_cases hu_om : u ∈ omegaDualCone C
  · refine Or.inr ⟨hu_om, fun hsub ↦ ?_⟩
    set y : E := pseudoRadialMap K v
    have hy_rev : y ∈ revSphericalImage K {u} :=
      (mem_revSphericalImage_iff_exists_isPseudoOuterNormal hK_pseudo
        (Set.singleton_subset_iff.mpr (subset_closure hu_om))).mpr ⟨u, rfl, hnor⟩
    have hf_cont := (continuousOn_pseudoRadialFun_omegaCone hK_pseudo).mono hη_sub
    have hf_pos : ∀ w ∈ η, 0 < pseudoRadialFun K w.1 := fun w hw ↦
      (exists_smul_eq_pseudoRadialFun hK_pseudo.isPseudoCone
        (omegaCone_subset_omegaConeSet hK_pseudo (hη_sub hw))).1
    have hK_conv : K = convexHull ℝ (pseudoRadialMap K '' η) + (C : Set E) := by
      have himg : (fun w : Metric.sphere (0 : E) 1 ↦ pseudoRadialFun K w.1 • w.1) '' η =
          pseudoRadialMap K '' η := by ext z; simp [pseudoRadialMap_def]
      have hrep :=
        convexification_eq_convexHull_add_cone hsal hη_ne hη_cpt hη_sub hf_cont hf_pos
      rw [← himg, ← hrep, ← hK.eq_convexification]
    obtain ⟨z, hz_hull, c, hc, hy_eq⟩ :=
      Set.mem_add.mp (hK_conv ▸ hK_pseudo.isClosed.frontier_subset hnor.mem_frontier)
    have hmemK : ∀ w ∈ η, pseudoRadialMap K w ∈ K := fun w hw ↦ by
      rw [pseudoRadialMap_def]
      exact (exists_smul_eq_pseudoRadialFun hK_pseudo.isPseudoCone
        (omegaCone_subset_omegaConeSet hK_pseudo (hη_sub hw))).2.1
    have hzK : z ∈ K :=
      convexHull_min (by rintro _ ⟨w, hw, rfl⟩; exact hmemK w hw) hK_pseudo.convex hz_hull
    have hc0 : c = 0 := by
      by_contra hne
      have hlt := (interior_polarCone_iff C u.1).mp (mem_omegaDualCone.mp hu_om) c hc hne
      have hle : ⟪z, u.1⟫ ≤ ⟪y, u.1⟫ := hnor.inner_le hzK
      rw [← hy_eq, inner_add_left] at hle; rw [real_inner_comm] at hlt; linarith
    have hy_hull : y ∈ convexHull ℝ (pseudoRadialMap K '' η) := by
      simpa [← hy_eq, hc0] using hz_hull
    obtain ⟨ι, _, w, z', hw_nonneg, hw_sum, hz'_mem, hsum_eq⟩ :=
      (mem_convexHull_iff_exists_fintype (R := ℝ)).mp hy_hull
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, 0 < w i₀ := by
      by_contra hnone; push Not at hnone
      have hle0 : ∑ i : ι, w i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnone i
      linarith
    have hle_y : ∀ i : ι, ⟪z' i, u.1⟫ ≤ ⟪y, u.1⟫ := fun i ↦ by
      obtain ⟨wi, hwi, hwi_eq⟩ := hz'_mem i; exact hnor.inner_le (hwi_eq ▸ hmemK wi hwi)
    have hsum_zero : ∑ i : ι, w i * (⟪y, u.1⟫ - ⟪z' i, u.1⟫) = 0 := by
      have h1 : ∑ i : ι, w i * ⟪z' i, u.1⟫ = ⟪y, u.1⟫ := by
        rw [← hsum_eq, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]
      have h2 : ∑ i : ι, w i * ⟪y, u.1⟫ = ⟪y, u.1⟫ := by rw [← Finset.sum_mul, hw_sum, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw_nonneg i) (sub_nonneg.mpr (hle_y i))).mp hsum_zero i₀ (Finset.mem_univ i₀)
    have hinner_eq : ⟪z' i₀, u.1⟫ = ⟪y, u.1⟫ := by
      rcases mul_eq_zero.mp hterm_zero with hw0 | hdiff0 <;> linarith [hi₀]
    obtain ⟨v₀, hv₀_η, hv₀_eq⟩ := hz'_mem i₀
    have hv₀_fr : z' i₀ ∈ frontier K := hv₀_eq ▸ pseudoRadialMap_mem_frontier
      hK_pseudo.isPseudoCone (omegaCone_subset_omegaConeSet hK_pseudo (hη_sub hv₀_η))
    have hz₀_rev : z' i₀ ∈ revSphericalImage K {u} :=
      mem_revSphericalImage.mpr ⟨hv₀_fr, u, rfl, hinner_eq ▸ hnor.eq_pseudoSupportFun hK_pseudo⟩
    have hne : z' i₀ ≠ y := fun heq ↦ hv_not ((pseudoRadialMap_injOn hK_pseudo.isPseudoCone
      (omegaCone_subset_omegaConeSet hK_pseudo (hη_sub hv₀_η))
      (omegaCone_subset_omegaConeSet hK_pseudo hv_om) (hv₀_eq.trans heq)) ▸ hv₀_η)
    exact hne (hsub hz₀_rev hy_rev)
  · refine Or.inl ?_
    rw [closure_omegaDualCone_eq hsal] at hu_cl; rw [mem_omegaDualCone] at hu_om
    exact (polarCone C).isClosed.frontier_eq.symm ▸ ⟨hu_cl, hu_om⟩

/-- **Lemma `4.0a`**: for a $C$-pseudo-cone `K` that is $C$-defined by a nonempty compact subset
`η ⊆ omegaCone C`, the Gauss image measure $\lambda(K, \cdot)$ is concentrated on `η`, i.e.,
$\lambda(K, \eta^c) = 0$. -/
theorem gaussImageMeasure_compl_eq_zero_of_isCDefinedBy [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {η : Set (Metric.sphere (0 : E) 1)} (hη_ne : η.Nonempty) (hη_cpt : IsCompact η)
    (hη_sub : η ⊆ omegaCone C) {K : Set E} (hK : IsCDefinedBy C η K) :
    gaussImageMeasure C lam K ηᶜ = 0 := by
  obtain ⟨v₀, hv₀⟩ := hη_ne
  exact gaussImageMeasure_eq_zero_of_radialGaussImage_subset hdim hsal
    ⟨v₀.1, mem_omegaCone.mp (hη_sub hv₀)⟩ hlam hK.isCPseudoCone
    hη_cpt.isClosed.measurableSet.compl
    (radialGaussImage_compl_subset_of_isCDefinedBy hsal ⟨v₀, hv₀⟩ hη_cpt hη_sub hK)

end CDefinedPseudoCones

end Papers.arxiv_2412_06005
