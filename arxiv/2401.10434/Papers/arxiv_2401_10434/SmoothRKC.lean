module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boyong Long, "Some coefficient estimates on
   complex valued kernel $\alpha$-harmonic mappings", arXiv:2401.10434v1,
   https://arxiv.org/abs/2401.10434v1, DOI: https://doi.org/10.1007/s00605-026-02245-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import Papers.arxiv_2401_10434.Kernel
public import Papers.arxiv_2401_10434.SmoothRKCFourier

import PaperLib.Analysis.HarmonicMapping.Basic
import Papers.arxiv_2401_10434.SmoothRKCHopf
import Papers.arxiv_2401_10434.SmoothRKCJacobian
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Smooth ($C^3$) Radó--Kneser--Choquet Theorem for Harmonic Poisson Extensions

This module completes the smooth ($C^3$) Radó--Kneser--Choquet theorem (Step 4) for the harmonic
($\alpha = 0$) Poisson extension `rkcPoisson θ` of a smooth circle diffeomorphism
$f(\varphi) = e^{i\theta(\varphi)}$ satisfying $\theta \in C^3(\mathbb{R})$,
$\theta(\varphi + 2\pi) = \theta(\varphi) + 2\pi$, and $\theta'(\varphi) > 0$, supporting the
sharpness construction for Theorem 1.2 (`HeinzLemma.lean`) in Boyong Long, *"Some coefficient
estimates on complex valued kernel $\alpha$-harmonic mappings"* (`arXiv:2401.10434`):

- `fiber_finite_of_mem_disk` and `fiber_ncard_locally_constant`: compactness of interior fibers
  and invariance of domain show that the fiber cardinality $w \mapsto \#\{z \in \mathbb{D} :
  u(z) = w\}$ is finite and locally constant on $\mathbb{D}$.
- `rkc_smooth_circle_diffeo`: matching the locally constant fiber cardinality against a point near
  the boundary $z = 1$ (from `rkc_hopf_inj_near_one`) yields fiber cardinality $1$ everywhere on
  $\mathbb{D}$, hence `rkcPoisson θ` is $0$-harmonic, sense-preserving, univalent, and maps
  $\mathbb{D}$ onto $\mathbb{D}$.

All declarations are formalized under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2401_10434

/-! ### Step 4: Fiber Cardinality, Global Univalence, and Surjectivity onto $\mathbb{D}$ -/

private lemma fiber_finite_of_mem_disk {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) {w : ℂ} (hw : w ∈ Complex.openUnitDisk) :
    ({z ∈ Complex.openUnitDisk | rkcPoisson θ z = w}).Finite := by
  let S : Set ℂ := {z ∈ Complex.openUnitDisk | rkcPoisson θ z = w}
  let S_cb : Set ℂ := {z ∈ closedBall (0 : ℂ) 1 | rkcExt θ z = w}
  have hS_eq : S = S_cb := by
    ext z
    refine ⟨fun hz ↦ ⟨ball_subset_closedBall hz.1, by
      rw [← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hz.1]; exact hz.2⟩, fun hz ↦ ?_⟩
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
    rcases eq_or_lt_of_le hz1 with heq | hlt
    · obtain ⟨φ, _, hφ⟩ := rkc_exists_unitCircleParam_mem_Ico heq 0
      exfalso
      have hnorm : ‖rkcExt θ z‖ = 1 := by
        rw [← hφ, rkcExt_unitCircleParam hθ_c3 hθ_per, rkcBoundary_norm]
      rw [hz.2] at hnorm
      linarith [Complex.mem_openUnitDisk_iff.mp hw]
    · have hz_disk : z ∈ Complex.openUnitDisk := Complex.mem_openUnitDisk_iff.mpr hlt
      refine ⟨hz_disk, ?_⟩
      rw [rkcPoisson_eq_rkcExt hθ_c3 hθ_per hz_disk]
      exact hz.2
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    have hc := (continuousOn_rkcExt_closedBall hθ_c3 hθ_per).2.2.1
    have hS_cb_eq : S_cb = closedBall (0 : ℂ) 1 ∩ rkcExt θ ⁻¹' {w} := by ext z; rfl
    rw [hS_cb_eq]
    exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      Set.inter_subset_left
  have ha := analyticOnNhd_rkcHol_anti_ball hθ_c3 hθ_per
  have hharm : InnerProductSpace.HarmonicOnNhd (rkcExt θ) (ball (0 : ℂ) 1) := by
    have heq : (fun z ↦ rkcHol θ z + (starRingEnd ℂ) (rkcAnti θ z)) = rkcExt θ :=
      funext fun z ↦ (rkcExt_apply θ z).symm
    rw [← heq]
    exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd ha.1 ha.2.1
  have hdisc : ∀ z ∈ S, ∃ U, IsOpen U ∧ z ∈ U ∧ U ∩ S ⊆ {z} := by
    intro z hz
    have hJ_ne : Complex.complexJacobian (rkcExt θ) z ≠ 0 := by
      have hev : rkcExt θ =ᶠ[𝓝 z] rkcPoisson θ :=
        Filter.eventuallyEq_of_mem (Complex.isOpen_openUnitDisk.mem_nhds hz.1)
          fun y hy ↦ (rkcPoisson_eq_rkcExt hθ_c3 hθ_per hy).symm
      have hf : fderiv ℝ (rkcExt θ) z = fderiv ℝ (rkcPoisson θ) z := hev.fderiv_eq
      have hjeq : Complex.complexJacobian (rkcExt θ) z =
          Complex.complexJacobian (rkcPoisson θ) z := by
        simp only [Complex.complexJacobian_apply, Complex.planarWirtingerDeriv_eq_fderiv,
          Complex.planarWirtingerDerivBar_eq_fderiv, hf]
      rw [hjeq]
      exact complexJacobian_rkcPoisson_ne_zero hθ_c3 hθ_per hθ_deriv hz.1
    obtain ⟨U, hU_nhds, hU_open, hU_inj⟩ :=
      Complex.exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero
        (hharm z hz.1) hJ_ne
    refine ⟨U ∩ Complex.openUnitDisk, hU_open.inter Complex.isOpen_openUnitDisk,
      ⟨mem_of_mem_nhds hU_nhds, hz.1⟩, fun y ⟨hyU, hyS⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff]
    refine hU_inj hyU.1 (mem_of_mem_nhds hU_nhds) ?_
    rw [← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hyS.1,
      ← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hz.1, hyS.2, hz.2]
  have hdisc' : ∀ z : S, ∃ U, IsOpen U ∧ z.1 ∈ U ∧ U ∩ S ⊆ {z.1} := fun z ↦ hdisc z.1 z.2
  choose U hU using hdisc'
  obtain ⟨T, hT_cov⟩ := hS_comp.elim_finite_subcover (fun z : S ↦ U z) (fun z ↦ (hU z).1)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hU ⟨x, hx⟩).2.1⟩
  have hS_sub : S ⊆ ((T.image Subtype.val : Finset ℂ) : Set ℂ) := by
    intro x hx
    obtain ⟨z, hzT, hxz⟩ := Set.mem_iUnion₂.mp (hT_cov hx)
    have hzx : x ∈ ({z.1} : Set ℂ) := (hU z).2.2 ⟨hxz, hx⟩
    rw [Set.mem_singleton_iff] at hzx
    rw [hzx, Finset.mem_coe, Finset.mem_image]
    exact ⟨z, hzT, rfl⟩
  exact (T.image Subtype.val).finite_toSet.subset hS_sub

private lemma fiber_ncard_locally_constant {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) {w₀ : ℂ} (hw₀ : w₀ ∈ Complex.openUnitDisk) :
    ∃ V, IsOpen V ∧ w₀ ∈ V ∧ V ⊆ Complex.openUnitDisk ∧
      ∀ w ∈ V, ({z ∈ Complex.openUnitDisk | rkcPoisson θ z = w}).ncard =
        ({z ∈ Complex.openUnitDisk | rkcPoisson θ z = w₀}).ncard := by
  let S : ℂ → Set ℂ := fun w ↦ {z ∈ Complex.openUnitDisk | rkcPoisson θ z = w}
  have hF_fin := fiber_finite_of_mem_disk hθ_c3 hθ_per hθ_deriv hw₀
  let F : Finset ℂ := hF_fin.toFinset
  have hF_iff (z : ℂ) : z ∈ F ↔ z ∈ S w₀ := Set.Finite.mem_toFinset hF_fin
  have ha := analyticOnNhd_rkcHol_anti_ball hθ_c3 hθ_per
  have hharm : InnerProductSpace.HarmonicOnNhd (rkcExt θ) (ball (0 : ℂ) 1) := by
    have heq : (fun z ↦ rkcHol θ z + (starRingEnd ℂ) (rkcAnti θ z)) = rkcExt θ :=
      funext fun z ↦ (rkcExt_apply θ z).symm
    rw [← heq]
    exact Complex.harmonicOnNhd_add_conj_of_analyticOnNhd ha.1 ha.2.1
  have hloc : ∀ z : F, ∃ r : ℝ, 0 < r ∧ ball z.1 r ⊆ Complex.openUnitDisk ∧
      Set.InjOn (rkcPoisson θ) (ball z.1 r) := by
    intro z
    have hz_S : z.1 ∈ S w₀ := (hF_iff z.1).mp z.2
    have hJ_ne : Complex.complexJacobian (rkcExt θ) z.1 ≠ 0 := by
      have hev : rkcExt θ =ᶠ[𝓝 z.1] rkcPoisson θ :=
        Filter.eventuallyEq_of_mem (Complex.isOpen_openUnitDisk.mem_nhds hz_S.1)
          fun y hy ↦ (rkcPoisson_eq_rkcExt hθ_c3 hθ_per hy).symm
      have hf : fderiv ℝ (rkcExt θ) z.1 = fderiv ℝ (rkcPoisson θ) z.1 := hev.fderiv_eq
      have hjeq : Complex.complexJacobian (rkcExt θ) z.1 =
          Complex.complexJacobian (rkcPoisson θ) z.1 := by
        simp only [Complex.complexJacobian_apply, Complex.planarWirtingerDeriv_eq_fderiv,
          Complex.planarWirtingerDerivBar_eq_fderiv, hf]
      rw [hjeq]
      exact complexJacobian_rkcPoisson_ne_zero hθ_c3 hθ_per hθ_deriv hz_S.1
    obtain ⟨U, hU_nhds, hU_open, hU_inj⟩ :=
      Complex.exists_mem_nhds_injOn_of_harmonicAt_complexJacobian_ne_zero
        (hharm z.1 hz_S.1) hJ_ne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp
      (hU_open.inter Complex.isOpen_openUnitDisk) z.1 ⟨mem_of_mem_nhds hU_nhds, hz_S.1⟩
    refine ⟨r, hr_pos, hr_sub.trans Set.inter_subset_right, fun x hx y hy heq ↦ ?_⟩
    refine hU_inj (hr_sub hx).1 (hr_sub hy).1 ?_
    rw [← rkcPoisson_eq_rkcExt hθ_c3 hθ_per (hr_sub hx).2,
      ← rkcPoisson_eq_rkcExt hθ_c3 hθ_per (hr_sub hy).2, heq]
  choose r₁ hr₁ using hloc
  let d_sep : ℝ :=
    if h : F.offDiag.Nonempty then
      F.offDiag.inf' h fun p ↦ dist p.1 p.2 / 3
    else 1
  have hd_sep_pos : 0 < d_sep := by
    dsimp only [d_sep]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro p hp
      rw [Finset.mem_offDiag] at hp
      exact div_pos (dist_pos.mpr hp.2.2) (by norm_num)
    · exact one_pos
  have hd_sep_le : ∀ z₁ ∈ F, ∀ z₂ ∈ F, z₁ ≠ z₂ → d_sep ≤ dist z₁ z₂ / 3 := by
    intro z₁ hz₁ z₂ hz₂ hne
    have hmem : (z₁, z₂) ∈ F.offDiag := Finset.mem_offDiag.mpr ⟨hz₁, hz₂, hne⟩
    have hne_off : F.offDiag.Nonempty := ⟨(z₁, z₂), hmem⟩
    dsimp only [d_sep]
    split_ifs
    exact Finset.inf'_le _ hmem
  let r : F → ℝ := fun z ↦ min (r₁ z) d_sep
  have hr_pos (z : F) : 0 < r z := lt_min (hr₁ z).1 hd_sep_pos
  have hr_disk (z : F) : ball z.1 (r z) ⊆ Complex.openUnitDisk :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans (hr₁ z).2.1
  have hr_inj (z : F) : Set.InjOn (rkcPoisson θ) (ball z.1 (r z)) :=
    (hr₁ z).2.2.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hB_disj : ∀ z₁ z₂ : F, z₁ ≠ z₂ → Disjoint (ball z₁.1 (r z₁)) (ball z₂.1 (r z₂)) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : dist x z₁.1 < dist z₁.1 z₂.1 / 3 :=
      lt_of_lt_of_le hx₁ ((min_le_right _ _).trans
        (hd_sep_le z₁.1 z₁.2 z₂.1 z₂.2 (Subtype.coe_ne_coe.mpr hne)))
    have h2 : dist x z₂.1 < dist z₁.1 z₂.1 / 3 :=
      lt_of_lt_of_le hx₂ ((min_le_right _ _).trans
        (hd_sep_le z₁.1 z₁.2 z₂.1 z₂.2 (Subtype.coe_ne_coe.mpr hne)))
    have htri := dist_triangle z₁.1 x z₂.1
    rw [dist_comm z₁.1 x] at htri
    linarith [dist_nonneg (x := z₁.1) (y := z₂.1)]
  let V_of : F → Set ℂ := fun z ↦ rkcPoisson θ '' ball z.1 (r z)
  have hV_open (z : F) : IsOpen (V_of z) := by
    have hu_cont : ContinuousOn (rkcPoisson θ) (ball z.1 (r z)) :=
      (continuousOn_rkcExt_closedBall hθ_c3 hθ_per).2.2.1.mono
        ((hr_disk z).trans ball_subset_closedBall) |>.congr fun x hx ↦
          rkcPoisson_eq_rkcExt hθ_c3 hθ_per (hr_disk z hx)
    exact isOpen_ball.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      hu_cont (hr_inj z) rfl
  have hw₀_V (z : F) : w₀ ∈ V_of z :=
    ⟨z.1, mem_ball_self (hr_pos z), ((hF_iff z.1).mp z.2).2⟩
  let U_union : Set ℂ := ⋃ z : F, ball z.1 (r z)
  let K : Set ℂ := closedBall (0 : ℂ) 1 \ U_union
  have hU_open : IsOpen U_union := isOpen_iUnion fun z ↦ isOpen_ball
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).diff hU_open
  have hK_sub : K ⊆ closedBall (0 : ℂ) 1 := Set.sdiff_subset
  have hc := (continuousOn_rkcExt_closedBall hθ_c3 hθ_per).2.2.1
  have hImg_comp : IsCompact (rkcExt θ '' K) := hK_comp.image_of_continuousOn (hc.mono hK_sub)
  have hw₀_not_K : w₀ ∉ rkcExt θ '' K := by
    rintro ⟨x, hxK, hxw⟩
    have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hxK.1
    rcases eq_or_lt_of_le hx1 with heq | hlt
    · obtain ⟨φ, _, hφ⟩ := rkc_exists_unitCircleParam_mem_Ico heq 0
      have hnorm : ‖rkcExt θ x‖ = 1 := by
        rw [← hφ, rkcExt_unitCircleParam hθ_c3 hθ_per, rkcBoundary_norm]
      rw [hxw] at hnorm
      linarith [Complex.mem_openUnitDisk_iff.mp hw₀]
    · have hx_disk : x ∈ Complex.openUnitDisk := Complex.mem_openUnitDisk_iff.mpr hlt
      have hx_S : x ∈ S w₀ := ⟨hx_disk, by
        rw [rkcPoisson_eq_rkcExt hθ_c3 hθ_per hx_disk]; exact hxw⟩
      have hx_F : x ∈ F := (hF_iff x).mpr hx_S
      exact hxK.2 (Set.mem_iUnion.mpr ⟨⟨x, hx_F⟩, mem_ball_self (hr_pos ⟨x, hx_F⟩)⟩)
  let V : Set ℂ := Complex.openUnitDisk ∩ (rkcExt θ '' K)ᶜ ∩ ⋂ z : F, V_of z
  have hV_open_tot : IsOpen V :=
    (Complex.isOpen_openUnitDisk.inter hImg_comp.isClosed.isOpen_compl).inter
      (isOpen_iInter_of_finite hV_open)
  have hw₀_V_tot : w₀ ∈ V := ⟨⟨hw₀, hw₀_not_K⟩, Set.mem_iInter.mpr hw₀_V⟩
  refine ⟨V, hV_open_tot, hw₀_V_tot, Set.inter_subset_left.trans Set.inter_subset_left,
    fun w hw ↦ ?_⟩
  have hw_V (z : F) : w ∈ V_of z := Set.mem_iInter.mp hw.2 z
  have hg_ex : ∀ z : F, ∃! y : ℂ, y ∈ ball z.1 (r z) ∧ rkcPoisson θ y = w := by
    intro z
    obtain ⟨y, hyB, hyw⟩ := hw_V z
    exact ⟨y, ⟨hyB, hyw⟩, fun y' ⟨hy'B, hy'w⟩ ↦ hr_inj z hy'B hyB (hy'w.trans hyw.symm)⟩
  let g : F → ℂ := fun z ↦ (hg_ex z).choose
  have hg_spec (z : F) : g z ∈ ball z.1 (r z) ∧ rkcPoisson θ (g z) = w :=
    (hg_ex z).choose_spec.1
  have hg_inj : Function.Injective g := by
    intro z₁ z₂ heq
    by_contra hne
    have h1 := (hg_spec z₁).1
    have h2 := (hg_spec z₂).1
    rw [heq] at h1
    exact (Set.disjoint_left.mp (hB_disj z₁ z₂ hne)) h1 h2
  have hg_img : Set.range g = S w := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨hr_disk z (hg_spec z).1, (hg_spec z).2⟩
    · intro hy
      have hy_not_K : y ∉ K := by
        intro hyK
        apply hw.1.2
        refine ⟨y, hyK, ?_⟩
        rw [← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hy.1]
        exact hy.2
      have hy_cb : y ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hy.1
      have hy_U : y ∈ U_union := by
        by_contra hnu
        exact hy_not_K ⟨hy_cb, hnu⟩
      obtain ⟨z, hzB⟩ := Set.mem_iUnion.mp hy_U
      refine ⟨z, ?_⟩
      exact ((hg_ex z).choose_spec.2 y ⟨hzB, hy.2⟩).symm
  have hnc_g : (S w).ncard = Fintype.card F := by
    rw [← hg_img, Set.ncard_range_of_injective hg_inj, Nat.card_eq_fintype_card]
  have hF_card : (S w₀).ncard = Fintype.card F := by
    have hS_eq : S w₀ = (F : Set ℂ) := by ext z; exact (hF_iff z).symm
    rw [hS_eq, Set.ncard_coe_finset, Fintype.card_coe]
  exact hnc_g.trans hF_card.symm

/-- **Smooth ($C^3$) Radó--Kneser--Choquet theorem** for the harmonic ($\alpha = 0$) Poisson
integral `rkcPoisson θ`: if $\theta \in C^3(\mathbb{R})$ satisfies
$\theta(\varphi + 2\pi) = \theta(\varphi) + 2\pi$ and $\theta'(\varphi) > 0$ everywhere, then
`rkcPoisson θ` is $0$-harmonic (`IsAlphaHarmonic 0`) with series `HasAlphaSeries 0 _ (rkcCoeff θ)`,
is sense-preserving on `Complex.openUnitDisk`, is injective on `Complex.openUnitDisk`, and maps
`Complex.openUnitDisk` onto `Complex.openUnitDisk`. -/
theorem rkc_smooth_circle_diffeo {θ : ℝ → ℝ} (hθ_c3 : ContDiff ℝ 3 θ)
    (hθ_per : ∀ φ : ℝ, θ (φ + 2 * Real.pi) = θ φ + 2 * Real.pi)
    (hθ_deriv : ∀ φ : ℝ, 0 < deriv θ φ) :
    HasAlphaSeries 0 (rkcPoisson θ) (rkcCoeff θ) ∧
      IsAlphaHarmonic 0 (rkcPoisson θ) ∧
      IsAlphaSensePreservingOnDisk (rkcPoisson θ) ∧
      Set.InjOn (rkcPoisson θ) Complex.openUnitDisk ∧
      rkcPoisson θ '' Complex.openUnitDisk = Complex.openUnitDisk := by
  let S : ℂ → Set ℂ := fun w ↦ {z ∈ Complex.openUnitDisk | rkcPoisson θ z = w}
  let N : Complex.openUnitDisk → ℕ := fun w ↦ (S w.1).ncard
  have hN_cont : Continuous N := by
    rw [continuous_discrete_rng]
    intro n
    rw [isOpen_iff_forall_mem_open]
    intro w₀ hw₀
    obtain ⟨V, hV_open, hw₀_V, hV_sub, hV_eq⟩ :=
      fiber_ncard_locally_constant hθ_c3 hθ_per hθ_deriv w₀.2
    refine ⟨Subtype.val ⁻¹' V, fun w hw ↦ ?_, hV_open.preimage continuous_subtype_val, hw₀_V⟩
    change (S w.1).ncard = n
    rw [hV_eq w.1 hw]
    exact hw₀
  have hpre : IsPreconnected (Set.univ : Set Complex.openUnitDisk) := by
    have hball : IsPreconnected Complex.openUnitDisk := by
      rw [Complex.openUnitDisk_def]; exact (convex_ball (0 : ℂ) 1).isPreconnected
    have : PreconnectedSpace Complex.openUnitDisk := isPreconnected_iff_preconnectedSpace.mp hball
    exact isPreconnected_univ
  obtain ⟨⟨ρ, hρ_pos, hρ_inj⟩, _⟩ := rkc_hopf_inj_near_one hθ_c3 hθ_per hθ_deriv
  let w₁ : ℂ := rkcExt θ 1
  have hw₁_norm : ‖w₁‖ = 1 := by
    dsimp only [w₁]; rw [rkcExt_one_eq hθ_c3 hθ_per, rkcBoundary_norm]
  let K₁ : Set ℂ := closedBall (0 : ℂ) 1 \ ball 1 ρ
  have hK₁_comp : IsCompact K₁ := (isCompact_closedBall (0 : ℂ) 1).diff isOpen_ball
  have hc := (continuousOn_rkcExt_closedBall hθ_c3 hθ_per).2.2.1
  have hImg₁_comp : IsCompact (rkcExt θ '' K₁) :=
    hK₁_comp.image_of_continuousOn (hc.mono Set.sdiff_subset)
  have hw₁_not : w₁ ∉ rkcExt θ '' K₁ := by
    rintro ⟨z, hzK, hzw⟩
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hzK.1
    rcases eq_or_lt_of_le hz1 with heq | hlt
    · obtain ⟨φ, hφ_mem, hφ⟩ := rkc_exists_unitCircleParam_mem_Ico heq 0
      have hbeq : rkcBoundary θ φ = rkcBoundary θ 0 := by
        dsimp only [w₁] at hzw
        rw [← rkcExt_unitCircleParam hθ_c3 hθ_per φ, hφ, hzw, rkcExt_one_eq hθ_c3 hθ_per]
      have hφ0 : φ = 0 := rkcBoundary_injOn_Ico hθ_per hθ_deriv 0 hφ_mem
        ⟨le_rfl, by linarith [Real.two_pi_pos]⟩ hbeq
      have hz1_eq : z = 1 := by rw [← hφ, hφ0, Complex.unitCircleParam_def]; simp
      exact hzK.2 (hz1_eq ▸ mem_ball_self hρ_pos)
    · have hz_disk : z ∈ Complex.openUnitDisk := Complex.mem_openUnitDisk_iff.mpr hlt
      have hnorm : ‖rkcExt θ z‖ < 1 := by
        rw [← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hz_disk]
        exact norm_rkcPoisson_lt_one hθ_c3 hθ_per hθ_deriv hz_disk
      rw [hzw, hw₁_norm] at hnorm
      linarith
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.isOpen_iff.mp
    hImg₁_comp.isClosed.isOpen_compl w₁ hw₁_not
  have hc_at_1 : ContinuousWithinAt (rkcExt θ) (closedBall (0 : ℂ) 1) 1 := hc 1 (by simp)
  have h_nhds := hc_at_1.eventually (Metric.ball_mem_nhds w₁ hδ₂_pos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_nhds
  obtain ⟨η, hη_pos, hη_mem⟩ := h_nhds
  let r₀ : ℝ := max (1 / 2) (1 - min (ρ / 2) (min (η / 2) (1 / 4)))
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    have hm : 0 < min (ρ / 2) (min (η / 2) (1 / 4)) :=
      lt_min (by positivity) (lt_min (by positivity) (by norm_num))
    exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  have hr₀_dist_lt : ‖(r₀ : ℂ) - 1‖ ≤ min (ρ / 2) (min (η / 2) (1 / 4)) := by
    rw [show (r₀ : ℂ) - 1 = ((r₀ - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonpos (by linarith [hr₀_mem.2])]
    have := le_max_right (1 / 2 : ℝ) (1 - min (ρ / 2) (min (η / 2) (1 / 4)))
    linarith
  have hr₀_rho : (r₀ : ℂ) ∈ ball (1 : ℂ) ρ := by
    rw [mem_ball_iff_norm]
    exact lt_of_le_of_lt (hr₀_dist_lt.trans (min_le_left _ _)) (by linarith)
  have hr₀_eta : dist (r₀ : ℂ) 1 < η := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hr₀_dist_lt.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (by linarith)
  have hr₀_disk : (r₀ : ℂ) ∈ Complex.openUnitDisk := by
    rw [Complex.mem_openUnitDisk_iff, Complex.norm_real, Real.norm_of_nonneg hr₀_mem.1.le]
    exact hr₀_mem.2
  have hr₀_cb : (r₀ : ℂ) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hr₀_disk
  let w₀ : ℂ := rkcPoisson θ (r₀ : ℂ)
  have hw₀_disk : w₀ ∈ Complex.openUnitDisk :=
    Complex.mem_openUnitDisk_iff.mpr (norm_rkcPoisson_lt_one hθ_c3 hθ_per hθ_deriv hr₀_disk)
  have hw₀_ball : w₀ ∈ ball w₁ δ₂ := by
    dsimp only [w₀]
    rw [rkcPoisson_eq_rkcExt hθ_c3 hθ_per hr₀_disk]
    exact hη_mem hr₀_eta hr₀_cb
  have hS_single : S w₀ = {(r₀ : ℂ)} := by
    ext z
    refine ⟨fun hz ↦ ?_, ?_⟩
    · have hz_not_K : z ∉ K₁ := fun hzK ↦
        (hδ₂_sub hw₀_ball) ⟨z, hzK, by rw [← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hz.1]; exact hz.2⟩
      have hz_rho : z ∈ ball (1 : ℂ) ρ := by
        by_contra hnb
        exact hz_not_K ⟨ball_subset_closedBall hz.1, hnb⟩
      have heq_ext : rkcExt θ z = rkcExt θ (r₀ : ℂ) := by
        rw [← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hz.1,
          ← rkcPoisson_eq_rkcExt hθ_c3 hθ_per hr₀_disk]
        exact hz.2
      exact Set.mem_singleton_iff.mpr
        (hρ_inj ⟨ball_subset_closedBall hz.1, hz_rho⟩ ⟨hr₀_cb, hr₀_rho⟩ heq_ext)
    · rintro rfl
      exact ⟨hr₀_disk, rfl⟩
  have hN_one (w : ℂ) (hw : w ∈ Complex.openUnitDisk) : (S w).ncard = 1 := by
    have hconst : N ⟨w, hw⟩ = N ⟨w₀, hw₀_disk⟩ :=
      hpre.constant hN_cont.continuousOn (Set.mem_univ _) (Set.mem_univ _)
    change (S w).ncard = (S w₀).ncard at hconst
    rw [hconst, hS_single, Set.ncard_singleton]
  have hsp : IsAlphaSensePreservingOnDisk (rkcPoisson θ) := by
    rw [isAlphaSensePreservingOnDisk_iff]
    intro z₀ hz₀
    have hharm := isAlphaHarmonic_rkcPoisson hθ_c3
    have h1 : ContDiffAt ℝ 1 (rkcPoisson θ) z₀ :=
      (hharm.contDiffOn.contDiffAt (Complex.isOpen_openUnitDisk.mem_nhds hz₀)).of_le (by decide)
    have hJ := complexJacobian_rkcPoisson_pos hθ_c3 hθ_per hθ_deriv hz₀
    have hnorm := (Complex.complexJacobian_pos_iff_norm_lt (rkcPoisson θ) z₀).mp hJ
    have hne0 : Complex.planarWirtingerDeriv (rkcPoisson θ) z₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      linarith [norm_nonneg (Complex.planarWirtingerDerivBar (rkcPoisson θ) z₀)]
    have hcont_u : ContinuousAt (Complex.planarWirtingerDeriv (rkcPoisson θ)) z₀ := by
      have hf : ContinuousAt (fderiv ℝ (rkcPoisson θ)) z₀ := h1.continuousAt_fderiv (by decide)
      have heq : Complex.planarWirtingerDeriv (rkcPoisson θ) =
          fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (rkcPoisson θ) z 1 -
            Complex.I * fderiv ℝ (rkcPoisson θ) z Complex.I) :=
        funext (Complex.planarWirtingerDeriv_eq_fderiv _)
      rw [heq]
      exact continuousAt_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt.comp hf).sub
          (continuousAt_const.mul
            ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.continuousAt.comp hf)))
    have hcont_bar : ContinuousAt (Complex.planarWirtingerDerivBar (rkcPoisson θ)) z₀ := by
      have hf : ContinuousAt (fderiv ℝ (rkcPoisson θ)) z₀ := h1.continuousAt_fderiv (by decide)
      have heq : Complex.planarWirtingerDerivBar (rkcPoisson θ) =
          fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ (rkcPoisson θ) z 1 +
            Complex.I * fderiv ℝ (rkcPoisson θ) z Complex.I) :=
        funext (Complex.planarWirtingerDerivBar_eq_fderiv _)
      rw [heq]
      exact continuousAt_const.mul
        (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt.comp hf).add
          (continuousAt_const.mul
            ((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous.continuousAt.comp hf)))
    have hquot : Tendsto (fun z ↦ Complex.planarWirtingerDeriv (star ∘ rkcPoisson θ) z /
        Complex.planarWirtingerDeriv (rkcPoisson θ) z) (nhdsWithin z₀ {z₀}ᶜ)
        (𝓝 (star (Complex.planarWirtingerDerivBar (rkcPoisson θ) z₀) /
          Complex.planarWirtingerDeriv (rkcPoisson θ) z₀)) := by
      have hdiv : Tendsto (fun z ↦ star (Complex.planarWirtingerDerivBar (rkcPoisson θ) z) /
          Complex.planarWirtingerDeriv (rkcPoisson θ) z) (nhdsWithin z₀ {z₀}ᶜ)
          (𝓝 (star (Complex.planarWirtingerDerivBar (rkcPoisson θ) z₀) /
            Complex.planarWirtingerDeriv (rkcPoisson θ) z₀)) :=
        ((continuous_star.continuousAt.comp hcont_bar).div hcont_u hne0).tendsto.mono_left
          nhdsWithin_le_nhds
      refine hdiv.congr' ?_
      have hdiff_nhds : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ (rkcPoisson θ) z :=
        (h1.eventually (by decide)).mono fun z hz ↦ hz.differentiableAt (by decide)
      filter_upwards [hdiff_nhds.filter_mono nhdsWithin_le_nhds] with z hzd
      congr 1
      exact (planarWirtingerDeriv_star_comp hzd).symm
    have hw_lt : ‖star (Complex.planarWirtingerDerivBar (rkcPoisson θ) z₀) /
        Complex.planarWirtingerDeriv (rkcPoisson θ) z₀‖ < 1 := by
      rw [norm_div, norm_star, div_lt_one (norm_pos_iff.mpr hne0)]
      exact hnorm
    exact isAlphaSensePreservingAt_iff.mpr ⟨⟨z₀, hz₀, hne0⟩,
      (hcont_u.eventually_ne hne0).filter_mono nhdsWithin_le_nhds,
      _, hw_lt, hquot⟩
  have hinj : Set.InjOn (rkcPoisson θ) Complex.openUnitDisk := by
    intro z₁ hz₁ z₂ hz₂ heq
    let w := rkcPoisson θ z₁
    have hw : w ∈ Complex.openUnitDisk :=
      Complex.mem_openUnitDisk_iff.mpr (norm_rkcPoisson_lt_one hθ_c3 hθ_per hθ_deriv hz₁)
    have hcard : (S w).ncard = 1 := hN_one w hw
    have hz₁_S : z₁ ∈ S w := ⟨hz₁, rfl⟩
    have hz₂_S : z₂ ∈ S w := ⟨hz₂, heq.symm⟩
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hcard
    have hx1 : z₁ = x := by rw [hx] at hz₁_S; exact hz₁_S
    have hx2 : z₂ = x := by rw [hx] at hz₂_S; exact hz₂_S
    exact hx1.trans hx2.symm
  have himg : rkcPoisson θ '' Complex.openUnitDisk = Complex.openUnitDisk := by
    ext w
    refine ⟨?_, fun hw ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact Complex.mem_openUnitDisk_iff.mpr (norm_rkcPoisson_lt_one hθ_c3 hθ_per hθ_deriv hz)
    · have hne : (S w).Nonempty := by
        rw [← Set.ncard_pos (fiber_finite_of_mem_disk hθ_c3 hθ_per hθ_deriv hw), hN_one w hw]
        exact zero_lt_one
      obtain ⟨z, hzS⟩ := hne
      exact ⟨z, hzS.1, hzS.2⟩
  exact ⟨hasAlphaSeries_rkcPoisson hθ_c3, isAlphaHarmonic_rkcPoisson hθ_c3,
    hsp, hinj, himg⟩

end Papers.arxiv_2401_10434
