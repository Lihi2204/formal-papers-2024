module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jue Wang, Yujie Wang, Lei Zhang, Enxi
   Zheng, "Near-field reconstruction of periodic structures with superimposed illumination",
   arXiv:2404.07763 (v1), https://arxiv.org/abs/2404.07763. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicGrating.GratingTopTrace
public import PaperLib.Analysis.PDE.PeriodicGrating.PeriodicLayerSpectrum
public import PaperLib.Analysis.PDE.PeriodicGrating.ClassicalDirichletSpectrum

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Grating Domains, Layered Regions, and the Two-Profile Dichotomy (`arXiv:2404.07763v1`)

Geometric setup for Sections 2 and 3.1 of *Near-field reconstruction of periodic structures with
superimposed illumination* (`arXiv:2404.07763v1`,
`paper2024R2.tex`):

- **Periodic grating profiles**: `IsGratingProfile Λ f` (`C²_{per}(0, Λ)`), periodicity,
  endpoint equality `f 0 = f Λ`, and existence of a strict upper bound `h > f`.
- **Single-grating domains and interfaces**: one-period upper cell `gratingCellOmegaF`, full
  upper strip `PeriodicGrating.gratingUpperStrip`, truncated cell `gratingCellOmegaH` (`Ω_h`) with
  `gratingCellOmegaHOpens`, bottom surface `gratingSurfaceGamma` (`Γ`), and top line
  `gratingTopGammaH` (`Γ_h`).
- **Two-grating comparison domains**: periodic layer cell `layerRegionD`, full periodic layer
  `layerStripD` (`D` in Case 1), and bounded groove pocket `pocketDomain` (`\tilde{D}` in Case 2)
  with openness, boundedness, connectedness, and frontier inclusions.
- **Case 1 / Case 2 dichotomy and non-vacuity**: `two_grating_profile_dichotomy` and explicit
  smooth periodic witnesses (`exists_gratingProfile_example`, `exists_layerRegion_example`,
  `exists_pocketDomain_example`).

Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_07763

open Bornology Filter Function Metric Set TopologicalSpace
open scoped Topology

/-! ### 1. Regular Periodic Grating Profiles -/

/-- A `Λ`-periodic `C²` grating profile `f : ℝ → ℝ`. -/
def IsGratingProfile (Λ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ f.Periodic Λ

/-- Unapplied definitional equality for `IsGratingProfile`. -/
theorem isGratingProfile_def (Λ : ℝ) (f : ℝ → ℝ) :
    IsGratingProfile Λ f = (ContDiff ℝ 2 f ∧ f.Periodic Λ) := by rfl

/-- Characterization of `IsGratingProfile`. -/
@[simp, grind =]
theorem isGratingProfile_iff {Λ : ℝ} {f : ℝ → ℝ} :
    IsGratingProfile Λ f ↔ ContDiff ℝ 2 f ∧ f.Periodic Λ := Iff.rfl

theorem IsGratingProfile.contDiff {Λ : ℝ} {f : ℝ → ℝ} (hf : IsGratingProfile Λ f) :
    ContDiff ℝ 2 f := hf.1

theorem IsGratingProfile.periodic {Λ : ℝ} {f : ℝ → ℝ} (hf : IsGratingProfile Λ f) :
    f.Periodic Λ := hf.2

theorem IsGratingProfile.continuous {Λ : ℝ} {f : ℝ → ℝ} (hf : IsGratingProfile Λ f) :
    Continuous f := hf.1.continuous

theorem IsGratingProfile.map_add_int_mul {Λ : ℝ} {f : ℝ → ℝ} (hf : IsGratingProfile Λ f)
    (x : ℝ) (n : ℤ) : f (x + n * Λ) = f x :=
  hf.2.int_mul n x

theorem IsGratingProfile.eq_at_period {Λ : ℝ} {f : ℝ → ℝ} (hf : IsGratingProfile Λ f) :
    f 0 = f Λ := by simpa using (hf.2 0).symm

/-- A `Λ`-periodic function (`Λ > 0`) strictly below `h` on `[0, Λ]` lies strictly below `h`
on all of `ℝ`. -/
theorem IsGratingProfile.forall_lt_of_Icc {Λ h : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : f.Periodic Λ) (hIcc : ∀ x ∈ Icc 0 Λ, f x < h) (x : ℝ) : f x < h := by
  let k : ℤ := Int.floor (x / Λ)
  have hk_lo : (k : ℝ) * Λ ≤ x := (le_div_iff₀ hΛ).mp (Int.floor_le (x / Λ))
  have hk_hi : x < ((k : ℝ) + 1) * Λ := (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one (x / Λ))
  have hper : f x = f (x - (k : ℝ) * Λ) := by
    simpa [sub_eq_add_neg, neg_mul] using (hf.int_mul (-k) x).symm
  rw [hper]; exact hIcc _ ⟨by linarith, by linarith⟩

/-- A continuous `Λ`-periodic function (`Λ > 0`) bounded on `(0, Λ)` by `M < h` satisfies
`f x < h` everywhere on `ℝ`. -/
theorem IsGratingProfile.forall_lt_of_bound_Ioo {Λ h M : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : f.Periodic Λ) (hMh : M < h)
    (hbound : ∀ x ∈ Ioo 0 Λ, f x ≤ M) (x : ℝ) : f x < h := by
  refine IsGratingProfile.forall_lt_of_Icc hΛ hf_per (fun t ht ↦ ?_) x
  have hf0 : f 0 ≤ M := le_of_tendsto hf_cont.continuousAt.continuousWithinAt
    (by filter_upwards [Ioo_mem_nhdsGT hΛ] with y hy; exact hbound y hy)
  by_cases ht0 : t = 0
  · rw [ht0]; linarith
  · by_cases htΛ : t = Λ
    · have h0Λ : f Λ ≤ M := by rw [← zero_add Λ, hf_per 0]; exact hf0
      rw [htΛ]; linarith
    · exact (hbound t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htΛ⟩).trans_lt hMh

/-- Every regular `Λ`-periodic profile (`Λ > 0`) admits a strict upper bound `h : ℝ`. -/
theorem IsGratingProfile.exists_strict_upper_bound {Λ : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) : ∃ h : ℝ, ∀ x : ℝ, f x < h := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Λ)
    hf.continuous.continuousOn
  refine ⟨M + 1, IsGratingProfile.forall_lt_of_Icc hΛ hf.periodic fun x hx ↦ ?_⟩
  have hbx : |f x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
  linarith [(le_abs_self (f x)).trans hbx]

/-- Any pair of regular `Λ`-periodic profiles (`Λ > 0`) admits a common strict upper bound. -/
theorem exists_strict_upper_bound_pair {Λ : ℝ} (hΛ : 0 < Λ) {f g : ℝ → ℝ}
    (hf : IsGratingProfile Λ f) (hg : IsGratingProfile Λ g) :
    ∃ h : ℝ, ∀ x : ℝ, f x < h ∧ g x < h := by
  obtain ⟨hf_h, hfh⟩ := hf.exists_strict_upper_bound hΛ
  obtain ⟨hg_h, hgh⟩ := hg.exists_strict_upper_bound hΛ
  exact ⟨max hf_h hg_h, fun x ↦
    ⟨(hfh x).trans_le (le_max_left _ _), (hgh x).trans_le (le_max_right _ _)⟩⟩

/-! ### 2. Geometry, Connectedness, and Frontier Helpers -/

private lemma continuous_coord_geom (j : Fin 2) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p j) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma planarRealVecMk_vert_eq (x y : ℝ) :
    Elasticity.planarRealVecMk x y =
      Elasticity.planarRealVecMk x 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

private lemma planarRealVecMk_eq_linComb (x y : ℝ) :
    Elasticity.planarRealVecMk x y =
      x • Elasticity.planarBasis 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

private lemma convex_gt_of_gt {a x y t : ℝ} (ht : t ∈ Icc 0 1) (hax : a < x) (hay : a < y) :
    a < (1 - t) * x + t * y := by
  by_cases ht0 : t = 0
  · subst ht0; simpa using hax
  · linarith [mul_le_mul_of_nonneg_left hax.le (sub_nonneg.mpr ht.2),
      mul_lt_mul_of_pos_left hay (lt_of_le_of_ne ht.1 (Ne.symm ht0))]

private lemma convex_lt_of_lt {b x y t : ℝ} (ht : t ∈ Icc 0 1) (hxb : x < b) (hyb : y < b) :
    (1 - t) * x + t * y < b := by
  by_cases ht0 : t = 0
  · subst ht0; simpa using hxb
  · linarith [mul_le_mul_of_nonneg_left hxb.le (sub_nonneg.mpr ht.2),
      mul_lt_mul_of_pos_left hyb (lt_of_le_of_ne ht.1 (Ne.symm ht0))]

private lemma joinedIn_vertical_segment {S : Set (EuclideanSpace ℝ (Fin 2))}
    (x y₁ y₂ : ℝ) (hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      Elasticity.planarRealVecMk x ((1 - t) * y₁ + t * y₂) ∈ S) :
    JoinedIn S (Elasticity.planarRealVecMk x y₁) (Elasticity.planarRealVecMk x y₂) := by
  refine ⟨⟨⟨fun t ↦ Elasticity.planarRealVecMk x ((1 - (t : ℝ)) * y₁ + (t : ℝ) * y₂), ?_⟩,
    by simp, by simp⟩, fun t ↦ hmem t t.2⟩
  have hfun : (fun t : unitInterval ↦
      Elasticity.planarRealVecMk x ((1 - (t : ℝ)) * y₁ + (t : ℝ) * y₂)) =
      fun t : unitInterval ↦ Elasticity.planarRealVecMk x 0 +
        ((1 - (t : ℝ)) * y₁ + (t : ℝ) * y₂) • Elasticity.planarBasis 1 :=
    funext fun t ↦ planarRealVecMk_vert_eq x _
  rw [hfun]; fun_prop

private lemma joinedIn_graph_curve {S : Set (EuclideanSpace ℝ (Fin 2))}
    {φ : ℝ → ℝ} (hφ : Continuous φ) (x₀ x₁ : ℝ)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      Elasticity.planarRealVecMk ((1 - t) * x₀ + t * x₁) (φ ((1 - t) * x₀ + t * x₁)) ∈ S) :
    JoinedIn S (Elasticity.planarRealVecMk x₀ (φ x₀)) (Elasticity.planarRealVecMk x₁ (φ x₁)) := by
  refine ⟨⟨⟨fun t ↦ Elasticity.planarRealVecMk ((1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁)
      (φ ((1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁)), ?_⟩,
    by simp, by simp⟩, fun t ↦ hmem t t.2⟩
  have hfun : (fun t : unitInterval ↦
      Elasticity.planarRealVecMk ((1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁)
        (φ ((1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁))) =
      fun t : unitInterval ↦ ((1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁) • Elasticity.planarBasis 0 +
        (φ ((1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁)) • Elasticity.planarBasis 1 :=
    funext fun t ↦ planarRealVecMk_eq_linComb _ _
  rw [hfun]; fun_prop

private lemma dist_planarRealVecMk_vertical_pt (p : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    dist (Elasticity.planarRealVecMk (p 0) y) p = |y - p 1| := by
  rw [dist_eq_norm,
    ← Elasticity.planarRealVecMk_eta (Elasticity.planarRealVecMk (p 0) y - p)]
  have h0 : (Elasticity.planarRealVecMk (p 0) y - p) 0 = 0 := by simp
  have h1 : (Elasticity.planarRealVecMk (p 0) y - p) 1 = y - p 1 := by simp
  rw [h0, h1, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),
    Elasticity.norm_sq_planarRealVecMk, sq_abs]
  ring

private lemma mem_frontier_of_vertical_approx {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsOpen S) {p : EuclideanSpace ℝ (Fin 2)} (hp_not : p ∉ S)
    (happrox : ∀ ε > 0, ∃ y : ℝ, |y - p 1| < ε ∧ Elasticity.planarRealVecMk (p 0) y ∈ S) :
    p ∈ frontier S := by
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, by rwa [hS.interior_eq]⟩
  obtain ⟨y, hy_dist, hy_mem⟩ := happrox ε hε
  exact ⟨Elasticity.planarRealVecMk (p 0) y, hy_mem,
    by rwa [dist_comm, dist_planarRealVecMk_vertical_pt]⟩

private lemma isPreconnected_verticalBand {S : Set (EuclideanSpace ℝ (Fin 2))}
    {lo hi : ℝ → ℝ} (hlo : Continuous lo) (hhi : Continuous hi) {a b : ℝ} (hab : a < b)
    (hmem_iff : ∀ p, p ∈ S ↔ a < p 0 ∧ p 0 < b ∧ lo (p 0) < p 1 ∧ p 1 < hi (p 0))
    (hlohi : ∀ x ∈ Ioo a b, lo x < hi x) : IsPreconnected S := by
  refine IsPathConnected.isConnected ?_ |>.isPreconnected
  let φ : ℝ → ℝ := fun x ↦ (lo x + hi x) / 2
  have hφ : Continuous φ := (hlo.add hhi).div_const 2
  have hx₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hlt₀ := hlohi _ hx₀
  refine ⟨Elasticity.planarRealVecMk ((a + b) / 2) (φ ((a + b) / 2)),
    (hmem_iff _).mpr (by
      simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, φ]
      exact ⟨hx₀.1, hx₀.2, by linarith, by linarith⟩), fun p hp ↦ ?_⟩
  have hp_mem := (hmem_iff p).mp hp
  have hj1 : JoinedIn S (Elasticity.planarRealVecMk ((a + b) / 2) (φ ((a + b) / 2)))
      (Elasticity.planarRealVecMk (p 0) (φ (p 0))) := by
    refine joinedIn_graph_curve hφ ((a + b) / 2) (p 0) fun t ht ↦ ?_
    have hx_mem : (1 - t) * ((a + b) / 2) + t * p 0 ∈ Ioo a b :=
      ⟨convex_gt_of_gt ht hx₀.1 hp_mem.1, convex_lt_of_lt ht hx₀.2 hp_mem.2.1⟩
    have hlt := hlohi _ hx_mem
    rw [hmem_iff]
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, φ]
    exact ⟨hx_mem.1, hx_mem.2, by linarith, by linarith⟩
  have hj2 : JoinedIn S (Elasticity.planarRealVecMk (p 0) (φ (p 0))) p := by
    rw [← Elasticity.planarRealVecMk_eta p]
    refine joinedIn_vertical_segment (p 0) (φ (p 0)) (p 1) fun t ht ↦ ?_
    have hlt := hlohi (p 0) ⟨hp_mem.1, hp_mem.2.1⟩
    rw [hmem_iff]
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, φ]
    exact ⟨hp_mem.1, hp_mem.2.1, convex_gt_of_gt ht (by linarith) hp_mem.2.2.1,
      convex_lt_of_lt ht (by linarith) hp_mem.2.2.2⟩
  exact hj1.trans (by simpa [Elasticity.planarRealVecMk_eta] using hj2)

private lemma isBounded_verticalBand {S : Set (EuclideanSpace ℝ (Fin 2))}
    {lo hi : ℝ → ℝ} (hlo : Continuous lo) (hhi : Continuous hi) (a b : ℝ)
    (hmem_iff : ∀ p, p ∈ S ↔ a < p 0 ∧ p 0 < b ∧ lo (p 0) < p 1 ∧ p 1 < hi (p 0)) :
    IsBounded S := by
  by_cases hab : a < b
  · obtain ⟨Mlo, hMlo⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hlo.continuousOn
    obtain ⟨Mhi, hMhi⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hhi.continuousOn
    set B : ℝ := max |a| |b| + max Mlo 0 + max Mhi 0 + 1
    refine isBounded_iff_forall_norm_le.mpr ⟨B, fun p hp ↦ ?_⟩
    rw [hmem_iff] at hp
    have hfp : |lo (p 0)| ≤ Mlo := by
      simpa [Real.norm_eq_abs] using hMlo (p 0) ⟨hp.1.le, hp.2.1.le⟩
    have hgp : |hi (p 0)| ≤ Mhi := by
      simpa [Real.norm_eq_abs] using hMhi (p 0) ⟨hp.1.le, hp.2.1.le⟩
    have hp0_abs : |p 0| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, hp.1, le_max_left |a| |b|],
       by linarith [le_abs_self b, hp.2.1, le_max_right |a| |b|]⟩
    have hp1_abs : |p 1| ≤ max Mlo 0 + max Mhi 0 := abs_le.mpr
      ⟨by linarith [neg_le_of_abs_le hfp, hp.2.2.1, le_max_left Mlo 0, le_max_right Mhi 0],
       by linarith [(abs_le.mp hgp).2, hp.2.2.2, le_max_right Mlo 0, le_max_left Mhi 0]⟩
    rw [← Elasticity.planarRealVecMk_eta p]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [Elasticity.norm_sq_planarRealVecMk, ← sq_abs (p 0), ← sq_abs (p 1)]
    nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), le_max_right Mlo 0, le_max_right Mhi 0,
      abs_nonneg a, abs_nonneg b, le_max_left |a| |b|]
  · have hemp : S = ∅ := by
      ext p; simp only [hmem_iff, mem_empty_iff_false, iff_false]
      exact fun hp ↦ hab (hp.1.trans hp.2.1)
    rw [hemp]; exact isBounded_empty

/-! ### 3. Single-Grating Domains and Surfaces (`Ω_f`, `Ω_h`, `Γ`, `Γ_h`) -/

/-- One-period upper grating cell `{(x, y) ∈ ℝ² : 0 < x < Λ, f(x) < y}`.
For the full upper strip `{(x, y) ∈ ℝ² : f(x) < y}`, use `PeriodicGrating.gratingUpperStrip`. -/
def gratingCellOmegaF (f : ℝ → ℝ) (Λ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1}

theorem gratingCellOmegaF_def (f : ℝ → ℝ) (Λ : ℝ) :
    gratingCellOmegaF f Λ =
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1} := by rfl

@[simp, grind =]
theorem mem_gratingCellOmegaF_iff {f : ℝ → ℝ} {Λ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingCellOmegaF f Λ ↔ 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 := Iff.rfl

theorem gratingCellOmegaF_subset_gratingUpperStrip (f : ℝ → ℝ) (Λ : ℝ) :
    gratingCellOmegaF f Λ ⊆ PeriodicGrating.gratingUpperStrip f := fun _ hp ↦ by
  rw [PeriodicGrating.mem_gratingUpperStrip_iff]; exact hp.2.2

theorem isOpen_gratingCellOmegaF {f : ℝ → ℝ} (hf : Continuous f) (Λ : ℝ) :
    IsOpen (gratingCellOmegaF f Λ) := by
  have heq : gratingCellOmegaF f Λ = PeriodicGrating.gratingUpperStrip f ∩
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < Λ} := by
    ext p
    simp only [mem_gratingCellOmegaF_iff, mem_inter_iff,
      PeriodicGrating.mem_gratingUpperStrip_iff, mem_ofPred_eq]
    tauto
  rw [heq]
  exact (PeriodicGrating.isOpen_gratingUpperStrip hf).inter
    ((isOpen_lt continuous_const (continuous_coord_geom 0)).inter
      (isOpen_lt (continuous_coord_geom 0) continuous_const))

/-- Bundled `Opens` carrier for `gratingCellOmegaF f Λ`. -/
def gratingCellOmegaFOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨gratingCellOmegaF f Λ, isOpen_gratingCellOmegaF hf Λ⟩

theorem gratingCellOmegaFOpens_def {f : ℝ → ℝ} (hf : Continuous f) (Λ : ℝ) :
    gratingCellOmegaFOpens hf Λ = ⟨gratingCellOmegaF f Λ, isOpen_gratingCellOmegaF hf Λ⟩ := by
  rfl

@[simp, grind =]
theorem coe_gratingCellOmegaFOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ : ℝ) :
    (gratingCellOmegaFOpens hf Λ : Set (EuclideanSpace ℝ (Fin 2))) = gratingCellOmegaF f Λ := by
  rfl

@[simp, grind =]
theorem mem_gratingCellOmegaFOpens_iff {f : ℝ → ℝ} (hf : Continuous f) (Λ : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingCellOmegaFOpens hf Λ ↔ p ∈ gratingCellOmegaF f Λ := Iff.rfl

theorem isPreconnected_gratingCellOmegaF {f : ℝ → ℝ} (hf : Continuous f) (Λ : ℝ) :
    IsPreconnected (gratingCellOmegaF f Λ) := by
  by_cases hΛ : 0 < Λ
  · refine IsPathConnected.isConnected ?_ |>.isPreconnected
    let φ : ℝ → ℝ := fun x ↦ f x + 1
    have hφ : Continuous φ := hf.add continuous_const
    have hx₀ : 0 < Λ / 2 ∧ Λ / 2 < Λ := ⟨by linarith, by linarith⟩
    refine ⟨Elasticity.planarRealVecMk (Λ / 2) (φ (Λ / 2)),
      ⟨by simpa using hx₀.1, by simpa using hx₀.2, by simp [φ]⟩, fun p hp ↦ ?_⟩
    have hj1 : JoinedIn (gratingCellOmegaF f Λ) (Elasticity.planarRealVecMk (Λ / 2) (φ (Λ / 2)))
        (Elasticity.planarRealVecMk (p 0) (φ (p 0))) := by
      refine joinedIn_graph_curve hφ (Λ / 2) (p 0) fun t ht ↦ ?_
      simp only [mem_gratingCellOmegaF_iff, Elasticity.planarRealVecMk_zero_apply,
        Elasticity.planarRealVecMk_one_apply]
      exact ⟨convex_gt_of_gt ht hx₀.1 hp.1, convex_lt_of_lt ht hx₀.2 hp.2.1, by simp [φ]⟩
    have hj2 : JoinedIn (gratingCellOmegaF f Λ)
        (Elasticity.planarRealVecMk (p 0) (φ (p 0))) p := by
      rw [← Elasticity.planarRealVecMk_eta p]
      refine joinedIn_vertical_segment (p 0) (φ (p 0)) (p 1) fun t ht ↦ ?_
      simp only [mem_gratingCellOmegaF_iff, Elasticity.planarRealVecMk_zero_apply,
        Elasticity.planarRealVecMk_one_apply]
      exact ⟨hp.1, hp.2.1, convex_gt_of_gt ht (by simp [φ]) hp.2.2⟩
    exact hj1.trans (by simpa [Elasticity.planarRealVecMk_eta] using hj2)
  · have hemp : gratingCellOmegaF f Λ = ∅ := by
      ext p; simp only [mem_gratingCellOmegaF_iff, mem_empty_iff_false, iff_false]
      exact fun h ↦ hΛ (h.1.trans h.2.1)
    rw [hemp]; exact isPreconnected_empty

/-- Truncated periodic grating cell `Ω_h = {(x, y) ∈ ℝ² : 0 < x < Λ, f(x) < y < h}`,
defined via `PeriodicGrating.gratingCell`. -/
def gratingCellOmegaH (f : ℝ → ℝ) (Λ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  PeriodicGrating.gratingCell f Λ h

theorem gratingCellOmegaH_def (f : ℝ → ℝ) (Λ h : ℝ) :
    gratingCellOmegaH f Λ h = PeriodicGrating.gratingCell f Λ h := by rfl

@[simp, grind =]
theorem mem_gratingCellOmegaH_iff {f : ℝ → ℝ} {Λ h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingCellOmegaH f Λ h ↔ 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < h := by
  rw [gratingCellOmegaH_def, PeriodicGrating.mem_gratingCell_iff]

theorem isOpen_gratingCellOmegaH {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    IsOpen (gratingCellOmegaH f Λ h) :=
  PeriodicGrating.isOpen_gratingCell hf Λ h

/-- Bundled `Opens` carrier for `gratingCellOmegaH f Λ h`. -/
def gratingCellOmegaHOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    Opens (EuclideanSpace ℝ (Fin 2)) :=
  PeriodicGrating.gratingCellOpens hf Λ h

theorem gratingCellOmegaHOpens_def {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    gratingCellOmegaHOpens hf Λ h = PeriodicGrating.gratingCellOpens hf Λ h := by rfl

@[simp, grind =]
theorem coe_gratingCellOmegaHOpens {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    (gratingCellOmegaHOpens hf Λ h : Set (EuclideanSpace ℝ (Fin 2))) =
      gratingCellOmegaH f Λ h := by
  rw [gratingCellOmegaHOpens_def, PeriodicGrating.coe_gratingCellOpens, gratingCellOmegaH_def]

@[simp, grind =]
theorem mem_gratingCellOmegaHOpens_iff {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ)
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingCellOmegaHOpens hf Λ h ↔ p ∈ gratingCellOmegaH f Λ h := by
  rw [gratingCellOmegaHOpens_def, PeriodicGrating.mem_gratingCellOpens_iff, gratingCellOmegaH_def]

theorem isBounded_gratingCellOmegaH {f : ℝ → ℝ} (hf : Continuous f) (Λ h : ℝ) :
    IsBounded (gratingCellOmegaH f Λ h) :=
  PeriodicGrating.isBounded_gratingCell hf Λ h

theorem gratingCellOmegaH_subset_gratingCellOmegaF (f : ℝ → ℝ) (Λ h : ℝ) :
    gratingCellOmegaH f Λ h ⊆ gratingCellOmegaF f Λ := fun _ hp ↦ by
  rw [mem_gratingCellOmegaH_iff] at hp; exact ⟨hp.1, hp.2.1, hp.2.2.1⟩

theorem gratingCellOmegaH_subset_gratingUpperStrip (f : ℝ → ℝ) (Λ h : ℝ) :
    gratingCellOmegaH f Λ h ⊆ PeriodicGrating.gratingUpperStrip f := fun _ hp ↦ by
  rw [mem_gratingCellOmegaH_iff] at hp
  rw [PeriodicGrating.mem_gratingUpperStrip_iff]
  exact hp.2.2.1

theorem gratingCellOmegaH_subset_gratingSlab (f : ℝ → ℝ) (Λ h : ℝ) :
    gratingCellOmegaH f Λ h ⊆ PeriodicGrating.gratingSlab f h := fun _ hp ↦ by
  rw [mem_gratingCellOmegaH_iff] at hp; rw [PeriodicGrating.mem_gratingSlab_iff]
  exact ⟨hp.2.2.1, hp.2.2.2⟩

theorem isPreconnected_gratingCellOmegaH {f : ℝ → ℝ} (hf : Continuous f) {Λ h : ℝ}
    (hfh : ∀ x ∈ Ioo 0 Λ, f x < h) : IsPreconnected (gratingCellOmegaH f Λ h) := by
  by_cases hΛ : 0 < Λ
  · exact isPreconnected_verticalBand hf continuous_const hΛ
      (fun _ ↦ mem_gratingCellOmegaH_iff) hfh
  · have hemp : gratingCellOmegaH f Λ h = ∅ := by
      ext p; simp only [mem_gratingCellOmegaH_iff, mem_empty_iff_false, iff_false]
      exact fun hp ↦ hΛ (hp.1.trans hp.2.1)
    rw [hemp]; exact isPreconnected_empty

/-- One-period grating surface `Γ = {(x, y) ∈ ℝ² : 0 < x < Λ, y = f(x)}`. -/
def gratingSurfaceGamma (f : ℝ → ℝ) (Λ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < Λ ∧ p 1 = f (p 0)}

theorem gratingSurfaceGamma_def (f : ℝ → ℝ) (Λ : ℝ) :
    gratingSurfaceGamma f Λ =
      {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < Λ ∧ p 1 = f (p 0)} := by rfl

@[simp, grind =]
theorem mem_gratingSurfaceGamma_iff {f : ℝ → ℝ} {Λ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingSurfaceGamma f Λ ↔ 0 < p 0 ∧ p 0 < Λ ∧ p 1 = f (p 0) := Iff.rfl

/-- Top transparent boundary line `Γ_h = {(x, y) ∈ ℝ² : 0 < x < Λ, y = h}`. -/
def gratingTopGammaH (Λ h : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < Λ ∧ p 1 = h}

theorem gratingTopGammaH_def (Λ h : ℝ) :
    gratingTopGammaH Λ h = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ p 0 < Λ ∧ p 1 = h} := by rfl

@[simp, grind =]
theorem mem_gratingTopGammaH_iff {Λ h : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ gratingTopGammaH Λ h ↔ 0 < p 0 ∧ p 0 < Λ ∧ p 1 = h := Iff.rfl

theorem gratingSurfaceGamma_disjoint_gratingCellOmegaH (f : ℝ → ℝ) (Λ h : ℝ) :
    Disjoint (gratingSurfaceGamma f Λ) (gratingCellOmegaH f Λ h) :=
  Set.disjoint_left.mpr fun _ hp hq ↦ by
    rw [mem_gratingCellOmegaH_iff] at hq; linarith [hp.2.2, hq.2.2.1]

theorem gratingTopGammaH_disjoint_gratingCellOmegaH (f : ℝ → ℝ) (Λ h : ℝ) :
    Disjoint (gratingTopGammaH Λ h) (gratingCellOmegaH f Λ h) :=
  Set.disjoint_left.mpr fun _ hp hq ↦ by
    rw [mem_gratingCellOmegaH_iff] at hq; linarith [hp.2.2, hq.2.2.2]

theorem gratingTopGammaH_subset_gratingCellOmegaF {f : ℝ → ℝ} {Λ h : ℝ}
    (hfh : ∀ x ∈ Ioo 0 Λ, f x < h) : gratingTopGammaH Λ h ⊆ gratingCellOmegaF f Λ :=
  fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2 ▸ hfh (p 0) ⟨hp.1, hp.2.1⟩⟩

theorem gratingSurfaceGamma_disjoint_gratingTopGammaH {f : ℝ → ℝ} {Λ h : ℝ}
    (hfh : ∀ x ∈ Ioo 0 Λ, f x < h) : Disjoint (gratingSurfaceGamma f Λ) (gratingTopGammaH Λ h) :=
  Set.disjoint_left.mpr fun p hp hq ↦ by linarith [hfh (p 0) ⟨hp.1, hp.2.1⟩, hp.2.2, hq.2.2]

theorem gratingSurfaceGamma_subset_frontier_gratingUpperStrip {f : ℝ → ℝ}
    (hf : Continuous f) (Λ : ℝ) :
    gratingSurfaceGamma f Λ ⊆ frontier (PeriodicGrating.gratingUpperStrip f) := fun p hp ↦
  mem_frontier_of_vertical_approx (PeriodicGrating.isOpen_gratingUpperStrip hf)
    (fun h ↦ by rw [PeriodicGrating.mem_gratingUpperStrip_iff] at h; linarith [hp.2.2])
    fun ε hε ↦ ⟨p 1 + ε / 2,
      by rw [show p 1 + ε / 2 - p 1 = ε / 2 by ring, abs_of_pos (by linarith)]; linarith,
      by simp only [PeriodicGrating.mem_gratingUpperStrip_iff,
        Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
         linarith [hp.2.2]⟩

theorem gratingSurfaceGamma_subset_frontier_gratingCellOmegaH {f : ℝ → ℝ}
    (hf : Continuous f) {Λ h : ℝ} (hfh : ∀ x ∈ Ioo 0 Λ, f x < h) :
    gratingSurfaceGamma f Λ ⊆ frontier (gratingCellOmegaH f Λ h) := fun p hp ↦
  mem_frontier_of_vertical_approx (isOpen_gratingCellOmegaH hf Λ h)
    (fun h ↦ by rw [mem_gratingCellOmegaH_iff] at h; linarith [hp.2.2, h.2.2.1])
    fun ε hε ↦ by
      have hlt : f (p 0) < h := hfh (p 0) ⟨hp.1, hp.2.1⟩
      let δ : ℝ := min (ε / 2) ((h - f (p 0)) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ (h - f (p 0)) / 2 := min_le_right _ _
      refine ⟨p 1 + δ, ?_, ?_⟩
      · rw [show p 1 + δ - p 1 = δ by ring, abs_of_pos hδ]; linarith
      · simp only [mem_gratingCellOmegaH_iff, Elasticity.planarRealVecMk_zero_apply,
          Elasticity.planarRealVecMk_one_apply]
        exact ⟨hp.1, hp.2.1, by linarith [hp.2.2], by linarith [hp.2.2]⟩

theorem gratingTopGammaH_subset_frontier_gratingCellOmegaH {f : ℝ → ℝ}
    (hf : Continuous f) {Λ h : ℝ} (hfh : ∀ x ∈ Ioo 0 Λ, f x < h) :
    gratingTopGammaH Λ h ⊆ frontier (gratingCellOmegaH f Λ h) := fun p hp ↦
  mem_frontier_of_vertical_approx (isOpen_gratingCellOmegaH hf Λ h)
    (fun h ↦ by rw [mem_gratingCellOmegaH_iff] at h; linarith [hp.2.2, h.2.2.2])
    fun ε hε ↦ by
      have hlt : f (p 0) < h := hfh (p 0) ⟨hp.1, hp.2.1⟩
      let δ : ℝ := min (ε / 2) ((h - f (p 0)) / 2)
      have hδ : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
      have hδ_le2 : δ ≤ (h - f (p 0)) / 2 := min_le_right _ _
      refine ⟨p 1 - δ, ?_, ?_⟩
      · rw [show p 1 - δ - p 1 = -δ by ring, abs_neg, abs_of_pos hδ]; linarith
      · simp only [mem_gratingCellOmegaH_iff, Elasticity.planarRealVecMk_zero_apply,
          Elasticity.planarRealVecMk_one_apply]
        exact ⟨hp.1, hp.2.1, by linarith [hp.2.2], by linarith [hp.2.2]⟩

/-! ### 4. Layered Regions (`D`) and Bounded Groove Pockets (`\tilde{D}`) -/

/-- One-period cell of the layered region `D` between `f` and `g`
(`PeriodicGrating.layerCell`). -/
def layerRegionD (f g : ℝ → ℝ) (Λ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  PeriodicGrating.layerCell f g Λ

theorem layerRegionD_def (f g : ℝ → ℝ) (Λ : ℝ) :
    layerRegionD f g Λ = PeriodicGrating.layerCell f g Λ := by rfl

@[simp, grind =]
theorem mem_layerRegionD_iff {f g : ℝ → ℝ} {Λ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ layerRegionD f g Λ ↔ 0 < p 0 ∧ p 0 < Λ ∧ f (p 0) < p 1 ∧ p 1 < g (p 0) := by
  rw [layerRegionD_def, PeriodicGrating.mem_layerCell_iff]

theorem isOpen_layerRegionD {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    IsOpen (layerRegionD f g Λ) := PeriodicGrating.isOpen_layerCell hf hg Λ

theorem isBounded_layerRegionD {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (Λ : ℝ) :
    IsBounded (layerRegionD f g Λ) := PeriodicGrating.isBounded_layerCell hf hg Λ

theorem isPreconnected_layerRegionD {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Λ : ℝ} (hfg : ∀ x ∈ Ioo 0 Λ, f x < g x) : IsPreconnected (layerRegionD f g Λ) := by
  by_cases hΛ : 0 < Λ
  · exact isPreconnected_verticalBand hf hg hΛ (fun _ ↦ mem_layerRegionD_iff) hfg
  · have hemp : layerRegionD f g Λ = ∅ := by
      ext p; simp only [mem_layerRegionD_iff, mem_empty_iff_false, iff_false]
      exact fun hp ↦ hΛ (hp.1.trans hp.2.1)
    rw [hemp]; exact isPreconnected_empty

/-- Full periodic layered strip `D = {(x, y) ∈ ℝ² : f(x) < y < g(x)}`
(`PeriodicGrating.layerStrip`). -/
def layerStripD (f g : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  PeriodicGrating.layerStrip f g

theorem layerStripD_def (f g : ℝ → ℝ) :
    layerStripD f g = PeriodicGrating.layerStrip f g := by rfl

@[simp, grind =]
theorem mem_layerStripD_iff {f g : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ layerStripD f g ↔ f (p 0) < p 1 ∧ p 1 < g (p 0) := by
  rw [layerStripD_def, PeriodicGrating.mem_layerStrip_iff]

theorem isOpen_layerStripD {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsOpen (layerStripD f g) := PeriodicGrating.isOpen_layerStrip hf hg

theorem layerRegionD_subset_layerStripD (f g : ℝ → ℝ) (Λ : ℝ) :
    layerRegionD f g Λ ⊆ layerStripD f g := fun _ hp ↦ by
  rw [mem_layerRegionD_iff] at hp; rw [mem_layerStripD_iff]; exact ⟨hp.2.2.1, hp.2.2.2⟩

theorem layerStripD_subset_gratingUpperStrip (f g : ℝ → ℝ) :
    layerStripD f g ⊆ PeriodicGrating.gratingUpperStrip f := fun _ hp ↦ by
  rw [mem_layerStripD_iff] at hp; rw [PeriodicGrating.mem_gratingUpperStrip_iff]; exact hp.1

theorem isPreconnected_layerStripD {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x < g x) : IsPreconnected (layerStripD f g) := by
  refine IsPathConnected.isConnected ?_ |>.isPreconnected
  let φ : ℝ → ℝ := fun x ↦ (f x + g x) / 2
  have hφ : Continuous φ := (hf.add hg).div_const 2
  refine ⟨Elasticity.planarRealVecMk 0 (φ 0), by
    rw [mem_layerStripD_iff]
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, φ]
    exact ⟨by linarith [hfg 0], by linarith [hfg 0]⟩, fun p hp ↦ ?_⟩
  rw [mem_layerStripD_iff] at hp
  have hj1 : JoinedIn (layerStripD f g) (Elasticity.planarRealVecMk 0 (φ 0))
      (Elasticity.planarRealVecMk (p 0) (φ (p 0))) := by
    refine joinedIn_graph_curve hφ 0 (p 0) fun t _ ↦ ?_
    rw [mem_layerStripD_iff]
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, φ]
    have hlt := hfg ((1 - t) * 0 + t * p 0)
    exact ⟨by linarith, by linarith⟩
  have hj2 : JoinedIn (layerStripD f g) (Elasticity.planarRealVecMk (p 0) (φ (p 0))) p := by
    rw [← Elasticity.planarRealVecMk_eta p]
    refine joinedIn_vertical_segment (p 0) (φ (p 0)) (p 1) fun t ht ↦ ?_
    rw [mem_layerStripD_iff]
    have hlt := hfg (p 0)
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply, φ]
    exact ⟨convex_gt_of_gt ht (by linarith) hp.1, convex_lt_of_lt ht (by linarith) hp.2⟩
  exact hj1.trans (by simpa [Elasticity.planarRealVecMk_eta] using hj2)

theorem frontier_layerStripD_subset {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    frontier (layerStripD f g) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 1 = f (p 0) ∨ p 1 = g (p 0)} := by
  intro p hp
  have hclosed : IsClosed {q : EuclideanSpace ℝ (Fin 2) | f (q 0) ≤ q 1 ∧ q 1 ≤ g (q 0)} :=
    (isClosed_le (hf.comp (continuous_coord_geom 0)) (continuous_coord_geom 1)).inter
      (isClosed_le (continuous_coord_geom 1) (hg.comp (continuous_coord_geom 0)))
  have hcl := (closure_minimal (fun _ hq ↦ by
    rw [mem_layerStripD_iff] at hq; exact ⟨hq.1.le, hq.2.le⟩) hclosed) hp.1
  have hp_not : p ∉ layerStripD f g := by
    rw [← (isOpen_layerStripD hf hg).interior_eq]; exact hp.2
  rw [mem_layerStripD_iff, not_and] at hp_not
  by_cases hlow : p 1 = f (p 0)
  · exact Or.inl hlow
  · exact Or.inr (le_antisymm hcl.2 (le_of_not_gt (hp_not (lt_of_le_of_ne hcl.1 (Ne.symm hlow)))))

/-- Bounded groove pocket `\tilde{D} = {(x, y) ∈ ℝ² : a₀ < x < a₁, f(x) < y < g(x)}`
arising in Case 2 when two periodic grating profiles intersect. -/
def pocketDomain (f g : ℝ → ℝ) (a₀ a₁ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | a₀ < p 0 ∧ p 0 < a₁ ∧ f (p 0) < p 1 ∧ p 1 < g (p 0)}

theorem pocketDomain_def (f g : ℝ → ℝ) (a₀ a₁ : ℝ) :
    pocketDomain f g a₀ a₁ =
      {p : EuclideanSpace ℝ (Fin 2) | a₀ < p 0 ∧ p 0 < a₁ ∧ f (p 0) < p 1 ∧ p 1 < g (p 0)} := by
  rfl

@[simp, grind =]
theorem mem_pocketDomain_iff {f g : ℝ → ℝ} {a₀ a₁ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pocketDomain f g a₀ a₁ ↔
      a₀ < p 0 ∧ p 0 < a₁ ∧ f (p 0) < p 1 ∧ p 1 < g (p 0) := Iff.rfl

theorem isOpen_pocketDomain {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a₀ a₁ : ℝ) :
    IsOpen (pocketDomain f g a₀ a₁) := by
  have h0 : IsOpen {p : EuclideanSpace ℝ (Fin 2) | a₀ < p 0 ∧ p 0 < a₁} :=
    (isOpen_lt continuous_const (continuous_coord_geom 0)).inter
      (isOpen_lt (continuous_coord_geom 0) continuous_const)
  convert h0.inter (isOpen_layerStripD hf hg) using 1
  ext p
  simp only [mem_pocketDomain_iff, mem_inter_iff, mem_ofPred_eq, mem_layerStripD_iff, and_assoc]

/-- Bundled `Opens` carrier for `pocketDomain f g a₀ a₁`. -/
def pocketDomainOpens {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a₀ a₁ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨pocketDomain f g a₀ a₁, isOpen_pocketDomain hf hg a₀ a₁⟩

theorem pocketDomainOpens_def {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a₀ a₁ : ℝ) :
    pocketDomainOpens hf hg a₀ a₁ =
      ⟨pocketDomain f g a₀ a₁, isOpen_pocketDomain hf hg a₀ a₁⟩ := by rfl

@[simp, grind =]
theorem coe_pocketDomainOpens {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a₀ a₁ : ℝ) :
    (pocketDomainOpens hf hg a₀ a₁ : Set (EuclideanSpace ℝ (Fin 2))) =
      pocketDomain f g a₀ a₁ := by rfl

@[simp, grind =]
theorem mem_pocketDomainOpens_iff {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a₀ a₁ : ℝ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ pocketDomainOpens hf hg a₀ a₁ ↔ p ∈ pocketDomain f g a₀ a₁ := Iff.rfl

theorem isBounded_pocketDomain {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a₀ a₁ : ℝ) : IsBounded (pocketDomain f g a₀ a₁) :=
  isBounded_verticalBand hf hg a₀ a₁ (fun _ ↦ mem_pocketDomain_iff)

theorem nonempty_pocketDomain {f g : ℝ → ℝ} {a₀ a₁ : ℝ} (ha : a₀ < a₁)
    (hfg : ∀ x ∈ Ioo a₀ a₁, f x < g x) : (pocketDomain f g a₀ a₁).Nonempty := by
  have hx₀ : (a₀ + a₁) / 2 ∈ Ioo a₀ a₁ := ⟨by linarith, by linarith⟩
  have hlt := hfg _ hx₀
  refine ⟨Elasticity.planarRealVecMk ((a₀ + a₁) / 2)
    ((f ((a₀ + a₁) / 2) + g ((a₀ + a₁) / 2)) / 2), ?_⟩
  simp only [mem_pocketDomain_iff, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply]
  exact ⟨hx₀.1, hx₀.2, by linarith, by linarith⟩

theorem isPreconnected_pocketDomain {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a₀ a₁ : ℝ} (ha : a₀ < a₁) (hfg : ∀ x ∈ Ioo a₀ a₁, f x < g x) :
    IsPreconnected (pocketDomain f g a₀ a₁) :=
  isPreconnected_verticalBand hf hg ha (fun _ ↦ mem_pocketDomain_iff) hfg

theorem pocketDomain_subset_layerStripD (f g : ℝ → ℝ) (a₀ a₁ : ℝ) :
    pocketDomain f g a₀ a₁ ⊆ layerStripD f g := fun _ hp ↦ by
  rw [mem_layerStripD_iff]; exact ⟨hp.2.2.1, hp.2.2.2⟩

theorem pocketDomain_subset_gratingUpperStrip (f g : ℝ → ℝ) (a₀ a₁ : ℝ) :
    pocketDomain f g a₀ a₁ ⊆ PeriodicGrating.gratingUpperStrip f := fun _ hp ↦ by
  rw [PeriodicGrating.mem_gratingUpperStrip_iff]; exact hp.2.2.1

theorem closure_pocketDomain_subset {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a₀ a₁ : ℝ) :
    closure (pocketDomain f g a₀ a₁) ⊆
      {p : EuclideanSpace ℝ (Fin 2) | a₀ ≤ p 0 ∧ p 0 ≤ a₁ ∧ f (p 0) ≤ p 1 ∧ p 1 ≤ g (p 0)} := by
  refine closure_minimal (fun _ hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩) ?_
  convert ((isClosed_le (continuous_const (y := a₀)) (continuous_coord_geom 0)).inter
    (isClosed_le (continuous_coord_geom 0) (continuous_const (y := a₁)))).inter
    ((isClosed_le (hf.comp (continuous_coord_geom 0)) (continuous_coord_geom 1)).inter
      (isClosed_le (continuous_coord_geom 1) (hg.comp (continuous_coord_geom 0)))) using 1
  ext p; simp only [mem_inter_iff, mem_ofPred_eq, Function.comp_apply, and_assoc]

theorem frontier_pocketDomain_subset {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {a₀ a₁ : ℝ} (h₀ : f a₀ = g a₀) (h₁ : f a₁ = g a₁) :
    frontier (pocketDomain f g a₀ a₁) ⊆
      {p : EuclideanSpace ℝ (Fin 2) |
        a₀ ≤ p 0 ∧ p 0 ≤ a₁ ∧ (p 1 = f (p 0) ∨ p 1 = g (p 0))} := by
  intro p hp
  have hp_cl := closure_pocketDomain_subset hf hg a₀ a₁ hp.1
  have hp_not : p ∉ pocketDomain f g a₀ a₁ := by
    rw [← (isOpen_pocketDomain hf hg a₀ a₁).interior_eq]; exact hp.2
  refine ⟨hp_cl.1, hp_cl.2.1, ?_⟩
  by_cases ha₀ : p 0 = a₀
  · refine Or.inl ?_
    have hf_le := hp_cl.2.2.1; have hg_le := hp_cl.2.2.2
    rw [ha₀, ← h₀] at hg_le; rw [ha₀] at hf_le ⊢; exact le_antisymm hg_le hf_le
  · by_cases ha₁ : p 0 = a₁
    · refine Or.inl ?_
      have hf_le := hp_cl.2.2.1; have hg_le := hp_cl.2.2.2
      rw [ha₁, ← h₁] at hg_le; rw [ha₁] at hf_le ⊢; exact le_antisymm hg_le hf_le
    · by_cases hlow : p 1 = f (p 0)
      · exact Or.inl hlow
      · exact Or.inr (le_antisymm hp_cl.2.2.2 (le_of_not_gt fun hg_lt ↦
          hp_not ⟨lt_of_le_of_ne hp_cl.1 (Ne.symm ha₀), lt_of_le_of_ne hp_cl.2.1 ha₁,
            lt_of_le_of_ne hp_cl.2.2.1 (Ne.symm hlow), hg_lt⟩))

/-! ### 5. Two-Grating Profile Dichotomy (Case 1 vs. Case 2) -/

private lemma exists_mem_Icc_eq_of_opposite_signs {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {a b : ℝ} (hfa : f a < g a) (hgb : g b ≤ f b) :
    ∃ c ∈ Icc (min a b) (max a b), f c = g c := by
  by_cases hab : a ≤ b
  · rw [min_eq_left hab, max_eq_right hab]
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc hab (hf.sub hg).continuousOn
      ⟨sub_nonpos.mpr hfa.le, sub_nonneg.mpr hgb⟩
    exact ⟨c, hc_mem, sub_eq_zero.mp hc0⟩
  · have hba : b ≤ a := le_of_not_ge hab
    rw [min_eq_right hba, max_eq_left hba]
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_Icc' hba (hf.sub hg).continuousOn
      ⟨sub_nonpos.mpr hfa.le, sub_nonneg.mpr hgb⟩
    exact ⟨c, hc_mem, sub_eq_zero.mp hc0⟩

/-- **Two-grating Case 1 / Case 2 dichotomy**: any two distinct continuous `Λ`-periodic profiles
`f ≠ g` (`Λ > 0`) either satisfy a strict global ordering (`∀ x, f x < g x` or `∀ x, g x < f x`,
Case 1: global periodic layer) or enclose a bounded groove pocket `(a₀, a₁)` of width
`a₁ - a₀ ≤ Λ` with `f aⱼ = g aⱼ` and strict ordering on `(a₀, a₁)` (Case 2: bounded pocket). -/
theorem two_grating_profile_dichotomy {Λ : ℝ} (hΛ : 0 < Λ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf_per : f.Periodic Λ) (hg_per : g.Periodic Λ)
    (hne : f ≠ g) :
    ((∀ x, f x < g x) ∨ (∀ x, g x < f x)) ∨
      ∃ a₀ a₁ : ℝ, a₀ < a₁ ∧ a₁ - a₀ ≤ Λ ∧
        ((f a₀ = g a₀ ∧ f a₁ = g a₁ ∧ ∀ x ∈ Ioo a₀ a₁, f x < g x) ∨
         (g a₀ = f a₀ ∧ g a₁ = f a₁ ∧ ∀ x ∈ Ioo a₀ a₁, g x < f x)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hne
  by_cases hzero : ∃ c : ℝ, f c = g c
  · refine Or.inr ?_
    obtain ⟨c, hc⟩ := hzero
    let k : ℤ := Int.floor ((x₀ - c) / Λ)
    have hk_lo : (k : ℝ) * Λ ≤ x₀ - c := (le_div_iff₀ hΛ).mp (Int.floor_le ((x₀ - c) / Λ))
    have hk_hi : x₀ - c < ((k : ℝ) + 1) * Λ :=
      (div_lt_iff₀ hΛ).mp (Int.lt_floor_add_one ((x₀ - c) / Λ))
    let L : ℝ := c + (k : ℝ) * Λ
    let R : ℝ := c + ((k : ℝ) + 1) * Λ
    have hL_eq : f L = g L := by dsimp only [L]; rw [hf_per.int_mul k c, hg_per.int_mul k c, hc]
    have hR_eq : f R = g R := by
      dsimp only [R]
      rw [show c + ((k : ℝ) + 1) * Λ = c + ((k + 1 : ℤ) : ℝ) * Λ by push_cast; ring,
        hf_per.int_mul (k + 1) c, hg_per.int_mul (k + 1) c, hc]
    have hLx₀ : L < x₀ := lt_of_le_of_ne (by dsimp only [L]; linarith) fun h ↦ by
      rw [← h] at hx₀; exact hx₀ hL_eq
    have hx₀R : x₀ < R := by dsimp only [R]; linarith
    let Z : Set ℝ := {x : ℝ | f x = g x}
    have hZ_closed : IsClosed Z := isClosed_eq hf hg
    let Z_left : Set ℝ := Z ∩ Icc L x₀
    let Z_right : Set ℝ := Z ∩ Icc x₀ R
    have hZl_bdd : BddAbove Z_left := ⟨x₀, fun _ hx ↦ hx.2.2⟩
    have hZr_bdd : BddBelow Z_right := ⟨x₀, fun _ hx ↦ hx.2.1⟩
    let a₀ : ℝ := sSup Z_left
    let a₁ : ℝ := sInf Z_right
    have ha₀_mem : a₀ ∈ Z_left :=
      (hZ_closed.inter isClosed_Icc).csSup_mem ⟨L, hL_eq, le_rfl, hLx₀.le⟩ hZl_bdd
    have ha₁_mem : a₁ ∈ Z_right :=
      (hZ_closed.inter isClosed_Icc).csInf_mem ⟨R, hR_eq, hx₀R.le, le_rfl⟩ hZr_bdd
    have ha₀_eq : f a₀ = g a₀ := ha₀_mem.1
    have ha₁_eq : f a₁ = g a₁ := ha₁_mem.1
    have ha₀_x₀ : a₀ < x₀ := lt_of_le_of_ne ha₀_mem.2.2 fun h ↦ by
      rw [← h] at hx₀; exact hx₀ ha₀_eq
    have hx₀_a₁ : x₀ < a₁ := lt_of_le_of_ne ha₁_mem.2.1 fun h ↦ by
      rw [h] at hx₀; exact hx₀ ha₁_eq
    have hne_Ioo : ∀ x ∈ Ioo a₀ a₁, f x ≠ g x := fun x hx hfx ↦ by
      by_cases hxx₀ : x ≤ x₀
      · exact absurd (le_csSup hZl_bdd ⟨hfx, ha₀_mem.2.1.trans hx.1.le, hxx₀⟩) (not_le_of_gt hx.1)
      · exact absurd (csInf_le hZr_bdd ⟨hfx, (lt_of_not_ge hxx₀).le, hx.2.le.trans ha₁_mem.2.2⟩)
          (not_le_of_gt hx.2)
    refine ⟨a₀, a₁, ha₀_x₀.trans hx₀_a₁,
      by have hRL : R - L = Λ := by dsimp only [L, R]; ring
         linarith [ha₀_mem.2.1, ha₁_mem.2.2], ?_⟩
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · refine Or.inl ⟨ha₀_eq, ha₁_eq, fun x hx ↦ ?_⟩
      by_contra hnot; push Not at hnot
      obtain ⟨z, hz_mem, hz_eq⟩ := exists_mem_Icc_eq_of_opposite_signs hf hg hlt hnot
      exact hne_Ioo z ⟨(lt_min ha₀_x₀ hx.1).trans_le hz_mem.1,
        hz_mem.2.trans_lt (max_lt hx₀_a₁ hx.2)⟩ hz_eq
    · refine Or.inr ⟨ha₀_eq.symm, ha₁_eq.symm, fun x hx ↦ ?_⟩
      by_contra hnot; push Not at hnot
      obtain ⟨z, hz_mem, hz_eq⟩ := exists_mem_Icc_eq_of_opposite_signs hg hf hgt hnot
      exact hne_Ioo z ⟨(lt_min ha₀_x₀ hx.1).trans_le hz_mem.1,
        hz_mem.2.trans_lt (max_lt hx₀_a₁ hx.2)⟩ hz_eq.symm
  · push Not at hzero
    refine Or.inl ?_
    rcases lt_or_gt_of_ne hx₀ with hlt | hgt
    · refine Or.inl fun x ↦ ?_
      by_contra hnot; push Not at hnot
      obtain ⟨c, -, hc⟩ := exists_mem_Icc_eq_of_opposite_signs hf hg hlt hnot
      exact hzero c hc
    · refine Or.inr fun x ↦ ?_
      by_contra hnot; push Not at hnot
      obtain ⟨c, -, hc⟩ := exists_mem_Icc_eq_of_opposite_signs hg hf hgt hnot
      exact hzero c hc.symm

/-! ### 6. Non-Vacuity Witnesses -/

private lemma isGratingProfile_cos_fifth :
    IsGratingProfile (2 * Real.pi) (fun x : ℝ ↦ (1 / 5 : ℝ) * Real.cos x) :=
  ⟨(contDiff_const (c := (1 / 5 : ℝ))).mul Real.contDiff_cos,
    fun x ↦ by dsimp only; rw [Real.cos_periodic x]⟩

/-- Genuine non-vacuity witness for the single-grating geometric setup: `Λ = 2π`, `h = 1`, and
`f(x) = (1/5) cos x` form a `C²_{per}(0, Λ)` grating profile below `y = h` with nonempty cell
`Ω_h`, bottom surface `Γ`, and measurement line `Γ_h`. -/
theorem exists_gratingProfile_example :
    ∃ (Λ h : ℝ) (f : ℝ → ℝ),
      0 < Λ ∧ IsGratingProfile Λ f ∧ (∀ x : ℝ, f x < h) ∧
        (gratingCellOmegaH f Λ h).Nonempty ∧ (gratingSurfaceGamma f Λ).Nonempty ∧
        (gratingTopGammaH Λ h).Nonempty := by
  let Λ : ℝ := 2 * Real.pi
  let f : ℝ → ℝ := fun x ↦ (1 / 5 : ℝ) * Real.cos x
  refine ⟨Λ, 1, f, by dsimp only [Λ]; positivity [Real.pi_pos], isGratingProfile_cos_fifth,
    fun x ↦ by dsimp only [f]; linarith [Real.cos_le_one x], ?_, ?_, ?_⟩
  · refine ⟨Elasticity.planarRealVecMk Real.pi (1 / 2), ?_⟩
    simp only [mem_gratingCellOmegaH_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply, f, Λ, Real.cos_pi]
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos], by norm_num, by norm_num⟩
  · refine ⟨Elasticity.planarRealVecMk Real.pi (f Real.pi), ?_⟩
    simp only [mem_gratingSurfaceGamma_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply, Λ]
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos], trivial⟩
  · refine ⟨Elasticity.planarRealVecMk Real.pi 1, ?_⟩
    simp only [mem_gratingTopGammaH_iff, Elasticity.planarRealVecMk_zero_apply,
      Elasticity.planarRealVecMk_one_apply, Λ]
    exact ⟨Real.pi_pos, by linarith [Real.pi_pos], trivial⟩

/-- Genuine non-vacuity witness for Case 1 (`layerRegionD`): two strictly ordered `C²_{per}`
profiles `f(x) = (1/5) cos x` and `g(x) = (1/5) cos x + 1`. -/
theorem exists_layerRegion_example :
    ∃ (Λ : ℝ) (f g : ℝ → ℝ),
      0 < Λ ∧ IsGratingProfile Λ f ∧ IsGratingProfile Λ g ∧ (∀ x : ℝ, f x < g x) ∧
        (layerRegionD f g Λ).Nonempty := by
  let Λ : ℝ := 2 * Real.pi
  let f : ℝ → ℝ := fun x ↦ (1 / 5 : ℝ) * Real.cos x
  let g : ℝ → ℝ := fun x ↦ (1 / 5 : ℝ) * Real.cos x + 1
  have hg_prof : IsGratingProfile Λ g :=
    ⟨((contDiff_const (c := (1 / 5 : ℝ))).mul Real.contDiff_cos).add contDiff_const,
      fun x ↦ by dsimp only [g, Λ]; rw [Real.cos_periodic x]⟩
  have hfg : ∀ x : ℝ, f x < g x := fun x ↦ by dsimp only [f, g]; linarith
  refine ⟨Λ, f, g, by dsimp only [Λ]; positivity [Real.pi_pos], isGratingProfile_cos_fifth,
    hg_prof, hfg, ⟨Elasticity.planarRealVecMk Real.pi ((f Real.pi + g Real.pi) / 2), ?_⟩⟩
  simp only [mem_layerRegionD_iff, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply, Λ]
  exact ⟨Real.pi_pos, by linarith [Real.pi_pos], by linarith [hfg Real.pi],
    by linarith [hfg Real.pi]⟩

/-- Genuine non-vacuity witness for Case 2 (`pocketDomain`): intersecting `C²_{per}` profiles
`f(x) = 0` and `g(x) = (1/5) sin x` enclosing a nonempty pocket on `(0, π)`. -/
theorem exists_pocketDomain_example :
    ∃ (Λ a₀ a₁ : ℝ) (f g : ℝ → ℝ),
      0 < Λ ∧ IsGratingProfile Λ f ∧ IsGratingProfile Λ g ∧ a₀ < a₁ ∧ a₁ - a₀ ≤ Λ ∧
        f a₀ = g a₀ ∧ f a₁ = g a₁ ∧ (∀ x ∈ Ioo a₀ a₁, f x < g x) ∧
        (pocketDomain f g a₀ a₁).Nonempty := by
  let Λ : ℝ := 2 * Real.pi
  let f : ℝ → ℝ := fun _ ↦ 0
  let g : ℝ → ℝ := fun x ↦ (1 / 5 : ℝ) * Real.sin x
  have hg_prof : IsGratingProfile Λ g :=
    ⟨(contDiff_const (c := (1 / 5 : ℝ))).mul Real.contDiff_sin,
      fun x ↦ by dsimp only [g, Λ]; rw [Real.sin_periodic x]⟩
  have hfg : ∀ x ∈ Ioo 0 Real.pi, f x < g x := fun x hx ↦
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  exact ⟨Λ, 0, Real.pi, f, g, by dsimp only [Λ]; positivity [Real.pi_pos],
    ⟨contDiff_const, fun _ ↦ rfl⟩, hg_prof, Real.pi_pos,
    by dsimp only [Λ]; linarith [Real.pi_pos], by simp [f, g], by simp [f, g], hfg,
    nonempty_pocketDomain Real.pi_pos hfg⟩

end Papers.arxiv_2404_07763

end
