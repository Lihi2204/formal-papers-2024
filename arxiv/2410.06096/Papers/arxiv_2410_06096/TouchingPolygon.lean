module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko,
   "Stability of reverse isoperimetric inequalities in the plane: Area, Cheeger, and inradius",
   arXiv:2410.06096, https://arxiv.org/abs/2410.06096, DOI: https://doi.org/10.1112/blms.70292.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06096.TouchingArcCalculus
public import PaperLib.Geometry.Convex.InnerParallel.PlanarSteiner
public import PaperLib.Geometry.Convex.InnerParallel.LambdaConvexBody
public import PaperLib.Geometry.Convex.InnerParallel.LambdaLens
public import PaperLib.Geometry.Convex.InnerParallel.ReverseInradius

import PaperLib.Geometry.SpaceForm.RadialCalculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Touching Planar $1$-Convex Polygons and Curvilinear Sector Stability

Polar sector decomposition, curvilinear sector rotation proximity, and conditional Hausdorff
stability for planar $1$-convex polygons whose sides all touch their maximal inscribed disk,
verified under standard Lean axioms.

## Source correspondence

- `Stability_Lambda_convex_final.tex`: Section 4.2
  (`\label{SSec:UnderAss}`, lines 750–903: `\label{Eq:Touching}`, curvilinear triangles
  $\Omega_i$ and $\tilde{\Omega}_j$, Claim 4.3, and the conditional Hausdorff stability proof).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2410_06096

section PlanarGeometry

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ### 1. Planar Curvilinear Sectors and Sector Hausdorff Bounds -/

/-- Closed planar curvilinear sector of $S \subseteq \mathbb{R}^2$ centered at $o$ over the angular
interval $[\alpha, \beta]$. -/
def planarSector (S : Set E₂) (o : E₂) (α β : ℝ) : Set E₂ :=
  S ∩ {x : E₂ | ∃ ρ ≥ (0 : ℝ), ∃ θ ∈ Set.Icc α β, x = o + ρ • (planarUnitVec θ : E₂)}

/-- Definitional expansion of `planarSector`. -/
theorem planarSector_def (S : Set E₂) (o : E₂) (α β : ℝ) :
    planarSector S o α β =
      S ∩ {x : E₂ | ∃ ρ ≥ (0 : ℝ), ∃ θ ∈ Set.Icc α β, x = o + ρ • (planarUnitVec θ : E₂)} := by
  rfl

/-- Membership characterization for `planarSector`. -/
@[simp, grind =]
theorem mem_planarSector {S : Set E₂} {o x : E₂} {α β : ℝ} :
    x ∈ planarSector S o α β ↔
      x ∈ S ∧ ∃ ρ ≥ (0 : ℝ), ∃ θ ∈ Set.Icc α β, x = o + ρ • (planarUnitVec θ : E₂) := Iff.rfl

private lemma planarSector_translate (S : Set E₂) (o : E₂) (α β : ℝ) :
    (IsometryEquiv.addLeft o) '' planarSector ((IsometryEquiv.addLeft (-o)) '' S) 0 α β =
      planarSector S o α β := by
  ext x; simp only [Set.mem_image, mem_planarSector, IsometryEquiv.addLeft_apply, zero_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨⟨z, hzS, rfl⟩, ρ, hρ, θ, hθ, hy⟩, rfl⟩
    exact ⟨by simpa using hzS, ρ, hρ, θ, hθ, by rw [hy]⟩
  · rintro ⟨hxS, ρ, hρ, θ, hθ, rfl⟩
    exact ⟨ρ • (planarUnitVec θ : E₂), ⟨⟨o + ρ • (planarUnitVec θ : E₂), hxS, by abel⟩,
      ρ, hρ, θ, hθ, rfl⟩, rfl⟩

private lemma mem_planarSector_zero_iff_radialFun {S : Set E₂} (hS : IsCompact S)
    (hstar : StarConvex ℝ (0 : E₂) S) (h0 : (0 : E₂) ∈ S) {α β : ℝ} (hαβ : α ≤ β) {x : E₂} :
    x ∈ planarSector S 0 α β ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ θ ∈ Set.Icc α β,
        x = (t * Convex.radialFun S (planarUnitVec θ : E₂)) • (planarUnitVec θ : E₂) := by
  have hne : ∀ θ : ℝ, (planarUnitVec θ : E₂) ≠ 0 := fun θ h ↦ by
    have h1 := norm_eq_of_mem_sphere (planarUnitVec θ); simp [h] at h1
  rw [mem_planarSector]; refine ⟨?_, ?_⟩
  · rintro ⟨hxS, ρ, hρ, θ, hθ, rfl⟩
    rw [zero_add] at hxS ⊢
    rcases hρ.eq_or_lt with rfl | hρ_pos
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, α, ⟨le_rfl, hαβ⟩, by simp⟩
    · have hle := (Convex.smul_mem_iff_le_radialFun hS hstar h0 (hne θ) hρ_pos.le).mp hxS
      have hR_pos : 0 < Convex.radialFun S (planarUnitVec θ : E₂) := hρ_pos.trans_le hle
      exact ⟨ρ / Convex.radialFun S (planarUnitVec θ : E₂),
        ⟨div_nonneg hρ_pos.le hR_pos.le, (div_le_one hR_pos).mpr hle⟩, θ, hθ,
        by rw [div_mul_cancel₀ _ hR_pos.ne']⟩
  · rintro ⟨t, ht, θ, hθ, rfl⟩
    have hmem := hstar (Convex.radialFun_smul_mem hS h0 (hne θ))
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simp only [smul_zero, zero_add, smul_smul] at hmem
    exact ⟨hmem, t * Convex.radialFun S (planarUnitVec θ : E₂),
      mul_nonneg ht.1 (Convex.radialFun_nonneg S _), θ, hθ, by simp⟩

private lemma hausdorffDist_planarSector_zero_le {S₁_set S₂_set : Set E₂}
    (hS₁ : IsCompact S₁_set) (hstar₁ : StarConvex ℝ (0 : E₂) S₁_set) (h0₁ : (0 : E₂) ∈ S₁_set)
    (hS₂ : IsCompact S₂_set) (hstar₂ : StarConvex ℝ (0 : E₂) S₂_set) (h0₂ : (0 : E₂) ∈ S₂_set)
    {r α₁ β₁ α₂ β₂ δ : ℝ} (hr : r ∈ Set.Ioc 0 1) (hαβ₁ : α₁ ≤ β₁) (hαβ₂ : α₂ ≤ β₂) (hδ : 0 ≤ δ)
    {ϑ₁ ϑ₂ : ℝ → ℝ}
    (hϑ₁_mem : ∀ θ ∈ Set.Icc α₁ β₁, ϑ₁ θ ∈ Set.Icc 0 (Real.pi / 2) ∧
      Convex.radialFun S₁_set (planarUnitVec θ : E₂) = SpaceForm.radialLen 0 1 r (ϑ₁ θ))
    (hϑ₂_mem : ∀ θ ∈ Set.Icc α₂ β₂, ϑ₂ θ ∈ Set.Icc 0 (Real.pi / 2) ∧
      Convex.radialFun S₂_set (planarUnitVec θ : E₂) = SpaceForm.radialLen 0 1 r (ϑ₂ θ))
    (hbnd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |ϑ₁ ((1 - s) * α₁ + s * β₁) - ϑ₂ ((1 - s) * α₂ + s * β₂)| +
        |((1 - s) * α₁ + s * β₁) - ((1 - s) * α₂ + s * β₂)| ≤ δ) :
    Metric.hausdorffDist (planarSector S₁_set 0 α₁ β₁) (planarSector S₂_set 0 α₂ β₂) ≤ δ := by
  have hlin_mem : ∀ a b : ℝ, a ≤ b → ∀ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) * a + s * b ∈ Set.Icc a b :=
    fun a b hab s hs ↦ ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hlin_surj : ∀ a b : ℝ, a ≤ b → ∀ θ ∈ Set.Icc a b,
      ∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) * a + s * b = θ := fun a b hab θ hθ ↦ by
    rcases hab.eq_or_lt with rfl | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm hθ.2 hθ.1]⟩
    · refine ⟨(θ - a) / (b - a), ⟨div_nonneg (by linarith [hθ.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hθ.2])⟩, ?_⟩
      field_simp [(sub_pos.mpr hlt).ne']; ring
  refine Metric.hausdorffDist_le_of_mem_dist hδ (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨t, ht, θ₁, hθ₁, rfl⟩ := (mem_planarSector_zero_iff_radialFun hS₁ hstar₁ h0₁ hαβ₁).mp hx
    obtain ⟨s, hs, rfl⟩ := hlin_surj α₁ β₁ hαβ₁ θ₁ hθ₁
    have hθ₂ := hlin_mem α₂ β₂ hαβ₂ s hs
    refine ⟨(t * Convex.radialFun S₂_set (planarUnitVec ((1 - s) * α₂ + s * β₂) : E₂)) •
        (planarUnitVec ((1 - s) * α₂ + s * β₂) : E₂),
      (mem_planarSector_zero_iff_radialFun hS₂ hstar₂ h0₂ hαβ₂).mpr ⟨t, ht, _, hθ₂, rfl⟩, ?_⟩
    rw [(hϑ₁_mem _ hθ₁).2, (hϑ₂_mem _ hθ₂).2]
    exact (dist_ray_radialLen_le hr ht (hϑ₁_mem _ hθ₁).1 (hϑ₂_mem _ hθ₂).1).trans (hbnd s hs)
  · obtain ⟨t, ht, θ₂, hθ₂, rfl⟩ := (mem_planarSector_zero_iff_radialFun hS₂ hstar₂ h0₂ hαβ₂).mp hy
    obtain ⟨s, hs, rfl⟩ := hlin_surj α₂ β₂ hαβ₂ θ₂ hθ₂
    have hθ₁ := hlin_mem α₁ β₁ hαβ₁ s hs
    refine ⟨(t * Convex.radialFun S₁_set (planarUnitVec ((1 - s) * α₁ + s * β₁) : E₂)) •
        (planarUnitVec ((1 - s) * α₁ + s * β₁) : E₂),
      (mem_planarSector_zero_iff_radialFun hS₁ hstar₁ h0₁ hαβ₁).mpr ⟨t, ht, _, hθ₁, rfl⟩, ?_⟩
    rw [dist_comm, (hϑ₁_mem _ hθ₁).2, (hϑ₂_mem _ hθ₂).2]
    exact (dist_ray_radialLen_le hr ht (hϑ₁_mem _ hθ₁).1 (hϑ₂_mem _ hθ₂).1).trans (hbnd s hs)

private lemma cone_eq_halfplanes (o : E₂) {α β : ℝ} (h0 : 0 < β - α) (hpi : β - α ≤ Real.pi) :
    {x : E₂ | ∃ ρ ≥ (0 : ℝ), ∃ θ ∈ Set.Icc α β, x = o + ρ • (planarUnitVec θ : E₂)} =
      {x : E₂ | 0 ≤ ⟪x - o, (planarUnitVec (α + Real.pi / 2) : E₂)⟫ ∧
        0 ≤ ⟪x - o, (planarUnitVec (β - Real.pi / 2) : E₂)⟫} := by
  have hsin_l : ∀ θ : ℝ, ⟪(planarUnitVec θ : E₂), (planarUnitVec (α + Real.pi / 2) : E₂)⟫ =
      Real.sin (θ - α) := fun θ ↦ by
    rw [inner_planarUnitVec, show θ - (α + Real.pi / 2) = (θ - α) - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  have hsin_r : ∀ θ : ℝ, ⟪(planarUnitVec θ : E₂), (planarUnitVec (β - Real.pi / 2) : E₂)⟫ =
      Real.sin (β - θ) := fun θ ↦ by
    rw [inner_planarUnitVec, show θ - (β - Real.pi / 2) = Real.pi / 2 - (β - θ) by ring,
      Real.cos_pi_div_two_sub]
  ext x; simp only [Set.mem_ofPred]; set v := x - o
  have hx_iff : ∀ ρ θ : ℝ, (x = o + ρ • (planarUnitVec θ : E₂)) ↔
      (v = ρ • (planarUnitVec θ : E₂)) := fun _ _ ↦
    ⟨fun h ↦ by dsimp only [v]; rw [h]; abel, fun h ↦ by dsimp only [v] at h; rw [← h]; abel⟩
  simp_rw [hx_iff]; refine ⟨?_, fun ⟨hv1, hv2⟩ ↦ ?_⟩
  · rintro ⟨ρ, hρ, θ, hθ, hv⟩
    rw [hv, real_inner_smul_left, real_inner_smul_left, hsin_l, hsin_r]
    exact ⟨mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
        (by linarith [hθ.2])),
      mul_nonneg hρ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2])
        (by linarith [hθ.1]))⟩
  · by_cases hv0 : v = 0
    · exact ⟨0, le_rfl, α, ⟨le_rfl, by linarith⟩, by simp [hv0]⟩
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : S₁ := ⟨‖v‖⁻¹ • v, by simp [norm_smul, hnorm.ne']⟩
      have hv_eq : v = ‖v‖ • (u : E₂) := by simp [u, smul_inv_smul₀ hnorm.ne']
      set θ₀ := angleOf u; set k : ℤ := ⌊(θ₀ - α) / (2 * Real.pi)⌋
      set θ := θ₀ - k * (2 * Real.pi); have h2pi : 0 < 2 * Real.pi := by positivity
      have hθ_lo : α ≤ θ := by
        have hm := mul_le_mul_of_nonneg_right (Int.floor_le ((θ₀ - α) / (2 * Real.pi))) h2pi.le
        rw [div_mul_cancel₀ _ h2pi.ne'] at hm; dsimp only [θ, k]; linarith
      have hθ_hi : θ < α + 2 * Real.pi := by
        have hm := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((θ₀ - α) / (2 * Real.pi))) h2pi
        rw [div_mul_cancel₀ _ h2pi.ne', add_mul, one_mul] at hm; dsimp only [θ, k]; linarith
      have hu_eq : planarUnitVec θ = u :=
        (Function.Periodic.sub_int_mul_eq planarUnitVec_add_two_pi k).trans
          (planarUnitVec_angleOf u)
      rw [hv_eq, ← hu_eq, real_inner_smul_left, hsin_l] at hv1
      rw [hv_eq, ← hu_eq, real_inner_smul_left, hsin_r] at hv2
      have hs1 := nonneg_of_mul_nonneg_right hv1 hnorm
      have hs2 := nonneg_of_mul_nonneg_right hv2 hnorm
      have hθ_le_αpi : θ ≤ α + Real.pi := by
        by_contra hgt; push Not at hgt
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := (θ - α) - Real.pi)
          (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at hpos; linarith
      have hθ_le_β : θ ≤ β := by
        by_contra hgt; push Not at hgt
        have hpos := Real.sin_pos_of_pos_of_lt_pi (x := θ - β) (by linarith) (by linarith)
        rw [show θ - β = -(β - θ) by ring, Real.sin_neg] at hpos; linarith
      exact ⟨‖v‖, hnorm.le, θ, ⟨hθ_lo, hθ_le_β⟩, hv_eq.trans (by rw [hu_eq])⟩

private lemma isCompact_and_convex_planarSector {S : Set E₂} (hS_comp : IsCompact S)
    (hS_conv : Convex ℝ S) (o : E₂) {α β : ℝ} (h0 : 0 < β - α) (hpi : β - α ≤ Real.pi) :
    IsCompact (planarSector S o α β) ∧ Convex ℝ (planarSector S o α β) := by
  rw [planarSector_def, cone_eq_halfplanes o h0 hpi]
  have hclosed : IsClosed {x : E₂ | 0 ≤ ⟪x - o, (planarUnitVec (α + Real.pi / 2) : E₂)⟫ ∧
      0 ≤ ⟪x - o, (planarUnitVec (β - Real.pi / 2) : E₂)⟫} := by
    rw [Set.ofPred_and]
    exact (isClosed_le continuous_const
        (((continuous_id (X := E₂)).sub continuous_const).inner continuous_const)).inter
      (isClosed_le continuous_const
        (((continuous_id (X := E₂)).sub continuous_const).inner continuous_const))
  have hconv : Convex ℝ {x : E₂ | 0 ≤ ⟪x - o, (planarUnitVec (α + Real.pi / 2) : E₂)⟫ ∧
      0 ≤ ⟪x - o, (planarUnitVec (β - Real.pi / 2) : E₂)⟫} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred] at hx hy ⊢
    rw [show a • x + b • y - o = a • (x - o) + b • (y - o) by
      calc a • x + b • y - o = a • x + b • y - (a + b) • o := by rw [hab, one_smul]
        _ = a • (x - o) + b • (y - o) := by module]
    simp only [inner_add_left, real_inner_smul_left]
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩
  exact ⟨hS_comp.inter_right hclosed, hS_conv.inter hconv⟩

private lemma planarSector_union_adjacent (S : Set E₂) (o : E₂) {α μ β : ℝ}
    (hαμ : α ≤ μ) (hμβ : μ ≤ β) :
    planarSector S o α μ ∪ planarSector S o μ β = planarSector S o α β := by
  ext x; simp only [Set.mem_union, mem_planarSector]
  refine ⟨?_, fun ⟨hxS, ρ, hρ, θ, hθ, hx⟩ ↦ ?_⟩
  · rintro (⟨hxS, ρ, hρ, θ, hθ, hx⟩ | ⟨hxS, ρ, hρ, θ, hθ, hx⟩)
    · exact ⟨hxS, ρ, hρ, θ, ⟨hθ.1, hθ.2.trans hμβ⟩, hx⟩
    · exact ⟨hxS, ρ, hρ, θ, ⟨hαμ.trans hθ.1, hθ.2⟩, hx⟩
  · rcases le_total θ μ with hle | hge
    · exact Or.inl ⟨hxS, ρ, hρ, θ, ⟨hθ.1, hle⟩, hx⟩
    · exact Or.inr ⟨hxS, ρ, hρ, θ, ⟨hge, hθ.2⟩, hx⟩

private lemma iUnion_planarSector_eq_self (S : Set E₂) (o : E₂) {N : ℕ}
    (hN : 0 < N) {ψ : Fin (N + 1) → ℝ} (hmono : Monotone ψ)
    (hlast : ψ (Fin.last N) = ψ 0 + 2 * Real.pi) :
    (⋃ i : Fin N, planarSector S o (ψ i.castSucc) (ψ i.succ)) = S := by
  ext x; simp only [Set.mem_iUnion, mem_planarSector]
  refine ⟨fun ⟨_, hxS, _⟩ ↦ hxS, fun hxS ↦ ?_⟩
  by_cases hxo : x = o
  · exact ⟨⟨0, hN⟩, hxS, 0, le_rfl, ψ 0, ⟨le_rfl, hmono (Fin.zero_le _)⟩, by simp [hxo]⟩
  · have hnorm : 0 < ‖x - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxo)
    let u : S₁ := ⟨‖x - o‖⁻¹ • (x - o), by simp [norm_smul, hnorm.ne']⟩
    set θ₀ := angleOf u; set k : ℤ := ⌊(θ₀ - ψ 0) / (2 * Real.pi)⌋
    set θ := θ₀ - k * (2 * Real.pi); have h2pi : 0 < 2 * Real.pi := by positivity
    have hθ_lo : ψ 0 ≤ θ := by
      have hm := mul_le_mul_of_nonneg_right (Int.floor_le ((θ₀ - ψ 0) / (2 * Real.pi))) h2pi.le
      rw [div_mul_cancel₀ _ h2pi.ne'] at hm; dsimp only [θ, k]; linarith
    have hθ_hi : θ < ψ (Fin.last N) := by
      have hm := mul_lt_mul_of_pos_right (Int.lt_floor_add_one ((θ₀ - ψ 0) / (2 * Real.pi))) h2pi
      rw [div_mul_cancel₀ _ h2pi.ne', add_mul, one_mul] at hm; dsimp only [θ, k]; linarith
    have hu_eq : planarUnitVec θ = u :=
      (Function.Periodic.sub_int_mul_eq planarUnitVec_add_two_pi k).trans (planarUnitVec_angleOf u)
    have hex : ∃ j : ℕ, ∃ hj : j < N + 1, θ < ψ ⟨j, hj⟩ := ⟨N, Nat.lt_succ_self N, hθ_hi⟩
    classical
    set j := Nat.find hex
    obtain ⟨hj_lt, hj_gt⟩ := Nat.find_spec hex
    have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ by
      have h0 : (⟨j, hj_lt⟩ : Fin (N + 1)) = 0 := by ext; exact hj0
      exact not_lt_of_ge hθ_lo (h0 ▸ hj_gt)
    let i : Fin N := ⟨j - 1, by omega⟩
    have hge : ψ i.castSucc ≤ θ := le_of_not_gt fun hlt ↦
      Nat.find_min hex (by omega : j - 1 < j) ⟨by omega, hlt⟩
    have hle : θ ≤ ψ i.succ := by
      have heq : (i.succ : Fin (N + 1)) = ⟨j, hj_lt⟩ := by ext; simp [i]; omega
      exact heq ▸ hj_gt.le
    exact ⟨i, hxS, ‖x - o‖, hnorm.le, θ, ⟨hge, hle⟩, by
      rw [hu_eq]; simp [u, smul_inv_smul₀ hnorm.ne']⟩

private lemma full_planarSector_eq_self (S : Set E₂) (o : E₂) (α : ℝ) :
    planarSector S o α (α + 2 * Real.pi) = S := by
  let ψ : Fin 2 → ℝ := ![α, α + 2 * Real.pi]
  have h := iUnion_planarSector_eq_self S o zero_lt_one (ψ := ψ)
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by fin_cases i; simp [ψ]; linarith [Real.pi_pos]) rfl
  conv_rhs => rw [← h]
  ext x; simp only [Set.mem_iUnion]
  exact ⟨fun hx ↦ ⟨0, hx⟩, fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi⟩

private lemma euclideanLens_translate_one (o : E₂) (e : S₁) (r : ℝ) :
    (IsometryEquiv.addLeft o) '' Convex.euclideanLens 1 0 e r = Convex.euclideanLens 1 o e r := by
  ext x
  simp only [Set.mem_image, Convex.euclideanLens_def, Set.mem_inter_iff, Metric.mem_closedBall,
    IsometryEquiv.addLeft_apply, zero_add, zero_sub, dist_eq_norm]
  set v : E₂ := (1 / 1 - r) • (e : E₂)
  refine ⟨fun ⟨y, ⟨h1, h2⟩, hy⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨x - o, ⟨?_, ?_⟩, add_sub_cancel o x⟩⟩
  · subst hy
    exact ⟨by rwa [show o + y - (o + v) = y - v by abel],
      by rwa [show o + y - (o - v) = y - -v by abel]⟩
  · rwa [show x - o - v = x - (o + v) by abel]
  · rwa [show x - o - -v = x - (o - v) by abel]

/-! ### 2. Touching Planar $1$-Convex Polygons, Curvilinear Sectors, and Hausdorff Stability -/

/-- A planar $1$-convex polygon $K \subseteq \mathbb{R}^2$ whose sides all touch its maximal
inscribed disk $\overline{B}(o, r)$. -/
def IsTouchingOneConvexPolygon (o : E₂) (r : ℝ) (K : Set E₂) : Prop :=
  Convex.IsLambdaPolytope 1 K ∧ SpaceForm.inradius K = r ∧ Metric.closedBall o r ⊆ K ∧
    ∃ U : Finset S₁, U.Nonempty ∧
      K = ⋂ u ∈ U, Metric.closedBall (o - (1 - r) • (u : E₂)) 1

/-- Definitional expansion of `IsTouchingOneConvexPolygon`. -/
theorem isTouchingOneConvexPolygon_def (o : E₂) (r : ℝ) (K : Set E₂) :
    IsTouchingOneConvexPolygon o r K =
      (Convex.IsLambdaPolytope 1 K ∧ SpaceForm.inradius K = r ∧ Metric.closedBall o r ⊆ K ∧
        ∃ U : Finset S₁, U.Nonempty ∧
          K = ⋂ u ∈ U, Metric.closedBall (o - (1 - r) • (u : E₂)) 1) := by rfl

/-- Characterization of `IsTouchingOneConvexPolygon`. -/
@[simp, grind =]
theorem isTouchingOneConvexPolygon_iff {o : E₂} {r : ℝ} {K : Set E₂} :
    IsTouchingOneConvexPolygon o r K ↔
      Convex.IsLambdaPolytope 1 K ∧ SpaceForm.inradius K = r ∧ Metric.closedBall o r ⊆ K ∧
        ∃ U : Finset S₁, U.Nonempty ∧
          K = ⋂ u ∈ U, Metric.closedBall (o - (1 - r) • (u : E₂)) 1 := Iff.rfl

private lemma touchingPolygon_zero_props {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {U : Finset S₁}
    (hUne : U.Nonempty)
    (hK₀ : Convex.IsLambdaConvexBody 1 (⋂ u ∈ U, Metric.closedBall (-(1 - r) • (u : E₂)) 1))
    (hinr : SpaceForm.inradius
      (⋂ u ∈ U, Metric.closedBall (-(1 - r) • (u : E₂)) 1) = r)
    (hball : Metric.closedBall (0 : E₂) r ⊆
      ⋂ u ∈ U, Metric.closedBall (-(1 - r) • (u : E₂)) 1) :
    let K₀ := ⋂ u ∈ U, Metric.closedBall (-(1 - r) • (u : E₂)) 1
    (∀ v : S₁, ¬ (U : Set S₁) ⊆ Metric.openHemisphere (v : E₂)) ∧
      (∀ ω : S₁, Convex.radialFun K₀ (ω : E₂) =
        SpaceForm.radialLen 0 1 r (Metric.sphereSetDist U ω)) ∧
      (μHE[1] (frontier K₀)).toReal ≤
        ∫ ω : S₁, r * touchingKernel r (Metric.sphereSetDist U ω)
          ∂(volume : Measure E₂).toSphere := by
  set K₀ := ⋂ u ∈ U, Metric.closedBall (-(1 - r) • (u : E₂)) 1
  have hK₀_closed : IsClosed K₀ := isClosed_biInter fun _ _ ↦ Metric.isClosed_closedBall
  have hint_sub : (⋂ u ∈ U, Metric.ball (-(1 - r) • (u : E₂)) 1) ⊆ interior K₀ :=
    interior_maximal (Set.iInter₂_mono fun _ _ ↦ Metric.ball_subset_closedBall)
      (isOpen_biInter_finset fun _ _ ↦ Metric.isOpen_ball)
  have hex_sphere : ∀ x ∈ frontier K₀, ∃ u ∈ U, x ∈ Metric.sphere (-(1 - r) • (u : E₂)) 1 :=
    fun x hx ↦ by
      have hxK₀ : x ∈ K₀ := hK₀_closed.closure_eq ▸ hx.1
      have hnot : ¬ ∀ u ∈ U, x ∈ Metric.ball (-(1 - r) • (u : E₂)) 1 :=
        fun hall ↦ hx.2 (hint_sub (Set.mem_iInter₂.mpr hall))
      push Not at hnot
      obtain ⟨u, hu, hge⟩ := hnot
      rw [Metric.mem_ball, not_lt] at hge
      exact ⟨u, hu, Metric.mem_sphere.mpr (le_antisymm
        (Metric.mem_closedBall.mp (Set.mem_iInter₂.mp hxK₀ u hu)) hge)⟩
  obtain ⟨Q, Θ, -, hQ_touch, hQ_hemi, -, hΘ_mem, hΘ_eq, -, -, harea_le, -⟩ :=
    Convex.exists_theta_of_isLambdaConvexBody (by norm_num : 2 ≤ 2) zero_lt_one hK₀
      (hinr.symm ▸ hball) (by simpa [hinr] using hr.2)
  have hhemi : ∀ v : S₁, ¬ (U : Set S₁) ⊆ Metric.openHemisphere (v : E₂) := by
    have hQU : (Q : Set S₁) ⊆ (U : Set S₁) := fun q hq ↦ by
      have hfr : r • (q : E₂) ∈ frontier K₀ := hinr ▸ hQ_touch q (Finset.mem_coe.mp hq)
      obtain ⟨u, hu, hs⟩ := hex_sphere _ hfr
      rw [Metric.mem_sphere, dist_eq_norm, neg_smul, sub_neg_eq_add] at hs
      have hsq : ‖r • (q : E₂) + (1 - r) • (u : E₂)‖ ^ 2 = 1 := by rw [hs, one_pow]
      have ha0 : 0 < 1 - r := sub_pos.mpr hr.2
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hr.1.le,
        Real.norm_of_nonneg ha0.le, norm_eq_of_mem_sphere q, norm_eq_of_mem_sphere u,
        mul_one, mul_one, real_inner_smul_left, real_inner_smul_right] at hsq
      have hin1 : ⟪(q : E₂), (u : E₂)⟫ = 1 := by nlinarith [mul_pos hr.1 ha0]
      have hdiff : ‖(q : E₂) - (u : E₂)‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, norm_eq_of_mem_sphere q, norm_eq_of_mem_sphere u, hin1]; ring
      have hqu : q = u := Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff)))
      exact hqu ▸ Finset.mem_coe.mpr hu
    exact fun v hv ↦ hQ_hemi v (hQU.trans hv)
  have hrad : ∀ ω : S₁, Convex.radialFun K₀ (ω : E₂) =
      SpaceForm.radialLen 0 1 r (Metric.sphereSetDist U ω) := fun ω ↦ by
    have hmem_u : ∀ u : S₁, ∀ t ≥ (0 : ℝ),
        t • (ω : E₂) ∈ Metric.closedBall (-(1 - r) • (u : E₂)) 1 ↔
          t ≤ SpaceForm.radialLen 0 1 r (Metric.sphericalDist ω u) := fun u t ht0 ↦ by
      set a := 1 - r
      have ha0 : 0 < a := sub_pos.mpr hr.2
      have ha1 : a < 1 := by dsimp only [a]; linarith [hr.1]
      set c := ⟪(ω : E₂), (u : E₂)⟫; set θ := Metric.sphericalDist ω u
      have hcos : Real.cos θ = c := Metric.cos_sphericalDist ω u
      have hsin2 : Real.sin θ ^ 2 = 1 - c ^ 2 := by
        rw [← hcos]; linarith [Real.sin_sq_add_cos_sq θ]
      have hu_pos := rad_touchingKernel_pos hr θ
      set sroot := Real.sqrt (1 - a ^ 2 * Real.sin θ ^ 2)
      have hsroot : 0 < sroot := Real.sqrt_pos.mpr hu_pos
      have hac_le : |a * c| ≤ sroot :=
        (Real.sqrt_sq_eq_abs (a * c)) ▸ Real.sqrt_le_sqrt
          (by rw [hsin2]; nlinarith [ha0, ha1] : (a * c) ^ 2 ≤ 1 - a ^ 2 * Real.sin θ ^ 2)
      have hlow : -sroot ≤ t + a * c := by linarith [(abs_le.mp hac_le).1]
      have hlen_eq : SpaceForm.radialLen 0 1 r θ = sroot - a * c := by
        simp [SpaceForm.radialLen_def, SpaceForm.cosPhi_def, SpaceForm.radialA_def, sroot, a, hcos]
      have hquad : ‖t • (ω : E₂) + a • (u : E₂)‖ ^ 2 - 1 = (t + a * c) ^ 2 - sroot ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht0,
          Real.norm_of_nonneg ha0.le, norm_eq_of_mem_sphere ω, norm_eq_of_mem_sphere u,
          mul_one, mul_one, real_inner_smul_left, real_inner_smul_right,
          Real.sq_sqrt hu_pos.le, hsin2]
        dsimp only [c]; ring
      rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add,
        ← sq_le_one_iff₀ (norm_nonneg _), ← sub_nonpos, hquad,
        sub_nonpos, sq_le_sq, abs_of_pos hsroot, abs_le, hlen_eq]
      exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨hlow, by linarith⟩⟩
    set ℓ := SpaceForm.radialLen 0 1 r (Metric.sphereSetDist U ω)
    have hdist_mem : Metric.sphereSetDist U ω ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨Metric.sphereSetDist_nonneg U ω,
        Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hhemi ω⟩
    have hℓ_nn : 0 ≤ ℓ :=
      hr.1.le.trans (abs_radialLen_sub_le ⟨hr.1, hr.2.le⟩ hdist_mem hdist_mem).2.1
    have hset : {t : ℝ | 0 ≤ t ∧ t • (ω : E₂) ∈ K₀} = Set.Icc 0 ℓ := by
      ext t; simp only [Set.mem_ofPred, Set.mem_Icc, K₀, Set.mem_iInter]
      refine and_congr_right fun ht0 ↦ ⟨fun hall ↦ ?_, fun hle u hu ↦ ?_⟩
      · obtain ⟨u₀, hu₀, hdu₀⟩ := Metric.exists_mem_sphereSetDist_eq hUne ω
        have h1 := (hmem_u u₀ t ht0).mp (hall u₀ hu₀)
        rwa [hdu₀] at h1
      · exact (hmem_u u t ht0).mpr (hle.trans (monoOn_radialLen_Icc_pi ⟨hr.1, hr.2.le⟩
          ⟨hdist_mem.1, by linarith [hdist_mem.2, Real.pi_pos]⟩
          ⟨Metric.sphericalDist_nonneg ω u, Metric.sphericalDist_le_pi ω u⟩
          (Metric.sphereSetDist_le hu ω)))
    rw [Convex.radialFun_def, hset, csSup_Icc hℓ_nn]
  refine ⟨hhemi, hrad, ?_⟩
  have hadm : SpaceForm.AdmissibleRadius 0 1 r :=
    (SpaceForm.admissibleRadius_iff 0 1 r).mpr ⟨hr.1, fun _ ↦ by
      simpa [SpaceForm.lambdaBallRadius_def] using hr.2⟩
  have hstrict := SpaceForm.radialLen_strictMono_theta zero_lt_one hadm
    (by simp [SpaceForm.radialB_def])
  have hΘ_dist : ∀ ω : S₁, Θ ω = Metric.sphereSetDist U ω := fun ω ↦ by
    have hdist_mem : Metric.sphereSetDist U ω ∈ Set.Icc 0 (Real.pi / 2) :=
      ⟨Metric.sphereSetDist_nonneg U ω,
        Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hhemi ω⟩
    exact hstrict.injOn (hΘ_mem ω) hdist_mem ((hinr ▸ hΘ_eq ω).symm.trans (hrad ω))
  have had_eq : ∀ θ : ℝ, SpaceForm.areaDensity 2 0 1 r θ = r * touchingKernel r θ := fun θ ↦ by
    simp only [SpaceForm.areaDensity_def, SpaceForm.radialLen_def, SpaceForm.cosPhi_def,
      SpaceForm.radialA_def, TauCeti.curvatureSine_zero_left,
      TauCeti.curvatureCosine_zero_left, lt_self_iff_false, ↓reduceIte, show 2 - 1 = 1 from rfl,
      pow_one, touchingKernel_def, one_mul]
    field_simp [hr.1.ne', (Real.sqrt_pos.mpr (rad_touchingKernel_pos hr θ)).ne']
  simpa only [show 2 - 1 = 1 from rfl, hinr, hΘ_dist, had_eq] using harea_le

private lemma card_image_angleOf_ge_two {U : Finset S₁} (hUne : U.Nonempty)
    (hhemi : ∀ v : S₁, ¬ (U : Set S₁) ⊆ Metric.openHemisphere (v : E₂)) :
    2 ≤ (U.image angleOf).card := by
  have hpos : 0 < (U.image angleOf).card := Finset.card_pos.mpr (hUne.image angleOf)
  by_contra hlt
  have h1 : U.card = 1 := by
    rw [← Finset.card_image_of_injective U angleOf_injective]; omega
  obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp h1
  refine hhemi u₀ fun u hu ↦ ?_
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hu; subst hu
  rw [Metric.mem_openHemisphere, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num

private lemma cyclic_angles_from_base {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {U : Finset S₁}
    (hUne : U.Nonempty) (hhemi : ∀ v : S₁, ¬ (U : Set S₁) ⊆ Metric.openHemisphere (v : E₂))
    {M : ℕ} (hM : (U.image angleOf).card = M) (m₀ : Fin M) :
    let θ_raw := (U.image angleOf).orderEmbOfFin hM
    ∃ (τ : Fin (M + 1) → ℝ) (ψ : Fin (2 * M + 1) → ℝ),
      let φ : Fin (2 * M) → ℝ := fun i ↦ ψ i.succ - ψ i.castSucc
      τ 0 = θ_raw m₀ ∧
      τ (Fin.last M) = τ 0 + 2 * Real.pi ∧
      (∀ j : Fin M, τ j.castSucc =
        if h : m₀.1 + j.1 < M then θ_raw ⟨m₀.1 + j.1, h⟩
        else θ_raw ⟨m₀.1 + j.1 - M, by have := m₀.2; have := j.2; omega⟩ + 2 * Real.pi) ∧
      StrictMono τ ∧
      (∀ j : Fin (M + 1), planarUnitVec (τ j) ∈ U) ∧
      (∀ u ∈ U, ∃ j : Fin M, planarUnitVec (τ j.castSucc) = u) ∧
      (∀ k : Fin M, τ k.succ - τ k.castSucc ∈ Set.Ioc 0 Real.pi) ∧
      Monotone ψ ∧
      ψ 0 = τ 0 ∧
      ψ (Fin.last (2 * M)) = ψ 0 + 2 * Real.pi ∧
      (∀ k : Fin M, ψ ⟨2 * k.1, by omega⟩ = τ k.castSucc ∧
        ψ ⟨2 * k.1 + 1, by omega⟩ = (τ k.castSucc + τ k.succ) / 2 ∧
        ψ ⟨2 * k.1 + 2, by omega⟩ = τ k.succ) ∧
      (∀ k : Fin M, φ ⟨2 * k.1, by omega⟩ = (τ k.succ - τ k.castSucc) / 2 ∧
        φ ⟨2 * k.1 + 1, by omega⟩ = (τ k.succ - τ k.castSucc) / 2) ∧
      (∀ i : Fin (2 * M), φ i ∈ Set.Ioc 0 (Real.pi / 2)) ∧
      ∑ i : Fin (2 * M), φ i = 2 * Real.pi ∧
      ∫ ω : S₁, r * touchingKernel r (Metric.sphereSetDist U ω)
          ∂(volume : Measure E₂).toSphere =
        ∑ i : Fin (2 * M), r * φ i * touchingArcRatio r (φ i) := by
  have hM2 : 2 ≤ M := hM ▸ card_image_angleOf_ge_two hUne hhemi
  have hM_pos : 0 < M := by omega
  let θ_raw := (U.image angleOf).orderEmbOfFin hM
  have hθ_mem : ∀ m : Fin M, θ_raw m ∈ Set.Ico 0 (2 * Real.pi) ∧ planarUnitVec (θ_raw m) ∈ U :=
    fun m ↦ by
      obtain ⟨u, hu, h_eq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hM m)
      exact ⟨h_eq ▸ angleOf_mem_Ico u, h_eq ▸ (planarUnitVec_angleOf u).symm ▸ hu⟩
  let τ : Fin (M + 1) → ℝ := fun j ↦
    if hj : j.1 < M then
      if h : m₀.1 + j.1 < M then θ_raw ⟨m₀.1 + j.1, h⟩
      else θ_raw ⟨m₀.1 + j.1 - M, by have := m₀.2; omega⟩ + 2 * Real.pi
    else θ_raw m₀ + 2 * Real.pi
  have hτ_cast : ∀ j : Fin M, τ j.castSucc =
      if h : m₀.1 + j.1 < M then θ_raw ⟨m₀.1 + j.1, h⟩
      else θ_raw ⟨m₀.1 + j.1 - M, by have := m₀.2; have := j.2; omega⟩ + 2 * Real.pi :=
    fun j ↦ by simp [τ, j.2]
  have hτ0 : τ 0 = θ_raw m₀ := by
    have h0 := hτ_cast ⟨0, hM_pos⟩
    simp only [Fin.castSucc_mk, add_zero, m₀.2, ↓reduceDIte, Fin.eta] at h0
    exact h0
  have hτ_last : τ (Fin.last M) = τ 0 + 2 * Real.pi := by simp [τ, hτ0]
  have hτ_strict : StrictMono τ := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    rw [hτ_cast k]
    by_cases hk1 : k.1 + 1 < M
    · have hsucc : τ k.succ = τ (⟨k.1 + 1, hk1⟩ : Fin M).castSucc := rfl
      rw [hsucc, hτ_cast ⟨k.1 + 1, hk1⟩]
      split_ifs with h1 h2 h2
      · exact θ_raw.strictMono (by simp [Fin.lt_def])
      · linarith [(hθ_mem ⟨m₀.1 + k.1, h1⟩).1.2,
          (hθ_mem ⟨m₀.1 + (k.1 + 1) - M, by have := m₀.2; omega⟩).1.1]
      · exfalso; dsimp only at h2; omega
      · linarith [θ_raw.strictMono (show (⟨m₀.1 + k.1 - M, by have := m₀.2; have := k.2; omega⟩ :
            Fin M) < ⟨m₀.1 + (k.1 + 1) - M, by have := m₀.2; omega⟩ by
          simp [Fin.lt_def]; omega)]
    · have hsucc : τ k.succ = τ (Fin.last M) := by congr 1; ext; simp; omega
      rw [hsucc, hτ_last, hτ0]
      split_ifs with h1
      · linarith [(hθ_mem ⟨m₀.1 + k.1, h1⟩).1.2, (hθ_mem m₀).1.1]
      · linarith [θ_raw.strictMono (show (⟨m₀.1 + k.1 - M, by have := m₀.2; have := k.2; omega⟩ :
            Fin M) < m₀ by simp [Fin.lt_def]; omega)]
  have hτ_in_U : ∀ j : Fin (M + 1), planarUnitVec (τ j) ∈ U := fun j ↦ by
    dsimp only [τ]; split_ifs with h1 h2
    · exact (hθ_mem _).2
    · rw [planarUnitVec_add_two_pi]; exact (hθ_mem _).2
    · rw [planarUnitVec_add_two_pi]; exact (hθ_mem m₀).2
  have hU_in_τ : ∀ u ∈ U, ∃ j : Fin M, planarUnitVec (τ j.castSucc) = u := fun u hu ↦ by
    have hmem : angleOf u ∈ Set.range θ_raw := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu)
    obtain ⟨m, hm⟩ := hmem
    let idx : Fin M := ⟨if m₀.1 ≤ m.1 then m.1 - m₀.1 else m.1 + M - m₀.1, by
      have := m₀.2; have := m.2; split_ifs <;> omega⟩
    refine ⟨idx, ?_⟩
    rw [hτ_cast idx]
    by_cases hle : m₀.1 ≤ m.1
    · split_ifs with hlt
      · have hfin : (⟨m₀.1 + idx.1, hlt⟩ : Fin M) = m := by
          ext; dsimp only [idx]; simp only [hle, ↓reduceIte]; omega
        rw [hfin, hm, planarUnitVec_angleOf]
      · exfalso; dsimp only [idx] at hlt; simp only [hle, ↓reduceIte] at hlt; omega
    · split_ifs with hlt
      · exfalso; dsimp only [idx] at hlt; simp only [hle, ↓reduceIte] at hlt; omega
      · have hfin : (⟨m₀.1 + idx.1 - M, by have := m₀.2; have := idx.2; omega⟩ : Fin M) = m := by
          ext; dsimp only [idx]; simp only [hle, ↓reduceIte]; have := m.2; omega
        rw [hfin, planarUnitVec_add_two_pi, hm, planarUnitVec_angleOf]
  have hex_outside : ∀ k : Fin M, ∀ u ∈ U,
      ∃ β' ∈ Set.Icc (τ k.succ) (τ k.castSucc + 2 * Real.pi), planarUnitVec β' = u :=
    fun k u hu ↦ by
      obtain ⟨j, hj⟩ := hU_in_τ u hu
      rcases le_or_gt j.1 k.1 with hjk | hjk
      · refine ⟨τ j.castSucc + 2 * Real.pi, ⟨?_, ?_⟩,
          (planarUnitVec_add_two_pi _).trans hj⟩
        · calc τ k.succ ≤ τ (Fin.last M) := hτ_strict.monotone (Fin.le_last _)
            _ = τ 0 + 2 * Real.pi := hτ_last
            _ ≤ τ j.castSucc + 2 * Real.pi :=
              add_le_add_left (hτ_strict.monotone (Fin.zero_le _)) _
        · exact add_le_add_left (hτ_strict.monotone (Fin.le_def.mpr hjk)) _
      · refine ⟨τ j.castSucc, ⟨hτ_strict.monotone (Fin.le_def.mpr (by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega)), ?_⟩, hj⟩
        calc τ j.castSucc ≤ τ (Fin.last M) := hτ_strict.monotone (Fin.le_last _)
          _ = τ 0 + 2 * Real.pi := hτ_last
          _ ≤ τ k.castSucc + 2 * Real.pi :=
            add_le_add_left (hτ_strict.monotone (Fin.zero_le _)) _
  have hτ_Ioc : ∀ k : Fin M, τ k.succ - τ k.castSucc ∈ Set.Ioc 0 Real.pi := fun k ↦ by
    refine ⟨sub_pos.mpr (hτ_strict (Fin.castSucc_lt_succ)), ?_⟩
    by_contra hgt; push Not at hgt
    let γ := (τ k.castSucc + τ k.succ) / 2 + Real.pi
    refine hhemi (planarUnitVec γ) fun u hu ↦ ?_
    obtain ⟨β', hβ', rfl⟩ := hex_outside k u (Finset.mem_coe.mp hu)
    rw [Metric.mem_openHemisphere, inner_planarUnitVec]
    exact Real.cos_pos_of_mem_Ioo ⟨by dsimp only [γ]; linarith [hβ'.1],
      by dsimp only [γ]; linarith [hβ'.2]⟩
  have hdist_on_gap : ∀ k : Fin M, ∀ α ∈ Set.Icc (τ k.castSucc) (τ k.succ),
      Metric.sphereSetDist U (planarUnitVec α) = min (α - τ k.castSucc) (τ k.succ - α) :=
    fun k α hα ↦ by
      have hgap_pi := (hτ_Ioc k).2
      have hle_l : Metric.sphereSetDist U (planarUnitVec α) ≤ α - τ k.castSucc :=
        (Metric.sphereSetDist_le (hτ_in_U k.castSucc) _).trans_eq <|
          (sphericalDist_planarUnitVec
            (by rw [abs_of_nonneg (by linarith [hα.1])]; linarith [hα.2, hgap_pi])).trans
            (abs_of_nonneg (by linarith [hα.1]))
      have hle_r : Metric.sphereSetDist U (planarUnitVec α) ≤ τ k.succ - α :=
        (Metric.sphereSetDist_le (hτ_in_U k.succ) _).trans_eq <|
          (sphericalDist_planarUnitVec
            (by rw [abs_of_nonpos (by linarith [hα.2])]; linarith [hα.1, hgap_pi])).trans
            (by rw [abs_of_nonpos (by linarith [hα.2])]; ring)
      refine le_antisymm (le_min hle_l hle_r) ?_
      obtain ⟨u, hu, hdu⟩ := Metric.exists_mem_sphereSetDist_eq hUne (planarUnitVec α)
      obtain ⟨β', hβ', rfl⟩ := hex_outside k _ hu
      rw [← hdu]
      rcases le_or_gt (β' - α) Real.pi with hpi | hpi
      · have habs : |α - β'| = β' - α := by
          rw [abs_of_nonpos (by linarith [hα.2, hβ'.1])]; ring
        rw [sphericalDist_planarUnitVec (habs ▸ hpi), habs]
        exact (min_le_right _ _).trans (by linarith [hβ'.1])
      · have hper : planarUnitVec β' = planarUnitVec (β' - 2 * Real.pi) := by
          conv_lhs => rw [show β' = (β' - 2 * Real.pi) + 2 * Real.pi by ring,
            planarUnitVec_add_two_pi]
        have habs : |α - (β' - 2 * Real.pi)| = α + 2 * Real.pi - β' := by
          rw [show α - (β' - 2 * Real.pi) = α + 2 * Real.pi - β' by ring,
            abs_of_nonneg (by linarith [hα.1, hβ'.2])]
        rw [hper, sphericalDist_planarUnitVec (habs ▸ by linarith), habs]
        exact (min_le_left _ _).trans (by linarith [hβ'.2])
  let ψ : Fin (2 * M + 1) → ℝ := fun i ↦
    if hi : i.1 % 2 = 0 then τ ⟨i.1 / 2, by omega⟩
    else (τ ⟨i.1 / 2, by omega⟩ + τ ⟨i.1 / 2 + 1, by omega⟩) / 2
  let φ : Fin (2 * M) → ℝ := fun i ↦ ψ i.succ - ψ i.castSucc
  have hψ_vals : ∀ k : Fin M, ψ ⟨2 * k.1, by omega⟩ = τ k.castSucc ∧
      ψ ⟨2 * k.1 + 1, by omega⟩ = (τ k.castSucc + τ k.succ) / 2 ∧
      ψ ⟨2 * k.1 + 2, by omega⟩ = τ k.succ := fun k ↦ by
    refine ⟨?_, ?_, ?_⟩
    · simp only [ψ, Nat.mul_mod_right, ↓reduceDIte, Nat.mul_div_cancel_left _ two_pos]; rfl
    · have hmod : ¬ (2 * k.1 + 1) % 2 = 0 := by omega
      have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
      simp only [ψ, hmod, ↓reduceDIte, hdiv]; rfl
    · have hmod : (2 * k.1 + 2) % 2 = 0 := by omega
      have hdiv : (2 * k.1 + 2) / 2 = k.1 + 1 := by omega
      simp only [ψ, hmod, ↓reduceDIte, hdiv]; rfl
  have hφ_vals : ∀ k : Fin M, φ ⟨2 * k.1, by omega⟩ = (τ k.succ - τ k.castSucc) / 2 ∧
      φ ⟨2 * k.1 + 1, by omega⟩ = (τ k.succ - τ k.castSucc) / 2 := fun k ↦ by
    obtain ⟨h0, h1, h2⟩ := hψ_vals k
    refine ⟨?_, ?_⟩
    · change ψ ⟨2 * k.1 + 1, _⟩ - ψ ⟨2 * k.1, _⟩ = _; rw [h0, h1]; ring
    · change ψ ⟨2 * k.1 + 2, _⟩ - ψ ⟨2 * k.1 + 1, _⟩ = _; rw [h1, h2]; ring
  have hφ_Ioc : ∀ i : Fin (2 * M), φ i ∈ Set.Ioc 0 (Real.pi / 2) := fun i ↦ by
    let k : Fin M := ⟨i.1 / 2, by omega⟩
    obtain ⟨he, ho⟩ := hφ_vals k
    have hk_ioc := hτ_Ioc k
    rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · have hi_eq : i = ⟨2 * k.1, by omega⟩ := by ext; dsimp only [k]; omega
      rw [hi_eq, he]; exact ⟨by linarith [hk_ioc.1], by linarith [hk_ioc.2]⟩
    · have hi_eq : i = ⟨2 * k.1 + 1, by omega⟩ := by ext; dsimp only [k]; omega
      rw [hi_eq, ho]; exact ⟨by linarith [hk_ioc.1], by linarith [hk_ioc.2]⟩
  have hψ_mono : Monotone ψ := Fin.monotone_iff_le_succ.mpr fun i ↦ by linarith [(hφ_Ioc i).1]
  have hψ0 : ψ 0 = τ 0 := by simp [ψ]
  have hψ_last : ψ (Fin.last (2 * M)) = ψ 0 + 2 * Real.pi := by
    rw [hψ0]
    simp only [ψ, Fin.val_last, Nat.mul_mod_right, ↓reduceDIte,
      Nat.mul_div_cancel_left _ two_pos, ← hτ_last]; rfl
  let ψ_nat : ℕ → ℝ := fun i ↦ if hi : i < 2 * M + 1 then ψ ⟨i, hi⟩ else 0
  have hφ_sum : ∑ i : Fin (2 * M), φ i = 2 * Real.pi := by
    have heq : ∀ i : Fin (2 * M), φ i = ψ_nat (i.1 + 1) - ψ_nat i.1 := fun i ↦ by
      have hi0 : i.1 < 2 * M + 1 := by omega
      have hi1 : i.1 + 1 < 2 * M + 1 := by omega
      simp only [φ, ψ_nat, hi0, hi1, ↓reduceDIte]; rfl
    simp_rw [heq, Fin.sum_univ_eq_sum_range (fun i ↦ ψ_nat (i + 1) - ψ_nat i), Finset.sum_range_sub]
    simp only [ψ_nat, lt_add_iff_pos_right, zero_lt_one, ↓reduceDIte, Nat.zero_lt_succ]
    change ψ (Fin.last (2 * M)) - ψ 0 = 2 * Real.pi
    rw [hψ_last]; ring
  have hint_eq : ∫ ω : S₁, r * touchingKernel r (Metric.sphereSetDist U ω)
        ∂(volume : Measure E₂).toSphere =
      ∑ i : Fin (2 * M), r * φ i * touchingArcRatio r (φ i) := by
    let gS : S₁ → ℝ := fun ω ↦ r * touchingKernel r (Metric.sphereSetDist U ω)
    have hgS_cont : Continuous gS :=
      continuous_const.mul ((continuous_touchingKernel hr).comp (Metric.continuous_sphereSetDist U))
    rw [integral_toSphere_planarUnitVec (α₀ := τ 0) hgS_cont
      ⟨hτ0 ▸ (hθ_mem m₀).1.1, hτ0 ▸ (hθ_mem m₀).1.2.le⟩, ← hτ_last]
    have hg_int : ∀ a b : ℝ, IntervalIntegrable (fun α ↦ gS (planarUnitVec α)) volume a b :=
      fun a b ↦ (hgS_cont.comp continuous_planarUnitVec).intervalIntegrable a b
    let τ_nat : ℕ → ℝ := fun k ↦ if hk : k < M + 1 then τ ⟨k, hk⟩ else 0
    have htel_int : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, ∫ α in τ_nat k..τ_nat (k + 1), gS (planarUnitVec α)) =
          ∫ α in τ_nat 0..τ_nat n, gS (planarUnitVec α) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals (hg_int _ _) (hg_int _ _)
    have hsum_τ : (∑ k : Fin M, ∫ α in τ k.castSucc..τ k.succ, gS (planarUnitVec α)) =
        ∫ α in τ 0..τ (Fin.last M), gS (planarUnitVec α) := by
      have hcongr : ∀ k : Fin M, (∫ α in τ k.castSucc..τ k.succ, gS (planarUnitVec α)) =
          ∫ α in τ_nat k.1..τ_nat (k.1 + 1), gS (planarUnitVec α) := fun k ↦ by
        have hk1 : k.1 < M + 1 := by omega
        have hk2 : k.1 + 1 < M + 1 := by omega
        simp only [τ_nat, hk1, hk2, ↓reduceDIte]; rfl
      simp_rw [hcongr]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ α in τ_nat k..τ_nat (k + 1), gS (planarUnitVec α)),
        htel_int M]
      simp [τ_nat]; rfl
    rw [← hsum_τ]
    have hk_int : ∀ k : Fin M, (∫ α in τ k.castSucc..τ k.succ, gS (planarUnitVec α)) =
        r * φ ⟨2 * k.1, by omega⟩ * touchingArcRatio r (φ ⟨2 * k.1, by omega⟩) +
          r * φ ⟨2 * k.1 + 1, by omega⟩ * touchingArcRatio r (φ ⟨2 * k.1 + 1, by omega⟩) :=
      fun k ↦ by
        set a := τ k.castSucc; set b := τ k.succ; set μ := (a + b) / 2
        have hab : a ≤ b := (sub_pos.mp (hτ_Ioc k).1).le
        rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int a μ) (hg_int μ b)]
        have h1 : (∫ α in a..μ, gS (planarUnitVec α)) =
            ∫ α in a..μ, r * touchingKernel r (α - a) :=
          intervalIntegral.integral_congr (by
            rw [Set.uIcc_of_le (by dsimp only [μ]; linarith)]
            intro α hα; dsimp only [gS]
            rw [hdist_on_gap k α ⟨hα.1, by dsimp only [μ] at hα; linarith [hα.2]⟩,
              min_eq_left (by dsimp only [μ] at hα; linarith [hα.2])])
        have h2 : (∫ α in μ..b, gS (planarUnitVec α)) =
            ∫ α in μ..b, r * touchingKernel r (b - α) :=
          intervalIntegral.integral_congr (by
            rw [Set.uIcc_of_le (by dsimp only [μ]; linarith)]
            intro α hα; dsimp only [gS]
            rw [hdist_on_gap k α ⟨by dsimp only [μ] at hα; linarith [hα.1], hα.2⟩,
              min_eq_right (by dsimp only [μ] at hα; linarith [hα.1])])
        rw [h1, h2, intervalIntegral.integral_comp_sub_right (fun u ↦ r * touchingKernel r u) a,
          intervalIntegral.integral_comp_sub_left (fun u ↦ r * touchingKernel r u) b,
          sub_self, sub_self, show μ - a = (b - a) / 2 by dsimp only [μ]; ring,
          show b - μ = (b - a) / 2 by dsimp only [μ]; ring, integral_mul_touchingKernel hr,
          (hφ_vals k).1, (hφ_vals k).2]
    let F_nat : ℕ → ℝ := fun i ↦
      if hi : i < 2 * M then r * φ ⟨i, hi⟩ * touchingArcRatio r (φ ⟨i, hi⟩) else 0
    have hpair_nat : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, (F_nat (2 * k) + F_nat (2 * k + 1))) =
          ∑ i ∈ Finset.range (2 * n), F_nat i := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have hF_pair : ∀ k : Fin M,
        r * φ ⟨2 * k.1, by omega⟩ * touchingArcRatio r (φ ⟨2 * k.1, by omega⟩) +
          r * φ ⟨2 * k.1 + 1, by omega⟩ * touchingArcRatio r (φ ⟨2 * k.1 + 1, by omega⟩) =
        F_nat (2 * k.1) + F_nat (2 * k.1 + 1) := fun k ↦ by
      simp [F_nat, show 2 * k.1 < 2 * M by omega, show 2 * k.1 + 1 < 2 * M by omega]
    have hF_single : ∀ i : Fin (2 * M),
        r * φ i * touchingArcRatio r (φ i) = F_nat i.1 := fun i ↦ by
      simp [F_nat, i.2]
    simp_rw [hk_int, hF_pair, hF_single]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ F_nat (2 * k) + F_nat (2 * k + 1)),
      Fin.sum_univ_eq_sum_range F_nat, hpair_nat M]
  exact ⟨τ, ψ, hτ0, hτ_last, hτ_cast, hτ_strict, hτ_in_U, hU_in_τ, hτ_Ioc, hψ_mono, hψ0,
    hψ_last, hψ_vals, hφ_vals, hφ_Ioc, hφ_sum, hint_eq⟩

/-- Explicit threshold $\varepsilon'_0 = (\pi - 2)^2 / (10000 \pi^4) \in (0, 1)$ for conditional
touching-polygon stability. -/
def touchingEpsThreshold : ℝ :=
  (Real.pi - 2) ^ 2 / (10000 * Real.pi ^ 4)

/-- Definitional expansion of `touchingEpsThreshold`. -/
theorem touchingEpsThreshold_def :
    touchingEpsThreshold = (Real.pi - 2) ^ 2 / (10000 * Real.pi ^ 4) := by rfl

/-- Inclusion `touchingEpsThreshold ∈ (0, 1)`. -/
theorem touchingEpsThreshold_mem_Ioo : touchingEpsThreshold ∈ Set.Ioo 0 1 := by
  rw [touchingEpsThreshold_def]
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  refine ⟨div_pos (sq_pos_of_pos (by linarith)) (by positivity),
    (div_lt_one (by positivity)).mpr ?_⟩
  nlinarith [sq_nonneg (Real.pi ^ 2)]

/-- Explicit Hausdorff stability constant $C_{\mathrm{touch}} = 72 \pi^2 / (\pi - 2)$ for touching
planar $1$-convex polygons and curvilinear sector pairs. -/
def touchingHausdorffConst : ℝ :=
  72 * Real.pi ^ 2 / (Real.pi - 2)

/-- Definitional expansion of `touchingHausdorffConst`. -/
theorem touchingHausdorffConst_def :
    touchingHausdorffConst = 72 * Real.pi ^ 2 / (Real.pi - 2) := by rfl

/-- Lower bound $1 \le C_{\mathrm{touch}}$. -/
theorem one_le_touchingHausdorffConst : 1 ≤ touchingHausdorffConst := by
  rw [touchingHausdorffConst_def, le_div_iff₀ (by linarith [Real.pi_gt_three])]
  nlinarith [Real.pi_gt_three, Real.pi_lt_four]

private lemma curvilinear_sector_hausdorff_assembly {ε' : ℝ} (hε'0 : 0 < ε')
    (o : E₂) (K L : Set E₂) {M : ℕ} (hM_pos : 0 < M) (hM2 : 2 ≤ M)
    (τ : Fin (M + 1) → ℝ) (ψ : Fin (2 * M + 1) → ℝ) (k₂ : Fin M) (hψ0 : ψ 0 = τ 0)
    (hψ_vals : ∀ k : Fin M, ψ ⟨2 * k.1, by omega⟩ = τ k.castSucc ∧
      ψ ⟨2 * k.1 + 1, by omega⟩ = (τ k.castSucc + τ k.succ) / 2 ∧
      ψ ⟨2 * k.1 + 2, by omega⟩ = τ k.succ)
    (hτ_Ioc : ∀ k : Fin M, τ k.succ - τ k.castSucc ∈ Set.Ioc 0 Real.pi)
    (hL_body : Convex.IsLambdaConvexBody 1 L)
    (hτ1_err : |τ ⟨1, by omega⟩ - (τ 0 + Real.pi)| ≤
      4 * (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε')
    (hτk₂_l_err : |τ k₂.castSucc - (τ 0 + Real.pi)| ≤
      4 * (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε')
    (hτk₂_r_err : |τ k₂.succ - (τ 0 + 2 * Real.pi)| ≤
      4 * (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε')
    (hsector_bound : ∀ (α₁ β₁ α₂ β₂ : ℝ), α₁ ≤ β₁ → α₂ ≤ β₂ →
      |α₁ - α₂| ≤ 4 * (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε' →
      |β₁ - β₂| ≤ 4 * (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε' →
      Metric.hausdorffDist (planarSector L o α₁ β₁) (planarSector K o α₂ β₂) ≤
        touchingHausdorffConst * Real.sqrt ε') :
    let Ω : Fin (2 * M) → Set E₂ := fun i ↦ planarSector K o (ψ i.castSucc) (ψ i.succ)
    let Ωtilde : Fin 4 → Set E₂ := fun j ↦
      planarSector L o (ψ 0 + (j.1 : ℝ) * (Real.pi / 2))
        (ψ 0 + ((j.1 : ℝ) + 1) * (Real.pi / 2))
    (⋃ j : Fin 4, Ωtilde j) = L ∧ (∀ j : Fin 4, IsCompact (Ωtilde j) ∧ Convex ℝ (Ωtilde j)) ∧
      Metric.hausdorffDist (Ωtilde 0 ∪ Ωtilde 1)
        (Ω ⟨0, by omega⟩ ∪ Ω ⟨1, by omega⟩) ≤ touchingHausdorffConst * Real.sqrt ε' ∧
      Metric.hausdorffDist (Ωtilde 2 ∪ Ωtilde 3)
        (Ω ⟨2 * k₂.1, by omega⟩ ∪ Ω ⟨2 * k₂.1 + 1, by omega⟩) ≤
        touchingHausdorffConst * Real.sqrt ε' ∧
      Metric.hausdorffDist K L ≤ touchingHausdorffConst * Real.sqrt ε' := by
  have h0_cast : (⟨0, hM_pos⟩ : Fin M).castSucc = (0 : Fin (M + 1)) := rfl
  have h0_succ : (⟨0, hM_pos⟩ : Fin M).succ = ⟨1, by omega⟩ := rfl
  have hτ01 : τ 0 < τ ⟨1, by omega⟩ := by
    have h := (hτ_Ioc ⟨0, hM_pos⟩).1
    rw [h0_succ, h0_cast] at h; linarith
  have hTnn : 0 ≤ 4 * (6 * Real.pi ^ 2 / (Real.pi - 2)) * Real.sqrt ε' := by
    have hpi : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
    positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let ψL : Fin 5 → ℝ := fun j ↦ ψ 0 + (j.1 : ℝ) * (Real.pi / 2)
    have hψL_mono : Monotone ψL := fun a b hab ↦ by
      dsimp only [ψL]
      have hab' : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast (Fin.le_def.mp hab)
      nlinarith [Real.pi_pos]
    have hψL_last : ψL (Fin.last 4) = ψL 0 + 2 * Real.pi := by
      dsimp only [ψL, Fin.val_last, Fin.val_zero]; push_cast; ring
    simpa only [ψL, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] using
      iUnion_planarSector_eq_self L o (by norm_num) hψL_mono hψL_last
  · intro j
    exact isCompact_and_convex_planarSector hL_body.1 hL_body.2.1 o
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  · have huL : planarSector L o (ψ 0 + (0 : ℝ) * (Real.pi / 2))
          (ψ 0 + ((0 : ℝ) + 1) * (Real.pi / 2)) ∪
        planarSector L o (ψ 0 + (1 : ℝ) * (Real.pi / 2))
          (ψ 0 + ((1 : ℝ) + 1) * (Real.pi / 2)) =
        planarSector L o (τ 0) (τ 0 + Real.pi) := by
      rw [hψ0, show τ 0 + (0 : ℝ) * (Real.pi / 2) = τ 0 by ring,
        show τ 0 + ((0 : ℝ) + 1) * (Real.pi / 2) = τ 0 + Real.pi / 2 by ring,
        show τ 0 + (1 : ℝ) * (Real.pi / 2) = τ 0 + Real.pi / 2 by ring,
        show τ 0 + ((1 : ℝ) + 1) * (Real.pi / 2) = τ 0 + Real.pi by ring]
      exact planarSector_union_adjacent L o (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have huK : planarSector K o (ψ (⟨0, by omega⟩ : Fin (2 * M)).castSucc)
          (ψ (⟨0, by omega⟩ : Fin (2 * M)).succ) ∪
        planarSector K o (ψ (⟨1, by omega⟩ : Fin (2 * M)).castSucc)
          (ψ (⟨1, by omega⟩ : Fin (2 * M)).succ) =
        planarSector K o (τ 0) (τ ⟨1, by omega⟩) := by
      obtain ⟨v0, v1, v2⟩ := hψ_vals ⟨0, hM_pos⟩
      simp only [Nat.mul_zero, zero_add, h0_succ, h0_cast] at v0 v1 v2
      change planarSector K o (ψ ⟨0, _⟩) (ψ ⟨1, _⟩) ∪ planarSector K o (ψ ⟨1, _⟩) (ψ ⟨2, _⟩) = _
      rw [v0, v1, v2]
      exact planarSector_union_adjacent K o (by linarith [hτ01]) (by linarith [hτ01])
    have hbd := hsector_bound (τ 0) (τ 0 + Real.pi) (τ 0) (τ ⟨1, by omega⟩)
      (by linarith [Real.pi_pos]) (by linarith [hτ01])
      (by rw [sub_self, abs_zero]; exact hTnn) (by rw [abs_sub_comm]; exact hτ1_err)
    simpa only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, huL, huK] using hbd
  · have huL : planarSector L o (ψ 0 + (2 : ℝ) * (Real.pi / 2))
          (ψ 0 + ((2 : ℝ) + 1) * (Real.pi / 2)) ∪
        planarSector L o (ψ 0 + (3 : ℝ) * (Real.pi / 2))
          (ψ 0 + ((3 : ℝ) + 1) * (Real.pi / 2)) =
        planarSector L o (τ 0 + Real.pi) (τ 0 + 2 * Real.pi) := by
      rw [hψ0, show τ 0 + (2 : ℝ) * (Real.pi / 2) = τ 0 + Real.pi by ring,
        show τ 0 + ((2 : ℝ) + 1) * (Real.pi / 2) = τ 0 + 3 * Real.pi / 2 by ring,
        show τ 0 + (3 : ℝ) * (Real.pi / 2) = τ 0 + 3 * Real.pi / 2 by ring,
        show τ 0 + ((3 : ℝ) + 1) * (Real.pi / 2) = τ 0 + 2 * Real.pi by ring]
      exact planarSector_union_adjacent L o (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have huK : planarSector K o (ψ (⟨2 * k₂.1, by omega⟩ : Fin (2 * M)).castSucc)
          (ψ (⟨2 * k₂.1, by omega⟩ : Fin (2 * M)).succ) ∪
        planarSector K o (ψ (⟨2 * k₂.1 + 1, by omega⟩ : Fin (2 * M)).castSucc)
          (ψ (⟨2 * k₂.1 + 1, by omega⟩ : Fin (2 * M)).succ) =
        planarSector K o (τ k₂.castSucc) (τ k₂.succ) := by
      obtain ⟨v0, v1, v2⟩ := hψ_vals k₂
      change planarSector K o (ψ ⟨2 * k₂.1, _⟩) (ψ ⟨2 * k₂.1 + 1, _⟩) ∪
        planarSector K o (ψ ⟨2 * k₂.1 + 1, _⟩) (ψ ⟨2 * k₂.1 + 2, _⟩) = _
      rw [v0, v1, v2]
      exact planarSector_union_adjacent K o (by linarith [(hτ_Ioc k₂).1])
        (by linarith [(hτ_Ioc k₂).1])
    have hbd := hsector_bound (τ 0 + Real.pi) (τ 0 + 2 * Real.pi) (τ k₂.castSucc) (τ k₂.succ)
      (by linarith [Real.pi_pos]) (sub_pos.mp (hτ_Ioc k₂).1).le
      (by rw [abs_sub_comm]; exact hτk₂_l_err) (by rw [abs_sub_comm]; exact hτk₂_r_err)
    simpa only [Fin.val_two, Nat.cast_ofNat, show ((3 : Fin 4).1 : ℝ) = 3 by norm_num,
      huL, huK] using hbd
  · rw [Metric.hausdorffDist_comm, ← full_planarSector_eq_self L o (τ 0),
      ← full_planarSector_eq_self K o (τ 0)]
    exact hsector_bound (τ 0) (τ 0 + 2 * Real.pi) (τ 0) (τ 0 + 2 * Real.pi)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by rw [sub_self, abs_zero]; exact hTnn) (by rw [sub_self, abs_zero]; exact hTnn)

/-- **Curvilinear Sector Rotation Proximity**: for any touching planar $1$-convex polygon $K$
with inradius $r \in (0, 1 - \sqrt{\varepsilon'}]$ and perimeter at least
$(1 - \varepsilon') \cdot 4 \arccos(1 - r)$ ($\varepsilon' \in (0, \varepsilon'_0]$), there exist a
decomposition of $K$ into $N \ge 4$ compact convex curvilinear triangles $\Omega_i$, a rotated
$1$-lens $L = \mathrm{euclideanLens}\,1\,o\,e_0\,r$ decomposed into four right-angled curvilinear
triangles $\tilde{\Omega}_j$, and an index $s$ ($2 \le s$, $s + 1 < N$) such that both pairs of big
curvilinear sectors and $K$ itself lie within Hausdorff distance
$C_{\mathrm{touch}} \sqrt{\varepsilon'}$ of the corresponding halves of $L$ and $L$,
respectively. -/
theorem curvilinear_sector_rotation_claim {r ε' : ℝ}
    (hε' : ε' ∈ Set.Ioc 0 touchingEpsThreshold)
    (hr : r ∈ Set.Ioc 0 (1 - Real.sqrt ε')) (o : E₂) (K : Set E₂)
    (hK : IsTouchingOneConvexPolygon o r K)
    (hperim : (1 - ε') * (4 * Real.arccos (1 - r)) ≤ (μHE[1] (frontier K)).toReal) :
    ∃ (N : ℕ) (hN4 : 4 ≤ N) (s : ℕ) (_ : 2 ≤ s) (hs_hi : s + 1 < N)
      (ψ : Fin (N + 1) → ℝ) (e₀ : S₁),
      let L := Convex.euclideanLens 1 o e₀ r
      let Ω : Fin N → Set E₂ := fun i ↦ planarSector K o (ψ i.castSucc) (ψ i.succ)
      let Ωtilde : Fin 4 → Set E₂ := fun j ↦
        planarSector L o (ψ 0 + (j.1 : ℝ) * (Real.pi / 2))
          (ψ 0 + ((j.1 : ℝ) + 1) * (Real.pi / 2))
      Convex.IsLambdaLens 1 L ∧ SpaceForm.inradius L = r ∧ Metric.closedBall o r ⊆ L ∧
        Monotone ψ ∧ ψ (Fin.last N) = ψ 0 + 2 * Real.pi ∧ planarUnitVec (ψ 0) = e₀ ∧
        (⋃ i : Fin N, Ω i) = K ∧ (∀ i : Fin N, IsCompact (Ω i) ∧ Convex ℝ (Ω i)) ∧
        (⋃ j : Fin 4, Ωtilde j) = L ∧ (∀ j : Fin 4, IsCompact (Ωtilde j) ∧ Convex ℝ (Ωtilde j)) ∧
        Metric.hausdorffDist (Ωtilde 0 ∪ Ωtilde 1)
          (Ω ⟨0, by omega⟩ ∪ Ω ⟨1, by omega⟩) ≤ touchingHausdorffConst * Real.sqrt ε' ∧
        Metric.hausdorffDist (Ωtilde 2 ∪ Ωtilde 3)
          (Ω ⟨s, by omega⟩ ∪ Ω ⟨s + 1, hs_hi⟩) ≤ touchingHausdorffConst * Real.sqrt ε' ∧
        Metric.hausdorffDist K L ≤ touchingHausdorffConst * Real.sqrt ε' := by
  have hrt_pos : 0 < Real.sqrt ε' := Real.sqrt_pos.mpr hε'.1
  have hr_oo : r ∈ Set.Ioo 0 1 := ⟨hr.1, by linarith [hr.2, hrt_pos]⟩
  obtain ⟨hpoly, hinr, hball, U, hUne, hK_eq⟩ := hK
  let Φ := IsometryEquiv.addLeft (-o)
  set K₀ : Set E₂ := ⋂ u ∈ U, Metric.closedBall (-(1 - r) • (u : E₂)) 1
  have hΦK : Φ '' K = K₀ := by
    ext x
    simp only [Φ, K₀, hK_eq, Set.mem_image, Set.mem_iInter, IsometryEquiv.addLeft_apply]
    refine ⟨fun ⟨y, hy, hxy⟩ u hu ↦ ?_, fun hx ↦ ⟨o + x, fun u hu ↦ ?_, by abel⟩⟩
    · rw [← hxy, Metric.mem_closedBall, dist_eq_norm]
      have hyu := Metric.mem_closedBall.mp (hy u hu)
      rw [dist_eq_norm] at hyu
      exact (show ‖-o + y - -(1 - r) • (u : E₂)‖ = ‖y - (o - (1 - r) • (u : E₂))‖ by
        congr 1; module).trans_le hyu
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hxu := Metric.mem_closedBall.mp (hx u hu)
      rw [dist_eq_norm] at hxu
      exact (show ‖o + x - (o - (1 - r) • (u : E₂))‖ = ‖x - -(1 - r) • (u : E₂)‖ by
        congr 1; module).trans_le hxu
  have hK₀_body : Convex.IsLambdaConvexBody 1 K₀ :=
    hΦK ▸ (Convex.isLambdaConvexBody_image_isometryEquiv Φ).mpr hpoly.isLambdaConvexBody
  have hinr₀ : SpaceForm.inradius K₀ = r :=
    (hΦK ▸ SpaceForm.inradius_image_isometryEquiv Φ K).trans hinr
  have hball₀ : Metric.closedBall (0 : E₂) r ⊆ K₀ := by
    rw [← hΦK]; intro x hx
    exact ⟨o + x, hball (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx), by simp [Φ]⟩
  have hperim₀ : (μHE[1] (frontier K₀)).toReal = (μHE[1] (frontier K)).toReal := by
    have hfr : frontier K₀ = Φ '' frontier K := by
      rw [← hΦK]; exact (Φ.toHomeomorph.image_frontier K).symm
    rw [hfr, Φ.isometry.euclideanHausdorffMeasure_image]
  obtain ⟨hhemi, hrad_K₀, harea_K₀⟩ :=
    touchingPolygon_zero_props hr_oo hUne hK₀_body hinr₀ hball₀
  have hdeficit_of : ∀ {N' : ℕ} {φ' : Fin N' → ℝ}, ∑ i, φ' i = 2 * Real.pi →
      ∫ ω : S₁, r * touchingKernel r (Metric.sphereSetDist U ω) ∂(volume : Measure E₂).toSphere =
        ∑ i, r * φ' i * touchingArcRatio r (φ' i) →
      ∑ i, φ' i * (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ' i)) ≤
        ε' * 4 * Real.arccos (1 - r) / r := fun {N'} {φ'} hsum' hint' ↦ by
    have hlow : (1 - ε') * (4 * Real.arccos (1 - r)) ≤ ∑ i, r * φ' i * touchingArcRatio r (φ' i) :=
      hperim.trans (hperim₀ ▸ hint' ▸ harea_K₀)
    have htop : ∑ i, r * φ' i * touchingArcRatio r (Real.pi / 2) = 4 * Real.arccos (1 - r) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum',
        touchingArcRatio_pi_div_two hr_oo.1.ne']
      field_simp [hr_oo.1.ne', Real.pi_ne_zero]; ring
    have hdiff : r * ∑ i, φ' i * (touchingArcRatio r (Real.pi / 2) - touchingArcRatio r (φ' i)) =
        ∑ i, r * φ' i * touchingArcRatio r (Real.pi / 2) -
          ∑ i, r * φ' i * touchingArcRatio r (φ' i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1 with i; ring
    rw [le_div_iff₀ hr_oo.1]; linarith
  set M := (U.image angleOf).card with hM_def
  have hM_eq : (U.image angleOf).card = M := hM_def.symm
  have hM2 : 2 ≤ M := card_image_angleOf_ge_two hUne hhemi
  have hM_pos : 0 < M := by omega
  obtain ⟨τ₀, ψ₀, hτ₀_0, hτ₀_last, hτ₀_cast, -, -, -, -, -, -, -, -, hφ₀_vals, hφ₀_Ioc,
    hφ₀_sum, hint₀⟩ := cyclic_angles_from_base hr_oo hUne hhemi hM_eq ⟨0, hM_pos⟩
  set φ₀ : Fin (2 * M) → ℝ := fun i ↦ ψ₀ i.succ - ψ₀ i.castSucc
  have hcard₀ := card_big_angles_eq_four hε' hr hφ₀_Ioc hφ₀_sum (hdeficit_of hφ₀_sum hint₀)
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [hcard₀]; norm_num)
  have hi₀_gt : Real.pi / 6 < φ₀ i₀ := (Finset.mem_filter.mp hi₀).2
  let m_big : Fin M := ⟨i₀.1 / 2, by omega⟩
  have hm_big_gap : Real.pi / 3 < τ₀ m_big.succ - τ₀ m_big.castSucc := by
    obtain ⟨he, ho⟩ := hφ₀_vals m_big
    rcases Nat.mod_two_eq_zero_or_one i₀.1 with hm | hm
    · have hi_eq : i₀ = ⟨2 * m_big.1, by omega⟩ := by ext; dsimp only [m_big]; omega
      rw [hi_eq, he] at hi₀_gt; linarith
    · have hi_eq : i₀ = ⟨2 * m_big.1 + 1, by omega⟩ := by ext; dsimp only [m_big]; omega
      rw [hi_eq, ho] at hi₀_gt; linarith
  obtain ⟨τ, ψ, hτ0, hτ_last, hτ_cast, hτ_strict, hτ_in_U, hU_in_τ, hτ_Ioc, hψ_mono, hψ0,
    hψ_last, hψ_vals, hφ_vals, hφ_Ioc, hφ_sum, hint⟩ :=
    cyclic_angles_from_base hr_oo hUne hhemi hM_eq m_big
  set φ : Fin (2 * M) → ℝ := fun i ↦ ψ i.succ - ψ i.castSucc
  have hdef := hdeficit_of hφ_sum hint
  have hB_card := card_big_angles_eq_four hε' hr hφ_Ioc hφ_sum hdef
  have hgap0_eq : τ (⟨0, hM_pos⟩ : Fin M).succ - τ (⟨0, hM_pos⟩ : Fin M).castSucc =
      τ₀ m_big.succ - τ₀ m_big.castSucc := by
    let θ_raw := (U.image angleOf).orderEmbOfFin hM_eq
    have hl0 : τ (⟨0, hM_pos⟩ : Fin M).castSucc = θ_raw m_big := hτ0
    have hr0 : τ₀ m_big.castSucc = θ_raw m_big := by
      have h := hτ₀_cast m_big
      simp only [zero_add, m_big.2, ↓reduceDIte, Fin.eta] at h; exact h
    have hl1 : τ (⟨0, hM_pos⟩ : Fin M).succ =
        if h : m_big.1 + 1 < M then θ_raw ⟨m_big.1 + 1, h⟩
        else θ_raw ⟨0, hM_pos⟩ + 2 * Real.pi := by
      have hs : (⟨0, hM_pos⟩ : Fin M).succ = (⟨1, by omega⟩ : Fin M).castSucc := rfl
      rw [hs, hτ_cast ⟨1, by omega⟩]
      split_ifs with hlt
      · rfl
      · congr 2; ext; simp
    have hr1 : τ₀ m_big.succ =
        if h : m_big.1 + 1 < M then θ_raw ⟨m_big.1 + 1, h⟩
        else θ_raw ⟨0, hM_pos⟩ + 2 * Real.pi := by
      split_ifs with hlt
      · have hs : m_big.succ = (⟨m_big.1 + 1, hlt⟩ : Fin M).castSucc := rfl
        rw [hs, hτ₀_cast ⟨m_big.1 + 1, hlt⟩]
        simp only [zero_add, hlt, ↓reduceDIte]; rfl
      · have hs : m_big.succ = Fin.last M := by ext; simp; have := m_big.2; omega
        rw [hs, hτ₀_last, hτ₀_0]
    rw [hl0, hr0, hl1, hr1]
  have hφ0_big : Real.pi / 6 < φ ⟨0, by omega⟩ := by
    have he := (hφ_vals ⟨0, hM_pos⟩).1
    simp only [Nat.mul_zero] at he
    linarith [hm_big_gap, hgap0_eq, he]
  set B := Finset.univ.filter (fun i : Fin (2 * M) ↦ Real.pi / 6 < φ i)
  set B_gap := Finset.univ.filter (fun k : Fin M ↦ Real.pi / 6 < φ ⟨2 * k.1, by omega⟩)
  let pairFn : Fin M → Finset (Fin (2 * M)) :=
    fun k ↦ {⟨2 * k.1, by omega⟩, ⟨2 * k.1 + 1, by omega⟩}
  have hB_eq : B = B_gap.biUnion pairFn := by
    ext i; simp only [B, B_gap, pairFn, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hi ↦ ⟨⟨i.1 / 2, by omega⟩, ?_, ?_⟩, ?_⟩
    · obtain ⟨he, ho⟩ := hφ_vals ⟨i.1 / 2, by omega⟩
      rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
      · convert hi using 2; ext; simp; omega
      · rw [he, ← ho]; convert hi using 2; ext; simp; omega
    · rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
      · left; ext; simp; omega
      · right; ext; simp; omega
    · rintro ⟨k, hk, rfl | rfl⟩
      · exact hk
      · rwa [(hφ_vals k).2, ← (hφ_vals k).1]
  have hB_gap_card : B_gap.card = 2 := by
    have hbi : (B_gap.biUnion pairFn).card = ∑ k ∈ B_gap, (pairFn k).card :=
      Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ by
        simp only [pairFn, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]
        intro a ha hb; omega
    have hp2 : ∀ k : Fin M, (pairFn k).card = 2 := fun k ↦
      Finset.card_pair (by simp [Fin.ext_iff])
    rw [← hB_eq, hB_card] at hbi
    simp_rw [hp2, Finset.sum_const, smul_eq_mul] at hbi
    omega
  have h0_in_Bgap : (⟨0, hM_pos⟩ : Fin M) ∈ B_gap := by
    simp only [B_gap, Finset.mem_filter, Finset.mem_univ, true_and, Nat.mul_zero]
    exact hφ0_big
  have herase_card : (B_gap.erase ⟨0, hM_pos⟩).card = 1 := by
    rw [Finset.card_erase_of_mem h0_in_Bgap, hB_gap_card]
  obtain ⟨k₂, hk₂_eq⟩ := Finset.card_eq_one.mp herase_card
  have hk₂_mem_erase : k₂ ∈ B_gap.erase ⟨0, hM_pos⟩ := hk₂_eq ▸ Finset.mem_singleton_self k₂
  obtain ⟨hk₂_ne, hk₂_in_Bgap⟩ := Finset.mem_erase.mp hk₂_mem_erase
  have hk₂_pos : 1 ≤ k₂.1 := Nat.pos_of_ne_zero fun h0 ↦ hk₂_ne (by ext; exact h0)
  set T : ℝ := 6 * Real.pi ^ 2 / (Real.pi - 2)
  have hT_pos : 0 < T := div_pos (by positivity) (by linarith [Real.pi_gt_three])
  have hbig_fn := (big_angle_ge hε'.1 hr hφ_Ioc hdef).2
  let idx1 : Fin (M + 1) := ⟨1, by omega⟩
  have h0_succ : (⟨0, hM_pos⟩ : Fin M).succ = idx1 := rfl
  have h0_cast : (⟨0, hM_pos⟩ : Fin M).castSucc = 0 := rfl
  have hgap0_lo : Real.pi - 2 * T * Real.sqrt ε' ≤ τ idx1 - τ 0 := by
    have hge := hbig_fn ⟨0, by omega⟩ hφ0_big.le
    have he := (hφ_vals ⟨0, hM_pos⟩).1
    simp only [Nat.mul_zero, h0_succ, h0_cast] at he
    dsimp only [T]; linarith
  have hgapk₂_lo : Real.pi - 2 * T * Real.sqrt ε' ≤ τ k₂.succ - τ k₂.castSucc := by
    have hk₂_gt : Real.pi / 6 < φ ⟨2 * k₂.1, by omega⟩ := (Finset.mem_filter.mp hk₂_in_Bgap).2
    have hge := hbig_fn ⟨2 * k₂.1, by omega⟩ hk₂_gt.le
    have he := (hφ_vals k₂).1
    dsimp only [T]; linarith
  have hgap0_hi : τ idx1 - τ 0 ≤ Real.pi := by
    simpa only [h0_succ, h0_cast] using (hτ_Ioc ⟨0, hM_pos⟩).2
  have hgapk₂_hi : τ k₂.succ - τ k₂.castSucc ≤ Real.pi := (hτ_Ioc k₂).2
  have hmid1_nn : 0 ≤ τ k₂.castSucc - τ idx1 :=
    sub_nonneg.mpr (hτ_strict.monotone (Fin.le_def.mpr hk₂_pos))
  have hmid2_nn : 0 ≤ τ (Fin.last M) - τ k₂.succ :=
    sub_nonneg.mpr (hτ_strict.monotone (Fin.le_last _))
  have hτ1_err : |τ idx1 - (τ 0 + Real.pi)| ≤ 4 * T * Real.sqrt ε' :=
    abs_le.mpr ⟨by linarith [mul_pos hT_pos hrt_pos], by linarith [mul_pos hT_pos hrt_pos]⟩
  have hτk₂_l_err : |τ k₂.castSucc - (τ 0 + Real.pi)| ≤ 4 * T * Real.sqrt ε' :=
    abs_le.mpr ⟨by linarith [mul_pos hT_pos hrt_pos], by linarith [hτ_last]⟩
  have hτk₂_r_err : |τ k₂.succ - (τ 0 + 2 * Real.pi)| ≤ 4 * T * Real.sqrt ε' :=
    abs_le.mpr ⟨by linarith [hτ_last], by linarith [hτ_last, mul_pos hT_pos hrt_pos]⟩
  let e₀ : S₁ := planarUnitVec (τ 0)
  have he₀_in_U : e₀ ∈ U := hτ_in_U 0
  have hnege₀ : -e₀ = planarUnitVec (τ 0 + Real.pi) := (planarUnitVec_add_pi (τ 0)).symm
  have huk₂_dist : Metric.sphericalDist (planarUnitVec (τ k₂.castSucc)) (-e₀) ≤
      4 * T * Real.sqrt ε' := by
    rw [hnege₀]
    exact (sphericalDist_planarUnitVec_le _ _).trans hτk₂_l_err
  have hU_close : ∀ u ∈ U, Metric.sphericalDist u e₀ ≤ 4 * T * Real.sqrt ε' ∨
      Metric.sphericalDist u (-e₀) ≤ 4 * T * Real.sqrt ε' := fun u hu ↦ by
    obtain ⟨j, rfl⟩ := hU_in_τ u hu
    by_cases hj0 : j.1 = 0
    · left
      have hj_eq : j.castSucc = 0 := by ext; exact hj0
      rw [hj_eq, show planarUnitVec (τ 0) = e₀ from rfl, Metric.sphericalDist_self]
      positivity
    · rcases le_or_gt j.1 k₂.1 with hle | hgt
      · right; rw [hnege₀]
        have hlo : τ idx1 ≤ τ j.castSucc :=
          hτ_strict.monotone (Fin.le_def.mpr (by simp only [idx1, Fin.val_castSucc]; omega))
        have hhi : τ j.castSucc ≤ τ k₂.castSucc := hτ_strict.monotone (Fin.le_def.mpr hle)
        refine (sphericalDist_planarUnitVec_le _ _).trans (abs_le.mpr ⟨?_, ?_⟩)
        · linarith [(abs_le.mp hτ1_err).1]
        · linarith [(abs_le.mp hτk₂_l_err).2]
      · left
        have he₀_2pi : e₀ = planarUnitVec (τ 0 + 2 * Real.pi) :=
          (planarUnitVec_add_two_pi (τ 0)).symm
        rw [he₀_2pi]
        have hlo : τ k₂.succ ≤ τ j.castSucc := hτ_strict.monotone (Fin.le_def.mpr (by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega))
        have hhi : τ j.castSucc ≤ τ (Fin.last M) := hτ_strict.monotone (Fin.le_last _)
        refine (sphericalDist_planarUnitVec_le _ _).trans (abs_le.mpr ⟨?_, ?_⟩)
        · linarith [(abs_le.mp hτk₂_r_err).1]
        · linarith [hτ_last, mul_pos hT_pos hrt_pos]
  have hdist_diff : ∀ ω : S₁,
      |Metric.sphereSetDist U ω - Metric.antipodalDist e₀ ω| ≤ 4 * T * Real.sqrt ε' := fun ω ↦ by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · rw [sub_le_iff_le_add', Metric.antipodalDist_eq_min, ← min_add_add_right]
      refine le_min ((Metric.sphereSetDist_le he₀_in_U ω).trans
        (by linarith [mul_pos hT_pos hrt_pos])) ?_
      exact (Metric.sphereSetDist_le (hτ_in_U k₂.castSucc) ω).trans
        ((Metric.sphericalDist_triangle ω (-e₀) _).trans
          (by linarith [Metric.sphericalDist_comm (planarUnitVec (τ k₂.castSucc)) (-e₀),
            huk₂_dist]))
    · obtain ⟨u, hu, hdu⟩ := Metric.exists_mem_sphereSetDist_eq hUne ω
      rw [sub_le_iff_le_add', ← hdu, Metric.antipodalDist_eq_min]
      rcases hU_close u hu with h1 | h2
      · exact (min_le_left _ _).trans ((Metric.sphericalDist_triangle ω u e₀).trans (by linarith))
      · exact (min_le_right _ _).trans
          ((Metric.sphericalDist_triangle ω u (-e₀)).trans (by linarith))
  let L₀ := Convex.euclideanLens 1 0 e₀ r
  let L := Convex.euclideanLens 1 o e₀ r
  have hL_lens : Convex.IsLambdaLens 1 L :=
    Convex.isLambdaLens_euclideanLens zero_lt_one hr_oo.1 (by linarith [hr_oo.2]) o e₀
  have hL₀_lens : Convex.IsLambdaLens 1 L₀ :=
    Convex.isLambdaLens_euclideanLens zero_lt_one hr_oo.1 (by linarith [hr_oo.2]) 0 e₀
  have hL_inr : SpaceForm.inradius L = r :=
    Convex.inradius_euclideanLens (by norm_num) zero_lt_one hr_oo.1 (by linarith [hr_oo.2]) o e₀
  have hL_ball : Metric.closedBall o r ⊆ L :=
    Convex.closedBall_subset_euclideanLens (by linarith [hr_oo.2]) o e₀
  have hL₀_ball : Metric.closedBall (0 : E₂) r ⊆ L₀ :=
    Convex.closedBall_subset_euclideanLens (by linarith [hr_oo.2]) 0 e₀
  have h0_K₀ : (0 : E₂) ∈ K₀ := hball₀ (Metric.mem_closedBall_self hr_oo.1.le)
  have h0_L₀ : (0 : E₂) ∈ L₀ := hL₀_ball (Metric.mem_closedBall_self hr_oo.1.le)
  have hK₀_comp : IsCompact K₀ := hK₀_body.1
  have hK₀_conv : Convex ℝ K₀ := hK₀_body.2.1
  have hL₀_body : Convex.IsLambdaConvexBody 1 L₀ := hL₀_lens.isLambdaPolytope.isLambdaConvexBody
  have hL₀_comp : IsCompact L₀ := hL₀_body.1
  have hL₀_conv : Convex ℝ L₀ := hL₀_body.2.1
  have hL_body : Convex.IsLambdaConvexBody 1 L := hL_lens.isLambdaPolytope.isLambdaConvexBody
  have hK_body : Convex.IsLambdaConvexBody 1 K := hpoly.isLambdaConvexBody
  have hΦL : Φ '' L = L₀ := by
    dsimp only [L, L₀]; rw [← euclideanLens_translate_one o e₀ r]
    ext x; simp [Φ]
  have hϑK_mem : ∀ θ : ℝ, Metric.sphereSetDist U (planarUnitVec θ) ∈ Set.Icc 0 (Real.pi / 2) ∧
      Convex.radialFun K₀ (planarUnitVec θ : E₂) =
        SpaceForm.radialLen 0 1 r (Metric.sphereSetDist U (planarUnitVec θ)) := fun θ ↦
    ⟨⟨Metric.sphereSetDist_nonneg U _,
      Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hhemi _⟩, hrad_K₀ _⟩
  have hϑL_mem : ∀ θ : ℝ, Metric.antipodalDist e₀ (planarUnitVec θ) ∈ Set.Icc 0 (Real.pi / 2) ∧
      Convex.radialFun L₀ (planarUnitVec θ : E₂) =
        SpaceForm.radialLen 0 1 r (Metric.antipodalDist e₀ (planarUnitVec θ)) := fun θ ↦
    ⟨⟨Metric.antipodalDist_nonneg e₀ _, Metric.antipodalDist_le_pi_div_two e₀ _⟩,
      Convex.radialFun_euclideanLens_zero zero_lt_one hr_oo.1 (by linarith [hr_oo.2]) e₀ _⟩
  have hsector_bound : ∀ (α₁ β₁ α₂ β₂ : ℝ), α₁ ≤ β₁ → α₂ ≤ β₂ →
      |α₁ - α₂| ≤ 4 * T * Real.sqrt ε' → |β₁ - β₂| ≤ 4 * T * Real.sqrt ε' →
      Metric.hausdorffDist (planarSector L o α₁ β₁) (planarSector K o α₂ β₂) ≤
        touchingHausdorffConst * Real.sqrt ε' :=
    fun α₁ β₁ α₂ β₂ hαβ₁ hαβ₂ hα_err hβ_err ↦ by
      rw [← planarSector_translate L o α₁ β₁, ← planarSector_translate K o α₂ β₂, hΦL, hΦK,
        Metric.hausdorffDist_image (IsometryEquiv.addLeft o).isometry]
      refine hausdorffDist_planarSector_zero_le hL₀_comp (hL₀_conv.starConvex h0_L₀) h0_L₀
        hK₀_comp (hK₀_conv.starConvex h0_K₀) h0_K₀ ⟨hr_oo.1, hr_oo.2.le⟩ hαβ₁ hαβ₂
        (mul_nonneg (zero_le_one.trans one_le_touchingHausdorffConst) hrt_pos.le)
        (fun θ _ ↦ hϑL_mem θ) (fun θ _ ↦ hϑK_mem θ) fun s' hs' ↦ ?_
      set θ₁ := (1 - s') * α₁ + s' * β₁
      set θ₂ := (1 - s') * α₂ + s' * β₂
      have hθ_diff : |θ₁ - θ₂| ≤ 4 * T * Real.sqrt ε' := by
        calc |θ₁ - θ₂| = |(1 - s') * (α₁ - α₂) + s' * (β₁ - β₂)| := by dsimp only [θ₁, θ₂]; ring_nf
          _ ≤ |(1 - s') * (α₁ - α₂)| + |s' * (β₁ - β₂)| := abs_add_le _ _
          _ = (1 - s') * |α₁ - α₂| + s' * |β₁ - β₂| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs'.2), abs_of_nonneg hs'.1]
          _ ≤ (1 - s') * (4 * T * Real.sqrt ε') + s' * (4 * T * Real.sqrt ε') :=
              add_le_add (mul_le_mul_of_nonneg_left hα_err (sub_nonneg.mpr hs'.2))
                (mul_le_mul_of_nonneg_left hβ_err hs'.1)
          _ = 4 * T * Real.sqrt ε' := by ring
      have hϑ_diff : |Metric.antipodalDist e₀ (planarUnitVec θ₁) -
          Metric.sphereSetDist U (planarUnitVec θ₂)| ≤ 8 * T * Real.sqrt ε' := by
        calc |Metric.antipodalDist e₀ (planarUnitVec θ₁) -
              Metric.sphereSetDist U (planarUnitVec θ₂)|
            ≤ |Metric.antipodalDist e₀ (planarUnitVec θ₁) -
                Metric.antipodalDist e₀ (planarUnitVec θ₂)| +
              |Metric.antipodalDist e₀ (planarUnitVec θ₂) -
                Metric.sphereSetDist U (planarUnitVec θ₂)| := abs_sub_le _ _ _
          _ ≤ |θ₁ - θ₂| + 4 * T * Real.sqrt ε' := add_le_add
              ((abs_antipodalDist_sub_le _ _ _).trans (sphericalDist_planarUnitVec_le _ _))
              (by rw [abs_sub_comm]; exact hdist_diff _)
          _ ≤ 8 * T * Real.sqrt ε' := by linarith
      have h12 : 12 * T * Real.sqrt ε' = touchingHausdorffConst * Real.sqrt ε' := by
        rw [touchingHausdorffConst_def]; dsimp only [T]; ring
      linarith
  obtain ⟨hL_union, hL_comp, hbd1, hbd2, hbd_all⟩ :=
    curvilinear_sector_hausdorff_assembly hε'.1 o K L hM_pos hM2 τ ψ k₂ hψ0 hψ_vals
      hτ_Ioc hL_body hτ1_err hτk₂_l_err hτk₂_r_err hsector_bound
  exact ⟨2 * M, by omega, 2 * k₂.1, by omega, by omega, ψ, e₀, hL_lens, hL_inr, hL_ball,
    hψ_mono, hψ_last, hψ0 ▸ rfl, iUnion_planarSector_eq_self K o (by omega) hψ_mono hψ_last,
    fun i ↦ isCompact_and_convex_planarSector hK_body.1 hK_body.2.1 o (hφ_Ioc i).1
      ((hφ_Ioc i).2.trans (by linarith [Real.pi_pos])),
    hL_union, hL_comp, hbd1, hbd2, hbd_all⟩

/-- **Conditional Touching-Polygon Hausdorff Stability**: every planar $1$-convex polygon $K$
whose sides all touch its maximal inscribed disk $\overline{B}(o, r)$
($r \in (0, 1 - \sqrt{\varepsilon'}]$, $\varepsilon' \in (0, \varepsilon'_0]$) and whose boundary
perimeter satisfies
$(1 - \varepsilon') \cdot 4 \arccos(1 - r) \le (\mu_{\mathrm{HE}}^1(\partial K)).\mathrm{toReal}$
lies within Hausdorff distance $C_{\mathrm{touch}} \sqrt{\varepsilon'}$ of a rotated $1$-lens
$L = \mathrm{euclideanLens}\,1\,o\,e_0\,r$ sharing the same inscribed disk $\overline{B}(o, r)$. -/
theorem touching_polygon_hausdorffDist_le {r ε' : ℝ}
    (hε' : ε' ∈ Set.Ioc 0 touchingEpsThreshold)
    (hr : r ∈ Set.Ioc 0 (1 - Real.sqrt ε')) (o : E₂) (K : Set E₂)
    (hK : IsTouchingOneConvexPolygon o r K)
    (hperim : (1 - ε') * (4 * Real.arccos (1 - r)) ≤ (μHE[1] (frontier K)).toReal) :
    ∃ e₀ : S₁,
      let L := Convex.euclideanLens 1 o e₀ r
      Convex.IsLambdaLens 1 L ∧ SpaceForm.inradius L = r ∧ Metric.closedBall o r ⊆ L ∧
        Metric.hausdorffDist K L ≤ touchingHausdorffConst * Real.sqrt ε' := by
  obtain ⟨_, _, _, _, _, _, e₀, hL_lens, hL_inr, hL_ball, _, _, _, _, _, _, _, _, _, hdist⟩ :=
    curvilinear_sector_rotation_claim hε' hr o K hK hperim
  exact ⟨e₀, hL_lens, hL_inr, hL_ball, hdist⟩

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly satisfying all hypotheses of
`touching_polygon_hausdorffDist_le`. -/
theorem touching_polygon_stability_witness :
    ∃ (ε' r : ℝ) (o : E₂) (K : Set E₂),
      ε' ∈ Set.Ioc 0 touchingEpsThreshold ∧
      r ∈ Set.Ioc 0 (1 - Real.sqrt ε') ∧
      IsTouchingOneConvexPolygon o r K ∧
      (1 - ε') * (4 * Real.arccos (1 - r)) ≤ (μHE[1] (frontier K)).toReal := by
  let ε' := touchingEpsThreshold
  let r : ℝ := 1 / 2
  let e₁ : S₁ := planarUnitVec 0
  let K : Set E₂ := Convex.euclideanLens 1 0 e₁ r
  have hε'_oo := touchingEpsThreshold_mem_Ioo
  have hrt_le : Real.sqrt ε' ≤ 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine Real.sqrt_le_sqrt ?_
    dsimp only [ε']; rw [touchingEpsThreshold_def, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three, Real.pi_lt_four, sq_nonneg (Real.pi ^ 2)]
  have hL : Convex.IsLambdaLens 1 K :=
    Convex.isLambdaLens_euclideanLens zero_lt_one (by norm_num) (by norm_num) 0 e₁
  have hinr : SpaceForm.inradius K = r :=
    Convex.inradius_euclideanLens (by norm_num) zero_lt_one (by norm_num) (by norm_num) 0 e₁
  have hball : Metric.closedBall (0 : E₂) r ⊆ K :=
    Convex.closedBall_subset_euclideanLens (by norm_num) 0 e₁
  classical
  let U : Finset S₁ := {-e₁, e₁}
  have hcoe_neg : ((-e₁ : S₁) : E₂) = -(e₁ : E₂) := rfl
  have hK_biInter : K = ⋂ u ∈ U, Metric.closedBall ((0 : E₂) - (1 - r) • (u : E₂)) 1 := by
    ext x
    simp only [K, U, Convex.euclideanLens_def, one_div_one, Finset.mem_insert,
      Finset.mem_singleton, Set.iInter_iInter_eq_or_left, Set.iInter_iInter_eq_left,
      Set.mem_inter_iff, zero_add, zero_sub, hcoe_neg, smul_neg, neg_neg]
  have hperim_eq : (μHE[1] (frontier K)).toReal = 4 * Real.arccos (1 - r) := by
    simpa [hinr] using Convex.frontier_planar_isLambdaLens_eq zero_lt_one hL
  refine ⟨ε', r, 0, K, ⟨hε'_oo.1, le_rfl⟩, ⟨by norm_num, by dsimp only [r]; linarith⟩,
    ⟨hL.isLambdaPolytope, hinr, hball, U, ⟨-e₁, by simp [U]⟩, hK_biInter⟩, ?_⟩
  rw [hperim_eq]
  have harc : 0 ≤ 4 * Real.arccos (1 - r) := mul_nonneg (by norm_num) (Real.arccos_nonneg _)
  nlinarith [hε'_oo.1, harc]

end PlanarGeometry

end Papers.arxiv_2410_06096
