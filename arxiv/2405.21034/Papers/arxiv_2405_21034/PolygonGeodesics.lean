module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.PolygonRetract

import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Path.Variation
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Exact Geodesics, Leafwise Convexity of Geodesic Disks, and Right-Continuity

Using the triangulation tree `PolygonDecomp` (`PolygonSplit.lean`) and the chord-split isometric
embedding theorem `intrinsicEDist_eq_of_split` (`PolygonRetract.lean`), this module establishes
the core geodesic and visibility-measure infrastructure inside any simple polygon `P`:

## Main results
* `exists_geodesic_wavefront`: dual-tree induction proving that for any base segment `e` in a leaf
  and continuous convex initial cost `f`, the infimal convolution `g(x) = inf_{p ∈ e} (f p + d(p,
  x))`
  is continuous on `R`, convex on every leaf triangle, and attained by a path in `R`.
* `geodesic_properties_of_decomp`: specialization to a point anchor `s ∈ R`.
* `exists_geodesic_path`: every pair of points in `polygonRegion P` is joined by an exact
  finite-length geodesic path.
* `isCompact_geodesicDisk`: every geodesic disk `geodesicDisk P s hs r` is compact.
* `convex_geodesicDisk_inter_leaf`: `geodesicDisk P s hs r ∩ T` is convex on every leaf triangle.
* `isCompact_visibilityRegion`: `visibilityRegion (polygonRegion P) K` is compact for compact `K`.
* `volume_visibilityRegion_geodesicDisk_minQuotaRadius`: right-continuity of visibility area at
  `minQuotaRadius P s hs A`.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology MeasureTheory TauCeti
open scoped ENNReal unitInterval

public section

private lemma intrinsicEDist_eq_edist_of_convex {S : Set ℂ} (hS : Convex ℝ S) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) :
    TauCeti.intrinsicEDist (⟨x, hx⟩ : S) ⟨y, hy⟩ = edist x y := by
  apply le_antisymm
  · let γ : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
      { toFun := fun t ↦
          ⟨(1 - (t : ℝ)) • x + (t : ℝ) • y,
            hS hx hy (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
        continuous_toFun := (by fun_prop : Continuous fun t : I ↦
          (1 - (t : ℝ)) • x + (t : ℝ) • y).subtype_mk _
        source' := by ext; simp
        target' := by ext; simp }
    have hvar : eVariationOn γ univ ≤ edist x y := by
      have hγ_val : (Subtype.val ∘ ⇑γ) = fun t : I ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y := rfl
      rw [TauCeti.eVariationOn_subtypeVal_comp, hγ_val, eVariationOn.eVariationOn_eq_strictMonoOn]
      refine iSup_le fun ⟨m, u, hu_mono, _⟩ ↦ ?_
      have htel : ∀ d : ℕ, d ≤ m →
          (∑ i ∈ Finset.range d,
            edist ((1 - (u (i + 1) : ℝ)) • x + (u (i + 1) : ℝ) • y)
              ((1 - (u i : ℝ)) • x + (u i : ℝ) • y)) =
          edist ((1 - (u d : ℝ)) • x + (u d : ℝ) • y)
            ((1 - (u 0 : ℝ)) • x + (u 0 : ℝ) • y) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          rw [Finset.sum_range_succ, ih (by omega)]
          exact edist_lineMap_add
            (hu_mono.monotoneOn (by simp) (by simp; omega) (Nat.zero_le d))
            (hu_mono.monotoneOn (by simp; omega) (by simp; omega) (Nat.le_succ d))
      exact (htel m le_rfl).le.trans (by
        have hdiff : ((1 - (u m : ℝ)) • x + (u m : ℝ) • y) - ((1 - (u 0 : ℝ)) • x + (u 0 : ℝ) • y) =
            ((u m : ℝ) - (u 0 : ℝ)) • (y - x) := by
          apply Complex.ext <;>
            simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
        have hle : (u 0 : ℝ) ≤ (u m : ℝ) := hu_mono.monotoneOn (by simp) (by simp) (Nat.zero_le m)
        have hsub_le : (u m : ℝ) - (u 0 : ℝ) ≤ 1 := by linarith [(u 0).2.1, (u m).2.2]
        rw [edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hle), ← dist_eq_norm, dist_comm, edist_dist]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := x) (y := y)]))
    exact (Path.intrinsicEDist_le_eVariationOn γ).trans hvar
  · simpa using (TauCeti.edist_le_intrinsicEDist (⟨x, hx⟩ : S) ⟨y, hy⟩)

private lemma path_mem_inter_of_split {R₁ R₂ : Set ℂ} (hR₁ : IsClosed R₁) (hR₂ : IsClosed R₂)
    {x y : ℂ} (hx : x ∈ R₁) (hy : y ∈ R₂)
    (γ : Path (⟨x, Or.inl hx⟩ : ↑(R₁ ∪ R₂)) ⟨y, Or.inr hy⟩) :
    ∃ t : I, (γ t : ℂ) ∈ R₁ ∩ R₂ := by
  let A : Set I := { t : I | (γ t : ℂ) ∈ R₁ }
  let B : Set I := { t : I | (γ t : ℂ) ∈ R₂ }
  have hA : IsClosed A := hR₁.preimage (continuous_subtype_val.comp γ.continuous)
  have hB : IsClosed B := hR₂.preimage (continuous_subtype_val.comp γ.continuous)
  have h0A : (0 : I) ∈ A := by
    change (γ 0 : ℂ) ∈ R₁
    rw [congrArg Subtype.val γ.source]; exact hx
  have h1B : (1 : I) ∈ B := by
    change (γ 1 : ℂ) ∈ R₂
    rw [congrArg Subtype.val γ.target]; exact hy
  have hcov : (univ : Set I) ⊆ A ∪ B := fun t _ ↦ (γ t).2
  by_contra hnot
  have hsub : (univ : Set I) ⊆ Aᶜ ∪ Bᶜ := fun t _ ↦ by
    by_contra hnot'
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hnot'
    exact hnot ⟨t, hnot'.1, hnot'.2⟩
  have hne1 : ((univ : Set I) ∩ Aᶜ).Nonempty := ⟨1, mem_univ 1, fun h1A ↦ hnot ⟨1, h1A, h1B⟩⟩
  have hne2 : ((univ : Set I) ∩ Bᶜ).Nonempty := ⟨0, mem_univ 0, fun h0B ↦ hnot ⟨0, h0A, h0B⟩⟩
  obtain ⟨t, _, htA, htB⟩ :=
    isConnected_univ.isPreconnected Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl hsub hne1 hne2
  exact (hcov (mem_univ t)).elim htA htB

private lemma path_split_eVariationOn {X : Type*} [PseudoEMetricSpace X]
    {x y : X} (γ : Path x y) (t0 : I) :
    ∃ (γ₁ : Path x (γ t0)) (γ₂ : Path (γ t0) y),
      eVariationOn γ₁ univ + eVariationOn γ₂ univ ≤ eVariationOn γ univ := by
  let φ₁ : I → I := fun s ↦ ⟨(s : ℝ) * (t0 : ℝ),
    ⟨mul_nonneg s.2.1 t0.2.1,
      calc (s : ℝ) * (t0 : ℝ) ≤ 1 * 1 := mul_le_mul s.2.2 t0.2.2 t0.2.1 zero_le_one
        _ = 1 := one_mul 1⟩⟩
  let φ₂ : I → I := fun s ↦ ⟨(t0 : ℝ) + (s : ℝ) * (1 - (t0 : ℝ)),
    ⟨by nlinarith [s.2.1, t0.2.1, t0.2.2], by nlinarith [s.2.2, t0.2.1, t0.2.2]⟩⟩
  let γ₁ : Path x (γ t0) :=
    { toFun := fun s ↦ γ (φ₁ s)
      continuous_toFun := γ.continuous.comp ((by fun_prop : Continuous fun s : I ↦
        (s : ℝ) * (t0 : ℝ)).subtype_mk _)
      source' := by
        have : φ₁ 0 = 0 := Subtype.ext (by simp [φ₁])
        rw [this, γ.source]
      target' := by
        have : φ₁ 1 = t0 := Subtype.ext (by simp [φ₁])
        rw [this] }
  let γ₂ : Path (γ t0) y :=
    { toFun := fun s ↦ γ (φ₂ s)
      continuous_toFun := γ.continuous.comp ((by fun_prop : Continuous fun s : I ↦
        (t0 : ℝ) + (s : ℝ) * (1 - (t0 : ℝ))).subtype_mk _)
      source' := by
        have : φ₂ 0 = t0 := Subtype.ext (by simp [φ₂])
        rw [this]
      target' := by
        have : φ₂ 1 = 1 := Subtype.ext (by simp [φ₂])
        rw [this, γ.target] }
  have hφ₁_mono : Monotone φ₁ := fun a b hab ↦
    Subtype.mk_le_mk.mpr (by nlinarith [show (a : ℝ) ≤ (b : ℝ) from hab, t0.2.1])
  have hφ₂_mono : Monotone φ₂ := fun a b hab ↦
    Subtype.mk_le_mk.mpr (by nlinarith [show (a : ℝ) ≤ (b : ℝ) from hab, t0.2.2])
  have h1 : eVariationOn γ₁ univ ≤ eVariationOn γ (Icc 0 t0) :=
    eVariationOn.comp_le_of_monotoneOn γ φ₁ (hφ₁_mono.monotoneOn univ) fun s _ ↦
      ⟨(φ₁ s).2.1, Subtype.mk_le_mk.mpr (by nlinarith [s.2.2, t0.2.1])⟩
  have h2 : eVariationOn γ₂ univ ≤ eVariationOn γ (Icc t0 1) :=
    eVariationOn.comp_le_of_monotoneOn γ φ₂ (hφ₂_mono.monotoneOn univ) fun s _ ↦
      ⟨Subtype.mk_le_mk.mpr (by nlinarith [s.2.1, t0.2.2]), (φ₂ s).2.2⟩
  have hadd : eVariationOn γ (Icc 0 t0) + eVariationOn γ (Icc t0 1) = eVariationOn γ univ := by
    have h0t : (0 : I) ≤ t0 := t0.2.1
    have ht1 : t0 ≤ (1 : I) := t0.2.2
    have h := eVariationOn.Icc_add_Icc (s := (univ : Set I)) γ h0t ht1 (mem_univ t0)
    have hIcc : Icc (0 : I) 1 = univ := Set.Icc_bot_top
    simpa [hIcc] using h
  exact ⟨γ₁, γ₂, (add_le_add h1 h2).trans hadd.le⟩

/-- **Dual-Tree Geodesic Wavefront Theorem**: for any triangulation tree `d` of `R` whose split
chords lie in leaves, any base segment `e = segment ℝ a b` inside a single leaf of `d`, and any
continuous convex function `f : ℂ → ℝ` on `e`, the geodesic infimal convolution
`g(x) = inf_{p ∈ e} (f(p) + intrinsicEDist_R(p, x))` is finite, continuous on `R`, convex on every
leaf triangle of `d`, and attained at every `x ∈ R` by a path in `R` from some `p ∈ e` to `x`. -/
theorem exists_geodesic_wavefront {R : Set ℂ} {m : ℕ} (d : PolygonDecomp R m)
    (hch : d.ChordInLeaves) {a b : ℂ} (he : d.SegInLeaf a b)
    {f : ℂ → ℝ} (hf_cont : ContinuousOn f (segment ℝ a b))
    (hf_conv : ConvexOn ℝ (segment ℝ a b) f) :
    ∃ g : ℂ → ℝ,
      ContinuousOn g R ∧
      d.ForallLeaves (fun T ↦ ConvexOn ℝ T g) ∧
      (∀ x (hx : x ∈ R), ∀ p (hp : p ∈ segment ℝ a b),
        ENNReal.ofReal (g x - f p) ≤
          TauCeti.intrinsicEDist (⟨p, d.segInLeaf_subset he hp⟩ : R) ⟨x, hx⟩) ∧
      (∀ x (hx : x ∈ R), ∃ p, ∃ hp : p ∈ segment ℝ a b,
        ∃ γ : Path (⟨p, d.segInLeaf_subset he hp⟩ : R) ⟨x, hx⟩,
          ENNReal.ofReal (g x - f p) = eVariationOn γ univ ∧ f p ≤ g x) ∧
      (∀ x (hx : x ∈ R), ∀ y (hy : y ∈ R),
        ENNReal.ofReal (g y - g x) ≤ TauCeti.intrinsicEDist (⟨x, hx⟩ : R) ⟨y, hy⟩) := by
  induction d generalizing a b f with
  | leaf v₀ v₁ v₂ hnc =>
    let T : Set ℂ := convexHull ℝ ({v₀, v₁, v₂} : Set ℂ)
    have hT_conv : Convex ℝ T := convex_convexHull ℝ _
    let e : Set ℂ := segment ℝ a b
    have he_sub : e ⊆ T := PolygonDecomp.segInLeaf_leaf_iff.mp he
    have he_comp : IsCompact e := by
      have hconv : e = convexHull ℝ ({a, b} : Set ℂ) := (convexHull_pair a b).symm
      rw [hconv]
      exact (Set.toFinite ({a, b} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ)
    have he_ne : e.Nonempty := ⟨a, left_mem_segment ℝ a b⟩
    have hmin_exists : ∀ x : ℂ, ∃ p ∈ e, ∀ q ∈ e, f p + dist p x ≤ f q + dist q x := fun x ↦ by
      have hcont : ContinuousOn (fun p ↦ f p + dist p x) e :=
        hf_cont.add (continuous_id.dist continuous_const).continuousOn
      obtain ⟨p, hp, hmin⟩ := he_comp.exists_isMinOn he_ne hcont
      exact ⟨p, hp, fun q hq ↦ hmin hq⟩
    choose pstar hpstar_mem hpstar_min using hmin_exists
    let g : ℂ → ℝ := fun x ↦ f (pstar x) + dist (pstar x) x
    have hg_le : ∀ x : ℂ, ∀ q ∈ e, g x ≤ f q + dist q x := fun x q hq ↦ hpstar_min x q hq
    have hg_lip : ∀ x y : ℂ, g y - g x ≤ dist x y := fun x y ↦ by
      have h1 : g y ≤ f (pstar x) + dist (pstar x) y := hg_le y (pstar x) (hpstar_mem x)
      have h2 : dist (pstar x) y ≤ dist (pstar x) x + dist x y := dist_triangle _ _ _
      dsimp only [g]; linarith
    have hg_cont : ContinuousOn g T := by
      have hlip : LipschitzWith 1 g := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
        exact ⟨by linarith [hg_lip x y], by linarith [hg_lip y x, dist_comm x y]⟩
      exact hlip.continuous.continuousOn
    have hg_conv : ConvexOn ℝ T g := by
      refine ⟨hT_conv, fun x hx y hy s t hs ht hst ↦ ?_⟩
      let p_mid : ℂ := s • pstar x + t • pstar y
      have hp_mid : p_mid ∈ e := (convex_segment a b) (hpstar_mem x) (hpstar_mem y) hs ht hst
      have h1 : g (s • x + t • y) ≤ f p_mid + dist p_mid (s • x + t • y) := hg_le _ p_mid hp_mid
      have h2 : f p_mid ≤ s * f (pstar x) + t * f (pstar y) :=
        hf_conv.2 (hpstar_mem x) (hpstar_mem y) hs ht hst
      have h3 : dist p_mid (s • x + t • y) ≤ s * dist (pstar x) x + t * dist (pstar y) y := by
        have hdiff : p_mid - (s • x + t • y) = s • (pstar x - x) + t • (pstar y - y) := by
          dsimp only [p_mid]; rw [smul_sub, smul_sub]; abel
        rw [dist_eq_norm, hdiff]
        have h1' : ‖s • (pstar x - x)‖ = s * dist (pstar x) x := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, dist_eq_norm]
        have h2' : ‖t • (pstar y - y)‖ = t * dist (pstar y) y := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, dist_eq_norm]
        calc ‖s • (pstar x - x) + t • (pstar y - y)‖
            ≤ ‖s • (pstar x - x)‖ + ‖t • (pstar y - y)‖ := norm_add_le _ _
          _ = s * dist (pstar x) x + t * dist (pstar y) y := by rw [h1', h2']
      dsimp only [g]; simp only [smul_eq_mul]; linarith
    refine ⟨g, hg_cont, PolygonDecomp.forallLeaves_leaf_iff.mpr hg_conv, ?_, ?_, ?_⟩
    · intro x hx p hp
      rw [intrinsicEDist_eq_edist_of_convex hT_conv (he_sub hp) hx, edist_dist]
      exact ENNReal.ofReal_le_ofReal (by linarith [hg_le x p hp])
    · intro x hx
      let p := pstar x
      have hp : p ∈ e := hpstar_mem x
      let γ : Path (⟨p, he_sub hp⟩ : T) ⟨x, hx⟩ :=
        { toFun := fun t ↦
            ⟨(1 - (t : ℝ)) • p + (t : ℝ) • x,
              hT_conv (he_sub hp) hx (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
          continuous_toFun := (by fun_prop : Continuous fun t : I ↦
            (1 - (t : ℝ)) • p + (t : ℝ) • x).subtype_mk _
          source' := by ext; simp
          target' := by ext; simp }
      have hvar : eVariationOn γ univ = edist p x := by
        apply le_antisymm
        · have hγ_val : (Subtype.val ∘ ⇑γ) = fun t : I ↦ (1 - (t : ℝ)) • p + (t : ℝ) • x := rfl
          rw [TauCeti.eVariationOn_subtypeVal_comp, hγ_val,
            eVariationOn.eVariationOn_eq_strictMonoOn]
          refine iSup_le fun ⟨k, u, hu_mono, _⟩ ↦ ?_
          have htel : ∀ r : ℕ, r ≤ k →
              (∑ i ∈ Finset.range r,
                edist ((1 - (u (i + 1) : ℝ)) • p + (u (i + 1) : ℝ) • x)
                  ((1 - (u i : ℝ)) • p + (u i : ℝ) • x)) =
              edist ((1 - (u r : ℝ)) • p + (u r : ℝ) • x)
                ((1 - (u 0 : ℝ)) • p + (u 0 : ℝ) • x) := by
            intro r
            induction r with
            | zero => intro _; simp
            | succ r ihr =>
              intro hr
              rw [Finset.sum_range_succ, ihr (by omega)]
              exact edist_lineMap_add
                (hu_mono.monotoneOn (by simp) (by simp; omega) (Nat.zero_le r))
                (hu_mono.monotoneOn (by simp; omega) (by simp; omega) (Nat.le_succ r))
          exact (htel k le_rfl).le.trans (by
            have hdiff : ((1 - (u k : ℝ)) • p + (u k : ℝ) • x) -
                ((1 - (u 0 : ℝ)) • p + (u 0 : ℝ) • x) = ((u k : ℝ) - (u 0 : ℝ)) • (x - p) := by
              apply Complex.ext <;>
                simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
                  Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
                  Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
            have hle : (u 0 : ℝ) ≤ (u k : ℝ) :=
              hu_mono.monotoneOn (by simp) (by simp) (Nat.zero_le k)
            have hsub_le : (u k : ℝ) - (u 0 : ℝ) ≤ 1 := by linarith [(u 0).2.1, (u k).2.2]
            rw [edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (sub_nonneg.mpr hle), ← dist_eq_norm, dist_comm, edist_dist]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [dist_nonneg (x := p) (y := x)]))
        · calc edist p x = TauCeti.intrinsicEDist (⟨p, he_sub hp⟩ : T) ⟨x, hx⟩ :=
                (intrinsicEDist_eq_edist_of_convex hT_conv (he_sub hp) hx).symm
            _ ≤ eVariationOn γ univ := Path.intrinsicEDist_le_eVariationOn γ
      refine ⟨p, hp, γ, ?_, ?_⟩
      · rw [hvar, edist_dist]; congr 1; dsimp only [g, p]; ring
      · dsimp only [g, p]; linarith [dist_nonneg (x := p) (y := x)]
    · intro x hx y hy
      rw [intrinsicEDist_eq_edist_of_convex hT_conv hx hy, edist_dist]
      exact ENNReal.ofReal_le_ofReal (hg_lip x y)
  | @split R₁ R₂ m₁ m₂ u v d₁ d₂ hinter hfr₁ hfr₂ ih₁ ih₂ =>
    have hside : ∀ {A B : Set ℂ} {mA mB : ℕ} (dA : PolygonDecomp A mA) (dB : PolygonDecomp B mB)
        (hAB : A ∩ B = segment ℝ u v) (hchA : dA.ChordInLeaves) (hchB : dB.ChordInLeaves)
        (hcA : dA.SegInLeaf u v) (hcB : dB.SegInLeaf u v)
        (heA : dA.SegInLeaf a b)
        (ihA : dA.ChordInLeaves → ∀ {a' b' : ℂ} (h' : dA.SegInLeaf a' b'),
          ∀ {f' : ℂ → ℝ}, ContinuousOn f' (segment ℝ a' b') → ConvexOn ℝ (segment ℝ a' b') f' →
          ∃ g : ℂ → ℝ, ContinuousOn g A ∧ dA.ForallLeaves (fun T ↦ ConvexOn ℝ T g) ∧
            (∀ x (hx : x ∈ A), ∀ p (hp : p ∈ segment ℝ a' b'),
              ENNReal.ofReal (g x - f' p) ≤
                TauCeti.intrinsicEDist (⟨p, dA.segInLeaf_subset h' hp⟩ : A) ⟨x, hx⟩) ∧
            (∀ x (hx : x ∈ A), ∃ p, ∃ hp : p ∈ segment ℝ a' b',
              ∃ γ : Path (⟨p, dA.segInLeaf_subset h' hp⟩ : A) ⟨x, hx⟩,
                ENNReal.ofReal (g x - f' p) = eVariationOn γ univ ∧ f' p ≤ g x) ∧
            (∀ x (hx : x ∈ A), ∀ y (hy : y ∈ A),
              ENNReal.ofReal (g y - g x) ≤ TauCeti.intrinsicEDist (⟨x, hx⟩ : A) ⟨y, hy⟩))
        (ihB : dB.ChordInLeaves → ∀ {a' b' : ℂ} (h' : dB.SegInLeaf a' b'),
          ∀ {f' : ℂ → ℝ}, ContinuousOn f' (segment ℝ a' b') → ConvexOn ℝ (segment ℝ a' b') f' →
          ∃ g : ℂ → ℝ, ContinuousOn g B ∧ dB.ForallLeaves (fun T ↦ ConvexOn ℝ T g) ∧
            (∀ x (hx : x ∈ B), ∀ p (hp : p ∈ segment ℝ a' b'),
              ENNReal.ofReal (g x - f' p) ≤
                TauCeti.intrinsicEDist (⟨p, dB.segInLeaf_subset h' hp⟩ : B) ⟨x, hx⟩) ∧
            (∀ x (hx : x ∈ B), ∃ p, ∃ hp : p ∈ segment ℝ a' b',
              ∃ γ : Path (⟨p, dB.segInLeaf_subset h' hp⟩ : B) ⟨x, hx⟩,
                ENNReal.ofReal (g x - f' p) = eVariationOn γ univ ∧ f' p ≤ g x) ∧
            (∀ x (hx : x ∈ B), ∀ y (hy : y ∈ B),
              ENNReal.ofReal (g y - g x) ≤ TauCeti.intrinsicEDist (⟨x, hx⟩ : B) ⟨y, hy⟩)),
        ∃ g : ℂ → ℝ,
          ContinuousOn g (A ∪ B) ∧
          dA.ForallLeaves (fun T ↦ ConvexOn ℝ T g) ∧
          dB.ForallLeaves (fun T ↦ ConvexOn ℝ T g) ∧
          (∀ x (hx : x ∈ A ∪ B), ∀ p (hp : p ∈ segment ℝ a b),
            ENNReal.ofReal (g x - f p) ≤
              TauCeti.intrinsicEDist (⟨p, Or.inl (dA.segInLeaf_subset heA hp)⟩ : ↑(A ∪ B)) ⟨x,
                hx⟩) ∧
          (∀ x (hx : x ∈ A ∪ B), ∃ p, ∃ hp : p ∈ segment ℝ a b,
            ∃ γ : Path (⟨p, Or.inl (dA.segInLeaf_subset heA hp)⟩ : ↑(A ∪ B)) ⟨x, hx⟩,
              ENNReal.ofReal (g x - f p) = eVariationOn γ univ ∧ f p ≤ g x) ∧
          (∀ x (hx : x ∈ A ∪ B), ∀ y (hy : y ∈ A ∪ B),
            ENNReal.ofReal (g y - g x) ≤
              TauCeti.intrinsicEDist (⟨x, hx⟩ : ↑(A ∪ B)) ⟨y, hy⟩) := by
      intro A B mA mB dA dB hAB hchA hchB hcA hcB heA ihA ihB
      classical
      obtain ⟨gA, hgA_cont, hgA_leaves, hgA_lb, hgA_att, hgA_lip⟩ :=
        ihA hchA heA hf_cont hf_conv
      have hcA_sub : segment ℝ u v ⊆ A := dA.segInLeaf_subset hcA
      have hgA_cont_c : ContinuousOn gA (segment ℝ u v) := hgA_cont.mono hcA_sub
      have hgA_conv_c : ConvexOn ℝ (segment ℝ u v) gA := by
        obtain ⟨T, _, hsub, hconvT⟩ := dA.exists_leaf_of_segInLeaf hgA_leaves hcA
        exact hconvT.subset hsub (convex_segment u v)
      obtain ⟨gB, hgB_cont, hgB_leaves, hgB_lb, hgB_att, hgB_lip⟩ :=
        ihB hchB hcB hgA_cont_c hgA_conv_c
      have hcomm_edist : ∀ {x y : ℂ} (hx : x ∈ B) (hy : y ∈ B),
          TauCeti.intrinsicEDist (⟨x, hx⟩ : B) ⟨y, hy⟩ =
            TauCeti.intrinsicEDist (⟨x, Or.inr hx⟩ : ↑(A ∪ B)) ⟨y, Or.inr hy⟩ := by
        intro x y hx hy
        rw [intrinsicEDist_eq_of_split dB.isClosed dA.isClosed
          (by rw [inter_comm]; exact hAB) hx hy]
        apply le_antisymm
        · rw [TauCeti.le_intrinsicEDist_iff]; intro γ
          let γ' : Path (⟨x, Or.inl hx⟩ : ↑(B ∪ A)) ⟨y, Or.inl hy⟩ :=
            { toFun := fun t ↦ ⟨(γ t : ℂ), (γ t).2.symm⟩
              continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
              source' := Subtype.ext (congrArg (Subtype.val : ↑(A ∪ B) → ℂ) γ.source)
              target' := Subtype.ext (congrArg (Subtype.val : ↑(A ∪ B) → ℂ) γ.target) }
          have hv : eVariationOn γ' univ = eVariationOn γ univ := by
            rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]; rfl
          rw [← hv]; exact Path.intrinsicEDist_le_eVariationOn γ'
        · rw [TauCeti.le_intrinsicEDist_iff]; intro γ
          let γ' : Path (⟨x, Or.inr hx⟩ : ↑(A ∪ B)) ⟨y, Or.inr hy⟩ :=
            { toFun := fun t ↦ ⟨(γ t : ℂ), (γ t).2.symm⟩
              continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
              source' := Subtype.ext (congrArg (Subtype.val : ↑(B ∪ A) → ℂ) γ.source)
              target' := Subtype.ext (congrArg (Subtype.val : ↑(B ∪ A) → ℂ) γ.target) }
          have hv : eVariationOn γ' univ = eVariationOn γ univ := by
            rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]; rfl
          rw [← hv]; exact Path.intrinsicEDist_le_eVariationOn γ'
      have hagree : ∀ q ∈ segment ℝ u v, gB q = gA q := by
        intro q hq
        have hqA : q ∈ A := hcA_sub hq
        have hqB : q ∈ B := dB.segInLeaf_subset hcB hq
        have hle1 : gB q ≤ gA q := by
          have h := hgB_lb q hqB q hq
          rw [TauCeti.intrinsicEDist_self] at h
          have h0 : gB q - gA q ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm h bot_le)
          linarith
        have hle2 : gA q ≤ gB q := by
          obtain ⟨q', hq', γB, hvar, hfg⟩ := hgB_att q hqB
          have hq'A : q' ∈ A := hcA_sub hq'
          have hq'B : q' ∈ B := dB.segInLeaf_subset hcB hq'
          have hA_eq_B : TauCeti.intrinsicEDist (⟨q', hq'A⟩ : A) ⟨q, hqA⟩ =
              TauCeti.intrinsicEDist (⟨q', hq'B⟩ : B) ⟨q, hqB⟩ := by
            rw [intrinsicEDist_eq_of_split dA.isClosed dB.isClosed hAB hq'A hqA,
              hcomm_edist hq'B hqB]
          have hlip := hgA_lip q' hq'A q hqA
          rw [hA_eq_B] at hlip
          have hle_var : ENNReal.ofReal (gA q - gA q') ≤ ENNReal.ofReal (gB q - gA q') :=
            hlip.trans ((Path.intrinsicEDist_le_eVariationOn γB).trans hvar.symm.le)
          have hdiff : gA q - gA q' ≤ gB q - gA q' := by
            by_cases hpos : 0 ≤ gA q - gA q'
            · exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hfg)).mp hle_var
            · linarith [sub_nonneg.mpr hfg]
          linarith
        exact le_antisymm hle1 hle2
      let g : ℂ → ℝ := fun x ↦ if x ∈ A then gA x else gB x
      have hg_onA : EqOn g gA A := fun x hx ↦ by simp only [g, hx, ↓reduceIte]
      have hg_onB : EqOn g gB B := fun x hx ↦ by
        dsimp only [g]; split_ifs with hxA
        · exact (hagree x (hAB ▸ ⟨hxA, hx⟩)).symm
        · rfl
      have hg_cont : ContinuousOn g (A ∪ B) :=
        (hgA_cont.congr hg_onA).union_of_isClosed (hgB_cont.congr hg_onB) dA.isClosed dB.isClosed
      have hleaves_congr : ∀ {S : Set ℂ} {k : ℕ} (dS : PolygonDecomp S k) {h₁ h₂ : ℂ → ℝ},
          EqOn h₁ h₂ S → dS.ForallLeaves (fun T ↦ ConvexOn ℝ T h₂) →
            dS.ForallLeaves (fun T ↦ ConvexOn ℝ T h₁) := by
        intro S k dS h₁ h₂ heq hfl
        induction dS with
        | leaf a' b' c' _ =>
          rw [PolygonDecomp.forallLeaves_leaf_iff] at hfl ⊢
          exact hfl.congr heq.symm
        | split _ _ _ _ _ _ _ ih1 ih2 =>
          rw [PolygonDecomp.forallLeaves_split_iff] at hfl ⊢
          exact ⟨ih1 (heq.mono subset_union_left) hfl.1, ih2 (heq.mono subset_union_right) hfl.2⟩
      have hliftA : ∀ {x y : ℂ} (hx : x ∈ A) (hy : y ∈ A) (γ : Path (⟨x, hx⟩ : A) ⟨y, hy⟩),
          ∃ γ' : Path (⟨x, Or.inl hx⟩ : ↑(A ∪ B)) ⟨y, Or.inl hy⟩,
            eVariationOn γ' univ = eVariationOn γ univ := fun hx hy γ ↦
        ⟨{ toFun := fun t ↦ ⟨(γ t : ℂ), Or.inl (γ t).2⟩
           continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
           source' := Subtype.ext (congrArg (Subtype.val : A → ℂ) γ.source)
           target' := Subtype.ext (congrArg (Subtype.val : A → ℂ) γ.target) },
          by rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]; rfl⟩
      have hliftB : ∀ {x y : ℂ} (hx : x ∈ B) (hy : y ∈ B) (γ : Path (⟨x, hx⟩ : B) ⟨y, hy⟩),
          ∃ γ' : Path (⟨x, Or.inr hx⟩ : ↑(A ∪ B)) ⟨y, Or.inr hy⟩,
            eVariationOn γ' univ = eVariationOn γ univ := fun hx hy γ ↦
        ⟨{ toFun := fun t ↦ ⟨(γ t : ℂ), Or.inr (γ t).2⟩
           continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
           source' := Subtype.ext (congrArg (Subtype.val : B → ℂ) γ.source)
           target' := Subtype.ext (congrArg (Subtype.val : B → ℂ) γ.target) },
          by rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]; rfl⟩
      have hg_lip : ∀ x (hx : x ∈ A ∪ B), ∀ y (hy : y ∈ A ∪ B),
          ENNReal.ofReal (g y - g x) ≤ TauCeti.intrinsicEDist (⟨x, hx⟩ : ↑(A ∪ B)) ⟨y, hy⟩ := by
        intro x hx y hy
        rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
        · rw [hg_onA hxA, hg_onA hyA,
            ← intrinsicEDist_eq_of_split dA.isClosed dB.isClosed hAB hxA hyA]
          exact hgA_lip x hxA y hyA
        · rw [TauCeti.le_intrinsicEDist_iff]
          intro γ
          obtain ⟨t0, ht0⟩ := path_mem_inter_of_split dA.isClosed dB.isClosed hxA hyB γ
          let q : ℂ := (γ t0 : ℂ)
          have hqA : q ∈ A := ht0.1
          have hqB : q ∈ B := ht0.2
          obtain ⟨γ₁, γ₂, hadd⟩ := path_split_eVariationOn γ t0
          have h1 : ENNReal.ofReal (g q - g x) ≤ eVariationOn γ₁ univ := by
            rw [hg_onA hqA, hg_onA hxA]
            exact (hgA_lip x hxA q hqA).trans
              ((intrinsicEDist_eq_of_split dA.isClosed dB.isClosed hAB hxA hqA).symm ▸
                Path.intrinsicEDist_le_eVariationOn γ₁)
          have h2 : ENNReal.ofReal (g y - g q) ≤ eVariationOn γ₂ univ := by
            rw [hg_onB hyB, hg_onB hqB]
            exact (hgB_lip q hqB y hyB).trans
              ((hcomm_edist hqB hyB).symm ▸ Path.intrinsicEDist_le_eVariationOn γ₂)
          calc ENNReal.ofReal (g y - g x)
              = ENNReal.ofReal ((g q - g x) + (g y - g q)) := by ring_nf
            _ ≤ ENNReal.ofReal (g q - g x) + ENNReal.ofReal (g y - g q) := ENNReal.ofReal_add_le
            _ ≤ eVariationOn γ₁ univ + eVariationOn γ₂ univ := add_le_add h1 h2
            _ ≤ eVariationOn γ univ := hadd
        · rw [TauCeti.le_intrinsicEDist_iff]
          intro γ
          obtain ⟨t0, ht0⟩ := path_mem_inter_of_split dA.isClosed dB.isClosed hyA hxB γ.symm
          let q : ℂ := (γ.symm t0 : ℂ)
          have hqA : q ∈ A := ht0.1
          have hqB : q ∈ B := ht0.2
          obtain ⟨γ₁, γ₂, hadd⟩ := path_split_eVariationOn γ (σ t0)
          have h1 : ENNReal.ofReal (g q - g x) ≤ eVariationOn γ₁ univ := by
            rw [hg_onB hqB, hg_onB hxB]
            have hlip := hgB_lip x hxB q hqB
            rw [hcomm_edist hxB hqB] at hlip
            exact hlip.trans (Path.intrinsicEDist_le_eVariationOn γ₁)
          have h2 : ENNReal.ofReal (g y - g q) ≤ eVariationOn γ₂ univ := by
            rw [hg_onA hyA, hg_onA hqA]
            have hlip := hgA_lip q hqA y hyA
            rw [intrinsicEDist_eq_of_split dA.isClosed dB.isClosed hAB hqA hyA] at hlip
            exact hlip.trans (Path.intrinsicEDist_le_eVariationOn γ₂)
          calc ENNReal.ofReal (g y - g x)
              = ENNReal.ofReal ((g q - g x) + (g y - g q)) := by ring_nf
            _ ≤ ENNReal.ofReal (g q - g x) + ENNReal.ofReal (g y - g q) := ENNReal.ofReal_add_le
            _ ≤ eVariationOn γ₁ univ + eVariationOn γ₂ univ := add_le_add h1 h2
            _ ≤ eVariationOn γ univ := hadd
        · rw [hg_onB hxB, hg_onB hyB, ← hcomm_edist hxB hyB]
          exact hgB_lip x hxB y hyB
      refine ⟨g, hg_cont, hleaves_congr dA hg_onA hgA_leaves, hleaves_congr dB hg_onB hgB_leaves,
        ?_, ?_, hg_lip⟩
      · intro x hx p hp
        have hpA : p ∈ A := dA.segInLeaf_subset heA hp
        have hgp : g p ≤ f p := by
          rw [hg_onA hpA]
          have h := hgA_lb p hpA p hp
          rw [TauCeti.intrinsicEDist_self] at h
          have h0 : gA p - f p ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm h bot_le)
          linarith
        calc ENNReal.ofReal (g x - f p) ≤ ENNReal.ofReal (g x - g p) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ ≤ TauCeti.intrinsicEDist (⟨p, Or.inl hpA⟩ : ↑(A ∪ B)) ⟨x, hx⟩ :=
              hg_lip p (Or.inl hpA) x hx
      · intro x hx
        rcases hx with hxA | hxB
        · obtain ⟨p, hp, γA, hvar, hfg⟩ := hgA_att x hxA
          obtain ⟨γ', hvar'⟩ := hliftA (dA.segInLeaf_subset heA hp) hxA γA
          exact ⟨p, hp, γ', by rw [hg_onA hxA, hvar, ← hvar'], by rw [hg_onA hxA]; exact hfg⟩
        · obtain ⟨q, hq, γB, hvarB, hfgB⟩ := hgB_att x hxB
          have hqA : q ∈ A := hcA_sub hq
          have hqB : q ∈ B := dB.segInLeaf_subset hcB hq
          obtain ⟨p, hp, γA, hvarA, hfgA⟩ := hgA_att q hqA
          obtain ⟨γA', hvarA'⟩ := hliftA (dA.segInLeaf_subset heA hp) hqA γA
          obtain ⟨γB', hvarB'⟩ := hliftB hqB hxB γB
          let γ : Path (⟨p, Or.inl (dA.segInLeaf_subset heA hp)⟩ : ↑(A ∪ B)) ⟨x, Or.inr hxB⟩ :=
            γA'.trans γB'
          have hvar : eVariationOn γ univ = eVariationOn γA univ + eVariationOn γB univ := by
            rw [Path.eVariationOn_trans, hvarA', hvarB']
          refine ⟨p, hp, γ, ?_, ?_⟩
          · rw [hvar, ← hvarA, ← hvarB, hg_onB hxB,
              ← ENNReal.ofReal_add (sub_nonneg.mpr hfgA) (sub_nonneg.mpr hfgB)]
            congr 1; ring
          · rw [hg_onB hxB]; linarith
    obtain ⟨hc1, hc2, hch1, hch2⟩ := PolygonDecomp.chordInLeaves_split_iff.mp hch
    rcases PolygonDecomp.segInLeaf_split_iff.mp he with he₁ | he₂
    · obtain ⟨g, hc, hl1, hl2, hlb, hatt, hlip⟩ :=
        hside d₁ d₂ hinter hch1 hch2 hc1 hc2 he₁ ih₁ ih₂
      exact ⟨g, hc, PolygonDecomp.forallLeaves_split_iff.mpr ⟨hl1, hl2⟩, hlb, hatt, hlip⟩
    · have hinter' : R₂ ∩ R₁ = segment ℝ u v := by rw [inter_comm]; exact hinter
      obtain ⟨g, hc, hl2, hl1, hlb, hatt, hlip⟩ :=
        hside d₂ d₁ hinter' hch2 hch1 hc2 hc1 he₂ ih₂ ih₁
      have hcomm : ∀ {x y : ℂ} (hx : x ∈ R₁ ∪ R₂) (hy : y ∈ R₁ ∪ R₂),
          TauCeti.intrinsicEDist (⟨x, hx.symm⟩ : ↑(R₂ ∪ R₁)) ⟨y, hy.symm⟩ =
            TauCeti.intrinsicEDist (⟨x, hx⟩ : ↑(R₁ ∪ R₂)) ⟨y, hy⟩ := by
        intro x y hx hy
        apply le_antisymm
        · rw [TauCeti.le_intrinsicEDist_iff]; intro γ
          let γ' : Path (⟨x, hx.symm⟩ : ↑(R₂ ∪ R₁)) ⟨y, hy.symm⟩ :=
            { toFun := fun t ↦ ⟨(γ t : ℂ), (γ t).2.symm⟩
              continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
              source' := Subtype.ext (congrArg (Subtype.val : ↑(R₁ ∪ R₂) → ℂ) γ.source)
              target' := Subtype.ext (congrArg (Subtype.val : ↑(R₁ ∪ R₂) → ℂ) γ.target) }
          have hv : eVariationOn γ' univ = eVariationOn γ univ := by
            rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]; rfl
          rw [← hv]; exact Path.intrinsicEDist_le_eVariationOn γ'
        · rw [TauCeti.le_intrinsicEDist_iff]; intro γ
          let γ' : Path (⟨x, hx⟩ : ↑(R₁ ∪ R₂)) ⟨y, hy⟩ :=
            { toFun := fun t ↦ ⟨(γ t : ℂ), (γ t).2.symm⟩
              continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
              source' := Subtype.ext (congrArg (Subtype.val : ↑(R₂ ∪ R₁) → ℂ) γ.source)
              target' := Subtype.ext (congrArg (Subtype.val : ↑(R₂ ∪ R₁) → ℂ) γ.target) }
          have hv : eVariationOn γ' univ = eVariationOn γ univ := by
            rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]; rfl
          rw [← hv]; exact Path.intrinsicEDist_le_eVariationOn γ'
      refine ⟨g, by rwa [union_comm], PolygonDecomp.forallLeaves_split_iff.mpr ⟨hl1, hl2⟩,
        ?_, ?_, ?_⟩
      · intro x hx p hp
        rw [← hcomm (Or.inr (d₂.segInLeaf_subset he₂ hp)) hx]
        exact hlb x hx.symm p hp
      · intro x hx
        obtain ⟨p, hp, γ, hvar, hfg⟩ := hatt x hx.symm
        let γ' : Path (⟨p, Or.inr (d₂.segInLeaf_subset he₂ hp)⟩ : ↑(R₁ ∪ R₂)) ⟨x, hx⟩ :=
          { toFun := fun t ↦ ⟨(γ t : ℂ), (γ t).2.symm⟩
            continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk _
            source' := Subtype.ext (congrArg (Subtype.val : ↑(R₂ ∪ R₁) → ℂ) γ.source)
            target' := Subtype.ext (congrArg (Subtype.val : ↑(R₂ ∪ R₁) → ℂ) γ.target) }
        have hv : eVariationOn γ' univ = eVariationOn γ univ := by
          rw [TauCeti.eVariationOn_subtypeVal_comp, TauCeti.eVariationOn_subtypeVal_comp]; rfl
        exact ⟨p, hp, γ', hvar.trans hv.symm, hfg⟩
      · intro x hx y hy
        rw [← hcomm hx hy]
        exact hlip x hx.symm y hy.symm

/-- From any anchor `s ∈ R` of a triangulation tree `d`, `x ↦ (intrinsicEDist s x).toReal` is
continuous on `R`, convex on every leaf triangle of `d`, finite everywhere, and attained by an
exact geodesic path in `R`. -/
theorem geodesic_properties_of_decomp {R : Set ℂ} {m : ℕ} (d : PolygonDecomp R m)
    (hch : d.ChordInLeaves) {s : ℂ} (hs : s ∈ R) :
    ∃ g : ℂ → ℝ,
      ContinuousOn g R ∧
      d.ForallLeaves (fun T ↦ ConvexOn ℝ T g) ∧
      (∀ x (hx : x ∈ R), 0 ≤ g x ∧
        TauCeti.intrinsicEDist (⟨s, hs⟩ : R) ⟨x, hx⟩ = ENNReal.ofReal (g x)) ∧
      (∀ x (hx : x ∈ R), ∃ γ : Path (⟨s, hs⟩ : R) ⟨x, hx⟩,
        eVariationOn γ univ = TauCeti.intrinsicEDist (⟨s, hs⟩ : R) ⟨x, hx⟩) := by
  have hseg : d.SegInLeaf s s := d.mem_segInLeaf_self hs
  obtain ⟨g, hcont, hleaves, hlb, hatt, _⟩ :=
    exists_geodesic_wavefront d hch hseg (f := fun _ ↦ 0) continuousOn_const
      (convexOn_const 0 (convex_segment s s))
  refine ⟨g, hcont, hleaves, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨p, hp, γ, hvar, hfg⟩ := hatt x hx
    have hps : p = s := by simpa [segment_same] using hp
    let γ' : Path (⟨s, hs⟩ : R) ⟨x, hx⟩ :=
      { toFun := γ
        continuous_toFun := γ.continuous
        source' := γ.source.trans (Subtype.ext hps)
        target' := γ.target }
    have hvar' : eVariationOn γ' univ = ENNReal.ofReal (g x) := by
      have : eVariationOn γ' univ = eVariationOn γ univ := rfl
      rw [this, ← hvar]; simp
    have hle1 : ENNReal.ofReal (g x) ≤ TauCeti.intrinsicEDist (⟨s, hs⟩ : R) ⟨x, hx⟩ := by
      simpa using hlb x hx s (left_mem_segment ℝ s s)
    have hle2 : TauCeti.intrinsicEDist (⟨s, hs⟩ : R) ⟨x, hx⟩ ≤ ENNReal.ofReal (g x) := by
      rw [← hvar']; exact Path.intrinsicEDist_le_eVariationOn γ'
    exact ⟨hfg, le_antisymm hle2 hle1⟩
  · obtain ⟨p, hp, γ, hvar, _⟩ := hatt x hx
    have hps : p = s := by simpa [segment_same] using hp
    let γ' : Path (⟨s, hs⟩ : R) ⟨x, hx⟩ :=
      { toFun := γ
        continuous_toFun := γ.continuous
        source' := γ.source.trans (Subtype.ext hps)
        target' := γ.target }
    have hvar' : eVariationOn γ' univ = ENNReal.ofReal (g x) := by
      have : eVariationOn γ' univ = eVariationOn γ univ := rfl
      rw [this, ← hvar]; simp
    have hle1 : ENNReal.ofReal (g x) ≤ TauCeti.intrinsicEDist (⟨s, hs⟩ : R) ⟨x, hx⟩ := by
      simpa using hlb x hx s (left_mem_segment ℝ s s)
    exact ⟨γ', le_antisymm (hvar'.symm ▸ Path.intrinsicEDist_le_eVariationOn γ' |> fun _ ↦
      hvar'.trans_le hle1) (Path.intrinsicEDist_le_eVariationOn γ')⟩

/-- **Existence of Exact Geodesic Paths in Simple Polygons**: any two points `x, y ∈ P` are joined
by a continuous path in `P` whose length equals `TauCeti.intrinsicEDist x y` (and is finite). -/
theorem exists_geodesic_path (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {x y : ℂ} (hx : x ∈ polygonRegion P) (hy : y ∈ polygonRegion P) :
    ∃ γ : Path (⟨x, hx⟩ : polygonRegion P) ⟨y, hy⟩,
      eVariationOn γ univ = TauCeti.intrinsicEDist (⟨x, hx⟩ : polygonRegion P) ⟨y, hy⟩ ∧
      eVariationOn γ univ < ⊤ := by
  obtain ⟨d, hch, _⟩ := exists_polygonDecomp P
  obtain ⟨g, _, _, hval, hpath⟩ := geodesic_properties_of_decomp d hch hx
  obtain ⟨γ, hγ⟩ := hpath y hy
  refine ⟨γ, hγ, ?_⟩
  rw [hγ, (hval y hy).2]
  exact ENNReal.ofReal_lt_top

/-- The intrinsic distance function from a fixed anchor `s ∈ P` is continuous on `polygonRegion P`.
-/
theorem continuous_intrinsicEDist_toReal (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) :
    Continuous (fun x : ↥(polygonRegion P) ↦
      (TauCeti.intrinsicEDist (⟨s, hs⟩ : polygonRegion P) x).toReal) := by
  obtain ⟨d, hch, _⟩ := exists_polygonDecomp P
  obtain ⟨g, hcont, _, hval, _⟩ := geodesic_properties_of_decomp d hch hs
  have hcont_sub : Continuous (fun x : ↥(polygonRegion P) ↦ g x.1) :=
    hcont.comp_continuous continuous_subtype_val fun x ↦ x.2
  refine hcont_sub.congr fun x ↦ ?_
  rw [(hval x.1 x.2).2, ENNReal.toReal_ofReal (hval x.1 x.2).1]

/-- Every geodesic disk `geodesicDisk s hs r` in a simple polygon is compact. -/
theorem isCompact_geodesicDisk (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) (r : ℝ) :
    IsCompact (geodesicDisk s hs r) := by
  obtain ⟨d, hch, _⟩ := exists_polygonDecomp P
  obtain ⟨g, hcont, _, hval, _⟩ := geodesic_properties_of_decomp d hch hs
  have heq : geodesicDisk s hs r = polygonRegion P ∩ { x | g x ≤ max r 0 } := by
    ext x; simp only [mem_geodesicDisk_iff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hle⟩
      refine ⟨hx, ?_⟩
      rw [(hval x hx).2] at hle
      by_cases hr : 0 ≤ r
      · rw [max_eq_left hr]; exact (ENNReal.ofReal_le_ofReal_iff hr).mp hle
      · rw [max_eq_right (le_of_not_ge hr)]
        rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hr)] at hle
        exact ENNReal.ofReal_eq_zero.mp (le_antisymm hle bot_le)
    · rintro ⟨hx, hle⟩
      refine ⟨hx, ?_⟩
      rw [(hval x hx).2]
      by_cases hr : 0 ≤ r
      · rw [max_eq_left hr] at hle; exact ENNReal.ofReal_le_ofReal hle
      · rw [max_eq_right (le_of_not_ge hr)] at hle
        rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hr), ENNReal.ofReal_eq_zero.mpr hle]
  rw [heq]
  have hcl : IsClosed (polygonRegion P ∩ { x | g x ≤ max r 0 }) :=
    hcont.preimage_isClosed_of_isClosed (isClosed_polygonRegion P) isClosed_Iic
  exact (isCompact_polygonRegion P).of_isClosed_subset hcl inter_subset_left

/-- On every leaf triangle `T` of a triangulation `d` of `P`, `geodesicDisk s hs r ∩ T` is
convex (and compact). -/
theorem convex_geodesicDisk_inter_leaf {P : SimplePolygon ℝ ℂ}
    {d : PolygonDecomp (polygonRegion P) (P.numVertices - 2)} (hch : d.ChordInLeaves)
    {s : ℂ} (hs : s ∈ polygonRegion P) (r : ℝ) :
    d.ForallLeaves (fun T ↦ Convex ℝ (geodesicDisk s hs r ∩ T)) := by
  obtain ⟨g, _, hleaves, hval, _⟩ := geodesic_properties_of_decomp d hch hs
  suffices h : ∀ {R : Set ℂ} {m : ℕ} (d' : PolygonDecomp R m),
      R ⊆ polygonRegion P → d'.ForallLeaves (fun T ↦ ConvexOn ℝ T g) →
      d'.ForallLeaves (fun T ↦ Convex ℝ (geodesicDisk s hs r ∩ T)) from
    h d Subset.rfl hleaves
  intro R m d' hsub hfl
  induction d' with
  | leaf a b c _ =>
    rw [PolygonDecomp.forallLeaves_leaf_iff] at hfl ⊢
    intro x ⟨hxD, hxT⟩ y ⟨hyD, hyT⟩ u v hu hv huv
    have hxP : x ∈ polygonRegion P := hsub hxT
    have hyP : y ∈ polygonRegion P := hsub hyT
    have hxyT : u • x + v • y ∈ convexHull ℝ ({a, b, c} : Set ℂ) :=
      (convex_convexHull ℝ _) hxT hyT hu hv huv
    have hxyP : u • x + v • y ∈ polygonRegion P := hsub hxyT
    refine ⟨?_, hxyT⟩
    rw [mem_geodesicDisk_iff] at hxD hyD ⊢
    refine ⟨hxyP, ?_⟩
    rw [(hval _ hxyP).2]
    have hgx : g x ≤ max r 0 := by
      have h1 := hxD.2; rw [(hval x hxP).2] at h1
      by_cases hr : 0 ≤ r
      · rw [max_eq_left hr]; exact (ENNReal.ofReal_le_ofReal_iff hr).mp h1
      · rw [max_eq_right (le_of_not_ge hr)]
        rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hr)] at h1
        exact ENNReal.ofReal_eq_zero.mp (le_antisymm h1 bot_le)
    have hgy : g y ≤ max r 0 := by
      have h1 := hyD.2; rw [(hval y hyP).2] at h1
      by_cases hr : 0 ≤ r
      · rw [max_eq_left hr]; exact (ENNReal.ofReal_le_ofReal_iff hr).mp h1
      · rw [max_eq_right (le_of_not_ge hr)]
        rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hr)] at h1
        exact ENNReal.ofReal_eq_zero.mp (le_antisymm h1 bot_le)
    have hle : g (u • x + v • y) ≤ max r 0 := by
      have hc := hfl.2 hxT hyT hu hv huv
      simp only [smul_eq_mul] at hc
      have h1 := mul_le_mul_of_nonneg_left hgx hu
      have h2 := mul_le_mul_of_nonneg_left hgy hv
      have h3 : u * max r 0 + v * max r 0 = max r 0 := by rw [← add_mul, huv, one_mul]
      linarith
    by_cases hr : 0 ≤ r
    · rw [max_eq_left hr] at hle; exact ENNReal.ofReal_le_ofReal hle
    · rw [max_eq_right (le_of_not_ge hr)] at hle
      rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hr), ENNReal.ofReal_eq_zero.mpr hle]
  | split _ _ _ _ _ _ _ ih1 ih2 =>
    rw [PolygonDecomp.forallLeaves_split_iff] at hfl ⊢
    exact ⟨ih1 (subset_union_left.trans hsub) hfl.1, ih2 (subset_union_right.trans hsub) hfl.2⟩

/-- In a simple polygon, the visibility relation `{(x, y) ∈ P × P | Sees P x y}` is closed. -/
theorem isClosed_sees_set (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    IsClosed { p : ℂ × ℂ | Sees (polygonRegion P) p.1 p.2 } := by
  have heq : { p : ℂ × ℂ | Sees (polygonRegion P) p.1 p.2 } =
      (polygonRegion P ×ˢ polygonRegion P) ∩
        ⋂ t : I, { p : ℂ × ℂ | (1 - (t : ℝ)) • p.1 + (t : ℝ) • p.2 ∈ polygonRegion P } := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, sees_iff, mem_inter_iff, mem_prod, mem_iInter]
    constructor
    · rintro ⟨hx, hy, hseg⟩
      exact ⟨⟨hx, hy⟩, fun t ↦ hseg ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1,
        by ring, rfl⟩⟩
    · rintro ⟨⟨hx, hy⟩, hseg⟩
      refine ⟨hx, hy, ?_⟩
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have h1 : 1 - b = a := by linarith
      have ht := hseg ⟨b, hb, by linarith⟩
      simpa [h1] using ht
  rw [heq]
  refine ((isClosed_polygonRegion P).prod (isClosed_polygonRegion P)).inter
    (isClosed_iInter fun t ↦ (isClosed_polygonRegion P).preimage ?_)
  fun_prop

/-- The visibility region `visibilityRegion (polygonRegion P) K` of any compact set `K` is
compact (and hence closed and measurable). -/
theorem isCompact_visibilityRegion (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {K : Set ℂ} (hK : IsCompact K) :
    IsCompact (visibilityRegion (polygonRegion P) K) := by
  let S : Set (ℂ × ℂ) := (K ×ˢ polygonRegion P) ∩ { p | Sees (polygonRegion P) p.1 p.2 }
  have hS_comp : IsCompact S :=
    (hK.prod (isCompact_polygonRegion P)).of_isClosed_subset
      ((hK.isClosed.prod (isClosed_polygonRegion P)).inter (isClosed_sees_set P))
      inter_subset_left
  have himg : Prod.snd '' S = visibilityRegion (polygonRegion P) K := by
    ext y; simp only [mem_image, S, mem_inter_iff, mem_prod, mem_ofPred_eq,
      mem_visibilityRegion_iff]
    constructor
    · rintro ⟨⟨x, y'⟩, ⟨⟨hxK, _⟩, hsees⟩, rfl⟩; exact ⟨x, hxK, hsees⟩
    · rintro ⟨x, hxK, hsees⟩; exact ⟨(x, y), ⟨⟨hxK, (sees_iff.mp hsees).2.1⟩, hsees⟩, rfl⟩
  rw [← himg]
  exact hS_comp.image continuous_snd

/-- Every point in a simple polygon is at bounded finite geodesic distance from `s`. -/
theorem exists_geodesicDisk_eq_polygonRegion (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    {s : ℂ} (hs : s ∈ polygonRegion P) :
    ∃ R : ℝ, 0 ≤ R ∧ geodesicDisk s hs R = polygonRegion P := by
  obtain ⟨d, hch, _⟩ := exists_polygonDecomp P
  obtain ⟨g, hcont, _, hval, _⟩ := geodesic_properties_of_decomp d hch hs
  obtain ⟨xM, hxM, hmax⟩ := (isCompact_polygonRegion P).exists_isMaxOn ⟨s, hs⟩ hcont
  refine ⟨g xM, (hval xM hxM).1, ?_⟩
  ext x; simp only [mem_geodesicDisk_iff]
  constructor
  · exact fun h ↦ h.1
  · intro hx
    exact ⟨hx, by rw [(hval x hx).2]; exact ENNReal.ofReal_le_ofReal (hmax hx)⟩

/-- **Right-Continuity of Quota Visibility at `r_min`**: for every area quota `A ≤ polygonArea P`,
the geodesic disk of radius `r_min = minQuotaRadius s hs A` sees at least area `A`. -/
theorem volume_visibilityRegion_geodesicDisk_minQuotaRadius (P : SimplePolygon ℝ ℂ)
    [NeZero P.numVertices] {s : ℂ} (hs : s ∈ polygonRegion P) {A : ℝ≥0∞}
    (hA : A ≤ polygonArea P) :
    A ≤ volume (visibilityRegion (polygonRegion P)
      (geodesicDisk s hs (minQuotaRadius s hs A))) := by
  let S : Set ℝ := { r : ℝ | 0 ≤ r ∧
    A ≤ volume (visibilityRegion (polygonRegion P) (geodesicDisk s hs r)) }
  have hS_ne : S.Nonempty := by
    obtain ⟨R, hR0, hReq⟩ := exists_geodesicDisk_eq_polygonRegion P hs
    refine ⟨R, hR0, ?_⟩
    rw [hReq]
    have hVeq : visibilityRegion (polygonRegion P) (polygonRegion P) = polygonRegion P := by
      ext y; simp only [mem_visibilityRegion_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ (sees_iff.mp h).2.1, fun hy ↦ ⟨y, hy, sees_self hy⟩⟩
    rw [hVeq, ← polygonArea_eq_volume]
    exact hA
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1⟩
  let r₀ : ℝ := minQuotaRadius s hs A
  have hr₀_eq : r₀ = sInf S := minQuotaRadius_eq_sInf s hs A
  have hpick : ∀ k : ℕ, ∃ r ∈ S, r < r₀ + 1 / (k + 1 : ℝ) := fun k ↦ by
    rw [hr₀_eq]
    exact Real.lt_sInf_add_pos hS_ne (by positivity)
  choose rseq hrseq_S hrseq_lt using hpick
  let hne_rng : ∀ k : ℕ, (Finset.range (k + 1)).Nonempty := fun k ↦
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩
  let ρ : ℕ → ℝ := fun k ↦ (Finset.range (k + 1)).inf' (hne_rng k) rseq
  have hρ_S : ∀ k : ℕ, ρ k ∈ S := fun k ↦ by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' (hne_rng k) rseq
    dsimp only [ρ]; rw [hj]; exact hrseq_S j
  have hρ_anti : Antitone ρ := fun a b hab ↦
    Finset.inf'_mono rseq (Finset.range_mono (Nat.add_le_add_right hab 1)) _
  have hρ_ge : ∀ k : ℕ, r₀ ≤ ρ k := fun k ↦ hr₀_eq ▸ csInf_le hS_bdd (hρ_S k)
  have hρ_le : ∀ k : ℕ, ρ k < r₀ + 1 / (k + 1 : ℝ) := fun k ↦
    lt_of_le_of_lt (Finset.inf'_le rseq (Finset.mem_range.mpr (Nat.lt_succ_self k))) (hrseq_lt k)
  have hρ_tendsto : Tendsto ρ atTop (𝓝 r₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hρ_ge
      (fun k ↦ (hρ_le k).le)
    have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa using (tendsto_const_nhds (x := r₀)).add hdiv
  let V : ℕ → Set ℂ := fun k ↦ visibilityRegion (polygonRegion P) (geodesicDisk s hs (ρ k))
  have hV_anti : Antitone V := fun a b hab ↦
    visibilityRegion_mono (geodesicDisk_mono (hρ_anti hab))
  have hV_inter : (⋂ k, V k) =
      visibilityRegion (polygonRegion P) (geodesicDisk s hs r₀) := by
    ext y; simp only [V, mem_iInter, mem_visibilityRegion_iff]; constructor
    · intro hy
      let K : ℕ → Set ℂ := fun k ↦
        geodesicDisk s hs (ρ k) ∩ { x | Sees (polygonRegion P) x y }
      have hK_ne : ∀ k, (K k).Nonempty := fun k ↦ by
        obtain ⟨x, hxD, hsees⟩ := hy k
        exact ⟨x, hxD, hsees⟩
      have hK_comp : ∀ k, IsCompact (K k) := fun k ↦
        (isCompact_geodesicDisk P hs (ρ k)).of_isClosed_subset
          ((isCompact_geodesicDisk P hs (ρ k)).isClosed.inter
            ((isClosed_sees_set P).preimage (continuous_id.prodMk continuous_const)))
          inter_subset_left
      have hK_anti : Antitone K := fun a b hab ↦
        inter_subset_inter_left _ (geodesicDisk_mono (hρ_anti hab))
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        K (fun k ↦ hK_anti (Nat.le_succ k)) hK_ne (hK_comp 0) (fun k ↦ (hK_comp k).isClosed)
      have hx0 : x ∈ K 0 := mem_iInter.mp hx 0
      have hxP : x ∈ polygonRegion P := (mem_geodesicDisk_iff.mp hx0.1).1
      have hsees : Sees (polygonRegion P) x y := hx0.2
      have hdist_le : TauCeti.intrinsicEDist (⟨s, hs⟩ : polygonRegion P) ⟨x, hxP⟩ ≤
          ENNReal.ofReal r₀ := by
        have htend : Tendsto (fun k ↦ ENNReal.ofReal (ρ k)) atTop (𝓝 (ENNReal.ofReal r₀)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hρ_tendsto
        exact ge_of_tendsto htend (Eventually.of_forall fun k ↦
          (mem_geodesicDisk_iff.mp (mem_iInter.mp hx k).1).2)
      exact ⟨x, mem_geodesicDisk_iff.mpr ⟨hxP, hdist_le⟩, hsees⟩
    · intro ⟨x, hxD, hsees⟩ k
      exact ⟨x, geodesicDisk_mono (hρ_ge k) hxD, hsees⟩
  have hV_meas : ∀ k, NullMeasurableSet (V k) volume := fun k ↦
    (isCompact_visibilityRegion P
      (isCompact_geodesicDisk P hs (ρ k))).isClosed.measurableSet.nullMeasurableSet
  have hV_fin : volume (V 0) ≠ ⊤ := by
    have hsub : V 0 ⊆ polygonRegion P := visibilityRegion_subset (polygonRegion P) _
    exact ne_top_of_le_ne_top (isCompact_polygonRegion P).measure_lt_top.ne (measure_mono hsub)
  rw [← hV_inter, hV_anti.measure_iInter hV_meas ⟨0, hV_fin⟩]
  exact le_iInf fun k ↦ (hρ_S k).2

end

end Papers.arxiv_2405_21034
