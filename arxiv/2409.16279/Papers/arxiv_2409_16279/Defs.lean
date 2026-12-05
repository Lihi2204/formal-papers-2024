module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.PursuitGame
public import PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber
public import PaperLib.Topology.JordanCurve.ArcCrossing
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic

import PaperLib.Topology.Path.Arc

/-!
# Foundational Definitions for 1-Planar Graphs and Kite Planarisations

Core definitions and foundational API for Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari,
and Karthik Murali, *On 1-Planar Graphs with Bounded Cop-Number* (`arXiv:2409.16279`), formalized
under standard Lean axioms directly on canonical `SimpleGraph`, `SimpleGraph.IsGoodDrawing`,
`SimpleGraph.IsPlanarDrawing`, and `TauCeti.CurveSeparates` carriers.

## Main declarations

- Local transverse crossings and 1-planar drawings:
  `HasTransverseCrossingAt`, `HasTransverseCrossingAt.swap`, `HasTransverseCrossingAt.symm_left`,
  `HasTransverseCrossingAt.symm_right`, `HasTransverseCrossingAt.mono`,
  `HasTransverseCrossingAt.comap`, `IsOnePlanarDrawing`, `IsOnePlanarDrawing.isGoodDrawing`,
  `IsOnePlanarDrawing.isSimpleDrawing`, `IsOnePlanarDrawing.mono`, `IsOnePlanarDrawing.comap`,
  `IsOnePlanarDrawing.induce`, `IsOnePlanarDrawing.comap_copy`,
  `IsOnePlanarDrawing.hasTransverseCrossingAt_symm_left`,
  `IsOnePlanarDrawing.hasTransverseCrossingAt_symm_right`,
  `IsOnePlanarDrawing.hasTransverseCrossingAt_of_pair_eq`,
  `IsPlanarDrawing.isOnePlanarDrawing`, `IsOnePlanar`.
- Consecutive endpoints, $\times$-crossings, and the graph class $\hat{\mathcal{G}}$:
  `HasConsecutiveEdge`, `IsXCrossing`, `xCrossingCount`, `IsXCrossingFreeOnePlanarDrawing`,
  `InGHat`, `HasAtMostGammaXCrossings`, `InGHat.hasAtMostGammaXCrossings_zero`,
  `hasAtMostGammaXCrossings_zero_iff_inGHat`, `InGHat.isOnePlanar`,
  `IsTopologicallyPlanar.inGHat`.
- Planarisation carrier with optional uncrossed kite edges:
  `CrossingQuad`, `CrossingQuad.endpoints`, `CrossingQuad.IsConsecutive`,
  `CrossingQuad.IsOpposite`, `CrossingQuad.edgePair`, `ExitsBallAt`, `PlanarizedOnePlane`,
  `PlanarizedOnePlane.finite_C`, `PlanarizedOnePlane.finite_sum`,
  `PlanarizedOnePlane.HasKiteEdge`, `PlanarizedOnePlane.HasAllKiteEdges`,
  `PlanarizedOnePlane.ofIsPlanarDrawing`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16279

open Function Set SimpleGraph
open scoped unitInterval

/-! ### 1. Local Transverse Crossings and 1-Planar Drawings -/

section OnePlanarDrawings

variable {V W : Type*}

/-- Local transverse crossing condition at `c : ℂ` for two edges `h₁ : G.Adj u₁ v₁` and
`h₂ : G.Adj u₂ v₂` in a topological drawing `(ν, γ)`: there is a small radius `ε > 0` whose closed
ball isolates `c` from all placed vertices and all other edge traces, intersects each of `γ h₁` and
`γ h₂` in a single open subarc, and meets `γ h₁` and `γ h₂` on `Metric.sphere c ε` in four points
that alternate around the circle. -/
def HasTransverseCrossingAt (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (c : ℂ) : Prop :=
  ∃ (t₁ t₂ : I) (ε : ℝ) (s₁l s₁r s₂l s₂r : I),
    0 < ε ∧ 0 < s₁l ∧ s₁l < t₁ ∧ t₁ < s₁r ∧ s₁r < 1 ∧
    0 < s₂l ∧ s₂l < t₂ ∧ t₂ < s₂r ∧ s₂r < 1 ∧ γ h₁ t₁ = c ∧ γ h₂ t₂ = c ∧
    (∀ t : I, t ∈ Ioo s₁l s₁r ↔ γ h₁ t ∈ Metric.ball c ε) ∧
    γ h₁ s₁l ∈ Metric.sphere c ε ∧ γ h₁ s₁r ∈ Metric.sphere c ε ∧
    (∀ t : I, t ∉ Icc s₁l s₁r → γ h₁ t ∉ Metric.closedBall c ε) ∧
    (∀ t : I, t ∈ Ioo s₂l s₂r ↔ γ h₂ t ∈ Metric.ball c ε) ∧
    γ h₂ s₂l ∈ Metric.sphere c ε ∧ γ h₂ s₂r ∈ Metric.sphere c ε ∧
    (∀ t : I, t ∉ Icc s₂l s₂r → γ h₂ t ∉ Metric.closedBall c ε) ∧
    (∀ w : V, ν w ∉ Metric.closedBall c ε) ∧
    (∀ ⦃u' v' : V⦄ (h' : G.Adj u' v'), s(u', v') ≠ s(u₁, v₁) → s(u', v') ≠ s(u₂, v₂) →
      Disjoint (range (γ h')) (Metric.closedBall c ε)) ∧
    TauCeti.CurveSeparates (Metric.sphere c ε) (γ h₁ s₁l) (γ h₁ s₁r) (γ h₂ s₂l) (γ h₂ s₂r)

theorem hasTransverseCrossingAt_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (c : ℂ) :
    HasTransverseCrossingAt G ν γ h₁ h₂ c =
      (∃ (t₁ t₂ : I) (ε : ℝ) (s₁l s₁r s₂l s₂r : I),
        0 < ε ∧ 0 < s₁l ∧ s₁l < t₁ ∧ t₁ < s₁r ∧ s₁r < 1 ∧
        0 < s₂l ∧ s₂l < t₂ ∧ t₂ < s₂r ∧ s₂r < 1 ∧ γ h₁ t₁ = c ∧ γ h₂ t₂ = c ∧
        (∀ t : I, t ∈ Ioo s₁l s₁r ↔ γ h₁ t ∈ Metric.ball c ε) ∧
        γ h₁ s₁l ∈ Metric.sphere c ε ∧ γ h₁ s₁r ∈ Metric.sphere c ε ∧
        (∀ t : I, t ∉ Icc s₁l s₁r → γ h₁ t ∉ Metric.closedBall c ε) ∧
        (∀ t : I, t ∈ Ioo s₂l s₂r ↔ γ h₂ t ∈ Metric.ball c ε) ∧
        γ h₂ s₂l ∈ Metric.sphere c ε ∧ γ h₂ s₂r ∈ Metric.sphere c ε ∧
        (∀ t : I, t ∉ Icc s₂l s₂r → γ h₂ t ∉ Metric.closedBall c ε) ∧
        (∀ w : V, ν w ∉ Metric.closedBall c ε) ∧
        (∀ ⦃u' v' : V⦄ (h' : G.Adj u' v'), s(u', v') ≠ s(u₁, v₁) → s(u', v') ≠ s(u₂, v₂) →
          Disjoint (range (γ h')) (Metric.closedBall c ε)) ∧
        TauCeti.CurveSeparates (Metric.sphere c ε) (γ h₁ s₁l) (γ h₁ s₁r) (γ h₂ s₂l) (γ h₂ s₂r)) :=
  rfl

@[grind =]
theorem hasTransverseCrossingAt_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {u₁ v₁ u₂ v₂ : V} {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} {c : ℂ} :
    HasTransverseCrossingAt G ν γ h₁ h₂ c ↔
      ∃ (t₁ t₂ : I) (ε : ℝ) (s₁l s₁r s₂l s₂r : I),
        0 < ε ∧ 0 < s₁l ∧ s₁l < t₁ ∧ t₁ < s₁r ∧ s₁r < 1 ∧
        0 < s₂l ∧ s₂l < t₂ ∧ t₂ < s₂r ∧ s₂r < 1 ∧ γ h₁ t₁ = c ∧ γ h₂ t₂ = c ∧
        (∀ t : I, t ∈ Ioo s₁l s₁r ↔ γ h₁ t ∈ Metric.ball c ε) ∧
        γ h₁ s₁l ∈ Metric.sphere c ε ∧ γ h₁ s₁r ∈ Metric.sphere c ε ∧
        (∀ t : I, t ∉ Icc s₁l s₁r → γ h₁ t ∉ Metric.closedBall c ε) ∧
        (∀ t : I, t ∈ Ioo s₂l s₂r ↔ γ h₂ t ∈ Metric.ball c ε) ∧
        γ h₂ s₂l ∈ Metric.sphere c ε ∧ γ h₂ s₂r ∈ Metric.sphere c ε ∧
        (∀ t : I, t ∉ Icc s₂l s₂r → γ h₂ t ∉ Metric.closedBall c ε) ∧
        (∀ w : V, ν w ∉ Metric.closedBall c ε) ∧
        (∀ ⦃u' v' : V⦄ (h' : G.Adj u' v'), s(u', v') ≠ s(u₁, v₁) → s(u', v') ≠ s(u₂, v₂) →
          Disjoint (range (γ h')) (Metric.closedBall c ε)) ∧
        TauCeti.CurveSeparates (Metric.sphere c ε) (γ h₁ s₁l) (γ h₁ s₁r) (γ h₂ s₂l) (γ h₂ s₂r) :=
  Iff.rfl

private lemma exists_strictAnti_reparam_of_range_eq {x y : ℂ} {α : _root_.Path x y}
    {β : _root_.Path y x} (hα : Injective α) (hβ : Injective β) (hrange : range β = range α) :
    ∃ ψ : I ≃ₜ I, StrictAnti ψ ∧ ψ 0 = 1 ∧ ψ 1 = 0 ∧ ∀ t : I, β (ψ t) = α t := by
  have hα' : Injective α.symm := (_root_.Path.injective_symm_iff α).mpr hα
  have hrange' : range α.symm = range β := by rw [_root_.Path.symm_range, hrange]
  let φ : I ≃ₜ I := _root_.Path.arcReparamHomeomorph hα' hβ hrange'
  have hφ_mono : StrictMono φ := _root_.Path.strictMono_arcReparamHomeomorph hα' hβ hrange'
  have hφ_symm_mono : StrictMono φ.symm := fun a b hab ↦ by
    by_contra hle
    exact not_lt_of_ge (hφ_mono.monotone (not_lt.mp hle))
      (by simpa [φ.apply_symm_apply] using hab)
  let σH : I ≃ₜ I :=
    { toFun := unitInterval.symm, invFun := unitInterval.symm
      left_inv := unitInterval.symm_symm, right_inv := unitInterval.symm_symm
      continuous_toFun := unitInterval.continuous_symm
      continuous_invFun := unitInterval.continuous_symm }
  let ψ : I ≃ₜ I := σH.trans φ.symm
  refine ⟨ψ, hφ_symm_mono.comp_strictAnti unitInterval.strictAnti_symm, ?_, ?_, ?_⟩
  · change φ.symm (σ (0 : I)) = 1
    rw [unitInterval.symm_zero, φ.symm_apply_eq]
    exact (_root_.Path.arcReparamHomeomorph_one hα' hβ hrange').symm
  · change φ.symm (σ (1 : I)) = 0
    rw [unitInterval.symm_one, φ.symm_apply_eq]
    exact (_root_.Path.arcReparamHomeomorph_zero hα' hβ hrange').symm
  · intro t
    have h1 := _root_.Path.apply_arcReparamHomeomorph hα' hβ hrange' (ψ t)
    have h2 : φ (ψ t) = σ t := φ.apply_symm_apply (σ t)
    rw [h2, _root_.Path.symm_apply, Function.comp_apply, unitInterval.symm_symm] at h1
    exact h1.symm

/-- `HasTransverseCrossingAt` is symmetric in the two crossing edges. -/
theorem HasTransverseCrossingAt.swap {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {u₁ v₁ u₂ v₂ : V} {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} {c : ℂ}
    (h : HasTransverseCrossingAt G ν γ h₁ h₂ c) :
    HasTransverseCrossingAt G ν γ h₂ h₁ c := by
  obtain ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r, hs₂₁,
    ht₁, ht₂, hball₁, hsph₁l, hsph₁r, hout₁, hball₂, hsph₂l, hsph₂r, hout₂, hvert, hdisj, hsep⟩ := h
  exact ⟨t₂, t₁, ε, s₂l, s₂r, s₁l, s₁r, hε, hs₂₀, hs₂l, hs₂r, hs₂₁, hs₁₀, hs₁l, hs₁r, hs₁₁,
    ht₂, ht₁, hball₂, hsph₂l, hsph₂r, hout₂, hball₁, hsph₁l, hsph₁r, hout₁, hvert,
    fun _ _ h' hne₂ hne₁ ↦ hdisj h' hne₁ hne₂,
    ((TauCeti.isJordanCurve_sphere c hε).curveSeparates_comm).mp hsep⟩

/-- Reversing the orientation of the first crossing edge preserves `HasTransverseCrossingAt`
whenever both orientations are injective with equal ranges. -/
theorem HasTransverseCrossingAt.symm_left {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {u₁ v₁ u₂ v₂ : V} {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} {c : ℂ}
    (h : HasTransverseCrossingAt G ν γ h₁ h₂ c)
    (hinj₁ : Injective (γ h₁)) (hinj₁' : Injective (γ h₁.symm))
    (hrange : range (γ h₁.symm) = range (γ h₁)) :
    HasTransverseCrossingAt G ν γ h₁.symm h₂ c := by
  obtain ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r, hs₂₁,
    ht₁, ht₂, hball₁, hsph₁l, hsph₁r, hout₁, hball₂, hsph₂l, hsph₂r, hout₂, hvert, hdisj, hsep⟩ := h
  obtain ⟨ψ, hψ_anti, hψ0, hψ1, hψ_eq⟩ :=
    exists_strictAnti_reparam_of_range_eq hinj₁ hinj₁' hrange
  refine ⟨ψ t₁, t₂, ε, ψ s₁r, ψ s₁l, s₂l, s₂r, hε,
    hψ1 ▸ hψ_anti hs₁₁, hψ_anti hs₁r, hψ_anti hs₁l, hψ0 ▸ hψ_anti hs₁₀,
    hs₂₀, hs₂l, hs₂r, hs₂₁, (hψ_eq t₁).trans ht₁, ht₂, ?_,
    (hψ_eq s₁r).symm ▸ hsph₁r, (hψ_eq s₁l).symm ▸ hsph₁l, ?_,
    hball₂, hsph₂l, hsph₂r, hout₂, hvert,
    fun _ _ h' hne₁ hne₂ ↦ hdisj h' (by rwa [Sym2.eq_swap (a := v₁)] at hne₁) hne₂, ?_⟩
  · intro u
    set r : I := ψ.symm u
    have hru : ψ r = u := ψ.apply_symm_apply u
    rw [← hru, hψ_eq r, ← hball₁ r]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hψ_anti.lt_iff_gt.mp h2, hψ_anti.lt_iff_gt.mp h1⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hψ_anti h2, hψ_anti h1⟩⟩
  · intro u hu
    set r : I := ψ.symm u
    have hru : ψ r = u := ψ.apply_symm_apply u
    rw [← hru, hψ_eq r]
    exact hout₁ r fun hr ↦ hu (hru ▸ ⟨hψ_anti.antitone hr.2, hψ_anti.antitone hr.1⟩)
  · rw [hψ_eq s₁r, hψ_eq s₁l]
    exact (TauCeti.curveSeparates_swap_left (Metric.sphere c ε) _ _ _ _).mpr hsep

/-- Reversing the orientation of the second crossing edge preserves `HasTransverseCrossingAt`
whenever both orientations are injective with equal ranges. -/
theorem HasTransverseCrossingAt.symm_right {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {u₁ v₁ u₂ v₂ : V} {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} {c : ℂ}
    (h : HasTransverseCrossingAt G ν γ h₁ h₂ c)
    (hinj₂ : Injective (γ h₂)) (hinj₂' : Injective (γ h₂.symm))
    (hrange : range (γ h₂.symm) = range (γ h₂)) :
    HasTransverseCrossingAt G ν γ h₁ h₂.symm c :=
  (h.swap.symm_left hinj₂ hinj₂' hrange).swap

/-- Reversing the first crossing edge preserves `HasTransverseCrossingAt` in a good drawing. -/
theorem IsGoodDrawing.hasTransverseCrossingAt_symm_left {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {u₁ v₁ u₂ v₂ : V} {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} {c : ℂ}
    (h : HasTransverseCrossingAt G ν γ h₁ h₂ c) :
    HasTransverseCrossingAt G ν γ h₁.symm h₂ c :=
  h.symm_left (hD.injective_arc h₁) (hD.injective_arc h₁.symm) (hD.range_symm h₁)

/-- Reversing the second crossing edge preserves `HasTransverseCrossingAt` in a good drawing. -/
theorem IsGoodDrawing.hasTransverseCrossingAt_symm_right {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {u₁ v₁ u₂ v₂ : V} {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} {c : ℂ}
    (h : HasTransverseCrossingAt G ν γ h₁ h₂ c) :
    HasTransverseCrossingAt G ν γ h₁ h₂.symm c :=
  h.symm_right (hD.injective_arc h₂) (hD.injective_arc h₂.symm) (hD.range_symm h₂)

/-- Restricting a transverse crossing to a spanning subgraph `H ≤ G`. -/
theorem HasTransverseCrossingAt.mono {H G : SimpleGraph V} (hle : H ≤ G) {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {u₁ v₁ u₂ v₂ : V} {h₁ : H.Adj u₁ v₁} {h₂ : H.Adj u₂ v₂} {c : ℂ}
    (h : HasTransverseCrossingAt G ν γ (hle h₁) (hle h₂) c) :
    HasTransverseCrossingAt H ν (fun _ _ e ↦ γ (hle e)) h₁ h₂ c := by
  obtain ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r, hs₂₁,
    ht₁, ht₂, hball₁, hsph₁l, hsph₁r, hout₁, hball₂, hsph₂l, hsph₂r, hout₂, hvert, hdisj, hsep⟩ := h
  exact ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r, hs₂₁,
    ht₁, ht₂, hball₁, hsph₁l, hsph₁r, hout₁, hball₂, hsph₂l, hsph₂r, hout₂, hvert,
    fun _ _ h' hne₁ hne₂ ↦ hdisj (hle h') hne₁ hne₂, hsep⟩

private lemma sym2_map_ne_of_injective {f : W → V} (hf : Injective f) {a b c d : W}
    (hne : s(a, b) ≠ s(c, d)) : s(f a, f b) ≠ s(f c, f d) := by
  intro heq
  apply hne
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

/-- Pulling a transverse crossing back along an injective map `f : W → V`. -/
theorem HasTransverseCrossingAt.comap {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {f : W → V} (hf : Injective f)
    {u₁ v₁ u₂ v₂ : W} {h₁ : (G.comap f).Adj u₁ v₁} {h₂ : (G.comap f).Adj u₂ v₂} {c : ℂ}
    (h : HasTransverseCrossingAt G ν γ h₁ h₂ c) :
    HasTransverseCrossingAt (G.comap f) (ν ∘ f) (fun _ _ e ↦ γ e) h₁ h₂ c := by
  obtain ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r, hs₂₁,
    ht₁, ht₂, hball₁, hsph₁l, hsph₁r, hout₁, hball₂, hsph₂l, hsph₂r, hout₂, hvert, hdisj, hsep⟩ := h
  exact ⟨t₁, t₂, ε, s₁l, s₁r, s₂l, s₂r, hε, hs₁₀, hs₁l, hs₁r, hs₁₁, hs₂₀, hs₂l, hs₂r, hs₂₁,
    ht₁, ht₂, hball₁, hsph₁l, hsph₁r, hout₁, hball₂, hsph₂l, hsph₂r, hout₂,
    fun w ↦ hvert (f w),
    fun _ _ h' hne₁ hne₂ ↦
      hdisj h' (sym2_map_ne_of_injective hf hne₁) (sym2_map_ne_of_injective hf hne₂), hsep⟩

/-- A **1-planar topological drawing** of `G` in `ℂ` is a good drawing in which every edge crosses
at most one other edge at most one interior point, and every crossing is locally transverse. -/
def IsOnePlanarDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsGoodDrawing ν γ ∧
    (∀ ⦃u v u₁ v₁ u₂ v₂ : V⦄ (h : G.Adj u v) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {z₁ z₂ : ℂ},
      s(u, v) ≠ s(u₁, v₁) → s(u, v) ≠ s(u₂, v₂) →
      z₁ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₁ '' Ioo (0 : I) 1) →
      z₂ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) →
      s(u₁, v₁) = s(u₂, v₂) ∧ z₁ = z₂) ∧
    ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {c : ℂ},
      s(u₁, v₁) ≠ s(u₂, v₂) →
      c ∈ (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) →
      HasTransverseCrossingAt G ν γ h₁ h₂ c

theorem isOnePlanarDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsOnePlanarDrawing G ν γ =
      (G.IsGoodDrawing ν γ ∧
        (∀ ⦃u v u₁ v₁ u₂ v₂ : V⦄ (h : G.Adj u v) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {z₁ z₂ : ℂ},
          s(u, v) ≠ s(u₁, v₁) → s(u, v) ≠ s(u₂, v₂) →
          z₁ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₁ '' Ioo (0 : I) 1) →
          z₂ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) →
          s(u₁, v₁) = s(u₂, v₂) ∧ z₁ = z₂) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {c : ℂ},
          s(u₁, v₁) ≠ s(u₂, v₂) →
          c ∈ (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) →
          HasTransverseCrossingAt G ν γ h₁ h₂ c) := rfl

@[grind =]
theorem isOnePlanarDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsOnePlanarDrawing G ν γ ↔
      G.IsGoodDrawing ν γ ∧
        (∀ ⦃u v u₁ v₁ u₂ v₂ : V⦄ (h : G.Adj u v) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {z₁ z₂ : ℂ},
          s(u, v) ≠ s(u₁, v₁) → s(u, v) ≠ s(u₂, v₂) →
          z₁ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₁ '' Ioo (0 : I) 1) →
          z₂ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) →
          s(u₁, v₁) = s(u₂, v₂) ∧ z₁ = z₂) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {c : ℂ},
          s(u₁, v₁) ≠ s(u₂, v₂) →
          c ∈ (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) →
          HasTransverseCrossingAt G ν γ h₁ h₂ c := Iff.rfl

section OnePlanarDrawingAPI

variable {G : SimpleGraph V} {ν : V → ℂ}
  {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}

/-- Every 1-planar drawing is a good topological drawing. -/
theorem IsOnePlanarDrawing.isGoodDrawing (hD : IsOnePlanarDrawing G ν γ) :
    G.IsGoodDrawing ν γ := hD.1

/-- In a 1-planar drawing, each edge crosses at most one other edge and at most one point. -/
theorem IsOnePlanarDrawing.unique_crossing (hD : IsOnePlanarDrawing G ν γ)
    {u v u₁ v₁ u₂ v₂ : V} (h : G.Adj u v) (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {z₁ z₂ : ℂ}
    (hne₁ : s(u, v) ≠ s(u₁, v₁)) (hne₂ : s(u, v) ≠ s(u₂, v₂))
    (hz₁ : z₁ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₁ '' Ioo (0 : I) 1))
    (hz₂ : z₂ ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)) :
    s(u₁, v₁) = s(u₂, v₂) ∧ z₁ = z₂ :=
  hD.2.1 h h₁ h₂ hne₁ hne₂ hz₁ hz₂

/-- Every interior crossing in a 1-planar drawing is locally transverse. -/
theorem IsOnePlanarDrawing.transverse (hD : IsOnePlanarDrawing G ν γ)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) {c : ℂ}
    (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hc : c ∈ (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)) :
    HasTransverseCrossingAt G ν γ h₁ h₂ c :=
  hD.2.2 h₁ h₂ hne hc

/-- Reversing the first crossing edge preserves `HasTransverseCrossingAt` in a 1-planar drawing. -/
theorem IsOnePlanarDrawing.hasTransverseCrossingAt_symm_left (hD : IsOnePlanarDrawing G ν γ)
    {u₁ v₁ u₂ v₂ : V} {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} {c : ℂ}
    (h : HasTransverseCrossingAt G ν γ h₁ h₂ c) :
    HasTransverseCrossingAt G ν γ h₁.symm h₂ c :=
  IsGoodDrawing.hasTransverseCrossingAt_symm_left hD.isGoodDrawing h

/-- Reversing the second crossing edge preserves `HasTransverseCrossingAt` in a 1-planar
drawing. -/
theorem IsOnePlanarDrawing.hasTransverseCrossingAt_symm_right (hD : IsOnePlanarDrawing G ν γ)
    {u₁ v₁ u₂ v₂ : V} {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} {c : ℂ}
    (h : HasTransverseCrossingAt G ν γ h₁ h₂ c) :
    HasTransverseCrossingAt G ν γ h₁ h₂.symm c :=
  IsGoodDrawing.hasTransverseCrossingAt_symm_right hD.isGoodDrawing h

/-- In a 1-planar drawing, `HasTransverseCrossingAt` depends only on the unordered edge pair
(invariant under reversing either edge or swapping the two edges). -/
theorem IsOnePlanarDrawing.hasTransverseCrossingAt_of_pair_eq (hD : IsOnePlanarDrawing G ν γ)
    {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : V}
    {h₁ : G.Adj u₁ v₁} {h₂ : G.Adj u₂ v₂} (h₃ : G.Adj u₃ v₃) (h₄ : G.Adj u₄ v₄) {c : ℂ}
    (hp : s(s(u₁, v₁), s(u₂, v₂)) = s(s(u₃, v₃), s(u₄, v₄)))
    (h : HasTransverseCrossingAt G ν γ h₁ h₂ c) :
    HasTransverseCrossingAt G ν γ h₃ h₄ c := by
  rcases Sym2.eq_iff.mp hp with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact hD.hasTransverseCrossingAt_symm_right h
    · exact hD.hasTransverseCrossingAt_symm_left h
    · exact hD.hasTransverseCrossingAt_symm_right (hD.hasTransverseCrossingAt_symm_left h)
  · rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.swap
    · exact hD.hasTransverseCrossingAt_symm_left h.swap
    · exact hD.hasTransverseCrossingAt_symm_right h.swap
    · exact hD.hasTransverseCrossingAt_symm_right (hD.hasTransverseCrossingAt_symm_left h.swap)

/-- Distinct edges in a 1-planar drawing intersect in at most one interior point. -/
theorem IsOnePlanarDrawing.subsingleton_inter_image_Ioo (hD : IsOnePlanarDrawing G ν γ)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Subsingleton :=
  fun _ hz₁ _ hz₂ ↦ (hD.unique_crossing h₁ h₂ h₂ hne hne hz₁ hz₂).2

/-- Distinct crossing edge pairs in a 1-planar drawing have distinct crossing points. -/
theorem IsOnePlanarDrawing.edgePair_eq_of_mem_inter (hD : IsOnePlanarDrawing G ν γ)
    {u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃) (h₄ : G.Adj u₄ v₄) {c : ℂ}
    (hne₁₂ : s(u₁, v₁) ≠ s(u₂, v₂)) (hne₃₄ : s(u₃, v₃) ≠ s(u₄, v₄))
    (hc₁₂ : c ∈ (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1))
    (hc₃₄ : c ∈ (γ h₃ '' Ioo (0 : I) 1) ∩ (γ h₄ '' Ioo (0 : I) 1)) :
    s(s(u₁, v₁), s(u₂, v₂)) = s(s(u₃, v₃), s(u₄, v₄)) := by
  obtain ⟨_, _, ε, _, _, _, _, hε, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hdisj, _⟩ := hD.transverse h₁ h₂ hne₁₂ hc₁₂
  have hc_ball : c ∈ Metric.closedBall c ε := Metric.mem_closedBall_self hε.le
  have hmem : ∀ ⦃a b : V⦄ (hab : G.Adj a b), c ∈ γ hab '' Ioo (0 : I) 1 →
      s(a, b) = s(u₁, v₁) ∨ s(a, b) = s(u₂, v₂) := fun _ _ hab hcab ↦ by
    by_contra hnot
    push Not at hnot
    exact Set.disjoint_left.mp (hdisj hab hnot.1 hnot.2) (image_subset_range _ _ hcab) hc_ball
  rcases hmem h₃ hc₃₄.1 with h3 | h3 <;> rcases hmem h₄ hc₃₄.2 with h4 | h4
  · exact (hne₃₄ (h3.trans h4.symm)).elim
  · rw [h3, h4]
  · rw [h3, h4, Sym2.eq_swap]
  · exact (hne₃₄ (h3.trans h4.symm)).elim

/-- Every 1-planar drawing is a simple (general-position) topological drawing. -/
theorem IsOnePlanarDrawing.isSimpleDrawing (hD : IsOnePlanarDrawing G ν γ) :
    G.IsSimpleDrawing ν γ := by
  refine ⟨hD.isGoodDrawing,
    fun _ _ _ _ h₁ h₂ hne ↦ (hD.subsingleton_inter_image_Ioo h₁ h₂ hne).finite, ?_⟩
  intro _ _ _ _ _ _ h₁ h₂ h₃ h12 h13 h23
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
  exact h23 (hD.unique_crossing h₁ h₂ h₃ h12 h13 ⟨hz₁, hz₂⟩ ⟨hz₁, hz₃⟩).1

/-- Restricting a 1-planar drawing of `G` to a spanning subgraph `H ≤ G`. -/
theorem IsOnePlanarDrawing.mono {H : SimpleGraph V} (hle : H ≤ G)
    (hD : IsOnePlanarDrawing G ν γ) :
    IsOnePlanarDrawing H ν (fun _ _ h ↦ γ (hle h)) :=
  ⟨hD.isGoodDrawing.mono hle,
    fun _ _ _ _ _ _ h h₁ h₂ _ _ hne₁ hne₂ hz₁ hz₂ ↦
      hD.unique_crossing (hle h) (hle h₁) (hle h₂) hne₁ hne₂ hz₁ hz₂,
    fun _ _ _ _ h₁ h₂ _ hne hc ↦ (hD.transverse (hle h₁) (hle h₂) hne hc).mono hle⟩

/-- Pulling a 1-planar drawing of `G` back along an injective map `f : W → V`. -/
theorem IsOnePlanarDrawing.comap (hD : IsOnePlanarDrawing G ν γ) {f : W → V} (hf : Injective f) :
    IsOnePlanarDrawing (G.comap f) (ν ∘ f) (fun _ _ h ↦ γ h) := by
  refine ⟨hD.isGoodDrawing.comap hf, ?_, fun _ _ _ _ h₁ h₂ _ hne hc ↦
    (hD.transverse h₁ h₂ (sym2_map_ne_of_injective hf hne) hc).comap hf⟩
  intro _ _ _ _ _ _ h h₁ h₂ _ _ hne₁ hne₂ hz₁ hz₂
  obtain ⟨heq, hz⟩ := hD.unique_crossing h h₁ h₂
    (sym2_map_ne_of_injective hf hne₁) (sym2_map_ne_of_injective hf hne₂) hz₁ hz₂
  refine ⟨?_, hz⟩
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [hf ha, hf hb]
  · rw [hf ha, hf hb, Sym2.eq_swap]

/-- Restricting a 1-planar drawing of `G` to an induced subgraph `G.induce s`. -/
theorem IsOnePlanarDrawing.induce (hD : IsOnePlanarDrawing G ν γ) (s : Set V) :
    IsOnePlanarDrawing (G.induce s) (ν ∘ Subtype.val) (fun _ _ h ↦ γ h) :=
  hD.comap Subtype.val_injective

/-- Pulling a 1-planar drawing of `G` back along a subgraph copy `f : Copy H G`. -/
theorem IsOnePlanarDrawing.comap_copy {H : SimpleGraph W} (f : Copy H G)
    (hD : IsOnePlanarDrawing G ν γ) :
    IsOnePlanarDrawing H (ν ∘ f) (fun _ _ h ↦ γ (f.toHom.map_adj h)) :=
  (hD.comap f.injective).mono fun _ _ h ↦ f.toHom.map_adj h

/-- Every topological planar drawing is a 1-planar drawing. -/
theorem IsPlanarDrawing.isOnePlanarDrawing (hP : G.IsPlanarDrawing ν γ) :
    IsOnePlanarDrawing G ν γ :=
  ⟨hP.isGoodDrawing,
    fun _ _ _ _ _ _ h h₁ _ _ _ hne₁ _ hz₁ _ ↦
      (Set.disjoint_left.mp (hP.disjoint_image_Ioo h h₁ hne₁) hz₁.1 hz₁.2).elim,
    fun _ _ _ _ h₁ h₂ _ hne hc ↦
      (Set.disjoint_left.mp (hP.disjoint_image_Ioo h₁ h₂ hne) hc.1 hc.2).elim⟩

end OnePlanarDrawingAPI

/-- A simple graph `G` is **1-planar** if it admits a 1-planar topological drawing in `ℂ`. -/
def IsOnePlanar (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsOnePlanarDrawing G ν γ
theorem isOnePlanar_def (G : SimpleGraph V) :
    IsOnePlanar G =
      (∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsOnePlanarDrawing G ν γ) := rfl
@[simp, grind =]
theorem isOnePlanar_iff {G : SimpleGraph V} :
    IsOnePlanar G ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsOnePlanarDrawing G ν γ := Iff.rfl

/-- Every 1-planar drawing witnesses `IsOnePlanar`. -/
theorem IsOnePlanarDrawing.isOnePlanar {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : IsOnePlanarDrawing G ν γ) :
    IsOnePlanar G := ⟨ν, γ, hD⟩

/-- `IsOnePlanar` is hereditary under spanning subgraphs. -/
theorem IsOnePlanar.mono {H G : SimpleGraph V} (hle : H ≤ G) (hG : IsOnePlanar G) :
    IsOnePlanar H :=
  let ⟨_, _, hD⟩ := hG; (hD.mono hle).isOnePlanar

/-- `IsOnePlanar` is hereditary under induced subgraphs. -/
theorem IsOnePlanar.induce {G : SimpleGraph V} (hG : IsOnePlanar G) (s : Set V) :
    IsOnePlanar (G.induce s) :=
  let ⟨_, _, hD⟩ := hG; (hD.induce s).isOnePlanar

/-- Every topologically planar graph is 1-planar. -/
theorem IsTopologicallyPlanar.isOnePlanar {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) :
    IsOnePlanar G :=
  let ⟨_, _, hD⟩ := isTopologicallyPlanar_iff.mp hP
  (IsPlanarDrawing.isOnePlanarDrawing hD).isOnePlanar

end OnePlanarDrawings

/-! ### 2. Consecutive Endpoints, $\times$-Crossings, and the Class $\hat{\mathcal{G}}$ -/

section XCrossings

variable {V : Type*}

/-- An unordered pair of unordered vertex pairs `p = s(s(u₁, v₁), s(u₂, v₂))` has a **consecutive
edge** in `G` if at least one endpoint of the first pair is adjacent in `G` to an endpoint of the
second pair. -/
def HasConsecutiveEdge (G : SimpleGraph V) (p : Sym2 (Sym2 V)) : Prop :=
  ∃ u₁ v₁ u₂ v₂ : V, p = s(s(u₁, v₁), s(u₂, v₂)) ∧
    (G.Adj u₁ u₂ ∨ G.Adj u₁ v₂ ∨ G.Adj v₁ u₂ ∨ G.Adj v₁ v₂)
theorem hasConsecutiveEdge_def (G : SimpleGraph V) (p : Sym2 (Sym2 V)) :
    HasConsecutiveEdge G p =
      (∃ u₁ v₁ u₂ v₂ : V, p = s(s(u₁, v₁), s(u₂, v₂)) ∧
        (G.Adj u₁ u₂ ∨ G.Adj u₁ v₂ ∨ G.Adj v₁ u₂ ∨ G.Adj v₁ v₂)) := rfl
@[simp, grind =]
theorem hasConsecutiveEdge_iff {G : SimpleGraph V} {p : Sym2 (Sym2 V)} :
    HasConsecutiveEdge G p ↔
      ∃ u₁ v₁ u₂ v₂ : V, p = s(s(u₁, v₁), s(u₂, v₂)) ∧
        (G.Adj u₁ u₂ ∨ G.Adj u₁ v₂ ∨ G.Adj v₁ u₂ ∨ G.Adj v₁ v₂) := Iff.rfl

/-- Explicit characterization of `HasConsecutiveEdge` on an unordered pair of unordered pairs. -/
theorem hasConsecutiveEdge_mk_iff (G : SimpleGraph V) (u₁ v₁ u₂ v₂ : V) :
    HasConsecutiveEdge G s(s(u₁, v₁), s(u₂, v₂)) ↔
      G.Adj u₁ u₂ ∨ G.Adj u₁ v₂ ∨ G.Adj v₁ u₂ ∨ G.Adj v₁ v₂ := by
  refine ⟨?_, fun h ↦ ⟨u₁, v₁, u₂, v₂, rfl, h⟩⟩
  rintro ⟨a, b, c, d, hp, hadj⟩
  rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
  · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hadj with h | h | h | h <;> simp [h.symm]

/-- An unordered pair of edges `p` forms an **$\times$-crossing** in `(ν, γ)` when the two edges
cross and no edge of `G` connects two consecutive endpoints of `p`. -/
def IsXCrossing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (p : Sym2 (Sym2 V)) : Prop :=
  G.EdgePairCrosses ν γ p ∧ ¬ HasConsecutiveEdge G p
theorem isXCrossing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (p : Sym2 (Sym2 V)) :
    IsXCrossing G ν γ p = (G.EdgePairCrosses ν γ p ∧ ¬ HasConsecutiveEdge G p) := rfl
@[simp, grind =]
theorem isXCrossing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {p : Sym2 (Sym2 V)} :
    IsXCrossing G ν γ p ↔ G.EdgePairCrosses ν γ p ∧ ¬ HasConsecutiveEdge G p := Iff.rfl

/-- Number of $\times$-crossings in a topological drawing `(ν, γ)` of `G`. -/
noncomputable def xCrossingCount (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : ℕ :=
  {p : Sym2 (Sym2 V) | IsXCrossing G ν γ p}.ncard
theorem xCrossingCount_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    xCrossingCount G ν γ = {p : Sym2 (Sym2 V) | IsXCrossing G ν γ p}.ncard := rfl

/-- If a drawing has no $\times$-crossings, then `xCrossingCount = 0`. -/
theorem xCrossingCount_eq_zero_of_forall_not (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (hnone : ∀ p, ¬ IsXCrossing G ν γ p) :
    xCrossingCount G ν γ = 0 := by
  have hempty : {p : Sym2 (Sym2 V) | IsXCrossing G ν γ p} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr hnone
  rw [xCrossingCount, hempty, Set.ncard_empty]

/-- On a finite vertex type, `xCrossingCount = 0` iff no edge pair is an $\times$-crossing. -/
theorem xCrossingCount_eq_zero_iff [Finite V] (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    xCrossingCount G ν γ = 0 ↔ ∀ p, ¬ IsXCrossing G ν γ p := by
  refine ⟨fun h0 p hp ↦ ?_, xCrossingCount_eq_zero_of_forall_not G ν γ⟩
  exact Set.eq_empty_iff_forall_notMem.mp
    ((Set.ncard_eq_zero (s := {p : Sym2 (Sym2 V) | IsXCrossing G ν γ p})).mp h0) p hp

/-- A 1-planar topological drawing with no $\times$-crossings. -/
def IsXCrossingFreeOnePlanarDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  IsOnePlanarDrawing G ν γ ∧ ∀ p, ¬ IsXCrossing G ν γ p
theorem isXCrossingFreeOnePlanarDrawing_def (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) :
    IsXCrossingFreeOnePlanarDrawing G ν γ =
      (IsOnePlanarDrawing G ν γ ∧ ∀ p, ¬ IsXCrossing G ν γ p) := rfl
@[simp, grind =]
theorem isXCrossingFreeOnePlanarDrawing_iff {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsXCrossingFreeOnePlanarDrawing G ν γ ↔
      IsOnePlanarDrawing G ν γ ∧ ∀ p, ¬ IsXCrossing G ν γ p := Iff.rfl

/-- Every topological planar drawing is an $\times$-crossing-free 1-planar drawing. -/
theorem IsPlanarDrawing.isXCrossingFreeOnePlanarDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hP : G.IsPlanarDrawing ν γ) :
    IsXCrossingFreeOnePlanarDrawing G ν γ := by
  refine ⟨IsPlanarDrawing.isOnePlanarDrawing hP, fun p hp ↦ ?_⟩
  obtain ⟨_, _, _, _, h, h', -, hne, _, hz₁, hz₂⟩ := hp.1
  exact Set.disjoint_left.mp (hP.disjoint_image_Ioo h h' hne) hz₁ hz₂

/-- The class $\hat{\mathcal{G}}$ of 1-planar graphs admitting a 1-planar drawing without
$\times$-crossings. -/
def InGHat (G : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsXCrossingFreeOnePlanarDrawing G ν γ
theorem inGHat_def (G : SimpleGraph V) :
    InGHat G =
      (∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsXCrossingFreeOnePlanarDrawing G ν γ) := rfl
@[simp, grind =]
theorem inGHat_iff {G : SimpleGraph V} :
    InGHat G ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsXCrossingFreeOnePlanarDrawing G ν γ := Iff.rfl

/-- A graph `G` admits a 1-planar drawing with at most `k` $\times$-crossings. -/
def HasAtMostGammaXCrossings (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsOnePlanarDrawing G ν γ ∧ xCrossingCount G ν γ ≤ k
theorem hasAtMostGammaXCrossings_def (G : SimpleGraph V) (k : ℕ) :
    HasAtMostGammaXCrossings G k =
      (∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsOnePlanarDrawing G ν γ ∧ xCrossingCount G ν γ ≤ k) := rfl
@[simp, grind =]
theorem hasAtMostGammaXCrossings_iff {G : SimpleGraph V} {k : ℕ} :
    HasAtMostGammaXCrossings G k ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsOnePlanarDrawing G ν γ ∧ xCrossingCount G ν γ ≤ k := Iff.rfl

/-- Every graph in $\hat{\mathcal{G}}$ is 1-planar. -/
theorem InGHat.isOnePlanar {G : SimpleGraph V} (h : InGHat G) : IsOnePlanar G :=
  let ⟨ν, γ, hD, _⟩ := h; ⟨ν, γ, hD⟩

/-- Every graph with at most `k` $\times$-crossings is 1-planar. -/
theorem HasAtMostGammaXCrossings.isOnePlanar {G : SimpleGraph V} {k : ℕ}
    (h : HasAtMostGammaXCrossings G k) : IsOnePlanar G :=
  let ⟨ν, γ, hD, _⟩ := h; ⟨ν, γ, hD⟩

/-- Monotonicity of `HasAtMostGammaXCrossings` in the bound `k`. -/
theorem HasAtMostGammaXCrossings.mono_bound {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : HasAtMostGammaXCrossings G k₁) : HasAtMostGammaXCrossings G k₂ :=
  let ⟨ν, γ, hD, hc⟩ := h; ⟨ν, γ, hD, hc.trans hle⟩

/-- Every graph in $\hat{\mathcal{G}}$ has a 1-planar drawing with at most `0`
$\times$-crossings. -/
theorem InGHat.hasAtMostGammaXCrossings_zero {G : SimpleGraph V} (h : InGHat G) :
    HasAtMostGammaXCrossings G 0 :=
  let ⟨ν, γ, hD, hnone⟩ := h
  ⟨ν, γ, hD, (xCrossingCount_eq_zero_of_forall_not G ν γ hnone).le⟩

/-- On a finite vertex type, `HasAtMostGammaXCrossings G 0` is equivalent to `InGHat G`. -/
theorem hasAtMostGammaXCrossings_zero_iff_inGHat [Finite V] (G : SimpleGraph V) :
    HasAtMostGammaXCrossings G 0 ↔ InGHat G :=
  ⟨fun ⟨ν, γ, hD, hle⟩ ↦
      ⟨ν, γ, hD, (xCrossingCount_eq_zero_iff G ν γ).mp (Nat.le_zero.mp hle)⟩,
    InGHat.hasAtMostGammaXCrossings_zero⟩

/-- Every topologically planar graph belongs to $\hat{\mathcal{G}}$. -/
theorem IsTopologicallyPlanar.inGHat {G : SimpleGraph V} (hP : G.IsTopologicallyPlanar) :
    InGHat G :=
  let ⟨ν, γ, hD⟩ := isTopologicallyPlanar_iff.mp hP
  ⟨ν, γ, IsPlanarDrawing.isXCrossingFreeOnePlanarDrawing hD⟩

end XCrossings

/-! ### 3. Crossing Quadruples and the Planarised 1-Plane Carrier -/

section PlanarisationCarrier

/-- Endpoints of a single crossing in a planarized 1-plane graph: two crossed edges
`s(u₁, v₁)` and `s(u₂, v₂)` with four pairwise distinct vertices. -/
structure CrossingQuad (V : Type*) where
  /-- First endpoint of the first crossed edge. -/
  u₁ : V
  /-- Second endpoint of the first crossed edge. -/
  v₁ : V
  /-- First endpoint of the second crossed edge. -/
  u₂ : V
  /-- Second endpoint of the second crossed edge. -/
  v₂ : V
  ne_u₁_v₁ : u₁ ≠ v₁
  ne_u₁_u₂ : u₁ ≠ u₂
  ne_u₁_v₂ : u₁ ≠ v₂
  ne_v₁_u₂ : v₁ ≠ u₂
  ne_v₁_v₂ : v₁ ≠ v₂
  ne_u₂_v₂ : u₂ ≠ v₂

namespace CrossingQuad

variable {V : Type*}

/-- The four-element endpoint set `{q.u₁, q.v₁, q.u₂, q.v₂}` of a crossing quadruple. -/
def endpoints (q : CrossingQuad V) : Set V := {q.u₁, q.v₁, q.u₂, q.v₂}
theorem endpoints_def (q : CrossingQuad V) : q.endpoints = {q.u₁, q.v₁, q.u₂, q.v₂} := rfl
@[simp, grind =]
theorem mem_endpoints_iff {q : CrossingQuad V} {x : V} :
    x ∈ q.endpoints ↔ x = q.u₁ ∨ x = q.v₁ ∨ x = q.u₂ ∨ x = q.v₂ := by
  simp [endpoints]

theorem u₁_mem_endpoints (q : CrossingQuad V) : q.u₁ ∈ q.endpoints := by simp
theorem v₁_mem_endpoints (q : CrossingQuad V) : q.v₁ ∈ q.endpoints := by simp
theorem u₂_mem_endpoints (q : CrossingQuad V) : q.u₂ ∈ q.endpoints := by simp
theorem v₂_mem_endpoints (q : CrossingQuad V) : q.v₂ ∈ q.endpoints := by simp

/-- The unordered pair of crossed edges `s(s(q.u₁, q.v₁), s(q.u₂, q.v₂))`. -/
def edgePair (q : CrossingQuad V) : Sym2 (Sym2 V) := s(s(q.u₁, q.v₁), s(q.u₂, q.v₂))
theorem edgePair_def (q : CrossingQuad V) : q.edgePair = s(s(q.u₁, q.v₁), s(q.u₂, q.v₂)) := rfl

/-- Two endpoints `a, b` of `q` are **consecutive** if one belongs to `{u₁, v₁}` and the other
belongs to `{u₂, v₂}`. -/
def IsConsecutive (q : CrossingQuad V) (a b : V) : Prop :=
  ((a = q.u₁ ∨ a = q.v₁) ∧ (b = q.u₂ ∨ b = q.v₂)) ∨
    ((b = q.u₁ ∨ b = q.v₁) ∧ (a = q.u₂ ∨ a = q.v₂))
theorem isConsecutive_def (q : CrossingQuad V) (a b : V) :
    q.IsConsecutive a b =
      (((a = q.u₁ ∨ a = q.v₁) ∧ (b = q.u₂ ∨ b = q.v₂)) ∨
        ((b = q.u₁ ∨ b = q.v₁) ∧ (a = q.u₂ ∨ a = q.v₂))) := rfl
@[simp, grind =]
theorem isConsecutive_iff {q : CrossingQuad V} {a b : V} :
    q.IsConsecutive a b ↔
      ((a = q.u₁ ∨ a = q.v₁) ∧ (b = q.u₂ ∨ b = q.v₂)) ∨
        ((b = q.u₁ ∨ b = q.v₁) ∧ (a = q.u₂ ∨ a = q.v₂)) := Iff.rfl

/-- Two endpoints `a, b` of `q` are **opposite** if they are the endpoints of one of the two
crossed edges `s(u₁, v₁)` or `s(u₂, v₂)`. -/
def IsOpposite (q : CrossingQuad V) (a b : V) : Prop :=
  (a = q.u₁ ∧ b = q.v₁) ∨ (a = q.v₁ ∧ b = q.u₁) ∨
    (a = q.u₂ ∧ b = q.v₂) ∨ (a = q.v₂ ∧ b = q.u₂)
theorem isOpposite_def (q : CrossingQuad V) (a b : V) :
    q.IsOpposite a b =
      ((a = q.u₁ ∧ b = q.v₁) ∨ (a = q.v₁ ∧ b = q.u₁) ∨
        (a = q.u₂ ∧ b = q.v₂) ∨ (a = q.v₂ ∧ b = q.u₂)) := rfl
@[simp, grind =]
theorem isOpposite_iff {q : CrossingQuad V} {a b : V} :
    q.IsOpposite a b ↔
      (a = q.u₁ ∧ b = q.v₁) ∨ (a = q.v₁ ∧ b = q.u₁) ∨
        (a = q.u₂ ∧ b = q.v₂) ∨ (a = q.v₂ ∧ b = q.u₂) := Iff.rfl

/-- Symmetry of `CrossingQuad.IsConsecutive`. -/
theorem IsConsecutive.symm {q : CrossingQuad V} {a b : V} (h : q.IsConsecutive a b) :
    q.IsConsecutive b a :=
  h.elim Or.inr Or.inl

/-- Consecutive endpoints of a crossing quadruple are distinct. -/
theorem IsConsecutive.ne {q : CrossingQuad V} {a b : V} (h : q.IsConsecutive a b) : a ≠ b := by
  have := q.ne_u₁_u₂; have := q.ne_u₁_v₂; have := q.ne_v₁_u₂; have := q.ne_v₁_v₂
  rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> grind

/-- Left membership projection for `CrossingQuad.IsConsecutive`. -/
theorem IsConsecutive.left_mem_endpoints {q : CrossingQuad V} {a b : V} (h : q.IsConsecutive a b) :
    a ∈ q.endpoints := by
  rcases h with ⟨rfl | rfl, _⟩ | ⟨_, rfl | rfl⟩ <;> simp

/-- Right membership projection for `CrossingQuad.IsConsecutive`. -/
theorem IsConsecutive.right_mem_endpoints {q : CrossingQuad V} {a b : V} (h : q.IsConsecutive a b) :
    b ∈ q.endpoints :=
  h.symm.left_mem_endpoints

/-- Symmetry of `CrossingQuad.IsOpposite`. -/
theorem IsOpposite.symm {q : CrossingQuad V} {a b : V} (h : q.IsOpposite a b) :
    q.IsOpposite b a := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Opposite endpoints of a crossing quadruple are distinct. -/
theorem IsOpposite.ne {q : CrossingQuad V} {a b : V} (h : q.IsOpposite a b) : a ≠ b := by
  have := q.ne_u₁_v₁; have := q.ne_u₂_v₂
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind

/-- Left membership projection for `CrossingQuad.IsOpposite`. -/
theorem IsOpposite.left_mem_endpoints {q : CrossingQuad V} {a b : V} (h : q.IsOpposite a b) :
    a ∈ q.endpoints := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Right membership projection for `CrossingQuad.IsOpposite`. -/
theorem IsOpposite.right_mem_endpoints {q : CrossingQuad V} {a b : V} (h : q.IsOpposite a b) :
    b ∈ q.endpoints :=
  h.symm.left_mem_endpoints

/-- `IsOpposite` characterization via unordered pairs `Sym2 V`. -/
theorem isOpposite_iff_mk_eq (q : CrossingQuad V) (a b : V) :
    q.IsOpposite a b ↔ s(a, b) = s(q.u₁, q.v₁) ∨ s(a, b) = s(q.u₂, q.v₂) := by
  simp [isOpposite_iff, or_assoc]

/-- Opposite and consecutive relations on a crossing quadruple are disjoint. -/
theorem IsConsecutive.not_isOpposite {q : CrossingQuad V} {a b : V} (h : q.IsConsecutive a b) :
    ¬ q.IsOpposite a b := by
  have := q.ne_u₁_v₁; have := q.ne_u₁_u₂; have := q.ne_u₁_v₂
  have := q.ne_v₁_u₂; have := q.ne_v₁_v₂; have := q.ne_u₂_v₂
  rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> grind

/-- Distinct endpoints of a crossing quadruple are either opposite or consecutive. -/
theorem isOpposite_or_isConsecutive_of_mem_endpoints {q : CrossingQuad V} {a b : V}
    (ha : a ∈ q.endpoints) (hb : b ∈ q.endpoints) (hab : a ≠ b) :
    q.IsOpposite a b ∨ q.IsConsecutive a b := by
  rw [mem_endpoints_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> simp_all

/-- Every opposite pair of `q` meets every consecutive pair of `q`. -/
theorem mem_pair_of_isConsecutive_of_isOpposite {q : CrossingQuad V} {a b x y : V}
    (hcons : q.IsConsecutive a b) (hopp : q.IsOpposite x y) :
    (x = a ∨ x = b) ∨ (y = a ∨ y = b) := by
  rcases hcons with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    rcases hopp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- A crossing quadruple's unordered edge pair has a consecutive edge in `G` iff some consecutive
endpoint pair is adjacent in `G`. -/
theorem hasConsecutiveEdge_iff (G : SimpleGraph V) (q : CrossingQuad V) :
    HasConsecutiveEdge G q.edgePair ↔ ∃ a b : V, q.IsConsecutive a b ∧ G.Adj a b := by
  rw [edgePair_def, hasConsecutiveEdge_mk_iff]
  refine ⟨?_, ?_⟩
  · rintro (h | h | h | h)
    · exact ⟨q.u₁, q.u₂, by simp, h⟩
    · exact ⟨q.u₁, q.v₂, by simp, h⟩
    · exact ⟨q.v₁, q.u₂, by simp, h⟩
    · exact ⟨q.v₁, q.v₂, by simp, h⟩
  · rintro ⟨a, b, ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩, hadj⟩ <;>
      simp [hadj, hadj.symm]

end CrossingQuad

/-- A continuous path `α : Path z y` cleanly exits `Metric.ball z ε` at `t₀ ∈ (0, 1)` if it stays
inside `Metric.ball z ε` on `[0, t₀)`, meets `Metric.sphere z ε` at `t₀`, and stays outside
`Metric.closedBall z ε` on `(t₀, 1]`. -/
def ExitsBallAt (z : ℂ) (ε : ℝ) {y : ℂ} (α : _root_.Path z y) (t₀ : I) : Prop :=
  t₀ ∈ Ioo (0 : I) 1 ∧ α t₀ ∈ Metric.sphere z ε ∧
    (∀ t : I, t < t₀ → α t ∈ Metric.ball z ε) ∧
    (∀ t : I, t₀ < t → α t ∉ Metric.closedBall z ε)
theorem exitsBallAt_def (z : ℂ) (ε : ℝ) {y : ℂ} (α : _root_.Path z y) (t₀ : I) :
    ExitsBallAt z ε α t₀ =
      (t₀ ∈ Ioo (0 : I) 1 ∧ α t₀ ∈ Metric.sphere z ε ∧
        (∀ t : I, t < t₀ → α t ∈ Metric.ball z ε) ∧
        (∀ t : I, t₀ < t → α t ∉ Metric.closedBall z ε)) := rfl
@[simp, grind =]
theorem exitsBallAt_iff {z : ℂ} {ε : ℝ} {y : ℂ} {α : _root_.Path z y} {t₀ : I} :
    ExitsBallAt z ε α t₀ ↔
      t₀ ∈ Ioo (0 : I) 1 ∧ α t₀ ∈ Metric.sphere z ε ∧
        (∀ t : I, t < t₀ → α t ∈ Metric.ball z ε) ∧
        (∀ t : I, t₀ < t → α t ∉ Metric.closedBall z ε) := Iff.rfl

/-- If `α` cleanly exits `Metric.ball z ε` at `t₀`, then `α t ∈ Metric.ball z ε` iff `t < t₀`. -/
theorem ExitsBallAt.mem_ball_iff {z : ℂ} {ε : ℝ} {y : ℂ} {α : _root_.Path z y} {t₀ : I}
    (h : ExitsBallAt z ε α t₀) (t : I) :
    α t ∈ Metric.ball z ε ↔ t < t₀ := by
  refine ⟨fun ht ↦ ?_, h.2.2.1 t⟩
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact hlt
  · exact ((Metric.mem_ball.mp ht).ne (Metric.mem_sphere.mp h.2.1)).elim
  · exact (h.2.2.2 t hgt (Metric.ball_subset_closedBall ht)).elim

/-- If `α` cleanly exits `Metric.ball z ε` at `t₀`, then `α t ∈ Metric.sphere z ε` iff `t = t₀`. -/
theorem ExitsBallAt.mem_sphere_iff {z : ℂ} {ε : ℝ} {y : ℂ} {α : _root_.Path z y} {t₀ : I}
    (h : ExitsBallAt z ε α t₀) (t : I) :
    α t ∈ Metric.sphere z ε ↔ t = t₀ := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ h.2.1⟩
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact ((Metric.mem_ball.mp (h.2.2.1 t hlt)).ne (Metric.mem_sphere.mp ht)).elim
  · rfl
  · exact (h.2.2.2 t hgt (Metric.sphere_subset_closedBall ht)).elim

/-- If `α` cleanly exits `Metric.ball z ε` at `t₀`, then `α t ∈ Metric.closedBall z ε` iff
`t ≤ t₀`. -/
theorem ExitsBallAt.mem_closedBall_iff {z : ℂ} {ε : ℝ} {y : ℂ} {α : _root_.Path z y} {t₀ : I}
    (h : ExitsBallAt z ε α t₀) (t : I) :
    α t ∈ Metric.closedBall z ε ↔ t ≤ t₀ := by
  refine ⟨fun ht ↦ not_lt.mp fun hgt ↦ h.2.2.2 t hgt ht, fun hle ↦ ?_⟩
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact Metric.sphere_subset_closedBall h.2.1
  · exact Metric.ball_subset_closedBall (h.2.2.1 t hlt)

universe u

/-- A planarised 1-plane graph `G^×` (or `G_kite^×` after inserting uncrossed parallel kite edges)
associated to a simple graph `G` on `V : Type u`. -/
structure PlanarizedOnePlane {V : Type u} (G : SimpleGraph V) where
  /-- Type of dummy vertices corresponding to edge crossings of `G`. -/
  C : Type u
  /-- The four pairwise distinct endpoints of the crossing represented by each dummy vertex. -/
  quad : C → CrossingQuad V
  /-- Underlying simple planar graph on original and dummy vertices `V ⊕ C`. -/
  pGraph : SimpleGraph (V ⊕ C)
  /-- Vertex placement of `pGraph` in `ℂ`. -/
  ν : V ⊕ C → ℂ
  /-- Continuous edge arcs of `pGraph` in `ℂ`. -/
  γ : ∀ ⦃x y : V ⊕ C⦄, pGraph.Adj x y → _root_.Path (ν x) (ν y)
  /-- `(ν, γ)` is a topological planar drawing of `pGraph`. -/
  isPlanar : pGraph.IsPlanarDrawing ν γ
  /-- Every edge between two original vertices in `pGraph` is an edge of `G`. -/
  orig_adj_imp : ∀ {u v : V}, pGraph.Adj (.inl u) (.inl v) → G.Adj u v
  /-- A dummy vertex `c` is adjacent in `pGraph` to an original vertex `v` iff `v` is one of the
  four endpoints of `quad c`. -/
  dummy_adj_iff : ∀ (c : C) (v : V), pGraph.Adj (.inr c) (.inl v) ↔ v ∈ (quad c).endpoints
  /-- No two dummy vertices are adjacent in `pGraph`. -/
  no_dummy_dummy : ∀ c₁ c₂ : C, ¬ pGraph.Adj (.inr c₁) (.inr c₂)
  /-- The first crossed pair of `quad c` is an edge of `G`. -/
  quad_adj_one : ∀ c : C, G.Adj (quad c).u₁ (quad c).v₁
  /-- The second crossed pair of `quad c` is an edge of `G`. -/
  quad_adj_two : ∀ c : C, G.Adj (quad c).u₂ (quad c).v₂
  /-- Each edge of `G` is crossed at most once: two dummy vertices sharing an opposite endpoint
  pair coincide. -/
  crossed_edge_unique : ∀ {c₁ c₂ : C} {a b : V},
    (quad c₁).IsOpposite a b → (quad c₂).IsOpposite a b → c₁ = c₂
  /-- Every edge of `G` is either uncrossed in `pGraph` or crossed at some dummy vertex. -/
  edge_covered : ∀ {u v : V}, G.Adj u v →
    pGraph.Adj (.inl u) (.inl v) ∨ ∃ c : C, (quad c).IsOpposite u v
  /-- Local transverse separation around every dummy vertex `c`: a small isolating closed ball
  around `ν (.inr c)` met cleanly by the four incident half-edges in alternating cyclic order. -/
  transverse_at : ∀ c : C,
    ∃ (ε : ℝ) (t_u₁ t_v₁ t_u₂ t_v₂ : I),
      0 < ε ∧
      (∀ x : V ⊕ C, x ≠ .inr c → ν x ∉ Metric.closedBall (ν (.inr c)) ε) ∧
      (∀ ⦃x y : V ⊕ C⦄ (h : pGraph.Adj x y), x ≠ .inr c → y ≠ .inr c →
        Disjoint (range (γ h)) (Metric.closedBall (ν (.inr c)) ε)) ∧
      let e_u₁ : pGraph.Adj (.inr c) (.inl (quad c).u₁) :=
        (dummy_adj_iff c (quad c).u₁).mpr (quad c).u₁_mem_endpoints
      let e_v₁ : pGraph.Adj (.inr c) (.inl (quad c).v₁) :=
        (dummy_adj_iff c (quad c).v₁).mpr (quad c).v₁_mem_endpoints
      let e_u₂ : pGraph.Adj (.inr c) (.inl (quad c).u₂) :=
        (dummy_adj_iff c (quad c).u₂).mpr (quad c).u₂_mem_endpoints
      let e_v₂ : pGraph.Adj (.inr c) (.inl (quad c).v₂) :=
        (dummy_adj_iff c (quad c).v₂).mpr (quad c).v₂_mem_endpoints
      ExitsBallAt (ν (.inr c)) ε (γ e_u₁) t_u₁ ∧ ExitsBallAt (ν (.inr c)) ε (γ e_v₁) t_v₁ ∧
      ExitsBallAt (ν (.inr c)) ε (γ e_u₂) t_u₂ ∧ ExitsBallAt (ν (.inr c)) ε (γ e_v₂) t_v₂ ∧
      TauCeti.CurveSeparates (Metric.sphere (ν (.inr c)) ε)
        (γ e_u₁ t_u₁) (γ e_v₁ t_v₁) (γ e_u₂ t_u₂) (γ e_v₂ t_v₂)

namespace PlanarizedOnePlane

variable {V : Type u} {G : SimpleGraph V}

/-- Symmetric adjacency characterization between an original vertex and a dummy vertex. -/
theorem adj_dummy_iff (P : PlanarizedOnePlane G) (v : V) (c : P.C) :
    P.pGraph.Adj (.inl v) (.inr c) ↔ v ∈ (P.quad c).endpoints := by
  rw [P.pGraph.adj_comm, P.dummy_adj_iff]

/-- Every opposite endpoint pair of a dummy vertex is adjacent in `G`. -/
theorem adj_of_isOpposite (P : PlanarizedOnePlane G) {c : P.C} {a b : V}
    (h : (P.quad c).IsOpposite a b) : G.Adj a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact P.quad_adj_one c
  · exact (P.quad_adj_one c).symm
  · exact P.quad_adj_two c
  · exact (P.quad_adj_two c).symm

theorem adj_u₁ (P : PlanarizedOnePlane G) (c : P.C) :
    P.pGraph.Adj (.inr c) (.inl (P.quad c).u₁) :=
  (P.dummy_adj_iff c _).mpr (P.quad c).u₁_mem_endpoints
theorem adj_v₁ (P : PlanarizedOnePlane G) (c : P.C) :
    P.pGraph.Adj (.inr c) (.inl (P.quad c).v₁) :=
  (P.dummy_adj_iff c _).mpr (P.quad c).v₁_mem_endpoints
theorem adj_u₂ (P : PlanarizedOnePlane G) (c : P.C) :
    P.pGraph.Adj (.inr c) (.inl (P.quad c).u₂) :=
  (P.dummy_adj_iff c _).mpr (P.quad c).u₂_mem_endpoints
theorem adj_v₂ (P : PlanarizedOnePlane G) (c : P.C) :
    P.pGraph.Adj (.inr c) (.inl (P.quad c).v₂) :=
  (P.dummy_adj_iff c _).mpr (P.quad c).v₂_mem_endpoints

/-- If `V` is finite, then the type `P.C` of dummy crossing vertices is finite (via the injection
`c ↦ s((P.quad c).u₁, (P.quad c).v₁)` into `Sym2 V`). -/
theorem finite_C [Finite V] (P : PlanarizedOnePlane G) : Finite P.C := by
  refine Finite.of_injective (fun c : P.C ↦ s((P.quad c).u₁, (P.quad c).v₁)) fun c₁ c₂ heq ↦ ?_
  have h₁ : (P.quad c₁).IsOpposite (P.quad c₁).u₁ (P.quad c₁).v₁ := Or.inl ⟨rfl, rfl⟩
  have h₂ : (P.quad c₂).IsOpposite (P.quad c₁).u₁ (P.quad c₁).v₁ :=
    ((P.quad c₂).isOpposite_iff_mk_eq _ _).mpr (Or.inl heq)
  exact P.crossed_edge_unique h₁ h₂

/-- If `V` is finite, then the combined vertex type `V ⊕ P.C` of `P.pGraph` is finite. -/
theorem finite_sum [Finite V] (P : PlanarizedOnePlane G) : Finite (V ⊕ P.C) := by
  have : Finite P.C := P.finite_C
  infer_instance

/-- The planarised graph `P.pGraph` is topologically planar. -/
theorem isTopologicallyPlanar (P : PlanarizedOnePlane G) : P.pGraph.IsTopologicallyPlanar :=
  P.isPlanar.isTopologicallyPlanar

/-- A dummy vertex `c` has an uncrossed **kite edge** in `P` when some pair of consecutive
endpoints of `P.quad c` is joined by an uncrossed edge in `P.pGraph`. -/
def HasKiteEdge (P : PlanarizedOnePlane G) (c : P.C) : Prop :=
  ∃ a b : V, (P.quad c).IsConsecutive a b ∧ P.pGraph.Adj (.inl a) (.inl b)
theorem hasKiteEdge_def (P : PlanarizedOnePlane G) (c : P.C) :
    P.HasKiteEdge c =
      (∃ a b : V, (P.quad c).IsConsecutive a b ∧ P.pGraph.Adj (.inl a) (.inl b)) := rfl
@[simp, grind =]
theorem hasKiteEdge_iff {P : PlanarizedOnePlane G} {c : P.C} :
    P.HasKiteEdge c ↔
      ∃ a b : V, (P.quad c).IsConsecutive a b ∧ P.pGraph.Adj (.inl a) (.inl b) := Iff.rfl

/-- Having an uncrossed kite edge at `c` implies `G` has a consecutive edge at `P.quad c`. -/
theorem HasKiteEdge.hasConsecutiveEdge {P : PlanarizedOnePlane G} {c : P.C}
    (h : P.HasKiteEdge c) : HasConsecutiveEdge G (P.quad c).edgePair :=
  ((P.quad c).hasConsecutiveEdge_iff G).mpr <|
    let ⟨a, b, hcons, hadj⟩ := h; ⟨a, b, hcons, P.orig_adj_imp hadj⟩

/-- Every crossing of `P` has an uncrossed kite edge in `P.pGraph`. -/
def HasAllKiteEdges (P : PlanarizedOnePlane G) : Prop :=
  ∀ c : P.C, P.HasKiteEdge c
theorem hasAllKiteEdges_def (P : PlanarizedOnePlane G) :
    P.HasAllKiteEdges = (∀ c : P.C, P.HasKiteEdge c) := rfl
@[simp, grind =]
theorem hasAllKiteEdges_iff {P : PlanarizedOnePlane G} :
    P.HasAllKiteEdges ↔ ∀ c : P.C, P.HasKiteEdge c := Iff.rfl

/-- Any topological planar drawing of `G` yields a crossing-free `PlanarizedOnePlane G` with no
dummy vertices. -/
noncomputable def ofIsPlanarDrawing {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hP : G.IsPlanarDrawing ν γ) :
    PlanarizedOnePlane G :=
  let e : V ⊕ PEmpty.{u + 1} ≃ V := Equiv.sumEmpty V PEmpty.{u + 1}
  { C := PEmpty.{u + 1}
    quad := PEmpty.elim
    pGraph := G.comap e
    ν := ν ∘ e
    γ := fun _ _ h ↦ γ h
    isPlanar := isPlanarDrawing_iff.mpr
      ⟨hP.injective_vertex.comp e.injective, fun _ _ h ↦ hP.injective_arc h,
        fun _ _ h ↦ hP.range_symm h, fun _ _ h w ↦ hP.vertex_notMem_image_Ioo h (e w),
        fun _ _ _ _ h h' hne ↦ hP.disjoint_image_Ioo h h' fun heq ↦ hne <| by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [e.injective h1, e.injective h2]
          · rw [e.injective h1, e.injective h2, Sym2.eq_swap]⟩
    orig_adj_imp := fun h ↦ h
    dummy_adj_iff := fun c ↦ c.elim
    no_dummy_dummy := fun c ↦ c.elim
    quad_adj_one := fun c ↦ c.elim
    quad_adj_two := fun c ↦ c.elim
    crossed_edge_unique := fun {c₁} ↦ c₁.elim
    edge_covered := fun h ↦ Or.inl h
    transverse_at := fun c ↦ c.elim }

/-- The crossing-free planarisation `ofIsPlanarDrawing hP` vacuously satisfies
`HasAllKiteEdges`. -/
theorem hasAllKiteEdges_ofIsPlanarDrawing {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hP : G.IsPlanarDrawing ν γ) :
    (ofIsPlanarDrawing hP).HasAllKiteEdges :=
  fun c ↦ c.elim

end PlanarizedOnePlane

end PlanarisationCarrier

end Papers.arxiv_2409_16279

end
