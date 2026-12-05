module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Valette, Guillaume Valette, "A remark
   on $\mathscr{C}^\infty$ definable equivalence", arXiv:2403.03164,
   https://arxiv.org/abs/2403.03164, DOI: https://doi.org/10.4064/ap230321-10-8. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.TubularExistence
public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.PositiveMinorant
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Diffeomorphism

import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.TangentDistance
import Mathlib.Topology.Homotopy.Lifting
import Papers.arxiv_2403_03164.BallMinorant
import TauCeti.Topology.Covering.Proper

/-!
# Definable Diffeomorphisms via Tubular Neighborhood Retractions

Formalizes the tubular neighborhood existence specialization for $C^k$ ($k \ge 2$) definable
submanifolds and the retraction diffeomorphism theorem (Theorem 2.1) of Anna Valette and
Guillaume Valette, *A remark on $\mathscr{C}^\infty$ definable equivalence* (`arXiv:2403.03164`),
including its $\mathscr{C}^1$ generalization used for definable deformations.

## Main declarations

- `Papers.arxiv_2403_03164.exists_definableTubularNhds_sub_one`: existence of a `C^{k-1}`
  definable tubular neighborhood `(U, Metric.nearestPointProj M)` for any `D`-definable `C^k`
  (`k ≥ 2`, possibly `∞`) embedded submanifold `M`.
- `Papers.arxiv_2403_03164.retraction_isSubmanifoldDiffeomorphOn_c1`: $\mathscr{C}^1$-regularity
  generalization of Theorem 2.1, producing `ε ∈ 𝒟⁺(ℝ^n)` so that any `C^1` submanifold
  `N` admitting a `C^1` diffeomorphism `h : N → M` with `|h - id|_1 < ε` satisfies `N ⊆ U` and
  makes `r|_{N} : N → M` a `C^1` (and `C^q` when `N, M, r` are `C^q`) submanifold diffeomorphism.
- `Papers.arxiv_2403_03164.retraction_diffeomorph_of_c1_close`: Theorem 2.1 for closed
  definable `C^2` submanifolds `M, N ⊆ ℝ^n`, showing `N ⊆ U` and `r|_{N} : N → M` is a definable
  `C^1` diffeomorphism.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.03164`):

- Section 2 (lines 176–178): `exists_definableTubularNhds_sub_one`.
- Section 2, Theorem `\ref{iso}` (lines 179–182, proof lines 184–224):
  `retraction_isSubmanifoldDiffeomorphOn_c1`, `retraction_diffeomorph_of_c1_close`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace

namespace Papers.arxiv_2403_03164

/-! ### Tubular Neighborhood Existence Specialization -/

/-- For any `k : ℕ∞` with `2 ≤ k` (covering finite integers `k ≥ 2` and `k = ∞`), every
`D`-definable `C^k` embedded submanifold `M ⊆ EuclideanSpace ℝ (Fin n)` admits a `D`-definable
`C^{k-1}` closest-point tubular neighborhood `(U, Metric.nearestPointProj M)`. -/
theorem exists_definableTubularNhds_sub_one {D : Real.OMinimalStructure} {n d : ℕ} {k : ℕ∞}
    (hk : 2 ≤ k) {M : Set (EuclideanSpace ℝ (Fin n))} (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (k : ℕ∞ω) d M) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      D.IsDefinableTubularNhds ((k - 1 : ℕ∞) : ℕ∞ω) M U (Metric.nearestPointProj M) := by
  have hq1 : (1 : ℕ∞ω) ≤ ((k - 1 : ℕ∞) : ℕ∞ω) := by
    cases k with
    | top => simp
    | coe m =>
      have hm : 2 ≤ m := by simpa using hk
      have h1 : 1 ≤ m - 1 := by omega
      exact_mod_cast h1
  have hqs : ((k - 1 : ℕ∞) : ℕ∞ω) + 1 ≤ (k : ℕ∞ω) := by
    cases k with
    | top => simp
    | coe m =>
      have hm : 2 ≤ m := by simpa using hk
      have h1 : m - 1 + 1 ≤ m := by omega
      exact_mod_cast h1
  exact Real.OMinimalStructure.exists_definableTubularNhds hq1 hqs hM_def hM

/-! ### Covering-Map Bijectivity Criterion -/

private lemma bijOn_retraction_of_c1_close {D : Real.OMinimalStructure}
    {n dM dN : ℕ} {q sM sN : ℕ∞ω} (hq : 1 ≤ q) (hsM : 1 ≤ sM) (hsN : 1 ≤ sN)
    {M U N : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hM_closed : IsClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) sM dM M)
    (hU : D.IsDefinableTubularNhds q M U r)
    (hN : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) sN dN N)
    (hN_sub : N ⊆ U)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : Manifold.IsSubmanifoldDiffeomorphOn 1 N M h)
    (hr_inj : ∀ x ∈ N, Function.Injective (Manifold.submanifoldFDeriv N r x))
    {S : Finset (EuclideanSpace ℝ (Fin n))} (hS_sub : (↑S : Set (EuclideanSpace ℝ (Fin n))) ⊆ M)
    (hS_comp : ∀ y ∈ M, ∃ z ∈ S, connectedComponentIn M y = connectedComponentIn M z)
    (q_rad : S → ℝ) (hq_pos : ∀ z : S, 0 < q_rad z)
    (hq_sc : ∀ z : S, ∀ r₀ ∈ Set.Ioc (0 : ℝ) (q_rad z),
      IsConnected (Metric.ball z.1 r₀ ∩ M) ∧
      SimplyConnectedSpace ↥(Metric.ball z.1 r₀ ∩ M) ∧
      LocallyPathConnectedSpace ↥(Metric.ball z.1 r₀ ∩ M))
    (hsmall : ∀ x ∈ N, ‖h x - x‖ < 1 / 2 ∧ ∀ z : S, ‖h x - x‖ < q_rad z / 32) :
    Set.BijOn r N M := by
  classical
  by_cases hNe : N.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hNe
    have hd_eq : dN = dM := hh.dim_eq_of_nonempty le_rfl hsN hsM hN hM ⟨h x₀, hh.mapsTo hx₀⟩
    subst hd_eq
    obtain ⟨hInv, hInv_maps, hInvOn, hhInv_diffeo⟩ := hh.exists_symm
    have hInv_cd : ContDiffOn ℝ 1 hInv M := hhInv_diffeo.contDiffOn
    have hInv_left : Set.LeftInvOn hInv h N := hInvOn.1
    have hInv_right : Set.RightInvOn hInv h M := hInvOn.2
    have hInv_cont : ContinuousOn hInv M := hInv_cd.continuousOn
    have hN_closed : IsClosed N := by
      refine isSeqClosed_iff_isClosed.1 fun seq x hseq hx_lim ↦ ?_
      have hseq_bdd := (Metric.tendsto_atTop.mp hx_lim 1 zero_lt_one)
      obtain ⟨K₀, hK₀⟩ := hseq_bdd
      let S_pref := Finset.range (K₀ + 1)
      have hS_ne : S_pref.Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero K₀)
      let R : ℝ := ‖x‖ + 1 + S_pref.sup' hS_ne (fun k ↦ ‖seq k‖)
      have hbdd : ∀ k : ℕ, ‖seq k‖ ≤ R := fun k ↦ by
        have hsup_nn : 0 ≤ S_pref.sup' hS_ne (fun j ↦ ‖seq j‖) :=
          (norm_nonneg (seq 0)).trans
            (Finset.le_sup' (fun j ↦ ‖seq j‖) (Finset.mem_range.mpr (Nat.succ_pos K₀)))
        by_cases hk : k < K₀
        · have hkS : k ∈ S_pref := Finset.mem_range.mpr (Nat.lt_succ_of_lt hk)
          have hle := Finset.le_sup' (fun j ↦ ‖seq j‖) hkS
          linarith [norm_nonneg x]
        · have hk_ge : K₀ ≤ k := le_of_not_gt hk
          have hd : dist (seq k) x < 1 := hK₀ k hk_ge
          rw [dist_eq_norm] at hd
          have htri : ‖seq k‖ ≤ ‖seq k - x‖ + ‖x‖ := by
            simpa only [sub_add_cancel] using norm_add_le (seq k - x) x
          linarith
      have h_in : ∀ k : ℕ, h (seq k) ∈ M ∩ Metric.closedBall 0 (R + 1) := fun k ↦ by
        refine ⟨hh.mapsTo (hseq k), Metric.mem_closedBall.mpr ?_⟩
        rw [dist_zero_right]
        have htri : ‖h (seq k)‖ ≤ ‖h (seq k) - seq k‖ + ‖seq k‖ := by
          simpa only [sub_add_cancel] using norm_add_le (h (seq k) - seq k) (seq k)
        linarith [(hsmall (seq k) (hseq k)).1, hbdd k]
      have hK_comp : IsCompact (M ∩ Metric.closedBall 0 (R + 1)) :=
        (isCompact_closedBall 0 (R + 1)).inter_left hM_closed
      obtain ⟨y, hyK, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq h_in
      have hseq_sub : Tendsto (seq ∘ φ) atTop (nhds x) := hx_lim.comp hφ_mono.tendsto_atTop
      have hInv_lim : Tendsto (fun k ↦ hInv (h (seq (φ k)))) atTop (nhds (hInv y)) :=
        (hInv_cont y hyK.1).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall fun k ↦ hh.mapsTo (hseq (φ k))⟩)
      have hInv_eq : (fun k ↦ hInv (h (seq (φ k)))) = seq ∘ φ :=
        funext fun k ↦ hInv_left (hseq (φ k))
      rw [hInv_eq] at hInv_lim
      rw [tendsto_nhds_unique hseq_sub hInv_lim]
      exact hInv_maps hyK.1
    let p : N → M := fun x ↦ ⟨r x.1, hU.mapsTo (hN_sub x.2)⟩
    have hp_loc : IsLocalHomeomorph p :=
      Manifold.isLocalHomeomorph_subtypeMap_of_injective_submanifoldFDeriv
        le_rfl hsN hsM hN hM (hU.mapsTo.mono_left hN_sub)
        ((hU.contDiffOn.of_le hq).mono hN_sub) hr_inj
    have : LocallyCompactSpace M := hM_closed.locallyCompactSpace
    have hp_proper : ∀ K ⊆ Set.univ, IsCompact K → IsCompact (p ⁻¹' K) := by
      intro K _ hK
      have hK_img : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
      obtain ⟨R, hR⟩ := hK_img.isBounded.subset_closedBall 0
      have hsub_ball : Subtype.val '' (p ⁻¹' K) ⊆ Metric.closedBall 0 (R + 1) := by
        rintro _ ⟨x, hxK, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hr_le : ‖r x.1‖ ≤ R := by
          have := hR ⟨p x, hxK, rfl⟩
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hnr : ‖x.1 - r x.1‖ ≤ ‖x.1 - h x.1‖ :=
          hU.norm_sub_le (hN_sub x.2) (hh.mapsTo x.2)
        have hsub1 : ‖x.1 - h x.1‖ < 1 / 2 := by
          rw [norm_sub_rev]; exact (hsmall x.1 x.2).1
        have htri : ‖x.1‖ ≤ ‖x.1 - r x.1‖ + ‖r x.1‖ := by
          simpa only [sub_add_cancel] using norm_add_le (x.1 - r x.1) (r x.1)
        linarith
      have hpre_closed : IsClosed (p ⁻¹' K) :=
        (hK.isClosed).preimage hp_loc.continuous
      have himg_closed : IsClosed (Subtype.val '' (p ⁻¹' K)) :=
        hN_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hpre_closed
      have himg_comp : IsCompact (Subtype.val '' (p ⁻¹' K)) :=
        (isCompact_closedBall 0 (R + 1)).of_isClosed_subset himg_closed hsub_ball
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr himg_comp
    have hp_cov : IsCoveringMap p :=
      isCoveringMap_iff_isCoveringMapOn_univ.mpr <|
        IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage isOpen_univ
          hp_loc.isLocalHomeomorphOn hp_proper
    have hfiber_uniq : ∀ z : S, ∃! x : N, p x = ⟨z.1, hS_sub z.2⟩ := by
      intro z
      let qz := q_rad z
      have hqz : 0 < qz := hq_pos z
      let V : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball z.1 qz ∩ M
      let W : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball z.1 (qz / 8) ∩ M
      have hV_prop := hq_sc z qz ⟨hqz, le_rfl⟩
      have hW_prop := hq_sc z (qz / 8) ⟨by positivity, by linarith⟩
      have : SimplyConnectedSpace ↥V := hV_prop.2.1
      have : SimplyConnectedSpace ↥W := hW_prop.2.1
      have hx₀ : hInv z.1 ∈ N := hInv_maps (hS_sub z.2)
      let x₀ : N := ⟨hInv z.1, hx₀⟩
      have hrx₀_V : r x₀.1 ∈ V := by
        refine ⟨Metric.mem_ball.mpr ?_, hU.mapsTo (hN_sub x₀.2)⟩
        rw [dist_eq_norm]
        have hx₀z : ‖x₀.1 - z.1‖ < qz / 32 := by
          have hhx₀ : h x₀.1 = z.1 := hInv_right (hS_sub z.2)
          rw [← hhx₀, norm_sub_rev]
          exact (hsmall x₀.1 x₀.2).2 z
        have hrx₀x₀ : ‖r x₀.1 - x₀.1‖ ≤ ‖x₀.1 - z.1‖ := by
          rw [norm_sub_rev (r x₀.1) x₀.1]
          exact hU.norm_sub_le (hN_sub x₀.2) (hS_sub z.2)
        have htri : ‖r x₀.1 - z.1‖ ≤ ‖r x₀.1 - x₀.1‖ + ‖x₀.1 - z.1‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (r x₀.1 - x₀.1) (x₀.1 - z.1)
        linarith
      let β := PathConnectedSpace.somePath
        (⟨r x₀.1, hrx₀_V⟩ : ↥V)
        (⟨z.1, Metric.mem_ball_self hqz, hS_sub z.2⟩ : ↥V)
      let ιV : C(↥V, M) := ⟨fun y ↦ ⟨y.1, y.2.2⟩, continuous_subtype_val.subtype_mk _⟩
      let βM : Path (p x₀) ⟨z.1, hS_sub z.2⟩ := β.map ιV.continuous
      let Γ₀ := hp_cov.liftPath βM x₀ βM.source
      have hΓ₀_end : p (Γ₀ 1) = ⟨z.1, hS_sub z.2⟩ := by
        have h1 := congrFun (hp_cov.liftPath_lifts βM x₀ βM.source) 1
        simpa [βM, β, ιV] using h1
      refine ⟨Γ₀ 1, hΓ₀_end, ?_⟩
      intro x₂ hx₂
      let x₁ : N := Γ₀ 1
      have hx₁ : p x₁ = ⟨z.1, hS_sub z.2⟩ := hΓ₀_end
      have hh_in_W : ∀ x : N, p x = ⟨z.1, hS_sub z.2⟩ → h x.1 ∈ W := fun x hx ↦ by
        refine ⟨Metric.mem_ball.mpr ?_, hh.mapsTo x.2⟩
        rw [dist_eq_norm]
        have hxz : ‖x.1 - z.1‖ ≤ ‖x.1 - h x.1‖ := by
          have hrx : r x.1 = z.1 := congrArg Subtype.val hx
          rw [← hrx]
          exact hU.norm_sub_le (hN_sub x.2) (hh.mapsTo x.2)
        rw [norm_sub_rev x.1 (h x.1)] at hxz
        have hsmall1 : ‖h x.1 - x.1‖ < qz / 32 := (hsmall x.1 x.2).2 z
        have htri : ‖h x.1 - z.1‖ ≤ ‖h x.1 - x.1‖ + ‖x.1 - z.1‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (h x.1 - x.1) (x.1 - z.1)
        linarith
      let y₁ : ↥W := ⟨h x₁.1, hh_in_W x₁ hx₁⟩
      let y₂ : ↥W := ⟨h x₂.1, hh_in_W x₂ hx₂⟩
      let γ := PathConnectedSpace.somePath y₁ y₂
      let g : C(↥W, N) := ⟨fun y ↦ ⟨hInv y.1, hInv_maps y.2.2⟩,
        (hInv_cont.comp_continuous continuous_subtype_val fun y ↦ y.2.2).subtype_mk _⟩
      have hg0 : g (γ 0) = x₁ := Subtype.ext <| by
        rw [γ.source]
        exact hInv_left x₁.2
      have hg1 : g (γ 1) = x₂ := Subtype.ext <| by
        rw [γ.target]
        exact hInv_left x₂.2
      have hpg_V : ∀ y : ↥W, r (g y).1 ∈ V := fun y ↦ by
        refine ⟨Metric.mem_ball.mpr ?_, hU.mapsTo (hN_sub (g y).2)⟩
        rw [dist_eq_norm]
        have hy_ball : ‖y.1 - z.1‖ < qz / 8 := by
          simpa [dist_eq_norm, Metric.mem_ball] using y.2.1
        have hgy_y : ‖(g y).1 - y.1‖ < qz / 32 := by
          have hhy : h (g y).1 = y.1 := hInv_right y.2.2
          rw [← hhy, norm_sub_rev]
          exact (hsmall (g y).1 (g y).2).2 z
        have hr_gy : ‖r (g y).1 - (g y).1‖ ≤ ‖(g y).1 - y.1‖ := by
          rw [norm_sub_rev (r (g y).1) (g y).1]
          exact hU.norm_sub_le (hN_sub (g y).2) y.2.2
        have htri : ‖r (g y).1 - z.1‖ ≤
            ‖r (g y).1 - (g y).1‖ + ‖(g y).1 - y.1‖ + ‖y.1 - z.1‖ := by
          calc
            ‖r (g y).1 - z.1‖
                = ‖(r (g y).1 - (g y).1) + ((g y).1 - y.1) + (y.1 - z.1)‖ := by abel_nf
            _ ≤ ‖(r (g y).1 - (g y).1) + ((g y).1 - y.1)‖ + ‖y.1 - z.1‖ := norm_add_le _ _
            _ ≤ ‖r (g y).1 - (g y).1‖ + ‖(g y).1 - y.1‖ + ‖y.1 - z.1‖ := by
                  gcongr
                  exact norm_add_le _ _
        linarith
      let α₀ : ↥V := ⟨z.1, Metric.mem_ball_self hqz, hS_sub z.2⟩
      have hα_0 : (⟨(p (g (γ 0))).1, (hpg_V (γ 0)).1, (p (g (γ 0))).2⟩ : ↥V) = α₀ := by
        apply Subtype.ext
        change (p (g (γ 0))).1 = z.1
        rw [hg0]
        exact congrArg Subtype.val hx₁
      have hα_1 : (⟨(p (g (γ 1))).1, (hpg_V (γ 1)).1, (p (g (γ 1))).2⟩ : ↥V) = α₀ := by
        apply Subtype.ext
        change (p (g (γ 1))).1 = z.1
        rw [hg1]
        exact congrArg Subtype.val hx₂
      let α : Path α₀ α₀ :=
        { toFun := fun t ↦ ⟨(p (g (γ t))).1, (hpg_V (γ t)).1, (p (g (γ t))).2⟩
          continuous_toFun := ((continuous_subtype_val.comp
            (hp_loc.continuous.comp (g.continuous.comp γ.continuous))).subtype_mk
            fun t ↦ hpg_V (γ t))
          source' := hα_0
          target' := hα_1 }
      have hhomV : α.Homotopic (Path.refl α₀) :=
        SimplyConnectedSpace.paths_homotopic α (Path.refl α₀)
      have hrel0 : (α.map ιV.continuous).toContinuousMap.HomotopicRel
          ((Path.refl α₀).map ιV.continuous).toContinuousMap {0, 1} := hhomV.map ιV
      have hconst_eq : ((Path.refl α₀).map ιV.continuous).toContinuousMap =
          ContinuousMap.const unitInterval (⟨z.1, hS_sub z.2⟩ : M) :=
        ContinuousMap.ext fun _ ↦ rfl
      have hrel : (α.map ιV.continuous).toContinuousMap.HomotopicRel
          (ContinuousMap.const unitInterval (⟨z.1, hS_sub z.2⟩ : M)) {0, 1} := by
        rwa [← hconst_eq]
      have hαM_0 : (α.map ιV.continuous).toContinuousMap 0 = p x₁ := by
        change (⟨(p (g (γ 0))).1, (p (g (γ 0))).2⟩ : M) = p x₁
        simp only [hg0]
      have hlift_eq := hp_cov.liftPath_apply_one_eq_of_homotopicRel hrel x₁
        hαM_0 hx₁.symm
      have hlift_L : hp_cov.liftPath (α.map ιV.continuous).toContinuousMap x₁
          hαM_0 = g.comp γ.toContinuousMap := by
        symm
        refine (hp_cov.eq_liftPath_iff' hαM_0).mpr ⟨?_, ?_⟩
        · rfl
        · exact hg0
      have hlift_R :
          hp_cov.liftPath (ContinuousMap.const unitInterval (⟨z.1, hS_sub z.2⟩ : M))
            x₁ hx₁.symm = ContinuousMap.const unitInterval x₁ :=
        hp_cov.liftPath_const hx₁.symm
      rw [hlift_L, hlift_R] at hlift_eq
      change g (γ 1) = x₁ at hlift_eq
      rwa [hg1] at hlift_eq
    have : LocallyPathConnectedSpace M := hM.locallyPathConnectedSpace
    have hjoined_S : ∀ y : M, ∃ z : S, Joined y ⟨z.1, hS_sub z.2⟩ := by
      intro y
      obtain ⟨z₀, hz₀S, hcc⟩ := hS_comp y.1 y.2
      have hmem : y.1 ∈ connectedComponentIn M z₀ := by
        rw [← hcc]
        exact mem_connectedComponentIn y.2
      have hcc_sub : y ∈ connectedComponent (⟨z₀, hS_sub hz₀S⟩ : M) := by
        rw [connectedComponentIn_eq_image (hS_sub hz₀S)] at hmem
        obtain ⟨y', hy', hy'eq⟩ := hmem
        have : y' = y := Subtype.ext hy'eq
        rwa [← this]
      rw [← pathComponent_eq_connectedComponent, mem_pathComponent_iff] at hcc_sub
      exact ⟨⟨z₀, hz₀S⟩, hcc_sub.symm⟩
    refine ⟨hU.mapsTo.mono_left hN_sub, ?_, ?_⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      let y : M := ⟨r x₁, hU.mapsTo (hN_sub hx₁)⟩
      obtain ⟨z, ⟨η⟩⟩ := hjoined_S y
      have hy₁ : η 0 = p ⟨x₁, hx₁⟩ := η.source
      have hy₂ : η 0 = p ⟨x₂, hx₂⟩ := η.source.trans (Subtype.ext heq)
      let Γ₁ := hp_cov.liftPath η ⟨x₁, hx₁⟩ hy₁
      let Γ₂ := hp_cov.liftPath η ⟨x₂, hx₂⟩ hy₂
      have hΓ₁_end : p (Γ₁ 1) = ⟨z.1, hS_sub z.2⟩ := by
        simpa using congrFun (hp_cov.liftPath_lifts η ⟨x₁, hx₁⟩ hy₁) 1
      have hΓ₂_end : p (Γ₂ 1) = ⟨z.1, hS_sub z.2⟩ := by
        simpa using congrFun (hp_cov.liftPath_lifts η ⟨x₂, hx₂⟩ hy₂) 1
      obtain ⟨xz, -, hxz_uniq⟩ := hfiber_uniq z
      have hend_eq : Γ₁ 1 = Γ₂ 1 := (hxz_uniq _ hΓ₁_end).trans (hxz_uniq _ hΓ₂_end).symm
      let P₁ : Path ⟨x₁, hx₁⟩ (Γ₁ 1) := ⟨Γ₁, hp_cov.liftPath_zero .., rfl⟩
      let P₂ : Path ⟨x₂, hx₂⟩ (Γ₂ 1) := ⟨Γ₂, hp_cov.liftPath_zero .., rfl⟩
      have hsymm_eq : ⇑P₁.symm = ⇑P₂.symm := by
        refine hp_cov.eq_of_comp_eq P₁.symm.continuous P₂.symm.continuous ?_ 0 ?_
        · funext t
          have h1 := congrFun (hp_cov.liftPath_lifts η ⟨x₁, hx₁⟩ hy₁) (unitInterval.symm t)
          have h2 := congrFun (hp_cov.liftPath_lifts η ⟨x₂, hx₂⟩ hy₂) (unitInterval.symm t)
          simpa [P₁, P₂, Path.symm_apply] using h1.trans h2.symm
        · simp [P₁, P₂, hend_eq]
      have h1_eq := congrFun hsymm_eq 1
      simpa [P₁, P₂] using congrArg Subtype.val h1_eq
    · intro y hyM
      obtain ⟨z, ⟨η⟩⟩ := hjoined_S ⟨y, hyM⟩
      obtain ⟨xz, hxz, -⟩ := hfiber_uniq z
      have hstart : η.symm 0 = p xz := η.symm.source.trans hxz.symm
      let Γ := hp_cov.liftPath η.symm xz hstart
      refine ⟨(Γ 1).1, (Γ 1).2, ?_⟩
      have h1 := congrFun (hp_cov.liftPath_lifts η.symm xz hstart) 1
      exact congrArg Subtype.val (by simpa using h1)
  · rw [Set.not_nonempty_iff_eq_empty] at hNe
    subst hNe
    have hMe : M = ∅ := by
      have := hh.bijOn.image_eq
      simpa using this.symm
    subst hMe
    exact Set.bijOn_empty r

/-! ### Main Retraction Diffeomorphism Theorems -/

/-- **General `C^1` retraction diffeomorphism theorem**: given a closed `D`-definable `C^{sM}`
(`1 ≤ sM`) embedded submanifold `M ⊆ ℝ^n` and a `D`-definable `C^q` (`1 ≤ q`) tubular
neighborhood `(U, r)` of `M`, there exists `ε ∈ 𝒟⁺(ℝ^n)` such that for every `C^{sN}` (`1 ≤ sN`)
embedded submanifold `N ⊆ ℝ^n` admitting a `C^1` diffeomorphism `h : N → M` with
`|h - id_{|_N}|_1 < ε`, one has `N ⊆ U`, `r_{|_N} : N → M` is a `C^1` submanifold diffeomorphism,
and `r_{|_N}` is a `C^q` submanifold diffeomorphism whenever `q ≤ sM` and `q ≤ sN`. -/
theorem retraction_isSubmanifoldDiffeomorphOn_c1 {D : Real.OMinimalStructure}
    {n dM : ℕ} {q sM : ℕ∞ω} (hq : 1 ≤ q) (hsM : 1 ≤ sM)
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hM_closed : IsClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) sM dM M)
    (hU : D.IsDefinableTubularNhds q M U r) :
    ∃ ε : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsPosDefinableContOn Set.univ ε ∧
      ∀ {dN : ℕ} {sN : ℕ∞ω} (_hsN : 1 ≤ sN)
        {N : Set (EuclideanSpace ℝ (Fin n))}
        (_hN : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) sN dN N)
        {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        (_hh : Manifold.IsSubmanifoldDiffeomorphOn 1 N M h),
        (∀ x ∈ N, Manifold.submanifoldC1Norm N (fun y ↦ h y - y) x < ε x) →
          N ⊆ U ∧ Manifold.IsSubmanifoldDiffeomorphOn 1 N M r ∧
            (q ≤ sM → q ≤ sN → Manifold.IsSubmanifoldDiffeomorphOn q N M r) := by
  classical
  obtain ⟨δ_U, hδ_U, _, hcl_sub⟩ :=
    Real.OMinimalStructure.exists_shrunkTube_closure_subset hM_closed hU
  let U₁ := Real.OMinimalStructure.definableShrunkTube M U r δ_U
  have hU₁ : D.IsDefinableTubularNhds q M U₁ r := hU.shrunkTube hδ_U
  have hU₁_sub : U₁ ⊆ U := Real.OMinimalStructure.definableShrunkTube_subset
  have hε₁ : ∃ ε₁ : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsPosDefinableContOn Set.univ ε₁ ∧
      (∀ x, ε₁ x < 1) ∧
      ∀ x, ∀ y ∈ M, ‖y - x‖ < ε₁ x → x ∈ U₁ := by
    by_cases hU₁c : U₁ᶜ.Nonempty
    · have hUc_closed : IsClosed U₁ᶜ := hU₁.isOpen.isClosed_compl
      let f_dist : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Metric.infDist y U₁ᶜ
      have hf_pos : ∀ y ∈ M, 0 < f_dist y := fun y hyM ↦
        (hUc_closed.notMem_iff_infDist_pos hU₁c).mp fun hyUc ↦ hyUc (hU₁.subset hyM)
      have hf_def : D.IsDefinableEuclideanFun M f_dist :=
        Real.OMinimalStructure.IsDefinableEuclideanFun.infDist
          hM_def hU₁.isDefinableEuclidean.compl hU₁c
      have hf_loc : ∀ y ∈ M, ∃ r₀ > 0, ∃ c > 0, ∀ z ∈ M, ‖z - y‖ < r₀ → c ≤ f_dist z :=
        fun y hy ↦ ⟨f_dist y / 2, by linarith [hf_pos y hy], f_dist y / 2,
          by linarith [hf_pos y hy], fun z _ hzy ↦ by
            have htri := Metric.infDist_le_infDist_add_dist (x := y) (y := z) (s := U₁ᶜ)
            rw [dist_eq_norm, norm_sub_rev] at htri
            linarith⟩
      obtain ⟨ε₁, hε₁_def, hε₁_lt1, _, hε₁_dist⟩ := exists_posDefinableContOn_univ_lt_on_closedBall
        hM_closed hM_def hf_def hf_loc (C := 1)
      refine ⟨ε₁, hε₁_def, hε₁_lt1, fun x y hyM hyx ↦ ?_⟩
      have hlt_inf : ‖y - x‖ < f_dist y :=
        hyx.trans (hε₁_dist x y hyM (hyx.trans (hε₁_lt1 x)).le)
      by_contra hxn
      have hle_inf : f_dist y ≤ ‖y - x‖ := by
        simpa [f_dist, dist_eq_norm] using Metric.infDist_le_dist_of_mem (show x ∈ U₁ᶜ from hxn)
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hU₁c
      exact ⟨fun _ ↦ 1 / 2, Real.OMinimalStructure.IsPosDefinableContOn.const
        (Real.OMinimalStructure.IsDefinableEuclidean.univ D n) (by norm_num),
        fun _ ↦ by norm_num, fun x _ _ _ ↦ by rw [hU₁c]; exact Set.mem_univ x⟩
  obtain ⟨ε₁, hε₁, hε₁_lt1, hε₁_tube⟩ := hε₁
  let K := closure U₁
  have hK_closed : IsClosed K := isClosed_closure
  have hK_def : D.IsDefinableEuclidean K := hU₁.isDefinableEuclidean.closure
  obtain ⟨ε₂, hε₂, _, hε₂_ctrl⟩ :=
    exists_fderiv_uniform_minorant hU.isOpen hU.isDefinableEuclidean hK_closed hK_def hcl_sub
      hU.isDefinableEuclideanMap (hU.contDiffOn.of_le hq)
      (Real.OMinimalStructure.IsPosDefinableContOn.const hK_def (by norm_num : (0 : ℝ) < 1 / 16)) 0
  obtain ⟨S, hS_sub, hS_comp⟩ :=
    Real.OMinimalStructure.exists_finset_connectedComponents_of_isDefinableEuclidean hM_def
  have hS_sc : ∀ z : S, ∃ q₀ > 0, ∀ r₀ ∈ Set.Ioc (0 : ℝ) q₀,
      IsConnected (Metric.ball z.1 r₀ ∩ M) ∧
      SimplyConnectedSpace ↥(Metric.ball z.1 r₀ ∩ M) ∧
      LocallyPathConnectedSpace ↥(Metric.ball z.1 r₀ ∩ M) :=
    fun z ↦ Manifold.exists_ball_inter_isConnected_isSimplyConnected hsM hM (hS_sub z.2)
  choose q_rad hq_pos hq_sc using hS_sc
  let c_rad : ℝ :=
    if hS : S.attach.Nonempty then S.attach.inf' hS (fun z ↦ q_rad z / 32) else 1
  have hc_rad_pos : 0 < c_rad := by
    dsimp only [c_rad]
    split_ifs with hS
    · exact (Finset.lt_inf'_iff hS).mpr fun z _ ↦ by linarith [hq_pos z]
    · exact zero_lt_one
  have hc_rad_le : ∀ z : S, c_rad ≤ q_rad z / 32 := fun z ↦ by
    have hS : S.attach.Nonempty := ⟨z, Finset.mem_attach S z⟩
    have hc_eq : c_rad = S.attach.inf' hS (fun w ↦ q_rad w / 32) := by simp [c_rad, hS]
    rw [hc_eq]
    exact Finset.inf'_le (fun w : S ↦ q_rad w / 32) (Finset.mem_attach S z)
  let c_const : ℝ := min (1 / 2) c_rad
  have hc_pos : 0 < c_const := lt_min (by norm_num) hc_rad_pos
  let ε : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ min (min (ε₁ x) (ε₂ x)) c_const
  have hε_def : D.IsPosDefinableContOn Set.univ ε :=
    (hε₁.min hε₂).min (Real.OMinimalStructure.IsPosDefinableContOn.const
      (Real.OMinimalStructure.IsDefinableEuclidean.univ D n) hc_pos)
  refine ⟨ε, hε_def, fun {dN} {sN} hsN {N} hN {h} hh hbound ↦ ?_⟩
  have hε_le₁ : ∀ x, ε x ≤ ε₁ x := fun x ↦ (min_le_left _ _).trans (min_le_left _ _)
  have hε_le₂ : ∀ x, ε x ≤ ε₂ x := fun x ↦ (min_le_left _ _).trans (min_le_right _ _)
  have hε_le_c : ∀ x, ε x ≤ c_const := fun x ↦ min_le_right _ _
  have hN_U₁ : N ⊆ U₁ := fun x hxN ↦ by
    have hlt := (Manifold.norm_sub_lt_of_submanifoldC1Norm_lt (hbound x hxN)).trans_le (hε_le₁ x)
    exact hε₁_tube x (h x) (hh.mapsTo hxN) hlt
  have hN_U : N ⊆ U := hN_U₁.trans hU₁_sub
  have hr_inj : ∀ x ∈ N, Function.Injective (Manifold.submanifoldFDeriv N r x) := by
    intro x hxN
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    have hnu_pos : 0 < ‖(u : EuclideanSpace ℝ (Fin n))‖ :=
      norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hu0)
    let c₀ : ℝ := ‖(u : EuclideanSpace ℝ (Fin n))‖⁻¹
    let u₁ : Manifold.euclideanTangentSubspace N x := c₀ • u
    have hu₁_norm : ‖(u₁ : EuclideanSpace ℝ (Fin n))‖ = 1 := by
      change ‖c₀ • (u : EuclideanSpace ℝ (Fin n))‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu_pos.le), inv_mul_cancel₀ hnu_pos.ne']
    have hu₁_zero : Manifold.submanifoldFDeriv N r x u₁ = 0 := by
      change Manifold.submanifoldFDeriv N r x (c₀ • u) = 0
      rw [map_smul, hu, smul_zero]
    have hxU : x ∈ U := hN_U hxN
    have hxK : x ∈ K := subset_closure (hN_U₁ hxN)
    have hlt_norm : ‖h x - x‖ < ε x := Manifold.norm_sub_lt_of_submanifoldC1Norm_lt (hbound x hxN)
    have hh_diff : DifferentiableWithinAt ℝ h N x := hh.differentiableWithinAt le_rfl hxN
    let v : EuclideanSpace ℝ (Fin n) := Manifold.submanifoldFDeriv N h x u₁
    have hvu : ‖v - (u₁ : EuclideanSpace ℝ (Fin n))‖ < ε x :=
      Manifold.norm_submanifoldFDeriv_sub_lt_of_submanifoldC1Norm_lt
        hh_diff (hbound x hxN) u₁.2 hu₁_norm
    have hv_tan : v ∈ Manifold.euclideanTangentSubspace M (h x) :=
      Manifold.submanifoldFDeriv_mem_tangent hh_diff hh.mapsTo u₁
    have hdrv : fderiv ℝ r (h x) v = v :=
      hU.fderiv_apply_of_mem_tangent hq (hh.mapsTo hxN) hv_tan
    have hr_diff : DifferentiableAt ℝ r x := hU.differentiableAt hq hxU
    have hdr_u :
        Manifold.submanifoldFDeriv N r x u₁ = fderiv ℝ r x (u₁ : EuclideanSpace ℝ (Fin n)) := by
      rw [Manifold.submanifoldFDeriv_eq_of_differentiableAt N hr_diff]
      rfl
    have h1 : ‖fderiv ℝ r x (u₁ : EuclideanSpace ℝ (Fin n)) - fderiv ℝ r x v‖ ≤
        ‖fderiv ℝ r x‖ * ‖(u₁ : EuclideanSpace ℝ (Fin n)) - v‖ := by
      rw [← map_sub]
      exact ContinuousLinearMap.le_opNorm _ _
    have h2 : ‖fderiv ℝ r (h x) v - (u₁ : EuclideanSpace ℝ (Fin n))‖ =
        ‖v - (u₁ : EuclideanSpace ℝ (Fin n))‖ := by
      rw [hdrv]
    have hv_norm : ‖v‖ < 2 := by
      have htri :
          ‖v‖ ≤ ‖v - (u₁ : EuclideanSpace ℝ (Fin n))‖ + ‖(u₁ : EuclideanSpace ℝ (Fin n))‖ := by
        simpa only [sub_add_cancel] using norm_add_le (v - u₁) u₁
      have hε1 : ε x ≤ 1 / 2 := (hε_le_c x).trans (min_le_left _ _)
      linarith
    have h3 : ‖fderiv ℝ r x v - fderiv ℝ r (h x) v‖ < 1 / 8 := by
      have hfd_diff : ‖fderiv ℝ r (h x) - fderiv ℝ r x‖ < 1 / 16 :=
        (hε₂_ctrl x x hxK (by simp)).2 (h x) (hU.subset (hh.mapsTo hxN))
          (hlt_norm.trans_le (hε_le₂ x))
      have hnorm_sub : ‖fderiv ℝ r x v - fderiv ℝ r (h x) v‖ =
          ‖(fderiv ℝ r (h x) - fderiv ℝ r x) v‖ := by
        rw [norm_sub_rev]
        rfl
      rw [hnorm_sub]
      have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ r (h x) - fderiv ℝ r x) v
      have : ‖fderiv ℝ r (h x) - fderiv ℝ r x‖ * ‖v‖ < (1 / 16) * 2 :=
        mul_lt_mul'' hfd_diff hv_norm (norm_nonneg _) (norm_nonneg v)
      linarith
    have htri_total :
        ‖fderiv ℝ r x (u₁ : EuclideanSpace ℝ (Fin n)) - (u₁ : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖fderiv ℝ r x (u₁ : EuclideanSpace ℝ (Fin n)) - fderiv ℝ r x v‖ +
        ‖fderiv ℝ r (h x) v - (u₁ : EuclideanSpace ℝ (Fin n))‖ +
        ‖fderiv ℝ r x v - fderiv ℝ r (h x) v‖ := by
      have h12 := norm_add_le
        (fderiv ℝ r x (u₁ : EuclideanSpace ℝ (Fin n)) - fderiv ℝ r x v)
        (fderiv ℝ r (h x) v - (u₁ : EuclideanSpace ℝ (Fin n)))
      calc
        ‖fderiv ℝ r x (u₁ : EuclideanSpace ℝ (Fin n)) - (u₁ : EuclideanSpace ℝ (Fin n))‖
            = ‖(fderiv ℝ r x (u₁ : EuclideanSpace ℝ (Fin n)) - fderiv ℝ r x v) +
                (fderiv ℝ r (h x) v - (u₁ : EuclideanSpace ℝ (Fin n))) +
                (fderiv ℝ r x v - fderiv ℝ r (h x) v)‖ := by abel_nf
        _ ≤ ‖(fderiv ℝ r x (u₁ : EuclideanSpace ℝ (Fin n)) - fderiv ℝ r x v) +
                (fderiv ℝ r (h x) v - (u₁ : EuclideanSpace ℝ (Fin n)))‖ +
              ‖fderiv ℝ r x v - fderiv ℝ r (h x) v‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h12_lt : ‖fderiv ℝ r x‖ * ‖(u₁ : EuclideanSpace ℝ (Fin n)) - v‖ +
        ‖v - (u₁ : EuclideanSpace ℝ (Fin n))‖ < 1 / 8 := by
      have hvu_symm : ‖(u₁ : EuclideanSpace ℝ (Fin n)) - v‖ < ε x := by
        rwa [norm_sub_rev]
      have hmul : (‖fderiv ℝ r x‖ + 1) * ‖(u₁ : EuclideanSpace ℝ (Fin n)) - v‖ <
          (‖fderiv ℝ r x‖ + 1) * ε x :=
        mul_lt_mul_of_pos_left hvu_symm (by positivity)
      have hctrl : ε₂ x * (‖fderiv ℝ r x‖ + 1) < 1 / 8 :=
        (hε₂_ctrl x x hxK (by simp)).1.trans (by norm_num)
      have hle_ctrl : ε x * (‖fderiv ℝ r x‖ + 1) < 1 / 8 :=
        (mul_le_mul_of_nonneg_right (hε_le₂ x) (by positivity)).trans_lt hctrl
      rw [norm_sub_rev v (u₁ : EuclideanSpace ℝ (Fin n))]
      linarith
    have hfinal :
        ‖fderiv ℝ r x (u₁ : EuclideanSpace ℝ (Fin n)) -
          (u₁ : EuclideanSpace ℝ (Fin n))‖ < 1 / 4 := by
      linarith
    rw [← hdr_u, hu₁_zero, zero_sub, norm_neg, hu₁_norm] at hfinal
    norm_num at hfinal
  have hsmall_N : ∀ x ∈ N, ‖h x - x‖ < 1 / 2 ∧ ∀ z : S, ‖h x - x‖ < q_rad z / 32 := by
    intro x hxN
    have hlt := Manifold.norm_sub_lt_of_submanifoldC1Norm_lt (hbound x hxN)
    refine ⟨lt_of_lt_of_le (hlt.trans_le (hε_le_c x)) (min_le_left _ _), fun z ↦ ?_⟩
    exact lt_of_lt_of_le (hlt.trans_le (hε_le_c x)) ((min_le_right _ _).trans (hc_rad_le z))
  have hbij : Set.BijOn r N M := bijOn_retraction_of_c1_close hq hsM hsN hM_closed hM_def hM hU hN
    hN_U hh hr_inj hS_sub hS_comp q_rad hq_pos hq_sc hsmall_N
  have hdiffeo_of : ∀ {q' : ℕ∞ω}, 1 ≤ q' → q' ≤ q → q' ≤ sM → q' ≤ sN →
      Manifold.IsSubmanifoldDiffeomorphOn q' N M r := by
    intro q' hq'1 hq'q hq'M hq'N
    by_cases hNe : N.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hNe
      have hd_eq : dN = dM :=
        hh.dim_eq_of_nonempty le_rfl hsN hsM hN hM ⟨h x₀, hh.mapsTo hx₀⟩
      subst hd_eq
      exact Manifold.isSubmanifoldDiffeomorphOn_of_bijOn_of_injective_submanifoldFDeriv
        hq'1 hq'N hq'M hN hM hbij ((hU.contDiffOn.of_le hq'q).mono hN_U) hr_inj
    · rw [Set.not_nonempty_iff_eq_empty] at hNe
      subst hNe
      have hMe : M = ∅ := by simpa using hh.bijOn.image_eq.symm
      subst hMe
      exact (Manifold.isSubmanifoldDiffeomorphOn_iff).2
        ⟨Set.bijOn_empty r, contDiffOn_empty,
          ⟨r, Set.mapsTo_empty _ _, ⟨fun _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩,
            contDiffOn_empty⟩⟩
  exact ⟨hN_U, hdiffeo_of le_rfl hq hsM hsN, fun hqM hqN ↦ hdiffeo_of hq le_rfl hqM hqN⟩

/-- **Theorem 2.1 (Valette–Valette, `main.tex` lines 179–182)**:
Let `M ⊂ ℝ^n` be a closed definable `C^2` submanifold and `(U, r)` a definable `C^q` (`1 ≤ q`)
tubular neighborhood of `M`. There exists `ε ∈ 𝒟⁺(ℝ^n)` such that for any definable `C^2`
submanifold `N ⊂ ℝ^n` admitting a `C^1` diffeomorphism `h : N → M` with `|h - id_{|_N}|_1 < ε`,
one has `N ⊆ U`, `r_{|_N} : N → M` is a `C^1` submanifold diffeomorphism, and both `r_{|_N}`
and its inverse are `D`-definable. -/
theorem retraction_diffeomorph_of_c1_close {D : Real.OMinimalStructure}
    {n dM : ℕ} {q : ℕ∞ω} (hq : 1 ≤ q)
    {M U : Set (EuclideanSpace ℝ (Fin n))}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hM_closed : IsClosed M) (hM_def : D.IsDefinableEuclidean M)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 dM M)
    (hU : D.IsDefinableTubularNhds q M U r) :
    ∃ ε : EuclideanSpace ℝ (Fin n) → ℝ,
      D.IsPosDefinableContOn Set.univ ε ∧
      ∀ {dN : ℕ} {N : Set (EuclideanSpace ℝ (Fin n))}
        (_hN_def : D.IsDefinableEuclidean N)
        (_hN : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 dN N)
        {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        (_hh : Manifold.IsSubmanifoldDiffeomorphOn 1 N M h),
        (∀ x ∈ N, Manifold.submanifoldC1Norm N (fun y ↦ h y - y) x < ε x) →
          N ⊆ U ∧ Manifold.IsSubmanifoldDiffeomorphOn 1 N M r ∧
            D.IsDefinableEuclideanMap N r ∧
            D.IsDefinableEuclideanMap M (Function.invFunOn r N) := by
  obtain ⟨ε, hε, hmain⟩ := retraction_isSubmanifoldDiffeomorphOn_c1 hq (by norm_num)
    hM_closed hM_def hM hU
  refine ⟨ε, hε, fun {dN} {N} hN_def hN {h} hh hbound ↦ ?_⟩
  obtain ⟨hNU, hdiffeo, -⟩ := hmain (by norm_num) hN hh hbound
  have hrN_def : D.IsDefinableEuclideanMap N r := hU.isDefinableEuclideanMap.mono hN_def hNU
  have hrInv_def : D.IsDefinableEuclideanMap M (Function.invFunOn r N) :=
    hrN_def.inv_of_bijOn hdiffeo.bijOn (fun _ hy ↦
      ⟨Function.invFunOn_mem (hdiffeo.bijOn.surjOn hy), hdiffeo.bijOn.invOn_invFunOn.2 hy⟩)
  exact ⟨hNU, hdiffeo, hrN_def, hrInv_def⟩

end Papers.arxiv_2403_03164
