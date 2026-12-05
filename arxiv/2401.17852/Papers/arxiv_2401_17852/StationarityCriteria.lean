module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Harold Alcantara, Akiko Takeda,
   "Theoretical Smoothing Frameworks for Nonsmooth Simple Bilevel Problems", arXiv:2401.17852,
   https://arxiv.org/abs/2401.17852, DOI: https://doi.org/10.1287/moor.2024.0405. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17852.BilevelFormulations

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local-Minimizer Stationarity, Partial Subdifferential CQs, and `NNAMCQ` Failure at `ε = 0`

Local-minimizer stationarity, partial subdifferential
regularity criteria, and universal abnormality/failure of `NNAMCQ` at
`ε = 0` (`not_satisfiesVFPsNNAMCQAt_zero`, Section 2.3).
-/

public section

noncomputable section

open Filter Set
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2401_17852

private lemma prodLp_ext {E F : Type*} {p q : WithLp 2 (E × F)}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-! ### 4. Local-Minimizer Stationarity and Constraint Qualification Criteria -/

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma isLocallyLipschitzWithAt_max {H : Type*} [SeminormedAddCommGroup H]
    {K₁ K₂ : ℝ} {φ₁ φ₂ : H → ℝ} {z₀ : H}
    (h₁ : VariationalAnalysis.IsLocallyLipschitzWithAt K₁ φ₁ z₀)
    (h₂ : VariationalAnalysis.IsLocallyLipschitzWithAt K₂ φ₂ z₀) :
    VariationalAnalysis.IsLocallyLipschitzWithAt (K₁ + K₂) (fun z ↦ max (φ₁ z) (φ₂ z)) z₀ := by
  obtain ⟨hK₁, U₁, hU₁, hlip₁⟩ := h₁
  obtain ⟨hK₂, U₂, hU₂, hlip₂⟩ := h₂
  refine ⟨add_nonneg hK₁ hK₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun y hy z hz ↦ ?_⟩
  have hb₁ := abs_le.1 (hlip₁ y hy.1 z hz.1)
  have hb₂ := abs_le.1 (hlip₂ y hy.2 z hz.2)
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;>
    rcases le_total (φ₁ y) (φ₂ y) with hmy | hmy <;>
    rcases le_total (φ₁ z) (φ₂ z) with hmz | hmz <;>
    simp only [max_eq_right hmy, max_eq_left hmy, max_eq_right hmz, max_eq_left hmz] <;>
    linarith

private lemma toReal_clarkeDirDeriv_max_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K₁ K₂ : ℝ} {φ₁ φ₂ : H → ℝ} {z₀ : H}
    (h₁ : VariationalAnalysis.IsLocallyLipschitzWithAt K₁ φ₁ z₀)
    (h₂ : VariationalAnalysis.IsLocallyLipschitzWithAt K₂ φ₂ z₀) (d : H) :
    (VariationalAnalysis.clarkeDirDeriv (fun z ↦ max (φ₁ z) (φ₂ z)) z₀ d).toReal ≤
      max (VariationalAnalysis.clarkeDirDeriv φ₁ z₀ d).toReal
        (VariationalAnalysis.clarkeDirDeriv φ₂ z₀ d).toReal := by
  set r := max (VariationalAnalysis.clarkeDirDeriv φ₁ z₀ d).toReal
    (VariationalAnalysis.clarkeDirDeriv φ₂ z₀ d).toReal
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlt₁ : VariationalAnalysis.clarkeDirDeriv φ₁ z₀ d < ((r + ε : ℝ) : EReal) := by
    rw [← h₁.coe_toReal_clarkeDirDeriv d, EReal.coe_lt_coe_iff]
    linarith [le_max_left (VariationalAnalysis.clarkeDirDeriv φ₁ z₀ d).toReal
      (VariationalAnalysis.clarkeDirDeriv φ₂ z₀ d).toReal]
  have hlt₂ : VariationalAnalysis.clarkeDirDeriv φ₂ z₀ d < ((r + ε : ℝ) : EReal) := by
    rw [← h₂.coe_toReal_clarkeDirDeriv d, EReal.coe_lt_coe_iff]
    linarith [le_max_right (VariationalAnalysis.clarkeDirDeriv φ₁ z₀ d).toReal
      (VariationalAnalysis.clarkeDirDeriv φ₂ z₀ d).toReal]
  have hev₁ := eventually_lt_of_limsup_lt
    (by simpa [VariationalAnalysis.clarkeDirDeriv_def] using hlt₁)
  have hev₂ := eventually_lt_of_limsup_lt
    (by simpa [VariationalAnalysis.clarkeDirDeriv_def] using hlt₂)
  have hsup : VariationalAnalysis.clarkeDirDeriv (fun z ↦ max (φ₁ z) (φ₂ z)) z₀ d ≤
      ((r + ε : ℝ) : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [hev₁, hev₂, prod_mem_prod univ_mem self_mem_nhdsWithin] with p hp₁ hp₂ ⟨_, ht⟩
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hp₁ hp₂
    rw [EReal.coe_le_coe_iff]
    rcases le_total (φ₁ (p.1 + p.2 • d)) (φ₂ (p.1 + p.2 • d)) with hm | hm
    · rw [max_eq_right hm]
      exact (div_le_div_of_nonneg_right (sub_le_sub_left (le_max_right _ _) _) ht.le).trans hp₂.le
    · rw [max_eq_left hm]
      exact (div_le_div_of_nonneg_right (sub_le_sub_left (le_max_left _ _) _) ht.le).trans hp₁.le
  exact EReal.coe_le_coe_iff.1
    (((isLocallyLipschitzWithAt_max h₁ h₂).coe_toReal_clarkeDirDeriv d).le.trans hsup)

private lemma clarkeGradSubdiff_max_subset_convexJoin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {φ₁ φ₂ : H → ℝ} {z₀ : H}
    (h₁ : VariationalAnalysis.IsLocallyLipschitzAt φ₁ z₀)
    (h₂ : VariationalAnalysis.IsLocallyLipschitzAt φ₂ z₀) :
    VariationalAnalysis.clarkeGradSubdiff (fun z ↦ max (φ₁ z) (φ₂ z)) z₀ ⊆
      convexJoin ℝ (VariationalAnalysis.clarkeGradSubdiff φ₁ z₀)
        (VariationalAnalysis.clarkeGradSubdiff φ₂ z₀) := by
  obtain ⟨K₁, hK₁⟩ := h₁; obtain ⟨K₂, hK₂⟩ := h₂
  set A := VariationalAnalysis.clarkeGradSubdiff φ₁ z₀
  set B := VariationalAnalysis.clarkeGradSubdiff φ₂ z₀
  set C := convexJoin ℝ A B
  have hC_conv : Convex ℝ C :=
    (VariationalAnalysis.convex_clarkeGradSubdiff φ₁ z₀).convexJoin
      (VariationalAnalysis.convex_clarkeGradSubdiff φ₂ z₀)
  have hC_comp : IsCompact C := by
    have himg : C = (fun p : ℝ × H × H ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2) ''
        (Icc (0 : ℝ) 1 ×ˢ (A ×ˢ B)) := by
      ext w
      simp only [C, mem_convexJoin, segment_eq_image, Set.mem_image, Set.mem_prod, Prod.exists]
      exact ⟨fun ⟨a, ha, b, hb, θ, hθ, hw⟩ ↦ ⟨θ, a, b, ⟨hθ, ha, hb⟩, hw⟩,
        fun ⟨θ, a, b, ⟨hθ, ha, hb⟩, hw⟩ ↦ ⟨a, ha, b, hb, θ, hθ, hw⟩⟩
    rw [himg]
    exact (isCompact_Icc.prod (hK₁.isCompact_clarkeGradSubdiff.prod
      hK₂.isCompact_clarkeGradSubdiff)).image
      (((continuous_const.sub continuous_fst).smul (continuous_fst.comp continuous_snd)).add
        (continuous_fst.smul (continuous_snd.comp continuous_snd)))
  intro ζ hζ; by_contra hζ_notMem
  obtain ⟨L, u, hL_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point hC_conv hC_comp.isClosed hζ_notMem
  let d : H := (InnerProductSpace.toDual ℝ H).symm L
  have hL_eq : ∀ w : H, L w = ⟪w, d⟫_ℝ := fun w ↦ by rw [real_inner_comm]; simp [d]
  obtain ⟨a, ha, ha_eq⟩ := hK₁.exists_mem_clarkeGradSubdiff_inner_eq d
  obtain ⟨b, hb, hb_eq⟩ := hK₂.exists_mem_clarkeGradSubdiff_inner_eq d
  have ha_lt : (VariationalAnalysis.clarkeDirDeriv φ₁ z₀ d).toReal < u := by
    have h := hL_lt a (subset_convexJoin_left hK₂.nonempty_clarkeGradSubdiff ha)
    rwa [hL_eq, show ⟪a, d⟫_ℝ = (VariationalAnalysis.clarkeDirDeriv φ₁ z₀ d).toReal from by
      rw [← ha_eq, EReal.toReal_coe]] at h
  have hb_lt : (VariationalAnalysis.clarkeDirDeriv φ₂ z₀ d).toReal < u := by
    have h := hL_lt b (subset_convexJoin_right hK₁.nonempty_clarkeGradSubdiff hb)
    rwa [hL_eq, show ⟪b, d⟫_ℝ = (VariationalAnalysis.clarkeDirDeriv φ₂ z₀ d).toReal from by
      rw [← hb_eq, EReal.toReal_coe]] at h
  have hζ_le : ⟪ζ, d⟫_ℝ ≤
      (VariationalAnalysis.clarkeDirDeriv (fun z ↦ max (φ₁ z) (φ₂ z)) z₀ d).toReal :=
    EReal.coe_le_coe_iff.1
      ((hζ d).trans_eq ((isLocallyLipschitzWithAt_max hK₁ hK₂).coe_toReal_clarkeDirDeriv d).symm)
  have hmax_le := toReal_clarkeDirDeriv_max_le hK₁ hK₂ d
  rw [hL_eq] at hu_lt; linarith [max_lt ha_lt hb_lt]

section LocalMinAndCQCriteria

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma isLocallyLipschitzAt_comp_fst {v : E → ℝ} {z₀ : WithLp 2 (E × F)}
    (hv : VariationalAnalysis.IsLocallyLipschitzAt v z₀.fst) :
    VariationalAnalysis.IsLocallyLipschitzAt (fun z : WithLp 2 (E × F) ↦ v z.fst) z₀ := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hv
  refine ⟨K, hK, (fun z : WithLp 2 (E × F) ↦ z.fst) ⁻¹' U,
    prodLp_continuous_fst.continuousAt.preimage_mem_nhds hU,
    fun z₁ hz₁ z₂ hz₂ ↦ (hlip z₁.fst hz₁ z₂.fst hz₂).trans (mul_le_mul_of_nonneg_left ?_ hK)⟩
  have hsq : ‖z₁.fst - z₂.fst‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
    have hnorm : ‖z₁ - z₂‖ ^ 2 = ‖(z₁ - z₂).fst‖ ^ 2 + ‖(z₁ - z₂).snd‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]; rfl
    rw [hnorm]; exact le_add_of_nonneg_right (sq_nonneg _)
  simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma clarkeGradSubdiff_comp_fst_subset (v : E → ℝ) (z₀ : WithLp 2 (E × F)) :
    VariationalAnalysis.clarkeGradSubdiff (fun z : WithLp 2 (E × F) ↦ v z.fst) z₀ ⊆
      prodLpFstLift (VariationalAnalysis.clarkeGradSubdiff v z₀.fst) := by
  have hdir_le : ∀ w : WithLp 2 (E × F),
      VariationalAnalysis.clarkeDirDeriv (fun z : WithLp 2 (E × F) ↦ v z.fst) z₀ w ≤
        VariationalAnalysis.clarkeDirDeriv v z₀.fst w.fst := fun w ↦ by
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    exact limsup_comp_le_of_tendsto
      (((prodLp_continuous_fst.tendsto z₀).comp tendsto_fst).prodMk tendsto_snd)
      (fun q : E × ℝ ↦ (((v (q.1 + q.2 • w.fst) - v q.1) / q.2 : ℝ) : EReal))
  intro ζ hζ; rw [mem_prodLpFstLift_iff]
  refine ⟨fun d ↦ ?_, ?_⟩
  · have h1 := (hζ (WithLp.toLp 2 (d, 0))).trans (hdir_le (WithLp.toLp 2 (d, 0)))
    rw [innerSL_apply_apply, WithLp.prod_inner_apply] at h1
    rw [innerSL_apply_apply]; simpa using h1
  · have h2 := (hζ (WithLp.toLp 2 (0, ζ.snd))).trans (hdir_le (WithLp.toLp 2 (0, ζ.snd)))
    rw [innerSL_apply_apply, WithLp.prod_inner_apply] at h2
    simp only [WithLp.toLp_fst, inner_zero_right, zero_add,
      VariationalAnalysis.clarkeDirDeriv_zero_right, EReal.coe_nonpos] at h2
    exact real_inner_self_nonpos.1 h2

private lemma isLocallyLipschitzAt_sub_bilevelValueFun_sub
    {Y : Set F} {g : WithLp 2 (E × F) → ℝ} (c : ℝ) {z₀ : WithLp 2 (E × F)}
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun z : WithLp 2 (E × F) ↦ g z - bilevelValueFun Y g z.fst - c) z₀ := by
  have hfn : (fun z : WithLp 2 (E × F) ↦ g z - bilevelValueFun Y g z.fst - c) =
      (g + -fun z : WithLp 2 (E × F) ↦ bilevelValueFun Y g z.fst) + fun _ ↦ -c := by
    ext z; simp [sub_eq_add_neg]
  rw [hfn]
  exact (hg.add (isLocallyLipschitzAt_comp_fst hv).neg).add
    ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩

private lemma clarkeGradSubdiff_sub_bilevelValueFun_subset [CompleteSpace E] [CompleteSpace F]
    {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {c : ℝ} {z₀ : WithLp 2 (E × F)}
    (hg : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst) :
    VariationalAnalysis.clarkeGradSubdiff
        (fun z : WithLp 2 (E × F) ↦ g z - bilevelValueFun Y g z.fst - c) z₀ ⊆
      VariationalAnalysis.clarkeGradSubdiff g z₀ -
        prodLpFstLift (VariationalAnalysis.clarkeGradSubdiff (bilevelValueFun Y g) z₀.fst) := by
  let ψv : WithLp 2 (E × F) → ℝ := fun z ↦ bilevelValueFun Y g z.fst
  have hconst : HasStrictFDerivAt (fun _ : WithLp 2 (E × F) ↦ -c)
      (innerSL ℝ (0 : WithLp 2 (E × F))) z₀ := by rw [map_zero]; exact hasStrictFDerivAt_const _ _
  have hfn : (fun z : WithLp 2 (E × F) ↦ g z - bilevelValueFun Y g z.fst - c) =
      (g + -ψv) + fun _ ↦ -c := by ext z; simp only [ψv, Pi.add_apply, Pi.neg_apply]; ring
  rw [hfn, VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hconst]
  intro ζ hζ
  have hζ' : ζ ∈ VariationalAnalysis.clarkeGradSubdiff (g + -ψv) z₀ := by simpa using hζ
  obtain ⟨ζg, hζg, u, hu, rfl⟩ := Set.mem_add.1
    (VariationalAnalysis.clarkeGradSubdiff_add_subset hg (isLocallyLipschitzAt_comp_fst hv).neg hζ')
  rw [VariationalAnalysis.clarkeGradSubdiff_neg, Set.mem_neg] at hu
  exact Set.mem_sub.2 ⟨ζg, hζg, -u, clarkeGradSubdiff_comp_fst_subset _ z₀ hu, by abel⟩

/-- Every local minimizer `z₀` of `(VFP_ε)` on finite-dimensional real inner product spaces `E, F`
with convex constraint sets `X, Y`, locally Lipschitz functions `f, g` at `z₀` and
`bilevelValueFun Y g` at `z₀.fst`, and satisfying `NNAMCQ` at `z₀` is a Clarke stationary point of
`(VFP_ε)`. -/
theorem isVFPStationaryAt_of_isLocalMinOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {X : Set E} {Y : Set F} (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    {f g : WithLp 2 (E × F) → ℝ} {ε : ℝ} {z₀ : WithLp 2 (E × F)}
    (hmin : IsLocalMinOn f (vfpFeasibleSet X Y g ε) z₀)
    (hf_lip : VariationalAnalysis.IsLocallyLipschitzAt f z₀)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    (hcq : SatisfiesVFPsNNAMCQAt X Y g ε z₀) :
    IsVFPStationaryAt X Y f g ε z₀ := by
  obtain ⟨hz₀, hcases⟩ := satisfiesVFPsNNAMCQAt_iff.1 hcq
  have hz₀_prod : z₀ ∈ prodLpSet X Y := vfpFeasibleSet_subset_prodLpSet X Y g ε hz₀
  have hprod_conv : Convex ℝ (prodLpSet X Y) := convex_prodLpSet hX_conv hY_conv
  rcases hcases with hlt | ⟨heq, hnot_abn⟩
  · have hcon_cont : ContinuousAt (fun z : WithLp 2 (E × F) ↦
        g z - bilevelValueFun Y g z.fst - ε) z₀ :=
      (hg_lip.continuousAt.sub (hv_lip.continuousAt.comp prodLp_continuous_fst.continuousAt)).sub
        continuousAt_const
    have hmin_prod : IsLocalMinOn f (prodLpSet X Y) z₀ := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      filter_upwards [hcon_cont.eventually (Iio_mem_nhds hlt),
        eventually_nhdsWithin_iff.1 hmin] with z hz_lt hz_min hz_mem
      rw [mem_prodLpSet_iff] at hz_mem
      exact hz_min (mem_vfpFeasibleSet_iff.2 ⟨hz_mem.1, hz_mem.2, by linarith⟩)
    obtain ⟨ζf, hζf, ν, hν, hsum⟩ := Set.mem_add.1 <|
      VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn
        hprod_conv hz₀_prod hf_lip hmin_prod
    obtain ⟨ζg, hζg⟩ := hg_lip.nonempty_clarkeGradSubdiff
    obtain ⟨ξv, hξv⟩ := hv_lip.nonempty_clarkeGradSubdiff
    exact isVFPStationaryAt_iff.2
      ⟨hz₀, 0, le_rfl, zero_mul _, ζf, hζf, ζg, hζg, ξv, hξv, ν, hν, by simpa using hsum⟩
  · let φ₁ : WithLp 2 (E × F) → ℝ := fun z ↦ f z - f z₀
    let φ₂ : WithLp 2 (E × F) → ℝ := fun z ↦ g z - bilevelValueFun Y g z.fst - ε
    let Φ : WithLp 2 (E × F) → ℝ := fun z ↦ max (φ₁ z) (φ₂ z)
    have hΦ_min : IsLocalMinOn Φ (prodLpSet X Y) z₀ := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
      filter_upwards [eventually_nhdsWithin_iff.1 hmin] with z hz_min hz_mem
      rw [show Φ z₀ = 0 by simp [Φ, φ₁, φ₂, heq]]; rw [mem_prodLpSet_iff] at hz_mem
      by_cases hfeas : g z - bilevelValueFun Y g z.fst ≤ ε
      · exact (sub_nonneg.2 (hz_min (mem_vfpFeasibleSet_iff.2 ⟨hz_mem.1, hz_mem.2, hfeas⟩))).trans
          (le_max_left _ _)
      · exact (sub_nonneg.2 (not_le.1 hfeas).le).trans (le_max_right _ _)
    have hφ₁_lip : VariationalAnalysis.IsLocallyLipschitzAt φ₁ z₀ := by
      rw [show φ₁ = f + fun _ ↦ -f z₀ from funext fun _ ↦ sub_eq_add_neg _ _]
      exact hf_lip.add ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩
    have hφ₂_lip : VariationalAnalysis.IsLocallyLipschitzAt φ₂ z₀ :=
      isLocallyLipschitzAt_sub_bilevelValueFun_sub ε hg_lip hv_lip
    have hΦ_lip : VariationalAnalysis.IsLocallyLipschitzAt Φ z₀ := by
      obtain ⟨K₁, hK₁⟩ := hφ₁_lip; obtain ⟨K₂, hK₂⟩ := hφ₂_lip
      exact ⟨K₁ + K₂, isLocallyLipschitzWithAt_max hK₁ hK₂⟩
    obtain ⟨ζ, hζ, ν₀, hν₀, hsum₀⟩ := Set.mem_add.1 <|
      VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn
        hprod_conv hz₀_prod hΦ_lip hΦ_min
    obtain ⟨ζ₁, hζ₁, ζ₂, hζ₂, hseg⟩ :=
      mem_convexJoin.1 (clarkeGradSubdiff_max_subset_convexJoin hφ₁_lip hφ₂_lip hζ)
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hcomb⟩ := segment_eq_image ℝ ζ₁ ζ₂ ▸ hseg
    have hζ₁_f : ζ₁ ∈ VariationalAnalysis.clarkeGradSubdiff f z₀ := by
      have hconst : HasStrictFDerivAt (fun _ : WithLp 2 (E × F) ↦ -f z₀)
          (innerSL ℝ (0 : WithLp 2 (E × F))) z₀ := by
        rw [map_zero]; exact hasStrictFDerivAt_const _ _
      rw [show φ₁ = f + fun _ ↦ -f z₀ from funext fun _ ↦ sub_eq_add_neg _ _,
        VariationalAnalysis.clarkeGradSubdiff_add_eq_of_hasStrictFDerivAt hconst] at hζ₁
      simpa using hζ₁
    obtain ⟨ζg, hζg, _, ⟨ξv, hξv, rfl⟩, rfl⟩ := Set.mem_sub.1
      (clarkeGradSubdiff_sub_bilevelValueFun_subset hg_lip hv_lip hζ₂)
    dsimp only at hcomb
    have hθ_ne : θ ≠ 1 := fun hθ_eq ↦ hnot_abn <| isAbnormalVFPZeroAt_iff_exists.2 <|
      ⟨ζg, hζg, ξv, hξv, ν₀, hν₀, by
        rw [← hcomb, hθ_eq, sub_self, zero_smul, one_smul, zero_add] at hsum₀; exact hsum₀⟩
    have h1mθ_pos : 0 < 1 - θ := sub_pos.2 (lt_of_le_of_ne hθ1 hθ_ne)
    refine isVFPStationaryAt_iff.2
      ⟨hz₀, θ / (1 - θ), div_nonneg hθ0 h1mθ_pos.le, by rw [heq, mul_zero],
      ζ₁, hζ₁_f, ζg, hζg, ξv, hξv, (1 - θ)⁻¹ • ν₀,
      VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.2 h1mθ_pos.le) hν₀, ?_⟩
    have hscale := congr_arg ((1 - θ)⁻¹ • ·) hsum₀
    rw [← hcomb, smul_add, smul_add, smul_smul, smul_smul, smul_zero,
      inv_mul_cancel₀ h1mθ_pos.ne', one_smul, inv_mul_eq_div, smul_sub] at hscale
    simpa [add_sub_assoc] using hscale

/-- Product partial Clarke generalized gradient inclusion under Clarke regularity. -/
theorem fst_mem_partialClarkeGradX_and_snd_mem_partialClarkeGradY_of_isClarkeRegularAt
    {g : WithLp 2 (E × F) → ℝ} {x₀ : E} {y₀ : F}
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g (WithLp.toLp 2 (x₀, y₀)))
    (hg_reg : IsClarkeRegularAt g (WithLp.toLp 2 (x₀, y₀)))
    {ζ : WithLp 2 (E × F)}
    (hζ : ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) :
    ζ.fst ∈ partialClarkeGradX g x₀ y₀ ∧ ζ.snd ∈ partialClarkeGradY g x₀ y₀ := by
  obtain ⟨K, hK_nn, U, hU, hlip⟩ := hg_lip
  have hprod_norm : ∀ (a : E) (b : F), a = 0 ∨ b = 0 →
      ‖WithLp.toLp 2 (a, b)‖ = ‖a‖ + ‖b‖ := fun a b hab ↦ by
    have hsq : ‖WithLp.toLp 2 (a, b)‖ ^ 2 = (‖a‖ + ‖b‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]; rcases hab with rfl | rfl <;> simp
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b))]
      using congrArg Real.sqrt hsq
  have hy_cont : Continuous (fun y' : F ↦ WithLp.toLp 2 (x₀, y')) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous.comp
      (continuous_const.prodMk continuous_id)
  have hKx : VariationalAnalysis.IsLocallyLipschitzWithAt K
      (fun x' : E ↦ g (WithLp.toLp 2 (x', y₀))) x₀ :=
    ⟨hK_nn, (fun x' : E ↦ WithLp.toLp 2 (x', y₀)) ⁻¹' U,
      (prodLp_continuous_toLp_left y₀).continuousAt.preimage_mem_nhds hU,
      fun x₁ hx₁ x₂ hx₂ ↦ (hlip _ hx₁ _ hx₂).trans <| le_of_eq <| by
        rw [show WithLp.toLp 2 (x₁, y₀) - WithLp.toLp 2 (x₂, y₀) =
          WithLp.toLp 2 (x₁ - x₂, (0 : F)) from prodLp_ext rfl (sub_self y₀),
          hprod_norm _ _ (Or.inr rfl), norm_zero, add_zero]⟩
  have hKy : VariationalAnalysis.IsLocallyLipschitzWithAt K
      (fun y' : F ↦ g (WithLp.toLp 2 (x₀, y'))) y₀ :=
    ⟨hK_nn, (fun y' : F ↦ WithLp.toLp 2 (x₀, y')) ⁻¹' U,
      hy_cont.continuousAt.preimage_mem_nhds hU,
      fun y₁ hy₁ y₂ hy₂ ↦ (hlip _ hy₁ _ hy₂).trans <| le_of_eq <| by
        rw [show WithLp.toLp 2 (x₀, y₁) - WithLp.toLp 2 (x₀, y₂) =
          WithLp.toLp 2 ((0 : E), y₁ - y₂) from prodLp_ext (sub_self x₀) rfl,
          hprod_norm _ _ (Or.inl rfl), norm_zero, zero_add]⟩
  rw [mem_partialClarkeGradX_iff, mem_partialClarkeGradY_iff]
  refine ⟨fun d ↦ ?_, fun e ↦ ?_⟩
  · have hR : VariationalAnalysis.HasRightDirDerivAt (fun x' : E ↦ g (WithLp.toLp 2 (x', y₀)))
        x₀ d (VariationalAnalysis.clarkeDirDeriv g (WithLp.toLp 2 (x₀, y₀))
          (WithLp.toLp 2 (d, 0))).toReal :=
      (hg_reg.hasRightDirDerivAt_toReal (WithLp.toLp 2 (d, 0))).congr fun t ↦ by
        rw [show WithLp.toLp 2 (x₀, y₀) + t • WithLp.toLp 2 (d, 0) =
          WithLp.toLp 2 (x₀ + t • d, y₀) from prodLp_ext (by simp) (by simp)]
    have h1 := hζ (WithLp.toLp 2 (d, 0))
    rw [← (VariationalAnalysis.IsLocallyLipschitzWithAt.coe_toReal_clarkeDirDeriv
      ⟨hK_nn, U, hU, hlip⟩ _), innerSL_apply_apply, WithLp.prod_inner_apply] at h1
    simp only [inner_zero_right, add_zero, EReal.coe_le_coe_iff] at h1
    rw [innerSL_apply_apply, ← hKx.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff]
    exact h1.trans (HasRightDirDerivAt.le_toReal_clarkeDirDeriv ⟨K, hKx⟩ hR)
  · have hR : VariationalAnalysis.HasRightDirDerivAt (fun y' : F ↦ g (WithLp.toLp 2 (x₀, y')))
        y₀ e (VariationalAnalysis.clarkeDirDeriv g (WithLp.toLp 2 (x₀, y₀))
          (WithLp.toLp 2 (0, e))).toReal :=
      (hg_reg.hasRightDirDerivAt_toReal (WithLp.toLp 2 (0, e))).congr fun t ↦ by
        rw [show WithLp.toLp 2 (x₀, y₀) + t • WithLp.toLp 2 (0, e) =
          WithLp.toLp 2 (x₀, y₀ + t • e) from prodLp_ext (by simp) (by simp)]
    have h1 := hζ (WithLp.toLp 2 (0, e))
    rw [← (VariationalAnalysis.IsLocallyLipschitzWithAt.coe_toReal_clarkeDirDeriv
      ⟨hK_nn, U, hU, hlip⟩ _), innerSL_apply_apply, WithLp.prod_inner_apply] at h1
    simp only [inner_zero_right, zero_add, EReal.coe_le_coe_iff] at h1
    rw [innerSL_apply_apply, ← hKy.coe_toReal_clarkeDirDeriv e, EReal.coe_le_coe_iff]
    exact h1.trans (HasRightDirDerivAt.le_toReal_clarkeDirDeriv ⟨K, hKy⟩ hR)

/-- Convex specialization of product partial Clarke subdifferential inclusion on open sets in finite
dimensions: `∂g(x₀, y₀) ⊆ ∂_x g(x₀, y₀) × ∂_y g(x₀, y₀)`. -/
theorem fst_mem_partialClarkeGradX_and_snd_mem_partialClarkeGradY_of_convexOn
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {Ω : Set (WithLp 2 (E × F))} (hΩ : IsOpen Ω) {g : WithLp 2 (E × F) → ℝ}
    {x₀ : E} {y₀ : F} (hz₀ : WithLp.toLp 2 (x₀, y₀) ∈ Ω) (hconv : ConvexOn ℝ Ω g)
    {ζ : WithLp 2 (E × F)}
    (hζ : ζ ∈ VariationalAnalysis.clarkeGradSubdiff g (WithLp.toLp 2 (x₀, y₀))) :
    ζ.fst ∈ partialClarkeGradX g x₀ y₀ ∧ ζ.snd ∈ partialClarkeGradY g x₀ y₀ := by
  have hc_on : ContinuousOn g Ω := hΩ.interior_eq ▸ hconv.continuousOn_interior
  have hex_cont : ∃ z ∈ Ω, ContinuousAt g z :=
    ⟨WithLp.toLp 2 (x₀, y₀), hz₀, (hc_on _ hz₀).continuousAt (hΩ.mem_nhds hz₀)⟩
  have hlipOn : LocallyLipschitzOn Ω g :=
    ((hconv.continuousOn_tfae hΩ ⟨WithLp.toLp 2 (x₀, y₀), hz₀⟩).out 3 1).mp hex_cont
  obtain ⟨K₀, U₀, hU₀_nhds, hK₀⟩ := hlipOn hz₀
  rw [nhdsWithin_eq_nhds.2 (hΩ.mem_nhds hz₀)] at hU₀_nhds
  exact fst_mem_partialClarkeGradX_and_snd_mem_partialClarkeGradY_of_isClarkeRegularAt
    ⟨K₀, K₀.coe_nonneg, U₀, hU₀_nhds, fun y hy z hz ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hK₀.dist_le_mul y hy z hz⟩
    (isClarkeRegularAt_of_convexOn hΩ hz₀ hconv) hζ

/-- Sufficient criterion for `ENNAMCQ` at `z₀ ∈ prodLpSet X Y` with `0 < ε`. -/
theorem satisfiesVFPsENNAMCQAt_of_partialClarkeGrad
    {X : Set E} {Y : Set F} {g : WithLp 2 (E × F) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {z₀ : WithLp 2 (E × F)} (hz₀ : z₀ ∈ prodLpSet X Y)
    (hpart : ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff g z₀,
      ζ.fst ∈ partialClarkeGradX g z₀.fst z₀.snd ∧ ζ.snd ∈ partialClarkeGradY g z₀.fst z₀.snd)
    (hstat_opt : (0 : F) ∈ partialClarkeGradY g z₀.fst z₀.snd +
        VariationalAnalysis.convexNormalCone Y z₀.snd →
      z₀.snd ∈ bilevelArgminSet Y g z₀.fst) :
    SatisfiesVFPsENNAMCQAt X Y g ε z₀ := by
  refine satisfiesVFPsENNAMCQAt_iff.2 ⟨hz₀, ?_⟩
  rcases lt_or_ge (g z₀ - bilevelValueFun Y g z₀.fst - ε) 0 with hlt | hge
  · exact Or.inl hlt
  · refine Or.inr ⟨hge, fun habn ↦ ?_⟩
    obtain ⟨ζg, hζg, _, _, ν, hν, hsum⟩ := isAbnormalVFPZeroAt_iff_exists.1 habn
    have h0_mem : (0 : F) ∈ partialClarkeGradY g z₀.fst z₀.snd +
        VariationalAnalysis.convexNormalCone Y z₀.snd :=
      Set.mem_add.2 ⟨ζg.snd, (hpart ζg hζg).2, ν.snd,
        (mem_convexNormalCone_prodLpSet_iff.1 hν).2, by simpa using congr_arg WithLp.snd hsum⟩
    have hv_eq : bilevelValueFun Y g z₀.fst = g z₀ := by
      rw [bilevelValueFun_eq_of_mem_bilevelArgminSet (hstat_opt h0_mem), toLp_fst_snd]
    linarith

/-- Convex-in-`y` specialization of `satisfiesVFPsENNAMCQAt_of_partialClarkeGrad` on an open
neighborhood `O_Y ⊇ Y`. -/
theorem satisfiesVFPsENNAMCQAt_of_partialClarkeGrad_of_convexOn
    {X : Set E} {O_Y Y : Set F} (hO_Y : IsOpen O_Y) (hYO : Y ⊆ O_Y)
    {g : WithLp 2 (E × F) → ℝ} {ε : ℝ} (hε : 0 < ε)
    {z₀ : WithLp 2 (E × F)} (hz₀ : z₀ ∈ prodLpSet X Y)
    (hpart : ∀ ζ ∈ VariationalAnalysis.clarkeGradSubdiff g z₀,
      ζ.fst ∈ partialClarkeGradX g z₀.fst z₀.snd ∧ ζ.snd ∈ partialClarkeGradY g z₀.fst z₀.snd)
    (hconv : ConvexOn ℝ O_Y (fun y ↦ g (WithLp.toLp 2 (z₀.fst, y))))
    (hcont : ContinuousOn (fun y ↦ g (WithLp.toLp 2 (z₀.fst, y))) O_Y) :
    SatisfiesVFPsENNAMCQAt X Y g ε z₀ := by
  refine satisfiesVFPsENNAMCQAt_of_partialClarkeGrad hε hz₀ hpart fun h0 ↦ ?_
  obtain ⟨η, hη, ν₂, hν₂, hsum⟩ := Set.mem_add.1 h0
  rw [mem_partialClarkeGradY_iff] at hη
  have hy₀_mem : z₀.snd ∈ Y := (mem_prodLpSet_iff.1 hz₀).2
  refine mem_bilevelArgminSet_iff.2 ⟨hy₀_mem, fun y hy ↦ ?_⟩
  change g (WithLp.toLp 2 (z₀.fst, z₀.snd)) ≤ g (WithLp.toLp 2 (z₀.fst, y))
  suffices hsub : ⟪η, y - z₀.snd⟫_ℝ ≤
      g (WithLp.toLp 2 (z₀.fst, y)) - g (WithLp.toLp 2 (z₀.fst, z₀.snd)) by
    have hnorm_le := hν₂.2 y hy
    rw [eq_neg_of_add_eq_zero_left hsum, inner_neg_left] at hsub; linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let φ : F → ℝ := fun u ↦ g (WithLp.toLp 2 (z₀.fst, u))
  have hy₀_O : z₀.snd ∈ O_Y := hYO hy₀_mem; have hy_O : y ∈ O_Y := hYO hy
  have hval : z₀.snd + (y - z₀.snd) = y := add_sub_cancel z₀.snd y
  have hadd : ContinuousAt (fun u : F ↦ u + (y - z₀.snd)) z₀.snd :=
    (continuous_id.add continuous_const).continuousAt
  have hcont_y₀ : ContinuousAt φ z₀.snd := (hcont z₀.snd hy₀_O).continuousAt (hO_Y.mem_nhds hy₀_O)
  have hcont_y : ContinuousAt (fun u : F ↦ φ (u + (y - z₀.snd))) z₀.snd :=
    ContinuousAt.comp (g := φ) (f := fun u : F ↦ u + (y - z₀.snd))
      (by rw [hval]; exact (hcont y hy_O).continuousAt (hO_Y.mem_nhds hy_O)) hadd
  have hnhds : ∀ᶠ u in 𝓝 z₀.snd, φ (u + (y - z₀.snd)) - φ u < φ y - φ z₀.snd + δ :=
    (hcont_y.sub hcont_y₀).tendsto.eventually
      (gt_mem_nhds (by change φ (z₀.snd + (y - z₀.snd)) - φ z₀.snd < _; rw [hval]; linarith))
  have huO : ∀ᶠ u in 𝓝 z₀.snd, u ∈ O_Y := hO_Y.mem_nhds hy₀_O
  have huyO : ∀ᶠ u in 𝓝 z₀.snd, u + (y - z₀.snd) ∈ O_Y :=
    hadd.tendsto.eventually (hO_Y.mem_nhds (by simpa [hval] using hy_O))
  have hdir : VariationalAnalysis.clarkeDirDeriv φ z₀.snd (y - z₀.snd) ≤
      ((φ y - φ z₀.snd + δ : ℝ) : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (hnhds.and (huO.and huyO)) (Ioo_mem_nhdsGT zero_lt_one)] with
      p ⟨⟨hdiff, hpO, hpyO⟩, ht₀, ht₁⟩
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht₀]
    have hcomb : p.1 + p.2 • (y - z₀.snd) = (1 - p.2) • p.1 + p.2 • (p.1 + (y - z₀.snd)) := by
      rw [sub_smul, one_smul, smul_add]; abel
    have hcvx := hconv.2 hpO hpyO (sub_nonneg.2 ht₁.le) ht₀.le (sub_add_cancel 1 p.2)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx; linarith [mul_lt_mul_of_pos_left hdiff ht₀]
  exact EReal.coe_le_coe_iff.1 ((hη (y - z₀.snd)).trans hdir)

/-- At every bilevel-feasible point `z₀ ∈ bilevelFeasibleSet X Y g`, `z₀` is a local minimizer of
`z ↦ g z - v(z.fst)` on `prodLpSet X Y`, so `IsAbnormalVFPZeroAt X Y g z₀` holds. -/
theorem isAbnormalVFPZeroAt_of_mem_bilevelFeasibleSet [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {Y : Set F} (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    {g : WithLp 2 (E × F) → ℝ} {z₀ : WithLp 2 (E × F)}
    (hz₀ : z₀ ∈ bilevelFeasibleSet X Y g)
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    (hbdd : ∀ᶠ x in 𝓝 z₀.fst, x ∈ X → BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) :
    IsAbnormalVFPZeroAt X Y g z₀ := by
  let ψ : WithLp 2 (E × F) → ℝ := fun z ↦ g z - bilevelValueFun Y g z.fst - 0
  have hz₀_prod : z₀ ∈ prodLpSet X Y :=
    mem_prodLpSet_iff.2 ⟨(mem_bilevelFeasibleSet_iff.1 hz₀).1,
      bilevelArgminSet_subset Y g z₀.fst (mem_bilevelFeasibleSet_iff.1 hz₀).2⟩
  have hψ_z₀ : ψ z₀ = 0 := by
    simp only [ψ, sub_zero]
    rw [bilevelValueFun_eq_of_mem_bilevelArgminSet (mem_bilevelFeasibleSet_iff.1 hz₀).2,
      toLp_fst_snd, sub_self]
  have hψ_min : IsLocalMinOn ψ (prodLpSet X Y) z₀ := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    filter_upwards [prodLp_continuous_fst.continuousAt.eventually hbdd] with z hzb hz_mem
    rw [hψ_z₀]; rw [mem_prodLpSet_iff] at hz_mem
    have hle := bilevelValueFun_le_of_mem (hzb hz_mem.1) hz_mem.2
    rw [toLp_fst_snd] at hle; simp only [ψ, sub_zero]; linarith
  obtain ⟨ζ, hζ, ν, hν, hsum⟩ := Set.mem_add.1 <|
    VariationalAnalysis.zero_mem_clarkeGradSubdiff_add_convexNormalCone_of_isLocalMinOn
      (convex_prodLpSet hX_conv hY_conv) hz₀_prod
      (isLocallyLipschitzAt_sub_bilevelValueFun_sub 0 hg_lip hv_lip) hψ_min
  exact isAbnormalVFPZeroAt_iff.2 <| Set.mem_add.2
    ⟨ζ, clarkeGradSubdiff_sub_bilevelValueFun_subset hg_lip hv_lip hζ, ν, hν, hsum⟩

/-- Failure of `NNAMCQ` for the exact value-function reformulation `(VFP)` (`ε = 0`). -/
theorem not_satisfiesVFPsNNAMCQAt_zero [CompleteSpace E] [CompleteSpace F]
    {X : Set E} {Y : Set F} (hX_conv : Convex ℝ X) (hY_conv : Convex ℝ Y)
    {g : WithLp 2 (E × F) → ℝ} {z₀ : WithLp 2 (E × F)}
    (hg_lip : VariationalAnalysis.IsLocallyLipschitzAt g z₀)
    (hv_lip : VariationalAnalysis.IsLocallyLipschitzAt (bilevelValueFun Y g) z₀.fst)
    (hbdd : ∀ᶠ x in 𝓝 z₀.fst, x ∈ X → BddBelow ((fun y ↦ g (WithLp.toLp 2 (x, y))) '' Y)) :
    ¬ SatisfiesVFPsNNAMCQAt X Y g 0 z₀ := by
  intro hcq
  obtain ⟨hz₀, hcases⟩ := satisfiesVFPsNNAMCQAt_iff.1 hcq
  have hz₀_mem := mem_vfpFeasibleSet_iff.1 hz₀
  have hbdd₀ : BddBelow ((fun y ↦ g (WithLp.toLp 2 (z₀.fst, y))) '' Y) :=
    hbdd.self_of_nhds hz₀_mem.1
  have hv_le : bilevelValueFun Y g z₀.fst ≤ g z₀ := by
    simpa [toLp_fst_snd] using bilevelValueFun_le_of_mem hbdd₀ hz₀_mem.2.1
  rcases hcases with hlt | ⟨_, hnot_abn⟩
  · linarith
  · refine hnot_abn (isAbnormalVFPZeroAt_of_mem_bilevelFeasibleSet hX_conv hY_conv
      (mem_bilevelFeasibleSet_iff.2 ⟨hz₀_mem.1,
        (mem_bilevelArgminSet_iff_eq_bilevelValueFun hbdd₀).2 ⟨hz₀_mem.2.1, ?_⟩⟩)
      hg_lip hv_lip hbdd)
    rw [toLp_fst_snd]; linarith

end LocalMinAndCQCriteria

end Papers.arxiv_2401_17852
