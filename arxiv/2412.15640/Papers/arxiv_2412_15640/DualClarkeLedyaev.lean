module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Hamamdjiev, Milen Ivanov, Nadia
   Zlateva, "A primal approach to the Clarke-Ledyaev inequality", arXiv:2412.15640,
   https://arxiv.org/abs/2412.15640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15640.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import Papers.arxiv_2412_15640.DualityBridge
import Papers.arxiv_2412_15640.PrimalClarkeLedyaev
import TauCeti.Data.EReal.Operations

/-!
# Dual Clarke–Ledyaev Inequality (`thm:DualCLI`)

This module formalizes Section 4 (`sec:proof`) and Theorem `thm:DualCLI` of Hamamdjiev,
Ivanov, and Zlateva (`arXiv:2412.15640`), deriving the dual Clarke–Ledyaev inequality for any
feasible subdifferential `(P1)`–`(P6)` from `primal_clarke_ledyaev` (`thm:primal-cled`) and
`duality_bridge` (`prop:bridge`) on `X × ℝ`. It also includes concrete intended-domain
instantiation checks verifying non-vacuity of the theorem hypotheses.

## Main declarations

* `Papers.arxiv_2412_15640.clarke_ledyaev_inequality`: the dual Clarke–Ledyaev inequality
  (`thm:DualCLI`, `eq:cled-cond`, `eq:f-xi-local`, `eq:cl-p-A`).
* `Papers.arxiv_2412_15640.clarke_ledyaev_inequality_real_form`: real-valued corollary
  expressing `eq:cl-p-A` directly as
  `r - (f a).toReal < (⨅ x ∈ A, ((p x : ℝ) : EReal)).toReal - p a`.

## Source correspondence

* Section 1 (`thm:DualCLI`, `eq:cled-cond`, `eq:f-xi-local`, `eq:cl-p-A`) and Section 4
  (`sec:proof`) of `main.tex` (`arXiv:2412.15640`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Topology Filter

namespace Papers.arxiv_2412_15640

section DualClarkeLedyaev

private lemma lowerSemicontinuous_sub_linear_snd {X : Type*} [TopologicalSpace X]
    {g : X → EReal} (hg_lsc : LowerSemicontinuous g) (c : ℝ) :
    LowerSemicontinuous (fun p : X × ℝ ↦ g p.1 - ((c * p.2 : ℝ) : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro p hp
  simp only [mem_preimage, mem_Ioi] at hp
  obtain ⟨q, hyq, hq_lt⟩ := EReal.exists_rat_btwn_of_lt hp
  have hadd_lt : (((q : ℝ) + c * p.2 : ℝ) : EReal) < g p.1 := by
    cases hgp : g p.1 with
    | bot => rw [hgp, EReal.bot_sub] at hq_lt; exact (not_lt_bot hq_lt).elim
    | top => exact EReal.coe_lt_top _
    | coe v =>
      rw [hgp, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hq_lt
      rw [EReal.coe_lt_coe_iff]; linarith
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_rat_btwn_of_lt hadd_lt
  rw [EReal.coe_lt_coe_iff] at hr_gt
  have hg_nhds : {z : X × ℝ | ((r : ℝ) : EReal) < g z.1} ∈ 𝓝 p :=
    ((lowerSemicontinuous_iff_isOpen_preimage.mp hg_lsc ((r : ℝ) : EReal)).preimage
      continuous_fst).mem_nhds hr_lt
  have hsnd_nhds : {z : X × ℝ | c * z.2 < (r : ℝ) - (q : ℝ)} ∈ 𝓝 p := by
    refine (isOpen_lt (continuous_const.mul continuous_snd) continuous_const).mem_nhds ?_
    dsimp only [mem_ofPred_eq, Pi.mul_apply]; linarith
  filter_upwards [hg_nhds, hsnd_nhds] with z hgz hsz
  simp only [mem_preimage, mem_Ioi]
  cases hgz_val : g z.1 with
  | bot => rw [hgz_val] at hgz; exact (not_lt_bot hgz).elim
  | top =>
    rw [EReal.top_sub_coe]
    exact lt_of_lt_of_le hyq le_top
  | coe v =>
    rw [hgz_val, EReal.coe_lt_coe_iff] at hgz
    rw [← EReal.coe_sub]
    refine lt_of_lt_of_le hyq (EReal.coe_le_coe_iff.mpr ?_)
    linarith

/-- The dual Clarke–Ledyaev inequality (`thm:DualCLI`, `eq:cled-cond`, `eq:f-xi-local`,
`eq:cl-p-A` of `arXiv:2412.15640`): for any feasible subdifferential `subdiff` on a Banach
space `X`, nonempty closed convex bounded `A ⊆ X`, lower semicontinuous `f : X → EReal` with
`∀ z, f z ≠ ⊥` and `a ∈ dom f`, and `r < sup_{δ > 0} inf f(A_δ)`, for every `ε > 0` there
exist `ξ ∈ [a, A]_ε` and `p ∈ ∂f(ξ)` such that `f(ξ) < max {f(a), r} + ε` and
`inf p(A) - p(a) > r - f(a)`. -/
theorem clarke_ledyaev_inequality
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {subdiff : (X → EReal) → X → Set (StrongDual ℝ X)}
    (hsubdiff : IsFeasibleSubdiff X subdiff)
    {A : Set X} (hA_ne : A.Nonempty) (hA_cl : IsClosed A)
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A)
    {a : X} {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) (ha_top : f a ≠ ⊤)
    {r : ℝ} (hr : (r : EReal) < ⨆ δ ∈ Ioi (0 : ℝ), ⨅ x ∈ enlargement A δ, f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ ∈ enlargement (multidirInterval a A) ε,
      f ξ < ((max (f a).toReal r + ε : ℝ) : EReal) ∧
      ∃ p ∈ subdiff f ξ,
        ((r - (f a).toReal : ℝ) : EReal) <
          (⨅ x ∈ A, ((p x : ℝ) : EReal)) - ((p a : ℝ) : EReal) := by
  obtain ⟨subdiffProd, hsubdiffProd, hP6⟩ := hsubdiff.exists_prod_subdiff
  set ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  rw [lt_iSup_iff] at hr
  rcases hr with ⟨δ₀, hr'⟩
  rw [lt_iSup_iff] at hr'
  rcases hr' with ⟨hδ₀_pos, hI₀⟩
  set I₀ : EReal := ⨅ x ∈ enlargement A δ₀, f x
  have hδ₁_ex : ∃ δ₁ > (0 : ℝ), 4 * δ₁ < ε₀ ∧ δ₁ ≤ δ₀ ∧ ((r + 2 * δ₁ : ℝ) : EReal) < I₀ := by
    cases hI₀_val : I₀ with
    | bot =>
      rw [hI₀_val] at hI₀
      simp at hI₀
    | top =>
      refine ⟨min (ε₀ / 8) δ₀, lt_min (by linarith) hδ₀_pos, ?_, min_le_right _ _, ?_⟩
      · have : min (ε₀ / 8) δ₀ ≤ ε₀ / 8 := min_le_left _ _
        linarith
      · exact EReal.coe_lt_top _
    | coe v =>
      rw [hI₀_val, EReal.coe_lt_coe_iff] at hI₀
      refine ⟨min (min (ε₀ / 8) δ₀) ((v - r) / 3),
        lt_min (lt_min (by linarith) hδ₀_pos) (by linarith), ?_, ?_, ?_⟩
      · have : min (min (ε₀ / 8) δ₀) ((v - r) / 3) ≤ ε₀ / 8 :=
          (min_le_left _ _).trans (min_le_left _ _)
        linarith
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · rw [EReal.coe_lt_coe_iff]
        have : min (min (ε₀ / 8) δ₀) ((v - r) / 3) ≤ (v - r) / 3 := min_le_right _ _
        linarith
  obtain ⟨δ₁, hδ₁_pos, h4δ₁, hδ₁_le_δ₀, hI₀_δ₁⟩ := hδ₁_ex
  have hf_Aδ₁ : ∀ x ∈ enlargement A δ₁, ((r + 2 * δ₁ : ℝ) : EReal) < f x := fun x hx ↦
    lt_of_lt_of_le hI₀_δ₁ (biInf_le f (enlargement_mono A hδ₁_pos.le hδ₁_le_δ₀ hx))
  set fa : ℝ := (f a).toReal
  have hfa_eq : f a = (fa : EReal) := (EReal.coe_toReal ha_top (hf_bot a)).symm
  set r₁ : ℝ := r + δ₁
  set κ : ℝ := r₁ - fa
  set M : ℝ := max |κ| 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_ge_abs : |κ| ≤ M := le_max_left _ _
  set δ : ℝ := min (δ₁ / 2) (min (δ₁ / (2 * M)) (ε₀ / (16 * M)))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos)
    (lt_min (div_pos hδ₁_pos (by positivity)) (div_pos hε₀_pos (by positivity)))
  have hδ_lt_δ₁ : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
  have hδ_le_M1 : δ ≤ δ₁ / (2 * M) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_M2 : δ ≤ ε₀ / (16 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ_abs_lt : δ * |κ| < δ₁ := by
    calc δ * |κ| ≤ (δ₁ / (2 * M)) * M :=
          mul_le_mul hδ_le_M1 hM_ge_abs (abs_nonneg κ) (by positivity)
      _ = δ₁ / 2 := by field_simp [hM_pos.ne']
      _ < δ₁ := half_lt_self hδ₁_pos
  have h2δ_abs_lt : 2 * δ * |κ| < ε₀ / 4 := by
    calc 2 * δ * |κ| ≤ 2 * (ε₀ / (16 * M)) * M := by
          have h1 : 2 * δ ≤ 2 * (ε₀ / (16 * M)) := by linarith
          exact mul_le_mul h1 hM_ge_abs (abs_nonneg κ) (by positivity)
      _ = ε₀ / 8 := by field_simp [hM_pos.ne']; norm_num
      _ < ε₀ / 4 := by linarith
  set B : Set (X × ℝ) := closure (enlargement A δ) ×ˢ Icc (1 - δ) (1 + δ)
  let fTilde : X × ℝ → EReal := fun p ↦ f p.1 - ((κ * p.2 : ℝ) : EReal)
  have hfTilde_lsc : LowerSemicontinuous fTilde := lowerSemicontinuous_sub_linear_snd hf_lsc κ
  have hfTilde_bot : ∀ p : X × ℝ, f p.1 - ((κ * p.2 : ℝ) : EReal) ≠ ⊥ := fun p ↦ by
    cases hfp : f p.1 with
    | bot => exact absurd hfp (hf_bot p.1)
    | top =>
      rw [EReal.top_sub_coe]
      exact top_ne_bot
    | coe w =>
      rw [← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  have hfTilde_a : fTilde (a, (0 : ℝ)) = (fa : EReal) := by
    simp only [fTilde, hfa_eq, mul_zero, EReal.coe_zero, sub_zero]
  have hfTilde_a_top : fTilde (a, (0 : ℝ)) ≠ ⊤ := by
    rw [hfTilde_a]
    exact EReal.coe_ne_top fa
  have hB_ne : B.Nonempty :=
    (hA_ne.mono (subset_enlargement A δ)).closure.prod (nonempty_Icc.mpr (by linarith))
  have hB_cl : IsClosed B := isClosed_closure.prod isClosed_Icc
  have hB_conv : Convex ℝ B := ((convex_enlargement hA_conv δ).closure).prod (convex_Icc _ _)
  have hB_bdd : Bornology.IsBounded B :=
    ((isBounded_enlargement hA_bdd δ).closure).prod (Metric.isBounded_Icc _ _)
  set r'_low : ℝ := (r + 2 * δ₁) - (κ + δ * |κ|)
  have hr'_low_gt : fa < r'_low := by
    dsimp [r'_low, κ, r₁]
    linarith
  set r' : ℝ := min (fa + (r'_low - fa) / 2) (fa + δ / 2)
  have hr'_gt : fa < r' := lt_min (by linarith) (by linarith)
  have hr'_le_low : r' ≤ r'_low := by
    dsimp [r']
    exact le_trans (min_le_left _ _) (by linarith)
  have hr'_lt_δ : r' < fa + δ := by
    dsimp [r']
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hB_inf : (r' : EReal) ≤ ⨅ p ∈ B, fTilde p := by
    refine le_iInf₂ fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ ?_
    have hx₁ : x ∈ enlargement A δ₁ :=
      closure_enlargement_subset_enlargement hδ_pos.le hδ_lt_δ₁ hx
    have hfx : ((r + 2 * δ₁ : ℝ) : EReal) ≤ f x := (hf_Aδ₁ x hx₁).le
    have hκt_le : κ * t ≤ κ + δ * |κ| := by
      have ht1 : 1 - δ ≤ t := ht.1
      have ht2 : t ≤ 1 + δ := ht.2
      have ht_abs : |t - 1| ≤ δ := abs_le.mpr ⟨by linarith [ht1], by linarith [ht2]⟩
      have habs : |κ * (t - 1)| ≤ δ * |κ| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ht_abs (abs_nonneg κ)
      have hsub : κ * t - κ ≤ δ * |κ| := by
        calc κ * t - κ = κ * (t - 1) := by ring
          _ ≤ |κ * (t - 1)| := le_abs_self _
          _ ≤ δ * |κ| := habs
      linarith
    have hlow : (r'_low : EReal) ≤ f x - ((κ * t : ℝ) : EReal) := by
      cases hfz : f x with
      | bot => exact absurd hfz (hf_bot x)
      | top =>
        rw [EReal.top_sub_coe]
        exact le_top
      | coe z =>
        rw [hfz, EReal.coe_le_coe_iff] at hfx
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        dsimp [r'_low]
        linarith
    exact (EReal.coe_le_coe_iff.mpr hr'_le_low).trans hlow
  rcases primal_clarke_ledyaev hB_ne hB_cl hB_conv hB_bdd hfTilde_lsc hfTilde_bot
    hfTilde_a_top hB_inf with ⟨⟨xBar, tBar⟩, h_int, h_val, h_dir⟩
  rcases h_int with ⟨s₀, hs₀, ⟨z, u⟩, ⟨hz_cl, hu_Icc⟩, h_pair⟩
  have hxBar_eq : xBar = a + s₀ • (z - a) := congrArg Prod.fst h_pair
  have htBar_eq : tBar = s₀ * u := by
    have := congrArg Prod.snd h_pair
    simpa using this
  have hxBar_int : xBar ∈ multidirInterval a (closure (enlargement A δ)) :=
    ⟨s₀, hs₀, z, hz_cl, hxBar_eq⟩
  have htBar_mem : tBar ∈ Icc (0 : ℝ) (1 + δ) := by
    have hu_nonneg : 0 ≤ u := by
      have : ε₀ ≤ 1 / 2 := min_le_right _ _
      linarith [hu_Icc.1]
    rw [htBar_eq]
    exact ⟨mul_nonneg hs₀.1 hu_nonneg,
      by simpa using mul_le_mul hs₀.2 hu_Icc.2 hu_nonneg zero_le_one⟩
  have hfTilde_a_toReal : (fTilde (a, (0 : ℝ))).toReal = fa := by
    rw [hfTilde_a, EReal.toReal_coe]
  rw [hfTilde_a_toReal, max_eq_right hr'_gt.le] at h_val
  rw [hfTilde_a_toReal] at h_dir
  have hfTilde_xBar_top : fTilde (xBar, tBar) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top r') h_val
  have hxBar_toReal_le : (fTilde (xBar, tBar)).toReal ≤ r' := by
    have := EReal.toReal_le_toReal h_val (hfTilde_bot _) (EReal.coe_ne_top r')
    simpa using this
  let D : Set (X × ℝ) := (fun x : X ↦ (x - a, (1 : ℝ))) '' A
  have hD_ne : D.Nonempty := hA_ne.image _
  have hD_conv : Convex ℝ D := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ α β hα hβ hαβ
    refine ⟨α • x₁ + β • x₂, hA_conv hx₁ hx₂ hα hβ hαβ, Prod.ext ?_ ?_⟩
    · have h1 : (α + β) • a = a := by rw [hαβ, one_smul]
      calc α • x₁ + β • x₂ - a = (α • x₁ + β • x₂) - (α + β) • a := by rw [h1]
        _ = α • (x₁ - a) + β • (x₂ - a) := by simp only [add_smul, smul_sub]; abel
    · simp [smul_eq_mul, hαβ]
  have hD_bdd : Bornology.IsBounded D := by
    rcases hA_bdd.subset_closedBall a with ⟨R, hR⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨max (max R 0) 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, by simp⟩
    have := hR hx
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    exact this.trans ((le_max_left R 0).trans (le_max_left _ 1))
  have hD_cl : IsClosed D := by
    have hD_eq : D = ((· + a) ⁻¹' A) ×ˢ {(1 : ℝ)} := by
      ext ⟨v, w⟩
      simp only [D, mem_image, Prod.mk.injEq, mem_prod, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl, rfl⟩
        exact ⟨by simpa using hx, rfl⟩
      · rintro ⟨hv, rfl⟩
        exact ⟨v + a, hv, by simp, rfl⟩
    rw [hD_eq]
    exact (hA_cl.preimage (continuous_id.add continuous_const)).prod isClosed_singleton
  have hD_sub_B : enlargement D δ ⊆ ((· - (a, (0 : ℝ))) '' B) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, ⟨b₁, b₂⟩, hb, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hb
    refine ⟨(x + δ • b₁, 1 + δ * b₂), ⟨subset_closure ⟨x, hx, b₁, ?_, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hb.1
    · have habs : -δ ≤ δ * b₂ ∧ δ * b₂ ≤ δ := by
        have h1 : |δ * b₂| ≤ δ := by
          rw [abs_mul, abs_of_pos hδ_pos]
          exact mul_le_of_le_one_right hδ_pos.le hb.2
        exact abs_le.mp h1
      exact ⟨by linarith, by linarith⟩
    · ext
      · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst]; abel
      · simp [smul_eq_mul]
  have h_dir_D : (0 : EReal) < dirDeriv fTilde (xBar, tBar) (enlargement D δ) := by
    have hpos : (0 : EReal) < ((r' - fa : ℝ) : EReal) := EReal.coe_pos.mpr (sub_pos.mpr hr'_gt)
    exact lt_of_lt_of_le (lt_of_lt_of_le hpos h_dir)
      (dirDeriv_antitone_set fTilde (xBar, tBar) hD_sub_B)
  obtain ⟨⟨ξ, s⟩, hξs_ball, _, hfTilde_ξs_top, hξs_val, φ, hφ_mem, hφ_inf⟩ :=
    duality_bridge hfTilde_lsc hfTilde_bot hsubdiffProd hD_ne hD_conv hD_bdd hD_cl
      hfTilde_xBar_top hδ_pos h_dir_D hδ_pos
  have hfTilde_eq_add : fTilde = fun p : X × ℝ ↦ f p.1 + (((-κ) * p.2 : ℝ) : EReal) := by
    ext p
    simp only [fTilde, neg_mul, EReal.coe_neg, sub_eq_add_neg]
  rw [hfTilde_eq_add] at hφ_mem
  obtain ⟨p, hp_sub, hp_eq⟩ := hP6 f hf_lsc hf_bot (-κ) ξ s φ hφ_mem
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, max_lt_iff] at hξs_ball
  obtain ⟨hξ_dist, hs_dist⟩ := hξs_ball
  have hξ_mem : ξ ∈ enlargement (multidirInterval a A) ε := by
    have hξ_enlarg_δ : ξ ∈ enlargement (multidirInterval a (closure (enlargement A δ))) δ := by
      refine ⟨xBar, hxBar_int, δ⁻¹ • (ξ - xBar), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)]
        calc δ⁻¹ * ‖ξ - xBar‖ ≤ δ⁻¹ * δ :=
              mul_le_mul_of_nonneg_left hξ_dist.le (inv_nonneg.mpr hδ_pos.le)
          _ = 1 := inv_mul_cancel₀ hδ_pos.ne'
      · rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
        abel
    have hξ_enlarg_3δ : ξ ∈ enlargement (multidirInterval a A) (2 * δ + δ) :=
      enlargement_multidirInterval_closure_enlargement_subset hδ_pos hδ_pos hξ_enlarg_δ
    exact enlargement_mono _ (by positivity) (by linarith) hξ_enlarg_3δ
  have hfξ_lt : f ξ < ((max fa r + ε : ℝ) : EReal) := by
    have hfTilde_ξs_real : (fTilde (ξ, s)).toReal < fa + 2 * δ := by
      have h1 : (fTilde (ξ, s)).toReal - (fTilde (xBar, tBar)).toReal < δ :=
        (abs_lt.mp hξs_val).2
      linarith
    have hfξ_eq : f ξ = (((f ξ - ((κ * s : ℝ) : EReal)).toReal + κ * s : ℝ) : EReal) := by
      have h_coe : (((f ξ - ((κ * s : ℝ) : EReal)).toReal : ℝ) : EReal) =
          f ξ - ((κ * s : ℝ) : EReal) :=
        EReal.coe_toReal hfTilde_ξs_top (hfTilde_bot (ξ, s))
      cases hfξ_val : f ξ with
      | bot => exact absurd hfξ_val (hf_bot ξ)
      | top =>
        rw [hfξ_val] at h_coe
        rw [EReal.top_sub_coe] at h_coe
        exact absurd h_coe (EReal.coe_ne_top _)
      | coe z =>
        rw [← EReal.coe_sub, EReal.toReal_coe, EReal.coe_eq_coe_iff]
        ring
    rw [hfξ_eq, EReal.coe_lt_coe_iff]
    have hs_bounds : -δ ≤ s ∧ s ≤ 1 + 2 * δ := by
      have h_s := abs_lt.mp hs_dist
      simp only [Prod.snd_sub] at h_s
      have ht1 : 0 ≤ tBar := htBar_mem.1
      have ht2 : tBar ≤ 1 + δ := htBar_mem.2
      exact ⟨by linarith [h_s.1, ht1], by linarith [h_s.2, ht2]⟩
    by_cases hκ_nonneg : 0 ≤ κ
    · have hκs : κ * s ≤ r - fa + δ₁ + 2 * δ * |κ| := by
        have habs_κ : |κ| = κ := abs_of_nonneg hκ_nonneg
        calc κ * s ≤ κ * (1 + 2 * δ) := mul_le_mul_of_nonneg_left hs_bounds.2 hκ_nonneg
          _ = r - fa + δ₁ + 2 * δ * κ := by dsimp [κ, r₁]; ring
          _ = r - fa + δ₁ + 2 * δ * |κ| := by rw [habs_κ]
      have hmax : r ≤ max fa r := le_max_right fa r
      linarith
    · push Not at hκ_nonneg
      have hκs : κ * s ≤ 2 * δ * |κ| := by
        have habs_κ : |κ| = -κ := abs_of_neg hκ_nonneg
        calc κ * s ≤ κ * (-δ) := mul_le_mul_of_nonpos_left hs_bounds.1 hκ_nonneg.le
          _ = δ * (-κ) := by ring
          _ = δ * |κ| := by rw [habs_κ]
          _ ≤ 2 * δ * |κ| := by linarith [mul_nonneg hδ_pos.le (abs_nonneg κ)]
      have hmax : fa ≤ max fa r := le_max_left fa r
      linarith
  have hp_ineq : ((r - fa : ℝ) : EReal) <
      (⨅ x ∈ A, ((p x : ℝ) : EReal)) - ((p a : ℝ) : EReal) := by
    have hinf_bot : (⨅ x ∈ A, ((p x : ℝ) : EReal)) ≠ ⊥ := by
      rcases hA_bdd.subset_closedBall (0 : X) with ⟨R, hR⟩
      have hlow : ((-‖p‖ * max R 0 : ℝ) : EReal) ≤ ⨅ x ∈ A, ((p x : ℝ) : EReal) := by
        refine le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
        have hxR : ‖x‖ ≤ max R 0 := by
          have := hR hx
          rw [Metric.mem_closedBall, dist_zero_right] at this
          exact this.trans (le_max_left R 0)
        have hpx : |p x| ≤ ‖p‖ * max R 0 :=
          (p.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg p))
        linarith [neg_abs_le (p x)]
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlow
    have hinf_top : (⨅ x ∈ A, ((p x : ℝ) : EReal)) ≠ ⊤ := by
      rcases hA_ne with ⟨x₀, hx₀⟩
      exact ne_top_of_le_ne_top (EReal.coe_ne_top (p x₀)) (biInf_le _ hx₀)
    set inf_pA : ℝ := (⨅ x ∈ A, ((p x : ℝ) : EReal)).toReal
    have hinf_eq : (⨅ x ∈ A, ((p x : ℝ) : EReal)) = (inf_pA : EReal) :=
      (EReal.coe_toReal hinf_top hinf_bot).symm
    rw [hinf_eq, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    have h_le_inf : -δ + p a + κ ≤ inf_pA := by
      have h_coe_le : ((-δ + p a + κ : ℝ) : EReal) ≤ ⨅ x ∈ A, ((p x : ℝ) : EReal) := by
        refine le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
        have hφ_x : ((-δ : ℝ) : EReal) < ((φ (x - a, (1 : ℝ)) : ℝ) : EReal) :=
          lt_of_lt_of_le hφ_inf (biInf_le _ ⟨x, hx, rfl⟩)
        rw [EReal.coe_lt_coe_iff, hp_eq (x - a) 1, map_sub] at hφ_x
        linarith
      rwa [hinf_eq, EReal.coe_le_coe_iff] at h_coe_le
    dsimp [κ, r₁] at h_le_inf
    linarith
  exact ⟨ξ, hξ_mem, hfξ_lt, p, hp_sub, hp_ineq⟩

/-- Real-valued corollary of `clarke_ledyaev_inequality` expressing `eq:cl-p-A` directly in `ℝ`. -/
theorem clarke_ledyaev_inequality_real_form
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {subdiff : (X → EReal) → X → Set (StrongDual ℝ X)}
    (hsubdiff : IsFeasibleSubdiff X subdiff)
    {A : Set X} (hA_ne : A.Nonempty) (hA_cl : IsClosed A)
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A)
    {a : X} {f : X → EReal}
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) (ha_top : f a ≠ ⊤)
    {r : ℝ} (hr : (r : EReal) < ⨆ δ ∈ Ioi (0 : ℝ), ⨅ x ∈ enlargement A δ, f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ ∈ enlargement (multidirInterval a A) ε,
      f ξ < ((max (f a).toReal r + ε : ℝ) : EReal) ∧
      ∃ p ∈ subdiff f ξ,
        r - (f a).toReal < (⨅ x ∈ A, ((p x : ℝ) : EReal)).toReal - p a := by
  obtain ⟨ξ, hξ, hfξ, p, hp, hp_ineq⟩ :=
    clarke_ledyaev_inequality hsubdiff hA_ne hA_cl hA_conv hA_bdd hf_lsc hf_bot ha_top hr hε
  refine ⟨ξ, hξ, hfξ, p, hp, ?_⟩
  have hinf_bot : (⨅ x ∈ A, ((p x : ℝ) : EReal)) ≠ ⊥ := by
    rcases hA_bdd.subset_closedBall (0 : X) with ⟨R, hR⟩
    have hlow : ((-‖p‖ * max R 0 : ℝ) : EReal) ≤ ⨅ x ∈ A, ((p x : ℝ) : EReal) := by
      refine le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
      have hxR : ‖x‖ ≤ max R 0 := by
        have := hR hx
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left R 0)
      have hpx : |p x| ≤ ‖p‖ * max R 0 :=
        (p.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxR (norm_nonneg p))
      linarith [neg_abs_le (p x)]
    exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlow
  have hinf_top : (⨅ x ∈ A, ((p x : ℝ) : EReal)) ≠ ⊤ := by
    rcases hA_ne with ⟨x₀, hx₀⟩
    exact ne_top_of_le_ne_top (EReal.coe_ne_top (p x₀)) (biInf_le _ hx₀)
  rw [← EReal.coe_toReal hinf_top hinf_bot, ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hp_ineq
  exact hp_ineq

end DualClarkeLedyaev

/-! ### Non-vacuity inhabitation checks on concrete spaces -/

section NonVacuity

/-- Fréchet subdifferential on a normed space `E` for `EReal`-valued functions. -/
private def frechetSubdiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  {p : StrongDual ℝ E | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
    ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (((f x).toReal + p (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y}

private lemma frechetSubdiff_P1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) (hx : f x = ⊤) :
    frechetSubdiff f x = ∅ := by
  ext p
  simp [frechetSubdiff, hx]

private lemma frechetSubdiff_P2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → EReal) (x : E) (hfg : f =ᶠ[𝓝 x] g) :
    frechetSubdiff f x = frechetSubdiff g x := by
  have hfx : f x = g x := hfg.eq_of_nhds
  ext p
  simp only [frechetSubdiff, mem_ofPred_eq, hfx]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun ε _ ↦ eventually_congr ?_
  filter_upwards [hfg] with y hy
  rw [hy]

private lemma frechetSubdiff_P3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) (U : Set E) (hf_bot : ∀ z, f z ≠ ⊥)
    (hU : U ∈ 𝓝 x) (hU_conv : Convex ℝ U) (hU_top : ∀ y ∈ U, f y ≠ ⊤)
    (hU_convex : ConvexOn ℝ U (fun y ↦ (f y).toReal)) :
    frechetSubdiff f x =
      {p : StrongDual ℝ E | ∀ y ∈ U, (f x).toReal + p (y - x) ≤ (f y).toReal} := by
  have hxU : x ∈ U := mem_of_mem_nhds hU
  ext p
  simp only [frechetSubdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, hp⟩ y hyU
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set ε : ℝ := δ / (‖y - x‖ + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have h_tendsto : Tendsto (fun t : ℝ ↦ x + t • (y - x)) (𝓝 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds.add ((tendsto_id (x := 𝓝 (0 : ℝ))).smul
        (tendsto_const_nhds (x := y - x))))
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.nhds_basis_ball.eventually_iff.mp (h_tendsto.eventually (hp ε hε))
    set t : ℝ := min (r / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr_pos) (by norm_num)
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    set z : E := x + t • (y - x)
    have hz_eq : z = (1 - t) • x + t • y := by
      simp only [z, sub_smul, one_smul, smul_sub]
      abel
    have hzU : z ∈ U := hz_eq ▸ hU_conv hxU hyU (by linarith) ht_pos.le (sub_add_cancel 1 t)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
      exact ht_lt_r
    have hfz_ineq := hr ht_ball
    rw [← EReal.coe_toReal (hU_top z hzU) (hf_bot z), EReal.coe_le_coe_iff] at hfz_ineq
    have hconv := hU_convex.2 hxU hyU (by linarith : 0 ≤ 1 - t) ht_pos.le (sub_add_cancel 1 t)
    rw [← hz_eq] at hconv
    simp only [smul_eq_mul] at hconv
    have hzx : z - x = t • (y - x) := add_sub_cancel_left x _
    rw [hzx, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hfz_ineq
    have hmul : t * ((f x).toReal + p (y - x) - ε * ‖y - x‖) ≤ t * (f y).toReal := by
      nlinarith
    have hdiv : (f x).toReal + p (y - x) - ε * ‖y - x‖ ≤ (f y).toReal :=
      le_of_mul_le_mul_left hmul ht_pos
    have hε_bound : ε * ‖y - x‖ ≤ δ := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (y - x)]
    linarith
  · intro hp
    refine ⟨hf_bot x, hU_top x hxU, fun ε hε ↦ ?_⟩
    filter_upwards [hU] with y hyU
    rw [← EReal.coe_toReal (hU_top y hyU) (hf_bot y), EReal.coe_le_coe_iff]
    have h1 := hp y hyU
    have h2 : 0 ≤ ε * ‖y - x‖ := mul_nonneg hε.le (norm_nonneg _)
    linarith

private lemma frechetSubdiff_P4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) (hx_bot : f x ≠ ⊥) (hx_top : f x ≠ ⊤) (hmin : IsLocalMin f x) :
    (0 : StrongDual ℝ E) ∈ frechetSubdiff f x := by
  refine ⟨hx_bot, hx_top, fun ε hε ↦ ?_⟩
  filter_upwards [hmin] with y hy
  have h0 : (0 : StrongDual ℝ E) (y - x) = 0 := rfl
  have h1 : (((f x).toReal + (0 : StrongDual ℝ E) (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤
      ((f x).toReal : EReal) := by
    rw [EReal.coe_le_coe_iff, h0, add_zero]
    linarith [mul_nonneg hε.le (norm_nonneg (y - x))]
  rw [EReal.coe_toReal hx_top hx_bot] at h1
  exact h1.trans hy

private lemma neg_two_innerSL_mem_frechetSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → EReal} {x v : E} {c : ℝ}
    (hx_bot : f x ≠ ⊥) (hx_top : f x ≠ ⊤) (hc : 0 ≤ c)
    (hmin : IsLocalMin (fun u ↦ f u + ((c * ‖u - v‖ ^ 2 : ℝ) : EReal)) x) :
    ((-2 * c) • innerSL ℝ (x - v) : StrongDual ℝ E) ∈ frechetSubdiff f x := by
  refine ⟨hx_bot, hx_top, fun ε hε ↦ ?_⟩
  set r : ℝ := ε / (c + 1)
  have hr_pos : 0 < r := div_pos hε (by linarith)
  filter_upwards [hmin, Metric.ball_mem_nhds x hr_pos] with y hy_min hy_ball
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball
  have hsq : ‖y - v‖ ^ 2 = ‖x - v‖ ^ 2 + 2 * inner ℝ (x - v) (y - x) + ‖y - x‖ ^ 2 := by
    have h_id : y - v = (x - v) + (y - x) := by abel
    rw [h_id, norm_add_sq_real]
  have hyx_sq : c * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
    have h1 : ‖y - x‖ ^ 2 ≤ r * ‖y - x‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hy_ball.le (norm_nonneg _)
    have h2 : c * r ≤ ε := by
      dsimp [r]
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    calc c * ‖y - x‖ ^ 2 ≤ c * (r * ‖y - x‖) := mul_le_mul_of_nonneg_left h1 hc
      _ = (c * r) * ‖y - x‖ := by ring
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  cases hfy : f y with
  | bot =>
    rw [hfy, EReal.bot_add, le_bot_iff] at hy_min
    have hne : f x + ((c * ‖x - v‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := by
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add]
      exact EReal.coe_ne_bot _
    exact absurd hy_min hne
  | top => exact le_top
  | coe w =>
    rw [hfy, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, hsq] at hy_min
    rw [EReal.coe_le_coe_iff]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    linarith

private lemma lowerSemicontinuous_add_coe {Y : Type*} [TopologicalSpace Y]
    {f : Y → EReal} {h : Y → ℝ} (hf : LowerSemicontinuous f) (hh : Continuous h) :
    LowerSemicontinuous (fun p ↦ f p + (h p : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  rw [isOpen_iff_mem_nhds]
  intro p hp
  simp only [mem_preimage, mem_Ioi] at hp
  obtain ⟨q, hyq, hq_lt⟩ := EReal.exists_rat_btwn_of_lt hp
  have hsub_lt : (((q : ℝ) - h p : ℝ) : EReal) < f p := by
    cases hfp : f p with
    | bot => rw [hfp, EReal.bot_add] at hq_lt; exact (not_lt_bot hq_lt).elim
    | top => exact EReal.coe_lt_top _
    | coe v =>
      rw [hfp, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hq_lt
      rw [EReal.coe_lt_coe_iff]; linarith
  obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_rat_btwn_of_lt hsub_lt
  rw [EReal.coe_lt_coe_iff] at hr_gt
  have hf_nhds : {z : Y | ((r : ℝ) : EReal) < f z} ∈ 𝓝 p :=
    (lowerSemicontinuous_iff_isOpen_preimage.mp hf ((r : ℝ) : EReal)).mem_nhds hr_lt
  have hh_nhds : {z : Y | (q : ℝ) - (r : ℝ) < h z} ∈ 𝓝 p := by
    refine (isOpen_lt continuous_const hh).mem_nhds ?_
    dsimp only [mem_ofPred_eq]; linarith
  filter_upwards [hf_nhds, hh_nhds] with z hfz hhz
  simp only [mem_preimage, mem_Ioi]
  cases hfz_val : f z with
  | bot => rw [hfz_val] at hfz; exact (not_lt_bot hfz).elim
  | top =>
    rw [EReal.top_add_coe]
    exact lt_of_lt_of_le hyq le_top
  | coe v =>
    rw [hfz_val, EReal.coe_lt_coe_iff] at hfz
    rw [← EReal.coe_add]
    refine lt_of_lt_of_le hyq (EReal.coe_le_coe_iff.mpr ?_)
    linarith

private lemma frechetSubdiff_P5_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E]
    {f : E → EReal} {g : E → ℝ} {xBar : E}
    (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥) (hxBar : f xBar ≠ ⊤)
    (hg_cont : Continuous g) (hmin : IsMinOn (fun z ↦ f z + (g z : EReal)) univ xBar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : E, ∃ p ∈ frechetSubdiff f x, ∃ q ∈ frechetSubdiff (fun z ↦ (g z : EReal)) y,
      x ∈ Metric.ball xBar ε ∧ y ∈ Metric.ball xBar ε ∧
      |(f x).toReal - (f xBar).toReal| < ε ∧ ‖p + q‖ < ε := by
  set r : ℝ := min (ε / 3) 1
  have hr_pos : 0 < r := lt_min (by linarith) zero_lt_one
  have hr_lt_eps : r < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set K : Set E := Metric.closedBall xBar r
  have hK_comp : IsCompact K := isCompact_closedBall xBar r
  have hKK_comp : IsCompact (K ×ˢ K) := hK_comp.prod hK_comp
  have hxBar_K : xBar ∈ K := Metric.mem_closedBall_self hr_pos.le
  have hKK_ne : (K ×ˢ K).Nonempty := ⟨(xBar, xBar), ⟨hxBar_K, hxBar_K⟩⟩
  let Φ : ℕ → E × E → EReal := fun n p ↦
    f p.1 + ((g p.2 + (n + 1 : ℝ) * ‖p.1 - p.2‖ ^ 2 + ‖p.1 - xBar‖ ^ 2 : ℝ) : EReal)
  have hΦ_lsc : ∀ n : ℕ, LowerSemicontinuous (Φ n) := by
    intro n
    have h_cont : Continuous (fun p : E × E ↦
        g p.2 + (n + 1 : ℝ) * ‖p.1 - p.2‖ ^ 2 + ‖p.1 - xBar‖ ^ 2) := by
      refine ((hg_cont.comp continuous_snd).add ?_).add ?_
      · exact continuous_const.mul ((continuous_fst.sub continuous_snd).norm.pow 2)
      · exact (continuous_fst.sub continuous_const).norm.pow 2
    exact lowerSemicontinuous_add_coe (hf_lsc.comp continuous_fst) h_cont
  have h_min_ex : ∀ n : ℕ, ∃ w ∈ K ×ˢ K, IsMinOn (Φ n) (K ×ˢ K) w := fun n ↦
    LowerSemicontinuousOn.exists_isMinOn hKK_ne hKK_comp ((hΦ_lsc n).lowerSemicontinuousOn (K ×ˢ K))
  choose w hw_mem hw_min using h_min_ex
  rcases hKK_comp.tendsto_subseq hw_mem with ⟨⟨x₀, y₀⟩, _, φ, hφ_mono, hw_lim⟩
  have hx_lim : Tendsto (fun k ↦ (w (φ k)).1) atTop (𝓝 x₀) :=
    (continuous_fst.tendsto _).comp hw_lim
  have hy_lim : Tendsto (fun k ↦ (w (φ k)).2) atTop (𝓝 y₀) :=
    (continuous_snd.tendsto _).comp hw_lim
  have h_opt : ∀ k : ℕ,
      f (w (φ k)).1 ≠ ⊤ ∧
      ((φ k : ℝ) + 1) * ‖(w (φ k)).1 - (w (φ k)).2‖ ^ 2 + ‖(w (φ k)).1 - xBar‖ ^ 2 ≤
        g (w (φ k)).1 - g (w (φ k)).2 ∧
      |(f (w (φ k)).1).toReal - (f xBar).toReal| ≤
        |g (w (φ k)).1 - g xBar| + |g (w (φ k)).2 - g xBar| := by
    intro k
    set xk := (w (φ k)).1
    set yk := (w (φ k)).2
    have h1 : Φ (φ k) (w (φ k)) ≤ Φ (φ k) (xBar, xBar) :=
      hw_min (φ k) (show (xBar, xBar) ∈ K ×ˢ K from ⟨hxBar_K, hxBar_K⟩)
    dsimp only [Φ] at h1
    have h_zero :
        (g xBar + ((φ k : ℝ) + 1) * ‖xBar - xBar‖ ^ 2 + ‖xBar - xBar‖ ^ 2 : ℝ) = g xBar := by
      simp
    rw [h_zero] at h1
    have hfxk_top : f xk ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_add_coe, top_le_iff, ← EReal.coe_toReal hxBar (hf_bot xBar),
        ← EReal.coe_add] at h1
      exact EReal.coe_ne_top _ h1
    have h1_real :
        (f xk).toReal + g yk + ((φ k : ℝ) + 1) * ‖xk - yk‖ ^ 2 + ‖xk - xBar‖ ^ 2 ≤
          (f xBar).toReal + g xBar := by
      rw [← EReal.coe_toReal hfxk_top (hf_bot xk), ← EReal.coe_toReal hxBar (hf_bot xBar),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      linarith
    have h2 : f xBar + (g xBar : EReal) ≤ f xk + (g xk : EReal) := hmin (mem_univ xk)
    rw [← EReal.coe_toReal hxBar (hf_bot xBar), ← EReal.coe_toReal hfxk_top (hf_bot xk),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    have h_low : -(|g xk - g xBar| + |g yk - g xBar|) ≤ (f xk).toReal - (f xBar).toReal := by
      rw [neg_add]
      have h_abs_x : g xk - g xBar ≤ |g xk - g xBar| := le_abs_self _
      linarith [abs_nonneg (g yk - g xBar)]
    have h_high : (f xk).toReal - (f xBar).toReal ≤ |g xk - g xBar| + |g yk - g xBar| := by
      have h_nonneg : 0 ≤ ((φ k : ℝ) + 1) * ‖xk - yk‖ ^ 2 + ‖xk - xBar‖ ^ 2 := by positivity
      have h_abs_y : g xBar - g yk ≤ |g yk - g xBar| := by
        rw [← neg_sub]; exact neg_le_abs _
      linarith [abs_nonneg (g xk - g xBar)]
    exact ⟨hfxk_top, by linarith, abs_le.mpr ⟨h_low, h_high⟩⟩
  have h_diff_lim : Tendsto (fun k ↦ ‖(w (φ k)).1 - (w (φ k)).2‖) atTop (𝓝 0) := by
    obtain ⟨Mg, hMg⟩ := hK_comp.bddAbove_image hg_cont.continuousOn
    obtain ⟨mg, hmg⟩ := hK_comp.bddBelow_image hg_cont.continuousOn
    have hsq_lim : Tendsto (fun k ↦ ‖(w (φ k)).1 - (w (φ k)).2‖ ^ 2) atTop (𝓝 0) := by
      have h_upper : Tendsto (fun k : ℕ ↦ (Mg - mg) / ((φ k : ℝ) + 1)) atTop (𝓝 0) := by
        have h_inf : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right atTop 1
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
        simpa using tendsto_const_nhds.div_atTop h_inf
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) h_upper
      have hk_pos : (0 : ℝ) < (φ k : ℝ) + 1 := Nat.cast_add_one_pos (φ k)
      rw [le_div_iff₀' hk_pos]
      have h1 := (h_opt k).2.1
      have h2 : g (w (φ k)).1 ≤ Mg := hMg ⟨(w (φ k)).1, (hw_mem (φ k)).1, rfl⟩
      have h3 : mg ≤ g (w (φ k)).2 := hmg ⟨(w (φ k)).2, (hw_mem (φ k)).2, rfl⟩
      nlinarith [sq_nonneg ‖(w (φ k)).1 - xBar‖]
    have h_sqrt : Tendsto (fun k ↦ Real.sqrt (‖(w (φ k)).1 - (w (φ k)).2‖ ^ 2)) atTop
        (𝓝 (Real.sqrt 0)) := hsq_lim.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h_sqrt
  have hx0_eq_y0 : x₀ = y₀ := by
    have h_sub : Tendsto (fun k ↦ (w (φ k)).1 - (w (φ k)).2) atTop (𝓝 (x₀ - y₀)) :=
      hx_lim.sub hy_lim
    have h_norm0 : ‖x₀ - y₀‖ = 0 :=
      tendsto_nhds_unique h_sub.norm h_diff_lim
    exact sub_eq_zero.mp (norm_eq_zero.mp h_norm0)
  have hg_diff_lim : Tendsto (fun k ↦ g (w (φ k)).1 - g (w (φ k)).2) atTop (𝓝 0) := by
    have h1 := (hg_cont.tendsto x₀).comp hx_lim
    have h2 := (hg_cont.tendsto y₀).comp hy_lim
    rw [hx0_eq_y0] at h1
    simpa using h1.sub h2
  have hx_xBar_lim : Tendsto (fun k ↦ (w (φ k)).1) atTop (𝓝 xBar) := by
    have hsq_lim : Tendsto (fun k ↦ ‖(w (φ k)).1 - xBar‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hg_diff_lim
      have hk_pos : (0 : ℝ) < (φ k : ℝ) + 1 := Nat.cast_add_one_pos (φ k)
      nlinarith [(h_opt k).2.1, sq_nonneg ‖(w (φ k)).1 - (w (φ k)).2‖]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h_sqrt : Tendsto (fun k ↦ Real.sqrt (‖(w (φ k)).1 - xBar‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      hsq_lim.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using h_sqrt
  have hy_xBar_lim : Tendsto (fun k ↦ (w (φ k)).2) atTop (𝓝 xBar) := by
    have h_eq : (fun k ↦ (w (φ k)).2) = fun k ↦ (w (φ k)).1 - ((w (φ k)).1 - (w (φ k)).2) := by
      ext k; abel
    rw [h_eq]
    have h_sub0 : Tendsto (fun k ↦ (w (φ k)).1 - (w (φ k)).2) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr h_diff_lim
    simpa using hx_xBar_lim.sub h_sub0
  have hf_val_lim : Tendsto (fun k ↦ |(f (w (φ k)).1).toReal - (f xBar).toReal|) atTop (𝓝 0) := by
    have h_rhs : Tendsto (fun k ↦ |g (w (φ k)).1 - g xBar| + |g (w (φ k)).2 - g xBar|)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ |g (w (φ k)).1 - g xBar|) atTop (𝓝 0) := by
        simpa [Real.dist_eq] using
          ((hg_cont.tendsto xBar).comp hx_xBar_lim).dist (tendsto_const_nhds (x := g xBar))
      have h2 : Tendsto (fun k ↦ |g (w (φ k)).2 - g xBar|) atTop (𝓝 0) := by
        simpa [Real.dist_eq] using
          ((hg_cont.tendsto xBar).comp hy_xBar_lim).dist (tendsto_const_nhds (x := g xBar))
      simpa using h1.add h2
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ (h_opt k).2.2) h_rhs
  have hev_all : ∀ᶠ k in atTop,
      (w (φ k)).1 ∈ Metric.ball xBar r ∧ (w (φ k)).2 ∈ Metric.ball xBar r ∧
      |(f (w (φ k)).1).toReal - (f xBar).toReal| < ε ∧
      2 * ‖(w (φ k)).1 - xBar‖ < ε := by
    refine (hx_xBar_lim.eventually (Metric.ball_mem_nhds xBar hr_pos)).and
      ((hy_xBar_lim.eventually (Metric.ball_mem_nhds xBar hr_pos)).and
        ((hf_val_lim.eventually (gt_mem_nhds hε)).and ?_))
    have h2norm : Tendsto (fun k ↦ 2 * ‖(w (φ k)).1 - xBar‖) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.mp hx_xBar_lim)
    exact h2norm.eventually (gt_mem_nhds hε)
  rcases hev_all.exists with ⟨k, hxk_ball, hyk_ball, hfx_close, hnorm_close⟩
  set n := φ k
  set xk := (w n).1
  set yk := (w n).2
  set p : StrongDual ℝ E :=
    (-2 * ((n : ℝ) + 1)) • innerSL ℝ (xk - yk) + (-2 : ℝ) • innerSL ℝ (xk - xBar)
  set q : StrongDual ℝ E := (-2 * ((n : ℝ) + 1)) • innerSL ℝ (yk - xk)
  have hp_mem : p ∈ frechetSubdiff f xk := by
    have h_loc : IsLocalMin (fun u ↦
        f u + ((((n : ℝ) + 1) * ‖u - yk‖ ^ 2 + ‖u - xBar‖ ^ 2 : ℝ) : EReal)) xk := by
      filter_upwards [Metric.ball_mem_nhds xk (sub_pos.mpr (Metric.mem_ball.mp hxk_ball))] with u hu
      have hu_K : u ∈ K := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [Metric.mem_ball, dist_eq_norm] at hu hxk_ball
        have htri : ‖u - xBar‖ ≤ ‖u - xk‖ + ‖xk - xBar‖ := by
          calc ‖u - xBar‖ = ‖(u - xk) + (xk - xBar)‖ := by congr 1; abel
            _ ≤ ‖u - xk‖ + ‖xk - xBar‖ := norm_add_le _ _
        linarith
      have hu_mem : (u, yk) ∈ K ×ˢ K := ⟨hu_K, (hw_mem n).2⟩
      have hmin_u := hw_min n hu_mem
      dsimp only [Φ] at hmin_u
      calc f xk + ((((n : ℝ) + 1) * ‖xk - yk‖ ^ 2 + ‖xk - xBar‖ ^ 2 : ℝ) : EReal)
          ≤ f xk + ((g yk + ((n : ℝ) + 1) * ‖xk - yk‖ ^ 2 + ‖xk - xBar‖ ^ 2 : ℝ) : EReal) -
              (g yk : EReal) := by
            cases hfx_val : f xk with
            | bot => exact absurd hfx_val (hf_bot xk)
            | top =>
              rw [EReal.top_add_coe, EReal.top_add_coe, EReal.top_sub_coe]
            | coe v =>
              rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
              linarith
        _ ≤ f u + ((g yk + ((n : ℝ) + 1) * ‖u - yk‖ ^ 2 + ‖u - xBar‖ ^ 2 : ℝ) : EReal) -
              (g yk : EReal) :=
            EReal.sub_le_sub hmin_u le_rfl
        _ = f u + ((((n : ℝ) + 1) * ‖u - yk‖ ^ 2 + ‖u - xBar‖ ^ 2 : ℝ) : EReal) := by
            cases hfu_val : f u with
            | bot => exact absurd hfu_val (hf_bot u)
            | top =>
              rw [EReal.top_add_coe, EReal.top_add_coe, EReal.top_sub_coe]
            | coe v =>
              rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add]
              congr 1; ring
    have h_inner_eq :
        p = (-2 : ℝ) • innerSL ℝ (((n : ℝ) + 1) • (xk - yk) + (xk - xBar)) := by
      ext v
      have h_add : ∀ a b : StrongDual ℝ E, (a + b) v = a v + b v := fun _ _ ↦ rfl
      dsimp only [p]
      rw [h_add]
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
      ring
    -- Use the two quadratic terms via completing the square
    have h_quad_id : ∀ u : E,
        ((n : ℝ) + 1) * ‖u - yk‖ ^ 2 + ‖u - xBar‖ ^ 2 =
          ((n : ℝ) + 2) * ‖u - (((n : ℝ) + 2)⁻¹ • (((n : ℝ) + 1) • yk + xBar))‖ ^ 2 +
            (((n : ℝ) + 1) * ‖yk‖ ^ 2 + ‖xBar‖ ^ 2 -
              ((n : ℝ) + 2) * ‖((n : ℝ) + 2)⁻¹ • (((n : ℝ) + 1) • yk + xBar)‖ ^ 2) := by
      intro u
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      set c := ((n : ℝ) + 2)⁻¹ • (((n : ℝ) + 1) • yk + xBar)
      have hc_eq : ((n : ℝ) + 2) • c = ((n : ℝ) + 1) • yk + xBar := by
        simp only [c, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hn2, one_mul, one_smul]
      have h1 : ‖u - yk‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u yk + ‖yk‖ ^ 2 := by
        rw [sub_eq_add_neg, norm_add_sq_real, inner_neg_right, norm_neg]; ring
      have h2 : ‖u - xBar‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u xBar + ‖xBar‖ ^ 2 := by
        rw [sub_eq_add_neg, norm_add_sq_real, inner_neg_right, norm_neg]; ring
      have h3 : ‖u - c‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u c + ‖c‖ ^ 2 := by
        rw [sub_eq_add_neg, norm_add_sq_real, inner_neg_right, norm_neg]; ring
      have h_lin : ((n : ℝ) + 2) * inner ℝ u c = ((n : ℝ) + 1) * inner ℝ u yk + inner ℝ u xBar := by
        rw [← inner_smul_right, hc_eq, inner_add_right, inner_smul_right]
      rw [h1, h2, h3]
      linarith
    set v₀ : E := ((n : ℝ) + 2)⁻¹ • (((n : ℝ) + 1) • yk + xBar)
    set C₀ : ℝ := ((n : ℝ) + 1) * ‖yk‖ ^ 2 + ‖xBar‖ ^ 2 - ((n : ℝ) + 2) * ‖v₀‖ ^ 2
    have h_loc' : IsLocalMin (fun u ↦ f u + ((((n : ℝ) + 2) * ‖u - v₀‖ ^ 2 : ℝ) : EReal)) xk := by
      filter_upwards [h_loc] with u hu
      rw [h_quad_id u, h_quad_id xk] at hu
      cases hfx_val : f xk with
      | bot => exact absurd hfx_val (hf_bot xk)
      | top =>
        rw [hfx_val, EReal.top_add_coe, top_le_iff] at hu
        have hfu_top : f u = ⊤ := by
          by_contra hne
          rw [← EReal.coe_toReal hne (hf_bot u), ← EReal.coe_add] at hu
          exact EReal.coe_ne_top _ hu
        rw [hfu_top, EReal.top_add_coe]
        exact le_rfl
      | coe vx =>
        cases hfu_val : f u with
        | bot => exact absurd hfu_val (hf_bot u)
        | top =>
          rw [EReal.top_add_coe]
          exact le_top
        | coe vu =>
          rw [hfx_val, hfu_val, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hu
          rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith
    have hp_eq' : p = (-2 * ((n : ℝ) + 2)) • innerSL ℝ (xk - v₀) := by
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      have hv₀ : ((n : ℝ) + 2) • v₀ = ((n : ℝ) + 1) • yk + xBar := by
        simp only [v₀, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hn2, one_mul, one_smul]
      ext w
      have h_add : ∀ a b : StrongDual ℝ E, (a + b) w = a w + b w := fun _ _ ↦ rfl
      have h_smul : ∀ (r : ℝ) (a : StrongDual ℝ E), (r • a) w = r * a w := fun _ _ ↦ rfl
      dsimp only [p]
      rw [h_add, h_smul, h_smul, h_smul, innerSL_apply_apply, innerSL_apply_apply,
        innerSL_apply_apply]
      have h_in : ((n : ℝ) + 2) * inner ℝ (xk - v₀) w =
          ((n : ℝ) + 1) * inner ℝ (xk - yk) w + inner ℝ (xk - xBar) w := by
        rw [← RCLike.conj_to_real (x := (n : ℝ) + 2), ← inner_smul_left, smul_sub, hv₀,
          inner_sub_left, inner_sub_left, inner_sub_left, inner_add_left, inner_smul_left,
          inner_smul_left]
        simp only [RCLike.conj_to_real]
        ring
      linarith
    rw [hp_eq']
    exact neg_two_innerSL_mem_frechetSubdiff (hf_bot xk) (h_opt k).1 (by positivity) h_loc'
  have hq_mem : q ∈ frechetSubdiff (fun z ↦ (g z : EReal)) yk := by
    have h_loc_y : IsLocalMin (fun v ↦
        (g v : EReal) + ((((n : ℝ) + 1) * ‖v - xk‖ ^ 2 : ℝ) : EReal)) yk := by
      filter_upwards [Metric.ball_mem_nhds yk (sub_pos.mpr (Metric.mem_ball.mp hyk_ball))] with v hv
      have hv_K : v ∈ K := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        simp only [Metric.mem_ball, dist_eq_norm] at hv hyk_ball
        have htri : ‖v - xBar‖ ≤ ‖v - yk‖ + ‖yk - xBar‖ := by
          calc ‖v - xBar‖ = ‖(v - yk) + (yk - xBar)‖ := by congr 1; abel
            _ ≤ ‖v - yk‖ + ‖yk - xBar‖ := norm_add_le _ _
        linarith
      have hv_mem : (xk, v) ∈ K ×ˢ K := ⟨(hw_mem n).1, hv_K⟩
      have hmin_v : Φ n (w n) ≤ Φ n (xk, v) := hw_min n hv_mem
      dsimp only [Φ] at hmin_v
      rw [← EReal.coe_toReal (h_opt k).1 (hf_bot xk), ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hmin_v
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [norm_sub_rev xk yk, norm_sub_rev xk v] at hmin_v
      linarith
    exact neg_two_innerSL_mem_frechetSubdiff (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (by positivity) h_loc_y
  have hpq_norm : ‖p + q‖ < ε := by
    have hpq_eq : p + q = (-2 : ℝ) • innerSL ℝ (xk - xBar) := by
      ext v
      have h_add : ∀ a b : StrongDual ℝ E, (a + b) v = a v + b v := fun _ _ ↦ rfl
      have h_smul : ∀ (r : ℝ) (a : StrongDual ℝ E), (r • a) v = r * a v := fun _ _ ↦ rfl
      dsimp only [p, q]
      rw [h_add, h_add, h_smul, h_smul, h_smul, innerSL_apply_apply,
        innerSL_apply_apply, innerSL_apply_apply, inner_sub_left,
        inner_sub_left, inner_sub_left]
      ring
    rw [hpq_eq, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    norm_num
    exact hnorm_close
  exact ⟨xk, yk, p, hp_mem, q, hq_mem, Metric.ball_subset_ball hr_lt_eps.le hxk_ball,
    Metric.ball_subset_ball hr_lt_eps.le hyk_ball, hfx_close, hpq_norm⟩

private lemma isPreFeasibleSubdiff_frechet_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] :
    IsPreFeasibleSubdiff E frechetSubdiff :=
  ⟨fun f _ _ x hx ↦ frechetSubdiff_P1 f x hx,
   fun f g _ _ _ _ x hfg ↦ frechetSubdiff_P2 f g x hfg,
   fun f x U _ hf_bot hU hU_conv hU_top hU_convex _ ↦
     frechetSubdiff_P3 f x U hf_bot hU hU_conv hU_top hU_convex,
   fun f _ hf_bot x hx hmin ↦ frechetSubdiff_P4 f x (hf_bot x) hx hmin,
   fun _ _ _ hf_lsc hf_bot hxBar _ hg_cont hmin _ hε ↦
     frechetSubdiff_P5_inner hf_lsc hf_bot hxBar hg_cont hmin hε⟩

private lemma mem_frechetSubdiff_comp_equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (f : F → EReal) (x : E) (p : StrongDual ℝ F) :
    p ∈ frechetSubdiff f (e x) ↔ p.comp (e : E →L[ℝ] F) ∈ frechetSubdiff (f ∘ e) x := by
  simp only [frechetSubdiff, mem_ofPred_eq, Function.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hp ε hε ↦ ?_, fun hp ε hε ↦ ?_⟩
  · have hC : 0 < ‖(e : E →L[ℝ] F)‖ + 1 := by positivity
    filter_upwards [(e.continuous.tendsto x).eventually (hp (ε / (‖(e : E →L[ℝ] F)‖ + 1))
      (div_pos hε hC))] with y hy
    rw [← map_sub e y x] at hy
    have hnorm : ‖e (y - x)‖ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * ‖y - x‖ := by
      calc ‖e (y - x)‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖y - x‖ := (e : E →L[ℝ] F).le_opNorm (y - x)
        _ ≤ (‖(e : E →L[ℝ] F)‖ + 1) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hle : (((f (e x)).toReal + p (e (y - x)) - ε * ‖y - x‖ : ℝ) : EReal) ≤
        (((f (e x)).toReal + p (e (y - x)) -
          (ε / (‖(e : E →L[ℝ] F)‖ + 1)) * ‖e (y - x)‖ : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      have : (ε / (‖(e : E →L[ℝ] F)‖ + 1)) * ‖e (y - x)‖ ≤ ε * ‖y - x‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC]
        nlinarith
      linarith
    exact hle.trans hy
  · have hC : 0 < ‖(e.symm : F →L[ℝ] E)‖ + 1 := by positivity
    have h_tend : Tendsto (fun z : F ↦ e.symm z) (𝓝 (e x)) (𝓝 x) := by
      simpa using e.symm.continuous.tendsto (e x)
    filter_upwards [h_tend.eventually (hp (ε / (‖(e.symm : F →L[ℝ] E)‖ + 1)) (div_pos hε hC))]
      with z hz
    have h_ez : e (e.symm z - x) = z - e x := by simp
    rw [h_ez] at hz
    have hnorm : ‖e.symm z - x‖ ≤ (‖(e.symm : F →L[ℝ] E)‖ + 1) * ‖z - e x‖ := by
      have h_id : e.symm z - x = e.symm (z - e x) := by simp
      rw [h_id]
      calc ‖e.symm (z - e x)‖ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖z - e x‖ :=
            (e.symm : F →L[ℝ] E).le_opNorm _
        _ ≤ (‖(e.symm : F →L[ℝ] E)‖ + 1) * ‖z - e x‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hle : (((f (e x)).toReal + p (z - e x) - ε * ‖z - e x‖ : ℝ) : EReal) ≤
        (((f (e x)).toReal + p (z - e x) -
          (ε / (‖(e.symm : F →L[ℝ] E)‖ + 1)) * ‖e.symm z - x‖ : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      have : (ε / (‖(e.symm : F →L[ℝ] E)‖ + 1)) * ‖e.symm z - x‖ ≤ ε * ‖z - e x‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hC]
        nlinarith
      linarith
    simpa using hle.trans hz

private lemma isPreFeasibleSubdiff_of_equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
    (hE : IsPreFeasibleSubdiff E frechetSubdiff) :
    IsPreFeasibleSubdiff F frechetSubdiff := by
  refine ⟨fun f _ _ x hx ↦ frechetSubdiff_P1 f x hx,
    fun f g _ _ _ _ x hfg ↦ frechetSubdiff_P2 f g x hfg,
    fun f x U _ hf_bot hU hU_conv hU_top hU_convex _ ↦
      frechetSubdiff_P3 f x U hf_bot hU hU_conv hU_top hU_convex,
    fun f _ hf_bot x hx hmin ↦ frechetSubdiff_P4 f x (hf_bot x) hx hmin,
    fun f g xBar hf_lsc hf_bot hxBar hg_conv hg_cont hmin ε hε ↦ ?_⟩
  set C : ℝ := max (‖(e : E →L[ℝ] F)‖ + 1) (‖(e.symm : F →L[ℝ] E)‖ + 1)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC_ge : 1 ≤ C :=
    le_trans (le_add_of_nonneg_left (norm_nonneg _)) (le_max_left _ _)
  have he_le_C : ‖(e : E →L[ℝ] F)‖ ≤ C :=
    le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _)
  have hes_lt_C : ‖(e.symm : F →L[ℝ] E)‖ < C :=
    lt_of_lt_of_le (lt_add_of_pos_right _ zero_lt_one) (le_max_right _ _)
  have hminE : IsMinOn (fun u ↦ (f ∘ e) u + ((g ∘ e) u : EReal)) univ (e.symm xBar) := by
    intro u _
    simpa using hmin (mem_univ (e u))
  obtain ⟨u, v, pE, hpE, qE, hqE, hu_ball, hv_ball, hfu_close, hpq_norm⟩ :=
    hE.2.2.2.2 (f ∘ e) (g ∘ e) (e.symm xBar) (hf_lsc.comp e.continuous)
      (fun z ↦ hf_bot (e z)) (by simpa using hxBar)
      (hg_conv.comp_linearMap e.toLinearMap) (hg_cont.comp e.continuous) hminE (ε / C)
      (div_pos hε hC)
  set p : StrongDual ℝ F := pE.comp (e.symm : F →L[ℝ] E)
  set q : StrongDual ℝ F := qE.comp (e.symm : F →L[ℝ] E)
  have hp : p ∈ frechetSubdiff f (e u) := by
    rw [mem_frechetSubdiff_comp_equiv e]
    have hp_eq : p.comp (e : E →L[ℝ] F) = pE := by ext z; simp [p]
    rw [hp_eq]
    exact hpE
  have hq : q ∈ frechetSubdiff (fun z ↦ (g z : EReal)) (e v) := by
    rw [mem_frechetSubdiff_comp_equiv e]
    have hq_eq : q.comp (e : E →L[ℝ] F) = qE := by ext z; simp [q]
    rw [hq_eq]
    exact hqE
  refine ⟨e u, e v, p, hp, q, hq, ?_, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm] at hu_ball ⊢
    have h_id : e u - xBar = e (u - e.symm xBar) := by simp
    rw [h_id]
    calc ‖e (u - e.symm xBar)‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖u - e.symm xBar‖ :=
          (e : E →L[ℝ] F).le_opNorm _
      _ ≤ C * ‖u - e.symm xBar‖ :=
          mul_le_mul_of_nonneg_right he_le_C (norm_nonneg _)
      _ < C * (ε / C) :=
          mul_lt_mul_of_pos_left hu_ball hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  · rw [Metric.mem_ball, dist_eq_norm] at hv_ball ⊢
    have h_id : e v - xBar = e (v - e.symm xBar) := by simp
    rw [h_id]
    calc ‖e (v - e.symm xBar)‖ ≤ ‖(e : E →L[ℝ] F)‖ * ‖v - e.symm xBar‖ :=
          (e : E →L[ℝ] F).le_opNorm _
      _ ≤ C * ‖v - e.symm xBar‖ :=
          mul_le_mul_of_nonneg_right he_le_C (norm_nonneg _)
      _ < C * (ε / C) :=
          mul_lt_mul_of_pos_left hv_ball hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  · simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at hfu_close
    exact lt_of_lt_of_le hfu_close (div_le_self hε.le hC_ge)
  · have hop : ‖p + q‖ ≤ (ε / C) * ‖(e.symm : F →L[ℝ] E)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (div_nonneg hε.le hC.le)
        (norm_nonneg _)) fun w ↦ ?_
      have h1 : (p + q) w = (pE + qE) (e.symm w) := rfl
      rw [h1]
      calc ‖(pE + qE) (e.symm w)‖ ≤ ‖pE + qE‖ * ‖e.symm w‖ := (pE + qE).le_opNorm _
        _ ≤ (ε / C) * (‖(e.symm : F →L[ℝ] E)‖ * ‖w‖) :=
            mul_le_mul hpq_norm.le ((e.symm : F →L[ℝ] E).le_opNorm w) (norm_nonneg _)
              (div_nonneg hε.le hC.le)
        _ = ((ε / C) * ‖(e.symm : F →L[ℝ] E)‖) * ‖w‖ := by ring
    calc ‖p + q‖ ≤ (ε / C) * ‖(e.symm : F →L[ℝ] E)‖ := hop
      _ < (ε / C) * C := mul_lt_mul_of_pos_left hes_lt_C (div_pos hε hC)
      _ = ε := div_mul_cancel₀ ε hC.ne'

/-- The Fréchet subdifferential on `ℝ` satisfies all feasible subdifferential axioms
`(P1)`–`(P6)`. -/
private theorem isFeasibleSubdiff_frechet_real : IsFeasibleSubdiff ℝ frechetSubdiff := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.trans
      (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
  refine ⟨isPreFeasibleSubdiff_frechet_inner, frechetSubdiff,
    isPreFeasibleSubdiff_of_equiv e isPreFeasibleSubdiff_frechet_inner, ?_⟩
  intro f _ hf_bot κ x t φ hφ
  rcases hφ with ⟨hxt_bot, hxt_top, hφ_ineq⟩
  dsimp only at hxt_bot hxt_top hφ_ineq
  have hx_top : f x ≠ ⊤ := by
    intro htop
    rw [htop, EReal.top_add_coe] at hxt_top
    exact hxt_top rfl
  have h_toReal : (f x + ((κ * t : ℝ) : EReal)).toReal = (f x).toReal + κ * t := by
    cases hfx : f x with
    | bot => exact absurd hfx (hf_bot x)
    | top => exact absurd hfx hx_top
    | coe v =>
      rw [← EReal.coe_add, EReal.toReal_coe, EReal.toReal_coe]
  have hφ_snd : φ (0, 1) = κ := by
    have h_le : φ (0, 1) ≤ κ := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have h_tend : Tendsto (fun s : ℝ ↦ (x, t + s)) (𝓝 0) (𝓝 (x, t)) := by
        rw [nhds_prod_eq]
        simpa using (tendsto_const_nhds (x := x)).prodMk
          ((tendsto_const_nhds (x := t)).add (tendsto_id (x := 𝓝 (0 : ℝ))))
      obtain ⟨r, hr_pos, hr⟩ := Metric.nhds_basis_ball.eventually_iff.mp
        (h_tend.eventually (hφ_ineq δ hδ))
      set s : ℝ := r / 2
      have hs_pos : 0 < s := half_pos hr_pos
      have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs_pos.le]
        exact half_lt_self hr_pos
      have h_in := hr hs_ball
      have h_diff : (x, t + s) - (x, t) = s • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [smul_eq_mul]
      rw [h_diff, map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hs_pos.le,
        Prod.norm_def] at h_in
      simp only [norm_zero, norm_one, max_eq_right zero_le_one, mul_one] at h_in
      rw [h_toReal, ← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_add,
        EReal.coe_le_coe_iff, EReal.toReal_coe] at h_in
      have h_mul : s * φ (0, 1) ≤ s * (κ + δ) := by
        rw [mul_add, mul_comm κ s, mul_comm δ s] at h_in
        rw [mul_add]
        linarith
      exact le_of_mul_le_mul_left h_mul hs_pos
    have h_ge : ∀ δ > (0 : ℝ), κ - δ ≤ φ (0, 1) := by
      intro δ hδ
      have h_tend : Tendsto (fun s : ℝ ↦ (x, t - s)) (𝓝 0) (𝓝 (x, t)) := by
        rw [nhds_prod_eq]
        simpa using (tendsto_const_nhds (x := x)).prodMk
          ((tendsto_const_nhds (x := t)).sub (tendsto_id (x := 𝓝 (0 : ℝ))))
      obtain ⟨r, hr_pos, hr⟩ := Metric.nhds_basis_ball.eventually_iff.mp
        (h_tend.eventually (hφ_ineq δ hδ))
      set s : ℝ := r / 2
      have hs_pos : 0 < s := half_pos hr_pos
      have hs_ball : s ∈ Metric.ball (0 : ℝ) r := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hs_pos.le]
        exact half_lt_self hr_pos
      have h_in := hr hs_ball
      have h_diff : (x, t - s) - (x, t) = (-s) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp [smul_eq_mul]
      rw [h_diff, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos hs_pos, Prod.norm_def] at h_in
      simp only [norm_zero, norm_one, max_eq_right zero_le_one, mul_one] at h_in
      rw [h_toReal, ← EReal.coe_toReal hx_top (hf_bot x), ← EReal.coe_add,
        EReal.coe_le_coe_iff, EReal.toReal_coe] at h_in
      have h_mul : s * (κ - δ) ≤ s * φ (0, 1) := by
        rw [mul_sub, neg_mul, mul_comm κ s, mul_comm δ s] at h_in
        rw [mul_sub]
        linarith
      exact le_of_mul_le_mul_left h_mul hs_pos
    exact le_antisymm h_le (le_of_forall_pos_le_add fun δ hδ ↦ by linarith [h_ge δ hδ])
  refine ⟨φ.comp (ContinuousLinearMap.inl ℝ ℝ ℝ), ⟨hf_bot x, hx_top, fun ε hε ↦ ?_⟩, fun u s ↦ ?_⟩
  · have h_tend : Tendsto (fun y : ℝ ↦ (y, t)) (𝓝 x) (𝓝 (x, t)) := by
      rw [nhds_prod_eq]
      exact (tendsto_id (x := 𝓝 x)).prodMk (tendsto_const_nhds (x := t))
    filter_upwards [h_tend.eventually (hφ_ineq ε hε)] with y hy
    have h_diff : (y, t) - (x, t) = (y - x, (0 : ℝ)) := by ext <;> simp
    rw [h_diff, Prod.norm_def] at hy
    simp only [norm_zero, max_eq_left (norm_nonneg (y - x))] at hy
    have h_lhs :
        (((f x).toReal + (φ.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) (y - x) -
          ε * ‖y - x‖ : ℝ) : EReal) + ((κ * t : ℝ) : EReal) ≤
        f y + ((κ * t : ℝ) : EReal) := by
      have h_eq :
          (((f x).toReal + (φ.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) (y - x) -
            ε * ‖y - x‖ : ℝ) : EReal) + ((κ * t : ℝ) : EReal) =
          (((f x + ((κ * t : ℝ) : EReal)).toReal + φ (y - x, (0 : ℝ)) -
            ε * ‖y - x‖ : ℝ) : EReal) := by
        rw [← EReal.coe_add, h_toReal, EReal.coe_eq_coe_iff]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
        ring
      rw [h_eq]
      exact hy
    cases hfy : f y with
    | bot => exact absurd hfy (hf_bot y)
    | top => exact le_top
    | coe w =>
      rw [hfy, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h_lhs
      rw [EReal.coe_le_coe_iff]
      linarith
  · have h_decomp : (u, s) = (u, (0 : ℝ)) + s • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [smul_eq_mul]
    rw [h_decomp, map_add, map_smul, smul_eq_mul, hφ_snd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    ring

/-- Concrete non-vacuity check on `ℝ`: for `f(x) = |x|`, `A = [1, 2]`, `a = 0`, `r = 1/2`,
every hypothesis of `primal_clarke_ledyaev` holds jointly and produces a witness `xBar ∈ [0, 2]`
with `f(xBar) ≤ 1/2` and `f⁻(xBar; [1, 2]) ≥ 1/2`. -/
example : ∃ xBar ∈ multidirInterval (0 : ℝ) (Icc (1 : ℝ) 2),
    ((|xBar| : ℝ) : EReal) ≤ (((1 / 2 : ℝ) : ℝ) : EReal) ∧
      ((1 / 2 : ℝ) : EReal) ≤ dirDeriv (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) xBar
        ((· - (0 : ℝ)) '' Icc (1 : ℝ) 2) := by
  have h_ex := primal_clarke_ledyaev
    (X := ℝ) (A := Icc (1 : ℝ) 2) (a := 0) (r := 1 / 2)
    (f := fun x : ℝ ↦ ((|x| : ℝ) : EReal))
    (nonempty_Icc.mpr (by norm_num)) isClosed_Icc (convex_Icc 1 2) (Metric.isBounded_Icc 1 2)
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
    (fun z ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
    (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (by
      have := le_abs_self x
      linarith [hx.1]))
  simpa using h_ex

/-- Concrete non-vacuity check on `ℝ` for `clarke_ledyaev_inequality`: instantiating `subdiff`
with the concrete Fréchet subdifferential `frechetSubdiff` on `ℝ` (proved feasible via
`isFeasibleSubdiff_frechet_real`), with `f(x) = |x|`, `A = [1, 2]`, `a = 0`, `r = 1/2`,
`ε = 1/4`, produces a concrete `(ξ, p)` satisfying `eq:f-xi-local` and `eq:cl-p-A`. -/
example :
    ∃ ξ ∈ enlargement (multidirInterval (0 : ℝ) (Icc (1 : ℝ) 2)) (1 / 4),
      ((|ξ| : ℝ) : EReal) < ((max (0 : ℝ) (1 / 2) + 1 / 4 : ℝ) : EReal) ∧
      ∃ p ∈ frechetSubdiff (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) ξ,
        ((1 / 2 - (0 : ℝ) : ℝ) : EReal) <
          (⨅ x ∈ Icc (1 : ℝ) 2, ((p x : ℝ) : EReal)) - ((p 0 : ℝ) : EReal) := by
  have hr : ((1 / 2 : ℝ) : EReal) <
      ⨆ δ ∈ Ioi (0 : ℝ), ⨅ x ∈ enlargement (Icc (1 : ℝ) 2) δ, ((|x| : ℝ) : EReal) := by
    rw [lt_iSup_iff]
    refine ⟨1 / 4, ?_⟩
    rw [lt_iSup_iff]
    refine ⟨by norm_num, ?_⟩
    have hle : ((3 / 4 : ℝ) : EReal) ≤
        ⨅ x ∈ enlargement (Icc (1 : ℝ) 2) (1 / 4), ((|x| : ℝ) : EReal) := by
      refine le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
      rcases hx with ⟨y, hy, b, hb, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hb
      have hb_ge : -1 ≤ b := (abs_le.mp hb).1
      have : 3 / 4 ≤ y + (1 / 4) * b := by linarith [hy.1]
      exact this.trans (le_abs_self _)
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by norm_num)) hle
  have h_ex := clarke_ledyaev_inequality (a := (0 : ℝ)) isFeasibleSubdiff_frechet_real
    (nonempty_Icc.mpr (by norm_num)) isClosed_Icc (convex_Icc 1 2) (Metric.isBounded_Icc 1 2)
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
    (fun z ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hr (by norm_num : (0 : ℝ) < 1 / 4)
  rcases h_ex with ⟨ξ, hξ_mem, hfξ_lt, p, hp_mem, hp_ineq⟩
  refine ⟨ξ, hξ_mem, ?_, p, hp_mem, ?_⟩
  · simpa using hfξ_lt
  · simpa using hp_ineq

end NonVacuity

end Papers.arxiv_2412_15640
