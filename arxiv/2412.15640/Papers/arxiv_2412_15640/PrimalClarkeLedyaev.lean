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
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2412_15640.BishopPhelps
import TauCeti.Data.EReal.Operations

/-!
# Primal Multidirectional Rolle and Clarke–Ledyaev Inequalities

This module formalizes Section 2 (`sec:primal`) and Theorem `thm:primal-cled` of
Hamamdjiev, Ivanov, and Zlateva (`arXiv:2412.15640`), deriving the multidirectional Rolle
theorem (`prop:rol-prim`) from the primal Bishop–Phelps lemma and deducing the Lagrange-type
primal Clarke–Ledyaev inequality (`thm:primal-cled`).

## Main declarations

* `Papers.arxiv_2412_15640.primal_rolle`: multidirectional Rolle-type inequality
  (`prop:rol-prim`, `eq:rol-prim`).
* `Papers.arxiv_2412_15640.primal_clarke_ledyaev`: primal Clarke–Ledyaev multidirectional
  mean value inequality (`thm:primal-cled`, `eq:cled-coincides`, `eq:prim-Lagr`).
* `Papers.arxiv_2412_15640.primal_clarke_ledyaev_of_inter_nonempty`: specialization when
  `dom f ∩ A` is nonempty and `inf f(A) > -∞` (Section 1 display inequality).
* `Papers.arxiv_2412_15640.primal_clarke_ledyaev_ereal`: unconditional `EReal`-valued
  version when `dom f ∩ A` is nonempty.

## Source correspondence

* Section 1 (`thm:primal-cled`, `eq:cled-coincides`, `eq:prim-Lagr`) and Section 2
  (`prop:rol-prim`, `eq:rol-prim`) of `main.tex`
  (`arXiv:2412.15640`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15640

open Set Filter Topology

section PrimalResults

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-! ### Auxiliary geometric inclusions for `prop:rol-prim` -/

omit [CompleteSpace X] in
private lemma local_cone_subset_multidirInterval
    {a xBar : X} {A : Set X} (ha : a ∉ A) (hxBar_mem : xBar ∈ multidirInterval a A)
    (hxBar_not_mem : xBar ∉ A) (hA_cl : IsClosed A) (hA_conv : Convex ℝ A) :
    ∃ δ > (0 : ℝ),
      Metric.closedBall xBar δ ∩ ((xBar + ·) '' apexCone 0 ((· - a) '' A)) ⊆
        multidirInterval a A := by
  rcases hxBar_mem with ⟨t₀, ht₀, x₀, hx₀, hxBar_eq⟩
  have ht₀_lt_one : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀.2 fun ht₁ ↦ hxBar_not_mem ?_
    simpa [hxBar_eq, ht₁] using hx₀
  rcases Metric.isOpen_iff.mp hA_cl.isOpen_compl a ha with ⟨ra, hra_pos, hra_ball⟩
  refine ⟨(1 - t₀) * ra, mul_pos (sub_pos.mpr ht₀_lt_one) hra_pos, ?_⟩
  rintro z ⟨hz_ball, _, hv, rfl⟩
  rw [mem_apexCone_zero_iff] at hv
  rcases hv with ⟨s, hs, _, ⟨y, hy, rfl⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hs] at hz_ball
  have hra_le : ra ≤ ‖y - a‖ := by
    by_contra hlt
    push Not at hlt
    have hy_ball : y ∈ Metric.ball a ra := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hlt
    exact hra_ball hy_ball hy
  have hs_le : s ≤ 1 - t₀ := by
    have hmul : s * ra ≤ (1 - t₀) * ra :=
      (mul_le_mul_of_nonneg_left hra_le hs).trans hz_ball
    exact le_of_mul_le_mul_right hmul hra_pos
  have hts0 : 0 ≤ t₀ + s := add_nonneg ht₀.1 hs
  have hts1 : t₀ + s ≤ 1 := by linarith
  by_cases hts : t₀ + s = 0
  · have ht₀_z : t₀ = 0 := by linarith [ht₀.1, hs]
    have hs_z : s = 0 := by linarith [ht₀.1, hs]
    refine ⟨0, left_mem_Icc.mpr zero_le_one, x₀, hx₀, ?_⟩
    simp [hxBar_eq, ht₀_z, hs_z]
  · set w := (t₀ / (t₀ + s)) • x₀ + (s / (t₀ + s)) • y
    have hwA : w ∈ A :=
      hA_conv hx₀ hy (div_nonneg ht₀.1 hts0) (div_nonneg hs hts0)
        (by rw [← add_div, div_self hts])
    refine ⟨t₀ + s, ⟨hts0, hts1⟩, w, hwA, ?_⟩
    have hsw : (t₀ + s) • w = t₀ • x₀ + s • y := by
      simp only [w, smul_add, smul_smul, mul_div_cancel₀ _ hts]
    have hsa : (t₀ + s) • a = t₀ • a + s • a := add_smul t₀ s a
    calc
      xBar + s • (y - a) = (a + t₀ • (x₀ - a)) + s • (y - a) := by rw [hxBar_eq]
      _ = a + ((t₀ • x₀ + s • y) - (t₀ • a + s • a)) := by
          simp only [smul_sub]
          abel
      _ = a + (t₀ + s) • (w - a) := by
          rw [← hsw, ← hsa, smul_sub]

private lemma primal_rolle_strict
    {A : Set X} (hA_ne : A.Nonempty) (hA_cl : IsClosed A)
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A)
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥)
    {a : X} (ha_top : f a ≠ ⊤) (hstrict : f a < ⨅ x ∈ A, f x) :
    ∃ xBar ∈ multidirInterval a A,
      f xBar ≤ f a ∧ (0 : EReal) ≤ dirDeriv f xBar ((· - a) '' A) := by
  have ha_not_mem : a ∉ A := fun haA ↦ not_lt_of_ge (biInf_le f haA) hstrict
  set M : Set X := multidirInterval a A ∩ {x | f x ≤ f a}
  have hM_cl : IsClosed M :=
    (isClosed_multidirInterval a hA_ne hA_cl hA_bdd).inter (hf_lsc.isClosed_preimage (f a))
  have ha_mem_M : a ∈ M := ⟨self_mem_multidirInterval hA_ne, (le_rfl : f a ≤ f a)⟩
  have hM_bdd : Bornology.IsBounded (apexCone a A ∩ M) :=
    (isBounded_multidirInterval a hA_bdd).subset (inter_subset_right.trans inter_subset_left)
  rcases bishop_phelps_lemma hA_ne hA_cl hA_conv hA_bdd ha_not_mem hM_cl ha_mem_M hM_bdd with
    ⟨xBar, ⟨⟨hxBar_int, hxBar_le⟩, _⟩, hxBar_max⟩
  have hxBar_not_mem : xBar ∉ A := fun hxBar_A ↦
    not_lt_of_ge ((biInf_le f hxBar_A).trans hxBar_le) hstrict
  have hxBar_top : f xBar ≠ ⊤ := fun htop ↦ by
    change f xBar ≤ f a at hxBar_le
    rw [htop, top_le_iff] at hxBar_le
    exact ha_top hxBar_le
  rcases local_cone_subset_multidirInterval ha_not_mem hxBar_int hxBar_not_mem hA_cl hA_conv with
    ⟨δ, hδ_pos, hδ_sub⟩
  rcases hA_bdd.subset_closedBall a with ⟨R, hR⟩
  have hR_pos : 0 < max R 0 + 1 := by positivity
  refine ⟨xBar, hxBar_int, hxBar_le, ?_⟩
  refine zero_le_dirDeriv_of_eventually_le (hf_bot xBar) hxBar_top
    (div_pos hδ_pos hR_pos) fun t ht _ ⟨y, hy, hy_eq⟩ ↦ ?_
  subst hy_eq
  have hy_norm : ‖y - a‖ ≤ max R 0 + 1 := by
    have := hR hy
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    linarith [le_max_left R 0]
  have hz_ball : xBar + t • (y - a) ∈ Metric.closedBall xBar δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1.le]
    calc
      t * ‖y - a‖ ≤ (δ / (max R 0 + 1)) * (max R 0 + 1) :=
        mul_le_mul ht.2.le hy_norm (norm_nonneg _) (div_pos hδ_pos hR_pos).le
      _ = δ := div_mul_cancel₀ δ hR_pos.ne'
  have hz_cone : xBar + t • (y - a) ∈ (xBar + ·) '' apexCone 0 ((· - a) '' A) :=
    ⟨t • (y - a), mem_apexCone_zero_iff.mpr ⟨t, ht.1.le, y - a, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  have hz_int : xBar + t • (y - a) ∈ multidirInterval a A :=
    hδ_sub ⟨hz_ball, hz_cone⟩
  have hz_ne : xBar + t • (y - a) ≠ xBar := by
    intro heq
    rw [add_eq_left, smul_eq_zero, sub_eq_zero] at heq
    rcases heq with rfl | rfl
    · exact lt_irrefl _ ht.1
    · exact ha_not_mem hy
  have hz_not_M : xBar + t • (y - a) ∉ M := by
    intro hzM
    have h_in : xBar + t • (y - a) ∈ M ∩ ((xBar + ·) '' apexCone 0 ((· - a) '' A)) :=
      ⟨hzM, hz_cone⟩
    rw [hxBar_max, mem_singleton_iff] at h_in
    exact hz_ne h_in
  have hz_gt : f a < f (xBar + t • (y - a)) := by
    by_contra hle
    push Not at hle
    exact hz_not_M ⟨hz_int, hle⟩
  exact hxBar_le.trans hz_gt.le

omit [CompleteSpace X] in
private lemma dirDeriv_sub_anchor_nonneg
    {A : Set X} (hA_conv : Convex ℝ A) {f : X → EReal} {a a' xBar : X}
    (ha' : a' ∈ multidirInterval a A) (ha'_not_mem : a' ∉ A)
    (hdir : (0 : EReal) ≤ dirDeriv f xBar ((· - a') '' A)) :
    (0 : EReal) ≤ dirDeriv f xBar ((· - a) '' A) := by
  rcases ha' with ⟨s₀, hs₀, x₀, hx₀, ha'_eq⟩
  have hs₀_lt_one : s₀ < 1 := by
    refine lt_of_le_of_ne hs₀.2 fun hs₁ ↦ ha'_not_mem ?_
    simpa [ha'_eq, hs₁] using hx₀
  set c := 1 - s₀
  have hc_pos : 0 < c := sub_pos.mpr hs₀_lt_one
  have h_scale : ∀ t > (0 : ℝ),
      (⨅ v ∈ (· - a') '' A, f (xBar + (t / c) • v)) ≤
        ⨅ u ∈ (· - a) '' A, f (xBar + t • u) := by
    intro t _
    refine le_iInf₂ fun _ ⟨y, hy, hy_eq⟩ ↦ ?_
    subst hy_eq
    set z := c • y + s₀ • x₀
    have hzA : z ∈ A := hA_conv hy hx₀ hc_pos.le hs₀.1 (sub_add_cancel 1 s₀)
    have hz_eq : (t / c) • (z - a') = t • (y - a) := by
      have hza : z - a' = c • (y - a) := by
        simp only [z, c, ha'_eq, sub_smul, one_smul, smul_sub]
        abel
      rw [hza, smul_smul, div_mul_cancel₀ _ hc_pos.ne']
    rw [← hz_eq]
    exact iInf₂_le (z - a') ⟨z, hzA, rfl⟩
  rw [dirDeriv_def] at hdir ⊢
  have h_forall_neg : ∀ r < (0 : ℝ),
      ((r : ℝ) : EReal) ≤
        liminf (fun t : ℝ ↦ ((⨅ u ∈ (· - a) '' A, f (xBar + t • u)) - ((f xBar).toReal : EReal)) *
          ((t⁻¹ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
    intro r hr
    have hrc_lt : (((r * c : ℝ) : EReal)) <
        liminf (fun τ : ℝ ↦ ((⨅ v ∈ (· - a') '' A, f (xBar + τ • v)) - ((f xBar).toReal : EReal)) *
          ((τ⁻¹ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (mul_neg_of_neg_of_pos hr hc_pos)) hdir
    have h_ev : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        ((r * c : ℝ) : EReal) ≤
          ((⨅ v ∈ (· - a') '' A, f (xBar + τ • v)) - ((f xBar).toReal : EReal)) *
            ((τ⁻¹ : ℝ) : EReal) :=
      (eventually_lt_of_lt_liminf hrc_lt).mono fun _ h ↦ h.le
    refine le_liminf_of_le (by isBoundedDefault) ?_
    rw [eventually_nhdsWithin_iff] at h_ev ⊢
    rcases Metric.eventually_nhds_iff.mp h_ev with ⟨η, hη_pos, hη⟩
    refine Metric.eventually_nhds_iff.mpr ⟨η * c, mul_pos hη_pos hc_pos, fun t ht ht_pos ↦ ?_⟩
    rw [mem_Ioi] at ht_pos
    rw [dist_zero_right, Real.norm_of_nonneg ht_pos.le] at ht
    have htc_pos : 0 < t / c := div_pos ht_pos hc_pos
    have htc_ball : dist (t / c) 0 < η := by
      rw [dist_zero_right, Real.norm_of_nonneg htc_pos.le, div_lt_iff₀ hc_pos]
      exact ht
    have h_bound := hη htc_ball htc_pos
    have h_step := h_scale t ht_pos
    have h_mul :
        ((⨅ v ∈ (· - a') '' A, f (xBar + (t / c) • v)) - ((f xBar).toReal : EReal)) *
            (((t / c)⁻¹ : ℝ) : EReal) ≤
          ((⨅ u ∈ (· - a) '' A, f (xBar + t • u)) - ((f xBar).toReal : EReal)) *
            ((t⁻¹ : ℝ) : EReal) * (c : EReal) := by
      have hinv : ((t / c)⁻¹ : ℝ) = t⁻¹ * c := by field_simp [ht_pos.ne', hc_pos.ne']
      rw [hinv, EReal.coe_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (EReal.coe_nonneg.mpr hc_pos.le)
      exact mul_le_mul_of_nonneg_right
        (EReal.sub_le_sub (x := ⨅ v ∈ (· - a') '' A, f (xBar + (t / c) • v))
          (y := ⨅ u ∈ (· - a) '' A, f (xBar + t • u)) h_step le_rfl)
        (EReal.coe_nonneg.mpr (inv_nonneg.mpr ht_pos.le))
    have h_comb : ((r * c : ℝ) : EReal) ≤
        ((⨅ u ∈ (· - a) '' A, f (xBar + t • u)) - ((f xBar).toReal : EReal)) *
          ((t⁻¹ : ℝ) : EReal) * (c : EReal) :=
      h_bound.trans h_mul
    generalize ((⨅ u ∈ (· - a) '' A, f (xBar + t • u)) - ((f xBar).toReal : EReal)) *
      ((t⁻¹ : ℝ) : EReal) = Q at h_comb ⊢
    cases Q with
    | bot =>
      rw [EReal.bot_mul_coe_of_pos hc_pos] at h_comb
      exact absurd (le_bot_iff.mp h_comb) (EReal.coe_ne_bot _)
    | top => exact le_top
    | coe q =>
      rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at h_comb
      rw [EReal.coe_le_coe_iff]
      exact le_of_mul_le_mul_right h_comb hc_pos
  generalize liminf (fun t : ℝ ↦ ((⨅ u ∈ (· - a) '' A, f (xBar + t • u)) -
    ((f xBar).toReal : EReal)) * ((t⁻¹ : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) = L at h_forall_neg ⊢
  cases L with
  | bot => exact absurd (le_bot_iff.mp (h_forall_neg (-1) (by norm_num))) (EReal.coe_ne_bot _)
  | top => exact le_top
  | coe l =>
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have := h_forall_neg (l / 2) (by linarith)
    rw [EReal.coe_le_coe_iff] at this
    linarith

/-! ### Multidirectional Rolle theorem (`prop:rol-prim`) -/

/-- **Multidirectional Rolle-type inequality** (`prop:rol-prim`, `eq:rol-prim`): if `A ⊆ X` is
nonempty, closed, convex, and bounded, `f : X → EReal` is lower semicontinuous with `a ∈ dom f`,
and `f(a) ≤ inf f(A)`, then there exists `xBar ∈ [a, A]` such that `f(xBar) ≤ f(a)` and
`0 ≤ f⁻(xBar; A - a)`. -/
theorem primal_rolle
    {A : Set X} (hA_ne : A.Nonempty) (hA_cl : IsClosed A)
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A)
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥)
    {a : X} (ha_top : f a ≠ ⊤) (hle : f a ≤ ⨅ x ∈ A, f x) :
    ∃ xBar ∈ multidirInterval a A,
      f xBar ≤ f a ∧ (0 : EReal) ≤ dirDeriv f xBar ((· - a) '' A) := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact primal_rolle_strict hA_ne hA_cl hA_conv hA_bdd hf_lsc hf_bot ha_top hlt
  · by_cases hex : ∃ a' ∈ multidirInterval a A, f a' < ⨅ x ∈ A, f x
    · rcases hex with ⟨a', ha', ha'_lt⟩
      have ha'_top : f a' ≠ ⊤ := ne_top_of_lt ha'_lt
      have ha'_not_mem : a' ∉ A := fun ha'A ↦ not_lt_of_ge (biInf_le f ha'A) ha'_lt
      rcases primal_rolle_strict hA_ne hA_cl hA_conv hA_bdd hf_lsc hf_bot ha'_top ha'_lt with
        ⟨xBar, hxBar_int', hxBar_le', hxBar_dir'⟩
      refine ⟨xBar, multidirInterval_subset_of_mem ha' hA_conv hxBar_int',
        hxBar_le'.trans (heq ▸ ha'_lt.le), ?_⟩
      exact dirDeriv_sub_anchor_nonneg hA_conv ha' ha'_not_mem hxBar_dir'
    · push Not at hex
      refine ⟨a, self_mem_multidirInterval hA_ne, le_rfl, ?_⟩
      refine zero_le_dirDeriv_of_eventually_le (hf_bot a) ha_top zero_lt_one
        fun t ht _ ⟨y, hy, hy_eq⟩ ↦ ?_
      subst hy_eq
      have hy_int : a + t • (y - a) ∈ multidirInterval a A :=
        ⟨t, ⟨ht.1.le, ht.2.le⟩, y, hy, rfl⟩
      exact hle.trans (hex (a + t • (y - a)) hy_int)

/-! ### Primal Clarke–Ledyaev inequality (`thm:primal-cled`) -/

omit [NormedSpace ℝ X] [CompleteSpace X] in
private lemma lowerSemicontinuous_sub_linear_snd {g : X → EReal}
    (hg_lsc : LowerSemicontinuous g) (c : ℝ) :
    LowerSemicontinuous (fun p : X × ℝ ↦ g p.1 - ((c * p.2 : ℝ) : EReal)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu hlim
  simp only [mem_preimage, mem_Iic] at hu ⊢
  cases y with
  | top => exact le_top
  | bot =>
    have hu_bot : ∀ n, g (u n).1 ≤ ⊥ := fun n ↦ by
      have h := hu n
      generalize g (u n).1 = Z at h ⊢
      cases Z with
      | bot => exact le_rfl
      | top =>
        rw [EReal.top_sub_coe] at h
        exact absurd h (by simp)
      | coe w =>
        rw [← EReal.coe_sub] at h
        exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)
    have hp_bot : g p.1 ≤ ⊥ :=
      (hg_lsc.isClosed_preimage ⊥).mem_of_tendsto ((continuous_fst.tendsto p).comp hlim)
        (Eventually.of_forall hu_bot)
    rw [le_bot_iff] at hp_bot
    simp only [hp_bot, EReal.bot_sub, le_refl]
  | coe r =>
    have h_rel : ∀ n, g (u n).1 ≤ ((r + c * (u n).2 : ℝ) : EReal) := fun n ↦ by
      have h := hu n
      generalize g (u n).1 = Z at h ⊢
      cases Z with
      | bot => exact bot_le
      | top =>
        rw [EReal.top_sub_coe] at h
        exact absurd h (by simp)
      | coe w =>
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
        rw [EReal.coe_le_coe_iff]
        linarith
    have hp_le : g p.1 ≤ ((r + c * p.2 : ℝ) : EReal) := by
      refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
      cases z with
      | top => exact le_top
      | bot => exact absurd hz not_lt_bot
      | coe s =>
        rw [EReal.coe_lt_coe_iff] at hz
        have h_cont : Tendsto (fun n ↦ r + c * (u n).2) atTop (𝓝 (r + c * p.2)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul ((continuous_snd.tendsto p).comp hlim))
        have h_ev : ∀ᶠ n in atTop, g (u n).1 ≤ (s : EReal) := by
          filter_upwards [h_cont.eventually (gt_mem_nhds hz)] with n hn
          exact (h_rel n).trans (EReal.coe_le_coe_iff.mpr hn.le)
        exact (hg_lsc.isClosed_preimage (s : EReal)).mem_of_tendsto
          ((continuous_fst.tendsto p).comp hlim) h_ev
    generalize g p.1 = Z at hp_le ⊢
    cases Z with
    | bot => simp only [EReal.bot_sub, bot_le]
    | top => exact absurd (top_le_iff.mp hp_le) (EReal.coe_ne_top _)
    | coe w =>
      rw [EReal.coe_le_coe_iff] at hp_le
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith

/-- **Primal Clarke–Ledyaev multidirectional mean value inequality** (`thm:primal-cled`,
`eq:cled-coincides`, `eq:prim-Lagr`): for `A ⊆ X` nonempty, closed, convex, and bounded,
`f : X → EReal` lower semicontinuous with `a ∈ dom f`, and `r ≤ inf f(A)`, there exists
`xBar ∈ [a, A]` such that `f(xBar) ≤ max {f(a), r}` and `r - f(a) ≤ f⁻(xBar; A - a)`. -/
theorem primal_clarke_ledyaev
    {A : Set X} (hA_ne : A.Nonempty) (hA_cl : IsClosed A)
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A)
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥)
    {a : X} (ha_top : f a ≠ ⊤) {r : ℝ} (hr : (r : EReal) ≤ ⨅ x ∈ A, f x) :
    ∃ xBar ∈ multidirInterval a A,
      f xBar ≤ ((max (f a).toReal r : ℝ) : EReal) ∧
        ((r - (f a).toReal : ℝ) : EReal) ≤ dirDeriv f xBar ((· - a) '' A) := by
  set fa := (f a).toReal
  set r₀ := r - fa
  set f₀ : X → EReal := fun x ↦ f x - (fa : EReal)
  set fTilde : X × ℝ → EReal := fun p ↦ f₀ p.1 - ((r₀ * p.2 : ℝ) : EReal)
  set ATilde : Set (X × ℝ) := (fun x : X ↦ (x, (1 : ℝ))) '' A
  have hf₀_eq : f₀ = (fun p : X × ℝ ↦ f p.1 - ((fa * p.2 : ℝ) : EReal)) ∘
      (fun x : X ↦ (x, (1 : ℝ))) := by
    ext x
    simp [f₀]
  have hf₀_lsc : LowerSemicontinuous f₀ := by
    rw [hf₀_eq]
    exact (lowerSemicontinuous_sub_linear_snd hf_lsc fa).comp (Continuous.prodMk_left (1 : ℝ))
  have hf₀_bot : ∀ z, f₀ z ≠ ⊥ := fun z ↦ by
    dsimp [f₀]
    cases h : f z with
    | bot => exact absurd h (hf_bot z)
    | top =>
      rw [EReal.top_sub_coe]
      exact top_ne_bot
    | coe w =>
      rw [← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  have hf₀_a : f₀ a = 0 := by
    dsimp [f₀, fa]
    conv_lhs => rw [← EReal.coe_toReal ha_top (hf_bot a), ← EReal.coe_sub]
    simp
  have hfTilde_lsc : LowerSemicontinuous fTilde :=
    lowerSemicontinuous_sub_linear_snd hf₀_lsc r₀
  have hfTilde_bot : ∀ p : X × ℝ, fTilde p ≠ ⊥ := fun p ↦ by
    dsimp [fTilde]
    cases h : f₀ p.1 with
    | bot => exact absurd h (hf₀_bot p.1)
    | top =>
      rw [← EReal.coe_mul, EReal.top_sub_coe]
      exact top_ne_bot
    | coe w =>
      rw [← EReal.coe_mul, ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  have hfTilde_a : fTilde (a, 0) = 0 := by
    simp only [fTilde, hf₀_a, mul_zero, EReal.coe_zero, sub_zero]
  have hATilde_ne : ATilde.Nonempty := hA_ne.image _
  have hATilde_eq : ATilde = (Prod.fst ⁻¹' A) ∩ (Prod.snd ⁻¹' {(1 : ℝ)}) := by
    ext ⟨x, t⟩
    simp [ATilde, eq_comm]
  have hATilde_cl : IsClosed ATilde := by
    rw [hATilde_eq]
    exact (hA_cl.preimage continuous_fst).inter (isClosed_singleton.preimage continuous_snd)
  have hATilde_conv : Convex ℝ ATilde := by
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ α β hα hβ hαβ
    refine ⟨α • x₁ + β • x₂, hA_conv hx₁ hx₂ hα hβ hαβ, Prod.ext rfl ?_⟩
    simp [smul_eq_mul, hαβ]
  have hATilde_bdd : Bornology.IsBounded ATilde := by
    rcases hA_bdd.subset_closedBall (0 : X) with ⟨R, hR⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨max (max R 0) 1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, by simp⟩
    have := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans ((le_max_left R 0).trans (le_max_left _ 1))
  have hATilde_inf : fTilde (a, 0) ≤ ⨅ p ∈ ATilde, fTilde p := by
    rw [hfTilde_a]
    refine le_iInf₂ fun _ ⟨x, hx, hx_eq⟩ ↦ ?_
    subst hx_eq
    have hfx : (r : EReal) ≤ f x := hr.trans (biInf_le f hx)
    simp only [fTilde, f₀, mul_one]
    generalize f x = Z at hfx ⊢
    cases Z with
    | bot => simp at hfx
    | top => simp
    | coe z =>
      rw [EReal.coe_le_coe_iff] at hfx
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      dsimp [r₀]
      linarith
  rcases primal_rolle hATilde_ne hATilde_cl hATilde_conv hATilde_bdd hfTilde_lsc hfTilde_bot
    (by simp [hfTilde_a]) hATilde_inf with ⟨⟨xBar, tBar⟩, h_int, h_val, h_dir⟩
  rcases h_int with ⟨s, hs, _, ⟨y, hy, rfl⟩, h_pair⟩
  have hxBar_eq : xBar = a + s • (y - a) := congrArg Prod.fst h_pair
  have htBar_eq : tBar = s := by
    have := congrArg Prod.snd h_pair
    simpa using this
  have hxBar_int : xBar ∈ multidirInterval a A := ⟨s, hs, y, hy, hxBar_eq⟩
  have h_val' : f xBar ≤ ((max fa r : ℝ) : EReal) := by
    rw [hfTilde_a] at h_val
    simp only [fTilde, f₀, htBar_eq] at h_val
    generalize f xBar = Z at h_val ⊢
    cases Z with
    | bot => exact bot_le
    | top =>
      simp only [EReal.top_sub_coe, top_le_iff, EReal.zero_ne_top] at h_val
    | coe z =>
      rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h_val
      rw [EReal.coe_le_coe_iff]
      dsimp [r₀] at h_val
      by_cases hr_le : fa ≤ r
      · have h1 : (r - fa) * s ≤ r - fa := mul_le_of_le_one_right (sub_nonneg.mpr hr_le) hs.2
        have h2 : max fa r = r := max_eq_right hr_le
        linarith
      · push Not at hr_le
        have h1 : (r - fa) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr_le.le) hs.1
        have h2 : max fa r = fa := max_eq_left hr_le.le
        linarith
  have h_dir_set : ((· - (a, (0 : ℝ))) '' ATilde) =
      (fun u : X ↦ (u, (1 : ℝ))) '' ((· - a) '' A) := by
    ext ⟨u, t⟩
    simp only [ATilde, mem_image, Prod.mk_sub_mk, sub_zero, Prod.mk.injEq,
      exists_exists_and_eq_and]
  have hxBar_top : f xBar ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h_val'
  have hf₀_xBar_bot : f₀ xBar ≠ ⊥ := hf₀_bot xBar
  have hf₀_xBar_top : f₀ xBar ≠ ⊤ := by
    dsimp [f₀]
    cases h : f xBar with
    | bot => exact absurd h (hf_bot xBar)
    | top => exact absurd h hxBar_top
    | coe w =>
      rw [← EReal.coe_sub]
      exact EReal.coe_ne_top _
  rw [h_dir_set, dirDeriv_prod_sub_linear hf₀_xBar_bot hf₀_xBar_top] at h_dir
  have h_f₀_dir : dirDeriv f₀ xBar ((· - a) '' A) = dirDeriv f xBar ((· - a) '' A) := by
    have h_step : ∀ τ > (0 : ℝ),
        ((⨅ u ∈ (· - a) '' A, f₀ (xBar + τ • u)) - ((f₀ xBar).toReal : EReal)) *
          ((τ⁻¹ : ℝ) : EReal) =
        ((⨅ u ∈ (· - a) '' A, f (xBar + τ • u)) - ((f xBar).toReal : EReal)) *
          ((τ⁻¹ : ℝ) : EReal) := by
      intro τ hτ
      have h1 : (⨅ u ∈ (· - a) '' A, f₀ (xBar + τ • u)) =
          (⨅ u ∈ (· - a) '' A, f (xBar + τ • u)) - (fa : EReal) := by
        rw [← EReal.iInf_sub_coe]
        refine iInf_congr fun u ↦ ?_
        by_cases hu : u ∈ (· - a) '' A
        · simp [hu, f₀]
        · simp only [hu, iInf_false, EReal.top_sub_coe]
      have h2 : (f₀ xBar).toReal = (f xBar).toReal - fa := by
        conv_lhs =>
          simp only [f₀]
          rw [← EReal.coe_toReal hxBar_top (hf_bot xBar), ← EReal.coe_sub, EReal.toReal_coe]
      rw [h1, h2]
      generalize (⨅ u ∈ (· - a) '' A, f (xBar + τ • u)) = Z
      generalize (f xBar).toReal = fx
      cases Z with
      | bot => simp [EReal.bot_sub]
      | top =>
        simp only [EReal.top_sub_coe, EReal.top_mul_coe_of_pos (inv_pos.mpr hτ)]
      | coe z =>
        rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_sub, ← EReal.coe_mul,
          EReal.coe_eq_coe_iff]
        ring
    rw [dirDeriv_def, dirDeriv_def]
    exact liminf_congr (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun τ hτ ↦ h_step τ hτ)
  rw [h_f₀_dir, EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot r₀))
    (Or.inl (EReal.coe_ne_top r₀)), zero_add] at h_dir
  exact ⟨xBar, hxBar_int, h_val', h_dir⟩

/-- Specialization of `primal_clarke_ledyaev` when `dom f ∩ A` is nonempty and `inf f(A) > -∞`
(Section 1 display inequality `f⁻(xBar; A - a) ≥ inf f(A) - f(a)`). -/
theorem primal_clarke_ledyaev_of_inter_nonempty
    {A : Set X} (hA_ne : A.Nonempty) (hA_cl : IsClosed A)
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A)
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥)
    {a : X} (ha_top : f a ≠ ⊤) (hinter : ∃ x ∈ A, f x ≠ ⊤)
    (hinf_bot : (⨅ x ∈ A, f x) ≠ ⊥) :
    ∃ xBar ∈ multidirInterval a A,
      f xBar ≤ ((max (f a).toReal (⨅ x ∈ A, f x).toReal : ℝ) : EReal) ∧
        (((⨅ x ∈ A, f x).toReal - (f a).toReal : ℝ) : EReal) ≤
          dirDeriv f xBar ((· - a) '' A) := by
  rcases hinter with ⟨x₀, hx₀A, hx₀_top⟩
  have hinf_top : (⨅ x ∈ A, f x) ≠ ⊤ :=
    ne_top_of_le_ne_top hx₀_top (biInf_le f hx₀A)
  have hr : (((⨅ x ∈ A, f x).toReal : ℝ) : EReal) ≤ ⨅ x ∈ A, f x := by
    rw [EReal.coe_toReal hinf_top hinf_bot]
  exact primal_clarke_ledyaev hA_ne hA_cl hA_conv hA_bdd hf_lsc hf_bot ha_top hr

/-- `EReal`-valued form of the Section 1 display inequality when `dom f ∩ A` is nonempty,
requiring no lower boundedness assumption on `f` over `A`. -/
theorem primal_clarke_ledyaev_ereal
    {A : Set X} (hA_ne : A.Nonempty) (hA_cl : IsClosed A)
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A)
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bot : ∀ z, f z ≠ ⊥)
    {a : X} (ha_top : f a ≠ ⊤) (hinter : ∃ x ∈ A, f x ≠ ⊤) :
    ∃ xBar ∈ multidirInterval a A,
      (⨅ x ∈ A, f x) - ((f a).toReal : EReal) ≤ dirDeriv f xBar ((· - a) '' A) := by
  by_cases hinf_bot : (⨅ x ∈ A, f x) = ⊥
  · refine ⟨a, self_mem_multidirInterval hA_ne, ?_⟩
    rw [hinf_bot, EReal.bot_sub]
    exact bot_le
  · rcases primal_clarke_ledyaev_of_inter_nonempty hA_ne hA_cl hA_conv hA_bdd
      hf_lsc hf_bot ha_top hinter hinf_bot with ⟨xBar, hxBar_int, _, h_dir⟩
    rcases hinter with ⟨x₀, hx₀A, hx₀_top⟩
    have hinf_top : (⨅ x ∈ A, f x) ≠ ⊤ :=
      ne_top_of_le_ne_top hx₀_top (biInf_le f hx₀A)
    refine ⟨xBar, hxBar_int, ?_⟩
    have h_eq : (⨅ x ∈ A, f x) - ((f a).toReal : EReal) =
        (((⨅ x ∈ A, f x).toReal - (f a).toReal : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal hinf_top hinf_bot, ← EReal.coe_sub]
    rwa [h_eq]

end PrimalResults

end Papers.arxiv_2412_15640
