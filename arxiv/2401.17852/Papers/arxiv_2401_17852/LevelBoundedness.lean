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

public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import Papers.arxiv_2401_17852.PartialClarke

import PaperLib.Optimization.Bilevel.LevelBoundedness

/-!
# Locally Uniform Level-Boundedness and Rockafellar–Wets Theorem 1.17

Constrained locally uniform level-boundedness (`IsLevelBoundedOn`) built directly on
`VariationalAnalysis.IsLevelBoundedLocallyUniformly`, extended-real parametric objective
(`constrainedERealObj`, `paramInfFun`, `paramArgminSet`), properness/LSC/compactness of
minimizers, cluster-point optimality, relative continuity, sharpness counterexample to the literal
global-continuity statement of `\label{thm:uniformlevelbounded}`(a), and joint non-vacuity witness.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2401_17852

private lemma exists_real_between_ereal {a b : EReal} (h : a < b) :
    ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < b := by
  induction a with
  | bot =>
    induction b with
    | bot => exact False.elim (lt_irrefl ⊥ h)
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
    | coe s => exact ⟨s - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.2 (by linarith)⟩
  | top => exact False.elim (not_top_lt h)
  | coe r =>
    induction b with
    | bot => exact False.elim (not_lt_bot h)
    | top => exact ⟨r + 1, EReal.coe_lt_coe_iff.2 (by linarith), EReal.coe_lt_top _⟩
    | coe s =>
      rw [EReal.coe_lt_coe_iff] at h
      exact ⟨(r + s) / 2, EReal.coe_lt_coe_iff.2 (by linarith),
        EReal.coe_lt_coe_iff.2 (by linarith)⟩

/-! ### 3. Locally Uniform Level-Boundedness and Rockafellar–Wets Theorem 1.17 -/

section UniformLevelBoundedness

/-- Indicator-penalized extended-real lower-level objective `g(x, y) + δ_Y(y)`. -/
noncomputable def constrainedERealObj {E F : Type*} (Y : Set F) (g : WithLp 2 (E × F) → ℝ)
    (y : F) (x : E) : EReal := by
  classical exact if y ∈ Y then (g (WithLp.toLp 2 (x, y)) : EReal) else ⊤

/-- Evaluation of `constrainedERealObj Y g y x` when `y ∈ Y`. -/
theorem constrainedERealObj_of_mem {E F : Type*} {Y : Set F} (g : WithLp 2 (E × F) → ℝ)
    {y : F} (hy : y ∈ Y) (x : E) :
    constrainedERealObj Y g y x = (g (WithLp.toLp 2 (x, y)) : EReal) := by
  classical simp [constrainedERealObj, hy]

/-- Evaluation of `constrainedERealObj Y g y x` when `y ∉ Y`. -/
theorem constrainedERealObj_of_notMem {E F : Type*} {Y : Set F} (g : WithLp 2 (E × F) → ℝ)
    {y : F} (hy : y ∉ Y) (x : E) :
    constrainedERealObj Y g y x = ⊤ := by
  classical simp [constrainedERealObj, hy]

/-- `constrainedERealObj Y g y x` never takes the value `⊥`. -/
theorem constrainedERealObj_ne_bot {E F : Type*} (Y : Set F) (g : WithLp 2 (E × F) → ℝ)
    (y : F) (x : E) : constrainedERealObj Y g y x ≠ ⊥ := by
  classical
  by_cases hy : y ∈ Y
  · rw [constrainedERealObj_of_mem g hy x]; exact EReal.coe_ne_bot _
  · rw [constrainedERealObj_of_notMem g hy x]; exact top_ne_bot

/-- Sublevel membership characterization for `constrainedERealObj Y g y x ≤ (M : EReal)`. -/
theorem constrainedERealObj_le_coe_iff {E F : Type*} {Y : Set F}
    {g : WithLp 2 (E × F) → ℝ} {y : F} {x : E} {M : ℝ} :
    constrainedERealObj Y g y x ≤ (M : EReal) ↔ y ∈ Y ∧ g (WithLp.toLp 2 (x, y)) ≤ M := by
  classical
  by_cases hy : y ∈ Y
  · simp [constrainedERealObj_of_mem g hy x, hy]
  · simp [constrainedERealObj_of_notMem g hy x, hy]

/-- Constrained locally uniform level-boundedness of `g` on `Y` locally uniformly in `x : E`,
defined via `VariationalAnalysis.IsLevelBoundedLocallyUniformly` on `constrainedERealObj Y g`. -/
@[expose] def IsLevelBoundedOn {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F]
    (Y : Set F) (g : WithLp 2 (E × F) → ℝ) : Prop :=
  VariationalAnalysis.IsLevelBoundedLocallyUniformly
    (fun p : E × F ↦ constrainedERealObj Y g p.2 p.1)

/-- Equivalence between `IsLevelBoundedOn Y g` and
`VariationalAnalysis.IsLevelBoundedLocallyUniformly` of `constrainedERealObj Y g`. -/
theorem isLevelBoundedOn_iff_isLevelBoundedLocallyUniformly {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {Y : Set F} {g : WithLp 2 (E × F) → ℝ} :
    IsLevelBoundedOn Y g ↔
      VariationalAnalysis.IsLevelBoundedLocallyUniformly
        (fun p : E × F ↦ constrainedERealObj Y g p.2 p.1) :=
  Iff.rfl

/-- Norm-radius neighborhood characterization of `IsLevelBoundedOn Y g`. -/
theorem isLevelBoundedOn_iff_exists_norm_le {E F : Type*} [TopologicalSpace E]
    [SeminormedAddCommGroup F] {Y : Set F} {g : WithLp 2 (E × F) → ℝ} :
    IsLevelBoundedOn Y g ↔
      ∀ x' : E, ∀ M : ℝ, ∃ V ∈ 𝓝 x', ∃ R : ℝ,
        ∀ x ∈ V, ∀ y ∈ Y, g (WithLp.toLp 2 (x, y)) ≤ M → ‖y‖ ≤ R := by
  rw [isLevelBoundedOn_iff_isLevelBoundedLocallyUniformly,
    VariationalAnalysis.isLevelBoundedLocallyUniformly_iff_exists_norm_le]
  refine forall₂_congr fun x' M ↦ exists_congr fun V ↦ and_congr_right fun _ ↦
    exists_congr fun R ↦ forall₂_congr fun x _ ↦ ⟨fun h y hy hg ↦ ?_, fun h y hy ↦ ?_⟩
  · exact h y (constrainedERealObj_le_coe_iff.2 ⟨hy, hg⟩)
  · obtain ⟨hyY, hg⟩ := constrainedERealObj_le_coe_iff.1 hy
    exact h y hyY hg

/-- Metric-ball characterization of `IsLevelBoundedOn Y g` on a pseudometric space `E`. -/
theorem isLevelBoundedOn_iff {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {Y : Set F} {g : WithLp 2 (E × F) → ℝ} :
    IsLevelBoundedOn Y g ↔
      ∀ x' : E, ∀ M : ℝ, ∃ r > 0,
        Bornology.IsBounded {p : F × E | p.1 ∈ Y ∧ p.2 ∈ Metric.ball x' r ∧
          g (WithLp.toLp 2 (p.2, p.1)) ≤ M} := by
  rw [isLevelBoundedOn_iff_isLevelBoundedLocallyUniformly,
    VariationalAnalysis.isLevelBoundedLocallyUniformly_iff]
  refine forall₂_congr fun x' M ↦ ⟨fun ⟨V, hV, B, hB, hsub⟩ ↦ ?_, fun ⟨r, hr, hB⟩ ↦ ?_⟩
  · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨r, hr_pos, (hB.prod (Metric.isBounded_ball (x := x') (r := r))).subset
      fun p ⟨hpY, hpx, hpg⟩ ↦ ⟨hsub p.2 (hr_sub hpx) p.1
        (constrainedERealObj_le_coe_iff.2 ⟨hpY, hpg⟩), hpx⟩⟩
  · refine ⟨Metric.ball x' r, Metric.ball_mem_nhds x' hr,
      Prod.fst '' {p : F × E | p.1 ∈ Y ∧ p.2 ∈ Metric.ball x' r ∧
        g (WithLp.toLp 2 (p.2, p.1)) ≤ M},
      LipschitzWith.prod_fst.isBounded_image hB, fun x hx y hy ↦ ?_⟩
    obtain ⟨hyY, hgx⟩ := constrainedERealObj_le_coe_iff.1 hy
    exact ⟨(y, x), ⟨hyY, hx, hgx⟩, rfl⟩

/-- Parametric infimum value function `p(z) = ⨅ y, h y z`. -/
noncomputable def paramInfFun {F Z : Type*} (h : F → Z → EReal) (z : Z) : EReal := ⨅ y : F, h y z

/-- Pointwise evaluation formula for `paramInfFun h z`. -/
theorem paramInfFun_apply {F Z : Type*} (h : F → Z → EReal) (z : Z) :
    paramInfFun h z = ⨅ y : F, h y z := by rfl

/-- Parametric argmin correspondence `P(z) = argmin_y h(y, z)` (empty outside `dom(p)`). -/
def paramArgminSet {F Z : Type*} (h : F → Z → EReal) (z : Z) : Set F :=
  {y : F | paramInfFun h z ≠ ⊥ ∧ paramInfFun h z ≠ ⊤ ∧ h y z = paramInfFun h z}

/-- Membership characterization for `paramArgminSet h z`. -/
theorem mem_paramArgminSet_iff {F Z : Type*} {h : F → Z → EReal} {z : Z} {y : F} :
    y ∈ paramArgminSet h z ↔
      paramInfFun h z ≠ ⊥ ∧ paramInfFun h z ≠ ⊤ ∧ h y z = paramInfFun h z := Iff.rfl

/-- Outside the effective domain (`paramInfFun h z = ⊤`), `paramArgminSet h z` is empty. -/
theorem paramArgminSet_eq_empty_of_eq_top {F Z : Type*} {h : F → Z → EReal} {z : Z}
    (htop : paramInfFun h z = ⊤) : paramArgminSet h z = ∅ :=
  eq_empty_of_forall_notMem fun _ hy ↦ hy.2.1 htop

/-- Rockafellar–Wets Theorem 1.17(a), properness from below: `paramInfFun h z₀ ≠ ⊥`. -/
theorem paramInfFun_ne_bot {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace Z] {h : F → Z → EReal}
    (h_nbot : ∀ y z, h y z ≠ ⊥) (h_lsc : LowerSemicontinuous (fun p : F × Z ↦ h p.1 p.2))
    (h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : Z × F ↦ h p.2 p.1))
    (z₀ : Z) : paramInfFun h z₀ ≠ ⊥ := by
  by_cases htop : ∃ y : F, h y z₀ < ⊤
  · rw [paramInfFun_apply]
    exact Optimization.Bilevel.iInf_ne_bot_of_isLevelBoundedLocallyUniformlyOn
      (Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_univ_iff.2 h_ulb) (mem_univ z₀)
      (h_lsc.comp (continuous_id.prodMk continuous_const))
      (fun y ↦ bot_lt_iff_ne_bot.2 (h_nbot y z₀)) htop
  · push Not at htop
    have hall : ∀ y : F, h y z₀ = ⊤ := fun y ↦ top_le_iff.1 (htop y)
    rw [paramInfFun_apply, show (fun y : F ↦ h y z₀) = fun _ ↦ (⊤ : EReal) from funext hall,
      iInf_const]
    exact top_ne_bot

/-- Rockafellar–Wets Theorem 1.17(a), global lower semicontinuity of `paramInfFun h`. -/
theorem lowerSemicontinuous_paramInfFun {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace Z] {h : F → Z → EReal}
    (h_lsc : LowerSemicontinuous (fun p : F × Z ↦ h p.1 p.2))
    (h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : Z × F ↦ h p.2 p.1)) :
    LowerSemicontinuous (paramInfFun h) := by
  intro z₀ c hc
  obtain ⟨α, hcα, hαp⟩ := exists_real_between_ereal hc
  obtain ⟨V, hV, R, hR⟩ :=
    VariationalAnalysis.isLevelBoundedLocallyUniformly_iff_exists_norm_le.1 h_ulb z₀ α
  have hK : ∀ y ∈ Metric.closedBall (0 : F) R,
      ∀ᶠ q : Z × F in 𝓝 (z₀, y), (α : EReal) < h q.2 q.1 := fun y _ ↦
    (h_lsc.comp continuous_swap) (z₀, y) α
      (hαp.trans_le (by rw [paramInfFun_apply]; exact iInf_le _ y))
  have htube := (isCompact_closedBall (0 : F) R).eventually_forall_of_forall_eventually
    (P := fun z y ↦ (α : EReal) < h y z) hK
  filter_upwards [hV, htube] with z hzV hzK
  refine hcα.trans_le ?_
  rw [paramInfFun_apply]
  refine le_iInf fun y ↦ ?_
  by_cases hy : y ∈ Metric.closedBall (0 : F) R
  · exact (hzK y hy).le
  · rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact le_of_not_gt fun hlt ↦ hy (hR z hzV y hlt.le)

/-- Rockafellar–Wets Theorem 1.17(a), nonemptiness and compactness of `paramArgminSet h z₀` when
`paramInfFun h z₀ ≠ ⊤`. -/
theorem nonempty_and_isCompact_paramArgminSet {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace Z] {h : F → Z → EReal}
    (h_nbot : ∀ y z, h y z ≠ ⊥) (h_lsc : LowerSemicontinuous (fun p : F × Z ↦ h p.1 p.2))
    (h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : Z × F ↦ h p.2 p.1))
    {z₀ : Z} (htop : paramInfFun h z₀ ≠ ⊤) :
    (paramArgminSet h z₀).Nonempty ∧ IsCompact (paramArgminSet h z₀) := by
  have hex_top : ∃ y : F, h y z₀ < ⊤ :=
    iInf_lt_iff.1 (by rw [← paramInfFun_apply]; exact lt_top_iff_ne_top.2 htop)
  obtain ⟨y₀, _, hinf, hne_top, hne_bot⟩ :=
    Optimization.Bilevel.exists_isMin_of_isLevelBoundedLocallyUniformlyOn
      (Optimization.Bilevel.isLevelBoundedLocallyUniformlyOn_univ_iff.2 h_ulb) (mem_univ z₀)
      (h_lsc.comp (continuous_id.prodMk continuous_const))
      (fun y ↦ bot_lt_iff_ne_bot.2 (h_nbot y z₀)) hex_top
  rw [← paramInfFun_apply] at hinf hne_top hne_bot
  refine ⟨⟨y₀, mem_paramArgminSet_iff.2 ⟨hne_bot, hne_top, hinf.symm⟩⟩, ?_⟩
  set s : ℝ := (paramInfFun h z₀).toReal
  have hs_eq : paramInfFun h z₀ = (s : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
  obtain ⟨V, hV, R, hR⟩ :=
    VariationalAnalysis.isLevelBoundedLocallyUniformly_iff_exists_norm_le.1 h_ulb z₀ s
  have heq_set : paramArgminSet h z₀ = {y : F | h y z₀ ≤ (s : EReal)} := by
    ext y
    simp only [mem_paramArgminSet_iff, hs_eq, mem_ofPred_eq]
    refine ⟨fun hy ↦ hy.2.2.le, fun hle ↦ ?_⟩
    have hle_inf : paramInfFun h z₀ ≤ h y z₀ := by rw [paramInfFun_apply]; exact iInf_le _ y
    exact ⟨hs_eq ▸ hne_bot, hs_eq ▸ hne_top, le_antisymm hle (hs_eq ▸ hle_inf)⟩
  rw [heq_set]
  exact (isCompact_closedBall (0 : F) R).of_isClosed_subset
    ((h_lsc.comp (continuous_id.prodMk continuous_const)).isClosed_preimage s) fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR z₀ (mem_of_mem_nhds hV) y hy

/-- Rockafellar–Wets Theorem 1.17(b): boundedness and cluster-point optimality of parametric
minimizer sequences. -/
theorem isBounded_and_clusterPt_mem_paramArgminSet {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace Z] {h : F → Z → EReal}
    (h_nbot : ∀ y z, h y z ≠ ⊥) (h_lsc : LowerSemicontinuous (fun p : F × Z ↦ h p.1 p.2))
    (h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : Z × F ↦ h p.2 p.1))
    {z : ℕ → Z} {z' : Z} {y : ℕ → F}
    (hz : Tendsto z atTop (𝓝 z')) (hy : ∀ k, y k ∈ paramArgminSet h (z k))
    (hp_lim : Tendsto (fun k ↦ paramInfFun h (z k)) atTop (𝓝 (paramInfFun h z')))
    (htop : paramInfFun h z' ≠ ⊤) :
    Bornology.IsBounded (range y) ∧
      ∀ y₀, MapClusterPt y₀ atTop y → y₀ ∈ paramArgminSet h z' := by
  have hbot : paramInfFun h z' ≠ ⊥ := paramInfFun_ne_bot h_nbot h_lsc h_ulb z'
  set s : ℝ := (paramInfFun h z').toReal
  have hs_eq : paramInfFun h z' = (s : EReal) := (EReal.coe_toReal htop hbot).symm
  refine ⟨?_, fun y₀ hcl ↦ ⟨hbot, htop, le_antisymm ?_
    (by rw [paramInfFun_apply]; exact iInf_le _ y₀)⟩⟩
  · obtain ⟨V, hV, R, hR⟩ :=
      VariationalAnalysis.isLevelBoundedLocallyUniformly_iff_exists_norm_le.1 h_ulb z' (s + 1)
    have hlt_s : paramInfFun h z' < ((s + 1 : ℝ) : EReal) := by
      rw [hs_eq]; exact EReal.coe_lt_coe_iff.2 (lt_add_one s)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      ((hz.eventually hV).and (hp_lim.eventually (Iio_mem_nhds hlt_s)))
    have htail : Bornology.IsBounded ((fun k : ℕ ↦ y (k + N)) '' univ) :=
      (Metric.isBounded_closedBall (x := (0 : F)) (r := R)).subset fun _ ⟨k, _, heq⟩ ↦ by
        rw [← heq, Metric.mem_closedBall, dist_zero_right]
        have ⟨hzk, hpk⟩ := hN (k + N) (Nat.le_add_left N k)
        exact hR _ hzk _ ((mem_paramArgminSet_iff.1 (hy (k + N))).2.2.le.trans hpk.le)
    refine (((Finset.range N).finite_toSet.image y).isBounded.union htail).subset ?_
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k N with hlt | hge
    · exact Or.inl ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 hlt), rfl⟩
    · exact Or.inr ⟨k - N, trivial, congrArg y (Nat.sub_add_cancel hge)⟩
  · by_contra hgt; push Not at hgt
    obtain ⟨c, hpc, hcy⟩ := exists_real_between_ereal hgt
    obtain ⟨U, hU_nhds, V, hV_nhds, hUV⟩ := mem_nhds_prod_iff.1 (h_lsc (y₀, z') c hcy)
    obtain ⟨k, hykU, hzkV, hpk_lt⟩ := ((hcl.frequently hU_nhds).and_eventually
      ((hz.eventually hV_nhds).and (hp_lim.eventually (Iio_mem_nhds hpc)))).exists
    have hck : (c : EReal) < h (y k) (z k) := hUV (mk_mem_prod hykU hzkV)
    exact not_lt_of_gt (hck.trans_eq (mem_paramArgminSet_iff.1 (hy k)).2.2) hpk_lt

/-- Rockafellar–Wets Theorem 1.17(c): relative continuity of `paramInfFun h` at `z'` within `S`. -/
theorem continuousWithinAt_paramInfFun {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace Z] {h : F → Z → EReal}
    (h_lsc : LowerSemicontinuous (fun p : F × Z ↦ h p.1 p.2))
    (h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : Z × F ↦ h p.2 p.1))
    {S : Set Z} {z' : Z} {y' : F} (hy' : y' ∈ paramArgminSet h z')
    (hcont_y' : ContinuousWithinAt (fun z ↦ h y' z) S z') :
    ContinuousWithinAt (paramInfFun h) S z' := by
  have hlsc_p := lowerSemicontinuous_paramInfFun h_lsc h_ulb z'
  refine tendsto_order.2 ⟨fun b hb ↦ nhdsWithin_le_nhds (hlsc_p b hb), fun b hb ↦ ?_⟩
  refine ((tendsto_order.1 hcont_y').2 b
    ((mem_paramArgminSet_iff.1 hy').2.2.trans_lt hb)).mono fun z hz ↦ ?_
  rw [paramInfFun_apply]
  exact (iInf_le _ y').trans_lt hz

/-- Real-valued specialization of Rockafellar–Wets Theorem 1.17(c) for `(paramInfFun h ·).toReal`.
-/
theorem continuousWithinAt_toReal_paramInfFun {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace Z] {h : F → Z → EReal}
    (h_lsc : LowerSemicontinuous (fun p : F × Z ↦ h p.1 p.2))
    (h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : Z × F ↦ h p.2 p.1))
    {S : Set Z} {z' : Z} {y' : F} (hy' : y' ∈ paramArgminSet h z')
    (hcont_y' : ContinuousWithinAt (fun z ↦ h y' z) S z') :
    ContinuousWithinAt (fun z ↦ (paramInfFun h z).toReal) S z' := by
  have hp_cont := continuousWithinAt_paramInfFun h_lsc h_ulb hy' hcont_y'
  set s : ℝ := (paramInfFun h z').toReal
  have hs_eq : paramInfFun h z' = (s : EReal) :=
    (EReal.coe_toReal (mem_paramArgminSet_iff.1 hy').2.1
      (mem_paramArgminSet_iff.1 hy').1).symm
  have htoReal : Tendsto EReal.toReal (𝓝 (paramInfFun h z')) (𝓝 s) := by
    rw [hs_eq]; refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · filter_upwards [Ioo_mem_nhds (EReal.coe_lt_coe_iff.2 ha)
        (EReal.coe_lt_coe_iff.2 (lt_add_one s))] with w ⟨hw1, hw2⟩
      have hcoe := EReal.coe_toReal (ne_top_of_lt hw2) (ne_bot_of_gt hw1)
      exact EReal.coe_lt_coe_iff.1 (hcoe.symm ▸ hw1)
    · filter_upwards [Ioo_mem_nhds (EReal.coe_lt_coe_iff.2 (sub_one_lt s))
        (EReal.coe_lt_coe_iff.2 hb)] with w ⟨hw1, hw2⟩
      have hcoe := EReal.coe_toReal (ne_top_of_lt hw2) (ne_bot_of_gt hw1)
      exact EReal.coe_lt_coe_iff.1 (hcoe.symm ▸ hw2)
  exact htoReal.comp hp_cont

private lemma lowerSemicontinuous_constrainedERealObj_on_open
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y : Set F} (hY_closed : IsClosed Y) {Ω : Set E}
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y))) :
    LowerSemicontinuous (fun p : F × Ω ↦ constrainedERealObj Y g p.1 p.2.1) := by
  intro ⟨y₀, x₀⟩ c hc; dsimp only at hc
  by_cases hy₀ : y₀ ∈ Y
  · rw [constrainedERealObj_of_mem g hy₀ x₀.1] at hc
    obtain ⟨r, hcr, hr_lt⟩ := exists_real_between_ereal hc; rw [EReal.coe_lt_coe_iff] at hr_lt
    have hg_pair : ContinuousOn (fun p : F × Ω ↦ g (WithLp.toLp 2 (p.2.1, p.1))) (Y ×ˢ univ) :=
      hg_cont.comp (continuous_toLp_prod.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        continuous_fst)).continuousOn fun ⟨y, x⟩ ⟨hy, _⟩ ↦ ⟨(x.1, y), ⟨x.2, hy⟩, rfl⟩
    obtain ⟨U, hU_open, hyxU, hU_sub⟩ := mem_nhdsWithin.1
      ((hg_pair (y₀, x₀) ⟨hy₀, trivial⟩).eventually (Ioi_mem_nhds hr_lt))
    refine Filter.mem_of_superset (hU_open.mem_nhds hyxU) fun ⟨y, x⟩ hpU ↦ ?_
    change c < constrainedERealObj Y g y x.1
    by_cases hy : y ∈ Y
    · rw [constrainedERealObj_of_mem g hy x.1]
      exact hcr.trans (EReal.coe_lt_coe_iff.2 (hU_sub ⟨hpU, hy, trivial⟩))
    · rw [constrainedERealObj_of_notMem g hy x.1]; exact hcr.trans (EReal.coe_lt_top r)
  · rw [constrainedERealObj_of_notMem g hy₀ x₀.1] at hc
    refine Filter.mem_of_superset ((hY_closed.isOpen_compl.prod isOpen_univ).mem_nhds
      ⟨hy₀, trivial⟩) fun ⟨y, x⟩ ⟨hy, _⟩ ↦ ?_
    change c < constrainedERealObj Y g y x.1; rwa [constrainedERealObj_of_notMem g hy x.1]

private lemma isLevelBoundedLocallyUniformly_subtype_constrainedERealObj
    {E F : Type*} [TopologicalSpace E] [SeminormedAddCommGroup F]
    {Y : Set F} {Ω : Set E} {g : WithLp 2 (E × F) → ℝ} (hlb : IsLevelBoundedOn Y g) :
    VariationalAnalysis.IsLevelBoundedLocallyUniformly
      (fun p : Ω × F ↦ constrainedERealObj Y g p.2 p.1.1) := by
  intro z' M
  obtain ⟨V, hV, B, hB, hsub⟩ := isLevelBoundedOn_iff_isLevelBoundedLocallyUniformly.1 hlb z'.1 M
  exact ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV,
    B, hB, fun z hz y hy ↦ hsub z.1 hz y hy⟩

/-- Under `IsLevelBoundedOn Y g` with `Y` nonempty and closed and `g` continuous on `Ω ×ˢ Y`, for
every `x ∈ Ω`, `bilevelArgminSet Y g x` is nonempty and compact. -/
theorem nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) {Ω : Set E}
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    (hlb : IsLevelBoundedOn Y g) {x : E} (hx : x ∈ Ω) :
    (bilevelArgminSet Y g x).Nonempty ∧ IsCompact (bilevelArgminSet Y g x) := by
  let h : F → Ω → EReal := fun y z ↦ constrainedERealObj Y g y z.1
  have h_nbot : ∀ y (z : Ω), h y z ≠ ⊥ := fun y z ↦ constrainedERealObj_ne_bot Y g y z.1
  have h_lsc := lowerSemicontinuous_constrainedERealObj_on_open hY_closed hg_cont
  have h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : Ω × F ↦ h p.2 p.1) :=
    isLevelBoundedLocallyUniformly_subtype_constrainedERealObj hlb
  obtain ⟨y₁, hy₁⟩ := hY_ne
  have hy₁_ne_top : h y₁ ⟨x, hx⟩ ≠ ⊤ := by
    dsimp [h]; rw [constrainedERealObj_of_mem g hy₁ x]; exact EReal.coe_ne_top _
  have htop : paramInfFun h ⟨x, hx⟩ ≠ ⊤ := ne_top_of_le_ne_top hy₁_ne_top
    (by rw [paramInfFun_apply]; exact iInf_le (fun y ↦ h y ⟨x, hx⟩) y₁)
  obtain ⟨⟨y₀, hy₀⟩, hcomp⟩ := nonempty_and_isCompact_paramArgminSet h_nbot h_lsc h_ulb htop
  have heq : paramArgminSet h ⟨x, hx⟩ = bilevelArgminSet Y g x := by
    ext y
    simp only [mem_paramArgminSet_iff, htop, ne_eq, not_false_eq_true,
      (mem_paramArgminSet_iff.1 hy₀).1, true_and, mem_bilevelArgminSet_iff]
    refine ⟨fun hy_eq ↦ ?_, fun ⟨hyY, hmin⟩ ↦ ?_⟩
    · have hyY : y ∈ Y := by
        by_contra hnot; dsimp [h] at hy_eq
        rw [constrainedERealObj_of_notMem g hnot x] at hy_eq; exact htop hy_eq.symm
      refine ⟨hyY, fun y' hy' ↦ ?_⟩
      have hle : h y ⟨x, hx⟩ ≤ h y' ⟨x, hx⟩ :=
        hy_eq.le.trans (by rw [paramInfFun_apply]; exact iInf_le _ y')
      dsimp [h] at hle
      rwa [constrainedERealObj_of_mem g hyY x, constrainedERealObj_of_mem g hy' x,
        EReal.coe_le_coe_iff] at hle
    · rw [paramInfFun_apply]
      refine le_antisymm (le_iInf fun y' ↦ ?_) (iInf_le (fun u ↦ h u ⟨x, hx⟩) y)
      by_cases hy' : y' ∈ Y
      · dsimp [h]; rw [constrainedERealObj_of_mem g hyY x, constrainedERealObj_of_mem g hy' x,
          EReal.coe_le_coe_iff]; exact hmin hy'
      · dsimp [h]; rw [constrainedERealObj_of_notMem g hy' x]; exact le_top
  rw [← heq]; exact ⟨⟨y₀, hy₀⟩, hcomp⟩

/-- Under `IsLevelBoundedOn Y g` with `Y` nonempty and closed and `g` continuous on `Ω ×ˢ Y`
(`Ω` open), `bilevelValueFun Y g` is continuous on `Ω` and sequential lower-level minimizers are
bounded with cluster points in `bilevelArgminSet Y g x₀`. -/
theorem continuousOn_bilevelValueFun_and_clusterPt_mem_of_isLevelBoundedOn
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Set F} (hY_ne : Y.Nonempty) (hY_closed : IsClosed Y) {Ω : Set E} (hΩ : IsOpen Ω)
    {g : WithLp 2 (E × F) → ℝ} (hg_cont : ContinuousOn g (WithLp.toLp 2 '' (Ω ×ˢ Y)))
    (hlb : IsLevelBoundedOn Y g) :
    ContinuousOn (bilevelValueFun Y g) Ω ∧
      ∀ {x₀ : E} (_ : x₀ ∈ Ω) {x : ℕ → E} {y : ℕ → F},
        Tendsto x atTop (𝓝 x₀) → (∀ k, x k ∈ Ω) → (∀ k, y k ∈ bilevelArgminSet Y g (x k)) →
        Bornology.IsBounded (range y) ∧
          ∀ y₀, MapClusterPt y₀ atTop y → y₀ ∈ bilevelArgminSet Y g x₀ := by
  let h : F → Ω → EReal := fun y z ↦ constrainedERealObj Y g y z.1
  have h_nbot : ∀ y (z : Ω), h y z ≠ ⊥ := fun y z ↦ constrainedERealObj_ne_bot Y g y z.1
  have h_lsc := lowerSemicontinuous_constrainedERealObj_on_open hY_closed hg_cont
  have h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : Ω × F ↦ h p.2 p.1) :=
    isLevelBoundedLocallyUniformly_subtype_constrainedERealObj hlb
  have hval_eq : ∀ z : Ω, paramInfFun h z = (bilevelValueFun Y g z.1 : EReal) ∧
      paramArgminSet h z = bilevelArgminSet Y g z.1 := fun z ↦ by
    obtain ⟨⟨y₀, hy₀⟩, _⟩ :=
      nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn hY_ne hY_closed hg_cont hlb z.2
    have hy₀_mem := mem_bilevelArgminSet_iff.1 hy₀
    have hinf_eq : paramInfFun h z = (bilevelValueFun Y g z.1 : EReal) := by
      rw [bilevelValueFun_eq_of_mem_bilevelArgminSet hy₀, paramInfFun_apply]
      refine le_antisymm ((iInf_le (fun y ↦ h y z) y₀).trans ?_) (le_iInf fun y' ↦ ?_)
      · dsimp [h]; rw [constrainedERealObj_of_mem g hy₀_mem.1 z.1]
      · by_cases hy' : y' ∈ Y
        · dsimp [h]; rw [constrainedERealObj_of_mem g hy' z.1, EReal.coe_le_coe_iff]
          exact hy₀_mem.2 hy'
        · dsimp [h]; rw [constrainedERealObj_of_notMem g hy' z.1]; exact le_top
    refine ⟨hinf_eq, Set.ext fun y ↦ ?_⟩
    rw [mem_paramArgminSet_iff, hinf_eq,
      mem_bilevelArgminSet_iff_eq_bilevelValueFun
        (bddBelow_image_of_nonempty_bilevelArgminSet ⟨y₀, hy₀⟩)]
    by_cases hyY : y ∈ Y
    · dsimp [h]; rw [constrainedERealObj_of_mem g hyY z.1]; simp [hyY]
    · dsimp [h]; rw [constrainedERealObj_of_notMem g hyY z.1]; simp [hyY]
  have hcont_Ω : ContinuousOn (bilevelValueFun Y g) Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_iff_continuousAt.2 fun z' ↦ ?_
    obtain ⟨⟨y', hy'⟩, _⟩ :=
      nonempty_and_isCompact_bilevelArgminSet_of_isLevelBoundedOn hY_ne hY_closed hg_cont hlb z'.2
    have hy'_mem := mem_bilevelArgminSet_iff.1 hy'
    have hmap : Continuous (fun z : Ω ↦ (⟨WithLp.toLp 2 (z.1, y'),
        ⟨(z.1, y'), ⟨z.2, hy'_mem.1⟩, rfl⟩⟩ : WithLp.toLp 2 '' (Ω ×ˢ Y))) :=
      Continuous.subtype_mk (continuous_toLp_prod.comp
        (continuous_subtype_val.prodMk continuous_const)) _
    have hcy' : Continuous (fun z : Ω ↦ h y' z) := by
      have hreal : Continuous (fun z : Ω ↦ g (WithLp.toLp 2 (z.1, y'))) :=
        (continuousOn_iff_continuous_domRestrict.1 hg_cont).comp hmap
      rw [show (fun z : Ω ↦ h y' z) = fun z : Ω ↦ (g (WithLp.toLp 2 (z.1, y')) : EReal) from
        funext fun z ↦ constrainedERealObj_of_mem g hy'_mem.1 z.1]
      exact continuous_coe_real_ereal.comp hreal
    have htoR := continuousWithinAt_toReal_paramInfFun h_lsc h_ulb (S := univ)
      ((hval_eq z').2.symm ▸ hy') hcy'.continuousAt.continuousWithinAt
    rw [continuousWithinAt_univ] at htoR
    refine htoR.congr (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Set.domRestrict]; rw [(hval_eq z).1, EReal.toReal_coe]
  refine ⟨hcont_Ω, fun {x₀} hx₀ {x} {y} hx_lim hx_Ω hy_mem ↦ ?_⟩
  let z : ℕ → Ω := fun k ↦ ⟨x k, hx_Ω k⟩; let z' : Ω := ⟨x₀, hx₀⟩
  have hz_lim : Tendsto z atTop (𝓝 z') := tendsto_subtype_rng.2 hx_lim
  have hp_lim : Tendsto (fun k ↦ paramInfFun h (z k)) atTop (𝓝 (paramInfFun h z')) := by
    have hv_lim := (ContinuousWithinAt.continuousAt (hcont_Ω x₀ hx₀) (hΩ.mem_nhds hx₀)).tendsto.comp
      hx_lim
    have hc_lim : Tendsto (fun k ↦ (bilevelValueFun Y g (x k) : EReal)) atTop
        (𝓝 (bilevelValueFun Y g x₀ : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp hv_lim
    rw [← (hval_eq z').1] at hc_lim
    exact hc_lim.congr fun k ↦ ((hval_eq (z k)).1).symm
  obtain ⟨hbdd, hcl⟩ := isBounded_and_clusterPt_mem_paramArgminSet h_nbot h_lsc h_ulb hz_lim
    (fun k ↦ (hval_eq (z k)).2.symm ▸ hy_mem k) hp_lim
    (by rw [(hval_eq z').1]; exact EReal.coe_ne_top _)
  exact ⟨hbdd, fun y₀ hy₀ ↦ (hval_eq z').2 ▸ hcl y₀ hy₀⟩

section SharpnessAndWitness

/-- **Sharpness counterexample to literal Theorem 1.17(a)** (`\label{thm:uniformlevelbounded}`(a),
`smoothing_bilevel.tex:664`): continuity of `h y' ·` on `U` at a single `y' ∈ paramArgminSet h z'`
implies continuity of `paramInfFun h` at `z'` within `U` (`ContinuousWithinAt`), **not** on all of
`U`. On `F = Z = ℝ`, `h y z := if y = 0 then 0 else if y = 1 ∧ 1 ≤ z then -1 else y ^ 2` is proper,
jointly lower semicontinuous, and locally uniformly level-bounded with `0 ∈ paramArgminSet h 0` and
`ContinuousOn (fun z ↦ h 0 z) Set.univ`, yet `paramInfFun h` jumps from `0` (`z < 1`) to `-1`
(`1 ≤ z`) and hence fails `ContinuousOn (paramInfFun h) Set.univ`. -/
theorem not_continuousOn_paramInfFun_of_continuousWithinAt :
    let h : ℝ → ℝ → EReal := fun y z ↦
      if y = 0 then (0 : EReal)
      else if y = 1 ∧ 1 ≤ z then (-1 : EReal)
      else ((y ^ 2 : ℝ) : EReal)
    (∀ y z, h y z ≠ ⊥) ∧
      LowerSemicontinuous (fun p : ℝ × ℝ ↦ h p.1 p.2) ∧
      VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : ℝ × ℝ ↦ h p.2 p.1) ∧
      (0 : ℝ) ∈ paramArgminSet h 0 ∧
      ContinuousOn (fun z ↦ h 0 z) Set.univ ∧
      ¬ ContinuousOn (paramInfFun h) Set.univ := by
  dsimp only
  let h : ℝ → ℝ → EReal := fun y z ↦
    if y = 0 then (0 : EReal)
    else if y = 1 ∧ 1 ≤ z then (-1 : EReal)
    else ((y ^ 2 : ℝ) : EReal)
  have h_nbot : ∀ y z, h y z ≠ ⊥ := fun y z ↦ by
    dsimp only [h]
    split_ifs <;> exact EReal.coe_ne_bot _
  have h_lsc : LowerSemicontinuous (fun p : ℝ × ℝ ↦ h p.1 p.2) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro b
    induction b with
    | bot =>
      have heq : (fun p : ℝ × ℝ ↦ h p.1 p.2) ⁻¹' Iic (⊥ : EReal) = ∅ :=
        eq_empty_of_forall_notMem fun p hp ↦ h_nbot p.1 p.2 (le_bot_iff.1 hp)
      rw [heq]; exact isClosed_empty
    | top =>
      have heq : (fun p : ℝ × ℝ ↦ h p.1 p.2) ⁻¹' Iic (⊤ : EReal) = univ := by ext _; simp
      rw [heq]; exact isClosed_univ
    | coe c =>
      by_cases hc : c < -1
      · have heq : (fun p : ℝ × ℝ ↦ h p.1 p.2) ⁻¹' Iic (c : EReal) = ∅ := by
          refine eq_empty_of_forall_notMem fun ⟨y, z⟩ hy ↦ ?_
          change h y z ≤ (c : EReal) at hy
          dsimp only [h] at hy
          split_ifs at hy
          · rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hy; linarith
          · rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hy; linarith
          · rw [EReal.coe_le_coe_iff] at hy; nlinarith [sq_nonneg y]
        rw [heq]; exact isClosed_empty
      · have hc_ge : -1 ≤ c := not_lt.1 hc
        have heq : (fun p : ℝ × ℝ ↦ h p.1 p.2) ⁻¹' Iic (c : EReal) =
            ({(1 : ℝ)} ×ˢ Set.Ici (1 : ℝ)) ∪ {p : ℝ × ℝ | p.1 ^ 2 ≤ c} := by
          ext ⟨y, z⟩
          simp only [mem_preimage, mem_Iic, mem_union, mem_prod, mem_singleton_iff, mem_Ici,
            mem_ofPred_eq]
          constructor
          · intro hy
            dsimp only [h] at hy
            split_ifs at hy with h0 h1
            · rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hy
              rw [h0, sq, mul_zero]; exact Or.inr hy
            · exact Or.inl h1
            · exact Or.inr (EReal.coe_le_coe_iff.1 hy)
          · rintro (⟨rfl, hz⟩ | hsq)
            · dsimp only [h]
              rw [ite_eq_right_iff.2 (fun h0 ↦ absurd h0 one_ne_zero),
                ite_eq_left_iff.2 (fun h1 ↦ absurd ⟨rfl, hz⟩ h1)]
              rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
              exact hc_ge
            · dsimp only [h]
              split_ifs with h0 h1
              · rw [h0, sq, mul_zero] at hsq
                rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
                exact hsq
              · rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]
                exact hc_ge
              · exact EReal.coe_le_coe_iff.2 hsq
        rw [heq]
        exact (isClosed_singleton.prod isClosed_Ici).union
          (isClosed_Iic.preimage (continuous_fst.pow 2))
  have h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : ℝ × ℝ ↦ h p.2 p.1) := by
    rw [VariationalAnalysis.isLevelBoundedLocallyUniformly_iff_exists_norm_le]
    intro _ α
    refine ⟨univ, univ_mem, max 1 (Real.sqrt (max α 0)), fun z _ y hy ↦ ?_⟩
    dsimp only [h] at hy
    split_ifs at hy with h0 h1
    · rw [h0, norm_zero]; exact le_trans zero_le_one (le_max_left _ _)
    · rw [h1.1, norm_one]; exact le_max_left _ _
    · rw [EReal.coe_le_coe_iff] at hy
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (hy.trans (le_max_left _ _))).trans (le_max_right _ _)
  have hp_lt_one : ∀ z < (1 : ℝ), paramInfFun h z = (0 : EReal) := fun z hz ↦ by
    rw [paramInfFun_apply]
    refine le_antisymm ((iInf_le _ (0 : ℝ)).trans (by simp [h])) (le_iInf fun y ↦ ?_)
    dsimp only [h]
    split_ifs with h0 h1
    · exact le_rfl
    · exact False.elim (hz.not_ge h1.2)
    · exact EReal.coe_nonneg.2 (sq_nonneg y)
  have hp_zero : paramInfFun h 0 = (0 : EReal) := hp_lt_one 0 zero_lt_one
  have hmem0 : (0 : ℝ) ∈ paramArgminSet h 0 := by
    rw [mem_paramArgminSet_iff, hp_zero]
    exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, by simp [h]⟩
  have hcont0 : ContinuousOn (fun z ↦ h 0 z) Set.univ := by
    have heq : (fun z : ℝ ↦ h 0 z) = fun _ ↦ (0 : EReal) := funext fun z ↦ by simp [h]
    rw [heq]; exact continuousOn_const
  refine ⟨h_nbot, h_lsc, h_ulb, hmem0, hcont0, fun hcont ↦ ?_⟩
  have hp_one : paramInfFun h 1 = (-1 : EReal) := by
    rw [paramInfFun_apply]
    refine le_antisymm ((iInf_le _ (1 : ℝ)).trans (by simp [h])) (le_iInf fun y ↦ ?_)
    dsimp only [h]
    split_ifs
    · rw [← EReal.coe_one, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
    · exact le_rfl
    · rw [← EReal.coe_one, ← EReal.coe_neg, EReal.coe_le_coe_iff]; nlinarith [sq_nonneg y]
  have hcont1 : ContinuousAt (paramInfFun h) 1 := (continuousOn_univ.1 hcont).continuousAt
  have hseq_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hp_lim1 : Tendsto (fun n : ℕ ↦ paramInfFun h (1 - ((n : ℝ) + 1)⁻¹)) atTop
      (𝓝 (paramInfFun h 1)) := hcont1.tendsto.comp hseq_lim
  have hp_lim0 : Tendsto (fun n : ℕ ↦ paramInfFun h (1 - ((n : ℝ) + 1)⁻¹)) atTop
      (𝓝 (0 : EReal)) := by
    have hconst : (fun n : ℕ ↦ paramInfFun h (1 - ((n : ℝ) + 1)⁻¹)) = fun _ ↦ (0 : EReal) :=
      funext fun n ↦ hp_lt_one _ (sub_lt_self 1 (by positivity))
    rw [hconst]; exact tendsto_const_nhds
  have heq : paramInfFun h 1 = (0 : EReal) := tendsto_nhds_unique hp_lim1 hp_lim0
  rw [hp_one] at heq
  exact absurd (congrArg EReal.toReal heq) (by norm_num)

/-- Unconditional non-degenerate joint-hypothesis witness for `continuousWithinAt_paramInfFun`,
`continuousWithinAt_toReal_paramInfFun`, and `isBounded_and_clusterPt_mem_paramArgminSet` on
`h y z = ((y - z) ^ 2 : EReal)` over `F = Z = ℝ` with `z k = y k = ((k : ℝ) + 1)⁻¹ → 0`. -/
theorem witness_uniformLevelBounded_thm117 :
    let h : ℝ → ℝ → EReal := fun y z ↦ (((y - z) ^ 2 : ℝ) : EReal)
    let z : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let y : ℕ → ℝ := z
    (∀ a b : ℝ, h a b ≠ ⊥) ∧
      LowerSemicontinuous (fun p : ℝ × ℝ ↦ h p.1 p.2) ∧
      VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : ℝ × ℝ ↦ h p.2 p.1) ∧
      (0 : ℝ) ∈ paramArgminSet h 0 ∧
      ContinuousWithinAt (fun z₀ ↦ h 0 z₀) Set.univ 0 ∧
      ContinuousWithinAt (paramInfFun h) Set.univ 0 ∧
      ContinuousWithinAt (fun z₀ ↦ (paramInfFun h z₀).toReal) Set.univ 0 ∧
      Tendsto z atTop (𝓝 0) ∧
      (∀ k, y k ∈ paramArgminSet h (z k)) ∧
      Tendsto (fun k ↦ paramInfFun h (z k)) atTop (𝓝 (paramInfFun h 0)) ∧
      paramInfFun h 0 ≠ ⊤ ∧
      Bornology.IsBounded (Set.range y) ∧
      (∀ y₀, MapClusterPt y₀ atTop y → y₀ ∈ paramArgminSet h 0) := by
  dsimp only
  let h : ℝ → ℝ → EReal := fun y z ↦ (((y - z) ^ 2 : ℝ) : EReal)
  let z : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have h_nbot : ∀ a b : ℝ, h a b ≠ ⊥ := fun a b ↦ EReal.coe_ne_bot _
  have h_lsc : LowerSemicontinuous (fun p : ℝ × ℝ ↦ h p.1 p.2) :=
    (continuous_coe_real_ereal.comp ((continuous_fst.sub continuous_snd).pow 2)).lowerSemicontinuous
  have h_ulb : VariationalAnalysis.IsLevelBoundedLocallyUniformly (fun p : ℝ × ℝ ↦ h p.2 p.1) := by
    rw [VariationalAnalysis.isLevelBoundedLocallyUniformly_iff_exists_norm_le]
    intro z₀ α
    refine ⟨Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ zero_lt_one,
      |z₀| + 1 + Real.sqrt (max α 0), fun z' hz' y' hy' ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hz'
    rw [EReal.coe_le_coe_iff] at hy'
    have hsq : |y' - z'| ≤ Real.sqrt (max α 0) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hy'.trans (le_max_left _ _))
    have hz_abs : |z'| ≤ |z₀| + 1 := by
      have := abs_sub_abs_le_abs_sub z' z₀
      linarith
    rw [Real.norm_eq_abs]
    calc |y'| = |(y' - z') + z'| := by ring_nf
      _ ≤ |y' - z'| + |z'| := abs_add_le _ _
      _ ≤ Real.sqrt (max α 0) + (|z₀| + 1) := add_le_add hsq hz_abs
      _ = |z₀| + 1 + Real.sqrt (max α 0) := by ring
  have hp_eq : ∀ z₀ : ℝ, paramInfFun h z₀ = (0 : EReal) := fun z₀ ↦ by
    rw [paramInfFun_apply]
    refine le_antisymm ((iInf_le _ z₀).trans (by simp [h]))
      (le_iInf fun a ↦ EReal.coe_nonneg.2 (sq_nonneg _))
  have hmem : ∀ z₀ : ℝ, z₀ ∈ paramArgminSet h z₀ := fun z₀ ↦ by
    rw [mem_paramArgminSet_iff, hp_eq z₀]
    exact ⟨EReal.coe_ne_bot 0, EReal.coe_ne_top 0, by simp [h]⟩
  have hcont0 : ContinuousWithinAt (fun z₀ : ℝ ↦ h 0 z₀) Set.univ 0 := by
    have hc : Continuous (fun z₀ : ℝ ↦ (((0 - z₀) ^ 2 : ℝ) : EReal)) :=
      continuous_coe_real_ereal.comp ((continuous_const.sub continuous_id).pow 2)
    exact hc.continuousWithinAt
  have hp_cont : ContinuousWithinAt (paramInfFun h) Set.univ 0 :=
    continuousWithinAt_paramInfFun h_lsc h_ulb (hmem 0) hcont0
  have hp_toReal : ContinuousWithinAt (fun z₀ ↦ (paramInfFun h z₀).toReal) Set.univ 0 :=
    continuousWithinAt_toReal_paramInfFun h_lsc h_ulb (hmem 0) hcont0
  have hz_lim : Tendsto z atTop (𝓝 0) := by
    simpa [z, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hp_lim : Tendsto (fun k ↦ paramInfFun h (z k)) atTop (𝓝 (paramInfFun h 0)) := by
    simp only [hp_eq]; exact tendsto_const_nhds
  have htop0 : paramInfFun h 0 ≠ ⊤ := by rw [hp_eq 0]; exact EReal.coe_ne_top 0
  obtain ⟨hbdd, hcl⟩ := isBounded_and_clusterPt_mem_paramArgminSet h_nbot h_lsc h_ulb
    hz_lim (fun k ↦ hmem (z k)) hp_lim htop0
  exact ⟨h_nbot, h_lsc, h_ulb, hmem 0, hcont0, hp_cont, hp_toReal, hz_lim,
    fun k ↦ hmem (z k), hp_lim, htop0, hbdd, hcl⟩

end SharpnessAndWitness

end UniformLevelBoundedness

end Papers.arxiv_2401_17852
