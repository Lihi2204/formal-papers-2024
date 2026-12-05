module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Perturbation Analysis of Error Bounds for Convex Functions on Banach Spaces",
   arXiv:2410.03687 (v1), https://arxiv.org/abs/2410.03687. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_03687/README.md.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2410_03687.Defs
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Topology.MetricSpace.Ekeland
/-!
# Stability of Global Error Bounds on Banach Spaces (`arXiv:2410.03687v1`, §3 part 2)

## Source correspondence & formalization notes (`Perturbation_Version1-1.tex`, lines 782–1091)
* `\label{th3.3}` (`\label{3-9}`–`\label{3.13}`):
  `posPart_ge_mul_infEDist_of_boundary_slope_le_neg`,
  `hasGlobalErrorBound_of_boundary_slope_le_neg`,
  `minSphereDirDeriv_le_neg_of_boundary_slope_le_neg`, `globalStability_sublevel_of_boundary_slope`,
  `boundary_slope_of_globalStability_frontier_zero`, `counterexample_thm_3_3_i_empty_sublevel`.
* `\label{re3-2}`: `expMinusOne`, `expMinusOneTilt`,
  `expMinusOne_boundary_slope_and_not_frontier_stability`.
* `\label{th3.4}`, `\label{3.21}`: `exists_eps_minSphereDirDeriv_ge_of_lt_tau`,
  `globalStability_frontier_zero_tfae`, `counterexample_claim_3_21_at_tau`,
  `expMinusOne_not_asymptotic_qualification`, `nonvacuity_global_stability`.
* **Discrepancy (`\label{3.21}`, lines 1017–1041)**: `\label{3.21}` asserts `≥ τ` at `τ' = τ`;
  `counterexample_claim_3_21_at_tau` refutes `τ' = τ`, while `∀ τ' < τ` repairs `\label{th3.4}`.
* **Standing domain convention (`\label{th3.3}` (i))**: `globalStability_sublevel_of_boundary_slope`
  states `(sublevelZero f).Nonempty` explicitly; `counterexample_thm_3_3_i_empty_sublevel` refutes
  `(3-9) → (i)` when `S_f = ∅`.
* **Notation (`\label{th3.4}` (ii)–(iii), lines 1005–1006)**: `\Gamma(X)` denotes `\Gamma_0(X)`.
-/
public section
noncomputable section
namespace Papers.arxiv_2410_03687
open Filter Set Topology Metric VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace
/-! ### Private `EReal`, Ekeland, and primal error-modulus helpers -/

private lemma frontier_eq_empty_of_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X]
    (S : Set X) : frontier S = ∅ :=
  Subsingleton.set_cases (p := fun T : Set X ↦ frontier T = ∅) frontier_empty frontier_univ S
private lemma le_neg_of_le_zero_of_ofReal_le_abs {d : EReal} {τ : ℝ} (hd0 : d ≤ 0)
    (habs : ENNReal.ofReal τ ≤ d.abs) : d ≤ -(τ : EReal) := by
  cases d with
  | bot => exact bot_le | top => exact absurd hd0 (by simp) | coe r =>
    have hr0 : r ≤ 0 := by simpa using hd0
    rw [EReal.abs_def, abs_of_nonpos hr0, ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr hr0)] at habs
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
private lemma ge_coe_of_pos_of_ofReal_le_abs {d : EReal} {τ : ℝ} (hd0 : 0 < d)
    (habs : ENNReal.ofReal τ ≤ d.abs) : (τ : EReal) ≤ d := by
  cases d with
  | bot => exact absurd hd0 (by simp) | top => exact le_top | coe r =>
    have hr0 : 0 < r := by simpa using hd0
    rw [EReal.abs_def, abs_of_pos hr0, ENNReal.ofReal_le_ofReal_iff hr0.le] at habs
    exact EReal.coe_le_coe_iff.mpr habs
private lemma eq_coe_and_abs_lt_of_abs_lt_ofReal {d : EReal} {η : ℝ} (hη : 0 < η)
    (habs : d.abs < ENNReal.ofReal η) : ∃ r : ℝ, d = (r : EReal) ∧ |r| < η := by
  cases d with
  | bot | top => simp at habs
  | coe r => rw [EReal.abs_def, ENNReal.ofReal_lt_ofReal_iff hη] at habs; exact ⟨r, rfl, habs⟩
private lemma toENNReal_neg_le_ofReal_of_neg_le {d : EReal} {c : ℝ} (h : -(c : EReal) ≤ d) :
    (-d).toENNReal ≤ ENNReal.ofReal c := by
  have hle := EReal.toENNReal_le_toENNReal (by simpa using EReal.neg_le_neg_iff.mpr h)
  rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top c), EReal.toReal_coe] at hle
private lemma toENNReal_neg_minSphereDirDeriv_eq_top {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {g : X → EReal} (hne : (sublevelZero g).Nonempty) {x : X}
    (hgx_top : g x = ⊤) : (-minSphereDirDeriv g x).toENNReal = ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hu₀_ne : u₀ ≠ x := fun heq ↦ absurd (hgx_top ▸ heq ▸ mem_sublevelZero_iff.mp hu₀) (by simp)
  have hsec := minSphereDirDeriv_le_secant_norm g x hu₀_ne; rw [hgx_top, EReal.sub_top,
    EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hu₀_ne)))
    (EReal.coe_ne_top _), le_bot_iff] at hsec; rw [hsec, EReal.neg_bot]; rfl
private lemma ofReal_le_toENNReal_neg_minSphereDirDeriv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {g : X → EReal} (hne : (sublevelZero g).Nonempty) {x : X} {c : ℝ}
    (h : g x ≠ ⊤ → minSphereDirDeriv g x ≤ -(c : EReal)) :
    ENNReal.ofReal c ≤ (-minSphereDirDeriv g x).toENNReal := by
  by_cases hgx_top : g x = ⊤; · exact toENNReal_neg_minSphereDirDeriv_eq_top hne hgx_top ▸ le_top
  have hle := EReal.toENNReal_le_toENNReal (by simpa using EReal.neg_le_neg_iff.mpr (h hgx_top))
  rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top c), EReal.toReal_coe] at hle
private lemma lowerSemicontinuous_add_coe_continuous {X : Type*} [TopologicalSpace X]
    {f : X → EReal} (hf : LowerSemicontinuous f) (hbot : ∀ x, f x ≠ ⊥) {φ : X → ℝ}
    (hφ : Continuous φ) : LowerSemicontinuous (fun x ↦ f x + (φ x : EReal)) := fun x₀ b hb ↦ by
  obtain ⟨m, hbm, hm_lt⟩ := EReal.exists_between_coe_real hb; dsimp only at hm_lt
  have hsub_lt : ((m - φ x₀ : ℝ) : EReal) < f x₀ := by
    rcases eq_or_ne (f x₀) ⊤ with htop | hntop
    · exact htop ▸ EReal.coe_lt_top _
    · rw [← EReal.coe_toReal hntop (hbot x₀), ← EReal.coe_add, EReal.coe_lt_coe_iff] at hm_lt
      rw [← EReal.coe_toReal hntop (hbot x₀), EReal.coe_lt_coe_iff]; linarith
  obtain ⟨s, hs_gt, hs_lt⟩ := EReal.exists_between_coe_real hsub_lt; set δ := (s - (m - φ x₀)) / 2
  have hs_real : m - φ x₀ < s := EReal.coe_lt_coe_iff.mp hs_gt
  filter_upwards [hf x₀ (s : EReal) hs_lt, hφ.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self
    (φ x₀) (half_pos (sub_pos.mpr hs_real))))] with x hfx hφx
  exact (hbm.trans (EReal.coe_lt_coe_iff.mpr (by dsimp [δ]; linarith))).trans_le
    (EReal.coe_add s (φ x₀ - δ) ▸ add_le_add hfx.le (EReal.coe_le_coe_iff.mpr hφx.le))
private lemma exists_ekeland_ennreal {X : Type*} [MetricSpace X] [CompleteSpace X]
    {ψ : X → ℝ≥0∞} (hψ : LowerSemicontinuous ψ) {x₀ : X} (hx₀ : ψ x₀ ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : X, ψ y ≠ ⊤ ∧ (ψ y).toReal + ε * dist y x₀ ≤ (ψ x₀).toReal ∧
      ∀ z : X, z ≠ y → ψ z ≠ ⊤ → (ψ y).toReal < (ψ z).toReal + ε * dist z y := by
  set M : ℝ := (ψ x₀).toReal + 1; have hM : 0 < M := by positivity
  let φ : X → ℝ := fun z ↦ (min (ψ z) (ENNReal.ofReal M)).toReal
  have hm_top : ∀ z, min (ψ z) (ENNReal.ofReal M) ≠ ⊤ := fun _ ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  have hφ_lsc : LowerSemicontinuous φ := fun z₀ b hb ↦ by
    rcases lt_or_ge b 0 with hb0 | hb0
    · exact Eventually.of_forall fun _ ↦ hb0.trans_le ENNReal.toReal_nonneg
    · obtain ⟨hb_ψ, hb_M⟩ := lt_min_iff.mp (ENNReal.ofReal_toReal (hm_top z₀) ▸
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hb0 hb)).mpr hb)
      filter_upwards [hψ z₀ _ hb_ψ] with z hz; by_contra hge; push Not at hge
      exact not_le_of_gt (lt_min hz hb_M)
        (ENNReal.ofReal_toReal (hm_top z) ▸ ENNReal.ofReal_le_ofReal hge)
  have hx₀_le : ψ x₀ ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_toReal hx₀ ▸ ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
  obtain ⟨y, hy_le, hy_min⟩ := hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist ⟨0, fun _ ⟨_, hz⟩ ↦
    hz ▸ ENNReal.toReal_nonneg⟩ hε x₀; rw [show φ x₀ = (ψ x₀).toReal by
    simp [φ, min_eq_left hx₀_le]] at hy_le
  have hφy_lt : φ y < M := by
    dsimp [M]; linarith [mul_nonneg hε.le (dist_nonneg (x := y) (y := x₀))]
  have hψy_lt : ψ y < ENNReal.ofReal M := by by_contra hge; push Not at hge; exact hφy_lt.ne (by
    simp [φ, min_eq_right hge, ENNReal.toReal_ofReal hM.le])
  rw [show φ y = (ψ y).toReal by simp [φ, min_eq_left hψy_lt.le]] at hy_le hy_min
  exact ⟨y, ne_top_of_lt hψy_lt, hy_le, fun z hzy hz_top ↦ by
    linarith [hy_min z hzy, ENNReal.toReal_mono hz_top (min_le_left (ψ z) (ENNReal.ofReal M))]⟩
private lemma infEDist_sublevelZero_pos_ne_top {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → EReal} (hf : InGamma0 f) (hne : (sublevelZero f).Nonempty)
    {x : X} (hx : 0 < f x) : 0 < Metric.infDist x (sublevelZero f) ∧
      Metric.infEDist x (sublevelZero f) = ENNReal.ofReal (Metric.infDist x (sublevelZero f)) ∧
      Metric.infEDist x (sublevelZero f) ≠ 0 ∧ Metric.infEDist x (sublevelZero f) ≠ ⊤ := by
  have hd_top : Metric.infEDist x (sublevelZero f) ≠ ⊤ := Metric.infEDist_ne_top hne
  have hed := (ENNReal.ofReal_toReal hd_top).symm; have hd_pos := ((isClosed_sublevelZero
    hf.lowerSemicontinuous).notMem_iff_infDist_pos hne).mp (notMem_sublevelZero_iff.mpr hx)
  exact ⟨hd_pos, hed, hed ▸ (ENNReal.ofReal_pos.mpr hd_pos).ne', hd_top⟩
private lemma exists_ekeland_outside_sublevelZero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f : X → EReal} (hf : InGamma0 f)
    (hne : (sublevelZero f).Nonempty) {x₀ : X} (hx₀ : 0 < f x₀) {τ₀ : ℝ} (hτ₀ : 0 < τ₀)
    (hlt : posPart f x₀ / Metric.infEDist x₀ (sublevelZero f) < ENNReal.ofReal τ₀) :
    ∃ y : X, 0 < f y ∧ f y ≠ ⊤ ∧ -(τ₀ : EReal) ≤ minSphereDirDeriv f y := by
  obtain ⟨hd_pos, hed, hd_ne, hd_top⟩ := infEDist_sublevelZero_pos_ne_top hf hne hx₀
  have hmul_lt : posPart f x₀ < ENNReal.ofReal (τ₀ * Metric.infDist x₀ (sublevelZero f)) :=
    ENNReal.ofReal_mul hτ₀.le ▸ hed ▸ (ENNReal.div_lt_iff (.inl hd_ne) (.inl hd_top)).mp hlt
  have hpx₀_top := ne_top_of_lt hmul_lt; have hpx₀_real : (posPart f x₀).toReal < τ₀ *
    Metric.infDist x₀ (sublevelZero f) := by rwa [← ENNReal.ofReal_lt_ofReal_iff
    (mul_pos hτ₀ hd_pos), ENNReal.ofReal_toReal hpx₀_top]
  obtain ⟨y, hpy_top, hy_le, hy_min⟩ := exists_ekeland_ennreal (lowerSemicontinuous_posPart
    hf.lowerSemicontinuous) hpx₀_top hτ₀; have hdist_lt : dist y x₀ < Metric.infDist x₀
    (sublevelZero f) := by nlinarith [ENNReal.toReal_nonneg (a := posPart f y)]
  have hfy_pos : 0 < f y := notMem_sublevelZero_iff.mp fun hy_mem ↦
    not_lt_of_ge (dist_comm x₀ y ▸ Metric.infDist_le_dist_of_mem hy_mem) hdist_lt
  have hfy_top : f y ≠ ⊤ := by rwa [posPart_apply, ne_eq, EReal.toENNReal_eq_top_iff] at hpy_top
  have hpy_eq : (posPart f y).toReal = (f y).toReal := by
    rw [posPart_eq_ofReal_toReal hfy_top, ENNReal.toReal_ofReal (EReal.toReal_nonneg hfy_pos.le)]
  refine ⟨y, hfy_pos, hfy_top, ?_⟩; rw [minSphereDirDeriv_def]; refine le_iInf fun ⟨h, hh⟩ ↦ ?_
  have hh_norm : ‖h‖ = 1 := by simpa using hh
  have hopen : IsOpen {z : X | 0 < f z} := by convert (isClosed_sublevelZero
    hf.lowerSemicontinuous).isOpen_compl using 1; ext z; exact notMem_sublevelZero_iff.symm
  have hev_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < f (y + t • h) := eventually_nhdsWithin_of_eventually_nhds
    ((hopen.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
      (by simpa using hfy_pos))
  refine ge_of_tendsto (tendsto_secant_erealDirDeriv hf.ne_bot hf.convex_epigraph hfy_top h) ?_
  rw [eventually_nhdsWithin_iff] at hev_pos ⊢; filter_upwards [hev_pos] with t ht_pos ht_gt0
  by_cases hft_top : f (y + t • h) = ⊤
  · rw [hft_top, ← EReal.coe_toReal hfy_top (hf.ne_bot y), EReal.top_sub_coe,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht_gt0) (EReal.coe_ne_top t)]; exact le_top
  · have hpt_top : posPart f (y + t • h) ≠ ⊤ := by
      rwa [posPart_apply, ne_eq, EReal.toENNReal_eq_top_iff]
    have hdist_t : dist (y + t • h) y = t := by rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      hh_norm, mul_one, Real.norm_of_nonneg ht_gt0.le]
    have hmin_t := hy_min (y + t • h) (fun heq ↦ ht_gt0.ne' (by simpa [heq] using hdist_t.symm))
      hpt_top; rw [hpy_eq, posPart_eq_ofReal_toReal hft_top, ENNReal.toReal_ofReal
      (EReal.toReal_nonneg (ht_pos ht_gt0).le), hdist_t] at hmin_t; rw [← EReal.coe_toReal hft_top
      (hf.ne_bot _), ← EReal.coe_toReal hfy_top (hf.ne_bot y), ← EReal.coe_sub, ← EReal.coe_div, ←
      EReal.coe_neg, EReal.coe_le_coe_iff, le_div_iff₀ ht_gt0]; linarith
private lemma globalErrorModulus_eq_biInf_minSphereDirDeriv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f : X → EReal} (hf : InGamma0 f)
    (hne : (sublevelZero f).Nonempty) :
    globalErrorModulus f = ⨅ (x : X) (_ : 0 < f x), (-minSphereDirDeriv f x).toENNReal := by
  refine le_antisymm ?_ ?_
  · rw [globalErrorModulus_eq_biInf]; refine iInf₂_mono fun x hx_pos ↦ ?_
    by_cases htop : (-minSphereDirDeriv f x).toENNReal = ⊤; · exact htop ▸ le_top
    obtain ⟨_, _, hd_ne, hd_top⟩ := infEDist_sublevelZero_pos_ne_top hf hne hx_pos
    rw [ENNReal.div_le_iff hd_ne hd_top]; have hfx_top : f x ≠ ⊤ := fun hft ↦ htop
      (toENNReal_neg_minSphereDirDeriv_eq_top hne hft); set rx : ℝ := (f x).toReal
    have hfx_eq := (EReal.coe_toReal hfx_top (hf.ne_bot x)).symm
    have : Nonempty (sublevelZero f) := hne.to_subtype
    rw [Metric.infEDist, show (-minSphereDirDeriv f x).toENNReal * (⨅ u ∈ sublevelZero f, edist x
        u) = ⨅ u ∈ sublevelZero f, (-minSphereDirDeriv f x).toENNReal * edist x u by
      simp_rw [iInf_subtype']; exact ENNReal.mul_iInf fun h ↦ absurd h htop]
    refine le_iInf₂ fun u hu ↦ ?_; have hfu0 := mem_sublevelZero_iff.mp hu
    have hu_ne : u ≠ x := fun heq ↦ not_le_of_gt hx_pos (heq ▸ hfu0)
    have hnu_pos : 0 < ‖u - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
    have hfu_top := ne_top_of_le_ne_top (EReal.coe_ne_top 0) hfu0
    have hslope_u := ofReal_le_toENNReal_neg_minSphereDirDeriv hne (c := rx / ‖u - x‖) fun _ ↦
      (minSphereDirDeriv_le_secant_norm f x hu_ne).trans <| by
        rw [← EReal.coe_toReal hfu_top (hf.ne_bot u)] at hfu0 ⊢; rw [hfx_eq, ← EReal.coe_sub,
          ← EReal.coe_div, ← EReal.coe_neg, EReal.coe_le_coe_iff, ← neg_div,
          div_le_div_iff_of_pos_right hnu_pos]; linarith [show (f u).toReal ≤ 0 by simpa using hfu0]
    rw [posPart_eq_ofReal_toReal hfx_top, edist_dist, dist_comm, dist_eq_norm, show (f x).toReal =
      (rx / ‖u - x‖) * ‖u - x‖ from (div_mul_cancel₀ _ hnu_pos.ne').symm, ENNReal.ofReal_mul
      (div_nonneg (EReal.toReal_nonneg hx_pos.le) hnu_pos.le)]
    exact mul_le_mul_of_nonneg_right hslope_u zero_le
  · by_contra hlt; push Not at hlt; obtain ⟨c_enn, hlt_c, hc_lt⟩ := exists_between hlt
    have hc_top := ne_top_of_lt hc_lt; have hc_eq := ENNReal.ofReal_toReal hc_top
    have hτ₀_pos := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hlt_c).ne' hc_top
    rw [← hc_eq, globalErrorModulus_def] at hlt_c
    obtain ⟨⟨x₀, hx₀_pos⟩, hx₀_lt⟩ := iInf_lt_iff.mp hlt_c; obtain ⟨y, hfy_pos, _, hy_slope⟩ :=
      exists_ekeland_outside_sublevelZero hf hne hx₀_pos hτ₀_pos hx₀_lt
    exact not_le_of_gt hc_lt (hc_eq ▸ (iInf₂_le y hfy_pos).trans
      (toENNReal_neg_le_ofReal_of_neg_le hy_slope))
private lemma exists_linearPerturb_unit_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → EReal) (xBar : X) {v : X} (hv : v ≠ 0) {η ε₀ : ℝ} (hη : 0 < η) (hε₀ : 0 < ε₀)
    (hηε : η ≤ ε₀) : ∃ (uStar hStar : StrongDual ℝ X), ‖uStar‖ ≤ 1 ∧ ‖hStar‖ = 1 ∧
    hStar v = ‖v‖ ∧ linearPerturb f xBar ε₀ uStar = linearPerturb f xBar η hStar ∧
    ∀ h : X, ‖h‖ = 1 → -η ≤ η * hStar h := by
  obtain ⟨hStar, hhStar_norm, hhStar_eval⟩ := exists_dual_vector (𝕜 := ℝ) v (norm_ne_zero_iff.mpr
    hv); set uStar : StrongDual ℝ X := (η / ε₀) • hStar
  have huStar_norm : ‖uStar‖ ≤ 1 := by rw [norm_smul, hhStar_norm, mul_one,
    Real.norm_of_nonneg (div_nonneg hη.le hε₀.le)]; exact (div_le_one hε₀).mpr hηε
  refine ⟨uStar, hStar, huStar_norm, hhStar_norm, by simpa using hhStar_eval, ?_, fun h hh ↦ ?_⟩
  · ext x; simp only [linearPerturb_apply, uStar, smul_apply, smul_eq_mul]; rw [← mul_assoc,
      mul_div_cancel₀ η hε₀.ne']
  · have hop : |hStar h| ≤ ‖hStar‖ * ‖h‖ := by simpa [Real.norm_eq_abs] using hStar.le_opNorm h
    rw [hhStar_norm, hh, mul_one] at hop; nlinarith [neg_abs_le (hStar h)]
private lemma minSphereDirDeriv_linearPerturb_ge {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → EReal} (hbot : ∀ x, f x ≠ ⊥) (xBar z : X) (hz_top : f z ≠ ⊤)
    {η : ℝ} (hStar : StrongDual ℝ X) (hhStar : ∀ h : X, ‖h‖ = 1 → -η ≤ η * hStar h)
    {c α : ℝ} (hc : c ≤ α - η) (hdir : ∀ h : X, ‖h‖ = 1 → (α : EReal) ≤ erealDirDeriv f z h) :
    (c : EReal) ≤ minSphereDirDeriv (linearPerturb f xBar η hStar) z := by
  rw [minSphereDirDeriv_def]; refine le_iInf fun ⟨h, hh⟩ ↦ ?_; have hh_norm : ‖h‖ = 1 := by
    simpa using hh
  rw [erealDirDeriv_linearPerturb hbot xBar η hStar hz_top h]; refine (?_ : (c : EReal) ≤ (α :
    EReal) + ((η * hStar h : ℝ) : EReal)).trans (add_le_add_left (hdir h hh_norm) _)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith [hhStar h hh_norm]
/-! ### Boundary slope criterion for sublevel-preserving perturbations -/
section BoundarySlopeStability
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
/-- If `f ∈ Γ₀(X)` has nonempty zero lower level set `S_f`, vanishes on `bdry(S_f)`, and satisfies
`inf_{‖h‖ = 1} d^+ f(x̄, h) ≤ -τ` (`τ > 0`) at every boundary point `x̄ ∈ bdry(S_f)`, then the
global error bound `τ * d(x, S_f) ≤ [f(x)]_+` holds for all `x ∈ X`. -/
theorem posPart_ge_mul_infEDist_of_boundary_slope_le_neg {f : X → EReal} (hf : InGamma0 f) (hne :
    (sublevelZero f).Nonempty) (hbdry : ∀ x ∈ frontier (sublevelZero f), f x = 0) {τ : ℝ} (hτ : 0 <
    τ) (hslope : ∀ xBar ∈ frontier (sublevelZero f), minSphereDirDeriv f xBar ≤ -(τ : EReal)) (x :
    X) : ENNReal.ofReal τ * Metric.infEDist x (sublevelZero f) ≤ posPart f x := by
  by_cases hx_mem : x ∈ sublevelZero f
  · rw [Metric.infEDist_zero_of_mem hx_mem, mul_zero]; exact bot_le
  have hx_pos : 0 < f x := notMem_sublevelZero_iff.mp hx_mem; by_cases hx_top : f x = ⊤
  · rw [posPart_apply, hx_top]; exact le_top
  set r : ℝ := (f x).toReal; have hfx_eq := (EReal.coe_toReal hx_top (hf.ne_bot x)).symm
  have hr_pos : 0 < r := EReal.coe_pos.mp (hfx_eq ▸ hx_pos); have hS_closed :=
    isClosed_sublevelZero hf.lowerSemicontinuous; obtain ⟨hd_pos, hed, _, _⟩ :=
    infEDist_sublevelZero_pos_ne_top hf hne hx_pos; set d : ℝ := Metric.infDist x (sublevelZero f)
  rw [hed, ← ENNReal.ofReal_mul hτ.le, posPart_eq_ofReal_toReal hx_top]; refine
    ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun η hη ↦ ?_); have hden : 0 < 4 * (τ * d +
    r) := by positivity
  set ε : ℝ := min (1 / 2) (η / (4 * (τ * d + r))); have hε_pos : 0 < ε := lt_min (by norm_num)
    (div_pos hη hden); have hε_le : ε ≤ 1 / 2 := min_le_left _ _; have hε_eta : 4 * (τ * d + r) * ε
    ≤ η := (mul_le_mul_of_nonneg_left (min_le_right _ _) hden.le).trans_eq (mul_div_cancel₀ η
    hden.ne'); set τ₁ : ℝ := (1 - ε) * τ; have hτ₁_pos : 0 < τ₁ := mul_pos (by linarith) hτ; have
    : CompleteSpace (sublevelZero f) := completeSpace_coe_iff_isComplete.mpr hS_closed.isComplete
  obtain ⟨u₀, hu₀⟩ := hne; obtain ⟨⟨z, hz_mem⟩, _, hz_min⟩ := ((continuous_const.sub
    continuous_subtype_val).norm : Continuous (fun u : sublevelZero f ↦
    ‖x - u.1‖)).lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist ⟨0, fun _ ⟨_, hu⟩ ↦
    hu ▸ norm_nonneg _⟩ hε_pos ⟨u₀, hu₀⟩
  have hz_ek : ∀ p ∈ sublevelZero f, ‖x - z‖ ≤ ‖x - p‖ + ε * ‖p - z‖ := fun p hp ↦ by
    by_cases hpz : p = z; · subst hpz; simp
    have hlt := hz_min ⟨p, hp⟩ fun h ↦ hpz (congrArg Subtype.val h)
    rw [(Subtype.dist_eq ⟨p, hp⟩ ⟨z, hz_mem⟩).trans (dist_eq_norm p z)] at hlt; exact hlt.le
  have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hx_mem (h ▸ hz_mem))
  have hz_front : z ∈ frontier (sublevelZero f) := by
    rw [hS_closed.frontier_eq]; refine ⟨hz_mem, fun hz_int ↦ ?_⟩
    obtain ⟨ρ, hρ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
    set s : ℝ := min (ρ / 2) (‖x - z‖ / 2); have hs_pos : 0 < s := lt_min (half_pos hρ_pos)
      (half_pos hxz_pos); have hs_lt_xz : s < ‖x - z‖ := lt_of_le_of_lt (min_le_right _ _)
      (half_lt_self hxz_pos); set p : X := z + (s / ‖x - z‖) • (x - z)
    have hpz_norm : ‖p - z‖ = s := by rw [show p - z = (s / ‖x - z‖) • (x - z) by simp [p],
      norm_smul, Real.norm_of_nonneg (div_pos hs_pos hxz_pos).le, div_mul_cancel₀ s hxz_pos.ne']
    have hxp_norm : ‖x - p‖ = ‖x - z‖ - s := by rw [show x - p = (1 - s / ‖x - z‖) • (x - z) by
      dsimp [p]; module, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hxz_pos).mpr
      hs_lt_xz.le)), sub_mul, one_mul, div_mul_cancel₀ s hxz_pos.ne']
    have hp_ball : p ∈ ball z ρ := mem_ball.mpr <| by
      rw [dist_eq_norm, hpz_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
    have hek := hz_ek p (hball hp_ball); rw [hxp_norm, hpz_norm] at hek; nlinarith
  have hfz : f z = 0 := hbdry z hz_front; have hfz_top : f z ≠ ⊤ := hfz ▸ EReal.coe_ne_top 0
  have hsl_lt : minSphereDirDeriv f z < -(τ₁ : EReal) := (hslope z hz_front).trans_lt (by
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; dsimp [τ₁]; nlinarith)
  rw [minSphereDirDeriv_def] at hsl_lt; obtain ⟨⟨h₀, hh₀⟩, hh₀_lt⟩ := iInf_lt_iff.mp hsl_lt
  have hh₀_norm : ‖h₀‖ = 1 := by simpa using hh₀
  rw [erealDirDeriv_def] at hh₀_lt; obtain ⟨⟨t₀, ht₀⟩, ht₀_lt⟩ := iInf_lt_iff.mp hh₀_lt; dsimp only
    at ht₀_lt; rw [hfz, sub_zero] at ht₀_lt; have hpos_et : 0 < (1 + ε) * τ₁ := by positivity
  set t : ℝ := min t₀ ((η / 2) / ((1 + ε) * τ₁)); have ht_pos : 0 < t := lt_min ht₀ (div_pos
    (half_pos hη) hpos_et); have hmono := secant_ereal_mono hf.ne_bot hf.convex_epigraph hfz_top h₀
    ht_pos (min_le_left _ _); simp only [hfz, sub_zero] at hmono; have hlt_mul := (EReal.div_lt_iff
    (EReal.coe_pos.mpr ht_pos) (EReal.coe_ne_top t)).mp (hmono.trans_lt ht₀_lt); rw [←
    EReal.coe_neg, ← EReal.coe_mul] at hlt_mul; have hfw_le : f (z + t • h₀) ≤ ((-(τ₁ * t) : ℝ) :
    EReal) := hlt_mul.le.trans_eq (by congr 1; ring); set w : X := z + t • h₀; set θ : ℝ := (τ₁ *
    t) / (r + τ₁ * t); have hden_pos : 0 < r + τ₁ * t := by positivity
  have hθ_pos : 0 < θ := div_pos (mul_pos hτ₁_pos ht_pos) hden_pos; have h1mθ_eq : 1 - θ = r / (r +
    τ₁ * t) := by dsimp [θ]; rw [one_sub_div hden_pos.ne', add_sub_cancel_right]
  have h1mθ_pos : 0 < 1 - θ := by rw [h1mθ_eq]; positivity
  set p : X := (1 - θ) • w + θ • x; have hp_mem : p ∈ sublevelZero f := by
    rw [mem_sublevelZero_iff]; refine (apply_combo_le_of_convex_epigraph hf.ne_bot
      hf.convex_epigraph h1mθ_pos.le hθ_pos.le (sub_add_cancel 1 θ) (x := w) (y :=
      x)).trans ((add_le_add_left (mul_le_mul_of_nonneg_left hfw_le (EReal.coe_nonneg.mpr
      h1mθ_pos.le)) _).trans ?_); rw [hfx_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ←
      EReal.coe_zero, EReal.coe_le_coe_iff, h1mθ_eq]; dsimp [θ]; linarith [show (r / (r + τ₁ * t))
      * -(τ₁ * t) + (τ₁ * t / (r + τ₁ * t)) * r = 0 by field_simp [hden_pos.ne']; ring]
  have hxp_le : ‖x - p‖ ≤ (1 - θ) * (‖x - z‖ + t) := by
    rw [show x - p = (1 - θ) • ((x - z) - t • h₀) by dsimp [p, w]; module, norm_smul,
      Real.norm_of_nonneg h1mθ_pos.le]; exact mul_le_mul_of_nonneg_left ((norm_sub_le (x - z) (t •
      h₀)).trans_eq (by rw [norm_smul, hh₀_norm, mul_one, Real.norm_of_nonneg ht_pos.le]))
      h1mθ_pos.le
  have hpz_le : ‖p - z‖ ≤ t + θ * ‖x - z‖ := by
    rw [show p - z = (1 - θ) • (t • h₀) + θ • (x - z) by dsimp [p, w]; module]; refine
      (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, norm_smul, hh₀_norm, mul_one,
      Real.norm_of_nonneg h1mθ_pos.le, Real.norm_of_nonneg ht_pos.le,
      Real.norm_of_nonneg hθ_pos.le]; nlinarith
  have hek := hz_ek p hp_mem; have hmul := mul_le_mul_of_nonneg_right (by nlinarith : (1 - ε) * θ *
    ‖x - z‖ ≤ (1 + ε) * t) hden_pos.le; rw [show (1 - ε) * θ * ‖x - z‖ * (r + τ₁ * t) = ((1 - ε) *
    τ₁ * ‖x - z‖) * t by dsimp [θ]; field_simp [hden_pos.ne']] at hmul; have hd_le_xz : d ≤ ‖x -
    z‖ := by simpa [d, dist_eq_norm] using Metric.infDist_le_dist_of_mem hz_mem
  have ht_eta : (1 + ε) * τ₁ * t ≤ η / 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
    hpos_et.le).trans_eq (mul_div_cancel₀ (η / 2) hpos_et.ne'); have hd_bd : (1 - ε) * τ₁ * d ≤ (1
    + ε) * r + η / 2 := by nlinarith [mul_le_mul_of_nonneg_left hd_le_xz (mul_pos (by linarith : 0 <
    1 - ε) hτ₁_pos).le]
  linarith [show (1 - ε) * τ₁ * d = τ * d - 2 * ε * (τ * d) + ε ^ 2 * (τ * d) by dsimp [τ₁]; ring,
    show 4 * (τ * d + r) * ε = 4 * ε * (τ * d) + 4 * ε * r by ring, mul_nonneg (sq_nonneg ε)
    (mul_pos hτ hd_pos).le, mul_pos hε_pos (mul_pos hτ hd_pos), mul_pos hε_pos hr_pos]

/-- Global error bound property (`\label{3-12}`, `Perturbation_Version1-1.tex` line 808) from
uniform negative boundary directional-derivative slope. -/
theorem hasGlobalErrorBound_of_boundary_slope_le_neg {f : X → EReal} (hf : InGamma0 f)
    (hne : (sublevelZero f).Nonempty) (hbdry : ∀ x ∈ frontier (sublevelZero f), f x = 0)
    {τ : ℝ} (hτ : 0 < τ)
    (hslope : ∀ xBar ∈ frontier (sublevelZero f), minSphereDirDeriv f xBar ≤ -(τ : EReal)) :
    HasGlobalErrorBound f :=
  HasGlobalErrorBound.of_le hτ
    (posPart_ge_mul_infEDist_of_boundary_slope_le_neg hf hne hbdry hτ hslope)
/-- Under the hypotheses of `posPart_ge_mul_infEDist_of_boundary_slope_le_neg`, every exterior
point `x` with `f x > 0` satisfies `inf_{‖h‖ = 1} d^+ f(x, h) ≤ -τ`. -/
theorem minSphereDirDeriv_le_neg_of_boundary_slope_le_neg {f : X → EReal} (hf : InGamma0 f) (hne :
    (sublevelZero f).Nonempty) (hbdry : ∀ x ∈ frontier (sublevelZero f), f x = 0) {τ : ℝ} (hτ : 0 <
    τ) (hslope : ∀ xBar ∈ frontier (sublevelZero f), minSphereDirDeriv f xBar ≤ -(τ : EReal)) {x :
    X} (hx : 0 < f x) : minSphereDirDeriv f x ≤ -(τ : EReal) := by
  have hmod : ENNReal.ofReal τ ≤ globalErrorModulus f := by
    rw [globalErrorModulus_eq_biInf]; refine le_iInf₂ fun z hz ↦ ?_; obtain ⟨_, _, hd_ne, hd_top⟩ :=
      infEDist_sublevelZero_pos_ne_top hf hne hz; rw [ENNReal.le_div_iff_mul_le (.inl hd_ne) (.inl
      hd_top)]; exact posPart_ge_mul_infEDist_of_boundary_slope_le_neg hf hne hbdry hτ hslope z
  rw [globalErrorModulus_eq_biInf_minSphereDirDeriv hf hne] at hmod
  have hx_le := hmod.trans (iInf₂_le x hx); by_contra hgt; push Not at hgt
  have hneg_lt : -minSphereDirDeriv f x < (τ : EReal) := by
    simpa using EReal.neg_lt_neg_iff.mpr hgt
  cases hd : -minSphereDirDeriv f x with
  | top => rw [hd] at hneg_lt; exact absurd hneg_lt (by simp)
  | bot => simp only [hd, EReal.toENNReal_bot, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at hx_le; exact not_lt_of_ge hx_le hτ
  | coe s =>
    rw [hd, EReal.coe_lt_coe_iff] at hneg_lt
    rw [hd, EReal.toENNReal_of_ne_top (EReal.coe_ne_top s), EReal.toReal_coe] at hx_le
    exact not_lt_of_ge hx_le ((ENNReal.ofReal_lt_ofReal_iff hτ).mpr hneg_lt)
private lemma globalErrorModulus_ge_of_pos_minSphereDirDeriv_at {f : X → EReal}
    {xBar : X} (hxBar : f xBar = 0) {τ : ℝ} (hpos : (τ : EReal) ≤ minSphereDirDeriv f xBar)
    {ε : ℝ} {g : X → EReal} (hg : InGamma0 g) (hxBar_g : xBar ∈ sublevelZero g)
    (hlip : HasDiffLipschitzLT f g ε) : ENNReal.ofReal (τ - ε) ≤ globalErrorModulus g := by
  have hne_g : (sublevelZero g).Nonempty := ⟨xBar, hxBar_g⟩; rw
    [globalErrorModulus_eq_biInf_minSphereDirDeriv hg hne_g]; refine le_iInf₂ fun x hxg_pos ↦
    ofReal_le_toENNReal_neg_minSphereDirDeriv hne_g fun hgx_top ↦ ?_; have hx_ne : x ≠ xBar := fun
    heq ↦ not_le_of_gt hxg_pos (mem_sublevelZero_iff.mp (heq ▸ hxBar_g)); have hnx_pos : 0 < ‖x -
    xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne); have hfx_ge : ((τ * ‖x - xBar‖ : ℝ) : EReal)
    ≤ f x := by have hsec := hpos.trans (minSphereDirDeriv_le_secant_norm f xBar hx_ne); rwa [hxBar,
      sub_zero, EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hnx_pos) (EReal.coe_ne_top _), ←
      EReal.coe_mul] at hsec
  rcases hasDiffLipschitzLT_iff.mp hlip with ⟨Δ, _, _, _, hfg⟩; have hfx_top : f x ≠ ⊤ := hfg x ▸
    EReal.add_ne_top hgx_top (EReal.coe_ne_top _); have hfx_bot : f x ≠ ⊥ := hfg x ▸
    EReal.add_ne_bot_iff.mpr ⟨hg.ne_bot x, EReal.coe_ne_bot _⟩
  have hms_f : minSphereDirDeriv f x ≤ -(τ : EReal) := by
    have hsec := minSphereDirDeriv_le_secant_norm f x hx_ne.symm; rw [hxBar, zero_sub, norm_sub_rev]
      at hsec; refine hsec.trans ?_; rw [← EReal.coe_toReal hfx_top hfx_bot] at hfx_ge ⊢; rw [←
      EReal.coe_neg, ← EReal.coe_div, ← EReal.coe_neg, EReal.coe_le_coe_iff, div_le_iff₀ hnx_pos]
    linarith [EReal.coe_le_coe_iff.mp hfx_ge]
  refine (minSphereDirDeriv_le_add_of_hasDiffLipschitzLT hg.ne_bot hlip hgx_top).1.trans
    ((add_le_add_left hms_f (ε : EReal)).trans ?_); rw [← EReal.coe_neg, ← EReal.coe_add, ←
    EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
/-- Sufficiency of uniform boundary slope for global error-bound stability under sublevel-preserving
Lipschitz-difference perturbations (`\label{th3.3}`, `(3-9) → (i)`). -/
theorem globalStability_sublevel_of_boundary_slope {f : X → EReal} (hf : InGamma0 f) (hne :
    (sublevelZero f).Nonempty) (hbdry : ∀ x ∈ frontier (sublevelZero f), f x = 0) (hslope : ∃ τ :
    ℝ, 0 < τ ∧ ENNReal.ofReal τ ≤ ⨅ xBar ∈ frontier (sublevelZero f), (minSphereDirDeriv f
    xBar).abs) : ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : X → EReal, InGamma0 g → sublevelZero f ⊆
    sublevelZero g → HasDiffLipschitzLT f g ε → ENNReal.ofReal c ≤ globalErrorModulus g := by
  obtain ⟨τ, hτ, hsl⟩ := hslope; refine ⟨τ / 2, τ / 2, half_pos hτ, half_pos hτ, fun g hg hsub hlip
    ↦ ?_⟩; by_cases hex_pos : ∃ xBar ∈ frontier (sublevelZero f), 0 < minSphereDirDeriv f xBar
  · obtain ⟨xBar, hxBar_fr, hxBar_pos⟩ := hex_pos; have hxBar_f0 := hbdry xBar hxBar_fr; rw [show
      τ / 2 = τ - τ / 2 by ring]; exact globalErrorModulus_ge_of_pos_minSphereDirDeriv_at hxBar_f0
      (ge_coe_of_pos_of_ofReal_le_abs hxBar_pos (hsl.trans (iInf₂_le xBar hxBar_fr))) hg (hsub
      (mem_sublevelZero_iff.mpr (by rw [hxBar_f0]))) hlip
  · push Not at hex_pos; have hneg_all : ∀ xBar ∈ frontier (sublevelZero f), minSphereDirDeriv f
      xBar ≤ -(τ : EReal) := fun xBar hxBar ↦ le_neg_of_le_zero_of_ofReal_le_abs (hex_pos xBar
      hxBar) (hsl.trans (iInf₂_le xBar hxBar)); have hne_g : (sublevelZero g).Nonempty := hne.mono
      hsub; rw [globalErrorModulus_eq_biInf_minSphereDirDeriv hg hne_g]; refine le_iInf₂ fun x
      hxg_pos ↦ ofReal_le_toENNReal_neg_minSphereDirDeriv hne_g fun hgx_top ↦ ?_; have hfx_pos : 0
      < f x := notMem_sublevelZero_iff.mp fun hxf ↦ (notMem_sublevelZero_iff.mpr hxg_pos) (hsub
      hxf); have hms_f := minSphereDirDeriv_le_neg_of_boundary_slope_le_neg hf hne hbdry hτ
      hneg_all hfx_pos; refine (minSphereDirDeriv_le_add_of_hasDiffLipschitzLT hg.ne_bot hlip
      hgx_top).1.trans ((add_le_add_left hms_f ((τ / 2 : ℝ) : EReal)).trans ?_); rw [←
      EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
private lemma boundary_slope_of_linearPerturb_stability {f : X → EReal} (hf : InGamma0 f) (hbdry :
    ∀ x ∈ frontier (sublevelZero f), f x = 0) {c₀ ε₀ : ℝ} (hc₀ : 0 < c₀) (hε₀ : 0 < ε₀) (hlin : ∀
    xBar ∈ frontier (sublevelZero f), ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 → ENNReal.ofReal c₀ ≤
    globalErrorModulus (linearPerturb f xBar ε₀ uStar)) : ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ ≤ ⨅
    xBar ∈ frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs := by
  rcases subsingleton_or_nontrivial X with _ | _; · exact ⟨1, zero_lt_one, by
    rw [frontier_eq_empty_of_subsingleton (sublevelZero f)]; simp⟩
  set η : ℝ := min (ε₀ / 2) (c₀ / 5); have hη_pos : 0 < η := lt_min (half_pos hε₀) (by positivity)
  have hη_le_ε₀ : η ≤ ε₀ := by linarith [min_le_left (ε₀ / 2) (c₀ / 5)]
  have h4η_lt_c₀ : 4 * η < c₀ := by linarith [min_le_right (ε₀ / 2) (c₀ / 5)]
  refine ⟨η / 3, by positivity, le_iInf₂ fun xk hxk_fr ↦ ?_⟩; by_contra hlt_abs; push Not at hlt_abs
  obtain ⟨α, hα_eq, hα_abs⟩ := eq_coe_and_abs_lt_of_abs_lt_ofReal (by positivity) hlt_abs
  have hfxk : f xk = 0 := hbdry xk hxk_fr
  have hf_ge : ∀ x : X, ((α * ‖x - xk‖ : ℝ) : EReal) ≤ f x := fun x ↦ by
    by_cases hxx : x = xk; · subst hxx; simp [hfxk]
    have hnx_pos : 0 < ‖x - xk‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxx)
    have hsec := minSphereDirDeriv_le_secant_norm f xk hxx; rwa [hα_eq, hfxk, sub_zero,
      EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hnx_pos) (EReal.coe_ne_top _), ← EReal.coe_mul]
      at hsec
  have hsl_lt : minSphereDirDeriv f xk < ((α + η / 4 : ℝ) : EReal) := by
    rw [hα_eq, EReal.coe_lt_coe_iff]; linarith
  rw [minSphereDirDeriv_def] at hsl_lt; obtain ⟨⟨hk, hhk⟩, hhk_lt⟩ := iInf_lt_iff.mp hsl_lt
  have hhk_norm : ‖hk‖ = 1 := by simpa using hhk
  rw [erealDirDeriv_def] at hhk_lt; obtain ⟨⟨rk, hrk_pos⟩, hrk_lt⟩ := iInf_lt_iff.mp hhk_lt
  dsimp only at hrk_lt; rw [hfxk, sub_zero] at hrk_lt; have h1 := (EReal.div_lt_iff
    (EReal.coe_pos.mpr hrk_pos) (EReal.coe_ne_top rk)).mp hrk_lt; rw [← EReal.coe_mul] at h1
  have hfwk_lt : f (xk + rk • hk) < (((α + η / 2) * rk : ℝ) : EReal) :=
    h1.trans (EReal.coe_lt_coe_iff.mpr (by nlinarith))
  set wk : X := xk + rk • hk; have hwk_norm : ‖wk - xk‖ = rk := by
    simp [wk, norm_smul, hhk_norm, Real.norm_of_nonneg hrk_pos.le]
  let G : X → EReal := fun x ↦ f x + ((-α * ‖x - xk‖ : ℝ) : EReal); have hG_lsc :
    LowerSemicontinuous G := lowerSemicontinuous_add_coe_continuous hf.lowerSemicontinuous hf.ne_bot
    (continuous_const.mul (continuous_id.sub continuous_const).norm); have hfwk_top : f wk ≠ ⊤ :=
    ne_top_of_lt hfwk_lt; have hpG_wk_top : posPart G wk ≠ ⊤ := by
    rw [posPart_apply, ne_eq, EReal.toENNReal_eq_top_iff]; exact EReal.add_ne_top hfwk_top
      (EReal.coe_ne_top _)
  obtain ⟨yk, hpG_yk_top, hyk_le, hyk_min⟩ := exists_ekeland_ennreal (lowerSemicontinuous_posPart
    hG_lsc) hpG_wk_top (by positivity : 0 < 2 * η); have hfyk_top : f yk ≠ ⊤ := fun hft ↦
    hpG_yk_top <| by rw [posPart_apply]; dsimp only [G]; rw [hft, EReal.top_add_coe]; rfl
  have hpG_toReal : ∀ z : X, f z ≠ ⊤ → (posPart G z).toReal = (f z).toReal - α * ‖z - xk‖ := by
    intro z hfz_t; set rz : ℝ := (f z).toReal; have hfz_eq : f z = (rz : EReal) :=
      (EReal.coe_toReal hfz_t (hf.ne_bot z)).symm; have hge := EReal.coe_le_coe_iff.mp (hfz_eq ▸
      hf_ge z); have hGz_t : G z ≠ ⊤ := EReal.add_ne_top hfz_t (EReal.coe_ne_top _); have hGz_eq :
      G z = ((rz - α * ‖z - xk‖ : ℝ) : EReal) := by
      dsimp only [G]; rw [hfz_eq, ← EReal.coe_add]; congr 1; ring
    rw [posPart_eq_ofReal_toReal hGz_t, hGz_eq, EReal.toReal_coe, ENNReal.toReal_ofReal (by
      linarith)]
  have hpG_wk_lt : (posPart G wk).toReal < (η / 2) * rk := by
    rw [hpG_toReal wk hfwk_top, hwk_norm]
    rw [← EReal.coe_toReal hfwk_top (hf.ne_bot wk), EReal.coe_lt_coe_iff] at hfwk_lt; linarith
  have hyk_dist : ‖yk - wk‖ < rk / 2 := by
    rw [dist_eq_norm] at hyk_le; nlinarith [ENNReal.toReal_nonneg (a := posPart G yk)]
  have hyk_xk_upper : ‖yk - xk‖ < (3 / 2) * rk := by
    linarith [hwk_norm ▸ norm_sub_le_norm_sub_add_norm_sub yk wk xk]
  obtain ⟨uStar, hStar, huStar_norm, hhStar_norm, hhStar_hk, hg_eq, hhStar_h⟩ :=
    exists_linearPerturb_unit_dual f xk (v := hk) (fun h0 ↦ by simp [h0] at hhk_norm) hη_pos hε₀
    hη_le_ε₀; rw [hhk_norm] at hhStar_hk; set g : X → EReal := linearPerturb f xk ε₀ uStar
  have hg_gamma := inGamma0_linearPerturb hf xk ε₀ uStar; have hxk_g : xk ∈ sublevelZero g := by
    simp [mem_sublevelZero_iff, g, hfxk]
  have hgyk_pos : 0 < g yk := by
    rw [show g = _ from hg_eq, linearPerturb_apply, ← EReal.coe_toReal hfyk_top (hf.ne_bot yk), ←
      EReal.coe_add, EReal.coe_pos]
    have hop : |hStar (yk - wk)| ≤ ‖hStar‖ * ‖yk - wk‖ := by
      simpa [Real.norm_eq_abs] using hStar.le_opNorm (yk - wk)
    rw [hhStar_norm, one_mul] at hop; have heval_yk : rk / 2 < hStar (yk - xk) := (by
      rw [show yk - xk = (yk - wk) + rk • hk by dsimp [wk]; abel, map_add, map_smul, smul_eq_mul,
        hhStar_hk, mul_one]; linarith [neg_abs_le (hStar (yk - wk))])
    have hge := EReal.coe_le_coe_iff.mp (EReal.coe_toReal hfyk_top (hf.ne_bot yk) ▸ hf_ge yk)
    nlinarith [mul_le_mul_of_nonneg_right (abs_lt.mp hα_abs).1.le (norm_nonneg (yk - xk))]
  have hms_g_ge : -((4 * η : ℝ) : EReal) ≤ minSphereDirDeriv g yk := by
    rw [show g = _ from hg_eq]; refine minSphereDirDeriv_linearPerturb_ge hf.ne_bot xk yk hfyk_top
      hStar hhStar_h (c := -(4 * η)) (α := -(3 * η)) (by linarith) fun h hh_norm ↦ ?_
    rw [erealDirDeriv_def]; refine le_iInf fun ⟨t, ht⟩ ↦ ?_
    by_cases hft_top : f (yk + t • h) = ⊤
    · rw [hft_top, ← EReal.coe_toReal hfyk_top (hf.ne_bot yk), EReal.top_sub_coe,
        EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t)]; exact le_top
    · have hpz_top : posPart G (yk + t • h) ≠ ⊤ := by
        rw [posPart_apply, ne_eq, EReal.toENNReal_eq_top_iff]
        exact EReal.add_ne_top hft_top (EReal.coe_ne_top _)
      have hdist_t : dist (yk + t • h) yk = t := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hh_norm, mul_one,
          Real.norm_of_nonneg ht.le]
      have hmin_t := hyk_min (yk + t • h) (fun heq ↦ ht.ne' (by simpa [heq] using hdist_t.symm))
        hpz_top; rw [hpG_toReal yk hfyk_top, hpG_toReal (yk + t • h) hft_top, hdist_t] at hmin_t
      have htri := abs_norm_sub_norm_le (yk + t • h - xk) (yk - xk)
      rw [show (yk + t • h - xk) - (yk - xk) = t • h by abel, norm_smul, hh_norm, mul_one,
        Real.norm_of_nonneg ht.le] at htri
      have h1 : |α * (‖yk + t • h - xk‖ - ‖yk - xk‖)| ≤ |α| * t :=
        abs_mul α _ ▸ mul_le_mul_of_nonneg_left htri (abs_nonneg α)
      rw [← EReal.coe_toReal hft_top (hf.ne_bot _), ← EReal.coe_toReal hfyk_top (hf.ne_bot yk),
        ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ ht]; linarith
        [neg_abs_le (α * (‖yk + t • h - xk‖ - ‖yk - xk‖)), mul_le_mul_of_nonneg_right (show |α| ≤ η
        by linarith) ht.le]
  have hmod_le : globalErrorModulus g ≤ ENNReal.ofReal (4 * η) := by
    rw [globalErrorModulus_eq_biInf_minSphereDirDeriv hg_gamma ⟨xk, hxk_g⟩]
    exact (iInf₂_le yk hgyk_pos).trans (toENNReal_neg_le_ofReal_of_neg_le hms_g_ge)
  exact not_lt_of_ge ((hlin xk hxk_fr uStar huStar_norm).trans hmod_le)
    ((ENNReal.ofReal_lt_ofReal_iff hc₀).mpr h4η_lt_c₀)
/-- Necessity of the uniform boundary slope condition for global error-bound stability under
boundary-zero-preserving Lipschitz-difference perturbations (`\label{th3.3}`, `(ii) → (3-9)`). -/
theorem boundary_slope_of_globalStability_frontier_zero {f : X → EReal} (hf : InGamma0 f)
    (hbdry : ∀ x ∈ frontier (sublevelZero f), f x = 0) (hstab : ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : X
    → EReal, InGamma0 g → (frontier (sublevelZero f) ∩ {x : X | g x = 0}).Nonempty →
    HasDiffLipschitzLT f g ε → ENNReal.ofReal c ≤ globalErrorModulus g) : ∃ τ : ℝ, 0 < τ ∧
    ENNReal.ofReal τ ≤ ⨅ xBar ∈ frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs := by
  obtain ⟨c₀, ε₀, hc₀, hε₀, hH⟩ := hstab; exact boundary_slope_of_linearPerturb_stability hf
    hbdry hc₀ (half_pos hε₀) fun xBar hxBar uStar hu ↦ hH (linearPerturb f xBar (ε₀ / 2) uStar)
    (inGamma0_linearPerturb hf xBar (ε₀ / 2) uStar) ⟨xBar, hxBar, by
      change linearPerturb f xBar (ε₀ / 2) uStar xBar = 0
      rw [linearPerturb_self, hbdry xBar hxBar]⟩
    (hasDiffLipschitzLT_linearPerturb f xBar (half_pos hε₀).le (half_lt_self hε₀) hu)
end BoundarySlopeStability
/-! ### Exponential counterexample to sufficiency of the boundary slope condition alone -/
section ExponentialExample
private lemma inGamma0_coe_of_convexOn_continuous {φ : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ φ)
    (hcont : Continuous φ) : InGamma0 (fun x : ℝ ↦ (φ x : EReal)) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, (continuous_coe_real_ereal.comp
    hcont).lowerSemicontinuous, ?_⟩; convert hc.convex_epigraph using 1; ext ⟨z, r⟩; simp
private lemma convexOn_exp_sub_one : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp x - 1) :=
  ⟨convex_univ, fun x _ y _ _ _ ha hb hab ↦ by
    have hexp := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hexp ⊢; linarith⟩
private lemma minSphereDirDeriv_coe_real_of_hasDerivAt {φ : ℝ → ℝ} (hc : ConvexOn ℝ Set.univ φ)
    (hcont : Continuous φ) {x d : ℝ} (hd : HasDerivAt φ d x) :
    minSphereDirDeriv (fun z : ℝ ↦ (φ z : EReal)) x = ((-|d| : ℝ) : EReal) := by
  have hg0 := inGamma0_coe_of_convexOn_continuous hc hcont
  have hdir : ∀ h : ℝ, erealDirDeriv (fun z : ℝ ↦ (φ z : EReal)) x h = ((d * h : ℝ) : EReal) := by
    intro h; have hx0 : x + (0 : ℝ) * h = x := by ring
    have hd' : HasDerivAt φ d (x + (0 : ℝ) * h) := hx0.symm ▸ hd; have h1 : HasDerivAt (fun t : ℝ ↦
      x + t * h) h 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h).const_add x
    have hslope := (hd'.comp (0 : ℝ) h1).tendsto_slope_zero_right; simp only [Function.comp_apply,
      zero_add, hx0, smul_eq_mul, inv_mul_eq_div] at hslope
    have hlim_er : Tendsto (fun t : ℝ ↦ (((φ (x + t • h) - φ x) / t : ℝ) : EReal)) (𝓝[>] (0 :
      ℝ)) (𝓝 ((d * h : ℝ) : EReal)) := by simpa only [Function.comp_def, smul_eq_mul] using
      (continuous_coe_real_ereal.tendsto (d * h)).comp hslope
    have hlim_dd := tendsto_secant_erealDirDeriv hg0.ne_bot hg0.convex_epigraph (xBar := x)
      (EReal.coe_ne_top _) h; simp only [← EReal.coe_sub, ← EReal.coe_div] at hlim_dd; exact
      tendsto_nhds_unique hlim_dd hlim_er
  rw [minSphereDirDeriv_eq_biInf]; refine le_antisymm ?_ (le_iInf₂ fun h hh ↦ ?_)
  · set h₀ : ℝ := if 0 ≤ d then -1 else 1
    have hh₀ : ‖h₀‖ = 1 := by
      dsimp [h₀]
      split_ifs <;> norm_num
    refine (iInf₂_le h₀ hh₀).trans_eq ?_
    rw [hdir h₀]
    congr 1
    dsimp [h₀]
    split_ifs with hd0
    · rw [abs_of_nonneg hd0]
      ring
    · rw [abs_of_neg (not_le.mp hd0)]
      ring
  · rw [hdir h, EReal.coe_le_coe_iff]; have habs : |d * h| = |d| := by rw [abs_mul,
      ← Real.norm_eq_abs h, hh, mul_one]
    linarith [neg_abs_le (d * h)]
/-- The convex exponential function `f(x) = e^x - 1` on `ℝ`. -/
def expMinusOne (x : ℝ) : EReal := ((Real.exp x - 1 : ℝ) : EReal)
theorem expMinusOne_def : expMinusOne = fun x : ℝ ↦ ((Real.exp x - 1 : ℝ) : EReal) := by rfl
@[simp, grind =] theorem expMinusOne_apply (x : ℝ) :
    expMinusOne x = ((Real.exp x - 1 : ℝ) : EReal) := by rfl
/-- The linear tilt `g_ε(x) = e^x - 1 - ε x` of `expMinusOne` on `ℝ`. -/
def expMinusOneTilt (ε x : ℝ) : EReal := ((Real.exp x - 1 - ε * x : ℝ) : EReal)
theorem expMinusOneTilt_def (ε : ℝ) :
    expMinusOneTilt ε = fun x : ℝ ↦ ((Real.exp x - 1 - ε * x : ℝ) : EReal) := by rfl
@[simp, grind =] theorem expMinusOneTilt_apply (ε x : ℝ) :
    expMinusOneTilt ε x = ((Real.exp x - 1 - ε * x : ℝ) : EReal) := by rfl
/-- `expMinusOne` belongs to `Γ₀(ℝ)`. -/
theorem inGamma0_expMinusOne : InGamma0 expMinusOne :=
  expMinusOne_def ▸ inGamma0_coe_of_convexOn_continuous convexOn_exp_sub_one
    (Real.continuous_exp.sub continuous_const)
/-- The zero lower level set of `expMinusOne` is `(-∞, 0]`. -/
theorem sublevelZero_expMinusOne : sublevelZero expMinusOne = Iic (0 : ℝ) := by ext x; simp only
  [mem_sublevelZero_iff, expMinusOne_apply, mem_Iic, ← EReal.coe_zero, EReal.coe_le_coe_iff,
  sub_nonpos, Real.exp_le_one_iff]
/-- The boundary of `S_{expMinusOne}` is `{0}`. -/
theorem frontier_sublevelZero_expMinusOne : frontier (sublevelZero expMinusOne) = {(0 : ℝ)} :=
  sublevelZero_expMinusOne ▸ frontier_Iic
/-- At every `x ∈ ℝ`, `|inf_{|h| = 1} d^+ expMinusOne(x, h)| = e^x`. -/
theorem abs_minSphereDirDeriv_expMinusOne (x : ℝ) :
    (minSphereDirDeriv expMinusOne x).abs = ENNReal.ofReal (Real.exp x) := by
  have hms : minSphereDirDeriv expMinusOne x = ((-Real.exp x : ℝ) : EReal) := by
    rw [expMinusOne_def, minSphereDirDeriv_coe_real_of_hasDerivAt convexOn_exp_sub_one
      (Real.continuous_exp.sub continuous_const) ((Real.hasDerivAt_exp x).sub_const 1),
      abs_of_pos (Real.exp_pos x)]
  rw [hms, EReal.abs_def, abs_neg, abs_of_pos (Real.exp_pos x)]
/-- `expMinusOne` satisfies boundary slope `τ = 1`, yet its tilts `expMinusOneTilt ε` (`ε > 0`)
satisfy `bdry(S_f) ∩ g_ε⁻¹(0) ≠ ∅`, `Lip(f - g_ε) < ε'` (`ε' > ε`), and `Er(g_ε) ≤ ε`. -/
theorem expMinusOne_boundary_slope_and_not_frontier_stability :
    ENNReal.ofReal 1 ≤ (⨅ xBar ∈ frontier (sublevelZero expMinusOne),
      (minSphereDirDeriv expMinusOne xBar).abs) ∧
    (∀ ⦃ε ε' : ℝ⦄, 0 < ε → ε < ε' → InGamma0 (expMinusOneTilt ε) ∧
      (frontier (sublevelZero expMinusOne) ∩ {x : ℝ | expMinusOneTilt ε x = 0}).Nonempty ∧
      HasDiffLipschitzLT expMinusOne (expMinusOneTilt ε) ε' ∧
      globalErrorModulus (expMinusOneTilt ε) ≤ ENNReal.ofReal ε) ∧
    ¬ (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : ℝ → EReal, InGamma0 g →
        (frontier (sublevelZero expMinusOne) ∩ {x : ℝ | g x = 0}).Nonempty →
        HasDiffLipschitzLT expMinusOne g ε → ENNReal.ofReal c ≤ globalErrorModulus g) := by
  have htilt : ∀ ⦃ε ε' : ℝ⦄, 0 < ε → ε < ε' → InGamma0 (expMinusOneTilt ε) ∧
      (frontier (sublevelZero expMinusOne) ∩ {x : ℝ | expMinusOneTilt ε x = 0}).Nonempty ∧
      HasDiffLipschitzLT expMinusOne (expMinusOneTilt ε) ε' ∧
      globalErrorModulus (expMinusOneTilt ε) ≤ ENNReal.ofReal ε := fun ε ε' hε hε' ↦ by
    have hconv_tilt : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp x - 1 - ε * x) :=
      ⟨convex_univ, fun x _ y _ _ _ ha hb hab ↦ by
        have hexp := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
        simp only [smul_eq_mul] at hexp ⊢; nlinarith⟩
    have hcont_tilt : Continuous (fun x : ℝ ↦ Real.exp x - 1 - ε * x) := (Real.continuous_exp.sub
      continuous_const).sub (continuous_const.mul continuous_id)
    have hg0 : InGamma0 (expMinusOneTilt ε) :=
      expMinusOneTilt_def ε ▸ inGamma0_coe_of_convexOn_continuous hconv_tilt hcont_tilt
    have h0_zero : expMinusOneTilt ε 0 = 0 := by
      rw [expMinusOneTilt_apply, Real.exp_zero, sub_self, mul_zero, sub_zero, EReal.coe_zero]
    have hlip : HasDiffLipschitzLT expMinusOne (expMinusOneTilt ε) ε' := by
      set L : ℝ≥0 := Real.toNNReal ε; have hL : (L : ℝ) = ε := Real.coe_toNNReal ε hε.le
      rw [hasDiffLipschitzLT_iff]; refine ⟨fun x ↦ ε * x, L, hL ▸ hε', ?_, fun x ↦ ?_⟩
      · rw [lipschitzWith_iff_norm_sub_le]; intro x y; simp only [hL, Real.norm_eq_abs, ← mul_sub,
          abs_mul, abs_of_pos hε]; exact le_rfl
      · simp only [expMinusOne_apply, expMinusOneTilt_apply, ← EReal.coe_add]; congr 1; ring
    refine ⟨hg0, ⟨0, frontier_sublevelZero_expMinusOne ▸ mem_singleton 0, h0_zero⟩, hlip, ?_⟩
    rw [globalErrorModulus_eq_biInf_minSphereDirDeriv hg0 ⟨0, mem_sublevelZero_iff.mpr h0_zero.le⟩]
    set x₀ : ℝ := -(2 / ε + 1); have hx₀_pos : 0 < expMinusOneTilt ε x₀ := by
      rw [expMinusOneTilt_apply, EReal.coe_pos]; linarith [Real.exp_pos x₀, show ε * x₀ = -(2 + ε)
        by dsimp [x₀]; field_simp [hε.ne']]
    have hden : 0 < 2 / ε + 2 := by positivity
    have hlt2 : (2 / ε + 2)⁻¹ < ε := by
      rw [inv_lt_comm₀ hden hε, ← one_div]; linarith [div_pos one_pos hε, show 2 / ε = 2 * (1 / ε)
        by ring]
    have hexp_lt : Real.exp x₀ < ε := by
      rw [show Real.exp x₀ = (Real.exp (2 / ε + 1))⁻¹ from Real.exp_neg _]
      exact (inv_anti₀ hden (by linarith [Real.add_one_le_exp (2 / ε + 1)])).trans_lt hlt2
    refine (iInf₂_le x₀ hx₀_pos).trans ?_; have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 -
      ε * x) (Real.exp x₀ - ε) x₀ := ((Real.hasDerivAt_exp x₀).sub_const 1).sub
      (((hasDerivAt_id x₀).const_mul ε).congr_deriv (mul_one ε))
    have hms : minSphereDirDeriv (expMinusOneTilt ε) x₀ = ((Real.exp x₀ - ε : ℝ) : EReal) := by
      rw [expMinusOneTilt_def, minSphereDirDeriv_coe_real_of_hasDerivAt hconv_tilt hcont_tilt
        hderiv, abs_of_neg (by linarith), neg_neg]
    rw [hms, ← EReal.coe_neg, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos x₀])
  refine ⟨by rw [frontier_sublevelZero_expMinusOne]; refine le_iInf₂ fun xBar hxBar ↦ ?_; rw
    [mem_singleton_iff.mp hxBar, abs_minSphereDirDeriv_expMinusOne, Real.exp_zero], htilt, ?_⟩
  rintro ⟨c, ε, hc, hε, hH⟩; obtain ⟨hg0, hfr_ne, hlip, hmod_le⟩ := htilt (lt_min (half_pos hc)
    (half_pos hε)) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε))
  exact not_lt_of_ge ((hH _ hg0 hfr_ne hlip).trans hmod_le) ((ENNReal.ofReal_lt_ofReal_iff hc).mpr
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hc)))
end ExponentialExample
/-! ### Asymptotic qualification criterion and planar counterexample -/
section QualificationCriterion
private lemma tendsto_ereal_coe_zero_iff {q : ℕ → ℝ} :
    Tendsto (fun k ↦ (q k : EReal)) atTop (𝓝 (0 : EReal)) ↔ Tendsto q atTop (𝓝 0) := by
  refine ⟨fun h ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, fun h ↦ (continuous_coe_real_ereal.tendsto
    0).comp h⟩; have hmem : Ioo ((-ε : ℝ) : EReal) (ε : EReal) ∈ 𝓝 (0 : EReal) := Ioo_mem_nhds
    (EReal.coe_lt_coe_iff.mpr (by linarith)) (EReal.coe_lt_coe_iff.mpr hε); filter_upwards [h hmem]
    with k hk; rw [Real.dist_0_eq_abs, abs_lt]; exact ⟨EReal.coe_lt_coe_iff.mp hk.1,
    EReal.coe_lt_coe_iff.mp hk.2⟩
private lemma interior_sublevelZero_quot_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f
    : X → EReal} (hf : InGamma0 f) {z x : X} (hz : z ∈ interior (sublevelZero f)) (hfx : f x = 0) :
    f z ≠ ⊤ ∧ (f z).toReal ≤ 0 ∧ (f z - f x) / (‖z - x‖ : EReal) = (((f z).toReal / ‖z - x‖ : ℝ) :
    EReal) := by
  have hfz_le : f z ≤ 0 := mem_sublevelZero_iff.mp (interior_subset hz); have hfz_top : f z ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top 0) hfz_le; set rz : ℝ := (f z).toReal; have hfz_eq : f z
    = (rz : EReal) := (EReal.coe_toReal hfz_top (hf.ne_bot z)).symm; refine ⟨hfz_top,
    EReal.coe_le_coe_iff.mp (hfz_eq ▸ hfz_le), ?_⟩; rw [hfx, sub_zero, hfz_eq, ← EReal.coe_div]
section GeneralBanach
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
/-- Repaired uniform slope claim: under and with
`τ > 0` and nonpositive boundary slopes, for every `τ' < τ` there exists `ε₀ > 0` such that
`|inf_{‖h‖ = 1} d^+ f(z₀, h)| ≥ τ'` whenever `x₀ ∈ bdry(S_f)` and `f(z₀) ≥ -ε₀ ‖z₀ - x₀‖`. -/
theorem exists_eps_minSphereDirDeriv_ge_of_lt_tau {f : X → EReal} (hf : InGamma0 f) (hbdry : ∀ x ∈
    frontier (sublevelZero f), f x = 0) (hneg : ∀ xBar ∈ frontier (sublevelZero f),
    minSphereDirDeriv f xBar ≤ 0) {τ : ℝ} (hτ : 0 < τ) (hslope : ENNReal.ofReal τ ≤ ⨅ xBar ∈
    frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs) (hqual : ∀ z x : ℕ → X, (∀ k, z k ∈
    interior (sublevelZero f)) → (∀ k, x k ∈ frontier (sublevelZero f)) → Tendsto (fun k ↦ (f (z k)
    - f (x k)) / (‖z k - x k‖ : EReal)) atTop (𝓝 (0 : EReal)) → ENNReal.ofReal τ ≤ Filter.liminf
    (fun k ↦ (minSphereDirDeriv f (z k)).abs) atTop) {τ' : ℝ} (hτ'_lt : τ' < τ) : ∃ ε₀ : ℝ, 0 < ε₀
    ∧ ∀ x₀ ∈ frontier (sublevelZero f), ∀ z₀ : X, (-(ε₀ * ‖z₀ - x₀‖ : ℝ) : EReal) ≤ f z₀ →
    ENNReal.ofReal τ' ≤ (minSphereDirDeriv f z₀).abs := by
  by_cases hempty : frontier (sublevelZero f) = ∅; · exact ⟨1, zero_lt_one, fun _ hx₀ ↦
    False.elim (by rw [hempty] at hx₀; exact hx₀)⟩
  obtain ⟨x_wit, hx_wit⟩ := nonempty_iff_ne_empty.mpr hempty; have hne : (sublevelZero f).Nonempty
    := ⟨x_wit, mem_sublevelZero_iff.mpr (hbdry x_wit hx_wit).le⟩; have hneg_τ : ∀ xBar ∈ frontier
    (sublevelZero f), minSphereDirDeriv f xBar ≤ -(τ : EReal) := fun xBar hxBar ↦
    le_neg_of_le_zero_of_ofReal_le_abs (hneg xBar hxBar) (hslope.trans (iInf₂_le xBar hxBar))
  by_contra hnot; push Not at hnot; choose x hx_fr z hfz_ge habs_lt using fun k : ℕ ↦ hnot (1 /
    ((k : ℝ) + 1)) Nat.one_div_pos_of_nat; have hτ'_le_τ : ENNReal.ofReal τ' ≤ ENNReal.ofReal τ :=
    ENNReal.ofReal_le_ofReal hτ'_lt.le
  have hz_int : ∀ k : ℕ, z k ∈ interior (sublevelZero f) := fun k ↦ by
    have hz_mem : z k ∈ sublevelZero f := by
      by_contra hz_not; have hms := minSphereDirDeriv_le_neg_of_boundary_slope_le_neg hf hne hbdry
        hτ hneg_τ (notMem_sublevelZero_iff.mp hz_not); have habs_ge : ENNReal.ofReal τ ≤
        (minSphereDirDeriv f (z k)).abs := by
        cases hd : minSphereDirDeriv f (z k) with
        | bot => simp | top => rw [hd] at hms; exact absurd hms (by simp) | coe s =>
          rw [hd, ← EReal.coe_neg, EReal.coe_le_coe_iff] at hms; rw [EReal.abs_def]; exact
            ENNReal.ofReal_le_ofReal (by rw [abs_of_nonpos (by linarith)]; linarith)
      exact not_lt_of_ge (hτ'_le_τ.trans habs_ge) (habs_lt k)
    have hz_nfr : z k ∉ frontier (sublevelZero f) := fun hfr ↦ not_lt_of_ge (hτ'_le_τ.trans
      (hslope.trans (iInf₂_le (z k) hfr))) (habs_lt k); by_contra hz_nint; exact hz_nfr
      ((isClosed_sublevelZero hf.lowerSemicontinuous).frontier_eq ▸ ⟨hz_mem, hz_nint⟩)
  have hlim0 : Tendsto (fun k ↦ (f (z k) - f (x k)) / (‖z k - x k‖ : EReal)) atTop (𝓝 (0 :
      EReal)) := by
    simp_rw [fun k ↦ (interior_sublevelZero_quot_eq hf (hz_int k) (hbdry (x k) (hx_fr k))).2.2]
    rw [tendsto_ereal_coe_zero_iff]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa
      using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg) tendsto_const_nhds (fun k ↦ ?_)
      (fun k ↦ div_nonpos_of_nonpos_of_nonneg (interior_sublevelZero_quot_eq hf (hz_int k) (hbdry (x
      k) (hx_fr k))).2.1 (norm_nonneg _))
    have hnz_pos : 0 < ‖z k - x k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
      disjoint_interior_frontier.le_bot ⟨hz_int k, heq ▸ hx_fr k⟩); obtain ⟨hfzk_top, _, _⟩ :=
      interior_sublevelZero_quot_eq hf (hz_int k) (hbdry (x k) (hx_fr k)); have hge := hfz_ge k
    rw [← EReal.coe_toReal hfzk_top (hf.ne_bot (z k)), ← EReal.coe_neg, EReal.coe_le_coe_iff,
      one_div] at hge; rw [le_div_iff₀ hnz_pos]; linarith
  have hliminf_le : Filter.liminf (fun k ↦ (minSphereDirDeriv f (z k)).abs) atTop ≤ ENNReal.ofReal
    τ' := Filter.liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩ fun b hb ↦ (by
    obtain ⟨k, hk⟩ := hb.exists; exact hk.trans (habs_lt k).le)
  exact not_lt_of_ge ((hqual z x hz_int hx_fr hlim0).trans hliminf_le)
    ((ENNReal.ofReal_lt_ofReal_iff hτ).mpr hτ'_lt)
/-- Equivalence of the combined boundary-slope and asymptotic qualification condition, global
error-bound stability over `bdry(S_f) ∩ g⁻¹(0) ≠ ∅` Lipschitz-difference perturbations, and global
error-bound stability over rank-one linear perturbations. -/
theorem globalStability_frontier_zero_tfae {f : X → EReal} (hf : InGamma0 f) (hbdry : ∀ x ∈
    frontier (sublevelZero f), f x = 0) : List.TFAE [ ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ ≤ (⨅ xBar ∈
    frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs) ∧ ∀ z x : ℕ → X, (∀ k, z k ∈
    interior (sublevelZero f)) → (∀ k, x k ∈ frontier (sublevelZero f)) → Tendsto (fun k ↦ (f (z k)
    - f (x k)) / (‖z k - x k‖ : EReal)) atTop (𝓝 (0 : EReal)) → ENNReal.ofReal τ ≤ Filter.liminf
    (fun k ↦ (minSphereDirDeriv f (z k)).abs) atTop, ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : X → EReal,
    InGamma0 g → (frontier (sublevelZero f) ∩ {x : X | g x = 0}).Nonempty → HasDiffLipschitzLT f g ε
    → ENNReal.ofReal c ≤ globalErrorModulus g, ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ xBar ∈ frontier
    (sublevelZero f), ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 → ENNReal.ofReal c ≤ globalErrorModulus
    (linearPerturb f xBar ε uStar) ] := by
  tfae_have 1 → 2 := by
    rintro ⟨τ, hτ, hsl, hqual⟩; by_cases hempty : frontier (sublevelZero f) = ∅; · exact ⟨1, 1,
      zero_lt_one, zero_lt_one, fun _ _ ⟨_, hx, _⟩ ↦ False.elim (by rw [hempty] at hx; exact hx)⟩
    by_cases hex_pos : ∃ xBar ∈ frontier (sublevelZero f), 0 < minSphereDirDeriv f xBar
    · obtain ⟨xBar, hxBar_fr, hxBar_pos⟩ := hex_pos; refine ⟨τ / 2, τ / 2, half_pos hτ, half_pos
        hτ, fun g hg ⟨x₀, hx₀_fr, hx₀_g0⟩ hlip ↦ ?_⟩; change g x₀ = 0 at hx₀_g0; have hxBar_f0 : f
        xBar = 0 := hbdry xBar hxBar_fr; have hge_τ : (τ : EReal) ≤ minSphereDirDeriv f xBar :=
        ge_coe_of_pos_of_ofReal_le_abs hxBar_pos (hsl.trans (iInf₂_le xBar hxBar_fr)); have hx₀_eq :
        x₀ = xBar := by
        by_contra hne_x; have hsec := minSphereDirDeriv_le_secant_norm f xBar hne_x; rw [hxBar_f0,
          hbdry x₀ hx₀_fr, ← EReal.coe_zero, ← EReal.coe_sub, sub_self, EReal.coe_zero,
          EReal.zero_div] at hsec; exact not_lt_of_ge (hge_τ.trans hsec) (EReal.coe_pos.mpr hτ)
      rw [hx₀_eq] at hx₀_g0; rw [show τ / 2 = τ - τ / 2 by ring]; exact
        globalErrorModulus_ge_of_pos_minSphereDirDeriv_at hxBar_f0 hge_τ hg
        (mem_sublevelZero_iff.mpr (by rw [hx₀_g0])) hlip
    · push Not at hex_pos; obtain ⟨ε₀, hε₀_pos, hclaim⟩ :=
        exists_eps_minSphereDirDeriv_ge_of_lt_tau hf hbdry hex_pos hτ hsl hqual (half_lt_self hτ)
      set ε : ℝ := min (ε₀ / 2) (τ / 4); have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos)
        (by positivity); have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (half_le_self
        hε₀_pos.le); have hε_lt_half : ε < τ / 2 := lt_of_le_of_lt (min_le_right _ _)
        (by linarith); refine ⟨τ / 2 - ε, ε, sub_pos.mpr hε_lt_half, hε_pos, fun g hg ⟨xBar,
        hxBar_fr, hxBar_g0⟩ hlip ↦ ?_⟩; change g xBar = 0 at hxBar_g0; have hne_g : (sublevelZero
        g).Nonempty := ⟨xBar, mem_sublevelZero_iff.mpr (by rw [hxBar_g0])⟩; rw
        [globalErrorModulus_eq_biInf_minSphereDirDeriv hg hne_g]; refine le_iInf₂ fun x hxg_pos ↦
        ofReal_le_toENNReal_neg_minSphereDirDeriv hne_g fun hgx_top ↦ ?_
      have hx_ne : x ≠ xBar := fun heq ↦ by rw [heq, hxBar_g0] at hxg_pos; exact lt_irrefl 0 hxg_pos
      have hnx_pos : 0 < ‖x - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne); rcases
        hasDiffLipschitzLT_iff.mp hlip with ⟨Δ, L, hLε, hΔ_lip, hfg⟩; have hfx_top : f x ≠ ⊤ := hfg
        x ▸ EReal.add_ne_top hgx_top (EReal.coe_ne_top _); have hfx_bot : f x ≠ ⊥ := hfg x ▸
        EReal.add_ne_bot_iff.mpr ⟨hg.ne_bot x, EReal.coe_ne_bot _⟩; have hfxBar_0 : f xBar = 0 :=
        hbdry xBar hxBar_fr; have hΔ_xBar : Δ xBar = 0 := by simpa [hfxBar_0, hxBar_g0] using (hfg
        xBar).symm
      have hfx_gt : -(ε * ‖x - xBar‖) < (f x).toReal := by
        have hgx_eq : g x = ((g x).toReal : EReal) := (EReal.coe_toReal hgx_top (hg.ne_bot x)).symm
        have hfx_val : (f x).toReal = (g x).toReal + Δ x := by
          have h := hfg x; rw [hgx_eq, ← EReal.coe_add] at h; rw [h, EReal.toReal_coe]
        have hΔ_bd : |Δ x| ≤ (L : ℝ) * ‖x - xBar‖ := by
          simpa [hΔ_xBar, Real.norm_eq_abs] using hΔ_lip.norm_sub_le x xBar
        linarith [EReal.coe_pos.mp (hgx_eq ▸ hxg_pos), neg_abs_le (Δ x), mul_lt_mul_of_pos_right
          hLε hnx_pos]
      have habs_ge := hclaim xBar hxBar_fr x (by
        rw [← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_neg, EReal.coe_le_coe_iff]
        nlinarith [mul_le_mul_of_nonneg_right hε_le_ε₀ hnx_pos.le])
      have hms_nonpos : minSphereDirDeriv f x ≤ 0 := by
        by_contra hms_pos; push Not at hms_pos
        have hsec := minSphereDirDeriv_le_secant_norm f x hx_ne.symm
        rw [hfxBar_0, zero_sub, norm_sub_rev, ← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_neg,
          ← EReal.coe_div] at hsec
        have hle_real := EReal.coe_le_coe_iff.mp
          ((ge_coe_of_pos_of_ofReal_le_abs hms_pos habs_ge).trans hsec)
        rw [le_div_iff₀ hnx_pos] at hle_real; nlinarith
      refine (minSphereDirDeriv_le_add_of_hasDiffLipschitzLT hg.ne_bot hlip hgx_top).1.trans
        ((add_le_add_left (le_neg_of_le_zero_of_ofReal_le_abs hms_nonpos habs_ge) _).trans ?_)
      rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff]; linarith
  tfae_have 2 → 3 := fun ⟨c₀, ε₀, hc₀, hε₀, hH⟩ ↦ ⟨c₀, ε₀ / 2, hc₀, half_pos hε₀,
    fun xBar hxBar uStar hu ↦ hH (linearPerturb f xBar (ε₀ / 2) uStar) (inGamma0_linearPerturb hf
      xBar (ε₀ / 2) uStar) ⟨xBar, hxBar, by simp [hbdry xBar hxBar]⟩
      (hasDiffLipschitzLT_linearPerturb f xBar (half_pos hε₀).le (half_lt_self hε₀) hu)⟩
  tfae_have 3 → 1 := by
    rintro ⟨c₀, ε₀, hc₀, hε₀, hlin⟩; rcases subsingleton_or_nontrivial X with _ | _; · exact ⟨1,
      zero_lt_one, by rw [frontier_eq_empty_of_subsingleton]; simp, fun _ x _ hx _ ↦ False.elim (by
      simpa [frontier_eq_empty_of_subsingleton] using hx 0)⟩
    obtain ⟨τ₁, hτ₁_pos, hsl₁⟩ := boundary_slope_of_linearPerturb_stability hf hbdry hc₀ hε₀ hlin
    set η : ℝ := min (ε₀ / 2) (c₀ / 3); have hη_pos : 0 < η := lt_min (half_pos hε₀) (by positivity)
    have hη_le_ε₀ : η ≤ ε₀ := by linarith [min_le_left (ε₀ / 2) (c₀ / 3)]
    have h2η_lt_c₀ : 2 * η < c₀ := by linarith [min_le_right (ε₀ / 2) (c₀ / 3)]
    refine ⟨min τ₁ (η / 2), lt_min hτ₁_pos (half_pos hη_pos), (ENNReal.ofReal_le_ofReal (min_le_left
      _ _)).trans hsl₁, fun z x hz_int hx_fr hlim ↦ (ENNReal.ofReal_le_ofReal (min_le_right _
      _)).trans ?_⟩
    by_contra hlt_liminf; push Not at hlt_liminf; simp_rw [fun k ↦
      (interior_sublevelZero_quot_eq hf (hz_int k) (hbdry (x k) (hx_fr k))).2.2] at hlim
    rw [tendsto_ereal_coe_zero_iff] at hlim; obtain ⟨k, habs_k, hqk⟩ :=
      ((Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt_liminf).and_eventually
      (hlim.eventually (Ioi_mem_nhds (show -(η / 2) < 0 by linarith)))).exists
    obtain ⟨α, hα_eq, hα_abs⟩ := eq_coe_and_abs_lt_of_abs_lt_ofReal (half_pos hη_pos) habs_k
    have hzx_ne : z k ≠ x k := fun h ↦ disjoint_interior_frontier.le_bot ⟨hz_int k, h ▸ hx_fr k⟩
    have hnzx_pos : 0 < ‖z k - x k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx_ne)
    obtain ⟨uStar, hStar, huStar_norm, _, hhStar_zx, hg_eq, hhStar_h⟩ :=
      exists_linearPerturb_unit_dual f (x k) (sub_ne_zero.mpr hzx_ne) hη_pos hε₀ hη_le_ε₀
    set g : X → EReal := linearPerturb f (x k) ε₀ uStar
    have hg_gamma := inGamma0_linearPerturb hf (x k) ε₀ uStar
    obtain ⟨hfzk_top, _, _⟩ := interior_sublevelZero_quot_eq hf (hz_int k) (hbdry (x k) (hx_fr k))
    have hgzk_pos : 0 < g (z k) := by
      rw [hg_eq, linearPerturb_apply, ← EReal.coe_toReal hfzk_top (hf.ne_bot _), ← EReal.coe_add,
        EReal.coe_pos, hhStar_zx]
      nlinarith [(lt_div_iff₀ hnzx_pos).mp hqk, mul_pos hη_pos hnzx_pos]
    have hms_g_ge : -((2 * η : ℝ) : EReal) ≤ minSphereDirDeriv g (z k) := hg_eq.symm ▸
      minSphereDirDeriv_linearPerturb_ge hf.ne_bot (x k) (z k) hfzk_top hStar hhStar_h
      (c := -(2 * η)) (α := α) (by linarith [(abs_lt.mp hα_abs).1]) fun _ hh_norm ↦ hα_eq ▸
      minSphereDirDeriv_le f (z k) hh_norm
    have hmod_le := (globalErrorModulus_eq_biInf_minSphereDirDeriv hg_gamma ⟨x k, by
      simp [mem_sublevelZero_iff, hbdry (x k) (hx_fr k)]⟩).trans_le ((iInf₂_le (z k)
      hgzk_pos).trans (toENNReal_neg_le_ofReal_of_neg_le hms_g_ge))
    exact not_lt_of_ge ((hlin (x k) (hx_fr k) uStar huStar_norm).trans hmod_le)
      ((ENNReal.ofReal_lt_ofReal_iff hc₀).mpr h2η_lt_c₀)
  tfae_finish
end GeneralBanach
/-- Planar counterexample on `EuclideanSpace ℝ (Fin 2)` refuting
`exists_eps_minSphereDirDeriv_ge_of_lt_tau` at `τ' = τ`: for `f(x) = (‖x‖² - 1) / 2` and `τ = 1`,
every `ε₀ > 0` admits `x₀ ∈ bdry(S_f)` and `z₀` with `f(z₀) ≥ -ε₀ ‖z₀ - x₀‖` and slope `< 1`. -/
theorem counterexample_claim_3_21_at_tau :
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ halfNormSq x + (-(2 : ℝ)⁻¹ : EReal)
    InGamma0 f ∧ (sublevelZero f).Nonempty ∧ (∀ x ∈ frontier (sublevelZero f), f x = 0) ∧ (∀ xBar ∈
      frontier (sublevelZero f), minSphereDirDeriv f xBar ≤ 0) ∧ (ENNReal.ofReal 1 ≤ ⨅ xBar ∈
      frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs) ∧ (∀ z x : ℕ → EuclideanSpace ℝ
      (Fin 2), (∀ k, z k ∈ interior (sublevelZero f)) → (∀ k, x k ∈ frontier (sublevelZero f)) →
      Tendsto (fun k ↦ (f (z k) - f (x k)) / (‖z k - x k‖ : EReal)) atTop (𝓝 (0 : EReal)) →
      ENNReal.ofReal 1 ≤ Filter.liminf (fun k ↦ (minSphereDirDeriv f (z k)).abs) atTop) ∧ (∀ ε₀ :
      ℝ, 0 < ε₀ → ∃ x₀ ∈ frontier (sublevelZero f), ∃ z₀ : EuclideanSpace ℝ (Fin 2), (-(ε₀ * ‖z₀ -
      x₀‖ : ℝ) : EReal) ≤ f z₀ ∧ (minSphereDirDeriv f z₀).abs < ENNReal.ofReal 1) := by
  intro f; have hf_eq : ∀ x : EuclideanSpace ℝ (Fin 2), f x = (((2 : ℝ)⁻¹ * (‖x‖ ^ 2 - 1) : ℝ) :
    EReal) := fun x ↦ by
    dsimp only [f]; rw [halfNormSq_apply, ← EReal.coe_neg, ← EReal.coe_add]; congr 1; ring
  have hf_gamma : InGamma0 f := inGamma0_halfNormSq.add_const (-(2 : ℝ)⁻¹)
  have hsub_eq : sublevelZero f = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x; simp only [mem_sublevelZero_iff, hf_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff,
      mem_closedBall, dist_zero_right]
    exact ⟨fun _ ↦ by nlinarith [norm_nonneg x], fun _ ↦ by nlinarith [norm_nonneg x]⟩
  have hint_eq : interior (sublevelZero f) = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hsub_eq ▸ interior_closedBall _ one_ne_zero
  have hfr_eq : frontier (sublevelZero f) = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    hsub_eq ▸ frontier_closedBall _ one_ne_zero
  have hdd : ∀ x h : EuclideanSpace ℝ (Fin 2), erealDirDeriv f x h = (⟪x, h⟫_ℝ : EReal) := by
    intro x h; refine tendsto_nhds_unique (tendsto_secant_erealDirDeriv hf_gamma.ne_bot
      hf_gamma.convex_epigraph (hf_eq x ▸ EReal.coe_ne_top _) h) ?_
    have hreal : Tendsto (fun t : ℝ ↦ ⟪x, h⟫_ℝ + (2 : ℝ)⁻¹ * t * ‖h‖ ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪x, h⟫_ℝ) := by simpa using (((tendsto_const_nhds (x := ⟪x, h⟫_ℝ)).add
      (((tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul tendsto_id).mul (tendsto_const_nhds (x :=
      ‖h‖ ^ 2)))) : Tendsto _ (𝓝 (0 : ℝ)) (𝓝 _)).mono_left nhdsWithin_le_nhds
    refine ((continuous_coe_real_ereal.tendsto ⟪x, h⟫_ℝ).comp hreal).congr'
      (eventually_nhdsWithin_of_forall fun t ht ↦ ?_); dsimp only [Function.comp_def]
    rw [hf_eq, hf_eq, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_eq_coe_iff, norm_add_sq_real,
      norm_smul, Real.norm_of_nonneg ht.le, mul_pow, real_inner_smul_right]
    field_simp [ht.ne']; ring
  have hms : ∀ x : EuclideanSpace ℝ (Fin 2), minSphereDirDeriv f x = (-‖x‖ : EReal) := fun x ↦ by
    rw [minSphereDirDeriv_eq_biInf]; refine le_antisymm ?_ (le_iInf₂ fun h hh ↦ ?_)
    · by_cases hx0 : x = 0
      · subst hx0; exact (iInf₂_le (EuclideanSpace.single 0 1) (by simp)).trans_eq (by simp [hdd])
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0; refine (iInf₂_le ((-‖x‖⁻¹) • x) (by
          simp [norm_smul, inv_mul_cancel₀ hnx.ne'])).trans_eq ?_; rw [hdd, real_inner_smul_right,
          real_inner_self_eq_norm_sq, ← EReal.coe_neg, EReal.coe_eq_coe_iff]; field_simp [hnx.ne']
    · rw [hdd, ← EReal.coe_neg, EReal.coe_le_coe_iff]; have hcs := abs_real_inner_le_norm x h
      rw [hh, mul_one] at hcs; linarith [neg_abs_le ⟪x, h⟫_ℝ]
  have habs : ∀ x : EuclideanSpace ℝ (Fin 2), (minSphereDirDeriv f x).abs = ENNReal.ofReal ‖x‖ :=
    fun x ↦ by rw [hms x, ← EReal.coe_neg, EReal.abs_def, abs_neg, abs_of_nonneg (norm_nonneg x)]
  have hbdry : ∀ x ∈ frontier (sublevelZero f), f x = 0 := fun x hx ↦ by
    rw [hfr_eq, mem_sphere_zero_iff_norm] at hx; simp [hf_eq, hx]
  have hneg : ∀ xBar ∈ frontier (sublevelZero f), minSphereDirDeriv f xBar ≤ 0 := fun xBar _ ↦ by
    rw [hms xBar, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith
      [norm_nonneg xBar]
  have hsl : ENNReal.ofReal 1 ≤ ⨅ xBar ∈ frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs
    := le_iInf₂ fun xBar hxBar ↦ by rw [hfr_eq, mem_sphere_zero_iff_norm] at hxBar; rw [habs, hxBar]
  refine ⟨hf_gamma, ⟨0, by rw [hsub_eq]; simp⟩, hbdry, hneg, hsl, fun z x hz hx hlim ↦ ?_,
    fun ε₀ hε₀ ↦ ?_⟩
  · have hq_eq : ∀ k : ℕ, (f (z k) - f (x k)) / (‖z k - x k‖ : EReal) = (((2 : ℝ)⁻¹ * (‖z k‖ ^ 2 -
      1) / ‖z k - x k‖ : ℝ) : EReal) := fun k ↦ by
      rw [hbdry (x k) (hx k), sub_zero, hf_eq, ← EReal.coe_div]
    simp_rw [hq_eq] at hlim; rw [tendsto_ereal_coe_zero_iff] at hlim; have h1m : Tendsto (fun k ↦
      1 - ‖z k‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ by linarith [show ‖z k‖ < 1 by simpa [hint_eq] using hz k])
        (fun k ↦ ?_) (by simpa using hlim.abs.const_mul 4); have hzk : ‖z k‖ < 1 := by
        simpa [hint_eq] using hz k
      have hxk : ‖x k‖ = 1 := by simpa [hfr_eq] using hx k
      have hdist_le : ‖z k - x k‖ ≤ 2 := (norm_sub_le (z k) (x k)).trans (by linarith)
      have hnzx_pos : 0 < ‖z k - x k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ by
        linarith [heq ▸ hzk]); have hval : 1 - ‖z k‖ ^ 2 = 2 * |(2 : ℝ)⁻¹ * (‖z k‖ ^ 2 - 1) /
        ‖z k - x k‖| * ‖z k - x k‖ := by rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by
        nlinarith [norm_nonneg (z k)]) hnzx_pos.le)]; field_simp [hnzx_pos.ne']; ring
      nlinarith [norm_nonneg (z k), abs_nonneg ((2 : ℝ)⁻¹ * (‖z k‖ ^ 2 - 1) / ‖z k - x k‖)]
    have hnorm_lim : Tendsto (fun k ↦ ‖z k‖) atTop (𝓝 1) := by simpa using (tendsto_const_nhds.sub
      h1m : Tendsto (fun k ↦ 1 - (1 - ‖z k‖)) atTop (𝓝 (1 - 0)))
    have hlim_enn : Tendsto (fun k ↦ ENNReal.ofReal ‖z k‖) atTop (𝓝 (ENNReal.ofReal 1)) :=
      (ENNReal.continuous_ofReal.tendsto 1).comp hnorm_lim; simp_rw [habs]; rw [hlim_enn.liminf_eq]
  · set t : ℝ := min (1 / 2) ε₀; have ht_pos : 0 < t := lt_min (by norm_num) hε₀
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _; have ht_le_ε₀ : t ≤ ε₀ := min_le_right _ _
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]; let z₀ : EuclideanSpace ℝ (Fin 2)
      := WithLp.toLp 2 ![1 - t ^ 2, t]; have hx₀_sq : ‖x₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
    have hz₀_sq : ‖z₀‖ ^ 2 = 1 - t ^ 2 + t ^ 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
    have hdsq : ‖z₀ - x₀‖ ^ 2 = t ^ 4 + t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [z₀, x₀, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; ring
    have hdiff_ge : t ≤ ‖z₀ - x₀‖ := by nlinarith [norm_nonneg (z₀ - x₀), sq_nonneg (t ^ 2)]
    have hsq_lt : ‖z₀‖ ^ 2 < 1 := by
      rw [hz₀_sq]
      nlinarith [mul_lt_mul_of_pos_left (show t ^ 2 < 1 by nlinarith) (sq_pos_of_pos ht_pos)]
    have hz₀_lt1 : ‖z₀‖ < 1 := by nlinarith [norm_nonneg z₀]
    refine ⟨x₀, by rw [hfr_eq, mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg x₀], z₀, ?_, ?_⟩
    · rw [← EReal.coe_neg, hf_eq, EReal.coe_le_coe_iff, hz₀_sq]
      nlinarith [mul_le_mul_of_nonneg_left hdiff_ge hε₀.le, sq_nonneg (t ^ 2)]
    · rw [habs]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz₀_lt1
/-- Failure of for `expMinusOne`: `|inf_{|h| = 1} d^+ expMinusOne(z'_k, h)| → 0`
as `z' → -∞`, and along `z_k = -k - 1` and `x_k = 0`, `(expMinusOne z_k - expMinusOne x_k) / ‖z_k
- x_k‖ → 0`. -/
theorem expMinusOne_not_asymptotic_qualification :
    let z : ℕ → ℝ := fun k ↦ -(k : ℝ) - 1; let x : ℕ → ℝ := fun _ ↦ 0
    (∀ z' : ℕ → ℝ, Tendsto z' atTop atBot → Tendsto (fun k ↦ (minSphereDirDeriv expMinusOne (z'
      k)).abs) atTop (𝓝 0)) ∧ (∀ k, z k ∈ interior (sublevelZero expMinusOne)) ∧ (∀ k, x k ∈
      frontier (sublevelZero expMinusOne)) ∧ Tendsto (fun k ↦ (expMinusOne (z k) - expMinusOne (x
      k)) / (‖z k - x k‖ : EReal)) atTop (𝓝 (0 : EReal)) ∧ Tendsto (fun k ↦ (minSphereDirDeriv
      expMinusOne (z k)).abs) atTop (𝓝 0) ∧ ¬ (∃ τ : ℝ, 0 < τ ∧ ∀ z' x' : ℕ → ℝ, (∀ k, z' k ∈
      interior (sublevelZero expMinusOne)) → (∀ k, x' k ∈ frontier (sublevelZero expMinusOne)) →
      Tendsto (fun k ↦ (expMinusOne (z' k) - expMinusOne (x' k)) / (‖z' k - x' k‖ : EReal)) atTop
      (𝓝 (0 : EReal)) → ENNReal.ofReal τ ≤ Filter.liminf (fun k ↦ (minSphereDirDeriv expMinusOne
      (z' k)).abs) atTop) := by
  intro z x; have hatBot : ∀ z' : ℕ → ℝ, Tendsto z' atTop atBot →
      Tendsto (fun k ↦ (minSphereDirDeriv expMinusOne (z' k)).abs) atTop (𝓝 0) := by
    intro z' hz'; simp_rw [abs_minSphereDirDeriv_expMinusOne]
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp hz')
  have hz_bot : Tendsto z atTop atBot := tendsto_atBot_add_const_right atTop (-1 : ℝ)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hz_int : ∀ k, z k ∈ interior (sublevelZero expMinusOne) := fun k ↦ by
    rw [sublevelZero_expMinusOne, interior_Iic, mem_Iio]; dsimp [z]; linarith
      [Nat.cast_nonneg (α := ℝ) k]
  have hx_fr : ∀ k, x k ∈ frontier (sublevelZero expMinusOne) := fun _ ↦
    frontier_sublevelZero_expMinusOne ▸ mem_singleton 0
  have hlim_q : Tendsto (fun k ↦ (expMinusOne (z k) - expMinusOne (x k)) / (‖z k - x k‖ : EReal))
      atTop (𝓝 (0 : EReal)) := by
    have hq_eq : ∀ k : ℕ, (expMinusOne (z k) - expMinusOne (x k)) / (‖z k - x k‖ : EReal) =
        (((Real.exp (z k) - 1) / ((k : ℝ) + 1) : ℝ) : EReal) := fun k ↦ by
      have hnorm : ‖z k - x k‖ = (k : ℝ) + 1 := by rw [Real.norm_eq_abs]; dsimp only [z, x]; rw
        [sub_zero, abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) k])]; ring
      rw [hnorm]; simp only [expMinusOne_apply, x, Real.exp_zero, sub_self, EReal.coe_zero,
        sub_zero, ← EReal.coe_div]
    simp_rw [hq_eq]; rw [tendsto_ereal_coe_zero_iff, show (fun k : ℕ ↦ (Real.exp (z k) - 1) /
      ((k : ℝ) + 1)) = fun k : ℕ ↦ (Real.exp (z k) - 1) * (1 / ((k : ℝ) + 1)) by ext k; ring]
    simpa using ((Real.tendsto_exp_atBot.comp hz_bot).sub tendsto_const_nhds).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_abs := hatBot z hz_bot; refine ⟨hatBot, hz_int, hx_fr, hlim_q, hlim_abs, fun ⟨τ, hτ,
    hqual⟩ ↦ ?_⟩; have hle := hqual z x hz_int hx_fr hlim_q; rw [hlim_abs.liminf_eq,
    nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle; exact not_lt_of_ge hle hτ

/-- Counterexample confirming necessity of `(sublevelZero f).Nonempty` in Theorem 3.3(i)
(`globalStability_sublevel_of_boundary_slope`): on `X = ℝ`, `f ≡ 1` belongs to `Γ₀(ℝ)` with
`S_f = ∅` and `bdry(S_f) = ∅ ⊆ f⁻¹(0)`, so `(3-9)` holds vacuously (`τ = 1`), yet taking `g = f`
gives `S_f ⊆ S_g`, `Lip(f - g) = 0 < ε`, and `Er(g) = 0`. -/
theorem counterexample_thm_3_3_i_empty_sublevel :
    let f : ℝ → EReal := fun _ ↦ (1 : EReal)
    InGamma0 f ∧ sublevelZero f = ∅ ∧
      (∀ x ∈ frontier (sublevelZero f), f x = 0) ∧
      (ENNReal.ofReal 1 ≤ ⨅ xBar ∈ frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs) ∧
      globalErrorModulus f = 0 ∧
      ¬ (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : ℝ → EReal, InGamma0 g →
          sublevelZero f ⊆ sublevelZero g → HasDiffLipschitzLT f g ε →
          ENNReal.ofReal c ≤ globalErrorModulus g) := by
  intro f
  have hf : InGamma0 f :=
    inGamma0_coe_of_convexOn_continuous (convexOn_const 1 convex_univ) continuous_const
  have hsub : sublevelZero f = ∅ := by
    ext x
    simp [f, mem_sublevelZero_iff]
  have hfr : frontier (sublevelZero f) = ∅ := by
    rw [hsub, frontier_empty]
  have hbdry : ∀ x ∈ frontier (sublevelZero f), f x = 0 := by
    intro x hx
    rw [hfr] at hx
    exact False.elim hx
  have hsl : ENNReal.ofReal 1 ≤
      ⨅ xBar ∈ frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs := by
    rw [hfr]
    simp
  have hmod : globalErrorModulus f = 0 :=
    globalErrorModulus_eq_zero_of_sublevelZero_eq_empty hsub ⟨0, EReal.coe_ne_top 1⟩
  refine ⟨hf, hsub, hbdry, hsl, hmod, ?_⟩
  rintro ⟨c, ε, hc, hε, hstab⟩
  have hlip : HasDiffLipschitzLT f f ε := by
    rw [hasDiffLipschitzLT_iff]
    refine ⟨fun _ ↦ 0, 0, by simpa using hε, LipschitzWith.const 0, fun x ↦ ?_⟩
    simp [f]
  have hle := hstab f hf Subset.rfl hlip
  rw [hmod] at hle
  exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr hc)

/-- Concrete joint-hypothesis non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for Theorem 3.3
and Theorem 3.4: `f(x) = (‖x‖² - 1) / 2` satisfies `f ∈ Γ₀`, `S_f` nonempty, `bdry(S_f) ⊆ f⁻¹(0)`,
`HasGlobalErrorBound f`, `(3-9)` and `(3.20)` with `τ = 1`, and uniform global error-bound
stability under both sublevel-preserving and frontier-zero-preserving perturbations. -/
theorem nonvacuity_global_stability :
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x ↦ halfNormSq x + (-(2 : ℝ)⁻¹ : EReal)
    InGamma0 f ∧ (sublevelZero f).Nonempty ∧
      (∀ x ∈ frontier (sublevelZero f), f x = 0) ∧
      HasGlobalErrorBound f ∧
      (ENNReal.ofReal 1 ≤ ⨅ xBar ∈ frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs) ∧
      (∀ z x : ℕ → EuclideanSpace ℝ (Fin 2),
        (∀ k, z k ∈ interior (sublevelZero f)) → (∀ k, x k ∈ frontier (sublevelZero f)) →
        Tendsto (fun k ↦ (f (z k) - f (x k)) / (‖z k - x k‖ : EReal)) atTop (𝓝 (0 : EReal)) →
        ENNReal.ofReal 1 ≤ Filter.liminf (fun k ↦ (minSphereDirDeriv f (z k)).abs) atTop) ∧
      (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : EuclideanSpace ℝ (Fin 2) → EReal, InGamma0 g →
        sublevelZero f ⊆ sublevelZero g → HasDiffLipschitzLT f g ε →
        ENNReal.ofReal c ≤ globalErrorModulus g) ∧
      (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : EuclideanSpace ℝ (Fin 2) → EReal, InGamma0 g →
        (frontier (sublevelZero f) ∩ {x | g x = 0}).Nonempty → HasDiffLipschitzLT f g ε →
        ENNReal.ofReal c ≤ globalErrorModulus g) := by
  intro f
  obtain ⟨hf, hne, hbdry, hneg, hsl, hqual, _⟩ := counterexample_claim_3_21_at_tau
  have hneg_1 : ∀ xBar ∈ frontier (sublevelZero f), minSphereDirDeriv f xBar ≤ -(1 : EReal) :=
    fun xBar hxBar ↦ le_neg_of_le_zero_of_ofReal_le_abs (hneg xBar hxBar)
      (by simpa using hsl.trans (iInf₂_le xBar hxBar))
  have hglob : HasGlobalErrorBound f :=
    hasGlobalErrorBound_of_boundary_slope_le_neg hf hne hbdry zero_lt_one hneg_1
  have hstab_sub := globalStability_sublevel_of_boundary_slope hf hne hbdry ⟨1, zero_lt_one, hsl⟩
  have h1 : ∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ ≤ (⨅ xBar ∈ frontier (sublevelZero f), (minSphereDirDeriv f xBar).abs) ∧
      ∀ z x : ℕ → EuclideanSpace ℝ (Fin 2),
        (∀ k, z k ∈ interior (sublevelZero f)) → (∀ k, x k ∈ frontier (sublevelZero f)) →
        Tendsto (fun k ↦ (f (z k) - f (x k)) / (‖z k - x k‖ : EReal)) atTop (𝓝 (0 : EReal)) →
        ENNReal.ofReal τ ≤ Filter.liminf (fun k ↦ (minSphereDirDeriv f (z k)).abs) atTop :=
    ⟨1, zero_lt_one, hsl, hqual⟩
  refine ⟨hf, hne, hbdry, hglob, hsl, hqual, hstab_sub, ?_⟩
  exact ((globalStability_frontier_zero_tfae hf hbdry).out 1 2).mp h1

end QualificationCriterion
end Papers.arxiv_2410_03687
