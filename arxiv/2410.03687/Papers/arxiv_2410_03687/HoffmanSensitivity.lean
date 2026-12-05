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

public import Papers.arxiv_2410_03687.HoffmanConstant

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Primal Hoffman Constant Sensitivity Criteria on Banach Spaces

Banach-space global error-bound engine and primal sensitivity criteria for Hoffman's constants
under rank-one data perturbations (`arXiv:2410.03687v1`, Section 4, Theorem 4.1), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03687.hoffmanConst_ge_iInf_activeMinimax`: unperturbed Hoffman constant
  lower bound `\label{4-8a}` for feasible semi-infinite linear systems.
* `Papers.arxiv_2410_03687.hoffmanConst_uniform_bound_iff`: repaired primal equivalence
  (`Perturbation_Version1-1.tex` `\label{th3.5}`) combining `\label{3.32}` with the asymptotic
  qualification condition `\label{3.20}`.
* `Papers.arxiv_2410_03687.hoffmanConst_uniform_bound_of_isCompact_solSet`: compact feasible-set
  variant where `\label{3.32}` alone is equivalent to uniform Hoffman constant stability.

## Source correspondence

Read against `Perturbation_Version1-1.tex` (`arXiv:2410.03687v1`,
Section 4, lines 1160–1187): Theorem 4.1.

## Formalization Notes

* In `\label{th3.5}` (lines 1160–1187), the forward implication `\label{3.32} → \label{4-7a}`
  omits `\label{3.20}` on unbounded feasible sets (and line 1186 writes `inf d^+f ≥ τ` instead of
  `|inf d^+f| ≥ τ`). Adding `\label{3.20}` (`hoffmanConst_uniform_bound_iff`) or compactness of
  `S_{a*, b}` (`hoffmanConst_uniform_bound_of_isCompact_solSet`) restores the equivalence;
  `hoffmanConst_ge_iInf_activeMinimax` also makes explicit the feasibility hypothesis
  `(semiInfSolSet aStar b).Nonempty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03687

open Filter Set Topology Metric VariationalAnalysis
open scoped ENNReal NNReal

private lemma ereal_le_coe_of_forall_pos_le_add_sens {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ (b : EReal) + (ε : EReal)) : a ≤ (b : EReal) := by
  cases a with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 zero_lt_one
    rw [← EReal.coe_add, top_le_iff] at h1
    exact absurd h1 (EReal.coe_ne_top _)
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦
      EReal.coe_le_coe_iff.mp (by simpa using h ε hε)

private lemma ereal_le_neg_of_nonpos_abs_ge {a : EReal} {τ : ℝ} (hnp : a ≤ 0)
    (habs : ENNReal.ofReal τ ≤ a.abs) : a ≤ ((-τ : ℝ) : EReal) := by
  cases a with
  | bot => exact bot_le
  | top => exact absurd hnp (not_le_of_gt (EReal.coe_lt_top 0))
  | coe r =>
    rw [EReal.coe_nonpos] at hnp
    rw [EReal.abs_def, abs_of_nonpos hnp, ENNReal.ofReal_le_ofReal_iff (neg_nonneg.mpr hnp)] at habs
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma ereal_ge_pos_of_pos_abs_ge {a : EReal} {τ : ℝ} (hpos : (0 : EReal) < a)
    (habs : ENNReal.ofReal τ ≤ a.abs) : (τ : EReal) ≤ a := by
  cases a with
  | bot => exact absurd hpos (not_lt_of_ge bot_le)
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_pos] at hpos
    rw [EReal.abs_def, abs_of_pos hpos, ENNReal.ofReal_le_ofReal_iff hpos.le] at habs
    exact EReal.coe_le_coe_iff.mpr habs

private lemma ereal_abs_ge_of_le_neg {a : EReal} {τ : ℝ} (hτ : 0 ≤ τ)
    (hle : a ≤ ((-τ : ℝ) : EReal)) : ENNReal.ofReal τ ≤ a.abs := by
  cases a with
  | bot => exact le_top
  | top => exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  | coe r =>
    rw [EReal.coe_le_coe_iff] at hle; rw [EReal.abs_def, abs_of_nonpos (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Banach-space global error-bound engine and primal Hoffman constant criteria -/

section BanachErrorBoundEngine

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_unit_smul {v : X} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']

private lemma norm_pos_smul_eq {t : ℝ} (ht : 0 ≤ t) {h : X} (hh : ‖h‖ = 1) : ‖t • h‖ = t := by
  rw [norm_smul, hh, mul_one, Real.norm_of_nonneg ht]

private lemma abs_apply_le_norm (uStar : StrongDual ℝ X) (v : X) : |uStar v| ≤ ‖uStar‖ * ‖v‖ := by
  simpa [Real.norm_eq_abs] using uStar.le_opNorm v

private lemma apply_le_norm_of_le_one {uStar : StrongDual ℝ X} (hu : ‖uStar‖ ≤ 1) (v : X) :
    uStar v ≤ ‖v‖ :=
  (le_abs_self _).trans ((abs_apply_le_norm uStar v).trans
    (mul_le_of_le_one_left (norm_nonneg v) hu))

private lemma neg_norm_le_apply_of_le_one {uStar : StrongDual ℝ X} (hu : ‖uStar‖ ≤ 1) (v : X) :
    -‖v‖ ≤ uStar v := by
  have h := apply_le_norm_of_le_one hu (-v); simp only [map_neg, norm_neg] at h; linarith

private lemma exists_dual_unit_eval {v : X} (hv : v ≠ 0) :
    ∃ hStar : StrongDual ℝ X, ‖hStar‖ = 1 ∧ hStar v = ‖v‖ := by
  obtain ⟨hStar, hnorm, heval⟩ := exists_dual_vector ℝ v (norm_pos_iff.mpr hv).ne'
  simp only [RCLike.ofReal_real_eq_id, id_eq] at heval; exact ⟨hStar, hnorm, heval⟩

private lemma exists_scaled_dual {v : X} (hv : v ≠ 0) {η ε : ℝ} (hη : 0 ≤ η) (hε : 0 < ε)
    (hηε : η ≤ ε) : ∃ (hStar uStar : StrongDual ℝ X), ‖hStar‖ = 1 ∧ hStar v = ‖v‖ ∧
      uStar = (η / ε) • hStar ∧ ‖uStar‖ ≤ 1 ∧ ε * uStar v = η * ‖v‖ ∧
      ∀ w : X, ‖w‖ = 1 → -η ≤ ε * uStar w := by
  obtain ⟨hStar, hn, he⟩ := exists_dual_unit_eval hv
  refine ⟨hStar, (η / ε) • hStar, hn, he, rfl, ?_, ?_, fun w hw ↦ ?_⟩
  · rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (div_nonneg hη hε.le)]
    exact (div_le_one hε).mpr hηε
  · simp only [smul_apply, smul_eq_mul, he]; field_simp [hε.ne']
  · have hge := neg_norm_le_apply_of_le_one hn.le w; rw [hw] at hge
    simp only [smul_apply, smul_eq_mul]
    rw [show ε * (η / ε * hStar w) = η * hStar w by field_simp [hε.ne']]; nlinarith

private lemma mem_ball_add_smul {x v : X} {r : ℝ} (hr : 0 < r) (hv : v ≠ 0) :
    x + ((r / 2) / ‖v‖) • v ∈ Metric.ball x r ∧ x + ((r / 2) / ‖v‖) • v ≠ x := by
  have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hs : 0 < (r / 2) / ‖v‖ := div_pos (half_pos hr) hvp
  have hns : ‖((r / 2) / ‖v‖) • v‖ = r / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, div_mul_cancel₀ _ hvp.ne']
  refine ⟨by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hns]; exact half_lt_self hr,
    fun heq ↦ hr.ne' ?_⟩
  have h0 := congrArg (fun z ↦ ‖z - x‖) heq
  rw [add_sub_cancel_left, sub_self, norm_zero, hns] at h0; linarith

private lemma convex_epigraph_coe {φ : X → ℝ} (hconv : ConvexOn ℝ Set.univ φ) :
    Convex ℝ {p : X × ℝ | (φ p.1 : EReal) ≤ (p.2 : EReal)} := by
  intro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a c ha hc hac
  simp only [mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
    smul_eq_mul] at h₁ h₂ ⊢
  exact (hconv.2 trivial trivial ha hc hac).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hc))

omit [NormedSpace ℝ X] in
private lemma frontier_sublevel_val_zero {φ : X → ℝ} (hcont : Continuous φ)
    {z : X} (hz : z ∈ frontier {u : X | φ u ≤ 0}) : φ z = 0 := by
  rw [frontier_eq_closure_inter_closure] at hz
  have hz_cl := (isClosed_le hcont continuous_const).closure_eq ▸ hz.1
  exact le_antisymm hz_cl ((isClosed_le continuous_const hcont).closure_subset_iff.mpr
    (fun _ hw ↦ le_of_not_ge (notMem_ofPred_iff.mp hw)) hz.2)

private lemma globalErrorModulus_le_of_pos_of_minSphereDirDeriv_ge {φ : X → ℝ}
    (hcont : Continuous φ) {z : X} (hz : 0 < φ z) {B : ℝ} (hB : 0 ≤ B)
    (hdir : ((-B : ℝ) : EReal) ≤ minSphereDirDeriv (fun x ↦ (φ x : EReal)) z) :
    globalErrorModulus (fun x ↦ (φ x : EReal)) ≤ ENNReal.ofReal B := by
  set f : X → EReal := fun x ↦ (φ x : EReal); set S : Set X := sublevelZero f
  by_cases hS : S.Nonempty
  · have hS_cl : IsClosed S := (show S = {u : X | φ u ≤ 0} by ext; simp [S, f]) ▸
      isClosed_le hcont continuous_const
    have hd0 : Metric.infEDist z S ≠ 0 := by
      rw [ne_eq, ← Metric.mem_closure_iff_infEDist_zero, hS_cl.closure_eq]
      exact fun h ↦ not_lt_of_ge (EReal.coe_nonpos.mp ((mem_sublevelZero_iff (f := f)).mp h)) hz
    have hbd : ∀ u ∈ S, φ z ≤ B * dist z u := fun u hu ↦ by
      have hu_le : φ u ≤ 0 := EReal.coe_nonpos.mp ((mem_sublevelZero_iff (f := f)).mp hu)
      have huz : u ≠ z := fun h ↦ not_lt_of_ge hu_le (h ▸ hz)
      have hsec := hdir.trans (minSphereDirDeriv_le_secant_norm f z huz)
      simp only [f, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff] at hsec
      rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr huz))] at hsec
      rw [dist_eq_norm, norm_sub_rev]; linarith
    rcases eq_or_lt_of_le hB with rfl | hBp
    · obtain ⟨u₀, hu₀⟩ := hS; linarith [hbd u₀ hu₀]
    refine ((globalErrorModulus_eq_biInf f).symm ▸ iInf₂_le z (EReal.coe_pos.mpr hz)).trans ?_
    rw [ENNReal.div_le_iff hd0 (Metric.infEDist_ne_top hS),
      posPart_eq_ofReal_toReal (f := f) (EReal.coe_ne_top _), EReal.toReal_coe]
    have hBe : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.mpr hBp).ne'
    change ENNReal.ofReal (φ z) ≤ ENNReal.ofReal B * Metric.infEDist z S
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hBe) (.inl ENNReal.ofReal_ne_top)]
    refine le_iInf₂ fun u hu ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (.inl hBe) (.inl ENNReal.ofReal_ne_top), edist_dist,
      mul_comm, ← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (hbd u hu)
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    rw [globalErrorModulus_eq_zero_of_sublevelZero_eq_empty hS ⟨0, EReal.coe_ne_top _⟩]
    exact bot_le

private lemma le_globalErrorModulus_of_minSphereDirDeriv_le [CompleteSpace X] {φ : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) {c : ℝ} (hc : 0 < c)
    (hdir : ∀ x : X, 0 < φ x →
      minSphereDirDeriv (fun z ↦ (φ z : EReal)) x ≤ ((-c : ℝ) : EReal)) :
    ENNReal.ofReal c ≤ globalErrorModulus (fun z ↦ (φ z : EReal)) := by
  set f : X → EReal := fun z ↦ (φ z : EReal); set S : Set X := sublevelZero f
  by_contra! hlt; obtain ⟨d, hd_gt, hd_lt⟩ := exists_between hlt; set τ₀ : ℝ := d.toReal
  have hτ₀_pos : 0 < τ₀ := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hd_gt).ne' (ne_top_of_lt hd_lt)
  have hτ₀_eq : ENNReal.ofReal τ₀ = d := ENNReal.ofReal_toReal (ne_top_of_lt hd_lt)
  have hτ₀_lt_c : τ₀ < c := (ENNReal.ofReal_lt_ofReal_iff hc).mp (hτ₀_eq ▸ hd_lt)
  rw [globalErrorModulus_def] at hd_gt
  obtain ⟨⟨x₀, hx₀_pos⟩, hx₀_lt⟩ := iInf_lt_iff.mp (hτ₀_eq ▸ hd_gt)
  let φPos : X → ℝ := fun z ↦ max (φ z) 0
  obtain ⟨y₀, hy₀_le, hy₀_min⟩ :=
    (hcont.max continuous_const).lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
      ⟨0, by rintro _ ⟨z, rfl⟩; exact le_max_right _ _⟩ hτ₀_pos x₀
  have hy₀_pos : 0 < φ y₀ := by
    by_contra! hy₀_np
    have hy₀_S : y₀ ∈ S := (mem_sublevelZero_iff (f := f)).mpr (EReal.coe_nonpos.mpr hy₀_np)
    have hdist_le : τ₀ * dist x₀ y₀ ≤ φ x₀ := by
      have h1 : φPos y₀ = 0 := max_eq_right hy₀_np
      have h2 : φPos x₀ = φ x₀ := max_eq_left (EReal.coe_pos.mp hx₀_pos).le
      rw [dist_comm]; linarith
    have hd0 : Metric.infEDist x₀ S ≠ 0 := fun hz0 ↦ by
      rw [hz0, div_eq_mul_inv, ENNReal.inv_zero,
        ENNReal.mul_top (posPart_pos_iff.mpr hx₀_pos).ne'] at hx₀_lt
      exact not_top_lt hx₀_lt
    have hmul : ENNReal.ofReal τ₀ * Metric.infEDist x₀ S ≤ posPart f x₀ :=
      (mul_le_mul_of_nonneg_left (Metric.infEDist_le_edist_of_mem hy₀_S) bot_le).trans
        (by rw [edist_dist, ← ENNReal.ofReal_mul hτ₀_pos.le, posPart_eq_ofReal_toReal (f := f)
          (EReal.coe_ne_top _), EReal.toReal_coe]; exact ENNReal.ofReal_le_ofReal hdist_le)
    exact not_le_of_gt hx₀_lt ((ENNReal.le_div_iff_mul_le (.inl hd0)
      (.inl (Metric.infEDist_ne_top ⟨y₀, hy₀_S⟩))).mpr hmul)
  have hge_dir : ((-τ₀ : ℝ) : EReal) ≤ minSphereDirDeriv f y₀ := by
    rw [minSphereDirDeriv_def]; refine le_iInf fun ⟨h, hh⟩ ↦ ?_
    have hh_norm : ‖h‖ = 1 := by simpa using hh
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt continuous_const hcont) y₀ hy₀_pos
    rw [erealDirDeriv_def]; refine le_iInf fun ⟨t, ht⟩ ↦ ?_
    set s : ℝ := min t (r / 2); have hs_pos : 0 < s := lt_min ht (half_pos hr_pos)
    have hs_norm : dist (y₀ + s • h) y₀ = s := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_pos_smul_eq hs_pos.le hh_norm]
    have hys_pos : 0 < φ (y₀ + s • h) := hr_ball (by
      rw [Metric.mem_ball, hs_norm]; exact (min_le_right _ _).trans_lt (half_lt_self hr_pos))
    have hopt := hy₀_min (y₀ + s • h) (fun heq ↦ hs_pos.ne' (by simpa [heq] using hs_norm.symm))
    rw [hs_norm] at hopt
    have hφ_opt : φ y₀ < φ (y₀ + s • h) + τ₀ * s := by
      simpa [φPos, max_eq_left hy₀_pos.le, max_eq_left hys_pos.le] using hopt
    have hsec_s : ((-τ₀ : ℝ) : EReal) ≤ (f (y₀ + s • h) - f y₀) / (s : EReal) := by
      simp only [f, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ hs_pos]
      linarith
    exact hsec_s.trans (secant_ereal_mono (fun _ ↦ EReal.coe_ne_bot _)
      (convex_epigraph_coe hconv) (EReal.coe_ne_top _) h hs_pos (min_le_left t (r / 2)))
  have hle_c := EReal.coe_le_coe_iff.mp (hge_dir.trans (hdir y₀ hy₀_pos)); linarith

private lemma infDist_mul_le_of_frontier_le [CompleteSpace X] {φ : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    (hS_ne : {u : X | φ u ≤ 0}.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hfront : ∀ z ∈ frontier {u : X | φ u ≤ 0},
      minSphereDirDeriv (fun u ↦ (φ u : EReal)) z ≤ ((-τ : ℝ) : EReal))
    {x : X} (hx_pos : 0 < φ x) : τ * Metric.infDist x {u : X | φ u ≤ 0} ≤ φ x := by
  set S : Set X := {u : X | φ u ≤ 0}
  have hS_closed : IsClosed S := isClosed_le hcont continuous_const
  set R : ℝ := Metric.infDist x S
  have hR_pos : 0 < R := (hS_closed.notMem_iff_infDist_pos hS_ne).mp (not_le.mpr hx_pos)
  have hfor_τ' : ∀ τ' : ℝ, 0 < τ' → τ' < τ → τ' * R ≤ φ x := fun τ' hτ'_pos hτ'_lt ↦ by
    have hfor_δ : ∀ δ : ℝ, 0 < δ → δ < 1 → (1 - δ) * (τ' * R) ≤ (1 + δ) * φ x := by
      intro δ hδ_pos hδ_lt1
      obtain ⟨z₀, hz₀_S, _⟩ :=
        (Metric.infDist_lt_iff hS_ne).mp (lt_add_of_pos_right R (sq_pos_of_pos hδ_pos))
      have : IsClosed S := hS_closed
      have hψ_cont : Continuous (fun s : S ↦ ‖x - s.1‖) :=
        (continuous_const.sub continuous_subtype_val).norm
      obtain ⟨⟨z, hz_S⟩, _, hz_min⟩ :=
        hψ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
          ⟨0, by rintro _ ⟨s, rfl⟩; exact norm_nonneg _⟩ hδ_pos ⟨z₀, hz₀_S⟩
      have hz_supp : ∀ s ∈ S, ‖x - z‖ ≤ ‖x - s‖ + δ * ‖s - z‖ := fun s hs ↦ by
        by_cases hsz : s = z; · simp [hsz]
        exact ((hz_min ⟨s, hs⟩ (fun h ↦ hsz (congrArg Subtype.val h))).trans_eq
          (by rw [show dist (⟨s, hs⟩ : S) ⟨z, hz_S⟩ = ‖s - z‖ from dist_eq_norm s z])).le
      have hxz_ge : R ≤ ‖x - z‖ := by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hz_S
      have hz_front : z ∈ frontier S := by
        rw [hS_closed.frontier_eq]; refine ⟨hz_S, fun hz_int ↦ ?_⟩
        obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
        have hxz_pos : 0 < ‖x - z‖ := lt_of_lt_of_le hR_pos hxz_ge
        set α : ℝ := min (1 / 2) ((ρ / 2) / ‖x - z‖)
        have hα_pos : 0 < α := lt_min one_half_pos (div_pos (half_pos hρ_pos) hxz_pos)
        have hα_lt1 : α < 1 := (min_le_left _ _).trans_lt one_half_lt_one
        have hsupp := hz_supp (z + α • (x - z)) (hρ_ball (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hα_pos.le]
          exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) hxz_pos.le).trans_eq
            (div_mul_cancel₀ _ hxz_pos.ne')).trans_lt (half_lt_self hρ_pos)))
        rw [show x - (z + α • (x - z)) = (1 - α) • (x - z) by module,
          show (z + α • (x - z)) - z = α • (x - z) by module, norm_smul, norm_smul,
          Real.norm_of_nonneg (sub_pos.mpr hα_lt1).le, Real.norm_of_nonneg hα_pos.le] at hsupp
        nlinarith [mul_pos hα_pos hxz_pos]
      have hφz_zero : φ z = 0 := frontier_sublevel_val_zero hcont hz_front
      have hdir_lt : minSphereDirDeriv (fun u ↦ (φ u : EReal)) z < ((-τ' : ℝ) : EReal) :=
        (hfront z hz_front).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
      rw [minSphereDirDeriv_def] at hdir_lt; obtain ⟨⟨h, hh⟩, hh_lt⟩ := iInf_lt_iff.mp hdir_lt
      have hh_norm : ‖h‖ = 1 := by simpa using hh
      rw [erealDirDeriv_def] at hh_lt; obtain ⟨⟨t, ht_pos⟩, ht_lt⟩ := iInf_lt_iff.mp hh_lt
      simp only [hφz_zero, EReal.coe_zero, sub_zero, ← EReal.coe_div, EReal.coe_lt_coe_iff] at ht_lt
      have hφ_zth : φ (z + t • h) < -τ' * t := (div_lt_iff₀ ht_pos).mp ht_lt
      set den : ℝ := φ x + τ' * t; have hden_pos : 0 < den := by positivity
      set θ : ℝ := (τ' * t) / den; have hθ_pos : 0 < θ := div_pos (mul_pos hτ'_pos ht_pos) hden_pos
      have h1mθ : 1 - θ = φ x / den := by simp only [θ, den]; field_simp [hden_pos.ne']; ring
      have h1mθ_pos : 0 < 1 - θ := h1mθ ▸ div_pos hx_pos hden_pos
      set w : X := (1 - θ) • (z + t • h) + θ • x
      have hw_S : w ∈ S := by
        have hc := hconv.2 trivial trivial h1mθ_pos.le hθ_pos.le (sub_add_cancel 1 θ)
          (x := z + t • h) (y := x)
        simp only [smul_eq_mul] at hc
        have hcancel : (1 - θ) * (-τ' * t) + θ * φ x = 0 := by rw [h1mθ]; simp only [θ]; ring
        exact hc.trans (by nlinarith)
      have hxw_le : ‖x - w‖ ≤ (1 - θ) * ‖x - z‖ + (1 - θ) * t := by
        rw [show x - w = (1 - θ) • (x - z) - ((1 - θ) * t) • h by dsimp only [w]; module]
        exact (norm_sub_le _ _).trans (by rw [norm_pos_smul_eq (mul_nonneg h1mθ_pos.le ht_pos.le)
          hh_norm, norm_smul, Real.norm_of_nonneg h1mθ_pos.le])
      have hwz_le : ‖w - z‖ ≤ (1 - θ) * t + θ * ‖x - z‖ := by
        rw [show w - z = ((1 - θ) * t) • h + θ • (x - z) by dsimp only [w]; module]
        exact (norm_add_le _ _).trans (by rw [norm_pos_smul_eq (mul_nonneg h1mθ_pos.le ht_pos.le)
          hh_norm, norm_smul, Real.norm_of_nonneg hθ_pos.le])
      have hsupp_w := hz_supp w hw_S
      have hθ_ineq : θ * (1 - δ) * ‖x - z‖ ≤ (1 + δ) * (1 - θ) * t := by nlinarith
      have hθ_mul : (1 - δ) * (τ' * ‖x - z‖) ≤ (1 + δ) * φ x := by
        have hm := mul_le_mul_of_nonneg_right hθ_ineq hden_pos.le
        have hL : θ * (1 - δ) * ‖x - z‖ * den = (1 - δ) * (τ' * ‖x - z‖) * t := by
          simp only [θ]; field_simp [hden_pos.ne']
        have hR : (1 + δ) * (1 - θ) * t * den = (1 + δ) * φ x * t := by
          rw [h1mθ]; field_simp [hden_pos.ne']
        rw [hL, hR] at hm; exact le_of_mul_le_mul_right hm ht_pos
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxz_ge hτ'_pos.le)
        (sub_pos.mpr hδ_lt1).le).trans hθ_mul
    by_contra! hgt'; set δ : ℝ := min (1 / 2) ((τ' * R - φ x) / (2 * (τ' * R + φ x)))
    have hden_pos : 0 < 2 * (τ' * R + φ x) := by positivity
    have hδ_pos : 0 < δ := lt_min one_half_pos (div_pos (sub_pos.mpr hgt') hden_pos)
    have hle := hfor_δ δ hδ_pos ((min_le_left _ _).trans_lt one_half_lt_one)
    have hδ_le := (le_div_iff₀ hden_pos).mp (min_le_right (1 / 2)
      ((τ' * R - φ x) / (2 * (τ' * R + φ x))))
    nlinarith
  by_contra! hgt; set τ' : ℝ := (φ x / R + τ) / 2
  have hle_div : τ' ≤ φ x / R := (le_div_iff₀ hR_pos).mpr (hfor_τ' τ'
    (div_pos (add_pos (div_pos hx_pos hR_pos) hτ) two_pos)
    (by dsimp only [τ']; linarith [(div_lt_iff₀ hR_pos).mpr hgt]))
  dsimp only [τ'] at hle_div; linarith [(div_lt_iff₀ hR_pos).mpr hgt]

private lemma infDist_mul_and_dirDeriv_le_of_frontier_le [CompleteSpace X] {φ : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    (hS_ne : {u : X | φ u ≤ 0}.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (hfront : ∀ z ∈ frontier {u : X | φ u ≤ 0},
      minSphereDirDeriv (fun u ↦ (φ u : EReal)) z ≤ ((-τ : ℝ) : EReal)) :
    (∀ x : X, 0 < φ x → τ * Metric.infDist x {u : X | φ u ≤ 0} ≤ φ x) ∧
      (∀ x : X, 0 < φ x →
        minSphereDirDeriv (fun u ↦ (φ u : EReal)) x ≤ ((-τ : ℝ) : EReal)) := by
  have hbound : ∀ x : X, 0 < φ x → τ * Metric.infDist x {u : X | φ u ≤ 0} ≤ φ x := fun x hx ↦
    infDist_mul_le_of_frontier_le hconv hcont hS_ne hτ hfront hx
  set S : Set X := {u : X | φ u ≤ 0}
  have hS_closed : IsClosed S := isClosed_le hcont continuous_const
  refine ⟨hbound, fun x hx_pos ↦ ?_⟩; have hx_notS : x ∉ S := not_le.mpr hx_pos
  set R : ℝ := Metric.infDist x S
  have hR_pos : 0 < R := (hS_closed.notMem_iff_infDist_pos hS_ne).mp hx_notS
  refine ereal_le_coe_of_forall_pos_le_add_sens fun ε hε ↦ ?_
  set c : ℝ := max (1 / 2) (1 - ε / (2 * τ))
  have hc_pos : 0 < c := lt_of_lt_of_le one_half_pos (le_max_left _ _)
  have hc_lt1 : c < 1 := max_lt one_half_lt_one (sub_lt_self 1 (div_pos hε (by positivity)))
  obtain ⟨u, hu_S, hu_dist⟩ :=
    (Metric.infDist_lt_iff hS_ne).mp
      ((lt_div_iff₀ hc_pos).mpr (mul_lt_of_lt_one_right hR_pos hc_lt1))
  obtain ⟨z, hz_front, _, _, hxz_le⟩ :=
    exists_mem_frontier_and_openSegment_disjoint hS_closed hu_S hx_notS
  have hφz_zero : φ z = 0 := frontier_sublevel_val_zero hcont hz_front
  have hzx_ne : z ≠ x := fun heq ↦ hx_pos.ne' (heq ▸ hφz_zero)
  have hφx_ge : c * τ * ‖x - z‖ < φ x := by
    have h1 : ‖x - z‖ * c < R :=
      (lt_div_iff₀ hc_pos).mp (hxz_le.trans_lt (by simpa [dist_eq_norm] using hu_dist))
    nlinarith [hbound x hx_pos]
  refine (minSphereDirDeriv_le_secant_norm (fun u ↦ (φ u : EReal)) x hzx_ne).trans ?_
  simp only [hφz_zero, EReal.coe_zero, zero_sub, ← EReal.coe_neg, ← EReal.coe_div,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hnorm_pos : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx_ne)
  rw [div_le_iff₀ hnorm_pos, norm_sub_rev]
  have hε_ge : -(c * τ) ≤ -τ + ε := by
    have hm := mul_le_mul_of_nonneg_right (le_max_right (1 / 2) (1 - ε / (2 * τ))) hτ.le
    have hcancel : (1 - ε / (2 * τ)) * τ = τ - ε / 2 := by field_simp [hτ.ne']
    linarith
  have hxz_pos : 0 < ‖x - z‖ := by rw [norm_sub_rev]; exact hnorm_pos
  nlinarith

private lemma frontier_eq_zeroSet_of_exists_frontier_dirDeriv_ne_zero {φ : X → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ)
    {x₀ : X} (hx₀ : x₀ ∈ frontier {u : X | φ u ≤ 0})
    (hne : minSphereDirDeriv (fun u ↦ (φ u : EReal)) x₀ ≠ 0) :
    frontier {u : X | φ u ≤ 0} = {u : X | φ u = 0} := by
  set S : Set X := {u : X | φ u ≤ 0}; have hS_cl : IsClosed S := isClosed_le hcont continuous_const
  refine Subset.antisymm (fun u hu ↦ frontier_sublevel_val_zero hcont hu) fun x₁ hx₁ ↦ ?_
  by_contra hx₁_nf
  have hx₁_int : x₁ ∈ interior S := by
    by_contra hni; exact hx₁_nf (hS_cl.frontier_eq.symm ▸ ⟨le_of_eq hx₁, hni⟩)
  have hx₁_ne : x₁ ≠ x₀ := fun heq ↦ (hS_cl.frontier_eq ▸ hx₀).2 (heq ▸ hx₁_int)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₁_int)
  have hall_nn : ∀ z : X, 0 ≤ φ z := fun z ↦ by
    by_contra! hfz
    have hzn_pos : 0 < ‖z - x₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hfz.ne (heq ▸ hx₁))
    set δ : ℝ := (r / 2) / ‖z - x₁‖; have hδ_pos : 0 < δ := div_pos (half_pos hr_pos) hzn_pos
    have hw_S : φ (x₁ - δ • (z - x₁)) ≤ 0 := hr_ball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ_pos.le, div_mul_cancel₀ _ hzn_pos.ne']; exact half_lt_self hr_pos)
    have h1d_pos : 0 < 1 + δ := by positivity
    have hcomb : (1 / (1 + δ)) • (x₁ - δ • (z - x₁)) + (δ / (1 + δ)) • z = x₁ := by
      rw [show (1 / (1 + δ)) • (x₁ - δ • (z - x₁)) + (δ / (1 + δ)) • z =
        (1 / (1 + δ) + δ / (1 + δ)) • x₁ by module, ← add_div, div_self h1d_pos.ne', one_smul]
    have hconv_ineq := hconv.2 trivial trivial (div_nonneg zero_le_one h1d_pos.le)
      (div_nonneg hδ_pos.le h1d_pos.le) (by rw [← add_div, div_self h1d_pos.ne'])
      (x := x₁ - δ • (z - x₁)) (y := z)
    rw [hcomb, hx₁] at hconv_ineq; simp only [smul_eq_mul] at hconv_ineq
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one h1d_pos.le) hw_S,
      mul_neg_of_pos_of_neg (div_pos hδ_pos h1d_pos) hfz]
  have hφx₀ : φ x₀ = 0 := frontier_sublevel_val_zero hcont hx₀
  have hge0 : (0 : EReal) ≤ minSphereDirDeriv (fun u ↦ (φ u : EReal)) x₀ := by
    rw [minSphereDirDeriv_def]; refine le_iInf fun h ↦ ?_; rw [erealDirDeriv_def]
    refine le_iInf fun ⟨t, ht⟩ ↦ ?_
    simp only [hφx₀, EReal.coe_zero, sub_zero, ← EReal.coe_div, EReal.coe_nonneg]
    exact div_nonneg (hall_nn _) ht.le
  have hle0 : minSphereDirDeriv (fun u ↦ (φ u : EReal)) x₀ ≤ 0 := by
    have hn_pos : 0 < ‖x₁ - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₁_ne)
    set h₀ : X := ‖x₁ - x₀‖⁻¹ • (x₁ - x₀)
    have hstep : x₀ + ‖x₁ - x₀‖ • h₀ = x₁ := by simp [h₀, smul_smul, mul_inv_cancel₀ hn_pos.ne']
    refine (minSphereDirDeriv_le _ x₀ (norm_unit_smul (sub_ne_zero.mpr hx₁_ne))).trans
      ((erealDirDeriv_le_secant _ x₀ h₀ hn_pos).trans ?_)
    have hx₁_val : φ x₁ = 0 := hx₁; simp [hstep, hx₁_val, hφx₀]
  exact hne (le_antisymm hle0 hge0)

private lemma exists_frontier_dirDeriv_bound_of_linearPerturb_bound [CompleteSpace X] [Nontrivial X]
    {φ : X → ℝ} (hcont : Continuous φ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hstab : ∀ xTilde ∈ frontier {u : X | φ u ≤ 0}, ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 →
      ENNReal.ofReal c ≤
        globalErrorModulus (linearPerturb (fun u ↦ (φ u : EReal)) xTilde ε uStar)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ xBar ∈ frontier {u : X | φ u ≤ 0},
      ENNReal.ofReal τ ≤ (minSphereDirDeriv (fun u ↦ (φ u : EReal)) xBar).abs := by
  set f : X → EReal := fun u ↦ (φ u : EReal); set η : ℝ := min ε (c / 6)
  have hη_pos : 0 < η := lt_min hε (by positivity)
  have hη_lt : 4 * η < c := by have : η ≤ c / 6 := min_le_right _ _; linarith
  refine ⟨η / 4, by positivity, fun xBar hxBar ↦ ?_⟩; by_contra! hlt
  have hφxBar : φ xBar = 0 := frontier_sublevel_val_zero hcont hxBar
  have hdir_ne_top : minSphereDirDeriv f xBar ≠ ⊤ := by
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    exact ne_top_of_le_ne_top (by simp [f, ← EReal.coe_sub])
      ((minSphereDirDeriv_le f xBar (norm_unit_smul hv)).trans
        (erealDirDeriv_le_secant f xBar (‖v‖⁻¹ • v) zero_lt_one))
  have hdir_ne_bot : minSphereDirDeriv f xBar ≠ ⊥ := fun hbot ↦ by
    rw [hbot, EReal.abs_bot] at hlt; exact not_top_lt hlt
  set α : ℝ := (minSphereDirDeriv f xBar).toReal
  have hα_eq : minSphereDirDeriv f xBar = (α : EReal) :=
    (EReal.coe_toReal hdir_ne_top hdir_ne_bot).symm
  have hα_abs : |α| < η / 4 := by
    rwa [hα_eq, EReal.abs_def, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt
  have hlow : ∀ x : X, 0 ≤ φ x - α * ‖x - xBar‖ := fun x ↦ by
    by_cases hx : x = xBar; · simp [hx, hφxBar]
    have hsec := hα_eq ▸ minSphereDirDeriv_le_secant_norm f xBar hx
    simp only [f, hφxBar, EReal.coe_zero, sub_zero, ← EReal.coe_div, EReal.coe_le_coe_iff] at hsec
    linarith [(le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).mp hsec]
  have hdir_lt : minSphereDirDeriv f xBar < ((α + η / 4 : ℝ) : EReal) := by
    rw [hα_eq, EReal.coe_lt_coe_iff]; linarith
  rw [minSphereDirDeriv_def] at hdir_lt; obtain ⟨⟨h, hh⟩, hh_lt⟩ := iInf_lt_iff.mp hdir_lt
  have hh_norm : ‖h‖ = 1 := by simpa using hh
  rw [erealDirDeriv_def] at hh_lt; obtain ⟨⟨r, hr_pos⟩, hr_lt⟩ := iInf_lt_iff.mp hh_lt
  simp only [f, hφxBar, EReal.coe_zero, sub_zero, ← EReal.coe_div, EReal.coe_lt_coe_iff] at hr_lt
  let ψ : X → ℝ := fun x ↦ φ x - α * ‖x - xBar‖
  have hψ_start : ψ (xBar + r • h) < (η / 4) * r := by
    dsimp only [ψ]; rw [add_sub_cancel_left, norm_pos_smul_eq hr_pos.le hh_norm]
    linarith [(div_lt_iff₀ hr_pos).mp hr_lt]
  obtain ⟨y, hy_le, hy_min⟩ :=
    (hcont.sub (continuous_const.mul (continuous_id.sub continuous_const).norm)).lowerSemicontinuous
      |>.exists_add_mul_dist_le_and_lt_add_mul_dist ⟨0, by rintro _ ⟨x, rfl⟩; exact hlow x⟩
      (half_pos hη_pos) (xBar + r • h)
  have hψy_le : ψ y + (η / 2) * ‖y - (xBar + r • h)‖ ≤ ψ (xBar + r • h) := by
    simpa [ψ, dist_eq_norm] using hy_le
  have hdist_y : ‖y - (xBar + r • h)‖ < r / 2 := by nlinarith [hlow y, hη_pos]
  have hy_xBar_le : ‖y - xBar‖ < (3 / 2) * r := by
    rw [show y - xBar = (y - (xBar + r • h)) + r • h by abel]; refine (norm_add_le _ _).trans_lt ?_
    rw [norm_pos_smul_eq hr_pos.le hh_norm]; linarith
  obtain ⟨hStar, uStar, hhStar_norm, hhStar_eval, hu_def, hu_norm, _, _⟩ :=
    exists_scaled_dual (v := h) (by rw [← norm_pos_iff, hh_norm]; exact zero_lt_one)
      hη_pos.le hε (min_le_left _ _)
  rw [hh_norm] at hhStar_eval
  let φg : X → ℝ := fun x ↦ φ x + η * hStar (x - xBar)
  have hφg_cont : Continuous φg :=
    hcont.add (continuous_const.mul (hStar.continuous.comp (continuous_id.sub continuous_const)))
  have hlin_eq : linearPerturb f xBar ε uStar = fun x ↦ (φg x : EReal) := by
    ext x; simp only [linearPerturb_apply, f, φg, hu_def, smul_apply, smul_eq_mul, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]; rw [show ε * (η / ε * hStar (x - xBar)) = η * hStar (x - xBar) by
      field_simp [hε.ne']]
  have hφg_y_pos : 0 < φg y := by
    have hop := abs_apply_le_norm hStar (y - (xBar + r • h)); rw [hhStar_norm, one_mul] at hop
    have hst_ge : -(r / 2) < hStar (y - (xBar + r • h)) := by linarith [(abs_le.mp hop).1]
    have heval : hStar (y - xBar) = hStar (y - (xBar + r • h)) + r := by
      rw [show y - xBar = (y - (xBar + r • h)) + r • h by abel, map_add, map_smul, smul_eq_mul,
        hhStar_eval, mul_one]
    have hαy_ge : -((η / 4) * ((3 / 2) * r)) ≤ α * ‖y - xBar‖ := by
      have hab : |α * ‖y - xBar‖| ≤ (η / 4) * ((3 / 2) * r) := by
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul hα_abs.le hy_xBar_le.le (norm_nonneg _) (by positivity)
      linarith [(abs_le.mp hab).1]
    have hlow_y := hlow y; change 0 < φ y + η * hStar (y - xBar); rw [heval]; nlinarith [hη_pos]
  have hdir_g : ((-(4 * η) : ℝ) : EReal) ≤ minSphereDirDeriv (fun x ↦ (φg x : EReal)) y := by
    rw [minSphereDirDeriv_def]; refine le_iInf fun ⟨v, hv⟩ ↦ ?_
    have hv_norm : ‖v‖ = 1 := by simpa using hv
    rw [erealDirDeriv_def]; refine le_iInf fun ⟨t, ht⟩ ↦ ?_
    simp only [← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff]
    have hyv_ne : y + t • v ≠ y := fun heq ↦ by
      have h0 : ‖t • v‖ = 0 := by rw [show t • v = 0 by simpa using congrArg (· - y) heq, norm_zero]
      rw [norm_pos_smul_eq ht.le hv_norm] at h0; exact ht.ne' h0
    have hopt : φ y - α * ‖y - xBar‖ < φ (y + t • v) - α * ‖y + t • v - xBar‖ + (η / 2) * t := by
      simpa [ψ, dist_eq_norm, add_sub_cancel_left, norm_pos_smul_eq ht.le hv_norm] using
        hy_min (y + t • v) hyv_ne
    have hnorm_diff : |‖y + t • v - xBar‖ - ‖y - xBar‖| ≤ t := by
      have h1 := abs_norm_sub_norm_le (y + t • v - xBar) (y - xBar)
      rwa [show (y + t • v - xBar) - (y - xBar) = t • v by abel,
        norm_pos_smul_eq ht.le hv_norm] at h1
    have hα_term : -(η / 4 * t) ≤ α * ‖y + t • v - xBar‖ - α * ‖y - xBar‖ := by
      have hab : |α * (‖y + t • v - xBar‖ - ‖y - xBar‖)| ≤ (η / 4) * t := by
        rw [abs_mul]; exact mul_le_mul hα_abs.le hnorm_diff (abs_nonneg _) (by positivity)
      rw [← mul_sub]; linarith [(abs_le.mp hab).1]
    have hstar_v : -1 ≤ hStar v := by
      have hop := neg_norm_le_apply_of_le_one hhStar_norm.le v; rwa [hv_norm] at hop
    have hlin_v : φg (y + t • v) - φg y = (φ (y + t • v) - φ y) + η * t * hStar v := by
      dsimp only [φg]; rw [show y + t • v - xBar = (y - xBar) + t • v by abel, map_add, map_smul,
        smul_eq_mul]; ring
    have hηt : -(η * t) ≤ η * t * hStar v := by nlinarith [mul_pos hη_pos ht]
    rw [le_div_iff₀ ht, hlin_v]; nlinarith [hη_pos]
  have hmod_le :=
    globalErrorModulus_le_of_pos_of_minSphereDirDeriv_ge hφg_cont hφg_y_pos (by positivity) hdir_g
  have hmod_ge : ENNReal.ofReal c ≤ globalErrorModulus (fun x ↦ (φg x : EReal)) :=
    hlin_eq ▸ hstab xBar hxBar uStar hu_norm
  have hle_c := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hmod_ge.trans hmod_le); linarith

end BanachErrorBoundEngine

/-! ### Primal Hoffman constant bounds and Theorem 4.1 -/

section MainHoffmanTheorems

variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma minSphereDirDeriv_perturbed_le_add {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {ε : ℝ}
    {uStar : StrongDual ℝ X} (hu : ‖uStar‖ ≤ 1) (xTilde x : X) :
    minSphereDirDeriv (semiInfEReal (perturbedDual aStar ε uStar)
        (perturbedRhs b ε uStar xTilde)) x ≤
      minSphereDirDeriv (semiInfEReal aStar b) x + ((|ε| : ℝ) : EReal) := by
  rw [semiInfEReal_perturbed_eq_linearPerturb ha hb]
  have hstep : ∀ M : ℝ, minSphereDirDeriv (semiInfEReal aStar b) x < (M : EReal) →
      minSphereDirDeriv (linearPerturb (semiInfEReal aStar b) xTilde ε uStar) x ≤
        ((M + |ε| : ℝ) : EReal) := fun M hlt ↦ by
    rw [minSphereDirDeriv_def] at hlt ⊢; obtain ⟨⟨h, hh⟩, hh_lt⟩ := iInf_lt_iff.mp hlt
    refine (iInf_le _ ⟨h, hh⟩).trans ?_
    rw [erealDirDeriv_linearPerturb (f := semiInfEReal aStar b) (fun _ ↦ by simp) xTilde ε uStar
      (by simp) h]
    have hbd : ε * uStar h ≤ |ε| := by
      have hop := abs_apply_le_norm uStar h; rw [show ‖h‖ = 1 by simpa using hh, mul_one] at hop
      calc ε * uStar h ≤ |ε * uStar h| := le_abs_self _
        _ = |ε| * |uStar h| := abs_mul ε (uStar h)
        _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left (hop.trans hu) (abs_nonneg ε)
        _ = |ε| := mul_one _
    rw [EReal.coe_add]; exact add_le_add hh_lt.le (EReal.coe_le_coe_iff.mpr hbd)
  cases hmin : minSphereDirDeriv (semiInfEReal aStar b) x with
  | top => rw [EReal.top_add_coe]; exact le_top
  | coe r =>
    refine ereal_le_coe_of_forall_pos_le_add_sens fun δ hδ ↦ ?_
    have hlt : minSphereDirDeriv (semiInfEReal aStar b) x < ((r + δ : ℝ) : EReal) := by
      rw [hmin, EReal.coe_lt_coe_iff]; linarith
    refine (hstep (r + δ) hlt).trans_eq ?_
    rw [← EReal.coe_add (r + |ε|) δ, EReal.coe_eq_coe_iff]; ring
  | bot =>
    rw [EReal.bot_add]
    have hall : ∀ m : ℝ, minSphereDirDeriv
        (linearPerturb (semiInfEReal aStar b) xTilde ε uStar) x ≤ (m : EReal) := fun m ↦ by
      have hle := hstep (m - |ε|) (by rw [hmin]; exact EReal.bot_lt_coe _)
      rwa [sub_add_cancel] at hle
    cases hlin : minSphereDirDeriv (linearPerturb (semiInfEReal aStar b) xTilde ε uStar) x with
    | bot => exact bot_le
    | top => have h0 := hall 0; rw [hlin, top_le_iff] at h0; exact absurd h0 (EReal.coe_ne_top _)
    | coe r => have hlt := hall (r - 1); rw [hlin, EReal.coe_le_coe_iff] at hlt; linarith

private lemma singleton_sol_of_pos_frontier_dirDeriv {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {xBar : X} {τ : ℝ} (hτ : 0 < τ)
    (hmin : ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs)
    (hxBar_f : xBar ∈ frontier (semiInfSolSet aStar b))
    (hxBar_pos : (0 : EReal) < minSphereDirDeriv (semiInfEReal aStar b) xBar) :
    semiInfSolSet aStar b = {xBar} ∧ ∀ x : X, τ * ‖x - xBar‖ ≤ semiInfFun aStar b x := by
  have hxBar_z : semiInfFun aStar b xBar = 0 := frontier_semiInfSolSet_subset_zeroSet ha hb hxBar_f
  have hxBar_S : xBar ∈ semiInfSolSet aStar b :=
    (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).mpr (le_of_eq hxBar_z)
  have hge_dir : (τ : EReal) ≤ minSphereDirDeriv (semiInfEReal aStar b) xBar :=
    ereal_ge_pos_of_pos_abs_ge hxBar_pos (by
      rw [minSphereDirDeriv_semiInfEReal ha hb]
      exact hmin.trans (iInf₂_le _ (mem_activeZeroFamily_iff.mpr ⟨xBar, hxBar_z, rfl⟩)))
  have hfx_ge : ∀ x : X, τ * ‖x - xBar‖ ≤ semiInfFun aStar b x := fun x ↦ by
    by_cases hx : x = xBar; · simp [hx, hxBar_z]
    have hsec := hge_dir.trans (minSphereDirDeriv_le_secant_norm (semiInfEReal aStar b) xBar hx)
    simp only [semiInfEReal_apply, hxBar_z, EReal.coe_zero, sub_zero, ← EReal.coe_div,
      EReal.coe_le_coe_iff] at hsec
    exact (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hx))).mp hsec
  refine ⟨?_, hfx_ge⟩; ext x; refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun hx ↦ hx ▸ hxBar_S⟩
  have hnp : 0 < ‖x - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (mem_singleton_iff.not.mp hne))
  nlinarith [hfx_ge x, (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).mp hx]

private lemma hoffmanConst_ge_of_singleton_bound {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {x₀ : X} {c : ℝ} (hc : 0 ≤ c)
    (hS : semiInfSolSet aStar b = {x₀}) (hge : ∀ x : X, c * ‖x - x₀‖ ≤ semiInfFun aStar b x) :
    ENNReal.ofReal c ≤ hoffmanConst aStar b := by
  rw [hoffmanConst_eq_biInf ha hb]; refine le_iInf₂ fun x hx ↦ ?_
  have hnp : 0 < ‖x - x₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hx (by rw [hS]; exact mem_singleton_iff.mpr heq))
  rw [hS, Metric.infEDist_singleton, edist_dist, dist_eq_norm,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hnp).ne') (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (hge x)

private lemma frontier_minimax_le_neg {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {τ : ℝ}
    (hmin : ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs)
    (hnp : ∀ z ∈ frontier (semiInfSolSet aStar b), minSphereDirDeriv (semiInfEReal aStar b) z ≤ 0) :
    ∀ z ∈ frontier {u : X | semiInfFun aStar b u ≤ 0},
      minSphereDirDeriv (fun u ↦ (semiInfFun aStar b u : EReal)) z ≤ ((-τ : ℝ) : EReal) := by
  intro z hz
  have hz' : z ∈ frontier (semiInfSolSet aStar b) := by
    convert hz using 2; ext u; exact (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb)
  rw [← semiInfEReal_def]
  refine ereal_le_neg_of_nonpos_abs_ge (hnp z hz') ?_
  rw [minSphereDirDeriv_semiInfEReal ha hb]
  exact hmin.trans (iInf₂_le _ (mem_activeZeroFamily_iff.mpr
    ⟨z, frontier_semiInfSolSet_subset_zeroSet ha hb hz', rfl⟩))

/-- Unperturbed Hoffman constant lower bound `\label{4-8a}` (line 1172): for every feasible
semi-infinite linear system (`(semiInfSolSet aStar b).Nonempty`) on a Banach space,
`⨅_{J ∈ J} |inf_{‖h‖ = 1} sup_{t ∈ J} ⟨a*(t), h⟩| ≤ σ(a*, b)`. -/
theorem hoffmanConst_ge_iInf_activeMinimax [CompleteSpace X] {aStar : T → StrongDual ℝ X}
    {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    (hS_ne : (semiInfSolSet aStar b).Nonempty) :
    (⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs) ≤ hoffmanConst aStar b := by
  by_cases hS_univ : semiInfSolSet aStar b = Set.univ
  · rw [hoffmanConst_eq_biInf ha hb, hS_univ]; simp
  obtain ⟨y_in, hy_in⟩ := hS_ne
  obtain ⟨x_out, hx_out⟩ : ∃ x : X, x ∉ semiInfSolSet aStar b := by
    by_contra! hall; exact hS_univ (eq_univ_of_forall hall)
  have : Nontrivial X := ⟨⟨x_out, y_in, fun heq ↦ hx_out (heq ▸ hy_in)⟩⟩
  by_contra! hlt; obtain ⟨d, hd_gt, hd_lt⟩ := exists_between hlt; set τ : ℝ := d.toReal
  have hτ_pos : 0 < τ := ENNReal.toReal_pos (lt_of_le_of_lt bot_le hd_gt).ne' (ne_top_of_lt hd_lt)
  have hτ_eq : ENNReal.ofReal τ = d := ENNReal.ofReal_toReal (ne_top_of_lt hd_lt)
  have hτ_le_inf : ENNReal.ofReal τ ≤
      ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs := hτ_eq ▸ hd_lt.le
  have hS_eq : {u : X | semiInfFun aStar b u ≤ 0} = semiInfSolSet aStar b := by
    ext u; exact (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).symm
  have hτ_le_hoff : ENNReal.ofReal τ ≤ hoffmanConst aStar b := by
    by_cases hpos_pt : ∃ xBar ∈ frontier (semiInfSolSet aStar b),
        (0 : EReal) < minSphereDirDeriv (semiInfEReal aStar b) xBar
    · obtain ⟨xBar, hxBar_f, hxBar_pos⟩ := hpos_pt
      obtain ⟨hsol_sing, hfx_ge_all⟩ :=
        singleton_sol_of_pos_frontier_dirDeriv ha hb hτ_pos hτ_le_inf hxBar_f hxBar_pos
      exact hoffmanConst_ge_of_singleton_bound ha hb hτ_pos.le hsol_sing hfx_ge_all
    · push Not at hpos_pt
      have hbd := (infDist_mul_and_dirDeriv_le_of_frontier_le (convexOn_semiInfFun ha hb)
        (continuous_semiInfFun ha hb) (hS_eq.symm ▸ ⟨y_in, hy_in⟩) hτ_pos
        (frontier_minimax_le_neg ha hb hτ_le_inf hpos_pt)).1
      rw [hoffmanConst_eq_biInf ha hb]; refine le_iInf₂ fun x hx ↦ ?_
      have hx_pos : 0 < semiInfFun aStar b x :=
        lt_of_not_ge ((mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).not.mp hx)
      have hd_ne_top := Metric.infEDist_ne_top (x := x) ⟨y_in, hy_in⟩
      have hd_ne_zero : Metric.infEDist x (semiInfSolSet aStar b) ≠ 0 := by
        rwa [ne_eq, ← Metric.mem_closure_iff_infEDist_zero,
          (isClosed_semiInfSolSet aStar b).closure_eq]
      rw [ENNReal.le_div_iff_mul_le (.inl hd_ne_zero) (.inl hd_ne_top),
        ← ENNReal.ofReal_toReal hd_ne_top, ← ENNReal.ofReal_mul hτ_pos.le]
      exact ENNReal.ofReal_le_ofReal (hS_eq ▸ hbd x hx_pos)
  exact not_le_of_gt hd_gt (hτ_eq ▸ hτ_le_hoff)

private lemma singleton_uniform_bound_of_pos_frontier_dirDeriv
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    {xBar : X} {τ : ℝ} (hτ_pos : 0 < τ)
    (hmin : ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs)
    (hxBar_f : xBar ∈ frontier (semiInfSolSet aStar b))
    (hxBar_pos : (0 : EReal) < minSphereDirDeriv (semiInfEReal aStar b) xBar) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ xTilde ∈ frontier (semiInfSolSet aStar b), ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 →
        ENNReal.ofReal c ≤
          hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde) := by
  obtain ⟨hS_sing, hfx_ge⟩ :=
    singleton_sol_of_pos_frontier_dirDeriv ha hb hτ_pos hmin hxBar_f hxBar_pos
  have hxBar_z : semiInfFun aStar b xBar = 0 := frontier_semiInfSolSet_subset_zeroSet ha hb hxBar_f
  refine ⟨τ / 2, τ / 2, half_pos hτ_pos, half_pos hτ_pos, fun xTilde hxTilde uStar hu ↦ ?_⟩
  have hxT_eq : xTilde = xBar := by
    have hS : xTilde ∈ semiInfSolSet aStar b :=
      (isClosed_semiInfSolSet aStar b).closure_eq ▸ hxTilde.1
    rwa [hS_sing, mem_singleton_iff] at hS
  subst hxT_eq
  have haP := continuous_perturbedDual ha (τ / 2) uStar
  have hbP := continuous_perturbedRhs hb (τ / 2) uStar xTilde
  have hfp_ge : ∀ x : X, (τ / 2) * ‖x - xTilde‖ ≤
      semiInfFun (perturbedDual aStar (τ / 2) uStar)
        (perturbedRhs b (τ / 2) uStar xTilde) x := fun x ↦ by
    rw [semiInfFun_perturbed ha hb]
    nlinarith [hfx_ge x, neg_norm_le_apply_of_le_one hu (x - xTilde)]
  have hSP_sing : semiInfSolSet (perturbedDual aStar (τ / 2) uStar)
      (perturbedRhs b (τ / 2) uStar xTilde) = {xTilde} := by
    ext x; rw [mem_semiInfSolSet_iff_semiInfFun_le_zero haP hbP, mem_singleton_iff]
    refine ⟨fun hx ↦ by_contra fun hne ↦ ?_, fun hx ↦ by
      rw [hx, semiInfFun_perturbed ha hb, sub_self, map_zero, mul_zero, add_zero, hxBar_z]⟩
    nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne), hfp_ge x]
  exact hoffmanConst_ge_of_singleton_bound haP hbP (half_pos hτ_pos).le hSP_sing hfp_ge

private lemma exists_eps_sublevel_dirDeriv_bound {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {τ : ℝ} (hτ_pos : 0 < τ)
    (hmin : ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs)
    (hext_dir : ∀ x : X, 0 < semiInfFun aStar b x →
      minSphereDirDeriv (semiInfEReal aStar b) x ≤ ((-τ : ℝ) : EReal))
    (hasymp : ∀ (z x : ℕ → X), (∀ k, z k ∈ interior (semiInfSolSet aStar b)) →
      (∀ k, x k ∈ frontier (semiInfSolSet aStar b)) →
      Tendsto (fun k ↦ (semiInfFun aStar b (z k) - semiInfFun aStar b (x k)) / ‖z k - x k‖)
        atTop (𝓝 0) →
      ENNReal.ofReal τ ≤ Filter.liminf (fun k ↦
        (activeMinimaxEReal aStar (semiInfActiveSet aStar b (z k))).abs) atTop) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x₀ ∈ frontier (semiInfSolSet aStar b), ∀ z₀ : X,
      -(ε₀ * ‖z₀ - x₀‖) ≤ semiInfFun aStar b z₀ →
        ENNReal.ofReal (τ / 2) ≤ (minSphereDirDeriv (semiInfEReal aStar b) z₀).abs := by
  have hS_cl := isClosed_semiInfSolSet aStar b
  have hfront_sub := frontier_semiInfSolSet_subset_zeroSet ha hb
  by_contra! hno
  choose xk hxk_f zk hzk_ge hzk_lt using fun k : ℕ ↦ hno (1 / ((k : ℝ) + 1)) (by positivity)
  have hhalf_lt : ENNReal.ofReal (τ / 2) < ENNReal.ofReal τ :=
    (ENNReal.ofReal_lt_ofReal_iff hτ_pos).mpr (by linarith)
  have hzk_int : ∀ k : ℕ, zk k ∈ interior (semiInfSolSet aStar b) := fun k ↦ by
    by_cases hpos : 0 < semiInfFun aStar b (zk k)
    · exact absurd (hzk_lt k)
        (not_lt_of_ge (hhalf_lt.le.trans (ereal_abs_ge_of_le_neg hτ_pos.le (hext_dir (zk k) hpos))))
    · push Not at hpos; have hzk_S := (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).mpr hpos
      by_contra hni
      have hzk_f : zk k ∈ frontier (semiInfSolSet aStar b) := hS_cl.frontier_eq.symm ▸ ⟨hzk_S, hni⟩
      have hge_τ : ENNReal.ofReal τ ≤ (minSphereDirDeriv (semiInfEReal aStar b) (zk k)).abs := by
        rw [minSphereDirDeriv_semiInfEReal ha hb]
        exact hmin.trans (iInf₂_le _ (mem_activeZeroFamily_iff.mpr ⟨zk k, hfront_sub hzk_f, rfl⟩))
      exact absurd (hzk_lt k) (not_lt_of_ge (hhalf_lt.le.trans hge_τ))
  have htend : Tendsto
      (fun k ↦ (semiInfFun aStar b (zk k) - semiInfFun aStar b (xk k)) / ‖zk k - xk k‖)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) (Eventually.of_forall fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hzk_le : semiInfFun aStar b (zk k) ≤ 0 :=
      (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).mp (interior_subset (hzk_int k))
    have hnp : 0 < ‖zk k - xk k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
      (hS_cl.frontier_eq ▸ hxk_f k).2 (heq ▸ hzk_int k))
    rw [hfront_sub (hxk_f k), sub_zero, Real.norm_eq_abs,
      abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hzk_le hnp.le), ← neg_div, div_le_iff₀ hnp]
    linarith [hzk_ge k]
  have hlim_le : Filter.liminf
      (fun k ↦ (activeMinimaxEReal aStar (semiInfActiveSet aStar b (zk k))).abs)
      atTop ≤ ENNReal.ofReal (τ / 2) :=
    Filter.liminf_le_of_le (by isBoundedDefault) fun b hb_ev ↦ by
      obtain ⟨k, hk⟩ := hb_ev.exists
      exact hk.trans (by rw [← minSphereDirDeriv_semiInfEReal ha hb]; exact (hzk_lt k).le)
  exact not_le_of_gt hhalf_lt ((hasymp zk xk hzk_int hxk_f htend).trans hlim_le)

private lemma hoffmanConst_uniform_bound_of_cond [CompleteSpace X]
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    (hF_ne : (frontier (semiInfSolSet aStar b)).Nonempty) {τ : ℝ} (hτ_pos : 0 < τ)
    (hmin : ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs)
    (hasymp : ∀ (z x : ℕ → X), (∀ k, z k ∈ interior (semiInfSolSet aStar b)) →
      (∀ k, x k ∈ frontier (semiInfSolSet aStar b)) →
      Tendsto (fun k ↦ (semiInfFun aStar b (z k) - semiInfFun aStar b (x k)) / ‖z k - x k‖)
        atTop (𝓝 0) →
      ENNReal.ofReal τ ≤ Filter.liminf (fun k ↦
        (activeMinimaxEReal aStar (semiInfActiveSet aStar b (z k))).abs) atTop) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ xTilde ∈ frontier (semiInfSolSet aStar b), ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 →
        ENNReal.ofReal c ≤
          hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde) := by
  have hS_eq : {u : X | semiInfFun aStar b u ≤ 0} = semiInfSolSet aStar b := by
    ext u; exact (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).symm
  have hS_ne : (semiInfSolSet aStar b).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hF_ne; exact ⟨x₀, (isClosed_semiInfSolSet aStar b).closure_eq ▸ hx₀.1⟩
  have hfront_sub := frontier_semiInfSolSet_subset_zeroSet ha hb
  by_cases hpos_pt : ∃ xBar ∈ frontier (semiInfSolSet aStar b),
      (0 : EReal) < minSphereDirDeriv (semiInfEReal aStar b) xBar
  · obtain ⟨xBar, hxBar_f, hxBar_pos⟩ := hpos_pt
    exact singleton_uniform_bound_of_pos_frontier_dirDeriv ha hb hτ_pos hmin hxBar_f hxBar_pos
  · push Not at hpos_pt
    have hext_dir0 := (infDist_mul_and_dirDeriv_le_of_frontier_le (convexOn_semiInfFun ha hb)
      (continuous_semiInfFun ha hb) (hS_eq.symm ▸ hS_ne) hτ_pos
      (frontier_minimax_le_neg ha hb hmin hpos_pt)).2
    have hext_dir : ∀ x : X, 0 < semiInfFun aStar b x →
        minSphereDirDeriv (semiInfEReal aStar b) x ≤ ((-τ : ℝ) : EReal) := fun x hx ↦ by
      rw [semiInfEReal_def]; exact hext_dir0 x hx
    obtain ⟨ε₀, hε₀_pos, hε₀_bound⟩ :=
      exists_eps_sublevel_dirDeriv_bound ha hb hτ_pos hmin hext_dir hasymp
    set ε : ℝ := min (ε₀ / 2) (τ / 4)
    have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (by positivity)
    have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (half_le_self hε₀_pos.le)
    have hε_le_τ4 : ε ≤ τ / 4 := min_le_right _ _
    refine ⟨τ / 4, ε, by positivity, hε_pos, fun xTilde hxTilde uStar hu ↦ ?_⟩
    have haP := continuous_perturbedDual ha ε uStar
    have hbP := continuous_perturbedRhs hb ε uStar xTilde
    rw [hoffmanConst_eq_globalErrorModulus haP hbP, semiInfEReal_def]
    refine le_globalErrorModulus_of_minSphereDirDeriv_le (c := τ / 4)
      (convexOn_semiInfFun haP hbP) (continuous_semiInfFun haP hbP) (by positivity)
      fun x hx_pos ↦ ?_
    rw [← semiInfEReal_def]
    have hu_le : uStar (x - xTilde) ≤ ‖x - xTilde‖ := apply_le_norm_of_le_one hu (x - xTilde)
    have hx_ge : -(ε₀ * ‖x - xTilde‖) ≤ semiInfFun aStar b x := by
      rw [semiInfFun_perturbed ha hb] at hx_pos; nlinarith [norm_nonneg (x - xTilde)]
    have hdir_abs := hε₀_bound xTilde hxTilde x hx_ge
    have hdir_nonpos : minSphereDirDeriv (semiInfEReal aStar b) x ≤ 0 := by
      by_contra! hdir_pos; have hge_half := ereal_ge_pos_of_pos_abs_ge hdir_pos hdir_abs
      by_cases hxxT : x = xTilde
      · exact not_lt_of_ge (hpos_pt xTilde hxTilde) (hxxT ▸ hdir_pos)
      have hnp : 0 < ‖x - xTilde‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxxT)
      have hsec :=
        hge_half.trans (minSphereDirDeriv_le_secant_norm (semiInfEReal aStar b) x (Ne.symm hxxT))
      simp only [semiInfEReal_apply, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff] at hsec
      rw [hfront_sub hxTilde, zero_sub, norm_sub_rev, le_div_iff₀ hnp] at hsec
      rw [semiInfFun_perturbed ha hb] at hx_pos; nlinarith
    have hdir_le_neg := ereal_le_neg_of_nonpos_abs_ge hdir_nonpos hdir_abs
    refine (minSphereDirDeriv_perturbed_le_add ha hb hu xTilde x).trans
      ((add_le_add hdir_le_neg (le_refl ((|ε| : ℝ) : EReal))).trans ?_)
    rw [abs_of_pos hε_pos, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

private lemma cond_of_hoffmanConst_uniform_bound [CompleteSpace X] [Nontrivial X]
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    (hF_ne : (frontier (semiInfSolSet aStar b)).Nonempty) {c ε : ℝ} (hc_pos : 0 < c)
    (hε_pos : 0 < ε) (hstab : ∀ xTilde ∈ frontier (semiInfSolSet aStar b),
      ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 →
      ENNReal.ofReal c ≤
        hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde)) :
    ∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs ∧
      ∀ (z x : ℕ → X), (∀ k, z k ∈ interior (semiInfSolSet aStar b)) →
        (∀ k, x k ∈ frontier (semiInfSolSet aStar b)) →
        Tendsto (fun k ↦ (semiInfFun aStar b (z k) - semiInfFun aStar b (x k)) / ‖z k - x k‖)
          atTop (𝓝 0) →
        ENNReal.ofReal τ ≤ Filter.liminf (fun k ↦
          (activeMinimaxEReal aStar (semiInfActiveSet aStar b (z k))).abs) atTop := by
  have hS_eq : {u : X | semiInfFun aStar b u ≤ 0} = semiInfSolSet aStar b := by
    ext u; exact (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).symm
  have hS_cl := isClosed_semiInfSolSet aStar b
  have hfront_sub := frontier_semiInfSolSet_subset_zeroSet ha hb
  have hstab_lin : ∀ xTilde ∈ frontier {u : X | semiInfFun aStar b u ≤ 0},
      ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 → ENNReal.ofReal c ≤
        globalErrorModulus
          (linearPerturb (fun u ↦ (semiInfFun aStar b u : EReal)) xTilde ε uStar) := by
    intro xTilde hxTilde uStar hu; rw [hS_eq] at hxTilde; have h := hstab xTilde hxTilde uStar hu
    rw [← semiInfEReal_def]
    rwa [hoffmanConst_eq_globalErrorModulus (continuous_perturbedDual ha ε uStar)
      (continuous_perturbedRhs hb ε uStar xTilde),
      semiInfEReal_perturbed_eq_linearPerturb ha hb] at h
  obtain ⟨τ₁, hτ₁_pos, hτ₁_front⟩ := exists_frontier_dirDeriv_bound_of_linearPerturb_bound
    (continuous_semiInfFun ha hb) hc_pos hε_pos hstab_lin
  obtain ⟨x₀, hx₀⟩ := hF_ne
  have hne0 : minSphereDirDeriv (semiInfEReal aStar b) x₀ ≠ 0 := fun h0 ↦ by
    have hle := hτ₁_front x₀ (hS_eq.symm ▸ hx₀)
    rw [semiInfEReal_def] at h0
    rw [h0, EReal.abs_zero] at hle; exact not_le_of_gt (ENNReal.ofReal_pos.mpr hτ₁_pos) hle
  have hfront_eq : frontier (semiInfSolSet aStar b) = {u : X | semiInfFun aStar b u = 0} := by
    rw [← hS_eq]; exact frontier_eq_zeroSet_of_exists_frontier_dirDeriv_ne_zero
      (convexOn_semiInfFun ha hb) (continuous_semiInfFun ha hb) (hS_eq.symm ▸ hx₀)
      (by rwa [← semiInfEReal_def])
  set η : ℝ := min ε (c / 3); have hη_pos : 0 < η := lt_min hε_pos (by positivity)
  set τ : ℝ := min τ₁ (η / 2); have hτ_pos : 0 < τ := lt_min hτ₁_pos (half_pos hη_pos)
  refine ⟨τ, hτ_pos, ?_, ?_⟩
  · refine le_iInf₂ fun J hJ ↦ ?_; obtain ⟨x, hx_z, rfl⟩ := mem_activeZeroFamily_iff.mp hJ
    rw [← minSphereDirDeriv_semiInfEReal ha hb, semiInfEReal_def]
    exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
      (hτ₁_front x (hS_eq.symm ▸ (hfront_eq.symm ▸ hx_z)))
  · intro z x hz_int hx_f htend; by_contra! hlt
    have hfreq : ∃ᶠ k in atTop,
        (activeMinimaxEReal aStar (semiInfActiveSet aStar b (z k))).abs < ENNReal.ofReal τ :=
      Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hev_ratio : ∀ᶠ k in atTop,
        -(η / 2) < (semiInfFun aStar b (z k) - semiInfFun aStar b (x k)) / ‖z k - x k‖ := by
      filter_upwards [htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hη_pos))] with k hk
      rw [Real.dist_eq, sub_zero] at hk; exact (abs_lt.mp hk).1
    obtain ⟨k, hratio_k, hdir_k⟩ := (hev_ratio.and_frequently hfreq).exists
    have hzx_ne : z k ≠ x k := fun heq ↦ (hS_cl.frontier_eq ▸ hx_f k).2 (heq ▸ hz_int k)
    have hnorm_pos : 0 < ‖z k - x k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx_ne)
    obtain ⟨_, uStar, _, _, _, hu_norm, hu_eval, hu_ge⟩ :=
      exists_scaled_dual (sub_ne_zero.mpr hzx_ne) hη_pos.le hε_pos (min_le_left _ _)
    have haP := continuous_perturbedDual ha ε uStar
    have hbP := continuous_perturbedRhs hb ε uStar (x k)
    have hfP_zk_pos : 0 < semiInfFun (perturbedDual aStar ε uStar)
        (perturbedRhs b ε uStar (x k)) (z k) := by
      rw [semiInfFun_perturbed ha hb, hu_eval]
      rw [hfront_sub (hx_f k), sub_zero, lt_div_iff₀ hnorm_pos] at hratio_k; nlinarith
    have hdir_zk_ge : ((-τ : ℝ) : EReal) ≤ minSphereDirDeriv (semiInfEReal aStar b) (z k) := by
      rw [minSphereDirDeriv_semiInfEReal ha hb]
      cases h : activeMinimaxEReal aStar (semiInfActiveSet aStar b (z k)) with
      | bot => rw [h, EReal.abs_bot] at hdir_k; exact absurd hdir_k (not_lt_of_ge le_top)
      | top => exact le_top
      | coe r =>
        rw [h, EReal.abs_def, ENNReal.ofReal_lt_ofReal_iff hτ_pos] at hdir_k
        exact EReal.coe_le_coe_iff.mpr (abs_lt.mp hdir_k).1.le
    have hdir_g_ge : ((-(τ + η) : ℝ) : EReal) ≤ minSphereDirDeriv (semiInfEReal
        (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar (x k))) (z k) := by
      rw [semiInfEReal_perturbed_eq_linearPerturb ha hb, minSphereDirDeriv_def]
      refine le_iInf fun h ↦ ?_
      rw [erealDirDeriv_linearPerturb (f := semiInfEReal aStar b)
        (fun w ↦ by rw [semiInfEReal_apply]; exact EReal.coe_ne_bot _)
        (x k) ε uStar (by rw [semiInfEReal_apply]; exact EReal.coe_ne_top _) h.1]
      rw [show ((-(τ + η) : ℝ) : EReal) = ((-τ : ℝ) : EReal) + ((-η : ℝ) : EReal) by
        rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; ring]
      exact add_le_add (hdir_zk_ge.trans (minSphereDirDeriv_le _ (z k) (by simp)))
        (EReal.coe_le_coe_iff.mpr (hu_ge h.1 (by simp)))
    have hmod_le : hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar (x k)) ≤
        ENNReal.ofReal (τ + η) := by
      rw [hoffmanConst_eq_globalErrorModulus haP hbP, semiInfEReal_def]
      exact globalErrorModulus_le_of_pos_of_minSphereDirDeriv_ge (B := τ + η)
        (continuous_semiInfFun haP hbP) hfP_zk_pos (by positivity)
        (by rwa [← semiInfEReal_def])
    have hle_c := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      ((hstab (x k) (hx_f k) uStar hu_norm).trans hmod_le)
    have hτ_le : τ ≤ η / 2 := min_le_right _ _; have hη_le : η ≤ c / 3 := min_le_right _ _; linarith

/-- Primal characterization of uniform Hoffman constant bounds under rank-one data perturbations
`\label{4-7a}` (repaired `\label{th3.5}` incorporating `\label{3.20}`). -/
theorem hoffmanConst_uniform_bound_iff [CompleteSpace X]
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    (hF_ne : (frontier (semiInfSolSet aStar b)).Nonempty) :
    (∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs ∧
      ∀ (z x : ℕ → X), (∀ k, z k ∈ interior (semiInfSolSet aStar b)) →
        (∀ k, x k ∈ frontier (semiInfSolSet aStar b)) →
        Tendsto (fun k ↦ (semiInfFun aStar b (z k) - semiInfFun aStar b (x k)) / ‖z k - x k‖)
          atTop (𝓝 0) →
        ENNReal.ofReal τ ≤
          Filter.liminf (fun k ↦ (activeMinimaxEReal aStar (semiInfActiveSet aStar b (z k))).abs)
            atTop) ↔
    (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ xTilde ∈ frontier (semiInfSolSet aStar b), ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 →
        ENNReal.ofReal c ≤
          hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde)) := by
  have : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    obtain ⟨x, hx⟩ := hF_ne
    have hempty : frontier (semiInfSolSet aStar b) = ∅ :=
      Subsingleton.set_cases (p := fun S : Set X ↦ frontier S = ∅) frontier_empty frontier_univ _
    exact absurd hx (by rw [hempty]; exact notMem_empty x)
  exact ⟨fun ⟨_, hτ_pos, hmin, hasymp⟩ ↦
      hoffmanConst_uniform_bound_of_cond ha hb hF_ne hτ_pos hmin hasymp,
    fun ⟨_, _, hc_pos, hε_pos, hstab⟩ ↦
      cond_of_hoffmanConst_uniform_bound ha hb hF_ne hc_pos hε_pos hstab⟩

/-- Compact feasible-set sufficiency for `\label{th3.5}`: whenever `S_{a*, b}` is compact and
nonempty on a Banach space, `\label{3.32}` alone is equivalent to uniform Hoffman constant
stability under perturbations `\label{4-7a}`. -/
theorem hoffmanConst_uniform_bound_of_isCompact_solSet [CompleteSpace X]
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    (hS_comp : IsCompact (semiInfSolSet aStar b)) (hS_ne : (semiInfSolSet aStar b).Nonempty) :
    (∃ τ : ℝ, 0 < τ ∧
      ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs) ↔
    (∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧
      ∀ xTilde ∈ frontier (semiInfSolSet aStar b), ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 →
        ENNReal.ofReal c ≤
          hoffmanConst (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde)) := by
  rcases subsingleton_or_nontrivial X with hsub | _
  · have hempty : frontier (semiInfSolSet aStar b) = ∅ :=
      Subsingleton.set_cases (p := fun S : Set X ↦ frontier S = ∅) frontier_empty frontier_univ _
    have hsph : IsEmpty (Metric.sphere (0 : X) 1) :=
      ⟨fun ⟨h, hh⟩ ↦ by simp [Subsingleton.elim h 0] at hh⟩
    refine ⟨fun _ ↦ ⟨1, 1, zero_lt_one, zero_lt_one, fun _ hx _ _ ↦
        False.elim (by rw [hempty] at hx; exact hx)⟩,
      fun _ ↦ ⟨1, zero_lt_one, le_iInf₂ fun J _ ↦ ?_⟩⟩
    rw [activeMinimaxEReal_def, iInf_of_empty, EReal.abs_top]; exact le_top
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : X) |>.mp hS_comp.isBounded
  have hF_ne : (frontier (semiInfSolSet aStar b)).Nonempty := by
    obtain ⟨y_in, hy_in⟩ := hS_ne; obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hx_out : ((max R 0 + 1) / ‖v‖) • v ∉ semiInfSolSet aStar b := fun hmem ↦ by
      have hm := hR hmem; rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg (by positivity) hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
        at hm
      linarith [le_max_left R 0]
    exact ⟨_, (exists_mem_frontier_and_openSegment_disjoint
      (isClosed_semiInfSolSet aStar b) hy_in hx_out).choose_spec.1⟩
  rw [← hoffmanConst_uniform_bound_iff ha hb hF_ne]
  refine ⟨?_, fun ⟨τ, hτ, hmin, _⟩ ↦ ⟨τ, hτ, hmin⟩⟩
  rintro ⟨τ, hτ, hmin⟩; refine ⟨τ, hτ, hmin, fun z x hz_int hx_f htend ↦ ?_⟩
  have hfront_sub := frontier_semiInfSolSet_subset_zeroSet ha hb
  by_contra! hlt; obtain ⟨d, hd_gt, hd_lt⟩ := exists_between hlt
  have hdt : d ≠ ⊤ := ne_top_of_lt (hd_lt.trans_le le_top); set τ' : ℝ := d.toReal
  have hτ'_lt : τ' < τ := (ENNReal.ofReal_lt_ofReal_iff hτ).mp (ENNReal.ofReal_toReal hdt ▸ hd_lt)
  obtain ⟨ψ, hψ_mono, hψ_lt⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hd_gt)
  obtain ⟨zBar, _, θ, hθ_mono, hzBar_lim⟩ :=
    hS_comp.tendsto_subseq (fun k ↦ interior_subset (hz_int (ψ k)))
  have hφ_tend0 : Tendsto (fun k ↦ semiInfFun aStar b (z k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ (2 * max R 0) * |(semiInfFun aStar b (z k) -
      semiInfFun aStar b (x k)) / ‖z k - x k‖|) (fun k ↦ ?_)
      (by simpa using (htend.abs).const_mul (2 * max R 0))
    have h1 := hR (interior_subset (hz_int k))
    have h2 := hR ((isClosed_semiInfSolSet aStar b).closure_eq ▸ (hx_f k).1)
    rw [Metric.mem_closedBall, dist_zero_right] at h1 h2
    have hnp : 0 < ‖z k - x k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦
      ((isClosed_semiInfSolSet aStar b).frontier_eq ▸ hx_f k).2 (heq ▸ hz_int k))
    rw [Real.norm_eq_abs, hfront_sub (hx_f k), sub_zero, abs_div, abs_of_pos hnp]
    have hzx_le : ‖z k - x k‖ ≤ 2 * max R 0 := by
      have hsub := norm_sub_le (z k) (x k); linarith [le_max_left R 0]
    have hmul :=
      mul_le_mul_of_nonneg_right hzx_le (div_nonneg (abs_nonneg (semiInfFun aStar b (z k))) hnp.le)
    rwa [mul_div_cancel₀ _ hnp.ne'] at hmul
  have hφ_zBar : semiInfFun aStar b zBar = 0 :=
    tendsto_nhds_unique (((continuous_semiInfFun ha hb).continuousAt.tendsto).comp hzBar_lim)
      (hφ_tend0.comp (hψ_mono.comp hθ_mono).tendsto_atTop)
  have hdir_zBar_neg :
      activeMinimaxEReal aStar (semiInfActiveSet aStar b zBar) ≤ ((-τ : ℝ) : EReal) := by
    rw [← minSphereDirDeriv_semiInfEReal ha hb]; refine ereal_le_neg_of_nonpos_abs_ge ?_ ?_
    swap
    · rw [minSphereDirDeriv_semiInfEReal ha hb]
      exact hmin.trans (iInf₂_le _ (mem_activeZeroFamily_iff.mpr ⟨zBar, hφ_zBar, rfl⟩))
    by_contra! hpos
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hz_int 0))
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    have hne : ∃ w ∈ semiInfSolSet aStar b, w ≠ zBar := by
      by_cases h0 : z 0 = zBar
      · exact ⟨_, hr_ball (mem_ball_add_smul hr_pos hv).1, h0 ▸ (mem_ball_add_smul hr_pos hv).2⟩
      · exact ⟨z 0, interior_subset (hz_int 0), h0⟩
    obtain ⟨w, hw_S, hw_ne⟩ := hne
    have hsec := hpos.trans_le (minSphereDirDeriv_le_secant_norm (semiInfEReal aStar b) zBar hw_ne)
    simp only [semiInfEReal_apply, hφ_zBar, EReal.coe_zero, sub_zero, ← EReal.coe_div,
      EReal.coe_pos] at hsec
    exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      ((mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).mp hw_S) (norm_nonneg _)) hsec
  set η : ℝ := (τ - τ') / 2
  have hτ_sub_nn : 0 ≤ τ - η := by have := ENNReal.toReal_nonneg (a := d); dsimp only [η]; linarith
  have hdir_lt_neg : activeMinimaxEReal aStar (semiInfActiveSet aStar b zBar) <
      ((-(τ - η) : ℝ) : EReal) :=
    hdir_zBar_neg.trans_lt (EReal.coe_lt_coe_iff.mpr (by dsimp only [η]; linarith))
  rw [activeMinimaxEReal_def] at hdir_lt_neg; obtain ⟨⟨h, hh⟩, hh_lt⟩ := iInf_lt_iff.mp hdir_lt_neg
  have hU_open : IsOpen {t : T | aStar t h < -(τ - η)} :=
    isOpen_lt ((ContinuousLinearMap.apply ℝ ℝ h).continuous.comp ha) continuous_const
  have hJU : semiInfActiveSet aStar b zBar ⊆ {t : T | aStar t h < -(τ - η)} := fun t ht ↦
    EReal.coe_lt_coe_iff.mp ((le_iSup (fun s : semiInfActiveSet aStar b zBar ↦
      (aStar s.1 h : EReal)) ⟨t, ht⟩).trans_lt hh_lt)
  obtain ⟨m, hm⟩ := (hzBar_lim.eventually
    (eventually_semiInfActiveSet_subset_of_isOpen ha hb zBar hU_open hJU)).exists
  have hmin_le : activeMinimaxEReal aStar (semiInfActiveSet aStar b (z (ψ (θ m)))) ≤
      ((-(τ - η) : ℝ) : EReal) := by
    rw [activeMinimaxEReal_def]
    exact (iInf_le _ ⟨h, hh⟩).trans (iSup_le fun t ↦ EReal.coe_le_coe_iff.mpr (hm t.2).le)
  have hd_le : d ≤ ENNReal.ofReal (τ - η) :=
    ENNReal.ofReal_toReal hdt ▸ ENNReal.ofReal_le_ofReal (by dsimp only [τ', η]; linarith)
  exact not_lt_of_ge (hd_le.trans (ereal_abs_ge_of_le_neg hτ_sub_nn hmin_le)) (hψ_lt (θ m))

end MainHoffmanTheorems

end Papers.arxiv_2410_03687
