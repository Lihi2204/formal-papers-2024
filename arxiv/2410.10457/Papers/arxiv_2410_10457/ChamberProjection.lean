module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457 (v1), https://arxiv.org/abs/2410.10457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10457.TruncatedSchemeError

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultiIto

/-!
# Closed Weyl Chamber Projection and Coefficient Extension (`arXiv:2410.10457`)

This module constructs the nearest-point projection onto the closed Weyl chamber
$\overline{\mathbb{W}} = \{x \in \mathbb{R}^d \mid \langle \alpha, x \rangle \ge 0,\
\forall \alpha \in R_+\}$ (`chamberProj`) and the projected coefficients `(bProj, sigmaProj)`
extending `(b, σ)` from $\mathbb{W}$ to $\mathbb{R}^d$ while preserving Assumption 1 (`Assump1`),
upgrading `HolderHalf` (which holds on $\mathbb{W}$ per Eq. (37)) to global $1/2$-Hölder
continuity in time on $\mathbb{R}^d$ (matching Assumption 3.1(iii)), preserving `pStar` from below,
and keeping any `IsRadialDunklSolution` for `(b, σ)` a solution for `(bProj, sigmaProj)`.
-/

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set Finset EuclideanRootSystem
  TauCeti TauCeti.Probability

namespace Papers.arxiv_2410_10457

public section

variable {d r : ℕ}

/-! ### Section 1: Closed Weyl Chamber and Nearest-Point Projection -/

/-- The closed Weyl chamber $\overline{\mathbb{W}} =
\{x \in \mathbb{R}^d \mid \forall \alpha \in R_+, 0 \le \langle \alpha, x \rangle\}$. -/
def closedWeylChamber (Rpos : Finset (EuclideanSpace ℝ (Fin d))) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ α ∈ Rpos, 0 ≤ ⟪α, x⟫_ℝ}

/-- Unfolding characterization of `closedWeylChamber`. -/
lemma mem_closedWeylChamber_iff {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedWeylChamber Rpos ↔ ∀ α ∈ Rpos, 0 ≤ ⟪α, x⟫_ℝ := by rfl

/-- The open Weyl chamber is contained in the closed Weyl chamber. -/
lemma openWeylChamber_subset_closedWeylChamber (Rpos : Finset (EuclideanSpace ℝ (Fin d))) :
    openWeylChamber Rpos ⊆ closedWeylChamber Rpos := fun _ hx α hα ↦
  ((mem_openWeylChamber_iff.mp hx) α hα).le

/-- `closedWeylChamber Rpos` is closed in `EuclideanSpace ℝ (Fin d)`. -/
lemma isClosed_closedWeylChamber (Rpos : Finset (EuclideanSpace ℝ (Fin d))) :
    IsClosed (closedWeylChamber Rpos) := by
  have heq : closedWeylChamber Rpos =
      ⋂ α ∈ Rpos, {x : EuclideanSpace ℝ (Fin d) | 0 ≤ ⟪α, x⟫_ℝ} := by
    ext x; simp [closedWeylChamber]
  rw [heq]
  exact isClosed_biInter fun α _ ↦
    isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- `closedWeylChamber Rpos` is convex. -/
lemma convex_closedWeylChamber (Rpos : Finset (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (closedWeylChamber Rpos) := by
  intro x hx y hy a b ha hb _ α hα
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hx α hα)) (mul_nonneg hb (hy α hα))

private lemma exists_min_dist_closedWeylChamber
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ openWeylChamber Rpos) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ p ∈ closedWeylChamber Rpos, ∀ y ∈ closedWeylChamber Rpos, ‖x - p‖ ≤ ‖x - y‖ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    closedWeylChamber Rpos ∩ Metric.closedBall x ‖x - ξ‖
  have hS_comp : IsCompact S :=
    (isCompact_closedBall x ‖x - ξ‖).inter_left (isClosed_closedWeylChamber Rpos)
  have hξS : ξ ∈ S := ⟨openWeylChamber_subset_closedWeylChamber Rpos hξ,
    by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]⟩
  have hcont : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖) S :=
    (continuous_const.sub continuous_id).norm.continuousOn
  obtain ⟨p, hpS, hp_min⟩ := hS_comp.exists_isMinOn ⟨ξ, hξS⟩ hcont
  refine ⟨p, hpS.1, fun y hy ↦ ?_⟩
  by_cases hyb : y ∈ Metric.closedBall x ‖x - ξ‖
  · exact hp_min ⟨hy, hyb⟩
  · rw [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hyb
    have hp_le : ‖x - p‖ ≤ ‖x - ξ‖ := by
      have h1 := hpS.2
      rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at h1
    exact hp_le.trans hyb.le

/-- Nearest-point projection onto `closedWeylChamber Rpos` (defaulting to `x` if `ξ ∉ W`). -/
noncomputable def chamberProj (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (ξ x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (ξ ∈ openWeylChamber Rpos) (Classical.propDecidable _)
    (fun hξ ↦ (exists_min_dist_closedWeylChamber hξ x).choose)
    (fun _ ↦ x)

/-- `chamberProj Rpos ξ x` lies in `closedWeylChamber Rpos`. -/
lemma chamberProj_mem {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ openWeylChamber Rpos) (x : EuclideanSpace ℝ (Fin d)) :
    chamberProj Rpos ξ x ∈ closedWeylChamber Rpos := by
  unfold chamberProj
  rw [dite_eq_left_of_eq_true (eq_true hξ)]
  exact (exists_min_dist_closedWeylChamber hξ x).choose_spec.1

/-- `chamberProj Rpos ξ x` minimizes `‖x - y‖` over `y ∈ closedWeylChamber Rpos`. -/
lemma chamberProj_norm_sub_le {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closedWeylChamber Rpos) :
    ‖x - chamberProj Rpos ξ x‖ ≤ ‖x - y‖ := by
  unfold chamberProj
  rw [dite_eq_left_of_eq_true (eq_true hξ)]
  exact (exists_min_dist_closedWeylChamber hξ x).choose_spec.2 y hy

/-- `chamberProj` fixes every point of `closedWeylChamber Rpos`. -/
lemma chamberProj_eq_self {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedWeylChamber Rpos) :
    chamberProj Rpos ξ x = x := by
  have h0 : ‖x - chamberProj Rpos ξ x‖ ≤ 0 := by
    simpa only [sub_self, norm_zero] using chamberProj_norm_sub_le hξ x hx
  have heq : x - chamberProj Rpos ξ x = 0 := norm_le_zero_iff.mp h0
  exact (sub_eq_zero.mp heq).symm

/-- `chamberProj` fixes every point of `openWeylChamber Rpos`. -/
lemma chamberProj_eq_self_of_mem {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openWeylChamber Rpos) :
    chamberProj Rpos ξ x = x :=
  chamberProj_eq_self hξ (openWeylChamber_subset_closedWeylChamber Rpos hx)

private lemma inner_sub_chamberProj_nonpos {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ closedWeylChamber Rpos) :
    ⟪x - chamberProj Rpos ξ x, y - chamberProj Rpos ξ x⟫_ℝ ≤ 0 := by
  set p := chamberProj Rpos ξ x
  have hp : p ∈ closedWeylChamber Rpos := chamberProj_mem hξ x
  by_contra hpos
  rw [not_le] at hpos
  set a : ℝ := ⟪x - p, y - p⟫_ℝ
  set t : ℝ := min 1 (a / (‖y - p‖ ^ 2 + 1))
  have ht_pos : 0 < t := lt_min one_pos (div_pos hpos (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have hmem : (1 - t) • p + t • y ∈ closedWeylChamber Rpos :=
    convex_closedWeylChamber Rpos hp hy (by linarith) ht_pos.le (by ring)
  have hmin : ‖x - p‖ ^ 2 ≤ ‖x - ((1 - t) • p + t • y)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (chamberProj_norm_sub_le hξ x hmem) 2
  have hdiff : x - ((1 - t) • p + t • y) = (x - p) - t • (y - p) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hexp : ‖(x - p) - t • (y - p)‖ ^ 2 =
      ‖x - p‖ ^ 2 - 2 * t * a + t ^ 2 * ‖y - p‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
    ring
  rw [hdiff, hexp] at hmin
  have h1 : 2 * t * a ≤ t ^ 2 * ‖y - p‖ ^ 2 := by linarith
  have h2 : 2 * a ≤ t * ‖y - p‖ ^ 2 := by
    have hmul : t * (2 * a) ≤ t * (t * ‖y - p‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul ht_pos
  have ht_le2 : t ≤ a / (‖y - p‖ ^ 2 + 1) := min_le_right _ _
  have h3 : t * ‖y - p‖ ^ 2 ≤ a * (‖y - p‖ ^ 2 / (‖y - p‖ ^ 2 + 1)) := by
    calc t * ‖y - p‖ ^ 2
        ≤ (a / (‖y - p‖ ^ 2 + 1)) * ‖y - p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ht_le2 (sq_nonneg _)
      _ = a * (‖y - p‖ ^ 2 / (‖y - p‖ ^ 2 + 1)) := by ring
  have h4 : ‖y - p‖ ^ 2 / (‖y - p‖ ^ 2 + 1) < 1 :=
    (div_lt_one (by positivity : 0 < ‖y - p‖ ^ 2 + 1)).mpr (lt_add_one _)
  have h5 : t * ‖y - p‖ ^ 2 < a :=
    h3.trans_lt (by nlinarith [hpos])
  linarith

/-- `chamberProj Rpos ξ` is 1-Lipschitz on `EuclideanSpace ℝ (Fin d)`. -/
lemma norm_chamberProj_sub_le {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖chamberProj Rpos ξ x - chamberProj Rpos ξ y‖ ≤ ‖x - y‖ := by
  set px := chamberProj Rpos ξ x
  set py := chamberProj Rpos ξ y
  have h1 := inner_sub_chamberProj_nonpos hξ x (chamberProj_mem hξ y)
  have h2 := inner_sub_chamberProj_nonpos hξ y (chamberProj_mem hξ x)
  have hsum : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫_ℝ := by
    have heq : ‖px - py‖ ^ 2 - ⟪x - y, px - py⟫_ℝ =
        ⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ := by
      have hid1 : ⟪x - px, py - px⟫_ℝ = -⟪x - px, px - py⟫_ℝ := by
        rw [← inner_neg_right, neg_sub]
      rw [hid1, add_comm, ← sub_eq_add_neg, ← inner_sub_left]
      have hsub : (y - py) - (x - px) = (px - py) - (x - y) := by abel
      rw [hsub]; nth_rw 2 [inner_sub_left]; rw [real_inner_self_eq_norm_sq]
    linarith
  have hcs : ⟪x - y, px - py⟫_ℝ ≤ ‖x - y‖ * ‖px - py‖ := real_inner_le_norm _ _
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Continuity of `chamberProj Rpos ξ`. -/
lemma continuous_chamberProj {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos) :
    Continuous (chamberProj Rpos ξ) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa [dist_eq_norm] using norm_chamberProj_sub_le hξ x y).continuous

/-- Measurability of `chamberProj Rpos ξ`. -/
lemma measurable_chamberProj {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos) :
    Measurable (chamberProj Rpos ξ) :=
  (continuous_chamberProj hξ).measurable

/-! ### Section 2: Projected Coefficients `(bProj, sigmaProj)` -/

/-- Chamber-projected drift coefficient $b'(t, x) = b(t, \Pi_{\overline{\mathbb{W}}}(x))$. -/
noncomputable def bProj (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun t x ↦ b t (chamberProj Rpos ξ x)

/-- Chamber-projected diffusion coefficient
$\sigma'(t, x) = \sigma(t, \Pi_{\overline{\mathbb{W}}}(x))$. -/
noncomputable def sigmaProj (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (ξ : EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ) :
    ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ :=
  fun t x ↦ σ t (chamberProj Rpos ξ x)

/-- Pointwise evaluation of `bProj`. -/
lemma bProj_apply (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    bProj Rpos ξ b t x = b t (chamberProj Rpos ξ x) := by rfl

/-- Pointwise evaluation of `sigmaProj`. -/
lemma sigmaProj_apply (Rpos : Finset (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d))
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    sigmaProj Rpos ξ σ t x = σ t (chamberProj Rpos ξ x) := by rfl

/-- `bProj` agrees with `b` on `openWeylChamber Rpos`. -/
lemma bProj_eq_of_mem {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    (b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ≥0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openWeylChamber Rpos) :
    bProj Rpos ξ b t x = b t x := by
  simp [bProj, chamberProj_eq_self_of_mem hξ hx]

/-- `sigmaProj` agrees with `σ` on `openWeylChamber Rpos`. -/
lemma sigmaProj_eq_of_mem {Rpos : Finset (EuclideanSpace ℝ (Fin d))}
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    (σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ)
    (t : ℝ≥0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openWeylChamber Rpos) :
    sigmaProj Rpos ξ σ t x = σ t x := by
  simp [sigmaProj, chamberProj_eq_self_of_mem hξ hx]

/-- `(bProj, sigmaProj, k)` satisfies `Assump1`. -/
theorem assump1_proj {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ξ : EuclideanSpace ℝ (Fin d)}
    (hξ : ξ ∈ openWeylChamber Rpos) :
    Assump1 Rpos T (bProj Rpos ξ b) (sigmaProj Rpos ξ σ) k where
  b_meas := hA.b_meas.comp (measurable_fst.prodMk ((measurable_chamberProj hξ).comp measurable_snd))
  sigma_meas := fun i j ↦
    (hA.sigma_meas i j).comp
      (measurable_fst.prodMk ((measurable_chamberProj hξ).comp measurable_snd))
  k_meas := hA.k_meas
  k_pos := hA.k_pos
  b_lip := by
    rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
    refine ⟨Lb, hLb_nn, fun t ht x y ↦ ?_⟩
    exact (hLb t ht _ _).trans (mul_le_mul_of_nonneg_left (norm_chamberProj_sub_le hξ x y) hLb_nn)
  b_zero_bdd := by
    rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
    rcases hA.b_zero_bdd with ⟨M, hM_nn, hM⟩
    refine ⟨M + Lb * ‖chamberProj Rpos ξ 0‖, by positivity, fun t ht ↦ ?_⟩
    have htri : ‖b t (chamberProj Rpos ξ 0)‖ ≤
        ‖b t 0‖ + ‖b t (chamberProj Rpos ξ 0) - b t 0‖ := by
      simpa [add_sub_cancel] using norm_add_le (b t 0) (b t (chamberProj Rpos ξ 0) - b t 0)
    have hlip : ‖b t (chamberProj Rpos ξ 0) - b t 0‖ ≤ Lb * ‖chamberProj Rpos ξ 0‖ := by
      simpa using hLb t ht (chamberProj Rpos ξ 0) 0
    exact htri.trans (add_le_add (hM t ht) hlip)
  sigma_lip := by
    rcases hA.sigma_lip with ⟨Lσ, hLσ_nn, hLσ⟩
    refine ⟨Lσ, hLσ_nn, fun t ht x y ↦ ?_⟩
    exact (hLσ t ht _ _).trans (mul_le_mul_of_nonneg_left (norm_chamberProj_sub_le hξ x y) hLσ_nn)
  sigmaBar_sq_le := fun t ht α hα x ↦ by
    have hcongr : sigmaBar (sigmaProj Rpos ξ σ) t x = sigmaBar σ t (chamberProj Rpos ξ x) :=
      sigmaBar_congr_matrix rfl
    rw [hcongr]
    exact hA.sigmaBar_sq_le t ht α hα (chamberProj Rpos ξ x)
  k_bdd := hA.k_bdd
  drift_chamber := by
    rcases hA.drift_chamber with ⟨K, hK_nn, hK_int, hK_le⟩
    refine ⟨K, hK_nn, hK_int, fun t ht α hα x hx ↦ ?_⟩
    rw [bProj_eq_of_mem hξ b t hx]
    exact hK_le t ht α hα x hx
  weighted_harmonic := hA.weighted_harmonic

/-- `bProj` satisfies global $1/2$-Hölder continuity in time on all of $\mathbb{R}^d$. -/
theorem bProj_holder_all {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hH : HolderHalf Rpos T b σ k)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos) :
    ∃ Cb ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      ‖bProj Rpos ξ b t x - bProj Rpos ξ b s x‖ ≤ Cb * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
  rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
  rcases hH.b_holder with ⟨Cb, hCb_nn, hCb⟩
  refine ⟨Cb, hCb_nn, fun s hs t ht x ↦ ?_⟩
  set y := chamberProj Rpos ξ x
  have hy : y ∈ closedWeylChamber Rpos := chamberProj_mem hξ x
  have hdelta (δ : ℝ) (hδ : 0 < δ) :
      ‖b t y - b s y‖ ≤ Cb * Real.sqrt |(t : ℝ) - (s : ℝ)| + 2 * Lb * ‖ξ‖ * δ := by
    have hyδ : y + δ • ξ ∈ openWeylChamber Rpos := by
      rw [mem_openWeylChamber_iff]
      intro α hα
      rw [inner_add_right, real_inner_smul_right]
      have h1 : 0 ≤ ⟪α, y⟫_ℝ := hy α hα
      have h2 : 0 < ⟪α, ξ⟫_ℝ := (mem_openWeylChamber_iff.mp hξ) α hα
      linarith [mul_pos hδ h2]
    have h1 : ‖b t y - b t (y + δ • ξ)‖ ≤ Lb * (δ * ‖ξ‖) := by
      have hlip := hLb t ht y (y + δ • ξ)
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le] at hlip
      exact hlip
    have h2 : ‖b t (y + δ • ξ) - b s (y + δ • ξ)‖ ≤ Cb * Real.sqrt |(t : ℝ) - (s : ℝ)| :=
      hCb s hs t ht (y + δ • ξ) hyδ
    have h3 : ‖b s (y + δ • ξ) - b s y‖ ≤ Lb * (δ * ‖ξ‖) := by
      have hlip := hLb s hs (y + δ • ξ) y
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le] at hlip
      exact hlip
    have htri : ‖b t y - b s y‖ ≤
        ‖b t y - b t (y + δ • ξ)‖ + ‖b t (y + δ • ξ) - b s (y + δ • ξ)‖ +
          ‖b s (y + δ • ξ) - b s y‖ := by
      have h12 := norm_add_le (b t y - b t (y + δ • ξ)) (b t (y + δ • ξ) - b s (y + δ • ξ))
      have h123 := norm_add_le ((b t y - b t (y + δ • ξ)) + (b t (y + δ • ξ) - b s (y + δ • ξ)))
        (b s (y + δ • ξ) - b s y)
      rw [show (b t y - b t (y + δ • ξ)) + (b t (y + δ • ξ) - b s (y + δ • ξ)) +
        (b s (y + δ • ξ) - b s y) = b t y - b s y by abel] at h123
      linarith
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set η : ℝ := ‖b t y - b s y‖ - Cb * Real.sqrt |(t : ℝ) - (s : ℝ)|
  have hη : 0 < η := sub_pos.mpr hlt
  set δ : ℝ := η / (2 * Lb * ‖ξ‖ + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hcontra := hdelta δ hδ
  have hmul : 2 * Lb * ‖ξ‖ * δ < η := by
    have hlt1 : 2 * Lb * ‖ξ‖ / (2 * Lb * ‖ξ‖ + 1) < 1 :=
      (div_lt_one (by positivity : 0 < 2 * Lb * ‖ξ‖ + 1)).mpr (lt_add_one _)
    calc 2 * Lb * ‖ξ‖ * δ = η * (2 * Lb * ‖ξ‖ / (2 * Lb * ‖ξ‖ + 1)) := by dsimp [δ]; ring
      _ < η * 1 := mul_lt_mul_of_pos_left hlt1 hη
      _ = η := mul_one _
  linarith

/-- `sigmaProj` satisfies global $1/2$-Hölder continuity in time on all of $\mathbb{R}^d$. -/
theorem sigmaProj_holder_all {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) (hH : HolderHalf Rpos T b σ k)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos) :
    ∃ Cσ ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      frobNorm (sigmaProj Rpos ξ σ t x - sigmaProj Rpos ξ σ s x) ≤
        Cσ * Real.sqrt |(t : ℝ) - (s : ℝ)| := by
  rcases hA.sigma_lip with ⟨Lσ, hLσ_nn, hLσ⟩
  rcases hH.sigma_holder with ⟨Cσ, hCσ_nn, hCσ⟩
  refine ⟨Cσ, hCσ_nn, fun s hs t ht x ↦ ?_⟩
  set y := chamberProj Rpos ξ x
  have hy : y ∈ closedWeylChamber Rpos := chamberProj_mem hξ x
  have hdelta (δ : ℝ) (hδ : 0 < δ) :
      frobNorm (σ t y - σ s y) ≤ Cσ * Real.sqrt |(t : ℝ) - (s : ℝ)| + 2 * Lσ * ‖ξ‖ * δ := by
    have hyδ : y + δ • ξ ∈ openWeylChamber Rpos := by
      rw [mem_openWeylChamber_iff]
      intro α hα
      rw [inner_add_right, real_inner_smul_right]
      have h1 : 0 ≤ ⟪α, y⟫_ℝ := hy α hα
      have h2 : 0 < ⟪α, ξ⟫_ℝ := (mem_openWeylChamber_iff.mp hξ) α hα
      linarith [mul_pos hδ h2]
    have h1 : frobNorm (σ t y - σ t (y + δ • ξ)) ≤ Lσ * (δ * ‖ξ‖) := by
      have hlip := hLσ t ht y (y + δ • ξ)
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le] at hlip
      exact hlip
    have h2 : frobNorm (σ t (y + δ • ξ) - σ s (y + δ • ξ)) ≤
        Cσ * Real.sqrt |(t : ℝ) - (s : ℝ)| :=
      hCσ s hs t ht (y + δ • ξ) hyδ
    have h3 : frobNorm (σ s (y + δ • ξ) - σ s y) ≤ Lσ * (δ * ‖ξ‖) := by
      have hlip := hLσ s hs (y + δ • ξ) y
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le] at hlip
      exact hlip
    have htri : frobNorm (σ t y - σ s y) ≤
        frobNorm (σ t y - σ t (y + δ • ξ)) + frobNorm (σ t (y + δ • ξ) - σ s (y + δ • ξ)) +
          frobNorm (σ s (y + δ • ξ) - σ s y) := by
      have h12 := frobNorm_add_le (σ t y - σ t (y + δ • ξ)) (σ t (y + δ • ξ) - σ s (y + δ • ξ))
      have h123 := frobNorm_add_le ((σ t y - σ t (y + δ • ξ)) +
        (σ t (y + δ • ξ) - σ s (y + δ • ξ))) (σ s (y + δ • ξ) - σ s y)
      rw [show (σ t y - σ t (y + δ • ξ)) + (σ t (y + δ • ξ) - σ s (y + δ • ξ)) +
        (σ s (y + δ • ξ) - σ s y) = σ t y - σ s y by
          ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring] at h123
      linarith
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set η : ℝ := frobNorm (σ t y - σ s y) - Cσ * Real.sqrt |(t : ℝ) - (s : ℝ)|
  have hη : 0 < η := sub_pos.mpr hlt
  set δ : ℝ := η / (2 * Lσ * ‖ξ‖ + 1)
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hcontra := hdelta δ hδ
  have hmul : 2 * Lσ * ‖ξ‖ * δ < η := by
    have hlt1 : 2 * Lσ * ‖ξ‖ / (2 * Lσ * ‖ξ‖ + 1) < 1 :=
      (div_lt_one (by positivity : 0 < 2 * Lσ * ‖ξ‖ + 1)).mpr (lt_add_one _)
    calc 2 * Lσ * ‖ξ‖ * δ = η * (2 * Lσ * ‖ξ‖ / (2 * Lσ * ‖ξ‖ + 1)) := by dsimp [δ]; ring
      _ < η * 1 := mul_lt_mul_of_pos_left hlt1 hη
      _ = η := mul_one _
  linarith

/-- Replacing `σ` by `sigmaProj Rpos ξ σ` does not decrease `pStar`. -/
lemma pStar_le_pStar_sigmaProj {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    pStar Rpos T σ k ≤ pStar Rpos T (sigmaProj Rpos ξ σ) k := by
  refine le_pStar_of_forall fun t ht α hα ↦ ?_
  have hle_sup : sigmaBarSup (sigmaProj Rpos ξ σ) t ≤ sigmaBarSup σ t := by
    refine sigmaBarSup_le_of_forall fun x ↦ ?_
    have hcongr : sigmaBar (sigmaProj Rpos ξ σ) t x = sigmaBar σ t (chamberProj Rpos ξ x) :=
      sigmaBar_congr_matrix rfl
    rw [hcongr]
    exact sigmaBar_le_sigmaBarSup (hA.bddAbove_sigmaBar hne ht) _
  have hsq : ENNReal.ofReal (sigmaBarSup (sigmaProj Rpos ξ σ) t ^ 2) ≤
      ENNReal.ofReal (sigmaBarSup σ t ^ 2) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (sigmaBarSup_nonneg _ _) hle_sup 2)
  have hdiv : ENNReal.ofReal (2 * k t α) / ENNReal.ofReal (sigmaBarSup σ t ^ 2) ≤
      ENNReal.ofReal (2 * k t α) / ENNReal.ofReal (sigmaBarSup (sigmaProj Rpos ξ σ) t ^ 2) :=
    ENNReal.div_le_div_left hsq _
  have hp_le : pStar Rpos T σ k ≤
      ENNReal.ofReal (2 * k t α) / ENNReal.ofReal (sigmaBarSup σ t ^ 2) - 1 := by
    rw [pStar_def]
    exact (iInf_le _ (⟨t, ht⟩ : {t : ℝ≥0 // t ≤ T})).trans
      (iInf_le _ (⟨α, hα⟩ : {α : EuclideanSpace ℝ (Fin d) // α ∈ Rpos}))
  exact hp_le.trans (tsub_le_tsub_right hdiv 1)

/-- Any `IsRadialDunklSolution` for `(b, σ)` is also an `IsRadialDunklSolution` for
`(bProj Rpos ξ b, sigmaProj Rpos ξ σ)`. -/
theorem isRadialDunklSolution_proj {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X) :
    IsRadialDunklSolution hB Rpos T (bProj Rpos ξ b) (sigmaProj Rpos ξ σ) k ξ X := by
  have := hB.isProbabilityMeasure
  obtain ⟨hX_ch, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  have hA' := assump1_proj hA hξ
  rcases hA'.frobNorm_sigma_bdd hne with ⟨Mσ', _, hMσ'⟩
  have hbi' (i : Fin d) (j : Fin r) :
      BrownianIntegrable ℱ P (fun s ω ↦ clipTime T (sigmaProj Rpos ξ σ) s (X s ω) i j) := by
    have hpred : IsStronglyPredictable ℱ
        (fun s ω ↦ clipTime T (sigmaProj Rpos ξ σ) s (X s ω) i j) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      have hm : Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
          clipTime T (sigmaProj Rpos ξ σ) p.1 p.2 i j) := by
        have heq : (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦
            clipTime T (sigmaProj Rpos ξ σ) p.1 p.2 i j) =
            fun p ↦ if p.1 ≤ T then sigmaProj Rpos ξ σ p.1 p.2 i j else 0 := by
          ext p; by_cases h : p.1 ≤ T
          · simp [h]
          · simp [clipTime_of_gt (lt_of_not_ge h), h]
        rw [heq]
        exact Measurable.ite ((measurableSet_Iic (a := T)).preimage measurable_fst)
          (hA'.sigma_meas i j) measurable_const
      exact (hm.comp
        (ℱ.measurable_fst_predictable.prodMk
          hX_sde.isStronglyPredictable.measurable)).stronglyMeasurable
    refine ⟨hpred, fun S ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable Mσ'
      (.of_forall fun p ↦ ?_)
    change |clipTime T (sigmaProj Rpos ξ σ) p.1 (X p.1 p.2) i j| ≤ Mσ'
    by_cases hs : p.1 ≤ T
    · rw [clipTime_of_le hs]
      exact (abs_entry_le_frobNorm _ i j).trans (hMσ' p.1 hs _)
    · rw [clipTime_of_gt (lt_of_not_ge hs), Matrix.zero_apply, abs_zero]
      exact (frobNorm_nonneg _).trans (hMσ' 0 zero_le 0)
  rw [isRadialDunklSolution_iff, isMultiBrownianSDESolution_iff]
  refine ⟨hX_ch, hX_sde.isStronglyPredictable, hX_sde.ae_continuous, fun i ↦ ?_,
    fun i j ↦ (hbi' i j).locallyBrownianIntegrable, fun i ↦ ?_⟩
  · filter_upwards [hX_ch, hX_sde.ae_integrableOn_drift i] with ω hω_ch hω_int
    refine hω_int.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
    dsimp only
    rw [bProj_eq_of_mem hξ b s (hω_ch s hs)]
  · have hcongr (j : Fin r) :
        (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω ↦ clipTime T (sigmaProj Rpos ξ σ) s (X s ω) i j) ≡ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal j).localItoIntegral
            (fun s ω ↦ clipTime T σ s (X s ω) i j) := by
      refine (hB.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist (hc j)
        (hbi' i j).locallyBrownianIntegrable
        (hX_sde.locallyBrownianIntegrable_diff i j).isStronglyPredictable fun S ↦ ?_
      filter_upwards [hX_ch] with ω hω_ch
      refine Filter.Eventually.of_forall fun s ↦ ?_
      by_cases hs : s ≤ T
      · rw [clipTime_of_le hs, clipTime_of_le hs, sigmaProj_eq_of_mem hξ σ s (hω_ch s hs)]
      · rw [clipTime_of_gt (lt_of_not_ge hs), clipTime_of_gt (lt_of_not_ge hs)]
    filter_upwards [hX_ch, hX_sde.ae_eq_coord i, ae_all_iff.mpr hcongr] with ω hω_ch hω_eq hω_ito
      t ht
    have hdrift : ∫ s in Set.Iic t, (bProj Rpos ξ b s (X s ω) + fK Rpos k s (X s ω)).ofLp i
          ∂nnvolume =
        ∫ s in Set.Iic t, (b s (X s ω) + fK Rpos k s (X s ω)).ofLp i ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
      dsimp only
      rw [bProj_eq_of_mem hξ b s (hω_ch s (hs.trans ht))]
    have hito : multiLocalItoIntegral hB
          (fun j s ω' ↦ clipTime T (sigmaProj Rpos ξ σ) s (X s ω') i j) t ω =
        multiLocalItoIntegral hB (fun j s ω' ↦ clipTime T σ s (X s ω') i j) t ω := by
      simp only [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun j _ ↦ hω_ito j t
    rw [hdrift, hito]
    exact hω_eq t ht

end

end Papers.arxiv_2410_10457
