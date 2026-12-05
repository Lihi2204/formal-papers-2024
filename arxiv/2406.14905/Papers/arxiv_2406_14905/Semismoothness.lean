module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex
   multiobjective optimization", arXiv:2406.14905, https://arxiv.org/abs/2406.14905. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14905.Substationarity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous

/-!
# Weakly Upper Semismooth Functions, Standing Assumptions, and Semismooth Classes

Weakly upper semismooth functions on $\mathbb{R}^n$, real-valued and non-monotone step-sequence
characterizations, sublevel sets and standing multiobjective coercivity assumptions, sufficient
conditions for weak upper semismoothness ($C^1$, convex, concave, and finite max/min of $C^1$
functions), and the fixed-radius open-ball Goldstein upper-semicontinuity counterexample.

## Main declarations

- `IsWeaklyUpperSemismooth`, `isWeaklyUpperSemismooth_iff_real`,
  `isWeaklyUpperSemismooth_iff_forall_pos_tendsto`,
  `IsWeaklyUpperSemismooth.liminf_div_le_limsup_inner`: weak upper semismoothness and its
  real-valued and general positive null-sequence characterizations.
- `sublevelSet`, `StandingAssumption`, `StandingAssumption.pos_objectives`,
  `StandingAssumption.exists_isCompact_sublevelSet`, `StandingAssumption.exists_global_min`,
  `StandingAssumption.of_le`: sublevel sets and multiobjective standing hypotheses.
- `IsWeaklyUpperSemismooth.of_contDiff`, `IsWeaklyUpperSemismooth.of_convexOn`,
  `IsWeaklyUpperSemismooth.of_concaveOn`, `IsWeaklyUpperSemismooth.finset_sup'_of_contDiff`,
  `IsWeaklyUpperSemismooth.finset_inf'_of_contDiff`, `IsWeaklyUpperSemismooth.max_of_contDiff`,
  `IsWeaklyUpperSemismooth.min_of_contDiff`: standard classes of weakly upper semismooth functions.
- `goldsteinOpenSubdiff_fixed_radius_not_usc_counterexample`: counterexample showing that at fixed
  $\varepsilon = 1/2$, the open-ball Goldstein map $y \mapsto \partial_\varepsilon f(y)$ fails
  upper semicontinuity at $y = 0$ for $f(x) = |x_0 - 1/2|$.

## Source correspondence & errata

Anchored to `Paper4.tex` (`arXiv:2406.14905`, lines 113, 123–125,
134–142, and 468–482). `goldsteinOpenSubdiff_fixed_radius_not_usc_counterexample` exhibits a
convex coercive objective satisfying `StandingAssumption` where fixed-radius open-ball Goldstein
upper semicontinuity fails at $y = 0$ (see `README.md#formalization-notes` and `Defs.lean`).
-/

public section

namespace Papers.arxiv_2406_14905

open Filter Set VariationalAnalysis
open scoped Topology NNReal InnerProductSpace

/-! ### Weakly Upper Semismooth Functions -/

/-- A locally Lipschitz function $f : \mathbb{R}^n \to \mathbb{R}$ is *weakly upper semismooth* if
for all $z, d \in \mathbb{R}^n$, antitone $h_i \downarrow 0$ with $h_i > 0$, and
$\xi_i \in \partial f(z + h_i d)$, $\liminf (f(z + h_i d) - f(z)) / h_i \le \limsup \langle \xi_i,
d \rangle$. -/
def IsWeaklyUpperSemismooth {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyLipschitz f ∧
    ∀ (z d : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ),
      (∀ i, 0 < h i) → Antitone h → Tendsto h atTop (𝓝 0) →
      (∀ i, ξ i ∈ clarkeGradSubdiff f (z + h i • d)) →
      Filter.liminf (fun i ↦ (((f (z + h i • d) - f z) / h i : ℝ) : EReal)) atTop ≤
        Filter.limsup (fun i ↦ ((⟪ξ i, d⟫_ℝ : ℝ) : EReal)) atTop

/-- Definitional unfolding of `IsWeaklyUpperSemismooth`. -/
theorem isWeaklyUpperSemismooth_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsWeaklyUpperSemismooth f =
      (LocallyLipschitz f ∧
        ∀ (z d : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ),
          (∀ i, 0 < h i) → Antitone h → Tendsto h atTop (𝓝 0) →
          (∀ i, ξ i ∈ clarkeGradSubdiff f (z + h i • d)) →
          Filter.liminf (fun i ↦ (((f (z + h i • d) - f z) / h i : ℝ) : EReal)) atTop ≤
            Filter.limsup (fun i ↦ ((⟪ξ i, d⟫_ℝ : ℝ) : EReal)) atTop) := by rfl

/-- Logical characterization of `IsWeaklyUpperSemismooth`. -/
@[simp, grind =] theorem isWeaklyUpperSemismooth_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeaklyUpperSemismooth f ↔
      LocallyLipschitz f ∧
        ∀ (z d : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ),
          (∀ i, 0 < h i) → Antitone h → Tendsto h atTop (𝓝 0) →
          (∀ i, ξ i ∈ clarkeGradSubdiff f (z + h i • d)) →
          Filter.liminf (fun i ↦ (((f (z + h i • d) - f z) / h i : ℝ) : EReal)) atTop ≤
            Filter.limsup (fun i ↦ ((⟪ξ i, d⟫_ℝ : ℝ) : EReal)) atTop := Iff.rfl

/-- Every weakly upper semismooth function is locally Lipschitz. -/
theorem IsWeaklyUpperSemismooth.locallyLipschitz {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsWeaklyUpperSemismooth f) : LocallyLipschitz f := hf.1

/-- Every weakly upper semismooth function is continuous. -/
theorem IsWeaklyUpperSemismooth.continuous {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsWeaklyUpperSemismooth f) : Continuous f := hf.1.continuous

private lemma isBoundedUnder_le_of_abs {u : ℕ → ℝ} {B : ℝ} (hB : ∀ᶠ i in atTop, |u i| ≤ B) :
    IsBoundedUnder (· ≤ ·) atTop u := ⟨B, hB.mono fun _ hi ↦ (le_abs_self _).trans hi⟩

private lemma isBoundedUnder_ge_of_abs {u : ℕ → ℝ} {B : ℝ} (hB : ∀ᶠ i in atTop, |u i| ≤ B) :
    IsBoundedUnder (· ≥ ·) atTop u := ⟨-B, hB.mono fun _ hi ↦ neg_le_of_abs_le hi⟩

private lemma ereal_eq_coe_of_bounds {E : EReal} {L : ℝ}
    (hub : ∀ ε > (0 : ℝ), E ≤ ((L + ε : ℝ) : EReal))
    (hlb : ∀ ε > (0 : ℝ), ((L - ε : ℝ) : EReal) ≤ E) : E = (L : EReal) := by
  induction E using EReal.rec with
  | bot => exact absurd (hlb 1 one_pos) (not_le_of_gt (EReal.bot_lt_coe (L - 1)))
  | coe r =>
    rw [EReal.coe_eq_coe_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ EReal.coe_le_coe_iff.1 (hub ε hε))
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    linarith [EReal.coe_le_coe_iff.1 (hlb ε hε)]
  | top => exact absurd (hub 1 one_pos) (not_le_of_gt (EReal.coe_lt_top (L + 1)))

private lemma ereal_limsup_coe_eq {u : ℕ → ℝ} {B : ℝ} (hB : ∀ᶠ i in atTop, |u i| ≤ B) :
    Filter.limsup (fun i ↦ ((u i : ℝ) : EReal)) atTop = ((Filter.limsup u atTop : ℝ) : EReal) :=
  ereal_eq_coe_of_bounds
    (fun _ hε ↦ Filter.limsup_le_of_le (by isBoundedDefault) <|
      (eventually_lt_of_limsup_lt (by linarith) (isBoundedUnder_le_of_abs hB)).mono
        fun _ hi ↦ EReal.coe_le_coe_iff.2 hi.le)
    (fun _ hε ↦ Filter.le_limsup_of_frequently_le <|
      (frequently_lt_of_lt_limsup (isBoundedUnder_ge_of_abs hB).isCobounded_le (by linarith)).mono
        fun _ hi ↦ EReal.coe_le_coe_iff.2 hi.le)

private lemma ereal_liminf_coe_eq {u : ℕ → ℝ} {B : ℝ} (hB : ∀ᶠ i in atTop, |u i| ≤ B) :
    Filter.liminf (fun i ↦ ((u i : ℝ) : EReal)) atTop = ((Filter.liminf u atTop : ℝ) : EReal) :=
  ereal_eq_coe_of_bounds
    (fun _ hε ↦ Filter.liminf_le_of_frequently_le <|
      (frequently_lt_of_liminf_lt (isBoundedUnder_le_of_abs hB).isCobounded_ge (by linarith)).mono
        fun _ hi ↦ EReal.coe_le_coe_iff.2 hi.le)
    (fun _ hε ↦ Filter.le_liminf_of_le (by isBoundedDefault) <|
      (eventually_lt_of_lt_liminf (by linarith) (isBoundedUnder_ge_of_abs hB)).mono
        fun _ hi ↦ EReal.coe_le_coe_iff.2 hi.le)

private lemma tendsto_line_nhds {n : ℕ} (z d : EuclideanSpace ℝ (Fin n)) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) : Tendsto (fun i ↦ z + h i • d) atTop (𝓝 z) := by
  simpa using tendsto_const_nhds.add (hh.smul_const d)

private lemma exists_eventually_abs_div_and_inner_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (z d : EuclideanSpace ℝ (Fin n))
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {h : ℕ → ℝ} (hh_pos : ∀ i, 0 < h i)
    (hh_zero : Tendsto h atTop (𝓝 0)) (hξ : ∀ i, ξ i ∈ clarkeGradSubdiff f (z + h i • d)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ᶠ i in atTop, |(f (z + h i • d) - f z) / h i| ≤ B) ∧
      (∀ᶠ i in atTop, |⟪ξ i, d⟫_ℝ| ≤ B) := by
  obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf z
  obtain ⟨hK0, U, hU, hlip⟩ := isLocallyLipschitzWithAt_iff.1 hK
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hev := (tendsto_line_nhds z d hh_zero).eventually (Metric.ball_mem_nhds z hr)
  refine ⟨K * ‖d‖, mul_nonneg hK0 (norm_nonneg d), hev.mono fun i hi ↦ ?_, hev.mono fun i hi ↦ ?_⟩
  · have hdiff := hlip (z + h i • d) (hball hi) z (hball (Metric.mem_ball_self hr))
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hh_pos i).le] at hdiff
    rw [abs_div, abs_of_pos (hh_pos i), div_le_iff₀ (hh_pos i)]; linarith
  · have hlip_i : IsLocallyLipschitzWithAt K f (z + h i • d) :=
      isLocallyLipschitzWithAt_iff.2 ⟨hK0, Metric.ball z r, Metric.isOpen_ball.mem_nhds hi,
        fun y hy w hw ↦ hlip y (hball hy) w (hball hw)⟩
    exact (abs_real_inner_le_norm (ξ i) d).trans
      (mul_le_mul_of_nonneg_right (hlip_i.norm_le_of_mem_clarkeGradSubdiff (hξ i)) (norm_nonneg d))

/-- Directional difference quotients of a locally Lipschitz function along $h_i \to 0^+$ are
bounded above and below under `atTop`. -/
theorem isBoundedUnder_diffQuotient_of_locallyLipschitz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f) (z d : EuclideanSpace ℝ (Fin n))
    {h : ℕ → ℝ} (hh_pos : ∀ i, 0 < h i) (hh_zero : Tendsto h atTop (𝓝 0)) :
    IsBoundedUnder (· ≤ ·) atTop (fun i ↦ (f (z + h i • d) - f z) / h i) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun i ↦ (f (z + h i • d) - f z) / h i) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun i ↦ (f (z + h i • d) - f z) / h i) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun i ↦ (f (z + h i • d) - f z) / h i) := by
  choose ξ hξ using fun i ↦ (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf
    (z + h i • d)).nonempty_clarkeGradSubdiff
  obtain ⟨_, _, hB, _⟩ := exists_eventually_abs_div_and_inner_le hf z d hh_pos hh_zero hξ
  exact ⟨isBoundedUnder_le_of_abs hB, isBoundedUnder_ge_of_abs hB,
    (isBoundedUnder_ge_of_abs hB).isCobounded_le, (isBoundedUnder_le_of_abs hB).isCobounded_ge⟩

/-- Directional Clarke subgradient inner products of a locally Lipschitz function along
$h_i \to 0^+$ are bounded above and below under `atTop`. -/
theorem isBoundedUnder_inner_clarkeGradSubdiff_of_locallyLipschitz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f) (z d : EuclideanSpace ℝ (Fin n))
    {ξ : ℕ → EuclideanSpace ℝ (Fin n)} {h : ℕ → ℝ} (hh_pos : ∀ i, 0 < h i)
    (hh_zero : Tendsto h atTop (𝓝 0)) (hξ : ∀ i, ξ i ∈ clarkeGradSubdiff f (z + h i • d)) :
    IsBoundedUnder (· ≤ ·) atTop (fun i ↦ ⟪ξ i, d⟫_ℝ) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun i ↦ ⟪ξ i, d⟫_ℝ) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun i ↦ ⟪ξ i, d⟫_ℝ) ∧
      IsCoboundedUnder (· ≥ ·) atTop (fun i ↦ ⟪ξ i, d⟫_ℝ) := by
  obtain ⟨_, _, _, hB⟩ := exists_eventually_abs_div_and_inner_le hf z d hh_pos hh_zero hξ
  exact ⟨isBoundedUnder_le_of_abs hB, isBoundedUnder_ge_of_abs hB,
    (isBoundedUnder_ge_of_abs hB).isCobounded_le, (isBoundedUnder_le_of_abs hB).isCobounded_ge⟩

/-- Equivalence of `IsWeaklyUpperSemismooth` with the real-valued `liminf` / `limsup` inequality.
-/
theorem isWeaklyUpperSemismooth_iff_real {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeaklyUpperSemismooth f ↔
      LocallyLipschitz f ∧
        ∀ (z d : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ),
          (∀ i, 0 < h i) → Antitone h → Tendsto h atTop (𝓝 0) →
          (∀ i, ξ i ∈ clarkeGradSubdiff f (z + h i • d)) →
          Filter.liminf (fun i ↦ (f (z + h i • d) - f z) / h i) atTop ≤
            Filter.limsup (fun i ↦ ⟪ξ i, d⟫_ℝ) atTop := by
  rw [isWeaklyUpperSemismooth_iff]
  refine and_congr_right fun hf ↦ forall₄_congr fun z d ξ h ↦
    imp_congr_right fun hh_pos ↦ imp_congr_right fun _ ↦ imp_congr_right fun hh_zero ↦
      imp_congr_right fun hξ ↦ ?_
  obtain ⟨_, _, hB_div, hB_in⟩ := exists_eventually_abs_div_and_inner_le hf z d hh_pos hh_zero hξ
  rw [ereal_liminf_coe_eq hB_div, ereal_limsup_coe_eq hB_in, EReal.coe_le_coe_iff]

/-- Equivalence of `IsWeaklyUpperSemismooth` with the condition over all positive null sequences
$h_i \to 0$ (without requiring `Antitone h`). -/
theorem isWeaklyUpperSemismooth_iff_forall_pos_tendsto {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsWeaklyUpperSemismooth f ↔
      LocallyLipschitz f ∧
        ∀ (z d : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ),
          (∀ i, 0 < h i) → Tendsto h atTop (𝓝 0) →
          (∀ i, ξ i ∈ clarkeGradSubdiff f (z + h i • d)) →
          Filter.liminf (fun i ↦ (((f (z + h i • d) - f z) / h i : ℝ) : EReal)) atTop ≤
            Filter.limsup (fun i ↦ ((⟪ξ i, d⟫_ℝ : ℝ) : EReal)) atTop := by
  refine ⟨fun hf ↦ ⟨hf.1, fun z d ξ h hh_pos hh_zero hξ ↦ ?_⟩,
    fun ⟨hlip, hcond⟩ ↦ ⟨hlip, fun z d ξ h hh_pos _ hh_zero hξ ↦ hcond z d ξ h hh_pos hh_zero hξ⟩⟩
  obtain ⟨_, _, hB_div, hB_in⟩ :=
    exists_eventually_abs_div_and_inner_le hf.1 z d hh_pos hh_zero hξ
  rw [ereal_liminf_coe_eq hB_div, ereal_limsup_coe_eq hB_in, EReal.coe_le_coe_iff]
  let u : ℕ → ℝ := fun i ↦ (f (z + h i • d) - f z) / h i
  let v : ℕ → ℝ := fun i ↦ ⟪ξ i, d⟫_ℝ
  let L : ℝ := Filter.liminf u atTop
  have hu_bd : IsBoundedUnder (· ≥ ·) atTop u := isBoundedUnder_ge_of_abs hB_div
  have hu_cob : IsCoboundedUnder (· ≥ ·) atTop u := (isBoundedUnder_le_of_abs hB_div).isCobounded_ge
  have hex_step : ∀ m prev : ℕ, ∃ k : ℕ,
      prev < k ∧ h k ≤ h prev ∧ |u k - L| ≤ 1 / ((m : ℝ) + 1) := fun m prev ↦ by
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) :=
      one_div_pos.2 (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
    have hfr := frequently_lt_of_liminf_lt hu_cob (by linarith : L < L + 1 / ((m : ℝ) + 1))
    have hev := eventually_lt_of_lt_liminf (by linarith : L - 1 / ((m : ℝ) + 1) < L) hu_bd
    obtain ⟨k, ⟨⟨⟨hk_lt, hk_gt⟩, hk_h⟩, hk_idx⟩⟩ := (((hfr.and_eventually hev).and_eventually
      (hh_zero.eventually (gt_mem_nhds (hh_pos prev)))).and_eventually
      (eventually_gt_atTop prev)).exists
    exact ⟨k, hk_idx, hk_h.le, abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩
  choose nxt hnxt_gt hnxt_le hnxt_dist using hex_step
  let φ : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun j acc ↦ nxt j acc) m
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ hnxt_gt m (φ m)
  have hu_tend : Tendsto (u ∘ φ) atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ by simpa [Real.norm_eq_abs] using hnxt_dist m (φ m))
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hsemi := (isWeaklyUpperSemismooth_iff_real.1 hf).2 z d (ξ ∘ φ) (h ∘ φ)
    (fun m ↦ hh_pos (φ m)) (antitone_nat_of_succ_le fun m ↦ hnxt_le m (φ m))
    (hh_zero.comp hφ_strict.tendsto_atTop) (fun m ↦ hξ (φ m))
  have hv_bd : IsBoundedUnder (· ≤ ·) atTop v := isBoundedUnder_le_of_abs hB_in
  have hv_cob : IsCoboundedUnder (· ≤ ·) atTop (v ∘ φ) :=
    (isBoundedUnder_ge_of_abs (hφ_strict.tendsto_atTop.eventually hB_in)).isCobounded_le
  refine (hu_tend.liminf_eq ▸ hsemi).trans (le_of_forall_pos_le_add fun ε hε ↦
    Filter.limsup_le_of_le hv_cob ?_)
  exact (hφ_strict.tendsto_atTop.eventually
    (eventually_lt_of_limsup_lt (by linarith) hv_bd)).mono fun _ hi ↦ hi.le

/-- Real-valued `liminf` / `limsup` inequality along an arbitrary positive null sequence
$h_i \to 0^+$ for a weakly upper semismooth function. -/
theorem IsWeaklyUpperSemismooth.liminf_div_le_limsup_inner {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsWeaklyUpperSemismooth f)
    (z d : EuclideanSpace ℝ (Fin n)) (ξ : ℕ → EuclideanSpace ℝ (Fin n)) (h : ℕ → ℝ)
    (hh_pos : ∀ i, 0 < h i) (hh_zero : Tendsto h atTop (𝓝 0))
    (hξ : ∀ i, ξ i ∈ clarkeGradSubdiff f (z + h i • d)) :
    Filter.liminf (fun i ↦ (f (z + h i • d) - f z) / h i) atTop ≤
      Filter.limsup (fun i ↦ ⟪ξ i, d⟫_ℝ) atTop := by
  obtain ⟨_, _, hB_div, hB_in⟩ :=
    exists_eventually_abs_div_and_inner_le hf.1 z d hh_pos hh_zero hξ
  have hE := (isWeaklyUpperSemismooth_iff_forall_pos_tendsto.1 hf).2 z d ξ h hh_pos hh_zero hξ
  rwa [ereal_liminf_coe_eq hB_div, ereal_limsup_coe_eq hB_in, EReal.coe_le_coe_iff] at hE

/-! ### Sublevel Sets and Standing Multiobjective Assumption -/

/-- The $\alpha$-sublevel set $\mathrm{lev}_\alpha(g) = \{x \in \mathbb{R}^n : g(x) \le \alpha\}$.
-/
def sublevelSet {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | g x ≤ α}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    sublevelSet g α = {x | g x ≤ α} := by rfl

/-- Membership in `sublevelSet g α`. -/
@[simp, grind =] theorem mem_sublevelSet_iff {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : ℝ} {x : EuclideanSpace ℝ (Fin n)} : x ∈ sublevelSet g α ↔ g x ≤ α := Iff.rfl

/-- Every point $x_0$ belongs to its own sublevel set $\mathrm{lev}_{g(x_0)}(g)$. -/
theorem self_mem_sublevelSet {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) : x0 ∈ sublevelSet g (g x0) := mem_sublevelSet_iff.2 le_rfl

/-- Monotonicity of `sublevelSet` in the level $\alpha$. -/
theorem sublevelSet_mono {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    sublevelSet g α ⊆ sublevelSet g β :=
  fun _ hx ↦ mem_sublevelSet_iff.2 ((mem_sublevelSet_iff.1 hx).trans hαβ)

/-- For continuous `g`, every sublevel set `sublevelSet g α` is closed. -/
theorem isClosed_sublevelSet {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (α : ℝ) : IsClosed (sublevelSet g α) := isClosed_le hg continuous_const

/-- Standing multiobjective assumption: all objectives $f_1, \ldots, f_p$ are weakly upper
semismooth, and $\mathrm{lev}_{f_j(x_0)}(f_j)$ is bounded for some $j \in \{1, \ldots, p\}$. -/
def StandingAssumption {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, IsWeaklyUpperSemismooth (f i)) ∧
    ∃ j : Fin p, Bornology.IsBounded (sublevelSet (f j) (f j x0))

/-- Definitional unfolding of `StandingAssumption`. -/
theorem standingAssumption_def {n p : ℕ} (f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) :
    StandingAssumption f x0 = ((∀ i, IsWeaklyUpperSemismooth (f i)) ∧
      ∃ j : Fin p, Bornology.IsBounded (sublevelSet (f j) (f j x0))) := by rfl

/-- Logical characterization of `StandingAssumption`. -/
@[simp, grind =] theorem standingAssumption_iff {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)} :
    StandingAssumption f x0 ↔ (∀ i, IsWeaklyUpperSemismooth (f i)) ∧
      ∃ j : Fin p, Bornology.IsBounded (sublevelSet (f j) (f j x0)) := Iff.rfl

/-- Under `StandingAssumption f x0`, there is at least one objective ($0 < p$). -/
theorem StandingAssumption.pos_objectives {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0) : 0 < p :=
  let ⟨j, _⟩ := hA.2; j.pos

/-- Under `StandingAssumption f x0`, some objective has a compact initial sublevel set. -/
theorem StandingAssumption.exists_isCompact_sublevelSet {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (hA : StandingAssumption f x0) : ∃ j : Fin p, IsCompact (sublevelSet (f j) (f j x0)) :=
  let ⟨j, hbd⟩ := hA.2
  ⟨j, Metric.isCompact_iff_isClosed_bounded.2
    ⟨isClosed_sublevelSet (hA.1 j).continuous (f j x0), hbd⟩⟩

/-- Under `StandingAssumption f x0`, some objective $f_j$ attains its global minimum on
$\mathbb{R}^n$. -/
theorem StandingAssumption.exists_global_min {n p : ℕ}
    {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ} {x0 : EuclideanSpace ℝ (Fin n)}
    (hA : StandingAssumption f x0) :
    ∃ (j : Fin p) (xStar : EuclideanSpace ℝ (Fin n)), ∀ x, f j xStar ≤ f j x := by
  obtain ⟨j, hcomp⟩ := hA.exists_isCompact_sublevelSet
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hcomp.exists_isMinOn ⟨x0, self_mem_sublevelSet (f j) x0⟩ (hA.1 j).continuous.continuousOn
  refine ⟨j, xStar, fun x ↦ ?_⟩
  rcases le_or_gt (f j x) (f j x0) with hx | hx
  · exact hxStar_min (mem_sublevelSet_iff.2 hx)
  · exact (mem_sublevelSet_iff.1 hxStar_mem).trans hx.le

/-- `StandingAssumption` is preserved when moving from $x_0$ to any $y$ with
$f_i(y) \le f_i(x_0)$ for all $i$. -/
theorem StandingAssumption.of_le {n p : ℕ} {f : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {x0 y : EuclideanSpace ℝ (Fin n)} (hA : StandingAssumption f x0) (hle : ∀ i, f i y ≤ f i x0) :
    StandingAssumption f y :=
  let ⟨j, hbd⟩ := hA.2; ⟨hA.1, j, hbd.subset (sublevelSet_mono (f j) (hle j))⟩

/-! ### Semismooth Function Classes: $C^1$, Convex, Concave, and Max/Min-Type -/

private lemma continuous_gradient_of_contDiff {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradient g) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
    (hg.continuous_fderiv one_ne_zero)

private lemma tendsto_diffQuotient_inner_gradient {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hg : DifferentiableAt ℝ g z) (d : EuclideanSpace ℝ (Fin n))
    {h : ℕ → ℝ} (hh_pos : ∀ i, 0 < h i) (hh_zero : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun i ↦ (g (z + h i • d) - g z) / h i) atTop (𝓝 ⟪gradient g z, d⟫_ℝ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [zero_div]
  · rw [Metric.tendsto_atTop]; intro ε hε
    have hc : 0 < ε / (2 * ‖d‖) := div_pos hε (mul_pos two_pos (norm_pos_iff.2 hd))
    have ho := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hg.hasGradientAt.hasFDerivAt).bound hc
    have hsmul : Tendsto (fun i ↦ h i • d) atTop (𝓝 0) := by simpa using hh_zero.smul_const d
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hsmul.eventually ho)
    refine ⟨N, fun i hi ↦ ?_⟩
    have hb := hN i hi
    simp only [InnerProductSpace.toDual_apply_apply, inner_smul_right, Real.norm_eq_abs,
      norm_smul, Real.norm_of_nonneg (hh_pos i).le] at hb
    have hne : h i ≠ 0 := (hh_pos i).ne'
    have hquot : (g (z + h i • d) - g z) / h i - ⟪gradient g z, d⟫_ℝ =
        (g (z + h i • d) - g z - h i * ⟪gradient g z, d⟫_ℝ) / h i := by field_simp
    rw [Real.dist_eq, hquot, abs_div, abs_of_pos (hh_pos i), div_lt_iff₀ (hh_pos i)]
    have hmul : ε / (2 * ‖d‖) * (h i * ‖d‖) = (ε / 2) * h i := by field_simp
    linarith [mul_lt_mul_of_pos_right (half_lt_self hε) (hh_pos i)]

/-- Every $C^1$ function on $\mathbb{R}^n$ is weakly upper semismooth. -/
theorem IsWeaklyUpperSemismooth.of_contDiff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f) : IsWeaklyUpperSemismooth f := by
  rw [isWeaklyUpperSemismooth_iff_real]
  refine ⟨hf.locallyLipschitz, fun z d ξ h hh_pos _ hh_zero hξ ↦ ?_⟩
  have hξ_eq : ∀ i, ξ i = gradient f (z + h i • d) := fun i ↦
    mem_singleton_iff.1 (clarkeGradSubdiff_eq_singleton_gradient_of_contDiffAt hf.contDiffAt ▸ hξ i)
  have hgrad_tend : Tendsto (fun i ↦ ⟪ξ i, d⟫_ℝ) atTop (𝓝 ⟪gradient f z, d⟫_ℝ) :=
    (((continuous_gradient_of_contDiff hf).tendsto z |>.comp
      (tendsto_line_nhds z d hh_zero)).inner tendsto_const_nhds).congr fun i ↦ by simp [hξ_eq i]
  rw [(tendsto_diffQuotient_inner_gradient (hf.differentiable one_ne_zero z) d
    hh_pos hh_zero).liminf_eq, hgrad_tend.limsup_eq]

/-- Every globally convex function on $\mathbb{R}^n$ is weakly upper semismooth. -/
theorem IsWeaklyUpperSemismooth.of_convexOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    IsWeaklyUpperSemismooth f := by
  have hlip : LocallyLipschitz f := by
    simpa [interior_univ, locallyLipschitzOn_univ] using hf.locallyLipschitzOn_interior
  refine ⟨hlip, fun z d ξ h hh_pos _ _ hξ ↦ ?_⟩
  have hpt : ∀ i, (f (z + h i • d) - f z) / h i ≤ ⟪ξ i, d⟫_ℝ := fun i ↦ by
    have hsub := clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hf
      (hlip.continuous.continuousAt (x := z + h i • d))
    have hineq : f (z + h i • d) + ⟪ξ i, z - (z + h i • d)⟫_ℝ ≤ f z := (hsub ▸ hξ i) z
    rw [sub_add_cancel_left, inner_neg_right, inner_smul_right] at hineq
    exact (div_le_iff₀ (hh_pos i)).2 (by linarith)
  exact le_trans Filter.liminf_le_limsup
    (Filter.limsup_le_limsup (Eventually.of_forall fun i ↦ EReal.coe_le_coe_iff.2 (hpt i)))

/-- Every globally concave function on $\mathbb{R}^n$ is weakly upper semismooth. -/
theorem IsWeaklyUpperSemismooth.of_concaveOn {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConcaveOn ℝ Set.univ f) :
    IsWeaklyUpperSemismooth f := by
  have hg : ConvexOn ℝ Set.univ (-f) := hf.neg
  have hg_lip : LocallyLipschitz (-f) := by
    simpa [interior_univ, locallyLipschitzOn_univ] using hg.locallyLipschitzOn_interior
  have hlip : LocallyLipschitz f := by simpa using hg_lip.neg
  rw [isWeaklyUpperSemismooth_iff_real]
  refine ⟨hlip, fun z d ξ h hh_pos _ hh_zero hξ ↦ ?_⟩
  obtain ⟨_, _, hB_div, hB_in⟩ :=
    exists_eventually_abs_div_and_inner_le hlip z d hh_pos hh_zero hξ
  have hterm_le : ∀ k : ℕ, (f (z + h k • d) - f z) / h k ≤
      Filter.limsup (fun i ↦ ⟪ξ i, d⟫_ℝ) atTop := fun k ↦ by
    set t : ℝ := h k
    have ht_pos : 0 < t := hh_pos k
    have hsec_tend : Tendsto (fun i ↦ (f (z + t • d) - f (z + h i • d)) / (t - h i))
        atTop (𝓝 ((f (z + t • d) - f z) / t)) :=
      (tendsto_const_nhds.sub
        (hlip.continuous.tendsto z |>.comp (tendsto_line_nhds z d hh_zero))).div
        (by simpa using tendsto_const_nhds.sub hh_zero) ht_pos.ne'
    have hev_sec : ∀ᶠ i in atTop,
        (f (z + t • d) - f (z + h i • d)) / (t - h i) ≤ ⟪ξ i, d⟫_ℝ := by
      refine (hh_zero.eventually (gt_mem_nhds ht_pos)).mono fun i hit ↦ ?_
      have hneg_mem : -ξ i ∈ clarkeGradSubdiff (-f) (z + h i • d) := by
        rw [clarkeGradSubdiff_neg]; exact neg_mem_neg.2 (hξ i)
      have hsub := clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hg
        (hg_lip.continuous.continuousAt (x := z + h i • d))
      have hineq : (-f) (z + h i • d) + ⟪-ξ i, (z + t • d) - (z + h i • d)⟫_ℝ ≤
          (-f) (z + t • d) := (hsub ▸ hneg_mem) (z + t • d)
      rw [add_sub_add_left_eq_sub, ← sub_smul, inner_neg_left, inner_smul_right] at hineq
      simp only [Pi.neg_apply] at hineq
      exact (div_le_iff₀ (sub_pos.2 hit)).2 (by linarith [mul_comm (t - h i) ⟪ξ i, d⟫_ℝ])
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev_gt := hsec_tend.eventually (lt_mem_nhds
      (by linarith : (f (z + t • d) - f z) / t - ε < (f (z + t • d) - f z) / t))
    have hle := le_limsup_of_frequently_le
      (((hev_gt.and hev_sec).mono fun _ ⟨h1, h2⟩ ↦ h1.le.trans h2).frequently)
      (isBoundedUnder_le_of_abs hB_in)
    linarith
  exact liminf_le_of_frequently_le (Eventually.of_forall hterm_le).frequently
    (isBoundedUnder_ge_of_abs hB_div)

private lemma exists_mem_finset_frequently_eq {ι : Type*} {J : Finset ι} {jSeq : ℕ → ι}
    (hj : ∀ k, jSeq k ∈ J) : ∃ jStar ∈ J, ∃ᶠ k in atTop, jSeq k = jStar := by
  by_contra hno; push Not at hno
  obtain ⟨k, hk⟩ := ((Finset.eventually_all J).2 hno).exists
  exact hk (jSeq k) (hj k) rfl

private lemma locallyLipschitz_finset_sup' {ι : Type*} {n : ℕ} {J : Finset ι}
    (hJ : J.Nonempty) {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j ∈ J, LocallyLipschitz (g j)) :
    LocallyLipschitz (fun x ↦ J.sup' hJ (fun j ↦ g j x)) := by
  classical
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton j₀ => simpa using hg j₀ (Finset.mem_singleton_self j₀)
  | cons j₀ s hj₀ hs ih =>
    have heq : (fun x ↦ (Finset.cons j₀ s hj₀).sup' (Finset.cons_nonempty hj₀) (fun j ↦ g j x)) =
        fun x ↦ max (g j₀ x) (s.sup' hs (fun j ↦ g j x)) := by
      ext x; exact Finset.sup'_cons hs (fun j ↦ g j x)
    rw [heq, locallyLipschitz_iff_forall_isLocallyLipschitzAt]; intro x
    have h₁_lip := hg j₀ (Finset.mem_cons_self j₀ s)
    have h₂_lip := ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj)
    obtain ⟨K₁, h₁⟩ := isLocallyLipschitzAt_iff.1
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 h₁_lip x)
    obtain ⟨K₂, h₂⟩ := isLocallyLipschitzAt_iff.1
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 h₂_lip x)
    obtain ⟨hK₁, U₁, hU₁, hlip₁⟩ := isLocallyLipschitzWithAt_iff.1 h₁
    obtain ⟨hK₂, U₂, hU₂, hlip₂⟩ := isLocallyLipschitzWithAt_iff.1 h₂
    refine isLocallyLipschitzAt_iff.2 ⟨K₁ + K₂, isLocallyLipschitzWithAt_iff.2
      ⟨add_nonneg hK₁ hK₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun y hy z hz ↦ ?_⟩⟩
    have ha := hlip₁ y hy.1 z hz.1; have hb := hlip₂ y hy.2 z hz.2
    have hn₁ := mul_nonneg hK₁ (norm_nonneg (y - z))
    have hn₂ := mul_nonneg hK₂ (norm_nonneg (y - z))
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by linarith) (by linarith))

private lemma exists_active_inner_le_of_finset_sup' {ι : Type*} {n : ℕ} {J : Finset ι}
    (hJ : J.Nonempty) {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j ∈ J, ContDiff ℝ 1 (g j)) (y d : EuclideanSpace ℝ (Fin n))
    {ξ : EuclideanSpace ℝ (Fin n)}
    (hξ : ξ ∈ clarkeGradSubdiff (fun x ↦ J.sup' hJ (fun j ↦ g j x)) y) :
    ∃ j ∈ J, g j y = J.sup' hJ (fun k ↦ g k y) ∧ ⟪gradient (g j) y, d⟫_ℝ ≤ ⟪ξ, d⟫_ℝ := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ J.sup' hJ (fun j ↦ g j x)
  have hf_lip := locallyLipschitz_finset_sup' hJ fun j hj ↦ (hg j hj).locallyLipschitz
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {w | ∃ j ∈ J, g j y = f y ∧ ⟪gradient (g j) y, d⟫_ℝ ≤ ⟪w, d⟫_ℝ}
  have hS_conv : Convex ℝ S := by
    rintro w₁ ⟨j₁, hj₁, hact₁, hle₁⟩ w₂ ⟨j₂, hj₂, hact₂, hle₂⟩ a b ha hb hab
    rcases le_total ⟪gradient (g j₁) y, d⟫_ℝ ⟪gradient (g j₂) y, d⟫_ℝ with h12 | h21
    · refine ⟨j₁, hj₁, hact₁, ?_⟩
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      calc ⟪gradient (g j₁) y, d⟫_ℝ
          = a * ⟪gradient (g j₁) y, d⟫_ℝ + b * ⟪gradient (g j₁) y, d⟫_ℝ := by
            rw [← add_mul, hab, one_mul]
        _ ≤ a * ⟪w₁, d⟫_ℝ + b * ⟪w₂, d⟫_ℝ :=
            add_le_add (mul_le_mul_of_nonneg_left hle₁ ha)
              (mul_le_mul_of_nonneg_left (h12.trans hle₂) hb)
    · refine ⟨j₂, hj₂, hact₂, ?_⟩
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      calc ⟪gradient (g j₂) y, d⟫_ℝ
          = a * ⟪gradient (g j₂) y, d⟫_ℝ + b * ⟪gradient (g j₂) y, d⟫_ℝ := by
            rw [← add_mul, hab, one_mul]
        _ ≤ a * ⟪w₁, d⟫_ℝ + b * ⟪w₂, d⟫_ℝ :=
            add_le_add (mul_le_mul_of_nonneg_left (h21.trans hle₁) ha)
              (mul_le_mul_of_nonneg_left hle₂ hb)
  rw [clarkeGradSubdiff_eq_convexHull_limitingGradient hf_lip y] at hξ
  refine convexHull_min ?_ hS_conv hξ
  rintro w ⟨u, hudiff, huy, hugrad⟩
  choose jSeq hjSeq_mem hjSeq_eq using fun k : ℕ ↦
    Finset.exists_mem_eq_sup' hJ (fun j ↦ g j (u k))
  have hgrad_eq : ∀ k : ℕ, gradient f (u k) = gradient (g (jSeq k)) (u k) := fun k ↦ by
    have hmin : IsLocalMin (f - g (jSeq k)) (u k) := Filter.Eventually.of_forall fun z ↦ by
      simp only [Pi.sub_apply, show f (u k) = g (jSeq k) (u k) from hjSeq_eq k, sub_self]
      exact sub_nonneg.2 (Finset.le_sup' (fun j ↦ g j z) (hjSeq_mem k))
    have h0 : fderiv ℝ (f - g (jSeq k)) (u k) = 0 := IsLocalMin.fderiv_eq_zero hmin
    rw [fderiv_sub (hudiff k) ((hg (jSeq k) (hjSeq_mem k)).differentiable one_ne_zero (u k)),
      sub_eq_zero] at h0
    exact congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm h0
  obtain ⟨jStar, hjStar_mem, hfreq⟩ := exists_mem_finset_frequently_eq hjSeq_mem
  have hjStar_act : g jStar y = f y := tendsto_nhds_unique_of_frequently_eq
    (((hg jStar hjStar_mem).continuous.tendsto y).comp huy)
    ((hf_lip.continuous.tendsto y).comp huy) (hfreq.mono fun k hk ↦ hk ▸ (hjSeq_eq k).symm)
  have hw_eq : w = gradient (g jStar) y := tendsto_nhds_unique_of_frequently_eq hugrad
    (((continuous_gradient_of_contDiff (hg jStar hjStar_mem)).tendsto y).comp huy)
    (hfreq.mono fun k hk ↦ by dsimp; rw [hgrad_eq k, hk])
  exact ⟨jStar, hjStar_mem, hjStar_act, hw_eq ▸ le_rfl⟩

private lemma isWeaklyUpperSemismooth_of_active_inner_le {ι : Type*} {n : ℕ}
    {J : Finset ι} {g : ι → EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_lip : LocallyLipschitz f) (hg : ∀ j ∈ J, ContDiff ℝ 1 (g j))
    (hact : ∀ y d, ∀ ξ ∈ clarkeGradSubdiff f y,
      ∃ j ∈ J, g j y = f y ∧ ⟪gradient (g j) y, d⟫_ℝ ≤ ⟪ξ, d⟫_ℝ) :
    IsWeaklyUpperSemismooth f := by
  rw [isWeaklyUpperSemismooth_iff_real]
  refine ⟨hf_lip, fun z d ξ h hh_pos _ hh_zero hξ ↦ ?_⟩
  obtain ⟨_, _, hB_div, hB_in⟩ :=
    exists_eventually_abs_div_and_inner_le hf_lip z d hh_pos hh_zero hξ
  choose jSeq hjSeq_mem hjSeq_act hjSeq_le using fun i ↦ hact (z + h i • d) d (ξ i) (hξ i)
  obtain ⟨jStar, hjStar_mem, hfreq⟩ := exists_mem_finset_frequently_eq hjSeq_mem
  have hjStar_z : g jStar z = f z := tendsto_nhds_unique_of_frequently_eq
    (((hg jStar hjStar_mem).continuous.tendsto z).comp (tendsto_line_nhds z d hh_zero))
    ((hf_lip.continuous.tendsto z).comp (tendsto_line_nhds z d hh_zero))
    (hfreq.mono fun i hi ↦ hi ▸ hjSeq_act i)
  set L : ℝ := ⟪gradient (g jStar) z, d⟫_ℝ
  have hquot_g : Tendsto (fun i ↦ (g jStar (z + h i • d) - g jStar z) / h i) atTop (𝓝 L) :=
    tendsto_diffQuotient_inner_gradient
      ((hg jStar hjStar_mem).differentiable one_ne_zero z) d hh_pos hh_zero
  have hgrad_g : Tendsto (fun i ↦ ⟪gradient (g jStar) (z + h i • d), d⟫_ℝ) atTop (𝓝 L) :=
    (((continuous_gradient_of_contDiff (hg jStar hjStar_mem)).tendsto z).comp
      (tendsto_line_nhds z d hh_zero)).inner tendsto_const_nhds
  have hliminf_le : Filter.liminf (fun i ↦ (f (z + h i • d) - f z) / h i) atTop ≤ L := by
    refine le_of_forall_pos_le_add fun ε hε ↦ liminf_le_of_frequently_le
      ((hfreq.and_eventually (hquot_g.eventually (gt_mem_nhds (by linarith : L < L + ε)))).mono
        fun i ⟨hi_eq, hi_lt⟩ ↦ ?_) (isBoundedUnder_ge_of_abs hB_div)
    have hact_i : f (z + h i • d) = g jStar (z + h i • d) := (hi_eq ▸ hjSeq_act i).symm
    rw [hact_i, ← hjStar_z]; exact hi_lt.le
  have hL_le_limsup : L ≤ Filter.limsup (fun i ↦ ⟪ξ i, d⟫_ℝ) atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle := le_limsup_of_frequently_le
      ((hfreq.and_eventually (hgrad_g.eventually (lt_mem_nhds (by linarith : L - ε < L)))).mono
        fun i ⟨hi_eq, hi_gt⟩ ↦ hi_gt.le.trans (hi_eq ▸ hjSeq_le i))
      (isBoundedUnder_le_of_abs hB_in)
    linarith
  exact hliminf_le.trans hL_le_limsup

/-- Pointwise finite supremum `x ↦ J.sup' hJ (fun j ↦ g j x)` of $C^1$ functions on
$\mathbb{R}^n$ is weakly upper semismooth. -/
theorem IsWeaklyUpperSemismooth.finset_sup'_of_contDiff {ι : Type*} {n : ℕ} {J : Finset ι}
    (hJ : J.Nonempty) {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j ∈ J, ContDiff ℝ 1 (g j)) :
    IsWeaklyUpperSemismooth (fun x ↦ J.sup' hJ (fun j ↦ g j x)) :=
  isWeaklyUpperSemismooth_of_active_inner_le
    (locallyLipschitz_finset_sup' hJ fun j hj ↦ (hg j hj).locallyLipschitz) hg
    fun y d _ hξ ↦ exists_active_inner_le_of_finset_sup' hJ hg y d hξ

/-- Pointwise finite infimum `x ↦ J.inf' hJ (fun j ↦ g j x)` of $C^1$ functions on
$\mathbb{R}^n$ is weakly upper semismooth. -/
theorem IsWeaklyUpperSemismooth.finset_inf'_of_contDiff {ι : Type*} {n : ℕ} {J : Finset ι}
    (hJ : J.Nonempty) {g : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ j ∈ J, ContDiff ℝ 1 (g j)) :
    IsWeaklyUpperSemismooth (fun x ↦ J.inf' hJ (fun j ↦ g j x)) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ J.inf' hJ (fun j ↦ g j x)
  have hneg_eq : -f = fun x ↦ J.sup' hJ (fun j ↦ (-g j) x) := by
    ext x; exact le_antisymm
      (neg_le.2 <| Finset.le_inf' hJ _ fun _ hj ↦ neg_le.1 <| Finset.le_sup' (fun k ↦ -g k x) hj)
      (Finset.sup'_le hJ _ fun _ hj ↦ neg_le_neg <| Finset.inf'_le (fun k ↦ g k x) hj)
  have hg_neg : ∀ j ∈ J, ContDiff ℝ 1 (-g j) := fun j hj ↦ (hg j hj).neg
  have hlip_neg : LocallyLipschitz (-f) :=
    hneg_eq ▸ locallyLipschitz_finset_sup' hJ fun j hj ↦ (hg_neg j hj).locallyLipschitz
  refine isWeaklyUpperSemismooth_of_active_inner_le (by simpa using hlip_neg.neg) hg
    fun y d ξ hξ ↦ ?_
  have hneg_mem : -ξ ∈ clarkeGradSubdiff (fun x ↦ J.sup' hJ (fun j ↦ (-g j) x)) y := by
    rw [← hneg_eq, clarkeGradSubdiff_neg]; exact neg_mem_neg.2 hξ
  obtain ⟨j, hjJ, hjact, hjle⟩ := exists_active_inner_le_of_finset_sup' hJ hg_neg y (-d) hneg_mem
  have h1 : -f y = J.sup' hJ (fun k ↦ -g k y) := by simpa using congrFun hneg_eq y
  have h2 : -g j y = J.sup' hJ (fun k ↦ -g k y) := hjact
  have hgrad_neg : gradient (-g j) y = -gradient (g j) y := by simp [gradient, fderiv_neg]
  rw [hgrad_neg, inner_neg_left, inner_neg_right, neg_neg, inner_neg_left, inner_neg_right,
    neg_neg] at hjle
  exact ⟨j, hjJ, by linarith, hjle⟩

/-- Binary maximum `x ↦ max (g₁ x) (g₂ x)` of two $C^1$ functions on $\mathbb{R}^n$ is weakly
upper semismooth. -/
theorem IsWeaklyUpperSemismooth.max_of_contDiff {n : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) :
    IsWeaklyUpperSemismooth (fun x ↦ max (g₁ x) (g₂ x)) := by
  let J : Finset Bool := Finset.cons false {true} (by decide)
  have hJ : J.Nonempty := Finset.cons_nonempty _
  have heq : (fun x ↦ J.sup' hJ (fun b ↦ Bool.rec g₁ g₂ b x)) = fun x ↦ max (g₁ x) (g₂ x) := by
    ext x; simp [J]
  exact heq ▸ IsWeaklyUpperSemismooth.finset_sup'_of_contDiff hJ fun b _ ↦ by cases b <;> assumption

/-- Binary minimum `x ↦ min (g₁ x) (g₂ x)` of two $C^1$ functions on $\mathbb{R}^n$ is weakly
upper semismooth. -/
theorem IsWeaklyUpperSemismooth.min_of_contDiff {n : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg₁ : ContDiff ℝ 1 g₁) (hg₂ : ContDiff ℝ 1 g₂) :
    IsWeaklyUpperSemismooth (fun x ↦ min (g₁ x) (g₂ x)) := by
  let J : Finset Bool := Finset.cons false {true} (by decide)
  have hJ : J.Nonempty := Finset.cons_nonempty _
  have heq : (fun x ↦ J.inf' hJ (fun b ↦ Bool.rec g₁ g₂ b x)) = fun x ↦ min (g₁ x) (g₂ x) := by
    ext x; simp [J]
  exact heq ▸ IsWeaklyUpperSemismooth.finset_inf'_of_contDiff hJ fun b _ ↦ by cases b <;> assumption

/-! ### Open-Ball Fixed-Radius Goldstein Non-USC Counterexample -/

private lemma clarkeGradSubdiff_eq_singleton_of_eventually_affine {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {y v : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hev : f =ᶠ[𝓝 y] fun z ↦ c + ⟪v, z⟫_ℝ) : clarkeGradSubdiff f y = {v} := by
  have haff : HasStrictFDerivAt (fun z ↦ c + ⟪v, z⟫_ℝ) (0 + innerSL ℝ v) y :=
    (hasStrictFDerivAt_const c y).add (innerSL ℝ v).hasStrictFDerivAt
  rw [zero_add] at haff
  exact (HasStrictFDerivAt.congr_of_eventuallyEq haff hev.symm).clarkeGradSubdiff_eq_singleton

/-- Counterexample showing that at fixed radius $\varepsilon = 1/2$, the open-ball Goldstein
$\varepsilon$-subdifferential $y \mapsto \partial_\varepsilon f(y)$ of the convex coercive
function $f(x) = |x_0 - 1/2|$ on $\mathbb{R}^1$ fails upper semicontinuity at $y = 0$. -/
theorem goldsteinOpenSubdiff_fixed_radius_not_usc_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0 - 1 / 2|
    ConvexOn ℝ Set.univ f ∧
      StandingAssumption (fun _ : Fin 1 ↦ f) 0 ∧
      goldsteinOpenSubdiff f (1 / 2) 0 = {EuclideanSpace.single 0 (-1)} ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
        EuclideanSpace.single 0 1 ∈
          goldsteinOpenSubdiff f (1 / 2) (EuclideanSpace.single 0 t)) ∧
      ¬ ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)),
        goldsteinOpenSubdiff f (1 / 2) y ⊆
          Metric.ball (EuclideanSpace.single 0 (-1)) 1 := by
  intro f
  have hnorm1 : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin : (a • x + b • y) 0 - 1 / 2 = a * (x 0 - 1 / 2) + b * (y 0 - 1 / 2) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    calc |((a • x + b • y) 0 - 1 / 2)|
        = |a * (x 0 - 1 / 2) + b * (y 0 - 1 / 2)| := by rw [hlin]
      _ ≤ |a * (x 0 - 1 / 2)| + |b * (y 0 - 1 / 2)| := abs_add_le _ _
      _ = a * |x 0 - 1 / 2| + b * |y 0 - 1 / 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hstand : StandingAssumption (fun _ : Fin 1 ↦ f) 0 := by
    refine ⟨fun _ ↦ IsWeaklyUpperSemismooth.of_convexOn hconv, 0,
      (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 1))) (r := 1)).subset
        fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, hnorm1, abs_le]
    have hx_le : |x 0 - 1 / 2| ≤ 1 / 2 := by simpa [f] using mem_sublevelSet_iff.1 hx
    rw [abs_le] at hx_le; exact ⟨by linarith, by linarith⟩
  let eNeg : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  let ePos : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hgold0 : goldsteinOpenSubdiff f (1 / 2) 0 = {eNeg} := by
    have hU_open : IsOpen {z : EuclideanSpace ℝ (Fin 1) | z 0 < 1 / 2} :=
      isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
    have hclarke_neg : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
        clarkeGradSubdiff f y = {eNeg} := fun y hy ↦ by
      have h2 : |y 0| < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right, hnorm1] using hy
      refine clarkeGradSubdiff_eq_singleton_of_eventually_affine (c := 1 / 2) ?_
      filter_upwards [hU_open.mem_nhds (by linarith [le_abs_self (y 0)] : y 0 < 1 / 2)] with z hz
      simp only [f, abs_of_neg (sub_neg.2 hz), eNeg, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real]; ring
    have hunion : (⋃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
        clarkeGradSubdiff f y) = {eNeg} := by
      ext g; simp only [mem_iUnion, mem_singleton_iff]
      refine ⟨fun ⟨y, hy, hg⟩ ↦ mem_singleton_iff.1 (hclarke_neg y hy ▸ hg),
        fun hg ↦ ⟨0, Metric.mem_ball_self (by norm_num), ?_⟩⟩
      rwa [hclarke_neg 0 (Metric.mem_ball_self (by norm_num)), mem_singleton_iff]
    rw [goldsteinOpenSubdiff_def, hunion, convexHull_singleton, isClosed_singleton.closure_eq]
  have hgold_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ePos ∈ goldsteinOpenSubdiff f (1 / 2) (EuclideanSpace.single 0 t) := fun t ht ↦ by
    let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 + t / 2)
    have hw0 : w 0 = 1 / 2 + t / 2 := by simp [w]
    have hw_ball : w ∈ Metric.ball (EuclideanSpace.single 0 t) (1 / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, hnorm1]
      have hsub0 : (w - EuclideanSpace.single (0 : Fin 1) t) 0 = 1 / 2 - t / 2 := by simp [w]; ring
      rw [hsub0, abs_of_pos (by linarith [ht.2])]; linarith [ht.1]
    have hV_open : IsOpen {z : EuclideanSpace ℝ (Fin 1) | 1 / 2 < z 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    have hclarke_pos : clarkeGradSubdiff f w = {ePos} := by
      refine clarkeGradSubdiff_eq_singleton_of_eventually_affine (c := -1 / 2) ?_
      filter_upwards [hV_open.mem_nhds (by linarith [ht.1, hw0] : 1 / 2 < w 0)] with z hz
      simp only [f, abs_of_pos (sub_pos.2 hz), ePos, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real]; ring
    exact mem_goldsteinOpenSubdiff_of_mem_clarkeGradSubdiff hw_ball
      (hclarke_pos ▸ mem_singleton ePos)
  refine ⟨hconv, hstand, hgold0, hgold_pos, fun hev ↦ ?_⟩
  have hsingle_smul : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) = fun t ↦ t • ePos := by
    ext t i; fin_cases i; simp [ePos]
  have hcont_single : Continuous (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) :=
    hsingle_smul ▸ continuous_id.smul continuous_const
  have hev_t : ∀ᶠ t : ℝ in 𝓝 0,
      goldsteinOpenSubdiff f (1 / 2) (EuclideanSpace.single 0 t) ⊆ Metric.ball eNeg 1 := by
    have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by simp
    exact (hcont_single.tendsto 0).eventually (h0.symm ▸ hev)
  obtain ⟨r, hr, hball_r⟩ := Metric.mem_nhds_iff.1 hev_t
  let t₀ : ℝ := min (r / 2) (1 / 4)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hr) (by norm_num)
  have ht₀_r : t₀ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hmem := hball_r ht₀_r (hgold_pos t₀ ⟨ht₀_pos, (min_le_right _ _).trans_lt (by norm_num)⟩)
  rw [Metric.mem_ball, dist_eq_norm, hnorm1,
    show (ePos - eNeg) 0 = 2 by simp [ePos, eNeg]; norm_num] at hmem
  norm_num at hmem

end Papers.arxiv_2406_14905
