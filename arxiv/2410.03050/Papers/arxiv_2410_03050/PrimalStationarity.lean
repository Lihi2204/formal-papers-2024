module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Romero, Damián Fernández, and Germán
   Ariel Torres, "Enhancing sharp augmented Lagrangian methods with smoothing techniques for
   nonlinear programming", arXiv:2410.03050 (v1), https://arxiv.org/abs/2410.03050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Formalization license: Apache-2.0.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Papers.arxiv_2410_03050.Barrier

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Inexact Stationarity Existence, Multiplier-Box Projection, and Inexact Algorithm Sequences

Existence of inexact stationary points for the barrier-regularized smoothing function
$\hat{L}^s_{\lambda, r}$ and its primal subproblems via Ekeland's variational principle, orthogonal
projection onto safeguarded multiplier boxes $[\lambda_{\min}, \lambda_{\max}]^m$ via
`Metric.nearestPointProj`, and execution predicates and penalty-sequence lemmas for the fixed- and
varying-smoothing inexact sharp augmented Lagrangian methods under standard Lean axioms.

## Main declarations

- **Ekeland existence**:
  `Papers.arxiv_2410_03050.exists_inexact_stationary_barrierAugLag`,
  `Papers.arxiv_2410_03050.exists_inexact_primal_stationary_smoothAugLag`.
- **Multiplier box & orthogonal projection**:
  `Papers.arxiv_2410_03050.multiplierBox`,
  `Papers.arxiv_2410_03050.isCompact_multiplierBox`,
  `Papers.arxiv_2410_03050.nearestPointProj_multiplierBox_eq_clamp`,
  `Papers.arxiv_2410_03050.nearestPointProj_multiplierBox_apply`,
  `Papers.arxiv_2410_03050.nearestPointProj_multiplierBox_eq_self`,
  `Papers.arxiv_2410_03050.lipschitzWith_nearestPointProj_multiplierBox`,
  `Papers.arxiv_2410_03050.continuous_nearestPointProj_multiplierBox`.
- **Inexact algorithm sequences & penalty behavior**:
  `Papers.arxiv_2410_03050.kktResidual`,
  `Papers.arxiv_2410_03050.IsFixedSmoothSeq`,
  `Papers.arxiv_2410_03050.IsVaryingSmoothSeq`,
  `Papers.arxiv_2410_03050.exists_isFixedSmoothSeq`,
  `Papers.arxiv_2410_03050.exists_isVaryingSmoothSeq`,
  `Papers.arxiv_2410_03050.penalty_pos_and_monotone`,
  `Papers.arxiv_2410_03050.isBounded_penalty_iff_eventually_const`,
  `Papers.arxiv_2410_03050.tendsto_penalty_atTop_of_not_isBounded`.

## Source correspondence

Corresponds to `paper_ROMERO.tex` (`arXiv:2410.03050v1`):
Section 3 and Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_03050

open Filter Optimization Set
open scoped Topology BigOperators Gradient InnerProductSpace

section Existence
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)

private lemma norm_gradient_le_of_ekeland_local_min
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : E → ℝ} {S : Set E} {y : E} (hS_nhds : S ∈ 𝓝 y) (hψ : DifferentiableAt ℝ ψ y)
    {ε : ℝ} (hε : 0 < ε) (hmin : ∀ z ∈ S, z ≠ y → ψ y < ψ z + ε * dist z y) :
    ‖∇ ψ y‖ ≤ ε := by
  have hinner : ∀ v : E, -(ε * ‖v‖) ≤ ⟪∇ ψ y, v⟫_ℝ := fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have htend_pt : Tendsto (fun α : ℝ ↦ y + α • v) (𝓝[>] 0) (𝓝 y) := by
        have hcont : ContinuousAt (fun α : ℝ ↦ y + α • v) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hline : HasDerivAt (fun α : ℝ ↦ ψ (y + α • v)) ⟪∇ ψ y, v⟫_ℝ 0 := by
        have harg : HasDerivAt (fun α : ℝ ↦ y + α • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
        have hψ0 : HasFDerivAt ψ (fderiv ℝ ψ y) (y + (0 : ℝ) • v) := by simpa using hψ.hasFDerivAt
        rw [inner_gradient_left]; exact hψ0.comp_hasDerivAt 0 harg
      have hslope : Tendsto (fun α : ℝ ↦ (ψ (y + α • v) - ψ y) / α)
          (𝓝[>] (0 : ℝ)) (𝓝 ⟪∇ ψ y, v⟫_ℝ) := by
        refine ((hasDerivAt_iff_tendsto_slope.1 hline).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).congr' ?_
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with α _; simp [slope_def_field]
      refine ge_of_tendsto hslope ?_
      filter_upwards [htend_pt.eventually hS_nhds,
        self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with α hαS hαpos
      have hne : y + α • v ≠ y := fun heq ↦
        (smul_eq_zero.1 (by simpa using congr_arg (· - y) heq)).elim hαpos.ne' hv
      have hlt := hmin (y + α • v) hαS hne
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hαpos.le] at hlt
      rw [le_div_iff₀ hαpos]; linarith
  have hneg := hinner (-∇ ψ y)
  rw [norm_neg, inner_neg_right, real_inner_self_eq_norm_sq] at hneg
  by_cases h0 : ∇ ψ y = 0
  · simp [h0, hε.le]
  · have hpos : 0 < ‖∇ ψ y‖ := norm_pos_iff.2 h0; nlinarith

private lemma smoothAugLagReal_ge_of_bdd {f : Rn → ℝ} {h : Rn → Rm} {κf κh : ℝ}
    (hκf : ∀ x, κf ≤ f x) (hκh : ∀ x, ‖h x‖ ≤ κh) (lam : Rm) {r : ℝ} (hr : 0 < r)
    {z : WithLp 2 (Rn × ℝ)} (hz : 0 < z.ofLp.2) :
    κf - ‖lam‖ * κh ≤ smoothAugLagReal f h lam r z := by
  have hfx := hκf z.ofLp.1; have hhx := hκh z.ofLp.1
  have hsharp := sharpAugLag_le_smoothAugLagReal f h lam hr z.ofLp.1 hz
  have hcs : -⟪lam, h z.ofLp.1⟫_ℝ ≤ ‖lam‖ * ‖h z.ofLp.1‖ := by
    linarith [(abs_le.1 (abs_real_inner_le_norm lam (h z.ofLp.1))).1]
  have hnorm_mul := mul_le_mul_of_nonneg_left hhx (norm_nonneg lam)
  have hrnorm : 0 ≤ r * ‖h z.ofLp.1‖ := mul_nonneg hr.le (norm_nonneg _)
  simp only [sharpAugLag_apply] at hsharp; linarith

/-- Existence of an inexact stationary point $(x(s), t(s))$ with $t(s) > 0$ for
$\hat{L}^s_{\lambda, r}$ whenever $f$ is bounded below and $h$ is bounded. -/
theorem exists_inexact_stationary_barrierAugLag {f : Rn → ℝ} {h : Rn → Rm}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (hf_bdd : BddBelow (Set.range f))
    (hh_bdd : Bornology.IsBounded (Set.range h)) (lam : Rm) {r s ε : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε) :
    ∃ (x : Rn) (t : ℝ), 0 < t ∧
      ‖∇ (barrierAugLagReal f h lam r s) (WithLp.toLp 2 (x, t))‖ ≤ ε := by
  obtain ⟨κf, hκf⟩ := hf_bdd; obtain ⟨κh, hκh⟩ := hh_bdd.exists_norm_le
  let B : ℝ := κf - ‖lam‖ * κh
  have hlow_all : ∀ z : WithLp 2 (Rn × ℝ), 0 < z.ofLp.2 → B ≤ smoothAugLagReal f h lam r z :=
    fun z hz ↦ smoothAugLagReal_ge_of_bdd (fun x ↦ hκf ⟨x, rfl⟩) (fun x ↦ hκh _ ⟨x, rfl⟩) lam hr hz
  let z₀ : WithLp 2 (Rn × ℝ) := WithLp.toLp 2 (0, s)
  let M₀ : ℝ := barrierAugLagReal f h lam r s z₀
  have hM₀_ge : B + r * s / 2 ≤ M₀ := by
    have hs_low := hlow_all z₀ (by simpa [z₀] using hs)
    have hbar_eq : (r / (2 * z₀.ofLp.2)) * s ^ 2 = r * s / 2 := by simp only [z₀]; field_simp
    simp only [M₀, barrierAugLagReal_apply]; linarith
  have hrs : 0 < r * s / 2 := by positivity
  have hM₀B : 0 < M₀ - B + 1 := by linarith
  let δ : ℝ := (r * s ^ 2) / (2 * (M₀ - B + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_s : δ < s := by dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  let S : Set (WithLp 2 (Rn × ℝ)) := {z | δ / 2 ≤ z.ofLp.2}
  have hS_comp : CompleteSpace S :=
    (isClosed_Ici.preimage (WithLp.sndL 2 ℝ Rn ℝ).continuous).completeSpace_coe
  have hz₀_mem : z₀ ∈ S := by simp only [S, mem_ofPred_eq, z₀]; linarith
  let φ : S → ℝ := fun z ↦ barrierAugLagReal f h lam r s z.1
  have hφ_eq : φ = fun z : S ↦
      smoothAugLagReal f h lam r z.1 + (r / (2 * z.1.ofLp.2)) * s ^ 2 :=
    funext fun z ↦ barrierAugLagReal_apply f h lam r s z.1
  have hφ_cont : Continuous φ := by
    rw [hφ_eq]; refine continuous_iff_continuousAt.2 fun z ↦ ?_
    have hz_pos : 0 < z.1.ofLp.2 := lt_of_lt_of_le (by linarith) z.2
    exact ((continuousAt_smoothAugLagReal hf.continuous hh.continuous lam r hz_pos).add
      ((continuousAt_const.div (continuousAt_const.mul
        (WithLp.sndL 2 ℝ Rn ℝ).continuous.continuousAt)
        (mul_ne_zero two_ne_zero hz_pos.ne')).mul continuousAt_const)).comp
      continuousAt_subtype_val
  have hφ_bdd : BddBelow (Set.range φ) := ⟨B, by
    rintro _ ⟨z, rfl⟩
    have hz_pos : 0 < z.1.ofLp.2 := lt_of_lt_of_le (by linarith) z.2
    have h1 := hlow_all z.1 hz_pos; have h2 : 0 ≤ (r / (2 * z.1.ofLp.2)) * s ^ 2 := by positivity
    simp only [φ, barrierAugLagReal_apply]; linarith⟩
  obtain ⟨y, _, hy_min⟩ :=
    hφ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hε ⟨z₀, hz₀_mem⟩
  have hy_pos : 0 < y.1.ofLp.2 := lt_of_lt_of_le (by linarith) y.2
  have hy_le_M₀ : φ y ≤ M₀ := by
    have hM : φ ⟨z₀, hz₀_mem⟩ = M₀ := rfl
    linarith [mul_nonneg hε.le (dist_nonneg (x := y) (y := ⟨z₀, hz₀_mem⟩))]
  have hy_gt_delta : δ < y.1.ofLp.2 := by
    have h1 := hlow_all y.1 hy_pos
    have hbar_le : (r / (2 * y.1.ofLp.2)) * s ^ 2 ≤ M₀ - B := by
      simp only [φ, barrierAugLagReal_apply] at hy_le_M₀; linarith
    have hbar_lt : (r * s ^ 2) / (2 * y.1.ofLp.2) < M₀ - B + 1 := by
      linarith [show (r / (2 * y.1.ofLp.2)) * s ^ 2 = (r * s ^ 2) / (2 * y.1.ofLp.2) by ring]
    rw [div_lt_iff₀ (by positivity)] at hbar_lt
    dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hS_nhds : S ∈ 𝓝 y.1 := mem_nhds_iff.2 ⟨{z | δ / 2 < z.ofLp.2},
    fun z (hz : δ / 2 < z.ofLp.2) ↦ le_of_lt hz,
    isOpen_Ioi.preimage (WithLp.sndL 2 ℝ Rn ℝ).continuous,
    by simpa using (by linarith : δ / 2 < y.1.ofLp.2)⟩
  have hdiff_bar : DifferentiableAt ℝ (barrierAugLagReal f h lam r s) y.1 :=
    (hasGradientAt_barrierAugLagReal (hf y.1.ofLp.1) (hh y.1.ofLp.1) lam r s
      hy_pos).differentiableAt
  exact ⟨y.1.ofLp.1, y.1.ofLp.2, hy_pos,
    norm_gradient_le_of_ekeland_local_min hS_nhds hdiff_bar hε fun z hz hne ↦ by
      have hne' : (⟨z, hz⟩ : S) ≠ y := fun h ↦ hne (congr_arg Subtype.val h)
      simpa [φ, Subtype.dist_eq] using hy_min ⟨z, hz⟩ hne'⟩

/-- Existence of an inexact primal stationary point $x$ with
$\|\nabla_x \tilde{L}_{\lambda, r}(x, t)\| \le \varepsilon$ for fixed $t > 0$ when $f$ is
bounded below and $h$ is bounded. -/
theorem exists_inexact_primal_stationary_smoothAugLag {f : Rn → ℝ} {h : Rn → Rm}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (hf_bdd : BddBelow (Set.range f))
    (hh_bdd : Bornology.IsBounded (Set.range h)) (lam : Rm) {r t ε : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hε : 0 < ε) :
    ∃ x : Rn, ‖smoothAugLagPrimalGrad f h lam r x t‖ ≤ ε := by
  obtain ⟨κf, hκf⟩ := hf_bdd; obtain ⟨κh, hκh⟩ := hh_bdd.exists_norm_le
  let φ : Rn → ℝ := fun x ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (x, t))
  have hφ_diff : Differentiable ℝ φ := fun x ↦
    (hasGradientAt_smoothAugLagReal_fst (hf x) (hh x) lam r ht).differentiableAt
  have hφ_bdd : BddBelow (Set.range φ) := ⟨κf - ‖lam‖ * κh, by
    rintro _ ⟨x, rfl⟩
    exact smoothAugLagReal_ge_of_bdd (fun y ↦ hκf ⟨y, rfl⟩) (fun y ↦ hκh _ ⟨y, rfl⟩) lam hr ht⟩
  obtain ⟨y, _, hy_min⟩ :=
    hφ_diff.continuous.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist
      hφ_bdd hε (0 : Rn)
  exact ⟨y, by simpa [smoothAugLagPrimalGrad_apply, φ] using
    norm_gradient_le_of_ekeland_local_min univ_mem (hφ_diff y) hε fun z _ hne ↦ hy_min z hne⟩

end Existence

section InexactAlgorithmModels
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)

/-- Box $[\lambda_{\min}, \lambda_{\max}]^m \subseteq \mathbb{R}^m$ for safeguarded Lagrange
multipliers. -/
def multiplierBox (lamMin lamMax : ℝ) : Set Rm :=
  {w : Rm | ∀ i : Fin m, lamMin ≤ w i ∧ w i ≤ lamMax}

/-- Definitional unfolding of `multiplierBox`. -/
theorem multiplierBox_def (lamMin lamMax : ℝ) :
    multiplierBox (m := m) lamMin lamMax =
      {w : Rm | ∀ i : Fin m, lamMin ≤ w i ∧ w i ≤ lamMax} := by rfl

@[simp, grind =] theorem mem_multiplierBox_iff {lamMin lamMax : ℝ} {w : Rm} :
    w ∈ multiplierBox (m := m) lamMin lamMax ↔ ∀ i : Fin m, lamMin ≤ w i ∧ w i ≤ lamMax := by rfl

/-- Nonemptiness of `multiplierBox` when $\lambda_{\min} \le \lambda_{\max}$. -/
theorem nonempty_multiplierBox {lamMin lamMax : ℝ} (hlu : lamMin ≤ lamMax) :
    (multiplierBox (m := m) lamMin lamMax).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ lamMin), fun _ ↦ ⟨le_rfl, hlu⟩⟩

/-- Closedness of `multiplierBox`. -/
theorem isClosed_multiplierBox (lamMin lamMax : ℝ) :
    IsClosed (multiplierBox (m := m) lamMin lamMax) := by
  have heq : multiplierBox (m := m) lamMin lamMax =
      ⋂ i : Fin m, (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' Set.Icc lamMin lamMax := by
    ext w; simp [multiplierBox]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Boundedness of `multiplierBox`. -/
theorem isBounded_multiplierBox (lamMin lamMax : ℝ) :
    Bornology.IsBounded (multiplierBox (m := m) lamMin lamMax) := by
  let B : ℝ := max |lamMin| |lamMax|
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (m * B ^ 2), fun w hw ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _)]; refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : ∑ i : Fin m, ‖w i‖ ^ 2 ≤ ∑ _i : Fin m, B ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    have habs : |w i| ≤ B := abs_le.2 ⟨by
      linarith [(hw i).1, neg_abs_le lamMin, le_max_left |lamMin| |lamMax|],
      by linarith [(hw i).2, le_abs_self lamMax, le_max_right |lamMin| |lamMax|]⟩
    exact sq_le_sq' (by linarith [abs_nonneg (w i), (abs_le.1 habs).1]) (abs_le.1 habs).2
  simpa using hsum

/-- Compactness of `multiplierBox` in $\mathbb{R}^m$. -/
theorem isCompact_multiplierBox (lamMin lamMax : ℝ) :
    IsCompact (multiplierBox (m := m) lamMin lamMax) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_multiplierBox lamMin lamMax)
    (isBounded_multiplierBox lamMin lamMax)

private lemma clamp_of_le_left {a b u : ℝ} (_hab : a ≤ b) (hu : u ≤ a) :
    max a (min b u) = a := max_eq_left (min_le_of_right_le hu)

private lemma clamp_of_mem_Icc {a b u : ℝ} (hu₁ : a ≤ u) (hu₂ : u ≤ b) :
    max a (min b u) = u := by rw [min_eq_right hu₂, max_eq_right hu₁]

private lemma clamp_of_ge_right {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) :
    max a (min b u) = b := by rw [min_eq_left hu, max_eq_right hab]

private lemma sq_clamp_le {a b z q : ℝ} (hab : a ≤ b) (hq₁ : a ≤ q) (hq₂ : q ≤ b) :
    (z - max a (min b z)) ^ 2 + (max a (min b z) - q) ^ 2 ≤ (z - q) ^ 2 := by
  have hprod : 0 ≤ (z - max a (min b z)) * (max a (min b z) - q) := by
    rcases le_total z a with hza | haz
    · rw [clamp_of_le_left hab hza]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · rcases le_total z b with hzb | hbz
      · rw [clamp_of_mem_Icc haz hzb, sub_self, zero_mul]
      · rw [clamp_of_ge_right hab hbz]; exact mul_nonneg (by linarith) (by linarith)
  nlinarith

private lemma abs_clamp_sub_le {a b u v : ℝ} (hab : a ≤ b) :
    |max a (min b u) - max a (min b v)| ≤ |u - v| := by
  have h1 := le_abs_self (u - v); have h2 := neg_abs_le (u - v)
  rcases le_total u a with hua | hau <;> rcases le_total v a with hva | hav
  · rw [clamp_of_le_left hab hua, clamp_of_le_left hab hva, sub_self, abs_zero]
    exact abs_nonneg _
  · rcases le_total v b with hvb | hbv
    · rw [clamp_of_le_left hab hua, clamp_of_mem_Icc hav hvb, abs_le]; constructor <;> linarith
    · rw [clamp_of_le_left hab hua, clamp_of_ge_right hab hbv, abs_le]; constructor <;> linarith
  · rcases le_total u b with hub | hbu
    · rw [clamp_of_mem_Icc hau hub, clamp_of_le_left hab hva, abs_le]; constructor <;> linarith
    · rw [clamp_of_ge_right hab hbu, clamp_of_le_left hab hva, abs_le]; constructor <;> linarith
  · rcases le_total u b with hub | hbu <;> rcases le_total v b with hvb | hbv
    · rw [clamp_of_mem_Icc hau hub, clamp_of_mem_Icc hav hvb]
    · rw [clamp_of_mem_Icc hau hub, clamp_of_ge_right hab hbv, abs_le]; constructor <;> linarith
    · rw [clamp_of_ge_right hab hbu, clamp_of_mem_Icc hav hvb, abs_le]; constructor <;> linarith
    · rw [clamp_of_ge_right hab hbu, clamp_of_ge_right hab hbv, sub_self, abs_zero]
      exact abs_nonneg _

/-- Orthogonal projection `Metric.nearestPointProj` onto `multiplierBox lamMin lamMax` coincides
coordinatewise with clamping `max lamMin (min lamMax (z i))` when $\lambda_{\min} \le
\lambda_{\max}$. -/
theorem nearestPointProj_multiplierBox_eq_clamp {lamMin lamMax : ℝ} (hlu : lamMin ≤ lamMax)
    (z : Rm) :
    Metric.nearestPointProj (multiplierBox (m := m) lamMin lamMax) z =
      WithLp.toLp 2 (fun i ↦ max lamMin (min lamMax (z i))) := by
  let S : Set Rm := multiplierBox (m := m) lamMin lamMax
  let p : Rm := WithLp.toLp 2 (fun i ↦ max lamMin (min lamMax (z i)))
  have hp_mem : p ∈ S := fun i ↦ ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  have hpyth : ∀ q ∈ S, ‖z - p‖ ^ 2 + ‖p - q‖ ^ 2 ≤ ‖z - q‖ ^ 2 := fun q hq ↦ by
    simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpi : p i = max lamMin (min lamMax (z i)) := rfl
    simp only [PiLp.sub_apply, hpi]
    exact sq_clamp_le hlu (hq i).1 (hq i).2
  have hp_proj : p ∈ Metric.metricProjSet S z := by
    rw [Metric.mem_metricProjSet_iff_norm]
    exact ⟨hp_mem, fun q hq ↦ le_of_sq_le_sq (by linarith [hpyth q hq, sq_nonneg ‖p - q‖])
      (norm_nonneg _)⟩
  have hunp : z ∈ Metric.unpSet S := by
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
    refine ⟨p, hp_proj, fun q (hq : q ∈ Metric.metricProjSet S z) ↦ ?_⟩
    rw [Metric.mem_metricProjSet_iff_norm] at hq
    have hle := pow_le_pow_left₀ (norm_nonneg _) (hq.2 p hp_mem) 2
    have hzero : ‖p - q‖ ^ 2 ≤ 0 := by linarith [hpyth q hq.1]
    exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hzero (sq_nonneg _))))).symm
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hp_proj).symm

/-- Coordinate evaluation of `Metric.nearestPointProj (multiplierBox lamMin lamMax)`. -/
theorem nearestPointProj_multiplierBox_apply {lamMin lamMax : ℝ} (hlu : lamMin ≤ lamMax)
    (z : Rm) (i : Fin m) :
    Metric.nearestPointProj (multiplierBox (m := m) lamMin lamMax) z i =
      max lamMin (min lamMax (z i)) := by
  rw [nearestPointProj_multiplierBox_eq_clamp hlu z]

/-- Fixed-point property of `Metric.nearestPointProj` on `multiplierBox`. -/
theorem nearestPointProj_multiplierBox_eq_self {lamMin lamMax : ℝ} (hlu : lamMin ≤ lamMax)
    {z : Rm} (hz : z ∈ multiplierBox (m := m) lamMin lamMax) :
    Metric.nearestPointProj (multiplierBox (m := m) lamMin lamMax) z = z := by
  ext i
  rw [nearestPointProj_multiplierBox_apply hlu z i, min_eq_right (hz i).2, max_eq_right (hz i).1]

/-- Non-expansiveness (`LipschitzWith 1`) of orthogonal projection onto `multiplierBox`. -/
theorem lipschitzWith_nearestPointProj_multiplierBox {lamMin lamMax : ℝ} (hlu : lamMin ≤ lamMax) :
    LipschitzWith 1 (Metric.nearestPointProj (multiplierBox (m := m) lamMin lamMax)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simp only [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, nearestPointProj_multiplierBox_apply hlu]
  exact sq_le_sq.2 (abs_clamp_sub_le hlu)

/-- Continuity of orthogonal projection onto `multiplierBox`. -/
theorem continuous_nearestPointProj_multiplierBox {lamMin lamMax : ℝ} (hlu : lamMin ≤ lamMax) :
    Continuous (Metric.nearestPointProj (multiplierBox (m := m) lamMin lamMax)) :=
  (lipschitzWith_nearestPointProj_multiplierBox hlu).continuous

/-- Membership of `Metric.nearestPointProj` in `multiplierBox` when $\lambda_{\min} \le
\lambda_{\max}$. -/
theorem nearestPointProj_mem_multiplierBox {lamMin lamMax : ℝ} (hlu : lamMin ≤ lamMax) (z : Rm) :
    Metric.nearestPointProj (multiplierBox (m := m) lamMin lamMax) z ∈
      multiplierBox (m := m) lamMin lamMax := by
  rw [nearestPointProj_multiplierBox_eq_clamp hlu z, mem_multiplierBox_iff]
  exact fun _ ↦ ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩

/-- Stopping-criterion KKT residual
$\sqrt{\|\nabla_x \tilde{L}_{\bar{\lambda}, r}(x, t)\|^2 + \|h(x)\|^2}$. -/
noncomputable def kktResidual (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ)
    (x : Rn) (t : ℝ) : ℝ :=
  Real.sqrt (‖smoothAugLagPrimalGrad f h lam r x t‖ ^ 2 + ‖h x‖ ^ 2)

/-- Definitional unfolding of `kktResidual`. -/
theorem kktResidual_def (f : Rn → ℝ) (h : Rn → Rm) :
    kktResidual f h = fun lam r x t ↦
      Real.sqrt (‖smoothAugLagPrimalGrad f h lam r x t‖ ^ 2 + ‖h x‖ ^ 2) := by rfl

@[simp, grind =] theorem kktResidual_apply (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r : ℝ) (x : Rn) (t : ℝ) :
    kktResidual f h lam r x t =
      Real.sqrt (‖smoothAugLagPrimalGrad f h lam r x t‖ ^ 2 + ‖h x‖ ^ 2) := by rfl

/-- Infinite sequence generated by the inexact sharp augmented Lagrangian method with fixed
per-step smoothing parameter $t_{k+1} = \sqrt{\|h(x^k)\|^2 + s_k^2}$. -/
def IsFixedSmoothSeq (f : Rn → ℝ) (h : Rn → Rm) (lamMin lamMax τ γ : ℝ)
    (ε s : ℕ → ℝ) (x : ℕ → Rn) (t r : ℕ → ℝ) (lam lamBar : ℕ → Rm) : Prop :=
  lamMin < lamMax ∧ 0 < τ ∧ τ < 1 ∧ 1 < γ ∧
  0 < t 0 ∧ 0 < r 0 ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
  (∀ k, 0 < s k) ∧ Bornology.IsBounded (Set.range s) ∧
  (∀ k, lamBar k ∈ multiplierBox lamMin lamMax) ∧
  (∀ k, t (k + 1) = Real.sqrt (‖h (x k)‖ ^ 2 + (s k) ^ 2)) ∧
  (∀ k, ‖smoothAugLagPrimalGrad f h (lamBar k) (r k) (x (k + 1)) (t (k + 1))‖ ≤ ε k) ∧
  (∀ k, lam (k + 1) = lamBar k + (r k / t (k + 1)) • h (x (k + 1))) ∧
  (∀ k, r (k + 1) = if ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ then r k else γ * r k)

/-- Definitional unfolding of `IsFixedSmoothSeq`. -/
theorem isFixedSmoothSeq_def (f : Rn → ℝ) (h : Rn → Rm) (lamMin lamMax τ γ : ℝ)
    (ε s : ℕ → ℝ) (x : ℕ → Rn) (t r : ℕ → ℝ) (lam lamBar : ℕ → Rm) :
    IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar =
      (lamMin < lamMax ∧ 0 < τ ∧ τ < 1 ∧ 1 < γ ∧
      0 < t 0 ∧ 0 < r 0 ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, 0 < s k) ∧ Bornology.IsBounded (Set.range s) ∧
      (∀ k, lamBar k ∈ multiplierBox lamMin lamMax) ∧
      (∀ k, t (k + 1) = Real.sqrt (‖h (x k)‖ ^ 2 + (s k) ^ 2)) ∧
      (∀ k, ‖smoothAugLagPrimalGrad f h (lamBar k) (r k) (x (k + 1)) (t (k + 1))‖ ≤ ε k) ∧
      (∀ k, lam (k + 1) = lamBar k + (r k / t (k + 1)) • h (x (k + 1))) ∧
      (∀ k, r (k + 1) = if ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ then r k else γ * r k)) := by rfl

/-- Infinite sequence generated by the inexact sharp augmented Lagrangian method with jointly
updated smoothing parameter $(x^{k+1}, t_{k+1}) \in \mathbb{R}^n \times \mathbb{R}_{++}$. -/
def IsVaryingSmoothSeq (f : Rn → ℝ) (h : Rn → Rm) (lamMin lamMax τ γ : ℝ)
    (ε s : ℕ → ℝ) (x : ℕ → Rn) (t r : ℕ → ℝ) (lam lamBar : ℕ → Rm) : Prop :=
  lamMin < lamMax ∧ 0 < τ ∧ τ < 1 ∧ 1 < γ ∧
  0 < t 0 ∧ 0 < r 0 ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
  (∀ k, 0 < s k) ∧ Bornology.IsBounded (Set.range s) ∧
  (∀ k, lamBar k ∈ multiplierBox lamMin lamMax) ∧
  (∀ k, 0 < t (k + 1)) ∧
  (∀ k, ‖∇ (barrierAugLagReal f h (lamBar k) (r k) (s k))
    (WithLp.toLp 2 (x (k + 1), t (k + 1)))‖ ≤ ε k) ∧
  (∀ k, lam (k + 1) = lamBar k + (r k / t (k + 1)) • h (x (k + 1))) ∧
  (∀ k, r (k + 1) = if ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ then r k else γ * r k)

/-- Definitional unfolding of `IsVaryingSmoothSeq`. -/
theorem isVaryingSmoothSeq_def (f : Rn → ℝ) (h : Rn → Rm) (lamMin lamMax τ γ : ℝ)
    (ε s : ℕ → ℝ) (x : ℕ → Rn) (t r : ℕ → ℝ) (lam lamBar : ℕ → Rm) :
    IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar =
      (lamMin < lamMax ∧ 0 < τ ∧ τ < 1 ∧ 1 < γ ∧
      0 < t 0 ∧ 0 < r 0 ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ k, 0 < s k) ∧ Bornology.IsBounded (Set.range s) ∧
      (∀ k, lamBar k ∈ multiplierBox lamMin lamMax) ∧
      (∀ k, 0 < t (k + 1)) ∧
      (∀ k, ‖∇ (barrierAugLagReal f h (lamBar k) (r k) (s k))
        (WithLp.toLp 2 (x (k + 1), t (k + 1)))‖ ≤ ε k) ∧
      (∀ k, lam (k + 1) = lamBar k + (r k / t (k + 1)) • h (x (k + 1))) ∧
      (∀ k, r (k + 1) = if ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ then r k else γ * r k)) := by rfl

/-- Positivity and monotonicity of a penalty sequence updated by $r_{k+1} = r_k$ when
$\|h(x^{k+1})\| \le \tau \|h(x^k)\|$ and $r_{k+1} = \gamma r_k$ otherwise ($r_0 > 0$, $\gamma > 1$).
-/
theorem penalty_pos_and_monotone (h : Rn → Rm) {τ γ : ℝ} (hγ : 1 < γ) {x : ℕ → Rn}
    {r : ℕ → ℝ} (hr0 : 0 < r 0)
    (hstep : ∀ k, r (k + 1) = if ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ then r k else γ * r k) :
    (∀ k, r 0 ≤ r k ∧ 0 < r k) ∧ Monotone r := by
  have hle_succ : ∀ k, r k ≤ r (k + 1) ∧ 0 < r k := by
    intro k; induction k with
    | zero =>
      refine ⟨?_, hr0⟩; rw [hstep 0]; split_ifs
      · exact le_rfl
      · nlinarith
    | succ k ih =>
      have hkpos : 0 < r (k + 1) := lt_of_lt_of_le ih.2 ih.1
      refine ⟨?_, hkpos⟩; rw [hstep (k + 1)]; split_ifs
      · exact le_rfl
      · nlinarith
  have hmono : Monotone r := monotone_nat_of_le_succ fun k ↦ (hle_succ k).1
  exact ⟨fun k ↦ ⟨hmono (Nat.zero_le k), (hle_succ k).2⟩, hmono⟩

/-- Boundedness of the multiplicative penalty sequence holds iff $r_k$ eventually stabilizes and
$\|h(x^{k+1})\| \le \tau \|h(x^k)\|$ holds for all sufficiently large $k$. -/
theorem isBounded_penalty_iff_eventually_const (h : Rn → Rm) {τ γ : ℝ} (hγ : 1 < γ)
    {x : ℕ → Rn} {r : ℕ → ℝ} (hr0 : 0 < r 0)
    (hstep : ∀ k, r (k + 1) = if ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ then r k else γ * r k) :
    Bornology.IsBounded (Set.range r) ↔
      ∃ k₀ : ℕ, ∀ k ≥ k₀, r k = r k₀ ∧ ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ := by
  obtain ⟨hpos, hmono⟩ := penalty_pos_and_monotone h hγ hr0 hstep
  refine ⟨fun hbdd ↦ ?_, fun ⟨k₀, hk₀⟩ ↦ ?_⟩
  · by_cases hall : ∃ k₀ : ℕ, ∀ k ≥ k₀, ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖
    · obtain ⟨k₀, hcontr⟩ := hall
      have hconst : ∀ d : ℕ, r (k₀ + d) = r k₀ := by
        intro d; induction d with
        | zero => simp
        | succ d ih =>
          rw [← Nat.add_assoc, hstep (k₀ + d),
            ite_eq_left_iff.2 fun hnot ↦ absurd (hcontr _ (Nat.le_add_right k₀ d)) hnot, ih]
      refine ⟨k₀, fun k hk ↦ ⟨?_, hcontr k hk⟩⟩
      simpa [Nat.add_sub_of_le hk] using hconst (k - k₀)
    · push Not at hall
      obtain ⟨B, hB⟩ := hbdd.exists_norm_le
      have hpow : ∀ m : ℕ, ∃ k : ℕ, γ ^ m * r 0 ≤ r k := by
        intro m; induction m with
        | zero => exact ⟨0, by simp⟩
        | succ m ih =>
          obtain ⟨k₁, hk₁⟩ := ih
          obtain ⟨k₂, hk₂_ge, hk₂_gt⟩ := hall k₁
          refine ⟨k₂ + 1, ?_⟩
          rw [hstep k₂, ite_eq_right_iff.2 fun hle ↦ absurd hle hk₂_gt.not_ge]
          calc γ ^ (m + 1) * r 0 = γ * (γ ^ m * r 0) := by ring
            _ ≤ γ * r k₁ := mul_le_mul_of_nonneg_left hk₁ (by linarith)
            _ ≤ γ * r k₂ := mul_le_mul_of_nonneg_left (hmono hk₂_ge) (by linarith)
      have htend : Tendsto (fun m : ℕ ↦ γ ^ m * r 0) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hγ).atTop_mul_const hr0
      obtain ⟨m, hm⟩ := (tendsto_atTop.1 htend (B + 1)).exists
      obtain ⟨k, hk⟩ := hpow m
      have hBk : r k ≤ B := by
        simpa [Real.norm_of_nonneg (hpos k).2.le] using hB (r k) ⟨k, rfl⟩
      linarith
  · refine isBounded_iff_forall_norm_le.2 ⟨r k₀, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Real.norm_of_nonneg (hpos k).2.le]
    rcases le_or_gt k k₀ with hk | hk
    · exact hmono hk
    · exact (hk₀ k hk.le).1.le

/-- An unbounded multiplicative penalty sequence $r_k$ ($r_0 > 0$, $\gamma > 1$) tends to $+\infty$.
-/
theorem tendsto_penalty_atTop_of_not_isBounded (h : Rn → Rm) {τ γ : ℝ} (hγ : 1 < γ)
    {x : ℕ → Rn} {r : ℕ → ℝ} (hr0 : 0 < r 0)
    (hstep : ∀ k, r (k + 1) = if ‖h (x (k + 1))‖ ≤ τ * ‖h (x k)‖ then r k else γ * r k)
    (hunbdd : ¬ Bornology.IsBounded (Set.range r)) :
    Tendsto r atTop atTop := by
  obtain ⟨hpos, hmono⟩ := penalty_pos_and_monotone h hγ hr0 hstep
  refine tendsto_atTop_atTop.2 fun M ↦ ?_
  have hex : ∃ k₀ : ℕ, M ≤ r k₀ := by
    by_contra! hlt
    exact hunbdd (isBounded_iff_forall_norm_le.2 ⟨max M 0, by
      rintro _ ⟨k, rfl⟩
      rw [Real.norm_of_nonneg (hpos k).2.le]
      exact (hlt k).le.trans (le_max_left M 0)⟩)
  obtain ⟨k₀, hk₀⟩ := hex
  exact ⟨k₀, fun k hk ↦ hk₀.trans (hmono hk)⟩

/-- General existence of an infinite execution of Algorithm 2 (`IsFixedSmoothSeq`) with orthogonal
multiplier-box projection from any valid initial iterate whenever $f$ is bounded below and $h$ is
bounded. -/
theorem exists_isFixedSmoothSeq {f : Rn → ℝ} {h : Rn → Rm}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (hf_bdd : BddBelow (Set.range f))
    (hh_bdd : Bornology.IsBounded (Set.range h)) {lamMin lamMax τ γ : ℝ}
    (hlu : lamMin < lamMax) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hγ : 1 < γ)
    {ε s : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_anti : Antitone ε)
    (hε_tend : Tendsto ε atTop (𝓝 0)) (hs_pos : ∀ k, 0 < s k)
    (hs_bdd : Bornology.IsBounded (Set.range s)) (x₀ : Rn) {t₀ r₀ : ℝ}
    (ht₀ : 0 < t₀) (hr₀ : 0 < r₀) {lamBar₀ : Rm}
    (hbox₀ : lamBar₀ ∈ multiplierBox lamMin lamMax) :
    ∃ (x : ℕ → Rn) (t r : ℕ → ℝ) (lam lamBar : ℕ → Rm),
      x 0 = x₀ ∧ t 0 = t₀ ∧ r 0 = r₀ ∧ lamBar 0 = lamBar₀ ∧
      IsFixedSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar ∧
      ∀ k,
        lamBar (k + 1) = Metric.nearestPointProj (multiplierBox lamMin lamMax) (lam (k + 1)) := by
  classical
  let StepState := Rn × {r : ℝ // 0 < r} × {w : Rm // w ∈ multiplierBox lamMin lamMax}
  let nextState : ℕ → StepState → StepState := fun k st ↦
    let tNext : ℝ := Real.sqrt (‖h st.1‖ ^ 2 + (s k) ^ 2)
    have htNext : 0 < tNext := Real.sqrt_pos.2
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hs_pos k)))
    let xNext : Rn := Classical.choose
      (exists_inexact_primal_stationary_smoothAugLag hf hh hf_bdd hh_bdd st.2.2.1 st.2.1.2
        htNext (hε_pos k))
    let lamNext : Rm := st.2.2.1 + (st.2.1.1 / tNext) • h xNext
    let rNext : ℝ := if ‖h xNext‖ ≤ τ * ‖h st.1‖ then st.2.1.1 else γ * st.2.1.1
    have hrNext : 0 < rNext := by
      dsimp only [rNext]; split_ifs
      · exact st.2.1.2
      · exact mul_pos (lt_trans zero_lt_one hγ) st.2.1.2
    let lamBarNext : Rm := Metric.nearestPointProj (multiplierBox lamMin lamMax) lamNext
    (xNext, ⟨rNext, hrNext⟩, ⟨lamBarNext, nearestPointProj_mem_multiplierBox hlu.le lamNext⟩)
  let state : ℕ → StepState := fun k ↦
    Nat.rec (x₀, ⟨r₀, hr₀⟩, ⟨lamBar₀, hbox₀⟩) (fun j st ↦ nextState j st) k
  let x : ℕ → Rn := fun k ↦ (state k).1
  let r : ℕ → ℝ := fun k ↦ (state k).2.1.1
  let lamBar : ℕ → Rm := fun k ↦ (state k).2.2.1
  let t : ℕ → ℝ := fun k ↦ match k with
    | 0 => t₀
    | j + 1 => Real.sqrt (‖h (x j)‖ ^ 2 + (s j) ^ 2)
  let lam : ℕ → Rm := fun k ↦ match k with
    | 0 => lamBar₀
    | j + 1 => lamBar j + (r j / t (j + 1)) • h (x (j + 1))
  refine ⟨x, t, r, lam, lamBar, rfl, rfl, rfl, rfl, ?_, fun _ ↦ rfl⟩
  rw [isFixedSmoothSeq_def]
  refine ⟨hlu, hτ0, hτ1, hγ, ht₀, hr₀, hε_anti, hε_tend, hs_pos, hs_bdd,
    fun k ↦ (state k).2.2.2, fun _ ↦ rfl, fun k ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Classical.choose_spec
    (exists_inexact_primal_stationary_smoothAugLag hf hh hf_bdd hh_bdd (state k).2.2.1
      (state k).2.1.2 (Real.sqrt_pos.2
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hs_pos k)))) (hε_pos k))

/-- General existence of an infinite execution of Algorithm 3 (`IsVaryingSmoothSeq`) with orthogonal
multiplier-box projection from any valid initial iterate whenever $f$ is bounded below and $h$ is
bounded. -/
theorem exists_isVaryingSmoothSeq {f : Rn → ℝ} {h : Rn → Rm}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (hf_bdd : BddBelow (Set.range f))
    (hh_bdd : Bornology.IsBounded (Set.range h)) {lamMin lamMax τ γ : ℝ}
    (hlu : lamMin < lamMax) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hγ : 1 < γ)
    {ε s : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_anti : Antitone ε)
    (hε_tend : Tendsto ε atTop (𝓝 0)) (hs_pos : ∀ k, 0 < s k)
    (hs_bdd : Bornology.IsBounded (Set.range s)) (x₀ : Rn) {t₀ r₀ : ℝ}
    (ht₀ : 0 < t₀) (hr₀ : 0 < r₀) {lamBar₀ : Rm}
    (hbox₀ : lamBar₀ ∈ multiplierBox lamMin lamMax) :
    ∃ (x : ℕ → Rn) (t r : ℕ → ℝ) (lam lamBar : ℕ → Rm),
      x 0 = x₀ ∧ t 0 = t₀ ∧ r 0 = r₀ ∧ lamBar 0 = lamBar₀ ∧
      IsVaryingSmoothSeq f h lamMin lamMax τ γ ε s x t r lam lamBar ∧
      ∀ k,
        lamBar (k + 1) = Metric.nearestPointProj (multiplierBox lamMin lamMax) (lam (k + 1)) := by
  classical
  let StepState := Rn × {t : ℝ // 0 < t} × {r : ℝ // 0 < r} ×
    {w : Rm // w ∈ multiplierBox lamMin lamMax}
  let nextState : ℕ → StepState → StepState := fun k st ↦
    let hex := exists_inexact_stationary_barrierAugLag hf hh hf_bdd hh_bdd st.2.2.2.1 st.2.2.1.2
      (hs_pos k) (hε_pos k)
    let xNext : Rn := Classical.choose hex
    let hex_t := Classical.choose_spec hex
    let tNext : ℝ := Classical.choose hex_t
    have htNext : 0 < tNext := (Classical.choose_spec hex_t).1
    let lamNext : Rm := st.2.2.2.1 + (st.2.2.1.1 / tNext) • h xNext
    let rNext : ℝ := if ‖h xNext‖ ≤ τ * ‖h st.1‖ then st.2.2.1.1 else γ * st.2.2.1.1
    have hrNext : 0 < rNext := by
      dsimp only [rNext]; split_ifs
      · exact st.2.2.1.2
      · exact mul_pos (lt_trans zero_lt_one hγ) st.2.2.1.2
    let lamBarNext : Rm := Metric.nearestPointProj (multiplierBox lamMin lamMax) lamNext
    (xNext, ⟨tNext, htNext⟩, ⟨rNext, hrNext⟩,
      ⟨lamBarNext, nearestPointProj_mem_multiplierBox hlu.le lamNext⟩)
  let state : ℕ → StepState := fun k ↦
    Nat.rec (x₀, ⟨t₀, ht₀⟩, ⟨r₀, hr₀⟩, ⟨lamBar₀, hbox₀⟩) (fun j st ↦ nextState j st) k
  let x : ℕ → Rn := fun k ↦ (state k).1
  let t : ℕ → ℝ := fun k ↦ (state k).2.1.1
  let r : ℕ → ℝ := fun k ↦ (state k).2.2.1.1
  let lamBar : ℕ → Rm := fun k ↦ (state k).2.2.2.1
  let lam : ℕ → Rm := fun k ↦ match k with
    | 0 => lamBar₀
    | j + 1 => lamBar j + (r j / t (j + 1)) • h (x (j + 1))
  refine ⟨x, t, r, lam, lamBar, rfl, rfl, rfl, rfl, ?_, fun _ ↦ rfl⟩
  rw [isVaryingSmoothSeq_def]
  refine ⟨hlu, hτ0, hτ1, hγ, ht₀, hr₀, hε_anti, hε_tend, hs_pos, hs_bdd,
    fun k ↦ (state k).2.2.2.2, fun k ↦ (state (k + 1)).2.1.2, fun k ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Classical.choose_spec (Classical.choose_spec
    (exists_inexact_stationary_barrierAugLag hf hh hf_bdd hh_bdd (state k).2.2.2.1
      (state k).2.2.1.2 (hs_pos k) (hε_pos k)))).2

end InexactAlgorithmModels

end Papers.arxiv_2410_03050
