module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, Haishan Ye, Luo Luo,
   "Near-Optimal Distributed Minimax Optimization under the Second-Order Similarity",
   arXiv:2405.16126, https://arxiv.org/abs/2405.16126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2405_16126.Basic
public import Papers.arxiv_2405_16126.SVOGSLyapunov
public import Papers.arxiv_2405_16126.SVOGSConvergence

/-!
# Extragradient Subproblem Convergence and SVOGS Complexity Bounds (Corollaries 1–2)

Formalization of Korpelevich Extragradient (EG) linear convergence for the SVOGS proximal
subproblem and the upper complexity bounds of Corollaries 1 and 2 (`main.tex`, Section 4.1–4.2
and Appendices C.3, C.5):

1. **Extragradient (EG) convergence** (`egHalf`, `egStep`, `egIter`, `egStep_contraction`,
   `egIter_contraction`, `svogsSubproblemOp`, `eg_subproblem_complexity`,
   `eg_subproblem_relative_complexity`): $\mathcal{O}((1 + \eta L)\log(R/\rho))$ iterations
   ($2T$ calls of $F_0$) for the $(L + 1/\eta)$-smooth $(1/\eta)$-strongly monotone subproblem.
2. **Corollary 1 (`\label{cor:complexitySVOGScc}`, lines 484–498, 1361–1381)**:
   $\eta = (32\delta)^{-1}$, $b(1 - p) + n p \le 2\sqrt{n} + 1$, and
   $\mathbb{E}[\mathrm{Gap}(u_{\mathrm{avg}}^K)] \le \varepsilon$ directly for the constructive
   $T_{\mathrm{sub}}$-step Extragradient subproblem solver `egIter` (`cor_complexity_svogs_cc`,
   `cor_complexity_svogs_cc_of_secondOrderSimilar`).
3. **Corollary 2 (`\label{thm:complexitySVOGSscsc}`, lines 520–524, 1393–1438)**:
   $\eta = (32\delta)^{-1}$, $\alpha = 1 - \mu/(192\delta)$, $2\eta\widetilde{\Phi}^0 \le
   5\|z^0 - z^*\|^2$, and $\mathbb{E}[\|z^K - z^*\|^2] \le \varepsilon$ for both general inexact
   solvers (`cor_complexity_svogs_scsc`) and the constructive $T_{\mathrm{sub}}$-step Extragradient
   solver in both unconstrained (`cor_complexity_svogs_scsc_eg`,
   `cor_complexity_svogs_scsc_of_secondOrderSimilar`) and arbitrary constrained domains
   (`cor_complexity_svogs_scsc_constrained_eg`,
   `cor_complexity_svogs_scsc_constrained_of_secondOrderSimilar`).

## Formalization notes

See `Papers/arxiv_2405_16126/README.md` (`## Formalization Notes`, Notes 1–2) for snapshot alignment
in $\widetilde{\Phi}^k$ and the uniform absolute subproblem tolerance `ccTotalZeta` used by
fixed-iteration Extragradient in Corollary 1.
-/

@[expose] public section

open Filter Set Topology Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16126

/-! ### Shared Scalar Helpers -/

section ScalarHelpers

private lemma one_sub_pow_le_div_of_ceil_log {r A B : ℝ} {T : ℕ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 0 < A) (hB : 0 < B)
    (hT : r⁻¹ * Real.log (A / B) ≤ (T : ℝ)) : (1 - r) ^ T ≤ B / A := by
  have hexp : (1 - r) ^ T ≤ Real.exp (-(T : ℝ) * r) := by
    calc (1 - r) ^ T ≤ Real.exp (-r) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-r)]) T
      _ = Real.exp ((T : ℝ) * (-r)) := (Real.exp_nat_mul (-r) T).symm
      _ = Real.exp (-(T : ℝ) * r) := by ring_nf
  have hlog : Real.log (A / B) ≤ (T : ℝ) * r := by
    have hmul := mul_le_mul_of_nonneg_right hT hr0.le
    rwa [mul_assoc, mul_comm (Real.log (A / B)), ← mul_assoc, inv_mul_cancel₀ hr0.ne',
      one_mul] at hmul
  have hneg : -(T : ℝ) * r ≤ Real.log (B / A) := by
    rw [Real.log_div hA.ne' hB.ne'] at hlog; rw [Real.log_div hB.ne' hA.ne']; linarith
  exact le_trans hexp (by rw [← Real.exp_log (div_pos hB hA)]; exact Real.exp_le_exp.mpr hneg)

private lemma one_le_scsc_m {n : ℕ} (hn : 0 < n) {μ δ : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) :
    1 ≤ min (Real.sqrt n) (δ / μ) :=
  le_min (by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn))
    ((one_le_div hμ).mpr hμδ)

private lemma one_ninth_le_inv_add_eight_mul_ceil {x : ℝ} (hx : 1 ≤ x) :
    (1 / 9 : ℝ) ≤ (x + 8)⁻¹ * (Nat.ceil x : ℝ) := by
  have hpos : 0 < x + 8 := by linarith
  have h1 : x / (x + 8) ≤ (x + 8)⁻¹ * (Nat.ceil x : ℝ) := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) (inv_nonneg.mpr hpos.le)
  exact le_trans (by rw [div_le_div_iff₀ (by norm_num) hpos]; linarith) h1

end ScalarHelpers

/-! ### Extragradient Linear Convergence and SVOGS Subproblem Complexity -/

section EGDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (Z : Set (SaddleSpace X Y)) (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
  (τ : ℝ) (G : SaddleSpace X Y → SaddleSpace X Y)

/-- Extragradient extrapolation (half) step $\tilde{u} = \mathcal{P}_Z(u - \tau G(u))$. -/
noncomputable def egHalf (u : SaddleSpace X Y) : SaddleSpace X Y :=
  GameTheory.hilbertProjection Z hne hcomp hconv (u - τ • G u)

theorem egHalf_def (u : SaddleSpace X Y) :
    egHalf Z hne hcomp hconv τ G u = GameTheory.hilbertProjection Z hne hcomp hconv (u - τ • G u) :=
  rfl

theorem egHalf_mem (u : SaddleSpace X Y) : egHalf Z hne hcomp hconv τ G u ∈ Z :=
  GameTheory.hilbertProjection_mem Z hne hcomp hconv _

/-- One Extragradient step $u^+ = \mathcal{P}_Z(u - \tau G(\tilde{u}))$. -/
noncomputable def egStep (u : SaddleSpace X Y) : SaddleSpace X Y :=
  GameTheory.hilbertProjection Z hne hcomp hconv (u - τ • G (egHalf Z hne hcomp hconv τ G u))

theorem egStep_def (u : SaddleSpace X Y) :
    egStep Z hne hcomp hconv τ G u = GameTheory.hilbertProjection Z hne hcomp hconv
      (u - τ • G (egHalf Z hne hcomp hconv τ G u)) := rfl

theorem egStep_mem (u : SaddleSpace X Y) : egStep Z hne hcomp hconv τ G u ∈ Z :=
  GameTheory.hilbertProjection_mem Z hne hcomp hconv _

/-- `T` iterations of Extragradient starting from `u₀`. -/
noncomputable def egIter (u₀ : SaddleSpace X Y) : ℕ → SaddleSpace X Y
  | 0 => u₀
  | t + 1 => egStep Z hne hcomp hconv τ G (egIter u₀ t)

@[simp, grind =]
theorem egIter_zero (u₀ : SaddleSpace X Y) : egIter Z hne hcomp hconv τ G u₀ 0 = u₀ := rfl

@[simp, grind =]
theorem egIter_succ (u₀ : SaddleSpace X Y) (t : ℕ) :
    egIter Z hne hcomp hconv τ G u₀ (t + 1) =
      egStep Z hne hcomp hconv τ G (egIter Z hne hcomp hconv τ G u₀ t) := rfl

theorem egIter_mem {u₀ : SaddleSpace X Y} (hu₀ : u₀ ∈ Z) (t : ℕ) :
    egIter Z hne hcomp hconv τ G u₀ t ∈ Z := by
  cases t with | zero => exact hu₀ | succ _ => exact egStep_mem Z hne hcomp hconv τ G _

end EGDefs

section Extragradient

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **One-step Extragradient contraction (Korpelevich 1976)**: for $L_{\mathrm{sub}}$-smooth
$\mu_{\mathrm{sub}}$-strongly monotone $G$ on $Z$ ($0 < \mu_{\mathrm{sub}} \le L_{\mathrm{sub}}$)
and VI solution $\hat{u} \in Z$, step size $\tau = (2 L_{\mathrm{sub}})^{-1}$ contracts squared
distance by $1 - \mu_{\mathrm{sub}} / (4 L_{\mathrm{sub}})$. -/
theorem egStep_contraction {Z : Set (SaddleSpace X Y)}
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {G : SaddleSpace X Y → SaddleSpace X Y} {Lsub μsub : ℝ}
    (hμ : 0 < μsub) (hμL : μsub ≤ Lsub) (hsmooth : IsSmoothOp G Lsub)
    (hsm : GameTheory.IsStronglyMonotoneOperatorOn Z μsub G)
    {uHat : SaddleSpace X Y} (huHat : GameTheory.IsVariationalInequalitySol Z G uHat)
    (u : SaddleSpace X Y) :
    ‖egStep Z hne hcomp hconv (2 * Lsub)⁻¹ G u - uHat‖ ^ 2 ≤
      (1 - μsub / (4 * Lsub)) * ‖u - uHat‖ ^ 2 := by
  have hL : 0 < Lsub := lt_of_lt_of_le hμ hμL
  set τ : ℝ := (2 * Lsub)⁻¹; have hτ : 0 < τ := by positivity
  set uHalf := egHalf Z hne hcomp hconv τ G u; set uNext := egStep Z hne hcomp hconv τ G u
  have huHalf_mem : uHalf ∈ Z := egHalf_mem Z hne hcomp hconv τ G u
  have hproj_next : inner ℝ ((u - τ • G uHalf) - uNext) (uHat - uNext) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (u - τ • G uHalf) huHat.mem
  have hproj_half : inner ℝ ((u - τ • G u) - uHalf) (uNext - uHalf) ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (u - τ • G u)
      (egStep_mem Z hne hcomp hconv τ G u)
  have hident : ‖uNext - uHat‖ ^ 2 - ‖u - uHat‖ ^ 2 + ‖u - uHalf‖ ^ 2 + ‖uHalf - uNext‖ ^ 2 =
      2 * inner ℝ ((u - τ • G uHalf) - uNext) (uHat - uNext) +
      2 * inner ℝ ((u - τ • G u) - uHalf) (uNext - uHalf) +
      2 * τ * inner ℝ (G u - G uHalf) (uNext - uHalf) +
      2 * τ * inner ℝ (G uHalf) (uHat - uHalf) := by
    have h1 := norm_sub_sq_real (u - uNext) (uHat - uNext)
    rw [show (u - uNext) - (uHat - uNext) = u - uHat by abel, norm_sub_rev uHat uNext] at h1
    have h2 := norm_add_sq_real (u - uHalf) (uHalf - uNext)
    rw [show (u - uHalf) + (uHalf - uNext) = u - uNext by abel] at h2
    have hg : inner ℝ (G uHalf) (uHat - uNext) =
        inner ℝ (G uHalf) (uHat - uHalf) - inner ℝ (G uHalf) (uNext - uHalf) := by
      rw [show uHat - uNext = (uHat - uHalf) - (uNext - uHalf) by abel, inner_sub_right]
    have h3 : inner ℝ ((u - τ • G uHalf) - uNext) (uHat - uNext) =
        inner ℝ (u - uNext) (uHat - uNext) - τ * inner ℝ (G uHalf) (uHat - uHalf) +
        τ * inner ℝ (G uHalf) (uNext - uHalf) := by
      rw [show (u - τ • G uHalf) - uNext = (u - uNext) - τ • G uHalf by abel,
        inner_sub_left, inner_smul_left, hg]; simp only [conj_trivial]; ring
    have h4 : inner ℝ ((u - τ • G u) - uHalf) (uNext - uHalf) +
        τ * inner ℝ (G u - G uHalf) (uNext - uHalf) =
        -inner ℝ (u - uHalf) (uHalf - uNext) - τ * inner ℝ (G uHalf) (uNext - uHalf) := by
      have hs : τ * inner ℝ (G u - G uHalf) (uNext - uHalf) =
          inner ℝ (τ • (G u - G uHalf)) (uNext - uHalf) := by
        rw [inner_smul_left]; simp only [conj_trivial]
      rw [hs, ← inner_add_left,
        show ((u - τ • G u) - uHalf) + τ • (G u - G uHalf) = (u - uHalf) - τ • G uHalf by module,
        inner_sub_left, inner_smul_left, ← inner_neg_right (u - uHalf), neg_sub]
      simp only [conj_trivial]
    linarith
  have hlip_young : 2 * τ * inner ℝ (G u - G uHalf) (uNext - uHalf) ≤
      (τ * Lsub) ^ 2 * ‖u - uHalf‖ ^ 2 + ‖uHalf - uNext‖ ^ 2 := by
    have hcs := real_inner_le_norm (G u - G uHalf) (uNext - uHalf)
    have hprod : 2 * τ * inner ℝ (G u - G uHalf) (uNext - uHalf) ≤
        2 * (τ * Lsub * ‖u - uHalf‖) * ‖uHalf - uNext‖ := by
      rw [norm_sub_rev uHalf uNext]
      nlinarith [mul_le_mul_of_nonneg_right (hsmooth u uHalf) (norm_nonneg (uNext - uHalf))]
    nlinarith [sq_nonneg (τ * Lsub * ‖u - uHalf‖ - ‖uHalf - uNext‖)]
  have hmon_bound : 2 * τ * inner ℝ (G uHalf) (uHat - uHalf) ≤
      -2 * τ * μsub * ‖uHalf - uHat‖ ^ 2 := by
    have hmon := hsm uHalf huHalf_mem uHat huHat.mem
    have hvi := huHat.inner_nonneg huHalf_mem; rw [inner_sub_left] at hmon
    rw [show inner ℝ (G uHalf) (uHat - uHalf) = -inner ℝ (G uHalf) (uHalf - uHat) by
      rw [← inner_neg_right, neg_sub]]; nlinarith
  have hmid : ‖uNext - uHat‖ ^ 2 ≤ ‖u - uHat‖ ^ 2 - (1 - (τ * Lsub) ^ 2) * ‖u - uHalf‖ ^ 2 -
      2 * τ * μsub * ‖uHalf - uHat‖ ^ 2 := by
    linarith only [hident, hproj_next, hproj_half, hlip_young, hmon_bound]
  have htri_sq : ‖u - uHat‖ ^ 2 ≤ 2 * ‖u - uHalf‖ ^ 2 + 2 * ‖uHalf - uHat‖ ^ 2 := by
    have htri : ‖u - uHat‖ ≤ ‖u - uHalf‖ + ‖uHalf - uHat‖ := by
      rw [show u - uHat = (u - uHalf) + (uHalf - uHat) by abel]; exact norm_add_le _ _
    nlinarith [norm_nonneg (u - uHat), sq_nonneg (‖u - uHalf‖ - ‖uHalf - uHat‖)]
  have hc1 : μsub / (2 * Lsub) ≤ 1 - (τ * Lsub) ^ 2 := by
    rw [show τ * Lsub = 1 / 2 by simp only [τ]; field_simp [hL.ne'],
      show μsub / (2 * Lsub) = (μsub / Lsub) / 2 by ring]; linarith [(div_le_one hL).mpr hμL]
  have hc2 : μsub / (2 * Lsub) ≤ 2 * τ * μsub := by
    rw [show 2 * τ * μsub = μsub / Lsub by simp only [τ]; field_simp [hL.ne'],
      show μsub / (2 * Lsub) = (μsub / Lsub) / 2 by ring]; linarith [div_nonneg hμ.le hL.le]
  linarith only [hmid, mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖u - uHalf‖),
    mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖uHalf - uHat‖),
    mul_le_mul_of_nonneg_left htri_sq (by positivity : 0 ≤ μsub / (4 * Lsub)),
    show (μsub / (4 * Lsub)) * (2 * ‖u - uHalf‖ ^ 2 + 2 * ‖uHalf - uHat‖ ^ 2) =
      (μsub / (2 * Lsub)) * ‖u - uHalf‖ ^ 2 + (μsub / (2 * Lsub)) * ‖uHalf - uHat‖ ^ 2 by ring]

/-- Multi-step Extragradient geometric convergence after `T` iterations. -/
theorem egIter_contraction {Z : Set (SaddleSpace X Y)}
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {G : SaddleSpace X Y → SaddleSpace X Y} {Lsub μsub : ℝ}
    (hμ : 0 < μsub) (hμL : μsub ≤ Lsub) (hsmooth : IsSmoothOp G Lsub)
    (hsm : GameTheory.IsStronglyMonotoneOperatorOn Z μsub G)
    {uHat : SaddleSpace X Y} (huHat : GameTheory.IsVariationalInequalitySol Z G uHat)
    (u₀ : SaddleSpace X Y) (T : ℕ) :
    ‖egIter Z hne hcomp hconv (2 * Lsub)⁻¹ G u₀ T - uHat‖ ^ 2 ≤
      (1 - μsub / (4 * Lsub)) ^ T * ‖u₀ - uHat‖ ^ 2 := by
  have hL : 0 < Lsub := lt_of_lt_of_le hμ hμL
  have hq_nn : 0 ≤ 1 - μsub / (4 * Lsub) := by
    have : μsub / (4 * Lsub) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  induction T with
  | zero => simp
  | succ t ih =>
    rw [egIter_succ, pow_succ' _ t, mul_assoc]
    exact le_trans (egStep_contraction hne hcomp hconv hμ hμL hsmooth hsm huHat _)
      (mul_le_mul_of_nonneg_left ih hq_nn)

/-- The SVOGS proximal subproblem operator $G_{\mathrm{sub}}(z) = F_0(z) + \eta^{-1}(z - v)$. -/
noncomputable def svogsSubproblemOp (F₀ : SaddleSpace X Y → SaddleSpace X Y)
    (η : ℝ) (v z : SaddleSpace X Y) : SaddleSpace X Y := F₀ z + η⁻¹ • (z - v)

theorem svogsSubproblemOp_def (F₀ : SaddleSpace X Y → SaddleSpace X Y)
    (η : ℝ) (v z : SaddleSpace X Y) :
    svogsSubproblemOp F₀ η v z = F₀ z + η⁻¹ • (z - v) := rfl

theorem isVariationalInequalitySol_svogsSubproblemOp_iff {Z : Set (SaddleSpace X Y)}
    {F₀ : SaddleSpace X Y → SaddleSpace X Y} {η : ℝ} (hη : 0 < η) {v uHat : SaddleSpace X Y} :
    GameTheory.IsVariationalInequalitySol Z (svogsSubproblemOp F₀ η v) uHat ↔
      uHat ∈ Z ∧ ∀ z ∈ Z, 0 ≤ inner ℝ (η • F₀ uHat + uHat - v) (z - uHat) := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  have hvec : η • svogsSubproblemOp F₀ η v uHat = η • F₀ uHat + uHat - v := by
    rw [svogsSubproblemOp_def, smul_add, smul_smul, mul_inv_cancel₀ hη.ne', one_smul]; abel
  rw [show inner ℝ (η • F₀ uHat + uHat - v) (z - uHat) =
    η * inner ℝ (svogsSubproblemOp F₀ η v uHat) (z - uHat) by
      rw [← hvec, inner_smul_left]; simp only [conj_trivial]]
  exact (mul_nonneg_iff_of_pos_left hη).symm

theorem svogsSubproblemOp_isSmoothOp {F₀ : SaddleSpace X Y → SaddleSpace X Y}
    {L η : ℝ} (hη : 0 < η) (hsmooth : IsSmoothOp F₀ L) (v : SaddleSpace X Y) :
    IsSmoothOp (svogsSubproblemOp F₀ η v) (L + η⁻¹) := by
  intro z₁ z₂
  rw [show svogsSubproblemOp F₀ η v z₁ - svogsSubproblemOp F₀ η v z₂ =
      (F₀ z₁ - F₀ z₂) + η⁻¹ • (z₁ - z₂) by simp only [svogsSubproblemOp_def, smul_sub]; abel]
  calc ‖(F₀ z₁ - F₀ z₂) + η⁻¹ • (z₁ - z₂)‖
      ≤ ‖F₀ z₁ - F₀ z₂‖ + ‖η⁻¹ • (z₁ - z₂)‖ := norm_add_le _ _
    _ = ‖F₀ z₁ - F₀ z₂‖ + η⁻¹ * ‖z₁ - z₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
    _ ≤ L * ‖z₁ - z₂‖ + η⁻¹ * ‖z₁ - z₂‖ := by gcongr; exact hsmooth z₁ z₂
    _ = (L + η⁻¹) * ‖z₁ - z₂‖ := by ring

theorem svogsSubproblemOp_isStronglyMonotone {Z : Set (SaddleSpace X Y)}
    {F₀ : SaddleSpace X Y → SaddleSpace X Y} {η : ℝ}
    (hmono : GameTheory.IsMonotoneOperatorOn Z F₀) (v : SaddleSpace X Y) :
    GameTheory.IsStronglyMonotoneOperatorOn Z η⁻¹ (svogsSubproblemOp F₀ η v) := by
  intro z₁ hz₁ z₂ hz₂
  rw [show svogsSubproblemOp F₀ η v z₁ - svogsSubproblemOp F₀ η v z₂ =
      (F₀ z₁ - F₀ z₂) + η⁻¹ • (z₁ - z₂) by simp only [svogsSubproblemOp_def, smul_sub]; abel,
    inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]; linarith [hmono z₁ hz₁ z₂ hz₂]

/-- Existence and uniqueness of the exact VI solution to the SVOGS proximal subproblem
`svogsSubproblemOp F₀ η v` for any $L$-smooth monotone server operator `F₀` on a nonempty complete
convex set `Z`. -/
theorem existsUnique_svogsSubproblemOp
    {Z : Set (SaddleSpace X Y)} (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {F₀ : SaddleSpace X Y → SaddleSpace X Y} {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hsmooth : IsSmoothOp F₀ L) (hmono : GameTheory.IsMonotoneOperatorOn Z F₀)
    (v : SaddleSpace X Y) :
    ∃! uHat, GameTheory.IsVariationalInequalitySol Z (svogsSubproblemOp F₀ η v) uHat :=
  GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hne hcomp hconv
    (inv_pos.mpr hη) (by linarith) (svogsSubproblemOp_isStronglyMonotone hmono v)
    (fun z₁ _ z₂ _ ↦ svogsSubproblemOp_isSmoothOp hη hsmooth v z₁ z₂)

private lemma eg_svogsSubproblem_contr {Z : Set (SaddleSpace X Y)}
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {F₀ : SaddleSpace X Y → SaddleSpace X Y} {L η : ℝ} (hL : 0 ≤ L) (hη : 0 < η)
    (hsmooth : IsSmoothOp F₀ L) (hmono : GameTheory.IsMonotoneOperatorOn Z F₀)
    {v uHat : SaddleSpace X Y}
    (huHat : GameTheory.IsVariationalInequalitySol Z (svogsSubproblemOp F₀ η v) uHat)
    (u₀ : SaddleSpace X Y) (T : ℕ) :
    ‖egIter Z hne hcomp hconv (2 * (L + η⁻¹))⁻¹ (svogsSubproblemOp F₀ η v) u₀ T - uHat‖ ^ 2 ≤
      (1 - (4 * (1 + η * L))⁻¹) ^ T * ‖u₀ - uHat‖ ^ 2 := by
  have hμ : 0 < η⁻¹ := inv_pos.mpr hη; have hμL : η⁻¹ ≤ L + η⁻¹ := by linarith
  have hratio : η⁻¹ / (4 * (L + η⁻¹)) = (4 * (1 + η * L))⁻¹ := by
    have h1 : 0 < 1 + η * L := by positivity
    have h2 : 0 < L + η⁻¹ := lt_of_lt_of_le hμ hμL
    field_simp [hη.ne', h2.ne', h1.ne']; ring
  simpa only [hratio] using egIter_contraction hne hcomp hconv hμ hμL
    (svogsSubproblemOp_isSmoothOp hη hsmooth v)
    (svogsSubproblemOp_isStronglyMonotone hmono v) huHat u₀ T

/-- **Extragradient complexity for the SVOGS subproblem (absolute accuracy $\rho > 0$)**:
$T = \lceil 4(1 + \eta L)\max\{0, \log(R/\rho)\}\rceil$ iterations ($2T$ gradient calls of $F_0$).
-/
theorem eg_subproblem_complexity {Z : Set (SaddleSpace X Y)}
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {F₀ : SaddleSpace X Y → SaddleSpace X Y} {L η R ρ : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hsmooth : IsSmoothOp F₀ L) (hmono : GameTheory.IsMonotoneOperatorOn Z F₀)
    {v uHat : SaddleSpace X Y}
    (huHat : GameTheory.IsVariationalInequalitySol Z (svogsSubproblemOp F₀ η v) uHat)
    (u₀ : SaddleSpace X Y) (hinit : ‖u₀ - uHat‖ ^ 2 ≤ R) :
    let T : ℕ := Nat.ceil (4 * (1 + η * L) * max 0 (Real.log (R / ρ)))
    ‖egIter Z hne hcomp hconv (2 * (L + η⁻¹))⁻¹ (svogsSubproblemOp F₀ η v) u₀ T - uHat‖ ^ 2 ≤ ρ ∧
      (T : ℝ) ≤ 4 * (1 + η * L) * max 0 (Real.log (R / ρ)) + 1 ∧
      (2 * T : ℝ) ≤ 8 * (1 + η * L) * max 0 (Real.log (R / ρ)) + 2 := by
  intro T
  have hT_le : (T : ℝ) ≤ 4 * (1 + η * L) * max 0 (Real.log (R / ρ)) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨?_, hT_le, by linarith⟩
  have hcontr := eg_svogsSubproblem_contr hne hcomp hconv hL hη hsmooth hmono huHat u₀ T
  have hr1 : (4 * (1 + η * L))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith [mul_nonneg hη.le hL]
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · rw [le_antisymm hinit (sq_nonneg _), mul_zero] at hcontr; exact le_trans hcontr hρ.le
  · have hpow := one_sub_pow_le_div_of_ceil_log (r := (4 * (1 + η * L))⁻¹) (T := T)
      (by positivity) hr1 hRpos hρ (by
        rw [inv_inv]
        exact le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) (by positivity))
          (Nat.le_ceil _))
    exact le_trans hcontr (le_trans (mul_le_mul_of_nonneg_left hinit (pow_nonneg (by linarith) T))
      (by simpa [div_mul_cancel₀ ρ hRpos.ne'] using mul_le_mul_of_nonneg_right hpow hRpos.le))

/-- **Extragradient complexity for the SVOGS subproblem (relative accuracy $c^{-1}$)**:
for $c \ge 1$, $T = \lceil 4(1 + \eta L)\log c \rceil$ EG iterations achieve
$\|u_T - \hat{u}\|^2 \le c^{-1}\|u_0 - \hat{u}\|^2$. -/
theorem eg_subproblem_relative_complexity {Z : Set (SaddleSpace X Y)}
    (hne : Z.Nonempty) (hcomp : IsComplete Z) (hconv : Convex ℝ Z)
    {F₀ : SaddleSpace X Y → SaddleSpace X Y} {L η c : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hc : 1 ≤ c)
    (hsmooth : IsSmoothOp F₀ L) (hmono : GameTheory.IsMonotoneOperatorOn Z F₀)
    {v uHat : SaddleSpace X Y}
    (huHat : GameTheory.IsVariationalInequalitySol Z (svogsSubproblemOp F₀ η v) uHat)
    (u₀ : SaddleSpace X Y) :
    let T : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log c)
    ‖egIter Z hne hcomp hconv (2 * (L + η⁻¹))⁻¹ (svogsSubproblemOp F₀ η v) u₀ T - uHat‖ ^ 2 ≤
      c⁻¹ * ‖u₀ - uHat‖ ^ 2 ∧
      (T : ℝ) ≤ 4 * (1 + η * L) * Real.log c + 1 := by
  intro T; have hlog_nn : 0 ≤ Real.log c := Real.log_nonneg hc
  refine ⟨?_, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have hr1 : (4 * (1 + η * L))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by positivity)]; linarith [mul_nonneg hη.le hL]
  have hpow := one_sub_pow_le_div_of_ceil_log (r := (4 * (1 + η * L))⁻¹) (T := T)
    (by positivity) hr1 (lt_of_lt_of_le zero_lt_one hc) zero_lt_one
    (by rw [inv_inv, div_one]; exact Nat.le_ceil _)
  rw [one_div] at hpow
  exact le_trans (eg_svogsSubproblem_contr hne hcomp hconv hL hη hsmooth hmono huHat u₀ T)
    (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))

end Extragradient

/-! ### Second-Order Similarity Bridge and Convex-Concave Complexity (Corollary 1) -/

section ConvexConcaveComplexity

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Under $\delta$-second-order similarity (Assumption 6), `avgDiffOp` is $\delta$-Lipschitz. -/
theorem lipschitz_avgDiffOp_of_secondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {f : Fin n → SaddleSpace X Y → ℝ} {δ : ℝ}
    (hss : IsSecondOrderSimilar f δ) (z₁ z₂ : SaddleSpace X Y) :
    ‖avgDiffOp hn (fun i ↦ canonicalSaddleOp (f i)) z₁ -
      avgDiffOp hn (fun i ↦ canonicalSaddleOp (f i)) z₂‖ ≤ δ * ‖z₁ - z₂‖ := by
  have havg : ∀ z, avgOp (fun i ↦ canonicalSaddleOp (f i)) z =
      canonicalSaddleOp (avgObjective f) z := fun z ↦ (canonicalSaddleOp_avgObjective hss.1 z).symm
  rw [show avgDiffOp hn (fun i ↦ canonicalSaddleOp (f i)) z₁ -
        avgDiffOp hn (fun i ↦ canonicalSaddleOp (f i)) z₂ =
      -((canonicalSaddleOp (f ⟨0, hn⟩) z₁ - canonicalSaddleOp (avgObjective f) z₁) -
        (canonicalSaddleOp (f ⟨0, hn⟩) z₂ - canonicalSaddleOp (avgObjective f) z₂)) by
      simp only [avgDiffOp_def, havg]; abel, norm_neg]
  exact lipschitz_sub_avgSaddleOp_of_secondOrderSimilar hss ⟨0, hn⟩ z₁ z₂

/-- Exact step-size identity in Theorem 1 / Corollary 1: $\eta = (32\delta)^{-1}$. -/
theorem svogs_cc_eta_eq {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    let b : ℕ := Nat.ceil (Real.sqrt n); let γ : ℝ := (Real.sqrt n + 8)⁻¹
    min (Real.sqrt (γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹ = (32 * δ)⁻¹ := by
  intro b γ; rw [min_eq_right_iff]
  have h1n : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hsqrt : (1 / 3 : ℝ) ≤ Real.sqrt (γ * (b : ℝ)) := by
    rw [show (1 / 3 : ℝ) = Real.sqrt ((1 / 3 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; exact one_ninth_le_inv_add_eight_mul_ceil h1n)
  exact le_trans (by rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
    (div_le_div_of_nonneg_right hsqrt (by positivity))

/-- Per-round expected communication bound in Corollary 1: $b(1 - p) + n p \le 2\sqrt{n} + 1$. -/
theorem svogs_cc_expected_comm_per_round {n : ℕ} (hn : 0 < n) :
    let b : ℕ := Nat.ceil (Real.sqrt n); let p : ℝ := (Real.sqrt n + 8)⁻¹
    (b : ℝ) * (1 - p) + (n : ℝ) * p ≤ 2 * Real.sqrt n + 1 := by
  intro b p
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hp_pos : 0 < p := inv_pos.mpr (by linarith)
  have hb_le : (b : ℝ) ≤ Real.sqrt n + 1 := (Nat.ceil_lt_add_one hsn_pos.le).le
  have h1 : (b : ℝ) * (1 - p) ≤ Real.sqrt n + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have h2 : (n : ℝ) * p ≤ Real.sqrt n := by
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rw [show (n : ℝ) * p = (n : ℝ) / (Real.sqrt n + 8) by simp only [p, div_eq_mul_inv],
      div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- **Corollary 1** — Upper complexity bounds of SVOGS in the
convex-concave setting with constructive Extragradient (`egIter`) subproblem solver:
$\mathbb{E}[\mathrm{Gap}(u_{\mathrm{avg}}^K)] \le \varepsilon$ with
$\mathcal{O}(\delta D^2/\varepsilon)$ rounds, $\mathcal{O}(n + \sqrt{n}\delta D^2/\varepsilon)$
communication, and $\widetilde{\mathcal{O}}(n + (\sqrt{n}\delta + L) D^2/\varepsilon \cdot
\log(1/\varepsilon))$ local gradient calls (exact $2 T_{\mathrm{sub}}$ calls of $F_0$ per round). -/
theorem cor_complexity_svogs_cc [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {Xset : Set X} {Yset : Set Y} (hX_ne : Xset.Nonempty)
    (hY_ne : Yset.Nonempty) (hX_closed : IsClosed Xset) (hY_closed : IsClosed Yset)
    (hX_conv_set : Convex ℝ Xset) (hY_conv_set : Convex ℝ Yset)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {f : SaddleSpace X Y → ℝ} {L δ D ε : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hε : 0 < ε)
    (hdiam : HasDiameterBound (prodConstraint Xset Yset) D) (hsmooth : ∀ i, IsSmoothOp (F i) L)
    (hcc : IsConvexConcave f (avgOp F))
    (hF0_mono : GameTheory.IsMonotoneOperatorOn (prodConstraint Xset Yset) (F ⟨0, hn⟩))
    (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y) (hzStar_mem : zStar ∈ prodConstraint Xset Yset)
    (hz₀_mem : z₀ ∈ prodConstraint Xset Yset)
    (hvi : ∀ z ∈ prodConstraint Xset Yset, 0 ≤ inner ℝ (avgOp F zStar) (z - zStar)) :
    let Z := prodConstraint Xset Yset
    let hZ_ne : Z.Nonempty := prodConstraint_nonempty hX_ne hY_ne
    let hZ_comp : IsComplete Z := (prodConstraint_isClosed hX_closed hY_closed).isComplete
    let hZ_conv : Convex ℝ Z := prodConstraint_convex hX_conv_set hY_conv_set
    let b : ℕ := Nat.ceil (Real.sqrt n); let γ : ℝ := (Real.sqrt n + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt (γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let K : ℕ := Nat.ceil (20 * D ^ 2 / (ε * η))
    let F0max : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖F i z₀‖)
    let ζ : ℝ := ccTotalZeta η L δ γ D F0max ε
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * max 0 (Real.log (D ^ 2 / ζ)))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    svogsExp p (fun ω : SVOGSOutcome n b K ↦ dualityGap Xset Yset f (((K : ℝ)⁻¹) • ∑ k : Fin K,
        egSolver (svogsTraj z₀ egSolver ω k.val k.isLt.le) (ω k).1)) ≤ ε ∧
      (K : ℝ) ≤ 640 * δ * D ^ 2 / ε + 1 ∧
      (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (n : ℝ) + (640 * δ * D ^ 2 / ε + 1) * (2 * Real.sqrt n + 1) ∧
      (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (n : ℝ) + (640 * δ * D ^ 2 / ε + 1) *
          (2 * Real.sqrt n + 3 + (8 + L / (4 * δ)) * max 0 (Real.log (D ^ 2 / ζ))) := by
  intro Z hZ_ne hZ_comp hZ_conv b γ p η K F0max ζ Tsub egSolver
  have hL_pos : 0 < L := lt_of_lt_of_le hδ hδL
  have hη_eq : η = (32 * δ)⁻¹ := svogs_cc_eta_eq hn hδ
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  obtain ⟨_, hγ_pos, _, _, hp0, hp1, _⟩ := svogs_cc_params_valid hn hδ
  have hF0_nn : 0 ≤ F0max := le_trans (norm_nonneg (F ⟨0, hn⟩ z₀))
    (Finset.le_sup' (fun i ↦ ‖F i z₀‖) (Finset.mem_univ ⟨0, hn⟩))
  have hζ_pos : 0 < ζ := ccTotalZeta_pos hη_pos hL_pos.le hδ hγ_pos.le hD hF0_nn hε
  have hK_arg_pos : 0 < 20 * D ^ 2 / (ε * η) := by positivity
  have hK_pos : 0 < K := Nat.ceil_pos.mpr hK_arg_pos
  have hK_le : (K : ℝ) ≤ 640 * δ * D ^ 2 / ε + 1 := by
    rw [show 640 * δ * D ^ 2 / ε = 20 * D ^ 2 / (ε * η) by
      rw [hη_eq]; field_simp [hδ.ne', hε.ne']; ring]
    exact (Nat.ceil_lt_add_one hK_arg_pos.le).le
  have hex : ∀ (st : SVOGSState X Y) (S : Fin b → Fin n),
      ∃! uHat, GameTheory.IsVariationalInequalitySol Z
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S)) uHat := fun st S ↦
    existsUnique_svogsSubproblemOp hZ_ne hZ_comp hZ_conv hL_pos.le hη_pos (hsmooth ⟨0, hn⟩)
      hF0_mono _
  let exactSol : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦ (hex st S).choose
  have hex_spec : ∀ st S, GameTheory.IsVariationalInequalitySol Z
      (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
        η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S)) (exactSol st S) :=
    fun st S ↦ (hex st S).choose_spec.1
  have hex_mem : ∀ st S, exactSol st S ∈ Z := fun st S ↦ (hex_spec st S).mem
  have hsol_mem : ∀ st S, egSolver st S ∈ Z := fun st S ↦
    egIter_mem Z hZ_ne hZ_comp hZ_conv _ _
      (GameTheory.hilbertProjection_mem Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
  have hopt : ∀ st S, ∀ z ∈ Z, 0 ≤ inner ℝ
      (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
        (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
      (z - exactSol st S) := fun st S ↦
    ((isVariationalInequalitySol_svogsSubproblemOp_iff hη_pos).mp (hex_spec st S)).2
  have herr_zeta : ∀ st S, ‖egSolver st S - exactSol st S‖ ^ 2 ≤ ζ := fun st S ↦ by
    have hu0_mem : GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr ∈ Z :=
      GameTheory.hilbertProjection_mem Z hZ_ne hZ_comp hZ_conv st.zCurr
    have hinit : ‖GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr -
        exactSol st S‖ ^ 2 ≤ D ^ 2 := by
      have hd := hdiam _ hu0_mem _ (hex_mem st S)
      nlinarith [norm_nonneg (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr -
        exactSol st S)]
    exact (eg_subproblem_complexity hZ_ne hZ_comp hZ_conv hL_pos.le hη_pos (sq_nonneg D) hζ_pos
      (hsmooth ⟨0, hn⟩) hF0_mono (hex_spec st S) _ hinit).1
  have hconv := (svogs_convergence_cc hn hX_ne hY_ne hδ hδL hD hε hdiam hsmooth hcc hX_conv_set
    hY_conv_set hsim hG zStar z₀ hzStar_mem hz₀_mem hvi hK_pos exactSol egSolver
    hex_mem hsol_mem hopt herr_zeta).2
  have hgap_le : svogsExp p (fun ω : SVOGSOutcome n b K ↦ dualityGap Xset Yset f (((K : ℝ)⁻¹) •
      ∑ k : Fin K, egSolver (svogsTraj z₀ egSolver ω k.val k.isLt.le) (ω k).1)) ≤ ε := by
    have hKR_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hterm : 10 * D ^ 2 / (η * (K : ℝ)) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_le_iff₀ (by positivity : 0 < ε * η)).mp (Nat.le_ceil (20 * D ^ 2 / (ε * η)))]
    linarith
  have hcomm_round := svogs_cc_expected_comm_per_round hn
  have hcomm_nn : 0 ≤ (b : ℝ) * (1 - p) + (n : ℝ) * p :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)
  have h2T_le : 2 * (Tsub : ℝ) ≤ (8 + L / (4 * δ)) * max 0 (Real.log (D ^ 2 / ζ)) + 2 := by
    have hT : (Tsub : ℝ) ≤ 4 * (1 + η * L) * max 0 (Real.log (D ^ 2 / ζ)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    rw [show 8 + L / (4 * δ) = 8 * (1 + η * L) by rw [hη_eq]; field_simp [hδ.ne']; ring]
    linarith only [hT]
  exact ⟨hgap_le, hK_le,
    by linarith [mul_le_mul hK_le hcomm_round hcomm_nn (by positivity)],
    by linarith [mul_le_mul hK_le (show ((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ) ≤
      2 * Real.sqrt n + 3 + (8 + L / (4 * δ)) * max 0 (Real.log (D ^ 2 / ζ)) by
        linarith only [hcomm_round, h2T_le]) (by positivity) (by positivity)]⟩

/-- **Corollary 1 directly under $\delta$-second-order similarity (Assumption 6)** with constructive
Extragradient (`egIter`) subproblem solver. -/
theorem cor_complexity_svogs_cc_of_secondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {Xset : Set X} {Yset : Set Y} (hX_ne : Xset.Nonempty)
    (hY_ne : Yset.Nonempty) (hX_closed : IsClosed Xset) (hY_closed : IsClosed Yset)
    (hX_conv_set : Convex ℝ Xset) (hY_conv_set : Convex ℝ Yset)
    {f_i : Fin n → SaddleSpace X Y → ℝ} {L δ D ε : ℝ}
    (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hε : 0 < ε)
    (hdiam : HasDiameterBound (prodConstraint Xset Yset) D)
    (hsmooth : ∀ i, IsSmoothOp (canonicalSaddleOp (f_i i)) L)
    (h_cc : ∀ i, IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i)))
    (hss : IsSecondOrderSimilar f_i δ) (zStar z₀ : SaddleSpace X Y)
    (hzStar_mem : zStar ∈ prodConstraint Xset Yset) (hz₀_mem : z₀ ∈ prodConstraint Xset Yset)
    (hvi : ∀ z ∈ prodConstraint Xset Yset,
      0 ≤ inner ℝ (avgOp (fun i ↦ canonicalSaddleOp (f_i i)) zStar) (z - zStar)) :
    let F := fun i ↦ canonicalSaddleOp (f_i i); let Z := prodConstraint Xset Yset
    let hZ_ne : Z.Nonempty := prodConstraint_nonempty hX_ne hY_ne
    let hZ_comp : IsComplete Z := (prodConstraint_isClosed hX_closed hY_closed).isComplete
    let hZ_conv : Convex ℝ Z := prodConstraint_convex hX_conv_set hY_conv_set
    let b : ℕ := Nat.ceil (Real.sqrt n); let γ : ℝ := (Real.sqrt n + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt (γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let K : ℕ := Nat.ceil (20 * D ^ 2 / (ε * η))
    let F0max : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖F i z₀‖)
    let ζ : ℝ := ccTotalZeta η L δ γ D F0max ε
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * max 0 (Real.log (D ^ 2 / ζ)))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    svogsExp p (fun ω : SVOGSOutcome n b K ↦ dualityGap Xset Yset (avgObjective f_i)
        (((K : ℝ)⁻¹) • ∑ k : Fin K, egSolver (svogsTraj z₀ egSolver ω k.val k.isLt.le) (ω k).1))
      ≤ ε ∧ (K : ℝ) ≤ 640 * δ * D ^ 2 / ε + 1 ∧
      (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (n : ℝ) + (640 * δ * D ^ 2 / ε + 1) * (2 * Real.sqrt n + 1) ∧
      (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (n : ℝ) + (640 * δ * D ^ 2 / ε + 1) *
          (2 * Real.sqrt n + 3 + (8 + L / (4 * δ)) * max 0 (Real.log (D ^ 2 / ζ))) :=
  cor_complexity_svogs_cc hn hX_ne hY_ne hX_closed hY_closed hX_conv_set hY_conv_set
    hδ hδL hD hε hdiam hsmooth (isConvexConcave_avgObjective h_cc)
    (fun z₁ _ z₂ _ ↦ inner_saddleOp_sub_nonneg_of_convexConcave (h_cc ⟨0, hn⟩) z₁ z₂)
    (isMeanSquaredSimilar_of_secondOrderSimilar hn hss)
    (lipschitz_avgDiffOp_of_secondOrderSimilar hn hss) zStar z₀ hzStar_mem hz₀_mem hvi

end ConvexConcaveComplexity

/-! ### Strongly-Convex-Strongly-Concave Complexity (Corollary 2) -/

section StronglyConvexConcaveComplexity

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Exact step-size identity in Theorem 2 / Corollary 2: $\eta = (32\delta)^{-1}$. -/
theorem svogs_scsc_eta_eq {n : ℕ} (hn : 0 < n) {μ δ : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) :
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m; let γ : ℝ := (m + 8)⁻¹
    min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹ = (32 * δ)⁻¹ := by
  intro m b γ; have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ; rw [min_eq_right_iff]
  have hγb := one_ninth_le_inv_add_eight_mul_ceil (one_le_scsc_m hn hμ hμδ)
  have hsqrt : (1 / 8 : ℝ) ≤ Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) := by
    rw [show (1 / 8 : ℝ) = Real.sqrt ((1 / 8 : ℝ) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h32 : (32 * δ)⁻¹ = (1 / 8 : ℝ) / (4 * δ) := by field_simp [hδ.ne']; ring
  linarith [div_le_div_of_nonneg_right hsqrt (by positivity : (0 : ℝ) ≤ 4 * δ)]

/-- Exact contraction factor identity in Theorem 2 / Corollary 2: $\alpha = 1 - \mu/(192\delta)$. -/
theorem svogs_scsc_alpha_eq {n : ℕ} (hn : 0 < n) {μ δ : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) :
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m; let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ; let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ)) = 1 - μ / (192 * δ) := by
  intro m b γ p η; have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hη_eq : η = (32 * δ)⁻¹ := svogs_scsc_eta_eq hn hμ hμδ
  have hm_ge1 : 1 ≤ m := one_le_scsc_m hn hμ hμδ
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith); have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hcmp : η * μ / 6 ≤ p * η * μ / (2 * γ + η * μ) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hημ_le : η * μ ≤ 4 * γ := by
      rw [hη_eq, show (32 * δ)⁻¹ * μ = μ / (32 * δ) by ring,
        show 4 * γ = 4 / (m + 8) by simp only [γ, div_eq_mul_inv],
        div_le_div_iff₀ (by positivity) (by linarith)]
      linarith [(le_div_iff₀ hμ).mp (min_le_right (Real.sqrt n) (δ / μ))]
    change η * μ * (2 * γ + η * μ) ≤ γ * η * μ * 6; nlinarith [mul_pos hη_pos hμ]
  rw [max_eq_left (by linarith), hη_eq]; field_simp [hδ.ne']; ring

/-- Rate bound for Corollary 2: $\mu / (192\delta) \le 1 - \alpha$ and
$(1 - \alpha)^{-1} \le 192 (\delta / \mu)$. -/
theorem svogs_scsc_one_sub_alpha_ge {n : ℕ} (hn : 0 < n) {μ δ : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) :
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m; let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ; let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    μ / (192 * δ) ≤ 1 - α ∧ (1 - α)⁻¹ ≤ 192 * (δ / μ) := by
  intro m b γ p η α; have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hα : α = 1 - μ / (192 * δ) := svogs_scsc_alpha_eq hn hμ hμδ
  have hsub : 1 - α = μ / (192 * δ) := by rw [hα]; ring
  exact ⟨by linarith, by rw [hsub]; exact (by field_simp [hμ.ne', hδ.ne'] :
    (μ / (192 * δ))⁻¹ = 192 * (δ / μ)).le⟩

/-- Per-round expected communication bound: $b(1 - p) + n p \le 2\sqrt{n} + n\mu/\delta + 1$. -/
theorem svogs_scsc_expected_comm_per_round {n : ℕ} (hn : 0 < n) {μ δ : ℝ} (hμ : 0 < μ)
    (hμδ : μ ≤ δ) :
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m; let p : ℝ := (m + 8)⁻¹
    (b : ℝ) * (1 - p) + (n : ℝ) * p ≤ 2 * Real.sqrt n + (n : ℝ) * μ / δ + 1 := by
  intro m b p; have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hm_nn : 0 ≤ m := le_min hsn_pos.le (by positivity)
  have hp_pos : 0 < p := inv_pos.mpr (by linarith)
  have hb_le : (b : ℝ) ≤ Real.sqrt n + 1 :=
    le_trans (Nat.ceil_lt_add_one hm_nn).le (by linarith [min_le_left (Real.sqrt n) (δ / μ)])
  have h1 : (b : ℝ) * (1 - p) ≤ Real.sqrt n + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have h2 : (n : ℝ) * p ≤ Real.sqrt n + (n : ℝ) * μ / δ := by
    rw [show (n : ℝ) * p = (n : ℝ) / (m + 8) by simp only [p, div_eq_mul_inv]]
    rcases le_total (Real.sqrt n) (δ / μ) with hle | hge
    · have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
      have hlt : (n : ℝ) / (m + 8) ≤ Real.sqrt n := by
        rw [show m = Real.sqrt n from min_eq_left hle, div_le_iff₀ (by linarith)]; nlinarith
      linarith [show 0 ≤ (n : ℝ) * μ / δ by positivity]
    · have hlt : (n : ℝ) / (m + 8) ≤ (n : ℝ) * μ / δ := by
        rw [show m = δ / μ from min_eq_right hge, div_le_div_iff₀ (by linarith [div_pos hδ hμ]) hδ]
        have hmul : (n : ℝ) * μ * (δ / μ) = (n : ℝ) * δ := by field_simp [hμ.ne']
        nlinarith [show 0 ≤ (n : ℝ) * μ by positivity]
      linarith [hsn_pos]
  linarith

/-- Explicit bounds on `scscErrorConst`: $64 \le c_{\mathrm{scsc}} \le 8285 (\delta / \mu)$. -/
theorem svogs_scsc_errorConst_bounds {n : ℕ} (hn : 0 < n) {μ δ : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) :
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m; let γ : ℝ := (m + 8)⁻¹
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    64 ≤ scscErrorConst η μ δ γ ∧ scscErrorConst η μ δ γ ≤ 8285 * (δ / μ) := by
  intro m b γ η; have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hm_ge1 : 1 ≤ m := one_le_scsc_m hn hμ hμδ
  have hγ_nn : 0 ≤ γ := inv_nonneg.mpr (by linarith)
  have hγ8 : γ ≤ 1 / 8 := by simp only [γ, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have h1_le : 1 ≤ δ / μ := (one_le_div hμ).mpr hμδ
  have hμ_div : μ / δ ≤ 1 := (div_le_one hδ).mpr hμδ
  rw [scscErrorConst_def, show η = (32 * δ)⁻¹ from svogs_scsc_eta_eq hn hμ hμδ,
    show 64 * (32 * δ)⁻¹ * (2 * δ ^ 2 / μ + 128 * (32 * δ)⁻¹ * δ ^ 2 + (32 * δ)⁻¹⁻¹ +
      4 / ((32 * δ)⁻¹ ^ 2 * μ) + 5 * μ + 3 / (64 * (32 * δ)⁻¹) + γ / (2 * (32 * δ)⁻¹)) =
      8196 * (δ / μ) + 75 + 10 * (μ / δ) + 32 * γ by field_simp [hδ.ne', hμ.ne']; ring]
  exact ⟨by linarith [div_nonneg hδ.le hμ.le, div_nonneg hμ.le hδ.le], by linarith⟩

/-- Uniform bound $2\eta\widetilde{\Phi}^0 \le 5\|z^0 - z^*\|^2$ under Theorem 2's schedule. -/
theorem svogs_scsc_two_eta_init_le {n : ℕ} (hn : 0 < n)
    (F : Fin n → SaddleSpace X Y → SaddleSpace X Y)
    {μ δ : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) (zStar z₀ : SaddleSpace X Y) :
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m; let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ; let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    2 * η * stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀) ≤
      5 * ‖z₀ - zStar‖ ^ 2 := by
  intro m b γ p η; have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hη_eq : η = (32 * δ)⁻¹ := svogs_scsc_eta_eq hn hμ hμδ
  have hm_ge1 : 1 ≤ m := one_le_scsc_m hn hμ hμδ
  have hγ_pos : 0 < γ := inv_pos.mpr (by linarith)
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  rw [stateLyapunovAligned_init]
  have hcoeff : 2 * η * ((1 - γ) / η + μ / 2 + (2 * γ + η * μ) / (2 * p * η)) =
      4 - 2 * γ + η * μ + η * μ / γ := by
    change 2 * η * ((1 - γ) / η + μ / 2 + (2 * γ + η * μ) / (2 * γ * η)) = _
    field_simp [hη_pos.ne', hγ_pos.ne']; ring
  have hημ : η * μ ≤ 1 / 32 := by
    rw [hη_eq, show (32 * δ)⁻¹ * μ = μ / (32 * δ) by ring, div_le_iff₀ (by positivity)]; linarith
  have hημγ : η * μ / γ ≤ 9 / 32 := by
    rw [hη_eq, show (32 * δ)⁻¹ * μ / γ = (m + 8) * μ / (32 * δ) by
      simp only [γ]; field_simp [hδ.ne'], div_le_iff₀ (by positivity)]
    linarith [(le_div_iff₀ hμ).mp (min_le_right (Real.sqrt n) (δ / μ))]
  linarith [mul_le_mul_of_nonneg_right (show 2 * η * ((1 - γ) / η + μ / 2 +
    (2 * γ + η * μ) / (2 * p * η)) ≤ 5 by rw [hcoeff]; linarith) (sq_nonneg ‖z₀ - zStar‖)]

/-- **Corollary 2** — Upper complexity bounds of SVOGS in the
strongly-convex-strongly-concave setting: $\mathbb{E}[\|z^K - z^*\|^2] \le \varepsilon$ with
$\mathcal{O}((\delta/\mu)\log(2\eta\widetilde{\Phi}^0/\varepsilon))$ rounds,
$\mathcal{O}((n + \sqrt{n}\delta/\mu)\log(\cdots))$ communication, and
$\mathcal{O}((n + (\sqrt{n}\delta + L\log(\delta/\mu))/\mu)\log(\cdots))$ local gradient calls. -/
theorem cor_complexity_svogs_scsc
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {f : SaddleSpace X Y → ℝ} {L μ δ ε : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) (hδL : δ ≤ L) (hε : 0 < ε)
    (hsc : IsStronglyConvexConcave f (avgOp F) μ) (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y) :
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m; let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ; let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀)
    let K : ℕ := if 2 * η * Φ₀ ≤ ε then 0 else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / ε))
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ / ε))
    ∀ (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y),
      (∀ st S, 0 ≤ inner ℝ (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
          (((1 - γ) • st.zCurr + γ • st.wCurr) -
            η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S)) (zStar - exactSol st S)) →
      (∀ st S, 0 ≤ inner ℝ (avgOp F zStar) (exactSol st S - zStar)) →
      (∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤
        (scscErrorConst η μ δ γ)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2) →
      svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog ∧
      (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 + (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  intro m b γ p η α Φ₀ K Tsub Llog exactSol solver hopt hvi herr
  have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ; have hL : 0 < L := lt_of_lt_of_le hδ hδL
  have hη_eq : η = (32 * δ)⁻¹ := svogs_scsc_eta_eq hn hμ hμδ
  have hα_eq : α = 1 - μ / (192 * δ) := svogs_scsc_alpha_eq hn hμ hμδ
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hLlog_nn : 0 ≤ Llog := le_max_left _ _
  have hdist : svogsExp p (fun ω : SVOGSOutcome n b K ↦
      ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ ^ 2) ≤ 2 * η * α ^ K * Φ₀ :=
    (svogs_convergence_scsc hn hμ hμδ hsc hsim hG zStar z₀ K exactSol solver hopt hvi herr).2
  have hdist_le : svogsExp p (fun ω : SVOGSOutcome n b K ↦
      ‖(svogsTraj z₀ solver ω K le_rfl).zCurr - zStar‖ ^ 2) ≤ ε := by
    by_cases hsmall : 2 * η * Φ₀ ≤ ε
    · have hαK : α ^ K = 1 := by rw [show K = 0 by simp only [K, hsmall, ↓reduceIte], pow_zero]
      rw [hαK, mul_one] at hdist; linarith only [hdist, hsmall]
    · push Not at hsmall; have hΦpos : 0 < 2 * η * Φ₀ := lt_trans hε hsmall
      have hK_eq : K = Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / ε)) := by
        simp only [K, not_le.mpr hsmall, ↓reduceIte]
      have hpow := one_sub_pow_le_div_of_ceil_log (r := μ / (192 * δ)) (T := K) (by positivity)
        (by rw [div_le_one (by positivity)]; linarith) hΦpos hε (by
          rw [hK_eq, show (μ / (192 * δ))⁻¹ = 192 * (δ / μ) by field_simp [hδ.ne', hμ.ne']]
          exact Nat.le_ceil _)
      have hmul := mul_le_mul_of_nonneg_right (hα_eq.symm ▸ hpow : α ^ K ≤ ε / (2 * η * Φ₀))
        hΦpos.le
      rw [div_mul_cancel₀ ε hΦpos.ne'] at hmul
      linarith only [hdist, hmul, show 2 * η * α ^ K * Φ₀ = α ^ K * (2 * η * Φ₀) by ring]
  have hK_le : (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 := by
    by_cases hsmall : 2 * η * Φ₀ ≤ ε
    · rw [show K = 0 by simp only [K, hsmall, ↓reduceIte], Nat.cast_zero]
      linarith [show 0 ≤ 192 * (δ / μ) * Llog by positivity]
    · push Not at hsmall
      have hlog_pos : 0 < Real.log (2 * η * Φ₀ / ε) := Real.log_pos ((one_lt_div hε).mpr hsmall)
      rw [show K = Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / ε)) by
            simp only [K, not_le.mpr hsmall, ↓reduceIte],
          show Llog = Real.log (2 * η * Φ₀ / ε) from max_eq_right hlog_pos.le]
      exact (Nat.ceil_lt_add_one (by positivity)).le
  have hcomm_round := svogs_scsc_expected_comm_per_round hn hμ hμδ
  obtain ⟨_, _, _, hp0, hp1, _⟩ := svogs_scsc_params_valid hn hμ hμδ
  have hcomm_nn : 0 ≤ (b : ℝ) * (1 - p) + (n : ℝ) * p :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)
  have hcomm_tot : (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
      (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
      (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog := by
    have hμ_div_le : (n : ℝ) * μ / δ ≤ (n : ℝ) := by
      rw [div_le_iff₀ hδ]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith only [mul_le_mul hK_le hcomm_round hcomm_nn (by positivity), hμ_div_le,
      show (192 * (δ / μ) * Llog + 1) * (2 * Real.sqrt n + (n : ℝ) * μ / δ + 1) =
        (2 * Real.sqrt n + (n : ℝ) * μ / δ + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog by
          field_simp [hδ.ne', hμ.ne']; ring]
  obtain ⟨hc_ge64, hc_le⟩ := svogs_scsc_errorConst_bounds hn hμ hμδ
  have hlogc_nn : 0 ≤ Real.log (scscErrorConst η μ δ γ) := Real.log_nonneg (by linarith)
  have h2T_le : 2 * (Tsub : ℝ) ≤ (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ)) + 2 := by
    have hT : (Tsub : ℝ) ≤ 4 * (1 + η * L) * Real.log (8285 * (δ / μ)) + 1 :=
      le_trans (Nat.ceil_lt_add_one (by positivity)).le (by
        linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hc_le)
          (by positivity : 0 ≤ 4 * (1 + η * L))])
    rw [show 8 + L / (4 * δ) = 8 * (1 + η * L) by rw [hη_eq]; field_simp [hδ.ne']; ring]
    linarith only [hT]
  exact ⟨hdist_le, hK_le, hcomm_tot, by
    linarith only [hcomm_tot, mul_le_mul hK_le h2T_le (by positivity : 0 ≤ 2 * (Tsub : ℝ))
      (by positivity),
      show (192 * (δ / μ) * Llog + 1) * ((8 + L / (4 * δ)) * Real.log (8285 * (δ / μ)) + 2) =
        ((8 + L / (4 * δ)) * Real.log (8285 * (δ / μ)) + 2) +
        (384 * (δ / μ) + (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog by
          field_simp [hδ.ne', hμ.ne']; ring,
      show (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) =
        ((n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p)) + (K : ℝ) * (2 * (Tsub : ℝ))
        by ring]⟩

/-- **Corollary 2 with constructive Extragradient (`egIter`)
subproblem solver**: instantiates `solver` directly with `Tsub` Extragradient iterations starting
from `st.zCurr`, yielding exact $2 T_{\mathrm{sub}}$ server gradient calls per round with zero
oracle solver hypotheses. -/
theorem cor_complexity_svogs_scsc_eg [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {f : SaddleSpace X Y → ℝ} {L μ δ ε : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) (hδL : δ ≤ L) (hε : 0 < ε)
    (hsmooth0 : IsSmoothOp (F ⟨0, hn⟩) L)
    (hF0_mono : GameTheory.IsMonotoneOperatorOn Set.univ (F ⟨0, hn⟩))
    (hsc : IsStronglyConvexConcave f (avgOp F) μ) (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (hvi : ∀ z : SaddleSpace X Y, 0 ≤ inner ℝ (avgOp F zStar) (z - zStar)) :
    let m : ℝ := min (Real.sqrt n) (δ / μ)
    let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀)
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ / ε))
    let K : ℕ := if 2 * η * Φ₀ ≤ ε then 0 else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / ε))
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
        st.zCurr Tsub
    let commRound : ℝ := (b : ℝ) * (1 - p) + (n : ℝ) * p
    svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖(svogsTraj z₀ egSolver ω K le_rfl).zCurr - zStar‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * commRound ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog ∧
      (n : ℝ) + (K : ℝ) * (commRound + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 + (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  intro m b γ p η α Φ₀ Llog K Tsub egSolver commRound
  have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hL : 0 < L := lt_of_lt_of_le hδ hδL
  have hη_eq : η = (32 * δ)⁻¹ := svogs_scsc_eta_eq hn hμ hμδ
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hc_ge1 : 1 ≤ scscErrorConst η μ δ γ :=
    le_trans (by norm_num) (svogs_scsc_errorConst_bounds hn hμ hμδ).1
  have hex : ∀ (st : SVOGSState X Y) (S : Fin b → Fin n),
      ∃! uHat, GameTheory.IsVariationalInequalitySol Set.univ
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S)) uHat := fun st S ↦
    existsUnique_svogsSubproblemOp Set.univ_nonempty isClosed_univ.isComplete convex_univ
      hL.le hη_pos hsmooth0 hF0_mono _
  let exactSol : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦ (hex st S).choose
  have hex_spec : ∀ st S, GameTheory.IsVariationalInequalitySol Set.univ
      (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
        η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S)) (exactSol st S) :=
    fun st S ↦ (hex st S).choose_spec.1
  have hopt : ∀ st S, 0 ≤ inner ℝ (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
      (((1 - γ) • st.zCurr + γ • st.wCurr) -
        η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S)) (zStar - exactSol st S) :=
    fun st S ↦ ((isVariationalInequalitySol_svogsSubproblemOp_iff hη_pos).mp
      (hex_spec st S)).2 zStar (Set.mem_univ _)
  have herr : ∀ st S, ‖egSolver st S - exactSol st S‖ ^ 2 ≤
      (scscErrorConst η μ δ γ)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2 := fun st S ↦ by
    have hrel := (eg_subproblem_relative_complexity Set.univ_nonempty isClosed_univ.isComplete
      convex_univ hL.le hη_pos hc_ge1 hsmooth0 hF0_mono (hex_spec st S) st.zCurr).1
    rwa [norm_sub_rev st.zCurr (exactSol st S)] at hrel
  exact cor_complexity_svogs_scsc hn hμ hμδ hδL hε hsc hsim hG zStar z₀ exactSol egSolver
    hopt (fun st S ↦ hvi (exactSol st S)) herr

/-- **Corollary 2 directly under $\delta$-second-order similarity (Assumption 6)** with constructive
Extragradient (`egIter`) subproblem solver. -/
theorem cor_complexity_svogs_scsc_of_secondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n) {f_i : Fin n → SaddleSpace X Y → ℝ} {L μ δ ε : ℝ} (hμ : 0 < μ)
    (hμδ : μ ≤ δ) (hδL : δ ≤ L) (hε : 0 < ε)
    (hsmooth0 : IsSmoothOp (canonicalSaddleOp (f_i ⟨0, hn⟩)) L)
    (h_cc : ∀ i, IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i)))
    (hsc : IsStronglyConvexConcave (avgObjective f_i)
      (avgOp (fun i ↦ canonicalSaddleOp (f_i i))) μ)
    (hss : IsSecondOrderSimilar f_i δ) (zStar z₀ : SaddleSpace X Y)
    (hvi : ∀ z : SaddleSpace X Y,
      0 ≤ inner ℝ (avgOp (fun i ↦ canonicalSaddleOp (f_i i)) zStar) (z - zStar)) :
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let m : ℝ := min (Real.sqrt n) (δ / μ)
    let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀)
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ / ε))
    let K : ℕ := if 2 * η * Φ₀ ≤ ε then 0 else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / ε))
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Set.univ Set.univ_nonempty isClosed_univ.isComplete convex_univ (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
        st.zCurr Tsub
    svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖(svogsTraj z₀ egSolver ω K le_rfl).zCurr - zStar‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * ((b : ℝ) * (1 - p) + (n : ℝ) * p) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog ∧
      (n : ℝ) + (K : ℝ) * (((b : ℝ) * (1 - p) + (n : ℝ) * p) + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 + (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  exact cor_complexity_svogs_scsc_eg (F := fun i ↦ canonicalSaddleOp (f_i i))
    hn hμ hμδ hδL hε hsmooth0
    (fun z₁ _ z₂ _ ↦ inner_saddleOp_sub_nonneg_of_convexConcave (h_cc ⟨0, hn⟩) z₁ z₂) hsc
    (isMeanSquaredSimilar_of_secondOrderSimilar hn hss)
    (lipschitz_avgDiffOp_of_secondOrderSimilar hn hss) zStar z₀ hvi

/-- **Constrained Corollary 2 with constructive Extragradient
(`egIter`) subproblem solver**: for any nonempty closed convex constraint set $Z$, instantiates
`solver` directly with `Tsub` Extragradient iterations starting from the projection
$\mathcal{P}_Z(z^k)$ of the current iterate onto $Z$, achieving $\mathbb{E}[\|z^K - z^*\|^2] \le
\varepsilon$ with exact $2 T_{\mathrm{sub}}$ server gradient calls per round. -/
theorem cor_complexity_svogs_scsc_constrained_eg
    {n : ℕ} (hn : 0 < n)
    {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty) (hZ_comp : IsComplete Z) (hZ_conv : Convex ℝ Z)
    {F : Fin n → SaddleSpace X Y → SaddleSpace X Y}
    {f : SaddleSpace X Y → ℝ} {L μ δ ε : ℝ} (hμ : 0 < μ) (hμδ : μ ≤ δ) (hδL : δ ≤ L) (hε : 0 < ε)
    (hsmooth0 : IsSmoothOp (F ⟨0, hn⟩) L)
    (hF0_mono : GameTheory.IsMonotoneOperatorOn Z (F ⟨0, hn⟩))
    (hsc : IsStronglyConvexConcave f (avgOp F) μ) (hsim : IsMeanSquaredSimilar F δ)
    (hG : ∀ z₁ z₂, ‖avgDiffOp hn F z₁ - avgDiffOp hn F z₂‖ ≤ δ * ‖z₁ - z₂‖)
    (zStar z₀ : SaddleSpace X Y)
    (hzStar_vi : GameTheory.IsVariationalInequalitySol Z (avgOp F) zStar) :
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m; let γ : ℝ := (m + 8)⁻¹
    let p : ℝ := γ; let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀)
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let K : ℕ := if 2 * η * Φ₀ ≤ ε then 0 else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / ε))
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ / ε))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    let commRound : ℝ := (b : ℝ) * (1 - p) + (n : ℝ) * p
    svogsExp p (fun ω : SVOGSOutcome n b K ↦
        ‖(svogsTraj z₀ egSolver ω K le_rfl).zCurr - zStar‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * commRound ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog ∧
      (n : ℝ) + (K : ℝ) * (commRound + 2 * (Tsub : ℝ)) ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 + (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  intro m b γ p η α Φ₀ Tsub K Llog egSolver commRound
  have hδ : 0 < δ := lt_of_lt_of_le hμ hμδ
  have hL : 0 < L := lt_of_lt_of_le hδ hδL
  have hη_eq : η = (32 * δ)⁻¹ := svogs_scsc_eta_eq hn hμ hμδ
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hc_ge1 : 1 ≤ scscErrorConst η μ δ γ :=
    le_trans (by norm_num) (svogs_scsc_errorConst_bounds hn hμ hμδ).1
  have hex : ∀ (st : SVOGSState X Y) (S : Fin b → Fin n),
      ∃! uHat, GameTheory.IsVariationalInequalitySol Z
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S)) uHat := fun st S ↦
    existsUnique_svogsSubproblemOp hZ_ne hZ_comp hZ_conv hL.le hη_pos hsmooth0 hF0_mono _
  let exactSol : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦ (hex st S).choose
  have hex_spec : ∀ st S, GameTheory.IsVariationalInequalitySol Z
      (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
        η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S)) (exactSol st S) :=
    fun st S ↦ (hex st S).choose_spec.1
  have hopt : ∀ st S, 0 ≤ inner ℝ (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
      (((1 - γ) • st.zCurr + γ • st.wCurr) -
        η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S)) (zStar - exactSol st S) :=
    fun st S ↦ ((isVariationalInequalitySol_svogsSubproblemOp_iff hη_pos).mp
      (hex_spec st S)).2 zStar hzStar_vi.mem
  have herr : ∀ st S, ‖egSolver st S - exactSol st S‖ ^ 2 ≤
      (scscErrorConst η μ δ γ)⁻¹ * ‖exactSol st S - st.zCurr‖ ^ 2 := fun st S ↦ by
    have hrel := (eg_subproblem_relative_complexity hZ_ne hZ_comp hZ_conv hL.le hη_pos hc_ge1
      hsmooth0 hF0_mono (hex_spec st S)
      (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr)).1
    have hproj_dist : ‖GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr -
        exactSol st S‖ ≤ ‖exactSol st S - st.zCurr‖ := by
      have hlip :=
        (GameTheory.lipschitzWith_one_hilbertProjection Z hZ_ne hZ_comp hZ_conv).norm_sub_le
          st.zCurr (exactSol st S)
      rw [GameTheory.hilbertProjection_eq_self hZ_ne hZ_comp hZ_conv (hex_spec st S).mem,
        norm_sub_rev st.zCurr (exactSol st S)] at hlip
      simpa using hlip
    have hproj_sq : ‖GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr -
        exactSol st S‖ ^ 2 ≤ ‖exactSol st S - st.zCurr‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hproj_dist 2
    exact le_trans hrel (mul_le_mul_of_nonneg_left hproj_sq (by positivity))
  exact cor_complexity_svogs_scsc hn hμ hμδ hδL hε hsc hsim hG zStar z₀ exactSol egSolver
    hopt (fun st S ↦ hzStar_vi.inner_nonneg (hex_spec st S).mem) herr

/-- **Constrained Corollary 2 directly under $\delta$-second-order similarity (Assumption 6)**
with constructive Extragradient (`egIter`) subproblem solver starting from $\mathcal{P}_Z(z^k)$. -/
theorem cor_complexity_svogs_scsc_constrained_of_secondOrderSimilar
    [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n)
    {Z : Set (SaddleSpace X Y)} (hZ_ne : Z.Nonempty) (hZ_comp : IsComplete Z) (hZ_conv : Convex ℝ Z)
    {f_i : Fin n → SaddleSpace X Y → ℝ} {L μ δ ε : ℝ} (hμ : 0 < μ)
    (hμδ : μ ≤ δ) (hδL : δ ≤ L) (hε : 0 < ε)
    (hsmooth0 : IsSmoothOp (canonicalSaddleOp (f_i ⟨0, hn⟩)) L)
    (h_cc : ∀ i, IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i)))
    (hsc : IsStronglyConvexConcave (avgObjective f_i)
      (avgOp (fun i ↦ canonicalSaddleOp (f_i i))) μ)
    (hss : IsSecondOrderSimilar f_i δ) (zStar z₀ : SaddleSpace X Y)
    (hzStar_vi : GameTheory.IsVariationalInequalitySol Z
      (avgOp (fun i ↦ canonicalSaddleOp (f_i i))) zStar) :
    let F := fun i ↦ canonicalSaddleOp (f_i i)
    let m : ℝ := min (Real.sqrt n) (δ / μ); let b : ℕ := Nat.ceil m
    let γ : ℝ := (m + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt ((7 / 8 : ℝ) * γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let α : ℝ := max (1 - η * μ / 6) (1 - p * η * μ / (2 * γ + η * μ))
    let Φ₀ : ℝ := stateLyapunovAligned (avgDiffOp hn F) η μ γ p zStar (SVOGSState.init z₀)
    let Tsub : ℕ := Nat.ceil (4 * (1 + η * L) * Real.log (scscErrorConst η μ δ γ))
    let K : ℕ := if 2 * η * Φ₀ ≤ ε then 0 else Nat.ceil (192 * (δ / μ) * Real.log (2 * η * Φ₀ / ε))
    let Llog : ℝ := max 0 (Real.log (2 * η * Φ₀ / ε))
    let egSolver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y := fun st S ↦
      egIter Z hZ_ne hZ_comp hZ_conv (2 * (L + η⁻¹))⁻¹
        (svogsSubproblemOp (F ⟨0, hn⟩) η (((1 - γ) • st.zCurr + γ • st.wCurr) -
          η • svogsDelta hn F α st.zCurr st.zPrev st.wPrev S))
        (GameTheory.hilbertProjection Z hZ_ne hZ_comp hZ_conv st.zCurr) Tsub
    let commRound : ℝ := (b : ℝ) * (1 - p) + (n : ℝ) * p
    let gradRound : ℝ := commRound + 2 * (Tsub : ℝ)
    svogsExp p (fun ω : SVOGSOutcome n b K ↦ ‖(svogsTraj z₀ egSolver ω K le_rfl).zCurr -
      zStar‖ ^ 2) ≤ ε ∧
      (K : ℝ) ≤ 192 * (δ / μ) * Llog + 1 ∧
      (n : ℝ) + (K : ℝ) * commRound ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 1) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 192) * (δ / μ)) * Llog ∧
      (n : ℝ) + (K : ℝ) * gradRound ≤
        (2 * (n : ℝ) + 2 * Real.sqrt n + 3 + (8 + L / (4 * δ)) * Real.log (8285 * (δ / μ))) +
        (192 * (n : ℝ) + (384 * Real.sqrt n + 576) * (δ / μ) +
          (1536 * δ + 48 * L) / μ * Real.log (8285 * (δ / μ))) * Llog := by
  exact cor_complexity_svogs_scsc_constrained_eg
    (F := fun i ↦ canonicalSaddleOp (f_i i))
    hn hZ_ne hZ_comp hZ_conv hμ hμδ hδL hε hsmooth0
    (fun z₁ _ z₂ _ ↦ inner_saddleOp_sub_nonneg_of_convexConcave (h_cc ⟨0, hn⟩) z₁ z₂) hsc
    (isMeanSquaredSimilar_of_secondOrderSimilar hn hss)
    (lipschitz_avgDiffOp_of_secondOrderSimilar hn hss) zStar z₀ hzStar_vi

end StronglyConvexConcaveComplexity

section ConvexConcaveMinTolSecondOrderSimilar

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Theorem 1** directly under componentwise
$\delta$-second-order similarity (`IsSecondOrderSimilar f_i δ`) and the combined subproblem
tolerance $\|u^k - \hat{u}^k\|^2 \le \min\{\zeta, \hat{c}^{-1}\min\{\|\hat{u}^k - z^k\|,
\|\hat{u}^k - z^k\|^2\}\}$, reducing via `min_le_left` to
`svogs_convergence_cc_of_secondOrderSimilar`. -/
theorem svogs_convergence_cc_of_min_tol_secondOrderSimilar [CompleteSpace X] [CompleteSpace Y]
    {n : ℕ} (hn : 0 < n)
    {Xset : Set X} {Yset : Set Y}
    (hX_ne : Xset.Nonempty) (hY_ne : Yset.Nonempty)
    {f_i : Fin n → SaddleSpace X Y → ℝ}
    {L δ D ε cHat : ℝ} (hδ : 0 < δ) (hδL : δ ≤ L) (hD : 0 < D) (hε : 0 < ε)
    (hdiam : HasDiameterBound (prodConstraint Xset Yset) D)
    (hsmooth : ∀ i, IsSmoothOp (canonicalSaddleOp (f_i i)) L)
    (h_cc : ∀ i, IsConvexConcave (f_i i) (canonicalSaddleOp (f_i i)))
    (hX_conv : Convex ℝ Xset) (hY_conv : Convex ℝ Yset)
    (hss : IsSecondOrderSimilar f_i δ)
    (zStar z₀ : SaddleSpace X Y)
    (hzStar_mem : zStar ∈ prodConstraint Xset Yset)
    (hz₀_mem : z₀ ∈ prodConstraint Xset Yset)
    (hvi : ∀ z ∈ prodConstraint Xset Yset,
      0 ≤ inner ℝ (avgOp (fun i ↦ canonicalSaddleOp (f_i i)) zStar) (z - zStar))
    {K : ℕ} (hK : 0 < K) :
    let F := fun i ↦ canonicalSaddleOp (f_i i); let Z := prodConstraint Xset Yset
    let b : ℕ := Nat.ceil (Real.sqrt n); let γ : ℝ := (Real.sqrt n + 8)⁻¹; let p : ℝ := γ
    let η : ℝ := min (Real.sqrt (γ * (b : ℝ)) / (4 * δ)) (32 * δ)⁻¹
    let F0max : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ ‖F i z₀‖)
    let ζ : ℝ := ccTotalZeta η L δ γ D F0max ε
    ∀ (exactSol solver : SVOGSState X Y → (Fin b → Fin n) → SaddleSpace X Y),
      (∀ st S, exactSol st S ∈ Z) → (∀ st S, solver st S ∈ Z) →
      (∀ st S, ∀ z ∈ Z, 0 ≤ inner ℝ (η • F ⟨0, hn⟩ (exactSol st S) + exactSol st S -
          (((1 - γ) • st.zCurr +
            γ • st.wCurr) - η • svogsDelta hn F 1 st.zCurr st.zPrev st.wPrev S))
        (z - exactSol st S)) →
      (∀ st S, ‖solver st S - exactSol st S‖ ^ 2 ≤
        min ζ (cHat⁻¹ * min ‖exactSol st S - st.zCurr‖ (‖exactSol st S - st.zCurr‖ ^ 2))) →
      svogsExp p (fun ω : SVOGSOutcome n b K ↦ sSup ((fun z ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
        let st := svogsTraj z₀ solver ω k.val k.isLt.le; let u := solver st (ω k).1
        inner ℝ (avgOp F u) (u - z)) '' Z)) ≤ 10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 ∧
      svogsExp p (fun ω : SVOGSOutcome n b K ↦ dualityGap Xset Yset (avgObjective f_i)
        (((K : ℝ)⁻¹) • ∑ k : Fin K, solver (svogsTraj z₀ solver ω k.val k.isLt.le) (ω k).1)) ≤
        10 * D ^ 2 / (η * (K : ℝ)) + ε / 2 :=
  fun exactSol solver hexact_mem hsol_mem hopt herr ↦
    svogs_convergence_cc_of_secondOrderSimilar hn hX_ne hY_ne hδ hδL hD hε hdiam hsmooth h_cc
      hX_conv hY_conv hss zStar z₀ hzStar_mem hz₀_mem hvi hK exactSol solver hexact_mem hsol_mem
      hopt (fun st S ↦ le_trans (herr st S) (min_le_left _ _))

end ConvexConcaveMinTolSecondOrderSimilar

end Papers.arxiv_2405_16126
