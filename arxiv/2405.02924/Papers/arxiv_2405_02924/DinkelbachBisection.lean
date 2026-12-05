module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xiaomeng Chen, Aimin Li, Shaohua Wu,
"Optimal Sampling for Uncertainty-of-Information Minimization in a Remote Monitoring System",
arXiv:2405.02924 (v1), https://arxiv.org/abs/2405.02924.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2405_02924/README.md.
-/

public import PaperLib.Optimization.Fractional.DinkelbachFractional
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Papers.arxiv_2405_02924.DelayAndCosts

/-!
# Dinkelbach Fractional Programming and Outer Bisection Convergence

This module formalizes Dinkelbach's nonlinear fractional programming reformulation
(`optAverageUoI`, `dinkelbachG`, Lemma 2 `\label{lemma2}` and Appendix D `\label{D}`),
fractional-to-net-cost asymptotics, connection to
`Optimization.Dinkelbach.dinkelbachValue`, and the outer bisection convergence (`bisecStep`,
`bisecIter`, `bisecApprox`) of `Bisec-RVI` from Section III-B and
Appendices B and D of Xiaomeng Chen, Aimin Li, and Shaohua Wu, *"Optimal Sampling for
Uncertainty-of-Information Minimization in a Remote Monitoring System"* (`arXiv:2405.02924v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_02924.fractionalUoI_eq_of_netCost_sum_eq_zero`,
  `le_fractionalUoI_of_netCost_sum_nonneg`, `tendsto_fractionalUoI_of_tendsto_meanNetCost_zero`:
  finite-horizon and asymptotic fractional UoI optimality verification.
* `Papers.arxiv_2405_02924.IsFeasiblePolicyFamily`, `isFeasiblePolicyFamily_stationary`,
  `optAverageUoI`, `dinkelbachG`, `dinkelbach_le_iff`, `dinkelbach_gt_iff`, `dinkelbach_lt_iff`,
  `dinkelbach_ge_iff`, `dinkelbach_eq_zero_iff`, `dinkelbachG_strictAnti`, `dinkelbachG_concave`,
  `existsUnique_dinkelbachG_eq_zero`: Dinkelbach's fractional programming equivalences and unique
  root.
* `Papers.arxiv_2405_02924.bisecStep`, `bisecIter`, `bisecApprox`,
  `optAverageUoI_mem_bisecIter`, `abs_bisecApprox_sub_optAverageUoI_le`,
  `tendsto_bisecApprox_optAverageUoI`: outer bisection interval containment and geometric
  convergence at rate $(1 / 2)^{n+1}$.
-/

public section

namespace Papers.arxiv_2405_02924

open Filter PaperLib
open scoped Topology

/-! ### 1. Fractional Ratio and Net-Cost Verification -/

/-- If the cumulative net cost $\sum_{i=0}^{n-1} (C_i - \bar{p}_{\mathrm{opt}} L_i)$ over $n$
decision epochs vanishes and $\sum_{i=0}^{n-1} L_i \ne 0$, then the ratio of cumulative UoI cost
to cumulative duration equals $\bar{p}_{\mathrm{opt}}$. -/
theorem fractionalUoI_eq_of_netCost_sum_eq_zero (C L : ℕ → ℝ) (pOpt : ℝ) (n : ℕ)
    (hL : ∑ i ∈ Finset.range n, L i ≠ 0)
    (hnet : ∑ i ∈ Finset.range n, (C i - pOpt * L i) = 0) :
    (∑ i ∈ Finset.range n, C i) / (∑ i ∈ Finset.range n, L i) = pOpt := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero] at hnet
  rw [hnet, mul_div_cancel_right₀ pOpt hL]

/-- If the cumulative net cost $\sum_{i=0}^{n-1} (C_i - \bar{p}_{\mathrm{opt}} L_i)$ over $n$
decision epochs is nonnegative and $\sum_{i=0}^{n-1} L_i > 0$, then the ratio of cumulative UoI
cost to cumulative duration is at least $\bar{p}_{\mathrm{opt}}$. -/
theorem le_fractionalUoI_of_netCost_sum_nonneg (C L : ℕ → ℝ) (pOpt : ℝ) (n : ℕ)
    (hL : 0 < ∑ i ∈ Finset.range n, L i)
    (hnet : 0 ≤ ∑ i ∈ Finset.range n, (C i - pOpt * L i)) :
    pOpt ≤ (∑ i ∈ Finset.range n, C i) / (∑ i ∈ Finset.range n, L i) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_nonneg] at hnet
  exact (le_div_iff₀ hL).mpr hnet

/-- Asymptotic verification that a policy achieving zero long-run per-epoch average net cost with
per-epoch durations bounded below by $d_{\min} > 0$ achieves long-run fractional average UoI
$\bar{p}_{\mathrm{opt}}$. -/
theorem tendsto_fractionalUoI_of_tendsto_meanNetCost_zero {C L : ℕ → ℝ} {pOpt dMin : ℝ}
    (hd : 0 < dMin) (hL : ∀ i : ℕ, dMin ≤ L i)
    (hnet : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (C i - pOpt * L i))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, C i) / (∑ i ∈ Finset.range n, L i))
      atTop (𝓝 pOpt) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hbound :
      Tendsto (fun n : ℕ ↦ (1 / dMin) *
        ‖(1 / (n : ℝ)) * ∑ i ∈ Finset.range n, (C i - pOpt * L i)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hnet.norm.const_mul (1 / dMin)
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsumL_ge : (n : ℝ) * dMin ≤ ∑ i ∈ Finset.range n, L i := by
    calc
      (n : ℝ) * dMin = ∑ _i ∈ Finset.range n, dMin := by simp [nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range n, L i := Finset.sum_le_sum (fun i _ ↦ hL i)
  have hsumL_pos : 0 < ∑ i ∈ Finset.range n, L i :=
    lt_of_lt_of_le (mul_pos hn_pos hd) hsumL_ge
  have hdiff :
      (∑ i ∈ Finset.range n, C i) / (∑ i ∈ Finset.range n, L i) - pOpt =
        (∑ i ∈ Finset.range n, (C i - pOpt * L i)) / (∑ i ∈ Finset.range n, L i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div,
      mul_div_cancel_right₀ pOpt (ne_of_gt hsumL_pos)]
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hsumL_pos,
    abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
  calc
    |∑ i ∈ Finset.range n, (C i - pOpt * L i)| / ∑ i ∈ Finset.range n, L i
      ≤ |∑ i ∈ Finset.range n, (C i - pOpt * L i)| / ((n : ℝ) * dMin) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hn_pos hd) hsumL_ge
    _ = 1 / dMin * (1 / (n : ℝ) * |∑ i ∈ Finset.range n, (C i - pOpt * L i)|) := by ring

/-! ### 2. Dinkelbach's Fractional Programming Method (Lemma 2) -/

/-- Standing regularity assumptions on a family of feasible sampling policies $\pi \in \Pi$ with
long-run per-epoch expected UoI cost $C(\pi)$ and long-run per-epoch expected duration $L(\pi)$:
$0 < d_{\min} \le L(\pi) \le d_{\max}$ and $0 \le C(\pi) \le L(\pi)$. -/
structure IsFeasiblePolicyFamily {ι : Type*} (C L : ι → ℝ) (dMin dMax : ℝ) : Prop where
  /-- The uniform lower bound $d_{\min}$ on the per-epoch expected duration is strictly positive. -/
  dMin_pos : 0 < dMin
  /-- Every feasible policy $\pi$ has per-epoch expected duration at least $d_{\min}$. -/
  dMin_le_L : ∀ π : ι, dMin ≤ L π
  /-- Every feasible policy $\pi$ has per-epoch expected duration at most $d_{\max}$. -/
  L_le_dMax : ∀ π : ι, L π ≤ dMax
  /-- Every feasible policy $\pi$ has nonnegative per-epoch expected UoI cost. -/
  C_nonneg : ∀ π : ι, 0 ≤ C π
  /-- Every feasible policy $\pi$ has per-epoch expected UoI cost at most $L(\pi)$. -/
  C_le_L : ∀ π : ι, C π ≤ L π

/-- Under `IsFeasiblePolicyFamily`, every policy $\pi$ has strictly positive duration $L(\pi) > 0$.
-/
theorem IsFeasiblePolicyFamily.L_pos {ι : Type*} {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (π : ι) : 0 < L π :=
  lt_of_lt_of_le hF.dMin_pos (hF.dMin_le_L π)

/-- Under `IsFeasiblePolicyFamily` on a nonempty family, $d_{\max} > 0$. -/
theorem IsFeasiblePolicyFamily.dMax_pos {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) : 0 < dMax :=
  let ⟨π₀⟩ := ‹Nonempty ι›
  lt_of_lt_of_le (hF.L_pos π₀) (hF.L_le_dMax π₀)

/-- Any family of bounded-wait policies $\pi \mapsto Z(\pi) \le Z_{\max}$ under
`IsValidMarkovSource p q`, `IsValidDelayPMF ν`, and $\omega \in [0, 1]$ forms an
`IsFeasiblePolicyFamily`. -/
theorem isFeasiblePolicyFamily_stationary {ι : Type*} {p q : ℝ} (h : IsValidMarkovSource p q)
    {ν : PMF ℕ} (hν : IsValidDelayPMF ν) {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (Z : ι → ℕ)
    (Zmax : ℕ) (hZ : ∀ π : ι, Z π ≤ Zmax) :
    IsFeasiblePolicyFamily
      (fun π : ι ↦ epochExpectedUoI p q ν ω (Z π))
      (fun π : ι ↦ epochExpectedDuration ν (Z π))
      (expectedDelay ν) ((Zmax : ℝ) + expectedDelay ν) where
  dMin_pos := hν.expectedDelay_pos
  dMin_le_L π := expectedDelay_le_epochExpectedDuration hν (Z π)
  L_le_dMax π := by
    rw [epochExpectedDuration_eq_add hν (Z π)]
    have hle : (Z π : ℝ) ≤ (Zmax : ℝ) := Nat.cast_le.mpr (hZ π)
    linarith
  C_nonneg π := epochExpectedUoI_nonneg h ν hω (Z π)
  C_le_L π := epochExpectedUoI_le_epochExpectedDuration h hν hω (Z π)

/-- The optimal long-term average UoI objective
$\bar{p}_{\mathrm{opt}} = \inf_{\pi \in \Pi} \frac{C(\pi)}{L(\pi)}$ across a policy family. -/
@[expose] noncomputable def optAverageUoI {ι : Type*} (C L : ι → ℝ) : ℝ :=
  ⨅ π : ι, C π / L π

/-- Definitional unfolding of `optAverageUoI`. -/
theorem optAverageUoI_def {ι : Type*} (C L : ι → ℝ) :
    optAverageUoI C L = ⨅ π : ι, C π / L π :=
  rfl

/-- Dinkelbach's auxiliary parameterized objective function
$g(\beta) = \inf_{\pi \in \Pi} (C(\pi) - \beta L(\pi))$ for $\beta \in \mathbb{R}$. -/
@[expose] noncomputable def dinkelbachG {ι : Type*} (C L : ι → ℝ) (β : ℝ) : ℝ :=
  ⨅ π : ι, (C π - β * L π)

/-- Definitional unfolding of `dinkelbachG`. -/
theorem dinkelbachG_def {ι : Type*} (C L : ι → ℝ) (β : ℝ) :
    dinkelbachG C L β = ⨅ π : ι, (C π - β * L π) :=
  rfl

/-- Bridging identity connecting `dinkelbachG` to `Optimization.Dinkelbach.dinkelbachValue` from
`PaperLib.Optimization.DinkelbachFractional.Basic`. -/
theorem dinkelbachG_eq_neg_dinkelbachValue {ι : Type*} {C L : ι → ℝ} (β : ℝ) :
    dinkelbachG C L β =
      -Optimization.Dinkelbach.dinkelbachValue (fun π ↦ -C π) L Set.univ (-β) := by
  rw [dinkelbachG_def, Optimization.Dinkelbach.dinkelbachValue_def, Set.image_univ,
    ← Real.sInf_neg, iInf]
  congr 1
  ext y
  simp only [Set.mem_neg, Set.mem_range]
  constructor
  · rintro ⟨π, rfl⟩; exact ⟨π, by ring⟩
  · rintro ⟨π, hπ⟩; exact ⟨π, by linarith⟩

/-- Under `IsFeasiblePolicyFamily`, the fractional objective values $C(\pi) / L(\pi)$ are bounded
below by $0$. -/
theorem IsFeasiblePolicyFamily.bddBelow_range_div {ι : Type*} {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) :
    BddBelow (Set.range (fun π : ι ↦ C π / L π)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨π, rfl⟩
  exact div_nonneg (hF.C_nonneg π) (hF.L_pos π).le

/-- Under `IsFeasiblePolicyFamily`, the net cost values $C(\pi) - \beta L(\pi)$ are bounded below.
-/
theorem IsFeasiblePolicyFamily.bddBelow_range_dinkelbach {ι : Type*} {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (β : ℝ) :
    BddBelow (Set.range (fun π : ι ↦ C π - β * L π)) := by
  refine ⟨-(|β| * dMax), ?_⟩
  rintro _ ⟨π, rfl⟩
  have hL0 : 0 ≤ L π := (hF.L_pos π).le
  have h1 : β * L π ≤ |β| * dMax := by
    calc
      β * L π ≤ |β * L π| := le_abs_self _
      _ = |β| * L π := by rw [abs_mul, abs_of_nonneg hL0]
      _ ≤ |β| * dMax := mul_le_mul_of_nonneg_left (hF.L_le_dMax π) (abs_nonneg β)
  linarith [hF.C_nonneg π]

/-- Under `IsFeasiblePolicyFamily`, $\bar{p}_{\mathrm{opt}} \le C(\pi) / L(\pi)$ for all $\pi$.
-/
theorem optAverageUoI_le_div {ι : Type*} {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (π : ι) :
    optAverageUoI C L ≤ C π / L π :=
  ciInf_le hF.bddBelow_range_div π

/-- Under `IsFeasiblePolicyFamily`, $g(\beta) \le C(\pi) - \beta L(\pi)$ for all $\pi$. -/
theorem dinkelbachG_le_sub {ι : Type*} {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (β : ℝ) (π : ι) :
    dinkelbachG C L β ≤ C π - β * L π :=
  ciInf_le (hF.bddBelow_range_dinkelbach β) π

/-- Under `IsFeasiblePolicyFamily` on a nonempty family, $0 \le \bar{p}_{\mathrm{opt}}$. -/
theorem optAverageUoI_nonneg {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) :
    0 ≤ optAverageUoI C L :=
  le_ciInf (fun π ↦ div_nonneg (hF.C_nonneg π) (hF.L_pos π).le)

/-- Under `IsFeasiblePolicyFamily` on a nonempty family, $\bar{p}_{\mathrm{opt}} \le 1$. -/
theorem optAverageUoI_le_one {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) :
    optAverageUoI C L ≤ 1 := by
  obtain ⟨π₀⟩ := ‹Nonempty ι›
  exact le_trans (optAverageUoI_le_div hF π₀) ((div_le_one (hF.L_pos π₀)).mpr (hF.C_le_L π₀))

/-- Dinkelbach strict upper threshold characterization:
$\bar{p}_{\mathrm{opt}} < \beta \iff g(\beta) < 0$. -/
theorem dinkelbach_lt_iff {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (β : ℝ) :
    optAverageUoI C L < β ↔ dinkelbachG C L β < 0 := by
  rw [optAverageUoI_def, dinkelbachG_def, ciInf_lt_iff hF.bddBelow_range_div,
    ciInf_lt_iff (hF.bddBelow_range_dinkelbach β)]
  refine exists_congr (fun π ↦ ?_)
  rw [div_lt_iff₀ (hF.L_pos π), sub_lt_zero]

/-- Dinkelbach lower bound characterization:
$\beta \le \bar{p}_{\mathrm{opt}} \iff 0 \le g(\beta)$. -/
theorem dinkelbach_ge_iff {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (β : ℝ) :
    β ≤ optAverageUoI C L ↔ 0 ≤ dinkelbachG C L β := by
  rw [← not_lt, dinkelbach_lt_iff hF β, not_lt]

/-- Dinkelbach strict lower threshold characterization:
$\beta < \bar{p}_{\mathrm{opt}} \iff 0 < g(\beta)$. -/
theorem dinkelbach_gt_iff {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (β : ℝ) :
    β < optAverageUoI C L ↔ 0 < dinkelbachG C L β := by
  constructor
  · intro hlt
    have hpos : 0 < (optAverageUoI C L - β) * dMin :=
      mul_pos (sub_pos.mpr hlt) hF.dMin_pos
    refine lt_of_lt_of_le hpos (le_ciInf (fun π ↦ ?_))
    have hdiv : optAverageUoI C L ≤ C π / L π := optAverageUoI_le_div hF π
    have hsub : optAverageUoI C L - β ≤ C π / L π - β := sub_le_sub_right hdiv β
    have hmul : (optAverageUoI C L - β) * dMin ≤ (C π / L π - β) * L π :=
      mul_le_mul hsub (hF.dMin_le_L π) hF.dMin_pos.le (le_trans (sub_pos.mpr hlt).le hsub)
    have hrew : (C π / L π - β) * L π = C π - β * L π := by
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt (hF.L_pos π))]
    rwa [hrew] at hmul
  · intro hpos
    have hdiv_pos : 0 < dinkelbachG C L β / dMax :=
      div_pos hpos hF.dMax_pos
    have hle : β + dinkelbachG C L β / dMax ≤ optAverageUoI C L := by
      refine le_ciInf (fun π ↦ ?_)
      have hg : dinkelbachG C L β ≤ C π - β * L π := dinkelbachG_le_sub hF β π
      have h1 : dinkelbachG C L β / dMax ≤ (C π - β * L π) / L π := by
        calc
          dinkelbachG C L β / dMax
            ≤ dinkelbachG C L β / L π :=
              div_le_div_of_nonneg_left hpos.le (hF.L_pos π) (hF.L_le_dMax π)
          _ ≤ (C π - β * L π) / L π :=
              div_le_div_of_nonneg_right hg (hF.L_pos π).le
      have hrew : β + (C π - β * L π) / L π = C π / L π := by
        rw [sub_div, mul_div_cancel_right₀ β (ne_of_gt (hF.L_pos π)), add_sub_cancel]
      linarith
    linarith

/-- Dinkelbach upper threshold characterization:
$\bar{p}_{\mathrm{opt}} \le \beta \iff g(\beta) \le 0$. -/
theorem dinkelbach_le_iff {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (β : ℝ) :
    optAverageUoI C L ≤ β ↔ dinkelbachG C L β ≤ 0 := by
  rw [← not_lt, dinkelbach_gt_iff hF β, not_lt]

/-- Dinkelbach root characterization: $g(\beta) = 0 \iff \beta = \bar{p}_{\mathrm{opt}}$. -/
theorem dinkelbach_eq_zero_iff {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (β : ℝ) :
    dinkelbachG C L β = 0 ↔ β = optAverageUoI C L := by
  rw [le_antisymm_iff, ← dinkelbach_le_iff hF β, ← dinkelbach_ge_iff hF β,
    ← le_antisymm_iff, eq_comm]

/-- At $\beta = \bar{p}_{\mathrm{opt}}$, Dinkelbach's objective vanishes:
$g(\bar{p}_{\mathrm{opt}}) = 0$. -/
theorem dinkelbachG_optAverageUoI {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) :
    dinkelbachG C L (optAverageUoI C L) = 0 :=
  (dinkelbach_eq_zero_iff hF (optAverageUoI C L)).mpr rfl

/-- Quantitative strict-decrease bound for $g(\beta)$: for $\beta_1 \le \beta_2$,
$g(\beta_2) - g(\beta_1) \le -(\beta_2 - \beta_1) d_{\min}$. -/
theorem dinkelbachG_sub_le {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    dinkelbachG C L β₂ - dinkelbachG C L β₁ ≤ -(β₂ - β₁) * dMin := by
  suffices dinkelbachG C L β₂ + (β₂ - β₁) * dMin ≤ dinkelbachG C L β₁ by linarith
  refine le_ciInf (fun π ↦ ?_)
  have h1 : dinkelbachG C L β₂ ≤ C π - β₂ * L π := dinkelbachG_le_sub hF β₂ π
  have h2 : (β₂ - β₁) * dMin ≤ (β₂ - β₁) * L π :=
    mul_le_mul_of_nonneg_left (hF.dMin_le_L π) (sub_nonneg.mpr hβ)
  linarith

/-- Dinkelbach's auxiliary function $g(\beta)$ is strictly decreasing on $\mathbb{R}$. -/
theorem dinkelbachG_strictAnti {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) :
    StrictAnti (dinkelbachG C L) := by
  intro β₁ β₂ hlt
  have hsub := dinkelbachG_sub_le hF hlt.le
  have hpos : 0 < (β₂ - β₁) * dMin := mul_pos (sub_pos.mpr hlt) hF.dMin_pos
  linarith

/-- Dinkelbach's auxiliary function $g(\beta)$ is concave on $\mathbb{R}$. -/
theorem dinkelbachG_concave {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) :
    ConcaveOn ℝ Set.univ (dinkelbachG C L) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_ciInf (fun π ↦ ?_)
  have hx : a * dinkelbachG C L x ≤ a * (C π - x * L π) :=
    mul_le_mul_of_nonneg_left (dinkelbachG_le_sub hF x π) ha
  have hy : b * dinkelbachG C L y ≤ b * (C π - y * L π) :=
    mul_le_mul_of_nonneg_left (dinkelbachG_le_sub hF y π) hb
  have hlin : a * (C π - x * L π) + b * (C π - y * L π) =
      (a + b) * C π - (a * x + b * y) * L π := by ring
  calc
    a * dinkelbachG C L x + b * dinkelbachG C L y
      ≤ a * (C π - x * L π) + b * (C π - y * L π) := add_le_add hx hy
    _ = (a + b) * C π - (a * x + b * y) * L π := hlin
    _ = C π - (a * x + b * y) * L π := by rw [hab, one_mul]

/-- The optimal long-term average UoI $\bar{p}_{\mathrm{opt}}$ is the unique root of
$g(\beta) = 0$. -/
theorem existsUnique_dinkelbachG_eq_zero {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) :
    ∃! β : ℝ, dinkelbachG C L β = 0 :=
  ⟨optAverageUoI C L, dinkelbachG_optAverageUoI hF,
    fun β hβ ↦ (dinkelbach_eq_zero_iff hF β).mp hβ⟩

/-! ### 3. Outer Bisection Convergence (`Algorithm 1` / `Algorithm 2`) -/

/-- One outer-layer bisection step on $\mathrm{iv} = (l, u)$: sets $\beta = (l + u) / 2$ and
updates $(l, u)$ to $(\beta, u)$ if $g(\beta) > 0$ and to $(l, \beta)$ otherwise. -/
@[expose] noncomputable def bisecStep (g : ℝ → ℝ) (iv : ℝ × ℝ) : ℝ × ℝ :=
  let β := (iv.1 + iv.2) / 2
  if 0 < g β then (β, iv.2) else (iv.1, β)

/-- Definitional unfolding of `bisecStep`. -/
theorem bisecStep_def (g : ℝ → ℝ) (iv : ℝ × ℝ) :
    bisecStep g iv =
      (let β := (iv.1 + iv.2) / 2
       if 0 < g β then (β, iv.2) else (iv.1, β)) :=
  rfl

/-- Each bisection step `bisecStep g` halves the interval width $u - l$. -/
theorem bisecStep_width (g : ℝ → ℝ) (iv : ℝ × ℝ) :
    (bisecStep g iv).2 - (bisecStep g iv).1 = (iv.2 - iv.1) / 2 := by
  unfold bisecStep
  dsimp only
  split_ifs <;> ring

/-- If $l \le u$, then `(bisecStep g (l, u)).1 ≤ (bisecStep g (l, u)).2`. -/
theorem bisecStep_fst_le_snd (g : ℝ → ℝ) {iv : ℝ × ℝ} (hiv : iv.1 ≤ iv.2) :
    (bisecStep g iv).1 ≤ (bisecStep g iv).2 := by
  have hw := bisecStep_width g iv
  linarith

/-- Generic interval-preservation lemma for bisection of any root `pOpt` where `0 < g β ↔ β < pOpt`
(or `0 < g β → β ≤ pOpt` and `g β ≤ 0 → pOpt ≤ β`). -/
theorem bisecStep_mem_Icc_of_sign {g : ℝ → ℝ} {pOpt : ℝ}
    (hpos_imp : ∀ β, 0 < g β → β ≤ pOpt) (hnonpos_imp : ∀ β, g β ≤ 0 → pOpt ≤ β)
    {iv : ℝ × ℝ} (hmem : pOpt ∈ Set.Icc iv.1 iv.2) :
    pOpt ∈ Set.Icc (bisecStep g iv).1 (bisecStep g iv).2 := by
  unfold bisecStep
  dsimp only
  split_ifs with hpos
  · exact ⟨hpos_imp _ hpos, hmem.2⟩
  · push Not at hpos
    exact ⟨hmem.1, hnonpos_imp _ hpos⟩

/-- If $\bar{p}_{\mathrm{opt}} \in [l, u]$, then after one bisection step with
$g = \mathrm{dinkelbachG}\;C\;L$, $\bar{p}_{\mathrm{opt}}$ remains in the updated interval. -/
theorem bisecStep_mem_Icc {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) {iv : ℝ × ℝ}
    (hmem : optAverageUoI C L ∈ Set.Icc iv.1 iv.2) :
    optAverageUoI C L ∈
      Set.Icc (bisecStep (dinkelbachG C L) iv).1 (bisecStep (dinkelbachG C L) iv).2 :=
  bisecStep_mem_Icc_of_sign
    (fun β h ↦ ((dinkelbach_gt_iff hF β).mpr h).le)
    (fun β h ↦ (dinkelbach_le_iff hF β).mpr h)
    hmem

/-- The bisection interval $(l_n, u_n)$ after $n$ iterations starting from $(l_0, u_0) = (0, 1)$. -/
@[expose] noncomputable def bisecIter (g : ℝ → ℝ) (n : ℕ) : ℝ × ℝ :=
  (bisecStep g)^[n] (0, 1)

/-- Definitional unfolding of `bisecIter`. -/
theorem bisecIter_def (g : ℝ → ℝ) (n : ℕ) :
    bisecIter g n = (bisecStep g)^[n] (0, 1) :=
  rfl

@[simp]
theorem bisecIter_zero (g : ℝ → ℝ) :
    bisecIter g 0 = (0, 1) :=
  rfl

/-- One-step recursion for `bisecIter` at $n + 1$. -/
theorem bisecIter_succ (g : ℝ → ℝ) (n : ℕ) :
    bisecIter g (n + 1) = bisecStep g (bisecIter g n) :=
  Function.iterate_succ_apply' (bisecStep g) n (0, 1)

/-- After $n$ bisection steps starting from $(0, 1)$, the interval width is $(1 / 2)^n$. -/
theorem bisecIter_width (g : ℝ → ℝ) (n : ℕ) :
    (bisecIter g n).2 - (bisecIter g n).1 = (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp [bisecIter]
  | succ n ih =>
    rw [bisecIter_succ, bisecStep_width, ih, pow_succ]
    ring

/-- For every $n \in \mathbb{N}$, the $n$-th bisection interval satisfies $l_n \le u_n$. -/
theorem bisecIter_fst_le_snd (g : ℝ → ℝ) (n : ℕ) :
    (bisecIter g n).1 ≤ (bisecIter g n).2 := by
  have hw := bisecIter_width g n
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Generic interval containment for any root `pOpt ∈ [0, 1]` satisfying the sign condition. -/
theorem mem_bisecIter_of_sign {g : ℝ → ℝ} {pOpt : ℝ} (hp0 : 0 ≤ pOpt) (hp1 : pOpt ≤ 1)
    (hpos_imp : ∀ β, 0 < g β → β ≤ pOpt) (hnonpos_imp : ∀ β, g β ≤ 0 → pOpt ≤ β) (n : ℕ) :
    pOpt ∈ Set.Icc (bisecIter g n).1 (bisecIter g n).2 := by
  induction n with
  | zero => exact ⟨hp0, hp1⟩
  | succ n ih =>
    rw [bisecIter_succ]
    exact bisecStep_mem_Icc_of_sign hpos_imp hnonpos_imp ih

/-- For every $n \in \mathbb{N}$, $\bar{p}_{\mathrm{opt}}$ lies in the $n$-th bisection interval. -/
theorem optAverageUoI_mem_bisecIter {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) (n : ℕ) :
    optAverageUoI C L ∈
      Set.Icc (bisecIter (dinkelbachG C L) n).1 (bisecIter (dinkelbachG C L) n).2 :=
  mem_bisecIter_of_sign (optAverageUoI_nonneg hF) (optAverageUoI_le_one hF)
    (fun β h ↦ ((dinkelbach_gt_iff hF β).mpr h).le)
    (fun β h ↦ (dinkelbach_le_iff hF β).mpr h) n

/-- The midpoint approximation $\beta_n = (l_n + u_n) / 2$ produced at iteration $n$. -/
@[expose] noncomputable def bisecApprox (g : ℝ → ℝ) (n : ℕ) : ℝ :=
  ((bisecIter g n).1 + (bisecIter g n).2) / 2

/-- Definitional unfolding of `bisecApprox`. -/
theorem bisecApprox_def (g : ℝ → ℝ) (n : ℕ) :
    bisecApprox g n = ((bisecIter g n).1 + (bisecIter g n).2) / 2 :=
  rfl

/-- Generic $(1/2)^{n+1}$ error bound for `bisecApprox g n`. -/
theorem abs_bisecApprox_sub_le_of_sign {g : ℝ → ℝ} {pOpt : ℝ} (hp0 : 0 ≤ pOpt) (hp1 : pOpt ≤ 1)
    (hpos_imp : ∀ β, 0 < g β → β ≤ pOpt) (hnonpos_imp : ∀ β, g β ≤ 0 → pOpt ≤ β) (n : ℕ) :
    |bisecApprox g n - pOpt| ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  have hmem := mem_bisecIter_of_sign hp0 hp1 hpos_imp hnonpos_imp n
  have hw := bisecIter_width g n
  rw [bisecApprox_def, abs_le]
  have hpow : (1 / 2 : ℝ) ^ (n + 1) = ((1 / 2 : ℝ) ^ n) / 2 := by
    rw [pow_succ]
    ring
  rw [hpow, ← hw]
  constructor <;> linarith [hmem.1, hmem.2]

/-- Generic geometric convergence of `bisecApprox g` to `pOpt`. -/
theorem tendsto_bisecApprox_of_sign {g : ℝ → ℝ} {pOpt : ℝ} (hp0 : 0 ≤ pOpt) (hp1 : pOpt ≤ 1)
    (hpos_imp : ∀ β, 0 < g β → β ≤ pOpt) (hnonpos_imp : ∀ β, g β ≤ 0 → pOpt ≤ β) :
    Tendsto (bisecApprox g) atTop (𝓝 pOpt) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  refine squeeze_zero_norm (fun n ↦ ?_) hpow
  rw [Real.norm_eq_abs]
  exact abs_bisecApprox_sub_le_of_sign hp0 hp1 hpos_imp hnonpos_imp n

/-- After $n$ outer-layer bisection iterations of `Bisec-RVI`, the midpoint approximation
$\beta_n$ is within $(1 / 2)^{n+1}$ of $\bar{p}_{\mathrm{opt}}$. -/
theorem abs_bisecApprox_sub_optAverageUoI_le {ι : Type*} [Nonempty ι] {C L : ι → ℝ}
    {dMin dMax : ℝ} (hF : IsFeasiblePolicyFamily C L dMin dMax) (n : ℕ) :
    |bisecApprox (dinkelbachG C L) n - optAverageUoI C L| ≤ (1 / 2 : ℝ) ^ (n + 1) :=
  abs_bisecApprox_sub_le_of_sign (optAverageUoI_nonneg hF) (optAverageUoI_le_one hF)
    (fun β h ↦ ((dinkelbach_gt_iff hF β).mpr h).le)
    (fun β h ↦ (dinkelbach_le_iff hF β).mpr h) n

/-- The `Bisec-RVI` midpoint sequence $\beta_n$ converges to $\bar{p}_{\mathrm{opt}}$. -/
theorem tendsto_bisecApprox_optAverageUoI {ι : Type*} [Nonempty ι] {C L : ι → ℝ} {dMin dMax : ℝ}
    (hF : IsFeasiblePolicyFamily C L dMin dMax) :
    Tendsto (bisecApprox (dinkelbachG C L)) atTop (𝓝 (optAverageUoI C L)) :=
  tendsto_bisecApprox_of_sign (optAverageUoI_nonneg hF) (optAverageUoI_le_one hF)
    (fun β h ↦ ((dinkelbach_gt_iff hF β).mpr h).le)
    (fun β h ↦ (dinkelbach_le_iff hF β).mpr h)

end Papers.arxiv_2405_02924
