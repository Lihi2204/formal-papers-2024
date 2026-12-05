module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyup Seong, Juha Park, Dong-Hyun Jung,
   Jeonghun Park, Wonjae Shin, "Rate-Splitting for Joint Unicast and Multicast Transmission in
   LEO Satellite Networks with Non-Uniform Traffic Demand", arXiv:2408.02872 (v1),
   https://arxiv.org/abs/2408.02872v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02872.ChannelModel
public import Papers.arxiv_2408_02872.SignalModel
public import Papers.arxiv_2408_02872.KktPrecoder
public import Papers.arxiv_2408_02872.KktPortion

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# Benchmark Transmission Schemes, MAE Evaluation Metric, and Intended-Domain LEO Witness

Formalization of Remark 4 in Section III-B (joint optimization of common-rate portions vs. fixed
portion schemes) and Section IV ("Performance Evaluation": default multicast regularization
parameter $\eta_{\sf mc}$, Layered Division Multiplexing `LDM-RM-NOUM` baseline and strict RSMA
rate-matching dominance, Orthogonal Unicast and Multicast `RM-OUM` baseline, Mean Absolute Error
rate-matching metric, and a concrete non-degenerate multi-user $2 \times 2$ UPA LEO satellite
system witness jointly inhabiting all problem formulations and positive-definite KKT matrices) of
Jaehyup Seong, Juha Park, Dong-Hyun Jung, Jeonghun Park, and Wonjae Shin, *Rate-Splitting for
Joint Unicast and Multicast Transmission in LEO Satellite Networks with Non-Uniform Traffic
Demand* (`arXiv:2408.02872v1`).

All declarations in this module hold under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* **Default multicast regularization parameter**:
  * `Papers.arxiv_2408_02872.noumDefaultEtaMc`,
    `Papers.arxiv_2408_02872.noumDefaultEtaMc_nonneg`,
    `Papers.arxiv_2408_02872.noumDefaultEtaMc_pos`.
* **`LDM-RM-NOUM` baseline and RSMA optimality dominance**:
  * `Papers.arxiv_2408_02872.noumLdmPortionVec`,
    `Papers.arxiv_2408_02872.noumLdmPortionVec_ne_zero`,
    `Papers.arxiv_2408_02872.sum_sq_noumLdmPortionVec`,
    `Papers.arxiv_2408_02872.noumCommonPortionUnicast_noumLdmPortionVec`,
    `Papers.arxiv_2408_02872.noumCommonPortionMulticast_noumLdmPortionVec`,
    `Papers.arxiv_2408_02872.noumP5Objective_noumLdmPortionVec`.
  * `Papers.arxiv_2408_02872.noumP5Objective_nonneg`,
    `Papers.arxiv_2408_02872.noumP5Objective_ciInf_le_ldm`,
    `Papers.arxiv_2408_02872.exists_noumP5Objective_lt_ldm`,
    `Papers.arxiv_2408_02872.noumP5Objective_ciInf_lt_ldm`,
    `Papers.arxiv_2408_02872.exists_noumP5Objective_strictly_lt_ldm`.
* **`RM-OUM` baseline and Mean Absolute Error (MAE) metric**:
  * `Papers.arxiv_2408_02872.noumOumMulticastRate`,
    `Papers.arxiv_2408_02872.noumOumUnicastRate`,
    `Papers.arxiv_2408_02872.noumOumMulticastRate_nonneg`,
    `Papers.arxiv_2408_02872.noumOumUnicastRate_nonneg`,
    `Papers.arxiv_2408_02872.noumOumUnicastRate_le_noumPrivateRateBar`.
  * `Papers.arxiv_2408_02872.noumMeanAbsError`,
    `Papers.arxiv_2408_02872.noumMeanAbsError_nonneg`,
    `Papers.arxiv_2408_02872.noumMeanAbsError_self`,
    `Papers.arxiv_2408_02872.noumMeanAbsError_eq_zero_iff`,
    `Papers.arxiv_2408_02872.noumMeanAbsError_sq_le`.
* **Concrete non-degenerate multi-user $2 \times 2$ UPA LEO system witness**:
  * `Papers.arxiv_2408_02872.exists_nondegenerate_leo_noum_system`.

## Source correspondence

In `arXiv.tex`:
* Section III-B Remark 4 (lines 1571–1578) and Section IV (lines 1751–1756, 1801–1811):
  `noumLdmPortionVec`, `noumCommonPortionUnicast_noumLdmPortionVec`,
  `noumCommonPortionMulticast_noumLdmPortionVec`, `noumP5Objective_noumLdmPortionVec`,
  `noumP5Objective_ciInf_le_ldm`, `exists_noumP5Objective_lt_ldm`, `noumP5Objective_ciInf_lt_ldm`,
  `exists_noumP5Objective_strictly_lt_ldm`.
* Section IV default regularization parameter $\eta_{\sf mc}$ (line 1706): `noumDefaultEtaMc`,
  `noumDefaultEtaMc_def`, `noumDefaultEtaMc_nonneg`, `noumDefaultEtaMc_pos`.
* Section IV `RM-OUM` baseline (lines 1726–1750 and line 1814): `noumOumMulticastRate`,
  `noumOumMulticastRate_def`, `noumOumUnicastRate`, `noumOumUnicastRate_def`,
  `noumOumMulticastRate_nonneg`, `noumOumUnicastRate_nonneg`,
  `noumOumUnicastRate_le_noumPrivateRateBar`.
* Section IV Mean Absolute Error Eq. (58) (lines 1839–1843): `noumMeanAbsError`,
  `noumMeanAbsError_def`, `noumMeanAbsError_nonneg`, `noumMeanAbsError_self`,
  `noumMeanAbsError_eq_zero_iff`, `noumMeanAbsError_sq_le`.
* Joint intended-domain inhabitation across Sections II–IV:
  `exists_nondegenerate_leo_noum_system`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02872

open scoped BigOperators ComplexOrder

/-! ### Default Regularization Parameter and `LDM-RM-NOUM` Optimality Comparison -/

section BenchmarksAndMetrics

variable {K Nt : ℕ}

/-- Default multicast regularization parameter $\eta_{\sf mc}$, defined as the ratio of the
average unicast traffic demand $\frac{1}{K}\sum_{j=1}^K R_{{\sf target}, j}$ to the multicast
traffic demand $R_{\sf target, mc}$. -/
noncomputable def noumDefaultEtaMc (rTarget : Fin K → ℝ) (rTargetMc : ℝ) : ℝ :=
  ((1 / (K : ℝ)) * ∑ j : Fin K, rTarget j) / rTargetMc

theorem noumDefaultEtaMc_def (rTarget : Fin K → ℝ) (rTargetMc : ℝ) :
    noumDefaultEtaMc rTarget rTargetMc =
      ((1 / (K : ℝ)) * ∑ j : Fin K, rTarget j) / rTargetMc := by
  rfl

/-- The default regularization parameter $\eta_{\sf mc}$ is non-negative when all unicast and
multicast traffic demands are non-negative. -/
theorem noumDefaultEtaMc_nonneg {rTarget : Fin K → ℝ} {rTargetMc : ℝ}
    (hUC : ∀ j : Fin K, 0 ≤ rTarget j) (hMC : 0 ≤ rTargetMc) :
    0 ≤ noumDefaultEtaMc rTarget rTargetMc := by
  rw [noumDefaultEtaMc_def]
  have hsum : 0 ≤ ∑ j : Fin K, rTarget j := Finset.sum_nonneg fun j _ ↦ hUC j
  positivity

/-- The default regularization parameter $\eta_{\sf mc}$ is strictly positive when $K \ge 1$, all
unicast traffic demands are strictly positive, and the multicast traffic demand is strictly
positive. -/
theorem noumDefaultEtaMc_pos [NeZero K] {rTarget : Fin K → ℝ} {rTargetMc : ℝ}
    (hUC : ∀ j : Fin K, 0 < rTarget j) (hMC : 0 < rTargetMc) :
    0 < noumDefaultEtaMc rTarget rTargetMc := by
  rw [noumDefaultEtaMc_def]
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsum : 0 < ∑ j : Fin K, rTarget j :=
    Finset.sum_pos (fun j _ ↦ hUC j) Finset.univ_nonempty
  positivity

/-- Auxiliary portion allocation vector $\mathbf{v}_{\sf LDM} = [0, \dots, 0, 1]^{\sf T} \in
\mathbb{R}^{K+1}$ realizing the Layered Division Multiplexing (`LDM-RM-NOUM`) benchmark as the
special case in which the common stream is dedicated solely to the multicast message. -/
def noumLdmPortionVec (K : ℕ) : Fin (K + 1) → ℝ :=
  fun m ↦ if m = Fin.last K then 1 else 0

theorem noumLdmPortionVec_def (K : ℕ) :
    noumLdmPortionVec K = fun m ↦ if m = Fin.last K then 1 else 0 := by
  rfl

@[simp, grind =]
theorem noumLdmPortionVec_apply (K : ℕ) (m : Fin (K + 1)) :
    noumLdmPortionVec K m = if m = Fin.last K then 1 else 0 := by
  rfl

@[grind =]
theorem noumLdmPortionVec_castSucc (j : Fin K) :
    noumLdmPortionVec K (Fin.castSucc j) = 0 := by
  simp [noumLdmPortionVec_apply, Fin.castSucc_ne_last j]

@[grind =]
theorem noumLdmPortionVec_last :
    noumLdmPortionVec K (Fin.last K) = 1 := by
  simp [noumLdmPortionVec_apply]

/-- The `LDM-RM-NOUM` portion allocation vector $\mathbf{v}_{\sf LDM} = [0, \dots, 0, 1]^{\sf T}$
is nonzero. -/
theorem noumLdmPortionVec_ne_zero : noumLdmPortionVec K ≠ 0 := by
  intro h
  have hlast : noumLdmPortionVec K (Fin.last K) = 0 := congr_fun h (Fin.last K)
  rw [noumLdmPortionVec_last] at hlast
  norm_num at hlast

/-- The squared Euclidean norm of $\mathbf{v}_{\sf LDM} = [0, \dots, 0, 1]^{\sf T}$ equals $1$. -/
theorem sum_sq_noumLdmPortionVec :
    (∑ m : Fin (K + 1), (noumLdmPortionVec K m) ^ 2) = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castSucc_ne_last]

/-- Under $\mathbf{v}_{\sf LDM} = [0, \dots, 0, 1]^{\sf T}$, every unicast common-rate portion
ratio ($m < K$) vanishes. -/
@[simp]
theorem noumPortionRatio_noumLdmPortionVec_castSucc (j : Fin K) :
    noumPortionRatio (noumLdmPortionVec K) (Fin.castSucc j) = 0 := by
  rw [noumPortionRatio_def, noumLdmPortionVec_castSucc, sum_sq_noumLdmPortionVec]
  norm_num

/-- Under $\mathbf{v}_{\sf LDM} = [0, \dots, 0, 1]^{\sf T}$, the multicast common-rate portion
ratio ($m = K$) equals $1$. -/
@[simp]
theorem noumPortionRatio_noumLdmPortionVec_last :
    noumPortionRatio (noumLdmPortionVec K) (Fin.last K) = 1 := by
  rw [noumPortionRatio_def, noumLdmPortionVec_last, sum_sq_noumLdmPortionVec]
  norm_num

/-- In the `LDM-RM-NOUM` benchmark ($\mathbf{v} = \mathbf{v}_{\sf LDM}$), zero common-stream rate
is allocated to every unicast message: $C_j(\bar{\mathbf{f}}, \mathbf{v}_{\sf LDM}) = 0$. -/
@[simp]
theorem noumCommonPortionUnicast_noumLdmPortionVec (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (fBar : Fin (K + 1) × Fin Nt → ℂ) (j : Fin K) :
    noumCommonPortionUnicast a γ σnSq P α fBar (noumLdmPortionVec K) j = 0 := by
  rw [noumCommonPortionUnicast_def, noumPortionRatio_noumLdmPortionVec_castSucc, zero_mul]

/-- In the `LDM-RM-NOUM` benchmark ($\mathbf{v} = \mathbf{v}_{\sf LDM}$), the entire smooth
minimum common rate is allocated to the multicast message:
$C_{\sf mc}(\bar{\mathbf{f}}, \mathbf{v}_{\sf LDM}) =
\mathrm{LSE}_\alpha(\bar{R}_{\sf c}(\bar{\mathbf{f}}))$. -/
@[simp]
theorem noumCommonPortionMulticast_noumLdmPortionVec (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    noumCommonPortionMulticast a γ σnSq P α fBar (noumLdmPortionVec K) =
      noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar) := by
  rw [noumCommonPortionMulticast_def, noumPortionRatio_noumLdmPortionVec_last, one_mul]

/-- Under $\mathbf{v} = \mathbf{v}_{\sf LDM}$, the unconstrained Problem $\mathscr{P}_5$ objective
reduces to the `LDM-RM-NOUM` objective in which each unicast demand $R_{{\sf target}, j}$ is
served solely by the private rate $\bar{R}_{{\sf p}, j}(\bar{\mathbf{f}})$ and the multicast
demand $R_{\sf target, mc}$ is served by the full smooth common rate. -/
theorem noumP5Objective_noumLdmPortionVec (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc ηMc : ℝ)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar (noumLdmPortionVec K) =
      (∑ j : Fin K, (rTarget j - noumRayleighPrivateRate a γ σnSq P fBar j) ^ 2) +
        ηMc * (rTargetMc - noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar)) ^ 2 := by
  rw [noumP5Objective_def]
  simp

/-- The unconstrained rate-matching objective $f(\bar{\mathbf{f}}, \mathbf{v})$ of Problem
$\mathscr{P}_5$ is non-negative whenever the multicast regularization weight satisfies
$\eta_{\sf mc} \ge 0$. -/
theorem noumP5Objective_nonneg (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc : ℝ) {ηMc : ℝ} (hηMc : 0 ≤ ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) (v : Fin (K + 1) → ℝ) :
    0 ≤ noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar v := by
  rw [noumP5Objective_eq_noumRayleighObjective, noumRayleighObjective_def]
  exact noumP1Objective_nonneg _ _ _ _ _ _ hηMc

private theorem bddBelow_noumP5Objective (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc : ℝ) {ηMc : ℝ} (hηMc : 0 ≤ ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    BddBelow (Set.range fun v : {v : Fin (K + 1) → ℝ // v ≠ 0} ↦
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar v.1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact noumP5Objective_nonneg a γ σnSq P α rTarget rTargetMc hηMc fBar v.1

/-- For any stacked precoder $\bar{\mathbf{f}}$ and regularization parameter
$\eta_{\sf mc} \ge 0$, the optimal RSMA common-rate portion objective over
$\mathbf{v} \in \mathbb{R}^{K+1} \setminus \{0\}$ is at most the `LDM-RM-NOUM` objective at
$\mathbf{v}_{\sf LDM} = [0, \dots, 0, 1]^{\sf T}$, since `LDM-RM-NOUM` restricts $\mathbf{v}$ to
a single point of the feasible RSMA portion space. -/
theorem noumP5Objective_ciInf_le_ldm (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc : ℝ) {ηMc : ℝ} (hηMc : 0 ≤ ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) :
    (⨅ v : {v : Fin (K + 1) → ℝ // v ≠ 0},
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar v.1) ≤
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar (noumLdmPortionVec K) :=
  ciInf_le (bddBelow_noumP5Objective a γ σnSq P α rTarget rTargetMc hηMc fBar)
    ⟨noumLdmPortionVec K, noumLdmPortionVec_ne_zero⟩

/-- Whenever the smooth common rate $L = \mathrm{LSE}_\alpha(\bar{R}_{\sf c}(\bar{\mathbf{f}}))$
is strictly positive, the multicast traffic demand satisfies $R_{\sf target, mc} \le L$, and at
least one unicast user $j_0$ has unmet private-stream demand
$\bar{R}_{{\sf p}, j_0}(\bar{\mathbf{f}}) < R_{{\sf target}, j_0}$ (with $\eta_{\sf mc} \ge 0$),
there exists a nonzero RSMA portion allocation vector $\mathbf{v}$ assigning strictly positive
common-rate portions to both user $j_0$ and the multicast message that achieves a strictly smaller
rate-matching disparity than `LDM-RM-NOUM`. -/
theorem exists_noumP5Objective_lt_ldm (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc : ℝ) {ηMc : ℝ} (hηMc : 0 ≤ ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {j₀ : Fin K}
    (hLSE : 0 < noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar))
    (hMc : rTargetMc ≤ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar))
    (hUc : noumRayleighPrivateRate a γ σnSq P fBar j₀ < rTarget j₀) :
    ∃ v : Fin (K + 1) → ℝ,
      v ≠ 0 ∧
      0 < v (Fin.castSucc j₀) ∧
      0 < noumCommonPortionUnicast a γ σnSq P α fBar v j₀ ∧
      0 < noumCommonPortionMulticast a γ σnSq P α fBar v ∧
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar v <
        noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar (noumLdmPortionVec K) := by
  set L := noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar)
  set d₀ := rTarget j₀ - noumRayleighPrivateRate a γ σnSq P fBar j₀
  set ΔMc := L - rTargetMc
  have hd₀ : 0 < d₀ := sub_pos.mpr hUc
  have hΔMc : 0 ≤ ΔMc := sub_nonneg.mpr hMc
  have hnum_pos : 0 < d₀ + ηMc * ΔMc := by
    have hmul : 0 ≤ ηMc * ΔMc := mul_nonneg hηMc hΔMc
    linarith
  have hden_pos : 0 < L * (1 + ηMc) := mul_pos hLSE (by linarith)
  let t : ℝ := min (1 / 2) ((d₀ + ηMc * ΔMc) / (L * (1 + ηMc)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hnum_pos hden_pos)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_frac : t ≤ (d₀ + ηMc * ΔMc) / (L * (1 + ηMc)) := min_le_right _ _
  have h1mt_pos : 0 < 1 - t := by linarith
  let v : Fin (K + 1) → ℝ :=
    Fin.lastCases (Real.sqrt (1 - t)) (fun j ↦ if j = j₀ then Real.sqrt t else 0)
  have hv_j₀ : v (Fin.castSucc j₀) = Real.sqrt t := by
    simp [v]
  have hv_j₀_pos : 0 < v (Fin.castSucc j₀) := by
    rw [hv_j₀]
    exact Real.sqrt_pos.mpr ht_pos
  have hv_sum : (∑ m : Fin (K + 1), (v m) ^ 2) = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hsum_uc :
        (∑ j : Fin K, (if j = j₀ then Real.sqrt t else (0 : ℝ)) ^ 2) = t := by
      rw [Finset.sum_eq_single j₀]
      · simp [Real.sq_sqrt ht_pos.le]
      · intro j _ hj
        simp [hj]
      · intro hj₀
        exact (hj₀ (Finset.mem_univ j₀)).elim
    rw [hsum_uc, Real.sq_sqrt h1mt_pos.le]
    ring
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0] at hv_sum
    simp at hv_sum
  have hratio_j₀ : noumPortionRatio v (Fin.castSucc j₀) = t := by
    rw [noumPortionRatio_def, hv_j₀, hv_sum, div_one, Real.sq_sqrt ht_pos.le]
  have hratio_other : ∀ j : Fin K, j ≠ j₀ → noumPortionRatio v (Fin.castSucc j) = 0 := by
    intro j hj
    rw [noumPortionRatio_def, hv_sum, div_one]
    simp [v, hj]
  have hratio_mc : noumPortionRatio v (Fin.last K) = 1 - t := by
    rw [noumPortionRatio_def, hv_sum, div_one]
    simp [v, Real.sq_sqrt h1mt_pos.le]
  have hcUni_j₀ : noumCommonPortionUnicast a γ σnSq P α fBar v j₀ = t * L := by
    rw [noumCommonPortionUnicast_def, hratio_j₀]
  have hcUni_other :
      ∀ j : Fin K, j ≠ j₀ → noumCommonPortionUnicast a γ σnSq P α fBar v j = 0 := by
    intro j hj
    rw [noumCommonPortionUnicast_def, hratio_other j hj, zero_mul]
  have hcMc : noumCommonPortionMulticast a γ σnSq P α fBar v = (1 - t) * L := by
    rw [noumCommonPortionMulticast_def, hratio_mc]
  have hcUni_pos : 0 < noumCommonPortionUnicast a γ σnSq P α fBar v j₀ := by
    rw [hcUni_j₀]
    exact mul_pos ht_pos hLSE
  have hcMc_pos : 0 < noumCommonPortionMulticast a γ σnSq P α fBar v := by
    rw [hcMc]
    exact mul_pos h1mt_pos hLSE
  refine ⟨v, hv_ne, hv_j₀_pos, hcUni_pos, hcMc_pos, ?_⟩
  rw [noumP5Objective_def, noumP5Objective_noumLdmPortionVec]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
  have herase_eq :
      (∑ j ∈ Finset.univ.erase j₀,
          (rTarget j - (noumRayleighPrivateRate a γ σnSq P fBar j +
            noumCommonPortionUnicast a γ σnSq P α fBar v j)) ^ 2) =
        ∑ j ∈ Finset.univ.erase j₀,
          (rTarget j - noumRayleighPrivateRate a γ σnSq P fBar j) ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hcUni_other j (Finset.ne_of_mem_erase hj), add_zero]
  rw [herase_eq, hcUni_j₀, hcMc]
  have hdiff_id :
      ((rTarget j₀ - (noumRayleighPrivateRate a γ σnSq P fBar j₀ + t * L)) ^ 2 +
          ηMc * (rTargetMc - (1 - t) * L) ^ 2) -
        ((rTarget j₀ - noumRayleighPrivateRate a γ σnSq P fBar j₀) ^ 2 +
          ηMc * (rTargetMc - L) ^ 2) =
        t * L * (t * (L * (1 + ηMc)) - 2 * (d₀ + ηMc * ΔMc)) := by
    dsimp [d₀, ΔMc]
    ring
  have hbound : t * (L * (1 + ηMc)) ≤ d₀ + ηMc * ΔMc :=
    (le_div_iff₀ hden_pos).mp ht_le_frac
  have hfactor_neg : t * (L * (1 + ηMc)) - 2 * (d₀ + ηMc * ΔMc) < 0 := by linarith
  have hprod_neg : t * L * (t * (L * (1 + ηMc)) - 2 * (d₀ + ηMc * ΔMc)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos ht_pos hLSE) hfactor_neg
  linarith

/-- Under the hypotheses of `exists_noumP5Objective_lt_ldm`, the infimum of the RSMA Problem
$\mathscr{P}_5$ objective over $\mathbf{v} \in \mathbb{R}^{K+1} \setminus \{0\}$ is strictly
smaller than the `LDM-RM-NOUM` objective. -/
theorem noumP5Objective_ciInf_lt_ldm (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P α : ℝ) (rTarget : Fin K → ℝ) (rTargetMc : ℝ) {ηMc : ℝ} (hηMc : 0 ≤ ηMc)
    (fBar : Fin (K + 1) × Fin Nt → ℂ) {j₀ : Fin K}
    (hLSE : 0 < noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar))
    (hMc : rTargetMc ≤ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P fBar))
    (hUc : noumRayleighPrivateRate a γ σnSq P fBar j₀ < rTarget j₀) :
    (⨅ v : {v : Fin (K + 1) → ℝ // v ≠ 0},
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar v.1) <
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc fBar (noumLdmPortionVec K) := by
  obtain ⟨v, hv_ne, _, _, _, hv_lt⟩ :=
    exists_noumP5Objective_lt_ldm a γ σnSq P α rTarget rTargetMc hηMc fBar hLSE hMc hUc
  exact (ciInf_le (bddBelow_noumP5Objective a γ σnSq P α rTarget rTargetMc hηMc fBar)
    ⟨v, hv_ne⟩).trans_lt hv_lt

/-! ### `RM-OUM` Baseline and Mean Absolute Error (MAE) Metric -/

/-- Achievable multicast rate at user $k$ in the Orthogonal Unicast and Multicast (`RM-OUM`)
benchmark, where time or frequency resources are divided in half (pre-log factor $1/2$) so that
the multicast stream experiences no unicast interference:
$$R_{{\sf mc}, k}^{\sf OUM} =
  \frac{1}{2} \log_2\!\left(1 +
    \frac{\gamma_k |\mathbf{a}_k^{\sf H} \mathbf{f}_{\sf mc}|^2}{\sigma_n^2 / P}\right).$$ -/
noncomputable def noumOumMulticastRate (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fmc : Fin Nt → ℂ) (k : Fin K) : ℝ :=
  (1 / 2 : ℝ) * Real.logb 2 (1 + γ k * ‖star (a k) ⬝ᵥ fmc‖ ^ 2 / (σnSq / P))

theorem noumOumMulticastRate_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fmc : Fin Nt → ℂ) (k : Fin K) :
    noumOumMulticastRate a γ σnSq P fmc k =
      (1 / 2 : ℝ) * Real.logb 2 (1 + γ k * ‖star (a k) ⬝ᵥ fmc‖ ^ 2 / (σnSq / P)) := by
  rfl

/-- Achievable unicast rate at user $k$ in the Orthogonal Unicast and Multicast (`RM-OUM`)
benchmark, where unicast transmission occupies half of the orthogonal resource (pre-log factor
$1/2$) while experiencing inter-user interference from other unicast streams:
$$R_k^{\sf OUM} = \frac{1}{2} \bar{R}_{{\sf p}, k}.$$ -/
noncomputable def noumOumUnicastRate (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (f : Fin K → Fin Nt → ℂ) (k : Fin K) : ℝ :=
  (1 / 2 : ℝ) * noumPrivateRateBar a γ σnSq P f k

theorem noumOumUnicastRate_def (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (f : Fin K → Fin Nt → ℂ) (k : Fin K) :
    noumOumUnicastRate a γ σnSq P f k =
      (1 / 2 : ℝ) * noumPrivateRateBar a γ σnSq P f k := by
  rfl

/-- The `RM-OUM` multicast rate at user $k$ is non-negative when $\gamma_k \ge 0$,
$\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumOumMulticastRate_nonneg (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (fmc : Fin Nt → ℂ) (k : Fin K) (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    0 ≤ noumOumMulticastRate a γ σnSq P fmc k := by
  rw [noumOumMulticastRate_def]
  refine mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) ?_)
  have hfrac : 0 ≤ γ k * ‖star (a k) ⬝ᵥ fmc‖ ^ 2 / (σnSq / P) :=
    div_nonneg (by positivity) (div_pos hσ hP).le
  linarith

/-- The `RM-OUM` unicast rate at user $k$ is non-negative when $\gamma_k \ge 0$,
$\sigma_n^2 > 0$, and $P > 0$. -/
theorem noumOumUnicastRate_nonneg (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ) (σnSq P : ℝ)
    (f : Fin K → Fin Nt → ℂ) (k : Fin K) (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    0 ≤ noumOumUnicastRate a γ σnSq P f k := by
  rw [noumOumUnicastRate_def]
  exact mul_nonneg (by norm_num) (noumPrivateRateBar_nonneg a γ σnSq P f k hγ hσ hP)

/-- Because `RM-OUM` divides the time or frequency resource in half between unicast and multicast
transmissions, its unicast rate for user $k$ never exceeds the non-orthogonal private-stream rate
$\bar{R}_{{\sf p}, k}$ achieved with the same unicast precoders. -/
theorem noumOumUnicastRate_le_noumPrivateRateBar (a : Fin K → Fin Nt → ℂ) (γ : Fin K → ℝ)
    (σnSq P : ℝ) (f : Fin K → Fin Nt → ℂ) (k : Fin K)
    (hγ : 0 ≤ γ k) (hσ : 0 < σnSq) (hP : 0 < P) :
    noumOumUnicastRate a γ σnSq P f k ≤ noumPrivateRateBar a γ σnSq P f k := by
  rw [noumOumUnicastRate_def]
  have hpriv : 0 ≤ noumPrivateRateBar a γ σnSq P f k :=
    noumPrivateRateBar_nonneg a γ σnSq P f k hγ hσ hP
  linarith

/-- Mean Absolute Error (MAE) between the unicast and multicast traffic demands
$(R_{{\sf target}, j}, R_{\sf target, mc})$ and the offered instantaneous rates
$(R_j^{\sf ins}, C_{\sf mc}^{\sf ins})$:
$$\mathrm{MAE} = \frac{1}{K + 1}
  \left(\sum_{j=1}^K |R_{{\sf target}, j} - R_j^{\sf ins}| +
    |R_{\sf target, mc} - C_{\sf mc}^{\sf ins}|\right).$$ -/
noncomputable def noumMeanAbsError (rTarget : Fin K → ℝ) (rTargetMc : ℝ)
    (rInst : Fin K → ℝ) (cMcInst : ℝ) : ℝ :=
  (1 / ((K : ℝ) + 1)) *
    ((∑ j : Fin K, |rTarget j - rInst j|) + |rTargetMc - cMcInst|)

theorem noumMeanAbsError_def (rTarget : Fin K → ℝ) (rTargetMc : ℝ)
    (rInst : Fin K → ℝ) (cMcInst : ℝ) :
    noumMeanAbsError rTarget rTargetMc rInst cMcInst =
      (1 / ((K : ℝ) + 1)) *
        ((∑ j : Fin K, |rTarget j - rInst j|) + |rTargetMc - cMcInst|) := by
  rfl

/-- The Mean Absolute Error (MAE) rate-matching metric is always non-negative. -/
theorem noumMeanAbsError_nonneg (rTarget : Fin K → ℝ) (rTargetMc : ℝ)
    (rInst : Fin K → ℝ) (cMcInst : ℝ) :
    0 ≤ noumMeanAbsError rTarget rTargetMc rInst cMcInst := by
  rw [noumMeanAbsError_def]
  have hsum : 0 ≤ ∑ j : Fin K, |rTarget j - rInst j| :=
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have habs : 0 ≤ |rTargetMc - cMcInst| := abs_nonneg _
  positivity

@[simp]
theorem noumMeanAbsError_self (rTarget : Fin K → ℝ) (rTargetMc : ℝ) :
    noumMeanAbsError rTarget rTargetMc rTarget rTargetMc = 0 := by
  rw [noumMeanAbsError_def]
  simp

/-- The Mean Absolute Error (MAE) vanishes if and only if every unicast user's offered rate
$R_j^{\sf ins}$ equals its target demand $R_{{\sf target}, j}$ and the offered multicast rate
$C_{\sf mc}^{\sf ins}$ equals $R_{\sf target, mc}$. -/
theorem noumMeanAbsError_eq_zero_iff (rTarget : Fin K → ℝ) (rTargetMc : ℝ)
    (rInst : Fin K → ℝ) (cMcInst : ℝ) :
    noumMeanAbsError rTarget rTargetMc rInst cMcInst = 0 ↔
      (∀ j : Fin K, rInst j = rTarget j) ∧ cMcInst = rTargetMc := by
  rw [noumMeanAbsError_def]
  have hK1 : 0 < 1 / ((K : ℝ) + 1) := by positivity
  rw [mul_eq_zero, or_iff_right hK1.ne']
  have hsum_nonneg : 0 ≤ ∑ j : Fin K, |rTarget j - rInst j| :=
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have habs_nonneg : 0 ≤ |rTargetMc - cMcInst| := abs_nonneg _
  constructor
  · intro h0
    have hsum0 : (∑ j : Fin K, |rTarget j - rInst j|) = 0 := by linarith
    have habs0 : |rTargetMc - cMcInst| = 0 := by linarith
    have hUC : ∀ j : Fin K, rInst j = rTarget j := by
      intro j
      have hj :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (rTarget i - rInst i)).mp
          hsum0 j (Finset.mem_univ j)
      linarith [abs_eq_zero.mp hj]
    have hMC : cMcInst = rTargetMc := by
      linarith [abs_eq_zero.mp habs0]
    exact ⟨hUC, hMC⟩
  · rintro ⟨hUC, hMC⟩
    have hsum0 : (∑ j : Fin K, |rTarget j - rInst j|) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hUC j, sub_self, abs_zero]
    rw [hsum0, hMC, sub_self, abs_zero, add_zero]

/-- Cauchy–Schwarz quadratic bound relating the squared Mean Absolute Error (MAE) to the mean
squared rate-matching disparity across the $K$ unicast messages and the multicast message:
$$\mathrm{MAE}^2 \le \frac{1}{K + 1}
  \left(\sum_{j=1}^K (R_{{\sf target}, j} - R_j^{\sf ins})^2 +
    (R_{\sf target, mc} - C_{\sf mc}^{\sf ins})^2\right).$$ -/
theorem noumMeanAbsError_sq_le (rTarget : Fin K → ℝ) (rTargetMc : ℝ)
    (rInst : Fin K → ℝ) (cMcInst : ℝ) :
    (noumMeanAbsError rTarget rTargetMc rInst cMcInst) ^ 2 ≤
      (1 / ((K : ℝ) + 1)) *
        ((∑ j : Fin K, (rTarget j - rInst j) ^ 2) + (rTargetMc - cMcInst) ^ 2) := by
  let μ : ℝ := noumMeanAbsError rTarget rTargetMc rInst cMcInst
  let e : Fin (K + 1) → ℝ :=
    Fin.lastCases |rTargetMc - cMcInst| (fun j ↦ |rTarget j - rInst j|)
  have hK1_pos : 0 < (K : ℝ) + 1 := by positivity
  have hsum_e : (∑ m : Fin (K + 1), e m) = ((K : ℝ) + 1) * μ := by
    rw [Fin.sum_univ_castSucc]
    simp only [e, Fin.lastCases_castSucc, Fin.lastCases_last, μ, noumMeanAbsError_def]
    field_simp [hK1_pos.ne']
  have hsum_sq_e :
      (∑ m : Fin (K + 1), (e m) ^ 2) =
        (∑ j : Fin K, (rTarget j - rInst j) ^ 2) + (rTargetMc - cMcInst) ^ 2 := by
    rw [Fin.sum_univ_castSucc]
    simp [e, sq_abs]
  have hvar_nonneg : 0 ≤ ∑ m : Fin (K + 1), (e m - μ) ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ sq_nonneg _
  have hvar_expand :
      (∑ m : Fin (K + 1), (e m - μ) ^ 2) =
        (∑ m : Fin (K + 1), (e m) ^ 2) - ((K : ℝ) + 1) * μ ^ 2 := by
    have hexp :
        (∑ m : Fin (K + 1), (e m - μ) ^ 2) =
          (∑ m : Fin (K + 1), (e m) ^ 2) - 2 * μ * (∑ m : Fin (K + 1), e m) +
            ∑ _m : Fin (K + 1), μ ^ 2 := by
      have h1 : ∀ m : Fin (K + 1), (e m - μ) ^ 2 = (e m) ^ 2 - 2 * μ * e m + μ ^ 2 :=
        fun m ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hsum_e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  have hle : ((K : ℝ) + 1) * μ ^ 2 ≤ ∑ m : Fin (K + 1), (e m) ^ 2 := by linarith
  calc
    μ ^ 2 = (1 / ((K : ℝ) + 1)) * (((K : ℝ) + 1) * μ ^ 2) := by field_simp [hK1_pos.ne']
    _ ≤ (1 / ((K : ℝ) + 1)) * ∑ m : Fin (K + 1), (e m) ^ 2 :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (1 / ((K : ℝ) + 1)) *
        ((∑ j : Fin K, (rTarget j - rInst j) ^ 2) + (rTargetMc - cMcInst) ^ 2) := by
      rw [hsum_sq_e]

end BenchmarksAndMetrics

/-! ### Concrete Non-Degenerate Multi-User $2 \times 2$ UPA LEO Satellite System Witnesses -/

section IntendedDomainWitness

private lemma leoAvgChannelPower_ka_band_gt :
    (3 / 25 : ℝ) < leoAvgChannelPower 4 300 20e9 600e3 3e8 1.38e-23 150 10e6 := by
  rw [leoAvgChannelPower_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hfspl_nonneg : 0 ≤ 4 * Real.pi * 20e9 * 600e3 / 3e8 := by positivity
  have hfspl_lt : 4 * Real.pi * 20e9 * 600e3 / 3e8 < 4 * 4 * 20e9 * 600e3 / 3e8 := by linarith
  have hsq_lt : (4 * Real.pi * 20e9 * 600e3 / 3e8) ^ 2 < (4 * 4 * 20e9 * 600e3 / 3e8 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hfspl_lt hfspl_nonneg (by norm_num)
  have hden_pos : 0 < (4 * Real.pi * 20e9 * 600e3 / 3e8) ^ 2 * 1.38e-23 * 150 * 10e6 := by
    positivity
  have hden_lt : (4 * Real.pi * 20e9 * 600e3 / 3e8) ^ 2 * 1.38e-23 * 150 * 10e6 < 10000 := by
    have hassoc :
        (4 * Real.pi * 20e9 * 600e3 / 3e8) ^ 2 * 1.38e-23 * 150 * 10e6 =
          (4 * Real.pi * 20e9 * 600e3 / 3e8) ^ 2 * (1.38e-23 * 150 * 10e6) := by ring
    have hmul :
        (4 * Real.pi * 20e9 * 600e3 / 3e8) ^ 2 * (1.38e-23 * 150 * 10e6) <
          (4 * 4 * 20e9 * 600e3 / 3e8 : ℝ) ^ 2 * (1.38e-23 * 150 * 10e6) :=
      mul_lt_mul_of_pos_right hsq_lt (by norm_num)
    have hnum :
        (4 * 4 * 20e9 * 600e3 / 3e8 : ℝ) ^ 2 * (1.38e-23 * 150 * 10e6) < 10000 := by norm_num
    linarith
  rw [lt_div_iff₀ hden_pos]
  linarith

private def leoFinEquiv : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

private noncomputable def leoWitnessTheta : Fin 2 → ℝ := ![0, Real.pi / 4]

private noncomputable def leoWitnessPhi : Fin 2 → ℝ := ![Real.pi / 6, Real.pi / 3]

private noncomputable def leoWitnessArray : Fin 2 → Fin 4 → ℂ :=
  fun k i ↦ leoArrayResponse 2 2 (leoWitnessTheta k) (leoWitnessPhi k) (leoFinEquiv.symm i)

private noncomputable def leoWitnessGamma : Fin 2 → ℝ :=
  fun _ ↦ leoAvgChannelPower 4 300 20e9 600e3 3e8 1.38e-23 150 10e6

private def leoWitnessPortionVec : Fin 3 → ℝ := ![1, 1, 1]

private lemma leoWitnessArray_eq (k : Fin 2) (p : Fin 2 × Fin 2) :
    leoWitnessArray k (finProdFinEquiv p) =
      leoArrayResponse 2 2 (leoWitnessTheta k) (leoWitnessPhi k) p := by
  dsimp [leoWitnessArray, leoFinEquiv]
  rw [Equiv.symm_apply_apply]

private lemma leoWitnessArray_norm_sq (k : Fin 2) :
    (∑ i : Fin 4, ‖leoWitnessArray k i‖ ^ 2) = 4 := by
  have hbij := (Equiv.sum_comp leoFinEquiv (fun i : Fin 4 ↦ ‖leoWitnessArray k i‖ ^ 2)).symm
  rw [hbij]
  simp only [leoFinEquiv, leoWitnessArray_eq k, norm_leoArrayResponse]
  norm_num

private lemma leoWitnessPortionVec_ne_zero : leoWitnessPortionVec ≠ 0 := by
  intro hv0
  have h0 : leoWitnessPortionVec 0 = 0 := congr_fun hv0 0
  norm_num [leoWitnessPortionVec] at h0

private lemma noumPortionRatio_leoWitnessPortionVec (m : Fin 3) :
    noumPortionRatio leoWitnessPortionVec m = 1 / 3 := by
  have hv_sum : (∑ j : Fin 3, (leoWitnessPortionVec j) ^ 2) = 3 := by
    rw [Fin.sum_univ_three]
    norm_num [leoWitnessPortionVec]
  rw [noumPortionRatio_def, hv_sum]
  fin_cases m <;> norm_num [leoWitnessPortionVec]

private lemma sum_norm_sq_ite_eq (i0 : Fin 4) (z : ℂ) :
    (∑ i : Fin 4, ‖(if i = i0 then z else 0 : ℂ)‖ ^ 2) = ‖z‖ ^ 2 := by
  rw [Finset.sum_eq_single i0]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hi0
    exact (hi0 (Finset.mem_univ i0)).elim

private lemma star_dotProduct_ite_eq (x : Fin 4 → ℂ) (i0 : Fin 4) (z : ℂ) :
    star x ⬝ᵥ (fun i ↦ if i = i0 then z else 0) = star (x i0) * z := by
  rw [dotProduct, Finset.sum_eq_single i0]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hi0
    exact (hi0 (Finset.mem_univ i0)).elim

/-- Concrete non-vacuous strict improvement witness on a physical two-user ($K = 2$), $2 \times 2$
UPA ($N_{\sf t} = 4$) Ka-band LEO satellite system: when unicast traffic demand exceeds private
rate while multicast demand does not exceed the available smooth common rate, joint RSMA portion
allocation (`v` with strictly positive unicast and multicast entries) achieves a strictly smaller
Problem $\mathscr{P}_5$ rate-matching disparity than `LDM-RM-NOUM` (`noumLdmPortionVec 2`). -/
theorem exists_noumP5Objective_strictly_lt_ldm :
    ∃ (θ φ : Fin 2 → ℝ)
      (a : Fin 2 → Fin 4 → ℂ)
      (γ : Fin 2 → ℝ)
      (σnSq P α : ℝ)
      (rTarget : Fin 2 → ℝ)
      (rTargetMc ηMc : ℝ)
      (fc : Fin 4 → ℂ)
      (f : Fin 2 → Fin 4 → ℂ)
      (v : Fin 3 → ℝ),
      (∀ k : Fin 2, ∀ p : Fin 2 × Fin 2,
        a k (finProdFinEquiv p) = leoArrayResponse 2 2 (θ k) (φ k) p) ∧
      (∀ k : Fin 2, γ k = leoAvgChannelPower 4 300 20e9 600e3 3e8 1.38e-23 150 10e6) ∧
      0 < σnSq ∧ 0 < P ∧ 0 < α ∧
      (∀ k : Fin 2, 0 < rTarget k) ∧ rTarget 0 ≠ rTarget 1 ∧ 0 < rTargetMc ∧
      ηMc = noumDefaultEtaMc rTarget rTargetMc ∧ 0 < ηMc ∧
      (∑ p : Fin 3 × Fin 4, ‖noumStackPrecoder fc f p‖ ^ 2) = 1 ∧
      noumRayleighPrivateRate a γ σnSq P (noumStackPrecoder fc f) 0 < rTarget 0 ∧
      rTargetMc ≤ noumLogSumExp α (noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f)) ∧
      v ≠ 0 ∧
      (∀ j : Fin 2, 0 < noumCommonPortionUnicast a γ σnSq P α (noumStackPrecoder fc f) v j) ∧
      0 < noumCommonPortionMulticast a γ σnSq P α (noumStackPrecoder fc f) v ∧
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v <
        noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f)
          (noumLdmPortionVec 2) := by
  let a := leoWitnessArray
  let γ := leoWitnessGamma
  let σnSq : ℝ := 1
  let P : ℝ := 50
  let α : ℝ := 1 / 100
  let rTarget : Fin 2 → ℝ := ![1, 2]
  let rTargetMc : ℝ := 1
  let ηMc : ℝ := noumDefaultEtaMc rTarget rTargetMc
  let i0 : Fin 4 := leoFinEquiv (0, 0)
  let fc : Fin 4 → ℂ := fun i ↦ if i = i0 then 1 else 0
  let f : Fin 2 → Fin 4 → ℂ := 0
  let v := leoWitnessPortionVec
  have hγ_gt : ∀ k : Fin 2, (3 / 25 : ℝ) < γ k := fun _ ↦ leoAvgChannelPower_ka_band_gt
  have hγ_pos : ∀ k : Fin 2, 0 < γ k := fun k ↦ (by norm_num : (0 : ℝ) < 3 / 25).trans (hγ_gt k)
  have hσ : 0 < σnSq := by norm_num [σnSq]
  have hP : 0 < P := by norm_num [P]
  have hα : 0 < α := by norm_num [α]
  have hrTarget_pos : ∀ k : Fin 2, 0 < rTarget k := by
    intro k
    fin_cases k <;> norm_num [rTarget]
  have hrTarget_ne : rTarget 0 ≠ rTarget 1 := by norm_num [rTarget]
  have hrTargetMc_pos : 0 < rTargetMc := by norm_num [rTargetMc]
  have hηMc_eq : ηMc = 3 / 2 := by
    dsimp [ηMc, rTarget, rTargetMc]
    rw [noumDefaultEtaMc_def, Fin.sum_univ_two]
    norm_num
  have hηMc_pos : 0 < ηMc := by linarith
  have hfc_norm : (∑ i : Fin 4, ‖fc i‖ ^ 2) = 1 := by
    simpa [fc] using sum_norm_sq_ite_eq i0 1
  have hstack_norm : (∑ p : Fin 3 × Fin 4, ‖noumStackPrecoder fc f p‖ ^ 2) = 1 := by
    rw [sum_norm_sq_noumStackPrecoder, hfc_norm]
    simp [f]
  have hpriv_zero : ∀ j : Fin 2,
      noumRayleighPrivateRate a γ σnSq P (noumStackPrecoder fc f) j = 0 := by
    intro j
    rw [noumRayleighPrivateRate_eq_noumPrivateRateBar a γ σnSq P fc f j (hγ_pos j).le hσ hP
      hstack_norm]
    simp [f]
  have hUc0 : noumRayleighPrivateRate a γ σnSq P (noumStackPrecoder fc f) 0 < rTarget 0 := by
    rw [hpriv_zero 0]
    exact hrTarget_pos 0
  have hRay_gt_one : ∀ k : Fin 2,
      1 < noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f) k := by
    intro k
    rw [noumRayleighCommonRate_eq_noumCommonRateBar a γ σnSq P fc f k (hγ_pos k).le hσ hP
      hstack_norm, noumCommonRateBar_def]
    have hdot : star (a k) ⬝ᵥ fc = star (a k i0) := by
      simpa [fc] using star_dotProduct_ite_eq (a k) i0 1
    have hnorm_dot : ‖star (a k) ⬝ᵥ fc‖ = 1 := by
      rw [hdot, norm_star]
      dsimp [a, i0, leoFinEquiv]
      rw [leoWitnessArray_eq k (0, 0), norm_leoArrayResponse]
    have hf_sum : (∑ j : Fin 2, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) = 0 := by simp [f]
    rw [hnorm_dot, one_pow, mul_one, hf_sum, zero_add]
    have harg_gt_two : 2 < 1 + γ k / (σnSq / P) := by
      have hγk := hγ_gt k
      dsimp [σnSq, P]
      linarith
    conv_lhs => rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) harg_gt_two
  have hMc_le :
      rTargetMc ≤
        noumLogSumExp α (noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f)) := by
    obtain ⟨k₀, hk₀⟩ :=
      exists_eq_ciInf_of_finite (f := noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f))
    have hInf_gt :
        1 < (⨅ k : Fin 2, noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f) k) := by
      rw [← hk₀]
      exact hRay_gt_one k₀
    have hLSE_ge :=
      noumLogSumExp_ge_infi hα (noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f))
    dsimp [rTargetMc]
    linarith
  have hLSE_pos :
      0 < noumLogSumExp α (noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f)) :=
    hrTargetMc_pos.trans_le hMc_le
  have hcUni_pos :
      ∀ j : Fin 2, 0 < noumCommonPortionUnicast a γ σnSq P α (noumStackPrecoder fc f) v j := by
    intro j
    rw [noumCommonPortionUnicast_def, noumPortionRatio_leoWitnessPortionVec]
    positivity
  have hcMc_pos :
      0 < noumCommonPortionMulticast a γ σnSq P α (noumStackPrecoder fc f) v := by
    rw [noumCommonPortionMulticast_def, noumPortionRatio_leoWitnessPortionVec]
    positivity
  have hobj_lt :
      noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v <
        noumP5Objective a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f)
          (noumLdmPortionVec 2) := by
    set L := noumLogSumExp α (noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f))
    rw [noumP5Objective_def, noumP5Objective_noumLdmPortionVec, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [hpriv_zero, zero_add, noumCommonPortionUnicast_def,
      noumCommonPortionMulticast_def, hηMc_eq]
    dsimp [v, rTarget, rTargetMc]
    simp only [noumPortionRatio_leoWitnessPortionVec]
    change ((1 - 1 / 3 * L) ^ 2 + (2 - 1 / 3 * L) ^ 2) + 3 / 2 * (1 - 1 / 3 * L) ^ 2 <
      ((1 - 0) ^ 2 + (2 - 0) ^ 2) + 3 / 2 * (1 - L) ^ 2
    have hpos : 0 < (10 / 9 : ℝ) * L ^ 2 := by positivity
    linarith [show (((1 : ℝ) - 0) ^ 2 + (2 - 0) ^ 2 + 3 / 2 * (1 - L) ^ 2) -
      (((1 - 1 / 3 * L) ^ 2 + (2 - 1 / 3 * L) ^ 2) + 3 / 2 * (1 - 1 / 3 * L) ^ 2) =
      (10 / 9 : ℝ) * L ^ 2 by ring]
  exact ⟨leoWitnessTheta, leoWitnessPhi, a, γ, σnSq, P, α, rTarget, rTargetMc, ηMc, fc, f, v,
    leoWitnessArray_eq, fun _ ↦ rfl, hσ, hP, hα, hrTarget_pos, hrTarget_ne, hrTargetMc_pos,
    rfl, hηMc_pos, hstack_norm, hUc0, hMc_le, leoWitnessPortionVec_ne_zero, hcUni_pos, hcMc_pos,
    hobj_lt⟩

/-- Concrete non-degenerate multi-user ($K = 2$), $2 \times 2$ uniform planar array
($N_{\sf t}^x = 2$, $N_{\sf t}^y = 2$, $N_{\sf t} = 4$) Ka-band LEO satellite NOUM system
configuration simultaneously inhabiting:
1. Physical UPA array response vectors $\mathbf{a}_k \in \mathbb{C}^4$ constructed from
   `leoArrayResponse 2 2` with squared Euclidean norm $\sum_{i=1}^4 \|\mathbf{a}_k(i)\|^2 = 4$,
2. Strictly positive free-space path-loss link-budget channel powers $\gamma_k =
   \mathrm{leoAvgChannelPower}(\dots) > 0$,
3. Strictly positive noise variance $\sigma_n^2 > 0$, transmit power budget $P > 0$, and LogSumExp
   smoothing parameter $\alpha > 0$,
4. Strictly positive non-uniform unicast traffic demands $R_{{\sf target}, 0} \neq
   R_{{\sf target}, 1}$, multicast demand $R_{\sf target, mc} > 0$, and default regularization
   parameter $\eta_{\sf mc} = \mathrm{noumDefaultEtaMc}(\mathbf{r}_{\sf target},
   R_{\sf target, mc}) > 0$,
5. Unit-norm stacked precoder $\bar{\mathbf{f}} = \mathrm{noumStackPrecoder}(\mathbf{f}_{\sf c},
   \mathbf{f})$ ($\|\bar{\mathbf{f}}\|^2 = 1$) with strictly positive per-user private rates
   $\bar{R}_{{\sf p}, k}(\bar{\mathbf{f}}) > 0$, strictly positive per-user common rates
   $\bar{R}_{{\sf c}, k}(\bar{\mathbf{f}}) > 0$, and strictly positive smooth minimum common rate
   $\mathrm{LSE}_\alpha(\bar{R}_{\sf c}(\bar{\mathbf{f}})) > 0$,
6. Uniform RSMA portion vector $\mathbf{v} = [1, 1, 1]^{\sf T} \neq 0$ yielding strictly positive
   unicast common-rate portions $C_j(\bar{\mathbf{f}}, \mathbf{v}) > 0$ for all $j$ and strictly
   positive multicast common-rate portion $C_{\sf mc}(\bar{\mathbf{f}}, \mathbf{v}) > 0$,
7. Joint feasibility for Problems $\mathscr{P}_1, \mathscr{P}_2, \mathscr{P}_3$, and
   $\mathscr{P}_4$, and
8. Simultaneous positive-definiteness of all four KKT matrices
   $\mathbf{A}(\bar{\mathbf{f}}, \mathbf{v})$, $\mathbf{B}(\bar{\mathbf{f}}, \mathbf{v})$,
   $\mathbf{D}(\bar{\mathbf{f}}, \mathbf{v})$, and $\mathbf{E}(\bar{\mathbf{f}}, \mathbf{v})$. -/
theorem exists_nondegenerate_leo_noum_system :
    ∃ (θ φ : Fin 2 → ℝ)
      (a : Fin 2 → Fin 4 → ℂ)
      (γ : Fin 2 → ℝ)
      (σnSq P α : ℝ)
      (rTarget : Fin 2 → ℝ)
      (rTargetMc ηMc : ℝ)
      (fc : Fin 4 → ℂ)
      (f : Fin 2 → Fin 4 → ℂ)
      (v : Fin 3 → ℝ),
      (∀ k : Fin 2, ∀ p : Fin 2 × Fin 2,
        a k (finProdFinEquiv p) = leoArrayResponse 2 2 (θ k) (φ k) p) ∧
      (∀ k : Fin 2, (∑ i : Fin 4, ‖a k i‖ ^ 2) = 4) ∧
      (∀ k : Fin 2, γ k = leoAvgChannelPower 4 300 20e9 600e3 3e8 1.38e-23 150 10e6) ∧
      (∀ k : Fin 2, 0 < γ k) ∧
      0 < σnSq ∧ 0 < P ∧ 0 < α ∧
      (∀ k : Fin 2, 0 < rTarget k) ∧ rTarget 0 ≠ rTarget 1 ∧ 0 < rTargetMc ∧
      ηMc = noumDefaultEtaMc rTarget rTargetMc ∧ 0 < ηMc ∧
      (∑ p : Fin 3 × Fin 4, ‖noumStackPrecoder fc f p‖ ^ 2) = 1 ∧
      v = ![1, 1, 1] ∧ v ≠ 0 ∧
      (∀ k : Fin 2, 0 < noumRayleighPrivateRate a γ σnSq P (noumStackPrecoder fc f) k) ∧
      (∀ k : Fin 2, 0 < noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f) k) ∧
      0 < noumLogSumExp α (noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f)) ∧
      (∀ j : Fin 2, 0 < noumCommonPortionUnicast a γ σnSq P α (noumStackPrecoder fc f) v j) ∧
      0 < noumCommonPortionMulticast a γ σnSq P α (noumStackPrecoder fc f) v ∧
      IsNoumP4Feasible a γ σnSq P α (noumStackPrecoder fc f)
        (noumCommonPortionUnicast a γ σnSq P α (noumStackPrecoder fc f) v)
        (noumCommonPortionMulticast a γ σnSq P α (noumStackPrecoder fc f) v) ∧
      (∃ (c : Fin 2 → ℝ) (cMc : ℝ),
        (∀ j : Fin 2, 0 < c j) ∧ 0 < cMc ∧
        IsNoumP1Feasible a γ σnSq P fc f c cMc ∧
        IsNoumP2Feasible a γ σnSq P (noumStackPrecoder fc f) c cMc ∧
        IsNoumP3Feasible a γ σnSq P (noumStackPrecoder fc f) c cMc) ∧
      (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v).PosDef ∧
      (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v).PosDef ∧
      (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v).PosDef ∧
      (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v).PosDef := by
  let a := leoWitnessArray
  let γ := leoWitnessGamma
  let σnSq : ℝ := 1
  let P : ℝ := 50
  let α : ℝ := 1 / 100
  let rTarget : Fin 2 → ℝ := ![1, 2]
  let rTargetMc : ℝ := 1
  let ηMc : ℝ := noumDefaultEtaMc rTarget rTargetMc
  let i0 : Fin 4 := leoFinEquiv (0, 0)
  let fc : Fin 4 → ℂ := fun i ↦ if i = i0 then (20 / 25 : ℂ) else 0
  let f : Fin 2 → Fin 4 → ℂ :=
    fun j i ↦ if i = i0 then (if j = 0 then (9 / 25 : ℂ) else (12 / 25 : ℂ)) else 0
  let v := leoWitnessPortionVec
  have hγ_pos : ∀ k : Fin 2, 0 < γ k :=
    fun _ ↦ (by norm_num : (0 : ℝ) < 3 / 25).trans leoAvgChannelPower_ka_band_gt
  have hσ : 0 < σnSq := by norm_num [σnSq]
  have hP : 0 < P := by norm_num [P]
  have hα : 0 < α := by norm_num [α]
  have hrTarget_pos : ∀ k : Fin 2, 0 < rTarget k := by
    intro k
    fin_cases k <;> norm_num [rTarget]
  have hrTarget_ne : rTarget 0 ≠ rTarget 1 := by norm_num [rTarget]
  have hrTargetMc_pos : 0 < rTargetMc := by norm_num [rTargetMc]
  have hηMc_pos : 0 < ηMc := noumDefaultEtaMc_pos hrTarget_pos hrTargetMc_pos
  have hfc_norm : (∑ i : Fin 4, ‖fc i‖ ^ 2) = 400 / 625 := by
    rw [show (∑ i : Fin 4, ‖fc i‖ ^ 2) = ‖(20 / 25 : ℂ)‖ ^ 2 from sum_norm_sq_ite_eq i0 _]
    norm_num
  have hf_norm : (∑ j : Fin 2, ∑ i : Fin 4, ‖f j i‖ ^ 2) = 225 / 625 := by
    rw [Fin.sum_univ_two,
      show (∑ i : Fin 4, ‖f 0 i‖ ^ 2) = ‖(9 / 25 : ℂ)‖ ^ 2 from sum_norm_sq_ite_eq i0 _,
      show (∑ i : Fin 4, ‖f 1 i‖ ^ 2) = ‖(12 / 25 : ℂ)‖ ^ 2 from sum_norm_sq_ite_eq i0 _]
    norm_num
  have hstack_norm : (∑ p : Fin 3 × Fin 4, ‖noumStackPrecoder fc f p‖ ^ 2) = 1 := by
    rw [sum_norm_sq_noumStackPrecoder, hfc_norm, hf_norm]
    norm_num
  have ha_i0_norm : ∀ k : Fin 2, ‖a k i0‖ = 1 := by
    intro k
    dsimp [a, i0, leoFinEquiv]
    rw [leoWitnessArray_eq k (0, 0), norm_leoArrayResponse]
  have hpriv_pos : ∀ k : Fin 2,
      0 < noumRayleighPrivateRate a γ σnSq P (noumStackPrecoder fc f) k := by
    intro k
    rw [noumRayleighPrivateRate_eq_noumPrivateRateBar a γ σnSq P fc f k
      (hγ_pos k).le hσ hP hstack_norm, noumPrivateRateBar_def]
    have hdot_k : star (a k) ⬝ᵥ f k = star (a k i0) * f k i0 :=
      star_dotProduct_ite_eq (a k) i0 _
    have hfk_pos : 0 < ‖f k i0‖ := by
      fin_cases k <;> simp [f]
    have hnum_pos : 0 < γ k * ‖star (a k) ⬝ᵥ f k‖ ^ 2 := by
      rw [hdot_k, norm_mul, norm_star, ha_i0_norm k, one_mul]
      exact mul_pos (hγ_pos k) (sq_pos_of_pos hfk_pos)
    have hden_pos : 0 < (∑ j ∈ Finset.univ.erase k, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P :=
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ_pos k).le (sq_nonneg _))
        (div_pos hσ hP)
    refine Real.logb_pos (by norm_num) ?_
    linarith [div_pos hnum_pos hden_pos]
  have hBar_pos : ∀ k : Fin 2, 0 < noumCommonRateBar a γ σnSq P fc f k := by
    intro k
    rw [noumCommonRateBar_def]
    have hdot_c : star (a k) ⬝ᵥ fc = star (a k i0) * (20 / 25 : ℂ) :=
      star_dotProduct_ite_eq (a k) i0 _
    have hfc_pos : 0 < ‖(20 / 25 : ℂ)‖ := by norm_num
    have hnum_pos : 0 < γ k * ‖star (a k) ⬝ᵥ fc‖ ^ 2 := by
      rw [hdot_c, norm_mul, norm_star, ha_i0_norm k, one_mul]
      exact mul_pos (hγ_pos k) (sq_pos_of_pos hfc_pos)
    have hden_pos : 0 < (∑ j : Fin 2, γ k * ‖star (a k) ⬝ᵥ f j‖ ^ 2) + σnSq / P :=
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hγ_pos k).le (sq_nonneg _))
        (div_pos hσ hP)
    refine Real.logb_pos (by norm_num) ?_
    linarith [div_pos hnum_pos hden_pos]
  have hRay_pos : ∀ k : Fin 2,
      0 < noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f) k := by
    intro k
    rw [noumRayleighCommonRate_eq_noumCommonRateBar a γ σnSq P fc f k
      (hγ_pos k).le hσ hP hstack_norm]
    exact hBar_pos k
  have hInf_pos :
      0 < (⨅ k : Fin 2, noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f) k) := by
    obtain ⟨k₀, hk₀⟩ :=
      exists_eq_ciInf_of_finite (f := noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f))
    rw [← hk₀]
    exact hRay_pos k₀
  have hLSE_pos :
      0 < noumLogSumExp α (noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f)) :=
    hInf_pos.trans_le
      (noumLogSumExp_ge_infi hα (noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f)))
  have hcUni_pos :
      ∀ j : Fin 2, 0 < noumCommonPortionUnicast a γ σnSq P α (noumStackPrecoder fc f) v j := by
    intro j
    rw [noumCommonPortionUnicast_def, noumPortionRatio_leoWitnessPortionVec]
    positivity
  have hcMc_pos :
      0 < noumCommonPortionMulticast a γ σnSq P α (noumStackPrecoder fc f) v := by
    rw [noumCommonPortionMulticast_def, noumPortionRatio_leoWitnessPortionVec]
    positivity
  have hfBar_ne : noumStackPrecoder fc f ≠ 0 := by
    intro h0
    rw [h0] at hstack_norm
    simp at hstack_norm
  have hP4 : IsNoumP4Feasible a γ σnSq P α (noumStackPrecoder fc f)
      (noumCommonPortionUnicast a γ σnSq P α (noumStackPrecoder fc f) v)
      (noumCommonPortionMulticast a γ σnSq P α (noumStackPrecoder fc f) v) :=
    isNoumP4Feasible_noumCommonPortion a γ σnSq P hα (fun k ↦ (hγ_pos k).le) hσ hP
      hfBar_ne leoWitnessPortionVec_ne_zero
  have hP123 : ∃ (c : Fin 2 → ℝ) (cMc : ℝ),
      (∀ j : Fin 2, 0 < c j) ∧ 0 < cMc ∧
      IsNoumP1Feasible a γ σnSq P fc f c cMc ∧
      IsNoumP2Feasible a γ σnSq P (noumStackPrecoder fc f) c cMc ∧
      IsNoumP3Feasible a γ σnSq P (noumStackPrecoder fc f) c cMc := by
    let mBar : ℝ := ⨅ k : Fin 2, noumCommonRateBar a γ σnSq P fc f k
    have hmBar_eq :
        mBar = ⨅ k : Fin 2, noumRayleighCommonRate a γ σnSq P (noumStackPrecoder fc f) k := by
      refine iInf_congr fun k ↦ ?_
      exact (noumRayleighCommonRate_eq_noumCommonRateBar a γ σnSq P fc f k
        (hγ_pos k).le hσ hP hstack_norm).symm
    have hmBar_pos : 0 < mBar := by
      rw [hmBar_eq]
      exact hInf_pos
    let c : Fin 2 → ℝ := fun _ ↦ mBar / 3
    let cMc : ℝ := mBar / 3
    have hc_pos : ∀ j : Fin 2, 0 < c j := fun _ ↦ div_pos hmBar_pos (by norm_num)
    have hcMc_p1_pos : 0 < cMc := div_pos hmBar_pos (by norm_num)
    have hpow : (∑ i : Fin 4, ‖fc i‖ ^ 2) + (∑ j : Fin 2, ∑ i : Fin 4, ‖f j i‖ ^ 2) ≤ 1 := by
      rw [hfc_norm, hf_norm]
      norm_num
    have hP1 : IsNoumP1Feasible a γ σnSq P fc f c cMc := by
      rw [isNoumP1Feasible_iff]
      refine ⟨?_, fun j ↦ (hc_pos j).le, hcMc_p1_pos.le, hpow⟩
      rw [Fin.sum_univ_two]
      dsimp [c, cMc, mBar]
      ring
    have hP2 : IsNoumP2Feasible a γ σnSq P (noumStackPrecoder fc f) c cMc :=
      (isNoumP2Feasible_noumStackPrecoder_iff a γ σnSq P fc f c cMc
        (fun k ↦ (hγ_pos k).le) hσ hP hstack_norm).mpr hP1
    exact ⟨c, cMc, hc_pos, hcMc_p1_pos, hP1, hP2, hP2.isNoumP3Feasible⟩
  have hPosDefA :
      (noumMatrixAKkt a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v).PosDef :=
    posDef_noumMatrixAKkt a γ σnSq P hα (fun k ↦ (hγ_pos k).le) hσ hP
      hrTarget_pos hrTargetMc_pos.le hηMc_pos.le hfBar_ne v
  have hPosDefB :
      (noumMatrixBKkt a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v).PosDef :=
    posDef_noumMatrixBKkt a γ σnSq P hα (fun k ↦ (hγ_pos k).le) hσ hP
      hrTarget_pos hrTargetMc_pos.le hηMc_pos.le hfBar_ne v
  have hPosDefD :
      (noumMatrixDKkt a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v).PosDef :=
    posDef_noumMatrixDKkt a γ σnSq P hα (fun k ↦ (hγ_pos k).le) hσ hP
      hrTarget_pos hrTargetMc_pos hηMc_pos (noumStackPrecoder fc f) leoWitnessPortionVec_ne_zero
  have hPosDefE :
      (noumMatrixEKkt a γ σnSq P α rTarget rTargetMc ηMc (noumStackPrecoder fc f) v).PosDef :=
    posDef_noumMatrixEKkt a γ σnSq P hα (fun k ↦ (hγ_pos k).le) hσ hP
      hrTarget_pos hrTargetMc_pos hηMc_pos (noumStackPrecoder fc f) leoWitnessPortionVec_ne_zero
  exact ⟨leoWitnessTheta, leoWitnessPhi, a, γ, σnSq, P, α, rTarget, rTargetMc, ηMc, fc, f, v,
    leoWitnessArray_eq, leoWitnessArray_norm_sq, fun _ ↦ rfl, hγ_pos, hσ, hP, hα, hrTarget_pos,
    hrTarget_ne, hrTargetMc_pos, rfl, hηMc_pos, hstack_norm, rfl, leoWitnessPortionVec_ne_zero,
    hpriv_pos, hRay_pos, hLSE_pos, hcUni_pos, hcMc_pos, hP4, hP123, hPosDefA, hPosDefB, hPosDefD,
    hPosDefE⟩

end IntendedDomainWitness

end Papers.arxiv_2408_02872
