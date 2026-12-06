module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Aghajan, Miguel Jimenez-Aparicio,
   Michael E. Ropp, Jorge I. Poveda, "Distributed Priority-Based Load Shedding over Time-Varying
   Communication Networks", arXiv:2412.18033, https://arxiv.org/abs/2412.18033. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18033.ContinuousShedding
public import Papers.arxiv_2412_18033.Defs
public import Papers.arxiv_2412_18033.DistributedRootFinding

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distributed Priority-Based Load-Shedding Algorithm and Main Theorem (`arxiv-2412.18033`)

Lean 4 formalization (under standard Lean axioms) of Section III-B (`A Distributed Load-Shedding
Algorithm`, Algorithm 1, Assumption 3, Equation (10), and Theorem 1), Section IV-B (`Proof of
Theorem 1`), the Section III-C distributed root-finding corollary, and the Section V-B four-region
line-network benchmark of Adel Aghajan, Miguel Jimenez-Aparicio, Michael E. Ropp, and Jorge I.
Poveda, *Distributed Priority-Based Load Shedding over Time-Varying Communication Networks*
(`arXiv:2412.18033`).

## Main declarations

- **Distributed Load-Shedding Algorithm (Section III-B, Algorithm 1 & Equation (10))**:
  - `Papers.arxiv_2412_18033.loadSheddingStep`,
    `Papers.arxiv_2412_18033.loadSheddingSeq`: distributed surrogate-CCF consensus-plus-innovation
    iteration `x(t + 1) = W(t) x(t) - η(t) (g(t) - p(t))` with `g_j(t) = \hat{f}_j(x_j(t))`.
  - `Papers.arxiv_2412_18033.regionalThresholdSeq`: regional minimum-criticality candidate
    `\zeta_j(t) = \min_{\ell \in \L_j : C(\ell) \ge x_j(t)} C(\ell)`.
  - `Papers.arxiv_2412_18033.IsPowerLossEstimate`: bounded local power-loss estimates with
    `O(η(t))` aggregate tracking error.
- **Main Convergence Theorem (Section III-B & Section IV-B, Theorem 1)**:
  - `Papers.arxiv_2412_18033.tendsto_and_finiteTime_loadShedding`: asymptotic convergence of
    `x_j(t)` to the unique surrogate root `zHat` and finite-time convergence of `\zeta_j(t)` to
    `\hat{\zeta}_j` (and of `\min_j \zeta_j(t)` to `zStar`) for any persistently `B`-connected
    mixing matrix sequence and Robbins–Monro step-size schedule.
  - `Papers.arxiv_2412_18033.exists_mixing_stepsize_finiteTime_convergence`,
    `Papers.arxiv_2412_18033.exists_mixing_finiteTime_convergence_of_stepsize`: existential
    formulation of Theorem 1 constructing graph-compatible `{W(t)}` via Metropolis–Hastings weights
    and `{η(t)}` via the harmonic schedule `1 / (t + 1)`, plus a fixed-`(p, η)` variant.
- **Continuous Variation & Four-Region Line-Graph Benchmark (Sections III-C & V-B)**:
  - `Papers.arxiv_2412_18033.tendsto_continuousLoadShedding_of_assumptions`: distributed
    convergence to a root `\tilde{z}` of the continuous CCF `\phi(\tilde{z}) = P` (line 630).
  - `Papers.arxiv_2412_18033.sec5LineGraph`,
    `Papers.arxiv_2412_18033.sec5Line_fourRegion_finiteTime_convergence`: concrete four-region
    line-graph (`MTL1–MTL2–QUE1–QUE2`) instantiation verifying non-vacuity and finite-time
    threshold recovery.

## Source correspondence

- Equation (6) & Assumption 3:
  `IsPowerLossEstimate`, `IsPowerLossEstimate.tendsto_sum`
- Algorithm 1, Line 7, & Equation (10): `loadSheddingStep`, `loadSheddingSeq`,
  `regionalThresholdSeq`
- Theorem 1 (Section III-B & Section IV-B): `tendsto_and_finiteTime_loadShedding`,
  `exists_mixing_stepsize_finiteTime_convergence`,
  `exists_mixing_finiteTime_convergence_of_stepsize`
- Section III-C distributed root-finding (line 630): `tendsto_continuousLoadShedding_of_assumptions`
- Section V-B communication graph: `sec5LineGraph`,
  `sec5Line_fourRegion_finiteTime_convergence`

## Formalization Notes

Formalization notes on `arXiv:2412.18033`:
- Section III-B Algorithm 1 Line 6 (line 463): displays
  `+\eta(t)[\hat{f}_j(x_j(t)) - p_j(t)]` instead of `-\eta(t)[\hat{f}_j(x_j(t)) - p_j(t)]`;
  `loadSheddingStep` and `loadSheddingSeq` use the minus sign matching Equation (10) (line 485)
  and Equation (15) (line 687).
-/

namespace Papers.arxiv_2412_18033

open Filter Finset Matrix Topology

public section

/-! ### 1. Distributed Load-Shedding Algorithm and Power-Loss Tracking (Section III-B) -/

/-- One step of the distributed priority-based load-shedding iteration (Algorithm 1 &
Equation (10)):
`x(t + 1) = W(t) x(t) - η(t) (g(t) - p(t))` where `g_j(t) = \hat{f}_j(x_j(t))`. -/
@[expose] noncomputable def loadSheddingStep {L Reg : Type*} [Fintype L] [Fintype Reg]
    (W : Matrix Reg Reg ℝ) (regOf : L → Reg) (d C : L → ℝ) (c : ℝ)
    (p : Reg → ℝ) (η : ℝ) (x : Reg → ℝ) : Reg → ℝ :=
  distributedRootStep W (fun j z ↦ regionalSurrogateCCF regOf d C c j z - p j) η x

theorem loadSheddingStep_def {L Reg : Type*} [Fintype L] [Fintype Reg]
    (W : Matrix Reg Reg ℝ) (regOf : L → Reg) (d C : L → ℝ) (c : ℝ)
    (p : Reg → ℝ) (η : ℝ) (x : Reg → ℝ) :
    loadSheddingStep W regOf d C c p η x =
      W *ᵥ x - η • fun j ↦ regionalSurrogateCCF regOf d C c j (x j) - p j :=
  rfl

/-- Trajectory `x(t)` generated by Algorithm 1 / Equation (10) starting from initial threshold
estimates `x₀`. -/
@[expose] noncomputable def loadSheddingSeq {L Reg : Type*} [Fintype L] [Fintype Reg]
    (W : ℕ → Matrix Reg Reg ℝ) (regOf : L → Reg) (d C : L → ℝ) (c : ℝ)
    (p : ℕ → Reg → ℝ) (η : ℕ → ℝ) (x₀ : Reg → ℝ) : ℕ → Reg → ℝ :=
  distributedRootSeq W (fun j z t ↦ regionalSurrogateCCF regOf d C c j z - p t j) η x₀

@[simp]
theorem loadSheddingSeq_zero {L Reg : Type*} [Fintype L] [Fintype Reg]
    (W : ℕ → Matrix Reg Reg ℝ) (regOf : L → Reg) (d C : L → ℝ) (c : ℝ)
    (p : ℕ → Reg → ℝ) (η : ℕ → ℝ) (x₀ : Reg → ℝ) :
    loadSheddingSeq W regOf d C c p η x₀ 0 = x₀ :=
  rfl

@[simp]
theorem loadSheddingSeq_succ {L Reg : Type*} [Fintype L] [Fintype Reg]
    (W : ℕ → Matrix Reg Reg ℝ) (regOf : L → Reg) (d C : L → ℝ) (c : ℝ)
    (p : ℕ → Reg → ℝ) (η : ℕ → ℝ) (x₀ : Reg → ℝ) (t : ℕ) :
    loadSheddingSeq W regOf d C c p η x₀ (t + 1) =
      W t *ᵥ loadSheddingSeq W regOf d C c p η x₀ t -
        η t • fun j ↦
          regionalSurrogateCCF regOf d C c j (loadSheddingSeq W regOf d C c p η x₀ t j) - p t j :=
  rfl

/-- Regional minimum-criticality candidate `\zeta_j(t)` computed in Line 7 of Algorithm 1. -/
@[expose] noncomputable def regionalThresholdSeq {L Reg : Type*} [Fintype L]
    (regOf : L → Reg) (C : L → ℝ) (x : ℕ → Reg → ℝ) (t : ℕ) (j : Reg) : WithTop ℝ :=
  regionalMinCrit regOf C j (x t j)

theorem regionalThresholdSeq_def {L Reg : Type*} [Fintype L]
    (regOf : L → Reg) (C : L → ℝ) (x : ℕ → Reg → ℝ) (t : ℕ) (j : Reg) :
    regionalThresholdSeq regOf C x t j = regionalMinCrit regOf C j (x t j) :=
  rfl

/-- Local power-loss estimation condition (Assumption 3): each region's
estimate `p_j(t)` is uniformly bounded and the aggregate error `|\sum_j p_j(t) - P|` is bounded
by `θ η(t)`. -/
def IsPowerLossEstimate {Reg : Type*} [Fintype Reg]
    (p : ℕ → Reg → ℝ) (P : ℝ) (η : ℕ → ℝ) : Prop :=
  (∃ Mp > 0, ∀ (t : ℕ) (j : Reg), |p t j| ≤ Mp) ∧
    ∃ θ > 0, ∀ t : ℕ, |∑ j : Reg, p t j - P| ≤ θ * η t

theorem isPowerLossEstimate_def {Reg : Type*} [Fintype Reg]
    (p : ℕ → Reg → ℝ) (P : ℝ) (η : ℕ → ℝ) :
    IsPowerLossEstimate p P η ↔
      (∃ Mp > 0, ∀ (t : ℕ) (j : Reg), |p t j| ≤ Mp) ∧
        ∃ θ > 0, ∀ t : ℕ, |∑ j : Reg, p t j - P| ≤ θ * η t :=
  Iff.rfl

/-- Whenever `η(t) → 0`, Assumption 3 implies Equation (6): `\sum_{j=1}^n p_j(t) → P`. -/
theorem IsPowerLossEstimate.tendsto_sum {Reg : Type*} [Fintype Reg]
    {p : ℕ → Reg → ℝ} {P : ℝ} {η : ℕ → ℝ}
    (hp : IsPowerLossEstimate p P η) (hη0 : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun t ↦ ∑ j : Reg, p t j) atTop (𝓝 P) := by
  rcases hp with ⟨_, θ, hθ_pos, hθ⟩
  rw [Metric.tendsto_atTop] at hη0 ⊢
  intro ε hε
  rcases hη0 (ε / θ) (div_pos hε hθ_pos) with ⟨N, hN⟩
  refine ⟨N, fun t ht ↦ ?_⟩
  have h1 := hN t ht
  rw [Real.dist_eq, sub_zero] at h1
  rw [Real.dist_eq]
  have h2 := hθ t
  have h3 : θ * η t ≤ θ * |η t| := mul_le_mul_of_nonneg_left (le_abs_self _) hθ_pos.le
  have h4 : θ * |η t| < ε := by
    have := mul_lt_mul_of_pos_left h1 hθ_pos
    rwa [mul_div_cancel₀ _ hθ_pos.ne'] at this
  linarith

/-! ### 2. Verification of Generalized Root-Finding Hypotheses (Section IV-B) -/

private lemma isUniformlyBoundedLipschitzRoot_loadShedding {L Reg : Type*}
    [Fintype L] [Fintype Reg] [Nonempty Reg] (regOf : L → Reg) {d C : L → ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) {c P zHat : ℝ} (hc : 0 < c)
    (hroot : surrogateCCF d C c zHat = P) {p : ℕ → Reg → ℝ} {Mp : ℝ}
    (hMp_pos : 0 < Mp) (hp_bdd : ∀ (t : ℕ) (j : Reg), |p t j| ≤ Mp) :
    IsUniformlyBoundedLipschitzRoot
      (fun j z t ↦ regionalSurrogateCCF regOf d C c j z - p t j)
      (fun z ↦ (surrogateCCF d C c z - P) / (Fintype.card Reg : ℝ)) zHat := by
  have hsum_nonneg : 0 ≤ ∑ ℓ : L, d ℓ := Finset.sum_nonneg fun ℓ _ ↦ hd ℓ
  rw [isUniformlyBoundedLipschitzRoot_def]
  refine ⟨⟨(∑ ℓ : L, d ℓ) + Mp + 1, by positivity, fun j z t ↦ ?_⟩,
    ⟨(∑ ℓ : L, d ℓ) / c + 1, by positivity, fun j z z' t ↦ ?_⟩, fun z ↦ ?_⟩
  · have hreg_nonneg : 0 ≤ regionalSurrogateCCF regOf d C c j z :=
      regionalSurrogateCCF_nonneg regOf hd C hc j z
    have hreg_le : regionalSurrogateCCF regOf d C c j z ≤ ∑ ℓ : L, d ℓ :=
      (regionalSurrogateCCF_le_sum regOf hd C hc j z).trans
        (Finset.sum_le_univ_sum_of_nonneg hd)
    calc
      |regionalSurrogateCCF regOf d C c j z - p t j|
        ≤ |regionalSurrogateCCF regOf d C c j z| + |p t j| := abs_sub _ _
      _ ≤ (∑ ℓ : L, d ℓ) + Mp := by
          rw [abs_of_nonneg hreg_nonneg]
          exact add_le_add hreg_le (hp_bdd t j)
      _ ≤ (∑ ℓ : L, d ℓ) + Mp + 1 := by linarith
  · have hsub : (regionalSurrogateCCF regOf d C c j z - p t j) -
        (regionalSurrogateCCF regOf d C c j z' - p t j) =
        regionalSurrogateCCF regOf d C c j z - regionalSurrogateCCF regOf d C c j z' := by
      ring
    rw [hsub]
    have hlip := (lipschitzWith_regionalSurrogateCCF regOf hd C hc j).dist_le_mul z z'
    rw [Real.dist_eq, Real.dist_eq,
      Real.coe_toNNReal _ (div_nonneg (Finset.sum_nonneg fun ℓ _ ↦ hd ℓ) hc.le)] at hlip
    have hle_sum : (∑ ℓ ∈ regionLoads regOf j, d ℓ) / c ≤ (∑ ℓ : L, d ℓ) / c + 1 := by
      have h1 : (∑ ℓ ∈ regionLoads regOf j, d ℓ) / c ≤ (∑ ℓ : L, d ℓ) / c :=
        div_le_div_of_nonneg_right (Finset.sum_le_univ_sum_of_nonneg hd) hc.le
      linarith
    exact hlip.trans (mul_le_mul_of_nonneg_right hle_sum (abs_nonneg _))
  · have hcard : (0 : ℝ) < Fintype.card Reg := Nat.cast_pos.mpr Fintype.card_pos
    rw [← mul_div_assoc]
    exact div_nonneg (mul_surrogateCCF_sub_nonneg C hd hc hroot z) hcard.le

private lemma isAvgLimitApprox_loadShedding {L Reg : Type*}
    [Fintype L] [Fintype Reg] [Nonempty Reg] (regOf : L → Reg) (d C : L → ℝ) (c P : ℝ)
    {p : ℕ → Reg → ℝ} {η : ℕ → ℝ} (hp : IsPowerLossEstimate p P η) :
    IsAvgLimitApprox
      (fun j z t ↦ regionalSurrogateCCF regOf d C c j z - p t j)
      (fun z ↦ (surrogateCCF d C c z - P) / (Fintype.card Reg : ℝ)) η := by
  rcases hp with ⟨_, θ, hθ_pos, hθ⟩
  have hcard : (0 : ℝ) < Fintype.card Reg := Nat.cast_pos.mpr Fintype.card_pos
  rw [isAvgLimitApprox_def]
  refine ⟨θ / (Fintype.card Reg : ℝ), div_pos hθ_pos hcard, fun z t ↦ ?_⟩
  have hmean : vecMean (fun j ↦ regionalSurrogateCCF regOf d C c j z - p t j) =
      (surrogateCCF d C c z - ∑ j : Reg, p t j) / (Fintype.card Reg : ℝ) := by
    rw [vecMean_def, Finset.sum_sub_distrib, sum_regionalSurrogateCCF]
  rw [hmean, ← sub_div, abs_div, abs_of_pos hcard]
  have hnum : |(surrogateCCF d C c z - P) - (surrogateCCF d C c z - ∑ j : Reg, p t j)| =
      |∑ j : Reg, p t j - P| := by
    congr 1
    ring
  rw [hnum, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hθ t) hcard.le

/-! ### 3. Main Convergence Theorem (Section III-B & Section IV-B, Theorem 1) -/

/-- Direct convergence theorem for Algorithm 1: under `f(z^*) > P`,
for any valid mixing matrix sequence `W`, Robbins–Monro step size `η`, and power-loss estimator
`p`, every region's threshold estimate `x_j(t)` converges to the unique surrogate root `zHat`,
every regional criticality candidate `\zeta_j(t)` converges in finite time to `\hat{\zeta}_j`,
and `\min_j \zeta_j(t)` equals `z^*` for all sufficiently large `t`. -/
theorem tendsto_and_finiteTime_loadShedding {L Reg : Type*}
    [Fintype L] [Fintype Reg] [DecidableEq Reg] [Nonempty Reg]
    (regOf : L → Reg) {d C : L → ℝ} {c P zStar : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hc : IsCritGap C c) (hz : IsOptimalThreshold d C P zStar)
    (hgt : P < ccf d C zStar) {W : ℕ → Matrix Reg Reg ℝ} {γ : ℝ} {B : ℕ}
    (hmix : IsMixingMatrixSeq W γ B) {η : ℕ → ℝ} (hη : IsRobbinsMonroStepsize η)
    {p : ℕ → Reg → ℝ} (hp : IsPowerLossEstimate p P η) (x₀ : Reg → ℝ) :
    ∃ zHat : ℝ, surrogateCCF d C c zHat = P ∧
      (∀ j : Reg, Tendsto (fun t ↦ loadSheddingSeq W regOf d C c p η x₀ t j) atTop (𝓝 zHat)) ∧
      ∃ T : ℕ, ∀ t ≥ T,
        (∀ j : Reg,
          regionalThresholdSeq regOf C (loadSheddingSeq W regOf d C c p η x₀) t j =
            regionalMinCrit regOf C j zHat) ∧
        Finset.univ.inf
            (fun j : Reg ↦
              regionalThresholdSeq regOf C (loadSheddingSeq W regOf d C c p η x₀) t j) =
          (zStar : WithTop ℝ) := by
  obtain ⟨⟨zHat, hroot, huniq_root⟩, _⟩ := existsUnique_surrogateCCF_eq hd hc hz hgt
  rcases hp with ⟨⟨Mp, hMp_pos, hp_bdd⟩, θ, hθ_pos, hθ⟩
  have hfunc := isUniformlyBoundedLipschitzRoot_loadShedding regOf hd ((isCritGap_iff C c).mp hc).1
    hroot hMp_pos hp_bdd
  have happrox := isAvgLimitApprox_loadShedding regOf d C c P ⟨⟨Mp, hMp_pos, hp_bdd⟩, θ, hθ_pos, hθ⟩
  have hcard : (0 : ℝ) < Fintype.card Reg := Nat.cast_pos.mpr Fintype.card_pos
  have huniq : ∀ z : ℝ, (surrogateCCF d C c z - P) / (Fintype.card Reg : ℝ) = 0 → z = zHat := by
    intro z hdiv
    have hsub0 : surrogateCCF d C c z - P = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hcard.ne'
    exact huniq_root z (sub_eq_zero.mp hsub0)
  have htend : ∀ j : Reg,
      Tendsto (fun t ↦ loadSheddingSeq W regOf d C c p η x₀ t j) atTop (𝓝 zHat) :=
    fun j ↦ tendsto_distributedRootSeq_unique_root hmix hfunc huniq happrox hη x₀ j
  obtain ⟨ε, hε_pos, hgap⟩ := exists_pos_isolation_gap hd hc hz hgt hroot
  have hclose_each : ∀ j : Reg, ∃ N : ℕ, ∀ t ≥ N,
      |loadSheddingSeq W regOf d C c p η x₀ t j - zHat| < ε := by
    intro j
    rcases Metric.tendsto_atTop.mp (htend j) ε hε_pos with ⟨N, hN⟩
    exact ⟨N, fun t ht ↦ by simpa [Real.dist_eq] using hN t ht⟩
  choose N hN using hclose_each
  let T : ℕ := Finset.univ.sup N
  refine ⟨zHat, hroot, htend, T, fun t ht ↦ ?_⟩
  have hreg_eq : ∀ j : Reg,
      regionalThresholdSeq regOf C (loadSheddingSeq W regOf d C c p η x₀) t j =
        regionalMinCrit regOf C j zHat := by
    intro j
    have hlt_ε : |loadSheddingSeq W regOf d C c p η x₀ t j - zHat| < ε :=
      hN j t ((Finset.le_sup (Finset.mem_univ j)).trans ht)
    rw [regionalThresholdSeq_def]
    exact regionalMinCrit_eq_of_forall_iff regOf C j fun ℓ _ ↦
      le_crit_iff_of_abs_sub_lt C hgap hlt_ε ℓ
  refine ⟨hreg_eq, ?_⟩
  have hcongr : (Finset.univ.inf fun j : Reg ↦
      regionalThresholdSeq regOf C (loadSheddingSeq W regOf d C c p η x₀) t j) =
      Finset.univ.inf fun j : Reg ↦ regionalMinCrit regOf C j zHat :=
    Finset.inf_congr rfl fun j _ ↦ hreg_eq j
  rw [hcongr]
  exact inf_regionalMinCrit_eq_zStar regOf hd hc hz hgt hroot

/-- Main theorem of the paper (Theorem 1, Section III-B & Section IV-B):
assume `f(z^*) > P` and that the time-varying communication network `G` is persistently
`B`-connected. Then there exist a `G`-compatible sequence of mixing matrices `{W(t)}`
(satisfying `W(t)_{kj} = 0` whenever `k ≠ j` and `(G t).Adj k j` fails, constructed via
Metropolis–Hastings weights) and a Robbins–Monro step-size sequence `{η(t)}` (constructed via
`1 / (t + 1)`) such that, for any power-loss estimation mechanism `p` satisfying Assumption 3 on
positive Robbins–Monro schedules and every initial condition `x₀`, the regional threshold
candidates `\zeta_j(t)` in Line 7 of Algorithm 1 converge in finite time to `\hat{\zeta}_j`,
and their regional minimum recovers `z^*`. -/
theorem exists_mixing_stepsize_finiteTime_convergence {L Reg : Type*}
    [Fintype L] [Fintype Reg] [DecidableEq Reg] [Nonempty Reg]
    (regOf : L → Reg) {d C : L → ℝ} {c P zStar : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hc : IsCritGap C c) (hz : IsOptimalThreshold d C P zStar)
    (hgt : P < ccf d C zStar) {G : ℕ → SimpleGraph Reg}
    {B : ℕ} (hG : IsBConnected G B)
    (p : (ℕ → ℝ) → ℕ → Reg → ℝ)
    (hp : ∀ η : ℕ → ℝ, IsRobbinsMonroStepsize η → (∀ t, 0 < η t) →
      IsPowerLossEstimate (p η) P η) :
    ∃ (W : ℕ → Matrix Reg Reg ℝ) (η : ℕ → ℝ) (zHat : ℝ),
      (∃ γ : ℝ, IsMixingMatrixSeq W γ B) ∧
      (∀ t : ℕ, ∀ k j : Reg, k ≠ j → ¬ (G t).Adj k j → W t k j = 0) ∧
      IsRobbinsMonroStepsize η ∧
      surrogateCCF d C c zHat = P ∧
      ∀ x₀ : Reg → ℝ, ∃ T : ℕ, ∀ t ≥ T,
        (∀ j : Reg,
          regionalThresholdSeq regOf C (loadSheddingSeq W regOf d C c (p η) η x₀) t j =
            regionalMinCrit regOf C j zHat) ∧
        Finset.univ.inf
            (fun j : Reg ↦
              regionalThresholdSeq regOf C (loadSheddingSeq W regOf d C c (p η) η x₀) t j) =
          (zStar : WithTop ℝ) := by
  classical
  let W : ℕ → Matrix Reg Reg ℝ := fun t ↦ metropolisHastingsMatrix (G t)
  have hmix : IsMixingMatrixSeq W (1 / (2 * (Fintype.card Reg : ℝ) + 2)) B :=
    isMixingMatrixSeq_metropolisHastings G hG
  have hcompat : ∀ t : ℕ, ∀ k j : Reg, k ≠ j → ¬ (G t).Adj k j → W t k j = 0 := by
    intro t k j hne hnadj
    simp [W, metropolisHastingsMatrix_apply_of_ne (G t) hne, hnadj]
  have hη : IsRobbinsMonroStepsize harmonicStepsize := isRobbinsMonroStepsize_harmonicStepsize
  have hη_pos : ∀ t : ℕ, 0 < harmonicStepsize t := fun t ↦ by
    rw [harmonicStepsize_def]
    positivity
  obtain ⟨⟨zHat, hroot, huniq_root⟩, _⟩ := existsUnique_surrogateCCF_eq hd hc hz hgt
  refine ⟨W, harmonicStepsize, zHat, ⟨_, hmix⟩, hcompat, hη, hroot, fun x₀ ↦ ?_⟩
  rcases tendsto_and_finiteTime_loadShedding regOf hd hc hz hgt hmix hη
    (hp harmonicStepsize hη hη_pos) x₀ with ⟨zHat', hroot', _, T, hT⟩
  have hz_eq : zHat' = zHat := (huniq_root zHat' hroot').trans (huniq_root zHat hroot).symm
  subst hz_eq
  exact ⟨T, hT⟩

/-- Fixed-`(p, η)` variant of Theorem 1: given a persistently `B`-connected network `G`, a
Robbins–Monro step-size sequence `η`, and a fixed power-loss estimator `p` satisfying Assumption 3
with respect to `η`, there exists a `G`-compatible mixing matrix sequence `{W(t)}` achieving
finite-time convergence to `\hat{\zeta}_j` and `z^*`. -/
theorem exists_mixing_finiteTime_convergence_of_stepsize {L Reg : Type*}
    [Fintype L] [Fintype Reg] [DecidableEq Reg] [Nonempty Reg]
    (regOf : L → Reg) {d C : L → ℝ} {c P zStar : ℝ}
    (hd : ∀ ℓ, 0 ≤ d ℓ) (hc : IsCritGap C c) (hz : IsOptimalThreshold d C P zStar)
    (hgt : P < ccf d C zStar) {G : ℕ → SimpleGraph Reg}
    {B : ℕ} (hG : IsBConnected G B) {η : ℕ → ℝ} (hη : IsRobbinsMonroStepsize η)
    {p : ℕ → Reg → ℝ} (hp : IsPowerLossEstimate p P η) :
    ∃ (W : ℕ → Matrix Reg Reg ℝ) (zHat : ℝ),
      (∃ γ : ℝ, IsMixingMatrixSeq W γ B) ∧
      (∀ t : ℕ, ∀ k j : Reg, k ≠ j → ¬ (G t).Adj k j → W t k j = 0) ∧
      surrogateCCF d C c zHat = P ∧
      ∀ x₀ : Reg → ℝ, ∃ T : ℕ, ∀ t ≥ T,
        (∀ j : Reg,
          regionalThresholdSeq regOf C (loadSheddingSeq W regOf d C c p η x₀) t j =
            regionalMinCrit regOf C j zHat) ∧
        Finset.univ.inf
            (fun j : Reg ↦
              regionalThresholdSeq regOf C (loadSheddingSeq W regOf d C c p η x₀) t j) =
          (zStar : WithTop ℝ) := by
  classical
  let W : ℕ → Matrix Reg Reg ℝ := fun t ↦ metropolisHastingsMatrix (G t)
  have hmix : IsMixingMatrixSeq W (1 / (2 * (Fintype.card Reg : ℝ) + 2)) B :=
    isMixingMatrixSeq_metropolisHastings G hG
  have hcompat : ∀ t : ℕ, ∀ k j : Reg, k ≠ j → ¬ (G t).Adj k j → W t k j = 0 := by
    intro t k j hne hnadj
    simp [W, metropolisHastingsMatrix_apply_of_ne (G t) hne, hnadj]
  obtain ⟨⟨zHat, hroot, huniq_root⟩, _⟩ := existsUnique_surrogateCCF_eq hd hc hz hgt
  refine ⟨W, zHat, ⟨_, hmix⟩, hcompat, hroot, fun x₀ ↦ ?_⟩
  rcases tendsto_and_finiteTime_loadShedding regOf hd hc hz hgt hmix hη hp x₀
    with ⟨zHat', hroot', _, T, hT⟩
  have hz_eq : zHat' = zHat := (huniq_root zHat' hroot').trans (huniq_root zHat hroot).symm
  subst hz_eq
  exact ⟨T, hT⟩

/-! ### 4. Distributed Root-Finding Convergence for Continuous Action Spaces (Section III-C) -/

/-- Distributed root-finding convergence for the continuous action-space variation (Section III-C,
line 630): running the consensus-plus-innovation update with regional components
`ϕ_j(z) = L_j w_1(z - C(j))` drives every region's estimate `x_j(t)` to a common root
`\tilde{z}` of `continuousCCF L C \tilde{z} = P`. -/
theorem tendsto_continuousLoadShedding_of_assumptions {Reg : Type*}
    [Fintype Reg] [DecidableEq Reg] [Nonempty Reg]
    {L C : Reg → ℝ} {P : ℝ} (hL : ∀ j, 0 ≤ L j) (hP : 0 ≤ P)
    (hfeas : IsDemandFeasible L P) {W : ℕ → Matrix Reg Reg ℝ} {γ : ℝ} {B : ℕ}
    (hmix : IsMixingMatrixSeq W γ B) {η : ℕ → ℝ} (hη : IsRobbinsMonroStepsize η)
    {p : ℕ → Reg → ℝ} (hp : IsPowerLossEstimate p P η) (x₀ : Reg → ℝ) :
    ∃ zTilde : ℝ, continuousCCF L C zTilde = P ∧
      ∀ j : Reg,
        Tendsto
          (fun t ↦
            distributedRootSeq W (fun i z k ↦ continuousCCFPart L C i z - p k i) η x₀ t j)
          atTop (𝓝 zTilde) := by
  obtain ⟨z₀, hz₀⟩ := exists_continuousCCF_eq C hP hfeas
  rcases hp with ⟨⟨Mp, hMp_pos, hp_bdd⟩, θ, hθ_pos, hθ⟩
  have hsum_nonneg : 0 ≤ ∑ j : Reg, L j := Finset.sum_nonneg fun j _ ↦ hL j
  have hcard : (0 : ℝ) < Fintype.card Reg := Nat.cast_pos.mpr Fintype.card_pos
  have hfunc : IsUniformlyBoundedLipschitzRoot
      (fun j z t ↦ continuousCCFPart L C j z - p t j)
      (fun z ↦ (continuousCCF L C z - P) / (Fintype.card Reg : ℝ)) z₀ := by
    rw [isUniformlyBoundedLipschitzRoot_def]
    refine ⟨⟨(∑ j : Reg, L j) + Mp + 1, by positivity, fun j z t ↦ ?_⟩,
      ⟨(∑ j : Reg, L j) + 1, by positivity, fun j z z' t ↦ ?_⟩, fun z ↦ ?_⟩
    · have h1 : 0 ≤ continuousCCFPart L C j z := continuousCCFPart_nonneg (hL j) C z
      have h2 : continuousCCFPart L C j z ≤ ∑ i : Reg, L i :=
        (continuousCCFPart_le (hL j) C z).trans
          (Finset.single_le_sum (fun i _ ↦ hL i) (Finset.mem_univ j))
      calc
        |continuousCCFPart L C j z - p t j|
          ≤ |continuousCCFPart L C j z| + |p t j| := abs_sub _ _
        _ ≤ (∑ i : Reg, L i) + Mp := by
            rw [abs_of_nonneg h1]
            exact add_le_add h2 (hp_bdd t j)
        _ ≤ (∑ i : Reg, L i) + Mp + 1 := by linarith
    · have hsub : (continuousCCFPart L C j z - p t j) -
          (continuousCCFPart L C j z' - p t j) =
          continuousCCFPart L C j z - continuousCCFPart L C j z' := by
        ring
      rw [hsub, continuousCCFPart_def, continuousCCFPart_def, ← mul_sub, abs_mul,
        abs_of_nonneg (hL j)]
      have hlip := (lipschitzWith_ramp zero_lt_one).dist_le_mul (z - C j) (z' - C j)
      rw [Real.dist_eq, Real.dist_eq, div_one, Real.coe_toNNReal _ zero_le_one, one_mul,
        sub_sub_sub_cancel_right] at hlip
      have hLj : L j ≤ (∑ i : Reg, L i) + 1 := by
        have h1 : L j ≤ ∑ i : Reg, L i :=
          Finset.single_le_sum (fun i _ ↦ hL i) (Finset.mem_univ j)
        linarith
      exact (mul_le_mul_of_nonneg_left hlip (hL j)).trans
        (mul_le_mul_of_nonneg_right hLj (abs_nonneg _))
    · rw [← mul_div_assoc]
      exact div_nonneg (mul_continuousCCF_sub_nonneg C hL hz₀ z) hcard.le
  have happrox : IsAvgLimitApprox
      (fun j z t ↦ continuousCCFPart L C j z - p t j)
      (fun z ↦ (continuousCCF L C z - P) / (Fintype.card Reg : ℝ)) η := by
    rw [isAvgLimitApprox_def]
    refine ⟨θ / (Fintype.card Reg : ℝ), div_pos hθ_pos hcard, fun z t ↦ ?_⟩
    have hmean : vecMean (fun j ↦ continuousCCFPart L C j z - p t j) =
        (continuousCCF L C z - ∑ j : Reg, p t j) / (Fintype.card Reg : ℝ) := by
      rw [vecMean_def, Finset.sum_sub_distrib, continuousCCF_def]
    rw [hmean, ← sub_div, abs_div, abs_of_pos hcard]
    have hnum : |(continuousCCF L C z - P) - (continuousCCF L C z - ∑ j : Reg, p t j)| =
        |∑ j : Reg, p t j - P| := by
      congr 1
      ring
    rw [hnum, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hθ t) hcard.le
  rcases tendsto_distributedRootSeq_of_assumptions hmix hfunc happrox hη x₀ with
    ⟨zTilde, hroot, htend⟩
  have hsub0 : continuousCCF L C zTilde - P = 0 :=
    (div_eq_zero_iff.mp hroot).resolve_right hcard.ne'
  exact ⟨zTilde, sub_eq_zero.mp hsub0, htend⟩

/-! ### 5. Section V-B Four-Region Line-Graph Non-Vacuity Benchmark -/

/-- Undirected four-region line communication graph `0 — 1 — 2 — 3` (`MTL1 — MTL2 — QUE1 — QUE2`,
Figure 3) used in the Section V-B Quebec 29-bus study. -/
@[expose] def sec5LineGraph : SimpleGraph (Fin 4) where
  Adj i j := (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidable adjacency relation for `sec5LineGraph`. -/
local instance instDecidableRelSec5LineGraph : DecidableRel sec5LineGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1)))

/-- The static four-region line graph `sec5LineGraph` is connected, hence persistently
`1`-connected (`IsBConnected`). -/
theorem isBConnected_sec5LineGraph : IsBConnected (fun _ : ℕ ↦ sec5LineGraph) 1 := by
  rw [isBConnected_def]
  refine ⟨Nat.zero_lt_one, fun t _ ↦ SimpleGraph.Connected.mk fun i j ↦ ?_⟩
  have hedge : ∀ a b : Fin 4, a.1 + 1 = b.1 →
      (⨆ τ ∈ Finset.Icc (t * 1 + 1) ((t + 1) * 1), sec5LineGraph).Adj a b := by
    intro a b hab
    rw [SimpleGraph.iSup_adj]
    refine ⟨t * 1 + 1, ?_⟩
    rw [SimpleGraph.iSup_adj]
    exact ⟨Finset.left_mem_Icc.mpr (by omega), Or.inl hab⟩
  have h01 : (⨆ τ ∈ Finset.Icc (t * 1 + 1) ((t + 1) * 1), sec5LineGraph).Reachable 0 1 :=
    (hedge 0 1 rfl).reachable
  have h12 : (⨆ τ ∈ Finset.Icc (t * 1 + 1) ((t + 1) * 1), sec5LineGraph).Reachable 1 2 :=
    (hedge 1 2 rfl).reachable
  have h23 : (⨆ τ ∈ Finset.Icc (t * 1 + 1) ((t + 1) * 1), sec5LineGraph).Reachable 2 3 :=
    (hedge 2 3 rfl).reachable
  have hfrom0 : ∀ k : Fin 4,
      (⨆ τ ∈ Finset.Icc (t * 1 + 1) ((t + 1) * 1), sec5LineGraph).Reachable 0 k := by
    intro k
    fin_cases k
    · exact SimpleGraph.Reachable.refl 0
    · exact h01
    · exact h01.trans h12
    · exact (h01.trans h12).trans h23
  exact (hfrom0 i).symm.trans (hfrom0 j)

/-- Concrete four-region end-to-end instantiation of Theorem 1 on `sec5LineGraph`: with one load per
region (`d = ![1, 1, 1, 1]`, `C = ![1 / 5, 2 / 5, 3 / 5, 4 / 5]`, `c = 1 / 5`, `P = 3 / 2`,
`z^* = 2 / 5`), running Algorithm 1 with Metropolis–Hastings weights and harmonic step sizes
converges in finite time so that `\min_j \zeta_j(t) = 2 / 5` for every initial condition `x₀`. -/
theorem sec5Line_fourRegion_finiteTime_convergence :
    let regOf : Fin 4 → Fin 4 := id
    let d : Fin 4 → ℝ := fun _ ↦ 1
    let C : Fin 4 → ℝ := ![1 / 5, 2 / 5, 3 / 5, 4 / 5]
    let c : ℝ := 1 / 5
    let W : ℕ → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ metropolisHastingsMatrix sec5LineGraph
    let p : ℕ → Fin 4 → ℝ := fun _ _ ↦ 3 / 8
    ∀ x₀ : Fin 4 → ℝ, ∃ T : ℕ, ∀ t ≥ T,
      Finset.univ.inf
          (fun j : Fin 4 ↦
            regionalThresholdSeq regOf C
              (loadSheddingSeq W regOf d C c p harmonicStepsize x₀) t j) =
        ((2 / 5 : ℝ) : WithTop ℝ) := by
  intro regOf d C c W p x₀
  let P : ℝ := 3 / 2
  have hd : ∀ ℓ : Fin 4, 0 ≤ d ℓ := fun _ ↦ zero_le_one
  have hc : IsCritGap C c := by
    rw [isCritGap_iff]
    refine ⟨by norm_num, fun ℓ ℓ' hlt ↦ ?_⟩
    fin_cases ℓ <;> fin_cases ℓ' <;> simp_all [C, c] <;> norm_num at *
  have hz : IsOptimalThreshold d C P (2 / 5) := by
    rw [isOptimalThreshold_iff]
    refine ⟨?_, fun z hz_lt ↦ ?_⟩
    · rw [ccf_eq_sum_unitStep, Fin.sum_univ_four]
      simp only [d, C, P, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul]
      norm_num [unitStep_def]
    · rw [ccf_eq_sum_unitStep, Fin.sum_univ_four]
      simp only [d, C, P, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul]
      have h1 : z - 2 / 5 < 0 := by linarith
      have h2 : z - 3 / 5 < 0 := by linarith
      have h3 : z - 4 / 5 < 0 := by linarith
      simp only [unitStep_of_neg h1, unitStep_of_neg h2, unitStep_of_neg h3, add_zero]
      linarith [unitStep_le_one (z - 1 / 5)]
  have hgt : P < ccf d C (2 / 5) := by
    rw [ccf_eq_sum_unitStep, Fin.sum_univ_four]
    simp only [d, C, P, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, one_mul]
    norm_num [unitStep_def]
  have hmix : IsMixingMatrixSeq W (1 / (2 * (Fintype.card (Fin 4) : ℝ) + 2)) 1 :=
    isMixingMatrixSeq_metropolisHastings (fun _ ↦ sec5LineGraph) isBConnected_sec5LineGraph
  have hη : IsRobbinsMonroStepsize harmonicStepsize := isRobbinsMonroStepsize_harmonicStepsize
  have hp : IsPowerLossEstimate p P harmonicStepsize := by
    refine ⟨⟨1, zero_lt_one, fun _ _ ↦ by dsimp [p]; norm_num⟩,
      1, zero_lt_one, fun t ↦ ?_⟩
    have hsum : ∑ j : Fin 4, p t j = P := by
      simp [p, P]
      norm_num
    rw [hsum, sub_self, abs_zero, one_mul]
    rw [isRobbinsMonroStepsize_def] at hη
    exact hη.1 t
  rcases tendsto_and_finiteTime_loadShedding regOf hd hc hz hgt hmix hη hp x₀ with
    ⟨_, _, _, T, hT⟩
  exact ⟨T, fun t ht ↦ (hT t ht).2⟩

end

end Papers.arxiv_2412_18033
