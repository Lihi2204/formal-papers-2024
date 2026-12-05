module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Chen, Wei Su, Wenjun Mei, Francesco
   Bullo, "Convergence of the Heterogeneous Deffuant-Weisbuch Model: A Complete Proof and Some
   Extensions", arXiv:2409.01593, https://arxiv.org/abs/2409.01593. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_01593/README.md.
-/

public import Papers.arxiv_2409_01593.Defs
public import Papers.arxiv_2409_01593.AuxiliaryLemmas

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Deffuant-Weisbuch Model: Merging of Connected $\varepsilon$-Clusters

Constructive proof of Lemma `merge` (`\label{merge}`, equation `(\ref{dia0_0})`) and its six-step
Appendix C construction: two disjoint $\varepsilon$-clusters connected
by at least one directed influence edge can be merged into a single $\varepsilon$-cluster under
the deterministic DW-control protocol within a uniformly bounded number of steps depending only
on $(n, r, \mu, \varepsilon)$, without altering the opinions of agents outside the two clusters.

## Main declarations

* `Papers.arxiv_2409_01593.epsThreshold`, `Papers.arxiv_2409_01593.epsThreshold_pos`:
  small-cluster diameter threshold from equation `(\ref{dia0_0})` and its positivity.
* `Papers.arxiv_2409_01593.mergeTimeBound`, `Papers.arxiv_2409_01593.mergeTimeBound_pos`:
  explicit uniform upper bound on the number of DW-control steps needed to merge two connected
  $\varepsilon$-clusters.
* `Papers.arxiv_2409_01593.merge_eps_clusters`: constructive cluster-merging theorem (`Lemma 4`).

## Source correspondence

`main.tex` (`arXiv:2409.01593`, Section III.A `\label{merge}`,
equation `(\ref{dia0_0})`, and Appendix C `\label{proof_merge}`):
* Equation `(\ref{dia0_0})`: `epsThreshold`, `epsThreshold_pos`.
* Lemma `\label{merge}` and Appendix C Steps 1–6: `mergeTimeBound`,
  `merge_eps_clusters`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2409_01593

/-! ### 1. Cluster threshold and uniform merge-time bound -/

/-- Diameter threshold from equation `(\ref{dia0_0})` ensuring that two edge-connected
$\varepsilon$-clusters can be merged without breaking cohesion. -/
@[expose] noncomputable def epsThreshold {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦
    min ((r i / 4) * (1 - μ i) ^
          (1 + Int.toNat ⌈Real.log (rMin r / r i) / Real.log (1 - μ i)⌉))
      (μ i * r i / 2)

lemma epsThreshold_def {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) :
    epsThreshold r μ =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦
        min ((r i / 4) * (1 - μ i) ^
              (1 + Int.toNat ⌈Real.log (rMin r / r i) / Real.log (1 - μ i)⌉))
          (μ i * r i / 2) := rfl

lemma epsThreshold_pos {n : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) :
    0 < epsThreshold r μ := by
  rw [epsThreshold_def, Finset.lt_inf'_iff]
  intro i _
  refine lt_min ?_ ?_
  · have h1 : 0 < r i / 4 := div_pos (hr i) (by norm_num)
    have h2 : 0 < 1 - μ i := sub_pos.mpr (hμ i).2
    exact mul_pos h1 (pow_pos h2 _)
  · exact div_pos (mul_pos (hμ i).1 (hr i)) (by norm_num)

lemma epsThreshold_le_part1 {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) (i : Fin n) :
    epsThreshold r μ ≤
      (r i / 4) * (1 - μ i) ^
        (1 + Int.toNat ⌈Real.log (rMin r / r i) / Real.log (1 - μ i)⌉) :=
  (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_left _ _)

lemma epsThreshold_le_part2 {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) (i : Fin n) :
    epsThreshold r μ ≤ μ i * r i / 2 :=
  (Finset.inf'_le _ (Finset.mem_univ i)).trans (min_le_right _ _)

/-- Uniform upper bound on the number of consecutive single-pair pulls needed to bring
a neighbor within the other endpoint's confidence radius. -/
@[expose] noncomputable def pullBound {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) : ℕ :=
  1 + Int.toNat ⌈Real.log (rMin r / rMax r) / Real.log (1 - muMin μ)⌉

lemma pullBound_def {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) :
    pullBound r μ = 1 + Int.toNat ⌈Real.log (rMin r / rMax r) / Real.log (1 - muMin μ)⌉ :=
  rfl

lemma one_le_pullBound {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) :
    1 ≤ pullBound r μ :=
  Nat.le_add_right 1 _

/-- Lower-bound contraction parameter $\rho \in (0, 1/2]$ governing the affine coordinate
spread reduction in each macro-phase of Step 5. -/
@[expose] noncomputable def lambdaStepRate {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) : ℝ :=
  (1 / 2) * muMin μ * (1 - muMax μ) ^ pullBound r μ

lemma lambdaStepRate_def {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) :
    lambdaStepRate r μ = (1 / 2) * muMin μ * (1 - muMax μ) ^ pullBound r μ :=
  rfl

lemma lambdaStepRate_pos {n : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hμ : ValidWeights μ) :
    0 < lambdaStepRate r μ := by
  unfold lambdaStepRate
  have h1 : 0 < muMin μ := muMin_pos hμ
  have h2 : 0 < 1 - muMax μ := sub_pos.mpr (muMax_lt_one hμ)
  positivity

lemma lambdaStepRate_le_half {n : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hμ : ValidWeights μ) :
    lambdaStepRate r μ ≤ 1 / 2 := by
  unfold lambdaStepRate
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have h1 : 0 ≤ muMin μ := (muMin_pos hμ).le
  have h2 : muMin μ ≤ 1 := (muMin_le μ i₀).trans (hμ i₀).2.le
  have h3 : 0 ≤ 1 - muMax μ := sub_nonneg.mpr (muMax_lt_one hμ).le
  have h4 : 1 - muMax μ ≤ 1 :=
    sub_le_self 1 ((muMin_pos hμ).le.trans ((muMin_le μ i₀).trans (le_muMax μ i₀)))
  have hpow : (1 - muMax μ) ^ pullBound r μ ≤ 1 := pow_le_one₀ h3 h4
  nlinarith

/-- Uniform upper bound on the total number of pull rounds executed in Step 5 to obtain an
$r_{\min}$-cluster. -/
@[expose] noncomputable def step5Rounds {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) : ℕ :=
  Int.toNat ⌈Real.log (rMin r / (2 * rMax r)) / Real.log (1 - (lambdaStepRate r μ) ^ 3)⌉ * n

/-- Single-block diameter contraction factor $\gamma \in [0, 1)$ for greedy maximal-distance
pairs inside an $r_{\min}$-cluster in Step 6. -/
@[expose] noncomputable def step6ContractRate {n : ℕ} [NeZero n] (μ : Fin n → ℝ) : ℝ :=
  max (max |1 - 2 * muMin μ| |1 - 2 * muMax μ|)
    (Real.sqrt (1 - muMin μ * (1 - muMax μ)))

lemma step6ContractRate_nonneg {n : ℕ} [NeZero n] (μ : Fin n → ℝ) :
    0 ≤ step6ContractRate μ :=
  le_trans (Real.sqrt_nonneg _) (le_max_right _ _)

lemma step6ContractRate_lt_one {n : ℕ} [NeZero n] {μ : Fin n → ℝ}
    (hμ : ValidWeights μ) :
    step6ContractRate μ < 1 := by
  unfold step6ContractRate
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  refine max_lt (max_lt ?_ ?_) ?_
  · rw [abs_lt]
    have h1 : 0 < muMin μ := muMin_pos hμ
    have h2 : muMin μ < 1 := (muMin_le μ i₀).trans_lt (hμ i₀).2
    constructor <;> linarith
  · rw [abs_lt]
    have h1 : 0 < muMax μ := (muMin_pos hμ).trans_le ((muMin_le μ i₀).trans (le_muMax μ i₀))
    have h2 : muMax μ < 1 := muMax_lt_one hμ
    constructor <;> linarith
  · rw [Real.sqrt_lt' zero_lt_one, one_pow]
    have h1 : 0 < muMin μ := muMin_pos hμ
    have h2 : 0 < 1 - muMax μ := sub_pos.mpr (muMax_lt_one hμ)
    nlinarith

/-- Uniform upper bound on the number of greedy steps in Step 6 needed to reduce cluster
diameter from $r_{\min}$ to $\varepsilon$. -/
@[expose] noncomputable def step6Steps {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) (ε : ℝ) : ℕ :=
  (1 + Int.toNat ⌈Real.log (ε / rMin r) / Real.log (step6ContractRate μ)⌉) * (n.choose 2 + 1)

/-- Explicit uniform upper bound on the number of DW-control steps required to merge two
edge-connected $\varepsilon$-clusters, depending only on $(n, r, \mu, \varepsilon)$. -/
@[expose] noncomputable def mergeTimeBound {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) (ε : ℝ) : ℕ :=
  (1 + step5Rounds r μ) * pullBound r μ + step6Steps r μ ε

lemma mergeTimeBound_def {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) (ε : ℝ) :
    mergeTimeBound r μ ε = (1 + step5Rounds r μ) * pullBound r μ + step6Steps r μ ε := rfl

lemma mergeTimeBound_pos {n : ℕ} [NeZero n] (r μ : Fin n → ℝ) {ε : ℝ} (_hε : 0 < ε) :
    0 < mergeTimeBound r μ ε := by
  rw [mergeTimeBound_def]
  have h1 : 1 ≤ (1 + step5Rounds r μ) * pullBound r μ :=
    Nat.mul_pos (by omega) (one_le_pullBound r μ)
  omega

/-! ### 2. Control splicing and single-agent pulling (Steps 1 & 3) -/

/-- Concatenate two control sequences `v₁` (used for `s < T`) and `v₂` (shifted for `s ≥ T`). -/
def spliceCtrl {n : ℕ} (T : ℕ) (v₁ v₂ : ℕ → AgentPair n) : ℕ → AgentPair n :=
  fun s ↦ if s < T then v₁ s else v₂ (s - T)

lemma dwControlTraj_spliceCtrl_le {n d : ℕ} (r μ : Fin n → ℝ) (T : ℕ)
    (v₁ v₂ : ℕ → AgentPair n) (Z₀ : OpinionState n d) {s : ℕ} (hs : s ≤ T) :
    dwControlTraj r μ (spliceCtrl T v₁ v₂) Z₀ s = dwControlTraj r μ v₁ Z₀ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs' : s < T := Nat.lt_of_succ_le hs
    simp [dwControlTraj_succ, spliceCtrl, hs', ih hs'.le]

lemma dwControlTraj_spliceCtrl_add {n d : ℕ} (r μ : Fin n → ℝ) (T : ℕ)
    (v₁ v₂ : ℕ → AgentPair n) (Z₀ : OpinionState n d) (s : ℕ) :
    dwControlTraj r μ (spliceCtrl T v₁ v₂) Z₀ (T + s) =
      dwControlTraj r μ v₂ (dwControlTraj r μ v₁ Z₀ T) s := by
  rw [dwControlTraj_add, dwControlTraj_spliceCtrl_le r μ T v₁ v₂ Z₀ le_rfl]
  congr 1
  funext m
  simp [spliceCtrl]

lemma memPair_spliceCtrl {n : ℕ} (T : ℕ) {v₁ v₂ : ℕ → AgentPair n} {A : Finset (Fin n)}
    (hv₁ : ∀ s < T, ∀ k, memPair k (v₁ s) → k ∈ A)
    (hv₂ : ∀ s, ∀ k, memPair k (v₂ s) → k ∈ A) (s : ℕ) (k : Fin n)
    (hk : memPair k (spliceCtrl T v₁ v₂ s)) : k ∈ A := by
  simp only [spliceCtrl] at hk
  split_ifs at hk with hs
  · exact hv₁ s hs k hk
  · exact hv₂ (s - T) k hk

lemma traj_outside_unchanged {n d : ℕ} (r μ : Fin n → ℝ) (v : ℕ → AgentPair n)
    (Z₀ : OpinionState n d) (A : Finset (Fin n))
    (hv : ∀ s, ∀ k, memPair k (v s) → k ∈ A) {k : Fin n} (hk : k ∉ A) (s : ℕ) :
    dwControlTraj r μ v Z₀ s k = Z₀ k := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [dwControlTraj_succ, dwStep_apply_other, ih]
    exact fun hmem ↦ hk (hv s k hmem)

/-- Number of consecutive `{a, b}` updates needed in Step 1/3 so that `a` enters the
`r b`-neighborhood of `b`. -/
noncomputable def pullSteps {n d : ℕ} (r μ : Fin n → ℝ) (a b : Fin n)
    (Z : OpinionState n d) : ℕ :=
  if ‖Z b - Z a‖ ≤ r b then 1
  else 1 + Int.toNat ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉

lemma pullSteps_ge_one {n d : ℕ} (r μ : Fin n → ℝ) (a b : Fin n)
    (Z : OpinionState n d) : 1 ≤ pullSteps r μ a b Z := by
  unfold pullSteps
  split_ifs <;> omega

private lemma log_div_log_le_pullBound {n : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {x y : ℝ}
    (hx : 0 < x) (hy : x ≤ y) (hyMax : y ≤ rMax r) (hxMin : rMin r ≤ x) (a : Fin n) :
    1 + Int.toNat ⌈Real.log (x / y) / Real.log (1 - μ a)⌉ ≤ pullBound r μ := by
  unfold pullBound
  refine Nat.add_le_add_left (Int.toNat_le_toNat (Int.ceil_mono ?_)) 1
  have hxy_pos : 0 < x / y := div_pos hx (hx.trans_le hy)
  have hrMax_pos : 0 < rMax r := (rMin_pos hr).trans_le ((rMin_le r a).trans (le_rMax r a))
  have hmin_max_pos : 0 < rMin r / rMax r := div_pos (rMin_pos hr) hrMax_pos
  have hratio : rMin r / rMax r ≤ x / y := by
    rw [div_le_div_iff₀ hrMax_pos (hx.trans_le hy)]
    exact mul_le_mul hxMin hyMax (hx.trans_le hy).le ((rMin_pos hr).le.trans hxMin)
  have hnum : Real.log (rMin r / rMax r) ≤ Real.log (x / y) := Real.log_le_log hmin_max_pos hratio
  have hnum_nonpos : Real.log (x / y) ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log hxy_pos ((div_le_one (hx.trans_le hy)).mpr hy)
  have h1μa_pos : 0 < 1 - μ a := sub_pos.mpr (hμ a).2
  have h1μmin_pos : 0 < 1 - muMin μ :=
    sub_pos.mpr ((muMin_le μ a).trans_lt (hμ a).2)
  have h1μmin_lt_one : 1 - muMin μ < 1 := sub_lt_self 1 (muMin_pos hμ)
  have hden_le : Real.log (1 - μ a) ≤ Real.log (1 - muMin μ) :=
    Real.log_le_log h1μa_pos (sub_le_sub_left (muMin_le μ a) 1)
  have hden_neg : Real.log (1 - muMin μ) < 0 := Real.log_neg h1μmin_pos h1μmin_lt_one
  rw [← neg_div_neg_eq (Real.log (x / y)), ← neg_div_neg_eq (Real.log (rMin r / rMax r)),
    div_le_div_iff₀ (neg_pos.mpr (hden_le.trans_lt hden_neg)) (neg_pos.mpr hden_neg)]
  exact mul_le_mul (neg_le_neg hnum) (neg_le_neg hden_le)
    (neg_pos.mpr hden_neg).le (neg_nonneg.mpr (hnum.trans hnum_nonpos))

lemma pullSteps_le_pullBound {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {a b : Fin n}
    {Z : OpinionState n d} (hZa : ‖Z b - Z a‖ ≤ r a) :
    pullSteps r μ a b Z ≤ pullBound r μ := by
  unfold pullSteps
  split_ifs with hZb
  · exact one_le_pullBound r μ
  · push Not at hZb
    exact log_div_log_le_pullBound hr hμ (hr b) hZb.le (hZa.trans (le_rMax r a)) (rMin_le r b) a

private lemma pull_toward_spec {n d : ℕ} {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {a b : Fin n} (hab : a ≠ b)
    {Z : OpinionState n d} (hZa : ‖Z b - Z a‖ ≤ r a) :
    let t := pullSteps r μ a b Z
    let Y := dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z t
    Y a = (1 - (1 - μ a) ^ t) • Z b + (1 - μ a) ^ t • Z a ∧
    Y b = (1 - μ b * (1 - μ a) ^ (t - 1)) • Z b + (μ b * (1 - μ a) ^ (t - 1)) • Z a ∧
    ∀ k, k ≠ a → k ≠ b → Y k = Z k := by
  intro t Y
  have ht1 : 1 ≤ t := pullSteps_ge_one r μ a b Z
  have h1μa_pos : 0 < 1 - μ a := sub_pos.mpr (hμ a).2
  have h1μa_lt1 : 1 - μ a < 1 := sub_lt_self 1 (hμ a).1
  have hprefix : ∀ s ≤ t - 1,
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a =
        Z b - (1 - μ a) ^ s • (Z b - Z a) ∧
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b = Z b := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨iha, ihb⟩ := ih (Nat.le_of_succ_le hs)
      have hdiff : dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b -
          dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a =
          (1 - μ a) ^ s • (Z b - Z a) := by
        rw [iha, ihb]; module
      have hnorm : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b -
          dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a‖ =
          (1 - μ a) ^ s * ‖Z b - Z a‖ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (pow_nonneg h1μa_pos.le s)]
      have hle_ra : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b -
          dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a‖ ≤ r a := by
        rw [hnorm]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ h1μa_pos.le h1μa_lt1.le)).trans hZa
      have hgt_rb : ¬ (‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s a -
          dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z s b‖ ≤ r b) := by
        rw [norm_sub_rev, hnorm]
        by_cases hZb : ‖Z b - Z a‖ ≤ r b
        · have : t = 1 := by simp [t, pullSteps, hZb]
          omega
        · push Not at hZb
          intro hle_rb
          have hdist_pos : 0 < ‖Z b - Z a‖ := (hr b).trans hZb
          have hpow_le : (1 - μ a) ^ s ≤ r b / ‖Z b - Z a‖ :=
            (le_div_iff₀ hdist_pos).mpr hle_rb
          have hlog_le : (s : ℝ) * Real.log (1 - μ a) ≤ Real.log (r b / ‖Z b - Z a‖) := by
            rw [← Real.log_pow]
            exact Real.log_le_log (pow_pos h1μa_pos s) hpow_le
          have hlog_neg : Real.log (1 - μ a) < 0 := Real.log_neg h1μa_pos h1μa_lt1
          have hdiv_le : Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a) ≤ (s : ℝ) := by
            rw [div_le_iff_of_neg hlog_neg]
            linarith
          have hceil_le : ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ ≤ (s : ℤ) :=
            Int.ceil_le.mpr hdiv_le
          have ht_eq : t = 1 + Int.toNat ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ := by
            simp [t, pullSteps, not_le.mpr hZb]
          have : Int.toNat ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ ≤ s := by
            omega
          omega
      refine ⟨?_, ?_⟩
      · rw [dwControlTraj_succ, dwStep_unorderedPair_left,
          ite_eq_left_iff.mpr (fun h ↦ absurd hle_ra h), hdiff, iha]
        have hpow_succ : (1 - μ a) ^ (s + 1) = (1 - μ a) ^ s - μ a * (1 - μ a) ^ s := by ring
        rw [hpow_succ]
        module
      · rw [dwControlTraj_succ, dwStep_unorderedPair_right,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hgt_rb), ihb]
  obtain ⟨ha_prev, hb_prev⟩ := hprefix (t - 1) le_rfl
  have hdiff_prev : dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) b -
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) a =
      (1 - μ a) ^ (t - 1) • (Z b - Z a) := by
    rw [ha_prev, hb_prev]; module
  have hnorm_prev : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) b -
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) a‖ =
      (1 - μ a) ^ (t - 1) * ‖Z b - Z a‖ := by
    rw [hdiff_prev, norm_smul, Real.norm_of_nonneg (pow_nonneg h1μa_pos.le _)]
  have hle_ra_prev : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) b -
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) a‖ ≤ r a := by
    rw [hnorm_prev]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ h1μa_pos.le h1μa_lt1.le)).trans hZa
  have hle_rb_prev : ‖dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) a -
      dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z (t - 1) b‖ ≤ r b := by
    rw [norm_sub_rev, hnorm_prev]
    by_cases hZb : ‖Z b - Z a‖ ≤ r b
    · have ht_eq : t = 1 := by simp [t, pullSteps, hZb]
      simp [ht_eq, hZb]
    · push Not at hZb
      have hdist_pos : 0 < ‖Z b - Z a‖ := (hr b).trans hZb
      have ht_eq : t = 1 + Int.toNat ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ := by
        simp [t, pullSteps, not_le.mpr hZb]
      have hlog_neg : Real.log (1 - μ a) < 0 := Real.log_neg h1μa_pos h1μa_lt1
      have hquot_nonneg : 0 ≤ Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a) := by
        have hnum_neg : Real.log (r b / ‖Z b - Z a‖) < 0 :=
          Real.log_neg (div_pos (hr b) hdist_pos) ((div_lt_one hdist_pos).mpr hZb)
        rw [← neg_div_neg_eq]
        exact div_nonneg (neg_nonneg.mpr hnum_neg.le) (neg_pos.mpr hlog_neg).le
      have hceil_nonneg : (0 : ℤ) ≤ ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ :=
        Int.ceil_nonneg hquot_nonneg
      have ht1_cast : ((t - 1 : ℕ) : ℝ) =
          (⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ : ℝ) := by
        have hsub : t - 1 = Int.toNat ⌈Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a)⌉ := by
          omega
        rw [hsub]
        exact_mod_cast Int.toNat_of_nonneg hceil_nonneg
      have hge_quot : Real.log (r b / ‖Z b - Z a‖) / Real.log (1 - μ a) ≤ ((t - 1 : ℕ) : ℝ) := by
        rw [ht1_cast]
        exact Int.le_ceil _
      have hmul_le : ((t - 1 : ℕ) : ℝ) * Real.log (1 - μ a) ≤ Real.log (r b / ‖Z b - Z a‖) := by
        have := (div_le_iff_of_neg hlog_neg).mp hge_quot
        linarith
      have hpow_le : (1 - μ a) ^ (t - 1) ≤ r b / ‖Z b - Z a‖ := by
        rw [← Real.rpow_natCast (1 - μ a) (t - 1), Real.rpow_def_of_pos h1μa_pos, mul_comm]
        conv_rhs => rw [← Real.exp_log (div_pos (hr b) hdist_pos)]
        rw [Real.exp_le_exp]
        exact hmul_le
      exact (le_div_iff₀ hdist_pos).mp hpow_le
  have ht_succ : t = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
  refine ⟨?_, ?_, ?_⟩
  · change dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z t a = _
    conv_lhs => rw [ht_succ, dwControlTraj_succ]
    rw [dwStep_unorderedPair_left, ite_eq_left_iff.mpr (fun h ↦ absurd hle_ra_prev h),
      hdiff_prev, ha_prev]
    have hpow_succ :
        (1 - μ a) ^ ((t - 1) + 1) = (1 - μ a) ^ (t - 1) - μ a * (1 - μ a) ^ (t - 1) := by
      ring
    conv_rhs => rw [ht_succ, hpow_succ]
    module
  · change dwControlTraj r μ (fun _ ↦ unorderedPair a b hab) Z t b = _
    conv_lhs => rw [ht_succ, dwControlTraj_succ]
    rw [dwStep_unorderedPair_right, ite_eq_left_iff.mpr (fun h ↦ absurd hle_rb_prev h),
      ← neg_sub, hdiff_prev, hb_prev]
    module
  · intro k hka hkb
    exact traj_outside_unchanged r μ (fun _ ↦ unorderedPair a b hab) Z {a, b}
      (fun _ m hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (memPair_unorderedPair m a b hab).mp hm)
      (by simp [hka, hkb]) t

/-! ### 3. Affine coordinate decomposition and macro-phase contraction (Steps 2, 4, 5) -/

/-- Spread $\max_{k, l \in A} |\lambda_k - \lambda_l|$ of scalar weights $\lambda$ on subset
`A` (totalized to `0` when `A` is empty). -/
@[expose] noncomputable def lamSpread {n : ℕ} (A : Finset (Fin n)) (lam : Fin n → ℝ) : ℝ :=
  if h : A.Nonempty then
    (A ×ˢ A).sup' (Finset.Nonempty.product h h) fun p ↦ |lam p.1 - lam p.2|
  else 0

lemma lamSpread_nonneg {n : ℕ} (A : Finset (Fin n)) (lam : Fin n → ℝ) :
    0 ≤ lamSpread A lam := by
  unfold lamSpread
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun p : Fin n × Fin n ↦ |lam p.1 - lam p.2|) (Finset.mk_mem_product hi hi))
  · exact le_rfl

lemma abs_sub_le_lamSpread {n : ℕ} {A : Finset (Fin n)} (lam : Fin n → ℝ)
    {k l : Fin n} (hk : k ∈ A) (hl : l ∈ A) :
    |lam k - lam l| ≤ lamSpread A lam := by
  have hA : A.Nonempty := ⟨k, hk⟩
  simp only [lamSpread, hA, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin n × Fin n ↦ |lam p.1 - lam p.2|) (Finset.mk_mem_product hk hl)

lemma lamSpread_le_iff {n : ℕ} {A : Finset (Fin n)} (lam : Fin n → ℝ)
    {c : ℝ} (hc : 0 ≤ c) :
    lamSpread A lam ≤ c ↔ ∀ k ∈ A, ∀ l ∈ A, |lam k - lam l| ≤ c := by
  simp only [lamSpread]
  split_ifs with hA
  · rw [Finset.sup'_le_iff]
    constructor
    · intro h k hk l hl; exact h (k, l) (Finset.mk_mem_product hk hl)
    · intro h p hp; rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩; exact h p.1 hp1 p.2 hp2
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA; simp [hc]

/-- Affine error decomposition $Z_k - x_0 = \lambda_k v_0 + \delta_k$ on subset `A` with
$\|\delta_k\| \le \varepsilon$ and $\lambda_k \in [0, 1]$ (`Proof of Lemma \ref{merge}`). -/
@[expose] def ValidDecomp {n d : ℕ} (A : Finset (Fin n)) (ε : ℝ)
    (x₀ v₀ : EuclideanSpace ℝ (Fin d)) (Z : OpinionState n d)
    (lam : Fin n → ℝ) (delta : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k ∈ A, Z k - x₀ = lam k • v₀ + delta k) ∧
  (∀ k ∈ A, ‖delta k‖ ≤ ε) ∧
  (∀ k ∈ A, 0 ≤ lam k ∧ lam k ≤ 1)

lemma diam_le_rMin_of_lamSpread {n d : ℕ} [NeZero n] {r : Fin n → ℝ}
    {A : Finset (Fin n)} {ε : ℝ} {x₀ v₀ : EuclideanSpace ℝ (Fin d)}
    {Z : OpinionState n d} {lam : Fin n → ℝ} {delta : Fin n → EuclideanSpace ℝ (Fin d)}
    {i : Fin n} (hr : ValidConfidence r) (_hε : 0 < ε) (hv₀ : ‖v₀‖ ≤ r i)
    (hdec : ValidDecomp A ε x₀ v₀ Z lam delta)
    (hlam : lamSpread A lam ≤ (rMin r - 2 * ε) / r i) :
    clusterDiam Z A ≤ rMin r := by
  rw [clusterDiam_le_iff Z (rMin_pos hr).le]
  intro k hk l hl
  obtain ⟨hrep, hdel, _⟩ := hdec
  have hdiff : Z k - Z l = (lam k - lam l) • v₀ + (delta k - delta l) := by
    have hk' := hrep k hk
    have hl' := hrep l hl
    calc Z k - Z l = (Z k - x₀) - (Z l - x₀) := by abel
      _ = (lam k • v₀ + delta k) - (lam l • v₀ + delta l) := by rw [hk', hl']
      _ = (lam k - lam l) • v₀ + (delta k - delta l) := by module
  calc ‖Z k - Z l‖
      ≤ ‖(lam k - lam l) • v₀‖ + ‖delta k - delta l‖ := by rw [hdiff]; exact norm_add_le _ _
    _ ≤ |lam k - lam l| * ‖v₀‖ + (‖delta k‖ + ‖delta l‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add le_rfl (norm_sub_le _ _)
    _ ≤ lamSpread A lam * r i + (ε + ε) := by
        refine add_le_add ?_ (add_le_add (hdel k hk) (hdel l hl))
        exact mul_le_mul (abs_sub_le_lamSpread lam hk hl) hv₀ (norm_nonneg _)
          (lamSpread_nonneg A lam)
    _ ≤ ((rMin r - 2 * ε) / r i) * r i + (ε + ε) :=
        add_le_add (mul_le_mul_of_nonneg_right hlam (hr i).le) le_rfl
    _ = rMin r := by
        rw [div_mul_cancel₀ _ (hr i).ne']
        ring

lemma eps_le_quarter_rMin {n : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ} (hε : ε ≤ epsThreshold r μ) :
    ε ≤ rMin r / 4 := by
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have h1 := hε.trans (epsThreshold_le_part1 r μ i₀)
  have h1μ : 0 < 1 - μ i₀ := sub_pos.mpr (hμ i₀).2
  have h1μ_lt1 : 1 - μ i₀ < 1 := sub_lt_self 1 (hμ i₀).1
  have hlog_neg : Real.log (1 - μ i₀) < 0 := Real.log_neg h1μ h1μ_lt1
  have hratio_pos : 0 < rMin r / r i₀ := div_pos (rMin_pos hr) (hr i₀)
  have hratio_le1 : rMin r / r i₀ ≤ 1 := (div_le_one (hr i₀)).mpr (rMin_le r i₀)
  have hquot_nonneg : 0 ≤ Real.log (rMin r / r i₀) / Real.log (1 - μ i₀) := by
    have hnum_nonpos : Real.log (rMin r / r i₀) ≤ 0 := by
      rw [← Real.log_one]; exact Real.log_le_log hratio_pos hratio_le1
    rw [← neg_div_neg_eq]
    exact div_nonneg (neg_nonneg.mpr hnum_nonpos) (neg_pos.mpr hlog_neg).le
  have hceil_nonneg : (0 : ℤ) ≤ ⌈Real.log (rMin r / r i₀) / Real.log (1 - μ i₀)⌉ :=
    Int.ceil_nonneg hquot_nonneg
  have hpow_le : (1 - μ i₀) ^ (1 + Int.toNat ⌈Real.log (rMin r / r i₀) / Real.log (1 - μ i₀)⌉) ≤
      rMin r / r i₀ := by
    have hle1 : (1 - μ i₀) ^ (1 + Int.toNat ⌈Real.log (rMin r / r i₀) / Real.log (1 - μ i₀)⌉) ≤
        (1 - μ i₀) ^ (Int.toNat ⌈Real.log (rMin r / r i₀) / Real.log (1 - μ i₀)⌉) :=
      pow_le_pow_of_le_one h1μ.le h1μ_lt1.le (Nat.le_add_left _ _)
    refine hle1.trans ?_
    rw [← Real.rpow_natCast (1 - μ i₀), Real.rpow_def_of_pos h1μ, mul_comm]
    conv_rhs => rw [← Real.exp_log hratio_pos]
    rw [Real.exp_le_exp]
    have hcast : ((Int.toNat ⌈Real.log (rMin r / r i₀) / Real.log (1 - μ i₀)⌉ : ℕ) : ℝ) =
        (⌈Real.log (rMin r / r i₀) / Real.log (1 - μ i₀)⌉ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hceil_nonneg
    rw [hcast]
    have := (div_le_iff_of_neg hlog_neg).mp
      (Int.le_ceil (Real.log (rMin r / r i₀) / Real.log (1 - μ i₀)))
    linarith
  calc ε ≤ (r i₀ / 4) *
          (1 - μ i₀) ^ (1 + Int.toNat ⌈Real.log (rMin r / r i₀) / Real.log (1 - μ i₀)⌉) := h1
    _ ≤ (r i₀ / 4) * (rMin r / r i₀) :=
        mul_le_mul_of_nonneg_left hpow_le (div_pos (hr i₀) (by norm_num)).le
    _ = rMin r / 4 := by field_simp [(hr i₀).ne']

lemma step1_decomp {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ epsThreshold r μ)
    {A₁ A₂ : Finset (Fin n)} (hdisj : Disjoint A₁ A₂)
    {i j : Fin n} (hi : i ∈ A₁) (hj : j ∈ A₂)
    {Z₀ : OpinionState n d} (hZ₀_ji : ‖Z₀ j - Z₀ i‖ ≤ r i)
    (hC₁ : IsEpsCluster Z₀ A₁ ε) (hC₂ : IsEpsCluster Z₀ A₂ ε) :
    let hij : i ≠ j := fun heq ↦ Finset.disjoint_left.mp hdisj hi (heq ▸ hj)
    let t₁ := pullSteps r μ i j Z₀
    let Z₁ := dwControlTraj r μ (fun _ ↦ unorderedPair i j hij) Z₀ t₁
    let ρ := lambdaStepRate r μ
    ∃ (lam₁ : Fin n → ℝ) (delta₁ : Fin n → EuclideanSpace ℝ (Fin d)),
      ValidDecomp (A₁ ∪ A₂) ε (Z₀ i) (Z₀ j - Z₀ i) Z₁ lam₁ delta₁ ∧
      (∀ k ∈ A₁ ∪ A₂, ‖Z₁ k - Z₁ i‖ ≤ r i) ∧
      2 * ρ ≤ lam₁ i ∧ lam₁ i ≤ 1 - 2 * ρ := by
  intro hij t₁ Z₁ ρ
  obtain ⟨hZ₁i, hZ₁j, hZ₁other⟩ := pull_toward_spec hr hμ hij hZ₀_ji
  let lam₁ : Fin n → ℝ := fun k ↦
    if k = i then 1 - (1 - μ i) ^ t₁
    else if k = j then 1 - μ j * (1 - μ i) ^ (t₁ - 1)
    else if k ∈ A₁ then 0 else 1
  let delta₁ : Fin n → EuclideanSpace ℝ (Fin d) := fun k ↦
    if k = i then 0
    else if k = j then 0
    else if k ∈ A₁ then Z₀ k - Z₀ i else Z₀ k - Z₀ j
  have ht1_ge1 : 1 ≤ t₁ := pullSteps_ge_one r μ i j Z₀
  have ht1_le : t₁ ≤ pullBound r μ := pullSteps_le_pullBound hr hμ hZ₀_ji
  have h1μi_pos : 0 < 1 - μ i := sub_pos.mpr (hμ i).2
  have h1μi_lt1 : 1 - μ i < 1 := sub_lt_self 1 (hμ i).1
  have hpow_pos : 0 < (1 - μ i) ^ t₁ := pow_pos h1μi_pos t₁
  have hpow_lt1 : (1 - μ i) ^ t₁ < 1 := pow_lt_one₀ h1μi_pos.le h1μi_lt1 (by omega)
  have hpow1_pos : 0 < (1 - μ i) ^ (t₁ - 1) := pow_pos h1μi_pos (t₁ - 1)
  have hpow1_le1 : (1 - μ i) ^ (t₁ - 1) ≤ 1 := pow_le_one₀ h1μi_pos.le h1μi_lt1.le
  refine ⟨lam₁, delta₁, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hki : k = i
    · rw [hki]
      simp only [lam₁, delta₁, ↓reduceIte]
      dsimp only [Z₁]
      rw [hZ₁i]
      module
    · by_cases hkj : k = j
      · rw [hkj]
        simp only [lam₁, delta₁, hij.symm, ↓reduceIte]
        dsimp only [Z₁]
        rw [hZ₁j]
        module
      · dsimp only [Z₁]
        rw [hZ₁other k hki hkj]
        simp only [lam₁, delta₁, hki, hkj, ↓reduceIte]
        split_ifs with hkA₁
        · simp
        · simp [one_smul]
  · intro k hk
    simp only [delta₁]
    split_ifs with hki hkj hkA₁
    · simp [hε_pos.le]
    · simp [hε_pos.le]
    · exact (dist_le_clusterDiam Z₀ hkA₁ hi).trans hC₁.2
    · have hkA₂ : k ∈ A₂ := (Finset.mem_union.mp hk).resolve_left hkA₁
      exact (dist_le_clusterDiam Z₀ hkA₂ hj).trans hC₂.2
  · intro k hk
    simp only [lam₁]
    split_ifs with hki hkj hkA₁
    · exact ⟨by linarith, by linarith⟩
    · have hμj_pos : 0 < μ j := (hμ j).1
      have hμj_lt1 : μ j < 1 := (hμ j).2
      have hprod_pos : 0 < μ j * (1 - μ i) ^ (t₁ - 1) := mul_pos hμj_pos hpow1_pos
      have hprod_lt1 : μ j * (1 - μ i) ^ (t₁ - 1) < 1 := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · intro k hk
    have hdiff : Z₁ k - Z₁ i = (lam₁ k - lam₁ i) • (Z₀ j - Z₀ i) + delta₁ k := by
      have hrep_k : Z₁ k - Z₀ i = lam₁ k • (Z₀ j - Z₀ i) + delta₁ k := by
        by_cases hki : k = i
        · rw [hki]
          simp only [lam₁, delta₁, ↓reduceIte]
          dsimp only [Z₁]
          rw [hZ₁i]
          module
        · by_cases hkj : k = j
          · rw [hkj]
            simp only [lam₁, delta₁, hij.symm, ↓reduceIte]
            dsimp only [Z₁]
            rw [hZ₁j]
            module
          · dsimp only [Z₁]
            rw [hZ₁other k hki hkj]
            simp only [lam₁, delta₁, hki, hkj, ↓reduceIte]
            split_ifs <;> simp [one_smul]
      have hrep_i : Z₁ i - Z₀ i = lam₁ i • (Z₀ j - Z₀ i) := by
        simp only [lam₁, ↓reduceIte]
        dsimp only [Z₁]
        rw [hZ₁i]
        module
      calc Z₁ k - Z₁ i = (Z₁ k - Z₀ i) - (Z₁ i - Z₀ i) := by abel
        _ = (lam₁ k • (Z₀ j - Z₀ i) + delta₁ k) - lam₁ i • (Z₀ j - Z₀ i) := by rw [hrep_k, hrep_i]
        _ = (lam₁ k - lam₁ i) • (Z₀ j - Z₀ i) + delta₁ k := by module
    have hdel_le : ‖delta₁ k‖ ≤ ε := by
      simp only [delta₁]
      split_ifs with hki hkj hkA₁
      · simp [hε_pos.le]
      · simp [hε_pos.le]
      · exact (dist_le_clusterDiam Z₀ hkA₁ hi).trans hC₁.2
      · have hkA₂ : k ∈ A₂ := (Finset.mem_union.mp hk).resolve_left hkA₁
        exact (dist_le_clusterDiam Z₀ hkA₂ hj).trans hC₂.2
    have hlam_k0 : 0 ≤ lam₁ k := by
      simp only [lam₁]; split_ifs <;> nlinarith [(hμ j).1, (hμ j).2]
    have hlam_k1 : lam₁ k ≤ 1 := by
      simp only [lam₁]; split_ifs <;> nlinarith [(hμ j).1, (hμ j).2]
    have hlam_i : lam₁ i = 1 - (1 - μ i) ^ t₁ := by simp [lam₁]
    have habs_le : |lam₁ k - lam₁ i| ≤ max ((1 - μ i) ^ t₁) (1 - (1 - μ i) ^ t₁) := by
      rw [hlam_i, abs_le]
      constructor
      · linarith [le_max_left ((1 - μ i) ^ t₁) (1 - (1 - μ i) ^ t₁),
          le_max_right ((1 - μ i) ^ t₁) (1 - (1 - μ i) ^ t₁)]
      · linarith [le_max_left ((1 - μ i) ^ t₁) (1 - (1 - μ i) ^ t₁),
          le_max_right ((1 - μ i) ^ t₁) (1 - (1 - μ i) ^ t₁)]
    have hmax_bound : max ((1 - μ i) ^ t₁) (1 - (1 - μ i) ^ t₁) * r i + ε ≤ r i := by
      rw [max_mul_of_nonneg _ _ (hr i).le]
      rcases le_total ((1 - μ i) ^ t₁ * r i) ((1 - (1 - μ i) ^ t₁) * r i) with hle | hle
      · rw [max_eq_right hle]
        have h1 : ε ≤ (r i / 4) *
            (1 - μ i) ^ (1 + Int.toNat ⌈Real.log (rMin r / r i) / Real.log (1 - μ i)⌉) :=
          hε_le.trans (epsThreshold_le_part1 r μ i)
        have h2 : (1 - μ i) ^ (1 + Int.toNat ⌈Real.log (rMin r / r i) / Real.log (1 - μ i)⌉) ≤
            (1 - μ i) ^ t₁ := by
          refine pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ?_
          unfold t₁ pullSteps
          split_ifs with hZb
          · omega
          · push Not at hZb
            refine Nat.add_le_add_left (Int.toNat_le_toNat (Int.ceil_mono ?_)) 1
            have hlog_neg : Real.log (1 - μ i) < 0 := Real.log_neg h1μi_pos h1μi_lt1
            have hnum : Real.log (rMin r / r i) ≤ Real.log (r j / ‖Z₀ j - Z₀ i‖) := by
              refine Real.log_le_log (div_pos (rMin_pos hr) (hr i)) ?_
              rw [div_le_div_iff₀ (hr i) ((hr j).trans hZb)]
              exact mul_le_mul (rMin_le r j) hZ₀_ji (norm_nonneg _) (hr j).le
            rw [← neg_div_neg_eq (Real.log (rMin r / r i)),
              ← neg_div_neg_eq (Real.log (r j / ‖Z₀ j - Z₀ i‖))]
            exact div_le_div_of_nonneg_right (neg_le_neg hnum) (neg_pos.mpr hlog_neg).le
        nlinarith [hr i]
      · rw [max_eq_left hle]
        have h1 : (1 - μ i) ^ t₁ ≤ 1 - μ i :=
          (pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ht1_ge1).trans_eq (pow_one _)
        have h2 : ε ≤ μ i * r i / 2 := hε_le.trans (epsThreshold_le_part2 r μ i)
        have h3 : 0 < μ i * r i := mul_pos (hμ i).1 (hr i)
        nlinarith
    calc ‖Z₁ k - Z₁ i‖
        ≤ ‖(lam₁ k - lam₁ i) • (Z₀ j - Z₀ i)‖ + ‖delta₁ k‖ := by
          rw [hdiff]; exact norm_add_le _ _
      _ ≤ |lam₁ k - lam₁ i| * ‖Z₀ j - Z₀ i‖ + ε := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl hdel_le
      _ ≤ max ((1 - μ i) ^ t₁) (1 - (1 - μ i) ^ t₁) * r i + ε :=
          add_le_add (mul_le_mul habs_le hZ₀_ji (norm_nonneg _) (le_trans hpow_pos.le
            (le_max_left _ _))) le_rfl
      _ ≤ r i := hmax_bound
  · simp only [lam₁, ↓reduceIte, ρ, lambdaStepRate]
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    have h1 : (1 - μ i) ^ t₁ ≤ 1 - μ i :=
      (pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ht1_ge1).trans_eq (pow_one _)
    have h2 : muMin μ ≤ μ i := muMin_le μ i
    have h3 : (1 - muMax μ) ^ pullBound r μ ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr (muMax_lt_one hμ).le)
        (sub_le_self 1 ((muMin_pos hμ).le.trans ((muMin_le μ i₀).trans (le_muMax μ i₀))))
    nlinarith [muMin_pos hμ]
  · simp only [lam₁, ↓reduceIte, ρ, lambdaStepRate]
    have h1 : 0 < 1 - muMax μ := sub_pos.mpr (muMax_lt_one hμ)
    have h2 : 1 - muMax μ ≤ 1 - μ i := sub_le_sub_left (le_muMax μ i) 1
    have h3 : (1 - muMax μ) ^ pullBound r μ ≤ (1 - μ i) ^ pullBound r μ :=
      pow_le_pow_left₀ h1.le h2 _
    have h4 : (1 - μ i) ^ pullBound r μ ≤ (1 - μ i) ^ t₁ :=
      pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ht1_le
    have h5 : muMin μ ≤ 1 := (muMin_le μ i).trans (hμ i).2.le
    have h6 : 0 ≤ (1 - muMax μ) ^ pullBound r μ := pow_nonneg h1.le _
    nlinarith

private lemma lamSpread_le_one_of_mem_Icc {n : ℕ} {A : Finset (Fin n)} {lam : Fin n → ℝ}
    (hlam01 : ∀ k ∈ A, 0 ≤ lam k ∧ lam k ≤ 1) :
    lamSpread A lam ≤ 1 := by
  rw [lamSpread_le_iff lam zero_le_one]
  intro a ha b hb
  rw [abs_le]
  constructor <;> linarith [(hlam01 a ha).1, (hlam01 a ha).2, (hlam01 b hb).1, (hlam01 b hb).2]

private lemma lam_step_diff_bound {li lm lk l'k α β c : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc_α : c ≤ α / 2) (hc_1α : c ≤ 1 - α)
    (hli0 : 0 ≤ li) (hli1 : li ≤ 1) (hlm0 : 0 ≤ lm) (hlm1 : lm ≤ 1)
    (hlk0 : 0 ≤ lk) (hlk1 : lk ≤ 1)
    (hmax_dist : |lk - li| ≤ |lm - li|)
    (hl'k : l'k = (1 - α) * lm + α * li ∨ l'k = (1 - β) * lm + β * li ∨ l'k = lk)
    (hext : (lm ≤ li ∧ lm ≤ lk ∧ li - lm ≤ 1) ∨ (li ≤ lm ∧ lk ≤ lm ∧ lm - li ≤ 1)) :
    |l'k - ((1 - α) * lm + α * li)| ≤ 1 - c := by
  have heq : (1 - α) * lm + α * li = lm + α * (li - lm) := by ring
  rw [heq, abs_le]
  rcases hext with ⟨hmi, hmk, hdiff1⟩ | ⟨him, hkm, hdiff1⟩
  · have habs_mi : |lm - li| = li - lm := by rw [abs_of_nonpos (sub_nonpos.mpr hmi)]; ring
    have hlk_ub : lk ≤ 2 * li - lm := by
      have := (le_abs_self (lk - li)).trans (hmax_dist.trans_eq habs_mi)
      linarith
    have h1 : α * (li - lm) ≤ α := by nlinarith
    have hl'k_lo : lm ≤ l'k := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    have hl'k_hi1 : l'k ≤ 1 := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    have hl'k_hi2 : l'k ≤ 2 * li - lm := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    constructor
    · linarith
    · rcases le_total (li - lm) (1 / 2) with hhalf | hhalf
      · have h2 : (2 - α) * (li - lm) ≤ (2 - α) * (1 / 2) := by nlinarith
        linarith
      · have h2 : α * (1 / 2) ≤ α * (li - lm) := by nlinarith
        linarith
  · have habs_mi : |lm - li| = lm - li := abs_of_nonneg (sub_nonneg.mpr him)
    have hlk_lb : 2 * li - lm ≤ lk := by
      have := (neg_le_abs (lk - li)).trans (hmax_dist.trans_eq habs_mi)
      linarith
    have h1 : α * (lm - li) ≤ α := by nlinarith
    have hl'k_lo0 : 0 ≤ l'k := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    have hl'k_lo2 : 2 * li - lm ≤ l'k := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    have hl'k_hi : l'k ≤ lm := by rcases hl'k with rfl | rfl | rfl <;> nlinarith
    constructor
    · rcases le_total (lm - li) (1 / 2) with hhalf | hhalf
      · have h2 : (2 - α) * (lm - li) ≤ (2 - α) * (1 / 2) := by nlinarith
        linarith
      · have h2 : α * (1 / 2) ≤ α * (lm - li) := by nlinarith
        linarith
    · linarith

private lemma lam_step_mid_bound {L₀ U₀ ρ α li lm : ℝ}
    (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hα_ge : 2 * ρ ≤ α) (hα_le : α ≤ 1 - 2 * ρ)
    (hD0 : 0 < U₀ - L₀)
    (hli_lo : L₀ ≤ li) (hli_hi : li ≤ U₀) (hlm_lo : L₀ ≤ lm) (hlm_hi : lm ≤ U₀)
    (hgap : (7 / 16 : ℝ) * (U₀ - L₀) ≤ |lm - li|) :
    L₀ + ρ ^ 2 * (U₀ - L₀) ≤ (1 - α) * lm + α * li ∧
      (1 - α) * lm + α * li ≤ U₀ - ρ ^ 2 * (U₀ - L₀) := by
  have h78 : ρ ^ 2 ≤ (7 / 8 : ℝ) * ρ := by nlinarith
  constructor
  · by_cases hcase : L₀ + (ρ / 2) * (U₀ - L₀) ≤ li
    · nlinarith
    · push Not at hcase
      have hm_gt : li < lm := by
        by_contra hle_mi
        push Not at hle_mi
        have habs : |lm - li| = li - lm := by rw [abs_of_nonpos (sub_nonpos.mpr hle_mi)]; ring
        nlinarith
      have habs : |lm - li| = lm - li := abs_of_nonneg (sub_nonneg.mpr hm_gt.le)
      have hm_ge : L₀ + (7 / 16 : ℝ) * (U₀ - L₀) ≤ lm := by linarith
      nlinarith
  · by_cases hcase : li ≤ U₀ - (ρ / 2) * (U₀ - L₀)
    · nlinarith
    · push Not at hcase
      have hm_lt : lm < li := by
        by_contra hle_im
        push Not at hle_im
        have habs : |lm - li| = lm - li := abs_of_nonneg (sub_nonneg.mpr hle_im)
        nlinarith
      have habs : |lm - li| = li - lm := by rw [abs_of_nonpos (sub_nonpos.mpr hm_lt.le)]; ring
      have hm_le : lm ≤ U₀ - (7 / 16 : ℝ) * (U₀ - L₀) := by linarith
      nlinarith

private lemma sq_le_half_self_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    x ^ 2 ≤ x / 2 := by nlinarith

private lemma cube_le_sq_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) :
    x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]

private lemma cube_le_eighth_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    x ^ 3 ≤ 1 / 8 := by nlinarith [sq_nonneg x]

private lemma one_round_I_card_lt {n : ℕ} {A : Finset (Fin n)} {i m : Fin n}
    (hiA : i ∈ A) (hmA : m ∈ A) (hmi : m ≠ i)
    {lam : Fin n → ℝ} {ρ α β L₀ U₀ : ℝ}
    (hρ_pos : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hα_ge : 2 * ρ ≤ α) (hα_le : α ≤ 1 - 2 * ρ) (hβ_ge : 2 * ρ ≤ β) (hβ_lt1 : β < 1)
    (hspread_pos : 0 < lamSpread A lam)
    (hhalf_le : lamSpread A lam / 2 ≤ |lam m - lam i|)
    (hm_ext : (∀ l ∈ A, lam m ≤ lam l) ∨ (∀ l ∈ A, lam l ≤ lam m))
    (hLU : ∀ l ∈ A, L₀ ≤ lam l ∧ lam l ≤ U₀)
    (hbig₀ : (1 - ρ ^ 3) * (U₀ - L₀) < lamSpread A lam)
    (hi_lo : L₀ + ρ ^ 2 * (U₀ - L₀) ≤ lam i)
    (hi_hi : lam i ≤ U₀ - ρ ^ 2 * (U₀ - L₀)) :
    let lam' : Fin n → ℝ := fun k ↦
      if k = i then (1 - α) * lam m + α * lam i
      else if k = m then (1 - β) * lam m + β * lam i
      else lam k
    let I := fun f : Fin n → ℝ ↦
      A.filter fun k ↦ L₀ + ρ ^ 3 * (U₀ - L₀) ≤ f k ∧ f k ≤ U₀ - ρ ^ 3 * (U₀ - L₀)
    L₀ + ρ ^ 2 * (U₀ - L₀) ≤ lam' i ∧ lam' i ≤ U₀ - ρ ^ 2 * (U₀ - L₀) ∧
      (I lam).card < (I lam').card := by
  intro lam' I
  have hD₀ : 0 < U₀ - L₀ := by
    have hle : lamSpread A lam ≤ U₀ - L₀ := by
      rw [lamSpread_le_iff lam (by linarith [hLU i hiA])]
      intro a ha b hb
      rw [abs_le]
      constructor <;> linarith [(hLU a ha).1, (hLU a ha).2, (hLU b hb).1, (hLU b hb).2]
    exact hspread_pos.trans_le hle
  have hρ_sq_le : ρ ^ 2 ≤ ρ / 2 := sq_le_half_self_of_le_half hρ_pos.le hρ_half
  have hρ_cu_le_sq : ρ ^ 3 ≤ ρ ^ 2 := cube_le_sq_of_le_half hρ_half
  have hρ_cu_le_eighth : ρ ^ 3 ≤ 1 / 8 := cube_le_eighth_of_le_half hρ_pos.le hρ_half
  have hgap : (7 / 16 : ℝ) * (U₀ - L₀) ≤ |lam m - lam i| := by
    have h1 : (7 / 8 : ℝ) * (U₀ - L₀) ≤ (1 - ρ ^ 3) * (U₀ - L₀) :=
      mul_le_mul_of_nonneg_right (by linarith) hD₀.le
    linarith [h1.trans hbig₀.le]
  have hi_mid' : L₀ + ρ ^ 2 * (U₀ - L₀) ≤ lam' i ∧ lam' i ≤ U₀ - ρ ^ 2 * (U₀ - L₀) := by
    have hlam'i : lam' i = (1 - α) * lam m + α * lam i := by simp [lam']
    rw [hlam'i]
    exact lam_step_mid_bound hρ_pos hρ_half hα_ge hα_le hD₀
      (hLU i hiA).1 (hLU i hiA).2 (hLU m hmA).1 (hLU m hmA).2 hgap
  have hm_not : m ∉ I lam := by
    simp only [I, Finset.mem_filter, not_and]
    intro _ hlo
    rcases hm_ext with hmin | hmax
    · have hle_all : lamSpread A lam ≤ U₀ - lam m := by
        rw [lamSpread_le_iff lam (sub_nonneg.mpr (hLU m hmA).2)]
        intro a ha b hb; rw [abs_le]
        constructor <;> linarith [hmin a ha, (hLU a ha).2, hmin b hb, (hLU b hb).2]
      linarith
    · have hle_all : lamSpread A lam ≤ lam m - L₀ := by
        rw [lamSpread_le_iff lam (sub_nonneg.mpr (hLU m hmA).1)]
        intro a ha b hb; rw [abs_le]
        constructor <;> linarith [hmax a ha, (hLU a ha).1, hmax b hb, (hLU b hb).1]
      linarith
  have hsub : I lam ⊆ I lam' := by
    intro k hk
    simp only [I, Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    by_cases hki : k = i
    · rw [hki]
      constructor <;> nlinarith [hi_mid'.1, hi_mid'.2]
    · have hkm : k ≠ m := fun h_eq ↦ hm_not (by simp only [I, Finset.mem_filter]; exact h_eq ▸ hk)
      have hlam'k : lam' k = lam k := by simp [lam', hki, hkm]
      rw [hlam'k]
      exact hk.2
  have hm_in : m ∈ I lam' := by
    simp only [I, Finset.mem_filter]
    refine ⟨hmA, ?_⟩
    have hlam'm : lam' m = (1 - β) * lam m + β * lam i := by simp [lam', hmi]
    rw [hlam'm]
    have hρ3_β : ρ ^ 3 ≤ β * ρ ^ 2 := by nlinarith [sq_nonneg ρ]
    have h1 : ρ ^ 3 * (U₀ - L₀) ≤ β * (ρ ^ 2 * (U₀ - L₀)) := by
      have := mul_le_mul_of_nonneg_right hρ3_β hD₀.le
      linarith
    have hβ_pos : 0 < β := by linarith
    have h1β_nonneg : 0 ≤ 1 - β := sub_nonneg.mpr hβ_lt1.le
    constructor
    · have hlo1 : (1 - β) * L₀ ≤ (1 - β) * lam m :=
        mul_le_mul_of_nonneg_left (hLU m hmA).1 h1β_nonneg
      have hlo2 : β * (L₀ + ρ ^ 2 * (U₀ - L₀)) ≤ β * lam i :=
        mul_le_mul_of_nonneg_left hi_lo hβ_pos.le
      linarith
    · have hhi1 : (1 - β) * lam m ≤ (1 - β) * U₀ :=
        mul_le_mul_of_nonneg_left (hLU m hmA).2 h1β_nonneg
      have hhi2 : β * lam i ≤ β * (U₀ - ρ ^ 2 * (U₀ - L₀)) :=
        mul_le_mul_of_nonneg_left hi_hi hβ_pos.le
      linarith
  exact ⟨hi_mid'.1, hi_mid'.2, Finset.card_lt_card ⟨hsub, fun hle ↦ hm_not (hle hm_in)⟩⟩

theorem one_round_step {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ epsThreshold r μ)
    {A : Finset (Fin n)} {i : Fin n} (hiA : i ∈ A)
    {x₀ v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ ≤ r i)
    {Z : OpinionState n d} {lam : Fin n → ℝ} {delta : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdec : ValidDecomp A ε x₀ v₀ Z lam delta)
    (hclose : ∀ k ∈ A, ‖Z k - Z i‖ ≤ r i)
    (hbig : (rMin r - 2 * ε) / r i < lamSpread A lam) :
    let ρ := lambdaStepRate r μ
    ∃ (t_next : ℕ) (v_round : ℕ → AgentPair n)
      (lam' : Fin n → ℝ) (delta' : Fin n → EuclideanSpace ℝ (Fin d)),
      1 ≤ t_next ∧ t_next ≤ pullBound r μ ∧
      (∀ s < t_next, ∀ k, memPair k (v_round s) → k ∈ A) ∧
      ValidDecomp A ε x₀ v₀ (dwControlTraj r μ v_round Z t_next) lam' delta' ∧
      (∀ k ∈ A,
        ‖dwControlTraj r μ v_round Z t_next k - dwControlTraj r μ v_round Z t_next i‖ ≤ r i) ∧
      (∀ k ∈ A, ∃ a ∈ A, ∃ b ∈ A, lam a ≤ lam' k ∧ lam' k ≤ lam b) ∧
      (∀ {L₀ U₀ : ℝ}, (∀ l ∈ A, L₀ ≤ lam l ∧ lam l ≤ U₀) →
        (1 - ρ ^ 3) * (U₀ - L₀) < lamSpread A lam →
        L₀ + ρ ^ 2 * (U₀ - L₀) ≤ lam i → lam i ≤ U₀ - ρ ^ 2 * (U₀ - L₀) →
        let I := fun f : Fin n → ℝ ↦
          A.filter fun k ↦ L₀ + ρ ^ 3 * (U₀ - L₀) ≤ f k ∧ f k ≤ U₀ - ρ ^ 3 * (U₀ - L₀)
        L₀ + ρ ^ 2 * (U₀ - L₀) ≤ lam' i ∧ lam' i ≤ U₀ - ρ ^ 2 * (U₀ - L₀) ∧
          (I lam).card < (I lam').card) := by
  intro ρ
  have hA_ne : A.Nonempty := ⟨i, hiA⟩
  obtain ⟨m, hmA, hm_max⟩ := Finset.exists_max_image A (fun k ↦ |lam k - lam i|) hA_ne
  have hspread_pos : 0 < lamSpread A lam := by
    have hq : 0 < rMin r - 2 * ε := by linarith [eps_le_quarter_rMin hr hμ hε_le]
    exact lt_trans (div_pos hq (hr i)) hbig
  have hhalf_le : lamSpread A lam / 2 ≤ |lam m - lam i| := by
    have hle : lamSpread A lam ≤ 2 * |lam m - lam i| := by
      rw [lamSpread_le_iff lam (mul_nonneg (by norm_num) (abs_nonneg _))]
      intro k hk l hl
      calc |lam k - lam l| ≤ |lam k - lam i| + |lam l - lam i| := by
            simpa [abs_sub_comm (lam i)] using abs_sub_le (lam k) (lam i) (lam l)
        _ ≤ |lam m - lam i| + |lam m - lam i| := add_le_add (hm_max k hk) (hm_max l hl)
        _ = 2 * |lam m - lam i| := by ring
    linarith
  have hmi : m ≠ i := by
    intro h_eq
    subst h_eq
    simp only [sub_self, abs_zero] at hhalf_le
    linarith
  have hm_ext : (∀ l ∈ A, lam m ≤ lam l) ∨ (∀ l ∈ A, lam l ≤ lam m) := by
    rcases le_total (lam m) (lam i) with hle | hge
    · left
      intro l hl
      have h1 : lam i - lam l ≤ |lam m - lam i| := by
        calc lam i - lam l ≤ |lam i - lam l| := le_abs_self _
          _ = |lam l - lam i| := abs_sub_comm _ _
          _ ≤ |lam m - lam i| := hm_max l hl
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h1
      linarith
    · right
      intro l hl
      have h1 : lam l - lam i ≤ |lam m - lam i| := (le_abs_self _).trans (hm_max l hl)
      rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h1
      linarith
  let t_next := pullSteps r μ i m Z
  let v_round : ℕ → AgentPair n := fun _ ↦ unorderedPair i m hmi.symm
  let Z' := dwControlTraj r μ v_round Z t_next
  obtain ⟨hZ'i, hZ'm, hZ'other⟩ := pull_toward_spec hr hμ hmi.symm (hclose m hmA)
  let α : ℝ := (1 - μ i) ^ t_next
  let β : ℝ := μ m * (1 - μ i) ^ (t_next - 1)
  let lam' : Fin n → ℝ := fun k ↦
    if k = i then (1 - α) * lam m + α * lam i
    else if k = m then (1 - β) * lam m + β * lam i
    else lam k
  let delta' : Fin n → EuclideanSpace ℝ (Fin d) := fun k ↦
    if k = i then (1 - α) • delta m + α • delta i
    else if k = m then (1 - β) • delta m + β • delta i
    else delta k
  have ht1 : 1 ≤ t_next := pullSteps_ge_one r μ i m Z
  have ht_le : t_next ≤ pullBound r μ := pullSteps_le_pullBound hr hμ (hclose m hmA)
  have h1μi_pos : 0 < 1 - μ i := sub_pos.mpr (hμ i).2
  have h1μi_lt1 : 1 - μ i < 1 := sub_lt_self 1 (hμ i).1
  have hα_pos : 0 < α := pow_pos h1μi_pos t_next
  have hα_lt1 : α < 1 := pow_lt_one₀ h1μi_pos.le h1μi_lt1 (by omega)
  have hβ_pos : 0 < β := mul_pos (hμ m).1 (pow_pos h1μi_pos _)
  have hβ_lt1 : β < 1 := by
    have : (1 - μ i) ^ (t_next - 1) ≤ 1 := pow_le_one₀ h1μi_pos.le h1μi_lt1.le
    nlinarith [(hμ m).1, (hμ m).2]
  have hρ_pos : 0 < ρ := lambdaStepRate_pos hμ
  have hρ_half : ρ ≤ 1 / 2 := lambdaStepRate_le_half hμ
  have hα_ge : 2 * ρ ≤ α := by
    have h1 : 0 < 1 - muMax μ := sub_pos.mpr (muMax_lt_one hμ)
    have h2 : (1 - muMax μ) ^ pullBound r μ ≤ α :=
      (pow_le_pow_left₀ h1.le (sub_le_sub_left (le_muMax μ i) 1) _).trans
        (pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ht_le)
    have h3 : muMin μ ≤ 1 := (muMin_le μ i).trans (hμ i).2.le
    unfold ρ lambdaStepRate
    nlinarith [pow_nonneg h1.le (pullBound r μ)]
  have hα_le : α ≤ 1 - 2 * ρ := by
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    have h1 : α ≤ 1 - μ i :=
      (pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ht1).trans_eq (pow_one _)
    have h2 : muMin μ ≤ μ i := muMin_le μ i
    have h3 : (1 - muMax μ) ^ pullBound r μ ≤ 1 :=
      pow_le_one₀ (sub_nonneg.mpr (muMax_lt_one hμ).le)
        (sub_le_self 1 ((muMin_pos hμ).le.trans ((muMin_le μ i₀).trans (le_muMax μ i₀))))
    unfold ρ lambdaStepRate
    nlinarith [muMin_pos hμ]
  have hβ_ge : 2 * ρ ≤ β := by
    have h1 : 0 < 1 - muMax μ := sub_pos.mpr (muMax_lt_one hμ)
    have h2 : (1 - muMax μ) ^ pullBound r μ ≤ (1 - μ i) ^ (t_next - 1) :=
      (pow_le_pow_left₀ h1.le (sub_le_sub_left (le_muMax μ i) 1) _).trans
        (pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le (by omega))
    have h3 : muMin μ * (1 - muMax μ) ^ pullBound r μ ≤ μ m * (1 - μ i) ^ (t_next - 1) :=
      mul_le_mul (muMin_le μ m) h2 (pow_nonneg h1.le _) (hμ m).1.le
    unfold ρ lambdaStepRate β
    linarith
  obtain ⟨hrep, hdel, hlam01⟩ := hdec
  have hdec' : ValidDecomp A ε x₀ v₀ Z' lam' delta' := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      by_cases hki : k = i
      · rw [hki]
        simp only [lam', delta', ↓reduceIte]
        dsimp only [Z', v_round]
        rw [hZ'i]
        have hi_rep := hrep i hiA
        have hm_rep := hrep m hmA
        calc (1 - α) • Z m + α • Z i - x₀
            = (1 - α) • (Z m - x₀) + α • (Z i - x₀) := by module
          _ = (1 - α) • (lam m • v₀ + delta m) + α • (lam i • v₀ + delta i) := by
              rw [hm_rep, hi_rep]
          _ = ((1 - α) * lam m + α * lam i) • v₀ + ((1 - α) • delta m + α • delta i) := by module
      · by_cases hkm : k = m
        · rw [hkm]
          simp only [lam', delta', hmi, ↓reduceIte]
          dsimp only [Z', v_round]
          rw [hZ'm]
          have hi_rep := hrep i hiA
          have hm_rep := hrep m hmA
          calc (1 - β) • Z m + β • Z i - x₀
              = (1 - β) • (Z m - x₀) + β • (Z i - x₀) := by module
            _ = (1 - β) • (lam m • v₀ + delta m) + β • (lam i • v₀ + delta i) := by
                rw [hm_rep, hi_rep]
            _ = ((1 - β) * lam m + β * lam i) • v₀ + ((1 - β) • delta m + β • delta i) := by
                module
        · simp only [lam', delta', hki, hkm, ↓reduceIte]
          dsimp only [Z', v_round]
          rw [hZ'other k hki hkm]
          exact hrep k hk
    · intro k hk
      simp only [delta']
      split_ifs with hki hkm
      · calc ‖(1 - α) • delta m + α • delta i‖
            ≤ ‖(1 - α) • delta m‖ + ‖α • delta i‖ := norm_add_le _ _
          _ = (1 - α) * ‖delta m‖ + α * ‖delta i‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hα_pos.le]
          _ ≤ (1 - α) * ε + α * ε := by
              refine add_le_add (mul_le_mul_of_nonneg_left (hdel m hmA) (by linarith))
                (mul_le_mul_of_nonneg_left (hdel i hiA) hα_pos.le)
          _ = ε := by ring
      · calc ‖(1 - β) • delta m + β • delta i‖
            ≤ ‖(1 - β) • delta m‖ + ‖β • delta i‖ := norm_add_le _ _
          _ = (1 - β) * ‖delta m‖ + β * ‖delta i‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hβ_pos.le]
          _ ≤ (1 - β) * ε + β * ε := by
              refine add_le_add (mul_le_mul_of_nonneg_left (hdel m hmA) (by linarith))
                (mul_le_mul_of_nonneg_left (hdel i hiA) hβ_pos.le)
          _ = ε := by ring
      · exact hdel k hk
    · intro k hk
      simp only [lam']
      split_ifs with hki hkm
      · exact ⟨by nlinarith [(hlam01 m hmA).1, (hlam01 i hiA).1],
          by nlinarith [(hlam01 m hmA).2, (hlam01 i hiA).2]⟩
      · exact ⟨by nlinarith [(hlam01 m hmA).1, (hlam01 i hiA).1],
          by nlinarith [(hlam01 m hmA).2, (hlam01 i hiA).2]⟩
      · exact hlam01 k hk
  refine ⟨t_next, v_round, lam', delta', ht1, ht_le, ?_, hdec', ?_, ?_, ?_⟩
  · intro s _ k hk
    simp only [v_round, memPair_unorderedPair] at hk
    rcases hk with rfl | rfl <;> assumption
  · intro k hk
    obtain ⟨hrep', hdel', _⟩ := hdec'
    have hdiff : Z' k - Z' i = (lam' k - lam' i) • v₀ + (delta' k - delta' i) := by
      calc Z' k - Z' i = (Z' k - x₀) - (Z' i - x₀) := by abel
        _ = (lam' k • v₀ + delta' k) - (lam' i • v₀ + delta' i) := by
            rw [hrep' k hk, hrep' i hiA]
        _ = (lam' k - lam' i) • v₀ + (delta' k - delta' i) := by module
    have hlam_diff : |lam' k - lam' i| ≤ 1 - 2 * ε / r i := by
      have hα_eps : 2 * ε / r i ≤ α / 2 := by
        have h1 : ε ≤ (r i / 4) *
            (1 - μ i) ^ (1 + Int.toNat ⌈Real.log (rMin r / r i) / Real.log (1 - μ i)⌉) :=
          hε_le.trans (epsThreshold_le_part1 r μ i)
        have h2 :
            (1 - μ i) ^ (1 + Int.toNat ⌈Real.log (rMin r / r i) / Real.log (1 - μ i)⌉) ≤ α := by
          refine pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ?_
          unfold t_next pullSteps
          split_ifs with hZb
          · omega
          · push Not at hZb
            refine Nat.add_le_add_left (Int.toNat_le_toNat (Int.ceil_mono ?_)) 1
            have hlog_neg : Real.log (1 - μ i) < 0 := Real.log_neg h1μi_pos h1μi_lt1
            have hnum : Real.log (rMin r / r i) ≤ Real.log (r m / ‖Z m - Z i‖) := by
              refine Real.log_le_log (div_pos (rMin_pos hr) (hr i)) ?_
              rw [div_le_div_iff₀ (hr i) ((hr m).trans hZb)]
              exact mul_le_mul (rMin_le r m) (hclose m hmA) (norm_nonneg _) (hr m).le
            rw [← neg_div_neg_eq (Real.log (rMin r / r i)),
              ← neg_div_neg_eq (Real.log (r m / ‖Z m - Z i‖))]
            exact div_le_div_of_nonneg_right (neg_le_neg hnum) (neg_pos.mpr hlog_neg).le
        rw [div_le_iff₀ (hr i)]
        nlinarith [hr i]
      have h1α_eps : 2 * ε / r i ≤ 1 - α := by
        have h1 : ε ≤ μ i * r i / 2 := hε_le.trans (epsThreshold_le_part2 r μ i)
        have h2 : α ≤ 1 - μ i :=
          (pow_le_pow_of_le_one h1μi_pos.le h1μi_lt1.le ht1).trans_eq (pow_one _)
        rw [div_le_iff₀ (hr i)]
        nlinarith [hr i]
      have hspread_le1 : lamSpread A lam ≤ 1 := lamSpread_le_one_of_mem_Icc hlam01
      have hlam'i : lam' i = (1 - α) * lam m + α * lam i := by simp [lam']
      rw [hlam'i]
      refine lam_step_diff_bound hα_pos hα_lt1 hβ_pos hβ_lt1 hα_eps h1α_eps
        (hlam01 i hiA).1 (hlam01 i hiA).2 (hlam01 m hmA).1 (hlam01 m hmA).2
        (hlam01 k hk).1 (hlam01 k hk).2 (hm_max k hk) ?_ ?_
      · simp only [lam']
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rcases hm_ext with hmin | hmax
        · exact Or.inl ⟨hmin i hiA, hmin k hk,
            (le_abs_self _).trans ((abs_sub_le_lamSpread lam hiA hmA).trans hspread_le1)⟩
        · exact Or.inr ⟨hmax i hiA, hmax k hk,
            (le_abs_self _).trans ((abs_sub_le_lamSpread lam hmA hiA).trans hspread_le1)⟩
    calc ‖Z' k - Z' i‖
        ≤ ‖(lam' k - lam' i) • v₀‖ + ‖delta' k - delta' i‖ := by rw [hdiff]; exact norm_add_le _ _
      _ ≤ |lam' k - lam' i| * ‖v₀‖ + (‖delta' k‖ + ‖delta' i‖) := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add le_rfl (norm_sub_le _ _)
      _ ≤ (1 - 2 * ε / r i) * r i + (ε + ε) :=
          add_le_add (mul_le_mul hlam_diff hv₀ (norm_nonneg _) ((abs_nonneg _).trans hlam_diff))
            (add_le_add (hdel' k hk) (hdel' i hiA))
      _ = r i := by field_simp [(hr i).ne']; ring
  · intro k hk
    obtain ⟨L, hLA, hL⟩ := Finset.exists_min_image A lam hA_ne
    obtain ⟨U, hUA, hU⟩ := Finset.exists_max_image A lam hA_ne
    refine ⟨L, hLA, U, hUA, ?_, ?_⟩
    · simp only [lam']
      split_ifs <;> nlinarith [hL m hmA, hL i hiA, hL k hk]
    · simp only [lam']
      split_ifs <;> nlinarith [hU m hmA, hU i hiA, hU k hk]
  · intro L₀ U₀ hLU hbig₀ hi_lo hi_hi
    exact one_round_I_card_lt hiA hmA hmi hρ_pos hρ_half hα_ge hα_le hβ_ge hβ_lt1
      hspread_pos hhalf_le hm_ext hLU hbig₀ hi_lo hi_hi

theorem macro_phase_step {n d : ℕ} [NeZero n] {r μ : Fin n → ℝ}
    (hr : ValidConfidence r) (hμ : ValidWeights μ) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ epsThreshold r μ)
    {A : Finset (Fin n)} {i : Fin n} (hiA : i ∈ A) (e₀ : AgentPair n)
    {x₀ v₀ : EuclideanSpace ℝ (Fin d)} (hv₀ : ‖v₀‖ ≤ r i)
    {Z : OpinionState n d} {lam : Fin n → ℝ} {delta : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdec : ValidDecomp A ε x₀ v₀ Z lam delta)
    (hclose : ∀ k ∈ A, ‖Z k - Z i‖ ≤ r i)
    {L₀ U₀ : ℝ} (hLU : ∀ l ∈ A, L₀ ≤ lam l ∧ lam l ≤ U₀)
    (hi_lo : L₀ + lambdaStepRate r μ ^ 2 * (U₀ - L₀) ≤ lam i)
    (hi_hi : lam i ≤ U₀ - lambdaStepRate r μ ^ 2 * (U₀ - L₀)) :
    let ρ := lambdaStepRate r μ
    ∃ (T_p : ℕ) (v_p : ℕ → AgentPair n)
      (lam' : Fin n → ℝ) (delta' : Fin n → EuclideanSpace ℝ (Fin d)),
      T_p ≤ n * pullBound r μ ∧
      (∀ s < T_p, ∀ k, memPair k (v_p s) → k ∈ A) ∧
      ValidDecomp A ε x₀ v₀ (dwControlTraj r μ v_p Z T_p) lam' delta' ∧
      (∀ k ∈ A, ‖dwControlTraj r μ v_p Z T_p k - dwControlTraj r μ v_p Z T_p i‖ ≤ r i) ∧
      (∀ l ∈ A, L₀ ≤ lam' l ∧ lam' l ≤ U₀) ∧
      L₀ + ρ ^ 2 * (U₀ - L₀) ≤ lam' i ∧ lam' i ≤ U₀ - ρ ^ 2 * (U₀ - L₀) ∧
      (lamSpread A lam' ≤ (rMin r - 2 * ε) / r i ∨
        lamSpread A lam' ≤ (1 - ρ ^ 3) * (U₀ - L₀)) := by
  intro ρ
  have hρ_pos : 0 < ρ := lambdaStepRate_pos hμ
  have hρ_half : ρ ≤ 1 / 2 := lambdaStepRate_le_half hμ
  have hD₀_nonneg : 0 ≤ U₀ - L₀ := by linarith [hLU i hiA]
  have hi_sq_lo : L₀ + ρ ^ 2 * (U₀ - L₀) ≤ lam i := hi_lo
  have hi_sq_hi : lam i ≤ U₀ - ρ ^ 2 * (U₀ - L₀) := hi_hi
  let I := fun f : Fin n → ℝ ↦
    A.filter fun k ↦ L₀ + ρ ^ 3 * (U₀ - L₀) ≤ f k ∧ f k ≤ U₀ - ρ ^ 3 * (U₀ - L₀)
  have h_ind : ∀ m : ℕ, ∃ (T_p : ℕ) (v_p : ℕ → AgentPair n)
      (lam' : Fin n → ℝ) (delta' : Fin n → EuclideanSpace ℝ (Fin d)),
      T_p ≤ m * pullBound r μ ∧
      (∀ s < T_p, ∀ k, memPair k (v_p s) → k ∈ A) ∧
      ValidDecomp A ε x₀ v₀ (dwControlTraj r μ v_p Z T_p) lam' delta' ∧
      (∀ k ∈ A, ‖dwControlTraj r μ v_p Z T_p k - dwControlTraj r μ v_p Z T_p i‖ ≤ r i) ∧
      (∀ l ∈ A, L₀ ≤ lam' l ∧ lam' l ≤ U₀) ∧
      L₀ + ρ ^ 2 * (U₀ - L₀) ≤ lam' i ∧ lam' i ≤ U₀ - ρ ^ 2 * (U₀ - L₀) ∧
      (lamSpread A lam' ≤ (rMin r - 2 * ε) / r i ∨
        lamSpread A lam' ≤ (1 - ρ ^ 3) * (U₀ - L₀) ∨
        m ≤ (I lam').card) := by
    intro m
    induction m with
    | zero =>
      exact ⟨0, fun _ ↦ e₀, lam, delta, Nat.zero_le _,
        fun s hs ↦ absurd hs (Nat.not_lt_zero s), hdec, hclose, hLU, hi_sq_lo, hi_sq_hi,
        Or.inr (Or.inr (Nat.zero_le _))⟩
    | succ m ih =>
      obtain ⟨T₁, v₁, lam₁, delta₁, hT₁, hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, hstat⟩ := ih
      rcases hstat with hdone | hshrink | hcard
      · exact ⟨T₁, v₁, lam₁, delta₁, hT₁.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)),
          hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, Or.inl hdone⟩
      · exact ⟨T₁, v₁, lam₁, delta₁, hT₁.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)),
          hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, Or.inr (Or.inl hshrink)⟩
      · by_cases hdone : lamSpread A lam₁ ≤ (rMin r - 2 * ε) / r i
        · exact ⟨T₁, v₁, lam₁, delta₁, hT₁.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)),
            hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, Or.inl hdone⟩
        · by_cases hshrink : lamSpread A lam₁ ≤ (1 - ρ ^ 3) * (U₀ - L₀)
          · exact ⟨T₁, v₁, lam₁, delta₁, hT₁.trans (Nat.mul_le_mul_right _ (Nat.le_succ m)),
              hv₁, hdec₁, hclose₁, hLU₁, hi₁_lo, hi₁_hi, Or.inr (Or.inl hshrink)⟩
          · push Not at hdone hshrink
            obtain ⟨t₂, v₂, lam₂, delta₂, _, ht₂, hv₂, hdec₂, hclose₂, hLU₂_ex, hI_step⟩ :=
              one_round_step hr hμ hε_pos hε_le hiA hv₀ hdec₁ hclose₁ hdone
            obtain ⟨hi₂_lo, hi₂_hi, hcard_lt⟩ := hI_step hLU₁ hshrink hi₁_lo hi₁_hi
            refine ⟨T₁ + t₂, spliceCtrl T₁ v₁ v₂, lam₂, delta₂, ?_, ?_, ?_, ?_, ?_,
              hi₂_lo, hi₂_hi, ?_⟩
            · calc T₁ + t₂ ≤ m * pullBound r μ + pullBound r μ := Nat.add_le_add hT₁ ht₂
                _ = (m + 1) * pullBound r μ := by ring
            · intro s hs k hk
              simp only [spliceCtrl] at hk
              split_ifs at hk with hsT
              · exact hv₁ s hsT k hk
              · exact hv₂ (s - T₁) (by omega) k hk
            · rw [dwControlTraj_spliceCtrl_add]; exact hdec₂
            · intro k hk; rw [dwControlTraj_spliceCtrl_add]; exact hclose₂ k hk
            · intro l hl
              obtain ⟨a, ha, b, hb, ha_le, hb_le⟩ := hLU₂_ex l hl
              exact ⟨(hLU₁ a ha).1.trans ha_le, hb_le.trans (hLU₁ b hb).2⟩
            · exact Or.inr (Or.inr (Nat.succ_le_of_lt (hcard.trans_lt hcard_lt)))
  obtain ⟨T_p, v_p, lam', delta', hTp, hvp, hdecp, hclosep, hLUp, hip_lo, hip_hi, hstat⟩ := h_ind n
  refine ⟨T_p, v_p, lam', delta', hTp, hvp, hdecp, hclosep, hLUp, hip_lo, hip_hi, ?_⟩
  rcases hstat with hdone | hshrink | hcard
  · exact Or.inl hdone
  · exact Or.inr hshrink
  · have hAn : A.card ≤ n := by simpa using Finset.card_le_univ A
    have hsub : I lam' ⊆ A := Finset.filter_subset _ _
    have hle : (I lam').card ≤ n := (Finset.card_le_card hsub).trans hAn
    have hAll : ∀ k ∈ A, k ∈ I lam' := by
      have heq : I lam' = A := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro k hk; rwa [heq]
    have h1_2ρ3 : 0 ≤ 1 - 2 * ρ ^ 3 := by nlinarith
    have hspread_bound : lamSpread A lam' ≤ (1 - ρ ^ 3) * (U₀ - L₀) := by
      calc lamSpread A lam' ≤ (1 - 2 * ρ ^ 3) * (U₀ - L₀) := by
            rw [lamSpread_le_iff lam' (mul_nonneg h1_2ρ3 hD₀_nonneg)]
            intro a ha b hb
            have haI := hAll a ha
            have hbI := hAll b hb
            simp only [I, Finset.mem_filter] at haI hbI
            rw [abs_le]
            constructor <;> nlinarith
        _ ≤ (1 - ρ ^ 3) * (U₀ - L₀) := mul_le_mul_of_nonneg_right (by nlinarith) hD₀_nonneg
    exact Or.inr hspread_bound

/-! ### 4. Greedy diameter contraction (Step 6) -/

/-- Unordered pair attaining the maximal Euclidean distance $\max_{a, b \in A} \|Z_a - Z_b\|$
within subset `A` (returning `fallback` if `A` is empty or has diameter `0`). -/
@[expose] noncomputable def maxDistPair {n d : ℕ} (A : Finset (Fin n)) (Z : OpinionState n d)
    (fallback : AgentPair n) : AgentPair n :=
  if h : (A ×ˢ A).Nonempty then
    let p := ((A ×ˢ A).exists_max_image (fun q : Fin n × Fin n ↦ ‖Z q.1 - Z q.2‖) h).choose
    if hp : p.1 ≠ p.2 then unorderedPair p.1 p.2 hp else fallback
  else fallback

lemma maxDistPair_def {n d : ℕ} (A : Finset (Fin n)) (Z : OpinionState n d)
    (fallback : AgentPair n) :
    maxDistPair A Z fallback =
      if h : (A ×ˢ A).Nonempty then
        let p := ((A ×ˢ A).exists_max_image (fun q : Fin n × Fin n ↦ ‖Z q.1 - Z q.2‖) h).choose
        if hp : p.1 ≠ p.2 then unorderedPair p.1 p.2 hp else fallback
      else fallback :=
  rfl

/-- Trajectory generated by repeatedly updating a maximal-distance pair `maxDistPair A · fallback`
within subset `A` (Step 6). -/
@[expose] noncomputable def greedyState {n d : ℕ} (A : Finset (Fin n)) (r μ : Fin n → ℝ)
    (fallback : AgentPair n) (Z₀ : OpinionState n d) : ℕ → OpinionState n d
  | 0 => Z₀
  | s + 1 =>
    let Zs := greedyState A r μ fallback Z₀ s
    dwStep r μ (maxDistPair A Zs fallback) Zs

/-- Greedy control sequence selecting `maxDistPair` along `greedyState` for Step 6. -/
@[expose] noncomputable def greedyCtrl {n d : ℕ} (A : Finset (Fin n)) (r μ : Fin n → ℝ)
    (fallback : AgentPair n) (Z₀ : OpinionState n d) (s : ℕ) : AgentPair n :=
  maxDistPair A (greedyState A r μ fallback Z₀ s) fallback

lemma greedyCtrl_def {n d : ℕ} (A : Finset (Fin n)) (r μ : Fin n → ℝ)
    (fallback : AgentPair n) (Z₀ : OpinionState n d) (s : ℕ) :
    greedyCtrl A r μ fallback Z₀ s = maxDistPair A (greedyState A r μ fallback Z₀ s) fallback :=
  rfl

lemma dwControlTraj_greedyCtrl {n d : ℕ} (A : Finset (Fin n)) (r μ : Fin n → ℝ)
    (fallback : AgentPair n) (Z₀ : OpinionState n d) (s : ℕ) :
    dwControlTraj r μ (greedyCtrl A r μ fallback Z₀) Z₀ s =
      greedyState A r μ fallback Z₀ s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [dwControlTraj_succ, greedyCtrl, greedyState, ih]

end Papers.arxiv_2409_01593
