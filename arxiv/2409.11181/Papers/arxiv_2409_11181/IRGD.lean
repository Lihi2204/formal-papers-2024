/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhou, Kangkang Deng, Hongxia Wang,
   Zheng Peng, "Inexact Riemannian Gradient Descent Method for Nonconvex Optimization",
   arXiv:2409.11181, https://arxiv.org/abs/2409.11181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_11181/README.md.
-/

public import Papers.arxiv_2409_11181.Basic

/-!
# Convergence Analysis of Unnormalized Inexact Riemannian Gradient Descent (`IRGD`)

This module formalizes the convergence theory for the unnormalized Inexact Riemannian Gradient
Descent (`IRGD`) algorithm `x_{k+1} = R_{x_k}(-t_k g_k)` with `‖g_k - grad f(x_k)‖ ≤ ε_k`:

1. **Descent lemma** (`irgd_descent_lemma`): under `L`-retraction smoothness, diminishing stepsizes
   `t_k → 0`, and `limsup ε_k < 2`, there exist `c₁ > 0`, `c₂ ∈ (0, 1)`, and `K : ℕ` such that
   `f(R_{x_k}(-t_k g_k)) ≤ f(x_k) - c₁ t_k ‖grad f(x_k)‖² + c₂ t_k ε_k` for all `k ≥ K`.
2. **Gradient and value convergence** (`irgd_convergence`): adding lower boundedness of
   `k ↦ f(x_k)`, individual retraction Lipschitzness along an isometric vector transport `T`,
   non-summability `¬ Summable t`, and `Summable (t * ε)`, we obtain `‖grad f(x_k)‖ → 0`,
   stationarity of every cluster point `xbar`, and convergence `f(x_k) → f(xbar)`.
3. **Iterate convergence under Riemannian KL** (`irgd_convergence_iterates` and
   `irgd_convergence_iterates_globalMin`): assuming in addition the retraction distance bound
   `dist (R_x η) x ≤ κ ‖η‖`, a local Riemannian Kurdyka–Łojasiewicz inequality at a cluster
   point `xbar` with quasi-additive desingularizer `φ`, summability of
   `t_k / φ'(∑_{i=k}^∞ t_i ε_i)`, and `f(xbar) < f(x_k)` eventually (or global minimality of
   `xbar`), Attouch–Bolte inductive ball-trapping yields `x_k → xbar` without boundedness or
   completeness assumptions on `M`.

## Main declarations

* `Papers.arxiv_2409_11181.irgd_descent_lemma`: descent inequality for `IRGD`.
* `Papers.arxiv_2409_11181.irgd_convergence`: gradient convergence to zero, stationarity of
  cluster points, and objective value convergence.
* `Papers.arxiv_2409_11181.irgd_convergence_iterates`: whole-sequence iterate convergence to a
  cluster point satisfying a local quasi-additive Riemannian KL property.
* `Papers.arxiv_2409_11181.irgd_convergence_iterates_globalMin`: dichotomy corollary at a global
  minimizer (either `f(x_k) = f(xbar)` for some `k`, or `x_k → xbar`).

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2409.11181`), Section 3.1:
* Lemma `\ref{descent lemma}`: `irgd_descent_lemma`.
* Theorem `\ref{convergence Alg-RGD}`: `irgd_convergence`.
* Theorem `\ref{convergence iterates}`: `irgd_convergence_iterates` and
  `irgd_convergence_iterates_globalMin` (with the intended tail summand `t_i \epsilon_i` as used
  in the source proof, formalized directly at a single cluster point via Attouch–Bolte ball
  trapping without requiring precompactness or completeness).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Set TauCeti TauCeti.Manifold VariationalAnalysis
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2409_11181

/-! ### 1. Private analytical helpers -/

private lemma mapClusterPt_comp_continuous {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {x : ℕ → α} {xbar : α} {h : α → β} (hh : Continuous h)
    (hx : MapClusterPt xbar atTop x) :
    MapClusterPt (h xbar) atTop (fun k ↦ h (x k)) := by
  have hle : Filter.map h (𝓝 xbar ⊓ Filter.map x atTop) ≤
      𝓝 (h xbar) ⊓ Filter.map (fun k ↦ h (x k)) atTop := by
    refine le_inf ((hh.continuousAt.tendsto).comp inf_le_left) ?_
    exact (Filter.map_mono inf_le_right).trans_eq Filter.map_map
  have : (Filter.map h (𝓝 xbar ⊓ Filter.map x atTop)).NeBot := hx.neBot.map h
  exact ⟨(neBot_of_le hle).ne⟩

private lemma eq_of_tendsto_of_mapClusterPt {α : Type*} [TopologicalSpace α] [T2Space α]
    {u : ℕ → α} {a l : α} (hu : Tendsto u atTop (𝓝 l)) (ha : MapClusterPt a atTop u) :
    a = l := by
  have hle : 𝓝 a ⊓ Filter.map u atTop ≤ 𝓝 a ⊓ 𝓝 l := inf_le_inf_left _ hu
  have : (𝓝 a ⊓ Filter.map u atTop).NeBot := ha.neBot
  exact eq_of_nhds_neBot (neBot_of_le hle)

private lemma tendsto_of_antitone_from_bddBelow {v : ℕ → ℝ} {K : ℕ}
    (hant : ∀ k ≥ K, v (k + 1) ≤ v k) (hbdd : BddBelow (Set.range v)) :
    ∃ l : ℝ, Tendsto v atTop (𝓝 l) := by
  let w : ℕ → ℝ := fun n ↦ v (K + n)
  have hw_ant : Antitone w := antitone_nat_of_succ_le fun n ↦ hant (K + n) (Nat.le_add_right K n)
  have hw_bdd : BddBelow (Set.range w) := by
    obtain ⟨m, hm⟩ := hbdd
    exact ⟨m, by rintro _ ⟨n, rfl⟩; exact hm ⟨K + n, rfl⟩⟩
  have hlim : Tendsto w atTop (𝓝 (⨅ n, w n)) := tendsto_atTop_ciInf hw_ant hw_bdd
  refine ⟨⨅ n, w n, ?_⟩
  rw [← tendsto_add_atTop_iff_nat K]
  simpa only [w, add_comm K] using hlim

private lemma sum_Ico_sub_eq {u : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (u i - u (i + 1)) = u a - u b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih]
    ring

private lemma exists_finset_Ico_sum_lt_local {u : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hu_sum : Summable u) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ m, ∑ k ∈ Finset.Ico m n, u k < ε := by
  have hc := summable_iff_cauchySeq_finset.1 hu_sum
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨s₀, hs₀⟩ := hc ε hε
  refine ⟨Finset.sup s₀ id + 1, fun m hm n _ ↦ ?_⟩
  have hdisj : Disjoint s₀ (Finset.Ico m n) := by
    rw [Finset.disjoint_left]
    intro x hxs hxm
    rw [Finset.mem_Ico] at hxm
    have hx_le : x ≤ Finset.sup s₀ id := Finset.le_sup (f := id) hxs
    omega
  have hdiff := hs₀ (s₀ ∪ Finset.Ico m n) Finset.subset_union_left s₀ le_rfl
  have heq : (∑ k ∈ s₀ ∪ Finset.Ico m n, u k) - ∑ k ∈ s₀, u k =
      ∑ k ∈ Finset.Ico m n, u k := by
    rw [Finset.sum_union hdisj, add_sub_cancel_left]
  rw [Real.dist_eq, heq, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hu_nn k)] at hdiff
  exact hdiff

private lemma dist_le_sum_Ico_dist_local {M : Type*} [PseudoMetricSpace M]
    (x : ℕ → M) {p r : ℕ} (hpr : p ≤ r) :
    dist (x p) (x r) ≤ ∑ i ∈ Finset.Ico p r, dist (x (i + 1)) (x i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpr
  clear hpr
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right p d)]
    exact (dist_triangle (x p) (x (p + d)) (x (p + d + 1))).trans
      (add_le_add ih (le_of_eq (dist_comm _ _)))

private lemma cauchySeq_of_summable_dist_local {M : Type*} [MetricSpace M]
    {x : ℕ → M} (hsum : Summable (fun k ↦ dist (x (k + 1)) (x k))) :
    CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_finset_Ico_sum_lt_local (fun _ ↦ dist_nonneg) hsum hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact (dist_le_sum_Ico_dist_local x hmn).trans_lt (hN m hm n hmn)
  · rw [dist_comm]
    exact (dist_le_sum_Ico_dist_local x hnm).trans_lt (hN n hn m hnm)

private lemma descent_scalar_algebra {L t ε εbar norm_v norm_g inner_vg : ℝ}
    (hL : 0 < L) (ht : 0 < t) (hε : 0 < ε) (hε_le : ε ≤ εbar)
    (hLt1 : L * t ≤ 1 / 2) (hLt2 : L * t ≤ (2 - εbar) / 2)
    (hinner : -(ε * norm_v) + norm_v ^ 2 ≤ inner_vg)
    (hnorm_g : norm_g ^ 2 ≤ ε ^ 2 - norm_v ^ 2 + 2 * inner_vg) :
    -t * inner_vg + (L / 2) * (t ^ 2 * norm_g ^ 2) ≤
      -((2 - εbar) / 4) * t * norm_v ^ 2 + (3 / 4 : ℝ) * t * ε := by
  have hLt_nn : 0 ≤ L * t := mul_nonneg hL.le ht.le
  have h1Lt_nn : 0 ≤ 1 - L * t := by linarith
  have hnorm_g' : norm_g ^ 2 - 2 * inner_vg ≤ ε ^ 2 - norm_v ^ 2 := by linarith
  have hid1 : -t * inner_vg + (L / 2) * (t ^ 2 * norm_g ^ 2) =
      -(t * (1 - L * t)) * inner_vg + (L * t ^ 2 / 2) * (norm_g ^ 2 - 2 * inner_vg) := by ring
  have hstep1 : -t * inner_vg + (L / 2) * (t ^ 2 * norm_g ^ 2) ≤
      -(t * (1 - L * t)) * inner_vg + (L * t ^ 2 / 2) * (ε ^ 2 - norm_v ^ 2) := by
    rw [hid1]
    have hq : 0 ≤ L * t ^ 2 / 2 := by positivity
    exact add_le_add_right (mul_le_mul_of_nonneg_left hnorm_g' hq) _
  have hcoef_nn : 0 ≤ t * (1 - L * t) := mul_nonneg ht.le h1Lt_nn
  have hstep2 : -(t * (1 - L * t)) * inner_vg + (L * t ^ 2 / 2) * (ε ^ 2 - norm_v ^ 2) ≤
      -(t * (1 - L * t)) * (-(ε * norm_v) + norm_v ^ 2) +
        (L * t ^ 2 / 2) * (ε ^ 2 - norm_v ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hinner hcoef_nn
    linarith
  have hid2 : -(t * (1 - L * t)) * (-(ε * norm_v) + norm_v ^ 2) +
        (L * t ^ 2 / 2) * (ε ^ 2 - norm_v ^ 2) =
      -(t / 2) * (2 - L * t) * norm_v ^ 2 + (t * (1 - L * t) * ε) * norm_v +
        (L * t ^ 2 / 2) * ε ^ 2 := by ring
  have hnv : norm_v ≤ (1 + norm_v ^ 2) / 2 := by nlinarith [sq_nonneg (norm_v - 1)]
  have hcoef_nv : 0 ≤ t * (1 - L * t) * ε := mul_nonneg hcoef_nn hε.le
  have hstep3 : -(t * (1 - L * t)) * (-(ε * norm_v) + norm_v ^ 2) +
        (L * t ^ 2 / 2) * (ε ^ 2 - norm_v ^ 2) ≤
      -(t / 2 * norm_v ^ 2) * (2 - L * t - ε + L * t * ε) +
        (t * ε) * ((1 - L * t) / 2 + L * t * ε / 2) := by
    rw [hid2]
    have hmul_nv := mul_le_mul_of_nonneg_left hnv hcoef_nv
    have hid3 : -(t / 2) * (2 - L * t) * norm_v ^ 2 +
          (t * (1 - L * t) * ε) * ((1 + norm_v ^ 2) / 2) + (L * t ^ 2 / 2) * ε ^ 2 =
        -(t / 2 * norm_v ^ 2) * (2 - L * t - ε + L * t * ε) +
          (t * ε) * ((1 - L * t) / 2 + L * t * ε / 2) := by ring
    linarith
  have hc1 : (2 - εbar) / 2 ≤ 2 - L * t - ε + L * t * ε := by
    have hmul : L * t * (1 - ε) ≤ L * t * 1 := mul_le_mul_of_nonneg_left (by linarith) hLt_nn
    linarith
  have hc2 : (1 - L * t) / 2 + L * t * ε / 2 ≤ 3 / 4 := by
    have hmul : L * t * (ε - 1) ≤ L * t * 1 := mul_le_mul_of_nonneg_left (by linarith) hLt_nn
    linarith
  have hstep4 : -(t / 2 * norm_v ^ 2) * (2 - L * t - ε + L * t * ε) +
        (t * ε) * ((1 - L * t) / 2 + L * t * ε / 2) ≤
      -((2 - εbar) / 4) * t * norm_v ^ 2 + (3 / 4 : ℝ) * t * ε := by
    have hq1 : 0 ≤ t / 2 * norm_v ^ 2 := by positivity
    have hq2 : 0 ≤ t * ε := mul_nonneg ht.le hε.le
    have hm1 := mul_le_mul_of_nonneg_left hc1 hq1
    have hm2 := mul_le_mul_of_nonneg_left hc2 hq2
    linarith
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-! ### 2. Descent lemma for unnormalized IRGD -/

section DescentLemma

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **IRGD descent lemma**: under `L`-retraction smoothness, diminishing stepsizes `t_k → 0`,
and `limsup ε_k < 2`, there exist `c₁ > 0`, `c₂ ∈ (0, 1)`, and `K : ℕ` such that for all `k ≥ K`,
`f (R (x k) (-t k • g k)) ≤ f (x k) - c₁ * t k * ‖grad f (x k)‖ ^ 2 + c₂ * t k * ε k`. -/
theorem irgd_descent_lemma
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ}
    (hdesc : HasRetractionDescent I f R L) (hirgd : IsIRGDSeq I f R x g t ε)
    (ht_tend : Tendsto t atTop (𝓝 0)) (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hε_lim : Filter.limsup ε atTop < 2) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ ∈ Ioo (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
      f (R (x k) (-t k • g k)) ≤
        f (x k) - c₁ * t k * ‖mgradient I f (x k)‖ ^ 2 + c₂ * t k * ε k := by
  obtain ⟨εbar, hεbar_lt, hε_ev⟩ := eventually_le_of_limsup_lt hε_bdd hε_lim
  have hL_pos : 0 < L := hdesc.L_pos
  let δ_t : ℝ := min (1 / 2) ((2 - εbar) / 2)
  have hδ_t_pos : 0 < δ_t := lt_min (by norm_num) (by linarith)
  have ht_ev : ∀ᶠ k in atTop, t k ≤ δ_t / L := by
    have hmem : Set.Iio (δ_t / L) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (div_pos hδ_t_pos hL_pos)
    exact (ht_tend.eventually hmem).mono fun k hk ↦ hk.le
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hε_ev.and ht_ev)
  refine ⟨(2 - εbar) / 4, by linarith, 3 / 4, ⟨by norm_num, by norm_num⟩, K, fun k hk ↦ ?_⟩
  obtain ⟨hεk_le, htk_le⟩ := hK k hk
  have htk_pos : 0 < t k := hirgd.t_pos k
  have hεk_pos : 0 < ε k := hirgd.ε_pos k
  have hLtk_le : L * t k ≤ δ_t := by
    calc L * t k ≤ L * (δ_t / L) := mul_le_mul_of_nonneg_left htk_le hL_pos.le
      _ = δ_t := mul_div_cancel₀ δ_t hL_pos.ne'
  have hLtk_half : L * t k ≤ 1 / 2 := hLtk_le.trans (min_le_left _ _)
  have hLtk_eps : L * t k ≤ (2 - εbar) / 2 := hLtk_le.trans (min_le_right _ _)
  let v := mgradient I f (x k)
  let d := g k - v
  have hd_norm : ‖d‖ ≤ ε k := hirgd.error_le k
  have hcs : -(ε k * ‖v‖) ≤ inner ℝ v d := by
    have habs : |inner ℝ v d| ≤ ‖v‖ * ‖d‖ := abs_real_inner_le_norm v d
    have hneg : -(‖v‖ * ‖d‖) ≤ inner ℝ v d := (abs_le.1 habs).1
    have hmul : ‖v‖ * ‖d‖ ≤ ‖v‖ * ε k := mul_le_mul_of_nonneg_left hd_norm (norm_nonneg v)
    linarith
  have hinner_ge : -(ε k * ‖v‖) + ‖v‖ ^ 2 ≤ inner ℝ v (g k) := by
    have hid : inner ℝ v (g k) = inner ℝ v d + inner ℝ v v := by
      rw [← inner_add_right]
      congr 1
      dsimp only [d]
      abel
    rw [hid, real_inner_self_eq_norm_sq]
    linarith
  have hgk_sq : ‖g k‖ ^ 2 ≤ ε k ^ 2 - ‖v‖ ^ 2 + 2 * inner ℝ v (g k) := by
    have hsub : ‖d‖ ^ 2 = ‖g k‖ ^ 2 - 2 * inner ℝ (g k) v + ‖v‖ ^ 2 := norm_sub_sq_real (g k) v
    have hdsq : ‖d‖ ^ 2 ≤ ε k ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd_norm 2
    rw [real_inner_comm] at hsub
    linarith
  have hdesc_k := hdesc.descent_le (x k) (-t k • g k)
  have hη_inner : inner ℝ v (-t k • g k) = -t k * inner ℝ v (g k) := by
    rw [inner_smul_right, neg_mul]
  have hη_norm_sq : ‖-t k • g k‖ ^ 2 = t k ^ 2 * ‖g k‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  change f (R (x k) (-t k • g k)) ≤
    f (x k) + inner ℝ v (-t k • g k) + (L / 2) * ‖-t k • g k‖ ^ 2 at hdesc_k
  rw [hη_inner, hη_norm_sq, add_assoc] at hdesc_k
  have halg := descent_scalar_algebra hL_pos htk_pos hεk_pos hεk_le hLtk_half hLtk_eps
    hinner_ge hgk_sq
  have hsum := hdesc_k.trans (add_le_add le_rfl halg)
  refine hsum.trans_eq ?_
  dsimp only [v]
  ring

private lemma irgd_summable_t_norm_sq_and_antitone
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ}
    (hdesc : HasRetractionDescent I f R L) (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    (hirgd : IsIRGDSeq I f R x g t ε) (ht_tend : Tendsto t atTop (𝓝 0))
    (htε_sum : Summable (fun k ↦ t k * ε k)) (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hε_lim : Filter.limsup ε atTop < 2) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ ∈ Ioo (0 : ℝ) 1, ∃ K : ℕ,
      (∀ k ≥ K, f (x (k + 1)) + c₂ * tailSum (fun i ↦ t i * ε i) (k + 1) ≤
        f (x k) + c₂ * tailSum (fun i ↦ t i * ε i) k -
          c₁ * t k * ‖mgradient I f (x k)‖ ^ 2) ∧
      Summable (fun k ↦ t k * ‖mgradient I f (x k)‖ ^ 2) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, K, hdesc_K⟩ :=
    irgd_descent_lemma hdesc hirgd ht_tend hε_bdd hε_lim
  let u : ℕ → ℝ := fun k ↦ c₂ * tailSum (fun i ↦ t i * ε i) k
  have hdescent_u : ∀ k ≥ K,
      f (x (k + 1)) + u (k + 1) ≤ f (x k) + u k - c₁ * t k * ‖mgradient I f (x k)‖ ^ 2 := by
    intro k hk
    have h1 := hdesc_K k hk
    rw [← hirgd.step_eq k] at h1
    have hsub := tailSum_sub_succ htε_sum k
    have hudiff : u k - u (k + 1) = c₂ * t k * ε k := by
      dsimp only [u]
      rw [← mul_sub, hsub]
      ring
    linarith
  obtain ⟨m, hm⟩ := hbdd
  have hm_le : ∀ k, m ≤ f (x k) := fun k ↦ hm ⟨k, rfl⟩
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦
    mul_nonneg hc₂.1.le (tailSum_nonneg (fun i ↦ mul_nonneg (hirgd.t_pos i).le
      (hirgd.ε_pos i).le) k)
  let a : ℕ → ℝ := fun k ↦ c₁ * t k * ‖mgradient I f (x k)‖ ^ 2
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ by positivity [hirgd.t_pos k]
  have hsum_shift : Summable (fun n ↦ a (K + n)) := by
    refine summable_of_sum_range_le (fun n ↦ ha_nn (K + n)) (c := f (x K) + u K - m) fun n ↦ ?_
    have htele : ∑ i ∈ Finset.range n,
        ((f (x (K + i)) + u (K + i)) - (f (x (K + i + 1)) + u (K + i + 1))) =
        (f (x K) + u K) - (f (x (K + n)) + u (K + n)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.add_assoc]
        ring
    have hle_step : ∀ i ∈ Finset.range n,
        a (K + i) ≤ (f (x (K + i)) + u (K + i)) - (f (x (K + i + 1)) + u (K + i + 1)) := by
      intro i _
      have hi := hdescent_u (K + i) (Nat.le_add_right K i)
      dsimp only [a]
      linarith
    have hsum_le := (Finset.sum_le_sum hle_step).trans_eq htele
    linarith [hm_le (K + n), hu_nn (K + n)]
  have ha_sum : Summable a := (summable_nat_add_iff K).1 (by
    simpa only [add_comm] using hsum_shift)
  have htsum : Summable (fun k ↦ t k * ‖mgradient I f (x k)‖ ^ 2) := by
    have hmul := ha_sum.mul_left c₁⁻¹
    refine hmul.congr fun k ↦ ?_
    dsimp only [a]
    field_simp [hc₁.ne']
  exact ⟨c₁, hc₁, c₂, hc₂, K, hdescent_u, htsum⟩

end DescentLemma

/-! ### 3. Global convergence of gradient norms, stationarity, and function values -/

section GlobalConvergence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Global convergence of `IRGD` (`grad f (x_k) → 0`, stationary cluster points, and function
value convergence)**: under `L`-retraction smoothness, individual retraction Lipschitzness with an
isometric vector transport `T`, lower boundedness of `k ↦ f(x_k)`, diminishing non-summable
stepsizes `t_k`, summable `t_k * ε_k`, and `limsup ε_k < 2`, the gradient norms converge to `0`,
every cluster point of `x` is stationary, and `f (x_k) → f xbar` for any cluster point `xbar`. -/
theorem irgd_convergence
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hdesc : HasRetractionDescent I f R L)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T) (hlip : HasRetractionLipschitzGrad I f R T L)
    (hirgd : IsIRGDSeq I f R x g t ε) (ht_div : ¬ Summable t) (ht_tend : Tendsto t atTop (𝓝 0))
    (htε_sum : Summable (fun k ↦ t k * ε k)) (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hε_lim : Filter.limsup ε atTop < 2) :
    (Tendsto (fun k ↦ ‖mgradient I f (x k)‖) atTop (𝓝 0) ∧
        ∀ xbar : M, MapClusterPt xbar atTop x → mgradient I f xbar = 0) ∧
      ∀ xbar : M, MapClusterPt xbar atTop x → Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar)) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, K, hdescent_u, htsum⟩ :=
    irgd_summable_t_norm_sq_and_antitone hdesc hbdd hirgd ht_tend htε_sum hε_bdd hε_lim
  let α : ℕ → ℝ := fun k ↦ ‖mgradient I f (x k)‖
  let β : ℕ → ℝ := fun k ↦ L * t k
  let γ : ℕ → ℝ := fun k ↦ L * (t k * ε k)
  have hL_pos : 0 < L := hlip.L_pos
  have hα_nn : ∀ k, 0 ≤ α k := fun k ↦ norm_nonneg _
  have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦ mul_nonneg hL_pos.le (hirgd.t_pos k).le
  have hγ_nn : ∀ k, 0 ≤ γ k := fun k ↦ mul_nonneg hL_pos.le
    (mul_nonneg (hirgd.t_pos k).le (hirgd.ε_pos k).le)
  have hstep : ∀ᶠ k in atTop, α (k + 1) - α k ≤ β k * α k + γ k := by
    refine Eventually.of_forall fun k ↦ ?_
    let P := hT.linearIsometryEquiv (x k) (-t k • g k)
    have hnorm_succ : α (k + 1) = ‖P.symm (mgradient I f (R (x k) (-t k • g k)))‖ := by
      dsimp only [α]
      rw [hirgd.step_eq k, P.symm.norm_map]
    have htri1 : α (k + 1) - α k ≤
        ‖P.symm (mgradient I f (R (x k) (-t k • g k))) - mgradient I f (x k)‖ := by
      rw [hnorm_succ]
      exact norm_sub_norm_le _ _
    have hlip_k : ‖P.symm (mgradient I f (R (x k) (-t k • g k))) - mgradient I f (x k)‖ ≤
        L * ‖-t k • g k‖ := hlip.norm_symm_sub_le hT (x k) (-t k • g k)
    have hη_norm : ‖-t k • g k‖ = t k * ‖g k‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (hirgd.t_pos k)]
    have hgk_norm : ‖g k‖ ≤ α k + ε k := by
      have htri2 : ‖g k‖ ≤ ‖g k - mgradient I f (x k)‖ + ‖mgradient I f (x k)‖ :=
        norm_le_norm_sub_add (g k) (mgradient I f (x k))
      linarith [hirgd.error_le k]
    have hmul_le : L * (t k * ‖g k‖) ≤ L * (t k * (α k + ε k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgk_norm (hirgd.t_pos k).le) hL_pos.le
    calc α (k + 1) - α k ≤ L * ‖-t k • g k‖ := htri1.trans hlip_k
      _ = L * (t k * ‖g k‖) := by rw [hη_norm]
      _ ≤ L * (t k * (α k + ε k)) := hmul_le
      _ = β k * α k + γ k := by dsimp only [β, γ]; ring
  have hβ_bdd : BddAbove (Set.range β) := by
    have ht_bdd : BddAbove (Set.range t) := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht_tend.eventually (Iio_mem_nhds zero_lt_one))
      refine ⟨max 1 ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ t), ?_⟩
      rintro _ ⟨k, rfl⟩
      rcases le_or_gt N k with hk | hk
      · exact (hN k hk).le.trans (le_max_left _ _)
      · exact (Finset.le_sup' t (Finset.mem_range.2 (Nat.lt_succ_of_lt hk))).trans
          (le_max_right _ _)
    obtain ⟨M_t, hMt⟩ := ht_bdd
    refine ⟨L * M_t, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact mul_le_mul_of_nonneg_left (hMt ⟨k, rfl⟩) hL_pos.le
  have hβ_div : ¬ Summable β := fun hsum ↦ by
    apply ht_div
    have hmul := hsum.mul_left L⁻¹
    exact hmul.congr fun k ↦ by dsimp only [β]; field_simp [hL_pos.ne']
  have hγ_sum : Summable γ := htε_sum.mul_left L
  have hβα_sum : Summable (fun k ↦ β k * α k ^ 2) := by
    have hmul := htsum.mul_left L
    exact hmul.congr fun k ↦ by dsimp only [α, β]; ring
  have hgrad_tend : Tendsto (fun k ↦ ‖mgradient I f (x k)‖) atTop (𝓝 0) :=
    tendsto_zero_of_three_sequences hα_nn hβ_nn hγ_nn hstep hβ_bdd hβ_div hγ_sum hβα_sum
  have hstat : ∀ xbar : M, MapClusterPt xbar atTop x → mgradient I f xbar = 0 := by
    intro xbar hxbar
    have hcont_grad : Continuous fun y : M ↦ ‖mgradient I f y‖ :=
      TauCeti.Manifold.continuous_norm_mgradient hf
    have hcl_norm : MapClusterPt ‖mgradient I f xbar‖ atTop (fun k ↦ ‖mgradient I f (x k)‖) :=
      mapClusterPt_comp_continuous hcont_grad hxbar
    have hnorm0 : ‖mgradient I f xbar‖ = 0 := eq_of_tendsto_of_mapClusterPt hgrad_tend hcl_norm
    exact norm_eq_zero.1 hnorm0
  have hf_conv : ∀ xbar : M, MapClusterPt xbar atTop x →
      Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar)) := by
    intro xbar hxbar
    let u : ℕ → ℝ := fun k ↦ c₂ * tailSum (fun i ↦ t i * ε i) k
    let v : ℕ → ℝ := fun k ↦ f (x k) + u k
    have hv_ant : ∀ k ≥ K, v (k + 1) ≤ v k := fun k hk ↦ by
      have h1 := hdescent_u k hk
      have hnn : 0 ≤ c₁ * t k * ‖mgradient I f (x k)‖ ^ 2 := by positivity [hirgd.t_pos k]
      dsimp only [v, u]
      linarith
    have hv_bdd : BddBelow (Set.range v) := by
      obtain ⟨m, hm⟩ := hbdd
      refine ⟨m, ?_⟩
      rintro _ ⟨k, rfl⟩
      have hu_nn : 0 ≤ u k :=
        mul_nonneg hc₂.1.le (tailSum_nonneg (fun i ↦ mul_nonneg (hirgd.t_pos i).le
          (hirgd.ε_pos i).le) k)
      linarith [hm ⟨k, rfl⟩]
    obtain ⟨L_v, hv_tend⟩ := tendsto_of_antitone_from_bddBelow hv_ant hv_bdd
    have hu_tend : Tendsto u atTop (𝓝 0) := by
      have h := (tendsto_tailSum_zero htε_sum).const_mul c₂
      simpa only [u, mul_zero] using h
    have hf_tend : Tendsto (fun k ↦ f (x k)) atTop (𝓝 L_v) := by
      have hsub : Tendsto (fun k ↦ v k - u k) atTop (𝓝 L_v) := by
        simpa only [sub_zero] using hv_tend.sub hu_tend
      refine hsub.congr fun k ↦ ?_
      dsimp only [v]
      ring
    have hcl_f : MapClusterPt (f xbar) atTop (fun k ↦ f (x k)) :=
      mapClusterPt_comp_continuous hf.continuous hxbar
    have hfxbar_eq : f xbar = L_v := eq_of_tendsto_of_mapClusterPt hf_tend hcl_f
    rwa [hfxbar_eq]
  exact ⟨⟨hgrad_tend, hstat⟩, hf_conv⟩

end GlobalConvergence

/-! ### 4. Iterate convergence under the Riemannian Kurdyka–Łojasiewicz property -/

section IterateConvergence

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Iterate convergence of `IRGD` under local quasi-additive Riemannian KL**:
assuming the standing hypotheses of `irgd_convergence` together with the retraction distance bound
`dist (R_x η) x ≤ κ ‖η‖`, a local Riemannian KL inequality `HasRKLAt` at a cluster point `xbar`
with quasi-additive desingularizer `φ`, summability of `t_k * (φ' (tailSum (t * ε) k))⁻¹`, and
`f(xbar) < f(x_k)` eventually, the entire iterate sequence `x` converges to `xbar` (proved via
Attouch–Bolte inductive ball-trapping without requiring boundedness of `x` or completeness of `M`).
-/
theorem irgd_convergence_iterates
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hdesc : HasRetractionDescent I f R L)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T) (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hirgd : IsIRGDSeq I f R x g t ε) (ht_div : ¬ Summable t) (ht_tend : Tendsto t atTop (𝓝 0))
    (htε_sum : Summable (fun k ↦ t k * ε k)) (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hε_lim : Filter.limsup ε atTop < 2)
    {xbar : M} {U : Set M} {δ C : ℝ} {φ : ℝ → ℝ}
    (hxbar_cl : MapClusterPt xbar atTop x) (hrkl : HasRKLAt I f xbar U δ φ)
    (hqa : HasQuasiAdditiveDesingularizer δ C φ)
    (hdesing : Summable (fun k ↦ t k * (deriv φ (tailSum (fun i ↦ t i * ε i) k))⁻¹))
    (hgt : ∀ᶠ k in atTop, f xbar < f (x k)) :
    Tendsto x atTop (𝓝 xbar) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, K, hdescent_u, _⟩ :=
    irgd_summable_t_norm_sq_and_antitone hdesc hbdd hirgd ht_tend htε_sum hε_bdd hε_lim
  have hf_conv : Tendsto (fun k ↦ f (x k)) atTop (𝓝 (f xbar)) :=
    (irgd_convergence hf hdesc hbdd hT hlip hirgd ht_div ht_tend htε_sum hε_bdd hε_lim).2
      xbar hxbar_cl
  obtain ⟨hU_nhds, hφ, hrkl_ineq⟩ := (hasRKLAt_iff I).1 hrkl
  obtain ⟨hC_pos, hqa_ineq⟩ := (hasQuasiAdditiveDesingularizer_iff).1 hqa
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hU_nhds
  let w : ℕ → ℝ := tailSum (fun i ↦ t i * ε i)
  let u : ℕ → ℝ := fun k ↦ c₂ * w k
  have hte_pos : ∀ i, 0 < t i * ε i := fun i ↦ mul_pos (hirgd.t_pos i) (hirgd.ε_pos i)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ tailSum_pos htε_sum hte_pos k
  have hu_pos : ∀ k, 0 < u k := fun k ↦ mul_pos hc₂.1 (hw_pos k)
  have hu_le_w : ∀ k, u k ≤ w k := fun k ↦ by
    calc u k = c₂ * w k := rfl
      _ ≤ 1 * w k := mul_le_mul_of_nonneg_right hc₂.2.le (hw_pos k).le
      _ = w k := one_mul _
  have hw_tend : Tendsto w atTop (𝓝 0) := tendsto_tailSum_zero htε_sum
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    have h := hw_tend.const_mul c₂
    simpa only [u, mul_zero] using h
  let z : ℕ → ℝ := fun k ↦ f (x k) - f xbar + u k
  have hz_tend : Tendsto z atTop (𝓝 0) := by
    have h1 := (hf_conv.sub (tendsto_const_nhds (x := f xbar))).add hu_tend
    simpa only [z, sub_self, add_zero] using h1
  have hδ_pos : 0 < δ := hφ.eta_pos
  have hz_lt_δ_ev : ∀ᶠ k in atTop, z k < δ := hz_tend.eventually (Iio_mem_nhds hδ_pos)
  have hw_lt_δ_ev : ∀ᶠ k in atTop, w k < δ := hw_tend.eventually (Iio_mem_nhds hδ_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop K).and (hgt.and (hz_lt_δ_ev.and hw_lt_δ_ev)))
  let a_des : ℕ → ℝ := fun i ↦ if N₀ ≤ i then t i * (deriv φ (w i))⁻¹ else 0
  have ha_des_nn : ∀ i, 0 ≤ a_des i := fun i ↦ by
    dsimp only [a_des]
    split_ifs with hi
    · have hw_mem : w i ∈ Ioo 0 δ := ⟨hw_pos i, (hN₀ i hi).2.2.2⟩
      exact mul_nonneg (hirgd.t_pos i).le (inv_nonneg.2 (hφ.deriv_pos hw_mem).le)
    · exact le_rfl
  have ha_des_sum : Summable a_des := by
    have hshift : Summable (fun m ↦ a_des (N₀ + m)) := by
      have h1 : Summable (fun m ↦ t (N₀ + m) * (deriv φ (w (N₀ + m)))⁻¹) := by
        simpa only [add_comm] using (summable_nat_add_iff N₀).2 hdesing
      refine h1.congr fun m ↦ ?_
      dsimp only [a_des]
      simp only [Nat.le_add_right, ↓reduceIte]
    exact (summable_nat_add_iff N₀).1 (by simpa only [add_comm] using hshift)
  let φ_val : ℕ → ℝ := fun k ↦ φ (z k)
  let Δ : ℕ → ℝ := fun i ↦ φ_val i - φ_val (i + 1)
  let B : ℕ → ℝ := fun k ↦
    κ * (φ_val k / (C * c₁) + tailSum a_des k + tailSum (fun i ↦ t i * ε i) k)
  have hφ_val_tend : Tendsto φ_val atTop (𝓝 0) := by
    have hcont : ContinuousWithinAt φ (Ico 0 δ) 0 := hφ.continuousOn 0 ⟨le_rfl, hδ_pos⟩
    have hmem : ∀ᶠ k in atTop, z k ∈ Ico 0 δ := by
      refine eventually_atTop.2 ⟨N₀, fun k hk ↦ ⟨?_, (hN₀ k hk).2.2.1⟩⟩
      exact (add_pos (sub_pos.2 (hN₀ k hk).2.1) (hu_pos k)).le
    have htend_in : Tendsto z atTop (𝓝[Ico 0 δ] 0) := tendsto_nhdsWithin_iff.2 ⟨hz_tend, hmem⟩
    have hcomp := hcont.tendsto.comp htend_in
    rwa [hφ.map_zero] at hcomp
  have hB_tend : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ φ_val k / (C * c₁)) atTop (𝓝 0) := by
      simpa only [zero_div] using hφ_val_tend.div_const (C * c₁)
    have h2 := tendsto_tailSum_zero ha_des_sum
    have h3 := tendsto_tailSum_zero htε_sum
    have hsum := ((h1.add h2).add h3).const_mul κ
    simpa only [B, add_zero, mul_zero] using hsum
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((eventually_ge_atTop N₀).and (hB_tend.eventually (Iio_mem_nhds (half_pos hr_pos))))
  have hfreq_ball : ∃ᶠ k in atTop, x k ∈ Metric.ball xbar (r / 2) := by
    rw [mapClusterPt_iff_frequently] at hxbar_cl
    exact hxbar_cl (Metric.ball xbar (r / 2)) (Metric.ball_mem_nhds xbar (half_pos hr_pos))
  obtain ⟨l, hl_ball, hlN₁⟩ := (hfreq_ball.and_eventually (eventually_ge_atTop N₁)).exists
  have hlN₀ : N₀ ≤ l := (hN₁ l hlN₁).1
  have hBl_lt : B l < r / 2 := (hN₁ l hlN₁).2
  have hstep_bound : ∀ i, N₀ ≤ i → x i ∈ Metric.ball xbar r →
      dist (x (i + 1)) (x i) ≤ κ * (Δ i / (C * c₁) + a_des i + t i * ε i) := by
    intro i hi hxi_ball
    have hiK : K ≤ i := (hN₀ i hi).1
    have hf_gt : f xbar < f (x i) := (hN₀ i hi).2.1
    have hz_lt : z i < δ := (hN₀ i hi).2.2.1
    have hw_lt : w i < δ := (hN₀ i hi).2.2.2
    have hfx_sub_pos : 0 < f (x i) - f xbar := sub_pos.2 hf_gt
    have hfx_lt_δ : f (x i) < f xbar + δ := by
      have hu_p : 0 < u i := hu_pos i
      dsimp only [z] at hz_lt
      linarith
    have hkl_i : 1 ≤ deriv φ (f (x i) - f xbar) * ‖mgradient I f (x i)‖ :=
      hrkl_ineq (x i) (hr_sub hxi_ball) hf_gt hfx_lt_δ
    have hfx_mem : f (x i) - f xbar ∈ Ioo 0 δ := ⟨hfx_sub_pos, by linarith⟩
    have hderiv_fx_pos : 0 < deriv φ (f (x i) - f xbar) := hφ.deriv_pos hfx_mem
    have hinv_fx_le : (deriv φ (f (x i) - f xbar))⁻¹ ≤ ‖mgradient I f (x i)‖ := by
      rw [inv_le_iff_one_le_mul₀' hderiv_fx_pos]
      exact hkl_i
    have hu_mem : u i ∈ Ioo 0 δ := ⟨hu_pos i, by dsimp only [z] at hz_lt; linarith⟩
    have hw_mem : w i ∈ Ioo 0 δ := ⟨hw_pos i, hw_lt⟩
    have hderiv_uw : (deriv φ (u i))⁻¹ ≤ (deriv φ (w i))⁻¹ :=
      inv_anti₀ (hφ.deriv_pos hw_mem) (hφ.antitoneOn_deriv hu_mem hw_mem (hu_le_w i))
    have hqa_i : C * (deriv φ (z i))⁻¹ ≤ (deriv φ (f (x i) - f xbar))⁻¹ + (deriv φ (u i))⁻¹ :=
      hqa_ineq (f (x i) - f xbar) hfx_mem (u i) hu_mem hz_lt
    have hC_inv_bound : C * (deriv φ (z i))⁻¹ ≤ ‖mgradient I f (x i)‖ + (deriv φ (w i))⁻¹ := by
      linarith
    have hdesc_i : f (x (i + 1)) + u (i + 1) ≤
        f (x i) + u i - c₁ * t i * ‖mgradient I f (x i)‖ ^ 2 := hdescent_u i hiK
    have hz_succ_pos : 0 < z (i + 1) :=
      add_pos (sub_pos.2 (hN₀ (i + 1) (hi.trans (Nat.le_succ i))).2.1) (hu_pos (i + 1))
    have hz_pos : 0 < z i := add_pos hfx_sub_pos (hu_pos i)
    have hz_ant : z (i + 1) ≤ z i := by
      have hnn : 0 ≤ c₁ * t i * ‖mgradient I f (x i)‖ ^ 2 := by positivity [hirgd.t_pos i]
      dsimp only [z]
      linarith
    have htan : deriv φ (z i) * (z i - z (i + 1)) ≤ Δ i :=
      hφ.mul_sub_le_sub hz_succ_pos.le hz_ant hz_lt hz_pos
    have hderiv_z_pos : 0 < deriv φ (z i) := hφ.deriv_pos ⟨hz_pos, hz_lt⟩
    have hz_diff_ge : c₁ * t i * ‖mgradient I f (x i)‖ ^ 2 ≤ z i - z (i + 1) := by
      dsimp only [z]
      linarith
    have htan2 : deriv φ (z i) * (c₁ * t i * ‖mgradient I f (x i)‖ ^ 2) ≤ Δ i :=
      (mul_le_mul_of_nonneg_left hz_diff_ge hderiv_z_pos.le).trans htan
    have hΔ_nn : 0 ≤ Δ i :=
      (mul_nonneg hderiv_z_pos.le (by positivity [hirgd.t_pos i])).trans htan2
    have hquad_le : C * c₁ * (t i * ‖mgradient I f (x i)‖ ^ 2) ≤
        (C * (deriv φ (z i))⁻¹) * Δ i := by
      have h1 : c₁ * t i * ‖mgradient I f (x i)‖ ^ 2 ≤ (deriv φ (z i))⁻¹ * Δ i := by
        rw [le_inv_mul_iff₀ hderiv_z_pos]
        exact htan2
      have h2 := mul_le_mul_of_nonneg_left h1 hC_pos.le
      linarith
    have hquad_le2 : C * c₁ * (t i * ‖mgradient I f (x i)‖ ^ 2) ≤
        (‖mgradient I f (x i)‖ + (deriv φ (w i))⁻¹) * Δ i :=
      hquad_le.trans (mul_le_mul_of_nonneg_right hC_inv_bound hΔ_nn)
    have hAMGM_lhs : (t i * ‖mgradient I f (x i)‖) ^ 2 ≤
        (Δ i / (C * c₁)) * (t i * ‖mgradient I f (x i)‖ + a_des i) := by
      have ha_eq : a_des i = t i * (deriv φ (w i))⁻¹ := by
        dsimp only [a_des]
        rw [ite_eq_left_iff]
        intro hnot
        exact absurd hi hnot
      rw [ha_eq]
      have hCc1_pos : 0 < C * c₁ := mul_pos hC_pos hc₁
      have hdiv : t i * ‖mgradient I f (x i)‖ ^ 2 ≤
          (Δ i / (C * c₁)) * (‖mgradient I f (x i)‖ + (deriv φ (w i))⁻¹) := by
        rw [mul_comm (Δ i / (C * c₁)), mul_div_assoc', le_div_iff₀ hCc1_pos]
        linarith
      have hmul_t := mul_le_mul_of_nonneg_left hdiv (hirgd.t_pos i).le
      calc (t i * ‖mgradient I f (x i)‖) ^ 2 = t i * (t i * ‖mgradient I f (x i)‖ ^ 2) := by ring
        _ ≤ t i * ((Δ i / (C * c₁)) * (‖mgradient I f (x i)‖ + (deriv φ (w i))⁻¹)) := hmul_t
        _ = (Δ i / (C * c₁)) * (t i * ‖mgradient I f (x i)‖ + t i * (deriv φ (w i))⁻¹) := by ring
    let A_i : ℝ := t i * ‖mgradient I f (x i)‖
    let B_i : ℝ := Δ i / (C * c₁)
    let E_i : ℝ := a_des i
    have hA_nn : 0 ≤ A_i := by positivity [hirgd.t_pos i]
    have hB_nn : 0 ≤ B_i := div_nonneg hΔ_nn (mul_pos hC_pos hc₁).le
    have hE_nn : 0 ≤ E_i := ha_des_nn i
    have hsq_amgm : (2 * A_i) ^ 2 ≤ (B_i + A_i + E_i) ^ 2 := by
      have h1 : A_i ^ 2 ≤ B_i * (A_i + E_i) := hAMGM_lhs
      nlinarith [sq_nonneg (B_i - (A_i + E_i))]
    have h2A : 2 * A_i ≤ B_i + A_i + E_i :=
      (sq_le_sq₀ (by positivity) (by positivity)).1 hsq_amgm
    have hA_le : t i * ‖mgradient I f (x i)‖ ≤ Δ i / (C * c₁) + a_des i := by
      dsimp only [A_i, B_i, E_i] at h2A
      linarith
    have hdist_i :
        dist (x (i + 1)) (x i) ≤ κ * (t i * ‖mgradient I f (x i)‖) + κ * (t i * ε i) := by
      rw [hirgd.step_eq i]
      have hd1 := hdist.dist_le (x i) (-t i • g i)
      have hη_norm : ‖-t i • g i‖ = t i * ‖g i‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (hirgd.t_pos i)]
      have hgk_norm : ‖g i‖ ≤ ‖mgradient I f (x i)‖ + ε i := by
        have htri : ‖g i‖ ≤ ‖g i - mgradient I f (x i)‖ + ‖mgradient I f (x i)‖ :=
          norm_le_norm_sub_add (g i) (mgradient I f (x i))
        linarith [hirgd.error_le i]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hgk_norm (hirgd.t_pos i).le) hdist.κ_pos.le
      calc dist (R (x i) (-t i • g i)) (x i) ≤ κ * ‖-t i • g i‖ := hd1
        _ = κ * (t i * ‖g i‖) := by rw [hη_norm]
        _ ≤ κ * (t i * (‖mgradient I f (x i)‖ + ε i)) := hmul
        _ = κ * (t i * ‖mgradient I f (x i)‖) + κ * (t i * ε i) := by ring
    have hκ_step := mul_le_mul_of_nonneg_left hA_le hdist.κ_pos.le
    linarith
  have hBl_nn : 0 ≤ B l := by
    have hzl_mem : z l ∈ Ico 0 δ :=
      ⟨(add_pos (sub_pos.2 (hN₀ l hlN₀).2.1) (hu_pos l)).le, (hN₀ l hlN₀).2.2.1⟩
    have hφ_nn : 0 ≤ φ_val l := hφ.nonneg hzl_mem
    have hta_nn : 0 ≤ tailSum a_des l := tailSum_nonneg ha_des_nn l
    have hte_nn : 0 ≤ tailSum (fun i ↦ t i * ε i) l :=
      tailSum_nonneg (fun i ↦ (hte_pos i).le) l
    exact mul_nonneg hdist.κ_pos.le
      (add_nonneg (add_nonneg (div_nonneg hφ_nn (mul_pos hC_pos hc₁).le) hta_nn) hte_nn)
  have hball_sum : ∀ d : ℕ, (∀ j ≤ d, x (l + j) ∈ Metric.ball xbar r) →
      ∑ i ∈ Finset.Ico l (l + d + 1), dist (x (i + 1)) (x i) ≤ B l := by
    intro d hmem
    have hsum1 : ∑ i ∈ Finset.Ico l (l + d + 1), dist (x (i + 1)) (x i) ≤
        ∑ i ∈ Finset.Ico l (l + d + 1), κ * (Δ i / (C * c₁) + a_des i + t i * ε i) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hi_mem : x i ∈ Metric.ball xbar r := by
        have hjl : i - l ≤ d := by omega
        have heq : l + (i - l) = i := by omega
        rw [← heq]
        exact hmem (i - l) hjl
      exact hstep_bound i (hlN₀.trans hi.1) hi_mem
    have hΔ_sum : ∑ i ∈ Finset.Ico l (l + d + 1), Δ i ≤ φ_val l := by
      have htele : ∑ i ∈ Finset.Ico l (l + d + 1), Δ i = φ_val l - φ_val (l + d + 1) :=
        sum_Ico_sub_eq (by omega)
      have hz_end : z (l + d + 1) ∈ Ico 0 δ := by
        have hge : N₀ ≤ l + d + 1 := hlN₀.trans (by omega)
        exact ⟨(add_pos (sub_pos.2 (hN₀ _ hge).2.1) (hu_pos _)).le, (hN₀ _ hge).2.2.1⟩
      linarith [hφ.nonneg hz_end]
    have ha_sum_le : ∑ i ∈ Finset.Ico l (l + d + 1), a_des i ≤ tailSum a_des l := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hshift : Summable (fun m ↦ a_des (l + m)) := by
        simpa only [add_comm] using (summable_nat_add_iff l).2 ha_des_sum
      have heq : l + d + 1 - l = d + 1 := by omega
      rw [heq]
      exact hshift.sum_le_tsum (Finset.range (d + 1)) fun m _ ↦ ha_des_nn (l + m)
    have hte_sum_le :
        ∑ i ∈ Finset.Ico l (l + d + 1), t i * ε i ≤ tailSum (fun i ↦ t i * ε i) l := by
      rw [Finset.sum_Ico_eq_sum_range]
      have hshift : Summable (fun m ↦ t (l + m) * ε (l + m)) := by
        simpa only [add_comm] using (summable_nat_add_iff l).2 htε_sum
      have heq : l + d + 1 - l = d + 1 := by omega
      rw [heq]
      exact hshift.sum_le_tsum (Finset.range (d + 1)) fun m _ ↦ (hte_pos (l + m)).le
    have hrewrite :
        ∑ i ∈ Finset.Ico l (l + d + 1), κ * (Δ i / (C * c₁) + a_des i + t i * ε i) =
        κ * ((∑ i ∈ Finset.Ico l (l + d + 1), Δ i) / (C * c₁) +
          ∑ i ∈ Finset.Ico l (l + d + 1), a_des i +
          ∑ i ∈ Finset.Ico l (l + d + 1), t i * ε i) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_div]
    rw [hrewrite] at hsum1
    have hdiv_le : (∑ i ∈ Finset.Ico l (l + d + 1), Δ i) / (C * c₁) ≤ φ_val l / (C * c₁) :=
      div_le_div_of_nonneg_right hΔ_sum (mul_pos hC_pos hc₁).le
    have hinner_le : (∑ i ∈ Finset.Ico l (l + d + 1), Δ i) / (C * c₁) +
          ∑ i ∈ Finset.Ico l (l + d + 1), a_des i +
          ∑ i ∈ Finset.Ico l (l + d + 1), t i * ε i ≤
        φ_val l / (C * c₁) + tailSum a_des l + tailSum (fun i ↦ t i * ε i) l := by
      linarith
    exact hsum1.trans (mul_le_mul_of_nonneg_left hinner_le hdist.κ_pos.le)
  have htrap : ∀ d : ℕ, ∀ j ≤ d, x (l + j) ∈ Metric.ball xbar r := by
    intro d
    induction d with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := Nat.le_zero.1 hj
      rw [add_zero]
      exact Metric.ball_subset_ball (by linarith) hl_ball
    | succ d ih =>
      intro j hj
      rcases le_or_gt j d with hjd | hgt_j
      · exact ih j hjd
      · obtain rfl : j = d + 1 := by omega
        have hsum_le : ∑ i ∈ Finset.Ico l (l + d + 1), dist (x (i + 1)) (x i) ≤ B l :=
          hball_sum d ih
        have hdist_l : dist (x l) (x (l + (d + 1))) ≤ B l := by
          rw [← add_assoc]
          exact (dist_le_sum_Ico_dist_local x (by omega)).trans hsum_le
        rw [Metric.mem_ball] at hl_ball ⊢
        have htri : dist (x (l + (d + 1))) xbar ≤
            dist (x (l + (d + 1))) (x l) + dist (x l) xbar := dist_triangle _ _ _
        rw [dist_comm (x (l + (d + 1))) (x l)] at htri
        linarith
  have hsum_shift : Summable (fun m ↦ dist (x (l + m + 1)) (x (l + m))) := by
    refine summable_of_sum_range_le (fun _ ↦ dist_nonneg) (c := B l) fun n ↦ ?_
    cases n with
    | zero => simpa using hBl_nn
    | succ d =>
      have h1 := hball_sum d (htrap d)
      rw [Finset.sum_Ico_eq_sum_range] at h1
      have heq : l + d + 1 - l = d + 1 := by omega
      rw [heq] at h1
      refine (le_of_eq ?_).trans h1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring_nf
  have hsum_dist : Summable (fun k ↦ dist (x (k + 1)) (x k)) :=
    (summable_nat_add_iff l).1 (by
      refine hsum_shift.congr fun m ↦ ?_
      simp only [add_comm l m, add_assoc])
  exact tendsto_nhds_of_cauchySeq_of_mapClusterPt
    (cauchySeq_of_summable_dist_local hsum_dist) hxbar_cl

/-- **Iterate convergence dichotomy at a global minimizer**: replacing the eventual strict descent
assumption `f xbar < f (x k)` in `irgd_convergence_iterates` with global minimality
`∀ y : M, f xbar ≤ f y`, either `f (x k) = f xbar` at some step `k`, or `x` converges to `xbar`.
-/
theorem irgd_convergence_iterates_globalMin
    {f : M → ℝ} {R : ∀ x : M, TangentSpace I x → M} {L : ℝ}
    {x : ℕ → M} {g : ∀ k, TangentSpace I (x k)} {t ε : ℕ → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hdesc : HasRetractionDescent I f R L)
    (hbdd : BddBelow (Set.range (fun k ↦ f (x k))))
    {T : ∀ (y : M) (η : TangentSpace I y), TangentSpace I y →ₗ[ℝ] TangentSpace I (R y η)}
    (hT : IsIsometricVectorTransport I M R T) (hlip : HasRetractionLipschitzGrad I f R T L)
    {κ : ℝ} (hdist : HasRetractionDistBound I M R κ)
    (hirgd : IsIRGDSeq I f R x g t ε) (ht_div : ¬ Summable t) (ht_tend : Tendsto t atTop (𝓝 0))
    (htε_sum : Summable (fun k ↦ t k * ε k)) (hε_bdd : IsBoundedUnder (· ≤ ·) atTop ε)
    (hε_lim : Filter.limsup ε atTop < 2)
    {xbar : M} {U : Set M} {δ C : ℝ} {φ : ℝ → ℝ}
    (hxbar_cl : MapClusterPt xbar atTop x) (hrkl : HasRKLAt I f xbar U δ φ)
    (hqa : HasQuasiAdditiveDesingularizer δ C φ)
    (hdesing : Summable (fun k ↦ t k * (deriv φ (tailSum (fun i ↦ t i * ε i) k))⁻¹))
    (hmin : ∀ y : M, f xbar ≤ f y) :
    (∃ k : ℕ, f (x k) = f xbar) ∨ Tendsto x atTop (𝓝 xbar) := by
  by_cases hex : ∃ k : ℕ, f (x k) = f xbar
  · exact Or.inl hex
  · push Not at hex
    have hgt : ∀ᶠ k in atTop, f xbar < f (x k) :=
      Eventually.of_forall fun k ↦ lt_of_le_of_ne (hmin (x k)) (hex k).symm
    exact Or.inr (irgd_convergence_iterates hf hdesc hbdd hT hlip hdist hirgd ht_div ht_tend
      htε_sum hε_bdd hε_lim hxbar_cl hrkl hqa hdesing hgt)

end IterateConvergence

end Papers.arxiv_2409_11181
end
