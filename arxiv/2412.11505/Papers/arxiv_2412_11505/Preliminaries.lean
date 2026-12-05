module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Boţ, Dang-Khoa Nguyen, Chunxiang
   Zong, "Fast Reflected Forward-Backward algorithm: achieving fast convergence rates for convex
   optimization with linear cone constraints", arXiv:2412.11505,
   https://arxiv.org/abs/2412.11505, DOI: https://doi.org/10.1007/s10915-025-03103-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Analysis.FormalizedPaper.FejerMonotone
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Analytical Preliminaries and Residual Inequalities

Auxiliary analytical lemmas, tangent and fixed-point residuals, residual comparison bounds,
and asymptotic rate helpers supporting the Fast Reflected Forward–Backward convergence analysis.

## Main declarations

- Cesàro-type asymptotic limit lemmas: `lem_lim_u_k`, `lem_lim_u_k_succ`.
- Quasi-Fejér scalar convergence lemma: `lem_quasi_Fej`.
- Weak convergence principle (Opial): `lem_opial`.
- Quadratic inner-product sign lemmas: `lem_quad_nonneg`, `lem_quad_nonpos`.
- Residuals and sharp comparison bounds: `tangentResidual`, `tangentResidual_def`,
  `tangentResidual_nonneg`, `tangentResidual_le_norm_of_mem`, `fixedPointResidual`,
  `fixedPointResidual_def`, `fixedPointResidual_nonneg`,
  `fixedPointResidual_le_mul_tangentResidual`, `fixedPointResidual_le_tangentResidual_of_le_one`,
  `tanfixres_counterexample_real`.
- Summability-vanishing and `o(1/k)` / `O(1/k)` asymptotics helpers:
  `tendsto_zero_of_exists_tendsto_of_summable_div`,
  `tendsto_zero_of_exists_tendsto_of_summable_div_nat`,
  `isLittleO_inv_of_tendsto_mul_zero`, `isLittleO_real_inv_of_tendsto_mul_zero`,
  `isBigO_inv_of_mul_le`.

## Source correspondence

- Appendix A of `fastreflectedfb20251016.tex`:
  - `\label{lem:lim-u-k}`: `lem_lim_u_k`, `lem_lim_u_k_succ`.
  - `\label{lem:quasi-Fej}`: `lem_quasi_Fej`.
  - `\label{lem:opial}`: `lem_opial`.
  - `\label{lem:quad}`: `lem_quad_nonneg`, `lem_quad_nonpos`.
- Section 1.2: `tangentResidual`, `fixedPointResidual`,
  `fixedPointResidual_le_mul_tangentResidual`, `fixedPointResidual_le_tangentResidual_of_le_one`,
  `tanfixres_counterexample_real`.
- Section 2 (`\label{thm:o-rates}` helpers): `tendsto_zero_of_exists_tendsto_of_summable_div`,
  `tendsto_zero_of_exists_tendsto_of_summable_div_nat`,
  `isLittleO_inv_of_tendsto_mul_zero`, `isLittleO_real_inv_of_tendsto_mul_zero`,
  `isBigO_inv_of_mul_le`.

## Formalization Notes

- Section 1.2: the bound $r_{\mathrm{fix}}(z) \le r_{\mathrm{tan}}(z)$
  requires $\gamma \le 1$ (proved in `fixedPointResidual_le_tangentResidual_of_le_one`) and can
  fail when $\gamma > 1$ (`tanfixres_counterexample_real`). The sharp general bound is
  $r_{\mathrm{fix}}(z) \le \gamma \, r_{\mathrm{tan}}(z)$
  (`fixedPointResidual_le_mul_tangentResidual`).
-/

@[expose] public section

open Filter Finset Real Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_11505

/-! ### Cesàro-Type Asymptotic Limit Lemma -/

section CesaroLimit

private noncomputable def cesaroWeight (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => (((k + 1 : ℕ) : ℝ) + a) / ((k + 1 : ℕ) : ℝ) * cesaroWeight a (k + 1)

private lemma cesaroWeight_succ {a : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    cesaroWeight a (k + 1) = ((k : ℝ) + a) / (k : ℝ) * cesaroWeight a k := by
  rcases k with _ | m
  · exact absurd hk (by omega)
  · rfl

private lemma cesaroWeight_ge_self {a : ℝ} (ha : 1 ≤ a) (k : ℕ) :
    (k : ℝ) ≤ cesaroWeight a k := by
  induction k with
  | zero => simp [cesaroWeight]
  | succ n ih =>
    rcases n with _ | m
    · simp [cesaroWeight]
    · rw [cesaroWeight_succ (Nat.succ_pos m)]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have h1 : (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) ≤
          (((m + 1 : ℕ) : ℝ) + a) / ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hm_pos.le
      have h2 : (0 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) := by positivity
      calc ((m + 1 + 1 : ℕ) : ℝ)
          = ((((m + 1 : ℕ) : ℝ) + 1) / ((m + 1 : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp
        _ ≤ ((((m + 1 : ℕ) : ℝ) + a) / ((m + 1 : ℕ) : ℝ)) * cesaroWeight a (m + 1) :=
            mul_le_mul h1 ih hm_pos.le (h2.trans h1)

private lemma cesaroWeight_mono_succ {a : ℝ} (ha : 1 ≤ a) (k : ℕ) :
    cesaroWeight a k ≤ cesaroWeight a (k + 1) := by
  rcases k with _ | m
  · simp [cesaroWeight]
  · rw [cesaroWeight_succ (Nat.succ_pos m)]
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hc_nn : 0 ≤ cesaroWeight a (m + 1) := hm_pos.le.trans (cesaroWeight_ge_self ha (m + 1))
    have hdiv : (1 : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + a) / ((m + 1 : ℕ) : ℝ) :=
      (one_le_div hm_pos).mpr (by linarith)
    calc cesaroWeight a (m + 1)
        = 1 * cesaroWeight a (m + 1) := (one_mul _).symm
      _ ≤ ((((m + 1 : ℕ) : ℝ) + a) / ((m + 1 : ℕ) : ℝ)) * cesaroWeight a (m + 1) :=
          mul_le_mul_of_nonneg_right hdiv hc_nn

private lemma cesaroWeight_smul_sub_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : ℝ} (ha : 1 ≤ a) (q : ℕ → H) (p : H) (k : ℕ) :
    cesaroWeight a (k + 1) • (q (k + 1) - p) - cesaroWeight a k • (q k - p) =
      (cesaroWeight a (k + 1) - cesaroWeight a k) •
        (q (k + 1) + ((k : ℝ) / a) • (q (k + 1) - q k) - p) := by
  rcases k with _ | m
  · simp [cesaroWeight]
  · have ha_ne : a ≠ 0 := by linarith
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [cesaroWeight_succ (Nat.succ_pos m)]
    set r : ℝ := ((m + 1 : ℕ) : ℝ)
    set w : ℝ := cesaroWeight a (m + 1)
    have hq_id : q (m + 1 + 1) + (r / a) • (q (m + 1 + 1) - q (m + 1)) - p =
        (1 + r / a) • (q (m + 1 + 1) - p) - (r / a) • (q (m + 1) - p) := by
      rw [show q (m + 1 + 1) - q (m + 1) = (q (m + 1 + 1) - p) - (q (m + 1) - p) by abel]
      rw [smul_sub, add_smul, one_smul]
      abel
    have hc1 : ((r + a) / r * w - w) * (1 + r / a) = (r + a) / r * w := by
      field_simp; ring
    have hc2 : ((r + a) / r * w - w) * (r / a) = w := by
      field_simp; ring
    calc ((r + a) / r * w) • (q (m + 1 + 1) - p) - w • (q (m + 1) - p)
        = (((r + a) / r * w - w) * (1 + r / a)) • (q (m + 1 + 1) - p) -
            (((r + a) / r * w - w) * (r / a)) • (q (m + 1) - p) := by
          rw [hc1, hc2]
      _ = ((r + a) / r * w - w) •
            ((1 + r / a) • (q (m + 1 + 1) - p) - (r / a) • (q (m + 1) - p)) := by
          simp only [mul_smul, smul_sub]
      _ = ((r + a) / r * w - w) •
            (q (m + 1 + 1) + (r / a) • (q (m + 1 + 1) - q (m + 1)) - p) := by
          rw [← hq_id]

/-- If $a \ge 1$ and $q_{k+1} + \frac{k}{a}(q_{k+1} - q_k) \to p$ in a real normed space, then
$q_k \to p$. -/
theorem lem_lim_u_k {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : ℝ} (ha : 1 ≤ a) {q : ℕ → H} {p : H}
    (hq : Tendsto (fun k : ℕ ↦ q (k + 1) + ((k : ℝ) / a) • (q (k + 1) - q k)) atTop (𝓝 p)) :
    Tendsto q atTop (𝓝 p) := by
  let g : ℕ → H := fun k ↦ q (k + 1) + ((k : ℝ) / a) • (q (k + 1) - q k)
  let f : ℕ → H := fun k ↦ cesaroWeight a k • (q k - p)
  rw [Metric.tendsto_atTop] at hq ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hq (ε / 2) (half_pos hε)
  let N : ℕ := max N₀ 1
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hg_bd : ∀ k ≥ N, ‖g k - p‖ ≤ ε / 2 := fun k hk ↦ by
    have hk0 : N₀ ≤ k := (le_max_left N₀ 1).trans hk
    simpa only [dist_eq_norm] using (hN₀ k hk0).le
  have htail : ∀ m : ℕ, ‖f (N + m)‖ ≤ ‖f N‖ + (ε / 2) * (cesaroWeight a (N + m) -
      cesaroWeight a N) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hdiff_nn : 0 ≤ cesaroWeight a (N + m + 1) - cesaroWeight a (N + m) :=
        sub_nonneg.mpr (cesaroWeight_mono_succ ha (N + m))
      have hstep : ‖f (N + m + 1) - f (N + m)‖ ≤
          (ε / 2) * (cesaroWeight a (N + m + 1) - cesaroWeight a (N + m)) := by
        dsimp only [f]
        rw [cesaroWeight_smul_sub_eq ha q p (N + m), norm_smul, Real.norm_of_nonneg hdiff_nn]
        calc (cesaroWeight a (N + m + 1) - cesaroWeight a (N + m)) * ‖g (N + m) - p‖
            ≤ (cesaroWeight a (N + m + 1) - cesaroWeight a (N + m)) * (ε / 2) :=
              mul_le_mul_of_nonneg_left (hg_bd (N + m) (Nat.le_add_right N m)) hdiff_nn
          _ = (ε / 2) * (cesaroWeight a (N + m + 1) - cesaroWeight a (N + m)) := mul_comm _ _
      calc ‖f (N + (m + 1))‖
          = ‖f (N + m) + (f (N + m + 1) - f (N + m))‖ := by
            rw [← add_assoc, add_sub_cancel]
        _ ≤ ‖f (N + m)‖ + ‖f (N + m + 1) - f (N + m)‖ := norm_add_le _ _
        _ ≤ (‖f N‖ + (ε / 2) * (cesaroWeight a (N + m) - cesaroWeight a N)) +
              (ε / 2) * (cesaroWeight a (N + m + 1) - cesaroWeight a (N + m)) :=
            add_le_add ih hstep
        _ = ‖f N‖ + (ε / 2) * (cesaroWeight a (N + (m + 1)) - cesaroWeight a N) := by
            rw [← Nat.add_assoc N m 1]; ring
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * ‖f N‖ / ε)
  refine ⟨max N M, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N M).trans hn
  have hnM : M ≤ n := (le_max_right N M).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos 0)
    (hN1.trans hnN))
  have hc_n_pos : 0 < cesaroWeight a n := hn_pos.trans_le (cesaroWeight_ge_self ha n)
  have hc_N_nn : 0 ≤ cesaroWeight a N :=
    (Nat.cast_nonneg N).trans (cesaroWeight_ge_self ha N)
  have hfn_le : cesaroWeight a n * ‖q n - p‖ ≤ ‖f N‖ + (ε / 2) * cesaroWeight a n := by
    have hmul := htail (n - N)
    rw [Nat.add_sub_of_le hnN] at hmul
    have hnorm_fn : ‖f n‖ = cesaroWeight a n * ‖q n - p‖ := by
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg hc_n_pos.le]
    have hdrop : (ε / 2) * (cesaroWeight a n - cesaroWeight a N) ≤ (ε / 2) * cesaroWeight a n :=
      mul_le_mul_of_nonneg_left (sub_le_self _ hc_N_nn) (half_pos hε).le
    linarith
  have hhalf_gt : ‖f N‖ < (ε / 2) * cesaroWeight a n := by
    have hlt : 2 * ‖f N‖ / ε < cesaroWeight a n :=
      hM.trans_le ((Nat.cast_le.mpr hnM).trans (cesaroWeight_ge_self ha n))
    have hmul := mul_lt_mul_of_pos_left hlt (half_pos hε)
    have hsimp : (ε / 2) * (2 * ‖f N‖ / ε) = ‖f N‖ := by field_simp
    rwa [hsimp] at hmul
  have hprod : ‖q n - p‖ * cesaroWeight a n < ε * cesaroWeight a n := by linarith
  rw [dist_eq_norm]
  exact lt_of_mul_lt_mul_right hprod hc_n_pos.le

/-- Shifted-index variant of `lem_lim_u_k`: if $a \ge 1$ and
$q_{k+1} + \frac{k+1}{a}(q_{k+1} - q_k) \to p$, then $q_k \to p$. -/
theorem lem_lim_u_k_succ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : ℝ} (ha : 1 ≤ a) {q : ℕ → H} {p : H}
    (hq : Tendsto (fun k : ℕ ↦
      q (k + 1) + (((k + 1 : ℕ) : ℝ) / a) • (q (k + 1) - q k)) atTop (𝓝 p)) :
    Tendsto q atTop (𝓝 p) := by
  let q' : ℕ → H := fun n ↦ q (n - 1)
  have hq' : Tendsto (fun k : ℕ ↦ q' (k + 1) + ((k : ℝ) / a) • (q' (k + 1) - q' k))
      atTop (𝓝 p) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [q', Nat.add_sub_cancel] using hq
  have hlim := lem_lim_u_k ha hq'
  rw [← tendsto_add_atTop_iff_nat 1] at hlim
  simpa only [q', Nat.add_sub_cancel] using hlim

end CesaroLimit

/-! ### Quasi-Fejér Monotonicity, Opial Lemma, and Quadratic Form Lemmas -/

section AuxiliaryLemmas

/-- Quasi-Fejér scalar convergence lemma: if $(a_k)$ is bounded below, $(b_k)$ and $(d_k)$ are
nonnegative with $\sum_k d_k < \infty$, and $a_{k+1} \le (1 + d_k) a_k - b_k$ for all $k$, then
$b$ is summable and $a$ converges to a finite real limit. -/
theorem lem_quasi_Fej {a b d : ℕ → ℝ} (ha_bdd : BddBelow (Set.range a))
    (hb : ∀ k, 0 ≤ b k) (hd : ∀ k, 0 ≤ d k) (hd_sum : Summable d)
    (hrec : ∀ k, a (k + 1) ≤ (1 + d k) * a k - b k) :
    Summable b ∧ ∃ l : ℝ, Tendsto a atTop (𝓝 l) := by
  let m : ℝ := min 0 (sInf (Set.range a))
  have hm_nonpos : m ≤ 0 := min_le_left _ _
  have hm_le : ∀ k, m ≤ a k := fun k ↦
    (min_le_right _ _).trans (csInf_le ha_bdd (Set.mem_range_self k))
  let u : ℕ → ℝ := fun k ↦ a k - m
  have hu : ∀ k, 0 ≤ u k := fun k ↦ sub_nonneg.mpr (hm_le k)
  have hrec' : ∀ k, u (k + 1) ≤ (1 + d k) * u k - b k + 0 := fun k ↦ by
    have hexp : (1 + d k) * u k - b k + 0 = (1 + d k) * a k - b k - m - d k * m := by
      dsimp only [u]; ring
    have hdm : d k * m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hd k) hm_nonpos
    dsimp only [u]
    linarith [hrec k]
  obtain ⟨-, hb_sum, -, l, -, hl⟩ :=
    robbins_siegmund_deterministic hu hd hb (fun _ ↦ le_rfl) hrec' hd_sum summable_zero
  refine ⟨hb_sum, l + m, ?_⟩
  have ha_eq : a = fun k ↦ u k + m := funext fun k ↦ by simp only [u, sub_add_cancel]
  rw [ha_eq]
  exact hl.add tendsto_const_nhds

/-- Opial's weak convergence lemma in a real Hilbert space: if $S \subseteq H$ is nonempty,
$\|z_k - z_*\|$ converges for every $z_* \in S$, and every weak sequential cluster point of
$(z_k)$ lies in $S$, then $(z_k)$ converges weakly to some $z_* \in S$. -/
theorem lem_opial {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {z : ℕ → H}
    (hdist : ∀ zStar ∈ S, ∃ l : ℝ, Tendsto (fun k ↦ ‖z k - zStar‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (z (φ k))) atTop (𝓝 (toWeakSpace ℝ H w)) → w ∈ S) :
    ∃ zStar ∈ S, Tendsto (fun k ↦ toWeakSpace ℝ H (z k)) atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
  have hbdd : Bornology.IsBounded (Set.range z) := by
    obtain ⟨z₀, hz₀⟩ := hS
    obtain ⟨l₀, hl₀⟩ := hdist z₀ hz₀
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hl₀).subset_closedBall (0 : ℝ)
    refine (Metric.isBounded_iff_subset_closedBall (0 : H)).mpr ⟨C + ‖z₀‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk : ‖z k - z₀‖ ≤ C := by
      have hmem := hC ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hmem
      exact hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z k‖ = ‖(z k - z₀) + z₀‖ := by abel_nf
      _ ≤ ‖z k - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ C + ‖z₀‖ := by linarith
  have huniq_cl : ∀ {φ ψ : ℕ → ℕ}, StrictMono φ → StrictMono ψ →
      ∀ {z₁ z₂ : H}, z₁ ∈ S → z₂ ∈ S →
      Tendsto (fun k ↦ toWeakSpace ℝ H (z (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)) →
      Tendsto (fun k ↦ toWeakSpace ℝ H (z (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂)) →
      z₁ = z₂ := fun {φ ψ} hφ hψ {z₁ z₂} hz₁ hz₂ hlim₁ hlim₂ ↦ by
    obtain ⟨l₁, hl₁⟩ := hdist z₁ hz₁
    obtain ⟨l₂, hl₂⟩ := hdist z₂ hz₂
    have hdiff : Tendsto (fun n ↦ ‖z n - z₁‖ ^ 2 - ‖z n - z₂‖ ^ 2) atTop
        (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
      (hl₁.pow 2).sub (hl₂.pow 2)
    have hid : ∀ w : H, ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 =
        ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := fun w ↦ by
      rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
      have hi : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
        rw [← inner_sub_right, real_inner_comm]
      linarith
    have hφ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, z (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₁) (innerSL ℝ (z₁ - z₂))
    have hψ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, z (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim₂) (innerSL ℝ (z₁ - z₂))
    have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦ (hid (z (φ k))).symm)
    have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
        ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦ (hid (z (ψ k))).symm)
    have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Set.range z)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨zStar, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hzStar_mem : zStar ∈ S := hcluster φ₀ hφ₀ zStar hlim₀
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ H (z n)) atTop (𝓝 (toWeakSpace ℝ H zStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨w, τ, hτ, hlim_w⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ z (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hw_mem : w ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ w hlim_w
    have hw_eq : w = zStar := huniq_cl hψ hφ₀ hw_mem hzStar_mem hlim_w hlim₀
    exact ⟨fun k ↦ σ (τ k), hw_eq ▸ hlim_w⟩
  exact ⟨zStar, hzStar_mem, hfull⟩

/-- Positive semidefiniteness of a quadratic form $a \|x\|^2 + 2b \langle x, y \rangle +
c \|y\|^2$ on a real inner product space when $a > 0$ and $b^2 - ac \le 0$. -/
theorem lem_quad_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 - a * c ≤ 0) (x y : H) :
    0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 := by
  have hid : a * (a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) =
      ‖a • x + b • y‖ ^ 2 + (a * c - b ^ 2) * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have hnonneg : 0 ≤ a * (a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) := by
    rw [hid]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hnonneg ha

/-- Negative semidefiniteness of a quadratic form $a \|x\|^2 + 2b \langle x, y \rangle +
c \|y\|^2$ on a real inner product space when $a < 0$ and $b^2 - ac \le 0$. -/
theorem lem_quad_nonpos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b c : ℝ} (ha : a < 0) (hdisc : b ^ 2 - a * c ≤ 0) (x y : H) :
    a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0 := by
  have h := lem_quad_nonneg (a := -a) (b := -b) (c := -c) (neg_pos.mpr ha) (by linarith) x y
  linarith

end AuxiliaryLemmas

/-! ### Tangent and Fixed-Point Residuals -/

section Residuals

/-- Tangent residual $r_{\mathrm{tan}}(z) = \mathrm{dist}(0, M(z) + F(z))$ for a set-valued
operator $M$ and single-valued operator $F$. -/
noncomputable def tangentResidual {H : Type*} [NormedAddCommGroup H]
    (M : H → Set H) (F : H → H) (z : H) : ℝ :=
  Metric.infDist (0 : H) {w | ∃ ξ ∈ M z, w = ξ + F z}

/-- Definitional unfolding of `tangentResidual`. -/
theorem tangentResidual_def {H : Type*} [NormedAddCommGroup H]
    (M : H → Set H) (F : H → H) (z : H) :
    tangentResidual M F z = Metric.infDist (0 : H) {w | ∃ ξ ∈ M z, w = ξ + F z} := rfl

/-- Nonnegativity of `tangentResidual`. -/
theorem tangentResidual_nonneg {H : Type*} [NormedAddCommGroup H]
    (M : H → Set H) (F : H → H) (z : H) :
    0 ≤ tangentResidual M F z :=
  Metric.infDist_nonneg

/-- Upper bound on `tangentResidual` by the norm of any $\xi + F(z)$ with $\xi \in M(z)$. -/
theorem tangentResidual_le_norm_of_mem {H : Type*} [NormedAddCommGroup H]
    {M : H → Set H} {F : H → H} {z ξ : H} (hξ : ξ ∈ M z) :
    tangentResidual M F z ≤ ‖ξ + F z‖ := by
  have hmem : ξ + F z ∈ {w | ∃ ξ' ∈ M z, w = ξ' + F z} := ⟨ξ, hξ, rfl⟩
  simpa only [tangentResidual_def, dist_zero_left] using
    Metric.infDist_le_dist_of_mem (x := (0 : H)) hmem

/-- Fixed-point residual $r_{\mathrm{fix}}(z) = \|z - J_{\gamma M}(z - \gamma F(z))\|$ for a
set-valued operator $M$, single-valued operator $F$, and step size $\gamma$. -/
noncomputable def fixedPointResidual {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : H → Set H) (F : H → H) (γ : ℝ) (z : H) : ℝ :=
  ‖z - MonotoneOperator.resolvent M γ (z - γ • F z)‖

/-- Definitional unfolding of `fixedPointResidual`. -/
theorem fixedPointResidual_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : H → Set H) (F : H → H) (γ : ℝ) (z : H) :
    fixedPointResidual M F γ z = ‖z - MonotoneOperator.resolvent M γ (z - γ • F z)‖ := rfl

/-- Nonnegativity of `fixedPointResidual`. -/
theorem fixedPointResidual_nonneg {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : H → Set H) (F : H → H) (γ : ℝ) (z : H) :
    0 ≤ fixedPointResidual M F γ z :=
  norm_nonneg _

/-- Sharp comparison between the fixed-point residual and tangent residual: for a maximally
monotone operator $M$ on a real Hilbert space, $\gamma > 0$, and $z$ with $M(z)$ nonempty,
$r_{\mathrm{fix}}(z) \le \gamma \, r_{\mathrm{tan}}(z)$. -/
theorem fixedPointResidual_le_mul_tangentResidual {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → Set H} (hM : MonotoneOperator.IsMaximalMonotone M)
    (F : H → H) {γ : ℝ} (hγ : 0 < γ) {z : H} (hz : (M z).Nonempty) :
    fixedPointResidual M F γ z ≤ γ * tangentResidual M F z := by
  let w : H := MonotoneOperator.resolvent M γ (z - γ • F z)
  obtain ⟨η, hη, hw_eq⟩ := hM.resolvent_spec hγ (z - γ • F z)
  have hzw_eq : z - w = γ • (η + F z) := by
    dsimp only [w] at hw_eq ⊢
    calc z - MonotoneOperator.resolvent M γ (z - γ • F z)
        = z - (z - γ • F z - γ • η) := by rw [← eq_sub_of_add_eq hw_eq]
      _ = γ • (η + F z) := by rw [smul_add]; abel
  have hS_ne : {u : H | ∃ ξ ∈ M z, u = ξ + F z}.Nonempty :=
    let ⟨ξ, hξ⟩ := hz
    ⟨ξ + F z, ξ, hξ, rfl⟩
  have hle_pt : ∀ u ∈ {u : H | ∃ ξ ∈ M z, u = ξ + F z},
      γ⁻¹ * fixedPointResidual M F γ z ≤ dist (0 : H) u := by
    rintro _ ⟨ξ, hξ, rfl⟩
    rw [dist_zero_left, fixedPointResidual_def]
    change γ⁻¹ * ‖z - w‖ ≤ ‖ξ + F z‖
    have hmono : 0 ≤ ⟪z - w, ξ - η⟫_ℝ := hM.isSetMonotone hξ hη
    have hη_eq : η = γ⁻¹ • (z - w) - F z := by
      rw [hzw_eq, inv_smul_smul₀ hγ.ne', add_sub_cancel_right]
    have hinner : γ⁻¹ * ‖z - w‖ ^ 2 ≤ ⟪z - w, ξ + F z⟫_ℝ := by
      rw [hη_eq] at hmono
      have hrew : ξ - (γ⁻¹ • (z - w) - F z) = (ξ + F z) - γ⁻¹ • (z - w) := by abel
      rw [hrew, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hmono
      linarith
    have hcs : γ⁻¹ * ‖z - w‖ ^ 2 ≤ ‖z - w‖ * ‖ξ + F z‖ :=
      hinner.trans (real_inner_le_norm _ _)
    rw [inv_mul_le_iff₀ hγ]
    rcases eq_or_lt_of_le (norm_nonneg (z - w)) with hzero | hpos
    · rw [← hzero]; positivity
    · have hmul : ‖z - w‖ * ‖z - w‖ ≤ ‖z - w‖ * (γ * ‖ξ + F z‖) := by
        have h' := mul_le_mul_of_nonneg_left hcs hγ.le
        have heq1 : γ * (γ⁻¹ * ‖z - w‖ ^ 2) = ‖z - w‖ * ‖z - w‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul, sq]
        have heq2 : γ * (‖z - w‖ * ‖ξ + F z‖) = ‖z - w‖ * (γ * ‖ξ + F z‖) := by ring
        linarith
      exact le_of_mul_le_mul_left hmul hpos
  have hinf : γ⁻¹ * fixedPointResidual M F γ z ≤ tangentResidual M F z :=
    (Metric.le_infDist hS_ne).mpr hle_pt
  calc fixedPointResidual M F γ z = γ * (γ⁻¹ * fixedPointResidual M F γ z) := by
        rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
    _ ≤ γ * tangentResidual M F z := mul_le_mul_of_nonneg_left hinf hγ.le

/-- When $0 < \gamma \le 1$, a maximally monotone operator $M$ on a real Hilbert space satisfies
$r_{\mathrm{fix}}(z) \le r_{\mathrm{tan}}(z)$ whenever $M(z)$ is nonempty. -/
theorem fixedPointResidual_le_tangentResidual_of_le_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {M : H → Set H} (hM : MonotoneOperator.IsMaximalMonotone M)
    (F : H → H) {γ : ℝ} (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) {z : H} (hz : (M z).Nonempty) :
    fixedPointResidual M F γ z ≤ tangentResidual M F z :=
  (fixedPointResidual_le_mul_tangentResidual hM F hγ_pos hz).trans
    (mul_le_of_le_one_left (tangentResidual_nonneg M F z) hγ_le)

/-- Counterexample showing that $r_{\mathrm{fix}}(z) \le r_{\mathrm{tan}}(z)$ can fail when
$\gamma > 1$, even under all standing assumptions of the monotone-inclusion problem ($M$ maximally
monotone, $F$ monotone and $L$-Lipschitz with $0 < \gamma < 1/(2L)$, $\mathrm{zer}(M+F) \ne
\emptyset$, and $M(z) \ne \emptyset$). -/
theorem tanfixres_counterexample_real :
    ∃ (M : ℝ → Set ℝ) (F : ℝ → ℝ) (γ L z : ℝ),
      MonotoneOperator.IsMaximalMonotone M ∧
      MonotoneOperator.IsSetMonotone (MonotoneOperator.ofFun F) ∧
      0 < L ∧ (∀ x y : ℝ, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧
      (MonotoneOperator.zeroSet (MonotoneOperator.opAdd M (MonotoneOperator.ofFun F))).Nonempty ∧
      0 < γ ∧ γ < 1 / (2 * L) ∧ (M z).Nonempty ∧
      tangentResidual M F z < fixedPointResidual M F γ z := by
  let M : ℝ → Set ℝ := MonotoneOperator.ofFun (0 : ℝ → ℝ)
  let F : ℝ → ℝ := fun x ↦ (1 / 10 : ℝ) * x
  refine ⟨M, F, 2, 1 / 10, 1, MonotoneOperator.isMaximalMonotone_zero, ?_, by norm_num,
    fun x y ↦ ?_, ⟨0, ?_⟩, by norm_num, by norm_num, ⟨0, rfl⟩, ?_⟩
  · intro x y _ _ hx hy
    rw [MonotoneOperator.mem_ofFun_iff] at hx hy
    subst hx hy
    simp only [RCLike.inner_apply, conj_trivial]
    dsimp only [F]
    nlinarith [sq_nonneg (x - y)]
  · rw [show F x - F y = (1 / 10 : ℝ) * (x - y) by dsimp [F]; ring, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  · rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
    refine ⟨0, rfl, 0, ?_, by simp⟩
    rw [MonotoneOperator.mem_ofFun_iff]
    dsimp only [F]
    norm_num
  · have hres : MonotoneOperator.resolvent M 2 (1 - (2 : ℝ) • F 1) =
        1 - 2 * ((1 / 10 : ℝ) * 1) := by
      have hM : MonotoneOperator.IsMaximalMonotone M := MonotoneOperator.isMaximalMonotone_zero
      symm
      rw [hM.eq_resolvent_iff_mem (by norm_num : (0 : ℝ) < 2)]
      change (2 : ℝ)⁻¹ • ((1 - (2 : ℝ) • F 1) - (1 - 2 * ((1 / 10 : ℝ) * 1))) ∈
        MonotoneOperator.ofFun (0 : ℝ → ℝ) (1 - 2 * ((1 / 10 : ℝ) * 1))
      rw [MonotoneOperator.mem_ofFun_iff]
      dsimp only [F]
      norm_num
    have htan : tangentResidual M F (1 : ℝ) = 1 / 10 := by
      rw [tangentResidual_def]
      have hset : {w : ℝ | ∃ ξ ∈ M (1 : ℝ), w = ξ + F 1} = {1 / 10} := by
        ext w
        rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨ξ, hξ, rfl⟩
          change ξ ∈ MonotoneOperator.ofFun (0 : ℝ → ℝ) 1 at hξ
          rw [MonotoneOperator.mem_ofFun_iff, Pi.zero_apply] at hξ
          dsimp only [F]
          linarith [hξ]
        · rintro rfl
          refine ⟨0, rfl, ?_⟩
          dsimp only [F]
          norm_num
      rw [hset, Metric.infDist_singleton, dist_zero_left, Real.norm_of_nonneg (by norm_num)]
    have hfix : fixedPointResidual M F 2 (1 : ℝ) = 1 / 5 := by
      rw [fixedPointResidual_def, hres]
      norm_num
    rw [htan, hfix]
    norm_num

end Residuals

/-! ### Asymptotics Helpers -/

section AsymptoticsHelpers

/-- If a nonnegative real sequence $(h_k)$ converges to $l$ and $\sum_k h_k / (k + 1)$ converges,
then $l = 0$. -/
theorem tendsto_zero_of_exists_tendsto_of_summable_div {h : ℕ → ℝ} {l : ℝ}
    (hh_nonneg : ∀ k, 0 ≤ h k) (hh_lim : Tendsto h atTop (𝓝 l))
    (hh_sum : Summable (fun k : ℕ ↦ h k / ((k : ℝ) + 1))) : l = 0 := by
  by_contra hl_ne
  have hl_nonneg : 0 ≤ l := ge_of_tendsto' hh_lim hh_nonneg
  have hl_pos : 0 < l := lt_of_le_of_ne hl_nonneg (Ne.symm hl_ne)
  have hev : ∀ᶠ k in atTop, l / 2 < h k := (tendsto_order.mp hh_lim).1 (l / 2) (half_lt_self hl_pos)
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  have hshift : Summable (fun k : ℕ ↦ h (k + K) / (((k + K : ℕ) : ℝ) + 1)) :=
    (summable_nat_add_iff K).mpr hh_sum
  have hcomp : Summable (fun k : ℕ ↦ (l / 2) * (1 / ((k + (K + 1) : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hshift
    have hk_le : l / 2 ≤ h (k + K) := (hK (k + K) (Nat.le_add_left K k)).le
    have hden_pos : (0 : ℝ) < ((k + K : ℕ) : ℝ) + 1 := by positivity
    have hden_eq : ((k + (K + 1) : ℕ) : ℝ) = ((k + K : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hden_eq, mul_one_div]
    exact div_le_div_of_nonneg_right hk_le hden_pos.le
  have hharm_shift : Summable (fun k : ℕ ↦ 1 / ((k + (K + 1) : ℕ) : ℝ)) := by
    simpa only [inv_mul_cancel_left₀ (half_pos hl_pos).ne'] using hcomp.mul_left (l / 2)⁻¹
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (K + 1)).mp hharm_shift)

/-- Variant of `tendsto_zero_of_exists_tendsto_of_summable_div` with denominator `k`. -/
theorem tendsto_zero_of_exists_tendsto_of_summable_div_nat {h : ℕ → ℝ} {l : ℝ}
    (hh_nonneg : ∀ k, 0 ≤ h k) (hh_lim : Tendsto h atTop (𝓝 l))
    (hh_sum : Summable (fun k : ℕ ↦ h k / (k : ℝ))) : l = 0 := by
  have hh_lim' : Tendsto (fun k : ℕ ↦ h (k + 1)) atTop (𝓝 l) :=
    hh_lim.comp (tendsto_add_atTop_nat 1)
  have hh_sum' : Summable (fun k : ℕ ↦ h (k + 1) / ((k : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hh_sum
  exact tendsto_zero_of_exists_tendsto_of_summable_div (fun k ↦ hh_nonneg (k + 1)) hh_lim' hh_sum'

/-- If $k \|x_k\| \to 0$ as $k \to \infty$, then $\|x_k\| = o(1/k)$. -/
theorem isLittleO_inv_of_tendsto_mul_zero {H : Type*} [SeminormedAddCommGroup H] {x : ℕ → H}
    (hx : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖x k‖) atTop (𝓝 0)) :
    (fun k : ℕ ↦ ‖x k‖) =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  have hev1 : ∀ᶠ k : ℕ in atTop, (k : ℝ) * ‖x k‖ < c := (tendsto_order.mp hx).2 c hc
  have hev2 : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
  filter_upwards [hev1, hev2] with k hk1 hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk2)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  exact (le_mul_inv_iff₀ hk_pos).mpr (by linarith)

/-- Real-valued version of `isLittleO_inv_of_tendsto_mul_zero`: if $k |r_k| \to 0$, then
$r_k = o(1/k)$. -/
theorem isLittleO_real_inv_of_tendsto_mul_zero {r : ℕ → ℝ}
    (hr : Tendsto (fun k : ℕ ↦ (k : ℝ) * |r k|) atTop (𝓝 0)) :
    r =o[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  have hr' : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖r k‖) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using hr
  have hlo := isLittleO_inv_of_tendsto_mul_zero hr'
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [hlo.bound hc] with k hk
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hk

/-- If $k \|x_k\| \le C$ for all $k \ge k_0$, then $\|x_k\| = O(1/k)$. -/
theorem isBigO_inv_of_mul_le {H : Type*} [SeminormedAddCommGroup H] {x : ℕ → H} {k₀ : ℕ}
    (hx : ∃ C : ℝ, ∀ k ≥ k₀, (k : ℝ) * ‖x k‖ ≤ C) :
    (fun k : ℕ ↦ ‖x k‖) =O[atTop] (fun k : ℕ ↦ (k : ℝ)⁻¹) := by
  obtain ⟨C, hC⟩ := hx
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max k₀ 1)] with k hk
  have hk0 : k₀ ≤ k := (le_max_left k₀ 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right k₀ 1).trans hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk1)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
  exact (le_mul_inv_iff₀ hk_pos).mpr (by linarith [hC k hk0])

end AsymptoticsHelpers

end Papers.arxiv_2412_11505
