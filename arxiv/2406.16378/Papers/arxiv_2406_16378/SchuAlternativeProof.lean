module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. I. Bot, C. Zalinescu, "On a variant of
   Schu's lemma", arXiv:2406.16378, https://arxiv.org/abs/2406.16378. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Uniform.BallConvexity
public import PaperLib.Analysis.Convex.Uniform.SchuLemma
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Boț–Zălinescu Alternative Proof of Schu's Lemma and Classical Corollaries

This module formalizes the positive results and alternative proof presented by R. I. Boț and
C. Zălinescu in `arXiv:2406.16378` (*On a variant of Schu's lemma*):
1. The weight lower bound $\gamma^2 \le \lambda(1 - \lambda)$ for $\gamma = \min\{b, 1 - c\}$
   and $\lambda \in [b, c] \subseteq (0, 1)$, together with the quadratic uniform convexity
   inequality derived from Zălinescu's closed-ball quadratic convexity theorem.
2. Boț and Zălinescu's direct subsequence/$\limsup$ proof of Schu's lemma (`[Sch91, Lemma 1.3]`)
   in uniformly convex real seminormed and Banach spaces, in both extended-real and guarded
   real-valued $\limsup$ forms.
3. The classical corollaries recalled in the note: Dotson's lemma (`[Dot70, Lemma 3]` /
   `[SenDot74, p. 376]`), Zeidler's constant-weight criterion (`[Zei86, Problem 10.1(c)]`), and
   Takele and Krishna Reddy's symmetric-weight criterion (`[TakRed19, Lemma 2.1]`).

## Main declarations

* `Papers.arxiv_2406_16378.min_sq_le_mul_one_sub`: weight lower bound
  $(\min\{b, 1 - c\})^2 \le \lambda(1 - \lambda)$ for $\lambda \in [b, c]$.
* `Papers.arxiv_2406_16378.gamma_sq_modulus_le_norm_sq_combo`: inequality
  bounding $\gamma^2 \rho(\|x_n - y_n\|)$ by $t_n \|x_n\|^2 + (1 - t_n)\|y_n\|^2 -
  \|t_n x_n + (1 - t_n) y_n\|^2$.
* `Papers.arxiv_2406_16378.schu_lemma_alternative_proof`: Boț and Zălinescu's alternative proof
  of Schu's lemma via closed-ball quadratic uniform convexity and subsequence extraction.
* `Papers.arxiv_2406_16378.schu_lemma_banach`,
  `Papers.arxiv_2406_16378.schu_lemma_banach_real`: Schu's lemma in uniformly convex real
  normed spaces (`EReal` and guarded real `limsup` forms).
* `Papers.arxiv_2406_16378.dotson_lemma`,
  `Papers.arxiv_2406_16378.zeidler_const_weight_lemma`,
  `Papers.arxiv_2406_16378.takele_krishna_reddy_lemma`: Dotson's, Zeidler's, and
  Takele–Krishna Reddy's convergence criteria.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.16378`):
* Lines 59–65 (`[Sch91, Lemma 1.3]`): `schu_lemma_banach`, `schu_lemma_banach_real`.
* Lines 77–86 (`[Dot70, Lemma 3]`, `[SenDot74, p. 376]`): `dotson_lemma`.
* Lines 88–94 (`[Zei86, Problem 10.1(c)]`, `[TakRed19, Lemma 2.1]`):
  `zeidler_const_weight_lemma`, `takele_krishna_reddy_lemma`.
* Lines 204–240 & `\label{r1}`: `min_sq_le_mul_one_sub`,
  `gamma_sq_modulus_le_norm_sq_combo`, `schu_lemma_alternative_proof`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2406_16378

/-! ### 1. Weight Bound and Quadratic Inequality -/

section QuadraticInequality

/-- For `0 < b ≤ c < 1`, setting `γ := min b (1 - c)` yields `0 < γ` and
`γ ^ 2 ≤ lam * (1 - lam)` for every `lam ∈ [b, c]`. -/
theorem min_sq_le_mul_one_sub {b c lam : ℝ} (hb : 0 < b) :
    b ≤ c → c < 1 → lam ∈ Icc b c →
    0 < min b (1 - c) ∧ (min b (1 - c)) ^ 2 ≤ lam * (1 - lam) := by
  intro _ hc hlam
  set γ : ℝ := min b (1 - c)
  have hγ_pos : 0 < γ := lt_min hb (sub_pos.2 hc)
  have hγ_le_lam : γ ≤ lam := (min_le_left b (1 - c)).trans hlam.1
  have hγ_le_one_sub : γ ≤ 1 - lam :=
    (min_le_right b (1 - c)).trans (sub_le_sub_left hlam.2 1)
  have hsq : γ ^ 2 ≤ lam * (1 - lam) := by
    calc γ ^ 2 = γ * γ := sq γ
      _ ≤ lam * (1 - lam) := mul_le_mul hγ_le_lam hγ_le_one_sub hγ_pos.le (hb.le.trans hlam.1)
  exact ⟨hγ_pos, hsq⟩

/-- **Quadratic uniform convexity inequality**: in a uniformly convex real
seminormed space `E`, if `0 < b ≤ c < 1`, `γ := min b (1 - c)`, `R > 0`, `‖x n‖ ≤ R`,
`‖y n‖ ≤ R`, `t n ∈ [b, c]`, and `ρ : ℝ → ℝ` satisfies Zălinescu's closed-ball quadratic
inequality on `Metric.closedBall (0 : E) R`, then
`γ ^ 2 * ρ ‖x n - y n‖ ≤
  t n * ‖x n‖ ^ 2 + (1 - t n) * ‖y n‖ ^ 2 - ‖t n • x n + (1 - t n) • y n‖ ^ 2`
for every `n : ℕ`. -/
theorem gamma_sq_modulus_le_norm_sq_combo {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {b c R : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1)
    {ρ : ℝ → ℝ} (hρ_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ ρ t)
    (hineq : ∀ u v : E, ‖u‖ ≤ R → ‖v‖ ≤ R → ∀ lam ∈ Icc (0 : ℝ) 1,
      ‖lam • u + (1 - lam) • v‖ ^ 2 ≤
        lam * ‖u‖ ^ 2 + (1 - lam) * ‖v‖ ^ 2 - lam * (1 - lam) * ρ ‖u - v‖)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {x y : ℕ → E}
    (hx : ∀ n, ‖x n‖ ≤ R) (hy : ∀ n, ‖y n‖ ≤ R) (n : ℕ) :
    (min b (1 - c)) ^ 2 * ρ ‖x n - y n‖ ≤
      t n * ‖x n‖ ^ 2 + (1 - t n) * ‖y n‖ ^ 2 - ‖t n • x n + (1 - t n) • y n‖ ^ 2 := by
  have htn : t n ∈ Icc (0 : ℝ) 1 := ⟨hb.le.trans (ht n).1, (ht n).2.trans hc.le⟩
  have huc := hineq (x n) (y n) (hx n) (hy n) (t n) htn
  have hγ := (min_sq_le_mul_one_sub hb hbc hc (ht n)).2
  have hmul : (min b (1 - c)) ^ 2 * ρ ‖x n - y n‖ ≤
      t n * (1 - t n) * ρ ‖x n - y n‖ :=
    mul_le_mul_of_nonneg_right hγ (hρ_nonneg _ (norm_nonneg _))
  linarith

end QuadraticInequality

/-! ### 2. Boț–Zălinescu Alternative Proof of Schu's Lemma -/

section AlternativeProof

private lemma ereal_limsup_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {z : ℕ → E} {a : ℝ} (ha : 0 ≤ a)
    (hz : Filter.limsup (fun n ↦ (‖z n‖ : EReal)) atTop ≤ (a : EReal)) :
    Filter.limsup (fun n ↦ (‖z n‖ ^ 2 : EReal)) atTop ≤ (a ^ 2 : EReal) := by
  rw [limsup_le_iff]
  intro y hy
  induction y with
  | bot => exact absurd hy not_lt_bot
  | top => exact Eventually.of_forall fun n ↦ EReal.coe_lt_top _
  | coe r =>
    have har : a ^ 2 < r := EReal.coe_lt_coe_iff.1 hy
    have hr_pos : 0 < r := lt_of_le_of_lt (sq_nonneg a) har
    have ha_lt_sqrt : a < Real.sqrt r := by
      rw [← Real.sqrt_sq ha]
      exact Real.sqrt_lt_sqrt (sq_nonneg a) har
    have hev := eventually_lt_of_limsup_lt (hz.trans_lt (EReal.coe_lt_coe_iff.2 ha_lt_sqrt))
    refine hev.mono fun n hn ↦ EReal.coe_lt_coe_iff.2 ?_
    have hn' : ‖z n‖ < Real.sqrt r := EReal.coe_lt_coe_iff.1 hn
    have hsq : ‖z n‖ ^ 2 < (Real.sqrt r) ^ 2 := by nlinarith [norm_nonneg (z n)]
    rwa [Real.sq_sqrt hr_pos.le] at hsq

private lemma ereal_limsup_subseq_le {f : ℕ → ℝ} {M : ℝ} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hf : Filter.limsup (fun n ↦ (f n : EReal)) atTop ≤ (M : EReal)) :
    Filter.limsup (fun k ↦ (f (φ k) : EReal)) atTop ≤ (M : EReal) := by
  rw [limsup_le_iff]
  intro y hy
  induction y with
  | bot => exact absurd hy not_lt_bot
  | top => exact Eventually.of_forall fun k ↦ EReal.coe_lt_top _
  | coe r =>
    have hMr : M < r := EReal.coe_lt_coe_iff.1 hy
    have hev := eventually_lt_of_limsup_lt (hf.trans_lt (EReal.coe_lt_coe_iff.2 hMr))
    exact hφ.eventually hev

/-- **Boț–Zălinescu alternative proof of Schu's lemma (`arXiv:2406.16378`, lines 204–240)**:
starting from `limsup ‖x n‖ ≤ a`, `limsup ‖y n‖ ≤ a`, and `‖t n • x n + (1 - t n) • y n‖ → a`
with `t n ∈ [b, c]` (`0 < b ≤ c < 1`), choose `R > 0` bounding `‖x n‖` and `‖y n‖` for all `n`,
apply Zălinescu's closed-ball quadratic convexity theorem to obtain inequality,
and extract a subsequence along which `‖x_{n_k} - y_{n_k}‖ ≥ ε > 0` to derive the
contradiction `γ ^ 2 * ρ ε ≤ a ^ 2 - a ^ 2 = 0`. -/
theorem schu_lemma_alternative_proof {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] {b c a : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1)
    (ha : 0 ≤ a) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {x y : ℕ → E}
    (hx : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal))
    (hy : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal))
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) := by
  have hx_ev : ∀ᶠ n in atTop, ‖x n‖ ≤ a + 1 := by
    have hev := eventually_lt_of_limsup_lt (hx.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one a)))
    exact hev.mono fun n hn ↦ (EReal.coe_lt_coe_iff.1 hn).le
  have hy_ev : ∀ᶠ n in atTop, ‖y n‖ ≤ a + 1 := by
    have hev := eventually_lt_of_limsup_lt (hy.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one a)))
    exact hev.mono fun n hn ↦ (EReal.coe_lt_coe_iff.1 hn).le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hx_ev.and hy_ev)
  let M : ℝ := ∑ i ∈ Finset.range N₀, (‖x i‖ + ‖y i‖)
  set R : ℝ := a + 1 + M
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hR_pos : 0 < R := by linarith
  have hxR : ∀ n, ‖x n‖ ≤ R := by
    intro n
    rcases le_or_gt N₀ n with hn | hn
    · linarith [(hN₀ n hn).1]
    · have hle : ‖x n‖ ≤ M := by
        have hmem : n ∈ Finset.range N₀ := Finset.mem_range.2 hn
        have hterm : ‖x n‖ ≤ ‖x n‖ + ‖y n‖ := le_add_of_nonneg_right (norm_nonneg _)
        exact hterm.trans (Finset.single_le_sum (fun i _ ↦ add_nonneg (norm_nonneg _)
          (norm_nonneg _)) hmem)
      linarith
  have hyR : ∀ n, ‖y n‖ ≤ R := by
    intro n
    rcases le_or_gt N₀ n with hn | hn
    · linarith [(hN₀ n hn).2]
    · have hle : ‖y n‖ ≤ M := by
        have hmem : n ∈ Finset.range N₀ := Finset.mem_range.2 hn
        have hterm : ‖y n‖ ≤ ‖x n‖ + ‖y n‖ := le_add_of_nonneg_left (norm_nonneg _)
        exact hterm.trans (Finset.single_le_sum (fun i _ ↦ add_nonneg (norm_nonneg _)
          (norm_nonneg _)) hmem)
      linarith
  obtain ⟨ρ, hmono, hρ0, hineq⟩ :=
    UniformConvexSpace.exists_strictMono_norm_sq_le_closedBall E hR_pos
  have hρ_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ ρ r := by
    intro r hr
    rw [← hρ0]
    exact hmono.monotoneOn (by simp : (0 : ℝ) ∈ Ici 0) (by simp [hr] : r ∈ Ici 0) hr
  set γ : ℝ := min b (1 - c)
  have hγ_pos : 0 < γ := (min_sq_le_mul_one_sub hb hbc hc (ht 0)).1
  have hr1 : ∀ n, γ ^ 2 * ρ ‖x n - y n‖ ≤
      t n * ‖x n‖ ^ 2 + (1 - t n) * ‖y n‖ ^ 2 - ‖t n • x n + (1 - t n) • y n‖ ^ 2 :=
    gamma_sq_modulus_le_norm_sq_combo hb hbc hc hρ_nonneg hineq ht hxR hyR
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∀ N : ℕ, ∃ n ≥ N, ε ≤ ‖x n - y n‖ := by
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact ⟨n, hn, hdist⟩
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hfreq')
  have hρε_pos : 0 < ρ ε := by
    rw [← hρ0]
    exact hmono (by simp : (0 : ℝ) ∈ Ici 0) (by simp [hε.le] : ε ∈ Ici 0) hε
  set κ : ℝ := γ ^ 2 * ρ ε
  have hκ_pos : 0 < κ := mul_pos (sq_pos_of_pos hγ_pos) hρε_pos
  have hx_sq : Filter.limsup (fun n ↦ (‖x n‖ ^ 2 : EReal)) atTop ≤ (a ^ 2 : EReal) :=
    ereal_limsup_norm_sq_le ha hx
  have hy_sq : Filter.limsup (fun n ↦ (‖y n‖ ^ 2 : EReal)) atTop ≤ (a ^ 2 : EReal) :=
    ereal_limsup_norm_sq_le ha hy
  have hlim_sq : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖ ^ 2) atTop (𝓝 (a ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp hlim
  have hx_sub_sq : Filter.limsup (fun k ↦ (‖x (φ k)‖ ^ 2 : EReal)) atTop ≤ (a ^ 2 : EReal) :=
    ereal_limsup_subseq_le hφ_mono.tendsto_atTop hx_sq
  have hy_sub_sq : Filter.limsup (fun k ↦ (‖y (φ k)‖ ^ 2 : EReal)) atTop ≤ (a ^ 2 : EReal) :=
    ereal_limsup_subseq_le hφ_mono.tendsto_atTop hy_sq
  have hlim_sub_sq :
      Tendsto (fun k ↦ ‖t (φ k) • x (φ k) + (1 - t (φ k)) • y (φ k)‖ ^ 2) atTop (𝓝 (a ^ 2)) :=
    hlim_sq.comp hφ_mono.tendsto_atTop
  have hlt_sq : a ^ 2 < a ^ 2 + κ / 4 := by linarith
  have hev_x : ∀ᶠ k in atTop, ‖x (φ k)‖ ^ 2 ≤ a ^ 2 + κ / 4 := by
    have hev := eventually_lt_of_limsup_lt (hx_sub_sq.trans_lt (EReal.coe_lt_coe_iff.2 hlt_sq))
    exact hev.mono fun k hk ↦ (EReal.coe_lt_coe_iff.1 hk).le
  have hev_y : ∀ᶠ k in atTop, ‖y (φ k)‖ ^ 2 ≤ a ^ 2 + κ / 4 := by
    have hev := eventually_lt_of_limsup_lt (hy_sub_sq.trans_lt (EReal.coe_lt_coe_iff.2 hlt_sq))
    exact hev.mono fun k hk ↦ (EReal.coe_lt_coe_iff.1 hk).le
  have hev_mid :
      ∀ᶠ k in atTop, a ^ 2 - κ / 4 <
        ‖t (φ k) • x (φ k) + (1 - t (φ k)) • y (φ k)‖ ^ 2 :=
    hlim_sub_sq.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨k, hxk, hyk, hmidk⟩ := (hev_x.and (hev_y.and hev_mid)).exists
  have hρ_le : ρ ε ≤ ρ ‖x (φ k) - y (φ k)‖ :=
    hmono.monotoneOn (by simp [hε.le] : ε ∈ Ici 0)
      (by simp [norm_nonneg] : ‖x (φ k) - y (φ k)‖ ∈ Ici 0) (hφ_ge k)
  have hlhs : κ ≤ γ ^ 2 * ρ ‖x (φ k) - y (φ k)‖ :=
    mul_le_mul_of_nonneg_left hρ_le (sq_nonneg γ)
  have htn0 : 0 ≤ t (φ k) := hb.le.trans (ht (φ k)).1
  have htn1 : 0 ≤ 1 - t (φ k) := sub_nonneg.2 ((ht (φ k)).2.trans hc.le)
  have hcomb : t (φ k) * ‖x (φ k)‖ ^ 2 + (1 - t (φ k)) * ‖y (φ k)‖ ^ 2 ≤
      a ^ 2 + κ / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hxk htn0
    have h2 := mul_le_mul_of_nonneg_left hyk htn1
    linarith
  have hrhs := hr1 (φ k)
  linarith

end AlternativeProof

/-! ### 3. Schu's Lemma (1991) and Classical Specializations -/

section ClassicalResults

/-- **Schu's Lemma (`[Sch91, Lemma 1.3]`, lines 59–65)**: if `(E, ‖·‖)` is a uniformly convex
real normed space (in particular, a uniformly convex Banach space), `0 < b < c < 1`, `a ≥ 0`,
`t n ∈ [b, c]` for all `n`, `limsup ‖x n‖ ≤ a`, `limsup ‖y n‖ ≤ a`, and
`‖t n • x n + (1 - t n) • y n‖ → a`, then `‖x n - y n‖ → 0`. -/
theorem schu_lemma_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {b c a : ℝ} (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (ha : 0 ≤ a) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {x y : ℕ → E}
    (hx : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal))
    (hy : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal))
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) :=
  UniformConvexSpace.tendsto_norm_sub_zero_of_limsup_le_of_lt hb hbc hc ha ht hx hy hlim

/-- Guarded real-valued `limsup` formulation of Schu's lemma (`[Sch91, Lemma 1.3]`) in a
uniformly convex real normed space with explicit eventual upper-boundedness guards. -/
theorem schu_lemma_banach_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {b c a : ℝ} (hb : 0 < b) (hbc : b < c) (hc : c < 1)
    (ha : 0 ≤ a) {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc b c) {x y : ℕ → E}
    (hx_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖x n‖))
    (hy_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖y n‖))
    (hx : Filter.limsup (fun n ↦ ‖x n‖) atTop ≤ a)
    (hy : Filter.limsup (fun n ↦ ‖y n‖) atTop ≤ a)
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) :=
  UniformConvexSpace.tendsto_norm_sub_zero_of_limsup_le_real
    hb hbc.le hc ha ht hx_bdd hy_bdd hx hy hlim

/-- **Dotson's Lemma (`[Dot70, Lemma 3, p. 68]`, lines 77–83)**: in a uniformly convex real normed
space `E` (in particular, a uniformly convex Banach space), if `0 < a < b < 1`, `t n ∈ [a, b]`,
`‖w n‖ ≤ 1`, `‖y n‖ ≤ 1` for all `n`, and `‖(1 - t n) • w n + t n • y n‖ → 1`, then
`‖w n - y n‖ → 0`. -/
theorem dotson_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc a b) {w y : ℕ → E}
    (hw : ∀ n, ‖w n‖ ≤ 1) (hy : ∀ n, ‖y n‖ ≤ 1)
    (hlim : Tendsto (fun n ↦ ‖(1 - t n) • w n + t n • y n‖) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ‖w n - y n‖) atTop (𝓝 0) := by
  have hlim' : Tendsto (fun n ↦ ‖t n • y n + (1 - t n) • w n‖) atTop (𝓝 1) := by
    simpa only [add_comm] using hlim
  have h := UniformConvexSpace.tendsto_norm_sub_zero_of_ball ha hab.le hb ht hy hw hlim'
  simpa only [norm_sub_rev] using h

/-- **Zeidler's Problem 10.1(c) (`[Zei86, p. 484]`, lines 88–90)**: constant-weight `t ∈ (0, 1)`
specialization of Schu's lemma in a uniformly convex real normed space. -/
theorem zeidler_const_weight_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {t a : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    {x y : ℕ → E}
    (hx : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal))
    (hy : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal))
    (hlim : Tendsto (fun n ↦ ‖t • x n + (1 - t) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) :=
  UniformConvexSpace.tendsto_norm_sub_zero_of_const_weight_of_limsup_le ht ha hx hy hlim

/-- **Takele–Krishna Reddy's Lemma 2.1 (`[TakRed19, Lemma 2.1]`, lines 90–94)**: symmetric
interval `t n ∈ [ε, 1 - ε]` (`ε ∈ (0, 1)`) specialization of Schu's lemma in a uniformly convex
real normed space. -/
theorem takele_krishna_reddy_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {ε a : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a)
    {t : ℕ → ℝ} (ht : ∀ n, t n ∈ Icc ε (1 - ε)) {x y : ℕ → E}
    (hx : Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal))
    (hy : Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal))
    (hlim : Tendsto (fun n ↦ ‖t n • x n + (1 - t n) • y n‖) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0) :=
  UniformConvexSpace.tendsto_norm_sub_zero_of_symmetric_weight hε ha ht hx hy hlim

end ClassicalResults

end Papers.arxiv_2406_16378
