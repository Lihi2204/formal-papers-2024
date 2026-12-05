module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, Henry D. Pfister, "On the
   maximal L1 influence of real-valued boolean functions", arXiv:2406.10772,
   https://arxiv.org/abs/2406.10772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10772.Hypercontractivity
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Maximal $L^1$ Influence of Real-Valued Boolean Functions

This module formalizes Lemma `lemma_limsup_properties` (`main.tex:458-490`), Theorem
`theorem_real_kkl` (`main.tex:60-76`, proved in Section 4, `main.tex:276-456`), the $p = 1/2$
Boolean KKL constant $1/2$ corollary (`main.tex:78-79`), and Equation
`equation_real_kkl_bounded` (`main.tex:80-86`) of *On the maximal L1 influence of real-valued
boolean functions* (`arXiv:2406.10772`) by Andrew J. Young and Henry D. Pfister.

## Main definitions

* `Papers.arxiv_2406_10772.maxL1Influence`: $\max_i \|f^{(i)}\|_1$.
* `Papers.arxiv_2406_10772.maxL2ToL1Ratio`:
  $\max_{i : f^{(i)} \ne 0} \|f^{(i)}\|_2^2 / \|f^{(i)}\|_1$.
* `Papers.arxiv_2406_10772.kklM0`: $M_0 = \limsup_{n \to \infty} \max_{i : f_n^{(i)} \ne 0}
  \|f_n^{(i)}\|_2^2 / \|f_n^{(i)}\|_1$ in `ℝ≥0∞`.
* `Papers.arxiv_2406_10772.kklC0`:
  $C_0 = \sup_{\alpha > 0} \frac{\tanh(\alpha / 2)}{\alpha - \ln \rho_2(\alpha)^2}$.
* `Papers.arxiv_2406_10772.kklRatio`:
  $\frac{\max_i \|f_n^{(i)}\|_1}{\mathrm{var}(f_n) \frac{\ln n}{n}}$.

## Main results

* `Papers.arxiv_2406_10772.lemma_limsup_properties_i`,
  `Papers.arxiv_2406_10772.lemma_limsup_properties_i_counterexample`,
  `Papers.arxiv_2406_10772.lemma_limsup_properties_ii`,
  `Papers.arxiv_2406_10772.lemma_limsup_properties_iii`: Lemma `lemma_limsup_properties`
  (`main.tex:458-490`).
* `Papers.arxiv_2406_10772.theorem_real_kkl`,
  `Papers.arxiv_2406_10772.theorem_real_kkl_i`,
  `Papers.arxiv_2406_10772.theorem_real_kkl_ii`,
  `Papers.arxiv_2406_10772.theorem_real_kkl_iii`: Theorem `theorem_real_kkl`
  (`main.tex:60-76`).
* `Papers.arxiv_2406_10772.theorem_kkl_boolean_one_half`: $p = 1/2$ Boolean corollary
  (`main.tex:78-79`).
* `Papers.arxiv_2406_10772.equation_real_kkl_bounded`: Equation `equation_real_kkl_bounded`
  (`main.tex:80-86`).
-/

public section

namespace Papers.arxiv_2406_10772

open Filter Set Cslib.BitString
open scoped BigOperators ENNReal Topology

section LimsupProperties

/-! ### Lemma `lemma_limsup_properties` (`main.tex:458-490`) -/

/-- Lemma `lemma_limsup_properties` part (i) (`main.tex:462-463`):
for any real sequence `x` with $\limsup_{n \to \infty} x_n \ne -\infty$ and any $\varepsilon > 0$,
eventually $x_n \le \limsup x + \varepsilon$ in `EReal`. -/
theorem lemma_limsup_properties_i (x : ℕ → ℝ)
    (hbot : Filter.limsup (fun n ↦ (x n : EReal)) atTop ≠ ⊥)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      (x n : EReal) ≤ Filter.limsup (fun m ↦ (x m : EReal)) atTop + (ε : EReal) := by
  set L := Filter.limsup (fun m ↦ (x m : EReal)) atTop with hL_def
  rcases eq_or_ne L ⊤ with htop | hntop
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [htop, EReal.top_add_coe]
    exact le_top
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, L = (r : EReal) := ⟨L.toReal, (EReal.coe_toReal hntop hbot).symm⟩
    have hlt : Filter.limsup (fun m ↦ (x m : EReal)) atTop < ((r + ε : ℝ) : EReal) := by
      rw [← hL_def, hr]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hev : ∀ᶠ n in atTop, (x n : EReal) < ((r + ε : ℝ) : EReal) :=
      Filter.eventually_lt_of_limsup_lt hlt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle := (hN n hn).le
    rw [EReal.coe_add] at hle
    rwa [hr]

/-- Counterexample showing that Lemma `lemma_limsup_properties` part (i) (`main.tex:462-463`)
requires $\limsup_{n \to \infty} x_n \ne -\infty$: for `x n = -n`, $\limsup x_n = -\infty$ and
$-\infty + 1 = -\infty < -n$ for all $n$. -/
theorem lemma_limsup_properties_i_counterexample :
    ¬ ∃ N : ℕ, ∀ n ≥ N,
      ((-(n : ℝ) : ℝ) : EReal) ≤
        Filter.limsup (fun m : ℕ ↦ ((-(m : ℝ) : ℝ) : EReal)) atTop + ((1 : ℝ) : EReal) := by
  have hbot : Filter.limsup (fun m : ℕ ↦ ((-(m : ℝ) : ℝ) : EReal)) atTop = ⊥ := by
    by_contra hne
    have hlt_r : ∀ r : ℝ, Filter.limsup (fun m : ℕ ↦ ((-(m : ℝ) : ℝ) : EReal)) atTop ≤
        (r : EReal) := by
      intro r
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      rw [Filter.eventually_atTop]
      obtain ⟨M, hM⟩ := exists_nat_gt (-r)
      refine ⟨M, fun n hn ↦ EReal.coe_le_coe_iff.mpr ?_⟩
      have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rcases eq_or_ne (Filter.limsup (fun m : ℕ ↦ ((-(m : ℝ) : ℝ) : EReal)) atTop) ⊤ with htop | hntop
    · have h0 := hlt_r 0
      rw [htop] at h0
      exact EReal.coe_ne_top 0 (top_le_iff.mp h0)
    · set L := Filter.limsup (fun m : ℕ ↦ ((-(m : ℝ) : ℝ) : EReal)) atTop
      have hL := hlt_r (L.toReal - 1)
      have hcoe : (L.toReal : EReal) = L := EReal.coe_toReal hntop hne
      have hL' : (L.toReal : EReal) ≤ ((L.toReal - 1 : ℝ) : EReal) := hcoe.trans_le hL
      linarith [EReal.coe_le_coe_iff.mp hL']
  rintro ⟨N, hN⟩
  have hle := hN N le_rfl
  rw [hbot, EReal.bot_add ((1 : ℝ) : EReal)] at hle
  exact EReal.coe_ne_bot (-(N : ℝ)) (le_bot_iff.mp hle)

/-- Nonnegative `ℝ≥0∞` version of Lemma `lemma_limsup_properties` part (i). -/
theorem lemma_limsup_properties_i_ennreal (x : ℕ → ℝ≥0∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, x n ≤ Filter.limsup x atTop + ε := by
  set L := Filter.limsup x atTop
  rcases eq_or_ne L ⊤ with htop | hntop
  · refine ⟨0, fun n _ ↦ ?_⟩
    rw [htop, top_add]
    exact le_top
  · have hlt : Filter.limsup x atTop < L + ε := ENNReal.lt_add_right hntop hε.ne'
    have hev : ∀ᶠ n in atTop, x n < L + ε := Filter.eventually_lt_of_limsup_lt hlt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, fun n hn ↦ (hN n hn).le⟩

/-- Lemma `lemma_limsup_properties` part (ii) (`main.tex:464-465`), proved in full generality
without requiring monotonicity or continuity of `f` on `(0, b]`: if $\limsup x_n < c$ in `EReal`
and $\lim_{t \downarrow 0} f(t) = c$, then for any $b > 0$ there exist $0 < \varepsilon < b$ and
$N \in \mathbb{N}$ such that $x_n \le f(\varepsilon)$ for all $n \ge N$. -/
theorem lemma_limsup_properties_ii (x : ℕ → ℝ) (c : EReal) {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ)
    (hlim : Tendsto (fun t ↦ (f t : EReal)) (𝓝[>] 0) (𝓝 c))
    (hlt : Filter.limsup (fun n ↦ (x n : EReal)) atTop < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε < b ∧ ∃ N : ℕ, ∀ n ≥ N, x n ≤ f ε := by
  obtain ⟨r, hLr, hrc⟩ := EReal.exists_between_coe_real hlt
  have hev_x : ∀ᶠ n in atTop, (x n : EReal) < (r : EReal) :=
    Filter.eventually_lt_of_limsup_lt hLr
  rw [Filter.eventually_atTop] at hev_x
  obtain ⟨N, hN⟩ := hev_x
  have hpre : {t : ℝ | (r : EReal) < (f t : EReal)} ∈ 𝓝[>] (0 : ℝ) :=
    hlim.eventually (Ioi_mem_nhds hrc)
  have hIoo : Ioo (0 : ℝ) b ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hb
  obtain ⟨ε, ⟨hε0, hεb⟩, hrε⟩ := Filter.nonempty_of_mem (Filter.inter_mem hIoo hpre)
  refine ⟨ε, hε0, hεb, N, fun n hn ↦ ?_⟩
  have h1 : x n < r := EReal.coe_lt_coe_iff.mp (hN n hn)
  have h2 : r < f ε := EReal.coe_lt_coe_iff.mp hrε
  linarith

/-- Lemma `lemma_limsup_properties` part (iii) (`main.tex:466-467`):
if every subsequence $\{x_{n_k}\}$ satisfies $\limsup_{k \to \infty} x_{n_k} \ge c$, then
$\liminf_{n \to \infty} x_n \ge c$. -/
theorem lemma_limsup_properties_iii (x : ℕ → ℝ) (c : EReal)
    (hsub : ∀ k : ℕ → ℕ, StrictMono k →
      c ≤ Filter.limsup (fun m ↦ (x (k m) : EReal)) atTop) :
    c ≤ Filter.liminf (fun n ↦ (x n : EReal)) atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hLr, hrc⟩ := EReal.exists_between_coe_real hlt
  have hfreq : ∃ᶠ n in atTop, (x n : EReal) < (r : EReal) :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hLr
  rw [Filter.frequently_atTop] at hfreq
  let step : ℕ → ℕ := fun m ↦ Classical.choose (hfreq m)
  have hstep_ge : ∀ m, m ≤ step m := fun m ↦ (Classical.choose_spec (hfreq m)).1
  have hstep_lt : ∀ m, (x (step m) : EReal) < (r : EReal) :=
    fun m ↦ (Classical.choose_spec (hfreq m)).2
  let k : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step (prev + 1))
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (k m)) (hstep_ge (k m + 1))
  have hk_lt : ∀ m, (x (k m) : EReal) ≤ (r : EReal) := by
    intro m
    cases m with
    | zero => exact (hstep_lt 0).le
    | succ m => exact (hstep_lt (k m + 1)).le
  have hls : Filter.limsup (fun m ↦ (x (k m) : EReal)) atTop ≤ (r : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hk_lt)
  exact not_lt_of_ge ((hsub k hk_strict).trans hls) hrc

/-- `ℝ≥0∞` version of Lemma `lemma_limsup_properties` part (iii). -/
theorem lemma_limsup_properties_iii_ennreal (x : ℕ → ℝ≥0∞) (c : ℝ≥0∞)
    (hsub : ∀ k : ℕ → ℕ, StrictMono k → c ≤ Filter.limsup (fun m ↦ x (k m)) atTop) :
    c ≤ Filter.liminf x atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hLr, hrc⟩ := exists_between hlt
  have hfreq : ∃ᶠ n in atTop, x n < r :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hLr
  rw [Filter.frequently_atTop] at hfreq
  let step : ℕ → ℕ := fun m ↦ Classical.choose (hfreq m)
  have hstep_ge : ∀ m, m ≤ step m := fun m ↦ (Classical.choose_spec (hfreq m)).1
  have hstep_lt : ∀ m, x (step m) < r := fun m ↦ (Classical.choose_spec (hfreq m)).2
  let k : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step (prev + 1))
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (k m)) (hstep_ge (k m + 1))
  have hk_lt : ∀ m, x (k m) ≤ r := by
    intro m
    cases m with
    | zero => exact (hstep_lt 0).le
    | succ m => exact (hstep_lt (k m + 1)).le
  have hls : Filter.limsup (fun m ↦ x (k m)) atTop ≤ r :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hk_lt)
  exact not_lt_of_ge ((hsub k hk_strict).trans hls) hrc

end LimsupProperties

section MainDefinitions

/-- Maximum $L^1$ influence $\max_{i \in [n]} \|f^{(i)}\|_1$ (`main.tex:65`). -/
noncomputable def maxL1Influence (p : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  if h : 0 < n then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin n ↦ pBiasedL1Influence p i f)
  else 0

/-- Maximum ratio $\max_{i : f^{(i)} \ne 0} \|f^{(i)}\|_2^2 / \|f^{(i)}\|_1$ (`main.tex:69`). -/
noncomputable def maxL2ToL1Ratio (p : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  let s := Finset.univ.filter (fun i : Fin n ↦ coordDiff p i f ≠ 0)
  if h : s.Nonempty then
    s.sup' h (fun i : Fin n ↦ pBiasedLpNorm p 2 (coordDiff p i f) ^ 2 / pBiasedL1Influence p i f)
  else 0

/-- The asymptotic ratio $M_0 = \limsup_{n \to \infty} \max_{i : f_n^{(i)} \ne 0}
\|f_n^{(i)}\|_2^2 / \|f_n^{(i)}\|_1$ in `ℝ≥0∞` (`main.tex:69`). -/
noncomputable def kklM0 (p : ℝ) (f : ∀ n : ℕ, (Fin n → Bool) → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun n ↦ ENNReal.ofReal (maxL2ToL1Ratio p (f n))) atTop

/-- The objective function inside $C_0$:
$\alpha \mapsto \frac{\tanh(\alpha / 2)}{\alpha - \ln \rho_2(\alpha)^2}$ (`main.tex:71`). -/
noncomputable def kklObj (ρ : ℝ → ℝ) (α : ℝ) : ℝ :=
  Real.tanh (α / 2) / (α - Real.log (rhoTwo ρ α ^ 2))

/-- The constant $C_0 = \sup_{\alpha > 0} \frac{\tanh(\alpha / 2)}{\alpha - \ln \rho_2(\alpha)^2}$
(`main.tex:71`). -/
noncomputable def kklC0 (ρ : ℝ → ℝ) : ℝ :=
  sSup (kklObj ρ '' Ioi 0)

/-- The normalized KKL ratio $\frac{\max_i \|f_n^{(i)}\|_1}{\mathrm{var}(f_n) \frac{\ln n}{n}}$
(`main.tex:65`). -/
noncomputable def kklRatio (p : ℝ) (f : ∀ n : ℕ, (Fin n → Bool) → ℝ) (n : ℕ) : ℝ :=
  maxL1Influence p (f n) / (pBiasedVar p (f n) * (Real.log n / n))

/-- Evaluation of `kklRatio` at an index `n` where `f n = g`. -/
theorem kklRatio_of_eq {p : ℝ} {f : ∀ n : ℕ, (Fin n → Bool) → ℝ} {n : ℕ}
    {g : (Fin n → Bool) → ℝ} (h : f n = g) :
    kklRatio p f n = maxL1Influence p g / (pBiasedVar p g * (Real.log n / n)) := by
  unfold kklRatio
  rw [h]

/-- Comparison bound on `kklM0` from a pointwise upper bound on `maxL2ToL1Ratio`. -/
theorem kklM0_le_limsup_of_le {p : ℝ} {f : ∀ n : ℕ, (Fin n → Bool) → ℝ} {g : ℕ → ℝ}
    (h : ∀ n, maxL2ToL1Ratio p (f n) ≤ g n) :
    kklM0 p f ≤ Filter.limsup (fun n ↦ ENNReal.ofReal (g n)) atTop := by
  unfold kklM0
  exact Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal (h n))
    (by isBoundedDefault) (by isBoundedDefault)

/-- Each coordinate $L^1$ influence is bounded above by the maximal $L^1$ influence. -/
theorem pBiasedL1Influence_le_maxL1Influence (p : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (i : Fin n) : pBiasedL1Influence p i f ≤ maxL1Influence p f := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  unfold maxL1Influence
  simp only [hn, ↓reduceDIte]
  exact Finset.le_sup' (fun j : Fin n ↦ pBiasedL1Influence p j f) (Finset.mem_univ i)

/-- The maximal $L^1$ influence is nonnegative for $p \in [0, 1]$. -/
theorem maxL1Influence_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) : 0 ≤ maxL1Influence p f := by
  unfold maxL1Influence
  split_ifs with hn
  · exact le_trans (pBiasedL1Influence_nonneg hp0 hp1 ⟨0, hn⟩ f)
      (Finset.le_sup' (fun j : Fin n ↦ pBiasedL1Influence p j f) (Finset.mem_univ ⟨0, hn⟩))
  · exact le_rfl

/-- If all coordinate $L^1$ influences equal `c` and `0 < n`, then `maxL1Influence p f = c`. -/
theorem maxL1Influence_eq_of_const {p : ℝ} {n : ℕ} (hn : 0 < n) (f : (Fin n → Bool) → ℝ) (c : ℝ)
    (hc : ∀ i : Fin n, pBiasedL1Influence p i f = c) : maxL1Influence p f = c := by
  unfold maxL1Influence
  simp only [hn, ↓reduceDIte]
  have hfun : (fun i : Fin n ↦ pBiasedL1Influence p i f) = fun _ ↦ c := funext hc
  rw [hfun]
  exact Finset.sup'_const _ c

/-- For `n = 0`, the maximal $L^1$ influence is `0`. -/
theorem maxL1Influence_zero (p : ℝ) (f : (Fin 0 → Bool) → ℝ) : maxL1Influence p f = 0 := by
  simp [maxL1Influence]

/-- Upper bound criterion for `maxL1Influence`. -/
theorem maxL1Influence_le_of_forall {p B : ℝ} {n : ℕ} (f : (Fin n → Bool) → ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i : Fin n, pBiasedL1Influence p i f ≤ B) : maxL1Influence p f ≤ B := by
  unfold maxL1Influence
  split_ifs with hn
  · exact Finset.sup'_le _ _ fun i _ ↦ hB i
  · exact hB0

/-- The maximum $L^2$-squared-to-$L^1$ influence ratio is nonnegative for $p \in [0, 1]$. -/
theorem maxL2ToL1Ratio_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) : 0 ≤ maxL2ToL1Ratio p f := by
  unfold maxL2ToL1Ratio
  dsimp only
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hnn : 0 ≤ pBiasedLpNorm p 2 (coordDiff p i f) ^ 2 / pBiasedL1Influence p i f :=
      div_nonneg (sq_nonneg _) (pBiasedL1Influence_nonneg hp0 hp1 i f)
    exact hnn.trans (Finset.le_sup'
      (fun j : Fin n ↦ pBiasedLpNorm p 2 (coordDiff p j f) ^ 2 / pBiasedL1Influence p j f) hi)
  · exact le_rfl

/-- Each active coordinate ratio $\|f^{(i)}\|_2^2 / \|f^{(i)}\|_1$ is bounded by
`maxL2ToL1Ratio p f`. -/
theorem ratio_le_maxL2ToL1Ratio {p : ℝ} {n : ℕ} (f : (Fin n → Bool) → ℝ) {i : Fin n}
    (hi : coordDiff p i f ≠ 0) :
    pBiasedLpNorm p 2 (coordDiff p i f) ^ 2 / pBiasedL1Influence p i f ≤ maxL2ToL1Ratio p f := by
  unfold maxL2ToL1Ratio
  dsimp only
  split_ifs with h
  · exact Finset.le_sup'
      (fun j : Fin n ↦ pBiasedLpNorm p 2 (coordDiff p j f) ^ 2 / pBiasedL1Influence p j f)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · exfalso
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Upper bound criterion for `maxL2ToL1Ratio`. -/
theorem maxL2ToL1Ratio_le_of_forall {p : ℝ} {n : ℕ} (f : (Fin n → Bool) → ℝ) {B : ℝ}
    (hB0 : 0 ≤ B)
    (hB : ∀ i : Fin n, coordDiff p i f ≠ 0 →
      pBiasedLpNorm p 2 (coordDiff p i f) ^ 2 / pBiasedL1Influence p i f ≤ B) :
    maxL2ToL1Ratio p f ≤ B := by
  unfold maxL2ToL1Ratio
  dsimp only
  split_ifs with h
  · rw [Finset.sup'_le_iff]
    intro i hi
    exact hB i (Finset.mem_filter.mp hi).2
  · exact hB0

/-- Pointwise bound $\|f^{(i)}\|_2^2 \le \mathrm{maxL2ToL1Ratio}(f) \cdot \|f^{(i)}\|_1$. -/
theorem pBiasedLpNorm_two_sq_le_maxL2ToL1Ratio_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) :
    pBiasedLpNorm p 2 (coordDiff p i f) ^ 2 ≤
      maxL2ToL1Ratio p f * pBiasedL1Influence p i f := by
  by_cases h0 : coordDiff p i f = 0
  · have h2 : pBiasedLpNorm p 2 (coordDiff p i f) = 0 :=
      (pBiasedLpNorm_eq_zero_iff hp0 hp1 (by norm_num) _).mpr h0
    have h1 : pBiasedL1Influence p i f = 0 := (pBiasedL1Influence_eq_zero_iff hp0 hp1 i f).mpr h0
    rw [h2, h1]; simp
  · have hl1_pos : 0 < pBiasedL1Influence p i f := (pBiasedL1Influence_pos_iff hp0 hp1 i f).mpr h0
    exact (div_le_iff₀ hl1_pos).mp (ratio_le_maxL2ToL1Ratio f h0)

/-- The maximum $L^2$-squared-to-$L^1$ ratio is bounded above by the supremum norm `supNorm f`. -/
theorem maxL2ToL1Ratio_le_supNorm {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) : maxL2ToL1Ratio p f ≤ supNorm f := by
  refine maxL2ToL1Ratio_le_of_forall f (supNorm_nonneg f) fun i hi ↦ ?_
  have hl1_pos : 0 < pBiasedL1Influence p i f := (pBiasedL1Influence_pos_iff hp0 hp1 i f).mpr hi
  rw [div_le_iff₀ hl1_pos]
  exact pBiasedLpNorm_two_sq_coordDiff_le_supNorm_mul_l1 hp0 hp1 i f

/-- For any non-constant $\{-1, 1\}$-valued function at $p = 1/2$, `maxL2ToL1Ratio (1/2) f = 1`. -/
theorem maxL2ToL1Ratio_eq_one_of_sign {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) (hvar : 0 < pBiasedVar (1 / 2) f) :
    maxL2ToL1Ratio (1 / 2) f = 1 := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hex : ∃ i : Fin n, coordDiff (1 / 2) i f ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum := sum_pBiasedLpNorm_two_sq_coordDiff hp0 hp1 f
    have hzero : ∑ i : Fin n, pBiasedLpNorm (1 / 2) 2 (coordDiff (1 / 2) i f) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [(pBiasedLpNorm_eq_zero_iff hp0 hp1 (by norm_num) _).mpr (hall i)]
      ring
    rw [hzero] at hsum
    have hvar_le : pBiasedVar (1 / 2) f ≤
        ∑ S : Finset (Fin n), (S.card : ℝ) * pBiasedFourierCoeff (1 / 2) f S ^ 2 := by
      rw [pBiasedVar_eq_sum_sq hp0 hp1]
      have hsub : Finset.univ.erase (∅ : Finset (Fin n)) ⊆ Finset.univ := Finset.erase_subset _ _
      refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ ↦ by positivity)
      have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
      have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      nlinarith [sq_nonneg (pBiasedFourierCoeff (1 / 2) f S)]
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  refine le_antisymm ?_ ?_
  · refine maxL2ToL1Ratio_le_of_forall f zero_le_one fun i hi ↦ ?_
    have hl1_pos : 0 < pBiasedL1Influence (1 / 2) i f :=
      (pBiasedL1Influence_pos_iff hp0 hp1 i f).mpr hi
    rw [pBiasedLpNorm_two_sq_coordDiff_eq_l1_of_sign hf i, div_self hl1_pos.ne']
  · have hl1_pos : 0 < pBiasedL1Influence (1 / 2) i₀ f :=
      (pBiasedL1Influence_pos_iff hp0 hp1 i₀ f).mpr hi₀
    have hle := ratio_le_maxL2ToL1Ratio f hi₀
    rwa [pBiasedLpNorm_two_sq_coordDiff_eq_l1_of_sign hf i₀, div_self hl1_pos.ne'] at hle

/-- Positivity of the KKL objective `kklObj ρ α` for `α > 0`. -/
theorem kklObj_pos {ρ : ℝ → ℝ} (hρ_pos : ∀ q, 2 ≤ q → 0 < ρ q) (hρ_le : ∀ q, 2 ≤ q → ρ q ≤ 1)
    {α : ℝ} (hα : 0 < α) : 0 < kklObj ρ α := by
  have hq : 2 ≤ Real.exp α + 1 := by linarith [Real.one_lt_exp_iff.mpr hα]
  have hrho_pos : 0 < rhoTwo ρ α := by rw [rhoTwo_apply]; exact hρ_pos _ hq
  have hrho_le : rhoTwo ρ α ≤ 1 := by rw [rhoTwo_apply]; exact hρ_le _ hq
  have hlog_nonpos : Real.log (rhoTwo ρ α ^ 2) ≤ 0 :=
    Real.log_nonpos (sq_nonneg _) (by nlinarith)
  have hden : 0 < α - Real.log (rhoTwo ρ α ^ 2) := by linarith
  have hnum : 0 < Real.tanh (α / 2) := by
    rw [Real.tanh_half_eq_exp_sub_one_div]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)) (by positivity)
  exact div_pos hnum hden

/-- Universal upper bound `kklObj ρ α ≤ 1 / 2` for `α > 0` when `0 < ρ ≤ 1`. -/
theorem kklObj_le_half {ρ : ℝ → ℝ} (hρ_pos : ∀ q, 2 ≤ q → 0 < ρ q) (hρ_le : ∀ q, 2 ≤ q → ρ q ≤ 1)
    {α : ℝ} (hα : 0 < α) : kklObj ρ α ≤ 1 / 2 := by
  have hq : 2 ≤ Real.exp α + 1 := by linarith [Real.one_lt_exp_iff.mpr hα]
  have hrho_pos : 0 < rhoTwo ρ α := by rw [rhoTwo_apply]; exact hρ_pos _ hq
  have hrho_le : rhoTwo ρ α ≤ 1 := by rw [rhoTwo_apply]; exact hρ_le _ hq
  have hlog_nonpos : Real.log (rhoTwo ρ α ^ 2) ≤ 0 :=
    Real.log_nonpos (sq_nonneg _) (by nlinarith)
  have hden : α ≤ α - Real.log (rhoTwo ρ α ^ 2) := by linarith
  have hth : Real.tanh (α / 2) ≤ α / 2 := Real.tanh_le_self (by linarith)
  unfold kklObj
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Any value of `kklObj ρ α` for `α > 0` is bounded above by the supremum `kklC0 ρ`. -/
theorem kklObj_le_kklC0 {ρ : ℝ → ℝ} (hρ_pos : ∀ q, 2 ≤ q → 0 < ρ q) (hρ_le : ∀ q, 2 ≤ q → ρ q ≤ 1)
    {α : ℝ} (hα : 0 < α) : kklObj ρ α ≤ kklC0 ρ := by
  refine le_csSup ?_ ⟨α, hα, rfl⟩
  refine ⟨1 / 2, ?_⟩
  rintro y ⟨β, hβ, rfl⟩
  exact kklObj_le_half hρ_pos hρ_le hβ

/-- Strict positivity of the KKL constant `kklC0 ρ`. -/
theorem kklC0_pos {ρ : ℝ → ℝ} (hρ_pos : ∀ q, 2 ≤ q → 0 < ρ q) (hρ_le : ∀ q, 2 ≤ q → ρ q ≤ 1) :
    0 < kklC0 ρ :=
  lt_of_lt_of_le (kklObj_pos hρ_pos hρ_le zero_lt_one) (kklObj_le_kklC0 hρ_pos hρ_le zero_lt_one)

/-- At $p = 1/2$ (where $\rho \equiv 1$), the supremum `kklC0 (fun _ ↦ 1)` equals $1 / 2$
(`main.tex:78`). -/
theorem kklC0_one_eq_half : kklC0 (fun _ ↦ 1) = 1 / 2 := by
  have hρ_pos : ∀ q : ℝ, 2 ≤ q → 0 < (1 : ℝ) := fun _ _ ↦ zero_lt_one
  have hρ_le : ∀ q : ℝ, 2 ≤ q → (1 : ℝ) ≤ 1 := fun _ _ ↦ le_rfl
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨kklObj (fun _ ↦ 1) 1, 1, zero_lt_one, rfl⟩ ?_
    rintro y ⟨α, hα, rfl⟩
    exact kklObj_le_half hρ_pos hρ_le hα
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlim : Tendsto (fun α : ℝ ↦ Real.tanh (α / 2) / α) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      have hderiv : HasDerivAt (fun α : ℝ ↦ Real.tanh (α / 2)) (1 / 2) 0 := by
        have h1 : HasDerivAt (fun α : ℝ ↦ Real.exp α - 1) 1 0 := by
          simpa using (Real.hasDerivAt_exp 0).sub_const 1
        have h2 : HasDerivAt (fun α : ℝ ↦ Real.exp α + 1) 1 0 := by
          simpa using (Real.hasDerivAt_exp 0).add_const 1
        have hdiv := h1.fun_div h2 (by norm_num)
        have heq : (fun α : ℝ ↦ (Real.exp α - 1) / (Real.exp α + 1)) =
            fun α : ℝ ↦ Real.tanh (α / 2) :=
          funext fun α ↦ (Real.tanh_half_eq_exp_sub_one_div α).symm
        rw [heq] at hdiv
        convert hdiv using 1
        norm_num
      have hslope := hderiv.tendsto_slope_zero_right
      have hslope' : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.tanh (t / 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
        simpa [Real.tanh_zero] using hslope
      exact hslope'.congr fun t ↦ by ring
    have hev : {α : ℝ | 1 / 2 - ε < Real.tanh (α / 2) / α} ∈ 𝓝[>] (0 : ℝ) :=
      hlim.eventually (Ioi_mem_nhds (by linarith))
    have hpos : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨α, hα, hgt⟩ := Filter.nonempty_of_mem (Filter.inter_mem hpos hev)
    have hobj : kklObj (fun _ ↦ 1) α = Real.tanh (α / 2) / α := by
      unfold kklObj
      rw [rhoTwo_apply]
      simp
    have hle := kklObj_le_kklC0 hρ_pos hρ_le hα
    rw [hobj] at hle
    have hgt' : 1 / 2 - ε < Real.tanh (α / 2) / α := hgt
    linarith

end MainDefinitions

section ProofOfRealKKL

/-! ### Proof of Theorem `theorem_real_kkl` (`main.tex:276-456`) -/

/-- Jensen's inequality step (`main.tex:360-375`): for $0 \le \gamma \le 1$ and $M > 0$ with
$\|g\|_2^2 \le M \|g\|_1$, we have $\|g\|_{1+\gamma}^2 \le \|g\|_1^{\frac{2}{1+\gamma}}
M^{\frac{2\gamma}{1+\gamma}}$. -/
private theorem lpNorm_one_add_sq_le_l1_mul_M {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p γ M : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hM : 0 < M)
    {g : (ι → Bool) → ℝ} (hbound : pBiasedLpNorm p 2 g ^ 2 ≤ M * pBiasedLpNorm p 1 g) :
    pBiasedLpNorm p (1 + γ) g ^ 2 ≤
      pBiasedLpNorm p 1 g ^ (2 / (1 + γ)) * M ^ (2 * γ / (1 + γ)) := by
  have h1γ : 0 < 1 + γ := by linarith
  by_cases hg : g = 0
  · subst hg
    have h0a : pBiasedLpNorm p (1 + γ) (0 : (ι → Bool) → ℝ) = 0 :=
      (pBiasedLpNorm_eq_zero_iff hp0 hp1 h1γ 0).mpr rfl
    have h0b : pBiasedLpNorm p 1 (0 : (ι → Bool) → ℝ) = 0 :=
      (pBiasedLpNorm_eq_zero_iff hp0 hp1 zero_lt_one 0).mpr rfl
    rw [h0a, h0b, zero_pow two_ne_zero, Real.zero_rpow (div_pos (by norm_num) h1γ).ne', zero_mul]
  · have hl1_pos : 0 < pBiasedLpNorm p 1 g := (pBiasedLpNorm_pos_iff hp0 hp1 zero_lt_one g).mpr hg
    set L1 := pBiasedLpNorm p 1 g
    have hL1_eq : L1 = ∑ x : ι → Bool, bernoulliWeight p x * |g x| := by
      simp [L1, pBiasedLpNorm_one, bernoulliAverage]
    let w : (ι → Bool) → ℝ := fun x ↦ bernoulliWeight p x * |g x| / L1
    have hw_nn : ∀ x ∈ (Finset.univ : Finset (ι → Bool)), 0 ≤ w x := fun x _ ↦
      div_nonneg (mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x) (abs_nonneg _)) hl1_pos.le
    have hw_sum : ∑ x : ι → Bool, w x = 1 := by
      simp only [w, ← Finset.sum_div, ← hL1_eq, div_self hl1_pos.ne']
    have hconc := Real.concaveOn_rpow hγ0 hγ1
    have hj := hconc.le_map_sum hw_nn hw_sum (fun x _ ↦ abs_nonneg (g x))
    simp only [smul_eq_mul] at hj
    have hlhs : ∑ x : ι → Bool, w x * |g x| ^ γ =
        bernoulliAverage p (fun x ↦ |g x| ^ (1 + γ)) / L1 := by
      unfold bernoulliAverage
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [w]
      have hpow : |g x| * |g x| ^ γ = |g x| ^ (1 + γ) := by
        rcases (abs_nonneg (g x)).eq_or_lt with h0 | hpos
        · rw [← h0, zero_mul, Real.zero_rpow h1γ.ne']
        · calc |g x| * |g x| ^ γ = |g x| ^ (1 : ℝ) * |g x| ^ γ := by rw [Real.rpow_one]
            _ = |g x| ^ (1 + γ) := (Real.rpow_add hpos 1 γ).symm
      rw [div_mul_eq_mul_div, mul_assoc, hpow]
    have hrhs_in : ∑ x : ι → Bool, w x * |g x| = pBiasedLpNorm p 2 g ^ 2 / L1 := by
      rw [pBiasedLpNorm_two_sq hp0.le hp1.le]
      unfold bernoulliAverage
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [w]
      rw [div_mul_eq_mul_div, mul_assoc, ← sq, sq_abs]
    rw [hlhs, hrhs_in] at hj
    have hratio : pBiasedLpNorm p 2 g ^ 2 / L1 ≤ M := (div_le_iff₀ hl1_pos).mpr hbound
    have hstep : bernoulliAverage p (fun x ↦ |g x| ^ (1 + γ)) ≤ L1 * M ^ γ := by
      have h1 : bernoulliAverage p (fun x ↦ |g x| ^ (1 + γ)) / L1 ≤ M ^ γ :=
        hj.trans (Real.rpow_le_rpow (div_nonneg (sq_nonneg _) hl1_pos.le) hratio hγ0)
      linarith [(div_le_iff₀ hl1_pos).mp h1]
    have hpow := Real.rpow_le_rpow
      (bernoulliAverage_nonneg hp0.le hp1.le fun x ↦ Real.rpow_nonneg (abs_nonneg (g x)) (1 + γ))
      hstep (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1γ.le)
    rw [← pBiasedLpNorm_sq_eq hp0.le hp1.le, Real.mul_rpow hl1_pos.le (Real.rpow_nonneg hM.le γ),
      ← Real.rpow_mul hM.le, show γ * (2 / (1 + γ)) = 2 * γ / (1 + γ) by ring] at hpow
    exact hpow

/-- Concavity lower bound on `x ↦ x e^{-β x}` for `1 ≤ k ≤ X` when `X > 1` and
`β > ln X / (X - 1)` (`main.tex:394-413`). -/
private theorem mul_exp_neg_ge_endpoint {β X k : ℝ} (hX : 1 < X) (hβ : Real.log X / (X - 1) < β)
    (hk1 : 1 ≤ k) (hkX : k ≤ X) :
    X * Real.exp (-β * X) ≤ k * Real.exp (-β * k) := by
  have hk_pos : 0 < k := by linarith
  have hX_pos : 0 < X := by linarith
  suffices hlog : Real.log X - β * X ≤ Real.log k - β * k by
    have h1 := Real.exp_le_exp.mpr hlog
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hX_pos, Real.exp_log hk_pos] at h1
    simpa only [div_eq_mul_inv, ← Real.exp_neg, neg_mul] using h1
  set t := (k - 1) / (X - 1)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hk_comb : (1 - t) * 1 + t * X = k := by
    simp only [t]
    field_simp [(show X - 1 ≠ 0 by linarith)]
    ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have hj := hconc.2 (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
    (show X ∈ Ioi 0 from hX_pos) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hk_comb, Real.log_one, mul_zero, zero_add] at hj
  have hbeta_mul : Real.log X < β * (X - 1) := (div_lt_iff₀ (by linarith)).mp hβ
  have hlin : Real.log X - β * X ≤ (1 - t) * (-β) + t * (Real.log X - β * X) := by
    have hdiff : (1 - t) * (-β) + t * (Real.log X - β * X) - (Real.log X - β * X) =
        (1 - t) * (β * (X - 1) - Real.log X) := by ring
    have hnn : 0 ≤ (1 - t) * (β * (X - 1) - Real.log X) :=
      mul_nonneg (sub_nonneg.mpr ht1) (by linarith)
    linarith
  have hcomb_lin : (1 - t) * (-β) + t * (Real.log X - β * X) = t * Real.log X - β * k := by
    linear_combination -β * hk_comb
  linarith

/-- Finite-`n` core inequality of Section 4 (`main.tex:310-426`): given the bounds at a single
fixed `n ≥ 2`, yields `ε / (1 - ε) ≤ exp(β a b) * a ^ th * n ^ (-th) * M ^ (-2 th)`. -/
private theorem real_kkl_finite_n_bound {p α₀ ε M : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα₀ : 0 < α₀) (hε1 : ε < 1) (hM_pos : 0 < M)
    {ρ : ℝ → ℝ} (hρ_pos : ∀ q, 2 ≤ q → 0 < ρ q) (hρ_le : ∀ q, 2 ≤ q → ρ q ≤ 1)
    {n : ℕ} (hn2 : 2 ≤ n) (g : (Fin n → Bool) → ℝ)
    (hhyper : ∀ (h : (Fin n → Bool) → ℝ) {q : ℝ}, 2 ≤ q →
      pBiasedLpNorm p q (pBiasedNoiseOp p (ρ q / √(q - 1)) h) ≤ pBiasedLpNorm p 2 h)
    (hvar : 0 < pBiasedVar p g)
    (hM : maxL2ToL1Ratio p g ≤ M)
    (hεth : ε < Real.tanh (α₀ / 2))
    (hX1 : 1 < (Real.tanh (α₀ / 2) - ε) / (α₀ - Real.log (rhoTwo ρ α₀ ^ 2)) * Real.log (n : ℝ))
    (hXβ : Real.log ((Real.tanh (α₀ / 2) - ε) / (α₀ - Real.log (rhoTwo ρ α₀ ^ 2)) *
        Real.log (n : ℝ)) /
      ((Real.tanh (α₀ / 2) - ε) / (α₀ - Real.log (rhoTwo ρ α₀ ^ 2)) * Real.log (n : ℝ) - 1) <
      α₀ - Real.log (rhoTwo ρ α₀ ^ 2))
    (hl1_all : ∀ i : Fin n, pBiasedL1Influence p i g ≤
      (1 / M) * (((Real.tanh (α₀ / 2) - ε) / (α₀ - Real.log (rhoTwo ρ α₀ ^ 2)) *
        (1 - ε) * pBiasedVar p g * Real.log (n : ℝ)) / (n : ℝ))) :
    ε / (1 - ε) ≤
      Real.exp ((Real.tanh (α₀ / 2) - ε) * Real.log (n : ℝ)) *
        ((Real.tanh (α₀ / 2) - ε) / (α₀ - Real.log (rhoTwo ρ α₀ ^ 2)) *
          (1 - ε) * pBiasedVar p g * Real.log (n : ℝ)) ^ Real.tanh (α₀ / 2) *
        (n : ℝ) ^ (-Real.tanh (α₀ / 2)) * M ^ (-2 * Real.tanh (α₀ / 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set th := Real.tanh (α₀ / 2)
  set β := α₀ - Real.log (rhoTwo ρ α₀ ^ 2)
  have hqα : 2 ≤ Real.exp α₀ + 1 := by linarith [Real.one_lt_exp_iff.mpr hα₀]
  have hrho_pos : 0 < rhoTwo ρ α₀ := by rw [rhoTwo_apply]; exact hρ_pos _ hqα
  have hrho_le : rhoTwo ρ α₀ ≤ 1 := by rw [rhoTwo_apply]; exact hρ_le _ hqα
  have hβ_pos : 0 < β := by
    have hlog : Real.log (rhoTwo ρ α₀ ^ 2) ≤ 0 := Real.log_nonpos (sq_nonneg _) (by nlinarith)
    linarith
  set c₀ := (th - ε) / β
  have hc₀_pos : 0 < c₀ := div_pos (by linarith) hβ_pos
  set a := c₀ * (1 - ε) * pBiasedVar p g * Real.log (n : ℝ)
  set b := 1 / ((1 - ε) * pBiasedVar p g)
  have ha_pos : 0 < a := mul_pos (mul_pos (mul_pos hc₀_pos (by linarith)) hvar) hlogn_pos
  have hb_pos : 0 < b := one_div_pos.mpr (mul_pos (by linarith) hvar)
  have hab_eq : a * b = c₀ * Real.log (n : ℝ) := by
    have h1e : 1 - ε ≠ 0 := by linarith
    simp only [a, b]
    field_simp [h1e, hvar.ne']
  have hl2_bound : ∀ i : Fin n, pBiasedLpNorm p 2 (coordDiff p i g) ^ 2 ≤ a / (n : ℝ) := by
    intro i
    have h1 := pBiasedLpNorm_two_sq_le_maxL2ToL1Ratio_mul hp0 hp1 g i
    have h2 : maxL2ToL1Ratio p g * pBiasedL1Influence p i g ≤ M * ((1 / M) * (a / (n : ℝ))) :=
      mul_le_mul hM (hl1_all i) (pBiasedL1Influence_nonneg hp0.le hp1.le i g) hM_pos.le
    calc pBiasedLpNorm p 2 (coordDiff p i g) ^ 2
        ≤ M * ((1 / M) * (a / (n : ℝ))) := h1.trans h2
      _ = a / (n : ℝ) := by field_simp [hM_pos.ne']
  -- Step 1: Fourier tail split Aset / Bset
  let Aset : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ a * b < (S.card : ℝ)
  let Bset : Finset (Finset (Fin n)) := Finset.univ.filter fun S ↦ 0 < S.card ∧ (S.card : ℝ) ≤ a * b
  have hI_le : ∑ S : Finset (Fin n), (S.card : ℝ) * pBiasedFourierCoeff p g S ^ 2 ≤ a := by
    rw [← sum_pBiasedLpNorm_two_sq_coordDiff hp0 hp1 g]
    calc ∑ i : Fin n, pBiasedLpNorm p 2 (coordDiff p i g) ^ 2
        ≤ ∑ _ : Fin n, (a / (n : ℝ)) := Finset.sum_le_sum fun i _ ↦ hl2_bound i
      _ = (n : ℝ) * (a / (n : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = a := mul_div_cancel₀ a hn_pos.ne'
  have hnuA : ∑ S ∈ Aset, pBiasedFourierCoeff p g S ^ 2 ≤ 1 / b := by
    have h1 : (a * b) * ∑ S ∈ Aset, pBiasedFourierCoeff p g S ^ 2 ≤
        ∑ S : Finset (Fin n), (S.card : ℝ) * pBiasedFourierCoeff p g S ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hS).2.le (sq_nonneg _)
    have h2 : a * b * ∑ S ∈ Aset, pBiasedFourierCoeff p g S ^ 2 ≤ a := h1.trans hI_le
    rw [le_div_iff₀ hb_pos]
    nlinarith [ha_pos]
  have hnuB : ε * pBiasedVar p g ≤ ∑ S ∈ Bset, pBiasedFourierCoeff p g S ^ 2 := by
    have hdisj : Disjoint Aset Bset := by
      rw [Finset.disjoint_left]
      intro S hA hB
      linarith [(Finset.mem_filter.mp hA).2, (Finset.mem_filter.mp hB).2.2]
    have hunion : Aset ∪ Bset = Finset.univ.erase ∅ := by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        and_true, Aset, Bset]
      constructor
      · rintro (hA | ⟨hpos, _⟩)
        · have hpos : 0 < S.card := by
            exact_mod_cast lt_trans (mul_pos ha_pos hb_pos) hA
          exact (Finset.card_pos.mp hpos).ne_empty
        · exact (Finset.card_pos.mp hpos).ne_empty
      · intro hne
        have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        rcases lt_or_ge (a * b) (S.card : ℝ) with hA | hB
        · exact Or.inl hA
        · exact Or.inr ⟨hpos, hB⟩
    have hvar_split : pBiasedVar p g =
        ∑ S ∈ Aset, pBiasedFourierCoeff p g S ^ 2 + ∑ S ∈ Bset, pBiasedFourierCoeff p g S ^ 2 := by
      rw [pBiasedVar_eq_sum_sq hp0 hp1, ← hunion, Finset.sum_union hdisj]
    have h1b : 1 / b = (1 - ε) * pBiasedVar p g := by simp only [b, one_div_one_div]
    linarith
  -- Step 2: Hypercontractivity + Jensen upper bound
  set δ := Real.exp (-(α₀ / 2))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_le : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδ_sq : δ ^ 2 = Real.exp (-α₀) := by
    simp only [δ, sq, ← Real.exp_add]; congr 1; ring
  have hrho1_eq : rhoOne ρ δ = rhoTwo ρ α₀ := by
    rw [rhoOne_apply, rhoTwo_apply, hδ_sq, one_div, Real.exp_neg, inv_inv]
  have hbase_eq : (rhoOne ρ δ * δ) ^ 2 = Real.exp (-β) := by
    rw [hrho1_eq, mul_pow, hδ_sq]
    simp only [β, neg_sub, Real.exp_sub, Real.exp_log (sq_pos_of_pos hrho_pos),
      div_eq_mul_inv, Real.exp_neg]
  have hupper_i : ∀ i : Fin n,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
        Real.exp (-β * (S.card : ℝ)) * pBiasedFourierCoeff p g S ^ 2 ≤
        ((1 / M) * (a / (n : ℝ))) ^ (2 / (1 + Real.exp (-α₀))) *
          M ^ (2 * Real.exp (-α₀) / (1 + Real.exp (-α₀))) := by
    intro i
    have hcor := corollary_p_hypercontractivity hp0 hp1 hδ_pos.le hδ_le
      (fun h {_} hq ↦ hhyper h hq) (coordDiff p i g)
    have hcor_sq : pBiasedLpNorm p 2 (pBiasedNoiseOp p (rhoOne ρ δ * δ) (coordDiff p i g)) ^ 2 ≤
        pBiasedLpNorm p (1 + δ ^ 2) (coordDiff p i g) ^ 2 :=
      pow_le_pow_left₀ (pBiasedLpNorm_nonneg hp0.le hp1.le 2 _) hcor 2
    have hlhs_eq : pBiasedLpNorm p 2
        (pBiasedNoiseOp p (rhoOne ρ δ * δ) (coordDiff p i g)) ^ 2 =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
          Real.exp (-β * (S.card : ℝ)) * pBiasedFourierCoeff p g S ^ 2 := by
      rw [pBiasedLpNorm_two_sq_noiseOp hp0 hp1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [lemma_expectation_spectrum_i hp0 hp1 i g S]
      split_ifs with hi
      · rw [pow_mul, hbase_eq, ← Real.exp_nat_mul, mul_comm (S.card : ℝ)]
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have hl1_eq : pBiasedLpNorm p 1 (coordDiff p i g) = pBiasedL1Influence p i g :=
      (pBiasedL1Influence_eq_lpNorm p i g).symm
    have hM_i : pBiasedLpNorm p 2 (coordDiff p i g) ^ 2 ≤
        M * pBiasedLpNorm p 1 (coordDiff p i g) := by
      rw [hl1_eq]
      exact (pBiasedLpNorm_two_sq_le_maxL2ToL1Ratio_mul hp0 hp1 g i).trans
        (mul_le_mul_of_nonneg_right hM (pBiasedL1Influence_nonneg hp0.le hp1.le i g))
    have hjens := lpNorm_one_add_sq_le_l1_mul_M hp0 hp1 (sq_nonneg δ) (by nlinarith) hM_pos hM_i
    have hmono : pBiasedLpNorm p 1 (coordDiff p i g) ^ (2 / (1 + δ ^ 2)) ≤
        ((1 / M) * (a / (n : ℝ))) ^ (2 / (1 + δ ^ 2)) := by
      rw [hl1_eq]
      exact Real.rpow_le_rpow (pBiasedL1Influence_nonneg hp0.le hp1.le i g) (hl1_all i)
        (div_nonneg (by norm_num) (by positivity))
    have hstep := (hlhs_eq ▸ hcor_sq).trans (hjens.trans
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hM_pos.le _)))
    simpa only [hδ_sq] using hstep
  have hupper_sum : ∑ S : Finset (Fin n),
      (S.card : ℝ) * Real.exp (-β * (S.card : ℝ)) * pBiasedFourierCoeff p g S ^ 2 ≤
      a ^ (1 + th) * (n : ℝ) ^ (-th) * M ^ (-2 * th) := by
    have hre : ∑ S : Finset (Fin n),
        (S.card : ℝ) * Real.exp (-β * (S.card : ℝ)) * pBiasedFourierCoeff p g S ^ 2 =
        ∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
          Real.exp (-β * (S.card : ℝ)) * pBiasedFourierCoeff p g S ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun i : Fin n ↦ i ∈ S) = S := by ext i; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hre]
    have hsum_le : (∑ i : Fin n, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ i ∈ S),
          Real.exp (-β * (S.card : ℝ)) * pBiasedFourierCoeff p g S ^ 2) ≤
        (n : ℝ) * (((1 / M) * (a / (n : ℝ))) ^ (2 / (1 + Real.exp (-α₀))) *
          M ^ (2 * Real.exp (-α₀) / (1 + Real.exp (-α₀)))) :=
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hupper_i i).trans_eq (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    refine hsum_le.trans_eq ?_
    have hth_eq : th = (1 - Real.exp (-α₀)) / (1 + Real.exp (-α₀)) := by
      simp only [th, Real.tanh_half_eq_exp_sub_one_div]
      have he : Real.exp α₀ * Real.exp (-α₀) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hne1 : Real.exp α₀ + 1 ≠ 0 := by positivity
      have hne2 : 1 + Real.exp (-α₀) ≠ 0 := by positivity
      field_simp [hne1, hne2]
      linear_combination 2 * he
    have hexp1 : 2 / (1 + Real.exp (-α₀)) = 1 + th := by
      rw [hth_eq]
      have hne : 1 + Real.exp (-α₀) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hexp2 : 2 * Real.exp (-α₀) / (1 + Real.exp (-α₀)) = 1 - th := by
      rw [hth_eq]
      have hne : 1 + Real.exp (-α₀) ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [hexp1, hexp2, Real.mul_rpow (one_div_nonneg.mpr hM_pos.le) (div_nonneg ha_pos.le hn_pos.le),
      Real.div_rpow ha_pos.le hn_pos.le, one_div, Real.inv_rpow hM_pos.le,
      ← Real.rpow_neg hM_pos.le, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
    have hn_comb : (n : ℝ) * (n : ℝ) ^ (-(1 + th)) = (n : ℝ) ^ (-th) := by
      calc (n : ℝ) * (n : ℝ) ^ (-(1 + th)) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 + th)) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + -(1 + th)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (-th) := by congr 1; ring
    have hM_comb : M ^ (-(1 + th)) * M ^ (1 - th) = M ^ (-2 * th) := by
      rw [← Real.rpow_add hM_pos]; congr 1; ring
    calc (n : ℝ) * (M ^ (-(1 + th)) * (a ^ (1 + th) * (n : ℝ) ^ (-(1 + th))) * M ^ (1 - th))
        = a ^ (1 + th) * ((n : ℝ) * (n : ℝ) ^ (-(1 + th))) * (M ^ (-(1 + th)) * M ^ (1 - th)) := by
          ring
      _ = a ^ (1 + th) * (n : ℝ) ^ (-th) * M ^ (-2 * th) := by rw [hn_comb, hM_comb]
  -- Step 3: Lower bound over Bset and combine
  have hlower_sum : (a * b * Real.exp (-β * (a * b))) *
      (∑ S ∈ Bset, pBiasedFourierCoeff p g S ^ 2) ≤
      ∑ S : Finset (Fin n),
        (S.card : ℝ) * Real.exp (-β * (S.card : ℝ)) * pBiasedFourierCoeff p g S ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
    have ⟨hposS, hleS⟩ := (Finset.mem_filter.mp hS).2
    have hk1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hposS
    have hpt := mul_exp_neg_ge_endpoint (hab_eq.symm ▸ hX1) (hab_eq.symm ▸ hXβ) hk1 hleS
    exact mul_le_mul_of_nonneg_right hpt (sq_nonneg _)
  have h1 : a * b * Real.exp (-β * (a * b)) * (ε * pBiasedVar p g) ≤
      a ^ (1 + th) * (n : ℝ) ^ (-th) * M ^ (-2 * th) :=
    (mul_le_mul_of_nonneg_left hnuB (by positivity)).trans (hlower_sum.trans hupper_sum)
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (Real.exp_pos (β * (a * b))).le ha_pos.le)
  have hlhs : Real.exp (β * (a * b)) / a * (a * b * Real.exp (-β * (a * b)) *
      (ε * pBiasedVar p g)) = ε / (1 - ε) := by
    have hexp_c : Real.exp (β * (a * b)) * Real.exp (-β * (a * b)) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have hbp : b * pBiasedVar p g = 1 / (1 - ε) := by
      simp only [b]; field_simp [hvar.ne']
    calc Real.exp (β * (a * b)) / a * (a * b * Real.exp (-β * (a * b)) * (ε * pBiasedVar p g))
        = (a / a) * (Real.exp (β * (a * b)) * Real.exp (-β * (a * b))) *
            (b * pBiasedVar p g) * ε := by ring
      _ = 1 * 1 * (1 / (1 - ε)) * ε := by rw [div_self ha_pos.ne', hexp_c, hbp]
      _ = ε / (1 - ε) := by ring
  have hrhs : Real.exp (β * (a * b)) / a * (a ^ (1 + th) * (n : ℝ) ^ (-th) * M ^ (-2 * th)) =
      Real.exp ((th - ε) * Real.log (n : ℝ)) * a ^ th * (n : ℝ) ^ (-th) * M ^ (-2 * th) := by
    have ha_split : a ^ (1 + th) = a * a ^ th := by
      rw [Real.rpow_add ha_pos, Real.rpow_one]
    have hβab : β * (a * b) = (th - ε) * Real.log (n : ℝ) := by
      rw [hab_eq]; simp only [c₀]; field_simp [hβ_pos.ne']
    rw [ha_split, hβab]
    field_simp [ha_pos.ne']
  linarith

/-- Core subsequence lower bound for fixed `α₀ > 0` (`main.tex:283-453`). -/
private theorem real_kkl_subseq_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ρ : ℝ → ℝ} (hρ_pos : ∀ q, 2 ≤ q → 0 < ρ q) (hρ_le : ∀ q, 2 ≤ q → ρ q ≤ 1)
    (hhyper : ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ) {q : ℝ}, 2 ≤ q →
      pBiasedLpNorm p q (pBiasedNoiseOp p (ρ q / √(q - 1)) g) ≤ pBiasedLpNorm p 2 g)
    (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n))
    (hvar_littleo : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar p (f n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε)
    {α₀ : ℝ} (hα₀ : 0 < α₀) (k : ℕ → ℕ) (hk : StrictMono k) :
    ENNReal.ofReal (kklObj ρ α₀) / kklM0 p f ≤
      Filter.limsup (fun m ↦ ENNReal.ofReal (kklRatio p f (k m))) atTop := by
  rcases eq_or_ne (kklM0 p f) ⊤ with hMtop | hMntop
  · rw [hMtop, ENNReal.div_top]; exact bot_le
  set M₀r : ℝ := (kklM0 p f).toReal
  have hM₀_nn : 0 ≤ M₀r := ENNReal.toReal_nonneg
  have hM₀_eq : kklM0 p f = ENNReal.ofReal M₀r := (ENNReal.ofReal_toReal hMntop).symm
  set th := Real.tanh (α₀ / 2)
  have hth_pos : 0 < th := by
    simp only [th, Real.tanh_half_eq_exp_sub_one_div]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα₀)) (by positivity)
  have hth_lt_one : th < 1 := Real.tanh_lt_one (α₀ / 2)
  have hqα : 2 ≤ Real.exp α₀ + 1 := by linarith [Real.one_lt_exp_iff.mpr hα₀]
  have hrho_pos : 0 < rhoTwo ρ α₀ := by rw [rhoTwo_apply]; exact hρ_pos _ hqα
  have hrho_le : rhoTwo ρ α₀ ≤ 1 := by rw [rhoTwo_apply]; exact hρ_le _ hqα
  set β := α₀ - Real.log (rhoTwo ρ α₀ ^ 2)
  have hβ_pos : 0 < β := by
    have hlog : Real.log (rhoTwo ρ α₀ ^ 2) ≤ 0 := Real.log_nonpos (sq_nonneg _) (by nlinarith)
    linarith
  have hobj_eq : kklObj ρ α₀ = th / β := rfl
  by_contra hlt
  push Not at hlt
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε < th ∧ ε < 1 ∧
      ∃ N₁ : ℕ, ∀ m ≥ N₁,
        kklRatio p f (k m) ≤ (1 / (M₀r + ε)) * ((th - ε) / β) * (1 - ε) := by
    set L := Filter.limsup (fun m ↦ ENNReal.ofReal (kklRatio p f (k m))) atTop
    have hL_ntop : L ≠ ⊤ := ne_top_of_lt hlt
    set Lr := L.toReal
    have hLr_nn : 0 ≤ Lr := ENNReal.toReal_nonneg
    have hL_eq : L = ENNReal.ofReal Lr := (ENNReal.ofReal_toReal hL_ntop).symm
    let g : ℝ → ℝ := fun ε ↦ (1 / (M₀r + ε)) * ((th - ε) / β) * (1 - ε)
    have hbound_lim : ∃ ε : ℝ, 0 < ε ∧ ε < th ∧ ε < 1 ∧ Lr < g ε := by
      rcases eq_or_lt_of_le hM₀_nn with hM0 | hMpos
      · have hlim : Tendsto g (𝓝[>] 0) atTop := by
          have hg_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε = ε⁻¹ * ((th - ε) / β * (1 - ε)) := by
            filter_upwards [self_mem_nhdsWithin] with ε _
            simp only [g, ← hM0, zero_add, one_div]; ring
          refine Tendsto.congr' (EventuallyEq.symm hg_eq) ?_
          have h1 : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
          have h2 : Tendsto (fun ε : ℝ ↦ (th - ε) / β * (1 - ε)) (𝓝[>] 0) (𝓝 (th / β)) := by
            have hc : ContinuousAt (fun ε : ℝ ↦ (th - ε) / β * (1 - ε)) 0 := by fun_prop
            simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
          exact Tendsto.atTop_mul_pos (div_pos hth_pos hβ_pos) h1 h2
        have h1 : {ε : ℝ | Lr < g ε} ∈ 𝓝[>] (0 : ℝ) :=
          hlim.eventually (Filter.eventually_gt_atTop Lr)
        have h2 : Ioo (0 : ℝ) (min th 1) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (lt_min hth_pos zero_lt_one)
        obtain ⟨ε, ⟨hε0, hεm⟩, hgt⟩ := Filter.nonempty_of_mem (Filter.inter_mem h2 h1)
        exact ⟨ε, hε0, lt_of_lt_of_le hεm (min_le_left _ _),
          lt_of_lt_of_le hεm (min_le_right _ _), hgt⟩
      · have hLr_lt : Lr < (th / β) / M₀r := by
          rw [hL_eq, hM₀_eq, hobj_eq, ← ENNReal.ofReal_div_of_pos hMpos] at hlt
          exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (div_pos hth_pos hβ_pos) hMpos)).mp hlt
        have hg_cont : ContinuousAt g 0 := by
          have hne : M₀r + 0 ≠ 0 := by linarith
          change ContinuousAt (fun ε ↦ (1 / (M₀r + ε)) * ((th - ε) / β) * (1 - ε)) 0
          fun_prop (disch := assumption)
        have hg0 : g 0 = (th / β) / M₀r := by simp [g]; ring
        have h1 : {ε : ℝ | Lr < g ε} ∈ 𝓝[>] (0 : ℝ) :=
          (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (Ioi_mem_nhds (hg0 ▸ hLr_lt))
        have h2 : Ioo (0 : ℝ) (min th 1) ∈ 𝓝[>] (0 : ℝ) :=
          Ioo_mem_nhdsGT (lt_min hth_pos zero_lt_one)
        obtain ⟨ε, ⟨hε0, hεm⟩, hgt⟩ := Filter.nonempty_of_mem (Filter.inter_mem h2 h1)
        exact ⟨ε, hε0, lt_of_lt_of_le hεm (min_le_left _ _),
          lt_of_lt_of_le hεm (min_le_right _ _), hgt⟩
    obtain ⟨ε, hε0, hεth, hε1, hLrg⟩ := hbound_lim
    have hL_lt_g : L < ENNReal.ofReal (g ε) := by
      rw [hL_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hLr_nn hLrg)).mpr hLrg
    have hev := Filter.eventually_lt_of_limsup_lt hL_lt_g
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₁, hN₁⟩ := hev
    refine ⟨ε, hε0, hεth, hε1, N₁, fun m hm ↦ ?_⟩
    exact (ENNReal.ofReal_le_ofReal_iff (lt_of_le_of_lt hLr_nn hLrg).le).mp (hN₁ m hm).le
  obtain ⟨ε, hε0, hεth, hε1, N₁, hN₁⟩ := hex_eps
  set M := M₀r + ε
  have hM_pos : 0 < M := by linarith
  have hM_ev : ∀ᶠ n in atTop, maxL2ToL1Ratio p (f n) ≤ M := by
    have hlt_M : kklM0 p f < ENNReal.ofReal M := by
      rw [hM₀_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by linarith)
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt_M] with n hn
    exact (ENNReal.ofReal_le_ofReal_iff hM_pos.le).mp hn.le
  set c₀ := (th - ε) / β
  have hc₀_pos : 0 < c₀ := div_pos (by linarith) hβ_pos
  have hlog_atTop : Tendsto (fun n : ℕ ↦ c₀ * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hc₀_pos (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hX_gt1 : ∀ᶠ n : ℕ in atTop, 1 < c₀ * Real.log (n : ℝ) :=
    hlog_atTop.eventually (Filter.eventually_gt_atTop 1)
  have hX_beta : ∀ᶠ n : ℕ in atTop,
      Real.log (c₀ * Real.log (n : ℝ)) / (c₀ * Real.log (n : ℝ) - 1) < β := by
    have hlim0 : Tendsto (fun X : ℝ ↦ Real.log X / (X - 1)) atTop (𝓝 0) := by
      have hlo := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
      have hsub : Tendsto (fun X : ℝ ↦ X / (X - 1)) atTop (𝓝 1) := by
        have heq : ∀ᶠ X : ℝ in atTop, X / (X - 1) = (1 - X⁻¹)⁻¹ := by
          filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with X hX
          have hX0 : X ≠ 0 := by linarith
          have hX1 : X - 1 ≠ 0 := by linarith
          field_simp [hX0, hX1]
        refine Tendsto.congr' (EventuallyEq.symm heq) ?_
        have h1 : Tendsto (fun X : ℝ ↦ 1 - X⁻¹) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_inv_atTop_zero
        simpa using h1.inv₀ (by norm_num)
      have hmul := hlo.mul hsub
      rw [zero_mul] at hmul
      refine Tendsto.congr' ?_ hmul
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with X hX
      have hX0 : X ≠ 0 := by linarith
      rw [Real.rpow_one]
      field_simp [hX0]
    exact (hlim0.comp hlog_atTop).eventually (Iio_mem_nhds hβ_pos)
  have hvar_small : ∀ᶠ n : ℕ in atTop, pBiasedVar p (f n) ≤ (n : ℝ) ^ (ε / 2) := by
    have hlo := (hvar_littleo (ε / 2) (half_pos hε0)).bound (c := 1) zero_lt_one
    filter_upwards [hlo, hvar_pos] with n hn hv
    rw [Real.norm_of_nonneg hv.le, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      one_mul] at hn
    exact hn
  set Cconst := th * Real.log (c₀ * (1 - ε)) - 2 * th * Real.log M
  have hrhs_neg : ∀ᶠ n : ℕ in atTop,
      -(ε / 2) * Real.log (n : ℝ) + th * Real.log (Real.log (n : ℝ)) + Cconst <
        Real.log (ε / (1 - ε)) := by
    have hlim_neg : Tendsto (fun n : ℕ ↦
        -(ε / 2) * Real.log (n : ℝ) + th * Real.log (Real.log (n : ℝ)) + Cconst)
        atTop atBot := by
      have h1 : Tendsto (fun x : ℝ ↦ -(ε / 2) * x + th * Real.log x + Cconst) atTop atBot := by
        have hdiv : Tendsto (fun x : ℝ ↦ th * (Real.log x / x)) atTop (𝓝 0) := by
          have hlo := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
          simpa [Real.rpow_one] using hlo.const_mul th
        have hfac : Tendsto (fun x : ℝ ↦ x * (-(ε / 2) + th * (Real.log x / x))) atTop atBot :=
          Tendsto.atTop_mul_neg (show -(ε / 2) + 0 < 0 by linarith) tendsto_id
            (tendsto_const_nhds.add hdiv)
        have hadd := Filter.tendsto_atBot_add_const_right atTop Cconst hfac
        refine Tendsto.congr' ?_ hadd
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        field_simp [hx.ne']
      exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact hlim_neg.eventually (Filter.eventually_lt_atBot _)
  have hk_atTop : Tendsto k atTop atTop := hk.tendsto_atTop
  have hall := (hk_atTop.eventually hvar_pos).and
    ((hk_atTop.eventually hM_ev).and
    ((hk_atTop.eventually hX_gt1).and
    ((hk_atTop.eventually hX_beta).and
    ((hk_atTop.eventually hvar_small).and
    ((hk_atTop.eventually hrhs_neg).and
    ((hk_atTop.eventually (Filter.eventually_ge_atTop 2)).and
    (Filter.eventually_ge_atTop N₁)))))))
  obtain ⟨m, hvm, hMm, hX1m, hXβm, hvs, hneg, hn2, hmN₁⟩ := hall.exists
  set n := k m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set a := c₀ * (1 - ε) * pBiasedVar p (f n) * Real.log (n : ℝ)
  have ha_pos : 0 < a := mul_pos (mul_pos (mul_pos hc₀_pos (by linarith)) hvm) hlogn_pos
  have hl1_bound : ∀ i : Fin n, pBiasedL1Influence p i (f n) ≤ (1 / M) * (a / (n : ℝ)) := by
    intro i
    have hden_pos : 0 < pBiasedVar p (f n) * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
    have hrat_m := hN₁ m hmN₁
    unfold kklRatio at hrat_m
    have h2 := (div_le_iff₀ hden_pos).mp hrat_m
    calc pBiasedL1Influence p i (f n) ≤ maxL1Influence p (f n) :=
          pBiasedL1Influence_le_maxL1Influence p (f n) i
      _ ≤ (1 / M * c₀ * (1 - ε)) * (pBiasedVar p (f n) * (Real.log (n : ℝ) / (n : ℝ))) := h2
      _ = (1 / M) * (a / (n : ℝ)) := by simp only [a]; ring
  have hcomb := real_kkl_finite_n_bound hp0 hp1 hα₀ hε1 hM_pos hρ_pos hρ_le hn2 (f n)
    (fun h {_} hq ↦ hhyper n h hq) hvm hMm hεth hX1m hXβm hl1_bound
  have hlog_le := Real.log_le_log (div_pos hε0 (by linarith)) hcomb
  have hlog_rhs : Real.log (Real.exp ((th - ε) * Real.log (n : ℝ)) * a ^ th *
        (n : ℝ) ^ (-th) * M ^ (-2 * th)) =
      (th - ε) * Real.log (n : ℝ) + th * Real.log a - th * Real.log (n : ℝ) -
        2 * th * Real.log M := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_rpow ha_pos, Real.log_rpow hn_pos, Real.log_rpow hM_pos]
    ring
  rw [hlog_rhs] at hlog_le
  have hloga : Real.log a = Real.log (c₀ * (1 - ε)) + Real.log (pBiasedVar p (f n)) +
      Real.log (Real.log (n : ℝ)) := by
    simp only [a]
    rw [Real.log_mul (by positivity) hlogn_pos.ne',
      Real.log_mul (by positivity) hvm.ne']
  have hlogv : Real.log (pBiasedVar p (f n)) ≤ (ε / 2) * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log hvm hvs
    rwa [Real.log_rpow hn_pos] at h1
  have hfinal : Real.log (ε / (1 - ε)) ≤
      -(ε / 2) * Real.log (n : ℝ) + th * Real.log (Real.log (n : ℝ)) + Cconst := by
    rw [hloga] at hlog_le
    simp only [Cconst]
    have h1 : th * Real.log (pBiasedVar p (f n)) ≤ th * ((ε / 2) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogv hth_pos.le
    have h2 : th * ((ε / 2) * Real.log (n : ℝ)) ≤ (ε / 2) * Real.log (n : ℝ) :=
      mul_le_of_le_one_left (by positivity) hth_lt_one.le
    linarith
  linarith

/-- **Theorem `theorem_real_kkl`** (`main.tex:60-76`):
for any $0 < p < 1$, any smoothing parameter $\rho$ with $p$-biased $(2, q)$-hypercontractivity
and $0 < \rho(q) \le 1$, and any sequence $f_n : \{-1, 1\}^n \to \mathbb{R}$ with strictly positive
variance $\mathrm{var}(f_n) = o(n^\varepsilon)$ for all $\varepsilon > 0$,
$$\liminf_{n \to \infty} \frac{\max_i \|f_n^{(i)}\|_1}{\mathrm{var}(f_n) \frac{\ln n}{n}}
  \ge \frac{C_0}{M_0}$$
in `ℝ≥0∞` (automatically handling $M_0 = 0$ as $+\infty$ and $M_0 = \infty$ as $0$). -/
theorem theorem_real_kkl {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ρ : ℝ → ℝ} (hρ_pos : ∀ q, 2 ≤ q → 0 < ρ q) (hρ_le : ∀ q, 2 ≤ q → ρ q ≤ 1)
    (hhyper : ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ) {q : ℝ}, 2 ≤ q →
      pBiasedLpNorm p q (pBiasedNoiseOp p (ρ q / √(q - 1)) g) ≤ pBiasedLpNorm p 2 g)
    (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n))
    (hvar_littleo : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar p (f n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε) :
    ENNReal.ofReal (kklC0 ρ) / kklM0 p f ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop := by
  have hfor_alpha : ∀ α₀ : ℝ, 0 < α₀ →
      ENNReal.ofReal (kklObj ρ α₀) / kklM0 p f ≤
        Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop := by
    intro α₀ hα₀
    exact lemma_limsup_properties_iii_ennreal _ _ fun k hk ↦
      real_kkl_subseq_ge hp0 hp1 hρ_pos hρ_le hhyper f hvar_pos hvar_littleo hα₀ k hk
  rcases eq_or_ne (kklM0 p f) ⊤ with hMtop | hMntop
  · rw [hMtop, ENNReal.div_top]; exact bot_le
  rcases eq_or_ne (kklM0 p f) 0 with hM0 | hMne0
  · have h1 := hfor_alpha 1 zero_lt_one
    rw [hM0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr
      (kklObj_pos hρ_pos hρ_le zero_lt_one)).ne'] at h1
    rw [hM0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr (kklC0_pos hρ_pos hρ_le)).ne']
    exact h1
  · rw [ENNReal.div_le_iff hMne0 hMntop]
    have hmul : ∀ α₀ : ℝ, 0 < α₀ →
        ENNReal.ofReal (kklObj ρ α₀) ≤
          Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop * kklM0 p f := by
      intro α₀ hα₀
      exact (ENNReal.div_le_iff hMne0 hMntop).mp (hfor_alpha α₀ hα₀)
    set R := Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop * kklM0 p f
    rcases eq_or_ne R ⊤ with hRtop | hRntop
    · rw [hRtop]; exact le_top
    · rw [← ENNReal.ofReal_toReal hRntop]
      refine ENNReal.ofReal_le_ofReal ?_
      refine csSup_le ⟨kklObj ρ 1, 1, zero_lt_one, rfl⟩ ?_
      rintro y ⟨α₀, hα₀, rfl⟩
      have hle := hmul α₀ hα₀
      rw [← ENNReal.ofReal_toReal hRntop] at hle
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

/-- Theorem `theorem_real_kkl` instantiated with smoothing parameter `(i)` (O'Donnell). -/
theorem theorem_real_kkl_i {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n))
    (hvar_littleo : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar p (f n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε) :
    ENNReal.ofReal (kklC0 (rhoODonnell p)) / kklM0 p f ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop :=
  theorem_real_kkl hp0 hp1 (fun _ _ ↦ rhoODonnell_pos hp0 hp1)
    (fun _ hq ↦ rhoODonnell_le_one hp0 hp1 hq)
    (fun _ g {_} hq ↦ theorem_p_hypercontractivity_i hp0 hp1 hq g) f hvar_pos hvar_littleo

/-- Theorem `theorem_real_kkl` instantiated with smoothing parameter `(ii)`
(Latała–Oleszkiewicz). -/
theorem theorem_real_kkl_ii {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n))
    (hvar_littleo : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar p (f n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε) :
    ENNReal.ofReal (kklC0 (rhoLatalaOleszkiewicz p)) / kklM0 p f ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop :=
  theorem_real_kkl hp0 hp1 (fun _ hq ↦ rhoLatalaOleszkiewicz_pos hp0 hp1 hq)
    (fun _ hq ↦ rhoLatalaOleszkiewicz_le_one hp0 hp1 hq)
    (fun _ g {_} hq ↦ theorem_p_hypercontractivity_ii hp0 hp1 hq g) f hvar_pos hvar_littleo

/-- Theorem `theorem_real_kkl` instantiated with smoothing parameter `(iii)`. -/
theorem theorem_real_kkl_iii {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n))
    (hvar_littleo : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar p (f n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε) :
    ENNReal.ofReal (kklC0 (fun _ ↦ rhoSimple p)) / kklM0 p f ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop :=
  theorem_real_kkl hp0 hp1 (fun _ _ ↦ rhoSimple_pos hp0 hp1)
    (fun _ _ ↦ rhoSimple_le_one hp0 hp1)
    (fun _ g {_} hq ↦ theorem_p_hypercontractivity_iii hp0 hp1 hq g) f hvar_pos hvar_littleo

/-- Explicit interpretation of the $M_0 = 0$ case (`main.tex:76`): when $M_0 = 0$, the
$\liminf$ exceeds every nonnegative constant $K$. -/
theorem theorem_real_kkl_of_M0_eq_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n))
    (hvar_littleo : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar p (f n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε)
    (hM0 : kklM0 p f = 0) (K : ℝ) :
    ENNReal.ofReal K ≤ Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop := by
  have h := theorem_real_kkl_iii hp0 hp1 f hvar_pos hvar_littleo
  have hc0 : 0 < kklC0 (fun _ ↦ rhoSimple p) :=
    kklC0_pos (fun _ _ ↦ rhoSimple_pos hp0 hp1) (fun _ _ ↦ rhoSimple_le_one hp0 hp1)
  rw [hM0, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hc0).ne'] at h
  exact le_top.trans h

/-! ### Corollaries in Section 2 (`main.tex:78-86`) -/

/-- Direct corollary of Theorem `theorem_real_kkl` for $p = 1/2$ and Boolean-valued functions
(`main.tex:78-79`): $M_0 = 1$, $C_0 = 1/2$, and $\liminf \ge 1/2$. -/
theorem theorem_kkl_boolean_one_half (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hbool : ∀ n x, f n x = 1 ∨ f n x = -1)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar (1 / 2) (f n)) :
    ENNReal.ofReal (1 / 2) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio (1 / 2) f n)) atTop := by
  have hsup : ∀ n, supNorm (f n) ≤ 1 := fun n ↦
    (supNorm_le_iff (f n)).mpr fun x ↦ by rcases hbool n x with h | h <;> rw [h] <;> norm_num
  have hvar_littleo : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar (1 / 2) (f n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε := by
    intro ε hε
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (Filter.eventually_ge_atTop (1 / c))] with n hn
    have hv_nn : 0 ≤ pBiasedVar (1 / 2) (f n) := pBiasedVar_nonneg (by norm_num) (by norm_num) _
    have hv_le : pBiasedVar (1 / 2) (f n) ≤ 1 :=
      (pBiasedVar_le_supNorm_sq (by norm_num) (by norm_num) _).trans
        (by nlinarith [hsup n, supNorm_nonneg (f n)])
    rw [Real.norm_of_nonneg hv_nn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)]
    have : 1 ≤ c * (n : ℝ) ^ ε := (div_le_iff₀' hc).mp hn
    linarith
  have hmain := theorem_real_kkl_iii (by norm_num) (by norm_num) f hvar_pos hvar_littleo
  have hC0 : kklC0 (fun _ ↦ rhoSimple (1 / 2)) = 1 / 2 := by
    have hfn : (fun _ : ℝ ↦ rhoSimple (1 / 2)) = fun _ : ℝ ↦ (1 : ℝ) :=
      funext fun _ ↦ rhoSimple_one_half
    rw [hfn, kklC0_one_eq_half]
  have hM0 : kklM0 (1 / 2) f = 1 := by
    unfold kklM0
    have heq : (fun n ↦ ENNReal.ofReal (maxL2ToL1Ratio (1 / 2) (f n))) =ᶠ[atTop] fun _ ↦ 1 := by
      filter_upwards [hvar_pos] with n hvn
      rw [maxL2ToL1Ratio_eq_one_of_sign (hbool n) hvn, ENNReal.ofReal_one]
    rw [Filter.limsup_congr heq, Filter.limsup_const]
  rw [hC0, hM0, div_one] at hmain
  exact hmain

/-- Numerical lower bound $\frac{9}{20} < \tanh(1/2)$ (`main.tex:84`). -/
theorem nine_div_twenty_lt_tanh_half : (9 / 20 : ℝ) < Real.tanh (1 / 2) := by
  rw [Real.tanh_half_eq_exp_sub_one_div]
  have he := Real.exp_one_gt_d9
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Strict lower bound version of Equation `equation_real_kkl_bounded` (`main.tex:80-86`),
giving an eventual pointwise inequality with the explicit constant $\frac{9}{20}$ for bounded
sequences of non-constant real-valued Boolean functions. -/
theorem eventually_maxL1Influence_ge_of_bounded {p B : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hB : 0 < B) (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hbound : ∀ n, supNorm (f n) ≤ B)
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n)) :
    ∀ᶠ n : ℕ in atTop,
      (9 / 20 : ℝ) * (1 / B) * (1 / (1 + |Real.log (p / (1 - p))|)) *
        (pBiasedVar p (f n) * (Real.log n / n)) ≤ maxL1Influence p (f n) := by
  have hvar_littleo : ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ pBiasedVar p (f n)) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ ε := by
    intro ε hε
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
      (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (Filter.eventually_ge_atTop (B ^ 2 / c))] with n hn
    have hv_nn : 0 ≤ pBiasedVar p (f n) := pBiasedVar_nonneg hp0.le hp1.le _
    have hv_le : pBiasedVar p (f n) ≤ B ^ 2 :=
      (pBiasedVar_le_supNorm_sq hp0.le hp1.le _).trans
        (pow_le_pow_left₀ (supNorm_nonneg _) (hbound n) 2)
    rw [Real.norm_of_nonneg hv_nn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) ε)]
    have : B ^ 2 ≤ c * (n : ℝ) ^ ε := (div_le_iff₀' hc).mp hn
    linarith
  have hmain := theorem_real_kkl_iii hp0 hp1 f hvar_pos hvar_littleo
  have hM0_le : kklM0 p f ≤ ENNReal.ofReal B := by
    unfold kklM0
    refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
    exact ENNReal.ofReal_le_ofReal ((maxL2ToL1Ratio_le_supNorm hp0 hp1 (f n)).trans (hbound n))
  have hC0_ge : Real.tanh (1 / 2) / (1 + |Real.log (p / (1 - p))|) ≤
      kklC0 (fun _ ↦ rhoSimple p) := by
    have h1 := kklObj_le_kklC0 (ρ := fun _ ↦ rhoSimple p)
      (fun _ _ ↦ rhoSimple_pos hp0 hp1) (fun _ _ ↦ rhoSimple_le_one hp0 hp1) zero_lt_one
    have hobj : kklObj (fun _ ↦ rhoSimple p) 1 =
        Real.tanh (1 / 2) / (1 + |Real.log (p / (1 - p))|) := by
      unfold kklObj
      rw [rhoTwo_apply, sub_eq_add_neg, neg_log_rhoSimple_sq hp0 hp1]
    rwa [hobj] at h1
  set D := 1 + |Real.log (p / (1 - p))|
  have hD_pos : 0 < D := by positivity
  have hth_pos : 0 < Real.tanh (1 / 2) := lt_trans (by norm_num) nine_div_twenty_lt_tanh_half
  have hstrict : ENNReal.ofReal ((9 / 20 : ℝ) * (1 / B) * (1 / D)) <
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop := by
    have hlt1 : (9 / 20 : ℝ) * (1 / B) * (1 / D) < Real.tanh (1 / 2) / D / B := by
      have hth := nine_div_twenty_lt_tanh_half
      have h1 : (9 / 20 : ℝ) / D < Real.tanh (1 / 2) / D := div_lt_div_of_pos_right hth hD_pos
      have h2 := div_lt_div_of_pos_right h1 hB
      linarith [show (9 / 20 : ℝ) * (1 / B) * (1 / D) = (9 / 20 : ℝ) / D / B by ring]
    have hle1 : ENNReal.ofReal (Real.tanh (1 / 2) / D / B) ≤
        ENNReal.ofReal (kklC0 (fun _ ↦ rhoSimple p)) / kklM0 p f := by
      rw [ENNReal.ofReal_div_of_pos hB]
      exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hC0_ge) hM0_le
    have hlt2 : ENNReal.ofReal ((9 / 20 : ℝ) * (1 / B) * (1 / D)) <
        ENNReal.ofReal (Real.tanh (1 / 2) / D / B) :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos (div_pos hth_pos hD_pos) hB)).mpr hlt1
    exact lt_of_lt_of_le (lt_of_lt_of_le hlt2 hle1) hmain
  have hev := Filter.eventually_lt_of_lt_liminf hstrict
  filter_upwards [hev, hvar_pos, Filter.eventually_ge_atTop 2] with n hlt hv hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hden_pos : 0 < pBiasedVar p (f n) * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
  have hrat_pos : 0 < kklRatio p f n := by
    have hpos_rhs : 0 < ENNReal.ofReal (kklRatio p f n) := lt_of_le_of_lt bot_le hlt
    exact ENNReal.ofReal_pos.mp hpos_rhs
  have hlt_r : (9 / 20 : ℝ) * (1 / B) * (1 / D) < kklRatio p f n :=
    (ENNReal.ofReal_lt_ofReal_iff hrat_pos).mp hlt
  unfold kklRatio at hlt_r
  exact (le_div_iff₀ hden_pos).mp hlt_r.le

/-- **Equation `equation_real_kkl_bounded`** (`main.tex:80-86`):
for any uniformly bounded sequence of real-valued Boolean functions with strictly positive variance,
$$\liminf_{n \to \infty} \frac{\max_i \|f_n^{(i)}\|_1}{\mathrm{var}(f_n) \frac{\ln n}{n}}
  \ge \frac{9}{20} \frac{1}{\sup_n \|f_n\|_\infty} \frac{1}{1 + |\ln(p / (1 - p))|}.$$ -/
theorem equation_real_kkl_bounded {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ∀ n : ℕ, (Fin n → Bool) → ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ supNorm (f n)))
    (hvar_pos : ∀ᶠ n in atTop, 0 < pBiasedVar p (f n)) :
    ENNReal.ofReal ((9 / 20 : ℝ) * (1 / (⨆ n, supNorm (f n))) *
        (1 / (1 + |Real.log (p / (1 - p))|))) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (kklRatio p f n)) atTop := by
  set B := ⨆ n, supNorm (f n)
  have hbound : ∀ n, supNorm (f n) ≤ B := fun n ↦ le_ciSup hbdd n
  obtain ⟨n₀, hn₀⟩ := hvar_pos.exists
  have hB_pos : 0 < B := by
    have hsn_pos : 0 < supNorm (f n₀) := by
      have hsq := pBiasedVar_le_supNorm_sq hp0.le hp1.le (f n₀)
      have hnn := supNorm_nonneg (f n₀)
      nlinarith
    exact lt_of_lt_of_le hsn_pos (hbound n₀)
  have hev := eventually_maxL1Influence_ge_of_bounded hp0 hp1 hB_pos f hbound hvar_pos
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev, hvar_pos, Filter.eventually_ge_atTop 2] with n hn hv hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hden_pos : 0 < pBiasedVar p (f n) * (Real.log (n : ℝ) / (n : ℝ)) := by positivity
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hden_pos).mpr hn)

end ProofOfRealKKL

end Papers.arxiv_2406_10772
