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

public import PaperLib.Analysis.ModularSpace.Basic
public import PaperLib.Analysis.ModularSpace.UniformConvex
public import PaperLib.Geometry.Metric.UniformHyperbolic.SchuLemma
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Topology.MetricSpace.CATZero

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Counterexamples and Refutations of Erroneous Variants of Schu's Lemma

This module formalizes Examples 1 and 2 (`\label{ex0}` and `\label{ex1}`) from R. I. Boț and
C. Zălinescu (`arXiv:2406.16378`, *On a variant of Schu's lemma*) in full generality on any
nontrivial real normed space, together with the explicit refutations of all erroneous literature
variants discussed in the paper:
1. **Example 1**: in any nontrivial normed space `X`, taking `x ≠ 0`, `x n = x`,
   `y n = -x`, and `t n ∈ (0, 1)` with `t n → 0` gives `limsup ‖x n‖ = limsup ‖y n‖ = ‖x‖ > 0`
   and `lim ‖t n • x n + (1 - t n) • y n‖ = ‖x‖`, while `lim ‖x n - y n‖ = 2 * ‖x‖ ≠ 0`,
   refuting `[KhAhAb23, Lemma 2.2]` and `[ReIqBaEtBo23, Lemma 2.5]`.
2. **False `limsup` step in `[KhFuKh12, Lemma 2.5]`**: `limsup d(x n, x) ≤ r` does not imply
   `d(x n, x) ≤ r + 1 / (n + 1)` for all `n`.
3. **Example 2**: in any nontrivial normed space `X`, taking `‖x‖ = 1`, `x n = x`,
   `y n = if Even n then 0 else x`, and `t n = λ ∈ (0, 1)` gives `limsup ‖x n‖ = 1`,
   `limsup ‖y n‖ = 1`, and `limsup ‖t n • x n + (1 - t n) • y n‖ = 1`, whereas
   `lim ‖x n - y n‖` does not exist and is not `0`.
4. **Refutations via Example 2**:
   - Banach space variant `[KiKiTa02, Lemma 2.4]` / `[AgOrSa09, Theorem 2.3.13]` /
     `[Des20, Theorem 2.7]`;
   - $\mathrm{CAT}(0)$ space variant `[ZhoCui15, Lemma 2.2]` (since every Hilbert space is
     $\mathrm{CAT}(0)$);
   - `(UUC1)` modular space variant `[BejPos19, Lemma 1]` / `[BejPos20b, Lemma 2.6]` /
     `[BejPos20c, Lemma 1]` (via $L^2([0, 1])$ and $L^p([0, 1])$ for $p \in (1, \infty)$).

## Main declarations

* `Papers.arxiv_2406_16378.example_1`: Example 1 on any nontrivial normed
  vector space.
* `Papers.arxiv_2406_16378.refute_khan_ahmad_abbas_lemma_2_2`: refutation of
  `[KhAhAb23, Lemma 2.2]` / `[ReIqBaEtBo23, Lemma 2.5]`.
* `Papers.arxiv_2406_16378.refute_khan_fukhar_ud_din_khan_limsup_step`: counterexample to the
  false step in `[KhFuKh12, Lemma 2.5]`.
* `Papers.arxiv_2406_16378.example_2`: Example 2 on any nontrivial normed
  vector space.
* `Papers.arxiv_2406_16378.refute_kim_kiuchi_takahashi_lemma_2_4`: refutation of
  `[KiKiTa02, Lemma 2.4]` / `[AgOrSa09, Theorem 2.3.13]`.
* `Papers.arxiv_2406_16378.refute_zhou_cui_lemma_2_2`: refutation of `[ZhoCui15, Lemma 2.2]`
  in $\mathrm{CAT}(0)$ spaces.
* `Papers.arxiv_2406_16378.refute_bejenaru_postolache_lemma_1`: refutation of
  `[BejPos19, Lemma 1]` / `[BejPos20b, Lemma 2.6]` / `[BejPos20c, Lemma 1]` on $L^2([0, 1])$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2406.16378`):
* Lines 96–117 (`[KhAhAb23, Lemma 2.2]`, `[ReIqBaEtBo23, Lemma 2.5]`):
  `refute_khan_ahmad_abbas_lemma_2_2`.
* Lines 119–132: `example_1`.
* Lines 167–172 (`[KhFuKh12, Lemma 2.5]` false assertion):
  `refute_khan_fukhar_ud_din_khan_limsup_step`.
* Lines 243–289 (`[KiKiTa02, Lemma 2.4]`, `[AgOrSa09, Theorem 2.3.13]`):
  `refute_kim_kiuchi_takahashi_lemma_2_4`.
* Lines 290–301: `example_2`.
* Lines 383–402 (`[ZhoCui15, Lemma 2.2]`): `refute_zhou_cui_lemma_2_2`.
* Lines 436–464 (`[BejPos19, Lemma 1]`, `[BejPos20b, Lemma 2.6]`, `[BejPos20c, Lemma 1]`):
  `refute_bejenaru_postolache_lemma_1`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2406_16378

/-! ### 1. Example 1 and Refutation of `[KhAhAb23, Lemma 2.2]` -/

section ExampleOne

/-- **Example 1 (`\label{ex0}`, lines 119–132)**: let `(X, ‖·‖)` be any nontrivial real normed
vector space, `x ∈ X \ {0}`, `x n := x` and `y n := -x`, and let `t : ℕ → ℝ` satisfy
`t n ∈ (0, 1)` and `t n → 0`. Then `limsup ‖x n‖ = limsup ‖y n‖ = ‖x‖ > 0`,
`lim ‖t n • x n + (1 - t n) • y n‖ = ‖x‖`, `lim ‖(1 - t n) • x n + t n • y n‖ = ‖x‖`, and
`lim ‖x n - y n‖ = 2 * ‖x‖ ≠ 0`. -/
theorem example_1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : x ≠ 0) {t : ℕ → ℝ} (ht_mem : ∀ n, t n ∈ Ioo (0 : ℝ) 1)
    (ht_lim : Tendsto t atTop (𝓝 0)) :
    let xSeq : ℕ → X := fun _ ↦ x
    let ySeq : ℕ → X := fun _ ↦ -x
    0 < ‖x‖ ∧ (∀ n, t n ∈ Ioo (0 : ℝ) 1) ∧
      Filter.limsup (fun n ↦ (‖xSeq n‖ : EReal)) atTop = (‖x‖ : EReal) ∧
      Filter.limsup (fun n ↦ (‖ySeq n‖ : EReal)) atTop = (‖x‖ : EReal) ∧
      Tendsto (fun n ↦ ‖t n • xSeq n + (1 - t n) • ySeq n‖) atTop (𝓝 ‖x‖) ∧
      Tendsto (fun n ↦ ‖(1 - t n) • xSeq n + t n • ySeq n‖) atTop (𝓝 ‖x‖) ∧
      Tendsto (fun n ↦ ‖xSeq n - ySeq n‖) atTop (𝓝 (2 * ‖x‖)) ∧
      2 * ‖x‖ ≠ 0 := by
  intro xSeq ySeq
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hx_limsup : Filter.limsup (fun n ↦ (‖xSeq n‖ : EReal)) atTop = (‖x‖ : EReal) := by
    simp [xSeq]
  have hy_limsup : Filter.limsup (fun n ↦ (‖ySeq n‖ : EReal)) atTop = (‖x‖ : EReal) := by
    simp [ySeq]
  have hcomb1 : Tendsto (fun n ↦ ‖t n • xSeq n + (1 - t n) • ySeq n‖) atTop (𝓝 ‖x‖) := by
    have heq : (fun n ↦ ‖t n • xSeq n + (1 - t n) • ySeq n‖) =
        fun n ↦ |2 * t n - 1| * ‖x‖ := by
      ext n
      have hvec : t n • xSeq n + (1 - t n) • ySeq n = (2 * t n - 1) • x := by
        simp only [xSeq, ySeq, smul_neg]
        module
      rw [hvec, norm_smul, Real.norm_eq_abs]
    rw [heq]
    have habs_lim : Tendsto (fun n ↦ |2 * t n - 1|) atTop (𝓝 1) := by
      have hlin : Tendsto (fun n ↦ 2 * t n - 1) atTop (𝓝 (-1)) := by
        simpa using (tendsto_const_nhds.mul ht_lim).sub tendsto_const_nhds
      simpa using hlin.abs
    simpa using habs_lim.mul tendsto_const_nhds
  have hcomb2 : Tendsto (fun n ↦ ‖(1 - t n) • xSeq n + t n • ySeq n‖) atTop (𝓝 ‖x‖) := by
    have heq : (fun n ↦ ‖(1 - t n) • xSeq n + t n • ySeq n‖) =
        fun n ↦ |1 - 2 * t n| * ‖x‖ := by
      ext n
      have hvec : (1 - t n) • xSeq n + t n • ySeq n = (1 - 2 * t n) • x := by
        simp only [xSeq, ySeq, smul_neg]
        module
      rw [hvec, norm_smul, Real.norm_eq_abs]
    rw [heq]
    have habs_lim : Tendsto (fun n ↦ |1 - 2 * t n|) atTop (𝓝 1) := by
      have hlin : Tendsto (fun n ↦ 1 - 2 * t n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul ht_lim)
      simpa using hlin.abs
    simpa using habs_lim.mul tendsto_const_nhds
  have hdiff : Tendsto (fun n ↦ ‖xSeq n - ySeq n‖) atTop (𝓝 (2 * ‖x‖)) := by
    have heq : (fun n ↦ ‖xSeq n - ySeq n‖) = fun _ ↦ 2 * ‖x‖ := by
      ext n
      have hvec : xSeq n - ySeq n = (2 : ℝ) • x := by
        simp only [xSeq, ySeq, sub_neg_eq_add, two_smul]
      rw [hvec, norm_smul, Real.norm_of_nonneg zero_le_two]
    rw [heq]
    exact tendsto_const_nhds
  exact ⟨hnorm_pos, ht_mem, hx_limsup, hy_limsup, hcomb1, hcomb2, hdiff, by linarith⟩

/-- **Refutation of `[KhAhAb23, Lemma 2.2]` and `[ReIqBaEtBo23, Lemma 2.5]` (lines 96–117)**:
dropping the uniform bound of `t n` away from `0` and `1` (requiring only `t n ∈ (0, 1)`)
falsifies Schu's lemma even in uniformly convex Banach spaces (witnessed in `ℝ` and in every
nontrivial uniformly convex Banach space). -/
theorem refute_khan_ahmad_abbas_lemma_2_2 :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E] (m : ℝ), 0 ≤ m → ∀ (z : ℕ → ℝ), (∀ n, z n ∈ Ioo (0 : ℝ) 1) →
      ∀ (a b : ℕ → E),
        Filter.limsup (fun n ↦ (‖a n‖ : EReal)) atTop ≤ (m : EReal) →
        Filter.limsup (fun n ↦ (‖b n‖ : EReal)) atTop ≤ (m : EReal) →
        Tendsto (fun n ↦ ‖(1 - z n) • a n + z n • b n‖) atTop (𝓝 m) →
        Tendsto (fun n ↦ ‖a n - b n‖) atTop (𝓝 0)) := by
  intro hclaim
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ht_mem : ∀ n, t n ∈ Ioo (0 : ℝ) 1 := fun n ↦
    ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have heq : t = fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
      ext n; dsimp only [t]; push_cast; ring
    rw [heq]
    exact h1.comp (tendsto_add_atTop_nat 1)
  obtain ⟨_, _, _, _, _, hcomb2, hdiff, _⟩ := example_1 (x := (1 : ℝ)) one_ne_zero ht_mem ht_lim
  have h0 := hclaim ℝ 1 zero_le_one t ht_mem (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
    (by simp) (by simp) (by simpa using hcomb2)
  have h0' : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) := by
    simp [sub_neg_eq_add, one_add_one_eq_two] at h0
  have heq20 : (2 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds) h0'
  norm_num at heq20

/-- **Refutation of the false `limsup` step in `[KhFuKh12, Lemma 2.5]` (lines 167–172)**:
for any `r ≥ 0`, `limsup d(x n, 0) ≤ r` does NOT imply `d(x n, 0) ≤ r + 1 / (n + 1)` for all
`n ≥ 0` (nor `d(x n, 0) ≤ r + 1 / n` for all `n ≥ 1`), as witnessed on `ℝ` by
`x n = r + 3 / (n + 1)`. -/
theorem refute_khan_fukhar_ud_din_khan_limsup_step {r : ℝ} (hr : 0 ≤ r) :
    let xSeq : ℕ → ℝ := fun n ↦ r + 3 / ((n : ℝ) + 1)
    Filter.limsup (fun n ↦ (dist (xSeq n) 0 : EReal)) atTop ≤ (r : EReal) ∧
      (∀ n : ℕ, ¬ dist (xSeq n) 0 ≤ r + 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, 1 ≤ n → ¬ dist (xSeq n) 0 ≤ r + 1 / (n : ℝ)) := by
  intro xSeq
  have hdist (n : ℕ) : dist (xSeq n) 0 = r + 3 / ((n : ℝ) + 1) := by
    rw [Real.dist_eq, sub_zero]
    exact abs_of_nonneg (by positivity)
  have hlim : Tendsto (fun n ↦ dist (xSeq n) 0) atTop (𝓝 r) := by
    simp_rw [hdist]
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h3 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (3 : ℝ))).mul h1
    simpa using tendsto_const_nhds.add h3
  have hlimsup : Filter.limsup (fun n ↦ (dist (xSeq n) 0 : EReal)) atTop ≤ (r : EReal) := by
    rw [limsup_le_iff]
    intro y hy
    induction y with
    | bot => exact absurd hy not_lt_bot
    | top => exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
    | coe z =>
      have hrz : r < z := EReal.coe_lt_coe_iff.1 hy
      exact (hlim.eventually (Iio_mem_nhds hrz)).mono fun _ hn ↦ EReal.coe_lt_coe_iff.2 hn
  refine ⟨hlimsup, fun n hle ↦ ?_, fun n hn1 hle ↦ ?_⟩
  · rw [hdist] at hle
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h13 : (1 : ℝ) / ((n : ℝ) + 1) < 3 / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_right (by norm_num) hpos
    linarith
  · rw [hdist] at hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlt : (1 : ℝ) / (n : ℝ) < 3 / ((n : ℝ) + 1) := by
      rw [div_lt_div_iff₀ hn_pos hn1_pos]
      linarith
    linarith

end ExampleOne

/-! ### 2. Example 2 and Refutations of Banach, CAT(0), and Modular Variants -/

section ExampleTwo

/-- **Example 2 (`\label{ex1}`, lines 290–301)**: let `(X, ‖·‖)` be any nontrivial real normed
vector space, `x ∈ X` with `‖x‖ = 1` (`=: a`), `x n := x`, `y n := 0` for even `n` and
`y n := x` for odd `n` (matching `y_{2n} := 0`, `y_{2n-1} := x` for `n ∈ ℕ*`), and
`t n := lam ∈ (0, 1)`. Then `limsup ‖x n‖ = 1`, `limsup ‖y n‖ = 1`,
`limsup ‖t n • x n + (1 - t n) • y n‖ = 1`, and `lim ‖x n - y n‖` does not exist (and hence
is not `0`). -/
theorem example_2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (hx : ‖x‖ = 1) {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) :
    let xSeq : ℕ → X := fun _ ↦ x
    let ySeq : ℕ → X := fun n ↦ if Even n then 0 else x
    let t : ℕ → ℝ := fun _ ↦ lam
    Filter.limsup (fun n ↦ (‖xSeq n‖ : EReal)) atTop = (1 : EReal) ∧
      Filter.limsup (fun n ↦ (‖ySeq n‖ : EReal)) atTop = (1 : EReal) ∧
      Filter.limsup (fun n ↦ (‖t n • xSeq n + (1 - t n) • ySeq n‖ : EReal)) atTop = (1 : EReal) ∧
      (∀ n, Even n → t n • xSeq n + (1 - t n) • ySeq n = lam • x) ∧
      (∀ n, ¬ Even n → t n • xSeq n + (1 - t n) • ySeq n = x) ∧
      (¬ ∃ l : ℝ, Tendsto (fun n ↦ ‖xSeq n - ySeq n‖) atTop (𝓝 l)) ∧
      ¬ Tendsto (fun n ↦ ‖xSeq n - ySeq n‖) atTop (𝓝 0) := by
  intro xSeq ySeq t
  have hx_limsup : Filter.limsup (fun n ↦ (‖xSeq n‖ : EReal)) atTop = (1 : EReal) := by
    simp [xSeq, hx]
  have hy_le : ∀ n, (‖ySeq n‖ : EReal) ≤ (1 : EReal) := by
    intro n
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    by_cases hn : Even n <;> simp [ySeq, hn, hx]
  have hy_limsup : Filter.limsup (fun n ↦ (‖ySeq n‖ : EReal)) atTop = (1 : EReal) := by
    refine le_antisymm (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hy_le)) ?_
    refine le_limsup_of_frequently_le (frequently_atTop.2 fun N ↦ ⟨2 * N + 1, by omega, ?_⟩)
    have hodd : ¬ Even (2 * N + 1) := Nat.not_even_two_mul_add_one N
    simp [ySeq, hodd, hx]
  have heven_comb : ∀ n, Even n → t n • xSeq n + (1 - t n) • ySeq n = lam • x := by
    intro n hn
    simp [t, xSeq, ySeq, hn]
  have hodd_comb : ∀ n, ¬ Even n → t n • xSeq n + (1 - t n) • ySeq n = x := by
    intro n hn
    simp only [t, xSeq, ySeq, hn, ↓reduceIte, ← add_smul, add_sub_cancel, one_smul]
  have hcomb_limsup :
      Filter.limsup (fun n ↦
        (‖t n • xSeq n + (1 - t n) • ySeq n‖ : EReal)) atTop = (1 : EReal) := by
    refine le_antisymm
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)) ?_
    · rw [← EReal.coe_one, EReal.coe_le_coe_iff]
      by_cases hn : Even n
      · rw [heven_comb n hn, norm_smul, Real.norm_of_nonneg hlam.1.le, hx, mul_one]
        exact hlam.2.le
      · rw [hodd_comb n hn, hx]
    · refine le_limsup_of_frequently_le (frequently_atTop.2 fun N ↦ ⟨2 * N + 1, by omega, ?_⟩)
      have hodd : ¬ Even (2 * N + 1) := Nat.not_even_two_mul_add_one N
      rw [hodd_comb _ hodd, hx, ← EReal.coe_one]
  have hdiff_even : ∀ n, Even n → ‖xSeq n - ySeq n‖ = 1 := by
    intro n hn
    simp [xSeq, ySeq, hn, hx]
  have hdiff_odd : ∀ n, ¬ Even n → ‖xSeq n - ySeq n‖ = 0 := by
    intro n hn
    simp [xSeq, ySeq, hn]
  have hno_lim : ¬ ∃ l : ℝ, Tendsto (fun n ↦ ‖xSeq n - ySeq n‖) atTop (𝓝 l) := by
    rintro ⟨l, hl⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl (1 / 2) (by norm_num)
    have h0 := hN (2 * N) (by omega)
    have h1 := hN (2 * N + 1) (by omega)
    rw [hdiff_even (2 * N) (even_two_mul N), Real.dist_eq] at h0
    rw [hdiff_odd (2 * N + 1) (Nat.not_even_two_mul_add_one N), Real.dist_eq] at h1
    have habs0 : |1 - l| < 1 / 2 := h0
    have habs1 : |0 - l| < 1 / 2 := h1
    rw [abs_lt] at habs0 habs1
    linarith
  exact ⟨hx_limsup, hy_limsup, hcomb_limsup, heven_comb, hodd_comb, hno_lim,
    fun h0 ↦ hno_lim ⟨0, h0⟩⟩

/-- **Refutation of `[KiKiTa02, Lemma 2.4]`, `[AgOrSa09, Theorem 2.3.13]`, and
`[Des20, Theorem 2.7]` (lines 243–289)**: replacing `lim ‖t n • x n + (1 - t n) • y n‖ = a` with
`limsup ... = a` falsifies Schu's lemma even for constant `t n = 1 / 2` in uniformly convex
Banach spaces. -/
theorem refute_kim_kiuchi_takahashi_lemma_2_4 :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [UniformConvexSpace E] (b c a : ℝ), 0 < b → b ≤ c → c < 1 → 0 ≤ a →
      ∀ (t : ℕ → ℝ), (∀ n, t n ∈ Icc b c) → ∀ (x y : ℕ → E),
        Filter.limsup (fun n ↦ (‖x n‖ : EReal)) atTop ≤ (a : EReal) →
        Filter.limsup (fun n ↦ (‖y n‖ : EReal)) atTop ≤ (a : EReal) →
        Filter.limsup (fun n ↦ (‖t n • x n + (1 - t n) • y n‖ : EReal)) atTop = (a : EReal) →
        Tendsto (fun n ↦ ‖x n - y n‖) atTop (𝓝 0)) := by
  intro hclaim
  obtain ⟨hx_sup, hy_sup, hcomb_sup, _, _, _, hnot0⟩ :=
    example_2 (x := (1 : ℝ)) (by norm_num) (lam := 1 / 2) ⟨by norm_num, by norm_num⟩
  exact hnot0 (hclaim ℝ (1 / 2) (1 / 2) 1 (by norm_num) le_rfl (by norm_num) zero_le_one
    (fun _ ↦ 1 / 2) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ 1) (fun n ↦ if Even n then 0 else 1)
    hx_sup.le hy_sup.le hcomb_sup)

/-- **Refutation of `[ZhoCui15, Lemma 2.2]` in $\mathrm{CAT}(0)$ spaces (lines 383–402)**:
weakening `lim d((1 - t n) x n ⊕ t n y n, x) = r` to `limsup ... = r` falsifies the
$\mathrm{CAT}(0)$ variant of Schu's lemma. -/
theorem refute_zhou_cui_lemma_2_2 :
    ¬ (∀ (M : Type) [MetricSpace M] [TauCeti.IsCATZeroSpace M] (x : M) (b c r : ℝ),
      0 < b → b ≤ c → c < 1 → 0 ≤ r → ∀ (t : ℕ → ℝ), (∀ n, t n ∈ Icc b c) →
      ∀ (u v : ℕ → M),
        Filter.limsup (fun n ↦ (dist (u n) x : EReal)) atTop ≤ (r : EReal) →
        Filter.limsup (fun n ↦ (dist (v n) x : EReal)) atTop ≤ (r : EReal) →
        Filter.limsup (fun n ↦
          (dist (TauCeti.catZeroGeodesic (u n) (v n) (t n)) x : EReal)) atTop = (r : EReal) →
        Tendsto (fun n ↦ dist (u n) (v n)) atTop (𝓝 0)) := by
  intro hclaim
  obtain ⟨X, hM, hCAT, x, u, v, t, ht, hu, hv, hm, hnot0⟩ :=
    PaperLib.Metric.not_tendsto_dist_zero_of_limsup_eq_catZero
  exact hnot0 (@hclaim X hM hCAT x (1 / 2) (1 / 2) 1 (by norm_num) le_rfl (by norm_num) zero_le_one
    t ht u v hu.le hv.le hm)

/-- **Refutation of `[BejPos19, Lemma 1]`, `[BejPos20b, Lemma 2.6]`, and `[BejPos20c, Lemma 1]`
in `(UUC1)` modular spaces (lines 436–464)**: since $L^2([0, 1])$ is a convex `(UUC1)` function
modular space, Example 2 falsifies the modular variant where `lim ρ(α_l x_l + (1 - α_l) y_l) = r`
is weakened to `limsup ... = r`. -/
theorem refute_bejenaru_postolache_lemma_1 :
    ¬ (∀ (X : Type) [AddCommGroup X] [Module ℝ X] (ρ : FunctionModular ℝ X) [ρ.IsConvex],
      ρ.IsUUC1 → ∀ (a b r : ℝ), 0 < a → a < b → b < 1 → 0 < r →
      ∀ (α : ℕ → ℝ), (∀ n, α n ∈ Icc a b) → ∀ (x y : ℕ → X),
        Filter.limsup (fun n ↦ ρ (x n)) atTop ≤ ENNReal.ofReal r →
        Filter.limsup (fun n ↦ ρ (y n)) atTop ≤ ENNReal.ofReal r →
        Filter.limsup (fun n ↦ ρ (α n • x n + (1 - α n) • y n)) atTop = ENNReal.ofReal r →
        Tendsto (fun n ↦ ρ (x n - y n)) atTop (𝓝 0)) := by
  intro hclaim
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let ρ : FunctionModular ℝ (MeasureTheory.Lp ℝ 2 μ) :=
    FunctionModular.lpModular ℝ ℝ μ 2 (by norm_num)
  have hρ : ρ.IsUUC1 :=
    FunctionModular.isUUC1_lpModular ℝ ℝ μ (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)
  obtain ⟨b, c, r, α, f, g, hb, _, hc, hr, hα, hf, hg, hfg, hnot0⟩ :=
    FunctionModular.not_tendsto_sub_zero_of_limsup_eq_lpModular_two_Icc
  set a' : ℝ := min b (1 / 3)
  set b' : ℝ := max c (2 / 3)
  have ha' : 0 < a' := lt_min hb (by norm_num)
  have hab' : a' < b' :=
    lt_of_le_of_lt (min_le_right b (1 / 3)) (lt_of_lt_of_le (by norm_num) (le_max_right c (2 / 3)))
  have hb' : b' < 1 := max_lt hc (by norm_num)
  have hα' : ∀ n, α n ∈ Icc a' b' := fun n ↦
    ⟨(min_le_left b (1 / 3)).trans (hα n).1, (hα n).2.trans (le_max_left c (2 / 3))⟩
  exact hnot0 (hclaim (MeasureTheory.Lp ℝ 2 μ) ρ hρ a' b' r ha' hab' hb' hr α hα' f g hf hg hfg)

end ExampleTwo

end Papers.arxiv_2406_16378
