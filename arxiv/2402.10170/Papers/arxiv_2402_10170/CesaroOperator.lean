module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Aponte, Lourival Lima, José Sanabria,
   "The property $(E_A)$ and local spectral theory", arXiv:2402.10170 (v1),
   https://arxiv.org/abs/2402.10170v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

import PaperLib.Analysis.SequenceSpace.DiscreteHardy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# The Cesàro Operator on $\ell^p(\mathbb{N}, \mathbb{C})$: Hardy Bound and Weighted Schur Tests

This module constructs the discrete Cesàro averaging operator $C_p$ on the complex sequence space
$\ell^p(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ ↦ ℂ) p`) for every reflexive exponent
$1 < p < \infty$ (`hp : 1 < p`, `hpt : p ≠ ⊤`), proves the discrete Hardy norm bound
$\Vert C_p \Vert \le q = p / (p - 1)$, establishes the complex-inversion characterizations of the
Cesàro spectral disc $\Gamma_q = \{z \in \mathbb{C} : |z - q / 2| \le q / 2\}$, and proves the
lower-triangular and upper-triangular weighted Schur tests on $\ell^p(\mathbb{N}, \mathbb{C})$
used in `Papers.arxiv_2402_10170.CesaroSpectrum`.

## Main declarations

* `Papers.arxiv_2402_10170.cesaroConjExp`: Hölder conjugate exponent
  $q = p / (p - 1) \in (1, \infty)$ associated with $p \in (1, \infty)$, together with
  `one_lt_cesaroConjExp`, `cesaroConjExp_pos`, `one_div_cesaroConjExp`, and
  `one_div_add_one_div_cesaroConjExp`.
* `Papers.arxiv_2402_10170.cesaroDisc`: the closed Cesàro spectral disc
  $\Gamma_q = \{z \in \mathbb{C} : |z - q / 2| \le q / 2\}$, its interior, frontier, and complex
  inversion characterizations `notMem_cesaroDisc_iff` and `mem_interior_cesaroDisc_iff_inv_re`.
* `Papers.arxiv_2402_10170.cesaroOp`: the bounded Cesàro operator
  $(C_p x)_n = (n + 1)^{-1} \sum_{k=0}^n x_k$ on $\ell^p(\mathbb{N}, \mathbb{C})$ with operator
  norm bounded by $q$ (`norm_cesaroOp_le`).
* `Papers.arxiv_2402_10170.lowerSchurOp` and `Papers.arxiv_2402_10170.upperSchurOp`:
  lower-triangular and upper-triangular weighted Schur-test bounded operators on
  $\ell^p(\mathbb{N}, \mathbb{C})$.

## Source correspondence

* `main.tex`:
  - Example 3.4 (`\label{ejem11}`, lines 349–370): `cesaroConjExp`, `cesaroDisc`, `cesaroOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Set Topology ContinuousLinearMap
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2402_10170

/-! ### 1. Conjugate Exponent and the Cesàro Spectral Disc -/

/-- The real Hölder conjugate exponent $q = p / (p - 1)$ associated with $p \in (1, \infty)$. -/
@[expose] def cesaroConjExp (p : ℝ≥0∞) : ℝ :=
  p.toReal / (p.toReal - 1)

/-- Definitional unfolding of `cesaroConjExp`. -/
theorem cesaroConjExp_def (p : ℝ≥0∞) :
    cesaroConjExp p = p.toReal / (p.toReal - 1) :=
  rfl

private lemma one_lt_toReal_of_lt {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) : 1 < p.toReal := by
  rw [← ENNReal.toReal_one]
  exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpt).mpr hp

/-- For $1 < p < \infty$, the conjugate exponent $q = p / (p - 1)$ is strictly greater than $1$. -/
theorem one_lt_cesaroConjExp {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    1 < cesaroConjExp p := by
  have hp1 : 1 < p.toReal := one_lt_toReal_of_lt hp hpt
  rw [cesaroConjExp_def, one_lt_div (by linarith)]
  linarith

/-- For $1 < p < \infty$, the conjugate exponent `cesaroConjExp p` is strictly positive. -/
theorem cesaroConjExp_pos {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    0 < cesaroConjExp p :=
  zero_lt_one.trans (one_lt_cesaroConjExp hp hpt)

/-- Reciprocal formula $1 / q = (p - 1) / p$ for `cesaroConjExp p` when $1 < p < \infty$. -/
theorem one_div_cesaroConjExp {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    1 / cesaroConjExp p = (p.toReal - 1) / p.toReal := by
  have hp1 : 1 < p.toReal := one_lt_toReal_of_lt hp hpt
  rw [cesaroConjExp_def]
  field_simp [show p.toReal ≠ 0 by linarith, show p.toReal - 1 ≠ 0 by linarith]

/-- Conjugacy relation $1 / p + 1 / q = 1$ for $1 < p < \infty$ and
$q = \mathrm{cesaroConjExp}\, p$. -/
theorem one_div_add_one_div_cesaroConjExp {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    1 / p.toReal + 1 / cesaroConjExp p = 1 := by
  have hp1 : 1 < p.toReal := one_lt_toReal_of_lt hp hpt
  rw [one_div_cesaroConjExp hp hpt]
  field_simp [show p.toReal ≠ 0 by linarith]
  ring

/-- Hölder conjugacy of $p$ and $q = p / (p - 1)$ for $1 < p < \infty$. -/
theorem holderConjugate_cesaroConjExp {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    p.toReal.HolderConjugate (cesaroConjExp p) :=
  Real.holderConjugate_iff.mpr
    ⟨one_lt_toReal_of_lt hp hpt,
      by simpa only [one_div] using one_div_add_one_div_cesaroConjExp hp hpt⟩

/-- The closed Cesàro spectral disc $\Gamma_q = \{z \in \mathbb{C} : |z - q / 2| \le q / 2\}$. -/
@[expose] def cesaroDisc (q : ℝ) : Set ℂ :=
  {z : ℂ | ‖z - ((q / 2 : ℝ) : ℂ)‖ ≤ q / 2}

/-- Definitional unfolding of `cesaroDisc`. -/
theorem cesaroDisc_def (q : ℝ) :
    cesaroDisc q = {z : ℂ | ‖z - ((q / 2 : ℝ) : ℂ)‖ ≤ q / 2} :=
  rfl

/-- Membership characterization for `cesaroDisc`. -/
@[simp, grind =]
theorem mem_cesaroDisc_iff {q : ℝ} {z : ℂ} :
    z ∈ cesaroDisc q ↔ ‖z - ((q / 2 : ℝ) : ℂ)‖ ≤ q / 2 :=
  Iff.rfl

/-- Identification of `cesaroDisc q` with the metric closed ball centered at $q / 2$ of radius
$q / 2$. -/
theorem cesaroDisc_eq_closedBall (q : ℝ) :
    cesaroDisc q = Metric.closedBall ((q / 2 : ℝ) : ℂ) (q / 2) := by
  ext z
  simp [cesaroDisc, Metric.mem_closedBall, dist_eq_norm]

/-- `cesaroDisc q` is closed in $\mathbb{C}$. -/
theorem isClosed_cesaroDisc (q : ℝ) : IsClosed (cesaroDisc q) := by
  rw [cesaroDisc_eq_closedBall]
  exact Metric.isClosed_closedBall

/-- The interior of `cesaroDisc q` is the open ball centered at $q / 2$ of radius $q / 2$. -/
theorem interior_cesaroDisc (q : ℝ) :
    interior (cesaroDisc q) = Metric.ball ((q / 2 : ℝ) : ℂ) (q / 2) := by
  rw [cesaroDisc_eq_closedBall, interior_closedBall']

/-- Membership in `interior (cesaroDisc q)`. -/
@[simp, grind =]
theorem mem_interior_cesaroDisc_iff {q : ℝ} {z : ℂ} :
    z ∈ interior (cesaroDisc q) ↔ ‖z - ((q / 2 : ℝ) : ℂ)‖ < q / 2 := by
  rw [interior_cesaroDisc, Metric.mem_ball, dist_eq_norm]

/-- The topological boundary of `cesaroDisc q` is the circle centered at $q / 2$ of radius
$q / 2$. -/
theorem frontier_cesaroDisc (q : ℝ) :
    frontier (cesaroDisc q) = Metric.sphere ((q / 2 : ℝ) : ℂ) (q / 2) := by
  rw [cesaroDisc_eq_closedBall, frontier_closedBall']

/-- Membership in `frontier (cesaroDisc q)`. -/
@[simp, grind =]
theorem mem_frontier_cesaroDisc_iff {q : ℝ} {z : ℂ} :
    z ∈ frontier (cesaroDisc q) ↔ ‖z - ((q / 2 : ℝ) : ℂ)‖ = q / 2 := by
  rw [frontier_cesaroDisc, Metric.mem_sphere, dist_eq_norm]

/-! ### 2. Complex Inversion Identities for `cesaroDisc` -/

private lemma normSq_sub_half (q : ℝ) (z : ℂ) :
    ‖z - ((q / 2 : ℝ) : ℂ)‖ ^ 2 = Complex.normSq z - q * z.re + (q / 2) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero]
  ring

private lemma mem_cesaroDisc_iff_normSq {q : ℝ} (hq : 0 ≤ q) {z : ℂ} :
    z ∈ cesaroDisc q ↔ Complex.normSq z ≤ q * z.re := by
  rw [mem_cesaroDisc_iff, ← sq_le_sq₀ (norm_nonneg _) (by positivity), normSq_sub_half]
  constructor <;> intro h <;> linarith

private lemma mem_interior_cesaroDisc_iff_normSq {q : ℝ} (hq : 0 < q) {z : ℂ} :
    z ∈ interior (cesaroDisc q) ↔ Complex.normSq z < q * z.re := by
  rw [mem_interior_cesaroDisc_iff, ← sq_lt_sq₀ (norm_nonneg _) (by positivity), normSq_sub_half]
  constructor <;> intro h <;> linarith

/-- Geometric inversion characterization of the complement of $\Gamma_q$ ($q > 0$):
$z \notin \Gamma_q$ if and only if $z \neq 0$ and $\mathrm{Re}(z^{-1}) < 1 / q$. -/
theorem notMem_cesaroDisc_iff {q : ℝ} (hq : 0 < q) {z : ℂ} :
    z ∉ cesaroDisc q ↔ z ≠ 0 ∧ (z⁻¹).re < 1 / q := by
  rw [mem_cesaroDisc_iff_normSq hq.le, not_le, Complex.inv_re]
  refine ⟨fun h ↦ ?_, fun ⟨hz, h⟩ ↦ ?_⟩
  · have hz : z ≠ 0 := by
      rintro rfl
      simp at h
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    refine ⟨hz, ?_⟩
    rw [div_lt_div_iff₀ hns hq]
    linarith
  · have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    rw [div_lt_div_iff₀ hns hq] at h
    linarith

/-- Geometric inversion characterization of the interior of $\Gamma_q$ ($q > 0$):
$z \in \mathrm{int}(\Gamma_q)$ if and only if $z \neq 0$ and $1 / q < \mathrm{Re}(z^{-1})$. -/
theorem mem_interior_cesaroDisc_iff_inv_re {q : ℝ} (hq : 0 < q) {z : ℂ} :
    z ∈ interior (cesaroDisc q) ↔ z ≠ 0 ∧ 1 / q < (z⁻¹).re := by
  rw [mem_interior_cesaroDisc_iff_normSq hq, Complex.inv_re]
  refine ⟨fun h ↦ ?_, fun ⟨hz, h⟩ ↦ ?_⟩
  · have hz : z ≠ 0 := by
      rintro rfl
      simp at h
    have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    refine ⟨hz, ?_⟩
    rw [div_lt_div_iff₀ hq hns]
    linarith
  · have hns : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
    rw [div_lt_div_iff₀ hq hns] at h
    linarith

/-!
### 3. Boundedness and Construction of the Cesàro Operator on $\ell^p(\mathbb{N}, \mathbb{C})$
-/

private def cesaroShiftSeq (N : ℕ) (x : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((N + 1 + n : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (n + 1), x k

private lemma norm_cesaroShiftSeq_le (N : ℕ) (x : ℕ → ℂ) (n : ℕ) :
    ‖cesaroShiftSeq N x n‖ ≤ (∑ k ∈ Finset.range (n + 1), ‖x k‖) / ((n + 1 : ℕ) : ℝ) := by
  have hle : ((n + 1 : ℕ) : ℝ) ≤ ((N + 1 + n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 1 ≤ N + 1 + n)
  rw [cesaroShiftSeq, norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  calc
    (((N + 1 + n : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ Finset.range (n + 1), x k‖
      ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * ‖∑ k ∈ Finset.range (n + 1), x k‖ := by gcongr
    _ ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * ∑ k ∈ Finset.range (n + 1), ‖x k‖ := by
        gcongr
        exact norm_sum_le _ _

private lemma sum_norm_cesaroShiftSeq_rpow_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (N : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) p) (s : Finset ℕ) :
    ∑ n ∈ s, ‖cesaroShiftSeq N x n‖ ^ p.toReal ≤
      (cesaroConjExp p * ‖x‖) ^ p.toReal := by
  have hp1 : 1 < p.toReal := one_lt_toReal_of_lt hp hpt
  have hp0 : 0 < p.toReal := zero_lt_one.trans hp1
  have hq0 : 0 ≤ cesaroConjExp p := (cesaroConjExp_pos hp hpt).le
  have hsum_x : Summable (fun k : ℕ ↦ ‖x k‖ ^ p.toReal) := (lp.memℓp x).summable hp0
  have ha : ∀ k : ℕ, 0 ≤ ‖x k‖ := fun k ↦ norm_nonneg (x k)
  have hdom : Summable (fun n : ℕ ↦
      ((∑ k ∈ Finset.range (n + 1), ‖x k‖) / ((n + 1 : ℕ) : ℝ)) ^ p.toReal) :=
    SequenceSpace.summable_div_rpow_of_summable_rpow hp1 ha hsum_x
  calc
    ∑ n ∈ s, ‖cesaroShiftSeq N x n‖ ^ p.toReal
      ≤ ∑ n ∈ s, ((∑ k ∈ Finset.range (n + 1), ‖x k‖) / ((n + 1 : ℕ) : ℝ)) ^ p.toReal := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_cesaroShiftSeq_le N x n) hp0.le
    _ ≤ ∑' n : ℕ, ((∑ k ∈ Finset.range (n + 1), ‖x k‖) / ((n + 1 : ℕ) : ℝ)) ^ p.toReal :=
        hdom.sum_le_tsum s fun _ _ ↦ by positivity
    _ ≤ (cesaroConjExp p) ^ p.toReal * ∑' k : ℕ, ‖x k‖ ^ p.toReal :=
        SequenceSpace.tsum_div_rpow_le_hardy hp1 ha hsum_x
    _ = (cesaroConjExp p * ‖x‖) ^ p.toReal := by
        rw [← lp.norm_rpow_eq_tsum hp0 x, Real.mul_rpow hq0 (norm_nonneg x)]

private lemma norm_cesaroShiftSeq_memℓp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (N : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) p) :
    ‖(⟨cesaroShiftSeq N x,
      memℓp_gen' (sum_norm_cesaroShiftSeq_rpow_le hp hpt N x)⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ ≤
      cesaroConjExp p * ‖x‖ := by
  have hp0 : 0 < p.toReal := zero_lt_one.trans (one_lt_toReal_of_lt hp hpt)
  have hq0 : 0 ≤ cesaroConjExp p := (cesaroConjExp_pos hp hpt).le
  exact lp.norm_le_of_forall_sum_le hp0 (mul_nonneg hq0 (norm_nonneg x))
    (sum_norm_cesaroShiftSeq_rpow_le hp hpt N x)

private def cesaroShiftOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) (N : ℕ) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨cesaroShiftSeq N x,
          memℓp_gen' (sum_norm_cesaroShiftSeq_rpow_le hp hpt N x)⟩
      map_add' := fun x y ↦ by
        ext n
        change cesaroShiftSeq N (fun k ↦ x k + y k) n =
          cesaroShiftSeq N x n + cesaroShiftSeq N y n
        simp [cesaroShiftSeq, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext n
        change cesaroShiftSeq N (fun k ↦ c * x k) n = c * cesaroShiftSeq N x n
        simp [cesaroShiftSeq, ← Finset.mul_sum, mul_left_comm] }
    (cesaroConjExp p)
    (norm_cesaroShiftSeq_memℓp_le hp hpt N)

private lemma cesaroShiftOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) (N : ℕ)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    cesaroShiftOp p hp hpt N x n = ((N + 1 + n : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (n + 1), x k :=
  rfl

/-- The discrete Cesàro operator $C_p$ on $\ell^p(\mathbb{N}, \mathbb{C})$ ($1 < p < \infty$),
defined coordinatewise by $(C_p x)_n = (n + 1)^{-1} \sum_{k=0}^n x_k$. -/
def cesaroOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨cesaroShiftSeq 0 x,
          memℓp_gen' (sum_norm_cesaroShiftSeq_rpow_le hp hpt 0 x)⟩
      map_add' := fun x y ↦ by
        ext n
        change cesaroShiftSeq 0 (fun k ↦ x k + y k) n =
          cesaroShiftSeq 0 x n + cesaroShiftSeq 0 y n
        simp [cesaroShiftSeq, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext n
        change cesaroShiftSeq 0 (fun k ↦ c * x k) n = c * cesaroShiftSeq 0 x n
        simp [cesaroShiftSeq, ← Finset.mul_sum, mul_left_comm] }
    (cesaroConjExp p)
    (norm_cesaroShiftSeq_memℓp_le hp hpt 0)

/-- Definitional characterization of `cesaroOp` by its coordinate action. -/
theorem cesaroOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (x : lp (fun _ : ℕ ↦ ℂ) p) :
    (cesaroOp p hp hpt x : ℕ → ℂ) =
      fun n ↦ ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (n + 1), x k := by
  ext n
  change cesaroShiftSeq 0 x n = _
  simp [cesaroShiftSeq, add_comm]

/-- Coordinate evaluation of `cesaroOp p hp hpt`. -/
@[simp, grind =]
theorem cesaroOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (x : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    cesaroOp p hp hpt x n = ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range (n + 1), x k := by
  change cesaroShiftSeq 0 x n = _
  simp [cesaroShiftSeq, add_comm]

/-- Discrete Hardy norm bound $\Vert C_p \Vert \le q = p / (p - 1)$ for the Cesàro operator on
$\ell^p(\mathbb{N}, \mathbb{C})$. -/
theorem norm_cesaroOp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤) :
    ‖cesaroOp p hp hpt‖ ≤ cesaroConjExp p :=
  LinearMap.mkContinuous_norm_le _ (cesaroConjExp_pos hp hpt).le
    (norm_cesaroShiftSeq_memℓp_le hp hpt 0)

/-! ### 4. Elementary Power-Sum Estimates and Weighted Schur-Test Operators on $\ell^p$ -/

private lemma rpow_succ_step_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ (r - 1) ≤
      (max 1 ((2 : ℝ) ^ (1 - r)) / r) *
        (((k + 2 : ℕ) : ℝ) ^ r - ((k + 1 : ℕ) : ℝ) ^ r) := by
  set a : ℝ := ((k + 1 : ℕ) : ℝ)
  set b : ℝ := ((k + 2 : ℕ) : ℝ)
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hab : a < b := by
    dsimp [a, b]
    exact_mod_cast Nat.lt_succ_self (k + 1)
  have hba : b - a = 1 := by
    dsimp [a, b]
    push_cast
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Icc a b) :=
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ha0.trans_le ht.1).ne')
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun x : ℝ ↦ x ^ r) (r * t ^ (r - 1)) t := fun t ht ↦ by
    simpa using Real.hasDerivAt_rpow_const (p := r) (Or.inl (ha0.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r)
    (fun t : ℝ ↦ r * t ^ (r - 1)) hab hcont hderiv
  rw [hba, div_one] at hslope
  have hc0 : 0 < c := ha0.trans hc.1
  have hcb : c ≤ 2 * a := by
    have hb2 : b ≤ 2 * a := by
      dsimp [a, b]
      push_cast
      linarith
    exact hc.2.le.trans hb2
  have hpow_cmp : a ^ (r - 1) ≤ max 1 ((2 : ℝ) ^ (1 - r)) * c ^ (r - 1) := by
    rcases le_or_gt 0 (r - 1) with hr1 | hr1
    · calc
        a ^ (r - 1) ≤ c ^ (r - 1) := Real.rpow_le_rpow ha0.le hc.1.le hr1
        _ = 1 * c ^ (r - 1) := (one_mul _).symm
        _ ≤ max 1 ((2 : ℝ) ^ (1 - r)) * c ^ (r - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hc0.le _)
    · have h1r : 0 ≤ 1 - r := by linarith
      have hc_le : c ^ (1 - r) ≤ (2 : ℝ) ^ (1 - r) * a ^ (1 - r) := by
        rw [← Real.mul_rpow zero_le_two ha0.le]
        exact Real.rpow_le_rpow hc0.le hcb h1r
      have ha_eq : a ^ (r - 1) = (a ^ (1 - r))⁻¹ := by
        rw [← Real.rpow_neg ha0.le, neg_sub]
      have hc_eq : c ^ (r - 1) = (c ^ (1 - r))⁻¹ := by
        rw [← Real.rpow_neg hc0.le, neg_sub]
      rw [ha_eq, hc_eq]
      have hpos_a : 0 < a ^ (1 - r) := Real.rpow_pos_of_pos ha0 _
      have hpos_c : 0 < c ^ (1 - r) := Real.rpow_pos_of_pos hc0 _
      have h1 : (a ^ (1 - r))⁻¹ ≤ (2 : ℝ) ^ (1 - r) * (c ^ (1 - r))⁻¹ := by
        rw [inv_le_iff_one_le_mul₀ hpos_a]
        calc
          1 = c ^ (1 - r) * (c ^ (1 - r))⁻¹ := (mul_inv_cancel₀ hpos_c.ne').symm
          _ ≤ ((2 : ℝ) ^ (1 - r) * a ^ (1 - r)) * (c ^ (1 - r))⁻¹ :=
            mul_le_mul_of_nonneg_right hc_le (inv_nonneg.mpr hpos_c.le)
          _ = (2 : ℝ) ^ (1 - r) * (c ^ (1 - r))⁻¹ * a ^ (1 - r) := by ring
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hpos_c.le))
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  calc
    a ^ (r - 1) * r ≤ max 1 ((2 : ℝ) ^ (1 - r)) * c ^ (r - 1) * r :=
      mul_le_mul_of_nonneg_right hpow_cmp hr.le
    _ = max 1 ((2 : ℝ) ^ (1 - r)) * (r * c ^ (r - 1)) := by ring
    _ = max 1 ((2 : ℝ) ^ (1 - r)) * (b ^ r - a ^ r) := by rw [hslope]

private lemma sum_range_rpow_le_pos {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (r - 1) ≤
        C * ((n + 1 : ℕ) : ℝ) ^ r := by
  let K : ℝ := max 1 ((2 : ℝ) ^ (1 - r)) / r
  have hK : 0 < K := div_pos (lt_max_of_lt_left zero_lt_one) hr
  refine ⟨K * (2 : ℝ) ^ r, mul_pos hK (Real.rpow_pos_of_pos zero_lt_two r), fun n ↦ ?_⟩
  have hsum :
      ∑ k ∈ Finset.range (n + 1), (((k + 2 : ℕ) : ℝ) ^ r - ((k + 1 : ℕ) : ℝ) ^ r) =
        ((n + 2 : ℕ) : ℝ) ^ r - ((1 : ℕ) : ℝ) ^ r := by
    simpa [Nat.add_assoc] using
      Finset.sum_range_sub (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ r) (n + 1)
  calc
    ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (r - 1)
      ≤ ∑ k ∈ Finset.range (n + 1), K * (((k + 2 : ℕ) : ℝ) ^ r - ((k + 1 : ℕ) : ℝ) ^ r) :=
        Finset.sum_le_sum fun k _ ↦ rpow_succ_step_pos hr k
    _ = K * (((n + 2 : ℕ) : ℝ) ^ r - ((1 : ℕ) : ℝ) ^ r) := by
        rw [← Finset.mul_sum, hsum]
    _ ≤ K * ((n + 2 : ℕ) : ℝ) ^ r := by
        gcongr
        simp
    _ ≤ K * (2 * ((n + 1 : ℕ) : ℝ)) ^ r := by
        gcongr
        have hle : (n + 2 : ℕ) ≤ 2 * (n + 1) := by omega
        exact_mod_cast hle
    _ = (K * (2 : ℝ) ^ r) * ((n + 1 : ℕ) : ℝ) ^ r := by
        rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg _), mul_assoc]

private lemma rpow_succ_step_neg {s : ℝ} (hs : 0 < s) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) ^ (-s - 1) ≤
      ((2 : ℝ) ^ (s + 1) / s) *
        (((m + 1 : ℕ) : ℝ) ^ (-s) - ((m + 2 : ℕ) : ℝ) ^ (-s)) := by
  set a : ℝ := ((m + 1 : ℕ) : ℝ)
  set b : ℝ := ((m + 2 : ℕ) : ℝ)
  have ha : 1 ≤ a := by dsimp [a]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hab : a < b := by
    dsimp [a, b]
    exact_mod_cast Nat.lt_succ_self (m + 1)
  have hba : b - a = 1 := by
    dsimp [a, b]
    push_cast
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-s)) (Set.Icc a b) :=
    (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ha0.trans_le ht.1).ne')
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun x : ℝ ↦ x ^ (-s)) (-s * t ^ (-s - 1)) t := fun t ht ↦ by
    simpa using Real.hasDerivAt_rpow_const (p := -s) (Or.inl (ha0.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-s))
    (fun t : ℝ ↦ -s * t ^ (-s - 1)) hab hcont hderiv
  rw [hba, div_one] at hslope
  have hc0 : 0 < c := ha0.trans hc.1
  have hcb : c ≤ 2 * a := by
    have hb2 : b ≤ 2 * a := by
      dsimp [a, b]
      push_cast
      linarith
    exact hc.2.le.trans hb2
  have hc_le : c ^ (s + 1) ≤ (2 : ℝ) ^ (s + 1) * a ^ (s + 1) := by
    rw [← Real.mul_rpow zero_le_two ha0.le]
    exact Real.rpow_le_rpow hc0.le hcb (by positivity)
  have ha_eq : a ^ (-s - 1) = (a ^ (s + 1))⁻¹ := by
    rw [← Real.rpow_neg ha0.le]
    congr 1
    ring
  have hc_eq : c ^ (-s - 1) = (c ^ (s + 1))⁻¹ := by
    rw [← Real.rpow_neg hc0.le]
    congr 1
    ring
  have hpos_a : 0 < a ^ (s + 1) := Real.rpow_pos_of_pos ha0 _
  have hpos_c : 0 < c ^ (s + 1) := Real.rpow_pos_of_pos hc0 _
  have hpow_cmp : a ^ (-s - 1) ≤ (2 : ℝ) ^ (s + 1) * c ^ (-s - 1) := by
    rw [ha_eq, hc_eq, inv_le_iff_one_le_mul₀ hpos_a]
    calc
      1 = c ^ (s + 1) * (c ^ (s + 1))⁻¹ := (mul_inv_cancel₀ hpos_c.ne').symm
      _ ≤ ((2 : ℝ) ^ (s + 1) * a ^ (s + 1)) * (c ^ (s + 1))⁻¹ :=
        mul_le_mul_of_nonneg_right hc_le (inv_nonneg.mpr hpos_c.le)
      _ = (2 : ℝ) ^ (s + 1) * (c ^ (s + 1))⁻¹ * a ^ (s + 1) := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  calc
    a ^ (-s - 1) * s ≤ (2 : ℝ) ^ (s + 1) * c ^ (-s - 1) * s :=
      mul_le_mul_of_nonneg_right hpow_cmp hs.le
    _ = (2 : ℝ) ^ (s + 1) * (-(-s * c ^ (-s - 1))) := by ring
    _ = (2 : ℝ) ^ (s + 1) * (a ^ (-s) - b ^ (-s)) := by
      rw [hslope]
      ring

private lemma sum_and_summable_rpow_neg {s : ℝ} (hs : 0 < s) :
    ∃ C > 0, ∀ k : ℕ,
      Summable (fun m : ℕ ↦ ((m + k + 1 : ℕ) : ℝ) ^ (-s - 1)) ∧
        (∑' m : ℕ, ((m + k + 1 : ℕ) : ℝ) ^ (-s - 1)) ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-s) := by
  let C : ℝ := (2 : ℝ) ^ (s + 1) / s
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos zero_lt_two _) hs
  refine ⟨C, hC, fun k ↦ ?_⟩
  have hpart : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, ((m + k + 1 : ℕ) : ℝ) ^ (-s - 1) ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-s) := by
    intro M
    have hteles :
        ∑ m ∈ Finset.range M,
          (((m + k + 1 : ℕ) : ℝ) ^ (-s) - ((m + 1 + k + 1 : ℕ) : ℝ) ^ (-s)) =
          ((k + 1 : ℕ) : ℝ) ^ (-s) - ((M + k + 1 : ℕ) : ℝ) ^ (-s) := by
      simpa using Finset.sum_range_sub' (fun m : ℕ ↦ ((m + k + 1 : ℕ) : ℝ) ^ (-s)) M
    calc
      ∑ m ∈ Finset.range M, ((m + k + 1 : ℕ) : ℝ) ^ (-s - 1)
        ≤ ∑ m ∈ Finset.range M,
            C * (((m + k + 1 : ℕ) : ℝ) ^ (-s) - ((m + 1 + k + 1 : ℕ) : ℝ) ^ (-s)) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hidx : m + 1 + k + 1 = m + k + 2 := by omega
          simpa [C, hidx] using rpow_succ_step_neg hs (m + k)
      _ = C * (((k + 1 : ℕ) : ℝ) ^ (-s) - ((M + k + 1 : ℕ) : ℝ) ^ (-s)) := by
          rw [← Finset.mul_sum, hteles]
      _ ≤ C * ((k + 1 : ℕ) : ℝ) ^ (-s) := by
          gcongr
          linarith [Real.rpow_nonneg (Nat.cast_nonneg (M + k + 1)) (-s)]
  have hsum : Summable (fun m : ℕ ↦ ((m + k + 1 : ℕ) : ℝ) ^ (-s - 1)) :=
    summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

private lemma sum_triangular_swap {N : ℕ} (f : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1), f n k =
      ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ico k N, f n k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨n, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
    omega
  · rintro ⟨n₁, k₁⟩ _ ⟨n₂, k₂⟩ _ h
    cases h
    rfl
  · rintro ⟨k, n⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
    exact ⟨⟨n, k⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩

private lemma cesaroConjExp_setup {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤) :
    1 < p.toReal ∧ 0 < p.toReal ∧ 1 < cesaroConjExp p ∧ 0 < cesaroConjExp p ∧
      (cesaroConjExp p).HolderConjugate p.toReal := by
  have hpr1 : 1 < p.toReal := one_lt_toReal_of_lt hp hpt
  have hpr0 : 0 < p.toReal := zero_lt_one.trans hpr1
  have hqr1 : 1 < cesaroConjExp p := one_lt_cesaroConjExp hp hpt
  have hqr0 : 0 < cesaroConjExp p := zero_lt_one.trans hqr1
  have hpq : (cesaroConjExp p).HolderConjugate p.toReal :=
    (holderConjugate_cesaroConjExp hp hpt).symm
  exact ⟨hpr1, hpr0, hqr1, hqr0, hpq⟩

private lemma lowerSchur_row_rpow_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M δ C₁ : ℝ} (hM : 0 ≤ M) (hC₁_pos : 0 < C₁)
    (hC₁_sum : ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℝ) ^ ((1 + (-γ + δ) * cesaroConjExp p) - 1) ≤
        C₁ * ((n + 1 : ℕ) : ℝ) ^ (1 + (-γ + δ) * cesaroConjExp p))
    (hK : ∀ n k, k ≤ n →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ)))
    (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    ‖∑ k ∈ Finset.range (n + 1), K n k * y k‖ ^ p.toReal ≤
      M ^ p.toReal * C₁ ^ (p.toReal / cesaroConjExp p) *
        ((n + 1 : ℕ) : ℝ) ^ (-(-δ * p.toReal) - 1) *
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-δ * p.toReal) * ‖y k‖ ^ p.toReal := by
  let pr := p.toReal
  let qr := cesaroConjExp p
  obtain ⟨_, hpr0, _, hqr0, hpq⟩ := cesaroConjExp_setup hp hpt
  let r : ℝ := 1 + (-γ + δ) * qr
  let s : ℝ := -δ * pr
  have hstep1 :
      ‖∑ k ∈ Finset.range (n + 1), K n k * y k‖ ≤
        M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
          ∑ k ∈ Finset.range (n + 1),
            ((k + 1 : ℕ) : ℝ) ^ (-γ + δ) * (((k + 1 : ℕ) : ℝ) ^ (-δ) * ‖y k‖) := by
    calc
      ‖∑ k ∈ Finset.range (n + 1), K n k * y k‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖K n k‖ * ‖y k‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [norm_mul]
      _ ≤ ∑ k ∈ Finset.range (n + 1),
          M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ)) * ‖y k‖ := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (hK n k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (norm_nonneg _)
      _ = M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
          ∑ k ∈ Finset.range (n + 1),
            ((k + 1 : ℕ) : ℝ) ^ (-γ + δ) * (((k + 1 : ℕ) : ℝ) ^ (-δ) * ‖y k‖) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hrw : ((k + 1 : ℕ) : ℝ) ^ (-γ) =
              ((k + 1 : ℕ) : ℝ) ^ (-γ + δ) * ((k + 1 : ℕ) : ℝ) ^ (-δ) := by
            rw [← Real.rpow_add hk_pos]
            ring_nf
          rw [hrw]
          ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range (n + 1))
    (f := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-γ + δ))
    (g := fun k ↦ ((k + 1 : ℕ) : ℝ) ^ (-δ) * ‖y k‖) hpq
    (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
  have hA_le :
      ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ (-γ + δ)) ^ qr ≤
        C₁ * ((n + 1 : ℕ) : ℝ) ^ r := by
    have hcongr :
        ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ (-γ + δ)) ^ qr =
          ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (r - 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1
      dsimp [r]
      ring
    rw [hcongr]
    exact hC₁_sum n
  have hB_eq :
      ∑ k ∈ Finset.range (n + 1), (((k + 1 : ℕ) : ℝ) ^ (-δ) * ‖y k‖) ^ pr =
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
  have hcomb :
      ‖∑ k ∈ Finset.range (n + 1), K n k * y k‖ ≤
        M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
          ((C₁ * ((n + 1 : ℕ) : ℝ) ^ r) ^ (1 / qr) *
            (∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr) ^ (1 / pr)) := by
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine hholder.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact Real.rpow_le_rpow (by positivity) hA_le (by positivity)
    · rw [hB_eq]
  refine (Real.rpow_le_rpow (norm_nonneg _) hcomb hpr0.le).trans_eq ?_
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hM (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC₁_pos.le (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hn0.le, ← Real.rpow_mul hC₁_pos.le,
    ← Real.rpow_mul (Real.rpow_nonneg hn0.le r), ← Real.rpow_mul hn0.le,
    ← Real.rpow_mul hsum_nn, one_div_mul_cancel hpr0.ne', Real.rpow_one]
  have hexp : (γ - 1) * pr + r * (1 / qr * pr) = -s - 1 := by
    have hpq_rel : 1 / pr + 1 / qr = 1 := one_div_add_one_div_cesaroConjExp hp hpt
    have hpr_qr : pr / qr - pr = -1 := by
      have h := congrArg (· * pr) hpq_rel
      rw [add_mul, one_div_mul_cancel hpr0.ne', show 1 / qr * pr = pr / qr by ring,
        one_mul] at h
      linarith
    have hr_mul : r * (1 / qr * pr) = pr / qr + (-γ + δ) * pr := by
      dsimp [r]
      calc
        (1 + (-γ + δ) * qr) * (1 / qr * pr)
          = 1 / qr * pr + (-γ + δ) * (qr * (1 / qr)) * pr := by ring
        _ = pr / qr + (-γ + δ) * pr := by
            rw [mul_one_div_cancel hqr0.ne', mul_one, show 1 / qr * pr = pr / qr by ring]
    rw [hr_mul]
    dsimp [s]
    linarith
  have hmul_exp :
      M ^ pr * ((n + 1 : ℕ) : ℝ) ^ ((γ - 1) * pr) *
        (C₁ ^ (1 / qr * pr) * ((n + 1 : ℕ) : ℝ) ^ (r * (1 / qr * pr)) *
          ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr) =
      M ^ pr * C₁ ^ (pr / qr) *
        (((n + 1 : ℕ) : ℝ) ^ ((γ - 1) * pr) * ((n + 1 : ℕ) : ℝ) ^ (r * (1 / qr * pr))) *
        ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr := by
    rw [show 1 / qr * pr = pr / qr by ring]
    ring
  rw [hmul_exp, ← Real.rpow_add hn0, hexp]

private lemma lowerSchur_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M : ℝ} (hγ : γ < 1 / cesaroConjExp p) (hM : 0 ≤ M)
    (hK : ∀ n k, k ≤ n →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ))) :
    ∃ B ≥ 0, ∀ y : lp (fun _ : ℕ ↦ ℂ) p,
      ∃ (mem : Memℓp (fun n ↦ ∑ k ∈ Finset.range (n + 1), K n k * y k) p),
        ‖(⟨fun n ↦ ∑ k ∈ Finset.range (n + 1), K n k * y k, mem⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ ≤
          B * ‖y‖ := by
  let pr := p.toReal
  let qr := cesaroConjExp p
  obtain ⟨_, hpr0, _, hqr0, _⟩ := cesaroConjExp_setup hp hpt
  let δ : ℝ := (γ - 1 / qr) / 2
  have hδ : δ < 0 := by dsimp [δ]; linarith
  let r : ℝ := 1 + (-γ + δ) * qr
  have hr : 0 < r := by
    have hγq : γ * qr < 1 := (lt_div_iff₀ hqr0).mp hγ
    have hqr_ne : qr ≠ 0 := hqr0.ne'
    have hr_eq : r = (1 - γ * qr) / 2 := by dsimp [r, δ]; field_simp [hqr_ne]; ring
    rw [hr_eq]; linarith
  let s : ℝ := -δ * pr
  have hs : 0 < s := mul_pos (neg_pos.mpr hδ) hpr0
  let C₁ : ℝ := Classical.choose (sum_range_rpow_le_pos hr)
  have hC₁_spec := Classical.choose_spec (sum_range_rpow_le_pos hr)
  have hC₁_pos : 0 < C₁ := hC₁_spec.1
  let C₂ : ℝ := Classical.choose (sum_and_summable_rpow_neg hs)
  have hC₂_spec := Classical.choose_spec (sum_and_summable_rpow_neg hs)
  have hC₂_pos : 0 < C₂ := hC₂_spec.1
  let B : ℝ := M * C₁ ^ (1 / qr) * C₂ ^ (1 / pr)
  have hB_nonneg : 0 ≤ B := by positivity
  have hbound : ∀ (y : lp (fun _ : ℕ ↦ ℂ) p) (S : Finset ℕ),
      ∑ n ∈ S, ‖∑ k ∈ Finset.range (n + 1), K n k * y k‖ ^ pr ≤ (B * ‖y‖) ^ pr := by
    intro y S
    let N : ℕ := S.sup id + 1
    have hSN : S ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    have hrow : ∀ n : ℕ,
        ‖∑ k ∈ Finset.range (n + 1), K n k * y k‖ ^ pr ≤
          M ^ pr * C₁ ^ (pr / qr) * ((n + 1 : ℕ) : ℝ) ^ (-s - 1) *
            ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr :=
      lowerSchur_row_rpow_le hp hpt K hM hC₁_pos hC₁_spec.2 hK y
    calc
      ∑ n ∈ S, ‖∑ k ∈ Finset.range (n + 1), K n k * y k‖ ^ pr
        ≤ ∑ n ∈ Finset.range N, ‖∑ k ∈ Finset.range (n + 1), K n k * y k‖ ^ pr :=
          Finset.sum_le_sum_of_subset_of_nonneg hSN fun _ _ _ ↦ by positivity
      _ ≤ ∑ n ∈ Finset.range N,
            M ^ pr * C₁ ^ (pr / qr) * ((n + 1 : ℕ) : ℝ) ^ (-s - 1) *
              ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr :=
          Finset.sum_le_sum fun n _ ↦ hrow n
      _ = M ^ pr * C₁ ^ (pr / qr) *
            ∑ n ∈ Finset.range N, ∑ k ∈ Finset.range (n + 1),
              ((n + 1 : ℕ) : ℝ) ^ (-s - 1) * (((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = M ^ pr * C₁ ^ (pr / qr) *
            ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr *
              ∑ n ∈ Finset.Ico k N, ((n + 1 : ℕ) : ℝ) ^ (-s - 1) := by
          rw [sum_triangular_swap]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
      _ ≤ M ^ pr * C₁ ^ (pr / qr) *
            ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr *
              (C₂ * ((k + 1 : ℕ) : ℝ) ^ (-s)) := by
          gcongr with k
          have hIco :
              ∑ n ∈ Finset.Ico k N, ((n + 1 : ℕ) : ℝ) ^ (-s - 1) =
                ∑ m ∈ Finset.range (N - k), ((m + k + 1 : ℕ) : ℝ) ^ (-s - 1) := by
            refine Finset.sum_bij (fun n _ ↦ n - k) ?_ ?_ ?_ ?_
            · intro n hn
              rw [Finset.mem_Ico] at hn
              exact Finset.mem_range.mpr (by omega)
            · intro n₁ hn₁ n₂ hn₂ h
              rw [Finset.mem_Ico] at hn₁ hn₂
              omega
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨m + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn
              rw [Finset.mem_Ico] at hn
              congr 2
              omega
          rw [hIco]
          exact (hC₂_spec.2 k).1.sum_le_tsum _ (fun _ _ ↦ by positivity) |>.trans (hC₂_spec.2 k).2
      _ = M ^ pr * C₁ ^ (pr / qr) * C₂ * ∑ k ∈ Finset.range N, ‖y k‖ ^ pr := by
          rw [mul_assoc (M ^ pr * C₁ ^ (pr / qr)) C₂]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hcancel : ((k + 1 : ℕ) : ℝ) ^ s * ((k + 1 : ℕ) : ℝ) ^ (-s) = 1 := by
            rw [← Real.rpow_add hk0, add_neg_cancel, Real.rpow_zero]
          calc
            ((k + 1 : ℕ) : ℝ) ^ s * ‖y k‖ ^ pr * (C₂ * ((k + 1 : ℕ) : ℝ) ^ (-s))
              = C₂ * (((k + 1 : ℕ) : ℝ) ^ s * ((k + 1 : ℕ) : ℝ) ^ (-s)) * ‖y k‖ ^ pr := by ring
            _ = C₂ * ‖y k‖ ^ pr := by rw [hcancel, mul_one]
      _ ≤ M ^ pr * C₁ ^ (pr / qr) * C₂ * ‖y‖ ^ pr := by
          gcongr
          exact lp.sum_rpow_le_norm_rpow hpr0 y (Finset.range N)
      _ = (B * ‖y‖) ^ pr := by
          dsimp [B]
          rw [Real.mul_rpow hB_nonneg (norm_nonneg y),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hM (by positivity),
            ← Real.rpow_mul hC₁_pos.le, ← Real.rpow_mul hC₂_pos.le,
            one_div_mul_cancel hpr0.ne', Real.rpow_one,
            show 1 / qr * pr = pr / qr by ring]
  exact ⟨B, hB_nonneg, fun y ↦ ⟨memℓp_gen' (hbound y),
    lp.norm_le_of_forall_sum_le hpr0 (mul_nonneg hB_nonneg (norm_nonneg y)) (hbound y)⟩⟩

/-- Lower-triangular weighted Schur test on $\ell^p(\mathbb{N}, \mathbb{C})$: if
$\gamma < 1 / q = (p - 1) / p$ and $|K(n, k)| \le M (n + 1)^{\gamma - 1} (k + 1)^{-\gamma}$ for
$k \le n$, then $(T y)_n = \sum_{k=0}^n K(n, k) y_k$ defines a bounded linear operator on
$\ell^p(\mathbb{N}, \mathbb{C})$. -/
def lowerSchurOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M : ℝ} (hγ : γ < 1 / cesaroConjExp p) (hM : 0 ≤ M)
    (hK : ∀ n k, k ≤ n →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ))) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun n ↦ ∑ k ∈ Finset.range (n + 1), K n k * y k,
        ((Classical.choose_spec (lowerSchur_bound hp hpt K hγ hM hK)).2 y).1⟩
      map_add' := fun x y ↦ by
        ext n
        change (∑ k ∈ Finset.range (n + 1), K n k * (x k + y k)) =
          (∑ k ∈ Finset.range (n + 1), K n k * x k) +
            (∑ k ∈ Finset.range (n + 1), K n k * y k)
        simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext n
        change (∑ k ∈ Finset.range (n + 1), K n k * (c * x k)) =
          c * ∑ k ∈ Finset.range (n + 1), K n k * x k
        simp [← Finset.mul_sum, mul_left_comm] }
    (Classical.choose (lowerSchur_bound hp hpt K hγ hM hK))
    (fun y ↦ ((Classical.choose_spec (lowerSchur_bound hp hpt K hγ hM hK)).2 y).2)

/-- Coordinate evaluation of `lowerSchurOp`. -/
@[simp, grind =]
theorem lowerSchurOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M : ℝ} (hγ : γ < 1 / cesaroConjExp p) (hM : 0 ≤ M)
    (hK : ∀ n k, k ≤ n →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ)))
    (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    lowerSchurOp p hp hpt K hγ hM hK y n = ∑ k ∈ Finset.range (n + 1), K n k * y k := by
  simp only [lowerSchurOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Row-wise summability for upper-triangular Schur kernels with $\gamma > 1 / q$. -/
theorem summable_upperSchur_row {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M : ℝ} (hγ : 1 / cesaroConjExp p < γ) (hM : 0 ≤ M)
    (hK : ∀ n k, n < k →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ)))
    (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    Summable (fun m : ℕ ↦ K n (m + (n + 1)) * y (m + (n + 1))) := by
  set pr := p.toReal
  set qr := cesaroConjExp p
  obtain ⟨hpr1, hpr0, hqr1, hqr0, hpq⟩ := cesaroConjExp_setup hp hpt
  have hγq : 0 < γ * qr - 1 := by
    have := (div_lt_iff₀ hqr0).mp hγ
    linarith
  obtain ⟨C₀, _, hC₀⟩ := sum_and_summable_rpow_neg hγq
  have hsum_w : Summable (fun m : ℕ ↦ (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ)) ^ qr) := by
    refine (hC₀ (n + 1)).1.congr fun m ↦ ?_
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  have hsum_y : Summable (fun m : ℕ ↦ ‖y (m + (n + 1))‖ ^ pr) :=
    (summable_nat_add_iff (n + 1)).mpr ((lp.memℓp y).summable hpr0)
  have hpart : ∀ L : ℕ,
      ∑ m ∈ Finset.range L, ‖K n (m + (n + 1)) * y (m + (n + 1))‖ ≤
        M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
          ((∑' m : ℕ, (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ)) ^ qr) ^ (1 / qr) *
            (∑' m : ℕ, ‖y (m + (n + 1))‖ ^ pr) ^ (1 / pr)) := by
    intro L
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range L)
      (f := fun m ↦ ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ))
      (g := fun m ↦ ‖y (m + (n + 1))‖) hpq
      (fun _ _ ↦ by positivity) (fun _ _ ↦ norm_nonneg _)
    calc
      ∑ m ∈ Finset.range L, ‖K n (m + (n + 1)) * y (m + (n + 1))‖
        ≤ ∑ m ∈ Finset.range L,
            M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ)) *
              ‖y (m + (n + 1))‖ := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hK n (m + (n + 1)) (by omega)) (norm_nonneg _)
      _ = M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
            ∑ m ∈ Finset.range L, ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ) * ‖y (m + (n + 1))‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
            ((∑' m : ℕ, (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ)) ^ qr) ^ (1 / qr) *
              (∑' m : ℕ, ‖y (m + (n + 1))‖ ^ pr) ^ (1 / pr)) := by
          refine mul_le_mul_of_nonneg_left (hholder.trans ?_) (by positivity)
          refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
          · exact Real.rpow_le_rpow (by positivity)
              (hsum_w.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
          · exact Real.rpow_le_rpow (by positivity)
              (hsum_y.sum_le_tsum _ fun _ _ ↦ by positivity) (by positivity)
  exact Summable.of_norm (summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hpart)

private lemma summable_upperSchur_weighted_tail {p : ℝ≥0∞} (hp : 1 < p)
    (hpt : p ≠ ⊤) {r : ℝ} (hr : 0 < r) (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    Summable (fun k : ℕ ↦
      if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ p.toReal else 0) := by
  have hpr0 : 0 < p.toReal := zero_lt_one.trans (one_lt_toReal_of_lt hp hpt)
  have hsum_yk : Summable (fun k : ℕ ↦ ‖y k‖ ^ p.toReal) := (lp.memℓp y).summable hpr0
  refine hsum_yk.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
  split_ifs
  · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (-r) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hk1 (neg_nonpos.mpr hr.le)
    exact mul_le_of_le_one_left (by positivity) hpow_le
  · positivity

private lemma upperSchur_row_norm_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M C₂ : ℝ} (hγ : 1 / cesaroConjExp p < γ) (hM : 0 ≤ M) (hC₂_pos : 0 < C₂)
    (hC₂_sum : ∀ k : ℕ,
      Summable (fun m : ℕ ↦
        ((m + k + 1 : ℕ) : ℝ) ^ (-((γ * cesaroConjExp p - 1) / 2) - 1)) ∧
      (∑' m : ℕ, ((m + k + 1 : ℕ) : ℝ) ^ (-((γ * cesaroConjExp p - 1) / 2) - 1)) ≤
        C₂ * ((k + 1 : ℕ) : ℝ) ^ (-((γ * cesaroConjExp p - 1) / 2)))
    (hK : ∀ n k, n < k →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ)))
    (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    ‖∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1))‖ ≤
      M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
        ((C₂ * ((n + 1 : ℕ) : ℝ) ^ (-((γ * cesaroConjExp p - 1) / 2))) ^
            (1 / cesaroConjExp p) *
          (∑' k : ℕ,
              if n < k then
                ((k + 1 : ℕ) : ℝ) ^ (-((γ - 1 / cesaroConjExp p) / 2 * p.toReal)) *
                  ‖y k‖ ^ p.toReal
              else 0) ^ (1 / p.toReal)) := by
  let pr := p.toReal
  let qr := cesaroConjExp p
  obtain ⟨_, hpr0, _, hqr0, hpq⟩ := cesaroConjExp_setup hp hpt
  let δ : ℝ := (γ - 1 / qr) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let r : ℝ := δ * pr
  have hr : 0 < r := mul_pos hδ hpr0
  let s : ℝ := (γ * qr - 1) / 2
  have hs : 0 < s := by
    have hγq : 1 < γ * qr := (div_lt_iff₀ hqr0).mp hγ
    dsimp [s]; linarith
  have hsum_ind := summable_upperSchur_weighted_tail hp hpt hr y n
  let U : ℝ :=
    M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
      ((C₂ * ((n + 1 : ℕ) : ℝ) ^ (-s)) ^ (1 / qr) *
        (∑' k : ℕ, if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0) ^ (1 / pr))
  have hpart : ∀ L : ℕ,
      ∑ m ∈ Finset.range L, ‖K n (m + (n + 1)) * y (m + (n + 1))‖ ≤ U := by
    intro L
    have hstep1 :
        ∑ m ∈ Finset.range L, ‖K n (m + (n + 1)) * y (m + (n + 1))‖ ≤
          M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
            ∑ m ∈ Finset.range L,
              ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ + δ) *
                (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-δ) * ‖y (m + (n + 1))‖) := by
      calc
        ∑ m ∈ Finset.range L, ‖K n (m + (n + 1)) * y (m + (n + 1))‖
          ≤ ∑ m ∈ Finset.range L,
              M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ)) *
                ‖y (m + (n + 1))‖ := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hK n (m + (n + 1)) (by omega)) (norm_nonneg _)
        _ = M * ((n + 1 : ℕ) : ℝ) ^ (γ - 1) *
              ∑ m ∈ Finset.range L,
                ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ + δ) *
                  (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-δ) * ‖y (m + (n + 1))‖) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hm0 : (0 : ℝ) < ((m + (n + 1) + 1 : ℕ) : ℝ) := by positivity
            have hrw : ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ) =
                ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ + δ) *
                  ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-δ) := by
              rw [← Real.rpow_add hm0]; ring_nf
            rw [hrw]; ring
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.range L)
      (f := fun m ↦ ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ + δ))
      (g := fun m ↦ ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-δ) * ‖y (m + (n + 1))‖) hpq
      (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    have hA_le :
        ∑ m ∈ Finset.range L, (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ + δ)) ^ qr ≤
          C₂ * ((n + 1 : ℕ) : ℝ) ^ (-s) := by
      have hcongr :
          ∑ m ∈ Finset.range L, (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-γ + δ)) ^ qr =
            ∑ m ∈ Finset.range L, ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-s - 1) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hqr_ne : qr ≠ 0 := hqr0.ne'
        rw [← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; dsimp [s, δ]; field_simp [hqr_ne]; ring
      rw [hcongr]
      have h1 := (hC₂_sum (n + 1)).1.sum_le_tsum (Finset.range L) (fun _ _ ↦ by positivity)
      have h3 : ((n + 2 : ℕ) : ℝ) ^ (-s) ≤ ((n + 1 : ℕ) : ℝ) ^ (-s) := by
        rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) s)
          (Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast (by omega : n + 1 ≤ n + 2)) hs.le)
      exact h1.trans ((hC₂_sum (n + 1)).2.trans (mul_le_mul_of_nonneg_left h3 hC₂_pos.le))
    have hB_le :
        ∑ m ∈ Finset.range L,
          (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-δ) * ‖y (m + (n + 1))‖) ^ pr ≤
          ∑' k : ℕ, (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0) := by
      let emb : ℕ ↪ ℕ := ⟨fun m ↦ m + (n + 1), add_left_injective (n + 1)⟩
      have hmap :
          ∑ m ∈ Finset.range L,
            (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-δ) * ‖y (m + (n + 1))‖) ^ pr =
          ∑ k ∈ (Finset.range L).map emb,
            (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hlt : n < emb m := by change n < m + (n + 1); omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim]
        change (((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-δ) * ‖y (m + (n + 1))‖) ^ pr =
          ((m + (n + 1) + 1 : ℕ) : ℝ) ^ (-r) * ‖y (m + (n + 1))‖ ^ pr
        dsimp [r]
        rw [Real.mul_rpow (by positivity) (norm_nonneg _),
          ← Real.rpow_mul (Nat.cast_nonneg _), neg_mul]
      rw [hmap]
      exact hsum_ind.sum_le_tsum _ fun k _ ↦ by split_ifs <;> positivity
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine hholder.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact Real.rpow_le_rpow (by positivity) hA_le (by positivity)
    · exact Real.rpow_le_rpow (by positivity) hB_le (by positivity)
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖K n (m + (n + 1)) * y (m + (n + 1))‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hpart
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_of_sum_range_le hpart)

private lemma upperSchur_row_rpow_le {p : ℝ≥0∞} (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M C₂ : ℝ} (hγ : 1 / cesaroConjExp p < γ) (hM : 0 ≤ M) (hC₂_pos : 0 < C₂)
    (hC₂_sum : ∀ k : ℕ,
      Summable (fun m : ℕ ↦
        ((m + k + 1 : ℕ) : ℝ) ^ (-((γ * cesaroConjExp p - 1) / 2) - 1)) ∧
      (∑' m : ℕ, ((m + k + 1 : ℕ) : ℝ) ^ (-((γ * cesaroConjExp p - 1) / 2) - 1)) ≤
        C₂ * ((k + 1 : ℕ) : ℝ) ^ (-((γ * cesaroConjExp p - 1) / 2)))
    (hK : ∀ n k, n < k →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ)))
    (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    ‖∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1))‖ ^ p.toReal ≤
      M ^ p.toReal * C₂ ^ (p.toReal / cesaroConjExp p) *
        ((n + 1 : ℕ) : ℝ) ^ ((γ - 1 / cesaroConjExp p) / 2 * p.toReal - 1) *
        ∑' k : ℕ,
          if n < k then
            ((k + 1 : ℕ) : ℝ) ^ (-((γ - 1 / cesaroConjExp p) / 2 * p.toReal)) *
              ‖y k‖ ^ p.toReal
          else 0 := by
  let pr := p.toReal
  let qr := cesaroConjExp p
  obtain ⟨_, hpr0, _, hqr0, _⟩ := cesaroConjExp_setup hp hpt
  let δ : ℝ := (γ - 1 / qr) / 2
  let r : ℝ := δ * pr
  let s : ℝ := (γ * qr - 1) / 2
  have hnorm_le := upperSchur_row_norm_le hp hpt K hγ hM hC₂_pos hC₂_sum hK y n
  have htsum_nn :
      0 ≤ ∑' k : ℕ, (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0) :=
    tsum_nonneg fun k ↦ by split_ifs <;> positivity
  refine (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hpr0.le).trans_eq ?_
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hM (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hC₂_pos.le (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hn0.le, ← Real.rpow_mul hC₂_pos.le,
    ← Real.rpow_mul (Real.rpow_nonneg hn0.le (-s)),
    ← Real.rpow_mul hn0.le, ← Real.rpow_mul htsum_nn,
    one_div_mul_cancel hpr0.ne', Real.rpow_one]
  have hexp : (γ - 1) * pr + -s * (1 / qr * pr) = r - 1 := by
    have hpq_rel : 1 / pr + 1 / qr = 1 := one_div_add_one_div_cesaroConjExp hp hpt
    have hpr_qr : pr / qr - pr = -1 := by
      have h := congrArg (· * pr) hpq_rel
      rw [add_mul, one_div_mul_cancel hpr0.ne', show 1 / qr * pr = pr / qr by ring,
        one_mul] at h
      linarith
    have hs_mul : s * (1 / qr * pr) = r := by
      dsimp [r, s, δ]
      calc
        (γ * qr - 1) / 2 * (1 / qr * pr)
          = (γ * (qr * (1 / qr)) - 1 / qr) / 2 * pr := by ring
        _ = (γ - 1 / qr) / 2 * pr := by rw [mul_one_div_cancel hqr0.ne', mul_one]
    have hr_two : 2 * r = γ * pr - pr / qr := by
      dsimp [r, δ]
      calc
        2 * ((γ - 1 / qr) / 2 * pr) = γ * pr - 1 / qr * pr := by ring
        _ = γ * pr - pr / qr := by rw [show 1 / qr * pr = pr / qr by ring]
    linarith [show -s * (1 / qr * pr) = -(s * (1 / qr * pr)) by ring]
  have hmul_exp :
      M ^ pr * ((n + 1 : ℕ) : ℝ) ^ ((γ - 1) * pr) *
        (C₂ ^ (1 / qr * pr) * ((n + 1 : ℕ) : ℝ) ^ (-s * (1 / qr * pr)) *
          ∑' k : ℕ, (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0)) =
      M ^ pr * C₂ ^ (pr / qr) *
        (((n + 1 : ℕ) : ℝ) ^ ((γ - 1) * pr) * ((n + 1 : ℕ) : ℝ) ^ (-s * (1 / qr * pr))) *
        ∑' k : ℕ, (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0) := by
    rw [show 1 / qr * pr = pr / qr by ring]
    ring
  change _ = M ^ pr * C₂ ^ (pr / qr) * ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
    ∑' k : ℕ, (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0)
  rw [hmul_exp, ← Real.rpow_add hn0, hexp]

private lemma upperSchur_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M : ℝ} (hγ : 1 / cesaroConjExp p < γ) (hM : 0 ≤ M)
    (hK : ∀ n k, n < k →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ))) :
    ∃ B ≥ 0, ∀ y : lp (fun _ : ℕ ↦ ℂ) p,
      ∃ (mem : Memℓp (fun n ↦ ∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1))) p),
        ‖(⟨fun n ↦ ∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1)), mem⟩ :
            lp (fun _ : ℕ ↦ ℂ) p)‖ ≤
          B * ‖y‖ := by
  let pr := p.toReal
  let qr := cesaroConjExp p
  obtain ⟨_, hpr0, _, hqr0, _⟩ := cesaroConjExp_setup hp hpt
  let δ : ℝ := (γ - 1 / qr) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let r : ℝ := δ * pr
  have hr : 0 < r := mul_pos hδ hpr0
  let s : ℝ := (γ * qr - 1) / 2
  have hs : 0 < s := by
    have hγq : 1 < γ * qr := (div_lt_iff₀ hqr0).mp hγ
    dsimp [s]; linarith
  let C₁ : ℝ := Classical.choose (sum_range_rpow_le_pos hr)
  have hC₁_spec := Classical.choose_spec (sum_range_rpow_le_pos hr)
  have hC₁_pos : 0 < C₁ := hC₁_spec.1
  let C₂ : ℝ := Classical.choose (sum_and_summable_rpow_neg hs)
  have hC₂_spec := Classical.choose_spec (sum_and_summable_rpow_neg hs)
  have hC₂_pos : 0 < C₂ := hC₂_spec.1
  let B : ℝ := M * C₂ ^ (1 / qr) * C₁ ^ (1 / pr)
  have hB_nonneg : 0 ≤ B := by positivity
  have hbound : ∀ (y : lp (fun _ : ℕ ↦ ℂ) p) (S : Finset ℕ),
      ∑ n ∈ S, ‖∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1))‖ ^ pr ≤ (B * ‖y‖) ^ pr := by
    intro y S
    let N : ℕ := S.sup id + 1
    have hSN : S ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
    have hsum_yk : Summable (fun k : ℕ ↦ ‖y k‖ ^ pr) := (lp.memℓp y).summable hpr0
    have hsum_ind := summable_upperSchur_weighted_tail hp hpt hr y
    have hrow : ∀ n : ℕ,
        ‖∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1))‖ ^ pr ≤
          M ^ pr * C₂ ^ (pr / qr) * ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
            ∑' k : ℕ, (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0) :=
      upperSchur_row_rpow_le hp hpt K hγ hM hC₂_pos hC₂_spec.2 hK y
    have hsum_scaled : ∀ n ∈ Finset.range N,
        Summable (fun k : ℕ ↦
          ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
            (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0)) :=
      fun n _ ↦ (hsum_ind n).mul_left _
    calc
      ∑ n ∈ S, ‖∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1))‖ ^ pr
        ≤ ∑ n ∈ Finset.range N, ‖∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1))‖ ^ pr :=
          Finset.sum_le_sum_of_subset_of_nonneg hSN fun _ _ _ ↦ by positivity
      _ ≤ ∑ n ∈ Finset.range N,
            M ^ pr * C₂ ^ (pr / qr) * ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
              ∑' k : ℕ, (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0) :=
          Finset.sum_le_sum fun n _ ↦ hrow n
      _ = M ^ pr * C₂ ^ (pr / qr) *
            ∑ n ∈ Finset.range N, ∑' k : ℕ,
              ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
                (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_assoc (M ^ pr * C₂ ^ (pr / qr)), ← tsum_mul_left]
      _ = M ^ pr * C₂ ^ (pr / qr) *
            ∑' k : ℕ, ∑ n ∈ Finset.range N,
              ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
                (if n < k then ((k + 1 : ℕ) : ℝ) ^ (-r) * ‖y k‖ ^ pr else 0) := by
          rw [Summable.tsum_finsetSum hsum_scaled]
      _ ≤ M ^ pr * C₂ ^ (pr / qr) * ∑' k : ℕ, C₁ * ‖y k‖ ^ pr := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Summable.tsum_le_tsum (fun k ↦ ?_)
            (summable_sum hsum_scaled) (hsum_yk.mul_left C₁)
          rcases k with _ | k
          · simp only [Nat.cast_add, Nat.cast_one, not_lt_zero, ↓reduceIte, mul_zero,
              sum_const_zero]
            positivity
          · have hsub :
                ∑ n ∈ Finset.range N,
                  ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
                    (if n < k + 1 then ((k + 2 : ℕ) : ℝ) ^ (-r) * ‖y (k + 1)‖ ^ pr else 0) ≤
                (∑ n ∈ Finset.range (k + 1), ((n + 1 : ℕ) : ℝ) ^ (r - 1)) *
                  (((k + 2 : ℕ) : ℝ) ^ (-r) * ‖y (k + 1)‖ ^ pr) := by
              rw [Finset.sum_mul]
              calc
                ∑ n ∈ Finset.range N,
                    ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
                      (if n < k + 1 then ((k + 2 : ℕ) : ℝ) ^ (-r) * ‖y (k + 1)‖ ^ pr else 0)
                  = ∑ n ∈ (Finset.range N).filter (· < k + 1),
                      ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
                        (((k + 2 : ℕ) : ℝ) ^ (-r) * ‖y (k + 1)‖ ^ pr) := by
                    rw [Finset.sum_filter]
                    exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
                _ ≤ ∑ n ∈ Finset.range (k + 1),
                      ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
                        (((k + 2 : ℕ) : ℝ) ^ (-r) * ‖y (k + 1)‖ ^ pr) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
                    intro n hn
                    exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
            have hk_le : ((k + 1 : ℕ) : ℝ) ^ r ≤ ((k + 2 : ℕ) : ℝ) ^ r :=
              Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast (by omega : k + 1 ≤ k + 2)) hr.le
            have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
            have hcancel : ((k + 2 : ℕ) : ℝ) ^ r * ((k + 2 : ℕ) : ℝ) ^ (-r) = 1 := by
              rw [← Real.rpow_add hk2_pos, add_neg_cancel, Real.rpow_zero]
            calc
              ∑ n ∈ Finset.range N,
                  ((n + 1 : ℕ) : ℝ) ^ (r - 1) *
                    (if n < k + 1 then ((k + 2 : ℕ) : ℝ) ^ (-r) * ‖y (k + 1)‖ ^ pr else 0)
                ≤ (C₁ * ((k + 1 : ℕ) : ℝ) ^ r) *
                    (((k + 2 : ℕ) : ℝ) ^ (-r) * ‖y (k + 1)‖ ^ pr) :=
                  hsub.trans (mul_le_mul_of_nonneg_right (hC₁_spec.2 k) (by positivity))
              _ ≤ (C₁ * ((k + 2 : ℕ) : ℝ) ^ r) *
                    (((k + 2 : ℕ) : ℝ) ^ (-r) * ‖y (k + 1)‖ ^ pr) := by
                  gcongr
              _ = C₁ * (((k + 2 : ℕ) : ℝ) ^ r * ((k + 2 : ℕ) : ℝ) ^ (-r)) * ‖y (k + 1)‖ ^ pr := by
                  ring
              _ = C₁ * ‖y (k + 1)‖ ^ pr := by rw [hcancel, mul_one]
      _ = M ^ pr * C₂ ^ (pr / qr) * C₁ * ‖y‖ ^ pr := by
          rw [tsum_mul_left, ← lp.norm_rpow_eq_tsum hpr0 y]
          ring
      _ = (B * ‖y‖) ^ pr := by
          dsimp [B]
          rw [Real.mul_rpow hB_nonneg (norm_nonneg y),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hM (by positivity),
            ← Real.rpow_mul hC₂_pos.le, ← Real.rpow_mul hC₁_pos.le,
            one_div_mul_cancel hpr0.ne', Real.rpow_one,
            show 1 / qr * pr = pr / qr by ring]
  exact ⟨B, hB_nonneg, fun y ↦ ⟨memℓp_gen' (hbound y),
    lp.norm_le_of_forall_sum_le hpr0 (mul_nonneg hB_nonneg (norm_nonneg y)) (hbound y)⟩⟩

/-- Upper-triangular weighted Schur test on $\ell^p(\mathbb{N}, \mathbb{C})$: if
$1 / q < \gamma$ and $|K(n, k)| \le M (n + 1)^{\gamma - 1} (k + 1)^{-\gamma}$ for $n < k$, then
$(T y)_n = \sum_{m=0}^\infty K(n, m + n + 1) y_{m + n + 1}$ defines a bounded linear operator on
$\ell^p(\mathbb{N}, \mathbb{C})$. -/
def upperSchurOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M : ℝ} (hγ : 1 / cesaroConjExp p < γ) (hM : 0 ≤ M)
    (hK : ∀ n k, n < k →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ))) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨fun n ↦ ∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1)),
        ((Classical.choose_spec (upperSchur_bound hp hpt K hγ hM hK)).2 y).1⟩
      map_add' := fun x y ↦ by
        ext n
        change (∑' m : ℕ, K n (m + (n + 1)) * (x (m + (n + 1)) + y (m + (n + 1)))) =
          (∑' m : ℕ, K n (m + (n + 1)) * x (m + (n + 1))) +
            (∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1)))
        simp_rw [mul_add]
        exact (summable_upperSchur_row hp hpt K hγ hM hK x n).tsum_add
          (summable_upperSchur_row hp hpt K hγ hM hK y n)
      map_smul' := fun c x ↦ by
        ext n
        change (∑' m : ℕ, K n (m + (n + 1)) * (c * x (m + (n + 1)))) =
          c * ∑' m : ℕ, K n (m + (n + 1)) * x (m + (n + 1))
        simp_rw [mul_left_comm (K n _) c]
        rw [tsum_mul_left] }
    (Classical.choose (upperSchur_bound hp hpt K hγ hM hK))
    (fun y ↦ ((Classical.choose_spec (upperSchur_bound hp hpt K hγ hM hK)).2 y).2)

/-- Coordinate evaluation of `upperSchurOp`. -/
@[simp, grind =]
theorem upperSchurOp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ⊤)
    (K : ℕ → ℕ → ℂ) {γ M : ℝ} (hγ : 1 / cesaroConjExp p < γ) (hM : 0 ≤ M)
    (hK : ∀ n k, n < k →
      ‖K n k‖ ≤ M * (((n + 1 : ℕ) : ℝ) ^ (γ - 1) * ((k + 1 : ℕ) : ℝ) ^ (-γ)))
    (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    upperSchurOp p hp hpt K hγ hM hK y n = ∑' m : ℕ, K n (m + (n + 1)) * y (m + (n + 1)) := by
  simp only [upperSchurOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

end Papers.arxiv_2402_10170

end
