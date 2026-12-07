module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v2), https://arxiv.org/abs/2411.14297v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.Basic
public import Papers.arxiv_2411_14297.SolenoidMap
public import PaperLib.Dynamics.Ergodic.DyadicSolenoid
public import PaperLib.MeasureTheory.Geometric.AhlforsRegular
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Solenoid Attractor Dimensions and Appendix B Cantor-Comb Measure Approximation

Formalizes the exact dimension coincidence of the Smale--Williams solenoid attractor (`MAIN.tex`
Section 3.4, lines 380–384, Eq. `(13)`) and Appendix B (`Estimating the invariant measure of the
Solenoid Map`, `MAIN.tex` lines 559–606, Eqs. `(B1)`–`(B3)`) of Ignacio del Amo, George Datseris,
and Mark Holland, *"Limitations of the Generalized Pareto Distribution-based estimators for the
local dimension"* (`arXiv:2411.14297v2`).

## Main declarations
- `solenoidBackAngle`, `solenoidBackAngle_succ`, `two_nsmul_coe_solenoidBackAngle`: backward
  angle recursion `(B1)` for preimage branches landing on the Poincaré section $P_{\varphi_k}$
  after $k$ iterates, with exponential damping of $\varphi_k$ (`abs_solenoidBackAngle_sub`).
- `solenoidFiberIter`, `solenoidFiberPoint`, `solenoidFiberPoint_eq_sum`,
  `solenoidFiberPoint_mem_solenoidIter`, `dist_solenoidFiberPoint_le_four_pow`: forward $v$-orbit
  recursion `(B2)`, closed-form finite geometric expansion, membership in $f_S^k(\mathbb{T}_S)$,
  and $2 a^k \le 2 / 4^k$ diameter bound for connected components of
  $f_S^k(\mathbb{T}_S) \cap P_{\varphi_k}$.
- `solenoidCombTerm`, `solenoidCombMeasure`: discrete Cantor-comb approximation `(B3)` to the
  invariant measure of a ball $B_r(\varphi_k, v_k^{\Gamma^*})$.
- `dist_solenoidBranchPoint_sibling`, `dist_solenoidBranchPoint_other_gt`,
  `solenoidCombMeasure_eq_linear_of_lt_sibling`, `solenoidCombMeasure_eq_two_branch`,
  `solenoidCombMeasure_half_ratio_lt_half`: exact closest-sibling separation $a^{k-1}$,
  non-sibling separation $> \frac{8}{3} a^{k-1}$, linear scaling $r / (2^k \pi)$ below $a^{k-1}$,
  two-branch square-root formula on $[a^{k-1}, \frac{8}{3} a^{k-1})$, and explicit dip
  $\mu(r/2)/\mu(r) = 1 / (2 + \sqrt{2}) < 1/2$ at $r = \sqrt{2}\,a^{k-1}$.
- `isAhlforsRegularUpTo_solenoidMeasure`, `isUnifLocAhlforsRegularOn_solenoidMeasure`,
  `dimH_solenoidAttractor`, `upperBoxDim_solenoidAttractor`, `packingDim_solenoidAttractor`,
  `assouadDim_solenoidAttractor`, `hasLocalDimensionAt_solenoidMeasure`: uniform local Ahlfors
  regularity of `solenoidMeasure a` on `solenoidAttractor a` for $0 < a < 1/4$, proving
  $\dim_H(A_S) = \overline{\dim}_B(A_S) = \dim_P(A_S) = \dim_A(A_S) = 1 - \log 2 / \log a$
  (`Eq. 13`) and exact local dimension `solenoidDim a` at every $\zeta \in A_S$.

## Source correspondence
- `MAIN.tex` Section 3.4 (`Axiom A Systems: The Solenoid`, lines 380–384), Eq. `(13)`.
- `MAIN.tex` Appendix B (`Estimating the invariant measure of the Solenoid Map`, lines 559–606),
  Eqs. `(B1)`–`(B3)`.

## Formalization Notes
- `MAIN.tex` lines 593–594 write the angle inside $\overline{\varphi_{j-1}^{\Gamma_{j,k}}}$ as
  $\varphi_k / 2^{k-j} + \sum_{i=j}^{k-1} a_i \pi / 2^{i-1}$ instead of the exact backward angle
  $\varphi_k / 2^{k-(j-1)} + \sum_{m=0}^{k-j} a_{j+m} \pi / 2^m$ from `(B1)`.
- `MAIN.tex` lines 601–603 omit the square on $\|v_k^{\Gamma^*} - v_k^{\Gamma_{1,k}}\|$ inside
  $\sqrt{r^2 - \|v_k^{\Gamma^*} - v_k^{\Gamma_{1,k}}\|^2}$ and in the cutoff
  $r^2 < \|v_k^{\Gamma^*} - v_k^{\Gamma_{1,k}}\|^2$.
-/

namespace Papers.arxiv_2411_14297

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal Topology

public section

/-! ### Backward angle recursion `(B1)` on Poincaré sections -/

section BackwardAngles

/-- Backward angle $\varphi_j^{\Gamma_{j+1,k}} = \varphi_k / 2^{k-j} +
\sum_{m=0}^{k-j-1} a_{j+1+m}\pi / 2^m$ at stage `j ≤ k` for a Poincaré section angle `φk` and
1-indexed binary path `aBits`. -/
noncomputable def solenoidBackAngle (φk : ℝ) (aBits : ℕ → Fin 2) (k j : ℕ) : ℝ :=
  φk / (2 : ℝ) ^ (k - j) +
    ∑ m ∈ Finset.range (k - j), ((aBits (j + 1 + m) : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ m

/-- Definitional unfolding of `solenoidBackAngle`. -/
lemma solenoidBackAngle_def (φk : ℝ) (aBits : ℕ → Fin 2) (k j : ℕ) :
    solenoidBackAngle φk aBits k j =
      φk / (2 : ℝ) ^ (k - j) +
        ∑ m ∈ Finset.range (k - j),
          ((aBits (j + 1 + m) : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ m := by
  rfl

/-- At the final step `j = k`, `solenoidBackAngle` reduces to `φk`. -/
@[simp]
lemma solenoidBackAngle_self (φk : ℝ) (aBits : ℕ → Fin 2) (k : ℕ) :
    solenoidBackAngle φk aBits k k = φk := by
  simp [solenoidBackAngle_def]

/-- Initial angle formula $\varphi_0^{\Gamma_{1,k}} = \varphi_k / 2^k +
\sum_{i=1}^k a_i \pi / 2^{i-1}$. -/
lemma solenoidBackAngle_zero (φk : ℝ) (aBits : ℕ → Fin 2) (k : ℕ) :
    solenoidBackAngle φk aBits k 0 =
      φk / (2 : ℝ) ^ k +
        ∑ m ∈ Finset.range k, ((aBits (m + 1) : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ m := by
  simp [solenoidBackAngle_def, add_comm]

/-- Backward one-step recursion $\varphi_j = \varphi_{j+1} / 2 + a_{j+1}\pi$ for `j < k`. -/
lemma solenoidBackAngle_succ (φk : ℝ) (aBits : ℕ → Fin 2) {k j : ℕ} (hjk : j < k) :
    solenoidBackAngle φk aBits k j =
      solenoidBackAngle φk aBits k (j + 1) / 2 +
        ((aBits (j + 1) : ℕ) : ℝ) * Real.pi := by
  rw [solenoidBackAngle_def, solenoidBackAngle_def]
  have hsub : k - j = (k - (j + 1)) + 1 := by omega
  rw [hsub, pow_succ, Finset.sum_range_succ']
  have hdiv : φk / ((2 : ℝ) ^ (k - (j + 1)) * 2) = (φk / (2 : ℝ) ^ (k - (j + 1))) / 2 := by
    ring
  have hsum :
      ∑ m ∈ Finset.range (k - (j + 1)),
        ((aBits (j + 1 + (m + 1)) : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ (m + 1) =
        (∑ m ∈ Finset.range (k - (j + 1)),
          ((aBits ((j + 1) + 1 + m) : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ m) / 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pow_succ, show j + 1 + (m + 1) = j + 1 + 1 + m by omega]
    ring
  rw [hdiv, hsum, pow_zero, div_one, add_zero]
  ring

/-- Forward angle doubling on `AddCircle (2 * Real.pi)`: `2 • φ_j ≡ φ_{j+1} (mod 2π)` for
`j < k`. -/
lemma two_nsmul_coe_solenoidBackAngle (φk : ℝ) (aBits : ℕ → Fin 2) {k j : ℕ} (hjk : j < k) :
    2 • (solenoidBackAngle φk aBits k j : AddCircle (2 * Real.pi)) =
      (solenoidBackAngle φk aBits k (j + 1) : AddCircle (2 * Real.pi)) := by
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, solenoidBackAngle_succ φk aBits hjk]
  have hmul :
      (2 : ℕ) * (solenoidBackAngle φk aBits k (j + 1) / 2 +
        ((aBits (j + 1) : ℕ) : ℝ) * Real.pi) =
        solenoidBackAngle φk aBits k (j + 1) +
          ((aBits (j + 1) : ℕ) : ℤ) • (2 * Real.pi) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [hmul, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- Exponential damping of the Poincaré section angle $\varphi_k$ across backward steps:
$|\varphi_j(\varphi_k) - \varphi_j(\psi_k)| = |\varphi_k - \psi_k| / 2^{k-j}$. -/
lemma abs_solenoidBackAngle_sub (φk ψk : ℝ) (aBits : ℕ → Fin 2) (k j : ℕ) :
    |solenoidBackAngle φk aBits k j - solenoidBackAngle ψk aBits k j| =
      |φk - ψk| / (2 : ℝ) ^ (k - j) := by
  rw [solenoidBackAngle_def, solenoidBackAngle_def]
  have hdiff :
      (φk / (2 : ℝ) ^ (k - j) +
          ∑ m ∈ Finset.range (k - j),
            ((aBits (j + 1 + m) : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ m) -
        (ψk / (2 : ℝ) ^ (k - j) +
          ∑ m ∈ Finset.range (k - j),
            ((aBits (j + 1 + m) : ℕ) : ℝ) * Real.pi / (2 : ℝ) ^ m) =
        (φk - ψk) / (2 : ℝ) ^ (k - j) := by
    ring
  rw [hdiff, abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (k - j))]

end BackwardAngles

/-! ### Forward fiber recursion `(B2)` and diameter bound -/

section ForwardFibers

/-- Forward disk-coordinate iterate $v_j^{\Gamma_{1,k}}$ along the backward angle path
`solenoidBackAngle φk aBits k` starting from `v₀`. -/
noncomputable def solenoidFiberIter (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ)
    (aBits : ℕ → Fin 2) (k : ℕ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => v₀
  | j + 1 =>
    a • solenoidFiberIter a v₀ φk aBits k j +
      (1 / 2 : ℝ) •
        solenoidUnitVec (solenoidBackAngle φk aBits k j : AddCircle (2 * Real.pi))

/-- Definitional unfolding of `solenoidFiberIter` at `0`. -/
@[simp]
lemma solenoidFiberIter_zero (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ)
    (aBits : ℕ → Fin 2) (k : ℕ) :
    solenoidFiberIter a v₀ φk aBits k 0 = v₀ := by
  rfl

/-- Definitional unfolding of `solenoidFiberIter` at `j + 1`. -/
@[simp]
lemma solenoidFiberIter_succ (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ)
    (aBits : ℕ → Fin 2) (k j : ℕ) :
    solenoidFiberIter a v₀ φk aBits k (j + 1) =
      a • solenoidFiberIter a v₀ φk aBits k j +
        (1 / 2 : ℝ) •
          solenoidUnitVec (solenoidBackAngle φk aBits k j : AddCircle (2 * Real.pi)) := by
  rfl

/-- The $k$-th forward fiber point $v_k^{\Gamma_{1,k}}$ on the Poincaré section $P_{\varphi_k}$. -/
noncomputable def solenoidFiberPoint (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ)
    (aBits : ℕ → Fin 2) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  solenoidFiberIter a v₀ φk aBits k k

/-- Definitional unfolding of `solenoidFiberPoint`. -/
lemma solenoidFiberPoint_def (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ)
    (aBits : ℕ → Fin 2) (k : ℕ) :
    solenoidFiberPoint a v₀ φk aBits k = solenoidFiberIter a v₀ φk aBits k k := by
  rfl

private lemma solenoidFiberIter_eq_sum (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ)
    (aBits : ℕ → Fin 2) (k j : ℕ) :
    solenoidFiberIter a v₀ φk aBits k j =
      a ^ j • v₀ +
        (1 / 2 : ℝ) • ∑ i ∈ Finset.range j,
          a ^ (j - 1 - i) •
            solenoidUnitVec (solenoidBackAngle φk aBits k i : AddCircle (2 * Real.pi)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [solenoidFiberIter_succ, ih, Finset.sum_range_succ,
      show j + 1 - 1 - j = 0 by omega, pow_zero, one_smul,
      smul_add, smul_add, smul_smul, smul_smul, ← pow_succ', Finset.smul_sum]
    have hpow :
        ∑ i ∈ Finset.range j,
          (a * (1 / 2 : ℝ)) • (a ^ (j - 1 - i) •
            solenoidUnitVec (solenoidBackAngle φk aBits k i : AddCircle (2 * Real.pi))) =
          (1 / 2 : ℝ) • ∑ i ∈ Finset.range j,
            a ^ (j + 1 - 1 - i) •
              solenoidUnitVec (solenoidBackAngle φk aBits k i : AddCircle (2 * Real.pi)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := Finset.mem_range.mp hi
      rw [smul_smul, smul_smul, show j + 1 - 1 - i = (j - 1 - i) + 1 by omega, pow_succ',
        mul_comm a (1 / 2 : ℝ), mul_assoc]
    rw [hpow]
    module

/-- Closed-form sum expansion $v_k^{\Gamma_{1,k}} = a^k v_0 +
\frac{1}{2}\sum_{i=0}^{k-1} a^{k-1-i}\overline{\varphi_i}$. -/
theorem solenoidFiberPoint_eq_sum (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ)
    (aBits : ℕ → Fin 2) (k : ℕ) :
    solenoidFiberPoint a v₀ φk aBits k =
      a ^ k • v₀ +
        (1 / 2 : ℝ) • ∑ i ∈ Finset.range k,
          a ^ (k - 1 - i) •
            solenoidUnitVec (solenoidBackAngle φk aBits k i : AddCircle (2 * Real.pi)) :=
  solenoidFiberIter_eq_sum a v₀ φk aBits k k

/-- Iterating `solenoidMap a` along `(φ₀, v₀)` recovers `(φ_j, v_j)` at every stage `j ≤ k`. -/
theorem iterate_solenoidMap_solenoidBackAngle_zero (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2))
    (φk : ℝ) (aBits : ℕ → Fin 2) {k j : ℕ} (hjk : j ≤ k) :
    (solenoidMap a)^[j]
        ((solenoidBackAngle φk aBits k 0 : AddCircle (2 * Real.pi)), v₀) =
      ((solenoidBackAngle φk aBits k j : AddCircle (2 * Real.pi)),
        solenoidFiberIter a v₀ φk aBits k j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hjk), solenoidMap_apply,
      two_nsmul_coe_solenoidBackAngle φk aBits hjk, solenoidFiberIter_succ]

/-- Whenever `v₀ ∈ solenoidDisk`, the point `(φk, v_k)` lies in the `k`-th iterate
$f_S^k(\mathbb{T}_S)$. -/
theorem solenoidFiberPoint_mem_solenoidIter {a : ℝ} {v₀ : EuclideanSpace ℝ (Fin 2)}
    (hv₀ : v₀ ∈ solenoidDisk) (φk : ℝ) (aBits : ℕ → Fin 2) (k : ℕ) :
    ((φk : AddCircle (2 * Real.pi)), solenoidFiberPoint a v₀ φk aBits k) ∈
      solenoidIter a k := by
  rw [solenoidIter_def, solenoidFiberPoint_def, solenoidTorus_def]
  refine ⟨((solenoidBackAngle φk aBits k 0 : AddCircle (2 * Real.pi)), v₀), ⟨trivial, hv₀⟩, ?_⟩
  simpa using iterate_solenoidMap_solenoidBackAngle_zero a v₀ φk aBits (le_refl k)

/-- Diameter bound along a shared symbolic branch `aBits` on $P_{\varphi_k}$:
$\|v_k(v_0) - v_k(w_0)\| \le 2 a^k$ for $v_0, w_0 \in V$. -/
theorem dist_solenoidFiberPoint_le {a : ℝ} (ha0 : 0 ≤ a) {v₀ w₀ : EuclideanSpace ℝ (Fin 2)}
    (hv₀ : v₀ ∈ solenoidDisk) (hw₀ : w₀ ∈ solenoidDisk) (φk : ℝ) (aBits : ℕ → Fin 2)
    (k : ℕ) :
    dist (solenoidFiberPoint a v₀ φk aBits k) (solenoidFiberPoint a w₀ φk aBits k) ≤
      2 * a ^ k := by
  rw [solenoidDisk_def, mem_closedBall, dist_zero_right] at hv₀ hw₀
  rw [dist_eq_norm, solenoidFiberPoint_eq_sum, solenoidFiberPoint_eq_sum]
  have hsub :
      (a ^ k • v₀ +
          (1 / 2 : ℝ) • ∑ i ∈ Finset.range k,
            a ^ (k - 1 - i) •
              solenoidUnitVec (solenoidBackAngle φk aBits k i : AddCircle (2 * Real.pi))) -
        (a ^ k • w₀ +
          (1 / 2 : ℝ) • ∑ i ∈ Finset.range k,
            a ^ (k - 1 - i) •
              solenoidUnitVec (solenoidBackAngle φk aBits k i : AddCircle (2 * Real.pi))) =
        a ^ k • (v₀ - w₀) := by
    module
  rw [hsub, norm_smul, Real.norm_of_nonneg (pow_nonneg ha0 k)]
  calc a ^ k * ‖v₀ - w₀‖
      ≤ a ^ k * (‖v₀‖ + ‖w₀‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg ha0 k)
    _ ≤ a ^ k * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hv₀ hw₀) (pow_nonneg ha0 k)
    _ = 2 * a ^ k := by ring

/-- When $0 \le a < 1/4$, the component diameter on $P_{\varphi_k}$ satisfies
$2 a^k \le 2 / 4^k$. -/
theorem dist_solenoidFiberPoint_le_four_pow {a : ℝ} (ha0 : 0 ≤ a) (ha4 : a < 1 / 4)
    {v₀ w₀ : EuclideanSpace ℝ (Fin 2)} (hv₀ : v₀ ∈ solenoidDisk) (hw₀ : w₀ ∈ solenoidDisk)
    (φk : ℝ) (aBits : ℕ → Fin 2) (k : ℕ) :
    dist (solenoidFiberPoint a v₀ φk aBits k) (solenoidFiberPoint a w₀ φk aBits k) ≤
      2 / (4 : ℝ) ^ k := by
  calc dist (solenoidFiberPoint a v₀ φk aBits k) (solenoidFiberPoint a w₀ φk aBits k)
      ≤ 2 * a ^ k := dist_solenoidFiberPoint_le ha0 hv₀ hw₀ φk aBits k
    _ ≤ 2 * (1 / 4 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha4.le k) (by norm_num)
    _ = 2 / (4 : ℝ) ^ k := by rw [one_div, inv_pow, div_eq_mul_inv]

end ForwardFibers

/-! ### Corrected Cantor-comb measure `(B3)`, sibling separation, and scale dip -/

section CantorCombApproximation

/-- 1-indexed symbolic sequence extending `γ : Fin k → Fin 2` by `0` outside `1 ≤ i ≤ k`. -/
def solenoidBranchBits (k : ℕ) (γ : Fin k → Fin 2) (i : ℕ) : Fin 2 :=
  if h : 1 ≤ i ∧ i ≤ k then γ ⟨i - 1, by omega⟩ else 0

/-- Definitional unfolding of `solenoidBranchBits`. -/
lemma solenoidBranchBits_def (k : ℕ) (γ : Fin k → Fin 2) (i : ℕ) :
    solenoidBranchBits k γ i = if h : 1 ≤ i ∧ i ≤ k then γ ⟨i - 1, by omega⟩ else 0 := by
  rfl

/-- Evaluation of `solenoidBranchBits` on `m + 1` for `m < k`. -/
@[simp]
lemma solenoidBranchBits_apply {k m : ℕ} (γ : Fin k → Fin 2) (hm : m < k) :
    solenoidBranchBits k γ (m + 1) = γ ⟨m, hm⟩ := by
  rw [solenoidBranchBits_def]
  split_ifs
  · rfl
  · omega

/-- Fiber point $v_k^{\Gamma_{1,k}}$ indexed by `γ : Fin k → Fin 2`. -/
noncomputable def solenoidBranchPoint (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ)
    {k : ℕ} (γ : Fin k → Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  solenoidFiberPoint a v₀ φk (solenoidBranchBits k γ) k

/-- Definitional unfolding of `solenoidBranchPoint`. -/
lemma solenoidBranchPoint_def (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ)
    {k : ℕ} (γ : Fin k → Fin 2) :
    solenoidBranchPoint a v₀ φk γ = solenoidFiberPoint a v₀ φk (solenoidBranchBits k γ) k := by
  rfl

/-- Closest sibling branch obtained by flipping the earliest symbolic bit `⟨0, hk⟩` ($a_1$). -/
def solenoidSibling {k : ℕ} (hk : 0 < k) (γ : Fin k → Fin 2) : Fin k → Fin 2 :=
  Function.update γ ⟨0, hk⟩ (γ ⟨0, hk⟩ + 1)

/-- Definitional unfolding of `solenoidSibling`. -/
lemma solenoidSibling_def {k : ℕ} (hk : 0 < k) (γ : Fin k → Fin 2) :
    solenoidSibling hk γ = Function.update γ ⟨0, hk⟩ (γ ⟨0, hk⟩ + 1) := by
  rfl

/-- `solenoidSibling hk γ` differs from `γ`. -/
lemma solenoidSibling_ne {k : ℕ} (hk : 0 < k) (γ : Fin k → Fin 2) :
    solenoidSibling hk γ ≠ γ := by
  intro heq
  have h0 := congrFun heq ⟨0, hk⟩
  rw [solenoidSibling_def, Function.update_self] at h0
  have hb : ∀ x : Fin 2, x + 1 ≠ x := by decide
  exact hb _ h0

/-- Chord-length contribution $\sqrt{r^2 - \|v^* - v\|^2}$ when $\|v^* - v\| \le r$ and `0`
otherwise. -/
noncomputable def solenoidCombTerm (r : ℝ) (vStar v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if dist vStar v ≤ r then Real.sqrt (r ^ 2 - dist vStar v ^ 2) else 0

/-- Definitional unfolding of `solenoidCombTerm`. -/
lemma solenoidCombTerm_def (r : ℝ) (vStar v : EuclideanSpace ℝ (Fin 2)) :
    solenoidCombTerm r vStar v =
      if dist vStar v ≤ r then Real.sqrt (r ^ 2 - dist vStar v ^ 2) else 0 := by
  rfl

/-- Cantor-comb approximation $\frac{1}{2^k \pi} \sum_{\Gamma_{1,k}}
\sqrt{r^2 - \|v_k^{\Gamma^*} - v_k^{\Gamma_{1,k}}\|^2}$ to $\mu_S(B_r(\varphi_k,
v_k^{\Gamma^*}))$. -/
noncomputable def solenoidCombMeasure (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ) (k : ℕ)
    (γStar : Fin k → Fin 2) (r : ℝ) : ℝ :=
  (1 / ((2 : ℝ) ^ k * Real.pi)) *
    ∑ γ : Fin k → Fin 2,
      solenoidCombTerm r (solenoidBranchPoint a v₀ φk γStar) (solenoidBranchPoint a v₀ φk γ)

/-- Definitional unfolding of `solenoidCombMeasure`. -/
lemma solenoidCombMeasure_def (a : ℝ) (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ) (k : ℕ)
    (γStar : Fin k → Fin 2) (r : ℝ) :
    solenoidCombMeasure a v₀ φk k γStar r =
      (1 / ((2 : ℝ) ^ k * Real.pi)) *
        ∑ γ : Fin k → Fin 2,
          solenoidCombTerm r (solenoidBranchPoint a v₀ φk γStar)
            (solenoidBranchPoint a v₀ φk γ) := by
  rfl

private lemma coe_add_pi_eq_neg (t : ℝ) :
    ((t - Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      (t : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi)) := by
  have h2pi : (Real.pi : AddCircle (2 * Real.pi)) + (Real.pi : AddCircle (2 * Real.pi)) = 0 := by
    rw [← AddCircle.coe_add, show Real.pi + Real.pi = 2 * Real.pi by ring, AddCircle.coe_period]
  have hneg : -(Real.pi : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) :=
    neg_eq_iff_add_eq_zero.mpr h2pi
  rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, hneg]

private lemma coe_solenoidBackAngle_flip_eq {k n : ℕ} (hnk : n < k) (φk : ℝ)
    (γ γ' : Fin k → Fin 2) (hflip : γ ⟨n, hnk⟩ ≠ γ' ⟨n, hnk⟩)
    (htail : ∀ j : Fin k, n < (j : ℕ) → γ j = γ' j) :
    (solenoidBackAngle φk (solenoidBranchBits k γ') k n : AddCircle (2 * Real.pi)) =
      (solenoidBackAngle φk (solenoidBranchBits k γ) k n : AddCircle (2 * Real.pi)) +
        (Real.pi : AddCircle (2 * Real.pi)) := by
  have htail_sum :
      solenoidBackAngle φk (solenoidBranchBits k γ') k n -
          solenoidBackAngle φk (solenoidBranchBits k γ) k n =
        (((γ' ⟨n, hnk⟩ : ℕ) : ℝ) - ((γ ⟨n, hnk⟩ : ℕ) : ℝ)) * Real.pi := by
    rw [solenoidBackAngle_def, solenoidBackAngle_def]
    have hsub : k - n = (k - (n + 1)) + 1 := by omega
    rw [hsub, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 :
        solenoidBranchBits k γ' (n + 1 + 0) = γ' ⟨n, hnk⟩ ∧
          solenoidBranchBits k γ (n + 1 + 0) = γ ⟨n, hnk⟩ := by
      simp [hnk]
    have hrest :
        ∑ m ∈ Finset.range (k - (n + 1)),
          ((solenoidBranchBits k γ' (n + 1 + (m + 1)) : ℕ) : ℝ) * Real.pi /
            (2 : ℝ) ^ (m + 1) =
          ∑ m ∈ Finset.range (k - (n + 1)),
            ((solenoidBranchBits k γ (n + 1 + (m + 1)) : ℕ) : ℝ) * Real.pi /
              (2 : ℝ) ^ (m + 1) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : n + 1 + m < k := by
        have := Finset.mem_range.mp hm
        omega
      rw [show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega, solenoidBranchBits_apply _ hmk,
        solenoidBranchBits_apply _ hmk, htail ⟨n + 1 + m, hmk⟩ (by dsimp; omega)]
    rw [h0.1, h0.2, hrest, pow_zero, div_one, div_one]
    ring
  have hdiff_coe :
      solenoidBackAngle φk (solenoidBranchBits k γ') k n =
        solenoidBackAngle φk (solenoidBranchBits k γ) k n +
          (((γ' ⟨n, hnk⟩ : ℕ) : ℝ) - ((γ ⟨n, hnk⟩ : ℕ) : ℝ)) * Real.pi := by
    linarith
  rw [hdiff_coe]
  have hcases : (γ ⟨n, hnk⟩ = 0 ∧ γ' ⟨n, hnk⟩ = 1) ∨ (γ ⟨n, hnk⟩ = 1 ∧ γ' ⟨n, hnk⟩ = 0) := by
    revert hflip
    generalize γ ⟨n, hnk⟩ = u
    generalize γ' ⟨n, hnk⟩ = v
    fin_cases u <;> fin_cases v <;> decide
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simpa [h1, h2, sub_eq_add_neg] using
      coe_add_pi_eq_neg (solenoidBackAngle φk (solenoidBranchBits k γ) k n)

private lemma solenoidBackAngle_eq_of_tail_eq {k i : ℕ} (φk : ℝ) (γ γ' : Fin k → Fin 2)
    (htail : ∀ j : Fin k, i ≤ (j : ℕ) → γ j = γ' j) :
    solenoidBackAngle φk (solenoidBranchBits k γ') k i =
      solenoidBackAngle φk (solenoidBranchBits k γ) k i := by
  rw [solenoidBackAngle_def, solenoidBackAngle_def]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : i + m < k := by
    have := Finset.mem_range.mp hm
    omega
  rw [show i + 1 + m = (i + m) + 1 by omega, solenoidBranchBits_apply _ hmk,
    solenoidBranchBits_apply _ hmk, htail ⟨i + m, hmk⟩ (by dsimp; omega)]

private lemma sum_range_split_at {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) {k n : ℕ} (hnk : n < k) :
    ∑ i ∈ Finset.range k, f i =
      (∑ i ∈ Finset.range n, f i) + f n + ∑ m ∈ Finset.range (k - (n + 1)), f (n + 1 + m) := by
  have hk_eq : k = n + ((k - (n + 1)) + 1) := by omega
  conv_lhs => rw [hk_eq, Finset.sum_range_add, Finset.sum_range_succ', add_zero]
  have hcongr :
      ∑ m ∈ Finset.range (k - (n + 1)), f (n + (m + 1)) =
        ∑ m ∈ Finset.range (k - (n + 1)), f (n + 1 + m) :=
    Finset.sum_congr rfl fun m _ ↦ by rw [show n + (m + 1) = n + 1 + m by omega]
  rw [hcongr, add_comm (∑ m ∈ Finset.range (k - (n + 1)), f (n + 1 + m)) (f n), add_assoc]

/-- Exact distance $a^{k-1}$ between a branch point `γStar` and its closest sibling
`solenoidSibling hk γStar`. -/
theorem dist_solenoidBranchPoint_sibling {a : ℝ} (ha0 : 0 ≤ a)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ) {k : ℕ} (hk : 0 < k) (γStar : Fin k → Fin 2) :
    dist (solenoidBranchPoint a v₀ φk γStar)
        (solenoidBranchPoint a v₀ φk (solenoidSibling hk γStar)) =
      a ^ (k - 1) := by
  rw [dist_eq_norm, solenoidBranchPoint_def, solenoidBranchPoint_def,
    solenoidFiberPoint_eq_sum, solenoidFiberPoint_eq_sum]
  have htail : ∀ j : Fin k, 0 < (j : ℕ) → γStar j = solenoidSibling hk γStar j := fun j hj ↦ by
    rw [solenoidSibling_def, Function.update_of_ne]
    exact fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_gt hj)
  have hsum_split : ∀ γ : Fin k → Fin 2,
      ∑ i ∈ Finset.range k,
          a ^ (k - 1 - i) •
            solenoidUnitVec
              (solenoidBackAngle φk (solenoidBranchBits k γ) k i : AddCircle (2 * Real.pi)) =
        a ^ (k - 1) •
            solenoidUnitVec
              (solenoidBackAngle φk (solenoidBranchBits k γ) k 0 : AddCircle (2 * Real.pi)) +
          ∑ m ∈ Finset.range (k - 1),
            a ^ (k - 1 - (m + 1)) •
              solenoidUnitVec
                (solenoidBackAngle φk (solenoidBranchBits k γ) k (m + 1) :
                  AddCircle (2 * Real.pi)) := by
    intro γ
    have h := sum_range_split_at
      (fun i ↦ a ^ (k - 1 - i) •
        solenoidUnitVec
          (solenoidBackAngle φk (solenoidBranchBits k γ) k i : AddCircle (2 * Real.pi))) hk
    simpa [Nat.sub_zero, zero_add, add_comm] using h
  have hrest_eq :
      ∑ m ∈ Finset.range (k - 1),
          a ^ (k - 1 - (m + 1)) •
            solenoidUnitVec
              (solenoidBackAngle φk (solenoidBranchBits k γStar) k (m + 1) :
                AddCircle (2 * Real.pi)) =
        ∑ m ∈ Finset.range (k - 1),
          a ^ (k - 1 - (m + 1)) •
            solenoidUnitVec
              (solenoidBackAngle φk (solenoidBranchBits k (solenoidSibling hk γStar)) k (m + 1) :
                AddCircle (2 * Real.pi)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [solenoidBackAngle_eq_of_tail_eq φk γStar (solenoidSibling hk γStar) fun j hj ↦
      htail j (by omega)]
  have h0_angle :
      (solenoidBackAngle φk (solenoidBranchBits k (solenoidSibling hk γStar)) k 0 :
          AddCircle (2 * Real.pi)) =
        (solenoidBackAngle φk (solenoidBranchBits k γStar) k 0 : AddCircle (2 * Real.pi)) +
          (Real.pi : AddCircle (2 * Real.pi)) :=
    coe_solenoidBackAngle_flip_eq hk φk γStar (solenoidSibling hk γStar)
      (fun h ↦ by
        rw [solenoidSibling_def, Function.update_self] at h
        have hb : ∀ x : Fin 2, x + 1 ≠ x := by decide
        exact hb _ h.symm)
      htail
  rw [hsum_split γStar, hsum_split (solenoidSibling hk γStar), hrest_eq, h0_angle,
    solenoidUnitVec_add_pi]
  have hdiff :
      (a ^ k • v₀ +
          (1 / 2 : ℝ) •
            (a ^ (k - 1) •
                solenoidUnitVec
                  (solenoidBackAngle φk (solenoidBranchBits k γStar) k 0 :
                    AddCircle (2 * Real.pi)) +
              ∑ m ∈ Finset.range (k - 1),
                a ^ (k - 1 - (m + 1)) •
                  solenoidUnitVec
                    (solenoidBackAngle φk (solenoidBranchBits k (solenoidSibling hk γStar)) k
                      (m + 1) : AddCircle (2 * Real.pi)))) -
        (a ^ k • v₀ +
          (1 / 2 : ℝ) •
            (a ^ (k - 1) •
                (-solenoidUnitVec
                  (solenoidBackAngle φk (solenoidBranchBits k γStar) k 0 :
                    AddCircle (2 * Real.pi))) +
              ∑ m ∈ Finset.range (k - 1),
                a ^ (k - 1 - (m + 1)) •
                  solenoidUnitVec
                    (solenoidBackAngle φk (solenoidBranchBits k (solenoidSibling hk γStar)) k
                      (m + 1) : AddCircle (2 * Real.pi)))) =
        a ^ (k - 1) •
          solenoidUnitVec
            (solenoidBackAngle φk (solenoidBranchBits k γStar) k 0 : AddCircle (2 * Real.pi)) := by
    module
  rw [hdiff, norm_smul, norm_solenoidUnitVec, mul_one, Real.norm_of_nonneg (pow_nonneg ha0 (k - 1))]

/-- Every branch `γ` distinct from both `γStar` and `solenoidSibling hk γStar` lies at distance
strictly greater than $\frac{8}{3} a^{k-1}$ when $0 < a < 1/4$. -/
theorem dist_solenoidBranchPoint_other_gt {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ) {k : ℕ} (hk : 0 < k)
    {γStar γ : Fin k → Fin 2} (hne1 : γ ≠ γStar) (hne2 : γ ≠ solenoidSibling hk γStar) :
    (8 / 3 : ℝ) * a ^ (k - 1) <
      dist (solenoidBranchPoint a v₀ φk γStar) (solenoidBranchPoint a v₀ φk γ) := by
  have hpos_diff : ∃ j : Fin k, 0 < (j : ℕ) ∧ γ j ≠ γStar j := by
    by_contra hnone
    push Not at hnone
    by_cases h0 : γ ⟨0, hk⟩ = γStar ⟨0, hk⟩
    · apply hne1
      funext j
      by_cases hj : (j : ℕ) = 0
      · have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
        rw [hj0, h0]
      · exact hnone j (Nat.pos_of_ne_zero hj)
    · apply hne2
      funext j
      by_cases hj : (j : ℕ) = 0
      · have hj0 : j = ⟨0, hk⟩ := Fin.ext hj
        have h2 : γ ⟨0, hk⟩ = γStar ⟨0, hk⟩ + 1 := by
          revert h0
          generalize γ ⟨0, hk⟩ = u
          generalize γStar ⟨0, hk⟩ = v
          fin_cases u <;> fin_cases v <;> decide
        rw [hj0, solenoidSibling_def, Function.update_self, h2]
      · rw [solenoidSibling_def, Function.update_of_ne (fun h ↦ hj (congrArg Fin.val h))]
        exact hnone j (Nat.pos_of_ne_zero hj)
  let diffSet : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ γ j ≠ γStar j
  have hdiff_ne : diffSet.Nonempty := by
    obtain ⟨j, _, hj⟩ := hpos_diff
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let i₀ : Fin k := diffSet.max' hdiff_ne
  have hi₀_mem : i₀ ∈ diffSet := Finset.max'_mem diffSet hdiff_ne
  have hi₀_ne : γ i₀ ≠ γStar i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_pos : 0 < (i₀ : ℕ) := by
    obtain ⟨j, hj_pos, hj_ne⟩ := hpos_diff
    have hj_mem : j ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
    exact lt_of_lt_of_le hj_pos (Finset.le_max' diffSet j hj_mem)
  have htail : ∀ j : Fin k, (i₀ : ℕ) < (j : ℕ) → γStar j = γ j := fun j hj ↦ by
    by_contra hne
    have hj_mem : j ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h ↦ hne h.symm⟩
    have hj_le : j ≤ i₀ := Finset.le_max' diffSet j hj_mem
    exact absurd hj (not_lt.mpr hj_le)
  let n₀ : ℕ := i₀
  have hn₀_lt : n₀ < k := i₀.isLt
  have hn₀_pos : 0 < n₀ := hi₀_pos
  let term : (Fin k → Fin 2) → ℕ → EuclideanSpace ℝ (Fin 2) := fun η i ↦
    a ^ (k - 1 - i) •
      solenoidUnitVec (solenoidBackAngle φk (solenoidBranchBits k η) k i : AddCircle (2 * Real.pi))
  have hsplit_sum : ∀ η : Fin k → Fin 2,
      ∑ i ∈ Finset.range k, term η i =
        (∑ i ∈ Finset.range n₀, term η i) + term η n₀ +
          ∑ m ∈ Finset.range (k - (n₀ + 1)), term η (n₀ + 1 + m) :=
    fun η ↦ sum_range_split_at (term η) hn₀_lt
  have htail_sum_eq :
      ∑ m ∈ Finset.range (k - (n₀ + 1)), term γStar (n₀ + 1 + m) =
        ∑ m ∈ Finset.range (k - (n₀ + 1)), term γ (n₀ + 1 + m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [term]
    rw [solenoidBackAngle_eq_of_tail_eq φk γStar γ fun j hj ↦
      htail j (by change n₀ < (j : ℕ); omega)]
  have hn₀_flip :
      (solenoidBackAngle φk (solenoidBranchBits k γ) k n₀ : AddCircle (2 * Real.pi)) =
        (solenoidBackAngle φk (solenoidBranchBits k γStar) k n₀ : AddCircle (2 * Real.pi)) +
          (Real.pi : AddCircle (2 * Real.pi)) :=
    coe_solenoidBackAngle_flip_eq hn₀_lt φk γStar γ hi₀_ne.symm htail
  have hmid :
      (1 / 2 : ℝ) • (term γStar n₀ - term γ n₀) = term γStar n₀ := by
    dsimp only [term]
    rw [hn₀_flip, solenoidUnitVec_add_pi]
    module
  have hhead_le :
      ‖(1 / 2 : ℝ) • ∑ i ∈ Finset.range n₀, (term γStar i - term γ i)‖ ≤
        a ^ (k - n₀) / (1 - a) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hterm_le : ∀ i ∈ Finset.range n₀, ‖term γStar i - term γ i‖ ≤ 2 * a ^ (k - 1 - i) := by
      intro i _
      dsimp only [term]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (pow_nonneg ha0.le (k - 1 - i))]
      have h2 : ‖solenoidUnitVec
            (solenoidBackAngle φk (solenoidBranchBits k γStar) k i : AddCircle (2 * Real.pi)) -
          solenoidUnitVec
            (solenoidBackAngle φk (solenoidBranchBits k γ) k i : AddCircle (2 * Real.pi))‖ ≤
          2 := by
        calc _ ≤ ‖solenoidUnitVec _‖ + ‖solenoidUnitVec _‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_solenoidUnitVec, norm_solenoidUnitVec]; norm_num
      exact (mul_le_mul_of_nonneg_left h2 (pow_nonneg ha0.le _)).trans_eq (mul_comm _ 2)
    have hgeom : ∑ i ∈ Finset.range n₀, a ^ (k - 1 - i) ≤ a ^ (k - n₀) / (1 - a) := by
      have hpow : ∀ i ∈ Finset.range n₀,
          a ^ (k - 1 - i) = a ^ (k - n₀) * a ^ (n₀ - 1 - i) := fun i hi ↦ by
        have hin := Finset.mem_range.mp hi
        rw [← pow_add]
        congr 1
        omega
      rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum, Finset.sum_range_reflect (fun m ↦ a ^ m) n₀]
      have hsum_le : ∑ m ∈ Finset.range n₀, a ^ m ≤ (1 - a)⁻¹ := by
        calc ∑ m ∈ Finset.range n₀, a ^ m
            ≤ ∑' m : ℕ, a ^ m :=
              (summable_geometric_of_lt_one ha0.le (by linarith)).sum_le_tsum (Finset.range n₀)
                fun m _ ↦ pow_nonneg ha0.le m
          _ = (1 - a)⁻¹ := tsum_geometric_of_lt_one ha0.le (by linarith)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hsum_le (pow_nonneg ha0.le _)
    calc (1 / 2 : ℝ) * ‖∑ i ∈ Finset.range n₀, (term γStar i - term γ i)‖
        ≤ (1 / 2 : ℝ) * ∑ i ∈ Finset.range n₀, ‖term γStar i - term γ i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ i ∈ Finset.range n₀, 2 * a ^ (k - 1 - i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by norm_num)
      _ = ∑ i ∈ Finset.range n₀, a ^ (k - 1 - i) := by
          rw [← Finset.mul_sum]
          ring
      _ ≤ a ^ (k - n₀) / (1 - a) := hgeom
  have hdiff_eq :
      solenoidBranchPoint a v₀ φk γStar - solenoidBranchPoint a v₀ φk γ =
        term γStar n₀ + (1 / 2 : ℝ) • ∑ i ∈ Finset.range n₀, (term γStar i - term γ i) := by
    rw [solenoidBranchPoint_def, solenoidBranchPoint_def, solenoidFiberPoint_eq_sum,
      solenoidFiberPoint_eq_sum]
    change (a ^ k • v₀ + (1 / 2 : ℝ) • ∑ i ∈ Finset.range k, term γStar i) -
        (a ^ k • v₀ + (1 / 2 : ℝ) • ∑ i ∈ Finset.range k, term γ i) = _
    rw [hsplit_sum γStar, hsplit_sum γ, htail_sum_eq]
    have h1 :
        (a ^ k • v₀ +
            (1 / 2 : ℝ) •
              ((∑ i ∈ Finset.range n₀, term γStar i) + term γStar n₀ +
                ∑ m ∈ Finset.range (k - (n₀ + 1)), term γ (n₀ + 1 + m))) -
          (a ^ k • v₀ +
            (1 / 2 : ℝ) •
              ((∑ i ∈ Finset.range n₀, term γ i) + term γ n₀ +
                ∑ m ∈ Finset.range (k - (n₀ + 1)), term γ (n₀ + 1 + m))) =
          (1 / 2 : ℝ) • (term γStar n₀ - term γ n₀) +
            (1 / 2 : ℝ) • ∑ i ∈ Finset.range n₀, (term γStar i - term γ i) := by
      rw [Finset.sum_sub_distrib]
      module
    rw [h1, hmid]
  have hmid_norm : ‖term γStar n₀‖ = a ^ (k - 1 - n₀) := by
    dsimp only [term]
    rw [norm_smul, norm_solenoidUnitVec, mul_one, Real.norm_of_nonneg (pow_nonneg ha0.le _)]
  have hrev : ‖term γStar n₀‖ -
        ‖(1 / 2 : ℝ) • ∑ i ∈ Finset.range n₀, (term γStar i - term γ i)‖ ≤
      dist (solenoidBranchPoint a v₀ φk γStar) (solenoidBranchPoint a v₀ φk γ) := by
    rw [dist_eq_norm, hdiff_eq]
    set A := term γStar n₀
    set B := (1 / 2 : ℝ) • ∑ i ∈ Finset.range n₀, (term γStar i - term γ i)
    have htri : ‖A‖ ≤ ‖A + B‖ + ‖B‖ := by
      calc ‖A‖ = ‖(A + B) - B‖ := by congr 1; abel
        _ ≤ ‖A + B‖ + ‖B‖ := norm_sub_le _ _
    linarith
  have ha1a : a / (1 - a) < 1 / 3 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hpow_kn : a ^ (k - n₀) = a * a ^ (k - 1 - n₀) := by
    rw [show k - n₀ = (k - 1 - n₀) + 1 by omega, pow_succ']
  have hpow_k1 : a ^ (k - 1) ≤ a * a ^ (k - 1 - n₀) := by
    have hexp : k - 1 = n₀ + (k - 1 - n₀) := by omega
    conv_lhs => rw [hexp, pow_add]
    have hle_a : a ^ n₀ ≤ a ^ 1 := pow_le_pow_of_le_one ha0.le (by linarith) hn₀_pos
    rw [pow_one] at hle_a
    exact mul_le_mul_of_nonneg_right hle_a (pow_nonneg ha0.le _)
  have hpow_pos : 0 < a ^ (k - 1 - n₀) := pow_pos ha0 _
  have hgap : (2 / 3 : ℝ) * a ^ (k - 1 - n₀) <
      a ^ (k - 1 - n₀) - a ^ (k - n₀) / (1 - a) := by
    rw [hpow_kn, show a * a ^ (k - 1 - n₀) / (1 - a) = (a / (1 - a)) * a ^ (k - 1 - n₀) by ring]
    have hmul : (a / (1 - a)) * a ^ (k - 1 - n₀) < (1 / 3 : ℝ) * a ^ (k - 1 - n₀) :=
      mul_lt_mul_of_pos_right ha1a hpow_pos
    linarith
  have h83 : (8 / 3 : ℝ) * a ^ (k - 1) < (2 / 3 : ℝ) * a ^ (k - 1 - n₀) := by
    have h4 : 4 * a ^ (k - 1) < a ^ (k - 1 - n₀) := by
      calc 4 * a ^ (k - 1) ≤ 4 * (a * a ^ (k - 1 - n₀)) :=
            mul_le_mul_of_nonneg_left hpow_k1 (by norm_num)
        _ = (4 * a) * a ^ (k - 1 - n₀) := by ring
        _ < 1 * a ^ (k - 1 - n₀) := mul_lt_mul_of_pos_right (by linarith) hpow_pos
        _ = a ^ (k - 1 - n₀) := one_mul _
    linarith
  linarith [hrev, hhead_le, hmid_norm, hgap, h83]

/-- Below the closest-sibling threshold $a^{k-1}$, only the center branch $\gamma^*$ intersects
the ball $B_r$, so the Cantor-comb approximation `(B3)` scales linearly as $r / (2^k \pi)$. -/
theorem solenoidCombMeasure_eq_linear_of_lt_sibling {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ) {k : ℕ} (hk : 0 < k)
    (γStar : Fin k → Fin 2) {r : ℝ} (hr0 : 0 ≤ r) (hr_lt : r < a ^ (k - 1)) :
    solenoidCombMeasure a v₀ φk k γStar r = r / ((2 : ℝ) ^ k * Real.pi) := by
  rw [solenoidCombMeasure_def]
  have hsum :
      ∑ γ : Fin k → Fin 2,
          solenoidCombTerm r (solenoidBranchPoint a v₀ φk γStar) (solenoidBranchPoint a v₀ φk γ) =
        solenoidCombTerm r (solenoidBranchPoint a v₀ φk γStar)
          (solenoidBranchPoint a v₀ φk γStar) := by
    refine Finset.sum_eq_single γStar (fun γ _ hne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)
    rw [solenoidCombTerm_def]
    split_ifs with hle
    · exfalso
      by_cases hsib : γ = solenoidSibling hk γStar
      · rw [hsib, dist_solenoidBranchPoint_sibling ha0.le v₀ φk hk γStar] at hle
        linarith
      · have hgt := dist_solenoidBranchPoint_other_gt ha0 ha4 v₀ φk hk hne hsib
        have hak_pos : 0 < a ^ (k - 1) := pow_pos ha0 (k - 1)
        linarith
    · rfl
  rw [hsum, solenoidCombTerm_def, dist_self, ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h),
    zero_pow (by norm_num), sub_zero, Real.sqrt_sq hr0]
  ring

/-- In the single-sibling regime $a^{k-1} \le r < \frac{8}{3} a^{k-1}$, exactly $\gamma^*$ and
`solenoidSibling hk γStar` contribute to the Cantor-comb approximation `(B3)`. -/
theorem solenoidCombMeasure_eq_two_branch {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ) {k : ℕ} (hk : 0 < k)
    (γStar : Fin k → Fin 2) {r : ℝ} (hr_lo : a ^ (k - 1) ≤ r)
    (hr_hi : r < (8 / 3 : ℝ) * a ^ (k - 1)) :
    solenoidCombMeasure a v₀ φk k γStar r =
      (r + Real.sqrt (r ^ 2 - (a ^ (k - 1)) ^ 2)) / ((2 : ℝ) ^ k * Real.pi) := by
  rw [solenoidCombMeasure_def]
  let f : (Fin k → Fin 2) → ℝ := fun γ ↦
    solenoidCombTerm r (solenoidBranchPoint a v₀ φk γStar) (solenoidBranchPoint a v₀ φk γ)
  have hsplit1 : ∑ γ : Fin k → Fin 2, f γ =
      f γStar + ∑ γ ∈ Finset.univ.erase γStar, f γ :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ γStar)).symm
  have hsib_mem : solenoidSibling hk γStar ∈ Finset.univ.erase γStar :=
    Finset.mem_erase.mpr ⟨solenoidSibling_ne hk γStar, Finset.mem_univ _⟩
  have hsplit2 : ∑ γ ∈ Finset.univ.erase γStar, f γ =
      f (solenoidSibling hk γStar) +
        ∑ γ ∈ (Finset.univ.erase γStar).erase (solenoidSibling hk γStar), f γ :=
    (Finset.add_sum_erase (Finset.univ.erase γStar) f hsib_mem).symm
  have hrest_zero :
      ∑ γ ∈ (Finset.univ.erase γStar).erase (solenoidSibling hk γStar), f γ = 0 := by
    refine Finset.sum_eq_zero fun γ hγ ↦ ?_
    have h1 := Finset.mem_erase.mp hγ
    have h2 := Finset.mem_erase.mp h1.2
    dsimp only [f]
    rw [solenoidCombTerm_def]
    split_ifs with hle
    · exfalso
      have hgt := dist_solenoidBranchPoint_other_gt ha0 ha4 v₀ φk hk h2.1 h1.1
      linarith
    · rfl
  have hr0 : 0 ≤ r := le_trans (pow_nonneg ha0.le (k - 1)) hr_lo
  have hf_star : f γStar = r := by
    dsimp only [f]
    rw [solenoidCombTerm_def, dist_self, ite_eq_left_iff.mpr (fun h ↦ absurd hr0 h),
      zero_pow (by norm_num), sub_zero, Real.sqrt_sq hr0]
  have hf_sib : f (solenoidSibling hk γStar) = Real.sqrt (r ^ 2 - (a ^ (k - 1)) ^ 2) := by
    dsimp only [f]
    rw [solenoidCombTerm_def, dist_solenoidBranchPoint_sibling ha0.le v₀ φk hk γStar,
      ite_eq_left_iff.mpr (fun h ↦ absurd hr_lo h)]
  change (1 / ((2 : ℝ) ^ k * Real.pi)) * ∑ γ : Fin k → Fin 2, f γ = _
  rw [hsplit1, hsplit2, hrest_zero, add_zero, hf_star, hf_sib]
  ring

/-- At radius $r = \sqrt{2}\,a^{k-1}$ and factor $b = 1/2$, the Cantor-comb measure ratio
equals $1 / (2 + \sqrt{2}) < 1/2$, reproducing the pre-asymptotic dip below the linear slope
$1$. -/
theorem solenoidCombMeasure_half_ratio_lt_half {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    (v₀ : EuclideanSpace ℝ (Fin 2)) (φk : ℝ) {k : ℕ} (hk : 0 < k) (γStar : Fin k → Fin 2) :
    let r : ℝ := Real.sqrt 2 * a ^ (k - 1)
    solenoidCombMeasure a v₀ φk k γStar (r / 2) / solenoidCombMeasure a v₀ φk k γStar r =
        1 / (2 + Real.sqrt 2) ∧
      solenoidCombMeasure a v₀ φk k γStar (r / 2) / solenoidCombMeasure a v₀ φk k γStar r <
        1 / 2 := by
  intro r
  have hak_pos : 0 < a ^ (k - 1) := pow_pos ha0 (k - 1)
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr_lo : a ^ (k - 1) ≤ r := by
    dsimp only [r]
    nlinarith
  have hr_hi : r < (8 / 3 : ℝ) * a ^ (k - 1) := by
    dsimp only [r]
    nlinarith
  have hhalf_lt : r / 2 < a ^ (k - 1) := by
    dsimp only [r]
    nlinarith
  have hnum := solenoidCombMeasure_eq_linear_of_lt_sibling ha0 ha4 v₀ φk hk γStar
    (by dsimp only [r]; positivity) hhalf_lt
  have hden := solenoidCombMeasure_eq_two_branch ha0 ha4 v₀ φk hk γStar hr_lo hr_hi
  have hsqrt_eq : Real.sqrt (r ^ 2 - (a ^ (k - 1)) ^ 2) = a ^ (k - 1) := by
    have hsq : r ^ 2 - (a ^ (k - 1)) ^ 2 = (a ^ (k - 1)) ^ 2 := by
      dsimp only [r]
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hsq, Real.sqrt_sq hak_pos.le]
  rw [hnum, hden, hsqrt_eq]
  have hratio :
      (r / 2 / ((2 : ℝ) ^ k * Real.pi)) / ((r + a ^ (k - 1)) / ((2 : ℝ) ^ k * Real.pi)) =
        1 / (2 + Real.sqrt 2) := by
    dsimp only [r]
    have hden_ne : (2 : ℝ) ^ k * Real.pi ≠ 0 := by positivity
    have h2s : 2 + Real.sqrt 2 ≠ 0 := by positivity
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hak_pos.ne', hden_ne, h2s]
    calc Real.sqrt 2 * (2 + Real.sqrt 2)
        = 2 * Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 + 2 := by rw [hsq2]
      _ = 2 * (Real.sqrt 2 + 1) := by ring
  refine ⟨hratio, ?_⟩
  rw [hratio, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

end CantorCombApproximation

/-! ### Ahlfors Regularity, Hausdorff/Box/Packing/Assouad Dimension, and Local Dimension -/

section SolenoidDimensions

/-- Power-law identity $a^{1 - \log 2 / \log a} = a / 2$ for $0 < a < 1$. -/
theorem rpow_solenoidDim {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    a ^ solenoidDim a = a / 2 := by
  have hloga : Real.log a ≠ 0 := (Real.log_neg ha0 ha1).ne
  rw [Real.rpow_def_of_pos ha0, solenoidDim_def]
  have harg : Real.log a * (1 - Real.log 2 / Real.log a) = Real.log (a / 2) := by
    rw [Real.log_div ha0.ne' two_ne_zero]
    field_simp [hloga]
  rw [harg, Real.exp_log (by positivity)]

private lemma pow_rpow_solenoidDim {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (n : ℕ) :
    (a ^ n) ^ solenoidDim a = a ^ n / (2 : ℝ) ^ n := by
  calc (a ^ n) ^ solenoidDim a
      = (a ^ (n : ℝ)) ^ solenoidDim a := by rw [Real.rpow_natCast]
    _ = a ^ ((n : ℝ) * solenoidDim a) := (Real.rpow_mul ha0.le _ _).symm
    _ = a ^ (solenoidDim a * (n : ℝ)) := by rw [mul_comm]
    _ = (a ^ solenoidDim a) ^ n := by rw [Real.rpow_mul ha0.le, Real.rpow_natCast]
    _ = a ^ n / (2 : ℝ) ^ n := by rw [rpow_solenoidDim ha0 ha1, div_pow]

private lemma solenoidMeasure_inter_solenoidAttractor {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a < 1 / 2)
    (S : Set (AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2))) :
    solenoidMeasure a (solenoidAttractor a ∩ S) = solenoidMeasure a S := by
  refine le_antisymm (measure_mono inter_subset_right) ?_
  have hsub : S ⊆ solenoidAttractor a ∩ S ∪ (solenoidAttractor a)ᶜ := fun x hx ↦ by
    by_cases h : x ∈ solenoidAttractor a <;> simp [h, hx]
  calc solenoidMeasure a S
      ≤ solenoidMeasure a (solenoidAttractor a ∩ S) +
          solenoidMeasure a (solenoidAttractor a)ᶜ :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = solenoidMeasure a (solenoidAttractor a ∩ S) := by
        rw [solenoidMeasure_compl_solenoidAttractor ha0 ha2, add_zero]

private lemma solenoidMeasure_ball_bounds {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    {ζ : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)} (hζ : ζ ∈ solenoidAttractor a)
    {r : ℝ} (hr0 : 0 < r) (hr_hi : r < (1 / 2 : ℝ) * a ^ 3) :
    ENNReal.ofReal (((2 * a) ^ solenoidDim a / (4 * Real.pi)) * r ^ solenoidDim a) ≤
        solenoidMeasure a (Metric.ball ζ r) ∧
      solenoidMeasure a (Metric.closedBall ζ r) ≤
        ENNReal.ofReal (((2 / a) ^ solenoidDim a / (4 * Real.pi)) * r ^ solenoidDim a) := by
  classical
  have ha1 : a < 1 := by linarith
  have hd_pos : 0 < solenoidDim a := zero_lt_one.trans (one_lt_solenoidDim ha0 ha1)
  rw [← range_solenoidEmbed ha0 ha4] at hζ
  rcases hζ with ⟨x, rfl⟩
  have hex : ∃ j : ℕ, (1 / 2 : ℝ) * a ^ j ≤ r := by
    obtain ⟨j, hj⟩ := ((tendsto_order.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).const_mul (1 / 2 : ℝ))).2 r
        (by simpa using hr0)).exists
    exact ⟨j, hj.le⟩
  set m := Nat.find hex with hm_eq
  have hm_spec : (1 / 2 : ℝ) * a ^ m ≤ r := Nat.find_spec hex
  have hm_ge4 : 4 ≤ m := by
    by_contra hm_lt
    have hm_le3 : m ≤ 3 := by omega
    have hpow : a ^ 3 ≤ a ^ m := pow_le_pow_of_le_one ha0.le ha1.le hm_le3
    linarith
  let k : ℕ := m - 1
  have hk_succ : k + 1 = m := by omega
  have hk_ge3 : 3 ≤ k := by omega
  have hle : (1 / 2 : ℝ) * a ^ (k + 1) ≤ r := by rwa [hk_succ]
  have hlt : r < (1 / 2 : ℝ) * a ^ k :=
    not_le.mp (Nat.find_min hex (by rw [← hm_eq]; omega))
  have hk_small : (1 / 2 : ℝ) * a ^ k < 1 / 100 := by
    have hpow3 : a ^ k ≤ a ^ 3 := pow_le_pow_of_le_one ha0.le ha1.le hk_ge3
    have ha3_lt : a ^ 3 < (1 / 4 : ℝ) ^ 3 := pow_lt_pow_left₀ ha4 ha0.le (by norm_num)
    linarith [show (1 / 4 : ℝ) ^ 3 = 1 / 64 by norm_num]
  have hk1_small : (1 / 2 : ℝ) * a ^ (k + 1) < 1 / 100 := by
    have hpow : a ^ (k + 1) ≤ a ^ k := pow_le_pow_of_le_one ha0.le ha1.le (Nat.le_succ k)
    linarith
  have hball_eq_n : ∀ n : ℕ, (1 / 2 : ℝ) * a ^ n < 1 / 100 →
      solenoidMeasure a (Metric.ball (solenoidEmbed a x) ((1 / 2 : ℝ) * a ^ n)) =
        ENNReal.ofReal ((a ^ n) ^ solenoidDim a / (4 * Real.pi)) := fun n hn ↦ by
    have hpos_n : 0 < (1 / 2 : ℝ) * a ^ n := by positivity
    rw [solenoidMeasure_ball_eq ha0 ha4 x hn (by linarith) le_rfl,
      pow_rpow_solenoidDim ha0 ha1 n]
    congr 1
    rw [pow_succ]
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨?_, ?_⟩
  · have h2ar : 2 * a * r ≤ a ^ (k + 1) := by rw [pow_succ']; nlinarith
    have hrpow : (2 * a) ^ solenoidDim a * r ^ solenoidDim a ≤ (a ^ (k + 1)) ^ solenoidDim a := by
      rw [← Real.mul_rpow (by positivity) hr0.le]
      exact Real.rpow_le_rpow (by positivity) h2ar hd_pos.le
    calc ENNReal.ofReal (((2 * a) ^ solenoidDim a / (4 * Real.pi)) * r ^ solenoidDim a)
        = ENNReal.ofReal (((2 * a) ^ solenoidDim a * r ^ solenoidDim a) / (4 * Real.pi)) := by
          rw [div_mul_eq_mul_div]
      _ ≤ ENNReal.ofReal ((a ^ (k + 1)) ^ solenoidDim a / (4 * Real.pi)) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hrpow (by positivity))
      _ = solenoidMeasure a (Metric.ball (solenoidEmbed a x) ((1 / 2 : ℝ) * a ^ (k + 1))) :=
          (hball_eq_n (k + 1) hk1_small).symm
      _ ≤ solenoidMeasure a (Metric.ball (solenoidEmbed a x) r) :=
          measure_mono (Metric.ball_subset_ball hle)
  · have hak_le : a ^ k ≤ (2 / a) * r := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
      have : a ^ (k + 1) = a ^ k * a := pow_succ a k
      linarith
    have hrpow : (a ^ k) ^ solenoidDim a ≤ (2 / a) ^ solenoidDim a * r ^ solenoidDim a := by
      rw [← Real.mul_rpow (by positivity) hr0.le]
      exact Real.rpow_le_rpow (by positivity) hak_le hd_pos.le
    calc solenoidMeasure a (Metric.closedBall (solenoidEmbed a x) r)
        ≤ solenoidMeasure a (Metric.ball (solenoidEmbed a x) ((1 / 2 : ℝ) * a ^ k)) :=
          measure_mono (Metric.closedBall_subset_ball hlt)
      _ = ENNReal.ofReal ((a ^ k) ^ solenoidDim a / (4 * Real.pi)) := hball_eq_n k hk_small
      _ ≤ ENNReal.ofReal (((2 / a) ^ solenoidDim a * r ^ solenoidDim a) / (4 * Real.pi)) :=
          ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hrpow (by positivity))
      _ = ENNReal.ofReal (((2 / a) ^ solenoidDim a / (4 * Real.pi)) * r ^ solenoidDim a) := by
          rw [div_mul_eq_mul_div]

/-- For $0 < a < 1/4$, `solenoidMeasure a` is Ahlfors `(solenoidDim a)`-regular on
`solenoidAttractor a` up to scale $\frac{1}{2} a^3$. -/
theorem isAhlforsRegularUpTo_solenoidMeasure {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    IsAhlforsRegularUpTo (solenoidMeasure a) (solenoidDim a)
      ((2 * a) ^ solenoidDim a / (4 * Real.pi))
      ((2 / a) ^ solenoidDim a / (4 * Real.pi))
      (ENNReal.ofReal ((1 / 2 : ℝ) * a ^ 3))
      (solenoidAttractor a) := by
  have ha1 : a < 1 := by linarith
  have ha2 : a < 1 / 2 := by linarith
  have hd_pos : 0 < solenoidDim a := zero_lt_one.trans (one_lt_solenoidDim ha0 ha1)
  refine ⟨hd_pos.le, by positivity, by positivity, ENNReal.ofReal_pos.mpr (by positivity),
    fun ζ hζ r hr0 hrR ↦ ?_⟩
  have hr_hi : r < (1 / 2 : ℝ) * a ^ 3 :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hrR
  obtain ⟨hlo, hhi⟩ := solenoidMeasure_ball_bounds ha0 ha4 hζ hr0 hr_hi
  rw [solenoidMeasure_inter_solenoidAttractor ha0.le ha2]
  exact ⟨hlo.trans (measure_mono Metric.ball_subset_closedBall), hhi⟩

/-- For $0 < a < 1/4$, `solenoidMeasure a` is uniformly locally Ahlfors `(solenoidDim a)`-regular
on `solenoidAttractor a`. -/
theorem isUnifLocAhlforsRegularOn_solenoidMeasure {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    IsUnifLocAhlforsRegularOn (solenoidMeasure a) (solenoidDim a) (solenoidAttractor a) :=
  (isAhlforsRegularUpTo_solenoidMeasure ha0 ha4).isUnifLocAhlforsRegularOn

/-- Four-way dimension coincidence for the Smale--Williams solenoid attractor ($0 < a < 1/4$):
$\dim_H(A_S) = \dim_P(A_S) = \overline{\dim}_B(A_S) = \dim_A(A_S) = 1 - \log 2 / \log a$. -/
theorem dimensions_solenoidAttractor {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    dimH (solenoidAttractor a) = ENNReal.ofReal (solenoidDim a) ∧
      Metric.packingDim (solenoidAttractor a) = ENNReal.ofReal (solenoidDim a) ∧
      Metric.upperBoxDim (solenoidAttractor a) = ENNReal.ofReal (solenoidDim a) ∧
      Metric.assouadDim (solenoidAttractor a) = ENNReal.ofReal (solenoidDim a) := by
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; linarith
  have := isProbabilityMeasure_solenoidMeasure ha_abs
  have hreg := isAhlforsRegularUpTo_solenoidMeasure ha0 ha4
  exact hreg.dimH_and_packingDim_and_upperBoxDim_and_assouadDim_eq
    (nonempty_solenoidAttractor ha0.le (by linarith))
    (isCompact_solenoidAttractor a).isBounded
    (measure_ne_top _ _)

/-- Hausdorff dimension of the Smale--Williams solenoid attractor:
$\dim_H(A_S) = 1 - \log 2 / \log a$ for $0 < a < 1/4$. -/
theorem dimH_solenoidAttractor {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    dimH (solenoidAttractor a) = ENNReal.ofReal (solenoidDim a) :=
  (dimensions_solenoidAttractor ha0 ha4).1

/-- Upper box-counting dimension of the Smale--Williams solenoid attractor:
$\overline{\dim}_B(A_S) = 1 - \log 2 / \log a$ for $0 < a < 1/4$. -/
theorem upperBoxDim_solenoidAttractor {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    Metric.upperBoxDim (solenoidAttractor a) = ENNReal.ofReal (solenoidDim a) :=
  (dimensions_solenoidAttractor ha0 ha4).2.2.1

/-- Packing dimension of the Smale--Williams solenoid attractor:
$\dim_P(A_S) = 1 - \log 2 / \log a$ for $0 < a < 1/4$. -/
theorem packingDim_solenoidAttractor {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    Metric.packingDim (solenoidAttractor a) = ENNReal.ofReal (solenoidDim a) :=
  (dimensions_solenoidAttractor ha0 ha4).2.1

/-- Assouad dimension of the Smale--Williams solenoid attractor:
$\dim_A(A_S) = 1 - \log 2 / \log a$ for $0 < a < 1/4$. -/
theorem assouadDim_solenoidAttractor {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4) :
    Metric.assouadDim (solenoidAttractor a) = ENNReal.ofReal (solenoidDim a) :=
  (dimensions_solenoidAttractor ha0 ha4).2.2.2

/-- For $0 < a < 1/4$ and every point $\zeta \in A_S$ in the solenoid attractor, `solenoidMeasure a`
has exact local dimension `solenoidDim a` ($= 1 - \log 2 / \log a$) at $\zeta$. -/
theorem hasLocalDimensionAt_solenoidMeasure {a : ℝ} (ha0 : 0 < a) (ha4 : a < 1 / 4)
    {ζ : AddCircle (2 * Real.pi) × EuclideanSpace ℝ (Fin 2)} (hζ : ζ ∈ solenoidAttractor a) :
    HasLocalDimensionAt (solenoidMeasure a) ζ (solenoidDim a) := by
  have ha_abs : |a| < 1 := by rw [abs_of_pos ha0]; linarith
  have := isProbabilityMeasure_solenoidMeasure ha_abs
  let c₁ : ℝ := (2 * a) ^ solenoidDim a / (4 * Real.pi)
  let c₂ : ℝ := (2 / a) ^ solenoidDim a / (4 * Real.pi)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₂_pos : 0 < c₂ := by positivity
  have hr₀_pos : 0 < min ((1 / 2 : ℝ) * a ^ 3) 1 := lt_min (by positivity) zero_lt_one
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r ⟨hr0, hr_lt⟩
    obtain ⟨hlo, -⟩ := solenoidMeasure_ball_bounds ha0 ha4 hζ hr0
      (hr_lt.trans_le (min_le_left _ _))
    have hpos : 0 < solenoidMeasure a (Metric.ball ζ r) :=
      (ENNReal.ofReal_pos.mpr (mul_pos hc₁_pos (Real.rpow_pos_of_pos hr0 _))).trans_le hlo
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  · have hlo_lim : Tendsto (fun r : ℝ ↦ solenoidDim a + Real.log c₂ / Real.log r)
        (𝓝[>] (0 : ℝ)) (𝓝 (solenoidDim a + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero)
    have hhi_lim : Tendsto (fun r : ℝ ↦ solenoidDim a + Real.log c₁ / Real.log r)
        (𝓝[>] (0 : ℝ)) (𝓝 (solenoidDim a + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero)
    rw [add_zero] at hlo_lim hhi_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r ⟨hr0, hr_lt⟩
      have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 (hr_lt.trans_le (min_le_right _ _))
      obtain ⟨hlo, hhi⟩ := solenoidMeasure_ball_bounds ha0 ha4 hζ hr0
        (hr_lt.trans_le (min_le_left _ _))
      have hm_pos : 0 < (solenoidMeasure a).real (Metric.ball ζ r) := by
        have hp : 0 < solenoidMeasure a (Metric.ball ζ r) :=
          (ENNReal.ofReal_pos.mpr (mul_pos hc₁_pos (Real.rpow_pos_of_pos hr0 _))).trans_le hlo
        exact ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
      have hm_up : (solenoidMeasure a).real (Metric.ball ζ r) ≤ c₂ * r ^ solenoidDim a := by
        have hball_le := (measure_mono Metric.ball_subset_closedBall).trans hhi
        exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hball_le)
      have hlog_le : Real.log ((solenoidMeasure a).real (Metric.ball ζ r)) ≤
          Real.log c₂ + solenoidDim a * Real.log r := by
        calc Real.log ((solenoidMeasure a).real (Metric.ball ζ r))
            ≤ Real.log (c₂ * r ^ solenoidDim a) := Real.log_le_log hm_pos hm_up
          _ = Real.log c₂ + Real.log (r ^ solenoidDim a) :=
              Real.log_mul hc₂_pos.ne' (Real.rpow_pos_of_pos hr0 _).ne'
          _ = Real.log c₂ + solenoidDim a * Real.log r := by rw [Real.log_rpow hr0]
      have hdiv := div_le_div_of_nonpos_of_le hlogr_neg.le hlog_le
      rwa [add_div, mul_div_cancel_right₀ _ hlogr_neg.ne, add_comm] at hdiv
    · filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with r ⟨hr0, hr_lt⟩
      have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 (hr_lt.trans_le (min_le_right _ _))
      obtain ⟨hlo, -⟩ := solenoidMeasure_ball_bounds ha0 ha4 hζ hr0
        (hr_lt.trans_le (min_le_left _ _))
      have hm_low : c₁ * r ^ solenoidDim a ≤ (solenoidMeasure a).real (Metric.ball ζ r) := by
        rw [Measure.real]
        exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlo
      have hlog_ge : Real.log c₁ + solenoidDim a * Real.log r ≤
          Real.log ((solenoidMeasure a).real (Metric.ball ζ r)) := by
        calc Real.log c₁ + solenoidDim a * Real.log r
            = Real.log c₁ + Real.log (r ^ solenoidDim a) := by rw [Real.log_rpow hr0]
          _ = Real.log (c₁ * r ^ solenoidDim a) :=
              (Real.log_mul hc₁_pos.ne' (Real.rpow_pos_of_pos hr0 _).ne').symm
          _ ≤ Real.log ((solenoidMeasure a).real (Metric.ball ζ r)) :=
              Real.log_le_log (mul_pos hc₁_pos (Real.rpow_pos_of_pos hr0 _)) hm_low
      have hdiv := div_le_div_of_nonpos_of_le hlogr_neg.le hlog_ge
      rwa [add_div, mul_div_cancel_right₀ _ hlogr_neg.ne, add_comm] at hdiv

end SolenoidDimensions

end

end Papers.arxiv_2411_14297
