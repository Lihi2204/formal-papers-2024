module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "Approximation
   of the Proximal Operator of the $\ell_\infty$ Norm Using a Neural Network", arXiv:2408.11211
   (v1), https://arxiv.org/abs/2408.11211v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Optimization.BoxProjection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort

/-!
# Core Definitions for the $\ell_\infty$-Norm Proximal Operator and Feature Preprocessing

Defines the $\ell_1$ and $\ell_\infty$ norms on `EuclideanSpace ℝ (Fin m)`, the proximal
objective $\frac{1}{2}\|y - x\|_2^2 + \alpha \|y\|_\infty$, the scalar clamping operator
$\sigma_t$, the reduced 1D objective $\psi(t)$, sorted magnitude sequences, the minimal optimal
threshold $\tau$, and the exact, simplex, divide-and-conquer, and preprocessing algorithms.

## Main declarations

- `Papers.arxiv_2408_11211.l1Norm`, `Papers.arxiv_2408_11211.linftyNorm`,
  `Papers.arxiv_2408_11211.absVec`: vector norms and componentwise absolute value.
- `Papers.arxiv_2408_11211.proxObj`, `Papers.arxiv_2408_11211.IsProxLinfty`,
  `Papers.arxiv_2408_11211.sigmaClamp`, `Papers.arxiv_2408_11211.vecSigmaClamp`,
  `Papers.arxiv_2408_11211.activeSet`, `Papers.arxiv_2408_11211.psi`,
  `Papers.arxiv_2408_11211.optTau`, `Papers.arxiv_2408_11211.proxLinfty`:
  proximal objective, soft-clipping map, 1D objective $\psi$, and optimal threshold.
- `Papers.arxiv_2408_11211.sortedAbs`, `Papers.arxiv_2408_11211.sortedAbsExt`,
  `Papers.arxiv_2408_11211.algBaseMinTau`, `Papers.arxiv_2408_11211.algBaseMin`,
  `Papers.arxiv_2408_11211.algSimplexTau`, `Papers.arxiv_2408_11211.algSimplexProj`,
  `Papers.arxiv_2408_11211.algDivideConquerTau`, `Papers.arxiv_2408_11211.algDivideConquer`:
  sorted sequences and exact threshold/proximal algorithms.
- `Papers.arxiv_2408_11211.algFeaturesPre`, `Papers.arxiv_2408_11211.algVanillaPre`,
  `Papers.arxiv_2408_11211.approxProxFromTildeTau`, `Papers.arxiv_2408_11211.proxRelError`,
  `Papers.arxiv_2408_11211.objRelError`: neural-network preprocessing and error metrics.

## Source correspondence

Formalizes the definitions and algorithms of `main.tex`
(`arXiv:2408.11211v1`):
- `\label{eqn:proxop}`: `proxObj`, `IsProxLinfty`, `proxLinfty`.
- `\label{eqn:prox_k}`, `\label{thm:psi}`: `sigmaClamp`, `vecSigmaClamp`,
  `activeSet`, `psi`, `sortedAbs`, `sortedAbsExt`, `optTau`.
- `\label{alg:base_min}`: `algBaseMinTau`, `algBaseMin`.
- `\label{alg:simp}`: `algSimplexTau`, `algSimplexProj`, `simplexProj`, `l1BallProj`.
- `\label{alg:features_pre}`: `realNthRoot`, `algFeaturesPre`.
- `\label{alg:vanilla_pre}`: `zeroPadVec`, `algVanillaPre`.
- `\label{sec:nn}` (Section 4.2.2): `approxProxFromTildeTau`, `proxRelError`, `objRelError`,
  `batchMSE`.
- `\label{alg:eff_min}`: `algDivideConquerTau`, `algDivideConquer`.

## Formalization Notes

None in definitions; Theorem 4.1 requires non-negativity of the shifted
entries (recorded in `README.md#formalization-notes`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2408_11211

section Norms

variable {m : ℕ}

/-- Real sign function returning `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
def realSign (z : ℝ) : ℝ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

/-- Definitional unfolding of `realSign`. -/
theorem realSign_def (z : ℝ) :
    realSign z = if 0 < z then 1 else if z < 0 then -1 else 0 := rfl

/-- Product `realSign z * |z|` recovers `z`. -/
@[simp]
theorem realSign_mul_abs (z : ℝ) : realSign z * |z| = z := by
  rw [realSign_def]
  split_ifs with h1 h2
  · rw [abs_of_pos h1, one_mul]
  · rw [abs_of_neg h2]; ring
  · have hz : z = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [hz]

/-- Componentwise absolute value `(|x_0|, ..., |x_{m-1}|)` on `EuclideanSpace ℝ (Fin m)`. -/
def absVec (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ |x k|

/-- Definitional unfolding of `absVec`. -/
theorem absVec_def (x : EuclideanSpace ℝ (Fin m)) :
    absVec x = WithLp.toLp 2 fun k ↦ |x k| := rfl

/-- Coordinate evaluation of `absVec`. -/
@[simp]
theorem absVec_apply (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    absVec x k = |x k| := rfl

/-- The $\ell_1$ norm `∑ k, |x k|` on `EuclideanSpace ℝ (Fin m)`. -/
def l1Norm (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k, |x k|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (x : EuclideanSpace ℝ (Fin m)) :
    l1Norm x = ∑ k, |x k| := rfl

/-- Non-negativity of `l1Norm`. -/
theorem l1Norm_nonneg (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell_1$ norm of the zero vector is `0`. -/
@[simp]
theorem l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [l1Norm_def]

/-- Characterization of `l1Norm x = 0`. -/
theorem l1Norm_eq_zero_iff (x : EuclideanSpace ℝ (Fin m)) :
    l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, abs_eq_zero, forall_true_left]
  exact ⟨fun h ↦ PiLp.ext h, fun h ↦ by simp [h]⟩

/-- `l1Norm` is invariant under componentwise absolute value. -/
@[simp]
theorem l1Norm_absVec (x : EuclideanSpace ℝ (Fin m)) :
    l1Norm (absVec x) = l1Norm x := by
  simp [l1Norm_def]

/-- Positive homogeneity of `l1Norm`. -/
theorem l1Norm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin m)) :
    l1Norm (c • x) = c * l1Norm x := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc, Finset.mul_sum]

/-- The $\ell_\infty$ norm on `EuclideanSpace ℝ (Fin m)`, defined via the sup norm on
`Fin m → ℝ`. -/
def linftyNorm (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x.ofLp‖

/-- Definitional unfolding of `linftyNorm`. -/
theorem linftyNorm_def (x : EuclideanSpace ℝ (Fin m)) :
    linftyNorm x = ‖x.ofLp‖ := rfl

/-- Non-negativity of `linftyNorm`. -/
theorem linftyNorm_nonneg (x : EuclideanSpace ℝ (Fin m)) : 0 ≤ linftyNorm x :=
  norm_nonneg _

/-- The $\ell_\infty$ norm of the zero vector is `0`. -/
@[simp]
theorem linftyNorm_zero : linftyNorm (0 : EuclideanSpace ℝ (Fin m)) = 0 := by
  simp [linftyNorm_def]

/-- Every coordinate magnitude is bounded by `linftyNorm x`. -/
theorem abs_apply_le_linftyNorm (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    |x k| ≤ linftyNorm x := by
  simpa [linftyNorm_def, Real.norm_eq_abs] using norm_le_pi_norm x.ofLp k

/-- Characterization of `linftyNorm x ≤ t` for `0 ≤ t`. -/
theorem linftyNorm_le_iff {x : EuclideanSpace ℝ (Fin m)} {t : ℝ} (ht : 0 ≤ t) :
    linftyNorm x ≤ t ↔ ∀ k : Fin m, |x k| ≤ t := by
  rw [linftyNorm_def, pi_norm_le_iff_of_nonneg ht]
  simp [Real.norm_eq_abs]

/-- Characterization of `linftyNorm x = 0`. -/
theorem linftyNorm_eq_zero_iff (x : EuclideanSpace ℝ (Fin m)) :
    linftyNorm x = 0 ↔ x = 0 := by
  rw [linftyNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ PiLp.ext fun k ↦ congr_fun h k, fun h ↦ by simp [h]⟩

/-- `linftyNorm` is invariant under componentwise absolute value. -/
@[simp]
theorem linftyNorm_absVec (x : EuclideanSpace ℝ (Fin m)) :
    linftyNorm (absVec x) = linftyNorm x := by
  apply le_antisymm
  · rw [linftyNorm_le_iff (linftyNorm_nonneg x)]
    intro k
    simpa using abs_apply_le_linftyNorm x k
  · rw [linftyNorm_le_iff (linftyNorm_nonneg (absVec x))]
    intro k
    have h := abs_apply_le_linftyNorm (absVec x) k
    simpa using h

/-- Non-negative homogeneity of `linftyNorm`. -/
theorem linftyNorm_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : EuclideanSpace ℝ (Fin m)) :
    linftyNorm (c • x) = c * linftyNorm x := by
  rw [linftyNorm_def]
  change ‖c • x.ofLp‖ = c * ‖x.ofLp‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

end Norms

section ProxAndPsi

variable {m : ℕ}

/-- Objective function `(1 / 2) * ‖y - x‖₂² + α * ‖y‖_∞` defining `prox_{α ‖·‖_∞}(x)`. -/
def proxObj (α : ℝ) (x y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - x‖ ^ 2 + α * linftyNorm y

/-- Definitional unfolding of `proxObj`. -/
theorem proxObj_def (α : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    proxObj α x y = (1 / 2 : ℝ) * ‖y - x‖ ^ 2 + α * linftyNorm y := rfl

/-- Predicate asserting that `y` is a global minimizer of `proxObj α x` on `ℝ^m`. -/
def IsProxLinfty (α : ℝ) (x y : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsMinOn (proxObj α x) Set.univ y

/-- Characterization of `IsProxLinfty`. -/
@[simp]
theorem isProxLinfty_iff (α : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    IsProxLinfty α x y ↔ ∀ z : EuclideanSpace ℝ (Fin m), proxObj α x y ≤ proxObj α x z := by
  simp [IsProxLinfty, IsMinOn, IsMinFilter]

/-- Scalar soft-clipping / clamping map `σ_t(u) = max (-t) (min t u)`. -/
def sigmaClamp (t u : ℝ) : ℝ :=
  max (-t) (min t u)

/-- Definitional unfolding of `sigmaClamp`. -/
theorem sigmaClamp_def (t u : ℝ) :
    sigmaClamp t u = max (-t) (min t u) := rfl

/-- For `0 ≤ t` and `u ≥ t`, `σ_t(u) = t`. -/
theorem sigmaClamp_of_ge {t u : ℝ} (ht : 0 ≤ t) (hu : t ≤ u) :
    sigmaClamp t u = t := by
  rw [sigmaClamp_def, min_eq_left hu, max_eq_right (by linarith)]

/-- For `|u| < t`, `σ_t(u) = u`. -/
theorem sigmaClamp_of_abs_lt {t u : ℝ} (hu : |u| < t) :
    sigmaClamp t u = u := by
  have h1 : -t < u ∧ u < t := abs_lt.mp hu
  rw [sigmaClamp_def, min_eq_right h1.2.le, max_eq_right h1.1.le]

/-- For `0 ≤ t` and `u ≤ -t`, `σ_t(u) = -t`. -/
theorem sigmaClamp_of_le_neg {t u : ℝ} (ht : 0 ≤ t) (hu : u ≤ -t) :
    sigmaClamp t u = -t := by
  have hut : u ≤ t := by linarith
  rw [sigmaClamp_def, min_eq_right hut, max_eq_left hu]

/-- Clamping with threshold `0` yields `0`. -/
@[simp]
theorem sigmaClamp_zero (u : ℝ) : sigmaClamp 0 u = 0 := by
  rw [sigmaClamp_def, neg_zero]
  rcases le_total 0 u with hu | hu
  · simp [min_eq_left hu]
  · simp [hu]

/-- For `0 ≤ t`, `|σ_t(u)| ≤ t`. -/
theorem abs_sigmaClamp_le {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    |sigmaClamp t u| ≤ t := by
  rw [abs_le, sigmaClamp_def]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

/-- Squared residual `(σ_t(u) - u)²` for `0 ≤ t`. -/
theorem sigmaClamp_sub_sq_eq {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    (sigmaClamp t u - u) ^ 2 = if t ≤ |u| then (|u| - t) ^ 2 else 0 := by
  split_ifs with htu
  · rcases le_abs.mp htu with hpos | hneg
    · rw [sigmaClamp_of_ge ht hpos, abs_of_nonneg (ht.trans hpos)]
      ring
    · have hle : u ≤ -t := by linarith
      rw [sigmaClamp_of_le_neg ht hle, abs_of_nonpos (by linarith)]
      ring
  · rw [sigmaClamp_of_abs_lt (not_le.mp htu)]
    ring

/-- Coordinatewise clamping `k ↦ σ_t(x_k)` on `EuclideanSpace ℝ (Fin m)`. -/
def vecSigmaClamp (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ sigmaClamp t (x k)

/-- Definitional unfolding of `vecSigmaClamp`. -/
theorem vecSigmaClamp_def (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    vecSigmaClamp t x = WithLp.toLp 2 fun k ↦ sigmaClamp t (x k) := rfl

/-- Coordinate evaluation of `vecSigmaClamp`. -/
@[simp]
theorem vecSigmaClamp_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    vecSigmaClamp t x k = sigmaClamp t (x k) := rfl

/-- Clamping at `t = 0` yields the zero vector. -/
@[simp]
theorem vecSigmaClamp_zero (x : EuclideanSpace ℝ (Fin m)) :
    vecSigmaClamp 0 x = 0 := by
  ext k
  simp

/-- For `0 ≤ t`, `‖vecSigmaClamp t x‖_∞ ≤ t`. -/
theorem linftyNorm_vecSigmaClamp_le {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin m)) :
    linftyNorm (vecSigmaClamp t x) ≤ t := by
  rw [linftyNorm_le_iff ht]
  intro k
  simpa using abs_sigmaClamp_le ht (x k)

/-- For `0 ≤ t ≤ ‖x‖_∞`, `‖vecSigmaClamp t x‖_∞ = t`. -/
theorem linftyNorm_vecSigmaClamp_eq_of_le {x : EuclideanSpace ℝ (Fin m)} {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ linftyNorm x) :
    linftyNorm (vecSigmaClamp t x) = t := by
  apply le_antisymm (linftyNorm_vecSigmaClamp_le ht0 x)
  by_cases hm : m = 0
  · subst hm
    have hx0 : x = 0 := Subsingleton.elim _ _
    rw [hx0, linftyNorm_zero] at ht1
    have ht : t = 0 := le_antisymm ht1 ht0
    subst ht
    simp
  · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    by_contra hlt
    push Not at hlt
    have hall : ∀ k : Fin m, |x k| < t := by
      intro k
      by_contra hge
      push Not at hge
      have hsq : |sigmaClamp t (x k)| = t := by
        rcases le_abs.mp hge with hp | hn
        · rw [sigmaClamp_of_ge ht0 hp, abs_of_nonneg ht0]
        · rw [sigmaClamp_of_le_neg ht0 (by linarith), abs_neg, abs_of_nonneg ht0]
      have hle := abs_apply_le_linftyNorm (vecSigmaClamp t x) k
      simp only [vecSigmaClamp_apply, hsq] at hle
      linarith
    have hne : ∀ k : Fin m, |x k| ≠ linftyNorm x := fun k heq ↦ by
      have := hall k; linarith
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k : Fin m ↦ |x k|)
      Finset.univ_nonempty
    have hle' : linftyNorm x ≤ |x k₀| := by
      rw [linftyNorm_le_iff (abs_nonneg _)]
      exact fun k ↦ hk₀ k (Finset.mem_univ k)
    exact hne k₀ (le_antisymm (abs_apply_le_linftyNorm x k₀) hle')

/-- Active index set `I_t = {k | |x_k| ≥ t}`. -/
def activeSet (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun k ↦ t ≤ |x k|

/-- Definitional unfolding of `activeSet`. -/
theorem activeSet_def (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    activeSet x t = Finset.univ.filter fun k ↦ t ≤ |x k| := rfl

/-- Membership characterization for `activeSet`. -/
@[simp]
theorem mem_activeSet_iff {x : EuclideanSpace ℝ (Fin m)} {t : ℝ} {k : Fin m} :
    k ∈ activeSet x t ↔ t ≤ |x k| := by
  simp [activeSet_def]

/-- Reduced 1D objective `ψ(t) = (1 / 2) * ∑ k, (σ_t(x_k) - x_k)² + α * t`. -/
def psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, (sigmaClamp t (x k) - x k) ^ 2 + α * t

/-- Definitional unfolding of `psi`. -/
theorem psi_def (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    psi α x t = (1 / 2 : ℝ) * ∑ k, (sigmaClamp t (x k) - x k) ^ 2 + α * t := rfl

/-- Active-set sum identity for `ψ(t)` when `t ≥ 0`. -/
theorem psi_eq_activeSet_sum (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    psi α x t = (1 / 2 : ℝ) * ∑ k ∈ activeSet x t, (|x k| - t) ^ 2 + α * t := by
  rw [psi_def]
  congr 2
  simp only [sigmaClamp_sub_sq_eq ht]
  rw [activeSet_def, Finset.sum_filter]

/-- Non-increasing sorted list of coordinate magnitudes `|x_k|`. -/
def sortedAbsList (x : EuclideanSpace ℝ (Fin m)) : List ℝ :=
  (List.ofFn fun k : Fin m ↦ |x k|).mergeSort (fun a b ↦ decide (b ≤ a))

/-- Length of `sortedAbsList x` is `m`. -/
@[simp]
theorem length_sortedAbsList (x : EuclideanSpace ℝ (Fin m)) :
    (sortedAbsList x).length = m := by
  simp [sortedAbsList]

/-- `sortedAbsList x` is a permutation of `List.ofFn (fun k ↦ |x k|)`. -/
theorem perm_sortedAbsList (x : EuclideanSpace ℝ (Fin m)) :
    (sortedAbsList x).Perm (List.ofFn fun k : Fin m ↦ |x k|) :=
  List.mergeSort_perm _ _

/-- `sortedAbsList x` is pairwise non-increasing. -/
theorem pairwise_sortedAbsList (x : EuclideanSpace ℝ (Fin m)) :
    List.Pairwise (· ≥ ·) (sortedAbsList x) := by
  have h := List.pairwise_mergeSort' (fun a b : ℝ ↦ decide (b ≤ a))
    (List.ofFn fun k : Fin m ↦ |x k|)
  exact h.imp fun {a b} hab ↦ of_decide_eq_true hab

/-- Zero-indexed non-increasing sorted magnitude vector `s_0 ≥ s_1 ≥ ... ≥ s_{m-1} ≥ 0`. -/
def sortedAbs (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ :=
  (sortedAbsList x)[i.1]'(by rw [length_sortedAbsList]; exact i.2)

/-- Extended sorted magnitude sequence with sentinel `s_i = 0` for `i ≥ m`
(matching `s_{m+1} = 0` in 1-based indexing). -/
def sortedAbsExt (x : EuclideanSpace ℝ (Fin m)) (i : ℕ) : ℝ :=
  (sortedAbsList x).getD i 0

/-- `sortedAbsExt` agrees with `sortedAbs` for `i < m`. -/
theorem sortedAbsExt_of_lt (x : EuclideanSpace ℝ (Fin m)) {i : ℕ} (hi : i < m) :
    sortedAbsExt x i = sortedAbs x ⟨i, hi⟩ := by
  have hlen : i < (sortedAbsList x).length := by simpa using hi
  rw [sortedAbsExt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  rfl

/-- `sortedAbsExt` equals the sentinel `0` for `m ≤ i`. -/
theorem sortedAbsExt_of_ge (x : EuclideanSpace ℝ (Fin m)) {i : ℕ} (hi : m ≤ i) :
    sortedAbsExt x i = 0 := by
  have hlen : (sortedAbsList x).length ≤ i := by simpa using hi
  simp [sortedAbsExt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]

/-- Non-negativity of `sortedAbs`. -/
theorem sortedAbs_nonneg (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    0 ≤ sortedAbs x i := by
  have hmem : sortedAbs x i ∈ sortedAbsList x := List.getElem_mem _
  have hmem' : sortedAbs x i ∈ List.ofFn (fun k : Fin m ↦ |x k|) :=
    (perm_sortedAbsList x).mem_iff.mp hmem
  rw [List.mem_ofFn] at hmem'
  obtain ⟨k, hk⟩ := hmem'
  rw [← hk]
  exact abs_nonneg _

/-- Non-negativity of `sortedAbsExt`. -/
theorem sortedAbsExt_nonneg (x : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    0 ≤ sortedAbsExt x i := by
  by_cases hi : i < m
  · rw [sortedAbsExt_of_lt x hi]; exact sortedAbs_nonneg x ⟨i, hi⟩
  · rw [sortedAbsExt_of_ge x (not_lt.mp hi)]

/-- Antitonicity of `sortedAbs`. -/
theorem sortedAbs_antitone (x : EuclideanSpace ℝ (Fin m)) :
    Antitone (sortedAbs x) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.Pairwise.rel_get_of_lt (pairwise_sortedAbsList x) hlt

/-- Antitonicity of `sortedAbsExt`. -/
theorem sortedAbsExt_antitone (x : EuclideanSpace ℝ (Fin m)) :
    Antitone (sortedAbsExt x) := by
  intro i j hij
  by_cases hj : j < m
  · rw [sortedAbsExt_of_lt x (lt_of_le_of_lt hij hj), sortedAbsExt_of_lt x hj]
    exact sortedAbs_antitone x hij
  · rw [sortedAbsExt_of_ge x (not_lt.mp hj)]
    exact sortedAbsExt_nonneg x i

/-- Sum of all `m` sorted magnitudes equals `l1Norm x`. -/
theorem sum_sortedAbsExt_eq_l1Norm (x : EuclideanSpace ℝ (Fin m)) :
    ∑ i ∈ Finset.range m, sortedAbsExt x i = l1Norm x := by
  have hfn : List.ofFn (fun i : Fin m ↦ sortedAbs x i) = sortedAbsList x := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp [sortedAbs]
  have h1 : ∑ i ∈ Finset.range m, sortedAbsExt x i = (sortedAbsList x).sum := by
    rw [← hfn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sortedAbsExt_of_lt x i.2]
  rw [h1, (perm_sortedAbsList x).sum_eq, List.sum_ofFn, l1Norm_def]

/-- Minimal threshold `τ = inf {t ≥ 0 | IsMinOn (psi α x) (Set.Ici 0) t}`. -/
def optTau (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ IsMinOn (psi α x) (Set.Ici 0) t}

/-- Definitional unfolding of `optTau`. -/
theorem optTau_def (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    optTau α x = sInf {t : ℝ | 0 ≤ t ∧ IsMinOn (psi α x) (Set.Ici 0) t} := rfl

/-- Exact proximal operator `prox_{α ‖·‖_∞}(x)` defined via `σ_τ(x_k)`. -/
def proxLinfty (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  vecSigmaClamp (optTau α x) x

/-- Definitional unfolding of `proxLinfty`. -/
theorem proxLinfty_def (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    proxLinfty α x = vecSigmaClamp (optTau α x) x := rfl

/-- Coordinate evaluation of `proxLinfty`. -/
@[simp]
theorem proxLinfty_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    proxLinfty α x k = sigmaClamp (optTau α x) (x k) := rfl

end ProxAndPsi

section AlgorithmsAndPreproc

variable {m : ℕ}

/-- Advance index `j` past all entries equal to `s (i - 1)` within `1 .. m`
(lines 10–16 of `\label{alg:base_min}`). -/
def skipEqualSorted (s : ℕ → ℝ) (m i : ℕ) : ℕ → ℕ
  | 0 => i
  | fuel + 1 =>
    if i + 1 ≤ m ∧ s i = s (i - 1) then
      skipEqualSorted s m (i + 1) fuel
    else
      i

/-- Iterative threshold search loop of `\label{alg:base_min}` (lines 6–23). -/
def algBaseMinLoop (α : ℝ) (s : ℕ → ℝ) (m : ℕ) : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | fuel + 1, i, gamma =>
    if i ≤ m then
      let i' := skipEqualSorted s m i (m - i)
      let gamma' := gamma + ((i' - i + 1 : ℕ) : ℝ) * s (i - 1)
      let t₀ := (gamma' - α) / (i' : ℝ)
      if s i' < t₀ ∧ t₀ ≤ s (i' - 1) then
        t₀
      else
        algBaseMinLoop α s m fuel (i' + 1) gamma'
    else
      0

/-- Threshold `τ` computed by Algorithm 1. -/
def algBaseMinTau (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if l1Norm x ≤ α then 0
  else algBaseMinLoop α (sortedAbsExt x) m m 1 0

/-- Output vector of Algorithm 1. -/
def algBaseMin (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  if l1Norm x ≤ α then 0
  else vecSigmaClamp (algBaseMinTau α x) x

/-- Non-increasing sorted list of coordinates of `v : EuclideanSpace ℝ (Fin m)`. -/
def sortedCoordList (v : EuclideanSpace ℝ (Fin m)) : List ℝ :=
  (List.ofFn fun k : Fin m ↦ v k).mergeSort (fun a b ↦ decide (b ≤ a))

/-- Extended non-increasing sorted coordinate sequence with sentinel `0` for `i ≥ m`. -/
def sortedCoordExt (v : EuclideanSpace ℝ (Fin m)) (i : ℕ) : ℝ :=
  (sortedCoordList v).getD i 0

/-- Threshold `τ_{simplex}` computed by Algorithm 2. -/
def algSimplexTau (α : ℝ) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let s := sortedCoordExt v
  let valid := (Finset.Icc 1 m).filter fun i ↦
    (∑ k ∈ Finset.range i, s k - α) / (i : ℝ) < s (i - 1)
  let iStar := valid.sup id
  (∑ k ∈ Finset.range iStar, s k - α) / (iStar : ℝ)

/-- Output vector of Algorithm 2. -/
def algSimplexProj (α : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ max (v k - algSimplexTau α v) 0

/-- Euclidean projection onto the `r`-simplex `{y | (∀ k, 0 ≤ y k) ∧ ∑ k, y k = r}` using
`BoxProjection.boxSimplexProj`. -/
def simplexProj (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  BoxProjection.boxSimplexProj (fun _ ↦ (0 : ℝ)) (fun _ ↦ max r (l1Norm v)) r v

/-- Euclidean projection onto the `ℓ₁` ball `{y | l1Norm y ≤ r}` via simplex projection. -/
def l1BallProj (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  if l1Norm v ≤ r then v
  else WithLp.toLp 2 fun k ↦ realSign (v k) * simplexProj r (absVec v) k

/-- Real `j`-th root `z^{1/j}` for `j ≥ 1`, preserving sign for negative `z`. -/
def realNthRoot (j : ℕ) (z : ℝ) : ℝ :=
  if z < 0 then -((-z) ^ ((1 : ℝ) / (j : ℝ)))
  else z ^ ((1 : ℝ) / (j : ℝ))

/-- Data preprocessing and moment feature generation.
Returns `none` when `‖|x|/α‖₁ ≤ 1`, and `some (w, τ̂)` with `w : Fin (k + 3) → ℝ` otherwise. -/
def algFeaturesPre (α τ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Option ((Fin (k + 3) → ℝ) × ℝ) :=
  if hm : m = 0 then
    none
  else
    let xHat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ |x i| / α
    if l1Norm xHat ≤ 1 then
      none
    else
      have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let mu := l1Norm xHat / (m : ℝ)
      let xCent : Fin m → ℝ := fun i ↦ xHat i - mu
      let w : Fin (k + 3) → ℝ := fun idx ↦
        if idx.1 = 0 then
          Finset.univ.inf' hne xCent
        else if idx.1 = 1 then
          Finset.univ.sup' hne xCent
        else if idx.1 = 2 then
          ((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, |xCent i|
        else if idx.1 < k + 2 then
          let j := idx.1 - 1
          realNthRoot j (((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, (xCent i) ^ j)
        else
          Real.log (m : ℝ)
      some (w, τ / α - mu)

/-- Zero-pad `x : EuclideanSpace ℝ (Fin m)` to length `l` (padding with `0` for indices `≥ m`). -/
def zeroPadVec (l : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 fun i : Fin l ↦
    if hi : i.1 < m then x ⟨i.1, hi⟩ else 0

/-- Vanilla neural network preprocessing. -/
def algVanillaPre (l : ℕ) (α τ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Option (EuclideanSpace ℝ (Fin l) × ℝ) :=
  let xPad := zeroPadVec l x
  let xHat : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun i ↦ |xPad i| / α
  if l1Norm xHat ≤ 1 then
    none
  else
    some (xHat, τ / α)

/-- Approximate proximal operator computed from network output `τ̃` via
`[p̃(x)]_k = σ_{α(τ̃ + μ)}(x_k)`. -/
def approxProxFromTildeTau (α mu tildeTau : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  vecSigmaClamp (α * (tildeTau + mu)) x

/-- Relative `ℓ₂` proximal operator error `δ_p(x) = ‖p(x) - p̃(x)‖₂ / ‖p(x)‖₂`. -/
def proxRelError (pExact pApprox : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖pExact - pApprox‖ / ‖pExact‖

/-- Relative objective function error `δ_f(x) = (f(x, p̃(x)) - f(x, p(x))) / f(x, p(x))`. -/
def objRelError (α : ℝ) (x pExact pApprox : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (proxObj α x pApprox - proxObj α x pExact) / proxObj α x pExact

/-- Mean squared error `(1 / b) ∑ i, (yPred i - yTrue i)²`. -/
def batchMSE {b : ℕ} (yPred yTrue : Fin b → ℝ) : ℝ :=
  ((1 : ℝ) / (b : ℝ)) * ∑ i : Fin b, (yPred i - yTrue i) ^ 2

/-- Recursive divide-and-conquer loop of Algorithm 5 (`\label{alg:eff_min}`, lines 7–23),
parameterized by a pivot selector `pivot` returning an element of any nonempty candidate list. -/
def algDivideConquerLoop (α : ℝ) (pivot : (xs : List ℝ) → xs ≠ [] → ℝ) :
    ℕ → List ℝ → ℝ → ℝ → ℝ → ℕ → ℝ
  | 0, _, _, _, nuTilde, nNuTilde => (nuTilde - α) / (nNuTilde : ℝ)
  | fuel + 1, xs, lMax, uMin, nuTilde, nNuTilde =>
    if hxs : xs = [] then
      let t₀ := (nuTilde - α) / (nNuTilde : ℝ)
      if lMax < t₀ ∧ t₀ ≤ uMin then t₀ else 0
    else
      let p := pivot xs hxs
      let lower := xs.filter fun v ↦ decide (v < p)
      let upper := xs.filter fun v ↦ decide (p < v)
      let nP := xs.count p
      let nu := upper.sum
      let nNu := upper.length
      let psiDerivP := -(nuTilde + nu) + ((nNuTilde + nNu : ℕ) : ℝ) * p + α
      if psiDerivP < 0 then
        algDivideConquerLoop α pivot fuel upper p uMin nuTilde nNuTilde
      else
        algDivideConquerLoop α pivot fuel lower lMax p
          (nuTilde + nu + p * (nP : ℝ)) (nNuTilde + nNu + nP)

/-- Threshold `τ` computed by the divide-and-conquer Algorithm 5. -/
def algDivideConquerTau (α : ℝ) (pivot : (xs : List ℝ) → xs ≠ [] → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if l1Norm x ≤ α then 0
  else
    let xHat := (List.ofFn fun i : Fin m ↦ |x i|).filter fun v ↦ decide (v ≠ 0)
    algDivideConquerLoop α pivot (xHat.length + 1) xHat 0 0 0 0

/-- Output vector of the divide-and-conquer Algorithm 5. -/
def algDivideConquer (α : ℝ) (pivot : (xs : List ℝ) → xs ≠ [] → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if l1Norm x ≤ α then 0
  else vecSigmaClamp (algDivideConquerTau α pivot x) x

end AlgorithmsAndPreproc

end Papers.arxiv_2408_11211
