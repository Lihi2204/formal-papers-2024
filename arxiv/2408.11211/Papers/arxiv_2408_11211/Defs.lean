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

public import PaperLib.Optimization.BoxProjection.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort
import Mathlib.Topology.Algebra.Monoid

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
- Equation (1) (`main.tex:73–76`): `proxObj`, `IsProxLinfty`, `proxLinfty`.
- Equation (2) (`main.tex:101–109`) and Theorem 3.1 (`main.tex:118–125`): `sigmaClamp`,
  `vecSigmaClamp`, `activeSet`, `psi`, `sortedAbs`, `sortedAbsExt`, `optTau`.
- Algorithm 1 (`main.tex:133–167`): `algBaseMinTau`, `algBaseMin`.
- Algorithm 2 (`main.tex:197–218`) and Section 3 (`main.tex:174–195`): `algSimplexTau`,
  `algSimplexProj`, `simplexProj`, `l1Ball`, `l1BallProj`.
- Algorithm 3 (`main.tex:314–341`): `realNthRoot`, `algFeaturesPre`.
- Algorithm 4 (`main.tex:420–438`): `zeroPadVec`, `algVanillaPre`.
- Section 4.2.2 (`main.tex:469–476`) and Section 4.2 (`main.tex:352–354`):
  `approxProxFromTildeTau`, `proxRelError`, `objRelError`, `batchMSE`.
- Algorithm 5 (`main.tex:652–690`): `algDivideConquerTau`, `algDivideConquer`.

## Formalization Notes

None in definitions; Theorem 4.1 (`main.tex:290–293`) requires non-negativity of the shifted
entries (recorded in `README.md#formalization-notes`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_11211

section Norms

variable {m : ℕ}

/-- Real sign function returning `1` on `(0, ∞)`, `-1` on `(-∞, 0)`, and `0` at `0`. -/
def realSign (z : ℝ) : ℝ :=
  if 0 < z then 1 else if z < 0 then -1 else 0

/-- Definitional unfolding of `realSign`. -/
theorem realSign_def (z : ℝ) :
    realSign z = if 0 < z then 1 else if z < 0 then -1 else 0 := by rfl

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
    absVec x = WithLp.toLp 2 fun k ↦ |x k| := by rfl

/-- Coordinate evaluation of `absVec`. -/
@[simp]
theorem absVec_apply (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    absVec x k = |x k| := by rfl

/-- The $\ell_1$ norm `∑ k, |x k|` on `EuclideanSpace ℝ (Fin m)`. -/
def l1Norm (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k, |x k|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def (x : EuclideanSpace ℝ (Fin m)) :
    l1Norm x = ∑ k, |x k| := by rfl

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
    linftyNorm x = ‖x.ofLp‖ := by rfl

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
    proxObj α x y = (1 / 2 : ℝ) * ‖y - x‖ ^ 2 + α * linftyNorm y := by rfl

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
    sigmaClamp t u = max (-t) (min t u) := by rfl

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
    vecSigmaClamp t x = WithLp.toLp 2 fun k ↦ sigmaClamp t (x k) := by rfl

/-- Coordinate evaluation of `vecSigmaClamp`. -/
@[simp]
theorem vecSigmaClamp_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    vecSigmaClamp t x k = sigmaClamp t (x k) := by rfl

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
    activeSet x t = Finset.univ.filter fun k ↦ t ≤ |x k| := by rfl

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
    psi α x t = (1 / 2 : ℝ) * ∑ k, (sigmaClamp t (x k) - x k) ^ 2 + α * t := by rfl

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

/-- Definitional unfolding of `sortedAbsList`. -/
theorem sortedAbsList_def (x : EuclideanSpace ℝ (Fin m)) :
    sortedAbsList x =
      (List.ofFn fun k : Fin m ↦ |x k|).mergeSort (fun a b ↦ decide (b ≤ a)) := by rfl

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

/-- Definitional unfolding of `sortedAbs`. -/
theorem sortedAbs_def (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    sortedAbs x i = (sortedAbsList x)[i.1]'(by rw [length_sortedAbsList]; exact i.2) := by rfl

/-- Extended sorted magnitude sequence with sentinel `s_i = 0` for `i ≥ m`
(matching `s_{m+1} = 0` in 1-based indexing). -/
def sortedAbsExt (x : EuclideanSpace ℝ (Fin m)) (i : ℕ) : ℝ :=
  (sortedAbsList x).getD i 0

/-- Definitional unfolding of `sortedAbsExt`. -/
theorem sortedAbsExt_def (x : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    sortedAbsExt x i = (sortedAbsList x).getD i 0 := by rfl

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
    optTau α x = sInf {t : ℝ | 0 ≤ t ∧ IsMinOn (psi α x) (Set.Ici 0) t} := by rfl

/-- Exact proximal operator `prox_{α ‖·‖_∞}(x)` defined via `σ_τ(x_k)`. -/
def proxLinfty (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  vecSigmaClamp (optTau α x) x

/-- Definitional unfolding of `proxLinfty`. -/
theorem proxLinfty_def (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    proxLinfty α x = vecSigmaClamp (optTau α x) x := by rfl

/-- Coordinate evaluation of `proxLinfty`. -/
@[simp]
theorem proxLinfty_apply (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    proxLinfty α x k = sigmaClamp (optTau α x) (x k) := by rfl

end ProxAndPsi

section AlgorithmsAndPreproc

variable {m : ℕ}

/-- Advance index `j` past all entries equal to `s (i - 1)` within `1 .. m`
(Algorithm 1, lines 10–16, `main.tex:148–153`). -/
def skipEqualSorted (s : ℕ → ℝ) (m i : ℕ) : ℕ → ℕ
  | 0 => i
  | fuel + 1 =>
    if i + 1 ≤ m ∧ s i = s (i - 1) then
      skipEqualSorted s m (i + 1) fuel
    else
      i

/-- Base case of `skipEqualSorted`. -/
theorem skipEqualSorted_zero (s : ℕ → ℝ) (m i : ℕ) :
    skipEqualSorted s m i 0 = i := by rfl

/-- Step equation of `skipEqualSorted`. -/
theorem skipEqualSorted_succ (s : ℕ → ℝ) (m i fuel : ℕ) :
    skipEqualSorted s m i (fuel + 1) =
      if i + 1 ≤ m ∧ s i = s (i - 1) then skipEqualSorted s m (i + 1) fuel else i := by rfl

/-- Iterative threshold search loop of Algorithm 1 (`main.tex:144–161`). -/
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

/-- Base case of `algBaseMinLoop`. -/
theorem algBaseMinLoop_zero (α : ℝ) (s : ℕ → ℝ) (m i : ℕ) (gamma : ℝ) :
    algBaseMinLoop α s m 0 i gamma = 0 := by rfl

/-- Step equation of `algBaseMinLoop`. -/
theorem algBaseMinLoop_succ (α : ℝ) (s : ℕ → ℝ) (m fuel i : ℕ) (gamma : ℝ) :
    algBaseMinLoop α s m (fuel + 1) i gamma =
      if i ≤ m then
        let i' := skipEqualSorted s m i (m - i)
        let gamma' := gamma + ((i' - i + 1 : ℕ) : ℝ) * s (i - 1)
        let t₀ := (gamma' - α) / (i' : ℝ)
        if s i' < t₀ ∧ t₀ ≤ s (i' - 1) then
          t₀
        else
          algBaseMinLoop α s m fuel (i' + 1) gamma'
      else
        0 := by rfl

/-- Threshold `τ` computed by Algorithm 1. -/
def algBaseMinTau (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if l1Norm x ≤ α then 0
  else algBaseMinLoop α (sortedAbsExt x) m m 1 0

/-- Definitional unfolding of `algBaseMinTau`. -/
theorem algBaseMinTau_def (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    algBaseMinTau α x =
      if l1Norm x ≤ α then 0 else algBaseMinLoop α (sortedAbsExt x) m m 1 0 := by rfl

/-- Output vector of Algorithm 1. -/
def algBaseMin (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  if l1Norm x ≤ α then 0
  else vecSigmaClamp (algBaseMinTau α x) x

/-- Definitional unfolding of `algBaseMin`. -/
theorem algBaseMin_def (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    algBaseMin α x =
      if l1Norm x ≤ α then 0 else vecSigmaClamp (algBaseMinTau α x) x := by rfl

/-- Non-increasing sorted list of coordinates of `v : EuclideanSpace ℝ (Fin m)`. -/
def sortedCoordList (v : EuclideanSpace ℝ (Fin m)) : List ℝ :=
  (List.ofFn fun k : Fin m ↦ v k).mergeSort (fun a b ↦ decide (b ≤ a))

/-- Definitional unfolding of `sortedCoordList`. -/
theorem sortedCoordList_def (v : EuclideanSpace ℝ (Fin m)) :
    sortedCoordList v =
      (List.ofFn fun k : Fin m ↦ v k).mergeSort (fun a b ↦ decide (b ≤ a)) := by rfl

/-- Extended non-increasing sorted coordinate sequence with sentinel `0` for `i ≥ m`. -/
def sortedCoordExt (v : EuclideanSpace ℝ (Fin m)) (i : ℕ) : ℝ :=
  (sortedCoordList v).getD i 0

/-- Definitional unfolding of `sortedCoordExt`. -/
theorem sortedCoordExt_def (v : EuclideanSpace ℝ (Fin m)) (i : ℕ) :
    sortedCoordExt v i = (sortedCoordList v).getD i 0 := by rfl

/-- Threshold `τ_{simplex}` computed by Algorithm 2. -/
def algSimplexTau (α : ℝ) (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  let s := sortedCoordExt v
  let valid := (Finset.Icc 1 m).filter fun i ↦
    (∑ k ∈ Finset.range i, s k - α) / (i : ℝ) < s (i - 1)
  let iStar := valid.sup id
  (∑ k ∈ Finset.range iStar, s k - α) / (iStar : ℝ)

/-- Definitional unfolding of `algSimplexTau`. -/
theorem algSimplexTau_def (α : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    algSimplexTau α v =
      let s := sortedCoordExt v
      let valid := (Finset.Icc 1 m).filter fun i ↦
        (∑ k ∈ Finset.range i, s k - α) / (i : ℝ) < s (i - 1)
      let iStar := valid.sup id
      (∑ k ∈ Finset.range iStar, s k - α) / (iStar : ℝ) := by rfl

/-- Output vector of Algorithm 2. -/
def algSimplexProj (α : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun k ↦ max (v k - algSimplexTau α v) 0

/-- Definitional unfolding of `algSimplexProj`. -/
theorem algSimplexProj_def (α : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    algSimplexProj α v = WithLp.toLp 2 fun k ↦ max (v k - algSimplexTau α v) 0 := by rfl

/-- Coordinate evaluation of `algSimplexProj`. -/
@[simp]
theorem algSimplexProj_apply (α : ℝ) (v : EuclideanSpace ℝ (Fin m)) (k : Fin m) :
    algSimplexProj α v k = max (v k - algSimplexTau α v) 0 := by rfl

/-- Euclidean projection onto the `r`-simplex `{y | (∀ k, 0 ≤ y k) ∧ ∑ k, y k = r}` using
`BoxProjection.boxSimplexProj`. -/
def simplexProj (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  BoxProjection.boxSimplexProj (fun _ ↦ (0 : ℝ)) (fun _ ↦ max r (l1Norm v)) r v

/-- Definitional unfolding of `simplexProj`. -/
theorem simplexProj_def (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    simplexProj r v =
      BoxProjection.boxSimplexProj (fun _ ↦ (0 : ℝ)) (fun _ ↦ max r (l1Norm v)) r v := by rfl

/-- The closed `ℓ₁` ball `{y : EuclideanSpace ℝ (Fin m) | l1Norm y ≤ r}` of radius `r`. -/
def l1Ball (m : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {y | l1Norm y ≤ r}

/-- Membership characterization for `l1Ball`. -/
@[simp]
theorem mem_l1Ball_iff {r : ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ l1Ball m r ↔ l1Norm y ≤ r := Iff.rfl

/-- Nonemptiness of `l1Ball m r` for `0 ≤ r`. -/
theorem l1Ball_nonempty {r : ℝ} (hr : 0 ≤ r) : (l1Ball m r).Nonempty :=
  ⟨0, by simp [hr]⟩

/-- Convexity of `l1Ball m r`. -/
theorem convex_l1Ball (r : ℝ) : Convex ℝ (l1Ball m r) := by
  intro x hx y hy a b ha hb hab
  rw [mem_l1Ball_iff, l1Norm_def] at hx hy ⊢
  calc
    ∑ k : Fin m, |(a • x + b • y) k| =
        ∑ k : Fin m, |a * x k + b * y k| := by
          refine Finset.sum_congr rfl fun k _ ↦ rfl
    _ ≤ ∑ k : Fin m, (|a * x k| + |b * y k|) :=
        Finset.sum_le_sum fun k _ ↦ abs_add_le _ _
    _ = a * (∑ k : Fin m, |x k|) + b * (∑ k : Fin m, |y k|) := by
        simp only [Finset.sum_add_distrib, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb,
          ← Finset.mul_sum]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Continuity of `l1Norm` on `EuclideanSpace ℝ (Fin m)`. -/
theorem continuous_l1Norm : Continuous (l1Norm : EuclideanSpace ℝ (Fin m) → ℝ) := by
  have hfun : (l1Norm : EuclideanSpace ℝ (Fin m) → ℝ) = fun x ↦ ∑ k : Fin m, |x k| := by rfl
  rw [hfun]
  fun_prop

/-- Closedness of `l1Ball m r`. -/
theorem isClosed_l1Ball (r : ℝ) : IsClosed (l1Ball m r) :=
  isClosed_le continuous_l1Norm continuous_const

/-- Completeness of `l1Ball m r`. -/
theorem isComplete_l1Ball (r : ℝ) : IsComplete (l1Ball m r) :=
  (isClosed_l1Ball r).isComplete

/-- Variational Euclidean projection onto the `ℓ₁` ball `{y | l1Norm y ≤ r}` (`0` for `r < 0`),
matching `main.tex`, Sections 2–3 (lines 89–92 and 174–177). -/
def l1BallProj (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  if hr : 0 ≤ r then
    GameTheory.hilbertProjection (l1Ball m r) (l1Ball_nonempty hr)
      (isComplete_l1Ball r) (convex_l1Ball r) v
  else 0

/-- Unfolding lemma for `l1BallProj`. -/
theorem l1BallProj_def (r : ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    l1BallProj r v = if hr : 0 ≤ r then
      GameTheory.hilbertProjection (l1Ball m r) (l1Ball_nonempty hr)
        (isComplete_l1Ball r) (convex_l1Ball r) v else 0 := by rfl

/-- Feasibility of `l1BallProj r v` in the radius-`r` `ℓ₁` ball for `0 ≤ r`. -/
theorem l1BallProj_mem {r : ℝ} (hr : 0 ≤ r) (v : EuclideanSpace ℝ (Fin m)) :
    l1Norm (l1BallProj r v) ≤ r := by
  rw [l1BallProj_def]
  simp only [hr, ↓reduceDIte]
  exact GameTheory.hilbertProjection_mem (l1Ball m r) (l1Ball_nonempty hr)
    (isComplete_l1Ball r) (convex_l1Ball r) v

/-- Obtuse-angle variational inequality characterizing `l1BallProj r v` for `0 ≤ r`. -/
theorem inner_l1BallProj_le_zero {r : ℝ} (hr : 0 ≤ r) (v : EuclideanSpace ℝ (Fin m))
    {y : EuclideanSpace ℝ (Fin m)} (hy : l1Norm y ≤ r) :
    inner ℝ (v - l1BallProj r v) (y - l1BallProj r v) ≤ 0 := by
  rw [l1BallProj_def]
  simp only [hr, ↓reduceDIte]
  exact GameTheory.inner_hilbertProjection_le_zero (l1Ball_nonempty hr)
    (isComplete_l1Ball r) (convex_l1Ball r) v hy

/-- Unique variational inequality characterization of `l1BallProj r v` for `0 ≤ r`. -/
theorem eq_l1BallProj_iff {r : ℝ} (hr : 0 ≤ r) {v p : EuclideanSpace ℝ (Fin m)} :
    p = l1BallProj r v ↔
      l1Norm p ≤ r ∧
        ∀ y : EuclideanSpace ℝ (Fin m), l1Norm y ≤ r → inner ℝ (v - p) (y - p) ≤ 0 := by
  rw [l1BallProj_def]
  simp only [hr, ↓reduceDIte]
  exact GameTheory.eq_hilbertProjection_iff (l1Ball_nonempty hr)
    (isComplete_l1Ball r) (convex_l1Ball r)

/-- Variational optimality of `l1BallProj r v`: it minimizes `(1 / 2) * ‖y - v‖₂²` over
`l1Ball m r` (`main.tex`, lines 89–92 and 174–177). -/
theorem isMinOn_half_norm_sq_l1BallProj {r : ℝ} (hr : 0 ≤ r) (v : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun y : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖y - v‖ ^ 2)
      (l1Ball m r) (l1BallProj r v) := by
  intro y hy
  change (1 / 2 : ℝ) * ‖l1BallProj r v - v‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖y - v‖ ^ 2
  have hinner := inner_l1BallProj_le_zero hr v hy
  have hdiff : y - v = (y - l1BallProj r v) - (v - l1BallProj r v) := by abel
  have hsq : ‖y - v‖ ^ 2 = ‖y - l1BallProj r v‖ ^ 2 -
      2 * inner ℝ (y - l1BallProj r v) (v - l1BallProj r v) + ‖v - l1BallProj r v‖ ^ 2 := by
    rw [hdiff, norm_sub_sq_real]
  have hcomm : inner ℝ (y - l1BallProj r v) (v - l1BallProj r v) ≤ 0 := by
    rw [real_inner_comm]; exact hinner
  have hnorm_symm : ‖l1BallProj r v - v‖ ^ 2 = ‖v - l1BallProj r v‖ ^ 2 := by
    rw [norm_sub_rev]
  nlinarith [sq_nonneg ‖y - l1BallProj r v‖]

/-- Real `j`-th root `z^{1/j}` for `j ≥ 1`, preserving sign for negative `z`. -/
def realNthRoot (j : ℕ) (z : ℝ) : ℝ :=
  if z < 0 then -((-z) ^ ((1 : ℝ) / (j : ℝ)))
  else z ^ ((1 : ℝ) / (j : ℝ))

/-- Definitional unfolding of `realNthRoot`. -/
theorem realNthRoot_def (j : ℕ) (z : ℝ) :
    realNthRoot j z =
      if z < 0 then -((-z) ^ ((1 : ℝ) / (j : ℝ))) else z ^ ((1 : ℝ) / (j : ℝ)) := by rfl

/-- Data preprocessing and moment feature generation (Algorithm 3, `main.tex:314–341`).
Returns `none` when `‖|x|/α‖₁ ≤ 1`, and `some (w, τ̂)` with `w : Fin (k + 3) → ℝ` otherwise.
Index `0` stores the minimum, `1` the maximum, `2 .. k + 1` the `k` scaled centered moments
(when `k ≥ 1`), and `k + 2` stores `Real.log m`. -/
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
        else if idx.1 = k + 2 then
          Real.log (m : ℝ)
        else if idx.1 = 2 then
          ((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, |xCent i|
        else
          let j := idx.1 - 1
          realNthRoot j (((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, (xCent i) ^ j)
      some (w, τ / α - mu)

/-- Definitional unfolding of `algFeaturesPre`. -/
theorem algFeaturesPre_def (α τ : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    algFeaturesPre α τ k x =
      if hm : m = 0 then none
      else
        let xHat : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ |x i| / α
        if l1Norm xHat ≤ 1 then none
        else
          have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
          let mu := l1Norm xHat / (m : ℝ)
          let xCent : Fin m → ℝ := fun i ↦ xHat i - mu
          let w : Fin (k + 3) → ℝ := fun idx ↦
            if idx.1 = 0 then Finset.univ.inf' hne xCent
            else if idx.1 = 1 then Finset.univ.sup' hne xCent
            else if idx.1 = k + 2 then Real.log (m : ℝ)
            else if idx.1 = 2 then ((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, |xCent i|
            else
              let j := idx.1 - 1
              realNthRoot j (((1 : ℝ) / (m : ℝ)) * ∑ i : Fin m, (xCent i) ^ j)
          some (w, τ / α - mu) := by rfl

/-- Zero-pad `x : EuclideanSpace ℝ (Fin m)` to length `l` (padding with `0` for indices `≥ m`). -/
def zeroPadVec (l : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin l) :=
  WithLp.toLp 2 fun i : Fin l ↦
    if hi : i.1 < m then x ⟨i.1, hi⟩ else 0

/-- Definitional unfolding of `zeroPadVec`. -/
theorem zeroPadVec_def (l : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    zeroPadVec l x =
      WithLp.toLp 2 fun i : Fin l ↦ if hi : i.1 < m then x ⟨i.1, hi⟩ else 0 := by rfl

/-- Coordinate evaluation of `zeroPadVec`. -/
@[simp]
theorem zeroPadVec_apply (l : ℕ) (x : EuclideanSpace ℝ (Fin m)) (i : Fin l) :
    zeroPadVec l x i = if hi : i.1 < m then x ⟨i.1, hi⟩ else 0 := by rfl

/-- Vanilla neural network preprocessing (Algorithm 4, `main.tex:420–438`). -/
def algVanillaPre (l : ℕ) (α τ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : Option (EuclideanSpace ℝ (Fin l) × ℝ) :=
  let xPad := zeroPadVec l x
  let xHat : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun i ↦ |xPad i| / α
  if l1Norm xHat ≤ 1 then
    none
  else
    some (xHat, τ / α)

/-- Definitional unfolding of `algVanillaPre`. -/
theorem algVanillaPre_def (l : ℕ) (α τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    algVanillaPre l α τ x =
      let xPad := zeroPadVec l x
      let xHat : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun i ↦ |xPad i| / α
      if l1Norm xHat ≤ 1 then none else some (xHat, τ / α) := by rfl

/-- Approximate proximal operator computed from network output `τ̃` via
`[p̃(x)]_k = σ_{α(τ̃ + μ)}(x_k)`. -/
def approxProxFromTildeTau (α mu tildeTau : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  vecSigmaClamp (α * (tildeTau + mu)) x

/-- Definitional unfolding of `approxProxFromTildeTau`. -/
theorem approxProxFromTildeTau_def (α mu tildeTau : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    approxProxFromTildeTau α mu tildeTau x = vecSigmaClamp (α * (tildeTau + mu)) x := by rfl

/-- Relative `ℓ₂` proximal operator error `δ_p(x) = ‖p(x) - p̃(x)‖₂ / ‖p(x)‖₂`. -/
def proxRelError (pExact pApprox : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖pExact - pApprox‖ / ‖pExact‖

/-- Definitional unfolding of `proxRelError`. -/
theorem proxRelError_def (pExact pApprox : EuclideanSpace ℝ (Fin m)) :
    proxRelError pExact pApprox = ‖pExact - pApprox‖ / ‖pExact‖ := by rfl

/-- Relative objective function error `δ_f(x) = (f(x, p̃(x)) - f(x, p(x))) / f(x, p(x))`. -/
def objRelError (α : ℝ) (x pExact pApprox : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (proxObj α x pApprox - proxObj α x pExact) / proxObj α x pExact

/-- Definitional unfolding of `objRelError`. -/
theorem objRelError_def (α : ℝ) (x pExact pApprox : EuclideanSpace ℝ (Fin m)) :
    objRelError α x pExact pApprox =
      (proxObj α x pApprox - proxObj α x pExact) / proxObj α x pExact := by rfl

/-- Mean squared error `(1 / b) ∑ i, (yPred i - yTrue i)²`. -/
def batchMSE {b : ℕ} (yPred yTrue : Fin b → ℝ) : ℝ :=
  ((1 : ℝ) / (b : ℝ)) * ∑ i : Fin b, (yPred i - yTrue i) ^ 2

/-- Definitional unfolding of `batchMSE`. -/
theorem batchMSE_def {b : ℕ} (yPred yTrue : Fin b → ℝ) :
    batchMSE yPred yTrue = ((1 : ℝ) / (b : ℝ)) * ∑ i : Fin b, (yPred i - yTrue i) ^ 2 := by rfl

/-- Recursive divide-and-conquer loop of Algorithm 5 (`main.tex:652–690`, lines 7–23),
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

/-- Step equation of `algDivideConquerLoop`. -/
theorem algDivideConquerLoop_succ (α : ℝ) (pivot : (xs : List ℝ) → xs ≠ [] → ℝ)
    (fuel : ℕ) (xs : List ℝ) (lMax uMin nuTilde : ℝ) (nNuTilde : ℕ) :
    algDivideConquerLoop α pivot (fuel + 1) xs lMax uMin nuTilde nNuTilde =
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
            (nuTilde + nu + p * (nP : ℝ)) (nNuTilde + nNu + nP) := by rfl

/-- Threshold `τ` computed by the divide-and-conquer Algorithm 5. -/
def algDivideConquerTau (α : ℝ) (pivot : (xs : List ℝ) → xs ≠ [] → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  if l1Norm x ≤ α then 0
  else
    let xHat := (List.ofFn fun i : Fin m ↦ |x i|).filter fun v ↦ decide (v ≠ 0)
    algDivideConquerLoop α pivot (xHat.length + 1) xHat 0 0 0 0

/-- Definitional unfolding of `algDivideConquerTau`. -/
theorem algDivideConquerTau_def (α : ℝ) (pivot : (xs : List ℝ) → xs ≠ [] → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    algDivideConquerTau α pivot x =
      if l1Norm x ≤ α then 0
      else
        let xHat := (List.ofFn fun i : Fin m ↦ |x i|).filter fun v ↦ decide (v ≠ 0)
        algDivideConquerLoop α pivot (xHat.length + 1) xHat 0 0 0 0 := by rfl

/-- Output vector of the divide-and-conquer Algorithm 5. -/
def algDivideConquer (α : ℝ) (pivot : (xs : List ℝ) → xs ≠ [] → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  if l1Norm x ≤ α then 0
  else vecSigmaClamp (algDivideConquerTau α pivot x) x

/-- Definitional unfolding of `algDivideConquer`. -/
theorem algDivideConquer_def (α : ℝ) (pivot : (xs : List ℝ) → xs ≠ [] → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    algDivideConquer α pivot x =
      if l1Norm x ≤ α then 0 else vecSigmaClamp (algDivideConquerTau α pivot x) x := by rfl

end AlgorithmsAndPreproc

end Papers.arxiv_2408_11211
