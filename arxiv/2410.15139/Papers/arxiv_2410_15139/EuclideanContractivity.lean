module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Martyn, "The discrete charm of
   iterated function systems. A computer scientist's perspective on approximation of IFS
   invariant sets and measures", arXiv:2410.15139, https://arxiv.org/abs/2410.15139v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15139.GridAndAbsorbing
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Euclidean Contractivity, Subspace Descent, and Translation/Scaling Invariance

Formalization of Section 5.1 and Section 5.2 (`\label{sect_more_often}`, lines 340–505) of Tomasz
Martyn, *"The discrete charm of iterated function systems. A computer scientist's perspective on
approximation of IFS invariant sets and measures"*, `arXiv:2410.15139v1`:
1. Coordinate subspaces $V^{(k)}$ in Euclidean $\mathbb{R}^n$, lattice coordinate discretization
   (Lemma 5.1 / `\label{lem_6}`), cube lower distance bound (Lemma 5.2 / `\label{lem_7}`), and
   singleton minimal absorbing set for Euclidean contractions with $\lambda < 1/2$ fixed at a grid
   point (Theorem 5.3 / `\label{contr_half_thm}`).
2. Affine conjugation by translations $w + t$ and uniform scalings $\alpha w$ on arbitrary
   norm-induced $\mathbb{R}^n$, roundoff equivariance (Theorems 5.4 and 5.6), and minimal
   absorbing set / cardinality / component-count invariance (Corollaries 5.5 and 5.7).

## Main declarations

* `euclidBasis`, `coordSubspace`, `halfCubeDiam_euclid`: Euclidean basis, coordinate subspaces
  spanned by standard basis vectors, and the exact constant $\theta = \delta\sqrt{n}/2$.
* `mem_coordSubspace_of_dist_lt`, `dist_le_sqrt_pred_of_dist_lt`: Lemma 5.1.
* `dist_ge_of_mem_gridCube_coordSubspace`: Lemma 5.2.
* `periodicCore_roundoffMap_eq_singleton_of_lt_half`: Theorem 5.3.
* `translateMap`, `roundoffMap_translateMap`, `periodicCore_translateMap`,
  `ncard_periodicCore_translateMap`, `ncard_minimalAbsorbingComponents_translateMap`: Theorem 5.4
  and Corollary 5.5.
* `scaleMap`, `roundoffMap_scaleMap`, `periodicCore_scaleMap`, `ncard_periodicCore_scaleMap`,
  `ncard_minimalAbsorbingComponents_scaleMap`: Theorem 5.6 and Corollary 5.7.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_15139

open Filter Function Metric Set
open scoped NNReal Topology

/-! ### Section 5.1: Euclidean Lattice Lemmas and the $\lambda < 1/2$ Fixed-Center Theorem -/

section EuclideanContractivity

/-- The standard basis of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclidBasis (n : ℕ) : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

lemma euclidBasis_def (n : ℕ) :
    euclidBasis n = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := rfl

@[simp, grind =]
lemma euclidBasis_repr (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (euclidBasis n).repr x i = x i := by
  rw [euclidBasis_def, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

@[simp, grind =]
lemma euclidBasis_gridPoint (n : ℕ) (δ : ℝ) (m : Fin n → ℤ) (i : Fin n) :
    gridPoint (euclidBasis n) δ m i = δ * (m i : ℝ) := by
  rw [← euclidBasis_repr, repr_gridPoint]

lemma mem_gridCube_euclid_iff {n : ℕ} {δ : ℝ} {m : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ gridCube (euclidBasis n) δ m ↔
      ∀ i : Fin n, ((m i : ℝ) - 1 / 2) * δ ≤ x i ∧ x i < ((m i : ℝ) + 1 / 2) * δ := by
  simp only [mem_gridCube_iff, euclidBasis_repr]

/-- Upper bound $\mathrm{diam}_{d_E}(C_\delta(0)) \le \delta\sqrt{n}$ in
Euclidean $\mathbb{R}^n$. -/
lemma diam_gridCube_euclid_le (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Metric.diam (gridCube (euclidBasis n) δ 0) ≤ δ * Real.sqrt n := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  rw [mem_gridCube_euclid_iff] at hx hy
  have hsq : dist x y ^ 2 ≤ (δ * Real.sqrt n) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    calc ∑ i : Fin n, dist (x i) (y i) ^ 2
        ≤ ∑ _i : Fin n, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hxi := hx i
          have hyi := hy i
          simp only [Pi.zero_apply, Int.cast_zero, zero_sub, zero_add] at hxi hyi
          rw [Real.dist_eq, sq_abs]
          have hlo : -δ ≤ x i - y i := by linarith
          have hhi : x i - y i ≤ δ := by linarith
          nlinarith [sq_nonneg (δ - (x i - y i)), sq_nonneg (δ + (x i - y i))]
      _ = (n : ℝ) * δ ^ 2 := by simp
      _ = (δ * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Exact cube diameter $\mathrm{diam}_{d_E}(C_\delta(0)) = \delta\sqrt{n}$ in Euclidean
$\mathbb{R}^n$. -/
theorem diam_gridCube_euclid (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Metric.diam (gridCube (euclidBasis n) δ 0) = δ * Real.sqrt n := by
  refine le_antisymm (diam_gridCube_euclid_le n hδ) ?_
  cases n with
  | zero =>
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
    exact Metric.diam_nonneg
  | succ m =>
    let x₀ : EuclideanSpace ℝ (Fin (m + 1)) :=
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun _ ↦ (-1 / 2) * δ
    let y : ℕ → EuclideanSpace ℝ (Fin (m + 1)) := fun k ↦
      (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun _ ↦ (1 / 2 - 1 / ((k : ℝ) + 3)) * δ
    have hx₀ : x₀ ∈ gridCube (euclidBasis (m + 1)) δ 0 := by
      rw [mem_gridCube_euclid_iff]
      intro i
      simp only [x₀, Pi.zero_apply, Int.cast_zero, zero_sub, zero_add,
        WithLp.equiv_symm_apply]
      constructor <;> linarith
    have hy : ∀ k : ℕ, y k ∈ gridCube (euclidBasis (m + 1)) δ 0 := by
      intro k
      rw [mem_gridCube_euclid_iff]
      intro i
      simp only [y, Pi.zero_apply, Int.cast_zero, zero_sub, zero_add,
        WithLp.equiv_symm_apply]
      have hk1 : (0 : ℝ) < 1 / ((k : ℝ) + 3) := by positivity
      have hk2 : 1 / ((k : ℝ) + 3) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      constructor <;> nlinarith
    have hdist_le : ∀ k : ℕ, (1 - 1 / ((k : ℝ) + 3)) * (δ * Real.sqrt (m + 1 : ℕ)) ≤
        Metric.diam (gridCube (euclidBasis (m + 1)) δ 0) := by
      intro k
      have hc : (0 : ℝ) ≤ 1 - 1 / ((k : ℝ) + 3) := by
        have : 1 / ((k : ℝ) + 3) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      have hsq : dist x₀ (y k) = (1 - 1 / ((k : ℝ) + 3)) * (δ * Real.sqrt (m + 1 : ℕ)) := by
        have hsq' : dist x₀ (y k) ^ 2 =
            ((1 - 1 / ((k : ℝ) + 3)) * (δ * Real.sqrt (m + 1 : ℕ))) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq]
          have hterm : ∀ i : Fin (m + 1),
              dist (x₀ i) (y k i) ^ 2 = ((1 - 1 / ((k : ℝ) + 3)) * δ) ^ 2 := by
            intro i
            simp only [x₀, y, WithLp.equiv_symm_apply, Real.dist_eq, sq_abs]
            ring
          simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg (m + 1))]
          push_cast
          ring
        exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq'
      rw [← hsq]
      exact Metric.dist_le_diam_of_mem (isBounded_gridCube (euclidBasis (m + 1)) δ 0) hx₀ (hy k)
    have htend : Tendsto
        (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 3)) * (δ * Real.sqrt (m + 1 : ℕ)))
        atTop (𝓝 ((1 - 0) * (δ * Real.sqrt (m + 1 : ℕ)))) := by
      have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
      exact (tendsto_const_nhds.sub ht).mul_const (δ * Real.sqrt (m + 1 : ℕ))
    rw [sub_zero, one_mul] at htend
    exact le_of_tendsto htend (Eventually.of_forall hdist_le)

/-- Exact Euclidean half-cube diameter $\theta = \delta\sqrt{n}/2$. -/
theorem halfCubeDiam_euclid (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    halfCubeDiam (euclidBasis n) δ = δ * Real.sqrt n / 2 := by
  rw [halfCubeDiam_def, diam_gridCube_euclid n hδ]

/-- Coordinate linear subspace $V^{(|I|)} = \mathrm{span}_{\mathbb{R}}\{e_i : i \in I\}$ of
Euclidean $\mathbb{R}^n$ spanned by the standard basis vectors indexed by `I`. -/
noncomputable def coordSubspace (n : ℕ) (I : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ
    (Set.image (fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ i) (I : Set (Fin n)))

lemma coordSubspace_def (n : ℕ) (I : Finset (Fin n)) :
    coordSubspace n I =
      Submodule.span ℝ
        (Set.image (fun i ↦ EuclideanSpace.basisFun (Fin n) ℝ i) (I : Set (Fin n))) :=
  rfl

@[simp, grind =]
lemma mem_coordSubspace_iff {n : ℕ} {I : Finset (Fin n)} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ coordSubspace n I ↔ ∀ i : Fin n, i ∉ I → v i = 0 := by
  constructor
  · intro hv
    refine Submodule.span_induction ?_ (by intro i _; simp)
      (fun x y _ _ hx hy i hi ↦ by simp [hx i hi, hy i hi])
      (fun a x _ hx i hi ↦ by simp [hx i hi]) hv
    rintro _ ⟨j, hj, rfl⟩ i hi
    dsimp only
    rw [EuclideanSpace.basisFun_apply]
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hij]
  · intro hv
    have hv_eq : v = ∑ i ∈ I, v i • EuclideanSpace.basisFun (Fin n) ℝ i := by
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.basisFun_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hj
      · rfl
      · exact hv j hj
    rw [hv_eq]
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨i, hi, rfl⟩

/-- Helper: integer squared coordinate sum of lattice difference `m₁ - m₂` strictly below `k`. -/
private lemma lattice_diff_sq_sum_lt {n k : ℕ} {δ : ℝ} (hδ : 0 < δ) (m₁ m₂ : Fin n → ℤ)
    (hdist : dist (gridPoint (euclidBasis n) δ m₁) (gridPoint (euclidBasis n) δ m₂) <
      δ * Real.sqrt k) :
    (∑ i : Fin n, (m₁ i - m₂ i).natAbs ^ 2) < k := by
  let S : ℕ := ∑ i : Fin n, (m₁ i - m₂ i).natAbs ^ 2
  have hdist_sq : dist (gridPoint (euclidBasis n) δ m₁) (gridPoint (euclidBasis n) δ m₂) ^ 2 =
      δ ^ 2 * (S : ℝ) := by
    rw [EuclideanSpace.dist_sq_eq]
    have hterm : ∀ i : Fin n,
        dist (gridPoint (euclidBasis n) δ m₁ i) (gridPoint (euclidBasis n) δ m₂ i) ^ 2 =
          δ ^ 2 * ((m₁ i - m₂ i).natAbs ^ 2 : ℝ) := by
      intro i
      rw [euclidBasis_gridPoint, euclidBasis_gridPoint, Real.dist_eq, sq_abs,
        ← mul_sub, mul_pow, ← Int.cast_sub]
      congr 1
      rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
    simp_rw [hterm, ← Finset.mul_sum, S]
    push_cast
    rfl
  have hsq_lt : dist (gridPoint (euclidBasis n) δ m₁) (gridPoint (euclidBasis n) δ m₂) ^ 2 <
      (δ * Real.sqrt k) ^ 2 :=
    pow_lt_pow_left₀ hdist dist_nonneg two_ne_zero
  rw [hdist_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)] at hsq_lt
  have hlt_real : (S : ℝ) < (k : ℝ) := (mul_lt_mul_iff_right₀ (sq_pos_of_pos hδ)).mp hsq_lt
  exact_mod_cast hlt_real

/-- Lemma 5.1 (`\label{lem_6}`, Euclidean norm bound): if $\tilde{x}, \tilde{o} \in
\mathcal{D}^n(\delta)$ satisfy $d_E(\tilde{x}, \tilde{o}) < \delta\sqrt{k}$ with $0 < k \le n$,
then $d_E(\tilde{x}, \tilde{o}) \le \delta\sqrt{k - 1}$. -/
theorem dist_le_sqrt_pred_of_dist_lt {n k : ℕ} (hk0 : 0 < k) {δ : ℝ} (hδ : 0 < δ)
    {x_tilde o_tilde : EuclideanSpace ℝ (Fin n)}
    (hx : x_tilde ∈ discretizationLattice (euclidBasis n) δ)
    (ho : o_tilde ∈ discretizationLattice (euclidBasis n) δ)
    (hdist : dist x_tilde o_tilde < δ * Real.sqrt k) :
    dist x_tilde o_tilde ≤ δ * Real.sqrt (k - 1 : ℕ) := by
  rcases hx with ⟨m₁, rfl⟩
  rcases ho with ⟨m₂, rfl⟩
  let S : ℕ := ∑ i : Fin n, (m₁ i - m₂ i).natAbs ^ 2
  have hS_lt : S < k := lattice_diff_sq_sum_lt hδ m₁ m₂ hdist
  have hS_le : S ≤ k - 1 := Nat.le_pred_of_lt hS_lt
  have hdist_sq : dist (gridPoint (euclidBasis n) δ m₁) (gridPoint (euclidBasis n) δ m₂) ^ 2 =
      δ ^ 2 * (S : ℝ) := by
    rw [EuclideanSpace.dist_sq_eq]
    have hterm : ∀ i : Fin n,
        dist (gridPoint (euclidBasis n) δ m₁ i) (gridPoint (euclidBasis n) δ m₂ i) ^ 2 =
          δ ^ 2 * ((m₁ i - m₂ i).natAbs ^ 2 : ℝ) := by
      intro i
      rw [euclidBasis_gridPoint, euclidBasis_gridPoint, Real.dist_eq, sq_abs,
        ← mul_sub, mul_pow, ← Int.cast_sub]
      congr 1
      rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast]
    simp_rw [hterm, ← Finset.mul_sum, S]
    push_cast
    rfl
  have hle_sq : dist (gridPoint (euclidBasis n) δ m₁) (gridPoint (euclidBasis n) δ m₂) ^ 2 ≤
      (δ * Real.sqrt (k - 1 : ℕ)) ^ 2 := by
    rw [hdist_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (k - 1))]
    have hS_real : (S : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hS_le
    exact mul_le_mul_of_nonneg_left hS_real (sq_nonneg δ)
  have _ := hk0
  exact le_of_sq_le_sq hle_sq (by positivity)

/-- Lemma 5.1 (`\label{lem_6}`, affine subspace containment): if $\tilde{x}, \tilde{o} \in
\mathcal{D}^n(\delta)$ satisfy $d_E(\tilde{x}, \tilde{o}) < \delta\sqrt{k}$ with $0 < k \le n$,
then $\tilde{x}$ belongs to an affine coordinate subspace $\tilde{o} + V^{(k - 1)}$ spanned by
$k - 1$ distinct standard basis vectors. -/
theorem mem_coordSubspace_of_dist_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {x_tilde o_tilde : EuclideanSpace ℝ (Fin n)}
    (hx : x_tilde ∈ discretizationLattice (euclidBasis n) δ)
    (ho : o_tilde ∈ discretizationLattice (euclidBasis n) δ)
    (hdist : dist x_tilde o_tilde < δ * Real.sqrt k) :
    ∃ I : Finset (Fin n), I.card = k - 1 ∧ x_tilde - o_tilde ∈ coordSubspace n I := by
  rcases hx with ⟨m₁, rfl⟩
  rcases ho with ⟨m₂, rfl⟩
  let S : ℕ := ∑ i : Fin n, (m₁ i - m₂ i).natAbs ^ 2
  let J : Finset (Fin n) := Finset.univ.filter fun i ↦ m₁ i - m₂ i ≠ 0
  have hS_lt : S < k := lattice_diff_sq_sum_lt hδ m₁ m₂ hdist
  have hJ_le : J.card ≤ S := by
    calc J.card
        = ∑ _i ∈ J, 1 := by simp
      _ ≤ ∑ i ∈ J, (m₁ i - m₂ i).natAbs ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hne : m₁ i - m₂ i ≠ 0 := (Finset.mem_filter.mp hi).2
          have hpos : 0 < (m₁ i - m₂ i).natAbs := Int.natAbs_pos.mpr hne
          exact Nat.one_le_pow 2 _ hpos
      _ ≤ S := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hJ_le_pred : J.card ≤ k - 1 := by omega
  have hpred_le_n : k - 1 ≤ Fintype.card (Fin n) := by simp; omega
  obtain ⟨I, hJI, hIcard⟩ := Finset.exists_superset_card_eq hJ_le_pred hpred_le_n
  refine ⟨I, hIcard, mem_coordSubspace_iff.mpr fun i hi ↦ ?_⟩
  have hiJ : i ∉ J := fun h ↦ hi (hJI h)
  have heq : m₁ i - m₂ i = 0 := by
    simpa only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hiJ
  simp [PiLp.sub_apply, euclidBasis_gridPoint, ← mul_sub, ← Int.cast_sub, heq]

/-- Lemma 5.2: if $\tilde{x} = \delta m \in \mathcal{D}^n(\delta)$ satisfies
$\tilde{x} \in \tilde{o} + V^{(k)}$ where $V^{(k)}$ is spanned by `k` standard basis vectors,
then every $x \in C_\delta(m)$ satisfies $d_E(x, \tilde{o}) \ge d_E(\tilde{x}, \tilde{o}) -
\delta\sqrt{k}/2$. -/
theorem dist_ge_of_mem_gridCube_coordSubspace {n k : ℕ} {I : Finset (Fin n)} (hI : I.card = k)
    {δ : ℝ} (hδ : 0 < δ) {m : Fin n → ℤ} {o_tilde : EuclideanSpace ℝ (Fin n)}
    (hsub : gridPoint (euclidBasis n) δ m - o_tilde ∈ coordSubspace n I)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ gridCube (euclidBasis n) δ m) :
    dist x o_tilde ≥ dist (gridPoint (euclidBasis n) δ m) o_tilde - δ * Real.sqrt k / 2 := by
  let x' : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if i ∈ I then x i else o_tilde i
  have hsub_coord := mem_coordSubspace_iff.mp hsub
  have hx' : ∀ i : Fin n, x' i = if i ∈ I then x i else o_tilde i := fun i ↦ rfl
  have hproj_dist : dist x' (gridPoint (euclidBasis n) δ m) ≤ δ * Real.sqrt k / 2 := by
    have hsq : dist x' (gridPoint (euclidBasis n) δ m) ^ 2 ≤ (δ * Real.sqrt k / 2) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      have hsplit : ∑ i : Fin n, dist (x' i) (gridPoint (euclidBasis n) δ m i) ^ 2 =
          ∑ i ∈ I, dist (x i) (gridPoint (euclidBasis n) δ m i) ^ 2 +
          ∑ i ∈ Finset.univ \ I, dist (o_tilde i) (gridPoint (euclidBasis n) δ m i) ^ 2 := by
        rw [← Finset.sum_sdiff (Finset.subset_univ I), add_comm]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hx' i]
          simp only [hi, ↓reduceIte]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi' : i ∉ I := (Finset.mem_sdiff.mp hi).2
          rw [hx' i]
          simp only [hi', ↓reduceIte]
      have hzero : ∑ i ∈ Finset.univ \ I, dist (o_tilde i) (gridPoint (euclidBasis n) δ m i) ^ 2 =
          0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiI : i ∉ I := (Finset.mem_sdiff.mp hi).2
        have hdiff0 := hsub_coord i hiI
        simp only [PiLp.sub_apply, sub_eq_zero] at hdiff0
        rw [hdiff0, dist_self, sq_eq_zero_iff]
      rw [hsplit, hzero, add_zero]
      have hcube := mem_gridCube_euclid_iff.mp hx
      calc ∑ i ∈ I, dist (x i) (gridPoint (euclidBasis n) δ m i) ^ 2
          ≤ ∑ _i ∈ I, (δ / 2) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hxi := hcube i
            rw [Real.dist_eq, sq_abs, euclidBasis_gridPoint]
            have hlo : -(δ / 2) ≤ x i - δ * (m i : ℝ) := by linarith [hxi.1]
            have hhi : x i - δ * (m i : ℝ) ≤ δ / 2 := by linarith [hxi.2]
            nlinarith [sq_nonneg (δ / 2 - (x i - δ * (m i : ℝ))),
              sq_nonneg (δ / 2 + (x i - δ * (m i : ℝ)))]
        _ = (k : ℝ) * (δ / 2) ^ 2 := by simp [hI]
        _ = (δ * Real.sqrt k / 2) ^ 2 := by
            simp only [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
            ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hx'_o : dist x' o_tilde ≤ dist x o_tilde := by
    have hsq : dist x' o_tilde ^ 2 ≤ dist x o_tilde ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hx' i]
      split_ifs with hi
      · exact le_rfl
      · simp
    exact le_of_sq_le_sq hsq dist_nonneg
  have htri : dist (gridPoint (euclidBasis n) δ m) o_tilde ≤
      dist (gridPoint (euclidBasis n) δ m) x' + dist x' o_tilde :=
    dist_triangle _ _ _
  rw [dist_comm (gridPoint (euclidBasis n) δ m) x'] at htri
  linarith

/-- Theorem 5.3: if $w : \mathbb{R}^n \to \mathbb{R}^n$ is a
contraction with respect to the Euclidean metric with contractivity factor $\lambda < 1/2$ and
fixed point $x_f = \tilde{o} \in \mathcal{D}^n(\delta)$, then its $\delta$-roundoff has minimal
absorbing set $\mathcal{M}[\tilde{w}] = \{\tilde{o}\}$. -/
theorem periodicCore_roundoffMap_eq_singleton_of_lt_half {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {r : ℝ≥0} (hr : (r : ℝ) < 1 / 2)
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : ContractingWith r w)
    {o_tilde : EuclideanSpace ℝ (Fin n)} (ho : o_tilde ∈ discretizationLattice (euclidBasis n) δ)
    (hfix : w o_tilde = o_tilde) :
    periodicCore (roundoffMap (euclidBasis n) δ w) (discretizationLattice (euclidBasis n) δ) =
      {o_tilde} := by
  let b := euclidBasis n
  let M : Set (EuclideanSpace ℝ (Fin n)) :=
    periodicCore (roundoffMap b δ w) (discretizationLattice b δ)
  have ho_mem : o_tilde ∈ M := by
    refine ⟨ho, 1, Nat.zero_lt_one, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_one, roundoffMap_def, hfix,
      roundoff_eq_self_of_mem_lattice b hδ ho]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr ho_mem)
  cases n with
  | zero => exact Set.mem_singleton_iff.mpr (Subsingleton.elim x o_tilde)
  | succ m =>
    let N := m + 1
    have hdesc : ∀ d : ℕ, d ≤ m →
        ∀ z ∈ M, dist z o_tilde < δ * Real.sqrt ((N - d : ℕ) : ℝ) := by
      intro d
      induction d with
      | zero =>
        intro _ z hz
        rw [Nat.sub_zero]
        have hsub : M ⊆ Metric.closedBall o_tilde (halfCubeDiam b δ / (1 - (r : ℝ))) ∩
            discretizationLattice b δ :=
          periodicCore_contraction_subset b hδ hw hfix
        have hz_ball : dist z o_tilde ≤ halfCubeDiam b δ / (1 - (r : ℝ)) :=
          Metric.mem_closedBall.mp (hsub hz).1
        rw [halfCubeDiam_euclid N hδ] at hz_ball
        have hhalf_lt : (1 / 2 : ℝ) < 1 - (r : ℝ) := by linarith
        have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hnum_pos : 0 < δ * Real.sqrt (N : ℝ) / 2 := by positivity
        have hlt :
            (δ * Real.sqrt (N : ℝ) / 2) / (1 - (r : ℝ)) <
              (δ * Real.sqrt (N : ℝ) / 2) / (1 / 2) :=
          div_lt_div_of_pos_left hnum_pos (by norm_num) hhalf_lt
        have heq : (δ * Real.sqrt (N : ℝ) / 2) / (1 / 2 : ℝ) = δ * Real.sqrt (N : ℝ) := by ring
        linarith
      | succ d ih =>
        intro hd z hz
        let k : ℕ := N - d
        have hk0 : 0 < k := by dsimp only [k]; omega
        have hk_ge_two : 2 ≤ k := by dsimp only [k]; omega
        have hkn : k ≤ N := Nat.sub_le N d
        have hih : ∀ z ∈ M, dist z o_tilde < δ * Real.sqrt (k : ℝ) := ih (Nat.le_of_succ_le hd)
        have hm_img : roundoffMap b δ w '' M = M :=
          image_periodicCore (mapsTo_roundoffMap_lattice b δ w)
        obtain ⟨y, hyM, hyz⟩ := hm_img.symm ▸ hz
        have hy_le : dist y o_tilde ≤ δ * Real.sqrt ((k - 1 : ℕ) : ℝ) :=
          dist_le_sqrt_pred_of_dist_lt hk0 hδ hyM.1 ho (hih y hyM)
        obtain ⟨I, hIcard, hsubI⟩ := mem_coordSubspace_of_dist_lt hk0 hkn hδ hz.1 ho (hih z hz)
        obtain ⟨mz, hmz⟩ := hz.1
        have hw_mem : w y ∈ gridCube b δ mz := by
          rw [← roundoff_eq_gridPoint_iff b hδ (w y) mz, hmz]
          exact hyz
        have hsubI' : gridPoint b δ mz - o_tilde ∈ coordSubspace N I := hmz ▸ hsubI
        have hge := dist_ge_of_mem_gridCube_coordSubspace hIcard hδ hsubI' hw_mem
        have hwy_lt : dist (w y) o_tilde < δ * Real.sqrt ((k - 1 : ℕ) : ℝ) / 2 := by
          have hk1_nat : 0 < k - 1 := by omega
          have hk1_pos : (0 : ℝ) < Real.sqrt ((k - 1 : ℕ) : ℝ) := by
            refine Real.sqrt_pos.mpr ?_
            exact_mod_cast hk1_nat
          have h1 : dist (w y) o_tilde ≤ (r : ℝ) * dist y o_tilde := by
            simpa only [hfix] using hw.2.dist_le_mul y o_tilde
          have h2 : (r : ℝ) * dist y o_tilde ≤ (r : ℝ) * (δ * Real.sqrt ((k - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hy_le r.coe_nonneg
          have h3 :
              (r : ℝ) * (δ * Real.sqrt ((k - 1 : ℕ) : ℝ)) <
                (1 / 2 : ℝ) * (δ * Real.sqrt ((k - 1 : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_right hr (by positivity)
          linarith
        have htarget : N - (d + 1) = k - 1 := by dsimp only [k]; omega
        rw [htarget, ← hmz]
        linarith
    have hlt1 : dist x o_tilde < δ * Real.sqrt ((1 : ℕ) : ℝ) := by
      have h1 : N - m = 1 := by omega
      simpa only [h1] using hdesc m le_rfl x hx
    have hle0 : dist x o_tilde ≤ δ * Real.sqrt ((0 : ℕ) : ℝ) :=
      dist_le_sqrt_pred_of_dist_lt Nat.zero_lt_one hδ hx.1 ho hlt1
    simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero] at hle0
    exact Set.mem_singleton_iff.mpr (dist_le_zero.mp hle0)

end EuclideanContractivity

/-! ### Section 5.2: Translation and Scaling Invariance of Minimal Absorbing Sets -/

section TranslationAndScaling

/-- Translated self-map $(w + t)(x) := w(x - t) + t$ (Eq. `\eqref{map_trans}`). -/
def translateMap {E : Type*} [AddGroup E] (t : E) (w : E → E) (x : E) : E :=
  w (x - t) + t

lemma translateMap_def {E : Type*} [AddGroup E] (t : E) (w : E → E) (x : E) :
    translateMap t w x = w (x - t) + t := rfl

@[simp, grind =]
lemma translateMap_apply {E : Type*} [AddGroup E] (t : E) (w : E → E) (x : E) :
    translateMap t w x = w (x - t) + t := rfl

lemma translateMap_add_self {E : Type*} [AddCommGroup E] (t : E) (w : E → E) (x : E) :
    translateMap t w (x + t) = w x + t := by
  simp [translateMap]

lemma translateMap_sub_self {E : Type*} [AddCommGroup E] (t : E) (w : E → E) (x : E) :
    translateMap (-t) w (x - t) = w x - t := by
  simp [translateMap, sub_eq_add_neg]

lemma contractingWith_translateMap {E : Type*} [NormedAddCommGroup E] (t : E) {r : ℝ≥0}
    {w : E → E} (hw : ContractingWith r w) : ContractingWith r (translateMap t w) := by
  refine ⟨hw.1, fun x y ↦ ?_⟩
  simpa only [translateMap, edist_add_right, edist_sub_right] using hw.2 (x - t) (y - t)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformly scaled self-map $(\alpha w)(x) := \alpha w(x / \alpha)$ for $\alpha \in \mathbb{R}$
(Eq. `\eqref{map_scale}`). -/
noncomputable def scaleMap (α : ℝ) (w : E → E) (x : E) : E :=
  α • w (α⁻¹ • x)

lemma scaleMap_def (α : ℝ) (w : E → E) (x : E) :
    scaleMap α w x = α • w (α⁻¹ • x) := rfl

@[simp, grind =]
lemma scaleMap_apply (α : ℝ) (w : E → E) (x : E) :
    scaleMap α w x = α • w (α⁻¹ • x) := rfl

lemma scaleMap_smul {α : ℝ} (hα : α ≠ 0) (w : E → E) (x : E) :
    scaleMap α w (α • x) = α • w x := by
  simp [scaleMap, inv_smul_smul₀ hα]

lemma contractingWith_scaleMap {α : ℝ} (hα : α ≠ 0) {r : ℝ≥0} {w : E → E}
    (hw : ContractingWith r w) : ContractingWith r (scaleMap α w) := by
  refine ⟨hw.1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  calc dist (scaleMap α w x) (scaleMap α w y)
      = |α| * dist (w (α⁻¹ • x)) (w (α⁻¹ • y)) := by
          simp only [scaleMap, dist_smul₀, Real.norm_eq_abs]
    _ ≤ |α| * ((r : ℝ) * dist (α⁻¹ • x) (α⁻¹ • y)) :=
          mul_le_mul_of_nonneg_left (hw.2.dist_le_mul _ _) (abs_nonneg α)
    _ = |α| * ((r : ℝ) * (|α|⁻¹ * dist x y)) := by
          simp only [dist_smul₀, Real.norm_eq_abs, abs_inv]
    _ = (r : ℝ) * dist x y := by
          calc |α| * ((r : ℝ) * (|α|⁻¹ * dist x y))
              = (r : ℝ) * ((|α| * |α|⁻¹) * dist x y) := by ring
            _ = (r : ℝ) * dist x y := by rw [mul_inv_cancel₀ (abs_ne_zero.mpr hα), one_mul]

/-- Theorem 5.4: for every $m \in \mathbb{Z}^n$ and $x \in \mathbb{R}^n$,
$(\widetilde{w + \delta m})(\tilde{x} + \delta m) = \tilde{w}(\tilde{x}) + \delta m$. -/
theorem roundoffMap_translateMap (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (w : E → E) (m : Fin n → ℤ) (x : E) :
    roundoffMap b δ (translateMap (gridPoint b δ m) w) (roundoff b δ x + gridPoint b δ m) =
      roundoffMap b δ w (roundoff b δ x) + gridPoint b δ m := by
  rw [roundoffMap_def, roundoffMap_def, translateMap_add_self, roundoff_add_gridPoint b hδ]

/-- Roundoff conjugation of `translateMap` on `discretizationLattice b δ`. -/
lemma roundoffMap_translateMap_add (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (w : E → E) (m : Fin n → ℤ) (x : E) :
    roundoffMap b δ (translateMap (gridPoint b δ m) w) (x + gridPoint b δ m) =
      roundoffMap b δ w x + gridPoint b δ m := by
  rw [roundoffMap_def, roundoffMap_def, translateMap_add_self, roundoff_add_gridPoint b hδ]

/-- General equivalence conjugation preserves `periodicCore`. -/
private lemma periodicCore_conj_equiv {α β : Type*} (e : α ≃ β) {f : α → α} {g : β → β}
    {C : Set α} {D : Set β} (hCD : e '' C = D) (hconj : ∀ x : α, g (e x) = e (f x)) :
    periodicCore g D = e '' periodicCore f C := by
  have hiter : ∀ k : ℕ, ∀ x : α, g^[k] (e x) = e (f^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [iterate_succ_apply', iterate_succ_apply', ih x, hconj]
  ext y
  simp only [mem_periodicCore_iff, mem_image]
  constructor
  · rintro ⟨hyD, k, hk0, hky⟩
    obtain ⟨x, hxC, rfl⟩ := hCD ▸ hyD
    refine ⟨x, ⟨hxC, k, hk0, ?_⟩, rfl⟩
    exact e.injective (by rw [← hiter k x]; exact hky.eq)
  · rintro ⟨x, ⟨hxC, k, hk0, hkx⟩, rfl⟩
    refine ⟨hCD ▸ ⟨x, hxC, rfl⟩, k, hk0, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter k x, hkx.eq]

/-- General equivalence conjugation preserves `HasMinimalAbsorbingSet` and component count. -/
private lemma minimalAbsorbing_conj_equiv {α β : Type*} (e : α ≃ β) {f : α → α} {g : β → β}
    {C : Set α} {D : Set β} (hCD : e '' C = D) (hconj : ∀ x : α, g (e x) = e (f x)) :
    (HasMinimalAbsorbingSet f C ↔ HasMinimalAbsorbingSet g D) ∧
      (minimalAbsorbingComponents g D).ncard = (minimalAbsorbingComponents f C).ncard := by
  have hiter : ∀ k : ℕ, ∀ x : α, g^[k] (e x) = e (f^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [iterate_succ_apply', iterate_succ_apply', ih x, hconj]
  have hcore := periodicCore_conj_equiv e hCD hconj
  have hmap_iff : MapsTo f C C ↔ MapsTo g D D := by
    rw [← hCD]
    constructor
    · rintro hf _ ⟨x, hx, rfl⟩; rw [hconj]; exact ⟨f x, hf hx, rfl⟩
    · rintro hg x hx
      obtain ⟨y, hy, hy_eq⟩ := hg ⟨x, hx, rfl⟩
      rw [hconj] at hy_eq
      exact (e.injective hy_eq) ▸ hy
  have hmin : HasMinimalAbsorbingSet f C ↔ HasMinimalAbsorbingSet g D := by
    simp only [hasMinimalAbsorbingSet_iff, isAbsorbingSet_iff, hcore]
    constructor
    · rintro ⟨⟨x₀, hx₀⟩, hf, hsub, hlim⟩
      refine ⟨⟨e x₀, hCD ▸ ⟨x₀, hx₀, rfl⟩⟩, hmap_iff.mp hf, ?_, fun y hy ↦ ?_⟩
      · rw [← hCD]; exact image_mono hsub
      · obtain ⟨x, hx, rfl⟩ := hCD ▸ hy
        obtain ⟨N, hN⟩ := hlim x hx
        exact ⟨N, fun i hi ↦ ⟨f^[i] x, hN i hi, (hiter i x).symm⟩⟩
    · rintro ⟨⟨y₀, hy₀⟩, hg, hsub, hlim⟩
      obtain ⟨x₀, hx₀, rfl⟩ := hCD ▸ hy₀
      refine ⟨⟨x₀, hx₀⟩, hmap_iff.mpr hg, ?_, fun x hx ↦ ?_⟩
      · intro z hz
        have hw' : e z ∈ e '' C := hCD ▸ hsub ⟨z, hz, rfl⟩
        obtain ⟨u, hu, hu_eq⟩ := hw'
        exact (e.injective hu_eq) ▸ hu
      · obtain ⟨N, hN⟩ := hlim (e x) (hCD ▸ ⟨x, hx, rfl⟩)
        refine ⟨N, fun i hi ↦ ?_⟩
        obtain ⟨u, hu, hu_eq⟩ := hN i hi
        rw [hiter i x] at hu_eq
        exact (e.injective hu_eq) ▸ hu
  have horb : ∀ x₁ x₂ : α, OrbRel g (e x₁) (e x₂) ↔ OrbRel f x₁ x₂ := by
    intro x₁ x₂
    simp only [orbRel_def, hiter]
    constructor
    · rintro ⟨j, k, h⟩; exact ⟨j, k, e.injective h⟩
    · rintro ⟨j, k, h⟩; exact ⟨j, k, congrArg e h⟩
  have hcomp_img : minimalAbsorbingComponents g D =
      (fun K : Set α ↦ e '' K) '' minimalAbsorbingComponents f C := by
    ext K
    simp only [minimalAbsorbingComponents_def, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hcore ▸ hy
      refine ⟨{z ∈ periodicCore f C | OrbRel f x z}, ⟨x, hx, rfl⟩, ?_⟩
      ext z
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨hw, hrel⟩, rfl⟩
        exact ⟨hcore ▸ ⟨w, hw, rfl⟩, (horb x w).mpr hrel⟩
      · rintro ⟨hz, hrel⟩
        obtain ⟨w, hw, rfl⟩ := hcore ▸ hz
        exact ⟨w, ⟨hw, (horb x w).mp hrel⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨e x, hcore ▸ ⟨x, hx, rfl⟩, ?_⟩
      ext z
      simp only [mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨hw, hrel⟩, rfl⟩
        exact ⟨hcore ▸ ⟨w, hw, rfl⟩, (horb x w).mpr hrel⟩
      · rintro ⟨hz, hrel⟩
        obtain ⟨w, hw, rfl⟩ := hcore ▸ hz
        exact ⟨w, ⟨hw, (horb x w).mp hrel⟩, rfl⟩
  have hinj : Function.Injective (fun K : Set α ↦ e '' K) := Set.image_injective.mpr e.injective
  rw [hcomp_img, Set.ncard_image_of_injective _ hinj]
  exact ⟨hmin, rfl⟩

/-- Translation equivariance of the discretization lattice. -/
lemma image_add_discretizationLattice (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) (m : Fin n → ℤ) :
    (fun x ↦ x + gridPoint b δ m) '' discretizationLattice b δ = discretizationLattice b δ := by
  ext y
  simp only [mem_image, mem_discretizationLattice_iff]
  constructor
  · rintro ⟨x, ⟨k, rfl⟩, rfl⟩; exact ⟨k + m, gridPoint_add b δ k m⟩
  · rintro ⟨k, rfl⟩; exact ⟨gridPoint b δ (k - m), ⟨k - m, rfl⟩, by
      rw [← gridPoint_add, sub_add_cancel]⟩

/-- Corollary 5.5 (`\label{trans_minimum}`, set identity): for every $m \in \mathbb{Z}^n$,
$\mathcal{M}[\widetilde{w + \delta m}] = \mathcal{M}[\tilde{w}] + \delta m$. -/
theorem periodicCore_translateMap (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (w : E → E) (m : Fin n → ℤ) :
    periodicCore (roundoffMap b δ (translateMap (gridPoint b δ m) w)) (discretizationLattice b δ) =
      (fun x ↦ x + gridPoint b δ m) ''
        periodicCore (roundoffMap b δ w) (discretizationLattice b δ) :=
  periodicCore_conj_equiv (Equiv.addRight (gridPoint b δ m))
    (image_add_discretizationLattice b δ m) (roundoffMap_translateMap_add b hδ w m)

/-- Corollary 5.5 (existence, cardinality, and component-count invariance under lattice
translation). -/
theorem ncard_periodicCore_translateMap (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (w : E → E) (m : Fin n → ℤ) :
    (periodicCore (roundoffMap b δ (translateMap (gridPoint b δ m) w))
        (discretizationLattice b δ)).ncard =
      (periodicCore (roundoffMap b δ w) (discretizationLattice b δ)).ncard := by
  rw [periodicCore_translateMap b hδ w m,
    Set.ncard_image_of_injective _ (add_left_injective (gridPoint b δ m))]

theorem hasMinimalAbsorbingSet_translateMap_iff (b : Module.Basis (Fin n) ℝ E) {δ : ℝ}
    (hδ : 0 < δ) (w : E → E) (m : Fin n → ℤ) :
    HasMinimalAbsorbingSet (roundoffMap b δ (translateMap (gridPoint b δ m) w))
        (discretizationLattice b δ) ↔
      HasMinimalAbsorbingSet (roundoffMap b δ w) (discretizationLattice b δ) :=
  (minimalAbsorbing_conj_equiv (Equiv.addRight (gridPoint b δ m))
    (image_add_discretizationLattice b δ m) (roundoffMap_translateMap_add b hδ w m)).1.symm

theorem ncard_minimalAbsorbingComponents_translateMap (b : Module.Basis (Fin n) ℝ E) {δ : ℝ}
    (hδ : 0 < δ) (w : E → E) (m : Fin n → ℤ) :
    (minimalAbsorbingComponents (roundoffMap b δ (translateMap (gridPoint b δ m) w))
        (discretizationLattice b δ)).ncard =
      (minimalAbsorbingComponents (roundoffMap b δ w) (discretizationLattice b δ)).ncard :=
  (minimalAbsorbing_conj_equiv (Equiv.addRight (gridPoint b δ m))
    (image_add_discretizationLattice b δ m) (roundoffMap_translateMap_add b hδ w m)).2

lemma roundoff_smul_eq (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (y : E) :
    (δ₂ / δ₁) • roundoff b δ₁ y = roundoff b δ₂ ((δ₂ / δ₁) • y) := by
  let α : ℝ := δ₂ / δ₁
  have hα : 0 < α := div_pos hδ₂ hδ₁
  let m : Fin n → ℤ := roundCoord b δ₁ y
  have hym : y ∈ gridCube b δ₁ m := mem_gridCube_roundCoord b hδ₁ y
  have hα_mul : α * δ₁ = δ₂ := div_mul_cancel₀ δ₂ hδ₁.ne'
  have hsmul_cube : α • y ∈ gridCube b δ₂ m := by
    rw [← hα_mul, gridCube_scale_eq b hα m]
    exact ⟨y, hym, rfl⟩
  have hround_lhs : α • roundoff b δ₁ y = gridPoint b δ₂ m := by
    rw [roundoff_def, gridPoint_smul_real, hα_mul]
  have hround_rhs : roundoff b δ₂ (α • y) = gridPoint b δ₂ m :=
    (roundoff_eq_gridPoint_iff b hδ₂ (α • y) m).mpr hsmul_cube
  exact hround_lhs.trans hround_rhs.symm

/-- Theorem 5.6: for $\delta_1, \delta_2 > 0$ and $\alpha = \delta_2 / \delta_1$,
$\widetilde{(\alpha w)}(\widetilde{\alpha x})_{\delta_2} =
\alpha \tilde{w}(\tilde{x})_{\delta_1}$. -/
theorem roundoffMap_scaleMap (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) (w : E → E) (x : E) :
    roundoffMap b δ₂ (scaleMap (δ₂ / δ₁) w) (roundoff b δ₂ ((δ₂ / δ₁) • x)) =
      (δ₂ / δ₁) • roundoffMap b δ₁ w (roundoff b δ₁ x) := by
  let α : ℝ := δ₂ / δ₁
  have hα : α ≠ 0 := (div_pos hδ₂ hδ₁).ne'
  rw [← roundoff_smul_eq b hδ₁ hδ₂ x, roundoffMap_def, scaleMap_smul hα w,
    ← roundoff_smul_eq b hδ₁ hδ₂ (w (roundoff b δ₁ x)), roundoffMap_def]

lemma roundoffMap_scaleMap_smul (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) (w : E → E) (x : E) :
    roundoffMap b δ₂ (scaleMap (δ₂ / δ₁) w) ((δ₂ / δ₁) • x) =
      (δ₂ / δ₁) • roundoffMap b δ₁ w x := by
  have hα : (δ₂ / δ₁) ≠ 0 := (div_pos hδ₂ hδ₁).ne'
  rw [roundoffMap_def, scaleMap_smul hα w, ← roundoff_smul_eq b hδ₁ hδ₂ (w x), roundoffMap_def]

lemma image_smul_discretizationLattice (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) :
    (fun x ↦ (δ₂ / δ₁) • x) '' discretizationLattice b δ₁ = discretizationLattice b δ₂ := by
  ext y
  simp only [mem_image, mem_discretizationLattice_iff]
  constructor
  · rintro ⟨x, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, by rw [gridPoint_smul_real, div_mul_cancel₀ _ hδ₁.ne']⟩
  · rintro ⟨m, rfl⟩
    exact ⟨gridPoint b δ₁ m, ⟨m, rfl⟩, by rw [gridPoint_smul_real, div_mul_cancel₀ _ hδ₁.ne']⟩

/-- Corollary 5.7 (`\label{scale_minimum}`, set identity): for $\delta_1, \delta_2 > 0$ and
$\alpha = \delta_2 / \delta_1$,
$\mathcal{M}[\widetilde{\alpha w}]_{\delta_2} = \alpha \mathcal{M}[\tilde{w}]_{\delta_1}$. -/
theorem periodicCore_scaleMap (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) (w : E → E) :
    periodicCore (roundoffMap b δ₂ (scaleMap (δ₂ / δ₁) w)) (discretizationLattice b δ₂) =
      (fun x ↦ (δ₂ / δ₁) • x) ''
        periodicCore (roundoffMap b δ₁ w) (discretizationLattice b δ₁) := by
  have hα : (δ₂ / δ₁) ≠ 0 := (div_pos hδ₂ hδ₁).ne'
  let e : E ≃ E := ⟨fun x ↦ (δ₂ / δ₁) • x, fun x ↦ (δ₂ / δ₁)⁻¹ • x,
    fun x ↦ inv_smul_smul₀ hα x, fun x ↦ smul_inv_smul₀ hα x⟩
  exact periodicCore_conj_equiv e (image_smul_discretizationLattice b hδ₁)
    (roundoffMap_scaleMap_smul b hδ₁ hδ₂ w)

/-- Corollary 5.7 (existence, cardinality, and component-count invariance under uniform
scaling). -/
theorem ncard_periodicCore_scaleMap (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) (w : E → E) :
    (periodicCore (roundoffMap b δ₂ (scaleMap (δ₂ / δ₁) w))
        (discretizationLattice b δ₂)).ncard =
      (periodicCore (roundoffMap b δ₁ w) (discretizationLattice b δ₁)).ncard := by
  have hα : (δ₂ / δ₁) ≠ 0 := (div_pos hδ₂ hδ₁).ne'
  rw [periodicCore_scaleMap b hδ₁ hδ₂ w,
    Set.ncard_image_of_injective _ (smul_right_injective E hα)]

theorem hasMinimalAbsorbingSet_scaleMap_iff (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (w : E → E) :
    HasMinimalAbsorbingSet (roundoffMap b δ₂ (scaleMap (δ₂ / δ₁) w))
        (discretizationLattice b δ₂) ↔
      HasMinimalAbsorbingSet (roundoffMap b δ₁ w) (discretizationLattice b δ₁) := by
  have hα : (δ₂ / δ₁) ≠ 0 := (div_pos hδ₂ hδ₁).ne'
  let e : E ≃ E := ⟨fun x ↦ (δ₂ / δ₁) • x, fun x ↦ (δ₂ / δ₁)⁻¹ • x,
    fun x ↦ inv_smul_smul₀ hα x, fun x ↦ smul_inv_smul₀ hα x⟩
  exact (minimalAbsorbing_conj_equiv e (image_smul_discretizationLattice b hδ₁)
    (roundoffMap_scaleMap_smul b hδ₁ hδ₂ w)).1.symm

theorem ncard_minimalAbsorbingComponents_scaleMap (b : Module.Basis (Fin n) ℝ E) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (w : E → E) :
    (minimalAbsorbingComponents (roundoffMap b δ₂ (scaleMap (δ₂ / δ₁) w))
        (discretizationLattice b δ₂)).ncard =
      (minimalAbsorbingComponents (roundoffMap b δ₁ w) (discretizationLattice b δ₁)).ncard := by
  have hα : (δ₂ / δ₁) ≠ 0 := (div_pos hδ₂ hδ₁).ne'
  let e : E ≃ E := ⟨fun x ↦ (δ₂ / δ₁) • x, fun x ↦ (δ₂ / δ₁)⁻¹ • x,
    fun x ↦ inv_smul_smul₀ hα x, fun x ↦ smul_inv_smul₀ hα x⟩
  exact (minimalAbsorbing_conj_equiv e (image_smul_discretizationLattice b hδ₁)
    (roundoffMap_scaleMap_smul b hδ₁ hδ₂ w)).2

end TranslationAndScaling

end Papers.arxiv_2410_15139
