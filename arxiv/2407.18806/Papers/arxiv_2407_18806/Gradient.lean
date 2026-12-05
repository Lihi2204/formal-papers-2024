module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce, "Exploiting Device Heterogeneity in Grant-Free
Random Access: A Data-Driven Approach", arXiv:2407.18806 (v1), https://arxiv.org/abs/2407.18806v1
(IEEE Transactions on Vehicular Technology, 2024, DOI: 10.1109/TVT.2024.3396825). Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2407_18806/README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.VectorFieldProj
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2407_18806.Model

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Stochastic Throughput Gradient, Unbiasedness, Stationary Points, and Algorithm 2

This file formalizes Section III.B of Alix Jeannerot, Malcolm Egan, and Jean-Marie Gorce,
*"Exploiting Device Heterogeneity in Grant-Free Random Access: A Data-Driven Approach"*
(`arXiv:2407.18806v1`).

We construct the per-device and network stochastic gradient estimators $g_n(\mathbf{A}; \mathbf{X})$
and $g(\mathbf{A}; \mathbf{X})$ (`\eqref{eq:gradient_as_sum}`), prove that they coincide with the
exact Euclidean gradients of the conditional per-device throughput $T_n(\mathbf{A}; \mathbf{X})$
and instantaneous network throughput $T^{\mathbf{X}}(\mathbf{A})$, establish that
$g(\mathbf{A}; \mathbf{X})$ is an unbiased estimator of the expected throughput gradient
$\nabla_{\mathbf{A}} T(\mathbf{A}; P) = \mathbb{E}_{\mathbf{X} \sim P}[g(\mathbf{A}; \mathbf{X})]$,
derive the closed-form gradient under independent Bernoulli activity, prove continuity and uniform
norm bounds on the feasible allocation simplex $\mathcal{H}$, characterize stationary points of
`\eqref{eq:opt_prob}` via the Bouligand tangent-cone projection
`Optimization.vectorFieldProj (allocSimplex N K)` and the first-order variational inequality, and
formalize the error-free projected stochastic gradient ascent recursion (`\label{alg:SGA_no_bias}`,
Algorithm 2).

## Main declarations

* `Papers.arxiv_2407_18806.otherTwoNoSelectProb`: Leave-two-out contention factor
  $\prod_{m \ne n, q} (1 - X_m A_{m,k})$ and product-splitting identities
  `otherNoSelectProb_eq_mul_otherTwoNoSelectProb` and
  `otherNoSelectProb_eq_sub_mul_otherTwoNoSelectProb`.
* `Papers.arxiv_2407_18806.deviceGradEst`: Per-device gradient estimator
  $g_n(\mathbf{A}; \mathbf{X}) \in \mathbb{R}^{N \times K}$ (lines 271–277 of `tvt.tex`).
* `Papers.arxiv_2407_18806.stochGradEst`: Total stochastic gradient estimator
  $g(\mathbf{A}; \mathbf{X}) = \sum_{n=1}^N g_n(\mathbf{A}; \mathbf{X})$
  (`\eqref{eq:gradient_as_sum}`) and coordinate formula `stochGradEst_apply`.
* `Papers.arxiv_2407_18806.hasGradientAt_deviceThroughput`,
  `Papers.arxiv_2407_18806.hasGradientAt_instThroughput`: Exact Euclidean gradient proofs for
  $T_n(\cdot; \mathbf{X})$ and $T^{\mathbf{X}}(\cdot)$.
* `Papers.arxiv_2407_18806.expectedGradientDist`, `Papers.arxiv_2407_18806.expectedGradient`:
  Expected throughput gradients $\mathbb{E}_{\mathbf{X} \sim P}[g(\mathbf{A}; \mathbf{X})]$ and
  $\mathbb{E}_{\mathbf{X} \sim \mathbf{p}}[g(\mathbf{A}; \mathbf{X})]$.
* `Papers.arxiv_2407_18806.hasGradientAt_expectedThroughputDist`,
  `Papers.arxiv_2407_18806.hasGradientAt_expectedThroughput`: Exact Euclidean gradient and
  unbiasedness theorems $\nabla_{\mathbf{A}} T(\mathbf{A}; \mathbf{p}) =
  \mathbb{E}_{\mathbf{X} \sim \mathbf{p}}[g(\mathbf{A}; \mathbf{X})]$.
* `Papers.arxiv_2407_18806.closedFormGradient`,
  `Papers.arxiv_2407_18806.hasGradientAt_closedFormThroughput`,
  `Papers.arxiv_2407_18806.expectedGradient_eq_closedFormGradient`: Multilinear closed-form
  gradient under independent Bernoulli activity.
* `Papers.arxiv_2407_18806.continuous_stochGradEst`,
  `Papers.arxiv_2407_18806.continuous_expectedGradient`,
  `Papers.arxiv_2407_18806.exists_norm_stochGradEst_bound_on_allocSimplex`: Continuity and uniform
  boundedness of the gradient estimator on $\mathcal{H}$.
* `Papers.arxiv_2407_18806.IsStationaryAllocDist`, `Papers.arxiv_2407_18806.IsStationaryAlloc`,
  `Papers.arxiv_2407_18806.isStationaryAllocDist_iff_variational`,
  `Papers.arxiv_2407_18806.isStationaryAllocDist_of_isMaxOn`,
  `Papers.arxiv_2407_18806.exists_isStationaryAlloc`: Stationary points of `\eqref{eq:opt_prob}`,
  variational inequality characterization, and first-order optimality of global maximizers.
* `Papers.arxiv_2407_18806.sgaUnweightedStep`, `Papers.arxiv_2407_18806.sgaUnweightedIter`,
  `Papers.arxiv_2407_18806.sgaUnweightedIter_mem_allocSimplex`: Projected stochastic gradient
  ascent update and trajectory when user identification is error-free (Algorithm 2).

## Source correspondence

* Section III.B, Eq. `\eqref{eq:gradient_as_sum}` and lines 263–277:
  `Papers.arxiv_2407_18806.otherTwoNoSelectProb`, `Papers.arxiv_2407_18806.deviceGradEst`,
  `Papers.arxiv_2407_18806.stochGradEst`, `Papers.arxiv_2407_18806.stochGradEst_apply`,
  `Papers.arxiv_2407_18806.hasGradientAt_deviceThroughput`,
  `Papers.arxiv_2407_18806.hasGradientAt_instThroughput`
* Section III.B, line 278 (unbiased gradient and stationary points of `\eqref{eq:opt_prob}`):
  `Papers.arxiv_2407_18806.expectedGradientDist`, `Papers.arxiv_2407_18806.expectedGradient`,
  `Papers.arxiv_2407_18806.hasGradientAt_expectedThroughputDist`,
  `Papers.arxiv_2407_18806.hasGradientAt_expectedThroughput`,
  `Papers.arxiv_2407_18806.closedFormGradient`,
  `Papers.arxiv_2407_18806.expectedGradient_eq_closedFormGradient`,
  `Papers.arxiv_2407_18806.IsStationaryAllocDist`, `Papers.arxiv_2407_18806.IsStationaryAlloc`,
  `Papers.arxiv_2407_18806.isStationaryAllocDist_iff_variational`,
  `Papers.arxiv_2407_18806.isStationaryAllocDist_of_isMaxOn`,
  `Papers.arxiv_2407_18806.exists_isStationaryAlloc`
* Section III.B, Eq. (9) and Algorithm 2 (`\label{alg:SGA_no_bias}`, lines 254–290):
  `Papers.arxiv_2407_18806.sgaUnweightedStep`, `Papers.arxiv_2407_18806.sgaUnweightedIter`,
  `Papers.arxiv_2407_18806.sgaUnweightedIter_mem_allocSimplex`

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2407_18806

/-! ### Leave-two-out contention factor and product splitting -/

/-- Leave-two-out probability that no active device $m \notin \{n, q\}$ selects resource $k$ under
allocation matrix $\mathbf{A}$ and activity profile $\mathbf{X}$:
$$\prod_{m \ne n, m \ne q} (1 - X_m A_{m,k}).$$ -/
def otherTwoNoSelectProb {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (n q : Fin N) (k : Fin K) : ℝ :=
  ∏ m ∈ (Finset.univ.erase n).erase q, if X m then 1 - A (m, k) else 1

lemma otherTwoNoSelectProb_eq_prod_sub_mul {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (n q : Fin N) (k : Fin K) :
    otherTwoNoSelectProb A X n q k =
      ∏ m ∈ (Finset.univ.erase n).erase q, (1 - activityIndicator X m * A (m, k)) := by
  unfold otherTwoNoSelectProb
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  by_cases h : X m = true
  · simp [h]
  · have hf : X m = false := Bool.eq_false_iff.mpr h
    simp [hf]

lemma otherTwoNoSelectProb_comm {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (n q : Fin N) (k : Fin K) :
    otherTwoNoSelectProb A X n q k = otherTwoNoSelectProb A X q n k := by
  unfold otherTwoNoSelectProb
  rw [Finset.erase_right_comm]

lemma otherTwoNoSelectProb_nonneg {N K : ℕ} {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K)
    (X : ActivityProfile N) (n q : Fin N) (k : Fin K) :
    0 ≤ otherTwoNoSelectProb A X n q k := by
  unfold otherTwoNoSelectProb
  refine Finset.prod_nonneg fun m _ ↦ ?_
  split_ifs
  · linarith [entry_le_one_of_mem_allocSimplex hA m k]
  · norm_num

lemma otherTwoNoSelectProb_le_one {N K : ℕ} {A : AllocMatrix N K} (hA : A ∈ allocSimplex N K)
    (X : ActivityProfile N) (n q : Fin N) (k : Fin K) :
    otherTwoNoSelectProb A X n q k ≤ 1 := by
  unfold otherTwoNoSelectProb
  calc
    (∏ m ∈ (Finset.univ.erase n).erase q, if X m then 1 - A (m, k) else 1)
      ≤ ∏ _m ∈ (Finset.univ.erase n).erase q, (1 : ℝ) := by
        gcongr with m _
        · intro m _
          split_ifs
          · linarith [entry_le_one_of_mem_allocSimplex hA m k]
          · norm_num
        · split_ifs
          · linarith [entry_nonneg_of_mem_allocSimplex hA m k]
          · norm_num
    _ = 1 := Finset.prod_const_one

/-- Factorization of the leave-one-out contention product `otherNoSelectProb A X n k` at any
device $q \ne n$ into the factor for $q$ times `otherTwoNoSelectProb A X n q k`. -/
theorem otherNoSelectProb_eq_mul_otherTwoNoSelectProb {N K : ℕ} (A : AllocMatrix N K)
    (X : ActivityProfile N) {n q : Fin N} (hq : q ≠ n) (k : Fin K) :
    otherNoSelectProb A X n k =
      (if X q then 1 - A (q, k) else 1) * otherTwoNoSelectProb A X n q k := by
  have hmem : q ∈ Finset.univ.erase n := Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩
  rw [otherNoSelectProb_eq_prod_sub_mul, otherTwoNoSelectProb_eq_prod_sub_mul]
  rw [← Finset.mul_prod_erase (Finset.univ.erase n)
    (fun m ↦ 1 - activityIndicator X m * A (m, k)) hmem]
  congr 1
  by_cases h : X q = true
  · simp [h]
  · have hf : X q = false := Bool.eq_false_iff.mpr h
    simp [hf]

/-- Linear expansion of `otherNoSelectProb A X n k` with respect to $A_{q,k}$ for $q \ne n$. -/
theorem otherNoSelectProb_eq_sub_mul_otherTwoNoSelectProb {N K : ℕ} (A : AllocMatrix N K)
    (X : ActivityProfile N) {n q : Fin N} (hq : q ≠ n) (k : Fin K) :
    otherNoSelectProb A X n k =
      otherTwoNoSelectProb A X n q k -
        activityIndicator X q * A (q, k) * otherTwoNoSelectProb A X n q k := by
  rw [otherNoSelectProb_eq_mul_otherTwoNoSelectProb A X hq k]
  by_cases h : X q = true
  · simp [h]
    ring
  · have hf : X q = false := Bool.eq_false_iff.mpr h
    simp [hf]

/-! ### Per-device and network stochastic gradient estimators (`\eqref{eq:gradient_as_sum}`) -/

/-- Per-device stochastic gradient estimator
$g_n(\mathbf{A}; \mathbf{X}) \in \mathbb{R}^{N \times K}$ for device $n$'s conditional throughput
$T_n(\mathbf{A}; \mathbf{X})$ (lines 271–277 of `tvt.tex`):
$$g_n(\mathbf{A}; \mathbf{X})_{q,l} = \begin{cases}
  X_q \prod_{m \ne q} (1 - X_m A_{m,l}) & \text{if } q = n, \\
  -X_q X_n A_{n,l} \prod_{m \ne n, m \ne q} (1 - X_m A_{m,l}) & \text{if } q \ne n.
\end{cases}$$ -/
noncomputable def deviceGradEst {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (n : Fin N) : AllocMatrix N K :=
  WithLp.toLp 2 fun ⟨q, l⟩ ↦
    if q = n then
      activityIndicator X q * otherNoSelectProb A X q l
    else
      -(activityIndicator X q * activityIndicator X n * A (n, l) *
        otherTwoNoSelectProb A X n q l)

lemma deviceGradEst_apply {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (n q : Fin N) (l : Fin K) :
    deviceGradEst A X n (q, l) =
      if q = n then
        activityIndicator X q * otherNoSelectProb A X q l
      else
        -(activityIndicator X q * activityIndicator X n * A (n, l) *
          otherTwoNoSelectProb A X n q l) :=
  rfl

@[simp]
lemma deviceGradEst_apply_self {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (n : Fin N) (l : Fin K) :
    deviceGradEst A X n (n, l) = activityIndicator X n * otherNoSelectProb A X n l := by
  simp [deviceGradEst_apply]

@[simp]
lemma deviceGradEst_apply_ne {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (n q : Fin N) (l : Fin K) (hq : q ≠ n) :
    deviceGradEst A X n (q, l) =
      -(activityIndicator X q * activityIndicator X n * A (n, l) *
        otherTwoNoSelectProb A X n q l) := by
  simp [deviceGradEst_apply, hq]

/-- Total stochastic gradient estimator
$g(\mathbf{A}; \mathbf{X}) = \sum_{n=1}^N g_n(\mathbf{A}; \mathbf{X}) \in \mathbb{R}^{N \times K}$
for the network throughput objective (`\eqref{eq:gradient_as_sum}`). -/
noncomputable def stochGradEst {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N) :
    AllocMatrix N K :=
  ∑ n : Fin N, deviceGradEst A X n

lemma stochGradEst_def {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N) :
    stochGradEst A X = ∑ n : Fin N, deviceGradEst A X n :=
  rfl

/-- Coordinate expansion of the stochastic gradient estimator $g(\mathbf{A}; \mathbf{X})_{q,l}$
matching lines 266–269 of `tvt.tex`:
$$g(\mathbf{A}; \mathbf{X})_{q,l} =
  X_q \prod_{m \ne q} (1 - X_m A_{m,l}) -
    \sum_{n \ne q} X_q X_n A_{n,l} \prod_{m \ne n, m \ne q} (1 - X_m A_{m,l}).$$ -/
theorem stochGradEst_apply {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N)
    (q : Fin N) (l : Fin K) :
    stochGradEst A X (q, l) =
      activityIndicator X q * otherNoSelectProb A X q l -
        ∑ n ∈ Finset.univ.erase q,
          activityIndicator X q * activityIndicator X n * A (n, l) *
            otherTwoNoSelectProb A X n q l := by
  unfold stochGradEst
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [← Finset.add_sum_erase Finset.univ (fun n ↦ deviceGradEst A X n (q, l)) (Finset.mem_univ q)]
  rw [deviceGradEst_apply_self]
  have hrest :
      (∑ n ∈ Finset.univ.erase q, deviceGradEst A X n (q, l)) =
        -(∑ n ∈ Finset.univ.erase q,
          activityIndicator X q * activityIndicator X n * A (n, l) *
            otherTwoNoSelectProb A X n q l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hqn : q ≠ n := (Finset.mem_erase.mp hn).1.symm
    exact deviceGradEst_apply_ne A X n q l hqn
  rw [hrest, ← sub_eq_add_neg]

/-! ### Exact Euclidean gradients of conditional and instantaneous throughput -/

/-- General weighted per-device multilinear throughput
$F_n(\mathbf{B}; \mathbf{w}) = w_n \sum_{k=1}^K B_{n,k} \prod_{m \ne n} (1 - w_m B_{m,k})$. -/
private def weightedDeviceThroughput {N K : ℕ} (w : Fin N → ℝ) (B : AllocMatrix N K)
    (n : Fin N) : ℝ :=
  w n * ∑ k : Fin K, B (n, k) * ∏ m ∈ Finset.univ.erase n, (1 - w m * B (m, k))

/-- General weighted per-device gradient vector in `AllocMatrix N K`. -/
private noncomputable def weightedDeviceGrad {N K : ℕ} (w : Fin N → ℝ) (A : AllocMatrix N K)
    (n : Fin N) : AllocMatrix N K :=
  WithLp.toLp 2 fun ⟨q, l⟩ ↦
    if q = n then
      w q * ∏ m ∈ Finset.univ.erase q, (1 - w m * A (m, l))
    else
      -(w q * w n * A (n, l) * ∏ m ∈ (Finset.univ.erase n).erase q, (1 - w m * A (m, l)))

private lemma hasGradientAt_weightedDeviceThroughput {N K : ℕ} (w : Fin N → ℝ)
    (A : AllocMatrix N K) (n : Fin N) :
    HasGradientAt (fun B ↦ weightedDeviceThroughput w B n) (weightedDeviceGrad w A n) A := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let π (i : Fin N) (k : Fin K) : AllocMatrix N K →L[ℝ] ℝ :=
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N × Fin K ↦ ℝ) (i, k)
  have hfactor (k : Fin K) (m : Fin N) :
      HasFDerivAt (fun B : AllocMatrix N K ↦ 1 - w m * B (m, k)) (-(w m • π m k)) A :=
    (((π m k).hasFDerivAt).const_mul (w m)).const_sub 1
  have hprod (k : Fin K) :
      HasFDerivAt (fun B : AllocMatrix N K ↦ ∏ m ∈ Finset.univ.erase n, (1 - w m * B (m, k)))
        (∑ m ∈ Finset.univ.erase n,
          (∏ j ∈ (Finset.univ.erase n).erase m, (1 - w j * A (j, k))) • (-(w m • π m k))) A :=
    HasFDerivAt.finsetProd fun m _ ↦ hfactor k m
  have hslot (k : Fin K) :
      HasFDerivAt
        (fun B : AllocMatrix N K ↦ B (n, k) * ∏ m ∈ Finset.univ.erase n, (1 - w m * B (m, k)))
        (A (n, k) •
            (∑ m ∈ Finset.univ.erase n,
              (∏ j ∈ (Finset.univ.erase n).erase m, (1 - w j * A (j, k))) • (-(w m • π m k))) +
          (∏ m ∈ Finset.univ.erase n, (1 - w m * A (m, k))) • π n k) A :=
    ((π n k).hasFDerivAt).mul (hprod k)
  have hsum :
      HasFDerivAt
        (fun B : AllocMatrix N K ↦
          ∑ k : Fin K, B (n, k) * ∏ m ∈ Finset.univ.erase n, (1 - w m * B (m, k)))
        (∑ k : Fin K,
          (A (n, k) •
              (∑ m ∈ Finset.univ.erase n,
                (∏ j ∈ (Finset.univ.erase n).erase m, (1 - w j * A (j, k))) • (-(w m • π m k))) +
            (∏ m ∈ Finset.univ.erase n, (1 - w m * A (m, k))) • π n k)) A :=
    HasFDerivAt.fun_sum fun k _ ↦ hslot k
  have htotal : HasFDerivAt (fun B ↦ weightedDeviceThroughput w B n)
      (w n • ∑ k : Fin K,
        (A (n, k) •
            (∑ m ∈ Finset.univ.erase n,
              (∏ j ∈ (Finset.univ.erase n).erase m, (1 - w j * A (j, k))) • (-(w m • π m k))) +
          (∏ m ∈ Finset.univ.erase n, (1 - w m * A (m, k))) • π n k)) A :=
    hsum.const_mul (w n)
  refine htotal.congr_fderiv ?_
  ext V
  simp only [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fintype.sum_prod_type_right]
  simp only [smul_apply, sum_apply, add_apply, neg_apply, π, PiLp.proj_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ (fun q ↦ V (q, k) * weightedDeviceGrad w A n (q, k))
    (Finset.mem_univ n)]
  have hself :
      V (n, k) * weightedDeviceGrad w A n (n, k) =
        w n * ((∏ m ∈ Finset.univ.erase n, (1 - w m * A (m, k))) * V (n, k)) := by
    simp only [weightedDeviceGrad, ↓reduceIte]
    ring
  have hother :
      (∑ m ∈ Finset.univ.erase n, V (m, k) * weightedDeviceGrad w A n (m, k)) =
        w n *
          ∑ m ∈ Finset.univ.erase n,
            A (n, k) *
              ((∏ j ∈ (Finset.univ.erase n).erase m, (1 - w j * A (j, k))) *
                -(w m * V (m, k))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≠ n := (Finset.mem_erase.mp hm).1
    simp only [weightedDeviceGrad, hmn, ↓reduceIte]
    ring
  rw [hself, hother]
  ring

private lemma hasGradientAt_fun_sum {ι F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {u : Finset ι} {f : ι → F → ℝ} {f' : ι → F} {x : F}
    (h : ∀ i ∈ u, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ u, f i y) (∑ i ∈ u, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ (h i hi).hasFDerivAt

private lemma hasGradientAt_const_mul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {f' : F} {x : F} (c : ℝ) (h : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact h.hasFDerivAt.const_mul c

/-- The per-device gradient estimator `deviceGradEst A X n` is the exact Euclidean gradient of
device $n$'s conditional throughput `fun B ↦ deviceThroughput B X n` at $\mathbf{A}$. -/
theorem hasGradientAt_deviceThroughput {N K : ℕ} (A : AllocMatrix N K)
    (X : ActivityProfile N) (n : Fin N) :
    HasGradientAt (fun B ↦ deviceThroughput B X n) (deviceGradEst A X n) A := by
  have hfun : (fun B : AllocMatrix N K ↦ deviceThroughput B X n) =
      (fun B : AllocMatrix N K ↦ weightedDeviceThroughput (activityIndicator X) B n) := by
    funext B
    simp only [weightedDeviceThroughput, ← otherNoSelectProb_eq_prod_sub_mul]
    rfl
  have hgrad : deviceGradEst A X n = weightedDeviceGrad (activityIndicator X) A n := by
    ext ⟨q, l⟩
    simp only [deviceGradEst_apply, weightedDeviceGrad, otherNoSelectProb_eq_prod_sub_mul,
      otherTwoNoSelectProb_eq_prod_sub_mul]
  rw [hfun, hgrad]
  exact hasGradientAt_weightedDeviceThroughput (activityIndicator X) A n

@[simp]
theorem gradient_deviceThroughput {N K : ℕ} (A : AllocMatrix N K)
    (X : ActivityProfile N) (n : Fin N) :
    ∇ (fun B ↦ deviceThroughput B X n) A = deviceGradEst A X n :=
  (hasGradientAt_deviceThroughput A X n).gradient

/-- The stochastic gradient estimator `stochGradEst A X` (`\eqref{eq:gradient_as_sum}`) is the
exact Euclidean gradient of the total instantaneous throughput `fun B ↦ instThroughput B X` at
$\mathbf{A}$. -/
theorem hasGradientAt_instThroughput {N K : ℕ} (A : AllocMatrix N K)
    (X : ActivityProfile N) :
    HasGradientAt (fun B ↦ instThroughput B X) (stochGradEst A X) A :=
  hasGradientAt_fun_sum fun n _ ↦ hasGradientAt_deviceThroughput A X n

@[simp]
theorem gradient_instThroughput {N K : ℕ} (A : AllocMatrix N K) (X : ActivityProfile N) :
    ∇ (fun B ↦ instThroughput B X) A = stochGradEst A X :=
  (hasGradientAt_instThroughput A X).gradient

/-! ### Expected gradient and unbiasedness of the stochastic gradient estimator -/

/-- Expected gradient $\mathbb{E}_{\mathbf{X} \sim P}[g(\mathbf{A}; \mathbf{X})]$ of the network
throughput under a general joint activity distribution $P$ on $\{0, 1\}^N$. -/
noncomputable def expectedGradientDist {N K : ℕ} (P : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) : AllocMatrix N K :=
  ∑ X : ActivityProfile N, P X • stochGradEst A X

lemma expectedGradientDist_def {N K : ℕ} (P : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) :
    expectedGradientDist P A = ∑ X : ActivityProfile N, P X • stochGradEst A X :=
  rfl

/-- Expected gradient $\mathbb{E}_{\mathbf{X} \sim \mathbf{p}}[g(\mathbf{A}; \mathbf{X})]$ under
independent Bernoulli device activity $\mathbf{X} \sim \mathrm{Bernoulli}(\mathbf{p})$
(Section III.B, line 278 of `tvt.tex`). -/
noncomputable def expectedGradient {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) :
    AllocMatrix N K :=
  expectedGradientDist (bernoulliJointDist p) A

/-- **Unbiasedness of `stochGradEst` under any distribution $P$**: `expectedGradientDist P A` is
the exact Euclidean gradient of `expectedThroughputDist P` at $\mathbf{A}$,
$$\nabla_{\mathbf{A}} T(\mathbf{A}; P) =
  \mathbb{E}_{\mathbf{X} \sim P}[g(\mathbf{A}; \mathbf{X})].$$ -/
theorem hasGradientAt_expectedThroughputDist {N K : ℕ} (P : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) :
    HasGradientAt (expectedThroughputDist P) (expectedGradientDist P A) A :=
  hasGradientAt_fun_sum fun X _ ↦
    hasGradientAt_const_mul (P X) (hasGradientAt_instThroughput A X)

@[simp]
theorem gradient_expectedThroughputDist {N K : ℕ} (P : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) :
    ∇ (expectedThroughputDist P) A = expectedGradientDist P A :=
  (hasGradientAt_expectedThroughputDist P A).gradient

/-- **Unbiasedness of `stochGradEst` under independent Bernoulli activity** (Section III.B,
line 278 of `tvt.tex`): `expectedGradient p A` is the exact Euclidean gradient of
`expectedThroughput p` at $\mathbf{A}$,
$$\nabla_{\mathbf{A}} T(\mathbf{A}; \mathbf{p}) =
  \mathbb{E}_{\mathbf{X} \sim \mathbf{p}}[g(\mathbf{A}; \mathbf{X})].$$ -/
theorem hasGradientAt_expectedThroughput {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) :
    HasGradientAt (expectedThroughput p) (expectedGradient p A) A :=
  hasGradientAt_expectedThroughputDist (bernoulliJointDist p) A

@[simp]
theorem gradient_expectedThroughput {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) :
    ∇ (expectedThroughput p) A = expectedGradient p A :=
  (hasGradientAt_expectedThroughput p A).gradient

/-- Closed-form multilinear expression for the expected throughput gradient
$\nabla_{\mathbf{A}} T(\mathbf{A}; \mathbf{p})$ under independent Bernoulli activity
$\mathbf{X} \sim \mathrm{Bernoulli}(\mathbf{p})$:
$$\bigl(\nabla_{\mathbf{A}} T(\mathbf{A}; \mathbf{p})\bigr)_{q,l} =
  p_q \prod_{m \ne q} (1 - p_m A_{m,l}) -
    \sum_{n \ne q} p_q p_n A_{n,l} \prod_{m \ne n, m \ne q} (1 - p_m A_{m,l}).$$ -/
noncomputable def closedFormGradient {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) :
    AllocMatrix N K :=
  WithLp.toLp 2 fun ⟨q, l⟩ ↦
    p q * (∏ m ∈ Finset.univ.erase q, (1 - p m * A (m, l))) -
      ∑ n ∈ Finset.univ.erase q,
        p q * p n * A (n, l) *
          ∏ m ∈ (Finset.univ.erase n).erase q, (1 - p m * A (m, l))

@[simp]
lemma closedFormGradient_apply {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K)
    (q : Fin N) (l : Fin K) :
    closedFormGradient p A (q, l) =
      p q * (∏ m ∈ Finset.univ.erase q, (1 - p m * A (m, l))) -
        ∑ n ∈ Finset.univ.erase q,
          p q * p n * A (n, l) *
            ∏ m ∈ (Finset.univ.erase n).erase q, (1 - p m * A (m, l)) :=
  rfl

/-- `closedFormGradient p A` is the exact Euclidean gradient of `closedFormThroughput p` at
$\mathbf{A}$. -/
theorem hasGradientAt_closedFormThroughput {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) :
    HasGradientAt (closedFormThroughput p) (closedFormGradient p A) A := by
  have hsum : HasGradientAt (fun B ↦ ∑ n : Fin N, weightedDeviceThroughput p B n)
      (∑ n : Fin N, weightedDeviceGrad p A n) A :=
    hasGradientAt_fun_sum fun n _ ↦ hasGradientAt_weightedDeviceThroughput p A n
  have hgrad : (∑ n : Fin N, weightedDeviceGrad p A n) = closedFormGradient p A := by
    ext ⟨q, l⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply, closedFormGradient_apply]
    rw [← Finset.add_sum_erase Finset.univ
      (fun n ↦ weightedDeviceGrad p A n (q, l)) (Finset.mem_univ q)]
    have hself :
        weightedDeviceGrad p A q (q, l) =
          p q * ∏ m ∈ Finset.univ.erase q, (1 - p m * A (m, l)) := by
      simp [weightedDeviceGrad]
    have hrest :
        (∑ n ∈ Finset.univ.erase q, weightedDeviceGrad p A n (q, l)) =
          -(∑ n ∈ Finset.univ.erase q,
            p q * p n * A (n, l) *
              ∏ m ∈ (Finset.univ.erase n).erase q, (1 - p m * A (m, l))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hqn : q ≠ n := (Finset.mem_erase.mp hn).1.symm
      simp [weightedDeviceGrad, hqn]
    rw [hself, hrest, ← sub_eq_add_neg]
  rw [← hgrad]
  exact hsum

/-- Under independent Bernoulli device activity, the expected gradient
$\mathbb{E}_{\mathbf{X} \sim \mathbf{p}}[g(\mathbf{A}; \mathbf{X})]$ coincides with the multilinear
closed-form gradient `closedFormGradient p A`. -/
theorem expectedGradient_eq_closedFormGradient {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) :
    expectedGradient p A = closedFormGradient p A := by
  have hfun : (expectedThroughput p : AllocMatrix N K → ℝ) = closedFormThroughput p :=
    funext (expectedThroughput_eq_closedFormThroughput p)
  have h1 : HasGradientAt (closedFormThroughput p) (expectedGradient p A) A := by
    rw [← hfun]
    exact hasGradientAt_expectedThroughput p A
  exact h1.unique (hasGradientAt_closedFormThroughput p A)

/-! ### Continuity and uniform boundedness on $\mathcal{H}$ -/

/-- Continuity of `otherTwoNoSelectProb · X n q k` as a polynomial function of the allocation
matrix. -/
theorem continuous_otherTwoNoSelectProb {N K : ℕ} (X : ActivityProfile N)
    (n q : Fin N) (k : Fin K) :
    Continuous (fun A : AllocMatrix N K ↦ otherTwoNoSelectProb A X n q k) := by
  simp_rw [otherTwoNoSelectProb_eq_prod_sub_mul]
  fun_prop

/-- Continuity of the per-device gradient estimator `fun A ↦ deviceGradEst A X n`. -/
theorem continuous_deviceGradEst {N K : ℕ} (X : ActivityProfile N) (n : Fin N) :
    Continuous (fun A : AllocMatrix N K ↦ deviceGradEst A X n) := by
  unfold deviceGradEst
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin K ↦ ℝ)).comp (continuous_pi fun ⟨q, l⟩ ↦ ?_)
  by_cases h : q = n
  · simp only [h, ↓reduceIte]
    exact continuous_const.mul (continuous_otherNoSelectProb X n l)
  · simp only [h, ↓reduceIte]
    have h2 := continuous_otherTwoNoSelectProb (K := K) X n q l
    fun_prop

/-- Continuity of the stochastic gradient estimator `fun A ↦ stochGradEst A X`. -/
theorem continuous_stochGradEst {N K : ℕ} (X : ActivityProfile N) :
    Continuous (fun A : AllocMatrix N K ↦ stochGradEst A X) := by
  unfold stochGradEst
  have h := fun n : Fin N ↦ continuous_deviceGradEst (K := K) X n
  fun_prop

/-- Continuity of the expected gradient `expectedGradientDist P` under any joint activity
distribution $P$. -/
theorem continuous_expectedGradientDist {N K : ℕ} (P : ActivityProfile N → ℝ) :
    Continuous (fun A : AllocMatrix N K ↦ expectedGradientDist P A) := by
  unfold expectedGradientDist
  have h := fun X : ActivityProfile N ↦ continuous_stochGradEst (K := K) X
  fun_prop

/-- Continuity of the expected gradient `expectedGradient p` under independent Bernoulli
activity. -/
theorem continuous_expectedGradient {N K : ℕ} (p : Fin N → ℝ) :
    Continuous (fun A : AllocMatrix N K ↦ expectedGradient p A) :=
  continuous_expectedGradientDist (bernoulliJointDist p)

/-- On the feasible allocation simplex $\mathcal{H}$, every entry of `deviceGradEst A X n` lies in
$[-1, 1]$. -/
theorem abs_deviceGradEst_apply_le_one {N K : ℕ} {A : AllocMatrix N K}
    (hA : A ∈ allocSimplex N K) (X : ActivityProfile N) (n q : Fin N) (l : Fin K) :
    |deviceGradEst A X n (q, l)| ≤ 1 := by
  rw [deviceGradEst_apply]
  split_ifs with h
  · have hnonneg : 0 ≤ activityIndicator X q * otherNoSelectProb A X q l :=
      mul_nonneg (activityIndicator_nonneg X q) (otherNoSelectProb_nonneg hA X q l)
    rw [abs_of_nonneg hnonneg]
    calc
      activityIndicator X q * otherNoSelectProb A X q l ≤ 1 * 1 :=
        mul_le_mul (activityIndicator_le_one X q) (otherNoSelectProb_le_one hA X q l)
          (otherNoSelectProb_nonneg hA X q l) zero_le_one
      _ = 1 := mul_one 1
  · rw [abs_neg]
    have hprod_nonneg :
        0 ≤ activityIndicator X q * activityIndicator X n * A (n, l) *
          otherTwoNoSelectProb A X n q l :=
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (activityIndicator_nonneg X q) (activityIndicator_nonneg X n))
          (entry_nonneg_of_mem_allocSimplex hA n l))
        (otherTwoNoSelectProb_nonneg hA X n q l)
    rw [abs_of_nonneg hprod_nonneg]
    have h1 : activityIndicator X q * activityIndicator X n ≤ 1 := by
      calc
        activityIndicator X q * activityIndicator X n ≤ 1 * 1 :=
          mul_le_mul (activityIndicator_le_one X q) (activityIndicator_le_one X n)
            (activityIndicator_nonneg X n) zero_le_one
        _ = 1 := mul_one 1
    have h2 : activityIndicator X q * activityIndicator X n * A (n, l) ≤ 1 := by
      calc
        activityIndicator X q * activityIndicator X n * A (n, l) ≤ 1 * 1 :=
          mul_le_mul h1 (entry_le_one_of_mem_allocSimplex hA n l)
            (entry_nonneg_of_mem_allocSimplex hA n l) zero_le_one
        _ = 1 := mul_one 1
    calc
      activityIndicator X q * activityIndicator X n * A (n, l) *
          otherTwoNoSelectProb A X n q l ≤ 1 * 1 :=
        mul_le_mul h2 (otherTwoNoSelectProb_le_one hA X n q l)
          (otherTwoNoSelectProb_nonneg hA X n q l) zero_le_one
      _ = 1 := mul_one 1

/-- On the feasible allocation simplex $\mathcal{H}$, every entry of `stochGradEst A X` is bounded
in absolute value by $N$. -/
theorem abs_stochGradEst_apply_le_card {N K : ℕ} {A : AllocMatrix N K}
    (hA : A ∈ allocSimplex N K) (X : ActivityProfile N) (q : Fin N) (l : Fin K) :
    |stochGradEst A X (q, l)| ≤ N := by
  unfold stochGradEst
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  calc
    |∑ n : Fin N, deviceGradEst A X n (q, l)|
      ≤ ∑ n : Fin N, |deviceGradEst A X n (q, l)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n : Fin N, (1 : ℝ) :=
      Finset.sum_le_sum fun n _ ↦ abs_deviceGradEst_apply_le_one hA X n q l
    _ = N := by simp

/-- Explicit uniform Euclidean norm bound on `stochGradEst A X` over all
$\mathbf{A} \in \mathcal{H}$ and $\mathbf{X} \in \{0, 1\}^N$. -/
theorem norm_stochGradEst_le_on_allocSimplex {N K : ℕ} {A : AllocMatrix N K}
    (hA : A ∈ allocSimplex N K) (X : ActivityProfile N) :
    ‖stochGradEst A X‖ ≤ (N : ℝ) * Real.sqrt (Fintype.card (Fin N × Fin K)) := by
  rw [EuclideanSpace.norm_eq]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [← Real.sqrt_sq hN, ← Real.sqrt_mul (sq_nonneg (N : ℝ))]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ p : Fin N × Fin K, ‖stochGradEst A X p‖ ^ 2
      ≤ ∑ _p : Fin N × Fin K, (N : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun ⟨q, l⟩ _ ↦ ?_
        rw [Real.norm_eq_abs, ← sq_abs (N : ℝ)]
        exact sq_le_sq.mpr (by simpa [abs_of_nonneg hN] using
          abs_stochGradEst_apply_le_card hA X q l)
    _ = (N : ℝ) ^ 2 * Fintype.card (Fin N × Fin K) := by
        simp [mul_comm]

/-- Uniform boundedness of the stochastic gradient estimator on $\mathcal{H} \times \{0, 1\}^N$
(verifying the bounded-gradient condition for Kushner–Yin Theorem 5.2.1). -/
theorem exists_norm_stochGradEst_bound_on_allocSimplex (N K : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ A ∈ allocSimplex N K, ∀ X : ActivityProfile N, ‖stochGradEst A X‖ ≤ M :=
  ⟨(N : ℝ) * Real.sqrt (Fintype.card (Fin N × Fin K)), by positivity,
    fun _ hA X ↦ norm_stochGradEst_le_on_allocSimplex hA X⟩

/-! ### Stationary points of the constrained throughput problem (`\eqref{eq:opt_prob}`) -/

/-- An allocation matrix $\mathbf{A} \in \mathcal{H}$ is a first-order stationary point of the
constrained expected throughput maximization problem `\eqref{eq:opt_prob}` under activity
distribution $P$ if the Bouligand tangent-cone projection of the expected gradient
$\nabla_{\mathbf{A}} T(\mathbf{A}; P)$ onto $\mathcal{H}$ at $\mathbf{A}$ vanishes. -/
def IsStationaryAllocDist {N K : ℕ} (P : ActivityProfile N → ℝ) (A : AllocMatrix N K) : Prop :=
  A ∈ allocSimplex N K ∧
    Optimization.vectorFieldProj (allocSimplex N K) A (expectedGradientDist P A) = 0

/-- First-order stationary point of `\eqref{eq:opt_prob}` under independent Bernoulli device
activity $\mathbf{X} \sim \mathrm{Bernoulli}(\mathbf{p})$ (Section III.B, line 278 of `tvt.tex`). -/
def IsStationaryAlloc {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) : Prop :=
  IsStationaryAllocDist (bernoulliJointDist p) A

/-- **Variational inequality characterization of stationary allocations**: $\mathbf{A}$ is a
stationary point of `\eqref{eq:opt_prob}` under $P$ if and only if $\mathbf{A} \in \mathcal{H}$ and
$\langle \nabla_{\mathbf{A}} T(\mathbf{A}; P), \mathbf{B} - \mathbf{A} \rangle \le 0$ for all
$\mathbf{B} \in \mathcal{H}$. -/
theorem isStationaryAllocDist_iff_variational {N K : ℕ} (P : ActivityProfile N → ℝ)
    (A : AllocMatrix N K) :
    IsStationaryAllocDist P A ↔
      A ∈ allocSimplex N K ∧
        ∀ B ∈ allocSimplex N K, ⟪expectedGradientDist P A, B - A⟫_ℝ ≤ 0 := by
  unfold IsStationaryAllocDist
  exact and_congr_right fun hA ↦
    Optimization.vectorFieldProj_eq_zero_iff_inner_le_zero (convex_allocSimplex N K) hA
      (expectedGradientDist P A)

/-- Variational inequality characterization of stationary allocations under independent Bernoulli
device activity $\mathbf{X} \sim \mathrm{Bernoulli}(\mathbf{p})$. -/
theorem isStationaryAlloc_iff_variational {N K : ℕ} (p : Fin N → ℝ) (A : AllocMatrix N K) :
    IsStationaryAlloc p A ↔
      A ∈ allocSimplex N K ∧
        ∀ B ∈ allocSimplex N K, ⟪expectedGradient p A, B - A⟫_ℝ ≤ 0 :=
  isStationaryAllocDist_iff_variational (bernoulliJointDist p) A

/-- **First-order necessary optimality condition for `\eqref{eq:opt_prob}`**: every global
maximizer $\mathbf{A}^* \in \mathcal{H}$ of `expectedThroughputDist P` on $\mathcal{H}$ is a
stationary point (`IsStationaryAllocDist P A_star`). -/
theorem isStationaryAllocDist_of_isMaxOn {N K : ℕ} {P : ActivityProfile N → ℝ}
    {A_star : AllocMatrix N K} (hA : A_star ∈ allocSimplex N K)
    (hmax : ∀ B ∈ allocSimplex N K,
      expectedThroughputDist P B ≤ expectedThroughputDist P A_star) :
    IsStationaryAllocDist P A_star := by
  rw [isStationaryAllocDist_iff_variational]
  refine ⟨hA, fun B hB ↦ ?_⟩
  have hloc : IsLocalMaxOn (expectedThroughputDist P) (allocSimplex N K) A_star :=
    IsMaxOn.isLocalMaxOn hmax
  have hfd :
      HasFDerivWithinAt (expectedThroughputDist P)
        (InnerProductSpace.toDual ℝ (AllocMatrix N K) (expectedGradientDist P A_star))
        (allocSimplex N K) A_star :=
    (hasGradientAt_expectedThroughputDist P A_star).hasFDerivAt.hasFDerivWithinAt
  have htan : B - A_star ∈ posTangentConeAt (allocSimplex N K) A_star :=
    ODE.sub_mem_tangentConeAt_of_convex (convex_allocSimplex N K) hA hB
  simpa only [InnerProductSpace.toDual_apply_apply] using
    hloc.hasFDerivWithinAt_nonpos hfd htan

/-- Every global maximizer $\mathbf{A}^* \in \mathcal{H}$ of `expectedThroughput p` on
$\mathcal{H}$ is a stationary point (`IsStationaryAlloc p A_star`). -/
theorem isStationaryAlloc_of_isMaxOn {N K : ℕ} {p : Fin N → ℝ}
    {A_star : AllocMatrix N K} (hA : A_star ∈ allocSimplex N K)
    (hmax : ∀ B ∈ allocSimplex N K,
      expectedThroughput p B ≤ expectedThroughput p A_star) :
    IsStationaryAlloc p A_star :=
  isStationaryAllocDist_of_isMaxOn hA hmax

/-- For $K > 0$, the uniform slotted ALOHA allocation `uniformAlloc N K` ($A_{i,k} = 1/K$) is
always a first-order stationary point (`IsStationaryAllocDist P (uniformAlloc N K)`) for every
activity distribution $P$, because slot symmetry makes the expected gradient constant along each
device row. -/
theorem uniformAlloc_isStationaryAllocDist {N K : ℕ} (hK : 0 < K) (P : ActivityProfile N → ℝ) :
    IsStationaryAllocDist P (uniformAlloc N K) := by
  rw [isStationaryAllocDist_iff_variational]
  refine ⟨uniformAlloc_mem_allocSimplex hK, fun B hB ↦ ?_⟩
  have hconst_dev : ∀ (X : ActivityProfile N) (n q : Fin N) (k₁ k₂ : Fin K),
      deviceGradEst (uniformAlloc N K) X n (q, k₁) =
        deviceGradEst (uniformAlloc N K) X n (q, k₂) := by
    intro X n q k₁ k₂
    rw [deviceGradEst_apply, deviceGradEst_apply]
    split_ifs
    · simp only [otherNoSelectProb_eq_prod_sub_mul, uniformAlloc_apply]
    · simp only [otherTwoNoSelectProb_eq_prod_sub_mul, uniformAlloc_apply]
  have hconst_grad : ∀ (q : Fin N) (k₁ k₂ : Fin K),
      expectedGradientDist P (uniformAlloc N K) (q, k₁) =
        expectedGradientDist P (uniformAlloc N K) (q, k₂) := by
    intro q k₁ k₂
    have heval : ∀ (k : Fin K),
        expectedGradientDist P (uniformAlloc N K) (q, k) =
          ∑ X : ActivityProfile N,
            P X * ∑ n : Fin N, deviceGradEst (uniformAlloc N K) X n (q, k) :=
      fun k ↦ by
        simp only [expectedGradientDist, stochGradEst, WithLp.ofLp_sum, Finset.sum_apply,
          PiLp.smul_apply, smul_eq_mul]
    rw [heval k₁, heval k₂]
    refine Finset.sum_congr rfl fun X _ ↦ congrArg (P X * ·) ?_
    exact Finset.sum_congr rfl fun n _ ↦ hconst_dev X n q k₁ k₂
  have hzero : ⟪expectedGradientDist P (uniformAlloc N K), B - uniformAlloc N K⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let c : ℝ := expectedGradientDist P (uniformAlloc N K) (i, ⟨0, hK⟩)
    have hrow_eq :
        (∑ k : Fin K, (B - uniformAlloc N K) (i, k) *
          expectedGradientDist P (uniformAlloc N K) (i, k)) =
        (∑ k : Fin K, (B (i, k) - uniformAlloc N K (i, k))) * c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.sub_apply, hconst_grad i k ⟨0, hK⟩]
    change (∑ k : Fin K, (B - uniformAlloc N K) (i, k) *
        expectedGradientDist P (uniformAlloc N K) (i, k)) = 0
    rw [hrow_eq, Finset.sum_sub_distrib, sum_row_eq_one_of_mem_allocSimplex hB i,
      sum_row_eq_one_of_mem_allocSimplex (uniformAlloc_mem_allocSimplex hK) i, sub_self, zero_mul]
  exact hzero.le

/-- For $K > 0$, there exists a stationary allocation matrix $\mathbf{A}^* \in \mathcal{H}$ for
`expectedThroughputDist P`. -/
theorem exists_isStationaryAllocDist {N K : ℕ} (hK : 0 < K) (P : ActivityProfile N → ℝ) :
    ∃ A_star : AllocMatrix N K, IsStationaryAllocDist P A_star := by
  rcases exists_maximizer_expectedThroughputDist hK P with ⟨A_star, hA, hmax⟩
  exact ⟨A_star, isStationaryAllocDist_of_isMaxOn hA hmax⟩

/-- For $K > 0$, there exists a stationary allocation matrix $\mathbf{A}^* \in \mathcal{H}$ for
the expected throughput $T(\mathbf{A}; \mathbf{p})$ under independent Bernoulli activity. -/
theorem exists_isStationaryAlloc {N K : ℕ} (hK : 0 < K) (p : Fin N → ℝ) :
    ∃ A_star : AllocMatrix N K, IsStationaryAlloc p A_star :=
  exists_isStationaryAllocDist hK (bernoulliJointDist p)

/-! ### Algorithm 2: Error-free projected stochastic gradient ascent -/

/-- One-step update of error-free projected stochastic gradient ascent (Section III.B, Eq. (9) and
Algorithm 2):
$$\mathbf{A}^{t+1} = \Pi_{\mathcal{H}}\bigl(\mathbf{A}^t +
  \gamma^{t+1} g(\mathbf{A}^t; \mathbf{X}^{t+1})\bigr).$$ -/
noncomputable def sgaUnweightedStep {N K : ℕ} (hK : 0 < K) (A : AllocMatrix N K)
    (γ : ℝ) (X : ActivityProfile N) : AllocMatrix N K :=
  GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
    (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
    (A + γ • stochGradEst A X)

lemma sgaUnweightedStep_def {N K : ℕ} (hK : 0 < K) (A : AllocMatrix N K)
    (γ : ℝ) (X : ActivityProfile N) :
    sgaUnweightedStep hK A γ X =
      GameTheory.hilbertProjection (allocSimplex N K) (allocSimplex_nonempty hK)
        (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
        (A + γ • stochGradEst A X) :=
  rfl

/-- Every one-step update of `sgaUnweightedStep` lies in the feasible allocation simplex
$\mathcal{H}$. -/
theorem sgaUnweightedStep_mem_allocSimplex {N K : ℕ} (hK : 0 < K)
    (A : AllocMatrix N K) (γ : ℝ) (X : ActivityProfile N) :
    sgaUnweightedStep hK A γ X ∈ allocSimplex N K :=
  GameTheory.hilbertProjection_mem (allocSimplex N K) (allocSimplex_nonempty hK)
    (isClosed_allocSimplex N K).isComplete (convex_allocSimplex N K)
    (A + γ • stochGradEst A X)

/-- Recursive sequence of iterates $\{\mathbf{A}^t\}_{t \in \mathbb{N}}$ generated by Algorithm
2 from initial allocation $\mathbf{A}_0$, step-size sequence $\gamma$,
and activity sample sequence $\mathbf{X}$. -/
noncomputable def sgaUnweightedIter {N K : ℕ} (hK : 0 < K) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X : ℕ → ActivityProfile N) : ℕ → AllocMatrix N K
  | 0 => A₀
  | t + 1 => sgaUnweightedStep hK (sgaUnweightedIter hK A₀ γ X t) (γ t) (X t)

@[simp]
lemma sgaUnweightedIter_zero {N K : ℕ} (hK : 0 < K) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X : ℕ → ActivityProfile N) :
    sgaUnweightedIter hK A₀ γ X 0 = A₀ :=
  rfl

@[simp]
lemma sgaUnweightedIter_succ {N K : ℕ} (hK : 0 < K) (A₀ : AllocMatrix N K)
    (γ : ℕ → ℝ) (X : ℕ → ActivityProfile N) (t : ℕ) :
    sgaUnweightedIter hK A₀ γ X (t + 1) =
      sgaUnweightedStep hK (sgaUnweightedIter hK A₀ γ X t) (γ t) (X t) :=
  rfl

/-- All iterates of Algorithm 2 remain in the feasible allocation simplex $\mathcal{H}$ whenever
the initial allocation matrix $\mathbf{A}_0$ belongs to $\mathcal{H}$. -/
theorem sgaUnweightedIter_mem_allocSimplex {N K : ℕ} (hK : 0 < K)
    {A₀ : AllocMatrix N K} (hA₀ : A₀ ∈ allocSimplex N K)
    (γ : ℕ → ℝ) (X : ℕ → ActivityProfile N) (t : ℕ) :
    sgaUnweightedIter hK A₀ γ X t ∈ allocSimplex N K := by
  induction t with
  | zero => exact hA₀
  | succ t _ => exact sgaUnweightedStep_mem_allocSimplex hK _ (γ t) (X t)

end Papers.arxiv_2407_18806
