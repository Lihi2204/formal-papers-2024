module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa S. Abbas, Zahra Mobini, Hien Quoc
   Ngo, Michail Matthaiou, "Unicast-Multicast Cell-Free Massive MIMO: Gradient-Based Resource
   Allocation", arXiv:2410.03506 (v1), https://arxiv.org/abs/2410.03506v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03506.ProblemDefs

/-!
# Problem Reformulation and Feasible Set Geometry for Unicast-Multicast CF-mMIMO

This module formalizes the change of variables
$(\boldsymbol{a}, \boldsymbol{\eta}) \leftrightarrow (\boldsymbol{a}, \boldsymbol{\theta})$,
proving exact equality of SINR, spectral efficiency, and weighted sum SE as well as bidirectional
feasibility equivalence between the original mixed-integer problem (12) and the
$(\boldsymbol{a}, \boldsymbol{\theta})$ reformulation (13)–(16), together with the convexity,
closedness, boundedness, and compactness of the convex feasible set $\widehat{\mathcal{C}}$ (27)
in `APGPoint N U M`.

## Main declarations

- `Papers.arxiv_2410_03506.thetaOfEta`, `Papers.arxiv_2410_03506.thetaMcOfEta`,
  `Papers.arxiv_2410_03506.etaOfTheta`, `Papers.arxiv_2410_03506.etaMcOfTheta`:
  forward and inverse change-of-variables maps between $(\boldsymbol{a}, \boldsymbol{\eta})$ and
  $(\boldsymbol{a}, \boldsymbol{\theta})$.
- `Papers.arxiv_2410_03506.unicastSINRTheta_thetaOfEta`,
  `Papers.arxiv_2410_03506.multicastSINRTheta_thetaOfEta`,
  `Papers.arxiv_2410_03506.unicastSETheta_thetaOfEta`,
  `Papers.arxiv_2410_03506.multicastSETheta_thetaOfEta`,
  `Papers.arxiv_2410_03506.weightedSumSETheta_thetaOfEta`,
  `Papers.arxiv_2410_03506.isFeasibleTheta_of_isFeasibleOrig`,
  `Papers.arxiv_2410_03506.isFeasibleOrig_of_isFeasibleTheta`,
  `Papers.arxiv_2410_03506.weightedSumSE_etaOfTheta`,
  `Papers.arxiv_2410_03506.isMaxOn_weightedSumSE_iff_isMinOn_neg_weightedSumSETheta`,
  `Papers.arxiv_2410_03506.problem12_equiv_problem16`:
  exact equivalence between Problems (12) and (16).
- `Papers.arxiv_2410_03506.inConvexFeasibleSet_zero`,
  `Papers.arxiv_2410_03506.InConvexFeasibleSet.convex_combination`,
  `Papers.arxiv_2410_03506.InConvexFeasibleSet.theta_le_inv_sqrt_L`,
  `Papers.arxiv_2410_03506.InConvexFeasibleSet.theta_mc_le_inv_sqrt_L`,
  `Papers.arxiv_2410_03506.zero_mem_feasibleSetC`,
  `Papers.arxiv_2410_03506.convex_feasibleSetC`,
  `Papers.arxiv_2410_03506.isClosed_feasibleSetC`,
  `Papers.arxiv_2410_03506.isBounded_feasibleSetC`,
  `Papers.arxiv_2410_03506.isCompact_feasibleSetC`:
  convexity, closedness, boundedness, and compactness of $\widehat{\mathcal{C}}$.

## Source correspondence

- `Globecom.tex`, lines 429–596 (`arXiv:2410.03506v1`), Section III and Subsection III-A,
  Equations (12a)–(12f), Equation (13), Equation (14), Equation (15), Equations (16a)–(16f), and
  Equation (27).
-/

public section

namespace Papers.arxiv_2410_03506

open scoped BigOperators

variable {N U M : Type*} {K : M → Type*}

/-! ### Change of Variables (Equations (12)–(16)) -/

/-- Forward change-of-variables map $\theta_{n,u} = a_{n,u} \sqrt{\eta_{n,u} \gamma_{n,u}}$ for
unicast power allocation and association variables. -/
noncomputable def thetaOfEta (a γ η : N → U → ℝ) : N → U → ℝ :=
  fun n u ↦ a n u * Real.sqrt (η n u * γ n u)

lemma thetaOfEta_def (a γ η : N → U → ℝ) :
    thetaOfEta a γ η = fun n u ↦ a n u * Real.sqrt (η n u * γ n u) := by rfl

@[simp, grind =] lemma thetaOfEta_apply (a γ η : N → U → ℝ) (n : N) (u : U) :
    thetaOfEta a γ η n u = a n u * Real.sqrt (η n u * γ n u) := by rfl

/-- Forward change-of-variables map
$\bar{\theta}_{n,m} = \bar{a}_{n,m} \sqrt{\bar{\eta}_{n,m} \zeta_{n,m}}$ for multicast power
allocation and association variables. -/
noncomputable def thetaMcOfEta (a_mc ζ η_mc : N → M → ℝ) : N → M → ℝ :=
  fun n m ↦ a_mc n m * Real.sqrt (η_mc n m * ζ n m)

lemma thetaMcOfEta_def (a_mc ζ η_mc : N → M → ℝ) :
    thetaMcOfEta a_mc ζ η_mc = fun n m ↦ a_mc n m * Real.sqrt (η_mc n m * ζ n m) := by rfl

@[simp, grind =] lemma thetaMcOfEta_apply (a_mc ζ η_mc : N → M → ℝ) (n : N) (m : M) :
    thetaMcOfEta a_mc ζ η_mc n m = a_mc n m * Real.sqrt (η_mc n m * ζ n m) := by rfl

/-- Inverse change-of-variables map $\eta_{n,u} = \theta_{n,u}^2 / \gamma_{n,u}$ recovering unicast
power control coefficients from $\boldsymbol{\theta}$. -/
noncomputable def etaOfTheta (γ θ : N → U → ℝ) : N → U → ℝ :=
  fun n u ↦ (θ n u) ^ 2 / γ n u

lemma etaOfTheta_def (γ θ : N → U → ℝ) :
    etaOfTheta γ θ = fun n u ↦ (θ n u) ^ 2 / γ n u := by rfl

@[simp, grind =] lemma etaOfTheta_apply (γ θ : N → U → ℝ) (n : N) (u : U) :
    etaOfTheta γ θ n u = (θ n u) ^ 2 / γ n u := by rfl

/-- Inverse change-of-variables map $\bar{\eta}_{n,m} = \bar{\theta}_{n,m}^2 / \zeta_{n,m}$
recovering multicast power control coefficients from $\bar{\boldsymbol{\theta}}$. -/
noncomputable def etaMcOfTheta (ζ θ_mc : N → M → ℝ) : N → M → ℝ :=
  fun n m ↦ (θ_mc n m) ^ 2 / ζ n m

lemma etaMcOfTheta_def (ζ θ_mc : N → M → ℝ) :
    etaMcOfTheta ζ θ_mc = fun n m ↦ (θ_mc n m) ^ 2 / ζ n m := by rfl

@[simp, grind =] lemma etaMcOfTheta_apply (ζ θ_mc : N → M → ℝ) (n : N) (m : M) :
    etaMcOfTheta ζ θ_mc n m = (θ_mc n m) ^ 2 / ζ n m := by rfl

private lemma sq_eq_self_of_binary {x : ℝ} (hx : x = 0 ∨ x = 1) : x ^ 2 = x := by
  rcases hx with rfl | rfl <;> norm_num

private lemma nonneg_of_binary {x : ℝ} (hx : x = 0 ∨ x = 1) : 0 ≤ x := by
  rcases hx with rfl | rfl <;> norm_num

/-- If unicast association $a_{n,u} = 0$, then $\theta_{n,u} = 0$ under `thetaOfEta`. -/
lemma thetaOfEta_eq_zero_of_assoc_eq_zero (a γ η : N → U → ℝ) {n : N} {u : U} (ha : a n u = 0) :
    thetaOfEta a γ η n u = 0 := by simp [ha]

/-- If multicast association $\bar{a}_{n,m} = 0$, then $\bar{\theta}_{n,m} = 0$ under
`thetaMcOfEta`. -/
lemma thetaMcOfEta_eq_zero_of_assoc_eq_zero (a_mc ζ η_mc : N → M → ℝ) {n : N} {m : M}
    (ha : a_mc n m = 0) : thetaMcOfEta a_mc ζ η_mc n m = 0 := by simp [ha]

/-- Non-negativity of `thetaOfEta` when $a_{n,u} \ge 0$. -/
lemma thetaOfEta_nonneg (a γ η : N → U → ℝ) {n : N} {u : U} (ha : 0 ≤ a n u) :
    0 ≤ thetaOfEta a γ η n u := mul_nonneg ha (Real.sqrt_nonneg _)

/-- Non-negativity of `thetaMcOfEta` when $\bar{a}_{n,m} \ge 0$. -/
lemma thetaMcOfEta_nonneg (a_mc ζ η_mc : N → M → ℝ) {n : N} {m : M} (ha : 0 ≤ a_mc n m) :
    0 ≤ thetaMcOfEta a_mc ζ η_mc n m := mul_nonneg ha (Real.sqrt_nonneg _)

/-- Squared value of `thetaOfEta`: $(\theta_{n,u})^2 = a_{n,u}^2 \eta_{n,u} \gamma_{n,u}$. -/
lemma sq_thetaOfEta (a γ η : N → U → ℝ) {n : N} {u : U} (hη : 0 ≤ η n u) (hγ : 0 ≤ γ n u) :
    (thetaOfEta a γ η n u) ^ 2 = (a n u) ^ 2 * η n u * γ n u := by
  rw [thetaOfEta_apply, mul_pow, Real.sq_sqrt (mul_nonneg hη hγ), mul_assoc]

/-- Squared value of `thetaOfEta` under binary association $a_{n,u} \in \{0, 1\}$. -/
lemma sq_thetaOfEta_of_binary (a γ η : N → U → ℝ) {n : N} {u : U}
    (ha : a n u = 0 ∨ a n u = 1) (hη : 0 ≤ η n u) (hγ : 0 ≤ γ n u) :
    (thetaOfEta a γ η n u) ^ 2 = a n u * η n u * γ n u := by
  rw [sq_thetaOfEta a γ η hη hγ, sq_eq_self_of_binary ha]

/-- Squared value of `thetaMcOfEta`:
$(\bar{\theta}_{n,m})^2 = \bar{a}_{n,m}^2 \bar{\eta}_{n,m} \zeta_{n,m}$. -/
lemma sq_thetaMcOfEta (a_mc ζ η_mc : N → M → ℝ) {n : N} {m : M}
    (hη : 0 ≤ η_mc n m) (hζ : 0 ≤ ζ n m) :
    (thetaMcOfEta a_mc ζ η_mc n m) ^ 2 = (a_mc n m) ^ 2 * η_mc n m * ζ n m := by
  rw [thetaMcOfEta_apply, mul_pow, Real.sq_sqrt (mul_nonneg hη hζ), mul_assoc]

/-- Squared value of `thetaMcOfEta` under binary association $\bar{a}_{n,m} \in \{0, 1\}$. -/
lemma sq_thetaMcOfEta_of_binary (a_mc ζ η_mc : N → M → ℝ) {n : N} {m : M}
    (ha : a_mc n m = 0 ∨ a_mc n m = 1) (hη : 0 ≤ η_mc n m) (hζ : 0 ≤ ζ n m) :
    (thetaMcOfEta a_mc ζ η_mc n m) ^ 2 = a_mc n m * η_mc n m * ζ n m := by
  rw [sq_thetaMcOfEta a_mc ζ η_mc hη hζ, sq_eq_self_of_binary ha]

/-- Termwise identity $\theta_{n,u} \sqrt{\gamma_{n,u}} = a_{n,u} \sqrt{\eta_{n,u}} \gamma_{n,u}$
for the unicast desired-signal numerator. -/
lemma thetaOfEta_mul_sqrt (a γ η : N → U → ℝ) {n : N} {u : U} (hη : 0 ≤ η n u) (hγ : 0 ≤ γ n u) :
    thetaOfEta a γ η n u * Real.sqrt (γ n u) = a n u * Real.sqrt (η n u) * γ n u := by
  rw [thetaOfEta_apply, Real.sqrt_mul hη, mul_assoc, mul_assoc, Real.mul_self_sqrt hγ, ← mul_assoc]

/-- Termwise identity
$\bar{\theta}_{n,m} \frac{\xi_{n,m,k}}{\sqrt{\zeta_{n,m}}} =
  \bar{a}_{n,m} \sqrt{\bar{\eta}_{n,m}} \xi_{n,m,k}$
for the multicast desired-signal numerator when $\zeta_{n,m} > 0$. -/
lemma thetaMcOfEta_mul_div_sqrt (a_mc ζ η_mc : N → M → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) {n : N} {m : M} (k : K m)
    (hη : 0 ≤ η_mc n m) (hζ : 0 < ζ n m) :
    thetaMcOfEta a_mc ζ η_mc n m * (ξ n m k / Real.sqrt (ζ n m)) =
      a_mc n m * Real.sqrt (η_mc n m) * ξ n m k := by
  have hsqrt_ne : Real.sqrt (ζ n m) ≠ 0 := Real.sqrt_ne_zero'.mpr hζ
  rw [thetaMcOfEta_apply, Real.sqrt_mul hη]
  calc
    a_mc n m * (Real.sqrt (η_mc n m) * Real.sqrt (ζ n m)) * (ξ n m k / Real.sqrt (ζ n m))
      = a_mc n m * Real.sqrt (η_mc n m) *
          (Real.sqrt (ζ n m) * (ξ n m k / Real.sqrt (ζ n m))) := by ring
    _ = a_mc n m * Real.sqrt (η_mc n m) * ξ n m k := by rw [mul_div_cancel₀ _ hsqrt_ne]

/-- Equality of the reformulated unicast signal numerator `unicastSignalNum` under `thetaOfEta`
with the original unicast signal numerator. -/
theorem unicastSignalNum_thetaOfEta [Fintype N] (p_dl L : ℝ) (a γ η : N → U → ℝ) (u : U)
    (hη : ∀ n, 0 ≤ η n u) (hγ : ∀ n, 0 ≤ γ n u) :
    unicastSignalNum p_dl L γ (thetaOfEta a γ η) u =
      (Real.sqrt p_dl * L * ∑ n : N, a n u * Real.sqrt (η n u) * γ n u) ^ 2 := by
  rw [unicastSignalNum_def]; congr 2
  exact Finset.sum_congr rfl fun n _ ↦ thetaOfEta_mul_sqrt a γ η (hη n) (hγ n)

/-- Equality of the reformulated unicast interference-plus-noise denominator `unicastInterfDenom`
under `thetaOfEta` and `thetaMcOfEta` with the original denominator. -/
theorem unicastInterfDenom_thetaOfEta [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β γ : N → U → ℝ) (ζ : N → M → ℝ) (u : U) (h_bin : IsBinaryAssociation a a_mc)
    (hη : ∀ n u', 0 ≤ η n u') (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hγ : ∀ n u', 0 ≤ γ n u') (hζ : ∀ n m, 0 ≤ ζ n m) :
    unicastInterfDenom p_dl L β (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) u =
      p_dl * L * ∑ u' : U, ∑ n : N, a n u' * η n u' * β n u * γ n u' +
      p_dl * L * ∑ m : M, ∑ n : N, a_mc n m * η_mc n m * β n u * ζ n m + 1 := by
  rw [unicastInterfDenom_def]
  have h_bin' := (isBinaryAssociation_iff a a_mc).mp h_bin
  have h1 : (∑ u' : U, ∑ n : N, (thetaOfEta a γ η n u') ^ 2 * β n u) =
      ∑ u' : U, ∑ n : N, a n u' * η n u' * β n u * γ n u' :=
    Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [sq_thetaOfEta_of_binary a γ η (h_bin'.1 n u') (hη n u') (hγ n u')]; ring
  have h2 : (∑ m : M, ∑ n : N, (thetaMcOfEta a_mc ζ η_mc n m) ^ 2 * β n u) =
      ∑ m : M, ∑ n : N, a_mc n m * η_mc n m * β n u * ζ n m :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [sq_thetaMcOfEta_of_binary a_mc ζ η_mc (h_bin'.2 n m) (hη_mc n m) (hζ n m)]; ring
  rw [h1, h2]

/-- Exact equality between the reformulated unicast SINR `unicastSINRTheta` and the original
unicast SINR `unicastSINR` under the change of variables. -/
theorem unicastSINRTheta_thetaOfEta [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β γ : N → U → ℝ) (ζ : N → M → ℝ) (u : U) (h_bin : IsBinaryAssociation a a_mc)
    (hη : ∀ n u', 0 ≤ η n u') (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hγ : ∀ n u', 0 ≤ γ n u') (hζ : ∀ n m, 0 ≤ ζ n m) :
    unicastSINRTheta p_dl L β γ (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) u =
      unicastSINR p_dl L a a_mc η η_mc β γ ζ u := by
  rw [unicastSINRTheta_def, unicastSINR_def,
      unicastSignalNum_thetaOfEta p_dl L a γ η u (fun n ↦ hη n u) (fun n ↦ hγ n u),
      unicastInterfDenom_thetaOfEta p_dl L a a_mc η η_mc β γ ζ u h_bin hη hη_mc hγ hζ]

/-- Equality of the reformulated multicast signal numerator `multicastSignalNum` under
`thetaMcOfEta` with the original multicast signal numerator. -/
theorem multicastSignalNum_thetaOfEta [Fintype N] (p_dl L : ℝ)
    (a_mc ζ η_mc : N → M → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (m : M) (k : K m)
    (hη_mc : ∀ n, 0 ≤ η_mc n m) (hζ : ∀ n, 0 < ζ n m) :
    multicastSignalNum p_dl L ξ ζ (thetaMcOfEta a_mc ζ η_mc) m k =
      (Real.sqrt p_dl * L * ∑ n : N, a_mc n m * Real.sqrt (η_mc n m) * ξ n m k) ^ 2 := by
  rw [multicastSignalNum_def]; congr 2
  exact Finset.sum_congr rfl fun n _ ↦ thetaMcOfEta_mul_div_sqrt a_mc ζ η_mc ξ k (hη_mc n) (hζ n)

/-- Equality of the reformulated multicast interference-plus-noise denominator
`multicastInterfDenom` under `thetaOfEta` and `thetaMcOfEta` with the original denominator. -/
theorem multicastInterfDenom_thetaOfEta [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ζ : N → M → ℝ)
    (m : M) (k : K m) (h_bin : IsBinaryAssociation a a_mc)
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hγ : ∀ n u, 0 ≤ γ n u) (hζ : ∀ n m', 0 ≤ ζ n m') :
    multicastInterfDenom p_dl L lam_mc (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) m k =
      p_dl * L * ∑ m' : M, ∑ n : N, a_mc n m' * η_mc n m' * lam_mc n m k * ζ n m' +
      p_dl * L * ∑ u : U, ∑ n : N, a n u * η n u * lam_mc n m k * γ n u + 1 := by
  rw [multicastInterfDenom_def]
  have h_bin' := (isBinaryAssociation_iff a a_mc).mp h_bin
  have h1 : (∑ m' : M, ∑ n : N, (thetaMcOfEta a_mc ζ η_mc n m') ^ 2 * lam_mc n m k) =
      ∑ m' : M, ∑ n : N, a_mc n m' * η_mc n m' * lam_mc n m k * ζ n m' :=
    Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [sq_thetaMcOfEta_of_binary a_mc ζ η_mc (h_bin'.2 n m') (hη_mc n m') (hζ n m')]; ring
  have h2 : (∑ u : U, ∑ n : N, (thetaOfEta a γ η n u) ^ 2 * lam_mc n m k) =
      ∑ u : U, ∑ n : N, a n u * η n u * lam_mc n m k * γ n u :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun n _ ↦ by
      rw [sq_thetaOfEta_of_binary a γ η (h_bin'.1 n u) (hη n u) (hγ n u)]; ring
  rw [h1, h2]

/-- Exact equality between the reformulated multicast SINR `multicastSINRTheta` and the original
multicast SINR `multicastSINR` under the change of variables. -/
theorem multicastSINRTheta_thetaOfEta [Fintype N] [Fintype U] [Fintype M] (p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (m : M) (k : K m) (h_bin : IsBinaryAssociation a a_mc)
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hγ : ∀ n u, 0 ≤ γ n u) (hζ : ∀ n m', 0 < ζ n m') :
    multicastSINRTheta p_dl L lam_mc ξ ζ (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) m k =
      multicastSINR p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k := by
  rw [multicastSINRTheta_def, multicastSINR_def,
      multicastSignalNum_thetaOfEta p_dl L a_mc ζ η_mc ξ m k (fun n ↦ hη_mc n m) (fun n ↦ hζ n m),
      multicastInterfDenom_thetaOfEta p_dl L a a_mc η η_mc lam_mc γ ζ m k
        h_bin hη hη_mc hγ (fun n m' ↦ le_of_lt (hζ n m'))]

/-- Exact equality between the reformulated unicast spectral efficiency `unicastSETheta` and the
original unicast spectral efficiency `unicastSE` under the change of variables. -/
theorem unicastSETheta_thetaOfEta [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β γ : N → U → ℝ) (ζ : N → M → ℝ) (u : U) (h_bin : IsBinaryAssociation a a_mc)
    (hη : ∀ n u', 0 ≤ η n u') (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hγ : ∀ n u', 0 ≤ γ n u') (hζ : ∀ n m, 0 ≤ ζ n m) :
    unicastSETheta T τ p_dl L β γ (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) u =
      unicastSE T τ p_dl L a a_mc η η_mc β γ ζ u := by
  rw [unicastSETheta_def, unicastSE_def,
      unicastSINRTheta_thetaOfEta p_dl L a a_mc η η_mc β γ ζ u h_bin hη hη_mc hγ hζ]

/-- Exact equality between the reformulated multicast spectral efficiency `multicastSETheta` and
the original multicast spectral efficiency `multicastSE` under the change of variables. -/
theorem multicastSETheta_thetaOfEta [Fintype N] [Fintype U] [Fintype M] (T τ p_dl L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (m : M) (k : K m) (h_bin : IsBinaryAssociation a a_mc)
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m', 0 ≤ η_mc n m')
    (hγ : ∀ n u, 0 ≤ γ n u) (hζ : ∀ n m', 0 < ζ n m') :
    multicastSETheta T τ p_dl L lam_mc ξ ζ (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) m k =
      multicastSE T τ p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k := by
  rw [multicastSETheta_def, multicastSE_def,
      multicastSINRTheta_thetaOfEta p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k h_bin hη hη_mc hγ hζ]

/-- Exact equality between the reformulated weighted sum spectral efficiency `weightedSumSETheta`
and the original weighted sum spectral efficiency `weightedSumSE` under the change of variables. -/
theorem weightedSumSETheta_thetaOfEta [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L : ℝ) (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ)
    (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ) (h_bin : IsBinaryAssociation a a_mc)
    (hη : ∀ n u, 0 ≤ η n u) (hη_mc : ∀ n m, 0 ≤ η_mc n m)
    (hγ : ∀ n u, 0 ≤ γ n u) (hζ : ∀ n m, 0 < ζ n m) :
    weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ
        (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) =
      weightedSumSE w₁ w₂ T τ p_dl L a a_mc η η_mc β lam_mc γ ξ ζ := by
  rw [weightedSumSETheta_def, weightedSumSE_def]
  have h_uni : (∑ u : U,
      unicastSETheta T τ p_dl L β γ (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) u) =
      ∑ u : U, unicastSE T τ p_dl L a a_mc η η_mc β γ ζ u :=
    Finset.sum_congr rfl fun u _ ↦ unicastSETheta_thetaOfEta T τ p_dl L a a_mc η η_mc β γ ζ u
      h_bin hη hη_mc hγ (fun n m ↦ le_of_lt (hζ n m))
  have h_mc : (∑ m : M, ∑ k : K m,
      multicastSETheta T τ p_dl L lam_mc ξ ζ (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) m k) =
      ∑ m : M, ∑ k : K m, multicastSE T τ p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k :=
    Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦
      multicastSETheta_thetaOfEta T τ p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k h_bin hη hη_mc hγ hζ
  rw [h_uni, h_mc]

/-- Equality of the per-AP transmit power LHS under `thetaOfEta` and `thetaMcOfEta`. -/
lemma apNormalizedPowerLHS_eq_thetaOfEta [Fintype U] [Fintype M] (L : ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (γ : N → U → ℝ) (ζ : N → M → ℝ) (n : N) (hη : ∀ u, 0 ≤ η n u) (hη_mc : ∀ m, 0 ≤ η_mc n m)
    (hγ : ∀ u, 0 ≤ γ n u) (hζ : ∀ m, 0 ≤ ζ n m) :
    L * (∑ u : U, (thetaOfEta a γ η n u) ^ 2) + L * (∑ m : M, (thetaMcOfEta a_mc ζ η_mc n m) ^ 2) =
    apNormalizedPowerLHS L (a n) (a_mc n) (η n) (η_mc n) (γ n) (ζ n) := by
  rw [apNormalizedPowerLHS_def]
  have h1 : (∑ u : U, (thetaOfEta a γ η n u) ^ 2) = ∑ u : U, (a n u) ^ 2 * η n u * γ n u :=
    Finset.sum_congr rfl fun u _ ↦ sq_thetaOfEta a γ η (hη u) (hγ u)
  have h2 : (∑ m : M, (thetaMcOfEta a_mc ζ η_mc n m) ^ 2) =
      ∑ m : M, (a_mc n m) ^ 2 * η_mc n m * ζ n m :=
    Finset.sum_congr rfl fun m _ ↦ sq_thetaMcOfEta a_mc ζ η_mc (hη_mc m) (hζ m)
  rw [h1, h2]

/-- Forward feasibility preservation: any feasible solution $(\boldsymbol{a}, \boldsymbol{\eta})$
of the original problem `IsFeasibleOrig` maps via `thetaOfEta` and `thetaMcOfEta` to a feasible
solution of `IsFeasibleTheta`. -/
theorem isFeasibleTheta_of_isFeasibleOrig [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS SE_mc_QoS K_max : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (η : N → U → ℝ) (η_mc : N → M → ℝ)
    (h : IsFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ a a_mc η η_mc)
    (hγ : ∀ n u, 0 ≤ γ n u) (hζ : ∀ n m, 0 < ζ n m) :
    IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
      a a_mc (thetaOfEta a γ η) (thetaMcOfEta a_mc ζ η_mc) where
  binary := h.binary
  zero_unicast n u ha := thetaOfEta_eq_zero_of_assoc_eq_zero a γ η ha
  zero_multicast n m ha := thetaMcOfEta_eq_zero_of_assoc_eq_zero a_mc ζ η_mc ha
  c1_unicast u := by
    rw [unicastSETheta_thetaOfEta T τ p_dl L a a_mc η η_mc β γ ζ u
          h.binary h.c2_unicast h.c2_multicast hγ (fun n m ↦ le_of_lt (hζ n m))]
    exact h.c1_unicast u
  c1_multicast m k := by
    rw [multicastSETheta_thetaOfEta T τ p_dl L a a_mc η η_mc lam_mc γ ξ ζ m k
          h.binary h.c2_unicast h.c2_multicast hγ hζ]
    exact h.c1_multicast m k
  c2_unicast n u :=
    thetaOfEta_nonneg a γ η
      (nonneg_of_binary (((isBinaryAssociation_iff a a_mc).mp h.binary).1 n u))
  c2_multicast n m :=
    thetaMcOfEta_nonneg a_mc ζ η_mc
      (nonneg_of_binary (((isBinaryAssociation_iff a a_mc).mp h.binary).2 n m))
  c3_power n := by
    rw [apNormalizedPowerLHS_eq_thetaOfEta L a a_mc η η_mc γ ζ n (fun u ↦ h.c2_unicast n u)
          (fun m ↦ h.c2_multicast n m) (fun u ↦ hγ n u) (fun m ↦ le_of_lt (hζ n m))]
    exact h.c3_power n
  c4_unicast := h.c4_unicast
  c4_multicast := h.c4_multicast
  c5_capacity := h.c5_capacity

/-- Round-trip identity `thetaOfEta a γ (etaOfTheta γ θ) = θ` for binary $a_{n,u}$, non-negative
$\theta_{n,u}$, positive $\gamma_{n,u}$, and zero power when $a_{n,u} = 0$. -/
lemma thetaOfEta_etaOfTheta (a γ θ : N → U → ℝ) (h_bin : ∀ n u, a n u = 0 ∨ a n u = 1)
    (h_zero : ∀ n u, a n u = 0 → θ n u = 0) (hθ : ∀ n u, 0 ≤ θ n u) (hγ : ∀ n u, 0 < γ n u) :
    thetaOfEta a γ (etaOfTheta γ θ) = θ := by
  ext n u; rw [thetaOfEta_apply, etaOfTheta_apply]
  rcases h_bin n u with ha0 | ha1
  · rw [ha0, zero_mul, h_zero n u ha0]
  · rw [ha1, one_mul, div_mul_cancel₀ _ (ne_of_gt (hγ n u)), Real.sqrt_sq (hθ n u)]

/-- Round-trip identity `thetaMcOfEta a_mc ζ (etaMcOfTheta ζ θ_mc) = θ_mc` for binary
$\bar{a}_{n,m}$, non-negative $\bar{\theta}_{n,m}$, positive $\zeta_{n,m}$, and zero power when
$\bar{a}_{n,m} = 0$. -/
lemma thetaMcOfEta_etaMcOfTheta (a_mc ζ θ_mc : N → M → ℝ)
    (h_bin : ∀ n m, a_mc n m = 0 ∨ a_mc n m = 1) (h_zero : ∀ n m, a_mc n m = 0 → θ_mc n m = 0)
    (hθ_mc : ∀ n m, 0 ≤ θ_mc n m) (hζ : ∀ n m, 0 < ζ n m) :
    thetaMcOfEta a_mc ζ (etaMcOfTheta ζ θ_mc) = θ_mc := by
  ext n m; rw [thetaMcOfEta_apply, etaMcOfTheta_apply]
  rcases h_bin n m with ha0 | ha1
  · rw [ha0, zero_mul, h_zero n m ha0]
  · rw [ha1, one_mul, div_mul_cancel₀ _ (ne_of_gt (hζ n m)), Real.sqrt_sq (hθ_mc n m)]

/-- Non-negativity of `etaOfTheta` when $\gamma_{n,u} \ge 0$. -/
lemma etaOfTheta_nonneg (γ θ : N → U → ℝ) {n : N} {u : U} (hγ : 0 ≤ γ n u) :
    0 ≤ etaOfTheta γ θ n u := div_nonneg (sq_nonneg (θ n u)) hγ

/-- Non-negativity of `etaMcOfTheta` when $\zeta_{n,m} \ge 0$. -/
lemma etaMcOfTheta_nonneg (ζ θ_mc : N → M → ℝ) {n : N} {m : M} (hζ : 0 ≤ ζ n m) :
    0 ≤ etaMcOfTheta ζ θ_mc n m := div_nonneg (sq_nonneg (θ_mc n m)) hζ

/-- Inverse feasibility preservation: any feasible solution $(\boldsymbol{a}, \boldsymbol{\theta})$
of `IsFeasibleTheta` maps via `etaOfTheta` and `etaMcOfTheta` to a feasible solution of
`IsFeasibleOrig`. -/
theorem isFeasibleOrig_of_isFeasibleTheta [Fintype N] [Fintype U] [Fintype M]
    (T τ p_dl L SE_QoS SE_mc_QoS K_max : ℝ) (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (h : IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ a a_mc θ θ_mc)
    (hγ : ∀ n u, 0 < γ n u) (hζ : ∀ n m, 0 < ζ n m) :
    IsFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
      a a_mc (etaOfTheta γ θ) (etaMcOfTheta ζ θ_mc) := by
  have h_bin' := (isBinaryAssociation_iff a a_mc).mp h.binary
  have h_rt_u := thetaOfEta_etaOfTheta a γ θ h_bin'.1 h.zero_unicast h.c2_unicast hγ
  have h_rt_mc :=
    thetaMcOfEta_etaMcOfTheta a_mc ζ θ_mc h_bin'.2 h.zero_multicast h.c2_multicast hζ
  have hη_nn : ∀ n u, 0 ≤ etaOfTheta γ θ n u :=
    fun n u ↦ etaOfTheta_nonneg γ θ (le_of_lt (hγ n u))
  have hη_mc_nn : ∀ n m, 0 ≤ etaMcOfTheta ζ θ_mc n m :=
    fun n m ↦ etaMcOfTheta_nonneg ζ θ_mc (le_of_lt (hζ n m))
  refine ⟨h.binary, fun u ↦ ?_, fun m k ↦ ?_, hη_nn, hη_mc_nn, fun n ↦ ?_,
          h.c4_unicast, h.c4_multicast, h.c5_capacity⟩
  · rw [← unicastSETheta_thetaOfEta T τ p_dl L a a_mc (etaOfTheta γ θ) (etaMcOfTheta ζ θ_mc)
          β γ ζ u h.binary hη_nn hη_mc_nn
          (fun n u' ↦ le_of_lt (hγ n u')) (fun n m ↦ le_of_lt (hζ n m)), h_rt_u, h_rt_mc]
    exact h.c1_unicast u
  · rw [← multicastSETheta_thetaOfEta T τ p_dl L a a_mc (etaOfTheta γ θ) (etaMcOfTheta ζ θ_mc)
          lam_mc γ ξ ζ m k h.binary hη_nn hη_mc_nn
          (fun n u ↦ le_of_lt (hγ n u)) hζ, h_rt_u, h_rt_mc]
    exact h.c1_multicast m k
  · rw [← apNormalizedPowerLHS_eq_thetaOfEta L a a_mc (etaOfTheta γ θ) (etaMcOfTheta ζ θ_mc)
          γ ζ n (fun u ↦ hη_nn n u) (fun m ↦ hη_mc_nn n m)
          (fun u ↦ le_of_lt (hγ n u)) (fun m ↦ le_of_lt (hζ n m)), h_rt_u, h_rt_mc]
    exact h.c3_power n

/-- Objective value preservation for `etaOfTheta` and `etaMcOfTheta` on any feasible point of
`IsFeasibleTheta`. -/
theorem weightedSumSE_etaOfTheta [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max : ℝ)
    (β : N → U → ℝ) (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ)
    (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ) (ζ : N → M → ℝ)
    (a : N → U → ℝ) (a_mc : N → M → ℝ) (θ : N → U → ℝ) (θ_mc : N → M → ℝ)
    (h : IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ a a_mc θ θ_mc)
    (hγ : ∀ n u, 0 < γ n u) (hζ : ∀ n m, 0 < ζ n m) :
    weightedSumSE w₁ w₂ T τ p_dl L a a_mc (etaOfTheta γ θ) (etaMcOfTheta ζ θ_mc)
        β lam_mc γ ξ ζ =
      weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc := by
  have h_bin' := (isBinaryAssociation_iff a a_mc).mp h.binary
  have h_rt_u := thetaOfEta_etaOfTheta a γ θ h_bin'.1 h.zero_unicast h.c2_unicast hγ
  have h_rt_mc :=
    thetaMcOfEta_etaMcOfTheta a_mc ζ θ_mc h_bin'.2 h.zero_multicast h.c2_multicast hζ
  rw [← weightedSumSETheta_thetaOfEta w₁ w₂ T τ p_dl L a a_mc
        (etaOfTheta γ θ) (etaMcOfTheta ζ θ_mc) β lam_mc γ ξ ζ h.binary
        (fun n u ↦ etaOfTheta_nonneg γ θ (le_of_lt (hγ n u)))
        (fun n m ↦ etaMcOfTheta_nonneg ζ θ_mc (le_of_lt (hζ n m)))
        (fun n u ↦ le_of_lt (hγ n u)) hζ, h_rt_u, h_rt_mc]

/-- Equivalence between maximizing `weightedSumSE` over the feasible set of Problem (12)
(`IsFeasibleOrig`) and minimizing `-weightedSumSETheta` over the feasible set of Problem (16)
(`IsFeasibleTheta`) under `0 < γ` and `0 < ζ`, in both directions of the `(a, η) ↔ (a, θ)`
reparameterization. -/
theorem isMaxOn_weightedSumSE_iff_isMinOn_neg_weightedSumSETheta
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (hγ : ∀ n u, 0 < γ n u) (hζ : ∀ n m, 0 < ζ n m) :
    (∀ a a_mc η η_mc,
      IsFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ a a_mc η η_mc →
        (IsMaxOn
          (fun p : (N → U → ℝ) × (N → M → ℝ) × (N → U → ℝ) × (N → M → ℝ) ↦
            weightedSumSE w₁ w₂ T τ p_dl L p.1 p.2.1 p.2.2.1 p.2.2.2 β lam_mc γ ξ ζ)
          {p | IsFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
            p.1 p.2.1 p.2.2.1 p.2.2.2}
          (a, a_mc, η, η_mc) ↔
         IsMinOn
          (fun q : (N → U → ℝ) × (N → M → ℝ) × (N → U → ℝ) × (N → M → ℝ) ↦
            -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ q.2.2.1 q.2.2.2)
          {q | IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
            q.1 q.2.1 q.2.2.1 q.2.2.2}
          (a, a_mc, thetaOfEta a γ η, thetaMcOfEta a_mc ζ η_mc))) ∧
    (∀ a a_mc θ θ_mc,
      IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ a a_mc θ θ_mc →
        (IsMinOn
          (fun q : (N → U → ℝ) × (N → M → ℝ) × (N → U → ℝ) × (N → M → ℝ) ↦
            -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ q.2.2.1 q.2.2.2)
          {q | IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
            q.1 q.2.1 q.2.2.1 q.2.2.2}
          (a, a_mc, θ, θ_mc) ↔
         IsMaxOn
          (fun p : (N → U → ℝ) × (N → M → ℝ) × (N → U → ℝ) × (N → M → ℝ) ↦
            weightedSumSE w₁ w₂ T τ p_dl L p.1 p.2.1 p.2.2.1 p.2.2.2 β lam_mc γ ξ ζ)
          {p | IsFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
            p.1 p.2.1 p.2.2.1 p.2.2.2}
          (a, a_mc, etaOfTheta γ θ, etaMcOfTheta ζ θ_mc))) := by
  have hγ0 : ∀ n u, 0 ≤ γ n u := fun n u ↦ le_of_lt (hγ n u)
  constructor
  · intro a a_mc η η_mc hOrig
    have h_val := weightedSumSETheta_thetaOfEta w₁ w₂ T τ p_dl L a a_mc η η_mc β lam_mc γ ξ ζ
      hOrig.binary hOrig.c2_unicast hOrig.c2_multicast hγ0 hζ
    simp only [isMaxOn_iff, isMinOn_iff, Set.mem_ofPred_eq, neg_le_neg_iff]
    constructor
    · intro hmax ⟨a', a_mc', θ', θ_mc'⟩ hTh'
      have hOrig' := isFeasibleOrig_of_isFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max
        β lam_mc γ ξ ζ a' a_mc' θ' θ_mc' hTh' hγ hζ
      have h_val' := weightedSumSE_etaOfTheta w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max
        β lam_mc γ ξ ζ a' a_mc' θ' θ_mc' hTh' hγ hζ
      rw [h_val, ← h_val']
      exact hmax (a', a_mc', etaOfTheta γ θ', etaMcOfTheta ζ θ_mc') hOrig'
    · intro hmin ⟨a', a_mc', η', η_mc'⟩ hOrig'
      have hTh' := isFeasibleTheta_of_isFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max
        β lam_mc γ ξ ζ a' a_mc' η' η_mc' hOrig' hγ0 hζ
      have h_val' := weightedSumSETheta_thetaOfEta w₁ w₂ T τ p_dl L a' a_mc' η' η_mc'
        β lam_mc γ ξ ζ hOrig'.binary hOrig'.c2_unicast hOrig'.c2_multicast hγ0 hζ
      rw [← h_val, ← h_val']
      exact hmin (a', a_mc', thetaOfEta a' γ η', thetaMcOfEta a_mc' ζ η_mc') hTh'
  · intro a a_mc θ θ_mc hTh
    have h_val := weightedSumSE_etaOfTheta w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max
      β lam_mc γ ξ ζ a a_mc θ θ_mc hTh hγ hζ
    simp only [isMinOn_iff, isMaxOn_iff, Set.mem_ofPred_eq, neg_le_neg_iff]
    constructor
    · intro hmin ⟨a', a_mc', η', η_mc'⟩ hOrig'
      have hTh' := isFeasibleTheta_of_isFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max
        β lam_mc γ ξ ζ a' a_mc' η' η_mc' hOrig' hγ0 hζ
      have h_val' := weightedSumSETheta_thetaOfEta w₁ w₂ T τ p_dl L a' a_mc' η' η_mc'
        β lam_mc γ ξ ζ hOrig'.binary hOrig'.c2_unicast hOrig'.c2_multicast hγ0 hζ
      rw [h_val, ← h_val']
      exact hmin (a', a_mc', thetaOfEta a' γ η', thetaMcOfEta a_mc' ζ η_mc') hTh'
    · intro hmax ⟨a', a_mc', θ', θ_mc'⟩ hTh'
      have hOrig' := isFeasibleOrig_of_isFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max
        β lam_mc γ ξ ζ a' a_mc' θ' θ_mc' hTh' hγ hζ
      have h_val' := weightedSumSE_etaOfTheta w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max
        β lam_mc γ ξ ζ a' a_mc' θ' θ_mc' hTh' hγ hζ
      rw [← h_val, ← h_val']
      exact hmax (a', a_mc', etaOfTheta γ θ', etaMcOfTheta ζ θ_mc') hOrig'

/-- Full equivalence between Problem (12) (`weightedSumSE` over `IsFeasibleOrig`) and Problem (16)
(`weightedSumSETheta` over `IsFeasibleTheta`) under `0 < γ` and `0 < ζ`: their sets of feasible
objective values coincide identically, and maximizing `weightedSumSE` over `IsFeasibleOrig` is
equivalent to minimizing `-weightedSumSETheta` over `IsFeasibleTheta`. -/
theorem problem12_equiv_problem16
    [Fintype N] [Fintype U] [Fintype M] [∀ m, Fintype (K m)]
    (w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max : ℝ) (β : N → U → ℝ)
    (lam_mc : ∀ _n : N, ∀ m : M, K m → ℝ) (γ : N → U → ℝ) (ξ : ∀ _n : N, ∀ m : M, K m → ℝ)
    (ζ : N → M → ℝ) (hγ : ∀ n u, 0 < γ n u) (hζ : ∀ n m, 0 < ζ n m) :
    {v : ℝ | ∃ a a_mc η η_mc,
      IsFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ a a_mc η η_mc ∧
      v = weightedSumSE w₁ w₂ T τ p_dl L a a_mc η η_mc β lam_mc γ ξ ζ} =
    {v : ℝ | ∃ a a_mc θ θ_mc,
      IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ a a_mc θ θ_mc ∧
      v = weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ θ θ_mc} ∧
    (∀ a a_mc η η_mc,
      IsFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ a a_mc η η_mc →
        (IsMaxOn
          (fun p : (N → U → ℝ) × (N → M → ℝ) × (N → U → ℝ) × (N → M → ℝ) ↦
            weightedSumSE w₁ w₂ T τ p_dl L p.1 p.2.1 p.2.2.1 p.2.2.2 β lam_mc γ ξ ζ)
          {p | IsFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
            p.1 p.2.1 p.2.2.1 p.2.2.2}
          (a, a_mc, η, η_mc) ↔
         IsMinOn
          (fun q : (N → U → ℝ) × (N → M → ℝ) × (N → U → ℝ) × (N → M → ℝ) ↦
            -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ q.2.2.1 q.2.2.2)
          {q | IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
            q.1 q.2.1 q.2.2.1 q.2.2.2}
          (a, a_mc, thetaOfEta a γ η, thetaMcOfEta a_mc ζ η_mc))) ∧
    (∀ a a_mc θ θ_mc,
      IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ a a_mc θ θ_mc →
        (IsMinOn
          (fun q : (N → U → ℝ) × (N → M → ℝ) × (N → U → ℝ) × (N → M → ℝ) ↦
            -weightedSumSETheta w₁ w₂ T τ p_dl L β lam_mc γ ξ ζ q.2.2.1 q.2.2.2)
          {q | IsFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
            q.1 q.2.1 q.2.2.1 q.2.2.2}
          (a, a_mc, θ, θ_mc) ↔
         IsMaxOn
          (fun p : (N → U → ℝ) × (N → M → ℝ) × (N → U → ℝ) × (N → M → ℝ) ↦
            weightedSumSE w₁ w₂ T τ p_dl L p.1 p.2.1 p.2.2.1 p.2.2.2 β lam_mc γ ξ ζ)
          {p | IsFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ
            p.1 p.2.1 p.2.2.1 p.2.2.2}
          (a, a_mc, etaOfTheta γ θ, etaMcOfTheta ζ θ_mc))) := by
  refine ⟨?_, isMaxOn_weightedSumSE_iff_isMinOn_neg_weightedSumSETheta
    w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max β lam_mc γ ξ ζ hγ hζ⟩
  ext v; constructor
  · rintro ⟨a, a_mc, η, η_mc, hOrig, rfl⟩
    exact ⟨a, a_mc, thetaOfEta a γ η, thetaMcOfEta a_mc ζ η_mc,
      isFeasibleTheta_of_isFeasibleOrig T τ p_dl L SE_QoS SE_mc_QoS K_max
        β lam_mc γ ξ ζ a a_mc η η_mc hOrig (fun n u ↦ le_of_lt (hγ n u)) hζ,
      (weightedSumSETheta_thetaOfEta w₁ w₂ T τ p_dl L a a_mc η η_mc β lam_mc γ ξ ζ
        hOrig.binary hOrig.c2_unicast hOrig.c2_multicast (fun n u ↦ le_of_lt (hγ n u)) hζ).symm⟩
  · rintro ⟨a, a_mc, θ, θ_mc, hTh, rfl⟩
    exact ⟨a, a_mc, etaOfTheta γ θ, etaMcOfTheta ζ θ_mc,
      isFeasibleOrig_of_isFeasibleTheta T τ p_dl L SE_QoS SE_mc_QoS K_max
        β lam_mc γ ξ ζ a a_mc θ θ_mc hTh hγ hζ,
      (weightedSumSE_etaOfTheta w₁ w₂ T τ p_dl L SE_QoS SE_mc_QoS K_max
        β lam_mc γ ξ ζ a a_mc θ θ_mc hTh hγ hζ).symm⟩

/-! ### Convexity, Closedness, Boundedness, and Compactness of $\widehat{\mathcal{C}}$ -/

/-- The origin $(\boldsymbol{\theta}, \mathbf{z}) = (\mathbf{0}, \mathbf{0})$ belongs to the convex
feasible set $\widehat{\mathcal{C}}$ whenever $K_{\max} \ge 0$. -/
theorem inConvexFeasibleSet_zero [Fintype U] [Fintype M] (L K_max : ℝ) (hK : 0 ≤ K_max) :
    InConvexFeasibleSet L K_max
      (fun _ : N ↦ fun _ : U ↦ (0 : ℝ)) (fun _ : N ↦ fun _ : M ↦ (0 : ℝ))
      (fun _ : N ↦ fun _ : U ↦ (0 : ℝ)) (fun _ : N ↦ fun _ : M ↦ (0 : ℝ)) :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ ↦ by simp,
   fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simpa using hK⟩

private lemma sq_convex_combination_le {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * a + t * b) ^ 2 ≤ (1 - t) * a ^ 2 + t * b ^ 2 := by
  have h_diff : ((1 - t) * a ^ 2 + t * b ^ 2) - ((1 - t) * a + t * b) ^ 2 =
      t * (1 - t) * (a - b) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg (a - b))]

private lemma sum_sq_convex_combination_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∑ i : ι, ((1 - t) * f i + t * g i) ^ 2) ≤
      (1 - t) * (∑ i : ι, (f i) ^ 2) + t * (∑ i : ι, (g i) ^ 2) := by
  calc (∑ i : ι, ((1 - t) * f i + t * g i) ^ 2)
      ≤ ∑ i : ι, ((1 - t) * (f i) ^ 2 + t * (g i) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ sq_convex_combination_le ht0 ht1
    _ = (1 - t) * (∑ i : ι, (f i) ^ 2) + t * (∑ i : ι, (g i) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma mul_sq_theta_le_one_of_power_bound [Fintype U] [Fintype M] {L : ℝ}
    {θ : N → U → ℝ} {θ_mc : N → M → ℝ} {n : N} (u : U) (hL : 0 ≤ L)
    (h_pow : L * (∑ u' : U, (θ n u') ^ 2) + L * (∑ m' : M, (θ_mc n m') ^ 2) ≤ 1) :
    L * (θ n u) ^ 2 ≤ 1 := by
  have h_single := Finset.single_le_sum (fun u' _ ↦ sq_nonneg (θ n u')) (Finset.mem_univ u)
  have h_mc_nn : 0 ≤ L * (∑ m' : M, (θ_mc n m') ^ 2) :=
    mul_nonneg hL (Finset.sum_nonneg fun m' _ ↦ sq_nonneg (θ_mc n m'))
  have h_mul := mul_le_mul_of_nonneg_left h_single hL
  linarith

private lemma mul_sq_theta_mc_le_one_of_power_bound [Fintype U] [Fintype M] {L : ℝ}
    {θ : N → U → ℝ} {θ_mc : N → M → ℝ} {n : N} (m : M) (hL : 0 ≤ L)
    (h_pow : L * (∑ u' : U, (θ n u') ^ 2) + L * (∑ m' : M, (θ_mc n m') ^ 2) ≤ 1) :
    L * (θ_mc n m) ^ 2 ≤ 1 := by
  have h_single := Finset.single_le_sum (fun m' _ ↦ sq_nonneg (θ_mc n m')) (Finset.mem_univ m)
  have h_u_nn : 0 ≤ L * (∑ u' : U, (θ n u') ^ 2) :=
    mul_nonneg hL (Finset.sum_nonneg fun u' _ ↦ sq_nonneg (θ n u'))
  have h_mul := mul_le_mul_of_nonneg_left h_single hL
  linarith

/-- The feasible set $\widehat{\mathcal{C}}$ (`InConvexFeasibleSet`) is closed under convex
combinations for $L \ge 0$ and $t \in [0, 1]$. -/
theorem InConvexFeasibleSet.convex_combination [Fintype U] [Fintype M] {L K_max : ℝ}
    {θ₁ θ₂ : N → U → ℝ} {θ_mc₁ θ_mc₂ : N → M → ℝ}
    {z₁ z₂ : N → U → ℝ} {z_mc₁ z_mc₂ : N → M → ℝ}
    (h₁ : InConvexFeasibleSet L K_max θ₁ θ_mc₁ z₁ z_mc₁)
    (h₂ : InConvexFeasibleSet L K_max θ₂ θ_mc₂ z₂ z_mc₂)
    (hL : 0 ≤ L) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InConvexFeasibleSet L K_max
      (fun n u ↦ (1 - t) * θ₁ n u + t * θ₂ n u) (fun n m ↦ (1 - t) * θ_mc₁ n m + t * θ_mc₂ n m)
      (fun n u ↦ (1 - t) * z₁ n u + t * z₂ n u)
      (fun n m ↦ (1 - t) * z_mc₁ n m + t * z_mc₂ n m) where
  theta_nonneg n u := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (h₁.theta_nonneg n u))
    (mul_nonneg ht0 (h₂.theta_nonneg n u))
  theta_mc_nonneg n m := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (h₁.theta_mc_nonneg n m))
    (mul_nonneg ht0 (h₂.theta_mc_nonneg n m))
  theta_power n := by
    have hL_u := mul_le_mul_of_nonneg_left (sum_sq_convex_combination_le (θ₁ n) (θ₂ n) ht0 ht1) hL
    have hL_m :=
      mul_le_mul_of_nonneg_left (sum_sq_convex_combination_le (θ_mc₁ n) (θ_mc₂ n) ht0 ht1) hL
    have h_comb := add_le_add (mul_le_mul_of_nonneg_left (h₁.theta_power n) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (h₂.theta_power n) ht0)
    linarith
  z_bounds n u := ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (h₁.z_bounds n u).1)
      (mul_nonneg ht0 (h₂.z_bounds n u).1), by
    have h_le1 := add_le_add (mul_le_mul_of_nonneg_left (h₁.z_bounds n u).2 (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (h₂.z_bounds n u).2 ht0)
    linarith⟩
  z_mc_bounds n m := ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (h₁.z_mc_bounds n m).1)
      (mul_nonneg ht0 (h₂.z_mc_bounds n m).1), by
    have h_le1 := add_le_add
      (mul_le_mul_of_nonneg_left (h₁.z_mc_bounds n m).2 (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (h₂.z_mc_bounds n m).2 ht0)
    linarith⟩
  z_capacity n := by
    have hu := sum_sq_convex_combination_le (z₁ n) (z₂ n) ht0 ht1
    have hm := sum_sq_convex_combination_le (z_mc₁ n) (z_mc₂ n) ht0 ht1
    have h_comb := add_le_add (mul_le_mul_of_nonneg_left (h₁.z_capacity n) (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left (h₂.z_capacity n) ht0)
    linarith

/-- Coordinatewise upper bound $\theta_{n,u} \le 1 / \sqrt{L}$ on $\widehat{\mathcal{C}}$
when $L > 0$. -/
theorem InConvexFeasibleSet.theta_le_inv_sqrt_L [Fintype U] [Fintype M] {L K_max : ℝ}
    {θ : N → U → ℝ} {θ_mc : N → M → ℝ} {z : N → U → ℝ} {z_mc : N → M → ℝ}
    (h : InConvexFeasibleSet L K_max θ θ_mc z z_mc) (hL : 0 < L) (n : N) (u : U) :
    θ n u ≤ 1 / Real.sqrt L := by
  have h_mul := mul_sq_theta_le_one_of_power_bound u (le_of_lt hL) (h.theta_power n)
  have h_sq_le : (θ n u) ^ 2 ≤ 1 / L := by rw [le_div_iff₀ hL, mul_comm]; exact h_mul
  have h_sqrt := Real.sqrt_le_sqrt h_sq_le
  rw [Real.sqrt_sq (h.theta_nonneg n u), Real.sqrt_div zero_le_one, Real.sqrt_one] at h_sqrt
  exact h_sqrt

/-- Coordinatewise upper bound $\bar{\theta}_{n,m} \le 1 / \sqrt{L}$ on
$\widehat{\mathcal{C}}$ when $L > 0$. -/
theorem InConvexFeasibleSet.theta_mc_le_inv_sqrt_L [Fintype U] [Fintype M] {L K_max : ℝ}
    {θ : N → U → ℝ} {θ_mc : N → M → ℝ} {z : N → U → ℝ} {z_mc : N → M → ℝ}
    (h : InConvexFeasibleSet L K_max θ θ_mc z z_mc) (hL : 0 < L) (n : N) (m : M) :
    θ_mc n m ≤ 1 / Real.sqrt L := by
  have h_mul := mul_sq_theta_mc_le_one_of_power_bound m (le_of_lt hL) (h.theta_power n)
  have h_sq_le : (θ_mc n m) ^ 2 ≤ 1 / L := by rw [le_div_iff₀ hL, mul_comm]; exact h_mul
  have h_sqrt := Real.sqrt_le_sqrt h_sq_le
  rw [Real.sqrt_sq (h.theta_mc_nonneg n m), Real.sqrt_div zero_le_one, Real.sqrt_one] at h_sqrt
  exact h_sqrt

/-! ### Euclidean-Space Geometry of `feasibleSetC` -/

section FeasibleSetGeometry

/-- Unicast power coordinates of `0 : APGPoint N U M` vanish. -/
@[simp] lemma thetaPart_zero (n : N) (u : U) : thetaPart (0 : APGPoint N U M) n u = 0 := by
  rw [thetaPart_def]; rfl

/-- Multicast power coordinates of `0 : APGPoint N U M` vanish. -/
@[simp] lemma thetaMcPart_zero (n : N) (m : M) : thetaMcPart (0 : APGPoint N U M) n m = 0 := by
  rw [thetaMcPart_def]; rfl

/-- Unicast association coordinates of `0 : APGPoint N U M` vanish. -/
@[simp] lemma zPart_zero (n : N) (u : U) : zPart (0 : APGPoint N U M) n u = 0 := by
  rw [zPart_def]; rfl

/-- Multicast association coordinates of `0 : APGPoint N U M` vanish. -/
@[simp] lemma zMcPart_zero (n : N) (m : M) : zMcPart (0 : APGPoint N U M) n m = 0 := by
  rw [zMcPart_def]; rfl

/-- Continuity of the unicast power coordinate map `thetaPart · n u`. -/
@[fun_prop] lemma continuous_thetaPart (n : N) (u : U) :
    Continuous (fun x : APGPoint N U M ↦ thetaPart x n u) := by
  simp_rw [thetaPart_def]
  exact PiLp.continuous_apply 2 (fun _ : APGIndex N U M ↦ ℝ) (Sum.inl (n, u))

/-- Continuity of the multicast power coordinate map `thetaMcPart · n m`. -/
@[fun_prop] lemma continuous_thetaMcPart (n : N) (m : M) :
    Continuous (fun x : APGPoint N U M ↦ thetaMcPart x n m) := by
  simp_rw [thetaMcPart_def]
  exact PiLp.continuous_apply 2 (fun _ : APGIndex N U M ↦ ℝ) (Sum.inr (Sum.inl (n, m)))

/-- Continuity of the unicast association coordinate map `zPart · n u`. -/
@[fun_prop] lemma continuous_zPart (n : N) (u : U) :
    Continuous (fun x : APGPoint N U M ↦ zPart x n u) := by
  simp_rw [zPart_def]
  exact PiLp.continuous_apply 2 (fun _ : APGIndex N U M ↦ ℝ)
    (Sum.inr (Sum.inr (Sum.inl (n, u))))

/-- Continuity of the multicast association coordinate map `zMcPart · n m`. -/
@[fun_prop] lemma continuous_zMcPart (n : N) (m : M) :
    Continuous (fun x : APGPoint N U M ↦ zMcPart x n m) := by
  simp_rw [zMcPart_def]
  exact PiLp.continuous_apply 2 (fun _ : APGIndex N U M ↦ ℝ)
    (Sum.inr (Sum.inr (Sum.inr (n, m))))

/-- The origin `0 : APGPoint N U M` lies in `feasibleSetC L K_max` whenever $K_{\max} \ge 0$. -/
theorem zero_mem_feasibleSetC [Fintype U] [Fintype M] (L K_max : ℝ) (hK : 0 ≤ K_max) :
    (0 : APGPoint N U M) ∈ feasibleSetC L K_max := by
  rw [mem_feasibleSetC_iff]
  refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ ↦ ⟨by simp, by simp⟩, fun _ _ ↦ ⟨by simp, by simp⟩, fun _ ↦ by simpa using hK⟩

/-- The canonical Euclidean feasible set `feasibleSetC L K_max` is convex whenever $L \ge 0$. -/
theorem convex_feasibleSetC [Fintype U] [Fintype M] (L K_max : ℝ) (hL : 0 ≤ L) :
    Convex ℝ (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  intro x hx y hy a b ha hb hab
  rw [mem_feasibleSetC_iff] at hx hy ⊢
  have ha_eq : a = 1 - b := eq_sub_of_add_eq hab; subst ha_eq
  have hcomb := InConvexFeasibleSet.convex_combination hx hy hL hb (by linarith)
  have h1 : thetaPart ((1 - b) • x + b • y) =
      fun n u ↦ (1 - b) * thetaPart x n u + b * thetaPart y n u := by
    ext n u; simp [thetaPart_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h2 : thetaMcPart ((1 - b) • x + b • y) =
      fun n m ↦ (1 - b) * thetaMcPart x n m + b * thetaMcPart y n m := by
    ext n m; simp [thetaMcPart_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h3 : zPart ((1 - b) • x + b • y) =
      fun n u ↦ (1 - b) * zPart x n u + b * zPart y n u := by
    ext n u; simp [zPart_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h4 : zMcPart ((1 - b) • x + b • y) =
      fun n m ↦ (1 - b) * zMcPart x n m + b * zMcPart y n m := by
    ext n m; simp [zMcPart_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h1, h2, h3, h4]; exact hcomb

/-- The canonical Euclidean feasible set `feasibleSetC L K_max` is closed. -/
theorem isClosed_feasibleSetC [Fintype U] [Fintype M] (L K_max : ℝ) :
    IsClosed (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  have h_eq : feasibleSetC (N := N) (U := U) (M := M) L K_max =
      (⋂ n : N, ⋂ u : U, {x : APGPoint N U M | 0 ≤ thetaPart x n u}) ∩
      (⋂ n : N, ⋂ m : M, {x : APGPoint N U M | 0 ≤ thetaMcPart x n m}) ∩
      (⋂ n : N, {x : APGPoint N U M |
        L * (∑ u : U, (thetaPart x n u) ^ 2) + L * (∑ m : M, (thetaMcPart x n m) ^ 2) ≤ 1}) ∩
      (⋂ n : N, ⋂ u : U, {x : APGPoint N U M | 0 ≤ zPart x n u ∧ zPart x n u ≤ 1}) ∩
      (⋂ n : N, ⋂ m : M, {x : APGPoint N U M | 0 ≤ zMcPart x n m ∧ zMcPart x n m ≤ 1}) ∩
      (⋂ n : N, {x : APGPoint N U M |
        (∑ u : U, (zPart x n u) ^ 2) + (∑ m : M, (zMcPart x n m) ^ 2) ≤ K_max}) := by
    ext x; rw [mem_feasibleSetC_iff]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨h.theta_nonneg, h.theta_mc_nonneg⟩, h.theta_power⟩, h.z_bounds⟩,
        h.z_mc_bounds⟩, h.z_capacity⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
  rw [h_eq]
  refine (((((isClosed_iInter fun n ↦ isClosed_iInter fun u ↦
      isClosed_le continuous_const (continuous_thetaPart n u)).inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun m ↦
      isClosed_le continuous_const (continuous_thetaMcPart n m))).inter
    (isClosed_iInter fun n ↦ isClosed_le ?_ continuous_const)).inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun u ↦
      (isClosed_le continuous_const (continuous_zPart n u)).inter
        (isClosed_le (continuous_zPart n u) continuous_const))).inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun m ↦
      (isClosed_le continuous_const (continuous_zMcPart n m)).inter
        (isClosed_le (continuous_zMcPart n m) continuous_const))).inter
    (isClosed_iInter fun n ↦ isClosed_le ?_ continuous_const) <;> fun_prop

/-- The canonical Euclidean feasible set `feasibleSetC L K_max` is bounded whenever $L > 0$. -/
theorem isBounded_feasibleSetC [Finite N] [Fintype U] [Fintype M] (L K_max : ℝ) (hL : 0 < L) :
    Bornology.IsBounded (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  let _ : Fintype N := Fintype.ofFinite N
  let R : ℝ := max (1 / Real.sqrt L) 1
  rw [Metric.isBounded_iff_subset_closedBall (0 : APGPoint N U M)]
  refine ⟨Real.sqrt (Fintype.card (APGIndex N U M) : ℝ) * R, fun x hx ↦ ?_⟩
  rw [mem_feasibleSetC_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  have hR_nn : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  have h_coord : ∀ i : APGIndex N U M, |x i| ≤ R := by
    rintro (⟨n, u⟩ | ⟨n, m⟩ | ⟨n, u⟩ | ⟨n, m⟩)
    · have h0 := hx.theta_nonneg n u; have h1 := hx.theta_le_inv_sqrt_L hL n u
      rw [thetaPart_def] at h0 h1; rw [abs_of_nonneg h0]; exact le_trans h1 (le_max_left _ _)
    · have h0 := hx.theta_mc_nonneg n m; have h1 := hx.theta_mc_le_inv_sqrt_L hL n m
      rw [thetaMcPart_def] at h0 h1; rw [abs_of_nonneg h0]; exact le_trans h1 (le_max_left _ _)
    · have hb := hx.z_bounds n u; rw [zPart_def] at hb; rw [abs_of_nonneg hb.1]
      exact le_trans hb.2 (le_max_right _ _)
    · have hb := hx.z_mc_bounds n m; rw [zMcPart_def] at hb; rw [abs_of_nonneg hb.1]
      exact le_trans hb.2 (le_max_right _ _)
  have h_norm_sq : ‖x‖ ^ 2 ≤ (Real.sqrt (Fintype.card (APGIndex N U M) : ℝ) * R) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : APGIndex N U M, ‖x i‖ ^ 2
        ≤ ∑ _i : APGIndex N U M, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h_coord i) 2
      _ = (Fintype.card (APGIndex N U M) : ℝ) * R ^ 2 := by simp
      _ = (Real.sqrt (Fintype.card (APGIndex N U M) : ℝ) * R) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact le_of_sq_le_sq h_norm_sq (mul_nonneg (Real.sqrt_nonneg _) hR_nn)

/-- The canonical Euclidean feasible set `feasibleSetC L K_max` is compact whenever $L > 0$. -/
theorem isCompact_feasibleSetC [Finite N] [Fintype U] [Fintype M] (L K_max : ℝ) (hL : 0 < L) :
    IsCompact (feasibleSetC (N := N) (U := U) (M := M) L K_max) := by
  let _ : Fintype N := Fintype.ofFinite N
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_feasibleSetC L K_max)
    (isBounded_feasibleSetC L K_max hL)

end FeasibleSetGeometry

end Papers.arxiv_2410_03506

end
