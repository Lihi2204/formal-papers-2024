/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Taylor spectrum of a Banach
   module over the quantum plane", arXiv:2412.04824, https://arxiv.org/abs/2412.04824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04824.Defs
public import Papers.arxiv_2412_04824.ProjectionProperty
public import Papers.arxiv_2412_04824.LpShiftOperators
public import TauCeti.Analysis.Normed.Lp.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Interior-Disk Cohomology of the Left Complex (`arXiv:2412.04824`, Section 5.3)

Formalization of Section 5.3 (`The first cohomology groups over the interior of the unit disk`) of
Anar Dosi, "Taylor spectrum of a Banach module over the quantum plane" (`arXiv:2412.04824v1`):
- The interior-disk annihilating functional `phiLam` and backward-shift resolvent operator
  `interiorResolventOp` on $\ell^p(\mathbb{N}, \mathbb{C})$ for $1 \le p \le \infty$ and
  $|\lambda| < 1$.
- Vanishing of $H^0(\lambda)$ and $H^2(\lambda)$ for $|\lambda| < 1$ (`lemma_lemH0H2`), together
  with exactness of the left complex $\mathcal{L}_\lambda(T, S)$ on the entire open unit disk
  (`isExact_leftComplex_of_norm_lt_one`).
- Remark 5.1 duality calculation for $|\lambda| < |q|$ via `lp.dualEquiv`, including the
  counterexample `erratum_remark51_counterexample` documenting the exponent typo $|\lambda|^n$
  versus $|\lambda|^{2n}$ in the pairing $\langle S \eta_\lambda, \zeta_\lambda \rangle$.
- On $\ell^2$, the orthogonal complement `zetaLamQPerp`, tail-sum subspace `subspaceMLam`,
  geometric vector witness `geomWitnessVec`, canonical topological isomorphism
  $H^1(\lambda) \simeq \{\zeta_{\lambda q}\}^\perp / M_\lambda$ (`lemma_lemH1`), and the
  equality `subspaceMLam_eq_top`.

All results are proved under standard Lean axioms.

## Source correspondence
`main.tex` (lines 1392–1554): `lemH0H2`, Remark 5.1, the subspace
$M_\lambda$ and geometric witness, and `lemH1`.

## Formalization Notes
- Remark 5.1 (`main.tex:1432-1433`): the pairing $\langle S \eta_\lambda, \zeta_\lambda \rangle$
  evaluates to $\sum_{n \ge 0} |\lambda|^{2n} = (1 - |\lambda|^2)^{-1} \ge 1$ rather than
  $\sum_{n \ge 0} |\lambda|^n$; see `erratum_remark51_counterexample` and
  `dualEquiv_zetaLam_lpDiagQ_etaLam_eq_inv`.
-/

public section

namespace Papers.arxiv_2412_04824

open Filter Topology
open scoped ENNReal

section InteriorResolvent

noncomputable section

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

private lemma lp_p_ne_zero : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

private lemma summable_pow_mul_apply {lam : ℂ} (hlam : ‖lam‖ < 1)
    (y : lp (fun _ : ℕ ↦ ℂ) p) :
    Summable fun n : ℕ ↦ lam ^ n * y n := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg lam) hlam).mul_right ‖y‖) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (lp_p_ne_zero p) y n) (by positivity)

private lemma norm_tsum_pow_mul_apply_le {lam : ℂ} (hlam : ‖lam‖ < 1)
    (y : lp (fun _ : ℕ ↦ ℂ) p) :
    ‖∑' n : ℕ, lam ^ n * y n‖ ≤ (1 - ‖lam‖)⁻¹ * ‖y‖ := by
  have hsum : Summable fun n : ℕ ↦ ‖lam‖ ^ n * ‖y‖ :=
    (summable_geometric_of_lt_one (norm_nonneg lam) hlam).mul_right ‖y‖
  calc ‖∑' n : ℕ, lam ^ n * y n‖
      ≤ ∑' n : ℕ, ‖lam ^ n * y n‖ := norm_tsum_le_tsum_norm (summable_pow_mul_apply p hlam y).norm
    _ ≤ ∑' n : ℕ, ‖lam‖ ^ n * ‖y‖ := by
        refine (summable_pow_mul_apply p hlam y).norm.tsum_le_tsum (fun n ↦ ?_) hsum
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (lp_p_ne_zero p) y n) (by positivity)
    _ = (∑' n : ℕ, ‖lam‖ ^ n) * ‖y‖ := tsum_mul_right
    _ = (1 - ‖lam‖)⁻¹ * ‖y‖ := by
        rw [tsum_geometric_of_lt_one (norm_nonneg lam) hlam]

/-- The continuous linear functional $y \mapsto \sum_{n=0}^\infty \lambda^n y_n$ on $\ell^p$ for
$|\lambda| < 1$, annihilating the range of $\lambda I - T$. -/
def phiLam (lam : ℂ) (hlam : ‖lam‖ < 1) : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) p) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∑' n : ℕ, lam ^ n * y n
      map_add' := fun x y ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]
        exact (summable_pow_mul_apply p hlam x).tsum_add (summable_pow_mul_apply p hlam y)
      map_smul' := fun c y ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : (fun n : ℕ ↦ lam ^ n * (c * y n)) = fun n : ℕ ↦ c * (lam ^ n * y n) := by
          funext n; ring
        rw [h, tsum_mul_left] }
    (1 - ‖lam‖)⁻¹ (norm_tsum_pow_mul_apply_le p hlam)

theorem phiLam_apply (lam : ℂ) (hlam : ‖lam‖ < 1) (y : lp (fun _ : ℕ ↦ ℂ) p) :
    phiLam p lam hlam y = ∑' n : ℕ, lam ^ n * y n := by
  rfl

@[simp] theorem phiLam_single (lam : ℂ) (hlam : ‖lam‖ < 1) (n : ℕ) (z : ℂ) :
    phiLam p lam hlam (lp.single p n z) = lam ^ n * z := by
  rw [phiLam_apply, tsum_eq_single n]
  · simp [lp.single_apply]
  · intro m hm
    simp [lp.single_apply, hm]

theorem phiLam_single_zero (lam : ℂ) (hlam : ‖lam‖ < 1) :
    phiLam p lam hlam (lp.single p 0 1) = 1 := by
  simp

private lemma telescoping_sub_lpShift_aux (lam : ℂ) (x : lp (fun _ : ℕ ↦ ℂ) p) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
        lam ^ n *
          ((lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) x) n =
      lam ^ (N + 1) * x N := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [pow_zero, one_mul, zero_add, pow_one, sub_apply, smul_apply, one_apply_eq_self,
      lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpShift_apply_zero,
      sub_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lpShift_apply_succ]
    ring

/-- The functional `phiLam p lam hlam` annihilates the range of `λ I - T`. -/
theorem phiLam_comp_sub_lpShift (lam : ℂ) (hlam : ‖lam‖ < 1) :
    (phiLam p lam hlam).comp
        (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) = 0 := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  rw [phiLam_apply]
  let A : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p := lam • 1 - lpShift p
  have hsum : HasSum (fun n : ℕ ↦ lam ^ n * (A x) n) (∑' n : ℕ, lam ^ n * (A x) n) :=
    (summable_pow_mul_apply p hlam (A x)).hasSum
  have htend1 :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), lam ^ n * (A x) n)
        atTop (𝓝 (∑' n : ℕ, lam ^ n * (A x) n)) :=
    hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend2 : Tendsto (fun N : ℕ ↦ lam ^ (N + 1) * x N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ ↦ ‖lam‖ ^ (N + 1) * ‖x‖)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (lp_p_ne_zero p) x N) (by positivity)
    · have ht : Tendsto (fun N : ℕ ↦ ‖lam‖ ^ N) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam) hlam
      simpa using (ht.comp (tendsto_add_atTop_nat 1)).mul tendsto_const_nhds
  have heq :
      (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), lam ^ n * (A x) n) =
        fun N : ℕ ↦ lam ^ (N + 1) * x N :=
    funext (telescoping_sub_lpShift_aux p lam x)
  rw [heq] at htend1
  exact tendsto_nhds_unique htend1 htend2

private lemma lpBackwardShift_pow_apply (m : ℕ) (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    ((lpBackwardShift p ^ m) y) n = y (n + m) := by
  induction m generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, lpBackwardShift_apply, ih, Nat.add_assoc, Nat.add_comm 1 k]

private lemma norm_lpBackwardShift_pow_apply_le (k : ℕ) (y : lp (fun _ : ℕ ↦ ℂ) p) :
    ‖((lpBackwardShift p) ^ k) y‖ ≤ ‖y‖ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (norm_lpBackwardShift_apply_le p _).trans ih

private lemma summable_norm_interiorResolventOp_apply {lam : ℂ} (hlam : ‖lam‖ < 1)
    (y : lp (fun _ : ℕ ↦ ℂ) p) :
    Summable fun k : ℕ ↦ ‖lam ^ k • ((lpBackwardShift p) ^ (k + 1)) y‖ := by
  have hsum : Summable fun k : ℕ ↦ ‖lam‖ ^ k * ‖y‖ :=
    (summable_geometric_of_lt_one (norm_nonneg lam) hlam).mul_right ‖y‖
  refine hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_smul, norm_pow]
  exact mul_le_mul_of_nonneg_left (norm_lpBackwardShift_pow_apply_le p (k + 1) y) (by positivity)

private lemma summable_interiorResolventOp_apply {lam : ℂ} (hlam : ‖lam‖ < 1)
    (y : lp (fun _ : ℕ ↦ ℂ) p) :
    Summable fun k : ℕ ↦ lam ^ k • ((lpBackwardShift p) ^ (k + 1)) y :=
  (summable_norm_interiorResolventOp_apply p hlam y).of_norm

private lemma norm_tsum_interiorResolventOp_le {lam : ℂ} (hlam : ‖lam‖ < 1)
    (y : lp (fun _ : ℕ ↦ ℂ) p) :
    ‖∑' k : ℕ, lam ^ k • ((lpBackwardShift p) ^ (k + 1)) y‖ ≤ (1 - ‖lam‖)⁻¹ * ‖y‖ := by
  have hsum : Summable fun k : ℕ ↦ ‖lam‖ ^ k * ‖y‖ :=
    (summable_geometric_of_lt_one (norm_nonneg lam) hlam).mul_right ‖y‖
  calc ‖∑' k : ℕ, lam ^ k • ((lpBackwardShift p) ^ (k + 1)) y‖
      ≤ ∑' k : ℕ, ‖lam ^ k • ((lpBackwardShift p) ^ (k + 1)) y‖ :=
        norm_tsum_le_tsum_norm (summable_norm_interiorResolventOp_apply p hlam y)
    _ ≤ ∑' k : ℕ, ‖lam‖ ^ k * ‖y‖ := by
        refine (summable_norm_interiorResolventOp_apply p hlam y).tsum_le_tsum (fun k ↦ ?_) hsum
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left (norm_lpBackwardShift_pow_apply_le p (k + 1) y)
          (by positivity)
    _ = (∑' k : ℕ, ‖lam‖ ^ k) * ‖y‖ := tsum_mul_right
    _ = (1 - ‖lam‖)⁻¹ * ‖y‖ := by
        rw [tsum_geometric_of_lt_one (norm_nonneg lam) hlam]

/-- The interior-disk backward-shift resolvent operator
$y \mapsto \sum_{k=0}^\infty \lambda^k B^{k+1} y$ on $\ell^p$ for $|\lambda| < 1$, where $B$ is
the backward shift `lpBackwardShift p`. -/
def interiorResolventOp (lam : ℂ) (hlam : ‖lam‖ < 1) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ∑' k : ℕ, lam ^ k • ((lpBackwardShift p) ^ (k + 1)) y
      map_add' := fun x y ↦ by
        simp only [map_add, smul_add]
        exact (summable_interiorResolventOp_apply p hlam x).tsum_add
          (summable_interiorResolventOp_apply p hlam y)
      map_smul' := fun c y ↦ by
        simp only [map_smul, smul_comm _ c, RingHom.id_apply]
        exact ((summable_interiorResolventOp_apply p hlam y).hasSum.const_smul c).tsum_eq }
    (1 - ‖lam‖)⁻¹ (norm_tsum_interiorResolventOp_le p hlam)

/-- Coordinate formula for `interiorResolventOp`:
`(interiorResolventOp p lam hlam y) n = ∑' k, lam ^ k * y (n + k + 1)`. -/
theorem interiorResolventOp_apply (lam : ℂ) (hlam : ‖lam‖ < 1)
    (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    interiorResolventOp p lam hlam y n = ∑' k : ℕ, lam ^ k * y (n + k + 1) := by
  let L : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) p n
  have hL : L (interiorResolventOp p lam hlam y) =
      ∑' k : ℕ, L (lam ^ k • ((lpBackwardShift p) ^ (k + 1)) y) :=
    L.map_tsum (summable_interiorResolventOp_apply p hlam y)
  simpa [L, lpBackwardShift_pow_apply, Nat.add_assoc] using hL

private lemma summable_shift_pow_mul_apply {lam : ℂ} (hlam : ‖lam‖ < 1)
    (y : lp (fun _ : ℕ ↦ ℂ) p) (n : ℕ) :
    Summable fun k : ℕ ↦ lam ^ k * y (n + k + 1) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg lam) hlam).mul_right ‖y‖) fun k ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (lp_p_ne_zero p) y _) (by positivity)

/-- Explicit splitting identity on the open unit disk $|\lambda| < 1$:
$(\lambda I - T)(-R_\lambda y) + \varphi_\lambda(y) e_0 = y$. -/
theorem sub_lpShift_neg_interiorResolventOp_add (lam : ℂ) (hlam : ‖lam‖ < 1)
    (y : lp (fun _ : ℕ ↦ ℂ) p) :
    (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p)
        (-interiorResolventOp p lam hlam y) +
      phiLam p lam hlam y • lp.single p 0 1 = y := by
  ext n
  cases n with
  | zero =>
    simp only [lp.coeFn_add, Pi.add_apply, sub_apply, smul_apply, one_apply_eq_self, map_neg,
      lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_neg, Pi.neg_apply,
      smul_eq_mul, lpShift_apply_zero, sub_zero, lp.coeFn_single, Pi.single_apply, ↓reduceIte,
      mul_one, interiorResolventOp_apply, phiLam_apply]
    have hsplit := (summable_pow_mul_apply p hlam y).tsum_eq_zero_add
    rw [hsplit]
    have hshift :
        ∑' k : ℕ, lam ^ (k + 1) * y (k + 1) = lam * ∑' k : ℕ, lam ^ k * y (0 + k + 1) := by
      rw [← tsum_mul_left]
      congr 1
      funext k
      rw [pow_succ', zero_add, mul_assoc]
    rw [pow_zero, one_mul, hshift]
    ring
  | succ k =>
    simp only [lp.coeFn_add, Pi.add_apply, sub_apply, smul_apply, one_apply_eq_self, map_neg,
      lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_neg, Pi.neg_apply,
      smul_eq_mul, lpShift_apply_succ, lp.coeFn_single, Pi.single_apply, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte, mul_zero, add_zero, interiorResolventOp_apply]
    have hsplit := (summable_shift_pow_mul_apply p hlam y k).tsum_eq_zero_add
    rw [hsplit]
    have hshift :
        ∑' m : ℕ, lam ^ (m + 1) * y (k + (m + 1) + 1) =
          lam * ∑' m : ℕ, lam ^ m * y (k + 1 + m + 1) := by
      rw [← tsum_mul_left]
      congr 1
      funext m
      rw [pow_succ', mul_assoc, show k + (m + 1) + 1 = k + 1 + m + 1 by omega]
    rw [pow_zero, one_mul, Nat.add_zero, hshift]
    ring

/-- For $|\lambda| < 1$, the operator $\lambda I - T$ is injective on $\ell^p$. -/
theorem injective_sub_lpShift {lam : ℂ} (hlam : ‖lam‖ < 1) :
    Function.Injective
      (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hstep (n : ℕ) : x n = lam * x (n + 1) := by
    have h := congrArg (fun f : lp (fun _ : ℕ ↦ ℂ) p ↦ f (n + 1)) hx
    simp only [sub_apply, smul_apply, one_apply_eq_self, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lpShift_apply_succ, lp.coeFn_zero, Pi.zero_apply] at h
    exact (sub_eq_zero.mp h).symm
  have hpow (n k : ℕ) : x n = lam ^ k * x (n + k) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ih, hstep (n + m), pow_succ, mul_assoc, Nat.add_assoc]
  ext n
  have hbd (k : ℕ) : ‖x n‖ ≤ ‖lam‖ ^ k * ‖x‖ := by
    calc ‖x n‖ = ‖lam ^ k * x (n + k)‖ := by rw [hpow n k]
      _ = ‖lam‖ ^ k * ‖x (n + k)‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖lam‖ ^ k * ‖x‖ :=
          mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (lp_p_ne_zero p) x _) (by positivity)
  have htend : Tendsto (fun k : ℕ ↦ ‖lam‖ ^ k * ‖x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg lam) hlam).mul
      tendsto_const_nhds
  have hle0 : ‖x n‖ ≤ 0 := ge_of_tendsto htend (Eventually.of_forall hbd)
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-- For $|\lambda| < 1$, the range of $\lambda I - T$ coincides with $\ker(\varphi_\lambda)$. -/
theorem range_sub_lpShift_eq_ker_phiLam (lam : ℂ) (hlam : ‖lam‖ < 1) :
    LinearMap.range
        (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p).toLinearMap =
      LinearMap.ker (phiLam p lam hlam).toLinearMap := by
  ext y
  rw [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨x, rfl⟩
    exact DFunLike.congr_fun (phiLam_comp_sub_lpShift p lam hlam) x
  · intro hy
    refine ⟨-interiorResolventOp p lam hlam y, ?_⟩
    have hid := sub_lpShift_neg_interiorResolventOp_add p lam hlam y
    rwa [hy, zero_smul, add_zero] at hid

/-- For $|\lambda| < 1$, the range of $\lambda I - T$ is closed in $\ell^p$. -/
theorem isClosed_range_sub_lpShift (lam : ℂ) (hlam : ‖lam‖ < 1) :
    IsClosed
      (LinearMap.range
        (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p).toLinearMap :
        Set (lp (fun _ : ℕ ↦ ℂ) p)) := by
  rw [range_sub_lpShift_eq_ker_phiLam]
  exact (phiLam p lam hlam).isClosed_ker

end

end InteriorResolvent

section LemmaH0H2AndExactness

noncomputable section

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Lemma `lemH0H2` (`main.tex:1398-1403`): for $|\lambda| < 1$, both $H^0(\lambda)$ and
$H^2(\lambda)$ of the left complex $\mathcal{L}_\lambda(T, S)$ vanish. -/
theorem lemma_lemH0H2 {q : ℂ} (hq : ‖q‖ ≤ 1) (hq0 : q ≠ 0) {lam : ℂ} (hlam : ‖lam‖ < 1) :
    Subsingleton
        (leftComplex q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) lam).H0 ∧
      Subsingleton
        (leftComplex q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) lam).H2 := by
  refine ⟨subsingleton_leftComplex_H0 p hq hq0 lam, ?_⟩
  rw [BanachComplex.ThreeTermComplex.subsingleton_h2_iff_surjective]
  intro y
  refine ⟨(-interiorResolventOp p lam hlam y, -(phiLam p lam hlam y) • lp.single p 0 1), ?_⟩
  rw [leftComplex_d1, map_smul, lpDiagQ_single, pow_zero, one_mul, neg_smul, sub_neg_eq_add]
  simpa only [sub_apply, smul_apply, one_apply_eq_self] using
    sub_lpShift_neg_interiorResolventOp_add p lam hlam y

private lemma norm_mul_lt_one_of_le_of_lt {q lam : ℂ} (hq : ‖q‖ ≤ 1) (hlam : ‖lam‖ < 1) :
    ‖q * lam‖ < 1 := by
  rw [norm_mul]
  calc ‖q‖ * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg lam)
    _ = ‖lam‖ := one_mul _
    _ < 1 := hlam

private lemma phiLam_lpDiagQ {q lam : ℂ} (hq : ‖q‖ ≤ 1) (hlam : ‖lam‖ < 1)
    (η : lp (fun _ : ℕ ↦ ℂ) p) :
    phiLam p lam hlam (lpDiagQ p q hq η) =
      phiLam p (q * lam) (norm_mul_lt_one_of_le_of_lt hq hlam) η := by
  simp only [phiLam_apply, lpDiagQ_apply]
  congr 1
  funext n
  rw [mul_pow]
  ring

/-- For every $1 \le p \le \infty$, nonzero $q$ with $|q| \le 1$, and $|\lambda| < 1$, the left
complex $\mathcal{L}_\lambda(T, S)$ is exact. -/
theorem isExact_leftComplex_of_norm_lt_one {q : ℂ} (hq : ‖q‖ ≤ 1) (hq0 : q ≠ 0) {lam : ℂ}
    (hlam : ‖lam‖ < 1) :
    (leftComplex q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) lam).IsExact := by
  let K := leftComplex q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0) lam
  have h02 := lemma_lemH0H2 p hq hq0 hlam
  rw [BanachComplex.ThreeTermComplex.isExact_def]
  refine ⟨(BanachComplex.ThreeTermComplex.subsingleton_h0_iff_injective K).mp h02.1,
    le_antisymm K.range_d0_le_ker_d1 ?_,
    (BanachComplex.ThreeTermComplex.subsingleton_h2_iff_surjective K).mp h02.2⟩
  rintro ⟨ζ, η⟩ hker
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, leftComplex_d1] at hker
  have hTζ : (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p) ζ =
      lpDiagQ p q hq η := by
    simpa only [sub_apply, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hker
  have hqlam : ‖q * lam‖ < 1 := norm_mul_lt_one_of_le_of_lt hq hlam
  have hphi0 : phiLam p (q * lam) hqlam η = 0 := by
    rw [← phiLam_lpDiagQ p hq hlam η, ← hTζ]
    exact DFunLike.congr_fun (phiLam_comp_sub_lpShift p lam hlam) ζ
  let u : lp (fun _ : ℕ ↦ ℂ) p := -interiorResolventOp p (q * lam) hqlam η
  let θ : lp (fun _ : ℕ ↦ ℂ) p := q • u
  have hu : (q * lam) • u - lpShift p u = η := by
    have hid := sub_lpShift_neg_interiorResolventOp_add p (q * lam) hqlam η
    simpa only [u, hphi0, zero_smul, add_zero, sub_apply, smul_apply, one_apply_eq_self] using hid
  have hθ2 : lam • θ - q⁻¹ • lpShift p θ = η := by
    dsimp only [θ]
    rw [map_smul, smul_smul, smul_smul, inv_mul_cancel₀ hq0, one_smul, mul_comm lam q]
    exact hu
  have hθ1 : lpDiagQ p q hq θ = ζ := by
    apply injective_sub_lpShift p hlam
    have hd10 := K.d1_d0 θ
    rw [leftComplex_d0, leftComplex_d1, hθ2] at hd10
    have h1 : (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p)
        (lpDiagQ p q hq θ) = lpDiagQ p q hq η := by
      simpa only [sub_apply, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hd10
    rw [h1, hTζ]
  refine ⟨θ, ?_⟩
  change K.d0 θ = (ζ, η)
  rw [leftComplex_d0]
  exact Prod.ext hθ1 hθ2

/-- The open unit disk is disjoint from the left spectrum $\sigma_l(T, S)$ on $\ell^p$. -/
theorem openDisk_disjoint_leftSpectrum {q : ℂ} (hq : ‖q‖ ≤ 1) (hq0 : q ≠ 0) :
    Disjoint (openDisk 1)
      (leftSpectrum q (lpShift p) (lpDiagQ p q hq) (lpShift_comp_lpDiagQ p hq hq0)) := by
  rw [Set.disjoint_left]
  intro lam hlam hmem
  rw [mem_openDisk_iff] at hlam
  rw [mem_leftSpectrum_iff] at hmem
  exact hmem (isExact_leftComplex_of_norm_lt_one p hq hq0 hlam)

end

end LemmaH0H2AndExactness

section Remark51AndCounterexample

noncomputable section

/-- The geometric vector $\eta_\lambda = \sum_{n=0}^\infty (\lambda / q)^n e_n \in \ell^p$ for
$|\lambda| < |q|$ (Remark 5.1, `main.tex:1430-1431`). -/
def etaLam (p : ℝ≥0∞) [Fact (1 ≤ p)] {q lam : ℂ} (hlam_q : ‖lam‖ < ‖q‖) :
    lp (fun _ : ℕ ↦ ℂ) p :=
  have hq_pos : 0 < ‖q‖ := (norm_nonneg lam).trans_lt hlam_q
  ⟨fun n ↦ (lam / q) ^ n, Memℓp.of_norm_le_geometric (r := ‖lam / q‖) (C := 1)
    (norm_nonneg _) (by rw [norm_div]; exact (div_lt_one hq_pos).mpr hlam_q)
    (fun n ↦ by rw [one_mul, norm_pow]) (lp_p_ne_zero p)⟩

@[simp] theorem etaLam_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] {q lam : ℂ} (hlam_q : ‖lam‖ < ‖q‖) (n : ℕ) :
    etaLam p hlam_q n = (lam / q) ^ n := by
  rfl

/-- The dual geometric vector $\zeta_\lambda = \sum_{n=0}^\infty (\lambda^*)^n e_n \in \ell^r$ for
$|\lambda| < 1$. -/
def zetaLam (r : ℝ≥0∞) [Fact (1 ≤ r)] {lam : ℂ} (hlam : ‖lam‖ < 1) :
    lp (fun _ : ℕ ↦ ℂ) r :=
  ⟨fun n ↦ (star lam) ^ n, Memℓp.of_norm_le_geometric (r := ‖lam‖) (C := 1)
    (norm_nonneg lam) hlam (fun n ↦ by rw [one_mul, norm_pow, norm_star]) (lp_p_ne_zero r)⟩

@[simp] theorem zetaLam_apply (r : ℝ≥0∞) [Fact (1 ≤ r)] {lam : ℂ} (hlam : ‖lam‖ < 1) (n : ℕ) :
    zetaLam r hlam n = (star lam) ^ n := by
  rfl

/-- Corrected Remark 5.1 duality pairing (`main.tex:1431-1433`):
for Hölder conjugate exponents `r` and `p` (`p ≠ ∞`), `|q| ≤ 1`, and `|λ| < |q|`, the canonical
duality pairing of `ζ_λ ∈ ℓ^r` with `S η_λ ∈ ℓ^p` equals `∑' n, |λ|^(2n)`. -/
theorem dualEquiv_zetaLam_lpDiagQ_etaLam {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate r p] (hp_top : p ≠ ∞) {q lam : ℂ} (hq : ‖q‖ ≤ 1)
    (hlam_q : ‖lam‖ < ‖q‖) :
    lp.dualEquiv ℂ ℕ r p hp_top (zetaLam r (hlam_q.trans_le hq))
        (lpDiagQ p q hq (etaLam p hlam_q)) =
      ∑' n : ℕ, ((‖lam‖ ^ 2 : ℝ) : ℂ) ^ n := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp ((norm_nonneg lam).trans_lt hlam_q)
  rw [lp.dualEquiv_apply]
  congr 1
  funext n
  simp only [zetaLam_apply, lpDiagQ_apply, etaLam_apply, div_pow,
    mul_div_cancel₀ _ (pow_ne_zero n hq0)]
  rw [← mul_pow, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

/-- Closed-form value `(1 - |λ|^2)⁻¹ ≥ 1` of the Remark 5.1 duality pairing. -/
theorem dualEquiv_zetaLam_lpDiagQ_etaLam_eq_inv {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate r p] (hp_top : p ≠ ∞) {q lam : ℂ} (hq : ‖q‖ ≤ 1)
    (hlam_q : ‖lam‖ < ‖q‖) :
    lp.dualEquiv ℂ ℕ r p hp_top (zetaLam r (hlam_q.trans_le hq))
        (lpDiagQ p q hq (etaLam p hlam_q)) = (((1 - ‖lam‖ ^ 2)⁻¹ : ℝ) : ℂ) ∧
      1 ≤ (1 - ‖lam‖ ^ 2)⁻¹ := by
  have hlam : ‖lam‖ < 1 := hlam_q.trans_le hq
  have hsq_lt : ‖lam‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg lam]
  refine ⟨?_, ?_⟩
  · rw [dualEquiv_zetaLam_lpDiagQ_etaLam hp_top hq hlam_q]
    rw [tsum_geometric_of_norm_lt_one]
    · norm_cast
    · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq_lt
  · rw [one_le_inv₀ (by linarith)]
    linarith [sq_nonneg ‖lam‖]

/-- Remark 5.1 consequence (`main.tex:1435-1437`): for `|λ| < |q| ≤ 1`,
$S \eta_\lambda \notin \mathrm{im}(\lambda I - T)$. -/
theorem lpDiagQ_etaLam_notMem_range_sub_lpShift (p : ℝ≥0∞) [Fact (1 ≤ p)] {q lam : ℂ}
    (hq : ‖q‖ ≤ 1) (hlam_q : ‖lam‖ < ‖q‖) :
    lpDiagQ p q hq (etaLam p hlam_q) ∉
      LinearMap.range
        (lam • (1 : lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p) - lpShift p).toLinearMap := by
  have hlam : ‖lam‖ < 1 := hlam_q.trans_le hq
  have hq0 : q ≠ 0 := norm_pos_iff.mp ((norm_nonneg lam).trans_lt hlam_q)
  rw [range_sub_lpShift_eq_ker_phiLam p lam hlam, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    phiLam_apply]
  have heval :
      ∑' n : ℕ, lam ^ n * lpDiagQ p q hq (etaLam p hlam_q) n = (1 - lam ^ 2)⁻¹ := by
    have hterm :
        (fun n : ℕ ↦ lam ^ n * lpDiagQ p q hq (etaLam p hlam_q) n) = fun n : ℕ ↦ (lam ^ 2) ^ n := by
      funext n
      simp only [lpDiagQ_apply, etaLam_apply, div_pow, mul_div_cancel₀ _ (pow_ne_zero n hq0)]
      rw [← mul_pow, sq]
    rw [hterm]
    refine tsum_geometric_of_norm_lt_one ?_
    rw [norm_pow]
    nlinarith [norm_nonneg lam]
  rw [heval]
  refine inv_ne_zero (sub_ne_zero.mpr fun h1 ↦ ?_)
  have hn : ‖lam‖ ^ 2 = 1 := by
    rw [← norm_pow, ← h1, norm_one]
  nlinarith [norm_nonneg lam]

/-- Counterexample for Remark 5.1 (`main.tex:1432-1433`): for any $0 < |\lambda| < |q| < 1$,
$\sum_{n \ge 0} |\lambda|^{2n} \ne \sum_{n \ge 0} |\lambda|^n$, refuting the literal exponent
$|\lambda|^n$ written in the paper. -/
theorem erratum_remark51_counterexample {q lam : ℂ} (hlam_pos : 0 < ‖lam‖) (hlam_q : ‖lam‖ < ‖q‖)
    (hq_lt : ‖q‖ < 1) :
    (∑' n : ℕ, ‖lam‖ ^ (2 * n)) ≠ (∑' n : ℕ, ‖lam‖ ^ n) := by
  have hlam : ‖lam‖ < 1 := hlam_q.trans hq_lt
  have hsq_lt : ‖lam‖ ^ 2 < 1 := by nlinarith
  have h1 : ∑' n : ℕ, ‖lam‖ ^ (2 * n) = (1 - ‖lam‖ ^ 2)⁻¹ := by
    have hpow : (fun n : ℕ ↦ ‖lam‖ ^ (2 * n)) = fun n : ℕ ↦ (‖lam‖ ^ 2) ^ n := by
      funext n; rw [pow_mul]
    rw [hpow, tsum_geometric_of_lt_one (sq_nonneg _) hsq_lt]
  have h2 : ∑' n : ℕ, ‖lam‖ ^ n = (1 - ‖lam‖)⁻¹ :=
    tsum_geometric_of_lt_one (norm_nonneg lam) hlam
  rw [h1, h2]
  intro heq
  have hden : 1 - ‖lam‖ ^ 2 = 1 - ‖lam‖ := inv_injective heq
  nlinarith

/-- Direct `lp.dualEquiv` form of the Remark 5.1 counterexample (`main.tex:1432-1433`):
for any $0 < |\lambda| < |q| < 1$ and Hölder conjugate exponents $r, p$ ($p < \infty$),
$\langle S \eta_\lambda, \zeta_\lambda \rangle \ne \sum_{n \ge 0} |\lambda|^n$. -/
theorem erratum_remark51_dualEquiv_ne {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [ENNReal.HolderConjugate r p] (hp_top : p ≠ ∞) {q lam : ℂ} (hlam_pos : 0 < ‖lam‖)
    (hlam_q : ‖lam‖ < ‖q‖) (hq_lt : ‖q‖ < 1) :
    lp.dualEquiv ℂ ℕ r p hp_top (zetaLam r (hlam_q.trans hq_lt))
        (lpDiagQ p q hq_lt.le (etaLam p hlam_q)) ≠
      (((∑' n : ℕ, ‖lam‖ ^ n : ℝ)) : ℂ) := by
  rw [dualEquiv_zetaLam_lpDiagQ_etaLam hp_top hq_lt.le hlam_q]
  have hreal : (((∑' n : ℕ, ‖lam‖ ^ (2 * n) : ℝ)) : ℂ) =
      ∑' n : ℕ, ((‖lam‖ ^ 2 : ℝ) : ℂ) ^ n := by
    have hpow : (fun n : ℕ ↦ ‖lam‖ ^ (2 * n)) = fun n : ℕ ↦ (‖lam‖ ^ 2) ^ n := by
      funext n; rw [pow_mul]
    rw [hpow, Complex.ofReal_tsum]
    congr 1
    funext n
    rw [Complex.ofReal_pow]
  rw [← hreal]
  intro hEq
  exact erratum_remark51_counterexample hlam_pos hlam_q hq_lt (Complex.ofReal_injective hEq)

end

end Remark51AndCounterexample

section HilbertSpaceMLamAndLemH1

noncomputable section

/-- The vector $\zeta_{\lambda q} = \sum_{n=0}^\infty (q^* \lambda^*)^n e_n \in \ell^2$ for
$|\lambda| < 1$ and $|q| < 1$ (`main.tex:1445-1446`). -/
def zetaLamQ (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ (star (q * lam)) ^ n, Memℓp.of_norm_le_geometric (r := ‖q * lam‖) (C := 1)
    (norm_nonneg _) (norm_mul_lt_one_of_le_of_lt hq.le hlam)
    (fun n ↦ by rw [one_mul, norm_pow, norm_star]) (by norm_num)⟩

@[simp] theorem zetaLamQ_apply (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    zetaLamQ lam q hlam hq n = (star (q * lam)) ^ n := by
  rfl

/-- Orthogonal complement $\{\zeta_{\lambda q}\}^\perp \subseteq \ell^2$ (`main.tex:1447-1448`). -/
def zetaLamQPerp (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1) :
    Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  LinearMap.ker (innerSL ℂ (zetaLamQ lam q hlam hq)).toLinearMap

@[simp] theorem mem_zetaLamQPerp_iff (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    η ∈ zetaLamQPerp lam q hlam hq ↔ inner ℂ η (zetaLamQ lam q hlam hq) = 0 := by
  change inner ℂ (zetaLamQ lam q hlam hq) η = 0 ↔ inner ℂ η (zetaLamQ lam q hlam hq) = 0
  exact inner_eq_zero_symm

private lemma inner_zetaLamQ_eq_phiLam (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    inner ℂ (zetaLamQ lam q hlam hq) η =
      phiLam 2 (q * lam) (norm_mul_lt_one_of_le_of_lt hq.le hlam) η := by
  rw [lp.inner_eq_tsum, phiLam_apply]
  congr 1
  funext n
  rw [RCLike.inner_apply, zetaLamQ_apply, starRingEnd_apply, star_pow, star_star, mul_comm]

/-- Membership in $\{\zeta_{\lambda q}\}^\perp$ is equivalent to vanishing of
$\varphi_{q\lambda}(\eta)$. -/
theorem mem_zetaLamQPerp_iff_phiLam (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    η ∈ zetaLamQPerp lam q hlam hq ↔
      phiLam 2 (q * lam) (by rw [norm_mul]; nlinarith [norm_nonneg q, norm_nonneg lam]) η = 0 := by
  change inner ℂ (zetaLamQ lam q hlam hq) η = 0 ↔ _
  rw [inner_zetaLamQ_eq_phiLam]

private lemma memℓp_tailSeq (η : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    Memℓp (fun k : ℕ ↦ if n < k then η k else 0) 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine memℓp_gen (((lp.memℓp η).summable h2).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_)
  split_ifs
  · exact le_rfl
  · simp

/-- The $n$th Fourier tail-sum $\eta_n = \sum_{k=n+1}^\infty \eta_k e_k \in \ell^2$
(`main.tex:1443-1444`). -/
def tailSeq (η : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ if n < k then η k else 0, memℓp_tailSeq η n⟩

@[simp] theorem tailSeq_apply (η : lp (fun _ : ℕ ↦ ℂ) 2) (n k : ℕ) :
    tailSeq η n k = if n < k then η k else 0 := by
  rfl

private lemma lpShift_pow_apply (m : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    ((lpShift 2 ^ m) x) k = if m ≤ k then x (k - m) else 0 := by
  induction m generalizing k with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases k with
    | zero => simp
    | succ j =>
      simp only [lpShift_apply_succ, ih, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private lemma inner_shift_zetaLamQ_tailSeq (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (η : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    inner ℂ ((lpShift 2 ^ (n + 1)) (zetaLamQ lam q hlam hq)) (tailSeq η n) =
      interiorResolventOp 2 (q * lam) (norm_mul_lt_one_of_le_of_lt hq.le hlam) η n := by
  rw [lp.inner_eq_tsum, interiorResolventOp_apply]
  have h1 :
      (fun k : ℕ ↦ inner ℂ (((lpShift 2 ^ (n + 1)) (zetaLamQ lam q hlam hq)) k) (tailSeq η n k)) =
        fun k : ℕ ↦ if n + 1 ≤ k then (q * lam) ^ (k - (n + 1)) * η k else 0 := by
    funext k
    rw [RCLike.inner_apply, lpShift_pow_apply, tailSeq_apply]
    by_cases hk : n + 1 ≤ k
    · have hnk : n < k := Nat.lt_of_succ_le hk
      simp only [hk, ↓reduceIte, hnk, zetaLamQ_apply, starRingEnd_apply, star_pow, star_star,
        mul_comm]
    · have hnk : ¬ n < k := fun h ↦ hk (Nat.succ_le_of_lt h)
      simp only [hk, ↓reduceIte, hnk, map_zero, mul_zero]
  rw [h1]
  have hsum :
      Summable fun k : ℕ ↦ if n + 1 ≤ k then (q * lam) ^ (k - (n + 1)) * η k else 0 := by
    rw [← h1]
    exact lp.summable_inner _ _
  rw [← hsum.sum_add_tsum_nat_add (n + 1)]
  have hzero :
      ∑ k ∈ Finset.range (n + 1),
          (if n + 1 ≤ k then (q * lam) ^ (k - (n + 1)) * η k else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hlt : ¬ n + 1 ≤ k := not_le.mpr (Finset.mem_range.mp hk)
    simp [hlt]
  rw [hzero, zero_add]
  congr 1
  funext k
  have hle : n + 1 ≤ k + (n + 1) := Nat.le_add_left _ _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, Nat.add_sub_cancel,
    show k + (n + 1) = n + k + 1 by omega]

private lemma norm_inner_tailSeq_eq (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (η : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    ‖inner ℂ (tailSeq η n) ((lpShift 2 ^ (n + 1)) (zetaLamQ lam q hlam hq))‖ =
      ‖interiorResolventOp 2 (q * lam) (norm_mul_lt_one_of_le_of_lt hq.le hlam) η n‖ := by
  rw [norm_inner_symm, inner_shift_zetaLamQ_tailSeq]

/-- The quadratic functional
$\epsilon_\lambda(\eta) = \sum_{n \ge 0} |(\eta_n, T^{n+1} \zeta_{\lambda q})|^2$ on $\ell^2$
(`main.tex:1451-1452`). -/
def epsilonLam (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1) (η : lp (fun _ : ℕ ↦ ℂ) 2) : ℝ :=
  ∑' n : ℕ, ‖inner ℂ (tailSeq η n) ((lpShift 2 ^ (n + 1)) (zetaLamQ lam q hlam hq))‖ ^ 2

theorem epsilonLam_def (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1) (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    epsilonLam lam q hlam hq η =
      ∑' n : ℕ, ‖inner ℂ (tailSeq η n) ((lpShift 2 ^ (n + 1)) (zetaLamQ lam q hlam hq))‖ ^ 2 := by
  rfl

private lemma summable_norm_inner_tailSeq_sq (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (η : lp (fun _ : ℕ ↦ ℂ) 2) :
    Summable fun n : ℕ ↦
      ‖inner ℂ (tailSeq η n) ((lpShift 2 ^ (n + 1)) (zetaLamQ lam q hlam hq))‖ ^ 2 := by
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum :=
    (lp.memℓp (interiorResolventOp 2 (q * lam) (norm_mul_lt_one_of_le_of_lt hq.le hlam) η)).summable
      h2
  simpa only [norm_inner_tailSeq_eq, ENNReal.toReal_ofNat, Real.rpow_two] using hsum

/-- The subspace
$M_\lambda = \{ \eta \in \{\zeta_{\lambda q}\}^\perp : \epsilon_\lambda(\eta) < \infty \}$
of $\{\zeta_{\lambda q}\}^\perp$ (`main.tex:1450-1469`). -/
def subspaceMLam (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1) :
    Submodule ℂ (zetaLamQPerp lam q hlam hq) where
  carrier := {η | Summable fun n : ℕ ↦
    ‖inner ℂ (tailSeq η.1 n) ((lpShift 2 ^ (n + 1)) (zetaLamQ lam q hlam hq))‖ ^ 2}
  zero_mem' := summable_norm_inner_tailSeq_sq lam q hlam hq 0
  add_mem' := fun {a b} _ _ ↦ summable_norm_inner_tailSeq_sq lam q hlam hq (a.1 + b.1)
  smul_mem' := fun c {a} _ ↦ summable_norm_inner_tailSeq_sq lam q hlam hq (c • a.1)

@[simp] theorem mem_subspaceMLam_iff (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (η : zetaLamQPerp lam q hlam hq) :
    η ∈ subspaceMLam lam q hlam hq ↔
      Summable fun n : ℕ ↦
        ‖inner ℂ (tailSeq η.1 n) ((lpShift 2 ^ (n + 1)) (zetaLamQ lam q hlam hq))‖ ^ 2 :=
  Iff.rfl

/-- Because `interiorResolventOp 2 (q * lam)` is bounded on $\ell^2$, every element of
$\{\zeta_{\lambda q}\}^\perp$ has finite $\epsilon_\lambda$-energy, i.e. $M_\lambda = \top$. -/
theorem subspaceMLam_eq_top (lam q : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1) :
    subspaceMLam lam q hlam hq = ⊤ := by
  rw [eq_top_iff]
  intro η _
  exact summable_norm_inner_tailSeq_sq lam q hlam hq η.1

private def geomWitnessSeq (lam q z : ℂ) : ℕ → ℂ
  | 0 => -(z * q * lam) / (1 - z * q * lam)
  | n + 1 => z ^ (n + 1)

private lemma memℓp_geomWitnessSeq (lam q z : ℂ) (hz : ‖z‖ < 1) :
    Memℓp (geomWitnessSeq lam q z) 2 := by
  refine memℓp_gen ?_
  rw [← summable_nat_add_iff 1]
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hgeom : Summable fun n : ℕ ↦ ‖z‖ ^ 2 * (‖z‖ ^ 2) ^ n :=
    (summable_geometric_of_lt_one (sq_nonneg _) hsq).mul_left (‖z‖ ^ 2)
  refine hgeom.congr fun n ↦ ?_
  simp only [geomWitnessSeq, ENNReal.toReal_ofNat, Real.rpow_two, norm_pow]
  rw [← pow_succ', ← pow_mul, mul_comm 2 (n + 1), pow_mul]

/-- The explicit geometric test vector $\eta(z) = \sum_n \beta_n e_n \in \ell^2$ with
$\beta_0 = -zq\lambda/(1 - zq\lambda)$ and $\beta_n = z^n$ ($n \ge 1$) for $|z| < 1$
(`main.tex:1469-1472`). -/
def geomWitnessVec (lam q z : ℂ) (hz : ‖z‖ < 1) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨geomWitnessSeq lam q z, memℓp_geomWitnessSeq lam q z hz⟩

@[simp] theorem geomWitnessVec_apply_zero (lam q z : ℂ) (hz : ‖z‖ < 1) :
    geomWitnessVec lam q z hz 0 = -(z * q * lam) / (1 - z * q * lam) := by
  rfl

@[simp] theorem geomWitnessVec_apply_succ (lam q z : ℂ) (hz : ‖z‖ < 1) (n : ℕ) :
    geomWitnessVec lam q z hz (n + 1) = z ^ (n + 1) := by
  rfl

private lemma norm_zqlam_lt_one {lam q z : ℂ} (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    ‖z * q * lam‖ < 1 := by
  rw [norm_mul, norm_mul]
  have hqlam : ‖q‖ * ‖lam‖ ≤ 1 := by nlinarith [norm_nonneg q, norm_nonneg lam]
  calc ‖z‖ * ‖q‖ * ‖lam‖ = ‖z‖ * (‖q‖ * ‖lam‖) := by ring
    _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hqlam (norm_nonneg z)
    _ = ‖z‖ := mul_one _
    _ < 1 := hz

/-- The geometric test vector `geomWitnessVec` lies in $\{\zeta_{\lambda q}\}^\perp$
(`main.tex:1472-1473`). -/
theorem geomWitnessVec_mem_zetaLamQPerp (lam q z : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (hz : ‖z‖ < 1) :
    geomWitnessVec lam q z hz ∈ zetaLamQPerp lam q hlam hq := by
  rw [mem_zetaLamQPerp_iff_phiLam, phiLam_apply]
  have hqlam : ‖q * lam‖ < 1 := norm_mul_lt_one_of_le_of_lt hq.le hlam
  have hzqlam : ‖z * q * lam‖ < 1 := norm_zqlam_lt_one hlam hq hz
  rw [(summable_pow_mul_apply 2 hqlam (geomWitnessVec lam q z hz)).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, geomWitnessVec_apply_zero, geomWitnessVec_apply_succ]
  have hsum :
      ∑' n : ℕ, (q * lam) ^ (n + 1) * z ^ (n + 1) = (z * q * lam) * (1 - z * q * lam)⁻¹ := by
    have hterm :
        (fun n : ℕ ↦ (q * lam) ^ (n + 1) * z ^ (n + 1)) =
          fun n : ℕ ↦ (z * q * lam) * (z * q * lam) ^ n := by
      funext n
      rw [← mul_pow, pow_succ', show q * lam * z = z * q * lam by ring]
    rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hzqlam]
  rw [hsum, div_eq_mul_inv]
  ring

/-- The geometric test vector `geomWitnessVec` belongs to $M_\lambda$ (`main.tex:1469-1480`). -/
theorem geomWitnessVec_mem_subspaceMLam (lam q z : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (hz : ‖z‖ < 1) :
    (⟨geomWitnessVec lam q z hz, geomWitnessVec_mem_zetaLamQPerp lam q z hlam hq hz⟩ :
      zetaLamQPerp lam q hlam hq) ∈ subspaceMLam lam q hlam hq := by
  rw [subspaceMLam_eq_top]
  trivial

/-- Exact energy formula for the geometric test vector (`main.tex:1475-1479`):
$\epsilon_\lambda(\eta(z)) = \left|\frac{z}{1 - z q \lambda}\right|^2 \frac{1}{1 - |z|^2}$. -/
theorem epsilonLam_geomWitnessVec (lam q z : ℂ) (hlam : ‖lam‖ < 1) (hq : ‖q‖ < 1)
    (hz : ‖z‖ < 1) :
    epsilonLam lam q hlam hq (geomWitnessVec lam q z hz) =
      ‖z / (1 - z * q * lam)‖ ^ 2 * (1 - ‖z‖ ^ 2)⁻¹ := by
  have hzqlam : ‖z * q * lam‖ < 1 := norm_zqlam_lt_one hlam hq hz
  have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  rw [epsilonLam_def]
  have hterm (n : ℕ) :
      ‖inner ℂ (tailSeq (geomWitnessVec lam q z hz) n)
          ((lpShift 2 ^ (n + 1)) (zetaLamQ lam q hlam hq))‖ ^ 2 =
        ‖z / (1 - z * q * lam)‖ ^ 2 * (‖z‖ ^ 2) ^ n := by
    rw [norm_inner_tailSeq_eq, interiorResolventOp_apply]
    have hinner :
        ∑' k : ℕ, (q * lam) ^ k * geomWitnessVec lam q z hz (n + k + 1) =
          z ^ n * (z / (1 - z * q * lam)) := by
      have h1 :
          (fun k : ℕ ↦ (q * lam) ^ k * geomWitnessVec lam q z hz (n + k + 1)) =
            fun k : ℕ ↦ z ^ (n + 1) * (z * q * lam) ^ k := by
        funext k
        rw [geomWitnessVec_apply_succ, show n + k + 1 = (n + 1) + k by omega, pow_add]
        rw [show (z * q * lam) ^ k = (q * lam) ^ k * z ^ k by
          rw [← mul_pow]; congr 1; ring]
        ring
      rw [h1, tsum_mul_left, tsum_geometric_of_norm_lt_one hzqlam, pow_succ, div_eq_mul_inv,
        mul_assoc]
    rw [hinner, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_comm]
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hsq]

private lemma restored_zeta_coord {q lam : ℂ} (hq_lt : ‖q‖ < 1) (hlam_pos : 0 < ‖lam‖)
    (hlam_lt : ‖lam‖ < 1) {η : lp (fun _ : ℕ ↦ ℂ) 2}
    (hη : η ∈ zetaLamQPerp lam q hlam_lt hq_lt) (n : ℕ) :
    (-interiorResolventOp 2 lam hlam_lt (lpDiagQ 2 q hq_lt.le η)) n =
      (lam ^ (n + 1))⁻¹ * inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (η - tailSeq η n) := by
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  have hqlam : ‖q * lam‖ < 1 := norm_mul_lt_one_of_le_of_lt hq_lt.le hlam_lt
  have hη0 : inner ℂ (zetaLamQ lam q hlam_lt hq_lt) η = 0 :=
    inner_eq_zero_symm.mpr ((mem_zetaLamQPerp_iff lam q hlam_lt hq_lt η).mp hη)
  rw [inner_sub_right, hη0, zero_sub, lp.coeFn_neg, Pi.neg_apply, interiorResolventOp_apply]
  have htail :
      inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (tailSeq η n) =
        lam ^ (n + 1) * ∑' k : ℕ, lam ^ k * lpDiagQ 2 q hq_lt.le η (n + k + 1) := by
    rw [inner_zetaLamQ_eq_phiLam, phiLam_apply]
    have hsum := summable_pow_mul_apply 2 hqlam (tailSeq η n)
    rw [← hsum.sum_add_tsum_nat_add (n + 1)]
    have hzero :
        ∑ k ∈ Finset.range (n + 1), (q * lam) ^ k * tailSeq η n k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnk : ¬ n < k := not_lt.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      simp [tailSeq_apply, hnk]
    rw [hzero, zero_add, ← tsum_mul_left]
    congr 1
    funext k
    have hlt : n < k + (n + 1) := by omega
    rw [tailSeq_apply, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, lpDiagQ_apply,
      show k + (n + 1) = n + k + 1 by omega, mul_pow, pow_succ lam (n + k), pow_add lam n k,
      pow_succ lam n]
    ring
  rw [htail, mul_neg, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero (n + 1) hlam0), one_mul]

/-- Lemma `lemH1` (`main.tex:1486-1554`): for $0 < |\lambda| < 1$ and $|q| < 1$ on $\ell^2$,
there is a canonical topological isomorphism
$H^1(\lambda) \simeq \{\zeta_{\lambda q}\}^\perp / M_\lambda$. -/
theorem lemma_lemH1 {q : ℂ} (hq0 : q ≠ 0) (hq_lt : ‖q‖ < 1) {lam : ℂ} (hlam_pos : 0 < ‖lam‖)
    (hlam_lt : ‖lam‖ < 1) :
    Nonempty
      ((leftComplex q (lpShift 2) (lpDiagQ 2 q hq_lt.le)
          (lpShift_comp_lpDiagQ 2 hq_lt.le hq0) lam).H1 ≃L[ℂ]
        (zetaLamQPerp lam q hlam_lt hq_lt ⧸ subspaceMLam lam q hlam_lt hq_lt)) := by
  let K := leftComplex q (lpShift 2) (lpDiagQ 2 q hq_lt.le)
    (lpShift_comp_lpDiagQ 2 hq_lt.le hq0) lam
  let Ker := LinearMap.ker K.d1.toLinearMap
  let Perp := zetaLamQPerp lam q hlam_lt hq_lt
  let M := subspaceMLam lam q hlam_lt hq_lt
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp hlam_pos
  have hker_to_perp : ∀ v : Ker, v.1.2 ∈ Perp := by
    rintro ⟨⟨ζ, η⟩, hv⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, leftComplex_d1] at hv
    have hTζ : (lam • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - lpShift 2) ζ =
        lpDiagQ 2 q hq_lt.le η := by
      simpa only [sub_apply, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hv
    rw [mem_zetaLamQPerp_iff_phiLam, ← phiLam_lpDiagQ 2 hq_lt.le hlam_lt η, ← hTζ]
    exact DFunLike.congr_fun (phiLam_comp_sub_lpShift 2 lam hlam_lt) ζ
  let restoreZeta : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    -(interiorResolventOp 2 lam hlam_lt).comp (lpDiagQ 2 q hq_lt.le)
  have hperp_to_ker : ∀ η : Perp, (restoreZeta η.1, η.1) ∈ Ker := by
    intro η
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, leftComplex_d1]
    ext n
    have hcoord := restored_zeta_coord hq_lt hlam_pos hlam_lt η.2
    cases n with
    | zero =>
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        lpShift_apply_zero, sub_zero, lpDiagQ_apply, pow_zero, one_mul, lp.coeFn_zero,
        Pi.zero_apply]
      have h0 : restoreZeta η.1 0 = lam⁻¹ * η.1 0 := by
        have hc := hcoord 0
        have hdiff : η.1 - tailSeq η.1 0 = lp.single 2 0 (η.1 0) := by
          ext k
          cases k with
          | zero => simp [tailSeq_apply, lp.single_apply]
          | succ m => simp [tailSeq_apply, lp.single_apply]
        change (-interiorResolventOp 2 lam hlam_lt (lpDiagQ 2 q hq_lt.le η.1)) 0 = _
        rw [hc, hdiff, zero_add, pow_one, lp.inner_single_right, RCLike.inner_apply, zetaLamQ_apply,
          pow_zero, map_one, mul_one]
      rw [h0, ← mul_assoc, mul_inv_cancel₀ hlam0, one_mul, sub_self]
    | succ k =>
      simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        lpShift_apply_succ, lpDiagQ_apply, lp.coeFn_zero, Pi.zero_apply]
      have hstep :
          (η.1 - tailSeq η.1 (k + 1)) - (η.1 - tailSeq η.1 k) =
            lp.single 2 (k + 1) (η.1 (k + 1)) := by
        ext m
        simp only [lp.coeFn_sub, Pi.sub_apply, tailSeq_apply, lp.coeFn_single, Pi.single_apply]
        by_cases hm : m = k + 1
        · subst hm
          simp
        · by_cases hlt : k < m
          · have hlt2 : k + 1 < m := by omega
            simp [hm, hlt, hlt2]
          · have hlt2 : ¬ k + 1 < m := by omega
            simp [hm, hlt, hlt2]
      have hdiff_inner :
          inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (η.1 - tailSeq η.1 (k + 1)) -
              inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (η.1 - tailSeq η.1 k) =
            (q * lam) ^ (k + 1) * η.1 (k + 1) := by
        rw [← inner_sub_right, hstep, lp.inner_single_right, RCLike.inner_apply, zetaLamQ_apply,
          starRingEnd_apply, star_pow, star_star, mul_comm]
      have hc1 : restoreZeta η.1 (k + 1) =
          (lam ^ (k + 2))⁻¹ *
            inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (η.1 - tailSeq η.1 (k + 1)) := hcoord (k + 1)
      have hc0 : restoreZeta η.1 k =
          (lam ^ (k + 1))⁻¹ *
            inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (η.1 - tailSeq η.1 k) := hcoord k
      rw [hc1, hc0]
      have hlam_pow : lam * (lam ^ (k + 2))⁻¹ = (lam ^ (k + 1))⁻¹ := by
        rw [pow_succ, mul_inv, mul_comm (lam ^ (k + 1))⁻¹, ← mul_assoc, mul_inv_cancel₀ hlam0,
          one_mul]
      calc lam * ((lam ^ (k + 2))⁻¹ *
              inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (η.1 - tailSeq η.1 (k + 1))) -
            (lam ^ (k + 1))⁻¹ * inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (η.1 - tailSeq η.1 k) -
            q ^ (k + 1) * η.1 (k + 1)
          = (lam ^ (k + 1))⁻¹ *
              (inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (η.1 - tailSeq η.1 (k + 1)) -
                inner ℂ (zetaLamQ lam q hlam_lt hq_lt) (η.1 - tailSeq η.1 k)) -
              q ^ (k + 1) * η.1 (k + 1) := by
            rw [← mul_assoc, hlam_pow]; ring
        _ = (lam ^ (k + 1))⁻¹ * ((q * lam) ^ (k + 1) * η.1 (k + 1)) -
              q ^ (k + 1) * η.1 (k + 1) := by rw [hdiff_inner]
        _ = 0 := by
            rw [mul_pow, show (lam ^ (k + 1))⁻¹ * (q ^ (k + 1) * lam ^ (k + 1) * η.1 (k + 1)) =
              ((lam ^ (k + 1))⁻¹ * lam ^ (k + 1)) * (q ^ (k + 1) * η.1 (k + 1)) by ring,
              inv_mul_cancel₀ (pow_ne_zero (k + 1) hlam0), one_mul, sub_self]
  let eKer : Ker ≃L[ℂ] Perp :=
    { toFun := fun v ↦ ⟨v.1.2, hker_to_perp v⟩
      invFun := fun η ↦ ⟨(restoreZeta η.1, η.1), hperp_to_ker η⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by
        refine Subtype.ext (Prod.ext ?_ rfl)
        have hv := v.2
        have hrv := hperp_to_ker ⟨v.1.2, hker_to_perp v⟩
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, leftComplex_d1] at hv hrv
        apply injective_sub_lpShift 2 hlam_lt
        have h1 : (lam • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - lpShift 2)
            (restoreZeta v.1.2) = lpDiagQ 2 q hq_lt.le v.1.2 := by
          simpa only [sub_apply, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hrv
        have h2 : (lam • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - lpShift 2)
            v.1.1 = lpDiagQ 2 q hq_lt.le v.1.2 := by
          simpa only [sub_apply, smul_apply, one_apply_eq_self] using sub_eq_zero.mp hv
        rw [h1, h2]
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((restoreZeta.continuous.comp continuous_subtype_val).prodMk
          continuous_subtype_val).subtype_mk _ }
  have heM : ∀ v : Ker, v ∈ K.H1Submodule ↔ eKer v ∈ M := by
    intro v
    have hex := isExact_leftComplex_of_norm_lt_one 2 hq_lt.le hq0 hlam_lt
    have hrng : LinearMap.range K.d0.toLinearMap = LinearMap.ker K.d1.toLinearMap :=
      (BanachComplex.ThreeTermComplex.isExact_def K).mp hex |>.2.1
    constructor
    · intro _
      dsimp only [M]
      rw [subspaceMLam_eq_top]
      trivial
    · intro _
      rw [K.mem_h1Submodule_iff, hrng]
      exact v.2
  let toLin : K.H1 →ₗ[ℂ] (Perp ⧸ M) :=
    Submodule.mapQ K.H1Submodule M eKer.toLinearMap fun v hv ↦ (heM v).mp hv
  let invLin : (Perp ⧸ M) →ₗ[ℂ] K.H1 :=
    Submodule.mapQ M K.H1Submodule eKer.symm.toLinearMap fun η hη ↦
      (heM (eKer.symm η)).mpr (by simpa using hη)
  refine ⟨{
    toFun := toLin
    invFun := invLin
    map_add' := toLin.map_add
    map_smul' := toLin.map_smul
    left_inv := fun qv ↦ by
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective K.H1Submodule qv
      change Submodule.Quotient.mk (eKer.symm (eKer v)) = Submodule.Quotient.mk v
      simp
    right_inv := fun qη ↦ by
      obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective M qη
      change Submodule.Quotient.mk (eKer (eKer.symm η)) = Submodule.Quotient.mk η
      simp
    continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp eKer.continuous)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp eKer.symm.continuous) }⟩

end

end HilbertSpaceMLamAndLemH1

end Papers.arxiv_2412_04824
