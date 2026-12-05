module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Kruglik, Han Mao Kiah, Son Hoang
   Dau, Eitan Yaakobi, "Private Repair of a Single Erasure in Reed-Solomon Codes",
   arXiv:2405.06583 (v1), https://arxiv.org/abs/2405.06583. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06583.CanonicalRepair
public import Papers.arxiv_2405_06583.MaskDegree

import Mathlib.Analysis.MeanInequalities

/-!
# Repair Bandwidth Lower Bounds, Section V Parameters, and Errata 3b

This module completes the formalization of Section IV (*A Lower Bound on Repair Bandwidth*,
equations `\label{bound:fractional}`, `\label{eq:bmin}`, Theorem 3 `\label{thm:lower_bound}`,
Remark 2, and Corollary 2) and Section V (*Numerical results*, optimal
$[256, 99]_{\mathrm{GF}(2^8)}$ operating point) of Kruglik, Kiah, Dau, and Yaakobi, *"Private
Repair of a Single Erasure in Reed-Solomon Codes"* (`arXiv:2405.06583v1`), together with the Errata
3b counterexamples under standard Lean axioms:

1. **Unmasked Evaluation Matrix Reduction (`unmasked_isLinearRepairEvalMatrix`,
   `unmasked_isLinearRepairEvalMatrix_of_crrs`,
   `secretSharingCRRS_unmasked_isLinearRepairEvalMatrix`)**:
   Factoring out a mask polynomial $R \in K[X]$ of degree $\ge d$ that is nonvanishing on all
   evaluation points $\alpha_j$ ($j \in I$) transfers a CRRS evaluation matrix for
   $\mathrm{RS}(\alpha, k)$ to a valid $B$-linear repair evaluation matrix for
   $\mathrm{RS}(\alpha, k + d)$ of identical bandwidth.
2. **Fractional Bound (`\label{bound:fractional}`) and Theorem 3 (`\label{thm:lower_bound}`,
   `\label{eq:bmin}`)**:
   Proves `fractional_bound_le_of_isLinearRepairEvalMatrix` via weighted AM-GM
   (`Real.geom_mean_le_arith_mean_weighted`), `theorem_crrs_lower_bound`, and
   `theorem_crrs_lower_bound_of_tPrivate` bridging `MaskDegree` mask-degree bounds to the
   Dau–Milenkovic bound for $k' = k + t - 1$.
3. **Remark 2, Corollary 2, Non-Vacuity, and Section V Optimal Point**:
   - `recover_mul_mask_eval_iff`: Remark 2 ($R(\beta) \neq 0$ recovers $f(\beta)$ from
     $R(\beta) f(\beta)$, whereas $R(\beta) = 0$ collapses distinct target values).
   - `corollary2_optimal_bandwidth`, `secretSharing_attains_corollary2_bound`: optimality
     $(n - 1)(\ell - m)$ when $n = |K| = |B|^\ell = |B|^m + k + t - 1$.
   - `theorem_crrs_lower_bound_nonvacuity_f8`: joint non-vacuity witness on $[4, 1]_{\mathbb{F}_8}$.
   - `section5_gf256_optimal_point`: exact bandwidth $255$ bits at $n = 256, k = 99, t = 30, m = 7$
     over $\mathrm{GF}(2^8) / \mathbb{F}_2$.
4. **Errata 3b Counterexamples**:
   - `errata3b_eval_matrix_rank_drop_counterexample`: on $[4, 1]_{\mathbb{F}_4}$ with $t = 2$,
     $R(X) = X - \alpha_1$ satisfies $\deg R = t - 1$ and $R(\alpha_0) \neq 0$, yet
     $R(\alpha_1) = 0$ drops helper row $1$'s rank to $0$, giving bandwidth $2 < 3 = b_{\min}$.
   - `errata3b_k_add_t_gt_n_zero_L`: when $k + t - 1 > n - 1$, $L$ can hit $0$ or become negative.
-/

public section

open scoped ENNReal
open Polynomial TauCeti InformationTheory

namespace Papers.arxiv_2405_06583

/-! ### Part 1: Unmasked Evaluation Matrix Reduction -/

section UnmaskedReduction

private noncomputable def mulScalarEquiv (B K : Type*) [Field B] [Field K] [Algebra B K]
    {c : K} (hc : c ≠ 0) : K ≃ₗ[B] K where
  toFun x := c * x
  map_add' x y := mul_add c x y
  map_smul' r x := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    ring
  invFun x := c⁻¹ * x
  left_inv x := by simp [hc]
  right_inv x := by simp [hc]

/-- Multiplying a family of vectors in `K` over `B` by a nonzero scalar `c : K` preserves the
`B`-dimension of their `B`-linear span. -/
theorem finrank_span_range_smul_ne_zero (B K : Type*) [Field B] [Field K] [Algebra B K]
    {ι : Type*} (v : ι → K) {c : K} (hc : c ≠ 0) :
    Module.finrank B (Submodule.span B (Set.range (fun i ↦ c * v i))) =
      Module.finrank B (Submodule.span B (Set.range v)) := by
  let φ := mulScalarEquiv B K hc
  have hrange : Set.range (fun i ↦ c * v i) = φ.toLinearMap '' Set.range v := by
    ext x
    simp [φ, mulScalarEquiv]
  rw [hrange, ← Submodule.map_span, φ.finrank_map_eq]

/-- Factoring out a polynomial `R ≠ 0` of `natDegree ≥ d` from a dual polynomial in
`degreeLT K (n - k)` yields an unmasked polynomial in `degreeLT K (n - (k + d))`. -/
theorem degreeLT_of_mul_degreeLT_of_le_natDegree {K : Type*} [Field K]
    {n k d : ℕ} {rTilde R : K[X]}
    (hprod : rTilde * R ∈ Polynomial.degreeLT K (n - k))
    (hR0 : R ≠ 0) (hd : d ≤ R.natDegree) :
    rTilde ∈ Polynomial.degreeLT K (n - (k + d)) := by
  by_cases hr0 : rTilde = 0
  · rw [hr0]
    exact Submodule.zero_mem _
  · have hmul0 : rTilde * R ≠ 0 := mul_ne_zero hr0 hR0
    have hnat : rTilde.natDegree + R.natDegree < n - k := by
      rw [← natDegree_mul hr0 hR0]
      exact (natDegree_lt_iff_degree_lt hmul0).mpr (mem_degreeLT.mp hprod)
    rw [mem_degreeLT, degree_eq_natDegree hr0, Nat.cast_lt]
    omega

/-- Unmasked evaluation-matrix reduction: if $M_{j, i} = \lambda_{\alpha_j} r_i(\alpha_j)$ is a
linear repair matrix for $\mathrm{RS}(\alpha, k)$ whose parity-check polynomials factor as
$r_i = \tilde{r}_i \cdot R$ with $\deg R \ge d$ and $R(\alpha_j) \neq 0$ for all $j \in I$, then
$\tilde{M}_{j, i} = \lambda_{\alpha_j} \tilde{r}_i(\alpha_j)$ is a valid
`IsLinearRepairEvalMatrix` for $\mathrm{RS}(\alpha, k + d)$ of identical bandwidth `b`. -/
theorem unmasked_isLinearRepairEvalMatrix {B K ι ιB : Type*}
    [Field B] [Field K] [Algebra B K] [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α) {k d : ℕ} (hkd : k + d ≤ Fintype.card ι)
    (jStar : ι) (M : Matrix ι ιB K) (b : ℕ)
    (hM_row : Module.finrank B (Submodule.span B (Set.range (M jStar))) = Module.finrank B K)
    (hM_bw : ∑ j ∈ Finset.univ.erase jStar,
      Module.finrank B (Submodule.span B (Set.range (M j))) = b)
    (R : K[X]) (hR0 : R ≠ 0) (hd : d ≤ R.natDegree)
    (hR_eval : ∀ j : ι, R.eval (α j) ≠ 0)
    (r rTilde : ιB → K[X])
    (hr_deg : ∀ i : ιB, r i ∈ Polynomial.degreeLT K (Fintype.card ι - k))
    (hr_eq : ∀ i : ιB, r i = rTilde i * R)
    (hM_eq : ∀ (j : ι) (i : ιB), M j i = (grsNodalUnit hα j : K) * (r i).eval (α j)) :
    IsLinearRepairEvalMatrix (reedSolomonCode α (k + d)) B jStar
      (Matrix.of fun j i ↦ (grsNodalUnit hα j : K) * (rTilde i).eval (α j)) b := by
  let Mtilde : Matrix ι ιB K :=
    Matrix.of fun j i ↦ (grsNodalUnit hα j : K) * (rTilde i).eval (α j)
  change IsLinearRepairEvalMatrix (reedSolomonCode α (k + d)) B jStar Mtilde b
  rw [isLinearRepairEvalMatrix_iff]
  have hrow_scale : ∀ j : ι,
      Submodule.span B (Set.range (M j)) =
        Submodule.span B (Set.range (fun i : ιB ↦ R.eval (α j) * Mtilde j i)) := by
    intro j
    congr 1
    ext x
    simp only [Set.mem_range, Mtilde, Matrix.of_apply]
    refine exists_congr fun i ↦ ?_
    rw [show M j i = R.eval (α j) * ((grsNodalUnit hα j : K) * (rTilde i).eval (α j)) by
      rw [hM_eq j i, hr_eq i, eval_mul]
      ring]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [euclideanDual_reedSolomonCode hα hkd, mem_grsCode]
    exact ⟨rTilde i, degreeLT_of_mul_degreeLT_of_le_natDegree (hr_eq i ▸ hr_deg i) hR0 hd,
      fun _ ↦ rfl⟩
  · rw [← finrank_span_range_smul_ne_zero B K (Mtilde jStar) (hR_eval jStar), ← hrow_scale jStar]
    exact hM_row
  · have hcongr : ∑ j ∈ Finset.univ.erase jStar,
        Module.finrank B (Submodule.span B (Set.range (Mtilde j))) =
        ∑ j ∈ Finset.univ.erase jStar,
          Module.finrank B (Submodule.span B (Set.range (M j))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← finrank_span_range_smul_ne_zero B K (Mtilde j) (hR_eval j), ← hrow_scale j]
    rw [hcongr]
    exact hM_bw

/-- CRRS specialization of `unmasked_isLinearRepairEvalMatrix`: for a support draw `r` of a CRRS
`S` whose parity-check polynomials factor as
`S.parityPoly jStar r i = rTilde i * S.maskPoly jStar r` with
`d ≤ (S.maskPoly jStar r).natDegree` and `∀ j, (S.maskPoly jStar r).eval (α j) ≠ 0`, the unmasked
matrix $\tilde{M}_{j, i} = \lambda_{\alpha_j} \tilde{r}_i(\alpha_j)$ (agreeing with
$\lambda_{\alpha_j} P_i(\alpha_j) Q(\alpha_j)$ at all $j \neq j^*$) is a valid evaluation matrix
for $\mathrm{RS}(\alpha, k + d)$ of bandwidth `S.rowBandwidth jStar r`. -/
theorem unmasked_isLinearRepairEvalMatrix_of_crrs {B K ι ιB : Type*}
    [Field B] [Field K] [Algebra B K] [Fintype ι] [DecidableEq ι]
    {α : ι → K} {hα : Function.Injective α} {k d : ℕ}
    (hkd : k + d ≤ Fintype.card ι)
    (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (jStar : ι) {r : S.Rand jStar} (hr : r ∈ (S.randPMF jStar).support)
    (hd : d ≤ (S.maskPoly jStar r).natDegree)
    (hR_eval : ∀ j : ι, (S.maskPoly jStar r).eval (α j) ≠ 0)
    (rTilde : ιB → K[X])
    (hr_eq : ∀ i : ιB, S.parityPoly jStar r i = rTilde i * S.maskPoly jStar r) :
    let Mtilde : Matrix ι ιB K :=
      Matrix.of fun j i ↦ (grsNodalUnit hα j : K) * (rTilde i).eval (α j)
    IsLinearRepairEvalMatrix (reedSolomonCode α (k + d)) B jStar Mtilde
      (S.rowBandwidth jStar r) ∧
      ∀ (j : ι) (i : ιB), j ≠ jStar →
        Mtilde j i =
          (grsNodalUnit hα j : K) * (S.polyP jStar i).eval (α j) * S.queryQ jStar (α j) := by
  have hk_le : k ≤ Fintype.card ι := by omega
  have hM := S.isLinearRepairEvalMatrix hk_le jStar hr
  obtain ⟨_, hM_row, hM_bw⟩ := isLinearRepairEvalMatrix_iff.mp hM
  have hR0 : S.maskPoly jStar r ≠ 0 := fun h0 ↦
    hR_eval jStar (by rw [h0, eval_zero])
  have hunm := unmasked_isLinearRepairEvalMatrix hα hkd jStar (S.evalMatrix jStar r)
    (S.rowBandwidth jStar r) hM_row hM_bw (S.maskPoly jStar r) hR0 hd hR_eval
    (S.parityPoly jStar r) rTilde (S.parityPoly_mem_degreeLT jStar r) hr_eq
    (fun j i ↦ S.evalMatrix_apply jStar r j i)
  refine ⟨hunm, fun j i hj ↦ ?_⟩
  have heval := congrArg (Polynomial.eval (α j)) (hr_eq i)
  rw [eval_mul, S.parityPoly_eval_ne jStar r i hj] at heval
  have hrTilde_eval : (rTilde i).eval (α j) =
      (S.polyP jStar i).eval (α j) * S.queryQ jStar (α j) :=
    mul_right_cancel₀ (hR_eval j) heval.symm
  simp only [Matrix.of_apply, hrTilde_eval]
  ring

/-- Specialization to Construction II (`secretSharingCRRS`): whenever a mask draw
`R : ValidMaskPoly K t (α jStar)` has `d ≤ R.1.1.natDegree` and vanishes at no evaluation point
$\alpha_j$ ($j \in I$), the unmasked subspace-quotient evaluation matrix $\tilde{M}$ is a valid
evaluation matrix for $\mathrm{RS}(\alpha, k + d)$ of bandwidth
`(secretSharingCRRS hα W u k ht hk).rowBandwidth jStar R`. -/
theorem secretSharingCRRS_unmasked_isLinearRepairEvalMatrix {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Fintype ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) (u : Module.Basis ιB B K)
    {k d t : ℕ} (ht : 1 ≤ t)
    (hk : Fintype.card B ^ Module.finrank B W + t - 1 ≤ Fintype.card ι - k)
    (hkd : k + d ≤ Fintype.card ι) (jStar : ι) (R : ValidMaskPoly K t (α jStar))
    (hd : d ≤ R.1.1.natDegree) (hR_eval : ∀ j : ι, R.1.1.eval (α j) ≠ 0) :
    let S := secretSharingCRRS hα W u k ht hk
    let Mtilde : Matrix ι ιB K :=
      Matrix.of fun j i ↦ (grsNodalUnit hα j : K) *
        (subspaceParityCheckPoly W (u i) (α jStar)).eval (α j)
    IsLinearRepairEvalMatrix (reedSolomonCode α (k + d)) B jStar Mtilde
      (S.rowBandwidth jStar R) := by
  let S := secretSharingCRRS hα W u k ht hk
  have hr_supp : R ∈ (S.randPMF jStar).support := by
    change R ∈ (@uniformPMF (ValidMaskPoly K t (α jStar)) inferInstance
      (nonempty_validMaskPoly ht (α jStar))).support
    rw [@support_uniformPMF (ValidMaskPoly K t (α jStar)) inferInstance
      (nonempty_validMaskPoly ht (α jStar))]
    exact Set.mem_univ _
  have hres := unmasked_isLinearRepairEvalMatrix_of_crrs hkd S jStar hr_supp hd
    (by simpa [S] using hR_eval) (fun i ↦ subspaceParityCheckPoly W (u i) (α jStar))
    (fun i ↦ by rw [secretSharingCRRS_parityPoly, secretSharingParityCheckPoly_def,
      secretSharingCRRS_maskPoly])
  exact hres.1

end UnmaskedReduction

/-! ### Part 2: Fractional Bound and Theorem 3 (`\label{thm:lower_bound}`) -/

section FractionalAndIntegerBounds

/-- Algebraic identification of `dauMilenkovicL qK n (k + t - 1)` with Section IV's parameter
$L = \frac{1}{|K|}\bigl((|K| - 1)(n - k - t) + n - 1\bigr)$ when $1 \le k + t$. -/
theorem dauMilenkovicL_private_eq (qK n k t : ℕ) (hkt : 1 ≤ k + t) :
    dauMilenkovicL qK n (k + t - 1) =
      (((qK : ℝ) - 1) * ((n : ℝ) - (k : ℝ) - (t : ℝ)) + ((n : ℝ) - 1)) / (qK : ℝ) := by
  rw [dauMilenkovicL_def, Nat.cast_sub hkt, Nat.cast_add, Nat.cast_one]
  ring

/-- **Fractional lower bound via AM–GM (`\label{bound:fractional}`, general form)**: for any
$B$-linear repair evaluation matrix $M$ of $\mathrm{RS}(\alpha, k')$ ($1 \le k' \le |I| - 1$) with
bandwidth $b$, one has $(|I| - 1) \log_{|B|} \frac{|I| - 1}{L(|K|, |I|, k')} \le b$. -/
theorem fractional_bound_le_of_isLinearRepairEvalMatrix {B K ι κ : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α)
    {k' : ℕ} (hk1 : 1 ≤ k') (hk2 : k' ≤ Fintype.card ι - 1)
    (jStar : ι) (M : Matrix ι κ K) (b : ℕ)
    (hM : IsLinearRepairEvalMatrix (reedSolomonCode α k') B jStar M b) :
    ((Fintype.card ι - 1 : ℕ) : ℝ) *
        Real.logb (Fintype.card B : ℝ)
          (((Fintype.card ι - 1 : ℕ) : ℝ) /
            dauMilenkovicL (Fintype.card K) (Fintype.card ι) k') ≤ (b : ℝ) := by
  let m' : ℕ := Fintype.card ι - 1
  have hm'1 : 1 ≤ m' := le_trans hk1 hk2
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'1
  have hqB_ge2 : 2 ≤ Fintype.card B := Fintype.one_lt_card
  have hqB_gt1 : (1 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast hqB_ge2
  have hqB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := by linarith
  have hqK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqK_ge1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  let L : ℝ := dauMilenkovicL (Fintype.card K) (Fintype.card ι) k'
  have hnk_nonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - (k' : ℝ) - 1 := by
    have : (k' : ℝ) + 1 ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast (by omega : k' + 1 ≤ Fintype.card ι)
    linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ Fintype.card ι)
    linarith
  have hL0 : 0 < L := by
    dsimp [L]
    rw [dauMilenkovicL_def]
    exact div_pos (by nlinarith) hqK_pos
  let J : Finset ι := Finset.univ.erase jStar
  have hJ_card : J.card = m' := by
    simp [J, m', Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ]
  let bj : ι → ℕ := fun j ↦ Module.finrank B (Submodule.span B (Set.range (M j)))
  have hsum_b : ∑ j ∈ J, (bj j : ℝ) = (b : ℝ) := by
    have hb_nat : ∑ j ∈ J, bj j = b := (isLinearRepairEvalMatrix_iff.mp hM).2.2
    exact_mod_cast hb_nat
  have hexp_sum : ∑ j ∈ J, (Fintype.card B : ℝ) ^ (-(bj j : ℤ)) ≤ L :=
    sum_pow_neg_finrank_le_dauMilenkovicL hα hk1 hk2 jStar M b hM
  have hamgm := Real.geom_mean_le_arith_mean_weighted J (fun _ ↦ (m' : ℝ)⁻¹)
    (fun j ↦ (Fintype.card B : ℝ) ^ (-(bj j : ℝ)))
    (fun _ _ ↦ by positivity)
    (by
      rw [Finset.sum_const, hJ_card, nsmul_eq_mul, mul_inv_cancel₀ hm'_pos.ne'])
    (fun _ _ ↦ by positivity)
  have hlhs : ∏ j ∈ J, ((Fintype.card B : ℝ) ^ (-(bj j : ℝ))) ^ (m' : ℝ)⁻¹ =
      (Fintype.card B : ℝ) ^ (-(b : ℝ) / (m' : ℝ)) := by
    have hprod_eq :
        ∏ j ∈ J, ((Fintype.card B : ℝ) ^ (-(bj j : ℝ))) ^ (m' : ℝ)⁻¹ =
          ∏ j ∈ J, (Fintype.card B : ℝ) ^ (-(bj j : ℝ) * (m' : ℝ)⁻¹) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (Real.rpow_mul hqB_pos.le _ _).symm
    rw [hprod_eq, ← Real.rpow_sum_of_pos hqB_pos]
    congr 1
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, hsum_b, neg_mul, div_eq_mul_inv, neg_mul]
  have hrhs : ∑ j ∈ J, (m' : ℝ)⁻¹ * (Fintype.card B : ℝ) ^ (-(bj j : ℝ)) ≤ L / (m' : ℝ) := by
    have hrpow_zpow : ∀ j : ι,
        (Fintype.card B : ℝ) ^ (-(bj j : ℝ)) = (Fintype.card B : ℝ) ^ (-(bj j : ℤ)) := by
      intro j
      have hcast : -(bj j : ℝ) = ((-(bj j : ℤ) : ℤ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_intCast]
    simp_rw [hrpow_zpow]
    rw [← Finset.mul_sum, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hexp_sum (by positivity)
  have hpow_le : (Fintype.card B : ℝ) ^ (-(b : ℝ) / (m' : ℝ)) ≤ L / (m' : ℝ) :=
    hlhs ▸ hamgm.trans hrhs
  have hinv_le : (m' : ℝ) / L ≤ (Fintype.card B : ℝ) ^ ((b : ℝ) / (m' : ℝ)) := by
    have hpos_pow : 0 < (Fintype.card B : ℝ) ^ (-(b : ℝ) / (m' : ℝ)) :=
      Real.rpow_pos_of_pos hqB_pos _
    have h1 := one_div_le_one_div_of_le hpos_pow hpow_le
    rw [one_div_div] at h1
    have hrpow_inv : 1 / (Fintype.card B : ℝ) ^ (-(b : ℝ) / (m' : ℝ)) =
        (Fintype.card B : ℝ) ^ ((b : ℝ) / (m' : ℝ)) := by
      rw [one_div, neg_div, Real.rpow_neg hqB_pos.le, inv_inv]
    exact hrpow_inv ▸ h1
  have hlog : Real.logb (Fintype.card B : ℝ) ((m' : ℝ) / L) ≤ (b : ℝ) / (m' : ℝ) :=
    (Real.logb_le_iff_le_rpow hqB_gt1 (div_pos hm'_pos hL0)).mpr hinv_le
  have hmul : Real.logb (Fintype.card B : ℝ) ((m' : ℝ) / L) * (m' : ℝ) ≤ (b : ℝ) :=
    (le_div_iff₀ hm'_pos).mp hlog
  simpa [m', L, mul_comm] using hmul

/-- **Equation (13) (`\label{bound:fractional}`, `full_version.tex:631-633`)**: fractional lower
bound for linear repair of $\mathrm{RS}(\alpha, k + t - 1)$ written directly in $n, k, t$. -/
theorem fractional_bound_private_le_of_isLinearRepairEvalMatrix {B K ι κ : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α)
    {k t : ℕ} (hkt1 : 2 ≤ k + t) (hkt2 : k + t ≤ Fintype.card ι)
    (jStar : ι) (M : Matrix ι κ K) (b : ℕ)
    (hM : IsLinearRepairEvalMatrix (reedSolomonCode α (k + t - 1)) B jStar M b) :
    ((Fintype.card ι : ℝ) - 1) *
        Real.logb (Fintype.card B : ℝ)
          (((Fintype.card K : ℝ) * ((Fintype.card ι : ℝ) - 1)) /
            (((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k : ℝ) - (t : ℝ)) +
              ((Fintype.card ι : ℝ) - 1))) ≤ (b : ℝ) := by
  have hfrac := fractional_bound_le_of_isLinearRepairEvalMatrix hα (k' := k + t - 1)
    (by omega) (by omega) jStar M b hM
  have hn1 : 1 ≤ Fintype.card ι := by omega
  have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [dauMilenkovicL_private_eq (Fintype.card K) (Fintype.card ι) k t (by omega), hcast] at hfrac
  have hqK0 : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv : ((Fintype.card ι : ℝ) - 1) /
      ((((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k : ℝ) - (t : ℝ)) +
        ((Fintype.card ι : ℝ) - 1)) / (Fintype.card K : ℝ)) =
      ((Fintype.card K : ℝ) * ((Fintype.card ι : ℝ) - 1)) /
        (((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k : ℝ) - (t : ℝ)) +
          ((Fintype.card ι : ℝ) - 1)) := by
    field_simp [hqK0]
  simpa [hdiv] using hfrac

/-- **Theorem 3 (`\label{thm:lower_bound}`, eqs. (13)–(14), `full_version.tex:631-646`)**:
for any CRRS draw `r` of `S` for $\mathrm{RS}(\alpha, k)$ whose mask
$R = S.\mathrm{maskPoly}\, j^*\, r$ has degree $\ge t - 1$, vanishes at no evaluation point
$\alpha_j$ ($j \in I$), and admits unmasked parity-check polynomials $\tilde{r}_i$
($r_i = \tilde{r}_i \cdot R$), provided $1 \le t$, $2 \le k + t$, and $k + t \le |I|$, the
evaluation-matrix bandwidth `S.rowBandwidth jStar r` satisfies both the fractional lower bound
(`\label{bound:fractional}`) and the Dau–Milenkovic integer-program lower bound
(`\label{eq:bmin}`). -/
theorem theorem_crrs_lower_bound {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} {hα : Function.Injective α}
    {k t : ℕ} (ht1 : 1 ≤ t) (hkt1 : 2 ≤ k + t) (hkt2 : k + t ≤ Fintype.card ι)
    (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (jStar : ι) {r : S.Rand jStar} (hr : r ∈ (S.randPMF jStar).support)
    (hdeg : t - 1 ≤ (S.maskPoly jStar r).natDegree)
    (hR_eval : ∀ j : ι, (S.maskPoly jStar r).eval (α j) ≠ 0)
    (rTilde : ιB → K[X])
    (hr_eq : ∀ i : ιB, S.parityPoly jStar r i = rTilde i * S.maskPoly jStar r) :
    let L : ℝ :=
      (((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k : ℝ) - (t : ℝ)) +
        ((Fintype.card ι : ℝ) - 1)) / (Fintype.card K : ℝ)
    ((Fintype.card ι : ℝ) - 1) *
        Real.logb (Fintype.card B : ℝ) (((Fintype.card ι : ℝ) - 1) / L) ≤
          (S.rowBandwidth jStar r : ℝ) ∧
      dauMilenkovicBound (Fintype.card B) (Fintype.card ι - 1) L ≤
        (S.rowBandwidth jStar r : ℤ) := by
  dsimp only
  have hkd : k + (t - 1) ≤ Fintype.card ι := by omega
  have hk_add : k + (t - 1) = k + t - 1 := by omega
  obtain ⟨hMtilde, _⟩ := unmasked_isLinearRepairEvalMatrix_of_crrs hkd S jStar hr hdeg hR_eval
    rTilde hr_eq
  rw [hk_add] at hMtilde
  have hL_eq : dauMilenkovicL (Fintype.card K) (Fintype.card ι) (k + t - 1) =
      (((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k : ℝ) - (t : ℝ)) +
        ((Fintype.card ι : ℝ) - 1)) / (Fintype.card K : ℝ) :=
    dauMilenkovicL_private_eq (Fintype.card K) (Fintype.card ι) k t (by omega)
  have hfrac := fractional_bound_private_le_of_isLinearRepairEvalMatrix hα hkt1 hkt2 jStar _
    (S.rowBandwidth jStar r) hMtilde
  have hint := dauMilenkovicBound_le_of_isLinearRepairEvalMatrix hα (k' := k + t - 1)
    (by omega) (by omega) jStar _ (S.rowBandwidth jStar r) hMtilde
  rw [hL_eq] at hint
  refine ⟨?_, hint⟩
  have hqK0 : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiv : (((Fintype.card ι : ℝ) - 1) /
      ((((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k : ℝ) - (t : ℝ)) +
        ((Fintype.card ι : ℝ) - 1)) / (Fintype.card K : ℝ))) =
      ((Fintype.card K : ℝ) * ((Fintype.card ι : ℝ) - 1)) /
        (((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k : ℝ) - (t : ℝ)) +
          ((Fintype.card ι : ℝ) - 1)) := by
    field_simp [hqK0]
  rwa [hdiv]

/-- Full privacy-to-bandwidth theorem connecting `MaskDegree`'s impossibility theorem to
Theorem 3: if a CRRS `S` with $Q^{(j^*)}(\alpha) = (\alpha - \alpha_{j^*})^{-1}$ and constant
mask degree `d` on its support is `IsTPrivate t` ($t \ge 2$, $|I| \ge t + 2$, $k + t \le |I|$), then
$t - 1 \le d$ follows automatically from `crrs_inv_queryQ_deg_lt_not_isTPrivate`, and every
nonvanishing support draw satisfies both the fractional and Dau–Milenkovic lower bounds. -/
theorem theorem_crrs_lower_bound_of_tPrivate {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → K} {hα : Function.Injective α}
    {k t d : ℕ} (ht : 2 ≤ t) (hn : t + 2 ≤ Fintype.card ι) (hkt2 : k + t ≤ Fintype.card ι)
    (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (hpriv : S.IsTPrivate t)
    (hQ : ∀ jStar x, S.queryQ jStar x = (x - α jStar)⁻¹)
    (hdeg_eq : ∀ (jStar : ι) (r : S.Rand jStar),
      r ∈ (S.randPMF jStar).support → (S.maskPoly jStar r).natDegree = d)
    (jStar : ι) {r : S.Rand jStar} (hr : r ∈ (S.randPMF jStar).support)
    (hR_eval : ∀ j : ι, (S.maskPoly jStar r).eval (α j) ≠ 0)
    (rTilde : ιB → K[X])
    (hr_eq : ∀ i : ιB, S.parityPoly jStar r i = rTilde i * S.maskPoly jStar r) :
    let L : ℝ :=
      (((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k : ℝ) - (t : ℝ)) +
        ((Fintype.card ι : ℝ) - 1)) / (Fintype.card K : ℝ)
    t - 1 ≤ d ∧
      ((Fintype.card ι : ℝ) - 1) *
          Real.logb (Fintype.card B : ℝ) (((Fintype.card ι : ℝ) - 1) / L) ≤
            (S.rowBandwidth jStar r : ℝ) ∧
        dauMilenkovicBound (Fintype.card B) (Fintype.card ι - 1) L ≤
          (S.rowBandwidth jStar r : ℤ) := by
  have hd_ge : t - 1 ≤ d := by
    by_contra hd_lt
    have hd_lt' : d < t - 1 := Nat.lt_of_not_le hd_lt
    have hdeg_lt : ∀ (j' : ι) (r' : S.Rand j'),
        r' ∈ (S.randPMF j').support → S.maskPoly j' r' ∈ Polynomial.degreeLT K (t - 1) := by
      intro j' r' hr'
      by_cases h0 : S.maskPoly j' r' = 0
      · rw [h0]
        exact Submodule.zero_mem _
      · rw [mem_degreeLT, degree_eq_natDegree h0, Nat.cast_lt, hdeg_eq j' r' hr']
        exact hd_lt'
    exact crrs_inv_queryQ_deg_lt_not_isTPrivate ht hn S hQ hdeg_lt
      ⟨jStar, r, hr, hR_eval jStar⟩ hpriv
  have hdeg_r : t - 1 ≤ (S.maskPoly jStar r).natDegree := by
    rw [hdeg_eq jStar r hr]
    exact hd_ge
  have hlb := theorem_crrs_lower_bound (by omega) (by omega) hkt2 S jStar hr hdeg_r hR_eval
    rTilde hr_eq
  exact ⟨hd_ge, hlb.1, hlb.2⟩

end FractionalAndIntegerBounds

/-! ### Part 3: Remark 2, Corollary 2, Non-Vacuity, and Section V Optimal Point -/

section RemarkTwoCorollaryTwoAndSectionFive

/-- **Remark 2 (`full_version.tex:648-650`)**: knowing $R(X)$, whenever $R(\beta) \neq 0$, linear
reconstruction of $R(\beta) f(\beta)$ from dual checks uniquely recovers $f(\beta) =
R(\beta)^{-1} (R(\beta) f(\beta))$; conversely, whenever $R(\beta) = 0$ and $1 \le k$, two
distinct codewords of $\mathrm{RS}(\alpha, k)$ with distinct values at $\beta$ collapse to the
same masked product $R(\beta) f_1(\beta) = R(\beta) f_2(\beta) = 0$. -/
theorem recover_mul_mask_eval_iff {K : Type*} [Field K]
    {R f : K[X]} {β y : K} (hR : R.eval β ≠ 0) :
    R.eval β * f.eval β = y ↔ f.eval β = (R.eval β)⁻¹ * y := by
  constructor
  · intro h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ hR, one_mul]
  · intro h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hR, one_mul]

/-- Remark 2 failure half: when $R(\beta) = 0$ and $1 \le k$, multiplying by $R(\beta)$ annihilates
distinct evaluation values of $\mathrm{RS}(\alpha, k)$ polynomials at $\beta$. -/
theorem mul_mask_eval_collapse_of_eval_zero {K : Type*} [Field K]
    {R : K[X]} {β : K} (hR0 : R.eval β = 0) {k : ℕ} (hk : 1 ≤ k) :
    ∃ f₁ f₂ : Polynomial.degreeLT K k,
      f₁.1.eval β ≠ f₂.1.eval β ∧ R.eval β * f₁.1.eval β = R.eval β * f₂.1.eval β := by
  have h1 : (1 : K[X]) ∈ Polynomial.degreeLT K k := by
    rw [mem_degreeLT, degree_one]
    exact Nat.cast_pos.mpr hk
  refine ⟨0, ⟨1, h1⟩, ?_, ?_⟩
  · simp [zero_ne_one]
  · simp [hR0]

/-- **Corollary 2 (`full_version.tex:652-654`)**: when $n = |K| = |B|^\ell = |B|^m + k + t - 1$
with $m \le \ell$, $1 \le k$, and $1 \le t$, every CRRS evaluation matrix satisfying Theorem 3's
hypotheses has bandwidth at least $(n - 1)(\ell - m)$ sub-symbols in $B$. -/
theorem corollary2_optimal_bandwidth {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} {hα : Function.Injective α}
    {k t m : ℕ} (hk1 : 1 ≤ k) (ht1 : 1 ≤ t) (hm : m ≤ Module.finrank B K)
    (hnK : Fintype.card ι = Fintype.card K)
    (hnm : Fintype.card ι = Fintype.card B ^ m + k + t - 1)
    (S : CanonicalRandomRepairScheme B K ι ιB hα k)
    (jStar : ι) {r : S.Rand jStar} (hr : r ∈ (S.randPMF jStar).support)
    (hdeg : t - 1 ≤ (S.maskPoly jStar r).natDegree)
    (hR_eval : ∀ j : ι, (S.maskPoly jStar r).eval (α j) ≠ 0)
    (rTilde : ιB → K[X])
    (hr_eq : ∀ i : ιB, S.parityPoly jStar r i = rTilde i * S.maskPoly jStar r) :
    (Fintype.card ι - 1) * (Module.finrank B K - m) ≤ S.rowBandwidth jStar r := by
  have hqB : 2 ≤ Fintype.card B := Fintype.one_lt_card
  have hpow_pos : 1 ≤ Fintype.card B ^ m := Nat.one_le_pow m _ Fintype.card_pos
  have hkt1 : 2 ≤ k + t := by omega
  have hkt2 : k + t ≤ Fintype.card ι := by omega
  have hlb := (theorem_crrs_lower_bound ht1 hkt1 hkt2 S jStar hr hdeg hR_eval rTilde hr_eq).2
  have hL_eq :
      (((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k : ℝ) - (t : ℝ)) +
        ((Fintype.card ι : ℝ) - 1)) / (Fintype.card K : ℝ) =
        dauMilenkovicL (Fintype.card ι) (Fintype.card ι) (k + t - 1) := by
    rw [hnK, dauMilenkovicL_private_eq (Fintype.card K) (Fintype.card K) k t (by omega)]
  have hn1 : Fintype.card ι = Fintype.card B ^ Module.finrank B K := by
    rw [hnK, Module.card_eq_pow_finrank (K := B) (V := K)]
  have hn2 : Fintype.card ι = Fintype.card B ^ m + (k + t - 1) := by omega
  have hdm := dauMilenkovicBound_eq_of_eq_pow hqB (by omega : 1 ≤ k + t - 1) hm hn1 hn2
  rw [hL_eq, hdm] at hlb
  have hint :
      (((Fintype.card ι - 1) * (Module.finrank B K - m) : ℕ) : ℤ) ≤
        (S.rowBandwidth jStar r : ℤ) := by
    push_cast
    exact hlb
  exact Int.ofNat_le.mp hint

/-- Matching optimality of Construction II at the Corollary 2 boundary
$n = |K| = |B|^m + k + t - 1$: `secretSharingScheme` achieves exact `IsCorrect`, `IsTPrivate t`,
and bandwidth `(n - 1) * (ℓ - m)` matching
`dauMilenkovicBound |B| (n - 1) (dauMilenkovicL |K| n (k + t - 1))`. -/
theorem secretSharing_attains_corollary2_bound {B K ι ιB : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ιB] [DecidableEq ιB]
    {α : ι → K} (hα : Function.Injective α)
    (W : Submodule B K) {m : ℕ} (hW : Module.finrank B W = m)
    (u : Module.Basis ιB B K)
    (χ : Module.Basis (Fin (Module.finrank B K - m)) B (subspacePolynomialRange W))
    {k t : ℕ} (hk1 : 1 ≤ k) (ht1 : 1 ≤ t)
    (hnK : Fintype.card ι = Fintype.card K)
    (hnm : Fintype.card ι = Fintype.card B ^ m + k + t - 1) :
    let S := secretSharingScheme hα W u χ k ht1
    S.IsCorrect ∧ S.IsTPrivate t ∧
      (S.bandwidth : ℤ) =
        dauMilenkovicBound (Fintype.card B) (Fintype.card ι - 1)
          (dauMilenkovicL (Fintype.card K) (Fintype.card ι) (k + t - 1)) := by
  have hm : m ≤ Module.finrank B K := by
    rw [← hW]
    exact Submodule.finrank_le W
  have hk_cond : Fintype.card B ^ m + t - 1 ≤ Fintype.card ι - k := by omega
  obtain ⟨hcorr, hpriv, hbw⟩ :=
    theorem_secret_sharing_private_repair hα W hW u χ ht1 hk_cond
  have hqB : 2 ≤ Fintype.card B := Fintype.one_lt_card
  have hn1 : Fintype.card ι = Fintype.card B ^ Module.finrank B K := by
    rw [hnK, Module.card_eq_pow_finrank (K := B) (V := K)]
  have hn2 : Fintype.card ι = Fintype.card B ^ m + (k + t - 1) := by omega
  have hdm := dauMilenkovicBound_eq_of_eq_pow hqB (by omega : 1 ≤ k + t - 1) hm hn1 hn2
  refine ⟨hcorr, hpriv, ?_⟩
  rw [hbw, hnK]
  push_cast
  rw [← hnK]
  exact hdm.symm

/-- Local primality witness for $p = 2$ in Section IV / Section V examples. -/
local instance instFactPrimeTwoLowerBound : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Local finite-type instance on $\mathbb{F}_4 = \mathrm{GF}(2^2)$. -/
noncomputable local instance instFintypeGF22LowerBound : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite _

/-- Local finite-type instance on $\mathbb{F}_8 = \mathrm{GF}(2^3)$. -/
noncomputable local instance instFintypeGF23LowerBound : Fintype (GaloisField 2 3) :=
  Fintype.ofFinite _

/-- Local finite-type instance on $\mathbb{F}_{256} = \mathrm{GF}(2^8)$. -/
noncomputable local instance instFintypeGF28LowerBound : Fintype (GaloisField 2 8) :=
  Fintype.ofFinite _

private lemma finrank_span_range_subspaceParityCheck {B K ι ιB : Type*}
    [Field B] [Finite B] [Field K] [Finite K] [Algebra B K]
    (W : Submodule B K) (u : Module.Basis ιB B K)
    {α : ι → K} (hα : Function.Injective α) {j jStar : ι} (hj : j ≠ jStar)
    {c : K} (hc : c ≠ 0) :
    Module.finrank B (Submodule.span B (Set.range fun i : ιB ↦
        c * (subspaceParityCheckPoly W (u i) (α jStar)).eval (α j))) =
      Module.finrank B K - Module.finrank B W := by
  let _ : Fintype B := Fintype.ofFinite B
  have hdiff : α j - α jStar ≠ 0 := sub_ne_zero.mpr (hα.ne hj)
  let γ : K := c / (α j - α jStar)
  have hγ : γ ≠ 0 := div_ne_zero hc hdiff
  let δ := mulScalarEquiv B K hdiff
  have hspan_δ : Submodule.span B (Set.range fun i : ιB ↦ δ (u i)) = ⊤ := by
    have hrange : Set.range (fun i : ιB ↦ δ (u i)) = δ.toLinearMap '' Set.range u := by
      ext x
      simp [δ, mulScalarEquiv]
    rw [hrange, ← Submodule.map_span, u.span_eq, Submodule.map_top, LinearEquiv.range]
  have hspan_W : Submodule.span B (Set.range fun i : ιB ↦
        W.subspacePolynomial.eval (δ (u i))) = subspacePolynomialRange W := by
    let T := (Submodule.isQLinearized_subspacePolynomial W).evalLinearMap
    have hrange_T : Set.range (fun i : ιB ↦ W.subspacePolynomial.eval (δ (u i))) =
        T '' Set.range (fun i : ιB ↦ δ (u i)) := by
      ext x
      simp [T]
    rw [hrange_T, ← Submodule.map_span, hspan_δ, Submodule.map_top, ← subspacePolynomialRange_def]
  have hrewrite : (fun i : ιB ↦ c * (subspaceParityCheckPoly W (u i) (α jStar)).eval (α j)) =
      fun i : ιB ↦ γ * W.subspacePolynomial.eval (δ (u i)) := by
    ext i
    rw [subspaceParityCheckPoly_def, eval_subspacePolynomialQuot_of_ne W (u i) (hα.ne hj)]
    dsimp [γ, δ, mulScalarEquiv]
    rw [mul_comm (u i) (α j - α jStar)]
    ring
  rw [hrewrite, finrank_span_range_smul_ne_zero B K _ hγ, hspan_W,
    finrank_subspacePolynomialRange W]

/-- **Joint non-vacuity witness for Theorem 3 (`theorem_crrs_lower_bound`)**: on the
$[4, 1]_{\mathbb{F}_8}$ Reed–Solomon code over $\mathbb{F}_2$ with $m = 1$, $t = 2$, and a mask
$R(X) = X - \gamma$ with $\gamma \in \mathbb{F}_8 \setminus \mathcal{A}$, every hypothesis of
`theorem_crrs_lower_bound` is jointly realized by `secretSharingCRRS`, producing exact bandwidth
$6$ above the fractional and integer-program lower bounds. -/
theorem theorem_crrs_lower_bound_nonvacuity_f8 :
    ∃ (α : Fin 4 → GaloisField 2 3) (hα : Function.Injective α)
      (W : Submodule (ZMod 2) (GaloisField 2 3))
      (u : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3))
      (hk : Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) W + 2 - 1 ≤
        Fintype.card (Fin 4) - 1)
      (R : ValidMaskPoly (GaloisField 2 3) 2 (α 0)),
      let S := secretSharingCRRS hα W u 1 (by decide : 1 ≤ 2) hk
      S.IsTPrivate 2 ∧
        R ∈ (S.randPMF 0).support ∧
        2 - 1 ≤ R.1.1.natDegree ∧
        (∀ j : Fin 4, R.1.1.eval (α j) ≠ 0) ∧
        S.rowBandwidth 0 R = 6 ∧
        dauMilenkovicBound 2 3 (dauMilenkovicL 8 4 (1 + 2 - 1)) ≤ 6 := by
  classical
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  have hcard8 : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 3), ZMod.card, hfin]
    norm_num
  let e8 := (Fintype.equivFinOfCardEq hcard8).symm
  let α : Fin 4 → GaloisField 2 3 := fun j ↦ e8 (Fin.castLE (by decide) j)
  have hα : Function.Injective α := e8.injective.comp (Fin.castLE_injective (by decide))
  let W : Submodule (ZMod 2) (GaloisField 2 3) :=
    Submodule.span (ZMod 2) {(1 : GaloisField 2 3)}
  have hW : Module.finrank (ZMod 2) W = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 3) ≠ 0)
  let u : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 3) hfin
  have hk : Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) W + 2 - 1 ≤
      Fintype.card (Fin 4) - 1 := by
    rw [ZMod.card, hW, Fintype.card_fin]
    norm_num
  let γ : GaloisField 2 3 := e8 ⟨4, by decide⟩
  have hγ : ∀ j : Fin 4, α j ≠ γ := fun j heq ↦ by
    have hinj := e8.injective heq
    have hval := congrArg Fin.val hinj
    simp only [Fin.val_castLE] at hval
    have hj := j.isLt
    omega
  have hR_deg : X - C γ ∈ Polynomial.degreeLT (GaloisField 2 3) 2 := by
    rw [mem_degreeLT]
    exact (degree_X_sub_C γ).trans_lt (by norm_num)
  have hR_eval : ∀ j : Fin 4, (X - C γ).eval (α j) ≠ 0 := fun j ↦ by
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hγ j)
  let R : ValidMaskPoly (GaloisField 2 3) 2 (α 0) := ⟨⟨X - C γ, hR_deg⟩, hR_eval 0⟩
  let S := secretSharingCRRS hα W u 1 (by decide : 1 ≤ 2) hk
  let r : S.Rand 0 := R
  have hpriv : S.IsTPrivate 2 := secretSharingCRRS_isTPrivate hα W u 1 (by decide : 1 ≤ 2) hk
  have hsupp : r ∈ (S.randPMF 0).support := by
    change R ∈ (@uniformPMF (ValidMaskPoly (GaloisField 2 3) 2 (α 0)) inferInstance
      (nonempty_validMaskPoly (by decide : 1 ≤ 2) (α 0))).support
    rw [@support_uniformPMF (ValidMaskPoly (GaloisField 2 3) 2 (α 0)) inferInstance
      (nonempty_validMaskPoly (by decide : 1 ≤ 2) (α 0))]
    exact Set.mem_univ _
  have hbw : S.rowBandwidth 0 r = 6 := by
    rw [CanonicalRandomRepairScheme.rowBandwidth_def]
    have hrow : ∀ j ∈ Finset.univ.erase (0 : Fin 4),
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (S.evalMatrix 0 r j))) = 2 := by
      intro j hj
      have hjne : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hrew : (fun i : Fin 3 ↦ S.evalMatrix 0 r j i) =
          fun i : Fin 3 ↦ ((grsNodalUnit hα j : GaloisField 2 3) * R.1.1.eval (α j)) *
            (subspaceParityCheckPoly W (u i) (α 0)).eval (α j) := by
        ext i
        rw [CanonicalRandomRepairScheme.evalMatrix_apply]
        dsimp only [S, r]
        rw [secretSharingCRRS_parityPoly, secretSharingParityCheckPoly_def, eval_mul]
        ring
      have hfn : Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range (S.evalMatrix 0 r j))) =
          Module.finrank (ZMod 2) (GaloisField 2 3) - Module.finrank (ZMod 2) W := by
        change Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) (Set.range fun i : Fin 3 ↦ S.evalMatrix 0 r j i)) = _
        rw [hrew]
        exact finrank_span_range_subspaceParityCheck W u hα hjne
          (mul_ne_zero (grsNodalUnit hα j).ne_zero (hR_eval j))
      rw [hfn, hfin, hW]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 4)), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hR_deg_r : 2 - 1 ≤ (S.maskPoly 0 r).natDegree := by
    dsimp only [S, r]
    rw [secretSharingCRRS_maskPoly]
    simp [R]
  have hR_eval_r : ∀ j : Fin 4, (S.maskPoly 0 r).eval (α j) ≠ 0 := by
    intro j
    dsimp only [S, r]
    rw [secretSharingCRRS_maskPoly]
    exact hR_eval j
  have hlb := (theorem_crrs_lower_bound (by decide : 1 ≤ 2) (by decide : 2 ≤ 1 + 2)
    (by simp : 1 + 2 ≤ Fintype.card (Fin 4)) S 0 hsupp hR_deg_r hR_eval_r
    (fun i ↦ subspaceParityCheckPoly W (u i) (α 0))
    (fun i ↦ by
      dsimp only [S, r]
      rw [secretSharingCRRS_parityPoly, secretSharingParityCheckPoly_def,
        secretSharingCRRS_maskPoly])).2
  have hdm_eq : dauMilenkovicBound 2 3 (dauMilenkovicL 8 4 (1 + 2 - 1)) =
      dauMilenkovicBound (Fintype.card (ZMod 2)) (Fintype.card (Fin 4) - 1)
        ((((Fintype.card (GaloisField 2 3) : ℝ) - 1) *
          ((Fintype.card (Fin 4) : ℝ) - 1 - 2) + ((Fintype.card (Fin 4) : ℝ) - 1)) /
          (Fintype.card (GaloisField 2 3) : ℝ)) := by
    rw [ZMod.card, Fintype.card_fin, hcard8, dauMilenkovicL_private_eq 8 4 1 2 (by decide)]
    norm_num
  refine ⟨α, hα, W, u, hk, R, hpriv, hsupp, by simp [R], hR_eval, hbw, ?_⟩
  rw [hdm_eq]
  have hbw' : (S.rowBandwidth 0 r : ℤ) = 6 := by exact_mod_cast hbw
  simpa [hbw'] using hlb

/-- **Section V optimal operating point (`full_version.tex:656-664`)**: for
$\mathbb{B} = \mathbb{F}_2$, $\mathbb{F} = \mathrm{GF}(2^8)$ ($|\mathbb{F}| = 256, \ell = 8$),
$n = 256$, $k = 99$, $t = 30$ ($k + t = 129$), and $m = 7$, Construction II
(`secretSharingScheme`) is `IsCorrect` and `IsTPrivate 30` with bandwidth $255$ bits, matching
`dauMilenkovicBound 2 255 (dauMilenkovicL 256 256 (99 + 30 - 1)) = 255`. -/
theorem section5_gf256_optimal_point :
    ∃ (α : Fin 256 → GaloisField 2 8) (hα : Function.Injective α)
      (W : Submodule (ZMod 2) (GaloisField 2 8))
      (u : Module.Basis (Fin 8) (ZMod 2) (GaloisField 2 8))
      (χ : Module.Basis (Fin (Module.finrank (ZMod 2) (GaloisField 2 8) - 7))
        (ZMod 2) (subspacePolynomialRange W)),
      Module.finrank (ZMod 2) W = 7 ∧
      (secretSharingScheme hα W u χ 99 (by decide : 1 ≤ 30)).IsCorrect ∧
      (secretSharingScheme hα W u χ 99 (by decide : 1 ≤ 30)).IsTPrivate 30 ∧
      (secretSharingScheme hα W u χ 99 (by decide : 1 ≤ 30)).bandwidth = 255 ∧
      dauMilenkovicBound 2 255 (dauMilenkovicL 256 256 (99 + 30 - 1)) = 255 ∧
      Nonempty (Fintype (GaloisField 2 8)) := by
  classical
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 8) = 8 := GaloisField.finrank 2 (by decide)
  have hcard : Fintype.card (GaloisField 2 8) = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 8), ZMod.card, hfin]
    norm_num
  let α : Fin 256 → GaloisField 2 8 := (Fintype.equivFinOfCardEq hcard).symm
  have hα : Function.Injective α := (Fintype.equivFinOfCardEq hcard).symm.injective
  let u : Module.Basis (Fin 8) (ZMod 2) (GaloisField 2 8) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 8) hfin
  let u7 : Fin 7 → GaloisField 2 8 := fun i ↦ u i.castSucc
  have hu7_li : LinearIndependent (ZMod 2) u7 :=
    u.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective 7)
  let W : Submodule (ZMod 2) (GaloisField 2 8) := Submodule.span (ZMod 2) (Set.range u7)
  have hW : Module.finrank (ZMod 2) W = 7 := by
    rw [finrank_span_eq_card hu7_li, Fintype.card_fin]
  have hrange : Module.finrank (ZMod 2) (subspacePolynomialRange W) =
      Module.finrank (ZMod 2) (GaloisField 2 8) - 7 := by
    rw [finrank_subspacePolynomialRange W, hW]
  let χ : Module.Basis (Fin (Module.finrank (ZMod 2) (GaloisField 2 8) - 7))
      (ZMod 2) (subspacePolynomialRange W) :=
    Module.finBasisOfFinrankEq (ZMod 2) (subspacePolynomialRange W) hrange
  have hnK : Fintype.card (Fin 256) = Fintype.card (GaloisField 2 8) := by
    rw [Fintype.card_fin, hcard]
  have hnm : Fintype.card (Fin 256) = Fintype.card (ZMod 2) ^ 7 + 99 + 30 - 1 := by
    rw [Fintype.card_fin, ZMod.card]
    norm_num
  obtain ⟨hcorr, hpriv, hbw_dm⟩ := secretSharing_attains_corollary2_bound hα W hW u χ
    (by decide : 1 ≤ 99) (by decide : 1 ≤ 30) hnK hnm
  have hbw255 : (secretSharingScheme hα W u χ 99 (by decide : 1 ≤ 30)).bandwidth = 255 := by
    rw [PrivateRepairScheme.bandwidth_eq, Fintype.card_fin, hfin]
  have hdm255 : dauMilenkovicBound 2 255 (dauMilenkovicL 256 256 (99 + 30 - 1)) = 255 := by
    have h := dauMilenkovicBound_eq_of_eq_pow (qB := 2) (n := 256) (k' := 99 + 30 - 1) (ℓ := 8)
      (m := 7) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    simpa using h
  exact ⟨α, hα, W, u, χ, hW, hcorr, hpriv, hbw255, hdm255, ⟨inferInstance⟩⟩

end RemarkTwoCorollaryTwoAndSectionFive

/-! ### Part 4: Errata 3b Counterexamples (Helper Rank Drop and $k + t - 1 > n - 1$) -/

section Errata3b

/-- Local primality witness for $p = 2$ in Errata 3b. -/
local instance instFactPrimeTwoErrata3b : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Local finite-type instance on $\mathbb{F}_4 = \mathrm{GF}(2^2)$ in Errata 3b. -/
noncomputable local instance instFintypeGF22Errata3b : Fintype (GaloisField 2 2) :=
  Fintype.ofFinite _

/-- **Errata 3b Counterexample, Part 1 (`full_version.tex:626-646`)**: on $[4, 1]_{\mathbb{F}_4}$
over $\mathbb{F}_2$ (`GaloisField 2 2` over `ZMod 2`) with $m = 1$ and $t = 2$, Construction II
(`secretSharingCRRS`) is $2$-private (`IsTPrivate 2`). For target $j^* = 0$, the valid support mask
$R(X) = X - \alpha_1$ has $\deg R = 1 = t - 1$ and $R(\alpha_0) \neq 0$, yet vanishes at helper
$\alpha_1$ ($R(\alpha_1) = 0$), collapsing helper row $1$'s $\mathbb{F}_2$-rank to $0$ so the
realized evaluation matrix has bandwidth $2 < 3 = b_{\min}(2, 3, L(4, 4, 2))$. -/
theorem errata3b_eval_matrix_rank_drop_counterexample :
    ∃ (α : Fin 4 → GaloisField 2 2) (hα : Function.Injective α)
      (W : Submodule (ZMod 2) (GaloisField 2 2))
      (u : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2))
      (hk : Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) W + 2 - 1 ≤
        Fintype.card (Fin 4) - 1)
      (R : ValidMaskPoly (GaloisField 2 2) 2 (α 0)),
      let S := secretSharingCRRS hα W u 1 (by decide : 1 ≤ 2) hk
      S.IsTPrivate 2 ∧
        R ∈ (S.randPMF 0).support ∧
        R.1.1.natDegree = 2 - 1 ∧
        R.1.1.eval (α 0) ≠ 0 ∧
        R.1.1.eval (α 1) = 0 ∧
        IsLinearRepairEvalMatrix (reedSolomonCode α 1) (ZMod 2) 0 (S.evalMatrix 0 R) 2 ∧
        S.rowBandwidth 0 R = 2 ∧
        (2 : ℤ) < dauMilenkovicBound 2 3 (dauMilenkovicL 4 4 (1 + 2 - 1)) ∧
        Nonempty (Fintype (GaloisField 2 2)) := by
  classical
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 (by decide)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := GaloisField 2 2), ZMod.card, hfin]
    norm_num
  let α : Fin 4 → GaloisField 2 2 := (Fintype.equivFinOfCardEq hcard).symm
  have hα : Function.Injective α := (Fintype.equivFinOfCardEq hcard).symm.injective
  let W : Submodule (ZMod 2) (GaloisField 2 2) :=
    Submodule.span (ZMod 2) {(1 : GaloisField 2 2)}
  have hW : Module.finrank (ZMod 2) W = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 2) ≠ 0)
  let u : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2) hfin
  have hk : Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) W + 2 - 1 ≤
      Fintype.card (Fin 4) - 1 := by
    rw [ZMod.card, hW, Fintype.card_fin]
    norm_num
  have hR_deg : X - C (α 1) ∈ Polynomial.degreeLT (GaloisField 2 2) 2 := by
    rw [mem_degreeLT]
    exact (degree_X_sub_C (α 1)).trans_lt (by norm_num)
  have hR0 : (X - C (α 1)).eval (α 0) ≠ 0 := by
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr (hα.ne (by decide : (0 : Fin 4) ≠ 1))
  let R : ValidMaskPoly (GaloisField 2 2) 2 (α 0) := ⟨⟨X - C (α 1), hR_deg⟩, hR0⟩
  let S := secretSharingCRRS hα W u 1 (by decide : 1 ≤ 2) hk
  let r : S.Rand 0 := R
  have hpriv : S.IsTPrivate 2 := secretSharingCRRS_isTPrivate hα W u 1 (by decide : 1 ≤ 2) hk
  have hsupp : r ∈ (S.randPMF 0).support := by
    change R ∈ (@uniformPMF (ValidMaskPoly (GaloisField 2 2) 2 (α 0)) inferInstance
      (nonempty_validMaskPoly (by decide : 1 ≤ 2) (α 0))).support
    rw [@support_uniformPMF (ValidMaskPoly (GaloisField 2 2) 2 (α 0)) inferInstance
      (nonempty_validMaskPoly (by decide : 1 ≤ 2) (α 0))]
    exact Set.mem_univ _
  have hrow1_zero : ∀ i : Fin 2, S.evalMatrix 0 r 1 i = 0 := fun i ↦ by
    rw [CanonicalRandomRepairScheme.evalMatrix_apply,
      S.parityPoly_eval_ne 0 r i (by decide : (1 : Fin 4) ≠ 0)]
    dsimp only [S, r]
    rw [secretSharingCRRS_maskPoly]
    simp [R]
  have hrk1 : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (S.evalMatrix 0 r 1))) = 0 := by
    have hbot : Submodule.span (ZMod 2) (Set.range (S.evalMatrix 0 r 1)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨i, rfl⟩
      exact hrow1_zero i
    rw [hbot, finrank_bot]
  have hrk_nz : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 →
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range (S.evalMatrix 0 r j))) = 1 := by
    intro j hj0 hj1
    have hRj : R.1.1.eval (α j) ≠ 0 := by
      simp only [R, eval_sub, eval_X, eval_C]
      exact sub_ne_zero.mpr (hα.ne hj1)
    have hrew : (fun i : Fin 2 ↦ S.evalMatrix 0 r j i) =
        fun i : Fin 2 ↦ ((grsNodalUnit hα j : GaloisField 2 2) * R.1.1.eval (α j)) *
          (subspaceParityCheckPoly W (u i) (α 0)).eval (α j) := by
      ext i
      rw [CanonicalRandomRepairScheme.evalMatrix_apply]
      dsimp only [S, r]
      rw [secretSharingCRRS_parityPoly, secretSharingParityCheckPoly_def, eval_mul]
      ring
    have hfn : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range (S.evalMatrix 0 r j))) =
        Module.finrank (ZMod 2) (GaloisField 2 2) - Module.finrank (ZMod 2) W := by
      change Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun i : Fin 2 ↦ S.evalMatrix 0 r j i)) = _
      rw [hrew]
      exact finrank_span_range_subspaceParityCheck W u hα hj0
        (mul_ne_zero (grsNodalUnit hα j).ne_zero hRj)
    rw [hfn, hfin, hW]
  have hbw2 : S.rowBandwidth 0 r = 2 := by
    rw [CanonicalRandomRepairScheme.rowBandwidth_def]
    have herase : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
    rw [herase, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hrk1, hrk_nz 2 (by decide) (by decide), hrk_nz 3 (by decide) (by decide)]
    norm_num
  have hmat := S.isLinearRepairEvalMatrix (by decide : 1 ≤ Fintype.card (Fin 4)) 0 hsupp
  rw [hbw2] at hmat
  have hdm3 : dauMilenkovicBound 2 3 (dauMilenkovicL 4 4 (1 + 2 - 1)) = 3 :=
    dauMilenkovicBound_galoisField_two_two
  refine ⟨α, hα, W, u, hk, R, hpriv, hsupp, ?_, hR0, ?_, hmat, hbw2, ?_, ⟨inferInstance⟩⟩
  · simp [R]
  · simp [R]
  · rw [hdm3]
    omega

/-- **Errata 3b Counterexample, Part 2 (`full_version.tex:636-646`)**: Theorem 3 omits the
boundary hypothesis $k + t - 1 \le n - 1$ (equivalently $k + t \le n$). On $[4, 3]_{\mathbb{F}_4}$,
taking $t = 2$ ($k + t - 1 = 4 > 3$) makes the Dau–Milenkovic parameter $L = 0$ (division by zero
in $\log_2((n - 1)/L)$), while $t = 3$ ($k + t - 1 = 5 > 3$) makes $L = -3/4 < 0$. -/
theorem errata3b_k_add_t_gt_n_zero_L :
    dauMilenkovicL 4 4 (3 + 2 - 1) = 0 ∧
      dauMilenkovicL 4 4 (3 + 3 - 1) < 0 := by
  constructor
  · rw [dauMilenkovicL_private_eq 4 4 3 2 (by decide)]
    norm_num
  · rw [dauMilenkovicL_private_eq 4 4 3 3 (by decide)]
    norm_num

end Errata3b

end Papers.arxiv_2405_06583
