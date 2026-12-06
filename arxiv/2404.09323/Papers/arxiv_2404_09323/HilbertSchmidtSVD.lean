module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.InnerProductSpace.Schmidt
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt

/-!
# Hilbert–Schmidt Operators and Proper Orthogonal Decomposition

Formalization of the Hilbert–Schmidt and Proper Orthogonal Decomposition (POD) theory in
Section 2.1 ("POD and Hilbert-Schmidt operators") of Xuejian Li, John R. Singler, and
Xiaoming He, "Incremental data compression for PDE-constrained optimization with a data
assimilation application" (`arXiv:2404.09323`).

## Main declarations

* `Papers.arxiv_2404_09323.isCompactOperator_of_isHilbertSchmidt`,
  `Papers.arxiv_2404_09323.isHilbertSchmidt_of_isCompactOperator`,
  `Papers.arxiv_2404_09323.isHilbertSchmidt_of_schmidtBasis`,
  `sq_hilbertSchmidtNorm_eq_sum_sq_singularValues`, `invSqrtDiagCLM`,
  `isCompactOperator_invSqrtDiagCLM`, `not_isHilbertSchmidt_invSqrtDiagCLM`,
  `exists_isCompactOperator_not_isHilbertSchmidt`.
* `Papers.arxiv_2404_09323.podOperator`, `isHilbertSchmidt_podOperator`,
  `sq_hilbertSchmidtNorm_podOperator`, `sq_hilbertSchmidtNorm_sub_comp_podOperator`,
  `sq_hilbertSchmidtNorm_sub_starProjection_podOperator`, `truncatedSVDCLM`,
  `finrank_range_truncatedSVDCLM_le`, `sq_hilbertSchmidtNorm_sub_truncatedSVDCLM`,
  `hilbertSchmidtNorm_sub_truncatedSVDCLM_le`, `podSpan`, `podRangeOperator`,
  `exists_pod_optimal_subspace`, `exists_pod_optimal_modes`.

## Source correspondence

Section 2.1 of `sn-article.tex`: `\label{HSd}` (uses upstream
`ContinuousLinearMap.IsHilbertSchmidt` and `IsHilbertSchmidt.tsum_norm_sq_apply`); `\label{SVDC}`
& Remark (`isHilbertSchmidt_of_isCompactOperator`, `isHilbertSchmidt_of_schmidtBasis`,
`sq_hilbertSchmidtNorm_eq_sum_sq_singularValues`, `isCompactOperator_of_isHilbertSchmidt`,
`invSqrtDiagCLM`, `isCompactOperator_invSqrtDiagCLM`, `not_isHilbertSchmidt_invSqrtDiagCLM`,
`exists_isCompactOperator_not_isHilbertSchmidt`); `\label{svdoperator}`, `\label{HSnorm}`
(`podOperator`, `isHilbertSchmidt_podOperator`, `sq_hilbertSchmidtNorm_podOperator`);
`\label{PODproblem}`, `\label{H1}`, `\label{H2}` (`sq_hilbertSchmidtNorm_sub_comp_podOperator`,
`sq_hilbertSchmidtNorm_sub_starProjection_podOperator`, `truncatedSVDCLM`,
`sq_hilbertSchmidtNorm_sub_truncatedSVDCLM`, `hilbertSchmidtNorm_sub_truncatedSVDCLM_le`,
`exists_pod_optimal_subspace`, `exists_pod_optimal_modes`).

## Formalization notes

Statements `\label{PODproblem}`, `\label{H1}`, and `\label{H2}` are formalized with squared
projection errors; counterexamples refuting the unsquared printed inequalities appear in
`WeightedSVD.lean`.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2404_09323

section HilbertSchmidt
variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Every Hilbert–Schmidt operator is compact. -/
theorem isCompactOperator_of_isHilbertSchmidt {B : X →L[ℝ] Y} (hB : B.IsHilbertSchmidt) :
    IsCompactOperator B := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ X
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (hB.hilbertSchmidtEnergy_ne_top b)

/-! ### Singular-value characterization (`SVDC`) and compact non-HS witness -/

/-- Index set of a Schmidt Hilbert basis for a compact operator `B`. -/
noncomputable def schmidtHilbertBasisSet {B : X →L[ℝ] Y} (hB : IsCompactOperator B) : Set X :=
  hB.exists_hilbertBasis_pairwise_inner_eq_zero.choose
/-- A Schmidt Hilbert basis for a compact operator `B`. -/
noncomputable def schmidtHilbertBasis {B : X →L[ℝ] Y} (hB : IsCompactOperator B) :
    HilbertBasis (schmidtHilbertBasisSet hB) ℝ X :=
  hB.exists_hilbertBasis_pairwise_inner_eq_zero.choose_spec.choose
omit [CompleteSpace Y] in
/-- Images of `schmidtHilbertBasis hB` under `B` are pairwise orthogonal. -/
theorem schmidtHilbertBasis_pairwise {B : X →L[ℝ] Y} (hB : IsCompactOperator B) :
    Pairwise fun i j ↦ ⟪B (schmidtHilbertBasis hB i), B (schmidtHilbertBasis hB j)⟫_ℝ = 0 :=
  hB.exists_hilbertBasis_pairwise_inner_eq_zero.choose_spec.choose_spec.2
omit [CompleteSpace Y] in
/-- A compact operator whose Schmidt singular values are square-summable is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_isCompactOperator {B : X →L[ℝ] Y} (hB : IsCompactOperator B)
    (hsum : Summable fun i ↦ ‖B (schmidtHilbertBasis hB i)‖ ^ 2) :
    B.IsHilbertSchmidt ∧ B.hilbertSchmidtNorm ^ 2 = ∑' i, ‖B (schmidtHilbertBasis hB i)‖ ^ 2 :=
  let hHS : B.IsHilbertSchmidt :=
    (B.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top (schmidtHilbertBasis hB)).mpr
      ((B.hilbertSchmidtEnergy_ne_top_iff_summable (schmidtHilbertBasis hB)).mpr hsum)
  ⟨hHS, (hHS.tsum_norm_sq_apply (schmidtHilbertBasis hB)).symm⟩
omit [CompleteSpace Y] in
/-- Given a Hilbert basis `b` whose `B`-images are pairwise orthogonal and square-summable,
`B` is Hilbert–Schmidt and `‖B x‖ ^ 2` expands by Pythagoras in `b`. -/
theorem isHilbertSchmidt_of_schmidtBasis {ι : Type*} (B : X →L[ℝ] Y)
    (b : HilbertBasis ι ℝ X) (hb : Pairwise fun i j ↦ ⟪B (b i), B (b j)⟫_ℝ = 0)
    (hsum : Summable fun i ↦ ‖B (b i)‖ ^ 2) :
    B.IsHilbertSchmidt ∧ B.hilbertSchmidtNorm ^ 2 = ∑' i, ‖B (b i)‖ ^ 2 ∧
      ∀ x : X, HasSum (fun i ↦ ‖⟪b i, x⟫_ℝ‖ ^ 2 * ‖B (b i)‖ ^ 2) (‖B x‖ ^ 2) :=
  let hHS : B.IsHilbertSchmidt :=
    (B.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr
      ((B.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr hsum)
  ⟨hHS, (hHS.tsum_norm_sq_apply b).symm, fun x ↦ b.hasSum_norm_sq_inner_mul_norm_sq_apply hb x⟩
/-- In finite dimensions, `B.hilbertSchmidtNorm ^ 2` equals the sum of squared singular values. -/
theorem sq_hilbertSchmidtNorm_eq_sum_sq_singularValues {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E →L[ℝ] F) :
    B.hilbertSchmidtNorm ^ 2 = B.toLinearMap.singularValues.sum (fun _ s ↦ s ^ 2) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ E
  have hnn : 0 ≤ B.toLinearMap.singularValues.sum (fun _ s ↦ s ^ 2) :=
    Finsupp.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [B.sq_hilbertSchmidtNorm b, ContinuousLinearMap.hilbertSchmidtEnergy_eq_ofReal_sq_frobenius,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  simpa [TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues] using
    Real.sq_sqrt hnn

private theorem invSqrtWeight_pos (n : ℕ) : 0 < (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
private theorem invSqrtWeight_le_one (n : ℕ) : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.succ_le_succ n.zero_le) (by norm_num)

private theorem l2_norm_le_mul {f x : lp (fun _ : ℕ ↦ ℝ) 2} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ n, ‖f n‖ ≤ c * ‖x n‖) : ‖f‖ ≤ c * ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hfs := (lp.memℓp f).summable hp; have hxs := (lp.memℓp x).summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hfs hxs
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp ?_
  calc ‖f‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by simpa using lp.norm_rpow_eq_tsum hp f
    _ ≤ ∑' n, (c * ‖x n‖) ^ 2 := hfs.tsum_le_tsum (fun n ↦ pow_le_pow_left₀ (norm_nonneg _)
          (hf n) 2) (by simpa [mul_pow] using hxs.mul_left (c ^ 2))
    _ = c ^ 2 * ∑' n, ‖x n‖ ^ 2 := by simp_rw [mul_pow, tsum_mul_left]
    _ = (c * ‖x‖) ^ 2 := by rw [mul_pow]; congr 1; simpa using (lp.norm_rpow_eq_tsum hp x).symm

private noncomputable def l2Basis : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
private theorem l2Basis_eq (i : ℕ) : l2Basis i = lp.single 2 i (1 : ℝ) := by
  rw [← l2Basis.repr_symm_single i]; rfl

private noncomputable def truncInvSqrtDiagCLM (N : ℕ) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  ∑ i ∈ Finset.range N, ((i + 1 : ℝ) ^ (-(1 / 2 : ℝ))) •
    ((innerSL ℝ (l2Basis i)).smulRight (l2Basis i))

private theorem truncInvSqrtDiagCLM_apply (N : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    truncInvSqrtDiagCLM N x n = if n < N then (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * x n else 0 := by
  have hb_inner (i : ℕ) : ⟪l2Basis i, x⟫_ℝ = x i := by rw [← l2Basis.repr_apply_apply]; rfl
  have hb_apply (i : ℕ) : l2Basis i n = if i = n then 1 else 0 := by
    rw [l2Basis_eq i, lp.single_apply]; simp [Pi.single_apply, eq_comm]
  simp only [truncInvSqrtDiagCLM, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, hb_inner, hb_apply, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · rw [Finset.sum_eq_single n (fun i _ hin ↦ by simp [hin]) (by simp [hn])]; simp
  · exact Finset.sum_eq_zero fun i hi ↦ by
      simp [show i ≠ n from fun h ↦ hn (h ▸ Finset.mem_range.mp hi)]

private theorem invSqrtWeight_mul_norm_le (n : ℕ) (r : ℝ) :
    ‖(n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * r‖ ≤ ‖r‖ := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (invSqrtWeight_pos n)]
  exact mul_le_of_le_one_left (abs_nonneg r) (invSqrtWeight_le_one n)

/-- Diagonal operator on `ℓ²(ℕ, ℝ)` multiplying the `n`-th coordinate by `(n + 1) ^ (-1/2)`. -/
noncomputable def invSqrtDiagCLM : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  let f : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * x n,
        (lp.memℓp x).mono' fun n ↦ by exact invSqrtWeight_mul_norm_le n (x n)⟩
      map_add' := fun x y ↦ by
        ext n; change (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (x n + y n) = _ + _; ring
      map_smul' := fun c x ↦ by
        ext n; change (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (c * x n) = c * _; ring }
  LinearMap.mkContinuous f 1 fun x ↦ by
    refine l2_norm_le_mul (f := f x) (x := x) zero_le_one fun n ↦ ?_
    change ‖(n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * x n‖ ≤ 1 * ‖x n‖
    rw [one_mul]; exact invSqrtWeight_mul_norm_le n (x n)

@[simp, grind =] theorem invSqrtDiagCLM_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    invSqrtDiagCLM x n = (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * x n := rfl

/-- `invSqrtDiagCLM` is compact as the operator-norm limit of finite-rank truncations. -/
theorem isCompactOperator_invSqrtDiagCLM : IsCompactOperator invSqrtDiagCLM := by
  have hcomp (N : ℕ) : IsCompactOperator (truncInvSqrtDiagCLM N) :=
    (compactOperator (RingHom.id ℝ) _ _).sum_mem fun i _ ↦
      (compactOperator (RingHom.id ℝ) _ _).smul_mem _
        ((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ (l2Basis i))).clm_comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (l2Basis i)))
  have hbound (N : ℕ) :
      ‖invSqrtDiagCLM - truncInvSqrtDiagCLM N‖ ≤ (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (invSqrtWeight_pos N).le fun x ↦
      l2_norm_le_mul (invSqrtWeight_pos N).le fun n ↦ ?_
    rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, invSqrtDiagCLM_apply, truncInvSqrtDiagCLM_apply]
    split_ifs with hn
    · simp only [sub_self, norm_zero]; exact mul_nonneg (invSqrtWeight_pos N).le (norm_nonneg _)
    · rw [sub_zero, norm_mul, Real.norm_of_nonneg (invSqrtWeight_pos n).le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast Nat.succ_le_succ (not_lt.mp hn)) (by norm_num)) (norm_nonneg _)
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero
    (fun _ ↦ norm_nonneg _) (fun N ↦ by simpa [norm_sub_rev] using hbound N)
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)))
    (Filter.Eventually.of_forall hcomp)

/-- `invSqrtDiagCLM` is not Hilbert–Schmidt since the harmonic series diverges. -/
theorem not_isHilbertSchmidt_invSqrtDiagCLM : ¬ invSqrtDiagCLM.IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ l2Basis,
    ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  have hcol (i : ℕ) : ‖invSqrtDiagCLM (l2Basis i)‖ ^ 2 = ((i + 1 : ℕ) : ℝ)⁻¹ := by
    have heq : invSqrtDiagCLM (l2Basis i) =
        ((i + 1 : ℝ) ^ (-(1 / 2 : ℝ))) • lp.single 2 i (1 : ℝ) := by
      ext n; rw [invSqrtDiagCLM_apply, l2Basis_eq i, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply, Pi.single_apply]; split_ifs with hin <;> simp [hin]
    rw [heq, norm_smul, lp.norm_single (by norm_num), norm_one, mul_one,
      Real.norm_of_nonneg (invSqrtWeight_pos i).le, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]; norm_num [Real.rpow_neg_one]
  simp_rw [hcol]
  exact_mod_cast mt (_root_.summable_nat_add_iff 1).1 Real.not_summable_natCast_inv

/-- Not every compact operator between real Hilbert spaces is Hilbert–Schmidt. -/
theorem exists_isCompactOperator_not_isHilbertSchmidt :
    ∃ B : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
      IsCompactOperator B ∧ ¬ B.IsHilbertSchmidt :=
  ⟨invSqrtDiagCLM, isCompactOperator_invSqrtDiagCLM, not_isHilbertSchmidt_invSqrtDiagCLM⟩
end HilbertSchmidt

section POD
/-- The POD snapshot operator `z ↦ ∑ j, z j • u j` mapping `EuclideanSpace ℝ (Fin n)` to `X`. -/
noncomputable def podOperator {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : Fin n → X) : EuclideanSpace ℝ (Fin n) →L[ℝ] X :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ∑ j : Fin n, z j • u j
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [smul_smul, Finset.smul_sum] }
section PODBasic
variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
theorem podOperator_def (u : Fin n → X) (z : EuclideanSpace ℝ (Fin n)) :
    podOperator u z = ∑ j : Fin n, z j • u j := rfl
@[simp, grind =] theorem podOperator_apply (u : Fin n → X) (z : EuclideanSpace ℝ (Fin n)) :
    podOperator u z = ∑ j : Fin n, z j • u j := rfl
/-- Evaluating `podOperator u` at the `j`-th standard unit vector recovers `u j`. -/
theorem podOperator_single (u : Fin n → X) (j : Fin n) :
    podOperator u (EuclideanSpace.single j (1 : ℝ)) = u j := by
  rw [podOperator_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [EuclideanSpace.single]
  · exact fun i _ hij ↦ by simp [EuclideanSpace.single, hij]
@[simp] theorem podOperator_zero : podOperator (0 : Fin n → X) = 0 := by ext z; simp
@[simp] theorem podOperator_add (u v : Fin n → X) :
    podOperator (u + v) = podOperator u + podOperator v := by
  ext z; simp [smul_add, Finset.sum_add_distrib]
@[simp] theorem podOperator_sub (u v : Fin n → X) :
    podOperator (u - v) = podOperator u - podOperator v := by
  ext z; simp [smul_sub, Finset.sum_sub_distrib]
@[simp] theorem podOperator_smul (c : ℝ) (u : Fin n → X) :
    podOperator (c • u) = c • podOperator u := by
  ext z; simp [smul_comm _ c, Finset.smul_sum]
/-- Subtracting a post-composed operator `P` from `podOperator u` acts snapshot-wise. -/
theorem podOperator_sub_comp_eq (u : Fin n → X) (P : X →L[ℝ] X) :
    podOperator u - P.comp (podOperator u) = podOperator (fun j ↦ u j - P (u j)) := by
  ext z; simp [podOperator_apply, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
end PODBasic

section PODHilbert
variable {n r : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
/-- Every POD snapshot operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_podOperator (u : Fin n → X) : (podOperator u).IsHilbertSchmidt :=
  ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional (podOperator u)
/-- The squared Hilbert–Schmidt norm of `podOperator u` equals `∑ j, ‖u j‖ ^ 2`. -/
theorem sq_hilbertSchmidtNorm_podOperator (u : Fin n → X) :
    (podOperator u).hilbertSchmidtNorm ^ 2 = ∑ j : Fin n, ‖u j‖ ^ 2 := by
  rw [← (isHilbertSchmidt_podOperator u).tsum_norm_sq_apply
    (EuclideanSpace.basisFun (Fin n) ℝ).toHilbertBasis, tsum_fintype]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.basisFun_apply, podOperator_single]
/-- For any `P : X →L[ℝ] X`,
`‖podOperator u - P ∘ podOperator u‖_HS ^ 2 = ∑ j, ‖u j - P (u j)‖ ^ 2`. -/
theorem sq_hilbertSchmidtNorm_sub_comp_podOperator (u : Fin n → X) (P : X →L[ℝ] X) :
    ((podOperator u) - P.comp (podOperator u)).hilbertSchmidtNorm ^ 2 =
      ∑ j : Fin n, ‖u j - P (u j)‖ ^ 2 := by
  rw [podOperator_sub_comp_eq, sq_hilbertSchmidtNorm_podOperator]

/-- POD truncation identity for an orthonormal family `Φ : Fin r → X`. -/
theorem sq_hilbertSchmidtNorm_sub_starProjection_podOperator (u : Fin n → X) {Φ : Fin r → X}
    (hΦ : Orthonormal ℝ Φ) :
    let S := Submodule.span ℝ (Set.range Φ)
    let _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
    let P := S.starProjection
    ((podOperator u) - P.comp (podOperator u)).hilbertSchmidtNorm ^ 2 =
        ∑ j : Fin n, ‖u j - P (u j)‖ ^ 2 ∧
      ((podOperator u) - P.comp (podOperator u)).hilbertSchmidtNorm ^ 2 =
        ∑ j : Fin n, ‖u j‖ ^ 2 - ∑ j : Fin n, ∑ k : Fin r, ⟪Φ k, u j⟫_ℝ ^ 2 := by
  classical
  intro S _ P
  have h1 := sq_hilbertSchmidtNorm_sub_comp_podOperator u P
  have hP (j : Fin n) : P (u j) = ∑ k : Fin r, ⟪Φ k, u j⟫_ℝ • Φ k := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
      fun w hw ↦ ?_
    induction hw using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨k, rfl⟩; simp [inner_sub_left, sum_inner, inner_smul_left,
        orthonormal_iff_ite.mp hΦ, real_inner_comm (Φ k) (u j)]
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_right, hx, mul_zero]
  have hnorm_P (j : Fin n) : ‖P (u j)‖ ^ 2 = ∑ k : Fin r, ⟪Φ k, u j⟫_ℝ ^ 2 := by
    rw [hP j, ← real_inner_self_eq_norm_sq, sum_inner]
    simp [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hΦ, sq]
  have hres (j : Fin n) : ‖u j - P (u j)‖ ^ 2 = ‖u j‖ ^ 2 - ∑ k : Fin r, ⟪Φ k, u j⟫_ℝ ^ 2 := by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (Submodule.starProjection_inner_eq_zero (u j) (P (u j)) (Submodule.coe_mem _))
    rw [sub_add_cancel] at hpyth; simp only [← sq] at hpyth; linarith [hnorm_P j]
  refine ⟨h1, h1.trans ?_⟩; simp_rw [hres, Finset.sum_sub_distrib]

end PODHilbert

section TruncatedSVD
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The rank-`r` truncated singular value decomposition of `B : E →L[ℝ] F`. -/
noncomputable def truncatedSVDCLM (B : E →L[ℝ] F) (r : ℕ) : E →L[ℝ] F :=
  ∑ i : Fin (Module.finrank ℝ E), if (i : ℕ) < r then B.toLinearMap.singularValues i •
    InnerProductSpace.rankOne ℝ (B.toLinearMap.leftSingularVector i)
      (B.toLinearMap.rightSingularBasis i) else 0

theorem truncatedSVDCLM_def (B : E →L[ℝ] F) (r : ℕ) :
    truncatedSVDCLM B r = ∑ i : Fin (Module.finrank ℝ E),
      if (i : ℕ) < r then B.toLinearMap.singularValues i •
        InnerProductSpace.rankOne ℝ (B.toLinearMap.leftSingularVector i)
          (B.toLinearMap.rightSingularBasis i) else 0 := rfl

@[simp, grind =] theorem truncatedSVDCLM_apply (B : E →L[ℝ] F) (r : ℕ) (x : E) :
    truncatedSVDCLM B r x = ∑ i : Fin (Module.finrank ℝ E), if (i : ℕ) < r then
      B.toLinearMap.singularValues i • ⟪B.toLinearMap.rightSingularBasis i, x⟫_ℝ •
        B.toLinearMap.leftSingularVector i else 0 := by
  rw [truncatedSVDCLM_def, sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [InnerProductSpace.rankOne_apply]

/-- The range of `truncatedSVDCLM B r` has dimension at most `r`. -/
theorem finrank_range_truncatedSVDCLM_le (B : E →L[ℝ] F) (r : ℕ) :
    Module.finrank ℝ (LinearMap.range (truncatedSVDCLM B r : E →ₗ[ℝ] F)) ≤ r := by
  classical
  let s : Finset (Fin (Module.finrank ℝ E)) := Finset.univ.filter fun i ↦ (i : ℕ) < r
  have hrange : LinearMap.range (truncatedSVDCLM B r : E →ₗ[ℝ] F) ≤
      Submodule.span ℝ (s.image B.toLinearMap.leftSingularVector : Set F) := by
    rintro _ ⟨x, rfl⟩; change truncatedSVDCLM B r x ∈ _; rw [truncatedSVDCLM_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_; split_ifs with hi
    · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (by simpa [s] using hi)))))
    · exact Submodule.zero_mem _
  exact (Submodule.finrank_mono hrange).trans <| (finrank_span_finset_le_card _).trans <|
    Finset.card_image_le.trans <| Fin.card_filter_val_lt.trans_le (min_le_right _ _)

/-- Tail identity for `truncatedSVDCLM`: `‖B - B_r‖_HS^2 = ∑_{i ≥ r} σ_i(B)^2`. -/
theorem sq_hilbertSchmidtNorm_sub_truncatedSVDCLM (B : E →L[ℝ] F) (r : ℕ) :
    (B - truncatedSVDCLM B r).hilbertSchmidtNorm ^ 2 =
      ∑ i : Fin (Module.finrank ℝ E),
        if r ≤ i.1 then B.toLinearMap.singularValues i ^ 2 else 0 := by
  classical
  have hB : B = ∑ i : Fin (Module.finrank ℝ E), B.toLinearMap.singularValues i •
      InnerProductSpace.rankOne ℝ (B.toLinearMap.leftSingularVector i)
        (B.toLinearMap.rightSingularBasis i) := ContinuousLinearMap.coe_injective <| by
    simpa [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul] using
      B.toLinearMap.eq_sum_singularValues_smul_rankOne
  have hsub : B - truncatedSVDCLM B r = ∑ i : Fin (Module.finrank ℝ E),
      if r ≤ (i : ℕ) then B.toLinearMap.singularValues i •
        InnerProductSpace.rankOne ℝ (B.toLinearMap.leftSingularVector i)
          (B.toLinearMap.rightSingularBasis i) else 0 := by
    conv_lhs => lhs; rw [hB]
    rw [truncatedSVDCLM_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : (i : ℕ) < r <;> simp [hi, not_le]
  let v := B.toLinearMap.rightSingularBasis
  rw [← (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _).tsum_norm_sq_apply
    v.toHilbertBasis, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (B - truncatedSVDCLM B r) (v.toHilbertBasis j) =
      if r ≤ (j : ℕ) then B.toLinearMap (v j) else 0 := by
    rw [OrthonormalBasis.coe_toHilbertBasis, hsub, sum_apply]
    have hterm (i : Fin (Module.finrank ℝ E)) :
        (if r ≤ (i : ℕ) then B.toLinearMap.singularValues i •
          InnerProductSpace.rankOne ℝ (B.toLinearMap.leftSingularVector i) (v i) else 0) (v j) =
          if i = j then (if r ≤ (j : ℕ) then B.toLinearMap (v j) else 0) else 0 := by
      rcases eq_or_ne i j with rfl | hij <;> by_cases hir : r ≤ (i : ℕ)
      · simp only [hir, reduceIte, smul_apply, InnerProductSpace.rankOne_apply,
          orthonormal_iff_ite.mp v.orthonormal, one_smul]
        exact (B.toLinearMap.apply_rightSingularBasis i).symm
      · simp [hir]
      · simp [hir, hij, InnerProductSpace.rankOne_apply, v.inner_eq_zero hij]
      · simp [hir, hij]
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, reduceIte] using
      Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hterm i
  rw [hj]; split_ifs with hjr
  · change ‖B.toLinearMap (v j)‖ ^ 2 = _; rw [B.toLinearMap.norm_apply_rightSingularBasis j]
  · simp

/-- Hilbert–Schmidt Eckart–Young optimality: among operators of rank `≤ r`,
`truncatedSVDCLM B r` minimizes `‖B - K‖_HS`. -/
theorem hilbertSchmidtNorm_sub_truncatedSVDCLM_le (B K : E →L[ℝ] F) {r : ℕ} (hK : K.rank ≤ r) :
    (B - truncatedSVDCLM B r).hilbertSchmidtNorm ≤ (B - K).hilbertSchmidtNorm := by
  classical
  refine (sq_le_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).mp ?_
  rw [sq_hilbertSchmidtNorm_sub_truncatedSVDCLM, sq_hilbertSchmidtNorm_eq_sum_sq_singularValues,
    ← (B - K).toLinearMap.sum_fin_singularValues (· ^ 2) (by simp)]
  let n := Module.finrank ℝ E
  let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)
  let f : Fin n → Fin n := fun i ↦ ⟨i.1 - r, (Nat.sub_le i.1 r).trans_lt i.2⟩
  let g : Fin n → ℝ := fun k ↦ B.toLinearMap.singularValues (k.1 + r) ^ 2
  have hf_inj : Set.InjOn f s := fun a ha b hb hab ↦ Fin.ext <| by
    have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
    have := congrArg Fin.val hab; dsimp [f] at this; omega
  have hsum_le : (∑ i : Fin n, if r ≤ i.1 then B.toLinearMap.singularValues i ^ 2 else 0) ≤
      ∑ k : Fin n, g k :=
    calc (∑ i : Fin n, if r ≤ i.1 then B.toLinearMap.singularValues i ^ 2 else 0)
        = ∑ i ∈ s, g (f i) := by
            rw [← Finset.sum_filter]; exact Finset.sum_congr rfl fun i hi ↦ by
              simp [g, f, Nat.sub_add_cancel (Finset.mem_filter.mp hi).2]
      _ = ∑ k ∈ s.image f, g k := (Finset.sum_image hf_inj).symm
      _ ≤ ∑ k : Fin n, g k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  refine hsum_le.trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hadd := ContinuousLinearMap.singularValue_add_index_le (B - K) K k.1 r
  rw [sub_add_cancel, ContinuousLinearMap.singularValue_eq_zero_of_rank_le hK, add_zero] at hadd
  exact pow_le_pow_left₀ (B.toLinearMap.singularValues_nonneg _)
    (by simpa only [← ContinuousLinearMap.singularValue_eq_linearMap_singularValues] using
      NNReal.coe_le_coe.mpr hadd) 2

end TruncatedSVD

section ArbitraryHilbertPODOptimality
section PODSpanBasic
variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Finite-dimensional snapshot span `Submodule.span ℝ (Set.range u)` inside `X`. -/
def podSpan (u : Fin n → X) : Submodule ℝ X := Submodule.span ℝ (Set.range u)

theorem podSpan_def (u : Fin n → X) : podSpan u = Submodule.span ℝ (Set.range u) := rfl

instance instFiniteDimensionalPodSpan (u : Fin n → X) : FiniteDimensional ℝ (podSpan u) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range u)

private theorem podOperator_mem_podSpan (u : Fin n → X) (z : EuclideanSpace ℝ (Fin n)) :
    podOperator u z ∈ podSpan u := by
  rw [podSpan_def, podOperator_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Corestriction of `podOperator u` onto its finite-dimensional snapshot span `podSpan u`. -/
noncomputable def podRangeOperator (u : Fin n → X) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] podSpan u :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ⟨podOperator u z, by
        rw [podSpan_def, podOperator_apply]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)⟩
      map_add' := fun x y ↦ Subtype.ext ((podOperator u).map_add x y)
      map_smul' := fun c x ↦ Subtype.ext ((podOperator u).map_smul c x) }

@[simp, grind =] theorem coe_podRangeOperator_apply (u : Fin n → X)
    (z : EuclideanSpace ℝ (Fin n)) : (podRangeOperator u z : X) = podOperator u z := rfl

theorem subtypeL_comp_podRangeOperator (u : Fin n → X) :
    (podSpan u).subtypeL.comp (podRangeOperator u) = podOperator u := rfl
end PODSpanBasic

variable {n r : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

private theorem hilbertSchmidtNorm_sq_subtypeL_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (R : Submodule ℝ X)
    (B : E →L[ℝ] R) : (R.subtypeL.comp B).hilbertSchmidtNorm ^ 2 = B.hilbertSchmidtNorm ^ 2 := by
  let b := (stdOrthonormalBasis ℝ E).toHilbertBasis
  rw [← (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _).tsum_norm_sq_apply b,
    ← (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional B).tsum_norm_sq_apply b]
  exact tsum_congr fun i ↦ by simp [ContinuousLinearMap.comp_apply]

private theorem hilbertSchmidtNorm_subtypeL_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (R : Submodule ℝ X)
    (B : E →L[ℝ] R) : (R.subtypeL.comp B).hilbertSchmidtNorm = B.hilbertSchmidtNorm :=
  (sq_eq_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).mp (hilbertSchmidtNorm_sq_subtypeL_comp R B)

private theorem hilbertSchmidtNorm_comp_le_of_norm_le {Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [InnerProductSpace ℝ Y₂]
    (P : Y₁ →L[ℝ] Y₂) (hP : ∀ y : Y₁, ‖P y‖ ≤ ‖y‖)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y₁) :
    (P.comp A).hilbertSchmidtNorm ≤ A.hilbertSchmidtNorm := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toHilbertBasis
  refine (sq_le_sq₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)).mp ?_
  rw [← (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional _).tsum_norm_sq_apply b,
    ← (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional A).tsum_norm_sq_apply b,
    tsum_fintype, tsum_fintype]
  exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hP _) 2

private noncomputable def clmRangeCorestrict (R : Submodule ℝ X)
    (P : X →L[ℝ] X) (hP : ∀ x, P x ∈ R)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] X) : EuclideanSpace ℝ (Fin n) →L[ℝ] R :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ ⟨P (T z), hP (T z)⟩
      map_add' := fun x y ↦ Subtype.ext (by simp)
      map_smul' := fun c x ↦ Subtype.ext (by simp) }

private theorem clmRangeCorestrict_rank_le (R : Submodule ℝ X)
    (P : X →L[ℝ] X) (hP : ∀ x, P x ∈ R)
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] X) :
    (clmRangeCorestrict R P hP T).rank ≤ T.rank := by
  let T_R := clmRangeCorestrict R P hP T
  have hcomp : R.subtypeL.comp T_R = P.comp T := rfl
  have hinj : Function.Injective R.subtypeL.toLinearMap := R.injective_subtype
  have hrank_eq : T_R.rank = (P.comp T).rank := by
    change Module.rank ℝ (LinearMap.range T_R.toLinearMap) =
      Module.rank ℝ (LinearMap.range (R.subtypeL.comp T_R).toLinearMap)
    have hcomp_lm : (R.subtypeL.comp T_R).toLinearMap =
        R.subtypeL.toLinearMap.comp T_R.toLinearMap := rfl
    rw [hcomp_lm, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective R.subtypeL.toLinearMap hinj _).rank_eq
  rw [hrank_eq]
  change Module.rank ℝ (LinearMap.range (P.toLinearMap.comp T.toLinearMap)) ≤ _
  rw [LinearMap.range_comp]
  exact rank_map_le _ _

/-- **POD optimality and Eckart–Young on an arbitrary real Hilbert space `X`**:
for any snapshots `u : Fin n → X` and rank budget `r : ℕ`, with
`s := Module.finrank ℝ (LinearMap.range (podRangeOperator u).toLinearMap)`,
there exist `min r s` orthonormal POD modes `Φ : Fin (min r s) → X` spanning `X_r ≤ podSpan u`
of dimension `min r s` (`≤ r`) such that `P_r := X_r.starProjection` satisfies:
1. `P_r ∘L podOperator u = (podSpan u).subtypeL ∘L truncatedSVDCLM (podRangeOperator u) r`;
2. `‖podOperator u - P_r ∘L podOperator u‖_HS^2 = ∑ j, ‖u j - P_r (u j)‖^2 = ∑_{i ≥ r} σ_i^2`;
3. `P_r` minimizes `∑ j, ‖u j - K.starProjection (u j)‖^2` over all finite-dimensional subspaces
   `K ≤ X` with `Module.finrank ℝ K ≤ r`;
4. `P_r ∘L podOperator u` minimizes `‖podOperator u - T‖_HS` over all bounded rank-`≤ r`
   operators `T : EuclideanSpace ℝ (Fin n) →L[ℝ] X`. -/
theorem exists_pod_optimal_subspace (u : Fin n → X) (r : ℕ) :
    let U_R := podRangeOperator u
    let s := Module.finrank ℝ (LinearMap.range U_R.toLinearMap)
    ∃ (Φ : Fin (min r s) → X),
      Orthonormal ℝ Φ ∧
      let X_r := Submodule.span ℝ (Set.range Φ)
      let _ : FiniteDimensional ℝ X_r := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
      let P_r := X_r.starProjection
      Module.finrank ℝ X_r = min r s ∧
      P_r.comp (podOperator u) = (podSpan u).subtypeL.comp (truncatedSVDCLM U_R r) ∧
      ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm ^ 2 =
        ∑ j : Fin n, ‖u j - P_r (u j)‖ ^ 2 ∧
      ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm ^ 2 =
        (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          if r ≤ i.1 then U_R.toLinearMap.singularValues i ^ 2 else 0) ∧
      (∀ (K : Submodule ℝ X) [FiniteDimensional ℝ K],
        Module.finrank ℝ K ≤ r →
        ∑ j : Fin n, ‖u j - P_r (u j)‖ ^ 2 ≤ ∑ j : Fin n, ‖u j - K.starProjection (u j)‖ ^ 2) ∧
      (∀ T : EuclideanSpace ℝ (Fin n) →L[ℝ] X, T.rank ≤ r →
        ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm ≤
          ((podOperator u) - T).hilbertSchmidtNorm) := by
  classical
  intro U_R s
  let m := min r s
  have hsn : s ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := U_R.toLinearMap.finrank_range_le
  have hmn : m ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := (min_le_right r s).trans hsn
  let idx (k : Fin m) : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨k.1, k.2.trans_le hmn⟩
  let Φ : Fin m → X := fun k ↦ (U_R.toLinearMap.leftSingularVector (idx k) : X)
  have hσ_ne (k : Fin m) : U_R.toLinearMap.singularValues (idx k).1 ≠ 0 :=
    (U_R.toLinearMap.singularValues_pos_iff_lt_finrank_range.mpr
      (k.2.trans_le (min_le_right r s))).ne'
  have hΦ : Orthonormal ℝ Φ := by
    rw [orthonormal_iff_ite]; intro a b
    have hin := U_R.toLinearMap.inner_leftSingularVector (idx a) (idx b)
    have hid : idx a = idx b ↔ a = b := ⟨Fin.ext ∘ congrArg Fin.val, congrArg idx⟩
    simpa [Φ, hσ_ne a, hid] using hin
  let X_r := Submodule.span ℝ (Set.range Φ)
  have _instFD : FiniteDimensional ℝ X_r := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
  let P_r := X_r.starProjection
  have hrank : Module.finrank ℝ X_r = m := by
    rw [finrank_span_eq_card hΦ.linearIndependent, Fintype.card_fin]
  have hP_proj : P_r.comp (podOperator u) = (podSpan u).subtypeL.comp (truncatedSVDCLM U_R r) := by
    ext x
    have hPR_x : P_r (podOperator u x) = ∑ k : Fin m, ⟪Φ k, podOperator u x⟫_ℝ • Φ k := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
        fun w hw ↦ ?_
      induction hw using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨k, rfl⟩
        simp only [inner_sub_left, sum_inner, inner_smul_left, orthonormal_iff_ite.mp hΦ,
          mul_ite, mul_one, mul_zero, conj_trivial, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
        change ⟪podOperator u x, Φ k⟫_ℝ - ⟪Φ k, podOperator u x⟫_ℝ = 0
        rw [real_inner_comm, sub_self]
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
      | smul _ _ _ hx => rw [inner_smul_right, hx, mul_zero]
    have hAx := U_R.toLinearMap.apply_eq_sum_singularValues_smul x
    have hUx : podOperator u x = ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        U_R.toLinearMap.singularValues i •
          ⟪U_R.toLinearMap.rightSingularBasis i, x⟫_ℝ •
            (U_R.toLinearMap.leftSingularVector i : X) := by
      change ((U_R.toLinearMap x : podSpan u) : X) = _
      rw [hAx, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    have hinner_psi (k : Fin m) : ⟪Φ k, podOperator u x⟫_ℝ =
        U_R.toLinearMap.singularValues (idx k) *
          ⟪U_R.toLinearMap.rightSingularBasis (idx k), x⟫_ℝ := by
      rw [hUx, inner_sum]
      have hterm (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
          ⟪Φ k, U_R.toLinearMap.singularValues i •
            ⟪U_R.toLinearMap.rightSingularBasis i, x⟫_ℝ •
              (U_R.toLinearMap.leftSingularVector i : X)⟫_ℝ =
            if i = idx k then U_R.toLinearMap.singularValues (idx k) *
              ⟪U_R.toLinearMap.rightSingularBasis (idx k), x⟫_ℝ else 0 := by
        simp only [inner_smul_right]
        change U_R.toLinearMap.singularValues i *
          (⟪U_R.toLinearMap.rightSingularBasis i, x⟫_ℝ *
            ⟪U_R.toLinearMap.leftSingularVector (idx k),
              U_R.toLinearMap.leftSingularVector i⟫_ℝ) = _
        rw [U_R.toLinearMap.inner_leftSingularVector (idx k) i]
        rcases eq_or_ne i (idx k) with rfl | hik
        · simp [hσ_ne k, mul_comm]
        · simp [hik.symm, hik]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, reduceIte]
    have hrhs_coe : ((podSpan u).subtypeL.comp (truncatedSVDCLM U_R r)) x =
        ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          if (i : ℕ) < r then U_R.toLinearMap.singularValues i •
            ⟪U_R.toLinearMap.rightSingularBasis i, x⟫_ℝ •
              (U_R.toLinearMap.leftSingularVector i : X) else 0 := by
      change ((truncatedSVDCLM U_R r x : podSpan u) : X) = _
      rw [truncatedSVDCLM_apply, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [ContinuousLinearMap.comp_apply, hPR_x, hrhs_coe]
    have hsplit : ∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        (if (i : ℕ) < r then U_R.toLinearMap.singularValues i •
          ⟪U_R.toLinearMap.rightSingularBasis i, x⟫_ℝ •
            (U_R.toLinearMap.leftSingularVector i : X) else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) ↦
            (i : ℕ) < m),
          U_R.toLinearMap.singularValues i •
            ⟪U_R.toLinearMap.rightSingularBasis i, x⟫_ℝ •
              (U_R.toLinearMap.leftSingularVector i : X) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hir : (i : ℕ) < r
      · by_cases him : (i : ℕ) < m
        · simp [hir, him]
        · have his : s ≤ (i : ℕ) := by dsimp [m] at him; omega
          have hσ0 : U_R.toLinearMap.singularValues i = 0 :=
            U_R.toLinearMap.singularValues_eq_zero_iff_le_finrank_range.mpr his
          simp [hir, him, hσ0]
      · have him : ¬ (i : ℕ) < m := fun h ↦ hir (h.trans_le (min_le_left r s))
        simp [hir, him]
    rw [hsplit]
    refine Finset.sum_bij (fun k _ ↦ idx k) (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        k.2⟩) (fun _ _ _ _ hab ↦ Fin.ext (by simpa [idx] using congrArg Fin.val hab))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      fun k _ ↦ ?_
    rw [hinner_psi k, smul_smul]
  have hhs_eq1 : ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm ^ 2 =
      ∑ j : Fin n, ‖u j - P_r (u j)‖ ^ 2 := sq_hilbertSchmidtNorm_sub_comp_podOperator u P_r
  have hhs_op_eq : ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm =
      (U_R - truncatedSVDCLM U_R r).hilbertSchmidtNorm := by
    rw [hP_proj, ← subtypeL_comp_podRangeOperator u, ← ContinuousLinearMap.comp_sub]
    exact hilbertSchmidtNorm_subtypeL_comp (podSpan u) (U_R - truncatedSVDCLM U_R r)
  have hhs_eq2 : ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm ^ 2 =
      (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
        if r ≤ i.1 then U_R.toLinearMap.singularValues i ^ 2 else 0) := by
    rw [hhs_op_eq, sq_hilbertSchmidtNorm_sub_truncatedSVDCLM]
  have hopt_op : ∀ T : EuclideanSpace ℝ (Fin n) →L[ℝ] X, T.rank ≤ r →
      ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm ≤
        ((podOperator u) - T).hilbertSchmidtNorm := by
    intro T hTrank
    let P_span := (podSpan u).starProjection
    let T_R := clmRangeCorestrict (podSpan u) P_span
      (fun y ↦ Submodule.starProjection_apply_mem (podSpan u) y) T
    have hT_R_rank : T_R.rank ≤ r := (clmRangeCorestrict_rank_le _ _ _ T).trans hTrank
    have hP_comp_U : P_span.comp (podOperator u) = podOperator u := by
      ext z; exact Submodule.starProjection_eq_self_iff.mpr (podOperator_mem_podSpan u z)
    have hdiff_R : (podSpan u).subtypeL.comp (U_R - T_R) = P_span.comp ((podOperator u) - T) := by
      rw [ContinuousLinearMap.comp_sub, subtypeL_comp_podRangeOperator,
        ContinuousLinearMap.comp_sub, hP_comp_U]; rfl
    calc ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm
        = (U_R - truncatedSVDCLM U_R r).hilbertSchmidtNorm := hhs_op_eq
      _ ≤ (U_R - T_R).hilbertSchmidtNorm :=
          hilbertSchmidtNorm_sub_truncatedSVDCLM_le U_R T_R hT_R_rank
      _ = (P_span.comp ((podOperator u) - T)).hilbertSchmidtNorm := by
          rw [← hdiff_R, hilbertSchmidtNorm_subtypeL_comp]
      _ ≤ ((podOperator u) - T).hilbertSchmidtNorm :=
          hilbertSchmidtNorm_comp_le_of_norm_le P_span
            (fun y ↦ Submodule.norm_starProjection_apply_le _ y) ((podOperator u) - T)
  have hopt_sub : ∀ (K : Submodule ℝ X) [FiniteDimensional ℝ K],
      Module.finrank ℝ K ≤ r →
      ∑ j : Fin n, ‖u j - P_r (u j)‖ ^ 2 ≤ ∑ j : Fin n, ‖u j - K.starProjection (u j)‖ ^ 2 := by
    intro K _ hKr
    let T := K.starProjection.comp (podOperator u)
    have hT_range : LinearMap.range T.toLinearMap ≤ K := by
      rintro _ ⟨z, rfl⟩; exact Submodule.starProjection_apply_mem K (podOperator u z)
    have hT_rank : T.rank ≤ r := by
      change Module.rank ℝ (LinearMap.range T.toLinearMap) ≤ (r : Cardinal)
      exact (Submodule.rank_mono hT_range).trans
        (by rw [← Module.finrank_eq_rank]; exact_mod_cast hKr)
    rw [← hhs_eq1, ← sq_hilbertSchmidtNorm_sub_comp_podOperator u K.starProjection]
    exact pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (hopt_op T hT_rank) 2
  exact ⟨Φ, hΦ, hrank, hP_proj, hhs_eq1, hhs_eq2, hopt_sub, hopt_op⟩

/-- **Exact `r`-mode POD optimality theorem** when `r ≤ rank(podOperator u)`:
yields `r` orthonormal modes `Φ : Fin r → X` spanning an `r`-dimensional optimal POD subspace. -/
theorem exists_pod_optimal_modes (u : Fin n → X) {r : ℕ}
    (hr : r ≤ Module.finrank ℝ (LinearMap.range (podRangeOperator u).toLinearMap)) :
    ∃ (Φ : Fin r → X),
      Orthonormal ℝ Φ ∧
      let X_r := Submodule.span ℝ (Set.range Φ)
      let _ : FiniteDimensional ℝ X_r := FiniteDimensional.span_of_finite ℝ (Set.finite_range Φ)
      let P_r := X_r.starProjection
      Module.finrank ℝ X_r = r ∧
      ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm ^ 2 =
        ∑ j : Fin n, ‖u j - P_r (u j)‖ ^ 2 ∧
      ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm ^ 2 =
        (∑ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
          if r ≤ i.1 then (podRangeOperator u).toLinearMap.singularValues i ^ 2 else 0) ∧
      (∀ (K : Submodule ℝ X) [FiniteDimensional ℝ K],
        Module.finrank ℝ K ≤ r →
        ∑ j : Fin n, ‖u j - P_r (u j)‖ ^ 2 ≤ ∑ j : Fin n, ‖u j - K.starProjection (u j)‖ ^ 2) ∧
      (∀ T : EuclideanSpace ℝ (Fin n) →L[ℝ] X, T.rank ≤ r →
        ((podOperator u) - P_r.comp (podOperator u)).hilbertSchmidtNorm ≤
          ((podOperator u) - T).hilbertSchmidtNorm) := by
  obtain ⟨Φ₀, hΦ₀, hrank₀, _, hhs1, hhs2, hoptK, hoptT⟩ := exists_pod_optimal_subspace u r
  have hm : min r (Module.finrank ℝ (LinearMap.range (podRangeOperator u).toLinearMap)) = r :=
    min_eq_left hr
  let Φ : Fin r → X := fun k ↦ Φ₀ (Fin.cast hm.symm k)
  have hΦ : Orthonormal ℝ Φ := by
    rw [orthonormal_iff_ite]; intro i j
    have hij : Fin.cast hm.symm i = Fin.cast hm.symm j ↔ i = j :=
      ⟨fun h ↦ by simpa [Fin.ext_iff] using h, fun h ↦ by subst h; rfl⟩
    simpa [Φ, hij] using (orthonormal_iff_ite.mp hΦ₀) (Fin.cast hm.symm i) (Fin.cast hm.symm j)
  have hspan : Submodule.span ℝ (Set.range Φ) = Submodule.span ℝ (Set.range Φ₀) := by
    congr 1; ext x; constructor
    · rintro ⟨k, rfl⟩; exact ⟨Fin.cast hm.symm k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨Fin.cast hm k, by simp [Φ]⟩
  have hrank : Module.finrank ℝ (Submodule.span ℝ (Set.range Φ)) = r :=
    (congrArg (fun S : Submodule ℝ X ↦ Module.finrank ℝ S) hspan).trans (hrank₀.trans hm)
  refine ⟨Φ, hΦ, ?_⟩
  simpa only [hspan] using
    And.intro hrank (And.intro hhs1 (And.intro hhs2 (And.intro hoptK hoptT)))

end ArbitraryHilbertPODOptimality
end POD
end Papers.arxiv_2404_09323
