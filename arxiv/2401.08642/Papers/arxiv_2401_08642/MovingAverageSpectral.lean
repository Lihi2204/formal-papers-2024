module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Luz, Mikhail Moklyachuk, "Prediction
   problem for continuous time stochastic processes with periodically correlated increments
   observed with noise", arXiv:2401.08642v1, https://arxiv.org/abs/2401.08642. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2401_08642.WoldDecomposition

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Operator Spectral Factorizations, Moving Average Witnesses, and Wold Counterexamples

Operator-valued spectral factorizations (Eqs. (6)–(8), `main.tex` L470–493), concrete stationary
witnesses (`maWitness`, `constWitness`, `mixedWitness`), and genuine-carrier counterexamples for
Wold uniqueness without subordination (`cex_wold_nonunique_without_subordination`) and infinite
innovation multiplicity (`cex_regular_traceClass_infinite_innovation_rank`) for Section 2 of
`arXiv:2401.08642v1`.

## Main declarations

- **Operator spectral factorizations (Eqs. (6)–(8))**: `spectralTransfer`,
  `continuous_spectralTransfer`, `isPositive_spectralTransfer_comp_adjoint`,
  `spectralFactorization`, `incrementSpectralFactorization`, `finTransferOp`,
  `spectralFactorization_fin`.
- **Concrete witnesses**: `maWitness`, `constWitness`, `mixedWitness`, `wold_mixedWitness`.
- **Errata counterexamples**: `cex_wold_nonunique_without_subordination`,
  `cex_regular_traceClass_infinite_innovation_rank`.
-/

public section
noncomputable section
namespace Papers.arxiv_2401_08642

open Complex Filter InnerProductSpace MeasureTheory Submodule
open scoped ComplexConjugate Topology InnerProductSpace ENNReal

universe u

section MovingAverageAndSpectral
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma fullSubspace_le_of_isClosed {X : ℕ → ℤ → H} {K : Submodule ℂ H}
    (hK : IsClosed (K : Set H)) (h : ∀ k j, X k j ∈ K) : fullSubspace X ≤ K := by
  rw [fullSubspace_def]
  exact Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr fun _ ⟨k, j, e⟩ ↦ e ▸ h k j) hK

private lemma pastSubspace_le_of_isClosed {X : ℕ → ℤ → H} {q : ℤ} {K : Submodule ℂ H}
    (hK : IsClosed (K : Set H)) (h : ∀ k (j : ℤ), j ≤ q → X k j ∈ K) : pastSubspace X q ≤ K := by
  rw [pastSubspace_def]
  exact Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr fun _ ⟨k, j, hj, e⟩ ↦ e ▸ h k j hj) hK

private lemma mem_orthogonal_closure_span_of_forall {s : Set H} {v : H}
    (h : ∀ x ∈ s, inner ℂ x v = 0) : v ∈ (Submodule.span ℂ s).topologicalClosureᗮ := by
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]; intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp [inner_add_left, h₁, h₂]
  | smul _ _ _ h₁ => simp [inner_smul_left, h₁]

/-- Analytic operator-valued spectral transfer function
`Φ(e^{-iλ}) = ∑' l : ℕ, exp (-i λ l) • Φ l` mapping `HVec ι` to `HVec ℕ`. -/
def spectralTransfer {ι : Type*} (Φ : ℕ → (HVec ι →L[ℂ] HVec ℕ)) (lam : ℝ) :
    HVec ι →L[ℂ] HVec ℕ := ∑' l : ℕ, cexp (-I * lam * l) • Φ l

theorem spectralTransfer_def {ι : Type*} (Φ : ℕ → (HVec ι →L[ℂ] HVec ℕ)) (lam : ℝ) :
    spectralTransfer Φ lam = ∑' l : ℕ, cexp (-I * lam * l) • Φ l := by rfl

private lemma norm_cexp_I_mul_real (a b : ℝ) : ‖cexp (I * a * b)‖ = 1 := by
  rw [show I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_I_mul_nat (lam : ℝ) (l : ℕ) : ‖cexp (-I * lam * l)‖ = 1 := by
  rw [show -I * (lam : ℂ) * (l : ℂ) = I * ((-lam : ℝ) : ℂ) * ((l : ℝ) : ℂ) by push_cast; ring]
  exact norm_cexp_I_mul_real (-lam) l

/-- Continuity of `lam ↦ spectralTransfer Φ lam` under `∑ ‖Φ l‖ < ∞`. -/
theorem continuous_spectralTransfer {ι : Type*} {Φ : ℕ → (HVec ι →L[ℂ] HVec ℕ)}
    (hΦ : Summable fun l : ℕ ↦ ‖Φ l‖) : Continuous (spectralTransfer Φ) :=
  continuous_tsum (fun l ↦ by fun_prop) hΦ fun _ _ ↦ by
    rw [norm_smul, norm_cexp_neg_I_mul_nat, one_mul]

/-- Positivity of `spectralTransfer Φ lam ∘L (spectralTransfer Φ lam).adjoint : HOp ℕ`. -/
theorem isPositive_spectralTransfer_comp_adjoint {ι : Type*} (Φ : ℕ → (HVec ι →L[ℂ] HVec ℕ))
    (lam : ℝ) :
    ((spectralTransfer Φ lam ∘L (spectralTransfer Φ lam).adjoint : HOp ℕ)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]; intro x
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
  exact ⟨by rw [RCLike.re_to_complex, ofReal_re], sq_nonneg _⟩

private lemma intervalIntegral_cexp_int_mul (n : ℤ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi, cexp (I * n * lam) =
      if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, ↓reduceIte]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [show (Real.pi + Real.pi : ℝ) = 2 * Real.pi by ring, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_one, inv_mul_cancel₀ hpi]
  · simp only [hn, ↓reduceIte]
    have h_ne : I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    let F : ℝ → ℂ := fun lam ↦ cexp (I * n * lam) / (I * n)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun lam _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ I * n * (t : ℂ)) (I * n) lam := by
          simpa using ((hasDerivAt_id lam).ofReal_comp).const_mul (I * n)
        simpa [F, mul_div_cancel_right₀ _ h_ne] using
          ((Complex.hasDerivAt_exp _).comp lam h1).div_const (I * n))
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hexp : cexp (I * n * Real.pi) = cexp (I * n * (-Real.pi : ℝ)) := by
      rw [show I * n * Real.pi =
          I * n * (-Real.pi : ℝ) + n * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hexp]

private lemma opEntry_spectralTransfer_comp_adjoint {ι : Type*} {Φ : ℕ → (HVec ι →L[ℂ] HVec ℕ)}
    (hΦ : Summable fun l : ℕ ↦ ‖Φ l‖) (k n : ℕ) (lam : ℝ) :
    opEntry (spectralTransfer Φ lam ∘L (spectralTransfer Φ lam).adjoint) k n =
      ∑' p : ℕ × ℕ,
        inner ℂ ((Φ p.1).adjoint (stdBasis k)) ((Φ p.2).adjoint (stdBasis n)) *
          cexp (I * (-(p.1 : ℤ) + p.2) * lam) := by
  let u : ℕ → HVec ι := fun l ↦ (Φ l).adjoint (stdBasis k)
  let v : ℕ → HVec ι := fun r ↦ (Φ r).adjoint (stdBasis n)
  have hsum_op : Summable fun l : ℕ ↦ cexp (-I * lam * l) • Φ l :=
    .of_norm_bounded hΦ fun l ↦ by rw [norm_smul, norm_cexp_neg_I_mul_nat, one_mul]
  have hadj_sum : ∀ i : ℕ,
      HasSum (fun l : ℕ ↦ cexp (I * lam * l) • ((Φ l).adjoint (stdBasis i)))
        ((spectralTransfer Φ lam).adjoint (stdBasis i)) := fun i ↦ by
    let ev : (HVec ℕ →L[ℂ] HVec ι) →L[ℂ] HVec ι := ContinuousLinearMap.apply ℂ (HVec ι) (stdBasis i)
    have h1 := ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
      hsum_op.hasSum
    refine (ev.hasSum h1).congr_fun fun l ↦ ?_
    have hsc : (starRingEnd ℂ) (cexp (-(I * lam * l))) = cexp (I * lam * l) := by
      rw [← Complex.exp_conj]; congr 1; simp
    simp [ev, map_smulₛₗ, neg_mul, hsc]
  have hu_norm : Summable fun l : ℕ ↦ ‖cexp (I * lam * l) • u l‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ by
      rw [norm_smul, show (l : ℂ) = ((l : ℝ) : ℂ) by norm_cast, norm_cexp_I_mul_real, one_mul]
      simpa [u, norm_stdBasis] using (Φ l).adjoint.le_opNorm (stdBasis k)) hΦ
  have hv_norm : Summable fun r : ℕ ↦ ‖cexp (I * lam * r) • v r‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ by
      rw [norm_smul, show (r : ℂ) = ((r : ℝ) : ℂ) by norm_cast, norm_cexp_I_mul_real, one_mul]
      simpa [v, norm_stdBasis] using (Φ r).adjoint.le_opNorm (stdBasis n)) hΦ
  have hinner_r : ∀ z : HVec ι,
      inner ℂ z (∑' r : ℕ, cexp (I * lam * r) • v r) =
        ∑' r : ℕ, inner ℂ z (cexp (I * lam * r) • v r) := fun z ↦
    (innerSL ℂ z).map_tsum hv_norm.of_norm
  have hinner_l : ∀ w : HVec ι,
      inner ℂ (∑' l : ℕ, cexp (I * lam * l) • u l) w =
        ∑' l : ℕ, inner ℂ (cexp (I * lam * l) • u l) w := fun w ↦ by
    rw [← inner_conj_symm _ w]
    change (starRingEnd ℂ) ((innerSL ℂ w) (∑' l : ℕ, cexp (I * lam * l) • u l)) = _
    rw [(innerSL ℂ w).map_tsum hu_norm.of_norm, Complex.conj_tsum]
    exact tsum_congr fun l ↦ by rw [innerSL_apply_apply, inner_conj_symm]
  rw [opEntry_def, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ← (hadj_sum k).tsum_eq, ← (hadj_sum n).tsum_eq, hinner_l,
    tsum_congr fun l ↦ hinner_r _]
  have hprod_sum : Summable fun p : ℕ × ℕ ↦
      inner ℂ (u p.1) (v p.2) * cexp (I * (-(p.1 : ℤ) + p.2) * lam) :=
    .of_norm_bounded (hΦ.mul_of_nonneg hΦ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      fun ⟨l, r⟩ ↦ by
        dsimp only
        rw [norm_mul,
          show (-((l : ℤ) : ℂ) + (r : ℂ)) = (((-(l : ℤ) + r : ℤ) : ℝ) : ℂ) by push_cast; ring,
          norm_cexp_I_mul_real, mul_one]
        exact (norm_inner_le_norm _ _).trans <| mul_le_mul
          (by simpa [u, norm_stdBasis] using (Φ l).adjoint.le_opNorm (stdBasis k))
          (by simpa [v, norm_stdBasis] using (Φ r).adjoint.le_opNorm (stdBasis n))
          (norm_nonneg _) (norm_nonneg _)
  rw [hprod_sum.tsum_prod]; refine tsum_congr fun l ↦ tsum_congr fun r ↦ ?_
  rw [inner_smul_left, inner_smul_right, ← Complex.exp_conj]
  simp only [map_mul, conj_I, conj_ofReal, map_natCast, neg_mul]
  rw [show (-(I * lam * l)).exp * ((I * lam * r).exp * inner ℂ (u l) (v r)) =
      inner ℂ (u l) (v r) * (cexp (-I * lam * l) * cexp (I * lam * r)) by
        simp only [neg_mul]; ring, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Operator spectral factorization (`\label{SpectrRozclad_f_cont}`, `main.tex` L476–484): for a
causal moving average sequence with operator lag coefficients `Φ : ℕ → (HVec ι →L[ℂ] HVec ℕ)`
satisfying `∑ ‖Φ l‖ < ∞`, the correlation entries admit the spectral representation with operator
spectral density `lam ↦ spectralTransfer Φ lam ∘L (spectralTransfer Φ lam).adjoint : HOp ℕ`,
matching `HasOpSpectralDensity` (`opEntry (g lam) k n` against `inner ℂ (X n 0) (X k j)`). -/
theorem spectralFactorization {ι : Type*} {X : ℕ → ℤ → H} {ε : ι → ℤ → H}
    {Φ : ℕ → (HVec ι →L[ℂ] HVec ℕ)}
    (hε_orth : ∀ (m j : ι) (u v : ℤ),
      inner ℂ (ε j v) (ε m u) = @ite ℂ (m = j ∧ u = v) (Classical.propDecidable _) 1 0)
    (hΦ : Summable fun l : ℕ ↦ ‖Φ l‖)
    (hX_rep : ∀ k j, HasSum
      (fun p : ℕ × ι ↦ inner ℂ (stdBasis k) (Φ p.1 (stdBasis p.2)) • ε p.2 (j - p.1)) (X k j))
    (n k : ℕ) (j : ℤ) :
    inner ℂ (X n 0) (X k j) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        cexp (I * j * lam) *
          opEntry (spectralTransfer Φ lam ∘L (spectralTransfer Φ lam).adjoint) k n := by
  classical
  let φ : ℕ → ℕ → ι → ℂ := fun i l m ↦ inner ℂ (stdBasis i) (Φ l (stdBasis m))
  let u : ℕ → HVec ι := fun l ↦ (Φ l).adjoint (stdBasis k)
  let v : ℕ → HVec ι := fun r ↦ (Φ r).adjoint (stdBasis n)
  have hu_coord : ∀ l m, u l m = star (φ k l m) := fun l m ↦ by
    rw [← inner_stdBasis_left m (u l), ContinuousLinearMap.adjoint_inner_right,
      star_def, inner_conj_symm]
  have hv_coord : ∀ r m, v r m = star (φ n r m) := fun r m ↦ by
    rw [← inner_stdBasis_left m (v r), ContinuousLinearMap.adjoint_inner_right,
      star_def, inner_conj_symm]
  have huv_inner : ∀ l r, inner ℂ (u l) (v r) = ∑' m : ι, φ k l m * star (φ n r m) := fun l r ↦ by
    rw [lp.inner_eq_tsum]; refine tsum_congr fun m ↦ ?_
    rw [RCLike.inner_apply, hu_coord, hv_coord, ← star_def, star_star, mul_comm]
  have h_lhs_m : ∀ (m' : ι) (l : ℕ), inner ℂ (X n 0) (ε m' (j - l)) =
      if j ≤ (l : ℤ) then star (φ n (Int.toNat ((l : ℤ) - j)) m') else 0 := fun m' l ↦ by
    have h_star := Complex.conjCLE.toContinuousLinearMap.hasSum
      (show HasSum (fun q : ℕ × ι ↦ φ n q.1 q.2 * inner ℂ (ε m' (j - l)) (ε q.2 (0 - q.1)))
        (inner ℂ (ε m' (j - l)) (X n 0)) by
        simpa only [innerSL_apply_apply, inner_smul_right, φ] using
          (innerSL ℂ (ε m' (j - l))).hasSum (hX_rep n 0))
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at h_star
    have h_val : ∀ q : ℕ × ι,
        (starRingEnd ℂ) (φ n q.1 q.2 * inner ℂ (ε m' (j - l)) (ε q.2 (0 - q.1))) =
          if q.2 = m' ∧ j - (l : ℤ) + q.1 = 0 then star (φ n q.1 m') else 0 := fun ⟨r, m⟩ ↦ by
      rw [map_mul, ← inner_conj_symm, hε_orth m' m (j - l) (0 - r)]
      split_ifs with h1 h2 h3
      · simp [h1.1, RCLike.star_def]
      · exact absurd ⟨h1.1.symm, by omega⟩ h2
      · exact absurd ⟨h3.1.symm, by omega⟩ h1
      · simp
    rw [← inner_conj_symm (X n 0), ← h_star.tsum_eq]; simp_rw [h_val]
    by_cases hjl : j ≤ (l : ℤ)
    · let r0 : ℕ := Int.toNat ((l : ℤ) - j)
      have hr0 : j - (l : ℤ) + r0 = 0 := by omega
      simp only [hjl, ↓reduceIte]
      rw [tsum_eq_single (r0, m') fun ⟨r, m⟩ hne ↦ by
        simp [show ¬ (m = m' ∧ j - (l : ℤ) + r = 0) from fun ⟨hm, hr⟩ ↦
          hne (Prod.ext (by omega) hm)]]
      simp only [hr0, and_true, ↓reduceIte]; rfl
    · simp only [hjl, ↓reduceIte, show ∀ r : ℕ, ¬ (j - (l : ℤ) + r = 0) from fun _ h ↦ by omega,
        and_false, tsum_zero]
  have h_outer : HasSum (fun p : ℕ × ι ↦ φ k p.1 p.2 * inner ℂ (X n 0) (ε p.2 (j - p.1)))
      (inner ℂ (X n 0) (X k j)) := by
    simpa only [innerSL_apply_apply, inner_smul_right, φ] using
      (innerSL ℂ (X n 0)).hasSum (hX_rep k j)
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖inner ℂ (u p.1) (v p.2)‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ⟨l, r⟩ ↦
      (norm_inner_le_norm _ _).trans <| mul_le_mul
        (by simpa [u, norm_stdBasis] using (Φ l).adjoint.le_opNorm (stdBasis k))
        (by simpa [v, norm_stdBasis] using (Φ r).adjoint.le_opNorm (stdBasis n))
        (norm_nonneg _) (norm_nonneg _))
      (hΦ.mul_of_nonneg hΦ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
  have hprod_if : Summable fun p : ℕ × ℕ ↦
      if (j : ℤ) - p.1 + p.2 = 0 then inner ℂ (u p.1) (v p.2) else 0 :=
    .of_norm_bounded hprod_norm fun _ ↦ by split_ifs <;> simp
  have hlhs_eq : inner ℂ (X n 0) (X k j) =
      ∑' p : ℕ × ℕ, if (j : ℤ) - p.1 + p.2 = 0 then inner ℂ (u p.1) (v p.2) else 0 := by
    rw [← h_outer.tsum_eq, h_outer.summable.tsum_prod, hprod_if.tsum_prod]
    refine tsum_congr fun l ↦ ?_
    simp_rw [h_lhs_m _ l]
    by_cases hjl : j ≤ (l : ℤ)
    · let r0 : ℕ := Int.toNat ((l : ℤ) - j)
      have hr0 : (j : ℤ) - l + r0 = 0 := by omega
      simp only [hjl, ↓reduceIte]
      rw [tsum_eq_single r0 fun r hne ↦ by
        simp [show ¬ ((j : ℤ) - l + r = 0) from fun hr ↦ hne (by omega)]]
      simp only [hr0, ↓reduceIte, huv_inner]; rfl
    · simp [hjl, show ∀ r : ℕ, ¬ ((j : ℤ) - l + r = 0) from fun _ hr ↦ hjl (by omega)]
  rw [hlhs_eq]
  have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hint_eq : ∀ lam : ℝ,
      cexp (I * j * lam) *
          opEntry (spectralTransfer Φ lam ∘L (spectralTransfer Φ lam).adjoint) k n =
        ∑' p : ℕ × ℕ, inner ℂ (u p.1) (v p.2) * cexp (I * (j - p.1 + p.2 : ℤ) * lam) :=
    fun lam ↦ by
      rw [opEntry_spectralTransfer_comp_adjoint hΦ k n lam, ← tsum_mul_left]
      refine tsum_congr fun ⟨l, r⟩ ↦ ?_
      rw [show cexp (I * (j - l + r : ℤ) * lam) =
          cexp (I * j * lam) * cexp (I * (-(l : ℤ) + r) * lam) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  simp_rw [hint_eq, intervalIntegral.integral_of_le hle_pi]
  have h_norm_sum : Summable (fun p : ℕ × ℕ ↦ ∫ lam in Set.Ioc (-Real.pi) Real.pi,
      ‖inner ℂ (u p.1) (v p.2) * cexp (I * (j - p.1 + p.2 : ℤ) * lam)‖) := by
    simp_rw [show ∀ (p : ℕ × ℕ) (lam : ℝ),
        ‖inner ℂ (u p.1) (v p.2) * cexp (I * (j - p.1 + p.2 : ℤ) * lam)‖ =
          ‖inner ℂ (u p.1) (v p.2)‖ from fun p lam ↦ by
      rw [norm_mul,
        show ((j - p.1 + p.2 : ℤ) : ℂ) = (((j - p.1 + p.2 : ℤ) : ℝ) : ℂ) by norm_cast,
        norm_cexp_I_mul_real, mul_one],
      setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle_pi,
      show Real.pi - -Real.pi = 2 * Real.pi by ring]
    exact hprod_norm.mul_left _
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun _ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hle_pi).mp
        (Continuous.intervalIntegrable (by fun_prop) _ _)) h_norm_sum, ← tsum_mul_left]
  refine tsum_congr fun ⟨l, r⟩ ↦ ?_
  rw [← intervalIntegral.integral_of_le hle_pi, intervalIntegral.integral_const_mul,
    mul_left_comm (2 * Real.pi : ℂ)⁻¹, intervalIntegral_cexp_int_mul]
  split_ifs <;> simp

/-- Increment spectral density factorization (`\label{dd_cont}`, `main.tex` L489–492). -/
theorem incrementSpectralFactorization {ι : Type*} (d τ : ℕ) {X : ℕ → ℤ → H} {ε : ι → ℤ → H}
    {f : ℝ → HOp ℕ} {Φ_τ : ℕ → (HVec ι →L[ℂ] HVec ℕ)}
    (hf_repr : ∀ (n k : ℕ) (j : ℤ), inner ℂ (X n 0) (X k j) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        cexp (I * j * lam) * (incWeight d τ lam : ℂ) * opEntry (f lam) k n)
    (hε_orth : ∀ (m j : ι) (u v : ℤ),
      inner ℂ (ε j v) (ε m u) = @ite ℂ (m = j ∧ u = v) (Classical.propDecidable _) 1 0)
    (hΦ : Summable fun l : ℕ ↦ ‖Φ_τ l‖)
    (hX_rep : ∀ k j, HasSum
      (fun p : ℕ × ι ↦ inner ℂ (stdBasis k) (Φ_τ p.1 (stdBasis p.2)) • ε p.2 (j - p.1)) (X k j))
    (n k : ℕ) (j : ℤ) :
    ∫ lam in (-Real.pi)..Real.pi,
        cexp (I * j * lam) * ((incWeight d τ lam : ℂ) * opEntry (f lam) k n) =
      ∫ lam in (-Real.pi)..Real.pi,
        cexp (I * j * lam) *
          opEntry (spectralTransfer Φ_τ lam ∘L (spectralTransfer Φ_τ lam).adjoint) k n := by
  apply mul_left_cancel₀
    (inv_ne_zero (by
      exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero : (2 * Real.pi : ℂ) ≠ 0))
  have h1 := hf_repr n k j
  rw [intervalIntegral.integral_congr fun _ _ ↦ mul_assoc _ _ _] at h1
  exact h1.symm.trans (spectralFactorization hε_orth hΦ hX_rep n k j)

/-- Bounded operator `HVec (Fin M) →L[ℂ] HVec ℕ` built from finite-rank moving average scalar
coefficients `φ : ℕ → ℕ → Fin M → ℂ` at lag `l : ℕ` (`0` when a column is not in `ℓ²(ℕ)`). -/
def finTransferOp {M : ℕ} (φ : ℕ → ℕ → Fin M → ℂ) (l : ℕ) : HVec (Fin M) →L[ℂ] HVec ℕ := by
  classical
  exact if h : ∀ m : Fin M, Memℓp (fun k : ℕ ↦ φ k l m) 2 then
    ∑ m : Fin M, (innerSL ℂ (stdBasis m)).smulRight ⟨fun k ↦ φ k l m, h m⟩
  else 0

theorem finTransferOp_entry {M : ℕ} {φ : ℕ → ℕ → Fin M → ℂ} {l : ℕ}
    (h : ∀ m : Fin M, Summable fun k : ℕ ↦ ‖φ k l m‖ ^ 2) (k : ℕ) (m : Fin M) :
    inner ℂ (stdBasis k) (finTransferOp φ l (stdBasis m)) = φ k l m := by
  have hmem : ∀ m' : Fin M, Memℓp (fun k' : ℕ ↦ φ k' l m') 2 := fun m' ↦
    memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using h m')
  have hdite : finTransferOp φ l =
      ∑ m' : Fin M, (innerSL ℂ (stdBasis m')).smulRight ⟨fun k' ↦ φ k' l m', hmem m'⟩ := by
    unfold finTransferOp; exact dite_eq_left hmem
  rw [hdite, FunLike.coe_sum, Finset.sum_apply, inner_sum,
    Finset.sum_eq_single m (fun m' _ hne ↦ by
      rw [ContinuousLinearMap.smulRight_apply, inner_smul_right, innerSL_apply_apply,
        inner_stdBasis_stdBasis]
      simp [hne])
    (fun hm ↦ absurd (Finset.mem_univ m) hm)]
  simp [ContinuousLinearMap.smulRight_apply]

/-- Finite-multiplicity specialization of `spectralFactorization` for `φ : ℕ → ℕ → Fin M → ℂ`. -/
theorem spectralFactorization_fin {M : ℕ} {X : ℕ → ℤ → H} {ε : Fin M → ℤ → H}
    {φ : ℕ → ℕ → Fin M → ℂ}
    (hε_orth : ∀ (m j : Fin M) (u v : ℤ),
      inner ℂ (ε j v) (ε m u) = if m = j ∧ u = v then 1 else 0)
    (hφ_col : ∀ l (m : Fin M), Summable fun k : ℕ ↦ ‖φ k l m‖ ^ 2)
    (hΦ_sum : Summable fun l : ℕ ↦ ‖finTransferOp φ l‖)
    (hX_rep : ∀ k j, HasSum (fun p : ℕ × Fin M ↦ φ k p.1 p.2 • ε p.2 (j - p.1)) (X k j))
    (n k : ℕ) (j : ℤ) :
    inner ℂ (X n 0) (X k j) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ lam in (-Real.pi)..Real.pi,
        cexp (I * j * lam) *
          opEntry (spectralTransfer (finTransferOp φ) lam ∘L
            (spectralTransfer (finTransferOp φ) lam).adjoint) k n := by
  refine spectralFactorization (ε := ε) (fun m j' u v ↦ ?_) hΦ_sum (fun k' j' ↦ ?_) n k j
  · rw [hε_orth m j' u v]; congr 1
  · exact (hX_rep k' j').congr_fun fun ⟨l, m⟩ ↦ by rw [finTransferOp_entry (hφ_col l) k' m]
end MovingAverageAndSpectral

section ConcreteWitnesses

private lemma stdBasis_apply_ite {ι : Type*} [DecidableEq ι] (i j : ι) :
    (stdBasis i : HVec ι) j = if j = i then 1 else 0 := by
  by_cases h : j = i
  · subst h; simp [stdBasis_self]
  · simp [h, stdBasis_ne h]

private lemma stdBasis_ne_zero {ι : Type*} (j : ι) : (stdBasis j : HVec ι) ≠ 0 := fun h ↦ by
  have h1 : ‖(stdBasis j : HVec ι)‖ = 1 := norm_stdBasis j
  rw [h, norm_zero] at h1; exact zero_ne_one h1

private lemma inner_stdBasis_add (a b d : ℤ) :
    inner ℂ (stdBasis (a + d) : HVec ℤ) (stdBasis (b + d)) =
      inner ℂ (stdBasis a : HVec ℤ) (stdBasis b) := by
  rw [inner_stdBasis_stdBasis, inner_stdBasis_stdBasis]; simp

private lemma isSingularSeq_of_const_time {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X : ℕ → ℤ → E} (h : ∀ k j, X k j = X k 0) : IsSingularSeq X :=
  (isSingularSeq_iff_forall_pastSubspace_eq X).mpr fun q ↦
    le_antisymm (pastSubspace_le_fullSubspace X q) (fullSubspace_le_of_isClosed
      (isClosed_pastSubspace X q) fun k j ↦ by
        rw [h k j, ← h k q]; exact mem_pastSubspace_of_le X k le_rfl)

private lemma isRegularSeq_of_past_orth {ι : Type*} {X : ℕ → ℤ → HVec ι} (q : ι → ℤ)
    (h : ∀ i k (j : ℤ), j ≤ q i → inner ℂ (X k j) (stdBasis i) = 0) : IsRegularSeq X :=
  (isRegularSeq_iff_remotePastSubspace_eq_bot X).mpr <| eq_bot_iff.mpr fun v hv ↦ by
    ext i
    have h_orth : (stdBasis i : HVec ι) ∈ (pastSubspace X (q i))ᗮ := by
      rw [pastSubspace_def]
      exact mem_orthogonal_closure_span_of_forall fun _ ⟨k, j, hj, e⟩ ↦ e ▸ h i k j hj
    have hin := (Submodule.mem_orthogonal' _ _).mp h_orth v
      (remotePastSubspace_le_pastSubspace X (q i) hv)
    rwa [inner_stdBasis_left] at hin

/-- Regular MA(1) witness on `HVec ℤ`: `X 0 j = e_j + (1/2) e_{j-1}` and `X (k + 1) j = 0`. -/
def maWitness (k : ℕ) (j : ℤ) : HVec ℤ :=
  match k with | 0 => stdBasis j + ((1 / 2 : ℂ) • stdBasis (j - 1)) | _ + 1 => 0

theorem maWitness_def (k : ℕ) (j : ℤ) :
    maWitness k j =
      match k with | 0 => stdBasis j + ((1 / 2 : ℂ) • stdBasis (j - 1)) | _ + 1 => 0 := by rfl

/-- `maWitness` is wide-sense stationary. -/
theorem isHilbertStationary_maWitness : IsHilbertStationary maWitness :=
  (isHilbertStationary_iff _).mpr fun k n l j m ↦ by
  cases n <;> cases k <;> simp only [maWitness, inner_zero_left, inner_zero_right, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, show j + m - 1 = (j - 1) + m by omega,
    show l + m - 1 = (l - 1) + m by omega, inner_stdBasis_add]

/-- `maWitness` is a regular stationary sequence. -/
theorem isRegularSeq_maWitness : IsRegularSeq maWitness :=
  isRegularSeq_of_past_orth (fun i ↦ i - 1) fun i k j hj ↦ by
    cases k with
    | zero =>
      have ⟨h1, h2⟩ : i ≠ j ∧ i ≠ j - 1 := by omega
      simp [maWitness, inner_add_left, inner_smul_left, stdBasis_apply_ite, h1, h2]
    | succ _ => simp [maWitness]

/-- Singular and regular Wold parts of `maWitness`. -/
theorem wold_maWitness (k : ℕ) (j : ℤ) :
    singularPart maWitness k j = 0 ∧ regularPart maWitness k j = maWitness k j := by
  have hs : singularPart maWitness k j = 0 := by
    rw [singularPart_def, Submodule.starProjection_apply_eq_zero_iff,
      (isRegularSeq_iff_remotePastSubspace_eq_bot _).mp isRegularSeq_maWitness,
      Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top
  exact ⟨hs, by simp [regularPart_def, hs]⟩

/-- Constant singular witness on `HVec ℤ`: `C 0 j = e_0` and `C (k + 1) j = 0`. -/
def constWitness (k : ℕ) (_j : ℤ) : HVec ℤ := if k = 0 then stdBasis 0 else 0

theorem constWitness_def (k : ℕ) (j : ℤ) :
    constWitness k j = if k = 0 then stdBasis 0 else 0 := by rfl

/-- `constWitness` is wide-sense stationary. -/
theorem isHilbertStationary_constWitness : IsHilbertStationary constWitness :=
  (isHilbertStationary_iff _).mpr fun k n l j m ↦ by simp [constWitness]

/-- `constWitness` is a singular stationary sequence and not regular. -/
theorem isSingularSeq_constWitness :
    IsSingularSeq constWitness ∧ ¬ IsRegularSeq constWitness := by
  have hsing : IsSingularSeq constWitness := isSingularSeq_of_const_time fun _ _ ↦ rfl
  refine ⟨hsing, fun hreg ↦ stdBasis_ne_zero (0 : ℤ) ?_⟩
  have h0 : constWitness 0 0 ∈ remotePastSubspace constWitness :=
    (isSingularSeq_iff _).mp hsing ▸ mem_fullSubspace_self constWitness 0 0
  rw [(isRegularSeq_iff_remotePastSubspace_eq_bot _).mp hreg, Submodule.mem_bot] at h0
  simpa [constWitness] using h0

/-- Singular and regular Wold parts of `constWitness`. -/
theorem wold_constWitness (k : ℕ) (j : ℤ) :
    singularPart constWitness k j = constWitness k j ∧ regularPart constWitness k j = 0 := by
  have hs : singularPart constWitness k j = constWitness k j :=
    (singularPart_def _ _ _).trans <|
      (remotePastSubspace constWitness).starProjection_eq_self_iff.mpr
        ((isSingularSeq_iff _).mp isSingularSeq_constWitness.1 ▸
          mem_fullSubspace_self constWitness k j)
  exact ⟨hs, by simp [regularPart_def, hs]⟩

/-- Combined non-degenerate stationary witness on `HVec ℤ` with nonzero singular and regular parts:
`e_{2j}` in component `0`, constant `e_1` in component `1`, and `0` elsewhere. -/
def mixedWitness (k : ℕ) (j : ℤ) : HVec ℤ :=
  match k with | 0 => stdBasis (2 * j) | 1 => stdBasis 1 | _ + 2 => 0

theorem mixedWitness_def (k : ℕ) (j : ℤ) :
    mixedWitness k j =
      match k with | 0 => stdBasis (2 * j) | 1 => stdBasis 1 | _ + 2 => 0 := by rfl

/-- `mixedWitness` is wide-sense stationary and its Wold decomposition has both singular and
regular components explicitly nonzero. -/
theorem wold_mixedWitness :
    IsHilbertStationary mixedWitness ∧
      (∀ k j, singularPart mixedWitness k j = if k = 1 then stdBasis 1 else 0) ∧
      (∀ k j, regularPart mixedWitness k j = if k = 0 then stdBasis (2 * j) else 0) ∧
      singularPart mixedWitness 1 0 ≠ 0 ∧ regularPart mixedWitness 0 0 ≠ 0 := by
  let S : ℕ → ℤ → HVec ℤ := fun k _ ↦ if k = 1 then stdBasis 1 else 0
  let R : ℕ → ℤ → HVec ℤ := fun k j ↦ if k = 0 then stdBasis (2 * j) else 0
  have hX : IsHilbertStationary mixedWitness :=
    (isHilbertStationary_iff _).mpr fun k n l j m ↦ by
    rcases n with _ | _ | _ <;> rcases k with _ | _ | _ <;>
      simp [mixedWitness, stdBasis_apply_ite,
        show (1 : ℤ) ≠ 2 * (j + m) by omega, show 2 * (l + m) ≠ 1 by omega,
        show (1 : ℤ) ≠ 2 * j by omega, show 2 * l ≠ 1 by omega]
  have hR_reg : IsRegularSeq R := isRegularSeq_of_past_orth (fun m ↦ m / 2 - 1) fun m k j hj ↦ by
    by_cases hk : k = 0 <;> simp [R, hk, stdBasis_apply_ite, show m ≠ 2 * j by omega]
  obtain ⟨hS_eq, hR_eq⟩ := wold_decomposition_unique (S := S) (R := R)
    (fun k j ↦ by rcases k with _ | _ | _ <;> simp [mixedWitness, S, R])
    (isSingularSeq_of_const_time fun _ _ ↦ rfl) hR_reg
    (fun n k j l ↦ by
      by_cases hn : n = 1 <;> by_cases hk : k = 0 <;>
        simp [S, R, hn, hk, stdBasis_apply_ite, show 2 * l ≠ 1 by omega])
    (fun q ↦ pastSubspace_le_of_isClosed (isClosed_pastSubspace mixedWitness q) fun k j hj ↦ by
      by_cases hk : k = 1
      · subst hk; simpa [S, mixedWitness] using mem_pastSubspace_of_le mixedWitness 1 hj
      · simp [S, hk])
  refine ⟨hX, fun k j ↦ (hS_eq k j).symm, fun k j ↦ (hR_eq k j).symm, ?_, ?_⟩
  · rw [← hS_eq 1 0]; simpa [S] using stdBasis_ne_zero (1 : ℤ)
  · rw [← hR_eq 0 0]; simpa [R] using stdBasis_ne_zero (0 : ℤ)
end ConcreteWitnesses

section ErrataCounterexamples

private abbrev cexArcSet : Set ℝ := Set.Icc (-Real.pi / 3) (Real.pi / 3)
private abbrev cexArcMeasure : Measure ℝ := Measure.restrict volume cexArcSet
private abbrev CexWoldSpace : Type := WithLp 2 (Lp ℂ 2 cexArcMeasure × HVec ℤ)

private lemma isFiniteMeasure_cexArcMeasure : IsFiniteMeasure cexArcMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma memLp_cexArc (f : C(ℝ, ℂ)) : MemLp f 2 cexArcMeasure := by
  have := isFiniteMeasure_cexArcMeasure
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn f.continuous.continuousOn
  refine MemLp.of_bound f.continuous.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact hC x hx

private def arcLM : C(ℝ, ℂ) →ₗ[ℂ] Lp ℂ 2 cexArcMeasure where
  toFun f := (memLp_cexArc f).toLp f
  map_add' f g := (MemLp.toLp_add (memLp_cexArc f) (memLp_cexArc g)).symm
  map_smul' c f := (MemLp.toLp_const_smul c (memLp_cexArc f)).symm

private lemma arcLM_apply (f : C(ℝ, ℂ)) : arcLM f = (memLp_cexArc f).toLp f := rfl

private def inlArc : C(ℝ, ℂ) →ₗ[ℂ] CexWoldSpace where
  toFun f := WithLp.toLp 2 (arcLM f, 0)
  map_add' f g := by apply (WithLp.equiv 2 _).injective; ext1 <;> simp [map_add]
  map_smul' c f := by apply (WithLp.equiv 2 _).injective; ext1 <;> simp

private def inrSeq : HVec ℤ →ₗ[ℂ] CexWoldSpace where
  toFun v := WithLp.toLp 2 (0, v)
  map_add' u v := by apply (WithLp.equiv 2 _).injective; ext1 <;> simp
  map_smul' c v := by apply (WithLp.equiv 2 _).injective; ext1 <;> simp

@[simp] private lemma inlArc_fst (f : C(ℝ, ℂ)) : WithLp.fst (inlArc f) = arcLM f := rfl
@[simp] private lemma inlArc_snd (f : C(ℝ, ℂ)) : WithLp.snd (inlArc f) = 0 := rfl
@[simp] private lemma inrSeq_fst (v : HVec ℤ) : WithLp.fst (inrSeq v) = 0 := rfl
@[simp] private lemma inrSeq_snd (v : HVec ℤ) : WithLp.snd (inrSeq v) = v := rfl

private lemma norm_sq_inlArc (f : C(ℝ, ℂ)) : ‖inlArc f‖ ^ 2 = ‖arcLM f‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; simp

private def expCM (j : ℤ) : C(ℝ, ℂ) := ⟨fun lam ↦ cexp (I * j * lam), by fun_prop⟩

private lemma inner_arcLM (f g : C(ℝ, ℂ)) :
    inner ℂ (arcLM f) (arcLM g) = ∫ lam in cexArcSet, inner ℂ (f lam) (g lam) := by
  rw [arcLM_apply, arcLM_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(memLp_cexArc f).coeFn_toLp, (memLp_cexArc g).coeFn_toLp] with lam hfl hgl
  rw [hfl, hgl]

private lemma norm_sq_arcLM (f : C(ℝ, ℂ)) :
    ‖arcLM f‖ ^ 2 = ∫ lam in cexArcSet, ‖f lam‖ ^ 2 := by
  have := isFiniteMeasure_cexArcMeasure
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_arcLM, RCLike.re_to_complex]
  have hint : IntegrableOn (fun lam ↦ inner ℂ (f lam) (f lam)) cexArcSet volume :=
    (Continuous.inner f.continuous f.continuous).continuousOn.integrableOn_compact isCompact_Icc
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [reCLM_apply] at hre; rw [← hre]
  refine setIntegral_congr_fun measurableSet_Icc fun lam _ ↦ ?_
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ofReal_re]

private lemma norm_sq_inlArc_le (f : C(ℝ, ℂ)) {B : ℝ} (hbd : ∀ lam ∈ cexArcSet, ‖f lam‖ ≤ B) :
    ‖inlArc f‖ ^ 2 ≤ (2 * Real.pi / 3) * B ^ 2 := by
  rw [norm_sq_inlArc, norm_sq_arcLM]
  have hint : IntegrableOn (fun lam ↦ ‖f lam‖ ^ 2) cexArcSet volume :=
    (f.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hconst : IntegrableOn (fun _ : ℝ ↦ B ^ 2) cexArcSet volume :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  calc ∫ lam in cexArcSet, ‖f lam‖ ^ 2
      ≤ ∫ _ in cexArcSet, B ^ 2 :=
        setIntegral_mono_on hint hconst measurableSet_Icc fun lam hlam ↦
          pow_le_pow_left₀ (norm_nonneg _) (hbd lam hlam) 2
    _ = (2 * Real.pi / 3) * B ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, cexArcSet,
          Real.volume_real_Icc_of_le (by linarith [Real.pi_pos])]
        ring

private def cexWoldS (k : ℕ) (j : ℤ) : CexWoldSpace :=
  match k with | 0 => inlArc (expCM j) | _ + 1 => 0

private def cexWoldR (k : ℕ) (j : ℤ) : CexWoldSpace :=
  match k with | 0 => inrSeq (stdBasis j) | _ + 1 => 0

private def cexWoldX (k : ℕ) (j : ℤ) : CexWoldSpace := cexWoldS k j + cexWoldR k j

private lemma norm_one_sub_half_cexp_le {lam : ℝ} (hlam : lam ∈ cexArcSet) :
    ‖(1 : ℂ) - (2 : ℂ)⁻¹ * cexp (-I * lam)‖ ≤ 7 / 8 := by
  have hcos : 1 / 2 ≤ Real.cos lam := by
    rcases le_total 0 lam with h0 | h0
    · have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨h0, by linarith [hlam.2, Real.pi_pos]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hlam.2
      rwa [Real.cos_pi_div_three] at hanti
    · have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith [hlam.1, Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hlam.1] : -lam ≤ Real.pi / 3)
      rwa [Real.cos_pi_div_three, Real.cos_neg] at hanti
  have hw_eq : (1 : ℂ) - (2 : ℂ)⁻¹ * cexp (-I * lam) =
      ((1 - Real.cos lam / 2 : ℝ) : ℂ) + ((Real.sin lam / 2 : ℝ) : ℂ) * I := by
    rw [show -I * (lam : ℂ) = ((-lam : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have hsq : ‖(1 : ℂ) - (2 : ℂ)⁻¹ * cexp (-I * lam)‖ ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
    rw [hw_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    nlinarith [Real.sin_sq_add_cos_sq lam]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma cexWoldS_succ_mem_pastSubspace (q : ℤ) :
    cexWoldS 0 (q + 1) ∈ pastSubspace cexWoldS q := by
  let wCM : C(ℝ, ℂ) := ⟨fun lam ↦ 1 - (2 : ℂ)⁻¹ * cexp (-I * lam), by fun_prop⟩
  have hpow_mem : ∀ n : ℕ, inlArc (expCM q * wCM ^ n) ∈ pastSubspace cexWoldS q := fun n ↦ by
    have hbin : expCM q * wCM ^ n = ∑ m ∈ Finset.range (n + 1),
        ((-(2 : ℂ)⁻¹) ^ m * (Nat.choose n m : ℂ)) • expCM (q - m) := by
      ext lam; simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, expCM,
        wCM, ContinuousMap.coe_mk]
      rw [show (1 : ℂ) - (2 : ℂ)⁻¹ * cexp (-I * lam) = (-(2 : ℂ)⁻¹ * cexp (-I * lam)) + 1 by ring,
        add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_pow, one_pow, mul_one, ← Complex.exp_nat_mul]
      have hexp : cexp (I * q * lam) * cexp ((m : ℂ) * (-I * lam)) =
          cexp (I * ((q - m : ℤ) : ℂ) * lam) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc cexp (I * q * lam) * ((-(2 : ℂ)⁻¹) ^ m * cexp ((m : ℂ) * (-I * lam)) *
            (Nat.choose n m : ℂ))
          = ((-(2 : ℂ)⁻¹) ^ m * (Nat.choose n m : ℂ)) *
              (cexp (I * q * lam) * cexp ((m : ℂ) * (-I * lam))) := by ring
        _ = ((-(2 : ℂ)⁻¹) ^ m * (Nat.choose n m : ℂ)) *
              cexp (I * ((q - m : ℤ) : ℂ) * lam) := by rw [hexp]
    rw [hbin, map_sum]; refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [map_smul]; exact Submodule.smul_mem _ _ (mem_pastSubspace_of_le cexWoldS 0 (by omega))
  let pseq : ℕ → CexWoldSpace := fun N ↦
    ∑ n ∈ Finset.range N, (2 : ℂ)⁻¹ • inlArc (expCM q * wCM ^ n)
  have hp_mem : ∀ N, pseq N ∈ pastSubspace cexWoldS q := fun N ↦
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (hpow_mem n)
  have htend : Tendsto pseq atTop (nhds (cexWoldS 0 (q + 1))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ N : ℕ,
        ‖pseq N - cexWoldS 0 (q + 1)‖ ^ 2 ≤ (2 * Real.pi / 3) * ((7 / 8 : ℝ) ^ 2) ^ N :=
      fun N ↦ by
        let remCM : C(ℝ, ℂ) :=
          (∑ n ∈ Finset.range N, (2 : ℂ)⁻¹ • (expCM q * wCM ^ n)) - expCM (q + 1)
        have hdiff : pseq N - cexWoldS 0 (q + 1) = inlArc remCM := by
          simp only [pseq, cexWoldS, remCM, map_sub, map_sum, map_smul]
        rw [hdiff]
        have hbd : ∀ lam ∈ cexArcSet, ‖remCM lam‖ ≤ (7 / 8 : ℝ) ^ N := fun lam hlam ↦ by
          let w : ℂ := 1 - (2 : ℂ)⁻¹ * cexp (-I * lam)
          have hgeom : (w - 1) * ∑ n ∈ Finset.range N, w ^ n = w ^ N - 1 := mul_geom_sum w N
          have hw1 : w - 1 = -(2 : ℂ)⁻¹ * cexp (-I * lam) := by simp [w]
          have hexp :
              cexp (I * ((q + 1 : ℤ) : ℂ) * lam) * cexp (-I * lam) = cexp (I * q * lam) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have hrem_pt : remCM lam = -cexp (I * ((q + 1 : ℤ) : ℂ) * lam) * w ^ N := by
            simp only [remCM, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
              ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.mul_apply,
              ContinuousMap.pow_apply, expCM, wCM, ContinuousMap.coe_mk]
            have hsum_w : (2 : ℂ)⁻¹ * cexp (I * q * lam) * ∑ n ∈ Finset.range N, w ^ n =
                cexp (I * ((q + 1 : ℤ) : ℂ) * lam) * (1 - w ^ N) := by
              calc (2 : ℂ)⁻¹ * cexp (I * q * lam) * ∑ n ∈ Finset.range N, w ^ n
                  = -cexp (I * ((q + 1 : ℤ) : ℂ) * lam) *
                      ((w - 1) * ∑ n ∈ Finset.range N, w ^ n) := by
                    rw [hw1, ← mul_assoc, ← hexp]; ring
                _ = -cexp (I * ((q + 1 : ℤ) : ℂ) * lam) * (w ^ N - 1) := by rw [hgeom]
                _ = cexp (I * ((q + 1 : ℤ) : ℂ) * lam) * (1 - w ^ N) := by ring
            rw [show (∑ n ∈ Finset.range N, (2 : ℂ)⁻¹ * (cexp (I * q * lam) * w ^ n)) =
                (2 : ℂ)⁻¹ * cexp (I * q * lam) * ∑ n ∈ Finset.range N, w ^ n by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring, hsum_w]
            ring
          rw [hrem_pt, norm_mul, norm_neg,
            show ((q + 1 : ℤ) : ℂ) = (((q + 1 : ℤ) : ℝ) : ℂ) by norm_cast,
            norm_cexp_I_mul_real, one_mul, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_half_cexp_le hlam) N
        simpa [pow_right_comm _ 2 N] using norm_sq_inlArc_le remCM hbd
    have hsq_tendsto : Tendsto (fun N : ℕ ↦ ‖pseq N - cexWoldS 0 (q + 1)‖ ^ 2) atTop (nhds 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hnorm_le <| by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (show (7 / 8 : ℝ) ^ 2 < 1 by norm_num)).const_mul (2 * Real.pi / 3)
    exact ((Real.continuous_sqrt.tendsto 0).comp hsq_tendsto |>.congr fun N ↦
      Real.sqrt_sq (norm_nonneg _)).trans (by simp)
  exact (isClosed_pastSubspace cexWoldS q).mem_of_tendsto htend (Eventually.of_forall hp_mem)

private lemma cexWoldX_fst_le_snd (v : CexWoldSpace) (hv : v ∈ fullSubspace cexWoldX) :
    ‖WithLp.fst v‖ ^ 2 ≤ 2 * Real.pi * ‖WithLp.snd v‖ ^ 2 := by
  let K : Set CexWoldSpace := {w | ‖WithLp.fst w‖ ^ 2 ≤ 2 * Real.pi * ‖WithLp.snd w‖ ^ 2}
  have hK_closed : IsClosed K := by
    have hlin := (WithLp.prodContinuousLinearEquiv 2 ℂ (Lp ℂ 2 cexArcMeasure) (HVec ℤ)).continuous
    exact isClosed_le ((continuous_fst.comp hlin).norm.pow 2)
      (continuous_const.mul ((continuous_snd.comp hlin).norm.pow 2))
  have hspan_range : Submodule.span ℂ {x | ∃ (k : ℕ) (j : ℤ), x = cexWoldX k j} ≤
      LinearMap.range (Finsupp.linearCombination ℂ (cexWoldX 0)) :=
    Submodule.span_le.mpr fun _ ⟨k, j, e⟩ ↦ e ▸ match k with
      | 0 => ⟨Finsupp.single j 1, by simp⟩
      | _ + 1 => ⟨0, by simp [cexWoldX, cexWoldS, cexWoldR]⟩
  have hspan_mem_K : (Submodule.span ℂ {x | ∃ (k : ℕ) (j : ℤ), x = cexWoldX k j} :
      Set CexWoldSpace) ⊆ K := fun w hw ↦ by
    obtain ⟨c, rfl⟩ := hspan_range hw
    let F := c.support
    change ‖WithLp.fst (∑ j ∈ F, c j • cexWoldX 0 j)‖ ^ 2 ≤
      2 * Real.pi * ‖WithLp.snd (∑ j ∈ F, c j • cexWoldX 0 j)‖ ^ 2
    have hsplit : ∑ j ∈ F, c j • cexWoldX 0 j =
        inlArc (∑ j ∈ F, c j • expCM j) + inrSeq (∑ j ∈ F, c j • stdBasis j) := by
      simp only [cexWoldX, cexWoldS, cexWoldR, smul_add, Finset.sum_add_distrib, map_sum, map_smul]
    have hfst : WithLp.fst (∑ j ∈ F, c j • cexWoldX 0 j) =
        arcLM (∑ j ∈ F, c j • expCM j) := by
      rw [hsplit]; simp only [WithLp.add_fst, inlArc_fst, inrSeq_fst, add_zero]
    have hsnd : WithLp.snd (∑ j ∈ F, c j • cexWoldX 0 j) = ∑ j ∈ F, c j • stdBasis j := by
      rw [hsplit]; simp only [WithLp.add_snd, inlArc_snd, inrSeq_snd, zero_add]
    have hsnd_norm : ‖∑ j ∈ F, c j • (stdBasis j : HVec ℤ)‖ ^ 2 = ∑ j ∈ F, ‖c j‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
      simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_stdBasis_stdBasis]
      have hdiag : ∀ j ∈ F,
          ∑ l ∈ F, starRingEnd ℂ (c j) * (c l * if j = l then (1 : ℂ) else 0) =
            ((‖c j‖ ^ 2 : ℝ) : ℂ) := fun j hj ↦ by
        rw [Finset.sum_eq_single j (fun l _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hj h)]
        simp [mul_comm (starRingEnd ℂ (c j)), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Finset.sum_congr rfl hdiag]; norm_cast
    let trig : C(ℝ, ℂ) := ∑ j ∈ F, c j • expCM j
    have hint_big : IntegrableOn (fun lam ↦ ‖trig lam‖ ^ 2) (Set.Icc (-Real.pi) Real.pi) volume :=
      (trig.continuous.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hmono : ∫ lam in cexArcSet, ‖trig lam‖ ^ 2 ≤
        ∫ lam in Set.Icc (-Real.pi) Real.pi, ‖trig lam‖ ^ 2 :=
      setIntegral_mono_set hint_big (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun x hx ↦
          ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩)
    have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have hfull_int : ∫ lam in Set.Icc (-Real.pi) Real.pi, ‖trig lam‖ ^ 2 =
        2 * Real.pi * ∑ j ∈ F, ‖c j‖ ^ 2 := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle_pi]
      have h_cexp_int : ((∫ lam in (-Real.pi)..Real.pi, ((‖trig lam‖ ^ 2 : ℝ) : ℂ))).re =
          ∫ lam in (-Real.pi)..Real.pi, ‖trig lam‖ ^ 2 := by
        rw [intervalIntegral.integral_ofReal, ofReal_re]
      rw [← h_cexp_int]
      have hexpand : ∀ lam : ℝ, ((‖trig lam‖ ^ 2 : ℝ) : ℂ) =
          ∑ j ∈ F, ∑ l ∈ F, (c j * star (c l)) * cexp (I * ((j - l : ℤ) : ℂ) * lam) :=
        fun lam ↦ by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply]
          simp only [trig, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply,
            smul_eq_mul, expCM, ContinuousMap.coe_mk, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hconj_exp : star (cexp (I * (l : ℂ) * lam)) = cexp (-I * (l : ℂ) * lam) := by
            rw [star_def, ← Complex.exp_conj]; simp [neg_mul]
          have hexp : cexp (I * j * lam) * cexp (-I * l * lam) =
              cexp (I * ((j - l : ℤ) : ℂ) * lam) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [star_mul, hconj_exp]
          calc c j * cexp (I * (j : ℂ) * lam) * (cexp (-I * (l : ℂ) * lam) * star (c l))
              = (c j * star (c l)) * (cexp (I * j * lam) * cexp (-I * l * lam)) := by ring
            _ = (c j * star (c l)) * cexp (I * ((j - l : ℤ) : ℂ) * lam) := by rw [hexp]
      simp_rw [hexpand]
      rw [intervalIntegral.integral_finsetSum fun j _ ↦
        Continuous.intervalIntegrable (by fun_prop) _ _]
      have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
        by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
      have h_inner_sum : ∀ j ∈ F,
          ∫ lam in (-Real.pi)..Real.pi,
              ∑ l ∈ F, (c j * star (c l)) * cexp (I * ((j - l : ℤ) : ℂ) * lam) =
            (2 * Real.pi : ℂ) * ((‖c j‖ ^ 2 : ℝ) : ℂ) := fun j hj ↦ by
        rw [intervalIntegral.integral_finsetSum fun l _ ↦
          Continuous.intervalIntegrable (by fun_prop) _ _]
        have hterm : ∀ l ∈ F,
            ∫ lam in (-Real.pi)..Real.pi,
                (c j * star (c l)) * cexp (I * ((j - l : ℤ) : ℂ) * lam) =
              if j = l then (2 * Real.pi : ℂ) * ((‖c j‖ ^ 2 : ℝ) : ℂ) else 0 := fun l _ ↦ by
          rw [intervalIntegral.integral_const_mul, show
              ∫ lam in (-Real.pi)..Real.pi, cexp (I * ((j - l : ℤ) : ℂ) * lam) =
                (2 * Real.pi : ℂ) * if j - l = 0 then 1 else 0 from by
            rw [← intervalIntegral_cexp_int_mul (j - l), ← mul_assoc, mul_inv_cancel₀ hpi_ne,
              one_mul]]
          by_cases hjl : j = l
          · subst hjl
            simp only [sub_self, ↓reduceIte, mul_one, star_def, Complex.mul_conj,
              Complex.normSq_eq_norm_sq]; ring
          · simp [show j - l ≠ 0 by omega, hjl]
        rw [Finset.sum_congr rfl hterm,
          Finset.sum_eq_single j (fun l _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hj h)]
        simp
      rw [Finset.sum_congr rfl h_inner_sum, ← Finset.mul_sum]; norm_cast
    rw [hfst, norm_sq_arcLM, hsnd, hsnd_norm, ← hfull_int]; exact hmono
  have hv_cl : v ∈ closure (Submodule.span ℂ {x | ∃ (k : ℕ) (j : ℤ), x = cexWoldX k j} :
      Set CexWoldSpace) := by rwa [← Submodule.topologicalClosure_coe, ← fullSubspace_def]
  exact closure_minimal hspan_mem_K hK_closed hv_cl

/-- **Counterexample to Theorem 2.1 without subordination** (`\label{rozklad_cont}`, `main.tex`
L422–440): on `WithLp 2 (Lp ℂ 2 (volume.restrict [-π/3, π/3]) × HVec ℤ)`, there exist stationary
sequences `X`, `S`, `R` with `X = S + R`, `S` singular (`S 0 0 ≠ 0`), `R` regular, and all-lags
orthogonality `⟪S n j, R k l⟫ = 0`, yet `X` is regular (`singularPart X = 0 ≠ S`). -/
theorem cex_wold_nonunique_without_subordination :
    ∃ (X S R : ℕ → ℤ →
        WithLp 2 (Lp ℂ 2 (Measure.restrict volume (Set.Icc (-Real.pi / 3) (Real.pi / 3))) ×
          HVec ℤ)),
      IsHilbertStationary X ∧ IsHilbertStationary S ∧ IsHilbertStationary R ∧
      (∀ k j, X k j = S k j + R k j) ∧ IsSingularSeq S ∧ IsRegularSeq R ∧
      (∀ (n k : ℕ) (j l : ℤ), inner ℂ (S n j) (R k l) = 0) ∧
      IsRegularSeq X ∧ S 0 0 ≠ 0 ∧ singularPart X 0 0 = 0 ∧
      S 0 0 ≠ singularPart X 0 0 ∧ R 0 0 ≠ regularPart X 0 0 := by
  have hS_stat : IsHilbertStationary cexWoldS :=
    (isHilbertStationary_iff _).mpr fun k n l j m ↦ by
    cases n <;> cases k <;> simp only [cexWoldS, inner_zero_left, inner_zero_right]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change inner ℂ (arcLM (expCM (j + m))) (arcLM (expCM (l + m))) + inner ℂ (0 : HVec ℤ) 0 =
      inner ℂ (arcLM (expCM j)) (arcLM (expCM l)) + inner ℂ (0 : HVec ℤ) 0
    simp only [inner_zero_left, add_zero, inner_arcLM, expCM, ContinuousMap.coe_mk]
    refine setIntegral_congr_fun measurableSet_Icc fun lam _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_conj]
    simp only [map_mul, conj_I, map_intCast, conj_ofReal, neg_mul]
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hR_stat : IsHilbertStationary cexWoldR :=
    (isHilbertStationary_iff _).mpr fun k n l j m ↦ by
    cases n <;> cases k <;> simp only [cexWoldR, inner_zero_left, inner_zero_right]
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change inner ℂ (0 : Lp ℂ 2 cexArcMeasure) 0 + inner ℂ (stdBasis (j + m)) (stdBasis (l + m)) =
      inner ℂ (0 : Lp ℂ 2 cexArcMeasure) 0 + inner ℂ (stdBasis j) (stdBasis l)
    simp only [inner_zero_left, zero_add]
    exact inner_stdBasis_add j l m
  have h_orth : ∀ (n k : ℕ) (j l : ℤ), inner ℂ (cexWoldS n j) (cexWoldR k l) = 0 :=
    fun n k j l ↦ by
      cases n <;> cases k <;> simp only [cexWoldS, cexWoldR, inner_zero_left, inner_zero_right]
      rw [WithLp.prod_inner_apply]
      change inner ℂ (arcLM (expCM j)) 0 + inner ℂ (0 : HVec ℤ) (stdBasis l) = 0
      simp
  have hX_stat : IsHilbertStationary cexWoldX :=
    (isHilbertStationary_iff _).mpr fun k n l j m ↦ by
      simp only [cexWoldX, inner_add_left, inner_add_right, h_orth,
        inner_eq_zero_symm.mp (h_orth _ _ _ _), add_zero, zero_add]
      rw [(isHilbertStationary_iff _).mp hS_stat k n l j m,
        (isHilbertStationary_iff _).mp hR_stat k n l j m]
  have hpast_step : ∀ r : ℤ, pastSubspace cexWoldS (r + 1) ≤ pastSubspace cexWoldS r :=
    fun r ↦ pastSubspace_le_of_isClosed (isClosed_pastSubspace cexWoldS r) fun k j hj ↦ by
      cases k with
      | succ _ => simp [cexWoldS]
      | zero =>
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact cexWoldS_succ_mem_pastSubspace r
        · exact mem_pastSubspace_of_le cexWoldS 0 (by omega)
  have hS_sing : IsSingularSeq cexWoldS := by
    rw [isSingularSeq_iff_forall_pastSubspace_eq]; intro q
    refine le_antisymm (pastSubspace_le_fullSubspace cexWoldS q)
      (fullSubspace_le_of_isClosed (isClosed_pastSubspace cexWoldS q) fun k j ↦ ?_)
    cases k with
    | succ _ => simp [cexWoldS]
    | zero =>
      have h_ind : ∀ d : ℕ, pastSubspace cexWoldS (q + d) ≤ pastSubspace cexWoldS q := fun d ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          have hst := hpast_step (q + (d : ℤ))
          rw [show q + (d : ℤ) + 1 = q + ((d + 1 : ℕ) : ℤ) by push_cast; ring] at hst
          exact hst.trans ih
      by_cases hj : j ≤ q
      · exact mem_pastSubspace_of_le cexWoldS 0 hj
      · exact h_ind (Int.toNat (j - q)) (mem_pastSubspace_of_le cexWoldS 0 (by omega))
  have hsnd_zero_of_rem : ∀ {Y : ℕ → ℤ → CexWoldSpace},
      (∀ k j, WithLp.snd (Y k j) = if k = 0 then stdBasis j else 0) →
      ∀ v ∈ remotePastSubspace Y, WithLp.snd v = 0 := fun {Y} hY v hv ↦ by
    ext m
    have horth : inrSeq (stdBasis m) ∈ (pastSubspace Y (m - 1))ᗮ := by
      rw [pastSubspace_def]
      refine mem_orthogonal_closure_span_of_forall fun _ ⟨k, j, hj, e⟩ ↦ e ▸ ?_
      rw [WithLp.prod_inner_apply]
      change inner ℂ (WithLp.fst (Y k j)) 0 + inner ℂ (WithLp.snd (Y k j)) (stdBasis m) = 0
      rw [inner_zero_right, zero_add, hY k j]
      by_cases hk : k = 0
      · subst hk; simp [stdBasis_ne (show m ≠ j by omega)]
      · simp [hk]
    have hin := (Submodule.mem_orthogonal' _ _).mp horth v
      (remotePastSubspace_le_pastSubspace Y (m - 1) hv)
    rw [WithLp.prod_inner_apply] at hin
    change inner ℂ (0 : Lp ℂ 2 cexArcMeasure) (WithLp.fst v) +
      inner ℂ (stdBasis m) (WithLp.snd v) = 0 at hin
    simpa using hin
  have hR_reg : IsRegularSeq cexWoldR := by
    rw [isRegularSeq_iff_remotePastSubspace_eq_bot, eq_bot_iff]; intro v hv
    have hv_fst : WithLp.fst v = 0 := by
      let proj1 : CexWoldSpace →L[ℂ] Lp ℂ 2 cexArcMeasure :=
        (ContinuousLinearMap.fst ℂ (Lp ℂ 2 cexArcMeasure) (HVec ℤ)).comp
          (WithLp.prodContinuousLinearEquiv 2 ℂ (Lp ℂ 2 cexArcMeasure)
            (HVec ℤ)).toContinuousLinearMap
      have hmem : v ∈ LinearMap.ker proj1.toLinearMap :=
        fullSubspace_le_of_isClosed (ContinuousLinearMap.isClosed_ker proj1)
          (fun k j ↦ by cases k <;> simp [proj1, cexWoldR])
          (remotePastSubspace_le_fullSubspace cexWoldR hv)
      exact hmem
    have hv_snd := hsnd_zero_of_rem (fun k j ↦ by cases k <;> simp [cexWoldR]) v hv
    exact (WithLp.equiv 2 _).injective (Prod.ext hv_fst hv_snd)
  have hX_reg : IsRegularSeq cexWoldX := by
    rw [isRegularSeq_iff_remotePastSubspace_eq_bot, eq_bot_iff]; intro v hv
    have hv_snd := hsnd_zero_of_rem
      (fun k j ↦ by cases k <;> simp [cexWoldX, cexWoldS, cexWoldR]) v hv
    have hle := cexWoldX_fst_le_snd v (remotePastSubspace_le_fullSubspace cexWoldX hv)
    rw [hv_snd, norm_zero] at hle
    have hv_fst : WithLp.fst v = 0 :=
      norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (WithLp.fst v)]) (norm_nonneg _))
    exact (WithLp.equiv 2 _).injective (Prod.ext hv_fst hv_snd)
  have hS00_ne : cexWoldS 0 0 ≠ 0 := fun h0 ↦ by
    have hn : ‖cexWoldS 0 0‖ ^ 2 = 2 * Real.pi / 3 := by
      rw [cexWoldS, norm_sq_inlArc, norm_sq_arcLM]
      simp only [expCM, ContinuousMap.coe_mk, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        norm_one, one_pow, setIntegral_const, smul_eq_mul, mul_one]
      rw [cexArcSet, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos])]; ring
    rw [h0, norm_zero] at hn; nlinarith [Real.pi_pos]
  have hsing_X0 : singularPart cexWoldX 0 0 = 0 := by
    rw [singularPart_def, Submodule.starProjection_apply_eq_zero_iff,
      (isRegularSeq_iff_remotePastSubspace_eq_bot _).mp hX_reg, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  refine ⟨cexWoldX, cexWoldS, cexWoldR, hX_stat, hS_stat, hR_stat, fun _ _ ↦ rfl, hS_sing,
    hR_reg, h_orth, hX_reg, hS00_ne, hsing_X0, hsing_X0 ▸ hS00_ne, fun hReq ↦ ?_⟩
  rw [regularPart_def, hsing_X0, sub_zero, cexWoldX] at hReq
  exact hS00_ne (by simpa using add_right_cancel (hReq.symm.trans (zero_add _).symm))

/-- **Counterexample to finite innovation multiplicity in Theorem 2.2** (`\label{thm 4_cont}`,
`main.tex` L451–469): on `HVec (ℕ × ℤ)`, `X k j := (2⁻¹ ^ (k + 1)) • stdBasis (k, j)` is
stationary, trace-class (`∑' k, ‖X k 0‖² < ∞`), and regular, yet admits no finite-rank orthonormal
family `ε : Fin M → ℤ → HVec (ℕ × ℤ)` generating `pastSubspace X 0` and `pastSubspace X (-1)`. -/
theorem cex_regular_traceClass_infinite_innovation_rank :
    ∃ X : ℕ → ℤ → HVec (ℕ × ℤ),
      IsHilbertStationary X ∧ Summable (fun k : ℕ ↦ ‖X k 0‖ ^ 2) ∧ IsRegularSeq X ∧
      (¬ ∃ (M : ℕ) (ε : Fin M → ℤ → HVec (ℕ × ℤ)),
        (∀ m₁ m₂ u v, inner ℂ (ε m₁ u) (ε m₂ v) = if m₁ = m₂ ∧ u = v then 1 else 0) ∧
        pastSubspace X 0 =
          (Submodule.span ℂ {x | ∃ (m : Fin M) (u : ℤ), u ≤ 0 ∧ x = ε m u}).topologicalClosure ∧
        pastSubspace X (-1) =
          (Submodule.span ℂ
            {x | ∃ (m : Fin M) (u : ℤ), u ≤ -1 ∧ x = ε m u}).topologicalClosure) ∧
      (¬ ∃ (M : ℕ) (ε : Fin M → ℤ → HVec (ℕ × ℤ)), IsInnovationSeq X ε) := by
  let X : ℕ → ℤ → HVec (ℕ × ℤ) := fun k j ↦ ((2 : ℂ)⁻¹ ^ (k + 1)) • stdBasis (k, j)
  have hstat : IsHilbertStationary X :=
    (isHilbertStationary_iff _).mpr fun k n l j m ↦ by
    have hjlm : (j + m = l + m) ↔ (j = l) := by omega
    dsimp only [X]
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_stdBasis_stdBasis, inner_stdBasis_stdBasis]
    simp [Prod.mk.injEq, hjlm]
  have htrace : Summable (fun k : ℕ ↦ ‖X k 0‖ ^ 2) := by
    have hterm : (fun k : ℕ ↦ ‖X k 0‖ ^ 2) = fun k ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := funext
      fun k ↦ by
        have hn : ‖X k 0‖ = (2 : ℝ)⁻¹ ^ (k + 1) := by
          simp [X, norm_smul, norm_stdBasis]
        rw [hn, ← pow_mul, show (k + 1) * 2 = 2 + 2 * k by omega, pow_add, pow_mul]
        norm_num
    rw [hterm]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hreg : IsRegularSeq X := isRegularSeq_of_past_orth (fun p ↦ p.2 - 1) fun ⟨k₀, j₀⟩ k j hj ↦ by
    have hne : (k, j) ≠ (k₀, j₀) := fun h ↦ by cases h; omega
    simp [X, inner_smul_left, stdBasis_apply_ite, hne.symm]
  have hno_fin : ¬ ∃ (M : ℕ) (ε : Fin M → ℤ → HVec (ℕ × ℤ)),
      (∀ m₁ m₂ u v, inner ℂ (ε m₁ u) (ε m₂ v) = if m₁ = m₂ ∧ u = v then 1 else 0) ∧
      pastSubspace X 0 =
        (Submodule.span ℂ {x | ∃ (m : Fin M) (u : ℤ), u ≤ 0 ∧ x = ε m u}).topologicalClosure ∧
      pastSubspace X (-1) =
        (Submodule.span ℂ
          {x | ∃ (m : Fin M) (u : ℤ), u ≤ -1 ∧ x = ε m u}).topologicalClosure := by
    rintro ⟨M, ε, _, h0, hm1⟩
    have he_mem0 : ∀ k : ℕ, (stdBasis (k, (0 : ℤ)) : HVec (ℕ × ℤ)) ∈ pastSubspace X 0 := fun k ↦ by
      have hscale : (stdBasis (k, (0 : ℤ)) : HVec (ℕ × ℤ)) = ((2 : ℂ) ^ (k + 1)) • X k 0 := by
        rw [smul_smul, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_smul]
      rw [hscale]; exact Submodule.smul_mem _ _ (mem_pastSubspace_of_le X k le_rfl)
    have he_orth : ∀ k : ℕ, (stdBasis (k, (0 : ℤ)) : HVec (ℕ × ℤ)) ∈ (pastSubspace X (-1))ᗮ :=
      fun k ↦ by
        rw [pastSubspace_def]
        refine mem_orthogonal_closure_span_of_forall fun _ ⟨k', j', hj', e⟩ ↦ e ▸ ?_
        have hne : (k, (0 : ℤ)) ≠ (k', j') := fun h ↦ by cases h; omega
        simp [X, inner_smul_left, stdBasis_ne hne]
    let emb : (Fin (M + 1) → ℂ) →ₗ[ℂ] (Fin M → ℂ) :=
      { toFun := fun c m ↦
          inner ℂ (ε m 0) (∑ i : Fin (M + 1), c i • (stdBasis ((i : ℕ), (0 : ℤ)) : HVec (ℕ × ℤ)))
        map_add' := fun c₁ c₂ ↦ by ext m; simp [Finset.sum_add_distrib, add_smul, inner_add_right]
        map_smul' := fun a c ↦ by
          ext m
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, inner_smul_right,
            RingHom.id_apply] }
    have hinj : Function.Injective emb := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro c hc
      let v : HVec (ℕ × ℤ) :=
        ∑ i : Fin (M + 1), c i • (stdBasis ((i : ℕ), (0 : ℤ)) : HVec (ℕ × ℤ))
      have hv0 : v ∈ pastSubspace X 0 :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (he_mem0 i)
      have hvm1 : v ∈ (pastSubspace X (-1))ᗮ :=
        Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (he_orth i)
      have hv_orth0 : v ∈ (pastSubspace X 0)ᗮ := by
        rw [h0]; refine mem_orthogonal_closure_span_of_forall fun _ ⟨m, u, hu, e⟩ ↦ e ▸ ?_
        rcases eq_or_lt_of_le hu with rfl | hlt
        · exact congrFun hc m
        · exact (Submodule.mem_orthogonal _ _).mp hvm1 (ε m u)
            (hm1 ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨m, u, by omega, rfl⟩))
      have hv_bot : v ∈ pastSubspace X 0 ⊓ (pastSubspace X 0)ᗮ := ⟨hv0, hv_orth0⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hv_bot
      ext i₀
      have hcoord : inner ℂ (stdBasis ((i₀ : ℕ), (0 : ℤ))) v = c i₀ := by
        simp only [v, inner_sum, inner_smul_right, inner_stdBasis_stdBasis, Prod.mk.injEq,
          and_true, Fin.val_inj]
        rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [hne.symm])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp
      rw [← hcoord, hv_bot, inner_zero_right]; rfl
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun ℂ, Module.finrank_fin_fun ℂ] at hrank; omega
  refine ⟨X, hstat, htrace, hreg, hno_fin, fun ⟨M, ε, hε⟩ ↦ ?_⟩
  rw [isInnovationSeq_iff] at hε
  refine hno_fin ⟨M, ε, fun m₁ m₂ u v ↦ ?_, hε.2 0, hε.2 (-1)⟩
  rw [hε.1 m₂ m₁ v u]; congr 1
  exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
end ErrataCounterexamples

end Papers.arxiv_2401_08642
