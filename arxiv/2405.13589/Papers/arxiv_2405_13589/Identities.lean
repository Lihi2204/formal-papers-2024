module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Rajabzadeh Dizaji, Ariq Haqq, Alicia
   B. Magann, Christian Arenz, "Hamiltonian simulation in Zeno subspaces", arXiv:2405.13589,
   https://arxiv.org/abs/2405.13589. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Operator Identities, Exponential Taylor Remainders, and Superoperators

Foundational identities from Appendix A of *Hamiltonian simulation in Zeno subspaces*
(`arXiv:2405.13589`), together with spectral-norm bounds for orthogonal projections, unitaries,
Kronecker products, block-diagonal Hamiltonians, and the commutator/anticommutator superoperators
`adOp` and `acOp`.

## Main definitions

* `Papers.arxiv_2405_13589.IsOrthogonalProj`: predicate for Hermitian idempotent matrices.
* `Papers.arxiv_2405_13589.adOp`: commutator superoperator `X ↦ i [H, X]`.
* `Papers.arxiv_2405_13589.acOp`: anticommutator superoperator `X ↦ -i {H, X}`.

## Main results

* `Papers.arxiv_2405_13589.pow_sub_pow_eq_sum`,
  `Papers.arxiv_2405_13589.norm_pow_sub_pow_le`: telescoping identities (Appendix A.3).
* `Papers.arxiv_2405_13589.exp_sub_taylorSum_eq_integral`: integral remainder of the Taylor
  series of an exponential (Appendix A.2, Eq. `eq:a07`).
* `Papers.arxiv_2405_13589.exp_smul_adOp_apply`,
  `Papers.arxiv_2405_13589.exp_smul_acOp_apply`: unitary conjugation and anticommutator BCH
  identities (Appendix B.1, C.2).
-/

public section

namespace Papers.arxiv_2405_13589

open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-! ### Telescoping Identities (Appendix A.3) -/

/-- Non-commutative telescoping identity `A^N - B^N = ∑_{k=0}^{N-1} A^k (A - B) B^{N-1-k}`
(Appendix A.3, Eq. `eq:id1`). -/
theorem pow_sub_pow_eq_sum {R : Type*} [Ring R] (A B : R) (N : ℕ) :
    A ^ N - B ^ N = ∑ k ∈ Finset.range N, A ^ k * (A - B) * B ^ (N - 1 - k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        ∑ k ∈ Finset.range N, A ^ k * (A - B) * B ^ (N - k) =
        (∑ k ∈ Finset.range N, A ^ k * (A - B) * B ^ (N - 1 - k)) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k < N := Finset.mem_range.mp hk
      have hexp : N - k = (N - 1 - k) + 1 := by omega
      rw [hexp, pow_succ, ← mul_assoc]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    rw [hshift, ← ih]
    simp only [pow_succ]
    noncomm_ring

/-- Power norm bound in any normed ring with `‖1‖ ≤ 1`. -/
theorem norm_pow_le_pow_norm_of_one_le {R : Type*} [NormedRing R]
    (h1 : ‖(1 : R)‖ ≤ 1) (A : R) (k : ℕ) : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
  cases k with
  | zero => simpa using h1
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

/-- Normed-ring telescoping inequality (Appendix A.3, Eq. `eq:id3`). -/
theorem norm_pow_sub_pow_le {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1)
    (A B : R) (N : ℕ) :
    ‖A ^ N - B ^ N‖ ≤ ∑ k ∈ Finset.range N, ‖A‖ ^ k * ‖A - B‖ * ‖B‖ ^ (N - 1 - k) := by
  rw [pow_sub_pow_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  calc ‖A ^ k * (A - B) * B ^ (N - 1 - k)‖
      ≤ ‖A ^ k * (A - B)‖ * ‖B ^ (N - 1 - k)‖ := norm_mul_le _ _
    _ ≤ (‖A ^ k‖ * ‖A - B‖) * ‖B ^ (N - 1 - k)‖ := by
        gcongr
        exact norm_mul_le _ _
    _ ≤ (‖A‖ ^ k * ‖A - B‖) * ‖B‖ ^ (N - 1 - k) := by
        gcongr
        · exact norm_pow_le_pow_norm_of_one_le h1 A k
        · exact norm_pow_le_pow_norm_of_one_le h1 B (N - 1 - k)

/-- Contractive telescoping bound: if `‖1‖ ≤ 1`, `‖A‖ ≤ 1`, and `‖B‖ ≤ 1`, then
`‖A^N - B^N‖ ≤ N * ‖A - B‖`. -/
theorem norm_pow_sub_pow_le_mul {R : Type*} [NormedRing R] (h1 : ‖(1 : R)‖ ≤ 1)
    {A B : R} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (N : ℕ) :
    ‖A ^ N - B ^ N‖ ≤ (N : ℝ) * ‖A - B‖ := by
  refine (norm_pow_sub_pow_le h1 A B N).trans ?_
  calc ∑ k ∈ Finset.range N, ‖A‖ ^ k * ‖A - B‖ * ‖B‖ ^ (N - 1 - k)
      ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) * ‖A - B‖ * 1 := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hAk : ‖A‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hA
        have hBk : ‖B‖ ^ (N - 1 - k) ≤ 1 := pow_le_one₀ (norm_nonneg _) hB
        gcongr
    _ = (N : ℝ) * ‖A - B‖ := by simp

/-! ### Exponential Taylor Integral Remainder (Appendix A.2, Eq. `eq:a07`) -/

/-- Derivative of `t ↦ exp (t • X)` in a Banach `ℝ`-algebra. -/
theorem hasDerivAt_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X : 𝔸) (s : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) (X * NormedSpace.exp (s • X)) s :=
  hasDerivAt_exp_smul_const' X s

private theorem iteratedDeriv_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) (n : ℕ) (s : ℝ) :
    iteratedDeriv n (fun t : ℝ => NormedSpace.exp (t • X)) s =
      X ^ n * NormedSpace.exp (s • X) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv n (fun t : ℝ => NormedSpace.exp (t • X)) =
        fun t : ℝ => X ^ n * NormedSpace.exp (t • X) := funext ih
    rw [hfn]
    have hd : HasDerivAt (fun t : ℝ => X ^ n * NormedSpace.exp (t • X))
        (X ^ n * (X * NormedSpace.exp (s • X))) s :=
      (hasDerivAt_exp_smul X s).const_mul (X ^ n)
    rw [hd.deriv, ← mul_assoc, ← pow_succ]

private theorem contDiff_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) (m : ℕ) :
    ContDiff ℝ m (fun t : ℝ => NormedSpace.exp (t • X)) := by
  have hlin : ContDiff ℝ (m : WithTop ℕ∞) (fun t : ℝ => t • X) :=
    ContDiff.smul contDiff_id contDiff_const
  exact (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := 𝔸) (k := (m : WithTop ℕ∞))).comp hlin

/-- Integral remainder of the Taylor series of an exponential (Appendix A.2, Eq. `eq:a07`):
`exp (α • X) - ∑_{n=0}^k (α^n / n!) • X^n = ∫_0^α ((α - s)^k / k!) • (X^{k+1} * exp (s • X)) ds`. -/
theorem exp_sub_taylorSum_eq_integral {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) (α : ℝ) (k : ℕ) :
    NormedSpace.exp (α • X) -
        ∑ n ∈ Finset.range (k + 1), ((α ^ n / (n.factorial : ℝ)) • X ^ n) =
      ∫ s in (0 : ℝ)..α,
        (((α - s) ^ k / (k.factorial : ℝ)) • (X ^ (k + 1) * NormedSpace.exp (s • X))) := by
  by_cases hα : α = 0
  · subst hα
    simp [Finset.sum_range_succ']
  · have hcd : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (fun t : ℝ => NormedSpace.exp (t • X)) (Set.uIcc 0 α) :=
      (contDiff_exp_smul X (k + 1)).contDiffOn
    have htay := taylor_integral_remainder (f := fun t : ℝ => NormedSpace.exp (t • X))
      (x := α) (x₀ := 0) (n := k) hcd
    have hu : UniqueDiffOn ℝ (Set.uIcc 0 α) := uniqueDiffOn_Icc (by
      rcases lt_or_gt_of_ne hα with h | h
      · simp [min_eq_right h.le, max_eq_left h.le, h]
      · simp [min_eq_left h.le, max_eq_right h.le, h])
    have hpoly :
        taylorWithinEval (fun t : ℝ => NormedSpace.exp (t • X)) k (Set.uIcc 0 α) 0 α =
          ∑ n ∈ Finset.range (k + 1), ((α ^ n / (n.factorial : ℝ)) • X ^ n) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (contDiff_exp_smul X n).contDiffAt
          Set.left_mem_uIcc, iteratedDeriv_exp_smul]
      simp [div_eq_inv_mul]
    rw [← hpoly, htay]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (contDiff_exp_smul X (k + 1)).contDiffAt hs,
      iteratedDeriv_exp_smul]

/-- Auxiliary bound on `‖∫ s in 0..α, ((α - s)^k / k!) • g s‖` from `‖g s‖ ≤ M` on `uIcc 0 α`. -/
private theorem norm_integral_taylorWeight_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (α : ℝ) (k : ℕ) {M : ℝ}
    (hbound : ∀ s ∈ Set.uIcc (0 : ℝ) α, ‖g s‖ ≤ M) :
    ‖∫ s in (0 : ℝ)..α, (((α - s) ^ k / (k.factorial : ℝ)) • g s)‖ ≤
      |α| ^ (k + 1) / ((k + 1).factorial : ℝ) * M := by
  have hcont : Continuous (fun s : ℝ => (|α - s| ^ k / (k.factorial : ℝ)) * M) := by fun_prop
  rcases le_total 0 α with hα | hα
  · have hint_bound : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioc (0 : ℝ) α →
        ‖(((α - s) ^ k / (k.factorial : ℝ)) • g s)‖ ≤
          (|α - s| ^ k / (k.factorial : ℝ)) * M :=
      Filter.Eventually.of_forall fun s hs => by
        have hs' : s ∈ Set.uIcc (0 : ℝ) α := by
          rw [Set.uIcc_of_le hα]
          exact ⟨hs.1.le, hs.2⟩
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
        exact mul_le_mul_of_nonneg_left (hbound s hs') (by positivity)
    have hle := intervalIntegral.norm_integral_le_of_norm_le hα hint_bound
      (hcont.intervalIntegrable 0 α)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
    have heq : ∫ s in (0 : ℝ)..α, |α - s| ^ k = ∫ s in (0 : ℝ)..α, (α - s) ^ k := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hα] at hs
      rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
    rw [heq, intervalIntegral.integral_comp_sub_left (fun u => u ^ k) α]
    simp only [sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero k)]
    rw [abs_of_nonneg hα, Nat.factorial_succ]
    push_cast
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hint_bound : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioc α (0 : ℝ) →
        ‖(((α - s) ^ k / (k.factorial : ℝ)) • g s)‖ ≤
          (|α - s| ^ k / (k.factorial : ℝ)) * M :=
      Filter.Eventually.of_forall fun s hs => by
        have hs' : s ∈ Set.uIcc (0 : ℝ) α := by
          rw [Set.uIcc_of_ge hα]
          exact ⟨hs.1.le, hs.2⟩
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
          abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
        exact mul_le_mul_of_nonneg_left (hbound s hs') (by positivity)
    have hle := intervalIntegral.norm_integral_le_of_norm_le hα hint_bound
      (hcont.intervalIntegrable α 0)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
    have heq : ∫ s in α..(0 : ℝ), |α - s| ^ k = ∫ s in α..(0 : ℝ), (s - α) ^ k := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hα] at hs
      rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
    rw [heq, intervalIntegral.integral_comp_sub_right (fun u => u ^ k) α]
    simp only [sub_self, zero_sub, integral_pow, zero_pow (Nat.succ_ne_zero k)]
    rw [abs_of_nonpos hα, Nat.factorial_succ]
    push_cast
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring

/-- Norm bound on the exponential Taylor remainder from a uniform bound on the integrand on
`uIcc 0 α`. -/
theorem norm_exp_sub_taylorSum_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) (α : ℝ) (k : ℕ) {M : ℝ}
    (hbound : ∀ s ∈ Set.uIcc (0 : ℝ) α, ‖X ^ (k + 1) * NormedSpace.exp (s • X)‖ ≤ M) :
    ‖NormedSpace.exp (α • X) -
        ∑ n ∈ Finset.range (k + 1), ((α ^ n / (n.factorial : ℝ)) • X ^ n)‖ ≤
      |α| ^ (k + 1) / ((k + 1).factorial : ℝ) * M := by
  rw [exp_sub_taylorSum_eq_integral]
  exact norm_integral_taylorWeight_le (fun s => X ^ (k + 1) * NormedSpace.exp (s • X))
    α k hbound

/-- Integral remainder of the exponential Taylor series for a bounded linear operator `L` applied
to a vector `Y`. -/
theorem exp_smul_apply_sub_taylorSum_eq_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (L : E →L[ℂ] E) (Y : E) (α : ℝ) (k : ℕ) :
    NormedSpace.exp (α • L) Y -
        ∑ n ∈ Finset.range (k + 1), ((α ^ n / (n.factorial : ℝ)) • (L ^ n) Y) =
      ∫ s in (0 : ℝ)..α,
        (((α - s) ^ k / (k.factorial : ℝ)) •
          (L ^ (k + 1)) (NormedSpace.exp (s • L) Y)) := by
  let evalY : (E →L[ℂ] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply ℂ E Y).restrictScalars ℝ
  have h1 := congrArg evalY (exp_sub_taylorSum_eq_integral L α k)
  have hint : IntervalIntegrable
      (fun s : ℝ =>
        (((α - s) ^ k / (k.factorial : ℝ)) • (L ^ (k + 1) * NormedSpace.exp (s • L))))
      MeasureTheory.volume 0 α := by
    have hcont : Continuous (fun s : ℝ =>
        (((α - s) ^ k / (k.factorial : ℝ)) • (L ^ (k + 1) * NormedSpace.exp (s • L)))) := by
      have hce : Continuous (fun s : ℝ => NormedSpace.exp (s • L)) :=
        (contDiff_exp_smul L 0).continuous
      fun_prop
    exact hcont.intervalIntegrable 0 α
  rw [← evalY.intervalIntegral_comp_comm hint] at h1
  simpa [evalY, map_sub, map_sum, ContinuousLinearMap.mul_def] using h1

/-- Norm bound on the operator-applied exponential Taylor remainder. -/
theorem norm_exp_smul_apply_sub_taylorSum_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (L : E →L[ℂ] E) (Y : E) (α : ℝ) (k : ℕ)
    {M : ℝ}
    (hbound : ∀ s ∈ Set.uIcc (0 : ℝ) α, ‖(L ^ (k + 1)) (NormedSpace.exp (s • L) Y)‖ ≤ M) :
    ‖NormedSpace.exp (α • L) Y -
        ∑ n ∈ Finset.range (k + 1), ((α ^ n / (n.factorial : ℝ)) • (L ^ n) Y)‖ ≤
      |α| ^ (k + 1) / ((k + 1).factorial : ℝ) * M := by
  rw [exp_smul_apply_sub_taylorSum_eq_integral]
  exact norm_integral_taylorWeight_le (fun s => (L ^ (k + 1)) (NormedSpace.exp (s • L) Y))
    α k hbound

/-! ### Orthogonal Projections, Unitaries, Exponentials, and Kronecker Products -/

/-- A square complex matrix is an orthogonal projection if it is Hermitian and idempotent. -/
def IsOrthogonalProj {n : Type*} [Fintype n] (P : Matrix n n ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- Characterization of `IsOrthogonalProj`. -/
theorem isOrthogonalProj_iff {n : Type*} [Fintype n] (P : Matrix n n ℂ) :
    IsOrthogonalProj P ↔ P.IsHermitian ∧ P * P = P := Iff.rfl

/-- An orthogonal projection is Hermitian. -/
theorem IsOrthogonalProj.isHermitian {n : Type*} [Fintype n] {P : Matrix n n ℂ}
    (hP : IsOrthogonalProj P) : P.IsHermitian := hP.1

/-- An orthogonal projection is idempotent. -/
theorem IsOrthogonalProj.mul_self {n : Type*} [Fintype n] {P : Matrix n n ℂ}
    (hP : IsOrthogonalProj P) : P * P = P := hP.2

/-- Positive powers of an orthogonal projection equal the projection itself. -/
theorem IsOrthogonalProj.pow_eq_self {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsOrthogonalProj P) {N : ℕ} (hN : 0 < N) :
    P ^ N = P := by
  cases N with
  | zero => omega
  | succ m =>
    clear hN
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, hP.mul_self]

/-- Exponential of a sum of commuting matrices equals the product of their exponentials. -/
theorem matrix_exp_add_of_commute {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (h : Commute A B) :
    NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B := by
  have hballA : A ∈ Metric.eball (0 : Matrix n n ℂ)
      (NormedSpace.expSeries ℂ (Matrix n n ℂ)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  have hballB : B ∈ Metric.eball (0 : Matrix n n ℂ)
      (NormedSpace.expSeries ℂ (Matrix n n ℂ)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h hballA hballB

/-- Natural-number multiple law for matrix exponentials: `exp (N • A) = (exp A)^N`. -/
theorem matrix_exp_nsmul {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (N : ℕ) :
    NormedSpace.exp (N • A) = NormedSpace.exp A ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [succ_nsmul, matrix_exp_add_of_commute ((Commute.refl A).smul_left N), ih, pow_succ]

/-- Natural-number multiple law for continuous linear map exponentials:
`exp (N • L) = (exp L)^N`. -/
theorem clm_exp_nsmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (L : E →L[ℂ] E) (N : ℕ) :
    NormedSpace.exp (N • L) = NormedSpace.exp L ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hball1 : N • L ∈ Metric.eball (0 : E →L[ℂ] E)
        (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
    have hball2 : L ∈ Metric.eball (0 : E →L[ℂ] E)
        (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _
    rw [succ_nsmul,
      NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) ((Commute.refl L).smul_left N)
        hball1 hball2,
      ih, pow_succ]

/-- Finite sum distributes on the left of a Kronecker product. -/
theorem sum_kronecker {ι₁ ι₂ κ₁ κ₂ γ : Type*} {R : Type*} [NonUnitalNonAssocSemiring R]
    (s : Finset γ) (A : γ → Matrix ι₁ ι₂ R) (B : Matrix κ₁ κ₂ R) :
    (∑ j ∈ s, A j) ⊗ₖ B = ∑ j ∈ s, A j ⊗ₖ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_kronecker, ih]

/-- Finite sum distributes on the right of a Kronecker product. -/
theorem kronecker_sum {ι₁ ι₂ κ₁ κ₂ γ : Type*} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix ι₁ ι₂ R) (s : Finset γ) (B : γ → Matrix κ₁ κ₂ R) :
    A ⊗ₖ (∑ j ∈ s, B j) = ∑ j ∈ s, A ⊗ₖ B j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.kronecker_add, ih]

/-- An orthogonal projection has spectral norm at most `1`. -/
theorem IsOrthogonalProj.norm_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : IsOrthogonalProj P) : ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    calc ‖P‖ * ‖P‖ = ‖Pᴴ * P‖ := (Matrix.l2_opNorm_conjTranspose_mul_self P).symm
      _ = ‖P * P‖ := by rw [hP.1.eq]
      _ = ‖P‖ := by rw [hP.2]
  nlinarith [norm_nonneg P]

/-- Every unitary matrix has spectral norm at most `1`. -/
theorem norm_le_one_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) : ‖U‖ ≤ 1 := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have hsq : ‖U‖ * ‖U‖ = ‖(1 : Matrix n n ℂ)‖ := by
    calc ‖U‖ * ‖U‖ = ‖Uᴴ * U‖ := (Matrix.l2_opNorm_conjTranspose_mul_self U).symm
      _ = ‖(1 : Matrix n n ℂ)‖ := by rw [hUU]
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

/-- Left multiplication by a unitary matrix preserves the spectral norm. -/
theorem norm_mul_unitary_left {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖U * A‖ = ‖A‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have hU' : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hUU
  refine le_antisymm ?_ ?_
  · calc ‖U * A‖ ≤ ‖U‖ * ‖A‖ := Matrix.l2_opNorm_mul U A
      _ ≤ 1 * ‖A‖ :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_mem_unitaryGroup hU) (norm_nonneg _)
      _ = ‖A‖ := one_mul _
  · have hmul : Uᴴ * (U * A) = A := by
      rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    calc ‖A‖ = ‖Uᴴ * (U * A)‖ := by rw [hmul]
      _ ≤ ‖Uᴴ‖ * ‖U * A‖ := Matrix.l2_opNorm_mul Uᴴ (U * A)
      _ ≤ 1 * ‖U * A‖ :=
          mul_le_mul_of_nonneg_right (norm_le_one_of_mem_unitaryGroup hU') (norm_nonneg _)
      _ = ‖U * A‖ := one_mul _

/-- Right multiplication by a unitary matrix preserves the spectral norm. -/
theorem norm_mul_unitary_right {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖A * U‖ = ‖A‖ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have hU' : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose]
    exact hUU
  calc ‖A * U‖ = ‖(A * U)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose _).symm
    _ = ‖Uᴴ * Aᴴ‖ := by rw [Matrix.conjTranspose_mul]
    _ = ‖Aᴴ‖ := norm_mul_unitary_left hU' Aᴴ
    _ = ‖A‖ := Matrix.l2_opNorm_conjTranspose A

/-- Conjugate transpose of `exp ((-i t) • H)` for Hermitian `H`. -/
theorem conjTranspose_exp_neg_I_smul {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  simp

/-- `exp ((-i t) • H)` is unitary whenever `H` is Hermitian and `t ∈ ℝ`. -/
theorem exp_neg_I_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    conjTranspose_exp_neg_I_smul hH t]
  have hneg : (-Complex.I * (t : ℂ)) • H = -((Complex.I * (t : ℂ)) • H) := by
    rw [← neg_smul, neg_mul]
  rw [hneg]
  exact Matrix.exp_mul_exp_neg ((Complex.I * (t : ℂ)) • H)

/-- `exp ((i t) • H)` is unitary whenever `H` is Hermitian and `t ∈ ℝ`. -/
theorem exp_I_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup n ℂ := by
  have h := exp_neg_I_smul_mem_unitaryGroup hH (-t)
  simpa using h

/-- Spectral norm of `exp ((-i t) • H)` is at most `1` for Hermitian `H`. -/
theorem norm_exp_neg_I_smul_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)‖ ≤ 1 :=
  norm_le_one_of_mem_unitaryGroup (exp_neg_I_smul_mem_unitaryGroup hH t)

/-- Spectral norm of `A ⊗ₖ 1` is at most `‖A‖`. -/
theorem l2_opNorm_kronecker_one_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) :
    ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix n n ℂ)) v‖ ^ 2
      = ∑ i : m, ∑ k : n, ‖(A *ᵥ fun i' => v.ofLp (i', k)) i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.kronecker_one_mulVec_apply]
    _ = ∑ k : n, ∑ i : m, ‖(A *ᵥ fun i' => v.ofLp (i', k)) i‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ k : n, ‖A‖ ^ 2 * ∑ i : m, ‖v.ofLp (i, k)‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        let vk : EuclideanSpace ℂ m := WithLp.toLp 2 (fun i => v.ofLp (i, k))
        have hle := Matrix.l2_opNorm_mulVec A vk
        have hsq : ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ vk.ofLp)‖ ^ 2 ≤ (‖A‖ * ‖vk‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
        simpa [vk] using hsq
    _ = ‖A‖ ^ 2 * ∑ k : n, ∑ i : m, ‖v.ofLp (i, k)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (‖A‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]

/-- Spectral norm of `1 ⊗ₖ B` is at most `‖B‖`. -/
theorem l2_opNorm_one_kronecker_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) :
    ‖(1 : Matrix m m ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  calc ‖Matrix.toEuclideanCLM (n := m × n) (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ B) v‖ ^ 2
      = ∑ i : m, ∑ k : n, ‖(B *ᵥ fun k' => v.ofLp (i, k')) k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [Matrix.ofLp_toEuclideanCLM, Matrix.one_kronecker_mulVec_apply]
    _ ≤ ∑ i : m, ‖B‖ ^ 2 * ∑ k : n, ‖v.ofLp (i, k)‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        let vi : EuclideanSpace ℂ n := WithLp.toLp 2 (fun k => v.ofLp (i, k))
        have hle := Matrix.l2_opNorm_mulVec B vi
        have hsq : ‖(EuclideanSpace.equiv n ℂ).symm (B *ᵥ vi.ofLp)‖ ^ 2 ≤ (‖B‖ * ‖vi‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
        simpa [vi] using hsq
    _ = ‖B‖ ^ 2 * ∑ i : m, ∑ k : n, ‖v.ofLp (i, k)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (‖B‖ * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]

/-- Spectral norm submultiplicativity for Kronecker products: `‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem l2_opNorm_kronecker_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have hfact : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfact]
  calc ‖(A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B)‖
      ≤ ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ * ‖(1 : Matrix m m ℂ) ⊗ₖ B‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖A‖ * ‖B‖ :=
        mul_le_mul (l2_opNorm_kronecker_one_le A) (l2_opNorm_one_kronecker_le B)
          (norm_nonneg _) (norm_nonneg _)

/-- Kronecker product of unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (m × n) ℂ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  have hVV : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hV
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, hUU, hVV, Matrix.one_kronecker_one]

/-- Spectral norm bound for a block-diagonal sum `∑ j, A j ⊗ₖ |j⟩⟨j|`. -/
theorem l2_opNorm_sum_kronecker_single_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (A : α → Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hA : ∀ j, ‖A j‖ ≤ C) :
    ‖∑ j : α, A j ⊗ₖ Matrix.single j j (1 : ℂ)‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hmul : ∀ p : ι × α,
      ((∑ j : α, A j ⊗ₖ Matrix.single j j (1 : ℂ)) *ᵥ v.ofLp) p =
        (A p.2 *ᵥ fun i => v.ofLp (i, p.2)) p.1 := by
    intro ⟨i, k⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hsum : ∑ i' : ι, ∑ k' : α,
          (∑ j : α, A j ⊗ₖ Matrix.single j j (1 : ℂ)) (i, k) (i', k') * v.ofLp (i', k') =
        ∑ i' : ι, A k i i' * v.ofLp (i', k) := by
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
        have hinner : (∑ j : α, A j i i' * if j = k ∧ j = k then (1 : ℂ) else 0) = A k i i' := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [hinner]
      · intro k' _ hk'
        simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
        have hzero : (∑ j : α, A j i i' * if j = k ∧ j = k' then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with h
          · exact absurd (h.1.symm.trans h.2) hk'.symm
          · ring
        rw [hzero, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    exact hsum
  calc ‖Matrix.toEuclideanCLM (n := ι × α) (𝕜 := ℂ)
          (∑ j : α, A j ⊗ₖ Matrix.single j j (1 : ℂ)) v‖ ^ 2
      = ∑ i : ι, ∑ k : α, ‖(A k *ᵥ fun i' => v.ofLp (i', k)) i‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [Matrix.ofLp_toEuclideanCLM, hmul]
    _ = ∑ k : α, ∑ i : ι, ‖(A k *ᵥ fun i' => v.ofLp (i', k)) i‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ k : α, C ^ 2 * ∑ i : ι, ‖v.ofLp (i, k)‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        let vk : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => v.ofLp (i, k))
        have hle : ‖(EuclideanSpace.equiv ι ℂ).symm (A k *ᵥ vk.ofLp)‖ ≤ C * ‖vk‖ :=
          (Matrix.l2_opNorm_mulVec (A k) vk).trans
            (mul_le_mul_of_nonneg_right (hA k) (norm_nonneg _))
        have hsq : ‖(EuclideanSpace.equiv ι ℂ).symm (A k *ᵥ vk.ofLp)‖ ^ 2 ≤ (C * ‖vk‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
        simpa [vk] using hsq
    _ = C ^ 2 * ∑ k : α, ∑ i : ι, ‖v.ofLp (i, k)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (C * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]

/-- Exponential of a tensor product with an idempotent matrix `P`:
`exp (A ⊗ₖ P) * (1 ⊗ₖ P) = exp A ⊗ₖ P`. -/
theorem exp_kronecker_idem_mul {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (A : Matrix ι ι ℂ) {P : Matrix α α ℂ} (hP : P * P = P) :
    NormedSpace.exp (A ⊗ₖ P) * ((1 : Matrix ι ι ℂ) ⊗ₖ P) = NormedSpace.exp A ⊗ₖ P := by
  have hpow : ∀ k : ℕ, (A ⊗ₖ P) ^ k * ((1 : Matrix ι ι ℂ) ⊗ₖ P) = (A ^ k) ⊗ₖ P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_kronecker_mul, hP, ← pow_succ']
  have hsumL : HasSum
      (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • (A ⊗ₖ P) ^ k) * ((1 : Matrix ι ι ℂ) ⊗ₖ P))
      (NormedSpace.exp (A ⊗ₖ P) * ((1 : Matrix ι ι ℂ) ⊗ₖ P)) := by
    have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (A ⊗ₖ P)).mul_right
      ((1 : Matrix ι ι ℂ) ⊗ₖ P)
    refine h.congr_fun fun k => ?_
    simp [NormedSpace.expSeries_apply_eq]
  have hsumR : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • A ^ k) ⊗ₖ P)
      (NormedSpace.exp A ⊗ₖ P) := by
    let f : Matrix ι ι ℂ →L[ℂ] Matrix (ι × α) (ι × α) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun X => X ⊗ₖ P
          map_add' := fun X Y => Matrix.add_kronecker X Y P
          map_smul' := fun c X => Matrix.smul_kronecker c X P }
    have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) A).map f f.continuous
    refine h.congr_fun fun k => ?_
    simp [f, NormedSpace.expSeries_apply_eq]
  have hsumL' : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • A ^ k) ⊗ₖ P)
      (NormedSpace.exp (A ⊗ₖ P) * ((1 : Matrix ι ι ℂ) ⊗ₖ P)) := by
    refine hsumL.congr_fun fun k => ?_
    rw [Matrix.smul_mul, hpow k, Matrix.smul_kronecker]
  exact hsumL'.unique hsumR

/-- The Hilbert-space adjoint of `Matrix.toEuclideanCLM A` is `Matrix.toEuclideanCLM Aᴴ`. -/
theorem adjoint_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Aᴴ := by
  change star (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) =
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Aᴴ
  rw [← map_star, Matrix.star_eq_conjTranspose]

/-- Bilinear expectation bound in terms of the spectral norm:
`‖⟪u, A v⟫‖ ≤ ‖A‖ * ‖u‖ * ‖v‖`. -/
theorem norm_inner_toEuclideanCLM_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) :
    ‖inner ℂ u (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A v)‖ ≤ ‖A‖ * ‖u‖ * ‖v‖ := by
  calc ‖inner ℂ u (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A v)‖
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A v‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ * ‖v‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖A‖ * ‖u‖ * ‖v‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring

/-- Real expectation bound on a unit vector: `|Re ⟪v, A v⟫| ≤ ‖A‖`. -/
theorem abs_re_inner_toEuclideanCLM_le {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) {v : EuclideanSpace ℂ n} (hv : ‖v‖ = 1) :
    |(inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A v)).re| ≤ ‖A‖ := by
  calc |(inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A v)).re|
      ≤ ‖inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A v)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖A‖ * ‖v‖ * ‖v‖ := norm_inner_toEuclideanCLM_le A v v
    _ = ‖A‖ := by rw [hv]; ring

/-! ### Commutator (`adOp`) and Anticommutator (`acOp`) Superoperators -/

/-- The commutator superoperator `ad_H(X) = i [H, X] = i (H X - X H)` (Appendix B.1, line 387). -/
noncomputable def adOp {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => Complex.I • (H * X - X * H)
      map_add' := fun X Y => by
        rw [mul_add, add_mul, add_sub_add_comm, smul_add]
      map_smul' := fun c X => by
        simp only [RingHom.id_apply]
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_comm] }

/-- Evaluation formula for `adOp`. -/
theorem adOp_apply {n : Type*} [Fintype n] [DecidableEq n] (H X : Matrix n n ℂ) :
    adOp H X = Complex.I • (H * X - X * H) := by
  rw [adOp]; rfl

/-- The anticommutator superoperator `ac_H(X) = -i {H, X} = -i (H X + X H)`
(Appendix C.2, Eq. 595). -/
noncomputable def acOp {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) :
    Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (-Complex.I) • (H * X + X * H)
      map_add' := fun X Y => by
        rw [mul_add, add_mul, add_add_add_comm, smul_add]
      map_smul' := fun c X => by
        simp only [RingHom.id_apply]
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm] }

/-- Evaluation formula for `acOp`. -/
theorem acOp_apply {n : Type*} [Fintype n] [DecidableEq n] (H X : Matrix n n ℂ) :
    acOp H X = (-Complex.I) • (H * X + X * H) := by
  rw [acOp]; rfl

/-- Spectral-norm bound for a single application of `adOp`. -/
theorem norm_adOp_apply_le {n : Type*} [Fintype n] [DecidableEq n] (H X : Matrix n n ℂ) :
    ‖adOp H X‖ ≤ 2 * ‖H‖ * ‖X‖ := by
  rw [adOp_apply, norm_smul, Complex.norm_I, one_mul]
  calc ‖H * X - X * H‖
      ≤ ‖H * X‖ + ‖X * H‖ := norm_sub_le _ _
    _ ≤ ‖H‖ * ‖X‖ + ‖X‖ * ‖H‖ := add_le_add (Matrix.l2_opNorm_mul H X) (Matrix.l2_opNorm_mul X H)
    _ = 2 * ‖H‖ * ‖X‖ := by ring

/-- Spectral-norm bound for iterated applications of `adOp`. -/
theorem norm_adOp_pow_apply_le {n : Type*} [Fintype n] [DecidableEq n]
    (H X : Matrix n n ℂ) (k : ℕ) :
    ‖(adOp H ^ k) X‖ ≤ (2 * ‖H‖) ^ k * ‖X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    calc ‖adOp H ((adOp H ^ k) X)‖
        ≤ 2 * ‖H‖ * ‖(adOp H ^ k) X‖ := norm_adOp_apply_le H _
      _ ≤ 2 * ‖H‖ * ((2 * ‖H‖) ^ k * ‖X‖) := by gcongr
      _ = (2 * ‖H‖) ^ (k + 1) * ‖X‖ := by rw [pow_succ']; ring

/-- Spectral-norm bound for a single application of `acOp`. -/
theorem norm_acOp_apply_le {n : Type*} [Fintype n] [DecidableEq n] (H X : Matrix n n ℂ) :
    ‖acOp H X‖ ≤ 2 * ‖H‖ * ‖X‖ := by
  rw [acOp_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
  calc ‖H * X + X * H‖
      ≤ ‖H * X‖ + ‖X * H‖ := norm_add_le _ _
    _ ≤ ‖H‖ * ‖X‖ + ‖X‖ * ‖H‖ := add_le_add (Matrix.l2_opNorm_mul H X) (Matrix.l2_opNorm_mul X H)
    _ = 2 * ‖H‖ * ‖X‖ := by ring

/-- Spectral-norm bound for iterated applications of `acOp`. -/
theorem norm_acOp_pow_apply_le {n : Type*} [Fintype n] [DecidableEq n]
    (H X : Matrix n n ℂ) (k : ℕ) :
    ‖(acOp H ^ k) X‖ ≤ (2 * ‖H‖) ^ k * ‖X‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    calc ‖acOp H ((acOp H ^ k) X)‖
        ≤ 2 * ‖H‖ * ‖(acOp H ^ k) X‖ := norm_acOp_apply_le H _
      _ ≤ 2 * ‖H‖ * ((2 * ‖H‖) ^ k * ‖X‖) := by gcongr
      _ = (2 * ‖H‖) ^ (k + 1) * ‖X‖ := by rw [pow_succ']; ring

/-- Uniqueness of solutions to the linear ODE `g'(t) = L (g t)` via the integrating factor
`exp (-t • L) (g t)`. -/
private theorem eq_exp_smul_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (L : E →L[ℂ] E) (g : ℝ → E)
    (hg : ∀ t : ℝ, HasDerivAt g (L (g t)) t) (s : ℝ) :
    g s = NormedSpace.exp (s • L) (g 0) := by
  let h : ℝ → E := fun t => NormedSpace.exp (t • (-L)) (g t)
  have hB : IsBoundedBilinearMap ℝ (fun p : (E →L[ℂ] E) × E => p.1 p.2) :=
    { add_left := fun T₁ T₂ v => rfl
      smul_left := fun r T v => rfl
      add_right := fun T v₁ v₂ => map_add T v₁ v₂
      smul_right := fun r T v => T.map_smul_of_tower r v
      bound := ⟨1, zero_lt_one, fun T v => by simpa using T.le_opNorm v⟩ }
  have hh : ∀ t : ℝ, HasDerivAt h 0 t := by
    intro t
    have hexp : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-L)))
        ((-L) * NormedSpace.exp (t • (-L))) t :=
      hasDerivAt_exp_smul (-L) t
    have hcomp := ((hB.hasFDerivAt (NormedSpace.exp (t • (-L)), g t)).comp t
      (hexp.hasFDerivAt.prodMk (hg t).hasFDerivAt)).hasDerivAt
    refine hcomp.congr_deriv ?_
    have hcomm : NormedSpace.exp (t • (-L)) * L = L * NormedSpace.exp (t • (-L)) := by
      have hc : Commute (-L) L := (Commute.refl L).neg_left
      exact (hc.smul_left t).exp_left.eq
    have hcomm_apply : NormedSpace.exp (t • (-L)) (L (g t)) =
        L (NormedSpace.exp (t • (-L)) (g t)) := by
      simpa [ContinuousLinearMap.mul_def] using congrArg (fun T => T (g t)) hcomm
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      IsBoundedBilinearMap.deriv_apply, neg_mul, ContinuousLinearMap.mul_def,
      neg_apply, hcomm_apply]
    abel
  have hconst : h s = h 0 := is_const_of_deriv_eq_zero
    (fun t => (hh t).differentiableAt) (fun t => (hh t).deriv) s 0
  have h0 : h 0 = g 0 := by simp [h]
  rw [h0] at hconst
  have hmul : NormedSpace.exp (s • L) * NormedSpace.exp (s • (-L)) = 1 := by
    have hball1 : s • L ∈ Metric.eball (0 : E →L[ℂ] E)
        (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    have hball2 : s • (-L) ∈ Metric.eball (0 : E →L[ℂ] E)
        (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact edist_lt_top _ _
    have hcomm : Commute (s • L) (s • (-L)) := ((Commute.refl L).neg_right.smul_left s).smul_right s
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm hball1 hball2,
      ← smul_add, add_neg_cancel, smul_zero, NormedSpace.exp_zero]
  calc g s = (NormedSpace.exp (s • L) * NormedSpace.exp (s • (-L))) (g s) := by
        rw [hmul]; rfl
    _ = NormedSpace.exp (s • L) (h s) := rfl
    _ = NormedSpace.exp (s • L) (g 0) := by rw [hconst]

/-- Unitary conjugation equals the exponential of `adOp`:
`exp (s • adOp H) X = exp ((i s) • H) * X * exp ((-i s) • H)` (Appendix B.1, line 387). -/
theorem exp_smul_adOp_apply {n : Type*} [Fintype n] [DecidableEq n]
    (H X : Matrix n n ℂ) (s : ℝ) :
    NormedSpace.exp (s • adOp H) X =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * X *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let g : ℝ → Matrix n n ℂ := fun t =>
    NormedSpace.exp (t • (Complex.I • H)) * X * NormedSpace.exp (t • ((-Complex.I) • H))
  have hg : ∀ t : ℝ, HasDerivAt g (adOp H (g t)) t := by
    intro t
    have hd1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (Complex.I • H)))
        ((Complex.I • H) * NormedSpace.exp (t • (Complex.I • H))) t :=
      hasDerivAt_exp_smul (Complex.I • H) t
    have hd2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • ((-Complex.I) • H)))
        (((-Complex.I) • H) * NormedSpace.exp (t • ((-Complex.I) • H))) t :=
      hasDerivAt_exp_smul ((-Complex.I) • H) t
    have hd := (hd1.mul_const X).mul hd2
    refine hd.congr_deriv ?_
    have hcomm : Commute ((-Complex.I) • H) (NormedSpace.exp (t • ((-Complex.I) • H))) :=
      ((Commute.refl _).smul_right t).exp_right
    rw [adOp_apply, hcomm.eq]
    have ht1 : (Complex.I • H) * NormedSpace.exp (t • (Complex.I • H)) * X *
        NormedSpace.exp (t • ((-Complex.I) • H)) = Complex.I • (H * g t) := by
      simp only [g, Matrix.smul_mul, Matrix.mul_assoc]
    have ht2 : NormedSpace.exp (t • (Complex.I • H)) * X *
        (NormedSpace.exp (t • ((-Complex.I) • H)) * ((-Complex.I) • H)) =
        -(Complex.I • (g t * H)) := by
      simp only [g, neg_smul, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc]
    rw [ht1, ht2, smul_sub, sub_eq_add_neg]
  have hres := (eq_exp_smul_of_hasDerivAt (adOp H) g hg s).symm
  have hg0 : g 0 = X := by simp [g]
  rw [hg0] at hres
  have hs1 : s • (Complex.I • H) = (Complex.I * (s : ℂ)) • H := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hs2 : s • ((-Complex.I) • H) = (-Complex.I * (s : ℂ)) • H := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  simpa only [g, hs1, hs2] using hres

/-- Anti-commutator Baker–Campbell–Hausdorff relation:
`exp (s • acOp H) X = exp ((-i s) • H) * X * exp ((-i s) • H)` (Appendix C.2, lines 589–595). -/
theorem exp_smul_acOp_apply {n : Type*} [Fintype n] [DecidableEq n]
    (H X : Matrix n n ℂ) (s : ℝ) :
    NormedSpace.exp (s • acOp H) X =
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) * X *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) := by
  let _ : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let g : ℝ → Matrix n n ℂ := fun t =>
    NormedSpace.exp (t • ((-Complex.I) • H)) * X * NormedSpace.exp (t • ((-Complex.I) • H))
  have hg : ∀ t : ℝ, HasDerivAt g (acOp H (g t)) t := by
    intro t
    have hd1 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • ((-Complex.I) • H)))
        (((-Complex.I) • H) * NormedSpace.exp (t • ((-Complex.I) • H))) t :=
      hasDerivAt_exp_smul ((-Complex.I) • H) t
    have hd := (hd1.mul_const X).mul hd1
    refine hd.congr_deriv ?_
    have hcomm : Commute ((-Complex.I) • H) (NormedSpace.exp (t • ((-Complex.I) • H))) :=
      ((Commute.refl _).smul_right t).exp_right
    rw [acOp_apply]
    conv_lhs =>
      arg 2
      rw [hcomm.eq]
    have ht1 : ((-Complex.I) • H) * NormedSpace.exp (t • ((-Complex.I) • H)) * X *
        NormedSpace.exp (t • ((-Complex.I) • H)) = (-Complex.I) • (H * g t) := by
      simp only [g, Matrix.smul_mul, Matrix.mul_assoc]
    have ht2 : NormedSpace.exp (t • ((-Complex.I) • H)) * X *
        (NormedSpace.exp (t • ((-Complex.I) • H)) * ((-Complex.I) • H)) =
        (-Complex.I) • (g t * H) := by
      simp only [g, Matrix.mul_smul, Matrix.mul_assoc]
    rw [ht1, ht2, smul_add]
  have hres := (eq_exp_smul_of_hasDerivAt (acOp H) g hg s).symm
  have hg0 : g 0 = X := by simp [g]
  rw [hg0] at hres
  have hs2 : s • ((-Complex.I) • H) = (-Complex.I * (s : ℂ)) • H := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  simpa only [g, hs2] using hres

end Papers.arxiv_2405_13589
