module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02602.Defs
public import CslibFrontier.Computability.Complexity.Classes.BQP.ConstantGap
public import CslibFrontier.Foundations.Combinatorics.BinomialTail

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Counting, Gap Amplification, Trace Sandwich, and Tail Bounds

This module develops the spectral, algebraic, and probabilistic machinery shared across the proofs
of Lemmas 1–2 and Theorems 1–4 of Rhodes, Slezak, Chowdhury, and Subaşı (`arXiv:2411.02602`):

* Basis-independence (`countEigenvaluesGe_eq_card_eigenbasis`), unitary invariance, antitonicity,
  affine-shift transformation, spectral functional calculus, and tensor-with-identity multiplicity
  for `countEigenvaluesGe`.
* Operator-norm characterization for positive operators and exact equivalence between Definition 1
  (`PromiseQMAOp`) and `Cslib.Complexity.PromiseQMA`.
* Trace sandwich inequalities (`main.tex`, Eq. (274) and Eq. (359)), integer rounding for
  `IsAdditiveApprox`, and the telescoping summation-by-parts trace estimator (`main.tex`,
  Eq. (308)–(332) and Eq. (450)–(474)).
* Binomial Chebyshev variance bound (`main.tex`, Eq. (278)–(288)) and median-of-trials Hoeffding
  amplification.
* Inverse-polynomial gap amplification for `PromiseBQP` (`main.tex`, Definition 3) and exact
  agreement with `Cslib.Complexity.BQP` on decision problems.
* Equivalence of `IsAdditiveApprox` with `sInf` on finite nonempty sets (`main.tex`, Definition 5).

## Main definitions

* `Papers.arxiv_2411_02602.splitBits`: equivalence splitting `(w + l)`-qubit basis strings into
  `w` and `l` bits.

## Main results

* `Papers.arxiv_2411_02602.countEigenvaluesGe_eq_card_eigenbasis`
* `Papers.arxiv_2411_02602.countEigenvaluesGe_affine`
* `Papers.arxiv_2411_02602.countEigenvaluesGe_tensor_id`
* `Papers.arxiv_2411_02602.mem_PromiseQMAOp_iff_mem_PromiseQMA`
* `Papers.arxiv_2411_02602.trace_sandwich_of_bounds`
* `Papers.arxiv_2411_02602.telescoping_trace_approx_bound`
* `Papers.arxiv_2411_02602.binomial_chebyshev_bound`
* `Papers.arxiv_2411_02602.median_amplification_bound`
* `Papers.arxiv_2411_02602.mem_PromiseBQP_iff_constant_gap`
* `Papers.arxiv_2411_02602.ofSet_mem_PromiseBQP_iff`
* `Papers.arxiv_2411_02602.isAdditiveApprox_iff_sInf`

## References

* Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı,
  *Quantum Approximate Counting with Additive Error: Hardness and Optimality*, `arXiv:2411.02602`.
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity
open Turing.MultiTapeTM
open Finset Module
open scoped InnerProductSpace

section SpectralCounting

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- `countEigenvaluesGe` is at most the Hilbert space dimension. -/
theorem countEigenvaluesGe_le_finrank (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (a : ℝ) :
    countEigenvaluesGe H hH a ≤ Module.finrank ℂ E := by
  rw [countEigenvaluesGe_eq_card]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `countEigenvaluesGe` is antitone in the threshold `a`. -/
theorem countEigenvaluesGe_anti (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) {a b : ℝ} (hab : a ≤ b) :
    countEigenvaluesGe H hH b ≤ countEigenvaluesGe H hH a := by
  rw [countEigenvaluesGe_eq_card, countEigenvaluesGe_eq_card]
  exact Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hab.trans hi

/-- Every eigenvalue of a positive operator is nonnegative, so `N_{≥ a}(H) = dim E` for `a ≤ 0`. -/
theorem countEigenvaluesGe_eq_finrank_of_le_zero {H : E →ₗ[ℂ] E} (hH : H.IsPositive)
    {a : ℝ} (ha : a ≤ 0) :
    countEigenvaluesGe H hH.isSymmetric a = Module.finrank ℂ E := by
  rw [countEigenvaluesGe_eq_card]
  have hall : (Finset.univ.filter fun i : Fin (Module.finrank ℂ E) =>
      a ≤ hH.isSymmetric.eigenvalues rfl i) = Finset.univ := by
    ext i
    simp [ha.trans (hH.nonneg_eigenvalues rfl i)]
  rw [hall, Finset.card_univ, Fintype.card_fin]

omit [FiniteDimensional ℂ E] in
/-- Dimension of an eigenspace equals the multiplicity in any orthonormal eigenbasis. -/
private theorem finrank_ker_sub_smul_eq_card {ι : Type*} [Fintype ι]
    (H : E →ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E) (μ : ι → ℝ)
    (hb : ∀ i, H (b i) = (μ i : ℂ) • b i) (lam : ℝ) :
    Module.finrank ℂ (LinearMap.ker (H - (lam : ℂ) • (LinearMap.id : E →ₗ[ℂ] E))) =
      (Finset.univ.filter fun i => μ i = lam).card := by
  classical
  set S : Finset ι := Finset.univ.filter fun i => μ i = lam
  set T : E →ₗ[ℂ] E := H - (lam : ℂ) • (LinearMap.id : E →ₗ[ℂ] E)
  set K : Submodule ℂ E := LinearMap.ker T
  have hmem (v : E) : v ∈ K ↔ ∀ i : ι, μ i ≠ lam → ⟪b i, v⟫_ℂ = 0 := by
    have hHv : T v = ∑ i, (((μ i : ℂ) - (lam : ℂ)) * ⟪b i, v⟫_ℂ) • b i := by
      conv_lhs => rw [← b.sum_repr' v]
      simp only [T, map_sum, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, hb, ← sub_smul, smul_smul, mul_comm]
    constructor
    · intro hv i hi
      have h0 : T v = 0 := hv
      rw [hHv] at h0
      have hcoeff : ⟪b i, ∑ j, (((μ j : ℂ) - (lam : ℂ)) * ⟪b j, v⟫_ℂ) • b j⟫_ℂ = 0 := by
        rw [h0, inner_zero_right]
      rw [inner_sum, Finset.sum_eq_single i] at hcoeff
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one i, RCLike.ofReal_one,
          one_pow, mul_one] at hcoeff
        have hne : ((μ i : ℂ) - (lam : ℂ)) ≠ 0 := by
          intro hsub
          exact hi (Complex.ofReal_injective (sub_eq_zero.mp hsub))
        exact (mul_eq_zero.mp hcoeff).resolve_left hne
      · intro j _ hji
        rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    · intro hzero
      change T v = 0
      rw [hHv]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hEq : μ i = lam
      · simp [hEq]
      · simp [hzero i hEq]
  have hspan : K = Submodule.span ℂ (Set.range fun i : S => b i.1) := by
    apply le_antisymm
    · intro v hv
      have hrepr : v = ∑ i ∈ S, ⟪b i, v⟫_ℂ • b i := by
        conv_lhs => rw [← b.sum_repr' v]
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS => ?_
        have hne : μ i ≠ lam := by
          simpa [S] using hiS
        simp [(hmem v).mp hv i hne]
      rw [hrepr]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨i, hi⟩, rfl⟩
      rw [SetLike.mem_coe, hmem]
      intro j hj
      have hne : j ≠ i := fun h => hj (h ▸ (Finset.mem_filter.mp hi).2)
      exact b.orthonormal.2 hne
  have hlin : LinearIndependent ℂ (fun i : S => b i.1) :=
    b.toBasis.linearIndependent.comp (fun i : S => i.1) Subtype.val_injective
  change Module.finrank ℂ K = S.card
  rw [hspan, finrank_span_eq_card hlin, Fintype.card_coe]

/-- **Basis-independence of `countEigenvaluesGe`**: for any orthonormal eigenbasis `(b, μ)` of a
Hermitian operator `H`, `countEigenvaluesGe H hH a` equals the number of basis indices `i` with
`a ≤ μ i`. -/
theorem countEigenvaluesGe_eq_card_eigenbasis {ι : Type*} [Fintype ι]
    (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    (b : OrthonormalBasis ι ℂ E) (μ : ι → ℝ)
    (hb : ∀ i, H (b i) = (μ i : ℂ) • b i) (a : ℝ) :
    countEigenvaluesGe H hH a = (Finset.univ.filter fun i => a ≤ μ i).card := by
  classical
  have hmult (lam : ℝ) :
      (Finset.univ.filter fun i : Fin (Module.finrank ℂ E) =>
          hH.eigenvalues rfl i = lam).card =
        (Finset.univ.filter fun j : ι => μ j = lam).card := by
    rw [← finrank_ker_sub_smul_eq_card H (hH.eigenvectorBasis rfl) (hH.eigenvalues rfl)
        (fun i => hH.apply_eigenvectorBasis rfl i) lam,
      finrank_ker_sub_smul_eq_card H b μ hb lam]
  set vals : Finset ℝ :=
    ((Finset.univ.image (hH.eigenvalues rfl)) ∪ (Finset.univ.image μ)).filter fun lam => a ≤ lam
  have hL : (Finset.univ.filter fun i : Fin (Module.finrank ℂ E) =>
        a ≤ hH.eigenvalues rfl i).card =
      ∑ lam ∈ vals, (Finset.univ.filter fun i : Fin (Module.finrank ℂ E) =>
        hH.eigenvalues rfl i = lam).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, vals,
        Finset.mem_union, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨hH.eigenvalues rfl i, ⟨Or.inl ⟨i, rfl⟩, hi⟩, rfl⟩
      · rintro ⟨lam, ⟨_, hlam⟩, rfl⟩
        exact hlam
    · intro x _ y _ hxy
      exact Finset.disjoint_left.2 fun i hix hiy =>
        hxy ((Finset.mem_filter.mp hix).2.symm.trans (Finset.mem_filter.mp hiy).2)
  have hR : (Finset.univ.filter fun j : ι => a ≤ μ j).card =
      ∑ lam ∈ vals, (Finset.univ.filter fun j : ι => μ j = lam).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, vals,
        Finset.mem_union, Finset.mem_image]
      constructor
      · intro hj
        exact ⟨μ j, ⟨Or.inr ⟨j, rfl⟩, hj⟩, rfl⟩
      · rintro ⟨lam, ⟨_, hlam⟩, rfl⟩
        exact hlam
    · intro x _ y _ hxy
      exact Finset.disjoint_left.2 fun j hjx hjy =>
        hxy ((Finset.mem_filter.mp hjx).2.symm.trans (Finset.mem_filter.mp hjy).2)
  rw [countEigenvaluesGe_eq_card, hL, hR]
  exact Finset.sum_congr rfl fun lam _ => hmult lam

/-- **Unitary invariance of `countEigenvaluesGe`**: conjugating by a linear isometry equivalence
preserves `N_{≥ a}`. -/
theorem countEigenvaluesGe_conj_linearIsometryEquiv (U : E ≃ₗᵢ[ℂ] F)
    (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    (hconj : (U.toLinearMap ∘ₗ H ∘ₗ U.symm.toLinearMap).IsSymmetric) (a : ℝ) :
    countEigenvaluesGe (U.toLinearMap ∘ₗ H ∘ₗ U.symm.toLinearMap) hconj a =
      countEigenvaluesGe H hH a := by
  let b := (hH.eigenvectorBasis rfl).map U
  rw [countEigenvaluesGe_eq_card_eigenbasis _ hconj b (hH.eigenvalues rfl) (fun i => ?_) a,
    countEigenvaluesGe_eq_card]
  change U (H (U.symm (U (hH.eigenvectorBasis rfl i)))) =
    (hH.eigenvalues rfl i : ℂ) • U (hH.eigenvectorBasis rfl i)
  rw [U.symm_apply_apply, hH.apply_eigenvectorBasis, map_smul]
  rfl

/-- **Affine shift of `countEigenvaluesGe`**: for `α > 0` and any `β : ℝ`,
`N_{≥ t}(α H + β I) = N_{≥ (t - β) / α}(H)`. -/
theorem countEigenvaluesGe_affine (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric)
    {α : ℝ} (hα : 0 < α) (β t : ℝ)
    (haff : ((α : ℂ) • H + (β : ℂ) • LinearMap.id).IsSymmetric) :
    countEigenvaluesGe ((α : ℂ) • H + (β : ℂ) • LinearMap.id) haff t =
      countEigenvaluesGe H hH ((t - β) / α) := by
  rw [countEigenvaluesGe_eq_card_eigenbasis _ haff (hH.eigenvectorBasis rfl)
    (fun i => α * hH.eigenvalues rfl i + β) (fun i => ?_) t, countEigenvaluesGe_eq_card]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [div_le_iff₀ hα]
      linarith
    · intro h
      rw [div_le_iff₀ hα] at h
      linarith
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hH.apply_eigenvectorBasis, smul_smul, Complex.ofReal_add, Complex.ofReal_mul, add_smul]
    rfl

/-- **Eigenbasis functional transformation**: if `H'` has the same eigenvectors as `H` with
eigenvalues `f (λ_i)`, then `N_{≥ a}(H')` counts the eigenvalues of `H` with `a ≤ f (λ_i)`. -/
theorem countEigenvaluesGe_of_same_eigenbasis (H H' : E →ₗ[ℂ] E)
    (hH : H.IsSymmetric) (hH' : H'.IsSymmetric) (f : ℝ → ℝ)
    (hmap : ∀ i, H' (hH.eigenvectorBasis rfl i) =
      (f (hH.eigenvalues rfl i) : ℂ) • hH.eigenvectorBasis rfl i) (a : ℝ) :
    countEigenvaluesGe H' hH' a =
      (Finset.univ.filter fun i : Fin (Module.finrank ℂ E) =>
        a ≤ f (hH.eigenvalues rfl i)).card :=
  countEigenvaluesGe_eq_card_eigenbasis H' hH' (hH.eigenvectorBasis rfl)
    (fun i => f (hH.eigenvalues rfl i)) hmap a

/-- **Trace of an operator sharing an eigenbasis with `H`**. -/
theorem re_trace_of_same_eigenbasis (H H' : E →ₗ[ℂ] E)
    (hH : H.IsSymmetric) (f : ℝ → ℝ)
    (hmap : ∀ i, H' (hH.eigenvectorBasis rfl i) =
      (f (hH.eigenvalues rfl i) : ℂ) • hH.eigenvectorBasis rfl i) :
    RCLike.re (LinearMap.trace ℂ E H') = ∑ i, f (hH.eigenvalues rfl i) := by
  rw [LinearMap.trace_eq_sum_inner _ (hH.eigenvectorBasis rfl)]
  simp only [hmap, inner_smul_right, inner_self_eq_norm_sq_to_K, OrthonormalBasis.norm_eq_one,
    RCLike.ofReal_one, one_pow, mul_one, map_sum, RCLike.re_to_complex, Complex.ofReal_re]

/-- **Spectral operator-norm characterization for positive operators**:
for `H ≥ 0`, `‖H‖ ≤ s` iff `Re ⟪ψ, H ψ⟫ ≤ s` for all unit vectors `ψ`. -/
theorem opNorm_le_iff_of_isPositive {H : E →ₗ[ℂ] E} (hH : H.IsPositive) (s : ℝ)
    (hs : 0 ≤ s) :
    ‖H.toContinuousLinearMap‖ ≤ s ↔ ∀ ψ : E, ‖ψ‖ = 1 → RCLike.re ⟪ψ, H ψ⟫_ℂ ≤ s := by
  have hS := hH.isSymmetric
  constructor
  · intro hnorm ψ hψ
    have h1 : ‖⟪ψ, H ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖H ψ‖ := norm_inner_le_norm ψ (H ψ)
    have h2 : ‖H ψ‖ ≤ ‖H.toContinuousLinearMap‖ * ‖ψ‖ :=
      H.toContinuousLinearMap.le_opNorm ψ
    have hre : RCLike.re ⟪ψ, H ψ⟫_ℂ ≤ ‖⟪ψ, H ψ⟫_ℂ‖ := RCLike.re_le_norm _
    rw [hψ, one_mul] at h1
    rw [hψ, mul_one] at h2
    exact hre.trans (h1.trans (h2.trans hnorm))
  · intro hquad
    refine ContinuousLinearMap.opNorm_le_bound _ hs fun ψ => ?_
    have heig (i : Fin (Module.finrank ℂ E)) : hS.eigenvalues rfl i ≤ s := by
      rw [hS.eigenvalues_eq_re_inner rfl i]
      exact hquad _ ((hS.eigenvectorBasis rfl).norm_eq_one i)
    have hHsq : ‖H ψ‖ ^ 2 =
        ∑ i, (hS.eigenvalues rfl i) ^ 2 * ‖⟪hS.eigenvectorBasis rfl i, ψ⟫_ℂ‖ ^ 2 := by
      have hrepr : H ψ = ∑ i, ((hS.eigenvalues rfl i : ℂ) *
          ⟪hS.eigenvectorBasis rfl i, ψ⟫_ℂ) • hS.eigenvectorBasis rfl i := by
        conv_lhs => rw [← (hS.eigenvectorBasis rfl).sum_repr' ψ]
        simp only [map_sum, map_smul, hS.apply_eigenvectorBasis, smul_smul, mul_comm]
        rfl
      rw [← (hS.eigenvectorBasis rfl).sum_sq_norm_inner_right (H ψ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrepr, inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K,
          (hS.eigenvectorBasis rfl).norm_eq_one i, RCLike.ofReal_one, one_pow, mul_one,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      · intro j _ hji
        rw [inner_smul_right, (hS.eigenvectorBasis rfl).orthonormal.2 hji.symm, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hle : ‖H ψ‖ ^ 2 ≤ (s * ‖ψ‖) ^ 2 := by
      rw [hHsq, mul_pow]
      calc ∑ i, (hS.eigenvalues rfl i) ^ 2 * ‖⟪hS.eigenvectorBasis rfl i, ψ⟫_ℂ‖ ^ 2
          ≤ ∑ i, s ^ 2 * ‖⟪hS.eigenvectorBasis rfl i, ψ⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hnn := hH.nonneg_eigenvalues rfl i
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ hnn (heig i) 2) (sq_nonneg _)
        _ = s ^ 2 * ‖ψ‖ ^ 2 := by
            rw [← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_right]
    change ‖H ψ‖ ≤ s * ‖ψ‖
    nlinarith [norm_nonneg (H ψ), mul_nonneg hs (norm_nonneg ψ)]

/-- For a positive operator `H ≥ 0` on a nontrivial finite-dimensional space, `c ≤ ‖H‖` iff there
exists a unit vector `ψ` with `c ≤ Re ⟪ψ, H ψ⟫`. -/
theorem le_opNorm_iff_of_isPositive [Nontrivial E] {H : E →ₗ[ℂ] E} (hH : H.IsPositive)
    (c : ℝ) :
    c ≤ ‖H.toContinuousLinearMap‖ ↔ ∃ ψ : E, ‖ψ‖ = 1 ∧ c ≤ RCLike.re ⟪ψ, H ψ⟫_ℂ := by
  have hS := hH.isSymmetric
  have hpos_rank : 0 < Module.finrank ℂ E := Module.finrank_pos
  have : Nonempty (Fin (Module.finrank ℂ E)) := Fin.pos_iff_nonempty.mp hpos_rank
  constructor
  · intro hcnorm
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_max_image Finset.univ (hS.eigenvalues rfl) Finset.univ_nonempty
    refine ⟨hS.eigenvectorBasis rfl i, (hS.eigenvectorBasis rfl).norm_eq_one i, ?_⟩
    rw [← hS.eigenvalues_eq_re_inner rfl i]
    have hnorm_le : ‖H.toContinuousLinearMap‖ ≤ hS.eigenvalues rfl i := by
      rw [opNorm_le_iff_of_isPositive hH _ (hH.nonneg_eigenvalues rfl i)]
      intro ψ hψ
      rw [hS.re_inner_apply_eq_sum rfl]
      calc ∑ k, hS.eigenvalues rfl k * ‖⟪hS.eigenvectorBasis rfl k, ψ⟫_ℂ‖ ^ 2
          ≤ ∑ k, hS.eigenvalues rfl i * ‖⟪hS.eigenvectorBasis rfl k, ψ⟫_ℂ‖ ^ 2 :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (hi k (Finset.mem_univ k)) (sq_nonneg _)
        _ = hS.eigenvalues rfl i := by
            rw [← Finset.mul_sum, OrthonormalBasis.sum_sq_norm_inner_right, hψ, one_pow, mul_one]
    exact hcnorm.trans hnorm_le
  · rintro ⟨ψ, hψ, hquad⟩
    have h1 : ‖⟪ψ, H ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖H ψ‖ := norm_inner_le_norm ψ (H ψ)
    have h2 : ‖H ψ‖ ≤ ‖H.toContinuousLinearMap‖ * ‖ψ‖ :=
      H.toContinuousLinearMap.le_opNorm ψ
    have hre : RCLike.re ⟪ψ, H ψ⟫_ℂ ≤ ‖⟪ψ, H ψ⟫_ℂ‖ := RCLike.re_le_norm _
    rw [hψ, one_mul] at h1
    rw [hψ, mul_one] at h2
    exact hquad.trans (hre.trans (h1.trans h2))

/-- **Definition 1 (`def:QMA`) equivalence**: `PromiseQMAOp c s enc` (defined via operator norms
`‖𝒱_x‖`) coincides with `HasInversePolyGap c s ∧ Q ∈ PromiseQMA c s enc`. -/
theorem mem_PromiseQMAOp_iff_mem_PromiseQMA {α : Type} {c s : ℕ → ℚ} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseQMAOp c s enc ↔
      HasInversePolyGap c s ∧
        Q ∈ PromiseQMA (fun n => (c n : ℝ)) (fun n => (s n : ℝ)) enc := by
  rw [mem_PromiseQMAOp]
  constructor
  · rintro ⟨hgap, V, hV⟩
    refine ⟨hgap, V, fun a => ⟨fun ha => ?_, fun ha ψ hψ => ?_⟩⟩
    · have hnorm := (hV a).1 ha
      have hpos := V.isPositive_acceptOp (enc a)
      obtain ⟨ψ, hψ, hq⟩ := (le_opNorm_iff_of_isPositive hpos _).mp hnorm
      exact ⟨ψ, hψ, by rwa [V.re_inner_acceptOp] at hq⟩
    · have hnorm := (hV a).2 ha
      have hpos := V.isPositive_acceptOp (enc a)
      have hs : (0 : ℝ) ≤ (s (enc a).length : ℝ) := by exact_mod_cast hgap.nonneg_s _
      have hq := (opNorm_le_iff_of_isPositive hpos _ hs).mp hnorm ψ hψ
      rwa [V.re_inner_acceptOp] at hq
  · rintro ⟨hgap, V, hV⟩
    refine ⟨hgap, V, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · have hpos := V.isPositive_acceptOp (enc a)
      rw [le_opNorm_iff_of_isPositive hpos]
      obtain ⟨ψ, hψ, hq⟩ := (hV a).1 ha
      exact ⟨ψ, hψ, by rwa [V.re_inner_acceptOp]⟩
    · have hpos := V.isPositive_acceptOp (enc a)
      have hs : (0 : ℝ) ≤ (s (enc a).length : ℝ) := by exact_mod_cast hgap.nonneg_s _
      rw [opNorm_le_iff_of_isPositive hpos _ hs]
      intro ψ hψ
      rw [V.re_inner_acceptOp]
      exact (hV a).2 ha ψ hψ

/-- **Lower trace bound**: for positive `H ≥ 0` and any `c : ℝ`,
`c * N_{≥ c}(H) ≤ Re(Tr H)`. -/
theorem mul_countEigenvaluesGe_le_re_trace {H : E →ₗ[ℂ] E} (hH : H.IsPositive) (c : ℝ) :
    c * (countEigenvaluesGe H hH.isSymmetric c : ℝ) ≤ RCLike.re (LinearMap.trace ℂ E H) := by
  have hS := hH.isSymmetric
  have htr : RCLike.re (LinearMap.trace ℂ E H) = ∑ i, hS.eigenvalues rfl i := by
    simpa using hS.re_trace_pow_eq_sum_eigenvalues rfl 1
  rw [htr, countEigenvaluesGe_eq_card]
  set S := Finset.univ.filter fun i : Fin (Module.finrank ℂ E) => c ≤ hS.eigenvalues rfl i
  calc c * (S.card : ℝ)
      = ∑ _i ∈ S, c := by simp [mul_comm]
    _ ≤ ∑ i ∈ S, hS.eigenvalues rfl i :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin (Module.finrank ℂ E), hS.eigenvalues rfl i :=
        Finset.sum_le_univ_sum_of_nonneg fun i => hH.nonneg_eigenvalues rfl i

/-- **Upper trace bound**: for `0 ≤ H ≤ I` and `0 ≤ s`,
`Re(Tr H) ≤ N_{≥ s}(H) + s * dim E`. -/
theorem re_trace_le_countEigenvaluesGe_add {H : E →ₗ[ℂ] E} (hH : H.IsPositive)
    (hle1 : ∀ ψ : E, ‖ψ‖ = 1 → RCLike.re ⟪ψ, H ψ⟫_ℂ ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    RCLike.re (LinearMap.trace ℂ E H) ≤
      (countEigenvaluesGe H hH.isSymmetric s : ℝ) + s * (Module.finrank ℂ E : ℝ) := by
  have hS := hH.isSymmetric
  have htr : RCLike.re (LinearMap.trace ℂ E H) = ∑ i, hS.eigenvalues rfl i := by
    simpa using hS.re_trace_pow_eq_sum_eigenvalues rfl 1
  rw [htr, countEigenvaluesGe_eq_card]
  set S := Finset.univ.filter fun i : Fin (Module.finrank ℂ E) => s ≤ hS.eigenvalues rfl i
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : Fin (Module.finrank ℂ E) => s ≤ hS.eigenvalues rfl i)
    (f := fun i => hS.eigenvalues rfl i)
  rw [← hsplit]
  have h1 : ∑ i ∈ S, hS.eigenvalues rfl i ≤ (S.card : ℝ) := by
    calc ∑ i ∈ S, hS.eigenvalues rfl i
        ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            rw [hS.eigenvalues_eq_re_inner rfl i]
            exact hle1 _ ((hS.eigenvectorBasis rfl).norm_eq_one i)
      _ = (S.card : ℝ) := by simp
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ s ≤ hS.eigenvalues rfl i),
        hS.eigenvalues rfl i ≤ s * (Module.finrank ℂ E : ℝ) := by
    calc ∑ i ∈ Finset.univ.filter (fun i => ¬ s ≤ hS.eigenvalues rfl i), hS.eigenvalues rfl i
        ≤ ∑ _i ∈ Finset.univ.filter (fun i => ¬ s ≤ hS.eigenvalues rfl i), s :=
          Finset.sum_le_sum fun i hi => le_of_lt (not_le.mp (Finset.mem_filter.mp hi).2)
      _ = ((Finset.univ.filter (fun i => ¬ s ≤ hS.eigenvalues rfl i)).card : ℝ) * s := by simp
      _ ≤ (Module.finrank ℂ E : ℝ) * s := by
          gcongr
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      _ = s * (Module.finrank ℂ E : ℝ) := mul_comm _ _
  linarith

/-- **Trace sandwich (`main.tex`, Eq. (274) and Eq. (359))**: if `0 ≤ H ≤ I` and `0 ≤ c̃ ≤ 1`,
`0 ≤ s̃`, then
`N_{≥ c̃}(H) - (1 - c̃) * dim E ≤ Re(Tr H) ≤ N_{≥ s̃}(H) + s̃ * dim E`. -/
theorem trace_sandwich_of_bounds {H : E →ₗ[ℂ] E} (hH : H.IsPositive)
    (hle1 : ∀ ψ : E, ‖ψ‖ = 1 → RCLike.re ⟪ψ, H ψ⟫_ℂ ≤ 1)
    {c' s' : ℝ} (hc'1 : c' ≤ 1) (hs'0 : 0 ≤ s') :
    (countEigenvaluesGe H hH.isSymmetric c' : ℝ) - (1 - c') * (Module.finrank ℂ E : ℝ) ≤
        RCLike.re (LinearMap.trace ℂ E H) ∧
      RCLike.re (LinearMap.trace ℂ E H) ≤
        (countEigenvaluesGe H hH.isSymmetric s' : ℝ) + s' * (Module.finrank ℂ E : ℝ) := by
  refine ⟨?_, re_trace_le_countEigenvaluesGe_add hH hle1 hs'0⟩
  have hlow := mul_countEigenvaluesGe_le_re_trace hH c'
  have hcard : (countEigenvaluesGe H hH.isSymmetric c' : ℝ) ≤ Module.finrank ℂ E := by
    exact_mod_cast countEigenvaluesGe_le_finrank H hH.isSymmetric c'
  nlinarith

/-- If `N₁ ≤ N₂` are naturals, `1/2 ≤ δ`, and `N₁ - δ ≤ est ≤ N₂ + δ`, then there exists
`y ∈ Set.Icc N₁ N₂` with `|est - y| ≤ δ`. -/
theorem exists_mem_Icc_abs_sub_le {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) {est δ : ℝ}
    (hδ : (1 / 2 : ℝ) ≤ δ) (hlo : (N₁ : ℝ) - δ ≤ est) (hhi : est ≤ (N₂ : ℝ) + δ) :
    ∃ y ∈ Set.Icc N₁ N₂, |est - (y : ℝ)| ≤ δ := by
  by_cases h1 : est < (N₁ : ℝ)
  · refine ⟨N₁, ⟨le_rfl, hN⟩, ?_⟩
    rw [abs_of_neg (by linarith)]
    linarith
  by_cases h2 : (N₂ : ℝ) < est
  · refine ⟨N₂, ⟨hN, le_rfl⟩, ?_⟩
    rw [abs_of_pos (by linarith)]
    linarith
  push Not at h1 h2
  set y : ℕ := ⌊est + 1 / 2⌋₊
  have hy_nonneg : 0 ≤ est + 1 / 2 := by linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)]
  have hy_le : (y : ℝ) ≤ est + 1 / 2 := Nat.floor_le hy_nonneg
  have hy_lt : est + 1 / 2 < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN1y : N₁ ≤ y := Nat.le_floor (by linarith)
  have hyN2 : y ≤ N₂ := by
    have hltR : (y : ℝ) < (N₂ : ℝ) + 1 := by linarith
    have hltN : y < N₂ + 1 := by exact_mod_cast hltR
    omega
  refine ⟨y, ⟨hN1y, hyN2⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- If `N₁ ≤ N₂` are naturals, `δ < 1/2`, and `N₁ - δ ≤ est ≤ N₂ + δ`, then the rounded integer
`⌊est + 1/2⌋₊` lies directly inside `Set.Icc N₁ N₂` (achieving exact zero error). -/
theorem floor_add_half_mem_Icc {N₁ N₂ : ℕ} {est δ : ℝ}
    (hδ : δ < 1 / 2) (hlo : (N₁ : ℝ) - δ ≤ est) (hhi : est ≤ (N₂ : ℝ) + δ) :
    ⌊est + 1 / 2⌋₊ ∈ Set.Icc N₁ N₂ := by
  have hy_nonneg : 0 ≤ est + 1 / 2 := by linarith [(Nat.cast_nonneg N₁ : (0 : ℝ) ≤ N₁)]
  have h1 : N₁ ≤ ⌊est + 1 / 2⌋₊ := Nat.le_floor (by linarith)
  have h2 : ⌊est + 1 / 2⌋₊ ≤ N₂ := by
    have hlt : (⌊est + 1 / 2⌋₊ : ℝ) < (N₂ : ℝ) + 1 := by
      have := Nat.floor_le hy_nonneg
      linarith
    have hltN : ⌊est + 1 / 2⌋₊ < N₂ + 1 := by exact_mod_cast hlt
    omega
  exact ⟨h1, h2⟩

/-- **Summation-by-parts algebraic identity (`main.tex`, Eq. (310)–(311))**: for `M ≥ 1` and
`Δ i = ((M - i : ℕ) : ℝ) / M + 1 / (2 * M)`, if `f 0 = 0`, then
`∑_{i=1}^M Δ i * (f i - f (i - 1)) = (1 / (2 * M)) * f M + (1 / M) * ∑_{i=1}^{M-1} f i`. -/
theorem telescoping_delta_sum {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) (hf0 : f 0 = 0) :
    (∑ i ∈ Finset.Icc 1 M,
      ((((M - i : ℕ) : ℝ) / (M : ℝ) + 1 / (2 * (M : ℝ))) * (f i - f (i - 1)))) =
      (1 / (2 * (M : ℝ))) * f M + (1 / (M : ℝ)) * (∑ i ∈ Finset.Icc 1 (M - 1), f i) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have haux : ∀ k ≤ M,
      (∑ i ∈ Finset.range k,
        ((((M - (i + 1) : ℕ) : ℝ) / (M : ℝ) + 1 / (2 * (M : ℝ))) * (f (i + 1) - f i))) =
      ((((M - k : ℕ) : ℝ) / (M : ℝ) + 1 / (2 * (M : ℝ))) * f k) +
        (1 / (M : ℝ)) * (∑ i ∈ Finset.range k, f i) := by
    intro k hk
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      have hsub : ((M - k : ℕ) : ℝ) = ((M - (k + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : M - k = M - (k + 1) + 1)
      rw [hsub]
      field_simp [hMne]
      ring
  have hL : (∑ i ∈ Finset.Icc 1 M,
        ((((M - i : ℕ) : ℝ) / (M : ℝ) + 1 / (2 * (M : ℝ))) * (f i - f (i - 1)))) =
      (∑ i ∈ Finset.range M,
        ((((M - (i + 1) : ℕ) : ℝ) / (M : ℝ) + 1 / (2 * (M : ℝ))) * (f (i + 1) - f i))) := by
    refine Finset.sum_nbij' (fun i => i - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; omega
    · intro i hi; simp only [Finset.mem_Icc] at hi; omega
    · intro i _; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have : i - 1 + 1 = i := by omega
      simp [this]
  have hR : (∑ i ∈ Finset.range M, f i) = ∑ i ∈ Finset.Icc 1 (M - 1), f i := by
    cases M with
    | zero => omega
    | succ m =>
      rw [Finset.sum_range_succ', hf0, add_zero]
      refine Finset.sum_nbij' (fun i => i + 1) (fun i => i - 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      · intro i _; omega
      · intro i hi; simp only [Finset.mem_Icc] at hi; omega
      · intro i _; rfl
  rw [hL, haux M le_rfl, hR, Nat.sub_self, Nat.cast_zero, zero_div, zero_add]

/-- Single-eigenvalue midpoint Riemann sum approximation on `[0, 1]`:
`|(1 / (2M)) + (1 / M) * #{i ∈ [1..M-1] | (M - i) / M ≤ λ} - λ| ≤ 1 / (2M)`. -/
private theorem single_eigenvalue_midpoint_approx {M : ℕ} (hM : 1 ≤ M) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    |(1 / (2 * (M : ℝ))) +
        (1 / (M : ℝ)) *
          ((Finset.Icc 1 (M - 1)).filter fun i => ((M - i : ℕ) : ℝ) / (M : ℝ) ≤ lam).card -
        lam| ≤ 1 / (2 * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  set k : ℕ := ((Finset.Icc 1 (M - 1)).filter fun i => ((M - i : ℕ) : ℝ) / (M : ℝ) ≤ lam).card
  have hk_eq : k = ((Finset.Icc 1 (M - 1)).filter fun j : ℕ => (j : ℝ) ≤ lam * (M : ℝ)).card := by
    refine Finset.card_nbij' (fun i => M - i) (fun j => M - j) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      exact ⟨⟨by omega, by omega⟩, (div_le_iff₀ hMpos).mp hi.2⟩
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hsub : M - (M - j) = j := by omega
      rw [hsub, div_le_iff₀ hMpos]
      exact hj.2
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi
      dsimp only; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hj
      dsimp only; omega
  set m : ℕ := min (M - 1) ⌊lam * (M : ℝ)⌋₊
  have hfilt : ((Finset.Icc 1 (M - 1)).filter fun j : ℕ => (j : ℝ) ≤ lam * (M : ℝ)) =
      Finset.Icc 1 m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, m, le_min_iff]
    constructor
    · rintro ⟨⟨h1j, hjM⟩, hjlam⟩
      exact ⟨h1j, hjM, Nat.le_floor hjlam⟩
    · rintro ⟨h1j, hjM, hjfl⟩
      exact ⟨⟨h1j, hjM⟩, (Nat.cast_le.mpr hjfl).trans (Nat.floor_le (by positivity))⟩
  have hkm : k = m := by
    rw [hk_eq, hfilt, Nat.card_Icc]
    omega
  rw [hkm]
  have hlo : (m : ℝ) ≤ lam * (M : ℝ) := by
    have : m ≤ ⌊lam * (M : ℝ)⌋₊ := min_le_right _ _
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  have hhi : lam * (M : ℝ) ≤ (m : ℝ) + 1 := by
    by_cases hlt : ⌊lam * (M : ℝ)⌋₊ ≤ M - 1
    · have hm : m = ⌊lam * (M : ℝ)⌋₊ := min_eq_right hlt
      rw [hm]
      exact (Nat.lt_floor_add_one _).le
    · have hm : m = M - 1 := min_eq_left (by omega)
      rw [hm]
      have hsub : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by
        exact_mod_cast (by omega : M - 1 + 1 = M)
      rw [hsub]
      nlinarith
  rw [abs_le]
  constructor
  · have : (2 * (M : ℝ)) *
        ((1 / (2 * (M : ℝ)) + 1 / (M : ℝ) * (m : ℝ) - lam) - (-(1 / (2 * (M : ℝ))))) =
        2 * ((m : ℝ) + 1 - lam * (M : ℝ)) := by
      field_simp [hMne]; ring
    nlinarith
  · have : (2 * (M : ℝ)) *
        (1 / (2 * (M : ℝ)) - (1 / (2 * (M : ℝ)) + 1 / (M : ℝ) * (m : ℝ) - lam)) =
        2 * (lam * (M : ℝ) - (m : ℝ)) := by
      field_simp [hMne]; ring
    nlinarith

/-- **Telescoping trace estimator error bound (`main.tex`, Eq. (308)–(332) and Eq. (450)–(474))**:
for `0 ≤ H ≤ I`, `M ≥ 1`, thresholds `c_i = (M - i) / M` and `s_i = c_i - 1 / (4M)`, and oracle
estimates `n_hat i` within `eps * dim E` of `[N_{≥ c_i}(H), N_{≥ s_i}(H)]` for `1 ≤ i ≤ M - 1`,
the telescoping estimator `est = (1 / (2M)) * dim E + (1 / M) * ∑_{i=1}^{M-1} n_hat i` satisfies
`|est - Re(Tr H)| ≤ dim E / (2M) + dim E / M + eps * dim E`. -/
theorem telescoping_trace_approx_bound {H : E →ₗ[ℂ] E} (hH : H.IsPositive)
    (hle1 : ∀ ψ : E, ‖ψ‖ = 1 → RCLike.re ⟪ψ, H ψ⟫_ℂ ≤ 1)
    {M : ℕ} (hM : 1 ≤ M) {eps : ℝ} (heps : 0 ≤ eps)
    (n_hat : ℕ → ℝ)
    (happrox : ∀ i ∈ Finset.Icc 1 (M - 1),
      ∃ y : ℕ,
        countEigenvaluesGe H hH.isSymmetric (((M - i : ℕ) : ℝ) / (M : ℝ)) ≤ y ∧
        y ≤ countEigenvaluesGe H hH.isSymmetric
              (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ))) ∧
        |n_hat i - (y : ℝ)| ≤ eps * (Module.finrank ℂ E : ℝ)) :
    |(1 / (2 * (M : ℝ))) * (Module.finrank ℂ E : ℝ) +
        (1 / (M : ℝ)) * (∑ i ∈ Finset.Icc 1 (M - 1), n_hat i) -
        RCLike.re (LinearMap.trace ℂ E H)| ≤
      (Module.finrank ℂ E : ℝ) / (2 * (M : ℝ)) +
        (Module.finrank ℂ E : ℝ) / (M : ℝ) + eps * (Module.finrank ℂ E : ℝ) := by
  have hS := hH.isSymmetric
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set d : ℕ := Module.finrank ℂ E
  classical
  let y_fn (i : ℕ) : ℕ :=
    if hi : i ∈ Finset.Icc 1 (M - 1) then (happrox i hi).choose else 0
  set c_i : ℕ → ℝ := fun i => ((M - i : ℕ) : ℝ) / (M : ℝ)
  set s_i : ℕ → ℝ := fun i => c_i i - 1 / (4 * (M : ℝ))
  have hy_spec (i : ℕ) (hi : i ∈ Finset.Icc 1 (M - 1)) :
      countEigenvaluesGe H hS (c_i i) ≤ y_fn i ∧
      y_fn i ≤ countEigenvaluesGe H hS (s_i i) ∧
      |n_hat i - (y_fn i : ℝ)| ≤ eps * (d : ℝ) := by
    simp only [y_fn, dite_eq_left hi]
    exact (happrox i hi).choose_spec
  set R_est : ℝ := (1 / (2 * (M : ℝ))) * (d : ℝ) +
      (1 / (M : ℝ)) * (∑ i ∈ Finset.Icc 1 (M - 1), (countEigenvaluesGe H hS (c_i i) : ℝ))
  set δ_sum : ℝ := (1 / (M : ℝ)) *
      (∑ i ∈ Finset.Icc 1 (M - 1), ((y_fn i : ℝ) - (countEigenvaluesGe H hS (c_i i) : ℝ)))
  set ε_sum : ℝ := (1 / (M : ℝ)) *
      (∑ i ∈ Finset.Icc 1 (M - 1), (n_hat i - (y_fn i : ℝ)))
  have hdecomp :
      (1 / (2 * (M : ℝ))) * (d : ℝ) + (1 / (M : ℝ)) * (∑ i ∈ Finset.Icc 1 (M - 1), n_hat i) -
        RCLike.re (LinearMap.trace ℂ E H) =
      (R_est - RCLike.re (LinearMap.trace ℂ E H)) + δ_sum + ε_sum := by
    dsimp only [R_est, δ_sum, ε_sum]
    have hsum : ∑ x ∈ Finset.Icc 1 (M - 1),
        ((countEigenvaluesGe H hS (c_i x) : ℝ) +
          ((y_fn x : ℝ) - (countEigenvaluesGe H hS (c_i x) : ℝ)) +
          (n_hat x - (y_fn x : ℝ))) =
        ∑ x ∈ Finset.Icc 1 (M - 1), n_hat x := by
      refine Finset.sum_congr rfl fun x _ => by ring
    have hmul :
        (1 / (M : ℝ)) * (∑ x ∈ Finset.Icc 1 (M - 1), (countEigenvaluesGe H hS (c_i x) : ℝ)) +
        (1 / (M : ℝ)) *
          (∑ x ∈ Finset.Icc 1 (M - 1), ((y_fn x : ℝ) - (countEigenvaluesGe H hS (c_i x) : ℝ))) +
        (1 / (M : ℝ)) * (∑ x ∈ Finset.Icc 1 (M - 1), (n_hat x - (y_fn x : ℝ))) =
        (1 / (M : ℝ)) * (∑ x ∈ Finset.Icc 1 (M - 1), n_hat x) := by
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, hsum]
    linarith
  have hB1 : |R_est - RCLike.re (LinearMap.trace ℂ E H)| ≤ (d : ℝ) / (2 * (M : ℝ)) := by
    have htr : RCLike.re (LinearMap.trace ℂ E H) = ∑ k : Fin d, hS.eigenvalues rfl k := by
      simpa [d] using hS.re_trace_pow_eq_sum_eigenvalues rfl 1
    have hswap : (∑ i ∈ Finset.Icc 1 (M - 1), (countEigenvaluesGe H hS (c_i i) : ℝ)) =
        ∑ k : Fin d, (((Finset.Icc 1 (M - 1)).filter fun i =>
          c_i i ≤ hS.eigenvalues rfl k).card : ℝ) := by
      simp_rw [countEigenvaluesGe_eq_card, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
    have hRest : R_est - RCLike.re (LinearMap.trace ℂ E H) =
        ∑ k : Fin d, ((1 / (2 * (M : ℝ))) + (1 / (M : ℝ)) *
          (((Finset.Icc 1 (M - 1)).filter fun i => c_i i ≤ hS.eigenvalues rfl k).card : ℝ) -
          hS.eigenvalues rfl k) := by
      rw [htr]
      dsimp only [R_est]
      rw [hswap, Finset.mul_sum,
        show (1 / (2 * (M : ℝ))) * (d : ℝ) = ∑ _k : Fin d, (1 / (2 * (M : ℝ))) by
          simp [mul_comm],
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [hRest]
    calc |∑ k : Fin d, ((1 / (2 * (M : ℝ))) + (1 / (M : ℝ)) *
            (((Finset.Icc 1 (M - 1)).filter fun i => c_i i ≤ hS.eigenvalues rfl k).card : ℝ) -
            hS.eigenvalues rfl k)|
        ≤ ∑ k : Fin d, |(1 / (2 * (M : ℝ))) + (1 / (M : ℝ)) *
            (((Finset.Icc 1 (M - 1)).filter fun i => c_i i ≤ hS.eigenvalues rfl k).card : ℝ) -
            hS.eigenvalues rfl k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, (1 / (2 * (M : ℝ))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h0 : 0 ≤ hS.eigenvalues rfl k := hH.nonneg_eigenvalues rfl k
          have h1 : hS.eigenvalues rfl k ≤ 1 := by
            rw [hS.eigenvalues_eq_re_inner rfl k]
            exact hle1 _ ((hS.eigenvectorBasis rfl).norm_eq_one k)
          exact single_eigenvalue_midpoint_approx hM h0 h1
      _ = (d : ℝ) / (2 * (M : ℝ)) := by simp [div_eq_mul_inv]
  have hB2 : |δ_sum| ≤ (d : ℝ) / (M : ℝ) := by
    have hnonneg : 0 ≤ δ_sum := by
      dsimp only [δ_sum]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi => ?_)
      have hlo := (hy_spec i hi).1
      exact sub_nonneg.mpr (by exact_mod_cast hlo)
    rw [abs_of_nonneg hnonneg]
    dsimp only [δ_sum]
    rw [one_div, ← div_eq_inv_mul]
    gcongr
    calc ∑ i ∈ Finset.Icc 1 (M - 1), ((y_fn i : ℝ) - (countEigenvaluesGe H hS (c_i i) : ℝ))
        ≤ ∑ i ∈ Finset.Icc 1 (M - 1),
            ((countEigenvaluesGe H hS (s_i i) : ℝ) - (countEigenvaluesGe H hS (c_i i) : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hhi := (hy_spec i hi).2.1
          have hhiR : (y_fn i : ℝ) ≤ (countEigenvaluesGe H hS (s_i i) : ℝ) := by
            exact_mod_cast hhi
          linarith
      _ = ∑ k : Fin d, (((Finset.Icc 1 (M - 1)).filter fun i =>
            s_i i ≤ hS.eigenvalues rfl k ∧ hS.eigenvalues rfl k < c_i i).card : ℝ) := by
          have hdiff (i : ℕ) :
              (countEigenvaluesGe H hS (s_i i) : ℝ) - (countEigenvaluesGe H hS (c_i i) : ℝ) =
                ((Finset.univ.filter fun k : Fin d =>
                  s_i i ≤ hS.eigenvalues rfl k ∧ hS.eigenvalues rfl k < c_i i).card : ℝ) := by
            rw [countEigenvaluesGe_eq_card, countEigenvaluesGe_eq_card]
            have hsub : (Finset.univ.filter fun k : Fin d => c_i i ≤ hS.eigenvalues rfl k) ⊆
                (Finset.univ.filter fun k : Fin d => s_i i ≤ hS.eigenvalues rfl k) := by
              intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, s_i] at hk ⊢
              linarith [show (0 : ℝ) < 1 / (4 * (M : ℝ)) by positivity]
            have hsdiff :
                (Finset.univ.filter fun k : Fin d => s_i i ≤ hS.eigenvalues rfl k) \
                  (Finset.univ.filter fun k : Fin d => c_i i ≤ hS.eigenvalues rfl k) =
                (Finset.univ.filter fun k : Fin d =>
                  s_i i ≤ hS.eigenvalues rfl k ∧ hS.eigenvalues rfl k < c_i i) := by
              ext k
              simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
            rw [← hsdiff, Finset.card_sdiff_of_subset hsub,
              Nat.cast_sub (Finset.card_le_card hsub)]
          simp_rw [hdiff, Finset.card_filter, Nat.cast_sum]
          rw [Finset.sum_comm]
      _ ≤ ∑ _k : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hcard1 : ((Finset.Icc 1 (M - 1)).filter fun i =>
              s_i i ≤ hS.eigenvalues rfl k ∧ hS.eigenvalues rfl k < c_i i).card ≤ 1 := by
            refine Finset.card_le_one.mpr fun i hi j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_Icc] at hi hj
            have hstep : ∀ a b : ℕ, 1 ≤ a → a ≤ M - 1 → 1 ≤ b → b ≤ M - 1 → a < b →
                s_i a ≤ hS.eigenvalues rfl k → hS.eigenvalues rfl k < c_i b → False := by
              intro a b _ _ _ hbM hab hsa hcb
              have hba : ((M - b : ℕ) : ℝ) + 1 ≤ ((M - a : ℕ) : ℝ) := by
                exact_mod_cast (by omega : M - b + 1 ≤ M - a)
              have h4 : (1 : ℝ) / (4 * (M : ℝ)) < 1 / (M : ℝ) := by
                rw [div_lt_div_iff₀ (by positivity) hMpos]
                linarith
              have hdiv : ((M - b : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) ≤
                  ((M - a : ℕ) : ℝ) / (M : ℝ) := by
                rw [← add_div]
                exact div_le_div_of_nonneg_right hba hMpos.le
              dsimp only [c_i, s_i] at hsa hcb
              linarith
            by_contra hij
            rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
            · exact hstep i j hi.1.1 hi.1.2 hj.1.1 hj.1.2 hlt hi.2.1 hj.2.2
            · exact hstep j i hj.1.1 hj.1.2 hi.1.1 hi.1.2 hgt hj.2.1 hi.2.2
          exact_mod_cast hcard1
      _ = (d : ℝ) := by simp
  have hB3 : |ε_sum| ≤ eps * (d : ℝ) := by
    dsimp only [ε_sum]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (M : ℝ))]
    calc (1 / (M : ℝ)) * |∑ i ∈ Finset.Icc 1 (M - 1), (n_hat i - (y_fn i : ℝ))|
        ≤ (1 / (M : ℝ)) * ∑ i ∈ Finset.Icc 1 (M - 1), |n_hat i - (y_fn i : ℝ)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (1 / (M : ℝ)) * ∑ _i ∈ Finset.Icc 1 (M - 1), (eps * (d : ℝ)) := by
          gcongr with i hi
          exact (hy_spec i hi).2.2
      _ = ((Finset.Icc 1 (M - 1)).card : ℝ) / (M : ℝ) * (eps * (d : ℝ)) := by
          simp [div_eq_mul_inv]
          ring
      _ ≤ 1 * (eps * (d : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one hMpos, Nat.card_Icc]
          exact_mod_cast (by omega : M - 1 + 1 - 1 ≤ M)
      _ = eps * (d : ℝ) := one_mul _
  rw [hdecomp]
  calc |(R_est - RCLike.re (LinearMap.trace ℂ E H)) + δ_sum + ε_sum|
      ≤ |(R_est - RCLike.re (LinearMap.trace ℂ E H)) + δ_sum| + |ε_sum| := abs_add_le _ _
    _ ≤ |R_est - RCLike.re (LinearMap.trace ℂ E H)| + |δ_sum| + |ε_sum| := by
        linarith [abs_add_le (R_est - RCLike.re (LinearMap.trace ℂ E H)) δ_sum]
    _ ≤ (d : ℝ) / (2 * (M : ℝ)) + (d : ℝ) / (M : ℝ) + eps * (d : ℝ) := by linarith

/-- Corollary (`main.tex`, Eq. (331) and Eq. (473)): when `eps ≤ 1 / M`, the telescoping error is
at most `(5 / 2) * dim E / M`. -/
theorem telescoping_trace_approx_bound_five_halves {H : E →ₗ[ℂ] E} (hH : H.IsPositive)
    (hle1 : ∀ ψ : E, ‖ψ‖ = 1 → RCLike.re ⟪ψ, H ψ⟫_ℂ ≤ 1)
    {M : ℕ} (hM : 1 ≤ M) {eps : ℝ} (heps0 : 0 ≤ eps) (heps : eps ≤ 1 / (M : ℝ))
    (n_hat : ℕ → ℝ)
    (happrox : ∀ i ∈ Finset.Icc 1 (M - 1),
      ∃ y : ℕ,
        countEigenvaluesGe H hH.isSymmetric (((M - i : ℕ) : ℝ) / (M : ℝ)) ≤ y ∧
        y ≤ countEigenvaluesGe H hH.isSymmetric
              (((M - i : ℕ) : ℝ) / (M : ℝ) - 1 / (4 * (M : ℝ))) ∧
        |n_hat i - (y : ℝ)| ≤ eps * (Module.finrank ℂ E : ℝ)) :
    |(1 / (2 * (M : ℝ))) * (Module.finrank ℂ E : ℝ) +
        (1 / (M : ℝ)) * (∑ i ∈ Finset.Icc 1 (M - 1), n_hat i) -
        RCLike.re (LinearMap.trace ℂ E H)| ≤
      (5 / 2 : ℝ) * (Module.finrank ℂ E : ℝ) / (M : ℝ) := by
  have h := telescoping_trace_approx_bound hH hle1 hM heps0 n_hat happrox
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have heps_mul : eps * (Module.finrank ℂ E : ℝ) ≤ (Module.finrank ℂ E : ℝ) / (M : ℝ) := by
    rw [div_eq_mul_inv, mul_comm (Module.finrank ℂ E : ℝ)]
    rw [one_div] at heps
    exact mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg _)
  have halg : (Module.finrank ℂ E : ℝ) / (2 * (M : ℝ)) +
      (Module.finrank ℂ E : ℝ) / (M : ℝ) + (Module.finrank ℂ E : ℝ) / (M : ℝ) =
      (5 / 2 : ℝ) * (Module.finrank ℂ E : ℝ) / (M : ℝ) := by
    field_simp [hMpos.ne']
    ring
  linarith

end SpectralCounting

/-! ### Tensor-with-identity multiplicity for `Qubits (w + l)` -/

section TensorMultiplicity

/-- Splitting a `(w + l)`-qubit basis string into its first `w` bits and last `l` bits. -/
@[expose] def splitBits (w l : ℕ) :
    (Fin (w + l) → Bool) ≃ (Fin w → Bool) × (Fin l → Bool) :=
  Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool) |>.trans
    (Equiv.sumArrowEquivProdArrow (Fin w) (Fin l) Bool)

theorem splitBits_fst_apply (w l : ℕ) (y : Fin (w + l) → Bool) (i : Fin w) :
    (splitBits w l y).1 i = y (Fin.castAdd l i) := by
  simp [splitBits, finSumFinEquiv_apply_left]

theorem splitBits_snd_apply (w l : ℕ) (y : Fin (w + l) → Bool) (j : Fin l) :
    (splitBits w l y).2 j = y (Fin.natAdd w j) := by
  simp [splitBits]

theorem splitBits_symm_natAdd (w l : ℕ) (u : Fin w → Bool) (z : Fin l → Bool) (j : Fin l) :
    (splitBits w l).symm (u, z) (Fin.natAdd w j) = z j := by
  simp [splitBits]

/-- **Tensor-with-identity eigenvalue counting** (`main.tex`, Theorem 2 proof, L342):
if `H'` on `Qubits (w + l)` acts as `H` on the first `w` qubits and identity on the last `l`
qubits, then `N_{≥ a}(H') = 2^l * N_{≥ a}(H)`. -/
theorem countEigenvaluesGe_tensor_id {w l : ℕ}
    (H : Qubits w →ₗ[ℂ] Qubits w) (hH : H.IsSymmetric)
    (H' : Qubits (w + l) →ₗ[ℂ] Qubits (w + l)) (hH' : H'.IsSymmetric)
    (hact : ∀ (u : Fin w → Bool) (v : Fin l → Bool),
      H' (ket ((splitBits w l).symm (u, v))) =
        ∑ u' : Fin w → Bool,
          (H (ket u)).ofLp u' • ket ((splitBits w l).symm (u', v)))
    (a : ℝ) :
    countEigenvaluesGe H' hH' a = 2 ^ l * countEigenvaluesGe H hH a := by
  let bH := hH.eigenvectorBasis rfl
  let N := Module.finrank ℂ (Qubits w)
  have hNpos : 0 < N := by
    simp [N, finrank_euclideanSpace]
  have : Nonempty (Fin N × (Fin l → Bool)) := ⟨⟨⟨0, hNpos⟩, fun _ => false⟩⟩
  let prodVec (p : Fin N × (Fin l → Bool)) : Qubits (w + l) :=
    ∑ u : Fin w → Bool, (bH p.1).ofLp u • ket ((splitBits w l).symm (u, p.2))
  have hprod_apply (p : Fin N × (Fin l → Bool)) (z : Fin (w + l) → Bool) :
      (prodVec p).ofLp z =
        if (splitBits w l z).2 = p.2 then (bH p.1).ofLp (splitBits w l z).1 else 0 := by
    simp only [prodVec, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      ket_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (splitBits w l z).1]
    · by_cases h2 : (splitBits w l z).2 = p.2
      · have hz : z = (splitBits w l).symm ((splitBits w l z).1, p.2) := by
          rw [← h2, Prod.mk.eta, Equiv.symm_apply_apply]
        rw [ite_eq_left hz, ite_eq_left h2, mul_one]
      · have hz : z ≠ (splitBits w l).symm ((splitBits w l z).1, p.2) := by
          intro h
          have h2' := congrArg (fun x => (splitBits w l x).2) h
          rw [Equiv.apply_symm_apply] at h2'
          exact h2 h2'
        rw [ite_eq_right hz, ite_eq_right h2, mul_zero]
    · intro u _ hu
      have hz : z ≠ (splitBits w l).symm (u, p.2) := by
        intro h
        have h1' := congrArg (fun x => (splitBits w l x).1) h
        rw [Equiv.apply_symm_apply] at h1'
        exact hu h1'.symm
      rw [ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hortho : Orthonormal ℂ prodVec := by
    rw [orthonormal_iff_ite]
    intro p q
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp_rw [Pi.star_apply, hprod_apply, Complex.star_def]
    by_cases hpq2 : p.2 = q.2
    · rw [← hpq2]
      have hsum : ∑ z : Fin (w + l) → Bool,
            (if (splitBits w l z).2 = p.2 then (bH q.1).ofLp (splitBits w l z).1 else 0) *
            starRingEnd ℂ (if (splitBits w l z).2 = p.2 then (bH p.1).ofLp (splitBits w l z).1
              else 0) =
          ∑ u : Fin w → Bool, (bH q.1).ofLp u * starRingEnd ℂ ((bH p.1).ofLp u) := by
        rw [← (splitBits w l).symm.sum_comp, Fintype.sum_prod_type]
        simp only [Equiv.apply_symm_apply]
        rw [Finset.sum_comm, Finset.sum_eq_single p.2]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hinner : ∑ u : Fin w → Bool, (bH q.1).ofLp u * starRingEnd ℂ ((bH p.1).ofLp u) =
          inner ℂ (bH p.1) (bH q.1) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp_rw [Pi.star_apply, Complex.star_def]
      rw [hinner, (orthonormal_iff_ite.mp bH.orthonormal) p.1 q.1]
      by_cases hpq1 : p.1 = q.1
      · have hpq : p = q := Prod.ext hpq1 hpq2
        simp [hpq]
      · have hpq : p ≠ q := fun h => hpq1 (congrArg Prod.fst h)
        simp [hpq1, hpq]
    · have hpq : p ≠ q := fun h => hpq2 (congrArg Prod.snd h)
      rw [ite_eq_right hpq]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : (splitBits w l z).2 = p.2
      · simp [hz, hpq2]
      · simp [hz]
  have hcard : Fintype.card (Fin N × (Fin l → Bool)) = Module.finrank ℂ (Qubits (w + l)) := by
    simp only [N, finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, pow_add]
  let bProd : OrthonormalBasis (Fin N × (Fin l → Bool)) ℂ (Qubits (w + l)) :=
    (basisOfOrthonormalOfCardEqFinrank hortho hcard).toOrthonormalBasis
      (by rwa [coe_basisOfOrthonormalOfCardEqFinrank])
  have hbProd_apply (p : Fin N × (Fin l → Bool)) : bProd p = prodVec p := by
    change ((basisOfOrthonormalOfCardEqFinrank hortho hcard).toOrthonormalBasis _ :
      Fin N × (Fin l → Bool) → Qubits (w + l)) p = prodVec p
    rw [Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have heig (p : Fin N × (Fin l → Bool)) :
      H' (bProd p) = (hH.eigenvalues rfl p.1 : ℂ) • bProd p := by
    rw [hbProd_apply]
    dsimp only [prodVec]
    rw [map_sum]
    have hstep : ∀ u : Fin w → Bool,
        H' ((bH p.1).ofLp u • ket ((splitBits w l).symm (u, p.2))) =
        ∑ u' : Fin w → Bool,
          (bH p.1).ofLp u • ((H (ket u)).ofLp u' • ket ((splitBits w l).symm (u', p.2))) := by
      intro u
      rw [map_smul, hact u p.2, Finset.smul_sum]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hcoeff (u' : Fin w → Bool) :
        ∑ u : Fin w → Bool, (bH p.1).ofLp u • ((H (ket u)).ofLp u' •
          ket ((splitBits w l).symm (u', p.2))) =
        (H (bH p.1)).ofLp u' • ket ((splitBits w l).symm (u', p.2)) := by
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      conv_rhs =>
        rw [show bH p.1 = ∑ u : Fin w → Bool, (bH p.1).ofLp u • ket u by
          ext u0
          simp [WithLp.ofLp_sum, WithLp.ofLp_smul, ket_apply]]
      rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [hcoeff]
    dsimp only [bH]
    simp_rw [hH.apply_eigenvectorBasis rfl p.1]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u' _ => ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
    rfl
  rw [countEigenvaluesGe_eq_card_eigenbasis H' hH' bProd (fun p => hH.eigenvalues rfl p.1) heig a,
    countEigenvaluesGe_eq_card]
  have hprod_filt :
      (Finset.univ.filter fun p : Fin N × (Fin l → Bool) => a ≤ hH.eigenvalues rfl p.1) =
        (Finset.univ.filter fun i : Fin N => a ≤ hH.eigenvalues rfl i) ×ˢ
          (Finset.univ : Finset (Fin l → Bool)) := by
    ext ⟨i, v⟩
    simp
  rw [hprod_filt, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, mul_comm]

end TensorMultiplicity

/-! ### Chebyshev variance and median-of-trials concentration -/

section Concentration

private theorem succ_mul_choose_succ (m j : ℕ) :
    (j + 1) * (m + 1).choose (j + 1) = (m + 1) * m.choose j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
      simp
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 : (m + 2).choose (j + 2) = (m + 1).choose (j + 1) + (m + 1).choose (j + 2) :=
        Nat.choose_succ_succ (m + 1) (j + 1)
      have h4 : (m + 1).choose (j + 1) = m.choose j + m.choose (j + 1) :=
        Nat.choose_succ_succ m j
      change (j + 2) * (m + 2).choose (j + 2) = (m + 2) * (m + 1).choose (j + 1)
      nlinarith

/-- **First moment of the binomial distribution**:
`∑_{j=0}^M j C(M, j) p^j (1 - p)^{M - j} = M p`. -/
private theorem sum_mul_choose_mul_pow (M : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (M + 1),
      (j : ℝ) * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) = (M : ℝ) * p := by
  cases M with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm (j : ℕ) (_ : j ∈ Finset.range (m + 1)) :
        ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) *
          (1 - p) ^ (m + 1 - (j + 1)) =
        ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by
      have hch : ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
        exact_mod_cast succ_mul_choose_succ m j
      have hsub : m + 1 - (j + 1) = m - j := by omega
      rw [hsub, pow_succ]
      linear_combination (p ^ j * p * (1 - p) ^ (m - j)) * hch
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_mul_pow_eq_one, mul_one]

/-- **Second falling moment of the binomial distribution**:
`∑_{j=0}^M j (j - 1) C(M, j) p^j (1 - p)^{M - j} = M (M - 1) p^2`. -/
private theorem sum_mul_sub_one_choose_mul_pow (M : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (M + 1),
      (j : ℝ) * ((j : ℝ) - 1) * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) =
      (M : ℝ) * ((M : ℝ) - 1) * p ^ 2 := by
  cases M with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      simp [Finset.sum_range_succ]
    | succ k =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * ((k + 2).choose 0 : ℝ) *
          p ^ 0 * (1 - p) ^ (k + 2 - 0) = 0 := by norm_num
      have h1 : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * ((k + 2).choose (0 + 1) : ℝ) *
          p ^ (0 + 1) * (1 - p) ^ (k + 2 - (0 + 1)) = 0 := by norm_num
      rw [h0, h1, add_zero, add_zero]
      have hterm (j : ℕ) (_ : j ∈ Finset.range (k + 1)) :
          ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * ((k + 2).choose (j + 2) : ℝ) *
            p ^ (j + 2) * (1 - p) ^ (k + 2 - (j + 2)) =
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
            ((k.choose j : ℝ) * p ^ j * (1 - p) ^ (k - j)) := by
        have hch1 := succ_mul_choose_succ (k + 1) (j + 1)
        have hch2 := succ_mul_choose_succ k j
        have hch : ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * ((k + 2).choose (j + 2) : ℝ) =
            ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (k.choose j : ℝ) := by
          have hnat : (j + 2) * (j + 1) * (k + 2).choose (j + 2) =
              (k + 2) * (k + 1) * k.choose j := by
            calc (j + 2) * (j + 1) * (k + 2).choose (j + 2)
                = (j + 1) * ((j + 2) * (k + 2).choose (j + 2)) := by ring
              _ = (j + 1) * ((k + 2) * (k + 1).choose (j + 1)) := by rw [hch1]
              _ = (k + 2) * ((j + 1) * (k + 1).choose (j + 1)) := by ring
              _ = (k + 2) * ((k + 1) * k.choose j) := by rw [hch2]
              _ = (k + 2) * (k + 1) * k.choose j := by ring
          have hR : ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * ((k + 2).choose (j + 2) : ℝ) =
              ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.choose j : ℝ) := by
            exact_mod_cast hnat
          push_cast at hR ⊢
          linarith
        have hsub : k + 2 - (j + 2) = k - j := by omega
        rw [hsub, pow_add]
        linear_combination (p ^ j * p ^ 2 * (1 - p) ^ (k - j)) * hch
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_mul_pow_eq_one, mul_one]

/-- **Binomial variance**: `∑_{j=0}^M (j - M p)^2 C(M, j) p^j (1 - p)^{M - j} = M p (1 - p)`. -/
theorem sum_sq_sub_choose_mul_pow (M : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (M + 1),
      ((j : ℝ) - (M : ℝ) * p) ^ 2 * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) =
      (M : ℝ) * p * (1 - p) := by
  have h1 := sum_choose_mul_pow_eq_one M p
  have h2 := sum_mul_choose_mul_pow M p
  have h3 := sum_mul_sub_one_choose_mul_pow M p
  have hexpand : ∀ j ∈ Finset.range (M + 1),
      ((j : ℝ) - (M : ℝ) * p) ^ 2 * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) =
        (j : ℝ) * ((j : ℝ) - 1) * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) +
        (1 - 2 * (M : ℝ) * p) *
          ((j : ℝ) * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j)) +
        ((M : ℝ) * p) ^ 2 * ((M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j)) := by
    intro j _; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h3, h2, h1]
  ring

/-- **Binomial Chebyshev inequality (`main.tex`, Eq. (278)–(288))**: for `M ≥ 1`, `p ∈ [0, 1]`,
and `ε > 0`, the probability that the empirical average `j / M` of `M` i.i.d. `Bernoulli(p)` trials
deviates from `p` by more than `ε` is at most `p (1 - p) / (M ε^2) ≤ 1 / (4 M ε^2)`. -/
theorem binomial_chebyshev_bound {M : ℕ} (hM : 1 ≤ M) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    ∑ j ∈ (Finset.range (M + 1)).filter (fun j : ℕ => ε < |(j : ℝ) / (M : ℝ) - p|),
      (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) ≤
      p * (1 - p) / ((M : ℝ) * ε ^ 2) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hvar := sum_sq_sub_choose_mul_pow M p
  set bad := (Finset.range (M + 1)).filter (fun j : ℕ => ε < |(j : ℝ) / (M : ℝ) - p|)
  have hbound : ((M : ℝ) * ε) ^ 2 *
      ∑ j ∈ bad, (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) ≤ (M : ℝ) * p * (1 - p) := by
    rw [Finset.mul_sum, ← hvar]
    calc ∑ j ∈ bad, ((M : ℝ) * ε) ^ 2 * ((M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j))
        ≤ ∑ j ∈ bad,
            ((j : ℝ) - (M : ℝ) * p) ^ 2 * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hgt : ε < |(j : ℝ) / (M : ℝ) - p| := (Finset.mem_filter.mp hj).2
          have hscaled : (M : ℝ) * ε < |(j : ℝ) - (M : ℝ) * p| := by
            have hEq : |(j : ℝ) - (M : ℝ) * p| = (M : ℝ) * |(j : ℝ) / (M : ℝ) - p| := by
              calc |(j : ℝ) - (M : ℝ) * p|
                  = |(M : ℝ) * ((j : ℝ) / (M : ℝ) - p)| := by
                    congr 1; field_simp [hMpos.ne']
                _ = (M : ℝ) * |(j : ℝ) / (M : ℝ) - p| := by
                    rw [abs_mul, abs_of_pos hMpos]
            rw [hEq]
            exact mul_lt_mul_of_pos_left hgt hMpos
          have hsq : ((M : ℝ) * ε) ^ 2 ≤ ((j : ℝ) - (M : ℝ) * p) ^ 2 := by
            rw [← sq_abs ((j : ℝ) - (M : ℝ) * p)]
            exact pow_le_pow_left₀ (by positivity) hscaled.le 2
          have hprob : 0 ≤ (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) := by positivity
          have := mul_le_mul_of_nonneg_right hsq hprob
          linarith
      _ ≤ ∑ j ∈ Finset.range (M + 1),
            ((j : ℝ) - (M : ℝ) * p) ^ 2 * (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            positivity
  rw [le_div_iff₀ (by positivity)]
  have hmul : (M : ℝ) * (((M : ℝ) * ε ^ 2) *
      ∑ j ∈ bad, (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j)) =
      ((M : ℝ) * ε) ^ 2 *
        ∑ j ∈ bad, (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) := by ring
  nlinarith

/-- Corollary: `p * (1 - p) ≤ 1 / 4`, giving failure probability `≤ 1 / (4 M ε^2) ≤ 1 / (M ε^2)`. -/
theorem binomial_chebyshev_bound_quarter {M : ℕ} (hM : 1 ≤ M) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε) :
    ∑ j ∈ (Finset.range (M + 1)).filter (fun j : ℕ => ε < |(j : ℝ) / (M : ℝ) - p|),
      (M.choose j : ℝ) * p ^ j * (1 - p) ^ (M - j) ≤
      1 / (4 * (M : ℝ) * ε ^ 2) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := binomial_chebyshev_bound hM hp0 hp1 hε
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  calc _ ≤ p * (1 - p) / ((M : ℝ) * ε ^ 2) := h1
    _ ≤ (1 / 4) / ((M : ℝ) * ε ^ 2) := div_le_div_of_nonneg_right hpq (by positivity)
    _ = 1 / (4 * (M : ℝ) * ε ^ 2) := by ring

/-- **Median-of-`K` Hoeffding amplification (`main.tex`, L299)**: if each of `K` independent trials
succeeds with probability `p ≥ 3 / 4`, then the probability that at most `K / 2` trials succeed
is at most `exp (-K / 8)`. -/
theorem median_amplification_bound (K : ℕ) {p : ℝ} (hp : (3 / 4 : ℝ) ≤ p) (hp1 : p ≤ 1) :
    ∑ j ∈ (Finset.range (K + 1)).filter (fun j : ℕ => j ≤ K / 2),
      (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) ≤ Real.exp (-(K : ℝ) / 8) := by
  by_cases hK : K = 0
  · subst hK; simp
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have ht : 0 ≤ (K : ℝ) / 4 := by positivity
  have hsub : (Finset.range (K + 1)).filter (fun j : ℕ => j ≤ K / 2) ⊆
      (Finset.range (K + 1)).filter (fun j : ℕ => (K : ℝ) / 4 ≤ (K : ℝ) * p - (j : ℝ)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hjle : (j : ℝ) ≤ (K : ℝ) / 2 := by
      have : 2 * (K / 2) ≤ K := Nat.mul_div_le K 2
      have : (2 * j : ℕ) ≤ K := by omega
      have hR : (2 : ℝ) * (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  calc _ ≤ ∑ j ∈ (Finset.range (K + 1)).filter
              (fun j : ℕ => (K : ℝ) / 4 ≤ (K : ℝ) * p - (j : ℝ)),
          (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ Real.exp (-2 * ((K : ℝ) / 4) ^ 2 / (K : ℝ)) :=
        sum_filter_le_mul_sub_choose_mul_pow_le K (by linarith) hp1 ht
    _ = Real.exp (-(K : ℝ) / 8) := by
        congr 1
        field_simp [hKpos.ne']
        ring

end Concentration

/-! ### `PromiseBQP` inverse-polynomial gap amplification (Definition 3) -/

section PromiseBQPAmplification

/-- Computing `⌊k * (s + c) / 2⌋₊` in unary from unary `n`, given `k` in unary and `c, s` in
`ℚ` with `0 ≤ (s + c) / 2 ≤ 1`. -/
theorem computableInPolyTime_unary_threshold {c s : ℕ → ℚ} {k : ℕ → ℕ}
    (hc : ComputableInPolyTime c encUnary encRat)
    (hs : ComputableInPolyTime s encUnary encRat)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hnn : ∀ n, 0 ≤ (s n + c n) / 2) (hle1 : ∀ n, (s n + c n) / 2 ≤ 1) :
    ComputableInPolyTime (fun n => ⌊((k n : ℝ) * (((s n : ℝ) + (c n : ℝ)) / 2))⌋₊)
      encUnary encUnary := by
  let rQ : ℕ → ℚ := fun n => (k n : ℚ) * ((s n + c n) / 2)
  have hrQ : ComputableInPolyTime rQ encUnary encRat := by
    have hkbin : ComputableInPolyTime k encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp hk
    have hkrat : ComputableInPolyTime (fun n => (k n : ℚ)) encUnary encRat :=
      ComputableInPolyTime.rat_natCast.comp hkbin
    dsimp only [rQ]
    fun_prop
  have hfl_nat : ComputableInPolyTime (fun n => (rQ n).floor.toNat) encUnary encNat := by
    have hfl : ComputableInPolyTime (fun n => (rQ n).floor) encUnary encIntBin :=
      ComputableInPolyTime.rat_floor' hrQ
    exact ComputableInPolyTime.intBin_toNat.comp hfl
  have hle : ∀ n, (rQ n).floor.toNat ≤ k n := by
    intro n
    have hrle : rQ n ≤ (k n : ℚ) := by
      have := mul_le_mul_of_nonneg_left (hle1 n) (Nat.cast_nonneg (k n) : (0 : ℚ) ≤ k n)
      simpa [rQ] using this
    have hflQ : ((rQ n).floor : ℚ) ≤ rQ n := Rat.floor_le (rQ n)
    have hfl_le : (rQ n).floor ≤ (k n : ℤ) := by exact_mod_cast hflQ.trans hrle
    omega
  have hunary : ComputableInPolyTime (fun n => (rQ n).floor.toNat) encUnary encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hfl_nat hk hle
  refine hunary.of_enc_eq fun n => congrArg encUnary ?_
  have hrQ_nn : 0 ≤ rQ n := mul_nonneg (Nat.cast_nonneg _) (hnn n)
  have hcast : ((rQ n : ℚ) : ℝ) = (k n : ℝ) * (((s n : ℝ) + (c n : ℝ)) / 2) := by
    simp only [rQ]; push_cast; ring
  rw [← hcast]
  have hloQ : ((rQ n).floor : ℚ) ≤ rQ n := Rat.floor_le (rQ n)
  have hhiQ : rQ n < ((rQ n).floor : ℚ) + 1 := by
    simpa [Int.cast_add, Int.cast_one] using Rat.lt_floor_add_one (rQ n)
  have hfl_nn : 0 ≤ (rQ n).floor := by
    by_contra hlt
    push Not at hlt
    have hle0 : ((rQ n).floor : ℚ) + 1 ≤ 0 := by
      exact_mod_cast (show (rQ n).floor + 1 ≤ 0 by omega)
    linarith
  have htoNat : (((rQ n).floor.toNat : ℕ) : ℤ) = (rQ n).floor := Int.toNat_of_nonneg hfl_nn
  have hloR : ((rQ n).floor.toNat : ℝ) ≤ ((rQ n : ℚ) : ℝ) := by
    have hq : (((rQ n).floor.toNat : ℕ) : ℚ) ≤ rQ n := by
      have h1 : (((rQ n).floor.toNat : ℕ) : ℚ) = ((rQ n).floor : ℚ) := by
        exact_mod_cast htoNat
      linarith
    exact_mod_cast hq
  have hhiR : ((rQ n : ℚ) : ℝ) < ((rQ n).floor.toNat : ℝ) + 1 := by
    have hq : rQ n < (((rQ n).floor.toNat : ℕ) : ℚ) + 1 := by
      have h1 : (((rQ n).floor.toNat : ℕ) : ℚ) = ((rQ n).floor : ℚ) := by
        exact_mod_cast htoNat
      linarith
    exact_mod_cast hq
  exact (Nat.floor_eq_iff (by exact_mod_cast hrQ_nn)).mpr ⟨hloR, hhiR⟩

/-- **Definition 3 gap amplification**: any `PromiseBQP` problem with an inverse-polynomial gap
can be amplified to constant thresholds `(2/3, 1/3)`. -/
theorem PromiseBQP_subset_constant_gap {α : Type} {enc : α ↪ List Bool} :
    PromiseBQP enc ⊆ PromiseBQPWithGap (fun _ => (2 / 3 : ℚ)) (fun _ => (1 / 3 : ℚ)) enc := by
  intro Q hQ
  rw [mem_PromiseBQP] at hQ
  obtain ⟨c, s, hgap, hQgap⟩ := hQ
  rw [mem_PromiseBQPWithGap] at hQgap
  obtain ⟨F, hF⟩ := hQgap
  obtain ⟨q, hq⟩ := hgap.exists_gap
  let k : ℕ → ℕ := fun n => 4 * (q.eval n + 1) ^ 2
  let t : ℕ → ℕ := fun n => ⌊((k n : ℝ) * (((s n : ℝ) + (c n : ℝ)) / 2))⌋₊
  have hk : ComputableInPolyTime k encUnary encUnary := by dsimp only [k]; fun_prop
  have ht : ComputableInPolyTime t encUnary encUnary :=
    computableInPolyTime_unary_threshold hgap.computable_c hgap.computable_s hk
      (fun n => by
        have hs := hgap.nonneg_s n
        have hc : (0 : ℚ) ≤ c n := by exact_mod_cast hgap.nonneg_c n
        linarith)
      (fun n => by
        have hc := hgap.le_one_c n
        have hs : s n ≤ 1 := by exact_mod_cast hgap.le_one_s n
        linarith)
  rw [mem_PromiseBQPWithGap]
  refine ⟨F.threshold k t hk ht, fun a => ?_⟩
  set n := (enc a).length
  set δ : ℝ := ((c n : ℝ) - (s n : ℝ)) / 2
  have hgap_n : (1 : ℝ) / (((q.eval n : ℕ) : ℝ) + 1) ≤ (c n : ℝ) - (s n : ℝ) := hq n
  have hδpos : 0 < δ := by
    have : (0 : ℝ) < 1 / (((q.eval n : ℕ) : ℝ) + 1) := by positivity
    dsimp only [δ]
    linarith
  have hkδ : 1 ≤ (k n : ℝ) * δ ^ 2 := by
    have hqpos : (0 : ℝ) < ((q.eval n : ℕ) : ℝ) + 1 := by positivity
    have h1 : (1 / (2 * (((q.eval n : ℕ) : ℝ) + 1))) ≤ δ := by
      dsimp only [δ]
      rw [div_le_iff₀ (by positivity)] at hgap_n ⊢
      linarith
    have h2 : (1 / (2 * (((q.eval n : ℕ) : ℝ) + 1))) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hkn : (k n : ℝ) = 4 * (((q.eval n : ℕ) : ℝ) + 1) ^ 2 := by
      dsimp only [k]; push_cast; ring
    rw [hkn]
    calc (1 : ℝ) = 4 * (((q.eval n : ℕ) : ℝ) + 1) ^ 2 *
            (1 / (2 * (((q.eval n : ℕ) : ℝ) + 1))) ^ 2 := by
          field_simp [hqpos.ne']; ring
      _ ≤ 4 * (((q.eval n : ℕ) : ℝ) + 1) ^ 2 * δ ^ 2 := by gcongr
  have hexp : Real.exp (-2 * (k n : ℝ) * δ ^ 2) ≤ 1 / 3 :=
    (Real.exp_le_exp.mpr (by nlinarith)).trans Real.exp_neg_two_le_one_third
  have hmid_nn : 0 ≤ ((s n : ℝ) + (c n : ℝ)) / 2 := by
    have hs : (0 : ℝ) ≤ s n := by exact_mod_cast hgap.nonneg_s n
    linarith [hgap.nonneg_c n]
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · have hacc := (hF a).1 ha
    have hlow := F.one_sub_exp_le_acceptProb_threshold hk ht (enc a) hδpos.le <| by
      have hfl := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (k n)) hmid_nn)
      have hsub : ((s n : ℝ) + (c n : ℝ)) / 2 = (c n : ℝ) - δ := by dsimp only [δ]; ring
      change (t n : ℝ) ≤ (k n : ℝ) * (F.acceptProb (enc a) - δ)
      nlinarith [(Nat.cast_nonneg (k n) : (0 : ℝ) ≤ k n)]
    push_cast
    linarith
  · have hacc := (hF a).2 ha
    have hhi := F.acceptProb_threshold_le_exp hk ht (enc a) hδpos.le <| by
      have hfl := Nat.lt_floor_add_one ((k n : ℝ) * (((s n : ℝ) + (c n : ℝ)) / 2))
      have hadd : ((s n : ℝ) + (c n : ℝ)) / 2 = (s n : ℝ) + δ := by dsimp only [δ]; ring
      change (k n : ℝ) * (F.acceptProb (enc a) + δ) ≤ (t n : ℝ) + 1
      nlinarith [(Nat.cast_nonneg (k n) : (0 : ℝ) ≤ k n)]
    push_cast
    exact hhi.trans hexp

/-- **Constant-gap characterization of `PromiseBQP`**: `Q ∈ PromiseBQP enc` iff `Q` is decided by a
uniform circuit family with constant thresholds `(2/3, 1/3)`. -/
theorem mem_PromiseBQP_iff_constant_gap {α : Type} {enc : α ↪ List Bool} {Q : PromiseProblem α} :
    Q ∈ PromiseBQP enc ↔
      Q ∈ PromiseBQPWithGap (fun _ => (2 / 3 : ℚ)) (fun _ => (1 / 3 : ℚ)) enc :=
  ⟨fun h => PromiseBQP_subset_constant_gap h,
   fun h => mem_PromiseBQP.mpr ⟨_, _, hasInversePolyGap_two_thirds_one_third, h⟩⟩

/-- **Decision-problem agreement**: `PromiseProblem.ofSet A ∈ PromiseBQP enc ↔ A ∈ BQP enc`. -/
theorem ofSet_mem_PromiseBQP_iff {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseBQP enc ↔ A ∈ BQP enc := by
  rw [mem_PromiseBQP_iff_constant_gap, mem_PromiseBQPWithGap, mem_BQP]
  simp [PromiseProblem.ofSet]

end PromiseBQPAmplification

/-! ### `IsAdditiveApprox` and `sInf` (Definition 5) -/

/-- **Definition 5 equivalence with `sInf`**: when `r x` is finite and nonempty, `est` is an
additive-error approximation iff `sInf { |est - y| | y ∈ r x } ≤ ε · u(|x|)`. -/
theorem isAdditiveApprox_iff_sInf {r : List Bool → Set ℕ} {u : ℕ → ℝ} {ε : ℝ}
    {x : List Bool} {est : ℝ} (hfin : (r x).Finite) (hne : (r x).Nonempty) :
    IsAdditiveApprox r u ε x est ↔
      sInf ((fun y : ℕ => |est - (y : ℝ)|) '' r x) ≤ ε * u x.length := by
  rw [isAdditiveApprox_iff]
  have himg_fin : Set.Finite ((fun y : ℕ => |est - (y : ℝ)|) '' r x) := hfin.image _
  have himg_ne : ((fun y : ℕ => |est - (y : ℝ)|) '' r x).Nonempty := hne.image _
  have hbdd : BddBelow ((fun y : ℕ => |est - (y : ℝ)|) '' r x) := himg_fin.bddBelow
  constructor
  · rintro ⟨y, hy, hle⟩
    exact (csInf_le hbdd ⟨y, hy, rfl⟩).trans hle
  · intro hinf
    have hmem : sInf ((fun y : ℕ => |est - (y : ℝ)|) '' r x) ∈
        (fun y : ℕ => |est - (y : ℝ)|) '' r x :=
      himg_fin.isClosed.csInf_mem himg_ne hbdd
    obtain ⟨y, hy, hyEq⟩ := hmem
    exact ⟨y, hy, hyEq.le.trans hinf⟩

end Papers.arxiv_2411_02602
