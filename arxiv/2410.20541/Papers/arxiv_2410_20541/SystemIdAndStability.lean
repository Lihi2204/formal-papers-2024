module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Can Chen, "Data-driven Analysis of T-Product-based Dynamical Systems", arXiv:2410.20541 (v1),
   https://arxiv.org/abs/2410.20541v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20541.FourierSpectrum

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Data Informativity for System Identification and Stability of TPDSs

This module formalizes Section 3.1 (System Identification) and Section 3.2 (Stability) of
Mao–Dong–He–Mei–Chen (`arXiv:2410.20541v1`), proving both sufficiency and necessity directly from
the block-circulant and Fourier-domain rank and spectral identities:

1. **System identification (`subsec:info`)**:
   - `proposition_1_systemIdentification`: under data consistency
     `IsDataConsistentAutonomous X₀ X₁`, `(X₀, X₁)` are informative for system identification if
     and only if `(bcirc X₀).rank = n * r` (equivalently, `X₀` admits a right T-inverse `X₀_dag`).
   - `corollary_1_systemIdentification_svd` and `corollary_1_systemIdentification_realTSVD`:
     equivalent characterization via `n ≤ l * h` and nonvanishing of all
     Fourier-domain singular values `fourierSingularValue X₀ j k ≠ 0`.
   - `corollary_2_systemIdentification_fourierRank`: equivalent
     characterization via Fourier slice rank additivity `∑ k, (fourierSlice X₀ k).rank = n * r`.
2. **Stability (`Section 3.2`)**:
   - `proposition_2_stability`: under data consistency
     `IsDataConsistentAutonomous X₀ X₁`, `(X₀, X₁)` are informative for Schur stability if and
     only if `(bcirc X₀).rank = n * r` and `tProd X₁ X₀_dag` is Schur stable for every right
     T-inverse `X₀_dag`.
   - `corollary_3_stability_svd` and `corollary_3_stability_tEigenDecomp`: Fourier
     singular-value and T-eigenvalue decomposition
     characterization of data informativity for stability.
   - `corollary_4_stability_fourierSlices`: Fourier slice rank and
     slice spectrum characterization of data informativity for stability.

## Main declarations

- `Papers.arxiv_2410_20541.proposition_1_systemIdentification`,
  `Papers.arxiv_2410_20541.isInformativeForSystemIdentification_iff_exists_isRightTInverse`,
  `Papers.arxiv_2410_20541.corollary_1_systemIdentification_svd`,
  `Papers.arxiv_2410_20541.corollary_1_systemIdentification_realTSVD`,
  `Papers.arxiv_2410_20541.corollary_2_systemIdentification_fourierRank`.
- `Papers.arxiv_2410_20541.proposition_2_stability`,
  `Papers.arxiv_2410_20541.corollary_3_stability_svd`,
  `Papers.arxiv_2410_20541.corollary_3_stability_tEigenDecomp`,
  `Papers.arxiv_2410_20541.corollary_4_stability_fourierSlices`.

## Source correspondence

Compiled source `manuscript.tex` (`arXiv:2410.20541v1`):
- `\label{prop:si}` (lines 221–231), `\label{coro:sisvd}` (lines 237–243),
  `\label{coro:sirk}` (lines 246–255).
- `\label{prop:stability}` (lines 274–288), `\label{coro:stability1}` (lines 294–305),
  `\label{coro:stability2}` (lines 309–322).

## Formalization Notes

1. **Data consistency hypothesis**: Propositions 1–2 and Corollaries 1–4 require
   `IsDataConsistentAutonomous X₀ X₁` (`∃ A₀, tProd A₀ X₀ = X₁`). When the data are inconsistent,
   the consistent system set is empty, so `IsInformativeForStability X₀ X₁` holds vacuously even
   when `(bcirc X₀).rank < n * r`.
2. **Dimension and all-entry nonvanishing in Corollaries 1 & 3**: `n ≤ l * h` and all `n * r`
   entries of the first `n` Fourier singular tuples must be nonzero (not merely "contain non-zero
   entries").
3. **Strict open-unit-disk Schur stability in Proposition 2 & Corollary 3**: line 264 defines
   stability as eigenvalues lying strictly within the unit circle (`‖μ‖ < 1`), whereas line 278
   and Corollary 3(ii) inadvertently write "less than or equal to one" (`IsMarginalStableTPDS`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_20541

open TubalTensor

section Helpers

variable {n lh r : ℕ} [NeZero r]

/-- If `(bcirc X₀)ᵀ *ᵥ y = 0` for `y : Fin r × Fin n → ℝ` and `i₀ : Fin n`, then the rank-one-row
tensor `Δ i j d := if i = i₀ then y (-d, j) else 0` satisfies `tProd Δ X₀ = 0`. -/
private lemma tProd_rowLift_eq_zero_of_transpose_mulVec_eq_zero {X₀ : Tensor3 ℝ n lh r}
    {y : Fin r × Fin n → ℝ} (hy : (bcirc X₀)ᵀ.mulVec y = 0) (i₀ : Fin n) :
    tProd (fun (i j : Fin n) (d : Fin r) ↦ if i = i₀ then y (-d, j) else 0) X₀ = 0 := by
  rw [← bcirc_inj, bcirc_tProd, bcirc_zero]
  ext ⟨t, i⟩ ⟨u, k⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, bcirc_apply, ite_mul, zero_mul,
    Matrix.zero_apply]
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte]
    have hyk := congrFun hy (u - t, k)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
      bcirc_apply, Pi.zero_apply] at hyk
    refine (Fintype.sum_equiv (Equiv.subRight t) _
      (fun s ↦ ∑ j : Fin n, X₀ j k (s - (u - t)) * y (s, j)) fun s ↦ ?_).trans hyk
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.subRight_apply]
    have hneg : -(t - s) = s - t := neg_sub t s
    have hsub : s - t - (u - t) = s - u := sub_sub_sub_cancel_right s u t
    rw [hneg, hsub, mul_comm]
  · simp [hi]

omit [NeZero r] in
/-- If `(bcirc X₀).rank < n * r`, there exists a nonzero vector `y : Fin r × Fin n → ℝ` in the
left kernel `(bcirc X₀)ᵀ *ᵥ y = 0`. -/
private lemma exists_transpose_mulVec_eq_zero_of_rank_bcirc_lt {X₀ : Tensor3 ℝ n lh r}
    (hrank : (bcirc X₀).rank < n * r) :
    ∃ y : Fin r × Fin n → ℝ, y ≠ 0 ∧ (bcirc X₀)ᵀ.mulVec y = 0 := by
  have hnotinj : ¬ Function.Injective (bcirc X₀)ᵀ.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
    omega
  by_contra h
  push Not at h
  refine hnotinj fun y₁ y₂ hy ↦ ?_
  have hy0 : (bcirc X₀)ᵀ.mulVec (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
  by_contra hne
  exact h (y₁ - y₂) (sub_ne_zero.mpr hne) hy0

/-- If `(bcirc X₀).rank < n * r`, there exists a nonzero tensor `Δ : Tensor3 ℝ n n r` such that
`tProd Δ X₀ = 0`. -/
theorem exists_nonzero_tProd_eq_zero_of_rank_bcirc_lt {X₀ : Tensor3 ℝ n lh r}
    (hrank : (bcirc X₀).rank < n * r) :
    ∃ Δ : Tensor3 ℝ n n r, Δ ≠ 0 ∧ tProd Δ X₀ = 0 := by
  obtain ⟨y, hy_ne, hy0⟩ := exists_transpose_mulVec_eq_zero_of_rank_bcirc_lt hrank
  have hcoord : ∃ p : Fin r × Fin n, y p ≠ 0 := by
    by_contra h
    push Not at h
    exact hy_ne (funext h)
  obtain ⟨⟨t₀, j₀⟩, hp⟩ := hcoord
  refine ⟨fun i j d ↦ if i = j₀ then y (-d, j) else 0, ?_,
    tProd_rowLift_eq_zero_of_transpose_mulVec_eq_zero hy0 j₀⟩
  intro hΔ0
  have h0 := congrFun (congrFun (congrFun hΔ0 j₀) j₀) (-t₀)
  simp [hp] at h0

/-- If `(bcirc X₀).rank = n * r`, then left T-multiplication by `X₀` is injective:
`tProd A₁ X₀ = tProd A₂ X₀ → A₁ = A₂`. -/
theorem unique_tProd_of_rank_bcirc_eq {X₀ : Tensor3 ℝ n lh r}
    (hrank : (bcirc X₀).rank = n * r) {A₁ A₂ : Tensor3 ℝ n n r}
    (heq : tProd A₁ X₀ = tProd A₂ X₀) :
    A₁ = A₂ := by
  have hinj : Function.Injective (bcirc X₀)ᵀ.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, hrank,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hprod0 : bcirc (A₁ - A₂) * bcirc X₀ = 0 := by
    rw [bcirc_sub, Matrix.sub_mul, ← bcirc_tProd, ← bcirc_tProd, heq, sub_self]
  have ht0 : (bcirc X₀)ᵀ * (bcirc (A₁ - A₂))ᵀ = 0 := by
    rw [← Matrix.transpose_mul, hprod0, Matrix.transpose_zero]
  have hA0 : bcirc (A₁ - A₂) = 0 := by
    rw [← Matrix.transpose_inj, Matrix.transpose_zero]
    ext p q
    have hcol : (bcirc X₀)ᵀ.mulVec (fun i ↦ (bcirc (A₁ - A₂))ᵀ i q) =
        (bcirc X₀)ᵀ.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      ext i
      exact congrFun (congrFun ht0 i) q
    exact congrFun (hinj hcol) p
  have hsub0 : A₁ - A₂ = 0 := bcirc_injective (hA0.trans bcirc_zero.symm)
  exact sub_eq_zero.mp hsub0

/-- Closed-form recovery via any right T-inverse `X₀_dag`:
if `IsRightTInverse X₀ X₀_dag` and `tProd A X₀ = X₁`, then `A = tProd X₁ X₀_dag`. -/
theorem eq_tProd_rightTInverse_of_tProd_eq {X₀ X₁ : Tensor3 ℝ n lh r}
    {X₀_dag : Tensor3 ℝ lh n r} (hdag : IsRightTInverse X₀ X₀_dag)
    {A : Tensor3 ℝ n n r} (hA : tProd A X₀ = X₁) :
    A = tProd X₁ X₀_dag := by
  rw [← hA, tProd_assoc, isRightTInverse_iff.mp hdag, tProd_tEye]

/-- Next coefficient of `∏ a ∈ s, (X - C a)` equals `-s.sum`. -/
private lemma nextCoeff_multiset_prod_X_sub_C (s : Multiset ℂ) :
    (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod.nextCoeff = -s.sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp [Polynomial.nextCoeff]
  | cons a s ih =>
    have hm1 : (Polynomial.X - Polynomial.C a).Monic := Polynomial.monic_X_sub_C a
    have hm2 : (s.map fun b ↦ Polynomial.X - Polynomial.C b).prod.Monic :=
      Polynomial.monic_multiset_prod_of_monic _ _ fun b _ ↦ Polynomial.monic_X_sub_C b
    rw [Multiset.map_cons, Multiset.prod_cons, hm1.nextCoeff_mul hm2,
      Polynomial.nextCoeff_X_sub_C, ih, Multiset.sum_cons]
    ring

/-- Triangle inequality bound `‖s.sum‖ ≤ s.card` when every element of `s` has norm at most `1`. -/
private lemma norm_multiset_sum_le_card (s : Multiset ℂ) (hs : ∀ a ∈ s, ‖a‖ ≤ 1) :
    ‖s.sum‖ ≤ (s.card : ℝ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons, Nat.cast_succ]
    have ha : ‖a‖ ≤ 1 := hs a (Multiset.mem_cons_self a s)
    have hs' : ‖s.sum‖ ≤ (s.card : ℝ) := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    exact (norm_add_le a s.sum).trans (by linarith)

/-- If every complex eigenvalue of `M : Matrix (Fin n) (Fin n) ℂ` lies strictly inside the open
unit disk (`‖μ‖ < 1`), then `‖M.trace‖ ≤ (n : ℝ)`. -/
private lemma norm_trace_le_of_forall_mem_spectrum_norm_lt_one (M : Matrix (Fin n) (Fin n) ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ M, ‖μ‖ < 1) :
    ‖M.trace‖ ≤ (n : ℝ) := by
  cases n with
  | zero =>
    simp [Matrix.trace]
  | succ m =>
    have hsplits : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
    have hmonic : M.charpoly.Monic := M.charpoly_monic
    have hdeg : M.charpoly.natDegree = m + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hcard : M.charpoly.roots.card = m + 1 :=
      (Polynomial.splits_iff_card_roots.mp hsplits).trans hdeg
    have hprod : M.charpoly = (M.charpoly.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      hsplits.eq_prod_roots_of_monic hmonic
    have hnext : M.charpoly.nextCoeff = -M.charpoly.roots.sum := by
      calc M.charpoly.nextCoeff
          = (M.charpoly.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod.nextCoeff :=
            congrArg Polynomial.nextCoeff hprod
        _ = -M.charpoly.roots.sum := nextCoeff_multiset_prod_X_sub_C M.charpoly.roots
    have hnext_coeff : M.charpoly.nextCoeff = M.charpoly.coeff (m + 1 - 1) := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (by omega), hdeg]
    have htrace : M.trace = M.charpoly.roots.sum := by
      rw [Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin, ← hnext_coeff, hnext, neg_neg]
    rw [htrace]
    have hle := norm_multiset_sum_le_card M.charpoly.roots fun a ha ↦ by
      have hroot : M.charpoly.IsRoot a := (Polynomial.mem_roots hmonic.ne_zero).mp ha
      exact (hspec a (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hroot)).le
    simpa [hcard] using hle

end Helpers

/-! ### 1. System Identification (`subsec:info`) -/

section SystemIdentification

variable {n lh r : ℕ} [NeZero r]

/-- **Proposition 1**:
Assuming autonomous data consistency `IsDataConsistentAutonomous X₀ X₁`, the data `(X₀, X₁)` are
informative for system identification if and only if `(bcirc X₀).rank = n * r`. -/
theorem proposition_1_systemIdentification {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentAutonomous X₀ X₁) :
    IsInformativeForSystemIdentification X₀ X₁ ↔ (bcirc X₀).rank = n * r := by
  constructor
  · rintro ⟨A₀, hA₀, huniq⟩
    by_contra hne
    have hle : (bcirc X₀).rank ≤ n * r := by
      have h := (bcirc X₀).rank_le_card_height
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h
      exact h
    have hlt : (bcirc X₀).rank < n * r := Nat.lt_of_le_of_ne hle hne
    obtain ⟨Δ, hΔ_ne, hΔ_zero⟩ := exists_nonzero_tProd_eq_zero_of_rank_bcirc_lt hlt
    have hA1 : tProd (A₀ + Δ) X₀ = X₁ := by
      rw [add_tProd, hA₀, hΔ_zero, add_zero]
    have heq : A₀ + Δ = A₀ := huniq (A₀ + Δ) hA1
    exact hΔ_ne (add_eq_left.mp heq)
  · intro hrank
    obtain ⟨A₀, hA₀⟩ := hcons
    exact ⟨A₀, hA₀, fun A hA ↦ unique_tProd_of_rank_bcirc_eq hrank (hA.trans hA₀.symm)⟩

/-- Equivalent right T-inverse characterization of system identification informativity: under
`IsDataConsistentAutonomous X₀ X₁`, `(X₀, X₁)` are informative for system identification if and
only if `X₀` admits a right T-inverse `X₀_dag` (`X₀ ⋆ X₀_dag = I_n`). -/
theorem isInformativeForSystemIdentification_iff_exists_isRightTInverse
    {X₀ X₁ : Tensor3 ℝ n lh r} (hcons : IsDataConsistentAutonomous X₀ X₁) :
    IsInformativeForSystemIdentification X₀ X₁ ↔
      ∃ X₀_dag : Tensor3 ℝ lh n r, IsRightTInverse X₀ X₀_dag := by
  rw [proposition_1_systemIdentification hcons]
  refine ⟨exists_isRightTInverse_of_rank_bcirc_eq, fun hex ↦ ?_⟩
  have hle : (bcirc X₀).rank ≤ n * r := by
    have h := (bcirc X₀).rank_le_card_height
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h
    exact h
  by_contra hne
  exact not_exists_isRightTInverse_of_rank_bcirc_lt (Nat.lt_of_le_of_ne hle hne) hex

/-- **Corollary 1 (`\label{coro:sisvd}`, Fourier singular-value form)**:
Under data consistency `IsDataConsistentAutonomous X₀ X₁`, `(X₀, X₁)` are informative for system
identification if and only if `n ≤ l * h` and all entries of the `n` Fourier-domain singular
tuples of `X₀` are nonzero. -/
theorem corollary_1_systemIdentification_svd {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentAutonomous X₀ X₁) :
    IsInformativeForSystemIdentification X₀ X₁ ↔
      n ≤ lh ∧ ∀ (j : Fin n) (k : Fin r), fourierSingularValue X₀ j k ≠ 0 := by
  rw [proposition_1_systemIdentification hcons,
    rank_bcirc_eq_mul_iff_forall_fourierSingularValue_ne_zero]

/-- **Corollary 1 (`\label{coro:sisvd}`, explicit `RealTSVD` form)**:
Given a T-SVD `S_tsvd : RealTSVD n lh r X₀`, `(X₀, X₁)` are informative for system
identification if and only if `n ≤ l * h` and every diagonal entry of every Fourier slice of
`S_tsvd.S` is nonzero. -/
theorem corollary_1_systemIdentification_realTSVD {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentAutonomous X₀ X₁) (S_tsvd : RealTSVD n lh r X₀) :
    IsInformativeForSystemIdentification X₀ X₁ ↔
      n ≤ lh ∧ ∀ (j : Fin n) (k : Fin r) (hjlh : (j : ℕ) < lh),
        fourierSlice S_tsvd.S k j ⟨j, hjlh⟩ ≠ 0 := by
  rw [proposition_1_systemIdentification hcons, rank_bcirc_eq_mul_iff_realTSVD X₀ S_tsvd]

/-- **Corollary 2**:
Under data consistency `IsDataConsistentAutonomous X₀ X₁`, `(X₀, X₁)` are informative for system
identification if and only if the sum of the ranks of the Fourier-domain block diagonal matrices
equals `n * r`. -/
theorem corollary_2_systemIdentification_fourierRank {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentAutonomous X₀ X₁) :
    IsInformativeForSystemIdentification X₀ X₁ ↔
      ∑ k : Fin r, (fourierSlice X₀ k).rank = n * r := by
  rw [proposition_1_systemIdentification hcons, rank_bcirc_eq_sum_rank_fourierSlice]

end SystemIdentification

/-! ### 2. Stability (`Section 3.2`) -/

section Stability

variable {n lh r : ℕ} [NeZero r]

/-- **Proposition 2**:
Assuming autonomous data consistency `IsDataConsistentAutonomous X₀ X₁`, the data `(X₀, X₁)` are
informative for Schur stability if and only if:
1. `(bcirc X₀).rank = n * r`; and
2. `tProd X₁ X₀_dag` is Schur stable for every right T-inverse `X₀_dag` of `X₀`. -/
theorem proposition_2_stability {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentAutonomous X₀ X₁) :
    IsInformativeForStability X₀ X₁ ↔
      (bcirc X₀).rank = n * r ∧
        ∀ X₀_dag : Tensor3 ℝ lh n r,
          IsRightTInverse X₀ X₀_dag → IsStableTPDS (tProd X₁ X₀_dag) := by
  constructor
  · intro hinfo
    have hrank : (bcirc X₀).rank = n * r := by
      by_contra hne
      have hle : (bcirc X₀).rank ≤ n * r := by
        have h := (bcirc X₀).rank_le_card_height
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h
        exact h
      have hlt : (bcirc X₀).rank < n * r := Nat.lt_of_le_of_ne hle hne
      obtain ⟨y, hy_ne, hy0⟩ := exists_transpose_mulVec_eq_zero_of_rank_bcirc_lt hlt
      obtain ⟨⟨t₀, j₀⟩, hy_t0⟩ : ∃ p : Fin r × Fin n, y p ≠ 0 := by
        by_contra h; push Not at h; exact hy_ne (funext h)
      let Δ : Tensor3 ℝ n n r := fun i j d ↦ if i = j₀ then y (-d, j) else 0
      have hΔ_X₀ : tProd Δ X₀ = 0 := tProd_rowLift_eq_zero_of_transpose_mulVec_eq_zero hy0 j₀
      let yt : Tensor3 ℂ 1 1 r := fun _ _ t ↦ (y (-t, j₀) : ℂ)
      have hyt_ne : yt ≠ 0 := by
        intro h0
        have := congrFun (congrFun (congrFun h0 0) 0) (-t₀)
        simp [yt, hy_t0] at this
      have hdft_ne : mode3DFT yt ≠ 0 := fun h0 ↦ hyt_ne (by
        have h1 := congrArg mode3IDFT h0
        rw [mode3IDFT_mode3DFT] at h1
        have h0' : mode3IDFT (0 : Tensor3 ℂ 1 1 r) = 0 := by
          ext i j k
          change mode3Prod (0 : Tensor3 ℂ 1 1 r)
            (((r : ℂ)⁻¹) • (dftMatrix r).conjTranspose) i j k = 0
          simp [mode3Prod_apply]
        exact h1.trans h0')
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin r, (fourierSlice Δ k₀) j₀ j₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hdft_ne
        ext i j k
        fin_cases i; fin_cases j
        have hk := h k
        rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
          mode3Prod_apply] at hk
        rw [mode3DFT_def, mode3Prod_apply]
        simpa [ofRealTensor_apply, Δ] using hk
      obtain ⟨A₀, hA₀⟩ := hcons
      let tr₀ : ℂ := (fourierSlice A₀ k₀).trace
      let w : ℂ := (fourierSlice Δ k₀) j₀ j₀
      have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hk₀
      let c : ℝ := (‖tr₀‖ + (n : ℝ) + 1) / ‖w‖
      have hc_pos : 0 < c := by positivity
      have hAc : tProd (A₀ + c • Δ) X₀ = X₁ := by
        rw [add_tProd, smul_tProd, hA₀, hΔ_X₀, smul_zero, add_zero]
      have hstab : IsStableTPDS (A₀ + c • Δ) := hinfo (A₀ + c • Δ) hAc
      have hspec := (isStableTPDS_iff_forall_fourier_eigenvalue_norm_lt_one _).mp hstab k₀
      have htr_le : ‖(fourierSlice (A₀ + c • Δ) k₀).trace‖ ≤ (n : ℝ) :=
        norm_trace_le_of_forall_mem_spectrum_norm_lt_one _ hspec
      have hslice_add : fourierSlice (A₀ + c • Δ) k₀ =
          fourierSlice A₀ k₀ + (c : ℂ) • fourierSlice Δ k₀ := by
        ext i j
        rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
          mode3Prod_apply]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, fourierSlice_def,
          fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def, mode3Prod_apply,
          ofRealTensor_apply, Pi.add_apply, Pi.smul_apply, Complex.ofReal_add,
          Complex.ofReal_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        ring
      have htr_Δ : (fourierSlice Δ k₀).trace = w := by
        simp only [Matrix.trace, Matrix.diag]
        rw [Finset.sum_eq_single j₀]
        · intro i _ hi
          rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
            mode3Prod_apply]
          exact Finset.sum_eq_zero fun t _ ↦ by
            simp [ofRealTensor_apply, Δ, hi]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hslice_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr_Δ] at htr_le
      have hlower : ‖tr₀‖ + (n : ℝ) + 1 ≤ ‖tr₀ + (c : ℂ) * w‖ := by
        have hcw : ‖(c : ℂ) * w‖ = ‖tr₀‖ + (n : ℝ) + 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
          dsimp only [c]
          exact div_mul_cancel₀ _ hw0.ne'
        have htri := norm_sub_norm_le ((c : ℂ) * w) (-tr₀)
        rw [sub_neg_eq_add, add_comm, norm_neg, hcw] at htri
        linarith
      dsimp only [tr₀] at hlower
      linarith [norm_nonneg (fourierSlice A₀ k₀).trace]
    refine ⟨hrank, fun X₀_dag hdag ↦ hinfo (tProd X₁ X₀_dag) ?_⟩
    obtain ⟨A₀, hA₀⟩ := hcons
    have heq : tProd X₁ X₀_dag = A₀ := (eq_tProd_rightTInverse_of_tProd_eq hdag hA₀).symm
    rw [heq, hA₀]
  · rintro ⟨hrank, hstab⟩
    obtain ⟨X₀_dag, hdag⟩ := exists_isRightTInverse_of_rank_bcirc_eq hrank
    intro A hA
    rw [eq_tProd_rightTInverse_of_tProd_eq hdag hA]
    exact hstab X₀_dag hdag

/-- **Corollary 3 (`\label{coro:stability1}`, Fourier singular-value & slice-spectrum form)**:
Assuming autonomous data consistency `IsDataConsistentAutonomous X₀ X₁`, `(X₀, X₁)` are informative
for Schur stability if and only if:
1. `n ≤ l * h` and all entries of the `n` Fourier singular tuples of `X₀` are nonzero; and
2. for every right T-inverse `X₀_dag` of `X₀`, every eigenvalue of every Fourier slice of
   `X₁ ⋆ X₀_dag` has modulus strictly less than `1`. -/
theorem corollary_3_stability_svd {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentAutonomous X₀ X₁) :
    IsInformativeForStability X₀ X₁ ↔
      (n ≤ lh ∧ ∀ (j : Fin n) (k : Fin r), fourierSingularValue X₀ j k ≠ 0) ∧
        ∀ (X₀_dag : Tensor3 ℝ lh n r), IsRightTInverse X₀ X₀_dag →
          ∀ (k : Fin r) (μ : ℂ), μ ∈ spectrum ℂ (fourierSlice (tProd X₁ X₀_dag) k) → ‖μ‖ < 1 := by
  rw [proposition_2_stability hcons, rank_bcirc_eq_mul_iff_forall_fourierSingularValue_ne_zero]
  simp_rw [isStableTPDS_iff_forall_fourier_eigenvalue_norm_lt_one]

/-- **Corollary 3 (`\label{coro:stability1}`, explicit `TEigenDecomp` form)**:
When each candidate `X₁ ⋆ X₀_dag` is equipped with a T-eigenvalue decomposition `E X₀_dag hdag`,
`(X₀, X₁)` are informative for Schur stability if and only if `n ≤ l * h`, all entries of the
`n` Fourier singular tuples of `X₀` are nonzero, and every entry of the Fourier eigentuples of
`E X₀_dag hdag` has modulus strictly less than `1`. -/
theorem corollary_3_stability_tEigenDecomp {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentAutonomous X₀ X₁)
    (E : ∀ (X₀_dag : Tensor3 ℝ lh n r), IsRightTInverse X₀ X₀_dag →
      TEigenDecomp n r (tProd X₁ X₀_dag)) :
    IsInformativeForStability X₀ X₁ ↔
      (n ≤ lh ∧ ∀ (j : Fin n) (k : Fin r), fourierSingularValue X₀ j k ≠ 0) ∧
        ∀ (X₀_dag : Tensor3 ℝ lh n r) (hdag : IsRightTInverse X₀ X₀_dag) (j : Fin n) (k : Fin r),
          ‖fourierSlice (E X₀_dag hdag).D k j j‖ < 1 := by
  rw [proposition_2_stability hcons, rank_bcirc_eq_mul_iff_forall_fourierSingularValue_ne_zero]
  refine and_congr_right fun _ ↦ forall₂_congr fun X₀_dag hdag ↦ ?_
  rw [isStableTPDS_iff, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  simp_rw [mem_spectrum_bcirc_iff_exists_tEigenDecomp _ (E X₀_dag hdag)]
  exact ⟨fun h j k ↦ h _ ⟨j, k, rfl⟩, fun h μ ⟨j, k, hμ⟩ ↦ hμ ▸ h j k⟩

/-- **Corollary 4**:
Assuming autonomous data consistency `IsDataConsistentAutonomous X₀ X₁`, `(X₀, X₁)` are informative
for Schur stability if and only if:
1. the sum of the ranks of the Fourier-domain block diagonal matrices of `X₀` equals `n * r`; and
2. for every right T-inverse `X₀_dag` of `X₀`, every Fourier-domain block diagonal matrix of
   `X₁ ⋆ X₀_dag` is Schur stable (all eigenvalues have modulus strictly less than `1`). -/
theorem corollary_4_stability_fourierSlices {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentAutonomous X₀ X₁) :
    IsInformativeForStability X₀ X₁ ↔
      (∑ k : Fin r, (fourierSlice X₀ k).rank = n * r) ∧
        ∀ (X₀_dag : Tensor3 ℝ lh n r), IsRightTInverse X₀ X₀_dag →
          ∀ (k : Fin r) (μ : ℂ), μ ∈ spectrum ℂ (fourierSlice (tProd X₁ X₀_dag) k) → ‖μ‖ < 1 := by
  rw [proposition_2_stability hcons, rank_bcirc_eq_sum_rank_fourierSlice]
  simp_rw [isStableTPDS_iff_forall_fourier_eigenvalue_norm_lt_one]

end Stability

end Papers.arxiv_2410_20541
