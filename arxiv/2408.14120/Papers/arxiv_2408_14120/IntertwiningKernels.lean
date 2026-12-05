module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, Jonathan R. Partington,
   "Kernels of paired operators and their adjoints", arXiv:2408.14120 (v1),
   https://arxiv.org/abs/2408.14120. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14120.Commutators

import PaperLib.Analysis.Complex.HardySpace.ModelSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Rank-One Shift Commutators and Multiplier Intertwining Kernels

Establishes the explicit rank-one formulas for $[S_{a,b}, M_z]$, $[S_{a,b}, M_{\bar z}]$,
$[\Sigma_{a,b}, M_z]$, and $[\Sigma_{a,b}, M_{\bar z}]$, proves that each commutator has rank $1$
whenever $a \ne b$, documents the conjugation erratum in `(2.8)` of the source preprint, and
characterizes the intertwining subspaces
$\{f \in L^2(\mathbb{T}) : \eta S_{a,b} f = S_{a,b}(\eta f)\}$ and
$\{f \in L^2(\mathbb{T}) : \Sigma_{a,b}(\eta f) = \eta \Sigma_{a,b} f\}$ in terms of Hankel
kernels.

## Main declarations

- Rank-one shift commutators and erratum witness:
  `Papers.arxiv_2408_14120.pairedOp_commutator_fourierLp_one_apply`,
  `Papers.arxiv_2408_14120.errata_eq_2_9_conj_counterexample`,
  `Papers.arxiv_2408_14120.pairedOp_commutator_fourierLp_neg_one_apply`,
  `Papers.arxiv_2408_14120.transposedPairedOp_commutator_fourierLp_one_apply`,
  `Papers.arxiv_2408_14120.transposedPairedOp_commutator_fourierLp_neg_one_apply`,
  `Papers.arxiv_2408_14120.finrank_range_pairedOp_commutator_fourierLp_one`,
  `Papers.arxiv_2408_14120.finrank_range_pairedOp_commutator_fourierLp_neg_one`,
  `Papers.arxiv_2408_14120.finrank_range_transposedPairedOp_commutator_fourierLp_one`,
  `Papers.arxiv_2408_14120.finrank_range_transposedPairedOp_commutator_fourierLp_neg_one`.
- Multiplier intertwining kernels:
  `Papers.arxiv_2408_14120.pairedOp_mul_eq_mul_pairedOp_iff_hankel`,
  `Papers.arxiv_2408_14120.pairedOp_mul_eq_mul_pairedOp_iff_mem`,
  `Papers.arxiv_2408_14120.pairedOp_mul_eq_mul_pairedOp_iff_starProjection`,
  `Papers.arxiv_2408_14120.pairedOp_mul_eq_mul_pairedOp_iff_starProjection_orthogonal`,
  `Papers.arxiv_2408_14120.pairedOp_mul_eq_mul_pairedOp_tfae`,
  `Papers.arxiv_2408_14120.ker_pairedOp_commutator_eq_sup`,
  `Papers.arxiv_2408_14120.mem_ker_pairedOp_commutator_fourierLp_one_iff`,
  `Papers.arxiv_2408_14120.ker_pairedOp_commutator_fourierLp_one_eq`,
  `Papers.arxiv_2408_14120.mem_ker_pairedOp_commutator_fourierLp_neg_one_iff`,
  `Papers.arxiv_2408_14120.ker_pairedOp_commutator_fourierLp_neg_one_eq`,
  `Papers.arxiv_2408_14120.transposedPairedOp_mul_eq_mul_transposedPairedOp_iff`,
  `Papers.arxiv_2408_14120.transposedPairedOp_mul_eq_mul_transposedPairedOp_iff_hankel`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_commutator_eq_comap`.

## Source correspondence

- M. Cristina Câmara and Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  `arXiv:2408.14120v1` (`main.tex`, Section 2, lines 379–466):
  - `\label{eq:5aug2.8}`, `\label{eq:5aug2.9}` (lines 379–395):
    `pairedOp_commutator_fourierLp_one_apply`, `pairedOp_commutator_fourierLp_neg_one_apply`,
    `transposedPairedOp_commutator_fourierLp_one_apply`,
    `transposedPairedOp_commutator_fourierLp_neg_one_apply`, and rank-one theorems.
  - `\label{prop:2.6jun12}`, lines 444–450, `\label{prop:2.6Ajun12}` (lines 424–466):
    `pairedOp_mul_eq_mul_pairedOp_*`, `ker_pairedOp_commutator_*`,
    `transposedPairedOp_mul_eq_mul_transposedPairedOp_*`,
    `ker_transposedPairedOp_commutator_eq_comap`.

## Formalization Notes

- `eq:5aug2.8` (`main.tex:382`): the right-hand side writes $(a-b)(\bar z \bar{f_-})(0)$ without the
  outer complex conjugation on $(\bar z \bar{f_-})(0) = \overline{\widehat{f_-}(-1)}$.
  `errata_eq_2_9_conj_counterexample` witnesses the resulting sign discrepancy on $f = i e_{-1}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_14120

open Filter MeasureTheory Submodule TauCeti CircleHardy ContinuousLinearMap
open scoped ENNReal ComplexConjugate

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

private lemma proj_dualHankel (η : LinfT) (g : ↥hardySubmoduleᗮ) :
    hardySubmodule.starProjection (η • (g : L2T)) = (dualHankel η g : L2T) :=
  (coe_dualHankel_apply η g).symm

private lemma proj_hankel (η : LinfT) (f : HardySpace) :
    hardySubmoduleᗮ.starProjection (η • (f : L2T)) = (hankel η f : L2T) := by
  have hcoe : (hankel η f : L2T) =
      η • (f : L2T) - hardySubmodule.starProjection (η • (f : L2T)) :=
    coe_hankel_apply η f
  have hadd := hardySubmodule.starProjection_add_starProjection_orthogonal (η • (f : L2T))
  rw [hcoe]
  exact eq_sub_of_add_eq' hadd

private lemma eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero {a : LinfT}
    (ha : ∀ᵐ t ∂μT, a t ≠ 0) {f : L2T} (hf : a • f = 0) : f = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero] at hf ⊢
  filter_upwards [ha, hf, Lp.coeFn_lpSMul (r := 2) a f] with t hat hzt hsm
  rw [hsm, Pi.smul_apply', smul_eq_mul] at hzt
  exact (mul_eq_zero.mp hzt).resolve_left hat

private lemma ae_sub_ne_zero_of_ae_ne {a b : LinfT} (hab : ∀ᵐ t ∂μT, a t ≠ b t) :
    ∀ᵐ t ∂μT, (a - b) t ≠ 0 := by
  filter_upwards [hab, Lp.coeFn_sub a b] with t hne hsub
  rwa [hsub, Pi.sub_apply, sub_ne_zero]

private lemma ne_of_ae_ne {a b : LinfT} (hab : ∀ᵐ t ∂μT, a t ≠ b t) : a ≠ b := fun heq ↦ by
  subst heq; obtain ⟨t, ht⟩ := hab.exists; exact ht rfl

private lemma eq_of_orth_diff_eq_zero {u v : L2T} (hu : u ∈ hardySubmodule)
    (hv : v ∈ hardySubmoduleᗮ) (h : u - v = 0) : u = 0 ∧ v = 0 := by
  have h1 : hardySubmodule.starProjection (u - v) = 0 := by rw [h, map_zero]
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hu,
    starProjection_eq_zero_iff.mpr hv, sub_zero] at h1
  exact ⟨h1, by rwa [h1, zero_sub, neg_eq_zero] at h⟩

private lemma fourierLp_mul_fourierLp (m n : ℤ) :
    (fourierLp (T := 1) ∞ m * fourierLp (T := 1) ∞ n : LinfT) = fourierLp (T := 1) ∞ (m + n) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ m) (fourierLp (T := 1) ∞ n),
    coeFn_fourierLp (T := 1) ∞ m, coeFn_fourierLp (T := 1) ∞ n,
    coeFn_fourierLp (T := 1) ∞ (m + n)] with t hmul hm hn hmn
  rw [hmul, Pi.mul_apply, hm, hn, hmn, fourier_add]

private lemma fourierLp_zero_eq_one : (fourierLp (T := 1) ∞ 0 : LinfT) = 1 := by
  apply Lp.ext
  filter_upwards [coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ := μT)] with t h0 h1
  rw [h0, h1, Pi.one_apply, fourier_zero]

private lemma fourier_ne_zero' (n : ℤ) (t : UnitAddCircle) : fourier (T := 1) n t ≠ 0 := by
  intro h0
  have h1 : fourier (T := 1) (-n) t * fourier (T := 1) n t = 1 := by
    rw [← fourier_add, neg_add_cancel, fourier_zero]
  rw [h0, mul_zero] at h1; exact zero_ne_one h1

private lemma ae_ne_fourierLp_of_lt {m n : ℤ} (h : m < n) :
    ∀ᵐ t ∂μT, fourierLp (T := 1) ∞ m t ≠ fourierLp (T := 1) ∞ n t := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - m)
  have hk0 : k ≠ 0 := by omega
  have hne : (hardyBasis k - hardyBasis 0 : HardySpace) ≠ 0 := fun h0 ↦ hk0 <| by
    have hr := congrArg (fun x : HardySpace ↦ hardyBasis.repr x k) h0
    simp only [map_sub, HilbertBasis.repr_self, lp.coeFn_sub, Pi.sub_apply, lp.single_apply,
      map_zero, lp.coeFn_zero, Pi.zero_apply] at hr
    by_contra hkn; simp [hkn] at hr
  filter_upwards [HardySpace.ae_ne_zero hne,
    Lp.coeFn_sub (hardyBasis k : L2T) (hardyBasis 0 : L2T),
    coeFn_fourierLp (T := 1) 2 (k : ℤ), coeFn_fourierLp (T := 1) 2 0,
    coeFn_fourierLp (T := 1) ∞ m, coeFn_fourierLp (T := 1) ∞ n] with t hnz hsub hkt h0 hm hn
  have hnz' : (((hardyBasis k - hardyBasis 0 : HardySpace) : L2T) : UnitAddCircle → ℂ) t ≠ 0 := hnz
  rw [Submodule.coe_sub, hsub, Pi.sub_apply] at hnz'
  simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero] at hnz'
  rw [hkt, h0, fourier_zero] at hnz'
  rw [hm, hn]; intro heq; apply hnz'
  have hmul := congrArg (fourier (T := 1) (-m) t * ·) heq
  rw [← fourier_add, ← fourier_add, neg_add_cancel, fourier_zero,
    show -m + n = (k : ℤ) by omega] at hmul
  exact sub_eq_zero.mpr hmul.symm

private lemma fourierCoeff_lp_sub (u v : L2T) (n : ℤ) :
    fourierCoeff ((u - v : L2T) : UnitAddCircle → ℂ) n =
      fourierCoeff (u : UnitAddCircle → ℂ) n - fourierCoeff (v : UnitAddCircle → ℂ) n := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_sub u v), fourierCoeff, fourierCoeff, fourierCoeff]
  simp_rw [Pi.sub_apply, smul_sub]
  exact integral_sub (((Lp.memLp u).integrable one_le_two).fourier_smul (-n))
    (((Lp.memLp v).integrable one_le_two).fourier_smul (-n))

private lemma fourierCoeff_lp_smul_scalar (c : ℂ) (u : L2T) (n : ℤ) :
    fourierCoeff ((c • u : L2T) : UnitAddCircle → ℂ) n =
      c * fourierCoeff (u : UnitAddCircle → ℂ) n := by
  rw [fourierCoeff_congr_ae (Lp.coeFn_smul c u), fourierCoeff, fourierCoeff]
  simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]; exact integral_const_mul c _

private lemma fourierCoeff_basis0 (k : ℤ) (u : L2T)
    (hae : (u : UnitAddCircle → ℂ) =ᵐ[μT] fourier (T := 1) k) (n : ℤ) :
    fourierCoeff (u : UnitAddCircle → ℂ) n = if n = k then 1 else 0 := by
  rw [fourierCoeff_congr_ae hae]; simp [fourierCoeff_fourier, Pi.single_apply]

private lemma basis0_ae_ne_zero (k : ℤ) {u : L2T} (hae : u =ᵐ[μT] fourier (T := 1) k) :
    ∀ᵐ t ∂μT, u t ≠ 0 :=
  hae.mono fun t ht ↦ by rw [ht]; exact fourier_ne_zero' k t

/-! ### 1. Rank-One Shift Commutators and Conjugation Erratum Witness -/

private lemma starProjection_orthogonal_fourierLp_one_hardy (f : HardySpace) :
    hardySubmoduleᗮ.starProjection (fourierLp (T := 1) ∞ 1 • (f : L2T)) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero <| by
    rw [← coe_hardyShift_apply]; exact (hardyShift f).2

private lemma fourierLp_one_smul_orthogonal_sub_mem_orthogonal (f : ↥hardySubmoduleᗮ) :
    fourierLp (T := 1) ∞ 1 • (f : L2T) -
      coanalyticEvalInfty f • (hardyBasis 0 : L2T) ∈ hardySubmoduleᗮ := by
  rw [mem_hardySubmodule_orthogonal_iff]; intro n
  rw [fourierCoeff_lp_sub, fourierCoeff_fourierLp_smul, fourierCoeff_lp_smul_scalar,
    fourierCoeff_basis0 0 (hardyBasis 0 : L2T)
      (by simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]; exact coeFn_fourierLp 2 0),
    coanalyticEvalInfty_eq_fourierCoeff]
  cases n with
  | zero => simp
  | succ k =>
    have hk := (mem_hardySubmodule_orthogonal_iff (f : L2T)).mp f.2 k
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero, sub_zero,
      show ((k + 1 : ℕ) : ℤ) - 1 = k by omega, hk]

private lemma starProjection_fourierLp_one_orthogonal (f : ↥hardySubmoduleᗮ) :
    hardySubmodule.starProjection (fourierLp (T := 1) ∞ 1 • (f : L2T)) =
      coanalyticEvalInfty f • (hardyBasis 0 : L2T) := by
  have h0 : hardySubmodule.starProjection (fourierLp (T := 1) ∞ 1 • (f : L2T) -
      coanalyticEvalInfty f • (hardyBasis 0 : L2T)) = 0 :=
    starProjection_eq_zero_iff.mpr (fourierLp_one_smul_orthogonal_sub_mem_orthogonal f)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, Submodule.starProjection_eq_self_iff.mpr (hardySubmodule.smul_mem _ (hardyBasis 0).2)]

private lemma fourierLp_neg_one_smul_orthogonal_mem_orthogonal (f : ↥hardySubmoduleᗮ) :
    fourierLp (T := 1) ∞ (-1) • (f : L2T) ∈ hardySubmoduleᗮ := by
  rw [mem_hardySubmodule_orthogonal_iff]; intro n; rw [fourierCoeff_fourierLp_smul]
  exact (mem_hardySubmodule_orthogonal_iff (f : L2T)).mp f.2 (n + 1)

private lemma starProjection_fourierLp_neg_one_orthogonal (f : ↥hardySubmoduleᗮ) :
    hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-1) • (f : L2T)) = 0 :=
  starProjection_eq_zero_iff.mpr (fourierLp_neg_one_smul_orthogonal_mem_orthogonal f)

private lemma fourierLp_neg_one_smul_hardy_sub_mem_hardy (f : HardySpace) :
    fourierLp (T := 1) ∞ (-1) • (f : L2T) -
      f.diskFunction 0 • (negativeHardyBasis 0 : L2T) ∈ hardySubmodule := by
  rw [mem_hardySubmodule_iff]; intro n hn
  rw [fourierCoeff_lp_sub, fourierCoeff_fourierLp_smul, fourierCoeff_lp_smul_scalar,
    fourierCoeff_basis0 (-1) (negativeHardyBasis 0 : L2T)
      (by simp only [coe_negativeHardyBasis, coe_fourierBasis, Nat.cast_zero, neg_zero, zero_sub]
          exact coeFn_fourierLp 2 (-1)),
    HardySpace.diskFunction_apply_zero]
  by_cases hn1 : n = -1
  · subst hn1; simp
  · rw [HardySpace.fourierCoeff_eq_zero f (by omega), ite_eq_right_iff.mpr (fun h ↦ (hn1 h).elim),
      mul_zero, sub_self]

private lemma starProjection_orthogonal_fourierLp_neg_one_hardy (f : HardySpace) :
    hardySubmoduleᗮ.starProjection (fourierLp (T := 1) ∞ (-1) • (f : L2T)) =
      f.diskFunction 0 • (negativeHardyBasis 0 : L2T) := by
  have h0 : hardySubmoduleᗮ.starProjection (fourierLp (T := 1) ∞ (-1) • (f : L2T) -
      f.diskFunction 0 • (negativeHardyBasis 0 : L2T)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero
      (fourierLp_neg_one_smul_hardy_sub_mem_hardy f)
  rw [map_sub, sub_eq_zero] at h0
  rw [h0, Submodule.starProjection_eq_self_iff.mpr
    (hardySubmoduleᗮ.smul_mem _ (negativeHardyBasis 0).2)]

/-- Explicit rank-one formula for $[S_{a,b}, M_z]$:
$(S_{a,b} z - z S_{a,b}) f = \overline{(\bar z \overline{f_-})(0)} (a - b) e_0$. -/
theorem pairedOp_commutator_fourierLp_one_apply
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) -
      Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) ∘L pairedOp a b) f =
      coanalyticEvalInfty
        ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ •
        ((a - b) • (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  let f_p : HardySpace := ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  let f_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f)
    (pairedOp_commutator a b (fourierLp (T := 1) ∞ 1) (fourierLp (T := 1) ∞ 1))
  rw [pairedOp_self, sub_self, Lp.multiplicationOperator_zero, ContinuousLinearMap.zero_comp,
    sub_zero] at hcomm
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply]
    at hcomm ⊢
  rw [hcomm]
  change (a - b) • (hardySubmodule.starProjection (fourierLp (T := 1) ∞ 1 • (f_m : L2T)) -
      hardySubmoduleᗮ.starProjection (fourierLp (T := 1) ∞ 1 • (f_p : L2T))) = _
  rw [starProjection_fourierLp_one_orthogonal f_m,
    starProjection_orthogonal_fourierLp_one_hardy f_p, sub_zero, lpSMul_smul_scalar]

/-- Counterexample showing that omitting the outer conjugation on $(\bar z \overline{f_-})(0)$
in $[S_{a,b}, M_z](f)$ fails for $(a, b) = (z, 1)$ and $f = i e_{-1}$. -/
theorem errata_eq_2_9_conj_counterexample :
    let a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ 1
    let b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := 1
    let f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      Complex.I • (negativeHardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    IsNondegeneratePair a b ∧
      (pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) ∘L pairedOp a b) f ≠
        (coanalyticConjFlip ⟨hardySubmoduleᗮ.starProjection f,
          Submodule.starProjection_apply_mem _ f⟩).diskFunction 0 •
          ((a - b) • (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  intro a b f
  have hab_ae : ∀ᵐ t ∂μT, a t ≠ b t := by
    filter_upwards [ae_ne_fourierLp_of_lt (m := 0) (n := 1) (by omega),
      coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht h0 h1 heq
    rw [h0, fourier_zero] at ht
    rw [h1, Pi.one_apply] at heq
    exact ht heq.symm
  have hab_ne : a ≠ b := ne_of_ae_ne hab_ae
  refine ⟨isNondegeneratePair_iff.mpr ⟨isStandingPair_iff.mpr
    ⟨(coeFn_fourierLp (T := 1) ∞ 1).mono fun _ ht ↦ by rw [ht]; exact fourier_ne_zero' _ _,
     (Lp.coeFn_one (E := ℂ) (μ := μT)).mono fun _ ht ↦ by rw [ht]; norm_num, Or.inr hab_ae⟩,
    hab_ne⟩, ?_⟩
  rw [pairedOp_commutator_fourierLp_one_apply]
  have hp_f : (⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ :
      ↥hardySubmoduleᗮ) = Complex.I • negativeHardyBasis 0 :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr
      (hardySubmoduleᗮ.smul_mem _ (negativeHardyBasis 0).2))
  rw [hp_f, coanalyticConjFlip_smul, coanalyticConjFlip_negativeHardyBasis,
    HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
    coanalyticEvalInfty_def, coanalyticConjFlip_smul, coanalyticConjFlip_negativeHardyBasis,
    HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis, pow_zero, mul_one,
    Complex.conj_I, map_neg, Complex.conj_I, neg_neg]
  intro heq
  have hsub := congrArg (fun x : L2T ↦ x - (-Complex.I) • ((a - b) • (hardyBasis 0 : L2T))) heq
  rw [sub_self, ← sub_smul, sub_neg_eq_add] at hsub
  have he0_ae : ∀ᵐ t ∂μT, (hardyBasis 0 : L2T) t ≠ 0 :=
    basis0_ae_ne_zero 0
      (by simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]; exact coeFn_fourierLp 2 0)
  have h0_smul : (a - b) • (hardyBasis 0 : L2T) = 0 := (smul_eq_zero.mp hsub).resolve_left <| by
    intro h0; have him := congrArg Complex.im h0; simp at him
  rw [Lp.eq_zero_iff_ae_eq_zero] at h0_smul
  apply hab_ne; apply Lp.ext
  filter_upwards [he0_ae, h0_smul, Lp.coeFn_lpSMul (r := 2) (a - b) (hardyBasis 0 : L2T),
    Lp.coeFn_sub a b] with t he0 h0 hsm hsub'
  rw [hsm, Pi.smul_apply', smul_eq_mul] at h0
  rw [← sub_eq_zero, ← Pi.sub_apply, ← hsub']
  exact (mul_eq_zero.mp h0).resolve_right he0

/-- Explicit rank-one formula for $[S_{a,b}, M_{\bar z}]$:
$(S_{a,b} \bar z - \bar z S_{a,b}) f = f_+(0) (b - a) e_{-1}$. -/
theorem pairedOp_commutator_fourierLp_neg_one_apply
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) -
      Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) ∘L pairedOp a b) f =
      HardySpace.diskFunction ⟨hardySubmodule.starProjection f,
          Submodule.starProjection_apply_mem _ f⟩ 0 •
        ((b - a) • (negativeHardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  let f_p : HardySpace := ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  let f_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f)
    (pairedOp_commutator a b (fourierLp (T := 1) ∞ (-1)) (fourierLp (T := 1) ∞ (-1)))
  rw [pairedOp_self, sub_self, Lp.multiplicationOperator_zero, ContinuousLinearMap.zero_comp,
    sub_zero] at hcomm
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply]
    at hcomm ⊢
  rw [hcomm]
  change (a - b) • (hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-1) • (f_m : L2T)) -
      hardySubmoduleᗮ.starProjection (fourierLp (T := 1) ∞ (-1) • (f_p : L2T))) = _
  rw [starProjection_fourierLp_neg_one_orthogonal f_m,
    starProjection_orthogonal_fourierLp_neg_one_hardy f_p, zero_sub, lpSMul_neg,
    lpSMul_smul_scalar, ← smul_neg, ← neg_lpSMul, neg_sub]

/-- Explicit rank-one formula for $[\Sigma_{a,b}, M_z]$:
$(\Sigma_{a,b} z - z \Sigma_{a,b}) f = [z P^-((a - b) f)](\infty) e_0$. -/
theorem transposedPairedOp_commutator_fourierLp_one_apply
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (transposedPairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) -
      Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) ∘L transposedPairedOp a b) f =
      coanalyticEvalInfty
        ⟨hardySubmoduleᗮ.starProjection ((a - b) • f), Submodule.starProjection_apply_mem _ _⟩ •
        (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  let g_p : HardySpace :=
    ⟨hardySubmodule.starProjection ((a - b) • f), Submodule.starProjection_apply_mem _ _⟩
  let g_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection ((a - b) • f), Submodule.starProjection_apply_mem _ _⟩
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f)
    (transposedPairedOp_commutator a b (fourierLp (T := 1) ∞ 1) (fourierLp (T := 1) ∞ 1))
  rw [transposedPairedOp_self, sub_self, Lp.multiplicationOperator_zero,
    ContinuousLinearMap.comp_zero, sub_zero] at hcomm
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply]
    at hcomm ⊢
  rw [hcomm]
  change hardySubmodule.starProjection (fourierLp (T := 1) ∞ 1 • (g_m : L2T)) -
      hardySubmoduleᗮ.starProjection (fourierLp (T := 1) ∞ 1 • (g_p : L2T)) = _
  rw [starProjection_fourierLp_one_orthogonal g_m,
    starProjection_orthogonal_fourierLp_one_hardy g_p, sub_zero]

/-- Explicit rank-one formula for $[\Sigma_{a,b}, M_{\bar z}]$:
$(\Sigma_{a,b} \bar z - \bar z \Sigma_{a,b}) f = -[P^+((a - b) f)](0) e_{-1}$. -/
theorem transposedPairedOp_commutator_fourierLp_neg_one_apply
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (transposedPairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) -
      Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) ∘L
        transposedPairedOp a b) f =
      -(HardySpace.diskFunction ⟨hardySubmodule.starProjection ((a - b) • f),
          Submodule.starProjection_apply_mem _ _⟩ 0) •
        (negativeHardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  let g_p : HardySpace :=
    ⟨hardySubmodule.starProjection ((a - b) • f), Submodule.starProjection_apply_mem _ _⟩
  let g_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection ((a - b) • f), Submodule.starProjection_apply_mem _ _⟩
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f)
    (transposedPairedOp_commutator a b (fourierLp (T := 1) ∞ (-1)) (fourierLp (T := 1) ∞ (-1)))
  rw [transposedPairedOp_self, sub_self, Lp.multiplicationOperator_zero,
    ContinuousLinearMap.comp_zero, sub_zero] at hcomm
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply]
    at hcomm ⊢
  rw [hcomm]
  change hardySubmodule.starProjection (fourierLp (T := 1) ∞ (-1) • (g_m : L2T)) -
      hardySubmoduleᗮ.starProjection (fourierLp (T := 1) ∞ (-1) • (g_p : L2T)) = _
  rw [starProjection_fourierLp_neg_one_orthogonal g_m,
    starProjection_orthogonal_fourierLp_neg_one_hardy g_p, zero_sub, neg_smul]

private lemma finrank_range_eq_one_of_eq_span_singleton {T : L2T →L[ℂ] L2T} {v : L2T}
    (hv : v ≠ 0) (hmem : ∀ f : L2T, ∃ c : ℂ, T f = c • v)
    (hsurj : ∃ f : L2T, T f = v) :
    Module.finrank ℂ (LinearMap.range (T : L2T →ₗ[ℂ] L2T)) = 1 := by
  have hrange : LinearMap.range (T : L2T →ₗ[ℂ] L2T) = ℂ ∙ v := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩; obtain ⟨c, hc⟩ := hmem f
      exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]; exact hsurj
  rw [hrange]; exact finrank_span_singleton hv

private lemma smul_basis_ne_zero {d : LinfT} (hd : d ≠ 0) {v : L2T}
    (hv_ae : ∀ᵐ t ∂μT, v t ≠ 0) : d • v ≠ 0 := fun h0 ↦ hd <| Lp.ext <| by
  rw [Lp.eq_zero_iff_ae_eq_zero] at h0
  filter_upwards [h0, Lp.coeFn_lpSMul (r := 2) d v, hv_ae, Lp.coeFn_zero ℂ ∞ μT]
    with t hz hsm hne h0inf
  rw [hsm, Pi.smul_apply', smul_eq_mul] at hz; rw [h0inf, Pi.zero_apply]
  exact (mul_eq_zero.mp hz).resolve_right hne

private lemma integral_norm_sq_ne_zero_of_ne_zero {d : LinfT} (hd : d ≠ 0) :
    ∫ t : UnitAddCircle, ‖d t‖ ^ 2 ∂μT ≠ 0 := fun hint ↦ by
  have h1 : ((hardyBasis 0 : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun _ ↦ (1 : ℂ) := by
    simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]
    exact (coeFn_fourierLp (T := 1) 2 0).mono fun _ ht ↦ by rw [ht, fourier_zero]
  have hdv_ne : d • (hardyBasis 0 : L2T) ≠ 0 :=
    smul_basis_ne_zero hd (h1.mono fun _ ht ↦ by rw [ht]; exact one_ne_zero)
  have hint0 : ∫ t : UnitAddCircle, ‖(d • (hardyBasis 0 : L2T) : L2T) t‖ ^ 2 ∂μT = 0 := by
    have hae : (fun t : UnitAddCircle ↦ ‖(d • (hardyBasis 0 : L2T) : L2T) t‖ ^ 2) =ᵐ[μT]
        fun t : UnitAddCircle ↦ ‖d t‖ ^ 2 := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) d (hardyBasis 0 : L2T), h1] with t hsm h1t
      rw [hsm, Pi.smul_apply', smul_eq_mul, h1t, mul_one]
    rw [integral_congr_ae hae, hint]
  have hint_ae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((Lp.memLp (d • (hardyBasis 0 : L2T) : L2T)).integrable_norm_pow (by norm_num))).mp hint0
  apply hdv_ne; apply Lp.ext
  filter_upwards [hint_ae, Lp.coeFn_zero ℂ 2 μT] with t ht h0
  rw [h0, Pi.zero_apply]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)

/-- Whenever $a \ne b$, the commutator $[S_{a,b}, M_z]$ has rank $1$. -/
theorem finrank_range_pairedOp_commutator_fourierLp_one
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hab : a ≠ b) :
    Module.finrank ℂ (LinearMap.range
      ((pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) ∘L pairedOp a b :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) = 1 := by
  refine finrank_range_eq_one_of_eq_span_singleton
    (smul_basis_ne_zero (sub_ne_zero.mpr hab) (basis0_ae_ne_zero 0 (by
      simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]; exact coeFn_fourierLp 2 0)))
    (fun f ↦ ⟨_, pairedOp_commutator_fourierLp_one_apply a b f⟩) ⟨(negativeHardyBasis 0 : L2T), ?_⟩
  rw [pairedOp_commutator_fourierLp_one_apply]
  have hp : (⟨hardySubmoduleᗮ.starProjection (negativeHardyBasis 0 : L2T),
      Submodule.starProjection_apply_mem _ _⟩ : ↥hardySubmoduleᗮ) = negativeHardyBasis 0 :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (negativeHardyBasis 0).2)
  rw [hp, coanalyticEvalInfty_def, coanalyticConjFlip_negativeHardyBasis,
    HardySpace.diskFunction_hardyBasis, pow_zero, map_one, one_smul]

/-- Whenever $a \ne b$, the commutator $[S_{a,b}, M_{\bar z}]$ has rank $1$. -/
theorem finrank_range_pairedOp_commutator_fourierLp_neg_one
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hab : a ≠ b) :
    Module.finrank ℂ (LinearMap.range
      ((pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) ∘L pairedOp a b :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) = 1 := by
  refine finrank_range_eq_one_of_eq_span_singleton
    (smul_basis_ne_zero (sub_ne_zero.mpr hab.symm) (basis0_ae_ne_zero (-1) (by
      simp only [coe_negativeHardyBasis, coe_fourierBasis, Nat.cast_zero, neg_zero, zero_sub]
      exact coeFn_fourierLp 2 (-1))))
    (fun f ↦ ⟨_, pairedOp_commutator_fourierLp_neg_one_apply a b f⟩) ⟨(hardyBasis 0 : L2T), ?_⟩
  rw [pairedOp_commutator_fourierLp_neg_one_apply]
  have hp : (⟨hardySubmodule.starProjection (hardyBasis 0 : L2T),
      Submodule.starProjection_apply_mem _ _⟩ : HardySpace) = hardyBasis 0 :=
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (hardyBasis 0).2)
  rw [hp, HardySpace.diskFunction_hardyBasis, pow_zero, one_smul]

private lemma fourierCoeff_proj_eq (x : L2T) (n : ℤ) :
    (0 ≤ n → fourierCoeff (hardySubmodule.starProjection x : L2T) n =
        fourierCoeff (x : L2T) n) ∧
      (n < 0 → fourierCoeff (hardySubmoduleᗮ.starProjection x : L2T) n =
        fourierCoeff (x : L2T) n) := by
  have hsum : (x : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ (hardySubmodule.starProjection x : L2T) t +
        (hardySubmoduleᗮ.starProjection x : L2T) t := by
    filter_upwards [Lp.coeFn_add (hardySubmodule.starProjection x)
      (hardySubmoduleᗮ.starProjection x)] with t ht
    have hadd := congrFun (congrArg (fun u : L2T ↦ (u : UnitAddCircle → ℂ))
      (hardySubmodule.starProjection_add_starProjection_orthogonal x).symm) t
    exact hadd.trans ht
  have hint : fourierCoeff (x : L2T) n =
      fourierCoeff (hardySubmodule.starProjection x : L2T) n +
        fourierCoeff (hardySubmoduleᗮ.starProjection x : L2T) n := by
    rw [fourierCoeff_congr_ae hsum, fourierCoeff, fourierCoeff, fourierCoeff]
    simp_rw [smul_add]
    exact integral_add (((Lp.memLp _).integrable one_le_two).fourier_smul (-n))
      (((Lp.memLp _).integrable one_le_two).fourier_smul (-n))
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hm0 := (mem_hardySubmodule_orthogonal_iff _).mp (Submodule.starProjection_apply_mem _ x) k
    rw [hint, hm0, add_zero]
  · have hp0 : fourierCoeff (hardySubmodule.starProjection x : L2T) n = 0 := by
      rw [fourierCoeff_hardySubmodule_starProjection, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    rw [hint, hp0, zero_add]

/-- Whenever $a \ne b$, the commutator $[\Sigma_{a,b}, M_z]$ has rank $1$. -/
theorem finrank_range_transposedPairedOp_commutator_fourierLp_one
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hab : a ≠ b) :
    Module.finrank ℂ (LinearMap.range
      ((transposedPairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) ∘L transposedPairedOp a b :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) = 1 := by
  let f₀ : L2T := star (a - b) • (negativeHardyBasis 0 : L2T)
  let c0 := coanalyticEvalInfty
    ⟨hardySubmoduleᗮ.starProjection ((a - b) • f₀), Submodule.starProjection_apply_mem _ _⟩
  have hcoeff_ne : c0 ≠ 0 := by
    dsimp only [c0]; rw [coanalyticEvalInfty_eq_fourierCoeff]
    change fourierCoeff (hardySubmoduleᗮ.starProjection ((a - b) • f₀) : L2T) (-1) ≠ 0
    rw [(fourierCoeff_proj_eq ((a - b) • f₀) (-1)).2 (by omega)]
    have hae : (((a - b) • f₀ : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
        fun t ↦ ((‖(a - b) t‖ ^ 2 : ℝ) : ℂ) * (negativeHardyBasis 0 : L2T) t := by
      dsimp only [f₀]; rw [lpSMul_lpSMul]
      filter_upwards [
        Lp.coeFn_lpSMul (r := 2) ((a - b) * star (a - b)) (negativeHardyBasis 0 : L2T),
        Lp.coeFn_mul (a - b) (star (a - b)), Lp.coeFn_star (a - b)] with t hsm hmul hst
      rw [hsm, Pi.smul_apply', smul_eq_mul, hmul, Pi.mul_apply, hst, Pi.star_apply,
        RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [fourierCoeff_congr_ae hae, fourierCoeff]
    have hint_eq : (∫ t : UnitAddCircle, fourier (T := 1) (-(-1 : ℤ)) t •
        (((‖(a - b) t‖ ^ 2 : ℝ) : ℂ) * (negativeHardyBasis 0 : L2T) t) ∂μT) =
        ∫ t : UnitAddCircle, ((‖(a - b) t‖ ^ 2 : ℝ) : ℂ) ∂μT := by
      refine integral_congr_ae ?_
      have hnb : ((negativeHardyBasis 0 : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
          fourier (T := 1) (-1 : ℤ) := by
        simp only [coe_negativeHardyBasis, coe_fourierBasis, Nat.cast_zero, neg_zero, zero_sub]
        exact coeFn_fourierLp (T := 1) 2 (-1)
      filter_upwards [hnb] with t ht
      rw [smul_eq_mul, neg_neg, ht, ← mul_assoc, mul_right_comm, ← fourier_add, add_neg_cancel,
        fourier_zero, one_mul]
    rw [hint_eq, integral_complex_ofReal]
    exact fun h0 ↦ integral_norm_sq_ne_zero_of_ne_zero (sub_ne_zero.mpr hab)
      (Complex.ofReal_eq_zero.mp h0)
  refine finrank_range_eq_one_of_eq_span_singleton
    (fun h0 ↦ by
      have h0' : (hardyBasis 0 : HardySpace) = 0 := Subtype.ext h0
      have hr := congrArg (fun x : HardySpace ↦ hardyBasis.repr x 0) h0'
      simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_self,
        lp.single_apply] at hr
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hr.symm))
    (fun f ↦ ⟨_, transposedPairedOp_commutator_fourierLp_one_apply a b f⟩) ⟨c0⁻¹ • f₀, ?_⟩
  rw [map_smul, transposedPairedOp_commutator_fourierLp_one_apply, smul_smul,
    inv_mul_cancel₀ hcoeff_ne, one_smul]

/-- Whenever $a \ne b$, the commutator $[\Sigma_{a,b}, M_{\bar z}]$ has rank $1$. -/
theorem finrank_range_transposedPairedOp_commutator_fourierLp_neg_one
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hab : a ≠ b) :
    Module.finrank ℂ (LinearMap.range
      ((transposedPairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) ∘L
          transposedPairedOp a b :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) = 1 := by
  let f₀ : L2T := star (a - b) • (hardyBasis 0 : L2T)
  let c0 := -(HardySpace.diskFunction ⟨hardySubmodule.starProjection ((a - b) • f₀),
    Submodule.starProjection_apply_mem _ _⟩ 0)
  have hcoeff_ne : c0 ≠ 0 := by
    dsimp only [c0]; rw [neg_ne_zero, HardySpace.diskFunction_apply_zero]
    change fourierCoeff (hardySubmodule.starProjection ((a - b) • f₀) : L2T) 0 ≠ 0
    rw [(fourierCoeff_proj_eq ((a - b) • f₀) 0).1 le_rfl]
    have hae : (((a - b) • f₀ : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
        fun t ↦ ((‖(a - b) t‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [f₀]; rw [lpSMul_lpSMul]
      have hhb0 : ((hardyBasis 0 : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] fun _ ↦ (1 : ℂ) := by
        simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]
        exact (coeFn_fourierLp (T := 1) 2 0).mono fun _ ht ↦ by rw [ht, fourier_zero]
      filter_upwards [Lp.coeFn_lpSMul (r := 2) ((a - b) * star (a - b)) (hardyBasis 0 : L2T),
        Lp.coeFn_mul (a - b) (star (a - b)), Lp.coeFn_star (a - b), hhb0]
        with t hsm hmul hst h1
      rw [hsm, Pi.smul_apply', smul_eq_mul, hmul, Pi.mul_apply, hst, Pi.star_apply,
        RCLike.star_def, Complex.mul_conj, h1, mul_one, Complex.normSq_eq_norm_sq]
    rw [fourierCoeff_congr_ae hae, fourierCoeff]
    have hint_eq : (∫ t : UnitAddCircle, fourier (T := 1) (-0 : ℤ) t •
        ((‖(a - b) t‖ ^ 2 : ℝ) : ℂ) ∂μT) =
        ∫ t : UnitAddCircle, ((‖(a - b) t‖ ^ 2 : ℝ) : ℂ) ∂μT := by
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [neg_zero, fourier_zero, smul_eq_mul, one_mul]
    rw [hint_eq, integral_complex_ofReal]
    exact fun h0 ↦ integral_norm_sq_ne_zero_of_ne_zero (sub_ne_zero.mpr hab)
      (Complex.ofReal_eq_zero.mp h0)
  refine finrank_range_eq_one_of_eq_span_singleton
    (fun h0 ↦ by
      have h0' : (negativeHardyBasis 0 : ↥hardySubmoduleᗮ) = 0 := Subtype.ext h0
      have hr := congrArg (fun x : ↥hardySubmoduleᗮ ↦ negativeHardyBasis.repr x 0) h0'
      simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_self,
        lp.single_apply] at hr
      exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hr.symm))
    (fun f ↦ ⟨_, transposedPairedOp_commutator_fourierLp_neg_one_apply a b f⟩) ⟨c0⁻¹ • f₀, ?_⟩
  rw [map_smul, transposedPairedOp_commutator_fourierLp_neg_one_apply, smul_smul,
    inv_mul_cancel₀ hcoeff_ne, one_smul]

/-! ### 2. Multiplier Intertwining Kernels -/

private lemma smul_starProj_sub_starProj_smul (η : LinfT) (f : L2T) :
    η • hardySubmodule.starProjection f - hardySubmodule.starProjection (η • f) =
      (hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ : L2T) -
        (dualHankel η ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ :
          L2T) := by
  have hsplit :
      η • f = η • hardySubmodule.starProjection f + η • hardySubmoduleᗮ.starProjection f := by
    rw [← lpSMul_add, hardySubmodule.starProjection_add_starProjection_orthogonal]
  have h1 : hardySubmodule.starProjection (η • f) =
      hardySubmodule.starProjection (η • hardySubmodule.starProjection f) +
        (dualHankel η ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ :
          L2T) := by
    rw [hsplit, map_add, coe_dualHankel_apply]
  have h2 : η • hardySubmodule.starProjection f -
      hardySubmodule.starProjection (η • hardySubmodule.starProjection f) =
      (hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ : L2T) :=
    (coe_hankel_apply η ⟨hardySubmodule.starProjection f,
      Submodule.starProjection_apply_mem _ f⟩).symm
  rw [h1, ← h2]; abel

private lemma smul_starProjOrth_sub_starProjOrth_smul (η : LinfT) (f : L2T) :
    η • hardySubmoduleᗮ.starProjection f - hardySubmoduleᗮ.starProjection (η • f) =
      (dualHankel η ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ :
        L2T) -
        (hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ :
          L2T) := by
  have horth : ∀ x : L2T,
      hardySubmoduleᗮ.starProjection x = x - hardySubmodule.starProjection x :=
    fun x ↦ eq_sub_of_add_eq' (hardySubmodule.starProjection_add_starProjection_orthogonal x)
  have h2 := smul_starProj_sub_starProj_smul η f
  conv_lhs => rw [horth f, horth (η • f), lpSMul_sub]
  have hneg : -(η • hardySubmodule.starProjection f - hardySubmodule.starProjection (η • f)) =
      (dualHankel η ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ :
        L2T) -
        (hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ :
          L2T) := by
    rw [h2, neg_sub]
  calc (η • f - η • hardySubmodule.starProjection f) -
        (η • f - hardySubmodule.starProjection (η • f))
      = -(η • hardySubmodule.starProjection f - hardySubmodule.starProjection (η • f)) := by abel
    _ = _ := hneg

/-- When $a - b \ne 0$ a.e., $\eta S_{a,b} f = S_{a,b}(\eta f)$ iff $f_+ \in \ker H_\eta$ and
$f_- \in \ker \tilde H_\eta$. -/
theorem pairedOp_mul_eq_mul_pairedOp_iff_hankel
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    η • pairedOp a b f = pairedOp a b (η • f) ↔
      hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0 ∧
      dualHankel η ⟨hardySubmoduleᗮ.starProjection f,
        Submodule.starProjection_apply_mem _ f⟩ = 0 := by
  let f_p : HardySpace := ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  let f_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩
  have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f) (pairedOp_commutator a b η η)
  rw [pairedOp_self, sub_self, Lp.multiplicationOperator_zero, ContinuousLinearMap.zero_comp,
    sub_zero] at hcomm
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply] at hcomm
  have hrhs : (a - b) • (hardySubmodule.starProjection (η • hardySubmoduleᗮ.starProjection f) -
      hardySubmoduleᗮ.starProjection (η • hardySubmodule.starProjection f)) =
      (a - b) • ((dualHankel η f_m : L2T) - (hankel η f_p : L2T)) := by
    change (a - b) • (hardySubmodule.starProjection (η • (f_m : L2T)) -
      hardySubmoduleᗮ.starProjection (η • (f_p : L2T))) = _
    rw [proj_dualHankel, proj_hankel]
  rw [hrhs] at hcomm
  rw [eq_comm, ← sub_eq_zero, hcomm]
  constructor
  · intro h0
    have hdiff := eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero (ae_sub_ne_zero_of_ae_ne hab) h0
    have hpair := eq_of_orth_diff_eq_zero (dualHankel η f_m).2 (hankel η f_p).2 hdiff
    exact ⟨Subtype.ext hpair.2, Subtype.ext hpair.1⟩
  · rintro ⟨hh, hdh⟩
    change (a - b) • ((dualHankel η f_m : L2T) - (hankel η f_p : L2T)) = 0
    rw [hh, hdh, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, sub_self, lpSMul_zero]

/-- When $a - b \ne 0$ a.e., $\eta S_{a,b} f = S_{a,b}(\eta f)$ iff
$\eta P^+ f \in H^2_+$ and $\eta P^- f \in H^2_-$. -/
theorem pairedOp_mul_eq_mul_pairedOp_iff_mem
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    η • pairedOp a b f = pairedOp a b (η • f) ↔
      η • hardySubmodule.starProjection f ∈ hardySubmodule ∧
      η • hardySubmoduleᗮ.starProjection f ∈ hardySubmoduleᗮ := by
  rw [pairedOp_mul_eq_mul_pairedOp_iff_hankel hab η f]
  have h1 : hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0 ↔
      η • hardySubmodule.starProjection f ∈ hardySubmodule := by
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero, coe_hankel_apply, sub_eq_zero, eq_comm,
      Submodule.starProjection_eq_self_iff]
  have h2 :
      dualHankel η ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0 ↔
      η • hardySubmoduleᗮ.starProjection f ∈ hardySubmoduleᗮ := by
    rw [Subtype.ext_iff, ZeroMemClass.coe_zero, coe_dualHankel_apply, starProjection_eq_zero_iff]
  exact and_congr h1 h2

/-- When $a - b \ne 0$ a.e., $\eta S_{a,b} f = S_{a,b}(\eta f)$ iff
$\eta P^+ f = P^+(\eta f)$. -/
theorem pairedOp_mul_eq_mul_pairedOp_iff_starProjection
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    η • pairedOp a b f = pairedOp a b (η • f) ↔
      η • hardySubmodule.starProjection f = hardySubmodule.starProjection (η • f) := by
  rw [pairedOp_mul_eq_mul_pairedOp_iff_hankel hab η f]
  conv_rhs => rw [← sub_eq_zero, smul_starProj_sub_starProj_smul]
  constructor
  · rintro ⟨hh, hdh⟩; rw [hh, hdh, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, sub_self]
  · intro h
    have hpair := eq_of_orth_diff_eq_zero (dualHankel η _).2 (hankel η _).2
      (neg_eq_zero.mp (by rw [neg_sub]; exact h))
    exact ⟨Subtype.ext hpair.2, Subtype.ext hpair.1⟩

/-- When $a - b \ne 0$ a.e., $\eta S_{a,b} f = S_{a,b}(\eta f)$ iff
$\eta P^- f = P^-(\eta f)$. -/
theorem pairedOp_mul_eq_mul_pairedOp_iff_starProjection_orthogonal
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    η • pairedOp a b f = pairedOp a b (η • f) ↔
      η • hardySubmoduleᗮ.starProjection f = hardySubmoduleᗮ.starProjection (η • f) := by
  rw [pairedOp_mul_eq_mul_pairedOp_iff_hankel hab η f]
  conv_rhs => rw [← sub_eq_zero, smul_starProjOrth_sub_starProjOrth_smul]
  constructor
  · rintro ⟨hh, hdh⟩; rw [hh, hdh, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, sub_self]
  · intro h
    have hpair := eq_of_orth_diff_eq_zero (dualHankel η _).2 (hankel η _).2 h
    exact ⟨Subtype.ext hpair.2, Subtype.ext hpair.1⟩

/-- Equivalence list characterizing $\eta S_{a,b} f = S_{a,b}(\eta f)$ when $a - b \ne 0$ a.e. -/
theorem pairedOp_mul_eq_mul_pairedOp_tfae
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    List.TFAE
      [η • pairedOp a b f = pairedOp a b (η • f),
       hankel η ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0 ∧
         dualHankel η ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ =
           0,
       η • hardySubmodule.starProjection f ∈ hardySubmodule ∧
         η • hardySubmoduleᗮ.starProjection f ∈ hardySubmoduleᗮ,
       η • hardySubmodule.starProjection f = hardySubmodule.starProjection (η • f),
       η • hardySubmoduleᗮ.starProjection f = hardySubmoduleᗮ.starProjection (η • f)] := by
  tfae_have 1 ↔ 2 := pairedOp_mul_eq_mul_pairedOp_iff_hankel hab η f
  tfae_have 1 ↔ 3 := pairedOp_mul_eq_mul_pairedOp_iff_mem hab η f
  tfae_have 1 ↔ 4 := pairedOp_mul_eq_mul_pairedOp_iff_starProjection hab η f
  tfae_have 1 ↔ 5 := pairedOp_mul_eq_mul_pairedOp_iff_starProjection_orthogonal hab η f
  tfae_finish

/-- Submodule equality $\ker [S_{a,b}, M_\eta] = \ker H_\eta \oplus \ker \tilde H_\eta$ whenever
$a - b \ne 0$ a.e. -/
theorem ker_pairedOp_commutator_eq_sup
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearMap.ker (pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) η -
        Lp.multiplicationOperator (E := ℂ) η ∘L pairedOp a b).toLinearMap =
      (LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
        (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap := by
  ext f
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply, sub_eq_zero, eq_comm,
    pairedOp_mul_eq_mul_pairedOp_iff_hankel hab η f, Submodule.mem_sup]
  constructor
  · rintro ⟨hh, hdh⟩
    refine ⟨hardySubmodule.starProjection f,
      ⟨⟨_, Submodule.starProjection_apply_mem _ f⟩, hh, rfl⟩,
      hardySubmoduleᗮ.starProjection f,
      ⟨⟨_, Submodule.starProjection_apply_mem _ f⟩, hdh, rfl⟩,
      hardySubmodule.starProjection_add_starProjection_orthogonal f⟩
  · rintro ⟨x, ⟨x', hx', rfl⟩, y, ⟨y', hy', rfl⟩, rfl⟩
    simp only [ContinuousLinearMap.coe_coe, Submodule.subtypeL_apply]
    have hx_proj : hardySubmodule.starProjection ((x' : L2T) + (y' : L2T)) = (x' : L2T) := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr x'.2,
        starProjection_eq_zero_iff.mpr y'.2, add_zero]
    have hy_proj : hardySubmoduleᗮ.starProjection ((x' : L2T) + (y' : L2T)) = (y' : L2T) := by
      rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero x'.2,
        Submodule.starProjection_eq_self_iff.mpr y'.2, zero_add]
    have h1 : (⟨hardySubmodule.starProjection ((x' : L2T) + (y' : L2T)),
        Submodule.starProjection_apply_mem _ _⟩ : HardySpace) = x' := Subtype.ext hx_proj
    have h2 : (⟨hardySubmoduleᗮ.starProjection ((x' : L2T) + (y' : L2T)),
        Submodule.starProjection_apply_mem _ _⟩ : ↥hardySubmoduleᗮ) = y' := Subtype.ext hy_proj
    rw [h1, h2]; exact ⟨hx', hy'⟩

/-- Characterization of $\ker [S_{a,b}, M_z]$ when $a - b \ne 0$ a.e.:
$f \in \ker [S_{a,b}, M_z] \iff \widehat{f_-}(-1) = 0 \iff (\bar z \overline{f_-})(0) = 0$. -/
theorem mem_ker_pairedOp_commutator_fourierLp_one_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (f ∈ LinearMap.ker (pairedOp a b ∘L
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) ∘L pairedOp a b).toLinearMap ↔
      coanalyticEvalInfty
        ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0) ∧
    (f ∈ LinearMap.ker (pairedOp a b ∘L
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) ∘L pairedOp a b).toLinearMap ↔
      HardySpace.diskFunction (coanalyticConjFlip ⟨hardySubmoduleᗮ.starProjection f,
        Submodule.starProjection_apply_mem _ f⟩) 0 = 0) := by
  have h1 : f ∈ LinearMap.ker (pairedOp a b ∘L
      Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) -
      Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) ∘L pairedOp a b).toLinearMap ↔
      coanalyticEvalInfty
        ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩ = 0 := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pairedOp_commutator_fourierLp_one_apply]
    refine ⟨fun h0 ↦ ?_, fun hc ↦ by rw [hc, zero_smul]⟩
    by_contra hc
    exact smul_basis_ne_zero (sub_ne_zero.mpr (ne_of_ae_ne hab)) (basis0_ae_ne_zero 0 (by
      simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]; exact coeFn_fourierLp 2 0))
      ((smul_eq_zero.mp h0).resolve_left hc)
  refine ⟨h1, h1.trans ?_⟩; rw [coanalyticEvalInfty_def, map_eq_zero]

/-- Submodule equality $\ker [S_{a,b}, M_z] = \bar z H^2_- \oplus H^2_+$ whenever
$a - b \ne 0$ a.e. -/
theorem ker_pairedOp_commutator_fourierLp_one_eq
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t) :
    LinearMap.ker (pairedOp a b ∘L
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1) ∘L pairedOp a b).toLinearMap =
      hardySubmoduleᗮ.map
        (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1))).toLinearMap ⊔
        hardySubmodule := by
  ext f
  rw [(mem_ker_pairedOp_commutator_fourierLp_one_iff hab f).1, Submodule.mem_sup]
  constructor
  · intro hc
    let f_m : ↥hardySubmoduleᗮ :=
      ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩
    let h_m : L2T := fourierLp (T := 1) ∞ 1 • (f_m : L2T)
    have hh_orth : h_m ∈ hardySubmoduleᗮ := by
      have hsub := fourierLp_one_smul_orthogonal_sub_mem_orthogonal f_m
      rwa [hc, zero_smul, sub_zero] at hsub
    have hprod : (fourierLp (T := 1) ∞ (-1) * fourierLp (T := 1) ∞ 1 : LinfT) = 1 := by
      rw [fourierLp_mul_fourierLp, show (-1 : ℤ) + 1 = 0 by ring, fourierLp_zero_eq_one]
    refine ⟨(f_m : L2T), ⟨h_m, hh_orth, ?_⟩, hardySubmodule.starProjection f,
      Submodule.starProjection_apply_mem _ f,
      (add_comm _ _).trans (hardySubmodule.starProjection_add_starProjection_orthogonal f)⟩
    rw [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]
    change fourierLp (T := 1) ∞ (-1) • (fourierLp (T := 1) ∞ 1 • (f_m : L2T)) = (f_m : L2T)
    rw [lpSMul_lpSMul, hprod, one_lpSMul]
  · rintro ⟨x, ⟨y, hy, rfl⟩, z, hz, rfl⟩
    rw [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]
    have hproj : hardySubmoduleᗮ.starProjection (fourierLp (T := 1) ∞ (-1) • y + z) =
        fourierLp (T := 1) ∞ (-1) • y := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr
          (fourierLp_neg_one_smul_orthogonal_mem_orthogonal ⟨y, hy⟩),
        Submodule.starProjection_orthogonal_apply_eq_zero hz, add_zero]
    rw [coanalyticEvalInfty_eq_fourierCoeff]
    change fourierCoeff (hardySubmoduleᗮ.starProjection
      (fourierLp (T := 1) ∞ (-1) • y + z) : L2T) (-1) = 0
    rw [hproj, fourierCoeff_fourierLp_smul]; exact (mem_hardySubmodule_orthogonal_iff y).mp hy 0

/-- Characterization of $\ker [S_{a,b}, M_{\bar z}]$ when $a - b \ne 0$ a.e.:
$f \in \ker [S_{a,b}, M_{\bar z}] \iff f_+(0) = 0$. -/
theorem mem_ker_pairedOp_commutator_fourierLp_neg_one_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    f ∈ LinearMap.ker (pairedOp a b ∘L
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) ∘L
          pairedOp a b).toLinearMap ↔
      HardySpace.diskFunction ⟨hardySubmodule.starProjection f,
        Submodule.starProjection_apply_mem _ f⟩ 0 = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pairedOp_commutator_fourierLp_neg_one_apply]
  refine ⟨fun h0 ↦ ?_, fun hd ↦ by rw [hd, zero_smul]⟩
  by_contra hd
  exact smul_basis_ne_zero (sub_ne_zero.mpr (ne_of_ae_ne hab).symm)
    (basis0_ae_ne_zero (-1) (by
      simp only [coe_negativeHardyBasis, coe_fourierBasis, Nat.cast_zero, neg_zero, zero_sub]
      exact coeFn_fourierLp 2 (-1)))
    ((smul_eq_zero.mp h0).resolve_left hd)

/-- Submodule equality $\ker [S_{a,b}, M_{\bar z}] = H^2_- \oplus z H^2_+$ whenever
$a - b \ne 0$ a.e. -/
theorem ker_pairedOp_commutator_fourierLp_neg_one_eq
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t) :
    LinearMap.ker (pairedOp a b ∘L
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) -
        Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ (-1)) ∘L
          pairedOp a b).toLinearMap =
      hardySubmoduleᗮ ⊔ hardySubmodule.map
        (Lp.multiplicationOperator (E := ℂ) (fourierLp (T := 1) ∞ 1)).toLinearMap := by
  ext f
  rw [mem_ker_pairedOp_commutator_fourierLp_neg_one_iff hab f, Submodule.mem_sup]
  constructor
  · intro hd
    let f_p : HardySpace :=
      ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩
    let h_p : L2T := fourierLp (T := 1) ∞ (-1) • (f_p : L2T)
    have hh_hardy : h_p ∈ hardySubmodule := by
      have hsub := fourierLp_neg_one_smul_hardy_sub_mem_hardy f_p
      rwa [hd, zero_smul, sub_zero] at hsub
    have hprod : (fourierLp (T := 1) ∞ 1 * fourierLp (T := 1) ∞ (-1) : LinfT) = 1 := by
      rw [fourierLp_mul_fourierLp, show (1 : ℤ) + (-1) = 0 by ring, fourierLp_zero_eq_one]
    refine ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f,
      (f_p : L2T), ⟨h_p, hh_hardy, ?_⟩,
      (add_comm _ _).trans (hardySubmodule.starProjection_add_starProjection_orthogonal f)⟩
    rw [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]
    change fourierLp (T := 1) ∞ 1 • (fourierLp (T := 1) ∞ (-1) • (f_p : L2T)) = (f_p : L2T)
    rw [lpSMul_lpSMul, hprod, one_lpSMul]
  · rintro ⟨x, hx, y, ⟨z, hz, rfl⟩, rfl⟩
    rw [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]
    have hz_hardy : fourierLp (T := 1) ∞ 1 • z ∈ hardySubmodule := by
      rw [← coe_hardyShift_apply ⟨z, hz⟩]; exact (hardyShift ⟨z, hz⟩).2
    have hproj : hardySubmodule.starProjection (x + fourierLp (T := 1) ∞ 1 • z) =
        fourierLp (T := 1) ∞ 1 • z := by
      rw [map_add, starProjection_eq_zero_iff.mpr hx,
        Submodule.starProjection_eq_self_iff.mpr hz_hardy, zero_add]
    rw [HardySpace.diskFunction_apply_zero]
    change fourierCoeff
      (hardySubmodule.starProjection (x + fourierLp (T := 1) ∞ 1 • z) : L2T) 0 = 0
    rw [hproj, fourierCoeff_fourierLp_smul]
    exact HardySpace.fourierCoeff_eq_zero ⟨z, hz⟩ (by omega)

/-- Intertwining characterization for $\Sigma_{a,b}$ when $a - b \ne 0$ a.e.:
$\Sigma_{a,b}(\eta f) = \eta \Sigma_{a,b} f \iff (a - b) f \in \ker [S_{a,b}, M_\eta]$. -/
theorem transposedPairedOp_mul_eq_mul_transposedPairedOp_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp a b (η • f) = η • transposedPairedOp a b f ↔
      (a - b) • f ∈ LinearMap.ker (pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) η -
        Lp.multiplicationOperator (E := ℂ) η ∘L pairedOp a b).toLinearMap := by
  let g_p : HardySpace :=
    ⟨hardySubmodule.starProjection ((a - b) • f), Submodule.starProjection_apply_mem _ _⟩
  let g_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection ((a - b) • f), Submodule.starProjection_apply_mem _ _⟩
  have h1 : transposedPairedOp a b (η • f) - η • transposedPairedOp a b f =
      hardySubmodule.starProjection (η • ((a - b) • f)) -
        η • hardySubmodule.starProjection ((a - b) • f) := by
    have hcomm := congrArg (fun T : L2T →L[ℂ] L2T ↦ T f)
      (transposedPairedOp_commutator a b η η)
    rw [transposedPairedOp_self, sub_self, Lp.multiplicationOperator_zero,
      ContinuousLinearMap.comp_zero, sub_zero] at hcomm
    simp only [sub_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply]
      at hcomm
    have hrhs : hardySubmodule.starProjection (η • hardySubmoduleᗮ.starProjection ((a - b) • f)) -
        hardySubmoduleᗮ.starProjection (η • hardySubmodule.starProjection ((a - b) • f)) =
        (dualHankel η g_m : L2T) - (hankel η g_p : L2T) := by
      change hardySubmodule.starProjection (η • (g_m : L2T)) -
        hardySubmoduleᗮ.starProjection (η • (g_p : L2T)) = _
      rw [proj_dualHankel, proj_hankel]
    rw [hrhs] at hcomm
    rw [hcomm, ← neg_sub (η • hardySubmodule.starProjection ((a - b) • f)),
      smul_starProj_sub_starProj_smul η ((a - b) • f)]; abel
  rw [← sub_eq_zero, h1, sub_eq_zero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply, sub_eq_zero]
  rw [eq_comm (b := η • hardySubmodule.starProjection ((a - b) • f)),
    eq_comm (b := η • (pairedOp a b) ((a - b) • f))]
  exact (pairedOp_mul_eq_mul_pairedOp_iff_starProjection hab η ((a - b) • f)).symm

/-- Equivalent Hankel characterization of $\Sigma_{a,b}(\eta f) = \eta \Sigma_{a,b} f$ when
$a - b \ne 0$ a.e. -/
theorem transposedPairedOp_mul_eq_mul_transposedPairedOp_iff_hankel
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp a b (η • f) = η • transposedPairedOp a b f ↔
      hankel η ⟨hardySubmodule.starProjection ((a - b) • f),
          Submodule.starProjection_apply_mem _ _⟩ = 0 ∧
        dualHankel η ⟨hardySubmoduleᗮ.starProjection ((a - b) • f),
          Submodule.starProjection_apply_mem _ _⟩ = 0 := by
  rw [transposedPairedOp_mul_eq_mul_transposedPairedOp_iff hab η f, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_apply, sub_eq_zero, eq_comm,
    pairedOp_mul_eq_mul_pairedOp_iff_hankel hab η ((a - b) • f)]

/-- Submodule equality $\ker [\Sigma_{a,b}, M_\eta] =
\{f \in L^2(\mathbb{T}) : (a - b) f \in \ker H_\eta \oplus \ker \tilde H_\eta\}$ whenever
$a - b \ne 0$ a.e. -/
theorem ker_transposedPairedOp_commutator_eq_comap
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearMap.ker (transposedPairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) η -
        Lp.multiplicationOperator (E := ℂ) η ∘L transposedPairedOp a b).toLinearMap =
      ((LinearMap.ker (hankel η).toLinearMap).map hardySubmodule.subtypeL.toLinearMap ⊔
          (LinearMap.ker (dualHankel η).toLinearMap).map hardySubmoduleᗮ.subtypeL.toLinearMap).comap
        (Lp.multiplicationOperator (E := ℂ) (a - b)).toLinearMap := by
  rw [← ker_pairedOp_commutator_eq_sup hab η]
  ext f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_comap,
    Lp.multiplicationOperator_apply, sub_apply, ContinuousLinearMap.comp_apply, sub_eq_zero]
  have hiff := transposedPairedOp_mul_eq_mul_transposedPairedOp_iff hab η f
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
    ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply, sub_eq_zero] at hiff
  exact hiff

end Papers.arxiv_2408_14120
