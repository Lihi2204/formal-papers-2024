module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, Jonathan R. Partington,
   "Kernels of paired operators and their adjoints", arXiv:2408.14120 (v2),
   https://arxiv.org/abs/2408.14120. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14120.DilationAndBezout

import PaperLib.Analysis.Complex.HardySpace.ModelSpace
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Commutation Relations, Compactness Criteria, and Gu's Commutant Classification

Establishes commutator formulas for paired and transposed paired operators, compactness and
finite-rank criteria for semicommutators and commutators on $H^\infty + C(\mathbb{T})$ and
$H^\infty + \mathcal{R}$ (and their conjugate counterparts), and Gu's commutant classification for
paired, transposed paired, and multiplication operators.

## Main declarations

- Commutator formulas: `Papers.arxiv_2408_14120.pairedOp_commutator`,
  `Papers.arxiv_2408_14120.transposedPairedOp_commutator`.
- Compactness and finite-rank criteria:
  `Papers.arxiv_2408_14120.isCompactOperator_pairedOp_comp_sub_pairedOp_mul`,
  `Papers.arxiv_2408_14120.hasFiniteRange_pairedOp_comp_sub_pairedOp_mul`,
  `Papers.arxiv_2408_14120.isCompactOperator_pairedOp_commutator`,
  `Papers.arxiv_2408_14120.hasFiniteRange_pairedOp_commutator`,
  `Papers.arxiv_2408_14120.isCompactOperator_pairedOp_commutator_continuous`,
  `Papers.arxiv_2408_14120.hasFiniteRange_pairedOp_commutator_rational`,
  `Papers.arxiv_2408_14120.isCompactOperator_transposedPairedOp_comp_sub_transposedPairedOp_mul`,
  `Papers.arxiv_2408_14120.hasFiniteRange_transposedPairedOp_comp_sub_transposedPairedOp_mul`,
  `Papers.arxiv_2408_14120.isCompactOperator_transposedPairedOp_commutator`,
  `Papers.arxiv_2408_14120.hasFiniteRange_transposedPairedOp_commutator`,
  `Papers.arxiv_2408_14120.isCompactOperator_transposedPairedOp_commutator_continuous`,
  `Papers.arxiv_2408_14120.hasFiniteRange_transposedPairedOp_commutator_rational`,
  `Papers.arxiv_2408_14120.errata_prop_2_9_counterexample`.
- Commutant classification:
  `Papers.arxiv_2408_14120.commute_pairedOp_iff_of_ae_ne`,
  `Papers.arxiv_2408_14120.commute_pairedOp_iff_of_isNondegeneratePair`,
  `Papers.arxiv_2408_14120.commute_pairedOp_multiplicationOperator_iff`,
  `Papers.arxiv_2408_14120.commute_pairedOp_iff_of_isStandingPair`,
  `Papers.arxiv_2408_14120.commute_transposedPairedOp_iff_of_ae_ne`,
  `Papers.arxiv_2408_14120.commute_transposedPairedOp_iff_of_isNondegeneratePair`,
  `Papers.arxiv_2408_14120.commute_transposedPairedOp_iff_of_isStandingPair`,
  `Papers.arxiv_2408_14120.errata_prop_2_10_counterexample`,
  `Papers.arxiv_2408_14120.commute_transposedPairedOp_multiplicationOperator_iff`,
  `Papers.arxiv_2408_14120.commute_pairedOp_mulOp_iff_of_isNondegeneratePair`,
  `Papers.arxiv_2408_14120.commute_transposedPairedOp_mulOp_iff_of_isNondegeneratePair`.

## Source correspondence

- M. Cristina Câmara and Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  `arXiv:2408.14120v2` (`main.tex`, Section 2, lines 320–415):
  - `\label{prop:16jul2.6}` (lines 320–327): `pairedOp_commutator`,
    `transposedPairedOp_commutator`.
  - `\label{prop:2.4}` (lines 336–345): `isCompactOperator_pairedOp_comp_sub_pairedOp_mul`,
    `hasFiniteRange_pairedOp_comp_sub_pairedOp_mul`, `isCompactOperator_pairedOp_commutator`,
    `hasFiniteRange_pairedOp_commutator`, `isCompactOperator_pairedOp_commutator_continuous`,
    `hasFiniteRange_pairedOp_commutator_rational`.
  - `\label{prop:2.5}` (lines 350–359):
    `isCompactOperator_transposedPairedOp_comp_sub_transposedPairedOp_mul`,
    `hasFiniteRange_transposedPairedOp_comp_sub_transposedPairedOp_mul`,
    `isCompactOperator_transposedPairedOp_commutator`,
    `hasFiniteRange_transposedPairedOp_commutator`,
    `isCompactOperator_transposedPairedOp_commutator_continuous`,
    `hasFiniteRange_transposedPairedOp_commutator_rational`.
  - `\label{prop:16jul2.9}` (lines 365–378): `commute_pairedOp_iff_of_ae_ne`,
    `commute_pairedOp_iff_of_isNondegeneratePair`, `commute_pairedOp_iff_of_isStandingPair`,
    `commute_transposedPairedOp_iff_of_ae_ne`,
    `commute_transposedPairedOp_iff_of_isNondegeneratePair`,
    `commute_transposedPairedOp_iff_of_isStandingPair`.
  - Lines 400–415: `commute_pairedOp_multiplicationOperator_iff`,
    `commute_transposedPairedOp_multiplicationOperator_iff`,
    `commute_pairedOp_mulOp_iff_of_isNondegeneratePair`,
    `commute_transposedPairedOp_mulOp_iff_of_isNondegeneratePair`.

## Formalization Notes

- `prop:2.5` (i) (`main.tex:350-354`): the printed hypothesis places the regularity assumptions on
  $(\tilde a, \tilde b)$ rather than $(a, b)$, whereas
  $\Sigma_{a,b}\Sigma_{\tilde a,\tilde b} - \Sigma_{a\tilde a, b\tilde b} =
  (P^- b P^+ - P^+ a P^-)(\tilde a - \tilde b)I$ depends on
  $a \in \overline{H^\infty} + \mathcal{C}$ and $b \in H^\infty + \mathcal{C}$ (or $+\mathcal{R}$).
  `errata_prop_2_9_counterexample` gives nondegenerate standing pairs with
  $\tilde a, \tilde b \in \mathbb{C}$ and $b = \overline{\mathrm{atomicSingularInner}\, 1}$ for
  which the difference is not compact.
- `prop:16jul2.9` (`main.tex:365-378`): under the standing assumptions allowing degenerate pairs
  $a = b$ or $\tilde a = \tilde b$, the characterization omits the symmetric constant case
  $\tilde a = \tilde b \in \mathbb{C} \cdot 1$ when $a \ne b$. `errata_prop_2_10_counterexample`
  exhibits $(a, b) = (\bar z, z)$ and $(\tilde a, \tilde b) = (1, 1)$ where all three literal
  conditions fail despite commutativity.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_14120

open Filter MeasureTheory Submodule TauCeti CircleHardy ContinuousLinearMap
open scoped ENNReal ComplexConjugate

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

private lemma comp_dualHankel_comp (η : LinfT) :
    hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) η ∘L
        hardySubmoduleᗮ.starProjection =
      hardySubmodule.subtypeL ∘L dualHankel η ∘L hardySubmoduleᗮ.orthogonalProjectionOnto := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.starProjection_apply, Submodule.starProjection_apply,
    Submodule.subtypeL_apply, coe_dualHankel_apply, Lp.multiplicationOperator_apply,
    Submodule.starProjection_apply]

private lemma comp_hankel_comp (η : LinfT) :
    hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) η ∘L
        hardySubmodule.starProjection =
      hardySubmoduleᗮ.subtypeL ∘L hankel η ∘L hardySubmodule.orthogonalProjectionOnto := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, Submodule.starProjection_apply,
    Submodule.subtypeL_apply]
  rw [hankel_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]

private lemma proj_dualHankel (η : LinfT) (g : ↥hardySubmoduleᗮ) :
    hardySubmodule.starProjection (η • (g : L2T)) = (dualHankel η g : L2T) :=
  (coe_dualHankel_apply η g).symm

private lemma proj_hankel (η : LinfT) (f : HardySpace) :
    hardySubmoduleᗮ.starProjection (η • (f : L2T)) = (hankel η f : L2T) := by
  have h := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (f : L2T)) (comp_hankel_comp η)
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Lp.multiplicationOperator_apply] at h
  have hf1 : hardySubmodule.starProjection (f : L2T) = f :=
    Submodule.starProjection_eq_self_iff.mpr f.2
  have hf2 : hardySubmodule.orthogonalProjectionOnto (f : L2T) = f :=
    Subtype.ext (by rw [← Submodule.starProjection_apply, hf1])
  rwa [hf1, hf2] at h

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

private lemma ae_ne_of_star {a b : LinfT} (hab : ∀ᵐ t ∂μT, a t ≠ b t) :
    ∀ᵐ t ∂μT, (star a) t ≠ (star b) t := by
  filter_upwards [hab, Lp.coeFn_star a, Lp.coeFn_star b] with t hne hsa hsb
  rw [hsa, hsb, Pi.star_apply, Pi.star_apply]
  exact fun heq ↦ hne (star_injective heq)

private lemma eq_of_orth_diff_eq_zero {u v : L2T} (hu : u ∈ hardySubmodule)
    (hv : v ∈ hardySubmoduleᗮ) (h : u - v = 0) : u = 0 ∧ v = 0 := by
  have h1 : hardySubmodule.starProjection (u - v) = 0 := by rw [h, map_zero]
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hu,
    starProjection_eq_zero_iff.mpr hv, sub_zero] at h1
  exact ⟨h1, by rwa [h1, zero_sub, neg_eq_zero] at h⟩

private lemma star_algebraMap_linf (c : ℂ) :
    star (algebraMap ℂ LinfT c) = algebraMap ℂ LinfT (star c) := by
  rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]

private lemma eq_smul_add_algebraMap_star_iff {u v u' v' : LinfT} {lam mu : ℂ} :
    (u = lam • u' + algebraMap ℂ LinfT mu ∧ v = lam • v' + algebraMap ℂ LinfT mu) ↔
      (star u = star lam • star u' + algebraMap ℂ LinfT (star mu) ∧
        star v = star lam • star v' + algebraMap ℂ LinfT (star mu)) := by
  have one_dir : ∀ (a b a' b' : LinfT) (l m : ℂ),
      a = l • a' + algebraMap ℂ LinfT m → b = l • b' + algebraMap ℂ LinfT m →
      star a = star l • star a' + algebraMap ℂ LinfT (star m) ∧
      star b = star l • star b' + algebraMap ℂ LinfT (star m) := fun a b a' b' l m ha hb ↦
    ⟨by rw [ha, star_add, star_smul, star_algebraMap_linf],
     by rw [hb, star_add, star_smul, star_algebraMap_linf]⟩
  refine ⟨fun ⟨ha, hb⟩ ↦ one_dir u v u' v' lam mu ha hb, fun ⟨ha, hb⟩ ↦ ?_⟩
  simpa only [star_star] using
    one_dir (star u) (star v) (star u') (star v') (star lam) (star mu) ha hb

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
  change (((hardyBasis k - hardyBasis 0 : HardySpace) : L2T) : UnitAddCircle → ℂ) t ≠ 0 at hnz
  rw [Submodule.coe_sub, hsub, Pi.sub_apply] at hnz
  simp only [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero] at hnz
  rw [hkt, h0, fourier_zero] at hnz
  rw [hm, hn]; intro heq; apply hnz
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

private lemma fourierCoeff_basis0 (k : ℤ) (h : (fourier (T := 1) k : UnitAddCircle → ℂ) =
    fourier (T := 1) k) (u : L2T) (hae : (u : UnitAddCircle → ℂ) =ᵐ[μT] fourier (T := 1) k)
    (n : ℤ) : fourierCoeff (u : UnitAddCircle → ℂ) n = if n = k then 1 else 0 := by
  rw [fourierCoeff_congr_ae hae, h]; simp [fourierCoeff_fourier, Pi.single_apply]

private lemma basis0_ae_ne_zero (k : ℤ) {u : L2T} (hae : u =ᵐ[μT] fourier (T := 1) k) :
    ∀ᵐ t ∂μT, u t ≠ 0 :=
  hae.mono fun t ht ↦ by rw [ht]; exact fourier_ne_zero' k t

/-! ### 1. Paired and Transposed Paired Commutator Identities -/

/-- Commutator identity
$[S_{a,b}, S_{\tilde a,\tilde b}] = (a-b)(P^+ \tilde b P^- - P^- \tilde a P^+) -
(\tilde a - \tilde b)(P^+ b P^- - P^- a P^+)$. -/
theorem pairedOp_commutator (a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    pairedOp a b ∘L pairedOp a' b' - pairedOp a' b' ∘L pairedOp a b =
      Lp.multiplicationOperator (E := ℂ) (a - b) ∘L
        (hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b' ∘L
          hardySubmoduleᗮ.starProjection -
        hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a' ∘L
          hardySubmodule.starProjection) -
      Lp.multiplicationOperator (E := ℂ) (a' - b') ∘L
        (hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b ∘L
          hardySubmoduleᗮ.starProjection -
        hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a ∘L
          hardySubmodule.starProjection) := by
  have h1 := pairedOp_comp_sub_pairedOp_mul a b a' b'
  have h2 := pairedOp_comp_sub_pairedOp_mul a' b' a b
  rw [mul_comm a' a, mul_comm b' b] at h2; rw [← h1, ← h2]; abel

/-- Commutator identity
$[\Sigma_{a,b}, \Sigma_{\tilde a,\tilde b}] =
(P^+ \tilde a P^- - P^- \tilde b P^+)(a-b)I - (P^+ a P^- - P^- b P^+)(\tilde a - \tilde b)I$. -/
theorem transposedPairedOp_commutator
    (a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp a b ∘L transposedPairedOp a' b' -
        transposedPairedOp a' b' ∘L transposedPairedOp a b =
      (hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a' ∘L
          hardySubmoduleᗮ.starProjection -
        hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b' ∘L
          hardySubmodule.starProjection) ∘L
        Lp.multiplicationOperator (E := ℂ) (a - b) -
      (hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a ∘L
          hardySubmoduleᗮ.starProjection -
        hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b ∘L
          hardySubmodule.starProjection) ∘L
        Lp.multiplicationOperator (E := ℂ) (a' - b') := by
  have h1 := transposedPairedOp_comp_sub_transposedPairedOp_mul a b a' b'
  have h2 := transposedPairedOp_comp_sub_transposedPairedOp_mul a' b' a b
  rw [mul_comm a' a, mul_comm b' b] at h2
  have hdiff : transposedPairedOp a b ∘L transposedPairedOp a' b' -
      transposedPairedOp a' b' ∘L transposedPairedOp a b =
      (transposedPairedOp a b ∘L transposedPairedOp a' b' -
        transposedPairedOp (a * a') (b * b')) -
      (transposedPairedOp a' b' ∘L transposedPairedOp a b -
        transposedPairedOp (a * a') (b * b')) := by abel
  rw [hdiff, h1, h2]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sub_apply]; abel

/-! ### 2. Compactness and Finite-Rank Criteria on $H^\infty + C(\mathbb{T})$ and
$H^\infty + \mathcal{R}$ -/

private lemma toLp_star_continuous (c : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp (E := ℂ) ∞ μT ℂ (star c) =
      star (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT (star c),
    Lp.coeFn_star (ContinuousMap.toLp (E := ℂ) ∞ μT ℂ c),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT c] with t h1 h2 h3
  rw [h1, h2, Pi.star_apply, h3, ContinuousMap.star_apply]

private lemma isCompact_hankel_c {η h : LinfT} (hh : h ∈ hardyMultiplierAlgebra)
    {c : C(UnitAddCircle, ℂ)} (hη : η = h + ContinuousMap.toLp ∞ μT ℂ c) :
    IsCompactOperator (hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) η ∘L
      hardySubmodule.starProjection : L2T →L[ℂ] L2T) := by
  rw [comp_hankel_comp, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact ((isCompactOperator_hankel_add_continuous hh hη).comp_clm
    hardySubmodule.orthogonalProjectionOnto).clm_comp hardySubmoduleᗮ.subtypeL

private lemma isCompact_dualHankel_c {η h : LinfT}
    (hh : h ∈ coanalyticMultiplierSubalgebra) {c : C(UnitAddCircle, ℂ)}
    (hη : η = h + ContinuousMap.toLp ∞ μT ℂ c) :
    IsCompactOperator (hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) η ∘L
      hardySubmoduleᗮ.starProjection : L2T →L[ℂ] L2T) := by
  rw [comp_dualHankel_comp, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  have hstar : star η = star h + ContinuousMap.toLp ∞ μT ℂ (star c) := by
    rw [hη, star_add, toLp_star_continuous]
  exact ((isCompactOperator_dualHankel_add_continuous
    ((mem_coanalyticMultiplierSubalgebra_iff_star h).mp hh) hstar).comp_clm
    hardySubmoduleᗮ.orthogonalProjectionOnto).clm_comp hardySubmodule.subtypeL

private lemma hasFinRange_hankel_r {η h r : LinfT} (hh : h ∈ hardyMultiplierAlgebra)
    (hr : r ∈ circleRationalSubalgebra) (hη : η = h + r) :
    ((hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) η ∘L
      hardySubmodule.starProjection : L2T →L[ℂ] L2T) : L2T →ₗ[ℂ] L2T).HasFiniteRange := by
  rw [comp_hankel_comp, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp]
  exact ((hasFiniteRange_hankel_add_rational hh hr hη).comp_right
    hardySubmodule.orthogonalProjectionOnto.toLinearMap).comp_left
    hardySubmoduleᗮ.subtypeL.toLinearMap

private lemma hasFinRange_dualHankel_r {η h r : LinfT}
    (hh : h ∈ coanalyticMultiplierSubalgebra) (hr : r ∈ circleRationalSubalgebra)
    (hη : η = h + r) :
    ((hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) η ∘L
      hardySubmoduleᗮ.starProjection : L2T →L[ℂ] L2T) : L2T →ₗ[ℂ] L2T).HasFiniteRange := by
  rw [comp_dualHankel_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_comp]
  have hstar : star η = star h + star r := by rw [hη, star_add]
  exact ((hasFiniteRange_dualHankel_add_rational
    ((mem_coanalyticMultiplierSubalgebra_iff_star h).mp hh) (star_mem hr) hstar).comp_right
    hardySubmoduleᗮ.orthogonalProjectionOnto.toLinearMap).comp_left
    hardySubmodule.subtypeL.toLinearMap

/-- Compactness of $S_{a,b} S_{\tilde a,\tilde b} - S_{a\tilde a, b\tilde b}$ when
$\tilde a \in H^\infty + C(\mathbb{T})$ and $\tilde b \in \overline{H^\infty} + C(\mathbb{T})$. -/
theorem isCompactOperator_pairedOp_comp_sub_pairedOp_mul
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {a' b' ha hb : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ hardyMultiplierAlgebra) (hhb : hb ∈ coanalyticMultiplierSubalgebra)
    {ca cb : C(UnitAddCircle, ℂ)}
    (ha' : a' = ha + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ ca)
    (hb' : b' = hb + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ cb) :
    IsCompactOperator (pairedOp a b ∘L pairedOp a' b' - pairedOp (a * a') (b * b')) := by
  rw [pairedOp_comp_sub_pairedOp_mul, ContinuousLinearMap.coe_comp]
  exact ((isCompact_dualHankel_c hhb hb').sub (isCompact_hankel_c hha ha')).clm_comp _

/-- Finite rank of $S_{a,b} S_{\tilde a,\tilde b} - S_{a\tilde a, b\tilde b}$ when
$\tilde a \in H^\infty + \mathcal{R}$ and $\tilde b \in \overline{H^\infty} + \mathcal{R}$. -/
theorem hasFiniteRange_pairedOp_comp_sub_pairedOp_mul
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {a' b' ha hb ra rb : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ hardyMultiplierAlgebra) (hhb : hb ∈ coanalyticMultiplierSubalgebra)
    (hra : ra ∈ circleRationalSubalgebra) (hrb : rb ∈ circleRationalSubalgebra)
    (ha' : a' = ha + ra) (hb' : b' = hb + rb) :
    ((pairedOp a b ∘L pairedOp a' b' - pairedOp (a * a') (b * b') :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))).HasFiniteRange := by
  rw [pairedOp_comp_sub_pairedOp_mul, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_sub]
  exact ((hasFinRange_dualHankel_r hhb hrb hb').sub
    (hasFinRange_hankel_r hha hra ha')).comp_left _

/-- Compactness of $[S_{a,b}, S_{\tilde a,\tilde b}]$ when
$a, \tilde a \in H^\infty + C(\mathbb{T})$ and
$b, \tilde b \in \overline{H^\infty} + C(\mathbb{T})$. -/
theorem isCompactOperator_pairedOp_commutator
    {a b a' b' ha ha' hb hb' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ hardyMultiplierAlgebra) (hha' : ha' ∈ hardyMultiplierAlgebra)
    (hhb : hb ∈ coanalyticMultiplierSubalgebra) (hhb' : hb' ∈ coanalyticMultiplierSubalgebra)
    {ca ca' cb cb' : C(UnitAddCircle, ℂ)}
    (ha_eq : a = ha + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ ca)
    (ha'_eq : a' = ha' + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ ca')
    (hb_eq : b = hb + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ cb)
    (hb'_eq : b' = hb' + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ cb') :
    IsCompactOperator (pairedOp a b ∘L pairedOp a' b' - pairedOp a' b' ∘L pairedOp a b) := by
  rw [pairedOp_commutator, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_comp]
  exact (((isCompact_dualHankel_c hhb' hb'_eq).sub
    (isCompact_hankel_c hha' ha'_eq)).clm_comp _).sub
    (((isCompact_dualHankel_c hhb hb_eq).sub (isCompact_hankel_c hha ha_eq)).clm_comp _)

/-- Finite rank of $[S_{a,b}, S_{\tilde a,\tilde b}]$ when
$a, \tilde a \in H^\infty + \mathcal{R}$ and
$b, \tilde b \in \overline{H^\infty} + \mathcal{R}$. -/
theorem hasFiniteRange_pairedOp_commutator
    {a b a' b' ha ha' hb hb' ra ra' rb rb' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ hardyMultiplierAlgebra) (hha' : ha' ∈ hardyMultiplierAlgebra)
    (hhb : hb ∈ coanalyticMultiplierSubalgebra) (hhb' : hb' ∈ coanalyticMultiplierSubalgebra)
    (hra : ra ∈ circleRationalSubalgebra) (hra' : ra' ∈ circleRationalSubalgebra)
    (hrb : rb ∈ circleRationalSubalgebra) (hrb' : rb' ∈ circleRationalSubalgebra)
    (ha_eq : a = ha + ra) (ha'_eq : a' = ha' + ra')
    (hb_eq : b = hb + rb) (hb'_eq : b' = hb' + rb') :
    ((pairedOp a b ∘L pairedOp a' b' - pairedOp a' b' ∘L pairedOp a b :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))).HasFiniteRange := by
  rw [pairedOp_commutator, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sub]
  exact (((hasFinRange_dualHankel_r hhb' hrb' hb'_eq).sub
      (hasFinRange_hankel_r hha' hra' ha'_eq)).comp_left _).sub
    (((hasFinRange_dualHankel_r hhb hrb hb_eq).sub
      (hasFinRange_hankel_r hha hra ha_eq)).comp_left _)

/-- Compactness of $[S_{a,b}, M_\eta]$ when $\eta \in C(\mathbb{T})$. -/
theorem isCompactOperator_pairedOp_commutator_continuous
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : C(UnitAddCircle, ℂ)) :
    IsCompactOperator
      (pairedOp a b ∘L
          Lp.multiplicationOperator (E := ℂ)
            (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c) -
        Lp.multiplicationOperator (E := ℂ)
            (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c) ∘L
          pairedOp a b) := by
  let η := ContinuousMap.toLp ∞ μT ℂ c
  have hcomm := pairedOp_commutator a b η η
  rw [pairedOp_self, sub_self, Lp.multiplicationOperator_zero, ContinuousLinearMap.zero_comp,
    sub_zero] at hcomm
  rw [hcomm, ContinuousLinearMap.coe_comp]
  exact ((isCompact_dualHankel_c (zero_mem coanalyticMultiplierSubalgebra) (zero_add η).symm).sub
    (isCompact_hankel_c (zero_mem hardyMultiplierAlgebra) (zero_add η).symm)).clm_comp _

/-- Finite rank of $[S_{a,b}, M_\eta]$ when $\eta \in \mathcal{R}$. -/
theorem hasFiniteRange_pairedOp_commutator_rational
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hη : η ∈ circleRationalSubalgebra) :
    ((pairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) η -
        Lp.multiplicationOperator (E := ℂ) η ∘L pairedOp a b :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))).HasFiniteRange := by
  have hcomm := pairedOp_commutator a b η η
  rw [pairedOp_self, sub_self, Lp.multiplicationOperator_zero, ContinuousLinearMap.zero_comp,
    sub_zero] at hcomm
  rw [hcomm, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_sub]
  exact ((hasFinRange_dualHankel_r (zero_mem coanalyticMultiplierSubalgebra) hη
      (zero_add η).symm).sub
    (hasFinRange_hankel_r (zero_mem hardyMultiplierAlgebra) hη (zero_add η).symm)).comp_left _

/-- Compactness of $\Sigma_{a,b} \Sigma_{\tilde a,\tilde b} - \Sigma_{a\tilde a, b\tilde b}$ when
$a \in \overline{H^\infty} + C(\mathbb{T})$ and $b \in H^\infty + C(\mathbb{T})$. -/
theorem isCompactOperator_transposedPairedOp_comp_sub_transposedPairedOp_mul
    {a b ha hb : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ coanalyticMultiplierSubalgebra) (hhb : hb ∈ hardyMultiplierAlgebra)
    {ca cb : C(UnitAddCircle, ℂ)}
    (ha_eq : a = ha + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ ca)
    (hb_eq : b = hb + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ cb)
    (a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCompactOperator
      (transposedPairedOp a b ∘L transposedPairedOp a' b' -
        transposedPairedOp (a * a') (b * b')) := by
  rw [transposedPairedOp_comp_sub_transposedPairedOp_mul, ContinuousLinearMap.coe_comp]
  exact ((isCompact_hankel_c hhb hb_eq).sub (isCompact_dualHankel_c hha ha_eq)).comp_clm _

/-- Finite rank of $\Sigma_{a,b} \Sigma_{\tilde a,\tilde b} - \Sigma_{a\tilde a, b\tilde b}$ when
$a \in \overline{H^\infty} + \mathcal{R}$ and $b \in H^\infty + \mathcal{R}$. -/
theorem hasFiniteRange_transposedPairedOp_comp_sub_transposedPairedOp_mul
    {a b ha hb ra rb : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ coanalyticMultiplierSubalgebra) (hhb : hb ∈ hardyMultiplierAlgebra)
    (hra : ra ∈ circleRationalSubalgebra) (hrb : rb ∈ circleRationalSubalgebra)
    (ha_eq : a = ha + ra) (hb_eq : b = hb + rb)
    (a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ((transposedPairedOp a b ∘L transposedPairedOp a' b' -
        transposedPairedOp (a * a') (b * b') :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))).HasFiniteRange := by
  rw [transposedPairedOp_comp_sub_transposedPairedOp_mul, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_sub]
  exact ((hasFinRange_hankel_r hhb hrb hb_eq).sub
    (hasFinRange_dualHankel_r hha hra ha_eq)).comp_right _

/-- Compactness of $[\Sigma_{a,b}, \Sigma_{\tilde a,\tilde b}]$ when
$a, \tilde a \in \overline{H^\infty} + C(\mathbb{T})$ and
$b, \tilde b \in H^\infty + C(\mathbb{T})$. -/
theorem isCompactOperator_transposedPairedOp_commutator
    {a b a' b' ha ha' hb hb' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ coanalyticMultiplierSubalgebra) (hha' : ha' ∈ coanalyticMultiplierSubalgebra)
    (hhb : hb ∈ hardyMultiplierAlgebra) (hhb' : hb' ∈ hardyMultiplierAlgebra)
    {ca ca' cb cb' : C(UnitAddCircle, ℂ)}
    (ha_eq : a = ha + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ ca)
    (ha'_eq : a' = ha' + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ ca')
    (hb_eq : b = hb + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ cb)
    (hb'_eq : b' = hb' + ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ cb') :
    IsCompactOperator
      (transposedPairedOp a b ∘L transposedPairedOp a' b' -
        transposedPairedOp a' b' ∘L transposedPairedOp a b) := by
  rw [transposedPairedOp_commutator, FunLike.coe_sub, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_comp]
  exact (((isCompact_dualHankel_c hha' ha'_eq).sub
    (isCompact_hankel_c hhb' hb'_eq)).comp_clm _).sub
    (((isCompact_dualHankel_c hha ha_eq).sub (isCompact_hankel_c hhb hb_eq)).comp_clm _)

/-- Finite rank of $[\Sigma_{a,b}, \Sigma_{\tilde a,\tilde b}]$ when
$a, \tilde a \in \overline{H^\infty} + \mathcal{R}$ and
$b, \tilde b \in H^\infty + \mathcal{R}$. -/
theorem hasFiniteRange_transposedPairedOp_commutator
    {a b a' b' ha ha' hb hb' ra ra' rb rb' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hha : ha ∈ coanalyticMultiplierSubalgebra) (hha' : ha' ∈ coanalyticMultiplierSubalgebra)
    (hhb : hb ∈ hardyMultiplierAlgebra) (hhb' : hb' ∈ hardyMultiplierAlgebra)
    (hra : ra ∈ circleRationalSubalgebra) (hra' : ra' ∈ circleRationalSubalgebra)
    (hrb : rb ∈ circleRationalSubalgebra) (hrb' : rb' ∈ circleRationalSubalgebra)
    (ha_eq : a = ha + ra) (ha'_eq : a' = ha' + ra')
    (hb_eq : b = hb + rb) (hb'_eq : b' = hb' + rb') :
    ((transposedPairedOp a b ∘L transposedPairedOp a' b' -
        transposedPairedOp a' b' ∘L transposedPairedOp a b :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))).HasFiniteRange := by
  rw [transposedPairedOp_commutator, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_sub]
  exact (((hasFinRange_dualHankel_r hha' hra' ha'_eq).sub
      (hasFinRange_hankel_r hhb' hrb' hb'_eq)).comp_right _).sub
    (((hasFinRange_dualHankel_r hha hra ha_eq).sub
      (hasFinRange_hankel_r hhb hrb hb_eq)).comp_right _)

/-- Compactness of $[\Sigma_{a,b}, M_\eta]$ when $\eta \in C(\mathbb{T})$. -/
theorem isCompactOperator_transposedPairedOp_commutator_continuous
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : C(UnitAddCircle, ℂ)) :
    IsCompactOperator
      (transposedPairedOp a b ∘L
          Lp.multiplicationOperator (E := ℂ)
            (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c) -
        Lp.multiplicationOperator (E := ℂ)
            (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ c) ∘L
          transposedPairedOp a b) := by
  let η := ContinuousMap.toLp ∞ μT ℂ c
  have hcomm := transposedPairedOp_commutator a b η η
  rw [transposedPairedOp_self, sub_self, Lp.multiplicationOperator_zero,
    ContinuousLinearMap.comp_zero, sub_zero] at hcomm
  rw [hcomm, ContinuousLinearMap.coe_comp]
  exact ((isCompact_dualHankel_c (zero_mem coanalyticMultiplierSubalgebra) (zero_add η).symm).sub
    (isCompact_hankel_c (zero_mem hardyMultiplierAlgebra) (zero_add η).symm)).comp_clm _

/-- Finite rank of $[\Sigma_{a,b}, M_\eta]$ when $\eta \in \mathcal{R}$. -/
theorem hasFiniteRange_transposedPairedOp_commutator_rational
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hη : η ∈ circleRationalSubalgebra) :
    ((transposedPairedOp a b ∘L Lp.multiplicationOperator (E := ℂ) η -
        Lp.multiplicationOperator (E := ℂ) η ∘L transposedPairedOp a b :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ]
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ]
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))).HasFiniteRange := by
  have hcomm := transposedPairedOp_commutator a b η η
  rw [transposedPairedOp_self, sub_self, Lp.multiplicationOperator_zero,
    ContinuousLinearMap.comp_zero, sub_zero] at hcomm
  rw [hcomm, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_sub]
  exact ((hasFinRange_dualHankel_r (zero_mem coanalyticMultiplierSubalgebra) hη
      (zero_add η).symm).sub
    (hasFinRange_hankel_r (zero_mem hardyMultiplierAlgebra) hη (zero_add η).symm)).comp_right _

/-- Counterexample showing that placing regularity hypotheses on $(\tilde a, \tilde b)$ rather
than $(a, b)$ in $\Sigma_{a,b}\Sigma_{\tilde a,\tilde b} - \Sigma_{a\tilde a, b\tilde b}$ fails:
for nondegenerate $(a, b) = (2, \overline{\mathrm{atomicSingularInner}\,1})$ and constant
$(\tilde a, \tilde b) = (1, 2)$, the defect operator is not compact. -/
theorem errata_prop_2_9_counterexample :
    let a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := algebraMap ℂ _ 2
    let b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := star (atomicSingularInner 1)
    let a' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := 1
    let b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := algebraMap ℂ _ 2
    IsNondegeneratePair a b ∧ IsNondegeneratePair a' b' ∧
      a' ∈ coanalyticMultiplierSubalgebra ∧ b' ∈ hardyMultiplierAlgebra ∧
      ¬ IsCompactOperator
        (transposedPairedOp a b ∘L transposedPairedOp a' b' -
          transposedPairedOp (a * a') (b * b')) := by
  intro a b a' b'
  have hb_norm1 : ∀ᵐ t ∂μT, ‖b t‖ = 1 := by
    filter_upwards [(isInnerMultiplier_atomicSingularInner 1 zero_le_one).ae_norm_eq_one,
      Lp.coeFn_star (atomicSingularInner 1)] with t ht hst
    rw [hst, Pi.star_apply, norm_star, ht]
  have ha_ae : ∀ᵐ t ∂μT, a t = 2 := Lp.coeFn_algebraMap (R := ℂ) (μ := μT) 2
  have ha'_ae : ∀ᵐ t ∂μT, a' t = 1 := Lp.coeFn_one (E := ℂ) (μ := μT)
  have hb'_ae : ∀ᵐ t ∂μT, b' t = 2 := Lp.coeFn_algebraMap (R := ℂ) (μ := μT) 2
  have hab_ae : ∀ᵐ t ∂μT, a t ≠ b t := by
    filter_upwards [ha_ae, hb_norm1] with t hat hbt heq
    have hn := congrArg norm heq; rw [hat, hbt] at hn; norm_num at hn
  have ha'b'_ae : ∀ᵐ t ∂μT, a' t ≠ b' t := by
    filter_upwards [ha'_ae, hb'_ae] with t h1 h2 heq; rw [h1, h2] at heq; norm_num at heq
  refine ⟨isNondegeneratePair_iff.mpr ⟨isStandingPair_iff.mpr
    ⟨ha_ae.mono fun _ ht ↦ by rw [ht]; norm_num,
     hb_norm1.mono fun _ ht h0 ↦ by rw [h0, norm_zero] at ht; norm_num at ht, Or.inr hab_ae⟩,
    ne_of_ae_ne hab_ae⟩,
    isNondegeneratePair_iff.mpr ⟨isStandingPair_iff.mpr
      ⟨ha'_ae.mono fun _ ht ↦ by rw [ht]; norm_num,
       hb'_ae.mono fun _ ht ↦ by rw [ht]; norm_num, Or.inr ha'b'_ae⟩, ne_of_ae_ne ha'b'_ae⟩,
    one_mem coanalyticMultiplierSubalgebra, algebraMap_mem hardyMultiplierAlgebra 2, ?_⟩
  intro hcomp
  have ha'b'_eq : a' - b' = algebraMap ℂ LinfT (-1) := by
    rw [show a' = algebraMap ℂ LinfT 1 from (map_one _).symm, ← map_sub]; norm_num
  have ha_comp : hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a ∘L
      hardySubmoduleᗮ.starProjection = 0 := by
    rw [comp_dualHankel_comp]
    have h0 : dualHankel a = 0 :=
      (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra a).mpr (by
        change star (algebraMap ℂ LinfT 2) ∈ hardyMultiplierAlgebra
        rw [star_algebraMap_linf]; exact algebraMap_mem hardyMultiplierAlgebra _)
    rw [h0, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  have hdiff : transposedPairedOp a b ∘L transposedPairedOp a' b' -
      transposedPairedOp (a * a') (b * b') =
      -(hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b ∘L
        hardySubmodule.starProjection) := by
    rw [transposedPairedOp_comp_sub_transposedPairedOp_mul, ha_comp, sub_zero, ha'b'_eq,
      Lp.multiplicationOperator_algebraMap, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id]
    ext1 f; simp
  rw [hdiff] at hcomp
  have hcomp' : IsCompactOperator (hardySubmoduleᗮ.subtypeL ∘L hankel b ∘L
      hardySubmodule.orthogonalProjectionOnto) := by
    rw [← comp_hankel_comp]; simpa using hcomp.neg
  have hsub := (hcomp'.comp_clm hardySubmodule.subtypeL).clm_comp
    hardySubmoduleᗮ.orthogonalProjectionOnto
  have heq :
      (⇑hardySubmoduleᗮ.orthogonalProjectionOnto ∘
        ⇑(hardySubmoduleᗮ.subtypeL ∘L hankel b ∘L hardySubmodule.orthogonalProjectionOnto) ∘
        ⇑hardySubmodule.subtypeL) = ⇑(hankel b) := by
    ext1 f
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have hf : hardySubmodule.orthogonalProjectionOnto (f : L2T) = f := Subtype.ext <| by
      rw [← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.mpr f.2]
    rw [hf]; apply Subtype.ext
    rw [← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.mpr (hankel b f).2]
  exact not_isCompactOperator_hankel_star_atomicSingularInner (heq ▸ hsub)

/-! ### 3. Gu's Commutant Classification for Paired and Transposed Paired Operators -/

private lemma pairedOp_commutator_apply_hardy (a b a' b' : LinfT) (f : HardySpace) :
    (pairedOp a b ∘L pairedOp a' b' - pairedOp a' b' ∘L pairedOp a b) (f : L2T) =
      (a' - b') • (hankel a f : L2T) - (a - b) • (hankel a' f : L2T) := by
  have hf : hardySubmodule.orthogonalProjectionOnto (f : L2T) = f := Subtype.ext <| by
    rw [← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.mpr f.2]
  have hf0 : hardySubmoduleᗮ.orthogonalProjectionOnto (f : L2T) = 0 := Subtype.ext <| by
    rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_apply_eq_zero f.2,
      ZeroMemClass.coe_zero]
  rw [pairedOp_commutator, comp_dualHankel_comp, comp_dualHankel_comp, comp_hankel_comp,
    comp_hankel_comp]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Lp.multiplicationOperator_apply, hf, hf0, map_zero, zero_sub, lpSMul_neg]
  abel

private lemma pairedOp_commutator_apply_orthogonal (a b a' b' : LinfT) (g : ↥hardySubmoduleᗮ) :
    (pairedOp a b ∘L pairedOp a' b' - pairedOp a' b' ∘L pairedOp a b) (g : L2T) =
      (a - b) • (dualHankel b' g : L2T) - (a' - b') • (dualHankel b g : L2T) := by
  have hg : hardySubmoduleᗮ.orthogonalProjectionOnto (g : L2T) = g := Subtype.ext <| by
    rw [← Submodule.starProjection_apply, Submodule.starProjection_eq_self_iff.mpr g.2]
  have hg0 : hardySubmodule.orthogonalProjectionOnto (g : L2T) = 0 := Subtype.ext <| by
    rw [← Submodule.starProjection_apply, starProjection_eq_zero_iff.mpr g.2, ZeroMemClass.coe_zero]
  rw [pairedOp_commutator, comp_dualHankel_comp, comp_dualHankel_comp, comp_hankel_comp,
    comp_hankel_comp]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    Lp.multiplicationOperator_apply, hg, hg0, map_zero, sub_zero]

private lemma commute_pairedOp_conjFlip {a b a' b' : LinfT}
    (hcomm : Commute (pairedOp a b) (pairedOp a' b')) :
    Commute (pairedOp (star b) (star a)) (pairedOp (star b') (star a')) := by
  have hconj : ∀ (u v : LinfT) (f : L2T),
      pairedOp (star v) (star u) f = l2ConjFlip (pairedOp u v (l2ConjFlip f)) := fun u v f ↦ by
    have hsym := (star_pairedOp_apply u v (l2ConjFlip f)).1
    rw [l2ConjFlip_involutive] at hsym
    have hmul := congrArg (fourierLp (T := 1) ∞ (-1) • ·) hsym.symm
    have hprod : (fourierLp (T := 1) ∞ (-1) * fourierLp (T := 1) ∞ 1 : LinfT) = 1 := by
      rw [fourierLp_mul_fourierLp, show (-1 : ℤ) + 1 = 0 by ring, fourierLp_zero_eq_one]
    rwa [lpSMul_lpSMul, hprod, one_lpSMul, ← l2ConjFlip_def] at hmul
  rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hconj a' b' f, hconj a b (l2ConjFlip (pairedOp a' b' (l2ConjFlip f))), l2ConjFlip_involutive,
    hconj a b f, hconj a' b' (l2ConjFlip (pairedOp a b (l2ConjFlip f))), l2ConjFlip_involutive]
  exact congrArg l2ConjFlip (congrArg (fun T : L2T →L[ℂ] L2T ↦ T (l2ConjFlip f)) hcomm.eq)

private lemma coanalyticConjFlip_hankel_hardyShift (η : LinfT) (f : HardySpace) :
    coanalyticConjFlip (hankel η (hardyShift f)) =
      hardyBackwardShift (coanalyticConjFlip (hankel η f)) := by
  apply hardyBasis.repr.injective; ext m
  rw [hardyBasis_repr_coanalyticConjFlip, hardyBasis_repr_hardyBackwardShift,
    hardyBasis_repr_coanalyticConjFlip]
  congr 1
  rw [negativeHardyBasis_repr, negativeHardyBasis_repr, coe_hankel_apply, coe_hankel_apply,
    fourierCoeff_lp_sub, fourierCoeff_lp_sub,
    fourierCoeff_hardySubmodule_starProjection, fourierCoeff_hardySubmodule_starProjection]
  have hm0 : ¬ (0 ≤ -(m : ℤ) - 1) := by omega
  have hm1 : ¬ (0 ≤ -((m + 1 : ℕ) : ℤ) - 1) := by omega
  simp only [hm0, hm1, ↓reduceIte, sub_zero]
  rw [coe_hardyShift_apply, lpSMul_lpSMul, mul_comm η (fourierLp (T := 1) ∞ 1), ← lpSMul_lpSMul,
    fourierCoeff_fourierLp_smul]
  congr 2; omega

private lemma coanalyticConjFlip_hankel_hardyShift_pow (η : LinfT) (k : ℕ) (f : HardySpace) :
    coanalyticConjFlip (hankel η ((hardyShift ^ k) f)) =
      (hardyBackwardShift ^ k) (coanalyticConjFlip (hankel η f)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
      coanalyticConjFlip_hankel_hardyShift, ih]

private lemma hardyBasis_repr_hardyBackwardShift_pow (x : HardySpace) (k m : ℕ) :
    hardyBasis.repr ((hardyBackwardShift ^ k) x) m = hardyBasis.repr x (m + k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, hardyBasis_repr_hardyBackwardShift, ih, add_assoc,
      add_comm 1 k]

private lemma fourierCoeff_hardy_mul_eq_sum (u v : HardySpace) (n : ℕ) :
    fourierCoeff (fun t ↦ (u : L2T) t * (v : L2T) t) (n : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        fourierCoeff (u : L2T) (k : ℤ) * fourierCoeff (v : L2T) ((n - k : ℕ) : ℤ) := by
  have hs := (Lp.memLp (u : L2T)).hasSum_fourierCoeff_mul (Lp.memLp (v : L2T)) (n : ℤ)
  have hzero : ∀ m : ℤ, m ∉ (Finset.range (n + 1)).image Nat.cast →
      fourierCoeff (u : L2T) m * fourierCoeff (v : L2T) ((n : ℤ) - m) = 0 := by
    intro m hm; rw [Finset.mem_image] at hm
    rcases lt_or_ge m 0 with hm0 | hm0
    · rw [HardySpace.fourierCoeff_eq_zero u hm0, zero_mul]
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hm0
      have hkn : n < k := by
        by_contra hle; exact hm ⟨k, Finset.mem_range.mpr (by omega), hk.symm⟩
      rw [HardySpace.fourierCoeff_eq_zero v (by omega), mul_zero]
  change fourierCoeff ((u : UnitAddCircle → ℂ) * (v : UnitAddCircle → ℂ)) (n : ℤ) = _
  rw [← hs.tsum_eq, tsum_eq_sum hzero, Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma diskFunction_mul_eq_diskFunction_mul {u₁ v₁ u₂ v₂ : HardySpace}
    (hae : ∀ᵐ t ∂μT, (u₁ : L2T) t * (v₁ : L2T) t = (u₂ : L2T) t * (v₂ : L2T) t)
    {w : ℂ} (hw : ‖w‖ < 1) :
    u₁.diskFunction w * v₁.diskFunction w = u₂.diskFunction w * v₂.diskFunction w := by
  have hd : ∀ u v : HardySpace,
      u.diskFunction w * v.diskFunction w =
        ∑' n : ℕ, fourierCoeff (fun t ↦ (u : L2T) t * (v : L2T) t) (n : ℤ) * w ^ n := by
    intro u v
    let f : ℕ → ℂ := fun n ↦ fourierCoeff (u : L2T) (n : ℤ) * w ^ n
    let g : ℕ → ℂ := fun n ↦ fourierCoeff (v : L2T) (n : ℤ) * w ^ n
    have hf_norm := u.summable_norm_fourierCoeff_mul_pow hw
    have hg_norm := v.summable_norm_fourierCoeff_mul_pow hw
    have hprod_norm : Summable fun x : ℕ × ℕ ↦ ‖f x.1 * g x.2‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ norm_mul_le _ _)
        (hf_norm.mul_of_nonneg hg_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    rw [HardySpace.diskFunction_def, HardySpace.diskFunction_def,
      hf_norm.of_norm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg_norm.of_norm hprod_norm.of_norm]
    refine tsum_congr fun n ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i * g j),
      fourierCoeff_hardy_mul_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [f, g]
    rw [mul_assoc, mul_left_comm (w ^ k), ← pow_add, Nat.add_sub_cancel' hk_le, mul_assoc]
  rw [hd u₁ v₁, hd u₂ v₂]; simp_rw [fourierCoeff_congr_ae hae]

private lemma diskFunction_hankel_collinear_step {a a' : LinfT} (f₁ : HardySpace)
    (hae : ∀ᵐ t ∂μT,
      (coanalyticConjFlip (hankel a f₁) : L2T) t *
          (coanalyticConjFlip (hankel a' (hardyShift f₁)) : L2T) t =
        (coanalyticConjFlip (hankel a' f₁) : L2T) t *
          (coanalyticConjFlip (hankel a (hardyShift f₁)) : L2T) t)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (coanalyticConjFlip (hankel a f₁)).diskFunction w *
        (coanalyticConjFlip (hankel a' f₁)).diskFunction 0 =
      (coanalyticConjFlip (hankel a' f₁)).diskFunction w *
        (coanalyticConjFlip (hankel a f₁)).diskFunction 0 := by
  have hmul := diskFunction_mul_eq_diskFunction_mul hae hw
  rw [coanalyticConjFlip_hankel_hardyShift a' f₁,
    coanalyticConjFlip_hankel_hardyShift a f₁] at hmul
  have hmul_w := congrArg (w * ·) hmul
  rw [mul_left_comm w, diskFunction_hardyBackwardShift _ hw,
    mul_left_comm w, diskFunction_hardyBackwardShift _ hw] at hmul_w
  linear_combination -hmul_w

private lemma prod_hankel_ae {a b a' b' : LinfT}
    (hab_sub : ∀ᵐ t ∂μT, (a - b) t ≠ 0)
    (heval_h : ∀ f : HardySpace, (a - b) • (hankel a' f : L2T) = (a' - b') • (hankel a f : L2T))
    (f₁ f : HardySpace) :
    ∀ᵐ t ∂μT,
      (hankel a f₁ : L2T) t * (hankel a' f : L2T) t =
        (hankel a' f₁ : L2T) t * (hankel a f : L2T) t := by
  have h1 : (((a - b) • (hankel a' f₁ : L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      (((a' - b') • (hankel a f₁ : L2T) : L2T) : UnitAddCircle → ℂ) := by rw [heval_h f₁]
  have h2 : (((a - b) • (hankel a' f : L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      (((a' - b') • (hankel a f : L2T) : L2T) : UnitAddCircle → ℂ) := by rw [heval_h f]
  filter_upwards [hab_sub, h1, h2,
    Lp.coeFn_lpSMul (r := 2) (a - b) (hankel a' f₁ : L2T),
    Lp.coeFn_lpSMul (r := 2) (a' - b') (hankel a f₁ : L2T),
    Lp.coeFn_lpSMul (r := 2) (a - b) (hankel a' f : L2T),
    Lp.coeFn_lpSMul (r := 2) (a' - b') (hankel a f : L2T)]
    with t ht h1t h2t s1 s2 s3 s4
  rw [s1, s2, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul] at h1t
  rw [s3, s4, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul] at h2t
  apply mul_left_cancel₀ ht
  calc (a - b) t * ((hankel a f₁ : L2T) t * (hankel a' f : L2T) t)
      = (hankel a f₁ : L2T) t * ((a - b) t * (hankel a' f : L2T) t) := by ring
    _ = (hankel a f₁ : L2T) t * ((a' - b') t * (hankel a f : L2T) t) :=
        congrArg ((hankel a f₁ : L2T) t * ·) h2t
    _ = ((a' - b') t * (hankel a f₁ : L2T) t) * (hankel a f : L2T) t := by ring
    _ = ((a - b) t * (hankel a' f₁ : L2T) t) * (hankel a f : L2T) t :=
        congrArg (· * (hankel a f : L2T) t) h1t.symm
    _ = (a - b) t * ((hankel a' f₁ : L2T) t * (hankel a f : L2T) t) := by ring

private lemma hankel_collinear_witness {a b a' b' : LinfT}
    (hab_sub : ∀ᵐ t ∂μT, (a - b) t ≠ 0) (ha'b'_sub : ∀ᵐ t ∂μT, (a' - b') t ≠ 0)
    (heval_h : ∀ f : HardySpace, (a - b) • (hankel a' f : L2T) = (a' - b') • (hankel a f : L2T))
    (hhankel_ne : hankel a ≠ 0) :
    ∃ (c₀ : ℂ) (f₁ : HardySpace),
      c₀ ≠ 0 ∧ hankel a f₁ ≠ 0 ∧ hankel a' f₁ = c₀ • hankel a f₁ := by
  let U : HardySpace → HardySpace := fun f ↦ coanalyticConjFlip (hankel a f)
  let V : HardySpace → HardySpace := fun f ↦ coanalyticConjFlip (hankel a' f)
  obtain ⟨f₁, hUf₁_0⟩ : ∃ f₁ : HardySpace, (U f₁).diskFunction 0 ≠ 0 := by
    obtain ⟨f₀, hf₀⟩ : ∃ f₀ : HardySpace, hankel a f₀ ≠ 0 := by
      by_contra h; push Not at h; exact hhankel_ne (ContinuousLinearMap.ext h)
    have hU0_ne : U f₀ ≠ 0 := fun h0 ↦ hf₀ <| by
      have := congrArg coanalyticConjFlipSymm h0; simpa [U] using this
    obtain ⟨k, hk⟩ : ∃ k : ℕ, hardyBasis.repr (U f₀) k ≠ 0 := by
      by_contra h; push Not at h
      exact hU0_ne (hardyBasis.repr.injective (by ext k; simp [h k]))
    refine ⟨(hardyShift ^ k) f₀, ?_⟩
    rw [HardySpace.diskFunction_apply_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      ← hardyBasis_repr (U ((hardyShift ^ k) f₀)) 0]
    dsimp only [U]
    rw [coanalyticConjFlip_hankel_hardyShift_pow, hardyBasis_repr_hardyBackwardShift_pow,
      Nat.zero_add]
    exact hk
  have hUf₁_ne : U f₁ ≠ 0 := fun h0 ↦ hUf₁_0 (by rw [h0, HardySpace.diskFunction_zero])
  have hf₁_ne : hankel a f₁ ≠ 0 := fun h0 ↦ hUf₁_ne <| by
    dsimp only [U]; rw [h0, coanalyticConjFlip_zero]
  have hflip_ae : ∀ g : ↥hardySubmoduleᗮ, ∀ᵐ t ∂μT,
      ((coanalyticConjFlip g : HardySpace) : L2T) t =
        fourier (T := 1) (-1) t * starRingEnd ℂ ((g : L2T) t) := fun g ↦ by
    filter_upwards [coeFn_fourierLp_smul (-1) (star (g : L2T)), Lp.coeFn_star (g : L2T)]
      with t h1 h2
    rw [coe_coanalyticConjFlip, h1, h2, Pi.star_apply, RCLike.star_def]
  have hprod_UV : ∀ f : HardySpace, ∀ᵐ t ∂μT,
      (U f₁ : L2T) t * (V f : L2T) t = (V f₁ : L2T) t * (U f : L2T) t := fun f ↦ by
    filter_upwards [prod_hankel_ae hab_sub heval_h f₁ f, hflip_ae (hankel a f₁),
      hflip_ae (hankel a' f), hflip_ae (hankel a' f₁), hflip_ae (hankel a f)]
      with t hpt h1 h2 h3 h4
    have hc := congrArg (starRingEnd ℂ) hpt; simp only [map_mul] at hc
    dsimp only [U, V]
    calc ((coanalyticConjFlip (hankel a f₁) : HardySpace) : L2T) t *
          ((coanalyticConjFlip (hankel a' f) : HardySpace) : L2T) t
        = (fourier (T := 1) (-1) t * starRingEnd ℂ ((hankel a f₁ : L2T) t)) *
            (fourier (T := 1) (-1) t * starRingEnd ℂ ((hankel a' f : L2T) t)) :=
          congrArg₂ (· * ·) h1 h2
      _ = (fourier (T := 1) (-1) t * fourier (T := 1) (-1) t) *
            (starRingEnd ℂ ((hankel a f₁ : L2T) t) * starRingEnd ℂ ((hankel a' f : L2T) t)) := by
          ring
      _ = (fourier (T := 1) (-1) t * fourier (T := 1) (-1) t) *
            (starRingEnd ℂ ((hankel a' f₁ : L2T) t) * starRingEnd ℂ ((hankel a f : L2T) t)) :=
          congrArg ((fourier (T := 1) (-1) t * fourier (T := 1) (-1) t) * ·) hc
      _ = (fourier (T := 1) (-1) t * starRingEnd ℂ ((hankel a' f₁ : L2T) t)) *
            (fourier (T := 1) (-1) t * starRingEnd ℂ ((hankel a f : L2T) t)) := by
          ring
      _ = ((coanalyticConjFlip (hankel a' f₁) : HardySpace) : L2T) t *
            ((coanalyticConjFlip (hankel a f) : HardySpace) : L2T) t :=
          (congrArg₂ (· * ·) h3 h4).symm
  have hdisk : ∀ w : ℂ, ‖w‖ < 1 →
      (U f₁).diskFunction w * (V f₁).diskFunction 0 =
        (V f₁).diskFunction w * (U f₁).diskFunction 0 := fun w hw ↦
    diskFunction_hankel_collinear_step f₁ (hprod_UV (hardyShift f₁)) hw
  let d₀ : ℂ := (V f₁).diskFunction 0 / (U f₁).diskFunction 0
  have hV_eq : coanalyticConjFlip (hankel a' f₁) = d₀ • coanalyticConjFlip (hankel a f₁) := by
    change V f₁ = d₀ • U f₁
    rw [← sub_eq_zero, ← HardySpace.eqOn_diskFunction_zero_iff]
    intro w hw; rw [Metric.mem_ball, dist_zero_right] at hw
    rw [HardySpace.diskFunction_sub _ _ hw, HardySpace.diskFunction_smul, Pi.zero_apply,
      sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hUf₁_0]
    exact (hdisk w hw).symm.trans (mul_comm _ _)
  have hhankel_f₁ : hankel a' f₁ = starRingEnd ℂ d₀ • hankel a f₁ :=
    calc hankel a' f₁
        = coanalyticConjFlipSymm (coanalyticConjFlip (hankel a' f₁)) :=
          (coanalyticConjFlipSymm_coanalyticConjFlip (hankel a' f₁)).symm
      _ = coanalyticConjFlipSymm (d₀ • coanalyticConjFlip (hankel a f₁)) :=
          congrArg coanalyticConjFlipSymm hV_eq
      _ = starRingEnd ℂ d₀ • coanalyticConjFlipSymm (coanalyticConjFlip (hankel a f₁)) :=
          coanalyticConjFlipSymm_smul d₀ (coanalyticConjFlip (hankel a f₁))
      _ = starRingEnd ℂ d₀ • hankel a f₁ :=
          congrArg (starRingEnd ℂ d₀ • ·) (coanalyticConjFlipSymm_coanalyticConjFlip (hankel a f₁))
  have hc₀_ne : starRingEnd ℂ d₀ ≠ 0 := fun hc0 ↦ by
    have heq := heval_h f₁
    rw [hhankel_f₁, hc0, zero_smul, ZeroMemClass.coe_zero, lpSMul_zero] at heq
    exact hf₁_ne (Subtype.ext (eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero ha'b'_sub heq.symm))
  exact ⟨starRingEnd ℂ d₀, f₁, hc₀_ne, hf₁_ne, hhankel_f₁⟩

private lemma hankel_collinear_of_commute {a b a' b' : LinfT}
    (hab_sub : ∀ᵐ t ∂μT, (a - b) t ≠ 0) (ha'b'_sub : ∀ᵐ t ∂μT, (a' - b') t ≠ 0)
    (heval_h : ∀ f : HardySpace, (a - b) • (hankel a' f : L2T) = (a' - b') • (hankel a f : L2T))
    (hhankel_ne : hankel a ≠ 0) :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧ a' - b' = c₀ • (a - b) := by
  obtain ⟨c₀, f₁, hc₀_ne, hf₁_ne, hhankel_f₁⟩ :=
    hankel_collinear_witness hab_sub ha'b'_sub heval_h hhankel_ne
  let Uf₁ : HardySpace := coanalyticConjFlip (hankel a f₁)
  have hUf₁_ne : Uf₁ ≠ 0 := fun h0 ↦ hf₁_ne <| by
    have := congrArg coanalyticConjFlipSymm h0
    dsimp only [Uf₁] at this
    rwa [coanalyticConjFlipSymm_coanalyticConjFlip, coanalyticConjFlipSymm_zero] at this
  have h_ae_ne : ∀ᵐ t ∂μT, (hankel a f₁ : L2T) t ≠ 0 := by
    have hsym : (hankel a f₁ : L2T) = fourierLp (T := 1) ∞ (-1) • star (Uf₁ : L2T) := by
      have h := congrArg Subtype.val (coanalyticConjFlipSymm_coanalyticConjFlip (hankel a f₁))
      rw [coe_coanalyticConjFlipSymm] at h
      exact h.symm
    rw [hsym]
    filter_upwards [HardySpace.ae_ne_zero hUf₁_ne, coeFn_fourierLp_smul (-1) (star (Uf₁ : L2T)),
      Lp.coeFn_star (Uf₁ : L2T)] with t hUt hsm hst
    rw [hsm, hst, Pi.star_apply]
    exact mul_ne_zero (fourier_ne_zero' (-1) t) (star_ne_zero.mpr hUt)
  refine ⟨c₀, hc₀_ne, Lp.ext ?_⟩
  have hmul : ((a' - b') - c₀ • (a - b)) • (hankel a f₁ : L2T) = 0 := by
    rw [sub_lpSMul, smul_lpSMul, ← heval_h f₁, hhankel_f₁, Submodule.coe_smul_of_tower,
      lpSMul_smul_scalar, sub_self]
  rw [Lp.eq_zero_iff_ae_eq_zero] at hmul
  filter_upwards [h_ae_ne, hmul, Lp.coeFn_lpSMul (r := 2) ((a' - b') - c₀ • (a - b))
      (hankel a f₁ : L2T), Lp.coeFn_sub (a' - b') (c₀ • (a - b))] with t ht hz hsm hsub
  rw [hsm, Pi.smul_apply', smul_eq_mul] at hz
  have hdiff0 := (mul_eq_zero.mp hz).resolve_right ht
  rwa [hsub, Pi.sub_apply, sub_eq_zero] at hdiff0

private lemma affine_of_sub_smul_eq_algebraMap {x y : LinfT} {c₀ nu : ℂ} (hc₀ : c₀ ≠ 0)
    (h : y - c₀ • x = algebraMap ℂ LinfT nu) :
    x = c₀⁻¹ • y + algebraMap ℂ LinfT (-(c₀⁻¹ * nu)) := by
  apply Lp.ext
  have hae : ((y - c₀ • x : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
      ((algebraMap ℂ LinfT nu : LinfT) : UnitAddCircle → ℂ) := by rw [h]
  filter_upwards [hae, Lp.coeFn_sub y (c₀ • x), Lp.coeFn_smul c₀ x,
    Lp.coeFn_algebraMap (R := ℂ) (μ := μT) nu,
    Lp.coeFn_add (c₀⁻¹ • y) (algebraMap ℂ LinfT (-(c₀⁻¹ * nu))),
    Lp.coeFn_smul c₀⁻¹ y, Lp.coeFn_algebraMap (R := ℂ) (μ := μT) (-(c₀⁻¹ * nu))]
    with t h1 h2 h3 h4 h5 h6 h7
  rw [h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4] at h1
  rw [h5, Pi.add_apply, h6, Pi.smul_apply, smul_eq_mul, h7]
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1 ⊢
  have hmul := congrArg (c₀⁻¹ * ·) h1
  calc x t = c₀⁻¹ * (c₀ * x t) := by rw [← mul_assoc, inv_mul_cancel₀ hc₀, one_mul]
    _ = c₀⁻¹ * y t + -(c₀⁻¹ * nu) := by linear_combination -hmul

private lemma commute_pairedOp_hankel_ne_zero {a b a' b' : LinfT}
    (hab : ∀ᵐ t ∂μT, a t ≠ b t) (ha'b' : ∀ᵐ t ∂μT, a' t ≠ b' t)
    (hcomm : Commute (pairedOp a b) (pairedOp a' b')) (ha_nmem : a ∉ hardyMultiplierAlgebra) :
    ∃ lam mu : ℂ,
      a = lam • a' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
      b = lam • b' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu := by
  have hab_sub := ae_sub_ne_zero_of_ae_ne hab
  have ha'b'_sub := ae_sub_ne_zero_of_ae_ne ha'b'
  have hcomm_diff : pairedOp a b ∘L pairedOp a' b' - pairedOp a' b' ∘L pairedOp a b = 0 := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
    exact sub_eq_zero.mpr hcomm.eq
  have heval_h : ∀ f : HardySpace,
      (a - b) • (hankel a' f : L2T) = (a' - b') • (hankel a f : L2T) := fun f ↦ by
    have h0 := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (f : L2T)) hcomm_diff
    rw [pairedOp_commutator_apply_hardy, zero_apply, sub_eq_zero] at h0; exact h0.symm
  have heval_dh : ∀ g : ↥hardySubmoduleᗮ,
      (a - b) • (dualHankel b' g : L2T) = (a' - b') • (dualHankel b g : L2T) := fun g ↦ by
    have h0 := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (g : L2T)) hcomm_diff
    rw [pairedOp_commutator_apply_orthogonal, zero_apply, sub_eq_zero] at h0; exact h0
  have hhankel_ne : hankel a ≠ 0 := fun h0 ↦ ha_nmem <|
    (mem_hardyMultiplierAlgebra_iff a).mpr ((hankel_eq_zero_iff a).mp h0)
  obtain ⟨c₀, hc₀_ne, ha'b'_eq⟩ :=
    hankel_collinear_of_commute hab_sub ha'b'_sub heval_h hhankel_ne
  have ha_diff : a' - c₀ • a ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff, ← hankel_eq_zero_iff]
    refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
    rw [zero_apply, ZeroMemClass.coe_zero, map_sub, map_smul, sub_apply, smul_apply,
      Submodule.coe_sub, Submodule.coe_smul_of_tower]
    refine eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero hab_sub ?_
    rw [lpSMul_sub, heval_h f, ha'b'_eq, smul_lpSMul, lpSMul_smul_scalar, sub_self]
  have hb_diff : b' - c₀ • b ∈ coanalyticMultiplierSubalgebra := by
    rw [mem_coanalyticMultiplierSubalgebra_iff_star,
      ← dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra]
    refine ContinuousLinearMap.ext fun g ↦ Subtype.ext ?_
    rw [zero_apply, ZeroMemClass.coe_zero, map_sub, map_smul, sub_apply, smul_apply,
      Submodule.coe_sub, Submodule.coe_smul_of_tower]
    refine eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero hab_sub ?_
    rw [lpSMul_sub, heval_dh g, ha'b'_eq, smul_lpSMul, lpSMul_smul_scalar, sub_self]
  have hab_diff_eq : a' - c₀ • a = b' - c₀ • b := by
    rw [← sub_eq_zero]
    calc (a' - c₀ • a) - (b' - c₀ • b) = (a' - b') - c₀ • (a - b) := by rw [smul_sub]; abel
      _ = 0 := sub_eq_zero.mpr ha'b'_eq
  obtain ⟨nu, hnu⟩ := mem_range_algebraMap_of_mem_hardy_of_mem_coanalytic
    ha_diff (hab_diff_eq ▸ hb_diff)
  exact ⟨c₀⁻¹, -(c₀⁻¹ * nu),
    affine_of_sub_smul_eq_algebraMap hc₀_ne hnu.symm,
    affine_of_sub_smul_eq_algebraMap hc₀_ne (hnu.trans hab_diff_eq).symm⟩

/-- Gu's commutant characterization for paired operators under almost-everywhere nondegeneracy
$a \ne b$ a.e. and $\tilde a \ne \tilde b$ a.e. -/
theorem commute_pairedOp_iff_of_ae_ne
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (ha'b' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a' t ≠ b' t) :
    Commute (pairedOp a b) (pairedOp a' b') ↔
      (a ∈ hardyMultiplierAlgebra ∧ a' ∈ hardyMultiplierAlgebra ∧
        b ∈ coanalyticMultiplierSubalgebra ∧ b' ∈ coanalyticMultiplierSubalgebra) ∨
      ∃ lam mu : ℂ,
        a = lam • a' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
        b = lam • b' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu := by
  constructor
  · intro hcomm
    by_cases ha_mem : a ∈ hardyMultiplierAlgebra
    · by_cases hb_mem : b ∈ coanalyticMultiplierSubalgebra
      · have hab_sub := ae_sub_ne_zero_of_ae_ne hab
        have hcomm_diff : pairedOp a b ∘L pairedOp a' b' - pairedOp a' b' ∘L pairedOp a b = 0 := by
          rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
          exact sub_eq_zero.mpr hcomm.eq
        have ha'0 : hankel a' = 0 := by
          refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
          rw [zero_apply, ZeroMemClass.coe_zero]
          refine eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero hab_sub ?_
          have h0 := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (f : L2T)) hcomm_diff
          have ha0 : hankel a = 0 :=
            (hankel_eq_zero_iff a).mpr ((mem_hardyMultiplierAlgebra_iff a).mp ha_mem)
          rw [pairedOp_commutator_apply_hardy, ha0, zero_apply, ZeroMemClass.coe_zero, lpSMul_zero,
            zero_sub, zero_apply, neg_eq_zero] at h0
          exact h0
        have hb'0 : dualHankel b' = 0 := by
          refine ContinuousLinearMap.ext fun g ↦ Subtype.ext ?_
          rw [zero_apply, ZeroMemClass.coe_zero]
          refine eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero hab_sub ?_
          have h0 := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (g : L2T)) hcomm_diff
          have hb0 : dualHankel b = 0 :=
            (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra b).mpr
              ((mem_coanalyticMultiplierSubalgebra_iff_star b).mp hb_mem)
          rw [pairedOp_commutator_apply_orthogonal, hb0, zero_apply, ZeroMemClass.coe_zero,
            lpSMul_zero, sub_zero, zero_apply] at h0
          exact h0
        exact Or.inl ⟨ha_mem,
          (mem_hardyMultiplierAlgebra_iff a').mpr ((hankel_eq_zero_iff a').mp ha'0),
          hb_mem, (mem_coanalyticMultiplierSubalgebra_iff_star b').mpr
            ((dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra b').mp hb'0)⟩
      · have hsb : star b ∉ hardyMultiplierAlgebra := by
          rwa [← mem_coanalyticMultiplierSubalgebra_iff_star]
        obtain ⟨lam, mu, hb_eq, ha_eq⟩ := commute_pairedOp_hankel_ne_zero
          (ae_ne_of_star (hab.mono fun _ ht ↦ ht.symm))
          (ae_ne_of_star (ha'b'.mono fun _ ht ↦ ht.symm)) (commute_pairedOp_conjFlip hcomm) hsb
        obtain ⟨h1, h2⟩ := eq_smul_add_algebraMap_star_iff.mp ⟨ha_eq, hb_eq⟩
        exact Or.inr ⟨star lam, star mu, by simpa using h1, by simpa using h2⟩
    · exact Or.inr (commute_pairedOp_hankel_ne_zero hab ha'b' hcomm ha_mem)
  · rintro (⟨ha, ha', hb, hb'⟩ | ⟨lam, mu, rfl, rfl⟩)
    · rw [commute_iff_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ← sub_eq_zero]
      refine ContinuousLinearMap.ext fun f ↦ ?_
      have ha0 : hankel a = 0 :=
        (hankel_eq_zero_iff a).mpr ((mem_hardyMultiplierAlgebra_iff a).mp ha)
      have ha'0 : hankel a' = 0 :=
        (hankel_eq_zero_iff a').mpr ((mem_hardyMultiplierAlgebra_iff a').mp ha')
      have hb0 : dualHankel b = 0 :=
        (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra b).mpr
          ((mem_coanalyticMultiplierSubalgebra_iff_star b).mp hb)
      have hb'0 : dualHankel b' = 0 :=
        (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra b').mpr
          ((mem_coanalyticMultiplierSubalgebra_iff_star b').mp hb')
      have hp := pairedOp_commutator_apply_hardy a b a' b'
        ⟨hardySubmodule.starProjection f, Submodule.starProjection_apply_mem _ f⟩
      have hm := pairedOp_commutator_apply_orthogonal a b a' b'
        ⟨hardySubmoduleᗮ.starProjection f, Submodule.starProjection_apply_mem _ f⟩
      simp only [ha0, ha'0, zero_apply, ZeroMemClass.coe_zero, lpSMul_zero, sub_self] at hp
      simp only [hb0, hb'0, zero_apply, ZeroMemClass.coe_zero, lpSMul_zero, sub_self] at hm
      rw [← hardySubmodule.starProjection_add_starProjection_orthogonal f, map_add]
      change _ + _ = 0
      rw [hp, hm, add_zero]
    · rw [pairedOp_add, pairedOp_smul, pairedOp_self, Lp.multiplicationOperator_algebraMap,
        commute_iff_eq]
      refine ContinuousLinearMap.ext fun f ↦ ?_
      simp [ContinuousLinearMap.mul_def]

/-- Gu's commutant characterization for nondegenerate paired operators. -/
theorem commute_pairedOp_iff_of_isNondegeneratePair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : IsNondegeneratePair a b) (ha'b' : IsNondegeneratePair a' b') :
    Commute (pairedOp a b) (pairedOp a' b') ↔
      (a ∈ hardyMultiplierAlgebra ∧ a' ∈ hardyMultiplierAlgebra ∧
        b ∈ coanalyticMultiplierSubalgebra ∧ b' ∈ coanalyticMultiplierSubalgebra) ∨
      ∃ lam mu : ℂ,
        a = lam • a' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
        b = lam • b' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu :=
  commute_pairedOp_iff_of_ae_ne hab.ae_ne ha'b'.ae_ne

/-- When $a - b \ne 0$ a.e., $S_{a,b}$ commutes with $M_\eta$ iff $\eta \in \mathbb{C} \cdot 1$. -/
theorem commute_pairedOp_multiplicationOperator_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Commute (pairedOp a b) (Lp.multiplicationOperator (E := ℂ) η) ↔
      η ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) := by
  have hab_sub := ae_sub_ne_zero_of_ae_ne hab
  constructor
  · intro hcomm
    have h0 : Lp.multiplicationOperator (E := ℂ) (a - b) ∘L
        (hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) η ∘L
          hardySubmoduleᗮ.starProjection -
        hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) η ∘L
          hardySubmodule.starProjection) = 0 := by
      have hdiff := pairedOp_commutator a b η η
      rw [pairedOp_self, sub_self, Lp.multiplicationOperator_zero, ContinuousLinearMap.zero_comp,
        sub_zero, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
        sub_eq_zero.mpr hcomm.eq] at hdiff
      exact hdiff.symm
    have hdh : dualHankel η = 0 := by
      refine ContinuousLinearMap.ext fun g ↦ Subtype.ext ?_
      rw [zero_apply, ZeroMemClass.coe_zero]
      refine eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero hab_sub ?_
      have hg := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (g : L2T)) h0
      rw [zero_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, starProjection_eq_zero_iff.mpr g.2, map_zero, map_zero,
        sub_zero, Lp.multiplicationOperator_apply, Submodule.starProjection_eq_self_iff.mpr g.2,
        Lp.multiplicationOperator_apply, proj_dualHankel] at hg
      exact hg
    have hh : hankel η = 0 := by
      refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
      rw [zero_apply, ZeroMemClass.coe_zero]
      refine eq_zero_of_lpSMul_eq_zero_of_ae_ne_zero hab_sub ?_
      have hf := congrArg (fun T : L2T →L[ℂ] L2T ↦ T (f : L2T)) h0
      rw [zero_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, Submodule.starProjection_orthogonal_apply_eq_zero f.2,
        map_zero, map_zero, zero_sub, Lp.multiplicationOperator_apply,
        Submodule.starProjection_eq_self_iff.mpr f.2, Lp.multiplicationOperator_apply,
        proj_hankel, lpSMul_neg, neg_eq_zero] at hf
      exact hf
    exact mem_range_algebraMap_of_mem_hardy_of_mem_coanalytic
      ((mem_hardyMultiplierAlgebra_iff η).mpr ((hankel_eq_zero_iff η).mp hh))
      ((mem_coanalyticMultiplierSubalgebra_iff_star η).mpr
        ((dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra η).mp hdh))
  · rintro ⟨c, rfl⟩
    rw [Lp.multiplicationOperator_algebraMap, commute_iff_eq]
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp [ContinuousLinearMap.mul_def]

/-- Complete commutant classification for standing symbol pairs $(a, b)$ and $(\tilde a, \tilde b)$
satisfying `IsStandingPair` (including the degenerate $a = b$ and $\tilde a = \tilde b$ cases). -/
theorem commute_pairedOp_iff_of_isStandingPair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : IsStandingPair a b) (ha'b' : IsStandingPair a' b') :
    Commute (pairedOp a b) (pairedOp a' b') ↔
      (a = b ∧ a' = b') ∨
      (a ∈ hardyMultiplierAlgebra ∧ a' ∈ hardyMultiplierAlgebra ∧
        b ∈ coanalyticMultiplierSubalgebra ∧ b' ∈ coanalyticMultiplierSubalgebra) ∨
      (∃ lam mu : ℂ,
        a = lam • a' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
        b = lam • b' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu) ∨
      (∃ mu : ℂ,
        a' = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
        b' = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu) := by
  rcases (isStandingPair_iff.mp hab).2.2 with rfl | hab_ae
  · rcases (isStandingPair_iff.mp ha'b').2.2 with rfl | ha'b'_ae
    · constructor
      · intro _; exact Or.inl ⟨rfl, rfl⟩
      · intro _
        rw [pairedOp_self, pairedOp_self, commute_iff_eq, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.mul_def]
        refine ContinuousLinearMap.ext fun f ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply]
        rw [lpSMul_lpSMul, lpSMul_lpSMul, mul_comm]
    · have ha'b'_ne := ne_of_ae_ne ha'b'_ae
      rw [pairedOp_self, Commute.symm_iff,
        commute_pairedOp_multiplicationOperator_iff ha'b'_ae a]
      constructor
      · rintro ⟨mu, rfl⟩; exact Or.inr <| Or.inr <| Or.inl ⟨0, mu, by simp, by simp⟩
      · rintro (⟨_, ha'b'⟩ | ⟨ha, _, hb, _⟩ | ⟨lam, mu, ha, hb⟩ | ⟨mu, rfl, rfl⟩)
        · exact False.elim (ha'b'_ne ha'b')
        · exact mem_range_algebraMap_of_mem_hardy_of_mem_coanalytic ha hb
        · have hlam : lam • (a' - b') = 0 := by
            have hsub := congrArg₂ (· - ·) ha hb
            rw [sub_self, add_sub_add_right_eq_sub, ← smul_sub] at hsub; exact hsub.symm
          rcases smul_eq_zero.mp hlam with rfl | h0
          · exact ⟨mu, by simpa using ha.symm⟩
          · exact False.elim (ha'b'_ne (sub_eq_zero.mp h0))
        · exact False.elim (ha'b'_ne rfl)
  · have hab_ne := ne_of_ae_ne hab_ae
    rcases (isStandingPair_iff.mp ha'b').2.2 with rfl | ha'b'_ae
    · rw [pairedOp_self, commute_pairedOp_multiplicationOperator_iff hab_ae a']
      constructor
      · rintro ⟨mu, rfl⟩; exact Or.inr <| Or.inr <| Or.inr ⟨mu, rfl, rfl⟩
      · rintro (⟨hab, _⟩ | ⟨_, ha', _, hb'⟩ | ⟨lam, mu, rfl, rfl⟩ | ⟨mu, ha', _⟩)
        · exact False.elim (hab_ne hab)
        · exact mem_range_algebraMap_of_mem_hardy_of_mem_coanalytic ha' hb'
        · exact False.elim (hab_ne rfl)
        · exact ⟨mu, ha'.symm⟩
    · have ha'b'_ne := ne_of_ae_ne ha'b'_ae
      rw [commute_pairedOp_iff_of_ae_ne hab_ae ha'b'_ae]
      refine ⟨fun h ↦ h.elim (fun x ↦ Or.inr (Or.inl x)) (fun x ↦ Or.inr (Or.inr (Or.inl x))), ?_⟩
      rintro (⟨hab, _⟩ | h | h | ⟨mu, rfl, rfl⟩)
      · exact False.elim (hab_ne hab)
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (ha'b'_ne rfl)

private lemma commute_adjoint_iff {T U : L2T →L[ℂ] L2T} :
    Commute (ContinuousLinearMap.adjoint T) (ContinuousLinearMap.adjoint U) ↔ Commute U T := by
  constructor
  · intro h
    have hadj := congrArg ContinuousLinearMap.adjoint h.eq
    rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint] at hadj
  · intro h
    have hadj := congrArg ContinuousLinearMap.adjoint h.eq
    rwa [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp] at hadj

private lemma star_eq_smul_add_iff {u v u' v' : LinfT} :
    (∃ lam mu : ℂ,
        star u = lam • star u' + algebraMap ℂ LinfT mu ∧
        star v = lam • star v' + algebraMap ℂ LinfT mu) ↔
      ∃ lam mu : ℂ,
        u = lam • u' + algebraMap ℂ LinfT mu ∧
        v = lam • v' + algebraMap ℂ LinfT mu :=
  ⟨fun ⟨l, m, h⟩ ↦ ⟨star l, star m, eq_smul_add_algebraMap_star_iff.mpr (by simpa using h)⟩,
   fun ⟨l, m, h⟩ ↦ ⟨star l, star m, eq_smul_add_algebraMap_star_iff.mp h⟩⟩

/-- Gu's commutant characterization for transposed paired operators under almost-everywhere
nondegeneracy $a \ne b$ a.e. and $\tilde a \ne \tilde b$ a.e. -/
theorem commute_transposedPairedOp_iff_of_ae_ne
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (ha'b' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a' t ≠ b' t) :
    Commute (transposedPairedOp a b) (transposedPairedOp a' b') ↔
      (a ∈ coanalyticMultiplierSubalgebra ∧ a' ∈ coanalyticMultiplierSubalgebra ∧
        b ∈ hardyMultiplierAlgebra ∧ b' ∈ hardyMultiplierAlgebra) ∨
      ∃ lam mu : ℂ,
        a = lam • a' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
        b = lam • b' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu := by
  have h0 : Commute (transposedPairedOp a b) (transposedPairedOp a' b') ↔
      Commute (pairedOp (star a) (star b)) (pairedOp (star a') (star b')) := by
    rw [← adjoint_transposedPairedOp a b, ← adjoint_transposedPairedOp a' b', commute_adjoint_iff,
      Commute.symm_iff]
  rw [h0, commute_pairedOp_iff_of_ae_ne (ae_ne_of_star hab) (ae_ne_of_star ha'b')]
  have hb : (star b ∈ coanalyticMultiplierSubalgebra ↔ b ∈ hardyMultiplierAlgebra) := by
    rw [mem_coanalyticMultiplierSubalgebra_iff_star, star_star]
  have hb' : (star b' ∈ coanalyticMultiplierSubalgebra ↔ b' ∈ hardyMultiplierAlgebra) := by
    rw [mem_coanalyticMultiplierSubalgebra_iff_star, star_star]
  exact or_congr
    (and_congr (mem_coanalyticMultiplierSubalgebra_iff_star a).symm
      (and_congr (mem_coanalyticMultiplierSubalgebra_iff_star a').symm (and_congr hb hb')))
    star_eq_smul_add_iff

/-- Gu's commutant characterization for nondegenerate transposed paired operators. -/
theorem commute_transposedPairedOp_iff_of_isNondegeneratePair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : IsNondegeneratePair a b) (ha'b' : IsNondegeneratePair a' b') :
    Commute (transposedPairedOp a b) (transposedPairedOp a' b') ↔
      (a ∈ coanalyticMultiplierSubalgebra ∧ a' ∈ coanalyticMultiplierSubalgebra ∧
        b ∈ hardyMultiplierAlgebra ∧ b' ∈ hardyMultiplierAlgebra) ∨
      ∃ lam mu : ℂ,
        a = lam • a' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
        b = lam • b' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu :=
  commute_transposedPairedOp_iff_of_ae_ne hab.ae_ne ha'b'.ae_ne

/-- Complete commutant classification for transposed paired operators under `IsStandingPair`. -/
theorem commute_transposedPairedOp_iff_of_isStandingPair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : IsStandingPair a b) (ha'b' : IsStandingPair a' b') :
    Commute (transposedPairedOp a b) (transposedPairedOp a' b') ↔
      (a = b ∧ a' = b') ∨
      (a ∈ coanalyticMultiplierSubalgebra ∧ a' ∈ coanalyticMultiplierSubalgebra ∧
        b ∈ hardyMultiplierAlgebra ∧ b' ∈ hardyMultiplierAlgebra) ∨
      (∃ lam mu : ℂ,
        a = lam • a' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
        b = lam • b' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu) ∨
      (∃ mu : ℂ,
        a' = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
        b' = algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu) := by
  have h0 : Commute (transposedPairedOp a b) (transposedPairedOp a' b') ↔
      Commute (pairedOp (star a) (star b)) (pairedOp (star a') (star b')) := by
    rw [← adjoint_transposedPairedOp a b, ← adjoint_transposedPairedOp a' b', commute_adjoint_iff,
      Commute.symm_iff]
  rw [h0, commute_pairedOp_iff_of_isStandingPair hab.star ha'b'.star]
  have hb : (star b ∈ coanalyticMultiplierSubalgebra ↔ b ∈ hardyMultiplierAlgebra) := by
    rw [mem_coanalyticMultiplierSubalgebra_iff_star, star_star]
  have hb' : (star b' ∈ coanalyticMultiplierSubalgebra ↔ b' ∈ hardyMultiplierAlgebra) := by
    rw [mem_coanalyticMultiplierSubalgebra_iff_star, star_star]
  exact or_congr (and_congr star_inj star_inj) (or_congr
    (and_congr (mem_coanalyticMultiplierSubalgebra_iff_star a).symm
      (and_congr (mem_coanalyticMultiplierSubalgebra_iff_star a').symm (and_congr hb hb')))
    (or_congr star_eq_smul_add_iff
      ⟨fun ⟨mu, ha', hb'⟩ ↦ ⟨star mu,
        by rw [← star_star a', ha', star_algebraMap_linf],
        by rw [← star_star b', hb', star_algebraMap_linf]⟩,
       fun ⟨mu, ha', hb'⟩ ↦ ⟨star mu, by rw [ha', star_algebraMap_linf],
        by rw [hb', star_algebraMap_linf]⟩⟩))

/-- Counterexample showing that under the standing pair assumptions permitting $a = b$ or
$\tilde a = \tilde b$, $(a, b) = (\bar z, z)$ and $(\tilde a, \tilde b) = (1, 1)$ commute while
all three asymmetric conditions $(a = b \land \tilde a = \tilde b)$,
$(a, \tilde a \in H^\infty \land b, \tilde b \in \overline{H^\infty})$, and
$(a = \lambda \tilde a + \mu \land b = \lambda \tilde b + \mu)$ fail. -/
theorem errata_prop_2_10_counterexample :
    let a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ (-1)
    let b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ 1
    let a' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := 1
    let b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := 1
    IsStandingPair a b ∧ IsStandingPair a' b' ∧
      Commute (pairedOp a b) (pairedOp a' b') ∧
      ¬ (a = b ∧ a' = b') ∧
      ¬ (a ∈ hardyMultiplierAlgebra ∧ a' ∈ hardyMultiplierAlgebra ∧
          b ∈ coanalyticMultiplierSubalgebra ∧ b' ∈ coanalyticMultiplierSubalgebra) ∧
      ¬ (∃ lam mu : ℂ,
          a = lam • a' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu ∧
          b = lam • b' + algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) mu) := by
  intro a b a' b'
  have hab_ae : ∀ᵐ t ∂μT, a t ≠ b t := ae_ne_fourierLp_of_lt (by omega)
  have hab_ne : a ≠ b := ne_of_ae_ne hab_ae
  refine ⟨isStandingPair_iff.mpr
    ⟨(coeFn_fourierLp (T := 1) ∞ (-1)).mono fun _ ht ↦ by rw [ht]; exact fourier_ne_zero' _ _,
     (coeFn_fourierLp (T := 1) ∞ 1).mono fun _ ht ↦ by rw [ht]; exact fourier_ne_zero' _ _,
     Or.inr hab_ae⟩,
    isStandingPair_iff.mpr
      ⟨(Lp.coeFn_one (E := ℂ) (μ := μT)).mono fun _ ht ↦ by rw [ht]; norm_num,
       (Lp.coeFn_one (E := ℂ) (μ := μT)).mono fun _ ht ↦ by rw [ht]; norm_num, Or.inl rfl⟩,
    ?_, fun ⟨h, _⟩ ↦ hab_ne h, ?_, ?_⟩
  · rw [pairedOp_self, show a' = algebraMap ℂ LinfT 1 from (map_one _).symm,
      Lp.multiplicationOperator_algebraMap, one_smul]
    exact Commute.one_right _
  · intro ⟨ha, _⟩; have hle := (fourierLp_mem_hardyMultiplierAlgebra_iff (-1)).mp ha; omega
  · rintro ⟨lam, mu, ha, hb⟩; exact hab_ne (ha.trans hb.symm)

/-- When $a - b \ne 0$ a.e., $\Sigma_{a,b}$ commutes with $M_\eta$ iff
$\eta \in \mathbb{C} \cdot 1$. -/
theorem commute_transposedPairedOp_multiplicationOperator_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)
    (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Commute (transposedPairedOp a b) (Lp.multiplicationOperator (E := ℂ) η) ↔
      η ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) := by
  have hadj : Commute (transposedPairedOp a b) (Lp.multiplicationOperator (E := ℂ) η) ↔
      Commute (pairedOp (star a) (star b)) (Lp.multiplicationOperator (E := ℂ) (star η)) := by
    rw [← adjoint_transposedPairedOp a b, ← Lp.adjoint_multiplicationOperator, commute_adjoint_iff,
      Commute.symm_iff]
  rw [hadj, commute_pairedOp_multiplicationOperator_iff (ae_ne_of_star hab) (star η)]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨star c, by rw [← star_star η, ← hc, star_algebraMap_linf]⟩,
    fun ⟨c, hc⟩ ↦ ⟨star c, by rw [← hc, star_algebraMap_linf]⟩⟩

/-- For nondegenerate $(a, b)$, $S_{a,b}$ commutes with $M_\eta$ iff
$\eta \in \mathbb{C} \cdot 1$. -/
theorem commute_pairedOp_mulOp_iff_of_isNondegeneratePair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : IsNondegeneratePair a b) (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Commute (pairedOp a b) (Lp.multiplicationOperator (E := ℂ) η) ↔
      η ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  commute_pairedOp_multiplicationOperator_iff hab.ae_ne η

/-- For nondegenerate $(a, b)$, $\Sigma_{a,b}$ commutes with $M_\eta$ iff
$\eta \in \mathbb{C} \cdot 1$. -/
theorem commute_transposedPairedOp_mulOp_iff_of_isNondegeneratePair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hab : IsNondegeneratePair a b) (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Commute (transposedPairedOp a b) (Lp.multiplicationOperator (E := ℂ) η) ↔
      η ∈ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  commute_transposedPairedOp_multiplicationOperator_iff hab.ae_ne η

end Papers.arxiv_2408_14120
