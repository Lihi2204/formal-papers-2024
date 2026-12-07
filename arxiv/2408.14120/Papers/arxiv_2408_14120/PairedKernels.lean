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

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Paired Kernels, Uniqueness, Smirnoff Characterization, and Coburn Dichotomies

Formalizes the kernel theory of paired operators $S_{a,b} = M_a P^+ + M_b P^-$ on
$L^2(\mathbb{T})$, including the quotient Toeplitz isomorphism $P^+(\ker S_{a,b}) = \ker T_{a/b}$,
trivial intersections with $H^2_\pm$, scaling invariance, uniqueness of paired kernels, the
Smirnoff symbol formula and repaired existence-uniqueness characterization (with counterexamples
documenting two obstructions in the unconditional source statement), the inner-outer
characterization of nontrivial paired kernels, Coburn's lemma for unimodular symbols, and the
kernel-adjoint dichotomies.

## Main declarations

- Quotient Toeplitz equivalence, trivial intersections with $H^2_\pm$, and scaling invariance:
  `Papers.arxiv_2408_14120.map_orthogonalProjection_ker_pairedOp_eq_quotientToeplitzKer`,
  `Papers.arxiv_2408_14120.kerPairedEquivQuotientToeplitzKer`,
  `Papers.arxiv_2408_14120.coe_kerPairedEquivQuotientToeplitzKer_apply`,
  `Papers.arxiv_2408_14120.eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp`,
  `Papers.arxiv_2408_14120.eq_zero_iff_starProjection_eq_zero_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_pairedOp_inf_hardySubmodule_eq_bot`,
  `Papers.arxiv_2408_14120.ker_pairedOp_inf_orthogonal_eq_bot`,
  `Papers.arxiv_2408_14120.ker_pairedOp_inf_hardySubmodule_eq_bot_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_pairedOp_inf_orthogonal_eq_bot_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_pairedOp_mul_right_of_ae_ne_zero`.
- Equality and inclusion uniqueness of paired kernels:
  `Papers.arxiv_2408_14120.ker_pairedOp_eq_ker_pairedOp_iff`,
  `Papers.arxiv_2408_14120.ker_pairedOp_eq_ker_pairedOp_iff_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_pairedOp_eq_of_inf_ne_bot`,
  `Papers.arxiv_2408_14120.ker_pairedOp_eq_of_inf_ne_bot_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_pairedOp_le_iff`,
  `Papers.arxiv_2408_14120.ker_pairedOp_le_iff_of_isStandingPair`.
- Smirnoff characterization, repaired uniqueness, and counterexamples:
  `Papers.arxiv_2408_14120.mem_ker_pairedOp_of_smirnoff_factorization`,
  `Papers.arxiv_2408_14120.smirnoff_factorization_ae_ne_zero`,
  `Papers.arxiv_2408_14120.isNondegeneratePair_of_smirnoff_factorization`,
  `Papers.arxiv_2408_14120.exists_pairedKer_mem_iff`,
  `Papers.arxiv_2408_14120.existsUnique_pairedKer_of_not_mem_hardy_or_orthogonal`,
  `Papers.arxiv_2408_14120.exists_standingPairedKer_iff`,
  `Papers.arxiv_2408_14120.existsUnique_standingPairedKer_iff`,
  `Papers.arxiv_2408_14120.errata_thm_3_3_analytic_counterexample`,
  `Papers.arxiv_2408_14120.errata_thm_3_3_vanishing_set_counterexample`.
- Nontriviality criterion, Coburn's lemma, and kernel-adjoint dichotomies:
  `Papers.arxiv_2408_14120.ker_pairedOp_ne_bot_iff`,
  `Papers.arxiv_2408_14120.ker_pairedOp_ne_bot_iff_div`,
  `Papers.arxiv_2408_14120.ker_pairedOp_ne_bot_iff_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_pairedOp_ne_bot_iff_div_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_pairedOp_eq_bot_or_symm_eq_bot`,
  `Papers.arxiv_2408_14120.ker_pairedOp_eq_bot_or_symm_eq_bot_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_pairedOp_one_or_symm_eq_bot_of_ae_norm_eq_one`,
  `Papers.arxiv_2408_14120.l2ConjFlip_mem_ker_pairedOp_iff`,
  `Papers.arxiv_2408_14120.ker_pairedOp_eq_bot_or_ker_adjoint_eq_bot`,
  `Papers.arxiv_2408_14120.ker_pairedOp_eq_bot_or_ker_adjoint_eq_bot_of_isStandingPair`.

## Source correspondence

- M. Cristina Câmara and Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  `arXiv:2408.14120v2` (`main.tex`, Section 3 `\label{sec:3}`,
  lines 535–693):
  - Eq. (3.4) (`main.tex:552-554`):
    `map_orthogonalProjection_ker_pairedOp_eq_quotientToeplitzKer`,
    `kerPairedEquivQuotientToeplitzKer`.
  - Proposition 3.1 (`\label{prop:3.5}`, `main.tex:558-565`):
    `eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp`,
    `ker_pairedOp_inf_hardySubmodule_eq_bot`, `ker_pairedOp_inf_orthogonal_eq_bot`.
  - Eq. (3.6) (`\label{eq:18jul3.6}`, `main.tex:571-574`): `ker_pairedOp_mul_right_of_ae_ne_zero`.
  - Proposition 3.2 (`main.tex:577-582`): `ker_pairedOp_eq_ker_pairedOp_iff`.
  - Theorem 3.3 (`\label{thm:cgp4.6}`, `main.tex:586-608`):
    `mem_ker_pairedOp_of_smirnoff_factorization`, `exists_pairedKer_mem_iff`,
    `existsUnique_pairedKer_of_not_mem_hardy_or_orthogonal`, `exists_standingPairedKer_iff`,
    `existsUnique_standingPairedKer_iff`, `errata_thm_3_3_analytic_counterexample`,
    `errata_thm_3_3_vanishing_set_counterexample`.
  - Corollaries 3.4 & 3.5 (`main.tex:610-618`):
    `ker_pairedOp_eq_of_inf_ne_bot`, `ker_pairedOp_le_iff`.
  - Proposition 3.6 (`\label{prop:19jul3.6}`, `main.tex:623-636`):
    `ker_pairedOp_ne_bot_iff`, `ker_pairedOp_ne_bot_iff_div`.
  - Theorem 3.7 (Coburn's lemma, `main.tex:660-662`):
    `ker_pairedOp_one_or_symm_eq_bot_of_ae_norm_eq_one`.
  - Theorem 3.8 (`\label{thm:19jul3.8}`, `main.tex:666-691`):
    `ker_pairedOp_eq_bot_or_symm_eq_bot`, `ker_pairedOp_eq_bot_or_ker_adjoint_eq_bot`.

## Formalization Notes

- Theorem 3.3 (`\label{thm:cgp4.6}`, `main.tex:586-597`) asserts that every
  $\phi \in L^2(\mathbb{T}) \setminus \{0\}$ belongs to a unique paired kernel $\ker S_{a,b}$
  under the standing assumption (1.12). This omits two necessary conditions:
  1. If $\phi \in H^2_+ \setminus \{0\}$ or $\phi \in H^2_- \setminus \{0\}$ (for instance
     $\phi = 1 = e_0$), then $\phi_- = 0$ or $\phi_+ = 0$ and $\phi$ cannot belong to any
     $\ker S_{a,b}$ with $a \ne 0$ a.e. and $b \ne 0$ a.e.
     (`errata_thm_3_3_analytic_counterexample`).
     Among pairs with $a \ne 0$ a.e. and $b \ne 0$ a.e., $\phi \ne 0$ belongs to a unique
     $\ker S_{a,b}$ if and only if $\phi \notin H^2_+$ and $\phi \notin H^2_-$
     (`existsUnique_pairedKer_of_not_mem_hardy_or_orthogonal`).
  2. Under the standing assumption (1.12) ($a = b$ or $a - b \ne 0$ a.e.), if $\phi \ne 0$
     vanishes on a set of positive measure (for instance the half-arc indicator
     $\mathbf{1}_{[0, 1/2)}$), then $\phi \notin H^2_+ \cup H^2_-$ yet $a \phi_+ + b \phi_- = 0$
     forces $(a - b)\phi_+ = 0$ on that set, which is impossible since $\phi_+ \ne 0$ a.e.
     (`errata_thm_3_3_vanishing_set_counterexample`). The sharp necessary and sufficient condition
     under (1.12) is $\phi \notin H^2_+$, $\phi \notin H^2_-$, and $\phi \ne 0$ a.e.
     (`existsUnique_standingPairedKer_iff`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_14120

open Filter MeasureTheory Submodule TauCeti CircleHardy ContinuousLinearMap
open scoped ENNReal ComplexConjugate

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Private Algebraic and Measure Helpers -/

private lemma lpSMul_eq_zero_iff_of_ae_ne_zero {η : LinfT} (hη : ∀ᵐ t ∂μT, η t ≠ 0)
    (g : L2T) : η • g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, lpSMul_zero]⟩
  rw [Lp.eq_zero_iff_ae_eq_zero] at h ⊢
  filter_upwards [hη, h, Lp.coeFn_lpSMul (r := 2) η g] with t ht hz hsm
  rw [hsm, Pi.smul_apply', smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left ht

private lemma smul_mem_orthogonal_of_mem_coanalytic {h : LinfT}
    (hh : h ∈ coanalyticMultiplierSubalgebra) {g : L2T} (hg : g ∈ hardySubmoduleᗮ) :
    h • g ∈ hardySubmoduleᗮ := by
  have h0 : dualHankel h = 0 :=
    (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra h).mpr
      ((mem_coanalyticMultiplierSubalgebra_iff_star h).mp hh)
  have hcoe : h • g = (dualToeplitz h ⟨g, hg⟩ : L2T) := by
    have hsplit := coe_dualToeplitz_add_coe_dualHankel h ⟨g, hg⟩
    rw [h0, zero_apply, ZeroMemClass.coe_zero, add_zero] at hsplit
    exact hsplit.symm
  rw [hcoe]
  exact (dualToeplitz h ⟨g, hg⟩).2

private lemma inner_mul_star_ae_eq_one {I : LinfT} (hI : IsInnerMultiplier I) :
    ∀ᵐ t ∂μT, star (I t) * I t = 1 := by
  filter_upwards [hI.ae_norm_eq_one] with t ht
  rw [RCLike.star_def, Complex.conj_mul', ht, Complex.ofReal_one, one_pow]

private lemma coanalyticInner_mul_star_ae_eq_one {I : LinfT}
    (hI : IsCoanalyticInnerMultiplier I) : ∀ᵐ t ∂μT, star (I t) * I t = 1 := by
  filter_upwards [hI.ae_norm_eq_one] with t ht
  rw [RCLike.star_def, Complex.conj_mul', ht, Complex.ofReal_one, one_pow]

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] (a : UnitAddCircle → ℂ) := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha, Lp.multiplicationOperator_apply,
    coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) a (fourierLp (T := 1) 2 0),
    coeFn_fourierLp (T := 1) 2 0] with t ht h0
  rw [ht, Pi.smul_apply', smul_eq_mul, h0, fourier_zero, mul_one]

private lemma ae_ne_zero_of_coanalytic {f : ↥hardySubmoduleᗮ} (hf : f ≠ 0) :
    ∀ᵐ t ∂μT, (f : L2T) t ≠ 0 := by
  have hcf : coanalyticConjFlip f ≠ 0 := fun h0 ↦ hf <| by
    have := congrArg coanalyticConjFlipSymm h0
    simpa using this
  filter_upwards [HardySpace.ae_ne_zero hcf, coeFn_fourierLp_smul (-1) (star (f : L2T)),
    Lp.coeFn_star (f : L2T)] with t hne hflip hst
  rw [coe_coanalyticConjFlip, hflip, hst, Pi.star_apply] at hne
  exact star_ne_zero.mp (right_ne_zero_of_mul hne)

private lemma hardySubmodule_starProjection_ne_zero {φ : L2T} (hφ : φ ∉ hardySubmoduleᗮ) :
    (⟨hardySubmodule.starProjection φ, Submodule.starProjection_apply_mem _ φ⟩ : HardySpace) ≠
      0 := by
  intro h0
  apply hφ
  rw [← starProjection_eq_zero_iff]
  exact congrArg Subtype.val h0

private lemma orthogonal_starProjection_ne_zero {φ : L2T} (hφ : φ ∉ hardySubmodule) :
    (⟨hardySubmoduleᗮ.starProjection φ,
      Submodule.starProjection_apply_mem _ φ⟩ : ↥hardySubmoduleᗮ) ≠ 0 := by
  intro h0
  apply hφ
  rw [← starProjection_orthogonal_eq_zero_iff]
  exact congrArg Subtype.val h0

/-! ### 1. Quotient Toeplitz Equivalence, Trivial Intersections, and Scaling Invariance -/

section QuotientToeplitzAndProps

/-- When $b \ne 0$ almost everywhere on $\mathbb{T}$, the analytic projection $P^+$ maps
$\ker S_{a,b}$ onto the unbounded quotient Toeplitz kernel $\ker T_{a/b}$. -/
theorem map_orthogonalProjection_ker_pairedOp_eq_quotientToeplitzKer
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    (LinearMap.ker (pairedOp a b).toLinearMap).map
        hardySubmodule.orthogonalProjectionOnto.toLinearMap =
      quotientToeplitzKer a b := by
  ext f
  rw [Submodule.mem_map, mem_quotientToeplitzKer_iff_exists_orthogonal hb]
  constructor
  · rintro ⟨φ, hφ_ker, rfl⟩
    refine ⟨hardySubmoduleᗮ.starProjection φ, Submodule.starProjection_apply_mem _ φ, ?_⟩
    change a • (hardySubmodule.orthogonalProjectionOnto φ : L2T) +
        b • hardySubmoduleᗮ.starProjection φ = 0
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact mem_ker_pairedOp_iff.mp hφ_ker
  · rintro ⟨g, hg_orth, h_eq⟩
    refine ⟨(f : L2T) + g, ?_, ?_⟩
    · rw [mem_ker_pairedOp_iff]
      have hp : hardySubmodule.starProjection ((f : L2T) + g) = (f : L2T) := by
        rw [map_add, Submodule.starProjection_eq_self_iff.mpr f.2,
          starProjection_eq_zero_iff.mpr hg_orth, add_zero]
      have hq : hardySubmoduleᗮ.starProjection ((f : L2T) + g) = g := by
        rw [map_add, Submodule.starProjection_orthogonal_apply_eq_zero f.2,
          Submodule.starProjection_eq_self_iff.mpr hg_orth, zero_add]
      rw [hp, hq]
      exact h_eq
    · apply Subtype.ext
      change (hardySubmodule.orthogonalProjectionOnto ((f : L2T) + g) : L2T) = (f : L2T)
      rw [Submodule.coe_orthogonalProjectionOnto_apply, map_add,
        Submodule.starProjection_eq_self_iff.mpr f.2,
        starProjection_eq_zero_iff.mpr hg_orth, add_zero]

/-- Linear isomorphism $\ker S_{a,b} \simeq_{\mathbb{C}} \ker T_{a/b}$ induced by $P^+$ when
$b \ne 0$ almost everywhere on $\mathbb{T}$. -/
def kerPairedEquivQuotientToeplitzKer
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    ↥(LinearMap.ker (pairedOp a b).toLinearMap) ≃ₗ[ℂ] ↥(quotientToeplitzKer a b) := by
  let T : ↥(LinearMap.ker (pairedOp a b).toLinearMap) →ₗ[ℂ] ↥(quotientToeplitzKer a b) :=
    { toFun φ := ⟨hardySubmodule.orthogonalProjectionOnto φ.1, by
        rw [← map_orthogonalProjection_ker_pairedOp_eq_quotientToeplitzKer a hb]
        exact Submodule.mem_map_of_mem φ.2⟩
      map_add' φ₁ φ₂ := Subtype.ext (map_add _ φ₁.1 φ₂.1)
      map_smul' c φ := Subtype.ext (map_smul _ c φ.1) }
  refine LinearEquiv.ofBijective T ⟨?_, ?_⟩
  · intro φ₁ φ₂ h
    apply Subtype.ext
    rw [← sub_eq_zero]
    let δ : L2T := φ₁.1 - φ₂.1
    change δ = 0
    have hδ_ker : δ ∈ LinearMap.ker (pairedOp a b).toLinearMap :=
      (LinearMap.ker _).sub_mem φ₁.2 φ₂.2
    have hδ_p : hardySubmodule.starProjection δ = 0 := by
      have heq : hardySubmodule.orthogonalProjectionOnto φ₁.1 =
          hardySubmodule.orthogonalProjectionOnto φ₂.1 := congrArg Subtype.val h
      rw [map_sub, sub_eq_zero, ← Submodule.coe_orthogonalProjectionOnto_apply,
        ← Submodule.coe_orthogonalProjectionOnto_apply, heq]
    have hδ_q : hardySubmoduleᗮ.starProjection δ = 0 := by
      have h0 := mem_ker_pairedOp_iff.mp hδ_ker
      rw [hδ_p, lpSMul_zero, zero_add] at h0
      exact (lpSMul_eq_zero_iff_of_ae_ne_zero hb _).mp h0
    rw [← hardySubmodule.starProjection_add_starProjection_orthogonal δ, hδ_p, hδ_q, add_zero]
  · rintro ⟨f, hf⟩
    have hf_map : f ∈ (LinearMap.ker (pairedOp a b).toLinearMap).map
        hardySubmodule.orthogonalProjectionOnto.toLinearMap := by
      rwa [map_orthogonalProjection_ker_pairedOp_eq_quotientToeplitzKer a hb]
    obtain ⟨φ, hφ_ker, hφ_eq⟩ := Submodule.mem_map.mp hf_map
    exact ⟨⟨φ, hφ_ker⟩, Subtype.ext hφ_eq⟩

/-- Ambient `HardySpace` evaluation of `kerPairedEquivQuotientToeplitzKer`. -/
@[simp] theorem coe_kerPairedEquivQuotientToeplitzKer_apply
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (φ : ↥(LinearMap.ker (pairedOp a b).toLinearMap)) :
    (kerPairedEquivQuotientToeplitzKer a hb φ : HardySpace) =
      hardySubmodule.orthogonalProjectionOnto φ.1 := (rfl)

/-- For $a, b \ne 0$ almost everywhere and $\phi \in \ker S_{a,b}$, vanishing of $\phi$,
$P^+ \phi$, and $P^- \phi$ are mutually equivalent. -/
theorem eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ LinearMap.ker (pairedOp a b).toLinearMap) :
    (φ = 0 ↔ hardySubmodule.starProjection φ = 0) ∧
      (φ = 0 ↔ hardySubmoduleᗮ.starProjection φ = 0) := by
  have hker := mem_ker_pairedOp_iff.mp hφ
  have hp_imp : hardySubmodule.starProjection φ = 0 → φ = 0 := fun hp0 ↦ by
    have hq0 : hardySubmoduleᗮ.starProjection φ = 0 := by
      rw [hp0, lpSMul_zero, zero_add] at hker
      exact (lpSMul_eq_zero_iff_of_ae_ne_zero hb _).mp hker
    rw [← hardySubmodule.starProjection_add_starProjection_orthogonal φ, hp0, hq0, add_zero]
  have hq_imp : hardySubmoduleᗮ.starProjection φ = 0 → φ = 0 := fun hq0 ↦ by
    have hp0 : hardySubmodule.starProjection φ = 0 := by
      rw [hq0, lpSMul_zero, add_zero] at hker
      exact (lpSMul_eq_zero_iff_of_ae_ne_zero ha _).mp hker
    rw [← hardySubmodule.starProjection_add_starProjection_orthogonal φ, hp0, hq0, add_zero]
  exact ⟨⟨fun h0 ↦ by rw [h0, map_zero], hp_imp⟩, ⟨fun h0 ↦ by rw [h0, map_zero], hq_imp⟩⟩

/-- Specialization of `eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp` to standing
symbol pairs. -/
theorem eq_zero_iff_starProjection_eq_zero_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ∈ LinearMap.ker (pairedOp a b).toLinearMap) :
    (φ = 0 ↔ hardySubmodule.starProjection φ = 0) ∧
      (φ = 0 ↔ hardySubmoduleᗮ.starProjection φ = 0) := by
  have hs := isStandingPair_iff.mp h
  exact eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp hs.1 hs.2.1 hφ

/-- When $a, b \ne 0$ almost everywhere, $\ker S_{a,b} \cap H^2_+ = \{0\}$. -/
theorem ker_pairedOp_inf_hardySubmodule_eq_bot
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    LinearMap.ker (pairedOp a b).toLinearMap ⊓ hardySubmodule = ⊥ := by
  rw [eq_bot_iff]
  rintro φ ⟨hφ_ker, hφ_h⟩
  rw [Submodule.mem_bot ℂ]
  exact (eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp ha hb hφ_ker).2.mpr
    (Submodule.starProjection_orthogonal_apply_eq_zero hφ_h)

/-- When $a, b \ne 0$ almost everywhere, $\ker S_{a,b} \cap H^2_- = \{0\}$. -/
theorem ker_pairedOp_inf_orthogonal_eq_bot
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    LinearMap.ker (pairedOp a b).toLinearMap ⊓ hardySubmoduleᗮ = ⊥ := by
  rw [eq_bot_iff]
  rintro φ ⟨hφ_ker, hφ_o⟩
  rw [Submodule.mem_bot ℂ]
  exact (eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp ha hb hφ_ker).1.mpr
    (starProjection_eq_zero_iff.mpr hφ_o)

/-- Specialization of `ker_pairedOp_inf_hardySubmodule_eq_bot` to standing symbol pairs. -/
theorem ker_pairedOp_inf_hardySubmodule_eq_bot_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b) :
    LinearMap.ker (pairedOp a b).toLinearMap ⊓ hardySubmodule = ⊥ := by
  have hs := isStandingPair_iff.mp h
  exact ker_pairedOp_inf_hardySubmodule_eq_bot hs.1 hs.2.1

/-- Specialization of `ker_pairedOp_inf_orthogonal_eq_bot` to standing symbol pairs. -/
theorem ker_pairedOp_inf_orthogonal_eq_bot_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b) :
    LinearMap.ker (pairedOp a b).toLinearMap ⊓ hardySubmoduleᗮ = ⊥ := by
  have hs := isStandingPair_iff.mp h
  exact ker_pairedOp_inf_orthogonal_eq_bot hs.1 hs.2.1

/-- Scaling invariance $\ker S_{a\eta, b\eta} = \ker S_{a,b}$ for any
$\eta \in L^\infty(\mathbb{T})$ with $\eta \ne 0$ almost everywhere. -/
theorem ker_pairedOp_mul_right_of_ae_ne_zero
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hη : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), η t ≠ 0) :
    LinearMap.ker (pairedOp (a * η) (b * η)).toLinearMap =
      LinearMap.ker (pairedOp a b).toLinearMap := by
  ext φ
  rw [mem_ker_pairedOp_iff, mem_ker_pairedOp_iff, mul_comm a η, mul_comm b η, ← lpSMul_lpSMul,
    ← lpSMul_lpSMul, ← lpSMul_add]
  exact lpSMul_eq_zero_iff_of_ae_ne_zero hη _

end QuotientToeplitzAndProps

/-! ### 2. Equality/Inclusion Uniqueness and Smirnoff Kernel Characterization -/

section UniquenessAndSmirnoff

private lemma mul_sub_mul_starProjection_eq_zero {a b a' b' : LinfT} {φ : L2T}
    (h1 : φ ∈ LinearMap.ker (pairedOp a b).toLinearMap)
    (h2 : φ ∈ LinearMap.ker (pairedOp a' b').toLinearMap) :
    a * b' = a' * b ∨ hardySubmodule.starProjection φ = 0 := by
  by_cases hp0 : hardySubmodule.starProjection φ = 0
  · exact Or.inr hp0
  · refine Or.inl ?_
    have hker1 := mem_ker_pairedOp_iff.mp h1
    have hker2 := mem_ker_pairedOp_iff.mp h2
    have hmul : (a * b' - a' * b) • hardySubmodule.starProjection φ = 0 := by
      calc (a * b' - a' * b) • hardySubmodule.starProjection φ
          = b' • (a • hardySubmodule.starProjection φ) -
              b • (a' • hardySubmodule.starProjection φ) := by
            rw [sub_lpSMul, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm b' a, mul_comm b a']
        _ = b' • (-(b • hardySubmoduleᗮ.starProjection φ)) -
              b • (-(b' • hardySubmoduleᗮ.starProjection φ)) := by
            rw [eq_neg_of_add_eq_zero_left hker1, eq_neg_of_add_eq_zero_left hker2]
        _ = 0 := by
            rw [lpSMul_neg, lpSMul_neg, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm b' b, sub_self]
    let φ_p : HardySpace :=
      ⟨hardySubmodule.starProjection φ, Submodule.starProjection_apply_mem _ φ⟩
    have hφp_ne : φ_p ≠ 0 := fun h0 ↦ hp0 (congrArg Subtype.val h0)
    rw [← sub_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
    rw [Lp.eq_zero_iff_ae_eq_zero] at hmul
    filter_upwards [HardySpace.ae_ne_zero hφp_ne, hmul,
      Lp.coeFn_lpSMul (r := 2) (a * b' - a' * b) (φ_p : L2T)] with t hne hz hsm
    rw [hsm, Pi.smul_apply', smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right hne

private lemma ker_pairedOp_eq_of_cross_mul_eq {a b a' b' : LinfT}
    (hb : ∀ᵐ t ∂μT, b t ≠ 0) (hb' : ∀ᵐ t ∂μT, b' t ≠ 0) (heq : a * b' = a' * b) :
    LinearMap.ker (pairedOp a b).toLinearMap = LinearMap.ker (pairedOp a' b').toLinearMap := by
  ext φ
  rw [mem_ker_pairedOp_iff, mem_ker_pairedOp_iff]
  constructor
  · intro h
    have hmul : b • (a' • hardySubmodule.starProjection φ +
        b' • hardySubmoduleᗮ.starProjection φ) = 0 := by
      rw [lpSMul_add, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm b a', ← heq, mul_comm a b',
        ← lpSMul_lpSMul, mul_comm b b', ← lpSMul_lpSMul, ← lpSMul_add, h, lpSMul_zero]
    exact (lpSMul_eq_zero_iff_of_ae_ne_zero hb _).mp hmul
  · intro h
    have hmul : b' • (a • hardySubmodule.starProjection φ +
        b • hardySubmoduleᗮ.starProjection φ) = 0 := by
      rw [lpSMul_add, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm b' a, heq, mul_comm a' b,
        ← lpSMul_lpSMul, mul_comm b' b, ← lpSMul_lpSMul, ← lpSMul_add, h, lpSMul_zero]
    exact (lpSMul_eq_zero_iff_of_ae_ne_zero hb' _).mp hmul

/-- Equality criterion for paired kernels: if $\ker S_{a,b} \ne \{0\}$ with $a, b, b' \ne 0$
almost everywhere, then $\ker S_{a,b} = \ker S_{a',b'} \iff a b' = a' b$. -/
theorem ker_pairedOp_eq_ker_pairedOp_iff
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hb' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b' t ≠ 0)
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (pairedOp a b).toLinearMap = LinearMap.ker (pairedOp a' b').toLinearMap ↔
      a * b' = a' * b := by
  refine ⟨fun h ↦ ?_, fun heq ↦ ker_pairedOp_eq_of_cross_mul_eq hb hb' heq⟩
  obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hφ_ker' : φ ∈ LinearMap.ker (pairedOp a' b').toLinearMap := h ▸ hφ_ker
  rcases mul_sub_mul_starProjection_eq_zero hφ_ker hφ_ker' with heq | hp0
  · exact heq
  · exact absurd ((eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp ha hb hφ_ker).1.mpr hp0)
      hφ_ne

/-- Specialization of `ker_pairedOp_eq_ker_pairedOp_iff` to a standing pair $(a,b)$ and a
nondegenerate pair $(a',b')$. -/
theorem ker_pairedOp_eq_ker_pairedOp_iff_of_isStandingPair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsStandingPair a b) (h' : IsNondegeneratePair a' b')
    (hker : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (pairedOp a b).toLinearMap = LinearMap.ker (pairedOp a' b').toLinearMap ↔
      a * b' = a' * b := by
  have hs := isStandingPair_iff.mp h
  have hs' := isStandingPair_iff.mp (isNondegeneratePair_iff.mp h').1
  exact ker_pairedOp_eq_ker_pairedOp_iff hs.1 hs.2.1 hs'.2.1 hker

/-- Two paired kernels with nonzero symbols a.e. either intersect trivially or coincide. -/
theorem ker_pairedOp_eq_of_inf_ne_bot
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hb' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b' t ≠ 0)
    (hinf : LinearMap.ker (pairedOp a b).toLinearMap ⊓
      LinearMap.ker (pairedOp a' b').toLinearMap ≠ ⊥) :
    LinearMap.ker (pairedOp a b).toLinearMap = LinearMap.ker (pairedOp a' b').toLinearMap := by
  obtain ⟨φ, ⟨hφ_ker, hφ_ker'⟩, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  rcases mul_sub_mul_starProjection_eq_zero hφ_ker hφ_ker' with heq | hp0
  · exact ker_pairedOp_eq_of_cross_mul_eq hb hb' heq
  · exact absurd ((eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp ha hb hφ_ker).1.mpr hp0)
      hφ_ne

/-- Specialization of `ker_pairedOp_eq_of_inf_ne_bot` to standing symbol pairs. -/
theorem ker_pairedOp_eq_of_inf_ne_bot_of_isStandingPair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsStandingPair a b) (h' : IsStandingPair a' b')
    (hinf : LinearMap.ker (pairedOp a b).toLinearMap ⊓
      LinearMap.ker (pairedOp a' b').toLinearMap ≠ ⊥) :
    LinearMap.ker (pairedOp a b).toLinearMap = LinearMap.ker (pairedOp a' b').toLinearMap := by
  have hs := isStandingPair_iff.mp h
  have hs' := isStandingPair_iff.mp h'
  exact ker_pairedOp_eq_of_inf_ne_bot hs.1 hs.2.1 hs'.2.1 hinf

/-- Inclusion dichotomy for paired kernels: one paired kernel is contained in another iff the
first is trivial or they coincide. -/
theorem ker_pairedOp_le_iff
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hb' : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b' t ≠ 0) :
    LinearMap.ker (pairedOp a b).toLinearMap ≤ LinearMap.ker (pairedOp a' b').toLinearMap ↔
      LinearMap.ker (pairedOp a b).toLinearMap = ⊥ ∨
        LinearMap.ker (pairedOp a b).toLinearMap =
          LinearMap.ker (pairedOp a' b').toLinearMap := by
  refine ⟨fun hle ↦ ?_, fun h ↦ by rcases h with h | h <;> simp [h]⟩
  by_cases hbot : LinearMap.ker (pairedOp a b).toLinearMap = ⊥
  · exact Or.inl hbot
  · refine Or.inr (ker_pairedOp_eq_of_inf_ne_bot ha hb hb' ?_)
    rwa [inf_eq_left.mpr hle]

/-- Specialization of `ker_pairedOp_le_iff` to standing symbol pairs. -/
theorem ker_pairedOp_le_iff_of_isStandingPair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsStandingPair a b) (h' : IsStandingPair a' b') :
    LinearMap.ker (pairedOp a b).toLinearMap ≤ LinearMap.ker (pairedOp a' b').toLinearMap ↔
      LinearMap.ker (pairedOp a b).toLinearMap = ⊥ ∨
        LinearMap.ker (pairedOp a b).toLinearMap =
          LinearMap.ker (pairedOp a' b').toLinearMap := by
  have hs := isStandingPair_iff.mp h
  have hs' := isStandingPair_iff.mp h'
  exact ker_pairedOp_le_iff hs.1 hs.2.1 hs'.2.1

/-- Explicit Smirnoff symbol formula: given inner–outer factorizations $P^+ \phi = I_+ O_+$ and
$P^- \phi = I_- O_-$ together with quotient multiplier relations $H_1 O_+ = H_2$ and
$h_1 \bar z \overline{O_-} = h_2$, the function $\phi$ lies in $\ker S_{a,b}$ for
$a = \overline{I_+} H_1 \overline{h_2}$ and $b = -z \overline{I_-} \overline{h_1} H_2$. -/
theorem mem_ker_pairedOp_of_smirnoff_factorization
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    {I_p I_m H1 H2 h1 h2 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {O_p : HardySpace} {O_m : ↥hardySubmoduleᗮ}
    (hIp : IsInnerMultiplier I_p) (hIm : IsCoanalyticInnerMultiplier I_m)
    (hφp : hardySubmodule.starProjection φ =
      I_p • (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
    (hφm : hardySubmoduleᗮ.starProjection φ =
      I_m • (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
    (hH2 : H2 ∈ hardyMultiplierAlgebra)
    (hOp_eq : H1 • (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (toeplitz H2 (hardyBasis 0) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
    (hh2 : h2 ∈ hardyMultiplierAlgebra)
    (hOm_eq : h1 • (coanalyticConjFlip O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      (toeplitz h2 (hardyBasis 0) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :
    φ ∈ LinearMap.ker (pairedOp (star I_p * H1 * star h2)
      (-(fourierLp (T := 1) ∞ 1 * star I_m * star h1 * H2))).toLinearMap := by
  rw [mem_ker_pairedOp_iff, hφp, hφm, Lp.eq_zero_iff_ae_eq_zero]
  have hH_ae : ∀ᵐ t ∂μT, H1 t * (O_p : L2T) t = H2 t := by
    have hcoe_ae : ((H1 • (O_p : L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
        ((toeplitz H2 (hardyBasis 0) : HardySpace) : L2T) := by rw [hOp_eq]
    filter_upwards [hcoe_ae, Lp.coeFn_lpSMul (r := 2) H1 (O_p : L2T),
      coe_toeplitz_hardyBasis_zero_ae hH2] with t h1t h2t h3t
    rw [h2t, Pi.smul_apply', smul_eq_mul] at h1t
    exact h1t.trans h3t
  have hh_ae : ∀ᵐ t ∂μT, fourier (T := 1) 1 t * star (h1 t) * (O_m : L2T) t = star (h2 t) := by
    have hcoe_ae : ((h1 • (coanalyticConjFlip O_m : L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
        ((toeplitz h2 (hardyBasis 0) : HardySpace) : L2T) := by rw [hOm_eq]
    filter_upwards [hcoe_ae, Lp.coeFn_lpSMul (r := 2) h1 (coanalyticConjFlip O_m : L2T),
      coe_toeplitz_hardyBasis_zero_ae hh2, coeFn_fourierLp_smul (-1) (star (O_m : L2T)),
      Lp.coeFn_star (O_m : L2T)] with t h1t h2t h3t h4t h5t
    rw [h2t, Pi.smul_apply', smul_eq_mul, coe_coanalyticConjFlip, h4t, h5t, Pi.star_apply] at h1t
    have heq := congrArg (starRingEnd ℂ) (h1t.trans h3t)
    simp only [map_mul, ← fourier_neg, neg_neg, ← RCLike.star_def, star_star] at heq
    linear_combination heq
  let a : LinfT := star I_p * H1 * star h2
  let b : LinfT := -(fourierLp (T := 1) ∞ 1 * star I_m * star h1 * H2)
  filter_upwards [Lp.coeFn_add (a • (I_p • (O_p : L2T))) (b • (I_m • (O_m : L2T))),
    Lp.coeFn_lpSMul (r := 2) a (I_p • (O_p : L2T)),
    Lp.coeFn_lpSMul (r := 2) b (I_m • (O_m : L2T)),
    Lp.coeFn_lpSMul (r := 2) I_p (O_p : L2T), Lp.coeFn_lpSMul (r := 2) I_m (O_m : L2T),
    Lp.coeFn_mul (star I_p * H1) (star h2), Lp.coeFn_mul (star I_p) H1, Lp.coeFn_star I_p,
    Lp.coeFn_star h2, Lp.coeFn_neg (fourierLp (T := 1) ∞ 1 * star I_m * star h1 * H2),
    Lp.coeFn_mul (fourierLp (T := 1) ∞ 1 * star I_m * star h1) H2,
    Lp.coeFn_mul (fourierLp (T := 1) ∞ 1 * star I_m) (star h1),
    Lp.coeFn_mul (fourierLp (T := 1) ∞ 1) (star I_m), coeFn_fourierLp (T := 1) ∞ 1,
    Lp.coeFn_star I_m, Lp.coeFn_star h1, inner_mul_star_ae_eq_one hIp,
    coanalyticInner_mul_star_ae_eq_one hIm, hH_ae, hh_ae]
    with t hadd ha_sm hb_sm hIp_sm hIm_sm ha1 ha2 hsIp hsh2 hnb hb1 hb2 hb3 hzf hsIm hsh1
      hIp1 hIm1 hHt hht
  rw [hadd, Pi.add_apply, ha_sm, hb_sm, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul,
    hIp_sm, hIm_sm, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, Pi.zero_apply]
  rw [ha1, Pi.mul_apply, ha2, Pi.mul_apply, hsIp, Pi.star_apply, hsh2, Pi.star_apply,
    hnb, Pi.neg_apply, hb1, Pi.mul_apply, hb2, Pi.mul_apply, hb3, Pi.mul_apply, hzf, hsIm,
    Pi.star_apply, hsh1, Pi.star_apply]
  have hterm1 : (star (I_p t) * H1 t * star (h2 t)) * (I_p t * (O_p : L2T) t) =
      H2 t * star (h2 t) := by
    calc (star (I_p t) * H1 t * star (h2 t)) * (I_p t * (O_p : L2T) t)
        = (star (I_p t) * I_p t) * (H1 t * (O_p : L2T) t) * star (h2 t) := by ring
      _ = 1 * H2 t * star (h2 t) := by rw [hIp1, hHt]
      _ = H2 t * star (h2 t) := by ring
  have hterm2 : -(fourier (T := 1) 1 t * star (I_m t) * star (h1 t) * H2 t) *
      (I_m t * (O_m : L2T) t) = -(H2 t * star (h2 t)) := by
    calc -(fourier (T := 1) 1 t * star (I_m t) * star (h1 t) * H2 t) * (I_m t * (O_m : L2T) t)
        = -((star (I_m t) * I_m t) * (fourier (T := 1) 1 t * star (h1 t) * (O_m : L2T) t) *
            H2 t) := by ring
      _ = -(1 * star (h2 t) * H2 t) := by rw [hIm1, hht]
      _ = -(H2 t * star (h2 t)) := by ring
  rw [hterm1, hterm2, add_neg_cancel]

/-- When all four Smirnoff quotient factors $H_1, H_2, h_1, h_2$ are outer multipliers, the
resulting symbols $a$ and $b$ are nonzero almost everywhere on $\mathbb{T}$. -/
theorem smirnoff_factorization_ae_ne_zero
    {I_p I_m H1 H2 h1 h2 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hIp : IsInnerMultiplier I_p) (hIm : IsCoanalyticInnerMultiplier I_m)
    (hH1 : IsOuterMultiplier H1) (hH2 : IsOuterMultiplier H2)
    (hh1 : IsOuterMultiplier h1) (hh2 : IsOuterMultiplier h2) :
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (star I_p * H1 * star h2) t ≠ 0) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (-(fourierLp (T := 1) ∞ 1 * star I_m * star h1 * H2)) t ≠ 0) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hIp.ae_norm_eq_one, hH1.ae_ne_zero, hh2.ae_ne_zero,
      Lp.coeFn_mul (star I_p * H1) (star h2), Lp.coeFn_mul (star I_p) H1,
      Lp.coeFn_star I_p, Lp.coeFn_star h2] with t hIp1 hH1_ne hh2_ne hm1 hm2 hsIp hsh2
    rw [hm1, Pi.mul_apply, hm2, Pi.mul_apply, hsIp, Pi.star_apply, hsh2, Pi.star_apply]
    have hIp_ne : star (I_p t) ≠ 0 :=
      star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hIp1]; exact one_ne_zero))
    exact mul_ne_zero (mul_ne_zero hIp_ne hH1_ne) (star_ne_zero.mpr hh2_ne)
  · filter_upwards [hIm.ae_norm_eq_one, hh1.ae_ne_zero, hH2.ae_ne_zero,
      Lp.coeFn_neg (fourierLp (T := 1) ∞ 1 * star I_m * star h1 * H2),
      Lp.coeFn_mul (fourierLp (T := 1) ∞ 1 * star I_m * star h1) H2,
      Lp.coeFn_mul (fourierLp (T := 1) ∞ 1 * star I_m) (star h1),
      Lp.coeFn_mul (fourierLp (T := 1) ∞ 1) (star I_m), coeFn_fourierLp (T := 1) ∞ 1,
      Lp.coeFn_star I_m, Lp.coeFn_star h1]
      with t hIm1 hh1_ne hH2_ne hn hb1 hb2 hb3 hzf hsIm hsh1
    rw [hn, Pi.neg_apply, hb1, Pi.mul_apply, hb2, Pi.mul_apply, hb3, Pi.mul_apply, hzf, hsIm,
      Pi.star_apply, hsh1, Pi.star_apply, neg_ne_zero]
    have hIm_ne : star (I_m t) ≠ 0 :=
      star_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [hIm1]; exact one_ne_zero))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (fourier_apply_ne_zero 1 t) hIm_ne)
      (star_ne_zero.mpr hh1_ne)) hH2_ne

/-- If the Smirnoff symbols $a, b$ are nonzero almost everywhere and annihilate a function
$\phi \in L^2(\mathbb{T})$ that is nonzero almost everywhere, then $(a,b)$ is nondegenerate. -/
theorem isNondegeneratePair_of_smirnoff_factorization
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hφ_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), φ t ≠ 0)
    (hker : φ ∈ LinearMap.ker (pairedOp a b).toLinearMap) :
    IsNondegeneratePair a b := by
  have hrel := mem_ker_pairedOp_iff.mp hker
  have hrel_ae : (fun t : UnitAddCircle ↦
      a t * (hardySubmodule.starProjection φ) t + b t * (hardySubmoduleᗮ.starProjection φ) t)
      =ᵐ[μT] 0 := by
    have h0_ae : ((a • hardySubmodule.starProjection φ +
        b • hardySubmoduleᗮ.starProjection φ : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] 0 := by
      rw [hrel]
      exact Lp.coeFn_zero ℂ 2 μT
    filter_upwards [h0_ae,
      Lp.coeFn_add (a • hardySubmodule.starProjection φ) (b • hardySubmoduleᗮ.starProjection φ),
      Lp.coeFn_lpSMul (r := 2) a (hardySubmodule.starProjection φ),
      Lp.coeFn_lpSMul (r := 2) b (hardySubmoduleᗮ.starProjection φ)]
      with t h0 hadd ha_sm hb_sm
    rw [hadd, Pi.add_apply, ha_sm, hb_sm, Pi.smul_apply', Pi.smul_apply', smul_eq_mul,
      smul_eq_mul] at h0
    exact h0
  have hsplit : (fun t : UnitAddCircle ↦
      (hardySubmodule.starProjection φ) t + (hardySubmoduleᗮ.starProjection φ) t) =ᵐ[μT] φ := by
    have hsum := hardySubmodule.starProjection_add_starProjection_orthogonal φ
    filter_upwards [Lp.coeFn_add (hardySubmodule.starProjection φ)
      (hardySubmoduleᗮ.starProjection φ)] with t hadd
    rw [← Pi.add_apply, ← hadd, hsum]
  have hne_ae : ∀ᵐ t ∂μT, a t ≠ b t := by
    filter_upwards [ha, hφ_ae, hrel_ae, hsplit] with t hat hφt h0 ht hab
    have hprod : a t * φ t = 0 := by
      calc a t * φ t
          = a t * ((hardySubmodule.starProjection φ) t + (hardySubmoduleᗮ.starProjection φ) t) :=
            by rw [ht]
        _ = a t * (hardySubmodule.starProjection φ) t +
              b t * (hardySubmoduleᗮ.starProjection φ) t := by rw [mul_add, hab]
        _ = 0 := h0
    exact (mul_eq_zero.mp hprod).elim hat hφt
  have hne : a ≠ b := fun hab ↦ by
    have hae : (a : UnitAddCircle → ℂ) =ᵐ[μT] b := by rw [hab]
    obtain ⟨t, h1, h2⟩ := (hne_ae.and hae).exists
    exact h1 h2
  exact isNondegeneratePair_iff.mpr ⟨isStandingPair_iff.mpr ⟨ha, hb, Or.inr hne_ae⟩, hne⟩

private lemma exists_smirnoff_symbols_of_not_mem {φ : L2T}
    (h1 : φ ∉ hardySubmodule) (h2 : φ ∉ hardySubmoduleᗮ) :
    ∃ a b : LinfT, (∀ᵐ t ∂μT, a t ≠ 0) ∧ (∀ᵐ t ∂μT, b t ≠ 0) ∧
      φ ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
  let φ_p : HardySpace :=
    ⟨hardySubmodule.starProjection φ, Submodule.starProjection_apply_mem _ φ⟩
  let φ_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection φ, Submodule.starProjection_apply_mem _ φ⟩
  have hφp_ne : φ_p ≠ 0 := hardySubmodule_starProjection_ne_zero h2
  have hφm_ne : φ_m ≠ 0 := orthogonal_starProjection_ne_zero h1
  obtain ⟨I_p, O_p, hIp, hOp, hfac_p⟩ := exists_inner_outer_factorization hφp_ne
  obtain ⟨I_m, O_m, hIm, hOm, hfac_m⟩ := exists_coanalytic_inner_outer_factorization hφm_ne
  obtain ⟨H1, H2, hH1, hH2, _, hH_mul⟩ := exists_outerMultiplier_quotient_of_isOuterHardy hOp
  obtain ⟨h1', h2', hh1, hh2, hh_div, _⟩ :=
    exists_outerMultiplier_quotient_of_isCoanalyticOuterHardy hOm
  have hφp_eq : hardySubmodule.starProjection φ = I_p • (O_p : L2T) := by
    change (φ_p : L2T) = I_p • (O_p : L2T)
    rw [hfac_p, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hIp.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_apply]
  have hφm_eq : hardySubmoduleᗮ.starProjection φ = I_m • (O_m : L2T) := hfac_m
  have hOp_eq : H1 • (O_p : L2T) = (toeplitz H2 (hardyBasis 0) : L2T) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) H1 (O_p : L2T),
      coe_toeplitz_hardyBasis_zero_ae hH2.mem_hardyMultiplierAlgebra, hH_mul]
      with t hsm ht2 hmul
    rw [hsm, Pi.smul_apply', smul_eq_mul, ht2, mul_comm, hmul]
  have hOm_eq : h1' • (coanalyticConjFlip O_m : L2T) = (toeplitz h2' (hardyBasis 0) : L2T) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) h1' (coanalyticConjFlip O_m : L2T),
      coe_toeplitz_hardyBasis_zero_ae hh2.mem_hardyMultiplierAlgebra, hh_div, hh1.ae_ne_zero,
      coeFn_fourierLp_smul (-1) (star (O_m : L2T)), Lp.coeFn_star (O_m : L2T)]
      with t hsm ht2 hdiv hh1_ne hflip hst
    rw [hsm, Pi.smul_apply', smul_eq_mul, ht2, coe_coanalyticConjFlip, hflip, hst, Pi.star_apply,
      hdiv, mul_div_cancel₀ _ hh1_ne]
  obtain ⟨ha_ne, hb_ne⟩ := smirnoff_factorization_ae_ne_zero hIp hIm hH1 hH2 hh1 hh2
  exact ⟨star I_p * H1 * star h2', -(fourierLp (T := 1) ∞ 1 * star I_m * star h1' * H2),
    ha_ne, hb_ne, mem_ker_pairedOp_of_smirnoff_factorization hIp hIm hφp_eq hφm_eq
      hH2.mem_hardyMultiplierAlgebra hOp_eq hh2.mem_hardyMultiplierAlgebra hOm_eq⟩

/-- Necessary and sufficient condition for a nonzero $\phi \in L^2(\mathbb{T})$ to belong to a
paired kernel $\ker S_{a,b}$ with $a, b \ne 0$ almost everywhere: $\phi \notin H^2_+$ and
$\phi \notin H^2_-$. -/
theorem exists_pairedKer_mem_iff {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} (hφ : φ ≠ 0) :
    (∃ a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
        φ ∈ LinearMap.ker (pairedOp a b).toLinearMap) ↔
      φ ∉ hardySubmodule ∧ φ ∉ hardySubmoduleᗮ := by
  constructor
  · rintro ⟨a, b, ha, hb, hker⟩
    refine ⟨fun h1 ↦ hφ ?_, fun h2 ↦ hφ ?_⟩
    · have hbot : φ ∈ (⊥ : Submodule ℂ L2T) :=
        ker_pairedOp_inf_hardySubmodule_eq_bot ha hb ▸ ⟨hker, h1⟩
      exact (Submodule.mem_bot ℂ).mp hbot
    · have hbot : φ ∈ (⊥ : Submodule ℂ L2T) :=
        ker_pairedOp_inf_orthogonal_eq_bot ha hb ▸ ⟨hker, h2⟩
      exact (Submodule.mem_bot ℂ).mp hbot
  · rintro ⟨h1, h2⟩
    exact exists_smirnoff_symbols_of_not_mem h1 h2

/-- Existence and uniqueness of the paired kernel containing $\phi \notin H^2_+ \cup H^2_-$ among
paired kernels with symbols nonzero almost everywhere. -/
theorem existsUnique_pairedKer_of_not_mem_hardy_or_orthogonal
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (h1 : φ ∉ hardySubmodule) (h2 : φ ∉ hardySubmoduleᗮ) :
    ∃! K : Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
      (∃ a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
        K = LinearMap.ker (pairedOp a b).toLinearMap) ∧ φ ∈ K := by
  have hφ_ne : φ ≠ 0 := fun h0 ↦ h1 (h0 ▸ hardySubmodule.zero_mem)
  obtain ⟨a, b, ha, hb, hker⟩ := exists_smirnoff_symbols_of_not_mem h1 h2
  refine ⟨LinearMap.ker (pairedOp a b).toLinearMap, ⟨⟨a, b, ha, hb, rfl⟩, hker⟩, ?_⟩
  rintro K ⟨⟨a', b', ha', hb', rfl⟩, hker'⟩
  have hinf : LinearMap.ker (pairedOp a' b').toLinearMap ⊓
      LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ := fun hbot ↦ hφ_ne <| by
    have hmem : φ ∈ (⊥ : Submodule ℂ L2T) := hbot ▸ ⟨hker', hker⟩
    exact (Submodule.mem_bot ℂ).mp hmem
  exact ker_pairedOp_eq_of_inf_ne_bot ha' hb' hb hinf

/-- Necessary and sufficient condition for a nonzero $\phi \in L^2(\mathbb{T})$ to belong to a
paired kernel $\ker S_{a,b}$ with $(a,b)$ a standing symbol pair: $\phi \notin H^2_+$,
$\phi \notin H^2_-$, and $\phi \ne 0$ almost everywhere. -/
theorem exists_standingPairedKer_iff {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hφ : φ ≠ 0) :
    (∃ a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsStandingPair a b ∧ φ ∈ LinearMap.ker (pairedOp a b).toLinearMap) ↔
      φ ∉ hardySubmodule ∧ φ ∉ hardySubmoduleᗮ ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), φ t ≠ 0 := by
  constructor
  · rintro ⟨a, b, hstand, hker⟩
    have hs := isStandingPair_iff.mp hstand
    have h1 : φ ∉ hardySubmodule :=
      ((exists_pairedKer_mem_iff hφ).mp ⟨a, b, hs.1, hs.2.1, hker⟩).1
    have h2 : φ ∉ hardySubmoduleᗮ :=
      ((exists_pairedKer_mem_iff hφ).mp ⟨a, b, hs.1, hs.2.1, hker⟩).2
    refine ⟨h1, h2, ?_⟩
    rcases hs.2.2 with rfl | hne_ae
    · have ha0 : a • φ = 0 := by
        have hp := mem_ker_pairedOp_iff.mp hker
        rwa [← lpSMul_add, hardySubmodule.starProjection_add_starProjection_orthogonal] at hp
      exact absurd ((lpSMul_eq_zero_iff_of_ae_ne_zero hs.1 _).mp ha0) hφ
    · have hp_ne :
          (⟨hardySubmodule.starProjection φ,
            Submodule.starProjection_apply_mem _ φ⟩ : HardySpace) ≠ 0 :=
        hardySubmodule_starProjection_ne_zero h2
      have hrel_ae : (fun t : UnitAddCircle ↦
          a t * (hardySubmodule.starProjection φ) t + b t * (hardySubmoduleᗮ.starProjection φ) t)
          =ᵐ[μT] 0 := by
        have h0_ae : ((a • hardySubmodule.starProjection φ +
            b • hardySubmoduleᗮ.starProjection φ : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] 0 := by
          rw [mem_ker_pairedOp_iff.mp hker]
          exact Lp.coeFn_zero ℂ 2 μT
        filter_upwards [h0_ae,
          Lp.coeFn_add (a • hardySubmodule.starProjection φ)
            (b • hardySubmoduleᗮ.starProjection φ),
          Lp.coeFn_lpSMul (r := 2) a (hardySubmodule.starProjection φ),
          Lp.coeFn_lpSMul (r := 2) b (hardySubmoduleᗮ.starProjection φ)]
          with t h0 hadd ha_sm hb_sm
        rw [hadd, Pi.add_apply, ha_sm, hb_sm, Pi.smul_apply', Pi.smul_apply', smul_eq_mul,
          smul_eq_mul] at h0
        exact h0
      have hsplit : (fun t : UnitAddCircle ↦
          (hardySubmodule.starProjection φ) t + (hardySubmoduleᗮ.starProjection φ) t)
          =ᵐ[μT] φ := by
        have hsum := hardySubmodule.starProjection_add_starProjection_orthogonal φ
        filter_upwards [Lp.coeFn_add (hardySubmodule.starProjection φ)
          (hardySubmoduleᗮ.starProjection φ)] with t hadd
        rw [← Pi.add_apply, ← hadd, hsum]
      filter_upwards [hne_ae, HardySpace.ae_ne_zero hp_ne, hrel_ae, hsplit]
        with t hab hpt h0 ht hφ0
      have hsub0 : (a t - b t) * (hardySubmodule.starProjection φ) t = 0 := by
        have hpm : (hardySubmoduleᗮ.starProjection φ) t =
            -((hardySubmodule.starProjection φ) t) := by
          rw [hφ0] at ht
          exact eq_neg_of_add_eq_zero_right ht
        calc (a t - b t) * (hardySubmodule.starProjection φ) t
            = a t * (hardySubmodule.starProjection φ) t +
                b t * (-((hardySubmodule.starProjection φ) t)) := by ring
          _ = a t * (hardySubmodule.starProjection φ) t +
                b t * (hardySubmoduleᗮ.starProjection φ) t := by rw [← hpm]
          _ = 0 := h0
      exact (mul_eq_zero.mp hsub0).elim (fun h ↦ hab (sub_eq_zero.mp h)) hpt
  · rintro ⟨h1, h2, hφ_ae⟩
    obtain ⟨a, b, ha, hb, hker⟩ := exists_smirnoff_symbols_of_not_mem h1 h2
    exact ⟨a, b, (isNondegeneratePair_iff.mp
      (isNondegeneratePair_of_smirnoff_factorization ha hb hφ_ae hker)).1, hker⟩

/-- Existence and uniqueness of a standing paired kernel containing $\phi \in L^2(\mathbb{T})$:
there is a unique kernel $\ker S_{a,b}$ with $(a,b)$ standing containing $\phi$ if and only if
$\phi \notin H^2_+$, $\phi \notin H^2_-$, and $\phi \ne 0$ almost everywhere. -/
theorem existsUnique_standingPairedKer_iff {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    (∃! K : Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))),
        (∃ a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
          IsStandingPair a b ∧ K = LinearMap.ker (pairedOp a b).toLinearMap) ∧ φ ∈ K) ↔
      φ ∉ hardySubmodule ∧ φ ∉ hardySubmoduleᗮ ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), φ t ≠ 0 := by
  constructor
  · rintro ⟨K, ⟨⟨a, b, hstand, rfl⟩, hφK⟩, huniq⟩
    have hφ_ne : φ ≠ 0 := by
      intro h0
      subst h0
      have hstand11 : IsStandingPair (1 : LinfT) 1 := by
        refine isStandingPair_iff.mpr ⟨?_, ?_, Or.inl rfl⟩ <;>
          filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht <;>
          simp [ht]
      have hz_ae : ∀ᵐ t ∂μT, (fourierLp (T := 1) ∞ 1 : LinfT) t ≠ 0 := by
        filter_upwards [coeFn_fourierLp (T := 1) ∞ 1] with t ht
        rw [ht]
        exact fourier_apply_ne_zero 1 t
      have h1mz_alg : (1 - fourierLp (T := 1) ∞ 1 : LinfT) ∈ hardyMultiplierAlgebra :=
        sub_mem (one_mem hardyMultiplierAlgebra)
          ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one)
      have h1mz_ne : toeplitz (1 - fourierLp (T := 1) ∞ 1) (hardyBasis 0) ≠ 0 := by
        intro h0
        have h0_coe : ((toeplitz (1 - fourierLp (T := 1) ∞ 1) (hardyBasis 0) : HardySpace) : L2T)
            =ᵐ[μT] 0 := by
          rw [h0]
          exact Lp.coeFn_zero ℂ 2 μT
        have h0_linf : (1 - fourierLp (T := 1) ∞ 1 : LinfT) = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr
          (by
            filter_upwards [coe_toeplitz_hardyBasis_zero_ae h1mz_alg, h0_coe] with t ht hz
            exact ht.symm.trans hz)
        have h1_eq_z : (1 : LinfT) = fourierLp (T := 1) ∞ 1 := sub_eq_zero.mp h0_linf
        have h1_eq_0 : (1 : LinfT) = fourierLp (T := 1) ∞ 0 := Lp.ext <| by
          filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT), coeFn_fourierLp (T := 1) ∞ 0]
            with t h1t h0t
          rw [h1t, Pi.one_apply, h0t, fourier_zero]
        have hfc := congrArg (fun f : LinfT ↦ fourierCoeff (f : UnitAddCircle → ℂ) 0)
          (h1_eq_0.symm.trans h1_eq_z)
        rw [fourierCoeff_fourierLp, fourierCoeff_fourierLp] at hfc
        norm_num at hfc
      have hne_ae1z : ∀ᵐ t ∂μT, (1 : LinfT) t ≠ (fourierLp (T := 1) ∞ 1) t := by
        filter_upwards [HardySpace.ae_ne_zero h1mz_ne, coe_toeplitz_hardyBasis_zero_ae h1mz_alg,
          Lp.coeFn_sub (1 : LinfT) (fourierLp (T := 1) ∞ 1)] with t hnz htoe hsub h1eq
        apply hnz
        rw [htoe, hsub, Pi.sub_apply, h1eq, sub_self]
      have hstand1z : IsStandingPair (1 : LinfT) (fourierLp (T := 1) ∞ 1) := by
        refine isStandingPair_iff.mpr ⟨?_, hz_ae, Or.inr hne_ae1z⟩
        filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht
        simp [ht]
      have hK11 : LinearMap.ker (pairedOp (1 : LinfT) 1).toLinearMap =
          LinearMap.ker (pairedOp a b).toLinearMap :=
        huniq _ ⟨⟨1, 1, hstand11, rfl⟩, Submodule.zero_mem _⟩
      have hK1z : LinearMap.ker (pairedOp (1 : LinfT) (fourierLp (T := 1) ∞ 1)).toLinearMap =
          LinearMap.ker (pairedOp a b).toLinearMap :=
        huniq _ ⟨⟨1, fourierLp (T := 1) ∞ 1, hstand1z, rfl⟩, Submodule.zero_mem _⟩
      let w : L2T := (hardyBasis 0 : L2T) - (negativeHardyBasis 0 : L2T)
      have hw_mem :
          w ∈ LinearMap.ker (pairedOp (1 : LinfT) (fourierLp (T := 1) ∞ 1)).toLinearMap := by
          rw [mem_ker_pairedOp_iff]
          have hwp : hardySubmodule.starProjection w = (hardyBasis 0 : L2T) := by
            rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (hardyBasis 0).2,
              starProjection_eq_zero_iff.mpr (negativeHardyBasis 0).2, sub_zero]
          have hwq : hardySubmoduleᗮ.starProjection w = -(negativeHardyBasis 0 : L2T) := by
            rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero (hardyBasis 0).2,
              Submodule.starProjection_eq_self_iff.mpr (negativeHardyBasis 0).2, zero_sub]
          rw [hwp, hwq, one_lpSMul, lpSMul_neg]
          have hzneg : fourierLp (T := 1) ∞ 1 • (negativeHardyBasis 0 : L2T) =
              (hardyBasis 0 : L2T) := by
            apply Lp.ext
            rw [coe_negativeHardyBasis, coe_hardyBasis, Nat.cast_zero, neg_zero, zero_sub,
              coe_fourierBasis]
            filter_upwards [Lp.coeFn_lpSMul (r := 2) (fourierLp (T := 1) ∞ 1)
                (fourierLp (T := 1) 2 (-1)),
              coeFn_fourierLp (T := 1) ∞ 1, coeFn_fourierLp (T := 1) 2 (-1),
              coeFn_fourierLp (T := 1) 2 0] with t hsm hz hn1 h0
            rw [hsm, Pi.smul_apply', smul_eq_mul, hz, hn1, h0, ← fourier_add]
            norm_num
          rw [hzneg, add_neg_cancel]
      have hw_ker11 : w ∈ LinearMap.ker (pairedOp (1 : LinfT) 1).toLinearMap := by
        rwa [hK11, ← hK1z]
      rw [mem_ker_pairedOp_iff, ← lpSMul_add,
        hardySubmodule.starProjection_add_starProjection_orthogonal, one_lpSMul] at hw_ker11
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        have hp : hardySubmodule.starProjection w = 0 := by rw [hw0, map_zero]
        rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (hardyBasis 0).2,
          starProjection_eq_zero_iff.mpr (negativeHardyBasis 0).2, sub_zero] at hp
        have hn := congrArg norm hp
        rw [Submodule.norm_coe, hardyBasis.orthonormal.1 0, norm_zero] at hn
        exact one_ne_zero hn
      exact hw_ne hw_ker11
    exact (exists_standingPairedKer_iff hφ_ne).mp ⟨a, b, hstand, hφK⟩
  · rintro ⟨h1, h2, hφ_ae⟩
    have hφ_ne : φ ≠ 0 := fun h0 ↦ h1 (h0 ▸ hardySubmodule.zero_mem)
    obtain ⟨a, b, hstand, hker⟩ := (exists_standingPairedKer_iff hφ_ne).mpr ⟨h1, h2, hφ_ae⟩
    obtain ⟨K, _, huniq⟩ := existsUnique_pairedKer_of_not_mem_hardy_or_orthogonal h1 h2
    refine ⟨LinearMap.ker (pairedOp a b).toLinearMap, ⟨⟨a, b, hstand, rfl⟩, hker⟩, ?_⟩
    rintro K' ⟨⟨a'', b'', hstand'', rfl⟩, hφK''⟩
    have hs'' := isStandingPair_iff.mp hstand''
    have hs := isStandingPair_iff.mp hstand
    have h1eq : LinearMap.ker (pairedOp a'' b'').toLinearMap = K :=
      huniq _ ⟨⟨a'', b'', hs''.1, hs''.2.1, rfl⟩, hφK''⟩
    have h2eq : LinearMap.ker (pairedOp a b).toLinearMap = K :=
      huniq _ ⟨⟨a, b, hs.1, hs.2.1, rfl⟩, hker⟩
    exact h1eq.trans h2eq.symm

/-- Errata counterexample (analytic obstruction): the nonzero constant function `hardyBasis 0`
in $H^2_+$ belongs to no paired kernel $\ker S_{a,b}$ with $a, b \ne 0$ almost everywhere. -/
theorem errata_thm_3_3_analytic_counterexample :
    (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ≠ 0 ∧
      ∀ a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) →
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) →
        (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∉
          LinearMap.ker (pairedOp a b).toLinearMap := by
  refine ⟨fun h0 ↦ ?_, fun a b ha hb hker ↦ ?_⟩
  · have hn := congrArg norm h0
    rw [Submodule.norm_coe, hardyBasis.orthonormal.1 0, norm_zero] at hn
    exact one_ne_zero hn
  · have hmem : (hardyBasis 0 : L2T) ∈ (⊥ : Submodule ℂ L2T) :=
      ker_pairedOp_inf_hardySubmodule_eq_bot ha hb ▸ ⟨hker, (hardyBasis 0).2⟩
    have hn := congrArg norm ((Submodule.mem_bot ℂ).mp hmem)
    rw [Submodule.norm_coe, hardyBasis.orthonormal.1 0, norm_zero] at hn
    exact one_ne_zero hn

/-- Errata counterexample (vanishing-set obstruction under standing pairs): the half-arc
indicator $\mathbf{1}_{[0,1/2)} \in L^2(\mathbb{T}) \setminus (H^2_+ \cup H^2_-)$ vanishes on a
set of measure $1/2$ and therefore belongs to no paired kernel $\ker S_{a,b}$ with $(a,b)$ a
standing symbol pair. -/
theorem errata_thm_3_3_vanishing_set_counterexample :
    ∃ φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)),
      (φ =ᵐ[AddCircle.haarAddCircle (T := 1)]
        Set.indicator (QuotientAddGroup.mk '' Set.Ico (0 : ℝ) (1 / 2)) 1) ∧
      φ ≠ 0 ∧ φ ∉ hardySubmodule ∧ φ ∉ hardySubmoduleᗮ ∧
      ¬ ∃ a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsStandingPair a b ∧ φ ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
  let e : UnitAddCircle → ℝ := fun θ ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ)
  have he_meas : Measurable e :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  let s₁ : Set UnitAddCircle := QuotientAddGroup.mk '' Set.Ico (0 : ℝ) (1 / 2)
  let s₂ : Set UnitAddCircle := QuotientAddGroup.mk '' Set.Ico (1 / 2 : ℝ) 1
  have hs₁_eq : s₁ = e ⁻¹' Set.Ico (0 : ℝ) (1 / 2) := by
    ext θ
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hx.1, hx.2.trans (by norm_num)⟩
      change e (x : UnitAddCircle) ∈ Set.Ico (0 : ℝ) (1 / 2)
      rwa [show e (x : UnitAddCircle) = x from AddCircle.equivIco_coe_of_mem hx']
    · intro hθ
      exact ⟨e θ, hθ, AddCircle.coe_equivIco⟩
  have hs₂_eq : s₂ = e ⁻¹' Set.Ico (1 / 2 : ℝ) 1 := by
    ext θ
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1, by
        linarith [hx.2]⟩
      change e (x : UnitAddCircle) ∈ Set.Ico (1 / 2 : ℝ) 1
      rwa [show e (x : UnitAddCircle) = x from AddCircle.equivIco_coe_of_mem hx']
    · intro hθ
      exact ⟨e θ, hθ, AddCircle.coe_equivIco⟩
  have hs₁_meas : MeasurableSet s₁ := hs₁_eq ▸ measurableSet_Ico.preimage he_meas
  have hs₂_meas : MeasurableSet s₂ := hs₂_eq ▸ measurableSet_Ico.preimage he_meas
  have hhaar_vol : (volume : Measure UnitAddCircle) = μT := by
    simp [μT, AddCircle.volume_eq_smul_haarAddCircle]
  have hmap : μT.map e = volume.restrict (Set.Ico (0 : ℝ) 1) := by
    rw [← hhaar_vol]
    simpa [e] using AddCircle.map_coe_equivIco_volume (T := 1) 0
  have hs₁_pos : μT s₁ ≠ 0 := by
    have hpre : μT s₁ = (μT.map e) (Set.Ico (0 : ℝ) (1 / 2)) := by
      rw [hs₁_eq, Measure.map_apply he_meas measurableSet_Ico]
    rw [hpre, hmap, Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr
      (Set.Ico_subset_Ico_right (by norm_num)), Real.volume_Ico]
    norm_num
  have hs₂_pos : μT s₂ ≠ 0 := by
    have hpre : μT s₂ = (μT.map e) (Set.Ico (1 / 2 : ℝ) 1) := by
      rw [hs₂_eq, Measure.map_apply he_meas measurableSet_Ico]
    rw [hpre, hmap, Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr
      (Set.Ico_subset_Ico_left (by norm_num)), Real.volume_Ico]
    norm_num
  have hmemLp : MemLp (Set.indicator s₁ (1 : UnitAddCircle → ℂ)) 2 μT :=
    (memLp_const (1 : ℂ)).indicator hs₁_meas.nullMeasurableSet
  let φ : L2T := hmemLp.toLp (Set.indicator s₁ 1)
  have hφ_ae : φ =ᵐ[μT] Set.indicator s₁ 1 := hmemLp.coeFn_toLp
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hz : Set.indicator s₁ (1 : UnitAddCircle → ℂ) =ᵐ[μT] 0 :=
      hφ_ae.symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 μT)
    rw [EventuallyEq, ae_iff] at hz
    have hsub :
        s₁ ⊆ {t | ¬ Set.indicator s₁ (1 : UnitAddCircle → ℂ) t = (0 : UnitAddCircle → ℂ) t} := by
      intro t ht
      simp [ht]
    exact hs₁_pos (measure_mono_null hsub hz)
  have hnot_ae_nz : ¬ ∀ᵐ t ∂μT, φ t ≠ 0 := by
    intro hnz
    rw [ae_iff] at hnz
    have hnull2 : μT {t | ¬ φ t = Set.indicator s₁ (1 : UnitAddCircle → ℂ) t} = 0 := by
      simpa [EventuallyEq, ae_iff] using hφ_ae
    have hsub : s₂ ⊆ {t | ¬ φ t ≠ 0} ∪ {t | ¬ φ t = Set.indicator s₁ (1 : UnitAddCircle → ℂ) t}
        := by
      intro t ht
      by_cases heq : φ t = Set.indicator s₁ (1 : UnitAddCircle → ℂ) t
      · left
        have hnot1 : t ∉ s₁ := by
          rw [hs₁_eq]
          rw [hs₂_eq] at ht
          intro ht1
          linarith [ht.1, ht1.2]
        simp [heq, hnot1]
      · exact Or.inr heq
    exact hs₂_pos (measure_mono_null hsub (measure_union_null hnz hnull2))
  have hnot_h : φ ∉ hardySubmodule := fun hh ↦
    hnot_ae_nz (HardySpace.ae_ne_zero (x := ⟨φ, hh⟩) fun h0 ↦
      hφ_ne (congrArg Subtype.val h0))
  have hnot_o : φ ∉ hardySubmoduleᗮ := fun ho ↦
    hnot_ae_nz (ae_ne_zero_of_coanalytic (f := ⟨φ, ho⟩) fun h0 ↦
      hφ_ne (congrArg Subtype.val h0))
  refine ⟨φ, hφ_ae, hφ_ne, hnot_h, hnot_o, fun ⟨a, b, hstand, hker⟩ ↦ ?_⟩
  exact hnot_ae_nz ((exists_standingPairedKer_iff hφ_ne).mp ⟨a, b, hstand, hker⟩).2.2

end UniquenessAndSmirnoff

/-! ### 3. Nontriviality Criterion, Coburn's Lemma, and Kernel-Adjoint Dichotomies -/

section NontrivialityAndCoburn

/-- Characterization of nontrivial paired kernels when $a, b \ne 0$ almost everywhere:
$\ker S_{a,b} \ne \{0\}$ iff $a O_+ = b I_- O_-$ in $L^2(\mathbb{T})$ for some coanalytic inner
multiplier $I_-$, coanalytic outer $O_- \in H^2_-$, and outer $O_+ \in H^2_+$. -/
theorem ker_pairedOp_ne_bot_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ ↔
      ∃ (I_m : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (O_m : ↥hardySubmoduleᗮ) (O_p : HardySpace),
        IsCoanalyticInnerMultiplier I_m ∧ IsCoanalyticOuterHardy O_m ∧ IsOuterHardy O_p ∧
          a • (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
            b • (I_m • (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  constructor
  · intro hker
    obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hp_ne :
        (⟨hardySubmodule.starProjection φ, Submodule.starProjection_apply_mem _ φ⟩ : HardySpace) ≠
          0 := fun h0 ↦
      hφ_ne ((eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp ha hb hφ_ker).1.mpr
        (congrArg Subtype.val h0))
    have hq_ne :
        (⟨hardySubmoduleᗮ.starProjection φ,
          Submodule.starProjection_apply_mem _ φ⟩ : ↥hardySubmoduleᗮ) ≠ 0 := fun h0 ↦
      hφ_ne ((eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp ha hb hφ_ker).2.mpr
        (congrArg Subtype.val h0))
    obtain ⟨I_p, O_p, hIp, hOp, hfac_p⟩ := exists_inner_outer_factorization hp_ne
    obtain ⟨I_m', O_m, hIm', hOm, hfac_m⟩ := exists_coanalytic_inner_outer_factorization hq_ne
    have hp_eq : hardySubmodule.starProjection φ = I_p • (O_p : L2T) := by
      change (⟨hardySubmodule.starProjection φ,
        Submodule.starProjection_apply_mem _ φ⟩ : HardySpace).1 = _
      rw [hfac_p, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hIp.mem_hardyMultiplierAlgebra,
        Lp.multiplicationOperator_apply]
    have hq_eq : hardySubmoduleᗮ.starProjection φ = I_m' • (O_m : L2T) := hfac_m
    have hrel := mem_ker_pairedOp_iff.mp hφ_ker
    rw [hp_eq, hq_eq] at hrel
    have hIm_neg1 : IsCoanalyticInnerMultiplier ((-1 : ℂ) • (1 : LinfT)) :=
      IsCoanalyticInnerMultiplier.smul_circle (-1 : Circle) isCoanalyticInnerMultiplier_one
    have hIp_star_coan : IsCoanalyticInnerMultiplier (star I_p) :=
      isCoanalyticInnerMultiplier_iff.mpr (by simpa using hIp)
    let I_m : LinfT := -(star I_p * I_m')
    have hIm : IsCoanalyticInnerMultiplier I_m := by
      have heq : I_m = ((-1 : ℂ) • (1 : LinfT)) * (star I_p * I_m') := by
        simp [I_m]
      rw [heq]
      exact hIm_neg1.mul (hIp_star_coan.mul hIm')
    have hIp_unit : star I_p * I_p = 1 := Lp.ext <| by
      filter_upwards [Lp.coeFn_mul (star I_p) I_p, Lp.coeFn_one (E := ℂ) (μ := μT),
        inner_mul_star_ae_eq_one hIp, Lp.coeFn_star I_p] with t hm h1 hid hst
      rw [hm, Pi.mul_apply, h1, Pi.one_apply, hst, Pi.star_apply, hid]
    refine ⟨I_m, O_m, O_p, hIm, hOm, hOp, ?_⟩
    have hmul := congrArg (star I_p • ·) (eq_neg_of_add_eq_zero_left hrel)
    dsimp only [I_m]
    calc a • (O_p : L2T)
        = (a * (star I_p * I_p)) • (O_p : L2T) := by rw [hIp_unit, mul_one]
      _ = (star I_p * a) • (I_p • (O_p : L2T)) := by
          rw [lpSMul_lpSMul, mul_left_comm a (star I_p) I_p, mul_assoc]
      _ = star I_p • (a • (I_p • (O_p : L2T))) := (lpSMul_lpSMul _ _ _).symm
      _ = star I_p • (-(b • (I_m' • (O_m : L2T)))) := hmul
      _ = b • ((-(star I_p * I_m')) • (O_m : L2T)) := by
          rw [lpSMul_neg, neg_lpSMul, lpSMul_lpSMul, lpSMul_lpSMul,
            mul_comm (star I_p) b, mul_assoc, ← lpSMul_lpSMul, ← lpSMul_neg]
  · rintro ⟨I_m, O_m, O_p, hIm, hOm, hOp, heq⟩
    let φ : L2T := (O_p : L2T) - I_m • (O_m : L2T)
    have hImOm_orth : I_m • (O_m : L2T) ∈ hardySubmoduleᗮ :=
      smul_mem_orthogonal_of_mem_coanalytic hIm.mem_coanalyticMultiplierSubalgebra O_m.2
    have hp : hardySubmodule.starProjection φ = (O_p : L2T) := by
      rw [map_sub, Submodule.starProjection_eq_self_iff.mpr O_p.2,
        starProjection_eq_zero_iff.mpr hImOm_orth, sub_zero]
    have hq : hardySubmoduleᗮ.starProjection φ = -(I_m • (O_m : L2T)) := by
      rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero O_p.2,
        Submodule.starProjection_eq_self_iff.mpr hImOm_orth, zero_sub]
    have hφ_ker : φ ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
      rw [mem_ker_pairedOp_iff, hp, hq, lpSMul_neg, heq, add_neg_cancel]
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hOp.ne_zero <| by
      apply Subtype.ext
      have hp0 : hardySubmodule.starProjection φ = 0 := by rw [h0, map_zero]
      rwa [hp] at hp0
    intro hbot
    rw [hbot, Submodule.mem_bot ℂ] at hφ_ker
    exact hφ_ne hφ_ker

/-- Pointwise quotient form of `ker_pairedOp_ne_bot_iff`: $\ker S_{a,b} \ne \{0\}$ iff
$a/b = I_- O_- O_+^{-1}$ almost everywhere on $\mathbb{T}$. -/
theorem ker_pairedOp_ne_bot_iff_div
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ ↔
      ∃ (I_m : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (O_m : ↥hardySubmoduleᗮ) (O_p : HardySpace),
        IsCoanalyticInnerMultiplier I_m ∧ IsCoanalyticOuterHardy O_m ∧ IsOuterHardy O_p ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            a t / b t =
              I_m t * (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
                ((O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)⁻¹ := by
  rw [ker_pairedOp_ne_bot_iff ha hb]
  refine exists₃_congr fun I_m O_m O_p ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hOp ↦ ?_
  have hOp_ae : ∀ᵐ t ∂μT, (O_p : L2T) t ≠ 0 := HardySpace.ae_ne_zero hOp.ne_zero
  constructor
  · intro heq
    have heq_ae : ((a • (O_p : L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
        ((b • (I_m • (O_m : L2T)) : L2T) : UnitAddCircle → ℂ) := by rw [heq]
    filter_upwards [hb, hOp_ae, heq_ae, Lp.coeFn_lpSMul (r := 2) a (O_p : L2T),
      Lp.coeFn_lpSMul (r := 2) b (I_m • (O_m : L2T)), Lp.coeFn_lpSMul (r := 2) I_m (O_m : L2T)]
      with t hbt hOt heqt hasm hbsm hIsm
    rw [hasm, hbsm, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, hIsm,
      Pi.smul_apply', smul_eq_mul] at heqt
    calc a t / b t
        = (a t * (O_p : L2T) t) / (b t * (O_p : L2T) t) :=
          (mul_div_mul_right _ _ hOt).symm
      _ = (b t * (I_m t * (O_m : L2T) t)) / (b t * (O_p : L2T) t) := by rw [heqt]
      _ = I_m t * (O_m : L2T) t * ((O_p : L2T) t)⁻¹ := by
          rw [mul_div_mul_left _ _ hbt, div_eq_mul_inv]
  · intro hdiv
    apply Lp.ext
    filter_upwards [hb, hOp_ae, hdiv, Lp.coeFn_lpSMul (r := 2) a (O_p : L2T),
      Lp.coeFn_lpSMul (r := 2) b (I_m • (O_m : L2T)), Lp.coeFn_lpSMul (r := 2) I_m (O_m : L2T)]
      with t hbt hOt hdivt hasm hbsm hIsm
    rw [hasm, hbsm, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, hIsm,
      Pi.smul_apply', smul_eq_mul]
    calc a t * (O_p : L2T) t
        = b t * (a t / b t) * (O_p : L2T) t := by rw [mul_div_cancel₀ _ hbt]
      _ = b t * (I_m t * (O_m : L2T) t * ((O_p : L2T) t)⁻¹) * (O_p : L2T) t := by rw [hdivt]
      _ = b t * (I_m t * (O_m : L2T) t) := by
          rw [mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel₀ hOt, mul_one]

/-- Specialization of `ker_pairedOp_ne_bot_iff` to standing symbol pairs. -/
theorem ker_pairedOp_ne_bot_iff_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b) :
    LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ ↔
      ∃ (I_m : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (O_m : ↥hardySubmoduleᗮ) (O_p : HardySpace),
        IsCoanalyticInnerMultiplier I_m ∧ IsCoanalyticOuterHardy O_m ∧ IsOuterHardy O_p ∧
          a • (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
            b • (I_m • (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  have hs := isStandingPair_iff.mp h
  exact ker_pairedOp_ne_bot_iff hs.1 hs.2.1

/-- Specialization of `ker_pairedOp_ne_bot_iff_div` to standing symbol pairs. -/
theorem ker_pairedOp_ne_bot_iff_div_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b) :
    LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ ↔
      ∃ (I_m : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (O_m : ↥hardySubmoduleᗮ) (O_p : HardySpace),
        IsCoanalyticInnerMultiplier I_m ∧ IsCoanalyticOuterHardy O_m ∧ IsOuterHardy O_p ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            a t / b t =
              I_m t * (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
                ((O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)⁻¹ := by
  have hs := isStandingPair_iff.mp h
  exact ker_pairedOp_ne_bot_iff_div hs.1 hs.2.1

/-- Paired Coburn dichotomy: for any $a, b \ne 0$ almost everywhere on $\mathbb{T}$, either
$\ker S_{a,b} = \{0\}$ or $\ker S_{b,a} = \{0\}$. -/
theorem ker_pairedOp_eq_bot_or_symm_eq_bot
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    LinearMap.ker (pairedOp a b).toLinearMap = ⊥ ∨
      LinearMap.ker (pairedOp b a).toLinearMap = ⊥ := by
  by_contra h
  push Not at h
  obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
  obtain ⟨ψ, hψ_ker, hψ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
  let φ_p : HardySpace :=
    ⟨hardySubmodule.starProjection φ, Submodule.starProjection_apply_mem _ φ⟩
  let φ_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection φ, Submodule.starProjection_apply_mem _ φ⟩
  let ψ_p : HardySpace :=
    ⟨hardySubmodule.starProjection ψ, Submodule.starProjection_apply_mem _ ψ⟩
  let ψ_m : ↥hardySubmoduleᗮ :=
    ⟨hardySubmoduleᗮ.starProjection ψ, Submodule.starProjection_apply_mem _ ψ⟩
  have hφp_ne : φ_p ≠ 0 := fun h0 ↦
    hφ_ne ((eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp ha hb hφ_ker).1.mpr
      (congrArg Subtype.val h0))
  have hψp_ne : ψ_p ≠ 0 := fun h0 ↦
    hψ_ne ((eq_zero_iff_starProjection_eq_zero_of_mem_ker_pairedOp hb ha hψ_ker).1.mpr
      (congrArg Subtype.val h0))
  have hrel1_ae : ((a • (φ_p : L2T) + b • (φ_m : L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] 0 := by
    rw [mem_ker_pairedOp_iff.mp hφ_ker]
    exact Lp.coeFn_zero ℂ 2 μT
  have hrel2_ae : ((b • (ψ_p : L2T) + a • (ψ_m : L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] 0 := by
    rw [mem_ker_pairedOp_iff.mp hψ_ker]
    exact Lp.coeFn_zero ℂ 2 μT
  have hae : (fun t : UnitAddCircle ↦ (φ_p : L2T) t * (ψ_p : L2T) t) =ᵐ[μT]
      fun t ↦ (φ_m : L2T) t * (ψ_m : L2T) t := by
    filter_upwards [ha, hb, hrel1_ae, hrel2_ae,
      Lp.coeFn_add (a • (φ_p : L2T)) (b • (φ_m : L2T)),
      Lp.coeFn_add (b • (ψ_p : L2T)) (a • (ψ_m : L2T)),
      Lp.coeFn_lpSMul (r := 2) a (φ_p : L2T), Lp.coeFn_lpSMul (r := 2) b (φ_m : L2T),
      Lp.coeFn_lpSMul (r := 2) b (ψ_p : L2T), Lp.coeFn_lpSMul (r := 2) a (ψ_m : L2T)]
      with t hat hbt hr1 hr2 ha1 ha2 hs1 hs2 hs3 hs4
    rw [ha1, Pi.add_apply, hs1, hs2, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul,
      Pi.zero_apply] at hr1
    rw [ha2, Pi.add_apply, hs3, hs4, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul,
      Pi.zero_apply] at hr2
    have hmul : a t * b t * ((φ_p : L2T) t * (ψ_p : L2T) t) =
        a t * b t * ((φ_m : L2T) t * (ψ_m : L2T) t) := by
      have h1' : a t * (φ_p : L2T) t = -(b t * (φ_m : L2T) t) := eq_neg_of_add_eq_zero_left hr1
      have h2' : b t * (ψ_p : L2T) t = -(a t * (ψ_m : L2T) t) := eq_neg_of_add_eq_zero_left hr2
      calc a t * b t * ((φ_p : L2T) t * (ψ_p : L2T) t)
          = (a t * (φ_p : L2T) t) * (b t * (ψ_p : L2T) t) := by ring
        _ = (-(b t * (φ_m : L2T) t)) * (-(a t * (ψ_m : L2T) t)) := by rw [h1', h2']
        _ = a t * b t * ((φ_m : L2T) t * (ψ_m : L2T) t) := by ring
    exact mul_left_cancel₀ (mul_ne_zero hat hbt) hmul
  have hint : Integrable (fun t : UnitAddCircle ↦ (φ_p : L2T) t * (ψ_p : L2T) t) μT :=
    (Lp.memLp (φ_p : L2T)).integrable_mul (Lp.memLp (ψ_p : L2T))
  have hneg : ∀ n : ℤ, n < 0 →
      fourierCoeff (fun t : UnitAddCircle ↦ (φ_p : L2T) t * (ψ_p : L2T) t) n = 0 :=
    fun n hn ↦ MeasureTheory.MemLp.fourierCoeff_mul_eq_zero_of_lt_add
      (Lp.memLp (φ_p : L2T)) (Lp.memLp (ψ_p : L2T)) (a := 0) (b := 0)
      (fun m hm ↦ HardySpace.fourierCoeff_eq_zero φ_p hm)
      (fun m hm ↦ HardySpace.fourierCoeff_eq_zero ψ_p hm) hn
  have hnonneg : ∀ n : ℤ, 0 ≤ n →
      fourierCoeff (fun t : UnitAddCircle ↦ (φ_m : L2T) t * (ψ_m : L2T) t) n = 0 :=
    fun n hn ↦ MeasureTheory.MemLp.fourierCoeff_mul_eq_zero_of_add_lt
      (Lp.memLp (φ_m : L2T)) (Lp.memLp (ψ_m : L2T)) (a := -1) (b := -1)
      (fun m hm ↦ by
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
        exact (mem_hardySubmodule_orthogonal_iff _).mp φ_m.2 k)
      (fun m hm ↦ by
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
        exact (mem_hardySubmodule_orthogonal_iff _).mp ψ_m.2 k)
      (by omega)
  have hzero := CircleHardy.ae_eq_zero_of_fourierCoeff_neg_of_fourierCoeff_nonneg
    hint hneg hnonneg hae
  obtain ⟨t, ht0, hφt, hψt⟩ :=
    (hzero.and ((HardySpace.ae_ne_zero hφp_ne).and (HardySpace.ae_ne_zero hψp_ne))).exists
  exact mul_ne_zero hφt hψt ht0

/-- Specialization of `ker_pairedOp_eq_bot_or_symm_eq_bot` to standing symbol pairs. -/
theorem ker_pairedOp_eq_bot_or_symm_eq_bot_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b) :
    LinearMap.ker (pairedOp a b).toLinearMap = ⊥ ∨
      LinearMap.ker (pairedOp b a).toLinearMap = ⊥ := by
  have hs := isStandingPair_iff.mp h
  exact ker_pairedOp_eq_bot_or_symm_eq_bot hs.1 hs.2.1

/-- Coburn's lemma in paired-operator form: if $|g| = 1$ almost everywhere on $\mathbb{T}$, then
either $\ker S_{g,1} = \{0\}$ or $\ker S_{1,g} = \{0\}$. -/
theorem ker_pairedOp_one_or_symm_eq_bot_of_ae_norm_eq_one
    {g : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hg : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖g t‖ = 1) :
    LinearMap.ker (pairedOp g 1).toLinearMap = ⊥ ∨
      LinearMap.ker (pairedOp 1 g).toLinearMap = ⊥ := by
  have hg_ne : ∀ᵐ t ∂μT, g t ≠ 0 := hg.mono fun _ ht ↦
    norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero)
  have h1_ne : ∀ᵐ t ∂μT, (1 : LinfT) t ≠ 0 := by
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht
    rw [ht, Pi.one_apply]
    exact one_ne_zero
  exact ker_pairedOp_eq_bot_or_symm_eq_bot hg_ne h1_ne

/-- Conjugation symmetry on kernels: $J f \in \ker S_{\bar b, \bar a}$ if and only if
$f \in \ker S_{a,b}$, where $J f = \bar z \bar f$. -/
theorem l2ConjFlip_mem_ker_pairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    l2ConjFlip f ∈ LinearMap.ker (pairedOp (star b) (star a)).toLinearMap ↔
      f ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe]
  have hz_ne : ∀ᵐ t ∂μT, (fourierLp (T := 1) ∞ 1 : LinfT) t ≠ 0 := by
    filter_upwards [coeFn_fourierLp (T := 1) ∞ 1] with t ht
    rw [ht]
    exact fourier_apply_ne_zero 1 t
  have hsym := (star_pairedOp_apply a b f).1
  constructor
  · intro h
    have hst : star (pairedOp a b f) = 0 := by
      rw [hsym, h, lpSMul_zero]
    exact star_eq_zero.mp hst
  · intro h
    have hmul : fourierLp (T := 1) ∞ 1 • pairedOp (star b) (star a) (l2ConjFlip f) = 0 := by
      rw [← hsym, h, star_zero]
    exact (lpSMul_eq_zero_iff_of_ae_ne_zero hz_ne _).mp hmul

/-- Kernel-adjoint dichotomy for paired operators: if $a, b \ne 0$ almost everywhere and $a, b$
satisfy a Bézout relation $a a' + b b' = 1$ in $L^\infty(\mathbb{T})$, then either
$\ker S_{a,b} = \{0\}$ or $\ker S_{a,b}^* = \{0\}$. -/
theorem ker_pairedOp_eq_bot_or_ker_adjoint_eq_bot
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hbez : a * a' + b * b' = 1) :
    LinearMap.ker (pairedOp a b).toLinearMap = ⊥ ∨
      LinearMap.ker (ContinuousLinearMap.adjoint (pairedOp a b)).toLinearMap = ⊥ := by
  rcases ker_pairedOp_eq_bot_or_symm_eq_bot ha hb with hleft | hsymm
  · exact Or.inl hleft
  · right
    rw [adjoint_pairedOp]
    have hbez_star : star a * star a' + star b * star b' = 1 := by
      calc star a * star a' + star b * star b'
          = star (a' * a) + star (b' * b) := by rw [star_mul, star_mul]
        _ = star (a * a' + b * b') := by rw [mul_comm a' a, mul_comm b' b, star_add]
        _ = 1 := by rw [hbez, star_one]
    have hstar_bot : LinearMap.ker (pairedOp (star a) (star b)).toLinearMap = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      rw [Submodule.mem_bot ℂ]
      have hflip_g : l2ConjFlip g ∈ LinearMap.ker (pairedOp b a).toLinearMap := by
        simpa [star_star] using (l2ConjFlip_mem_ker_pairedOp_iff (star a) (star b) g).mpr hg
      have hflip0 : l2ConjFlip g = 0 := by
        rwa [hsymm, Submodule.mem_bot ℂ] at hflip_g
      calc g = l2ConjFlip (l2ConjFlip g) := (l2ConjFlip_involutive g).symm
        _ = l2ConjFlip 0 := by rw [hflip0]
        _ = 0 := by rw [l2ConjFlip_def, star_zero, lpSMul_zero]
    rw [eq_bot_iff]
    intro ψ hψ
    rw [Submodule.mem_bot ℂ]
    let e := transposedToPairedKerEquiv hbez_star
    have he0 : e ⟨ψ, hψ⟩ = 0 := by
      apply Subtype.ext
      change ((e ⟨ψ, hψ⟩ : ↥(LinearMap.ker (pairedOp (star a) (star b)).toLinearMap)) : L2T) = 0
      rw [← Submodule.mem_bot ℂ, ← hstar_bot]
      exact (e ⟨ψ, hψ⟩).2
    exact congrArg Subtype.val (e.injective (he0.trans (map_zero e).symm))

/-- Specialization of `ker_pairedOp_eq_bot_or_ker_adjoint_eq_bot` to standing symbol pairs. -/
theorem ker_pairedOp_eq_bot_or_ker_adjoint_eq_bot_of_isStandingPair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsStandingPair a b) (hbez : a * a' + b * b' = 1) :
    LinearMap.ker (pairedOp a b).toLinearMap = ⊥ ∨
      LinearMap.ker (ContinuousLinearMap.adjoint (pairedOp a b)).toLinearMap = ⊥ := by
  have hs := isStandingPair_iff.mp h
  exact ker_pairedOp_eq_bot_or_ker_adjoint_eq_bot hs.1 hs.2.1 hbez

end NontrivialityAndCoburn

end Papers.arxiv_2408_14120
