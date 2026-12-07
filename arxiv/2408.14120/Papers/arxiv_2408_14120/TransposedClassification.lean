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

public import Papers.arxiv_2408_14120.PairedKernels

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Classification, Nontriviality, and Coburn Dichotomy for Transposed Paired Kernels

Formalizes the classification of inclusions and equalities between transposed paired kernels
$\ker \Sigma_{a,b} = \{\phi \in L^2(\mathbb{T}) : P^+(a\phi) = 0,\; P^-(b\phi) = 0\}$, the
almost-everywhere nonvanishing property of nonzero kernel elements, the inner-outer+$L^2$
criterion for $\ker \Sigma_{a,b} \ne \{0\}$, the strict separation between paired and transposed
paired kernel nontriviality, the failure of $L^2(\mathbb{T})$ to be covered by transposed paired
kernels, and the Coburn-type dichotomy between $\ker \Sigma_{a,b}$ and $\ker \Sigma_{b,a}$.

## Main declarations

- Almost-everywhere nonvanishing and conjugation symmetry of transposed paired kernels:
  `Papers.arxiv_2408_14120.ae_ne_zero_of_mem_ker_transposedPairedOp`,
  `Papers.arxiv_2408_14120.ae_ne_zero_of_mem_ker_transposedPairedOp_of_isStandingPair`,
  `Papers.arxiv_2408_14120.measure_eq_zero_of_mem_ker_transposedPairedOp`,
  `Papers.arxiv_2408_14120.l2ConjFlip_mem_ker_transposedPairedOp_iff`.
- Inclusion, equality, and multiplier-perturbation classification of transposed paired kernels:
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_iff`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_iff_div`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_iff_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_eq_iff`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_eq_iff_div`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_eq_iff_of_isStandingPair`,
  `Papers.arxiv_2408_14120.not_isOuterMultiplier_iff_exists_nonconstant_inner_mul`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_mul_le`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_mul_eq_of_outer`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_mul_lt_of_not_outer`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_mul_lt_of_nonconstant_inner`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_mul_eq_iff`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_mul_lt_iff`.
- Nontriviality criterion, paired-vs-transposed contrast, non-membership, and Coburn dichotomy:
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_ne_bot_iff`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_ne_bot_iff_div`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_ne_bot_iff_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_ne_bot_iff_div_of_isStandingPair`,
  `Papers.arxiv_2408_14120.ker_pairedOp_ne_bot_of_ker_transposedPairedOp_ne_bot`,
  `Papers.arxiv_2408_14120.ker_pairedOp_ne_bot_of_transposed_ne_bot_of_isStandingPair`,
  `Papers.arxiv_2408_14120.remark_4_11_witness`,
  `Papers.arxiv_2408_14120.not_mem_ker_transposedPairedOp_of_measure_eq_zero_pos`,
  `Papers.arxiv_2408_14120.exists_l2_not_mem_any_transposedPairedKer`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_eq_bot_or_symm_eq_bot`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_eq_bot_or_symm_eq_bot_of_isStandingPair`.

## Source correspondence

- M. Cristina Câmara and Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  `arXiv:2408.14120v2` (`main.tex`, Section 4 `\label{sec:4}`,
  lines 839–972):
  - Proposition 4.8 (`main.tex:839-848`): `ae_ne_zero_of_mem_ker_transposedPairedOp`,
    `ae_ne_zero_of_mem_ker_transposedPairedOp_of_isStandingPair`,
    `measure_eq_zero_of_mem_ker_transposedPairedOp`.
  - Proposition 4.9 (i)–(iii) (`main.tex:850-903`): `ker_transposedPairedOp_le_iff`,
    `ker_transposedPairedOp_le_iff_div`, `ker_transposedPairedOp_eq_iff`,
    `ker_transposedPairedOp_eq_iff_div`, `not_isOuterMultiplier_iff_exists_nonconstant_inner_mul`,
    `ker_transposedPairedOp_mul_le`, `ker_transposedPairedOp_mul_eq_of_outer`,
    `ker_transposedPairedOp_mul_lt_of_not_outer`,
    `ker_transposedPairedOp_mul_lt_of_nonconstant_inner`, `ker_transposedPairedOp_mul_eq_iff`,
    `ker_transposedPairedOp_mul_lt_iff`.
  - Proposition 4.10 (`\label{eq:18jul4.13}`, `main.tex:907-928`):
    `ker_transposedPairedOp_ne_bot_iff`, `ker_transposedPairedOp_ne_bot_iff_div`.
  - Remark 4.11 (`main.tex:930-947`): `ker_pairedOp_ne_bot_of_ker_transposedPairedOp_ne_bot`,
    `remark_4_11_witness`.
  - Proposition 4.12 (`main.tex:951-960`): `not_mem_ker_transposedPairedOp_of_measure_eq_zero_pos`,
    `exists_l2_not_mem_any_transposedPairedKer`.
  - Proposition 4.13 (`main.tex:964-971`): `ker_transposedPairedOp_eq_bot_or_symm_eq_bot`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_14120

open Filter MeasureTheory Submodule TauCeti CircleHardy ContinuousLinearMap
open scoped ENNReal ComplexConjugate

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Private Algebraic, Hardy, and Conjugation Helpers -/

private lemma coeFn_lpSMul_ae (η : LinfT) (g : L2T) :
    ∀ᵐ t ∂μT, (η • g : L2T) t = η t * g t := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) η g] with t ht
  rw [ht, Pi.smul_apply', smul_eq_mul]

private lemma lpSMul_eq_zero_iff_of_ae_ne_zero {η : LinfT} (hη : ∀ᵐ t ∂μT, η t ≠ 0)
    (g : L2T) : η • g = 0 ↔ g = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, lpSMul_zero]⟩
  rw [Lp.eq_zero_iff_ae_eq_zero] at h ⊢
  filter_upwards [hη, h, coeFn_lpSMul_ae η g] with t ht hz hsm
  exact (mul_eq_zero.mp (hsm.symm.trans hz)).resolve_left ht

private lemma smul_mem_hardySubmodule_of_mem {h : LinfT} (hh : h ∈ hardyMultiplierAlgebra)
    {g : L2T} (hg : g ∈ hardySubmodule) : h • g ∈ hardySubmodule := by
  have hcoe : (toeplitz h ⟨g, hg⟩ : L2T) = h • g :=
    (coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hh ⟨g, hg⟩).trans
      (Lp.multiplicationOperator_apply h g)
  exact hcoe ▸ (toeplitz h ⟨g, hg⟩).2

private lemma smul_mem_orthogonal_of_mem_coanalytic {h : LinfT}
    (hh : h ∈ coanalyticMultiplierSubalgebra) {g : L2T} (hg : g ∈ hardySubmoduleᗮ) :
    h • g ∈ hardySubmoduleᗮ := by
  have h0 : dualHankel h = 0 :=
    (dualHankel_eq_zero_iff_star_mem_hardyMultiplierAlgebra h).mpr
      ((mem_coanalyticMultiplierSubalgebra_iff_star h).mp hh)
  have hsplit := coe_dualToeplitz_add_coe_dualHankel h ⟨g, hg⟩
  rw [h0, zero_apply, ZeroMemClass.coe_zero, add_zero] at hsplit
  exact hsplit ▸ (dualToeplitz h ⟨g, hg⟩).2

private lemma ae_ne_zero_of_coanalytic {f : ↥hardySubmoduleᗮ} (hf : f ≠ 0) :
    ∀ᵐ t ∂μT, (f : L2T) t ≠ 0 := by
  have hcf : coanalyticConjFlip f ≠ 0 := fun h0 ↦ hf <| by
    simpa using congrArg coanalyticConjFlipSymm h0
  filter_upwards [HardySpace.ae_ne_zero hcf, coeFn_fourierLp_smul (-1) (star (f : L2T)),
    Lp.coeFn_star (f : L2T)] with t hne hflip hst
  rw [coe_coanalyticConjFlip, hflip, hst, Pi.star_apply] at hne
  exact star_ne_zero.mp (right_ne_zero_of_mul hne)

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] ⇑a := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha, Lp.multiplicationOperator_apply,
    coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]
  filter_upwards [coeFn_lpSMul_ae a (fourierLp (T := 1) 2 0), coeFn_fourierLp (T := 1) 2 0]
    with t ht h0
  rw [ht, h0, fourier_zero, mul_one]

private lemma star_mul_self_of_ae_norm_eq_one {θ : LinfT} (h : ∀ᵐ t ∂μT, ‖θ t‖ = 1) :
    star θ * θ = 1 := Lp.ext <| by
  filter_upwards [h, Lp.coeFn_mul (star θ) θ, Lp.coeFn_star θ, Lp.coeFn_one (E := ℂ) (μ := μT)]
    with t ht hm hst h1
  rw [hm, Pi.mul_apply, hst, Pi.star_apply, h1, Pi.one_apply, RCLike.star_def, Complex.conj_mul',
    ht, Complex.ofReal_one, one_pow]

private lemma l2ConjFlip_add (f g : L2T) :
    l2ConjFlip (f + g) = l2ConjFlip f + l2ConjFlip g := by
  rw [l2ConjFlip_def, l2ConjFlip_def, l2ConjFlip_def, star_add, lpSMul_add]

private lemma l2ConjFlip_lpSMul (a : LinfT) (f : L2T) :
    l2ConjFlip (a • f) = star a • l2ConjFlip f := by
  rw [l2ConjFlip_def, l2ConjFlip_def, star_lpSMul, lpSMul_lpSMul, lpSMul_lpSMul, mul_comm]

private lemma transposedPairedOp_l2ConjFlip (a b : LinfT) (f : L2T) :
    transposedPairedOp (star b) (star a) (l2ConjFlip f) =
      l2ConjFlip (transposedPairedOp a b f) := by
  obtain ⟨hp, _⟩ := starProjection_l2ConjFlip (b • f)
  obtain ⟨_, hq'⟩ := starProjection_l2ConjFlip (a • f)
  rw [transposedPairedOp_apply, transposedPairedOp_apply, l2ConjFlip_add,
    ← l2ConjFlip_lpSMul b f, ← l2ConjFlip_lpSMul a f, hp, hq', add_comm]

private lemma star_ae_ne_zero {a : LinfT} (ha : ∀ᵐ t ∂μT, a t ≠ 0) :
    ∀ᵐ t ∂μT, (star a : LinfT) t ≠ 0 := by
  filter_upwards [ha, Lp.coeFn_star a] with t ht hst
  exact hst ▸ star_ne_zero.mpr ht

private lemma ae_ne_zero_of_smul_eq {x y : LinfT} {u v : L2T}
    (hx : ∀ᵐ t ∂μT, x t ≠ 0) (hv : ∀ᵐ t ∂μT, v t ≠ 0) (heq : y • u = x • v) :
    ∀ᵐ t ∂μT, y t ≠ 0 := by
  have hae : (y • u : L2T) =ᵐ[μT] (x • v : L2T) := by rw [heq]
  filter_upwards [hx, hv, hae, coeFn_lpSMul_ae y u, coeFn_lpSMul_ae x v]
    with t hxt hvt heqt h1 h2
  exact left_ne_zero_of_mul ((h1.symm.trans (heqt.trans h2)).symm ▸ mul_ne_zero hxt hvt)

private lemma smul_eq_iff_ae_div_eq {x y : LinfT} {u v : L2T}
    (hx : ∀ᵐ t ∂μT, x t ≠ 0) (hu : ∀ᵐ t ∂μT, u t ≠ 0) :
    y • u = x • v ↔ ∀ᵐ t ∂μT, y t / x t = v t / u t := by
  constructor
  · intro heq
    have hae : (y • u : L2T) =ᵐ[μT] (x • v : L2T) := by rw [heq]
    filter_upwards [hx, hu, hae, coeFn_lpSMul_ae y u, coeFn_lpSMul_ae x v]
      with t hxt hut heqt h1 h2
    rw [div_eq_div_iff hxt hut, h1.symm.trans (heqt.trans h2), mul_comm]
  · intro hdiv
    apply Lp.ext
    filter_upwards [hx, hu, hdiv, coeFn_lpSMul_ae y u, coeFn_lpSMul_ae x v]
      with t hxt hut hdivt h1 h2
    rw [h1, h2]
    rw [div_eq_div_iff hxt hut] at hdivt
    linear_combination hdivt

private lemma toeplitz_hardyShift_pow_comm {θ : LinfT} (hθ : θ ∈ hardyMultiplierAlgebra)
    (n : ℕ) (f : HardySpace) :
    (hardyShift ^ n) (toeplitz θ f) = toeplitz θ ((hardyShift ^ n) f) := by
  have hn : fourierLp (T := 1) ∞ (n : ℤ) ∈ hardyMultiplierAlgebra :=
    (fourierLp_mem_hardyMultiplierAlgebra_iff n).mpr (Int.natCast_nonneg n)
  rw [hardyShift_pow]
  change (toeplitz (fourierLp (T := 1) ∞ (n : ℤ)) ∘L toeplitz θ) f =
    (toeplitz θ ∘L toeplitz (fourierLp (T := 1) ∞ (n : ℤ))) f
  rw [toeplitz_comp_of_analytic _ _ ((mem_hardyMultiplierAlgebra_iff θ).mp hθ),
    toeplitz_comp_of_analytic _ _ ((mem_hardyMultiplierAlgebra_iff _).mp hn), mul_comm]

private lemma mem_range_algebraMap_of_isInner_of_isOuter {θ : LinfT}
    (h_in : IsInnerMultiplier θ) (h_out : IsOuterMultiplier θ) :
    θ ∈ Set.range (algebraMap ℂ LinfT) := by
  let R : Submodule ℂ HardySpace := LinearMap.range (toeplitz θ).toLinearMap
  have hR_closed : IsClosed (R : Set HardySpace) :=
    isClosed_range_toeplitz_of_isInnerMultiplier h_in
  have hR_top : R = ⊤ := by
    rw [eq_top_iff, ← (isOuterHardy_iff.mp h_out.isOuterHardy).2]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hR_closed
    rintro _ ⟨n, rfl⟩
    exact ⟨(hardyShift ^ n) (hardyBasis 0),
      (toeplitz_hardyShift_pow_comm h_in.mem_hardyMultiplierAlgebra n (hardyBasis 0)).symm⟩
  obtain ⟨g, hg⟩ : hardyBasis 0 ∈ R := hR_top ▸ Submodule.mem_top
  rw [ContinuousLinearMap.coe_coe] at hg
  have hg_coe : θ • (g : L2T) = (hardyBasis 0 : L2T) := by
    have h1 := congrArg (Subtype.val : HardySpace → L2T) hg
    rwa [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra h_in.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_apply] at h1
  have hg_eq : (g : L2T) = star θ • (hardyBasis 0 : L2T) := by
    rw [← hg_coe, lpSMul_lpSMul, star_mul_self_of_ae_norm_eq_one h_in.ae_norm_eq_one, one_lpSMul]
  have hg_ae : (g : L2T) =ᵐ[μT] ⇑(star θ) := by
    rw [hg_eq, coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]
    filter_upwards [coeFn_lpSMul_ae (star θ) (fourierLp (T := 1) 2 0),
      coeFn_fourierLp (T := 1) 2 0] with t hsm h0
    rw [hsm, h0, fourier_zero, mul_one]
  have hst_alg : star θ ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    rw [← fourierCoeff_congr_ae hg_ae]
    exact HardySpace.fourierCoeff_eq_zero g hn
  exact mem_range_algebraMap_of_mem_hardy_of_mem_coanalytic h_in.mem_hardyMultiplierAlgebra
    ((mem_coanalyticMultiplierSubalgebra_iff_star θ).mpr hst_alg)

/-! ### 1. Almost-Everywhere Nonvanishing and Conjugation Symmetry -/

/-- Any nonzero vector in $\ker \Sigma_{a,b}$ is nonzero almost everywhere on $\mathbb{T}$ whenever
$b \ne 0$ almost everywhere. -/
theorem ae_ne_zero_of_mem_ker_transposedPairedOp
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hker : φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap) (hφ : φ ≠ 0) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), φ t ≠ 0 := by
  let g : HardySpace :=
    ⟨b • φ, starProjection_orthogonal_eq_zero_iff.mp (mem_ker_transposedPairedOp_iff.mp hker).2⟩
  have hg_ne : g ≠ 0 := fun h0 ↦
    hφ ((lpSMul_eq_zero_iff_of_ae_ne_zero hb φ).mp (congrArg Subtype.val h0))
  filter_upwards [HardySpace.ae_ne_zero hg_ne, coeFn_lpSMul_ae b φ] with t hne hsm
  exact right_ne_zero_of_mul (hsm ▸ hne)

/-- Specialization of `ae_ne_zero_of_mem_ker_transposedPairedOp` to standing symbol pairs. -/
theorem ae_ne_zero_of_mem_ker_transposedPairedOp_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hker : φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap) (hφ : φ ≠ 0) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), φ t ≠ 0 :=
  ae_ne_zero_of_mem_ker_transposedPairedOp (isStandingPair_iff.mp h).2.1 hker hφ

/-- A nonzero vector $\phi \in \ker \Sigma_{a,b}$ (with $b \ne 0$ almost everywhere) cannot vanish
on any subset $E \subseteq \mathbb{T}$ of positive Haar measure: if $\phi = 0$ almost everywhere on
$E$, then $E$ has Haar measure zero. -/
theorem measure_eq_zero_of_mem_ker_transposedPairedOp
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hker : φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap) (hφ : φ ≠ 0)
    {E : Set UnitAddCircle}
    (hE : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), t ∈ E → φ t = 0) :
    AddCircle.haarAddCircle (T := 1) E = 0 := by
  have hnot : ∀ᵐ t ∂μT, t ∉ E := by
    filter_upwards [ae_ne_zero_of_mem_ker_transposedPairedOp hb hker hφ, hE] with t hne hz htE
    exact hne (hz htE)
  rw [ae_iff] at hnot
  simpa [Classical.not_not] using hnot

/-- Conjugation symmetry for transposed paired kernels: $J f \in \ker \Sigma_{\bar b, \bar a}$ if
and only if $f \in \ker \Sigma_{a,b}$, where $J f = \bar z \bar f$. -/
theorem l2ConjFlip_mem_ker_transposedPairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    l2ConjFlip f ∈ LinearMap.ker (transposedPairedOp (star b) (star a)).toLinearMap ↔
      f ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.coe_coe, transposedPairedOp_l2ConjFlip]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, l2ConjFlip_def, star_zero, lpSMul_zero]⟩
  calc transposedPairedOp a b f
      = l2ConjFlip (l2ConjFlip (transposedPairedOp a b f)) := (l2ConjFlip_involutive _).symm
    _ = l2ConjFlip 0 := by rw [h]
    _ = 0 := by rw [l2ConjFlip_def, star_zero, lpSMul_zero]

private lemma ker_transposedPairedOp_star_ne_bot_iff (a b : LinfT) :
    LinearMap.ker (transposedPairedOp (star b) (star a)).toLinearMap ≠ ⊥ ↔
      LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥ := by
  have haux : ∀ x y : LinfT, LinearMap.ker (transposedPairedOp x y).toLinearMap ≠ ⊥ →
      LinearMap.ker (transposedPairedOp (star y) (star x)).toLinearMap ≠ ⊥ := by
    intro x y h
    obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hmem := (l2ConjFlip_mem_ker_transposedPairedOp_iff x y φ).mpr hφ_ker
    have hne : l2ConjFlip φ ≠ 0 := fun h0 ↦ hφ_ne <| by
      rw [← l2ConjFlip_involutive φ, h0, l2ConjFlip_def, star_zero, lpSMul_zero]
    exact fun hbot ↦ hne ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
  exact ⟨fun h ↦ by simpa [star_star] using haux (star b) (star a) h, haux a b⟩

private lemma ker_transposedPairedOp_star_eq_iff (a b a' b' : LinfT) :
    LinearMap.ker (transposedPairedOp (star b) (star a)).toLinearMap =
        LinearMap.ker (transposedPairedOp (star b') (star a')).toLinearMap ↔
      LinearMap.ker (transposedPairedOp a b).toLinearMap =
        LinearMap.ker (transposedPairedOp a' b').toLinearMap := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩ <;> ext f
  · rw [← l2ConjFlip_mem_ker_transposedPairedOp_iff a b f,
      ← l2ConjFlip_mem_ker_transposedPairedOp_iff a' b' f, heq]
  · have h1 := l2ConjFlip_mem_ker_transposedPairedOp_iff (star b) (star a) f
    have h2 := l2ConjFlip_mem_ker_transposedPairedOp_iff (star b') (star a') f
    simp only [star_star] at h1 h2
    rw [← h1, ← h2, heq]

/-! ### 2. Classification of Kernel Inclusion, Equality, and Multiplier Perturbations -/

private lemma smul_mem_hardy_of_outer_ratio {b b' : LinfT} {ψ_p ψ_p' : HardySpace}
    (hψ_p : IsOuterHardy ψ_p) (hb_eq : b' • (ψ_p : L2T) = b • (ψ_p' : L2T))
    {φ : L2T} (hbφ : b • φ ∈ hardySubmodule) : b' • φ ∈ hardySubmodule := by
  let φ_p : HardySpace := ⟨b • φ, hbφ⟩
  refine mem_hardySubmodule_of_isOuterHardy_mul_mem hψ_p fun n hn ↦ ?_
  have hae : (fun t : UnitAddCircle ↦ (ψ_p : L2T) t * (b' • φ : L2T) t) =ᵐ[μT]
      fun t ↦ (ψ_p' : L2T) t * (φ_p : L2T) t := by
    have heq_ae : (b' • (ψ_p : L2T) : L2T) =ᵐ[μT] (b • (ψ_p' : L2T) : L2T) := by rw [hb_eq]
    filter_upwards [heq_ae, coeFn_lpSMul_ae b' (ψ_p : L2T), coeFn_lpSMul_ae b (ψ_p' : L2T),
      coeFn_lpSMul_ae b' φ, coeFn_lpSMul_ae b φ] with t heq hs1 hs2 hs3 hs4
    change (ψ_p : L2T) t * (b' • φ : L2T) t = (ψ_p' : L2T) t * (b • φ : L2T) t
    have hm := hs1.symm.trans (heq.trans hs2)
    rw [hs3, hs4]
    linear_combination φ t * hm
  rw [fourierCoeff_congr_ae hae]
  exact MeasureTheory.MemLp.fourierCoeff_mul_eq_zero_of_lt_add
    (Lp.memLp (ψ_p' : L2T)) (Lp.memLp (φ_p : L2T)) (a := 0) (b := 0)
    (fun m hm ↦ HardySpace.fourierCoeff_eq_zero ψ_p' hm)
    (fun m hm ↦ HardySpace.fourierCoeff_eq_zero φ_p hm) hn

/-- Inclusion characterization for nontrivial transposed paired kernels: when $a, b \ne 0$ almost
everywhere and $\ker \Sigma_{a,b} \ne \{0\}$,
$\ker \Sigma_{a,b} \le \ker \Sigma_{\tilde a,\tilde b}$ if and only if
$\tilde a \psi_- = a \tilde\psi_-$ for some $\psi_-, \tilde\psi_- \in H^2_-$ with $\psi_-$
coanalytic outer and $\tilde b \psi_+ = b \tilde\psi_+$ for some $\psi_+, \tilde\psi_+ \in H^2_+$
with $\psi_+$ outer. -/
theorem ker_transposedPairedOp_le_iff
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤
        LinearMap.ker (transposedPairedOp a' b').toLinearMap ↔
      (∃ ψ_m ψ_m' : ↥hardySubmoduleᗮ, IsCoanalyticOuterHardy ψ_m ∧
        a' • (ψ_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
          a • (ψ_m' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∧
      (∃ ψ_p ψ_p' : HardySpace, IsOuterHardy ψ_p ∧
        b' • (ψ_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
          b • (ψ_p' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  constructor
  · intro hle
    obtain ⟨φ₁, hφ₁_ker, ψ_m, hψ_m, ha_φ₁⟩ :=
      exists_coanalyticOuter_of_ker_transposedPairedOp_ne_bot ha hker
    obtain ⟨φ₂, hφ₂_ker, ψ_p, hψ_p, hb_φ₂⟩ :=
      exists_outer_of_ker_transposedPairedOp_ne_bot hb hker
    have h1 := mem_ker_transposedPairedOp_iff.mp (hle hφ₁_ker)
    have h2 := mem_ker_transposedPairedOp_iff.mp (hle hφ₂_ker)
    refine ⟨⟨ψ_m, ⟨a' • φ₁, starProjection_eq_zero_iff.mp h1.1⟩, hψ_m, ?_⟩,
      ⟨ψ_p, ⟨b' • φ₂, starProjection_orthogonal_eq_zero_iff.mp h2.2⟩, hψ_p, ?_⟩⟩
    · rw [← ha_φ₁, lpSMul_lpSMul, mul_comm a' a, ← lpSMul_lpSMul]
    · rw [← hb_φ₂, lpSMul_lpSMul, mul_comm b' b, ← lpSMul_lpSMul]
  · rintro ⟨⟨ψ_m, ψ_m', hψ_m, ha_eq⟩, ⟨ψ_p, ψ_p', hψ_p, hb_eq⟩⟩ φ hφ
    obtain ⟨hφ_a, hφ_b⟩ := mem_ker_transposedPairedOp_iff.mp hφ
    have hb'_mem := smul_mem_hardy_of_outer_ratio hψ_p hb_eq
      (starProjection_orthogonal_eq_zero_iff.mp hφ_b)
    have ha_star : star a' • (coanalyticConjFlip ψ_m : L2T) =
        star a • (coanalyticConjFlip ψ_m' : L2T) := by
      have hflip := congrArg l2ConjFlip ha_eq
      rw [l2ConjFlip_lpSMul, l2ConjFlip_lpSMul, l2ConjFlip_def, l2ConjFlip_def,
        ← coe_coanalyticConjFlip, ← coe_coanalyticConjFlip] at hflip
      exact hflip
    have haφ_flip : star a • l2ConjFlip φ ∈ hardySubmodule := by
      rw [← l2ConjFlip_lpSMul, l2ConjFlip_def,
        ← coe_coanalyticConjFlip ⟨a • φ, starProjection_eq_zero_iff.mp hφ_a⟩]
      exact (coanalyticConjFlip _).2
    have ha'_flip := smul_mem_hardy_of_outer_ratio (isCoanalyticOuterHardy_iff.mp hψ_m)
      ha_star haφ_flip
    have ha'_mem : a' • φ ∈ hardySubmoduleᗮ := by
      rw [← starProjection_eq_zero_iff, ← l2ConjFlip_involutive (hardySubmodule.starProjection _),
        ← (starProjection_l2ConjFlip (a' • φ)).2, l2ConjFlip_lpSMul,
        starProjection_orthogonal_eq_zero_iff.mpr ha'_flip, l2ConjFlip_def, star_zero, lpSMul_zero]
    exact mem_ker_transposedPairedOp_iff.mpr
      ⟨starProjection_eq_zero_iff.mpr ha'_mem, starProjection_orthogonal_eq_zero_iff.mpr hb'_mem⟩

/-- Pointwise quotient form of `ker_transposedPairedOp_le_iff`: $\ker \Sigma_{a,b} \le
\ker \Sigma_{\tilde a,\tilde b}$ iff $\tilde a / a = \tilde\psi_- / \psi_-$ and
$\tilde b / b = \tilde\psi_+ / \psi_+$ almost everywhere with $\psi_- \in H^2_-$ coanalytic outer
and $\psi_+ \in H^2_+$ outer. -/
theorem ker_transposedPairedOp_le_iff_div
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤
        LinearMap.ker (transposedPairedOp a' b').toLinearMap ↔
      (∃ ψ_m ψ_m' : ↥hardySubmoduleᗮ, IsCoanalyticOuterHardy ψ_m ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          a' t / a t = (ψ_m' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
            (ψ_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ∧
      (∃ ψ_p ψ_p' : HardySpace, IsOuterHardy ψ_p ∧
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          b' t / b t = (ψ_p' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
            (ψ_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) := by
  rw [ker_transposedPairedOp_le_iff ha hb hker]
  exact and_congr
    (exists₂_congr fun ψ_m ψ_m' ↦ and_congr_right fun hψ_m ↦
      smul_eq_iff_ae_div_eq ha (ae_ne_zero_of_coanalytic hψ_m.ne_zero))
    (exists₂_congr fun ψ_p ψ_p' ↦ and_congr_right fun hψ_p ↦
      smul_eq_iff_ae_div_eq hb (HardySpace.ae_ne_zero hψ_p.ne_zero))

/-- Specialization of `ker_transposedPairedOp_le_iff` to standing symbol pairs. -/
theorem ker_transposedPairedOp_le_iff_of_isStandingPair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤
        LinearMap.ker (transposedPairedOp a' b').toLinearMap ↔
      (∃ ψ_m ψ_m' : ↥hardySubmoduleᗮ, IsCoanalyticOuterHardy ψ_m ∧
        a' • (ψ_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
          a • (ψ_m' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∧
      (∃ ψ_p ψ_p' : HardySpace, IsOuterHardy ψ_p ∧
        b' • (ψ_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
          b • (ψ_p' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :=
  ker_transposedPairedOp_le_iff (isStandingPair_iff.mp h).1 (isStandingPair_iff.mp h).2.1 hker

private lemma ker_transposedPairedOp_eq_ne_zero_right
    {a b a' : LinfT} (hb : ∀ᵐ t ∂μT, b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≠
      LinearMap.ker (transposedPairedOp a' 0).toLinearMap := by
  intro heq
  obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have ha'φ : a' • φ ∈ hardySubmoduleᗮ :=
    starProjection_eq_zero_iff.mp (mem_ker_transposedPairedOp_iff.mp (heq ▸ hφ_ker)).1
  have hbφ_mem : b • φ ∈ hardySubmodule :=
    starProjection_orthogonal_eq_zero_iff.mp (mem_ker_transposedPairedOp_iff.mp hφ_ker).2
  have hshift : ∀ n : ℕ, fourierLp (T := 1) ∞ (-(n : ℤ)) • (b • φ) ∈ hardySubmodule := by
    intro n
    have hcoan : fourierLp (T := 1) ∞ (-(n : ℤ)) ∈ coanalyticMultiplierSubalgebra :=
      (fourierLp_mem_coanalyticMultiplierSubalgebra_iff (-(n : ℤ))).mpr (by omega)
    let φn : L2T := fourierLp (T := 1) ∞ (-(n : ℤ)) • φ
    have hφn_ker' : φn ∈ LinearMap.ker (transposedPairedOp a' 0).toLinearMap := by
      refine mem_ker_transposedPairedOp_iff.mpr ⟨starProjection_eq_zero_iff.mpr ?_, ?_⟩
      · change a' • (fourierLp (T := 1) ∞ (-(n : ℤ)) • φ) ∈ hardySubmoduleᗮ
        rw [lpSMul_lpSMul, mul_comm a', ← lpSMul_lpSMul]
        exact smul_mem_orthogonal_of_mem_coanalytic hcoan ha'φ
      · rw [zero_lpSMul, map_zero]
    have hbφn := starProjection_orthogonal_eq_zero_iff.mp
      (mem_ker_transposedPairedOp_iff.mp (heq.symm ▸ hφn_ker')).2
    change b • (fourierLp (T := 1) ∞ (-(n : ℤ)) • φ) ∈ hardySubmodule at hbφn
    rwa [lpSMul_lpSMul, mul_comm b, ← lpSMul_lpSMul] at hbφn
  have hfc_zero : ∀ k : ℤ, fourierCoeff (b • φ : L2T) k = 0 := by
    intro k
    rcases lt_or_ge k 0 with hk | hk
    · exact (mem_hardySubmodule_iff (b • φ)).mp hbφ_mem k hk
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      have hm := (mem_hardySubmodule_iff _).mp (hshift (n + 1)) (-1) (by omega)
      rw [fourierCoeff_fourierLp_smul] at hm
      have hidx : (-1 : ℤ) - -((n + 1 : ℕ) : ℤ) = (n : ℤ) := by push_cast; ring
      rwa [hidx] at hm
  have hbφ_zero : b • φ = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr
    (((Lp.memLp (b • φ)).integrable one_le_two).ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc_zero)
  exact hφ_ne ((lpSMul_eq_zero_iff_of_ae_ne_zero hb φ).mp hbφ_zero)

private lemma isOuterHardy_right_of_ker_transposedPairedOp_eq
    {a b a' b' : LinfT} (ha : ∀ᵐ t ∂μT, a t ≠ 0) (hb : ∀ᵐ t ∂μT, b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥)
    (heq : LinearMap.ker (transposedPairedOp a b).toLinearMap =
      LinearMap.ker (transposedPairedOp a' b').toLinearMap) :
    ∃ ψ_p ψ_p' : HardySpace, IsOuterHardy ψ_p ∧ IsOuterHardy ψ_p' ∧
      b' • (ψ_p : L2T) = b • (ψ_p' : L2T) := by
  obtain ⟨_, ⟨ψ_p, ψ_p', hψ_p, hb_eq⟩⟩ := (ker_transposedPairedOp_le_iff ha hb hker).mp heq.le
  have hψ_p'_ne : ψ_p' ≠ 0 := by
    intro h0
    have hb'0_smul : b' • (ψ_p : L2T) = 0 := by rw [hb_eq, h0]; exact lpSMul_zero b
    have hb'0 : b' = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr <| by
      have hz_ae : (b' • (ψ_p : L2T) : L2T) =ᵐ[μT] 0 := hb'0_smul ▸ Lp.coeFn_zero ℂ 2 μT
      filter_upwards [HardySpace.ae_ne_zero hψ_p.ne_zero, hz_ae,
        coeFn_lpSMul_ae b' (ψ_p : L2T)] with t hpt hzt hsm
      exact (mul_eq_zero.mp (hsm.symm.trans hzt)).resolve_right hpt
    exact ker_transposedPairedOp_eq_ne_zero_right hb hker (hb'0 ▸ heq)
  have hb'_ae : ∀ᵐ t ∂μT, b' t ≠ 0 :=
    ae_ne_zero_of_smul_eq hb (HardySpace.ae_ne_zero hψ_p'_ne) hb_eq
  obtain ⟨φ₂, hφ₂_ker', η_p, hη_p, hb'_φ₂⟩ :=
    exists_outer_of_ker_transposedPairedOp_ne_bot hb'_ae (heq ▸ hker)
  have hφ₂_ker : φ₂ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap := heq.symm ▸ hφ₂_ker'
  let χ_p : HardySpace :=
    ⟨b • φ₂, starProjection_orthogonal_eq_zero_iff.mp (mem_ker_transposedPairedOp_iff.mp hφ₂_ker).2⟩
  have hφ₂_ne : φ₂ ≠ 0 := fun h0 ↦ hη_p.ne_zero <| Subtype.ext <| by
    rw [← hb'_φ₂, h0, lpSMul_zero]; rfl
  have hχ_ne : χ_p ≠ 0 := fun h0 ↦
    hφ₂_ne ((lpSMul_eq_zero_iff_of_ae_ne_zero hb φ₂).mp (congrArg Subtype.val h0))
  obtain ⟨I₁, O₁, hI₁, hO₁, hfac₁⟩ := exists_inner_outer_factorization hχ_ne
  obtain ⟨I₂, O₂, hI₂, hO₂, hfac₂⟩ := exists_inner_outer_factorization hψ_p'_ne
  have hχ_coe : (χ_p : L2T) = I₁ • (O₁ : L2T) := by
    rw [hfac₁, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI₁.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_apply]
  have hψ'_coe : (ψ_p' : L2T) = I₂ • (O₂ : L2T) := by
    rw [hfac₂, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hI₂.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_apply]
  obtain ⟨u₁, v₁, hu₁, hv₁, _, hm_η⟩ := exists_outerMultiplier_quotient_of_isOuterHardy hη_p
  obtain ⟨u₂, v₂, hu₂, hv₂, _, hm_ψ⟩ := exists_outerMultiplier_quotient_of_isOuterHardy hψ_p
  obtain ⟨x₁, y₁, hx₁, hy₁, _, hm_O₁⟩ := exists_outerMultiplier_quotient_of_isOuterHardy hO₁
  obtain ⟨x₂, y₂, hx₂, hy₂, _, hm_O₂⟩ := exists_outerMultiplier_quotient_of_isOuterHardy hO₂
  have hcross_ae : ∀ᵐ t ∂μT,
      (η_p : L2T) t * (ψ_p : L2T) t = (χ_p : L2T) t * (ψ_p' : L2T) t := by
    have hb_eq_ae : (b' • (ψ_p : L2T) : L2T) =ᵐ[μT] (b • (ψ_p' : L2T) : L2T) := by rw [hb_eq]
    have hb'φ_ae : (b' • φ₂ : L2T) =ᵐ[μT] (η_p : L2T) := by rw [hb'_φ₂]
    filter_upwards [hb_eq_ae, hb'φ_ae, coeFn_lpSMul_ae b' (ψ_p : L2T),
      coeFn_lpSMul_ae b (ψ_p' : L2T), coeFn_lpSMul_ae b' φ₂, coeFn_lpSMul_ae b φ₂]
      with t heqt hηt hs1 hs2 hs3 hs4
    change (η_p : L2T) t * (ψ_p : L2T) t = (b • φ₂ : L2T) t * (ψ_p' : L2T) t
    have hm := hs1.symm.trans (heqt.trans hs2)
    rw [← hηt, hs3, hs4]
    linear_combination φ₂ t * hm
  have hlinf_eq : v₁ * v₂ * x₁ * x₂ = I₂ * (I₁ * y₁ * y₂ * u₁ * u₂) := Lp.ext <| by
    have hχ_ae : (χ_p : L2T) =ᵐ[μT] ⇑(I₁ • (O₁ : L2T)) := by rw [hχ_coe]
    have hψ'_ae : (ψ_p' : L2T) =ᵐ[μT] ⇑(I₂ • (O₂ : L2T)) := by rw [hψ'_coe]
    filter_upwards [hcross_ae, hχ_ae, hψ'_ae, coeFn_lpSMul_ae I₁ (O₁ : L2T),
      coeFn_lpSMul_ae I₂ (O₂ : L2T), hm_η, hm_ψ, hm_O₁, hm_O₂,
      Lp.coeFn_mul (v₁ * v₂ * x₁) x₂, Lp.coeFn_mul (v₁ * v₂) x₁, Lp.coeFn_mul v₁ v₂,
      Lp.coeFn_mul I₂ (I₁ * y₁ * y₂ * u₁ * u₂), Lp.coeFn_mul (I₁ * y₁ * y₂ * u₁) u₂,
      Lp.coeFn_mul (I₁ * y₁ * y₂) u₁, Lp.coeFn_mul (I₁ * y₁) y₂, Lp.coeFn_mul I₁ y₁]
      with t hcr hχt hψ't hI1s hI2s hm1 hm2 hm3 hm4 hl1 hl2 hl3 hr1 hr2 hr3 hr4 hr5
    simp only [hl1, hl2, hl3, hr1, hr2, hr3, hr4, hr5, Pi.mul_apply]
    rw [hχt, hψ't, hI1s, hI2s] at hcr
    rw [← hm1, ← hm2, ← hm3, ← hm4]
    linear_combination u₁ t * u₂ t * x₁ t * x₂ t * hcr
  have h_lhs_out : IsOuterMultiplier (v₁ * v₂ * x₁ * x₂) := ((hv₁.mul hv₂).mul hx₁).mul hx₂
  have h_rhs_alg : I₁ * y₁ * y₂ * u₁ * u₂ ∈ hardyMultiplierAlgebra :=
    mul_mem (mul_mem (mul_mem (mul_mem hI₁.mem_hardyMultiplierAlgebra
      hy₁.mem_hardyMultiplierAlgebra) hy₂.mem_hardyMultiplierAlgebra)
      hu₁.mem_hardyMultiplierAlgebra) hu₂.mem_hardyMultiplierAlgebra
  have hI₂_out : IsOuterMultiplier I₂ := by
    rw [hlinf_eq] at h_lhs_out
    exact ((isOuterMultiplier_mul_iff hI₂.mem_hardyMultiplierAlgebra h_rhs_alg).mp h_lhs_out).1
  exact ⟨ψ_p, ψ_p', hψ_p, hfac₂ ▸ isOuterHardy_toeplitz_of_isOuterMultiplier hI₂_out hO₂, hb_eq⟩

/-- Equality characterization for nontrivial transposed paired kernels: when $a, b \ne 0$ almost
everywhere and $\ker \Sigma_{a,b} \ne \{0\}$, $\ker \Sigma_{a,b} = \ker \Sigma_{\tilde a,\tilde b}$
if and only if $\tilde a \psi_- = a \tilde\psi_-$ for coanalytic outer
$\psi_-, \tilde\psi_- \in H^2_-$ and $\tilde b \psi_+ = b \tilde\psi_+$ for outer
$\psi_+, \tilde\psi_+ \in H^2_+$. -/
theorem ker_transposedPairedOp_eq_iff
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap =
        LinearMap.ker (transposedPairedOp a' b').toLinearMap ↔
      (∃ ψ_m ψ_m' : ↥hardySubmoduleᗮ,
        IsCoanalyticOuterHardy ψ_m ∧ IsCoanalyticOuterHardy ψ_m' ∧
          a' • (ψ_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
            a • (ψ_m' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∧
      (∃ ψ_p ψ_p' : HardySpace,
        IsOuterHardy ψ_p ∧ IsOuterHardy ψ_p' ∧
          b' • (ψ_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
            b • (ψ_p' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) := by
  constructor
  · intro heq
    obtain ⟨ξ_p, ξ_p', hξ_p, hξ_p', ha_star_eq⟩ :=
      isOuterHardy_right_of_ker_transposedPairedOp_eq (star_ae_ne_zero hb) (star_ae_ne_zero ha)
        ((ker_transposedPairedOp_star_ne_bot_iff a b).mpr hker)
        ((ker_transposedPairedOp_star_eq_iff a b a' b').mpr heq)
    let ψ_m : ↥hardySubmoduleᗮ := coanalyticConjFlipSymm ξ_p
    let ψ_m' : ↥hardySubmoduleᗮ := coanalyticConjFlipSymm ξ_p'
    have hψ_m : IsCoanalyticOuterHardy ψ_m := by
      rw [isCoanalyticOuterHardy_iff, coanalyticConjFlip_coanalyticConjFlipSymm]; exact hξ_p
    have hψ_m' : IsCoanalyticOuterHardy ψ_m' := by
      rw [isCoanalyticOuterHardy_iff, coanalyticConjFlip_coanalyticConjFlipSymm]; exact hξ_p'
    have ha_eq : a' • (ψ_m : L2T) = a • (ψ_m' : L2T) := by
      have hflip := congrArg l2ConjFlip ha_star_eq
      rw [l2ConjFlip_lpSMul, l2ConjFlip_lpSMul, star_star, star_star, l2ConjFlip_def,
        l2ConjFlip_def, ← coe_coanalyticConjFlipSymm, ← coe_coanalyticConjFlipSymm] at hflip
      exact hflip
    exact ⟨⟨ψ_m, ψ_m', hψ_m, hψ_m', ha_eq⟩,
      isOuterHardy_right_of_ker_transposedPairedOp_eq ha hb hker heq⟩
  · rintro ⟨⟨ψ_m, ψ_m', hψ_m, hψ_m', ha_eq⟩, ⟨ψ_p, ψ_p', hψ_p, hψ_p', hb_eq⟩⟩
    have hle1 := (ker_transposedPairedOp_le_iff ha hb hker).mpr
      ⟨⟨ψ_m, ψ_m', hψ_m, ha_eq⟩, ⟨ψ_p, ψ_p', hψ_p, hb_eq⟩⟩
    have ha'_ae := ae_ne_zero_of_smul_eq ha (ae_ne_zero_of_coanalytic hψ_m'.ne_zero) ha_eq
    have hb'_ae := ae_ne_zero_of_smul_eq hb (HardySpace.ae_ne_zero hψ_p'.ne_zero) hb_eq
    have hker' : LinearMap.ker (transposedPairedOp a' b').toLinearMap ≠ ⊥ := fun hbot ↦
      hker (le_bot_iff.mp (hbot ▸ hle1))
    exact le_antisymm hle1 ((ker_transposedPairedOp_le_iff ha'_ae hb'_ae hker').mpr
      ⟨⟨ψ_m', ψ_m, hψ_m', ha_eq.symm⟩, ⟨ψ_p', ψ_p, hψ_p', hb_eq.symm⟩⟩)

/-- Pointwise quotient form of `ker_transposedPairedOp_eq_iff`: $\ker \Sigma_{a,b} =
\ker \Sigma_{\tilde a,\tilde b}$ iff $\tilde a / a = \tilde\psi_- / \psi_-$ and
$\tilde b / b = \tilde\psi_+ / \psi_+$ almost everywhere with $\psi_-, \tilde\psi_- \in H^2_-$
coanalytic outer and $\psi_+, \tilde\psi_+ \in H^2_+$ outer. -/
theorem ker_transposedPairedOp_eq_iff_div
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap =
        LinearMap.ker (transposedPairedOp a' b').toLinearMap ↔
      (∃ ψ_m ψ_m' : ↥hardySubmoduleᗮ,
        IsCoanalyticOuterHardy ψ_m ∧ IsCoanalyticOuterHardy ψ_m' ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            a' t / a t = (ψ_m' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
              (ψ_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ∧
      (∃ ψ_p ψ_p' : HardySpace,
        IsOuterHardy ψ_p ∧ IsOuterHardy ψ_p' ∧
          ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            b' t / b t = (ψ_p' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t /
              (ψ_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) := by
  rw [ker_transposedPairedOp_eq_iff ha hb hker]
  exact and_congr
    (exists₂_congr fun ψ_m ψ_m' ↦ and_congr_right fun hψ_m ↦ and_congr_right fun _ ↦
      smul_eq_iff_ae_div_eq ha (ae_ne_zero_of_coanalytic hψ_m.ne_zero))
    (exists₂_congr fun ψ_p ψ_p' ↦ and_congr_right fun hψ_p ↦ and_congr_right fun _ ↦
      smul_eq_iff_ae_div_eq hb (HardySpace.ae_ne_zero hψ_p.ne_zero))

/-- Specialization of `ker_transposedPairedOp_eq_iff` to standing symbol pairs. -/
theorem ker_transposedPairedOp_eq_iff_of_isStandingPair
    {a b a' b' : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap =
        LinearMap.ker (transposedPairedOp a' b').toLinearMap ↔
      (∃ ψ_m ψ_m' : ↥hardySubmoduleᗮ,
        IsCoanalyticOuterHardy ψ_m ∧ IsCoanalyticOuterHardy ψ_m' ∧
          a' • (ψ_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
            a • (ψ_m' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∧
      (∃ ψ_p ψ_p' : HardySpace,
        IsOuterHardy ψ_p ∧ IsOuterHardy ψ_p' ∧
          b' • (ψ_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
            b • (ψ_p' : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :=
  ker_transposedPairedOp_eq_iff (isStandingPair_iff.mp h).1 (isStandingPair_iff.mp h).2.1 hker

/-- For a nonzero analytic multiplier $h_+ \in H^\infty(\mathbb{T}) \setminus \{0\}$, $h_+$ fails
to be an outer multiplier if and only if $h_+ = \theta O$ for an inner multiplier $\theta$ not
in the scalar constants $\mathbb{C} \cdot 1$ and an outer multiplier $O$. -/
theorem not_isOuterMultiplier_iff_exists_nonconstant_inner_mul
    {h_p : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh_p : h_p ∈ hardyMultiplierAlgebra) (hne : h_p ≠ 0) :
    ¬ IsOuterMultiplier h_p ↔
      ∃ θ O : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsInnerMultiplier θ ∧ IsOuterMultiplier O ∧
          θ ∉ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) ∧
          h_p = θ * O := by
  constructor
  · intro hnot
    let f : HardySpace := toeplitz h_p (hardyBasis 0)
    have hf_ne : f ≠ 0 := fun hf0 ↦ hne <| Lp.eq_zero_iff_ae_eq_zero.mpr <| by
      have hf0_ae : (f : L2T) =ᵐ[μT] 0 := hf0 ▸ Lp.coeFn_zero ℂ 2 μT
      filter_upwards [coe_toeplitz_hardyBasis_zero_ae hh_p, hf0_ae] with t h1 h2
      exact h1.symm.trans h2
    obtain ⟨θ, g, hθ, hg, hfac⟩ := exists_inner_outer_factorization hf_ne
    have hf_coe : (f : L2T) = θ • (g : L2T) := by
      rw [hfac, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
        Lp.multiplicationOperator_apply]
    have hunit : star θ * θ = 1 := star_mul_self_of_ae_norm_eq_one hθ.ae_norm_eq_one
    have hg_eq : (g : L2T) = star θ • (f : L2T) := by
      rw [hf_coe, lpSMul_lpSMul, hunit, one_lpSMul]
    let O : LinfT := star θ * h_p
    have hg_ae : (g : L2T) =ᵐ[μT] ⇑O := by
      filter_upwards [coeFn_lpSMul_ae (star θ) (f : L2T), coe_toeplitz_hardyBasis_zero_ae hh_p,
        Lp.coeFn_mul (star θ) h_p] with t hsm hft hm
      rw [hg_eq, hsm, hft, hm, Pi.mul_apply]
    have hO_alg : O ∈ hardyMultiplierAlgebra := by
      rw [mem_hardyMultiplierAlgebra_iff]
      intro n hn
      rw [← fourierCoeff_congr_ae hg_ae]
      exact HardySpace.fourierCoeff_eq_zero g hn
    have hO_out : IsOuterMultiplier O := isOuterMultiplier_iff.mpr ⟨hO_alg, by
      have htoe : toeplitz O (hardyBasis 0) = g := Subtype.ext <| Lp.ext <| by
        filter_upwards [coe_toeplitz_hardyBasis_zero_ae hO_alg, hg_ae] with t h1 h2
        exact h1.trans h2.symm
      rwa [htoe]⟩
    have hh_fac : h_p = θ * O := by
      dsimp only [O]
      rw [← mul_assoc, mul_comm θ (star θ), hunit, one_mul]
    have hθ_nc : θ ∉ Set.range (algebraMap ℂ LinfT) := by
      rintro ⟨c, hc⟩
      have hc_ne : c ≠ 0 := by
        rintro rfl
        rw [map_zero] at hc
        exact not_isInnerMultiplier_zero (hc ▸ hθ)
      apply hnot
      rw [hh_fac, ← hc, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact hO_out.smul hc_ne
    exact ⟨θ, O, hθ, hO_out, hθ_nc, hh_fac⟩
  · rintro ⟨θ, O, hθ, hO, hθ_nc, rfl⟩ hout
    have hθ_out := ((isOuterMultiplier_mul_iff hθ.mem_hardyMultiplierAlgebra
      hO.mem_hardyMultiplierAlgebra).mp hout).1
    exact hθ_nc (mem_range_algebraMap_of_isInner_of_isOuter hθ hθ_out)

/-- Monotonicity of transposed paired kernels under coanalytic and analytic multipliers: for
$h_- \in \overline{H^\infty(\mathbb{T})}$ and $h_+ \in H^\infty(\mathbb{T})$,
$\ker \Sigma_{a,b} \le \ker \Sigma_{a h_-, b h_+}$. -/
theorem ker_transposedPairedOp_mul_le
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {h_m h_p : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh_m : h_m ∈ coanalyticMultiplierSubalgebra) (hh_p : h_p ∈ hardyMultiplierAlgebra) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤
      LinearMap.ker (transposedPairedOp (a * h_m) (b * h_p)).toLinearMap := by
  intro φ hφ
  obtain ⟨haφ, hbφ⟩ := mem_ker_transposedPairedOp_iff.mp hφ
  refine mem_ker_transposedPairedOp_iff.mpr
    ⟨starProjection_eq_zero_iff.mpr ?_, starProjection_orthogonal_eq_zero_iff.mpr ?_⟩
  · rw [mul_comm a h_m, ← lpSMul_lpSMul]
    exact smul_mem_orthogonal_of_mem_coanalytic hh_m (starProjection_eq_zero_iff.mp haφ)
  · rw [mul_comm b h_p, ← lpSMul_lpSMul]
    exact smul_mem_hardySubmodule_of_mem hh_p (starProjection_orthogonal_eq_zero_iff.mp hbφ)

/-- Invariance of transposed paired kernels under outer multipliers: if $h_-$ is a coanalytic
outer multiplier and $h_+$ is an outer multiplier, then
$\ker \Sigma_{a,b} = \ker \Sigma_{a h_-, b h_+}$. -/
theorem ker_transposedPairedOp_mul_eq_of_outer
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {h_m h_p : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh_m : IsCoanalyticOuterMultiplier h_m) (hh_p : IsOuterMultiplier h_p) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap =
      LinearMap.ker (transposedPairedOp (a * h_m) (b * h_p)).toLinearMap := by
  refine le_antisymm (ker_transposedPairedOp_mul_le a b hh_m.mem_coanalyticMultiplierSubalgebra
    hh_p.mem_hardyMultiplierAlgebra) fun φ hφ ↦ ?_
  obtain ⟨haφ, hbφ⟩ := mem_ker_transposedPairedOp_iff.mp hφ
  rw [mul_comm a h_m, ← lpSMul_lpSMul] at haφ
  rw [mul_comm b h_p, ← lpSMul_lpSMul] at hbφ
  exact mem_ker_transposedPairedOp_iff.mpr
    ⟨starProjection_eq_zero_iff.mpr
      (mem_hardySubmodule_orthogonal_of_isCoanalyticOuterMultiplier_smul_mem hh_m
        (starProjection_eq_zero_iff.mp haφ)),
     starProjection_orthogonal_eq_zero_iff.mpr
      (mem_hardySubmodule_of_isOuterMultiplier_smul_mem hh_p
        (starProjection_orthogonal_eq_zero_iff.mp hbφ))⟩

/-- Strict kernel enlargement when $h_- \in \overline{H^\infty(\mathbb{T})}$ fails to be coanalytic
outer or $h_+ \in H^\infty(\mathbb{T})$ fails to be outer (assuming $a, b \ne 0$ almost everywhere
and $\ker \Sigma_{a,b} \ne \{0\}$): $\ker \Sigma_{a,b} < \ker \Sigma_{a h_-, b h_+}$. -/
theorem ker_transposedPairedOp_mul_lt_of_not_outer
    {a b h_m h_p : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥)
    (hh_m : h_m ∈ coanalyticMultiplierSubalgebra) (hh_p : h_p ∈ hardyMultiplierAlgebra)
    (hnot : ¬ IsCoanalyticOuterMultiplier h_m ∨ ¬ IsOuterMultiplier h_p) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap <
      LinearMap.ker (transposedPairedOp (a * h_m) (b * h_p)).toLinearMap := by
  refine lt_of_le_of_ne (ker_transposedPairedOp_mul_le a b hh_m hh_p) fun heq ↦ ?_
  obtain ⟨⟨ψ_m, ψ_m', _, hψ_m', ha_eq⟩, ⟨ψ_p, ψ_p', _, hψ_p', hb_eq⟩⟩ :=
    (ker_transposedPairedOp_eq_iff ha hb hker).mp heq
  have h_p_out : IsOuterMultiplier h_p := by
    have hsub : b • (h_p • (ψ_p : L2T) - (ψ_p' : L2T)) = 0 := by
      rw [lpSMul_sub, lpSMul_lpSMul, hb_eq, sub_self]
    have htoe : toeplitz h_p ψ_p = ψ_p' := Subtype.ext <| by
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hh_p, Lp.multiplicationOperator_apply]
      exact sub_eq_zero.mp ((lpSMul_eq_zero_iff_of_ae_ne_zero hb _).mp hsub)
    exact isOuterMultiplier_of_toeplitz_eq_outer hh_p (htoe.symm ▸ hψ_p')
  have h_m_out : IsCoanalyticOuterMultiplier h_m := by
    rw [isCoanalyticOuterMultiplier_iff]
    have hst_alg := (mem_coanalyticMultiplierSubalgebra_iff_star h_m).mp hh_m
    have hsub : a • (h_m • (ψ_m : L2T) - (ψ_m' : L2T)) = 0 := by
      rw [lpSMul_sub, lpSMul_lpSMul, ha_eq, sub_self]
    have hflip := congrArg l2ConjFlip
      (sub_eq_zero.mp ((lpSMul_eq_zero_iff_of_ae_ne_zero ha _).mp hsub))
    rw [l2ConjFlip_lpSMul] at hflip
    have htoe : toeplitz (star h_m) (coanalyticConjFlip ψ_m) = coanalyticConjFlip ψ_m' := by
      apply Subtype.ext
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hst_alg,
        Lp.multiplicationOperator_apply, coe_coanalyticConjFlip, coe_coanalyticConjFlip,
        ← l2ConjFlip_def, ← l2ConjFlip_def]
      exact hflip
    exact isOuterMultiplier_of_toeplitz_eq_outer hst_alg
      (htoe.symm ▸ isCoanalyticOuterHardy_iff.mp hψ_m')
  exact hnot.elim (· h_m_out) (· h_p_out)

private lemma inner_mul_outer_ne_zero {θ O : LinfT} (hθ : IsInnerMultiplier θ)
    (hO : IsOuterMultiplier O) : θ * O ≠ 0 := fun h0 ↦ by
  have h0_ae : (θ * O : LinfT) =ᵐ[μT] 0 := h0 ▸ Lp.coeFn_zero ℂ ∞ μT
  obtain ⟨s, hs0, hsm, hsn1, hsO⟩ :=
    (h0_ae.and ((Lp.coeFn_mul θ O).and (hθ.ae_norm_eq_one.and hO.ae_ne_zero))).exists
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [hsn1]; exact one_ne_zero)) hsO
    (hsm.symm.trans hs0)

/-- Strict kernel enlargement when $\overline{h_-}$ or $h_+$ admits a nonconstant inner factor:
$\ker \Sigma_{a,b} < \ker \Sigma_{a h_-, b h_+}$. -/
theorem ker_transposedPairedOp_mul_lt_of_nonconstant_inner
    {a b h_m h_p : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥)
    (hh_m : h_m ∈ coanalyticMultiplierSubalgebra) (hh_p : h_p ∈ hardyMultiplierAlgebra)
    (hinner :
      (∃ θ O : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), IsInnerMultiplier θ ∧
        IsOuterMultiplier O ∧
        θ ∉ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) ∧
        star h_m = θ * O) ∨
      (∃ θ O : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)), IsInnerMultiplier θ ∧
        IsOuterMultiplier O ∧
        θ ∉ Set.range (algebraMap ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) ∧
        h_p = θ * O)) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap <
      LinearMap.ker (transposedPairedOp (a * h_m) (b * h_p)).toLinearMap := by
  refine ker_transposedPairedOp_mul_lt_of_not_outer ha hb hker hh_m hh_p ?_
  rcases hinner with ⟨θ, O, hθ, hO, hnc, hst⟩ | ⟨θ, O, hθ, hO, hnc, hhp⟩
  · left
    rw [isCoanalyticOuterMultiplier_iff]
    exact (not_isOuterMultiplier_iff_exists_nonconstant_inner_mul
      ((mem_coanalyticMultiplierSubalgebra_iff_star h_m).mp hh_m)
      (hst ▸ inner_mul_outer_ne_zero hθ hO)).mpr ⟨θ, O, hθ, hO, hnc, hst⟩
  · right
    exact (not_isOuterMultiplier_iff_exists_nonconstant_inner_mul hh_p
      (hhp ▸ inner_mul_outer_ne_zero hθ hO)).mpr ⟨θ, O, hθ, hO, hnc, hhp⟩

/-- Necessary and sufficient condition for equality $\ker \Sigma_{a,b} = \ker \Sigma_{a h_-, b h_+}$
when $a, b \ne 0$ almost everywhere, $\ker \Sigma_{a,b} \ne \{0\}$,
$h_- \in \overline{H^\infty(\mathbb{T})}$, and $h_+ \in H^\infty(\mathbb{T})$. -/
theorem ker_transposedPairedOp_mul_eq_iff
    {a b h_m h_p : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥)
    (hh_m : h_m ∈ coanalyticMultiplierSubalgebra) (hh_p : h_p ∈ hardyMultiplierAlgebra) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap =
        LinearMap.ker (transposedPairedOp (a * h_m) (b * h_p)).toLinearMap ↔
      IsCoanalyticOuterMultiplier h_m ∧ IsOuterMultiplier h_p := by
  refine ⟨fun heq ↦ ?_, fun ⟨hm, hp⟩ ↦ ker_transposedPairedOp_mul_eq_of_outer a b hm hp⟩
  by_contra h
  exact (ker_transposedPairedOp_mul_lt_of_not_outer ha hb hker hh_m hh_p (not_and_or.mp h)).ne heq

/-- Necessary and sufficient condition for strict inclusion
$\ker \Sigma_{a,b} < \ker \Sigma_{a h_-, b h_+}$ when $a, b \ne 0$ almost everywhere,
$\ker \Sigma_{a,b} \ne \{0\}$, $h_- \in \overline{H^\infty(\mathbb{T})}$, and
$h_+ \in H^\infty(\mathbb{T})$. -/
theorem ker_transposedPairedOp_mul_lt_iff
    {a b h_m h_p : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥)
    (hh_m : h_m ∈ coanalyticMultiplierSubalgebra) (hh_p : h_p ∈ hardyMultiplierAlgebra) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap <
        LinearMap.ker (transposedPairedOp (a * h_m) (b * h_p)).toLinearMap ↔
      ¬ IsCoanalyticOuterMultiplier h_m ∨ ¬ IsOuterMultiplier h_p := by
  rw [lt_iff_le_and_ne, and_iff_right (ker_transposedPairedOp_mul_le a b hh_m hh_p), Ne,
    ker_transposedPairedOp_mul_eq_iff ha hb hker hh_m hh_p, not_and_or]

/-! ### 3. Nontriviality Criterion, Paired Contrast, Non-Membership, and Coburn Dichotomy -/

/-- Necessary and sufficient condition for $\ker \Sigma_{a,b} \ne \{0\}$ when $a, b \ne 0$ almost
everywhere: there exist a coanalytic inner multiplier $I_-$, a coanalytic outer $O_- \in H^2_-$,
and an outer $O_+ \in H^2_+$ such that $a O_+ = b I_- O_-$ in $L^2(\mathbb{T})$ and both
$O_- / a$ and $O_+ / b$ belong to $L^2(\mathbb{T})$. -/
theorem ker_transposedPairedOp_ne_bot_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥ ↔
      ∃ (I_m : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (O_m : ↥hardySubmoduleᗮ) (O_p : HardySpace),
        IsCoanalyticInnerMultiplier I_m ∧ IsCoanalyticOuterHardy O_m ∧ IsOuterHardy O_p ∧
          a • (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
            b • (I_m • (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∧
          MemLp (fun t ↦ (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / a t) 2
            (AddCircle.haarAddCircle (T := 1)) ∧
          MemLp (fun t ↦ (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / b t) 2
            (AddCircle.haarAddCircle (T := 1)) := by
  constructor
  · intro hker
    obtain ⟨φ, hφ_ker, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨hp, hq⟩ := mem_ker_transposedPairedOp_iff.mp hφ_ker
    let ψ_m : ↥hardySubmoduleᗮ := ⟨a • φ, starProjection_eq_zero_iff.mp hp⟩
    let ψ_p : HardySpace := ⟨b • φ, starProjection_orthogonal_eq_zero_iff.mp hq⟩
    have hψ_m_ne : ψ_m ≠ 0 := fun h0 ↦
      hφ_ne ((lpSMul_eq_zero_iff_of_ae_ne_zero ha φ).mp (congrArg Subtype.val h0))
    have hψ_p_ne : ψ_p ≠ 0 := fun h0 ↦
      hφ_ne ((lpSMul_eq_zero_iff_of_ae_ne_zero hb φ).mp (congrArg Subtype.val h0))
    obtain ⟨J_m, O_m, hJm, hOm, hfac_m⟩ := exists_coanalytic_inner_outer_factorization hψ_m_ne
    obtain ⟨J_p, O_p, hJp, hOp, hfac_p⟩ := exists_inner_outer_factorization hψ_p_ne
    have hψ_p_coe : (ψ_p : L2T) = J_p • (O_p : L2T) := by
      rw [hfac_p, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hJp.mem_hardyMultiplierAlgebra,
        Lp.multiplicationOperator_apply]
    let I_m : LinfT := star J_p * J_m
    have hIm : IsCoanalyticInnerMultiplier I_m :=
      (isCoanalyticInnerMultiplier_iff.mpr (by simpa using hJp)).mul hJm
    have ha_ae : (a • φ : L2T) =ᵐ[μT] ⇑(J_m • (O_m : L2T)) := by rw [← hfac_m]
    have hb_ae : (b • φ : L2T) =ᵐ[μT] ⇑(J_p • (O_p : L2T)) := by rw [← hψ_p_coe]
    have hJp1_ae : ∀ᵐ t ∂μT, star (J_p t) * J_p t = 1 := by
      filter_upwards [hJp.ae_norm_eq_one] with t ht
      rw [RCLike.star_def, Complex.conj_mul', ht, Complex.ofReal_one, one_pow]
    have hJm1_ae : ∀ᵐ t ∂μT, star (J_m t) * J_m t = 1 := by
      filter_upwards [hJm.ae_norm_eq_one] with t ht
      rw [RCLike.star_def, Complex.conj_mul', ht, Complex.ofReal_one, one_pow]
    have heq : a • (O_p : L2T) = b • (I_m • (O_m : L2T)) := Lp.ext <| by
      filter_upwards [ha_ae, hb_ae, hJp1_ae, coeFn_lpSMul_ae a φ, coeFn_lpSMul_ae b φ,
        coeFn_lpSMul_ae J_m (O_m : L2T), coeFn_lpSMul_ae J_p (O_p : L2T),
        coeFn_lpSMul_ae a (O_p : L2T), coeFn_lpSMul_ae b (I_m • (O_m : L2T)),
        coeFn_lpSMul_ae I_m (O_m : L2T), Lp.coeFn_mul (star J_p) J_m, Lp.coeFn_star J_p]
        with t ham hbp hJp1 hsa hsb hsJm hsJp haOp hbIO hIO hmI hstJp
      rw [hsa, hsJm] at ham
      rw [hsb, hsJp] at hbp
      rw [haOp, hbIO, hIO, hmI, Pi.mul_apply, hstJp, Pi.star_apply]
      calc a t * (O_p : L2T) t
          = a t * ((star (J_p t) * J_p t) * (O_p : L2T) t) := by rw [hJp1, one_mul]
        _ = a t * (star (J_p t) * (b t * φ t)) := by rw [mul_assoc (star _), ← hbp]
        _ = b t * star (J_p t) * (J_m t * (O_m : L2T) t) := by
          rw [show a t * (star (J_p t) * (b t * φ t)) = b t * star (J_p t) * (a t * φ t) by ring,
            ham]
        _ = b t * (star (J_p t) * J_m t * (O_m : L2T) t) := by ring
    have hmem_m : MemLp (fun t ↦ (O_m : L2T) t / a t) 2 μT :=
      (Lp.memLp (star J_m • φ)).ae_eq <| by
        filter_upwards [ha, ha_ae, hJm1_ae, coeFn_lpSMul_ae a φ, coeFn_lpSMul_ae J_m (O_m : L2T),
          coeFn_lpSMul_ae (star J_m) φ, Lp.coeFn_star J_m]
          with t hat ham hJm1 hsa hsJm hstφ hstJm
        rw [hsa, hsJm] at ham
        rw [hstφ, hstJm, Pi.star_apply]
        calc star (J_m t) * φ t
            = (star (J_m t) * (a t * φ t)) / a t := by
              rw [← mul_assoc, mul_comm (star (J_m t)) (a t), mul_assoc, mul_div_cancel_left₀ _ hat]
          _ = (O_m : L2T) t / a t := by rw [ham, ← mul_assoc, hJm1, one_mul]
    have hmem_p : MemLp (fun t ↦ (O_p : L2T) t / b t) 2 μT :=
      (Lp.memLp (star J_p • φ)).ae_eq <| by
        filter_upwards [hb, hb_ae, hJp1_ae, coeFn_lpSMul_ae b φ, coeFn_lpSMul_ae J_p (O_p : L2T),
          coeFn_lpSMul_ae (star J_p) φ, Lp.coeFn_star J_p]
          with t hbt hbp hJp1 hsb hsJp hstφ hstJp
        rw [hsb, hsJp] at hbp
        rw [hstφ, hstJp, Pi.star_apply]
        calc star (J_p t) * φ t
            = (star (J_p t) * (b t * φ t)) / b t := by
              rw [← mul_assoc, mul_comm (star (J_p t)) (b t), mul_assoc, mul_div_cancel_left₀ _ hbt]
          _ = (O_p : L2T) t / b t := by rw [hbp, ← mul_assoc, hJp1, one_mul]
    exact ⟨I_m, O_m, O_p, hIm, hOm, hOp, heq, hmem_m, hmem_p⟩
  · rintro ⟨I_m, O_m, O_p, hIm, _, hOp, heq, _, hmem_p⟩
    let φ : L2T := hmem_p.toLp (fun t ↦ (O_p : L2T) t / b t)
    have hbφ : b • φ = (O_p : L2T) := Lp.ext <| by
      filter_upwards [hb, hmem_p.coeFn_toLp, coeFn_lpSMul_ae b φ] with t hbt hφt hsm
      rw [hsm, hφt, mul_div_cancel₀ _ hbt]
    have haφ : a • φ = I_m • (O_m : L2T) := Lp.ext <| by
      have heq_ae : (a • (O_p : L2T) : L2T) =ᵐ[μT] (b • (I_m • (O_m : L2T)) : L2T) := by rw [heq]
      filter_upwards [hb, hmem_p.coeFn_toLp, heq_ae, coeFn_lpSMul_ae a φ,
        coeFn_lpSMul_ae a (O_p : L2T), coeFn_lpSMul_ae b (I_m • (O_m : L2T))]
        with t hbt hφt heqt haφt haOt hbIOt
      rw [haOt, hbIOt] at heqt
      rw [haφt, hφt, ← mul_div_assoc, heqt, mul_div_cancel_left₀ _ hbt]
    have hφ_ker : φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap :=
      mem_ker_transposedPairedOp_iff.mpr
        ⟨starProjection_eq_zero_iff.mpr (haφ ▸
          smul_mem_orthogonal_of_mem_coanalytic hIm.mem_coanalyticMultiplierSubalgebra O_m.2),
         starProjection_orthogonal_eq_zero_iff.mpr (hbφ ▸ O_p.2)⟩
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hOp.ne_zero <| Subtype.ext <| by
      rw [← hbφ, h0, lpSMul_zero]; rfl
    exact fun hbot ↦ hφ_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hφ_ker))

/-- Pointwise quotient form of `ker_transposedPairedOp_ne_bot_iff`: $\ker \Sigma_{a,b} \ne \{0\}$
iff $a/b = I_- O_- O_+^{-1}$ almost everywhere with $O_- / a, O_+ / b \in L^2(\mathbb{T})$. -/
theorem ker_transposedPairedOp_ne_bot_iff_div
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥ ↔
      ∃ (I_m : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (O_m : ↥hardySubmoduleᗮ) (O_p : HardySpace),
        IsCoanalyticInnerMultiplier I_m ∧ IsCoanalyticOuterHardy O_m ∧ IsOuterHardy O_p ∧
          (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            a t / b t = I_m t * (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
              ((O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)⁻¹) ∧
          MemLp (fun t ↦ (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / a t) 2
            (AddCircle.haarAddCircle (T := 1)) ∧
          MemLp (fun t ↦ (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / b t) 2
            (AddCircle.haarAddCircle (T := 1)) := by
  rw [ker_transposedPairedOp_ne_bot_iff ha hb]
  refine exists₃_congr fun I_m O_m O_p ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hOp ↦
      and_congr_left fun _ ↦ ?_
  rw [smul_eq_iff_ae_div_eq hb (HardySpace.ae_ne_zero hOp.ne_zero)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    filter_upwards [h, coeFn_lpSMul_ae I_m (O_m : L2T)] with t ht hsm
  · rwa [hsm, div_eq_mul_inv] at ht
  · rwa [hsm, div_eq_mul_inv]

/-- Specialization of `ker_transposedPairedOp_ne_bot_iff` to standing symbol pairs. -/
theorem ker_transposedPairedOp_ne_bot_iff_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥ ↔
      ∃ (I_m : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (O_m : ↥hardySubmoduleᗮ) (O_p : HardySpace),
        IsCoanalyticInnerMultiplier I_m ∧ IsCoanalyticOuterHardy O_m ∧ IsOuterHardy O_p ∧
          a • (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
            b • (I_m • (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) ∧
          MemLp (fun t ↦ (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / a t) 2
            (AddCircle.haarAddCircle (T := 1)) ∧
          MemLp (fun t ↦ (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / b t) 2
            (AddCircle.haarAddCircle (T := 1)) :=
  ker_transposedPairedOp_ne_bot_iff (isStandingPair_iff.mp h).1 (isStandingPair_iff.mp h).2.1

/-- Specialization of `ker_transposedPairedOp_ne_bot_iff_div` to standing symbol pairs. -/
theorem ker_transposedPairedOp_ne_bot_iff_div_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥ ↔
      ∃ (I_m : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
        (O_m : ↥hardySubmoduleᗮ) (O_p : HardySpace),
        IsCoanalyticInnerMultiplier I_m ∧ IsCoanalyticOuterHardy O_m ∧ IsOuterHardy O_p ∧
          (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
            a t / b t = I_m t * (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
              ((O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)⁻¹) ∧
          MemLp (fun t ↦ (O_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / a t) 2
            (AddCircle.haarAddCircle (T := 1)) ∧
          MemLp (fun t ↦ (O_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / b t) 2
            (AddCircle.haarAddCircle (T := 1)) :=
  ker_transposedPairedOp_ne_bot_iff_div (isStandingPair_iff.mp h).1 (isStandingPair_iff.mp h).2.1

/-- If $a, b \ne 0$ almost everywhere and $\ker \Sigma_{a,b} \ne \{0\}$, then
$\ker S_{a,b} \ne \{0\}$. -/
theorem ker_pairedOp_ne_bot_of_ker_transposedPairedOp_ne_bot
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ := by
  obtain ⟨I_m, O_m, O_p, hIm, hOm, hOp, heq, _, _⟩ :=
    (ker_transposedPairedOp_ne_bot_iff ha hb).mp hker
  exact (ker_pairedOp_ne_bot_iff ha hb).mpr ⟨I_m, O_m, O_p, hIm, hOm, hOp, heq⟩

/-- Specialization of `ker_pairedOp_ne_bot_of_ker_transposedPairedOp_ne_bot` to standing symbol
pairs. -/
theorem ker_pairedOp_ne_bot_of_transposed_ne_bot_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ :=
  ker_pairedOp_ne_bot_of_ker_transposedPairedOp_ne_bot (isStandingPair_iff.mp h).1
    (isStandingPair_iff.mp h).2.1 hker

private lemma eq_zero_of_const_norm_fourierCoeff {f : L2T} {r : ℝ}
    {idx : ℕ → ℤ} (hinj : Function.Injective idx)
    (hnorm : ∀ n : ℕ, ‖fourierCoeff f (idx n)‖ = r) : r = 0 := by
  have hcomp : Summable (fun n : ℕ ↦ ‖fourierBasis (T := 1).repr f (idx n)‖ ^ (2 : ℝ)) :=
    ((fourierBasis (T := 1).repr f).2.summable zero_lt_two).comp_injective hinj
  have heq_seq : (fun n : ℕ ↦ ‖fourierBasis (T := 1).repr f (idx n)‖ ^ (2 : ℝ)) =
      fun _ : ℕ ↦ r ^ (2 : ℝ) := funext fun n ↦ by rw [fourierBasis_repr, hnorm n]
  rw [heq_seq] at hcomp
  have hr2 : r ^ (2 : ℝ) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hcomp.tendsto_atTop_zero
  exact (Real.rpow_eq_zero (hnorm 0 ▸ norm_nonneg _) two_ne_zero).mp hr2

private lemma fourierCoeff_l2_add (u v : L2T) (k : ℤ) :
    fourierCoeff (u + v : L2T) k = fourierCoeff u k + fourierCoeff v k := by
  rw [← fourierBasis_repr, map_add, lp.coeFn_add, Pi.add_apply, fourierBasis_repr,
    fourierBasis_repr]

/-- Concrete nondegenerate contrast pair $a(z) = 1 + \bar z$ and $b(z) = z + 1$ for which
$1 - \bar z \in \ker S_{a,b}$ (so $\ker S_{a,b} \ne \{0\}$), while $\ker \Sigma_{a,b} = \{0\}$ and
neither $1/a$ nor $1/b$ belongs to $L^2(\mathbb{T})$. -/
theorem remark_4_11_witness :
    let a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := 1 + fourierLp (T := 1) ∞ (-1)
    let b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ 1 + 1
    IsNondegeneratePair a b ∧
      (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) -
          (negativeHardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈
        LinearMap.ker (pairedOp a b).toLinearMap ∧
      LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ ∧
      LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ ∧
      ¬ MemLp (fun t ↦ (a t)⁻¹) 2 (AddCircle.haarAddCircle (T := 1)) ∧
      ¬ MemLp (fun t ↦ (b t)⁻¹) 2 (AddCircle.haarAddCircle (T := 1)) := by
  intro a b
  have ha_eq_mul : a = fourierLp (T := 1) ∞ (-1) * b := Lp.ext <| by
    filter_upwards [Lp.coeFn_add (1 : LinfT) (fourierLp (T := 1) ∞ (-1)),
      Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) b,
      Lp.coeFn_add (fourierLp (T := 1) ∞ 1) (1 : LinfT),
      Lp.coeFn_one (E := ℂ) (μ := μT), coeFn_fourierLp (T := 1) ∞ (-1),
      coeFn_fourierLp (T := 1) ∞ 1] with t ha hm hb h1 hn1 hp1
    change (1 + fourierLp (T := 1) ∞ (-1) : LinfT) t = _
    rw [ha, Pi.add_apply, hm, Pi.mul_apply, hb, Pi.add_apply, h1, hn1, hp1, Pi.one_apply, mul_add,
      fourier_neg_mul_fourier, mul_one]
  have hb_alg : b ∈ hardyMultiplierAlgebra :=
    add_mem ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one)
      (one_mem hardyMultiplierAlgebra)
  have hb_toe_ne : toeplitz b (hardyBasis 0) ≠ 0 := fun h0 ↦ by
    have hcoe : ((toeplitz b (hardyBasis 0) : HardySpace) : L2T) =
        fourierBasis (T := 1) 1 + fourierBasis (T := 1) 0 := by
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hb_alg, Lp.multiplicationOperator_apply,
        coe_hardyBasis, Nat.cast_zero, add_lpSMul, one_lpSMul, fourierLp_smul_fourierBasis,
        add_zero]
    have hfc := congrArg (fun g : L2T ↦ fourierCoeff g 0)
      (hcoe.symm.trans (by rw [h0, ZeroMemClass.coe_zero]))
    rw [fourierCoeff_l2_add, coe_fourierBasis, fourierCoeff_fourierLp, fourierCoeff_fourierLp,
      ← fourierBasis_repr, map_zero, lp.coeFn_zero, Pi.zero_apply] at hfc
    norm_num at hfc
  have hb_ae : ∀ᵐ t ∂μT, b t ≠ 0 := by
    filter_upwards [HardySpace.ae_ne_zero hb_toe_ne, coe_toeplitz_hardyBasis_zero_ae hb_alg]
      with t hne hcoe
    rwa [← hcoe]
  have ha_ae : ∀ᵐ t ∂μT, a t ≠ 0 := by
    filter_upwards [hb_ae, ha_eq_mul ▸ Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) b,
      coeFn_fourierLp (T := 1) ∞ (-1)] with t hbt hm hn1
    rw [hm, Pi.mul_apply, hn1]
    exact mul_ne_zero (fourier_apply_ne_zero (-1) t) hbt
  let q : LinfT := fourierLp (T := 1) ∞ 2 - 1
  have hq_alg : q ∈ hardyMultiplierAlgebra :=
    sub_mem ((fourierLp_mem_hardyMultiplierAlgebra_iff 2).mpr (by omega))
      (one_mem hardyMultiplierAlgebra)
  have hq_toe_ne : toeplitz q (hardyBasis 0) ≠ 0 := fun h0 ↦ by
    have hcoe : ((toeplitz q (hardyBasis 0) : HardySpace) : L2T) =
        fourierBasis (T := 1) 2 - fourierBasis (T := 1) 0 := by
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hq_alg, Lp.multiplicationOperator_apply,
        coe_hardyBasis, Nat.cast_zero, sub_lpSMul, one_lpSMul, fourierLp_smul_fourierBasis,
        add_zero]
    have heq20 : fourierBasis (T := 1) 2 = fourierBasis (T := 1) 0 :=
      sub_eq_zero.mp (hcoe.symm.trans (by rw [h0, ZeroMemClass.coe_zero]))
    have hfc := congrArg (fun g : L2T ↦ fourierCoeff g 0) heq20
    rw [coe_fourierBasis, fourierCoeff_fourierLp, fourierCoeff_fourierLp] at hfc
    norm_num at hfc
  have hab_ne_ae : ∀ᵐ t ∂μT, a t ≠ b t := by
    filter_upwards [HardySpace.ae_ne_zero hq_toe_ne, coe_toeplitz_hardyBasis_zero_ae hq_alg,
      Lp.coeFn_sub (fourierLp (T := 1) ∞ 2) (1 : LinfT),
      Lp.coeFn_add (1 : LinfT) (fourierLp (T := 1) ∞ (-1)),
      Lp.coeFn_add (fourierLp (T := 1) ∞ 1) (1 : LinfT),
      Lp.coeFn_one (E := ℂ) (μ := μT), coeFn_fourierLp (T := 1) ∞ (-1),
      coeFn_fourierLp (T := 1) ∞ 1, coeFn_fourierLp (T := 1) ∞ 2]
      with t hqne hqcoe hqsub haadd hbadd h1 hn1 hp1 hp2 heq
    apply hqne
    change (1 + fourierLp (T := 1) ∞ (-1) : LinfT) t =
      (fourierLp (T := 1) ∞ 1 + 1 : LinfT) t at heq
    rw [haadd, hbadd, Pi.add_apply, Pi.add_apply, hn1, hp1] at heq
    have hz_eq : fourier (T := 1) (-1) t = fourier (T := 1) 1 t := by linear_combination heq
    have hz2 : fourier (T := 1) 2 t = 1 := by
      calc fourier (T := 1) 2 t
          = fourier (T := 1) ((1 : ℤ) + 1) t := by norm_num
        _ = fourier (T := 1) 1 t * fourier (T := 1) 1 t := by rw [fourier_add]
        _ = fourier (T := 1) (-1) t * fourier (T := 1) 1 t := congrArg (· * _) hz_eq.symm
        _ = 1 := fourier_neg_mul_fourier 1 t
    rw [hqcoe, hqsub, Pi.sub_apply, hp2, h1, Pi.one_apply, hz2, sub_self]
  have hab_ne : a ≠ b := fun heq ↦ by
    obtain ⟨t, htne, hteq⟩ := (hab_ne_ae.and
      (Filter.Eventually.of_forall fun t ↦ congrArg (fun f : LinfT ↦ f t) heq)).exists
    exact htne hteq
  have hnondeg : IsNondegeneratePair a b :=
    isNondegeneratePair_iff.mpr ⟨isStandingPair_iff.mpr ⟨ha_ae, hb_ae, Or.inr hab_ne_ae⟩, hab_ne⟩
  have heq_smul : a • (hardyBasis 0 : L2T) = b • (negativeHardyBasis 0 : L2T) := by
    rw [coe_hardyBasis, coe_negativeHardyBasis, Nat.cast_zero, neg_zero, zero_sub, add_lpSMul,
      add_lpSMul, one_lpSMul, one_lpSMul, fourierLp_smul_fourierBasis, fourierLp_smul_fourierBasis]
    norm_num
  let w : L2T := (hardyBasis 0 : L2T) - (negativeHardyBasis 0 : L2T)
  have hw_ker : w ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
    rw [mem_ker_pairedOp_iff, map_sub, Submodule.starProjection_eq_self_iff.mpr (hardyBasis 0).2,
      starProjection_eq_zero_iff.mpr (negativeHardyBasis 0).2, sub_zero, map_sub,
      Submodule.starProjection_orthogonal_apply_eq_zero (hardyBasis 0).2,
      Submodule.starProjection_eq_self_iff.mpr (negativeHardyBasis 0).2, zero_sub, lpSMul_neg,
      heq_smul, add_neg_cancel]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hp : hardySubmodule.starProjection w = 0 := by rw [hw0, map_zero]
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr (hardyBasis 0).2,
      starProjection_eq_zero_iff.mpr (negativeHardyBasis 0).2, sub_zero] at hp
    have hn := congrArg norm hp
    rw [Submodule.norm_coe, hardyBasis.orthonormal.1 0, norm_zero] at hn
    exact one_ne_zero hn
  have hpaired_ne : LinearMap.ker (pairedOp a b).toLinearMap ≠ ⊥ := fun hbot ↦
    hw_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hw_ker))
  have htrans_bot : LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot ℂ]
    obtain ⟨hfa, hfb⟩ := mem_ker_transposedPairedOp_iff.mp hf
    let g : L2T := b • f
    have hg_hardy : g ∈ hardySubmodule := starProjection_orthogonal_eq_zero_iff.mp hfb
    have hzg_orth : fourierLp (T := 1) ∞ (-1) • g ∈ hardySubmoduleᗮ := by
      have ha_f : a • f = fourierLp (T := 1) ∞ (-1) • g := by
        dsimp only [g]; rw [lpSMul_lpSMul, ← ha_eq_mul]
      exact ha_f ▸ starProjection_eq_zero_iff.mp hfa
    have hg_fc_pos : ∀ n : ℕ, fourierCoeff g ((n : ℤ) + 1) = 0 := fun n ↦ by
      have hm := (mem_hardySubmodule_orthogonal_iff _).mp hzg_orth n
      rw [fourierCoeff_fourierLp_smul] at hm
      rwa [show (n : ℤ) - (-1 : ℤ) = (n : ℤ) + 1 by ring] at hm
    have hg_expand : ∀ k : ℤ, fourierCoeff g k = fourierCoeff f (k - 1) + fourierCoeff f k :=
      fun k ↦ by
        have hg_eq : g = fourierLp (T := 1) ∞ 1 • f + f := by
          dsimp only [g, b]; rw [add_lpSMul, one_lpSMul]
        rw [hg_eq, fourierCoeff_l2_add, fourierCoeff_fourierLp_smul]
    have hnorm_pos : ∀ n : ℕ, ‖fourierCoeff f (n : ℤ)‖ = ‖fourierCoeff f 0‖ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hstep := hg_fc_pos n
        rw [hg_expand ((n : ℤ) + 1), add_sub_cancel_right] at hstep
        push_cast
        rw [eq_neg_of_add_eq_zero_right hstep, norm_neg, ih]
    have hf0 : fourierCoeff f 0 = 0 :=
      norm_eq_zero.mp (eq_zero_of_const_norm_fourierCoeff Int.ofNat_injective hnorm_pos)
    have hnorm_neg : ∀ n : ℕ, ‖fourierCoeff f (-(n : ℤ) - 1)‖ = ‖fourierCoeff f (-1)‖ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hstep := (mem_hardySubmodule_iff g).mp hg_hardy (-(n : ℤ) - 1) (by omega)
        rw [hg_expand (-(n : ℤ) - 1),
          show (-(n : ℤ) - 1) - 1 = -((n + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at hstep
        rw [eq_neg_of_add_eq_zero_left hstep, norm_neg, ih]
    have hfn1 : fourierCoeff f (-1) = 0 :=
      norm_eq_zero.mp (eq_zero_of_const_norm_fourierCoeff (fun _ _ hmn ↦ by omega) hnorm_neg)
    have hg_all : ∀ k : ℤ, fourierCoeff g k = 0 := fun k ↦ by
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · exact (mem_hardySubmodule_iff g).mp hg_hardy k hk
      · rw [hg_expand 0, zero_sub, hfn1, hf0, add_zero]
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
        exact (show k = (n : ℤ) + 1 by omega) ▸ hg_fc_pos n
    have hg_zero : g = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr
      (((Lp.memLp g).integrable one_le_two).ae_eq_zero_of_forall_fourierCoeff_eq_zero hg_all)
    exact (lpSMul_eq_zero_iff_of_ae_ne_zero hb_ae f).mp hg_zero
  have hnot_b_inv : ¬ MemLp (fun t ↦ (b t)⁻¹) 2 μT := fun hmb ↦ by
    have hmem_p : MemLp (fun t ↦ (hardyBasis 0 : L2T) t / b t) 2 μT := hmb.ae_eq <| by
      filter_upwards [coeFn_fourierLp (T := 1) 2 0] with t h0
      rw [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero, h0, fourier_zero, one_div]
    have hmem_m : MemLp (fun t ↦ (negativeHardyBasis 0 : L2T) t / a t) 2 μT := hmb.ae_eq <| by
      filter_upwards [ha_eq_mul ▸ Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) b,
        coeFn_fourierLp (T := 1) ∞ (-1), coeFn_fourierLp (T := 1) 2 (-1)] with t hm hn1 h2n1
      rw [coe_negativeHardyBasis, Nat.cast_zero, neg_zero, zero_sub, coe_fourierBasis, h2n1, hm,
        Pi.mul_apply, hn1, div_mul_eq_div_div, div_self (fourier_apply_ne_zero (-1) t), one_div]
    exact (ker_transposedPairedOp_ne_bot_iff ha_ae hb_ae).mpr
      ⟨1, negativeHardyBasis 0, hardyBasis 0, isCoanalyticInnerMultiplier_one,
        isCoanalyticOuterHardy_negativeHardyBasis_zero, isOuterHardy_hardyBasis_zero,
        by rw [one_lpSMul]; exact heq_smul, hmem_m, hmem_p⟩ htrans_bot
  have hnot_a_inv : ¬ MemLp (fun t ↦ (a t)⁻¹) 2 μT := fun hma ↦
    hnot_b_inv <| hma.mono (Lp.aestronglyMeasurable b).aemeasurable.inv.aestronglyMeasurable <| by
      have hn1_norm := (isCoanalyticInnerMultiplier_fourierLp_neg_natCast 1).ae_norm_eq_one
      rw [Nat.cast_one] at hn1_norm
      filter_upwards [ha_eq_mul ▸ Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) b, hn1_norm]
        with t hm hn1
      have h1 : ‖((fourierLp (T := 1) ∞ (-1) : LinfT) t)⁻¹‖ = 1 := by rw [norm_inv, hn1, inv_one]
      calc ‖(b t)⁻¹‖
          = 1 * ‖(b t)⁻¹‖ := (one_mul _).symm
        _ = ‖((fourierLp (T := 1) ∞ (-1) : LinfT) t)⁻¹‖ * ‖(b t)⁻¹‖ := by rw [h1]
        _ = ‖(a t)⁻¹‖ := by rw [hm, Pi.mul_apply, mul_inv, norm_mul]
        _ ≤ ‖(a t)⁻¹‖ := le_rfl
  exact ⟨hnondeg, hw_ker, hpaired_ne, htrans_bot, hnot_a_inv, hnot_b_inv⟩

/-- Any nonzero vector $\phi \in L^2(\mathbb{T})$ that vanishes on a subset $E \subseteq \mathbb{T}$
of positive Haar measure belongs to no transposed paired kernel $\ker \Sigma_{a,b}$ with
$b \ne 0$ almost everywhere. -/
theorem not_mem_ker_transposedPairedOp_of_measure_eq_zero_pos
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} (hφ : φ ≠ 0)
    {E : Set UnitAddCircle} (hpos : 0 < AddCircle.haarAddCircle (T := 1) E)
    (hE : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), t ∈ E → φ t = 0)
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    φ ∉ LinearMap.ker (transposedPairedOp a b).toLinearMap :=
  fun hker ↦ hpos.ne' (measure_eq_zero_of_mem_ker_transposedPairedOp hb hker hφ hE)

/-- Not every nonzero function in $L^2(\mathbb{T})$ belongs to a transposed paired kernel: there
exists $\phi \in L^2(\mathbb{T}) \setminus \{0\}$ such that $\phi \notin \ker \Sigma_{a,b}$ for
every standing symbol pair $(a,b)$. -/
theorem exists_l2_not_mem_any_transposedPairedKer :
    ∃ φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)),
      φ ≠ 0 ∧ ∀ a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
        IsStandingPair a b → φ ∉ LinearMap.ker (transposedPairedOp a b).toLinearMap := by
  obtain ⟨φ, hφ_ae, hφ_ne, hφ_nh, _, _⟩ := errata_thm_3_3_vanishing_set_counterexample
  let s₁ : Set UnitAddCircle := QuotientAddGroup.mk '' Set.Ico (0 : ℝ) (1 / 2)
  have hvan : ∀ᵐ t ∂μT, t ∈ s₁ᶜ → φ t = 0 := by
    filter_upwards [hφ_ae] with t ht htc
    rw [ht, Set.indicator_of_notMem htc]
  have hpos : 0 < μT s₁ᶜ := by
    rw [pos_iff_ne_zero]
    intro hnull
    have hae_mem : ∀ᵐ t ∂μT, t ∈ s₁ := ae_iff.mpr hnull
    have hφ_eq_e0 : φ = (hardyBasis 0 : L2T) := Lp.ext <| by
      rw [coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]
      filter_upwards [hφ_ae, hae_mem, coeFn_fourierLp (T := 1) 2 0] with t ht hts h0
      rw [ht, Set.indicator_of_mem hts, Pi.one_apply, h0, fourier_zero]
    exact hφ_nh (hφ_eq_e0 ▸ (hardyBasis 0).2)
  exact ⟨φ, hφ_ne, fun a b hstand ↦ not_mem_ker_transposedPairedOp_of_measure_eq_zero_pos
    hφ_ne hpos hvan a b (isStandingPair_iff.mp hstand).2.1⟩

/-- Coburn-type dichotomy for transposed paired operators: if $a, b \ne 0$ almost everywhere on
$\mathbb{T}$, then either $\ker \Sigma_{a,b} = \{0\}$ or $\ker \Sigma_{b,a} = \{0\}$. -/
theorem ker_transposedPairedOp_eq_bot_or_symm_eq_bot
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ ∨
      LinearMap.ker (transposedPairedOp b a).toLinearMap = ⊥ := by
  rcases ker_pairedOp_eq_bot_or_symm_eq_bot ha hb with h1 | h2
  · exact Or.inl (by_contra fun hne ↦
      ker_pairedOp_ne_bot_of_ker_transposedPairedOp_ne_bot ha hb hne h1)
  · exact Or.inr (by_contra fun hne ↦
      ker_pairedOp_ne_bot_of_ker_transposedPairedOp_ne_bot hb ha hne h2)

/-- Specialization of `ker_transposedPairedOp_eq_bot_or_symm_eq_bot` to standing symbol pairs. -/
theorem ker_transposedPairedOp_eq_bot_or_symm_eq_bot_of_isStandingPair
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (h : IsStandingPair a b) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ ∨
      LinearMap.ker (transposedPairedOp b a).toLinearMap = ⊥ :=
  ker_transposedPairedOp_eq_bot_or_symm_eq_bot (isStandingPair_iff.mp h).1
    (isStandingPair_iff.mp h).2.1

end Papers.arxiv_2408_14120
