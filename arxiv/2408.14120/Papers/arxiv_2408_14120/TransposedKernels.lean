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

/-!
# Transposed Paired Kernels, Quotient Toeplitz & Model-Space Links, and Hardy Containment

Formalizes the first half of the kernel theory for transposed paired operators
$\Sigma_{a,b} = P^+ M_a + P^- M_b$ on $L^2(\mathbb{T})$, including the membership and division
characterizations (4.1)–(4.3), the quotient Toeplitz relation
$\ker \Sigma_{a,b} = (\frac{1}{b} \ker T_{a/b}) \cap L^2$ and equality for $b \in (L^\infty)^\times$
and $b \in (H^\infty)^\times$, the realization of every Toeplitz kernel as a transposed paired
kernel with outer $H^\infty$ symbol, the model-space realization for coanalytic symbols (together
with the counterexample documenting the $S_{a,b}$ vs $\Sigma_{a,b}$ typo in the source corollary),
the $H^2_\pm$ intersection formulas with Toeplitz and Hankel kernels, the sharp containment
criterion $\ker \Sigma_{a,b} \subseteq H^2_+$ (with the counterexample showing that
$\ker \Sigma_{a,b} \ne 0$ is required for the converse), the characterizations of
$H^2_\pm \subseteq \ker \Sigma_{a,b}$ and $H^2_\pm = \ker \Sigma_{a,b}$, and the representation
$\ker \Sigma_{\bar h_+, \theta} = \bar z \overline{K_\theta} = \bar \theta K_\theta \subseteq$
$H^2_-$.

## Main declarations

- Transposed kernel characterizations and quotient Toeplitz bridge:
  `Papers.arxiv_2408_14120.mem_ker_transposedPairedOp_iff_exists_mem`,
  `Papers.arxiv_2408_14120.mem_ker_transposedPairedOp_iff_div_mem`,
  `Papers.arxiv_2408_14120.mem_ker_transposedPairedOp_iff_quotientToeplitzKer`,
  `Papers.arxiv_2408_14120.mem_ker_transposedPairedOp_iff_div_quotientToeplitzKer`,
  `Papers.arxiv_2408_14120.toLp_inv_mul_mem_ker_transposedPairedOp_of_mem_quotientToeplitzKer`,
  `Papers.arxiv_2408_14120.mem_ker_transposedPairedOp_iff_memLp_quotientToeplitzKer`,
  `Papers.arxiv_2408_14120.map_mul_ker_transposedPairedOp_le_quotientToeplitzKer`,
  `Papers.arxiv_2408_14120.map_mul_ker_transposedPairedOp_eq_quotientToeplitzKer_of_isUnit`,
  `Papers.arxiv_2408_14120.quotientToeplitzKer_eq_ker_toeplitz_of_isUnit`,
  `Papers.arxiv_2408_14120.isOuterMultiplier_of_isUnit_hardyMultiplierAlgebra`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_eq_ker_toeplitz_of_isUnit`.
- Outer $H^\infty$ symbols, model-space realizations, and Corollary 4.3 erratum:
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier`,
  `Papers.arxiv_2408_14120.comap_ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier`,
  `Papers.arxiv_2408_14120.orthogonal_range_toeplitz_eq_ker_toeplitz_star`,
  `exists_isInnerMultiplier_mul_isOuterMultiplier_of_mem_hardyMultiplierAlgebra`,
  `ker_transposedPairedOp_eq_orthogonal_range_toeplitz_of_star_eq`,
  `ker_transposedPairedOp_eq_orthogonal_range_toeplitz_of_coanalytic`,
  `ker_transposedPairedOp_star_one_eq_orthogonal_range_toeplitz`,
  `Papers.arxiv_2408_14120.errata_cor_4_3_counterexample`.
- Intersections with $H^2_\pm$ and containment $\ker \Sigma_{a,b} \subseteq H^2_+$:
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_inf_hardySubmodule_eq`,
  `Papers.arxiv_2408_14120.comap_hardySubmodule_ker_transposedPairedOp_eq`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_inf_orthogonal_eq`,
  `Papers.arxiv_2408_14120.comap_orthogonal_ker_transposedPairedOp_eq`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_hardySubmodule_iff_eq_inf`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_hardySubmodule_of_exists_outer_div`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_hardySubmodule_iff`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_hardySubmodule_iff_memLp_div`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_hardySubmodule_iff_bot_or`,
  `Papers.arxiv_2408_14120.errata_prop_4_6_counterexample`.
- Containment of $H^2_\pm$ in $\ker \Sigma_{a,b}$, coanalytic analogues, and Eq. (4.9):
  `Papers.arxiv_2408_14120.hardySubmodule_le_ker_transposedPairedOp_iff`,
  `Papers.arxiv_2408_14120.hardySubmodule_eq_ker_transposedPairedOp_iff`,
  `Papers.arxiv_2408_14120.orthogonal_le_ker_transposedPairedOp_iff`,
  `Papers.arxiv_2408_14120.orthogonal_eq_ker_transposedPairedOp_iff`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_orthogonal_iff_eq_inf`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_orthogonal_of_exists_coanalyticOuter_div`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_orthogonal_iff`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_orthogonal_iff_memLp_div`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_le_orthogonal_iff_bot_or`,
  `Papers.arxiv_2408_14120.ker_transposedPairedOp_star_outer_inner_eq`.

## Source correspondence

- M. Cristina Câmara and Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  `arXiv:2408.14120v2` (`main.tex`, Section 4 `\label{sec:4}`,
  lines 694–830):
  - Eqs. (4.1)–(4.3) (`main.tex:698-704`): `mem_ker_transposedPairedOp_iff_exists_mem`,
    `mem_ker_transposedPairedOp_iff_div_mem`.
  - Proposition 4.1 & Eq. (4.4) (`main.tex:717-731`):
    `mem_ker_transposedPairedOp_iff_quotientToeplitzKer`,
    `mem_ker_transposedPairedOp_iff_div_quotientToeplitzKer`,
    `toLp_inv_mul_mem_ker_transposedPairedOp_of_mem_quotientToeplitzKer`,
    `mem_ker_transposedPairedOp_iff_memLp_quotientToeplitzKer`,
    `map_mul_ker_transposedPairedOp_le_quotientToeplitzKer`,
    `map_mul_ker_transposedPairedOp_eq_quotientToeplitzKer_of_isUnit`,
    `ker_transposedPairedOp_eq_ker_toeplitz_of_isUnit`.
  - Proposition 4.2 (`main.tex:735-740`):
    `ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier`,
    `comap_ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier`.
  - Corollary 4.3 (`main.tex:746-753`): `orthogonal_range_toeplitz_eq_ker_toeplitz_star`,
    `exists_isInnerMultiplier_mul_isOuterMultiplier_of_mem_hardyMultiplierAlgebra`,
    `ker_transposedPairedOp_eq_orthogonal_range_toeplitz_of_star_eq`,
    `ker_transposedPairedOp_eq_orthogonal_range_toeplitz_of_coanalytic`,
    `ker_transposedPairedOp_star_one_eq_orthogonal_range_toeplitz`,
    `errata_cor_4_3_counterexample`.
  - Proposition 4.4 (`\label{prop:17jul4.4}`, `main.tex:759-768`):
    `ker_transposedPairedOp_inf_hardySubmodule_eq`,
    `comap_hardySubmodule_ker_transposedPairedOp_eq`,
    `ker_transposedPairedOp_inf_orthogonal_eq`, `comap_orthogonal_ker_transposedPairedOp_eq`.
  - Lemma 4.5 (`\label{prop:17jul4.5}`, `main.tex:772-783`): proved in `DilationAndBezout.lean` as
    `exists_coanalyticOuter_of_ker_transposedPairedOp_ne_bot` and
    `exists_outer_of_ker_transposedPairedOp_ne_bot`.
  - Proposition 4.6 (`\label{prop:17jul4.6}`, `main.tex:785-805`):
    `ker_transposedPairedOp_le_hardySubmodule_iff_eq_inf`,
    `ker_transposedPairedOp_le_hardySubmodule_of_exists_outer_div`,
    `ker_transposedPairedOp_le_hardySubmodule_iff`,
    `ker_transposedPairedOp_le_hardySubmodule_iff_memLp_div`,
    `ker_transposedPairedOp_le_hardySubmodule_iff_bot_or`, `errata_prop_4_6_counterexample`.
  - Proposition 4.7, coanalytic analogues, and Eq. (4.9) (`\label{eq:17jul4.10}`,
    `main.tex:807-830`): `hardySubmodule_le_ker_transposedPairedOp_iff`,
    `hardySubmodule_eq_ker_transposedPairedOp_iff`, `orthogonal_le_ker_transposedPairedOp_iff`,
    `orthogonal_eq_ker_transposedPairedOp_iff`,
    `ker_transposedPairedOp_le_orthogonal_iff_eq_inf`,
    `ker_transposedPairedOp_le_orthogonal_of_exists_coanalyticOuter_div`,
    `ker_transposedPairedOp_le_orthogonal_iff`,
    `ker_transposedPairedOp_le_orthogonal_iff_memLp_div`,
    `ker_transposedPairedOp_le_orthogonal_iff_bot_or`,
    `ker_transposedPairedOp_star_outer_inner_eq`.

## Formalization Notes

- Corollary 4.3 (`main.tex:746-749`) writes `\ker S_{a,b}` instead of `\ker \Sigma_{a,b}` (and
  requires $a \ne 0$ for the inner factor of $\bar a$ to be defined, since $\ker \Sigma_{0,b} =
  H^2_+$ when $b$ is outer). Indeed, for the nondegenerate pair $(a, b) = (\bar z, 1)$ with
  $a \in \overline{H^\infty}$, $b = 1 \in H^\infty$ outer, and inner factor $\theta = z$ of
  $\bar a = z$, the element $1 - \bar z$ lies in $\ker S_{a,b} \setminus H^2_+$, so
  $\ker S_{a,b} \ne K_z$ (`errata_cor_4_3_counterexample`), whereas $\ker \Sigma_{a,b} = K_z$
  (`ker_transposedPairedOp_eq_orthogonal_range_toeplitz_of_coanalytic`).
- Proposition 4.6 (`\label{prop:17jul4.6}`, `main.tex:785-789`) asserts that
  $\ker \Sigma_{a,b} \subseteq H^2_+$ holds if and only if there exists an outer function
  $\psi^o_+ \in H^2_+$ with $\psi^o_+ / b \in H^2_+$. While the backward implication holds
  unconditionally (`ker_transposedPairedOp_le_hardySubmodule_of_exists_outer_div`), the forward
  implication omits the nontriviality hypothesis $\ker \Sigma_{a,b} \ne \{0\}$ (used when citing
  Lemma 4.5 in the proof at `main.tex:801`). For the nondegenerate pair $(a, b) = (z^2, z)$,
  $\ker \Sigma_{a,b} = \{0\} \subseteq H^2_+$, yet no outer $\psi^o_+ \in H^2_+$ satisfies
  $\psi^o_+ / z \in H^2_+$ (`errata_prop_4_6_counterexample`). Assuming
  $\ker \Sigma_{a,b} \ne \{0\}$ (with $b \ne 0$ a.e.), the equivalence holds sharply
  (`ker_transposedPairedOp_le_hardySubmodule_iff` and
  `ker_transposedPairedOp_le_hardySubmodule_iff_bot_or`), and analogously for $H^2_-$.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_14120

open Filter MeasureTheory Submodule TauCeti CircleHardy ContinuousLinearMap
open scoped ENNReal ComplexConjugate InnerProductSpace

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)
private abbrev L2T := Lp ℂ 2 μT
private abbrev LinfT := Lp ℂ ∞ μT

/-! ### Private Algebraic and Measure Helpers -/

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

private lemma coe_toeplitz_hardyBasis_zero_ae {a : LinfT} (ha : a ∈ hardyMultiplierAlgebra) :
    ((toeplitz a (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] ⇑a := by
  rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra ha, Lp.multiplicationOperator_apply,
    coe_hardyBasis, coe_fourierBasis, Nat.cast_zero]
  filter_upwards [coeFn_lpSMul_ae a (fourierLp (T := 1) 2 0), coeFn_fourierLp (T := 1) 2 0]
    with t ht h0
  rw [ht, h0, fourier_zero, mul_one]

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

private lemma star_mul_linf (x y : LinfT) : star (x * y) = star x * star y := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (x * y), Lp.coeFn_mul x y, Lp.coeFn_mul (star x) (star y),
    Lp.coeFn_star x, Lp.coeFn_star y] with t hst hmul hmul2 hsx hsy
  rw [hst, Pi.star_apply, hmul, Pi.mul_apply, star_mul', hmul2, Pi.mul_apply, hsx, hsy,
    Pi.star_apply, Pi.star_apply, mul_comm]

private lemma star_mul_self_of_ae_norm_eq_one {θ : LinfT} (h : ∀ᵐ t ∂μT, ‖θ t‖ = 1) :
    star θ * θ = 1 := Lp.ext <| by
  filter_upwards [h, Lp.coeFn_mul (star θ) θ, Lp.coeFn_star θ, Lp.coeFn_one (E := ℂ) (μ := μT)]
    with t ht hm hst h1
  rw [hm, Pi.mul_apply, hst, Pi.star_apply, h1, Pi.one_apply, RCLike.star_def, Complex.conj_mul',
    ht, Complex.ofReal_one, one_pow]

private lemma l2ConjFlip_mem_hardySubmodule_iff (f : L2T) :
    l2ConjFlip f ∈ hardySubmodule ↔ f ∈ hardySubmoduleᗮ := by
  rw [← starProjection_orthogonal_eq_zero_iff, ← starProjection_eq_zero_iff,
    (starProjection_l2ConjFlip f).2]
  constructor
  · intro h
    have h0 := congrArg l2ConjFlip h
    rwa [l2ConjFlip_involutive, l2ConjFlip_def, star_zero, lpSMul_zero] at h0
  · intro h
    rw [h, l2ConjFlip_def, star_zero, lpSMul_zero]

private lemma l2ConjFlip_mem_orthogonal_iff (f : L2T) :
    l2ConjFlip f ∈ hardySubmoduleᗮ ↔ f ∈ hardySubmodule := by
  have h := l2ConjFlip_mem_hardySubmodule_iff (l2ConjFlip f)
  rwa [l2ConjFlip_involutive, Iff.comm] at h

private lemma l2ConjFlip_mem_ker_transposedPairedOp_iff (a b : LinfT) (f : L2T) :
    l2ConjFlip f ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      f ∈ LinearMap.ker (transposedPairedOp (star b) (star a)).toLinearMap := by
  have hsmul : ∀ (c : LinfT) (g : L2T), c • l2ConjFlip g = l2ConjFlip (star c • g) := by
    intro c g
    rw [l2ConjFlip_def, l2ConjFlip_def, star_lpSMul, star_star, lpSMul_lpSMul, lpSMul_lpSMul,
      mul_comm c]
  have hflip0 : ∀ g : L2T, l2ConjFlip g = 0 ↔ g = 0 := fun g ↦ ⟨fun h ↦ by
    have h0 := congrArg l2ConjFlip h
    rwa [l2ConjFlip_involutive, l2ConjFlip_def, star_zero, lpSMul_zero] at h0,
    fun h ↦ by rw [h, l2ConjFlip_def, star_zero, lpSMul_zero]⟩
  rw [mem_ker_transposedPairedOp_iff, mem_ker_transposedPairedOp_iff, hsmul a f, hsmul b f,
    (starProjection_l2ConjFlip _).1, (starProjection_l2ConjFlip _).2, hflip0, hflip0, and_comm]

/-! ### 1. Transposed Paired Kernel Characterizations (Eqs. (4.1)–(4.3)) -/

section TransposedKernelBasics

/-- Explicit existential characterization (4.2) of $\ker \Sigma_{a,b}$: $\varphi \in \ker
\Sigma_{a,b}$ if and only if $a \varphi = \psi_-$ for some $\psi_- \in H^2_-$ and
$b \varphi = \psi_+$ for some $\psi_+ \in H^2_+$. -/
theorem mem_ker_transposedPairedOp_iff_exists_mem
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      (∃ ψ_m ∈ hardySubmoduleᗮ, a • φ = ψ_m) ∧
        (∃ ψ_p ∈ hardySubmodule, b • φ = ψ_p) := by
  rw [mem_ker_transposedPairedOp_iff, starProjection_eq_zero_iff,
    starProjection_orthogonal_eq_zero_iff]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨⟨a • φ, ha, rfl⟩, ⟨b • φ, hb, rfl⟩⟩
  · rintro ⟨⟨_, hm, heq_m⟩, ⟨_, hp, heq_p⟩⟩
    exact ⟨heq_m ▸ hm, heq_p ▸ hp⟩

/-- Division characterization (4.3) of $\ker \Sigma_{a,b}$ when $a, b \ne 0$ almost everywhere:
$\varphi \in \ker \Sigma_{a,b}$ if and only if $\varphi = a^{-1} \psi_- = b^{-1} \psi_+$ almost
everywhere for some $\psi_- \in H^2_-$ and $\psi_+ \in H^2_+$. -/
theorem mem_ker_transposedPairedOp_iff_div_mem
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      (∃ ψ_m : ↥hardySubmoduleᗮ,
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          φ t = (a t)⁻¹ * (ψ_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) ∧
      (∃ ψ_p : HardySpace,
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          φ t = (b t)⁻¹ * (ψ_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t) := by
  rw [mem_ker_transposedPairedOp_iff_exists_mem]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨ψ_m, hψ_m, heq⟩
      refine ⟨⟨ψ_m, hψ_m⟩, ?_⟩
      have hae : ((a • φ : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] ψ_m := by rw [heq]
      filter_upwards [ha, hae, coeFn_lpSMul_ae a φ] with t hat h1 h2
      rw [h2] at h1
      calc φ t = (a t)⁻¹ * (a t * φ t) := by rw [← mul_assoc, inv_mul_cancel₀ hat, one_mul]
        _ = (a t)⁻¹ * ψ_m t := by rw [h1]
    · rintro ⟨ψ_m, hdiv⟩
      refine ⟨(ψ_m : L2T), ψ_m.2, Lp.ext ?_⟩
      filter_upwards [ha, hdiv, coeFn_lpSMul_ae a φ] with t hat h1 h2
      rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ hat, one_mul]
  · constructor
    · rintro ⟨ψ_p, hψ_p, heq⟩
      refine ⟨⟨ψ_p, hψ_p⟩, ?_⟩
      have hae : ((b • φ : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] ψ_p := by rw [heq]
      filter_upwards [hb, hae, coeFn_lpSMul_ae b φ] with t hbt h1 h2
      rw [h2] at h1
      calc φ t = (b t)⁻¹ * (b t * φ t) := by rw [← mul_assoc, inv_mul_cancel₀ hbt, one_mul]
        _ = (b t)⁻¹ * ψ_p t := by rw [h1]
    · rintro ⟨ψ_p, hdiv⟩
      refine ⟨(ψ_p : L2T), ψ_p.2, Lp.ext ?_⟩
      filter_upwards [hb, hdiv, coeFn_lpSMul_ae b φ] with t hbt h1 h2
      rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ hbt, one_mul]

end TransposedKernelBasics

/-! ### 2. Quotient Toeplitz Relation (Proposition 4.1 and Eq. (4.4)) -/

section QuotientToeplitzBridge

/-- Proposition 4.1 (i) (algebraic form): when $b \ne 0$ almost everywhere on $\mathbb{T}$,
$\varphi \in \ker \Sigma_{a,b}$ if and only if $b \varphi = f$ for some $f \in \ker T_{a/b}$. -/
theorem mem_ker_transposedPairedOp_iff_quotientToeplitzKer
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      ∃ f ∈ quotientToeplitzKer a b,
        (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = b • φ := by
  constructor
  · intro hφ
    obtain ⟨⟨ψ_m, hψ_m, heq_m⟩, ⟨ψ_p, hψ_p, heq_p⟩⟩ :=
      mem_ker_transposedPairedOp_iff_exists_mem.mp hφ
    let f : HardySpace := ⟨ψ_p, hψ_p⟩
    refine ⟨f, (mem_quotientToeplitzKer_iff_exists_orthogonal hb).mpr ⟨-ψ_m,
      hardySubmoduleᗮ.neg_mem hψ_m, ?_⟩, heq_p.symm⟩
    rw [show (f : L2T) = b • φ from heq_p.symm, lpSMul_neg, ← heq_m, lpSMul_lpSMul,
      lpSMul_lpSMul, mul_comm a b, add_neg_cancel]
  · rintro ⟨f, hf, hbf⟩
    obtain ⟨g, hg_orth, heq⟩ := (mem_quotientToeplitzKer_iff_exists_orthogonal hb).mp hf
    rw [mem_ker_transposedPairedOp_iff_exists_mem]
    refine ⟨⟨-g, hardySubmoduleᗮ.neg_mem hg_orth, ?_⟩, ⟨(f : L2T), f.2, hbf.symm⟩⟩
    have hmul : b • (a • φ + g) = 0 := by
      rw [lpSMul_add, lpSMul_lpSMul, mul_comm b a, ← lpSMul_lpSMul, ← hbf, heq]
    have h0 := (lpSMul_eq_zero_iff_of_ae_ne_zero hb _).mp hmul
    exact eq_neg_of_add_eq_zero_left h0

/-- Proposition 4.1 (i) (pointwise quotient form): when $b \ne 0$ almost everywhere,
$\varphi \in \ker \Sigma_{a,b}$ if and only if $\varphi = b^{-1} f$ almost everywhere for some
$f \in \ker T_{a/b}$. -/
theorem mem_ker_transposedPairedOp_iff_div_quotientToeplitzKer
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      ∃ f ∈ quotientToeplitzKer a b,
        ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          φ t = (b t)⁻¹ * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t := by
  rw [mem_ker_transposedPairedOp_iff_quotientToeplitzKer hb]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ⟨fun hbf ↦ ?_, fun hdiv ↦ Lp.ext ?_⟩
  · have hbf_ae : ((f : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] (b • φ : L2T) := by rw [hbf]
    filter_upwards [hb, hbf_ae, coeFn_lpSMul_ae b φ] with t hbt h1 h2
    rw [h2] at h1
    calc φ t = (b t)⁻¹ * (b t * φ t) := by rw [← mul_assoc, inv_mul_cancel₀ hbt, one_mul]
      _ = (b t)⁻¹ * (f : L2T) t := by rw [h1]
  · filter_upwards [hb, hdiv, coeFn_lpSMul_ae b φ] with t hbt h1 h2
    rw [h2, h1, ← mul_assoc, mul_inv_cancel₀ hbt, one_mul]

/-- Proposition 4.1 (i) (`MemLp` realization): if $b \ne 0$ almost everywhere and
$f \in \ker T_{a/b}$ satisfies $b^{-1} f \in L^2(\mathbb{T})$, then $b^{-1} f \in \ker
\Sigma_{a,b}$. -/
theorem toLp_inv_mul_mem_ker_transposedPairedOp_of_mem_quotientToeplitzKer
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    {f : HardySpace} (hf : f ∈ quotientToeplitzKer a b)
    (hmem : MemLp (fun t ↦ (b t)⁻¹ * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
      2 (AddCircle.haarAddCircle (T := 1))) :
    hmem.toLp _ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap := by
  refine (mem_ker_transposedPairedOp_iff_div_quotientToeplitzKer hb).mpr ⟨f, hf, ?_⟩
  filter_upwards [hmem.coeFn_toLp] with t ht
  exact ht

/-- Proposition 4.1 (i) (`L^2`-intersection form): $\ker \Sigma_{a,b} = (\frac{1}{b} \ker
T_{a/b}) \cap L^2(\mathbb{T})$ when $b \ne 0$ almost everywhere. -/
theorem mem_ker_transposedPairedOp_iff_memLp_quotientToeplitzKer
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    {φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    φ ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      ∃ f ∈ quotientToeplitzKer a b,
        ∃ hmem : MemLp (fun t ↦ (b t)⁻¹ * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
          2 (AddCircle.haarAddCircle (T := 1)), φ = hmem.toLp _ := by
  constructor
  · intro hφ
    obtain ⟨f, hf, hdiv⟩ := (mem_ker_transposedPairedOp_iff_div_quotientToeplitzKer hb).mp hφ
    have hmem : MemLp (fun t ↦ (b t)⁻¹ * (f : L2T) t) 2 μT := (Lp.memLp φ).ae_eq hdiv
    refine ⟨f, hf, hmem, Lp.ext ?_⟩
    filter_upwards [hdiv, hmem.coeFn_toLp] with t h1 h2
    exact h1.trans h2.symm
  · rintro ⟨f, hf, hmem, rfl⟩
    exact toLp_inv_mul_mem_ker_transposedPairedOp_of_mem_quotientToeplitzKer hb hf hmem

/-- Proposition 4.1 (ii) (general inclusion): unconditionally,
$b \ker \Sigma_{a,b} \subseteq \ker T_{a/b}$ inside $L^2(\mathbb{T})$. -/
theorem map_mul_ker_transposedPairedOp_le_quotientToeplitzKer
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (LinearMap.ker (transposedPairedOp a b).toLinearMap).map
        (Lp.multiplicationOperator (E := ℂ) b).toLinearMap ≤
      (quotientToeplitzKer a b).map hardySubmodule.subtype := by
  rintro _ ⟨φ, hφ, rfl⟩
  rw [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]
  obtain ⟨_, ψ_p, hψ_p, hbp⟩ := mem_ker_transposedPairedOp_iff_exists_mem.mp hφ
  let f : HardySpace := ⟨ψ_p, hψ_p⟩
  have hbf : b • φ = (f : L2T) := hbp
  by_cases hf0 : f = 0
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero, hbf, hf0, ZeroMemClass.coe_zero]
  · have hb_ae : ∀ᵐ t ∂μT, b t ≠ 0 := by
      filter_upwards [HardySpace.ae_ne_zero hf0,
        (show ((f : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] (b • φ : L2T) by rw [hbf]),
        coeFn_lpSMul_ae b φ] with t hft h1 h2
      rw [h1, h2] at hft
      exact left_ne_zero_of_mul hft
    obtain ⟨f', hf', hf'eq⟩ := (mem_ker_transposedPairedOp_iff_quotientToeplitzKer hb_ae).mp hφ
    exact ⟨f', hf', hf'eq⟩

/-- Proposition 4.1 (ii) (unit equality, Eq. (4.3)): when $b \in (L^\infty(\mathbb{T}))^\times$,
$b \ker \Sigma_{a,b} = \ker T_{a/b}$ inside $L^2(\mathbb{T})$. -/
theorem map_mul_ker_transposedPairedOp_eq_quotientToeplitzKer_of_isUnit
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (b : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
    (LinearMap.ker (ContinuousLinearMap.toLinearMap
        (transposedPairedOp a (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))))).map
        (ContinuousLinearMap.toLinearMap (Lp.multiplicationOperator (E := ℂ)
          (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))) =
      (quotientToeplitzKer a (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))).map
        hardySubmodule.subtype := by
  have hb_ae : ∀ᵐ t ∂μT, (b : LinfT) t ≠ 0 := by
    have hmul : (((↑b⁻¹ : LinfT) * (b : LinfT) : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
        ((1 : LinfT) : UnitAddCircle → ℂ) := by
      rw [b.inv_mul]
    filter_upwards [hmul, Lp.coeFn_mul (↑b⁻¹ : LinfT) (b : LinfT),
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t h1 h2 h3
    rw [h2, Pi.mul_apply, h3, Pi.one_apply] at h1
    exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  refine le_antisymm (map_mul_ker_transposedPairedOp_le_quotientToeplitzKer a (b : LinfT)) ?_
  rintro _ ⟨f, hf, rfl⟩
  let φ : L2T := (↑b⁻¹ : LinfT) • (f : L2T)
  have hφ_ker : φ ∈ LinearMap.ker (transposedPairedOp a (b : LinfT)).toLinearMap := by
    refine (mem_ker_transposedPairedOp_iff_quotientToeplitzKer hb_ae).mpr ⟨f, hf, ?_⟩
    dsimp only [φ]
    rw [lpSMul_lpSMul, b.mul_inv, one_lpSMul]
  refine ⟨φ, hφ_ker, ?_⟩
  rw [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]
  dsimp only [φ]
  rw [lpSMul_lpSMul, b.mul_inv, one_lpSMul]
  rfl

/-- Bridge connecting `quotientToeplitzKer a b` and `kerTransposedEquivKerToeplitz a b` when
$b \in (L^\infty(\mathbb{T}))^\times$. -/
theorem quotientToeplitzKer_eq_ker_toeplitz_of_isUnit
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (b : (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))ˣ) :
    quotientToeplitzKer a (b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      LinearMap.ker (toeplitz
        ((↑b⁻¹ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) * a)).toLinearMap := by
  have hb_ae : ∀ᵐ t ∂μT, (b : LinfT) t ≠ 0 := by
    have hmul : (((↑b⁻¹ : LinfT) * (b : LinfT) : LinfT) : UnitAddCircle → ℂ) =ᵐ[μT]
        ((1 : LinfT) : UnitAddCircle → ℂ) := by
      rw [b.inv_mul]
    filter_upwards [hmul, Lp.coeFn_mul (↑b⁻¹ : LinfT) (b : LinfT),
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t h1 h2 h3
    rw [h2, Pi.mul_apply, h3, Pi.one_apply] at h1
    exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have ha_eq : a = ((↑b⁻¹ : LinfT) * a) * (b : LinfT) := by
    rw [mul_comm (↑b⁻¹ : LinfT) a, mul_assoc, b.inv_mul, mul_one]
  conv_lhs => rw [ha_eq]
  exact quotientToeplitzKer_mul_right ((↑b⁻¹ : LinfT) * a) hb_ae

/-- Every unit $b \in (H^\infty(\mathbb{T}))^\times$ is an outer multiplier. -/
theorem isOuterMultiplier_of_isUnit_hardyMultiplierAlgebra
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    (hb_unit : IsUnit (⟨b, hb⟩ : hardyMultiplierAlgebra)) :
    IsOuterMultiplier b := by
  let u : hardyMultiplierAlgebraˣ := hb_unit.unit
  let b_inv_sub : hardyMultiplierAlgebra := (u⁻¹ : hardyMultiplierAlgebraˣ)
  have hmul : b * b_inv_sub.1 = 1 := by
    have hu : (u : hardyMultiplierAlgebra) * b_inv_sub = 1 := u.mul_inv
    have hv : ((u : hardyMultiplierAlgebra) : LinfT) * b_inv_sub.1 = 1 :=
      congrArg Subtype.val hu
    have hb_eq : ((u : hardyMultiplierAlgebra) : LinfT) = b :=
      congrArg Subtype.val hb_unit.unit_spec
    exact hb_eq ▸ hv
  have hprod : IsOuterMultiplier (b * b_inv_sub.1) := hmul ▸ isOuterMultiplier_one
  exact ((isOuterMultiplier_mul_iff hb b_inv_sub.2).mp hprod).1

end QuotientToeplitzBridge

/-! ### 3. Proposition 4.2, Corollary 4.3, Model Spaces, and Erratum -/

section OuterAndModelSpaceRealizations

/-- Proposition 4.2: every Toeplitz kernel $\ker T_a$ equals $\ker \Sigma_{a,b}$ for any outer
multiplier $b \in H^\infty(\mathbb{T})$. -/
theorem ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : IsOuterMultiplier b) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap =
      (LinearMap.ker (toeplitz a).toLinearMap).map hardySubmodule.subtype := by
  ext φ
  rw [Submodule.mem_map]
  constructor
  · intro hφ
    obtain ⟨hp, hq⟩ := mem_ker_transposedPairedOp_iff.mp hφ
    have hφ_h : φ ∈ hardySubmodule :=
      mem_hardySubmodule_of_isOuterMultiplier_smul_mem hb
        (starProjection_orthogonal_eq_zero_iff.mp hq)
    refine ⟨⟨φ, hφ_h⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff]
    exact starProjection_eq_zero_iff.mp hp
  · rintro ⟨f, hf, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff] at hf
    refine mem_ker_transposedPairedOp_iff.mpr
      ⟨starProjection_eq_zero_iff.mpr hf, starProjection_orthogonal_eq_zero_iff.mpr ?_⟩
    exact smul_mem_hardySubmodule_of_mem hb.mem_hardyMultiplierAlgebra f.2

/-- Subspace form in `HardySpace` of Proposition 4.2: for an outer multiplier $b$, the
restriction of $\ker \Sigma_{a,b}$ to `HardySpace` is $\ker T_a$. -/
theorem comap_ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : IsOuterMultiplier b) :
    (LinearMap.ker (transposedPairedOp a b).toLinearMap).comap hardySubmodule.subtype =
      LinearMap.ker (toeplitz a).toLinearMap := by
  rw [ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier a hb]
  exact Submodule.comap_map_eq_of_injective Subtype.val_injective _

/-- Equation (4.4): when $b \in (H^\infty(\mathbb{T}))^\times$, $\ker \Sigma_{a,b} = \ker T_a$. -/
theorem ker_transposedPairedOp_eq_ker_toeplitz_of_isUnit
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hb : b ∈ hardyMultiplierAlgebra)
    (hb_unit : IsUnit (⟨b, hb⟩ : hardyMultiplierAlgebra)) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap =
      (LinearMap.ker (toeplitz a).toLinearMap).map hardySubmodule.subtype :=
  ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier a
    (isOuterMultiplier_of_isUnit_hardyMultiplierAlgebra hb hb_unit)

/-- Model-space kernel identity $K_\theta = (\mathrm{ran}(T_\theta))^\perp = \ker T_{\bar \theta}$
for any $\theta \in L^\infty(\mathbb{T})$. -/
theorem orthogonal_range_toeplitz_eq_ker_toeplitz_star
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (LinearMap.range (toeplitz θ).toLinearMap)ᗮ =
      LinearMap.ker (toeplitz (star θ)).toLinearMap := by
  ext f
  rw [Submodule.mem_orthogonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hf
    have h0 : ⟪toeplitz (star θ) f, toeplitz (star θ) f⟫_ℂ = 0 := by
      have h' := hf (toeplitz θ (toeplitz (star θ) f)) ⟨toeplitz (star θ) f, rfl⟩
      rwa [← ContinuousLinearMap.adjoint_inner_right, adjoint_toeplitz] at h'
    exact inner_self_eq_zero.mp h0
  · rintro hf _ ⟨g, rfl⟩
    change ⟪toeplitz θ g, f⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_toeplitz, hf, inner_zero_right]

/-- Inner–outer factorization in $H^\infty(\mathbb{T})$: every nonzero $h \in H^\infty(\mathbb{T})$
factors as $h = \theta \cdot O$ with an inner multiplier $\theta$ and an outer multiplier
$O \in H^\infty(\mathbb{T})$. -/
theorem exists_isInnerMultiplier_mul_isOuterMultiplier_of_mem_hardyMultiplierAlgebra
    {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ hardyMultiplierAlgebra)
    (hne : h ≠ 0) :
    ∃ θ O : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsInnerMultiplier θ ∧ IsOuterMultiplier O ∧ h = θ * O := by
  let f : HardySpace := toeplitz h (hardyBasis 0)
  have hf_ae : ((f : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] ⇑h := coe_toeplitz_hardyBasis_zero_ae hh
  have hf_ne : f ≠ 0 := fun h0 ↦ hne <| Lp.eq_zero_iff_ae_eq_zero.mpr <| by
    have h0' : ((f : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℂ 2 μT
    exact hf_ae.symm.trans h0'
  obtain ⟨θ, O_h, hθ, hO_h, hfac⟩ := exists_inner_outer_factorization hf_ne
  have hf_smul : (f : L2T) = θ • (O_h : L2T) := by
    rw [hfac, coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
      Lp.multiplicationOperator_apply]
  have hh_bd : ∀ᵐ t ∂μT, ‖h t‖ ≤ ‖h‖ := by
    simpa [Lp.norm_def, toReal_eLpNorm] using ae_le_lpNorm_exponent_top (Lp.memLp h)
  have hO_bd : ∀ᵐ t ∂μT, ‖(O_h : L2T) t‖ ≤ ‖h‖ := by
    have hf_eq_smul : ((f : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] (θ • (O_h : L2T) : L2T) := by
      rw [hf_smul]
    filter_upwards [hf_ae, hf_eq_smul, coeFn_lpSMul_ae θ (O_h : L2T), hθ.ae_norm_eq_one, hh_bd]
      with t hft hfst hsmul hθ1 hbd
    have hpt : h t = θ t * (O_h : L2T) t := hft.symm.trans (hfst.trans hsmul)
    calc ‖(O_h : L2T) t‖ = 1 * ‖(O_h : L2T) t‖ := (one_mul _).symm
      _ = ‖θ t‖ * ‖(O_h : L2T) t‖ := by rw [hθ1]
      _ = ‖h t‖ := by rw [hpt, norm_mul]
      _ ≤ ‖h‖ := hbd
  have hO_mem : MemLp (O_h : L2T) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) ‖h‖ hO_bd
  let O : LinfT := hO_mem.toLp (O_h : L2T)
  have hO_alg : O ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    rw [fourierCoeff_congr_ae hO_mem.coeFn_toLp]
    exact HardySpace.fourierCoeff_eq_zero O_h hn
  have hO_toe : toeplitz O (hardyBasis 0) = O_h := Subtype.ext <| Lp.ext <| by
    filter_upwards [coe_toeplitz_hardyBasis_zero_ae hO_alg, hO_mem.coeFn_toLp] with t h1 h2
    exact h1.trans h2
  have hO_outer : IsOuterMultiplier O := isOuterMultiplier_iff.mpr ⟨hO_alg, hO_toe ▸ hO_h⟩
  refine ⟨θ, O, hθ, hO_outer, Lp.ext ?_⟩
  have hf_eq_smul : ((f : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] (θ • (O_h : L2T) : L2T) := by
    rw [hf_smul]
  filter_upwards [hf_ae, hf_eq_smul, coeFn_lpSMul_ae θ (O_h : L2T), hO_mem.coeFn_toLp,
    Lp.coeFn_mul θ O] with t hft hfst hsmul hO_ae hmul
  rw [hmul, Pi.mul_apply]
  dsimp only [O]
  rw [hO_ae, ← hsmul, ← hfst, hft]

/-- Corollary 4.3 (explicit factorization form): if $\bar a = \theta O$ with an outer multiplier
$O$ and $b$ is an outer multiplier, then $\ker \Sigma_{a,b} = K_\theta$. -/
theorem ker_transposedPairedOp_eq_orthogonal_range_toeplitz_of_star_eq
    {a b θ O : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : IsOuterMultiplier b) (hO : IsOuterMultiplier O) (hfac : star a = θ * O) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap =
      ((LinearMap.range (toeplitz θ).toLinearMap)ᗮ).map hardySubmodule.subtype := by
  rw [ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier a hb,
    orthogonal_range_toeplitz_eq_ker_toeplitz_star θ]
  congr 1
  have ha : a = star O * star θ := by
    rw [← star_mul_linf, mul_comm O θ, ← hfac, star_star]
  have hO_coan : IsCoanalyticOuterMultiplier (star O) := by
    rwa [isCoanalyticOuterMultiplier_iff, star_star]
  ext f
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff,
    LinearMap.mem_ker, ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff, ha,
    ← lpSMul_lpSMul]
  exact ⟨fun hmem ↦ mem_hardySubmodule_orthogonal_of_isCoanalyticOuterMultiplier_smul_mem hO_coan
      hmem,
    fun hmem ↦ smul_mem_orthogonal_of_mem_coanalytic hO_coan.mem_coanalyticMultiplierSubalgebra
      hmem⟩

/-- Corollary 4.3 (existence form): if $a \in \overline{H^\infty}$ is nonzero and $b \in H^\infty$
is outer, then $\ker \Sigma_{a,b} = K_\theta$ where $\theta$ is the inner factor of $\bar a$. -/
theorem ker_transposedPairedOp_eq_orthogonal_range_toeplitz_of_coanalytic
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ coanalyticMultiplierSubalgebra) (ha_ne : a ≠ 0) (hb : IsOuterMultiplier b) :
    ∃ θ O : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)),
      IsInnerMultiplier θ ∧ IsOuterMultiplier O ∧ star a = θ * O ∧
        LinearMap.ker (transposedPairedOp a b).toLinearMap =
          ((LinearMap.range (toeplitz θ).toLinearMap)ᗮ).map hardySubmodule.subtype := by
  have ha_star : star a ∈ hardyMultiplierAlgebra :=
    (mem_coanalyticMultiplierSubalgebra_iff_star a).mp ha
  have ha_star_ne : star a ≠ 0 := fun h0 ↦ ha_ne (star_eq_zero.mp h0)
  obtain ⟨θ, O, hθ, hO, hfac⟩ :=
    exists_isInnerMultiplier_mul_isOuterMultiplier_of_mem_hardyMultiplierAlgebra ha_star ha_star_ne
  exact ⟨θ, O, hθ, hO, hfac,
    ker_transposedPairedOp_eq_orthogonal_range_toeplitz_of_star_eq hb hO hfac⟩

/-- Equation (4.6) (particular case of Corollary 4.3): for every $\theta \in L^\infty(\mathbb{T})$,
$K_\theta = \ker \Sigma_{\bar \theta, 1}$. -/
theorem ker_transposedPairedOp_star_one_eq_orthogonal_range_toeplitz
    (θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearMap.ker (transposedPairedOp (star θ) 1).toLinearMap =
      ((LinearMap.range (toeplitz θ).toLinearMap)ᗮ).map hardySubmodule.subtype := by
  rw [ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier (star θ) isOuterMultiplier_one,
    orthogonal_range_toeplitz_eq_ker_toeplitz_star]

/-- Errata counterexample for Corollary 4.3 (`main.tex:746-749`): the literal text writes
$\ker S_{a,b}$ instead of $\ker \Sigma_{a,b}$. Taking the nondegenerate pair $(a, b) = (\bar z, 1)$
with $a \in \overline{H^\infty}$, $b = 1 \in H^\infty$ outer, and inner factor $\theta = z$ of
$\bar a = z$, the element $w = 1 - \bar z$ belongs to $\ker S_{a,b} \setminus H^2_+$, so
$\ker S_{a,b} \ne K_z$. -/
theorem errata_cor_4_3_counterexample :
    let a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ (-1)
    let b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := 1
    let w : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      (hardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) -
        (negativeHardyBasis 0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
    a ∈ coanalyticMultiplierSubalgebra ∧ IsOuterMultiplier b ∧ IsNondegeneratePair a b ∧
      IsInnerMultiplier (fourierLp (T := 1) ∞ 1) ∧ star a = fourierLp (T := 1) ∞ 1 * 1 ∧
      w ∈ LinearMap.ker (pairedOp a b).toLinearMap ∧ w ∉ hardySubmodule ∧
      LinearMap.ker (pairedOp a b).toLinearMap ≠
        ((LinearMap.range (toeplitz (fourierLp (T := 1) ∞ 1)).toLinearMap)ᗮ).map
          hardySubmodule.subtype := by
  intro a b w
  have ha_coan : a ∈ coanalyticMultiplierSubalgebra :=
    (fourierLp_mem_coanalyticMultiplierSubalgebra_iff (-1)).mpr (by omega)
  have hb_outer : IsOuterMultiplier b := isOuterMultiplier_one
  have hz_inner : IsInnerMultiplier (fourierLp (T := 1) ∞ 1) :=
    isInnerMultiplier_fourierLp_natCast 1
  have hstar_a : star a = fourierLp (T := 1) ∞ 1 * 1 := by
    rw [mul_one, show a = fourierLp (T := 1) ∞ (-1) from rfl, star_fourierLp, neg_neg]
  have ha_ne_ae : ∀ᵐ t ∂μT, a t ≠ 0 := by
    filter_upwards [coeFn_fourierLp (T := 1) ∞ (-1)] with t ht
    rw [ht]
    exact fourier_apply_ne_zero (-1) t
  have hb_ne_ae : ∀ᵐ t ∂μT, b t ≠ 0 := by
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht
    rw [ht, Pi.one_apply]
    exact one_ne_zero
  have hd_alg : (fourierLp (T := 1) ∞ 1 - 1 : LinfT) ∈ hardyMultiplierAlgebra :=
    sub_mem ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one)
      (one_mem hardyMultiplierAlgebra)
  have hd_ne : (fourierLp (T := 1) ∞ 1 - 1 : LinfT) ≠ 0 := fun h0 ↦ by
    have h1 : (fourierLp (T := 1) ∞ 1 : LinfT) = fourierLp (T := 1) ∞ 0 := by
      rw [sub_eq_zero.mp h0]
      apply Lp.ext
      filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT), coeFn_fourierLp (T := 1) ∞ 0]
        with t h1 h0
      rw [h1, Pi.one_apply, h0, fourier_zero]
    have hfc := congrArg (fun f : LinfT ↦ fourierCoeff (f : UnitAddCircle → ℂ) 1) h1
    rw [fourierCoeff_fourierLp, fourierCoeff_fourierLp] at hfc
    norm_num at hfc
  have htoe_ne : toeplitz (fourierLp (T := 1) ∞ 1 - 1) (hardyBasis 0) ≠ 0 := fun h0 ↦ hd_ne <| by
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    have h0' : ((toeplitz (fourierLp (T := 1) ∞ 1 - 1) (hardyBasis 0) : HardySpace) : L2T)
        =ᵐ[μT] 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℂ 2 μT
    exact (coe_toeplitz_hardyBasis_zero_ae hd_alg).symm.trans h0'
  have hab_ae : ∀ᵐ t ∂μT, a t ≠ b t := by
    filter_upwards [HardySpace.ae_ne_zero htoe_ne, coe_toeplitz_hardyBasis_zero_ae hd_alg,
      Lp.coeFn_sub (fourierLp (T := 1) ∞ 1) 1, coeFn_fourierLp (T := 1) ∞ 1,
      coeFn_fourierLp (T := 1) ∞ (-1), Lp.coeFn_one (E := ℂ) (μ := μT)]
      with t hnz htoe hsub hz hn1 h1 hab
    apply hnz
    rw [hn1, h1, Pi.one_apply] at hab
    have hst : fourier (T := 1) 1 t = 1 := by
      have hc := congrArg star hab
      rwa [RCLike.star_def, ← fourier_neg, neg_neg, map_one] at hc
    rw [htoe, hsub, Pi.sub_apply, hz, h1, Pi.one_apply, hst, sub_self]
  have hab_ne : a ≠ b := fun h ↦ by
    have hfc := congrArg (fun f : LinfT ↦ fourierCoeff (f : UnitAddCircle → ℂ) (-1)) h
    have h1_fc : fourierCoeff ((1 : LinfT) : UnitAddCircle → ℂ) (-1) = 0 :=
      (mem_hardyMultiplierAlgebra_iff 1).mp (one_mem hardyMultiplierAlgebra) (-1) (by norm_num)
    change fourierCoeff (fourierLp (T := 1) ∞ (-1)) (-1) =
      fourierCoeff ((1 : LinfT) : UnitAddCircle → ℂ) (-1) at hfc
    rw [fourierCoeff_fourierLp, h1_fc] at hfc
    norm_num at hfc
  have hnd : IsNondegeneratePair a b :=
    isNondegeneratePair_iff.mpr ⟨isStandingPair_iff.mpr ⟨ha_ne_ae, hb_ne_ae, Or.inr hab_ae⟩,
      hab_ne⟩
  have hwp : hardySubmodule.starProjection w = (hardyBasis 0 : L2T) := by
    rw [show w = (hardyBasis 0 : L2T) - (negativeHardyBasis 0 : L2T) from rfl, map_sub,
      Submodule.starProjection_eq_self_iff.mpr (hardyBasis 0).2,
      starProjection_eq_zero_iff.mpr (negativeHardyBasis 0).2, sub_zero]
  have hwq : hardySubmoduleᗮ.starProjection w = -(negativeHardyBasis 0 : L2T) := by
    rw [show w = (hardyBasis 0 : L2T) - (negativeHardyBasis 0 : L2T) from rfl, map_sub,
      Submodule.starProjection_orthogonal_apply_eq_zero (hardyBasis 0).2,
      Submodule.starProjection_eq_self_iff.mpr (negativeHardyBasis 0).2, zero_sub]
  have hw_ker : w ∈ LinearMap.ker (pairedOp a b).toLinearMap := by
    rw [mem_ker_pairedOp_iff, hwp, hwq, lpSMul_neg, show b = 1 from rfl, one_lpSMul]
    have hae0 : a • (hardyBasis 0 : L2T) = (negativeHardyBasis 0 : L2T) := by
      rw [coe_hardyBasis, coe_negativeHardyBasis, Nat.cast_zero, neg_zero, zero_sub]
      exact (fourierLp_smul_fourierBasis (-1) 0).trans (by simp)
    rw [hae0, add_neg_cancel]
  have hw_not : w ∉ hardySubmodule := fun hmem ↦ by
    have hq0 := Submodule.starProjection_orthogonal_apply_eq_zero hmem
    rw [hwq, neg_eq_zero] at hq0
    have hn := congrArg norm hq0
    rw [Submodule.norm_coe, negativeHardyBasis.orthonormal.1 0, norm_zero] at hn
    exact one_ne_zero hn
  have hker_ne : LinearMap.ker (pairedOp a b).toLinearMap ≠
      ((LinearMap.range (toeplitz (fourierLp (T := 1) ∞ 1)).toLinearMap)ᗮ).map
        hardySubmodule.subtype := fun h ↦ by
    have hmem : w ∈ ((LinearMap.range (toeplitz (fourierLp (T := 1) ∞ 1)).toLinearMap)ᗮ).map
        hardySubmodule.subtype := h ▸ hw_ker
    obtain ⟨g, _, hg⟩ := Submodule.mem_map.mp hmem
    exact hw_not (hg ▸ g.2)
  exact ⟨ha_coan, hb_outer, hnd, hz_inner, hstar_a, hw_ker, hw_not, hker_ne⟩

end OuterAndModelSpaceRealizations

/-! ### 4. Intersections with $H^2_\pm$ and Containment in $H^2_+$ (Propositions 4.4 and 4.6) -/

section IntersectionsAndHardyContainment

/-- Proposition 4.4 (i): $\ker \Sigma_{a,b} \cap H^2_+ = \ker T_a \cap \ker H_b$. -/
theorem ker_transposedPairedOp_inf_hardySubmodule_eq
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓ hardySubmodule =
      (LinearMap.ker (toeplitz a).toLinearMap ⊓ LinearMap.ker (hankel b).toLinearMap).map
        hardySubmodule.subtype := by
  ext φ
  rw [Submodule.mem_inf, Submodule.mem_map]
  constructor
  · rintro ⟨hφ_ker, hφ_h⟩
    obtain ⟨hp, hq⟩ := mem_ker_transposedPairedOp_iff.mp hφ_ker
    let f : HardySpace := ⟨φ, hφ_h⟩
    refine ⟨f, Submodule.mem_inf.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff]
      exact starProjection_eq_zero_iff.mp hp
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      apply Subtype.ext
      rw [coe_hankel_apply, Submodule.coe_zero, sub_eq_zero]
      exact (Submodule.starProjection_eq_self_iff.mpr
        (starProjection_orthogonal_eq_zero_iff.mp hq)).symm
  · rintro ⟨f, hf_inf, rfl⟩
    obtain ⟨hf_t, hf_h⟩ := Submodule.mem_inf.mp hf_inf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff] at hf_t
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf_h
    have hb_h : b • (f : L2T) ∈ hardySubmodule := by
      have h0 := congrArg Subtype.val hf_h
      rw [coe_hankel_apply, Submodule.coe_zero, sub_eq_zero] at h0
      rw [h0]
      exact Submodule.starProjection_apply_mem _ _
    exact ⟨mem_ker_transposedPairedOp_iff.mpr
      ⟨starProjection_eq_zero_iff.mpr hf_t, starProjection_orthogonal_eq_zero_iff.mpr hb_h⟩, f.2⟩

/-- `HardySpace` pullback form of Proposition 4.4 (i):
$(\ker \Sigma_{a,b}) \cap H^2_+ = \ker T_a \cap \ker H_b$. -/
theorem comap_hardySubmodule_ker_transposedPairedOp_eq
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (LinearMap.ker (transposedPairedOp a b).toLinearMap).comap hardySubmodule.subtype =
      LinearMap.ker (toeplitz a).toLinearMap ⊓ LinearMap.ker (hankel b).toLinearMap := by
  ext f
  constructor
  · intro hf
    have hmem : (f : L2T) ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓ hardySubmodule :=
      ⟨hf, f.2⟩
    rw [ker_transposedPairedOp_inf_hardySubmodule_eq] at hmem
    obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.mp hmem
    exact Subtype.ext hgf ▸ hg
  · intro hf
    have hmem : (f : L2T) ∈ (LinearMap.ker (toeplitz a).toLinearMap ⊓
        LinearMap.ker (hankel b).toLinearMap).map hardySubmodule.subtype :=
      Submodule.mem_map_of_mem hf
    rw [← ker_transposedPairedOp_inf_hardySubmodule_eq] at hmem
    exact hmem.1

/-- Proposition 4.4 (ii): $\ker \Sigma_{a,b} \cap H^2_- = \ker \widetilde H_a \cap
\ker \widetilde T_b$. -/
theorem ker_transposedPairedOp_inf_orthogonal_eq
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓ hardySubmoduleᗮ =
      (LinearMap.ker (dualHankel a).toLinearMap ⊓ LinearMap.ker (dualToeplitz b).toLinearMap).map
        hardySubmoduleᗮ.subtype := by
  ext φ
  rw [Submodule.mem_inf, Submodule.mem_map]
  constructor
  · rintro ⟨hφ_ker, hφ_o⟩
    obtain ⟨hp, hq⟩ := mem_ker_transposedPairedOp_iff.mp hφ_ker
    let f : ↥hardySubmoduleᗮ := ⟨φ, hφ_o⟩
    refine ⟨f, Submodule.mem_inf.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      apply Subtype.ext
      rw [coe_dualHankel_apply, Submodule.coe_zero]
      exact hp
    · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      apply Subtype.ext
      rw [coe_dualToeplitz_apply, Submodule.coe_zero]
      exact hq
  · rintro ⟨f, hf_inf, rfl⟩
    obtain ⟨hf_h, hf_t⟩ := Submodule.mem_inf.mp hf_inf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf_h hf_t
    have hp : hardySubmodule.starProjection (a • (f : L2T)) = 0 := by
      have := congrArg Subtype.val hf_h
      rwa [coe_dualHankel_apply, Submodule.coe_zero] at this
    have hq : hardySubmoduleᗮ.starProjection (b • (f : L2T)) = 0 := by
      have := congrArg Subtype.val hf_t
      rwa [coe_dualToeplitz_apply, Submodule.coe_zero] at this
    exact ⟨mem_ker_transposedPairedOp_iff.mpr ⟨hp, hq⟩, f.2⟩

/-- `↥hardySubmoduleᗮ` pullback form of Proposition 4.4 (ii):
$(\ker \Sigma_{a,b}) \cap H^2_- = \ker \widetilde H_a \cap \ker \widetilde T_b$. -/
theorem comap_orthogonal_ker_transposedPairedOp_eq
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    (LinearMap.ker (transposedPairedOp a b).toLinearMap).comap hardySubmoduleᗮ.subtype =
      LinearMap.ker (dualHankel a).toLinearMap ⊓ LinearMap.ker (dualToeplitz b).toLinearMap := by
  ext f
  constructor
  · intro hf
    have hmem : (f : L2T) ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ⊓ hardySubmoduleᗮ :=
      ⟨hf, f.2⟩
    rw [ker_transposedPairedOp_inf_orthogonal_eq] at hmem
    obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.mp hmem
    exact Subtype.ext hgf ▸ hg
  · intro hf
    have hmem : (f : L2T) ∈ (LinearMap.ker (dualHankel a).toLinearMap ⊓
        LinearMap.ker (dualToeplitz b).toLinearMap).map hardySubmoduleᗮ.subtype :=
      Submodule.mem_map_of_mem hf
    rw [← ker_transposedPairedOp_inf_orthogonal_eq] at hmem
    exact hmem.1

/-- Proposition 4.6 (first equivalence, unconditional): $\ker \Sigma_{a,b} \subseteq H^2_+$ if
and only if $\ker \Sigma_{a,b} = \ker T_a \cap \ker H_b$. -/
theorem ker_transposedPairedOp_le_hardySubmodule_iff_eq_inf
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmodule ↔
      LinearMap.ker (transposedPairedOp a b).toLinearMap =
        (LinearMap.ker (toeplitz a).toLinearMap ⊓ LinearMap.ker (hankel b).toLinearMap).map
          hardySubmodule.subtype := by
  constructor
  · intro hle
    rw [← ker_transposedPairedOp_inf_hardySubmodule_eq, inf_of_le_left hle]
  · intro heq
    rw [heq]
    rintro _ ⟨f, _, rfl⟩
    exact f.2

/-- Proposition 4.6 (unconditional backward implication): if there exist an outer function
$\psi^o_+ \in H^2_+$ and $g \in H^2_+$ such that $b g = \psi^o_+$, then
$\ker \Sigma_{a,b} \subseteq H^2_+$. -/
theorem ker_transposedPairedOp_le_hardySubmodule_of_exists_outer_div
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : ∃ ψ_p g : HardySpace,
      IsOuterHardy ψ_p ∧ b • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = (ψ_p : _)) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmodule := by
  obtain ⟨ψ_p, g, hψ_outer, hbg⟩ := h
  intro φ hφ
  obtain ⟨_, ψ, hψ_mem, hbp⟩ := mem_ker_transposedPairedOp_iff_exists_mem.mp hφ
  let ψ_h : HardySpace := ⟨ψ, hψ_mem⟩
  have hbg_ae : ((ψ_p : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] (b • (g : L2T) : L2T) := by
    rw [hbg]
  have hbp_ae : ((ψ_h : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] (b • φ : L2T) := by
    change ψ =ᵐ[μT] (b • φ : L2T)
    rw [hbp]
  have hae : (fun t : UnitAddCircle ↦ (ψ_p : L2T) t * φ t) =ᵐ[μT]
      fun t ↦ (g : L2T) t * (ψ_h : L2T) t := by
    filter_upwards [hbg_ae, hbp_ae, coeFn_lpSMul_ae b (g : L2T), coeFn_lpSMul_ae b φ]
      with t h1 h2 h3 h4
    rw [h1, h3, h2, h4]
    ring
  refine mem_hardySubmodule_of_isOuterHardy_mul_mem hψ_outer fun n hn ↦ ?_
  rw [fourierCoeff_congr_ae hae]
  exact MeasureTheory.MemLp.fourierCoeff_mul_eq_zero_of_lt_add (Lp.memLp (g : L2T))
    (Lp.memLp (ψ_h : L2T)) (a := 0) (b := 0) (fun m hm ↦ HardySpace.fourierCoeff_eq_zero g hm)
    (fun m hm ↦ HardySpace.fourierCoeff_eq_zero ψ_h hm) hn

/-- Proposition 4.6 (sharp equivalence assuming $\ker \Sigma_{a,b} \ne \{0\}$ and $b \ne 0$
almost everywhere): $\ker \Sigma_{a,b} \subseteq H^2_+$ if and only if there exist an outer
function $\psi^o_+ \in H^2_+$ and $g \in H^2_+$ with $b g = \psi^o_+$. -/
theorem ker_transposedPairedOp_le_hardySubmodule_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmodule ↔
      ∃ ψ_p g : HardySpace,
        IsOuterHardy ψ_p ∧ b • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = (ψ_p : _) := by
  refine ⟨fun hle ↦ ?_, ker_transposedPairedOp_le_hardySubmodule_of_exists_outer_div⟩
  obtain ⟨φ, hφ_ker, ψ_p, hψ_outer, hbφ⟩ := exists_outer_of_ker_transposedPairedOp_ne_bot hb hker
  exact ⟨ψ_p, ⟨φ, hle hφ_ker⟩, hψ_outer, hbφ⟩

/-- Quotient `MemLp` form of Proposition 4.6 under $\ker \Sigma_{a,b} \ne \{0\}$ and $b \ne 0$
almost everywhere: $\ker \Sigma_{a,b} \subseteq H^2_+$ if and only if there exists an outer
$\psi^o_+ \in H^2_+$ with $\psi^o_+ / b \in H^2_+$. -/
theorem ker_transposedPairedOp_le_hardySubmodule_iff_memLp_div
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmodule ↔
      ∃ (ψ_p : HardySpace)
        (hmem : MemLp (fun t ↦ (ψ_p : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / b t)
          2 (AddCircle.haarAddCircle (T := 1))),
        IsOuterHardy ψ_p ∧ hmem.toLp _ ∈ hardySubmodule := by
  rw [ker_transposedPairedOp_le_hardySubmodule_iff hb hker]
  constructor
  · rintro ⟨ψ_p, g, hψ_outer, hbg⟩
    have hae : (g : L2T) =ᵐ[μT] fun t ↦ (ψ_p : L2T) t / b t := by
      have hbg_ae : ((b • (g : L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] (ψ_p : L2T) := by
        rw [hbg]
      filter_upwards [hb, hbg_ae, coeFn_lpSMul_ae b (g : L2T)] with t hbt h1 h2
      rw [h2] at h1
      rw [← h1, mul_div_cancel_left₀ _ hbt]
    have hmem : MemLp (fun t ↦ (ψ_p : L2T) t / b t) 2 μT :=
      (Lp.memLp (g : L2T)).ae_eq hae
    have htoLp : hmem.toLp _ = (g : L2T) := Lp.ext <| by
      filter_upwards [hmem.coeFn_toLp, hae] with t h1 h2
      exact h1.trans h2.symm
    exact ⟨ψ_p, hmem, hψ_outer, htoLp ▸ g.2⟩
  · rintro ⟨ψ_p, hmem, hψ_outer, hg⟩
    refine ⟨ψ_p, ⟨hmem.toLp _, hg⟩, hψ_outer, Lp.ext ?_⟩
    filter_upwards [hb, hmem.coeFn_toLp, coeFn_lpSMul_ae b (hmem.toLp _)] with t hbt h1 h2
    rw [h2, h1, mul_div_cancel₀ _ hbt]

/-- Dichotomy form of Proposition 4.6 without assuming $\ker \Sigma_{a,b} \ne \{0\}$:
when $b \ne 0$ almost everywhere, $\ker \Sigma_{a,b} \subseteq H^2_+$ if and only if either
$\ker \Sigma_{a,b} = \{0\}$ or there exist outer $\psi^o_+ \in H^2_+$ and $g \in H^2_+$ with
$b g = \psi^o_+$. -/
theorem ker_transposedPairedOp_le_hardySubmodule_iff_bot_or
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmodule ↔
      LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ ∨
        ∃ ψ_p g : HardySpace,
          IsOuterHardy ψ_p ∧ b • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = (ψ_p : _) := by
  by_cases hbot : LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥
  · simp [hbot]
  · rw [ker_transposedPairedOp_le_hardySubmodule_iff hb hbot]
    simp [hbot]

/-- Errata counterexample for Proposition 4.6 (`\label{prop:17jul4.6}`, `main.tex:785-789`):
for the nondegenerate pair $(a, b) = (z^2, z)$, $\ker \Sigma_{a,b} = \{0\} \subseteq H^2_+$, yet no
outer function $\psi^o_+ \in H^2_+$ satisfies $\psi^o_+ / z \in H^2_+$. -/
theorem errata_prop_4_6_counterexample :
    let a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ 2
    let b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) := fourierLp (T := 1) ∞ 1
    IsNondegeneratePair a b ∧
      LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ ∧
      LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmodule ∧
      ¬ ∃ ψ_p g : HardySpace,
          IsOuterHardy ψ_p ∧ b • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = (ψ_p : _) := by
  intro a b
  have ha_ne_ae : ∀ᵐ t ∂μT, a t ≠ 0 := by
    filter_upwards [coeFn_fourierLp (T := 1) ∞ 2] with t ht
    rw [ht]
    exact fourier_apply_ne_zero 2 t
  have hb_ne_ae : ∀ᵐ t ∂μT, b t ≠ 0 := by
    filter_upwards [coeFn_fourierLp (T := 1) ∞ 1] with t ht
    rw [ht]
    exact fourier_apply_ne_zero 1 t
  have hab_ne : a ≠ b := fun h ↦ by
    have hfc := congrArg (fun f : LinfT ↦ fourierCoeff (f : UnitAddCircle → ℂ) 2) h
    change fourierCoeff (fourierLp (T := 1) ∞ 2) 2 =
      fourierCoeff (fourierLp (T := 1) ∞ 1) 2 at hfc
    rw [fourierCoeff_fourierLp, fourierCoeff_fourierLp] at hfc
    norm_num at hfc
  have hd_alg : a - b ∈ hardyMultiplierAlgebra :=
    sub_mem ((fourierLp_mem_hardyMultiplierAlgebra_iff 2).mpr (by omega))
      ((fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one)
  have htoe_ne : toeplitz (a - b) (hardyBasis 0) ≠ 0 := fun h0 ↦ hab_ne <| sub_eq_zero.mp <| by
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    have h0' : ((toeplitz (a - b) (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] 0 := by
      rw [h0]
      exact Lp.coeFn_zero ℂ 2 μT
    exact (coe_toeplitz_hardyBasis_zero_ae hd_alg).symm.trans h0'
  have hab_ae : ∀ᵐ t ∂μT, a t ≠ b t := by
    filter_upwards [HardySpace.ae_ne_zero htoe_ne, coe_toeplitz_hardyBasis_zero_ae hd_alg,
      Lp.coeFn_sub a b] with t hnz htoe hsub hab
    apply hnz
    rw [htoe, hsub, Pi.sub_apply, hab, sub_self]
  have hnd : IsNondegeneratePair a b :=
    isNondegeneratePair_iff.mpr ⟨isStandingPair_iff.mpr ⟨ha_ne_ae, hb_ne_ae, Or.inr hab_ae⟩,
      hab_ne⟩
  have hker_bot : LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ := by
    rw [eq_bot_iff]
    intro φ hφ
    rw [Submodule.mem_bot ℂ]
    obtain ⟨⟨ψ_m, hψ_m, heq_m⟩, ⟨ψ_p, hψ_p, heq_p⟩⟩ :=
      mem_ker_transposedPairedOp_iff_exists_mem.mp hφ
    have hge : ∀ k : ℤ, -2 ≤ k → fourierCoeff (φ : UnitAddCircle → ℂ) k = 0 := by
      intro k hk
      obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k + 2)
      have hm' : fourierCoeff (ψ_m : UnitAddCircle → ℂ) (m : ℤ) = 0 :=
        (mem_hardySubmodule_orthogonal_iff _).mp hψ_m m
      rw [← heq_m] at hm'
      change fourierCoeff (fourierLp (T := 1) ∞ 2 • φ : L2T) (m : ℤ) = 0 at hm'
      rw [fourierCoeff_fourierLp_smul] at hm'
      rwa [show (m : ℤ) - 2 = k by omega] at hm'
    have hle : ∀ k : ℤ, k ≤ -2 → fourierCoeff (φ : UnitAddCircle → ℂ) k = 0 := by
      intro k hk
      have hn : fourierCoeff (ψ_p : UnitAddCircle → ℂ) (k + 1) = 0 :=
        (mem_hardySubmodule_iff _).mp hψ_p (k + 1) (by omega)
      rw [← heq_p] at hn
      change fourierCoeff (fourierLp (T := 1) ∞ 1 • φ : L2T) (k + 1) = 0 at hn
      rw [fourierCoeff_fourierLp_smul] at hn
      rwa [show k + 1 - 1 = k by omega] at hn
    have hfc_all : ∀ k : ℤ, fourierCoeff (φ : UnitAddCircle → ℂ) k = 0 := fun k ↦ by
      rcases le_or_gt (-2 : ℤ) k with hk | hk
      · exact hge k hk
      · exact hle k (by omega)
    exact Lp.eq_zero_iff_ae_eq_zero.mpr
      (((Lp.memLp φ).integrable one_le_two).ae_eq_zero_of_forall_fourierCoeff_eq_zero hfc_all)
  have hno : ¬ ∃ ψ_p g : HardySpace,
      IsOuterHardy ψ_p ∧ b • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = (ψ_p : _) := by
    rintro ⟨ψ_p, g, hψ_outer, hbg⟩
    have hshift : ψ_p = hardyShift g := Subtype.ext <| by
      rw [coe_hardyShift_apply, ← hbg]
    have h0 := diskFunction_hardyShift g (w := 0) (by norm_num)
    rw [zero_mul, ← hshift] at h0
    exact hψ_outer.diskFunction_ne_zero (Metric.mem_ball_self zero_lt_one) h0
  exact ⟨hnd, hker_bot, hker_bot ▸ bot_le, hno⟩

end IntersectionsAndHardyContainment

/-! ### 5. Proposition 4.7, Coanalytic Analogues, and Eq. (4.9) -/

section HardySubmoduleAndCoanalyticCharacterization

/-- Proposition 4.7 (first equivalence, Eq. (4.8)):
$H^2_+ \subseteq \ker \Sigma_{a,b} \iff a = 0$ and $b \in H^\infty(\mathbb{T})$. -/
theorem hardySubmodule_le_ker_transposedPairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardySubmodule ≤ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      a = 0 ∧ b ∈ hardyMultiplierAlgebra := by
  constructor
  · intro hle
    have hcomap : ∀ f : HardySpace,
        f ∈ LinearMap.ker (toeplitz a).toLinearMap ⊓ LinearMap.ker (hankel b).toLinearMap := by
      intro f
      rw [← comap_hardySubmodule_ker_transposedPairedOp_eq]
      exact hle f.2
    have hTa : toeplitz a = 0 := ContinuousLinearMap.ext fun f ↦
      LinearMap.mem_ker.mp (hcomap f).1
    have hHb : hankel b = 0 := ContinuousLinearMap.ext fun f ↦
      LinearMap.mem_ker.mp (hcomap f).2
    exact ⟨toeplitz_injective (hTa.trans (map_zero toeplitz).symm),
      (mem_hardyMultiplierAlgebra_iff b).mpr ((hankel_eq_zero_iff b).mp hHb)⟩
  · rintro ⟨rfl, hb⟩ f hf
    refine mem_ker_transposedPairedOp_iff.mpr ⟨by rw [zero_lpSMul, map_zero],
      starProjection_orthogonal_eq_zero_iff.mpr (smul_mem_hardySubmodule_of_mem hb hf)⟩

/-- Proposition 4.7 (equality equivalence):
$H^2_+ = \ker \Sigma_{a,b} \iff a = 0$ and $b \in H^\infty(\mathbb{T})$ is an outer
multiplier. -/
theorem hardySubmodule_eq_ker_transposedPairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardySubmodule = LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      a = 0 ∧ IsOuterMultiplier b := by
  constructor
  · intro heq
    have hle : hardySubmodule ≤ LinearMap.ker (transposedPairedOp a b).toLinearMap := heq.le
    obtain ⟨rfl, hb_alg⟩ := (hardySubmodule_le_ker_transposedPairedOp_iff a b).mp hle
    have hb_ne : b ≠ 0 := by
      rintro rfl
      have hneg_mem : (negativeHardyBasis 0 : L2T) ∈
          LinearMap.ker (transposedPairedOp (0 : LinfT) 0).toLinearMap := by
        rw [transposedPairedOp_zero_zero, ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero]
        exact Submodule.mem_top
      rw [← heq] at hneg_mem
      have h0 : (negativeHardyBasis 0 : L2T) = 0 := by
        have h' := Submodule.starProjection_orthogonal_apply_eq_zero hneg_mem
        rwa [Submodule.starProjection_eq_self_iff.mpr (negativeHardyBasis 0).2] at h'
      have hn := congrArg norm h0
      rw [Submodule.norm_coe, negativeHardyBasis.orthonormal.1 0, norm_zero] at hn
      exact one_ne_zero hn
    have htoe_ne : toeplitz b (hardyBasis 0) ≠ 0 := fun h0 ↦ hb_ne <|
      Lp.eq_zero_iff_ae_eq_zero.mpr <| by
        have h0' : ((toeplitz b (hardyBasis 0) : HardySpace) : L2T) =ᵐ[μT] 0 := by
          rw [h0]
          exact Lp.coeFn_zero ℂ 2 μT
        exact (coe_toeplitz_hardyBasis_zero_ae hb_alg).symm.trans h0'
    have hb_ae : ∀ᵐ t ∂μT, b t ≠ 0 := by
      filter_upwards [coe_toeplitz_hardyBasis_zero_ae hb_alg, HardySpace.ae_ne_zero htoe_ne]
        with t h1 h2
      exact fun hbt ↦ h2 (h1.trans hbt)
    have hker_ne : LinearMap.ker (transposedPairedOp (0 : LinfT) b).toLinearMap ≠ ⊥ := by
      rw [← heq]
      intro hbot
      have hmem : (hardyBasis 0 : L2T) ∈ (⊥ : Submodule ℂ L2T) := hbot ▸ (hardyBasis 0).2
      have hn := congrArg norm ((Submodule.mem_bot ℂ).mp hmem)
      rw [Submodule.norm_coe, hardyBasis.orthonormal.1 0, norm_zero] at hn
      exact one_ne_zero hn
    obtain ⟨ψ_p, g, hψ_outer, hbg⟩ :=
      (ker_transposedPairedOp_le_hardySubmodule_iff hb_ae hker_ne).mp heq.symm.le
    have htoe_eq : toeplitz b g = ψ_p := Subtype.ext <| by
      rw [coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hb_alg, Lp.multiplicationOperator_apply,
        hbg]
    exact ⟨rfl, isOuterMultiplier_of_toeplitz_eq_outer hb_alg (htoe_eq ▸ hψ_outer)⟩
  · rintro ⟨rfl, hb_outer⟩
    rw [ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier 0 hb_outer, map_zero,
      ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero, Submodule.map_subtype_top]

/-- Coanalytic analogue of Proposition 4.7 (inclusion):
$H^2_- \subseteq \ker \Sigma_{a,b} \iff a \in \overline{H^\infty(\mathbb{T})}$ and $b = 0$. -/
theorem orthogonal_le_ker_transposedPairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardySubmoduleᗮ ≤ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      a ∈ coanalyticMultiplierSubalgebra ∧ b = 0 := by
  have hsymm : hardySubmoduleᗮ ≤ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      hardySubmodule ≤ LinearMap.ker (transposedPairedOp (star b) (star a)).toLinearMap := by
    constructor
    · intro hle f hf
      rw [← l2ConjFlip_involutive f, l2ConjFlip_mem_ker_transposedPairedOp_iff, star_star,
        star_star]
      exact hle ((l2ConjFlip_mem_orthogonal_iff f).mpr hf)
    · intro hle f hf
      rw [← l2ConjFlip_involutive f, l2ConjFlip_mem_ker_transposedPairedOp_iff]
      exact hle ((l2ConjFlip_mem_hardySubmodule_iff f).mpr hf)
  rw [hsymm, hardySubmodule_le_ker_transposedPairedOp_iff, star_eq_zero,
    mem_coanalyticMultiplierSubalgebra_iff_star, and_comm]

/-- Coanalytic analogue of Proposition 4.7 (equality):
$H^2_- = \ker \Sigma_{a,b} \iff a$ is a coanalytic outer multiplier and $b = 0$. -/
theorem orthogonal_eq_ker_transposedPairedOp_iff
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    hardySubmoduleᗮ = LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      IsCoanalyticOuterMultiplier a ∧ b = 0 := by
  have hsymm : hardySubmoduleᗮ = LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      hardySubmodule = LinearMap.ker (transposedPairedOp (star b) (star a)).toLinearMap := by
    constructor
    · intro heq
      ext f
      rw [← l2ConjFlip_mem_orthogonal_iff f, heq, l2ConjFlip_mem_ker_transposedPairedOp_iff]
    · intro heq
      ext f
      rw [← l2ConjFlip_mem_hardySubmodule_iff f, heq, l2ConjFlip_mem_ker_transposedPairedOp_iff,
        star_star, star_star]
  rw [hsymm, hardySubmodule_eq_ker_transposedPairedOp_iff, star_eq_zero,
    ← isCoanalyticOuterMultiplier_iff, and_comm]

/-- Coanalytic analogue of Proposition 4.6 (first equivalence, unconditional):
$\ker \Sigma_{a,b} \subseteq H^2_- \iff \ker \Sigma_{a,b} = \ker \widetilde H_a \cap
\ker \widetilde T_b$. -/
theorem ker_transposedPairedOp_le_orthogonal_iff_eq_inf
    (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmoduleᗮ ↔
      LinearMap.ker (transposedPairedOp a b).toLinearMap =
        (LinearMap.ker (dualHankel a).toLinearMap ⊓ LinearMap.ker (dualToeplitz b).toLinearMap).map
          hardySubmoduleᗮ.subtype := by
  constructor
  · intro hle
    rw [← ker_transposedPairedOp_inf_orthogonal_eq, inf_of_le_left hle]
  · intro heq
    rw [heq]
    rintro _ ⟨f, _, rfl⟩
    exact f.2

/-- Coanalytic analogue of Proposition 4.6 (unconditional backward implication): if there exist a
coanalytic outer function $\psi^o_- \in H^2_-$ and $g \in H^2_-$ such that $a g = \psi^o_-$,
then $\ker \Sigma_{a,b} \subseteq H^2_-$. -/
theorem ker_transposedPairedOp_le_orthogonal_of_exists_coanalyticOuter_div
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : ∃ ψ_m g : ↥hardySubmoduleᗮ,
      IsCoanalyticOuterHardy ψ_m ∧
        a • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = (ψ_m : _)) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmoduleᗮ := by
  obtain ⟨ψ_m, g, hψ_outer, hag⟩ := h
  have hflip : ∃ ψ_p g' : HardySpace,
      IsOuterHardy ψ_p ∧
        star a • (g' : L2T) = (ψ_p : L2T) := by
    refine ⟨coanalyticConjFlip ψ_m, coanalyticConjFlip g,
      isCoanalyticOuterHardy_iff.mp hψ_outer, ?_⟩
    rw [coe_coanalyticConjFlip, coe_coanalyticConjFlip, lpSMul_lpSMul,
      mul_comm (star a), ← lpSMul_lpSMul, ← star_lpSMul, hag]
  have hle := ker_transposedPairedOp_le_hardySubmodule_of_exists_outer_div (a := star b) hflip
  intro φ hφ
  rw [← l2ConjFlip_mem_hardySubmodule_iff]
  apply hle
  rwa [l2ConjFlip_mem_ker_transposedPairedOp_iff, star_star, star_star]

/-- Coanalytic analogue of Proposition 4.6 (sharp equivalence assuming
$\ker \Sigma_{a,b} \ne \{0\}$ and $a \ne 0$ almost everywhere):
$\ker \Sigma_{a,b} \subseteq H^2_-$ if and only if there exist a coanalytic outer function
$\psi^o_- \in H^2_-$ and $g \in H^2_-$ with $a g = \psi^o_-$. -/
theorem ker_transposedPairedOp_le_orthogonal_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmoduleᗮ ↔
      ∃ ψ_m g : ↥hardySubmoduleᗮ,
        IsCoanalyticOuterHardy ψ_m ∧
          a • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = (ψ_m : _) := by
  refine ⟨fun hle ↦ ?_, ker_transposedPairedOp_le_orthogonal_of_exists_coanalyticOuter_div⟩
  obtain ⟨φ, hφ_ker, ψ_m, hψ_outer, haφ⟩ :=
    exists_coanalyticOuter_of_ker_transposedPairedOp_ne_bot ha hker
  exact ⟨ψ_m, ⟨φ, hle hφ_ker⟩, hψ_outer, haφ⟩

/-- Quotient `MemLp` form of the coanalytic analogue of Proposition 4.6 under
$\ker \Sigma_{a,b} \ne \{0\}$ and $a \ne 0$ almost everywhere. -/
theorem ker_transposedPairedOp_le_orthogonal_iff_memLp_div
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hker : LinearMap.ker (transposedPairedOp a b).toLinearMap ≠ ⊥) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmoduleᗮ ↔
      ∃ (ψ_m : ↥hardySubmoduleᗮ)
        (hmem : MemLp (fun t ↦ (ψ_m : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t / a t)
          2 (AddCircle.haarAddCircle (T := 1))),
        IsCoanalyticOuterHardy ψ_m ∧ hmem.toLp _ ∈ hardySubmoduleᗮ := by
  rw [ker_transposedPairedOp_le_orthogonal_iff ha hker]
  constructor
  · rintro ⟨ψ_m, g, hψ_outer, hag⟩
    have hae : (g : L2T) =ᵐ[μT] fun t ↦ (ψ_m : L2T) t / a t := by
      have hag_ae : ((a • (g : L2T) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT] (ψ_m : L2T) := by
        rw [hag]
      filter_upwards [ha, hag_ae, coeFn_lpSMul_ae a (g : L2T)] with t hat h1 h2
      rw [h2] at h1
      rw [← h1, mul_div_cancel_left₀ _ hat]
    have hmem : MemLp (fun t ↦ (ψ_m : L2T) t / a t) 2 μT :=
      (Lp.memLp (g : L2T)).ae_eq hae
    have htoLp : hmem.toLp _ = (g : L2T) := Lp.ext <| by
      filter_upwards [hmem.coeFn_toLp, hae] with t h1 h2
      exact h1.trans h2.symm
    exact ⟨ψ_m, hmem, hψ_outer, htoLp ▸ g.2⟩
  · rintro ⟨ψ_m, hmem, hψ_outer, hg⟩
    refine ⟨ψ_m, ⟨hmem.toLp _, hg⟩, hψ_outer, Lp.ext ?_⟩
    filter_upwards [ha, hmem.coeFn_toLp, coeFn_lpSMul_ae a (hmem.toLp _)] with t hat h1 h2
    rw [h2, h1, mul_div_cancel₀ _ hat]

/-- Dichotomy form of the coanalytic analogue of Proposition 4.6 without assuming
$\ker \Sigma_{a,b} \ne \{0\}$. -/
theorem ker_transposedPairedOp_le_orthogonal_iff_bot_or
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) :
    LinearMap.ker (transposedPairedOp a b).toLinearMap ≤ hardySubmoduleᗮ ↔
      LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥ ∨
        ∃ ψ_m g : ↥hardySubmoduleᗮ,
          IsCoanalyticOuterHardy ψ_m ∧
            a • (g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = (ψ_m : _) := by
  by_cases hbot : LinearMap.ker (transposedPairedOp a b).toLinearMap = ⊥
  · simp [hbot]
  · rw [ker_transposedPairedOp_le_orthogonal_iff ha hbot]
    simp [hbot]

/-- Equation (4.9) (`main.tex:827-830`): if $h_+ \in H^\infty(\mathbb{T})$ is an outer
multiplier and $\theta \in H^\infty(\mathbb{T})$ is an inner multiplier, then
$\ker \Sigma_{\overline{h_+}, \theta} = \bar z \overline{K_\theta} = \bar \theta K_\theta
\subseteq H^2_-$. -/
theorem ker_transposedPairedOp_star_outer_inner_eq
    {h_p θ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hh : IsOuterMultiplier h_p) (hθ : IsInnerMultiplier θ) :
    (∀ f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)),
      f ∈ LinearMap.ker (transposedPairedOp (star h_p) θ).toLinearMap ↔
        l2ConjFlip f ∈ ((LinearMap.range (toeplitz θ).toLinearMap)ᗮ).map
          hardySubmodule.subtype) ∧
    LinearMap.ker (transposedPairedOp (star h_p) θ).toLinearMap =
      (((LinearMap.range (toeplitz θ).toLinearMap)ᗮ).map hardySubmodule.subtype).map
        (Lp.multiplicationOperator (E := ℂ) (star θ)).toLinearMap ∧
    LinearMap.ker (transposedPairedOp (star h_p) θ).toLinearMap ≤ hardySubmoduleᗮ := by
  have h1 : ∀ f : L2T, f ∈ LinearMap.ker (transposedPairedOp (star h_p) θ).toLinearMap ↔
      l2ConjFlip f ∈ ((LinearMap.range (toeplitz θ).toLinearMap)ᗮ).map
        hardySubmodule.subtype := by
    intro f
    conv_lhs => rw [← l2ConjFlip_involutive f]
    rw [l2ConjFlip_mem_ker_transposedPairedOp_iff, star_star,
      ker_transposedPairedOp_eq_ker_toeplitz_of_isOuterMultiplier (star θ) hh,
      orthogonal_range_toeplitz_eq_ker_toeplitz_star θ]
  have h3 : LinearMap.ker (transposedPairedOp (star h_p) θ).toLinearMap ≤ hardySubmoduleᗮ := by
    intro f hf
    rw [← l2ConjFlip_mem_hardySubmodule_iff]
    obtain ⟨g, _, hg⟩ := Submodule.mem_map.mp ((h1 f).mp hf)
    exact hg ▸ g.2
  have hθ_unit : star θ * θ = 1 := star_mul_self_of_ae_norm_eq_one hθ.ae_norm_eq_one
  have hθ_unit' : θ * star θ = 1 := by rw [mul_comm, hθ_unit]
  have hh_coan : star h_p ∈ coanalyticMultiplierSubalgebra :=
    (mem_coanalyticMultiplierSubalgebra_iff_star (star h_p)).mpr
      (by rw [star_star]; exact hh.mem_hardyMultiplierAlgebra)
  have h2 : LinearMap.ker (transposedPairedOp (star h_p) θ).toLinearMap =
      (((LinearMap.range (toeplitz θ).toLinearMap)ᗮ).map hardySubmodule.subtype).map
        (Lp.multiplicationOperator (E := ℂ) (star θ)).toLinearMap := by
    ext f
    rw [Submodule.mem_map]
    constructor
    · intro hf
      obtain ⟨_, ψ_p, hψ_p, hbp⟩ := mem_ker_transposedPairedOp_iff_exists_mem.mp hf
      let g : HardySpace := ⟨θ • f, hbp ▸ hψ_p⟩
      have hg_mod : g ∈ (LinearMap.range (toeplitz θ).toLinearMap)ᗮ := by
        rw [orthogonal_range_toeplitz_eq_ker_toeplitz_star, LinearMap.mem_ker,
          ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff]
        change star θ • (θ • f) ∈ hardySubmoduleᗮ
        rw [lpSMul_lpSMul, hθ_unit, one_lpSMul]
        exact h3 hf
      refine ⟨(g : L2T), Submodule.mem_map_of_mem hg_mod, ?_⟩
      rw [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]
      change star θ • (θ • f) = f
      rw [lpSMul_lpSMul, hθ_unit, one_lpSMul]
    · rintro ⟨_, ⟨g, hg_mod, rfl⟩, rfl⟩
      rw [ContinuousLinearMap.coe_coe, Lp.multiplicationOperator_apply]
      rw [SetLike.mem_coe, orthogonal_range_toeplitz_eq_ker_toeplitz_star, LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, toeplitz_apply_eq_zero_iff] at hg_mod
      have hp : hardySubmodule.starProjection (star h_p • (star θ • (g : L2T))) = 0 :=
        starProjection_eq_zero_iff.mpr (smul_mem_orthogonal_of_mem_coanalytic hh_coan hg_mod)
      have hq : hardySubmoduleᗮ.starProjection (θ • (star θ • (g : L2T))) = 0 := by
        rw [lpSMul_lpSMul, hθ_unit', one_lpSMul]
        exact starProjection_orthogonal_eq_zero_iff.mpr g.2
      exact mem_ker_transposedPairedOp_iff.mpr ⟨hp, hq⟩
  exact ⟨h1, h2, h3⟩

end HardySubmoduleAndCoanalyticCharacterization

end Papers.arxiv_2408_14120
