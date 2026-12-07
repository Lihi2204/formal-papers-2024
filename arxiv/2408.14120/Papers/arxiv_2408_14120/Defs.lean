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

public import PaperLib.Analysis.Complex.HardySpace.OuterQuotient
public import PaperLib.Analysis.Complex.HardySpace.RationalHankel

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Core Definitions for Paired and Transposed Paired Operators

Formalizes the core operator definitions, Banach-space algebraic equivalence factorizations,
standing symbol-pair assumptions, unbounded quotient Toeplitz operators, and boundary point
evaluations for paired operators $S_{a,b} = a P^+ + b P^-$ and transposed paired operators
$\Sigma_{a,b} = P^+ a I + P^- b I$ on $L^2(\mathbb{T})$.

## Main declarations

- Multiplier action and projection helpers: `Papers.arxiv_2408_14120.lpSMul_add`,
  `Papers.arxiv_2408_14120.lpSMul_sub`, `Papers.arxiv_2408_14120.lpSMul_neg`,
  `Papers.arxiv_2408_14120.lpSMul_zero`, `Papers.arxiv_2408_14120.lpSMul_smul_scalar`,
  `Papers.arxiv_2408_14120.add_lpSMul`, `Papers.arxiv_2408_14120.zero_lpSMul`,
  `Papers.arxiv_2408_14120.smul_lpSMul`, `Papers.arxiv_2408_14120.neg_lpSMul`,
  `Papers.arxiv_2408_14120.sub_lpSMul`, `Papers.arxiv_2408_14120.one_lpSMul`,
  `Papers.arxiv_2408_14120.lpSMul_lpSMul`, `Papers.arxiv_2408_14120.star_lpSMul`,
  `Papers.arxiv_2408_14120.starProjection_orthogonal_eq_zero_iff`,
  `Papers.arxiv_2408_14120.starProjection_eq_zero_iff`.
- Circle Cauchy singular integral, paired, and transposed paired operators:
  `Papers.arxiv_2408_14120.cauchySingularOp`, `Papers.arxiv_2408_14120.pairedOp`,
  `Papers.arxiv_2408_14120.transposedPairedOp`,
  `Papers.arxiv_2408_14120.singularIntegralOp_eq_pairedOp`.
- Standing symbol pair predicates and unbounded quotient Toeplitz operators:
  `Papers.arxiv_2408_14120.IsStandingPair`, `Papers.arxiv_2408_14120.IsNondegeneratePair`,
  `Papers.arxiv_2408_14120.quotientToeplitzDomain`,
  `Papers.arxiv_2408_14120.quotientToeplitzOp`, `Papers.arxiv_2408_14120.quotientToeplitzKer`,
  `Papers.arxiv_2408_14120.coanalyticEvalInfty`.

## Source correspondence

- M. Cristina Câmara and Jonathan R. Partington, *Kernels of paired operators and their adjoints*,
  `arXiv:2408.14120v2` (`main.tex`):
  - Section 1: `cauchySingularOp`,
    `singularIntegralOp_eq_pairedOp`, `pairedOp`, `transposedPairedOp`, `IsStandingPair`,
    `IsNondegeneratePair`.
  - Section 3 (`\label{eq:17jul3.2}`–`\label{eq:17jul3.3}`): `quotientToeplitzDomain`,
    `quotientToeplitzOp`, `quotientToeplitzKer`.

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

/-! ### 1. Multiplier Action and Orthogonal Projection Algebra on $L^2(\mathbb{T})$ -/

section MultiplierAlgebra

/-- Linearity of the $L^\infty$ action on $L^2(\mathbb{T})$ in the vector argument. -/
theorem lpSMul_add (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    a • (f + g) = a • f + a • g := by
  rw [← Lp.multiplicationOperator_apply, map_add, Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_apply]

theorem lpSMul_sub (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    a • (f - g) = a • f - a • g := by
  rw [← Lp.multiplicationOperator_apply, map_sub, Lp.multiplicationOperator_apply,
    Lp.multiplicationOperator_apply]

theorem lpSMul_neg (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    a • (-f) = -(a • f) := by
  rw [← Lp.multiplicationOperator_apply, map_neg, Lp.multiplicationOperator_apply]

theorem lpSMul_zero (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    a • (0 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = 0 := by
  rw [← Lp.multiplicationOperator_apply, map_zero]

theorem lpSMul_smul_scalar (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (c : ℂ)
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    a • (c • f) = c • (a • f) := by
  rw [← Lp.multiplicationOperator_apply, map_smul, Lp.multiplicationOperator_apply]

/-- Linearity of the $L^\infty$ action on $L^2(\mathbb{T})$ in the symbol argument. -/
theorem add_lpSMul (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (a + b) • f = a • f + b • f := by
  rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_add, add_apply,
    Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply]

theorem zero_lpSMul (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) • f = 0 := by
  rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_zero, zero_apply]

theorem smul_lpSMul (c : ℂ) (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (c • a) • f = c • (a • f) := by
  rw [← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_smul, smul_apply,
    Lp.multiplicationOperator_apply]

theorem neg_lpSMul (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (-a) • f = -(a • f) := by
  have h := smul_lpSMul (-1 : ℂ) a f
  rwa [neg_one_smul, neg_one_smul] at h

theorem sub_lpSMul (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (a - b) • f = a • f - b • f := by
  rw [sub_eq_add_neg, add_lpSMul, neg_lpSMul, ← sub_eq_add_neg]

theorem one_lpSMul (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    (1 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) • f = f := by
  have h1 : (1 : LinfT) = algebraMap ℂ LinfT 1 := (map_one _).symm
  rw [h1, ← Lp.multiplicationOperator_apply, Lp.multiplicationOperator_algebraMap, one_smul,
    ContinuousLinearMap.id_apply]

/-- Associativity $a \cdot (b \cdot f) = (a b) \cdot f$ of the $L^\infty$ action on $L^2$. -/
theorem lpSMul_lpSMul (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    a • (b • f) = (a * b) • f := by
  rw [← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator,
    Lp.multiplicationOperator_apply]

/-- Conjugation compatibility $\overline{a f} = \bar a \bar f$ of the $L^\infty$ action on $L^2$. -/
theorem star_lpSMul (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    star (a • f) = star a • star f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (a • f), Lp.coeFn_lpSMul (r := 2) a f,
    Lp.coeFn_lpSMul (r := 2) (star a) (star f), Lp.coeFn_star a, Lp.coeFn_star f]
    with t h1 h2 h3 h4 h5
  simp only [h1, h2, h3, h4, h5, Pi.star_apply, Pi.smul_apply', smul_eq_mul, star_mul']

/-- $P^- f = 0 \iff f \in H^2_+$. -/
theorem starProjection_orthogonal_eq_zero_iff {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    hardySubmoduleᗮ.starProjection f = 0 ↔ f ∈ hardySubmodule := by
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]

/-- $P^+ f = 0 \iff f \in H^2_-$. -/
theorem starProjection_eq_zero_iff {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    hardySubmodule.starProjection f = 0 ↔ f ∈ hardySubmoduleᗮ :=
  hardySubmodule.starProjection_apply_eq_zero_iff

end MultiplierAlgebra

/-! ### 2. Cauchy Singular Integral, Paired, and Transposed Paired Operators on $L^2(\mathbb{T})$ -/

/-- Orthogonal decomposition $I = P^+ + P^-$ of the identity on $L^2(\mathbb{T})$. -/
theorem id_eq_starProjection_add :
    hardySubmodule.starProjection + hardySubmoduleᗮ.starProjection =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
  ContinuousLinearMap.ext fun f ↦ hardySubmodule.starProjection_add_starProjection_orthogonal f

/-- The Cauchy singular integral operator $S_{\mathbb{T}} = P^+ - P^-$ on $L^2(\mathbb{T})$. -/
def cauchySingularOp :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  hardySubmodule.starProjection - hardySubmoduleᗮ.starProjection

/-- Explicit formula for `cauchySingularOp`. -/
theorem cauchySingularOp_def :
    cauchySingularOp = hardySubmodule.starProjection - hardySubmoduleᗮ.starProjection := (rfl)

/-- Pointwise evaluation of `cauchySingularOp`. -/
@[simp] theorem cauchySingularOp_apply (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    cauchySingularOp f = hardySubmodule.starProjection f - hardySubmoduleᗮ.starProjection f :=
  (rfl)

/-- Involution identity $S_{\mathbb{T}}^2 = I$ on $L^2(\mathbb{T})$. -/
@[simp] theorem cauchySingularOp_comp_self :
    cauchySingularOp ∘L cauchySingularOp =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have h1 : hardySubmodule.starProjection (hardySubmodule.starProjection f) =
      hardySubmodule.starProjection f :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ f)
  have h2 : hardySubmodule.starProjection (hardySubmoduleᗮ.starProjection f) = 0 :=
    starProjection_eq_zero_iff.mpr (Submodule.starProjection_apply_mem _ f)
  have h3 : hardySubmoduleᗮ.starProjection (hardySubmodule.starProjection f) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.starProjection_apply_mem _ f)
  have h4 : hardySubmoduleᗮ.starProjection (hardySubmoduleᗮ.starProjection f) =
      hardySubmoduleᗮ.starProjection f :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ f)
  simp only [ContinuousLinearMap.comp_apply, cauchySingularOp_apply, map_sub, h1, h2, h3, h4,
    sub_zero, zero_sub, sub_neg_eq_add, ContinuousLinearMap.id_apply]
  exact hardySubmodule.starProjection_add_starProjection_orthogonal f

/-- The **paired operator** $S_{a,b} = M_a P^+ + M_b P^-$ on $L^2(\mathbb{T})$ for bounded symbols
$a, b \in L^\infty(\mathbb{T})$. -/
def pairedOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  Lp.multiplicationOperator (E := ℂ) a ∘L hardySubmodule.starProjection +
    Lp.multiplicationOperator (E := ℂ) b ∘L hardySubmoduleᗮ.starProjection

/-- Explicit operator formula for `pairedOp`. -/
theorem pairedOp_def (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    pairedOp a b = Lp.multiplicationOperator (E := ℂ) a ∘L hardySubmodule.starProjection +
      Lp.multiplicationOperator (E := ℂ) b ∘L hardySubmoduleᗮ.starProjection := (rfl)

/-- Pointwise evaluation of `pairedOp`. -/
@[simp] theorem pairedOp_apply (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    pairedOp a b f = a • hardySubmodule.starProjection f + b • hardySubmoduleᗮ.starProjection f :=
  by
    simp only [pairedOp_def, add_apply, ContinuousLinearMap.comp_apply,
      Lp.multiplicationOperator_apply]

/-- The **transposed paired operator** $\Sigma_{a,b} = P^+ M_a + P^- M_b$ on $L^2(\mathbb{T})$ for
bounded symbols $a, b \in L^\infty(\mathbb{T})$. -/
def transposedPairedOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a +
    hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b

/-- Explicit operator formula for `transposedPairedOp`. -/
theorem transposedPairedOp_def (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp a b =
      hardySubmodule.starProjection ∘L Lp.multiplicationOperator (E := ℂ) a +
        hardySubmoduleᗮ.starProjection ∘L Lp.multiplicationOperator (E := ℂ) b := (rfl)

/-- Pointwise evaluation of `transposedPairedOp`. -/
@[simp] theorem transposedPairedOp_apply (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp a b f =
      hardySubmodule.starProjection (a • f) + hardySubmoduleᗮ.starProjection (b • f) := by
  simp only [transposedPairedOp_def, add_apply, ContinuousLinearMap.comp_apply,
    Lp.multiplicationOperator_apply]

/-- Kernel membership $f \in \ker S_{a,b} \iff a P^+ f + b P^- f = 0$. -/
theorem mem_ker_pairedOp_iff {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    f ∈ LinearMap.ker (pairedOp a b).toLinearMap ↔
      a • hardySubmodule.starProjection f + b • hardySubmoduleᗮ.starProjection f = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, pairedOp_apply]

/-- Kernel membership $f \in \ker \Sigma_{a,b} \iff P^+(a f) = 0 \text{ and } P^-(b f) = 0$. -/
theorem mem_ker_transposedPairedOp_iff {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} :
    f ∈ LinearMap.ker (transposedPairedOp a b).toLinearMap ↔
      hardySubmodule.starProjection (a • f) = 0 ∧
        hardySubmoduleᗮ.starProjection (b • f) = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, transposedPairedOp_apply]
  constructor
  · intro h
    have hp : hardySubmodule.starProjection (a • f) = 0 := by
      have := congrArg hardySubmodule.starProjection h
      rwa [map_add, map_zero,
        Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _),
        starProjection_eq_zero_iff.mpr (Submodule.starProjection_apply_mem _ _),
        add_zero] at this
    exact ⟨hp, by rwa [hp, zero_add] at h⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, add_zero]

/-- Rewriting the singular integral operator $a I + b S_{\mathbb{T}}$ as the paired operator
$S_{a+b, a-b}$. -/
theorem singularIntegralOp_eq_pairedOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Lp.multiplicationOperator (E := ℂ) a +
      Lp.multiplicationOperator (E := ℂ) b ∘L cauchySingularOp =
    pairedOp (a + b) (a - b) := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  have hf : a • f = a • (hardySubmodule.starProjection f + hardySubmoduleᗮ.starProjection f) :=
    congrArg (a • ·) (hardySubmodule.starProjection_add_starProjection_orthogonal f).symm
  simp only [add_apply, ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply,
    cauchySingularOp_apply, pairedOp_apply]
  rw [hf, lpSMul_add, lpSMul_sub, add_lpSMul, sub_lpSMul]
  abel

theorem pairedOp_zero_zero :
    pairedOp (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) 0 = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [pairedOp_apply, zero_lpSMul, zero_lpSMul, add_zero, zero_apply]

theorem transposedPairedOp_zero_zero :
    transposedPairedOp (0 : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) 0 = 0 := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [transposedPairedOp_apply, zero_lpSMul, map_zero, map_zero, add_zero, zero_apply]

theorem pairedOp_add (a₁ b₁ a₂ b₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    pairedOp (a₁ + a₂) (b₁ + b₂) = pairedOp a₁ b₁ + pairedOp a₂ b₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [pairedOp_apply, add_apply, add_lpSMul]
  abel

theorem pairedOp_sub (a₁ b₁ a₂ b₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    pairedOp (a₁ - a₂) (b₁ - b₂) = pairedOp a₁ b₁ - pairedOp a₂ b₂ := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [pairedOp_apply, sub_apply, sub_lpSMul]
  abel

theorem pairedOp_smul (c : ℂ) (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    pairedOp (c • a) (c • b) = c • pairedOp a b := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [pairedOp_apply, smul_apply, smul_lpSMul, smul_add]

theorem transposedPairedOp_add (a₁ b₁ a₂ b₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp (a₁ + a₂) (b₁ + b₂) = transposedPairedOp a₁ b₁ + transposedPairedOp a₂ b₂ :=
  by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [transposedPairedOp_apply, add_apply, add_lpSMul, map_add]
    abel

theorem transposedPairedOp_sub (a₁ b₁ a₂ b₂ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp (a₁ - a₂) (b₁ - b₂) = transposedPairedOp a₁ b₁ - transposedPairedOp a₂ b₂ :=
  by
    refine ContinuousLinearMap.ext fun f ↦ ?_
    simp only [transposedPairedOp_apply, sub_apply, sub_lpSMul, map_sub]
    abel

theorem transposedPairedOp_smul (c : ℂ) (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp (c • a) (c • b) = c • transposedPairedOp a b := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simp only [transposedPairedOp_apply, smul_apply, smul_lpSMul, map_smul, smul_add]

/-- A paired operator with equal symbols $S_{\eta,\eta}$ equals the multiplication operator
$M_\eta$. -/
@[simp] theorem pairedOp_self (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    pairedOp η η = Lp.multiplicationOperator (E := ℂ) η := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [pairedOp_apply, ← lpSMul_add, hardySubmodule.starProjection_add_starProjection_orthogonal,
    Lp.multiplicationOperator_apply]

/-- A transposed paired operator with equal symbols $\Sigma_{\eta,\eta}$ equals the multiplication
operator $M_\eta$. -/
@[simp] theorem transposedPairedOp_self (η : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    transposedPairedOp η η = Lp.multiplicationOperator (E := ℂ) η := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [transposedPairedOp_apply, hardySubmodule.starProjection_add_starProjection_orthogonal,
    Lp.multiplicationOperator_apply]

/-- Evaluation of $S_{a,b}$ on an analytic vector $f \in H^2_+$. -/
theorem pairedOp_apply_of_mem_hardySubmodule (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} (hf : f ∈ hardySubmodule) :
    pairedOp a b f = a • f := by
  have h1 : hardySubmodule.starProjection f = f := Submodule.starProjection_eq_self_iff.mpr hf
  have h2 : hardySubmoduleᗮ.starProjection f = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero hf
  rw [pairedOp_apply, h1, h2, lpSMul_zero, add_zero]

/-- Evaluation of $S_{a,b}$ on a coanalytic vector $f \in H^2_-$. -/
theorem pairedOp_apply_of_mem_orthogonal (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} (hf : f ∈ hardySubmoduleᗮ) :
    pairedOp a b f = b • f := by
  have h1 : hardySubmodule.starProjection f = 0 := starProjection_eq_zero_iff.mpr hf
  have h2 : hardySubmoduleᗮ.starProjection f = f := Submodule.starProjection_eq_self_iff.mpr hf
  rw [pairedOp_apply, h1, h2, lpSMul_zero, zero_add]

/-! ### 3. Standing Symbol Pairs, Quotient Toeplitz Operators, and Point Evaluations -/

/-- The standing symbol-pair assumption: $a \ne 0$ a.e. on $\mathbb{T}$, $b \ne 0$ a.e. on
$\mathbb{T}$, and either $a = b$ in $L^\infty(\mathbb{T})$ or $a - b \ne 0$ a.e. on $\mathbb{T}$. -/
def IsStandingPair (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
    (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
    (a = b ∨ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)

/-- Explicit propositional formula for `IsStandingPair`. -/
theorem isStandingPair_def (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsStandingPair a b =
      ((∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
        (a = b ∨ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t)) := (rfl)

/-- Definitional characterization of `IsStandingPair`. -/
@[simp] theorem isStandingPair_iff {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsStandingPair a b ↔
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) ∧
        (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) ∧
        (a = b ∨ ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t) := Iff.rfl

theorem IsStandingPair.symm {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsStandingPair a b) : IsStandingPair b a :=
  ⟨h.2.1, h.1, h.2.2.imp Eq.symm (fun hne ↦ hne.mono fun _ ht ↦ ht.symm)⟩

theorem IsStandingPair.left_ne_zero {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsStandingPair a b) : a ≠ 0 := fun ha ↦ by
  obtain ⟨t, ht1, ht0⟩ := (h.1.and (ha ▸ Lp.coeFn_zero ℂ ∞ μT)).exists
  exact ht1 ht0

theorem IsStandingPair.right_ne_zero {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsStandingPair a b) : b ≠ 0 :=
  h.symm.left_ne_zero

theorem IsStandingPair.star {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsStandingPair a b) : IsStandingPair (star a) (star b) := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h.1, Lp.coeFn_star a] with t ha hst
    rw [hst, Pi.star_apply, star_ne_zero]
    exact ha
  · filter_upwards [h.2.1, Lp.coeFn_star b] with t hb hst
    rw [hst, Pi.star_apply, star_ne_zero]
    exact hb
  · rcases h.2.2 with rfl | hne
    · exact Or.inl rfl
    · refine Or.inr ?_
      filter_upwards [hne, Lp.coeFn_star a, Lp.coeFn_star b] with t hne' hsa hsb
      rw [hsa, hsb, Pi.star_apply, Pi.star_apply]
      exact fun heq ↦ hne' (star_injective heq)

/-- A symbol pair $(a,b)$ is **nondegenerate** if it satisfies `IsStandingPair a b` and $a \ne b$.
-/
def IsNondegeneratePair (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) : Prop :=
  IsStandingPair a b ∧ a ≠ b

/-- Explicit propositional formula for `IsNondegeneratePair`. -/
theorem isNondegeneratePair_def (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsNondegeneratePair a b = (IsStandingPair a b ∧ a ≠ b) := (rfl)

/-- Definitional characterization of `IsNondegeneratePair`. -/
@[simp] theorem isNondegeneratePair_iff {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} :
    IsNondegeneratePair a b ↔ IsStandingPair a b ∧ a ≠ b := Iff.rfl

theorem IsNondegeneratePair.ae_ne {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsNondegeneratePair a b) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ b t :=
  h.1.2.2.resolve_left h.2

theorem IsNondegeneratePair.ae_sub_ne_zero {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsNondegeneratePair a b) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (a - b) t ≠ 0 := by
  filter_upwards [h.ae_ne, Lp.coeFn_sub a b] with t hne hsub
  rw [hsub, Pi.sub_apply, sub_ne_zero]
  exact hne

theorem IsNondegeneratePair.symm {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsNondegeneratePair a b) : IsNondegeneratePair b a :=
  ⟨h.1.symm, h.2.symm⟩

theorem IsNondegeneratePair.star {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (h : IsNondegeneratePair a b) : IsNondegeneratePair (star a) (star b) :=
  ⟨h.1.star, fun heq ↦ h.2 (star_injective heq)⟩

/-- Domain $\mathcal{D}_{a/b} = \{f \in H^2_+ : (a/b) f \in L^2(\mathbb{T})\}$ of the (generally
unbounded) quotient Toeplitz operator $T_{a/b}$. -/
def quotientToeplitzDomain (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ HardySpace where
  carrier := {f : HardySpace |
    MemLp (fun t : UnitAddCircle ↦
      (a t / b t) * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
      2 (AddCircle.haarAddCircle (T := 1))}
  add_mem' {f g} hf hg := by
    have hae : (fun t : UnitAddCircle ↦ (a t / b t) * (f : L2T) t + (a t / b t) * (g : L2T) t)
        =ᵐ[μT] fun t ↦ (a t / b t) * ((f + g : HardySpace) : L2T) t := by
      filter_upwards [Lp.coeFn_add (f : L2T) (g : L2T)] with t ht
      change _ = (a t / b t) * ((f : L2T) + (g : L2T)) t
      rw [ht, Pi.add_apply, mul_add]
    exact (hf.add hg).ae_eq hae
  zero_mem' := by
    have hae : (0 : UnitAddCircle → ℂ) =ᵐ[μT]
        fun t : UnitAddCircle ↦ (a t / b t) * ((0 : HardySpace) : L2T) t := by
      filter_upwards [Lp.coeFn_zero ℂ 2 μT] with t ht
      change 0 = (a t / b t) * (0 : L2T) t
      rw [ht, Pi.zero_apply, mul_zero]
    exact MemLp.zero.ae_eq hae
  smul_mem' c {f} hf := by
    have hae : (c • fun t : UnitAddCircle ↦ (a t / b t) * (f : L2T) t) =ᵐ[μT]
        fun t ↦ (a t / b t) * ((c • f : HardySpace) : L2T) t := by
      filter_upwards [Lp.coeFn_smul c (f : L2T)] with t ht
      change c * ((a t / b t) * (f : L2T) t) = (a t / b t) * (c • (f : L2T)) t
      rw [ht, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact (hf.const_smul c).ae_eq hae

/-- Membership characterization for `quotientToeplitzDomain`. -/
@[simp] theorem mem_quotientToeplitzDomain_iff
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} {f : HardySpace} :
    f ∈ quotientToeplitzDomain a b ↔
      MemLp (fun t : UnitAddCircle ↦
        (a t / b t) * (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
        2 (AddCircle.haarAddCircle (T := 1)) := Iff.rfl

/-- Equivalent witness-based characterization of `quotientToeplitzDomain` when $b \ne 0$ a.e.:
$f \in \mathcal{D}_{a/b}$ iff $a f = b g$ in $L^2(\mathbb{T})$ for some $g \in L^2(\mathbb{T})$. -/
theorem mem_quotientToeplitzDomain_iff_exists_smul_eq
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) {f : HardySpace} :
    f ∈ quotientToeplitzDomain a b ↔
      ∃ g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)),
        b • g = a • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  constructor
  · intro hf
    refine ⟨hf.toLp _, Lp.ext ?_⟩
    filter_upwards [hb, hf.coeFn_toLp, Lp.coeFn_lpSMul (r := 2) b (hf.toLp _),
      Lp.coeFn_lpSMul (r := 2) a (f : L2T)] with t hbt hg hbg haf
    rw [hbg, haf, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, hg, ← mul_assoc,
      mul_div_cancel₀ _ hbt]
  · rintro ⟨g, hg⟩
    have hae : (g : UnitAddCircle → ℂ) =ᵐ[μT]
        fun t : UnitAddCircle ↦ (a t / b t) * (f : L2T) t := by
      have hg_ae : ((b • g : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
          ((a • (f : L2T) : L2T) : UnitAddCircle → ℂ) := by rw [hg]
      filter_upwards [hb, hg_ae, Lp.coeFn_lpSMul (r := 2) b g,
        Lp.coeFn_lpSMul (r := 2) a (f : L2T)] with t hbt heq hbg haf
      rw [hbg, haf, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul] at heq
      rw [div_mul_eq_mul_div, ← heq, mul_div_cancel_left₀ _ hbt]
    exact (Lp.memLp g).ae_eq hae

/-- The (generally unbounded) quotient Toeplitz linear map
$T_{a/b} : \mathcal{D}_{a/b} \to H^2_+$, $f \mapsto P^+((a/b) f)$. -/
def quotientToeplitzOp (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ↥(quotientToeplitzDomain a b) →ₗ[ℂ] HardySpace where
  toFun f := hardySubmodule.orthogonalProjectionOnto (f.2.toLp _)
  map_add' f g := by
    have h_eq : ((f + g).2 : MemLp _ 2 μT).toLp _ = f.2.toLp _ + g.2.toLp _ := by
      apply Lp.ext
      filter_upwards [((f + g).2 : MemLp _ 2 μT).coeFn_toLp, f.2.coeFn_toLp, g.2.coeFn_toLp,
        Lp.coeFn_add (f.2.toLp _) (g.2.toLp _), Lp.coeFn_add (f.1 : L2T) (g.1 : L2T)]
        with t hfg hf hg hadd hadd1
      rw [hfg, hadd, Pi.add_apply, hf, hg]
      change (a t / b t) * ((f.1 : L2T) + (g.1 : L2T)) t = _
      rw [hadd1, Pi.add_apply, mul_add]
    rw [h_eq, map_add]
  map_smul' c f := by
    have h_eq : ((c • f).2 : MemLp _ 2 μT).toLp _ = c • f.2.toLp _ := by
      apply Lp.ext
      filter_upwards [((c • f).2 : MemLp _ 2 μT).coeFn_toLp, f.2.coeFn_toLp,
        Lp.coeFn_smul c (f.2.toLp _), Lp.coeFn_smul c (f.1 : L2T)] with t hcf hf hsm hsm1
      rw [hcf, hsm, Pi.smul_apply, hf, smul_eq_mul]
      change (a t / b t) * (c • (f.1 : L2T)) t = _
      rw [hsm1, Pi.smul_apply, smul_eq_mul, mul_left_comm]
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg hardySubmodule.orthogonalProjectionOnto h_eq

/-- Kernel $\ker T_{a/b} \subseteq H^2_+$ of `quotientToeplitzOp a b`, viewed as a submodule of
`TauCeti.HardySpace`. -/
def quotientToeplitzKer (a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    Submodule ℂ HardySpace :=
  (LinearMap.ker (quotientToeplitzOp a b)).map (quotientToeplitzDomain a b).subtype

/-- Membership characterization of `quotientToeplitzKer` when $b \ne 0$ a.e.: $f \in \ker T_{a/b}$
iff $a f + b g = 0$ in $L^2(\mathbb{T})$ for some $g \in H^2_-$. -/
theorem mem_quotientToeplitzKer_iff_exists_orthogonal
    {a b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) {f : HardySpace} :
    f ∈ quotientToeplitzKer a b ↔
      ∃ g ∈ hardySubmoduleᗮ,
        a • (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) + b • g = 0 := by
  constructor
  · rintro ⟨⟨f, hf_dom⟩, hf_ker, rfl⟩
    let q : L2T := hf_dom.toLp _
    have hq_orth : q ∈ hardySubmoduleᗮ := by
      have h0 : hardySubmodule.starProjection q = 0 :=
        congrArg Subtype.val (LinearMap.mem_ker.mp hf_ker)
      exact starProjection_eq_zero_iff.mp h0
    have hbq : b • q = a • (f : L2T) := by
      apply Lp.ext
      filter_upwards [hb, hf_dom.coeFn_toLp, Lp.coeFn_lpSMul (r := 2) b q,
        Lp.coeFn_lpSMul (r := 2) a (f : L2T)] with t hbt hqt hbq' haf
      rw [hbq', haf, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, hqt, ← mul_assoc,
        mul_div_cancel₀ _ hbt]
    refine ⟨-q, hardySubmoduleᗮ.neg_mem hq_orth, ?_⟩
    change a • (f : L2T) + b • (-q) = 0
    rw [lpSMul_neg, hbq, add_neg_cancel]
  · rintro ⟨g, hg_orth, h_eq⟩
    have hbg : b • (-g) = a • (f : L2T) := by
      rw [lpSMul_neg, neg_eq_iff_eq_neg]
      exact eq_neg_of_add_eq_zero_right h_eq
    have hf_dom : f ∈ quotientToeplitzDomain a b :=
      (mem_quotientToeplitzDomain_iff_exists_smul_eq hb).mpr ⟨-g, hbg⟩
    have hbg_ae : ((b • (-g) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
        ((a • (f : L2T) : L2T) : UnitAddCircle → ℂ) := by rw [hbg]
    have hq_eq : hf_dom.toLp _ = -g := by
      apply Lp.ext
      filter_upwards [hb, hf_dom.coeFn_toLp, Lp.coeFn_neg g,
        Lp.coeFn_lpSMul (r := 2) b (-g), Lp.coeFn_lpSMul (r := 2) a (f : L2T), hbg_ae]
        with t hbt hqt hneg hbg' haf heq
      rw [hbg', haf, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul] at heq
      rw [hqt, div_mul_eq_mul_div, ← heq, mul_div_cancel_left₀ _ hbt, hneg]
    refine ⟨⟨f, hf_dom⟩, ?_, rfl⟩
    change quotientToeplitzOp a b ⟨f, hf_dom⟩ = 0
    apply Subtype.ext
    change hardySubmodule.starProjection (hf_dom.toLp _) = 0
    rw [hq_eq, map_neg, neg_eq_zero, starProjection_eq_zero_iff]
    exact hg_orth

/-- When $a = c b$ with $c \in L^\infty(\mathbb{T})$ and $b \ne 0$ a.e., the unbounded quotient
Toeplitz kernel $\ker T_{a/b}$ coincides with the bounded Toeplitz kernel $\ker T_c$. -/
theorem quotientToeplitzKer_mul_right (c : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {b : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    quotientToeplitzKer (c * b) b = LinearMap.ker (toeplitz c).toLinearMap := by
  ext f
  rw [mem_quotientToeplitzKer_iff_exists_orthogonal hb, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨g, hg, heq⟩
    apply Subtype.ext
    rw [coe_toeplitz_apply, ZeroMemClass.coe_zero]
    have heq_ae : (((c * b) • (f : L2T) + b • g : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
        ((0 : L2T) : UnitAddCircle → ℂ) := by rw [heq]
    have hcf : c • (f : L2T) = -g := by
      apply Lp.ext
      filter_upwards [hb, Lp.coeFn_mul c b, Lp.coeFn_lpSMul (r := 2) (c * b) (f : L2T),
        Lp.coeFn_lpSMul (r := 2) c (f : L2T), Lp.coeFn_lpSMul (r := 2) b g,
        Lp.coeFn_add ((c * b) • (f : L2T)) (b • g), Lp.coeFn_zero ℂ 2 μT,
        Lp.coeFn_neg g, heq_ae]
        with t hbt hcb hcbf hcf' hbg hadd h0 hneg heqt
      rw [hadd, Pi.add_apply, hcbf, hbg, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul,
        hcb, Pi.mul_apply, h0, Pi.zero_apply] at heqt
      have h1 : b t * (c t * (f : L2T) t + g t) = 0 := by linear_combination heqt
      have h2 : c t * (f : L2T) t + g t = 0 := (mul_eq_zero.mp h1).resolve_left hbt
      rw [hcf', hneg, Pi.smul_apply', Pi.neg_apply, smul_eq_mul]
      exact eq_neg_of_add_eq_zero_left h2
    rw [hcf, map_neg, neg_eq_zero, starProjection_eq_zero_iff]
    exact hg
  · intro hf
    have hp0 : hardySubmodule.starProjection (c • (f : L2T)) = 0 := by
      have := congrArg Subtype.val hf
      rwa [coe_toeplitz_apply] at this
    have hc_orth : c • (f : L2T) ∈ hardySubmoduleᗮ :=
      starProjection_eq_zero_iff.mp hp0
    refine ⟨-(c • (f : L2T)), hardySubmoduleᗮ.neg_mem hc_orth, ?_⟩
    rw [lpSMul_neg, lpSMul_lpSMul, mul_comm b c, add_neg_cancel]

/-- Evaluation at $\infty$ of $z f_-$ for $f_- \in H^2_-$, equal to
$\overline{(\bar z \overline{f_-})(0)}$ and to the $(-1)$-st Fourier coefficient
$\widehat{f_-}(-1)$. -/
def coanalyticEvalInfty (f : ↥hardySubmoduleᗮ) : ℂ :=
  starRingEnd ℂ ((coanalyticConjFlip f).diskFunction 0)

/-- Explicit formula for `coanalyticEvalInfty`. -/
theorem coanalyticEvalInfty_def (f : ↥hardySubmoduleᗮ) :
    coanalyticEvalInfty f = starRingEnd ℂ ((coanalyticConjFlip f).diskFunction 0) := (rfl)

/-- `coanalyticEvalInfty f` equals the $(-1)$-st Fourier coefficient of $f \in H^2_-$. -/
theorem coanalyticEvalInfty_eq_fourierCoeff (f : ↥hardySubmoduleᗮ) :
    coanalyticEvalInfty f =
      fourierCoeff ((f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) : UnitAddCircle → ℂ) (-1) := by
  rw [coanalyticEvalInfty_def, HardySpace.diskFunction_apply_zero]
  have h1 : fourierCoeff ((coanalyticConjFlip f : L2T) : UnitAddCircle → ℂ) 0 =
      hardyBasis.repr (coanalyticConjFlip f) 0 := (hardyBasis_repr _ 0).symm
  rw [h1, hardyBasis_repr_coanalyticConjFlip, negativeHardyBasis_repr, Nat.cast_zero, neg_zero,
    zero_sub, starRingEnd_self_apply]

end Papers.arxiv_2408_14120
