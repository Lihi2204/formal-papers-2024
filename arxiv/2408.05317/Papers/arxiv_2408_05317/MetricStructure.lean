module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fahimeh Arabyani Neyshaburi, Ali Akbar
   Arefijamaal, Ghadir Sadeghi, "Topological structure of projective Hilbert spaces associated
   with phase retrieval vectors", arXiv:2408.05317, https://arxiv.org/abs/2408.05317. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_05317.Preliminaries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Metric Structures on the Projective Phase Quotient

This module formalizes Section 3 of Arabyani Neyshaburi, Arefijamaal, and Sadeghi
(`arXiv:2408.05317`):

- The Bures–Wasserstein metric $D(\hat{x}, \hat{y}) = \min_{|\lambda|=1} \|x - \lambda y\| =
  \sqrt{\|x\|^2 + \|y\|^2 - 2|\langle x, y \rangle|}$ on $\hat{\mathcal{H}}$.
- The frame-induced distance
  $d_\Phi(\hat{x}, \hat{y}) =
  \sup_{j \in I} \min_{|\lambda|=1} |\langle x - \lambda y, \phi_j \rangle|$
  for a bounded family $\Phi$, proving that $d_\Phi$ is a pseudometric and is a metric if and
  only if $\Phi$ does phase retrieval (Theorem 3.1), together with the closed formula
  $d_\Phi(\hat{x}, \hat{y}) =
  \sup_{j \in I} \bigl||\langle x, \phi_j \rangle| - |\langle y, \phi_j \rangle|\bigr|$
  (Proposition 3.2) and the comparison $d_\Phi \le \sqrt{B}\,D$ for Bessel sequences.
- The uniform phase-aligned distance
  $\mathfrak{D}(\hat{x}, \hat{y}) =
  \min_{|\lambda|=1} \sup_{j \in I} |\langle x - \lambda y, \phi_j \rangle|$
  and its norm equivalence $D \le \sqrt{m/A}\,\mathfrak{D}$ in finite dimensions.
- Explicit computation of $D$, $d_\Phi$, and $\mathfrak{D}$ for the four-vector phase retrieval
  frame $\{(1,0), (0,1), (1,1), (1,i)\}$ in $\mathbb{C}^2$ (Example 3.3).
- Completeness of $(\hat{\mathcal{H}}_n, d_\Phi)$ in finite dimensions (Theorem 3.4) and
  incompleteness of $(\hat{\ell}^2(\mathbb{N}), d_\Phi)$ in infinite dimensions (Example 3.5).

## Main declarations

- `buresWassersteinDist`, `buresWassersteinDist_eq_sqrt`, `buresWassersteinMetricSpace`:
  the Bures–Wasserstein metric $D$ on $\hat{\mathcal{H}}$.
- `frameQuotientDist`, `frameQuotientDist_eq_iSup_abs_sub`, `frameQuotientPseudoMetricSpace`,
  `frameQuotientMetricSpace`, `doesPhaseRetrieval_iff_frameQuotientDist_eq_zero`:
  the frame-induced metric $d_\Phi$ (Theorem 3.1 and Proposition 3.2).
- `frameQuotientDist_le_sqrt_mul_buresWassersteinDist`:
  the Bessel domination bound $d_\Phi(\hat{x}, \hat{y}) \le \sqrt{B}\,D(\hat{x}, \hat{y})$.
- `uniformFrameQuotientDist`, `uniformFrameQuotientPseudoMetricSpace`,
  `buresWassersteinDist_le_sqrt_div_mul_uniformFrameQuotientDist`:
  the uniform distance $\mathfrak{D}$ and its finite-dimensional equivalence with $D$.
- `example33Frame`, `example33Frame_doesPhaseRetrieval`, `example33_buresWassersteinDist`,
  `example33_frameQuotientDist`, `example33_uniformFrameQuotientDist`:
  explicit verification of Example 3.3 in $\mathbb{C}^2$.
- `completeSpace_frameQuotientDist_of_finiteDimensional`:
  Theorem 3.4 (completeness of $(\hat{\mathcal{H}}_n, d_\Phi)$).
- `stdBasisL2`, `incompleteSeqL2`, `not_completeSpace_frameQuotientDist_l2`:
  Example 3.5 (incompleteness in $\ell^2(\mathbb{N})$).

## Source correspondence

- Equation : `buresWassersteinDist`, `buresWassersteinDist_eq_sqrt`.
- Equation : `frameQuotientDist`.
- Theorem : `frameQuotientPseudoMetricSpace`, `frameQuotientMetricSpace`,
  `doesPhaseRetrieval_iff_frameQuotientDist_eq_zero`.
- Proposition : `frameQuotientDist_eq_iSup_abs_sub`.
- Equation : `frameQuotientDist_le_sqrt_mul_buresWassersteinDist`.
- Section 3 distance $\mathfrak{D}$ and Example 3.3: `uniformFrameQuotientDist`,
  `buresWassersteinDist_le_sqrt_div_mul_uniformFrameQuotientDist`, `example33Frame`,
  `example33_buresWassersteinDist`, `example33_frameQuotientDist`,
  `example33_uniformFrameQuotientDist`.
- Theorem : `completeSpace_frameQuotientDist_of_finiteDimensional`.
- Section 3 infinite-dimensional counterexample: `not_completeSpace_frameQuotientDist_l2`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set Submodule Topology
open scoped ENNReal InnerProductSpace lp RealInnerProductSpace

namespace Papers.arxiv_2408_05317

open scoped Papers.arxiv_2408_05317

/-! ### Bures–Wasserstein metric $D$ on $\hat{\mathcal{H}}$ -/

section BuresWasserstein

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma unitScalar_smul_sub_smul_fwd (c₁ c₂ c : UnitScalar 𝕜) (x y : H) :
    (c₁ : 𝕜) • x - (c : 𝕜) • ((c₂ : 𝕜) • y) =
      (c₁ : 𝕜) • (x - ((c₁⁻¹ * c * c₂ : UnitScalar 𝕜) : 𝕜) • y) := by
  have hc₁ : ‖(c₁ : 𝕜)‖ = 1 := unitScalar_norm 𝕜 c₁
  have hc₁_ne : (c₁ : 𝕜) ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₁]; exact one_ne_zero)
  rw [smul_sub, smul_smul, unitScalar_coe_mul, unitScalar_coe_mul, unitScalar_coe_inv,
    ← mul_smul]
  congr 2
  calc (c : 𝕜) * (c₂ : 𝕜)
      = ((c₁ : 𝕜) * (c₁ : 𝕜)⁻¹) * ((c : 𝕜) * (c₂ : 𝕜)) := by
        rw [mul_inv_cancel₀ hc₁_ne, one_mul]
    _ = (c₁ : 𝕜) * ((c₁ : 𝕜)⁻¹ * (c : 𝕜) * (c₂ : 𝕜)) := by ring

private lemma unitScalar_smul_sub_smul_bwd (c₁ c₂ c : UnitScalar 𝕜) (x y : H) :
    (c₁ : 𝕜) • x - ((c₁ * c * c₂⁻¹ : UnitScalar 𝕜) : 𝕜) • ((c₂ : 𝕜) • y) =
      (c₁ : 𝕜) • (x - (c : 𝕜) • y) := by
  have hc₂ : ‖(c₂ : 𝕜)‖ = 1 := unitScalar_norm 𝕜 c₂
  have hc₂_ne : (c₂ : 𝕜) ≠ 0 := norm_ne_zero_iff.mp (by rw [hc₂]; exact one_ne_zero)
  rw [smul_sub, smul_smul, unitScalar_coe_mul, unitScalar_coe_mul, unitScalar_coe_inv,
    ← mul_smul]
  congr 2
  calc (c₁ : 𝕜) * (c : 𝕜) * (c₂ : 𝕜)⁻¹ * (c₂ : 𝕜)
      = (c₁ : 𝕜) * (c : 𝕜) * ((c₂ : 𝕜)⁻¹ * (c₂ : 𝕜)) := by ring
    _ = (c₁ : 𝕜) * (c : 𝕜) := by rw [inv_mul_cancel₀ hc₂_ne, mul_one]

theorem norm_sub_unitScalar_range_eq {x₁ x₂ y₁ y₂ : H}
    (hx : phaseSetoid 𝕜 H x₁ x₂) (hy : phaseSetoid 𝕜 H y₁ y₂) :
    (Set.range fun c : UnitScalar 𝕜 ↦ ‖x₁ - (c : 𝕜) • y₁‖) =
      (Set.range fun c : UnitScalar 𝕜 ↦ ‖x₂ - (c : 𝕜) • y₂‖) := by
  rcases hx with ⟨c₁, rfl⟩
  rcases hy with ⟨c₂, rfl⟩
  ext r
  simp only [Set.mem_range, unitScalar_smul_def]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c₁⁻¹ * c * c₂, ?_⟩
    rw [unitScalar_smul_sub_smul_fwd, norm_smul, unitScalar_norm, one_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨c₁ * c * c₂⁻¹, ?_⟩
    rw [unitScalar_smul_sub_smul_bwd, norm_smul, unitScalar_norm, one_mul]

/-- The Bures–Wasserstein distance $D(\hat{x}, \hat{y}) = \min_{|\lambda| = 1} \|x - \lambda y\|$
on $\hat{\mathcal{H}}$. -/
noncomputable def buresWassersteinDist (p q : PhaseQuotient 𝕜 H) : ℝ :=
  Quotient.lift₂
    (fun x y : H ↦ sInf (Set.range fun c : UnitScalar 𝕜 ↦ ‖x - (c : 𝕜) • y‖))
    (fun _ _ _ _ hx hy ↦ congrArg sInf (norm_sub_unitScalar_range_eq hx hy))
    p q

theorem buresWassersteinDist_mk (x y : H) :
    buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y) =
      sInf (Set.range fun c : UnitScalar 𝕜 ↦ ‖x - (c : 𝕜) • y‖) := rfl

private theorem norm_sub_unitScalar_sq (x y : H) (c : UnitScalar 𝕜) :
    ‖x - (c : 𝕜) • y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * RCLike.re ((c : 𝕜) * ⟪x, y⟫_𝕜) := by
  rw [@norm_sub_sq 𝕜 H _ _ _ x ((c : 𝕜) • y), norm_smul, unitScalar_norm, one_mul,
    inner_smul_right]
  ring

private theorem two_mul_norm_inner_le_norm_sq_add (x y : H) :
    2 * ‖⟪x, y⟫_𝕜‖ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h1 : 2 * ‖⟪x, y⟫_𝕜‖ ≤ 2 * (‖x‖ * ‖y‖) := by
    gcongr
    exact norm_inner_le_norm x y
  have h2 : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
  nlinarith

private theorem exists_unitScalar_re_mul_eq_norm (z : 𝕜) :
    ∃ c : UnitScalar 𝕜, RCLike.re ((c : 𝕜) * z) = ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    exact ⟨1, by simp⟩
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_ne : (‖z‖ : 𝕜) ≠ 0 := (RCLike.ofReal_ne_zero).mpr hnorm_pos.ne'
    let c₀ : 𝕜 := starRingEnd 𝕜 z / (‖z‖ : 𝕜)
    have hc₀ : ‖c₀‖ = 1 := by
      rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hnorm_pos,
        div_self hnorm_pos.ne']
    refine ⟨⟨c₀, mem_sphere_zero_iff_norm.mpr hc₀⟩, ?_⟩
    have hmul : c₀ * z = (‖z‖ : 𝕜) := by
      dsimp only [c₀]
      rw [div_mul_eq_mul_div, RCLike.conj_mul, div_eq_iff hnorm_ne]
      norm_cast
      ring
    change RCLike.re (c₀ * z) = ‖z‖
    rw [hmul, RCLike.ofReal_re]

/-- Closed-form expression for the Bures–Wasserstein metric:
$D(\hat{x}, \hat{y}) = \sqrt{\|x\|^2 + \|y\|^2 - 2|\langle x, y \rangle|}$. -/
theorem buresWassersteinDist_eq_sqrt (x y : H) :
    buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y) =
      Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_𝕜‖) := by
  rw [buresWassersteinDist_mk]
  have hnonneg : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_𝕜‖ :=
    sub_nonneg.mpr (two_mul_norm_inner_le_norm_sq_add x y)
  apply le_antisymm
  · obtain ⟨c₀, hc₀⟩ := exists_unitScalar_re_mul_eq_norm (⟪x, y⟫_𝕜)
    have hmem : ‖x - (c₀ : 𝕜) • y‖ ∈
        Set.range fun c : UnitScalar 𝕜 ↦ ‖x - (c : 𝕜) • y‖ := ⟨c₀, rfl⟩
    refine (csInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩ hmem).trans ?_
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hnonneg, norm_sub_unitScalar_sq, hc₀]
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨c, rfl⟩
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Real.sq_sqrt hnonneg, norm_sub_unitScalar_sq]
    have hre : RCLike.re ((c : 𝕜) * ⟪x, y⟫_𝕜) ≤ ‖⟪x, y⟫_𝕜‖ := by
      calc RCLike.re ((c : 𝕜) * ⟪x, y⟫_𝕜)
          ≤ ‖(c : 𝕜) * ⟪x, y⟫_𝕜‖ := RCLike.re_le_norm _
        _ = ‖⟪x, y⟫_𝕜‖ := by rw [norm_mul, unitScalar_norm, one_mul]
    linarith

/-- Attainment of the minimum in the Bures–Wasserstein distance. -/
theorem exists_unitScalar_norm_sub_eq_buresWassersteinDist (x y : H) :
    ∃ c : UnitScalar 𝕜,
      ‖x - (c : 𝕜) • y‖ = buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y) := by
  obtain ⟨c₀, hc₀⟩ := exists_unitScalar_re_mul_eq_norm (⟪x, y⟫_𝕜)
  refine ⟨c₀, ?_⟩
  rw [buresWassersteinDist_eq_sqrt]
  have hnonneg : 0 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ‖⟪x, y⟫_𝕜‖ :=
    sub_nonneg.mpr (two_mul_norm_inner_le_norm_sq_add x y)
  apply sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _) |>.mp
  rw [Real.sq_sqrt hnonneg, norm_sub_unitScalar_sq, hc₀]

theorem buresWassersteinDist_nonneg (p q : PhaseQuotient 𝕜 H) :
    0 ≤ buresWassersteinDist p q := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change 0 ≤ buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y)
  rw [buresWassersteinDist_eq_sqrt]
  exact Real.sqrt_nonneg _

theorem buresWassersteinDist_self (p : PhaseQuotient 𝕜 H) :
    buresWassersteinDist p p = 0 := by
  refine Quotient.inductionOn p fun x ↦ ?_
  change buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk x) = 0
  rw [buresWassersteinDist_eq_sqrt, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg x)]
  have : ‖x‖ ^ 2 + ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 = 0 := by ring
  rw [this, Real.sqrt_zero]

theorem buresWassersteinDist_comm (p q : PhaseQuotient 𝕜 H) :
    buresWassersteinDist p q = buresWassersteinDist q p := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y) =
    buresWassersteinDist (phaseMk y) (phaseMk x)
  rw [buresWassersteinDist_eq_sqrt, buresWassersteinDist_eq_sqrt, ← inner_conj_symm,
    RCLike.norm_conj, add_comm]

theorem buresWassersteinDist_le_norm_sub (x y : H) :
    buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y) ≤ ‖x - y‖ := by
  rw [buresWassersteinDist_mk]
  exact csInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩ ⟨1, by simp⟩

theorem buresWassersteinDist_triangle (p q r : PhaseQuotient 𝕜 H) :
    buresWassersteinDist p r ≤ buresWassersteinDist p q + buresWassersteinDist q r := by
  refine Quotient.inductionOn₃ p q r fun x y z ↦ ?_
  change buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk z) ≤
    buresWassersteinDist (phaseMk x) (phaseMk y) +
      buresWassersteinDist (phaseMk y) (phaseMk z)
  obtain ⟨c₁, hc₁⟩ := exists_unitScalar_norm_sub_eq_buresWassersteinDist (𝕜 := 𝕜) x y
  obtain ⟨c₂, hc₂⟩ := exists_unitScalar_norm_sub_eq_buresWassersteinDist (𝕜 := 𝕜) y z
  calc buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk z)
      = buresWassersteinDist (phaseMk x) (phaseMk ((c₁ * c₂ : UnitScalar 𝕜) • z)) := by
        rw [phaseMk_smul]
    _ ≤ ‖x - ((c₁ * c₂ : UnitScalar 𝕜) : 𝕜) • z‖ := buresWassersteinDist_le_norm_sub _ _
    _ = ‖(x - (c₁ : 𝕜) • y) + (c₁ : 𝕜) • (y - (c₂ : 𝕜) • z)‖ := by
        congr 1
        rw [smul_sub, smul_smul, unitScalar_coe_mul]
        abel
    _ ≤ ‖x - (c₁ : 𝕜) • y‖ + ‖(c₁ : 𝕜) • (y - (c₂ : 𝕜) • z)‖ := norm_add_le _ _
    _ = buresWassersteinDist (phaseMk x) (phaseMk y) +
          buresWassersteinDist (phaseMk y) (phaseMk z) := by
        rw [norm_smul, unitScalar_norm, one_mul, hc₁, hc₂]

theorem eq_of_buresWassersteinDist_eq_zero {p q : PhaseQuotient 𝕜 H}
    (h : buresWassersteinDist p q = 0) : p = q := by
  revert h
  refine Quotient.inductionOn₂ p q fun x y h ↦ ?_
  change buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y) = 0 at h
  obtain ⟨c, hc⟩ := exists_unitScalar_norm_sub_eq_buresWassersteinDist (𝕜 := 𝕜) x y
  rw [h, norm_eq_zero, sub_eq_zero] at hc
  have hc_ne : (c : 𝕜) ≠ 0 := norm_ne_zero_iff.mp (by rw [unitScalar_norm]; exact one_ne_zero)
  refine phaseMk_eq_iff.mpr ⟨((c⁻¹ : UnitScalar 𝕜) : 𝕜), unitScalar_norm 𝕜 c⁻¹, ?_⟩
  rw [hc, unitScalar_coe_inv, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]

/-- The Bures–Wasserstein metric space structure on $\hat{\mathcal{H}}$. -/
@[instance_reducible]
noncomputable def buresWassersteinMetricSpace : MetricSpace (PhaseQuotient 𝕜 H) where
  dist := buresWassersteinDist
  dist_self := buresWassersteinDist_self
  dist_comm := buresWassersteinDist_comm
  dist_triangle := buresWassersteinDist_triangle
  eq_of_dist_eq_zero := eq_of_buresWassersteinDist_eq_zero

end BuresWasserstein

/-! ### Frame-induced distance $d_\Phi$ on $\hat{\mathcal{H}}$ -/

section FrameQuotientDist

variable {𝕜 : Type*} {H : Type*} {ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

theorem inner_sub_unitScalar_range_eq {x₁ x₂ y₁ y₂ : H}
    (hx : phaseSetoid 𝕜 H x₁ x₂) (hy : phaseSetoid 𝕜 H y₁ y₂) (φ : H) :
    (Set.range fun c : UnitScalar 𝕜 ↦ ‖⟪x₁ - (c : 𝕜) • y₁, φ⟫_𝕜‖) =
      (Set.range fun c : UnitScalar 𝕜 ↦ ‖⟪x₂ - (c : 𝕜) • y₂, φ⟫_𝕜‖) := by
  rcases hx with ⟨c₁, rfl⟩
  rcases hy with ⟨c₂, rfl⟩
  ext r
  simp only [Set.mem_range, unitScalar_smul_def]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c₁⁻¹ * c * c₂, ?_⟩
    rw [unitScalar_smul_sub_smul_fwd, inner_smul_left, norm_mul, RCLike.norm_conj,
      unitScalar_norm, one_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨c₁ * c * c₂⁻¹, ?_⟩
    rw [unitScalar_smul_sub_smul_bwd, inner_smul_left, norm_mul, RCLike.norm_conj,
      unitScalar_norm, one_mul]

/-- The frame-induced distance
$d_\Phi(\hat{x}, \hat{y}) =
\sup_{j \in I} \min_{|\lambda| = 1} |\langle x - \lambda y, \phi_j \rangle|$
on $\hat{\mathcal{H}}$. -/
noncomputable def frameQuotientDist (Φ : ι → H) (p q : PhaseQuotient 𝕜 H) : ℝ :=
  Quotient.lift₂
    (fun x y : H ↦ ⨆ j : ι, sInf (Set.range fun c : UnitScalar 𝕜 ↦ ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖))
    (fun _ _ _ _ hx hy ↦ by
      congr 1 with j
      exact congrArg sInf (inner_sub_unitScalar_range_eq hx hy (Φ j)))
    p q

theorem frameQuotientDist_mk (Φ : ι → H) (x y : H) :
    frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk y) =
      ⨆ j : ι, sInf (Set.range fun c : UnitScalar 𝕜 ↦ ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖) := rfl

theorem sInf_norm_inner_sub_smul (x y φ : H) :
    (sInf (Set.range fun c : UnitScalar 𝕜 ↦ ‖⟪x - (c : 𝕜) • y, φ⟫_𝕜‖)) =
      |‖⟪x, φ⟫_𝕜‖ - ‖⟪y, φ⟫_𝕜‖| := by
  let a : 𝕜 := ⟪x, φ⟫_𝕜
  let b : 𝕜 := ⟪y, φ⟫_𝕜
  have hbdd : BddBelow (Set.range fun c : UnitScalar 𝕜 ↦ ‖⟪x - (c : 𝕜) • y, φ⟫_𝕜‖) :=
    ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · by_cases ha : a = 0
    · refine (csInf_le hbdd ⟨1, rfl⟩).trans ?_
      change ‖⟪x - (1 : 𝕜) • y, φ⟫_𝕜‖ ≤ |‖a‖ - ‖b‖|
      rw [one_smul, inner_sub_left]
      change ‖a - b‖ ≤ |‖a‖ - ‖b‖|
      simp [ha]
    · by_cases hb : b = 0
      · refine (csInf_le hbdd ⟨1, rfl⟩).trans ?_
        change ‖⟪x - (1 : 𝕜) • y, φ⟫_𝕜‖ ≤ |‖a‖ - ‖b‖|
        rw [one_smul, inner_sub_left]
        change ‖a - b‖ ≤ |‖a‖ - ‖b‖|
        simp [hb]
      · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
        have ha_ne : (‖a‖ : 𝕜) ≠ 0 := (RCLike.ofReal_ne_zero).mpr ha_pos.ne'
        have hb_ne : (‖b‖ : 𝕜) ≠ 0 := (RCLike.ofReal_ne_zero).mpr hb_pos.ne'
        let c₀ : 𝕜 := (starRingEnd 𝕜 a / (‖a‖ : 𝕜)) * (b / (‖b‖ : 𝕜))
        have hc₀ : ‖c₀‖ = 1 := by
          dsimp only [c₀]
          rw [norm_mul, norm_div, norm_div, RCLike.norm_conj, RCLike.norm_ofReal,
            RCLike.norm_ofReal, abs_of_pos ha_pos, abs_of_pos hb_pos,
            div_self ha_pos.ne', div_self hb_pos.ne', mul_one]
        let u₀ : UnitScalar 𝕜 := ⟨c₀, mem_sphere_zero_iff_norm.mpr hc₀⟩
        refine (csInf_le hbdd ⟨u₀, rfl⟩).trans ?_
        change ‖⟪x - c₀ • y, φ⟫_𝕜‖ ≤ |‖a‖ - ‖b‖|
        rw [inner_sub_left, inner_smul_left]
        change ‖a - starRingEnd 𝕜 c₀ * b‖ ≤ |‖a‖ - ‖b‖|
        have hphase : starRingEnd 𝕜 c₀ * b = ((‖b‖ / ‖a‖ : ℝ) : 𝕜) * a := by
          dsimp only [c₀]
          rw [map_mul, map_div₀, map_div₀, starRingEnd_self_apply, RCLike.conj_ofReal,
            RCLike.conj_ofReal, RCLike.ofReal_div]
          calc (a / (‖a‖ : 𝕜)) * (starRingEnd 𝕜 b / (‖b‖ : 𝕜)) * b
              = (a / (‖a‖ : 𝕜)) * ((starRingEnd 𝕜 b * b) / (‖b‖ : 𝕜)) := by ring
            _ = (a / (‖a‖ : 𝕜)) * (‖b‖ : 𝕜) := by
                rw [RCLike.conj_mul]
                congr 1
                rw [div_eq_iff hb_ne]
                norm_cast
                ring
            _ = ((‖b‖ : 𝕜) / (‖a‖ : 𝕜)) * a := by ring
        rw [hphase]
        have hdiff : a - ((‖b‖ / ‖a‖ : ℝ) : 𝕜) * a =
            (((‖a‖ - ‖b‖) / ‖a‖ : ℝ) : 𝕜) * a := by
          rw [RCLike.ofReal_div, RCLike.ofReal_div, RCLike.ofReal_sub]
          field_simp [ha_ne]
        rw [hdiff, norm_mul, RCLike.norm_ofReal, abs_div,
          abs_of_pos ha_pos, div_mul_cancel₀ _ ha_pos.ne']
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨c, rfl⟩
    dsimp only
    rw [inner_sub_left, inner_smul_left]
    calc |‖⟪x, φ⟫_𝕜‖ - ‖⟪y, φ⟫_𝕜‖|
        = |‖⟪x, φ⟫_𝕜‖ - ‖starRingEnd 𝕜 (c : 𝕜) * ⟪y, φ⟫_𝕜‖| := by
          rw [norm_mul, RCLike.norm_conj, unitScalar_norm, one_mul]
      _ ≤ ‖⟪x, φ⟫_𝕜 - starRingEnd 𝕜 (c : 𝕜) * ⟪y, φ⟫_𝕜‖ := abs_norm_sub_norm_le _ _

/-- Proposition 3.2: For any family $\Phi = \{\phi_i\}_{i \in I}$,
$d_\Phi(\hat{x}, \hat{y}) =
\sup_{j \in I} \bigl| |\langle x, \phi_j \rangle| - |\langle y, \phi_j \rangle| \bigr|$. -/
theorem frameQuotientDist_eq_iSup_abs_sub (Φ : ι → H) (x y : H) :
    frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk y) =
      ⨆ j : ι, |‖⟪x, Φ j⟫_𝕜‖ - ‖⟪y, Φ j⟫_𝕜‖| := by
  rw [frameQuotientDist_mk]
  congr 1 with j
  exact sInf_norm_inner_sub_smul x y (Φ j)

theorem frameQuotientDist_eq_iSup_phaseModulus (Φ : ι → H) (p q : PhaseQuotient 𝕜 H) :
    frameQuotientDist Φ p q = ⨆ j : ι, |phaseModulus (Φ j) p - phaseModulus (Φ j) q| := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  exact frameQuotientDist_eq_iSup_abs_sub Φ x y

theorem frameQuotientDist_bddAbove {Φ : ι → H} {M : ℝ} (hM : ∀ i : ι, ‖Φ i‖ ≤ M)
    (p q : PhaseQuotient 𝕜 H) :
    BddAbove (Set.range fun j : ι ↦ |phaseModulus (Φ j) p - phaseModulus (Φ j) q|) := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  refine ⟨(‖x‖ + ‖y‖) * M, ?_⟩
  rintro _ ⟨j, rfl⟩
  calc |phaseModulus (Φ j) (phaseMk (𝕜 := 𝕜) x) - phaseModulus (Φ j) (phaseMk (𝕜 := 𝕜) y)|
      ≤ |phaseModulus (Φ j) (phaseMk (𝕜 := 𝕜) x)| +
          |phaseModulus (Φ j) (phaseMk (𝕜 := 𝕜) y)| :=
        abs_sub (phaseModulus (Φ j) (phaseMk (𝕜 := 𝕜) x))
          (phaseModulus (Φ j) (phaseMk (𝕜 := 𝕜) y))
    _ = ‖⟪x, Φ j⟫_𝕜‖ + ‖⟪y, Φ j⟫_𝕜‖ := by
        simp only [phaseModulus_mk, abs_of_nonneg (norm_nonneg _)]
    _ ≤ ‖x‖ * ‖Φ j‖ + ‖y‖ * ‖Φ j‖ := add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = (‖x‖ + ‖y‖) * ‖Φ j‖ := by ring
    _ ≤ (‖x‖ + ‖y‖) * M := mul_le_mul_of_nonneg_left (hM j) (by positivity)

theorem abs_phaseModulus_sub_le_frameQuotientDist {Φ : ι → H} {M : ℝ}
    (hM : ∀ i : ι, ‖Φ i‖ ≤ M) (p q : PhaseQuotient 𝕜 H) (j : ι) :
    |phaseModulus (Φ j) p - phaseModulus (Φ j) q| ≤ frameQuotientDist Φ p q := by
  rw [frameQuotientDist_eq_iSup_phaseModulus]
  exact le_ciSup (frameQuotientDist_bddAbove hM p q) j

theorem frameQuotientDist_nonneg (Φ : ι → H) (p q : PhaseQuotient 𝕜 H) :
    0 ≤ frameQuotientDist Φ p q := by
  rw [frameQuotientDist_eq_iSup_phaseModulus]
  exact Real.iSup_nonneg fun j ↦ abs_nonneg _

theorem frameQuotientDist_self (Φ : ι → H) (p : PhaseQuotient 𝕜 H) :
    frameQuotientDist Φ p p = 0 := by
  rw [frameQuotientDist_eq_iSup_phaseModulus]
  simp

theorem frameQuotientDist_comm (Φ : ι → H) (p q : PhaseQuotient 𝕜 H) :
    frameQuotientDist Φ p q = frameQuotientDist Φ q p := by
  rw [frameQuotientDist_eq_iSup_phaseModulus, frameQuotientDist_eq_iSup_phaseModulus]
  congr 1 with j
  exact abs_sub_comm _ _

theorem frameQuotientDist_triangle {Φ : ι → H} {M : ℝ} (hM : ∀ i : ι, ‖Φ i‖ ≤ M)
    (p q r : PhaseQuotient 𝕜 H) :
    frameQuotientDist Φ p r ≤ frameQuotientDist Φ p q + frameQuotientDist Φ q r := by
  rw [frameQuotientDist_eq_iSup_phaseModulus]
  refine Real.iSup_le (fun j ↦ ?_)
    (add_nonneg (frameQuotientDist_nonneg Φ p q) (frameQuotientDist_nonneg Φ q r))
  calc |phaseModulus (Φ j) p - phaseModulus (Φ j) r|
      ≤ |phaseModulus (Φ j) p - phaseModulus (Φ j) q| +
          |phaseModulus (Φ j) q - phaseModulus (Φ j) r| := abs_sub_le _ _ _
    _ ≤ frameQuotientDist Φ p q + frameQuotientDist Φ q r :=
        add_le_add (abs_phaseModulus_sub_le_frameQuotientDist hM p q j)
          (abs_phaseModulus_sub_le_frameQuotientDist hM q r j)

/-- Theorem 3.1, part 1: For any norm-bounded family $\Phi$ in $\mathcal{H}$,
$d_\Phi$ defines a pseudometric on $\hat{\mathcal{H}}$. -/
@[instance_reducible]
noncomputable def frameQuotientPseudoMetricSpace {Φ : ι → H} {M : ℝ}
    (hM : ∀ i : ι, ‖Φ i‖ ≤ M) : PseudoMetricSpace (PhaseQuotient 𝕜 H) where
  dist := frameQuotientDist Φ
  dist_self := frameQuotientDist_self Φ
  dist_comm := frameQuotientDist_comm Φ
  dist_triangle := frameQuotientDist_triangle hM

/-- Kernel characterization of $d_\Phi(\hat{x}, \hat{y}) = 0$: for a norm-bounded family $\Phi$,
$d_\Phi(\hat{x}, \hat{y}) = 0$ if and only if
$|\langle x, \phi_j \rangle| = |\langle y, \phi_j \rangle|$ for all $j \in I$. -/
theorem frameQuotientDist_eq_zero_iff {Φ : ι → H} {M : ℝ} (hM : ∀ i : ι, ‖Φ i‖ ≤ M)
    (p q : PhaseQuotient 𝕜 H) :
    frameQuotientDist Φ p q = 0 ↔ ∀ j : ι, phaseModulus (Φ j) p = phaseModulus (Φ j) q := by
  constructor
  · intro h0 j
    have hle := abs_phaseModulus_sub_le_frameQuotientDist hM p q j
    rw [h0] at hle
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
  · intro heq
    rw [frameQuotientDist_eq_iSup_phaseModulus]
    have hzero : (fun j : ι ↦ |phaseModulus (Φ j) p - phaseModulus (Φ j) q|) = fun _ ↦ 0 := by
      ext j
      simp [heq j]
    rw [hzero]
    exact Real.iSup_const_zero

/-- Theorem 3.1, part 2: For a norm-bounded family $\Phi$, $d_\Phi$
separates points of $\hat{\mathcal{H}}$ if and only if $\Phi$ does phase retrieval. -/
theorem doesPhaseRetrieval_iff_frameQuotientDist_eq_zero {Φ : ι → H} {M : ℝ}
    (hM : ∀ i : ι, ‖Φ i‖ ≤ M) :
    DoesPhaseRetrieval 𝕜 Φ ↔ ∀ p q : PhaseQuotient 𝕜 H, frameQuotientDist Φ p q = 0 → p = q := by
  rw [doesPhaseRetrieval_iff_phaseMk_eq]
  constructor
  · intro hPR p q h0
    revert h0
    refine Quotient.inductionOn₂ p q fun x y h0 ↦ ?_
    apply hPR
    exact (frameQuotientDist_eq_zero_iff hM (phaseMk x) (phaseMk y)).mp h0
  · intro hsep f g hfg
    apply hsep (phaseMk f) (phaseMk g)
    exact (frameQuotientDist_eq_zero_iff hM (phaseMk f) (phaseMk g)).mpr hfg

/-- Theorem 3.1, metric space instance: When $\Phi$ is norm-bounded and
does phase retrieval, $(\hat{\mathcal{H}}, d_\Phi)$ is a metric space. -/
@[instance_reducible]
noncomputable def frameQuotientMetricSpace {Φ : ι → H} {M : ℝ}
    (hM : ∀ i : ι, ‖Φ i‖ ≤ M) (hPR : DoesPhaseRetrieval 𝕜 Φ) :
    MetricSpace (PhaseQuotient 𝕜 H) :=
  @MetricSpace.ofT0PseudoMetricSpace (PhaseQuotient 𝕜 H)
    (frameQuotientPseudoMetricSpace hM)
    (@T0Space.mk (PhaseQuotient 𝕜 H)
      (frameQuotientPseudoMetricSpace hM).toUniformSpace.toTopologicalSpace
      (fun p q h0 ↦ by
        have hdist0 : frameQuotientDist Φ p q = 0 :=
          (@Metric.inseparable_iff (PhaseQuotient 𝕜 H)
            (frameQuotientPseudoMetricSpace hM)).mp h0
        exact (doesPhaseRetrieval_iff_frameQuotientDist_eq_zero hM).mp hPR p q hdist0))

/-- Inequality : If $\Phi$ is a Bessel sequence with upper bound $B$, then
$d_\Phi(\hat{x}, \hat{y}) \le \sqrt{B}\, D(\hat{x}, \hat{y})$. -/
theorem frameQuotientDist_le_sqrt_mul_buresWassersteinDist {Φ : ι → H} {B : ℝ}
    (hB : IsBesselSequence 𝕜 Φ B) (p q : PhaseQuotient 𝕜 H) :
    frameQuotientDist Φ p q ≤ Real.sqrt B * buresWassersteinDist p q := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk y) ≤
    Real.sqrt B * buresWassersteinDist (phaseMk x) (phaseMk y)
  obtain ⟨c₀, hc₀⟩ := exists_unitScalar_norm_sub_eq_buresWassersteinDist (𝕜 := 𝕜) x y
  rw [frameQuotientDist_eq_iSup_abs_sub]
  refine Real.iSup_le (fun j ↦ ?_)
    (mul_nonneg (Real.sqrt_nonneg _) (buresWassersteinDist_nonneg _ _))
  have habs : |‖⟪x, Φ j⟫_𝕜‖ - ‖⟪y, Φ j⟫_𝕜‖| ≤ ‖⟪x - (c₀ : 𝕜) • y, Φ j⟫_𝕜‖ := by
    rw [inner_sub_left, inner_smul_left]
    calc |‖⟪x, Φ j⟫_𝕜‖ - ‖⟪y, Φ j⟫_𝕜‖|
        = |‖⟪x, Φ j⟫_𝕜‖ - ‖starRingEnd 𝕜 (c₀ : 𝕜) * ⟪y, Φ j⟫_𝕜‖| := by
          rw [norm_mul, RCLike.norm_conj, unitScalar_norm, one_mul]
      _ ≤ ‖⟪x, Φ j⟫_𝕜 - starRingEnd 𝕜 (c₀ : 𝕜) * ⟪y, Φ j⟫_𝕜‖ := abs_norm_sub_norm_le _ _
  have hterm : ‖⟪x - (c₀ : 𝕜) • y, Φ j⟫_𝕜‖ ≤ Real.sqrt B * ‖x - (c₀ : 𝕜) • y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hB.1]
    obtain ⟨hsum, hle⟩ := hB.2 (x - (c₀ : 𝕜) • y)
    exact (hsum.le_tsum j (fun _ _ ↦ sq_nonneg _)).trans hle
  exact habs.trans (hterm.trans (by rw [hc₀]))

end FrameQuotientDist

/-! ### Uniform phase-aligned distance $\mathfrak{D}$ on $\hat{\mathcal{H}}$ -/

section UniformFrameQuotientDist

variable {𝕜 : Type*} {H : Type*} {ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

theorem iSup_inner_sub_unitScalar_range_eq {x₁ x₂ y₁ y₂ : H}
    (hx : phaseSetoid 𝕜 H x₁ x₂) (hy : phaseSetoid 𝕜 H y₁ y₂) (Φ : ι → H) :
    (Set.range fun c : UnitScalar 𝕜 ↦ ⨆ j : ι, ‖⟪x₁ - (c : 𝕜) • y₁, Φ j⟫_𝕜‖) =
      (Set.range fun c : UnitScalar 𝕜 ↦ ⨆ j : ι, ‖⟪x₂ - (c : 𝕜) • y₂, Φ j⟫_𝕜‖) := by
  rcases hx with ⟨c₁, rfl⟩
  rcases hy with ⟨c₂, rfl⟩
  ext r
  simp only [Set.mem_range, unitScalar_smul_def]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c₁⁻¹ * c * c₂, ?_⟩
    congr 1 with j
    rw [unitScalar_smul_sub_smul_fwd, inner_smul_left, norm_mul, RCLike.norm_conj,
      unitScalar_norm, one_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨c₁ * c * c₂⁻¹, ?_⟩
    congr 1 with j
    rw [unitScalar_smul_sub_smul_bwd, inner_smul_left, norm_mul, RCLike.norm_conj,
      unitScalar_norm, one_mul]

/-- The uniform phase-aligned distance
$\mathfrak{D}(\hat{x}, \hat{y}) =
\min_{|\lambda| = 1} \sup_{j \in I} |\langle x - \lambda y, \phi_j \rangle|$
on $\hat{\mathcal{H}}$. -/
noncomputable def uniformFrameQuotientDist (Φ : ι → H) (p q : PhaseQuotient 𝕜 H) : ℝ :=
  Quotient.lift₂
    (fun x y : H ↦ sInf (Set.range fun c : UnitScalar 𝕜 ↦ ⨆ j : ι, ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖))
    (fun _ _ _ _ hx hy ↦ congrArg sInf (iSup_inner_sub_unitScalar_range_eq hx hy Φ))
    p q

theorem uniformFrameQuotientDist_mk (Φ : ι → H) (x y : H) :
    uniformFrameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk y) =
      sInf (Set.range fun c : UnitScalar 𝕜 ↦ ⨆ j : ι, ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖) := rfl

private theorem iSup_norm_inner_sub_bddAbove {Φ : ι → H} {M : ℝ} (hM : ∀ j : ι, ‖Φ j‖ ≤ M)
    (x y : H) (c : UnitScalar 𝕜) :
    BddAbove (Set.range fun j : ι ↦ ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖) := by
  refine ⟨(‖x‖ + ‖y‖) * M, ?_⟩
  rintro _ ⟨j, rfl⟩
  calc ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖
      ≤ ‖x - (c : 𝕜) • y‖ * ‖Φ j‖ := norm_inner_le_norm _ _
    _ ≤ (‖x‖ + ‖y‖) * M := by
        refine mul_le_mul ?_ (hM j) (norm_nonneg _) (by positivity)
        calc ‖x - (c : 𝕜) • y‖ ≤ ‖x‖ + ‖(c : 𝕜) • y‖ := norm_sub_le _ _
          _ = ‖x‖ + ‖y‖ := by rw [norm_smul, unitScalar_norm, one_mul]

private theorem range_iSup_norm_inner_sub_bddBelow (Φ : ι → H) (x y : H) :
    BddBelow (Set.range fun c : UnitScalar 𝕜 ↦ ⨆ j : ι, ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Lower semicontinuity of $c \mapsto \sup_{j \in I} |\langle x - c y, \phi_j \rangle|$ on the
compact unit sphere $\{c \in \mathbb{K} : |c| = 1\}$ ensures attainment of the minimum in
$\mathfrak{D}(\hat{x}, \hat{y})$. -/
theorem exists_unitScalar_eq_uniformFrameQuotientDist {Φ : ι → H} {M : ℝ}
    (hM : ∀ j : ι, ‖Φ j‖ ≤ M) (x y : H) :
    ∃ c₀ : UnitScalar 𝕜,
      (⨆ j : ι, ‖⟪x - (c₀ : 𝕜) • y, Φ j⟫_𝕜‖) =
        uniformFrameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk y) := by
  let g : UnitScalar 𝕜 → ℝ := fun c ↦ ⨆ j : ι, ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖
  have hlsc : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    by_cases hr : r < 0
    · have huniv : g ⁻¹' Set.Ioi r = Set.univ := by
        ext c
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        exact hr.trans_le (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
      rw [huniv]
      exact isOpen_univ
    · push Not at hr
      have hpre : g ⁻¹' Set.Ioi r =
          ⋃ j : ι, (fun c : UnitScalar 𝕜 ↦ ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖) ⁻¹' Set.Ioi r := by
        ext c
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_iUnion, g]
        constructor
        · intro hlt
          by_contra! hall
          exact not_le_of_gt hlt (Real.iSup_le hall hr)
        · rintro ⟨j, hj⟩
          exact hj.trans_le (le_ciSup (iSup_norm_inner_sub_bddAbove hM x y c) j)
      rw [hpre]
      refine isOpen_iUnion fun j ↦ isOpen_Ioi.preimage ?_
      have hcont_c : Continuous (fun c : UnitScalar 𝕜 ↦ (c : 𝕜)) := continuous_subtype_val
      have hcont_vec : Continuous (fun c : UnitScalar 𝕜 ↦ x - (c : 𝕜) • y) :=
        continuous_const.sub (hcont_c.smul continuous_const)
      exact (hcont_vec.inner continuous_const).norm
  obtain ⟨c₀, _, hc₀⟩ := LowerSemicontinuousOn.exists_isMinOn
    (Set.univ_nonempty (α := UnitScalar 𝕜)) isCompact_univ (hlsc.lowerSemicontinuousOn Set.univ)
  refine ⟨c₀, ?_⟩
  rw [uniformFrameQuotientDist_mk]
  apply le_antisymm
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨c, rfl⟩
    exact hc₀ (Set.mem_univ c)
  · exact csInf_le (range_iSup_norm_inner_sub_bddBelow Φ x y) ⟨c₀, rfl⟩

theorem frameQuotientDist_le_uniformFrameQuotientDist {Φ : ι → H} {M : ℝ}
    (hM : ∀ j : ι, ‖Φ j‖ ≤ M) (p q : PhaseQuotient 𝕜 H) :
    frameQuotientDist Φ p q ≤ uniformFrameQuotientDist Φ p q := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change frameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk y) ≤
    uniformFrameQuotientDist Φ (phaseMk x) (phaseMk y)
  obtain ⟨c₀, hc₀⟩ := exists_unitScalar_eq_uniformFrameQuotientDist (𝕜 := 𝕜) hM x y
  rw [frameQuotientDist_mk, ← hc₀]
  refine Real.iSup_le (fun j ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  have hle_j : (sInf (Set.range fun c : UnitScalar 𝕜 ↦ ‖⟪x - (c : 𝕜) • y, Φ j⟫_𝕜‖)) ≤
      ‖⟪x - (c₀ : 𝕜) • y, Φ j⟫_𝕜‖ :=
    csInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩ ⟨c₀, rfl⟩
  exact hle_j.trans (le_ciSup (iSup_norm_inner_sub_bddAbove hM x y c₀) j)

theorem uniformFrameQuotientDist_nonneg (Φ : ι → H) (p q : PhaseQuotient 𝕜 H) :
    0 ≤ uniformFrameQuotientDist Φ p q := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change 0 ≤ uniformFrameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk y)
  rw [uniformFrameQuotientDist_mk]
  exact Real.sInf_nonneg (by rintro _ ⟨c, rfl⟩; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _)

theorem uniformFrameQuotientDist_self (Φ : ι → H) (p : PhaseQuotient 𝕜 H) :
    uniformFrameQuotientDist Φ p p = 0 := by
  refine Quotient.inductionOn p fun x ↦ ?_
  change uniformFrameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk x) = 0
  apply le_antisymm _ (uniformFrameQuotientDist_nonneg Φ _ _)
  rw [uniformFrameQuotientDist_mk]
  refine (csInf_le (range_iSup_norm_inner_sub_bddBelow Φ x x) ⟨1, rfl⟩).trans ?_
  dsimp only
  have hzero : (fun j : ι ↦ ‖⟪x - ((1 : UnitScalar 𝕜) : 𝕜) • x, Φ j⟫_𝕜‖) = fun _ ↦ 0 := by
    ext j
    simp
  rw [hzero]
  exact le_of_eq Real.iSup_const_zero

theorem uniformFrameQuotientDist_comm (Φ : ι → H) (p q : PhaseQuotient 𝕜 H) :
    uniformFrameQuotientDist Φ p q = uniformFrameQuotientDist Φ q p := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change uniformFrameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk y) =
    uniformFrameQuotientDist Φ (phaseMk y) (phaseMk x)
  rw [uniformFrameQuotientDist_mk, uniformFrameQuotientDist_mk]
  congr 1
  ext r
  simp only [Set.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c⁻¹, ?_⟩
    congr 1 with j
    have hc : ‖(c : 𝕜)‖ = 1 := unitScalar_norm 𝕜 c
    have hvec : x - (c : 𝕜) • y = -((c : 𝕜) • (y - ((c⁻¹ : UnitScalar 𝕜) : 𝕜) • x)) := by
      rw [smul_sub, smul_smul, unitScalar_coe_inv,
        mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)), one_smul, neg_sub]
    rw [hvec, inner_neg_left, inner_smul_left, norm_neg, norm_mul, RCLike.norm_conj, hc, one_mul]
  · rintro ⟨c, rfl⟩
    refine ⟨c⁻¹, ?_⟩
    congr 1 with j
    have hc : ‖(c : 𝕜)‖ = 1 := unitScalar_norm 𝕜 c
    have hvec : y - (c : 𝕜) • x = -((c : 𝕜) • (x - ((c⁻¹ : UnitScalar 𝕜) : 𝕜) • y)) := by
      rw [smul_sub, smul_smul, unitScalar_coe_inv,
        mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)), one_smul, neg_sub]
    rw [hvec, inner_neg_left, inner_smul_left, norm_neg, norm_mul, RCLike.norm_conj, hc, one_mul]

theorem uniformFrameQuotientDist_triangle {Φ : ι → H} {M : ℝ} (hM : ∀ j : ι, ‖Φ j‖ ≤ M)
    (p q r : PhaseQuotient 𝕜 H) :
    uniformFrameQuotientDist Φ p r ≤
      uniformFrameQuotientDist Φ p q + uniformFrameQuotientDist Φ q r := by
  refine Quotient.inductionOn₃ p q r fun x y z ↦ ?_
  change uniformFrameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk z) ≤
    uniformFrameQuotientDist Φ (phaseMk x) (phaseMk y) +
      uniformFrameQuotientDist Φ (phaseMk y) (phaseMk z)
  obtain ⟨c₁, hc₁⟩ := exists_unitScalar_eq_uniformFrameQuotientDist (𝕜 := 𝕜) hM x y
  obtain ⟨c₂, hc₂⟩ := exists_unitScalar_eq_uniformFrameQuotientDist (𝕜 := 𝕜) hM y z
  rw [uniformFrameQuotientDist_mk, ← hc₁, ← hc₂]
  refine (csInf_le (range_iSup_norm_inner_sub_bddBelow Φ x z) ⟨c₁ * c₂, rfl⟩).trans ?_
  refine Real.iSup_le (fun j ↦ ?_)
    (add_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
  have hc₁_norm : ‖(c₁ : 𝕜)‖ = 1 := unitScalar_norm 𝕜 c₁
  calc ‖⟪x - ((c₁ * c₂ : UnitScalar 𝕜) : 𝕜) • z, Φ j⟫_𝕜‖
      = ‖⟪(x - (c₁ : 𝕜) • y) + (c₁ : 𝕜) • (y - (c₂ : 𝕜) • z), Φ j⟫_𝕜‖ := by
        congr 2
        rw [smul_sub, smul_smul, unitScalar_coe_mul]
        abel
    _ ≤ ‖⟪x - (c₁ : 𝕜) • y, Φ j⟫_𝕜‖ + ‖⟪(c₁ : 𝕜) • (y - (c₂ : 𝕜) • z), Φ j⟫_𝕜‖ := by
        rw [inner_add_left]
        exact norm_add_le _ _
    _ = ‖⟪x - (c₁ : 𝕜) • y, Φ j⟫_𝕜‖ + ‖⟪y - (c₂ : 𝕜) • z, Φ j⟫_𝕜‖ := by
        rw [inner_smul_left, norm_mul, RCLike.norm_conj, hc₁_norm, one_mul]
    _ ≤ (⨆ i : ι, ‖⟪x - (c₁ : 𝕜) • y, Φ i⟫_𝕜‖) +
          (⨆ i : ι, ‖⟪y - (c₂ : 𝕜) • z, Φ i⟫_𝕜‖) :=
        add_le_add (le_ciSup (iSup_norm_inner_sub_bddAbove hM x y c₁) j)
          (le_ciSup (iSup_norm_inner_sub_bddAbove hM y z c₂) j)

/-- Pseudometric space structure induced by $\mathfrak{D}$ on $\hat{\mathcal{H}}$. -/
@[instance_reducible]
noncomputable def uniformFrameQuotientPseudoMetricSpace {Φ : ι → H} {M : ℝ}
    (hM : ∀ j : ι, ‖Φ j‖ ≤ M) : PseudoMetricSpace (PhaseQuotient 𝕜 H) where
  dist := uniformFrameQuotientDist Φ
  dist_self := uniformFrameQuotientDist_self Φ
  dist_comm := uniformFrameQuotientDist_comm Φ
  dist_triangle := uniformFrameQuotientDist_triangle hM

/-- Metric space structure induced by $\mathfrak{D}$ when $\Phi$ is norm-bounded and does phase
retrieval. -/
@[instance_reducible]
noncomputable def uniformFrameQuotientMetricSpace {Φ : ι → H} {M : ℝ}
    (hM : ∀ j : ι, ‖Φ j‖ ≤ M) (hPR : DoesPhaseRetrieval 𝕜 Φ) :
    MetricSpace (PhaseQuotient 𝕜 H) :=
  @MetricSpace.ofT0PseudoMetricSpace (PhaseQuotient 𝕜 H)
    (uniformFrameQuotientPseudoMetricSpace hM)
    (@T0Space.mk (PhaseQuotient 𝕜 H)
      (uniformFrameQuotientPseudoMetricSpace hM).toUniformSpace.toTopologicalSpace
      (fun p q h0 ↦ by
        have hdist0 : uniformFrameQuotientDist Φ p q = 0 :=
          (@Metric.inseparable_iff (PhaseQuotient 𝕜 H)
            (uniformFrameQuotientPseudoMetricSpace hM)).mp h0
        have hd0 : frameQuotientDist Φ p q = 0 :=
          le_antisymm (hdist0 ▸ frameQuotientDist_le_uniformFrameQuotientDist hM p q)
            (frameQuotientDist_nonneg Φ p q)
        exact (doesPhaseRetrieval_iff_frameQuotientDist_eq_zero hM).mp hPR p q hd0))

/-- Upper comparison $\mathfrak{D}(\hat{x}, \hat{y}) \le \sqrt{B}\,D(\hat{x}, \hat{y})$ for a
Bessel sequence $\Phi$ with upper bound $B$. -/
theorem uniformFrameQuotientDist_le_sqrt_mul_buresWassersteinDist {Φ : ι → H} {B : ℝ}
    (hB : IsBesselSequence 𝕜 Φ B) (p q : PhaseQuotient 𝕜 H) :
    uniformFrameQuotientDist Φ p q ≤ Real.sqrt B * buresWassersteinDist p q := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change uniformFrameQuotientDist Φ (phaseMk (𝕜 := 𝕜) x) (phaseMk y) ≤
    Real.sqrt B * buresWassersteinDist (phaseMk x) (phaseMk y)
  obtain ⟨c₀, hc₀⟩ := exists_unitScalar_norm_sub_eq_buresWassersteinDist (𝕜 := 𝕜) x y
  rw [uniformFrameQuotientDist_mk]
  refine (csInf_le (range_iSup_norm_inner_sub_bddBelow Φ x y) ⟨c₀, rfl⟩).trans ?_
  refine Real.iSup_le (fun j ↦ ?_)
    (mul_nonneg (Real.sqrt_nonneg _) (by rw [← hc₀]; exact norm_nonneg _))
  have hterm : ‖⟪x - (c₀ : 𝕜) • y, Φ j⟫_𝕜‖ ≤ Real.sqrt B * ‖x - (c₀ : 𝕜) • y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hB.1]
    obtain ⟨hsum, hle⟩ := hB.2 (x - (c₀ : 𝕜) • y)
    exact (hsum.le_tsum j (fun _ _ ↦ sq_nonneg _)).trans hle
  exact hterm.trans (by rw [hc₀])

/-- Finite-dimensional lower comparison $D(\hat{x}, \hat{y}) \le \sqrt{m / A}\,
\mathfrak{D}(\hat{x}, \hat{y})$ for a frame $\Phi = \{\phi_i\}_{i \in I_m}$ with lower bound
$A > 0$. -/
theorem buresWassersteinDist_le_sqrt_div_mul_uniformFrameQuotientDist {m : ℕ}
    {Φ : Fin m → H} {A B : ℝ} (hframe : IsFrame 𝕜 Φ A B) (p q : PhaseQuotient 𝕜 H) :
    buresWassersteinDist p q ≤ Real.sqrt ((m : ℝ) / A) * uniformFrameQuotientDist Φ p q := by
  refine Quotient.inductionOn₂ p q fun x y ↦ ?_
  change buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y) ≤
    Real.sqrt ((m : ℝ) / A) * uniformFrameQuotientDist Φ (phaseMk x) (phaseMk y)
  obtain ⟨M, _, hM⟩ := hframe.toIsBesselSequence.exists_norm_le
  obtain ⟨c₀, hc₀⟩ := exists_unitScalar_eq_uniformFrameQuotientDist (𝕜 := 𝕜) hM x y
  let v : H := x - (c₀ : 𝕜) • y
  have hD : buresWassersteinDist (phaseMk (𝕜 := 𝕜) x) (phaseMk y) ≤ ‖v‖ := by
    rw [buresWassersteinDist_mk]
    exact csInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩ ⟨c₀, rfl⟩
  have hA_pos : 0 < A := hframe.pos_lower
  have hdiv_nonneg : 0 ≤ (m : ℝ) / A := div_nonneg (Nat.cast_nonneg m) hA_pos.le
  have hframe_v : A * ‖v‖ ^ 2 ≤ ∑ j : Fin m, ‖⟪v, Φ j⟫_𝕜‖ ^ 2 := by
    simpa [tsum_fintype] using (hframe.2.2 v).2.1
  have hsum_le : ∑ j : Fin m, ‖⟪v, Φ j⟫_𝕜‖ ^ 2 ≤
      (m : ℝ) * (⨆ j : Fin m, ‖⟪v, Φ j⟫_𝕜‖) ^ 2 := by
    calc ∑ j : Fin m, ‖⟪v, Φ j⟫_𝕜‖ ^ 2
        ≤ ∑ _j : Fin m, (⨆ i : Fin m, ‖⟪v, Φ i⟫_𝕜‖) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact sq_le_sq.mpr (by
            rw [abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)]
            exact le_ciSup (iSup_norm_inner_sub_bddAbove hM x y c₀) j)
      _ = (m : ℝ) * (⨆ i : Fin m, ‖⟪v, Φ i⟫_𝕜‖) ^ 2 := by simp
  have hv_sq : ‖v‖ ^ 2 ≤ ((m : ℝ) / A) * (⨆ i : Fin m, ‖⟪v, Φ i⟫_𝕜‖) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hA_pos]
    linarith
  have hv_le : ‖v‖ ≤ Real.sqrt ((m : ℝ) / A) * (⨆ i : Fin m, ‖⟪v, Φ i⟫_𝕜‖) := by
    apply le_of_sq_le_sq _
      (mul_nonneg (Real.sqrt_nonneg _) (Real.iSup_nonneg fun _ ↦ norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt hdiv_nonneg]
    exact hv_sq
  exact hD.trans (hv_le.trans (by dsimp only [v]; rw [hc₀]))

end UniformFrameQuotientDist

end Papers.arxiv_2408_05317
