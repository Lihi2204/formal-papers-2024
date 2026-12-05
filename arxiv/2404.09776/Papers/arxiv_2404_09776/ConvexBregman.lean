module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hong Dai, Kangkang Deng, Hui Zhang, "A
   cut-and-project perspective for linearized Bregman iterations", arXiv:2404.09776,
   https://arxiv.org/abs/2404.09776, DOI: https://doi.org/10.1093/imanum/drag022. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanMirror.SubgradBregman
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Convex Analysis and Subgradient Bregman Distance Tools

Section 2 foundations for `arXiv:2404.09776`: canonical convex / strongly convex / strictly
convex functions, subdifferentials, Fenchel conjugates, $L$-gradient-Lipschitz continuity,
conjugate smoothness and reciprocity (`Lemma \ref{scLip}`), subgradient Bregman distances
(`Definition \ref{Breg}`), the three Bregman distance identities/bounds (`Lemma \ref{lemBreg}`),
and Bregman projections with the generalized projection theorem (`Definition \ref{DefofBreg}`,
`Lemma \ref{gptlemm}`).

All declarations live strictly in `namespace Papers.arxiv_2404_09776` on canonical shared
`Mathlib`, `TauCeti`, and `PaperLib` carriers, using only standard Lean axioms.

## Main declarations

- Canonical abbreviations: `bregmanSubdiff`, `fenchelConj`, `bregmanDist`, `IsGradientLipschitz`,
  `IsBregmanProj`, `AdmissibleSubgrad`.
- `Lemma \ref{scLip}`: `inGamma0_coe_of_strongConvexOn`,
  `isPConvexWith_coe_of_strongConvexOn`, `hasBregmanPGrowth_coe_of_strongConvexOn`,
  `isGradientLipschitz_fenchelConj_of_strongConvexOn`,
  `fenchelYoung_tfae_of_strongConvexOn`.
- `Lemma \ref{lemBreg}`: `bregmanDist_three_point`, `bregmanDist_eq_dual`,
  `bregmanDist_ge_half_mul_norm_sq`, `bregmanDist_nonneg_of_mem_subdiff`,
  `bregmanDist_eq_zero_iff_of_strongConvexOn`.
- `Definition \ref{DefofBreg}` & `Lemma \ref{gptlemm}`:
  `existsUnique_bregmanProj`, `bregmanProj`, `bregmanProj_mem`,
  `bregmanProj_isMinOn`, `eq_bregmanProj_iff`,
  `isBregmanProj_iff_exists_variational`, `isBregmanProj_iff_exists_bregman_descent`.

## Source correspondence

- `N-LBreI.tex`, Section 2:
  - Definition `\label{sc0,SC1}` (L180–193): `ConvexOn`, `StrongConvexOn`, `StrictConvexOn`
  - Subdifferential & `\eqref{sc01}` (L195–205): `bregmanSubdiff`,
    `strongConvexOn_add_inner_add_half_le_of_mem_subdiff`
  - Fenchel conjugate (L208–211): `fenchelConj`
  - Gradient-Lipschitz `\label{Lip}` (L214–219): `IsGradientLipschitz`
  - `Lemma \label{scLip}` (L223–230): `isGradientLipschitz_fenchelConj_of_strongConvexOn`,
    `fenchelYoung_tfae_of_strongConvexOn`
  - Definition `\label{Breg}` (L235–240): `bregmanDist`
  - `Lemma \label{lemBreg}` (`\label{Bregdis1,Bregdis2,Bregdis3}`, L242–267):
    `bregmanDist_three_point`, `bregmanDist_eq_dual`, `bregmanDist_ge_half_mul_norm_sq`
  - `Definition \label{DefofBreg}` (`\label{BregP}`, L270–275): `IsBregmanProj`,
    `existsUnique_bregmanProj`, `bregmanProj`
  - `Lemma \label{gptlemm}` (`\label{GPT1,GPT2}`, L277–286):
    `isBregmanProj_iff_exists_variational`, `isBregmanProj_iff_exists_bregman_descent`.

## Formalization Notes

None for Section 2.
-/

public section

open Filter Set Topology
open Optimization (hilbertSubdiff mem_hilbertSubdiff_iff subgradBregmanDiv
  subgradBregmanDiv_def subgradBregmanDiv_three_point
  subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff)
open PaperLib.Optimization (legendreConj legendreConj_def subgradBregman
  subgradBregman_def IsPConvexWith HasBregmanPGrowth isPConvexWith_iff_forall_Icc)
open TauCeti (HasLipschitzGrad hasLipschitzGrad_iff fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsCoercive)
open scoped InnerProductSpace

namespace Papers.arxiv_2404_09776

section BasicDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subdifferential $\partial \omega(u)$ on a real inner product space, backed by
`Optimization.hilbertSubdiff`. -/
@[expose] noncomputable def bregmanSubdiff (ω : E → ℝ) (u : E) : Set E :=
  hilbertSubdiff ω u

/-- Definitional unfolding of `bregmanSubdiff`. -/
theorem bregmanSubdiff_def (ω : E → ℝ) (u : E) :
    bregmanSubdiff ω u = hilbertSubdiff ω u := rfl

/-- Membership characterization for `bregmanSubdiff`. -/
@[simp, grind =]
theorem mem_bregmanSubdiff_iff {ω : E → ℝ} {u uStar : E} :
    uStar ∈ bregmanSubdiff ω u ↔ ∀ v : E, ω u + ⟪uStar, v - u⟫_ℝ ≤ ω v :=
  mem_hilbertSubdiff_iff

/-- Equivalence between `bregmanSubdiff` and `TauCeti.subdifferential` on the lifted functional
`fun z ↦ (ω z : EReal)`. -/
theorem mem_bregmanSubdiff_iff_mem_subdifferential_coe {ω : E → ℝ} {u uStar : E} :
    uStar ∈ bregmanSubdiff ω u ↔
      uStar ∈ subdifferential (innerₗ E) (fun z ↦ (ω z : EReal)) u :=
  Iff.rfl

/-- Real-valued Fenchel conjugate $\omega^*(u^*) = \sup_{v} \{\langle u^*, v \rangle - \omega(v)\}$
backed by `Optimization.legendreConj`. -/
@[expose] noncomputable def fenchelConj (ω : E → ℝ) (uStar : E) : ℝ :=
  legendreConj (fun z ↦ (ω z : EReal)) uStar

/-- Definitional unfolding of `fenchelConj`. -/
theorem fenchelConj_def (ω : E → ℝ) (uStar : E) :
    fenchelConj ω uStar = legendreConj (fun z ↦ (ω z : EReal)) uStar := rfl

/-- Evaluation of `fenchelConj` via `TauCeti.fenchelConjugate`. -/
@[simp, grind =]
theorem fenchelConj_apply (ω : E → ℝ) (uStar : E) :
    fenchelConj ω uStar = (fenchelConjugate (innerₗ E) (fun z ↦ (ω z : EReal)) uStar).toReal :=
  rfl

/-- First-order strong convexity inequality `\eqref{sc01}` in terms of `bregmanSubdiff`:
$\omega(u) \ge \omega(v) + \langle v^*, u - v \rangle + \frac{\mu}{2}\|u - v\|^2$
for $v^* \in \partial \omega(v)$. -/
theorem strongConvexOn_add_inner_add_half_le_of_mem_subdiff {μ : ℝ} {ω : E → ℝ}
    (hω : StrongConvexOn Set.univ μ ω) {u v vStar : E} (hv : vStar ∈ bregmanSubdiff ω v) :
    ω v + ⟪vStar, u - v⟫_ℝ + μ / 2 * ‖u - v‖ ^ 2 ≤ ω u := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ω v + ⟪vStar, u - v⟫_ℝ + (1 - t) * (μ / 2 * ‖u - v‖ ^ 2) ≤ ω u := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hω.2 (mem_univ v) (mem_univ u) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    have hsub := mem_bregmanSubdiff_iff.mp hv ((1 - t) • v + t • u)
    have hdiff : (1 - t) • v + t • u - v = t • (u - v) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hdiff, real_inner_smul_right] at hsub
    simp only [smul_eq_mul, norm_sub_rev v u] at hconv
    have hmul : t * (ω v + ⟪vStar, u - v⟫_ℝ + (1 - t) * (μ / 2 * ‖u - v‖ ^ 2)) ≤ t * ω u := by
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ ω v + ⟪vStar, u - v⟫_ℝ + (1 - t) * (μ / 2 * ‖u - v‖ ^ 2))
      (𝓝[>] 0) (𝓝 (ω v + ⟪vStar, u - v⟫_ℝ + (1 - 0) * (μ / 2 * ‖u - v‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim hev

/-- Subgradient Bregman distance `D_ω^{v^*}(u, v) = ω(u) - ω(v) - ⟪v^*, u - v⟫`, backed by
`Optimization.subgradBregmanDiv`. -/
@[expose] noncomputable def bregmanDist (ω : E → ℝ) (vStar u v : E) : ℝ :=
  subgradBregmanDiv ω vStar u v

/-- Definitional unfolding of `bregmanDist`. -/
theorem bregmanDist_def (ω : E → ℝ) (vStar u v : E) :
    bregmanDist ω vStar u v = subgradBregmanDiv ω vStar u v := rfl

/-- Evaluation formula for `bregmanDist`. -/
@[simp, grind =]
theorem bregmanDist_apply (ω : E → ℝ) (vStar u v : E) :
    bregmanDist ω vStar u v = ω u - ω v - ⟪vStar, u - v⟫_ℝ := rfl

/-- Diagonal vanishing of `bregmanDist`. -/
theorem bregmanDist_self (ω : E → ℝ) (vStar u : E) : bregmanDist ω vStar u u = 0 := by
  simp [bregmanDist_apply]

/-- Equality between `bregmanDist ω` and `Optimization.subgradBregman` on the lifted potential
`fun z ↦ (ω z : EReal)`. -/
theorem bregmanDist_eq_subgradBregman (ω : E → ℝ) (vStar u v : E) :
    bregmanDist ω vStar u v = subgradBregman (fun z ↦ (ω z : EReal)) vStar u v := by
  simp [bregmanDist_apply, subgradBregman_def]

section CompleteGrad

variable [CompleteSpace E]

/-- A function `f : E → ℝ` is gradient-Lipschitz-continuous with modulus `L > 0` if `f` is
continuously differentiable (`ContDiff ℝ 1 f`) and its gradient satisfies
`‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖` for all `u, v`. -/
@[expose] def IsGradientLipschitz (L : ℝ) (f : E → ℝ) : Prop :=
  0 < L ∧ HasLipschitzGrad L f (gradient f)

/-- Definitional unfolding of `IsGradientLipschitz`. -/
theorem isGradientLipschitz_def (L : ℝ) (f : E → ℝ) :
    IsGradientLipschitz L f = (0 < L ∧ HasLipschitzGrad L f (gradient f)) := rfl

/-- Characterization of `IsGradientLipschitz`. -/
@[simp, grind =]
theorem isGradientLipschitz_iff {L : ℝ} {f : E → ℝ} :
    IsGradientLipschitz L f ↔ 0 < L ∧ HasLipschitzGrad L f (gradient f) := Iff.rfl

/-- Positivity of the Lipschitz constant from `IsGradientLipschitz`. -/
theorem IsGradientLipschitz.pos {L : ℝ} {f : E → ℝ} (h : IsGradientLipschitz L f) : 0 < L :=
  h.1

/-- Underlying `TauCeti.HasLipschitzGrad` from `IsGradientLipschitz`. -/
theorem IsGradientLipschitz.hasLipschitzGrad {L : ℝ} {f : E → ℝ}
    (h : IsGradientLipschitz L f) : HasLipschitzGrad L f (gradient f) :=
  h.2

/-- Continuous differentiability (`ContDiff ℝ 1`) implied by `IsGradientLipschitz`
(requiring completeness of `E` so `gradient` represents the Fréchet derivative). -/
theorem IsGradientLipschitz.contDiff {L : ℝ} {f : E → ℝ}
    (h : IsGradientLipschitz L f) : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (h.2.hasFDerivAt x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ f = fun x ↦ innerSL ℝ (gradient f x) :=
    funext fun x ↦ (h.2.hasFDerivAt x).fderiv
  rw [hfderiv]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp h.2.continuous_grad

/-- Any globally differentiable function with `L`-Lipschitz gradient (`0 < L`) satisfies
`IsGradientLipschitz L f`. -/
theorem isGradientLipschitz_of_differentiable {L : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hd : Differentiable ℝ f)
    (hlip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ L * ‖u - v‖) :
    IsGradientLipschitz L f :=
  ⟨hL, hL.le, fun x ↦ (hd x).hasGradientAt.hasFDerivAt, hlip⟩

/-- At any point where `f` is Fréchet differentiable, the subdifferential of convex `f` is
`{∇f(u)}`. -/
theorem bregmanSubdiff_eq_singleton_gradient {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {u : E} (hd : DifferentiableAt ℝ f u) :
    bregmanSubdiff f u = {gradient f u} := by
  ext v
  rw [mem_bregmanSubdiff_iff_mem_subdifferential_coe, mem_singleton_iff]
  exact TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf
    hd.hasGradientAt.hasFDerivAt

/-- Converse of `\eqref{sc01}`: if `ω` is differentiable and `∇ω` satisfies the quadratic
tangent lower bound `\eqref{sc01}`, then `ω` is `μ`-strongly convex. -/
theorem strongConvexOn_of_forall_add_inner_add_half_le {μ : ℝ} {ω : E → ℝ}
    (hd : Differentiable ℝ ω)
    (hquad : ∀ u v : E, ω v + ⟪gradient ω v, u - v⟫_ℝ + μ / 2 * ‖u - v‖ ^ 2 ≤ ω u) :
    StrongConvexOn Set.univ μ ω := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hd x).hasGradientAt.hasFDerivAt.hasFDerivWithinAt)]
  intro x _ y _
  simpa only [InnerProductSpace.toDual_apply_apply] using hquad x y

end CompleteGrad

end BasicDefs

/-! ### Lemma `scLip`: Conjugate Smoothness and Fenchel–Young Reciprocity -/

section ConjugateDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any `μ`-strongly convex real function `ω : E → ℝ` (`0 < μ`) satisfies `IsPConvexWith (μ / 2) 2`
for its extended-real lift. -/
theorem isPConvexWith_coe_of_strongConvexOn {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) :
    IsPConvexWith (μ / 2) 2 (fun z : E ↦ (ω z : EReal)) := by
  refine isPConvexWith_iff_forall_Icc.mpr ⟨by positivity, by norm_num, fun x xBar t ht ↦ ?_⟩
  have hseg := hω.2 (mem_univ x) (mem_univ xBar) ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at hseg
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hpow : ‖x - xBar‖ ^ (2 : ℝ) = ‖x - xBar‖ ^ (2 : ℕ) := Real.rpow_two _
  rw [hpow]
  linarith

/-- Any `μ`-strongly convex real function `ω : E → ℝ` (`0 < μ`) satisfies `HasBregmanPGrowth
(μ / 2) 2` for its extended-real lift. -/
theorem hasBregmanPGrowth_coe_of_strongConvexOn {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) :
    HasBregmanPGrowth (μ / 2) 2 (fun z : E ↦ (ω z : EReal)) :=
  (isPConvexWith_coe_of_strongConvexOn hμ hω).hasBregmanPGrowth

section FiniteDimConjugate

variable [FiniteDimensional ℝ E]

/-- Any `μ`-strongly convex real function `ω : E → ℝ` (`0 < μ`) on a finite-dimensional real
inner product space lifts to a functional in `InGamma0`. -/
theorem inGamma0_coe_of_strongConvexOn {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) :
    InGamma0 (fun z : E ↦ (ω z : EReal)) := by
  have hconv : ConvexOn ℝ Set.univ ω := UniformConvexOn.convexOn hω (fun _ ↦ by positivity)
  have hcont : Continuous ω := continuousOn_univ.mp (hconv.continuousOn isOpen_univ)
  have hepi : Convex ℝ {p : E × ℝ | (ω p.1 : EReal) ≤ (p.2 : EReal)} := by
    convert TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv using 3 with p
    simp
  exact ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, hepi⟩

/-- Every `μ`-strongly convex real function `ω : E → ℝ` (`0 < μ`) has finite Fenchel conjugate
everywhere. -/
private lemma fenchelConjugate_coe_ne_top_of_strongConvexOn {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (uStar : E) :
    fenchelConjugate (innerₗ E) (fun z : E ↦ (ω z : EReal)) uStar ≠ ⊤ :=
  PaperLib.Optimization.fenchelConjugate_ne_top_of_hasBregmanPGrowth
    (inGamma0_coe_of_strongConvexOn hμ hω) (hasBregmanPGrowth_coe_of_strongConvexOn hμ hω) uStar

/-- **Lemma `scLip` (Part 1)**: if `ω : E → ℝ` is strongly convex with modulus `μ > 0`, then its
conjugate `fenchelConj ω` is gradient-Lipschitz-continuous with modulus `1 / μ`. -/
theorem isGradientLipschitz_fenchelConj_of_strongConvexOn {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) :
    IsGradientLipschitz (1 / μ) (fenchelConj ω) := by
  have hγ := inGamma0_coe_of_strongConvexOn hμ hω
  have hpg := hasBregmanPGrowth_coe_of_strongConvexOn hμ hω
  have hdiff : Differentiable ℝ (fenchelConj ω) :=
    PaperLib.Optimization.differentiable_legendreConj_of_hasBregmanPGrowth hγ hpg
  refine isGradientLipschitz_of_differentiable (one_div_pos.mpr hμ) hdiff fun u v ↦ ?_
  have hnorm := PaperLib.Optimization.norm_gradient_legendreConj_sub_le hγ hpg u v
  have hcoef : (‖u - v‖ / (2 * (μ / 2))) ^ (1 / ((2 : ℝ) - 1)) = (1 / μ) * ‖u - v‖ := by
    have hmul : 2 * (μ / 2) = μ := by ring
    have hexp : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
    rw [hmul, hexp, Real.rpow_one, div_eq_inv_mul, one_div]
  rwa [hcoef] at hnorm

/-- Fenchel conjugate `fenchelConj ω` is globally convex on `Set.univ` whenever `ω` is `μ`-strongly
convex (`0 < μ`). -/
theorem convexOn_fenchelConj_of_strongConvexOn {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) :
    ConvexOn ℝ Set.univ (fenchelConj ω) := by
  have hdom : {y : E | fenchelConjugate (innerₗ E) (fun z ↦ (ω z : EReal)) y ≠ ⊤} = Set.univ :=
    PaperLib.Optimization.effDom_fenchelConjugate_eq_univ_of_hasBregmanPGrowth
      (inGamma0_coe_of_strongConvexOn hμ hω) (hasBregmanPGrowth_coe_of_strongConvexOn hμ hω)
  have heq : fenchelConj ω =
      fun y ↦ (fenchelConjugate (innerₗ E) (fun z ↦ (ω z : EReal)) y).toReal :=
    funext (fenchelConj_apply ω)
  rw [heq, ← hdom]
  exact TauCeti.convexOn_toReal_fenchelConjugate_coe ω

/-- **Lemma `scLip` (Part 2)**: Fenchel–Young equality and subdifferential reciprocity for
`μ`-strongly convex `ω : E → ℝ` (`μ > 0`): `ω u + ω* u* = ⟪u, u*⟫`, `u* ∈ ∂ω(u)`,
`u ∈ ∂ω*(u*)`, and `u = ∇ω*(u*)` are all equivalent. -/
theorem fenchelYoung_tfae_of_strongConvexOn {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (u uStar : E) :
    List.TFAE [
      ω u + fenchelConj ω uStar = ⟪u, uStar⟫_ℝ,
      uStar ∈ bregmanSubdiff ω u,
      u ∈ bregmanSubdiff (fenchelConj ω) uStar,
      u = gradient (fenchelConj ω) uStar
    ] := by
  have hγ := inGamma0_coe_of_strongConvexOn hμ hω
  have hpg := hasBregmanPGrowth_coe_of_strongConvexOn hμ hω
  have hdiff : Differentiable ℝ (fenchelConj ω) :=
    PaperLib.Optimization.differentiable_legendreConj_of_hasBregmanPGrowth hγ hpg
  have hconv : ConvexOn ℝ Set.univ (fenchelConj ω) :=
    convexOn_fenchelConj_of_strongConvexOn hμ hω
  have h24 : uStar ∈ bregmanSubdiff ω u ↔ u = gradient (fenchelConj ω) uStar := by
    rw [mem_bregmanSubdiff_iff_mem_subdifferential_coe]
    exact (PaperLib.Optimization.eq_gradient_legendreConj_iff_mem_subdifferential hγ hpg).symm
  have h34 : u ∈ bregmanSubdiff (fenchelConj ω) uStar ↔ u = gradient (fenchelConj ω) uStar :=
    bregmanSubdiff_eq_singleton_gradient hconv (hdiff uStar) ▸ mem_singleton_iff
  have h12 : ω u + fenchelConj ω uStar = ⟪u, uStar⟫_ℝ ↔ uStar ∈ bregmanSubdiff ω u := by
    refine ⟨fun hfy ↦ ?_, fun hmem ↦ ?_⟩
    · rw [mem_bregmanSubdiff_iff]; intro v
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ E) (fun z ↦ (ω z : EReal)) v uStar
      have hne := fenchelConjugate_coe_ne_top_of_strongConvexOn hμ hω uStar
      have hnb := TauCeti.fenchelConjugate_ne_bot (innerₗ E)
        (f := fun z ↦ (ω z : EReal)) (x := v) (EReal.coe_ne_top (ω v)) uStar
      rw [← EReal.coe_toReal hne hnb, innerₗ_apply_apply, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hsub
      rw [fenchelConj_apply] at hfy
      rw [inner_sub_right]
      have h1 : ⟪v, uStar⟫_ℝ = ⟪uStar, v⟫_ℝ := real_inner_comm uStar v
      have h2 : ⟪u, uStar⟫_ℝ = ⟪uStar, u⟫_ℝ := real_inner_comm uStar u
      linarith
    · rw [fenchelConj_def, real_inner_comm]
      have h := PaperLib.Optimization.toReal_add_legendreConj_of_mem_subdifferential hmem
      simpa only [EReal.toReal_coe] using h
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 4 := h24
  tfae_have 3 ↔ 4 := h34
  tfae_finish

/-- Helper extracting `u = gradient (fenchelConj ω) uStar` from `uStar ∈ bregmanSubdiff ω u`. -/
theorem eq_gradient_fenchelConj_of_mem_bregmanSubdiff {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {u uStar : E} (hu : uStar ∈ bregmanSubdiff ω u) :
    u = gradient (fenchelConj ω) uStar :=
  ((fenchelYoung_tfae_of_strongConvexOn hμ hω u uStar).out 2 4).mp hu

/-- Helper extracting `uStar ∈ bregmanSubdiff ω (gradient (fenchelConj ω) uStar)`. -/
theorem mem_bregmanSubdiff_gradient_fenchelConj {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) (uStar : E) :
    uStar ∈ bregmanSubdiff ω (gradient (fenchelConj ω) uStar) :=
  ((fenchelYoung_tfae_of_strongConvexOn hμ hω (gradient (fenchelConj ω) uStar) uStar).out 4 2).mp
    rfl

end FiniteDimConjugate

end ConjugateDuality

/-! ### Lemma `lemBreg`: Bregman Distance Properties -/

section BregmanProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma `lemBreg`, identity `\eqref{Bregdis1}`** (three-point identity):
$D_\omega^{p^*}(u, p) - D_\omega^{q^*}(u, q) + D_\omega^{q^*}(p, q) =
\langle q^* - p^*, u - p \rangle$. -/
theorem bregmanDist_three_point (ω : E → ℝ) (pStar qStar u p q : E) :
    bregmanDist ω pStar u p - bregmanDist ω qStar u q + bregmanDist ω qStar p q =
      ⟪qStar - pStar, u - p⟫_ℝ := by
  have h := subgradBregmanDiv_three_point ω pStar qStar u p q
  rw [bregmanDist_def, bregmanDist_def, bregmanDist_def]
  linarith

/-- **Lemma `lemBreg`, bound `\eqref{Bregdis3}`**:
for $\mu$-strongly convex $\omega$ and $q^* \in \partial \omega(q)$,
$D_\omega^{q^*}(p, q) \ge \frac{\mu}{2}\|p - q\|^2$. -/
theorem bregmanDist_ge_half_mul_norm_sq {μ : ℝ} {ω : E → ℝ} (hω : StrongConvexOn Set.univ μ ω)
    {p q qStar : E} (hq : qStar ∈ bregmanSubdiff ω q) :
    μ / 2 * ‖p - q‖ ^ 2 ≤ bregmanDist ω qStar p q := by
  have hsc := strongConvexOn_add_inner_add_half_le_of_mem_subdiff hω hq (u := p)
  rw [bregmanDist_apply]; linarith

/-- Nonnegativity of `bregmanDist ω qStar p q` when `qStar ∈ bregmanSubdiff ω q`. -/
theorem bregmanDist_nonneg_of_mem_subdiff (ω : E → ℝ) {p q qStar : E}
    (hq : qStar ∈ bregmanSubdiff ω q) : 0 ≤ bregmanDist ω qStar p q :=
  subgradBregmanDiv_nonneg_of_mem_hilbertSubdiff hq

/-- Definiteness of `bregmanDist` for `μ`-strongly convex `ω` (`0 < μ`):
for $q^* \in \partial \omega(q)$, $D_\omega^{q^*}(p, q) = 0 \iff p = q$. -/
theorem bregmanDist_eq_zero_iff_of_strongConvexOn {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {p q qStar : E} (hq : qStar ∈ bregmanSubdiff ω q) :
    bregmanDist ω qStar p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun hpq ↦ by subst hpq; simp⟩
  have hge := bregmanDist_ge_half_mul_norm_sq hω hq (p := p)
  rw [h0] at hge
  have hsq : ‖p - q‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

section FiniteDimDual

variable [FiniteDimensional ℝ E]

/-- **Lemma `lemBreg`, identity `\eqref{Bregdis2}`** (conjugate Bregman symmetry):
for $\mu$-strongly convex $\omega$ ($\mu > 0$), $p^* \in \partial \omega(p)$, and
$q^* \in \partial \omega(q)$,
$D_\omega^{q^*}(p, q) = D_{\omega^*}^{p}(q^*, p^*)$. -/
theorem bregmanDist_eq_dual {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {p q pStar qStar : E}
    (hp : pStar ∈ bregmanSubdiff ω p) (hq : qStar ∈ bregmanSubdiff ω q) :
    bregmanDist ω qStar p q = bregmanDist (fenchelConj ω) p qStar pStar := by
  have hfyp : ω p + fenchelConj ω pStar = ⟪p, pStar⟫_ℝ :=
    ((fenchelYoung_tfae_of_strongConvexOn hμ hω p pStar).out 1 2).mpr hp
  have hfyq : ω q + fenchelConj ω qStar = ⟪q, qStar⟫_ℝ :=
    ((fenchelYoung_tfae_of_strongConvexOn hμ hω q qStar).out 1 2).mpr hq
  rw [bregmanDist_apply, bregmanDist_apply, inner_sub_right, inner_sub_right]
  have h1 : ⟪qStar, p⟫_ℝ = ⟪p, qStar⟫_ℝ := real_inner_comm p qStar
  have h2 : ⟪qStar, q⟫_ℝ = ⟪q, qStar⟫_ℝ := real_inner_comm q qStar
  linarith

end FiniteDimDual

end BregmanProperties

/-! ### Definition `DefofBreg` & Lemma `gptlemm`: Bregman Projection -/

section BregmanProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Predicate characterizing the Bregman projection `z` of `x` onto `C` with respect to `ω` and
`xStar`: `z ∈ C` and `D_ω^{xStar}(z, x) ≤ D_ω^{xStar}(y, x)` for all `y ∈ C`. -/
@[expose] def IsBregmanProj (ω : E → ℝ) (C : Set E) (x xStar z : E) : Prop :=
  z ∈ C ∧ IsMinOn (fun y ↦ bregmanDist ω xStar y x) C z

set_option linter.unusedSectionVars false in
/-- Definitional unfolding of `IsBregmanProj`. -/
theorem isBregmanProj_def (ω : E → ℝ) (C : Set E) (x xStar z : E) :
    IsBregmanProj ω C x xStar z =
      (z ∈ C ∧ IsMinOn (fun y ↦ bregmanDist ω xStar y x) C z) := rfl

set_option linter.unusedSectionVars false in
/-- Simp characterization of `IsBregmanProj`. -/
@[simp, grind =]
theorem isBregmanProj_iff {ω : E → ℝ} {C : Set E} {x xStar z : E} :
    IsBregmanProj ω C x xStar z ↔
      z ∈ C ∧ ∀ y ∈ C, bregmanDist ω xStar z x ≤ bregmanDist ω xStar y x := Iff.rfl

/-- Noncomputable Bregman projection $\Pi_C^{x^*}(x)$ of `x` onto `C` with respect to `ω` and
`xStar`, defined via `Classical.epsilon` on `IsBregmanProj ω C x xStar`. -/
@[expose] noncomputable def bregmanProj (ω : E → ℝ) (C : Set E) (x xStar : E) : E :=
  Classical.epsilon (IsBregmanProj ω C x xStar)

set_option linter.unusedSectionVars false in
/-- Definitional unfolding of `bregmanProj`. -/
theorem bregmanProj_def (ω : E → ℝ) (C : Set E) (x xStar : E) :
    bregmanProj ω C x xStar = Classical.epsilon (IsBregmanProj ω C x xStar) := rfl

/-- Predicate for an admissible subgradient `zStar ∈ ∂ω(z)` satisfying the variational inequality
`\eqref{GPT1}` for `C` at `(z, xStar)`. -/
@[expose] def AdmissibleSubgrad (ω : E → ℝ) (C : Set E) (xStar z zStar : E) : Prop :=
  zStar ∈ bregmanSubdiff ω z ∧ ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ

/-- Definitional unfolding of `AdmissibleSubgrad`. -/
theorem admissibleSubgrad_def (ω : E → ℝ) (C : Set E) (xStar z zStar : E) :
    AdmissibleSubgrad ω C xStar z zStar =
      (zStar ∈ bregmanSubdiff ω z ∧ ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ) := rfl

/-- Simp characterization of `AdmissibleSubgrad`. -/
@[simp, grind =]
theorem admissibleSubgrad_iff {ω : E → ℝ} {C : Set E} {xStar z zStar : E} :
    AdmissibleSubgrad ω C xStar z zStar ↔
      zStar ∈ bregmanSubdiff ω z ∧ ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ := Iff.rfl

/-- Equivalence between the variational inequality `\eqref{GPT1}` and the Bregman descent
inequality `\eqref{GPT2}` for fixed `z ∈ C`, `zStar ∈ ∂ω(z)`. -/
theorem admissibleSubgrad_iff_bregman_descent (ω : E → ℝ) (C : Set E) (x xStar z zStar : E) :
    (zStar ∈ bregmanSubdiff ω z ∧ ∀ y ∈ C, 0 ≤ ⟪zStar - xStar, y - z⟫_ℝ) ↔
      (zStar ∈ bregmanSubdiff ω z ∧
        ∀ y ∈ C, bregmanDist ω zStar y z ≤ bregmanDist ω xStar y x - bregmanDist ω xStar z x) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have h3 := bregmanDist_three_point ω zStar xStar y z x
  have hneg : ⟪zStar - xStar, y - z⟫_ℝ = -⟪xStar - zStar, y - z⟫_ℝ := by
    rw [show zStar - xStar = -(xStar - zStar) by abel, inner_neg_left]
  rw [hneg]
  constructor <;> intro h <;> linarith

section FiniteDimProj

variable [FiniteDimensional ℝ E]

/-- Auxiliary lemma: when `C` is closed and convex and `xStar ∈ ∂ω(x)`, the indicator-augmented
Bregman objective `y ↦ D_ω^{xStar}(y, x) + δ_C(y)` lies in `InGamma0` and is coercive, hence
attains a unique minimizer on `C`. -/
theorem existsUnique_bregmanProj {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ bregmanSubdiff ω x) :
    ∃! z : E, IsBregmanProj ω C x xStar z := by
  classical
  let φ : E → EReal := fun y ↦ if y ∈ C then (bregmanDist ω xStar y x : EReal) else ⊤
  have hconv0 : ConvexOn ℝ Set.univ ω := UniformConvexOn.convexOn hω (fun _ ↦ by positivity)
  have hconv_d : ConvexOn ℝ Set.univ (fun y ↦ bregmanDist ω xStar y x) := by
    simpa only [bregmanDist_def] using Optimization.convexOn_subgradBregmanDiv xStar x hconv0
  have hconv_dC : ConvexOn ℝ C (fun y ↦ bregmanDist ω xStar y x) :=
    hconv_d.subset (subset_univ C) hCconv
  have hcont_d : Continuous (fun y ↦ bregmanDist ω xStar y x) :=
    continuousOn_univ.mp (hconv_d.continuousOn isOpen_univ)
  have hne_bot : ∀ y : E, φ y ≠ ⊥ := fun y ↦ by
    by_cases hy : y ∈ C
    · have h : φ y = (bregmanDist ω xStar y x : EReal) :=
        ite_eq_left_iff.mpr fun hc ↦ absurd hy hc
      rw [h]; exact EReal.coe_ne_bot _
    · have h : φ y = ⊤ := ite_eq_right_iff.mpr fun hc ↦ absurd hc hy
      rw [h]; exact top_ne_bot
  obtain ⟨y₀, hy₀⟩ := hCne
  have hφ_mem {y : E} (hy : y ∈ C) : φ y = (bregmanDist ω xStar y x : EReal) :=
    ite_eq_left_iff.mpr fun h ↦ absurd hy h
  have hφ_nmem {y : E} (hy : y ∉ C) : φ y = ⊤ :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hy
  have hproper : VariationalAnalysis.IsProperPotential φ :=
    ⟨hne_bot, ⟨y₀, by rw [hφ_mem hy₀]; exact EReal.coe_ne_top _⟩⟩
  have hlsc : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    induction a with
    | top => convert isClosed_univ; ext y; simp
    | bot =>
      convert isClosed_empty
      ext y
      simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact hne_bot y
    | coe r =>
      have hpre : φ ⁻¹' Iic (r : EReal) = C ∩ {y : E | bregmanDist ω xStar y x ≤ r} := by
        ext y
        simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
        by_cases hy : y ∈ C
        · rw [hφ_mem hy, EReal.coe_le_coe_iff]
          exact ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩
        · rw [hφ_nmem hy]
          simp [hy]
      rw [hpre]
      exact hCcl.inter (isClosed_le hcont_d continuous_const)
  have hepi : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv_dC
  have hγ : InGamma0 φ := ⟨hproper, hlsc, hepi⟩
  have hcoer : IsCoercive φ := by
    rw [VariationalAnalysis.isCoercive_iff_forall_exists]
    intro M
    let r0 : ℝ := max (2 * M / μ) 0
    refine ⟨‖x‖ + Real.sqrt r0 + 1, fun y hy ↦ ?_⟩
    by_cases hyC : y ∈ C
    · have hge := bregmanDist_ge_half_mul_norm_sq hω hx (p := y)
      have htri : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
      have hsqrt_le : Real.sqrt r0 ≤ ‖y - x‖ := by
        have h1 : Real.sqrt r0 ≤ ‖y‖ - ‖x‖ := by linarith
        exact h1.trans htri
      have hsq : r0 ≤ ‖y - x‖ ^ 2 := by
        have h0 : 0 ≤ r0 := le_max_right _ _
        calc r0 = (Real.sqrt r0) ^ 2 := (Real.sq_sqrt h0).symm
          _ ≤ ‖y - x‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg r0]) hsqrt_le
      have hr : 2 * M / μ ≤ ‖y - x‖ ^ 2 := (le_max_left _ _).trans hsq
      have hM : M ≤ μ / 2 * ‖y - x‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hr hμ.le
        have hμne : μ ≠ 0 := hμ.ne'
        calc M = μ * (2 * M / μ) / 2 := by field_simp
          _ ≤ μ * ‖y - x‖ ^ 2 / 2 := div_le_div_of_nonneg_right hmul (by norm_num)
          _ = μ / 2 * ‖y - x‖ ^ 2 := by ring
      rw [hφ_mem hyC, EReal.coe_le_coe_iff]
      exact hM.trans hge
    · rw [hφ_nmem hyC]; exact le_top
  obtain ⟨z, hz_min⟩ := hγ.exists_isMinOn_of_isCoercive hcoer
  have hzC : z ∈ C := by
    by_contra hznot
    have hle := hz_min (mem_univ y₀)
    change φ z ≤ φ y₀ at hle
    rw [hφ_nmem hznot, hφ_mem hy₀] at hle
    exact (EReal.coe_ne_top _) (top_le_iff.mp hle)
  have hproj : IsBregmanProj ω C x xStar z := by
    refine ⟨hzC, fun y hyC ↦ ?_⟩
    have hle := hz_min (mem_univ y)
    change φ z ≤ φ y at hle
    rw [hφ_mem hzC, hφ_mem hyC, EReal.coe_le_coe_iff] at hle
    exact hle
  refine ⟨z, hproj, fun z' hz' ↦ ?_⟩
  have hsc : StrongConvexOn C μ (fun y ↦ bregmanDist ω xStar y x) := by
    refine ⟨hCconv, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have h := hω.2 (mem_univ u) (mem_univ v) ha hb hab
    simp only [smul_eq_mul, bregmanDist_apply] at h ⊢
    have hcomb : a • u + b • v - x = a • (u - x) + b • (v - x) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hcx : ω x = a * ω x + b * ω x := by rw [← add_mul, hab, one_mul]
    linarith
  exact (StrongConvexOn.eq_of_isMinOn hsc hμ hz'.1 hproj.1 hz'.2 hproj.2)

/-- The Bregman projection `bregmanProj ω C x xStar` satisfies `IsBregmanProj` whenever `ω` is
`μ`-strongly convex (`0 < μ`), `C` is nonempty closed convex, and `xStar ∈ ∂ω(x)`. -/
theorem bregmanProj_spec {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ bregmanSubdiff ω x) :
    IsBregmanProj ω C x xStar (bregmanProj ω C x xStar) := by
  obtain ⟨z, hz, _⟩ := existsUnique_bregmanProj hμ hω hCne hCcl hCconv hx
  exact Classical.epsilon_spec ⟨z, hz⟩

/-- Membership `bregmanProj ω C x xStar ∈ C`. -/
theorem bregmanProj_mem {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ bregmanSubdiff ω x) :
    bregmanProj ω C x xStar ∈ C :=
  (bregmanProj_spec hμ hω hCne hCcl hCconv hx).1

/-- Minimal-divergence property `\eqref{BregP}` of `bregmanProj ω C x xStar` on `C`. -/
theorem bregmanProj_isMinOn {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ bregmanSubdiff ω x) :
    IsMinOn (fun y ↦ bregmanDist ω xStar y x) C (bregmanProj ω C x xStar) :=
  (bregmanProj_spec hμ hω hCne hCcl hCconv hx).2

/-- Characterization of equality `z = bregmanProj ω C x xStar` via `IsBregmanProj`. -/
theorem eq_bregmanProj_iff {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x xStar z : E} (hx : xStar ∈ bregmanSubdiff ω x) :
    z = bregmanProj ω C x xStar ↔ IsBregmanProj ω C x xStar z := by
  refine ⟨fun h ↦ h ▸ bregmanProj_spec hμ hω hCne hCcl hCconv hx, fun hz ↦ ?_⟩
  obtain ⟨w, _, huniq⟩ := existsUnique_bregmanProj hμ hω hCne hCcl hCconv hx
  have hproj := bregmanProj_spec hμ hω hCne hCcl hCconv hx
  exact (huniq z hz).trans (huniq (bregmanProj ω C x xStar) hproj).symm

/-- **Lemma `gptlemm` (Part 1, `\eqref{GPT1}`)**: Generalized projection theorem characterizing the
Bregman projection by existence of an admissible subgradient satisfying
`⟨z* - x*, y - z⟩ ≥ 0` for all `y ∈ C`. -/
theorem isBregmanProj_iff_exists_variational {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCconv : Convex ℝ C)
    {x xStar z : E} (_hx : xStar ∈ bregmanSubdiff ω x) (hzC : z ∈ C) :
    IsBregmanProj ω C x xStar z ↔ ∃ zStar : E, AdmissibleSubgrad ω C xStar z zStar := by
  classical
  constructor
  · intro hz_proj
    let Φ : E → EReal := fun y ↦ (bregmanDist ω xStar y x : EReal)
    let ιC : E → EReal := fun y ↦ if y ∈ C then ((0 : ℝ) : EReal) else ⊤
    have hιC_mem {y : E} (hy : y ∈ C) : ιC y = ((0 : ℝ) : EReal) :=
      ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have hιC_nmem {y : E} (hy : y ∉ C) : ιC y = ⊤ :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hy
    have hconv0 : ConvexOn ℝ Set.univ ω := UniformConvexOn.convexOn hω (fun _ ↦ by positivity)
    have hconv_d : ConvexOn ℝ Set.univ (fun y ↦ bregmanDist ω xStar y x) := by
      simpa only [bregmanDist_def] using Optimization.convexOn_subgradBregmanDiv xStar x hconv0
    have hcont_d : Continuous (fun y ↦ bregmanDist ω xStar y x) :=
      continuousOn_univ.mp (hconv_d.continuousOn isOpen_univ)
    have hΦ_epi : Convex ℝ {p : E × ℝ | Φ p.1 ≤ (p.2 : EReal)} := by
      convert TauCeti.convexOn_iff_convex_epigraph_ite.mp hconv_d using 3 with p
      simp [Φ]
    have hιC_epi : Convex ℝ {p : E × ℝ | ιC p.1 ≤ (p.2 : EReal)} := by
      have h0 : ConvexOn ℝ C (fun _ : E ↦ (0 : ℝ)) := convexOn_const 0 hCconv
      simpa only [ιC] using TauCeti.convexOn_iff_convex_epigraph_ite.mp h0
    have hΦ_bot : ∀ y : E, Φ y ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
    have hιC_bot : ∀ y : E, ιC y ≠ ⊥ := fun y ↦ by
      by_cases hy : y ∈ C
      · rw [hιC_mem hy]; exact EReal.coe_ne_bot _
      · rw [hιC_nmem hy]; exact top_ne_bot
    have hqual : ∃ x₀ : E, ιC x₀ ≠ ⊤ ∧ Φ x₀ ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w : E in 𝓝 x₀, Φ w ≤ (M : EReal) := by
      refine ⟨z, by rw [hιC_mem hzC]; exact EReal.coe_ne_top _,
        EReal.coe_ne_top _, bregmanDist ω xStar z x + 1, ?_⟩
      filter_upwards [(hcont_d.continuousAt (x := z)).eventually
        (gt_mem_nhds (lt_add_one (bregmanDist ω xStar z x)))] with w hw
      exact EReal.coe_le_coe_iff.mpr hw.le
    have hsum_sub : (0 : E) ∈ subdifferential (innerₗ E) (ιC + Φ) z := by
      rw [TauCeti.mem_subdifferential_iff]
      have hsum_z : (ιC + Φ) z = (bregmanDist ω xStar z x : EReal) := by
        simp [Pi.add_apply, hιC_mem hzC, Φ]
      refine ⟨by rw [hsum_z]; exact EReal.coe_ne_bot _,
        by rw [hsum_z]; exact EReal.coe_ne_top _, fun y ↦ ?_⟩
      rw [hsum_z, innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, add_zero]
      by_cases hyC : y ∈ C
      · have hsum_y : (ιC + Φ) y = (bregmanDist ω xStar y x : EReal) := by
          simp [Pi.add_apply, hιC_mem hyC, Φ]
        rw [hsum_y, EReal.coe_le_coe_iff]
        exact hz_proj.2 hyC
      · rw [Pi.add_apply, hιC_nmem hyC, EReal.top_add_of_ne_bot (hΦ_bot y)]
        exact le_top
    have hadd_eq := TauCeti.subdifferential_innerₗ_add_eq hιC_epi hΦ_epi hιC_bot hΦ_bot hqual z
    rw [hadd_eq] at hsum_sub
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hξ_eq⟩ := hsum_sub
    have hξ₂_mem : ξ₂ + xStar ∈ bregmanSubdiff ω z := by
      rw [mem_bregmanSubdiff_iff]
      intro y
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hξ₂
        (EReal.coe_ne_top (bregmanDist ω xStar y x))
      simp only [Φ, EReal.toReal_coe, innerₗ_apply_apply, bregmanDist_apply] at hsub
      have hcomm : ⟪y - z, ξ₂⟫_ℝ = ⟪ξ₂, y - z⟫_ℝ := real_inner_comm ξ₂ (y - z)
      rw [inner_add_left]
      have hdiff : y - x - (z - x) = y - z := by abel
      linarith [show ⟪xStar, y - z⟫_ℝ = ⟪xStar, y - x⟫_ℝ - ⟪xStar, z - x⟫_ℝ by
        rw [← hdiff, inner_sub_right]]
    have hξ₁_le : ∀ y ∈ C, 0 ≤ ⟪-ξ₁, y - z⟫_ℝ := by
      intro y hyC
      have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hξ₁
        (by rw [hιC_mem hyC]; exact EReal.coe_ne_top _)
      simp only [hιC_mem hzC, hιC_mem hyC, EReal.toReal_coe, zero_add,
        innerₗ_apply_apply] at hsub
      have hcomm : ⟪y - z, ξ₁⟫_ℝ = ⟪ξ₁, y - z⟫_ℝ := real_inner_comm ξ₁ (y - z)
      rw [inner_neg_left]
      linarith
    refine ⟨ξ₂ + xStar, hξ₂_mem, fun y hyC ↦ ?_⟩
    have hsub_eq : ξ₂ + xStar - xStar = -ξ₁ := by
      dsimp only at hξ_eq
      rw [add_sub_cancel_right]
      exact eq_neg_of_add_eq_zero_right hξ_eq
    rw [hsub_eq]
    exact hξ₁_le y hyC
  · rintro ⟨zStar, hzStar, hvi⟩
    refine ⟨hzC, fun y hyC ↦ ?_⟩
    have h3 := bregmanDist_three_point ω zStar xStar y z x
    have hnonneg_yz : 0 ≤ bregmanDist ω zStar y z := bregmanDist_nonneg_of_mem_subdiff ω hzStar
    have hvi_y := hvi y hyC
    have hneg : ⟪xStar - zStar, y - z⟫_ℝ = -⟪zStar - xStar, y - z⟫_ℝ := by
      rw [show xStar - zStar = -(zStar - xStar) by abel, inner_neg_left]
    rw [hneg] at h3
    change bregmanDist ω xStar z x ≤ bregmanDist ω xStar y x
    linarith

/-- **Lemma `gptlemm` (Part 2, `\eqref{GPT2}`)**: Generalized projection theorem characterizing the
Bregman projection by existence of `z* ∈ ∂ω(z)` satisfying
`D_ω^{z*}(y, z) ≤ D_ω^{x*}(y, x) - D_ω^{x*}(z, x)` for all `y ∈ C`. -/
theorem isBregmanProj_iff_exists_bregman_descent {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCconv : Convex ℝ C)
    {x xStar z : E} (hx : xStar ∈ bregmanSubdiff ω x) (hzC : z ∈ C) :
    IsBregmanProj ω C x xStar z ↔
      ∃ zStar ∈ bregmanSubdiff ω z,
        ∀ y ∈ C, bregmanDist ω zStar y z ≤ bregmanDist ω xStar y x - bregmanDist ω xStar z x := by
  rw [isBregmanProj_iff_exists_variational hμ hω hCconv hx hzC]
  refine exists_congr fun zStar ↦ ?_
  rw [admissibleSubgrad_iff]
  exact admissibleSubgrad_iff_bregman_descent ω C x xStar z zStar

/-- Extracting an admissible subgradient `zStar` for `bregmanProj ω C x xStar` via `gptlemm`. -/
theorem exists_admissibleSubgrad_bregmanProj {μ : ℝ} {ω : E → ℝ} (hμ : 0 < μ)
    (hω : StrongConvexOn Set.univ μ ω) {C : Set E} (hCne : C.Nonempty) (hCcl : IsClosed C)
    (hCconv : Convex ℝ C) {x xStar : E} (hx : xStar ∈ bregmanSubdiff ω x) :
    ∃ zStar : E, AdmissibleSubgrad ω C xStar (bregmanProj ω C x xStar) zStar :=
  (isBregmanProj_iff_exists_variational hμ hω hCconv hx
    (bregmanProj_mem hμ hω hCne hCcl hCconv hx)).mp
    (bregmanProj_spec hμ hω hCne hCcl hCconv hx)

end FiniteDimProj

end BregmanProjection

end Papers.arxiv_2404_09776
