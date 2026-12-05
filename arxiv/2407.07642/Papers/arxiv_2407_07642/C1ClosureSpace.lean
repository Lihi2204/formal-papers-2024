module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Offen, "Machine learning of
   discrete field theories with guaranteed convergence and uncertainty quantification",
   arXiv:2407.07642, https://arxiv.org/abs/2407.07642. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, "Machine learning of discrete field theories with guaranteed convergence and
uncertainty quantification", arXiv:2407.07642, https://arxiv.org/abs/2407.07642.
Original paper copyright (c) 2024 Christian Offen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2407_07642/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import PaperLib.Analysis.NormedSpace.KadecKlee
import PaperLib.Analysis.NormedSpace.SuperReflexive
import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# The Space $\mathcal{C}^1(\overline{\Omega}, \mathbb{R})$ and Nested Minimum-Norm Convergence

This module constructs two analytic pillars underlying the convergence analysis for Gaussian
process identification of discrete Lagrangian densities:

1. **The Banach space $\mathcal{C}^1(\overline{\Omega}, \mathbb{R})$ (`C1ClosureSpace Ω`).**
   For a subset `Ω` of a real normed space `E`, elements of `C1ClosureSpace Ω` consist of a
   bounded continuous scalar function `val : (closure Ω) →ᵇ ℝ` together with a bounded continuous
   Fréchet derivative field `deriv : (closure Ω) →ᵇ StrongDual ℝ E` that differentiates the
   zero-extension `extendZeroOnClosure Ω val` at every point of `Ω`. Equipped with the norm
   `‖f‖ = max ‖f.val‖ ‖f.deriv‖` induced from the product of bounded continuous function spaces,
   `C1ClosureSpace Ω` is a real normed space, and is complete whenever `Ω` is open
   (`C1ClosureSpace.completeSpace_of_isOpen`, `completeSpace_c1ClosureSpace`), proved via
   uniform-limit interchange of Fréchet derivatives (`hasFDerivAt_of_tendstoUniformlyOn`). We
   provide the canonical constructor `C1ClosureSpace.ofContDiffOn` on open sets with compact
   closure, bounded linear evaluation and pullback operators of operator norm at most `1`, and the
   characterization of norm convergence as simultaneous uniform convergence of values and
   derivatives on `closure Ω`.

2. **Nested minimum-norm convergence in uniformly convex Banach spaces.**
   On any uniformly convex real Banach space `B`, `x ↦ ‖x‖ ^ 2` is strictly convex, every nonempty
   closed convex subset `A ⊆ B` admits a unique minimum-norm element `minNormElem A hne hcl hconv`,
   and for any antitone sequence `A : ℕ → Set B` of closed convex subsets intersecting in a
   nonempty closed convex set `A_inf = ⋂ j, A j`, the minimum-norm sequence `u j` has monotonically
   nondecreasing norms bounded by `‖u_inf‖`, converges weakly to `u_inf`, has norms converging to
   `‖u_inf‖`, and therefore converges strongly in `B` (`tendsto_minNormElem_of_antitone`), hence
   also along any continuous linear map `ι : B →L[ℝ] C`. In a real Hilbert space, for any
   consistent family of continuous linear constraints `Φ i u = y i`, `minNormElem` is uniquely
   characterized by membership in the affine constraint set together with orthogonality to the
   joint kernel.

## Main declarations

* `Papers.arxiv_2407_07642.extendZeroOnClosure`, `Papers.arxiv_2407_07642.C1ClosureSpace`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.toProd`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.c1Submodule`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.equivC1Submodule`.
* `Papers.arxiv_2407_07642.C1ClosureSpace.completeSpace_of_isOpen`,
  `Papers.arxiv_2407_07642.completeSpace_c1ClosureSpace`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.ofContDiffOn`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.ofContDiff`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.fderiv_extendZeroOnClosure_eq`.
* `Papers.arxiv_2407_07642.C1ClosureSpace.toValCLM`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.toDerivCLM`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.evalValCLM`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.evalDerivCLM`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.pullbackValCLM`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.pullbackDerivCLM`,
  `Papers.arxiv_2407_07642.C1ClosureSpace.tendsto_iff_tendstoUniformly`.
* `Papers.arxiv_2407_07642.strictConvexOn_norm_sq`,
  `Papers.arxiv_2407_07642.existsUnique_minNorm_of_isClosed_convex`,
  `Papers.arxiv_2407_07642.minNormElem`,
  `Papers.arxiv_2407_07642.monotone_norm_minNormElem`,
  `Papers.arxiv_2407_07642.tendsto_toWeakSpace_minNormElem`,
  `Papers.arxiv_2407_07642.tendsto_norm_minNormElem`,
  `Papers.arxiv_2407_07642.tendsto_minNormElem_of_antitone`,
  `Papers.arxiv_2407_07642.tendsto_map_minNormElem_of_antitone`.
* `Papers.arxiv_2407_07642.inner_minNormElem_eq_zero_of_forall_clm_eq_zero`,
  `Papers.arxiv_2407_07642.eq_minNormElem_iff_mem_and_forall_inner_eq_zero`,
  `Papers.arxiv_2407_07642.hilbert_minNormElem_affine_constraints`.
* `Papers.arxiv_2407_07642.sqOnUnitBall`,
  `Papers.arxiv_2407_07642.exists_c1ClosureSpace_sqOnUnitBall_witness`,
  `Papers.arxiv_2407_07642.exists_lp_two_antitone_minNormElem_witness`.

## Source correspondence

* `ConvergenceAnalysis.tex`, `\label{thm:ConvergenceThmLd3Pt}` and
  lines 108–139: the Banach space
  $\mathcal{C}^1(\overline{\Omega}, \mathbb{R})$ (`C1ClosureSpace Ω`), its completeness, bounded
  linear point/derivative evaluation and pullback operators, and characterization of convergence in
  $\|\cdot\|_{\mathcal{C}^1(\overline{\Omega})}$.
* `ConvergenceAnalysis.tex`, `\label{eq:MinProblemsDiscrete}` and
  `\label{prop:ConvergenceInBDiscrete3pt}` (Steps 1–6, lines 142–250): unique minimum-norm
  elements `minNormElem` on closed convex subsets of uniformly convex Banach spaces and strong
  convergence `tendsto_minNormElem_of_antitone` for antitone constraint intersections, together
  with the Hilbert-space orthogonality characterization used in `\label{thm:ConvergenceThmLd3Pt}`
  (lines 253–256).

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace UniformConvergence

namespace Papers.arxiv_2407_07642

/-! ### Part 1: The Banach space $\mathcal{C}^1(\overline{\Omega}, \mathbb{R})$ -/

section ExtendZero

variable {E : Type*} [TopologicalSpace E]

/-- Extend a scalar function `g : closure Ω → ℝ` by `0` outside `closure Ω`. -/
@[expose]
noncomputable def extendZeroOnClosure (Ω : Set E) (g : closure Ω → ℝ) (y : E) : ℝ := by
  classical exact if hy : y ∈ closure Ω then g ⟨y, hy⟩ else 0

/-- Definitional unfolding of `extendZeroOnClosure` as a classical `dite` over `y ∈ closure Ω`. -/
theorem extendZeroOnClosure_def (Ω : Set E) (g : closure Ω → ℝ) (y : E) :
    extendZeroOnClosure Ω g y =
      @dite ℝ (y ∈ closure Ω) (Classical.propDecidable _) (fun hy ↦ g ⟨y, hy⟩) (fun _ ↦ 0) :=
  rfl

@[simp, grind =]
theorem extendZeroOnClosure_of_mem {Ω : Set E} (g : closure Ω → ℝ) {y : E} (hy : y ∈ closure Ω) :
    extendZeroOnClosure Ω g y = g ⟨y, hy⟩ := by
  classical simp [extendZeroOnClosure_def, hy]

@[grind =]
theorem extendZeroOnClosure_coe {Ω : Set E} (g : closure Ω → ℝ) (x : closure Ω) :
    extendZeroOnClosure Ω g x = g x :=
  extendZeroOnClosure_of_mem g x.2

@[simp, grind =]
theorem extendZeroOnClosure_of_notMem {Ω : Set E} (g : closure Ω → ℝ) {y : E}
    (hy : y ∉ closure Ω) : extendZeroOnClosure Ω g y = 0 := by
  classical simp [extendZeroOnClosure_def, hy]

@[simp, grind =]
theorem extendZeroOnClosure_zero (Ω : Set E) :
    extendZeroOnClosure Ω (0 : closure Ω → ℝ) = 0 := by
  ext y; by_cases hy : y ∈ closure Ω <;> simp [hy]

@[simp, grind =]
theorem extendZeroOnClosure_add (Ω : Set E) (g₁ g₂ : closure Ω → ℝ) :
    extendZeroOnClosure Ω (g₁ + g₂) = extendZeroOnClosure Ω g₁ + extendZeroOnClosure Ω g₂ := by
  ext y; by_cases hy : y ∈ closure Ω <;> simp [hy]

@[simp, grind =]
theorem extendZeroOnClosure_neg (Ω : Set E) (g : closure Ω → ℝ) :
    extendZeroOnClosure Ω (-g) = -extendZeroOnClosure Ω g := by
  ext y; by_cases hy : y ∈ closure Ω <;> simp [hy]

@[simp, grind =]
theorem extendZeroOnClosure_sub (Ω : Set E) (g₁ g₂ : closure Ω → ℝ) :
    extendZeroOnClosure Ω (g₁ - g₂) = extendZeroOnClosure Ω g₁ - extendZeroOnClosure Ω g₂ := by
  ext y; by_cases hy : y ∈ closure Ω <;> simp [hy]

@[simp, grind =]
theorem extendZeroOnClosure_smul {R : Type*} [Semiring R] [Module R ℝ]
    (Ω : Set E) (c : R) (g : closure Ω → ℝ) :
    extendZeroOnClosure Ω (c • g) = c • extendZeroOnClosure Ω g := by
  ext y; by_cases hy : y ∈ closure Ω <;> simp [hy]

end ExtendZero

/-- The space $\mathcal{C}^1(\overline{\Omega}, \mathbb{R})$ of bounded continuous real-valued
functions on `closure Ω` whose Fréchet derivative on `Ω` extends to a bounded continuous
`StrongDual ℝ E`-valued map on `closure Ω`. -/
@[ext]
structure C1ClosureSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Ω : Set E) where
  /-- Bounded continuous scalar function on `closure Ω`. -/
  val : (closure Ω) →ᵇ ℝ
  /-- Bounded continuous Fréchet derivative field on `closure Ω`. -/
  deriv : (closure Ω) →ᵇ StrongDual ℝ E
  /-- At every point `x ∈ Ω`, `deriv` is the Fréchet derivative of `extendZeroOnClosure Ω val`. -/
  hasFDerivAt_open :
    ∀ x (hx : x ∈ Ω), HasFDerivAt (extendZeroOnClosure Ω val) (deriv ⟨x, subset_closure hx⟩) x

namespace C1ClosureSpace

section NormedStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-- Embed `C1ClosureSpace Ω` into the product of bounded continuous values and derivatives on
`closure Ω`. -/
@[expose]
def toProd (f : C1ClosureSpace Ω) :
    ((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E) :=
  (f.val, f.deriv)

/-- Definitional unfolding of `C1ClosureSpace.toProd`. -/
theorem toProd_def (f : C1ClosureSpace Ω) : f.toProd = (f.val, f.deriv) := rfl

@[simp, grind =] theorem toProd_fst (f : C1ClosureSpace Ω) : f.toProd.1 = f.val := rfl
@[simp, grind =] theorem toProd_snd (f : C1ClosureSpace Ω) : f.toProd.2 = f.deriv := rfl

/-- The pair projection `toProd` is injective on `C1ClosureSpace Ω`. -/
theorem toProd_injective : Injective (toProd (Ω := Ω)) := fun _ _ h ↦
  C1ClosureSpace.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The zero function in `C1ClosureSpace Ω`. -/
noncomputable instance instZero : Zero (C1ClosureSpace Ω) where
  zero :=
    { val := 0
      deriv := 0
      hasFDerivAt_open := fun x _ ↦ by
        have hzero : extendZeroOnClosure Ω (⇑(0 : (closure Ω) →ᵇ ℝ)) = fun _ ↦ (0 : ℝ) := by
          ext y; by_cases hy : y ∈ closure Ω <;> simp [hy]
        rw [hzero]; exact hasFDerivAt_const (0 : ℝ) x }

/-- Pointwise addition in `C1ClosureSpace Ω`. -/
noncomputable instance instAdd : Add (C1ClosureSpace Ω) where
  add f g :=
    { val := f.val + g.val, deriv := f.deriv + g.deriv
      hasFDerivAt_open := fun x hx ↦ by
        have hadd : extendZeroOnClosure Ω (⇑(f.val + g.val)) =
            extendZeroOnClosure Ω f.val + extendZeroOnClosure Ω g.val :=
          extendZeroOnClosure_add Ω f.val g.val
        simpa only [hadd, add_apply] using
          (f.hasFDerivAt_open x hx).add (g.hasFDerivAt_open x hx) }

/-- Pointwise negation in `C1ClosureSpace Ω`. -/
noncomputable instance instNeg : Neg (C1ClosureSpace Ω) where
  neg f :=
    { val := -f.val, deriv := -f.deriv
      hasFDerivAt_open := fun x hx ↦ by
        have hneg : extendZeroOnClosure Ω (⇑(-f.val)) = -extendZeroOnClosure Ω f.val :=
          extendZeroOnClosure_neg Ω f.val
        simpa only [hneg, neg_apply] using (f.hasFDerivAt_open x hx).neg }

/-- Pointwise subtraction in `C1ClosureSpace Ω`. -/
noncomputable instance instSub : Sub (C1ClosureSpace Ω) where
  sub f g :=
    { val := f.val - g.val, deriv := f.deriv - g.deriv
      hasFDerivAt_open := fun x hx ↦ by
        have hsub : extendZeroOnClosure Ω (⇑(f.val - g.val)) =
            extendZeroOnClosure Ω f.val - extendZeroOnClosure Ω g.val :=
          extendZeroOnClosure_sub Ω f.val g.val
        simpa only [hsub, sub_apply] using
          (f.hasFDerivAt_open x hx).sub (g.hasFDerivAt_open x hx) }

/-- Scalar multiplication by `ℝ` in `C1ClosureSpace Ω`. -/
noncomputable instance instSMulReal : SMul ℝ (C1ClosureSpace Ω) where
  smul c f :=
    { val := c • f.val, deriv := c • f.deriv
      hasFDerivAt_open := fun x hx ↦ by
        have hsmul : extendZeroOnClosure Ω (⇑(c • f.val)) = c • extendZeroOnClosure Ω f.val :=
          extendZeroOnClosure_smul Ω c f.val
        simpa only [hsmul, smul_apply] using (f.hasFDerivAt_open x hx).const_smul c }

/-- Scalar multiplication by `ℕ` in `C1ClosureSpace Ω`. -/
noncomputable instance instSMulNat : SMul ℕ (C1ClosureSpace Ω) where
  smul n f :=
    { val := n • f.val
      deriv := n • f.deriv
      hasFDerivAt_open := fun x hx ↦ by
        have hsmul : extendZeroOnClosure Ω (⇑(n • f.val)) =
            (n : ℝ) • extendZeroOnClosure Ω f.val := by
          ext y; by_cases hy : y ∈ closure Ω <;> simp [hy]
        have hderiv : (n • f.deriv) ⟨x, subset_closure hx⟩ =
            (n : ℝ) • f.deriv ⟨x, subset_closure hx⟩ := by simp [Nat.cast_smul_eq_nsmul]
        rw [hsmul, hderiv]; exact (f.hasFDerivAt_open x hx).const_smul (n : ℝ) }

/-- Scalar multiplication by `ℤ` in `C1ClosureSpace Ω`. -/
noncomputable instance instSMulInt : SMul ℤ (C1ClosureSpace Ω) where
  smul z f :=
    { val := z • f.val
      deriv := z • f.deriv
      hasFDerivAt_open := fun x hx ↦ by
        have hsmul : extendZeroOnClosure Ω (⇑(z • f.val)) =
            (z : ℝ) • extendZeroOnClosure Ω f.val := by
          ext y; by_cases hy : y ∈ closure Ω <;> simp [hy]
        have hderiv : (z • f.deriv) ⟨x, subset_closure hx⟩ =
            (z : ℝ) • f.deriv ⟨x, subset_closure hx⟩ := by simp [Int.cast_smul_eq_zsmul]
        rw [hsmul, hderiv]; exact (f.hasFDerivAt_open x hx).const_smul (z : ℝ) }

@[simp, grind =] theorem zero_val : (0 : C1ClosureSpace Ω).val = 0 := rfl
@[simp, grind =] theorem zero_deriv : (0 : C1ClosureSpace Ω).deriv = 0 := rfl
@[simp, grind =] theorem add_val (f g : C1ClosureSpace Ω) : (f + g).val = f.val + g.val := rfl
@[simp, grind =]
theorem add_deriv (f g : C1ClosureSpace Ω) : (f + g).deriv = f.deriv + g.deriv := rfl
@[simp, grind =] theorem neg_val (f : C1ClosureSpace Ω) : (-f).val = -f.val := rfl
@[simp, grind =] theorem neg_deriv (f : C1ClosureSpace Ω) : (-f).deriv = -f.deriv := rfl
@[simp, grind =] theorem sub_val (f g : C1ClosureSpace Ω) : (f - g).val = f.val - g.val := rfl
@[simp, grind =]
theorem sub_deriv (f g : C1ClosureSpace Ω) : (f - g).deriv = f.deriv - g.deriv := rfl
@[simp, grind =] theorem smul_val (c : ℝ) (f : C1ClosureSpace Ω) : (c • f).val = c • f.val := rfl
@[simp, grind =]
theorem smul_deriv (c : ℝ) (f : C1ClosureSpace Ω) : (c • f).deriv = c • f.deriv := rfl

/-- Additive commutative group structure on `C1ClosureSpace Ω`. -/
noncomputable instance instAddCommGroup : AddCommGroup (C1ClosureSpace Ω) :=
  toProd_injective.addCommGroup toProd rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `C1ClosureSpace Ω`. -/
noncomputable instance instModule : Module ℝ (C1ClosureSpace Ω) :=
  Function.Injective.module ℝ
    { toFun := toProd, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    toProd_injective (fun _ _ ↦ rfl)

/-- The canonical linear injection of `C1ClosureSpace Ω` into the product of bounded continuous
function spaces on `closure Ω`. -/
@[expose]
noncomputable def toProdLinear :
    C1ClosureSpace Ω →ₗ[ℝ] ((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E) where
  toFun := toProd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toProdLinear_apply (f : C1ClosureSpace Ω) : toProdLinear f = f.toProd := rfl

/-- Normed additive group structure on `C1ClosureSpace Ω` induced via `toProd`, with
`‖f‖ = max ‖f.val‖ ‖f.deriv‖`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (C1ClosureSpace Ω) :=
  NormedAddCommGroup.induced (C1ClosureSpace Ω)
    (((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E))
    toProdLinear.toAddMonoidHom toProd_injective

/-- Real normed space structure on `C1ClosureSpace Ω`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (C1ClosureSpace Ω) where
  norm_smul_le c f := norm_smul_le c f.toProd

/-- Definitional formula for the $\mathcal{C}^1(\overline{\Omega})$ norm:
`‖f‖ = max ‖f.val‖ ‖f.deriv‖`. -/
theorem norm_def (f : C1ClosureSpace Ω) : ‖f‖ = max ‖f.val‖ ‖f.deriv‖ := rfl

/-- Distance in `C1ClosureSpace Ω` equals the maximum of uniform distances of values and
derivatives on `closure Ω`. -/
theorem dist_eq (f g : C1ClosureSpace Ω) :
    dist f g = max (dist f.val g.val) (dist f.deriv g.deriv) := rfl

@[simp, grind =] theorem norm_toProd (f : C1ClosureSpace Ω) : ‖f.toProd‖ = ‖f‖ := rfl
@[simp, grind =]
theorem dist_toProd (f g : C1ClosureSpace Ω) : dist f.toProd g.toProd = dist f g := rfl

/-- Linear isometric embedding of `C1ClosureSpace Ω` into
`((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E)`. -/
@[expose]
noncomputable def toProdLI :
    C1ClosureSpace Ω →ₗᵢ[ℝ] ((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E) where
  toLinearMap := toProdLinear
  norm_map' _ := rfl

@[simp, grind =]
theorem toProdLI_apply (f : C1ClosureSpace Ω) : toProdLI f = f.toProd := rfl

/-- The `ℝ`-submodule of `((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E)` consisting of pairs
`(v, d)` such that `d` differentiates `extendZeroOnClosure Ω v` at every point of `Ω`. -/
@[expose]
noncomputable def c1Submodule (Ω : Set E) :
    Submodule ℝ (((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E)) :=
  LinearMap.range (toProdLinear (Ω := Ω))

/-- Membership characterization for `c1Submodule Ω`. -/
@[simp, grind =]
theorem mem_c1Submodule_iff
    {p : ((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E)} :
    p ∈ c1Submodule Ω ↔
      ∀ x (hx : x ∈ Ω), HasFDerivAt (extendZeroOnClosure Ω p.1) (p.2 ⟨x, subset_closure hx⟩) x :=
  ⟨fun ⟨f, hf⟩ x hx ↦ hf ▸ f.hasFDerivAt_open x hx,
    fun hp ↦ ⟨⟨p.1, p.2, hp⟩, Prod.ext rfl rfl⟩⟩

/-- Canonical `ℝ`-linear isometric equivalence between `C1ClosureSpace Ω` and `c1Submodule Ω`. -/
@[expose]
noncomputable def equivC1Submodule (Ω : Set E) :
    C1ClosureSpace Ω ≃ₗᵢ[ℝ] c1Submodule Ω :=
  { LinearEquiv.ofInjective (toProdLinear (Ω := Ω)) toProd_injective with
    norm_map' := fun _ ↦ rfl }

@[simp, grind =]
theorem coe_equivC1Submodule (f : C1ClosureSpace Ω) :
    (equivC1Submodule Ω f : ((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E)) = f.toProd :=
  rfl

@[simp, grind =]
theorem equivC1Submodule_symm_val (p : c1Submodule Ω) :
    ((equivC1Submodule Ω).symm p).val = p.1.1 := by
  obtain ⟨_, f, rfl⟩ := p
  change ((equivC1Submodule Ω).symm (equivC1Submodule Ω f)).val = f.val
  rw [LinearIsometryEquiv.symm_apply_apply]

@[simp, grind =]
theorem equivC1Submodule_symm_deriv (p : c1Submodule Ω) :
    ((equivC1Submodule Ω).symm p).deriv = p.1.2 := by
  obtain ⟨_, f, rfl⟩ := p
  change ((equivC1Submodule Ω).symm (equivC1Submodule Ω f)).deriv = f.deriv
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- Uniform norm of `f.val` is bounded by `‖f‖`. -/
theorem norm_val_le (f : C1ClosureSpace Ω) : ‖f.val‖ ≤ ‖f‖ := le_max_left _ _

/-- Uniform norm of `f.deriv` is bounded by `‖f‖`. -/
theorem norm_deriv_le (f : C1ClosureSpace Ω) : ‖f.deriv‖ ≤ ‖f‖ := le_max_right _ _

/-- Pointwise bound `‖f.val x‖ ≤ ‖f‖` for every `x : closure Ω`. -/
theorem norm_val_apply_le (f : C1ClosureSpace Ω) (x : closure Ω) : ‖f.val x‖ ≤ ‖f‖ :=
  (f.val.norm_coe_le_norm x).trans f.norm_val_le

/-- Pointwise operator-norm bound `‖f.deriv x‖ ≤ ‖f‖` for every `x : closure Ω`. -/
theorem norm_deriv_apply_le (f : C1ClosureSpace Ω) (x : closure Ω) : ‖f.deriv x‖ ≤ ‖f‖ :=
  (f.deriv.norm_coe_le_norm x).trans f.norm_deriv_le

/-- At every point `x ∈ Ω`, the Fréchet derivative of `extendZeroOnClosure Ω f.val` equals
`f.deriv ⟨x, subset_closure hx⟩`. -/
theorem fderiv_extendZeroOnClosure_eq (f : C1ClosureSpace Ω) (x : E) (hx : x ∈ Ω) :
    fderiv ℝ (extendZeroOnClosure Ω f.val) x = f.deriv ⟨x, subset_closure hx⟩ :=
  (f.hasFDerivAt_open x hx).fderiv

/-- Two elements of `C1ClosureSpace Ω` are equal as soon as their scalar values agree on
`closure Ω`, since `Ω` is dense in `closure Ω` and `deriv` is continuous. -/
theorem ext_val {f g : C1ClosureSpace Ω} (h : ∀ x : closure Ω, f.val x = g.val x) : f = g := by
  have hval : f.val = g.val := BoundedContinuousFunction.ext h
  refine C1ClosureSpace.ext hval (BoundedContinuousFunction.ext fun z ↦ ?_)
  have hclosed : IsClosed {w : closure Ω | f.deriv w = g.deriv w} :=
    isClosed_eq f.deriv.continuous g.deriv.continuous
  have hdense : closure {w : closure Ω | (w : E) ∈ Ω} = univ := by
    ext ⟨y, hy⟩
    simp only [mem_univ, iff_true, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨u, huΩ, huy⟩ := Metric.mem_closure_iff.mp hy ε hε
    exact ⟨⟨u, subset_closure huΩ⟩, huΩ, huy⟩
  have hsub : {w : closure Ω | (w : E) ∈ Ω} ⊆ {w : closure Ω | f.deriv w = g.deriv w} := by
    intro ⟨x, _⟩ hxΩ
    have hf := f.hasFDerivAt_open x hxΩ
    rw [hval] at hf
    exact hf.unique (g.hasFDerivAt_open x hxΩ)
  exact closure_minimal hsub hclosed (hdense ▸ mem_univ z)

end NormedStructure

section CompletenessAndConstructors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-- When `Ω` is open, `c1Submodule Ω` is closed in the product Banach space of bounded continuous
values and derivatives on `closure Ω`. -/
theorem isClosed_c1Submodule (hΩ : IsOpen Ω) :
    IsClosed (c1Submodule Ω : Set (((closure Ω) →ᵇ ℝ) × ((closure Ω) →ᵇ StrongDual ℝ E))) := by
  refine isSeqClosed_iff_isClosed.mp fun F p hF hp ↦ mem_c1Submodule_iff.mpr fun x hx ↦ ?_
  have hv_lim : Tendsto (fun n ↦ (F n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hd_lim : Tendsto (fun n ↦ (F n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  classical
  let f : ℕ → E → ℝ := fun n ↦ extendZeroOnClosure Ω (F n).1
  let g : E → ℝ := extendZeroOnClosure Ω p.1
  let f' : ℕ → E → StrongDual ℝ E := fun n y ↦
    if hy : y ∈ closure Ω then (F n).2 ⟨y, hy⟩ else 0
  let g' : E → StrongDual ℝ E := fun y ↦
    if hy : y ∈ closure Ω then p.2 ⟨y, hy⟩ else 0
  have hf'_eq (n : ℕ) {y : E} (hy : y ∈ closure Ω) : f' n y = (F n).2 ⟨y, hy⟩ := dite_eq_left hy
  have hg'_eq {y : E} (hy : y ∈ closure Ω) : g' y = p.2 ⟨y, hy⟩ := dite_eq_left hy
  have hf'_unif : TendstoUniformlyOn f' g' atTop Ω := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hd_lim ε hε] with n hn y hyΩ
    have hy : y ∈ closure Ω := subset_closure hyΩ
    rw [hg'_eq hy, hf'_eq n hy, dist_comm]
    have hdist : dist ((F n).2 ⟨y, hy⟩) (p.2 ⟨y, hy⟩) ≤ dist (F n).2 p.2 :=
      BoundedContinuousFunction.dist_coe_le_dist (⟨y, hy⟩ : closure Ω)
    exact hdist.trans_lt hn
  have hf_deriv : ∀ n : ℕ, ∀ y ∈ Ω, HasFDerivAt (f n) (f' n y) y := fun n y hyΩ ↦ by
    have hy : y ∈ closure Ω := subset_closure hyΩ
    rw [hf'_eq n hy]; exact (mem_c1Submodule_iff.mp (hF n)) y hyΩ
  have hfg : ∀ y ∈ Ω, Tendsto (fun n ↦ f n y) atTop (𝓝 (g y)) := fun y hyΩ ↦ by
    have hy : y ∈ closure Ω := subset_closure hyΩ
    change Tendsto (fun n ↦ extendZeroOnClosure Ω (F n).1 y) atTop
      (𝓝 (extendZeroOnClosure Ω p.1 y))
    simp only [extendZeroOnClosure_of_mem _ hy]
    exact ((BoundedContinuousFunction.evalCLM ℝ ⟨y, hy⟩).continuous.tendsto _).comp hv_lim
  have hlim := hasFDerivAt_of_tendstoUniformlyOn hΩ hf'_unif hf_deriv hfg hx
  rwa [hg'_eq (subset_closure hx)] at hlim

/-- When `Ω` is open, `C1ClosureSpace Ω` is a complete normed space (Banach space). -/
theorem completeSpace_of_isOpen (hΩ : IsOpen Ω) : CompleteSpace (C1ClosureSpace Ω) := by
  have : CompleteSpace (c1Submodule Ω) := (isClosed_c1Submodule hΩ).completeSpace_coe
  exact (UniformEquiv.mk (equivC1Submodule Ω).toEquiv
    (equivC1Submodule Ω).toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous
    (equivC1Submodule Ω).symm.toContinuousLinearEquiv.toContinuousLinearMap.uniformContinuous
    ).completeSpace_iff.mpr inferInstance

/-- Canonical constructor of an element of `C1ClosureSpace Ω` from `f : E → ℝ` when `Ω` is open,
`closure Ω` is compact, `f` and `fderiv ℝ f` are continuous on `closure Ω`, and `f` is
differentiable at every point of `Ω`. -/
noncomputable def ofContDiffOn (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (f : E → ℝ)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf'_cont : ContinuousOn (fderiv ℝ f) (closure Ω))
    (hf_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x) : C1ClosureSpace Ω :=
  let _ : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hK
  { val := BoundedContinuousFunction.mkOfCompact
      ⟨fun x : closure Ω ↦ f x, continuousOn_iff_continuous_domRestrict.mp hf_cont⟩
    deriv := BoundedContinuousFunction.mkOfCompact
      ⟨fun x : closure Ω ↦ fderiv ℝ f x, continuousOn_iff_continuous_domRestrict.mp hf'_cont⟩
    hasFDerivAt_open := fun x hx ↦ by
      have heq : extendZeroOnClosure Ω (fun z : closure Ω ↦ f z) =ᶠ[𝓝 x] f := by
        filter_upwards [Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure] with y hy
        exact extendZeroOnClosure_of_mem _ hy
      exact heq.hasFDerivAt_iff.mpr (hf_diff x hx).hasFDerivAt }

@[simp, grind =]
theorem ofContDiffOn_val_apply (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (f : E → ℝ)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf'_cont : ContinuousOn (fderiv ℝ f) (closure Ω))
    (hf_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x) (x : closure Ω) :
    (ofContDiffOn hΩ hK f hf_cont hf'_cont hf_diff).val x = f x := by rfl

@[simp, grind =]
theorem ofContDiffOn_deriv_apply (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (f : E → ℝ)
    (hf_cont : ContinuousOn f (closure Ω))
    (hf'_cont : ContinuousOn (fderiv ℝ f) (closure Ω))
    (hf_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x) (x : closure Ω) :
    (ofContDiffOn hΩ hK f hf_cont hf'_cont hf_diff).deriv x = fderiv ℝ f x := by rfl

/-- Construct an element of `C1ClosureSpace Ω` from a globally `C^1` function `f : E → ℝ` on an
open set `Ω` with compact closure. -/
noncomputable def ofContDiff (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) : C1ClosureSpace Ω :=
  ofContDiffOn hΩ hK f hf.continuous.continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
    fun x _ ↦ hf.differentiable one_ne_zero x

@[simp, grind =]
theorem ofContDiff_val_apply (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (x : closure Ω) :
    (ofContDiff hΩ hK f hf).val x = f x := by rfl

@[simp, grind =]
theorem ofContDiff_deriv_apply (hΩ : IsOpen Ω) (hK : IsCompact (closure Ω)) (f : E → ℝ)
    (hf : ContDiff ℝ 1 f) (x : closure Ω) :
    (ofContDiff hΩ hK f hf).deriv x = fderiv ℝ f x := by rfl

end CompletenessAndConstructors

section ContinuousLinearMaps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}

/-- Continuous linear projection `C1ClosureSpace Ω →L[ℝ] ((closure Ω) →ᵇ ℝ)` onto function values
on `closure Ω`. -/
noncomputable def toValCLM : C1ClosureSpace Ω →L[ℝ] ((closure Ω) →ᵇ ℝ) :=
  LinearMap.mkContinuous { toFun := val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by rw [one_mul]; exact f.norm_val_le)

@[simp, grind =] theorem toValCLM_apply (f : C1ClosureSpace Ω) : toValCLM f = f.val := by rfl

/-- Operator norm bound `‖toValCLM‖ ≤ 1`. -/
theorem norm_toValCLM_le : ‖(toValCLM : C1ClosureSpace Ω →L[ℝ] ((closure Ω) →ᵇ ℝ))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Continuous linear projection `C1ClosureSpace Ω →L[ℝ] ((closure Ω) →ᵇ StrongDual ℝ E)` onto
Fréchet derivatives on `closure Ω`. -/
noncomputable def toDerivCLM : C1ClosureSpace Ω →L[ℝ] ((closure Ω) →ᵇ StrongDual ℝ E) :=
  LinearMap.mkContinuous { toFun := deriv, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by rw [one_mul]; exact f.norm_deriv_le)

@[simp, grind =] theorem toDerivCLM_apply (f : C1ClosureSpace Ω) : toDerivCLM f = f.deriv := by rfl

/-- Operator norm bound `‖toDerivCLM‖ ≤ 1`. -/
theorem norm_toDerivCLM_le :
    ‖(toDerivCLM : C1ClosureSpace Ω →L[ℝ] ((closure Ω) →ᵇ StrongDual ℝ E))‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise scalar evaluation at `x : closure Ω` as a continuous linear functional on
`C1ClosureSpace Ω`. -/
noncomputable def evalValCLM (x : closure Ω) : C1ClosureSpace Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.val x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by rw [one_mul]; exact f.norm_val_apply_le x)

@[simp, grind =]
theorem evalValCLM_apply (x : closure Ω) (f : C1ClosureSpace Ω) : evalValCLM x f = f.val x := by rfl

/-- Operator norm bound `‖evalValCLM x‖ ≤ 1`. -/
theorem norm_evalValCLM_le (x : closure Ω) : ‖evalValCLM x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise derivative evaluation at `x : closure Ω` as a continuous linear map
`C1ClosureSpace Ω →L[ℝ] StrongDual ℝ E`. -/
noncomputable def evalDerivCLM (x : closure Ω) : C1ClosureSpace Ω →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.deriv x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by rw [one_mul]; exact f.norm_deriv_apply_le x)

@[simp, grind =]
theorem evalDerivCLM_apply (x : closure Ω) (f : C1ClosureSpace Ω) :
    evalDerivCLM x f = f.deriv x := by rfl

/-- Operator norm bound `‖evalDerivCLM x‖ ≤ 1`. -/
theorem norm_evalDerivCLM_le (x : closure Ω) : ‖evalDerivCLM x‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pullback of scalar values along a continuous map `p : C(Y, closure Ω)` as a continuous linear
map `C1ClosureSpace Ω →L[ℝ] (Y →ᵇ ℝ)`. -/
noncomputable def pullbackValCLM {Y : Type*} [TopologicalSpace Y] (p : C(Y, closure Ω)) :
    C1ClosureSpace Ω →L[ℝ] (Y →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.val.compContinuous p, map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 (fun f ↦ by rw [one_mul]; exact (f.val.norm_compContinuous_le p).trans f.norm_val_le)

/-- Function-level unfolding of `pullbackValCLM`. -/
theorem pullbackValCLM_eq {Y : Type*} [TopologicalSpace Y] (p : C(Y, closure Ω))
    (f : C1ClosureSpace Ω) : pullbackValCLM p f = f.val.compContinuous p := by rfl

@[simp, grind =]
theorem pullbackValCLM_apply {Y : Type*} [TopologicalSpace Y] (p : C(Y, closure Ω))
    (f : C1ClosureSpace Ω) (y : Y) : pullbackValCLM p f y = f.val (p y) := by rfl

/-- Operator norm bound `‖pullbackValCLM p‖ ≤ 1`. -/
theorem norm_pullbackValCLM_le {Y : Type*} [TopologicalSpace Y] (p : C(Y, closure Ω)) :
    ‖pullbackValCLM p‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pullback of Fréchet derivatives along a continuous map `p : C(Y, closure Ω)` as a continuous
linear map `C1ClosureSpace Ω →L[ℝ] (Y →ᵇ StrongDual ℝ E)`. -/
noncomputable def pullbackDerivCLM {Y : Type*} [TopologicalSpace Y] (p : C(Y, closure Ω)) :
    C1ClosureSpace Ω →L[ℝ] (Y →ᵇ StrongDual ℝ E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.deriv.compContinuous p, map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 (fun f ↦ by rw [one_mul]; exact (f.deriv.norm_compContinuous_le p).trans f.norm_deriv_le)

/-- Function-level unfolding of `pullbackDerivCLM`. -/
theorem pullbackDerivCLM_eq {Y : Type*} [TopologicalSpace Y] (p : C(Y, closure Ω))
    (f : C1ClosureSpace Ω) : pullbackDerivCLM p f = f.deriv.compContinuous p := by rfl

@[simp, grind =]
theorem pullbackDerivCLM_apply {Y : Type*} [TopologicalSpace Y] (p : C(Y, closure Ω))
    (f : C1ClosureSpace Ω) (y : Y) : pullbackDerivCLM p f y = f.deriv (p y) := by rfl

/-- Operator norm bound `‖pullbackDerivCLM p‖ ≤ 1`. -/
theorem norm_pullbackDerivCLM_le {Y : Type*} [TopologicalSpace Y] (p : C(Y, closure Ω)) :
    ‖pullbackDerivCLM p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Convergence in `C1ClosureSpace Ω` is equivalent to convergence of both `val` and `deriv` in
their respective bounded continuous function spaces. -/
theorem tendsto_iff_tendsto_val_and_deriv {ι : Type*} {F : ι → C1ClosureSpace Ω}
    {f : C1ClosureSpace Ω} {l : Filter ι} :
    Tendsto F l (𝓝 f) ↔
      Tendsto (fun i ↦ (F i).val) l (𝓝 f.val) ∧
        Tendsto (fun i ↦ (F i).deriv) l (𝓝 f.deriv) := by
  simp only [Metric.tendsto_nhds, dist_eq, max_lt_iff]
  exact ⟨fun h ↦ ⟨fun ε hε ↦ (h ε hε).mono fun _ hi ↦ hi.1,
      fun ε hε ↦ (h ε hε).mono fun _ hi ↦ hi.2⟩,
    fun ⟨h1, h2⟩ ε hε ↦ (h1 ε hε).and (h2 ε hε)⟩

/-- Convergence in `C1ClosureSpace Ω` is equivalent to simultaneous uniform convergence of values
and Fréchet derivatives on `closure Ω`. -/
theorem tendsto_iff_tendstoUniformly {ι : Type*} {F : ι → C1ClosureSpace Ω}
    {f : C1ClosureSpace Ω} {l : Filter ι} :
    Tendsto F l (𝓝 f) ↔
      TendstoUniformly (fun i (x : closure Ω) ↦ (F i).val x) (fun x ↦ f.val x) l ∧
        TendstoUniformly (fun i (x : closure Ω) ↦ (F i).deriv x) (fun x ↦ f.deriv x) l := by
  rw [tendsto_iff_tendsto_val_and_deriv,
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly,
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly]

end ContinuousLinearMaps

end C1ClosureSpace

/-- Typeclass instance registering `C1ClosureSpace Ω` as a `CompleteSpace` whenever
`[Fact (IsOpen Ω)]` is in scope. -/
instance completeSpace_c1ClosureSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) [hΩ : Fact (IsOpen Ω)] : CompleteSpace (C1ClosureSpace Ω) :=
  C1ClosureSpace.completeSpace_of_isOpen hΩ.out

/-! ### Part 2: Nested minimum-norm convergence in uniformly convex Banach spaces -/

section StrictConvexNormSq

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [StrictConvexSpace ℝ B]

/-- On any strictly convex real normed space `B`, the squared norm `x ↦ ‖x‖ ^ 2` is strictly
convex on `Set.univ`. -/
theorem strictConvexOn_norm_sq : StrictConvexOn ℝ univ (fun x : B ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases hnorm : ‖x‖ = ‖y‖
  · have hlt : ‖a • x + b • y‖ < ‖y‖ :=
      norm_combo_lt_of_ne hnorm.le le_rfl hxy ha hb hab
    calc ‖a • x + b • y‖ ^ 2 < ‖y‖ ^ 2 := sq_lt_sq' (by linarith [norm_nonneg (a • x + b • y)]) hlt
      _ = (a + b) * ‖y‖ ^ 2 := by rw [hab, one_mul]
      _ = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by rw [hnorm]; ring
  · have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul_of_nonneg ha.le, norm_smul_of_nonneg hb.le])
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hpos : 0 < a * b * (‖x‖ - ‖y‖) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hnorm))
    have hid : (a * ‖x‖ + b * ‖y‖) ^ 2 =
        (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    rw [hab, one_mul] at hid
    linarith

end StrictConvexNormSq

section MinNormUniformConvex

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [UniformConvexSpace B]

/-- Every nonempty closed convex subset `A` of a uniformly convex real Banach space `B` admits a
unique element of minimal norm. -/
theorem existsUnique_minNorm_of_isClosed_convex {A : Set B} (hne : A.Nonempty)
    (hcl : IsClosed A) (hconv : Convex ℝ A) :
    ∃! u ∈ A, ∀ v ∈ A, ‖u‖ ≤ ‖v‖ := by
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ B) :=
    (NormedSpace.isSuperReflexive_of_uniformConvexSpace B).surjective_inclusionInDoubleDual
  have hstrict : StrictConvexOn ℝ A (fun x : B ↦ ‖x‖ ^ 2) :=
    strictConvexOn_norm_sq.subset (subset_univ A) hconv
  have hlsc : LowerSemicontinuousOn (fun x : B ↦ ‖x‖ ^ 2) A :=
    (continuous_norm.pow 2).lowerSemicontinuous.lowerSemicontinuousOn A
  have hcoerc : TauCeti.IsNormCoerciveOn (fun x : B ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) A :=
    (TauCeti.isNormCoercive_of_rpow_norm_le (α := 1) (β := 0) (p := 2) zero_lt_one one_le_two
      fun x ↦ by simp).isNormCoerciveOn A
  obtain ⟨u, ⟨huA, humin⟩, huniq⟩ :=
    TauCeti.existsUnique_isMinOn_of_strictConvexOn hrefl hne hcl hstrict hlsc (Or.inr hcoerc)
  have hle_iff (w : B) : IsMinOn (fun x : B ↦ ‖x‖ ^ 2) A w ↔ ∀ v ∈ A, ‖w‖ ≤ ‖v‖ := by
    rw [isMinOn_iff]
    exact forall₂_congr fun v _ ↦ sq_le_sq₀ (norm_nonneg w) (norm_nonneg v)
  exact ⟨u, ⟨huA, (hle_iff u).mp humin⟩, fun w ⟨hwA, hw⟩ ↦ huniq w ⟨hwA, (hle_iff w).mpr hw⟩⟩

/-- The unique minimum-norm element of a nonempty closed convex subset `A` of a uniformly convex
real Banach space `B`. -/
noncomputable def minNormElem (A : Set B) (hne : A.Nonempty) (hcl : IsClosed A)
    (hconv : Convex ℝ A) : B :=
  (existsUnique_minNorm_of_isClosed_convex hne hcl hconv).choose

/-- Definitional characterization of `minNormElem` as the `Exists.choose` witness of
`existsUnique_minNorm_of_isClosed_convex`. -/
theorem minNormElem_def (A : Set B) (hne : A.Nonempty) (hcl : IsClosed A)
    (hconv : Convex ℝ A) :
    minNormElem A hne hcl hconv =
      (existsUnique_minNorm_of_isClosed_convex hne hcl hconv).choose := by rfl

/-- `minNormElem A hne hcl hconv` belongs to `A`. -/
@[simp]
theorem minNormElem_mem (A : Set B) (hne : A.Nonempty) (hcl : IsClosed A)
    (hconv : Convex ℝ A) :
    minNormElem A hne hcl hconv ∈ A :=
  (existsUnique_minNorm_of_isClosed_convex hne hcl hconv).choose_spec.1.1

/-- `minNormElem A hne hcl hconv` minimizes the norm over all `v ∈ A`. -/
theorem norm_minNormElem_le {A : Set B} (hne : A.Nonempty) (hcl : IsClosed A)
    (hconv : Convex ℝ A) {v : B} (hv : v ∈ A) :
    ‖minNormElem A hne hcl hconv‖ ≤ ‖v‖ :=
  (existsUnique_minNorm_of_isClosed_convex hne hcl hconv).choose_spec.1.2 v hv

/-- Uniqueness of `minNormElem`: any `w ∈ A` with `‖w‖ ≤ ‖minNormElem A hne hcl hconv‖` coincides
with `minNormElem A hne hcl hconv`. -/
theorem eq_minNormElem_of_norm_le {A : Set B} (hne : A.Nonempty) (hcl : IsClosed A)
    (hconv : Convex ℝ A) {w : B} (hwA : w ∈ A)
    (hw : ‖w‖ ≤ ‖minNormElem A hne hcl hconv‖) :
    w = minNormElem A hne hcl hconv :=
  (existsUnique_minNorm_of_isClosed_convex hne hcl hconv).choose_spec.2 w
    ⟨hwA, fun _ hv ↦ hw.trans (norm_minNormElem_le hne hcl hconv hv)⟩

/-- Full characterization of `minNormElem A hne hcl hconv` as the unique norm minimizer in `A`. -/
theorem eq_minNormElem_iff {A : Set B} (hne : A.Nonempty) (hcl : IsClosed A)
    (hconv : Convex ℝ A) {w : B} :
    w = minNormElem A hne hcl hconv ↔ w ∈ A ∧ ∀ v ∈ A, ‖w‖ ≤ ‖v‖ :=
  ⟨fun h ↦ h ▸ ⟨minNormElem_mem A hne hcl hconv, fun _ hv ↦ norm_minNormElem_le hne hcl hconv hv⟩,
    fun ⟨hwA, hw⟩ ↦ eq_minNormElem_of_norm_le hne hcl hconv hwA
      (hw _ (minNormElem_mem A hne hcl hconv))⟩

/-- Equal sets have identical minimum-norm elements, regardless of the proof witnesses supplied. -/
theorem minNormElem_eq_of_eq {A₁ A₂ : Set B} (h : A₁ = A₂)
    (hne₁ : A₁.Nonempty) (hcl₁ : IsClosed A₁) (hconv₁ : Convex ℝ A₁)
    (hne₂ : A₂.Nonempty) (hcl₂ : IsClosed A₂) (hconv₂ : Convex ℝ A₂) :
    minNormElem A₁ hne₁ hcl₁ hconv₁ = minNormElem A₂ hne₂ hcl₂ hconv₂ := by
  subst h; rfl

/-- Shrinking the closed convex constraint set `A₁ ⊆ A₂` cannot decrease the minimum norm. -/
theorem norm_minNormElem_le_of_subset {A₁ A₂ : Set B} (hsub : A₁ ⊆ A₂)
    (hne₁ : A₁.Nonempty) (hcl₁ : IsClosed A₁) (hconv₁ : Convex ℝ A₁)
    (hne₂ : A₂.Nonempty) (hcl₂ : IsClosed A₂) (hconv₂ : Convex ℝ A₂) :
    ‖minNormElem A₂ hne₂ hcl₂ hconv₂‖ ≤ ‖minNormElem A₁ hne₁ hcl₁ hconv₁‖ :=
  norm_minNormElem_le hne₂ hcl₂ hconv₂ (hsub (minNormElem_mem A₁ hne₁ hcl₁ hconv₁))

/-- **Step 1 (norm monotonicity and uniform bound).** For an antitone family `A : ℕ → Set B` of
closed convex sets containing a nonempty closed convex set `A_inf ⊆ ⋂ j, A j`, the norms of the
minimum-norm elements on `A j` form a monotone sequence bounded above by the minimum norm on
`A_inf`. -/
theorem monotone_norm_minNormElem {A : ℕ → Set B} (hanti : Antitone A)
    (hcl : ∀ j, IsClosed (A j)) (hconv : ∀ j, Convex ℝ (A j))
    {A_inf : Set B} (hne_inf : A_inf.Nonempty) (hcl_inf : IsClosed A_inf)
    (hconv_inf : Convex ℝ A_inf) (hsub_inf : A_inf ⊆ ⋂ j, A j) :
    Monotone (fun j ↦
      ‖minNormElem (A j) (hne_inf.mono (hsub_inf.trans (iInter_subset A j))) (hcl j) (hconv j)‖) ∧
      ∀ j,
        ‖minNormElem (A j) (hne_inf.mono (hsub_inf.trans (iInter_subset A j))) (hcl j) (hconv j)‖ ≤
          ‖minNormElem A_inf hne_inf hcl_inf hconv_inf‖ :=
  ⟨fun _ _ hij ↦ norm_minNormElem_le_of_subset (hanti hij) _ _ _ _ _ _,
    fun j ↦ norm_minNormElem_le_of_subset (hsub_inf.trans (iInter_subset A j)) _ _ _ _ _ _⟩

/-- **Steps 1–4 (full weak convergence).** Given an antitone sequence `A : ℕ → Set B` of closed
convex sets in a uniformly convex Banach space `B` whose intersection equals a nonempty closed
convex set `A_inf = ⋂ j, A j`, the sequence of minimum-norm elements on `A j` converges weakly to
the minimum-norm element on `A_inf`. -/
theorem tendsto_toWeakSpace_minNormElem {A : ℕ → Set B} (hanti : Antitone A)
    (hcl : ∀ j, IsClosed (A j)) (hconv : ∀ j, Convex ℝ (A j))
    {A_inf : Set B} (hne_inf : A_inf.Nonempty) (hcl_inf : IsClosed A_inf)
    (hconv_inf : Convex ℝ A_inf) (hA_inf : A_inf = ⋂ j, A j) :
    Tendsto (fun j ↦ toWeakSpace ℝ B
        (minNormElem (A j) (hne_inf.mono (hA_inf.trans_subset (iInter_subset A j)))
          (hcl j) (hconv j)))
      atTop (𝓝 (toWeakSpace ℝ B (minNormElem A_inf hne_inf hcl_inf hconv_inf))) := by
  have hrefl : Surjective (NormedSpace.inclusionInDoubleDual ℝ B) :=
    (NormedSpace.isSuperReflexive_of_uniformConvexSpace B).surjective_inclusionInDoubleDual
  let hne : ∀ j, (A j).Nonempty := fun j ↦ hne_inf.mono (hA_inf.trans_subset (iInter_subset A j))
  let u : ℕ → B := fun j ↦ minNormElem (A j) (hne j) (hcl j) (hconv j)
  let u_inf : B := minNormElem A_inf hne_inf hcl_inf hconv_inf
  have hbound : ∀ j, ‖u j‖ ≤ ‖u_inf‖ :=
    (monotone_norm_minNormElem hanti hcl hconv hne_inf hcl_inf hconv_inf hA_inf.le).2
  refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  let v : ℕ → B := fun k ↦ u (ν (σ k))
  have hv_bdd : Bornology.IsBounded (range v) :=
    isBounded_iff_forall_norm_le.mpr ⟨‖u_inf‖, by rintro _ ⟨k, rfl⟩; exact hbound (ν (σ k))⟩
  obtain ⟨z, τ, hτ, hz_lim⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hv_bdd) (fun k ↦ mem_range_self k)
  have hz_norm : ‖z‖ ≤ ‖u_inf‖ := EReal.coe_le_coe_iff.mp <|
    (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
      TauCeti.isWeakSeqLowerSemicontinuous_norm hz_lim).trans <|
      (liminf_le_liminf (Eventually.of_forall fun i ↦
        EReal.coe_le_coe_iff.mpr (hbound (ν (σ (τ i)))))).trans_eq
          (liminf_const (‖u_inf‖ : EReal))
  have hz_mem : z ∈ A_inf := by
    rw [hA_inf, mem_iInter]
    intro m
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hνσ.comp hτ).tendsto_atTop.eventually_ge_atTop m)
    have hshift_mem (k : ℕ) : v (τ (k + N)) ∈ A m :=
      hanti (hN (k + N) (Nat.le_add_left N k))
        (minNormElem_mem (A (ν (σ (τ (k + N))))) _ _ _)
    have hshift_lim : Tendsto (fun k ↦ toWeakSpace ℝ B (v (τ (k + N)))) atTop
        (𝓝 (toWeakSpace ℝ B z)) :=
      (tendsto_add_atTop_iff_nat N).mpr hz_lim
    exact TauCeti.isWeakSeqClosed_iff.mp ((hcl m).isWeakSeqClosed_of_convex (hconv m))
      hshift_mem hshift_lim
  have hz_eq : z = u_inf :=
    eq_minNormElem_of_norm_le hne_inf hcl_inf hconv_inf hz_mem hz_norm
  rw [hz_eq] at hz_lim
  exact ⟨fun i ↦ σ (τ i), hz_lim⟩

/-- **Step 5 (norm-value convergence).** Under the hypotheses of
`tendsto_toWeakSpace_minNormElem`, the norms `‖u j‖` converge to `‖u_inf‖`. -/
theorem tendsto_norm_minNormElem {A : ℕ → Set B} (hanti : Antitone A)
    (hcl : ∀ j, IsClosed (A j)) (hconv : ∀ j, Convex ℝ (A j))
    {A_inf : Set B} (hne_inf : A_inf.Nonempty) (hcl_inf : IsClosed A_inf)
    (hconv_inf : Convex ℝ A_inf) (hA_inf : A_inf = ⋂ j, A j) :
    Tendsto (fun j ↦
        ‖minNormElem (A j) (hne_inf.mono (hA_inf.trans_subset (iInter_subset A j)))
          (hcl j) (hconv j)‖)
      atTop (𝓝 ‖minNormElem A_inf hne_inf hcl_inf hconv_inf‖) := by
  let hne : ∀ j, (A j).Nonempty := fun j ↦ hne_inf.mono (hA_inf.trans_subset (iInter_subset A j))
  let u : ℕ → B := fun j ↦ minNormElem (A j) (hne j) (hcl j) (hconv j)
  let u_inf : B := minNormElem A_inf hne_inf hcl_inf hconv_inf
  obtain ⟨hmono, hbound⟩ :=
    monotone_norm_minNormElem hanti hcl hconv hne_inf hcl_inf hconv_inf hA_inf.le
  have hbdd : BddAbove (range fun j ↦ ‖u j‖) := ⟨‖u_inf‖, by rintro _ ⟨j, rfl⟩; exact hbound j⟩
  set L : ℝ := ⨆ j, ‖u j‖
  have hlimL : Tendsto (fun j ↦ ‖u j‖) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hL_le : L ≤ ‖u_inf‖ := ciSup_le hbound
  have hweak := tendsto_toWeakSpace_minNormElem hanti hcl hconv hne_inf hcl_inf hconv_inf hA_inf
  have hlimL_ereal : Tendsto (fun j ↦ (‖u j‖ : EReal)) atTop (𝓝 (L : EReal)) :=
    (continuous_coe_real_ereal.tendsto L).comp hlimL
  have hle_L : ‖u_inf‖ ≤ L := EReal.coe_le_coe_iff.mp <|
    (TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
      TauCeti.isWeakSeqLowerSemicontinuous_norm hweak).trans_eq hlimL_ereal.liminf_eq
  exact le_antisymm hL_le hle_L ▸ hlimL

/-- **Steps 1–6 (nested strong convergence of minimum-norm elements).** Given an antitone sequence
`A : ℕ → Set B` of closed convex sets in a uniformly convex real Banach space `B` whose
intersection equals a nonempty closed convex set `A_inf = ⋂ j, A j`, the minimum-norm elements on
`A j` converge in norm to the minimum-norm element on `A_inf`. -/
theorem tendsto_minNormElem_of_antitone {A : ℕ → Set B} (hanti : Antitone A)
    (hcl : ∀ j, IsClosed (A j)) (hconv : ∀ j, Convex ℝ (A j))
    {A_inf : Set B} (hne_inf : A_inf.Nonempty) (hcl_inf : IsClosed A_inf)
    (hconv_inf : Convex ℝ A_inf) (hA_inf : A_inf = ⋂ j, A j) :
    Tendsto (fun j ↦
        minNormElem (A j) (hne_inf.mono (hA_inf.trans_subset (iInter_subset A j)))
          (hcl j) (hconv j))
      atTop (𝓝 (minNormElem A_inf hne_inf hcl_inf hconv_inf)) :=
  NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm
    (tendsto_toWeakSpace_minNormElem hanti hcl hconv hne_inf hcl_inf hconv_inf hA_inf)
    (tendsto_norm_minNormElem hanti hcl hconv hne_inf hcl_inf hconv_inf hA_inf)

/-- Continuous-embedding corollary of `tendsto_minNormElem_of_antitone`: for any continuous linear
map `ι : B →L[ℝ] C` into a real seminormed space `C`, the images `ι (u j)` converge in norm to
`ι u_inf`. -/
theorem tendsto_map_minNormElem_of_antitone {C : Type*} [SeminormedAddCommGroup C]
    [NormedSpace ℝ C] (ι : B →L[ℝ] C) {A : ℕ → Set B} (hanti : Antitone A)
    (hcl : ∀ j, IsClosed (A j)) (hconv : ∀ j, Convex ℝ (A j))
    {A_inf : Set B} (hne_inf : A_inf.Nonempty) (hcl_inf : IsClosed A_inf)
    (hconv_inf : Convex ℝ A_inf) (hA_inf : A_inf = ⋂ j, A j) :
    Tendsto (fun j ↦ ι (minNormElem (A j)
        (hne_inf.mono (hA_inf.trans_subset (iInter_subset A j))) (hcl j) (hconv j)))
      atTop (𝓝 (ι (minNormElem A_inf hne_inf hcl_inf hconv_inf))) :=
  (ι.continuous.tendsto _).comp
    (tendsto_minNormElem_of_antitone hanti hcl hconv hne_inf hcl_inf hconv_inf hA_inf)

end MinNormUniformConvex

section AffineConstraintsAndHilbert

/-- For any family of continuous linear maps `Φ : ∀ i : ι, B →L[ℝ] F i` into T1 topological spaces,
the affine constraint set `{u : B | ∀ i, Φ i u = y i}` is closed. -/
theorem isClosed_setOf_forall_clm_eq {B : Type*} [TopologicalSpace B] [AddCommMonoid B]
    [Module ℝ B] {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    [∀ i, T1Space (F i)] [∀ i, AddCommMonoid (F i)] [∀ i, Module ℝ (F i)]
    (Φ : ∀ i, B →L[ℝ] F i) (y : ∀ i, F i) :
    IsClosed {u : B | ∀ i, Φ i u = y i} := by
  have heq : {u : B | ∀ i, Φ i u = y i} = ⋂ i, Φ i ⁻¹' {y i} := by ext; simp
  exact heq ▸ isClosed_iInter fun i ↦ isClosed_singleton.preimage (Φ i).continuous

/-- For any family of continuous linear maps `Φ : ∀ i : ι, B →L[ℝ] F i`, the affine constraint set
`{u : B | ∀ i, Φ i u = y i}` is convex over `ℝ`. -/
theorem convex_setOf_forall_clm_eq {B : Type*} [TopologicalSpace B] [AddCommMonoid B]
    [Module ℝ B] {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]
    [∀ i, AddCommMonoid (F i)] [∀ i, Module ℝ (F i)]
    (Φ : ∀ i, B →L[ℝ] F i) (y : ∀ i, F i) :
    Convex ℝ {u : B | ∀ i, Φ i u = y i} := fun u hu v hv a b _ _ hab i ↦ by
  simp only [mem_ofPred_eq] at hu hv ⊢
  rw [map_add, map_smul, map_smul, hu i, hv i, ← add_smul, hab, one_smul]

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a real Hilbert space `H`, the minimum-norm element of a nonempty affine constraint set
`A = {u : H | ∀ i, Φ i u = y i}` is orthogonal to every `v : H` in the joint kernel
`∀ i, Φ i v = 0`. -/
theorem inner_minNormElem_eq_zero_of_forall_clm_eq_zero {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (Φ : ∀ i, H →L[ℝ] F i) (y : ∀ i, F i)
    (hne : {u : H | ∀ i, Φ i u = y i}.Nonempty) {v : H} (hv : ∀ i, Φ i v = 0) :
    ⟪minNormElem {u : H | ∀ i, Φ i u = y i} hne
      (isClosed_setOf_forall_clm_eq Φ y) (convex_setOf_forall_clm_eq Φ y), v⟫_ℝ = 0 := by
  set u₀ := minNormElem {u : H | ∀ i, Φ i u = y i} hne
    (isClosed_setOf_forall_clm_eq Φ y) (convex_setOf_forall_clm_eq Φ y)
  rcases eq_or_ne v 0 with rfl | hv0
  · exact inner_zero_right u₀
  · have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
    set t : ℝ := -⟪u₀, v⟫_ℝ / ‖v‖ ^ 2
    have hmem : u₀ + t • v ∈ {u : H | ∀ i, Φ i u = y i} := fun i ↦ by
      have hu₀ : Φ i u₀ = y i :=
        minNormElem_mem {u : H | ∀ i, Φ i u = y i} hne
          (isClosed_setOf_forall_clm_eq Φ y) (convex_setOf_forall_clm_eq Φ y) i
      rw [map_add, map_smul, hu₀, hv i, smul_zero, add_zero]
    have hle : ‖u₀‖ ^ 2 ≤ ‖u₀ + t • v‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_minNormElem_le hne (isClosed_setOf_forall_clm_eq Φ y)
          (convex_setOf_forall_clm_eq Φ y) hmem) 2
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hle
    have hquad : 0 ≤ 2 * (t * ⟪u₀, v⟫_ℝ) + t ^ 2 * ‖v‖ ^ 2 := by linarith
    have hcalc : 2 * (t * ⟪u₀, v⟫_ℝ) + t ^ 2 * ‖v‖ ^ 2 = -(⟪u₀, v⟫_ℝ ^ 2 / ‖v‖ ^ 2) := by
      dsimp [t]
      field_simp [hv_sq.ne']
      ring
    rw [hcalc] at hquad
    have hsq_le : ⟪u₀, v⟫_ℝ ^ 2 ≤ 0 := by
      have hdiv_le : ⟪u₀, v⟫_ℝ ^ 2 / ‖v‖ ^ 2 ≤ 0 := by linarith
      exact ((div_nonpos_iff.mp hdiv_le).resolve_left fun h ↦ absurd h.2 (not_le_of_gt hv_sq)).1
    exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))

/-- In a real Hilbert space `H`, an element `u : H` equals the minimum-norm solution of
`∀ i, Φ i u = y i` if and only if `u` satisfies the constraints and is orthogonal to the joint
kernel `{v : H | ∀ i, Φ i v = 0}`. -/
theorem eq_minNormElem_iff_mem_and_forall_inner_eq_zero {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (Φ : ∀ i, H →L[ℝ] F i) (y : ∀ i, F i)
    (hne : {u : H | ∀ i, Φ i u = y i}.Nonempty) {u : H} :
    u = minNormElem {w : H | ∀ i, Φ i w = y i} hne
        (isClosed_setOf_forall_clm_eq Φ y) (convex_setOf_forall_clm_eq Φ y) ↔
      (∀ i, Φ i u = y i) ∧ ∀ v : H, (∀ i, Φ i v = 0) → ⟪u, v⟫_ℝ = 0 := by
  refine ⟨fun hu ↦ hu ▸ ⟨minNormElem_mem _ hne _ _,
      fun v hv ↦ inner_minNormElem_eq_zero_of_forall_clm_eq_zero Φ y hne hv⟩,
    fun ⟨hu_mem, hu_orth⟩ ↦ eq_minNormElem_of_norm_le hne _ _ hu_mem ?_⟩
  set u₀ := minNormElem {w : H | ∀ i, Φ i w = y i} hne
    (isClosed_setOf_forall_clm_eq Φ y) (convex_setOf_forall_clm_eq Φ y)
  have horth : ⟪u, u₀ - u⟫_ℝ = 0 := hu_orth (u₀ - u) fun i ↦ by
    have hu₀ : Φ i u₀ = y i := minNormElem_mem _ hne _ _ i
    rw [map_sub, hu₀, hu_mem i, sub_self]
  have hpyth : ‖u₀‖ ^ 2 = ‖u‖ ^ 2 + ‖u₀ - u‖ ^ 2 := by
    calc ‖u₀‖ ^ 2 = ‖u + (u₀ - u)‖ ^ 2 := by rw [add_sub_cancel]
      _ = ‖u‖ ^ 2 + 2 * ⟪u, u₀ - u⟫_ℝ + ‖u₀ - u‖ ^ 2 := norm_add_sq_real u (u₀ - u)
      _ = ‖u‖ ^ 2 + ‖u₀ - u‖ ^ 2 := by rw [horth]; ring
  exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg u₀)).mp (by nlinarith [sq_nonneg ‖u₀ - u‖])

/-- Finite-constraint Hilbert-space coincidence: for `Φ : Fin n → StrongDual ℝ H` and
`y : Fin n → ℝ` with `A = {u : H | ∀ i : Fin n, Φ i u = y i}` nonempty, `minNormElem A ...` is the
unique norm minimizer on `A` and is orthogonal to `⋂ i, ker (Φ i)`. -/
theorem hilbert_minNormElem_affine_constraints {n : ℕ} (Φ : Fin n → StrongDual ℝ H)
    (y : Fin n → ℝ) (hne : {u : H | ∀ i : Fin n, Φ i u = y i}.Nonempty) :
    let hcl := isClosed_setOf_forall_clm_eq Φ y
    let hconv := convex_setOf_forall_clm_eq Φ y
    let u₀ := minNormElem {u : H | ∀ i : Fin n, Φ i u = y i} hne hcl hconv
    (∀ i : Fin n, Φ i u₀ = y i) ∧
      (∀ w : H, (∀ i : Fin n, Φ i w = y i) → ‖u₀‖ ≤ ‖w‖) ∧
      (∀ w : H, (∀ i : Fin n, Φ i w = y i) →
        (∀ z : H, (∀ i : Fin n, Φ i z = y i) → ‖w‖ ≤ ‖z‖) → w = u₀) ∧
      ∀ v : H, (∀ i : Fin n, Φ i v = 0) → ⟪u₀, v⟫_ℝ = 0 :=
  ⟨minNormElem_mem _ hne _ _,
    fun _ hw ↦ norm_minNormElem_le hne _ _ hw,
    fun _ hw hmin ↦ (eq_minNormElem_iff hne _ _).mpr ⟨hw, hmin⟩,
    fun _ hv ↦ inner_minNormElem_eq_zero_of_forall_clm_eq_zero Φ y hne hv⟩

end Hilbert

end AffineConstraintsAndHilbert

/-! ### Concrete non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Concrete element of `C1ClosureSpace (Metric.ball (0 : ℝ) 1)` given by `f(x) = x ^ 2` on the
unit interval `closure (Metric.ball (0 : ℝ) 1) = [-1, 1]`. -/
noncomputable def sqOnUnitBall : C1ClosureSpace (Metric.ball (0 : ℝ) 1) :=
  C1ClosureSpace.ofContDiffOn isOpen_ball
    ((isCompact_closedBall (0 : ℝ) 1).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall)
    (fun x : ℝ ↦ x ^ 2) (continuous_pow 2).continuousOn
    (by
      have hfd : fderiv ℝ (fun y : ℝ ↦ y ^ 2) =
          fun x : ℝ ↦ (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
        funext x
        have hd : HasFDerivAt (fun y : ℝ ↦ y ^ 2)
            ((2 * x ^ (2 - 1)) • ContinuousLinearMap.id ℝ ℝ) x := by
          simpa using (hasFDerivAt_id x).pow 2
        simpa using hd.fderiv
      exact hfd ▸ ((continuous_const.mul continuous_id).smul continuous_const).continuousOn)
    (fun x _ ↦ ((hasFDerivAt_id x).pow 2).differentiableAt)

@[simp, grind =] theorem sqOnUnitBall_val_apply (x : closure (Metric.ball (0 : ℝ) 1)) :
    sqOnUnitBall.val x = (x : ℝ) ^ 2 := by rfl

/-- Non-vacuity witness for `C1ClosureSpace` on `Metric.ball (0 : ℝ) 1` with `f(x) = x ^ 2`,
confirming interior and boundary evaluations and exact $\mathcal{C}^1$ norm `‖sqOnUnitBall‖ = 2`. -/
theorem exists_c1ClosureSpace_sqOnUnitBall_witness :
    ∃ (h0 : (0 : ℝ) ∈ closure (Metric.ball (0 : ℝ) 1))
      (h1 : (1 : ℝ) ∈ closure (Metric.ball (0 : ℝ) 1)),
      sqOnUnitBall.val ⟨0, h0⟩ = 0 ∧ sqOnUnitBall.val ⟨1, h1⟩ = 1 ∧
        sqOnUnitBall.deriv ⟨1, h1⟩ 1 = 2 ∧ ‖sqOnUnitBall‖ = 2 := by
  have hcl_eq : closure (Metric.ball (0 : ℝ) 1) = Metric.closedBall (0 : ℝ) 1 :=
    closure_ball (0 : ℝ) one_ne_zero
  have h0 : (0 : ℝ) ∈ closure (Metric.ball (0 : ℝ) 1) :=
    subset_closure (mem_ball_self zero_lt_one)
  have h1 : (1 : ℝ) ∈ closure (Metric.ball (0 : ℝ) 1) := by rw [hcl_eq]; simp
  have hderiv_apply (x : closure (Metric.ball (0 : ℝ) 1)) :
      sqOnUnitBall.deriv x = (2 * (x : ℝ)) • ContinuousLinearMap.id ℝ ℝ := by
    change fderiv ℝ (fun y : ℝ ↦ y ^ 2) (x : ℝ) = (2 * (x : ℝ)) • ContinuousLinearMap.id ℝ ℝ
    have hd : HasFDerivAt (fun y : ℝ ↦ y ^ 2)
        ((2 * (x : ℝ) ^ (2 - 1)) • ContinuousLinearMap.id ℝ ℝ) (x : ℝ) := by
      simpa using (hasFDerivAt_id (x : ℝ)).pow 2
    simpa using hd.fderiv
  have hval_le : ‖sqOnUnitBall.val‖ ≤ 1 := by
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun x ↦ ?_
    have hm : (x : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := hcl_eq ▸ x.2
    have hx : |(x : ℝ)| ≤ 1 := by simpa using hm
    rw [sqOnUnitBall_val_apply, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (x : ℝ), sq_abs (x : ℝ)]
  have hderiv_le : ‖sqOnUnitBall.deriv‖ ≤ 2 := by
    refine (BoundedContinuousFunction.norm_le zero_le_two).mpr fun x ↦ ?_
    have hm : (x : ℝ) ∈ Metric.closedBall (0 : ℝ) 1 := hcl_eq ▸ x.2
    have hx : |(x : ℝ)| ≤ 1 := by simpa using hm
    rw [hderiv_apply x, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two,
      ContinuousLinearMap.norm_id]
    linarith
  have hnorm_le : ‖sqOnUnitBall‖ ≤ 2 := max_le (hval_le.trans (by norm_num)) hderiv_le
  have hderiv_at_1 : sqOnUnitBall.deriv ⟨1, h1⟩ 1 = 2 := by rw [hderiv_apply ⟨1, h1⟩]; simp
  have h2_le_deriv1 : (2 : ℝ) ≤ ‖sqOnUnitBall.deriv ⟨1, h1⟩‖ := by
    have hop := (sqOnUnitBall.deriv ⟨1, h1⟩).le_opNorm (1 : ℝ)
    rwa [hderiv_at_1, Real.norm_of_nonneg zero_le_two, norm_one, mul_one] at hop
  have hnorm_ge : 2 ≤ ‖sqOnUnitBall‖ :=
    h2_le_deriv1.trans (sqOnUnitBall.norm_deriv_apply_le ⟨1, h1⟩)
  exact ⟨h0, h1, by simp, by simp, hderiv_at_1, le_antisymm hnorm_le hnorm_ge⟩

/-- Non-vacuity witness for `tendsto_minNormElem_of_antitone` on the infinite-dimensional Hilbert
space `lp (fun _ : ℕ ↦ ℝ) 2`: constraining coordinates `1 ≤ i ≤ j + 1` to equal `(1 / 2) ^ i`
while leaving coordinate `0` free produces a strictly decreasing sequence of closed convex sets
with infinite-codimension non-singleton intersection `A_inf`, strictly increasing minimum norms,
and strong convergence in `ℓ²(ℕ; ℝ)`. -/
theorem exists_lp_two_antitone_minNormElem_witness :
    ∃ (A : ℕ → Set (lp (fun _ : ℕ ↦ ℝ) 2)) (A_inf : Set (lp (fun _ : ℕ ↦ ℝ) 2))
      (hcl : ∀ j, IsClosed (A j)) (hconv : ∀ j, Convex ℝ (A j))
      (hne_inf : A_inf.Nonempty) (hcl_inf : IsClosed A_inf) (hconv_inf : Convex ℝ A_inf)
      (hA_inf : A_inf = ⋂ j, A j),
      Antitone A ∧ (∃ w₁ ∈ A_inf, ∃ w₂ ∈ A_inf, w₁ ≠ w₂) ∧
        StrictMono (fun j ↦ ‖minNormElem (A j)
          (hne_inf.mono (hA_inf.trans_subset (iInter_subset A j))) (hcl j) (hconv j)‖) ∧
        Tendsto (fun j ↦ minNormElem (A j)
            (hne_inf.mono (hA_inf.trans_subset (iInter_subset A j))) (hcl j) (hconv j))
          atTop (𝓝 (minNormElem A_inf hne_inf hcl_inf hconv_inf)) := by
  let coord (i : ℕ) : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 i (1 : ℝ))
  have hcoord_apply (i : ℕ) (u : lp (fun _ : ℕ ↦ ℝ) 2) : coord i u = u i := by
    simp [coord, InnerProductSpace.toDual_apply_apply, lp.inner_single_left]
  let g : ℕ → ℝ := fun i ↦ if i = 0 then 0 else (1 / 2 : ℝ) ^ i
  have hg_mem : Memℓp g 2 := by
    rw [memℓp_gen_iff zero_lt_two]
    have hgeom : Summable (fun i : ℕ ↦ ((1 / 4 : ℝ) ^ i)) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, g]
    split_ifs with hi
    · simp
    · rw [Real.norm_of_nonneg (by positivity), ← pow_mul, mul_comm, pow_mul]; norm_num
  let w₀ : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨g, hg_mem⟩
  let A (j : ℕ) : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
    {u | ∀ i : {k : ℕ // 1 ≤ k ∧ k ≤ j + 1}, coord i.1 u = (1 / 2 : ℝ) ^ i.1}
  let A_inf : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
    {u | ∀ i : {k : ℕ // 1 ≤ k}, coord i.1 u = (1 / 2 : ℝ) ^ i.1}
  have hcl (j : ℕ) : IsClosed (A j) :=
    isClosed_setOf_forall_clm_eq (fun i : {k : ℕ // 1 ≤ k ∧ k ≤ j + 1} ↦ coord i.1)
      (fun i ↦ (1 / 2 : ℝ) ^ i.1)
  have hconv (j : ℕ) : Convex ℝ (A j) :=
    convex_setOf_forall_clm_eq (fun i : {k : ℕ // 1 ≤ k ∧ k ≤ j + 1} ↦ coord i.1)
      (fun i ↦ (1 / 2 : ℝ) ^ i.1)
  have hcl_inf : IsClosed A_inf :=
    isClosed_setOf_forall_clm_eq (fun i : {k : ℕ // 1 ≤ k} ↦ coord i.1)
      (fun i ↦ (1 / 2 : ℝ) ^ i.1)
  have hconv_inf : Convex ℝ A_inf :=
    convex_setOf_forall_clm_eq (fun i : {k : ℕ // 1 ≤ k} ↦ coord i.1)
      (fun i ↦ (1 / 2 : ℝ) ^ i.1)
  have hw₀_mem : w₀ ∈ A_inf := fun ⟨i, hi⟩ ↦ by
    rw [hcoord_apply]
    change g i = (1 / 2 : ℝ) ^ i
    simp [g, Nat.ne_of_gt hi]
  have hne_inf : A_inf.Nonempty := ⟨w₀, hw₀_mem⟩
  have hanti : Antitone A := fun m n hmn u hu ⟨i, hi1, him⟩ ↦
    hu ⟨i, hi1, him.trans (Nat.add_le_add_right hmn 1)⟩
  have hA_inf : A_inf = ⋂ j, A j := by
    ext u
    simp only [A_inf, A, mem_ofPred_eq, mem_iInter, Subtype.forall, and_imp]
    exact ⟨fun hu j i hi1 _ ↦ hu i hi1, fun hu i hi1 ↦ hu i i hi1 (Nat.le_succ i)⟩
  let w₁ : lp (fun _ : ℕ ↦ ℝ) 2 := w₀ + lp.single 2 0 (1 : ℝ)
  have hw₁_mem : w₁ ∈ A_inf := fun ⟨i, hi⟩ ↦ by
    have hw₀i := hw₀_mem ⟨i, hi⟩
    rw [hcoord_apply] at hw₀i ⊢
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_single,
      Pi.single_eq_of_ne (Nat.ne_of_gt hi), add_zero, hw₀i]
  have hw_ne : w₀ ≠ w₁ := fun h ↦ by
    have h0 : coord 0 w₀ = coord 0 w₁ := congrArg (coord 0) h
    rw [hcoord_apply, hcoord_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_single,
      Pi.single_eq_same] at h0
    change g 0 = g 0 + 1 at h0
    linarith
  have hstrict : StrictMono (fun j ↦ ‖minNormElem (A j)
      (hne_inf.mono (hA_inf.trans_subset (iInter_subset A j))) (hcl j) (hconv j)‖) := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    let hne_j := hne_inf.mono (hA_inf.trans_subset (iInter_subset A j))
    let hne_s := hne_inf.mono (hA_inf.trans_subset (iInter_subset A (j + 1)))
    set u_j := minNormElem (A j) hne_j (hcl j) (hconv j)
    set u_s := minNormElem (A (j + 1)) hne_s (hcl (j + 1)) (hconv (j + 1))
    have hle : ‖u_j‖ ≤ ‖u_s‖ := norm_minNormElem_le hne_j (hcl j) (hconv j)
      (hanti (Nat.le_succ j) (minNormElem_mem (A (j + 1)) hne_s (hcl (j + 1)) (hconv (j + 1))))
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hus_eq : u_s = u_j := eq_minNormElem_of_norm_le hne_j (hcl j) (hconv j)
      (hanti (Nat.le_succ j) (minNormElem_mem (A (j + 1)) hne_s (hcl (j + 1)) (hconv (j + 1))))
      heq.symm.le
    have horth : ⟪u_j, lp.single 2 (j + 2) (1 : ℝ)⟫_ℝ = 0 := by
      refine inner_minNormElem_eq_zero_of_forall_clm_eq_zero
        (fun i : {k : ℕ // 1 ≤ k ∧ k ≤ j + 1} ↦ coord i.1) (fun i ↦ (1 / 2 : ℝ) ^ i.1) hne_j ?_
      rintro ⟨i, _, hij⟩
      have hne_i : i ≠ j + 2 := by omega
      rw [hcoord_apply, lp.coeFn_single, Pi.single_eq_of_ne hne_i]
    have huj_zero : u_j (j + 2) = 0 := by
      simpa [lp.inner_single_right] using horth
    have hus_val : u_s (j + 2) = (1 / 2 : ℝ) ^ (j + 2) := by
      have hm := minNormElem_mem (A (j + 1)) hne_s (hcl (j + 1)) (hconv (j + 1))
        ⟨j + 2, by omega, by omega⟩
      rwa [hcoord_apply] at hm
    rw [hus_eq, huj_zero] at hus_val
    exact absurd hus_val.symm (by positivity)
  exact ⟨A, A_inf, hcl, hconv, hne_inf, hcl_inf, hconv_inf, hA_inf, hanti,
    ⟨w₀, hw₀_mem, w₁, hw₁_mem, hw_ne⟩, hstrict,
    tendsto_minNormElem_of_antitone hanti hcl hconv hne_inf hcl_inf hconv_inf hA_inf⟩

end NonVacuityWitnesses

end Papers.arxiv_2407_07642
