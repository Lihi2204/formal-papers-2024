module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Emir Molina, "Generalized
   nonautonomous dynamics through groupoid morphisms", arXiv:2406.16887,
   https://arxiv.org/abs/2406.16887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16887.GroupoidCotranslation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Strong-Operator Differentiation on Banach Spaces and Cotranslations

This module develops the strong-operator-topology (`PointwiseConvergenceCLM`, `X →Lₚₜ[𝕜] X`)
differentiation calculus on Banach spaces, the densely defined operator space `𝕃_X`
(`LinearPMap`, `X →ₗ.[𝕜] X`), and the partial-derivative identities of Section 4 (Lemmas 4.1–4.5
and Corollary 4.6) of Néstor Jara and Emir Molina, *Generalized nonautonomous dynamics through
groupoid morphisms* (`arXiv:2406.16887`).

## Main declarations

- `Papers.arxiv_2406_16887.toSOTCLM`, `Papers.arxiv_2406_16887.IsSOTContinuous`:
  embedding of bounded linear operators `X →L[𝕜] X` into the strong operator topology
  `X →Lₚₜ[𝕜] X`.
- `Papers.arxiv_2406_16887.IsDenselyDefined`,
  `Papers.arxiv_2406_16887.toDenselyDefinedPMap`: densely defined linear operators `X →ₗ.[𝕜] X`.
- `Papers.arxiv_2406_16887.HasStrongDerivAt`,
  `Papers.arxiv_2406_16887.StrongDifferentiableAt`,
  `Papers.arxiv_2406_16887.strongDeriv`, `Papers.arxiv_2406_16887.strongDerivPMap`:
  strong operator derivatives via pointwise convergence on `X` (automatically bounded on Banach
  spaces by Banach–Steinhaus), together with their `LinearPMap` domain-derivative realizations.
- `Papers.arxiv_2406_16887.ZInv`: pointwise inverse in `(X →L[𝕜] X)ˣ`.
- `Papers.arxiv_2406_16887.strongPartialDeriv₁`,
  `Papers.arxiv_2406_16887.strongPartialDeriv₂`: strong partial derivatives `∂₁` and `∂₂`.
- `Papers.arxiv_2406_16887.strongPartialDeriv₁_ZInv`,
  `Papers.arxiv_2406_16887.strongPartialDeriv₂_ZInv`,
  `Papers.arxiv_2406_16887.strongPartialDeriv₁_cotranslation_of_at_zero`,
  `Papers.arxiv_2406_16887.strongPartialDeriv₂_cotranslation_of_at_zero`,
  `Papers.arxiv_2406_16887.strongPartialDeriv₁_cotranslation_of_partialDeriv₂`,
  `Papers.arxiv_2406_16887.cotranslation_strongDifferentiableAt_snd_iff`,
  `Papers.arxiv_2406_16887.cotranslation_strongDifferentiableAt_fst_iff`,
  `Papers.arxiv_2406_16887.cotranslation_strongDifferentiableAt_fst_of_snd`:
  Lemmas 4.1–4.5 and Corollary 4.6 in the strong operator topology.

## Source correspondence

- Section 4, lines 975–996: `toSOTCLM`, `IsSOTContinuous`, `IsDenselyDefined`,
  `strongPartialDeriv₁`, `strongPartialDeriv₂`, `ZInv`.
- Section 4, Lemma 4.1 (`\label{153}`, line 998): `strongDifferentiableAt_partial₁_ZInv`,
  `strongPartialDeriv₁_ZInv`, `strongPartialDeriv₁_ZInv_eq_cotranslation`.
- Section 4, Lemma 4.2 (`\label{171}`, line 1014): `strongDifferentiableAt_partial₂_ZInv`,
  `strongPartialDeriv₂_ZInv`, `strongPartialDeriv₂_ZInv_eq_cotranslation`.
- Section 4, Lemma 4.3 (line 1020): `hasStrongDerivAt_partial₁_cotranslation_of_at_zero`,
  `strongDifferentiableAt_partial₁_cotranslation_of_at_zero`,
  `strongPartialDeriv₁_cotranslation_of_at_zero`.
- Section 4, Lemma 4.4 (`\label{165}`, line 1048):
  `hasStrongDerivAt_partial₂_cotranslation_of_at_zero`,
  `strongDifferentiableAt_partial₂_cotranslation_of_at_zero`,
  `strongPartialDeriv₂_cotranslation_of_at_zero`.
- Section 4, Lemma 4.5 (`\label{147}`, line 1071):
  `hasStrongDerivAt_partial₁_cotranslation_of_snd`,
  `strongDifferentiableAt_partial₁_cotranslation_of_snd`,
  `strongPartialDeriv₁_cotranslation_of_partialDeriv₂`.
- Section 4, Corollary 4.6 (line 1095): `cotranslation_strongDifferentiableAt_snd_iff`,
  `cotranslation_strongDifferentiableAt_fst_iff`, `cotranslation_strongDifferentiableAt_fst_of_snd`.
-/

@[expose] public section

namespace Papers.arxiv_2406_16887

open Filter Topology

/-! ### 1. Strong operator topology (`PointwiseConvergenceCLM`) and `𝕃_X` (`LinearPMap`) -/

section SOTAndLinearPMap

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- View a bounded linear operator `T : X →L[𝕜] X` in the strong operator topology
`X →Lₚₜ[𝕜] X` (`PointwiseConvergenceCLM`). -/
def toSOTCLM (T : X →L[𝕜] X) : X →Lₚₜ[𝕜] X :=
  ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X X T

@[simp]
theorem toSOTCLM_apply (T : X →L[𝕜] X) (x : X) : (toSOTCLM T) x = T x :=
  rfl

@[simp]
theorem toSOTCLM_add (S T : X →L[𝕜] X) : toSOTCLM (S + T) = toSOTCLM S + toSOTCLM T :=
  rfl

@[simp]
theorem toSOTCLM_smul (c : 𝕜) (T : X →L[𝕜] X) : toSOTCLM (c • T) = c • toSOTCLM T :=
  rfl

/-- Continuity of an operator family `φ : α → (X →L[𝕜] X)` into the strong operator topology
`X →Lₚₜ[𝕜] X`. -/
def IsSOTContinuous {α : Type*} [TopologicalSpace α] (φ : α → (X →L[𝕜] X)) : Prop :=
  Continuous (fun a ↦ toSOTCLM (φ a))

theorem isSOTContinuous_iff_forall_continuous {α : Type*} [TopologicalSpace α]
    {φ : α → (X →L[𝕜] X)} :
    IsSOTContinuous φ ↔ ∀ x : X, Continuous (fun a ↦ φ a x) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ PointwiseConvergenceCLM.continuous_of_continuous_eval h⟩
  exact (PointwiseConvergenceCLM.evalCLM (RingHom.id 𝕜) X x).continuous.comp h

theorem Continuous.isSOTContinuous {α : Type*} [TopologicalSpace α] {φ : α → (X →L[𝕜] X)}
    (h : Continuous φ) : IsSOTContinuous φ :=
  (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (RingHom.id 𝕜) X X).continuous.comp h

/-- Predicate expressing that a partially defined linear operator `T : X →ₗ.[𝕜] X` is densely
defined (`T ∈ 𝕃_X`). -/
def IsDenselyDefined (T : X →ₗ.[𝕜] X) : Prop :=
  Dense (T.domain : Set X)

theorem isDenselyDefined_def (T : X →ₗ.[𝕜] X) :
    IsDenselyDefined T ↔ Dense (T.domain : Set X) :=
  Iff.rfl

/-- Canonical embedding of a bounded operator `T : X →L[𝕜] X` (`𝔹_X`) into `X →ₗ.[𝕜] X` (`𝕃_X`)
with full domain `⊤`. -/
def toDenselyDefinedPMap (T : X →L[𝕜] X) : X →ₗ.[𝕜] X :=
  T.toLinearMap.toPMap ⊤

@[simp]
theorem toDenselyDefinedPMap_domain (T : X →L[𝕜] X) : (toDenselyDefinedPMap T).domain = ⊤ :=
  rfl

@[simp]
theorem toDenselyDefinedPMap_apply (T : X →L[𝕜] X) (x : (toDenselyDefinedPMap T).domain) :
    toDenselyDefinedPMap T x = T x.1 :=
  rfl

theorem isDenselyDefined_toDenselyDefinedPMap (T : X →L[𝕜] X) :
    IsDenselyDefined (toDenselyDefinedPMap T) := by
  rw [isDenselyDefined_def, toDenselyDefinedPMap_domain]
  exact dense_univ

end SOTAndLinearPMap

/-! ### 2. Strong derivatives via pointwise limits and Banach–Steinhaus -/

section StrongDifferentiation

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Strong derivative `HasStrongDerivAt φ d t₀` in `𝔹_X = X →Lₚₜ[𝕜] X`, meaning
`HasDerivAt (fun t ↦ φ t x) (d x) t₀` for every `x : X`. -/
def HasStrongDerivAt (φ : 𝕜 → (X →L[𝕜] X)) (d : X →L[𝕜] X) (t₀ : 𝕜) : Prop :=
  ∀ x : X, HasDerivAt (fun t ↦ φ t x) (d x) t₀

/-- Equivalence between `HasStrongDerivAt φ d t₀` and convergence of difference quotients
`h⁻¹ • (φ (t₀ + h) - φ t₀)` to `d` in the strong operator topology `X →Lₚₜ[𝕜] X`. -/
theorem hasStrongDerivAt_iff_tendsto_sot {φ : 𝕜 → (X →L[𝕜] X)} {d : X →L[𝕜] X} {t₀ : 𝕜} :
    HasStrongDerivAt φ d t₀ ↔
      Tendsto (fun h : 𝕜 ↦ toSOTCLM (h⁻¹ • (φ (t₀ + h) - φ t₀))) (𝓝[≠] 0)
        (𝓝 (toSOTCLM d)) := by
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  refine forall_congr' fun x ↦ ?_
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp

theorem HasDerivAt.hasStrongDerivAt {φ : 𝕜 → (X →L[𝕜] X)} {d : X →L[𝕜] X} {t₀ : 𝕜}
    (h : HasDerivAt φ d t₀) : HasStrongDerivAt φ d t₀ := fun x ↦ by
  simpa only [map_zero, add_zero] using h.clm_apply (hasDerivAt_const t₀ x)

theorem HasStrongDerivAt.continuousAt_apply {φ : 𝕜 → (X →L[𝕜] X)} {d : X →L[𝕜] X} {t₀ : 𝕜}
    (h : HasStrongDerivAt φ d t₀) (x : X) : ContinuousAt (fun t ↦ φ t x) t₀ :=
  (h x).continuousAt

/-- Strong differentiability of `φ : 𝕜 → (X →L[𝕜] X)` at `t₀`: `t ↦ φ t x` is differentiable at
`t₀` for every `x : X`. -/
def StrongDifferentiableAt (φ : 𝕜 → (X →L[𝕜] X)) (t₀ : 𝕜) : Prop :=
  ∀ x : X, DifferentiableAt 𝕜 (fun t ↦ φ t x) t₀

theorem HasStrongDerivAt.strongDifferentiableAt {φ : 𝕜 → (X →L[𝕜] X)} {d : X →L[𝕜] X} {t₀ : 𝕜}
    (h : HasStrongDerivAt φ d t₀) : StrongDifferentiableAt φ t₀ :=
  fun x ↦ (h x).differentiableAt

theorem DifferentiableAt.strongDifferentiableAt {φ : 𝕜 → (X →L[𝕜] X)} {t₀ : 𝕜}
    (h : DifferentiableAt 𝕜 φ t₀) : StrongDifferentiableAt φ t₀ :=
  (HasDerivAt.hasStrongDerivAt h.hasDerivAt).strongDifferentiableAt

theorem HasStrongDerivAt.add {u v : 𝕜 → (X →L[𝕜] X)} {du dv : X →L[𝕜] X} {t₀ : 𝕜}
    (hu : HasStrongDerivAt u du t₀) (hv : HasStrongDerivAt v dv t₀) :
    HasStrongDerivAt (fun t ↦ u t + v t) (du + dv) t₀ :=
  fun x ↦ (hu x).add (hv x)

theorem HasStrongDerivAt.sub {u v : 𝕜 → (X →L[𝕜] X)} {du dv : X →L[𝕜] X} {t₀ : 𝕜}
    (hu : HasStrongDerivAt u du t₀) (hv : HasStrongDerivAt v dv t₀) :
    HasStrongDerivAt (fun t ↦ u t - v t) (du - dv) t₀ :=
  fun x ↦ (hu x).sub (hv x)

theorem HasStrongDerivAt.neg {u : 𝕜 → (X →L[𝕜] X)} {du : X →L[𝕜] X} {t₀ : 𝕜}
    (hu : HasStrongDerivAt u du t₀) :
    HasStrongDerivAt (fun t ↦ -u t) (-du) t₀ :=
  fun x ↦ (hu x).neg

theorem HasStrongDerivAt.const_mul {u : 𝕜 → (X →L[𝕜] X)} {du : X →L[𝕜] X} {t₀ : 𝕜}
    (c : X →L[𝕜] X) (hu : HasStrongDerivAt u du t₀) :
    HasStrongDerivAt (fun t ↦ c * u t) (c * du) t₀ := fun x ↦ by
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, zero_apply, zero_add] using
    (hasDerivAt_const t₀ c).clm_apply (hu x)

theorem HasStrongDerivAt.mul_const {u : 𝕜 → (X →L[𝕜] X)} {du : X →L[𝕜] X} {t₀ : 𝕜}
    (hu : HasStrongDerivAt u du t₀) (c : X →L[𝕜] X) :
    HasStrongDerivAt (fun t ↦ u t * c) (du * c) t₀ :=
  fun x ↦ hu (c x)

theorem HasStrongDerivAt.comp_add_const {φ : 𝕜 → (X →L[𝕜] X)} {d : X →L[𝕜] X} {t₀ c : 𝕜}
    (h : HasStrongDerivAt φ d (t₀ + c)) :
    HasStrongDerivAt (fun t ↦ φ (t + c)) d t₀ :=
  fun x ↦ (h x).comp_add_const t₀ c

theorem HasStrongDerivAt.comp_sub_const {φ : 𝕜 → (X →L[𝕜] X)} {d : X →L[𝕜] X} {t₀ c : 𝕜}
    (h : HasStrongDerivAt φ d (t₀ - c)) :
    HasStrongDerivAt (fun t ↦ φ (t - c)) d t₀ :=
  fun x ↦ (h x).comp_sub_const t₀ c

/-- Submodule of vectors `x : X` on which `t ↦ φ t x` is differentiable at `t₀`. -/
def strongDerivDomain (φ : 𝕜 → (X →L[𝕜] X)) (t₀ : 𝕜) : Submodule 𝕜 X where
  carrier := {x : X | DifferentiableAt 𝕜 (fun t ↦ φ t x) t₀}
  zero_mem' := by simp [differentiableAt_const]
  add_mem' {x y} hx hy := by
    change DifferentiableAt 𝕜 (fun t ↦ φ t (x + y)) t₀
    have hfun : (fun t ↦ φ t (x + y)) = (fun t ↦ φ t x) + (fun t ↦ φ t y) :=
      funext fun t ↦ (φ t).map_add x y
    rw [hfun]
    exact DifferentiableAt.add hx hy
  smul_mem' c {x} hx := by
    change DifferentiableAt 𝕜 (fun t ↦ φ t (c • x)) t₀
    have hfun : (fun t ↦ φ t (c • x)) = c • (fun t ↦ φ t x) :=
      funext fun t ↦ (φ t).map_smul c x
    rw [hfun]
    exact DifferentiableAt.const_smul hx c

@[simp]
theorem mem_strongDerivDomain_iff {φ : 𝕜 → (X →L[𝕜] X)} {t₀ : 𝕜} {x : X} :
    x ∈ strongDerivDomain φ t₀ ↔ DifferentiableAt 𝕜 (fun t ↦ φ t x) t₀ :=
  Iff.rfl

/-- Unbounded `LinearPMap` derivative `x ↦ deriv (fun t ↦ φ t x) t₀` defined on the domain
submodule `strongDerivDomain φ t₀`. -/
noncomputable def strongDerivPMap (φ : 𝕜 → (X →L[𝕜] X)) (t₀ : 𝕜) : X →ₗ.[𝕜] X where
  domain := strongDerivDomain φ t₀
  toFun :=
    { toFun := fun x ↦ deriv (fun t ↦ φ t x.1) t₀
      map_add' := fun x y ↦ by
        have hx : HasDerivAt (fun t ↦ φ t x.1) (deriv (fun t ↦ φ t x.1) t₀) t₀ :=
          (mem_strongDerivDomain_iff.mp x.2).hasDerivAt
        have hy : HasDerivAt (fun t ↦ φ t y.1) (deriv (fun t ↦ φ t y.1) t₀) t₀ :=
          (mem_strongDerivDomain_iff.mp y.2).hasDerivAt
        have hfun : (fun t ↦ φ t (x + y).1) = (fun t ↦ φ t x.1) + (fun t ↦ φ t y.1) :=
          funext fun t ↦ (φ t).map_add x.1 y.1
        have hxy : HasDerivAt (fun t ↦ φ t (x + y).1)
            (deriv (fun t ↦ φ t x.1) t₀ + deriv (fun t ↦ φ t y.1) t₀) t₀ := by
          rw [hfun]
          exact hx.add hy
        exact hxy.deriv
      map_smul' := fun c x ↦ by
        have hx : HasDerivAt (fun t ↦ φ t x.1) (deriv (fun t ↦ φ t x.1) t₀) t₀ :=
          (mem_strongDerivDomain_iff.mp x.2).hasDerivAt
        have hfun : (fun t ↦ φ t (c • x).1) = c • (fun t ↦ φ t x.1) :=
          funext fun t ↦ (φ t).map_smul c x.1
        have hcx : HasDerivAt (fun t ↦ φ t (c • x).1)
            (c • deriv (fun t ↦ φ t x.1) t₀) t₀ := by
          rw [hfun]
          exact hx.const_smul c
        simpa only [RingHom.id_apply] using hcx.deriv }

@[simp]
theorem strongDerivPMap_domain (φ : 𝕜 → (X →L[𝕜] X)) (t₀ : 𝕜) :
    (strongDerivPMap φ t₀).domain = strongDerivDomain φ t₀ :=
  rfl

@[simp]
theorem strongDerivPMap_apply (φ : 𝕜 → (X →L[𝕜] X)) (t₀ : 𝕜)
    (x : (strongDerivPMap φ t₀).domain) :
    strongDerivPMap φ t₀ x = deriv (fun t ↦ φ t x.1) t₀ :=
  rfl

theorem isDenselyDefined_strongDerivPMap_of_strongDifferentiableAt {φ : 𝕜 → (X →L[𝕜] X)}
    {t₀ : 𝕜} (h : StrongDifferentiableAt φ t₀) :
    IsDenselyDefined (strongDerivPMap φ t₀) := by
  rw [isDenselyDefined_def, strongDerivPMap_domain]
  have htop : strongDerivDomain φ t₀ = ⊤ := by
    ext x
    simp [h x]
  rw [htop]
  exact dense_univ

section BanachSpaceSOT

variable [CompleteSpace X]

/-- Any operator family `Q : 𝕜 → (X →L[𝕜] X)` converging strongly along `𝓝[≠] r₀` is locally
uniformly norm-bounded on a punctured neighborhood of `r₀`. -/
theorem exists_nhds_norm_le_of_tendsto_sot {Q : 𝕜 → (X →L[𝕜] X)} {L : X → X} {r₀ : 𝕜}
    (hQ : ∀ x : X, Tendsto (fun r ↦ Q r x) (𝓝[≠] r₀) (𝓝 (L x))) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : 𝕜, r ≠ r₀ → ‖r - r₀‖ < δ → ‖Q r‖ ≤ C := by
  by_contra hnot
  push Not at hnot
  have hchoice : ∀ n : ℕ, ∃ r : 𝕜, r ≠ r₀ ∧ ‖r - r₀‖ < 1 / ((n : ℝ) + 1) ∧ (n : ℝ) < ‖Q r‖ :=
    fun n ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity) n (Nat.cast_nonneg n)
  choose r hr_ne hr_dist hr_norm using hchoice
  have hr_lim : Tendsto r atTop (𝓝[≠] r₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
      Eventually.of_forall hr_ne⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact (hr_dist n).trans (hle.trans_lt hN)
  have hpt : ∀ x : X, ∃ C : ℝ, ∀ n : ℕ, ‖Q (r n) x‖ ≤ C := fun x ↦
    (Metric.isBounded_range_of_tendsto _ ((hQ x).comp hr_lim)).exists_norm_le.imp fun C hC n ↦
      hC _ (Set.mem_range_self n)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  obtain ⟨N, hNC⟩ := exists_nat_gt C
  exact absurd (hr_norm N) (not_lt.mpr ((hC N).trans hNC.le))

/-- Any operator family `f : 𝕜 → (X →L[𝕜] X)` strongly continuous at `r₀` is locally uniformly
norm-bounded on a neighborhood of `r₀`. -/
theorem exists_nhds_norm_le_of_continuousAt_sot {f : 𝕜 → (X →L[𝕜] X)} {r₀ : 𝕜}
    (hf : ∀ x : X, ContinuousAt (fun r ↦ f r x) r₀) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ r : 𝕜, ‖r - r₀‖ < δ → ‖f r‖ ≤ C := by
  obtain ⟨δ, hδ, C, hC, hbd⟩ :=
    exists_nhds_norm_le_of_tendsto_sot fun x ↦ (hf x).tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨δ, hδ, max C ‖f r₀‖, le_max_of_le_left hC, fun r hr ↦ ?_⟩
  rcases eq_or_ne r r₀ with rfl | hne
  · exact le_max_right _ _
  · exact (hbd r hne hr).trans (le_max_left _ _)

/-- By Banach–Steinhaus, a strong derivative existing everywhere on a Banach space `X` admits a
uniform operator-norm bound `‖deriv (fun t ↦ φ t x) t₀‖ ≤ C * ‖x‖`. -/
theorem exists_norm_bound_of_strongDifferentiableAt {φ : 𝕜 → (X →L[𝕜] X)} {t₀ : 𝕜}
    (h : StrongDifferentiableAt φ t₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖deriv (fun t ↦ φ t x) t₀‖ ≤ C * ‖x‖ := by
  let a : ℕ → 𝕜 := fun n ↦ RCLike.ofReal ((n : ℝ) + 1)⁻¹
  have ha_ne : ∀ n : ℕ, a n ≠ 0 := fun n ↦ by
    dsimp [a]
    exact RCLike.ofReal_ne_zero.mpr (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne'
  have ha_lim : Tendsto a atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ha_ne⟩
    have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    exact (RCLike.ofReal_zero (K := 𝕜)) ▸
      ((RCLike.continuous_ofReal : Continuous (RCLike.ofReal : ℝ → 𝕜)).tendsto 0).comp hreal
  let T : ℕ → (X →L[𝕜] X) := fun n ↦ (a n)⁻¹ • (φ (t₀ + a n) - φ t₀)
  have hT_lim : ∀ x : X, Tendsto (fun n ↦ T n x) atTop (𝓝 (deriv (fun t ↦ φ t x) t₀)) := by
    intro x
    have hsl : Tendsto (fun k : 𝕜 ↦ k⁻¹ • (φ (t₀ + k) x - φ t₀ x)) (𝓝[≠] 0)
        (𝓝 (deriv (fun t ↦ φ t x) t₀)) := by
      simpa using (hasDerivAt_iff_tendsto_slope_zero.mp (h x).hasDerivAt)
    exact hsl.comp ha_lim
  have hT_bd : ∀ x : X, ∃ C : ℝ, ∀ n : ℕ, ‖T n x‖ ≤ C := fun x ↦
    (Metric.isBounded_range_of_tendsto _ (hT_lim x)).exists_norm_le.imp fun C hC n ↦
      hC _ (Set.mem_range_self n)
  obtain ⟨C, hC⟩ := banach_steinhaus hT_bd
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  have hnorm_lim : Tendsto (fun n ↦ ‖T n x‖) atTop (𝓝 ‖deriv (fun t ↦ φ t x) t₀‖) :=
    (hT_lim x).norm
  have hle : ∀ n : ℕ, ‖T n x‖ ≤ max C 0 * ‖x‖ := fun n ↦
    (ContinuousLinearMap.le_opNorm (T n) x).trans
      (mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left _ _)) (norm_nonneg x))
  exact le_of_tendsto hnorm_lim (Eventually.of_forall hle)

/-- Bounded linear operator representing the strong derivative `strongDeriv φ t₀ : X →L[𝕜] X`
of a strongly differentiable family `φ : 𝕜 → (X →L[𝕜] X)` on a Banach space `X` (obtained via
Banach–Steinhaus; takes `0` when `¬ StrongDifferentiableAt φ t₀`). -/
noncomputable def strongDeriv (φ : 𝕜 → (X →L[𝕜] X)) (t₀ : 𝕜) : X →L[𝕜] X :=
  let _ := Classical.propDecidable
  if h : StrongDifferentiableAt φ t₀ then
    LinearMap.mkContinuous
      { toFun := fun x ↦ deriv (fun t ↦ φ t x) t₀
        map_add' := fun x y ↦ by
          have hfun : (fun t ↦ φ t (x + y)) = (fun t ↦ φ t x) + (fun t ↦ φ t y) :=
            funext fun t ↦ (φ t).map_add x y
          have hxy : HasDerivAt (fun t ↦ φ t (x + y))
              (deriv (fun t ↦ φ t x) t₀ + deriv (fun t ↦ φ t y) t₀) t₀ := by
            rw [hfun]
            exact (h x).hasDerivAt.add (h y).hasDerivAt
          exact hxy.deriv
        map_smul' := fun c x ↦ by
          have hfun : (fun t ↦ φ t (c • x)) = c • (fun t ↦ φ t x) :=
            funext fun t ↦ (φ t).map_smul c x
          have hcx : HasDerivAt (fun t ↦ φ t (c • x)) (c • deriv (fun t ↦ φ t x) t₀) t₀ := by
            rw [hfun]
            exact (h x).hasDerivAt.const_smul c
          simpa only [RingHom.id_apply] using hcx.deriv }
      (exists_norm_bound_of_strongDifferentiableAt h).choose
      (exists_norm_bound_of_strongDifferentiableAt h).choose_spec.2
  else 0

theorem strongDeriv_apply {φ : 𝕜 → (X →L[𝕜] X)} {t₀ : 𝕜}
    (h : StrongDifferentiableAt φ t₀) (x : X) :
    strongDeriv φ t₀ x = deriv (fun t ↦ φ t x) t₀ := by
  classical
  dsimp only [strongDeriv]
  split_ifs
  rfl

theorem StrongDifferentiableAt.hasStrongDerivAt {φ : 𝕜 → (X →L[𝕜] X)} {t₀ : 𝕜}
    (h : StrongDifferentiableAt φ t₀) : HasStrongDerivAt φ (strongDeriv φ t₀) t₀ := fun x ↦ by
  rw [strongDeriv_apply h x]
  exact (h x).hasDerivAt

theorem HasStrongDerivAt.strongDeriv_eq {φ : 𝕜 → (X →L[𝕜] X)} {d : X →L[𝕜] X} {t₀ : 𝕜}
    (h : HasStrongDerivAt φ d t₀) : strongDeriv φ t₀ = d := by
  ext x
  rw [strongDeriv_apply h.strongDifferentiableAt x]
  exact (h x).deriv

theorem strongDerivPMap_eq_toDenselyDefinedPMap {φ : 𝕜 → (X →L[𝕜] X)} {t₀ : 𝕜}
    (h : StrongDifferentiableAt φ t₀) :
    strongDerivPMap φ t₀ = toDenselyDefinedPMap (strongDeriv φ t₀) := by
  refine LinearPMap.ext ?_ ?_
  · ext x
    simp [h x]
  · intro x hx₁ hx₂
    rw [strongDerivPMap_apply, toDenselyDefinedPMap_apply, strongDeriv_apply h]

/-- Strong product rule on Banach spaces: if `u, v : 𝕜 → (X →L[𝕜] X)` have strong derivatives
`du, dv` at `t₀`, then `t ↦ u t * v t` has strong derivative `du * v t₀ + u t₀ * dv` at `t₀`. -/
theorem HasStrongDerivAt.mul {u v : 𝕜 → (X →L[𝕜] X)} {du dv : X →L[𝕜] X} {t₀ : 𝕜}
    (hu : HasStrongDerivAt u du t₀) (hv : HasStrongDerivAt v dv t₀) :
    HasStrongDerivAt (fun t ↦ u t * v t) (du * v t₀ + u t₀ * dv) t₀ := by
  obtain ⟨δ, hδ, C, hC, hbd⟩ := exists_nhds_norm_le_of_continuousAt_sot hu.continuousAt_apply
  intro x
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let y : 𝕜 → X := fun h ↦ h⁻¹ • (v (t₀ + h) x - v t₀ x)
  have hy_lim : Tendsto y (𝓝[≠] 0) (𝓝 (dv x)) := by
    simpa [y] using (hasDerivAt_iff_tendsto_slope_zero.mp (hv x))
  have hu_lim : Tendsto (fun h : 𝕜 ↦ u (t₀ + h) (dv x)) (𝓝[≠] 0) (𝓝 (u t₀ (dv x))) := by
    have hcont0 : ContinuousAt (fun h : 𝕜 ↦ u (t₀ + h) (dv x)) 0 := by
      have hc : ContinuousAt (fun t : 𝕜 ↦ u t (dv x)) (t₀ + 0) := by
        simpa [add_zero] using hu.continuousAt_apply (dv x)
      exact ContinuousAt.comp hc (continuousAt_const.add continuousAt_id)
    have ht0 := hcont0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : 𝕜) ≤ 𝓝 0)
    simpa [add_zero] using ht0
  have hterm1 : Tendsto (fun h : 𝕜 ↦ u (t₀ + h) (y h)) (𝓝[≠] 0) (𝓝 (u t₀ (dv x))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / (2 * (C + 1)) := by positivity
    have hev_ball : ∀ᶠ h : 𝕜 in 𝓝[≠] 0, ‖(t₀ + h) - t₀‖ < δ := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) hδ)] with h hh
      simpa [dist_zero_right] using hh
    filter_upwards [hev_ball, hy_lim.eventually (Metric.ball_mem_nhds _ hε2),
      hu_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with h hδh hyh huh
    rw [dist_eq_norm] at hyh huh ⊢
    have hC1 : ‖u (t₀ + h)‖ ≤ C := hbd (t₀ + h) hδh
    have hsub : u (t₀ + h) (y h) - u t₀ (dv x) =
        u (t₀ + h) (y h - dv x) + (u (t₀ + h) (dv x) - u t₀ (dv x)) := by
      rw [map_sub]
      abel
    have hprod_lt : C * ‖y h - dv x‖ ≤ C * (ε / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hyh.le hC
    have hε_half : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc
      ‖u (t₀ + h) (y h) - u t₀ (dv x)‖
          ≤ ‖u (t₀ + h) (y h - dv x)‖ + ‖u (t₀ + h) (dv x) - u t₀ (dv x)‖ := by
            rw [hsub]; exact norm_add_le _ _
      _ ≤ ‖u (t₀ + h)‖ * ‖y h - dv x‖ + ‖u (t₀ + h) (dv x) - u t₀ (dv x)‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖y h - dv x‖ + ‖u (t₀ + h) (dv x) - u t₀ (dv x)‖ := by
            gcongr
      _ ≤ C * (ε / (2 * (C + 1))) + ‖u (t₀ + h) (dv x) - u t₀ (dv x)‖ := by
            linarith
      _ < C * (ε / (2 * (C + 1))) + ε / 2 := by linarith
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have hterm2 : Tendsto (fun h : 𝕜 ↦ h⁻¹ • (u (t₀ + h) (v t₀ x) - u t₀ (v t₀ x))) (𝓝[≠] 0)
      (𝓝 (du (v t₀ x))) := by
    simpa using (hasDerivAt_iff_tendsto_slope_zero.mp (hu (v t₀ x)))
  have hsum : Tendsto
      (fun h : 𝕜 ↦ u (t₀ + h) (y h) + h⁻¹ • (u (t₀ + h) (v t₀ x) - u t₀ (v t₀ x)))
      (𝓝[≠] 0) (𝓝 ((du * v t₀ + u t₀ * dv) x)) := by
    simpa [add_comm] using hterm1.add hterm2
  refine hsum.congr' (Eventually.of_forall fun h ↦ ?_)
  dsimp only [y]
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_sub, ← smul_add]
  congr 1
  change u (t₀ + h) (v (t₀ + h) x) - u (t₀ + h) (v t₀ x) +
      (u (t₀ + h) (v t₀ x) - u t₀ (v t₀ x)) =
    (u (t₀ + h) * v (t₀ + h)) x - (u t₀ * v t₀) x
  simp only [mul_apply_eq_comp]
  abel

/-- Strong inverse differentiation rule on Banach spaces: if `t ↦ (u t).val` is strongly
differentiable at `t₀` and `t ↦ (u t)⁻¹.val` is strongly continuous at `t₀`, then
`t ↦ (u t)⁻¹.val` has strong derivative `- ((u t₀)⁻¹.val * d * (u t₀)⁻¹.val)` at `t₀`. -/
theorem hasStrongDerivAt_units_inv_of_continuousAt_sot {u : 𝕜 → (X →L[𝕜] X)ˣ} {d : X →L[𝕜] X}
    {t₀ : 𝕜} (hu : HasStrongDerivAt (fun t ↦ (u t).val) d t₀)
    (hinv_cont : ∀ x : X, ContinuousAt (fun t ↦ (u t)⁻¹.val x) t₀) :
    HasStrongDerivAt (fun t ↦ (u t)⁻¹.val) (- ((u t₀)⁻¹.val * d * (u t₀)⁻¹.val)) t₀ := by
  obtain ⟨δ, hδ, C, hC, hbd⟩ := exists_nhds_norm_le_of_continuousAt_sot hinv_cont
  intro x
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let y : X := (u t₀)⁻¹.val x
  let w : 𝕜 → X := fun h ↦ h⁻¹ • ((u (t₀ + h)).val y - (u t₀).val y)
  have hw_lim : Tendsto w (𝓝[≠] 0) (𝓝 (d y)) := by
    simpa [w] using (hasDerivAt_iff_tendsto_slope_zero.mp (hu y))
  have hinv_dy : Tendsto (fun h : 𝕜 ↦ (u (t₀ + h))⁻¹.val (d y)) (𝓝[≠] 0)
      (𝓝 ((u t₀)⁻¹.val (d y))) := by
    have hcont0 : ContinuousAt (fun h : 𝕜 ↦ (u (t₀ + h))⁻¹.val (d y)) 0 := by
      have hc : ContinuousAt (fun t : 𝕜 ↦ (u t)⁻¹.val (d y)) (t₀ + 0) := by
        simpa [add_zero] using hinv_cont (d y)
      exact ContinuousAt.comp hc (continuousAt_const.add continuousAt_id)
    have ht0 := hcont0.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : 𝕜) ≤ 𝓝 0)
    simpa [add_zero] using ht0
  have hmain : Tendsto (fun h : 𝕜 ↦ - ((u (t₀ + h))⁻¹.val (w h))) (𝓝[≠] 0)
      (𝓝 (- ((u t₀)⁻¹.val (d y)))) := by
    refine Tendsto.neg ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / (2 * (C + 1)) := by positivity
    have hev_ball : ∀ᶠ h : 𝕜 in 𝓝[≠] 0, ‖(t₀ + h) - t₀‖ < δ := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) hδ)] with h hh
      simpa [dist_zero_right] using hh
    filter_upwards [hev_ball, hw_lim.eventually (Metric.ball_mem_nhds _ hε2),
      hinv_dy.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with h hδh hwh huh
    rw [dist_eq_norm] at hwh huh ⊢
    have hC1 : ‖(u (t₀ + h))⁻¹.val‖ ≤ C := hbd (t₀ + h) hδh
    have hsub : (u (t₀ + h))⁻¹.val (w h) - (u t₀)⁻¹.val (d y) =
        (u (t₀ + h))⁻¹.val (w h - d y) + ((u (t₀ + h))⁻¹.val (d y) - (u t₀)⁻¹.val (d y)) := by
      rw [map_sub]
      abel
    have hprod_lt : C * ‖w h - d y‖ ≤ C * (ε / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left hwh.le hC
    have hε_half : C * (ε / (2 * (C + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc
      ‖(u (t₀ + h))⁻¹.val (w h) - (u t₀)⁻¹.val (d y)‖
          ≤ ‖(u (t₀ + h))⁻¹.val (w h - d y)‖ +
              ‖(u (t₀ + h))⁻¹.val (d y) - (u t₀)⁻¹.val (d y)‖ := by
            rw [hsub]; exact norm_add_le _ _
      _ ≤ ‖(u (t₀ + h))⁻¹.val‖ * ‖w h - d y‖ +
              ‖(u (t₀ + h))⁻¹.val (d y) - (u t₀)⁻¹.val (d y)‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖w h - d y‖ + ‖(u (t₀ + h))⁻¹.val (d y) - (u t₀)⁻¹.val (d y)‖ := by
            gcongr
      _ ≤ C * (ε / (2 * (C + 1))) + ‖(u (t₀ + h))⁻¹.val (d y) - (u t₀)⁻¹.val (d y)‖ := by
            linarith
      _ < C * (ε / (2 * (C + 1))) + ε / 2 := by linarith
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  refine hmain.congr' (Eventually.of_forall fun h ↦ ?_)
  dsimp only [w]
  rw [ContinuousLinearMap.map_smul, ← smul_neg]
  congr 1
  have hlhs : (u (t₀ + h))⁻¹.val ((u (t₀ + h)).val y) = y := by
    change ((u (t₀ + h))⁻¹ * (u (t₀ + h))).val y = y
    simp
  have hrhs : (u t₀).val y = x := by
    change ((u t₀) * (u t₀)⁻¹).val x = x
    simp
  rw [map_sub, hlhs, hrhs, neg_sub]

end BanachSpaceSOT

end StrongDifferentiation

/-! ### 3. Operator-unit bridges and Lemmas 4.1–4.5 & Corollary 4.6 -/

section OperatorUnitBridges

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Pointwise inverse `Z⁻¹(r, t) = (Z(r, t))⁻¹` of a unit-valued map `Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ`.
-/
def ZInv (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) : (X →L[𝕜] X)ˣ :=
  (Z r t)⁻¹

@[simp]
theorem ZInv_apply (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) : ZInv Z r t = (Z r t)⁻¹ :=
  rfl

/-- View a unit-valued two-parameter map `Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ` as taking values in
invertible continuous linear operators `X ≃L[𝕜] X`. -/
def cotranslationToCLE (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) : X ≃L[𝕜] X :=
  ContinuousLinearEquiv.unitsEquiv 𝕜 X (Z r t)

/-- View a two-parameter map `Z : 𝕜 → 𝕜 → (X ≃L[𝕜] X)` as taking values in `(X →L[𝕜] X)ˣ`. -/
def cotranslationOfCLE (Z : 𝕜 → 𝕜 → (X ≃L[𝕜] X)) (r t : 𝕜) : (X →L[𝕜] X)ˣ :=
  (ContinuousLinearEquiv.unitsEquiv 𝕜 X).symm (Z r t)

@[simp]
theorem cotranslationToCLE_coe (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) (r t : 𝕜) :
    (cotranslationToCLE Z r t : X →L[𝕜] X) = (Z r t).val :=
  rfl

@[simp]
theorem cotranslationOfCLE_val (Z : 𝕜 → 𝕜 → (X ≃L[𝕜] X)) (r t : 𝕜) :
    (cotranslationOfCLE Z r t).val = (Z r t : X →L[𝕜] X) :=
  rfl

theorem isCotranslation_cotranslationToCLE_iff (Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ) :
    IsCotranslation (G := Multiplicative 𝕜) (fun (r t : 𝕜) ↦ cotranslationToCLE Z r t) ↔
      IsCotranslation (G := Multiplicative 𝕜) Z := by
  refine ⟨fun h g a b ↦ ?_, fun h g a b ↦ ?_⟩
  · exact (ContinuousLinearEquiv.unitsEquiv 𝕜 X).injective (h g a b)
  · exact map_mul (ContinuousLinearEquiv.unitsEquiv 𝕜 X) (Z (a * g) b) (Z g a) ▸
      congrArg (ContinuousLinearEquiv.unitsEquiv 𝕜 X) (h g a b)

end OperatorUnitBridges

section CotranslationStrongPartial

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- First-coordinate strong derivative `∂₁ φ(r, t)` of `φ : 𝕜 → 𝕜 → (X →L[𝕜] X)` in `X →Lₚₜ[𝕜] X`.
-/
noncomputable def strongPartialDeriv₁ (φ : 𝕜 → 𝕜 → (X →L[𝕜] X)) (r t : 𝕜) : X →L[𝕜] X :=
  strongDeriv (fun u ↦ φ u t) r

/-- Second-coordinate strong derivative `∂₂ φ(r, t)` of `φ : 𝕜 → 𝕜 → (X →L[𝕜] X)` in
`X →Lₚₜ[𝕜] X`. -/
noncomputable def strongPartialDeriv₂ (φ : 𝕜 → 𝕜 → (X →L[𝕜] X)) (r t : 𝕜) : X →L[𝕜] X :=
  strongDeriv (fun s ↦ φ r s) t

@[simp]
theorem strongPartialDeriv₁_def (φ : 𝕜 → 𝕜 → (X →L[𝕜] X)) (r t : 𝕜) :
    strongPartialDeriv₁ φ r t = strongDeriv (fun u ↦ φ u t) r :=
  rfl

@[simp]
theorem strongPartialDeriv₂_def (φ : 𝕜 → 𝕜 → (X →L[𝕜] X)) (r t : 𝕜) :
    strongPartialDeriv₂ φ r t = strongDeriv (fun s ↦ φ r s) t :=
  rfl

omit [CompleteSpace X] in
private theorem continuousAt_sot_inv_fst {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val))
    (r₀ t : 𝕜) (x : X) :
    ContinuousAt (fun r ↦ (Z r t)⁻¹.val x) r₀ := by
  have heq : (fun r ↦ (Z r t)⁻¹.val x) = fun r ↦ (Z (t + r) (-t)).val x := by
    funext r
    have hinv : (Z r t)⁻¹ = Z (t + r) (-t) :=
      cotranslation_inv (G := Multiplicative 𝕜) hZ (Multiplicative.ofAdd r) (Multiplicative.ofAdd t)
    rw [hinv]
  rw [heq]
  have hc := (isSOTContinuous_iff_forall_continuous.mp hcont) x
  exact (hc.comp ((continuous_const.add continuous_id).prodMk continuous_const)).continuousAt

omit [CompleteSpace X] in
private theorem continuousAt_sot_inv_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val))
    (r t₀ : 𝕜) (x : X) :
    ContinuousAt (fun t ↦ (Z r t)⁻¹.val x) t₀ := by
  have heq : (fun t ↦ (Z r t)⁻¹.val x) = fun t ↦ (Z (t + r) (-t)).val x := by
    funext t
    have hinv : (Z r t)⁻¹ = Z (t + r) (-t) :=
      cotranslation_inv (G := Multiplicative 𝕜) hZ (Multiplicative.ofAdd r) (Multiplicative.ofAdd t)
    rw [hinv]
  rw [heq]
  have hc := (isSOTContinuous_iff_forall_continuous.mp hcont) x
  exact (hc.comp ((continuous_id.add continuous_const).prodMk continuous_neg)).continuousAt

/-- **Lemma 4.1**: for a strongly continuous cotranslation `Z`, if `r ↦ Z(r, t)`
is strongly differentiable at `r₀`, then `r ↦ Z⁻¹(r, t)` is strongly differentiable at `r₀` with
`∂₁ Z⁻¹(r₀, t) = - Z⁻¹(r₀, t) * ∂₁ Z(r₀, t) * Z⁻¹(r₀, t)`. -/
theorem hasStrongDerivAt_partial₁_ZInv {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)) {r₀ t : 𝕜}
    (hdiff : StrongDifferentiableAt (fun r ↦ (Z r t).val) r₀) :
    HasStrongDerivAt (fun r ↦ (ZInv Z r t).val)
      (- ((ZInv Z r₀ t).val * strongPartialDeriv₁ (fun r s ↦ (Z r s).val) r₀ t *
        (ZInv Z r₀ t).val)) r₀ :=
  hasStrongDerivAt_units_inv_of_continuousAt_sot hdiff.hasStrongDerivAt
    (continuousAt_sot_inv_fst hZ hcont r₀ t)

theorem strongDifferentiableAt_partial₁_ZInv {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)) {r₀ t : 𝕜}
    (hdiff : StrongDifferentiableAt (fun r ↦ (Z r t).val) r₀) :
    StrongDifferentiableAt (fun r ↦ (ZInv Z r t).val) r₀ :=
  (hasStrongDerivAt_partial₁_ZInv hZ hcont hdiff).strongDifferentiableAt

theorem strongPartialDeriv₁_ZInv {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)) {r₀ t : 𝕜}
    (hdiff : StrongDifferentiableAt (fun r ↦ (Z r t).val) r₀) :
    strongPartialDeriv₁ (fun r s ↦ (ZInv Z r s).val) r₀ t =
      - ((ZInv Z r₀ t).val *
        strongPartialDeriv₁ (fun r s ↦ (Z r s).val) r₀ t *
        (ZInv Z r₀ t).val) :=
  (hasStrongDerivAt_partial₁_ZInv hZ hcont hdiff).strongDeriv_eq

theorem strongPartialDeriv₁_ZInv_eq_cotranslation {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)) {r₀ t : 𝕜}
    (hdiff : StrongDifferentiableAt (fun r ↦ (Z r t).val) r₀) :
    strongPartialDeriv₁ (fun r s ↦ (ZInv Z r s).val) r₀ t =
      - ((Z (t + r₀) (-t)).val *
        strongPartialDeriv₁ (fun r s ↦ (Z r s).val) r₀ t *
        (Z (t + r₀) (-t)).val) := by
  rw [strongPartialDeriv₁_ZInv hZ hcont hdiff]
  have hinv : ZInv Z r₀ t = Z (t + r₀) (-t) :=
    cotranslation_inv (G := Multiplicative 𝕜) hZ (Multiplicative.ofAdd r₀) (Multiplicative.ofAdd t)
  rw [hinv]

/-- **Lemma 4.2**: for a strongly continuous cotranslation `Z`, if `t ↦ Z(r, t)`
is strongly differentiable at `t₀`, then `t ↦ Z⁻¹(r, t)` is strongly differentiable at `t₀` with
`∂₂ Z⁻¹(r, t₀) = - Z⁻¹(r, t₀) * ∂₂ Z(r, t₀) * Z⁻¹(r, t₀)`. -/
theorem hasStrongDerivAt_partial₂_ZInv {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)) {r t₀ : 𝕜}
    (hdiff : StrongDifferentiableAt (fun t ↦ (Z r t).val) t₀) :
    HasStrongDerivAt (fun t ↦ (ZInv Z r t).val)
      (- ((ZInv Z r t₀).val * strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r t₀ *
        (ZInv Z r t₀).val)) t₀ :=
  hasStrongDerivAt_units_inv_of_continuousAt_sot hdiff.hasStrongDerivAt
    (continuousAt_sot_inv_snd hZ hcont r t₀)

theorem strongDifferentiableAt_partial₂_ZInv {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)) {r t₀ : 𝕜}
    (hdiff : StrongDifferentiableAt (fun t ↦ (Z r t).val) t₀) :
    StrongDifferentiableAt (fun t ↦ (ZInv Z r t).val) t₀ :=
  (hasStrongDerivAt_partial₂_ZInv hZ hcont hdiff).strongDifferentiableAt

theorem strongPartialDeriv₂_ZInv {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)) {r t₀ : 𝕜}
    (hdiff : StrongDifferentiableAt (fun t ↦ (Z r t).val) t₀) :
    strongPartialDeriv₂ (fun u s ↦ (ZInv Z u s).val) r t₀ =
      - ((ZInv Z r t₀).val *
        strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r t₀ *
        (ZInv Z r t₀).val) :=
  (hasStrongDerivAt_partial₂_ZInv hZ hcont hdiff).strongDeriv_eq

theorem strongPartialDeriv₂_ZInv_eq_cotranslation {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)) {r t₀ : 𝕜}
    (hdiff : StrongDifferentiableAt (fun t ↦ (Z r t).val) t₀) :
    strongPartialDeriv₂ (fun u s ↦ (ZInv Z u s).val) r t₀ =
      - ((Z (t₀ + r) (-t₀)).val *
        strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r t₀ *
        (Z (t₀ + r) (-t₀)).val) := by
  rw [strongPartialDeriv₂_ZInv hZ hcont hdiff]
  have hinv : ZInv Z r t₀ = Z (t₀ + r) (-t₀) :=
    cotranslation_inv (G := Multiplicative 𝕜) hZ (Multiplicative.ofAdd r) (Multiplicative.ofAdd t₀)
  rw [hinv]

/-- **Lemma 4.3**: for a strongly continuous cotranslation `Z`, if `r ↦ Z(r, t)` is strongly
differentiable at `0` for all `t : 𝕜`, then it is strongly differentiable everywhere with
`∂₁ Z(r, t) = ∂₁ Z(0, t + r) * Z(r, -r) - Z(r, t) * ∂₁ Z(0, r) * Z(r, -r)`. -/
theorem hasStrongDerivAt_partial₁_cotranslation_of_at_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val))
    (hdiff : ∀ t : 𝕜, StrongDifferentiableAt (fun r ↦ (Z r t).val) 0) (r t : 𝕜) :
    HasStrongDerivAt (fun u ↦ (Z u t).val)
      (strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 (t + r) * (Z r (-r)).val -
        (Z r t).val * strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 r * (Z r (-r)).val) r := by
  have h1 : HasStrongDerivAt (fun h ↦ (Z h (t + r)).val)
      (strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 (t + r)) 0 :=
    (hdiff (t + r)).hasStrongDerivAt
  have h2 : HasStrongDerivAt (fun h ↦ (ZInv Z h r).val)
      (- ((ZInv Z 0 r).val *
        strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 r *
        (ZInv Z 0 r).val)) 0 :=
    hasStrongDerivAt_partial₁_ZInv hZ hcont (hdiff r)
  have hprod := h1.mul h2
  have hinv0 : (ZInv Z 0 r).val = (Z r (-r)).val := by
    have hinv_u : ZInv Z 0 r = Z (r + 0) (-r) :=
      cotranslation_inv (G := Multiplicative 𝕜) hZ (Multiplicative.ofAdd 0) (Multiplicative.ofAdd r)
    rw [add_zero] at hinv_u
    exact congrArg Units.val hinv_u
  have hshift0 : (Z 0 (t + r)).val * (ZInv Z 0 r).val = (Z r t).val := by
    have hs : Z (r + 0) t = Z 0 (t + r) * (Z 0 r)⁻¹ :=
      cotranslation_shift_left (G := Multiplicative 𝕜) hZ
        (Multiplicative.ofAdd 0) (Multiplicative.ofAdd r) (Multiplicative.ofAdd t)
    rw [add_zero] at hs
    exact (congrArg Units.val hs).symm
  have hfn : (fun h ↦ (Z h (t + r)).val * (ZInv Z h r).val) =
      (fun h ↦ (Z (r + h) t).val) := by
    funext h
    have hs : Z (r + h) t = Z h (t + r) * (Z h r)⁻¹ :=
      cotranslation_shift_left (G := Multiplicative 𝕜) hZ
        (Multiplicative.ofAdd h) (Multiplicative.ofAdd r) (Multiplicative.ofAdd t)
    exact (congrArg Units.val hs).symm
  have hval : strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 (t + r) * (ZInv Z 0 r).val +
      (Z 0 (t + r)).val *
        (- ((ZInv Z 0 r).val *
          strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 r *
          (ZInv Z 0 r).val)) =
      strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 (t + r) * (Z r (-r)).val -
        (Z r t).val * strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 r * (Z r (-r)).val := by
    rw [mul_neg, ← mul_assoc, ← mul_assoc, hshift0, hinv0, sub_eq_add_neg]
  rw [hfn, hval, ← sub_self r] at hprod
  intro x
  simpa [add_sub_cancel] using (hprod.comp_sub_const) x

theorem strongDifferentiableAt_partial₁_cotranslation_of_at_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val))
    (hdiff : ∀ t : 𝕜, StrongDifferentiableAt (fun r ↦ (Z r t).val) 0) (r t : 𝕜) :
    StrongDifferentiableAt (fun u ↦ (Z u t).val) r :=
  (hasStrongDerivAt_partial₁_cotranslation_of_at_zero hZ hcont hdiff r t).strongDifferentiableAt

theorem strongPartialDeriv₁_cotranslation_of_at_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val))
    (hdiff : ∀ t : 𝕜, StrongDifferentiableAt (fun r ↦ (Z r t).val) 0) (r t : 𝕜) :
    strongPartialDeriv₁ (fun u s ↦ (Z u s).val) r t =
      strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 (t + r) * (Z r (-r)).val -
        (Z r t).val * strongPartialDeriv₁ (fun u s ↦ (Z u s).val) 0 r * (Z r (-r)).val :=
  (hasStrongDerivAt_partial₁_cotranslation_of_at_zero hZ hcont hdiff r t).strongDeriv_eq

/-- **Lemma 4.4**: if `t ↦ Z(r, t)` is strongly differentiable at `0` for every
`r : 𝕜`, then it is strongly differentiable everywhere with
`∂₂ Z(r, t) = ∂₂ Z(r + t, 0) * Z(r, t)`. -/
theorem hasStrongDerivAt_partial₂_cotranslation_of_at_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hdiff : ∀ r : 𝕜, StrongDifferentiableAt (fun t ↦ (Z r t).val) 0) (r t : 𝕜) :
    HasStrongDerivAt (fun s ↦ (Z r s).val)
      (strongPartialDeriv₂ (fun u s ↦ (Z u s).val) (r + t) 0 * (Z r t).val) t := by
  have h0 : HasStrongDerivAt (fun h ↦ (Z (r + t) h).val * (Z r t).val)
      (strongPartialDeriv₂ (fun u s ↦ (Z u s).val) (r + t) 0 * (Z r t).val) 0 :=
    (hdiff (r + t)).hasStrongDerivAt.mul_const (Z r t).val
  have hfn : (fun h ↦ (Z (r + t) h).val * (Z r t).val) =
      (fun h ↦ (Z r (t + h)).val) := by
    funext h
    have hc : Z r (h + t) = Z (t + r) h * Z r t := hZ r t h
    rw [add_comm h t, add_comm t r] at hc
    exact (congrArg Units.val hc).symm
  rw [hfn, ← sub_self t] at h0
  intro x
  simpa [add_sub_cancel] using (h0.comp_sub_const) x

theorem strongDifferentiableAt_partial₂_cotranslation_of_at_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hdiff : ∀ r : 𝕜, StrongDifferentiableAt (fun t ↦ (Z r t).val) 0) (r t : 𝕜) :
    StrongDifferentiableAt (fun s ↦ (Z r s).val) t :=
  (hasStrongDerivAt_partial₂_cotranslation_of_at_zero hZ hdiff r t).strongDifferentiableAt

theorem strongPartialDeriv₂_cotranslation_of_at_zero {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hdiff : ∀ r : 𝕜, StrongDifferentiableAt (fun t ↦ (Z r t).val) 0) (r t : 𝕜) :
    strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r t =
      strongPartialDeriv₂ (fun u s ↦ (Z u s).val) (r + t) 0 * (Z r t).val :=
  (hasStrongDerivAt_partial₂_cotranslation_of_at_zero hZ hdiff r t).strongDeriv_eq

/-- **Lemma 4.5**: for a strongly continuous cotranslation `Z`, if `t ↦ Z(r, t)`
is strongly differentiable everywhere, then `r ↦ Z(r, t)` is strongly differentiable everywhere with
`∂₁ Z(r, t) = ∂₂ Z(r, t) - Z(r, t) * ∂₂ Z(r, 0)`. -/
theorem hasStrongDerivAt_partial₁_cotranslation_of_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val))
    (hdiff : ∀ r t : 𝕜, StrongDifferentiableAt (fun s ↦ (Z r s).val) t) (r t : 𝕜) :
    HasStrongDerivAt (fun u ↦ (Z u t).val)
      (strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r t -
        (Z r t).val * strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r 0) r := by
  let D : 𝕜 → (X →L[𝕜] X) := fun h ↦
    h⁻¹ • ((Z r (t + h)).val - (Z r t).val) -
      (Z r t).val * (h⁻¹ • ((Z r (0 + h)).val - (Z r 0).val))
  let L : X →L[𝕜] X :=
    strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r t -
      (Z r t).val * strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r 0
  have hD_lim : ∀ y : X, Tendsto (fun h : 𝕜 ↦ D h y) (𝓝[≠] 0) (𝓝 (L y)) := by
    intro y
    have h1 : Tendsto (fun h : 𝕜 ↦ h⁻¹ • ((Z r (t + h)).val y - (Z r t).val y))
        (𝓝[≠] 0) (𝓝 (strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r t y)) := by
      simpa using (hasDerivAt_iff_tendsto_slope_zero.mp ((hdiff r t).hasStrongDerivAt y))
    have h2 : Tendsto
        (fun h : 𝕜 ↦ (Z r t).val (h⁻¹ • ((Z r (0 + h)).val y - (Z r 0).val y)))
        (𝓝[≠] 0) (𝓝 ((Z r t).val (strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r 0 y))) := by
      have hsl : Tendsto (fun h : 𝕜 ↦ h⁻¹ • ((Z r (0 + h)).val y - (Z r 0).val y))
          (𝓝[≠] 0) (𝓝 (strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r 0 y)) := by
        simpa using (hasDerivAt_iff_tendsto_slope_zero.mp ((hdiff r 0).hasStrongDerivAt y))
      exact ((Z r t).val.continuous.tendsto _).comp hsl
    simpa [D, L] using h1.sub h2
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hbdD⟩ := exists_nhds_norm_le_of_tendsto_sot hD_lim
  intro x
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hz0 : (Z r 0)⁻¹.val x = x := by
    have hz : Z r 0 = 1 :=
      cotranslation_one_right (G := Multiplicative 𝕜) hZ (Multiplicative.ofAdd r)
    simp [hz]
  have hinv_x : Tendsto (fun h : 𝕜 ↦ (Z r h)⁻¹.val x) (𝓝[≠] 0) (𝓝 x) := by
    have hlim := (continuousAt_sot_inv_snd hZ hcont r 0 x).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : 𝕜) ≤ 𝓝 0)
    rwa [hz0] at hlim
  have hcomp_lim : Tendsto (fun h : 𝕜 ↦ D h ((Z r h)⁻¹.val x)) (𝓝[≠] 0) (𝓝 (L x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / (2 * (C₁ + 1)) := by positivity
    have hDx_lim := (hD_lim x).eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have hev_ball : ∀ᶠ h : 𝕜 in 𝓝[≠] 0, ‖h‖ < δ₁ := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : 𝕜) hδ₁)] with h hh
      simpa [dist_zero_right] using hh
    filter_upwards [hev_ball, self_mem_nhdsWithin,
      hinv_x.eventually (Metric.ball_mem_nhds x hε2), hDx_lim] with h hδh hne hxh hDx
    rw [dist_eq_norm] at hxh hDx ⊢
    have hCh : ‖D h‖ ≤ C₁ := hbdD h hne (by simpa using hδh)
    have hsub : D h ((Z r h)⁻¹.val x) - L x =
        D h ((Z r h)⁻¹.val x - x) + (D h x - L x) := by
      rw [map_sub]
      abel
    have hprod_lt : C₁ * ‖(Z r h)⁻¹.val x - x‖ ≤ C₁ * (ε / (2 * (C₁ + 1))) :=
      mul_le_mul_of_nonneg_left hxh.le hC₁
    have hε_half : C₁ * (ε / (2 * (C₁ + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc
      ‖D h ((Z r h)⁻¹.val x) - L x‖
          ≤ ‖D h ((Z r h)⁻¹.val x - x)‖ + ‖D h x - L x‖ := by
            rw [hsub]; exact norm_add_le _ _
      _ ≤ ‖D h‖ * ‖(Z r h)⁻¹.val x - x‖ + ‖D h x - L x‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₁ * ‖(Z r h)⁻¹.val x - x‖ + ‖D h x - L x‖ := by
            gcongr
      _ ≤ C₁ * (ε / (2 * (C₁ + 1))) + ‖D h x - L x‖ := by
            linarith
      _ < C₁ * (ε / (2 * (C₁ + 1))) + ε / 2 := by linarith
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  refine hcomp_lim.congr' (Eventually.of_forall fun h ↦ ?_)
  have hc : (Z r (t + h)).val = (Z (r + h) t).val * (Z r h).val := by
    have hcot : Z r (t + h) = Z (h + r) t * Z r h := hZ r h t
    rw [add_comm h r] at hcot
    exact congrArg Units.val hcot
  have hz0_val : (Z r 0).val = 1 :=
    congrArg Units.val (cotranslation_one_right (G := Multiplicative 𝕜) hZ (Multiplicative.ofAdd r))
  have hcancel : (Z r h).val * (Z r h)⁻¹.val = 1 := Units.mul_inv (Z r h)
  have halg : D h * (Z r h)⁻¹.val = h⁻¹ • ((Z (r + h) t).val - (Z r t).val) := by
    dsimp [D]
    rw [sub_mul, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_sub, sub_mul,
      mul_assoc ((Z r t).val), sub_mul, hc, zero_add, hz0_val,
      mul_assoc ((Z (r + h) t).val), hcancel, mul_one, one_mul, mul_sub, mul_one]
    congr 1
    abel
  change D h ((Z r h)⁻¹.val x) = h⁻¹ • ((Z (r + h) t).val x - (Z r t).val x)
  have heval := DFunLike.congr_fun halg x
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, smul_apply, sub_apply] using heval

theorem strongDifferentiableAt_partial₁_cotranslation_of_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val))
    (hdiff : ∀ r t : 𝕜, StrongDifferentiableAt (fun s ↦ (Z r s).val) t) (r t : 𝕜) :
    StrongDifferentiableAt (fun u ↦ (Z u t).val) r :=
  (hasStrongDerivAt_partial₁_cotranslation_of_snd hZ hcont hdiff r t).strongDifferentiableAt

theorem strongPartialDeriv₁_cotranslation_of_partialDeriv₂ {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val))
    (hdiff : ∀ r t : 𝕜, StrongDifferentiableAt (fun s ↦ (Z r s).val) t) (r t : 𝕜) :
    strongPartialDeriv₁ (fun u s ↦ (Z u s).val) r t =
      strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r t -
        (Z r t).val * strongPartialDeriv₂ (fun u s ↦ (Z u s).val) r 0 :=
  (hasStrongDerivAt_partial₁_cotranslation_of_snd hZ hcont hdiff r t).strongDeriv_eq

/-- **Corollary 4.6 (first equivalence)**: second-coordinate strong differentiability at `0` for
all `r` is equivalent to second-coordinate strong differentiability at all `(r, t)`. -/
theorem cotranslation_strongDifferentiableAt_snd_iff {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z) :
    (∀ r : 𝕜, StrongDifferentiableAt (fun t ↦ (Z r t).val) 0) ↔
      (∀ r t : 𝕜, StrongDifferentiableAt (fun s ↦ (Z r s).val) t) :=
  ⟨fun h r t ↦ strongDifferentiableAt_partial₂_cotranslation_of_at_zero hZ h r t,
   fun h r ↦ h r 0⟩

/-- **Corollary 4.6 (second equivalence)**: for a strongly continuous cotranslation `Z`,
first-coordinate strong differentiability at `0` for all `t` is equivalent to first-coordinate
strong differentiability at all `(r, t)`. -/
theorem cotranslation_strongDifferentiableAt_fst_iff {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val)) :
    (∀ t : 𝕜, StrongDifferentiableAt (fun r ↦ (Z r t).val) 0) ↔
      (∀ r t : 𝕜, StrongDifferentiableAt (fun u ↦ (Z u t).val) r) :=
  ⟨fun h r t ↦ strongDifferentiableAt_partial₁_cotranslation_of_at_zero hZ hcont h r t,
   fun h t ↦ h 0 t⟩

/-- **Corollary 4.6 (implication)**: for a strongly continuous cotranslation `Z`,
second-coordinate strong differentiability implies first-coordinate strong differentiability. -/
theorem cotranslation_strongDifferentiableAt_fst_of_snd {Z : 𝕜 → 𝕜 → (X →L[𝕜] X)ˣ}
    (hZ : IsCotranslation (G := Multiplicative 𝕜) Z)
    (hcont : IsSOTContinuous (Function.uncurry fun r t ↦ (Z r t).val))
    (h : ∀ r t : 𝕜, StrongDifferentiableAt (fun s ↦ (Z r s).val) t) :
    ∀ r t : 𝕜, StrongDifferentiableAt (fun u ↦ (Z u t).val) r :=
  fun r t ↦ strongDifferentiableAt_partial₁_cotranslation_of_snd hZ hcont h r t

end CotranslationStrongPartial

end Papers.arxiv_2406_16887
