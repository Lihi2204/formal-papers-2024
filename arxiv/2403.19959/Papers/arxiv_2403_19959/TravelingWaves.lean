module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kolade Adjibi, Allan Martinez, Miguel
   Mascorro, Carlos Montes, Tamer Oraby, Rita Sandoval, Erwin Suazo, "Exact Solutions of
   Stochastic Burgers-KdV Equation with variable coefficients", arXiv:2403.19959 (v1),
   https://arxiv.org/abs/2403.19959. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical Deterministic KdV–Burgers Equations and Exact Traveling-Wave Solutions

This module formalizes the deterministic partial differential equation predicates and exact
traveling-wave and dispersive wave profiles used in the stochastic reductions of
`arXiv:2403.19959v1`, proved completely under standard Lean axioms.

## Source correspondence

1. **Classical deterministic KdV–Burgers and linear KdV PDE predicates**
   (`SolvesDetKdVBurgers`, `SolvesDetKdVBurgersOn`, `SolvesDetLinearKdV`,
   `SolvesDetLinearKdVOn`): classical solutions of Eq. (3.1), Eq. (3.3), and the
   deterministic counterpart of Eq. (1.3), guarded with joint space-time `ContDiffOn ℝ 2`
   regularity and spatial `ContDiff ℝ 3` regularity so that no `deriv` is ever evaluated at a
   non-differentiable point.
2. **Spatial shift and affine-rescaling derivative lemmas** (`contDiff_shift_add`,
   `contDiff_const_mul_shift_add_const`, `deriv_shift_add`, `deriv2_shift_add`,
   `deriv3_shift_add`, `deriv_const_mul_shift_add_const`, `deriv2_const_mul_shift_add_const`,
   `deriv3_const_mul_shift_add_const`, `deriv_mul_const_field`, `deriv2_mul_const_field`,
   `deriv3_mul_const_field`): spatial chain-rule identities up to third order for random
   translations and affine scalings in Section 3 (Lemma 3 parts (1)–(2) and Proposition 1).
3. **Constant-coefficient KdV–Burgers traveling waves** (`sech`, `kdvBurgersPaperWave`,
   `kdvBurgersTravelingWave`): Remark 1 (lines 490–504) and Example 1 (lines 550–601). We prove:
   - `kdvBurgersTravelingWave_solvesDetKdVBurgers`: the repaired `sech²`/`tanh` traveling wave
     is an exact classical solution of `∂_t U = δ ∂_{xxx} U + μ ∂_{xx} U + β U ∂_x U` for all
     nonzero `δ, β` and arbitrary `μ`;
   - `kdvBurgersPaperWave_solves_negated`: the printed formula `(3.12)` equals
     `kdvBurgersTravelingWave (-δ) μ (-β)` and solves the opposite-sign convention
     `∂_t U = -δ ∂_{xxx} U + μ ∂_{xx} U - β U ∂_x U`;
   - `not_solvesDetKdVBurgers_kdvBurgersPaperWave`,
     `not_solvesDetKdVBurgersOn_example1_paperWave`, and `solvesDetKdVBurgers_example1_repaired`:
     concrete counterexamples to `(3.12)` and Example 1 as printed, paired with the exact
     `μ = 1 / 2` deterministic repair.
4. **Variable-coefficient Burgers profile** (`expBurgersWave`,
   `expBurgersWave_solvesDetKdVBurgers`): Example 3 (Eq. (3.32), lines 756–770), proving
   that `V(t, x) = 2 / (1 + exp(-1 - x - exp(t)))` solves
   `∂_t V = exp(t) ∂_{xx} V + exp(t) V ∂_x V` with initial profile `2 / (1 + exp(-2 - x))`.
5. **Dispersive linear KdV wave** (`linearKdVDispWave`,
   `linearKdVDispWave_solvesDetLinearKdV`): smooth, spatially bounded, non-constant exact
   solution of the constant-coefficient linear KdV equation for Eq. (1.3) and
   Proposition 1.
-/

public section

noncomputable section

open Set Function
open scoped ContDiff Topology

namespace Papers.arxiv_2403_19959

/-! ### 1. Classical deterministic KdV–Burgers and linear KdV PDE predicates -/

/-- Classical solution predicate for the variable-coefficient deterministic KdV–Burgers equation
`∂_t U = δ(t) ∂_{xxx} U + μ(t) ∂_{xx} U + β(t) U ∂_x U + α(t) ∂_x U + γ(t) U` on all of
`ℝ × ℝ`, bundling joint `C²` space-time regularity and spatial `C³` regularity at every time. -/
@[nolint defsWithUnderscore]
def SolvesDetKdVBurgers (δ μ β α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry U) ∧
  (∀ t : ℝ, ContDiff ℝ 3 (U t)) ∧
  ∀ t x : ℝ,
    deriv (fun s ↦ U s x) t =
      δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
      μ t * deriv (fun y ↦ deriv (U t) y) x +
      β t * U t x * deriv (U t) x +
      α t * deriv (U t) x +
      γ t * U t x

/-- Unapplied definitional characterization of `SolvesDetKdVBurgers`. -/
theorem solvesDetKdVBurgers_def :
    SolvesDetKdVBurgers = fun δ μ β α γ U ↦
      ContDiff ℝ 2 (Function.uncurry U) ∧
      (∀ t : ℝ, ContDiff ℝ 3 (U t)) ∧
      ∀ t x : ℝ,
        deriv (fun s ↦ U s x) t =
          δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
          μ t * deriv (fun y ↦ deriv (U t) y) x +
          β t * U t x * deriv (U t) x +
          α t * deriv (U t) x +
          γ t * U t x := by
  rfl

/-- Pointwise characterization of `SolvesDetKdVBurgers`. -/
@[simp]
theorem solvesDetKdVBurgers_iff (δ μ β α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesDetKdVBurgers δ μ β α γ U ↔
      ContDiff ℝ 2 (Function.uncurry U) ∧
      (∀ t : ℝ, ContDiff ℝ 3 (U t)) ∧
      ∀ t x : ℝ,
        deriv (fun s ↦ U s x) t =
          δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
          μ t * deriv (fun y ↦ deriv (U t) y) x +
          β t * U t x * deriv (U t) x +
          α t * deriv (U t) x +
          γ t * U t x :=
  Iff.rfl

/-- Joint `C²` space-time regularity extracted from `SolvesDetKdVBurgers`. -/
theorem SolvesDetKdVBurgers.contDiff_uncurry {δ μ β α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetKdVBurgers δ μ β α γ U) : ContDiff ℝ 2 (Function.uncurry U) :=
  h.1

/-- Spatial `C³` regularity at time `t` extracted from `SolvesDetKdVBurgers`. -/
theorem SolvesDetKdVBurgers.contDiff_space {δ μ β α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetKdVBurgers δ μ β α γ U) (t : ℝ) : ContDiff ℝ 3 (U t) :=
  h.2.1 t

/-- Pointwise KdV–Burgers PDE identity extracted from `SolvesDetKdVBurgers`. -/
theorem SolvesDetKdVBurgers.pde {δ μ β α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetKdVBurgers δ μ β α γ U) (t x : ℝ) :
    deriv (fun s ↦ U s x) t =
      δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
      μ t * deriv (fun y ↦ deriv (U t) y) x +
      β t * U t x * deriv (U t) x +
      α t * deriv (U t) x +
      γ t * U t x :=
  h.2.2 t x

private lemma exists_contDiff_extension_Icc {t₀ T : ℝ} {U : ℝ → ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_sub : Set.Icc t₀ T ⊆ s)
    (hU : ContDiffOn ℝ 2 (Function.uncurry U) (s ×ˢ Set.univ)) :
    ∃ U_ext : ℝ → ℝ → ℝ,
      ContDiff ℝ 2 (Function.uncurry U_ext) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ, U_ext t x = U t x) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ,
        deriv (fun r ↦ U_ext r x) t = deriv (fun r ↦ U r x) t) := by
  classical
  obtain ⟨U₁, hU₁_open, hsub₁, hcl₁⟩ :=
    normal_exists_closure_subset isClosed_Icc hs_open hs_sub
  obtain ⟨U₂, hU₂_open, hsub₂, hcl₂⟩ :=
    normal_exists_closure_subset isClosed_Icc hU₁_open hsub₁
  have hdisj_cut : Disjoint U₁ᶜ (closure U₂) := by
    rw [disjoint_left]
    intro x hx1 hx2
    exact hx1 (hcl₂ hx2)
  obtain ⟨χ, hχ_cd, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 2)
    hU₁_open.isClosed_compl isClosed_closure hdisj_cut
  let U_ext : ℝ → ℝ → ℝ := fun t x ↦ if t ∈ s then χ t * U t x else 0
  have hχ_one_U₂ : ∀ t ∈ U₂, χ t = 1 := fun t ht ↦ (hχ1 t).mp (subset_closure ht)
  have hχ_zero_compl : ∀ t ∈ (closure U₁)ᶜ, χ t = 0 :=
    fun t ht ↦ (hχ0 t).mp (fun h ↦ ht (subset_closure h))
  have h_eq_s : Set.EqOn (Function.uncurry U_ext)
      (fun p : ℝ × ℝ ↦ χ p.1 * Function.uncurry U p) (s ×ˢ Set.univ) := fun p hp ↦ by
    simp only [Function.uncurry, U_ext, hp.1, ↓reduceIte]
  have hUext_on_s : ContDiffOn ℝ 2 (Function.uncurry U_ext) (s ×ˢ Set.univ) :=
    (((hχ_cd.comp contDiff_fst).contDiffOn).mul hU).congr h_eq_s
  have h_eq_compl : Set.EqOn (Function.uncurry U_ext)
      (fun _ ↦ (0 : ℝ)) ((closure U₁)ᶜ ×ˢ Set.univ) := fun p hp ↦ by
    dsimp only [Function.uncurry, U_ext]
    split_ifs
    · simp [hχ_zero_compl p.1 hp.1]
    · rfl
  have hUext_on_compl : ContDiffOn ℝ 2 (Function.uncurry U_ext) ((closure U₁)ᶜ ×ˢ univ) :=
    (contDiffOn_const (c := (0 : ℝ))).congr h_eq_compl
  have hUext_cd : ContDiff ℝ 2 (Function.uncurry U_ext) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.1 ∈ s
    · exact hUext_on_s.contDiffAt ((hs_open.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
    · have hp_compl : p.1 ∈ (closure U₁)ᶜ := fun h ↦ hp (hcl₁ h)
      exact hUext_on_compl.contDiffAt
        ((isClosed_closure.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hp_compl, mem_univ _⟩)
  refine ⟨U_ext, hUext_cd, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hts : t ∈ s := hs_sub ht
    have htχ : χ t = 1 := hχ_one_U₂ t (hsub₂ ht)
    simp only [U_ext, hts, ↓reduceIte, htχ, one_mul]
  · have hev : (fun r ↦ U_ext r x) =ᶠ[𝓝 t] fun r ↦ U r x := by
      filter_upwards [(hU₂_open.inter hs_open).mem_nhds ⟨hsub₂ ht, hs_sub ht⟩] with r hr
      simp only [U_ext, hr.2, ↓reduceIte, hχ_one_U₂ r hr.1, one_mul]
    exact hev.deriv_eq

/-- Classical solution predicate for the variable-coefficient deterministic KdV–Burgers equation
on the compact time interval `[t₀, T]` and all `x ∈ ℝ`, bundling joint `C²` space-time
regularity on an open neighborhood `s ×ˢ ℝ` of `[t₀, T] ×ˢ ℝ` and spatial `C³` regularity on
`[t₀, T]`. -/
@[nolint defsWithUnderscore]
def SolvesDetKdVBurgersOn (t₀ T : ℝ) (δ μ β α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  (∃ s : Set ℝ, IsOpen s ∧ Set.Icc t₀ T ⊆ s ∧
    ContDiffOn ℝ 2 (Function.uncurry U) (s ×ˢ Set.univ)) ∧
  (∀ t ∈ Set.Icc t₀ T, ContDiff ℝ 3 (U t)) ∧
  ∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ,
    deriv (fun s ↦ U s x) t =
      δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
      μ t * deriv (fun y ↦ deriv (U t) y) x +
      β t * U t x * deriv (U t) x +
      α t * deriv (U t) x +
      γ t * U t x

/-- Unapplied definitional characterization of `SolvesDetKdVBurgersOn`. -/
theorem solvesDetKdVBurgersOn_def :
    SolvesDetKdVBurgersOn = fun t₀ T δ μ β α γ U ↦
      (∃ s : Set ℝ, IsOpen s ∧ Set.Icc t₀ T ⊆ s ∧
        ContDiffOn ℝ 2 (Function.uncurry U) (s ×ˢ Set.univ)) ∧
      (∀ t ∈ Set.Icc t₀ T, ContDiff ℝ 3 (U t)) ∧
      ∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ,
        deriv (fun s ↦ U s x) t =
          δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
          μ t * deriv (fun y ↦ deriv (U t) y) x +
          β t * U t x * deriv (U t) x +
          α t * deriv (U t) x +
          γ t * U t x := by
  rfl

/-- Pointwise characterization of `SolvesDetKdVBurgersOn`. -/
@[simp]
theorem solvesDetKdVBurgersOn_iff (t₀ T : ℝ) (δ μ β α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesDetKdVBurgersOn t₀ T δ μ β α γ U ↔
      (∃ s : Set ℝ, IsOpen s ∧ Set.Icc t₀ T ⊆ s ∧
        ContDiffOn ℝ 2 (Function.uncurry U) (s ×ˢ Set.univ)) ∧
      (∀ t ∈ Set.Icc t₀ T, ContDiff ℝ 3 (U t)) ∧
      ∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ,
        deriv (fun s ↦ U s x) t =
          δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
          μ t * deriv (fun y ↦ deriv (U t) y) x +
          β t * U t x * deriv (U t) x +
          α t * deriv (U t) x +
          γ t * U t x :=
  Iff.rfl

/-- Joint `C²` space-time regularity on `[t₀, T] × ℝ` extracted from `SolvesDetKdVBurgersOn`. -/
theorem SolvesDetKdVBurgersOn.contDiff_uncurry {t₀ T : ℝ} {δ μ β α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetKdVBurgersOn t₀ T δ μ β α γ U) :
    ContDiffOn ℝ 2 (Function.uncurry U) (Set.Icc t₀ T ×ˢ Set.univ) :=
  let ⟨_, _, hs_sub, hU⟩ := h.1
  hU.mono (Set.prod_mono_left hs_sub)

/-- Joint `C²` space-time regularity on an open neighborhood of `[t₀, T] × ℝ` extracted from
`SolvesDetKdVBurgersOn`. -/
theorem SolvesDetKdVBurgersOn.contDiffOn_uncurry {t₀ T : ℝ} {δ μ β α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetKdVBurgersOn t₀ T δ μ β α γ U) :
    ∃ s : Set ℝ, IsOpen s ∧ Set.Icc t₀ T ⊆ s ∧
      ContDiffOn ℝ 2 (Function.uncurry U) (s ×ˢ Set.univ) :=
  h.1

/-- Global `C²` space-time cutoff extension agreeing with `U` and its time derivative on
`[t₀, T] × ℝ`, extracted from `SolvesDetKdVBurgersOn`. -/
theorem SolvesDetKdVBurgersOn.exists_contDiff_extension {t₀ T : ℝ} {δ μ β α γ : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} (h : SolvesDetKdVBurgersOn t₀ T δ μ β α γ U) :
    ∃ U_ext : ℝ → ℝ → ℝ,
      ContDiff ℝ 2 (Function.uncurry U_ext) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ, U_ext t x = U t x) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ,
        deriv (fun r ↦ U_ext r x) t = deriv (fun r ↦ U r x) t) := by
  obtain ⟨s, hs_open, hs_sub, hU⟩ := h.1
  exact exists_contDiff_extension_Icc hs_open hs_sub hU

/-- Spatial `C³` regularity at time `t ∈ [t₀, T]` extracted from `SolvesDetKdVBurgersOn`. -/
theorem SolvesDetKdVBurgersOn.contDiff_space {t₀ T : ℝ} {δ μ β α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetKdVBurgersOn t₀ T δ μ β α γ U) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    ContDiff ℝ 3 (U t) :=
  h.2.1 t ht

/-- Pointwise KdV–Burgers PDE identity on `[t₀, T]` extracted from `SolvesDetKdVBurgersOn`. -/
theorem SolvesDetKdVBurgersOn.pde {t₀ T : ℝ} {δ μ β α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetKdVBurgersOn t₀ T δ μ β α γ U) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) (x : ℝ) :
    deriv (fun s ↦ U s x) t =
      δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
      μ t * deriv (fun y ↦ deriv (U t) y) x +
      β t * U t x * deriv (U t) x +
      α t * deriv (U t) x +
      γ t * U t x :=
  h.2.2 t ht x

/-- Every global classical solution of the deterministic KdV–Burgers equation restricts to a
classical solution on any time interval `[t₀, T]`. -/
theorem SolvesDetKdVBurgers.solvesDetKdVBurgersOn {δ μ β α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetKdVBurgers δ μ β α γ U) (t₀ T : ℝ) :
    SolvesDetKdVBurgersOn t₀ T δ μ β α γ U :=
  ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, h.1.contDiffOn⟩,
    fun t _ ↦ h.2.1 t, fun t _ x ↦ h.2.2 t x⟩

/-- Classical solution predicate for the variable-coefficient linear KdV equation
`∂_t U = δ(t) ∂_{xxx} U + μ(t) ∂_{xx} U + α(t) ∂_x U + γ(t) U` on all of `ℝ × ℝ`, bundling
joint `C²` space-time regularity and spatial `C³` regularity. -/
@[nolint defsWithUnderscore]
def SolvesDetLinearKdV (δ μ α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry U) ∧
  (∀ t : ℝ, ContDiff ℝ 3 (U t)) ∧
  ∀ t x : ℝ,
    deriv (fun s ↦ U s x) t =
      δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
      μ t * deriv (fun y ↦ deriv (U t) y) x +
      α t * deriv (U t) x +
      γ t * U t x

/-- Unapplied definitional characterization of `SolvesDetLinearKdV`. -/
theorem solvesDetLinearKdV_def :
    SolvesDetLinearKdV = fun δ μ α γ U ↦
      ContDiff ℝ 2 (Function.uncurry U) ∧
      (∀ t : ℝ, ContDiff ℝ 3 (U t)) ∧
      ∀ t x : ℝ,
        deriv (fun s ↦ U s x) t =
          δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
          μ t * deriv (fun y ↦ deriv (U t) y) x +
          α t * deriv (U t) x +
          γ t * U t x := by
  rfl

/-- Pointwise characterization of `SolvesDetLinearKdV`. -/
@[simp]
theorem solvesDetLinearKdV_iff (δ μ α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesDetLinearKdV δ μ α γ U ↔
      ContDiff ℝ 2 (Function.uncurry U) ∧
      (∀ t : ℝ, ContDiff ℝ 3 (U t)) ∧
      ∀ t x : ℝ,
        deriv (fun s ↦ U s x) t =
          δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
          μ t * deriv (fun y ↦ deriv (U t) y) x +
          α t * deriv (U t) x +
          γ t * U t x :=
  Iff.rfl

/-- Joint `C²` space-time regularity extracted from `SolvesDetLinearKdV`. -/
theorem SolvesDetLinearKdV.contDiff_uncurry {δ μ α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetLinearKdV δ μ α γ U) : ContDiff ℝ 2 (Function.uncurry U) :=
  h.1

/-- Spatial `C³` regularity at time `t` extracted from `SolvesDetLinearKdV`. -/
theorem SolvesDetLinearKdV.contDiff_space {δ μ α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetLinearKdV δ μ α γ U) (t : ℝ) : ContDiff ℝ 3 (U t) :=
  h.2.1 t

/-- Pointwise linear KdV PDE identity extracted from `SolvesDetLinearKdV`. -/
theorem SolvesDetLinearKdV.pde {δ μ α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetLinearKdV δ μ α γ U) (t x : ℝ) :
    deriv (fun s ↦ U s x) t =
      δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
      μ t * deriv (fun y ↦ deriv (U t) y) x +
      α t * deriv (U t) x +
      γ t * U t x :=
  h.2.2 t x

/-- Classical solution predicate for the variable-coefficient linear KdV equation on `[t₀, T]`
and all `x ∈ ℝ`, bundling joint `C²` space-time regularity on an open neighborhood `s ×ˢ ℝ` of
`[t₀, T] ×ˢ ℝ` and spatial `C³` regularity on `[t₀, T]`. -/
@[nolint defsWithUnderscore]
def SolvesDetLinearKdVOn (t₀ T : ℝ) (δ μ α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  (∃ s : Set ℝ, IsOpen s ∧ Set.Icc t₀ T ⊆ s ∧
    ContDiffOn ℝ 2 (Function.uncurry U) (s ×ˢ Set.univ)) ∧
  (∀ t ∈ Set.Icc t₀ T, ContDiff ℝ 3 (U t)) ∧
  ∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ,
    deriv (fun s ↦ U s x) t =
      δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
      μ t * deriv (fun y ↦ deriv (U t) y) x +
      α t * deriv (U t) x +
      γ t * U t x

/-- Unapplied definitional characterization of `SolvesDetLinearKdVOn`. -/
theorem solvesDetLinearKdVOn_def :
    SolvesDetLinearKdVOn = fun t₀ T δ μ α γ U ↦
      (∃ s : Set ℝ, IsOpen s ∧ Set.Icc t₀ T ⊆ s ∧
        ContDiffOn ℝ 2 (Function.uncurry U) (s ×ˢ Set.univ)) ∧
      (∀ t ∈ Set.Icc t₀ T, ContDiff ℝ 3 (U t)) ∧
      ∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ,
        deriv (fun s ↦ U s x) t =
          δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
          μ t * deriv (fun y ↦ deriv (U t) y) x +
          α t * deriv (U t) x +
          γ t * U t x := by
  rfl

/-- Pointwise characterization of `SolvesDetLinearKdVOn`. -/
@[simp]
theorem solvesDetLinearKdVOn_iff (t₀ T : ℝ) (δ μ α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesDetLinearKdVOn t₀ T δ μ α γ U ↔
      (∃ s : Set ℝ, IsOpen s ∧ Set.Icc t₀ T ⊆ s ∧
        ContDiffOn ℝ 2 (Function.uncurry U) (s ×ˢ Set.univ)) ∧
      (∀ t ∈ Set.Icc t₀ T, ContDiff ℝ 3 (U t)) ∧
      ∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ,
        deriv (fun s ↦ U s x) t =
          δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
          μ t * deriv (fun y ↦ deriv (U t) y) x +
          α t * deriv (U t) x +
          γ t * U t x :=
  Iff.rfl

/-- Joint `C²` space-time regularity on `[t₀, T] × ℝ` extracted from `SolvesDetLinearKdVOn`. -/
theorem SolvesDetLinearKdVOn.contDiff_uncurry {t₀ T : ℝ} {δ μ α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetLinearKdVOn t₀ T δ μ α γ U) :
    ContDiffOn ℝ 2 (Function.uncurry U) (Set.Icc t₀ T ×ˢ Set.univ) :=
  let ⟨_, _, hs_sub, hU⟩ := h.1
  hU.mono (Set.prod_mono_left hs_sub)

/-- Joint `C²` space-time regularity on an open neighborhood of `[t₀, T] × ℝ` extracted from
`SolvesDetLinearKdVOn`. -/
theorem SolvesDetLinearKdVOn.contDiffOn_uncurry {t₀ T : ℝ} {δ μ α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetLinearKdVOn t₀ T δ μ α γ U) :
    ∃ s : Set ℝ, IsOpen s ∧ Set.Icc t₀ T ⊆ s ∧
      ContDiffOn ℝ 2 (Function.uncurry U) (s ×ˢ Set.univ) :=
  h.1

/-- Global `C²` space-time cutoff extension agreeing with `U` and its time derivative on
`[t₀, T] × ℝ`, extracted from `SolvesDetLinearKdVOn`. -/
theorem SolvesDetLinearKdVOn.exists_contDiff_extension {t₀ T : ℝ} {δ μ α γ : ℝ → ℝ}
    {U : ℝ → ℝ → ℝ} (h : SolvesDetLinearKdVOn t₀ T δ μ α γ U) :
    ∃ U_ext : ℝ → ℝ → ℝ,
      ContDiff ℝ 2 (Function.uncurry U_ext) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ, U_ext t x = U t x) ∧
      (∀ t ∈ Set.Icc t₀ T, ∀ x : ℝ,
        deriv (fun r ↦ U_ext r x) t = deriv (fun r ↦ U r x) t) := by
  obtain ⟨s, hs_open, hs_sub, hU⟩ := h.1
  exact exists_contDiff_extension_Icc hs_open hs_sub hU

/-- Spatial `C³` regularity at time `t ∈ [t₀, T]` extracted from `SolvesDetLinearKdVOn`. -/
theorem SolvesDetLinearKdVOn.contDiff_space {t₀ T : ℝ} {δ μ α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetLinearKdVOn t₀ T δ μ α γ U) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) :
    ContDiff ℝ 3 (U t) :=
  h.2.1 t ht

/-- Pointwise linear KdV PDE identity on `[t₀, T]` extracted from `SolvesDetLinearKdVOn`. -/
theorem SolvesDetLinearKdVOn.pde {t₀ T : ℝ} {δ μ α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetLinearKdVOn t₀ T δ μ α γ U) {t : ℝ} (ht : t ∈ Set.Icc t₀ T) (x : ℝ) :
    deriv (fun s ↦ U s x) t =
      δ t * deriv (fun y ↦ deriv (fun z ↦ deriv (U t) z) y) x +
      μ t * deriv (fun y ↦ deriv (U t) y) x +
      α t * deriv (U t) x +
      γ t * U t x :=
  h.2.2 t ht x

/-- Every global classical solution of the linear KdV equation restricts to `[t₀, T]`. -/
theorem SolvesDetLinearKdV.solvesDetLinearKdVOn {δ μ α γ : ℝ → ℝ} {U : ℝ → ℝ → ℝ}
    (h : SolvesDetLinearKdV δ μ α γ U) (t₀ T : ℝ) :
    SolvesDetLinearKdVOn t₀ T δ μ α γ U :=
  ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, h.1.contDiffOn⟩,
    fun t _ ↦ h.2.1 t, fun t _ x ↦ h.2.2 t x⟩

/-- Equivalence between `SolvesDetLinearKdV` and `SolvesDetKdVBurgers` with vanishing Burgers
coefficient `β = 0`. -/
theorem solvesDetLinearKdV_iff_solvesDetKdVBurgers_zero_beta
    (δ μ α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesDetLinearKdV δ μ α γ U ↔ SolvesDetKdVBurgers δ μ 0 α γ U := by
  simp

/-- Equivalence between `SolvesDetLinearKdVOn` and `SolvesDetKdVBurgersOn` with vanishing Burgers
coefficient `β = 0`. -/
theorem solvesDetLinearKdVOn_iff_solvesDetKdVBurgersOn_zero_beta
    (t₀ T : ℝ) (δ μ α γ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesDetLinearKdVOn t₀ T δ μ α γ U ↔ SolvesDetKdVBurgersOn t₀ T δ μ 0 α γ U := by
  simp

/-! ### 2. Spatial shift and affine-rescaling derivative chain-rule lemmas -/

/-- Smoothness of a spatially translated profile `z ↦ f (z + ξ)`. -/
theorem contDiff_shift_add {n : WithTop ℕ∞} {f : ℝ → ℝ} (hf : ContDiff ℝ n f) (ξ : ℝ) :
    ContDiff ℝ n (fun z ↦ f (z + ξ)) :=
  hf.comp (contDiff_id.add contDiff_const)

private lemma contDiff_shift_add_const {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (ξ c : ℝ) :
    ContDiff ℝ n (fun z ↦ f (z + ξ) + c) :=
  (contDiff_shift_add hf ξ).add contDiff_const

/-- Smoothness of an affinely scaled and translated profile `z ↦ c₁ * (f (z + ξ) + c₂)`. -/
theorem contDiff_const_mul_shift_add_const {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (c₁ ξ c₂ : ℝ) :
    ContDiff ℝ n (fun z ↦ c₁ * (f (z + ξ) + c₂)) :=
  contDiff_const.mul (contDiff_shift_add_const hf ξ c₂)

/-- First derivative of a spatially translated profile `z ↦ f (z + ξ)`. -/
theorem deriv_shift_add (f : ℝ → ℝ) (ξ z : ℝ) :
    deriv (fun y ↦ f (y + ξ)) z = deriv f (z + ξ) :=
  deriv_comp_add_const f ξ z

/-- Second derivative of a spatially translated profile `z ↦ f (z + ξ)`. -/
theorem deriv2_shift_add (f : ℝ → ℝ) (ξ z : ℝ) :
    deriv (deriv (fun y ↦ f (y + ξ))) z = deriv (deriv f) (z + ξ) := by
  have h1 : deriv (fun y ↦ f (y + ξ)) = fun y ↦ deriv f (y + ξ) :=
    funext fun y ↦ deriv_shift_add f ξ y
  rw [h1, deriv_shift_add]

/-- Third derivative of a spatially translated profile `z ↦ f (z + ξ)`. -/
theorem deriv3_shift_add (f : ℝ → ℝ) (ξ z : ℝ) :
    deriv (deriv (deriv (fun y ↦ f (y + ξ)))) z = deriv (deriv (deriv f)) (z + ξ) := by
  have h2 : deriv (deriv (fun y ↦ f (y + ξ))) = fun y ↦ deriv (deriv f) (y + ξ) :=
    funext fun y ↦ deriv2_shift_add f ξ y
  rw [h2, deriv_shift_add]

private lemma deriv_shift_add_const (f : ℝ → ℝ) (ξ c z : ℝ) :
    deriv (fun y ↦ f (y + ξ) + c) z = deriv f (z + ξ) := by
  rw [deriv_add_const, deriv_shift_add]

/-- First derivative of an affinely scaled and translated profile `z ↦ c₁ * (f (z + ξ) + c₂)`. -/
theorem deriv_const_mul_shift_add_const (f : ℝ → ℝ) (c₁ ξ c₂ z : ℝ) :
    deriv (fun y ↦ c₁ * (f (y + ξ) + c₂)) z = c₁ * deriv f (z + ξ) := by
  rw [deriv_const_mul_field, deriv_shift_add_const]

/-- Second derivative of an affinely scaled and translated profile `z ↦ c₁ * (f (y + ξ) + c₂)`. -/
theorem deriv2_const_mul_shift_add_const (f : ℝ → ℝ) (c₁ ξ c₂ z : ℝ) :
    deriv (deriv (fun y ↦ c₁ * (f (y + ξ) + c₂))) z = c₁ * deriv (deriv f) (z + ξ) := by
  have h1 : deriv (fun y ↦ c₁ * (f (y + ξ) + c₂)) = fun y ↦ c₁ * (deriv f (y + ξ) + 0) := by
    ext y; rw [deriv_const_mul_shift_add_const, add_zero]
  rw [h1, deriv_const_mul_shift_add_const]

/-- Third derivative of an affinely scaled and translated profile `z ↦ c₁ * (f (y + ξ) + c₂)`. -/
theorem deriv3_const_mul_shift_add_const (f : ℝ → ℝ) (c₁ ξ c₂ z : ℝ) :
    deriv (deriv (deriv (fun y ↦ c₁ * (f (y + ξ) + c₂)))) z =
      c₁ * deriv (deriv (deriv f)) (z + ξ) := by
  have h2 : deriv (deriv (fun y ↦ c₁ * (f (y + ξ) + c₂))) =
      fun y ↦ c₁ * (deriv (deriv f) (y + ξ) + 0) := by
    ext y; rw [deriv2_const_mul_shift_add_const, add_zero]
  rw [h2, deriv_const_mul_shift_add_const]

/-- First derivative of a right-multiplied profile `z ↦ f z * c`. -/
theorem deriv_mul_const_field (f : ℝ → ℝ) (c z : ℝ) :
    deriv (fun y ↦ f y * c) z = deriv f z * c := by
  have h : (fun y ↦ f y * c) = fun y ↦ c * f y := funext fun y ↦ mul_comm (f y) c
  rw [h, deriv_const_mul_field, mul_comm]

/-- Second derivative of a right-multiplied profile `z ↦ f z * c`. -/
theorem deriv2_mul_const_field (f : ℝ → ℝ) (c z : ℝ) :
    deriv (deriv (fun y ↦ f y * c)) z = deriv (deriv f) z * c := by
  have h1 : deriv (fun y ↦ f y * c) = fun y ↦ deriv f y * c :=
    funext fun y ↦ deriv_mul_const_field f c y
  rw [h1, deriv_mul_const_field]

/-- Third derivative of a right-multiplied profile `z ↦ f z * c`. -/
theorem deriv3_mul_const_field (f : ℝ → ℝ) (c z : ℝ) :
    deriv (deriv (deriv (fun y ↦ f y * c))) z = deriv (deriv (deriv f)) z * c := by
  have h2 : deriv (deriv (fun y ↦ f y * c)) = fun y ↦ deriv (deriv f) y * c :=
    funext fun y ↦ deriv2_mul_const_field f c y
  rw [h2, deriv_mul_const_field]

private lemma hasDerivAt_mul_add_const (a b x : ℝ) :
    HasDerivAt (fun y ↦ a * y + b) a x :=
  (((hasDerivAt_id x).const_mul a).add_const b).congr_deriv (mul_one a)

private lemma hasDerivAt_const_add_mul (b a x : ℝ) :
    HasDerivAt (fun y ↦ b + a * y) a x :=
  (((hasDerivAt_id x).const_mul a).const_add b).congr_deriv (mul_one a)

/-! ### 3. Hyperbolic secant/tangent calculus and KdV–Burgers traveling waves -/

/-- Real hyperbolic secant `sech x = (cosh x)⁻¹`. -/
@[nolint defsWithUnderscore]
def sech (x : ℝ) : ℝ :=
  (Real.cosh x)⁻¹

/-- Unapplied definitional characterization of `sech`. -/
theorem sech_def : sech = fun x ↦ (Real.cosh x)⁻¹ := by
  rfl

/-- Pointwise evaluation of `sech`. -/
@[simp]
theorem sech_apply (x : ℝ) : sech x = (Real.cosh x)⁻¹ := by
  rfl

/-- Evaluation of `sech` at the origin. -/
theorem sech_zero : sech 0 = 1 := by
  simp [sech_apply]

/-- Strict positivity of `sech` on `ℝ`. -/
theorem sech_pos (x : ℝ) : 0 < sech x :=
  inv_pos.mpr (Real.cosh_pos x)

/-- Nonvanishing of `sech` on `ℝ`. -/
theorem sech_ne_zero (x : ℝ) : sech x ≠ 0 :=
  (sech_pos x).ne'

/-- Evenness of `sech`. -/
theorem sech_neg (x : ℝ) : sech (-x) = sech x := by
  rw [sech_apply, Real.cosh_neg, sech_apply]

/-- Algebraic identity `sech(x)² = 1 - tanh(x)²`. -/
theorem sech_sq_eq_one_sub_tanh_sq (x : ℝ) : sech x ^ 2 = 1 - Real.tanh x ^ 2 := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  rw [sech_apply, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]
  linear_combination -(Real.cosh_sq_sub_sinh_sq x)

/-- Derivative of `Real.tanh` expressed as `1 - tanh(x)²`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hfun : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  have hd : HasDerivAt (fun y ↦ Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  rw [← hfun] at hd
  refine hd.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hc]

/-- Derivative of `Real.tanh` expressed as `sech(x)²`. -/
theorem hasDerivAt_tanh_sech_sq (x : ℝ) : HasDerivAt Real.tanh (sech x ^ 2) x := by
  rw [sech_sq_eq_one_sub_tanh_sq]
  exact hasDerivAt_tanh x

/-- Smoothness of `Real.tanh` of arbitrary order. -/
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have hfun : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

/-- Smoothness of `sech` of arbitrary order. -/
theorem contDiff_sech {n : WithTop ℕ∞} : ContDiff ℝ n sech := by
  rw [sech_def]
  exact Real.contDiff_cosh.inv fun x ↦ (Real.cosh_pos x).ne'

/-- Constant-coefficient KdV–Burgers traveling-wave profile solving
`∂_t U = δ ∂_{xxx} U + μ ∂_{xx} U + β U ∂_x U`. -/
@[nolint defsWithUnderscore]
def kdvBurgersTravelingWave (δ μ β t x : ℝ) : ℝ :=
  (3 * μ ^ 2 / (25 * β * δ)) * sech (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) ^ 2 +
    (6 * μ ^ 2 / (25 * β * δ)) * Real.tanh (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) +
    6 * μ ^ 2 / (25 * β * δ)

/-- Unapplied definitional characterization of `kdvBurgersTravelingWave`. -/
theorem kdvBurgersTravelingWave_def :
    kdvBurgersTravelingWave = fun δ μ β t x ↦
      (3 * μ ^ 2 / (25 * β * δ)) *
          sech (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) ^ 2 +
        (6 * μ ^ 2 / (25 * β * δ)) *
          Real.tanh (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) +
        6 * μ ^ 2 / (25 * β * δ) := by
  rfl

/-- Pointwise evaluation of `kdvBurgersTravelingWave`. -/
@[simp]
theorem kdvBurgersTravelingWave_apply (δ μ β t x : ℝ) :
    kdvBurgersTravelingWave δ μ β t x =
      (3 * μ ^ 2 / (25 * β * δ)) *
          sech (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) ^ 2 +
        (6 * μ ^ 2 / (25 * β * δ)) *
          Real.tanh (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) +
        6 * μ ^ 2 / (25 * β * δ) := by
  rfl

/-- Constant-coefficient KdV–Burgers traveling-wave profile with opposite dispersion/advection
signs, solving `∂_t U = -δ ∂_{xxx} U + μ ∂_{xx} U - β U ∂_x U`. -/
@[nolint defsWithUnderscore]
def kdvBurgersPaperWave (δ μ β t x : ℝ) : ℝ :=
  (3 * μ ^ 2 / (25 * β * δ)) * sech (μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t) ^ 2 -
    (6 * μ ^ 2 / (25 * β * δ)) * Real.tanh (μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t) +
    6 * μ ^ 2 / (25 * β * δ)

/-- Unapplied definitional characterization of `kdvBurgersPaperWave`. -/
theorem kdvBurgersPaperWave_def :
    kdvBurgersPaperWave = fun δ μ β t x ↦
      (3 * μ ^ 2 / (25 * β * δ)) *
          sech (μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t) ^ 2 -
        (6 * μ ^ 2 / (25 * β * δ)) *
          Real.tanh (μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t) +
        6 * μ ^ 2 / (25 * β * δ) := by
  rfl

/-- Pointwise evaluation of `kdvBurgersPaperWave`. -/
@[simp]
theorem kdvBurgersPaperWave_apply (δ μ β t x : ℝ) :
    kdvBurgersPaperWave δ μ β t x =
      (3 * μ ^ 2 / (25 * β * δ)) *
          sech (μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t) ^ 2 -
        (6 * μ ^ 2 / (25 * β * δ)) *
          Real.tanh (μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t) +
        6 * μ ^ 2 / (25 * β * δ) := by
  rfl

/-- Exact duality `kdvBurgersPaperWave δ μ β = kdvBurgersTravelingWave (-δ) μ (-β)` induced by
evenness of `sech` and oddness of `tanh`. -/
theorem kdvBurgersPaperWave_eq_travelingWave_neg (δ μ β t x : ℝ) :
    kdvBurgersPaperWave δ μ β t x = kdvBurgersTravelingWave (-δ) μ (-β) t x := by
  rw [kdvBurgersPaperWave_apply, kdvBurgersTravelingWave_apply]
  have hphase :
      μ / (10 * -δ) * x + 6 * μ ^ 3 / (250 * (-δ) ^ 2) * t =
        -(μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t) := by
    ring
  have hden : 25 * -β * -δ = 25 * β * δ := by ring
  rw [hphase, hden, sech_neg, Real.tanh_neg]
  ring

/-- Initial spatial profile of `kdvBurgersTravelingWave` at `t = 0`. -/
theorem kdvBurgersTravelingWave_zero (δ μ β x : ℝ) :
    kdvBurgersTravelingWave δ μ β 0 x =
      (3 * μ ^ 2 / (25 * β * δ)) * sech (μ / (10 * δ) * x) ^ 2 +
        (6 * μ ^ 2 / (25 * β * δ)) * Real.tanh (μ / (10 * δ) * x) +
        6 * μ ^ 2 / (25 * β * δ) := by
  simp [kdvBurgersTravelingWave_apply]

/-- Initial spatial profile of `kdvBurgersPaperWave` at `t = 0`. -/
theorem kdvBurgersPaperWave_zero (δ μ β x : ℝ) :
    kdvBurgersPaperWave δ μ β 0 x =
      (3 * μ ^ 2 / (25 * β * δ)) * sech (μ / (10 * δ) * x) ^ 2 -
        (6 * μ ^ 2 / (25 * β * δ)) * Real.tanh (μ / (10 * δ) * x) +
        6 * μ ^ 2 / (25 * β * δ) := by
  simp [kdvBurgersPaperWave_apply]

/-- Joint space-time smoothness of `kdvBurgersTravelingWave`. -/
theorem contDiff_kdvBurgersTravelingWave {n : WithTop ℕ∞} (δ μ β : ℝ) :
    ContDiff ℝ n (Function.uncurry (kdvBurgersTravelingWave δ μ β)) := by
  have heq : Function.uncurry (kdvBurgersTravelingWave δ μ β) = fun p : ℝ × ℝ ↦
      (3 * μ ^ 2 / (25 * β * δ)) *
          sech (μ / (10 * δ) * p.2 + 6 * μ ^ 3 / (250 * δ ^ 2) * p.1) ^ 2 +
        (6 * μ ^ 2 / (25 * β * δ)) *
          Real.tanh (μ / (10 * δ) * p.2 + 6 * μ ^ 3 / (250 * δ ^ 2) * p.1) +
        6 * μ ^ 2 / (25 * β * δ) := by
    ext ⟨t, x⟩; rfl
  rw [heq]
  have hphase : ContDiff ℝ n (fun p : ℝ × ℝ ↦
      μ / (10 * δ) * p.2 + 6 * μ ^ 3 / (250 * δ ^ 2) * p.1) :=
    (contDiff_const.mul contDiff_snd).add (contDiff_const.mul contDiff_fst)
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦
      (3 * μ ^ 2 / (25 * β * δ)) *
        sech (μ / (10 * δ) * p.2 + 6 * μ ^ 3 / (250 * δ ^ 2) * p.1) ^ 2) :=
    contDiff_const.mul ((contDiff_sech.comp hphase).pow 2)
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦
      (6 * μ ^ 2 / (25 * β * δ)) *
        Real.tanh (μ / (10 * δ) * p.2 + 6 * μ ^ 3 / (250 * δ ^ 2) * p.1)) :=
    contDiff_const.mul (contDiff_tanh.comp hphase)
  exact (h1.add h2).add contDiff_const

/-- Spatial smoothness of `kdvBurgersTravelingWave` at fixed time `t`. -/
theorem contDiff_kdvBurgersTravelingWave_space {n : WithTop ℕ∞} (δ μ β t : ℝ) :
    ContDiff ℝ n (kdvBurgersTravelingWave δ μ β t) := by
  have heq : kdvBurgersTravelingWave δ μ β t =
      (Function.uncurry (kdvBurgersTravelingWave δ μ β)) ∘ fun x ↦ (t, x) := by
    ext x; rfl
  rw [heq]
  exact (contDiff_kdvBurgersTravelingWave δ μ β).comp (contDiff_const.prodMk contDiff_id)

/-- Joint space-time smoothness of `kdvBurgersPaperWave`. -/
theorem contDiff_kdvBurgersPaperWave {n : WithTop ℕ∞} (δ μ β : ℝ) :
    ContDiff ℝ n (Function.uncurry (kdvBurgersPaperWave δ μ β)) := by
  have heq : Function.uncurry (kdvBurgersPaperWave δ μ β) =
      Function.uncurry (kdvBurgersTravelingWave (-δ) μ (-β)) := by
    ext ⟨t, x⟩; exact kdvBurgersPaperWave_eq_travelingWave_neg δ μ β t x
  rw [heq]
  exact contDiff_kdvBurgersTravelingWave (-δ) μ (-β)

/-- Spatial smoothness of `kdvBurgersPaperWave` at fixed time `t`. -/
theorem contDiff_kdvBurgersPaperWave_space {n : WithTop ℕ∞} (δ μ β t : ℝ) :
    ContDiff ℝ n (kdvBurgersPaperWave δ μ β t) := by
  have heq : kdvBurgersPaperWave δ μ β t =
      (Function.uncurry (kdvBurgersPaperWave δ μ β)) ∘ fun x ↦ (t, x) := by
    ext x; rfl
  rw [heq]
  exact (contDiff_kdvBurgersPaperWave δ μ β).comp (contDiff_const.prodMk contDiff_id)

/-! #### Internal polynomial-in-`tanh` profile calculus -/

private def wavePoly (A : ℝ) (ξ : ℝ) : ℝ :=
  A * (3 + 2 * Real.tanh ξ - Real.tanh ξ ^ 2)

private def wavePolyD1 (A : ℝ) (ξ : ℝ) : ℝ :=
  2 * A * (1 - Real.tanh ξ - Real.tanh ξ ^ 2 + Real.tanh ξ ^ 3)

private def wavePolyD2 (A : ℝ) (ξ : ℝ) : ℝ :=
  2 * A * (-1 - 2 * Real.tanh ξ + 4 * Real.tanh ξ ^ 2 +
    2 * Real.tanh ξ ^ 3 - 3 * Real.tanh ξ ^ 4)

private def wavePolyD3 (A : ℝ) (ξ : ℝ) : ℝ :=
  4 * A * (-1 + 4 * Real.tanh ξ + 4 * Real.tanh ξ ^ 2 -
    10 * Real.tanh ξ ^ 3 - 3 * Real.tanh ξ ^ 4 + 6 * Real.tanh ξ ^ 5)

private lemma kdvBurgersTravelingWave_eq_wavePoly (δ μ β t x : ℝ) :
    kdvBurgersTravelingWave δ μ β t x =
      wavePoly (3 * μ ^ 2 / (25 * β * δ))
        (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) := by
  rw [kdvBurgersTravelingWave_apply, sech_sq_eq_one_sub_tanh_sq, wavePoly]
  ring

private lemma hasDerivAt_wavePoly (A ξ : ℝ) :
    HasDerivAt (wavePoly A) (wavePolyD1 A ξ) ξ := by
  have hT := hasDerivAt_tanh ξ
  have hinner : HasDerivAt (fun y ↦ 3 + 2 * Real.tanh y - Real.tanh y ^ 2)
      (2 * (1 - Real.tanh ξ ^ 2) - 2 * Real.tanh ξ ^ (2 - 1) * (1 - Real.tanh ξ ^ 2)) ξ :=
    ((hT.const_mul 2).const_add 3).sub (hT.pow 2)
  exact (hinner.const_mul A).congr_deriv (by dsimp [wavePolyD1]; ring)

private lemma hasDerivAt_wavePolyD1 (A ξ : ℝ) :
    HasDerivAt (wavePolyD1 A) (wavePolyD2 A ξ) ξ := by
  have hT := hasDerivAt_tanh ξ
  have hinner : HasDerivAt (fun y ↦ 1 - Real.tanh y - Real.tanh y ^ 2 + Real.tanh y ^ 3)
      (-(1 - Real.tanh ξ ^ 2) - 2 * Real.tanh ξ ^ (2 - 1) * (1 - Real.tanh ξ ^ 2) +
        3 * Real.tanh ξ ^ (3 - 1) * (1 - Real.tanh ξ ^ 2)) ξ :=
    ((hT.const_sub 1).sub (hT.pow 2)).add (hT.pow 3)
  exact (hinner.const_mul (2 * A)).congr_deriv (by dsimp [wavePolyD2]; ring)

private lemma hasDerivAt_wavePolyD2 (A ξ : ℝ) :
    HasDerivAt (wavePolyD2 A) (wavePolyD3 A ξ) ξ := by
  have hT := hasDerivAt_tanh ξ
  have hinner : HasDerivAt
      (fun y ↦ -1 - 2 * Real.tanh y + 4 * Real.tanh y ^ 2 +
        2 * Real.tanh y ^ 3 - 3 * Real.tanh y ^ 4)
      (-(2 * (1 - Real.tanh ξ ^ 2)) +
        4 * (2 * Real.tanh ξ ^ (2 - 1) * (1 - Real.tanh ξ ^ 2)) +
        2 * (3 * Real.tanh ξ ^ (3 - 1) * (1 - Real.tanh ξ ^ 2)) -
        3 * (4 * Real.tanh ξ ^ (4 - 1) * (1 - Real.tanh ξ ^ 2))) ξ :=
    ((((hT.const_mul 2).const_sub (-1)).add
      ((hT.pow 2).const_mul 4)).add ((hT.pow 3).const_mul 2)).sub ((hT.pow 4).const_mul 3)
  exact (hinner.const_mul (2 * A)).congr_deriv (by dsimp [wavePolyD3]; ring)

private lemma deriv_kdvBurgersTravelingWave_time_eq (δ μ β t x : ℝ) :
    deriv (fun s ↦ kdvBurgersTravelingWave δ μ β s x) t =
      (6 * μ ^ 3 / (250 * δ ^ 2)) *
        wavePolyD1 (3 * μ ^ 2 / (25 * β * δ))
          (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) := by
  have hfun : (fun s ↦ kdvBurgersTravelingWave δ μ β s x) =
      fun s ↦ wavePoly (3 * μ ^ 2 / (25 * β * δ))
        (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * s) :=
    funext fun s ↦ kdvBurgersTravelingWave_eq_wavePoly δ μ β s x
  rw [hfun]
  have hphase := hasDerivAt_const_add_mul (μ / (10 * δ) * x) (6 * μ ^ 3 / (250 * δ ^ 2)) t
  exact (((hasDerivAt_wavePoly _ _).comp t hphase).congr_deriv (mul_comm _ _)).deriv

private lemma deriv_kdvBurgersTravelingWave_space_eq (δ μ β t x : ℝ) :
    deriv (kdvBurgersTravelingWave δ μ β t) x =
      (μ / (10 * δ)) *
        wavePolyD1 (3 * μ ^ 2 / (25 * β * δ))
          (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) := by
  have hfun : kdvBurgersTravelingWave δ μ β t =
      fun y ↦ wavePoly (3 * μ ^ 2 / (25 * β * δ))
        (μ / (10 * δ) * y + 6 * μ ^ 3 / (250 * δ ^ 2) * t) :=
    funext fun y ↦ kdvBurgersTravelingWave_eq_wavePoly δ μ β t y
  rw [hfun]
  have hphase := hasDerivAt_mul_add_const (μ / (10 * δ)) (6 * μ ^ 3 / (250 * δ ^ 2) * t) x
  exact (((hasDerivAt_wavePoly _ _).comp x hphase).congr_deriv (mul_comm _ _)).deriv

private lemma deriv2_kdvBurgersTravelingWave_space_eq (δ μ β t x : ℝ) :
    deriv (deriv (kdvBurgersTravelingWave δ μ β t)) x =
      (μ / (10 * δ)) ^ 2 *
        wavePolyD2 (3 * μ ^ 2 / (25 * β * δ))
          (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) := by
  have hfun : deriv (kdvBurgersTravelingWave δ μ β t) =
      fun y ↦ (μ / (10 * δ)) * wavePolyD1 (3 * μ ^ 2 / (25 * β * δ))
        (μ / (10 * δ) * y + 6 * μ ^ 3 / (250 * δ ^ 2) * t) :=
    funext fun y ↦ deriv_kdvBurgersTravelingWave_space_eq δ μ β t y
  rw [hfun]
  have hphase := hasDerivAt_mul_add_const (μ / (10 * δ)) (6 * μ ^ 3 / (250 * δ ^ 2) * t) x
  exact ((((hasDerivAt_wavePolyD1 _ _).comp x hphase).const_mul
    (μ / (10 * δ))).congr_deriv (by ring)).deriv

private lemma deriv3_kdvBurgersTravelingWave_space_eq (δ μ β t x : ℝ) :
    deriv (deriv (deriv (kdvBurgersTravelingWave δ μ β t))) x =
      (μ / (10 * δ)) ^ 3 *
        wavePolyD3 (3 * μ ^ 2 / (25 * β * δ))
          (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) := by
  have hfun : deriv (deriv (kdvBurgersTravelingWave δ μ β t)) =
      fun y ↦ (μ / (10 * δ)) ^ 2 * wavePolyD2 (3 * μ ^ 2 / (25 * β * δ))
        (μ / (10 * δ) * y + 6 * μ ^ 3 / (250 * δ ^ 2) * t) :=
    funext fun y ↦ deriv2_kdvBurgersTravelingWave_space_eq δ μ β t y
  rw [hfun]
  have hphase := hasDerivAt_mul_add_const (μ / (10 * δ)) (6 * μ ^ 3 / (250 * δ ^ 2) * t) x
  exact ((((hasDerivAt_wavePolyD2 _ _).comp x hphase).const_mul
    ((μ / (10 * δ)) ^ 2)).congr_deriv (by ring)).deriv

/-- Explicit first spatial derivative of `kdvBurgersTravelingWave`. -/
theorem deriv_kdvBurgersTravelingWave_space (δ μ β t x : ℝ) :
    deriv (kdvBurgersTravelingWave δ μ β t) x =
      (3 * μ ^ 3 / (125 * β * δ ^ 2)) *
        (1 - Real.tanh (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t)) *
        sech (μ / (10 * δ) * x + 6 * μ ^ 3 / (250 * δ ^ 2) * t) ^ 2 := by
  rw [deriv_kdvBurgersTravelingWave_space_eq, sech_sq_eq_one_sub_tanh_sq, wavePolyD1]
  ring

/-- Explicit first spatial derivative of `kdvBurgersPaperWave`. -/
theorem deriv_kdvBurgersPaperWave_space (δ μ β t x : ℝ) :
    deriv (kdvBurgersPaperWave δ μ β t) x =
      -(3 * μ ^ 3 / (125 * β * δ ^ 2)) *
        (1 + Real.tanh (μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t)) *
        sech (μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t) ^ 2 := by
  have hfun : kdvBurgersPaperWave δ μ β t = kdvBurgersTravelingWave (-δ) μ (-β) t :=
    funext fun y ↦ kdvBurgersPaperWave_eq_travelingWave_neg δ μ β t y
  rw [hfun, deriv_kdvBurgersTravelingWave_space]
  have hphase :
      μ / (10 * -δ) * x + 6 * μ ^ 3 / (250 * (-δ) ^ 2) * t =
        -(μ / (10 * δ) * x - 6 * μ ^ 3 / (250 * δ ^ 2) * t) := by
    ring
  rw [hphase, sech_neg, Real.tanh_neg]
  ring

/-- Exact classical solution property of `kdvBurgersTravelingWave`: for all nonzero `δ, β` and
any viscosity coefficient `μ`, `kdvBurgersTravelingWave δ μ β` solves the constant-coefficient
deterministic KdV–Burgers equation `∂_t U = δ ∂_{xxx} U + μ ∂_{xx} U + β U ∂_x U`. -/
theorem kdvBurgersTravelingWave_solvesDetKdVBurgers {δ β : ℝ} (hδ : δ ≠ 0) (hβ : β ≠ 0) (μ : ℝ) :
    SolvesDetKdVBurgers (fun _ ↦ δ) (fun _ ↦ μ) (fun _ ↦ β) 0 0
      (kdvBurgersTravelingWave δ μ β) := by
  refine ⟨contDiff_kdvBurgersTravelingWave δ μ β,
    fun t ↦ contDiff_kdvBurgersTravelingWave_space δ μ β t, fun t x ↦ ?_⟩
  change deriv (fun s ↦ kdvBurgersTravelingWave δ μ β s x) t =
    δ * deriv (deriv (deriv (kdvBurgersTravelingWave δ μ β t))) x +
      μ * deriv (deriv (kdvBurgersTravelingWave δ μ β t)) x +
      β * kdvBurgersTravelingWave δ μ β t x * deriv (kdvBurgersTravelingWave δ μ β t) x +
      0 * deriv (kdvBurgersTravelingWave δ μ β t) x +
      0 * kdvBurgersTravelingWave δ μ β t x
  rw [deriv_kdvBurgersTravelingWave_time_eq, deriv3_kdvBurgersTravelingWave_space_eq,
    deriv2_kdvBurgersTravelingWave_space_eq, deriv_kdvBurgersTravelingWave_space_eq,
    kdvBurgersTravelingWave_eq_wavePoly]
  dsimp only [wavePoly, wavePolyD1, wavePolyD2, wavePolyD3]
  field_simp [hδ, hβ]
  ring

/-- Exact classical solution property of `kdvBurgersPaperWave` under the opposite-sign
convention `∂_t U = -δ ∂_{xxx} U + μ ∂_{xx} U - β U ∂_x U`. -/
theorem kdvBurgersPaperWave_solves_negated {δ β : ℝ} (hδ : δ ≠ 0) (hβ : β ≠ 0) (μ : ℝ) :
    SolvesDetKdVBurgers (fun _ ↦ -δ) (fun _ ↦ μ) (fun _ ↦ -β) 0 0
      (kdvBurgersPaperWave δ μ β) := by
  have heq : kdvBurgersPaperWave δ μ β = kdvBurgersTravelingWave (-δ) μ (-β) := by
    ext t x; exact kdvBurgersPaperWave_eq_travelingWave_neg δ μ β t x
  rw [heq]
  exact kdvBurgersTravelingWave_solvesDetKdVBurgers (neg_ne_zero.mpr hδ) (neg_ne_zero.mpr hβ) μ

private lemma kdvBurgersPaperWave_one_eval_zero :
    kdvBurgersPaperWave 1 1 1 0 0 = 9 / 25 ∧
    deriv (fun s ↦ kdvBurgersPaperWave 1 1 1 s 0) 0 = 18 / 3125 ∧
    deriv (kdvBurgersPaperWave 1 1 1 0) 0 = -3 / 125 ∧
    deriv (deriv (kdvBurgersPaperWave 1 1 1 0)) 0 = -3 / 1250 ∧
    deriv (deriv (deriv (kdvBurgersPaperWave 1 1 1 0))) 0 = 3 / 6250 := by
  have heq : kdvBurgersPaperWave 1 1 1 = kdvBurgersTravelingWave (-1) 1 (-1) := by
    ext t x; exact kdvBurgersPaperWave_eq_travelingWave_neg 1 1 1 t x
  rw [heq, kdvBurgersTravelingWave_eq_wavePoly, deriv_kdvBurgersTravelingWave_time_eq,
    deriv_kdvBurgersTravelingWave_space_eq, deriv2_kdvBurgersTravelingWave_space_eq,
    deriv3_kdvBurgersTravelingWave_space_eq]
  simp only [wavePoly, wavePolyD1, wavePolyD2, wavePolyD3, mul_zero, add_zero, Real.tanh_zero]
  norm_num

/-- Concrete counterexample showing that `kdvBurgersPaperWave 1 1 1` does not satisfy
`SolvesDetKdVBurgersOn 0 1` for `δ = μ = β = 1` (at `(t, x) = (0, 0)`, the time derivative is
`18 / 3125` whereas the spatial right-hand side is `-33 / 3125`). -/
theorem not_solvesDetKdVBurgers_kdvBurgersPaperWave :
    ¬ SolvesDetKdVBurgersOn 0 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 0 0
      (kdvBurgersPaperWave 1 1 1) := by
  intro h
  have hpde := h.pde ⟨le_rfl, zero_le_one⟩ 0
  obtain ⟨hv, ht, hx, hxx, hxxx⟩ := kdvBurgersPaperWave_one_eval_zero
  change deriv (fun s ↦ kdvBurgersPaperWave 1 1 1 s 0) 0 =
    1 * deriv (deriv (deriv (kdvBurgersPaperWave 1 1 1 0))) 0 +
      1 * deriv (deriv (kdvBurgersPaperWave 1 1 1 0)) 0 +
      1 * kdvBurgersPaperWave 1 1 1 0 0 * deriv (kdvBurgersPaperWave 1 1 1 0) 0 +
      0 * deriv (kdvBurgersPaperWave 1 1 1 0) 0 +
      0 * kdvBurgersPaperWave 1 1 1 0 0 at hpde
  rw [hv, ht, hx, hxx, hxxx] at hpde
  norm_num at hpde

/-- Concrete counterexample showing that `kdvBurgersPaperWave 1 1 1` does not satisfy
`SolvesDetKdVBurgersOn 0 1` with effective viscosity `μ = 1 - 1 / 2` and `δ = β = 1`. -/
theorem not_solvesDetKdVBurgersOn_example1_paperWave :
    ¬ SolvesDetKdVBurgersOn 0 1 (fun _ ↦ 1) (fun _ ↦ 1 - 1 / 2) (fun _ ↦ 1) 0 0
      (kdvBurgersPaperWave 1 1 1) := by
  intro h
  have hpde := h.pde ⟨le_rfl, zero_le_one⟩ 0
  obtain ⟨hv, ht, hx, hxx, hxxx⟩ := kdvBurgersPaperWave_one_eval_zero
  change deriv (fun s ↦ kdvBurgersPaperWave 1 1 1 s 0) 0 =
    1 * deriv (deriv (deriv (kdvBurgersPaperWave 1 1 1 0))) 0 +
      (1 - 1 / 2) * deriv (deriv (kdvBurgersPaperWave 1 1 1 0)) 0 +
      1 * kdvBurgersPaperWave 1 1 1 0 0 * deriv (kdvBurgersPaperWave 1 1 1 0) 0 +
      0 * deriv (kdvBurgersPaperWave 1 1 1 0) 0 +
      0 * kdvBurgersPaperWave 1 1 1 0 0 at hpde
  rw [hv, ht, hx, hxx, hxxx] at hpde
  norm_num at hpde

/-- Concrete counterexample showing that even under negated dispersion and advection (`δ = -1`,
`β = -1`), `kdvBurgersPaperWave 1 1 1` does not solve the effective-viscosity PDE with
`μ = 1 - 1 / 2 = 1 / 2` because the profile parameter uses `1` rather than `1 / 2`. -/
theorem not_solvesDetKdVBurgersOn_example1_paperWave_negated :
    ¬ SolvesDetKdVBurgersOn 0 1 (fun _ ↦ -1) (fun _ ↦ 1 - 1 / 2) (fun _ ↦ -1) 0 0
      (kdvBurgersPaperWave 1 1 1) := by
  intro h
  have hpde := h.pde ⟨le_rfl, zero_le_one⟩ 0
  obtain ⟨hv, ht, hx, hxx, hxxx⟩ := kdvBurgersPaperWave_one_eval_zero
  change deriv (fun s ↦ kdvBurgersPaperWave 1 1 1 s 0) 0 =
    (-1) * deriv (deriv (deriv (kdvBurgersPaperWave 1 1 1 0))) 0 +
      (1 - 1 / 2) * deriv (deriv (kdvBurgersPaperWave 1 1 1 0)) 0 +
      (-1) * kdvBurgersPaperWave 1 1 1 0 0 * deriv (kdvBurgersPaperWave 1 1 1 0) 0 +
      0 * deriv (kdvBurgersPaperWave 1 1 1 0) 0 +
      0 * kdvBurgersPaperWave 1 1 1 0 0 at hpde
  rw [hv, ht, hx, hxx, hxxx] at hpde
  norm_num at hpde

/-- Repaired classical solution for unit dispersion, unit advection, and Itô-corrected viscosity
`1 - 1² / 2 = 1 / 2`: `kdvBurgersTravelingWave 1 (1 / 2) 1` solves `SolvesDetKdVBurgers` on all
of `ℝ × ℝ`. -/
theorem solvesDetKdVBurgers_example1_repaired :
    SolvesDetKdVBurgers (fun _ ↦ 1) (fun _ ↦ 1 - (1 : ℝ) ^ 2 / 2) (fun _ ↦ 1) 0 0
      (kdvBurgersTravelingWave 1 (1 / 2) 1) := by
  have hμ : (fun _ : ℝ ↦ (1 : ℝ) - (1 : ℝ) ^ 2 / 2) = fun _ ↦ (1 / 2 : ℝ) := by
    ext; norm_num
  rw [hμ]
  exact kdvBurgersTravelingWave_solvesDetKdVBurgers one_ne_zero one_ne_zero (1 / 2)

/-! ### 4. Variable-coefficient exponential Burgers exact wave -/

/-- Exact traveling-front profile `V(t, x) = 2 / (1 + exp(-1 - x - exp(t)))` for the
exponentially weighted variable-coefficient Burgers equation
`∂_t V = exp(t) ∂_{xx} V + exp(t) V ∂_x V`. -/
@[nolint defsWithUnderscore]
def expBurgersWave (t x : ℝ) : ℝ :=
  2 / (1 + Real.exp (-1 - x - Real.exp t))

/-- Unapplied definitional characterization of `expBurgersWave`. -/
theorem expBurgersWave_def :
    expBurgersWave = fun t x ↦ 2 / (1 + Real.exp (-1 - x - Real.exp t)) := by
  rfl

/-- Pointwise evaluation of `expBurgersWave`. -/
@[simp]
theorem expBurgersWave_apply (t x : ℝ) :
    expBurgersWave t x = 2 / (1 + Real.exp (-1 - x - Real.exp t)) := by
  rfl

/-- Initial spatial profile of `expBurgersWave` at `t = 0`. -/
theorem expBurgersWave_zero (x : ℝ) :
    expBurgersWave 0 x = 2 / (1 + Real.exp (-2 - x)) := by
  rw [expBurgersWave_apply, Real.exp_zero]
  ring_nf

/-- Strict positivity of `expBurgersWave` on `ℝ × ℝ`. -/
theorem expBurgersWave_pos (t x : ℝ) : 0 < expBurgersWave t x := by
  rw [expBurgersWave_apply]
  positivity

/-- Strict monotonicity of `expBurgersWave` in time at every fixed spatial point `x`. -/
theorem expBurgersWave_strictMono_time (x : ℝ) : StrictMono (fun t ↦ expBurgersWave t x) := by
  intro t₁ t₂ ht
  dsimp only
  rw [expBurgersWave_apply, expBurgersWave_apply]
  have he : Real.exp (-1 - x - Real.exp t₂) < Real.exp (-1 - x - Real.exp t₁) :=
    Real.exp_lt_exp.mpr (by linarith [Real.exp_lt_exp.mpr ht])
  exact div_lt_div_of_pos_left two_pos (by positivity) (by linarith)

/-- Joint space-time smoothness of `expBurgersWave`. -/
theorem contDiff_expBurgersWave {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry expBurgersWave) := by
  have heq : Function.uncurry expBurgersWave =
      fun p : ℝ × ℝ ↦ 2 / (1 + Real.exp (-1 - p.2 - Real.exp p.1)) := by
    ext ⟨t, x⟩; rfl
  rw [heq]
  have hexp : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.exp (-1 - p.2 - Real.exp p.1)) :=
    Real.contDiff_exp.comp
      (((contDiff_const.sub contDiff_snd).sub (Real.contDiff_exp.comp contDiff_fst)))
  exact contDiff_const.div (contDiff_const.add hexp) fun p ↦ by positivity

/-- Spatial smoothness of `expBurgersWave` at fixed time `t`. -/
theorem contDiff_expBurgersWave_space {n : WithTop ℕ∞} (t : ℝ) :
    ContDiff ℝ n (expBurgersWave t) := by
  have heq : expBurgersWave t = (Function.uncurry expBurgersWave) ∘ fun x ↦ (t, x) := by
    ext x; rfl
  rw [heq]
  exact contDiff_expBurgersWave.comp (contDiff_const.prodMk contDiff_id)

private lemma hasDerivAt_expBurgersWave_time (t x : ℝ) :
    HasDerivAt (fun s ↦ expBurgersWave s x)
      (2 * Real.exp t * Real.exp (-1 - x - Real.exp t) /
        (1 + Real.exp (-1 - x - Real.exp t)) ^ 2) t := by
  have hfun : (fun s ↦ expBurgersWave s x) =
      fun s ↦ 2 / (1 + Real.exp (-1 - x - Real.exp s)) :=
    funext fun s ↦ expBurgersWave_apply s x
  rw [hfun]
  let E : ℝ → ℝ := fun s ↦ Real.exp (-1 - x - Real.exp s)
  have hden : 1 + E t ≠ 0 := by dsimp [E]; positivity
  have hinner : HasDerivAt (fun s ↦ -1 - x - Real.exp s) (-Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_sub (-1 - x)
  have hE : HasDerivAt E (E t * (-Real.exp t)) t := hinner.exp
  have h1E : HasDerivAt (fun s ↦ 1 + E s) (E t * (-Real.exp t)) t :=
    hE.const_add 1
  have hdiv := (hasDerivAt_const t (2 : ℝ)).div h1E hden
  exact hdiv.congr_deriv (by dsimp [E]; field_simp [hden]; ring)

private lemma hasDerivAt_expBurgersWave_space (t x : ℝ) :
    HasDerivAt (expBurgersWave t)
      (2 * Real.exp (-1 - x - Real.exp t) /
        (1 + Real.exp (-1 - x - Real.exp t)) ^ 2) x := by
  have hfun : expBurgersWave t = fun y ↦ 2 / (1 + Real.exp (-1 - y - Real.exp t)) :=
    funext fun y ↦ expBurgersWave_apply t y
  rw [hfun]
  let E : ℝ → ℝ := fun y ↦ Real.exp (-1 - y - Real.exp t)
  have hden : 1 + E x ≠ 0 := by dsimp [E]; positivity
  have hinner : HasDerivAt (fun y ↦ -1 - y - Real.exp t) (-1) x :=
    (((hasDerivAt_id x).const_sub (-1)).sub_const (Real.exp t))
  have hE : HasDerivAt E (E x * (-1)) x := hinner.exp
  have h1E : HasDerivAt (fun y ↦ 1 + E y) (E x * (-1)) x :=
    hE.const_add 1
  have hdiv := (hasDerivAt_const x (2 : ℝ)).div h1E hden
  exact hdiv.congr_deriv (by dsimp [E]; field_simp [hden]; ring)

private lemma hasDerivAt_expBurgersWave_space2 (t x : ℝ) :
    HasDerivAt (deriv (expBurgersWave t))
      (2 * Real.exp (-1 - x - Real.exp t) * (Real.exp (-1 - x - Real.exp t) - 1) /
        (1 + Real.exp (-1 - x - Real.exp t)) ^ 3) x := by
  let E : ℝ → ℝ := fun y ↦ Real.exp (-1 - y - Real.exp t)
  have hfun : deriv (expBurgersWave t) = fun y ↦ 2 * E y / (1 + E y) ^ 2 :=
    funext fun y ↦ (hasDerivAt_expBurgersWave_space t y).deriv
  rw [hfun]
  have h1E_pos : 0 < 1 + E x := by dsimp [E]; positivity
  have h1E_ne : 1 + E x ≠ 0 := h1E_pos.ne'
  have hsq_ne : (1 + E x) ^ 2 ≠ 0 := pow_ne_zero 2 h1E_ne
  have hinner : HasDerivAt (fun y ↦ -1 - y - Real.exp t) (-1) x :=
    (((hasDerivAt_id x).const_sub (-1)).sub_const (Real.exp t))
  have hE : HasDerivAt E (-E x) x :=
    hinner.exp.congr_deriv (by dsimp [E]; ring)
  have hnum : HasDerivAt (fun y ↦ 2 * E y) (-2 * E x) x :=
    (hE.const_mul 2).congr_deriv (by ring)
  have hden : HasDerivAt (fun y ↦ (1 + E y) ^ 2) (-2 * (1 + E x) * E x) x :=
    ((hE.const_add 1).pow 2).congr_deriv (by ring)
  exact (hnum.div hden hsq_ne).congr_deriv (by field_simp [h1E_ne]; ring)

/-- Exact classical solution property of `expBurgersWave`:
`V(t, x) = 2 / (1 + exp(-1 - x - exp t))` solves the variable-coefficient deterministic Burgers
equation `∂_t V = exp(t) ∂_{xx} V + exp(t) V ∂_x V` on all of `ℝ × ℝ`. -/
theorem expBurgersWave_solvesDetKdVBurgers :
    SolvesDetKdVBurgers 0 Real.exp Real.exp 0 0 expBurgersWave := by
  refine ⟨contDiff_expBurgersWave, fun t ↦ contDiff_expBurgersWave_space t, fun t x ↦ ?_⟩
  change deriv (fun s ↦ expBurgersWave s x) t =
    0 * deriv (deriv (deriv (expBurgersWave t))) x +
      Real.exp t * deriv (deriv (expBurgersWave t)) x +
      Real.exp t * expBurgersWave t x * deriv (expBurgersWave t) x +
      0 * deriv (expBurgersWave t) x +
      0 * expBurgersWave t x
  rw [(hasDerivAt_expBurgersWave_time t x).deriv, (hasDerivAt_expBurgersWave_space2 t x).deriv,
    (hasDerivAt_expBurgersWave_space t x).deriv, expBurgersWave_apply]
  have hden : 1 + Real.exp (-1 - x - Real.exp t) ≠ 0 := by positivity
  field_simp [hden]
  ring

/-! ### 5. Smooth spatially bounded dispersive linear KdV wave -/

/-- Exact dispersive traveling-wave profile
`v(t, x) = exp((γ - μ k²) t) cos(k x + (α k - δ k³) t)` for the constant-coefficient linear KdV
equation `∂_t v = δ ∂_{xxx} v + μ ∂_{xx} v + α ∂_x v + γ v`. -/
@[nolint defsWithUnderscore]
def linearKdVDispWave (δ μ α γ k t x : ℝ) : ℝ :=
  Real.exp ((γ - μ * k ^ 2) * t) * Real.cos (k * x + (α * k - δ * k ^ 3) * t)

/-- Unapplied definitional characterization of `linearKdVDispWave`. -/
theorem linearKdVDispWave_def :
    linearKdVDispWave = fun δ μ α γ k t x ↦
      Real.exp ((γ - μ * k ^ 2) * t) * Real.cos (k * x + (α * k - δ * k ^ 3) * t) := by
  rfl

/-- Pointwise evaluation of `linearKdVDispWave`. -/
@[simp]
theorem linearKdVDispWave_apply (δ μ α γ k t x : ℝ) :
    linearKdVDispWave δ μ α γ k t x =
      Real.exp ((γ - μ * k ^ 2) * t) * Real.cos (k * x + (α * k - δ * k ^ 3) * t) := by
  rfl

/-- Initial spatial profile of `linearKdVDispWave` at `t = 0`. -/
theorem linearKdVDispWave_zero (δ μ α γ k x : ℝ) :
    linearKdVDispWave δ μ α γ k 0 x = Real.cos (k * x) := by
  simp [linearKdVDispWave_apply]

/-- Uniform spatial bound on `linearKdVDispWave` at time `t`. -/
theorem abs_linearKdVDispWave_le (δ μ α γ k t x : ℝ) :
    |linearKdVDispWave δ μ α γ k t x| ≤ Real.exp ((γ - μ * k ^ 2) * t) := by
  rw [linearKdVDispWave_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Non-constancy in space of `linearKdVDispWave` for every nonzero wavenumber `k ≠ 0`. -/
theorem linearKdVDispWave_nonconstant {k : ℝ} (hk : k ≠ 0) (δ μ α γ : ℝ) :
    ∃ x : ℝ, linearKdVDispWave δ μ α γ k 0 x ≠ linearKdVDispWave δ μ α γ k 0 0 := by
  refine ⟨Real.pi / k, ?_⟩
  rw [linearKdVDispWave_zero, linearKdVDispWave_zero, mul_div_cancel₀ _ hk, mul_zero,
    Real.cos_pi, Real.cos_zero]
  norm_num

/-- Joint space-time smoothness of `linearKdVDispWave`. -/
theorem contDiff_linearKdVDispWave {n : WithTop ℕ∞} (δ μ α γ k : ℝ) :
    ContDiff ℝ n (Function.uncurry (linearKdVDispWave δ μ α γ k)) := by
  have heq : Function.uncurry (linearKdVDispWave δ μ α γ k) = fun p : ℝ × ℝ ↦
      Real.exp ((γ - μ * k ^ 2) * p.1) * Real.cos (k * p.2 + (α * k - δ * k ^ 3) * p.1) := by
    ext ⟨t, x⟩; rfl
  rw [heq]
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
    (Real.contDiff_cos.comp
      ((contDiff_const.mul contDiff_snd).add (contDiff_const.mul contDiff_fst)))

/-- Spatial smoothness of `linearKdVDispWave` at fixed time `t`. -/
theorem contDiff_linearKdVDispWave_space {n : WithTop ℕ∞} (δ μ α γ k t : ℝ) :
    ContDiff ℝ n (linearKdVDispWave δ μ α γ k t) := by
  have heq : linearKdVDispWave δ μ α γ k t =
      (Function.uncurry (linearKdVDispWave δ μ α γ k)) ∘ fun x ↦ (t, x) := by
    ext x; rfl
  rw [heq]
  exact (contDiff_linearKdVDispWave δ μ α γ k).comp (contDiff_const.prodMk contDiff_id)

private lemma deriv_linearKdVDispWave_time (δ μ α γ k t x : ℝ) :
    deriv (fun s ↦ linearKdVDispWave δ μ α γ k s x) t =
      Real.exp ((γ - μ * k ^ 2) * t) *
        ((γ - μ * k ^ 2) * Real.cos (k * x + (α * k - δ * k ^ 3) * t) -
          (α * k - δ * k ^ 3) * Real.sin (k * x + (α * k - δ * k ^ 3) * t)) := by
  have hfun : (fun s ↦ linearKdVDispWave δ μ α γ k s x) = fun s ↦
      Real.exp ((γ - μ * k ^ 2) * s) * Real.cos (k * x + (α * k - δ * k ^ 3) * s) :=
    funext fun s ↦ linearKdVDispWave_apply δ μ α γ k s x
  rw [hfun]
  have hl1 : HasDerivAt (fun s ↦ (γ - μ * k ^ 2) * s) (γ - μ * k ^ 2) t :=
    ((hasDerivAt_id t).const_mul (γ - μ * k ^ 2)).congr_deriv (mul_one _)
  have h1 : HasDerivAt (fun s ↦ Real.exp ((γ - μ * k ^ 2) * s))
      (Real.exp ((γ - μ * k ^ 2) * t) * (γ - μ * k ^ 2)) t :=
    (Real.hasDerivAt_exp _).comp t hl1
  have hl2 := hasDerivAt_const_add_mul (k * x) (α * k - δ * k ^ 3) t
  have h2 : HasDerivAt (fun s ↦ Real.cos (k * x + (α * k - δ * k ^ 3) * s))
      (-Real.sin (k * x + (α * k - δ * k ^ 3) * t) * (α * k - δ * k ^ 3)) t :=
    (Real.hasDerivAt_cos _).comp t hl2
  exact ((h1.mul h2).congr_deriv (by ring)).deriv

private lemma deriv_linearKdVDispWave_space (δ μ α γ k t x : ℝ) :
    deriv (linearKdVDispWave δ μ α γ k t) x =
      Real.exp ((γ - μ * k ^ 2) * t) *
        (-k * Real.sin (k * x + (α * k - δ * k ^ 3) * t)) := by
  have hfun : linearKdVDispWave δ μ α γ k t = fun y ↦
      Real.exp ((γ - μ * k ^ 2) * t) * Real.cos (k * y + (α * k - δ * k ^ 3) * t) :=
    funext fun y ↦ linearKdVDispWave_apply δ μ α γ k t y
  rw [hfun]
  have hl := hasDerivAt_mul_add_const k ((α * k - δ * k ^ 3) * t) x
  have hc := ((Real.hasDerivAt_cos _).comp x hl).const_mul (Real.exp ((γ - μ * k ^ 2) * t))
  exact (hc.congr_deriv (by ring)).deriv

private lemma deriv2_linearKdVDispWave_space (δ μ α γ k t x : ℝ) :
    deriv (deriv (linearKdVDispWave δ μ α γ k t)) x =
      Real.exp ((γ - μ * k ^ 2) * t) *
        (-(k ^ 2) * Real.cos (k * x + (α * k - δ * k ^ 3) * t)) := by
  have hfun : deriv (linearKdVDispWave δ μ α γ k t) =
      fun y ↦ (Real.exp ((γ - μ * k ^ 2) * t) * (-k)) *
        Real.sin (k * y + (α * k - δ * k ^ 3) * t) := by
    ext y; rw [deriv_linearKdVDispWave_space]; ring
  rw [hfun]
  have hl := hasDerivAt_mul_add_const k ((α * k - δ * k ^ 3) * t) x
  have hs := ((Real.hasDerivAt_sin _).comp x hl).const_mul
    (Real.exp ((γ - μ * k ^ 2) * t) * (-k))
  exact (hs.congr_deriv (by ring)).deriv

private lemma deriv3_linearKdVDispWave_space (δ μ α γ k t x : ℝ) :
    deriv (deriv (deriv (linearKdVDispWave δ μ α γ k t))) x =
      Real.exp ((γ - μ * k ^ 2) * t) *
        (k ^ 3 * Real.sin (k * x + (α * k - δ * k ^ 3) * t)) := by
  have hfun : deriv (deriv (linearKdVDispWave δ μ α γ k t)) =
      fun y ↦ (Real.exp ((γ - μ * k ^ 2) * t) * (-(k ^ 2))) *
        Real.cos (k * y + (α * k - δ * k ^ 3) * t) := by
    ext y; rw [deriv2_linearKdVDispWave_space]; ring
  rw [hfun]
  have hl := hasDerivAt_mul_add_const k ((α * k - δ * k ^ 3) * t) x
  have hc := ((Real.hasDerivAt_cos _).comp x hl).const_mul
    (Real.exp ((γ - μ * k ^ 2) * t) * (-(k ^ 2)))
  exact (hc.congr_deriv (by ring)).deriv

/-- Exact classical solution property of `linearKdVDispWave`: for all real parameters
`δ, μ, α, γ, k`, `linearKdVDispWave δ μ α γ k` solves the constant-coefficient linear KdV
equation `∂_t v = δ ∂_{xxx} v + μ ∂_{xx} v + α ∂_x v + γ v` on all of `ℝ × ℝ`. -/
theorem linearKdVDispWave_solvesDetLinearKdV (δ μ α γ k : ℝ) :
    SolvesDetLinearKdV (fun _ ↦ δ) (fun _ ↦ μ) (fun _ ↦ α) (fun _ ↦ γ)
      (linearKdVDispWave δ μ α γ k) := by
  refine ⟨contDiff_linearKdVDispWave δ μ α γ k,
    fun t ↦ contDiff_linearKdVDispWave_space δ μ α γ k t, fun t x ↦ ?_⟩
  change deriv (fun s ↦ linearKdVDispWave δ μ α γ k s x) t =
    δ * deriv (deriv (deriv (linearKdVDispWave δ μ α γ k t))) x +
      μ * deriv (deriv (linearKdVDispWave δ μ α γ k t)) x +
      α * deriv (linearKdVDispWave δ μ α γ k t) x +
      γ * linearKdVDispWave δ μ α γ k t x
  rw [deriv_linearKdVDispWave_time, deriv3_linearKdVDispWave_space,
    deriv2_linearKdVDispWave_space, deriv_linearKdVDispWave_space, linearKdVDispWave_apply]
  ring

/-- Corollary viewing `linearKdVDispWave` as a classical solution of `SolvesDetKdVBurgers` with
zero Burgers coefficient `β = 0`. -/
theorem linearKdVDispWave_solvesDetKdVBurgers (δ μ α γ k : ℝ) :
    SolvesDetKdVBurgers (fun _ ↦ δ) (fun _ ↦ μ) 0 (fun _ ↦ α) (fun _ ↦ γ)
      (linearKdVDispWave δ μ α γ k) :=
  (solvesDetLinearKdV_iff_solvesDetKdVBurgers_zero_beta _ _ _ _ _).mp
    (linearKdVDispWave_solvesDetLinearKdV δ μ α γ k)

end Papers.arxiv_2403_19959

end
end
