module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rand Asswad, Eugenio Cinquemani, Jean-Luc
   Gouzé, "Kalman-based approaches for online estimation of bioreactor dynamics from fluorescent
   reporter measurements", arXiv:2404.16649, https://arxiv.org/abs/2404.16649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bioreactor Dynamics, Conservation Laws, and Invariance

This module formalizes Section 2 and Subsection 2.1 (`Conservation relations`) of
Asswad, Cinquemani, and Gouzé (`arXiv:2404.16649`):

1. **General CSTR dynamics (`\eqref{eq:chemostat}`) and conservation relations**:
   `cstrRhs`, `IsCstrSolution`, conservation matrices (`Π * N = 0`), linear conservation ODE
   `\eqref{eq:conservation_dyn}` (`hasDerivAt_conservation_of_isCstrSolution`), batch-mode
   invariance (`d = 0`), closed-form exponential relaxation (`conservation_eq_of_isCstrSolution`),
   the conservation manifold `\Sigma = {x | Π *ᵥ cstrRhs ... x = 0}`, positive invariance, and
   exponential attractivity (`tendsto_conservation_of_isCstrSolution`).
2. **Fluorescent reporter bioreactor model (`\eqref{eq:fluo}`)**:
   `fluoRhs`, `IsFluoSolution`, stoichiometric vector `fluoStoichMat`, feed vector `fluoInflow`,
   equivalence with the CSTR form (`fluoRhs_eq_cstrRhs`), and the $2 \times 3$ conservation matrix
   `fluoConsMat` (`\eqref{eq:cons_fluo}`) with `fluoConsMat * fluoStoichMat = 0` and rank $2$.
3. **Orthant forward invariance**: positivity of biomass (`e > 0` when `e(t₀) > 0`), fluorescent
   reporter (`f ≥ 0`), and substrate (`s > 0` for `t > t₀`) along trajectories in `\Omega = ℝ₊³`.

## Main declarations

- `Papers.arxiv_2404_16649.cstrRhs`, `Papers.arxiv_2404_16649.IsCstrSolution`,
  `Papers.arxiv_2404_16649.hasDerivAt_conservation_of_isCstrSolution`,
  `Papers.arxiv_2404_16649.conservation_eq_of_isCstrSolution`,
  `Papers.arxiv_2404_16649.conservationManifold`,
  `Papers.arxiv_2404_16649.mem_conservationManifold_iff_of_pos`,
  `Papers.arxiv_2404_16649.mem_conservationManifold_of_mem_of_isCstrSolution`,
  `Papers.arxiv_2404_16649.tendsto_conservation_of_isCstrSolution`.
- `Papers.arxiv_2404_16649.fluoRhs`, `Papers.arxiv_2404_16649.IsFluoSolution`,
  `Papers.arxiv_2404_16649.fluoStoichMat`, `Papers.arxiv_2404_16649.fluoInflow`,
  `Papers.arxiv_2404_16649.fluoRate`, `Papers.arxiv_2404_16649.fluoRhs_eq_cstrRhs`,
  `Papers.arxiv_2404_16649.fluoConsMat`,
  `Papers.arxiv_2404_16649.fluoConsMat_mul_fluoStoichMat`,
  `Papers.arxiv_2404_16649.rank_fluoConsMat`,
  `Papers.arxiv_2404_16649.fluoSolution_biomass_eq`,
  `Papers.arxiv_2404_16649.fluoSolution_nonneg`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2404.16649`):
- : `cstrRhs`, `IsCstrSolution`.
- : `fluoRhs`, `IsFluoSolution`, `fluoStoichMat`, `fluoInflow`, `fluoRate`,
  `fluoRhs_eq_cstrRhs`.
- : `hasDerivAt_conservation_of_isCstrSolution`,
  `conservation_eq_of_isCstrSolution`, `conservationManifold`,
  `mem_conservationManifold_of_mem_of_isCstrSolution`, `tendsto_conservation_of_isCstrSolution`.
- : `fluoConsMat`, `fluoConsMat_mul_fluoStoichMat`, `rank_fluoConsMat`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix

namespace Papers.arxiv_2404_16649

private lemma eq_of_hasDerivAt_eq_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) : f b = f a := by
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hf t (interior_subset ht)).deriv])
  have hanti : AntitoneOn f (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by rw [(hf t (interior_subset ht)).deriv])
  exact le_antisymm (hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

/-! ### 1. General CSTR Model and Conservation Relations -/

section GeneralCSTR

variable {n q l : ℕ}

/-- Right-hand side of the general continuously stirred-tank bioreactor (CSTR) model
`\dot{x} = N r(x, t) + d(x_{\mathrm{in}} - x)` (`\eqref{eq:chemostat}`). -/
noncomputable def cstrRhs (N : Matrix (Fin n) (Fin q) ℝ)
    (r : (Fin n → ℝ) → ℝ → Fin q → ℝ)
    (d : ℝ) (xin : Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ) : Fin n → ℝ :=
  N *ᵥ r x t + d • (xin - x)

/-- Definitional formula for `cstrRhs`. -/
theorem cstrRhs_def (N : Matrix (Fin n) (Fin q) ℝ) (r : (Fin n → ℝ) → ℝ → Fin q → ℝ)
    (d : ℝ) (xin : Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    cstrRhs N r d xin x t = N *ᵥ r x t + d • (xin - x) := rfl

/-- Entrywise evaluation of `cstrRhs`. -/
@[simp, grind =]
lemma cstrRhs_apply (N : Matrix (Fin n) (Fin q) ℝ) (r : (Fin n → ℝ) → ℝ → Fin q → ℝ)
    (d : ℝ) (xin : Fin n → ℝ) (x : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    cstrRhs N r d xin x t i = (N *ᵥ r x t) i + d * (xin i - x i) := rfl

/-- A trajectory `x : ℝ → Fin n → ℝ` is a classical solution on `I : Set ℝ` of the CSTR
system `\eqref{eq:chemostat}`. -/
def IsCstrSolution (N : Matrix (Fin n) (Fin q) ℝ) (r : (Fin n → ℝ) → ℝ → Fin q → ℝ)
    (d : ℝ) (xin : Fin n → ℝ) (I : Set ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (cstrRhs N r d xin (x t) t) t

/-- Definitional unfolding of `IsCstrSolution`. -/
theorem isCstrSolution_def (N : Matrix (Fin n) (Fin q) ℝ) (r : (Fin n → ℝ) → ℝ → Fin q → ℝ)
    (d : ℝ) (xin : Fin n → ℝ) (I : Set ℝ) (x : ℝ → Fin n → ℝ) :
    IsCstrSolution N r d xin I x = ∀ t ∈ I, HasDerivAt x (cstrRhs N r d xin (x t) t) t := rfl

/-- Coordinatewise derivative along a CSTR solution. -/
theorem hasDerivAt_coord_of_isCstrSolution {N : Matrix (Fin n) (Fin q) ℝ}
    {r : (Fin n → ℝ) → ℝ → Fin q → ℝ} {d : ℝ} {xin : Fin n → ℝ} {I : Set ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsCstrSolution N r d xin I x) {t : ℝ} (ht : t ∈ I) (i : Fin n) :
    HasDerivAt (fun s ↦ x s i) (cstrRhs N r d xin (x t) t i) t :=
  (hasDerivAt_pi.mp (hx t ht)) i

/-- **Conservation law dynamics (`\eqref{eq:conservation_dyn}`)**: if `Π * N = 0`, then along any
CSTR trajectory `x`, the auxiliary state `σ(t) = Π *ᵥ x(t)` satisfies
`\dot{σ}(t) = d (Π *ᵥ x_{\mathrm{in}} - σ(t))`. -/
theorem hasDerivAt_conservation_of_isCstrSolution {N : Matrix (Fin n) (Fin q) ℝ}
    {r : (Fin n → ℝ) → ℝ → Fin q → ℝ} {d : ℝ} {xin : Fin n → ℝ} {I : Set ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsCstrSolution N r d xin I x)
    {Pi : Matrix (Fin l) (Fin n) ℝ} (hPi : Pi * N = 0) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ Pi *ᵥ x s) (d • (Pi *ᵥ xin - Pi *ᵥ x t)) t := by
  have hcomp : ∀ i : Fin l, HasDerivAt (fun s ↦ (Pi *ᵥ x s) i)
      ((d • (Pi *ᵥ xin - Pi *ᵥ x t)) i) t := by
    intro i
    have hsum : HasDerivAt (fun s ↦ ∑ j : Fin n, Pi i j * x s j)
        (∑ j : Fin n, Pi i j * cstrRhs N r d xin (x t) t j) t :=
      HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_coord_of_isCstrSolution hx ht j).const_mul (Pi i j)
    have heq : (∑ j : Fin n, Pi i j * cstrRhs N r d xin (x t) t j) =
        (d • (Pi *ᵥ xin - Pi *ᵥ x t)) i := by
      have hPiN_row : ∑ j : Fin n, Pi i j * (N *ᵥ r (x t) t) j = 0 := by
        have h0 : ((Pi * N) *ᵥ r (x t) t) i = 0 := by simp [hPi]
        rw [← Matrix.mulVec_mulVec] at h0
        simpa only [Matrix.mulVec, dotProduct] using h0
      simp only [cstrRhs_apply, mul_add, Finset.sum_add_distrib]
      rw [hPiN_row, zero_add]
      simp only [_root_.Pi.smul_apply, _root_.Pi.sub_apply, Matrix.mulVec, dotProduct,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    exact heq ▸ hsum
  exact hasDerivAt_pi.mpr hcomp

/-- In batch mode (`d = 0`), the conservation variable `σ(t) = Π *ᵥ x(t)` is constant along
solutions on `Set.Ici t₀`. -/
theorem conservation_const_of_dilution_zero {N : Matrix (Fin n) (Fin q) ℝ}
    {r : (Fin n → ℝ) → ℝ → Fin q → ℝ} {xin : Fin n → ℝ} {t₀ : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsCstrSolution N r 0 xin (Set.Ici t₀) x)
    {Pi : Matrix (Fin l) (Fin n) ℝ} (hPi : Pi * N = 0) {t : ℝ} (ht : t₀ ≤ t) :
    Pi *ᵥ x t = Pi *ᵥ x t₀ := by
  ext i
  refine eq_of_hasDerivAt_eq_zero_on_Icc (f := fun s ↦ (Pi *ᵥ x s) i) ht fun s hs ↦ ?_
  have hd := (hasDerivAt_pi.mp (hasDerivAt_conservation_of_isCstrSolution hx hPi hs.1)) i
  simpa using hd

/-- **Closed-form trajectory of the conservation variable**: along any CSTR solution on
`Set.Ici t₀`,
`\sigma(t) = \Pi x_{\mathrm{in}} + e^{-d(t - t_0)}(\sigma(t_0) - \Pi x_{\mathrm{in}})`. -/
theorem conservation_eq_of_isCstrSolution {N : Matrix (Fin n) (Fin q) ℝ}
    {r : (Fin n → ℝ) → ℝ → Fin q → ℝ} {d : ℝ} {xin : Fin n → ℝ} {t₀ : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsCstrSolution N r d xin (Set.Ici t₀) x)
    {Pi : Matrix (Fin l) (Fin n) ℝ} (hPi : Pi * N = 0) {t : ℝ} (ht : t₀ ≤ t) :
    Pi *ᵥ x t = Pi *ᵥ xin + Real.exp (-d * (t - t₀)) • (Pi *ᵥ x t₀ - Pi *ᵥ xin) := by
  let g : ℝ → Fin l → ℝ := fun s ↦ Real.exp (d * (s - t₀)) • (Pi *ᵥ x s - Pi *ᵥ xin)
  have hg_deriv : ∀ s ∈ Set.Ici t₀, HasDerivAt g 0 s := fun s hs ↦ by
    have hσ := hasDerivAt_conservation_of_isCstrSolution hx hPi hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (d * (u - t₀))) (Real.exp (d * (s - t₀)) * d) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀ |>.const_mul d).exp
    have hsub : HasDerivAt (fun u ↦ Pi *ᵥ x u - Pi *ᵥ xin)
        (d • (Pi *ᵥ xin - Pi *ᵥ x s)) s := hσ.sub_const (Pi *ᵥ xin)
    convert hexp.smul hsub using 1
    ext i
    simp only [_root_.Pi.zero_apply, _root_.Pi.smul_apply, _root_.Pi.add_apply,
      _root_.Pi.sub_apply, smul_eq_mul]
    ring
  have hg_eq : g t = g t₀ := by
    ext i
    refine eq_of_hasDerivAt_eq_zero_on_Icc (f := fun s ↦ g s i) ht fun s hs ↦ ?_
    exact (hasDerivAt_pi.mp (hg_deriv s hs.1)) i
  have hgt0 : g t₀ = Pi *ᵥ x t₀ - Pi *ᵥ xin := by simp [g]
  rw [hgt0] at hg_eq
  ext i
  have hi := congrFun hg_eq i
  simp only [g, _root_.Pi.smul_apply, _root_.Pi.sub_apply, smul_eq_mul] at hi
  have hmul := congrArg (fun z ↦ Real.exp (-d * (t - t₀)) * z) hi
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have hexp0 : -d * (t - t₀) + d * (t - t₀) = 0 := by ring
  rw [hexp0, Real.exp_zero, one_mul] at hmul
  simp only [_root_.Pi.add_apply, _root_.Pi.smul_apply, _root_.Pi.sub_apply, smul_eq_mul]
  linarith

/-- The **conservation manifold** `\Sigma = \{x \in \mathbb{R}^n \mid \Pi \dot{x} = 0\}`
defined as the nullcline of the conservation law. -/
def conservationManifold (Pi : Matrix (Fin l) (Fin n) ℝ) (N : Matrix (Fin n) (Fin q) ℝ)
    (r : (Fin n → ℝ) → ℝ → Fin q → ℝ) (d : ℝ) (xin : Fin n → ℝ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | Pi *ᵥ cstrRhs N r d xin x t = 0}

/-- Characterization of membership in `conservationManifold` when `Π * N = 0` and `d > 0`:
`\Pi \dot{x} = 0 \iff \Pi x = \Pi x_{\mathrm{in}}`. -/
theorem mem_conservationManifold_iff_of_pos {Pi : Matrix (Fin l) (Fin n) ℝ}
    {N : Matrix (Fin n) (Fin q) ℝ} (hPi : Pi * N = 0) (r : (Fin n → ℝ) → ℝ → Fin q → ℝ)
    {d : ℝ} (hd : 0 < d) (xin x : Fin n → ℝ) (t : ℝ) :
    x ∈ conservationManifold Pi N r d xin t ↔ Pi *ᵥ x = Pi *ᵥ xin := by
  simp only [conservationManifold, Set.mem_ofPred_eq, cstrRhs_def, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_sub]
  rw [Matrix.mulVec_mulVec, hPi, Matrix.zero_mulVec, zero_add, smul_eq_zero,
    or_iff_right hd.ne', sub_eq_zero, eq_comm]

/-- **Positive invariance of the conservation manifold `\Sigma`**: if `x(t₀) ∈ \Sigma`, then
`x(t) ∈ \Sigma` for all `t ≥ t₀`. -/
theorem mem_conservationManifold_of_mem_of_isCstrSolution {N : Matrix (Fin n) (Fin q) ℝ}
    {r : (Fin n → ℝ) → ℝ → Fin q → ℝ} {d : ℝ} (hd : 0 < d) {xin : Fin n → ℝ} {t₀ : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsCstrSolution N r d xin (Set.Ici t₀) x)
    {Pi : Matrix (Fin l) (Fin n) ℝ} (hPi : Pi * N = 0)
    (hx₀ : x t₀ ∈ conservationManifold Pi N r d xin t₀) {t : ℝ} (ht : t₀ ≤ t) :
    x t ∈ conservationManifold Pi N r d xin t := by
  rw [mem_conservationManifold_iff_of_pos hPi r hd] at hx₀ ⊢
  rw [conservation_eq_of_isCstrSolution hx hPi ht, hx₀, sub_self, smul_zero, add_zero]

/-- **Exponential attractivity of the conservation manifold `\Sigma`**: for `d > 0`,
`\sigma(t) = \Pi x(t) \to \Pi x_{\mathrm{in}}` exponentially as `t \to \infty`. -/
theorem tendsto_conservation_of_isCstrSolution {N : Matrix (Fin n) (Fin q) ℝ}
    {r : (Fin n → ℝ) → ℝ → Fin q → ℝ} {d : ℝ} (hd : 0 < d) {xin : Fin n → ℝ} {t₀ : ℝ}
    {x : ℝ → Fin n → ℝ} (hx : IsCstrSolution N r d xin (Set.Ici t₀) x)
    {Pi : Matrix (Fin l) (Fin n) ℝ} (hPi : Pi * N = 0) :
    Tendsto (fun t ↦ Pi *ᵥ x t) atTop (𝓝 (Pi *ᵥ xin)) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-d * (t - t₀))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have h1 : Tendsto (fun t : ℝ ↦ t - t₀) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-t₀) tendsto_id
    exact Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd) h1
  have hlim : Tendsto (fun t : ℝ ↦ Pi *ᵥ xin +
      Real.exp (-d * (t - t₀)) • (Pi *ᵥ x t₀ - Pi *ᵥ xin)) atTop
      (𝓝 (Pi *ᵥ xin + (0 : ℝ) • (Pi *ᵥ x t₀ - Pi *ᵥ xin))) :=
    tendsto_const_nhds.add (hexp.smul_const _)
  rw [zero_smul, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact (conservation_eq_of_isCstrSolution hx hPi ht).symm

end GeneralCSTR

/-! ### 2. Fluorescent Reporter Bioreactor Dynamics (`\eqref{eq:fluo}`) -/

section FluorescentModel

/-- Right-hand side of the single-species fluorescent reporter bioreactor model (`\eqref{eq:fluo}`)
for state `x = (s, e, f)ᵀ ∈ ℝ³`:
- `\dot{s} = -\frac{1}{\gamma}\mu(x, t) e + d(s_{\mathrm{in}} - s)`,
- `\dot{e} = (1 - \alpha)\mu(x, t) e - d e`,
- `\dot{f} = \alpha\mu(x, t) e - d f`. -/
noncomputable def fluoRhs (mu : (Fin 3 → ℝ) → ℝ → ℝ) (alpha sin gamma d : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  ![-(1 / gamma) * mu x t * x 1 + d * (sin - x 0),
    (1 - alpha) * mu x t * x 1 - d * x 1,
    alpha * mu x t * x 1 - d * x 2]

/-- Definitional formula for `fluoRhs`. -/
theorem fluoRhs_def (mu : (Fin 3 → ℝ) → ℝ → ℝ) (alpha sin gamma d : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    fluoRhs mu alpha sin gamma d x t =
      ![-(1 / gamma) * mu x t * x 1 + d * (sin - x 0),
        (1 - alpha) * mu x t * x 1 - d * x 1,
        alpha * mu x t * x 1 - d * x 2] := rfl

/-- Component 0 (`\dot{s}`) of `fluoRhs`. -/
@[simp, grind =]
lemma fluoRhs_zero (mu : (Fin 3 → ℝ) → ℝ → ℝ) (alpha sin gamma d : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    fluoRhs mu alpha sin gamma d x t 0 = -(1 / gamma) * mu x t * x 1 + d * (sin - x 0) := rfl

/-- Component 1 (`\dot{e}`) of `fluoRhs`. -/
@[simp, grind =]
lemma fluoRhs_one (mu : (Fin 3 → ℝ) → ℝ → ℝ) (alpha sin gamma d : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    fluoRhs mu alpha sin gamma d x t 1 = (1 - alpha) * mu x t * x 1 - d * x 1 := rfl

/-- Component 2 (`\dot{f}`) of `fluoRhs`. -/
@[simp, grind =]
lemma fluoRhs_two (mu : (Fin 3 → ℝ) → ℝ → ℝ) (alpha sin gamma d : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    fluoRhs mu alpha sin gamma d x t 2 = alpha * mu x t * x 1 - d * x 2 := rfl

/-- A classical solution on `I : Set ℝ` of the fluorescent reporter bioreactor ODE
(`\eqref{eq:fluo}`). -/
def IsFluoSolution (mu : (Fin 3 → ℝ) → ℝ → ℝ) (alpha sin gamma d : ℝ)
    (I : Set ℝ) (x : ℝ → Fin 3 → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (fluoRhs mu alpha sin gamma d (x t) t) t

/-- Stoichiometric matrix `N = (-1/\gamma, 1 - \alpha, \alpha)ᵀ ∈ ℝ^{3 × 1}` for
(`\eqref{eq:fluo}`). -/
noncomputable def fluoStoichMat (alpha gamma : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ ![-(1 / gamma), 1 - alpha, alpha] i

/-- Definitional formula for `fluoStoichMat`. -/
theorem fluoStoichMat_def (alpha gamma : ℝ) :
    fluoStoichMat alpha gamma = Matrix.of fun i _ ↦ ![-(1 / gamma), 1 - alpha, alpha] i := rfl

/-- Entrywise evaluation of `fluoStoichMat`. -/
@[simp, grind =]
lemma fluoStoichMat_apply (alpha gamma : ℝ) (i : Fin 3) (j : Fin 1) :
    fluoStoichMat alpha gamma i j = ![-(1 / gamma), 1 - alpha, alpha] i := rfl

/-- Feed concentration vector `x_{\mathrm{in}} = (s_{\mathrm{in}}, 0, 0)ᵀ ∈ ℝ³` for
(`\eqref{eq:fluo}`). -/
def fluoInflow (sin : ℝ) : Fin 3 → ℝ := ![sin, 0, 0]

/-- Entrywise evaluation of `fluoInflow`. -/
@[simp, grind =]
lemma fluoInflow_apply (sin : ℝ) (i : Fin 3) :
    fluoInflow sin i = ![sin, 0, 0] i := rfl

/-- Scalar reaction rate vector `r(x, t) = (\mu(x, t) e) ∈ ℝ¹` for (`\eqref{eq:fluo}`). -/
noncomputable def fluoRate (mu : (Fin 3 → ℝ) → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 1 → ℝ :=
  ![mu x t * x 1]

/-- Entrywise evaluation of `fluoRate`. -/
@[simp, grind =]
lemma fluoRate_apply (mu : (Fin 3 → ℝ) → ℝ → ℝ) (x : Fin 3 → ℝ) (t : ℝ) (j : Fin 1) :
    fluoRate mu x t j = mu x t * x 1 := by
  fin_cases j
  rfl

/-- **Exact CSTR representation of (`\eqref{eq:fluo}`)**: `fluoRhs` coincides with `cstrRhs` for
`N = fluoStoichMat`, `r = fluoRate`, and `x_{\mathrm{in}} = fluoInflow`. -/
theorem fluoRhs_eq_cstrRhs (mu : (Fin 3 → ℝ) → ℝ → ℝ) (alpha sin gamma d : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    fluoRhs mu alpha sin gamma d x t =
      cstrRhs (fluoStoichMat alpha gamma) (fluoRate mu) d (fluoInflow sin) x t := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> ring

/-- Equivalence of `IsFluoSolution` and `IsCstrSolution`. -/
theorem isFluoSolution_iff_isCstrSolution (mu : (Fin 3 → ℝ) → ℝ → ℝ) (alpha sin gamma d : ℝ)
    (I : Set ℝ) (x : ℝ → Fin 3 → ℝ) :
    IsFluoSolution mu alpha sin gamma d I x ↔
      IsCstrSolution (fluoStoichMat alpha gamma) (fluoRate mu) d (fluoInflow sin) I x := by
  simp only [IsFluoSolution, IsCstrSolution, fluoRhs_eq_cstrRhs]

/-- Specific $2 \times 3$ conservation matrix (`\eqref{eq:cons_fluo}`) with rows
`(1, 0, 1/(\alpha\gamma))` and `(0, 1, -(1-\alpha)/\alpha)`. -/
noncomputable def fluoConsMat (alpha gamma : ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  !![1, 0, 1 / (alpha * gamma); 0, 1, -(1 - alpha) / alpha]

/-- Entrywise evaluation of `fluoConsMat`. -/
@[simp, grind =]
lemma fluoConsMat_apply (alpha gamma : ℝ) (i : Fin 2) (j : Fin 3) :
    fluoConsMat alpha gamma i j =
      !![1, 0, 1 / (alpha * gamma); 0, 1, -(1 - alpha) / alpha] i j := rfl

/-- First conservation variable `\sigma_1 = s + \frac{1}{\alpha\gamma} f`. -/
theorem fluoCons_zero_apply (alpha gamma : ℝ) (x : Fin 3 → ℝ) :
    (fluoConsMat alpha gamma *ᵥ x) 0 = x 0 + (1 / (alpha * gamma)) * x 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Second conservation variable `\sigma_2 = e - \frac{1-\alpha}{\alpha} f`. -/
theorem fluoCons_one_apply (alpha gamma : ℝ) (x : Fin 3 → ℝ) :
    (fluoConsMat alpha gamma *ᵥ x) 1 = x 1 - ((1 - alpha) / alpha) * x 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Action of `fluoConsMat` on `fluoInflow sin` gives `(s_{\mathrm{in}}, 0)ᵀ`. -/
theorem fluoConsMat_mulVec_fluoInflow (alpha gamma sin : ℝ) :
    fluoConsMat alpha gamma *ᵥ fluoInflow sin = ![sin, 0] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Left-nullspace annihilator identity**: `\Pi N = 0` for `\alpha \neq 0` and `\gamma \neq 0`. -/
theorem fluoConsMat_mul_fluoStoichMat {alpha gamma : ℝ}
    (halpha : alpha ≠ 0) (hgamma : gamma ≠ 0) :
    fluoConsMat alpha gamma * fluoStoichMat alpha gamma = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [halpha, hgamma] <;>
    ring

/-- The conservation matrix `\Pi` in (`\eqref{eq:cons_fluo}`) has full row rank
`\mathrm{rank}(\Pi) = 2`. -/
theorem rank_fluoConsMat (alpha gamma : ℝ) :
    (fluoConsMat alpha gamma).rank = 2 := by
  have hle : (fluoConsMat alpha gamma).rank ≤ 2 := by
    simpa using (fluoConsMat alpha gamma).rank_le_card_height
  let R : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  have hmul : fluoConsMat alpha gamma * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_three]
  have hge : 2 ≤ (fluoConsMat alpha gamma).rank := by
    have hr := Matrix.rank_mul_le_left (fluoConsMat alpha gamma) R
    rw [hmul, Matrix.rank_one, Fintype.card_fin] at hr
    exact hr
  exact le_antisymm hle hge

/-- Explicit trajectory formulas for the two conservation laws `\sigma_1(t)` and `\sigma_2(t)`
along any solution of (`\eqref{eq:fluo}`) on `Set.Ici t₀`. -/
theorem fluoSolution_conservation_components {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d t₀ : ℝ} (halpha : alpha ≠ 0) (hgamma : gamma ≠ 0)
    {x : ℝ → Fin 3 → ℝ} (hx : IsFluoSolution mu alpha sin gamma d (Set.Ici t₀) x)
    {t : ℝ} (ht : t₀ ≤ t) :
    x t 0 + (1 / (alpha * gamma)) * x t 2 =
      sin + Real.exp (-d * (t - t₀)) * (x t₀ 0 + (1 / (alpha * gamma)) * x t₀ 2 - sin) ∧
    x t 1 - ((1 - alpha) / alpha) * x t 2 =
      Real.exp (-d * (t - t₀)) * (x t₀ 1 - ((1 - alpha) / alpha) * x t₀ 2) := by
  have hcstr := (isFluoSolution_iff_isCstrSolution mu alpha sin gamma d (Set.Ici t₀) x).mp hx
  have heq := conservation_eq_of_isCstrSolution hcstr
    (fluoConsMat_mul_fluoStoichMat halpha hgamma) ht
  refine ⟨?_, ?_⟩
  · have h0 := congrFun heq 0
    rw [fluoConsMat_mulVec_fluoInflow] at h0
    simpa only [fluoCons_zero_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Matrix.cons_val_zero, smul_eq_mul] using h0
  · have h1 := congrFun heq 1
    rw [fluoConsMat_mulVec_fluoInflow] at h1
    simpa only [fluoCons_one_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, smul_eq_mul, zero_add,
      zero_sub, sub_zero, mul_neg] using h1

/-! ### 3. Forward Invariance of the Positive Orthant `\Omega = \mathbb{R}_+^3` -/

/-- **Explicit exponential integrating-factor identity for biomass `e(t)`**: along any solution
of (`\eqref{eq:fluo}`) on `Set.Ici t₀` with `t ↦ \mu(x(t), t)` continuous,
`e(t) = e(t_0) \exp\bigl(\int_{t_0}^t ((1-\alpha)\mu(x(\tau),\tau) - d)\,d\tau\bigr)`. -/
theorem fluoSolution_biomass_eq {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d t₀ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsFluoSolution mu alpha sin gamma d (Set.Ici t₀) x)
    (hmu_cont : Continuous (fun τ ↦ mu (x τ) τ)) {t : ℝ} (ht : t₀ ≤ t) :
    x t 1 = x t₀ 1 * Real.exp (∫ τ in t₀..t, ((1 - alpha) * mu (x τ) τ - d)) := by
  let rate : ℝ → ℝ := fun τ ↦ (1 - alpha) * mu (x τ) τ - d
  have hrate_cont : Continuous rate :=
    (continuous_const.mul hmu_cont).sub continuous_const
  let g : ℝ → ℝ := fun s ↦ x s 1 * Real.exp (-∫ τ in t₀..s, rate τ)
  have hg_deriv : ∀ s ∈ Set.Ici t₀, HasDerivAt g 0 s := fun s hs ↦ by
    have he_deriv : HasDerivAt (fun u ↦ x u 1) (rate s * x s 1) s := by
      have hd := (hasDerivAt_pi.mp (hx s hs)) 1
      convert hd using 1
      simp only [fluoRhs_one, rate]
      ring
    have hint_deriv : HasDerivAt (fun u ↦ ∫ τ in t₀..u, rate τ) (rate s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hrate_cont.intervalIntegrable t₀ s)
        (hrate_cont.stronglyMeasurableAtFilter _ _) hrate_cont.continuousAt
    have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (-∫ τ in t₀..u, rate τ))
        (Real.exp (-∫ τ in t₀..s, rate τ) * (-rate s)) s :=
      hint_deriv.neg.exp
    convert he_deriv.mul hexp_deriv using 1
    ring
  have hg_eq : g t = g t₀ := eq_of_hasDerivAt_eq_zero_on_Icc ht fun s hs ↦ hg_deriv s hs.1
  have hgt0 : g t₀ = x t₀ 1 := by simp [g]
  rw [hgt0] at hg_eq
  have hmul := congrArg (fun z ↦ z * Real.exp (∫ τ in t₀..t, rate τ)) hg_eq
  dsimp only [g] at hmul
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Biomass nonnegativity and strict positivity preservation (`e(t₀) ≥ 0 → e(t) ≥ 0`, and
`e(t₀) > 0 → e(t) > 0`). -/
theorem fluoSolution_biomass_nonneg_and_pos {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d t₀ : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsFluoSolution mu alpha sin gamma d (Set.Ici t₀) x)
    (hmu_cont : Continuous (fun τ ↦ mu (x τ) τ)) :
    (0 ≤ x t₀ 1 → ∀ t ≥ t₀, 0 ≤ x t 1) ∧ (0 < x t₀ 1 → ∀ t ≥ t₀, 0 < x t 1) := by
  refine ⟨fun he₀ t ht ↦ ?_, fun he₀ t ht ↦ ?_⟩
  · rw [fluoSolution_biomass_eq hx hmu_cont ht]
    exact mul_nonneg he₀ (Real.exp_pos _).le
  · rw [fluoSolution_biomass_eq hx hmu_cont ht]
    exact mul_pos he₀ (Real.exp_pos _)

/-- Fluorescent protein nonnegativity preservation (`f(t₀) ≥ 0 → f(t) ≥ 0`) when `\alpha ≥ 0`,
`\mu ≥ 0`, and `e(t₀) ≥ 0`. -/
theorem fluoSolution_fluo_nonneg {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d t₀ : ℝ} (halpha : 0 ≤ alpha)
    (hmu_nonneg : ∀ y t, 0 ≤ mu y t)
    {x : ℝ → Fin 3 → ℝ} (hx : IsFluoSolution mu alpha sin gamma d (Set.Ici t₀) x)
    (hmu_cont : Continuous (fun τ ↦ mu (x τ) τ))
    (he₀ : 0 ≤ x t₀ 1) (hf₀ : 0 ≤ x t₀ 2) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ x t 2 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (d * (s - t₀)) * x s 2
  have hg_deriv : ∀ s ∈ Set.Ici t₀, HasDerivAt g
      (Real.exp (d * (s - t₀)) * (alpha * mu (x s) s * x s 1)) s := fun s hs ↦ by
    have hf_deriv : HasDerivAt (fun u ↦ x u 2) (alpha * mu (x s) s * x s 1 - d * x s 2) s := by
      simpa using (hasDerivAt_pi.mp (hx s hs)) 2
    have hexp : HasDerivAt (fun u ↦ Real.exp (d * (u - t₀))) (Real.exp (d * (s - t₀)) * d) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀ |>.const_mul d).exp
    convert hexp.mul hf_deriv using 1
    ring
  have hg_mono : MonotoneOn g (Set.Ici t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) ?_ ?_ ?_
    · exact fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ici t₀ := interior_subset hs
      rw [(hg_deriv s hs').deriv]
      have he_nonneg : 0 ≤ x s 1 :=
        (fluoSolution_biomass_nonneg_and_pos hx hmu_cont).1 he₀ s hs'
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (mul_nonneg halpha (hmu_nonneg (x s) s)) he_nonneg)
  have hle : g t₀ ≤ g t := hg_mono le_rfl ht ht
  have hgt0 : g t₀ = x t₀ 2 := by simp [g]
  rw [hgt0] at hle
  have hpos : 0 < Real.exp (d * (t - t₀)) := Real.exp_pos _
  nlinarith [show g t = Real.exp (d * (t - t₀)) * x t 2 from rfl]

/-- **Forward invariance of the positive orthant `\Omega = \mathbb{R}_+^3`**: under `d > 0`,
`s_{\mathrm{in}} > 0`, `\alpha \ge 0`, `\mu \ge 0` with `\mu((0, e, f), t) = 0`, any
solution of (`\eqref{eq:fluo}`) starting in `\Omega` remains in `\Omega` for all `t ≥ t₀` (with
`s(t) > 0` for all `t > t₀`). -/
theorem fluoSolution_nonneg {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d t₀ : ℝ} (halpha : 0 ≤ alpha) (hsin : 0 < sin) (hd : 0 < d)
    (hmu_nonneg : ∀ y t, 0 ≤ mu y t)
    (hmu_zero : ∀ y t, y 0 = 0 → mu y t = 0)
    {x : ℝ → Fin 3 → ℝ} (hx : IsFluoSolution mu alpha sin gamma d (Set.Ici t₀) x)
    (hmu_cont : Continuous (fun τ ↦ mu (x τ) τ))
    (hs₀ : 0 ≤ x t₀ 0) (he₀ : 0 ≤ x t₀ 1) (hf₀ : 0 ≤ x t₀ 2) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ x t 0 ∧ 0 ≤ x t 1 ∧ 0 ≤ x t 2 := by
  refine ⟨?_, (fluoSolution_biomass_nonneg_and_pos hx hmu_cont).1 he₀ t ht,
    fluoSolution_fluo_nonneg halpha hmu_nonneg hx hmu_cont he₀ hf₀ ht⟩
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact hs₀
  · by_contra hnot
    push Not at hnot
    let S : Set ℝ := {u | u ∈ Set.Icc t₀ t ∧ x u 0 ≤ 0}
    have hS_bdd : BddBelow S := ⟨t₀, fun u hu ↦ hu.1.1⟩
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot.le⟩
    let u₀ : ℝ := sInf S
    have hx_cont : ContinuousOn (fun u ↦ x u 0) (Set.Ici t₀) := fun u hu ↦
      ((hasDerivAt_pi.mp (hx u hu)) 0).continuousAt.continuousWithinAt
    have hcl_S : IsClosed S :=
      (hx_cont.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hu₀_mem_S : u₀ ∈ S := hcl_S.csInf_mem hS_ne hS_bdd
    have hu₀_mem_Icc : u₀ ∈ Set.Icc t₀ t := hu₀_mem_S.1
    have hu₀_le : x u₀ 0 ≤ 0 := hu₀_mem_S.2
    have hu₀_eq : x u₀ 0 = 0 := by
      rcases eq_or_lt_of_le hu₀_mem_Icc.1 with heq | hgt
      · rw [← heq] at hu₀_le ⊢; exact le_antisymm hu₀_le hs₀
      · refine le_antisymm hu₀_le ?_
        by_contra hlt0
        push Not at hlt0
        have hopen : ∀ᶠ u in 𝓝 u₀, x u 0 < 0 :=
          ((hasDerivAt_pi.mp (hx u₀ hu₀_mem_Icc.1)) 0).continuousAt.eventually
            (Iio_mem_nhds hlt0)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hopen
        let u₁ := max t₀ (u₀ - δ / 2)
        have hu₁_lt : u₁ < u₀ := max_lt hgt (by linarith)
        have hu₁_mem : u₁ ∈ S := by
          refine ⟨⟨le_max_left _ _, hu₁_lt.le.trans hu₀_mem_Icc.2⟩, (hδ ?_).le⟩
          rw [Real.dist_eq, abs_lt]
          constructor
          · have : u₀ - δ / 2 ≤ u₁ := le_max_right _ _
            linarith
          · linarith
        exact not_lt_of_ge (csInf_le hS_bdd hu₁_mem) hu₁_lt
    have hderiv_pos : 0 < -(1 / gamma) * mu (x u₀) u₀ * x u₀ 1 + d * (sin - x u₀ 0) := by
      rw [hmu_zero (x u₀) u₀ hu₀_eq, hu₀_eq]
      simp only [mul_zero, zero_mul, sub_zero, zero_add]
      exact mul_pos hd hsin
    have hderiv := (hasDerivAt_pi.mp (hx u₀ hu₀_mem_Icc.1)) 0
    have hpos_right : ∀ᶠ u in 𝓝[>] u₀, 0 < x u 0 := by
      have hlim : Tendsto (fun u ↦ (u - u₀)⁻¹ * (x u 0 - x u₀ 0)) (𝓝[>] u₀)
          (𝓝 (-(1 / gamma) * mu (x u₀) u₀ * x u₀ 1 + d * (sin - x u₀ 0))) := by
        have hsl := (hasDerivWithinAt_iff_tendsto_slope (s := Set.Ici u₀)).mp
          hderiv.hasDerivWithinAt
        have hset : Set.Ici u₀ \ {u₀} = Set.Ioi u₀ := by
          ext z
          simp [lt_iff_le_and_ne, eq_comm]
        rw [hset] at hsl
        simp only [fluoRhs_zero] at hsl
        exact hsl
      filter_upwards [hlim.eventually (Ioi_mem_nhds hderiv_pos), self_mem_nhdsWithin] with u hu hgt
      have hsub : 0 < u - u₀ := sub_pos.mpr hgt
      have hinv_pos : 0 < (u - u₀)⁻¹ := inv_pos.mpr hsub
      have hnum : 0 < x u 0 - x u₀ 0 := pos_of_mul_pos_right hu hinv_pos.le
      linarith
    obtain ⟨b, hu₀_lt_b, hb⟩ := (nhdsGT_basis u₀).eventually_iff.mp hpos_right
    have hu₀_lt_t : u₀ < t := by
      rcases eq_or_lt_of_le hu₀_mem_Icc.2 with heq | hlt'
      · rw [heq] at hu₀_eq; linarith
      · exact hlt'
    let u₂ := min t ((u₀ + b) / 2)
    have hu₀_lt_u₂ : u₀ < u₂ := lt_min hu₀_lt_t (by linarith)
    have hpos_u₂ : 0 < x u₂ 0 := hb ⟨hu₀_lt_u₂, by
      have : u₂ ≤ (u₀ + b) / 2 := min_le_right _ _
      linarith⟩
    let S' : Set ℝ := {u | u ∈ Set.Icc u₂ t ∧ x u 0 ≤ 0}
    have hS'_bdd : BddBelow S' := ⟨u₂, fun u hu ↦ hu.1.1⟩
    have hS'_ne : S'.Nonempty := ⟨t, ⟨min_le_left _ _, le_rfl⟩, hnot.le⟩
    let u₀' : ℝ := sInf S'
    have hsub_ici : Set.Icc u₂ t ⊆ Set.Ici t₀ := fun u hu ↦
      hu₀_mem_Icc.1.trans (hu₀_lt_u₂.le.trans hu.1)
    have hcl_S' : IsClosed S' :=
      (hx_cont.mono hsub_ici).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hu₀'_mem_S' : u₀' ∈ S' := hcl_S'.csInf_mem hS'_ne hS'_bdd
    have hu₂_lt_u₀' : u₂ < u₀' := by
      rcases eq_or_lt_of_le hu₀'_mem_S'.1.1 with heq | hgt'
      · rw [← heq] at hu₀'_mem_S'; linarith [hu₀'_mem_S'.2]
      · exact hgt'
    have hu₀'_le : x u₀' 0 ≤ 0 := hu₀'_mem_S'.2
    have hu₀'_eq : x u₀' 0 = 0 := by
      refine le_antisymm hu₀'_le ?_
      by_contra hlt0'
      push Not at hlt0'
      have hu₀'_ge_t₀ : t₀ ≤ u₀' := hu₀_mem_Icc.1.trans (hu₀_lt_u₂.le.trans hu₀'_mem_S'.1.1)
      have hopen' : ∀ᶠ u in 𝓝 u₀', x u 0 < 0 :=
        ((hasDerivAt_pi.mp (hx u₀' hu₀'_ge_t₀)) 0).continuousAt.eventually
          (Iio_mem_nhds hlt0')
      obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp hopen'
      let u₁' := max u₂ (u₀' - δ' / 2)
      have hu₁'_lt : u₁' < u₀' := max_lt hu₂_lt_u₀' (by linarith)
      have hu₁'_mem : u₁' ∈ S' := by
        refine ⟨⟨le_max_left _ _, hu₁'_lt.le.trans hu₀'_mem_S'.1.2⟩, (hδ' ?_).le⟩
        rw [Real.dist_eq, abs_lt]
        exact ⟨by have := le_max_right u₂ (u₀' - δ' / 2); linarith, by linarith⟩
      exact not_lt_of_ge (csInf_le hS'_bdd hu₁'_mem) hu₁'_lt
    have hpos_left : ∀ u ∈ Set.Ico u₂ u₀', 0 < x u 0 := by
      intro u hu
      by_contra hle0
      have hmem' : u ∈ S' := ⟨⟨hu.1, hu.2.le.trans hu₀'_mem_S'.1.2⟩, not_lt.mp hle0⟩
      exact not_lt_of_ge (csInf_le hS'_bdd hmem') hu.2
    have hderiv_pos' : 0 < -(1 / gamma) * mu (x u₀') u₀' * x u₀' 1 + d * (sin - x u₀' 0) := by
      rw [hmu_zero (x u₀') u₀' hu₀'_eq, hu₀'_eq]
      simp only [mul_zero, zero_mul, sub_zero, zero_add]
      exact mul_pos hd hsin
    have hderiv' := (hasDerivAt_pi.mp
      (hx u₀' (hu₀_mem_Icc.1.trans (hu₀_lt_u₂.le.trans hu₀'_mem_S'.1.1)))) 0
    have hlim_left : Tendsto (fun u ↦ (u - u₀')⁻¹ * (x u 0 - x u₀' 0)) (𝓝[<] u₀')
        (𝓝 (-(1 / gamma) * mu (x u₀') u₀' * x u₀' 1 + d * (sin - x u₀' 0))) := by
      have hsl := (hasDerivWithinAt_iff_tendsto_slope (s := Set.Iic u₀')).mp
        hderiv'.hasDerivWithinAt
      have hset : Set.Iic u₀' \ {u₀'} = Set.Iio u₀' := by
        ext z
        simp [lt_iff_le_and_ne]
      rw [hset] at hsl
      simp only [fluoRhs_zero] at hsl
      exact hsl
    have hev_pos : ∀ᶠ u in 𝓝[<] u₀', 0 < (u - u₀')⁻¹ * (x u 0 - x u₀' 0) :=
      hlim_left.eventually (Ioi_mem_nhds hderiv_pos')
    have hev_ico : ∀ᶠ u in 𝓝[<] u₀', u ∈ Set.Ico u₂ u₀' :=
      Ico_mem_nhdsLT hu₂_lt_u₀'
    obtain ⟨u, hu_pos, hu_ico⟩ := (hev_pos.and hev_ico).exists
    have hsub_neg : u - u₀' < 0 := sub_neg.mpr hu_ico.2
    have hinv_neg : (u - u₀')⁻¹ < 0 := inv_lt_zero.mpr hsub_neg
    have hnum_pos : 0 < x u 0 - x u₀' 0 := by
      rw [hu₀'_eq, sub_zero]
      exact hpos_left u hu_ico
    have hprod_neg : (u - u₀')⁻¹ * (x u 0 - x u₀' 0) < 0 :=
      mul_neg_of_neg_of_pos hinv_neg hnum_pos
    linarith

end FluorescentModel

end Papers.arxiv_2404_16649
