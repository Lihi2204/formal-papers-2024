module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "A class of exactly solvable
   Convection-Diffusion-Reaction equations in similarity form with intrinsic supersymmetry",
   arXiv:2409.09503 (v1), https://arxiv.org/abs/2409.09503v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_09503.Similarity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Supersymmetry, Darboux Transformations, and Shape-Invariant CDR Hierarchies

This module formalizes the potential-difference ansatz `Φ(z) = -σ(z) ΔV(z)`, the Darboux
transformation between supersymmetric partner Schroedinger equations, shape-invariant systems and
their iterated `s`-step hierarchies, and the resulting exact CDR solutions and parameter
interchange symmetry.

## Main declarations

* `Papers.arxiv_2409_09503.isForcedSchrodingerSolOn_potentialShift_iff`,
  `Papers.arxiv_2409_09503.cdrPotentialPair_satisfiesCDROn`: CDR solutions from two
  Schroedinger equations at common energy `E` with shifted potentials `V` and `V + ΔV`.
* `Papers.arxiv_2409_09503.darbouxSuperpotential`,
  `Papers.arxiv_2409_09503.darbouxPotential`, `Papers.arxiv_2409_09503.darbouxState`,
  `Papers.arxiv_2409_09503.darboux_isSchrodingerSolOn`,
  `Papers.arxiv_2409_09503.darboux_factor_left_right`,
  `Papers.arxiv_2409_09503.darboux_factor_right_left`,
  `Papers.arxiv_2409_09503.darbouxState_seed_mul_eq_zero`: Darboux transformation, operator
  factorizations, and seed-state annihilation.
* `Papers.arxiv_2409_09503.ShapeInvariantSystem`,
  `Papers.arxiv_2409_09503.ShapeInvariantSystem.energy_step`,
  `Papers.arxiv_2409_09503.ShapeInvariantSystem.susyPotential`,
  `Papers.arxiv_2409_09503.ShapeInvariantSystem.susyPotential_eq`,
  `Papers.arxiv_2409_09503.ShapeInvariantSystem.susyEnergy_eq`,
  `Papers.arxiv_2409_09503.ShapeInvariantSystem.susyState_isSchrodingerSolOn`: `s`-step
  supersymmetric partner potentials, energies, and eigenfunctions.
* `Papers.arxiv_2409_09503.ShapeInvariantSystem.cdr_satisfiesCDROn`,
  `Papers.arxiv_2409_09503.ShapeInvariantSystem.cdr_swap_satisfiesCDROn`,
  `Papers.arxiv_2409_09503.ShapeInvariantSystem.cdr_swap_reaction_eq_neg`: exact CDR
  solutions from shape-invariant hierarchies and `(n, s, A) <-> (n', s', B)` interchange.

## Source correspondence

* `SUSY_similarCDR_arX.tex` (`arXiv:2409.09503v1`):
  - Section 5, Eq.: `isForcedSchrodingerSolOn_potentialShift_iff`,
    `cdrPotentialPair_satisfiesCDROn`.
  - Subsection 5.1, Eq.: `darbouxSuperpotential`, `darbouxPotential`,
    `darbouxState`, `darboux_isSchrodingerSolOn`, `darboux_factor_left_right`,
    `darboux_factor_right_left`, `darbouxState_seed_mul_eq_zero`.
  - Subsection 5.2, Eq.,: `ShapeInvariantSystem`,
    `ShapeInvariantSystem.energy_step`, `ShapeInvariantSystem.susyPotential_eq`,
    `ShapeInvariantSystem.susyEnergy_eq`, `ShapeInvariantSystem.susyState_isSchrodingerSolOn`,
    `ShapeInvariantSystem.cdr_satisfiesCDROn`, `ShapeInvariantSystem.cdr_swap_satisfiesCDROn`,
    `ShapeInvariantSystem.cdr_swap_reaction_eq_neg`.

## Formalization Notes

* In Subsection 5.2 (`SUSY_similarCDR_arX.tex`, lines 274--275), `C(x,t)` omits the derivative on
  `u_{n'}^{(s')}(z)` and `R(x,t)` writes the time exponent `-(\alpha - 1)` instead of
  `-(\alpha + 1)`. The theorems here formalize the repaired formulas; concrete disproofs of the
  literal expressions appear in `Errata`.
-/

public section

namespace Papers.arxiv_2409_09503

open Set Finset

/-! ### Section 1: Potential-Difference Ansatz `Φ(z) = -σ(z) ΔV(z)` -/

/-- When `Φ(z) = -σ(z) * ΔV(z)`, the forced Schroedinger equation `-σ'' + (V - E) σ - Φ = 0`
is equivalent to `-σ'' + (V + ΔV - E) σ = 0`. -/
lemma isForcedSchrodingerSolOn_potentialShift_iff (I : Set ℝ) (V ΔV : ℝ → ℝ) (E : ℝ)
    (σ : ℝ → ℝ) :
    IsForcedSchrodingerSolOn I V E (fun z ↦ -σ z * ΔV z) σ ↔
      IsSchrodingerSolOn I (fun z ↦ V z + ΔV z) E σ := by
  simp only [isForcedSchrodingerSolOn_iff, isSchrodingerSolOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  constructor <;> intro h <;> linear_combination h

/-- Linearity of `IsSchrodingerSolOn` under scalar multiplication. -/
lemma IsSchrodingerSolOn.const_mul {I : Set ℝ} (hI : IsOpen I) {V : ℝ → ℝ} {E : ℝ} {y : ℝ → ℝ}
    (hy : IsSchrodingerSolOn I V E y) (A : ℝ) :
    IsSchrodingerSolOn I V E (fun z ↦ A * y z) := by
  refine ⟨contDiffOn_const.mul hy.1, fun z hz ↦ ?_⟩
  have hev1 : ∀ᶠ w in nhds z, deriv (fun t ↦ A * y t) w = A * deriv y w := by
    filter_upwards [hI.mem_nhds hz] with w hw
    have hd : DifferentiableAt ℝ y w :=
      (hy.1.differentiableOn (by norm_num) w hw).differentiableAt (hI.mem_nhds hw)
    exact (hd.hasDerivAt.const_mul A).deriv
  have hd' : DifferentiableAt ℝ (deriv y) z :=
    ((hy.1.deriv_of_isOpen hI (by norm_num)).differentiableOn one_ne_zero z hz).differentiableAt
      (hI.mem_nhds hz)
  have h2 : deriv (deriv (fun t ↦ A * y t)) z = A * deriv (deriv y) z :=
    ((hd'.hasDerivAt.const_mul A).congr_of_eventuallyEq hev1).deriv
  rw [h2]
  have h0 := hy.2 z hz
  linear_combination A * h0

/-- **Section 5 exact CDR solution**: if `y` solves `-y'' + (V - E) y = 0` and `σ` solves
`-σ'' + (V + ΔV - E) σ = 0` on `I`, then `(P, C, D, R)` with `R(x, t) = t^(-(α+1)) ΔV σ y`
satisfies the 1D CDR PDE on `U × (0, ∞)`. -/
theorem cdrPotentialPair_satisfiesCDROn {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (α : ℝ) {V ΔV y σ : ℝ → ℝ} {E : ℝ}
    (hy : IsSchrodingerSolOn I V E y)
    (hσ : IsSchrodingerSolOn I (fun z ↦ V z + ΔV z) E σ)
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ I) :
    SatisfiesCDROn U
      (fun x t ↦ t ^ (-α) * y (simVar α x t))
      (fun x t ↦ t ^ (α - 1) * (2 * deriv σ (simVar α x t) + α * simVar α x t))
      (fun x t ↦ t ^ (2 * α - 1) * σ (simVar α x t))
      (fun x t ↦ t ^ (-(α + 1)) * ΔV (simVar α x t) * σ (simVar α x t) * y (simVar α x t)) := by
  have hσ' : IsForcedSchrodingerSolOn I V E (fun z ↦ -σ z * ΔV z) σ :=
    (isForcedSchrodingerSolOn_potentialShift_iff I V ΔV E σ).mpr hσ
  have hCDR := satisfiesCDROn_of_schrodingerPair hU hI α hy hσ' hmap
  have hP : simField α (-α) y = fun x t ↦ t ^ (-α) * y (simVar α x t) := rfl
  have hC : simField α (α - 1) (tauSpecial α σ) =
      fun x t ↦ t ^ (α - 1) * (2 * deriv σ (simVar α x t) + α * simVar α x t) := rfl
  have hD : simField α (2 * α - 1) σ = fun x t ↦ t ^ (2 * α - 1) * σ (simVar α x t) := rfl
  have hR : simField α (-(α + 1)) (fun z ↦ -(-σ z * ΔV z) * y z) =
      fun x t ↦ t ^ (-(α + 1)) * ΔV (simVar α x t) * σ (simVar α x t) * y (simVar α x t) := by
    ext x t
    simp only [simField_apply]
    ring
  rw [hP, hC, hD, hR] at hCDR
  exact hCDR

/-! ### Section 2: Supersymmetry and the Darboux Transformation -/

/-- The superpotential `W(x) = -φₖ'(x) / φₖ(x)` associated to a nonvanishing seed state `φₖ`. -/
@[expose] noncomputable def darbouxSuperpotential (φk : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(deriv φk x / φk x)

/-- Definition lemma for `darbouxSuperpotential`. -/
@[simp]
lemma darbouxSuperpotential_apply (φk : ℝ → ℝ) (x : ℝ) :
    darbouxSuperpotential φk x = -(deriv φk x / φk x) := rfl

/-- The Darboux partner potential `V₁ = V₀ - 2 (φₖ' / φₖ)'`. -/
@[expose] noncomputable def darbouxPotential (V₀ φk : ℝ → ℝ) (x : ℝ) : ℝ :=
  V₀ x - 2 * deriv (fun t ↦ deriv φk t / φk t) x

/-- Definition lemma for `darbouxPotential`. -/
@[simp]
lemma darbouxPotential_apply (V₀ φk : ℝ → ℝ) (x : ℝ) :
    darbouxPotential V₀ φk x = V₀ x - 2 * deriv (fun t ↦ deriv φk t / φk t) x := rfl

/-- The Darboux-transformed wavefunction `φ^(1) = (∂ₓ - φₖ' / φₖ) φ`. -/
@[expose] noncomputable def darbouxState (φk φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv φ x - (deriv φk x / φk x) * φ x

/-- Definition lemma for `darbouxState`. -/
@[simp]
lemma darbouxState_apply (φk φ : ℝ → ℝ) (x : ℝ) :
    darbouxState φk φ x = deriv φ x - (deriv φk x / φk x) * φ x := rfl

/-- When `φₖ > 0` on an open set `I`, `darbouxPotential` and `darbouxState` agree with the
logarithmic-derivative formulas `V₀ - 2 (ln φₖ)''` and `(∂ₓ - (ln φₖ)') φ`. -/
theorem darboux_eq_logDeriv {I : Set ℝ} (hI : IsOpen I) {V₀ φk φ : ℝ → ℝ}
    (hφk_diff : ContDiffOn ℝ 2 φk I) (hφk_pos : ∀ x ∈ I, 0 < φk x) {x : ℝ} (hx : x ∈ I) :
    deriv (fun t ↦ Real.log (φk t)) x = deriv φk x / φk x ∧
    darbouxPotential V₀ φk x = V₀ x - 2 * deriv (deriv (fun t ↦ Real.log (φk t))) x ∧
    darbouxState φk φ x = deriv φ x - deriv (fun t ↦ Real.log (φk t)) x * φ x := by
  have hev : (fun t ↦ deriv (fun s ↦ Real.log (φk s)) t) =ᶠ[nhds x]
      fun t ↦ deriv φk t / φk t := by
    filter_upwards [hI.mem_nhds hx] with t ht
    have hd : DifferentiableAt ℝ φk t :=
      (hφk_diff.differentiableOn (by norm_num) t ht).differentiableAt (hI.mem_nhds ht)
    exact (hd.hasDerivAt.log (hφk_pos t ht).ne').deriv
  have hd_log : deriv (fun t ↦ Real.log (φk t)) x = deriv φk x / φk x := hev.eq_of_nhds
  have h2 : deriv (deriv (fun t ↦ Real.log (φk t))) x = deriv (fun t ↦ deriv φk t / φk t) x :=
    hev.deriv_eq
  exact ⟨hd_log, by simp [darbouxPotential_apply, h2], by simp [darbouxState_apply, hd_log]⟩

/-- Annihilation of constant multiples of the seed eigenfunction under `darbouxState`. -/
theorem darbouxState_seed_mul_eq_zero {I : Set ℝ} (hI : IsOpen I) {φk : ℝ → ℝ}
    (hφk : ContDiffOn ℝ 1 φk I) (hφk_ne : ∀ x ∈ I, φk x ≠ 0) (c : ℝ) {x : ℝ} (hx : x ∈ I) :
    darbouxState φk (fun t ↦ c * φk t) x = 0 := by
  have hd : DifferentiableAt ℝ φk x :=
    (hφk.differentiableOn one_ne_zero x hx).differentiableAt (hI.mem_nhds hx)
  have hc : deriv (fun t ↦ c * φk t) x = c * deriv φk x := (hd.hasDerivAt.const_mul c).deriv
  simp only [darbouxState_apply, hc]
  have hne : φk x ≠ 0 := hφk_ne x hx
  field_simp [hne]
  ring

private lemma logDeriv_contDiffOn {I : Set ℝ} {φk : ℝ → ℝ} (hφk : ContDiffOn ℝ 3 φk I)
    (hφk_ne : ∀ x ∈ I, φk x ≠ 0) (hI : IsOpen I) :
    ContDiffOn ℝ 2 (fun t ↦ deriv φk t / φk t) I := by
  have h1 : ContDiffOn ℝ 2 (deriv φk) I := hφk.deriv_of_isOpen hI (by norm_num)
  have h2 : ContDiffOn ℝ 2 φk I := hφk.of_le (by norm_num)
  exact h1.div h2 hφk_ne

private lemma potential_eq_riccati {I : Set ℝ} (hI : IsOpen I) {V₀ φk : ℝ → ℝ} {Ek : ℝ}
    (hφk : ContDiffOn ℝ 3 φk I) (hφk_ne : ∀ x ∈ I, φk x ≠ 0)
    (hsol : IsSchrodingerSolOn I V₀ Ek φk) {x : ℝ} (hx : x ∈ I) :
    let u := fun t ↦ deriv φk t / φk t
    deriv u x = V₀ x - Ek - (u x) ^ 2 := by
  intro u
  have hd1 : DifferentiableAt ℝ φk x :=
    (hφk.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
  have hφk' : ContDiffOn ℝ 2 (deriv φk) I := hφk.deriv_of_isOpen hI (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv φk) x :=
    (hφk'.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
  have hne : φk x ≠ 0 := hφk_ne x hx
  have hdu : HasDerivAt u
      ((deriv (deriv φk) x * φk x - deriv φk x * deriv φk x) / (φk x) ^ 2) x :=
    hd2.hasDerivAt.div hd1.hasDerivAt hne
  rw [hdu.deriv]
  have hode := hsol.2 x hx
  have hdd : deriv (deriv φk) x = (V₀ x - Ek) * φk x := by linarith
  rw [hdd]
  dsimp only [u]
  field_simp [hne]

private lemma potential_eq_superpotential {I : Set ℝ} (hI : IsOpen I) {V₀ φk : ℝ → ℝ} {Ek : ℝ}
    (hφk : ContDiffOn ℝ 3 φk I) (hφk_ne : ∀ x ∈ I, φk x ≠ 0)
    (hsol : IsSchrodingerSolOn I V₀ Ek φk) {x : ℝ} (hx : x ∈ I) :
    let W := darbouxSuperpotential φk
    V₀ x - Ek = (W x) ^ 2 - deriv W x ∧
    darbouxPotential V₀ φk x - Ek = (W x) ^ 2 + deriv W x := by
  intro W
  have hu := potential_eq_riccati hI hφk hφk_ne hsol hx
  have hW_deriv : deriv W x = -deriv (fun t ↦ deriv φk t / φk t) x := by
    have hcu : ContDiffOn ℝ 2 (fun t ↦ deriv φk t / φk t) I :=
      logDeriv_contDiffOn hφk hφk_ne hI
    have hdu : DifferentiableAt ℝ (fun t ↦ deriv φk t / φk t) x :=
      (hcu.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
    exact hdu.hasDerivAt.neg.deriv
  rw [hW_deriv]
  simp only [W, darbouxSuperpotential_apply, darbouxPotential_apply]
  constructor
  · linear_combination -hu
  · linear_combination -hu

/-- Operator factorization for `V₀ - Eₖ`: `(-∂ₓ + W)(∂ₓ + W) ψ = -ψ'' + (V₀ - Eₖ) ψ`. -/
theorem darboux_factor_left_right {I : Set ℝ} (hI : IsOpen I) {V₀ φk ψ : ℝ → ℝ} {Ek : ℝ}
    (hφk : ContDiffOn ℝ 3 φk I) (hφk_ne : ∀ x ∈ I, φk x ≠ 0)
    (hsol : IsSchrodingerSolOn I V₀ Ek φk) (hψ : ContDiffOn ℝ 2 ψ I) {x : ℝ} (hx : x ∈ I) :
    let W := darbouxSuperpotential φk
    let Aψ := fun t ↦ deriv ψ t + W t * ψ t
    (-deriv Aψ x) + W x * Aψ x = -deriv (deriv ψ) x + (V₀ x - Ek) * ψ x := by
  intro W Aψ
  have hcu : ContDiffOn ℝ 2 (fun t ↦ deriv φk t / φk t) I :=
    logDeriv_contDiffOn hφk hφk_ne hI
  have hdW : DifferentiableAt ℝ W x :=
    (hcu.neg.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
  have hdψ : DifferentiableAt ℝ ψ x :=
    (hψ.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
  have hψ' : ContDiffOn ℝ 1 (deriv ψ) I := hψ.deriv_of_isOpen hI (by norm_num)
  have hdψ' : DifferentiableAt ℝ (deriv ψ) x :=
    (hψ'.differentiableOn one_ne_zero x hx).differentiableAt (hI.mem_nhds hx)
  have hdA : HasDerivAt Aψ
      (deriv (deriv ψ) x + (deriv W x * ψ x + W x * deriv ψ x)) x :=
    hdψ'.hasDerivAt.fun_add (hdW.hasDerivAt.fun_mul hdψ.hasDerivAt)
  rw [hdA.deriv]
  have ⟨hV0, _⟩ := potential_eq_superpotential hI hφk hφk_ne hsol hx
  dsimp only [Aψ]
  rw [hV0]
  ring

/-- Operator factorization for `V₁ - Eₖ`: `(∂ₓ + W)(-∂ₓ + W) ψ = -ψ'' + (V₁ - Eₖ) ψ`. -/
theorem darboux_factor_right_left {I : Set ℝ} (hI : IsOpen I) {V₀ φk ψ : ℝ → ℝ} {Ek : ℝ}
    (hφk : ContDiffOn ℝ 3 φk I) (hφk_ne : ∀ x ∈ I, φk x ≠ 0)
    (hsol : IsSchrodingerSolOn I V₀ Ek φk) (hψ : ContDiffOn ℝ 2 ψ I) {x : ℝ} (hx : x ∈ I) :
    let W := darbouxSuperpotential φk
    let Adagψ := fun t ↦ -deriv ψ t + W t * ψ t
    deriv Adagψ x + W x * Adagψ x =
      -deriv (deriv ψ) x + (darbouxPotential V₀ φk x - Ek) * ψ x := by
  intro W Adagψ
  have hcu : ContDiffOn ℝ 2 (fun t ↦ deriv φk t / φk t) I :=
    logDeriv_contDiffOn hφk hφk_ne hI
  have hdW : DifferentiableAt ℝ W x :=
    (hcu.neg.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
  have hdψ : DifferentiableAt ℝ ψ x :=
    (hψ.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
  have hψ' : ContDiffOn ℝ 1 (deriv ψ) I := hψ.deriv_of_isOpen hI (by norm_num)
  have hdψ' : DifferentiableAt ℝ (deriv ψ) x :=
    (hψ'.differentiableOn one_ne_zero x hx).differentiableAt (hI.mem_nhds hx)
  have hdA : HasDerivAt Adagψ
      (-deriv (deriv ψ) x + (deriv W x * ψ x + W x * deriv ψ x)) x :=
    hdψ'.hasDerivAt.neg.fun_add (hdW.hasDerivAt.fun_mul hdψ.hasDerivAt)
  rw [hdA.deriv]
  have ⟨_, hV1⟩ := potential_eq_superpotential hI hφk hφk_ne hsol hx
  dsimp only [Adagψ]
  rw [hV1]
  ring

/-- **Darboux's theorem**: if `φₖ` is a `C³` nonvanishing solution of `-φ'' + (V₀ - Eₖ) φ = 0`
and `φ` is a `C³` solution of `-φ'' + (V₀ - E) φ = 0` on an open set `I`, then the
Darboux-transformed function `φ^(1) = (∂ₓ - φₖ' / φₖ) φ` is `C²` on `I` and solves the
partner Schroedinger equation `-(φ^(1))'' + (V₁ - E) φ^(1) = 0` with the same eigenvalue `E`. -/
theorem darboux_isSchrodingerSolOn {I : Set ℝ} (hI : IsOpen I) {V₀ φk φ : ℝ → ℝ} {Ek E : ℝ}
    (hφk_c3 : ContDiffOn ℝ 3 φk I) (hφk_ne : ∀ x ∈ I, φk x ≠ 0)
    (hφk_sol : IsSchrodingerSolOn I V₀ Ek φk)
    (hφ_c3 : ContDiffOn ℝ 3 φ I) (hφ_sol : IsSchrodingerSolOn I V₀ E φ) :
    IsSchrodingerSolOn I (darbouxPotential V₀ φk) E (darbouxState φk φ) := by
  have hcu : ContDiffOn ℝ 2 (fun t ↦ deriv φk t / φk t) I :=
    logDeriv_contDiffOn hφk_c3 hφk_ne hI
  have hφ' : ContDiffOn ℝ 2 (deriv φ) I := hφ_c3.deriv_of_isOpen hI (by norm_num)
  have hc2 : ContDiffOn ℝ 2 (darbouxState φk φ) I := by
    have heq : darbouxState φk φ = fun t ↦ deriv φ t - (deriv φk t / φk t) * φ t := rfl
    rw [heq]
    exact hφ'.sub (hcu.mul (hφ_c3.of_le (by norm_num)))
  refine ⟨hc2, fun x hx ↦ ?_⟩
  let W := darbouxSuperpotential φk
  let u := fun t ↦ deriv φk t / φk t
  have hcW : ContDiffOn ℝ 2 W I := hcu.neg
  have hstate : ∀ t, darbouxState φk φ t = deriv φ t + W t * φ t := fun t ↦ by
    simp [darbouxState_apply, W]; ring
  have hev_ddφ : (fun t ↦ deriv (deriv φ) t) =ᶠ[nhds x]
      fun t ↦ (W t ^ 2 - deriv W t + (Ek - E)) * φ t := by
    filter_upwards [hI.mem_nhds hx] with t ht
    have hV0 := (potential_eq_superpotential hI hφk_c3 hφk_ne hφk_sol ht).1
    have hode := hφ_sol.2 t ht
    have hV0' : V₀ t - E = W t ^ 2 - deriv W t + (Ek - E) := by linear_combination hV0
    linear_combination -hode + φ t * hV0'
  have hdφ : DifferentiableAt ℝ φ x :=
    (hφ_c3.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
  have hdφ' : DifferentiableAt ℝ (deriv φ) x :=
    (hφ'.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
  have hdW : DifferentiableAt ℝ W x :=
    (hcW.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)
  have hdW' : DifferentiableAt ℝ (deriv W) x :=
    ((hcW.deriv_of_isOpen hI (by norm_num)).differentiableOn one_ne_zero x hx).differentiableAt
      (hI.mem_nhds hx)
  have hev_dstate : deriv (darbouxState φk φ) =ᶠ[nhds x]
      fun t ↦ (W t ^ 2 - deriv W t + (Ek - E)) * φ t + deriv W t * φ t + W t * deriv φ t := by
    filter_upwards [hI.mem_nhds hx, hev_ddφ] with t ht hddt
    have hdφt : DifferentiableAt ℝ φ t :=
      (hφ_c3.differentiableOn (by norm_num) t ht).differentiableAt (hI.mem_nhds ht)
    have hdφ't : DifferentiableAt ℝ (deriv φ) t :=
      (hφ'.differentiableOn (by norm_num) t ht).differentiableAt (hI.mem_nhds ht)
    have hdWt : DifferentiableAt ℝ W t :=
      (hcW.differentiableOn (by norm_num) t ht).differentiableAt (hI.mem_nhds ht)
    have hd1 : HasDerivAt (fun s ↦ deriv φ s + W s * φ s)
        (deriv (deriv φ) t + (deriv W t * φ t + W t * deriv φ t)) t :=
      hdφ't.hasDerivAt.fun_add (hdWt.hasDerivAt.fun_mul hdφt.hasDerivAt)
    have hd1' : HasDerivAt (darbouxState φk φ)
        (deriv (deriv φ) t + (deriv W t * φ t + W t * deriv φ t)) t :=
      hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall hstate)
    rw [hd1'.deriv, hddt]
    ring
  have hd2 : HasDerivAt
      (fun t ↦ (W t ^ 2 - deriv W t + (Ek - E)) * φ t + deriv W t * φ t + W t * deriv φ t)
      (((2 * W x * deriv W x - deriv (deriv W) x) * φ x +
          (W x ^ 2 - deriv W x + (Ek - E)) * deriv φ x) +
        (deriv (deriv W) x * φ x + deriv W x * deriv φ x) +
        (deriv W x * deriv φ x + W x * deriv (deriv φ) x)) x := by
    have hc1 : HasDerivAt (fun t ↦ W t ^ 2 - deriv W t + (Ek - E))
        (2 * W x * deriv W x - deriv (deriv W) x) x := by
      have hsq : HasDerivAt (fun t ↦ W t ^ 2) (2 * W x * deriv W x) x := by
        simpa [mul_assoc, two_mul] using (hdW.hasDerivAt.fun_pow 2).congr_deriv (by ring)
      exact (hsq.fun_sub hdW'.hasDerivAt).add_const (Ek - E)
    exact ((hc1.fun_mul hdφ.hasDerivAt).fun_add
      (hdW'.hasDerivAt.fun_mul hdφ.hasDerivAt)).fun_add
        (hdW.hasDerivAt.fun_mul hdφ'.hasDerivAt)
  have hddstate : deriv (deriv (darbouxState φk φ)) x =
      ((2 * W x * deriv W x - deriv (deriv W) x) * φ x +
          (W x ^ 2 - deriv W x + (Ek - E)) * deriv φ x) +
        (deriv (deriv W) x * φ x + deriv W x * deriv φ x) +
        (deriv W x * deriv φ x + W x * deriv (deriv φ) x) :=
    (hd2.congr_of_eventuallyEq hev_dstate).deriv
  have hV1 := (potential_eq_superpotential hI hφk_c3 hφk_ne hφk_sol hx).2
  have hddφx := hev_ddφ.eq_of_nhds
  have hstx := hstate x
  rw [hddstate, hddφx, hstx]
  have hV1' : darbouxPotential V₀ φk x - E = W x ^ 2 + deriv W x + (Ek - E) := by
    linear_combination hV1
  rw [hV1']
  ring

/-! ### Section 3: Shape-Invariant Potentials and `s`-Step SUSY Hierarchy -/

/-- A shape-invariant family of 1D Schroedinger potentials parameterized by `P`, with step map
`step : P → P`, remainder `R : P → ℝ`, eigenvalues `E₀ : P → ℕ → ℝ`, and `C³` eigenfunctions
`u₀ : P → ℕ → ℝ → ℝ` on an open interval `I ⊆ ℝ`. -/
structure ShapeInvariantSystem (P : Type*) where
  /-- Open similarity domain `I ⊆ ℝ`. -/
  I : Set ℝ
  /-- Openness of `I`. -/
  isOpen_I : IsOpen I
  /-- Base potential family `V₀(a, x)`. -/
  V₀ : P → ℝ → ℝ
  /-- Parameter shift `a₀ ↦ a₁`. -/
  step : P → P
  /-- Additive constant remainder `R(a₀)` in the shape-invariance relation. -/
  R : P → ℝ
  /-- Energy spectrum `Eₙ^(0)(a)`. -/
  E₀ : P → ℕ → ℝ
  /-- Eigenfunctions `uₙ^(0)(x; a)`. -/
  u₀ : P → ℕ → ℝ → ℝ
  /-- `C³` regularity of eigenfunctions on `I`. -/
  contDiff_u₀ : ∀ a n, ContDiffOn ℝ 3 (u₀ a n) I
  /-- Each `u₀ a n` solves the stationary Schroedinger equation with potential `V₀ a` and energy
  `E₀ a n`. -/
  sol_u₀ : ∀ a n, IsSchrodingerSolOn I (V₀ a) (E₀ a n) (u₀ a n)
  /-- Ground states `u₀ a 0` are nonvanishing on `I`. -/
  ground_ne_zero : ∀ a, ∀ x ∈ I, u₀ a 0 x ≠ 0
  /-- Shape invariance: the Darboux partner potential `V₁(a)` coincides with `V₀(step a) + R(a)`.
  -/
  shapeInvariant : ∀ a, ∀ x ∈ I,
    darbouxPotential (V₀ a) (u₀ a 0) x = V₀ (step a) x + R a
  /-- SUSY annihilation ladder relation mapping `uₙ₊₁^(0)(a)` to a nonzero scalar multiple of
  `uₙ^(0)(step a)`. -/
  ladder : ∀ a n, ∃ c : ℝ, c ≠ 0 ∧
    ∀ x ∈ I, darbouxState (u₀ a 0) (u₀ a (n + 1)) x = c * u₀ (step a) n x
  /-- Each eigenstate is not identically zero on `I`. -/
  nontrivial_u₀ : ∀ a n, ∃ x ∈ I, u₀ a n x ≠ 0

namespace ShapeInvariantSystem

variable {P : Type*} (sys : ShapeInvariantSystem P)

/-- **One-step SUSY spectral shift** (`Eₙ^(1)(a) = Eₙ₊₁^(0)(a)`): deduced directly from Darboux's
theorem, shape invariance, and the annihilation ladder relation. -/
theorem energy_step (a : P) (n : ℕ) : sys.E₀ (sys.step a) n + sys.R a = sys.E₀ a (n + 1) := by
  obtain ⟨c, hc0, hcad⟩ := sys.ladder a n
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := sys.nontrivial_u₀ (sys.step a) n
  have hdarb := darboux_isSchrodingerSolOn sys.isOpen_I (sys.contDiff_u₀ a 0)
    (sys.ground_ne_zero a) (sys.sol_u₀ a 0) (sys.contDiff_u₀ a (n + 1)) (sys.sol_u₀ a (n + 1))
  have hpartner : IsSchrodingerSolOn sys.I (darbouxPotential (sys.V₀ a) (sys.u₀ a 0))
      (sys.E₀ (sys.step a) n + sys.R a) (fun x ↦ c * sys.u₀ (sys.step a) n x) := by
    have hmul := (sys.sol_u₀ (sys.step a) n).const_mul sys.isOpen_I c
    have hshift : IsSchrodingerSolOn sys.I (fun x ↦ sys.V₀ (sys.step a) x + sys.R a)
        (sys.E₀ (sys.step a) n + sys.R a) (fun x ↦ c * sys.u₀ (sys.step a) n x) :=
      (isSchrodingerSolOn_add_const_iff sys.I _ _ _ _).mpr hmul
    refine ⟨hshift.1, fun x hx ↦ ?_⟩
    have h0 := hshift.2 x hx
    dsimp only at h0
    rw [← sys.shapeInvariant a x hx] at h0
    exact h0
  have hev : darbouxState (sys.u₀ a 0) (sys.u₀ a (n + 1)) =ᶠ[nhds x₀]
      fun x ↦ c * sys.u₀ (sys.step a) n x := by
    filter_upwards [sys.isOpen_I.mem_nhds hx₀] with x hx
    exact hcad x hx
  have hdd_eq : deriv (deriv (darbouxState (sys.u₀ a 0) (sys.u₀ a (n + 1)))) x₀ =
      deriv (deriv (fun x ↦ c * sys.u₀ (sys.step a) n x)) x₀ :=
    hev.deriv.deriv_eq
  have heq1 := hdarb.2 x₀ hx₀
  have heq2 := hpartner.2 x₀ hx₀
  rw [hev.eq_of_nhds, hdd_eq] at heq1
  have hmul0 : (sys.E₀ (sys.step a) n + sys.R a - sys.E₀ a (n + 1)) *
      (c * sys.u₀ (sys.step a) n x₀) = 0 := by
    linear_combination heq1 - heq2
  have hprod_ne : c * sys.u₀ (sys.step a) n x₀ ≠ 0 := mul_ne_zero hc0 hx₀_ne
  exact eq_of_sub_eq_zero ((mul_eq_zero.mp hmul0).resolve_right hprod_ne)

/-- The `s`-step Darboux partner potential `Vₛ(x; a₀)` obtained by recursively applying `s`
ground-state Darboux transformations. -/
@[expose] noncomputable def susyPotential (a₀ : P) : ℕ → ℝ → ℝ
  | 0, x => sys.V₀ a₀ x
  | s + 1, x => darbouxPotential (susyPotential a₀ s) (sys.u₀ (sys.step^[s] a₀) 0) x

/-- Base step of `susyPotential`. -/
@[simp]
lemma susyPotential_zero (a₀ : P) (x : ℝ) : sys.susyPotential a₀ 0 x = sys.V₀ a₀ x := rfl

/-- Recursive step of `susyPotential`. -/
@[simp]
lemma susyPotential_succ (a₀ : P) (s : ℕ) (x : ℝ) :
    sys.susyPotential a₀ (s + 1) x =
      darbouxPotential (sys.susyPotential a₀ s) (sys.u₀ (sys.step^[s] a₀) 0) x := rfl

/-- The `s`-step partner eigenfunction `uₙ^(s)(x; a₀) = uₙ^(0)(x; aₛ)`. -/
@[expose] def susyState (a₀ : P) (s n : ℕ) (x : ℝ) : ℝ := sys.u₀ (sys.step^[s] a₀) n x

/-- Definition lemma for `susyState`. -/
@[simp]
lemma susyState_apply (a₀ : P) (s n : ℕ) (x : ℝ) :
    sys.susyState a₀ s n x = sys.u₀ (sys.step^[s] a₀) n x := rfl

/-- The `s`-step partner energy `Eₙ^(s)(a₀) = Eₙ^(0)(aₛ) + ∑_{k=0}^{s-1} R(aₖ)`. -/
@[expose] def susyEnergy (a₀ : P) (s n : ℕ) : ℝ :=
  sys.E₀ (sys.step^[s] a₀) n + ∑ k ∈ range s, sys.R (sys.step^[k] a₀)

/-- Definition lemma for `susyEnergy`. -/
@[simp]
lemma susyEnergy_apply (a₀ : P) (s n : ℕ) :
    sys.susyEnergy a₀ s n =
      sys.E₀ (sys.step^[s] a₀) n + ∑ k ∈ range s, sys.R (sys.step^[k] a₀) := rfl

/-- **Closed form for `s`-step SUSY potential**:
`Vₛ(x; a₀) = V₀(x; aₛ) + ∑_{k=0}^{s-1} R(aₖ)`. -/
theorem susyPotential_eq (a₀ : P) : ∀ (s : ℕ), ∀ x ∈ sys.I,
    sys.susyPotential a₀ s x =
      sys.V₀ (sys.step^[s] a₀) x + ∑ k ∈ range s, sys.R (sys.step^[k] a₀)
  | 0, x, _ => by simp
  | s + 1, x, hx => by
    have ih : sys.susyPotential a₀ s =ᶠ[nhds x]
        fun t ↦ sys.V₀ (sys.step^[s] a₀) t + ∑ k ∈ range s, sys.R (sys.step^[k] a₀) := by
      filter_upwards [sys.isOpen_I.mem_nhds hx] with t ht
      exact susyPotential_eq a₀ s t ht
    rw [susyPotential_succ, darbouxPotential_apply, ih.eq_of_nhds,
      Function.iterate_succ_apply']
    have hsi := sys.shapeInvariant (sys.step^[s] a₀) x hx
    rw [darbouxPotential_apply] at hsi
    rw [sum_range_succ]
    linear_combination hsi

/-- **Closed form for `s`-step SUSY energy**: `Eₙ^(s)(a₀) = Eₙ₊ₛ^(0)(a₀)`. -/
theorem susyEnergy_eq (a₀ : P) : ∀ (s n : ℕ), sys.susyEnergy a₀ s n = sys.E₀ a₀ (n + s)
  | 0, n => by simp
  | s + 1, n => by
    have hstep := sys.energy_step (sys.step^[s] a₀) n
    have ih := susyEnergy_eq a₀ s (n + 1)
    simp only [susyEnergy_apply, Function.iterate_succ_apply', sum_range_succ] at ih ⊢
    rw [show n + (s + 1) = n + 1 + s by omega, ← ih]
    linear_combination hstep

/-- Every `uₙ^(s)(x; a₀)` solves the `s`-step partner Schroedinger equation with energy
`Eₙ₊ₛ^(0)(a₀)`. -/
theorem susyState_isSchrodingerSolOn (a₀ : P) (s n : ℕ) :
    IsSchrodingerSolOn sys.I (sys.susyPotential a₀ s) (sys.E₀ a₀ (n + s))
      (sys.susyState a₀ s n) := by
  have hbase := sys.sol_u₀ (sys.step^[s] a₀) n
  have hshift := (isSchrodingerSolOn_add_const_iff sys.I _ _
    (∑ k ∈ range s, sys.R (sys.step^[k] a₀)) _).mpr hbase
  have he := sys.susyEnergy_eq a₀ s n
  rw [susyEnergy_apply] at he
  refine ⟨hshift.1, fun x hx ↦ ?_⟩
  have h0 := hshift.2 x hx
  dsimp only at h0
  rw [← sys.susyPotential_eq a₀ s x hx, he] at h0
  exact h0

/-- Additive parameter shifts `a₁ = a₀ + δ` iterate as `aₛ = a₀ + s • δ`. -/
theorem step_iterate_add {Q : Type*} [AddCommMonoid Q] (sys' : ShapeInvariantSystem Q)
    (δ : Q) (hstep : ∀ a, sys'.step a = a + δ) (a₀ : Q) :
    ∀ s : ℕ, sys'.step^[s] a₀ = a₀ + s • δ
  | 0 => by simp
  | s + 1 => by
    rw [Function.iterate_succ_apply', step_iterate_add sys' δ hstep a₀ s, hstep, succ_nsmul,
      add_assoc]

/-- When the base spectrum `n ↦ Eₙ^(0)(a₀)` is strictly monotone, matching energies
`Eₙ^(s) = Eₙ'^(s')` is equivalent to `n' + s' = n + s`. -/
theorem energy_eq_iff_add_eq {a₀ : P} (hstrict : StrictMono (sys.E₀ a₀)) (n s n' s' : ℕ) :
    sys.E₀ a₀ (n + s) = sys.E₀ a₀ (n' + s') ↔ n' + s' = n + s := by
  rw [hstrict.injective.eq_iff, eq_comm]

/-- **Section 5.2 exact CDR solution from a shape-invariant SUSY hierarchy**:
for any `n, s, n', s' : ℕ` with equal energies `Eₙ₊ₛ^(0)(a₀) = Eₙ'₊ₛ'^(0)(a₀)` and constants
`A, B : ℝ`, the fields
* `D(x, t) = B t^(2α - 1) uₙ'^(s')(z)`,
* `C(x, t) = t^(α - 1) (2 B (uₙ'^(s'))'(z) + α z)`,
* `R(x, t) = A B t^(-(α + 1)) (Vₛ'(z) - Vₛ(z)) uₙ'^(s')(z) uₙ^(s)(z)`,
* `P(x, t) = A t^(-α) uₙ^(s)(z)`
satisfy the 1D CDR PDE on `U × (0, ∞)`. -/
theorem cdr_satisfiesCDROn {U : Set ℝ} (hU : IsOpen U) (α : ℝ) (a₀ : P)
    (n s n' s' : ℕ) (A B : ℝ) (hE : sys.E₀ a₀ (n + s) = sys.E₀ a₀ (n' + s'))
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ sys.I) :
    let uL := sys.susyState a₀ s n
    let uR := sys.susyState a₀ s' n'
    let VL := sys.susyPotential a₀ s
    let VR := sys.susyPotential a₀ s'
    SatisfiesCDROn U
      (fun x t ↦ A * t ^ (-α) * uL (simVar α x t))
      (fun x t ↦ t ^ (α - 1) * (2 * B * deriv uR (simVar α x t) + α * simVar α x t))
      (fun x t ↦ B * t ^ (2 * α - 1) * uR (simVar α x t))
      (fun x t ↦ A * B * t ^ (-(α + 1)) * (VR (simVar α x t) - VL (simVar α x t)) *
        uR (simVar α x t) * uL (simVar α x t)) := by
  intro uL uR VL VR
  have hy := (sys.susyState_isSchrodingerSolOn a₀ s n).const_mul sys.isOpen_I A
  have hσ0 := (sys.susyState_isSchrodingerSolOn a₀ s' n').const_mul sys.isOpen_I B
  have hσ : IsSchrodingerSolOn sys.I (fun z ↦ VL z + (VR z - VL z)) (sys.E₀ a₀ (n + s))
      (fun z ↦ B * uR z) := by
    rw [hE]
    refine ⟨hσ0.1, fun z hz ↦ ?_⟩
    have h0 := hσ0.2 z hz
    dsimp only [uR, VL, VR] at h0 ⊢
    simpa [add_sub_cancel] using h0
  have hCDR := cdrPotentialPair_satisfiesCDROn hU sys.isOpen_I α hy hσ hmap
  have hP : (fun x t ↦ t ^ (-α) * (A * uL (simVar α x t))) =
      fun x t ↦ A * t ^ (-α) * uL (simVar α x t) := by
    ext x t; ring
  have hC : (fun x t ↦ t ^ (α - 1) *
        (2 * deriv (fun z ↦ B * uR z) (simVar α x t) + α * simVar α x t)) =
      fun x t ↦ t ^ (α - 1) * (2 * B * deriv uR (simVar α x t) + α * simVar α x t) := by
    ext x t
    rw [deriv_const_mul_field B]
    ring
  have hD : (fun x t ↦ t ^ (2 * α - 1) * (B * uR (simVar α x t))) =
      fun x t ↦ B * t ^ (2 * α - 1) * uR (simVar α x t) := by
    ext x t; ring
  have hR : (fun x t ↦ t ^ (-(α + 1)) * (VR (simVar α x t) - VL (simVar α x t)) *
        (B * uR (simVar α x t)) * (A * uL (simVar α x t))) =
      fun x t ↦ A * B * t ^ (-(α + 1)) * (VR (simVar α x t) - VL (simVar α x t)) *
        uR (simVar α x t) * uL (simVar α x t) := by
    ext x t; ring
  rw [hP, hC, hD, hR] at hCDR
  exact hCDR

/-- Interchange symmetry `(n, s, A) <-> (n', s', B)` yielding a second exact CDR solution. -/
theorem cdr_swap_satisfiesCDROn {U : Set ℝ} (hU : IsOpen U) (α : ℝ) (a₀ : P)
    (n s n' s' : ℕ) (A B : ℝ) (hE : sys.E₀ a₀ (n + s) = sys.E₀ a₀ (n' + s'))
    (hmap : ∀ x ∈ U, ∀ t ∈ Ioi (0 : ℝ), simVar α x t ∈ sys.I) :
    let uL := sys.susyState a₀ s n
    let uR := sys.susyState a₀ s' n'
    let VL := sys.susyPotential a₀ s
    let VR := sys.susyPotential a₀ s'
    SatisfiesCDROn U
      (fun x t ↦ B * t ^ (-α) * uR (simVar α x t))
      (fun x t ↦ t ^ (α - 1) * (2 * A * deriv uL (simVar α x t) + α * simVar α x t))
      (fun x t ↦ A * t ^ (2 * α - 1) * uL (simVar α x t))
      (fun x t ↦ B * A * t ^ (-(α + 1)) * (VL (simVar α x t) - VR (simVar α x t)) *
        uL (simVar α x t) * uR (simVar α x t)) :=
  sys.cdr_satisfiesCDROn hU α a₀ n' s' n s B A hE.symm hmap

/-- Under the parameter interchange `(n, s, A) <-> (n', s', B)`, the reaction term `R(x, t)`
negates identically. -/
theorem cdr_swap_reaction_eq_neg (α : ℝ) (a₀ : P) (n s n' s' : ℕ) (A B x t : ℝ) :
    let uL := sys.susyState a₀ s n
    let uR := sys.susyState a₀ s' n'
    let VL := sys.susyPotential a₀ s
    let VR := sys.susyPotential a₀ s'
    B * A * t ^ (-(α + 1)) * (VL (simVar α x t) - VR (simVar α x t)) *
        uL (simVar α x t) * uR (simVar α x t) =
      -(A * B * t ^ (-(α + 1)) * (VR (simVar α x t) - VL (simVar α x t)) *
        uR (simVar α x t) * uL (simVar α x t)) := by
  ring

end ShapeInvariantSystem

end Papers.arxiv_2409_09503

end
