module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rehana Naz, Willy Hereman, "Lie symmetries,
   closed-form solutions, and conservation laws of a constitutive equation modeling stress in
   elastic materials", arXiv:2409.15593 (v1), https://arxiv.org/abs/2409.15593v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constitutive Stress-Displacement PDE System, Discrete Symmetries, and Scaling Homogeneity

Foundational definitions and invariance theorems for the coupled nonlinear constitutive PDE system
modeling stress `σ(y, t)` and displacement `u(y, t)` in elastic materials:
`σ_y = δ u_{tt}` and `u_y = (1 / δ) σ (β + σ²)^n`.

## Main declarations

- `residualE1`, `residualE2`, `IsConstitutiveSolOn`, `isConstitutiveSolOn_iff`:
  PDE residuals and classical `C¹ × C²` solution predicate on open planar domains `Ω ⊆ ℝ × ℝ`.
- `eliminated_pde_of_isConstitutiveSolOn`, `eliminated_pde_nat_of_isConstitutiveSolOn`:
  elimination of `u` and `δ` yielding `σ_{yy} = (σ (β + σ²)^n)_{tt}` on `C¹ × C³` solutions.
- `discSymm1Sigma`, `discSymm1U`, `isConstitutiveSolOn_discSymm1`, and `discSymm2`..`discSymm4`:
  the four discrete reflection symmetries preserving the PDE system.
- `scaleSigma`, `scaleU`, `scaleBeta`, `scaleDomain`, `isConstitutiveSolOn_scale`,
  `isConstitutiveSolOn_normalize_beta`, `isConstitutiveSolOn_restore_beta`:
  the two-parameter family of scaling transformations preserving the PDE system for `κ > 0`, and
  explicit normalization between `β > 0` and `β = 1`.
- `IsUniformInRankWeights`, `isUniformInRankWeights_iff`,
  `isUniformInRankWeights_minimal_int`: weight/rank linear system and minimal integer weights
  `(r, s) = (1, n)`.
- `constStressSol_isConstitutiveSolOn`, `linearStressSol_isConstitutiveSolOn`:
  explicit non-degenerate solutions verifying joint satisfiability.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v1`):
- Section 1: `\label{magan-(3.7)-(3.8)}`, `\label{magan-(3.9)}`.
- Section 3: discrete reflection symmetries removing `±1` signs.
- Section 6.1: `\label{magan-sys1-scale}`,
  `\label{magan-sys1-weighteq1}`–`\label{magan-sys1-weightssimple}`.

## Formalization Notes

None for these foundational sections.
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff

/-! ### 1. Governing PDE System and Elimination of `u` -/

/-- First PDE residual `E¹(σ, u)(y, t) = σ_y - δ u_{tt}` of the constitutive elastic-material
system. -/
noncomputable def residualE1 (δ : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst σ p - δ * partialSnd (partialSnd u) p

/-- Function-level definitional equation for `residualE1`. -/
theorem residualE1_def (δ : ℝ) (σ u : ℝ × ℝ → ℝ) :
    residualE1 δ σ u = fun p ↦ partialFst σ p - δ * partialSnd (partialSnd u) p := by rfl

/-- Pointwise evaluation equation for `residualE1`. -/
@[simp]
theorem residualE1_apply (δ : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    residualE1 δ σ u p = partialFst σ p - δ * partialSnd (partialSnd u) p := by rfl

/-- Second PDE residual `E²(σ, u)(y, t) = u_y - (1 / δ) σ (β + σ²)^n` of the constitutive
elastic-material system. -/
noncomputable def residualE2 (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialFst u p - (1 / δ) * σ p * (β + σ p ^ 2) ^ n

/-- Function-level definitional equation for `residualE2`. -/
theorem residualE2_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    residualE2 δ β n σ u = fun p ↦ partialFst u p - (1 / δ) * σ p * (β + σ p ^ 2) ^ n := by rfl

/-- Pointwise evaluation equation for `residualE2`. -/
@[simp]
theorem residualE2_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    residualE2 δ β n σ u p = partialFst u p - (1 / δ) * σ p * (β + σ p ^ 2) ^ n := by rfl

/-- Classical solution predicate on an open planar set `Ω ⊆ ℝ × ℝ` for the constitutive
stress-displacement PDE system `σ_y = δ u_{tt}`, `u_y = (1 / δ) σ (β + σ²)^n`. -/
def IsConstitutiveSolOn (δ β n : ℝ) (Ω : Set (ℝ × ℝ)) (σ u : ℝ × ℝ → ℝ) : Prop :=
  IsOpen Ω ∧ δ ≠ 0 ∧ ContDiffOn ℝ 1 σ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
    ∀ p ∈ Ω, residualE1 δ σ u p = 0 ∧ residualE2 δ β n σ u p = 0

/-- Characterization of `IsConstitutiveSolOn` in terms of explicit partial derivative equations. -/
@[simp]
theorem isConstitutiveSolOn_iff {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ} :
    IsConstitutiveSolOn δ β n Ω σ u ↔
      IsOpen Ω ∧ δ ≠ 0 ∧ ContDiffOn ℝ 1 σ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
        ∀ p ∈ Ω,
          partialFst σ p = δ * partialSnd (partialSnd u) p ∧
            partialFst u p = (1 / δ) * σ p * (β + σ p ^ 2) ^ n := by
  simp only [IsConstitutiveSolOn, residualE1_apply, residualE2_apply, sub_eq_zero]

/-- Congruence of `IsConstitutiveSolOn` under pointwise equality on the open set `Ω`. -/
theorem IsConstitutiveSolOn.congr {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ₁ σ₂ u₁ u₂ : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ₁ u₁)
    (hσeq : Set.EqOn σ₂ σ₁ Ω) (hueq : Set.EqOn u₂ u₁ Ω) :
    IsConstitutiveSolOn δ β n Ω σ₂ u₂ := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ, hu, heq⟩
  refine isConstitutiveSolOn_iff.mpr ⟨hΩ, hδ, hσ.congr hσeq, hu.congr hueq, fun p hp ↦ ?_⟩
  have h1 : partialFst σ₂ p = partialFst σ₁ p := partialFst_congrOn hΩ hp hσeq
  have h2 : partialFst u₂ p = partialFst u₁ p := partialFst_congrOn hΩ hp hueq
  have hSndEq : Set.EqOn (partialSnd u₂) (partialSnd u₁) Ω :=
    fun q hq ↦ partialSnd_congrOn hΩ hq hueq
  have h3 : partialSnd (partialSnd u₂) p = partialSnd (partialSnd u₁) p :=
    partialSnd_congrOn hΩ hp hSndEq
  rcases heq p hp with ⟨he1, he2⟩
  refine ⟨?_, ?_⟩
  · simpa only [h1, h3] using he1
  · simpa only [h2, hσeq hp] using he2

private lemma partialFst_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ c * F q) p = c * partialFst F p := by
  simpa only [smul_eq_mul] using partialFst_const_smul c F p

private lemma partialSnd_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ c * F q) p = c * partialSnd F p := by
  simpa only [smul_eq_mul] using partialSnd_const_smul c F p

/-- Eliminating `u` from `σ_y = δ u_{tt}` and `u_y = (1 / δ) σ (β + σ²)^n` on `C¹ × C³` solutions
yields the single scalar PDE `σ_{yy} = (σ (β + σ²)^n)_{tt}`. -/
theorem eliminated_pde_of_isConstitutiveSolOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ u) (hu : ContDiffOn ℝ 3 u Ω) :
    ∀ p ∈ Ω,
      partialFst (partialFst σ) p =
        partialSnd (partialSnd (fun q ↦ σ q * (β + σ q ^ 2) ^ n)) p := by
  rcases (isConstitutiveSolOn_iff.mp hsol) with ⟨hΩ, hδ, -, -, heq⟩
  have he1 : ∀ q ∈ Ω, partialFst σ q = δ * partialSnd (partialSnd u) q :=
    fun q hq ↦ (heq q hq).1
  have he2 : ∀ q ∈ Ω, partialFst u q = (1 / δ) * σ q * (β + σ q ^ 2) ^ n :=
    fun q hq ↦ (heq q hq).2
  have hu_t : ContDiffOn ℝ 2 (partialSnd u) Ω := hu.partialSnd hΩ
  have he2_mul : ∀ q ∈ Ω, δ * partialFst u q = σ q * (β + σ q ^ 2) ^ n := by
    intro q hq
    rw [he2 q hq]
    field_simp [hδ]
  intro p hp_mem
  have h1 : partialFst (partialFst σ) p =
      partialFst (fun q ↦ δ * partialSnd (partialSnd u) q) p :=
    partialFst_congrOn hΩ hp_mem he1
  have h2 : partialFst (fun q ↦ δ * partialSnd (partialSnd u) q) p =
      δ * partialFst (partialSnd (partialSnd u)) p :=
    partialFst_const_mul_eq δ (partialSnd (partialSnd u)) p
  have hcomm1 : partialFst (partialSnd (partialSnd u)) p =
      partialSnd (partialFst (partialSnd u)) p :=
    partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu_t hp_mem
  have hcomm2_eq : Set.EqOn (partialFst (partialSnd u)) (partialSnd (partialFst u)) Ω :=
    fun q hq ↦ partialFst_partialSnd_eq_partialSnd_partialFst hΩ (hu.of_le (by norm_num)) hq
  have hcomm2 : partialSnd (partialFst (partialSnd u)) p =
      partialSnd (partialSnd (partialFst u)) p :=
    partialSnd_congrOn hΩ hp_mem hcomm2_eq
  have h3 : δ * partialSnd (partialSnd (partialFst u)) p =
      partialSnd (partialSnd (fun q ↦ δ * partialFst u q)) p := by
    have hmul1 : Set.EqOn (partialSnd (fun q ↦ δ * partialFst u q))
        (fun q ↦ δ * partialSnd (partialFst u) q) Ω :=
      fun q _ ↦ partialSnd_const_mul_eq δ (partialFst u) q
    rw [partialSnd_congrOn hΩ hp_mem hmul1]
    exact (partialSnd_const_mul_eq δ (partialSnd (partialFst u)) p).symm
  have h4 : partialSnd (partialSnd (fun q ↦ δ * partialFst u q)) p =
      partialSnd (partialSnd (fun q ↦ σ q * (β + σ q ^ 2) ^ n)) p := by
    have hsnd : Set.EqOn (partialSnd (fun q ↦ δ * partialFst u q))
        (partialSnd (fun q ↦ σ q * (β + σ q ^ 2) ^ n)) Ω :=
      fun q hq ↦ partialSnd_congrOn hΩ hq he2_mul
    exact partialSnd_congrOn hΩ hp_mem hsnd
  rw [h1, h2, hcomm1, hcomm2, h3, h4]

/-- Natural-exponent variant of `eliminated_pde_of_isConstitutiveSolOn` written with `ℕ` power
`^ n`. -/
theorem eliminated_pde_nat_of_isConstitutiveSolOn {δ β : ℝ} {n : ℕ} {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} (hsol : IsConstitutiveSolOn δ β (n : ℝ) Ω σ u)
    (hu : ContDiffOn ℝ 3 u Ω) :
    ∀ p ∈ Ω,
      partialFst (partialFst σ) p =
        partialSnd (partialSnd (fun q ↦ σ q * (β + σ q ^ 2) ^ n)) p := by
  simpa only [Real.rpow_natCast] using eliminated_pde_of_isConstitutiveSolOn hsol hu

/-! ### 2. Planar Derivative Helpers for Reflected and Scaled Maps -/

private lemma partialFst_comp_linear {f : ℝ × ℝ → ℝ} {a b : ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 1 f (a * p.1, b * p.2)) :
    partialFst (fun q : ℝ × ℝ ↦ f (a * q.1, b * q.2)) p = a * partialFst f (a * p.1, b * p.2) := by
  have h1 : DifferentiableAt ℝ (fun x ↦ f (x, b * p.2)) (a * p.1) := by
    have hlin : ContDiff ℝ 1 (fun x : ℝ ↦ (x, b * p.2)) :=
      contDiff_id.prodMk contDiff_const
    exact (hf.comp (a * p.1) (hlin.contDiffAt)).differentiableAt one_ne_zero
  have hlin : HasDerivAt (fun x : ℝ ↦ a * x) a p.1 := by
    simpa using (hasDerivAt_id p.1).const_mul a
  have hcomp : HasDerivAt (fun x : ℝ ↦ f (a * x, b * p.2))
      (deriv (fun x : ℝ ↦ f (x, b * p.2)) (a * p.1) * a) p.1 :=
    h1.hasDerivAt.comp p.1 hlin
  rw [partialFst_def, partialFst_def, hcomp.deriv]
  ring

private lemma partialSnd_comp_linear {f : ℝ × ℝ → ℝ} {a b : ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 1 f (a * p.1, b * p.2)) :
    partialSnd (fun q : ℝ × ℝ ↦ f (a * q.1, b * q.2)) p = b * partialSnd f (a * p.1, b * p.2) := by
  have h1 : DifferentiableAt ℝ (fun t ↦ f (a * p.1, t)) (b * p.2) := by
    have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ (a * p.1, t)) :=
      contDiff_const.prodMk contDiff_id
    exact (hf.comp (b * p.2) (hlin.contDiffAt)).differentiableAt one_ne_zero
  have hlin : HasDerivAt (fun t : ℝ ↦ b * t) b p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul b
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (a * p.1, b * t))
      (deriv (fun t : ℝ ↦ f (a * p.1, t)) (b * p.2) * b) p.2 :=
    h1.hasDerivAt.comp p.2 hlin
  rw [partialSnd_def, partialSnd_def, hcomp.deriv]
  ring

private lemma contDiffOn_comp_linear {Ω : Set (ℝ × ℝ)} {a b : ℝ}
    {n : WithTop ℕ∞} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f Ω) :
    ContDiffOn ℝ n (fun q : ℝ × ℝ ↦ f (a * q.1, b * q.2))
      {q : ℝ × ℝ | (a * q.1, b * q.2) ∈ Ω} := by
  have hmap : ContDiff ℝ n (fun q : ℝ × ℝ ↦ (a * q.1, b * q.2)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  exact hf.comp hmap.contDiffOn fun _ hq ↦ hq

private lemma isOpen_preimage_linear {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (a b : ℝ) :
    IsOpen {q : ℝ × ℝ | (a * q.1, b * q.2) ∈ Ω} := by
  have hcont : Continuous (fun q : ℝ × ℝ ↦ (a * q.1, b * q.2)) :=
    (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
  exact hΩ.preimage hcont

private lemma partialSnd_partialSnd_comp_linear {f : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {a b : ℝ}
    {p : ℝ × ℝ} (hp : (a * p.1, b * p.2) ∈ Ω) :
    partialSnd (partialSnd (fun q : ℝ × ℝ ↦ f (a * q.1, b * q.2))) p =
      b ^ 2 * partialSnd (partialSnd f) (a * p.1, b * p.2) := by
  have h1_cd : ContDiffOn ℝ 1 (partialSnd f) Ω := hf.partialSnd hΩ
  have h_eq : Set.EqOn (partialSnd (fun q : ℝ × ℝ ↦ f (a * q.1, b * q.2)))
      (fun q : ℝ × ℝ ↦ b * partialSnd f (a * q.1, b * q.2))
      {q : ℝ × ℝ | (a * q.1, b * q.2) ∈ Ω} := by
    intro q hq
    have hq_cd : ContDiffAt ℝ 1 f (a * q.1, b * q.2) :=
      (hf.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq)
    exact partialSnd_comp_linear hq_cd
  have hΩ' : IsOpen {q : ℝ × ℝ | (a * q.1, b * q.2) ∈ Ω} := isOpen_preimage_linear hΩ a b
  have hp' : p ∈ {q : ℝ × ℝ | (a * q.1, b * q.2) ∈ Ω} := hp
  rw [partialSnd_congrOn hΩ' hp' h_eq, partialSnd_const_mul_eq]
  have h2_at : ContDiffAt ℝ 1 (partialSnd f) (a * p.1, b * p.2) :=
    h1_cd.contDiffAt (hΩ.mem_nhds hp)
  rw [partialSnd_comp_linear h2_at]
  ring

/-! ### 3. Discrete Reflection Symmetries -/

/-- First discrete symmetry transformation on `σ`: `(y, t, σ, u) ↦ (y, -t, -σ, -u)`. -/
def discSymm1Sigma (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -σ (p.1, -p.2)

/-- First discrete symmetry transformation on `u`: `(y, t) ↦ -u(y, -t)`. -/
def discSymm1U (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -u (p.1, -p.2)

/-- Domain transformation `(y, t) ↦ (y, -t)` associated with the first discrete symmetry. -/
def discSymm1Domain (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1, -p.2) ∈ Ω}

/-- Function-level definition of `discSymm1Sigma`. -/
theorem discSymm1Sigma_def (σ : ℝ × ℝ → ℝ) :
    discSymm1Sigma σ = fun p ↦ -σ (p.1, -p.2) := by rfl
/-- Pointwise evaluation of `discSymm1Sigma`. -/
@[simp] theorem discSymm1Sigma_apply (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    discSymm1Sigma σ p = -σ (p.1, -p.2) := by rfl
/-- Function-level definition of `discSymm1U`. -/
theorem discSymm1U_def (u : ℝ × ℝ → ℝ) :
    discSymm1U u = fun p ↦ -u (p.1, -p.2) := by rfl
/-- Pointwise evaluation of `discSymm1U`. -/
@[simp] theorem discSymm1U_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    discSymm1U u p = -u (p.1, -p.2) := by rfl
/-- Membership characterization of `discSymm1Domain`. -/
@[simp] theorem mem_discSymm1Domain {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ discSymm1Domain Ω ↔ (p.1, -p.2) ∈ Ω := by rfl

/-- Second discrete symmetry transformation on `σ`: `(y, t, σ, u) ↦ (-y, -t, σ, -u)`. -/
def discSymm2Sigma (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := σ (-p.1, -p.2)

/-- Second discrete symmetry transformation on `u`: `(y, t) ↦ -u(-y, -t)`. -/
def discSymm2U (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -u (-p.1, -p.2)

/-- Domain transformation `(y, t) ↦ (-y, -t)` associated with the second discrete symmetry. -/
def discSymm2Domain (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p : ℝ × ℝ | (-p.1, -p.2) ∈ Ω}

/-- Function-level definition of `discSymm2Sigma`. -/
theorem discSymm2Sigma_def (σ : ℝ × ℝ → ℝ) :
    discSymm2Sigma σ = fun p ↦ σ (-p.1, -p.2) := by rfl
/-- Pointwise evaluation of `discSymm2Sigma`. -/
@[simp] theorem discSymm2Sigma_apply (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    discSymm2Sigma σ p = σ (-p.1, -p.2) := by rfl
/-- Function-level definition of `discSymm2U`. -/
theorem discSymm2U_def (u : ℝ × ℝ → ℝ) :
    discSymm2U u = fun p ↦ -u (-p.1, -p.2) := by rfl
/-- Pointwise evaluation of `discSymm2U`. -/
@[simp] theorem discSymm2U_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    discSymm2U u p = -u (-p.1, -p.2) := by rfl
/-- Membership characterization of `discSymm2Domain`. -/
@[simp] theorem mem_discSymm2Domain {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ discSymm2Domain Ω ↔ (-p.1, -p.2) ∈ Ω := by rfl

/-- Third discrete symmetry transformation on `σ`: `(y, t, σ, u) ↦ (y, -t, σ, u)`. -/
def discSymm3Sigma (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := σ (p.1, -p.2)

/-- Third discrete symmetry transformation on `u`: `(y, t) ↦ u(y, -t)`. -/
def discSymm3U (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := u (p.1, -p.2)

/-- Function-level definition of `discSymm3Sigma`. -/
theorem discSymm3Sigma_def (σ : ℝ × ℝ → ℝ) :
    discSymm3Sigma σ = fun p ↦ σ (p.1, -p.2) := by rfl
/-- Pointwise evaluation of `discSymm3Sigma`. -/
@[simp] theorem discSymm3Sigma_apply (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    discSymm3Sigma σ p = σ (p.1, -p.2) := by rfl
/-- Function-level definition of `discSymm3U`. -/
theorem discSymm3U_def (u : ℝ × ℝ → ℝ) :
    discSymm3U u = fun p ↦ u (p.1, -p.2) := by rfl
/-- Pointwise evaluation of `discSymm3U`. -/
@[simp] theorem discSymm3U_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    discSymm3U u p = u (p.1, -p.2) := by rfl

/-- Fourth discrete symmetry transformation on `σ`: `(y, t, σ, u) ↦ (y, t, -σ, -u)`. -/
def discSymm4Sigma (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -σ p

/-- Fourth discrete symmetry transformation on `u`: `(y, t) ↦ -u(y, t)`. -/
def discSymm4U (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -u p

/-- Function-level definition of `discSymm4Sigma`. -/
theorem discSymm4Sigma_def (σ : ℝ × ℝ → ℝ) :
    discSymm4Sigma σ = fun p ↦ -σ p := by rfl
/-- Pointwise evaluation of `discSymm4Sigma`. -/
@[simp] theorem discSymm4Sigma_apply (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    discSymm4Sigma σ p = -σ p := by rfl
/-- Function-level definition of `discSymm4U`. -/
theorem discSymm4U_def (u : ℝ × ℝ → ℝ) :
    discSymm4U u = fun p ↦ -u p := by rfl
/-- Pointwise evaluation of `discSymm4U`. -/
@[simp] theorem discSymm4U_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    discSymm4U u p = -u p := by rfl

/-- The reflection `(y, t, σ, u) ↦ (y, -t, -σ, -u)` preserves `IsConstitutiveSolOn`. -/
theorem isConstitutiveSolOn_discSymm1 {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ β n (discSymm1Domain Ω) (discSymm1Sigma σ) (discSymm1U u) := by
  rcases (isConstitutiveSolOn_iff.mp hsol) with ⟨hΩ, hδ, hσ, hu, heq⟩
  have hdom : discSymm1Domain Ω = {q : ℝ × ℝ | (1 * q.1, (-1 : ℝ) * q.2) ∈ Ω} := by
    ext q; simp only [mem_discSymm1Domain, Set.mem_ofPred_eq, one_mul, neg_one_mul]
  have hΩ' : IsOpen (discSymm1Domain Ω) := by
    rw [hdom]; exact isOpen_preimage_linear hΩ 1 (-1)
  have hσ_eq : discSymm1Sigma σ = fun q : ℝ × ℝ ↦ -(fun r : ℝ × ℝ ↦ σ (1 * r.1, (-1) * r.2)) q := by
    ext q; simp only [discSymm1Sigma_apply, one_mul, neg_one_mul]
  have hu_eq : discSymm1U u = fun q : ℝ × ℝ ↦ -(fun r : ℝ × ℝ ↦ u (1 * r.1, (-1) * r.2)) q := by
    ext q; simp only [discSymm1U_apply, one_mul, neg_one_mul]
  have hσ' : ContDiffOn ℝ 1 (discSymm1Sigma σ) (discSymm1Domain Ω) := by
    rw [hσ_eq, hdom]; exact (contDiffOn_comp_linear (a := 1) (b := -1) hσ).neg
  have hu' : ContDiffOn ℝ 2 (discSymm1U u) (discSymm1Domain Ω) := by
    rw [hu_eq, hdom]; exact (contDiffOn_comp_linear (a := 1) (b := -1) hu).neg
  refine isConstitutiveSolOn_iff.mpr ⟨hΩ', hδ, hσ', hu', fun p hp ↦ ?_⟩
  have hp' : ((1 : ℝ) * p.1, (-1 : ℝ) * p.2) ∈ Ω := by simpa using hp
  have hσ_at : ContDiffAt ℝ 1 σ (1 * p.1, (-1) * p.2) := hσ.contDiffAt (hΩ.mem_nhds hp')
  have hu_at : ContDiffAt ℝ 1 u (1 * p.1, (-1) * p.2) :=
    (hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hp')
  have hσ_y : partialFst (discSymm1Sigma σ) p = -partialFst σ (p.1, -p.2) := by
    rw [hσ_eq, partialFst_neg, partialFst_comp_linear hσ_at]; simp
  have hu_y : partialFst (discSymm1U u) p = -partialFst u (p.1, -p.2) := by
    rw [hu_eq, partialFst_neg, partialFst_comp_linear hu_at]; simp
  have hu_tt : partialSnd (partialSnd (discSymm1U u)) p =
      -partialSnd (partialSnd u) (p.1, -p.2) := by
    have hneg : Set.EqOn (partialSnd (discSymm1U u))
        (fun q ↦ -partialSnd (fun r : ℝ × ℝ ↦ u (1 * r.1, (-1) * r.2)) q)
        (discSymm1Domain Ω) := fun q _ ↦ by rw [hu_eq, partialSnd_neg]
    rw [partialSnd_congrOn hΩ' hp hneg, partialSnd_neg,
      partialSnd_partialSnd_comp_linear hΩ hu hp']
    simp
  rcases heq (p.1, -p.2) hp with ⟨he1, he2⟩
  refine ⟨?_, ?_⟩
  · rw [hσ_y, hu_tt, he1]; ring
  · rw [hu_y, discSymm1Sigma_apply, he2]; simp only [neg_sq]; ring

/-- The reflection `(y, t, σ, u) ↦ (-y, -t, σ, -u)` preserves `IsConstitutiveSolOn`. -/
theorem isConstitutiveSolOn_discSymm2 {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ β n (discSymm2Domain Ω) (discSymm2Sigma σ) (discSymm2U u) := by
  rcases (isConstitutiveSolOn_iff.mp hsol) with ⟨hΩ, hδ, hσ, hu, heq⟩
  have hdom : discSymm2Domain Ω = {q : ℝ × ℝ | ((-1 : ℝ) * q.1, (-1 : ℝ) * q.2) ∈ Ω} := by
    ext q; simp only [mem_discSymm2Domain, Set.mem_ofPred_eq, neg_one_mul]
  have hΩ' : IsOpen (discSymm2Domain Ω) := by
    rw [hdom]; exact isOpen_preimage_linear hΩ (-1) (-1)
  have hσ_eq : discSymm2Sigma σ = fun r : ℝ × ℝ ↦ σ ((-1) * r.1, (-1) * r.2) := by
    ext q; simp only [discSymm2Sigma_apply, neg_one_mul]
  have hu_eq : discSymm2U u = fun q : ℝ × ℝ ↦ -(fun r : ℝ × ℝ ↦ u ((-1) * r.1, (-1) * r.2)) q := by
    ext q; simp only [discSymm2U_apply, neg_one_mul]
  have hσ' : ContDiffOn ℝ 1 (discSymm2Sigma σ) (discSymm2Domain Ω) := by
    rw [hσ_eq, hdom]; exact contDiffOn_comp_linear (a := -1) (b := -1) hσ
  have hu' : ContDiffOn ℝ 2 (discSymm2U u) (discSymm2Domain Ω) := by
    rw [hu_eq, hdom]; exact (contDiffOn_comp_linear (a := -1) (b := -1) hu).neg
  refine isConstitutiveSolOn_iff.mpr ⟨hΩ', hδ, hσ', hu', fun p hp ↦ ?_⟩
  have hp' : ((-1 : ℝ) * p.1, (-1 : ℝ) * p.2) ∈ Ω := by simpa using hp
  have hσ_at : ContDiffAt ℝ 1 σ ((-1) * p.1, (-1) * p.2) := hσ.contDiffAt (hΩ.mem_nhds hp')
  have hu_at : ContDiffAt ℝ 1 u ((-1) * p.1, (-1) * p.2) :=
    (hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hp')
  have hσ_y : partialFst (discSymm2Sigma σ) p = -partialFst σ (-p.1, -p.2) := by
    rw [hσ_eq, partialFst_comp_linear hσ_at]; simp
  have hu_y : partialFst (discSymm2U u) p = partialFst u (-p.1, -p.2) := by
    rw [hu_eq, partialFst_neg, partialFst_comp_linear hu_at]; simp
  have hu_tt : partialSnd (partialSnd (discSymm2U u)) p =
      -partialSnd (partialSnd u) (-p.1, -p.2) := by
    have hneg : Set.EqOn (partialSnd (discSymm2U u))
        (fun q ↦ -partialSnd (fun r : ℝ × ℝ ↦ u ((-1) * r.1, (-1) * r.2)) q)
        (discSymm2Domain Ω) := fun q _ ↦ by rw [hu_eq, partialSnd_neg]
    rw [partialSnd_congrOn hΩ' hp hneg, partialSnd_neg,
      partialSnd_partialSnd_comp_linear hΩ hu hp']
    simp
  rcases heq (-p.1, -p.2) hp with ⟨he1, he2⟩
  refine ⟨?_, ?_⟩
  · rw [hσ_y, hu_tt, he1]; ring
  · rw [hu_y, discSymm2Sigma_apply, he2]

/-- The reflection `(y, t, σ, u) ↦ (y, -t, σ, u)` preserves `IsConstitutiveSolOn`. -/
theorem isConstitutiveSolOn_discSymm3 {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ β n (discSymm1Domain Ω) (discSymm3Sigma σ) (discSymm3U u) := by
  rcases (isConstitutiveSolOn_iff.mp hsol) with ⟨hΩ, hδ, hσ, hu, heq⟩
  have hdom : discSymm1Domain Ω = {q : ℝ × ℝ | ((1 : ℝ) * q.1, (-1 : ℝ) * q.2) ∈ Ω} := by
    ext q; simp only [mem_discSymm1Domain, Set.mem_ofPred_eq, one_mul, neg_one_mul]
  have hΩ' : IsOpen (discSymm1Domain Ω) := by
    rw [hdom]; exact isOpen_preimage_linear hΩ 1 (-1)
  have hσ_eq : discSymm3Sigma σ = fun r : ℝ × ℝ ↦ σ (1 * r.1, (-1) * r.2) := by
    ext q; simp only [discSymm3Sigma_apply, one_mul, neg_one_mul]
  have hu_eq : discSymm3U u = fun r : ℝ × ℝ ↦ u (1 * r.1, (-1) * r.2) := by
    ext q; simp only [discSymm3U_apply, one_mul, neg_one_mul]
  have hσ' : ContDiffOn ℝ 1 (discSymm3Sigma σ) (discSymm1Domain Ω) := by
    rw [hσ_eq, hdom]; exact contDiffOn_comp_linear (a := 1) (b := -1) hσ
  have hu' : ContDiffOn ℝ 2 (discSymm3U u) (discSymm1Domain Ω) := by
    rw [hu_eq, hdom]; exact contDiffOn_comp_linear (a := 1) (b := -1) hu
  refine isConstitutiveSolOn_iff.mpr ⟨hΩ', hδ, hσ', hu', fun p hp ↦ ?_⟩
  have hp' : ((1 : ℝ) * p.1, (-1 : ℝ) * p.2) ∈ Ω := by simpa using hp
  have hσ_at : ContDiffAt ℝ 1 σ (1 * p.1, (-1) * p.2) := hσ.contDiffAt (hΩ.mem_nhds hp')
  have hu_at : ContDiffAt ℝ 1 u (1 * p.1, (-1) * p.2) :=
    (hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hp')
  have hσ_y : partialFst (discSymm3Sigma σ) p = partialFst σ (p.1, -p.2) := by
    rw [hσ_eq, partialFst_comp_linear hσ_at]; simp
  have hu_y : partialFst (discSymm3U u) p = partialFst u (p.1, -p.2) := by
    rw [hu_eq, partialFst_comp_linear hu_at]; simp
  have hu_tt : partialSnd (partialSnd (discSymm3U u)) p =
      partialSnd (partialSnd u) (p.1, -p.2) := by
    rw [hu_eq, partialSnd_partialSnd_comp_linear hΩ hu hp']; simp
  rcases heq (p.1, -p.2) hp with ⟨he1, he2⟩
  refine ⟨?_, ?_⟩
  · rw [hσ_y, hu_tt, he1]
  · rw [hu_y, discSymm3Sigma_apply, he2]

/-- The reflection `(y, t, σ, u) ↦ (y, t, -σ, -u)` preserves `IsConstitutiveSolOn`. -/
theorem isConstitutiveSolOn_discSymm4 {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ β n Ω (discSymm4Sigma σ) (discSymm4U u) := by
  rcases (isConstitutiveSolOn_iff.mp hsol) with ⟨hΩ, hδ, hσ, hu, heq⟩
  have hσ_eq : discSymm4Sigma σ = fun q ↦ -σ q := discSymm4Sigma_def σ
  have hu_eq : discSymm4U u = fun q ↦ -u q := discSymm4U_def u
  refine isConstitutiveSolOn_iff.mpr ⟨hΩ, hδ, ?_, ?_, fun p hp ↦ ?_⟩
  · rw [hσ_eq]; exact hσ.neg
  · rw [hu_eq]; exact hu.neg
  · have hσ_y : partialFst (discSymm4Sigma σ) p = -partialFst σ p := by
      rw [hσ_eq, partialFst_neg]
    have hu_y : partialFst (discSymm4U u) p = -partialFst u p := by
      rw [hu_eq, partialFst_neg]
    have hu_tt : partialSnd (partialSnd (discSymm4U u)) p = -partialSnd (partialSnd u) p := by
      have hneg : Set.EqOn (partialSnd (discSymm4U u)) (fun q ↦ -partialSnd u q) Ω :=
        fun q _ ↦ by rw [hu_eq, partialSnd_neg]
      rw [partialSnd_congrOn hΩ hp hneg, partialSnd_neg]
    rcases heq p hp with ⟨he1, he2⟩
    refine ⟨?_, ?_⟩
    · rw [hσ_y, hu_tt, he1]; ring
    · rw [hu_y, discSymm4Sigma_apply, he2]; simp only [neg_sq]; ring

/-! ### 4. Two-Parameter Scaling Symmetry and Weight/Rank System -/

/-- Scaled stress field `σ̃(ỹ, t̃) = κ^r σ(κ^{(2n+1)r - s} ỹ, κ^{(n+1)r - s} t̃)`. -/
noncomputable def scaleSigma (κ r s n : ℝ) (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  κ ^ r * σ (κ ^ ((2 * n + 1) * r - s) * p.1, κ ^ ((n + 1) * r - s) * p.2)

/-- Scaled displacement field `ũ(ỹ, t̃) = κ^s u(κ^{(2n+1)r - s} ỹ, κ^{(n+1)r - s} t̃)`. -/
noncomputable def scaleU (κ r s n : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  κ ^ s * u (κ ^ ((2 * n + 1) * r - s) * p.1, κ ^ ((n + 1) * r - s) * p.2)

/-- Scaled auxiliary parameter `β̃ = κ^{2r} β`. -/
noncomputable def scaleBeta (κ r β : ℝ) : ℝ := κ ^ (2 * r) * β

/-- Scaled open domain for `(ỹ, t̃)` corresponding to `(y, t) ∈ Ω`. -/
noncomputable def scaleDomain (κ r s n : ℝ) (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (κ ^ ((2 * n + 1) * r - s) * p.1, κ ^ ((n + 1) * r - s) * p.2) ∈ Ω}

/-- Function-level definition of `scaleSigma`. -/
theorem scaleSigma_def (κ r s n : ℝ) (σ : ℝ × ℝ → ℝ) :
    scaleSigma κ r s n σ =
      fun p ↦ κ ^ r * σ (κ ^ ((2 * n + 1) * r - s) * p.1, κ ^ ((n + 1) * r - s) * p.2) := by
  rfl

/-- Pointwise evaluation of `scaleSigma`. -/
@[simp] theorem scaleSigma_apply (κ r s n : ℝ) (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    scaleSigma κ r s n σ p =
      κ ^ r * σ (κ ^ ((2 * n + 1) * r - s) * p.1, κ ^ ((n + 1) * r - s) * p.2) := by rfl

/-- Function-level definition of `scaleU`. -/
theorem scaleU_def (κ r s n : ℝ) (u : ℝ × ℝ → ℝ) :
    scaleU κ r s n u =
      fun p ↦ κ ^ s * u (κ ^ ((2 * n + 1) * r - s) * p.1, κ ^ ((n + 1) * r - s) * p.2) := by
  rfl

/-- Pointwise evaluation of `scaleU`. -/
@[simp] theorem scaleU_apply (κ r s n : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    scaleU κ r s n u p =
      κ ^ s * u (κ ^ ((2 * n + 1) * r - s) * p.1, κ ^ ((n + 1) * r - s) * p.2) := by rfl

/-- Definitional equation for `scaleBeta`. -/
@[simp] theorem scaleBeta_apply (κ r β : ℝ) : scaleBeta κ r β = κ ^ (2 * r) * β := by rfl

/-- Membership characterization of `scaleDomain`. -/
@[simp] theorem mem_scaleDomain {κ r s n : ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ scaleDomain κ r s n Ω ↔
      (κ ^ ((2 * n + 1) * r - s) * p.1, κ ^ ((n + 1) * r - s) * p.2) ∈ Ω := by rfl

/-- Two-parameter dilation symmetry of the constitutive PDE system (for `κ > 0` and
`0 < β` or integer `n`). -/
theorem isConstitutiveSolOn_scale {δ β n κ r s : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ}
    (hκ : 0 < κ) (hsol : IsConstitutiveSolOn δ β n Ω σ u)
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) :
    IsConstitutiveSolOn δ (scaleBeta κ r β) n (scaleDomain κ r s n Ω)
      (scaleSigma κ r s n σ) (scaleU κ r s n u) := by
  rcases (isConstitutiveSolOn_iff.mp hsol) with ⟨hΩ, hδ, hσ, hu, heq⟩
  set a : ℝ := κ ^ ((2 * n + 1) * r - s)
  set b : ℝ := κ ^ ((n + 1) * r - s)
  have hdom : scaleDomain κ r s n Ω = {q : ℝ × ℝ | (a * q.1, b * q.2) ∈ Ω} := by
    ext q; simp only [mem_scaleDomain, Set.mem_ofPred_eq, a, b]
  have hΩ' : IsOpen (scaleDomain κ r s n Ω) := by
    rw [hdom]; exact isOpen_preimage_linear hΩ a b
  have hσ_eq : scaleSigma κ r s n σ =
      fun q ↦ κ ^ r * (fun r' : ℝ × ℝ ↦ σ (a * r'.1, b * r'.2)) q := by
    ext q; simp only [scaleSigma_apply, a, b]
  have hu_eq : scaleU κ r s n u =
      fun q ↦ κ ^ s * (fun r' : ℝ × ℝ ↦ u (a * r'.1, b * r'.2)) q := by
    ext q; simp only [scaleU_apply, a, b]
  have hσ' : ContDiffOn ℝ 1 (scaleSigma κ r s n σ) (scaleDomain κ r s n Ω) := by
    rw [hσ_eq, hdom]; exact contDiffOn_const.mul (contDiffOn_comp_linear hσ)
  have hu' : ContDiffOn ℝ 2 (scaleU κ r s n u) (scaleDomain κ r s n Ω) := by
    rw [hu_eq, hdom]; exact contDiffOn_const.mul (contDiffOn_comp_linear hu)
  refine isConstitutiveSolOn_iff.mpr ⟨hΩ', hδ, hσ', hu', fun p hp ↦ ?_⟩
  have hp' : (a * p.1, b * p.2) ∈ Ω := hp
  have hσ_at : ContDiffAt ℝ 1 σ (a * p.1, b * p.2) := hσ.contDiffAt (hΩ.mem_nhds hp')
  have hu_at : ContDiffAt ℝ 1 u (a * p.1, b * p.2) :=
    (hu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hp')
  have hσ_y : partialFst (scaleSigma κ r s n σ) p =
      κ ^ r * a * partialFst σ (a * p.1, b * p.2) := by
    rw [hσ_eq, partialFst_const_mul_eq, partialFst_comp_linear hσ_at]; ring
  have hu_y : partialFst (scaleU κ r s n u) p =
      κ ^ s * a * partialFst u (a * p.1, b * p.2) := by
    rw [hu_eq, partialFst_const_mul_eq, partialFst_comp_linear hu_at]; ring
  have hu_tt : partialSnd (partialSnd (scaleU κ r s n u)) p =
      κ ^ s * b ^ 2 * partialSnd (partialSnd u) (a * p.1, b * p.2) := by
    have hmul : Set.EqOn (partialSnd (scaleU κ r s n u))
        (fun q ↦ κ ^ s * partialSnd (fun r' : ℝ × ℝ ↦ u (a * r'.1, b * r'.2)) q)
        (scaleDomain κ r s n Ω) := fun q _ ↦ by
      rw [hu_eq, partialSnd_const_mul_eq]
    rw [partialSnd_congrOn hΩ' hp hmul, partialSnd_const_mul_eq,
      partialSnd_partialSnd_comp_linear hΩ hu hp']
    ring
  have h1_pow : κ ^ r * a = κ ^ s * b ^ 2 := by
    dsimp only [a, b]
    rw [← Real.rpow_add hκ, ← Real.rpow_natCast b 2, ← Real.rpow_mul hκ.le, ← Real.rpow_add hκ]
    congr 1; ring
  rcases heq (a * p.1, b * p.2) hp' with ⟨he1, he2⟩
  refine ⟨?_, ?_⟩
  · rw [hσ_y, hu_tt, he1, ← h1_pow]; ring
  · rw [hu_y, scaleSigma_apply, scaleBeta_apply, he2]
    have h2_base : κ ^ (2 * r) * β + (κ ^ r * σ (a * p.1, b * p.2)) ^ 2 =
        κ ^ (2 * r) * (β + σ (a * p.1, b * p.2) ^ 2) := by
      have hsq : (κ ^ r) ^ 2 = κ ^ (2 * r) := by
        rw [← Real.rpow_natCast (κ ^ r) 2, ← Real.rpow_mul hκ.le]; congr 1; ring
      linear_combination (σ (a * p.1, b * p.2) ^ 2) * hsq
    have h2_pow : (κ ^ (2 * r) * (β + σ (a * p.1, b * p.2) ^ 2)) ^ n =
        κ ^ (2 * n * r) * (β + σ (a * p.1, b * p.2) ^ 2) ^ n := by
      have hκ2_nonneg : 0 ≤ κ ^ (2 * r) := (Real.rpow_pos_of_pos hκ _).le
      have hmul : (κ ^ (2 * r) * (β + σ (a * p.1, b * p.2) ^ 2)) ^ n =
          (κ ^ (2 * r)) ^ n * (β + σ (a * p.1, b * p.2) ^ 2) ^ n := by
        rcases hβ with hβ_pos | ⟨k, rfl⟩
        · have hpos2 : 0 ≤ β + σ (a * p.1, b * p.2) ^ 2 := by positivity
          exact Real.mul_rpow hκ2_nonneg hpos2
        · simp only [Real.rpow_natCast, mul_pow]
      rw [hmul, ← Real.rpow_mul hκ.le, show 2 * r * n = 2 * n * r by ring]
    have h2_exp : κ ^ s * a = κ ^ r * κ ^ (2 * n * r) := by
      dsimp only [a]
      rw [← Real.rpow_add hκ, ← Real.rpow_add hκ]
      congr 1; ring
    rw [h2_base, h2_pow]
    linear_combination ((1 / δ) * σ (a * p.1, b * p.2) * (β + σ (a * p.1, b * p.2) ^ 2) ^ n) *
      h2_exp

/-- Parameter normalization from any `β > 0` to `β = 1` via `isConstitutiveSolOn_scale` with
`κ = β ^ (-1 / 2)` and `r = 1`. -/
theorem isConstitutiveSolOn_normalize_beta {δ β n : ℝ} (s : ℝ) {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} (hβ : 0 < β) (hsol : IsConstitutiveSolOn δ β n Ω σ u) :
    IsConstitutiveSolOn δ 1 n (scaleDomain (β ^ (-1 / 2 : ℝ)) 1 s n Ω)
      (scaleSigma (β ^ (-1 / 2 : ℝ)) 1 s n σ) (scaleU (β ^ (-1 / 2 : ℝ)) 1 s n u) := by
  have hκ : 0 < β ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
  have hsc := isConstitutiveSolOn_scale (r := 1) (s := s) hκ hsol (Or.inl hβ)
  have hβ_eq : scaleBeta (β ^ (-1 / 2 : ℝ)) 1 β = 1 := by
    rw [scaleBeta_apply, ← Real.rpow_mul hβ.le, show (-1 / 2 : ℝ) * (2 * 1) = -1 by ring,
      Real.rpow_neg_one, inv_mul_cancel₀ hβ.ne']
  rwa [hβ_eq] at hsc

/-- Inverse parameter scaling restoring any `β > 0` from a normalized `β = 1` solution via
`isConstitutiveSolOn_scale` with `κ = β ^ (1 / 2)` and `r = 1`. -/
theorem isConstitutiveSolOn_restore_beta {δ β n : ℝ} (s : ℝ) {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} (hβ : 0 < β) (hsol : IsConstitutiveSolOn δ 1 n Ω σ u) :
    IsConstitutiveSolOn δ β n (scaleDomain (β ^ (1 / 2 : ℝ)) 1 s n Ω)
      (scaleSigma (β ^ (1 / 2 : ℝ)) 1 s n σ) (scaleU (β ^ (1 / 2 : ℝ)) 1 s n u) := by
  have hκ : 0 < β ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ _
  have hsc := isConstitutiveSolOn_scale (r := 1) (s := s) hκ hsol (Or.inl one_pos)
  have hβ_eq : scaleBeta (β ^ (1 / 2 : ℝ)) 1 1 = β := by
    rw [scaleBeta_apply, mul_one, ← Real.rpow_mul hβ.le, show (1 / 2 : ℝ) * (2 * 1) = 1 by ring,
      Real.rpow_one]
  rwa [hβ_eq] at hsc

/-- Uniformity-in-rank weight equations for the constitutive PDE system:
`W(σ) + W(D_y) = W(u) + 2 W(D_t)`, `W(u) + W(D_y) = (2n + 1) W(σ)`, and `W(β) = 2 W(σ)`. -/
def IsUniformInRankWeights (n wDy wDt wSigma wU wBeta : ℝ) : Prop :=
  wSigma + wDy = wU + 2 * wDt ∧ wU + wDy = (2 * n + 1) * wSigma ∧ wBeta = 2 * wSigma

/-- Explicit solution of the uniformity-in-rank weight equations in terms of `W(σ)` and `W(u)`. -/
@[simp]
theorem isUniformInRankWeights_iff {n wDy wDt wSigma wU wBeta : ℝ} :
    IsUniformInRankWeights n wDy wDt wSigma wU wBeta ↔
      wDy = (2 * n + 1) * wSigma - wU ∧
        wDt = (n + 1) * wSigma - wU ∧
        wBeta = 2 * wSigma := by
  simp only [IsUniformInRankWeights]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨by linarith, by linarith, h3⟩

/-- Minimal integer choice `(W(σ), W(u)) = (1, n)` satisfies uniformity in rank with weights
`W(D_y) = n + 1`, `W(D_t) = 1`, `W(σ) = 1`, `W(u) = n`, `W(β) = 2`. -/
theorem isUniformInRankWeights_minimal_int (n : ℝ) :
    IsUniformInRankWeights n (n + 1) 1 1 n 2 := by
  rw [isUniformInRankWeights_iff]
  refine ⟨by ring, by ring, by ring⟩

/-! ### 5. Explicit Non-Degenerate Solution Witnesses -/

/-- Constant-stress shear solution `σ(y, t) = C₁`, `u(y, t) = (1 / δ) C₁ (β + C₁²)^n y + C₂ t`
satisfies the constitutive PDE system globally on `ℝ × ℝ` for every `δ ≠ 0`, `β`, `n`. -/
theorem constStressSol_isConstitutiveSolOn {δ β n C₁ C₂ : ℝ} (hδ : δ ≠ 0) :
    IsConstitutiveSolOn δ β n Set.univ
      (fun _ : ℝ × ℝ ↦ C₁)
      (fun p : ℝ × ℝ ↦ (1 / δ) * C₁ * (β + C₁ ^ 2) ^ n * p.1 + C₂ * p.2) := by
  refine isConstitutiveSolOn_iff.mpr ⟨isOpen_univ, hδ, contDiffOn_const, ?_, fun p _ ↦ ?_⟩
  · exact ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).contDiffOn
  · have hσy : partialFst (fun _ : ℝ × ℝ ↦ C₁) p = 0 := partialFst_const C₁ p
    have huy : partialFst
        (fun q : ℝ × ℝ ↦ (1 / δ) * C₁ * (β + C₁ ^ 2) ^ n * q.1 + C₂ * q.2) p =
        (1 / δ) * C₁ * (β + C₁ ^ 2) ^ n := by
      rw [partialFst_def]
      have hd : HasDerivAt
          (fun x : ℝ ↦ (1 / δ) * C₁ * (β + C₁ ^ 2) ^ n * x + C₂ * p.2)
          ((1 / δ) * C₁ * (β + C₁ ^ 2) ^ n) p.1 := by
        simpa using ((hasDerivAt_id p.1).const_mul ((1 / δ) * C₁ * (β + C₁ ^ 2) ^ n)).add_const
          (C₂ * p.2)
      exact hd.deriv
    have hutt : partialSnd (partialSnd
        (fun q : ℝ × ℝ ↦ (1 / δ) * C₁ * (β + C₁ ^ 2) ^ n * q.1 + C₂ * q.2)) p = 0 := by
      have hut : (partialSnd
          (fun q : ℝ × ℝ ↦ (1 / δ) * C₁ * (β + C₁ ^ 2) ^ n * q.1 + C₂ * q.2)) =
          fun _ ↦ C₂ := by
        ext q
        rw [partialSnd_def]
        have hd : HasDerivAt
            (fun t : ℝ ↦ (1 / δ) * C₁ * (β + C₁ ^ 2) ^ n * q.1 + C₂ * t) C₂ q.2 := by
          simpa using ((hasDerivAt_id q.2).const_mul C₂).const_add
            ((1 / δ) * C₁ * (β + C₁ ^ 2) ^ n * q.1)
        exact hd.deriv
      rw [hut, partialSnd_const]
    rw [hσy, hutt, huy]
    simp

/-- Linear-stress, quadratic-in-time solution `σ(y, t) = δ y + C₇`,
`u(y, t) = t² / 2 + 1 / (2 δ² (n + 1)) (β + (δ y + C₇)²)^(n + 1) + C₈` satisfies the constitutive
PDE system globally on `ℝ × ℝ` when `δ ≠ 0`, `n + 1 ≠ 0`, and `0 < β`. -/
theorem linearStressSol_isConstitutiveSolOn {δ β n C₇ C₈ : ℝ} (hδ : δ ≠ 0) (hβ : 0 < β)
    (hn : n + 1 ≠ 0) :
    IsConstitutiveSolOn δ β n Set.univ
      (fun p : ℝ × ℝ ↦ δ * p.1 + C₇)
      (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 +
        (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * p.1 + C₇) ^ 2) ^ (n + 1) + C₈) := by
  have hσ_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ δ * p.1 + C₇) :=
    (contDiff_const.mul contDiff_fst).add contDiff_const
  have hu_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 +
      (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * p.1 + C₇) ^ 2) ^ (n + 1) + C₈) := by
    refine (((contDiff_snd.pow 2).div_const 2).add (contDiff_const.mul ?_)).add contDiff_const
    refine ContDiff.rpow_const_of_ne (contDiff_const.add ((contDiff_const.mul contDiff_fst).add
      contDiff_const |>.pow 2)) fun p ↦ ?_
    positivity
  refine isConstitutiveSolOn_iff.mpr
    ⟨isOpen_univ, hδ, hσ_cd.contDiffOn, hu_cd.contDiffOn, fun p _ ↦ ?_⟩
  have hσ_y : partialFst (fun q : ℝ × ℝ ↦ δ * q.1 + C₇) p = δ := by
    rw [partialFst_def]
    have hd : HasDerivAt (fun x : ℝ ↦ δ * x + C₇) δ p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul δ).add_const C₇
    exact hd.deriv
  have hu_tt : partialSnd (partialSnd (fun q : ℝ × ℝ ↦ q.2 ^ 2 / 2 +
      (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈)) p = 1 := by
    have hut : partialSnd (fun q : ℝ × ℝ ↦ q.2 ^ 2 / 2 +
        (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈) =
        fun q ↦ q.2 := by
      ext q
      rw [partialSnd_def]
      have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 +
          (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈) q.2 q.2 := by
        have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) q.2 q.2 := by
          simpa using ((hasDerivAt_pow 2 q.2).div_const 2)
        exact (ht.add_const _).add_const C₈
      exact hd.deriv
    rw [hut, partialSnd_snd]
  have hu_y : partialFst (fun q : ℝ × ℝ ↦ q.2 ^ 2 / 2 +
      (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ (n + 1) + C₈) p =
      (1 / δ) * (δ * p.1 + C₇) * (β + (δ * p.1 + C₇) ^ 2) ^ n := by
    rw [partialFst_def]
    have hbase : HasDerivAt (fun x : ℝ ↦ β + (δ * x + C₇) ^ 2)
        (2 * (δ * p.1 + C₇) * δ) p.1 := by
      have hlin : HasDerivAt (fun x : ℝ ↦ δ * x + C₇) δ p.1 := by
        simpa using ((hasDerivAt_id p.1).const_mul δ).add_const C₇
      simpa [mul_assoc] using (hlin.pow 2).const_add β
    have hpow := Real.hasDerivAt_rpow_const (x := β + (δ * p.1 + C₇) ^ 2) (p := n + 1)
      (Or.inl (by positivity))
    have hcomp := (hpow.comp p.1 hbase).const_mul (1 / (2 * δ ^ 2 * (n + 1)))
    have hfull := (hcomp.const_add (p.2 ^ 2 / 2)).add_const C₈
    dsimp only [Function.comp_def] at hfull
    change deriv (fun x : ℝ ↦ p.2 ^ 2 / 2 +
      (1 / (2 * δ ^ 2 * (n + 1))) * (β + (δ * x + C₇) ^ 2) ^ (n + 1) + C₈) p.1 = _
    rw [hfull.deriv, show (n + 1 - 1 : ℝ) = n by ring]
    field_simp [hδ, hn]
  refine ⟨?_, hu_y⟩
  rw [hσ_y, hu_tt, mul_one]

end Papers.arxiv_2409_15593
