module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rehana Naz, Willy Hereman, "Lie symmetries,
   closed-form solutions, and conservation laws of a constitutive equation modeling stress in
   elastic materials", arXiv:2409.15593 (v3), https://arxiv.org/abs/2409.15593v3. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_15593.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base Conservation Laws (Laws 1--4), Multipliers, and Symbolic Homotopy Derivation

Formalization of Sections 6.2 (Laws 1--4, multipliers, and rank/weight consistency) and 6.3
(1D `t`-jet Euler and homotopy operators deriving Law 4 for `n = 1` and specializing `n = 2, 3`,
`1/2`, `1/3`) for `σ_y = δ u_{tt}`, `u_y = (1 / δ) σ (β + σ²)^n`.

## Main declarations

- `IsConservationLawOn`, `IsConservationLawOn.mono`, `IsConservationLawOn.add`,
  `IsConservationLawOn.const_mul`: conservation law predicate `D_y T^y + D_t T^t = 0`.
- `IsMultiplierIdentityOn`, `IsMultiplierIdentityOn.isConservationLawOn`: off-shell multiplier
  identities `Λ₁ E¹ + Λ₂ E² = D_y T^y + D_t T^t` and verification for Laws 1--3.
- `consLaw1Density`..`consLaw4Flux`, `consLaw1_isConservationLawOn`..`consLaw4_isConservationLawOn`:
  Conservation Laws 1--4, `n = 1, 2, 3` specializations, and `n = 1/2, 1/3` witnesses.
- `IsConservationLawRankUniform`, `rank_flux_conslaw_minimal_iff`,
  `rank4_candidate_monomials_weights`: weight/rank verification relations.
- `TJet3`, `jetPartialSigma`, `jetPartialU`, `jetDt`, `eulerOpSigma`, `eulerOpU`,
  `homotopyIntegrandSigma`, `homotopyIntegrandU`, `homotopyOp`: 1D `t`-jet calculus and
  derivation of Law 4 for `n = 1`.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v3`), Sections 6.2 and 6.3.

## Formalization Notes

None for Sections 6.2 (Laws 1--4) and 6.3.
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff Interval

/-! ### 1. Conservation Laws, Linearity, and Multiplier Identities -/

/-- `(Ty, Tt)` is a conservation law for `(δ, β, n)` on `Ω` at regularity `(kσ, ku)` if
`D_y (Ty σ u) + D_t (Tt σ u) = 0` pointwise on `Ω` for every `C^{kσ} × C^{ku}` solution. -/
def IsConservationLawOn (kσ ku : WithTop ℕ∞) (δ β n : ℝ) (Ω : Set (ℝ × ℝ))
    (Ty Tt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) : Prop :=
  ∀ σ u, IsConstitutiveSolOn δ β n Ω σ u → ContDiffOn ℝ kσ σ Ω → ContDiffOn ℝ ku u Ω →
    ∀ p ∈ Ω, partialFst (Ty σ u) p + partialSnd (Tt σ u) p = 0

@[simp] theorem isConservationLawOn_iff {kσ ku : WithTop ℕ∞} {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    {Ty Tt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} :
    IsConservationLawOn kσ ku δ β n Ω Ty Tt ↔
      ∀ σ u, IsConstitutiveSolOn δ β n Ω σ u → ContDiffOn ℝ kσ σ Ω → ContDiffOn ℝ ku u Ω →
        ∀ p ∈ Ω, partialFst (Ty σ u) p + partialSnd (Tt σ u) p = 0 := by rfl

/-- Monotonicity of `IsConservationLawOn` with respect to smoothness orders `(kσ, ku)`. -/
theorem IsConservationLawOn.mono {kσ kσ' ku ku' : WithTop ℕ∞} {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    {Ty Tt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hkσ : kσ ≤ kσ') (hku : ku ≤ ku') (h : IsConservationLawOn kσ ku δ β n Ω Ty Tt) :
    IsConservationLawOn kσ' ku' δ β n Ω Ty Tt :=
  fun σ u hsol hσ hu p hp ↦ h σ u hsol (hσ.of_le hkσ) (hu.of_le hku) p hp

/-- Closure of `IsConservationLawOn` under pointwise addition of `C¹` density-flux pairs. -/
theorem IsConservationLawOn.add {kσ ku : WithTop ℕ∞} {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) {Ty₁ Tt₁ Ty₂ Tt₂ : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (h1 : IsConservationLawOn kσ ku δ β n Ω Ty₁ Tt₁)
    (h2 : IsConservationLawOn kσ ku δ β n Ω Ty₂ Tt₂)
    (hreg1 : ∀ σ u, IsConstitutiveSolOn δ β n Ω σ u → ContDiffOn ℝ kσ σ Ω →
      ContDiffOn ℝ ku u Ω → ContDiffOn ℝ 1 (Ty₁ σ u) Ω ∧ ContDiffOn ℝ 1 (Tt₁ σ u) Ω)
    (hreg2 : ∀ σ u, IsConstitutiveSolOn δ β n Ω σ u → ContDiffOn ℝ kσ σ Ω →
      ContDiffOn ℝ ku u Ω → ContDiffOn ℝ 1 (Ty₂ σ u) Ω ∧ ContDiffOn ℝ 1 (Tt₂ σ u) Ω) :
    IsConservationLawOn kσ ku δ β n Ω
      (fun σ u p ↦ Ty₁ σ u p + Ty₂ σ u p) (fun σ u p ↦ Tt₁ σ u p + Tt₂ σ u p) := by
  intro σ u hsol hσ hu p hp
  rcases hreg1 σ u hsol hσ hu with ⟨hy1, ht1⟩
  rcases hreg2 σ u hsol hσ hu with ⟨hy2, ht2⟩
  rw [hy1.partialFst_add hy2 hΩ hp, ht1.partialSnd_add ht2 hΩ hp]
  have e1 := h1 σ u hsol hσ hu p hp
  have e2 := h2 σ u hsol hσ hu p hp
  linarith

/-- Closure of `IsConservationLawOn` under constant scalar multiplication. -/
theorem IsConservationLawOn.const_mul {kσ ku : WithTop ℕ∞} {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    (c : ℝ) {Ty Tt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (h : IsConservationLawOn kσ ku δ β n Ω Ty Tt) :
    IsConservationLawOn kσ ku δ β n Ω
      (fun σ u p ↦ c * Ty σ u p) (fun σ u p ↦ c * Tt σ u p) := by
  intro σ u hsol hσ hu p hp
  have h1 : partialFst (fun q ↦ c * Ty σ u q) p = c * partialFst (Ty σ u) p := by
    simpa only [smul_eq_mul] using partialFst_const_smul c (Ty σ u) p
  have h2 : partialSnd (fun q ↦ c * Tt σ u q) p = c * partialSnd (Tt σ u) p := by
    simpa only [smul_eq_mul] using partialSnd_const_smul c (Tt σ u) p
  rw [h1, h2, ← mul_add, h σ u hsol hσ hu p hp, mul_zero]

/-- Off-shell multiplier identity `Λ₁ E¹ + Λ₂ E² = D_y T^y + D_t T^t` on `Ω`. -/
def IsMultiplierIdentityOn (kσ ku : WithTop ℕ∞) (δ β n : ℝ) (Ω : Set (ℝ × ℝ))
    (Λ₁ Λ₂ Ty Tt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) : Prop :=
  ∀ σ u, ContDiffOn ℝ kσ σ Ω → ContDiffOn ℝ ku u Ω → ∀ p ∈ Ω,
    Λ₁ σ u p * residualE1 δ σ u p + Λ₂ σ u p * residualE2 δ β n σ u p =
      partialFst (Ty σ u) p + partialSnd (Tt σ u) p

@[simp] theorem isMultiplierIdentityOn_iff {kσ ku : WithTop ℕ∞} {δ β n : ℝ}
    {Ω : Set (ℝ × ℝ)} {Λ₁ Λ₂ Ty Tt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} :
    IsMultiplierIdentityOn kσ ku δ β n Ω Λ₁ Λ₂ Ty Tt ↔
      ∀ σ u, ContDiffOn ℝ kσ σ Ω → ContDiffOn ℝ ku u Ω → ∀ p ∈ Ω,
        Λ₁ σ u p * residualE1 δ σ u p + Λ₂ σ u p * residualE2 δ β n σ u p =
          partialFst (Ty σ u) p + partialSnd (Tt σ u) p := by rfl

/-- Any off-shell multiplier identity restricts on solutions of `E¹ = 0, E² = 0` to a local
conservation law `D_y T^y + D_t T^t = 0`. -/
theorem IsMultiplierIdentityOn.isConservationLawOn {kσ ku : WithTop ℕ∞} {δ β n : ℝ}
    {Ω : Set (ℝ × ℝ)} {Λ₁ Λ₂ Ty Tt : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hmul : IsMultiplierIdentityOn kσ ku δ β n Ω Λ₁ Λ₂ Ty Tt) :
    IsConservationLawOn kσ ku δ β n Ω Ty Tt := by
  intro σ u hsol hσ hu p hp
  have he := (isConstitutiveSolOn_iff.mp hsol).2.2.2.2 p hp
  have hm := hmul σ u hσ hu p hp
  simp only [residualE1_apply, residualE2_apply] at hm
  rw [he.1, he.2, sub_self, sub_self, mul_zero, mul_zero, add_zero] at hm
  exact hm.symm

/-! ### 2. Conservation Laws 1--4 and Multipliers -/

private lemma partialFst_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (fun q ↦ c * F q) p = c * partialFst F p := by
  simpa only [smul_eq_mul] using partialFst_const_smul c F p

private lemma partialSnd_const_mul_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (fun q ↦ c * F q) p = c * partialSnd F p := by
  simpa only [smul_eq_mul] using partialSnd_const_smul c F p

private lemma contDiffOn_rpow_quad {β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ Ω) (hβ : 0 < β ∨ ∃ k : ℕ, n = k) :
    ContDiffOn ℝ 1 (fun q ↦ (β + σ q ^ 2) ^ n) Ω := by
  rcases hβ with hβ_pos | ⟨k, rfl⟩
  · exact (contDiffOn_const.add (hσ.pow 2)).rpow_const_of_ne fun q _ ↦ by positivity
  · simpa only [Real.rpow_natCast] using (contDiffOn_const.add (hσ.pow 2)).pow k

private lemma contDiffOn_rpow_quad_succ {β n : ℝ} {Ω : Set (ℝ × ℝ)} {σ : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ Ω) (hβ : 0 < β ∨ ∃ k : ℕ, n = k) :
    ContDiffOn ℝ 1 (fun q ↦ (β + σ q ^ 2) ^ (n + 1)) Ω := by
  rcases hβ with hβ_pos | ⟨k, rfl⟩
  · exact (contDiffOn_const.add (hσ.pow 2)).rpow_const_of_ne fun q _ ↦ by positivity
  · have heq : (fun q ↦ (β + σ q ^ 2) ^ ((k : ℝ) + 1)) =
        fun q ↦ (β + σ q ^ 2) ^ (k + 1) := by
      ext q; rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
    rw [heq]; exact (contDiffOn_const.add (hσ.pow 2)).pow (k + 1)

private lemma deriv_rpow_quad {β n s f' : ℝ} {f : ℝ → ℝ}
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) (hf : HasDerivAt f f' s) :
    deriv (fun x ↦ (β + f x ^ 2) ^ (n + 1)) s =
      2 * (n + 1) * f s * (β + f s ^ 2) ^ n * f' := by
  have hbase : HasDerivAt (fun x ↦ β + f x ^ 2) (2 * f s * f') s := by
    simpa [mul_assoc] using ((hf.pow 2).const_add β)
  rcases hβ with hβ_pos | ⟨k, rfl⟩
  · have hpow := (Real.hasDerivAt_rpow_const (x := β + f s ^ 2) (p := n + 1)
      (Or.inl (by positivity))).comp s hbase
    dsimp only [Function.comp_def] at hpow
    rw [hpow.deriv, show n + 1 - 1 = n by ring]; ring
  · have hfun : (fun x ↦ (β + f x ^ 2) ^ ((k : ℝ) + 1)) =
        fun x ↦ (β + f x ^ 2) ^ (k + 1) := by
      ext x; rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
    have hpow := (hasDerivAt_pow (k + 1) (β + f s ^ 2)).comp s hbase
    dsimp only [Function.comp_def] at hpow
    rw [hfun, hpow.deriv, Nat.add_sub_cancel, ← Real.rpow_natCast]; push_cast; ring

/-- Conserved density `T^y = σ` of Conservation Law 1. -/
def consLaw1Density (σ _u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := σ p
theorem consLaw1Density_def (σ u : ℝ × ℝ → ℝ) :
    consLaw1Density σ u = fun p ↦ σ p := by rfl
@[simp] theorem consLaw1Density_apply (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw1Density σ u p = σ p := by rfl

/-- Conserved flux `T^t = -δ u_t` of Conservation Law 1. -/
noncomputable def consLaw1Flux (δ : ℝ) (_σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -δ * partialSnd u p
theorem consLaw1Flux_def (δ : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw1Flux δ σ u = fun p ↦ -δ * partialSnd u p := by rfl
@[simp] theorem consLaw1Flux_apply (δ : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw1Flux δ σ u p = -δ * partialSnd u p := by rfl

/-- Off-shell multiplier identity `(1) E¹ + (0) E² = D_y σ + D_t (-δ u_t)` for
Conservation Law 1. -/
theorem consLaw1_multiplierIdentityOn (δ β n : ℝ) (Ω : Set (ℝ × ℝ)) :
    IsMultiplierIdentityOn 1 2 δ β n Ω
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 0) consLaw1Density (consLaw1Flux δ) := by
  intro σ u _ _ p _
  rw [consLaw1Density_def, consLaw1Flux_def, partialSnd_const_mul_eq]
  simp only [residualE1_apply, one_mul, zero_mul, add_zero]; ring

/-- Conservation Law 1: `D_y σ + D_t (-δ u_t) = 0` on `C¹ × C²` solutions. -/
theorem consLaw1_isConservationLawOn (δ β n : ℝ) (Ω : Set (ℝ × ℝ)) :
    IsConservationLawOn 1 2 δ β n Ω consLaw1Density (consLaw1Flux δ) :=
  (consLaw1_multiplierIdentityOn δ β n Ω).isConservationLawOn

/-- Conserved density `T^y = t σ` of Conservation Law 2. -/
def consLaw2Density (σ _u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := p.2 * σ p
theorem consLaw2Density_def (σ u : ℝ × ℝ → ℝ) :
    consLaw2Density σ u = fun p ↦ p.2 * σ p := by rfl
@[simp] theorem consLaw2Density_apply (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw2Density σ u p = p.2 * σ p := by rfl

/-- Conserved flux `T^t = δ (u - t u_t)` of Conservation Law 2. -/
noncomputable def consLaw2Flux (δ : ℝ) (_σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  δ * (u p - p.2 * partialSnd u p)
theorem consLaw2Flux_def (δ : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw2Flux δ σ u = fun p ↦ δ * (u p - p.2 * partialSnd u p) := by rfl
@[simp] theorem consLaw2Flux_apply (δ : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw2Flux δ σ u p = δ * (u p - p.2 * partialSnd u p) := by rfl

/-- Off-shell multiplier identity `t E¹ + 0 · E² = D_y (t σ) + D_t (δ (u - t u_t))` on open `Ω`. -/
theorem consLaw2_multiplierIdentityOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsMultiplierIdentityOn 1 2 δ β n Ω
      (fun _ _ p ↦ p.2) (fun _ _ _ ↦ 0) consLaw2Density (consLaw2Flux δ) := by
  intro σ u hσ hu p hp
  have hy : partialFst (consLaw2Density σ u) p = p.2 * partialFst σ p := by
    rw [consLaw2Density_def]; simpa [partialFst_snd] using contDiffOn_snd.partialFst_mul hσ hΩ hp
  have ht : partialSnd (consLaw2Flux δ σ u) p = -δ * p.2 * partialSnd (partialSnd u) p := by
    rw [consLaw2Flux_def, partialSnd_const_mul_eq]
    have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
    have hut : ContDiffOn ℝ 1 (partialSnd u) Ω := hu.partialSnd hΩ
    rw [hu1.partialSnd_sub (contDiffOn_snd.mul hut) hΩ hp, contDiffOn_snd.partialSnd_mul hut hΩ hp]
    simp only [partialSnd_snd]; ring
  rw [hy, ht]; simp only [residualE1_apply, zero_mul, add_zero]; ring

/-- Conservation Law 2: `D_y (t σ) + D_t (δ (u - t u_t)) = 0` on `C¹ × C²` solutions on open `Ω`. -/
theorem consLaw2_isConservationLawOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) :
    IsConservationLawOn 1 2 δ β n Ω consLaw2Density (consLaw2Flux δ) :=
  (consLaw2_multiplierIdentityOn hΩ).isConservationLawOn

/-- Conserved density `T^y = u σ_t` of Conservation Law 3. -/
noncomputable def consLaw3Density (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  u p * partialSnd σ p
theorem consLaw3Density_def (σ u : ℝ × ℝ → ℝ) :
    consLaw3Density σ u = fun p ↦ u p * partialSnd σ p := by rfl
@[simp] theorem consLaw3Density_apply (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw3Density σ u p = u p * partialSnd σ p := by rfl

/-- Conserved flux `T^t = -(1 / (2(n+1)δ)) ((β + σ²)^(n+1) - (n+1) δ² (u_t² - 2 u u_{tt}))` of
Conservation Law 3. -/
noncomputable def consLaw3Flux (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / (2 * (n + 1) * δ)) *
    ((β + σ p ^ 2) ^ (n + 1) -
      (n + 1) * δ ^ 2 * (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p))
theorem consLaw3Flux_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw3Flux δ β n σ u = fun p ↦ -(1 / (2 * (n + 1) * δ)) *
      ((β + σ p ^ 2) ^ (n + 1) -
        (n + 1) * δ ^ 2 * (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)) := by rfl
@[simp] theorem consLaw3Flux_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw3Flux δ β n σ u p = -(1 / (2 * (n + 1) * δ)) *
      ((β + σ p ^ 2) ^ (n + 1) -
        (n + 1) * δ ^ 2 * (partialSnd u p ^ 2 - 2 * u p * partialSnd (partialSnd u) p)) := by rfl

/-- Off-shell flux `T^t_3 - u E¹` matching the exact multiplier identity `-u_t E¹ + σ_t E²`. -/
noncomputable def consLaw3OffShellFlux (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / (2 * (n + 1) * δ)) * (β + σ p ^ 2) ^ (n + 1) +
    (δ / 2) * partialSnd u p ^ 2 - u p * partialFst σ p
theorem consLaw3OffShellFlux_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw3OffShellFlux δ β n σ u = fun p ↦ -(1 / (2 * (n + 1) * δ)) * (β + σ p ^ 2) ^ (n + 1) +
      (δ / 2) * partialSnd u p ^ 2 - u p * partialFst σ p := by rfl
@[simp] theorem consLaw3OffShellFlux_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw3OffShellFlux δ β n σ u p = -(1 / (2 * (n + 1) * δ)) * (β + σ p ^ 2) ^ (n + 1) +
      (δ / 2) * partialSnd u p ^ 2 - u p * partialFst σ p := by rfl

/-- Decomposition of `consLaw3OffShellFlux` into the on-shell flux `consLaw3Flux` minus `u E¹`. -/
theorem consLaw3OffShellFlux_eq_sub {δ β n : ℝ} (hδ : δ ≠ 0) (hn : n + 1 ≠ 0)
    (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw3OffShellFlux δ β n σ u p = consLaw3Flux δ β n σ u p - u p * residualE1 δ σ u p := by
  simp only [consLaw3OffShellFlux_apply, consLaw3Flux_apply, residualE1_apply]
  field_simp [hδ, hn]; ring

/-- Off-shell multiplier identity `-u_t E¹ + σ_t E² = D_y (u σ_t) + D_t (consLaw3OffShellFlux)` on
open `Ω` (`δ ≠ 0`, `n + 1 ≠ 0`, `0 < β` or `n ∈ ℕ`). -/
theorem consLaw3_multiplierIdentityOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hδ : δ ≠ 0) (hn : n + 1 ≠ 0) (hβ : 0 < β ∨ ∃ k : ℕ, n = k) :
    IsMultiplierIdentityOn 2 2 δ β n Ω
      (fun _ u p ↦ -partialSnd u p) (fun σ _ p ↦ partialSnd σ p)
      consLaw3Density (consLaw3OffShellFlux δ β n) := by
  intro σ u hσ hu p hp
  have hσ1 : ContDiffOn ℝ 1 σ Ω := hσ.of_le (by norm_num)
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hσt := hσ.partialSnd (n := 1) hΩ
  have hσy := hσ.partialFst (n := 1) hΩ
  have hut := hu.partialSnd (n := 1) hΩ
  have hTy : partialFst (consLaw3Density σ u) p =
      partialFst u p * partialSnd σ p + u p * partialFst (partialSnd σ) p := by
    rw [consLaw3Density_def]; exact hu1.partialFst_mul hσt hΩ hp
  have hpm_cd := contDiffOn_const (c := -(1 / (2 * (n + 1) * δ))).mul
    (contDiffOn_rpow_quad_succ hσ1 hβ)
  have hut2_cd := contDiffOn_const (c := δ / 2).mul (hut.pow 2)
  have hTt : partialSnd (consLaw3OffShellFlux δ β n σ u) p =
      -(1 / δ) * σ p * (β + σ p ^ 2) ^ n * partialSnd σ p +
        δ * partialSnd u p * partialSnd (partialSnd u) p -
        (partialSnd u p * partialFst σ p + u p * partialSnd (partialFst σ) p) := by
    rw [consLaw3OffShellFlux_def, (hpm_cd.add hut2_cd).partialSnd_sub (hu1.mul hσy) hΩ hp,
      hpm_cd.partialSnd_add hut2_cd hΩ hp]
    have h1 : partialSnd (fun q ↦ -(1 / (2 * (n + 1) * δ)) * (β + σ q ^ 2) ^ (n + 1)) p =
        -(1 / δ) * σ p * (β + σ p ^ 2) ^ n * partialSnd σ p := by
      rw [partialSnd_const_mul_eq, partialSnd_def,
        deriv_rpow_quad hβ (hσ1.differentiableAt_snd hΩ le_rfl hp).hasDerivAt]
      simp only [← partialSnd_def]; field_simp [hδ, hn]
    have h2 : partialSnd (fun q ↦ (δ / 2) * partialSnd u q ^ 2) p =
        δ * partialSnd u p * partialSnd (partialSnd u) p := by
      rw [partialSnd_const_mul_eq, partialSnd_pow 2 (hut.differentiableAt_snd hΩ le_rfl hp)]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rw [h1, h2, hu1.partialSnd_mul hσy hΩ hp]
  rw [hTy, hTt, partialFst_partialSnd_eq_partialSnd_partialFst hΩ hσ hp]
  simp only [residualE1_apply, residualE2_apply]; ring

/-- Conservation Law 3 on `C² × C³` solutions (`δ ≠ 0`, `n + 1 ≠ 0`, `0 < β` or `n ∈ ℕ`). -/
theorem consLaw3_isConservationLawOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hδ : δ ≠ 0) (hn : n + 1 ≠ 0) (hβ : 0 < β ∨ ∃ k : ℕ, n = k) :
    IsConservationLawOn 2 3 δ β n Ω consLaw3Density (consLaw3Flux δ β n) := by
  intro σ u hsol hσ hu p hp
  have hmul := consLaw3_multiplierIdentityOn hΩ hδ hn hβ σ u hσ (hu.of_le (by norm_num)) p hp
  have he := (isConstitutiveSolOn_iff.mp hsol).2.2.2.2 p hp
  simp only [residualE1_apply, residualE2_apply] at hmul
  rw [he.1, he.2, sub_self, sub_self, mul_zero, mul_zero, add_zero] at hmul
  have heq : Set.EqOn (consLaw3OffShellFlux δ β n σ u) (consLaw3Flux δ β n σ u) Ω := by
    intro q hq
    have hq1 := ((isConstitutiveSolOn_iff.mp hsol).2.2.2.2 q hq).1
    rw [consLaw3OffShellFlux_eq_sub hδ hn, residualE1_apply, hq1, sub_self, mul_zero, sub_zero]
  rw [← partialSnd_congrOn hΩ hp heq]; exact hmul.symm

/-- Conserved density `T^y = (β + σ²)^(n+1) - β^(n+1) + (n+1) δ² u_t²` of Conservation Law 4. -/
noncomputable def consLaw4Density (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (β + σ p ^ 2) ^ (n + 1) - β ^ (n + 1) + (n + 1) * δ ^ 2 * partialSnd u p ^ 2
theorem consLaw4Density_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw4Density δ β n σ u = fun p ↦
      (β + σ p ^ 2) ^ (n + 1) - β ^ (n + 1) + (n + 1) * δ ^ 2 * partialSnd u p ^ 2 := by rfl
@[simp] theorem consLaw4Density_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw4Density δ β n σ u p =
      (β + σ p ^ 2) ^ (n + 1) - β ^ (n + 1) + (n + 1) * δ ^ 2 * partialSnd u p ^ 2 := by rfl

/-- Conserved flux `T^t = -2(n+1) δ σ (β + σ²)^n u_t` of Conservation Law 4. -/
noncomputable def consLaw4Flux (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -2 * (n + 1) * δ * σ p * (β + σ p ^ 2) ^ n * partialSnd u p
theorem consLaw4Flux_def (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) :
    consLaw4Flux δ β n σ u = fun p ↦
      -2 * (n + 1) * δ * σ p * (β + σ p ^ 2) ^ n * partialSnd u p := by rfl
@[simp] theorem consLaw4Flux_apply (δ β n : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw4Flux δ β n σ u p =
      -2 * (n + 1) * δ * σ p * (β + σ p ^ 2) ^ n * partialSnd u p := by rfl

/-- Conservation Law 4 on `C¹ × C²` solutions (`0 < β` or `n ∈ ℕ`). -/
theorem consLaw4_isConservationLawOn {δ β n : ℝ} {Ω : Set (ℝ × ℝ)}
    (hβ : 0 < β ∨ ∃ k : ℕ, n = k) :
    IsConservationLawOn 1 2 δ β n Ω (consLaw4Density δ β n) (consLaw4Flux δ β n) := by
  intro σ u hsol _ _ p hp
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, hδ, hσ, hu, heq⟩
  have hut := hu.partialSnd (n := 1) hΩ
  let F : ℝ × ℝ → ℝ := fun q ↦ σ q * (β + σ q ^ 2) ^ n
  have hF_cd : ContDiffOn ℝ 1 F Ω := hσ.mul (contDiffOn_rpow_quad hσ hβ)
  have hpow_cd := contDiffOn_rpow_quad_succ hσ hβ
  have hut2_cd := contDiffOn_const (c := (n + 1) * δ ^ 2).mul (hut.pow 2)
  have hTy : partialFst (consLaw4Density δ β n σ u) p =
      2 * (n + 1) * F p * partialFst σ p +
        2 * (n + 1) * δ ^ 2 * partialSnd u p * partialFst (partialSnd u) p := by
    rw [consLaw4Density_def, (hpow_cd.sub contDiffOn_const).partialFst_add hut2_cd hΩ hp,
      hpow_cd.partialFst_sub contDiffOn_const hΩ hp, partialFst_const, sub_zero,
      partialFst_def, deriv_rpow_quad hβ (hσ.differentiableAt_fst hΩ le_rfl hp).hasDerivAt,
      partialFst_const_mul_eq, partialFst_pow 2 (hut.differentiableAt_fst hΩ le_rfl hp)]
    dsimp only [F]; simp only [← partialFst_def, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have he2_mul : Set.EqOn (fun q ↦ δ * partialFst u q) F Ω := by
    intro q hq; dsimp only [F]; rw [(heq q hq).2]; field_simp [hδ]
  have hF_snd : δ * partialSnd (partialFst u) p = partialSnd F p := by
    rw [← partialSnd_const_mul_eq, partialSnd_congrOn hΩ hp he2_mul]
  have hTt_eq : consLaw4Flux δ β n σ u =
      fun q ↦ (-2 * (n + 1) * δ) * (F q * partialSnd u q) := by
    ext q; simp only [consLaw4Flux_apply, F]; ring
  have hTt : partialSnd (consLaw4Flux δ β n σ u) p =
      -2 * (n + 1) * δ * (partialSnd F p * partialSnd u p + F p * partialSnd (partialSnd u) p) := by
    rw [hTt_eq, partialSnd_const_mul_eq, hF_cd.partialSnd_mul hut hΩ hp]
  rw [hTy, hTt, partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu hp, (heq p hp).1]
  linear_combination 2 * (n + 1) * δ * partialSnd u p * hF_snd

/-- Polynomial expansion of Conservation Law 4 density for `n = 1`. -/
theorem consLaw4Density_n1_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw4Density δ β 1 σ u p =
      2 * β * σ p ^ 2 + σ p ^ 4 + 2 * δ ^ 2 * partialSnd u p ^ 2 := by
  have h2 : (1 : ℝ) + 1 = (2 : ℕ) := by norm_num
  rw [consLaw4Density_apply, h2, Real.rpow_natCast, Real.rpow_natCast]; ring

/-- Polynomial expansion of Conservation Law 4 flux for `n = 1`. -/
theorem consLaw4Flux_n1_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw4Flux δ β 1 σ u p = -4 * δ * σ p * (β + σ p ^ 2) * partialSnd u p := by
  rw [consLaw4Flux_apply, Real.rpow_one]; ring

/-- Polynomial expansion of Conservation Law 4 density for `n = 2`. -/
theorem consLaw4Density_n2_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw4Density δ β 2 σ u p =
      3 * β ^ 2 * σ p ^ 2 + 3 * β * σ p ^ 4 + σ p ^ 6 + 3 * δ ^ 2 * partialSnd u p ^ 2 := by
  have h3 : (2 : ℝ) + 1 = (3 : ℕ) := by norm_num
  rw [consLaw4Density_apply, h3, Real.rpow_natCast, Real.rpow_natCast]; ring

/-- Polynomial expansion of Conservation Law 4 flux for `n = 2`. -/
theorem consLaw4Flux_n2_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw4Flux δ β 2 σ u p = -6 * δ * σ p * (β + σ p ^ 2) ^ 2 * partialSnd u p := by
  have h2 : (2 : ℝ) = (2 : ℕ) := by norm_num
  rw [consLaw4Flux_apply, h2, Real.rpow_natCast]; ring

/-- Polynomial expansion of Conservation Law 4 density for `n = 3`. -/
theorem consLaw4Density_n3_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw4Density δ β 3 σ u p =
      4 * β ^ 3 * σ p ^ 2 + 6 * β ^ 2 * σ p ^ 4 + 4 * β * σ p ^ 6 + σ p ^ 8 +
        4 * δ ^ 2 * partialSnd u p ^ 2 := by
  have h4 : (3 : ℝ) + 1 = (4 : ℕ) := by norm_num
  rw [consLaw4Density_apply, h4, Real.rpow_natCast, Real.rpow_natCast]; ring

/-- Polynomial expansion of Conservation Law 4 flux for `n = 3`. -/
theorem consLaw4Flux_n3_eq (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    consLaw4Flux δ β 3 σ u p = -8 * δ * σ p * (β + σ p ^ 2) ^ 3 * partialSnd u p := by
  have h3 : (3 : ℝ) = (3 : ℕ) := by norm_num
  rw [consLaw4Flux_apply, h3, Real.rpow_natCast]; ring

/-- Specialization of Conservation Law 4 to natural-number exponents `n = k` (arbitrary `β : ℝ`). -/
theorem consLaw4_nat_isConservationLawOn (δ β : ℝ) (k : ℕ) (Ω : Set (ℝ × ℝ)) :
    IsConservationLawOn 1 2 δ β (k : ℝ) Ω (consLaw4Density δ β k) (consLaw4Flux δ β k) :=
  consLaw4_isConservationLawOn (Or.inr ⟨k, rfl⟩)

/-- Fractional-exponent specialization `n = 1 / 2` of Conservation Law 4 (`0 < β`). -/
theorem consLaw4_half_isConservationLawOn {δ β : ℝ} (hβ : 0 < β) (Ω : Set (ℝ × ℝ)) :
    IsConservationLawOn 1 2 δ β (1 / 2) Ω
      (consLaw4Density δ β (1 / 2)) (consLaw4Flux δ β (1 / 2)) :=
  consLaw4_isConservationLawOn (Or.inl hβ)

/-- Fractional-exponent specialization `n = 1 / 3` of Conservation Law 4 (`0 < β`). -/
theorem consLaw4_third_isConservationLawOn {δ β : ℝ} (hβ : 0 < β) (Ω : Set (ℝ × ℝ)) :
    IsConservationLawOn 1 2 δ β (1 / 3) Ω
      (consLaw4Density δ β (1 / 3)) (consLaw4Flux δ β (1 / 3)) :=
  consLaw4_isConservationLawOn (Or.inl hβ)

/-- Explicit witness evaluating Conservation Law 4 at fractional exponent `n = 1 / 2` on
`linearStressSol`. -/
theorem consLaw4_half_linearStress_witness {δ β C₇ C₈ : ℝ} (hδ : δ ≠ 0) (hβ : 0 < β)
    (p : ℝ × ℝ) :
    let σ : ℝ × ℝ → ℝ := fun q ↦ δ * q.1 + C₇
    let u : ℝ × ℝ → ℝ := fun q ↦ q.2 ^ 2 / 2 +
      (1 / (2 * δ ^ 2 * ((1 / 2 : ℝ) + 1))) * (β + (δ * q.1 + C₇) ^ 2) ^ ((1 / 2 : ℝ) + 1) + C₈
    partialFst (consLaw4Density δ β (1 / 2) σ u) p +
      partialSnd (consLaw4Flux δ β (1 / 2) σ u) p = 0 := by
  dsimp only
  have hsol := linearStressSol_isConstitutiveSolOn (n := (1 / 2 : ℝ)) (C₇ := C₇) (C₈ := C₈)
    hδ hβ (by norm_num)
  have hs := isConstitutiveSolOn_iff.mp hsol
  exact consLaw4_half_isConservationLawOn hβ Set.univ _ _ hsol hs.2.2.1 hs.2.2.2.1 p trivial

/-! ### 3. Weight and Rank Consistency -/

/-- Uniform-in-rank condition for `D_y T^y + D_t T^t = 0`. -/
def IsConservationLawRankUniform (n wDy wDt wSigma wU wBeta rankTy rankTt rankCL : ℝ) : Prop :=
  IsUniformInRankWeights n wDy wDt wSigma wU wBeta ∧
    rankTt = rankTy + (wDy - wDt) ∧ rankCL = wDy + rankTy

/-- Equivalence characterizing minimal-integer rank uniformity of a density-flux pair. -/
theorem rank_flux_conslaw_minimal_iff {n rankTy rankTt rankCL : ℝ} :
    IsConservationLawRankUniform n (n + 1) 1 1 n 2 rankTy rankTt rankCL ↔
      rankTt = n + rankTy ∧ rankCL = n + 1 + rankTy ∧ rankCL = 1 + rankTt := by
  simp only [IsConservationLawRankUniform]
  have hw := isUniformInRankWeights_minimal_int n
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, -⟩; exact ⟨hw, by linarith, by linarith⟩

/-- Rank uniformity of Conservation Laws 1 through 4 under the minimal integer weight system. -/
theorem conslaws1_to_4_rankUniform (n : ℝ) :
    IsConservationLawRankUniform n (n + 1) 1 1 n 2 1 (n + 1) (n + 2) ∧
      IsConservationLawRankUniform n (n + 1) 1 1 n 2 0 n (n + 1) ∧
      IsConservationLawRankUniform n (n + 1) 1 1 n 2 (n + 2) (2 * n + 2) (2 * n + 3) ∧
      IsConservationLawRankUniform n (n + 1) 1 1 n 2 (2 * n + 2) (3 * n + 2) (3 * n + 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [rank_flux_conslaw_minimal_iff]; exact ⟨by ring, by ring, by ring⟩

/-- Weight table of candidate monomials for the parameterized weight system
`W(σ) = r`, `W(u) = s`, `W(β) = 2r`, `W(D_t) = 2r - s`, isolating the four rank-`4r` monomials. -/
theorem rank4_candidate_monomials_weights (r s : ℝ) :
    let wSig := r; let wU := s; let wBeta := 2 * r; let wDt := 2 * r - s
    (wBeta + 2 * wSig = 4 * r ∧ 4 * wSig = 4 * r ∧
      wSig + wU + (wSig + wDt) = 4 * r ∧ 2 * (wU + wDt) = 4 * r) ∧
    (wBeta + wSig + wU = 3 * r + s ∧ 3 * wSig + wU = 3 * r + s ∧
      2 * wU + (wSig + wDt) = 3 * r + s) ∧
    (wBeta + 2 * wU = 2 * r + 2 * s ∧ 2 * wSig + 2 * wU = 2 * r + 2 * s) ∧
    wSig + 3 * wU = r + 3 * s ∧ 4 * wU = 4 * s ∧
    2 * (wSig + wDt) = 6 * r - 2 * s ∧ (wSig + wDt) + (wU + wDt) = 5 * r - s := by
  refine ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩,
    ⟨by ring, by ring⟩, by ring, by ring, by ring, by ring⟩

/-! ### 4. Section 6.3: 1D `t`-Jet Calculus, Euler Operators, and Homotopy Operator -/

/-- Third-order 1D `t`-jet coordinates `(σ, u, σ_t, u_t, σ_{tt}, u_{tt}, σ_{ttt}, u_{ttt})`. -/
@[ext]
structure TJet3 where
  /-- Zeroth-order `t`-jet coordinate `σ`. -/
  σ : ℝ
  /-- Zeroth-order `t`-jet coordinate `u`. -/
  u : ℝ
  /-- First-order `t`-jet coordinate `σ_t`. -/
  σ₁ : ℝ
  /-- First-order `t`-jet coordinate `u_t`. -/
  u₁ : ℝ
  /-- Second-order `t`-jet coordinate `σ_{tt}`. -/
  σ₂ : ℝ
  /-- Second-order `t`-jet coordinate `u_{tt}`. -/
  u₂ : ℝ
  /-- Third-order `t`-jet coordinate `σ_{ttt}`. -/
  σ₃ : ℝ
  /-- Third-order `t`-jet coordinate `u_{ttt}`. -/
  u₃ : ℝ

/-- Componentwise scalar multiplication `λ • j` on `TJet3` for the homotopy operator. -/
instance instSMulRealTJet3 : SMul ℝ TJet3 where
  smul a j :=
    ⟨a * j.σ, a * j.u, a * j.σ₁, a * j.u₁, a * j.σ₂, a * j.u₂, a * j.σ₃, a * j.u₃⟩

/-- Read the `k`-th `t`-derivative coordinate `σ_{kt}` (`0 ≤ k ≤ 3`) of `j : TJet3`. -/
def TJet3.sigmaAt (j : TJet3) : Fin 4 → ℝ
  | 0 => j.σ | 1 => j.σ₁ | 2 => j.σ₂ | 3 => j.σ₃

/-- Read the `k`-th `t`-derivative coordinate `u_{kt}` (`0 ≤ k ≤ 3`) of `j : TJet3`. -/
def TJet3.uAt (j : TJet3) : Fin 4 → ℝ
  | 0 => j.u | 1 => j.u₁ | 2 => j.u₂ | 3 => j.u₃

/-- Update the `k`-th `t`-derivative coordinate `σ_{kt}` of `j : TJet3` to `x`. -/
def TJet3.withSigmaAt (j : TJet3) (k : Fin 4) (x : ℝ) : TJet3 :=
  match k with
  | 0 => { j with σ := x } | 1 => { j with σ₁ := x }
  | 2 => { j with σ₂ := x } | 3 => { j with σ₃ := x }

/-- Update the `k`-th `t`-derivative coordinate `u_{kt}` of `j : TJet3` to `x`. -/
def TJet3.withUAt (j : TJet3) (k : Fin 4) (x : ℝ) : TJet3 :=
  match k with
  | 0 => { j with u := x } | 1 => { j with u₁ := x }
  | 2 => { j with u₂ := x } | 3 => { j with u₃ := x }

@[simp] theorem sigmaAt_zero (j : TJet3) : j.sigmaAt 0 = j.σ := by rfl
@[simp] theorem sigmaAt_one (j : TJet3) : j.sigmaAt 1 = j.σ₁ := by rfl
@[simp] theorem sigmaAt_two (j : TJet3) : j.sigmaAt 2 = j.σ₂ := by rfl
@[simp] theorem sigmaAt_three (j : TJet3) : j.sigmaAt 3 = j.σ₃ := by rfl
@[simp] theorem uAt_zero (j : TJet3) : j.uAt 0 = j.u := by rfl
@[simp] theorem uAt_one (j : TJet3) : j.uAt 1 = j.u₁ := by rfl
@[simp] theorem uAt_two (j : TJet3) : j.uAt 2 = j.u₂ := by rfl
@[simp] theorem uAt_three (j : TJet3) : j.uAt 3 = j.u₃ := by rfl
@[simp] theorem withSigmaAt_zero (j : TJet3) (x : ℝ) :
    j.withSigmaAt 0 x = { j with σ := x } := by rfl
@[simp] theorem withSigmaAt_one (j : TJet3) (x : ℝ) :
    j.withSigmaAt 1 x = { j with σ₁ := x } := by rfl
@[simp] theorem withSigmaAt_two (j : TJet3) (x : ℝ) :
    j.withSigmaAt 2 x = { j with σ₂ := x } := by rfl
@[simp] theorem withSigmaAt_three (j : TJet3) (x : ℝ) :
    j.withSigmaAt 3 x = { j with σ₃ := x } := by rfl
@[simp] theorem withUAt_zero (j : TJet3) (x : ℝ) : j.withUAt 0 x = { j with u := x } := by rfl
@[simp] theorem withUAt_one (j : TJet3) (x : ℝ) : j.withUAt 1 x = { j with u₁ := x } := by rfl
@[simp] theorem withUAt_two (j : TJet3) (x : ℝ) : j.withUAt 2 x = { j with u₂ := x } := by rfl
@[simp] theorem withUAt_three (j : TJet3) (x : ℝ) : j.withUAt 3 x = { j with u₃ := x } := by rfl

@[simp] theorem smul_tjet3_σ (a : ℝ) (j : TJet3) : (a • j).σ = a * j.σ := by rfl
@[simp] theorem smul_tjet3_u (a : ℝ) (j : TJet3) : (a • j).u = a * j.u := by rfl
@[simp] theorem smul_tjet3_σ₁ (a : ℝ) (j : TJet3) : (a • j).σ₁ = a * j.σ₁ := by rfl
@[simp] theorem smul_tjet3_u₁ (a : ℝ) (j : TJet3) : (a • j).u₁ = a * j.u₁ := by rfl
@[simp] theorem smul_tjet3_σ₂ (a : ℝ) (j : TJet3) : (a • j).σ₂ = a * j.σ₂ := by rfl
@[simp] theorem smul_tjet3_u₂ (a : ℝ) (j : TJet3) : (a • j).u₂ = a * j.u₂ := by rfl
@[simp] theorem smul_tjet3_σ₃ (a : ℝ) (j : TJet3) : (a • j).σ₃ = a * j.σ₃ := by rfl
@[simp] theorem smul_tjet3_u₃ (a : ℝ) (j : TJet3) : (a • j).u₃ = a * j.u₃ := by rfl

/-- Third-order `t`-jet extension of planar fields `(σ, u)` at `p = (y, t)`. -/
noncomputable def tjet3Of (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : TJet3 :=
  ⟨σ p, u p, partialSnd σ p, partialSnd u p,
    partialSnd (partialSnd σ) p, partialSnd (partialSnd u) p,
    partialSnd (partialSnd (partialSnd σ)) p, partialSnd (partialSnd (partialSnd u)) p⟩

@[simp] theorem tjet3Of_σ (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (tjet3Of σ u p).σ = σ p := by rfl
@[simp] theorem tjet3Of_u (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (tjet3Of σ u p).u = u p := by rfl
@[simp] theorem tjet3Of_σ₁ (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (tjet3Of σ u p).σ₁ = partialSnd σ p := by rfl
@[simp] theorem tjet3Of_u₁ (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (tjet3Of σ u p).u₁ = partialSnd u p := by rfl
@[simp] theorem tjet3Of_σ₂ (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (tjet3Of σ u p).σ₂ = partialSnd (partialSnd σ) p := by rfl
@[simp] theorem tjet3Of_u₂ (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (tjet3Of σ u p).u₂ = partialSnd (partialSnd u) p := by rfl
@[simp] theorem tjet3Of_σ₃ (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (tjet3Of σ u p).σ₃ = partialSnd (partialSnd (partialSnd σ)) p := by rfl
@[simp] theorem tjet3Of_u₃ (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (tjet3Of σ u p).u₃ = partialSnd (partialSnd (partialSnd u)) p := by rfl

/-- Partial derivative `∂F / ∂σ_{kt}` of a `t`-jet function `F : TJet3 → ℝ`. -/
noncomputable def jetPartialSigma (k : Fin 4) (F : TJet3 → ℝ) (j : TJet3) : ℝ :=
  deriv (fun x ↦ F (j.withSigmaAt k x)) (j.sigmaAt k)
theorem jetPartialSigma_def (k : Fin 4) (F : TJet3 → ℝ) (j : TJet3) :
    jetPartialSigma k F j = deriv (fun x ↦ F (j.withSigmaAt k x)) (j.sigmaAt k) := by rfl

/-- Partial derivative `∂F / ∂u_{kt}` of a `t`-jet function `F : TJet3 → ℝ`. -/
noncomputable def jetPartialU (k : Fin 4) (F : TJet3 → ℝ) (j : TJet3) : ℝ :=
  deriv (fun x ↦ F (j.withUAt k x)) (j.uAt k)
theorem jetPartialU_def (k : Fin 4) (F : TJet3 → ℝ) (j : TJet3) :
    jetPartialU k F j = deriv (fun x ↦ F (j.withUAt k x)) (j.uAt k) := by rfl

/-- Formal total `t`-derivative `D_t F` on `TJet3` for jet functions of order `≤ 2`. -/
noncomputable def jetDt (F : TJet3 → ℝ) (j : TJet3) : ℝ :=
  ∑ i : Fin 3, (j.sigmaAt i.succ * jetPartialSigma i.castSucc F j +
    j.uAt i.succ * jetPartialU i.castSucc F j)

/-- Explicit 6-term expansion of `jetDt F j`. -/
theorem jetDt_eq (F : TJet3 → ℝ) (j : TJet3) :
    jetDt F j = j.σ₁ * jetPartialSigma 0 F j + j.u₁ * jetPartialU 0 F j +
      j.σ₂ * jetPartialSigma 1 F j + j.u₂ * jetPartialU 1 F j +
      j.σ₃ * jetPartialSigma 2 F j + j.u₃ * jetPartialU 2 F j := by
  rw [jetDt, Fin.sum_univ_three]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = 3 by decide, Fin.castSucc_zero, Fin.castSucc_one,
    show Fin.castSucc (2 : Fin 3) = 2 by decide, sigmaAt_one, sigmaAt_two, sigmaAt_three,
    uAt_one, uAt_two, uAt_three]; ring

/-- Iterated signed total `t`-derivative `(-D_t)^k F` on `TJet3`. -/
noncomputable def iterNegDt : ℕ → (TJet3 → ℝ) → TJet3 → ℝ
  | 0, F => F
  | k + 1, F => fun j ↦ -jetDt (iterNegDt k F) j
@[simp] theorem iterNegDt_zero (F : TJet3 → ℝ) : iterNegDt 0 F = F := by rfl
@[simp] theorem iterNegDt_succ (k : ℕ) (F : TJet3 → ℝ) (j : TJet3) :
    iterNegDt (k + 1) F j = -jetDt (iterNegDt k F) j := by rfl

/-- Variational Euler operator `ℰ_{σ(t)} P = ∑_{k=0}^K (-D_t)^k (∂P / ∂σ_{kt})`. -/
noncomputable def eulerOpSigma (K : Fin 4) (P : TJet3 → ℝ) (j : TJet3) : ℝ :=
  ∑ k : Fin 4, if k ≤ K then iterNegDt k.1 (jetPartialSigma k P) j else 0
theorem eulerOpSigma_def (K : Fin 4) (P : TJet3 → ℝ) (j : TJet3) :
    eulerOpSigma K P j =
      ∑ k : Fin 4, if k ≤ K then iterNegDt k.1 (jetPartialSigma k P) j else 0 := by rfl

/-- Variational Euler operator `ℰ_{u(t)} P = ∑_{k=0}^K (-D_t)^k (∂P / ∂u_{kt})`. -/
noncomputable def eulerOpU (K : Fin 4) (P : TJet3 → ℝ) (j : TJet3) : ℝ :=
  ∑ k : Fin 4, if k ≤ K then iterNegDt k.1 (jetPartialU k P) j else 0
theorem eulerOpU_def (K : Fin 4) (P : TJet3 → ℝ) (j : TJet3) :
    eulerOpU K P j =
      ∑ k : Fin 4, if k ≤ K then iterNegDt k.1 (jetPartialU k P) j else 0 := by rfl

/-- Homotopy integrand `I_{σ(t)} P = ∑_{k=1}^K ∑_{i=0}^{k-1} σ_{it} (-D_t)^{k-(i+1)} ∂P/∂σ_{kt}`. -/
noncomputable def homotopyIntegrandSigma (K : Fin 4) (P : TJet3 → ℝ) (j : TJet3) : ℝ :=
  ∑ k : Fin 4, if 1 ≤ k ∧ k ≤ K then
    ∑ i : Fin 4, if i < k then
      j.sigmaAt i * iterNegDt (k.1 - (i.1 + 1)) (jetPartialSigma k P) j else 0
  else 0
theorem homotopyIntegrandSigma_def (K : Fin 4) (P : TJet3 → ℝ) (j : TJet3) :
    homotopyIntegrandSigma K P j =
      ∑ k : Fin 4, if 1 ≤ k ∧ k ≤ K then
        ∑ i : Fin 4, if i < k then
          j.sigmaAt i * iterNegDt (k.1 - (i.1 + 1)) (jetPartialSigma k P) j else 0
      else 0 := by rfl

/-- Order-`1` specialization `I_{σ(t)} P = σ · ∂P/∂σ_t`. -/
theorem homotopyIntegrandSigma_one_eq (P : TJet3 → ℝ) (j : TJet3) :
    homotopyIntegrandSigma 1 P j = j.σ * jetPartialSigma 1 P j := by
  rw [homotopyIntegrandSigma_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, show ¬ ((1 : Fin 4) ≤ 0 ∧ (0 : Fin 4) ≤ 1) by decide,
    show (1 : Fin 4) ≤ 1 ∧ (1 : Fin 4) ≤ 1 by decide,
    show ¬ ((1 : Fin 4) ≤ 2 ∧ (2 : Fin 4) ≤ 1) by decide,
    show ¬ ((1 : Fin 4) ≤ 3 ∧ (3 : Fin 4) ≤ 1) by decide,
    show (0 : Fin 4) < 1 by decide, show ¬ ((1 : Fin 4) < 1) by decide,
    show ¬ ((2 : Fin 4) < 1) by decide, show ¬ ((3 : Fin 4) < 1) by decide,
    and_self, ↓reduceIte, zero_add, add_zero, Fin.val_zero, Fin.val_one, Nat.sub_self,
    iterNegDt_zero, sigmaAt_zero]

/-- Homotopy integrand `I_{u(t)} P = ∑_{k=1}^K ∑_{i=0}^{k-1} u_{it} (-D_t)^{k-(i+1)} ∂P/∂u_{kt}`. -/
noncomputable def homotopyIntegrandU (K : Fin 4) (P : TJet3 → ℝ) (j : TJet3) : ℝ :=
  ∑ k : Fin 4, if 1 ≤ k ∧ k ≤ K then
    ∑ i : Fin 4, if i < k then
      j.uAt i * iterNegDt (k.1 - (i.1 + 1)) (jetPartialU k P) j else 0
  else 0
theorem homotopyIntegrandU_def (K : Fin 4) (P : TJet3 → ℝ) (j : TJet3) :
    homotopyIntegrandU K P j =
      ∑ k : Fin 4, if 1 ≤ k ∧ k ≤ K then
        ∑ i : Fin 4, if i < k then
          j.uAt i * iterNegDt (k.1 - (i.1 + 1)) (jetPartialU k P) j else 0
      else 0 := by rfl

/-- Order-`3` specialization of `I_{u(t)} P` expanded into first-, second-, and third-order jet
partials. -/
theorem homotopyIntegrandU_three_eq (P : TJet3 → ℝ) (j : TJet3) :
    homotopyIntegrandU 3 P j = j.u * jetPartialU 1 P j +
      (j.u * (-jetDt (jetPartialU 2 P) j) + j.u₁ * jetPartialU 2 P j) +
      (j.u * (-jetDt (fun m ↦ -jetDt (jetPartialU 3 P) m) j) +
        j.u₁ * (-jetDt (jetPartialU 3 P) j) + j.u₂ * jetPartialU 3 P j) := by
  rw [homotopyIntegrandU_def, Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, show ¬ ((1 : Fin 4) ≤ 0 ∧ (0 : Fin 4) ≤ 3) by decide,
    show (1 : Fin 4) ≤ 1 ∧ (1 : Fin 4) ≤ 3 by decide,
    show (1 : Fin 4) ≤ 2 ∧ (2 : Fin 4) ≤ 3 by decide,
    show (1 : Fin 4) ≤ 3 ∧ (3 : Fin 4) ≤ 3 by decide,
    show (0 : Fin 4) < 1 by decide, show ¬ ((1 : Fin 4) < 1) by decide,
    show ¬ ((2 : Fin 4) < 1) by decide, show ¬ ((3 : Fin 4) < 1) by decide,
    show (0 : Fin 4) < 2 by decide, show (1 : Fin 4) < 2 by decide,
    show ¬ ((2 : Fin 4) < 2) by decide, show ¬ ((3 : Fin 4) < 2) by decide,
    show (0 : Fin 4) < 3 by decide, show (1 : Fin 4) < 3 by decide,
    show (2 : Fin 4) < 3 by decide, show ¬ ((3 : Fin 4) < 3) by decide,
    and_self, ↓reduceIte, zero_add, add_zero, show (0 : Fin 4).1 = 0 by rfl,
    show (1 : Fin 4).1 = 1 by rfl, show (2 : Fin 4).1 = 2 by rfl,
    show (3 : Fin 4).1 = 3 by rfl, Nat.sub_self, iterNegDt_zero, iterNegDt_succ,
    uAt_zero, uAt_one, uAt_two]
  rfl

/-- One-dimensional homotopy operator `ℋ_{u(t)} P = ∫_0^1 (I_σ P + I_u P)[λ u] dλ / λ`. -/
noncomputable def homotopyOp (Kσ Ku : Fin 4) (P : TJet3 → ℝ) (j : TJet3) : ℝ :=
  ∫ lam in (0 : ℝ)..1,
    (homotopyIntegrandSigma Kσ P (lam • j) + homotopyIntegrandU Ku P (lam • j)) / lam
theorem homotopyOp_def (Kσ Ku : Fin 4) (P : TJet3 → ℝ) (j : TJet3) :
    homotopyOp Kσ Ku P j = ∫ lam in (0 : ℝ)..1,
      (homotopyIntegrandSigma Kσ P (lam • j) + homotopyIntegrandU Ku P (lam • j)) / lam := by rfl

/-- Rank-`4r` candidate conserved density `c₁ β σ² + c₂ σ⁴ + c₃ σ u σ_t + c₄ u_t²` (`n = 1`). -/
noncomputable def candTy4n1 (β c₁ c₂ c₃ c₄ : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  c₁ * β * σ p ^ 2 + c₂ * σ p ^ 4 + c₃ * σ p * u p * partialSnd σ p + c₄ * partialSnd u p ^ 2
@[simp] theorem candTy4n1_apply (β c₁ c₂ c₃ c₄ : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    candTy4n1 β c₁ c₂ c₃ c₄ σ u p =
      c₁ * β * σ p ^ 2 + c₂ * σ p ^ 4 + c₃ * σ p * u p * partialSnd σ p +
        c₄ * partialSnd u p ^ 2 := by rfl

/-- On-shell `t`-jet expression `P = D_y(candTy4n1)` for `n = 1`. -/
noncomputable def candP4n1 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) : ℝ :=
  (1 / δ) * c₃ * j.σ ^ 2 * (β + j.σ ^ 2) * j.σ₁ +
    (2 / δ) * c₄ * (β + 3 * j.σ ^ 2) * j.σ₁ * j.u₁ +
    δ * (2 * β * c₁ * j.σ + 4 * c₂ * j.σ ^ 3 + c₃ * j.u * j.σ₁) * j.u₂ +
    δ * c₃ * j.σ * j.u * j.u₃
@[simp] theorem candP4n1_apply (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    candP4n1 δ β c₁ c₂ c₃ c₄ j =
      (1 / δ) * c₃ * j.σ ^ 2 * (β + j.σ ^ 2) * j.σ₁ +
        (2 / δ) * c₄ * (β + 3 * j.σ ^ 2) * j.σ₁ * j.u₁ +
        δ * (2 * β * c₁ * j.σ + 4 * c₂ * j.σ ^ 3 + c₃ * j.u * j.σ₁) * j.u₂ +
        δ * c₃ * j.σ * j.u * j.u₃ := by rfl

/-- On `C² × C³` solutions (`n = 1`), `D_y(candTy4n1)` evaluates on-shell to
`candP4n1 (tjet3Of σ u p)`. -/
theorem partialFst_candTy4n1_eq_candP4n1 {δ β c₁ c₂ c₃ c₄ : ℝ} {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} (hsol : IsConstitutiveSolOn δ β 1 Ω σ u)
    (hσ : ContDiffOn ℝ 2 σ Ω) (hu : ContDiffOn ℝ 3 u Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (candTy4n1 β c₁ c₂ c₃ c₄ σ u) p =
      candP4n1 δ β c₁ c₂ c₃ c₄ (tjet3Of σ u p) := by
  rcases isConstitutiveSolOn_iff.mp hsol with ⟨hΩ, -, hσ1, hu2, heq⟩
  have hu1 : ContDiffOn ℝ 1 u Ω := hu.of_le (by norm_num)
  have hσt := hσ.partialSnd (n := 1) hΩ
  have hut1 : ContDiffOn ℝ 1 (partialSnd u) Ω := (hu.partialSnd (n := 2) hΩ).of_le (by norm_num)
  have ht1 := contDiffOn_const (c := c₁ * β).mul (hσ1.pow 2)
  have ht2 := contDiffOn_const (c := c₂).mul (hσ1.pow 4)
  have ht3 := ((contDiffOn_const (c := c₃).mul hσ1).mul hu1).mul hσt
  have ht4 := contDiffOn_const (c := c₄).mul (hut1.pow 2)
  have hDy : partialFst (candTy4n1 β c₁ c₂ c₃ c₄ σ u) p =
      (2 * β * c₁ * σ p + 4 * c₂ * σ p ^ 3 + c₃ * u p * partialSnd σ p) * partialFst σ p +
        c₃ * σ p * partialSnd σ p * partialFst u p +
        c₃ * σ p * u p * partialFst (partialSnd σ) p +
        2 * c₄ * partialSnd u p * partialFst (partialSnd u) p := by
    have hfun : candTy4n1 β c₁ c₂ c₃ c₄ σ u = fun q ↦
        (c₁ * β * σ q ^ 2 + c₂ * σ q ^ 4 + c₃ * σ q * u q * partialSnd σ q) +
          c₄ * partialSnd u q ^ 2 := by ext q; simp only [candTy4n1_apply]
    rw [hfun, ((ht1.add ht2).add ht3).partialFst_add ht4 hΩ hp,
      (ht1.add ht2).partialFst_add ht3 hΩ hp, ht1.partialFst_add ht2 hΩ hp,
      partialFst_const_mul_eq, partialFst_pow 2 (hσ1.differentiableAt_fst hΩ le_rfl hp),
      partialFst_const_mul_eq, partialFst_pow 4 (hσ1.differentiableAt_fst hΩ le_rfl hp),
      show (fun q ↦ c₃ * σ q * u q * partialSnd σ q) = fun q ↦ c₃ * (σ q * u q * partialSnd σ q)
        from funext fun _ ↦ by ring,
      partialFst_const_mul_eq, (hσ1.mul hu1).partialFst_mul hσt hΩ hp,
      hσ1.partialFst_mul hu1 hΩ hp, partialFst_const_mul_eq,
      partialFst_pow 2 (hut1.differentiableAt_fst hΩ le_rfl hp)]
    norm_num; ring
  have hσ_ty : partialFst (partialSnd σ) p = δ * partialSnd (partialSnd (partialSnd u)) p := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hσ hp,
      partialSnd_congrOn hΩ hp (fun q hq ↦ (heq q hq).1), partialSnd_const_mul_eq]
  have hu_ty : partialFst (partialSnd u) p = (1 / δ) * (β + 3 * σ p ^ 2) * partialSnd σ p := by
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hu2 hp,
      partialSnd_congrOn hΩ hp (fun q hq ↦ by simpa only [Real.rpow_one] using (heq q hq).2),
      partialSnd_def]
    have h1 : HasDerivAt (fun t ↦ σ (p.1, t)) (partialSnd σ p) p.2 := by
      rw [partialSnd_def]; exact (hσ1.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ β + σ (p.1, t) ^ 2) (2 * σ p * partialSnd σ p) p.2 :=
      ((h1.pow 2).const_add β).congr_deriv (by ring)
    have hd : HasDerivAt (fun t ↦ (1 / δ) * σ (p.1, t) * (β + σ (p.1, t) ^ 2))
        ((1 / δ) * (β + 3 * σ p ^ 2) * partialSnd σ p) p.2 := by
      convert (h1.const_mul (1 / δ)).mul h2 using 1; ring
    exact hd.deriv
  have he2p : partialFst u p = (1 / δ) * σ p * (β + σ p ^ 2) := by
    simpa only [Real.rpow_one] using (heq p hp).2
  rw [hDy, (heq p hp).1, he2p, hσ_ty, hu_ty]
  simp only [candP4n1_apply, tjet3Of_σ, tjet3Of_u, tjet3Of_σ₁, tjet3Of_u₁, tjet3Of_u₂, tjet3Of_u₃]
  ring

private def JetDiff (F : TJet3 → ℝ) : Prop :=
  (∀ (k : Fin 4) (j : TJet3), DifferentiableAt ℝ (fun x ↦ F (j.withSigmaAt k x)) (j.sigmaAt k)) ∧
    (∀ (k : Fin 4) (j : TJet3), DifferentiableAt ℝ (fun x ↦ F (j.withUAt k x)) (j.uAt k))

private lemma withSigmaAt_self (j : TJet3) (k : Fin 4) : j.withSigmaAt k (j.sigmaAt k) = j := by
  match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
private lemma withUAt_self (j : TJet3) (k : Fin 4) : j.withUAt k (j.uAt k) = j := by
  match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private lemma jetDiff_const (c : ℝ) : JetDiff (fun _ ↦ c) :=
  ⟨fun _ _ ↦ differentiableAt_const c, fun _ _ ↦ differentiableAt_const c⟩
private lemma jetDiff_sigma : JetDiff (fun j ↦ j.σ) :=
  ⟨fun k j ↦ match k with
    | ⟨0, _⟩ => differentiableAt_id | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.σ,
   fun k j ↦ match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.σ⟩
private lemma jetDiff_u : JetDiff (fun j ↦ j.u) :=
  ⟨fun k j ↦ match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.u,
   fun k j ↦ match k with
    | ⟨0, _⟩ => differentiableAt_id | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.u⟩
private lemma jetDiff_sigma1 : JetDiff (fun j ↦ j.σ₁) :=
  ⟨fun k j ↦ match k with
    | ⟨1, _⟩ => differentiableAt_id | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.σ₁,
   fun k j ↦ match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.σ₁⟩
private lemma jetDiff_u1 : JetDiff (fun j ↦ j.u₁) :=
  ⟨fun k j ↦ match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.u₁,
   fun k j ↦ match k with
    | ⟨1, _⟩ => differentiableAt_id | ⟨0, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.u₁⟩
private lemma jetDiff_sigma2 : JetDiff (fun j ↦ j.σ₂) :=
  ⟨fun k j ↦ match k with
    | ⟨2, _⟩ => differentiableAt_id | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => differentiableAt_const j.σ₂,
   fun k j ↦ match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.σ₂⟩
private lemma jetDiff_u2 : JetDiff (fun j ↦ j.u₂) :=
  ⟨fun k j ↦ match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.u₂,
   fun k j ↦ match k with
    | ⟨2, _⟩ => differentiableAt_id | ⟨0, _⟩ | ⟨1, _⟩ | ⟨3, _⟩ => differentiableAt_const j.u₂⟩
private lemma jetDiff_u3 : JetDiff (fun j ↦ j.u₃) :=
  ⟨fun k j ↦ match k with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => differentiableAt_const j.u₃,
   fun k j ↦ match k with
    | ⟨3, _⟩ => differentiableAt_id | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => differentiableAt_const j.u₃⟩
private lemma jetDiff_add {F G : TJet3 → ℝ} (hF : JetDiff F) (hG : JetDiff G) :
    JetDiff (fun j ↦ F j + G j) :=
  ⟨fun k j ↦ (hF.1 k j).add (hG.1 k j), fun k j ↦ (hF.2 k j).add (hG.2 k j)⟩
private lemma jetDiff_mul {F G : TJet3 → ℝ} (hF : JetDiff F) (hG : JetDiff G) :
    JetDiff (fun j ↦ F j * G j) :=
  ⟨fun k j ↦ (hF.1 k j).mul (hG.1 k j), fun k j ↦ (hF.2 k j).mul (hG.2 k j)⟩
private lemma jetDiff_pow {F : TJet3 → ℝ} (hF : JetDiff F) (m : ℕ) :
    JetDiff (fun j ↦ F j ^ m) :=
  ⟨fun k j ↦ (hF.1 k j).pow m, fun k j ↦ (hF.2 k j).pow m⟩

private lemma jps_const (k : Fin 4) (c : ℝ) (j : TJet3) :
    jetPartialSigma k (fun _ ↦ c) j = 0 := deriv_const _ _
private lemma jpu_const (k : Fin 4) (c : ℝ) (j : TJet3) :
    jetPartialU k (fun _ ↦ c) j = 0 := deriv_const _ _
private lemma jps_add {F G : TJet3 → ℝ} (hF : JetDiff F) (hG : JetDiff G) (k : Fin 4)
    (j : TJet3) : jetPartialSigma k (fun m ↦ F m + G m) j =
      jetPartialSigma k F j + jetPartialSigma k G j := deriv_fun_add (hF.1 k j) (hG.1 k j)
private lemma jpu_add {F G : TJet3 → ℝ} (hF : JetDiff F) (hG : JetDiff G) (k : Fin 4)
    (j : TJet3) : jetPartialU k (fun m ↦ F m + G m) j =
      jetPartialU k F j + jetPartialU k G j := deriv_fun_add (hF.2 k j) (hG.2 k j)
private lemma jps_mul {F G : TJet3 → ℝ} (hF : JetDiff F) (hG : JetDiff G) (k : Fin 4)
    (j : TJet3) : jetPartialSigma k (fun m ↦ F m * G m) j =
      jetPartialSigma k F j * G j + F j * jetPartialSigma k G j := by
  rw [jetPartialSigma_def, jetPartialSigma_def, jetPartialSigma_def]
  simpa only [withSigmaAt_self] using deriv_fun_mul (hF.1 k j) (hG.1 k j)
private lemma jpu_mul {F G : TJet3 → ℝ} (hF : JetDiff F) (hG : JetDiff G) (k : Fin 4)
    (j : TJet3) : jetPartialU k (fun m ↦ F m * G m) j =
      jetPartialU k F j * G j + F j * jetPartialU k G j := by
  rw [jetPartialU_def, jetPartialU_def, jetPartialU_def]
  simpa only [withUAt_self] using deriv_fun_mul (hF.2 k j) (hG.2 k j)
private lemma jps_pow {F : TJet3 → ℝ} (hF : JetDiff F) (m : ℕ) (k : Fin 4) (j : TJet3) :
    jetPartialSigma k (fun q ↦ F q ^ m) j =
      (m : ℝ) * F j ^ (m - 1) * jetPartialSigma k F j := by
  rw [jetPartialSigma_def, jetPartialSigma_def]
  simpa only [withSigmaAt_self] using deriv_fun_pow (hF.1 k j) m
private lemma jpu_pow {F : TJet3 → ℝ} (hF : JetDiff F) (m : ℕ) (k : Fin 4) (j : TJet3) :
    jetPartialU k (fun q ↦ F q ^ m) j = (m : ℝ) * F j ^ (m - 1) * jetPartialU k F j := by
  rw [jetPartialU_def, jetPartialU_def]
  simpa only [withUAt_self] using deriv_fun_pow (hF.2 k j) m

private lemma jdt_add {F G : TJet3 → ℝ} (hF : JetDiff F) (hG : JetDiff G) (j : TJet3) :
    jetDt (fun m ↦ F m + G m) j = jetDt F j + jetDt G j := by
  simp only [jetDt_eq, jps_add hF hG, jpu_add hF hG]; ring
private lemma jdt_mul {F G : TJet3 → ℝ} (hF : JetDiff F) (hG : JetDiff G) (j : TJet3) :
    jetDt (fun m ↦ F m * G m) j = jetDt F j * G j + F j * jetDt G j := by
  simp only [jetDt_eq, jps_mul hF hG, jpu_mul hF hG]; ring
private lemma jdt_pow {F : TJet3 → ℝ} (hF : JetDiff F) (m : ℕ) (j : TJet3) :
    jetDt (fun q ↦ F q ^ m) j = (m : ℝ) * F j ^ (m - 1) * jetDt F j := by
  simp only [jetDt_eq, jps_pow hF m, jpu_pow hF m]; ring
private lemma jdt_neg (F : TJet3 → ℝ) (j : TJet3) : jetDt (fun m ↦ -F m) j = -jetDt F j := by
  have hneg : ∀ (g : ℝ → ℝ) x, deriv (fun t ↦ -g t) x = -deriv g x := fun _ _ ↦ deriv.neg
  simp only [jetDt_eq, jetPartialSigma_def, jetPartialU_def, hneg]; ring
private lemma jdt_const (c : ℝ) (j : TJet3) : jetDt (fun _ ↦ c) j = 0 := by
  simp [jetDt_eq, jps_const, jpu_const]
private lemma jdt_sigma (j : TJet3) : jetDt (fun m ↦ m.σ) j = j.σ₁ := by
  simp [jetDt_eq, jetPartialSigma_def, jetPartialU_def, TJet3.withSigmaAt, TJet3.withUAt]
private lemma jdt_sigma1 (j : TJet3) : jetDt (fun m ↦ m.σ₁) j = j.σ₂ := by
  simp [jetDt_eq, jetPartialSigma_def, jetPartialU_def, TJet3.withSigmaAt, TJet3.withUAt]
private lemma jdt_sigma2 (j : TJet3) : jetDt (fun m ↦ m.σ₂) j = j.σ₃ := by
  simp [jetDt_eq, jetPartialSigma_def, jetPartialU_def, TJet3.withSigmaAt, TJet3.withUAt]
private lemma jdt_u (j : TJet3) : jetDt (fun m ↦ m.u) j = j.u₁ := by
  simp [jetDt_eq, jetPartialSigma_def, jetPartialU_def, TJet3.withSigmaAt, TJet3.withUAt]
private lemma jdt_u1 (j : TJet3) : jetDt (fun m ↦ m.u₁) j = j.u₂ := by
  simp [jetDt_eq, jetPartialSigma_def, jetPartialU_def, TJet3.withSigmaAt, TJet3.withUAt]
private lemma jdt_u2 (j : TJet3) : jetDt (fun m ↦ m.u₂) j = j.u₃ := by
  simp [jetDt_eq, jetPartialSigma_def, jetPartialU_def, TJet3.withSigmaAt, TJet3.withUAt]

private lemma jps0_coord (j : TJet3) :
    jetPartialSigma 0 (fun m ↦ m.σ) j = 1 ∧ jetPartialSigma 0 (fun m ↦ m.σ₁) j = 0 ∧
      jetPartialSigma 0 (fun m ↦ m.u) j = 0 ∧ jetPartialSigma 0 (fun m ↦ m.u₁) j = 0 ∧
      jetPartialSigma 0 (fun m ↦ m.u₂) j = 0 ∧ jetPartialSigma 0 (fun m ↦ m.u₃) j = 0 := by
  simp [jetPartialSigma_def, TJet3.withSigmaAt]

private lemma jps1_coord (j : TJet3) :
    jetPartialSigma 1 (fun m ↦ m.σ₁) j = 1 ∧ jetPartialSigma 1 (fun m ↦ m.σ) j = 0 ∧
      jetPartialSigma 1 (fun m ↦ m.u) j = 0 ∧ jetPartialSigma 1 (fun m ↦ m.u₁) j = 0 ∧
      jetPartialSigma 1 (fun m ↦ m.u₂) j = 0 ∧ jetPartialSigma 1 (fun m ↦ m.u₃) j = 0 := by
  simp [jetPartialSigma_def, TJet3.withSigmaAt]

private lemma jpu_coord (j : TJet3) :
    (jetPartialU 0 (fun m ↦ m.u) j = 1 ∧ jetPartialU 1 (fun m ↦ m.u₁) j = 1 ∧
      jetPartialU 2 (fun m ↦ m.u₂) j = 1 ∧ jetPartialU 3 (fun m ↦ m.u₃) j = 1) ∧
    (∀ k : Fin 4, jetPartialU k (fun m ↦ m.σ) j = 0 ∧ jetPartialU k (fun m ↦ m.σ₁) j = 0) ∧
    (jetPartialU 0 (fun m ↦ m.u₁) j = 0 ∧ jetPartialU 0 (fun m ↦ m.u₂) j = 0 ∧
      jetPartialU 0 (fun m ↦ m.u₃) j = 0 ∧ jetPartialU 1 (fun m ↦ m.u) j = 0 ∧
      jetPartialU 1 (fun m ↦ m.u₂) j = 0 ∧ jetPartialU 1 (fun m ↦ m.u₃) j = 0 ∧
      jetPartialU 2 (fun m ↦ m.u) j = 0 ∧ jetPartialU 2 (fun m ↦ m.u₁) j = 0 ∧
      jetPartialU 2 (fun m ↦ m.u₃) j = 0 ∧ jetPartialU 3 (fun m ↦ m.u) j = 0 ∧
      jetPartialU 3 (fun m ↦ m.u₁) j = 0 ∧ jetPartialU 3 (fun m ↦ m.u₂) j = 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun k ↦ ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [jetPartialU_def, TJet3.withUAt]
  · simp [jetPartialU_def, TJet3.withUAt]
  · simp [jetPartialU_def, TJet3.withUAt]
  · simp [jetPartialU_def, TJet3.withUAt]
  · match k with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [jetPartialU_def, TJet3.withUAt]
  all_goals simp [jetPartialU_def, TJet3.withUAt]

private lemma candP4n1_partialSigma0 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetPartialSigma 0 (candP4n1 δ β c₁ c₂ c₃ c₄) j =
      (2 / δ) * c₃ * j.σ * (β + 2 * j.σ ^ 2) * j.σ₁ +
        (12 / δ) * c₄ * j.σ * j.σ₁ * j.u₁ +
        δ * (2 * β * c₁ + 12 * c₂ * j.σ ^ 2) * j.u₂ + δ * c₃ * j.u * j.u₃ := by
  have hc := jps0_coord j; rw [funext (candP4n1_apply δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jps_add, jps_mul, jps_pow, jps_const, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2]
  norm_num; ring

private lemma candP4n1_partialSigma1 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetPartialSigma 1 (candP4n1 δ β c₁ c₂ c₃ c₄) j =
      (1 / δ) * c₃ * j.σ ^ 2 * (β + j.σ ^ 2) +
        (2 / δ) * c₄ * (β + 3 * j.σ ^ 2) * j.u₁ + δ * c₃ * j.u * j.u₂ := by
  have hc := jps1_coord j; rw [funext (candP4n1_apply δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jps_add, jps_mul, jps_pow, jps_const, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2]
  ring

private lemma candP4n1_partialU0 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetPartialU 0 (candP4n1 δ β c₁ c₂ c₃ c₄) j =
      δ * c₃ * j.σ₁ * j.u₂ + δ * c₃ * j.σ * j.u₃ := by
  have hc := jpu_coord j; rw [funext (candP4n1_apply δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jpu_add, jpu_mul, jpu_pow, jpu_const, hc.1.1, (hc.2.1 0).1, (hc.2.1 0).2, hc.2.2.1,
      hc.2.2.2.1, hc.2.2.2.2.1]
  ring

private lemma candP4n1_partialU1 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetPartialU 1 (candP4n1 δ β c₁ c₂ c₃ c₄) j =
      (2 / δ) * c₄ * (β + 3 * j.σ ^ 2) * j.σ₁ := by
  have hc := jpu_coord j; rw [funext (candP4n1_apply δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jpu_add, jpu_mul, jpu_pow, jpu_const, hc.1.2.1, (hc.2.1 1).1, (hc.2.1 1).2, hc.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1]
  ring

private lemma candP4n1_partialU2 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetPartialU 2 (candP4n1 δ β c₁ c₂ c₃ c₄) j =
      δ * (2 * β * c₁ * j.σ + 4 * c₂ * j.σ ^ 3 + c₃ * j.u * j.σ₁) := by
  have hc := jpu_coord j; rw [funext (candP4n1_apply δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jpu_add, jpu_mul, jpu_pow, jpu_const, hc.1.2.2.1, (hc.2.1 2).1, (hc.2.1 2).2,
      hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1]
  ring

private lemma candP4n1_partialU3 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetPartialU 3 (candP4n1 δ β c₁ c₂ c₃ c₄) j = δ * c₃ * j.σ * j.u := by
  have hc := jpu_coord j; rw [funext (candP4n1_apply δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jpu_add, jpu_mul, jpu_pow, jpu_const, hc.1.2.2.2, (hc.2.1 3).1, (hc.2.1 3).2,
      hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2]
  ring

private lemma jetDt_partialSigma1 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetDt (jetPartialSigma 1 (candP4n1 δ β c₁ c₂ c₃ c₄)) j =
      (2 / δ) * c₃ * j.σ * (β + 2 * j.σ ^ 2) * j.σ₁ +
        (12 / δ) * c₄ * j.σ * j.σ₁ * j.u₁ + (2 / δ) * c₄ * (β + 3 * j.σ ^ 2) * j.u₂ +
        δ * c₃ * (j.u₁ * j.u₂ + j.u * j.u₃) := by
  rw [funext (candP4n1_partialSigma1 δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jdt_add, jdt_mul, jdt_pow, jdt_const, jdt_sigma, jdt_u, jdt_u1, jdt_u2]
  norm_num; ring

/-- Explicit evaluation of `ℰ_{σ(t)} P` on `candP4n1` (`δ ≠ 0`). -/
theorem eulerOpSigma_candP4n1 {δ β c₁ c₂ c₃ c₄ : ℝ} (hδ : δ ≠ 0) (j : TJet3) :
    eulerOpSigma 1 (candP4n1 δ β c₁ c₂ c₃ c₄) j =
      (2 / δ) * β * (δ ^ 2 * c₁ - c₄) * j.u₂ - δ * c₃ * j.u₁ * j.u₂ +
        (6 / δ) * (2 * δ ^ 2 * c₂ - c₄) * j.σ ^ 2 * j.u₂ := by
  rw [eulerOpSigma, Fin.sum_univ_four]
  have h2 : ¬ ((2 : Fin 4) ≤ 1) := by decide
  have h3 : ¬ ((3 : Fin 4) ≤ 1) := by decide
  simp only [le_refl, ↓reduceIte, show (0 : Fin 4) ≤ 1 by decide, h2, h3,
    Fin.val_zero, Fin.val_one, iterNegDt_zero, iterNegDt_succ, add_zero]
  rw [candP4n1_partialSigma0, jetDt_partialSigma1]; field_simp [hδ]; ring

private lemma jetDt_partialU1 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetDt (jetPartialU 1 (candP4n1 δ β c₁ c₂ c₃ c₄)) j =
      (12 / δ) * c₄ * j.σ * j.σ₁ ^ 2 + (2 / δ) * c₄ * (β + 3 * j.σ ^ 2) * j.σ₂ := by
  rw [funext (candP4n1_partialU1 δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jdt_add, jdt_mul, jdt_pow, jdt_const, jdt_sigma, jdt_sigma1]
  norm_num; ring

private lemma jetDt_partialU2 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetDt (jetPartialU 2 (candP4n1 δ β c₁ c₂ c₃ c₄)) j =
      δ * ((2 * β * c₁ + 12 * c₂ * j.σ ^ 2) * j.σ₁ + c₃ * j.u₁ * j.σ₁ + c₃ * j.u * j.σ₂) := by
  rw [funext (candP4n1_partialU2 δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jdt_add, jdt_mul, jdt_pow, jdt_const, jdt_sigma, jdt_u, jdt_sigma1]
  ring

private lemma jetDt2_partialU2 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetDt (jetDt (jetPartialU 2 (candP4n1 δ β c₁ c₂ c₃ c₄))) j =
      δ * (24 * c₂ * j.σ * j.σ₁ ^ 2 + (2 * β * c₁ + 12 * c₂ * j.σ ^ 2) * j.σ₂ +
        c₃ * (j.u₂ * j.σ₁ + 2 * j.u₁ * j.σ₂ + j.u * j.σ₃)) := by
  rw [funext (jetDt_partialU2 δ β c₁ c₂ c₃ c₄)]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jdt_add, jdt_mul, jdt_pow, jdt_const, jdt_sigma, jdt_u, jdt_sigma1, jdt_u1, jdt_sigma2]
  ring

private lemma jetDt3_partialU3 (δ β c₁ c₂ c₃ c₄ : ℝ) (j : TJet3) :
    jetDt (jetDt (jetDt (jetPartialU 3 (candP4n1 δ β c₁ c₂ c₃ c₄)))) j =
      δ * c₃ * (j.σ₃ * j.u + 3 * j.σ₂ * j.u₁ + 3 * j.σ₁ * j.u₂ + j.σ * j.u₃) := by
  have h1 : jetDt (jetPartialU 3 (candP4n1 δ β c₁ c₂ c₃ c₄)) =
      fun k ↦ δ * c₃ * (k.σ₁ * k.u + k.σ * k.u₁) := by
    ext k; rw [funext (candP4n1_partialU3 δ β c₁ c₂ c₃ c₄)]
    simp (disch := repeat first
      | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
      | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
      | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
      [jdt_mul, jdt_const, jdt_sigma, jdt_u]
    ring
  have h2 : jetDt (jetDt (jetPartialU 3 (candP4n1 δ β c₁ c₂ c₃ c₄))) =
      fun k ↦ δ * c₃ * (k.σ₂ * k.u + 2 * k.σ₁ * k.u₁ + k.σ * k.u₂) := by
    ext k; rw [h1]
    simp (disch := repeat first
      | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
      | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
      | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
      [jdt_add, jdt_mul, jdt_const, jdt_sigma, jdt_u, jdt_sigma1, jdt_u1]
    ring
  rw [h2]
  simp (disch := repeat first
    | apply jetDiff_add | apply jetDiff_mul | apply jetDiff_pow | apply jetDiff_const
    | exact jetDiff_sigma | exact jetDiff_sigma1 | exact jetDiff_sigma2
    | exact jetDiff_u | exact jetDiff_u1 | exact jetDiff_u2 | exact jetDiff_u3) only
    [jdt_add, jdt_mul, jdt_const, jdt_sigma, jdt_u, jdt_sigma1, jdt_u1, jdt_sigma2, jdt_u2]
  ring

/-- Explicit evaluation of `ℰ_{u(t)} P` on `candP4n1` (`δ ≠ 0`). -/
theorem eulerOpU_candP4n1 {δ β c₁ c₂ c₃ c₄ : ℝ} (hδ : δ ≠ 0) (j : TJet3) :
    eulerOpU 3 (candP4n1 δ β c₁ c₂ c₃ c₄) j =
      (2 / δ) * β * (δ ^ 2 * c₁ - c₄) * j.σ₂ - δ * c₃ * (j.σ₁ * j.u₂ + j.σ₂ * j.u₁) +
        (6 / δ) * (2 * δ ^ 2 * c₂ - c₄) * j.σ * (2 * j.σ₁ ^ 2 + j.σ * j.σ₂) := by
  have h1 : ∀ F j, iterNegDt 1 F j = -jetDt F j := fun _ _ ↦ rfl
  have h2 : ∀ F j, iterNegDt 2 F j = jetDt (jetDt F) j := fun F j ↦ by
    simp [iterNegDt, funext (jdt_neg _)]
  have h3 : ∀ F j, iterNegDt 3 F j = -jetDt (jetDt (jetDt F)) j := fun F j ↦ by
    simp [iterNegDt, funext (jdt_neg _)]
  rw [eulerOpU, Fin.sum_univ_four]
  simp only [show (0 : Fin 4) ≤ 3 by decide, show (1 : Fin 4) ≤ 3 by decide,
    show (2 : Fin 4) ≤ 3 by decide, le_refl, ↓reduceIte,
    show (0 : Fin 4).1 = 0 by rfl, show (1 : Fin 4).1 = 1 by rfl,
    show (2 : Fin 4).1 = 2 by rfl, show (3 : Fin 4).1 = 3 by rfl, iterNegDt_zero, h1, h2, h3]
  rw [candP4n1_partialU0, jetDt_partialU1, jetDt2_partialU2, jetDt3_partialU3]
  field_simp [hδ]; ring

/-- Vanishing of `ℰ_{σ(t)} P` and `ℰ_{u(t)} P` identically on `TJet3` is equivalent to
`δ² c₁ = c₄`, `c₃ = 0`, `2 δ² c₂ = c₄` (for `δ ≠ 0`, `β ≠ 0`). -/
theorem euler_candP4n1_eq_zero_iff {δ β c₁ c₂ c₃ c₄ : ℝ} (hδ : δ ≠ 0) (hβ : β ≠ 0) :
    (∀ j : TJet3, eulerOpSigma 1 (candP4n1 δ β c₁ c₂ c₃ c₄) j = 0 ∧
      eulerOpU 3 (candP4n1 δ β c₁ c₂ c₃ c₄) j = 0) ↔
      δ ^ 2 * c₁ = c₄ ∧ c₃ = 0 ∧ 2 * δ ^ 2 * c₂ = c₄ := by
  constructor
  · intro h
    have h1 := (h ⟨0, 0, 0, 0, 0, 1, 0, 0⟩).1
    rw [eulerOpSigma_candP4n1 hδ] at h1
    have hc1 : δ ^ 2 * c₁ = c₄ := by
      have hmul : (2 / δ) * β * (δ ^ 2 * c₁ - c₄) = 0 := by simpa using h1
      rcases mul_eq_zero.mp hmul with h2 | hdiff
      · rcases mul_eq_zero.mp h2 with hdiv | hb
        · exact absurd (by simpa [div_eq_zero_iff] using hdiv) hδ
        · exact absurd hb hβ
      · linarith
    have h2 := (h ⟨0, 0, 0, 1, 0, 1, 0, 0⟩).1
    rw [eulerOpSigma_candP4n1 hδ, hc1] at h2
    have hc3 : c₃ = 0 := by
      have hmul : -(δ * c₃) = 0 := by simpa using h2
      rcases mul_eq_zero.mp (neg_eq_zero.mp hmul) with hd | hc
      · exact absurd hd hδ
      · exact hc
    have h3 := (h ⟨1, 0, 0, 0, 0, 1, 0, 0⟩).1
    rw [eulerOpSigma_candP4n1 hδ, hc1, hc3] at h3
    have hc2 : 2 * δ ^ 2 * c₂ = c₄ := by
      have hmul : (6 / δ) * (2 * δ ^ 2 * c₂ - c₄) = 0 := by simpa using h3
      rcases mul_eq_zero.mp hmul with h6 | hdiff
      · exact absurd (by simpa [div_eq_zero_iff] using h6) hδ
      · linarith
    exact ⟨hc1, hc3, hc2⟩
  · rintro ⟨hc1, hc3, hc2⟩ j
    rw [eulerOpSigma_candP4n1 hδ, eulerOpU_candP4n1 hδ, hc1, hc3, hc2]; simp

/-- Specialization `(c₁, c₂, c₃, c₄) = (2, 1, 0, 2 δ²)` identifying `candTy4n1` with
`consLaw4Density δ β 1` and evaluating `candP4n1`. -/
theorem candTy4n1_candP4n1_final (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (j : TJet3) :
    candTy4n1 β 2 1 0 (2 * δ ^ 2) σ u p = consLaw4Density δ β 1 σ u p ∧
      candP4n1 δ β 2 1 0 (2 * δ ^ 2) j =
        4 * δ * ((β + 3 * j.σ ^ 2) * j.σ₁ * j.u₁ + j.σ * (β + j.σ ^ 2) * j.u₂) := by
  refine ⟨by rw [candTy4n1_apply, consLaw4Density_n1_eq]; ring, ?_⟩
  simp only [candP4n1_apply]; by_cases hδ : δ = 0
  · simp [hδ]
  · field_simp [hδ]; ring

/-- Explicit evaluation of `I_{σ(t)} P` and `I_{u(t)} P` at `(c₁, c₂, c₃, c₄) = (2, 1, 0, 2 δ²)`. -/
theorem homotopyIntegrands_candP4n1_final (δ β : ℝ) (j : TJet3) :
    homotopyIntegrandSigma 1 (candP4n1 δ β 2 1 0 (2 * δ ^ 2)) j =
      4 * δ * j.σ * (β + 3 * j.σ ^ 2) * j.u₁ ∧
    homotopyIntegrandU 2 (candP4n1 δ β 2 1 0 (2 * δ ^ 2)) j =
      4 * δ * j.σ * (β + j.σ ^ 2) * j.u₁ := by
  refine ⟨?_, ?_⟩
  · rw [homotopyIntegrandSigma, Fin.sum_univ_four]
    simp only [show ¬ ((1 : Fin 4) ≤ 0 ∧ (0 : Fin 4) ≤ 1) by decide,
      show (1 : Fin 4) ≤ 1 ∧ (1 : Fin 4) ≤ 1 by decide,
      show ¬ ((1 : Fin 4) ≤ 2 ∧ (2 : Fin 4) ≤ 1) by decide,
      show ¬ ((1 : Fin 4) ≤ 3 ∧ (3 : Fin 4) ≤ 1) by decide,
      and_self, ↓reduceIte, zero_add, add_zero]
    rw [Fin.sum_univ_four]
    simp only [show (0 : Fin 4) < 1 by decide, show ¬ ((1 : Fin 4) < 1) by decide,
      show ¬ ((2 : Fin 4) < 1) by decide, show ¬ ((3 : Fin 4) < 1) by decide,
      ↓reduceIte, add_zero, Fin.val_zero, Fin.val_one, Nat.sub_self, iterNegDt_zero]
    rw [candP4n1_partialSigma1]; simp only [TJet3.sigmaAt]
    by_cases hδ : δ = 0
    · simp [hδ]
    · field_simp [hδ]; ring
  · rw [homotopyIntegrandU, Fin.sum_univ_four]
    simp only [show ¬ ((1 : Fin 4) ≤ 0 ∧ (0 : Fin 4) ≤ 2) by decide,
      show (1 : Fin 4) ≤ 1 ∧ (1 : Fin 4) ≤ 2 by decide,
      show (1 : Fin 4) ≤ 2 ∧ (2 : Fin 4) ≤ 2 by decide,
      show ¬ ((1 : Fin 4) ≤ 3 ∧ (3 : Fin 4) ≤ 2) by decide,
      and_self, ↓reduceIte, zero_add, add_zero]
    simp only [Fin.sum_univ_four, show (0 : Fin 4) < 1 by decide,
      show ¬ ((1 : Fin 4) < 1) by decide, show ¬ ((2 : Fin 4) < 1) by decide,
      show ¬ ((3 : Fin 4) < 1) by decide, show (0 : Fin 4) < 2 by decide,
      show (1 : Fin 4) < 2 by decide, show ¬ ((2 : Fin 4) < 2) by decide,
      show ¬ ((3 : Fin 4) < 2) by decide, ↓reduceIte, add_zero,
      Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_self, iterNegDt_zero, iterNegDt_succ]
    change j.u * jetPartialU 1 (candP4n1 δ β 2 1 0 (2 * δ ^ 2)) j +
      (j.u * (-jetDt (jetPartialU 2 (candP4n1 δ β 2 1 0 (2 * δ ^ 2))) j) +
        j.u₁ * jetPartialU 2 (candP4n1 δ β 2 1 0 (2 * δ ^ 2)) j) = _
    rw [candP4n1_partialU1, candP4n1_partialU2, jetDt_partialU2]
    by_cases hδ : δ = 0
    · simp [hδ]
    · field_simp [hδ]; ring

/-- Homotopy operator evaluation `-ℋ_{u(t)} P = -4 δ σ (β + σ²) u_t` on `TJet3`. -/
theorem neg_homotopyOp_candP4n1_final (δ β : ℝ) (j : TJet3) :
    -homotopyOp 1 2 (candP4n1 δ β 2 1 0 (2 * δ ^ 2)) j =
      -4 * δ * j.σ * (β + j.σ ^ 2) * j.u₁ := by
  rw [homotopyOp_def]
  have hint : (fun lam : ℝ ↦
      (homotopyIntegrandSigma 1 (candP4n1 δ β 2 1 0 (2 * δ ^ 2)) (lam • j) +
        homotopyIntegrandU 2 (candP4n1 δ β 2 1 0 (2 * δ ^ 2)) (lam • j)) / lam) =
      fun lam : ℝ ↦ 8 * δ * j.σ * j.u₁ * (β * lam + 2 * j.σ ^ 2 * lam ^ 3) := by
    ext lam
    rcases homotopyIntegrands_candP4n1_final δ β (lam • j) with ⟨hS, hU⟩
    rw [hS, hU]; simp only [smul_tjet3_σ, smul_tjet3_u₁]
    by_cases hlam : lam = 0
    · simp [hlam]
    · field_simp [hlam]; ring
  rw [hint, intervalIntegral.integral_const_mul]
  have h1 : (∫ lam in (0 : ℝ)..1, β * lam + 2 * j.σ ^ 2 * lam ^ 3) =
      (∫ lam in (0 : ℝ)..1, β * lam) + ∫ lam in (0 : ℝ)..1, 2 * j.σ ^ 2 * lam ^ 3 :=
    intervalIntegral.integral_add
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
      ((continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1)
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num; ring

/-- Applying `-homotopyOp 1 2` to `candP4n1 δ β 2 1 0 (2 δ²)` on `tjet3Of σ u p` recovers
`consLaw4Flux δ β 1 σ u p`. -/
theorem neg_homotopyOp_candP4n1_final_eq_consLaw4Flux (δ β : ℝ) (σ u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    -homotopyOp 1 2 (candP4n1 δ β 2 1 0 (2 * δ ^ 2)) (tjet3Of σ u p) =
      consLaw4Flux δ β 1 σ u p := by
  rw [neg_homotopyOp_candP4n1_final, consLaw4Flux_n1_eq]
  simp only [tjet3Of_σ, tjet3Of_u₁]

end Papers.arxiv_2409_15593
