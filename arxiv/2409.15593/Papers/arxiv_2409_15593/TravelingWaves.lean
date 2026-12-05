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

public import Papers.arxiv_2409_15593.Basic
public import Papers.arxiv_2409_15593.OptimalSystem
public import Papers.arxiv_2409_15593.InvariantSolutions
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traveling Wave Solutions via Optimal-System Generator `Y₆`

Formalizes the traveling-wave similarity reduction, decoupled ordinary differential equation,
constancy obstruction for smooth nonlinear waves (`n > 0`), and closed-form solutions for
arbitrary `n` and for `n = 1` of the constitutive stress-displacement PDE system
`σ_y = δ u_{tt}`, `u_y = (1 / δ) σ (1 + σ²)^n` (`β = 1`) under the canonical optimal-system
generator `Y₆ = μ ∂_y + ∂_t`.

## Main declarations

- `psi4`, `ansatzY6Sigma`, `ansatzY6U`, `isGroupInvariantOn_ansatzY6`,
  `eq_along_characteristic_of_canonY6_convex`, `isGroupInvariantOn_canonY6_univ_iff`:
  traveling-wave similarity variable `ψ₄ = y - μ t`, forward `Y₆` invariance, characteristic
  constancy on open convex domains, and global converse reduction on `ℝ × ℝ`.
- `IsReducedODEY6`, `isConstitutiveSolOn_ansatzY6_iff`, `isConstitutiveSolOn_canonY6_iff`,
  `reduce_ode1a_case2`, `reduce_ode2a_case2`, `eq_const_of_reduce_ode2a_case2`:
  equivalence between the PDE system and the reduced ODE system, differentiated decoupled ODE,
  and proof that every `C¹` solution `P₆` on `ℝ` for `0 < n` is constant.
- `solY6GenP6`, `solY6GenQ6`, `solY6GenSigma`, `solY6GenU`, `solY6Gen_isReducedODEY6`,
  `solY6Gen_isConstitutiveSolOn_and_invariant`, `isReducedODEY6_iff_exists_solY6Gen`:
  closed-form traveling-wave family for arbitrary `n` and complete classification for `0 < n`.
- `solY6N1P6`, `solY6N1Q6`, `solY6N1Sigma`, `solY6N1U`, `solY6N1P6_algebraic_root_iff`,
  `solY6N1_isReducedODEY6`, `solY6N1_isConstitutiveSolOn_and_invariant`,
  `solY6N1_subsonic_witness`:
  speed-locked traveling-wave branches for `n = 1`, exact real-root characterization, and
  explicit non-degenerate subsonic wave witness (`μ = 1 / 2`).

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v1`):
- Section 5: `\label{sigma-u-case2}`,
  `\label{reduce-ode2a-case2}`.
- Section 5.1: `\label{sol-genX-case2}`, `\label{sigma-u-genX-Final-Case2}`.
- Section 5.2: `\label{sol2-genX-case2-n1}`, `\label{sigma-u-genX-Final-Case2-n1}`.
- Table 3: row for `Y₆`.

## Formalization Notes

None for Section 5.
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff

/-! ### 1. Traveling-Wave Similarity Variable, `Y₆` Invariance, and Characteristic Reduction -/

/-- Invariant surface condition for `Y₆ = canonY6 mu`:
`μ σ_y + σ_t = 0` and `μ u_y + u_t = 0`. -/
theorem isGroupInvariantOn_canonY6_iff {mu : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ} :
    IsGroupInvariantOn (toPointField (canonY6 mu)) Ω σ u ↔
      ∀ p ∈ Ω,
        mu * partialFst σ p + partialSnd σ p = 0 ∧
          mu * partialFst u p + partialSnd u p = 0 := by
  simp only [isGroupInvariantOn_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [(toPointField_canon_eq 0 mu ![p.1, p.2, σ p, u p]).2.2.2.2.2.1]; simp

/-- Traveling-wave similarity variable `ψ₄(y, t) = y - μ t` for `Y₆`. -/
def psi4 (mu : ℝ) (p : ℝ × ℝ) : ℝ := p.1 - mu * p.2
/-- Function-level definitional equation for `psi4`. -/
theorem psi4_def (mu : ℝ) : psi4 mu = fun p : ℝ × ℝ ↦ p.1 - mu * p.2 := by rfl
/-- Pointwise evaluation of `psi4`. -/
@[simp] theorem psi4_apply (mu : ℝ) (p : ℝ × ℝ) : psi4 mu p = p.1 - mu * p.2 := by rfl

/-- Traveling-wave stress ansatz `σ(y, t) = P₆(y - μ t)` for `Y₆`. -/
def ansatzY6Sigma (mu : ℝ) (P₆ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := P₆ (psi4 mu p)
/-- Function-level definitional equation for `ansatzY6Sigma`. -/
theorem ansatzY6Sigma_def (mu : ℝ) (P₆ : ℝ → ℝ) :
    ansatzY6Sigma mu P₆ = fun p : ℝ × ℝ ↦ P₆ (psi4 mu p) := by rfl
/-- Pointwise evaluation of `ansatzY6Sigma`. -/
@[simp] theorem ansatzY6Sigma_apply (mu : ℝ) (P₆ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY6Sigma mu P₆ p = P₆ (psi4 mu p) := by rfl

/-- Traveling-wave displacement ansatz `u(y, t) = Q₆(y - μ t)` for `Y₆`. -/
def ansatzY6U (mu : ℝ) (Q₆ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Q₆ (psi4 mu p)
/-- Function-level definitional equation for `ansatzY6U`. -/
theorem ansatzY6U_def (mu : ℝ) (Q₆ : ℝ → ℝ) :
    ansatzY6U mu Q₆ = fun p : ℝ × ℝ ↦ Q₆ (psi4 mu p) := by rfl
/-- Pointwise evaluation of `ansatzY6U`. -/
@[simp] theorem ansatzY6U_apply (mu : ℝ) (Q₆ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY6U mu Q₆ p = Q₆ (psi4 mu p) := by rfl

private lemma partial_comp_psi4 {mu : ℝ} {F : ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F (psi4 mu p)) :
    partialFst (fun q ↦ F (psi4 mu q)) p = deriv F (psi4 mu p) ∧
      partialSnd (fun q ↦ F (psi4 mu q)) p = -mu * deriv F (psi4 mu p) := by
  have hdf : HasDerivAt (fun y : ℝ ↦ psi4 mu (y, p.2)) 1 p.1 :=
    (hasDerivAt_id' p.1).sub_const (mu * p.2)
  have hds : HasDerivAt (fun t : ℝ ↦ psi4 mu (p.1, t)) (-mu) p.2 :=
    (((hasDerivAt_id' p.2).const_mul mu).const_sub p.1).congr_deriv (by ring)
  exact ⟨by rw [partialFst_def]; exact ((hF.hasDerivAt.comp p.1 hdf).congr_deriv (mul_one _)).deriv,
    by rw [partialSnd_def]; exact ((hF.hasDerivAt.comp p.2 hds).congr_deriv (by ring)).deriv⟩

private lemma differentiableAt_deriv_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    DifferentiableAt ℝ (deriv f) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp
    (hf.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero x

/-- On any planar set `Ω`, `(ansatzY6Sigma mu P₆, ansatzY6U mu Q₆)` satisfies `Y₆` group
invariance whenever `P₆` and `Q₆` are `C¹` along `psi4 mu '' Ω`. -/
theorem ansatzY6_isGroupInvariantOn {mu : ℝ} {Ω : Set (ℝ × ℝ)} {P₆ Q₆ : ℝ → ℝ}
    (hP₆ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₆ (psi4 mu p))
    (hQ₆ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Q₆ (psi4 mu p)) :
    IsGroupInvariantOn (toPointField (canonY6 mu)) Ω
      (ansatzY6Sigma mu P₆) (ansatzY6U mu Q₆) := by
  rw [isGroupInvariantOn_canonY6_iff]; intro p hp
  rcases partial_comp_psi4 ((hP₆ p hp).differentiableAt one_ne_zero) with ⟨hσy, hσt⟩
  rcases partial_comp_psi4 ((hQ₆ p hp).differentiableAt one_ne_zero) with ⟨huy, hut⟩
  rw [ansatzY6Sigma_def, ansatzY6U_def, hσy, hσt, huy, hut]
  exact ⟨by ring, by ring⟩

/-- Global `Y₆` group invariance of `(ansatzY6Sigma mu P₆, ansatzY6U mu Q₆)` on `ℝ × ℝ` for `C¹`
profiles `P₆, Q₆ : ℝ → ℝ`. -/
theorem isGroupInvariantOn_ansatzY6 {mu : ℝ} {P₆ Q₆ : ℝ → ℝ}
    (hP₆ : ContDiff ℝ 1 P₆) (hQ₆ : ContDiff ℝ 1 Q₆) :
    IsGroupInvariantOn (toPointField (canonY6 mu)) Set.univ
      (ansatzY6Sigma mu P₆) (ansatzY6U mu Q₆) :=
  ansatzY6_isGroupInvariantOn (fun _ _ ↦ hP₆.contDiffAt) (fun _ _ ↦ hQ₆.contDiffAt)

private lemma eq_along_char_aux {mu : ℝ} {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F Ω)
    (hinv : ∀ p ∈ Ω, mu * partialFst F p + partialSnd F p = 0)
    {y₀ t₀ s : ℝ} (h0 : (y₀, t₀) ∈ Ω) (hs : (y₀ + mu * s, t₀ + s) ∈ Ω) :
    F (y₀ + mu * s, t₀ + s) = F (y₀, t₀) := by
  let γ : ℝ → ℝ × ℝ := fun r ↦ (y₀ + mu * r, t₀ + r)
  let S : Set ℝ := {r : ℝ | γ r ∈ Ω}
  have hS_open : IsOpen S := hΩ.preimage ((continuous_const.add
    (continuous_const.mul continuous_id)).prodMk (continuous_const.add continuous_id))
  have hS_conv : Convex ℝ S := fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ by
    have hγ : γ (a * r₁ + b * r₂) = a • γ r₁ + b • γ r₂ := by
      ext <;> simp [γ] <;> [linear_combination -y₀ * hab; linear_combination -t₀ * hab]
    change γ (a * r₁ + b * r₂) ∈ Ω; rw [hγ]; exact hΩc hr₁ hr₂ ha hb hab
  have hd : ∀ r ∈ S, HasDerivAt (fun τ ↦ F (γ τ)) 0 r := fun r hr ↦ by
    have hx : HasDerivAt (fun τ : ℝ ↦ y₀ + mu * τ) mu r :=
      (((hasDerivAt_id' r).const_mul mu).const_add y₀).congr_deriv (mul_one mu)
    have ht : HasDerivAt (fun τ : ℝ ↦ t₀ + τ) 1 r := (hasDerivAt_id' r).const_add t₀
    refine (hasDerivAt_comp_curve hΩ hF hr hx ht).congr_deriv ?_
    simpa only [smul_eq_mul, one_mul] using hinv (γ r) hr
  have h0S : (0 : ℝ) ∈ S := by simpa [S, γ] using h0
  simpa [γ] using hS_open.is_const_of_deriv_eq_zero hS_conv.isPreconnected (f := fun τ ↦ F (γ τ))
    (fun r hr ↦ (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hd r hr).deriv) (hs : s ∈ S) h0S

/-- Characteristic constancy on any open convex planar domain `Ω`: every `C¹` pair `(σ, u)`
satisfying `Y₆` group invariance on `Ω` is constant along characteristic segments
`s ↦ (y₀ + μ s, t₀ + s)` inside `Ω`. -/
theorem eq_along_characteristic_of_canonY6_convex {mu : ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) {σ u : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 1 σ Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hinv : IsGroupInvariantOn (toPointField (canonY6 mu)) Ω σ u)
    {y₀ t₀ s : ℝ} (h0 : (y₀, t₀) ∈ Ω) (hs : (y₀ + mu * s, t₀ + s) ∈ Ω) :
    σ (y₀ + mu * s, t₀ + s) = σ (y₀, t₀) ∧ u (y₀ + mu * s, t₀ + s) = u (y₀, t₀) := by
  rw [isGroupInvariantOn_canonY6_iff] at hinv
  exact ⟨eq_along_char_aux hΩ hΩc hσ (fun p hp ↦ (hinv p hp).1) h0 hs,
    eq_along_char_aux hΩ hΩc hu (fun p hp ↦ (hinv p hp).2) h0 hs⟩

/-- Characteristic constancy on any open convex rectangle `I ×ˢ J`: every `C¹` pair `(σ, u)`
satisfying `Y₆` group invariance on `I ×ˢ J` is constant along characteristics inside `I ×ˢ J`. -/
theorem eq_along_characteristic_of_canonY6_rect {mu : ℝ} {I J : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {σ u : ℝ × ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (I ×ˢ J)) (hu : ContDiffOn ℝ 1 u (I ×ˢ J))
    (hinv : IsGroupInvariantOn (toPointField (canonY6 mu)) (I ×ˢ J) σ u)
    {y₀ t₀ s : ℝ} (h0 : (y₀, t₀) ∈ I ×ˢ J) (hs : (y₀ + mu * s, t₀ + s) ∈ I ×ˢ J) :
    σ (y₀ + mu * s, t₀ + s) = σ (y₀, t₀) ∧ u (y₀ + mu * s, t₀ + s) = u (y₀, t₀) :=
  eq_along_characteristic_of_canonY6_convex (hI.prod hJ) (hIc.prod hJc) hσ hu hinv h0 hs

/-- Explicit global similarity reconstruction on `ℝ × ℝ`: any `C¹` pair `(σ, u)` invariant under
`Y₆ = canonY6 mu` equals `(ansatzY6Sigma mu (σ(·, 0)), ansatzY6U mu (u(·, 0)))`. -/
theorem canonY6_eq_ansatzY6_of_invariant {mu : ℝ} {σ u : ℝ × ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hu : ContDiff ℝ 1 u)
    (hinv : IsGroupInvariantOn (toPointField (canonY6 mu)) Set.univ σ u) :
    σ = ansatzY6Sigma mu (fun ψ ↦ σ (ψ, 0)) ∧
      u = ansatzY6U mu (fun ψ ↦ u (ψ, 0)) := by
  have hchar := fun y t ↦ eq_along_characteristic_of_canonY6_convex isOpen_univ convex_univ
    hσ.contDiffOn hu.contDiffOn hinv (y₀ := y - mu * t) (t₀ := 0) (s := t)
    (mem_univ _) (mem_univ _)
  exact ⟨by ext ⟨y, t⟩; simpa [sub_add_cancel] using (hchar y t).1,
    by ext ⟨y, t⟩; simpa [sub_add_cancel] using (hchar y t).2⟩

/-- Global characterization of `C¹` `Y₆`-invariant fields on `ℝ × ℝ`: `(σ, u)` is invariant under
`canonY6 mu` if and only if it is of traveling-wave form `(P₆(y - μ t), Q₆(y - μ t))` for `C¹`
profiles `P₆, Q₆ : ℝ → ℝ`. -/
theorem isGroupInvariantOn_canonY6_univ_iff {mu : ℝ} {σ u : ℝ × ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hu : ContDiff ℝ 1 u) :
    IsGroupInvariantOn (toPointField (canonY6 mu)) Set.univ σ u ↔
      ∃ P₆ Q₆ : ℝ → ℝ,
        ContDiff ℝ 1 P₆ ∧ ContDiff ℝ 1 Q₆ ∧
          σ = ansatzY6Sigma mu P₆ ∧ u = ansatzY6U mu Q₆ := by
  refine ⟨fun hinv ↦ ?_,
    fun ⟨P₆, Q₆, hP₆, hQ₆, h1, h2⟩ ↦ h1 ▸ h2 ▸ isGroupInvariantOn_ansatzY6 hP₆ hQ₆⟩
  rcases canonY6_eq_ansatzY6_of_invariant hσ hu hinv with ⟨hσ_eq, hu_eq⟩
  have hinj : ContDiff ℝ 1 (fun ψ : ℝ ↦ (ψ, (0 : ℝ))) := contDiff_id.prodMk contDiff_const
  exact ⟨fun ψ ↦ σ (ψ, 0), fun ψ ↦ u (ψ, 0), hσ.comp hinj, hu.comp hinj, hσ_eq, hu_eq⟩

/-! ### 2. Reduced ODE System, Decoupled Equation, and Constancy for `n > 0` -/

/-- Reduced traveling-wave ODE system for `(P₆, Q₆)` associated with `Y₆ = μ ∂_y + ∂_t` (`β = 1`):
`P₆ ∈ C¹(ℝ)`, `Q₆ ∈ C²(ℝ)`, `δ Q₆' - P₆ (1 + P₆²)^n = 0`, and `δ μ² Q₆'' - P₆' = 0`. -/
def IsReducedODEY6 (δ mu n : ℝ) (P₆ Q₆ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 P₆ ∧ ContDiff ℝ 2 Q₆ ∧
    ∀ ψ : ℝ,
      δ * deriv Q₆ ψ - P₆ ψ * (1 + P₆ ψ ^ 2) ^ n = 0 ∧
        δ * mu ^ 2 * deriv (deriv Q₆) ψ - deriv P₆ ψ = 0

/-- Function-level definitional equation for `IsReducedODEY6`. -/
theorem isReducedODEY6_def (δ mu n : ℝ) :
    IsReducedODEY6 δ mu n = fun P₆ Q₆ : ℝ → ℝ ↦
      ContDiff ℝ 1 P₆ ∧ ContDiff ℝ 2 Q₆ ∧
        ∀ ψ : ℝ,
          δ * deriv Q₆ ψ - P₆ ψ * (1 + P₆ ψ ^ 2) ^ n = 0 ∧
            δ * mu ^ 2 * deriv (deriv Q₆) ψ - deriv P₆ ψ = 0 := by rfl

/-- Explicit characterization of `IsReducedODEY6`. -/
@[simp] theorem isReducedODEY6_iff {δ mu n : ℝ} {P₆ Q₆ : ℝ → ℝ} :
    IsReducedODEY6 δ mu n P₆ Q₆ ↔
      ContDiff ℝ 1 P₆ ∧ ContDiff ℝ 2 Q₆ ∧
        ∀ ψ : ℝ,
          δ * deriv Q₆ ψ - P₆ ψ * (1 + P₆ ψ ^ 2) ^ n = 0 ∧
            δ * mu ^ 2 * deriv (deriv Q₆) ψ - deriv P₆ ψ = 0 := Iff.rfl

private lemma partialSnd_partialSnd_ansatzY6U {mu : ℝ} {Q₆ : ℝ → ℝ} (hQ₆ : ContDiff ℝ 2 Q₆)
    (p : ℝ × ℝ) :
    partialSnd (partialSnd (ansatzY6U mu Q₆)) p = mu ^ 2 * deriv (deriv Q₆) (psi4 mu p) := by
  have hut_eq : partialSnd (ansatzY6U mu Q₆) = fun q ↦ -mu * deriv Q₆ (psi4 mu q) := funext
    fun q ↦ (partial_comp_psi4 ((hQ₆.of_le (by norm_num)).differentiable one_ne_zero _)).2
  have hds : HasDerivAt (fun t : ℝ ↦ psi4 mu (p.1, t)) (-mu) p.2 :=
    (((hasDerivAt_id' p.2).const_mul mu).const_sub p.1).congr_deriv (by ring)
  have hc := (differentiableAt_deriv_of_contDiff2 hQ₆ (psi4 mu p)).hasDerivAt.comp p.2 hds
  rw [hut_eq, partialSnd_def]
  exact ((hc.const_mul (-mu)).congr_deriv (by ring)).deriv

/-- Equivalence between global classical solutions of the constitutive PDE system (`β = 1`,
`δ ≠ 0`) of traveling-wave form `(ansatzY6Sigma mu P₆, ansatzY6U mu Q₆)` and solutions `(P₆, Q₆)`
of the reduced ODE system `IsReducedODEY6 δ mu n`. -/
theorem isConstitutiveSolOn_ansatzY6_iff {δ mu n : ℝ} {P₆ Q₆ : ℝ → ℝ} (hδ : δ ≠ 0) :
    IsConstitutiveSolOn δ 1 n Set.univ (ansatzY6Sigma mu P₆) (ansatzY6U mu Q₆) ↔
      IsReducedODEY6 δ mu n P₆ Q₆ := by
  have hpsi_cd : ∀ k : WithTop ℕ∞, ContDiff ℝ k (psi4 mu) := fun _ ↦
    contDiff_fst.sub (contDiff_const.mul contDiff_snd)
  have hinj : ∀ k : WithTop ℕ∞, ContDiff ℝ k (fun ψ : ℝ ↦ (ψ, (0 : ℝ))) := fun _ ↦
    contDiff_id.prodMk contDiff_const
  refine ⟨fun hsol ↦ ?_, fun ⟨hP₆, hQ₆, hode⟩ ↦ ?_⟩
  · rcases isConstitutiveSolOn_iff.mp hsol with ⟨-, -, hσ_on, hu_on, hpde⟩
    have hP₆ : ContDiff ℝ 1 P₆ := by
      simpa [Function.comp_def] using (contDiffOn_univ.mp hσ_on).comp (hinj 1)
    have hQ₆ : ContDiff ℝ 2 Q₆ := by
      simpa [Function.comp_def] using (contDiffOn_univ.mp hu_on).comp (hinj 2)
    refine ⟨hP₆, hQ₆, fun ψ ↦ ?_⟩
    let p : ℝ × ℝ := (ψ, 0)
    have hp_psi : psi4 mu p = ψ := by simp [p]
    rcases hpde p (mem_univ p) with ⟨he1, he2⟩
    rw [ansatzY6Sigma_def, (partial_comp_psi4 (hP₆.differentiable one_ne_zero (psi4 mu p))).1,
      partialSnd_partialSnd_ansatzY6U hQ₆ p, hp_psi] at he1
    rw [ansatzY6U_def,
      (partial_comp_psi4 ((hQ₆.of_le (by norm_num)).differentiable one_ne_zero (psi4 mu p))).1,
      ansatzY6Sigma_apply, hp_psi] at he2
    have hm2 := congr_arg (δ * ·) he2; field_simp [hδ] at hm2
    exact ⟨by linarith, by linarith⟩
  · refine isConstitutiveSolOn_iff.mpr ⟨isOpen_univ, hδ, (hP₆.comp (hpsi_cd 1)).contDiffOn,
      (hQ₆.comp (hpsi_cd 2)).contDiffOn, fun p _ ↦ ?_⟩
    rcases hode (psi4 mu p) with ⟨h1, h2⟩
    rw [ansatzY6Sigma_def, (partial_comp_psi4 (hP₆.differentiable one_ne_zero _)).1,
      partialSnd_partialSnd_ansatzY6U hQ₆ p, ansatzY6U_def,
      (partial_comp_psi4 ((hQ₆.of_le (by norm_num)).differentiable one_ne_zero _)).1]
    exact ⟨by linarith, by field_simp [hδ]; linarith⟩

/-- Complete global symmetry reduction theorem for `Y₆ = canonY6 mu` on `ℝ × ℝ`: `(σ, u)` is a
`Y₆`-invariant classical solution of the constitutive PDE system (`β = 1`) on `ℝ × ℝ` if and only
if `δ ≠ 0` and `(σ, u) = (ansatzY6Sigma mu P₆, ansatzY6U mu Q₆)` for a solution `(P₆, Q₆)` of
`IsReducedODEY6 δ mu n`. -/
theorem isConstitutiveSolOn_canonY6_iff {δ mu n : ℝ} {σ u : ℝ × ℝ → ℝ} :
    IsConstitutiveSolOn δ 1 n Set.univ σ u ∧
        IsGroupInvariantOn (toPointField (canonY6 mu)) Set.univ σ u ↔
      δ ≠ 0 ∧ ∃ P₆ Q₆ : ℝ → ℝ,
        IsReducedODEY6 δ mu n P₆ Q₆ ∧ σ = ansatzY6Sigma mu P₆ ∧ u = ansatzY6U mu Q₆ := by
  refine ⟨fun ⟨hsol, hinv⟩ ↦ ?_, ?_⟩
  · rcases isConstitutiveSolOn_iff.mp hsol with ⟨-, hδ, hσ_on, hu_on, -⟩
    rcases canonY6_eq_ansatzY6_of_invariant (contDiffOn_univ.mp hσ_on)
      ((contDiffOn_univ.mp hu_on).of_le (by norm_num)) hinv with ⟨hσ_eq, hu_eq⟩
    rw [hσ_eq, hu_eq] at hsol
    exact ⟨hδ, _, _, (isConstitutiveSolOn_ansatzY6_iff hδ).mp hsol, hσ_eq, hu_eq⟩
  · rintro ⟨hδ, P₆, Q₆, hred, rfl, rfl⟩
    exact ⟨(isConstitutiveSolOn_ansatzY6_iff hδ).mpr hred,
      isGroupInvariantOn_ansatzY6 hred.1 (hred.2.1.of_le (by norm_num))⟩

/-- Differentiating the first reduced `Y₆` ODE `δ Q₆' - P₆ (1 + P₆²)^n = 0` yields
`δ Q₆'' = (P₆ (1 + P₆²)^n)'`. -/
theorem reduce_ode1a_case2 {δ n : ℝ} {P₆ Q₆ : ℝ → ℝ}
    (hode1 : ∀ ψ : ℝ, δ * deriv Q₆ ψ - P₆ ψ * (1 + P₆ ψ ^ 2) ^ n = 0) (ψ : ℝ) :
    δ * deriv (deriv Q₆) ψ = deriv (fun s ↦ P₆ s * (1 + P₆ s ^ 2) ^ n) ψ := by
  have heq : (fun s ↦ P₆ s * (1 + P₆ s ^ 2) ^ n) = fun s ↦ δ * deriv Q₆ s := by
    ext s; linarith [hode1 s]
  rw [heq, deriv_const_mul_field]

/-- Chain-rule expansion of `(P₆ (1 + P₆²)^n)'(ψ)` for a function `P₆` differentiable at `ψ`. -/
theorem deriv_constitutivePhi_comp (n : ℝ) {P₆ : ℝ → ℝ} {ψ : ℝ}
    (hP₆ : DifferentiableAt ℝ P₆ ψ) :
    deriv (fun s ↦ P₆ s * (1 + P₆ s ^ 2) ^ n) ψ =
      deriv P₆ ψ * ((1 + P₆ ψ ^ 2) ^ n + 2 * n * P₆ ψ ^ 2 * (1 + P₆ ψ ^ 2) ^ (n - 1)) := by
  have hcomp : HasDerivAt (fun s ↦ constitutivePhi n (P₆ s))
      (((1 + (2 * n + 1) * P₆ ψ ^ 2) * (1 + P₆ ψ ^ 2) ^ (n - 1)) * deriv P₆ ψ) ψ :=
    (constitutivePhi_hasDerivAt n (P₆ ψ)).comp ψ hP₆.hasDerivAt
  have hpos : 0 < 1 + P₆ ψ ^ 2 := by positivity
  have hpow : (1 + P₆ ψ ^ 2) ^ n = (1 + P₆ ψ ^ 2) * (1 + P₆ ψ ^ 2) ^ (n - 1) := by
    rw [show (1 + P₆ ψ ^ 2) * (1 + P₆ ψ ^ 2) ^ (n - 1) =
      (1 + P₆ ψ ^ 2) ^ (1 : ℝ) * (1 + P₆ ψ ^ 2) ^ (n - 1) by rw [Real.rpow_one],
      ← Real.rpow_add hpos]
    congr 1; ring
  simp_rw [← constitutivePhi_apply n]
  rw [hcomp.deriv, hpow]; ring

/-- Decoupled nonlinear ODE for `P₆` under `IsReducedODEY6 δ mu n P₆ Q₆`:
`μ² (P₆ (1 + P₆²)^n)' - P₆' = P₆' (μ² (1 + P₆²)^n + 2 n μ² P₆² (1 + P₆²)^{n - 1} - 1) = 0`,
splitting pointwise into `P₆'(ψ) = 0` or annihilation of the algebraic factor. -/
theorem reduce_ode2a_case2 {δ mu n : ℝ} {P₆ Q₆ : ℝ → ℝ}
    (h : IsReducedODEY6 δ mu n P₆ Q₆) (ψ : ℝ) :
    mu ^ 2 * deriv (fun s ↦ P₆ s * (1 + P₆ s ^ 2) ^ n) ψ - deriv P₆ ψ = 0 ∧
      deriv P₆ ψ *
        (mu ^ 2 * (1 + P₆ ψ ^ 2) ^ n +
          2 * n * mu ^ 2 * P₆ ψ ^ 2 * (1 + P₆ ψ ^ 2) ^ (n - 1) - 1) = 0 ∧
      (deriv P₆ ψ = 0 ∨
        mu ^ 2 * (1 + P₆ ψ ^ 2) ^ n +
          2 * n * mu ^ 2 * P₆ ψ ^ 2 * (1 + P₆ ψ ^ 2) ^ (n - 1) - 1 = 0) := by
  rcases h with ⟨hP₆, -, hode⟩
  have h1a := reduce_ode1a_case2 (fun s ↦ (hode s).1) ψ
  have hunexp : mu ^ 2 * deriv (fun s ↦ P₆ s * (1 + P₆ s ^ 2) ^ n) ψ - deriv P₆ ψ = 0 := by
    linear_combination (hode ψ).2 - mu ^ 2 * h1a
  have hfact : deriv P₆ ψ *
      (mu ^ 2 * (1 + P₆ ψ ^ 2) ^ n +
        2 * n * mu ^ 2 * P₆ ψ ^ 2 * (1 + P₆ ψ ^ 2) ^ (n - 1) - 1) = 0 := by
    have hd := deriv_constitutivePhi_comp n (hP₆.differentiable one_ne_zero ψ)
    rw [hd] at hunexp; linarith
  exact ⟨hunexp, hfact, mul_eq_zero.mp hfact⟩

private lemma strictMonoOn_ode2a_bracket {mu n : ℝ} (hmu : mu ≠ 0) (hn : 0 < n) :
    StrictMonoOn
      (fun u : ℝ ↦ mu ^ 2 * (1 + u) ^ n + 2 * n * mu ^ 2 * u * (1 + u) ^ (n - 1) - 1)
      (Ici 0) := by
  let B : ℝ → ℝ := fun u ↦ mu ^ 2 * (1 + u) ^ n + 2 * n * mu ^ 2 * u * (1 + u) ^ (n - 1) - 1
  have hB_eq : ∀ u : ℝ, 0 ≤ u →
      B u = mu ^ 2 * ((1 + (2 * n + 1) * u) * (1 + u) ^ (n - 1)) - 1 := fun u hu ↦ by
    have hpos : 0 < 1 + u := by linarith
    have hpow : (1 + u) ^ n = (1 + u) * (1 + u) ^ (n - 1) := by
      rw [show (1 + u) * (1 + u) ^ (n - 1) = (1 + u) ^ (1 : ℝ) * (1 + u) ^ (n - 1) by
        rw [Real.rpow_one], ← Real.rpow_add hpos]
      congr 1; ring
    dsimp [B]; rw [hpow]; ring
  have hB_cont : ContinuousOn B (Ici 0) := by
    refine (((continuousOn_const.add continuousOn_id).rpow_const
      fun u hu ↦ Or.inl (by simp; linarith [mem_Ici.mp hu])).const_mul (mu ^ 2) |>.add
      ((continuousOn_id.const_mul (2 * n * mu ^ 2)).mul
        ((continuousOn_const.add continuousOn_id).rpow_const
          fun u hu ↦ Or.inl (by simp; linarith [mem_Ici.mp hu])))).sub continuousOn_const
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hB_cont fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hu_pos : 0 < u := hu
  have h1u : 0 < 1 + u := by linarith
  have hev : B =ᶠ[nhds u] fun z ↦ mu ^ 2 * ((1 + (2 * n + 1) * z) * (1 + z) ^ (n - 1)) - 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with z hz using hB_eq z (le_of_lt hz)
  have hd_lin : HasDerivAt (fun z : ℝ ↦ 1 + (2 * n + 1) * z) (2 * n + 1) u := by
    simpa using ((hasDerivAt_id' u).const_mul (2 * n + 1)).const_add 1
  have hd_rpow : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ (n - 1))
      ((n - 1) * (1 + u) ^ (n - 2)) u := by
    refine (((hasDerivAt_id' u).const_add 1).rpow_const (p := n - 1) (Or.inl h1u.ne')).congr_deriv
      ?_
    rw [one_mul]; congr 2; ring
  have hpow : (1 + u) ^ (n - 1) = (1 + u) * (1 + u) ^ (n - 2) := by
    rw [show (1 + u) * (1 + u) ^ (n - 2) = (1 + u) ^ (1 : ℝ) * (1 + u) ^ (n - 2) by
      rw [Real.rpow_one], ← Real.rpow_add h1u]
    congr 1; ring
  have hdB : HasDerivAt B (mu ^ 2 * n * (3 + (2 * n + 1) * u) * (1 + u) ^ (n - 2)) u :=
    ((((hd_lin.fun_mul hd_rpow).const_mul (mu ^ 2)).sub_const 1).congr_of_eventuallyEq
      hev).congr_deriv (by rw [hpow]; ring)
  rw [hdB.deriv]
  exact mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero hmu) hn) (by nlinarith))
    (Real.rpow_pos_of_pos h1u (n - 2))

/-- Global constancy theorem for nonlinear traveling waves (`0 < n`): every `C¹` profile
`P₆ : ℝ → ℝ` solving the decoupled equation
`P₆' (μ² (1 + P₆²)^n + 2 n μ² P₆² (1 + P₆²)^{n - 1} - 1) = 0` on `ℝ` has `P₆' = 0` everywhere
and is constant on `ℝ`. -/
theorem eq_const_of_reduce_ode2a_case2 {mu n : ℝ} {P₆ : ℝ → ℝ}
    (hn : 0 < n) (hP₆ : ContDiff ℝ 1 P₆)
    (hode : ∀ ψ : ℝ,
      deriv P₆ ψ *
        (mu ^ 2 * (1 + P₆ ψ ^ 2) ^ n +
          2 * n * mu ^ 2 * P₆ ψ ^ 2 * (1 + P₆ ψ ^ 2) ^ (n - 1) - 1) = 0) :
    (∀ ψ : ℝ, deriv P₆ ψ = 0) ∧ ∀ ψ₁ ψ₂ : ℝ, P₆ ψ₁ = P₆ ψ₂ := by
  have hdP_diff : Differentiable ℝ P₆ := hP₆.differentiable one_ne_zero
  have hdP_cont : Continuous (deriv P₆) := (contDiff_one_iff_deriv.mp hP₆).2
  have hd_zero : ∀ ψ₀ : ℝ, deriv P₆ ψ₀ = 0 := fun ψ₀ ↦ by
    by_contra hd0
    let B : ℝ → ℝ :=
      fun u ↦ mu ^ 2 * (1 + u) ^ n + 2 * n * mu ^ 2 * u * (1 + u) ^ (n - 1) - 1
    have hB0 : ∀ ψ : ℝ, deriv P₆ ψ ≠ 0 → B (P₆ ψ ^ 2) = 0 :=
      fun ψ hne ↦ (mul_eq_zero.mp (hode ψ)).resolve_left hne
    have hmu : mu ≠ 0 := fun hmu0 ↦ by have hb := hB0 ψ₀ hd0; simp [B, hmu0] at hb
    have hinj := (strictMonoOn_ode2a_bracket hmu hn).injOn
    have hU : IsOpen {ψ : ℝ | deriv P₆ ψ ≠ 0} := isOpen_ne_fun hdP_cont continuous_const
    have hev_sq : (fun ψ ↦ P₆ ψ ^ 2) =ᶠ[nhds ψ₀] fun _ ↦ P₆ ψ₀ ^ 2 := by
      filter_upwards [hU.mem_nhds hd0] with ψ hψ
      exact hinj (sq_nonneg _) (sq_nonneg _)
        (show B (P₆ ψ ^ 2) = B (P₆ ψ₀ ^ 2) by rw [hB0 ψ hψ, hB0 ψ₀ hd0])
    have hd_sq1 : HasDerivAt (fun ψ ↦ P₆ ψ ^ 2) (2 * P₆ ψ₀ * deriv P₆ ψ₀) ψ₀ := by
      simpa only [sq] using
        (((hdP_diff ψ₀).hasDerivAt.fun_mul (hdP_diff ψ₀).hasDerivAt).congr_deriv (by ring))
    have hd_sq0 : HasDerivAt (fun ψ ↦ P₆ ψ ^ 2) 0 ψ₀ :=
      (hasDerivAt_const ψ₀ (P₆ ψ₀ ^ 2)).congr_of_eventuallyEq hev_sq
    have hmul0 : 2 * P₆ ψ₀ * deriv P₆ ψ₀ = 0 := hd_sq1.unique hd_sq0
    have hP0 : P₆ ψ₀ = 0 := by
      rcases mul_eq_zero.mp hmul0 with h2p | hd0'
      · linarith
      · exact absurd hd0' hd0
    have hev_P : P₆ =ᶠ[nhds ψ₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev_sq] with ψ hψ
      rw [hP0, zero_pow two_ne_zero] at hψ
      exact sq_eq_zero_iff.mp hψ
    exact hd0 ((hasDerivAt_const ψ₀ (0 : ℝ)).congr_of_eventuallyEq hev_P).deriv
  exact ⟨hd_zero, fun ψ₁ ψ₂ ↦ is_const_of_deriv_eq_zero hdP_diff hd_zero ψ₁ ψ₂⟩

/-! ### 3. Section 5.1: Closed-Form Traveling Waves for Arbitrary `n` -/

/-- Constant reduced stress profile `P₆(ψ₄) = C₁₁` for `Y₆` (arbitrary `n`). -/
def solY6GenP6 (C₁₁ : ℝ) (_ψ : ℝ) : ℝ := C₁₁
/-- Function-level definitional equation for `solY6GenP6`. -/
theorem solY6GenP6_def (C₁₁ : ℝ) : solY6GenP6 C₁₁ = fun _ : ℝ ↦ C₁₁ := by rfl
/-- Pointwise evaluation of `solY6GenP6`. -/
@[simp] theorem solY6GenP6_apply (C₁₁ ψ : ℝ) : solY6GenP6 C₁₁ ψ = C₁₁ := by rfl

/-- Affine reduced displacement profile `Q₆(ψ₄) = (1 / δ) C₁₁ (1 + C₁₁²)^n ψ₄ + C₁₂` for `Y₆`
(arbitrary `n`). -/
noncomputable def solY6GenQ6 (δ n C₁₁ C₁₂ : ℝ) (ψ : ℝ) : ℝ :=
  (1 / δ) * C₁₁ * (1 + C₁₁ ^ 2) ^ n * ψ + C₁₂
/-- Function-level definitional equation for `solY6GenQ6`. -/
theorem solY6GenQ6_def (δ n C₁₁ C₁₂ : ℝ) :
    solY6GenQ6 δ n C₁₁ C₁₂ = fun ψ : ℝ ↦ (1 / δ) * C₁₁ * (1 + C₁₁ ^ 2) ^ n * ψ + C₁₂ := by rfl
/-- Pointwise evaluation of `solY6GenQ6`. -/
@[simp] theorem solY6GenQ6_apply (δ n C₁₁ C₁₂ ψ : ℝ) :
    solY6GenQ6 δ n C₁₁ C₁₂ ψ = (1 / δ) * C₁₁ * (1 + C₁₁ ^ 2) ^ n * ψ + C₁₂ := by rfl

/-- Closed-form traveling-wave stress field `σ(y, t) = C₁₁` for `Y₆` (arbitrary `n`). -/
def solY6GenSigma (C₁₁ : ℝ) (_p : ℝ × ℝ) : ℝ := C₁₁
/-- Function-level definitional equation for `solY6GenSigma`. -/
theorem solY6GenSigma_def (C₁₁ : ℝ) : solY6GenSigma C₁₁ = fun _ : ℝ × ℝ ↦ C₁₁ := by rfl
/-- Pointwise evaluation of `solY6GenSigma`. -/
@[simp] theorem solY6GenSigma_apply (C₁₁ : ℝ) (p : ℝ × ℝ) : solY6GenSigma C₁₁ p = C₁₁ := by rfl

/-- Closed-form traveling-wave displacement field
`u(y, t) = (1 / δ) C₁₁ (1 + C₁₁²)^n (y - μ t) + C₁₂` for `Y₆` (arbitrary `n`). -/
noncomputable def solY6GenU (δ mu n C₁₁ C₁₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / δ) * C₁₁ * (1 + C₁₁ ^ 2) ^ n * (p.1 - mu * p.2) + C₁₂
/-- Function-level definitional equation for `solY6GenU`. -/
theorem solY6GenU_def (δ mu n C₁₁ C₁₂ : ℝ) :
    solY6GenU δ mu n C₁₁ C₁₂ =
      fun p : ℝ × ℝ ↦ (1 / δ) * C₁₁ * (1 + C₁₁ ^ 2) ^ n * (p.1 - mu * p.2) + C₁₂ := by rfl
/-- Pointwise evaluation of `solY6GenU`. -/
@[simp] theorem solY6GenU_apply (δ mu n C₁₁ C₁₂ : ℝ) (p : ℝ × ℝ) :
    solY6GenU δ mu n C₁₁ C₁₂ p =
      (1 / δ) * C₁₁ * (1 + C₁₁ ^ 2) ^ n * (p.1 - mu * p.2) + C₁₂ := by rfl

/-- Agreement between `(solY6GenSigma, solY6GenU)` and the `Y₆` similarity ansatz evaluated on
`(solY6GenP6, solY6GenQ6)`. -/
theorem solY6Gen_eq_ansatzY6 (δ mu n C₁₁ C₁₂ : ℝ) :
    solY6GenSigma C₁₁ = ansatzY6Sigma mu (solY6GenP6 C₁₁) ∧
      solY6GenU δ mu n C₁₁ C₁₂ = ansatzY6U mu (solY6GenQ6 δ n C₁₁ C₁₂) := ⟨rfl, rfl⟩

/-- For `δ ≠ 0`, `(solY6GenP6 C₁₁, solY6GenQ6 δ n C₁₁ C₁₂)` solves the reduced `Y₆` ODE system
for every wave speed `μ` and exponent `n`. -/
theorem solY6Gen_isReducedODEY6 {δ mu n C₁₁ C₁₂ : ℝ} (hδ : δ ≠ 0) :
    IsReducedODEY6 δ mu n (solY6GenP6 C₁₁) (solY6GenQ6 δ n C₁₁ C₁₂) := by
  let a : ℝ := (1 / δ) * C₁₁ * (1 + C₁₁ ^ 2) ^ n
  have hdQ : deriv (solY6GenQ6 δ n C₁₁ C₁₂) = fun _ ↦ a := funext fun ψ ↦
    ((((hasDerivAt_id' ψ).const_mul a).add_const C₁₂).congr_deriv (mul_one a)).deriv
  refine ⟨contDiff_const, (contDiff_const.mul contDiff_id).add contDiff_const, fun ψ ↦ ?_⟩
  rw [hdQ, deriv_const ψ a, solY6GenP6_def, deriv_const ψ C₁₁]
  exact ⟨by dsimp [a]; field_simp [hδ]; ring, by ring⟩

/-- Global `Y₆`-invariant traveling-wave solution `(solY6GenSigma C₁₁, solY6GenU δ mu n C₁₁ C₁₂)`
of the constitutive PDE system on `ℝ × ℝ` for arbitrary `n` and `δ ≠ 0`. -/
theorem solY6Gen_isConstitutiveSolOn_and_invariant {δ mu n C₁₁ C₁₂ : ℝ} (hδ : δ ≠ 0) :
    IsConstitutiveSolOn δ 1 n Set.univ (solY6GenSigma C₁₁) (solY6GenU δ mu n C₁₁ C₁₂) ∧
      IsGroupInvariantOn (toPointField (canonY6 mu)) Set.univ
        (solY6GenSigma C₁₁) (solY6GenU δ mu n C₁₁ C₁₂) :=
  ⟨(isConstitutiveSolOn_ansatzY6_iff hδ).mpr (solY6Gen_isReducedODEY6 hδ),
    isGroupInvariantOn_ansatzY6 contDiff_const
      ((contDiff_const.mul contDiff_id).add contDiff_const)⟩

/-- Complete classification of reduced `Y₆` solutions for `0 < n` and `δ ≠ 0`: `(P₆, Q₆)` solves
`IsReducedODEY6 δ mu n` if and only if `(P₆, Q₆) = (solY6GenP6 C₁₁, solY6GenQ6 δ n C₁₁ C₁₂)` for
some integration constants `C₁₁, C₁₂ : ℝ`. -/
theorem isReducedODEY6_iff_exists_solY6Gen {δ mu n : ℝ} {P₆ Q₆ : ℝ → ℝ}
    (hδ : δ ≠ 0) (hn : 0 < n) :
    IsReducedODEY6 δ mu n P₆ Q₆ ↔
      ∃ C₁₁ C₁₂ : ℝ, P₆ = solY6GenP6 C₁₁ ∧ Q₆ = solY6GenQ6 δ n C₁₁ C₁₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨C₁₁, C₁₂, h1, h2⟩ ↦ h1 ▸ h2 ▸ solY6Gen_isReducedODEY6 hδ⟩
  have hconst := (eq_const_of_reduce_ode2a_case2 hn h.1
    (fun ψ ↦ (reduce_ode2a_case2 h ψ).2.1)).2
  let C₁₁ := P₆ 0
  have hP_eq : ∀ ψ : ℝ, P₆ ψ = C₁₁ := fun ψ ↦ hconst ψ 0
  let a : ℝ := (1 / δ) * C₁₁ * (1 + C₁₁ ^ 2) ^ n
  have hdQ_diff : Differentiable ℝ Q₆ := (h.2.1.of_le (by norm_num)).differentiable one_ne_zero
  have hd_diff : ∀ ψ : ℝ, deriv (fun s ↦ Q₆ s - a * s) ψ = 0 := fun ψ ↦ by
    have h1 := (h.2.2 ψ).1; rw [hP_eq ψ] at h1
    have hd1 : HasDerivAt (fun s ↦ Q₆ s - a * s) (deriv Q₆ ψ - a) ψ :=
      (hdQ_diff ψ).hasDerivAt.fun_sub (((hasDerivAt_id' ψ).const_mul a).congr_deriv (mul_one a))
    rw [hd1.deriv]; dsimp [a]; field_simp [hδ]; linarith
  have hQ_const := is_const_of_deriv_eq_zero
    (hdQ_diff.sub (differentiable_id.const_mul a)) hd_diff
  refine ⟨C₁₁, Q₆ 0, funext hP_eq, funext fun ψ ↦ ?_⟩
  have hψ0 := hQ_const ψ 0
  simp only [Pi.sub_apply, mul_zero, sub_zero, a] at hψ0
  rw [solY6GenQ6_apply]; linarith

/-! ### 4. Section 5.2: Speed-Locked Traveling Waves for `n = 1` -/

/-- Speed-locked reduced stress profile `P₆(ψ₄) = s √(1 - μ²) / (√3 μ)` (`s = ±1`) for `Y₆`
at `n = 1`. -/
noncomputable def solY6N1P6 (mu s : ℝ) (_ψ : ℝ) : ℝ :=
  s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu)
/-- Function-level definitional equation for `solY6N1P6`. -/
theorem solY6N1P6_def (mu s : ℝ) :
    solY6N1P6 mu s = fun _ : ℝ ↦ s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu) := by rfl
/-- Pointwise evaluation of `solY6N1P6`. -/
@[simp] theorem solY6N1P6_apply (mu s ψ : ℝ) :
    solY6N1P6 mu s ψ = s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu) := by rfl

/-- Speed-locked reduced displacement profile
`Q₆(ψ₄) = s (1 / δ) ((1 + 2 μ²) / (3 √3 μ³)) √(1 - μ²) ψ₄ + C₁₃` for `Y₆` at `n = 1`. -/
noncomputable def solY6N1Q6 (δ mu C₁₃ s : ℝ) (ψ : ℝ) : ℝ :=
  s * (1 / δ) * ((1 + 2 * mu ^ 2) / (3 * Real.sqrt 3 * mu ^ 3)) * Real.sqrt (1 - mu ^ 2) * ψ + C₁₃
/-- Function-level definitional equation for `solY6N1Q6`. -/
theorem solY6N1Q6_def (δ mu C₁₃ s : ℝ) :
    solY6N1Q6 δ mu C₁₃ s = fun ψ : ℝ ↦
      s * (1 / δ) * ((1 + 2 * mu ^ 2) / (3 * Real.sqrt 3 * mu ^ 3)) *
        Real.sqrt (1 - mu ^ 2) * ψ + C₁₃ := by rfl
/-- Pointwise evaluation of `solY6N1Q6`. -/
@[simp] theorem solY6N1Q6_apply (δ mu C₁₃ s ψ : ℝ) :
    solY6N1Q6 δ mu C₁₃ s ψ =
      s * (1 / δ) * ((1 + 2 * mu ^ 2) / (3 * Real.sqrt 3 * mu ^ 3)) *
        Real.sqrt (1 - mu ^ 2) * ψ + C₁₃ := by rfl

/-- Speed-locked traveling-wave stress field `σ(y, t) = s √(1 - μ²) / (√3 μ)` for `Y₆` at `n = 1`.
-/
noncomputable def solY6N1Sigma (mu s : ℝ) (_p : ℝ × ℝ) : ℝ :=
  s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu)
/-- Function-level definitional equation for `solY6N1Sigma`. -/
theorem solY6N1Sigma_def (mu s : ℝ) :
    solY6N1Sigma mu s = fun _ : ℝ × ℝ ↦ s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu) := by rfl
/-- Pointwise evaluation of `solY6N1Sigma`. -/
@[simp] theorem solY6N1Sigma_apply (mu s : ℝ) (p : ℝ × ℝ) :
    solY6N1Sigma mu s p = s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu) := by rfl

/-- Speed-locked traveling-wave displacement field
`u(y, t) = s (1 / δ) ((1 + 2 μ²) / (3 √3 μ³)) √(1 - μ²) (y - μ t) + C₁₃` for `Y₆` at `n = 1`. -/
noncomputable def solY6N1U (δ mu C₁₃ s : ℝ) (p : ℝ × ℝ) : ℝ :=
  s * (1 / δ) * ((1 + 2 * mu ^ 2) / (3 * Real.sqrt 3 * mu ^ 3)) *
    Real.sqrt (1 - mu ^ 2) * (p.1 - mu * p.2) + C₁₃
/-- Function-level definitional equation for `solY6N1U`. -/
theorem solY6N1U_def (δ mu C₁₃ s : ℝ) :
    solY6N1U δ mu C₁₃ s = fun p : ℝ × ℝ ↦
      s * (1 / δ) * ((1 + 2 * mu ^ 2) / (3 * Real.sqrt 3 * mu ^ 3)) *
        Real.sqrt (1 - mu ^ 2) * (p.1 - mu * p.2) + C₁₃ := by rfl
/-- Pointwise evaluation of `solY6N1U`. -/
@[simp] theorem solY6N1U_apply (δ mu C₁₃ s : ℝ) (p : ℝ × ℝ) :
    solY6N1U δ mu C₁₃ s p =
      s * (1 / δ) * ((1 + 2 * mu ^ 2) / (3 * Real.sqrt 3 * mu ^ 3)) *
        Real.sqrt (1 - mu ^ 2) * (p.1 - mu * p.2) + C₁₃ := by rfl

/-- Agreement between `(solY6N1Sigma, solY6N1U)` and the `Y₆` similarity ansatz evaluated on
`(solY6N1P6, solY6N1Q6)`. -/
theorem solY6N1_eq_ansatzY6 (δ mu C₁₃ s : ℝ) :
    solY6N1Sigma mu s = ansatzY6Sigma mu (solY6N1P6 mu s) ∧
      solY6N1U δ mu C₁₃ s = ansatzY6U mu (solY6N1Q6 δ mu C₁₃ s) := ⟨rfl, rfl⟩

/-- Exact real-domain characterization for the `n = 1` algebraic factor: for `s ^ 2 = 1`,
`solY6N1P6 mu s ψ` satisfies `μ² (1 + 3 P₆²) - 1 = 0` if and only if `μ ≠ 0 ∧ μ² ≤ 1`. -/
theorem solY6N1P6_algebraic_root_iff {mu s : ℝ} (hs : s ^ 2 = 1) (ψ : ℝ) :
    mu ^ 2 * (1 + 3 * (solY6N1P6 mu s ψ) ^ 2) - 1 = 0 ↔ mu ≠ 0 ∧ mu ^ 2 ≤ 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [solY6N1P6_apply]
  refine ⟨fun h ↦ ?_, fun ⟨hmu, hmu_le⟩ ↦ ?_⟩
  · have hmu : mu ≠ 0 := fun hmu0 ↦ by simp [hmu0] at h
    refine ⟨hmu, ?_⟩
    by_contra hgt; push Not at hgt
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith)] at h
    simp only [mul_zero, zero_div, zero_pow two_ne_zero, add_zero, mul_one] at h
    linarith
  · have hsq : Real.sqrt (1 - mu ^ 2) ^ 2 = 1 - mu ^ 2 := Real.sq_sqrt (by linarith)
    have hp2 : (s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu)) ^ 2 =
        (1 - mu ^ 2) / (3 * mu ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, hs, hsq, h3, one_mul]
    rw [hp2]; field_simp [hmu]; ring

/-- Complete classification of real roots of the `n = 1` non-constant-factor equation
`μ² (1 + 3 x²) - 1 = 0`: solutions exist if and only if `μ ≠ 0` and `μ² ≤ 1`, and are given
precisely by `x = s √(1 - μ²) / (√3 μ)` with `s² = 1`. -/
theorem reduce_ode2a_n1_factor_eq_zero_iff {mu x : ℝ} :
    mu ^ 2 * (1 + 3 * x ^ 2) - 1 = 0 ↔
      mu ≠ 0 ∧ mu ^ 2 ≤ 1 ∧
        ∃ s : ℝ, s ^ 2 = 1 ∧ x = s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun h ↦ ?_, fun ⟨hmu, hmu_le, s, hs, hx⟩ ↦
    hx ▸ (solY6N1P6_algebraic_root_iff hs 0).mpr ⟨hmu, hmu_le⟩⟩
  have hmu : mu ≠ 0 := fun h0 ↦ by simp [h0] at h
  have hmu_le : mu ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg mu]
  have hx_sq : x ^ 2 = (Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu)) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), h3]; field_simp [hmu]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx_sq with rfl | rfl
  · exact ⟨hmu, hmu_le, 1, one_pow 2, by ring⟩
  · exact ⟨hmu, hmu_le, -1, by norm_num, by ring⟩

private lemma solY6N1_eq_solY6Gen {δ mu C₁₃ s : ℝ}
    (hmu : mu ≠ 0) (hmu_le : mu ^ 2 ≤ 1) (hs : s ^ 2 = 1) :
    solY6N1P6 mu s = solY6GenP6 (s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu)) ∧
      solY6N1Q6 δ mu C₁₃ s =
        solY6GenQ6 δ 1 (s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu)) C₁₃ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt (1 - mu ^ 2) ^ 2 = 1 - mu ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hmu_le)
  refine ⟨rfl, funext fun ψ ↦ ?_⟩
  rw [solY6N1Q6_apply, solY6GenQ6_apply, Real.rpow_one]
  have hp2 : (s * Real.sqrt (1 - mu ^ 2) / (Real.sqrt 3 * mu)) ^ 2 =
      (1 - mu ^ 2) / (3 * mu ^ 2) := by
    rw [div_pow, mul_pow, mul_pow, hs, hsq, h3, one_mul]
  rw [hp2]
  by_cases hδ : δ = 0
  · simp [hδ]
  · field_simp [hδ, hmu, h3_ne]; ring

/-- For `δ ≠ 0`, `μ ≠ 0`, `μ² ≤ 1`, and `s² = 1`, `(solY6N1P6 mu s, solY6N1Q6 δ mu C₁₃ s)`
satisfies `IsReducedODEY6 δ mu 1`. -/
theorem solY6N1_isReducedODEY6 {δ mu C₁₃ s : ℝ}
    (hδ : δ ≠ 0) (hmu : mu ≠ 0) (hmu_le : mu ^ 2 ≤ 1) (hs : s ^ 2 = 1) :
    IsReducedODEY6 δ mu 1 (solY6N1P6 mu s) (solY6N1Q6 δ mu C₁₃ s) := by
  rcases solY6N1_eq_solY6Gen (δ := δ) (C₁₃ := C₁₃) hmu hmu_le hs with ⟨hP, hQ⟩
  rw [hP, hQ]; exact solY6Gen_isReducedODEY6 hδ

/-- Closed-form `Y₆`-invariant traveling-wave solution theorem for `n = 1` on `ℝ × ℝ` when
`δ ≠ 0`, `μ ≠ 0`, `μ² ≤ 1`, and `s² = 1`. -/
theorem solY6N1_isConstitutiveSolOn_and_invariant {δ mu C₁₃ s : ℝ}
    (hδ : δ ≠ 0) (hmu : mu ≠ 0) (hmu_le : mu ^ 2 ≤ 1) (hs : s ^ 2 = 1) :
    IsConstitutiveSolOn δ 1 1 Set.univ (solY6N1Sigma mu s) (solY6N1U δ mu C₁₃ s) ∧
      IsGroupInvariantOn (toPointField (canonY6 mu)) Set.univ
        (solY6N1Sigma mu s) (solY6N1U δ mu C₁₃ s) :=
  ⟨(isConstitutiveSolOn_ansatzY6_iff hδ).mpr (solY6N1_isReducedODEY6 hδ hmu hmu_le hs),
    isGroupInvariantOn_ansatzY6 contDiff_const
      ((contDiff_const.mul contDiff_id).add contDiff_const)⟩

/-- Explicit non-trivial subsonic traveling-wave witness (`μ = 1 / 2`, `δ = 1`, `C₁₃ = 0`, `s = 1`)
verifying `0 < μ² < 1`, non-vanishing stress `σ(0, 0) = 1 ≠ 0`, non-vanishing particle velocity
`u_t(0, 0) ≠ 0`, PDE satisfaction, and `Y₆` invariance on `ℝ × ℝ`. -/
theorem solY6N1_subsonic_witness :
    (0 < (1 / 2 : ℝ) ^ 2 ∧ (1 / 2 : ℝ) ^ 2 < 1) ∧
      solY6N1Sigma (1 / 2) 1 (0, 0) = 1 ∧
      solY6N1Sigma (1 / 2) 1 (0, 0) ≠ 0 ∧
      partialSnd (solY6N1U 1 (1 / 2) 0 1) (0, 0) ≠ 0 ∧
      IsConstitutiveSolOn 1 1 1 Set.univ
        (solY6N1Sigma (1 / 2) 1) (solY6N1U 1 (1 / 2) 0 1) ∧
      IsGroupInvariantOn (toPointField (canonY6 (1 / 2))) Set.univ
        (solY6N1Sigma (1 / 2) 1) (solY6N1U 1 (1 / 2) 0 1) := by
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrt34 : Real.sqrt (1 - (1 / 2 : ℝ) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsig : solY6N1Sigma (1 / 2) 1 (0, 0) = 1 := by
    rw [solY6N1Sigma_apply, hsqrt34]; field_simp [h3_ne]
  have hut : partialSnd (solY6N1U 1 (1 / 2) 0 1) (0, 0) = -1 := by
    have heq : solY6N1U 1 (1 / 2) 0 1 = fun p : ℝ × ℝ ↦ 2 * p.1 - p.2 := by
      ext ⟨y, t⟩; rw [solY6N1U_apply, hsqrt34]; field_simp [h3_ne]; ring
    rw [heq, partialSnd_def]
    exact ((hasDerivAt_id' (0 : ℝ)).const_sub (2 * (0 : ℝ))).deriv
  rcases solY6N1_isConstitutiveSolOn_and_invariant (δ := 1) (mu := 1 / 2) (C₁₃ := 0) (s := 1)
    one_ne_zero (by norm_num) (by norm_num) (by norm_num) with ⟨hsol, hinv⟩
  exact ⟨⟨by norm_num, by norm_num⟩, hsig, by rw [hsig]; exact one_ne_zero,
    by rw [hut]; norm_num, hsol, hinv⟩

end Papers.arxiv_2409_15593
