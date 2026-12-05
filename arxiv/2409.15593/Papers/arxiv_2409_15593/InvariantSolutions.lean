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
public import TauCeti.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Group-Invariant Reductions and Closed-Form Solutions via the Optimal System

Formalizes the group-invariant surface conditions, similarity reductions to ordinary differential
equations, and closed-form solutions of the constitutive stress-displacement PDE system
`σ_y = δ u_{tt}`, `u_y = (1 / δ) σ (1 + σ²)^n` (`β = 1`) for the canonical optimal-system
generators `Y₁, Y₂, Y₃, Y₄, Y₅, Y₇, Y₈`.

## Source correspondence

`Naz-Hereman-paper-honor-mason-Dec14-2024-on-arXiv-v3-wh.tex`
(`arXiv:2409.15593v1`):
- Section 4: `\label{inv-gen-symm}`,
  `\label{reduce-ode1}`–`\label{reduce-ode2a}`, `\label{sigma-u-genY2-n1-u}`.
- Table 3: rows for `Y₁, Y₂, Y₃, Y₄, Y₅, Y₇, Y₈`.

## Formalization Notes

In Table 3, the `n = 1, λ = 0` displacement formula for `Y₂`
prints `\tanh^{-1}(t / \sqrt{t^2 - y^2})`, whose real argument has magnitude `> 1` for `y ≠ 0`;
over `ℝ` on `0 < y^2 < t^2`, the real antiderivative uses `\mathrm{artanh}(\sqrt{t^2 - y^2} / t)`
with `|\sqrt{t^2 - y^2} / t| < 1`, formalized in `solY2N1U`.
-/

public section

namespace Papers.arxiv_2409_15593

open Set
open scoped ContDiff

/-! ### 1. Group-Invariant Surface Condition and Constitutive Nonlinearity -/

/-- Group-invariant surface condition on `Ω` for a point vector field `V = (ξ^y, ξ^t, η^σ, η^u)`
on `(y, t, σ, u)`: `ξ^y σ_y + ξ^t σ_t = η^σ` and `ξ^y u_y + ξ^t u_t = η^u`. -/
def IsGroupInvariantOn (V : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (Ω : Set (ℝ × ℝ))
    (σ u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ Ω,
    let q : Fin 4 → ℝ := ![p.1, p.2, σ p, u p]
    V q 0 * partialFst σ p + V q 1 * partialSnd σ p = V q 2 ∧
      V q 0 * partialFst u p + V q 1 * partialSnd u p = V q 3

/-- Pointwise characterization of `IsGroupInvariantOn`. -/
@[simp]
theorem isGroupInvariantOn_iff {V : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {Ω : Set (ℝ × ℝ)}
    {σ u : ℝ × ℝ → ℝ} :
    IsGroupInvariantOn V Ω σ u ↔
      ∀ p ∈ Ω,
        V ![p.1, p.2, σ p, u p] 0 * partialFst σ p +
            V ![p.1, p.2, σ p, u p] 1 * partialSnd σ p =
          V ![p.1, p.2, σ p, u p] 2 ∧
        V ![p.1, p.2, σ p, u p] 0 * partialFst u p +
            V ![p.1, p.2, σ p, u p] 1 * partialSnd u p =
          V ![p.1, p.2, σ p, u p] 3 := Iff.rfl

/-- Congruence of `IsGroupInvariantOn` under pointwise equality on an open planar domain `Ω`. -/
theorem IsGroupInvariantOn.congr {V : (Fin 4 → ℝ) → (Fin 4 → ℝ)} {Ω : Set (ℝ × ℝ)}
    {σ₁ σ₂ u₁ u₂ : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hinv : IsGroupInvariantOn V Ω σ₁ u₁)
    (hσ : Set.EqOn σ₂ σ₁ Ω) (hu : Set.EqOn u₂ u₁ Ω) :
    IsGroupInvariantOn V Ω σ₂ u₂ := fun p hp ↦ by
  have hq : (![p.1, p.2, σ₂ p, u₂ p] : Fin 4 → ℝ) = ![p.1, p.2, σ₁ p, u₁ p] := by
    rw [hσ hp, hu hp]
  rw [hq, partialFst_congrOn hΩ hp hσ, partialSnd_congrOn hΩ hp hσ,
    partialFst_congrOn hΩ hp hu, partialSnd_congrOn hΩ hp hu]
  exact hinv p hp

/-- Normalized constitutive nonlinearity `Φ_n(x) = x (1 + x²)^n` (`β = 1`). -/
noncomputable def constitutivePhi (n x : ℝ) : ℝ := x * (1 + x ^ 2) ^ n

/-- Function-level definitional equation for `constitutivePhi`. -/
theorem constitutivePhi_def (n : ℝ) : constitutivePhi n = fun x : ℝ ↦ x * (1 + x ^ 2) ^ n := by rfl
/-- Pointwise evaluation of `constitutivePhi`. -/
@[simp] theorem constitutivePhi_apply (n x : ℝ) :
    constitutivePhi n x = x * (1 + x ^ 2) ^ n := by rfl

/-- `x * (1 + x²)^n` vanishes if and only if `x = 0`. -/
theorem constitutivePhi_eq_zero_iff {n x : ℝ} : x * (1 + x ^ 2) ^ n = 0 ↔ x = 0 := by
  have hpos : 0 < (1 + x ^ 2) ^ n := Real.rpow_pos_of_pos (by positivity) n
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_right hpos.ne', fun hx ↦ by simp [hx]⟩

/-- Smoothness (`ContDiff ℝ m`) of `constitutivePhi n` on `ℝ` for every exponent `n : ℝ`. -/
theorem constitutivePhi_contDiff (n : ℝ) (m : WithTop ℕ∞) : ContDiff ℝ m (constitutivePhi n) := by
  rw [constitutivePhi_def]
  exact contDiff_id.mul
    (ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ by positivity)

/-- Explicit derivative of `constitutivePhi n` at every `x : ℝ`. -/
theorem constitutivePhi_hasDerivAt (n x : ℝ) :
    HasDerivAt (constitutivePhi n) ((1 + (2 * n + 1) * x ^ 2) * (1 + x ^ 2) ^ (n - 1)) x := by
  rw [constitutivePhi_def]
  have hquad : HasDerivAt (fun z : ℝ ↦ 1 + z ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have hrpow := (Real.hasDerivAt_rpow_const (p := n) (Or.inl (by positivity))).comp x hquad
  refine ((hasDerivAt_id' x).fun_mul hrpow).congr_deriv ?_
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hpow : (1 + x ^ 2) ^ n = (1 + x ^ 2) * (1 + x ^ 2) ^ (n - 1) := by
    rw [show (1 + x ^ 2) * (1 + x ^ 2) ^ (n - 1) =
      (1 + x ^ 2) ^ (1 : ℝ) * (1 + x ^ 2) ^ (n - 1) by rw [Real.rpow_one], ← Real.rpow_add hpos]
    congr 1; ring
  dsimp only [Function.comp_def]
  rw [one_mul, hpow]; ring

/-- Strict positivity of `(constitutivePhi n)'(x)` everywhere on `ℝ` when `0 ≤ n`. -/
theorem constitutivePhi_deriv_pos {n : ℝ} (hn : 0 ≤ n) (x : ℝ) :
    0 < deriv (constitutivePhi n) x := by
  rw [(constitutivePhi_hasDerivAt n x).deriv]
  exact mul_pos (by nlinarith [sq_nonneg x]) (Real.rpow_pos_of_pos (by positivity) (n - 1))

/-- Strict monotonicity of `x ↦ x * (1 + x ^ 2) ^ n` on `ℝ` for `0 ≤ n`. -/
theorem constitutivePhi_strictMono {n : ℝ} (hn : 0 ≤ n) : StrictMono (constitutivePhi n) :=
  strictMono_of_deriv_pos (constitutivePhi_deriv_pos hn)

/-- Surjectivity of `x ↦ x * (1 + x ^ 2) ^ n` on `ℝ` for `0 ≤ n`. -/
theorem constitutivePhi_surjective {n : ℝ} (hn : 0 ≤ n) :
    Function.Surjective (constitutivePhi n) := fun y ↦ by
  set m : ℝ := min y 0
  set M : ℝ := max y 0
  have hmM : m ≤ M := le_trans (min_le_right y 0) (le_max_right y 0)
  have hM : y ≤ constitutivePhi n M := by
    have hp : 1 ≤ (1 + M ^ 2) ^ n := Real.one_le_rpow (by nlinarith [sq_nonneg M]) hn
    calc y ≤ M * 1 := by simp [M]
      _ ≤ M * (1 + M ^ 2) ^ n := mul_le_mul_of_nonneg_left hp (le_max_right y 0)
  have hm : constitutivePhi n m ≤ y := by
    have hp : 1 ≤ (1 + m ^ 2) ^ n := Real.one_le_rpow (by nlinarith [sq_nonneg m]) hn
    calc m * (1 + m ^ 2) ^ n ≤ m * 1 := mul_le_mul_of_nonpos_left hp (min_le_right y 0)
      _ ≤ y := by simp [m]
  rcases intermediate_value_Icc hmM (constitutivePhi_contDiff n 1).continuous.continuousOn
    ⟨hm, hM⟩ with ⟨x, _, hx⟩
  exact ⟨x, hx⟩

/-- Bijectivity of `x ↦ x * (1 + x ^ 2) ^ n` on `ℝ` for `0 ≤ n`. -/
theorem constitutivePhi_bijective {n : ℝ} (hn : 0 ≤ n) : Function.Bijective (constitutivePhi n) :=
  ⟨(constitutivePhi_strictMono hn).injective, constitutivePhi_surjective hn⟩

/-- Canonical global homeomorphism `ℝ ≃ₜ ℝ` defined by `x ↦ x * (1 + x ^ 2) ^ n` for `0 ≤ n`. -/
noncomputable def constitutivePhiHomeomorph {n : ℝ} (hn : 0 ≤ n) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (constitutivePhi n) (constitutivePhi_strictMono hn)
    (constitutivePhi_surjective hn)).toHomeomorph

/-- Forward evaluation of `constitutivePhiHomeomorph`. -/
@[simp] theorem constitutivePhiHomeomorph_apply {n : ℝ} (hn : 0 ≤ n) (x : ℝ) :
    constitutivePhiHomeomorph hn x = x * (1 + x ^ 2) ^ n := by simp [constitutivePhiHomeomorph]

/-- Right-inverse identity `(constitutivePhiHomeomorph hn) ((...).symm y) = y`. -/
@[simp] theorem constitutivePhiHomeomorph_apply_symm {n : ℝ} (hn : 0 ≤ n) (y : ℝ) :
    (constitutivePhiHomeomorph hn).symm y *
      (1 + (constitutivePhiHomeomorph hn).symm y ^ 2) ^ n = y := by
  rw [← constitutivePhiHomeomorph_apply hn]
  exact (constitutivePhiHomeomorph hn).apply_symm_apply y

/-- Smoothness (`ContDiff ℝ m`) of the global inverse `(constitutivePhiHomeomorph hn).symm`. -/
theorem constitutivePhiHomeomorph_symm_contDiff {n : ℝ} (hn : 0 ≤ n) (m : WithTop ℕ∞) :
    ContDiff ℝ m (constitutivePhiHomeomorph hn).symm := by
  have hcoe : (constitutivePhiHomeomorph hn : ℝ → ℝ) = constitutivePhi n := by
    ext x; simp [constitutivePhiHomeomorph]
  refine Homeomorph.contDiff_symm_deriv (constitutivePhiHomeomorph hn)
    (f' := fun x ↦ (1 + (2 * n + 1) * x ^ 2) * (1 + x ^ 2) ^ (n - 1))
    (fun x ↦ ?_) (fun x ↦ by rw [hcoe]; exact constitutivePhi_hasDerivAt n x)
    (by rw [hcoe]; exact constitutivePhi_contDiff n m)
  have hpos := constitutivePhi_deriv_pos hn x
  rw [(constitutivePhi_hasDerivAt n x).deriv] at hpos
  exact hpos.ne'

private lemma differentiableAt_deriv_of_contDiffAt2 {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x
    (hf.fderiv_right (by norm_num))).differentiableAt one_ne_zero

/-! ### 2. Generator `Y₁`: Similarity Reduction and Closed-Form Solutions -/

/-- Invariant surface condition for `Y₁ = canonY1 lam`:
`y σ_y + (t + 1) σ_t = 0` and `y u_y + (t + 1) u_t = λ t + u`. -/
theorem isGroupInvariantOn_canonY1_iff {lam : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ} :
    IsGroupInvariantOn (toPointField (canonY1 lam)) Ω σ u ↔
      ∀ p ∈ Ω,
        p.1 * partialFst σ p + (p.2 + 1) * partialSnd σ p = 0 ∧
          p.1 * partialFst u p + (p.2 + 1) * partialSnd u p = lam * p.2 + u p := by
  simp only [isGroupInvariantOn_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [(toPointField_canon_eq lam 0 ![p.1, p.2, σ p, u p]).1]; simp

/-- Similarity variable `ψ₁(y, t) = (t + 1) / y` for `Y₁`. -/
noncomputable def psi1 (p : ℝ × ℝ) : ℝ := (p.2 + 1) / p.1
/-- Group-invariant stress ansatz `σ(y, t) = P₁((t + 1) / y)` for `Y₁`. -/
noncomputable def ansatzY1Sigma (P₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := P₁ (psi1 p)
/-- Group-invariant displacement ansatz `u(y, t) = y Q₁((t + 1) / y) + λ ((t + 1) ln y + 1)`. -/
noncomputable def ansatzY1U (lam : ℝ) (Q₁ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * Q₁ (psi1 p) + lam * ((p.2 + 1) * Real.log p.1 + 1)

/-- Function-level definitional equation for `psi1`. -/
theorem psi1_def : psi1 = fun p : ℝ × ℝ ↦ (p.2 + 1) / p.1 := by rfl
/-- Pointwise evaluation of `psi1`. -/
@[simp] theorem psi1_apply (p : ℝ × ℝ) : psi1 p = (p.2 + 1) / p.1 := by rfl
/-- Function-level definitional equation for `ansatzY1Sigma`. -/
theorem ansatzY1Sigma_def (P₁ : ℝ → ℝ) : ansatzY1Sigma P₁ = fun p ↦ P₁ (psi1 p) := by rfl
/-- Pointwise evaluation of `ansatzY1Sigma`. -/
@[simp] theorem ansatzY1Sigma_apply (P₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY1Sigma P₁ p = P₁ (psi1 p) := by rfl
/-- Function-level definitional equation for `ansatzY1U`. -/
theorem ansatzY1U_def (lam : ℝ) (Q₁ : ℝ → ℝ) :
    ansatzY1U lam Q₁ = fun p ↦ p.1 * Q₁ (psi1 p) + lam * ((p.2 + 1) * Real.log p.1 + 1) := by rfl
/-- Pointwise evaluation of `ansatzY1U`. -/
@[simp] theorem ansatzY1U_apply (lam : ℝ) (Q₁ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY1U lam Q₁ p = p.1 * Q₁ (psi1 p) + lam * ((p.2 + 1) * Real.log p.1 + 1) := by rfl

private lemma hasDerivAt_psi1_fst {p : ℝ × ℝ} (hy : 0 < p.1) :
    HasDerivAt (fun y : ℝ ↦ psi1 (y, p.2)) (-psi1 p / p.1) p.1 := by
  simpa [psi1_apply, div_eq_mul_inv, sq] using
    ((hasDerivAt_inv hy.ne').const_mul (p.2 + 1)).congr_deriv
      (by simp; field_simp [hy.ne'])

private lemma hasDerivAt_psi1_snd (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ psi1 (p.1, t)) (1 / p.1) p.2 := by
  simpa [psi1_apply] using ((hasDerivAt_id' p.2).add_const 1).div_const p.1

private lemma ansatzY1_partials {lam : ℝ} {P₁ Q₁ : ℝ → ℝ} {p : ℝ × ℝ} (hy : 0 < p.1)
    (hP₁ : DifferentiableAt ℝ P₁ (psi1 p)) (hQ₁ : DifferentiableAt ℝ Q₁ (psi1 p)) :
    partialFst (ansatzY1Sigma P₁) p = deriv P₁ (psi1 p) * (-psi1 p / p.1) ∧
      partialSnd (ansatzY1Sigma P₁) p = deriv P₁ (psi1 p) * (1 / p.1) ∧
      partialFst (ansatzY1U lam Q₁) p =
        Q₁ (psi1 p) - psi1 p * deriv Q₁ (psi1 p) + lam * psi1 p ∧
      partialSnd (ansatzY1U lam Q₁) p = deriv Q₁ (psi1 p) + lam * Real.log p.1 := by
  have hy0 : p.1 ≠ 0 := hy.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialFst_def]; exact (hP₁.hasDerivAt.comp p.1 (hasDerivAt_psi1_fst hy)).deriv
  · rw [partialSnd_def]; exact (hP₁.hasDerivAt.comp p.2 (hasDerivAt_psi1_snd p)).deriv
  · rw [partialFst_def]
    have hcomp : HasDerivAt (fun y ↦ Q₁ (psi1 (y, p.2)))
        (deriv Q₁ (psi1 p) * (-psi1 p / p.1)) p.1 :=
      hQ₁.hasDerivAt.comp p.1 (hasDerivAt_psi1_fst hy)
    have hlog := (((Real.hasDerivAt_log hy0).const_mul (p.2 + 1)).add_const 1).const_mul lam
    have hsum := ((hasDerivAt_id' p.1).fun_mul hcomp).fun_add hlog
    change deriv (fun y ↦ y * Q₁ (psi1 (y, p.2)) + lam * ((p.2 + 1) * Real.log y + 1)) p.1 = _
    rw [hsum.deriv]; simp only [psi1_apply]; field_simp [hy0]; ring
  · rw [partialSnd_def]
    have hcomp : HasDerivAt (fun t ↦ Q₁ (psi1 (p.1, t))) (deriv Q₁ (psi1 p) * (1 / p.1)) p.2 :=
      hQ₁.hasDerivAt.comp p.2 (hasDerivAt_psi1_snd p)
    have hlog :=
      ((((hasDerivAt_id' p.2).add_const 1).mul_const (Real.log p.1)).add_const 1).const_mul lam
    have hsum := (hcomp.const_mul p.1).fun_add hlog
    change deriv (fun t ↦ p.1 * Q₁ (psi1 (p.1, t)) + lam * ((t + 1) * Real.log p.1 + 1)) p.2 = _
    rw [hsum.deriv]; field_simp [hy0]

/-- On `Ω ⊆ {p | 0 < p.1}`, `(ansatzY1Sigma P₁, ansatzY1U lam Q₁)` satisfies `Y₁` invariance. -/
theorem ansatzY1_isGroupInvariantOn {lam : ℝ} {Ω : Set (ℝ × ℝ)} {P₁ Q₁ : ℝ → ℝ}
    (hy : ∀ p ∈ Ω, 0 < p.1) (hP₁ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₁ (psi1 p))
    (hQ₁ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Q₁ (psi1 p)) :
    IsGroupInvariantOn (toPointField (canonY1 lam)) Ω (ansatzY1Sigma P₁) (ansatzY1U lam Q₁) := by
  rw [isGroupInvariantOn_canonY1_iff]; intro p hp
  have hy0 : p.1 ≠ 0 := (hy p hp).ne'
  rcases ansatzY1_partials (hy p hp) ((hP₁ p hp).differentiableAt one_ne_zero)
    ((hQ₁ p hp).differentiableAt one_ne_zero) with ⟨hσy, hσt, huy, hut⟩
  rw [hσy, hσt, huy, hut, ansatzY1U_apply]
  exact ⟨by simp only [psi1_apply]; field_simp [hy0]; ring,
    by simp only [psi1_apply]; field_simp [hy0]; ring⟩

/-- On open `Ω ⊆ {p | 0 < p.1}`, `(ansatzY1Sigma P₁, ansatzY1U lam Q₁)` solves the PDE system
(`β = 1`, `δ ≠ 0`) iff `(P₁, Q₁)` solves the reduced `Y₁` ODE system on `psi1 '' Ω`. -/
theorem ansatzY1_isConstitutiveSolOn_iff {δ lam n : ℝ} {Ω : Set (ℝ × ℝ)} {P₁ Q₁ : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hδ : δ ≠ 0) (hy : ∀ p ∈ Ω, 0 < p.1)
    (hP₁ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₁ (psi1 p)) (hQ₁ : ∀ p ∈ Ω, ContDiffAt ℝ 2 Q₁ (psi1 p)) :
    IsConstitutiveSolOn δ 1 n Ω (ansatzY1Sigma P₁) (ansatzY1U lam Q₁) ↔
      ∀ p ∈ Ω,
        let ψ := psi1 p
        δ * ψ * deriv Q₁ ψ - δ * Q₁ ψ - δ * lam * ψ + P₁ ψ * (1 + P₁ ψ ^ 2) ^ n = 0 ∧
          δ * deriv (deriv Q₁) ψ + ψ * deriv P₁ ψ = 0 := by
  have hpsi_cd : ∀ k : WithTop ℕ∞, ∀ p ∈ Ω, ContDiffAt ℝ k psi1 p := fun _ p hp ↦
    (contDiff_snd.add contDiff_const).contDiffAt.div contDiff_fst.contDiffAt (hy p hp).ne'
  have hσ_cd : ContDiffOn ℝ 1 (ansatzY1Sigma P₁) Ω := fun p hp ↦
    ((hP₁ p hp).comp p (hpsi_cd 1 p hp)).contDiffWithinAt
  have hu_cd : ContDiffOn ℝ 2 (ansatzY1U lam Q₁) Ω := fun p hp ↦
    ((contDiff_fst.contDiffAt.mul ((hQ₁ p hp).comp p (hpsi_cd 2 p hp))).add
      (contDiff_const.contDiffAt.mul
        (((contDiff_snd.add contDiff_const).contDiffAt.mul
          (contDiff_fst.contDiffAt.log (hy p hp).ne')).add
          contDiff_const.contDiffAt))).contDiffWithinAt
  have hut_eq : Set.EqOn (partialSnd (ansatzY1U lam Q₁))
      (fun q ↦ deriv Q₁ (psi1 q) + lam * Real.log q.1) Ω := fun q hq ↦
    (ansatzY1_partials (hy q hq) ((hP₁ q hq).differentiableAt one_ne_zero)
      (((hQ₁ q hq).of_le (by norm_num)).differentiableAt one_ne_zero)).2.2.2
  rw [isConstitutiveSolOn_iff]
  simp only [hΩ, hδ, ne_eq, not_false_eq_true, hσ_cd, hu_cd, true_and]
  refine forall₂_congr fun p hp ↦ ?_
  have hy0 : p.1 ≠ 0 := (hy p hp).ne'
  rcases ansatzY1_partials (hy p hp) ((hP₁ p hp).differentiableAt one_ne_zero)
    (((hQ₁ p hp).of_le (by norm_num)).differentiableAt one_ne_zero) with ⟨hσy, -, huy, -⟩
  have hutt : partialSnd (partialSnd (ansatzY1U lam Q₁)) p =
      deriv (deriv Q₁) (psi1 p) * (1 / p.1) := by
    rw [partialSnd_congrOn hΩ hp hut_eq, partialSnd_def]
    exact (((differentiableAt_deriv_of_contDiffAt2 (hQ₁ p hp)).hasDerivAt.comp p.2
      (hasDerivAt_psi1_snd p)).add_const (lam * Real.log p.1)).deriv
  rw [hσy, hutt, huy, ansatzY1Sigma_apply]
  refine ⟨fun ⟨he1, he2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨by field_simp [hy0]; linarith,
    by field_simp [hδ]; linarith⟩⟩
  have h2 := congr_arg (δ * ·) he2; field_simp [hδ] at h2
  have h1 := congr_arg (p.1 * ·) he1; field_simp [hy0] at h1
  exact ⟨by linarith, by linarith⟩

/-- Differentiating the first reduced `Y₁` ODE on an open set `U ⊆ ℝ` yields
`δ ψ Q₁'' - (δ λ ψ - P₁ (1 + P₁²)^n)' = 0`. -/
theorem reduce_ode1a_of_ode1 {δ lam n : ℝ} {U : Set ℝ} {P₁ Q₁ : ℝ → ℝ}
    (hU : IsOpen U) (hP₁ : ∀ ψ ∈ U, DifferentiableAt ℝ P₁ ψ) (hQ₁ : ∀ ψ ∈ U, ContDiffAt ℝ 2 Q₁ ψ)
    (hode1 : ∀ ψ ∈ U,
      δ * ψ * deriv Q₁ ψ - δ * Q₁ ψ - δ * lam * ψ + P₁ ψ * (1 + P₁ ψ ^ 2) ^ n = 0) :
    ∀ ψ ∈ U,
      δ * ψ * deriv (deriv Q₁) ψ -
        deriv (fun ξ ↦ δ * lam * ξ - P₁ ξ * (1 + P₁ ξ ^ 2) ^ n) ψ = 0 := fun ψ hψ ↦ by
  have hdQ₁ : DifferentiableAt ℝ Q₁ ψ :=
    ((hQ₁ ψ hψ).of_le (by norm_num)).differentiableAt one_ne_zero
  have hdQ₁' : DifferentiableAt ℝ (deriv Q₁) ψ := differentiableAt_deriv_of_contDiffAt2 (hQ₁ ψ hψ)
  have hpart1 : HasDerivAt (fun ξ ↦ δ * ξ * deriv Q₁ ξ - δ * Q₁ ξ)
      (δ * ψ * deriv (deriv Q₁) ψ) ψ :=
    ((((hasDerivAt_id' ψ).const_mul δ).fun_mul hdQ₁'.hasDerivAt).fun_sub
      (hdQ₁.hasDerivAt.const_mul δ)).congr_deriv (by ring)
  have hphi : DifferentiableAt ℝ (fun ξ ↦ δ * lam * ξ - P₁ ξ * (1 + P₁ ξ ^ 2) ^ n) ψ :=
    (differentiableAt_id.const_mul (δ * lam)).fun_sub
      (((constitutivePhi_contDiff n 1).differentiable one_ne_zero (P₁ ψ)).comp ψ (hP₁ ψ hψ))
  have hev : (fun ξ ↦ (δ * ξ * deriv Q₁ ξ - δ * Q₁ ξ) -
      (δ * lam * ξ - P₁ ξ * (1 + P₁ ξ ^ 2) ^ n)) =ᶠ[nhds ψ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hU.mem_nhds hψ] with ξ hξ; linarith [hode1 ξ hξ]
  exact (hpart1.fun_sub hphi.hasDerivAt).unique
    ((hasDerivAt_const ψ (0 : ℝ)).congr_of_eventuallyEq hev)

/-- Combining the differentiated first ODE with `δ Q₁'' + ψ P₁' = 0` yields the decoupled nonlinear
ODE `(δ λ ψ - P₁ (1 + P₁²)^n)' + ψ² P₁' = 0`. -/
theorem reduce_ode2a_of_ode1_ode2 {δ lam n : ℝ} {U : Set ℝ} {P₁ Q₁ : ℝ → ℝ}
    (hU : IsOpen U) (hP₁ : ∀ ψ ∈ U, DifferentiableAt ℝ P₁ ψ) (hQ₁ : ∀ ψ ∈ U, ContDiffAt ℝ 2 Q₁ ψ)
    (hode1 : ∀ ψ ∈ U,
      δ * ψ * deriv Q₁ ψ - δ * Q₁ ψ - δ * lam * ψ + P₁ ψ * (1 + P₁ ψ ^ 2) ^ n = 0)
    (hode2 : ∀ ψ ∈ U, δ * deriv (deriv Q₁) ψ + ψ * deriv P₁ ψ = 0) :
    ∀ ψ ∈ U,
      deriv (fun ξ ↦ δ * lam * ξ - P₁ ξ * (1 + P₁ ξ ^ 2) ^ n) ψ + ψ ^ 2 * deriv P₁ ψ = 0 :=
  fun ψ hψ ↦ by linear_combination ψ * hode2 ψ hψ - reduce_ode1a_of_ode1 hU hP₁ hQ₁ hode1 ψ hψ

/-- Constant reduced profile `P₁(ψ) = C₁` for `Y₁` (`λ = 0`, arbitrary `n`). -/
def solY1GenP1 (C₁ : ℝ) (_ : ℝ) : ℝ := C₁
/-- Affine reduced profile `Q₁(ψ) = (1 / δ) C₁ (1 + C₁²)^n + C₂ ψ` for `Y₁` (`λ = 0`). -/
noncomputable def solY1GenQ1 (δ n C₁ C₂ : ℝ) (ψ : ℝ) : ℝ :=
  (1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n + C₂ * ψ
/-- Stress field `σ(y, t) = C₁` for `Y₁` (`λ = 0`, arbitrary `n`). -/
def solY1GenSigma (C₁ : ℝ) (_ : ℝ × ℝ) : ℝ := C₁
/-- Displacement field `u(y, t) = (1 / δ) C₁ (1 + C₁²)^n y + C₂ (t + 1)` for `Y₁` (`λ = 0`). -/
noncomputable def solY1GenU (δ n C₁ C₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n * p.1 + C₂ * (p.2 + 1)

/-- Pointwise evaluation of `solY1GenP1`. -/
@[simp] theorem solY1GenP1_apply (C₁ ψ : ℝ) : solY1GenP1 C₁ ψ = C₁ := by rfl
/-- Pointwise evaluation of `solY1GenQ1`. -/
@[simp] theorem solY1GenQ1_apply (δ n C₁ C₂ ψ : ℝ) :
    solY1GenQ1 δ n C₁ C₂ ψ = (1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n + C₂ * ψ := by rfl
/-- Pointwise evaluation of `solY1GenSigma`. -/
@[simp] theorem solY1GenSigma_apply (C₁ : ℝ) (p : ℝ × ℝ) : solY1GenSigma C₁ p = C₁ := by rfl
/-- Pointwise evaluation of `solY1GenU`. -/
@[simp] theorem solY1GenU_apply (δ n C₁ C₂ : ℝ) (p : ℝ × ℝ) :
    solY1GenU δ n C₁ C₂ p = (1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n * p.1 + C₂ * (p.2 + 1) := by rfl

/-- `(solY1GenP1 C₁, solY1GenQ1 δ n C₁ C₂)` solves the reduced `Y₁` ODE system for `λ = 0`. -/
theorem solY1Gen_ode {δ n C₁ C₂ : ℝ} (hδ : δ ≠ 0) (ψ : ℝ) :
    δ * ψ * deriv (solY1GenQ1 δ n C₁ C₂) ψ - δ * solY1GenQ1 δ n C₁ C₂ ψ +
        solY1GenP1 C₁ ψ * (1 + solY1GenP1 C₁ ψ ^ 2) ^ n = 0 ∧
      δ * deriv (deriv (solY1GenQ1 δ n C₁ C₂)) ψ + ψ * deriv (solY1GenP1 C₁) ψ = 0 := by
  have hdQ : deriv (solY1GenQ1 δ n C₁ C₂) = fun _ ↦ C₂ := by
    ext ξ; have hd := ((hasDerivAt_id' ξ).const_mul C₂).const_add ((1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n)
    change deriv (fun x ↦ (1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n + C₂ * x) ξ = C₂
    rw [hd.deriv, mul_one]
  have hdP : deriv (solY1GenP1 C₁) ψ = 0 := deriv_const ψ C₁
  rw [hdQ, deriv_const ψ C₂, hdP, solY1GenQ1_apply, solY1GenP1_apply]
  exact ⟨by field_simp [hδ]; ring, by ring⟩

/-- Global `Y₁`-invariant solution `(solY1GenSigma C₁, solY1GenU δ n C₁ C₂)` on `ℝ × ℝ`. -/
theorem solY1Gen_isConstitutiveSolOn_and_invariant {δ n C₁ C₂ : ℝ} (hδ : δ ≠ 0) :
    IsConstitutiveSolOn δ 1 n Set.univ (solY1GenSigma C₁) (solY1GenU δ n C₁ C₂) ∧
      IsGroupInvariantOn (toPointField (canonY1 0)) Set.univ
        (solY1GenSigma C₁) (solY1GenU δ n C₁ C₂) := by
  have hu_cd : ContDiff ℝ 2 (solY1GenU δ n C₁ C₂) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul (contDiff_snd.add contDiff_const))
  have huy : ∀ p : ℝ × ℝ, partialFst (solY1GenU δ n C₁ C₂) p =
      (1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n := fun p ↦ by
    rw [partialFst_def]
    have hd := ((hasDerivAt_id' p.1).const_mul ((1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n)).add_const
      (C₂ * (p.2 + 1))
    change deriv (fun x ↦ (1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n * x + C₂ * (p.2 + 1)) p.1 = _
    rw [hd.deriv, mul_one]
  have hut : partialSnd (solY1GenU δ n C₁ C₂) = fun _ ↦ C₂ := by
    ext p; rw [partialSnd_def]
    have hd := (((hasDerivAt_id' p.2).add_const 1).const_mul C₂).const_add
      ((1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n * p.1)
    change deriv (fun t ↦ (1 / δ) * C₁ * (1 + C₁ ^ 2) ^ n * p.1 + C₂ * (t + 1)) p.2 = C₂
    rw [hd.deriv, mul_one]
  refine ⟨isConstitutiveSolOn_iff.mpr
    ⟨isOpen_univ, hδ, contDiffOn_const, hu_cd.contDiffOn, fun p _ ↦ ?_⟩, ?_⟩
  · rw [show partialFst (solY1GenSigma C₁) p = 0 from partialFst_const C₁ p,
      hut, partialSnd_const, huy p, solY1GenSigma_apply]; simp
  · rw [isGroupInvariantOn_canonY1_iff]; intro p _
    rw [show partialFst (solY1GenSigma C₁) p = 0 from partialFst_const C₁ p,
      show partialSnd (solY1GenSigma C₁) p = 0 from partialSnd_const C₁ p,
      huy p, hut, solY1GenU_apply]
    exact ⟨by ring, by ring⟩

/-- Reduced stress profile `P₁(ψ) = s * √(ψ² - 1) / √3` (`s² = 1`) for `Y₁` (`λ = 0, n = 1`). -/
noncomputable def solY1N1P1 (s : ℝ) (ψ : ℝ) : ℝ :=
  s * (1 / Real.sqrt 3) * Real.sqrt (ψ ^ 2 - 1)
/-- Reduced displacement profile `Q₁(ψ)` for `Y₁` (`λ = 0, n = 1`, `ψ > 1`). -/
noncomputable def solY1N1Q1 (δ C₃ s : ℝ) (ψ : ℝ) : ℝ :=
  (C₃ - s * (Real.sqrt 3 / (12 * δ)) * Real.log 3) * ψ -
    s * (Real.sqrt 3 / (18 * δ)) * (ψ ^ 2 - 4) * Real.sqrt (ψ ^ 2 - 1) -
    s * (Real.sqrt 3 / (6 * δ)) * ψ * Real.log (Real.sqrt (ψ ^ 2 - 1) + ψ)
/-- Open cone domain `domY1N1 = {(y, t) | 0 < y ∧ y < t + 1}` where `ψ₁(y, t) > 1`. -/
def domY1N1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 + 1}
/-- Closed-form stress `σ(y, t) = s √((t + 1)² - y²) / (√3 y)` for `Y₁` (`λ = 0, n = 1`). -/
noncomputable def solY1N1Sigma (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  s * Real.sqrt ((p.2 + 1) ^ 2 - p.1 ^ 2) / (Real.sqrt 3 * p.1)
/-- Closed-form displacement `u(y, t)` for `Y₁` (`λ = 0, n = 1`) on `domY1N1`. -/
noncomputable def solY1N1U (δ C₃ s : ℝ) (p : ℝ × ℝ) : ℝ :=
  (C₃ - s * (Real.sqrt 3 / (12 * δ)) * Real.log 3) * (p.2 + 1) -
    s * (Real.sqrt 3 / (18 * δ)) *
      (((p.2 + 1) ^ 2 - 4 * p.1 ^ 2) * Real.sqrt ((p.2 + 1) ^ 2 - p.1 ^ 2) / p.1 ^ 2) -
    s * (Real.sqrt 3 / (6 * δ)) * (p.2 + 1) *
      Real.log ((Real.sqrt ((p.2 + 1) ^ 2 - p.1 ^ 2) + (p.2 + 1)) / p.1)

/-- Pointwise evaluation of `solY1N1P1`. -/
@[simp] theorem solY1N1P1_apply (s ψ : ℝ) :
    solY1N1P1 s ψ = s * (1 / Real.sqrt 3) * Real.sqrt (ψ ^ 2 - 1) := by rfl
/-- Pointwise evaluation of `solY1N1Q1`. -/
@[simp] theorem solY1N1Q1_apply (δ C₃ s ψ : ℝ) :
    solY1N1Q1 δ C₃ s ψ =
      (C₃ - s * (Real.sqrt 3 / (12 * δ)) * Real.log 3) * ψ -
        s * (Real.sqrt 3 / (18 * δ)) * (ψ ^ 2 - 4) * Real.sqrt (ψ ^ 2 - 1) -
        s * (Real.sqrt 3 / (6 * δ)) * ψ * Real.log (Real.sqrt (ψ ^ 2 - 1) + ψ) := by rfl
/-- Membership characterization of `domY1N1`. -/
@[simp] theorem mem_domY1N1 {p : ℝ × ℝ} : p ∈ domY1N1 ↔ 0 < p.1 ∧ p.1 < p.2 + 1 := Iff.rfl
/-- `domY1N1` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_domY1N1 : IsOpen domY1N1 :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst (continuous_snd.add continuous_const))
/-- Pointwise evaluation of `solY1N1Sigma`. -/
@[simp] theorem solY1N1Sigma_apply (s : ℝ) (p : ℝ × ℝ) :
    solY1N1Sigma s p = s * Real.sqrt ((p.2 + 1) ^ 2 - p.1 ^ 2) / (Real.sqrt 3 * p.1) := by rfl
/-- Pointwise evaluation of `solY1N1U`. -/
@[simp] theorem solY1N1U_apply (δ C₃ s : ℝ) (p : ℝ × ℝ) :
    solY1N1U δ C₃ s p =
      (C₃ - s * (Real.sqrt 3 / (12 * δ)) * Real.log 3) * (p.2 + 1) -
        s * (Real.sqrt 3 / (18 * δ)) *
          (((p.2 + 1) ^ 2 - 4 * p.1 ^ 2) * Real.sqrt ((p.2 + 1) ^ 2 - p.1 ^ 2) / p.1 ^ 2) -
        s * (Real.sqrt 3 / (6 * δ)) * (p.2 + 1) *
          Real.log ((Real.sqrt ((p.2 + 1) ^ 2 - p.1 ^ 2) + (p.2 + 1)) / p.1) := by rfl

/-- Explicit nonemptiness and nonvanishing witness `(1, 1) ∈ domY1N1` for `solY1N1Sigma`. -/
theorem domY1N1_witness : (1, 1) ∈ domY1N1 ∧ solY1N1Sigma 1 (1, 1) ≠ 0 :=
  ⟨⟨by norm_num, by norm_num⟩, by
    simp only [solY1N1Sigma_apply, one_mul, mul_one]
    exact (div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))).ne'⟩

private lemma solY1N1_derivs {δ C₃ s ψ : ℝ} (hψ : 1 < ψ) (hδ : δ ≠ 0) :
    HasDerivAt (solY1N1P1 s) (s * (1 / Real.sqrt 3) * (ψ / Real.sqrt (ψ ^ 2 - 1))) ψ ∧
      HasDerivAt (solY1N1Q1 δ C₃ s)
        ((C₃ - s * (Real.sqrt 3 / (12 * δ)) * Real.log 3) -
          s * (Real.sqrt 3 / (6 * δ)) * ψ * Real.sqrt (ψ ^ 2 - 1) -
          s * (Real.sqrt 3 / (6 * δ)) * Real.log (Real.sqrt (ψ ^ 2 - 1) + ψ)) ψ := by
  have hpos : 0 < ψ ^ 2 - 1 := by nlinarith
  set w := Real.sqrt (ψ ^ 2 - 1)
  have hw0 : w ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hw_sq : w ^ 2 = ψ ^ 2 - 1 := Real.sq_sqrt hpos.le
  have hsum0 : Real.sqrt (ψ ^ 2 - 1) + ψ ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr hpos) (lt_trans zero_lt_one hψ)).ne'
  have hdw : HasDerivAt (fun ξ : ℝ ↦ Real.sqrt (ξ ^ 2 - 1)) (ψ / w) ψ :=
    (((hasDerivAt_pow 2 ψ).sub_const 1).sqrt hpos.ne').congr_deriv
      (by dsimp [w]; field_simp [hw0])
  refine ⟨hdw.const_mul (s * (1 / Real.sqrt 3)), ?_⟩
  have hd1 := (hasDerivAt_id' ψ).const_mul (C₃ - s * (Real.sqrt 3 / (12 * δ)) * Real.log 3)
  have hd2 := (((hasDerivAt_pow 2 ψ).sub_const 4).const_mul
    (s * (Real.sqrt 3 / (18 * δ)))).fun_mul hdw
  have hd_log : HasDerivAt (fun ξ : ℝ ↦ Real.log (Real.sqrt (ξ ^ 2 - 1) + ξ)) (1 / w) ψ :=
    ((hdw.fun_add (hasDerivAt_id' ψ)).log hsum0).congr_deriv
      (by dsimp [w] at hw0 ⊢; field_simp [hw0, hsum0]; ring)
  have hd3 := ((hasDerivAt_id' ψ).const_mul (s * (Real.sqrt 3 / (6 * δ)))).fun_mul hd_log
  change HasDerivAt
    (fun ξ ↦ (C₃ - s * (Real.sqrt 3 / (12 * δ)) * Real.log 3) * ξ -
      s * (Real.sqrt 3 / (18 * δ)) * (ξ ^ 2 - 4) * Real.sqrt (ξ ^ 2 - 1) -
      s * (Real.sqrt 3 / (6 * δ)) * ξ * Real.log (Real.sqrt (ξ ^ 2 - 1) + ξ)) _ ψ
  refine ((hd1.fun_sub hd2).fun_sub hd3).congr_deriv ?_
  have hw_eq : Real.sqrt (ψ ^ 2 - 1) = w := rfl
  simp only [hw_eq]; norm_num; field_simp [hδ, hw0]
  linear_combination 72 * s * Real.sqrt 3 * ψ * hw_sq

private lemma solY1N1_contDiffAt (δ C₃ s : ℝ) {ψ : ℝ} (hψ : 1 < ψ) :
    ContDiffAt ℝ 1 (solY1N1P1 s) ψ ∧ ContDiffAt ℝ 2 (solY1N1Q1 δ C₃ s) ψ := by
  have hpos : 0 < ψ ^ 2 - 1 := by nlinarith
  have hsum0 : Real.sqrt (ψ ^ 2 - 1) + ψ ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr hpos) (lt_trans zero_lt_one hψ)).ne'
  have hw_cd : ∀ k : WithTop ℕ∞, ContDiffAt ℝ k (fun ξ : ℝ ↦ Real.sqrt (ξ ^ 2 - 1)) ψ := fun k ↦ by
    simpa [Real.sqrt_eq_rpow] using
      (((contDiff_id.pow 2).sub contDiff_const).contDiffAt).rpow_const_of_ne hpos.ne'
  exact ⟨contDiff_const.contDiffAt.mul (hw_cd 1),
    (((contDiff_const.mul contDiff_id).contDiffAt.sub
      ((contDiff_const.mul ((contDiff_id.pow 2).sub contDiff_const)).contDiffAt.mul
        (hw_cd 2))).sub ((contDiff_const.mul contDiff_id).contDiffAt.mul
          (((hw_cd 2).add contDiff_id.contDiffAt).log hsum0)))⟩

/-- For `1 < ψ`, `s ^ 2 = 1`, and `δ ≠ 0`, `(solY1N1P1 s, solY1N1Q1 δ C₃ s)` solves both reduced
`Y₁` ODEs and the decoupled nonlinear ODE for `λ = 0`, `n = 1`. -/
theorem solY1N1_ode {δ C₃ s ψ : ℝ} (hδ : δ ≠ 0) (hs : s ^ 2 = 1) (hψ : 1 < ψ) :
    δ * ψ * deriv (solY1N1Q1 δ C₃ s) ψ - δ * solY1N1Q1 δ C₃ s ψ +
        solY1N1P1 s ψ * (1 + solY1N1P1 s ψ ^ 2) ^ (1 : ℝ) = 0 ∧
      δ * deriv (deriv (solY1N1Q1 δ C₃ s)) ψ + ψ * deriv (solY1N1P1 s) ψ = 0 ∧
      deriv (fun ξ ↦ (0 : ℝ) - solY1N1P1 s ξ * (1 + solY1N1P1 s ξ ^ 2) ^ (1 : ℝ)) ψ +
        ψ ^ 2 * deriv (solY1N1P1 s) ψ = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hode1_all : ∀ ξ ∈ Ioi (1 : ℝ),
      δ * ξ * deriv (solY1N1Q1 δ C₃ s) ξ - δ * solY1N1Q1 δ C₃ s ξ - δ * 0 * ξ +
        solY1N1P1 s ξ * (1 + solY1N1P1 s ξ ^ 2) ^ (1 : ℝ) = 0 := fun ξ hξ ↦ by
    have hpos : 0 < ξ ^ 2 - 1 := by nlinarith [mem_Ioi.mp hξ]
    set w := Real.sqrt (ξ ^ 2 - 1)
    have hw_sq : w ^ 2 = ξ ^ 2 - 1 := Real.sq_sqrt hpos.le
    rw [(solY1N1_derivs hξ hδ).2.deriv, solY1N1Q1_apply, solY1N1P1_apply, Real.rpow_one]
    have hw_eq : Real.sqrt (ξ ^ 2 - 1) = w := rfl
    simp only [hw_eq]
    have hp2 : (s * (1 / Real.sqrt 3) * w) ^ 2 = (ξ ^ 2 - 1) / 3 := by
      rw [mul_pow, mul_pow, hs, hw_sq, one_mul, div_pow, one_pow, h3]; ring
    rw [hp2]; field_simp [hδ, h3_ne]; ring_nf; rw [h3]; ring
  have hode2_all : ∀ ξ ∈ Ioi (1 : ℝ),
      δ * deriv (deriv (solY1N1Q1 δ C₃ s)) ξ + ξ * deriv (solY1N1P1 s) ξ = 0 := fun ξ hξ ↦ by
    have hdQ_ev : deriv (solY1N1Q1 δ C₃ s) =ᶠ[nhds ξ] fun ζ ↦
        (C₃ - s * (Real.sqrt 3 / (12 * δ)) * Real.log 3) -
          s * (Real.sqrt 3 / (6 * δ)) * ζ * Real.sqrt (ζ ^ 2 - 1) -
          s * (Real.sqrt 3 / (6 * δ)) * Real.log (Real.sqrt (ζ ^ 2 - 1) + ζ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hξ] with ζ hζ; exact (solY1N1_derivs hζ hδ).2.deriv
    have hpos : 0 < ξ ^ 2 - 1 := by nlinarith [mem_Ioi.mp hξ]
    set w := Real.sqrt (ξ ^ 2 - 1)
    have hw0 : w ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hw_sq : w ^ 2 = ξ ^ 2 - 1 := Real.sq_sqrt hpos.le
    have hsum0 : Real.sqrt (ξ ^ 2 - 1) + ξ ≠ 0 :=
      (add_pos (Real.sqrt_pos.mpr hpos) (lt_trans zero_lt_one (mem_Ioi.mp hξ))).ne'
    have hdw : HasDerivAt (fun ζ : ℝ ↦ Real.sqrt (ζ ^ 2 - 1)) (ξ / w) ξ :=
      (((hasDerivAt_pow 2 ξ).sub_const 1).sqrt hpos.ne').congr_deriv
        (by dsimp [w]; field_simp [hw0])
    have hd_mw := ((hasDerivAt_id' ξ).const_mul (s * (Real.sqrt 3 / (6 * δ)))).fun_mul hdw
    have hd_log : HasDerivAt (fun ζ : ℝ ↦ Real.log (Real.sqrt (ζ ^ 2 - 1) + ζ)) (1 / w) ξ :=
      ((hdw.fun_add (hasDerivAt_id' ξ)).log hsum0).congr_deriv
        (by dsimp [w] at hw0 ⊢; field_simp [hw0, hsum0]; ring)
    have hd2Q :=
      (((hasDerivAt_const ξ _).fun_sub hd_mw).fun_sub
        (hd_log.const_mul (s * (Real.sqrt 3 / (6 * δ))))).congr_of_eventuallyEq hdQ_ev
    rw [hd2Q.deriv, (solY1N1_derivs (δ := δ) (C₃ := C₃) hξ hδ).1.deriv]
    have hw_eq : Real.sqrt (ξ ^ 2 - 1) = w := rfl
    simp only [hw_eq]; field_simp [hδ, hw0, h3_ne]; ring_nf; rw [h3, hw_sq]; ring
  have h2a := reduce_ode2a_of_ode1_ode2 (lam := 0) isOpen_Ioi
    (fun ξ hξ ↦ (solY1N1_contDiffAt δ C₃ s hξ).1.differentiableAt one_ne_zero)
    (fun ξ hξ ↦ (solY1N1_contDiffAt δ C₃ s hξ).2) hode1_all hode2_all ψ hψ
  exact ⟨by linarith [hode1_all ψ hψ], hode2_all ψ hψ, by simpa [mul_zero] using h2a⟩

/-- Pointwise agreement on `domY1N1` between `(solY1N1Sigma, solY1N1U)` and `(ansatzY1Sigma,
ansatzY1U 0)` evaluated on `(solY1N1P1, solY1N1Q1)`. -/
theorem solY1N1_eq_ansatzOn (δ C₃ s : ℝ) :
    Set.EqOn (solY1N1Sigma s) (ansatzY1Sigma (solY1N1P1 s)) domY1N1 ∧
      Set.EqOn (solY1N1U δ C₃ s) (ansatzY1U 0 (solY1N1Q1 δ C₃ s)) domY1N1 := by
  have hsqrt_div : ∀ p ∈ domY1N1,
      Real.sqrt (psi1 p ^ 2 - 1) = Real.sqrt ((p.2 + 1) ^ 2 - p.1 ^ 2) / p.1 :=
    fun p ⟨hyp, hlt⟩ ↦ by
      rw [psi1_apply, show ((p.2 + 1) / p.1) ^ 2 - 1 = ((p.2 + 1) ^ 2 - p.1 ^ 2) / p.1 ^ 2 by
        field_simp [hyp.ne'], Real.sqrt_div (by nlinarith), Real.sqrt_sq hyp.le]
  refine ⟨fun p hp ↦ by
    rw [solY1N1Sigma_apply, ansatzY1Sigma_apply, solY1N1P1_apply, hsqrt_div p hp]; ring,
    fun p ⟨hyp, hlt⟩ ↦ ?_⟩
  rw [solY1N1U_apply, ansatzY1U_apply, solY1N1Q1_apply, hsqrt_div p ⟨hyp, hlt⟩, zero_mul, add_zero]
  simp only [psi1_apply, ← add_div]; field_simp [hyp.ne']

/-- Closed-form `Y₁`-invariant solution theorem for `n = 1` (`λ = 0`) on `domY1N1`. -/
theorem solY1N1_isConstitutiveSolOn_and_invariant {δ C₃ s : ℝ} (hδ : δ ≠ 0) (hs : s ^ 2 = 1) :
    IsConstitutiveSolOn δ 1 1 domY1N1 (solY1N1Sigma s) (solY1N1U δ C₃ s) ∧
      IsGroupInvariantOn (toPointField (canonY1 0)) domY1N1
        (solY1N1Sigma s) (solY1N1U δ C₃ s) := by
  have hpsi : ∀ p ∈ domY1N1, 1 < psi1 p := fun p ⟨hyp, hlt⟩ ↦ by
    rw [psi1_apply, one_lt_div hyp]; exact hlt
  have hP_cd : ∀ p ∈ domY1N1, ContDiffAt ℝ 1 (solY1N1P1 s) (psi1 p) :=
    fun p hp ↦ (solY1N1_contDiffAt δ C₃ s (hpsi p hp)).1
  have hQ_cd : ∀ p ∈ domY1N1, ContDiffAt ℝ 2 (solY1N1Q1 δ C₃ s) (psi1 p) :=
    fun p hp ↦ (solY1N1_contDiffAt δ C₃ s (hpsi p hp)).2
  have hsol : IsConstitutiveSolOn δ 1 1 domY1N1
      (ansatzY1Sigma (solY1N1P1 s)) (ansatzY1U 0 (solY1N1Q1 δ C₃ s)) := by
    rw [ansatzY1_isConstitutiveSolOn_iff isOpen_domY1N1 hδ (fun p hp ↦ hp.1) hP_cd hQ_cd]
    exact fun p hp ↦ ⟨by linarith [(solY1N1_ode (C₃ := C₃) hδ hs (hpsi p hp)).1],
      (solY1N1_ode (C₃ := C₃) hδ hs (hpsi p hp)).2.1⟩
  have hinv := ansatzY1_isGroupInvariantOn (lam := 0) (Ω := domY1N1) (fun p hp ↦ hp.1) hP_cd
    fun p hp ↦ (hQ_cd p hp).of_le (by norm_num)
  rcases solY1N1_eq_ansatzOn δ C₃ s with ⟨hσ_eq, hu_eq⟩
  exact ⟨hsol.congr hσ_eq hu_eq, hinv.congr isOpen_domY1N1 hσ_eq hu_eq⟩

/-! ### 3. Generator `Y₂`: Similarity Reduction and Closed-Form Solutions -/

/-- Invariant surface condition for `Y₂ = canonY2 lam`:
`y σ_y + t σ_t = 0` and `y u_y + t u_t = u + λ t`. -/
theorem isGroupInvariantOn_canonY2_iff {lam : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ} :
    IsGroupInvariantOn (toPointField (canonY2 lam)) Ω σ u ↔
      ∀ p ∈ Ω,
        p.1 * partialFst σ p + p.2 * partialSnd σ p = 0 ∧
          p.1 * partialFst u p + p.2 * partialSnd u p = u p + lam * p.2 := by
  simp only [isGroupInvariantOn_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [(toPointField_canon_eq lam 0 ![p.1, p.2, σ p, u p]).2.1]; simp

/-- Similarity variable `ψ₂(y, t) = y / t` for `Y₂`. -/
noncomputable def psi2 (p : ℝ × ℝ) : ℝ := p.1 / p.2
/-- Group-invariant stress ansatz `σ(y, t) = P₂(y / t)` for `Y₂`. -/
noncomputable def ansatzY2Sigma (P₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := P₂ (psi2 p)
/-- Group-invariant displacement ansatz `u(y, t) = t Q₂(y / t) + λ t ln t` for `Y₂`. -/
noncomputable def ansatzY2U (lam : ℝ) (Q₂ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * Q₂ (psi2 p) + lam * p.2 * Real.log p.2

/-- Pointwise evaluation of `psi2`. -/
@[simp] theorem psi2_apply (p : ℝ × ℝ) : psi2 p = p.1 / p.2 := by rfl
/-- Pointwise evaluation of `ansatzY2Sigma`. -/
@[simp] theorem ansatzY2Sigma_apply (P₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY2Sigma P₂ p = P₂ (psi2 p) := by rfl
/-- Pointwise evaluation of `ansatzY2U`. -/
@[simp] theorem ansatzY2U_apply (lam : ℝ) (Q₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY2U lam Q₂ p = p.2 * Q₂ (psi2 p) + lam * p.2 * Real.log p.2 := by rfl

private lemma hasDerivAt_psi2_fst (p : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ ↦ psi2 (y, p.2)) (1 / p.2) p.1 := by
  simpa [psi2_apply] using (hasDerivAt_id' p.1).div_const p.2

private lemma hasDerivAt_psi2_snd {p : ℝ × ℝ} (ht : 0 < p.2) :
    HasDerivAt (fun t : ℝ ↦ psi2 (p.1, t)) (-psi2 p / p.2) p.2 := by
  simpa [psi2_apply, div_eq_mul_inv, sq] using
    ((hasDerivAt_inv ht.ne').const_mul p.1).congr_deriv
      (by simp; field_simp [ht.ne'])

private lemma ansatzY2_partials {lam : ℝ} {P₂ Q₂ : ℝ → ℝ} {p : ℝ × ℝ} (ht : 0 < p.2)
    (hP₂ : DifferentiableAt ℝ P₂ (psi2 p)) (hQ₂ : DifferentiableAt ℝ Q₂ (psi2 p)) :
    partialFst (ansatzY2Sigma P₂) p = deriv P₂ (psi2 p) * (1 / p.2) ∧
      partialSnd (ansatzY2Sigma P₂) p = deriv P₂ (psi2 p) * (-psi2 p / p.2) ∧
      partialFst (ansatzY2U lam Q₂) p = deriv Q₂ (psi2 p) ∧
      partialSnd (ansatzY2U lam Q₂) p =
        Q₂ (psi2 p) - psi2 p * deriv Q₂ (psi2 p) + lam * Real.log p.2 + lam := by
  have ht0 : p.2 ≠ 0 := ht.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialFst_def]; exact (hP₂.hasDerivAt.comp p.1 (hasDerivAt_psi2_fst p)).deriv
  · rw [partialSnd_def]; exact (hP₂.hasDerivAt.comp p.2 (hasDerivAt_psi2_snd ht)).deriv
  · rw [partialFst_def]
    have hcomp : HasDerivAt (fun y ↦ Q₂ (psi2 (y, p.2))) (deriv Q₂ (psi2 p) * (1 / p.2)) p.1 :=
      hQ₂.hasDerivAt.comp p.1 (hasDerivAt_psi2_fst p)
    have hd := (hcomp.const_mul p.2).add_const (lam * p.2 * Real.log p.2)
    change deriv (fun y ↦ p.2 * Q₂ (psi2 (y, p.2)) + lam * p.2 * Real.log p.2) p.1 = _
    rw [hd.deriv]; field_simp [ht0]
  · rw [partialSnd_def]
    have hcomp : HasDerivAt (fun t ↦ Q₂ (psi2 (p.1, t)))
        (deriv Q₂ (psi2 p) * (-psi2 p / p.2)) p.2 :=
      hQ₂.hasDerivAt.comp p.2 (hasDerivAt_psi2_snd ht)
    have hsum := ((hasDerivAt_id' p.2).fun_mul hcomp).fun_add
      (((hasDerivAt_id' p.2).const_mul lam).fun_mul (Real.hasDerivAt_log ht0))
    change deriv (fun t ↦ t * Q₂ (psi2 (p.1, t)) + lam * t * Real.log t) p.2 = _
    rw [hsum.deriv]; field_simp [ht0]; ring

/-- On `Ω ⊆ {p | 0 < p.2}`, `(ansatzY2Sigma P₂, ansatzY2U lam Q₂)` satisfies `Y₂` invariance. -/
theorem ansatzY2_isGroupInvariantOn {lam : ℝ} {Ω : Set (ℝ × ℝ)} {P₂ Q₂ : ℝ → ℝ}
    (ht : ∀ p ∈ Ω, 0 < p.2) (hP₂ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₂ (psi2 p))
    (hQ₂ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Q₂ (psi2 p)) :
    IsGroupInvariantOn (toPointField (canonY2 lam)) Ω (ansatzY2Sigma P₂) (ansatzY2U lam Q₂) := by
  rw [isGroupInvariantOn_canonY2_iff]; intro p hp
  have ht0 : p.2 ≠ 0 := (ht p hp).ne'
  rcases ansatzY2_partials (ht p hp) ((hP₂ p hp).differentiableAt one_ne_zero)
    ((hQ₂ p hp).differentiableAt one_ne_zero) with ⟨hσy, hσt, huy, hut⟩
  rw [hσy, hσt, huy, hut, ansatzY2U_apply]
  exact ⟨by simp only [psi2_apply]; field_simp [ht0]; ring,
    by simp only [psi2_apply]; field_simp [ht0]; ring⟩

/-- On open `Ω ⊆ {p | 0 < p.2}`, `(ansatzY2Sigma P₂, ansatzY2U lam Q₂)` solves the PDE system
(`β = 1`, `δ ≠ 0`) iff `δ Q₂' - P₂ (1 + P₂²)^n = 0` and `δ ψ₂² Q₂'' - P₂' + δ λ = 0` on `Ω`. -/
theorem ansatzY2_isConstitutiveSolOn_iff {δ lam n : ℝ} {Ω : Set (ℝ × ℝ)} {P₂ Q₂ : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hδ : δ ≠ 0) (ht : ∀ p ∈ Ω, 0 < p.2)
    (hP₂ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₂ (psi2 p)) (hQ₂ : ∀ p ∈ Ω, ContDiffAt ℝ 2 Q₂ (psi2 p)) :
    IsConstitutiveSolOn δ 1 n Ω (ansatzY2Sigma P₂) (ansatzY2U lam Q₂) ↔
      ∀ p ∈ Ω,
        let ψ := psi2 p
        δ * deriv Q₂ ψ - P₂ ψ * (1 + P₂ ψ ^ 2) ^ n = 0 ∧
          δ * ψ ^ 2 * deriv (deriv Q₂) ψ - deriv P₂ ψ + δ * lam = 0 := by
  have hpsi_cd : ∀ k : WithTop ℕ∞, ∀ p ∈ Ω, ContDiffAt ℝ k psi2 p := fun _ p hp ↦
    contDiff_fst.contDiffAt.div contDiff_snd.contDiffAt (ht p hp).ne'
  have hσ_cd : ContDiffOn ℝ 1 (ansatzY2Sigma P₂) Ω := fun p hp ↦
    ((hP₂ p hp).comp p (hpsi_cd 1 p hp)).contDiffWithinAt
  have hu_cd : ContDiffOn ℝ 2 (ansatzY2U lam Q₂) Ω := fun p hp ↦
    ((contDiff_snd.contDiffAt.mul ((hQ₂ p hp).comp p (hpsi_cd 2 p hp))).add
      ((contDiff_const.mul contDiff_snd).contDiffAt.mul
        (contDiff_snd.contDiffAt.log (ht p hp).ne'))).contDiffWithinAt
  have hut_eq : Set.EqOn (partialSnd (ansatzY2U lam Q₂))
      (fun q ↦ Q₂ (psi2 q) - psi2 q * deriv Q₂ (psi2 q) + lam * Real.log q.2 + lam) Ω :=
    fun q hq ↦ (ansatzY2_partials (ht q hq) ((hP₂ q hq).differentiableAt one_ne_zero)
      (((hQ₂ q hq).of_le (by norm_num)).differentiableAt one_ne_zero)).2.2.2
  rw [isConstitutiveSolOn_iff]
  simp only [hΩ, hδ, ne_eq, not_false_eq_true, hσ_cd, hu_cd, true_and]
  refine forall₂_congr fun p hp ↦ ?_
  have ht0 : p.2 ≠ 0 := (ht p hp).ne'
  rcases ansatzY2_partials (ht p hp) ((hP₂ p hp).differentiableAt one_ne_zero)
    (((hQ₂ p hp).of_le (by norm_num)).differentiableAt one_ne_zero) with ⟨hσy, -, huy, -⟩
  have hutt : partialSnd (partialSnd (ansatzY2U lam Q₂)) p =
      (psi2 p ^ 2 * deriv (deriv Q₂) (psi2 p) + lam) / p.2 := by
    rw [partialSnd_congrOn hΩ hp hut_eq, partialSnd_def]
    have hc1 : HasDerivAt (fun t ↦ Q₂ (psi2 (p.1, t)))
        (deriv Q₂ (psi2 p) * (-psi2 p / p.2)) p.2 :=
      (((hQ₂ p hp).of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt.comp p.2
        (hasDerivAt_psi2_snd (ht p hp))
    have hc2 : HasDerivAt (fun t ↦ deriv Q₂ (psi2 (p.1, t)))
        (deriv (deriv Q₂) (psi2 p) * (-psi2 p / p.2)) p.2 :=
      (differentiableAt_deriv_of_contDiffAt2 (hQ₂ p hp)).hasDerivAt.comp p.2
        (hasDerivAt_psi2_snd (ht p hp))
    have htot := ((hc1.fun_sub ((hasDerivAt_psi2_snd (ht p hp)).fun_mul hc2)).fun_add
      ((Real.hasDerivAt_log ht0).const_mul lam)).add_const lam
    change deriv (fun t ↦ Q₂ (psi2 (p.1, t)) - psi2 (p.1, t) * deriv Q₂ (psi2 (p.1, t)) +
      lam * Real.log t + lam) p.2 = _
    rw [htot.deriv]; field_simp [ht0]; ring
  rw [hσy, hutt, huy, ansatzY2Sigma_apply]
  refine ⟨fun ⟨he1, he2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨by field_simp [ht0]; linarith,
    by field_simp [hδ]; linarith⟩⟩
  have h2 := congr_arg (δ * ·) he2; field_simp [hδ] at h2
  have h1 := congr_arg (p.2 * ·) he1; field_simp [ht0] at h1
  exact ⟨by linarith, by linarith⟩

/-- Constant stress field `σ(y, t) = C₄` for `Y₂` (`λ = 0`, arbitrary `n`). -/
def solY2GenSigma (C₄ : ℝ) (_ : ℝ × ℝ) : ℝ := C₄
/-- Displacement field `u(y, t) = (1 / δ) C₄ (1 + C₄²)^n y + C₅ t` for `Y₂` (`λ = 0`). -/
noncomputable def solY2GenU (δ n C₄ C₅ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / δ) * C₄ * (1 + C₄ ^ 2) ^ n * p.1 + C₅ * p.2

/-- Pointwise evaluation of `solY2GenSigma`. -/
@[simp] theorem solY2GenSigma_apply (C₄ : ℝ) (p : ℝ × ℝ) : solY2GenSigma C₄ p = C₄ := by rfl
/-- Pointwise evaluation of `solY2GenU`. -/
@[simp] theorem solY2GenU_apply (δ n C₄ C₅ : ℝ) (p : ℝ × ℝ) :
    solY2GenU δ n C₄ C₅ p = (1 / δ) * C₄ * (1 + C₄ ^ 2) ^ n * p.1 + C₅ * p.2 := by rfl

/-- Global `Y₂`-invariant solution `(solY2GenSigma C₄, solY2GenU δ n C₄ C₅)` on `ℝ × ℝ`. -/
theorem solY2Gen_isConstitutiveSolOn_and_invariant {δ n C₄ C₅ : ℝ} (hδ : δ ≠ 0) :
    IsConstitutiveSolOn δ 1 n Set.univ (solY2GenSigma C₄) (solY2GenU δ n C₄ C₅) ∧
      IsGroupInvariantOn (toPointField (canonY2 0)) Set.univ
        (solY2GenSigma C₄) (solY2GenU δ n C₄ C₅) := by
  refine ⟨constStressSol_isConstitutiveSolOn hδ, ?_⟩
  rw [isGroupInvariantOn_canonY2_iff]; intro p _
  have huy : partialFst (solY2GenU δ n C₄ C₅) p = (1 / δ) * C₄ * (1 + C₄ ^ 2) ^ n := by
    rw [partialFst_def]
    have hd := ((hasDerivAt_id' p.1).const_mul ((1 / δ) * C₄ * (1 + C₄ ^ 2) ^ n)).add_const
      (C₅ * p.2)
    change deriv (fun x ↦ (1 / δ) * C₄ * (1 + C₄ ^ 2) ^ n * x + C₅ * p.2) p.1 = _
    rw [hd.deriv, mul_one]
  have hut : partialSnd (solY2GenU δ n C₄ C₅) p = C₅ := by
    rw [partialSnd_def]
    have hd := ((hasDerivAt_id' p.2).const_mul C₅).const_add
      ((1 / δ) * C₄ * (1 + C₄ ^ 2) ^ n * p.1)
    change deriv (fun t ↦ (1 / δ) * C₄ * (1 + C₄ ^ 2) ^ n * p.1 + C₅ * t) p.2 = _
    rw [hd.deriv, mul_one]
  rw [show partialFst (solY2GenSigma C₄) p = 0 from partialFst_const C₄ p,
    show partialSnd (solY2GenSigma C₄) p = 0 from partialSnd_const C₄ p, huy, hut, solY2GenU_apply]
  exact ⟨by ring, by ring⟩

/-- Open planar cone `domY2N1 = {(y, t) | y ≠ 0 ∧ y² < t²}` for `Y₂` (`n = 1, λ = 0`). -/
def domY2N1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.1 ^ 2 < p.2 ^ 2}
/-- Closed-form stress `σ(y, t) = s √(t² - y²) / (√3 y)` (`s² = 1`) for `Y₂` (`λ = 0, n = 1`). -/
noncomputable def solY2N1Sigma (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  s * Real.sqrt (p.2 ^ 2 - p.1 ^ 2) / (Real.sqrt 3 * p.1)
/-- Closed-form real-valued displacement `u(y, t)` for `Y₂` (`λ = 0, n = 1`) on `domY2N1`,
using `Real.artanh (√(t² - y²) / t)` with `|√(t² - y²) / t| < 1` (repairing over `ℝ` the
reciprocal argument `t / √(t² - y²)` whose magnitude exceeds `1` for `y ≠ 0`). -/
noncomputable def solY2N1U (δ C₆ s : ℝ) (p : ℝ × ℝ) : ℝ :=
  C₆ * p.2 -
    s * (Real.sqrt 3 / (18 * δ)) *
      ((p.2 ^ 2 - 4 * p.1 ^ 2) * Real.sqrt (p.2 ^ 2 - p.1 ^ 2) / p.1 ^ 2) -
    s * (Real.sqrt 3 / (6 * δ)) * p.2 *
      Real.artanh (Real.sqrt (p.2 ^ 2 - p.1 ^ 2) / p.2)

/-- Membership characterization of `domY2N1`. -/
@[simp] theorem mem_domY2N1 {p : ℝ × ℝ} : p ∈ domY2N1 ↔ p.1 ≠ 0 ∧ p.1 ^ 2 < p.2 ^ 2 := Iff.rfl
/-- `domY2N1` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_domY2N1 : IsOpen domY2N1 :=
  (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt (continuous_fst.pow 2) (continuous_snd.pow 2))
/-- Pointwise evaluation of `solY2N1Sigma`. -/
@[simp] theorem solY2N1Sigma_apply (s : ℝ) (p : ℝ × ℝ) :
    solY2N1Sigma s p = s * Real.sqrt (p.2 ^ 2 - p.1 ^ 2) / (Real.sqrt 3 * p.1) := by rfl
/-- Pointwise evaluation of `solY2N1U`. -/
@[simp] theorem solY2N1U_apply (δ C₆ s : ℝ) (p : ℝ × ℝ) :
    solY2N1U δ C₆ s p =
      C₆ * p.2 -
        s * (Real.sqrt 3 / (18 * δ)) *
          ((p.2 ^ 2 - 4 * p.1 ^ 2) * Real.sqrt (p.2 ^ 2 - p.1 ^ 2) / p.1 ^ 2) -
        s * (Real.sqrt 3 / (6 * δ)) * p.2 *
          Real.artanh (Real.sqrt (p.2 ^ 2 - p.1 ^ 2) / p.2) := by rfl

/-- On `domY2N1`, the argument `√(t² - y²) / t` of `Real.artanh` lies strictly in `(-1, 1)`. -/
theorem domY2N1_artanh_arg_mem_Ioo {p : ℝ × ℝ} (hp : p ∈ domY2N1) :
    Real.sqrt (p.2 ^ 2 - p.1 ^ 2) / p.2 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hy2 : 0 < p.1 ^ 2 := sq_pos_of_ne_zero hp.1
  have ht2 : 0 < p.2 ^ 2 := lt_trans hy2 hp.2
  set r := Real.sqrt (p.2 ^ 2 - p.1 ^ 2) / p.2
  have hr2 : r ^ 2 < 1 := by
    dsimp [r]; rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hp.2.le), div_lt_one ht2]; linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Explicit nonemptiness and nonvanishing witness `(1, 2) ∈ domY2N1` for `solY2N1Sigma`. -/
theorem domY2N1_witness : (1, 2) ∈ domY2N1 ∧ solY2N1Sigma 1 (1, 2) ≠ 0 :=
  ⟨⟨by norm_num, by norm_num⟩, by
    simp only [solY2N1Sigma_apply, one_mul, mul_one]
    exact (div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))).ne'⟩

private lemma contDiffAt_artanh_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (m : WithTop ℕ∞) :
    ContDiffAt ℝ m Real.artanh x := by
  have hev : Real.artanh =ᶠ[nhds x] fun z ↦ 1 / 2 * Real.log ((1 + z) / (1 - z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact Real.artanh_eq_half_log (Ioo_subset_Icc_self hz)
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - x := by linarith [hx.2]
  exact (contDiff_const.contDiffAt.mul
    (((contDiff_const.add contDiff_id).contDiffAt.div
      (contDiff_const.sub contDiff_id).contDiffAt h2.ne').log
      (div_pos h1 h2).ne')).congr_of_eventuallyEq hev

private lemma solY2N1_aux {p : ℝ × ℝ} (hp : p ∈ domY2N1) :
    let R := Real.sqrt (p.2 ^ 2 - p.1 ^ 2)
    p.2 ≠ 0 ∧ R ≠ 0 ∧ R ^ 2 = p.2 ^ 2 - p.1 ^ 2 ∧ 1 - (R / p.2) ^ 2 = p.1 ^ 2 / p.2 ^ 2 ∧
      HasDerivAt (fun y : ℝ ↦ Real.sqrt (p.2 ^ 2 - y ^ 2)) (-p.1 / R) p.1 ∧
      HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - p.1 ^ 2)) (p.2 / R) p.2 ∧
      HasDerivAt (fun t : ℝ ↦ Real.artanh (Real.sqrt (t ^ 2 - p.1 ^ 2) / t)) (1 / R) p.2 := by
  have harg := domY2N1_artanh_arg_mem_Ioo hp
  rcases hp with ⟨hy0, hlt⟩
  have ht0 : p.2 ≠ 0 := fun h ↦ by linarith [sq_nonneg p.1, show p.2 ^ 2 = 0 by simp [h], hlt]
  have hsub : 0 < p.2 ^ 2 - p.1 ^ 2 := sub_pos.mpr hlt
  set R := Real.sqrt (p.2 ^ 2 - p.1 ^ 2)
  have hR_eq : Real.sqrt (p.2 ^ 2 - p.1 ^ 2) = R := rfl
  have hR0 : R ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  have hR_sq : R ^ 2 = p.2 ^ 2 - p.1 ^ 2 := Real.sq_sqrt hsub.le
  have hdR_y : HasDerivAt (fun y : ℝ ↦ Real.sqrt (p.2 ^ 2 - y ^ 2)) (-p.1 / R) p.1 :=
    (((hasDerivAt_pow 2 p.1).const_sub (p.2 ^ 2)).sqrt hsub.ne').congr_deriv
      (by simp only [hR_eq]; norm_num; field_simp [hR0])
  have hdR_t : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - p.1 ^ 2)) (p.2 / R) p.2 :=
    (((hasDerivAt_pow 2 p.2).sub_const (p.1 ^ 2)).sqrt hsub.ne').congr_deriv
      (by simp only [hR_eq]; norm_num; field_simp [hR0])
  have h1_art : 1 - (R / p.2) ^ 2 = p.1 ^ 2 / p.2 ^ 2 := by
    rw [div_pow, hR_sq]; field_simp [ht0]; ring
  have hd_quot : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 - p.1 ^ 2) / t)
      (p.1 ^ 2 / (p.2 ^ 2 * R)) p.2 :=
    (hdR_t.div (hasDerivAt_id' p.2) ht0).congr_deriv
      (by simp only [hR_eq]; field_simp [ht0, hR0]; ring_nf; linarith [hR_sq])
  exact ⟨ht0, hR0, hR_sq, h1_art, hdR_y, hdR_t, (hd_quot.artanh harg).congr_deriv
    (by simp only [hR_eq]; rw [h1_art]; field_simp [hy0, ht0, hR0])⟩

private lemma solY2N1_partials {δ C₆ s : ℝ} {p : ℝ × ℝ} (hp : p ∈ domY2N1) (hδ : δ ≠ 0) :
    let R := Real.sqrt (p.2 ^ 2 - p.1 ^ 2)
    partialFst (solY2N1Sigma s) p = -s * p.2 ^ 2 / (Real.sqrt 3 * p.1 ^ 2 * R) ∧
      partialSnd (solY2N1Sigma s) p = s * p.2 / (Real.sqrt 3 * p.1 * R) ∧
      partialFst (solY2N1U δ C₆ s) p =
        s * (Real.sqrt 3 / (9 * δ)) * R * (p.2 ^ 2 + 2 * p.1 ^ 2) / p.1 ^ 3 ∧
      partialSnd (solY2N1U δ C₆ s) p =
        C₆ - s * (Real.sqrt 3 / (6 * δ)) * (p.2 * R / p.1 ^ 2 + Real.artanh (R / p.2)) := by
  intro R
  have harg := domY2N1_artanh_arg_mem_Ioo hp
  rcases solY2N1_aux hp with ⟨ht0, hR0, hR_sq, h1_art, hdR_y, hdR_t, hd_art⟩
  have hy0 : p.1 ≠ 0 := hp.1
  have hR_eq : Real.sqrt (p.2 ^ 2 - p.1 ^ 2) = R := rfl
  simp only [hR_eq] at hR0 hR_sq h1_art hdR_y hdR_t hd_art
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialFst_def]
    exact (((hdR_y.const_mul s).div ((hasDerivAt_id' p.1).const_mul (Real.sqrt 3))
      (mul_ne_zero h3_ne hy0)).congr_deriv
      (by simp only [hR_eq]; field_simp [hy0, hR0, h3_ne]; ring_nf; rw [hR_sq]; ring)).deriv
  · rw [partialSnd_def]
    exact (((hdR_t.const_mul s).div_const (Real.sqrt 3 * p.1)).congr_deriv
      (by field_simp [hy0, hR0, h3_ne])).deriv
  · rw [partialFst_def]
    have hdA : HasDerivAt
        (fun y : ℝ ↦ (p.2 ^ 2 - 4 * y ^ 2) * Real.sqrt (p.2 ^ 2 - y ^ 2) / y ^ 2)
        ((-2 * p.2 ^ 4 + p.2 ^ 2 * p.1 ^ 2 + 4 * p.1 ^ 4) / (p.1 ^ 3 * R)) p.1 :=
      (((((hasDerivAt_pow 2 p.1).const_mul 4).const_sub (p.2 ^ 2)).fun_mul hdR_y).div
        (hasDerivAt_pow 2 p.1) (pow_ne_zero 2 hy0)).congr_deriv
        (by simp only [hR_eq]; norm_num; field_simp [hy0, hR0]; ring_nf; rw [hR_sq]; ring)
    have hdB : HasDerivAt (fun y : ℝ ↦ Real.artanh (Real.sqrt (p.2 ^ 2 - y ^ 2) / p.2))
        (-p.2 / (p.1 * R)) p.1 :=
      ((hdR_y.div_const p.2).artanh harg).congr_deriv
        (by simp only [hR_eq]; rw [h1_art]; field_simp [hy0, ht0, hR0])
    have hfull := ((hasDerivAt_const p.1 (C₆ * p.2)).fun_sub
      (hdA.const_mul (s * (Real.sqrt 3 / (18 * δ))))).fun_sub
      (hdB.const_mul (s * (Real.sqrt 3 / (6 * δ)) * p.2))
    change deriv (fun y ↦ C₆ * p.2 - s * (Real.sqrt 3 / (18 * δ)) *
      ((p.2 ^ 2 - 4 * y ^ 2) * Real.sqrt (p.2 ^ 2 - y ^ 2) / y ^ 2) -
      s * (Real.sqrt 3 / (6 * δ)) * p.2 * Real.artanh (Real.sqrt (p.2 ^ 2 - y ^ 2) / p.2)) p.1 = _
    rw [hfull.deriv]; field_simp [hδ, hy0, hR0]; ring_nf; rw [hR_sq]; ring
  · rw [partialSnd_def]
    have hdA : HasDerivAt
        (fun t : ℝ ↦ (t ^ 2 - 4 * p.1 ^ 2) * Real.sqrt (t ^ 2 - p.1 ^ 2) / p.1 ^ 2)
        ((3 * p.2 ^ 3 - 6 * p.2 * p.1 ^ 2) / (p.1 ^ 2 * R)) p.2 :=
      ((((hasDerivAt_pow 2 p.2).sub_const (4 * p.1 ^ 2)).fun_mul hdR_t).div_const
        (p.1 ^ 2)).congr_deriv
        (by simp only [hR_eq]; norm_num; field_simp [hy0, hR0]; ring_nf; rw [hR_sq]; ring)
    have hdB := ((hasDerivAt_id' p.2).const_mul (s * (Real.sqrt 3 / (6 * δ)))).fun_mul hd_art
    have hfull := (((hasDerivAt_id' p.2).const_mul C₆).fun_sub
      (hdA.const_mul (s * (Real.sqrt 3 / (18 * δ))))).fun_sub hdB
    change deriv (fun t ↦ C₆ * t - s * (Real.sqrt 3 / (18 * δ)) *
      ((t ^ 2 - 4 * p.1 ^ 2) * Real.sqrt (t ^ 2 - p.1 ^ 2) / p.1 ^ 2) -
      s * (Real.sqrt 3 / (6 * δ)) * t * Real.artanh (Real.sqrt (t ^ 2 - p.1 ^ 2) / t)) p.2 = _
    rw [hfull.deriv]; simp only [hR_eq]; field_simp [hδ, hy0, hR0]; ring_nf; rw [hR_sq]; ring

/-- Closed-form `Y₂`-invariant solution theorem for `n = 1` (`λ = 0`) on `domY2N1`. -/
theorem solY2N1_isConstitutiveSolOn_and_invariant {δ C₆ s : ℝ} (hδ : δ ≠ 0) (hs : s ^ 2 = 1) :
    IsConstitutiveSolOn δ 1 1 domY2N1 (solY2N1Sigma s) (solY2N1U δ C₆ s) ∧
      IsGroupInvariantOn (toPointField (canonY2 0)) domY2N1
        (solY2N1Sigma s) (solY2N1U δ C₆ s) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hR_cd : ∀ k : WithTop ℕ∞, ∀ p ∈ domY2N1,
      ContDiffAt ℝ k (fun q : ℝ × ℝ ↦ Real.sqrt (q.2 ^ 2 - q.1 ^ 2)) p := fun _ p hp ↦ by
    simpa [Real.sqrt_eq_rpow] using
      (((contDiff_snd.pow 2).sub (contDiff_fst.pow 2)).contDiffAt).rpow_const_of_ne
        (sub_pos.mpr hp.2).ne'
  have hσ_cd : ContDiffOn ℝ 1 (solY2N1Sigma s) domY2N1 := fun p hp ↦
    ((contDiff_const.contDiffAt.mul (hR_cd 1 p hp)).div
      (contDiff_const.mul contDiff_fst).contDiffAt (mul_ne_zero h3_ne hp.1)).contDiffWithinAt
  have hu_cd : ContDiffOn ℝ 2 (solY2N1U δ C₆ s) domY2N1 := fun p hp ↦ by
    have hquot_cd := (hR_cd 2 p hp).div contDiff_snd.contDiffAt (solY2N1_aux hp).1
    have hart_cd : ContDiffAt ℝ 2
        (fun q : ℝ × ℝ ↦ Real.artanh (Real.sqrt (q.2 ^ 2 - q.1 ^ 2) / q.2)) p :=
      ContDiffAt.comp (g := Real.artanh) p
        (contDiffAt_artanh_of_mem_Ioo (domY2N1_artanh_arg_mem_Ioo hp) 2) hquot_cd
    exact ((((contDiff_const.mul contDiff_snd).contDiffAt.sub
      (contDiff_const.contDiffAt.mul
        ((((contDiff_snd.pow 2).sub (contDiff_const.mul (contDiff_fst.pow 2))).contDiffAt.mul
          (hR_cd 2 p hp)).div (contDiff_fst.pow 2).contDiffAt (pow_ne_zero 2 hp.1)))).sub
      ((contDiff_const.mul contDiff_snd).contDiffAt.mul hart_cd))).contDiffWithinAt
  have hut_eq : Set.EqOn (partialSnd (solY2N1U δ C₆ s))
      (fun q ↦ C₆ - s * (Real.sqrt 3 / (6 * δ)) *
        (q.2 * Real.sqrt (q.2 ^ 2 - q.1 ^ 2) / q.1 ^ 2 +
          Real.artanh (Real.sqrt (q.2 ^ 2 - q.1 ^ 2) / q.2))) domY2N1 :=
    fun q hq ↦ (solY2N1_partials hq hδ).2.2.2
  refine ⟨isConstitutiveSolOn_iff.mpr ⟨isOpen_domY2N1, hδ, hσ_cd, hu_cd, fun p hp ↦ ?_⟩, ?_⟩
  · set R := Real.sqrt (p.2 ^ 2 - p.1 ^ 2)
    have hR_eq : Real.sqrt (p.2 ^ 2 - p.1 ^ 2) = R := rfl
    rcases solY2N1_aux hp with ⟨-, hR0, hR_sq, -, -, hdR_t, hd_art⟩
    simp only [hR_eq] at hR0 hR_sq hdR_t hd_art
    rcases solY2N1_partials (C₆ := C₆) (s := s) hp hδ with ⟨hσy, -, huy, -⟩
    have hy0 : p.1 ≠ 0 := hp.1
    have hutt : partialSnd (partialSnd (solY2N1U δ C₆ s)) p =
        -s * (Real.sqrt 3 / (3 * δ)) * p.2 ^ 2 / (p.1 ^ 2 * R) := by
      rw [partialSnd_congrOn isOpen_domY2N1 hp hut_eq, partialSnd_def]
      have hd_m1 : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (t ^ 2 - p.1 ^ 2) / p.1 ^ 2)
          ((2 * p.2 ^ 2 - p.1 ^ 2) / (p.1 ^ 2 * R)) p.2 :=
        (((hasDerivAt_id' p.2).fun_mul hdR_t).div_const (p.1 ^ 2)).congr_deriv
          (by simp only [hR_eq]; field_simp [hy0, hR0]; ring_nf; rw [hR_sq]; ring)
      have htot := (hasDerivAt_const p.2 C₆).fun_sub
        ((hd_m1.fun_add hd_art).const_mul (s * (Real.sqrt 3 / (6 * δ))))
      change deriv (fun t ↦ C₆ - s * (Real.sqrt 3 / (6 * δ)) *
        (t * Real.sqrt (t ^ 2 - p.1 ^ 2) / p.1 ^ 2 +
          Real.artanh (Real.sqrt (t ^ 2 - p.1 ^ 2) / t))) p.2 = _
      rw [htot.deriv]; field_simp [hδ, hy0, hR0]; ring
    rw [hσy, hutt, huy, solY2N1Sigma_apply, Real.rpow_one]
    simp only [hR_eq]
    have hsq : (s * R / (Real.sqrt 3 * p.1)) ^ 2 = (p.2 ^ 2 - p.1 ^ 2) / (3 * p.1 ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, hs, hR_sq, h3, one_mul]
    exact ⟨by field_simp [hδ, hy0, hR0, h3_ne]; ring_nf; rw [h3],
      by rw [hsq]; field_simp [hδ, hy0, h3_ne]; ring_nf; rw [h3]; ring⟩
  · rw [isGroupInvariantOn_canonY2_iff]; intro p hp
    rcases solY2N1_partials (C₆ := C₆) (s := s) hp hδ with ⟨hσy, hσt, huy, hut⟩
    have hR0 : Real.sqrt (p.2 ^ 2 - p.1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hp.2)).ne'
    rw [hσy, hσt, huy, hut, solY2N1U_apply, zero_mul, add_zero]
    exact ⟨by field_simp [hp.1, hR0, h3_ne]; ring, by field_simp [hδ, hp.1]; ring⟩

/-! ### 4. Generators `Y₃, Y₄, Y₅, Y₇, Y₈`: Remaining Optimal-System Reductions and Solutions -/

/-- Invariant surface condition for `Y₃ = canonY3 mu`: `μ σ_y + σ_t = 0` and `μ u_y + u_t = t`. -/
theorem isGroupInvariantOn_canonY3_iff {mu : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ} :
    IsGroupInvariantOn (toPointField (canonY3 mu)) Ω σ u ↔
      ∀ p ∈ Ω,
        mu * partialFst σ p + partialSnd σ p = 0 ∧
          mu * partialFst u p + partialSnd u p = p.2 := by
  simp only [isGroupInvariantOn_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [(toPointField_canon_eq 0 mu ![p.1, p.2, σ p, u p]).2.2.1]; simp

/-- Similarity variable `ψ₃(y, t) = y - μ t` for `Y₃`. -/
def psi3 (mu : ℝ) (p : ℝ × ℝ) : ℝ := p.1 - mu * p.2
/-- Group-invariant stress ansatz `σ(y, t) = P₃(y - μ t)` for `Y₃`. -/
def ansatzY3Sigma (mu : ℝ) (P₃ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := P₃ (psi3 mu p)
/-- Group-invariant displacement ansatz `u(y, t) = t² / 2 + Q₃(y - μ t)` for `Y₃`. -/
noncomputable def ansatzY3U (mu : ℝ) (Q₃ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 / 2 + Q₃ (psi3 mu p)

/-- Pointwise evaluation of `psi3`. -/
@[simp] theorem psi3_apply (mu : ℝ) (p : ℝ × ℝ) : psi3 mu p = p.1 - mu * p.2 := by rfl
/-- Pointwise evaluation of `ansatzY3Sigma`. -/
@[simp] theorem ansatzY3Sigma_apply (mu : ℝ) (P₃ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY3Sigma mu P₃ p = P₃ (psi3 mu p) := by rfl
/-- Pointwise evaluation of `ansatzY3U`. -/
@[simp] theorem ansatzY3U_apply (mu : ℝ) (Q₃ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY3U mu Q₃ p = p.2 ^ 2 / 2 + Q₃ (psi3 mu p) := by rfl

private lemma ansatzY3_partials {mu : ℝ} {P₃ Q₃ : ℝ → ℝ} {p : ℝ × ℝ}
    (hP₃ : DifferentiableAt ℝ P₃ (psi3 mu p)) (hQ₃ : DifferentiableAt ℝ Q₃ (psi3 mu p)) :
    partialFst (ansatzY3Sigma mu P₃) p = deriv P₃ (psi3 mu p) ∧
      partialSnd (ansatzY3Sigma mu P₃) p = -mu * deriv P₃ (psi3 mu p) ∧
      partialFst (ansatzY3U mu Q₃) p = deriv Q₃ (psi3 mu p) ∧
      partialSnd (ansatzY3U mu Q₃) p = p.2 - mu * deriv Q₃ (psi3 mu p) := by
  have hdf : HasDerivAt (fun y : ℝ ↦ psi3 mu (y, p.2)) 1 p.1 :=
    (hasDerivAt_id' p.1).sub_const (mu * p.2)
  have hds : HasDerivAt (fun t : ℝ ↦ psi3 mu (p.1, t)) (-mu) p.2 :=
    (((hasDerivAt_id' p.2).const_mul mu).const_sub p.1).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partialFst_def]; exact ((hP₃.hasDerivAt.comp p.1 hdf).congr_deriv (mul_one _)).deriv
  · rw [partialSnd_def]; exact ((hP₃.hasDerivAt.comp p.2 hds).congr_deriv (by ring)).deriv
  · rw [partialFst_def]
    have hcomp : HasDerivAt (fun y ↦ Q₃ (psi3 mu (y, p.2))) (deriv Q₃ (psi3 mu p)) p.1 :=
      (hQ₃.hasDerivAt.comp p.1 hdf).congr_deriv (mul_one _)
    exact (hcomp.const_add (p.2 ^ 2 / 2)).deriv
  · rw [partialSnd_def]
    have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) p.2 p.2 :=
      ((hasDerivAt_pow 2 p.2).div_const 2).congr_deriv (by norm_num)
    have hcomp : HasDerivAt (fun t ↦ Q₃ (psi3 mu (p.1, t))) (deriv Q₃ (psi3 mu p) * (-mu)) p.2 :=
      hQ₃.hasDerivAt.comp p.2 hds
    exact ((ht.fun_add hcomp).congr_deriv (by ring)).deriv

/-- `(ansatzY3Sigma mu P₃, ansatzY3U mu Q₃)` satisfies `Y₃` group invariance on `Ω`. -/
theorem ansatzY3_isGroupInvariantOn {mu : ℝ} {Ω : Set (ℝ × ℝ)} {P₃ Q₃ : ℝ → ℝ}
    (hP₃ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₃ (psi3 mu p))
    (hQ₃ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Q₃ (psi3 mu p)) :
    IsGroupInvariantOn (toPointField (canonY3 mu)) Ω (ansatzY3Sigma mu P₃) (ansatzY3U mu Q₃) := by
  rw [isGroupInvariantOn_canonY3_iff]; intro p hp
  rcases ansatzY3_partials ((hP₃ p hp).differentiableAt one_ne_zero)
    ((hQ₃ p hp).differentiableAt one_ne_zero) with ⟨hσy, hσt, huy, hut⟩
  rw [hσy, hσt, huy, hut]; exact ⟨by ring, by ring⟩

/-- On open `Ω`, `(ansatzY3Sigma mu P₃, ansatzY3U mu Q₃)` solves the PDE system (`β = 1`, `δ ≠ 0`)
iff `P₃' - δ - μ² δ Q₃'' = 0` and `δ Q₃' - P₃ (1 + P₃²)^n = 0` on `Ω`. -/
theorem ansatzY3_isConstitutiveSolOn_iff {δ mu n : ℝ} {Ω : Set (ℝ × ℝ)} {P₃ Q₃ : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hδ : δ ≠ 0) (hP₃ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₃ (psi3 mu p))
    (hQ₃ : ∀ p ∈ Ω, ContDiffAt ℝ 2 Q₃ (psi3 mu p)) :
    IsConstitutiveSolOn δ 1 n Ω (ansatzY3Sigma mu P₃) (ansatzY3U mu Q₃) ↔
      ∀ p ∈ Ω,
        let ψ := psi3 mu p
        deriv P₃ ψ - δ - mu ^ 2 * δ * deriv (deriv Q₃) ψ = 0 ∧
          δ * deriv Q₃ ψ - P₃ ψ * (1 + P₃ ψ ^ 2) ^ n = 0 := by
  have hpsi_cd : ∀ k : WithTop ℕ∞, ContDiff ℝ k (psi3 mu) := fun _ ↦
    contDiff_fst.sub (contDiff_const.mul contDiff_snd)
  have hσ_cd : ContDiffOn ℝ 1 (ansatzY3Sigma mu P₃) Ω := fun p hp ↦
    ((hP₃ p hp).comp p (hpsi_cd 1).contDiffAt).contDiffWithinAt
  have hu_cd : ContDiffOn ℝ 2 (ansatzY3U mu Q₃) Ω := fun p hp ↦
    (((contDiff_snd.pow 2).div_const 2).contDiffAt.add
      ((hQ₃ p hp).comp p (hpsi_cd 2).contDiffAt)).contDiffWithinAt
  have hut_eq : Set.EqOn (partialSnd (ansatzY3U mu Q₃))
      (fun q ↦ q.2 - mu * deriv Q₃ (psi3 mu q)) Ω := fun q hq ↦
    (ansatzY3_partials ((hP₃ q hq).differentiableAt one_ne_zero)
      (((hQ₃ q hq).of_le (by norm_num)).differentiableAt one_ne_zero)).2.2.2
  rw [isConstitutiveSolOn_iff]
  simp only [hΩ, hδ, ne_eq, not_false_eq_true, hσ_cd, hu_cd, true_and]
  refine forall₂_congr fun p hp ↦ ?_
  rcases ansatzY3_partials ((hP₃ p hp).differentiableAt one_ne_zero)
    (((hQ₃ p hp).of_le (by norm_num)).differentiableAt one_ne_zero) with ⟨hσy, -, huy, -⟩
  have hutt : partialSnd (partialSnd (ansatzY3U mu Q₃)) p =
      1 + mu ^ 2 * deriv (deriv Q₃) (psi3 mu p) := by
    rw [partialSnd_congrOn hΩ hp hut_eq, partialSnd_def]
    have hds : HasDerivAt (fun t : ℝ ↦ psi3 mu (p.1, t)) (-mu) p.2 :=
      (((hasDerivAt_id' p.2).const_mul mu).const_sub p.1).congr_deriv (by ring)
    have hc := (differentiableAt_deriv_of_contDiffAt2 (hQ₃ p hp)).hasDerivAt.comp p.2 hds
    change deriv (fun t ↦ t - mu * (deriv Q₃ ∘ fun s ↦ psi3 mu (p.1, s)) t) p.2 = _
    exact (((hasDerivAt_id' p.2).fun_sub (hc.const_mul mu)).congr_deriv (by ring)).deriv
  rw [hσy, hutt, huy, ansatzY3Sigma_apply]
  refine ⟨fun ⟨he1, he2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by field_simp [hδ]; linarith⟩⟩
  have h2 := congr_arg (δ * ·) he2; field_simp [hδ] at h2
  exact ⟨by linarith, by linarith⟩

/-- Closed-form stress `σ(y, t) = δ y + C₇` for `Y₃` (`μ = 0`). -/
def solY3Sigma (δ C₇ : ℝ) (p : ℝ × ℝ) : ℝ := δ * p.1 + C₇
/-- Closed-form displacement `u(y, t)` for `Y₃` (`μ = 0`). -/
noncomputable def solY3U (δ n C₇ C₈ : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 / 2 +
    (1 / (2 * δ ^ 2 * (n + 1))) * (1 + C₇ ^ 2 + δ ^ 2 * p.1 ^ 2 + 2 * δ * C₇ * p.1) ^ (n + 1) +
    C₈

/-- Pointwise evaluation of `solY3Sigma`. -/
@[simp] theorem solY3Sigma_apply (δ C₇ : ℝ) (p : ℝ × ℝ) :
    solY3Sigma δ C₇ p = δ * p.1 + C₇ := by rfl
/-- Pointwise evaluation of `solY3U`. -/
@[simp] theorem solY3U_apply (δ n C₇ C₈ : ℝ) (p : ℝ × ℝ) :
    solY3U δ n C₇ C₈ p =
      p.2 ^ 2 / 2 +
        (1 / (2 * δ ^ 2 * (n + 1))) *
          (1 + C₇ ^ 2 + δ ^ 2 * p.1 ^ 2 + 2 * δ * C₇ * p.1) ^ (n + 1) + C₈ := by rfl

/-- Global `Y₃`-invariant solution `(solY3Sigma δ C₇, solY3U δ n C₇ C₈)` on `ℝ × ℝ` for `μ = 0`. -/
theorem solY3_isConstitutiveSolOn_and_invariant {δ n C₇ C₈ : ℝ} (hδ : δ ≠ 0) (hn : n + 1 ≠ 0) :
    IsConstitutiveSolOn δ 1 n Set.univ (solY3Sigma δ C₇) (solY3U δ n C₇ C₈) ∧
      IsGroupInvariantOn (toPointField (canonY3 0)) Set.univ
        (solY3Sigma δ C₇) (solY3U δ n C₇ C₈) := by
  have heqU : Set.EqOn (solY3U δ n C₇ C₈)
      (fun p : ℝ × ℝ ↦ p.2 ^ 2 / 2 +
        (1 / (2 * δ ^ 2 * (n + 1))) * (1 + (δ * p.1 + C₇) ^ 2) ^ (n + 1) + C₈) Set.univ :=
    fun p _ ↦ by
      simp only [solY3U_apply]
      rw [show 1 + C₇ ^ 2 + δ ^ 2 * p.1 ^ 2 + 2 * δ * C₇ * p.1 = 1 + (δ * p.1 + C₇) ^ 2 by ring]
  refine ⟨(linearStressSol_isConstitutiveSolOn hδ zero_lt_one hn).congr (fun _ _ ↦ rfl) heqU, ?_⟩
  rw [isGroupInvariantOn_canonY3_iff]; intro p _
  have hσt : partialSnd (solY3Sigma δ C₇) p = 0 := by
    rw [show solY3Sigma δ C₇ = fun q ↦ (fun x ↦ δ * x + C₇) q.1 from rfl]
    exact partialSnd_comp_fst (fun x : ℝ ↦ δ * x + C₇) p
  have hut : partialSnd (solY3U δ n C₇ C₈) p = p.2 := by
    rw [partialSnd_def]
    let c := (1 / (2 * δ ^ 2 * (n + 1))) *
      (1 + C₇ ^ 2 + δ ^ 2 * p.1 ^ 2 + 2 * δ * C₇ * p.1) ^ (n + 1)
    have ht : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) p.2 p.2 :=
      ((hasDerivAt_pow 2 p.2).div_const 2).congr_deriv (by norm_num)
    exact ((ht.add_const c).add_const C₈).deriv
  rw [hσt, hut]; exact ⟨by ring, by ring⟩

private lemma tProfile_isConstitutiveSolOn_iff {δ n a b : ℝ} {Ω : Set (ℝ × ℝ)} {P Q : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hδ : δ ≠ 0)
    (hP : ∀ p ∈ Ω, ContDiffAt ℝ 1 P p.2) (hQ : ∀ p ∈ Ω, ContDiffAt ℝ 2 Q p.2) :
    IsConstitutiveSolOn δ 1 n Ω (fun p ↦ P p.2) (fun p ↦ a * p.1 + b * p.2 * p.1 + Q p.2) ↔
      ∀ p ∈ Ω,
        deriv (deriv Q) p.2 = 0 ∧
          a + b * p.2 = (1 / δ) * P p.2 * (1 + P p.2 ^ 2) ^ n := by
  let U : ℝ × ℝ → ℝ := fun p ↦ a * p.1 + b * p.2 * p.1 + Q p.2
  have hσ_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ P p.2) Ω := fun p hp ↦
    ((hP p hp).comp p contDiff_snd.contDiffAt).contDiffWithinAt
  have hu_cd : ContDiffOn ℝ 2 U Ω := fun p hp ↦
    ((((contDiff_const.mul contDiff_fst).add
      ((contDiff_const.mul contDiff_snd).mul contDiff_fst)).contDiffAt).add
      ((hQ p hp).comp p contDiff_snd.contDiffAt)).contDiffWithinAt
  have hut_eq : Set.EqOn (partialSnd U) (fun q ↦ b * q.1 + deriv Q q.2) Ω := fun q hq ↦ by
    rw [partialSnd_def]
    have hdQ := (((hQ q hq).of_le (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
    have hdlin : HasDerivAt (fun t : ℝ ↦ a * q.1 + b * t * q.1) (b * q.1) q.2 :=
      ((((hasDerivAt_id' q.2).const_mul b).mul_const q.1).const_add (a * q.1)).congr_deriv (by ring)
    exact (hdlin.fun_add hdQ).deriv
  change IsConstitutiveSolOn δ 1 n Ω (fun p ↦ P p.2) U ↔ _
  rw [isConstitutiveSolOn_iff]
  simp only [hΩ, hδ, ne_eq, not_false_eq_true, hσ_cd, hu_cd, true_and]
  refine forall₂_congr fun p hp ↦ ?_
  have huy : partialFst U p = a + b * p.2 := by
    rw [partialFst_def]
    have hd : HasDerivAt (fun y : ℝ ↦ a * y + b * p.2 * y + Q p.2) (a + b * p.2) p.1 :=
      ((((hasDerivAt_id' p.1).const_mul a).fun_add
        ((hasDerivAt_id' p.1).const_mul (b * p.2))).add_const (Q p.2)).congr_deriv (by ring)
    exact hd.deriv
  have hutt : partialSnd (partialSnd U) p = deriv (deriv Q) p.2 := by
    rw [partialSnd_congrOn hΩ hp hut_eq, partialSnd_def]
    exact ((differentiableAt_deriv_of_contDiffAt2 (hQ p hp)).hasDerivAt.const_add (b * p.1)).deriv
  rw [partialFst_comp_snd P p, hutt, huy]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(mul_eq_zero.mp h1.symm).resolve_left hδ, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], h2⟩⟩

private lemma deriv_deriv_affine (c₁ c₀ t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ c₁ * s + c₀)) t = 0 := by
  have hd : deriv (fun s : ℝ ↦ c₁ * s + c₀) = fun _ ↦ c₁ := by
    ext s; exact ((((hasDerivAt_id' s).const_mul c₁).add_const c₀).congr_deriv (mul_one c₁)).deriv
  rw [hd, deriv_const]

/-- Invariant surface condition for `Y₄ = canonY4`: `σ_y = 0` and `u_y = t`. -/
theorem isGroupInvariantOn_canonY4_iff {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ} :
    IsGroupInvariantOn (toPointField canonY4) Ω σ u ↔
      ∀ p ∈ Ω, partialFst σ p = 0 ∧ partialFst u p = p.2 := by
  simp only [isGroupInvariantOn_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [(toPointField_canon_eq 0 0 ![p.1, p.2, σ p, u p]).2.2.2.1]; simp

/-- Group-invariant stress ansatz `σ(y, t) = P₄(t)` for `Y₄`. -/
def ansatzY4Sigma (P₄ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := P₄ p.2
/-- Group-invariant displacement ansatz `u(y, t) = t y + Q₄(t)` for `Y₄`. -/
def ansatzY4U (Q₄ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := p.2 * p.1 + Q₄ p.2

/-- Pointwise evaluation of `ansatzY4Sigma`. -/
@[simp] theorem ansatzY4Sigma_apply (P₄ : ℝ → ℝ) (p : ℝ × ℝ) : ansatzY4Sigma P₄ p = P₄ p.2 := by rfl
/-- Pointwise evaluation of `ansatzY4U`. -/
@[simp] theorem ansatzY4U_apply (Q₄ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY4U Q₄ p = p.2 * p.1 + Q₄ p.2 := by rfl

/-- `(ansatzY4Sigma P₄, ansatzY4U Q₄)` satisfies `Y₄` group invariance on every planar set `Ω`. -/
theorem ansatzY4_isGroupInvariantOn (Ω : Set (ℝ × ℝ)) (P₄ Q₄ : ℝ → ℝ) :
    IsGroupInvariantOn (toPointField canonY4) Ω (ansatzY4Sigma P₄) (ansatzY4U Q₄) := by
  rw [isGroupInvariantOn_canonY4_iff]; intro p _
  rw [show ansatzY4Sigma P₄ = fun q ↦ P₄ q.2 from rfl, partialFst_comp_snd, partialFst_def]
  exact ⟨rfl, ((((hasDerivAt_id' p.1).const_mul p.2).add_const (Q₄ p.2)).congr_deriv
    (mul_one p.2)).deriv⟩

/-- On open `Ω`, `(ansatzY4Sigma P₄, ansatzY4U Q₄)` solves the PDE system (`β = 1`, `δ ≠ 0`) iff
`Q₄''(t) = 0` and `t δ - P₄(t) (1 + P₄(t)²)^n = 0` on `Ω`. -/
theorem ansatzY4_isConstitutiveSolOn_iff {δ n : ℝ} {Ω : Set (ℝ × ℝ)} {P₄ Q₄ : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hδ : δ ≠ 0)
    (hP₄ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₄ p.2) (hQ₄ : ∀ p ∈ Ω, ContDiffAt ℝ 2 Q₄ p.2) :
    IsConstitutiveSolOn δ 1 n Ω (ansatzY4Sigma P₄) (ansatzY4U Q₄) ↔
      ∀ p ∈ Ω, deriv (deriv Q₄) p.2 = 0 ∧ p.2 * δ - P₄ p.2 * (1 + P₄ p.2 ^ 2) ^ n = 0 := by
  have heq : Set.EqOn (ansatzY4U Q₄) (fun p ↦ 0 * p.1 + 1 * p.2 * p.1 + Q₄ p.2) Ω :=
    fun p _ ↦ by simp [ansatzY4U_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (tProfile_isConstitutiveSolOn_iff hΩ hδ hP₄ hQ₄).mp
      (h.congr (fun _ _ ↦ rfl) heq.symm)
    intro p hp; rcases h' p hp with ⟨h1, h2⟩
    have hm := congr_arg (δ * ·) h2; field_simp [hδ] at hm; exact ⟨h1, by linarith⟩
  · refine ((tProfile_isConstitutiveSolOn_iff hΩ hδ hP₄ hQ₄).mpr fun p hp ↦ ?_).congr
      (fun _ _ ↦ rfl) heq
    rcases h p hp with ⟨h1, h2⟩; exact ⟨h1, by field_simp [hδ]; linarith⟩

/-- Any `C¹` profile `P₄` solving `P₄(t) (1 + P₄(t)²)^n = δ t` yields a global `Y₄`-invariant
solution `(σ = P₄(t), u = t y + C₉ t + C₁₀)` on `ℝ × ℝ`. -/
theorem solY4_of_algebraic_isConstitutiveSolOn_and_invariant {δ n C₉ C₁₀ : ℝ} {P₄ : ℝ → ℝ}
    (hδ : δ ≠ 0) (hP₄ : ContDiff ℝ 1 P₄)
    (halg : ∀ t : ℝ, P₄ t * (1 + P₄ t ^ 2) ^ n = δ * t) :
    IsConstitutiveSolOn δ 1 n Set.univ (fun p ↦ P₄ p.2)
        (fun p ↦ p.2 * p.1 + C₉ * p.2 + C₁₀) ∧
      IsGroupInvariantOn (toPointField canonY4) Set.univ (fun p ↦ P₄ p.2)
        (fun p ↦ p.2 * p.1 + C₉ * p.2 + C₁₀) := by
  let Q₄ : ℝ → ℝ := fun t ↦ C₉ * t + C₁₀
  have hQ₄ : ContDiff ℝ 2 Q₄ := (contDiff_const.mul contDiff_id).add contDiff_const
  have heqU : Set.EqOn (fun p : ℝ × ℝ ↦ p.2 * p.1 + C₉ * p.2 + C₁₀) (ansatzY4U Q₄) Set.univ :=
    fun p _ ↦ by simp [ansatzY4U_apply, Q₄, add_assoc]
  have hsol : IsConstitutiveSolOn δ 1 n Set.univ (ansatzY4Sigma P₄) (ansatzY4U Q₄) :=
    (ansatzY4_isConstitutiveSolOn_iff isOpen_univ hδ (fun _ _ ↦ hP₄.contDiffAt)
      (fun _ _ ↦ hQ₄.contDiffAt)).mpr fun p _ ↦
        ⟨deriv_deriv_affine C₉ C₁₀ p.2, by linarith [halg p.2]⟩
  exact ⟨hsol.congr (fun _ _ ↦ rfl) heqU,
    (ansatzY4_isGroupInvariantOn Set.univ P₄ Q₄).congr isOpen_univ (fun _ _ ↦ rfl) heqU⟩

/-- Canonical `C^∞` stress field `σ(y, t) = Φ_n⁻¹(δ t)` for `Y₄` when `0 ≤ n`. -/
noncomputable def solY4Sigma (δ n : ℝ) (hn : 0 ≤ n) (p : ℝ × ℝ) : ℝ :=
  (constitutivePhiHomeomorph hn).symm (δ * p.2)
/-- Displacement field `u(y, t) = t y + C₉ t + C₁₀` for `Y₄`. -/
def solY4U (C₉ C₁₀ : ℝ) (p : ℝ × ℝ) : ℝ := p.2 * p.1 + C₉ * p.2 + C₁₀

/-- Pointwise evaluation of `solY4Sigma`. -/
@[simp] theorem solY4Sigma_apply (δ n : ℝ) (hn : 0 ≤ n) (p : ℝ × ℝ) :
    solY4Sigma δ n hn p = (constitutivePhiHomeomorph hn).symm (δ * p.2) := by rfl
/-- Pointwise evaluation of `solY4U`. -/
@[simp] theorem solY4U_apply (C₉ C₁₀ : ℝ) (p : ℝ × ℝ) :
    solY4U C₉ C₁₀ p = p.2 * p.1 + C₉ * p.2 + C₁₀ := by rfl

/-- Global `Y₄`-invariant solution theorem for `0 ≤ n` and `δ ≠ 0`. -/
theorem solY4_isConstitutiveSolOn_and_invariant {δ n C₉ C₁₀ : ℝ} (hδ : δ ≠ 0) (hn : 0 ≤ n) :
    IsConstitutiveSolOn δ 1 n Set.univ (solY4Sigma δ n hn) (solY4U C₉ C₁₀) ∧
      IsGroupInvariantOn (toPointField canonY4) Set.univ (solY4Sigma δ n hn) (solY4U C₉ C₁₀) :=
  solY4_of_algebraic_isConstitutiveSolOn_and_invariant hδ
    ((constitutivePhiHomeomorph_symm_contDiff hn 1).comp (contDiff_const.mul contDiff_id))
    (fun t ↦ constitutivePhiHomeomorph_apply_symm hn (δ * t))

/-- Nonexistence of `Y₅`-invariant solutions on any open nonempty planar domain `Ω ⊆ ℝ × ℝ`. -/
theorem not_exists_groupInvariantOn_canonY5 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ¬ ∃ σ u : ℝ × ℝ → ℝ, IsGroupInvariantOn (toPointField canonY5) Ω σ u := by
  rintro ⟨σ, u, hinv⟩
  rcases hne with ⟨p, hp⟩
  have hzero : ∀ r ∈ Ω, r.2 = 0 := fun r hr ↦ by
    have h := (hinv r hr).2
    rw [(toPointField_canon_eq 0 0 ![r.1, r.2, σ r, u r]).2.2.2.2.1] at h
    simpa using h.symm
  rcases Metric.isOpen_iff.mp hΩ p hp with ⟨ε, hε, hball⟩
  have hq : (p.1, ε / 2) ∈ Ω := by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, hzero p hp]
    simp only [Real.dist_eq, sub_self, sub_zero, abs_zero, abs_of_pos (half_pos hε),
      max_eq_right (half_pos hε).le]
    exact half_lt_self hε
  linarith [hzero (p.1, ε / 2) hq]

/-- Invariant surface condition for `Y₇ = canonY7 mu`: `μ σ_y = 0` and `μ u_y = 1`. -/
theorem isGroupInvariantOn_canonY7_iff {mu : ℝ} {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ} :
    IsGroupInvariantOn (toPointField (canonY7 mu)) Ω σ u ↔
      ∀ p ∈ Ω, mu * partialFst σ p = 0 ∧ mu * partialFst u p = 1 := by
  simp only [isGroupInvariantOn_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [(toPointField_canon_eq 0 mu ![p.1, p.2, σ p, u p]).2.2.2.2.2.2.1]; simp

/-- Group-invariant stress ansatz `σ(y, t) = P₇(t)` for `Y₇`. -/
def ansatzY7Sigma (P₇ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := P₇ p.2
/-- Group-invariant displacement ansatz `u(y, t) = y / μ + Q₇(t)` for `Y₇` (`μ ≠ 0`). -/
noncomputable def ansatzY7U (mu : ℝ) (Q₇ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := p.1 / mu + Q₇ p.2

/-- Pointwise evaluation of `ansatzY7Sigma`. -/
@[simp] theorem ansatzY7Sigma_apply (P₇ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY7Sigma P₇ p = P₇ p.2 := by rfl
/-- Pointwise evaluation of `ansatzY7U`. -/
@[simp] theorem ansatzY7U_apply (mu : ℝ) (Q₇ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY7U mu Q₇ p = p.1 / mu + Q₇ p.2 := by rfl

/-- For `μ ≠ 0`, `(ansatzY7Sigma P₇, ansatzY7U mu Q₇)` satisfies `Y₇` group invariance on `Ω`. -/
theorem ansatzY7_isGroupInvariantOn {mu : ℝ} (hmu : mu ≠ 0) (Ω : Set (ℝ × ℝ)) (P₇ Q₇ : ℝ → ℝ) :
    IsGroupInvariantOn (toPointField (canonY7 mu)) Ω (ansatzY7Sigma P₇) (ansatzY7U mu Q₇) := by
  rw [isGroupInvariantOn_canonY7_iff]; intro p _
  rw [show ansatzY7Sigma P₇ = fun q ↦ P₇ q.2 from rfl,
    show ansatzY7U mu Q₇ = fun q ↦ q.1 / mu + Q₇ q.2 from rfl, partialFst_comp_snd, mul_zero,
    partialFst_def, (((hasDerivAt_id' p.1).div_const mu).add_const (Q₇ p.2)).deriv]
  exact ⟨rfl, mul_one_div_cancel hmu⟩

/-- On open `Ω` with `δ ≠ 0` and `μ ≠ 0`, `(ansatzY7Sigma P₇, ansatzY7U mu Q₇)` solves the PDE
system (`β = 1`) iff `Q₇''(t) = 0` and `δ - μ P₇(t) (1 + P₇(t)²)^n = 0` on `Ω`. -/
theorem ansatzY7_isConstitutiveSolOn_iff {δ mu n : ℝ} {Ω : Set (ℝ × ℝ)} {P₇ Q₇ : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hδ : δ ≠ 0) (hmu : mu ≠ 0)
    (hP₇ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₇ p.2) (hQ₇ : ∀ p ∈ Ω, ContDiffAt ℝ 2 Q₇ p.2) :
    IsConstitutiveSolOn δ 1 n Ω (ansatzY7Sigma P₇) (ansatzY7U mu Q₇) ↔
      ∀ p ∈ Ω, deriv (deriv Q₇) p.2 = 0 ∧ δ - mu * P₇ p.2 * (1 + P₇ p.2 ^ 2) ^ n = 0 := by
  have heq : Set.EqOn (ansatzY7U mu Q₇) (fun p ↦ (1 / mu) * p.1 + 0 * p.2 * p.1 + Q₇ p.2) Ω :=
    fun p _ ↦ by simp [ansatzY7U_apply, div_eq_inv_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (tProfile_isConstitutiveSolOn_iff hΩ hδ hP₇ hQ₇).mp
      (h.congr (fun _ _ ↦ rfl) heq.symm)
    intro p hp; rcases h' p hp with ⟨h1, h2⟩
    have hm := congr_arg (δ * mu * ·) h2; field_simp [hδ, hmu] at hm; exact ⟨h1, by linarith⟩
  · refine ((tProfile_isConstitutiveSolOn_iff hΩ hδ hP₇ hQ₇).mpr fun p hp ↦ ?_).congr
      (fun _ _ ↦ rfl) heq
    rcases h p hp with ⟨h1, h2⟩; exact ⟨h1, by field_simp [hδ, hmu]; linarith⟩

/-- Existence and uniqueness of the root `c` solving `μ c (1 + c²)^n = δ` for `μ ≠ 0`, `0 ≤ n`. -/
theorem existsUnique_root_canonY7 {δ mu n : ℝ} (hmu : mu ≠ 0) (hn : 0 ≤ n) :
    ∃! c : ℝ, mu * c * (1 + c ^ 2) ^ n = δ := by
  refine ⟨(constitutivePhiHomeomorph hn).symm (δ / mu), ?_, fun c hc ↦ ?_⟩
  · linear_combination mu * constitutivePhiHomeomorph_apply_symm hn (δ / mu) +
      mul_div_cancel₀ δ hmu
  · dsimp only at hc
    apply (constitutivePhi_strictMono hn).injective
    rw [constitutivePhi_apply, constitutivePhi_apply,
      constitutivePhiHomeomorph_apply_symm hn (δ / mu), eq_div_iff hmu]
    linarith [hc]

/-- Constant stress field `σ(y, t) = Φ_n⁻¹(δ / μ)` for `Y₇` (`μ ≠ 0`, `0 ≤ n`). -/
noncomputable def solY7Sigma (δ mu n : ℝ) (hn : 0 ≤ n) (_ : ℝ × ℝ) : ℝ :=
  (constitutivePhiHomeomorph hn).symm (δ / mu)
/-- Displacement field `u(y, t) = y / μ + C₁₄ t + C₁₅` for `Y₇`. -/
noncomputable def solY7U (mu C₁₄ C₁₅ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 / mu + C₁₄ * p.2 + C₁₅

/-- Pointwise evaluation of `solY7Sigma`. -/
@[simp] theorem solY7Sigma_apply (δ mu n : ℝ) (hn : 0 ≤ n) (p : ℝ × ℝ) :
    solY7Sigma δ mu n hn p = (constitutivePhiHomeomorph hn).symm (δ / mu) := by rfl
/-- Pointwise evaluation of `solY7U`. -/
@[simp] theorem solY7U_apply (mu C₁₄ C₁₅ : ℝ) (p : ℝ × ℝ) :
    solY7U mu C₁₄ C₁₅ p = p.1 / mu + C₁₄ * p.2 + C₁₅ := by rfl

/-- Global `Y₇`-invariant solution theorem on `ℝ × ℝ` for `δ ≠ 0`, `μ ≠ 0`, and `0 ≤ n`. -/
theorem solY7_isConstitutiveSolOn_and_invariant {δ mu n C₁₄ C₁₅ : ℝ}
    (hδ : δ ≠ 0) (hmu : mu ≠ 0) (hn : 0 ≤ n) :
    IsConstitutiveSolOn δ 1 n Set.univ (solY7Sigma δ mu n hn) (solY7U mu C₁₄ C₁₅) ∧
      IsGroupInvariantOn (toPointField (canonY7 mu)) Set.univ
        (solY7Sigma δ mu n hn) (solY7U mu C₁₄ C₁₅) := by
  let c := (constitutivePhiHomeomorph hn).symm (δ / mu)
  let Q₇ : ℝ → ℝ := fun t ↦ C₁₄ * t + C₁₅
  have hQ₇ : ContDiff ℝ 2 Q₇ := (contDiff_const.mul contDiff_id).add contDiff_const
  have heqU : Set.EqOn (solY7U mu C₁₄ C₁₅) (ansatzY7U mu Q₇) Set.univ := fun p _ ↦ by
    simp [solY7U_apply, ansatzY7U_apply, Q₇, add_assoc]
  have hc_eq : δ - mu * c * (1 + c ^ 2) ^ n = 0 := by
    linear_combination -mu * constitutivePhiHomeomorph_apply_symm hn (δ / mu) -
      mul_div_cancel₀ δ hmu
  have hsol : IsConstitutiveSolOn δ 1 n Set.univ (ansatzY7Sigma (fun _ ↦ c)) (ansatzY7U mu Q₇) :=
    (ansatzY7_isConstitutiveSolOn_iff isOpen_univ hδ hmu (fun _ _ ↦ contDiff_const.contDiffAt)
      (fun _ _ ↦ hQ₇.contDiffAt)).mpr fun p _ ↦ ⟨deriv_deriv_affine C₁₄ C₁₅ p.2, hc_eq⟩
  exact ⟨hsol.congr (fun _ _ ↦ rfl) heqU,
    (ansatzY7_isGroupInvariantOn hmu Set.univ (fun _ ↦ c) Q₇).congr isOpen_univ
      (fun _ _ ↦ rfl) heqU⟩

/-- Invariant surface condition for `Y₈ = canonY8`: `σ_y = 0` and `u_y = 0`. -/
theorem isGroupInvariantOn_canonY8_iff {Ω : Set (ℝ × ℝ)} {σ u : ℝ × ℝ → ℝ} :
    IsGroupInvariantOn (toPointField canonY8) Ω σ u ↔
      ∀ p ∈ Ω, partialFst σ p = 0 ∧ partialFst u p = 0 := by
  simp only [isGroupInvariantOn_iff]; refine forall₂_congr fun p _ ↦ ?_
  rw [(toPointField_canon_eq 0 0 ![p.1, p.2, σ p, u p]).2.2.2.2.2.2.2]; simp

/-- Group-invariant stress ansatz `σ(y, t) = P₈(t)` for `Y₈`. -/
def ansatzY8Sigma (P₈ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := P₈ p.2
/-- Group-invariant displacement ansatz `u(y, t) = Q₈(t)` for `Y₈`. -/
def ansatzY8U (Q₈ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := Q₈ p.2

/-- Pointwise evaluation of `ansatzY8Sigma`. -/
@[simp] theorem ansatzY8Sigma_apply (P₈ : ℝ → ℝ) (p : ℝ × ℝ) :
    ansatzY8Sigma P₈ p = P₈ p.2 := by rfl
/-- Pointwise evaluation of `ansatzY8U`. -/
@[simp] theorem ansatzY8U_apply (Q₈ : ℝ → ℝ) (p : ℝ × ℝ) : ansatzY8U Q₈ p = Q₈ p.2 := by rfl

/-- `(ansatzY8Sigma P₈, ansatzY8U Q₈)` satisfies `Y₈` group invariance on every planar set `Ω`. -/
theorem ansatzY8_isGroupInvariantOn (Ω : Set (ℝ × ℝ)) (P₈ Q₈ : ℝ → ℝ) :
    IsGroupInvariantOn (toPointField canonY8) Ω (ansatzY8Sigma P₈) (ansatzY8U Q₈) := by
  rw [isGroupInvariantOn_canonY8_iff]
  exact fun p _ ↦ ⟨partialFst_comp_snd P₈ p, partialFst_comp_snd Q₈ p⟩

/-- On open `Ω` with `δ ≠ 0`, `(ansatzY8Sigma P₈, ansatzY8U Q₈)` solves the PDE system (`β = 1`)
iff `Q₈''(t) = 0` and `P₈(t) (1 + P₈(t)²)^n = 0` (equivalently `P₈(t) = 0`) on `Ω`. -/
theorem ansatzY8_isConstitutiveSolOn_iff {δ n : ℝ} {Ω : Set (ℝ × ℝ)} {P₈ Q₈ : ℝ → ℝ}
    (hΩ : IsOpen Ω) (hδ : δ ≠ 0)
    (hP₈ : ∀ p ∈ Ω, ContDiffAt ℝ 1 P₈ p.2) (hQ₈ : ∀ p ∈ Ω, ContDiffAt ℝ 2 Q₈ p.2) :
    IsConstitutiveSolOn δ 1 n Ω (ansatzY8Sigma P₈) (ansatzY8U Q₈) ↔
      ∀ p ∈ Ω, deriv (deriv Q₈) p.2 = 0 ∧ P₈ p.2 * (1 + P₈ p.2 ^ 2) ^ n = 0 := by
  have heq : Set.EqOn (ansatzY8U Q₈) (fun p ↦ 0 * p.1 + 0 * p.2 * p.1 + Q₈ p.2) Ω :=
    fun p _ ↦ by simp [ansatzY8U_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := (tProfile_isConstitutiveSolOn_iff hΩ hδ hP₈ hQ₈).mp
      (h.congr (fun _ _ ↦ rfl) heq.symm)
    intro p hp; rcases h' p hp with ⟨h1, h2⟩
    have hm := congr_arg (δ * ·) h2; field_simp [hδ] at hm; exact ⟨h1, by linarith⟩
  · refine ((tProfile_isConstitutiveSolOn_iff hΩ hδ hP₈ hQ₈).mpr fun p hp ↦ ?_).congr
      (fun _ _ ↦ rfl) heq
    rcases h p hp with ⟨h1, h2⟩; exact ⟨h1, by linear_combination -(1 / δ) * h2⟩

/-- Zero stress field `σ(y, t) = 0` for `Y₈`. -/
def solY8Sigma (_ : ℝ × ℝ) : ℝ := 0
/-- Affine-in-time displacement field `u(y, t) = C₁₆ t + C₁₇` for `Y₈`. -/
def solY8U (C₁₆ C₁₇ : ℝ) (p : ℝ × ℝ) : ℝ := C₁₆ * p.2 + C₁₇

/-- Pointwise evaluation of `solY8Sigma`. -/
@[simp] theorem solY8Sigma_apply (p : ℝ × ℝ) : solY8Sigma p = 0 := by rfl
/-- Pointwise evaluation of `solY8U`. -/
@[simp] theorem solY8U_apply (C₁₆ C₁₇ : ℝ) (p : ℝ × ℝ) :
    solY8U C₁₆ C₁₇ p = C₁₆ * p.2 + C₁₇ := by rfl

/-- Global `Y₈`-invariant solution `(solY8Sigma, solY8U C₁₆ C₁₇)` on `ℝ × ℝ` for `δ ≠ 0`. -/
theorem solY8_isConstitutiveSolOn_and_invariant {δ n C₁₆ C₁₇ : ℝ} (hδ : δ ≠ 0) :
    IsConstitutiveSolOn δ 1 n Set.univ solY8Sigma (solY8U C₁₆ C₁₇) ∧
      IsGroupInvariantOn (toPointField canonY8) Set.univ solY8Sigma (solY8U C₁₆ C₁₇) := by
  let Q₈ : ℝ → ℝ := fun t ↦ C₁₆ * t + C₁₇
  have hQ₈ : ContDiff ℝ 2 Q₈ := (contDiff_const.mul contDiff_id).add contDiff_const
  exact ⟨(ansatzY8_isConstitutiveSolOn_iff isOpen_univ hδ (fun _ _ ↦ contDiff_const.contDiffAt)
    (fun _ _ ↦ hQ₈.contDiffAt)).mpr fun p _ ↦ ⟨deriv_deriv_affine C₁₆ C₁₇ p.2, by simp⟩,
    ansatzY8_isGroupInvariantOn Set.univ (fun _ ↦ 0) Q₈⟩

end Papers.arxiv_2409_15593
