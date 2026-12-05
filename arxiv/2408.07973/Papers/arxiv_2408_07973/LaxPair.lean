module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willy Hereman, Ünal Göktaş, "Using
   Symmetries to Investigate the Complete Integrability, Solitary Wave Solutions and Solitons of
   the Gardner Equation", arXiv:2408.07973 (v1), https://arxiv.org/abs/2408.07973v1, DOI:
   https://doi.org/10.3390/mca29050091. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2408_07973.DiffOp

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lax Pairs for the Gardner, KdV, and mKdV Equations

This module formalizes Section 8 (together with the KdV and mKdV Lax-pair specializations in
Sections 11 and 12) of Hereman and Göktaş (*Using Symmetries to Investigate the Complete
Integrability, Solitary Wave Solutions and Solitons of the Gardner Equation*, `arXiv:2408.07973v1`).

## Main declarations

- `Papers.arxiv_2408_07973.laxResidual`, `IsLaxPair`, and `laxResidual_applySmooth_eq_zero`:
  formal Lax operator residual $\mathcal{L}_t + [\mathcal{L}, \mathcal{M}]$, the Lax equation,
  and the analytic compatibility theorem on jointly smooth eigenfunctions.
- `Papers.arxiv_2408_07973.gardnerLaxL`, `gardnerLaxM`, `gardnerLaxLFinal`,
  `gardnerLaxMFinal`, `isLaxPair_gardnerLax`: the one-parameter family of Gardner Lax pairs
  parameterized by $\varepsilon$ and a square root $r$ of $-6\beta$, and verification of the
  formal Lax equation.
- `Papers.arxiv_2408_07973.laxResidual_gardnerLax_offShell`,
  `gardnerLax_analytic_offShell`, `gardnerLax_analytic_compatibility_of_eigen`,
  `laxResidual_gardnerLax_zero_ne_zero`, `gardnerLax_kdv_soliton_witness`,
  `errata_lax_directCompatibility_sign_counterexample`: exact formal and analytic off-shell
  compatibility identities, non-triviality, KdV soliton witness, and sign-erratum counterexample.
- `Papers.arxiv_2408_07973.candidateLaxL`, `candidateLaxM`,
  `coeff_laxResidual_candidateLax_eqs`, `gardnerLaxL3Param`, `gardnerLaxM3Param`,
  `isLaxPair_gardnerLax3Param`, and `gardnerLax3Param_spec_simp`: the 18-parameter rank-(2,3)
  candidate Lax pair, direct extraction of the four displayed nonlinear equations, verification
  of the full 3-parameter solution family, and reduction at $(c_4, c_8) = (\tfrac{1}{6}, 0)$.
- `Papers.arxiv_2408_07973.kdvLaxL`, `kdvLaxM`, `mkdvLaxL`, `mkdvLaxM`,
  `wadatiMKdVLaxL`, `wadatiMKdVLaxM`: KdV ($\beta = \varepsilon = 0$), mKdV ($\alpha = 0$),
  and Wadati's mKdV ($\alpha = \varepsilon = 0$) Lax pairs.

## Source correspondence

- `arXiv:2408.07973v1`, Section 8 (`\ref{LaxLandM}`–`\ref{gardnerlaxeqeval}`), Section 11
  (`\ref{kdvLMresult}`), Section 12 (`\ref{mkdvgardnerLresult}`–`\ref{mkdvgardnerMresultspecial}`).

## Formalization notes

- In `arXiv:2408.07973v1`, Section 8 (`\ref{gardnerdirectcompatibility}`, TeX L2088–2105),
  eliminating $D_x^2 \psi$ and $D_t \psi$ via `\ref{gardnerLpsi}`–`\ref{gardnerMpsi}` gives
  $D_t D_x^2 \psi - D_x^2 D_t \psi = -(\mathcal{L}_t + [\mathcal{L}, \mathcal{M}])\psi =
  -\mathrm{RHS}$, opposite in sign to `\ref{gardnerlaxeqeval}` (where $+(\mathcal{L}_t +
  [\mathcal{L}, \mathcal{M}])\psi = +\mathrm{RHS}$). See
  `errata_lax_directCompatibility_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2408_07973

open MvPolynomial PaperLib.MvPolynomial

/-! ### Private computation utilities -/

private structure Jet5 where
  x0 : ℕ
  x1 : ℕ
  x2 : ℕ
  x3 : ℕ
  x4 : ℕ
deriving DecidableEq

private noncomputable def Jet5.toFinsupp (v : Jet5) : ℕ →₀ ℕ :=
  Finsupp.single 0 v.x0 + Finsupp.single 1 v.x1 + Finsupp.single 2 v.x2 +
    Finsupp.single 3 v.x3 + Finsupp.single 4 v.x4

private lemma Jet5.toFinsupp_injective : Function.Injective Jet5.toFinsupp := by
  intro a b h
  have h0 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 0) h
  have h1 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 1) h
  have h2 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 2) h
  have h3 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 3) h
  have h4 := congr_arg (fun f : ℕ →₀ ℕ ↦ f 4) h
  simp [Jet5.toFinsupp] at h0 h1 h2 h3 h4
  cases a; cases b
  congr

private lemma monomial_jet5 {R : Type*} [CommRing R] (v : Jet5) (a : R) :
    monomial v.toFinsupp a =
      C a * X 0 ^ v.x0 * X 1 ^ v.x1 * X 2 ^ v.x2 * X 3 ^ v.x3 * X 4 ^ v.x4 := by
  have hxpow : ∀ (k n : ℕ), (X k : MvPolynomial ℕ R) ^ n = monomial (Finsupp.single k n) 1 :=
    fun _ _ ↦ X_pow_eq_monomial
  rw [hxpow, hxpow, hxpow, hxpow, hxpow, C_apply]
  simp only [monomial_mul_monomial, mul_one, zero_add, Jet5.toFinsupp]

private noncomputable def evalJet5List {R : Type*} [CommRing R]
    (l : List (Jet5 × R)) : MvPolynomial ℕ R :=
  (l.map fun p ↦ monomial p.1.toFinsupp p.2).sum

private lemma coeff_evalJet5List {R : Type*} [CommRing R] (w : Jet5) (l : List (Jet5 × R)) :
    (evalJet5List l).coeff w.toFinsupp =
      ((l.filter fun p ↦ decide (p.1 = w)).map Prod.snd).sum := by
  induction l with
  | nil => simp [evalJet5List]
  | cons p tl ih =>
    simp only [evalJet5List, List.map_cons, List.sum_cons] at ih ⊢
    change (monomial p.1.toFinsupp p.2).coeff w.toFinsupp +
      (List.map (fun p ↦ monomial p.1.toFinsupp p.2) tl).sum.coeff w.toFinsupp = _
    rw [ih, coeff_monomial]
    by_cases h : p.1 = w
    · subst h; simp
    · have hne : p.1.toFinsupp ≠ w.toFinsupp := fun he ↦ h (Jet5.toFinsupp_injective he)
      simp [h, hne]

private lemma natShift_C {R : Type*} [CommRing R] (c : R) :
    natShiftDerivation R (C c) = 0 := by
  rw [← algebraMap_eq, Derivation.map_algebraMap]

private lemma natShift_one {R : Type*} [CommRing R] :
    natShiftDerivation R (1 : MvPolynomial ℕ R) = 0 := by
  rw [← Nat.cast_one, Derivation.map_natCast]

private lemma natShift_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    natShiftDerivation R (ofNat(n) : MvPolynomial ℕ R) = 0 := by
  rw [← Nat.cast_ofNat, Derivation.map_natCast]

private lemma evo_C {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (c : R) :
    evolutionDeriv F (C c) = 0 := by
  rw [← algebraMap_eq, Derivation.map_algebraMap]

private lemma evo_one {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) :
    evolutionDeriv F (1 : MvPolynomial ℕ R) = 0 := by
  rw [← Nat.cast_one, Derivation.map_natCast]

private lemma evo_C_mul {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (c : R)
    (P : MvPolynomial ℕ R) :
    evolutionDeriv F (C c * P) = C c * evolutionDeriv F P := by
  rw [Derivation.leibniz, evo_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]

private lemma natShift_gardnerF {R : Type*} [CommRing R] (α β : R) :
    natShiftDerivation R (gardnerF α β) =
      -(C α * X 1 ^ 2 + C α * X 0 * X 2 + 2 * C β * X 0 * X 1 ^ 2 +
        C β * X 0 ^ 2 * X 2 + X 4) := by
  simp only [gardnerF_def, map_neg, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    natShiftDerivation_X, natShift_C, smul_eq_mul]
  ring

private lemma ratCast_mul_six {R : Type*} [CommRing R] [Algebra ℚ R] :
    (6 : R) * algebraMap ℚ R (1 / 6) = 1 := by
  rw [show (6 : R) = algebraMap ℚ R 6 from (map_ofNat (algebraMap ℚ R) 6).symm, ← map_mul]
  norm_num

/-! ### 1. Formal and analytic Lax equation (Section 8) -/

section FormalAndAnalyticLax

/-- Formal Lax residual $\mathcal{L}_t + [\mathcal{L}, \mathcal{M}]$ along the evolution PDE
$u_t = F$. -/
noncomputable def laxResidual {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (L M : DiffOp R) :
    DiffOp R :=
  DiffOp.evoDeriv F L + DiffOp.commutator L M

/-- Definitional characterization of `laxResidual`. -/
lemma laxResidual_def {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (L M : DiffOp R) :
    laxResidual F L M = DiffOp.evoDeriv F L + DiffOp.commutator L M := by
  rfl

/-- A pair of formal linear differential operators $(\mathcal{L}, \mathcal{M})$ forms a Lax pair
for $u_t = F$ iff $\mathcal{L}_t + [\mathcal{L}, \mathcal{M}] = 0$. -/
def IsLaxPair {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (L M : DiffOp R) : Prop :=
  laxResidual F L M = 0

/-- Definitional characterization of `IsLaxPair`. -/
lemma isLaxPair_def {R : Type*} [CommRing R] (F : MvPolynomial ℕ R) (L M : DiffOp R) :
    IsLaxPair F L M = (laxResidual F L M = 0) := by
  rfl

/-- Logical characterization of `IsLaxPair`. -/
@[simp, grind =]
lemma isLaxPair_iff {R : Type*} [CommRing R] {F : MvPolynomial ℕ R} {L M : DiffOp R} :
    IsLaxPair F L M ↔ laxResidual F L M = 0 := by
  rfl

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]

private lemma applySmooth_const_mul (P : DiffOp 𝕜) (u ψ : ℝ → ℝ → 𝕜) (c : 𝕜) (t x : ℝ) :
    P.applySmooth u (fun s y ↦ c * ψ s y) t x = c * P.applySmooth u ψ t x := by
  rw [DiffOp.applySmooth_def, DiffOp.applySmooth_def, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only
  have hfun : (fun y ↦ c * ψ t y) = c • ψ t := funext fun _ ↦ rfl
  rw [hfun, iteratedDeriv_const_smul_field, smul_eq_mul]
  ring

/-- **Analytic Lax compatibility theorem**: if $u, \psi$ are jointly smooth, $u$ solves
$u_t = F[u]$, $\mathcal{L}\psi = \lambda\psi$ is isospectral ($\lambda$ constant), and
$\psi_t = \mathcal{M}\psi$, then $(\mathcal{L}_t + [\mathcal{L}, \mathcal{M}])\psi = 0$
identically. -/
theorem laxResidual_applySmooth_eq_zero
    {u ψ : ℝ → ℝ → 𝕜} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    (hψ : ContDiff ℝ ⊤ (Function.uncurry ψ))
    {F : MvPolynomial ℕ 𝕜} {L M : DiffOp 𝕜} {lam : 𝕜}
    (hevo : ∀ s y, deriv (fun τ ↦ u τ y) s = jetEval u s y F)
    (hL : ∀ s y, L.applySmooth u ψ s y = lam * ψ s y)
    (hM : ∀ s y, deriv (fun τ ↦ ψ τ y) s = M.applySmooth u ψ s y)
    (t x : ℝ) :
    (laxResidual F L M).applySmooth u ψ t x = 0 := by
  have hspatial_u : ContDiff ℝ ⊤ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hspatial_ψ : ContDiff ℝ ⊤ (ψ t) := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hdt := DiffOp.hasDerivAt_applySmooth_t hu hψ hevo L t x
  have hψ_t : DifferentiableAt ℝ (fun τ ↦ ψ τ x) t :=
    (hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t
  have hdt_lam : HasDerivAt (fun s ↦ L.applySmooth u ψ s x)
      (lam * deriv (fun τ ↦ ψ τ x) t) t := by
    have hfun : (fun s ↦ L.applySmooth u ψ s x) = fun s ↦ lam * ψ s x :=
      funext fun s ↦ hL s x
    rw [hfun]
    exact hψ_t.hasDerivAt.const_mul lam
  have heq : (DiffOp.evoDeriv F L).applySmooth u ψ t x +
      L.applySmooth u (fun s y ↦ deriv (fun τ ↦ ψ τ y) s) t x =
      lam * deriv (fun τ ↦ ψ τ x) t :=
    hdt.unique hdt_lam
  have hL_M : L.applySmooth u (fun s y ↦ deriv (fun τ ↦ ψ τ y) s) t x =
      L.applySmooth u (fun s y ↦ M.applySmooth u ψ s y) t x := by
    congr 1; funext s y; exact hM s y
  have hM_L : lam * deriv (fun τ ↦ ψ τ x) t =
      M.applySmooth u (fun s y ↦ L.applySmooth u ψ s y) t x := by
    rw [hM t x, ← applySmooth_const_mul M u ψ lam t x]
    congr 1; funext s y; exact (hL s y).symm
  rw [laxResidual_def, DiffOp.applySmooth_add,
    DiffOp.applySmooth_commutator hspatial_u hspatial_ψ L M x]
  rw [hL_M, hM_L] at heq
  linear_combination heq

end FormalAndAnalyticLax

/-! ### 2. 18-parameter candidate Lax pair and 24-equation residual (Section 8) -/

section CandidateLaxPair

/-- The 5-parameter rank-2 candidate operator $\mathcal{L}$:
$\mathcal{L} = D_x^2 + (c_1 u + \alpha c_2) D_x + (c_3 u^2 + \alpha c_4 u + c_5 u_x)\,\mathrm{I}$.
-/
noncomputable def candidateLaxL {R : Type*} [CommRing R] (α c₁ c₂ c₃ c₄ c₅ : R) : DiffOp R :=
  DiffOp.dxPow 2 + DiffOp.term 1 (C c₁ * X 0 + C (α * c₂)) +
    DiffOp.ofPoly (C c₃ * X 0 ^ 2 + C (α * c₄) * X 0 + C c₅ * X 1)

/-- Definitional characterization of `candidateLaxL`. -/
lemma candidateLaxL_def {R : Type*} [CommRing R] (α c₁ c₂ c₃ c₄ c₅ : R) :
    candidateLaxL α c₁ c₂ c₃ c₄ c₅ =
      DiffOp.dxPow 2 + DiffOp.term 1 (C c₁ * X 0 + C (α * c₂)) +
        DiffOp.ofPoly (C c₃ * X 0 ^ 2 + C (α * c₄) * X 0 + C c₅ * X 1) := by
  rfl

/-- The 13-parameter rank-3 candidate operator $\mathcal{M}$:
$\mathcal{M} = c_6 D_x^3 + (c_7 u + \alpha c_8) D_x^2 +
(c_9 u^2 + \alpha c_{10} u + \alpha^2 c_{11} + c_{12} u_x) D_x +
(c_{13} u^3 + \alpha c_{14} u^2 + \alpha^2 c_{15} u + c_{16} u u_x + \alpha c_{17} u_x +
c_{18} u_{xx})\,\mathrm{I}$. -/
noncomputable def candidateLaxM {R : Type*} [CommRing R]
    (α c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈ : R) : DiffOp R :=
  DiffOp.term 3 (C c₆) + DiffOp.term 2 (C c₇ * X 0 + C (α * c₈)) +
    DiffOp.term 1 (C c₉ * X 0 ^ 2 + C (α * c₁₀) * X 0 + C (α ^ 2 * c₁₁) + C c₁₂ * X 1) +
    DiffOp.ofPoly (C c₁₃ * X 0 ^ 3 + C (α * c₁₄) * X 0 ^ 2 + C (α ^ 2 * c₁₅) * X 0 +
      C c₁₆ * X 0 * X 1 + C (α * c₁₇) * X 1 + C c₁₈ * X 2)

/-- Definitional characterization of `candidateLaxM`. -/
lemma candidateLaxM_def {R : Type*} [CommRing R]
    (α c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈ : R) :
    candidateLaxM α c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈ =
      DiffOp.term 3 (C c₆) + DiffOp.term 2 (C c₇ * X 0 + C (α * c₈)) +
        DiffOp.term 1 (C c₉ * X 0 ^ 2 + C (α * c₁₀) * X 0 + C (α ^ 2 * c₁₁) + C c₁₂ * X 1) +
        DiffOp.ofPoly (C c₁₃ * X 0 ^ 3 + C (α * c₁₄) * X 0 ^ 2 + C (α ^ 2 * c₁₅) * X 0 +
          C c₁₆ * X 0 * X 1 + C (α * c₁₇) * X 1 + C c₁₈ * X 2) := by
  rfl

private def laxResList0 {R : Type*} [CommRing R]
    (α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈ : R) :
    List (Jet5 × R) :=
  [ (⟨1, 1, 0, 0, 0⟩, α ^ 2 * c₁ * c₁₅ - α ^ 2 * c₁₀ * c₄ - 2 * α ^ 2 * c₁₁ * c₃ +
      2 * α ^ 2 * c₁₄ * c₂ - α ^ 2 * c₄),
    (⟨1, 2, 0, 0, 0⟩, -2 * β * c₅ + c₁ * c₁₆ - 2 * c₁₂ * c₃ + 6 * c₁₃ - 2 * c₃ * c₇),
    (⟨1, 0, 1, 0, 0⟩, α * c₁ * c₁₇ - α * c₁₀ * c₅ + 2 * α * c₁₄ + α * c₁₆ * c₂ -
      2 * α * c₃ * c₈ - α * c₄ * c₇ - α * c₅),
    (⟨1, 0, 0, 1, 0⟩, c₁ * c₁₈ + c₁₆ - 2 * c₃ - 2 * c₃ * c₆ - c₅ * c₇),
    (⟨2, 1, 0, 0, 0⟩, -α * β * c₄ + 2 * α * c₁ * c₁₄ - 2 * α * c₁₀ * c₃ + 3 * α * c₁₃ * c₂ -
      2 * α * c₃ - α * c₄ * c₉),
    (⟨2, 0, 1, 0, 0⟩, -β * c₅ + c₁ * c₁₆ + 3 * c₁₃ - 2 * c₃ * c₇ - c₅ * c₉),
    (⟨3, 1, 0, 0, 0⟩, -2 * β * c₃ + 3 * c₁ * c₁₃ - 2 * c₃ * c₉),
    (⟨0, 1, 0, 0, 0⟩, -α ^ 3 * c₁₁ * c₄ + α ^ 3 * c₁₅ * c₂),
    (⟨0, 1, 1, 0, 0⟩, -c₁₂ * c₅ + 3 * c₁₆ - 6 * c₃ * c₆),
    (⟨0, 2, 0, 0, 0⟩, -α * c₁₂ * c₄ + 2 * α * c₁₄ + α * c₁₆ * c₂ - 2 * α * c₃ * c₈ - α * c₅),
    (⟨0, 0, 1, 0, 0⟩, -α ^ 2 * c₁₁ * c₅ + α ^ 2 * c₁₅ + α ^ 2 * c₁₇ * c₂ - α ^ 2 * c₄ * c₈),
    (⟨0, 0, 0, 1, 0⟩, α * (c₁₇ - c₄ + c₂ * c₁₈ - c₄ * c₆ - c₅ * c₈)),
    (⟨0, 0, 0, 0, 1⟩, c₁₈ - c₅ - c₅ * c₆) ]

private def laxResList1 {R : Type*} [CommRing R]
    (α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈ : R) :
    List (Jet5 × R) :=
  [ (⟨1, 1, 0, 0, 0⟩, -α * c₁ + 4 * α * c₁₄ + 2 * α * c₂ * c₉ - 4 * α * c₃ * c₈ -
      2 * α * c₄ * c₇),
    (⟨1, 0, 1, 0, 0⟩, c₁ * c₁₂ - c₁ * c₇ + 2 * c₁₆ - 6 * c₃ * c₆ - 2 * c₅ * c₇ + 2 * c₉),
    (⟨2, 1, 0, 0, 0⟩, -β * c₁ + c₁ * c₉ + 6 * c₁₃ - 4 * c₃ * c₇),
    (⟨0, 1, 0, 0, 0⟩, -α ^ 2 * c₁ * c₁₁ + α ^ 2 * c₁₀ * c₂ + 2 * α ^ 2 * c₁₅ -
      2 * α ^ 2 * c₄ * c₈),
    (⟨0, 2, 0, 0, 0⟩, -c₁ * c₁₂ + 2 * c₁₆ - 6 * c₃ * c₆ + 2 * c₉),
    (⟨0, 0, 1, 0, 0⟩, -α * c₁ * c₈ + α * c₁₀ + α * c₁₂ * c₂ + 2 * α * c₁₇ -
      3 * α * c₄ * c₆ - 2 * α * c₅ * c₈),
    (⟨0, 0, 0, 1, 0⟩, c₁₂ + 2 * c₁₈ - c₁ - c₁ * c₆ - 3 * c₅ * c₆) ]

private def laxResList2 {R : Type*} [CommRing R]
    (α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₂ : R) : List (Jet5 × R) :=
  [ (⟨1, 1, 0, 0, 0⟩, 4 * c₉ - 6 * c₃ * c₆ - c₁ * c₇),
    (⟨0, 1, 0, 0, 0⟩, -2 * α * c₁ * c₈ + 2 * α * c₁₀ + α * c₂ * c₇ - 3 * α * c₄ * c₆),
    (⟨0, 0, 1, 0, 0⟩, -3 * c₁ * c₆ + 2 * c₁₂ - 3 * c₅ * c₆ + c₇) ]

private lemma coeff_laxResidual_candidateLax {R : Type*} [CommRing R]
    (α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈ : R) :
    let Res := laxResidual (gardnerF α β) (candidateLaxL α c₁ c₂ c₃ c₄ c₅)
      (candidateLaxM α c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈)
    Res.coeff 0 = evalJet5List (laxResList0 α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃
      c₁₄ c₁₅ c₁₆ c₁₇ c₁₈) ∧
    Res.coeff 1 = evalJet5List (laxResList1 α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃
      c₁₄ c₁₅ c₁₆ c₁₇ c₁₈) ∧
    Res.coeff 2 = evalJet5List (laxResList2 α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₂) ∧
    Res.coeff 3 = C (2 * c₇ - 3 * c₁ * c₆) * X 1 ∧
    ∀ k ≥ 4, Res.coeff k = 0 := by
  intro Res
  set F := gardnerF α β
  set L := candidateLaxL α c₁ c₂ c₃ c₄ c₅
  set M := candidateLaxM α c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈
  have hLsub : L.coeff.support ⊆ ({0, 1, 2} : Finset ℕ) := by
    intro k hk; rw [Finsupp.mem_support_iff] at hk
    rcases k with _ | _ | _ | k
    · simp
    · simp
    · simp
    · exfalso; exact hk (by simp [L, candidateLaxL_def])
  have hMsub : M.coeff.support ⊆ ({0, 1, 2, 3} : Finset ℕ) := by
    intro k hk; rw [Finsupp.mem_support_iff] at hk
    rcases k with _ | _ | _ | _ | k
    · simp
    · simp
    · simp
    · simp
    · exfalso; exact hk (by simp [M, candidateLaxM_def])
  have hl0 : L.coeff 0 = C c₃ * X 0 ^ 2 + C (α * c₄) * X 0 + C c₅ * X 1 := by
    simp [L, candidateLaxL_def]
  have hl1 : L.coeff 1 = C c₁ * X 0 + C (α * c₂) := by
    simp [L, candidateLaxL_def]
  have hl2 : L.coeff 2 = 1 := by
    simp [L, candidateLaxL_def]
  have hm0 : M.coeff 0 = C c₁₃ * X 0 ^ 3 + C (α * c₁₄) * X 0 ^ 2 + C (α ^ 2 * c₁₅) * X 0 +
      C c₁₆ * X 0 * X 1 + C (α * c₁₇) * X 1 + C c₁₈ * X 2 := by
    simp [M, candidateLaxM_def]
  have hm1 : M.coeff 1 = C c₉ * X 0 ^ 2 + C (α * c₁₀) * X 0 + C (α ^ 2 * c₁₁) + C c₁₂ * X 1 := by
    simp [M, candidateLaxM_def]
  have hm2 : M.coeff 2 = C c₇ * X 0 + C (α * c₈) := by
    simp [M, candidateLaxM_def]
  have hm3 : M.coeff 3 = C c₆ := by
    simp [M, candidateLaxM_def]
  have hL_ge3 : ∀ k ≥ 3, L.coeff k = 0 := fun k hk ↦ by
    by_contra hne; have hmem := hLsub (Finsupp.mem_support_iff.mpr hne); simp at hmem; omega
  have hM_ge4 : ∀ k ≥ 4, M.coeff k = 0 := fun k hk ↦ by
    by_contra hne; have hmem := hMsub (Finsupp.mem_support_iff.mpr hne); simp at hmem; omega
  have hResCoeff : ∀ k : ℕ, Res.coeff k =
      evolutionDeriv F (L.coeff k) +
        (L.coeff 0 * (DiffOp.dxPowLeft 0 M).coeff k +
          L.coeff 1 * (DiffOp.dxPowLeft 1 M).coeff k +
          L.coeff 2 * (DiffOp.dxPowLeft 2 M).coeff k) -
        (M.coeff 0 * (DiffOp.dxPowLeft 0 L).coeff k +
          M.coeff 1 * (DiffOp.dxPowLeft 1 L).coeff k +
          M.coeff 2 * (DiffOp.dxPowLeft 2 L).coeff k +
          M.coeff 3 * (DiffOp.dxPowLeft 3 L).coeff k) := by
    intro k
    dsimp only [Res]
    rw [laxResidual_def, DiffOp.coeff_add, DiffOp.coeff_evoDeriv, DiffOp.coeff_commutator,
      DiffOp.coeff_comp, DiffOp.coeff_comp]
    have hcLM : L.coeff.sum (fun m a ↦ a * (DiffOp.dxPowLeft m M).coeff k) =
        L.coeff 0 * (DiffOp.dxPowLeft 0 M).coeff k + L.coeff 1 * (DiffOp.dxPowLeft 1 M).coeff k +
          L.coeff 2 * (DiffOp.dxPowLeft 2 M).coeff k := by
      rw [Finsupp.sum, Finset.sum_subset hLsub]
      · simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
        ring
      · intro m _ hm; rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
    have hcML : M.coeff.sum (fun m a ↦ a * (DiffOp.dxPowLeft m L).coeff k) =
        M.coeff 0 * (DiffOp.dxPowLeft 0 L).coeff k + M.coeff 1 * (DiffOp.dxPowLeft 1 L).coeff k +
          M.coeff 2 * (DiffOp.dxPowLeft 2 L).coeff k +
          M.coeff 3 * (DiffOp.dxPowLeft 3 L).coeff k := by
      rw [Finsupp.sum, Finset.sum_subset hMsub]
      · simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
          Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
        ring
      · intro m _ hm; rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
    rw [hcLM, hcML]; ring
  have hF1 := natShift_gardnerF α β
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hResCoeff 0]
    simp only [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_zero,
      hl0, hl1, hl2, hm0, hm1, hm2, hm3]
    simp only [map_add, map_zero, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz,
      evolutionDeriv_X, natShiftDerivation_X, evo_C, natShift_C,
      Function.iterate_zero, Function.iterate_one, id_eq, smul_eq_mul]
    rw [show F = gardnerF α β from rfl, hF1, gardnerF_def]
    simp only [evalJet5List, laxResList0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monomial_jet5, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  · rw [hResCoeff 1]
    simp only [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
      DiffOp.coeff_dxLeft_zero, hl0, hl1, hl2, hm0, hm1, hm2, hm3]
    simp only [map_add, map_zero, map_nsmul, Derivation.leibniz_pow, Derivation.leibniz,
      evolutionDeriv_X, natShiftDerivation_X, evo_C, natShift_C,
      Function.iterate_zero, id_eq, smul_eq_mul]
    rw [show F = gardnerF α β from rfl, gardnerF_def]
    simp only [evalJet5List, laxResList1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monomial_jet5, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  · rw [hResCoeff 2]
    simp only [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
      DiffOp.coeff_dxLeft_zero, hl0, hl1, hl2, hm0, hm1, hm2, hm3]
    simp only [map_add, map_zero, Derivation.leibniz_pow, Derivation.leibniz, evo_one,
      natShiftDerivation_X, natShift_C, natShift_one, smul_eq_mul]
    simp only [evalJet5List, laxResList2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      monomial_jet5, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
    ring
  · rw [hResCoeff 3]
    simp only [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
      hl0, hl1, hl2, hL_ge3 3 (by omega), hm0, hm1, hm2, hm3]
    simp only [map_add, Derivation.leibniz, natShiftDerivation_X, natShift_C, natShift_one,
      map_zero, smul_eq_mul, map_sub, map_mul, map_ofNat]
    ring
  · intro k hk
    rw [hResCoeff k]
    rcases (show k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | hk6
    · simp only [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
        hl2, hL_ge3 3 (by omega), hL_ge3 4 (by omega), hm3, hM_ge4 4 (by omega)]
      simp only [map_add, natShift_C, natShift_one, map_zero]
      ring
    · simp only [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
        hl2, hL_ge3 3 (by omega), hL_ge3 4 (by omega), hL_ge3 5 (by omega), hm3,
        hM_ge4 4 (by omega), hM_ge4 5 (by omega), map_zero, add_zero]
      ring
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
      have hdxM1 : (DiffOp.dxPowLeft 1 M).coeff (m + 6) = 0 := by
        simp [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
          hM_ge4 (m + 6) (by omega), hM_ge4 (m + 5) (by omega)]
      have hdxM2 : (DiffOp.dxPowLeft 2 M).coeff (m + 6) = 0 := by
        simp [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
          hM_ge4 (m + 6) (by omega), hM_ge4 (m + 5) (by omega), hM_ge4 (m + 4) (by omega)]
      have hdxL1 : (DiffOp.dxPowLeft 1 L).coeff (m + 6) = 0 := by
        simp [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
          hL_ge3 (m + 6) (by omega), hL_ge3 (m + 5) (by omega)]
      have hdxL2 : (DiffOp.dxPowLeft 2 L).coeff (m + 6) = 0 := by
        simp [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
          hL_ge3 (m + 6) (by omega), hL_ge3 (m + 5) (by omega), hL_ge3 (m + 4) (by omega)]
      have hdxL3 : (DiffOp.dxPowLeft 3 L).coeff (m + 6) = 0 := by
        simp [DiffOp.dxPowLeft_succ, DiffOp.dxPowLeft_zero, DiffOp.coeff_dxLeft_succ,
          hL_ge3 (m + 6) (by omega), hL_ge3 (m + 5) (by omega), hL_ge3 (m + 4) (by omega),
          hL_ge3 (m + 3) (by omega)]
      simp only [DiffOp.dxPowLeft_zero, hL_ge3 (m + 6) (by omega), map_zero,
        hM_ge4 (m + 6) (by omega), hdxM1, hdxM2, hdxL1, hdxL2, hdxL3]
      ring

/-- Nonlinear coefficient equations extracted from the $u_x D_x^3$, $u u_x D_x^2$,
$u_{3x} D_x$, and $u_{3x} \mathrm{I}$ terms of the candidate Lax residual
$\mathcal{L}_t + [\mathcal{L}, \mathcal{M}]$. -/
theorem coeff_laxResidual_candidateLax_eqs {R : Type*} [CommRing R]
    (α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈ : R) :
    let Res := laxResidual (gardnerF α β) (candidateLaxL α c₁ c₂ c₃ c₄ c₅)
      (candidateLaxM α c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈)
    (Res.coeff 3).coeff (Finsupp.single 1 1) = 2 * c₇ - 3 * c₁ * c₆ ∧
    (Res.coeff 2).coeff (Finsupp.single 0 1 + Finsupp.single 1 1) =
      4 * c₉ - 6 * c₃ * c₆ - c₁ * c₇ ∧
    (Res.coeff 1).coeff (Finsupp.single 3 1) = c₁₂ + 2 * c₁₈ - c₁ - c₁ * c₆ - 3 * c₅ * c₆ ∧
    (Res.coeff 0).coeff (Finsupp.single 3 1) = α * (c₁₇ - c₄ + c₂ * c₁₈ - c₄ * c₆ - c₅ * c₈) := by
  intro Res
  have ⟨h0, h1, h2, h3, _⟩ := coeff_laxResidual_candidateLax α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀
    c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h3, show C (2 * c₇ - 3 * c₁ * c₆) * (X 1 : MvPolynomial ℕ R) =
      monomial (Finsupp.single 1 1) (2 * c₇ - 3 * c₁ * c₆) by rw [X, C_mul_monomial, mul_one],
      coeff_monomial]
    simp
  · have hm : Finsupp.single 0 1 + Finsupp.single 1 1 = (⟨1, 1, 0, 0, 0⟩ : Jet5).toFinsupp := by
      simp [Jet5.toFinsupp]
    rw [hm, h2, coeff_evalJet5List]
    have hr : (((laxResList2 α c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₂).filter fun p ↦
        decide (p.1 = ⟨1, 1, 0, 0, 0⟩)).map Prod.snd).sum = (4 * c₉ - 6 * c₃ * c₆ - c₁ * c₇) + 0 :=
      rfl
    rw [hr, add_zero]
  · have hm : Finsupp.single 3 1 = (⟨0, 0, 0, 1, 0⟩ : Jet5).toFinsupp := by simp [Jet5.toFinsupp]
    rw [hm, h1, coeff_evalJet5List]
    have hr : (((laxResList1 α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈
        ).filter fun p ↦ decide (p.1 = ⟨0, 0, 0, 1, 0⟩)).map Prod.snd).sum =
        (c₁₂ + 2 * c₁₈ - c₁ - c₁ * c₆ - 3 * c₅ * c₆) + 0 := rfl
    rw [hr, add_zero]
  · have hm : Finsupp.single 3 1 = (⟨0, 0, 0, 1, 0⟩ : Jet5).toFinsupp := by simp [Jet5.toFinsupp]
    rw [hm, h0, coeff_evalJet5List]
    have hr : (((laxResList0 α β c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃ c₁₄ c₁₅ c₁₆ c₁₇ c₁₈
        ).filter fun p ↦ decide (p.1 = ⟨0, 0, 0, 1, 0⟩)).map Prod.snd).sum =
        α * (c₁₇ - c₄ + c₂ * c₁₈ - c₄ * c₆ - c₅ * c₈) + 0 := rfl
    rw [hr, add_zero]

end CandidateLaxPair

/-! ### 3. One-parameter Gardner Lax pair and off-shell compatibility (Section 8) -/

section OneParamGardnerLax

/-- One-parameter Gardner Lax operator $\mathcal{L}$, where $r$ represents $\pm \sqrt{-6\beta}$
(satisfying $r^2 = -6\beta$). -/
noncomputable def gardnerLaxL {R : Type*} [CommRing R] [Algebra ℚ R] (α β ε r : R) : DiffOp R :=
  DiffOp.dxPow 2 + DiffOp.term 1 (C (2 * ε) * X 0) +
    DiffOp.ofPoly (C (algebraMap ℚ R (1 / 6)) *
      (C (6 * ε ^ 2 + β) * X 0 ^ 2 + C α * X 0 + C (6 * ε + r) * X 1))

/-- Definitional characterization of `gardnerLaxL`. -/
lemma gardnerLaxL_def {R : Type*} [CommRing R] [Algebra ℚ R] (α β ε r : R) :
    gardnerLaxL α β ε r =
      DiffOp.dxPow 2 + DiffOp.term 1 (C (2 * ε) * X 0) +
        DiffOp.ofPoly (C (algebraMap ℚ R (1 / 6)) *
          (C (6 * ε ^ 2 + β) * X 0 ^ 2 + C α * X 0 + C (6 * ε + r) * X 1)) := by
  rfl

/-- One-parameter Gardner Lax operator $\mathcal{M}$, where $r$ represents $\pm \sqrt{-6\beta}$
(satisfying $r^2 = -6\beta$). -/
noncomputable def gardnerLaxM {R : Type*} [CommRing R] [Algebra ℚ R] (α β ε r : R) : DiffOp R :=
  DiffOp.term 3 (C (-4)) + DiffOp.term 2 (C (-12 * ε) * X 0) +
    DiffOp.term 1 (-(C (12 * ε ^ 2 + β) * X 0 ^ 2 + C α * X 0 + C (12 * ε + r) * X 1)) +
    DiffOp.ofPoly (-(C (algebraMap ℚ R (1 / 3) * ε * (12 * ε ^ 2 + 2 * β)) * X 0 ^ 3 +
      C (algebraMap ℚ R (1 / 2) * α * ε) * X 0 ^ 2 +
      C (12 * ε ^ 2 + β + ε * r) * X 0 * X 1 +
      C (algebraMap ℚ R (1 / 2) * α) * X 1 +
      C (algebraMap ℚ R (1 / 2) * (6 * ε + r)) * X 2))

/-- Definitional characterization of `gardnerLaxM`. -/
lemma gardnerLaxM_def {R : Type*} [CommRing R] [Algebra ℚ R] (α β ε r : R) :
    gardnerLaxM α β ε r =
      DiffOp.term 3 (C (-4)) + DiffOp.term 2 (C (-12 * ε) * X 0) +
        DiffOp.term 1 (-(C (12 * ε ^ 2 + β) * X 0 ^ 2 + C α * X 0 + C (12 * ε + r) * X 1)) +
        DiffOp.ofPoly (-(C (algebraMap ℚ R (1 / 3) * ε * (12 * ε ^ 2 + 2 * β)) * X 0 ^ 3 +
          C (algebraMap ℚ R (1 / 2) * α * ε) * X 0 ^ 2 +
          C (12 * ε ^ 2 + β + ε * r) * X 0 * X 1 +
          C (algebraMap ℚ R (1 / 2) * α) * X 1 +
          C (algebraMap ℚ R (1 / 2) * (6 * ε + r)) * X 2)) := by
  rfl

/-- Parameterized form of the Gardner Lax operator $\mathcal{L}$ in terms of $c_1$. -/
noncomputable def gardnerLaxLFinal {R : Type*} [CommRing R] [Algebra ℚ R] (α β c₁ r : R) :
    DiffOp R :=
  DiffOp.dxPow 2 + DiffOp.term 1 (C c₁ * X 0) +
    DiffOp.ofPoly (C (algebraMap ℚ R (1 / 6)) *
      (C (algebraMap ℚ R (1 / 2) * (3 * c₁ ^ 2 + 2 * β)) * X 0 ^ 2 +
        C α * X 0 + C (3 * c₁ + r) * X 1))

/-- Parameterized form of the Gardner Lax operator $\mathcal{M}$ in terms of $c_1$. -/
noncomputable def gardnerLaxMFinal {R : Type*} [CommRing R] [Algebra ℚ R] (α β c₁ r : R) :
    DiffOp R :=
  DiffOp.term 3 (C (-4)) + DiffOp.term 2 (C (-6 * c₁) * X 0) +
    DiffOp.term 1 (-(C (3 * c₁ ^ 2 + β) * X 0 ^ 2 + C α * X 0 + C (6 * c₁ + r) * X 1)) +
    DiffOp.ofPoly (-(C (algebraMap ℚ R (1 / 6) * c₁ * (3 * c₁ ^ 2 + 2 * β)) * X 0 ^ 3 +
      C (algebraMap ℚ R (1 / 4) * α * c₁) * X 0 ^ 2 +
      C (algebraMap ℚ R (1 / 2) * (6 * c₁ ^ 2 + 2 * β + c₁ * r)) * X 0 * X 1 +
      C (algebraMap ℚ R (1 / 2) * α) * X 1 +
      C (algebraMap ℚ R (1 / 2) * (3 * c₁ + r)) * X 2))

/-- Setting $c_1 = 2\varepsilon$ transforms `gardnerLaxLFinal` and `gardnerLaxMFinal` into
`gardnerLaxL` and `gardnerLaxM`. -/
theorem gardnerLaxFinal_two_mul {R : Type*} [CommRing R] [Algebra ℚ R] (α β ε r : R) :
    gardnerLaxLFinal α β (2 * ε) r = gardnerLaxL α β ε r ∧
      gardnerLaxMFinal α β (2 * ε) r = gardnerLaxM α β ε r := by
  have h2 : (2 : R) * algebraMap ℚ R (1 / 2) = 1 := by
    rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat (algebraMap ℚ R) 2).symm, ← map_mul]
    norm_num
  have h4 : (2 : R) * algebraMap ℚ R (1 / 4) = algebraMap ℚ R (1 / 2) := by
    rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat (algebraMap ℚ R) 2).symm, ← map_mul]
    norm_num
  have h6 : (2 : R) * algebraMap ℚ R (1 / 6) = algebraMap ℚ R (1 / 3) := by
    rw [show (2 : R) = algebraMap ℚ R 2 from (map_ofNat (algebraMap ℚ R) 2).symm, ← map_mul]
    norm_num
  constructor
  · refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    have heq : algebraMap ℚ R (1 / 2) * (3 * (2 * ε) ^ 2 + 2 * β) = 6 * ε ^ 2 + β := by
      linear_combination (6 * ε ^ 2 + β) * h2
    have h3 : (3 : R) * (2 * ε) + r = 6 * ε + r := by ring
    simp only [gardnerLaxLFinal, gardnerLaxL_def, DiffOp.coeff_add, DiffOp.coeff_dxPow,
      DiffOp.coeff_term, DiffOp.coeff_ofPoly, heq, h3, Finsupp.single_apply]
  · refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    have e1 : algebraMap ℚ R (1 / 6) * (2 * ε) * (3 * (2 * ε) ^ 2 + 2 * β) =
        algebraMap ℚ R (1 / 3) * ε * (12 * ε ^ 2 + 2 * β) := by
      linear_combination ε * (12 * ε ^ 2 + 2 * β) * h6
    have e2 : algebraMap ℚ R (1 / 4) * α * (2 * ε) = algebraMap ℚ R (1 / 2) * α * ε := by
      linear_combination α * ε * h4
    have e3 : algebraMap ℚ R (1 / 2) * (6 * (2 * ε) ^ 2 + 2 * β + 2 * ε * r) =
        12 * ε ^ 2 + β + ε * r := by
      linear_combination (12 * ε ^ 2 + β + ε * r) * h2
    have e4 : (-6 : R) * (2 * ε) = -12 * ε := by ring
    have e5 : (3 : R) * (2 * ε) ^ 2 + β = 12 * ε ^ 2 + β := by ring
    have e6 : (6 : R) * (2 * ε) + r = 12 * ε + r := by ring
    have e7 : (3 : R) * (2 * ε) + r = 6 * ε + r := by ring
    simp only [gardnerLaxMFinal, gardnerLaxM_def, DiffOp.coeff_add, DiffOp.coeff_term,
      DiffOp.coeff_ofPoly, e1, e2, e3, e4, e5, e6, e7, Finsupp.single_apply]

/-- **Main Gardner Lax pair theorem**: for any $r$ with $r^2 = -6\beta$,
$(\mathcal{L}, \mathcal{M})$ satisfies the formal Lax equation
$\mathcal{L}_t + [\mathcal{L}, \mathcal{M}] = 0$ for the Gardner equation. -/
theorem isLaxPair_gardnerLax {R : Type*} [CommRing R] [Algebra ℚ R] {α β ε r : R}
    (hr : r ^ 2 = -6 * β) :
    IsLaxPair (gardnerF α β) (gardnerLaxL α β ε r) (gardnerLaxM α β ε r) := by
  have hL : gardnerLaxL α β ε r =
      candidateLaxL α (2 * ε) 0 (algebraMap ℚ R (1 / 6) * (6 * ε ^ 2 + β))
        (algebraMap ℚ R (1 / 6)) (algebraMap ℚ R (1 / 6) * (6 * ε + r)) := by
    refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp only [gardnerLaxL_def, candidateLaxL_def, DiffOp.coeff_add, DiffOp.coeff_dxPow,
      DiffOp.coeff_term, DiffOp.coeff_ofPoly, mul_zero, map_zero, add_zero, map_mul,
      Finsupp.single_apply]
    split_ifs <;> try omega
    all_goals ring
  have hM : gardnerLaxM α β ε r =
      candidateLaxM α (-4) (-12 * ε) 0 (-(12 * ε ^ 2 + β)) (-1) 0 (-(12 * ε + r))
        (-(algebraMap ℚ R (1 / 3) * ε * (12 * ε ^ 2 + 2 * β)))
        (-(algebraMap ℚ R (1 / 2) * ε)) 0 (-(12 * ε ^ 2 + β + ε * r))
        (-(algebraMap ℚ R (1 / 2))) (-(algebraMap ℚ R (1 / 2) * (6 * ε + r))) := by
    refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp only [gardnerLaxM_def, candidateLaxM_def, DiffOp.coeff_add, DiffOp.coeff_term,
      DiffOp.coeff_ofPoly, mul_zero, map_zero, add_zero, mul_neg, mul_one, map_neg,
      map_mul, Finsupp.single_apply]
    split_ifs <;> try omega
    all_goals ring
  rw [isLaxPair_iff, hL, hM]
  have ⟨h0, h1, h2, h3, hge⟩ := coeff_laxResidual_candidateLax α β (2 * ε) 0
    (algebraMap ℚ R (1 / 6) * (6 * ε ^ 2 + β)) (algebraMap ℚ R (1 / 6))
    (algebraMap ℚ R (1 / 6) * (6 * ε + r)) (-4) (-12 * ε) 0 (-(12 * ε ^ 2 + β)) (-1) 0
    (-(12 * ε + r)) (-(algebraMap ℚ R (1 / 3) * ε * (12 * ε ^ 2 + 2 * β)))
    (-(algebraMap ℚ R (1 / 2) * ε)) 0 (-(12 * ε ^ 2 + β + ε * r))
    (-(algebraMap ℚ R (1 / 2))) (-(algebraMap ℚ R (1 / 2) * (6 * ε + r)))
  set s6 : R := algebraMap ℚ R (1 / 6)
  have hs6 : (6 : R) * s6 = 1 := ratCast_mul_six
  have h12 : algebraMap ℚ R (1 / 2) = 3 * s6 := by
    rw [show (1 / 2 : ℚ) = 3 * (1 / 6) by norm_num, map_mul, map_ofNat]
  have h13 : algebraMap ℚ R (1 / 3) = 2 * s6 := by
    rw [show (1 / 3 : ℚ) = 2 * (1 / 6) by norm_num, map_mul, map_ofNat]
  have hkill : ∀ x : R, (6 : R) * x = 0 → x = 0 := fun x hx ↦ by
    calc x = (s6 * 6) * x := by rw [mul_comm s6 6, hs6, one_mul]
      _ = s6 * (6 * x) := by rw [mul_assoc]
      _ = 0 := by rw [hx, mul_zero]
  have hlist0 : ∀ l : List (Jet5 × R), (∀ p ∈ l, p.2 = 0) → evalJet5List l = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p tl ih =>
      simp only [evalJet5List, List.map_cons, List.sum_cons] at ih ⊢
      rw [hl p (by simp), map_zero, zero_add, ih fun q hq ↦ hl q (by simp [hq])]
  refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
  rcases k with _ | _ | _ | _ | k
  · rw [h0, DiffOp.coeff_zero]; apply hlist0
    intro p hp
    simp only [laxResList0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> apply hkill <;> (try rw [h12]) <;> (try rw [h13])
    · ring
    · linear_combination (24 * ε * (6 * ε ^ 2 + β) + 2 * (12 * ε + r) * (6 * ε ^ 2 + β) -
        2 * β * (6 * ε + r) - 12 * ε * (12 * ε ^ 2 + 2 * β)) * hs6
    · linear_combination 0 * hs6
    · linear_combination (6 * (6 * ε ^ 2 + β) + 6 * ε * (6 * ε + r)) * hs6
    · linear_combination (-α * β + α * (12 * ε ^ 2 + β) - 12 * α * ε ^ 2) * hs6
    · linear_combination (-β * (6 * ε + r) + (6 * ε + r) * (12 * ε ^ 2 + β) +
        24 * ε * (6 * ε ^ 2 + β) - 6 * ε * (12 * ε ^ 2 + 2 * β)) * hs6
    · linear_combination (-2 * β * (6 * ε ^ 2 + β) - 12 * ε ^ 2 * (12 * ε ^ 2 + 2 * β) +
        2 * (6 * ε ^ 2 + β) * (12 * ε ^ 2 + β)) * hs6
    · ring
    · linear_combination ((12 * ε + r) * (6 * ε + r) + 24 * (6 * ε ^ 2 + β)) * hs6 + hr
    · linear_combination (α * (12 * ε + r) - 6 * α * ε - α * (6 * ε + r)) * hs6
    · ring
    · linear_combination (-3 * α + 3 * α) * hs6
    · linear_combination (-3 * (6 * ε + r) + 3 * (6 * ε + r)) * hs6
  · rw [h1, DiffOp.coeff_zero]; apply hlist0
    intro p hp
    simp only [laxResList1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> apply hkill <;> (try rw [h12]) <;> (try rw [h13])
    · linear_combination (12 * α * ε) * hs6
    · linear_combination (24 * (6 * ε ^ 2 + β) + 24 * ε * (6 * ε + r)) * hs6
    · linear_combination (-12 * ε * (12 * ε ^ 2 + 2 * β) + 48 * ε * (6 * ε ^ 2 + β)) * hs6
    · ring
    · linear_combination (24 * (6 * ε ^ 2 + β)) * hs6
    · linear_combination (6 * α) * hs6
    · linear_combination (6 * (6 * ε + r)) * hs6
  · rw [h2, DiffOp.coeff_zero]; apply hlist0
    intro p hp
    simp only [laxResList2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      dsimp only <;> apply hkill
    · linear_combination (24 * (6 * ε ^ 2 + β)) * hs6
    · linear_combination (12 * α) * hs6
    · linear_combination (12 * (6 * ε + r)) * hs6
  · rw [h3, DiffOp.coeff_zero, show (2 * (-12 * ε) - 3 * (2 * ε) * -4 : R) = 0 by ring,
      map_zero, zero_mul]
  · rw [hge (k + 4) (by omega), DiffOp.coeff_zero]

private lemma evoDeriv_sub {R : Type*} [CommRing R] (F₁ F₂ : MvPolynomial ℕ R) (P : DiffOp R) :
    DiffOp.evoDeriv (F₁ - F₂) P = DiffOp.evoDeriv F₁ P - DiffOp.evoDeriv F₂ P := by
  refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
  rw [DiffOp.coeff_sub, DiffOp.coeff_evoDeriv, DiffOp.coeff_evoDeriv, DiffOp.coeff_evoDeriv]
  have hiter : ∀ n : ℕ, (natShiftDerivation R)^[n] (F₁ - F₂) =
      (natShiftDerivation R)^[n] F₁ - (natShiftDerivation R)^[n] F₂ := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, map_sub]
  have hsub : evolutionDeriv (F₁ - F₂) = evolutionDeriv F₁ - evolutionDeriv F₂ := by
    refine MvPolynomial.derivation_ext fun n ↦ ?_
    rw [sub_apply, evolutionDeriv_X, evolutionDeriv_X, evolutionDeriv_X, hiter]
  have h := congr_arg (fun d : Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) ↦ d (P.coeff k))
    hsub
  simpa [sub_apply] using h

/-- **Off-shell formal Lax operator identity**: for any evolution polynomial $F$ (setting
$R_{\mathrm{poly}} = F - F_{\mathrm{Gardner}} = F + \alpha u u_x + \beta u^2 u_x + u_{3x}$),
$$\mathcal{L}_t + [\mathcal{L}, \mathcal{M}] =
\tfrac{1}{6}\big((6\varepsilon + r) D_x R_{\mathrm{poly}} +
(\alpha + 2(6\varepsilon^2 + \beta) u) R_{\mathrm{poly}}\big)\,\mathrm{I} +
2\varepsilon R_{\mathrm{poly}}\,D_x.$$ -/
theorem laxResidual_gardnerLax_offShell {R : Type*} [CommRing R] [Algebra ℚ R]
    {α β ε r : R} (hr : r ^ 2 = -6 * β) (F : MvPolynomial ℕ R) :
    let Rpoly := F - gardnerF α β
    laxResidual F (gardnerLaxL α β ε r) (gardnerLaxM α β ε r) =
      DiffOp.ofPoly (C (algebraMap ℚ R (1 / 6)) *
        (C (6 * ε + r) * natShiftDerivation R Rpoly +
          (C α + C (2 * (6 * ε ^ 2 + β)) * X 0) * Rpoly)) +
        DiffOp.term 1 (C (2 * ε) * Rpoly) := by
  intro Rpoly
  have hlax : laxResidual (gardnerF α β) (gardnerLaxL α β ε r) (gardnerLaxM α β ε r) = 0 :=
    isLaxPair_iff.mp (isLaxPair_gardnerLax hr)
  have hdiff : laxResidual F (gardnerLaxL α β ε r) (gardnerLaxM α β ε r) =
      DiffOp.evoDeriv Rpoly (gardnerLaxL α β ε r) := by
    have hsub : laxResidual F (gardnerLaxL α β ε r) (gardnerLaxM α β ε r) -
        laxResidual (gardnerF α β) (gardnerLaxL α β ε r) (gardnerLaxM α β ε r) =
        DiffOp.evoDeriv Rpoly (gardnerLaxL α β ε r) := by
      rw [laxResidual_def, laxResidual_def, evoDeriv_sub]
      abel
    rw [hlax, sub_zero] at hsub
    exact hsub
  rw [hdiff]
  refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
  · simp only [gardnerLaxL_def, DiffOp.coeff_evoDeriv, DiffOp.coeff_add, DiffOp.coeff_dxPow,
      DiffOp.coeff_term, DiffOp.coeff_ofPoly, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by omega : (0 : ℕ) ≠ 2),
      Finsupp.single_eq_of_ne (by omega : (0 : ℕ) ≠ 1), zero_add, add_zero]
    rw [evo_C_mul, map_add, map_add, evo_C_mul, evo_C_mul, evo_C_mul,
      Derivation.leibniz_pow, evolutionDeriv_X, evolutionDeriv_X]
    simp only [Function.iterate_zero, Function.iterate_one, id_eq, smul_eq_mul, map_mul]
    rw [show (C (2 : R) : MvPolynomial ℕ R) = 2 from map_ofNat C 2]
    ring
  · simp only [gardnerLaxL_def, DiffOp.coeff_evoDeriv, DiffOp.coeff_add, DiffOp.coeff_dxPow,
      DiffOp.coeff_term, DiffOp.coeff_ofPoly, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by omega : (1 : ℕ) ≠ 2),
      Finsupp.single_eq_of_ne (by omega : (1 : ℕ) ≠ 0),
      zero_add, add_zero, evo_C_mul, evolutionDeriv_X, Function.iterate_zero, id_eq]
  · simp only [gardnerLaxL_def, DiffOp.coeff_evoDeriv, DiffOp.coeff_add, DiffOp.coeff_dxPow,
      DiffOp.coeff_term, DiffOp.coeff_ofPoly, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by omega : (2 : ℕ) ≠ 1),
      Finsupp.single_eq_of_ne (by omega : (2 : ℕ) ≠ 0),
      add_zero, evo_one]
  · simp only [gardnerLaxL_def, DiffOp.coeff_evoDeriv, DiffOp.coeff_add, DiffOp.coeff_dxPow,
      DiffOp.coeff_term, DiffOp.coeff_ofPoly,
      Finsupp.single_eq_of_ne (by omega : k ≠ 2),
      Finsupp.single_eq_of_ne (by omega : k ≠ 1),
      Finsupp.single_eq_of_ne (by omega : k ≠ 0),
      add_zero, map_zero]

/-- Non-triviality of the Gardner Lax pair: over a characteristic-zero field, for
$(\alpha, \beta, \varepsilon) \ne (0, 0, 0)$ with $r^2 = -6\beta$, the Lax pair does not
commute identically off-shell (i.e. `laxResidual 0 L M ≠ 0`). -/
theorem laxResidual_gardnerLax_zero_ne_zero {K : Type*} [Field K] [CharZero K]
    {α β ε r : K} (hr : r ^ 2 = -6 * β) (hne : α ≠ 0 ∨ β ≠ 0 ∨ ε ≠ 0) :
    laxResidual 0 (gardnerLaxL α β ε r) (gardnerLaxM α β ε r) ≠ 0 := by
  intro h0
  have hoff := laxResidual_gardnerLax_offShell (α := α) (β := β) (ε := ε) hr 0
  rw [h0, zero_sub] at hoff
  have h1 := congr_arg (fun P : DiffOp K ↦ P.coeff 1) hoff
  have h0' := congr_arg (fun P : DiffOp K ↦ P.coeff 0) hoff
  simp only [DiffOp.coeff_zero, DiffOp.coeff_add, DiffOp.coeff_ofPoly, DiffOp.coeff_term,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega : 0 ≠ 1),
    Finsupp.single_eq_of_ne (by omega : 1 ≠ 0), zero_add, add_zero] at h1 h0'
  have hε : ε = 0 := by
    have hc := congr_arg (fun p : MvPolynomial ℕ K ↦ p.coeff (Finsupp.single 3 1)) h1
    rw [show (0 : MvPolynomial ℕ K).coeff (Finsupp.single 3 1) = 0 from rfl,
      gardnerF_def, neg_neg] at hc
    let l1 : List (Jet5 × K) := [(⟨1, 1, 0, 0, 0⟩, 2 * ε * α), (⟨2, 1, 0, 0, 0⟩, 2 * ε * β),
      (⟨0, 0, 0, 1, 0⟩, 2 * ε)]
    have hsplit : C (2 * ε) * (C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1 + X 3) =
        evalJet5List l1 := by
      simp only [l1, evalJet5List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monomial_jet5, map_mul]
      ring
    have hm : Finsupp.single 3 1 = (⟨0, 0, 0, 1, 0⟩ : Jet5).toFinsupp := by simp [Jet5.toFinsupp]
    rw [hsplit, hm, coeff_evalJet5List] at hc
    have heval : ((l1.filter fun p ↦ decide (p.1 = ⟨0, 0, 0, 1, 0⟩)).map Prod.snd).sum =
        2 * ε + 0 := rfl
    rw [heval, add_zero] at hc
    linear_combination -hc / 2
  have h6r : 6 * ε + r = 0 := by
    have hc := congr_arg (fun p : MvPolynomial ℕ K ↦ p.coeff (Finsupp.single 4 1)) h0'
    rw [show (0 : MvPolynomial ℕ K).coeff (Finsupp.single 4 1) = 0 from rfl,
      map_neg, natShift_gardnerF, gardnerF_def, neg_neg, neg_neg] at hc
    let l2 : List (Jet5 × K) :=
      [ (⟨0, 2, 0, 0, 0⟩, algebraMap ℚ K (1 / 6) * (6 * ε + r) * α),
        (⟨1, 0, 1, 0, 0⟩, algebraMap ℚ K (1 / 6) * (6 * ε + r) * α),
        (⟨1, 2, 0, 0, 0⟩, algebraMap ℚ K (1 / 6) * (6 * ε + r) * (2 * β)),
        (⟨2, 0, 1, 0, 0⟩, algebraMap ℚ K (1 / 6) * (6 * ε + r) * β),
        (⟨0, 0, 0, 0, 1⟩, algebraMap ℚ K (1 / 6) * (6 * ε + r)),
        (⟨1, 1, 0, 0, 0⟩, algebraMap ℚ K (1 / 6) * α ^ 2),
        (⟨2, 1, 0, 0, 0⟩, algebraMap ℚ K (1 / 6) * (α * β + 2 * (6 * ε ^ 2 + β) * α)),
        (⟨3, 1, 0, 0, 0⟩, algebraMap ℚ K (1 / 6) * (2 * (6 * ε ^ 2 + β) * β)),
        (⟨0, 0, 0, 1, 0⟩, algebraMap ℚ K (1 / 6) * α),
        (⟨1, 0, 0, 1, 0⟩, algebraMap ℚ K (1 / 6) * (2 * (6 * ε ^ 2 + β))) ]
    have hsplit : C (algebraMap ℚ K (1 / 6)) *
        (C (6 * ε + r) * (C α * X 1 ^ 2 + C α * X 0 * X 2 + 2 * C β * X 0 * X 1 ^ 2 +
            C β * X 0 ^ 2 * X 2 + X 4) +
          (C α + C (2 * (6 * ε ^ 2 + β)) * X 0) *
            (C α * X 0 * X 1 + C β * X 0 ^ 2 * X 1 + X 3)) =
        evalJet5List l2 := by
      simp only [l2, evalJet5List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monomial_jet5, map_add, map_mul, map_pow, map_ofNat]
      ring
    have hm : Finsupp.single 4 1 = (⟨0, 0, 0, 0, 1⟩ : Jet5).toFinsupp := by simp [Jet5.toFinsupp]
    rw [hsplit, hm, coeff_evalJet5List] at hc
    have heval : ((l2.filter fun p ↦ decide (p.1 = ⟨0, 0, 0, 0, 1⟩)).map Prod.snd).sum =
        algebraMap ℚ K (1 / 6) * (6 * ε + r) + 0 := rfl
    rw [heval, add_zero] at hc
    have h6 := ratCast_mul_six (R := K)
    linear_combination -6 * hc - (6 * ε + r) * h6
  have hr0 : r = 0 := by linear_combination h6r - 6 * hε
  have hβ : β = 0 := by linear_combination (hr - r * hr0) / 6
  have hα : α = 0 := by
    have hc := congr_arg (fun p : MvPolynomial ℕ K ↦ p.coeff (Finsupp.single 3 1)) h0'
    rw [show (0 : MvPolynomial ℕ K).coeff (Finsupp.single 3 1) = 0 from rfl,
      hε, hr0, hβ, map_neg, natShift_gardnerF, gardnerF_def] at hc
    simp only [mul_zero, zero_add, zero_mul, map_zero, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, neg_neg] at hc
    let l3 : List (Jet5 × K) := [(⟨1, 1, 0, 0, 0⟩, algebraMap ℚ K (1 / 6) * α ^ 2),
      (⟨0, 0, 0, 1, 0⟩, algebraMap ℚ K (1 / 6) * α)]
    have hsplit : C (algebraMap ℚ K (1 / 6)) * (C α * (C α * X 0 * X 1 + X 3)) =
        evalJet5List l3 := by
      simp only [l3, evalJet5List, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        monomial_jet5, map_mul, map_pow]
      ring
    have hm : Finsupp.single 3 1 = (⟨0, 0, 0, 1, 0⟩ : Jet5).toFinsupp := by simp [Jet5.toFinsupp]
    rw [hsplit, hm, coeff_evalJet5List] at hc
    have heval : ((l3.filter fun p ↦ decide (p.1 = ⟨0, 0, 0, 1, 0⟩)).map Prod.snd).sum =
        algebraMap ℚ K (1 / 6) * α + 0 := rfl
    rw [heval, add_zero] at hc
    have h6 := ratCast_mul_six (R := K)
    linear_combination -6 * hc - α * h6
  rcases hne with h | h | h
  · exact h hα
  · exact h hβ
  · exact h hε

section AnalyticOffShell

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
private lemma hasDerivAt_iteratedDeriv_t_smooth
    {f : ℝ → ℝ → 𝕜} (hf : ContDiff ℝ ⊤ (Function.uncurry f)) (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ iteratedDeriv k (f s) x)
      (iteratedDeriv k (fun y ↦ deriv (fun τ ↦ f τ y) t) x) t := by
  have hzero : ContDiff ℝ ⊤ (Function.uncurry (fun _ _ : ℝ ↦ (0 : 𝕜))) := contDiff_const
  have hevo : ∀ s y : ℝ, deriv (fun _ : ℝ ↦ (0 : 𝕜)) s = jetEval (fun _ _ ↦ 0) s y 0 := by
    intro s y; simp
  have hd := DiffOp.hasDerivAt_applySmooth_t hzero hf hevo (DiffOp.dxPow (R := 𝕜) k) t x
  have h1 : (fun s ↦ (DiffOp.dxPow (R := 𝕜) k).applySmooth (fun _ _ ↦ 0) f s x) =
      fun s ↦ iteratedDeriv k (f s) x := by
    funext s; simp
  have h2 : (DiffOp.evoDeriv 0 (DiffOp.dxPow (R := 𝕜) k)).applySmooth (fun _ _ ↦ 0) f t x = 0 := by
    have h0 : DiffOp.evoDeriv (0 : MvPolynomial ℕ 𝕜) (DiffOp.dxPow (R := 𝕜) k) = 0 := by
      refine DiffOp.ext (Finsupp.ext fun m ↦ ?_)
      rw [DiffOp.coeff_evoDeriv, DiffOp.coeff_dxPow, DiffOp.coeff_zero]
      by_cases hm : k = m
      · subst hm; rw [Finsupp.single_eq_same, evo_one]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hm), map_zero]
    rw [h0, DiffOp.applySmooth_zero]
  rw [h1, h2, zero_add, DiffOp.applySmooth_dxPow] at hd
  exact hd

/-- **Analytic off-shell Lax compatibility identity**: for any jointly smooth
$u, \psi : \mathbb{R} \to \mathbb{R} \to \mathbb{k}$ (without assuming $u$ solves the Gardner
equation) and $r^2 = -6\beta$, with $\mathrm{res} = u_t + \alpha u u_x + \beta u^2 u_x + u_{3x}$,
$+(\mathcal{L}_t + [\mathcal{L}, \mathcal{M}])\psi = +\mathrm{RHS}$ where $\mathrm{RHS}$ is
$\frac{1}{6}\big((6\varepsilon + r)\,\partial_x \mathrm{res} +
(\alpha + 2(6\varepsilon^2 + \beta) u)\,\mathrm{res}\big)\psi +
2\varepsilon\,\mathrm{res}\,\psi_x$. (Eliminating $D_x^2 \psi$ and $D_t \psi$ directly gives
$D_t D_x^2 \psi - D_x^2 D_t \psi = -(\mathcal{L}_t + [\mathcal{L}, \mathcal{M}])\psi =
-\mathrm{RHS}$.) -/
theorem gardnerLax_analytic_offShell
    {u ψ : ℝ → ℝ → 𝕜} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    (hψ : ContDiff ℝ ⊤ (Function.uncurry ψ))
    {α β ε r : 𝕜} (hr : r ^ 2 = -6 * β) (t x : ℝ) :
    let L := gardnerLaxL α β ε r
    let M := gardnerLaxM α β ε r
    (deriv (fun s ↦ L.applySmooth u ψ s x) t -
        L.applySmooth u (fun s y ↦ deriv (fun τ ↦ ψ τ y) s) t x) +
      (L.applySmooth u (fun s y ↦ M.applySmooth u ψ s y) t x -
        M.applySmooth u (fun s y ↦ L.applySmooth u ψ s y) t x) =
      (1 / 6 : 𝕜) *
          ((6 * ε + r) * deriv (gardnerResidual α β u t) x +
            (α + 2 * (6 * ε ^ 2 + β) * u t x) * gardnerResidual α β u t x) * ψ t x +
        2 * ε * gardnerResidual α β u t x * deriv (ψ t) x := by
  intro L M
  have hspatial_u : ContDiff ℝ ⊤ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hspatial_ψ : ContDiff ℝ ⊤ (ψ t) := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hq6 : algebraMap ℚ 𝕜 (1 / 6) = (1 / 6 : 𝕜) := by
    rw [map_div₀, map_one, map_ofNat]
  -- Step 1: Analytic L_t ψ = ∂_t(L ψ) - L(∂_t ψ) via Schwarz on u and ψ.
  have hL_eval : ∀ (f : ℝ → ℝ → 𝕜) (s y : ℝ),
      L.applySmooth u f s y =
        iteratedDeriv 2 (f s) y + (2 * ε * u s y) * deriv (f s) y +
          (1 / 6 : 𝕜) * ((6 * ε ^ 2 + β) * u s y ^ 2 + α * u s y +
            (6 * ε + r) * deriv (u s) y) * f s y := by
    intro f s y
    simp only [L, gardnerLaxL_def, DiffOp.applySmooth_add, DiffOp.applySmooth_dxPow,
      DiffOp.applySmooth_term, DiffOp.applySmooth_ofPoly, map_add, map_mul, map_pow, jetEval_C,
      jetEval_X, hq6, iteratedDeriv_zero, iteratedDeriv_one]
  have hu0 := hasDerivAt_iteratedDeriv_t_smooth hu 0 t x
  have hu1 := hasDerivAt_iteratedDeriv_t_smooth hu 1 t x
  have hψ0 := hasDerivAt_iteratedDeriv_t_smooth hψ 0 t x
  have hψ1 := hasDerivAt_iteratedDeriv_t_smooth hψ 1 t x
  have hψ2 := hasDerivAt_iteratedDeriv_t_smooth hψ 2 t x
  simp only [iteratedDeriv_zero, iteratedDeriv_one] at hu0 hu1 hψ0 hψ1
  have hdtL : HasDerivAt (fun s ↦ L.applySmooth u ψ s x)
      (L.applySmooth u (fun s y ↦ deriv (fun τ ↦ ψ τ y) s) t x +
        (2 * ε * deriv (fun τ ↦ u τ x) t) * deriv (ψ t) x +
        (1 / 6 : 𝕜) * ((2 * (6 * ε ^ 2 + β) * u t x + α) * deriv (fun τ ↦ u τ x) t +
          (6 * ε + r) * deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) * ψ t x) t := by
    have hfun : (fun s ↦ L.applySmooth u ψ s x) = fun s ↦
        iteratedDeriv 2 (ψ s) x + (2 * ε * u s x) * deriv (ψ s) x +
          (1 / 6 : 𝕜) * ((6 * ε ^ 2 + β) * u s x ^ 2 + α * u s x +
            (6 * ε + r) * deriv (u s) x) * ψ s x := funext fun s ↦ hL_eval ψ s x
    rw [hfun]
    have ht1 : HasDerivAt (fun s ↦ (2 * ε * u s x) * deriv (ψ s) x)
        ((2 * ε * deriv (fun τ ↦ u τ x) t) * deriv (ψ t) x +
          (2 * ε * u t x) * deriv (fun y ↦ deriv (fun τ ↦ ψ τ y) t) x) t :=
      (hu0.const_mul (2 * ε)).mul hψ1
    have ha0 : HasDerivAt
        (fun s ↦ (1 / 6 : 𝕜) * ((6 * ε ^ 2 + β) * u s x ^ 2 + α * u s x +
          (6 * ε + r) * deriv (u s) x))
        ((1 / 6 : 𝕜) * ((6 * ε ^ 2 + β) * (2 * u t x ^ (2 - 1) * deriv (fun τ ↦ u τ x) t) +
          α * deriv (fun τ ↦ u τ x) t +
          (6 * ε + r) * deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x)) t :=
      ((((hu0.pow 2).const_mul (6 * ε ^ 2 + β)).add (hu0.const_mul α)).add
        (hu1.const_mul (6 * ε + r))).const_mul (1 / 6 : 𝕜)
    have ht0 := ha0.mul hψ0
    convert (hψ2.add ht1).add ht0 using 1
    rw [hL_eval (fun s y ↦ deriv (fun τ ↦ ψ τ y) s) t x]
    ring
  -- Step 2: Analytic commutator [L, M] ψ = (-evoDeriv (gardnerF α β) L) ψ.
  have hcomm : L.applySmooth u (fun s y ↦ M.applySmooth u ψ s y) t x -
      M.applySmooth u (fun s y ↦ L.applySmooth u ψ s y) t x =
      -((DiffOp.evoDeriv (gardnerF α β) L).applySmooth u ψ t x) := by
    rw [← DiffOp.applySmooth_commutator hspatial_u hspatial_ψ L M x]
    have hlax : DiffOp.commutator L M = -DiffOp.evoDeriv (gardnerF α β) L := by
      have h0 : laxResidual (gardnerF α β) L M = 0 := isLaxPair_iff.mp (isLaxPair_gardnerLax hr)
      rw [laxResidual_def] at h0
      exact eq_neg_of_add_eq_zero_right h0
    rw [hlax, DiffOp.applySmooth_neg]
  have hevo_eval : (DiffOp.evoDeriv (gardnerF α β) L).applySmooth u ψ t x =
      2 * ε * jetEval u t x (gardnerF α β) * deriv (ψ t) x +
        (1 / 6 : 𝕜) * ((2 * (6 * ε ^ 2 + β) * u t x + α) * jetEval u t x (gardnerF α β) +
          (6 * ε + r) * jetEval u t x (natShiftDerivation 𝕜 (gardnerF α β))) * ψ t x := by
    have hcoeff : DiffOp.evoDeriv (gardnerF α β) L =
        DiffOp.ofPoly (C (algebraMap ℚ 𝕜 (1 / 6)) *
          (C (6 * ε + r) * natShiftDerivation 𝕜 (gardnerF α β) +
            (C α + C (2 * (6 * ε ^ 2 + β)) * X 0) * gardnerF α β)) +
          DiffOp.term 1 (C (2 * ε) * gardnerF α β) := by
      have hoff := laxResidual_gardnerLax_offShell (α := α) (ε := ε) hr (2 * gardnerF α β)
      have hlax : laxResidual (gardnerF α β) L M = 0 := isLaxPair_iff.mp (isLaxPair_gardnerLax hr)
      have hsub : laxResidual (2 * gardnerF α β) L M - laxResidual (gardnerF α β) L M =
          DiffOp.evoDeriv (2 * gardnerF α β - gardnerF α β) L := by
        rw [laxResidual_def, laxResidual_def, evoDeriv_sub]; abel
      rw [hlax, sub_zero, show 2 * gardnerF α β - gardnerF α β = gardnerF α β by ring] at hsub
      rw [← hsub, hoff, show 2 * gardnerF α β - gardnerF α β = gardnerF α β by ring]
    rw [congr_arg (fun P : DiffOp 𝕜 ↦ P.applySmooth u ψ t x) hcoeff]
    simp only [DiffOp.applySmooth_add, DiffOp.applySmooth_ofPoly, DiffOp.applySmooth_term,
      map_add, map_mul, jetEval_C, jetEval_X, hq6, iteratedDeriv_zero, iteratedDeriv_one]
    ring
  -- Step 3: Relate ∂_x(gardnerResidual) to ∂_x(u_t) - jetEval(D_x F).
  have hres_eq : ∀ y : ℝ, gardnerResidual α β u t y =
      deriv (fun τ ↦ u τ y) t - jetEval u t y (gardnerF α β) := by
    intro y
    rw [gardnerResidual_def, jetEval_gardnerF]
    ring
  have hd_ut : HasDerivAt (fun y ↦ deriv (fun τ ↦ u τ y) t)
      (deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x) x := by
    have hcd : ContDiff ℝ ⊤ (fun y ↦ deriv (fun τ ↦ u τ y) t) := by
      have hfun : (fun y ↦ deriv (fun τ ↦ u τ y) t) =
          fun y ↦ fderiv ℝ (Function.uncurry u) (t, y) (1, 0) := by
        funext y
        have hf := (hu.differentiable (by norm_num) (t, y)).hasFDerivAt
        have hg : HasDerivAt (fun τ : ℝ ↦ (τ, y)) (1, 0) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
        exact (hf.comp_hasDerivAt t hg).deriv
      rw [hfun]
      exact ((hu.fderiv_right (m := ⊤) (by norm_num)).comp
        (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    exact (hcd.differentiable (by norm_num) x).hasDerivAt
  have hd_F : HasDerivAt (fun y ↦ jetEval u t y (gardnerF α β))
      (jetEval u t x (natShiftDerivation 𝕜 (gardnerF α β))) x :=
    hasDerivAt_jetEval_x hspatial_u (gardnerF α β) x
  have hd_res : deriv (gardnerResidual α β u t) x =
      deriv (fun y ↦ deriv (fun τ ↦ u τ y) t) x -
        jetEval u t x (natShiftDerivation 𝕜 (gardnerF α β)) := by
    have hfun : gardnerResidual α β u t = fun y ↦
        deriv (fun τ ↦ u τ y) t - jetEval u t y (gardnerF α β) := funext hres_eq
    rw [hfun]
    exact (hd_ut.sub hd_F).deriv
  rw [hdtL.deriv, hcomm, hevo_eval, hd_res, hres_eq x]
  ring

/-- Compatibility corollary: if $u, \psi$ are jointly smooth and satisfy
$\mathcal{L}\psi = \lambda\psi$ and $\psi_t = \mathcal{M}\psi$, then the off-shell
Gardner-residual expression vanishes identically. -/
theorem gardnerLax_analytic_compatibility_of_eigen
    {u ψ : ℝ → ℝ → 𝕜} (hu : ContDiff ℝ ⊤ (Function.uncurry u))
    (hψ : ContDiff ℝ ⊤ (Function.uncurry ψ))
    {α β ε r lam : 𝕜} (hr : r ^ 2 = -6 * β)
    (hL : ∀ s y, (gardnerLaxL α β ε r).applySmooth u ψ s y = lam * ψ s y)
    (hM : ∀ s y, deriv (fun τ ↦ ψ τ y) s = (gardnerLaxM α β ε r).applySmooth u ψ s y)
    (t x : ℝ) :
    (1 / 6 : 𝕜) *
        ((6 * ε + r) * deriv (gardnerResidual α β u t) x +
          (α + 2 * (6 * ε ^ 2 + β) * u t x) * gardnerResidual α β u t x) * ψ t x +
      2 * ε * gardnerResidual α β u t x * deriv (ψ t) x = 0 := by
  rw [← gardnerLax_analytic_offShell hu hψ hr t x]
  have hψ_t : DifferentiableAt ℝ (fun τ ↦ ψ τ x) t :=
    (hψ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) t
  have hdt : deriv (fun s ↦ (gardnerLaxL α β ε r).applySmooth u ψ s x) t =
      lam * deriv (fun τ ↦ ψ τ x) t := by
    have hfun : (fun s ↦ (gardnerLaxL α β ε r).applySmooth u ψ s x) = fun s ↦ lam * ψ s x :=
      funext fun s ↦ hL s x
    rw [hfun]
    exact (hψ_t.hasDerivAt.const_mul lam).deriv
  have hL_M : (gardnerLaxL α β ε r).applySmooth u (fun s y ↦ deriv (fun τ ↦ ψ τ y) s) t x =
      (gardnerLaxL α β ε r).applySmooth u
        (fun s y ↦ (gardnerLaxM α β ε r).applySmooth u ψ s y) t x := by
    congr 1; funext s y; exact hM s y
  have hM_L : (gardnerLaxM α β ε r).applySmooth u
      (fun s y ↦ (gardnerLaxL α β ε r).applySmooth u ψ s y) t x =
      lam * deriv (fun τ ↦ ψ τ x) t := by
    rw [hM t x, ← applySmooth_const_mul (gardnerLaxM α β ε r) u ψ lam t x]
    congr 1; funext s y; exact hL s y
  rw [hdt, hL_M, hM_L]
  ring

end AnalyticOffShell

end OneParamGardnerLax

/-! ### 4. Three-parameter solution family and simplification (Section 8) -/

section ThreeParamLaxFamily

/-- The 3-parameter Gardner Lax operator $\mathcal{L}$ over a field (with $c_1 \ne 0$, arbitrary
$c_4$, and $r^2 = -6\beta$). -/
noncomputable def gardnerLaxL3Param {K : Type*} [Field K]
    (α β c₁ c₄ r : K) : DiffOp K :=
  candidateLaxL α c₁ ((6 * c₄ - 1) / (3 * c₁)) ((3 * c₁ ^ 2 + 2 * β) / 12) c₄ ((3 * c₁ + r) / 6)

/-- The 3-parameter Gardner Lax operator $\mathcal{M}$ over a field (with $c_1 \ne 0$, arbitrary
$c_4, c_8$, and $r^2 = -6\beta$). -/
noncomputable def gardnerLaxM3Param {K : Type*} [Field K]
    (α β c₁ c₄ c₈ r : K) : DiffOp K :=
  candidateLaxM α (-4) (-6 * c₁) c₈ (-(3 * c₁ ^ 2 + β)) (c₁ * c₈ - 1)
    ((1 - 6 * c₄) * (1 - 6 * c₄ - c₁ * c₈) / (3 * c₁ ^ 2)) (-(6 * c₁ + r))
    (-c₁ * (3 * c₁ ^ 2 + 2 * β) / 6)
    (-(3 * c₁ ^ 2 + 2 * β * (1 - 6 * c₄) - c₁ * c₈ * (3 * c₁ ^ 2 + 2 * β)) / (12 * c₁))
    (c₄ * (c₁ * c₈ + 6 * c₄ - 1) / c₁)
    (-(6 * c₁ ^ 2 + 2 * β + c₁ * r) / 2)
    ((3 * c₁ * (c₁ * c₈ - 1) + (c₁ * c₈ + 6 * c₄ - 1) * r) / (6 * c₁))
    (-(3 * c₁ + r) / 2)

/-- **Full 3-parameter Lax pair family theorem**: for any $c_1 \ne 0$, arbitrary $c_4, c_8$,
and $r^2 = -6\beta$, the 3-parameter operators satisfy the formal Gardner Lax equation. -/
theorem isLaxPair_gardnerLax3Param {K : Type*} [Field K] [CharZero K]
    {α β c₁ c₄ c₈ r : K} (hc₁ : c₁ ≠ 0) (hr : r ^ 2 = -6 * β) :
    IsLaxPair (gardnerF α β) (gardnerLaxL3Param α β c₁ c₄ r)
      (gardnerLaxM3Param α β c₁ c₄ c₈ r) := by
  rw [isLaxPair_iff, gardnerLaxL3Param, gardnerLaxM3Param]
  have ⟨h0, h1, h2, h3, hge⟩ := coeff_laxResidual_candidateLax α β c₁ ((6 * c₄ - 1) / (3 * c₁))
    ((3 * c₁ ^ 2 + 2 * β) / 12) c₄ ((3 * c₁ + r) / 6) (-4) (-6 * c₁) c₈ (-(3 * c₁ ^ 2 + β))
    (c₁ * c₈ - 1) ((1 - 6 * c₄) * (1 - 6 * c₄ - c₁ * c₈) / (3 * c₁ ^ 2)) (-(6 * c₁ + r))
    (-c₁ * (3 * c₁ ^ 2 + 2 * β) / 6)
    (-(3 * c₁ ^ 2 + 2 * β * (1 - 6 * c₄) - c₁ * c₈ * (3 * c₁ ^ 2 + 2 * β)) / (12 * c₁))
    (c₄ * (c₁ * c₈ + 6 * c₄ - 1) / c₁) (-(6 * c₁ ^ 2 + 2 * β + c₁ * r) / 2)
    ((3 * c₁ * (c₁ * c₈ - 1) + (c₁ * c₈ + 6 * c₄ - 1) * r) / (6 * c₁)) (-(3 * c₁ + r) / 2)
  have hlist0 : ∀ l : List (Jet5 × K), (∀ p ∈ l, p.2 = 0) → evalJet5List l = 0 := by
    intro l hl; induction l with
    | nil => rfl
    | cons p tl ih =>
      simp only [evalJet5List, List.map_cons, List.sum_cons] at ih ⊢
      rw [hl p (by simp), map_zero, zero_add, ih fun q hq ↦ hl q (by simp [hq])]
  refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
  rcases k with _ | _ | _ | _ | k
  · rw [h0, DiffOp.coeff_zero]; apply hlist0; intro p hp
    simp only [laxResList0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> field_simp [hc₁]
    case zero.inr.inr.inr.inr.inr.inr.inr.inr.inl => linear_combination 24 * hr
    all_goals ring
  · rw [h1, DiffOp.coeff_zero]; apply hlist0; intro p hp
    simp only [laxResList1, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only <;> field_simp [hc₁] <;> ring
  · rw [h2, DiffOp.coeff_zero]; apply hlist0; intro p hp
    simp only [laxResList2, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;>
      dsimp only <;> field_simp [hc₁] <;> ring
  · rw [h3, DiffOp.coeff_zero, show (2 * (-6 * c₁) - 3 * c₁ * -4 : K) = 0 by ring,
      map_zero, zero_mul]
  · rw [hge (k + 4) (by omega), DiffOp.coeff_zero]

/-- Specializing the 3-parameter Lax family at $c_4 = \frac{1}{6}$ and $c_8 = 0$ clears all
$c_1$-denominators and recovers `gardnerLaxLFinal` and `gardnerLaxMFinal` (and hence
`gardnerLaxL` and `gardnerLaxM` at $\varepsilon = c_1 / 2$). -/
theorem gardnerLax3Param_spec_simp {K : Type*} [Field K] [CharZero K]
    {α β c₁ r : K} (hc₁ : c₁ ≠ 0) :
    gardnerLaxL3Param α β c₁ (1 / 6) r = gardnerLaxLFinal α β c₁ r ∧
      gardnerLaxM3Param α β c₁ (1 / 6) 0 r = gardnerLaxMFinal α β c₁ r ∧
      gardnerLaxL3Param α β c₁ (1 / 6) r = gardnerLaxL α β (c₁ / 2) r ∧
      gardnerLaxM3Param α β c₁ (1 / 6) 0 r = gardnerLaxM α β (c₁ / 2) r := by
  have hq : ∀ (a b : ℚ), algebraMap ℚ K (a / b) = algebraMap ℚ K a / algebraMap ℚ K b :=
    fun a b ↦ map_div₀ _ a b
  have hL : gardnerLaxL3Param α β c₁ (1 / 6) r = gardnerLaxLFinal α β c₁ r := by
    refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    have e2 : (6 * (1 / 6 : K) - 1) / (3 * c₁) = 0 := by field_simp [hc₁]; ring
    have hd1 : ((3 * c₁ ^ 2 + 2 * β) / 12 : K) =
        (1 / 6 : K) * ((1 / 2 : K) * (3 * c₁ ^ 2 + 2 * β)) := by ring
    have hd2 : ((3 * c₁ + r) / 6 : K) = (1 / 6 : K) * (3 * c₁ + r) := by ring
    simp only [gardnerLaxL3Param, candidateLaxL_def, gardnerLaxLFinal, DiffOp.coeff_add,
      DiffOp.coeff_dxPow, DiffOp.coeff_term, DiffOp.coeff_ofPoly, e2, hd1, hd2, mul_zero,
      map_zero, add_zero, hq, map_one, map_ofNat, map_mul, Finsupp.single_apply]
    split_ifs <;> try omega
    all_goals ring
  have hM : gardnerLaxM3Param α β c₁ (1 / 6) 0 r = gardnerLaxMFinal α β c₁ r := by
    refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    have e11 : (1 - 6 * (1 / 6 : K)) * (1 - 6 * (1 / 6 : K) - c₁ * 0) / (3 * c₁ ^ 2) = 0 := by
      field_simp [hc₁]; ring
    have e13 : -c₁ * (3 * c₁ ^ 2 + 2 * β) / 6 = -((1 / 6 : K) * c₁ * (3 * c₁ ^ 2 + 2 * β)) := by
      ring
    have e14 : -(3 * c₁ ^ 2 + 2 * β * (1 - 6 * (1 / 6 : K)) - c₁ * 0 * (3 * c₁ ^ 2 + 2 * β)) /
        (12 * c₁) = -((1 / 4 : K) * c₁) := by field_simp [hc₁]; ring
    have e15 : (1 / 6 : K) * (c₁ * 0 + 6 * (1 / 6 : K) - 1) / c₁ = 0 := by
      field_simp [hc₁]; ring
    have e16 : -(6 * c₁ ^ 2 + 2 * β + c₁ * r) / 2 =
        -((1 / 2 : K) * (6 * c₁ ^ 2 + 2 * β + c₁ * r)) := by ring
    have e17 : (3 * c₁ * (c₁ * 0 - 1) + (c₁ * 0 + 6 * (1 / 6 : K) - 1) * r) / (6 * c₁) =
        -(1 / 2 : K) := by field_simp [hc₁]; ring
    have e18 : -(3 * c₁ + r) / 2 = -((1 / 2 : K) * (3 * c₁ + r)) := by ring
    simp only [gardnerLaxM3Param, candidateLaxM_def, gardnerLaxMFinal, DiffOp.coeff_add,
      DiffOp.coeff_term, DiffOp.coeff_ofPoly, Finsupp.single_apply]
    rw [e11, e13, e14, e15, e16, e17, e18]
    simp only [mul_zero, zero_sub, map_zero, add_zero, hq, map_one, map_ofNat,
      map_neg, map_mul]
    split_ifs <;> try omega
    all_goals ring
  have ⟨hLF, hMF⟩ := gardnerLaxFinal_two_mul α β (c₁ / 2) r
  have h2c : 2 * (c₁ / 2) = c₁ := by ring
  rw [h2c] at hLF hMF
  exact ⟨hL, hM, hL.trans hLF, hM.trans hMF⟩

end ThreeParamLaxFamily

/-! ### 5. Specializations to KdV (Section 11) and mKdV (Section 12) -/

section KdVAndMKdVLaxPairs

/-- The classical KdV Lax operator $\mathcal{L} = D_x^2 + \frac{1}{6}\alpha u\,\mathrm{I}$. -/
noncomputable def kdvLaxL {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) : DiffOp R :=
  DiffOp.dxPow 2 + DiffOp.ofPoly (C (algebraMap ℚ R (1 / 6) * α) * X 0)

/-- The classical KdV Lax operator $\mathcal{M} = -4 D_x^3 - \alpha u D_x -
\frac{1}{2}\alpha u_x\,\mathrm{I}$. -/
noncomputable def kdvLaxM {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) : DiffOp R :=
  DiffOp.term 3 (C (-4)) + DiffOp.term 1 (-(C α * X 0)) +
    DiffOp.ofPoly (-(C (algebraMap ℚ R (1 / 2) * α) * X 1))

/-- Setting $\beta = \varepsilon = r = 0$ in `gardnerLaxL`/`gardnerLaxM` recovers the KdV Lax
pair. -/
theorem gardnerLax_kdv_spec {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) :
    gardnerLaxL α 0 0 0 = kdvLaxL α ∧ gardnerLaxM α 0 0 0 = kdvLaxM α := by
  constructor
  · refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp only [gardnerLaxL_def, kdvLaxL, DiffOp.coeff_add, DiffOp.coeff_dxPow, DiffOp.coeff_term,
      DiffOp.coeff_ofPoly, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, map_zero, zero_mul,
      zero_add, map_mul, Finsupp.single_apply]
    split_ifs <;> try omega
    all_goals ring
  · refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp only [gardnerLaxM_def, kdvLaxM, DiffOp.coeff_add, DiffOp.coeff_term, DiffOp.coeff_ofPoly,
      mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add, map_zero, zero_mul,
      Finsupp.single_apply]
    split_ifs <;> try omega
    all_goals ring

/-- Verification of the KdV Lax pair for the KdV equation ($\beta = 0$). -/
theorem isLaxPair_kdvLax {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) :
    IsLaxPair (gardnerF α 0) (kdvLaxL α) (kdvLaxM α) := by
  have ⟨hL, hM⟩ := gardnerLax_kdv_spec α
  rw [← hL, ← hM]
  exact isLaxPair_gardnerLax (by simp : (0 : R) ^ 2 = -6 * 0)

/-- One-parameter mKdV Lax operator $\mathcal{L}$. -/
noncomputable def mkdvLaxL {R : Type*} [CommRing R] [Algebra ℚ R] (β ε r : R) : DiffOp R :=
  DiffOp.dxPow 2 + DiffOp.term 1 (C (2 * ε) * X 0) +
    DiffOp.ofPoly (C (algebraMap ℚ R (1 / 6)) *
      (C (6 * ε ^ 2 + β) * X 0 ^ 2 + C (6 * ε + r) * X 1))

/-- One-parameter mKdV Lax operator $\mathcal{M}$. -/
noncomputable def mkdvLaxM {R : Type*} [CommRing R] [Algebra ℚ R] (β ε r : R) : DiffOp R :=
  DiffOp.term 3 (C (-4)) + DiffOp.term 2 (C (-12 * ε) * X 0) +
    DiffOp.term 1 (-(C (12 * ε ^ 2 + β) * X 0 ^ 2 + C (12 * ε + r) * X 1)) +
    DiffOp.ofPoly (-(C (algebraMap ℚ R (1 / 3) * ε * (12 * ε ^ 2 + 2 * β)) * X 0 ^ 3 +
      C (12 * ε ^ 2 + β + ε * r) * X 0 * X 1 +
      C (algebraMap ℚ R (1 / 2) * (6 * ε + r)) * X 2))

/-- Setting $\alpha = 0$ in `gardnerLaxL`/`gardnerLaxM` recovers the one-parameter mKdV Lax
pair. -/
theorem gardnerLax_mkdv_spec {R : Type*} [CommRing R] [Algebra ℚ R] (β ε r : R) :
    gardnerLaxL 0 β ε r = mkdvLaxL β ε r ∧ gardnerLaxM 0 β ε r = mkdvLaxM β ε r := by
  constructor
  · refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp only [gardnerLaxL_def, mkdvLaxL, DiffOp.coeff_add, DiffOp.coeff_dxPow, DiffOp.coeff_term,
      DiffOp.coeff_ofPoly, map_zero, zero_mul, add_zero]
  · refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp only [gardnerLaxM_def, mkdvLaxM, DiffOp.coeff_add, DiffOp.coeff_term, DiffOp.coeff_ofPoly,
      mul_zero, zero_mul, map_zero, add_zero]

/-- Verification of the one-parameter mKdV Lax pair for the mKdV equation ($\alpha = 0$). -/
theorem isLaxPair_mkdvLax {R : Type*} [CommRing R] [Algebra ℚ R] {β ε r : R}
    (hr : r ^ 2 = -6 * β) :
    IsLaxPair (gardnerF 0 β) (mkdvLaxL β ε r) (mkdvLaxM β ε r) := by
  have ⟨hL, hM⟩ := gardnerLax_mkdv_spec β ε r
  rw [← hL, ← hM]
  exact isLaxPair_gardnerLax hr

/-- Wadati's mKdV Lax operator $\mathcal{L} = D_x^2 + \frac{1}{6}(\beta u^2 + r u_x)\,\mathrm{I}$.
-/
noncomputable def wadatiMKdVLaxL {R : Type*} [CommRing R] [Algebra ℚ R] (β r : R) : DiffOp R :=
  DiffOp.dxPow 2 + DiffOp.ofPoly (C (algebraMap ℚ R (1 / 6)) * (C β * X 0 ^ 2 + C r * X 1))

/-- Wadati's mKdV Lax operator $\mathcal{M} = -4 D_x^3 - (\beta u^2 + r u_x) D_x -
(\beta u u_x + \frac{1}{2} r u_{xx})\,\mathrm{I}$. -/
noncomputable def wadatiMKdVLaxM {R : Type*} [CommRing R] [Algebra ℚ R] (β r : R) : DiffOp R :=
  DiffOp.term 3 (C (-4)) + DiffOp.term 1 (-(C β * X 0 ^ 2 + C r * X 1)) +
    DiffOp.ofPoly (-(C β * X 0 * X 1 + C (algebraMap ℚ R (1 / 2) * r) * X 2))

/-- Setting $\varepsilon = 0$ in `mkdvLaxL`/`mkdvLaxM` recovers Wadati's mKdV Lax pair. -/
theorem mkdvLax_zero_spec {R : Type*} [CommRing R] [Algebra ℚ R] (β r : R) :
    mkdvLaxL β 0 r = wadatiMKdVLaxL β r ∧ mkdvLaxM β 0 r = wadatiMKdVLaxM β r := by
  constructor
  · refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp only [mkdvLaxL, wadatiMKdVLaxL, DiffOp.coeff_add, DiffOp.coeff_dxPow, DiffOp.coeff_term,
      DiffOp.coeff_ofPoly, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, map_zero, zero_mul,
      Finsupp.single_apply]
    split_ifs <;> try omega
    all_goals ring
  · refine DiffOp.ext (Finsupp.ext fun k ↦ ?_)
    simp only [mkdvLaxM, wadatiMKdVLaxM, DiffOp.coeff_add, DiffOp.coeff_term, DiffOp.coeff_ofPoly,
      mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero, map_zero,
      Finsupp.single_apply]
    split_ifs <;> try omega
    all_goals ring

/-- Verification of Wadati's mKdV Lax pair for the mKdV equation ($\alpha = 0$). -/
theorem isLaxPair_wadatiMKdVLax {R : Type*} [CommRing R] [Algebra ℚ R] {β r : R}
    (hr : r ^ 2 = -6 * β) :
    IsLaxPair (gardnerF 0 β) (wadatiMKdVLaxL β r) (wadatiMKdVLaxM β r) := by
  have ⟨hL, hM⟩ := mkdvLax_zero_spec β r
  rw [← hL, ← hM]
  exact isLaxPair_mkdvLax hr

end KdVAndMKdVLaxPairs

section NonVacuityWitness

private noncomputable def sechReal (θ : ℝ) : ℝ := (Real.cosh θ)⁻¹

private lemma contDiff_sechReal : ContDiff ℝ ⊤ sechReal :=
  Real.contDiff_cosh.inv fun θ ↦ (Real.cosh_pos θ).ne'

private lemma hasDerivAt_sechReal (θ : ℝ) :
    HasDerivAt sechReal (-Real.sinh θ * sechReal θ ^ 2) θ := by
  have h := (Real.hasDerivAt_cosh θ).inv (Real.cosh_pos θ).ne'
  rw [div_eq_mul_inv, ← inv_pow] at h
  exact h

private lemma deriv_sechReal_sq (θ : ℝ) :
    deriv sechReal θ ^ 2 = sechReal θ ^ 2 - sechReal θ ^ 4 := by
  rw [(hasDerivAt_sechReal θ).deriv]
  have hcs : Real.cosh θ * sechReal θ = 1 := mul_inv_cancel₀ (Real.cosh_pos θ).ne'
  have hsq : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  linear_combination (sechReal θ ^ 2 * (Real.cosh θ * sechReal θ + 1)) * hcs - sechReal θ ^ 4 * hsq

private lemma iteratedDeriv_two_sechReal (θ : ℝ) :
    iteratedDeriv 2 sechReal θ = sechReal θ - 2 * sechReal θ ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv sechReal = fun y ↦ -Real.sinh y * sechReal y ^ 2 from
      funext fun y ↦ (hasDerivAt_sechReal y).deriv]
  have hd : HasDerivAt (fun y ↦ -Real.sinh y * sechReal y ^ 2) _ θ :=
    (Real.hasDerivAt_sinh θ).neg.mul ((hasDerivAt_sechReal θ).pow 2)
  have hcs : Real.cosh θ * sechReal θ = 1 := mul_inv_cancel₀ (Real.cosh_pos θ).ne'
  have hsq : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  rw [hd.deriv]; simp only [Nat.add_one_sub_one, pow_one, Pi.neg_apply]
  linear_combination
    (sechReal θ * (2 * (Real.cosh θ * sechReal θ) + 1)) * hcs - (2 * sechReal θ ^ 3) * hsq

private lemma iteratedDeriv_three_sechReal (θ : ℝ) :
    iteratedDeriv 3 sechReal θ = (1 - 6 * sechReal θ ^ 2) * deriv sechReal θ := by
  rw [iteratedDeriv_succ, funext iteratedDeriv_two_sechReal]
  have hs : HasDerivAt sechReal (deriv sechReal θ) θ :=
    (contDiff_sechReal.differentiable (by norm_num) θ).hasDerivAt
  have hd : HasDerivAt (fun y ↦ sechReal y - 2 * sechReal y ^ 3) _ θ :=
    hs.sub ((hs.pow 3).const_mul 2)
  rw [hd.deriv]; simp only [Nat.add_one_sub_one]; ring

private lemma deriv_traveling_t {q : ℝ → ℝ} (hq : ContDiff ℝ ⊤ q) (s y : ℝ) :
    deriv (fun τ ↦ q (y - 4 * τ)) s = -4 * deriv q (y - 4 * s) := by
  have hq' : HasDerivAt q (deriv q (y - 4 * s)) (y - 4 * s) :=
    (hq.differentiable (by norm_num) (y - 4 * s)).hasDerivAt
  have hl : HasDerivAt (fun τ ↦ y - 4 * τ) (0 - 4 * 1) s :=
    (hasDerivAt_const s y).sub ((hasDerivAt_id s).const_mul 4)
  rw [zero_sub, mul_one] at hl
  rw [show deriv (fun τ ↦ q (y - 4 * τ)) s = deriv (q ∘ fun τ ↦ y - 4 * τ) s from rfl,
    (hq'.comp s hl).deriv, mul_comm]

private lemma iteratedDeriv_traveling_x (q : ℝ → ℝ) (k : ℕ) (t x : ℝ) :
    iteratedDeriv k (fun z ↦ q (z - 4 * t)) x = iteratedDeriv k q (x - 4 * t) := by
  have h1 : (fun z ↦ q (z - 4 * t)) = fun z ↦ q (-4 * t + z) :=
    funext fun z ↦ by ring_nf
  rw [h1, congr_fun (iteratedDeriv_comp_const_add (n := k) (f := q) (s := -4 * t)) x,
    show -4 * t + x = x - 4 * t by ring]

private lemma deriv_traveling_x (q : ℝ → ℝ) (t x : ℝ) :
    deriv (fun z ↦ q (z - 4 * t)) x = deriv q (x - 4 * t) := by
  simpa [iteratedDeriv_one] using iteratedDeriv_traveling_x q 1 t x

/-- Non-vacuity witness for `gardnerLax_analytic_compatibility_of_eigen` and
`laxResidual_applySmooth_eq_zero`: for $\alpha = 6, \beta = \varepsilon = r = 0$, the soliton
$u(t, x) = 2 / \cosh(x - 4 t)^2$ and eigenfunction $\psi(t, x) = 1 / \cosh(x - 4 t)$ satisfy
$\mathcal{L}\psi = 1 \cdot \psi$ and $\psi_t = \mathcal{M}\psi$ with $u(0, 0) = 2 \ne 0$,
$\psi(0, 0) = 1 \ne 0$. -/
theorem gardnerLax_kdv_soliton_witness :
    let u : ℝ → ℝ → ℝ := fun t x ↦ 2 / Real.cosh (x - 4 * t) ^ 2
    let ψ : ℝ → ℝ → ℝ := fun t x ↦ 1 / Real.cosh (x - 4 * t)
    ContDiff ℝ ⊤ (Function.uncurry u) ∧ ContDiff ℝ ⊤ (Function.uncurry ψ) ∧
      (∀ s y : ℝ, deriv (fun τ ↦ u τ y) s = jetEval u s y (gardnerF 6 0)) ∧
      (∀ s y : ℝ, (gardnerLaxL (6 : ℝ) 0 0 0).applySmooth u ψ s y = 1 * ψ s y) ∧
      (∀ s y : ℝ, deriv (fun τ ↦ ψ τ y) s = (gardnerLaxM (6 : ℝ) 0 0 0).applySmooth u ψ s y) ∧
      (∀ t x : ℝ,
        (1 / 6 : ℝ) *
            ((6 * 0 + 0) * deriv (gardnerResidual 6 0 u t) x +
              (6 + 2 * (6 * 0 ^ 2 + 0) * u t x) * gardnerResidual 6 0 u t x) * ψ t x +
          2 * 0 * gardnerResidual 6 0 u t x * deriv (ψ t) x = 0) ∧
      (∀ t x : ℝ,
        (laxResidual (gardnerF (6 : ℝ) 0) (gardnerLaxL 6 0 0 0)
          (gardnerLaxM 6 0 0 0)).applySmooth u ψ t x = 0) ∧
      u 0 0 = 2 ∧ u 0 0 ≠ 0 ∧ ψ 0 0 = 1 ∧ ψ 0 0 ≠ 0 := by
  intro u ψ
  let q : ℝ → ℝ := fun θ ↦ 2 * sechReal θ ^ 2
  have hq_cd : ContDiff ℝ ⊤ q := contDiff_const.mul (contDiff_sechReal.pow 2)
  have hu_eq : u = fun t x ↦ q (x - 4 * t) := by ext t x; simp [u, q, sechReal, div_eq_mul_inv]
  have hψ_eq : ψ = fun t x ↦ sechReal (x - 4 * t) := by ext t x; simp [ψ, sechReal]
  have hθ_cd : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2 - 4 * p.1) :=
    contDiff_snd.sub (contDiff_const.mul contDiff_fst)
  have hu : ContDiff ℝ ⊤ (Function.uncurry u) := hu_eq ▸ hq_cd.comp hθ_cd
  have hψ : ContDiff ℝ ⊤ (Function.uncurry ψ) := hψ_eq ▸ contDiff_sechReal.comp hθ_cd
  have hs_d : ∀ θ : ℝ, HasDerivAt sechReal (deriv sechReal θ) θ :=
    fun θ ↦ (contDiff_sechReal.differentiable (by norm_num) θ).hasDerivAt
  have hs_d2 : ∀ θ : ℝ, HasDerivAt (deriv sechReal) (iteratedDeriv 2 sechReal θ) θ := fun θ ↦ by
    have hd := (contDiff_sechReal.differentiable_iteratedDeriv 1 (by simp) θ).hasDerivAt
    rwa [← iteratedDeriv_succ, iteratedDeriv_one] at hd
  have hq1 : ∀ θ : ℝ, deriv q θ = 4 * sechReal θ * deriv sechReal θ := fun θ ↦ by
    have hd : HasDerivAt q _ θ := ((hs_d θ).pow 2).const_mul 2
    rw [hd.deriv]; simp only [Nat.add_one_sub_one, pow_one]; ring
  have hq2 : ∀ θ : ℝ, iteratedDeriv 2 q θ = 8 * sechReal θ ^ 2 - 12 * sechReal θ ^ 4 := fun θ ↦ by
    have hd : HasDerivAt (fun y ↦ 4 * sechReal y * deriv sechReal y) _ θ :=
      ((hs_d θ).const_mul 4).mul (hs_d2 θ)
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hq1, hd.deriv,
      show 4 * deriv sechReal θ * deriv sechReal θ + 4 * sechReal θ * iteratedDeriv 2 sechReal θ =
        4 * deriv sechReal θ ^ 2 + 4 * sechReal θ * iteratedDeriv 2 sechReal θ by ring,
      deriv_sechReal_sq, iteratedDeriv_two_sechReal]
    ring
  have hq3 : ∀ θ : ℝ,
      iteratedDeriv 3 q θ = (16 * sechReal θ - 48 * sechReal θ ^ 3) * deriv sechReal θ := fun θ ↦ by
    have hd : HasDerivAt (fun y ↦ 8 * sechReal y ^ 2 - 12 * sechReal y ^ 4) _ θ :=
      (((hs_d θ).pow 2).const_mul 8).sub (((hs_d θ).pow 4).const_mul 12)
    rw [iteratedDeriv_succ, funext hq2, hd.deriv]
    simp only [Nat.add_one_sub_one, pow_one]; ring
  have hevo : ∀ s y : ℝ, deriv (fun τ ↦ u τ y) s = jetEval u s y (gardnerF 6 0) := fun s y ↦ by
    rw [hu_eq, jetEval_gardnerF, deriv_traveling_t hq_cd s y, deriv_traveling_x q s y,
      iteratedDeriv_traveling_x q 3 s y, hq1, hq3]
    dsimp only [q]; ring
  have hL : ∀ s y : ℝ, (gardnerLaxL (6 : ℝ) 0 0 0).applySmooth u ψ s y = 1 * ψ s y := fun s y ↦ by
    rw [hu_eq, hψ_eq]
    simp only [gardnerLaxL_def, DiffOp.applySmooth_add, DiffOp.applySmooth_dxPow,
      DiffOp.applySmooth_term, DiffOp.applySmooth_ofPoly, map_add, map_mul, map_pow, jetEval_C,
      jetEval_X, show algebraMap ℚ ℝ (1 / 6) = 1 / 6 by norm_num,
      iteratedDeriv_zero, iteratedDeriv_one]
    rw [iteratedDeriv_traveling_x sechReal 2 s y, iteratedDeriv_two_sechReal]
    dsimp only [q]; ring
  have hM : ∀ s y : ℝ, deriv (fun τ ↦ ψ τ y) s =
      (gardnerLaxM (6 : ℝ) 0 0 0).applySmooth u ψ s y := fun s y ↦ by
    rw [hu_eq, hψ_eq, deriv_traveling_t contDiff_sechReal s y]
    simp only [gardnerLaxM_def, DiffOp.applySmooth_add, DiffOp.applySmooth_term,
      DiffOp.applySmooth_ofPoly, map_neg, map_add, map_mul, map_pow, jetEval_C, jetEval_X,
      show algebraMap ℚ ℝ (1 / 2) = 1 / 2 by norm_num, iteratedDeriv_zero, iteratedDeriv_one]
    rw [deriv_traveling_x sechReal s y, iteratedDeriv_traveling_x sechReal 3 s y,
      deriv_traveling_x q s y, iteratedDeriv_three_sechReal, hq1]
    dsimp only [q]; ring
  refine ⟨hu, hψ, hevo, hL, hM,
    fun t x ↦ gardnerLax_analytic_compatibility_of_eigen hu hψ
      (by norm_num : (0 : ℝ) ^ 2 = -6 * 0) hL hM t x,
    fun t x ↦ laxResidual_applySmooth_eq_zero hu hψ hevo hL hM t x,
    by norm_num [u], by norm_num [u], by norm_num [ψ], by norm_num [ψ]⟩

/-- Counterexample for the direct Lax compatibility sign discrepancy: at
$\alpha = 6, \beta = \varepsilon = r = 0$, $u(t, x) = t$, $\psi(t, x) = 1$, $(t, x) = (0, 0)$,
$-(\mathcal{L}_t + [\mathcal{L}, \mathcal{M}])\psi = -1$ whereas the printed RHS equals $+1$. -/
theorem errata_lax_directCompatibility_sign_counterexample :
    let u : ℝ → ℝ → ℝ := fun t _ ↦ t
    let ψ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let L := gardnerLaxL (6 : ℝ) 0 0 0
    let M := gardnerLaxM (6 : ℝ) 0 0 0
    (-((deriv (fun s ↦ L.applySmooth u ψ s 0) 0 -
        L.applySmooth u (fun s y ↦ deriv (fun τ ↦ ψ τ y) s) 0 0) +
      (L.applySmooth u (fun s y ↦ M.applySmooth u ψ s y) 0 0 -
        M.applySmooth u (fun s y ↦ L.applySmooth u ψ s y) 0 0)) = -1) ∧
    (1 / 6 : ℝ) * ((6 * 0 + 0) * deriv (gardnerResidual 6 0 u 0) 0 +
      (6 + 2 * (6 * 0 ^ 2 + 0) * u 0 0) * gardnerResidual 6 0 u 0 0) * ψ 0 0 +
      2 * 0 * gardnerResidual 6 0 u 0 0 * deriv (ψ 0) 0 = 1 := by
  intro u ψ L M
  have hoff := gardnerLax_analytic_offShell (u := u) (ψ := ψ) contDiff_fst contDiff_const
    (α := 6) (β := 0) (ε := 0) (r := 0) (by norm_num) 0 0
  rw [show (1 / 6 : ℝ) * ((6 * 0 + 0) * deriv (gardnerResidual 6 0 u 0) 0 +
      (6 + 2 * (6 * 0 ^ 2 + 0) * u 0 0) * gardnerResidual 6 0 u 0 0) * ψ 0 0 +
      2 * 0 * gardnerResidual 6 0 u 0 0 * deriv (ψ 0) 0 = 1 by
    simp [u, ψ, gardnerResidual_def]] at hoff ⊢
  exact ⟨by linarith, rfl⟩

end NonVacuityWitness

end Papers.arxiv_2408_07973
