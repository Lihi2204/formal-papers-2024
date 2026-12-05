module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Yehorchenko, "Eikonal 2.0: General
   Solutions for Modified Eikonal Equations", arXiv:2412.09636 (v1),
   https://arxiv.org/abs/2412.09636v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09636.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Parametric General Solution Families and Envelope Sufficiency

Defines the `k`-parameter (`0 ≤ k ≤ n`) and `n`-parameter implicit general solution formulas and
stationarity maps for `u_a u_a = F(u_t)`, establishes `k = n` and `k = 0` specializations, and
proves partial-derivative identities and envelope sufficiency theorems under standard Lean axioms.

## Main declarations

- `kParamNormSq`, `kParamFormula`, `kParamStationaryEq`, `kParamStationaryMap`,
  `nParamFormula`, `nParamStationaryEq`, `nParamStationaryMap`.
- `kParamFormula_self_eq_nParamFormula`, `kParamStationaryEq_self_eq_nParamStationaryEq`,
  `kParamFormula_zero_eq`, `isModifiedEikonalSolOn_kParam_zero_iff`.
- `coordinateDeriv_comp_kParamNormSq`, `coordinateDeriv_comp_sumSq`,
  `spaceDeriv_kParam_head_eq`, `spaceDeriv_kParam_tail_eq`, `timeDeriv_kParam_eq`,
  `isModifiedEikonalSolOn_of_kParam`, `spaceDeriv_nParam_eq`, `timeDeriv_nParam_eq`,
  `isModifiedEikonalSolOn_of_nParam`.

## Source correspondence

- `main.tex` (`arXiv:2412.09636v1`):
  - Section 2, `\label{gseik1-nn}` (lines 153–160) and `k`-parameter solutions (lines 168–178).

## Formalization Notes

- Section 2 (line 177): writes `Ψ(τ_d)` on `n` parameters; for `0 ≤ k ≤ n`, `Ψ` and `w_m` live
  on `SpaceCoord k`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_09636

open Filter Function Manifold Set Topology
open scoped ContDiff

/-! ### 1. Coordinate splitting, `k`-parameter and `n`-parameter definitions -/

section Definitions

private def tProj (n : ℕ) : Spacetime n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n)

private def xProj {n : ℕ} (a : Fin n) : Spacetime n →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n))

private def τProj {k : ℕ} (b : Fin k) : SpaceCoord k →L[ℝ] ℝ := EuclideanSpace.proj b

private lemma eucSymm_apply {k : ℕ} (f : Fin k → ℝ) (b : Fin k) :
    ((EuclideanSpace.equiv (Fin k) ℝ).symm f) b = f b := rfl

private lemma proj_single {k : ℕ} (b d : Fin k) :
    τProj d (EuclideanSpace.single b (1 : ℝ)) = if d = b then 1 else 0 := by
  change (EuclideanSpace.single b (1 : ℝ)) d = if d = b then 1 else 0
  rw [← spaceBasis_def, spaceBasis_apply, eq_comm]

private def finSplitEquiv {k n : ℕ} (hkn : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n where
  toFun := Sum.elim (Fin.castLE hkn) fun m ↦ ⟨k + m.1, by omega⟩
  invFun a := if h : a.1 < k then Sum.inl ⟨a.1, h⟩ else Sum.inr ⟨a.1 - k, by omega⟩
  left_inv x := by rcases x with b | m <;> simp [Fin.is_lt, show ¬ k + _ < k by omega]
  right_inv a := by
    by_cases h : a.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte, Sum.elim_inr]; exact Fin.ext (by dsimp; omega)

private lemma sum_fin_split {k n : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ) :
    ∑ a : Fin n, f a =
      (∑ b : Fin k, f (Fin.castLE hkn b)) + ∑ m : Fin (n - k), f ⟨k + m.1, by omega⟩ := by
  rw [← (finSplitEquiv hkn).sum_comp, Fintype.sum_sum_type]; rfl

private def clmSpacetime {n : ℕ} (c₀ : ℝ) (cVec : SpaceCoord n) : Spacetime n →L[ℝ] ℝ :=
  c₀ • tProj n + ∑ a : Fin n, cVec a • xProj a

private lemma clmSpacetime_apply {n : ℕ} (c₀ : ℝ) (cVec : SpaceCoord n) (v : Spacetime n) :
    clmSpacetime c₀ cVec v = c₀ * v.1 + ∑ a : Fin n, cVec a * v.2 a := by
  simp [clmSpacetime, tProj, xProj]

private lemma affine_partials {n : ℕ} (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ) (p : Spacetime n) :
    let u : Spacetime n → ℝ := fun q ↦ c₀ * q.1 + (∑ a : Fin n, cVec a * q.2 a) + c
    DifferentiableAt ℝ u p ∧ timeDeriv u p = c₀ ∧ (∀ a, spaceDeriv a u p = cVec a) ∧
      ContDiffOn ℝ 1 u Set.univ := by
  intro u
  have hu : u = fun q ↦ clmSpacetime c₀ cVec q + c := by ext q; simp [u, clmSpacetime_apply]
  have hfd : HasFDerivAt u (clmSpacetime c₀ cVec) p :=
    hu ▸ (clmSpacetime c₀ cVec).hasFDerivAt.add_const c
  refine ⟨hfd.differentiableAt, ?_, ?_,
    (hu ▸ (clmSpacetime c₀ cVec).contDiff.add contDiff_const).contDiffOn⟩
  · rw [timeDeriv_eq_fderiv hfd.differentiableAt, hfd.fderiv, clmSpacetime_apply]; simp
  · intro a; rw [spaceDeriv_eq_fderiv hfd.differentiableAt, hfd.fderiv, clmSpacetime_apply]
    simp [spaceBasis_apply]

/-- Affine spacetime solution criterion: `u(t, x) = c₀ t + cVec · x + c` solves `u_a u_a = F(u_t)`
on `Set.univ` iff `∑ a, (cVec a)^2 = F c₀`. -/
theorem isModifiedEikonalSolOn_affine_iff {n : ℕ} (F : ℝ → ℝ) (c₀ : ℝ)
    (cVec : SpaceCoord n) (c : ℝ) :
    IsModifiedEikonalSolOn F Set.univ
        (fun p : Spacetime n ↦ c₀ * p.1 + (∑ a : Fin n, cVec a * p.2 a) + c) ↔
      ∑ a : Fin n, (cVec a) ^ 2 = F c₀ := by
  rw [isModifiedEikonalSolOn_iff]
  have h0 := affine_partials c₀ cVec c (0, 0)
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨h0.2.2.2, fun p _ ↦ ?_⟩⟩
  · simpa [spaceGradNormSq_def, h0.2.1, h0.2.2.1] using h.2 (0, 0) trivial
  · have hp := affine_partials c₀ cVec c p; simpa [spaceGradNormSq_def, hp.2.1, hp.2.2.1] using h

/-- Squared spatial gradient norm `τ_d τ_d + w_m(τ) w_m(τ)` for the `k`-parameter
general solution (`0 ≤ k ≤ n`). -/
def kParamNormSq {k n : ℕ} (w : Fin (n - k) → SpaceCoord k → ℝ) (τ : SpaceCoord k) : ℝ :=
  (∑ d : Fin k, (τ d) ^ 2) + ∑ m : Fin (n - k), (w m τ) ^ 2

/-- Definitional unfolding of `kParamNormSq`. -/
theorem kParamNormSq_def {k n : ℕ} (w : Fin (n - k) → SpaceCoord k → ℝ) :
    kParamNormSq w = fun τ ↦ (∑ d : Fin k, (τ d) ^ 2) + ∑ m : Fin (n - k), (w m τ) ^ 2 := by
  rfl

/-- Coordinate evaluation of `kParamNormSq w τ`. -/
@[simp] theorem kParamNormSq_apply {k n : ℕ} (w : Fin (n - k) → SpaceCoord k → ℝ)
    (τ : SpaceCoord k) :
    kParamNormSq w τ = (∑ d : Fin k, (τ d) ^ 2) + ∑ m : Fin (n - k), (w m τ) ^ 2 := by rfl

/-- Generating formula `u = -x_b τ_b + t Φ(τ_d τ_d + w_m w_m) + w_m x_{k+m} + Ψ(τ)` for the
`k`-parameter general solution of `u_a u_a = F(u_t)` (`0 ≤ k ≤ n`). -/
def kParamFormula {k n : ℕ} (hkn : k ≤ n) (Φ : ℝ → ℝ) (w : Fin (n - k) → SpaceCoord k → ℝ)
    (Ψ : SpaceCoord k → ℝ) (p : Spacetime n) (τ : SpaceCoord k) : ℝ :=
  -(∑ b : Fin k, p.2 (Fin.castLE hkn b) * τ b) + p.1 * Φ (kParamNormSq w τ) +
    (∑ m : Fin (n - k), w m τ * p.2 ⟨k + m.1, by omega⟩) + Ψ τ

/-- Evaluation of `kParamFormula`. -/
@[simp] theorem kParamFormula_apply {k n : ℕ} (hkn : k ≤ n) (Φ : ℝ → ℝ)
    (w : Fin (n - k) → SpaceCoord k → ℝ) (Ψ : SpaceCoord k → ℝ) (p : Spacetime n)
    (τ : SpaceCoord k) :
    kParamFormula hkn Φ w Ψ p τ = -(∑ b : Fin k, p.2 (Fin.castLE hkn b) * τ b) +
      p.1 * Φ (kParamNormSq w τ) + (∑ m : Fin (n - k), w m τ * p.2 ⟨k + m.1, by omega⟩) + Ψ τ := by
  rfl

/-- `b`-th stationarity expression
`x_b - t ∂_{τ_b}[Φ(τ_d τ_d + w_m w_m)] - w_{m,τ_b} x_{k+m} - Ψ_{τ_b}(τ)` for `0 ≤ k ≤ n`. -/
def kParamStationaryEq {k n : ℕ} (hkn : k ≤ n) (Φ : ℝ → ℝ) (w : Fin (n - k) → SpaceCoord k → ℝ)
    (Ψ : SpaceCoord k → ℝ) (p : Spacetime n) (τ : SpaceCoord k) (b : Fin k) : ℝ :=
  p.2 (Fin.castLE hkn b) -
    p.1 * (2 * (τ b + ∑ m : Fin (n - k), w m τ * TauCeti.coordinateDeriv [b] (w m) τ) *
      deriv Φ (kParamNormSq w τ)) -
    (∑ m : Fin (n - k), TauCeti.coordinateDeriv [b] (w m) τ * p.2 ⟨k + m.1, by omega⟩) -
    TauCeti.coordinateDeriv [b] Ψ τ

/-- Evaluation of `kParamStationaryEq`. -/
@[simp] theorem kParamStationaryEq_apply {k n : ℕ} (hkn : k ≤ n) (Φ : ℝ → ℝ)
    (w : Fin (n - k) → SpaceCoord k → ℝ) (Ψ : SpaceCoord k → ℝ) (p : Spacetime n)
    (τ : SpaceCoord k) (b : Fin k) :
    kParamStationaryEq hkn Φ w Ψ p τ b = p.2 (Fin.castLE hkn b) -
      p.1 * (2 * (τ b + ∑ m : Fin (n - k), w m τ * TauCeti.coordinateDeriv [b] (w m) τ) *
        deriv Φ (kParamNormSq w τ)) -
      (∑ m : Fin (n - k), TauCeti.coordinateDeriv [b] (w m) τ * p.2 ⟨k + m.1, by omega⟩) -
      TauCeti.coordinateDeriv [b] Ψ τ := by rfl

/-- Vector-valued `k`-parameter stationarity map `Spacetime n × SpaceCoord k → SpaceCoord k`. -/
def kParamStationaryMap {k n : ℕ} (hkn : k ≤ n) (Φ : ℝ → ℝ) (w : Fin (n - k) → SpaceCoord k → ℝ)
    (Ψ : SpaceCoord k → ℝ) (q : Spacetime n × SpaceCoord k) : SpaceCoord k :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm (fun b ↦ kParamStationaryEq hkn Φ w Ψ q.1 q.2 b)

/-- Coordinate evaluation of `kParamStationaryMap`. -/
@[simp] theorem kParamStationaryMap_apply {k n : ℕ} (hkn : k ≤ n) (Φ : ℝ → ℝ)
    (w : Fin (n - k) → SpaceCoord k → ℝ) (Ψ : SpaceCoord k → ℝ) (q : Spacetime n × SpaceCoord k)
    (b : Fin k) :
    kParamStationaryMap hkn Φ w Ψ q b = kParamStationaryEq hkn Φ w Ψ q.1 q.2 b := by rfl

/-- Generating formula `u = -x_a τ_a + t Φ(τ_b τ_b) + Ψ(τ)` for the `n`-parameter implicit
general solution of `u_a u_a = F(u_t)`. -/
def nParamFormula {n : ℕ} (Φ : ℝ → ℝ) (Ψ : SpaceCoord n → ℝ) (p : Spacetime n)
    (τ : SpaceCoord n) : ℝ :=
  -(∑ a : Fin n, p.2 a * τ a) + p.1 * Φ (∑ b : Fin n, (τ b) ^ 2) + Ψ τ

/-- Evaluation of `nParamFormula`. -/
@[simp] theorem nParamFormula_apply {n : ℕ} (Φ : ℝ → ℝ) (Ψ : SpaceCoord n → ℝ)
    (p : Spacetime n) (τ : SpaceCoord n) :
    nParamFormula Φ Ψ p τ =
      -(∑ a : Fin n, p.2 a * τ a) + p.1 * Φ (∑ b : Fin n, (τ b) ^ 2) + Ψ τ := by rfl

/-- `a`-th stationarity expression `x_a - t ∂_{τ_a}[Φ(τ_b τ_b)] - Ψ_{τ_a}(τ)`. -/
def nParamStationaryEq {n : ℕ} (Φ : ℝ → ℝ) (Ψ : SpaceCoord n → ℝ) (p : Spacetime n)
    (τ : SpaceCoord n) (a : Fin n) : ℝ :=
  p.2 a - p.1 * (2 * τ a * deriv Φ (∑ b : Fin n, (τ b) ^ 2)) - TauCeti.coordinateDeriv [a] Ψ τ

/-- Evaluation of `nParamStationaryEq`. -/
@[simp] theorem nParamStationaryEq_apply {n : ℕ} (Φ : ℝ → ℝ) (Ψ : SpaceCoord n → ℝ)
    (p : Spacetime n) (τ : SpaceCoord n) (a : Fin n) :
    nParamStationaryEq Φ Ψ p τ a =
      p.2 a - p.1 * (2 * τ a * deriv Φ (∑ b : Fin n, (τ b) ^ 2)) -
        TauCeti.coordinateDeriv [a] Ψ τ := by rfl

/-- Vector-valued `n`-parameter stationarity map `Spacetime n × SpaceCoord n → SpaceCoord n`. -/
def nParamStationaryMap {n : ℕ} (Φ : ℝ → ℝ) (Ψ : SpaceCoord n → ℝ)
    (q : Spacetime n × SpaceCoord n) : SpaceCoord n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a ↦ nParamStationaryEq Φ Ψ q.1 q.2 a)

/-- Coordinate evaluation of `nParamStationaryMap`. -/
@[simp] theorem nParamStationaryMap_apply {n : ℕ} (Φ : ℝ → ℝ) (Ψ : SpaceCoord n → ℝ)
    (q : Spacetime n × SpaceCoord n) (a : Fin n) :
    nParamStationaryMap Φ Ψ q a = nParamStationaryEq Φ Ψ q.1 q.2 a := by rfl

/-- For `k = n`, `kParamFormula` specializes to `nParamFormula`. -/
theorem kParamFormula_self_eq_nParamFormula {n : ℕ} (Φ : ℝ → ℝ)
    (w : Fin (n - n) → SpaceCoord n → ℝ) (Ψ : SpaceCoord n → ℝ) (p : Spacetime n)
    (τ : SpaceCoord n) : kParamFormula (le_refl n) Φ w Ψ p τ = nParamFormula Φ Ψ p τ := by simp

/-- For `k = n`, `kParamStationaryEq` specializes to `nParamStationaryEq`. -/
theorem kParamStationaryEq_self_eq_nParamStationaryEq {n : ℕ} (Φ : ℝ → ℝ)
    (w : Fin (n - n) → SpaceCoord n → ℝ) (Ψ : SpaceCoord n → ℝ) (p : Spacetime n)
    (τ : SpaceCoord n) (a : Fin n) :
    kParamStationaryEq (le_refl n) Φ w Ψ p τ a = nParamStationaryEq Φ Ψ p τ a := by simp

/-- For `k = 0`, `kParamFormula` reduces to a spacetime affine function. -/
theorem kParamFormula_zero_eq {n : ℕ} (Φ : ℝ → ℝ) (w : Fin (n - 0) → SpaceCoord 0 → ℝ)
    (Ψ : SpaceCoord 0 → ℝ) (p : Spacetime n) (τ : SpaceCoord 0) :
    kParamFormula (Nat.zero_le n) Φ w Ψ p τ =
      Φ (∑ m : Fin n, (w (Fin.cast (Nat.sub_zero n).symm m) 0) ^ 2) * p.1 +
        (∑ m : Fin n, w (Fin.cast (Nat.sub_zero n).symm m) 0 * p.2 m) + Ψ 0 := by
  rw [Subsingleton.elim τ 0, kParamFormula_apply, kParamNormSq_apply]
  have h1 : (∑ m : Fin (n - 0), (w m 0) ^ 2) =
      ∑ m : Fin n, (w (Fin.cast (Nat.sub_zero n).symm m) 0) ^ 2 :=
    Fintype.sum_equiv (finCongr (Nat.sub_zero n)) _ _ fun _ ↦ rfl
  have h2 : (∑ m : Fin (n - 0), w m 0 * p.2 ⟨0 + m.1, by omega⟩) =
      ∑ m : Fin n, w (Fin.cast (Nat.sub_zero n).symm m) 0 * p.2 m :=
    Fintype.sum_equiv (finCongr (Nat.sub_zero n)) _ _ fun m ↦ by simp
  rw [h1, h2]; simp; ring

/-- A `k = 0` parameter function solves `u_a u_a = F(u_t)` on `Set.univ` iff
`∑ m, (w m 0)^2 = F(Φ(∑ m, (w m 0)^2))`. -/
theorem isModifiedEikonalSolOn_kParam_zero_iff {n : ℕ} (F Φ : ℝ → ℝ)
    (w : Fin (n - 0) → SpaceCoord 0 → ℝ) (Ψ : SpaceCoord 0 → ℝ) (τ : SpaceCoord 0) :
    IsModifiedEikonalSolOn F Set.univ (fun p ↦ kParamFormula (Nat.zero_le n) Φ w Ψ p τ) ↔
      ∑ m : Fin (n - 0), (w m 0) ^ 2 = F (Φ (∑ m : Fin (n - 0), (w m 0) ^ 2)) := by
  let cVec : SpaceCoord n :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (fun m ↦ w (Fin.cast (Nat.sub_zero n).symm m) 0)
  have hsum : (∑ m : Fin (n - 0), (w m 0) ^ 2) = ∑ a : Fin n, (cVec a) ^ 2 :=
    Fintype.sum_equiv (finCongr (Nat.sub_zero n)) _ _ fun _ ↦ rfl
  have heq : (fun p ↦ kParamFormula (Nat.zero_le n) Φ w Ψ p τ) =
      fun p ↦ Φ (∑ a : Fin n, (cVec a) ^ 2) * p.1 + (∑ a : Fin n, cVec a * p.2 a) + Ψ 0 := by
    ext p; rw [kParamFormula_zero_eq]; simp [cVec]
  rw [heq, isModifiedEikonalSolOn_affine_iff, hsum]

end Definitions

/-! ### 2. Partial derivative identities and envelope sufficiency -/

section Envelope

private lemma hasFDerivAt_kParamNormSq {k n : ℕ} {w : Fin (n - k) → SpaceCoord k → ℝ}
    {τ : SpaceCoord k} (hw : ∀ m, DifferentiableAt ℝ (w m) τ) :
    HasFDerivAt (kParamNormSq w)
      (∑ b : Fin k, (2 * τ b) • τProj b +
        ∑ m : Fin (n - k), (2 * w m τ) • fderiv ℝ (w m) τ) τ :=
  ((HasFDerivAt.fun_sum fun d _ ↦ ((τProj d).hasFDerivAt (x := τ)).pow 2).add
    (HasFDerivAt.fun_sum fun m _ ↦ (hw m).hasFDerivAt.pow 2)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [τProj, pow_one, mul_assoc])

/-- Partial derivative identity `∂_{τ_b}[Φ(kParamNormSq w τ)] =
2 (τ_b + ∑_m w_m ∂_{τ_b} w_m) Φ'(kParamNormSq w τ)`. -/
theorem coordinateDeriv_comp_kParamNormSq {k n : ℕ} {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {τ : SpaceCoord k}
    (hΦ : DifferentiableAt ℝ Φ (kParamNormSq w τ))
    (hw : ∀ m, DifferentiableAt ℝ (w m) τ) (b : Fin k) :
    TauCeti.coordinateDeriv [b] (fun y : SpaceCoord k ↦ Φ (kParamNormSq w y)) τ =
      2 * (τ b + ∑ m : Fin (n - k), w m τ * TauCeti.coordinateDeriv [b] (w m) τ) *
        deriv Φ (kParamNormSq w τ) := by
  have hcomp := hΦ.hasDerivAt.comp_hasFDerivAt τ (hasFDerivAt_kParamNormSq hw)
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  change fderiv ℝ (Φ ∘ kParamNormSq w) τ (EuclideanSpace.single b 1) = _
  rw [hcomp.fderiv]
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, proj_single, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hwderiv : ∀ m : Fin (n - k),
      fderiv ℝ (w m) τ (EuclideanSpace.single b (1 : ℝ)) = TauCeti.coordinateDeriv [b] (w m) τ :=
    fun m ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  simp_rw [hwderiv, mul_assoc]; rw [← Finset.mul_sum]; ring

/-- Partial derivative identity `∂_{τ_a}[Φ(∑_b τ_b^2)] = 2 τ_a Φ'(∑_b τ_b^2)`. -/
theorem coordinateDeriv_comp_sumSq {n : ℕ} {Φ : ℝ → ℝ} {τ : SpaceCoord n}
    (hΦ : DifferentiableAt ℝ Φ (∑ b : Fin n, (τ b) ^ 2)) (a : Fin n) :
    TauCeti.coordinateDeriv [a] (fun y : SpaceCoord n ↦ Φ (∑ b : Fin n, (y b) ^ 2)) τ =
      2 * τ a * deriv Φ (∑ b : Fin n, (τ b) ^ 2) := by
  let w0 : Fin (n - n) → SpaceCoord n → ℝ := fun _ _ ↦ 0
  simpa [w0] using coordinateDeriv_comp_kParamNormSq (w := w0) (by simpa [w0] using hΦ)
    (fun m ↦ Fin.elim0 (Fin.cast (Nat.sub_self n) m)) a

private lemma contDiffOn_kParamNormSq_comp {k n : ℕ} {w : Fin (n - k) → SpaceCoord k → ℝ}
    {τMap : Spacetime n → SpaceCoord k} {Ω : Set (Spacetime n)} (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p)) :
    ContDiffOn ℝ 1 (fun p ↦ kParamNormSq w (τMap p)) Ω := fun p hp ↦
  (ContDiffWithinAt.sum fun d _ ↦ ((τProj d).contDiff.contDiffWithinAt.comp p (hτ p hp)
    (mapsTo_univ _ _)).pow 2).add
    (ContDiffWithinAt.sum fun m _ ↦ ((hw p hp m).comp_contDiffWithinAt p (hτ p hp)).pow 2)

private lemma kParam_u_contDiffOn_one {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ}
    {τMap : Spacetime n → SpaceCoord k} {Ω : Set (Spacetime n)}
    (hτ : ContDiffOn ℝ 1 τMap Ω) (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p)) :
    ContDiffOn ℝ 1 (fun p ↦ kParamFormula hkn Φ w Ψ p (τMap p)) Ω :=
  (((ContDiffOn.neg (ContDiffOn.sum fun b _ ↦ (xProj (Fin.castLE hkn b)).contDiff.contDiffOn.mul
      ((τProj b).contDiff.comp_contDiffOn hτ))).add
    ((tProj n).contDiff.contDiffOn.mul fun p hp ↦
      (hΦ p hp).comp_contDiffWithinAt p (contDiffOn_kParamNormSq_comp hτ hw p hp))).add
    (ContDiffOn.sum fun m _ ↦ ContDiffOn.mul
      (fun p hp ↦ (hw p hp m).comp_contDiffWithinAt p (hτ p hp))
      (xProj (n := n) ⟨k + m.1, by omega⟩).contDiff.contDiffOn)).add
    fun p hp ↦ (hΨ p hp).comp_contDiffWithinAt p (hτ p hp)

private lemma hasFDerivAt_kParam_comp {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ}
    {τMap : Spacetime n → SpaceCoord k} {p : Spacetime n} (hτ : DifferentiableAt ℝ τMap p)
    (hΦ : DifferentiableAt ℝ Φ (kParamNormSq w (τMap p)))
    (hw : ∀ m, DifferentiableAt ℝ (w m) (τMap p)) (hΨ : DifferentiableAt ℝ Ψ (τMap p))
    (hstat : ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0) :
    HasFDerivAt (fun q : Spacetime n ↦ kParamFormula hkn Φ w Ψ q (τMap q))
      (clmSpacetime (Φ (kParamNormSq w (τMap p))) ((EuclideanSpace.equiv (Fin n) ℝ).symm fun a ↦
        if h : a.1 < k then -τMap p ⟨a.1, h⟩ else w ⟨a.1 - k, by omega⟩ (τMap p))) p := by
  have h1 := (HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦
    (xProj (Fin.castLE hkn b)).hasFDerivAt.mul ((τProj b).hasFDerivAt.comp p hτ.hasFDerivAt)).neg
  have h2 := (tProj n).hasFDerivAt.mul
    (hΦ.hasDerivAt.comp_hasFDerivAt p ((hasFDerivAt_kParamNormSq hw).comp p hτ.hasFDerivAt))
  have h3 := HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ ((hw m).hasFDerivAt.comp p
    hτ.hasFDerivAt).mul (xProj (n := n) ⟨k + m.1, by omega⟩).hasFDerivAt
  refine (((h1.add h2).add h3).add (hΨ.hasFDerivAt.comp p hτ.hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  have hDv : fderiv ℝ τMap p v =
      ∑ b : Fin k, (fderiv ℝ τMap p v b) • EuclideanSpace.single b (1 : ℝ) := by
    ext d; simp [← spaceBasis_def, spaceBasis_apply]
  have hder : ∀ f : SpaceCoord k → ℝ, fderiv ℝ f (τMap p) (fderiv ℝ τMap p v) =
      ∑ b : Fin k, fderiv ℝ τMap p v b * TauCeti.coordinateDeriv [b] f (τMap p) := fun f ↦ by
    conv_lhs => rw [hDv, map_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [map_smul, smul_eq_mul, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hxsplit : ∑ a : Fin n, (if h : a.1 < k then -τMap p ⟨a.1, h⟩
      else w ⟨a.1 - k, by omega⟩ (τMap p)) * v.2 a =
      -(∑ b : Fin k, τMap p b * v.2 (Fin.castLE hkn b)) +
        ∑ m : Fin (n - k), w m (τMap p) * v.2 ⟨k + m.1, by omega⟩ := by
    rw [sum_fin_split hkn]; congr 1
    · rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun b _ ↦ by simp [b.2]
    · exact Finset.sum_congr rfl fun m _ ↦ by simp [show ¬ k + m.1 < k by omega]
  let dτ := fun b ↦ fderiv ℝ τMap p v b
  have hsw : ∀ g : Fin (n - k) → ℝ, (∑ m : Fin (n - k), g m *
      ∑ b : Fin k, dτ b * TauCeti.coordinateDeriv [b] (w m) (τMap p)) =
      ∑ b : Fin k, dτ b * ∑ m : Fin (n - k),
        g m * TauCeti.coordinateDeriv [b] (w m) (τMap p) := fun g ↦ by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2m : ∀ b : Fin k, (∑ m : Fin (n - k),
      2 * w m (τMap p) * TauCeti.coordinateDeriv [b] (w m) (τMap p)) =
      2 * ∑ m : Fin (n - k), w m (τMap p) * TauCeti.coordinateDeriv [b] (w m) (τMap p) :=
    fun b ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
  have hcomm : ∀ b : Fin k, (∑ m : Fin (n - k),
      p.2 ⟨k + m.1, by omega⟩ * TauCeti.coordinateDeriv [b] (w m) (τMap p)) =
      ∑ m : Fin (n - k), TauCeti.coordinateDeriv [b] (w m) (τMap p) * p.2 ⟨k + m.1, by omega⟩ :=
    fun b ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hD_sum : -(∑ b : Fin k, p.2 (Fin.castLE hkn b) * dτ b) +
      p.1 * (deriv Φ (kParamNormSq w (τMap p)) * ((∑ b : Fin k, 2 * τMap p b * dτ b) +
        ∑ m : Fin (n - k), 2 * w m (τMap p) * ∑ b : Fin k,
          dτ b * TauCeti.coordinateDeriv [b] (w m) (τMap p))) +
      (∑ m : Fin (n - k), p.2 ⟨k + m.1, by omega⟩ *
        ∑ b : Fin k, dτ b * TauCeti.coordinateDeriv [b] (w m) (τMap p)) +
      (∑ b : Fin k, dτ b * TauCeti.coordinateDeriv [b] Ψ (τMap p)) = 0 := by
    rw [hsw (fun m ↦ 2 * w m (τMap p)), hsw (fun m ↦ p.2 ⟨k + m.1, by omega⟩)]
    simp_rw [h2m, hcomm]
    have hp1 : p.1 * (deriv Φ (kParamNormSq w (τMap p)) * ((∑ b : Fin k, 2 * τMap p b * dτ b) +
        ∑ b : Fin k, dτ b * (2 * ∑ m : Fin (n - k),
          w m (τMap p) * TauCeti.coordinateDeriv [b] (w m) (τMap p)))) =
        ∑ b : Fin k, dτ b * (p.1 * (2 * (τMap p b + ∑ m : Fin (n - k), w m (τMap p) *
          TauCeti.coordinateDeriv [b] (w m) (τMap p)) * deriv Φ (kParamNormSq w (τMap p)))) := by
      rw [← Finset.sum_add_distrib, ← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by ring
    have hcancel : (∑ b : Fin k, dτ b * kParamStationaryEq hkn Φ w Ψ p (τMap p) b) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hstat b, mul_zero]
    rw [hp1, ← neg_zero, ← hcancel, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [kParamStationaryEq_apply]; ring
  simp only [clmSpacetime_apply, eucSymm_apply, hxsplit, add_apply, neg_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, Function.comp_apply, tProj, xProj,
    τProj, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', PiLp.proj_apply]
  rw [hder Ψ]; simp_rw [hder (w _)]
  rw [← add_zero (Φ (kParamNormSq w (τMap p)) * v.1 + _), ← hD_sum]
  simp only [Finset.sum_add_distrib]; ring

private lemma kParam_envelope_derivs {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ}
    {τMap : Spacetime n → SpaceCoord k} {Ω : Set (Spacetime n)}
    (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0)
    {p : Spacetime n} (hp : p ∈ Ω) :
    DifferentiableAt ℝ (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p ∧
      timeDeriv (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p = Φ (kParamNormSq w (τMap p)) ∧
      (∀ b : Fin k, spaceDeriv (Fin.castLE hkn b)
        (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p = -τMap p b) ∧
      (∀ m : Fin (n - k), spaceDeriv ⟨k + m.1, by omega⟩
        (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p = w m (τMap p)) := by
  have hf := hasFDerivAt_kParam_comp hkn ((hτ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    one_ne_zero) ((hΦ p hp).differentiableAt one_ne_zero)
    (fun m ↦ (hw p hp m).differentiableAt one_ne_zero) ((hΨ p hp).differentiableAt one_ne_zero)
    (hstat p hp)
  have hu := hf.differentiableAt
  refine ⟨hu, ?_, ?_, ?_⟩
  · rw [timeDeriv_eq_fderiv hu, hf.fderiv, clmSpacetime_apply]; simp
  · intro b
    rw [spaceDeriv_eq_fderiv hu, hf.fderiv, clmSpacetime_apply]; simp [spaceBasis_apply, b.2]
  · intro m; rw [spaceDeriv_eq_fderiv hu, hf.fderiv, clmSpacetime_apply]
    simp only [spaceBasis_apply, eucSymm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, zero_add, show ¬ k + m.1 < k by omega, ↓reduceDIte]
    exact congrArg (fun j ↦ w j (τMap p)) (Fin.ext (Nat.add_sub_cancel_left k m.1))

/-- First `k` spatial derivatives of a stationary `k`-parameter family equal `-τMap p b`. -/
theorem spaceDeriv_kParam_head_eq {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {τMap : Spacetime n → SpaceCoord k}
    {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0) :
    ∀ p ∈ Ω, ∀ b : Fin k,
      spaceDeriv (Fin.castLE hkn b) (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p = -τMap p b :=
  fun _ hp ↦ (kParam_envelope_derivs hkn hΩ hτ hΦ hw hΨ hstat hp).2.2.1

/-- Remaining `n - k` spatial derivatives of a stationary `k`-parameter family equal
`w m (τMap p)`. -/
theorem spaceDeriv_kParam_tail_eq {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {τMap : Spacetime n → SpaceCoord k}
    {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0) :
    ∀ p ∈ Ω, ∀ m : Fin (n - k),
      spaceDeriv ⟨k + m.1, by omega⟩ (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p =
        w m (τMap p) :=
  fun _ hp ↦ (kParam_envelope_derivs hkn hΩ hτ hΦ hw hΨ hstat hp).2.2.2

/-- Time derivative of a stationary `k`-parameter family equals `Φ(kParamNormSq w (τMap p))`. -/
theorem timeDeriv_kParam_eq {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {τMap : Spacetime n → SpaceCoord k}
    {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0) :
    ∀ p ∈ Ω,
      timeDeriv (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p = Φ (kParamNormSq w (τMap p)) :=
  fun _ hp ↦ (kParam_envelope_derivs hkn hΩ hτ hΦ hw hΨ hstat hp).2.1

/-- **Envelope sufficiency for the `k`-parameter general solution (`0 ≤ k ≤ n`).** -/
theorem isModifiedEikonalSolOn_of_kParam {k n : ℕ} (hkn : k ≤ n) {F Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {τMap : Spacetime n → SpaceCoord k}
    {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hinv : ∀ p ∈ Ω, F (Φ (kParamNormSq w (τMap p))) = kParamNormSq w (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0) :
    IsModifiedEikonalSolOn F Ω (fun p ↦ kParamFormula hkn Φ w Ψ p (τMap p)) := by
  refine (isModifiedEikonalSolOn_iff _ _ _).mpr
    ⟨kParam_u_contDiffOn_one hkn hτ hΦ hw hΨ, fun p hp ↦ ?_⟩
  obtain ⟨_, ht, hh, hl⟩ := kParam_envelope_derivs hkn hΩ hτ hΦ hw hΨ hstat hp
  rw [spaceGradNormSq_def, sum_fin_split hkn, ht, hinv p hp, kParamNormSq_apply]
  congr 1
  · exact Finset.sum_congr rfl fun b _ ↦ by rw [hh b, neg_sq]
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [hl m]

private lemma nParam_envelope_aux {n : ℕ} {Φ : ℝ → ℝ} {Ψ : SpaceCoord n → ℝ}
    {τMap : Spacetime n → SpaceCoord n} {Ω : Set (Spacetime n)}
    (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (∑ b : Fin n, (τMap p b) ^ 2))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ a : Fin n, nParamStationaryEq Φ Ψ p (τMap p) a = 0) :
    ContDiffOn ℝ 1 (fun q ↦ nParamFormula Φ Ψ q (τMap q)) Ω ∧
      ∀ p ∈ Ω, timeDeriv (fun q ↦ nParamFormula Φ Ψ q (τMap q)) p = Φ (∑ b, (τMap p b) ^ 2) ∧
        ∀ a : Fin n, spaceDeriv a (fun q ↦ nParamFormula Φ Ψ q (τMap q)) p = -τMap p a := by
  let w0 : Fin (n - n) → SpaceCoord n → ℝ := fun _ _ ↦ 0
  have hw0 : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w0 m) (τMap p) :=
    fun _ _ m ↦ Fin.elim0 (Fin.cast (Nat.sub_self n) m)
  have hΦ' : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w0 (τMap p)) :=
    fun p hp ↦ by simpa [w0] using hΦ p hp
  have hst' : ∀ p ∈ Ω, ∀ a : Fin n, kParamStationaryEq (le_refl n) Φ w0 Ψ p (τMap p) a = 0 :=
    fun p hp a ↦ by rw [kParamStationaryEq_self_eq_nParamStationaryEq]; exact hstat p hp a
  have huf : (fun q ↦ kParamFormula (le_refl n) Φ w0 Ψ q (τMap q)) =
      fun q ↦ nParamFormula Φ Ψ q (τMap q) :=
    funext fun q ↦ kParamFormula_self_eq_nParamFormula Φ w0 Ψ q (τMap q)
  refine ⟨huf ▸ kParam_u_contDiffOn_one (le_refl n) hτ hΦ' hw0 hΨ, fun p hp ↦ ?_⟩
  obtain ⟨_, ht, hs, _⟩ := kParam_envelope_derivs (le_refl n) hΩ hτ hΦ' hw0 hΨ hst' hp
  rw [huf] at ht hs; exact ⟨by simpa [w0] using ht, hs⟩

/-- Spatial derivatives of a stationary `n`-parameter family equal `-τMap p a`. -/
theorem spaceDeriv_nParam_eq {n : ℕ} {Φ : ℝ → ℝ} {Ψ : SpaceCoord n → ℝ}
    {τMap : Spacetime n → SpaceCoord n} {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω)
    (hτ : ContDiffOn ℝ 1 τMap Ω) (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (∑ b : Fin n, (τMap p b) ^ 2))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ a : Fin n, nParamStationaryEq Φ Ψ p (τMap p) a = 0) :
    ∀ p ∈ Ω, ∀ a : Fin n,
      spaceDeriv a (fun q ↦ nParamFormula Φ Ψ q (τMap q)) p = -τMap p a :=
  fun p hp ↦ (nParam_envelope_aux hΩ hτ hΦ hΨ hstat).2 p hp |>.2

/-- Time derivative of a stationary `n`-parameter family equals `Φ(∑ b, (τMap p b)^2)`. -/
theorem timeDeriv_nParam_eq {n : ℕ} {Φ : ℝ → ℝ} {Ψ : SpaceCoord n → ℝ}
    {τMap : Spacetime n → SpaceCoord n} {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω)
    (hτ : ContDiffOn ℝ 1 τMap Ω) (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (∑ b : Fin n, (τMap p b) ^ 2))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ a : Fin n, nParamStationaryEq Φ Ψ p (τMap p) a = 0) :
    ∀ p ∈ Ω,
      timeDeriv (fun q ↦ nParamFormula Φ Ψ q (τMap q)) p = Φ (∑ b : Fin n, (τMap p b) ^ 2) :=
  fun p hp ↦ (nParam_envelope_aux hΩ hτ hΦ hΨ hstat).2 p hp |>.1

/-- **Envelope sufficiency for the `n`-parameter general solution.** -/
theorem isModifiedEikonalSolOn_of_nParam {n : ℕ} {F Φ : ℝ → ℝ} {Ψ : SpaceCoord n → ℝ}
    {τMap : Spacetime n → SpaceCoord n} {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω)
    (hτ : ContDiffOn ℝ 1 τMap Ω) (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (∑ b : Fin n, (τMap p b) ^ 2))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hinv : ∀ p ∈ Ω, F (Φ (∑ b : Fin n, (τMap p b) ^ 2)) = ∑ b : Fin n, (τMap p b) ^ 2)
    (hstat : ∀ p ∈ Ω, ∀ a : Fin n, nParamStationaryEq Φ Ψ p (τMap p) a = 0) :
    IsModifiedEikonalSolOn F Ω (fun p ↦ nParamFormula Φ Ψ p (τMap p)) := by
  obtain ⟨hc, hd⟩ := nParam_envelope_aux hΩ hτ hΦ hΨ hstat
  refine (isModifiedEikonalSolOn_iff _ _ _).mpr ⟨hc, fun p hp ↦ ?_⟩
  rw [spaceGradNormSq_def, (hd p hp).1, hinv p hp]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [(hd p hp).2 a, neg_sq]

end Envelope

/-! ### 3. Internal support lemmas exported to sibling general-solution modules -/

section InternalBridge

/-- Regularity of first coordinate derivatives of a `C^2` function on an open set. -/
lemma contDiffOn_coordinateDeriv_of_isOpen {k : ℕ} {f : SpaceCoord k → ℝ}
    {V : Set (SpaceCoord k)} (hV : IsOpen V) (hf : ContDiffOn ℝ 2 f V) (b : Fin k) :
    ContDiffOn ℝ 1 (fun τ ↦ TauCeti.coordinateDeriv [b] f τ) V :=
  ((hf.fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const).congr fun _ _ ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- `C^2` regularity of the stationary `k`-parameter envelope solution. -/
lemma kParam_u_contDiffOn_two {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {τMap : Spacetime n → SpaceCoord k}
    {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0) :
    ContDiffOn ℝ 2 (fun p ↦ kParamFormula hkn Φ w Ψ p (τMap p)) Ω := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨(kParam_u_contDiffOn_one hkn hτ hΦ hw hΨ).differentiableOn one_ne_zero, by simp, ?_⟩
  have hc0 : ContDiffOn ℝ 1 (fun p ↦ Φ (kParamNormSq w (τMap p))) Ω :=
    fun p hp ↦ (hΦ p hp).comp_contDiffWithinAt p (contDiffOn_kParamNormSq_comp hτ hw p hp)
  have hca : ∀ a : Fin n, ContDiffOn ℝ 1 (fun p ↦
      if h : a.1 < k then -τMap p ⟨a.1, h⟩ else w ⟨a.1 - k, by omega⟩ (τMap p)) Ω := fun a ↦ by
    by_cases h : a.1 < k
    · simp only [h, ↓reduceDIte]; exact ((τProj ⟨a.1, h⟩).contDiff.comp_contDiffOn hτ).neg
    · simp only [h, ↓reduceDIte]
      exact fun p hp ↦ (hw p hp ⟨a.1 - k, by omega⟩).comp_contDiffWithinAt p (hτ p hp)
  have hclm : ContDiffOn ℝ 1 (fun p ↦ Φ (kParamNormSq w (τMap p)) • tProj n +
      ∑ a : Fin n, (if h : a.1 < k then -τMap p ⟨a.1, h⟩
        else w ⟨a.1 - k, by omega⟩ (τMap p)) • xProj a) Ω :=
    (hc0.smul (contDiffOn_const (c := tProj n))).add
      (ContDiffOn.sum fun a (_ : a ∈ Finset.univ) ↦
        (hca a).smul (contDiffOn_const (c := xProj a)))
  refine hclm.congr fun p hp ↦ ?_
  have hf := (hasFDerivAt_kParam_comp hkn ((hτ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    one_ne_zero) ((hΦ p hp).differentiableAt one_ne_zero)
    (fun m ↦ (hw p hp m).differentiableAt one_ne_zero) ((hΨ p hp).differentiableAt one_ne_zero)
    (hstat p hp)).fderiv
  rw [hf]; exact ContinuousLinearMap.ext fun v ↦ by simp [clmSpacetime]

/-- Fréchet derivative formula for a stationary `k`-parameter envelope solution. -/
lemma kParam_fderiv_comp_eq {k n : ℕ} (hkn : k ≤ n) {Φ : ℝ → ℝ}
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {τMap : Spacetime n → SpaceCoord k}
    {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hΦ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Φ (kParamNormSq w (τMap p)))
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, kParamStationaryEq hkn Φ w Ψ p (τMap p) b = 0) :
    ∀ p ∈ Ω, fderiv ℝ (fun q ↦ kParamFormula hkn Φ w Ψ q (τMap q)) p =
      Φ (kParamNormSq w (τMap p)) • ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n) +
        ∑ a : Fin n, (if h : a.1 < k then -τMap p ⟨a.1, h⟩
          else w ⟨a.1 - k, by omega⟩ (τMap p)) •
            ((EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n))) := by
  intro p hp
  have hf := (hasFDerivAt_kParam_comp hkn ((hτ.contDiffAt (hΩ.mem_nhds hp)).differentiableAt
    one_ne_zero) ((hΦ p hp).differentiableAt one_ne_zero)
    (fun m ↦ (hw p hp m).differentiableAt one_ne_zero) ((hΨ p hp).differentiableAt one_ne_zero)
    (hstat p hp)).fderiv
  rw [hf]; exact ContinuousLinearMap.ext fun v ↦ by simp [clmSpacetime, tProj, xProj]

/-- Fréchet derivative of `kParamNormSq w` at `τ`. -/
lemma hasFDerivAt_kParamNormSq_tau {k n : ℕ} {w : Fin (n - k) → SpaceCoord k → ℝ}
    {τ : SpaceCoord k} (hw : ∀ m, DifferentiableAt ℝ (w m) τ) :
    HasFDerivAt (kParamNormSq w)
      (∑ b : Fin k, (2 * τ b) • (EuclideanSpace.proj b : SpaceCoord k →L[ℝ] ℝ) +
        ∑ m : Fin (n - k), (2 * w m τ) • fderiv ℝ (w m) τ) τ :=
  hasFDerivAt_kParamNormSq hw

end InternalBridge

end Papers.arxiv_2412_09636
