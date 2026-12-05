module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.AsymptoticFormulas
public import Papers.arxiv_2402_05697.SpectralMappings

/-!
# Section 3 Rescaling and Vector Pairing Identities (`MainEquationScaling`)

This module defines the rescaled Section 3 spectral-mapping objects and establishes their exact
divisor-free vector pairing and Algorithm 3.1 Step 5 reconstruction identities, following
V. A. Yurko, *"Global Solution of the Inverse Spectral Problem for Differential Operators on a
Finite Interval with Complex Weights"* (`arXiv:2402.05697v1`).

Companion module `Papers.arxiv-2402.05697.MainEquationTransfer` proves the matrix-product pairing
identities and convergence / `HasMainEqKernelBound` transfer theorems for Eqs. `(3.5)` and `(3.6)`.

## Main declarations

* `xiSeq`, `eq_of_xiSeq_eq_zero`: rescaling weight `ξ_k = ‖ρ_k - ρ̃_k‖ + ‖M_k - M̃_k‖ θ_k²` and
  degeneracy lemma `ξ_k = 0 ⇒ ρ_k = ρ̃_k ∧ M_k = M̃_k`.
* `zPair`, `betaPair`, `phiPairLeft`, `phiPairRight`, `kernelBLeft`, `kernelBRight`, `scaledFLeft`,
  `scaledFRight`, `scaledALeft`, `scaledARight`: Section 3 rescaled sequences and matrices.
* `phiPairLeft_zero_eq_scaledFLeft`, `phiPairRight_zero_eq_scaledFRight`: Algorithm 3.1 Step 5
  exact reconstruction identities without any `ξ_n ≠ 0` hypothesis.
* `scaledALeft_pair_sum`, `scaledARight_pair_sum`: divisor-free `Fin 2` vector pairing identities.

## Source correspondence

* `main.tex` (`arXiv:2402.05697v1`), lines 358–399 and 498–499:
  Section 3 rescaling, Eq. `(3.4)` weights, and Algorithm 3.1 Step 5.
-/

public section

noncomputable section

open Complex

namespace Papers.arxiv_2402_05697

/-! ### Part 1: Section 3 Rescaled Objects & Degeneracy Lemma -/

/-- Rescaling weight `ξ_k = ‖ρ_k - ρ̃_k‖ + ‖M_k - M̃_k‖ θ_k²` (`main.tex` line 362). -/
@[expose]
def xiSeq (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (k : ℕ) : ℝ :=
  ‖rho k - rhot k‖ + ‖Mseq k - Mtseq k‖ * theta k ^ 2

theorem xiSeq_def (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (k : ℕ) :
    xiSeq rho rhot Mseq Mtseq theta k =
      ‖rho k - rhot k‖ + ‖Mseq k - Mtseq k‖ * theta k ^ 2 := rfl

@[simp, grind =]
theorem xiSeq_apply (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (k : ℕ) :
    xiSeq rho rhot Mseq Mtseq theta k =
      ‖rho k - rhot k‖ + ‖Mseq k - Mtseq k‖ * theta k ^ 2 := rfl

theorem xiSeq_nonneg (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (k : ℕ) :
    0 ≤ xiSeq rho rhot Mseq Mtseq theta k := by
  dsimp only [xiSeq]
  positivity

/-- When `0 < θ_k` and `ξ_k = 0`, we automatically have `ρ_k = ρ̃_k` and `M_k = M̃_k`. -/
theorem eq_of_xiSeq_eq_zero {rho rhot Mseq Mtseq : ℕ → ℂ} {theta : ℕ → ℝ} {k : ℕ}
    (htheta : 0 < theta k) (hxi : xiSeq rho rhot Mseq Mtseq theta k = 0) :
    rho k = rhot k ∧ Mseq k = Mtseq k := by
  rw [xiSeq_apply] at hxi
  have h1 : 0 ≤ ‖rho k - rhot k‖ := norm_nonneg _
  have h2 : 0 ≤ ‖Mseq k - Mtseq k‖ * theta k ^ 2 := by positivity
  have hnorm1 : ‖rho k - rhot k‖ = 0 := by linarith
  have hprod2 : ‖Mseq k - Mtseq k‖ * theta k ^ 2 = 0 := by linarith
  have hnorm2 : ‖Mseq k - Mtseq k‖ = 0 :=
    (mul_eq_zero.mp hprod2).resolve_right (pow_ne_zero 2 htheta.ne')
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hnorm1), sub_eq_zero.mp (norm_eq_zero.mp hnorm2)⟩

/-- Paired eigenvalue sequence `z_{k0} = λ_k`, `z_{k1} = λ̃_k` (`main.tex` line 363). -/
@[expose]
def zPair (lam lamt : ℕ → ℂ) (k : ℕ) (j : Fin 2) : ℂ :=
  if j = 0 then lam k else lamt k

theorem zPair_def (lam lamt : ℕ → ℂ) (k : ℕ) (j : Fin 2) :
    zPair lam lamt k j = if j = 0 then lam k else lamt k := rfl

@[simp, grind =]
theorem zPair_zero (lam lamt : ℕ → ℂ) (k : ℕ) : zPair lam lamt k 0 = lam k := rfl

@[simp, grind =]
theorem zPair_one (lam lamt : ℕ → ℂ) (k : ℕ) : zPair lam lamt k 1 = lamt k := rfl

/-- Paired Weyl-residue sequence `β_{k0} = M_k`, `β_{k1} = M̃_k` (`main.tex` lines 363–364). -/
@[expose]
def betaPair (Mseq Mtseq : ℕ → ℂ) (k : ℕ) (j : Fin 2) : ℂ :=
  if j = 0 then Mseq k else Mtseq k

theorem betaPair_def (Mseq Mtseq : ℕ → ℂ) (k : ℕ) (j : Fin 2) :
    betaPair Mseq Mtseq k j = if j = 0 then Mseq k else Mtseq k := rfl

@[simp, grind =]
theorem betaPair_zero (Mseq Mtseq : ℕ → ℂ) (k : ℕ) : betaPair Mseq Mtseq k 0 = Mseq k := rfl

@[simp, grind =]
theorem betaPair_one (Mseq Mtseq : ℕ → ℂ) (k : ℕ) : betaPair Mseq Mtseq k 1 = Mtseq k := rfl

/-- Left-interval paired solution `φ_{kj}(x) = φ(x, z_{kj})` (`main.tex` line 369). -/
@[expose]
def phiPairLeft (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ)
    (k : ℕ) (j : Fin 2) (x : ℝ) : ℂ :=
  L.phiLeft (zPair lam lamt k j) x

theorem phiPairLeft_def (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ)
    (k : ℕ) (j : Fin 2) (x : ℝ) :
    phiPairLeft L lam lamt k j x = L.phiLeft (zPair lam lamt k j) x := rfl

@[simp, grind =]
theorem phiPairLeft_apply (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ)
    (k : ℕ) (j : Fin 2) (x : ℝ) :
    phiPairLeft L lam lamt k j x = L.phiLeft (zPair lam lamt k j) x := rfl

/-- Right-interval paired solution `φ_{kj}(x) = φ(x, z_{kj})` (`main.tex` line 369). -/
@[expose]
def phiPairRight (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ)
    (k : ℕ) (j : Fin 2) (x : ℝ) : ℂ :=
  L.phiRight (zPair lam lamt k j) x

theorem phiPairRight_def (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ)
    (k : ℕ) (j : Fin 2) (x : ℝ) :
    phiPairRight L lam lamt k j x = L.phiRight (zPair lam lamt k j) x := rfl

@[simp, grind =]
theorem phiPairRight_apply (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ)
    (k : ℕ) (j : Fin 2) (x : ℝ) :
    phiPairRight L lam lamt k j x = L.phiRight (zPair lam lamt k j) x := rfl

/-- Left-interval kernel `B_{ni,kj}(x) = D(x, z_{ni}, z_{kj}) β_{kj}` (`main.tex` line 373). -/
@[expose]
def kernelBLeft (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (n : ℕ) (i : Fin 2) (k : ℕ) (j : Fin 2) (x : ℝ) : ℂ :=
  greenKernelDEvalLeft L (zPair lam lamt n i) (zPair lam lamt k j) x * betaPair Mseq Mtseq k j

theorem kernelBLeft_def (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (n : ℕ) (i : Fin 2) (k : ℕ) (j : Fin 2) (x : ℝ) :
    kernelBLeft L lam lamt Mseq Mtseq n i k j x =
      greenKernelDEvalLeft L (zPair lam lamt n i) (zPair lam lamt k j) x *
        betaPair Mseq Mtseq k j := rfl

@[simp, grind =]
theorem kernelBLeft_apply (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (n : ℕ) (i : Fin 2) (k : ℕ) (j : Fin 2) (x : ℝ) :
    kernelBLeft L lam lamt Mseq Mtseq n i k j x =
      greenKernelDEvalLeft L (zPair lam lamt n i) (zPair lam lamt k j) x *
        betaPair Mseq Mtseq k j := rfl

/-- Right-interval kernel `B_{ni,kj}(x) = D(x, z_{ni}, z_{kj}) β_{kj}` (`main.tex` line 373). -/
@[expose]
def kernelBRight (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (n : ℕ) (i : Fin 2) (k : ℕ) (j : Fin 2) (x : ℝ) : ℂ :=
  greenKernelDEvalRight L (zPair lam lamt n i) (zPair lam lamt k j) x * betaPair Mseq Mtseq k j

theorem kernelBRight_def (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (n : ℕ) (i : Fin 2) (k : ℕ) (j : Fin 2) (x : ℝ) :
    kernelBRight L lam lamt Mseq Mtseq n i k j x =
      greenKernelDEvalRight L (zPair lam lamt n i) (zPair lam lamt k j) x *
        betaPair Mseq Mtseq k j := rfl

@[simp, grind =]
theorem kernelBRight_apply (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (n : ℕ) (i : Fin 2) (k : ℕ) (j : Fin 2) (x : ℝ) :
    kernelBRight L lam lamt Mseq Mtseq n i k j x =
      greenKernelDEvalRight L (zPair lam lamt n i) (zPair lam lamt k j) x *
        betaPair Mseq Mtseq k j := rfl

/-- Rescaled sequence `f_{kj}(x)` on `[0, b]` (`main.tex` lines 377–378). -/
@[expose]
def scaledFLeft (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ) (xi theta : ℕ → ℝ)
    (u : SpectralMapIdx) (x : ℝ) : ℂ :=
  if u.2 = 0 then
    (phiPairLeft L lam lamt u.1 0 x - phiPairLeft L lam lamt u.1 1 x) /
      ((xi u.1 : ℂ) * (theta u.1 : ℂ))
  else
    phiPairLeft L lam lamt u.1 1 x / (theta u.1 : ℂ)

theorem scaledFLeft_def (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ) (xi theta : ℕ → ℝ)
    (u : SpectralMapIdx) (x : ℝ) :
    scaledFLeft L lam lamt xi theta u x =
      if u.2 = 0 then
        (phiPairLeft L lam lamt u.1 0 x - phiPairLeft L lam lamt u.1 1 x) /
          ((xi u.1 : ℂ) * (theta u.1 : ℂ))
      else
        phiPairLeft L lam lamt u.1 1 x / (theta u.1 : ℂ) := rfl

@[simp, grind =]
theorem scaledFLeft_zero (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ) (xi theta : ℕ → ℝ)
    (k : ℕ) (x : ℝ) :
    scaledFLeft L lam lamt xi theta (k, 0) x =
      (phiPairLeft L lam lamt k 0 x - phiPairLeft L lam lamt k 1 x) /
        ((xi k : ℂ) * (theta k : ℂ)) := rfl

@[simp, grind =]
theorem scaledFLeft_one (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ) (xi theta : ℕ → ℝ)
    (k : ℕ) (x : ℝ) :
    scaledFLeft L lam lamt xi theta (k, 1) x =
      phiPairLeft L lam lamt k 1 x / (theta k : ℂ) := rfl

/-- Rescaled sequence `f_{kj}(x)` on `[b, T]` (`main.tex` lines 377–378). -/
@[expose]
def scaledFRight (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ) (xi theta : ℕ → ℝ)
    (u : SpectralMapIdx) (x : ℝ) : ℂ :=
  if u.2 = 0 then
    (phiPairRight L lam lamt u.1 0 x - phiPairRight L lam lamt u.1 1 x) /
      ((xi u.1 : ℂ) * (theta u.1 : ℂ))
  else
    phiPairRight L lam lamt u.1 1 x / (theta u.1 : ℂ)

theorem scaledFRight_def (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ) (xi theta : ℕ → ℝ)
    (u : SpectralMapIdx) (x : ℝ) :
    scaledFRight L lam lamt xi theta u x =
      if u.2 = 0 then
        (phiPairRight L lam lamt u.1 0 x - phiPairRight L lam lamt u.1 1 x) /
          ((xi u.1 : ℂ) * (theta u.1 : ℂ))
      else
        phiPairRight L lam lamt u.1 1 x / (theta u.1 : ℂ) := rfl

@[simp, grind =]
theorem scaledFRight_zero (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ) (xi theta : ℕ → ℝ)
    (k : ℕ) (x : ℝ) :
    scaledFRight L lam lamt xi theta (k, 0) x =
      (phiPairRight L lam lamt k 0 x - phiPairRight L lam lamt k 1 x) /
        ((xi k : ℂ) * (theta k : ℂ)) := rfl

@[simp, grind =]
theorem scaledFRight_one (L : JumpSturmLiouville) (lam lamt : ℕ → ℂ) (xi theta : ℕ → ℝ)
    (k : ℕ) (x : ℝ) :
    scaledFRight L lam lamt xi theta (k, 1) x =
      phiPairRight L lam lamt k 1 x / (theta k : ℂ) := rfl

/-- Rescaled kernel `A_{ni,kj}(x)` on `[0, b]` (`main.tex` lines 381–390). -/
@[expose]
def scaledALeft (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (u v : SpectralMapIdx) (x : ℝ) : ℂ :=
  let B := kernelBLeft L lam lamt Mseq Mtseq
  let n := u.1
  let k := v.1
  if u.2 = 0 then
    if v.2 = 0 then
      (B n 0 k 0 x - B n 1 k 0 x) * ((xi k : ℂ) * (theta k : ℂ)) /
        ((xi n : ℂ) * (theta n : ℂ))
    else
      (B n 0 k 0 x - B n 1 k 0 x - B n 0 k 1 x + B n 1 k 1 x) * (theta k : ℂ) /
        ((xi n : ℂ) * (theta n : ℂ))
  else
    if v.2 = 0 then
      B n 1 k 0 x * ((xi k : ℂ) * (theta k : ℂ)) / (theta n : ℂ)
    else
      (B n 1 k 0 x - B n 1 k 1 x) * (theta k : ℂ) / (theta n : ℂ)

theorem scaledALeft_def (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (u v : SpectralMapIdx) (x : ℝ) :
    scaledALeft L lam lamt Mseq Mtseq xi theta u v x =
      let B := kernelBLeft L lam lamt Mseq Mtseq
      let n := u.1
      let k := v.1
      if u.2 = 0 then
        if v.2 = 0 then
          (B n 0 k 0 x - B n 1 k 0 x) * ((xi k : ℂ) * (theta k : ℂ)) /
            ((xi n : ℂ) * (theta n : ℂ))
        else
          (B n 0 k 0 x - B n 1 k 0 x - B n 0 k 1 x + B n 1 k 1 x) * (theta k : ℂ) /
            ((xi n : ℂ) * (theta n : ℂ))
      else
        if v.2 = 0 then
          B n 1 k 0 x * ((xi k : ℂ) * (theta k : ℂ)) / (theta n : ℂ)
        else
          (B n 1 k 0 x - B n 1 k 1 x) * (theta k : ℂ) / (theta n : ℂ) := rfl

@[simp, grind =]
theorem scaledALeft_zero_zero (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (n k : ℕ) (x : ℝ) :
    scaledALeft L lam lamt Mseq Mtseq xi theta (n, 0) (k, 0) x =
      (kernelBLeft L lam lamt Mseq Mtseq n 0 k 0 x -
        kernelBLeft L lam lamt Mseq Mtseq n 1 k 0 x) * ((xi k : ℂ) * (theta k : ℂ)) /
        ((xi n : ℂ) * (theta n : ℂ)) := rfl

@[simp, grind =]
theorem scaledALeft_zero_one (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (n k : ℕ) (x : ℝ) :
    scaledALeft L lam lamt Mseq Mtseq xi theta (n, 0) (k, 1) x =
      (kernelBLeft L lam lamt Mseq Mtseq n 0 k 0 x -
        kernelBLeft L lam lamt Mseq Mtseq n 1 k 0 x -
        kernelBLeft L lam lamt Mseq Mtseq n 0 k 1 x +
        kernelBLeft L lam lamt Mseq Mtseq n 1 k 1 x) * (theta k : ℂ) /
        ((xi n : ℂ) * (theta n : ℂ)) := rfl

@[simp, grind =]
theorem scaledALeft_one_zero (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (n k : ℕ) (x : ℝ) :
    scaledALeft L lam lamt Mseq Mtseq xi theta (n, 1) (k, 0) x =
      kernelBLeft L lam lamt Mseq Mtseq n 1 k 0 x * ((xi k : ℂ) * (theta k : ℂ)) /
        (theta n : ℂ) := rfl

@[simp, grind =]
theorem scaledALeft_one_one (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (n k : ℕ) (x : ℝ) :
    scaledALeft L lam lamt Mseq Mtseq xi theta (n, 1) (k, 1) x =
      (kernelBLeft L lam lamt Mseq Mtseq n 1 k 0 x -
        kernelBLeft L lam lamt Mseq Mtseq n 1 k 1 x) * (theta k : ℂ) /
        (theta n : ℂ) := rfl

/-- Rescaled kernel `A_{ni,kj}(x)` on `[b, T]` (`main.tex` lines 381–390). -/
@[expose]
def scaledARight (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (u v : SpectralMapIdx) (x : ℝ) : ℂ :=
  let B := kernelBRight L lam lamt Mseq Mtseq
  let n := u.1
  let k := v.1
  if u.2 = 0 then
    if v.2 = 0 then
      (B n 0 k 0 x - B n 1 k 0 x) * ((xi k : ℂ) * (theta k : ℂ)) /
        ((xi n : ℂ) * (theta n : ℂ))
    else
      (B n 0 k 0 x - B n 1 k 0 x - B n 0 k 1 x + B n 1 k 1 x) * (theta k : ℂ) /
        ((xi n : ℂ) * (theta n : ℂ))
  else
    if v.2 = 0 then
      B n 1 k 0 x * ((xi k : ℂ) * (theta k : ℂ)) / (theta n : ℂ)
    else
      (B n 1 k 0 x - B n 1 k 1 x) * (theta k : ℂ) / (theta n : ℂ)

theorem scaledARight_def (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (u v : SpectralMapIdx) (x : ℝ) :
    scaledARight L lam lamt Mseq Mtseq xi theta u v x =
      let B := kernelBRight L lam lamt Mseq Mtseq
      let n := u.1
      let k := v.1
      if u.2 = 0 then
        if v.2 = 0 then
          (B n 0 k 0 x - B n 1 k 0 x) * ((xi k : ℂ) * (theta k : ℂ)) /
            ((xi n : ℂ) * (theta n : ℂ))
        else
          (B n 0 k 0 x - B n 1 k 0 x - B n 0 k 1 x + B n 1 k 1 x) * (theta k : ℂ) /
            ((xi n : ℂ) * (theta n : ℂ))
      else
        if v.2 = 0 then
          B n 1 k 0 x * ((xi k : ℂ) * (theta k : ℂ)) / (theta n : ℂ)
        else
          (B n 1 k 0 x - B n 1 k 1 x) * (theta k : ℂ) / (theta n : ℂ) := rfl

@[simp, grind =]
theorem scaledARight_zero_zero (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (n k : ℕ) (x : ℝ) :
    scaledARight L lam lamt Mseq Mtseq xi theta (n, 0) (k, 0) x =
      (kernelBRight L lam lamt Mseq Mtseq n 0 k 0 x -
        kernelBRight L lam lamt Mseq Mtseq n 1 k 0 x) * ((xi k : ℂ) * (theta k : ℂ)) /
        ((xi n : ℂ) * (theta n : ℂ)) := rfl

@[simp, grind =]
theorem scaledARight_zero_one (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (n k : ℕ) (x : ℝ) :
    scaledARight L lam lamt Mseq Mtseq xi theta (n, 0) (k, 1) x =
      (kernelBRight L lam lamt Mseq Mtseq n 0 k 0 x -
        kernelBRight L lam lamt Mseq Mtseq n 1 k 0 x -
        kernelBRight L lam lamt Mseq Mtseq n 0 k 1 x +
        kernelBRight L lam lamt Mseq Mtseq n 1 k 1 x) * (theta k : ℂ) /
        ((xi n : ℂ) * (theta n : ℂ)) := rfl

@[simp, grind =]
theorem scaledARight_one_zero (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (n k : ℕ) (x : ℝ) :
    scaledARight L lam lamt Mseq Mtseq xi theta (n, 1) (k, 0) x =
      kernelBRight L lam lamt Mseq Mtseq n 1 k 0 x * ((xi k : ℂ) * (theta k : ℂ)) /
        (theta n : ℂ) := rfl

@[simp, grind =]
theorem scaledARight_one_one (L : JumpSturmLiouville) (lam lamt Mseq Mtseq : ℕ → ℂ)
    (xi theta : ℕ → ℝ) (n k : ℕ) (x : ℝ) :
    scaledARight L lam lamt Mseq Mtseq xi theta (n, 1) (k, 1) x =
      (kernelBRight L lam lamt Mseq Mtseq n 1 k 0 x -
        kernelBRight L lam lamt Mseq Mtseq n 1 k 1 x) * (theta k : ℂ) /
        (theta n : ℂ) := rfl

/-! ### Part 2: Exact Divisor-Free Algebraic Pairing & Reconstruction Identities -/

/-- Algorithm 3.1 Step 5 exact reconstruction (`main.tex` lines 498–499) on `[0, b]`, valid
without any `ξ_n ≠ 0` hypothesis whenever `0 < θ_n` and `ξ_n = ‖ρ_n - ρ̃_n‖ + ‖M_n - M̃_n‖ θ_n²`. -/
theorem phiPairLeft_zero_eq_scaledFLeft (L : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (htheta : ∀ k, 0 < theta k)
    (n : ℕ) (x : ℝ) :
    let lam := fun k ↦ rho k ^ 2
    let lamt := fun k ↦ rhot k ^ 2
    let xi := xiSeq rho rhot Mseq Mtseq theta
    phiPairLeft L lam lamt n 1 x = scaledFLeft L lam lamt xi theta (n, 1) x * (theta n : ℂ) ∧
      phiPairLeft L lam lamt n 0 x =
        phiPairLeft L lam lamt n 1 x +
          scaledFLeft L lam lamt xi theta (n, 0) x * ((xi n : ℂ) * (theta n : ℂ)) := by
  intro lam lamt xi
  have hθc : (theta n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htheta n).ne'
  refine ⟨?_, ?_⟩
  · simp only [scaledFLeft_one]
    exact (div_mul_cancel₀ _ hθc).symm
  · simp only [scaledFLeft_zero]
    by_cases hξ : xi n = 0
    · obtain ⟨hrho, _⟩ := eq_of_xiSeq_eq_zero (htheta n) hξ
      have hlam : lam n = lamt n := by dsimp only [lam, lamt]; rw [hrho]
      simp only [phiPairLeft_apply, zPair_zero, zPair_one, hlam, hξ, Complex.ofReal_zero,
        zero_mul, div_zero, add_zero]
    · have hξc : (xi n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      rw [div_mul_cancel₀ _ (mul_ne_zero hξc hθc)]
      ring

/-- Algorithm 3.1 Step 5 exact reconstruction (`main.tex` lines 498–499) on `[b, T]`. -/
theorem phiPairRight_zero_eq_scaledFRight (L : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (htheta : ∀ k, 0 < theta k)
    (n : ℕ) (x : ℝ) :
    let lam := fun k ↦ rho k ^ 2
    let lamt := fun k ↦ rhot k ^ 2
    let xi := xiSeq rho rhot Mseq Mtseq theta
    phiPairRight L lam lamt n 1 x = scaledFRight L lam lamt xi theta (n, 1) x * (theta n : ℂ) ∧
      phiPairRight L lam lamt n 0 x =
        phiPairRight L lam lamt n 1 x +
          scaledFRight L lam lamt xi theta (n, 0) x * ((xi n : ℂ) * (theta n : ℂ)) := by
  intro lam lamt xi
  have hθc : (theta n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htheta n).ne'
  refine ⟨?_, ?_⟩
  · simp only [scaledFRight_one]
    exact (div_mul_cancel₀ _ hθc).symm
  · simp only [scaledFRight_zero]
    by_cases hξ : xi n = 0
    · obtain ⟨hrho, _⟩ := eq_of_xiSeq_eq_zero (htheta n) hξ
      have hlam : lam n = lamt n := by dsimp only [lam, lamt]; rw [hrho]
      simp only [phiPairRight_apply, zPair_zero, zPair_one, hlam, hξ, Complex.ofReal_zero,
        zero_mul, div_zero, add_zero]
    · have hξc : (xi n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      rw [div_mul_cancel₀ _ (mul_ne_zero hξc hθc)]
      ring

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma pair_vec_0 {B00 B01 B10 B11 φ0 φ1 : ℂ} {ξn θn ξk θk : ℝ}
    (hθk : 0 < θk) (hdeg : ξk = 0 → φ0 = φ1 ∧ B00 = B01 ∧ B10 = B11) :
    ((B00 - B10) * ((ξk : ℂ) * (θk : ℂ)) / ((ξn : ℂ) * (θn : ℂ))) *
        ((φ0 - φ1) / ((ξk : ℂ) * (θk : ℂ))) +
      ((B00 - B10 - B01 + B11) * (θk : ℂ) / ((ξn : ℂ) * (θn : ℂ))) *
        (φ1 / (θk : ℂ)) =
      ((B00 * φ0 - B01 * φ1) - (B10 * φ0 - B11 * φ1)) / ((ξn : ℂ) * (θn : ℂ)) := by
  have hθkc : (θk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθk.ne'
  by_cases hξk : ξk = 0
  · obtain ⟨hφ, hB0, hB1⟩ := hdeg hξk
    rw [hξk, hφ, hB0, hB1]
    simp only [Complex.ofReal_zero, zero_mul, div_zero]
    ring
  · have hξkc : (ξk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξk
    field_simp [hξkc, hθkc]
    ring

private lemma pair_vec_1 {B10 B11 φ0 φ1 : ℂ} {θn ξk θk : ℝ}
    (hθk : 0 < θk) (hdeg : ξk = 0 → φ0 = φ1 ∧ B10 = B11) :
    (B10 * ((ξk : ℂ) * (θk : ℂ)) / (θn : ℂ)) *
        ((φ0 - φ1) / ((ξk : ℂ) * (θk : ℂ))) +
      ((B10 - B11) * (θk : ℂ) / (θn : ℂ)) * (φ1 / (θk : ℂ)) =
      (B10 * φ0 - B11 * φ1) / (θn : ℂ) := by
  have hθkc : (θk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθk.ne'
  by_cases hξk : ξk = 0
  · obtain ⟨hφ, hB1⟩ := hdeg hξk
    rw [hξk, hφ, hB1]
    simp only [Complex.ofReal_zero, zero_mul, div_zero]
    ring
  · have hξkc : (ξk : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξk
    field_simp [hξkc, hθkc]
    ring

/-- Exact `Fin 2` pairing identity for `A_{ni, k0} f_{k0} + A_{ni, k1} f_{k1}` on `[0, b]`,
valid for all `n, k : ℕ` without any `ξ ≠ 0` hypothesis. -/
theorem scaledALeft_pair_sum (L₁ L₂ : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (htheta : ∀ k, 0 < theta k)
    (n : ℕ) (i : Fin 2) (k : ℕ) (x : ℝ) :
    let lam := fun m ↦ rho m ^ 2
    let lamt := fun m ↦ rhot m ^ 2
    let xi := xiSeq rho rhot Mseq Mtseq theta
    let B := kernelBLeft L₁ lam lamt Mseq Mtseq
    let φ := phiPairLeft L₂ lam lamt
    scaledALeft L₁ lam lamt Mseq Mtseq xi theta (n, i) (k, 0) x *
        scaledFLeft L₂ lam lamt xi theta (k, 0) x +
      scaledALeft L₁ lam lamt Mseq Mtseq xi theta (n, i) (k, 1) x *
        scaledFLeft L₂ lam lamt xi theta (k, 1) x =
      if i = 0 then
        ((B n 0 k 0 x * φ k 0 x - B n 0 k 1 x * φ k 1 x) -
          (B n 1 k 0 x * φ k 0 x - B n 1 k 1 x * φ k 1 x)) /
          ((xi n : ℂ) * (theta n : ℂ))
      else
        (B n 1 k 0 x * φ k 0 x - B n 1 k 1 x * φ k 1 x) / (theta n : ℂ) := by
  intro lam lamt xi B φ
  have hdeg : xi k = 0 → φ k 0 x = φ k 1 x ∧
      B n 0 k 0 x = B n 0 k 1 x ∧ B n 1 k 0 x = B n 1 k 1 x := by
    intro hξ
    obtain ⟨hrho, hM⟩ := eq_of_xiSeq_eq_zero (htheta k) hξ
    have hlam : lam k = lamt k := by dsimp only [lam, lamt]; rw [hrho]
    exact ⟨by simp [φ, phiPairLeft_apply, hlam],
      by simp [B, kernelBLeft_apply, hlam, hM], by simp [B, kernelBLeft_apply, hlam, hM]⟩
  induction i using fin2_cases with
  | h0 => exact pair_vec_0 (htheta k) hdeg
  | h1 => exact pair_vec_1 (htheta k) fun hξ ↦ ⟨(hdeg hξ).1, (hdeg hξ).2.2⟩

/-- Exact `Fin 2` pairing identity for `A_{ni, k0} f_{k0} + A_{ni, k1} f_{k1}` on `[b, T]`. -/
theorem scaledARight_pair_sum (L₁ L₂ : JumpSturmLiouville)
    (rho rhot Mseq Mtseq : ℕ → ℂ) (theta : ℕ → ℝ) (htheta : ∀ k, 0 < theta k)
    (n : ℕ) (i : Fin 2) (k : ℕ) (x : ℝ) :
    let lam := fun m ↦ rho m ^ 2
    let lamt := fun m ↦ rhot m ^ 2
    let xi := xiSeq rho rhot Mseq Mtseq theta
    let B := kernelBRight L₁ lam lamt Mseq Mtseq
    let φ := phiPairRight L₂ lam lamt
    scaledARight L₁ lam lamt Mseq Mtseq xi theta (n, i) (k, 0) x *
        scaledFRight L₂ lam lamt xi theta (k, 0) x +
      scaledARight L₁ lam lamt Mseq Mtseq xi theta (n, i) (k, 1) x *
        scaledFRight L₂ lam lamt xi theta (k, 1) x =
      if i = 0 then
        ((B n 0 k 0 x * φ k 0 x - B n 0 k 1 x * φ k 1 x) -
          (B n 1 k 0 x * φ k 0 x - B n 1 k 1 x * φ k 1 x)) /
          ((xi n : ℂ) * (theta n : ℂ))
      else
        (B n 1 k 0 x * φ k 0 x - B n 1 k 1 x * φ k 1 x) / (theta n : ℂ) := by
  intro lam lamt xi B φ
  have hdeg : xi k = 0 → φ k 0 x = φ k 1 x ∧
      B n 0 k 0 x = B n 0 k 1 x ∧ B n 1 k 0 x = B n 1 k 1 x := by
    intro hξ
    obtain ⟨hrho, hM⟩ := eq_of_xiSeq_eq_zero (htheta k) hξ
    have hlam : lam k = lamt k := by dsimp only [lam, lamt]; rw [hrho]
    exact ⟨by simp [φ, phiPairRight_apply, hlam],
      by simp [B, kernelBRight_apply, hlam, hM], by simp [B, kernelBRight_apply, hlam, hM]⟩
  induction i using fin2_cases with
  | h0 => exact pair_vec_0 (htheta k) hdeg
  | h1 => exact pair_vec_1 (htheta k) fun hξ ↦ ⟨(hdeg hξ).1, (hdeg hξ).2.2⟩

end Papers.arxiv_2402_05697
