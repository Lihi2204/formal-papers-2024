module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quanling Deng, "Exact Eigenvalues and
   Eigenvectors for Some n-Dimensional Matrices", arXiv:2411.08239,
   https://arxiv.org/abs/2411.08239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2411_08239.GhostFolding

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Complex.Sqrt

/-!
# Alternating Tridiagonal Matrices (Sets 3 and 4)

Formalizes Sections 2.2 (`thm:set3`) and 3.1 (`thm:set4`) of Quanling Deng, *Exact Eigenvalues
and Eigenvectors for Some n-Dimensional Matrices* (`arXiv:2411.08239`), including dual odd-row
elimination (`modeAltOdd`), repaired quadratic eigenvalue formulas (`altTridiagQuadA/B/C/Disc`,
`eigValSet4Plus/Minus`, `eigValSet3Plus/Minus`), normalized and total 4-branch eigenvectors
(`eigVecSet4Norm`, `eigVecSet4`, `eigVecSet3Norm`, `eigVecSet3`), eigenpair theorems, eigenbases
under distinct block eigenvalues, block-diagonal spectrum exhaustiveness even in defective cases,
and concrete non-vacuity examples (`n = 2`, `n = 4`).

See `README.md#formalization-notes` for repaired formulas relative to \eqref{eq:set3} and
\eqref{eq:set4}.
-/

public section

namespace Papers.arxiv_2411_08239

open scoped Matrix

/-! ### 1. Dual Odd-Row Elimination (`modeAltOdd`) -/

section OddRowElimination

private def swapAltCoeffs (ξ : ℕ → ℂ) : ℕ → ℂ :=
  fun k ↦ if k = 0 then ξ 2 else if k = 1 then ξ 3 else if k = 2 then ξ 0 else ξ 1

private lemma altTridiag_apply_rev (m : ℕ) (α : ℕ → ℂ) (i q : Fin (2 * m)) :
    altTridiag (2 * m) α i q = altTridiag (2 * m) (swapAltCoeffs α) i.rev q.rev := by
  have hi := i.isLt; have hq := q.isLt
  have hpar : (i.rev.1 % 2 = 0) ↔ (i.1 % 2 ≠ 0) := by rw [Fin.val_rev]; omega
  have hadj : (i.1 + 1 = q.1 ∨ q.1 + 1 = i.1) ↔
      (i.rev.1 + 1 = q.rev.1 ∨ q.rev.1 + 1 = i.rev.1) := by
    rw [Fin.val_rev, Fin.val_rev]; omega
  simp only [altTridiag_apply, ← Fin.rev_inj (i := i) (j := q), hadj]
  by_cases hp : i.1 % 2 = 0
  · simp only [hp, hpar.not.mpr (not_not.mpr hp), ↓reduceIte, swapAltCoeffs, Nat.reduceEqDiff]
  · simp only [hp, hpar.mpr hp, ↓reduceIte, swapAltCoeffs, Nat.reduceEqDiff]

private lemma modeAltOdd_eq_modeAltEven_rev (m : ℕ) (p r : ℂ) (j : Fin m) (i : Fin (2 * m)) :
    modeAltOdd m p r (Complex.ofReal ∘ modeSet2 m j) i =
      modeAltEven m r p (Complex.ofReal ∘ modeSet1 m j) i.rev := by
  have hi := i.isLt; let k : Fin m := ⟨i.1 / 2, by omega⟩
  by_cases hev : i.1 % 2 = 0
  · rw [show i = ⟨2 * k.1, by omega⟩ from Fin.ext (by dsimp [k]; omega), modeAltOdd_apply_even,
      show (⟨2 * k.1, by omega⟩ : Fin (2 * m)).rev = ⟨2 * k.rev.1 + 1, by omega⟩ from
        Fin.ext (by simp only [Fin.val_rev]; omega), modeAltEven_apply_odd]
    simp only [Function.comp_apply, modeSet2_eq_comp_rev]
    have hcond : (0 < k.1) ↔ (k.rev.1 + 1 < m) := by rw [Fin.val_rev]; omega
    congr 1; by_cases hk0 : 0 < k.1
    · have hkr := hcond.mp hk0; simp only [hk0, ↓reduceDIte, hkr]
      rw [show (⟨k.1 - 1, by omega⟩ : Fin m).rev = ⟨k.rev.1 + 1, hkr⟩ from
        Fin.ext (by simp only [Fin.val_rev]; omega), add_comm]
    · simp only [hk0, ↓reduceDIte, mt hcond.mpr hk0, zero_add, add_zero]
  · rw [show i = ⟨2 * k.1 + 1, by omega⟩ from Fin.ext (by dsimp [k]; omega), modeAltOdd_apply_odd,
      show (⟨2 * k.1 + 1, by omega⟩ : Fin (2 * m)).rev = ⟨2 * k.rev.1, by omega⟩ from
        Fin.ext (by simp only [Fin.val_rev]; omega), modeAltEven_apply_even]
    simp only [Function.comp_apply, modeSet2_eq_comp_rev]

/-- Dual odd-row Schur reduction: `altTridiag (2 * m) α *ᵥ modeAltOdd m p r z` with
`z = Complex.ofReal ∘ modeSet2 m j` scales even and odd blocks by `(α 1 * r + α 0 * p)` and
`(α 2 * r + α 3 * c * p)` respectively. -/
theorem altTridiag_mulVec_modeAltOdd {m : ℕ} (α : ℕ → ℂ) (p r : ℂ) (j : Fin m) :
    let z : Fin m → ℂ := Complex.ofReal ∘ modeSet2 m j
    let c : ℂ := (altTridiagSchurCoeff m j : ℂ)
    altTridiag (2 * m) α *ᵥ modeAltOdd m p r z = fun i ↦
      if i.1 % 2 = 0 then (α 1 * r + α 0 * p) *
        ((if h : 0 < i.1 / 2 then z ⟨i.1 / 2 - 1, by omega⟩ else 0) + z ⟨i.1 / 2, by omega⟩)
      else (α 2 * r + α 3 * c * p) * z ⟨i.1 / 2, by omega⟩ := by
  intro z c; ext i; have hi := i.isLt
  have hmul : (altTridiag (2 * m) α *ᵥ modeAltOdd m p r z) i =
      (altTridiag (2 * m) (swapAltCoeffs α) *ᵥ
        modeAltEven m r p (Complex.ofReal ∘ modeSet1 m j)) i.rev :=
    Fintype.sum_equiv Fin.revPerm _ _ fun q ↦ by
      dsimp only; rw [altTridiag_apply_rev, modeAltOdd_eq_modeAltEven_rev]; rfl
  rw [hmul, altTridiag_mulVec_modeAltEven]; dsimp only
  have hpar : (i.rev.1 % 2 = 0) ↔ (i.1 % 2 ≠ 0) := by rw [Fin.val_rev]; omega
  have hdiv_r : i.rev.1 / 2 = m - 1 - i.1 / 2 := by rw [Fin.val_rev]; omega
  by_cases hev : i.1 % 2 = 0
  · simp only [hev, ↓reduceIte, hpar.not.mpr (not_not.mpr hev)]
    rw [show swapAltCoeffs α 3 * r + swapAltCoeffs α 2 * p = α 1 * r + α 0 * p by
      simp [swapAltCoeffs]]
    congr 1; simp only [z, Function.comp_apply, modeSet2_eq_comp_rev]
    have hcond : (0 < i.1 / 2) ↔ (i.rev.1 / 2 + 1 < m) := by omega
    rw [show (⟨i.rev.1 / 2, by omega⟩ : Fin m) = (⟨i.1 / 2, by omega⟩ : Fin m).rev from
      Fin.ext (by simp only [Fin.val_rev]; omega)]
    by_cases h0 : 0 < i.1 / 2
    · have hr := hcond.mp h0; simp only [h0, ↓reduceDIte, hr]
      rw [show (⟨i.1 / 2 - 1, by omega⟩ : Fin m).rev = ⟨i.rev.1 / 2 + 1, hr⟩ from
        Fin.ext (by simp only [Fin.val_rev]; omega), add_comm]
    · simp only [h0, ↓reduceDIte, mt hcond.mpr h0, zero_add, add_zero]
  · simp only [hev, ↓reduceIte, hpar.mpr hev]
    rw [show swapAltCoeffs α 0 * r + swapAltCoeffs α 1 * c * p = α 2 * r + α 3 * c * p by
      simp [swapAltCoeffs]]
    congr 1; simp only [z, Function.comp_apply, modeSet2_eq_comp_rev]
    congr 2; exact Fin.ext (by simp only [Fin.val_rev]; omega)

end OddRowElimination

/-! ### 2. Repaired Quadratic Eigenvalues and Schur Polynomial Identity -/

section QuadraticEigenvalues

/-- Quadratic leading coefficient `A_j = β₀ β₂ - c_j β₁ β₃` for Sets 3 and 4. -/
@[expose] noncomputable def altTridiagQuadA (m : ℕ) (β : ℕ → ℂ) (j : Fin m) : ℂ :=
  β 0 * β 2 - (altTridiagSchurCoeff m j : ℂ) * β 1 * β 3

/-- Definitional expansion of `altTridiagQuadA`. -/
theorem altTridiagQuadA_def (m : ℕ) (β : ℕ → ℂ) (j : Fin m) :
    altTridiagQuadA m β j = β 0 * β 2 - (altTridiagSchurCoeff m j : ℂ) * β 1 * β 3 := rfl

/-- Repaired linear coefficient `B_j = α₀ β₂ + α₂ β₀ - c_j (α₁ β₃ + α₃ β₁)` for Sets 3 & 4. -/
@[expose] noncomputable def altTridiagQuadB (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : ℂ :=
  α 0 * β 2 + α 2 * β 0 - (altTridiagSchurCoeff m j : ℂ) * (α 1 * β 3 + α 3 * β 1)

/-- Definitional expansion of `altTridiagQuadB`. -/
theorem altTridiagQuadB_def (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : altTridiagQuadB m α β j =
    α 0 * β 2 + α 2 * β 0 - (altTridiagSchurCoeff m j : ℂ) * (α 1 * β 3 + α 3 * β 1) := rfl

/-- Repaired constant coefficient `C_j = α₀ α₂ - c_j α₁ α₃` for Sets 3 and 4. -/
@[expose] noncomputable def altTridiagQuadC (m : ℕ) (α : ℕ → ℂ) (j : Fin m) : ℂ :=
  α 0 * α 2 - (altTridiagSchurCoeff m j : ℂ) * α 1 * α 3

/-- Definitional expansion of `altTridiagQuadC`. -/
theorem altTridiagQuadC_def (m : ℕ) (α : ℕ → ℂ) (j : Fin m) :
    altTridiagQuadC m α j = α 0 * α 2 - (altTridiagSchurCoeff m j : ℂ) * α 1 * α 3 := rfl

/-- Discriminant `B_j^2 - 4 A_j C_j` of the Set 3 / Set 4 quadratic characteristic polynomial. -/
@[expose] noncomputable def altTridiagQuadDisc (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : ℂ :=
  altTridiagQuadB m α β j ^ 2 - 4 * altTridiagQuadA m β j * altTridiagQuadC m α j

/-- Definitional expansion of `altTridiagQuadDisc`. -/
theorem altTridiagQuadDisc_def (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : altTridiagQuadDisc m α β j =
    altTridiagQuadB m α β j ^ 2 - 4 * altTridiagQuadA m β j * altTridiagQuadC m α j := rfl

/-- Repaired `+`-branch eigenvalue formula for Corollary 3.1 (Set 4). -/
@[expose] noncomputable def eigValSet4Plus (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : ℂ :=
  (altTridiagQuadB m α β j + Complex.sqrt (altTridiagQuadDisc m α β j)) /
    (2 * altTridiagQuadA m β j)

/-- Definitional expansion of `eigValSet4Plus`. -/
theorem eigValSet4Plus_def (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : eigValSet4Plus m α β j =
    (altTridiagQuadB m α β j + Complex.sqrt (altTridiagQuadDisc m α β j)) /
      (2 * altTridiagQuadA m β j) := rfl

/-- Repaired `-`-branch eigenvalue formula for Corollary 3.1 (Set 4). -/
@[expose] noncomputable def eigValSet4Minus (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : ℂ :=
  (altTridiagQuadB m α β j - Complex.sqrt (altTridiagQuadDisc m α β j)) /
    (2 * altTridiagQuadA m β j)

/-- Definitional expansion of `eigValSet4Minus`. -/
theorem eigValSet4Minus_def (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : eigValSet4Minus m α β j =
    (altTridiagQuadB m α β j - Complex.sqrt (altTridiagQuadDisc m α β j)) /
      (2 * altTridiagQuadA m β j) := rfl

/-- Invertibility of `altTridiag (2 * m) β` guarantees `altTridiagQuadA m β j ≠ 0`. -/
theorem altTridiagQuadA_ne_zero_of_isUnit {m : ℕ} {β : ℕ → ℂ}
    (hB : IsUnit (altTridiag (2 * m) β)) (j : Fin m) : altTridiagQuadA m β j ≠ 0 :=
  altTridiag_quad_coeff_ne_zero_of_isUnit hB j

/-- Distinct branches `eigValSet4Plus` and `eigValSet4Minus` force `altTridiagQuadA ≠ 0`. -/
theorem altTridiagQuadA_ne_zero_of_eigVal_ne {m : ℕ} {α β : ℕ → ℂ} {j : Fin m}
    (hsep : eigValSet4Plus m α β j ≠ eigValSet4Minus m α β j) : altTridiagQuadA m β j ≠ 0 :=
  fun hA0 ↦ hsep <| by
    rw [eigValSet4Plus_def, eigValSet4Minus_def, hA0, mul_zero, div_zero, div_zero]

/-- Algebraic expansion of `(α₀ - μ β₀)(α₂ - μ β₂) - c_j (α₁ - μ β₁)(α₃ - μ β₃)`. -/
theorem altTridiagQuad_det_eq (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) (μ : ℂ) :
    (α 0 - μ * β 0) * (α 2 - μ * β 2) -
        (altTridiagSchurCoeff m j : ℂ) * (α 1 - μ * β 1) * (α 3 - μ * β 3) =
      altTridiagQuadA m β j * (μ * μ) + (-altTridiagQuadB m α β j) * μ +
        altTridiagQuadC m α j := by
  rw [altTridiagQuadA_def, altTridiagQuadB_def, altTridiagQuadC_def]; ring

/-- When `altTridiagQuadA m β j ≠ 0`, `μ` annihilates the `2 × 2` Schur determinant iff `μ`
equals `eigValSet4Plus` or `eigValSet4Minus`. -/
theorem altTridiagQuad_root_iff {m : ℕ} {α β : ℕ → ℂ} {j : Fin m}
    (hA : altTridiagQuadA m β j ≠ 0) (μ : ℂ) :
    (α 0 - μ * β 0) * (α 2 - μ * β 2) -
        (altTridiagSchurCoeff m j : ℂ) * (α 1 - μ * β 1) * (α 3 - μ * β 3) = 0 ↔
      μ = eigValSet4Plus m α β j ∨ μ = eigValSet4Minus m α β j := by
  rw [altTridiagQuad_det_eq]
  have hs : discrim (altTridiagQuadA m β j) (-altTridiagQuadB m α β j) (altTridiagQuadC m α j) =
      Complex.sqrt (altTridiagQuadDisc m α β j) * Complex.sqrt (altTridiagQuadDisc m α β j) := by
    rw [discrim, altTridiagQuadDisc_def, ← sq, Complex.sq_sqrt]; ring
  rw [quadratic_eq_zero_iff hA hs, eigValSet4Plus_def, eigValSet4Minus_def]; simp only [neg_neg]

/-- Both `eigValSet4Plus` and `eigValSet4Minus` annihilate the `2 × 2` Schur determinant when
`altTridiagQuadA m β j ≠ 0`. -/
theorem eigValSet4_det_eq_zero_of_quadA_ne_zero {m : ℕ} {α β : ℕ → ℂ} {j : Fin m}
    (hA : altTridiagQuadA m β j ≠ 0) :
    ((α 0 - eigValSet4Plus m α β j * β 0) * (α 2 - eigValSet4Plus m α β j * β 2) -
      (altTridiagSchurCoeff m j : ℂ) * (α 1 - eigValSet4Plus m α β j * β 1) *
        (α 3 - eigValSet4Plus m α β j * β 3) = 0) ∧
    ((α 0 - eigValSet4Minus m α β j * β 0) * (α 2 - eigValSet4Minus m α β j * β 2) -
      (altTridiagSchurCoeff m j : ℂ) * (α 1 - eigValSet4Minus m α β j * β 1) *
        (α 3 - eigValSet4Minus m α β j * β 3) = 0) :=
  ⟨(altTridiagQuad_root_iff hA _).mpr (Or.inl rfl), (altTridiagQuad_root_iff hA _).mpr (Or.inr rfl)⟩

/-- Repaired `+`-branch eigenvalue formula for Theorem 2.3 (Set 3, `ξ 3 = ξ 1`). -/
@[expose] noncomputable def eigValSet3Plus (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : ℂ :=
  eigValSet4Plus m (fun k ↦ if k = 3 then α 1 else α k) (fun k ↦ if k = 3 then β 1 else β k) j

/-- Definitional expansion of `eigValSet3Plus`. -/
theorem eigValSet3Plus_def (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : eigValSet3Plus m α β j =
    eigValSet4Plus m (fun k ↦ if k = 3 then α 1 else α k)
      (fun k ↦ if k = 3 then β 1 else β k) j := rfl

/-- Simplified symmetric quadratic formula for `eigValSet3Plus`. -/
theorem eigValSet3Plus_eq (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) :
    let c : ℂ := (altTridiagSchurCoeff m j : ℂ); let a₂ := β 0 * β 2 - c * β 1 ^ 2
    let b₂ := α 0 * β 2 + α 2 * β 0 - 2 * c * α 1 * β 1; let c₂ := α 0 * α 2 - c * α 1 ^ 2
    eigValSet3Plus m α β j = (b₂ + Complex.sqrt (b₂ ^ 2 - 4 * a₂ * c₂)) / (2 * a₂) := by
  dsimp only; rw [eigValSet3Plus_def, eigValSet4Plus_def, altTridiagQuadDisc_def,
    altTridiagQuadA_def, altTridiagQuadB_def, altTridiagQuadC_def]
  simp only [↓reduceIte, Nat.reduceEqDiff]; ring_nf

/-- Repaired `-`-branch eigenvalue formula for Theorem 2.3 (Set 3, `ξ 3 = ξ 1`). -/
@[expose] noncomputable def eigValSet3Minus (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : ℂ :=
  eigValSet4Minus m (fun k ↦ if k = 3 then α 1 else α k) (fun k ↦ if k = 3 then β 1 else β k) j

/-- Definitional expansion of `eigValSet3Minus`. -/
theorem eigValSet3Minus_def (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) : eigValSet3Minus m α β j =
    eigValSet4Minus m (fun k ↦ if k = 3 then α 1 else α k)
      (fun k ↦ if k = 3 then β 1 else β k) j := rfl

/-- Simplified symmetric quadratic formula for `eigValSet3Minus`. -/
theorem eigValSet3Minus_eq (m : ℕ) (α β : ℕ → ℂ) (j : Fin m) :
    let c : ℂ := (altTridiagSchurCoeff m j : ℂ); let a₂ := β 0 * β 2 - c * β 1 ^ 2
    let b₂ := α 0 * β 2 + α 2 * β 0 - 2 * c * α 1 * β 1; let c₂ := α 0 * α 2 - c * α 1 ^ 2
    eigValSet3Minus m α β j = (b₂ - Complex.sqrt (b₂ ^ 2 - 4 * a₂ * c₂)) / (2 * a₂) := by
  dsimp only; rw [eigValSet3Minus_def, eigValSet4Minus_def, altTridiagQuadDisc_def,
    altTridiagQuadA_def, altTridiagQuadB_def, altTridiagQuadC_def]
  simp only [↓reduceIte, Nat.reduceEqDiff]; ring_nf

end QuadraticEigenvalues

/-! ### 3. Generic Normalized and Total 4-Branch Eigenvectors -/

section Eigenvectors

/-- Generic normalized eigenvector for Set 4 (repaired `\eqref{eq:set4}` keeping `λ` in
`α₃ - λ β₃`), valid whenever `β₂ λ - α₂ ≠ 0`. -/
@[expose] noncomputable def eigVecSet4Norm (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    Fin (2 * m) → ℂ :=
  modeAltEven m C (C * (α 3 - lam * β 3) / (β 2 * lam - α 2)) (Complex.ofReal ∘ modeSet1 m j)

/-- Definitional expansion of `eigVecSet4Norm`. -/
theorem eigVecSet4Norm_def (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    eigVecSet4Norm m α β C lam j = modeAltEven m C
      (C * (α 3 - lam * β 3) / (β 2 * lam - α 2)) (Complex.ofReal ∘ modeSet1 m j) := rfl

/-- Even-index entry of `eigVecSet4Norm`. -/
@[simp, grind =]
theorem eigVecSet4Norm_apply_even (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j k : Fin m) :
    eigVecSet4Norm m α β C lam j ⟨2 * k.1, by omega⟩ = C * (modeSet1 m j k : ℂ) := by
  rw [eigVecSet4Norm_def, modeAltEven_apply_even, Function.comp_apply]

/-- Odd-index entry of `eigVecSet4Norm`. -/
@[simp, grind =]
theorem eigVecSet4Norm_apply_odd (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j k : Fin m) :
    eigVecSet4Norm m α β C lam j ⟨2 * k.1 + 1, by omega⟩ =
      (C * (α 3 - lam * β 3) / (β 2 * lam - α 2)) * ((modeSet1 m j k : ℂ) +
        if h : k.1 + 1 < m then (modeSet1 m j ⟨k.1 + 1, h⟩ : ℂ) else 0) := by
  rw [eigVecSet4Norm_def, modeAltEven_apply_odd]; rfl

/-- `eigVecSet4Norm` is nonzero whenever `C ≠ 0`. -/
theorem eigVecSet4Norm_ne_zero {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (lam : ℂ)
    (j : Fin m) : eigVecSet4Norm m α β C lam j ≠ 0 :=
  modeAltEven_ne_zero (Or.inl hC) (ofReal_comp_modeSet1_ne_zero m j)

/-- Total 4-branch `(u, v)` pair for `eigVecSet4`, coinciding with `eigVecSet4Norm` when
`β₂ λ - α₂ ≠ 0` and falling back cleanly when `β₂ λ - α₂ = 0`. -/
@[expose] noncomputable def eigVecSet4Coeffs (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    ℂ × ℂ :=
  if β 2 * lam - α 2 ≠ 0 then (C, C * (α 3 - lam * β 3) / (β 2 * lam - α 2))
  else if α 1 - lam * β 1 ≠ 0 then
    (C, -C * (α 0 - lam * β 0) / ((altTridiagSchurCoeff m j : ℂ) * (α 1 - lam * β 1)))
  else if α 3 - lam * β 3 ≠ 0 ∨ α 0 - lam * β 0 ≠ 0 then (0, C)
  else (C, 0)

/-- Definitional expansion of `eigVecSet4Coeffs`. -/
theorem eigVecSet4Coeffs_def (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    eigVecSet4Coeffs m α β C lam j =
      if β 2 * lam - α 2 ≠ 0 then (C, C * (α 3 - lam * β 3) / (β 2 * lam - α 2))
      else if α 1 - lam * β 1 ≠ 0 then
        (C, -C * (α 0 - lam * β 0) / ((altTridiagSchurCoeff m j : ℂ) * (α 1 - lam * β 1)))
      else if α 3 - lam * β 3 ≠ 0 ∨ α 0 - lam * β 0 ≠ 0 then (0, C)
      else (C, 0) := rfl

/-- At least one entry of `eigVecSet4Coeffs` is nonzero whenever `C ≠ 0`. -/
theorem eigVecSet4Coeffs_ne_zero {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (lam : ℂ)
    (j : Fin m) :
    (eigVecSet4Coeffs m α β C lam j).1 ≠ 0 ∨ (eigVecSet4Coeffs m α β C lam j).2 ≠ 0 := by
  rw [eigVecSet4Coeffs_def]; split_ifs <;> simp [hC]

/-- Under `β₂ λ - α₂ ≠ 0`, `eigVecSet4Coeffs` equals the generic normalized pair. -/
theorem eigVecSet4Coeffs_of_ne_zero {m : ℕ} (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m)
    (h : β 2 * lam - α 2 ≠ 0) :
    eigVecSet4Coeffs m α β C lam j = (C, C * (α 3 - lam * β 3) / (β 2 * lam - α 2)) := by
  rw [eigVecSet4Coeffs_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- When `det P_j(λ) = 0`, `eigVecSet4Coeffs` lies in `ker P_j(λ)`. -/
theorem eigVecSet4Coeffs_solves {m : ℕ} {α β : ℕ → ℂ} (C : ℂ) {lam : ℂ} {j : Fin m}
    (hdet : (α 0 - lam * β 0) * (α 2 - lam * β 2) -
      (altTridiagSchurCoeff m j : ℂ) * (α 1 - lam * β 1) * (α 3 - lam * β 3) = 0) :
    let c : ℂ := (altTridiagSchurCoeff m j : ℂ); let uv := eigVecSet4Coeffs m α β C lam j
    (α 0 - lam * β 0) * uv.1 + (α 1 - lam * β 1) * c * uv.2 = 0 ∧
    (α 3 - lam * β 3) * uv.1 + (α 2 - lam * β 2) * uv.2 = 0 := by
  dsimp only; rw [eigVecSet4Coeffs_def]; split_ifs with h2 h1 h30
  · have hm := div_mul_cancel₀ (C * (α 3 - lam * β 3)) h2
    exact ⟨mul_right_cancel₀ h2 (by
        linear_combination -C * hdet + (α 1 - lam * β 1) * (altTridiagSchurCoeff m j : ℂ) * hm),
      mul_right_cancel₀ h2 (by linear_combination (α 2 - lam * β 2) * hm)⟩
  · have hc := Complex.ofReal_ne_zero.mpr (altTridiagSchurCoeff_pos m j).ne'
    have h2eq : α 2 - lam * β 2 = 0 := by push Not at h2; linear_combination -h2
    rw [h2eq] at hdet
    have h3eq : α 3 - lam * β 3 = 0 :=
      (mul_eq_zero.mp (by linear_combination -hdet)).resolve_left (mul_ne_zero hc h1)
    have hd := mul_ne_zero hc h1
    have hm := div_mul_cancel₀ (-C * (α 0 - lam * β 0)) hd
    exact ⟨mul_right_cancel₀ hd (by
        linear_combination (α 1 - lam * β 1) * (altTridiagSchurCoeff m j : ℂ) * hm),
      by rw [h3eq, h2eq]; ring⟩
  · push Not at h2 h1; simp [h1, show α 2 - lam * β 2 = 0 by linear_combination -h2]
  · push Not at h2 h1 h30; simp [h30.1, h30.2, show α 2 - lam * β 2 = 0 by linear_combination -h2]

/-- Total 4-branch eigenvector for Corollary 3.1 (Set 4). -/
@[expose] noncomputable def eigVecSet4 (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    Fin (2 * m) → ℂ :=
  let uv := eigVecSet4Coeffs m α β C lam j
  modeAltEven m uv.1 uv.2 (Complex.ofReal ∘ modeSet1 m j)

/-- Definitional expansion of `eigVecSet4`. -/
theorem eigVecSet4_def (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    eigVecSet4 m α β C lam j = modeAltEven m (eigVecSet4Coeffs m α β C lam j).1
      (eigVecSet4Coeffs m α β C lam j).2 (Complex.ofReal ∘ modeSet1 m j) := rfl

/-- Even-index entry of `eigVecSet4`. -/
@[simp, grind =]
theorem eigVecSet4_apply_even (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j k : Fin m) :
    eigVecSet4 m α β C lam j ⟨2 * k.1, by omega⟩ =
      (eigVecSet4Coeffs m α β C lam j).1 * (modeSet1 m j k : ℂ) := by
  rw [eigVecSet4_def, modeAltEven_apply_even, Function.comp_apply]

/-- Odd-index entry of `eigVecSet4`. -/
@[simp, grind =]
theorem eigVecSet4_apply_odd (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j k : Fin m) :
    eigVecSet4 m α β C lam j ⟨2 * k.1 + 1, by omega⟩ =
      (eigVecSet4Coeffs m α β C lam j).2 * ((modeSet1 m j k : ℂ) +
        if h : k.1 + 1 < m then (modeSet1 m j ⟨k.1 + 1, h⟩ : ℂ) else 0) := by
  rw [eigVecSet4_def, modeAltEven_apply_odd]; rfl

/-- Under `β₂ λ - α₂ ≠ 0`, `eigVecSet4` equals `eigVecSet4Norm`. -/
theorem eigVecSet4_eq_norm {m : ℕ} (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m)
    (h : β 2 * lam - α 2 ≠ 0) : eigVecSet4 m α β C lam j = eigVecSet4Norm m α β C lam j := by
  rw [eigVecSet4_def, eigVecSet4Norm_def, eigVecSet4Coeffs_of_ne_zero α β C lam j h]

/-- `eigVecSet4` is always nonzero whenever `C ≠ 0`. -/
theorem eigVecSet4_ne_zero {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (lam : ℂ) (j : Fin m) :
    eigVecSet4 m α β C lam j ≠ 0 :=
  modeAltEven_ne_zero (eigVecSet4Coeffs_ne_zero α β hC lam j) (ofReal_comp_modeSet1_ne_zero m j)

/-- `eigVecSet4` solves the Set 4 GMEVP whenever `det P_j(λ) = 0`. -/
theorem altTridiag_mulVec_eigVecSet4_eq {m : ℕ} {α β : ℕ → ℂ} (C : ℂ) {lam : ℂ} {j : Fin m}
    (hdet : (α 0 - lam * β 0) * (α 2 - lam * β 2) -
      (altTridiagSchurCoeff m j : ℂ) * (α 1 - lam * β 1) * (α 3 - lam * β 3) = 0) :
    altTridiag (2 * m) α *ᵥ eigVecSet4 m α β C lam j =
      lam • (altTridiag (2 * m) β *ᵥ eigVecSet4 m α β C lam j) := by
  obtain ⟨h0, h1⟩ := eigVecSet4Coeffs_solves C hdet; rw [eigVecSet4_def]; ext i
  rw [Pi.smul_apply, smul_eq_mul, altTridiag_mulVec_modeAltEven, altTridiag_mulVec_modeAltEven]
  dsimp only; by_cases hev : i.1 % 2 = 0 <;> simp only [hev, ↓reduceIte, Function.comp_apply]
  · linear_combination (modeSet1 m j ⟨i.1 / 2, by omega⟩ : ℂ) * h0
  · linear_combination ((modeSet1 m j ⟨i.1 / 2, by omega⟩ : ℂ) +
      if h : i.1 / 2 + 1 < m then (modeSet1 m j ⟨i.1 / 2 + 1, h⟩ : ℂ) else 0) * h1

/-- Generic normalized eigenvector for Theorem 2.3 (Set 3, `ξ 3 = ξ 1`). -/
@[expose] noncomputable def eigVecSet3Norm (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    Fin (2 * m) → ℂ :=
  eigVecSet4Norm m (fun k ↦ if k = 3 then α 1 else α k) (fun k ↦ if k = 3 then β 1 else β k)
    C lam j

/-- Definitional expansion of `eigVecSet3Norm`. -/
theorem eigVecSet3Norm_def (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    eigVecSet3Norm m α β C lam j = eigVecSet4Norm m (fun k ↦ if k = 3 then α 1 else α k)
      (fun k ↦ if k = 3 then β 1 else β k) C lam j := rfl

/-- Even-index entry of `eigVecSet3Norm`. -/
@[simp, grind =]
theorem eigVecSet3Norm_apply_even (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j k : Fin m) :
    eigVecSet3Norm m α β C lam j ⟨2 * k.1, by omega⟩ = C * (modeSet1 m j k : ℂ) := by
  rw [eigVecSet3Norm_def, eigVecSet4Norm_apply_even]

/-- Odd-index entry of `eigVecSet3Norm`. -/
@[simp, grind =]
theorem eigVecSet3Norm_apply_odd (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j k : Fin m) :
    eigVecSet3Norm m α β C lam j ⟨2 * k.1 + 1, by omega⟩ =
      (C * (α 1 - lam * β 1) / (β 2 * lam - α 2)) * ((modeSet1 m j k : ℂ) +
        if h : k.1 + 1 < m then (modeSet1 m j ⟨k.1 + 1, h⟩ : ℂ) else 0) := by
  rw [eigVecSet3Norm_def, eigVecSet4Norm_apply_odd]; simp

/-- `eigVecSet3Norm` is nonzero whenever `C ≠ 0`. -/
theorem eigVecSet3Norm_ne_zero {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (lam : ℂ)
    (j : Fin m) : eigVecSet3Norm m α β C lam j ≠ 0 := eigVecSet4Norm_ne_zero _ _ hC lam j

/-- Total 4-branch eigenvector for Theorem 2.3 (Set 3, `ξ 3 = ξ 1`). -/
@[expose] noncomputable def eigVecSet3 (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    Fin (2 * m) → ℂ :=
  eigVecSet4 m (fun k ↦ if k = 3 then α 1 else α k) (fun k ↦ if k = 3 then β 1 else β k) C lam j

/-- Definitional expansion of `eigVecSet3`. -/
theorem eigVecSet3_def (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m) :
    eigVecSet3 m α β C lam j = eigVecSet4 m (fun k ↦ if k = 3 then α 1 else α k)
      (fun k ↦ if k = 3 then β 1 else β k) C lam j := rfl

/-- Even-index entry of `eigVecSet3`. -/
@[simp, grind =]
theorem eigVecSet3_apply_even (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j k : Fin m) :
    eigVecSet3 m α β C lam j ⟨2 * k.1, by omega⟩ =
      (eigVecSet4Coeffs m (fun k ↦ if k = 3 then α 1 else α k)
        (fun k ↦ if k = 3 then β 1 else β k) C lam j).1 * (modeSet1 m j k : ℂ) := by
  rw [eigVecSet3_def, eigVecSet4_apply_even]

/-- Odd-index entry of `eigVecSet3`. -/
@[simp, grind =]
theorem eigVecSet3_apply_odd (m : ℕ) (α β : ℕ → ℂ) (C lam : ℂ) (j k : Fin m) :
    eigVecSet3 m α β C lam j ⟨2 * k.1 + 1, by omega⟩ =
      (eigVecSet4Coeffs m (fun k ↦ if k = 3 then α 1 else α k)
        (fun k ↦ if k = 3 then β 1 else β k) C lam j).2 * ((modeSet1 m j k : ℂ) +
        if h : k.1 + 1 < m then (modeSet1 m j ⟨k.1 + 1, h⟩ : ℂ) else 0) := by
  rw [eigVecSet3_def, eigVecSet4_apply_odd]

/-- Under `β₂ λ - α₂ ≠ 0`, `eigVecSet3` equals `eigVecSet3Norm`. -/
theorem eigVecSet3_eq_norm {m : ℕ} (α β : ℕ → ℂ) (C lam : ℂ) (j : Fin m)
    (h : β 2 * lam - α 2 ≠ 0) : eigVecSet3 m α β C lam j = eigVecSet3Norm m α β C lam j :=
  eigVecSet4_eq_norm _ _ C lam j h

/-- `eigVecSet3` is always nonzero whenever `C ≠ 0`. -/
theorem eigVecSet3_ne_zero {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0) (lam : ℂ) (j : Fin m) :
    eigVecSet3 m α β C lam j ≠ 0 := eigVecSet4_ne_zero _ _ hC lam j

/-- `eigVecSet3` solves the Set 3 GMEVP whenever `det P_j(λ) = 0`. -/
theorem altSymmTridiag_mulVec_eigVecSet3_eq {m : ℕ} {α β : ℕ → ℂ} (C : ℂ) {lam : ℂ} {j : Fin m}
    (hdet : (α 0 - lam * β 0) * (α 2 - lam * β 2) -
      (altTridiagSchurCoeff m j : ℂ) * (α 1 - lam * β 1) ^ 2 = 0) :
    altSymmTridiag (2 * m) α *ᵥ eigVecSet3 m α β C lam j =
      lam • (altSymmTridiag (2 * m) β *ᵥ eigVecSet3 m α β C lam j) := by
  rw [altSymmTridiag_def, eigVecSet3_def]
  exact altTridiag_mulVec_eigVecSet4_eq C (by
    simp only [↓reduceIte, Nat.reduceEqDiff]; linear_combination hdet)

end Eigenvectors

/-! ### 4. Set 4 Theorems, Eigenbasis, and Block-Diagonal Exhaustiveness -/

section Set4Theorems

private lemma hasEigenvector_inv_mul_of_mulVec_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hB : IsUnit B) {μ : ℂ} {x : Fin n → ℂ} (hx0 : x ≠ 0) (heq : A *ᵥ x = μ • (B *ᵥ x)) :
    Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) μ x := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  refine ⟨?_, hx0⟩; have hBdet := (Matrix.isUnit_iff_isUnit_det B).1 hB
  calc (B⁻¹ * A) *ᵥ x = B⁻¹ *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x B⁻¹ A).symm
    _ = μ • ((B⁻¹ * B) *ᵥ x) := by rw [heq, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = μ • x := by rw [Matrix.nonsing_inv_mul B hBdet, Matrix.one_mulVec]

/-- Corollary 3.1 (Set 4) for `n = 2 * m`. -/
theorem thm_set4_two_mul {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hB : IsUnit (altTridiag (2 * m) β)) (j : Fin m) :
    let A := altTridiag (2 * m) α; let B := altTridiag (2 * m) β
    let lam₁ := eigValSet4Plus m α β j; let lam₂ := eigValSet4Minus m α β j
    let x₁ := eigVecSet4 m α β C lam₁ j; let x₂ := eigVecSet4 m α β C lam₂ j
    (A *ᵥ x₁ = lam₁ • (B *ᵥ x₁) ∧ x₁ ≠ 0 ∧
      Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₁ x₁) ∧
    (A *ᵥ x₂ = lam₂ • (B *ᵥ x₂) ∧ x₂ ≠ 0 ∧
      Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₂ x₂) := by
  have hdet := eigValSet4_det_eq_zero_of_quadA_ne_zero (α := α)
    (altTridiagQuadA_ne_zero_of_isUnit hB j)
  have hm1 := altTridiag_mulVec_eigVecSet4_eq C hdet.1
  have hm2 := altTridiag_mulVec_eigVecSet4_eq C hdet.2
  have hx1 := eigVecSet4_ne_zero α β hC (eigValSet4Plus m α β j) j
  have hx2 := eigVecSet4_ne_zero α β hC (eigValSet4Minus m α β j) j
  exact ⟨⟨hm1, hx1, hasEigenvector_inv_mul_of_mulVec_eq hB hx1 hm1⟩,
    ⟨hm2, hx2, hasEigenvector_inv_mul_of_mulVec_eq hB hx2 hm2⟩⟩

private lemma thm_set4_aux {n m : ℕ} (hnm : n = 2 * m) (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hB : IsUnit (altTridiag n β)) (j : Fin m) :
    let A := altTridiag n α; let B := altTridiag n β
    let x₁ := eigVecSet4 m α β C (eigValSet4Plus m α β j) j ∘ Fin.cast hnm
    let x₂ := eigVecSet4 m α β C (eigValSet4Minus m α β j) j ∘ Fin.cast hnm
    (A *ᵥ x₁ = eigValSet4Plus m α β j • (B *ᵥ x₁) ∧ x₁ ≠ 0 ∧
      Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) (eigValSet4Plus m α β j) x₁) ∧
    (A *ᵥ x₂ = eigValSet4Minus m α β j • (B *ᵥ x₂) ∧ x₂ ≠ 0 ∧
      Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) (eigValSet4Minus m α β j) x₂) := by
  subst hnm; simpa using thm_set4_two_mul α β hC hB j

/-- Corollary 3.1 (Set 4) for any even `n ≥ 2`. -/
theorem thm_set4 {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (α β : ℕ → ℂ) {C : ℂ}
    (hC : C ≠ 0) (hB : IsUnit (altTridiag n β)) :
    let m := n / 2; let A := altTridiag n α; let B := altTridiag n β
    0 < m ∧ ∀ j : Fin m,
      let lam₁ := eigValSet4Plus m α β j; let lam₂ := eigValSet4Minus m α β j
      let cast : Fin n → Fin (2 * m) := Fin.cast (Nat.mul_div_cancel' heven.two_dvd).symm
      let x₁ : Fin n → ℂ := eigVecSet4 m α β C lam₁ j ∘ cast
      let x₂ : Fin n → ℂ := eigVecSet4 m α β C lam₂ j ∘ cast
      (A *ᵥ x₁ = lam₁ • (B *ᵥ x₁) ∧ x₁ ≠ 0 ∧
        Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₁ x₁) ∧
      (A *ᵥ x₂ = lam₂ • (B *ᵥ x₂) ∧ x₂ ≠ 0 ∧
        Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₂ x₂) :=
  ⟨Nat.div_pos hn two_pos, fun j ↦ thm_set4_aux _ α β hC hB j⟩

/-- Generic Set 4 theorem recovering `eigVecSet4Norm` whenever `β₂ λ - α₂ ≠ 0`. -/
theorem thm_set4_generic {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hB : IsUnit (altTridiag (2 * m) β)) (j : Fin m) :
    let A := altTridiag (2 * m) α; let B := altTridiag (2 * m) β
    let lam₁ := eigValSet4Plus m α β j; let lam₂ := eigValSet4Minus m α β j
    (β 2 * lam₁ - α 2 ≠ 0 → let x₁ := eigVecSet4Norm m α β C lam₁ j
      A *ᵥ x₁ = lam₁ • (B *ᵥ x₁) ∧ x₁ ≠ 0 ∧
        Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₁ x₁) ∧
    (β 2 * lam₂ - α 2 ≠ 0 → let x₂ := eigVecSet4Norm m α β C lam₂ j
      A *ᵥ x₂ = lam₂ • (B *ᵥ x₂) ∧ x₂ ≠ 0 ∧
        Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₂ x₂) :=
  let hm := thm_set4_two_mul α β hC hB j
  ⟨fun h1 ↦ (eigVecSet4_eq_norm α β C _ j h1) ▸ hm.1,
    fun h2 ↦ (eigVecSet4_eq_norm α β C _ j h2) ▸ hm.2⟩

private noncomputable def altTridiagEvenMode (m : ℕ) (j : Fin m) : Fin (2 * m) → ℂ :=
  modeAltEven m 1 0 (Complex.ofReal ∘ modeSet1 m j)

private noncomputable def altTridiagOddMode (m : ℕ) (j : Fin m) : Fin (2 * m) → ℂ :=
  modeAltEven m 0 1 (Complex.ofReal ∘ modeSet1 m j)

private lemma modeAltEven_eq_smul_add_smul (m : ℕ) (u v : ℂ) (y : Fin m → ℂ) :
    modeAltEven m u v y = u • modeAltEven m 1 0 y + v • modeAltEven m 0 1 y := by
  ext i; simp only [modeAltEven_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma twoByTwo_eq_zero {a₀₀ a₀₁ a₁₀ a₁₁ u v : ℂ} (hdet : a₀₀ * a₁₁ - a₀₁ * a₁₀ ≠ 0)
    (h0 : a₀₀ * u + a₀₁ * v = 0) (h1 : a₁₀ * u + a₁₁ * v = 0) : u = 0 ∧ v = 0 :=
  ⟨(mul_eq_zero.mp (by linear_combination a₁₁ * h0 - a₀₁ * h1 :
      (a₀₀ * a₁₁ - a₀₁ * a₁₀) * u = 0)).resolve_left hdet,
   (mul_eq_zero.mp (by linear_combination a₀₀ * h1 - a₁₀ * h0 :
      (a₀₀ * a₁₁ - a₀₁ * a₁₀) * v = 0)).resolve_left hdet⟩

private lemma twoByTwo_det_eq_zero {a₀₀ a₀₁ a₁₀ a₁₁ u v : ℂ} (huv : u ≠ 0 ∨ v ≠ 0)
    (h0 : a₀₀ * u + a₀₁ * v = 0) (h1 : a₁₀ * u + a₁₁ * v = 0) : a₀₀ * a₁₁ - a₀₁ * a₁₀ = 0 := by
  by_contra hd; rcases twoByTwo_eq_zero hd h0 h1 with ⟨rfl, rfl⟩; simp at huv

private lemma linearIndependent_altTridiag_blockBasis (m : ℕ) :
    LinearIndependent ℂ (Sum.elim (altTridiagEvenMode m) (altTridiagOddMode m)) := by
  have hli := (Fintype.linearIndependent_iff).mp (linearIndependent_ofReal_modeSet1 m)
  rw [Fintype.linearIndependent_iff]; intro c hc
  let a := fun j ↦ c (Sum.inl j); let b := fun j ↦ c (Sum.inr j)
  have hc' : (∑ j : Fin m, a j • altTridiagEvenMode m j) +
      ∑ j : Fin m, b j • altTridiagOddMode m j = 0 := by
    simpa [Fintype.sum_sum_type, a, b] using hc
  have ha : ∀ j : Fin m, a j = 0 := hli a <| funext fun k ↦ by
    have hk := congr_fun hc' ⟨2 * k.1, by omega⟩
    simpa [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, altTridiagEvenMode,
      altTridiagOddMode, Function.comp_apply] using hk
  have hb0 : modeAltEven m 0 1 (∑ j : Fin m, b j • (Complex.ofReal ∘ modeSet1 m j)) = 0 := by
    rw [Finset.sum_eq_zero (fun j _ ↦ by rw [ha j, zero_smul]), zero_add] at hc'
    rw [← hc']; ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, altTridiagOddMode, modeAltEven_def]
    split_ifs <;> simp [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  have hb : ∀ j : Fin m, b j = 0 := hli b <| by
    by_contra hy0; exact modeAltEven_ne_zero (Or.inr one_ne_zero) hy0 hb0
  intro s; rcases s with j | j <;> [exact ha j; exact hb j]

private noncomputable def altTridiagBlockBasis (m : ℕ) :
    Module.Basis (Fin m ⊕ Fin m) ℂ (Fin (2 * m) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (Sum.elim (altTridiagEvenMode m) (altTridiagOddMode m))
    (linearIndependent_altTridiag_blockBasis m) (by simp; ring)

private lemma altTridiag_mulVec_block_decomp {m : ℕ} (ξ : ℕ → ℂ) (u v : Fin m → ℂ) :
    let x := ∑ j : Fin m, (u j • altTridiagEvenMode m j + v j • altTridiagOddMode m j)
    altTridiag (2 * m) ξ *ᵥ x = ∑ j : Fin m,
      ((ξ 0 * u j + ξ 1 * (altTridiagSchurCoeff m j : ℂ) * v j) • altTridiagEvenMode m j +
        (ξ 3 * u j + ξ 2 * v j) • altTridiagOddMode m j) := by
  intro x; rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show u j • altTridiagEvenMode m j + v j • altTridiagOddMode m j =
      modeAltEven m (u j) (v j) (Complex.ofReal ∘ modeSet1 m j) from
    (modeAltEven_eq_smul_add_smul m (u j) (v j) _).symm, altTridiag_mulVec_modeAltEven]
  exact modeAltEven_eq_smul_add_smul m _ _ _

private lemma altTridiag_block_coords {m : ℕ} (x : Fin (2 * m) → ℂ) :
    ∃ u v : Fin m → ℂ,
      (x = ∑ j : Fin m, (u j • altTridiagEvenMode m j + v j • altTridiagOddMode m j)) ∧
      (x ≠ 0 → ∃ j : Fin m, u j ≠ 0 ∨ v j ≠ 0) := by
  let B := altTridiagBlockBasis m
  let u := fun j ↦ B.repr x (Sum.inl j); let v := fun j ↦ B.repr x (Sum.inr j)
  have hx :
      x = ∑ j : Fin m, (u j • altTridiagEvenMode m j + v j • altTridiagOddMode m j) := by
    have hs := B.sum_repr x; rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at hs
    simpa [B, altTridiagBlockBasis, coe_basisOfLinearIndependentOfCardEqFinrank', u, v]
      using hs.symm
  refine ⟨u, v, hx, fun hx0 ↦ ?_⟩; by_contra hall; push Not at hall; apply hx0; rw [hx]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [(hall j).1, (hall j).2, zero_smul, zero_smul, add_zero]

private lemma altTridiag_block_sub_mulVec_eq_zero {m : ℕ} (α β : ℕ → ℂ) (μ : ℂ)
    {u v : Fin m → ℂ}
    (hdiff : altTridiag (2 * m) α *ᵥ
        (∑ j : Fin m, (u j • altTridiagEvenMode m j + v j • altTridiagOddMode m j)) -
        μ • (altTridiag (2 * m) β *ᵥ
        (∑ j : Fin m, (u j • altTridiagEvenMode m j + v j • altTridiagOddMode m j))) = 0)
    (j : Fin m) :
    (α 0 - μ * β 0) * u j + ((α 1 - μ * β 1) * (altTridiagSchurCoeff m j : ℂ)) * v j = 0 ∧
    (α 3 - μ * β 3) * u j + (α 2 - μ * β 2) * v j = 0 := by
  rw [altTridiag_mulVec_block_decomp, altTridiag_mulVec_block_decomp, Finset.smul_sum,
    ← Finset.sum_sub_distrib] at hdiff
  have hli := (Fintype.linearIndependent_iff).mp (linearIndependent_altTridiag_blockBasis m)
  let coeff : Fin m ⊕ Fin m → ℂ := Sum.elim
    (fun k ↦ (α 0 - μ * β 0) * u k + ((α 1 - μ * β 1) * (altTridiagSchurCoeff m k : ℂ)) * v k)
    (fun k ↦ (α 3 - μ * β 3) * u k + (α 2 - μ * β 2) * v k)
  have hcoef : coeff = 0 := funext <| hli coeff <| by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← hdiff]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [coeff, Sum.elim_inl, Sum.elim_inr]; module
  exact ⟨congr_fun hcoef (Sum.inl j), congr_fun hcoef (Sum.inr j)⟩

/-- Invertibility characterization for `altTridiag (2 * m) β`: `B` is invertible if and only if
`altTridiagQuadA m β j ≠ 0` for all `j : Fin m`. -/
theorem isUnit_altTridiag_iff_forall_quadA_ne_zero {m : ℕ} {β : ℕ → ℂ} :
    IsUnit (altTridiag (2 * m) β) ↔ ∀ j : Fin m, altTridiagQuadA m β j ≠ 0 := by
  refine ⟨fun hB j ↦ altTridiagQuadA_ne_zero_of_isUnit hB j, fun hA ↦ ?_⟩
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro x y hxy
  obtain ⟨u, v, hrepr, _⟩ := altTridiag_block_coords (x - y)
  have hdiff : altTridiag (2 * m) β *ᵥ
      (∑ j, (u j • altTridiagEvenMode m j + v j • altTridiagOddMode m j)) -
      (0 : ℂ) • (altTridiag (2 * m) β *ᵥ
      (∑ j, (u j • altTridiagEvenMode m j + v j • altTridiagOddMode m j))) = 0 := by
    rw [← hrepr, Matrix.mulVec_sub, hxy, sub_self, zero_smul, sub_zero]
  have huv0 : ∀ j : Fin m, u j = 0 ∧ v j = 0 := fun j ↦ by
    obtain ⟨h0, h1⟩ := altTridiag_block_sub_mulVec_eq_zero β β 0 hdiff j
    simp only [zero_mul, sub_zero] at h0 h1
    have hAj := hA j; rw [altTridiagQuadA_def] at hAj
    exact twoByTwo_eq_zero (mt (fun h ↦ by linear_combination h) hAj) h0 h1
  exact sub_eq_zero.mp <| hrepr.trans <| Finset.sum_eq_zero fun j _ ↦ by
    rw [(huv0 j).1, (huv0 j).2, zero_smul, zero_smul, add_zero]

/-- Linear independence of the `2 * m` Set 4 eigenvectors under distinct block eigenvalues. -/
theorem linearIndependent_eigVecSet4 {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hsep : ∀ j : Fin m, eigValSet4Plus m α β j ≠ eigValSet4Minus m α β j) :
    LinearIndependent ℂ (Sum.elim
      (fun j : Fin m ↦ eigVecSet4 m α β C (eigValSet4Plus m α β j) j)
      (fun j : Fin m ↦ eigVecSet4 m α β C (eigValSet4Minus m α β j) j)) := by
  have hli := (Fintype.linearIndependent_iff).mp (linearIndependent_altTridiag_blockBasis m)
  rw [Fintype.linearIndependent_iff]; intro d hd
  let a := fun j ↦ d (Sum.inl j); let b := fun j ↦ d (Sum.inr j)
  let uv₁ := fun j ↦ eigVecSet4Coeffs m α β C (eigValSet4Plus m α β j) j
  let uv₂ := fun j ↦ eigVecSet4Coeffs m α β C (eigValSet4Minus m α β j) j
  have hcomb : (∑ j : Fin m, ((a j * (uv₁ j).1 + b j * (uv₂ j).1) • altTridiagEvenMode m j +
      (a j * (uv₁ j).2 + b j * (uv₂ j).2) • altTridiagOddMode m j)) =
      ∑ s, d s • Sum.elim (fun j : Fin m ↦ eigVecSet4 m α β C (eigValSet4Plus m α β j) j)
        (fun j : Fin m ↦ eigVecSet4 m α β C (eigValSet4Minus m α β j) j) s := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : eigVecSet4 m α β C (eigValSet4Plus m α β j) j =
        (uv₁ j).1 • altTridiagEvenMode m j + (uv₁ j).2 • altTridiagOddMode m j :=
      modeAltEven_eq_smul_add_smul m _ _ _
    have h2 : eigVecSet4 m α β C (eigValSet4Minus m α β j) j =
        (uv₂ j).1 • altTridiagEvenMode m j + (uv₂ j).2 • altTridiagOddMode m j :=
      modeAltEven_eq_smul_add_smul m _ _ _
    simp only [Sum.elim_inl, Sum.elim_inr]; rw [h1, h2]; change _ = a j • _ + b j • _; module
  let coeff : Fin m ⊕ Fin m → ℂ := Sum.elim
    (fun j ↦ a j * (uv₁ j).1 + b j * (uv₂ j).1) (fun j ↦ a j * (uv₁ j).2 + b j * (uv₂ j).2)
  have hcoef : coeff = 0 := funext <| hli coeff <| by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]; exact hcomb.trans hd
  have hab : ∀ j : Fin m, a j = 0 ∧ b j = 0 := fun j ↦ by
    have hA := altTridiagQuadA_ne_zero_of_eigVal_ne (hsep j)
    have hdet := eigValSet4_det_eq_zero_of_quadA_ne_zero (α := α) hA
    obtain ⟨h10, h11⟩ := eigVecSet4Coeffs_solves C hdet.1
    obtain ⟨h20, h21⟩ := eigVecSet4Coeffs_solves C hdet.2
    have hu : a j * (uv₁ j).1 + b j * (uv₂ j).1 = 0 := congr_fun hcoef (Sum.inl j)
    have hv : a j * (uv₁ j).2 + b j * (uv₂ j).2 = 0 := congr_fun hcoef (Sum.inr j)
    let c : ℂ := (altTridiagSchurCoeff m j : ℂ)
    let lam₁ := eigValSet4Plus m α β j; let lam₂ := eigValSet4Minus m α β j
    have ha0 : a j = 0 := by
      by_contra ha_ne; have hne := mul_ne_zero ha_ne (sub_ne_zero.mpr (hsep j))
      have hbu0 : β 0 * (uv₁ j).1 + (β 1 * c) * (uv₁ j).2 = 0 := (mul_eq_zero.mp (by
        linear_combination (α 0 - lam₂ * β 0) * hu + (α 1 - lam₂ * β 1) * c * hv -
          a j * h10 - b j * h20)).resolve_left hne
      have hbv0 : β 3 * (uv₁ j).1 + β 2 * (uv₁ j).2 = 0 := (mul_eq_zero.mp (by
        linear_combination (α 3 - lam₂ * β 3) * hu + (α 2 - lam₂ * β 2) * hv -
          a j * h11 - b j * h21)).resolve_left hne
      rw [altTridiagQuadA_def] at hA
      have huv0 := twoByTwo_eq_zero (mt (fun h ↦ by linear_combination h) hA) hbu0 hbv0
      exact (eigVecSet4Coeffs_ne_zero α β hC lam₁ j).elim (· huv0.1) (· huv0.2)
    have hb0 : b j = 0 := by
      rw [ha0, zero_mul, zero_add] at hu hv
      rcases eigVecSet4Coeffs_ne_zero α β hC lam₂ j with h0 | h0
      · exact (mul_eq_zero.mp hu).resolve_right h0
      · exact (mul_eq_zero.mp hv).resolve_right h0
    exact ⟨ha0, hb0⟩
  intro s; rcases s with j | j <;> [exact (hab j).1; exact (hab j).2]

/-- Full `ℂ`-basis of Set 4 eigenvectors when each `2 × 2` block has distinct eigenvalues. -/
@[expose] noncomputable def eigBasisSet4 {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hsep : ∀ j : Fin m, eigValSet4Plus m α β j ≠ eigValSet4Minus m α β j) :
    Module.Basis (Fin m ⊕ Fin m) ℂ (Fin (2 * m) → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank' (Sum.elim
      (fun j : Fin m ↦ eigVecSet4 m α β C (eigValSet4Plus m α β j) j)
      (fun j : Fin m ↦ eigVecSet4 m α β C (eigValSet4Minus m α β j) j))
    (linearIndependent_eigVecSet4 α β hC hsep) (by simp; ring)

/-- Basis coercion formula for `eigBasisSet4`. -/
@[simp]
theorem coe_eigBasisSet4 {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hsep : ∀ j : Fin m, eigValSet4Plus m α β j ≠ eigValSet4Minus m α β j) :
    ⇑(eigBasisSet4 α β hC hsep) = Sum.elim
      (fun j : Fin m ↦ eigVecSet4 m α β C (eigValSet4Plus m α β j) j)
      (fun j : Fin m ↦ eigVecSet4 m α β C (eigValSet4Minus m α β j) j) :=
  coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _

/-- Exhaustiveness of the Set 4 spectrum via block-diagonalization on
`span {altTridiagEvenMode m j, altTridiagOddMode m j}`, valid even in defective cases. -/
theorem mem_eigVals_set4_of_mulVec_eq {m : ℕ} {α β : ℕ → ℂ}
    (hB : IsUnit (altTridiag (2 * m) β)) {μ : ℂ} {x : Fin (2 * m) → ℂ}
    (hx : x ≠ 0) (heq : altTridiag (2 * m) α *ᵥ x = μ • (altTridiag (2 * m) β *ᵥ x)) :
    ∃ j : Fin m, μ = eigValSet4Plus m α β j ∨ μ = eigValSet4Minus m α β j := by
  obtain ⟨u, v, hxrepr, hex⟩ := altTridiag_block_coords x; obtain ⟨j, hj⟩ := hex hx
  have hdiff : altTridiag (2 * m) α *ᵥ
      (∑ k, (u k • altTridiagEvenMode m k + v k • altTridiagOddMode m k)) -
      μ • (altTridiag (2 * m) β *ᵥ
      (∑ k, (u k • altTridiagEvenMode m k + v k • altTridiagOddMode m k))) = 0 := by
    rw [← hxrepr, sub_eq_zero.mpr heq]
  obtain ⟨h0, h1⟩ := altTridiag_block_sub_mulVec_eq_zero α β μ hdiff j
  have hdet := twoByTwo_det_eq_zero hj h0 h1
  exact ⟨j, (altTridiagQuad_root_iff (altTridiagQuadA_ne_zero_of_isUnit hB j) μ).mp
    (by linear_combination hdet)⟩

/-- Exact spectral characterization of `B⁻¹ * A` for Set 4 (`n = 2 * m`). -/
theorem hasEigenvalue_inv_mul_set4_iff {m : ℕ} {α β : ℕ → ℂ}
    (hB : IsUnit (altTridiag (2 * m) β)) (μ : ℂ) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((altTridiag (2 * m) β)⁻¹ * altTridiag (2 * m) α)) μ ↔
      ∃ j : Fin m, μ = eigValSet4Plus m α β j ∨ μ = eigValSet4Minus m α β j := by
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hlin := hx.apply_eq_smul; rw [Matrix.toLin'_apply] at hlin
    have hBdet := (Matrix.isUnit_iff_isUnit_det _).1 hB
    have hmul : altTridiag (2 * m) α *ᵥ x = μ • (altTridiag (2 * m) β *ᵥ x) := by
      calc altTridiag (2 * m) α *ᵥ x
          = (altTridiag (2 * m) β *
              ((altTridiag (2 * m) β)⁻¹ * altTridiag (2 * m) α)) *ᵥ x := by
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hBdet, Matrix.one_mul]
        _ = μ • (altTridiag (2 * m) β *ᵥ x) := by
            rw [← Matrix.mulVec_mulVec, hlin, Matrix.mulVec_smul]
    exact mem_eigVals_set4_of_mulVec_eq hB (Module.End.hasEigenvector_iff.mp hx).2 hmul
  · rintro ⟨j, rfl | rfl⟩
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        (thm_set4_two_mul α β (C := 1) one_ne_zero hB j).1.2.2
    · exact Module.End.hasEigenvalue_of_hasEigenvector
        (thm_set4_two_mul α β (C := 1) one_ne_zero hB j).2.2.2

end Set4Theorems

/-! ### 5. Set 3 Specializations (`altSymmTridiag`, Theorem 2.3) -/

section Set3Theorems

/-- Theorem 2.3 (Set 3) for `n = 2 * m`: symmetric alternating tridiagonal eigenpairs. -/
theorem thm_set3_two_mul {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hB : IsUnit (altSymmTridiag (2 * m) β)) (j : Fin m) :
    let A := altSymmTridiag (2 * m) α; let B := altSymmTridiag (2 * m) β
    let lam₁ := eigValSet3Plus m α β j; let lam₂ := eigValSet3Minus m α β j
    let x₁ := eigVecSet3 m α β C lam₁ j; let x₂ := eigVecSet3 m α β C lam₂ j
    (A *ᵥ x₁ = lam₁ • (B *ᵥ x₁) ∧ x₁ ≠ 0 ∧
      Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₁ x₁) ∧
    (A *ᵥ x₂ = lam₂ • (B *ᵥ x₂) ∧ x₂ ≠ 0 ∧
      Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₂ x₂) := by
  rw [altSymmTridiag_def] at hB
  simpa only [altSymmTridiag_def, eigValSet3Plus_def, eigValSet3Minus_def, eigVecSet3_def] using
    thm_set4_two_mul (fun k ↦ if k = 3 then α 1 else α k)
      (fun k ↦ if k = 3 then β 1 else β k) hC hB j

/-- Theorem 2.3 (Set 3) for any even `n ≥ 2`. -/
theorem thm_set3 {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (α β : ℕ → ℂ) {C : ℂ}
    (hC : C ≠ 0) (hB : IsUnit (altSymmTridiag n β)) :
    let m := n / 2; let A := altSymmTridiag n α; let B := altSymmTridiag n β
    0 < m ∧ ∀ j : Fin m,
      let lam₁ := eigValSet3Plus m α β j; let lam₂ := eigValSet3Minus m α β j
      let cast : Fin n → Fin (2 * m) := Fin.cast (Nat.mul_div_cancel' heven.two_dvd).symm
      let x₁ : Fin n → ℂ := eigVecSet3 m α β C lam₁ j ∘ cast
      let x₂ : Fin n → ℂ := eigVecSet3 m α β C lam₂ j ∘ cast
      (A *ᵥ x₁ = lam₁ • (B *ᵥ x₁) ∧ x₁ ≠ 0 ∧
        Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₁ x₁) ∧
      (A *ᵥ x₂ = lam₂ • (B *ᵥ x₂) ∧ x₂ ≠ 0 ∧
        Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₂ x₂) := by
  rw [altSymmTridiag_def] at hB
  simpa only [altSymmTridiag_def, eigValSet3Plus_def, eigValSet3Minus_def, eigVecSet3_def] using
    thm_set4 hn heven (fun k ↦ if k = 3 then α 1 else α k)
      (fun k ↦ if k = 3 then β 1 else β k) hC hB

/-- Generic Set 3 theorem recovering `eigVecSet3Norm` whenever `β₂ λ - α₂ ≠ 0`. -/
theorem thm_set3_generic {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hB : IsUnit (altSymmTridiag (2 * m) β)) (j : Fin m) :
    let A := altSymmTridiag (2 * m) α; let B := altSymmTridiag (2 * m) β
    let lam₁ := eigValSet3Plus m α β j; let lam₂ := eigValSet3Minus m α β j
    (β 2 * lam₁ - α 2 ≠ 0 → let x₁ := eigVecSet3Norm m α β C lam₁ j
      A *ᵥ x₁ = lam₁ • (B *ᵥ x₁) ∧ x₁ ≠ 0 ∧
        Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₁ x₁) ∧
    (β 2 * lam₂ - α 2 ≠ 0 → let x₂ := eigVecSet3Norm m α β C lam₂ j
      A *ᵥ x₂ = lam₂ • (B *ᵥ x₂) ∧ x₂ ≠ 0 ∧
        Module.End.HasEigenvector (Matrix.toLin' (B⁻¹ * A)) lam₂ x₂) := by
  rw [altSymmTridiag_def] at hB; have h23 : (2 : ℕ) ≠ 3 := by decide
  simpa only [altSymmTridiag_def, eigValSet3Plus_def, eigValSet3Minus_def, eigVecSet3Norm_def,
    h23, ↓reduceIte] using
    thm_set4_generic (fun k ↦ if k = 3 then α 1 else α k)
      (fun k ↦ if k = 3 then β 1 else β k) hC hB j

/-- Linear independence of the `2 * m` Set 3 eigenvectors under distinct block eigenvalues. -/
theorem linearIndependent_eigVecSet3 {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hsep : ∀ j : Fin m, eigValSet3Plus m α β j ≠ eigValSet3Minus m α β j) :
    LinearIndependent ℂ (Sum.elim
      (fun j : Fin m ↦ eigVecSet3 m α β C (eigValSet3Plus m α β j) j)
      (fun j : Fin m ↦ eigVecSet3 m α β C (eigValSet3Minus m α β j) j)) :=
  linearIndependent_eigVecSet4 _ _ hC hsep

/-- Full `ℂ`-basis of Set 3 eigenvectors under distinct block eigenvalues. -/
@[expose] noncomputable def eigBasisSet3 {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hsep : ∀ j : Fin m, eigValSet3Plus m α β j ≠ eigValSet3Minus m α β j) :
    Module.Basis (Fin m ⊕ Fin m) ℂ (Fin (2 * m) → ℂ) :=
  eigBasisSet4 (fun k ↦ if k = 3 then α 1 else α k) (fun k ↦ if k = 3 then β 1 else β k) hC hsep

/-- Basis coercion formula for `eigBasisSet3`. -/
@[simp]
theorem coe_eigBasisSet3 {m : ℕ} (α β : ℕ → ℂ) {C : ℂ} (hC : C ≠ 0)
    (hsep : ∀ j : Fin m, eigValSet3Plus m α β j ≠ eigValSet3Minus m α β j) :
    ⇑(eigBasisSet3 α β hC hsep) = Sum.elim
      (fun j : Fin m ↦ eigVecSet3 m α β C (eigValSet3Plus m α β j) j)
      (fun j : Fin m ↦ eigVecSet3 m α β C (eigValSet3Minus m α β j) j) :=
  coe_eigBasisSet4 _ _ hC hsep

/-- Exhaustiveness of the Set 3 spectrum for `altSymmTridiag`. -/
theorem mem_eigVals_set3_of_mulVec_eq {m : ℕ} {α β : ℕ → ℂ}
    (hB : IsUnit (altSymmTridiag (2 * m) β)) {μ : ℂ} {x : Fin (2 * m) → ℂ}
    (hx : x ≠ 0) (heq : altSymmTridiag (2 * m) α *ᵥ x = μ • (altSymmTridiag (2 * m) β *ᵥ x)) :
    ∃ j : Fin m, μ = eigValSet3Plus m α β j ∨ μ = eigValSet3Minus m α β j := by
  rw [altSymmTridiag_def] at hB heq; exact mem_eigVals_set4_of_mulVec_eq hB hx heq

/-- Exact spectral characterization of `B⁻¹ * A` for Set 3 (`n = 2 * m`). -/
theorem hasEigenvalue_inv_mul_set3_iff {m : ℕ} {α β : ℕ → ℂ}
    (hB : IsUnit (altSymmTridiag (2 * m) β)) (μ : ℂ) :
    Module.End.HasEigenvalue
      (Matrix.toLin' ((altSymmTridiag (2 * m) β)⁻¹ * altSymmTridiag (2 * m) α)) μ ↔
      ∃ j : Fin m, μ = eigValSet3Plus m α β j ∨ μ = eigValSet3Minus m α β j := by
  rw [altSymmTridiag_def] at hB ⊢; exact hasEigenvalue_inv_mul_set4_iff hB μ

end Set3Theorems

/-! ### 6. Intended-Domain Non-Vacuity Examples (`n = 2` and `n = 4`) -/

section NonVacuityExamples

private lemma altTridiagSchurCoeff_one_zero : altTridiagSchurCoeff 1 0 = 1 := by
  rw [altTridiagSchurCoeff_def]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, one_mul, Nat.cast_one]
  rw [show Real.pi / ((1 : ℝ) + 1 / 2) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

private lemma altTridiagSchurCoeff_two_lt_three (j : Fin 2) : altTridiagSchurCoeff 2 j < 3 := by
  rw [altTridiagSchurCoeff_def]; have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  have hlo : Real.pi / 3 < (((j.1 : ℝ) + 1) * Real.pi / ((2 : ℝ) + 1 / 2)) := by
    rcases hj with rfl | rfl <;> norm_num <;> linarith [Real.pi_pos]
  have hhi : (((j.1 : ℝ) + 1) * Real.pi / ((2 : ℝ) + 1 / 2)) ≤ Real.pi := by
    rcases hj with rfl | rfl <;> norm_num <;> linarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], hhi⟩ hlo
  rw [Real.cos_pi_div_three] at hcos; linarith

private lemma eigValSet4_ne_of_quadDisc_ofReal_pos {m : ℕ} {α β : ℕ → ℂ} {j : Fin m}
    (hA : altTridiagQuadA m β j ≠ 0) {d : ℝ} (hd_pos : 0 < d)
    (hd_eq : altTridiagQuadDisc m α β j = (d : ℂ)) :
    eigValSet4Plus m α β j ≠ eigValSet4Minus m α β j := by
  rw [eigValSet4Plus_def, eigValSet4Minus_def, hd_eq]; intro heq
  have hmul := congrArg (· * (2 * altTridiagQuadA m β j)) heq
  have h2A := mul_ne_zero two_ne_zero hA
  rw [div_mul_cancel₀ _ h2A, div_mul_cancel₀ _ h2A] at hmul
  have hsq0 : Complex.sqrt (d : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * hmul
  exact hd_pos.ne' (Complex.ofReal_eq_zero.mp (by rw [← Complex.sq_sqrt (d : ℂ), hsq0]; ring))

/-- Intended-domain example (`n = 2`, Set 4) with `β = ![0, 1, 0, 1]` where `2 β₀ β₂ = 0` yet
`B` is invertible, giving exact eigenvalues `1` and `5` and distinct branches. -/
theorem ex_n2_beta_0101 :
    let α : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 3 else 4
    let β : ℕ → ℂ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 0 else 1
    2 * β 0 * β 2 = 0 ∧ IsUnit (altTridiag 2 β) ∧
      eigValSet4Plus 1 α β 0 = 1 ∧ eigValSet4Minus 1 α β 0 = 5 ∧
      (∀ j : Fin 1, eigValSet4Plus 1 α β j ≠ eigValSet4Minus 1 α β j) := by
  intro α β
  have hA : ∀ j : Fin 1, altTridiagQuadA 1 β j ≠ 0 := fun j ↦ by
    fin_cases j; change altTridiagQuadA 1 β 0 ≠ 0
    rw [altTridiagQuadA_def, altTridiagSchurCoeff_one_zero]; norm_num [β]
  have h4 : Complex.sqrt (16 : ℂ) = 4 := by
    have hsq : (Complex.sqrt 16 - 4) * (Complex.sqrt 16 + 4) = 0 := by
      rw [show (Complex.sqrt 16 - 4) * (Complex.sqrt 16 + 4) = Complex.sqrt 16 ^ 2 - 16 by ring,
        Complex.sq_sqrt, sub_self]
    refine (mul_eq_zero.mp hsq).elim sub_eq_zero.mp fun hp ↦ False.elim ?_
    have : (Complex.sqrt 16).re + 4 = 0 := by simpa using congrArg Complex.re hp
    linarith [Complex.sqrt_re_nonneg 16]
  have hp : eigValSet4Plus 1 α β 0 = 1 := by
    rw [eigValSet4Plus_def, altTridiagQuadDisc_def, altTridiagQuadA_def, altTridiagQuadB_def,
      altTridiagQuadC_def, altTridiagSchurCoeff_one_zero]; norm_num [α, β]; rw [h4]; norm_num
  have hm : eigValSet4Minus 1 α β 0 = 5 := by
    rw [eigValSet4Minus_def, altTridiagQuadDisc_def, altTridiagQuadA_def, altTridiagQuadB_def,
      altTridiagQuadC_def, altTridiagSchurCoeff_one_zero]; norm_num [α, β]; rw [h4]; norm_num
  refine ⟨by norm_num [β], (isUnit_altTridiag_iff_forall_quadA_ne_zero (m := 1)).mpr hA,
    hp, hm, fun j ↦ ?_⟩
  fin_cases j; change eigValSet4Plus 1 α β 0 ≠ eigValSet4Minus 1 α β 0; rw [hp, hm]; norm_num

/-- Intended-domain example (`n = 4`, Set 4) with `β = ![0, 1, 0, 1]` (`2 β₀ β₂ = 0`):
verifies `IsUnit B` and distinct eigenvalue branches for `eigBasisSet4`. -/
theorem ex_n4_beta_0101 :
    let α : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 3 else 4
    let β : ℕ → ℂ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 0 else 1
    2 * β 0 * β 2 = 0 ∧ IsUnit (altTridiag 4 β) ∧
      (∀ j : Fin 2, eigValSet4Plus 2 α β j ≠ eigValSet4Minus 2 α β j) := by
  intro α β
  have hA : ∀ j : Fin 2, altTridiagQuadA 2 β j ≠ 0 := fun j ↦ by
    rw [altTridiagQuadA_def]
    simpa [β] using Complex.ofReal_ne_zero.mpr (altTridiagSchurCoeff_pos 2 j).ne'
  refine ⟨by norm_num [β], (isUnit_altTridiag_iff_forall_quadA_ne_zero (m := 2)).mpr hA,
    fun j ↦ eigValSet4_ne_of_quadDisc_ofReal_pos (hA j)
      (d := 4 * altTridiagSchurCoeff 2 j ^ 2 + 12 * altTridiagSchurCoeff 2 j)
      (by have hc := altTridiagSchurCoeff_pos 2 j; positivity) ?_⟩
  rw [altTridiagQuadDisc_def, altTridiagQuadA_def, altTridiagQuadB_def, altTridiagQuadC_def]
  simp only [α, β, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]; push_cast; ring

/-- Intended-domain example (`n = 4`, Set 4) with `β = ![2, 1, 3, 2]` and `α = ![10, 1, 2, 1]`:
verifies `IsUnit B` and distinct eigenvalue branches for `eigBasisSet4`. -/
theorem ex_n4_beta_2132 :
    let α : ℕ → ℂ := fun k ↦ if k = 0 then 10 else if k = 1 then 1 else if k = 2 then 2 else 1
    let β : ℕ → ℂ := fun k ↦ if k = 0 then 2 else if k = 1 then 1 else if k = 2 then 3 else 2
    IsUnit (altTridiag 4 β) ∧
      (∀ j : Fin 2, eigValSet4Plus 2 α β j ≠ eigValSet4Minus 2 α β j) := by
  intro α β
  have hA : ∀ j : Fin 2, altTridiagQuadA 2 β j ≠ 0 := fun j ↦ by
    rw [altTridiagQuadA_def]
    have hpos : (0 : ℝ) < 6 - 2 * altTridiagSchurCoeff 2 j := by
      linarith [altTridiagSchurCoeff_two_lt_three j]
    rw [show β 0 * β 2 - (altTridiagSchurCoeff 2 j : ℂ) * β 1 * β 3 =
        ((6 - 2 * altTridiagSchurCoeff 2 j : ℝ) : ℂ) by
      simp only [β, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]; push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨(isUnit_altTridiag_iff_forall_quadA_ne_zero (m := 2)).mpr hA, fun j ↦
    eigValSet4_ne_of_quadDisc_ofReal_pos (hA j) (d := (altTridiagSchurCoeff 2 j - 10) ^ 2 + 576)
      (by positivity) ?_⟩
  rw [altTridiagQuadDisc_def, altTridiagQuadA_def, altTridiagQuadB_def, altTridiagQuadC_def]
  simp only [α, β, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]; push_cast; ring

/-- Intended-domain example (`n = 4`, Set 3) with `β = ![2, 1, 3, 1]` and `α = ![10, 1, 2, 1]`:
verifies `IsUnit (altSymmTridiag 4 β)` and distinct eigenvalue branches for `eigBasisSet3`. -/
theorem ex_n4_set3_symm :
    let α : ℕ → ℂ := fun k ↦ if k = 0 then 10 else if k = 1 then 1 else if k = 2 then 2 else 1
    let β : ℕ → ℂ := fun k ↦ if k = 0 then 2 else if k = 1 then 1 else if k = 2 then 3 else 1
    IsUnit (altSymmTridiag 4 β) ∧
      (∀ j : Fin 2, eigValSet3Plus 2 α β j ≠ eigValSet3Minus 2 α β j) := by
  intro α β
  have hA : ∀ j : Fin 2,
      altTridiagQuadA 2 (fun k ↦ if k = 3 then β 1 else β k) j ≠ 0 := fun j ↦ by
    rw [altTridiagQuadA_def]
    have hpos : (0 : ℝ) < 6 - altTridiagSchurCoeff 2 j := by
      linarith [altTridiagSchurCoeff_two_lt_three j]
    rw [show (if (0 : ℕ) = 3 then β 1 else β 0) * (if (2 : ℕ) = 3 then β 1 else β 2) -
        (altTridiagSchurCoeff 2 j : ℂ) * (if (1 : ℕ) = 3 then β 1 else β 1) *
        (if (3 : ℕ) = 3 then β 1 else β 3) = ((6 - altTridiagSchurCoeff 2 j : ℝ) : ℂ) by
      simp only [β, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]; push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨by rw [altSymmTridiag_def]; exact
      (isUnit_altTridiag_iff_forall_quadA_ne_zero (m := 2)).mpr hA,
    fun j ↦ eigValSet4_ne_of_quadDisc_ofReal_pos (hA j) (d := 676 - 32 * altTridiagSchurCoeff 2 j)
      (by linarith [altTridiagSchurCoeff_two_lt_three j]) ?_⟩
  rw [altTridiagQuadDisc_def, altTridiagQuadA_def, altTridiagQuadB_def, altTridiagQuadC_def]
  simp only [α, β, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]; push_cast; ring

/-- Concrete degenerate denominator example (`n = 2`, `α = ![1, 2, 0, 0]`, `β = ![1, 0, 1, 1]`):
at `λ = eigValSet4Plus 1 α β 0 = 0`, `β₂ λ - α₂ = 0`, while `eigVecSet4` still solves
`A *ᵥ x = λ • (B *ᵥ x)` with `x ≠ 0`. -/
theorem ex_n2_degenerate_fallback :
    let α : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = 1 then 2 else 0
    let β : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if k = 1 then 0 else 1
    let lam := eigValSet4Plus 1 α β 0
    let x := eigVecSet4 1 α β 1 lam 0
    IsUnit (altTridiag 2 β) ∧ lam = 0 ∧ β 2 * lam - α 2 = 0 ∧ x ≠ 0 ∧
      altTridiag 2 α *ᵥ x = lam • (altTridiag 2 β *ᵥ x) := by
  intro α β lam x
  have hB2 : IsUnit (altTridiag (2 * 1) β) := by
    rw [isUnit_altTridiag_iff_forall_quadA_ne_zero]; intro j; fin_cases j
    change altTridiagQuadA 1 β 0 ≠ 0; rw [altTridiagQuadA_def]; norm_num [β]
  have hlam : lam = 0 := by
    dsimp only [lam]; rw [eigValSet4Plus_def, altTridiagQuadDisc_def, altTridiagQuadA_def,
      altTridiagQuadB_def, altTridiagQuadC_def, altTridiagSchurCoeff_one_zero]
    simp only [α, β, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    norm_num [Complex.sqrt_one]
  have hres := (thm_set4_two_mul α β one_ne_zero hB2 0).1
  refine ⟨hB2, hlam, ?_, hres.2.1, hres.1⟩; rw [hlam]; norm_num [α, β]

end NonVacuityExamples

end Papers.arxiv_2411_08239
