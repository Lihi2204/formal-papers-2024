module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Blaszak, Krzysztof Marciniak,
   "Algebraic curves as a source of separable multi-Hamiltonian systems", arXiv:2401.04673 (v1),
   https://arxiv.org/abs/2401.04673, DOI: https://doi.org/10.46298/ocnmp.12861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04673.NoncanonicalPoisson

import Mathlib.Tactic.Ring

/-!
# Extended Phase Space and Canonical Degenerate Poisson Structure $\pi_0$

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
the $(2n + m\alpha)$-dimensional extended phase space
$\mathcal{M} \subset \mathbb{R}^{2n + \alpha m}$ and canonical rank-$2n$ degenerate Poisson
tensor $\pi_0$ from Section 5 of Błaszak–Marciniak (`arXiv:2401.04673v1`), with
Casimir invariants $c_j^{(k)}$.

## Main declarations

- **Coordinate projections & assembly**: `extLamIdx`, `extMuIdx`, `extCasimirIdx`,
  `extLamCoord`, `extMuCoord`, `extCasimirCoord`, `extPhaseCoord`.
- **Canonical degenerate Poisson tensor**: `piZeroMatrix`, `piZeroMatrix_transpose`,
  `isSkewSymmetricOperatorField_piZeroMatrix`, `isPoissonOperatorField_piZeroMatrix`,
  `isCasimirInvariant_piZeroMatrix_casimir`, `noncanonicalBracket_piZeroMatrix_apply`.

## Source correspondence

From `main.tex` (Section 5, lines 1221–1240):
- `\label{5.4}`: `extLamCoord`, `extMuCoord`, `extCasimirCoord`, `extPhaseCoord`,
  `piZeroMatrix`, `isPoissonOperatorField_piZeroMatrix`, `isCasimirInvariant_piZeroMatrix_casimir`.
-/

public section

namespace Papers.arxiv_2401_04673

open Dynamics

section ExtendedPhaseSpace

variable {n m α : ℕ}

/-- Index of the `p`-th position coordinate $\lambda_p$ in `Fin ((n + n) + m * α)`. -/
def extLamIdx (p : Fin n) : Fin ((n + n) + m * α) :=
  finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl p)))

/-- Index of the `p`-th momentum coordinate $\mu_p$ in `Fin ((n + n) + m * α)`. -/
def extMuIdx (p : Fin n) : Fin ((n + n) + m * α) :=
  finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr p)))

/-- Index of the `(k, j)`-th Casimir/parameter coordinate $c_{j+1}^{(k)}$ in
`Fin ((n + n) + m * α)`. -/
def extCasimirIdx (k : Fin m) (j : Fin α) : Fin ((n + n) + m * α) :=
  finSumFinEquiv (Sum.inr (finProdFinEquiv (k, j)))

/-- Injectivity of `extLamIdx`. -/
theorem extLamIdx_injective : Function.Injective (extLamIdx (n := n) (m := m) (α := α)) :=
  finSumFinEquiv.injective.comp (Sum.inl_injective.comp
    (finSumFinEquiv.injective.comp Sum.inl_injective))

/-- Injectivity of `extMuIdx`. -/
theorem extMuIdx_injective : Function.Injective (extMuIdx (n := n) (m := m) (α := α)) :=
  finSumFinEquiv.injective.comp (Sum.inl_injective.comp
    (finSumFinEquiv.injective.comp Sum.inr_injective))

/-- Injectivity of `extCasimirIdx`. -/
theorem extCasimirIdx_injective :
    Function.Injective (fun kj : Fin m × Fin α ↦ extCasimirIdx (n := n) kj.1 kj.2) :=
  finSumFinEquiv.injective.comp (Sum.inr_injective.comp finProdFinEquiv.injective)

/-- Disjointness of `extLamIdx` and `extMuIdx`. -/
theorem extLamIdx_ne_extMuIdx (p q : Fin n) :
    extLamIdx (m := m) (α := α) p ≠ extMuIdx q := fun h ↦ by
  cases finSumFinEquiv.injective (Sum.inl.inj (finSumFinEquiv.injective h))

/-- Disjointness of `extLamIdx` and `extCasimirIdx`. -/
theorem extLamIdx_ne_extCasimirIdx (p : Fin n) (k : Fin m) (j : Fin α) :
    extLamIdx p ≠ extCasimirIdx k j := fun h ↦ by cases finSumFinEquiv.injective h

/-- Disjointness of `extMuIdx` and `extCasimirIdx`. -/
theorem extMuIdx_ne_extCasimirIdx (p : Fin n) (k : Fin m) (j : Fin α) :
    extMuIdx p ≠ extCasimirIdx k j := fun h ↦ by cases finSumFinEquiv.injective h

@[simp] theorem extLamIdx_eq_extLamIdx_iff (p q : Fin n) :
    extLamIdx (m := m) (α := α) p = extLamIdx q ↔ p = q := extLamIdx_injective.eq_iff

@[simp] theorem extMuIdx_eq_extMuIdx_iff (p q : Fin n) :
    extMuIdx (m := m) (α := α) p = extMuIdx q ↔ p = q := extMuIdx_injective.eq_iff

@[simp] theorem extCasimirIdx_eq_extCasimirIdx_iff (k k' : Fin m) (j j' : Fin α) :
    extCasimirIdx (n := n) k j = extCasimirIdx k' j' ↔ k = k' ∧ j = j' :=
  ⟨fun h ↦ Prod.mk.inj (extCasimirIdx_injective (a₁ := (k, j)) (a₂ := (k', j')) h),
   fun ⟨hk, hj⟩ ↦ hk ▸ hj ▸ rfl⟩

@[simp] theorem extLamIdx_eq_extMuIdx_iff (p q : Fin n) :
    extLamIdx (m := m) (α := α) p = extMuIdx q ↔ False :=
  iff_false_intro (extLamIdx_ne_extMuIdx p q)

@[simp] theorem extMuIdx_eq_extLamIdx_iff (p q : Fin n) :
    extMuIdx (m := m) (α := α) p = extLamIdx q ↔ False :=
  iff_false_intro (extLamIdx_ne_extMuIdx q p).symm

@[simp] theorem extLamIdx_eq_extCasimirIdx_iff (p : Fin n) (k : Fin m) (j : Fin α) :
    extLamIdx p = extCasimirIdx k j ↔ False :=
  iff_false_intro (extLamIdx_ne_extCasimirIdx p k j)

@[simp] theorem extCasimirIdx_eq_extLamIdx_iff (k : Fin m) (j : Fin α) (p : Fin n) :
    extCasimirIdx k j = extLamIdx p ↔ False :=
  iff_false_intro (extLamIdx_ne_extCasimirIdx p k j).symm

@[simp] theorem extMuIdx_eq_extCasimirIdx_iff (p : Fin n) (k : Fin m) (j : Fin α) :
    extMuIdx p = extCasimirIdx k j ↔ False :=
  iff_false_intro (extMuIdx_ne_extCasimirIdx p k j)

@[simp] theorem extCasimirIdx_eq_extMuIdx_iff (k : Fin m) (j : Fin α) (p : Fin n) :
    extCasimirIdx k j = extMuIdx p ↔ False :=
  iff_false_intro (extMuIdx_ne_extCasimirIdx p k j).symm

/-- Case analysis on an extended phase-space coordinate index. -/
theorem extIdx_cases (idx : Fin ((n + n) + m * α)) :
    (∃ p : Fin n, idx = extLamIdx p) ∨ (∃ p : Fin n, idx = extMuIdx p) ∨
      (∃ (k : Fin m) (j : Fin α), idx = extCasimirIdx k j) := by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
  cases s with
  | inl ij =>
    obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective ij
    cases t with
    | inl p => exact Or.inl ⟨p, rfl⟩
    | inr p => exact Or.inr (Or.inl ⟨p, rfl⟩)
  | inr kj =>
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective kj
    exact Or.inr (Or.inr ⟨k, j, rfl⟩)

/-- The `p`-th position coordinate $\lambda_p$ on `Fin ((n + n) + m * α) → ℝ`. -/
def extLamCoord (p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) : ℝ := ξ (extLamIdx p)
theorem extLamCoord_def (p : Fin n) :
    extLamCoord (m := m) (α := α) p = fun ξ ↦ ξ (extLamIdx p) := by unfold extLamCoord; rfl
@[grind =] theorem extLamCoord_apply (p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) :
    extLamCoord p ξ = ξ (extLamIdx p) := by unfold extLamCoord; rfl

/-- The `p`-th momentum coordinate $\mu_p$ on `Fin ((n + n) + m * α) → ℝ`. -/
def extMuCoord (p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) : ℝ := ξ (extMuIdx p)
theorem extMuCoord_def (p : Fin n) :
    extMuCoord (m := m) (α := α) p = fun ξ ↦ ξ (extMuIdx p) := by unfold extMuCoord; rfl
@[grind =] theorem extMuCoord_apply (p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) :
    extMuCoord p ξ = ξ (extMuIdx p) := by unfold extMuCoord; rfl

/-- The `(k, j)`-th Casimir/parameter coordinate $c_{j+1}^{(k)}$ on `Fin ((n + n) + m * α) → ℝ`. -/
def extCasimirCoord (k : Fin m) (j : Fin α) (ξ : Fin ((n + n) + m * α) → ℝ) : ℝ :=
  ξ (extCasimirIdx k j)
theorem extCasimirCoord_def (k : Fin m) (j : Fin α) :
    extCasimirCoord (n := n) k j = fun ξ ↦ ξ (extCasimirIdx k j) := by
  unfold extCasimirCoord; rfl
@[grind =] theorem extCasimirCoord_apply (k : Fin m) (j : Fin α)
    (ξ : Fin ((n + n) + m * α) → ℝ) :
    extCasimirCoord k j ξ = ξ (extCasimirIdx k j) := by unfold extCasimirCoord; rfl

/-- Assemble an extended phase space point `ξ : Fin ((n + n) + m * α) → ℝ` from
$(\bm{\lambda}, \bm{\mu}, \bm{c})$. -/
def extPhaseCoord (lam mu : Fin n → ℝ) (c : Fin m → Fin α → ℝ) :
    Fin ((n + n) + m * α) → ℝ :=
  fun idx ↦ Sum.elim
    (fun ij ↦ Sum.elim lam mu (finSumFinEquiv.symm ij))
    (fun kj ↦ let p := finProdFinEquiv.symm kj; c p.1 p.2)
    (finSumFinEquiv.symm idx)

@[grind =] theorem extPhaseCoord_apply (lam mu : Fin n → ℝ) (c : Fin m → Fin α → ℝ)
    (idx : Fin ((n + n) + m * α)) :
    extPhaseCoord lam mu c idx = Sum.elim
      (fun ij ↦ Sum.elim lam mu (finSumFinEquiv.symm ij))
      (fun kj ↦ let p := finProdFinEquiv.symm kj; c p.1 p.2)
      (finSumFinEquiv.symm idx) := by unfold extPhaseCoord; rfl

@[simp, grind =] theorem extLamCoord_extPhaseCoord (lam mu : Fin n → ℝ)
    (c : Fin m → Fin α → ℝ) (p : Fin n) :
    extLamCoord p (extPhaseCoord lam mu c) = lam p := by
  rw [extLamCoord_apply, extPhaseCoord_apply, extLamIdx, Equiv.symm_apply_apply]
  simp only [Sum.elim_inl, Equiv.symm_apply_apply]

@[simp, grind =] theorem extMuCoord_extPhaseCoord (lam mu : Fin n → ℝ)
    (c : Fin m → Fin α → ℝ) (p : Fin n) :
    extMuCoord p (extPhaseCoord lam mu c) = mu p := by
  rw [extMuCoord_apply, extPhaseCoord_apply, extMuIdx, Equiv.symm_apply_apply]
  simp only [Sum.elim_inl, Equiv.symm_apply_apply, Sum.elim_inr]

@[simp, grind =] theorem extCasimirCoord_extPhaseCoord (lam mu : Fin n → ℝ)
    (c : Fin m → Fin α → ℝ) (k : Fin m) (j : Fin α) :
    extCasimirCoord k j (extPhaseCoord lam mu c) = c k j := by
  rw [extCasimirCoord_apply, extPhaseCoord_apply, extCasimirIdx, Equiv.symm_apply_apply]
  simp only [Sum.elim_inr, Equiv.symm_apply_apply]

@[simp] theorem extPhaseCoord_extLam_extMu_extCasimir (ξ : Fin ((n + n) + m * α) → ℝ) :
    extPhaseCoord (fun p ↦ extLamCoord p ξ) (fun p ↦ extMuCoord p ξ)
      (fun k j ↦ extCasimirCoord k j ξ) = ξ := by
  ext idx
  rcases extIdx_cases idx with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨k, j, rfl⟩
  · simpa only [extLamCoord_apply] using extLamCoord_extPhaseCoord
      (fun q ↦ extLamCoord q ξ) (fun q ↦ extMuCoord q ξ) (fun k j ↦ extCasimirCoord k j ξ) p
  · simpa only [extMuCoord_apply] using extMuCoord_extPhaseCoord
      (fun q ↦ extLamCoord q ξ) (fun q ↦ extMuCoord q ξ) (fun k j ↦ extCasimirCoord k j ξ) p
  · simpa only [extCasimirCoord_apply] using extCasimirCoord_extPhaseCoord
      (fun q ↦ extLamCoord q ξ) (fun q ↦ extMuCoord q ξ) (fun k j ↦ extCasimirCoord k j ξ) k j

theorem differentiableAt_extLamCoord (p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) :
    DifferentiableAt ℝ (extLamCoord (m := m) (α := α) p) ξ :=
  differentiableAt_pi.mp differentiableAt_id (extLamIdx p)

theorem differentiableAt_extMuCoord (p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) :
    DifferentiableAt ℝ (extMuCoord (m := m) (α := α) p) ξ :=
  differentiableAt_pi.mp differentiableAt_id (extMuIdx p)

theorem differentiableAt_extCasimirCoord (k : Fin m) (j : Fin α)
    (ξ : Fin ((n + n) + m * α) → ℝ) :
    DifferentiableAt ℝ (extCasimirCoord (n := n) k j) ξ :=
  differentiableAt_pi.mp differentiableAt_id (extCasimirIdx k j)

theorem partialDeriv_extLam_extLam (q p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) :
    partialDeriv (extLamIdx (m := m) (α := α) q) (extLamCoord p) ξ = if q = p then 1 else 0 := by
  rw [extLamCoord_def]; by_cases hqp : q = p
  · subst hqp; simp only [↓reduceIte]; exact partialDeriv_coord_self (extLamIdx q) ξ
  · simp only [hqp, ↓reduceIte]
    exact partialDeriv_coord_of_ne (extLamIdx_injective.ne hqp) ξ

theorem partialDeriv_extMu_extLam (q p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) :
    partialDeriv (extMuIdx (m := m) (α := α) q) (extLamCoord p) ξ = 0 := by
  rw [extLamCoord_def]; exact partialDeriv_coord_of_ne (extLamIdx_ne_extMuIdx p q).symm ξ

theorem partialDeriv_extCasimir_extLam (l : Fin m) (j : Fin α) (p : Fin n)
    (ξ : Fin ((n + n) + m * α) → ℝ) :
    partialDeriv (extCasimirIdx l j) (extLamCoord p) ξ = 0 := by
  rw [extLamCoord_def]; exact partialDeriv_coord_of_ne (extLamIdx_ne_extCasimirIdx p l j).symm ξ

theorem partialDeriv_extLam_extMu (q p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) :
    partialDeriv (extLamIdx (m := m) (α := α) q) (extMuCoord p) ξ = 0 := by
  rw [extMuCoord_def]; exact partialDeriv_coord_of_ne (extLamIdx_ne_extMuIdx q p) ξ

theorem partialDeriv_extMu_extMu (q p : Fin n) (ξ : Fin ((n + n) + m * α) → ℝ) :
    partialDeriv (extMuIdx (m := m) (α := α) q) (extMuCoord p) ξ = if q = p then 1 else 0 := by
  rw [extMuCoord_def]; by_cases hqp : q = p
  · subst hqp; simp only [↓reduceIte]; exact partialDeriv_coord_self (extMuIdx q) ξ
  · simp only [hqp, ↓reduceIte]
    exact partialDeriv_coord_of_ne (extMuIdx_injective.ne hqp) ξ

theorem partialDeriv_extCasimir_extMu (l : Fin m) (j : Fin α) (p : Fin n)
    (ξ : Fin ((n + n) + m * α) → ℝ) :
    partialDeriv (extCasimirIdx l j) (extMuCoord p) ξ = 0 := by
  rw [extMuCoord_def]; exact partialDeriv_coord_of_ne (extMuIdx_ne_extCasimirIdx p l j).symm ξ

theorem partialDeriv_extLam_extCasimir (p : Fin n) (l : Fin m) (j : Fin α)
    (ξ : Fin ((n + n) + m * α) → ℝ) :
    partialDeriv (extLamIdx p) (extCasimirCoord l j) ξ = 0 := by
  rw [extCasimirCoord_def]; exact partialDeriv_coord_of_ne (extLamIdx_ne_extCasimirIdx p l j) ξ

theorem partialDeriv_extMu_extCasimir (p : Fin n) (l : Fin m) (j : Fin α)
    (ξ : Fin ((n + n) + m * α) → ℝ) :
    partialDeriv (extMuIdx p) (extCasimirCoord l j) ξ = 0 := by
  rw [extCasimirCoord_def]; exact partialDeriv_coord_of_ne (extMuIdx_ne_extCasimirIdx p l j) ξ

/-- Canonical degenerate Poisson matrix $\pi_0 = \sum_{i=1}^n \partial_{\lambda_i} \wedge
\partial_{\mu_i}$ on the extended phase space `Fin ((n + n) + m * α) → ℝ`. -/
def piZeroMatrix (n m α : ℕ) : Matrix (Fin ((n + n) + m * α)) (Fin ((n + n) + m * α)) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦
    match finSumFinEquiv.symm idx₁, finSumFinEquiv.symm idx₂ with
    | Sum.inl ij₁, Sum.inl ij₂ =>
        match finSumFinEquiv.symm ij₁, finSumFinEquiv.symm ij₂ with
        | Sum.inl p, Sum.inr q => if p = q then 1 else 0
        | Sum.inr p, Sum.inl q => if p = q then -1 else 0
        | _, _ => 0
    | _, _ => 0

theorem piZeroMatrix_def (n m α : ℕ) :
    piZeroMatrix n m α = Matrix.of fun idx₁ idx₂ ↦
      match finSumFinEquiv.symm idx₁, finSumFinEquiv.symm idx₂ with
      | Sum.inl ij₁, Sum.inl ij₂ =>
          match finSumFinEquiv.symm ij₁, finSumFinEquiv.symm ij₂ with
          | Sum.inl p, Sum.inr q => if p = q then 1 else 0
          | Sum.inr p, Sum.inl q => if p = q then -1 else 0
          | _, _ => 0
      | _, _ => 0 := by unfold piZeroMatrix; rfl

@[grind =] theorem piZeroMatrix_apply (n m α : ℕ)
    (idx₁ idx₂ : Fin ((n + n) + m * α)) :
    piZeroMatrix n m α idx₁ idx₂ =
      match finSumFinEquiv.symm idx₁, finSumFinEquiv.symm idx₂ with
      | Sum.inl ij₁, Sum.inl ij₂ =>
          match finSumFinEquiv.symm ij₁, finSumFinEquiv.symm ij₂ with
          | Sum.inl p, Sum.inr q => if p = q then 1 else 0
          | Sum.inr p, Sum.inl q => if p = q then -1 else 0
          | _, _ => 0
      | _, _ => 0 := by unfold piZeroMatrix; rfl

@[simp, grind =] theorem piZeroMatrix_extLam_extMu (n m α : ℕ) (p q : Fin n) :
    piZeroMatrix n m α (extLamIdx p) (extMuIdx q) = if p = q then 1 else 0 := by
  rw [piZeroMatrix_apply]
  simp only [extLamIdx, extMuIdx, Equiv.symm_apply_apply]

@[simp, grind =] theorem piZeroMatrix_extMu_extLam (n m α : ℕ) (p q : Fin n) :
    piZeroMatrix n m α (extMuIdx p) (extLamIdx q) = if p = q then -1 else 0 := by
  rw [piZeroMatrix_apply]
  simp only [extLamIdx, extMuIdx, Equiv.symm_apply_apply]

@[simp, grind =] theorem piZeroMatrix_extLam_extLam (n m α : ℕ) (p q : Fin n) :
    piZeroMatrix n m α (extLamIdx p) (extLamIdx q) = 0 := by
  rw [piZeroMatrix_apply]
  simp only [extLamIdx, Equiv.symm_apply_apply]

@[simp, grind =] theorem piZeroMatrix_extMu_extMu (n m α : ℕ) (p q : Fin n) :
    piZeroMatrix n m α (extMuIdx p) (extMuIdx q) = 0 := by
  rw [piZeroMatrix_apply]
  simp only [extMuIdx, Equiv.symm_apply_apply]

@[simp, grind =] theorem piZeroMatrix_extCasimir_left (n m α : ℕ) (k : Fin m) (j : Fin α)
    (idx : Fin ((n + n) + m * α)) :
    piZeroMatrix n m α (extCasimirIdx k j) idx = 0 := by
  rw [piZeroMatrix_apply]
  simp only [extCasimirIdx, Equiv.symm_apply_apply]

@[simp, grind =] theorem piZeroMatrix_extCasimir_right (n m α : ℕ)
    (idx : Fin ((n + n) + m * α)) (k : Fin m) (j : Fin α) :
    piZeroMatrix n m α idx (extCasimirIdx k j) = 0 := by
  rcases extIdx_cases idx with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨k', j', rfl⟩ <;>
  · rw [piZeroMatrix_apply]
    simp only [extLamIdx, extMuIdx, extCasimirIdx, Equiv.symm_apply_apply]

/-- The canonical degenerate Poisson matrix $\pi_0$ is skew-symmetric: $\pi_0^\top = -\pi_0$. -/
theorem piZeroMatrix_transpose (n m α : ℕ) :
    (piZeroMatrix n m α).transpose = -piZeroMatrix n m α := by
  ext idx₁ idx₂
  rcases extIdx_cases idx₁ with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨k, j, rfl⟩ <;>
    rcases extIdx_cases idx₂ with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨k', j', rfl⟩ <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply, piZeroMatrix_extLam_extLam,
      piZeroMatrix_extMu_extMu, piZeroMatrix_extLam_extMu, piZeroMatrix_extMu_extLam,
      piZeroMatrix_extCasimir_left, piZeroMatrix_extCasimir_right, neg_zero]
  · by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]
  · by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Ne.symm hpq]

/-- The constant operator field `fun _ ↦ piZeroMatrix n m α` is skew-symmetric. -/
theorem isSkewSymmetricOperatorField_piZeroMatrix (n m α : ℕ) :
    IsSkewSymmetricOperatorField (fun _ : Fin ((n + n) + m * α) → ℝ ↦ piZeroMatrix n m α) :=
  fun _ ↦ piZeroMatrix_transpose n m α

/-- The constant operator field `fun _ ↦ piZeroMatrix n m α` is a Poisson operator field. -/
theorem isPoissonOperatorField_piZeroMatrix (n m α : ℕ) :
    IsPoissonOperatorField (fun _ : Fin ((n + n) + m * α) → ℝ ↦ piZeroMatrix n m α) :=
  isPoissonOperatorField_const_of_transpose_eq_neg (piZeroMatrix_transpose n m α)

@[grind =] theorem noncanonicalHamiltonianVec_piZeroMatrix_extLam
    (H : (Fin ((n + n) + m * α) → ℝ) → ℝ) (ξ : Fin ((n + n) + m * α) → ℝ) (p : Fin n) :
    noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) H ξ (extLamIdx p) =
      partialDeriv (extMuIdx p) H ξ := by
  rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (extMuIdx p)]
  · rw [piZeroMatrix_extLam_extMu, grad_apply]; simp
  · intro idx _ hne
    rcases extIdx_cases idx with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨k, j, rfl⟩
    · rw [piZeroMatrix_extLam_extLam, zero_mul]
    · have hpq : p ≠ q := fun h ↦ hne (congrArg extMuIdx h.symm)
      rw [piZeroMatrix_extLam_extMu, ite_eq_right_iff.mpr fun h ↦ (hpq h).elim, zero_mul]
    · rw [piZeroMatrix_extCasimir_right, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[grind =] theorem noncanonicalHamiltonianVec_piZeroMatrix_extMu
    (H : (Fin ((n + n) + m * α) → ℝ) → ℝ) (ξ : Fin ((n + n) + m * α) → ℝ) (p : Fin n) :
    noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) H ξ (extMuIdx p) =
      -partialDeriv (extLamIdx p) H ξ := by
  rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (extLamIdx p)]
  · rw [piZeroMatrix_extMu_extLam, grad_apply]; simp
  · intro idx _ hne
    rcases extIdx_cases idx with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨k, j, rfl⟩
    · have hpq : p ≠ q := fun h ↦ hne (congrArg extLamIdx h.symm)
      rw [piZeroMatrix_extMu_extLam, ite_eq_right_iff.mpr fun h ↦ (hpq h).elim, zero_mul]
    · rw [piZeroMatrix_extMu_extMu, zero_mul]
    · rw [piZeroMatrix_extCasimir_right, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

@[grind =] theorem noncanonicalHamiltonianVec_piZeroMatrix_extCasimir
    (H : (Fin ((n + n) + m * α) → ℝ) → ℝ) (ξ : Fin ((n + n) + m * α) → ℝ)
    (k : Fin m) (j : Fin α) :
    noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) H ξ (extCasimirIdx k j) = 0 := by
  rw [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun idx _ ↦ by rw [piZeroMatrix_extCasimir_left, zero_mul]

/-- Split a sum over `Fin ((n + n) + m * α)` into position and momentum sums when the Casimir
entries vanish. -/
theorem sum_extIdx_of_casimir_zero (f : Fin ((n + n) + m * α) → ℝ)
    (hcas : ∀ k j, f (extCasimirIdx k j) = 0) :
    (∑ b, f b) = (∑ r : Fin n, f (extLamIdx r)) + ∑ r : Fin n, f (extMuIdx r) := by
  rw [← Equiv.sum_comp (@finSumFinEquiv (n + n) (m * α)) f,
    Fintype.sum_sum_type, ← Equiv.sum_comp (@finSumFinEquiv n n) _,
    Fintype.sum_sum_type, ← Equiv.sum_comp (@finProdFinEquiv m α) _]
  have hcas_sum : (∑ kj : Fin m × Fin α,
      f (finSumFinEquiv (Sum.inr (finProdFinEquiv kj)))) = 0 :=
    Finset.sum_eq_zero fun kj _ ↦ hcas kj.1 kj.2
  rw [hcas_sum, add_zero]
  rfl

/-- Explicit coordinate formula for the canonical degenerate Poisson bracket `{F, G}_{\pi_0}`. -/
theorem noncanonicalBracket_piZeroMatrix_apply
    (F G : (Fin ((n + n) + m * α) → ℝ) → ℝ) (ξ : Fin ((n + n) + m * α) → ℝ) :
    noncanonicalBracket (fun _ ↦ piZeroMatrix n m α) F G ξ =
      ∑ r : Fin n, (partialDeriv (extLamIdx r) F ξ * partialDeriv (extMuIdx r) G ξ -
        partialDeriv (extMuIdx r) F ξ * partialDeriv (extLamIdx r) G ξ) := by
  have hvec : ∀ (H : (Fin ((n + n) + m * α) → ℝ) → ℝ) (y : Fin ((n + n) + m * α) → ℝ)
      (idx : Fin ((n + n) + m * α)),
      noncanonicalHamiltonianVec (fun _ ↦ piZeroMatrix n m α) H y idx =
        ((piZeroMatrix n m α).mulVec (grad H y)) idx :=
    fun H y idx ↦ noncanonicalHamiltonianVec_apply (fun _ ↦ piZeroMatrix n m α) H y idx
  rw [noncanonicalBracket_apply, dotProduct,
    sum_extIdx_of_casimir_zero _ fun k j ↦ by
      rw [← hvec, noncanonicalHamiltonianVec_piZeroMatrix_extCasimir, mul_zero],
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [grad_apply, grad_apply, ← hvec, ← hvec,
    noncanonicalHamiltonianVec_piZeroMatrix_extLam,
    noncanonicalHamiltonianVec_piZeroMatrix_extMu]
  ring

/-- Every Casimir/parameter coordinate $c_{j+1}^{(k)}$ is a Casimir invariant of $\pi_0$. -/
theorem isCasimirInvariant_piZeroMatrix_casimir (k : Fin m) (j : Fin α) :
    IsCasimirInvariant (fun _ : Fin ((n + n) + m * α) → ℝ ↦ piZeroMatrix n m α)
      (extCasimirCoord k j) := by
  refine (isSkewSymmetricOperatorField_piZeroMatrix n m α).isCasimirInvariant_of_grad_isKernelField
    fun ξ ↦ ?_
  ext idx; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (extCasimirIdx k j)]
  · rw [piZeroMatrix_extCasimir_right, zero_mul, Pi.zero_apply]
  · intro idx' _ hne
    rw [grad_apply, extCasimirCoord_def, partialDeriv_coord_of_ne hne ξ, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

end ExtendedPhaseSpace

end Papers.arxiv_2401_04673
