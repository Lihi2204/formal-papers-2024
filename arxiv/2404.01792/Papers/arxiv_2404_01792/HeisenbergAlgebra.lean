module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01792.YangAlgebra
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
public import PaperLib.RingTheory.WeylAlgebra.Simplicity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Generalized Heisenberg Algebra, Weyl Realizations, and $K$–$k$ Component Transformations

Formalization of Section 3 (lines 286–337) and lines 368, 387 of Martinić-Bilać, Meljanac, and
Mignemi, "Realizations and star-product of doubly $\kappa$-deformed Yang models"
(`arXiv:2404.01792v1`), under standard Lean axioms.

## Main declarations

- `Pair6`, `card_pair6`: $15$-element ordered-pair index on $\mathrm{Fin}\,6$.
- `IsHeisenbergPair`, `IsHeisenbergPair.map`, `weylHeisX`, `weylHeisK` (with `_def`, `_apply`,
  `_apply_lt`, `_apply_gt`, `_self`), `weylHeis_isHeisenbergPair`, `weylHeis_nontrivial_witness`:
  $6\mathrm{D}$ Heisenberg algebra (`eq:heis`, `eq:HEIS`) and `WeylAlgebra R Pair6` realization.
- `polyDiffHeisX`, `polyDiffHeisK` (`_def`, `_apply`, `_apply_lt`),
  `polyDiffHeis_isHeisenbergPair`: differential realization on `MvPolynomial Pair6 R` (line 368).
- `lowerFirstIndex`, `lowerSecondIndex`, `lowerBothIndices` (`_def`, `_apply`,
  `lowerBothIndices_eq_lowerFirstIndex_lowerSecondIndex`,
  `lowerSecondIndex_eq_neg_lowerFirstIndex`), `IsHeisenbergPair.congruence`,
  `IsHeisenbergPair.lowerTriangularS`: index lowering (lines 303, 387) and congruence (`eq:HEIS`).
- `heisQ`, `heisY`, `heisW`, $4\mathrm{D}$ canonical brackets (`heis_X_Q_bracket`,
  `heis_P_Y_bracket`, `heis_H_W_bracket`, `heis_M_K_bracket`, and $12$ vanishing cross-brackets).
- `lowerTriangularS_heisK_ij`, `lowerTriangularS_heisQ`, `lowerTriangularS_heisY`,
  `lowerTriangularS_heisW`, `lowerTriangularSInv_heisK_ij`, `lowerTriangularSInv_heisQ`,
  `lowerTriangularSInv_heisY`, `lowerTriangularSInv_heisW`, and `WeylAlgebra ℂ Pair6`
  counterexamples (`heisK_eq311_paper_counterexample`, `heisK_eq313_paper_counterexample`,
  `heisK_eq315_paper_counterexample`) to eqs. (311), (313), and (315).
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Pair index `Pair6`, abstract Heisenberg pairs, and Weyl realizations -/

/-- Strictly ordered index pairs $(\mu, \nu)$ with $\mu < \nu$ in $\mathrm{Fin}\,6$. -/
abbrev Pair6 : Type := { p : Fin 6 × Fin 6 // p.1 < p.2 }

/-- Cardinality of `Pair6` is $\binom{6}{2} = 15$. -/
theorem card_pair6 : Fintype.card Pair6 = 15 := by decide

/-- Abstract $6\mathrm{D}$ generalized Heisenberg algebra generators $(x_{\mu\nu}, k^{\mu\nu})$
satisfying antisymmetry, zero diagonal, mutual commutativity, and canonical brackets
(eqs. `eq:heis`, `eq:HEIS`). -/
structure IsHeisenbergPair {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (i : R) (x k : Fin 6 → Fin 6 → A) : Prop where
  x_antisymm : ∀ μ ν : Fin 6, x μ ν = -x ν μ
  x_diag : ∀ μ : Fin 6, x μ μ = 0
  k_antisymm : ∀ μ ν : Fin 6, k μ ν = -k ν μ
  k_diag : ∀ μ : Fin 6, k μ μ = 0
  x_comm : ∀ μ ν ρ σ : Fin 6, ⁅x μ ν, x ρ σ⁆ = 0
  k_comm : ∀ μ ν ρ σ : Fin 6, ⁅k μ ν, k ρ σ⁆ = 0
  xk_comm : ∀ μ ν ρ σ : Fin 6, ⁅x μ ν, k ρ σ⁆ =
    i • (((if μ = ρ ∧ ν = σ then 1 else 0) - (if μ = σ ∧ ν = ρ then 1 else 0)) : A)

/-- Pushforward of `IsHeisenbergPair` along an $R$-algebra homomorphism. -/
theorem IsHeisenbergPair.map {R A B : Type*} [CommRing R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {i : R} {x k : Fin 6 → Fin 6 → A}
    (h : IsHeisenbergPair i x k) :
    IsHeisenbergPair i (fun μ ν => f (x μ ν)) (fun μ ν => f (k μ ν)) where
  x_antisymm μ ν := by rw [h.x_antisymm μ ν, map_neg]
  x_diag μ := by rw [h.x_diag μ, map_zero]
  k_antisymm μ ν := by rw [h.k_antisymm μ ν, map_neg]
  k_diag μ := by rw [h.k_diag μ, map_zero]
  x_comm μ ν ρ σ := by simpa [Ring.lie_def] using congrArg f (h.x_comm μ ν ρ σ)
  k_comm μ ν ρ σ := by simpa [Ring.lie_def] using congrArg f (h.k_comm μ ν ρ σ)
  xk_comm μ ν ρ σ := by
    by_cases h1 : μ = ρ ∧ ν = σ <;> by_cases h2 : μ = σ ∧ ν = ρ <;>
      simpa [Ring.lie_def, h1, h2] using congrArg f (h.xk_comm μ ν ρ σ)

/-- Canonical coordinate generators $x_{\mu\nu}$ in `WeylAlgebra R Pair6` (eq. 294). -/
def weylHeisX (R : Type*) [CommRing R] (μ ν : Fin 6) : WeylAlgebra R Pair6 :=
  if h : μ < ν then WeylAlgebra.X R ⟨(μ, ν), h⟩
  else if h' : ν < μ then -WeylAlgebra.X R ⟨(ν, μ), h'⟩ else 0
theorem weylHeisX_def (R : Type*) [CommRing R] : weylHeisX R = fun μ ν =>
    if h : μ < ν then WeylAlgebra.X R ⟨(μ, ν), h⟩
    else if h' : ν < μ then -WeylAlgebra.X R ⟨(ν, μ), h'⟩ else 0 := by funext μ ν; rw [weylHeisX]
@[simp] theorem weylHeisX_apply (R : Type*) [CommRing R] (μ ν : Fin 6) : weylHeisX R μ ν =
    if h : μ < ν then WeylAlgebra.X R ⟨(μ, ν), h⟩
    else if h' : ν < μ then -WeylAlgebra.X R ⟨(ν, μ), h'⟩ else 0 := by rw [weylHeisX]
theorem weylHeisX_apply_lt (R : Type*) [CommRing R] {μ ν : Fin 6} (h : μ < ν) :
    weylHeisX R μ ν = WeylAlgebra.X R ⟨(μ, ν), h⟩ := by simp [h]
theorem weylHeisX_apply_gt (R : Type*) [CommRing R] {μ ν : Fin 6} (h : ν < μ) :
    weylHeisX R μ ν = -WeylAlgebra.X R ⟨(ν, μ), h⟩ := by simp [not_lt_of_gt h, h]
theorem weylHeisX_self (R : Type*) [CommRing R] (μ : Fin 6) : weylHeisX R μ μ = 0 := by simp

/-- Canonical conjugate momentum generators $k^{\mu\nu}$ in `WeylAlgebra R Pair6` (eq. 294). -/
def weylHeisK (R : Type*) [CommRing R] (i : R) (μ ν : Fin 6) : WeylAlgebra R Pair6 :=
  if h : μ < ν then (-i) • WeylAlgebra.D R ⟨(μ, ν), h⟩
  else if h' : ν < μ then i • WeylAlgebra.D R ⟨(ν, μ), h'⟩ else 0
theorem weylHeisK_def (R : Type*) [CommRing R] (i : R) : weylHeisK R i = fun μ ν =>
    if h : μ < ν then (-i) • WeylAlgebra.D R ⟨(μ, ν), h⟩ else
    if h' : ν < μ then i • WeylAlgebra.D R ⟨(ν, μ), h'⟩ else 0 := by funext μ ν; rw [weylHeisK]
@[simp] theorem weylHeisK_apply (R : Type*) [CommRing R] (i : R) (μ ν : Fin 6) :
    weylHeisK R i μ ν = if h : μ < ν then (-i) • WeylAlgebra.D R ⟨(μ, ν), h⟩
      else if h' : ν < μ then i • WeylAlgebra.D R ⟨(ν, μ), h'⟩ else 0 := by rw [weylHeisK]
theorem weylHeisK_apply_lt (R : Type*) [CommRing R] (i : R) {μ ν : Fin 6} (h : μ < ν) :
    weylHeisK R i μ ν = (-i) • WeylAlgebra.D R ⟨(μ, ν), h⟩ := by simp [h]
theorem weylHeisK_apply_gt (R : Type*) [CommRing R] (i : R) {μ ν : Fin 6} (h : ν < μ) :
    weylHeisK R i μ ν = i • WeylAlgebra.D R ⟨(ν, μ), h⟩ := by simp [not_lt_of_gt h, h]
theorem weylHeisK_self (R : Type*) [CommRing R] (i : R) (μ : Fin 6) :
    weylHeisK R i μ μ = 0 := by simp

private theorem weyl_XD_lie {R : Type*} [CommRing R] (p q : Pair6) :
    ⁅WeylAlgebra.X R p, WeylAlgebra.D R q⁆ =
      if p = q then (-1 : WeylAlgebra R Pair6) else 0 := by
  rw [Ring.lie_def]; by_cases hpq : p = q
  · subst hpq; rw [WeylAlgebra.D_mul_X_self, ite_eq_left_iff.mpr fun h => absurd rfl h]; abel
  · rw [WeylAlgebra.D_mul_X_of_ne (Ne.symm hpq), sub_self,
      ite_eq_right_iff.mpr fun h => absurd h hpq]

private theorem weylHeisX_neg_swap (R : Type*) [CommRing R] (μ ν : Fin 6) :
    weylHeisX R μ ν = -weylHeisX R ν μ := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · rw [weylHeisX_apply_lt R h, weylHeisX_apply_gt R h, neg_neg]
  · simp
  · rw [weylHeisX_apply_gt R h, weylHeisX_apply_lt R h]

private theorem weylHeisK_neg_swap (R : Type*) [CommRing R] (i : R) (μ ν : Fin 6) :
    weylHeisK R i μ ν = -weylHeisK R i ν μ := by
  rcases lt_trichotomy μ ν with h | rfl | h
  · rw [weylHeisK_apply_lt R i h, weylHeisK_apply_gt R i h, neg_smul]
  · simp
  · rw [weylHeisK_apply_gt R i h, weylHeisK_apply_lt R i h, neg_smul, neg_neg]

private theorem weyl_xk_lt_lt {R : Type*} [CommRing R] (i : R) {μ ν ρ σ : Fin 6}
    (h1 : μ < ν) (h2 : ρ < σ) : ⁅weylHeisX R μ ν, weylHeisK R i ρ σ⁆ = i •
      (((if μ = ρ ∧ ν = σ then 1 else 0) - (if μ = σ ∧ ν = ρ then 1 else 0)) :
        WeylAlgebra R Pair6) := by
  rw [weylHeisX_apply_lt R h1, weylHeisK_apply_lt R i h2, lie_smul, weyl_XD_lie]
  have hne : ¬(μ = σ ∧ ν = ρ) := by rintro ⟨rfl, rfl⟩; exact lt_asymm h1 h2
  by_cases hp : (⟨(μ, ν), h1⟩ : Pair6) = ⟨(ρ, σ), h2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Subtype.ext_iff.mp hp); simp [hne, neg_smul]
  · simp [hp, hne, show ¬(μ = ρ ∧ ν = σ) from fun ⟨a, b⟩ => hp (Subtype.ext (Prod.ext a b))]

/-- Canonical generators `(weylHeisX R, weylHeisK R i)` in `WeylAlgebra R Pair6` satisfy
`IsHeisenbergPair` (eq. 294). -/
theorem weylHeis_isHeisenbergPair {R : Type*} [CommRing R] (i : R) :
    IsHeisenbergPair i (weylHeisX R) (weylHeisK R i) where
  x_antisymm := weylHeisX_neg_swap R; x_diag := weylHeisX_self R
  k_antisymm := weylHeisK_neg_swap R i; k_diag := weylHeisK_self R i
  x_comm μ ν ρ σ := by
    simp only [weylHeisX_apply]; split_ifs <;> simp [Ring.lie_def, WeylAlgebra.X_mul_X]
  k_comm μ ν ρ σ := by
    simp only [weylHeisK_apply]; split_ifs <;>
      simp [Ring.lie_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, WeylAlgebra.D_mul_D]
  xk_comm μ ν ρ σ := by
    rcases lt_trichotomy μ ν with h1 | rfl | h1 <;>
      rcases lt_trichotomy ρ σ with h2 | rfl | h2 <;>
      try (first | (rw [weylHeisX_self]; simp [and_comm]) | (rw [weylHeisK_self]; simp))
    · exact weyl_xk_lt_lt i h1 h2
    · rw [weylHeisK_neg_swap R i ρ σ, lie_neg, weyl_xk_lt_lt i h1 h2, ← smul_neg, neg_sub]
    · rw [weylHeisX_neg_swap R μ ν, neg_lie, weyl_xk_lt_lt i h1 h2, ← smul_neg, neg_sub]
      simp only [and_comm]
    · rw [weylHeisX_neg_swap R μ ν, weylHeisK_neg_swap R i ρ σ, neg_lie, lie_neg, neg_neg,
        weyl_xk_lt_lt i h1 h2]; simp only [and_comm]

/-- Nontriviality witness over $\mathbb{C}$ showing $[x_{01}, k^{01}] \ne 0$ in
`WeylAlgebra ℂ Pair6`. -/
theorem weylHeis_nontrivial_witness :
    IsHeisenbergPair Complex.I (weylHeisX ℂ) (weylHeisK ℂ Complex.I) ∧
      ⁅weylHeisX ℂ 0 1, weylHeisK ℂ Complex.I 0 1⁆ ≠ 0 := by
  have h := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨h, fun h0 => ?_⟩
  have hbr := h.xk_comm 0 1 0 1; rw [h0] at hbr
  have h1 : (Complex.I • (1 : WeylAlgebra ℂ Pair6)) = 0 := by simpa using hbr.symm
  have h2 := congrArg (fun T => MvPolynomial.constantCoeff
    ((WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6 T) 1)) h1
  simp [Algebra.smul_def] at h2

/-- Polynomial differential realization $X_{\mu\nu}$ on `MvPolynomial Pair6 R` (eq. 368). -/
noncomputable def polyDiffHeisX (R : Type*) [CommRing R] (μ ν : Fin 6) :
    Module.End R (MvPolynomial Pair6 R) :=
  WeylAlgebra.toPolynomialEndAlgHom R Pair6 (weylHeisX R μ ν)
theorem polyDiffHeisX_def (R : Type*) [CommRing R] : polyDiffHeisX R = fun μ ν =>
    WeylAlgebra.toPolynomialEndAlgHom R Pair6 (weylHeisX R μ ν) := by
  funext μ ν; rw [polyDiffHeisX]
@[simp] theorem polyDiffHeisX_apply (R : Type*) [CommRing R] (μ ν : Fin 6)
    (f : MvPolynomial Pair6 R) : polyDiffHeisX R μ ν f =
      WeylAlgebra.toPolynomialEndAlgHom R Pair6 (weylHeisX R μ ν) f := by rw [polyDiffHeisX]
theorem polyDiffHeisX_apply_lt (R : Type*) [CommRing R] {μ ν : Fin 6} (h : μ < ν)
    (f : MvPolynomial Pair6 R) : polyDiffHeisX R μ ν f = MvPolynomial.X ⟨(μ, ν), h⟩ * f := by
  rw [polyDiffHeisX_apply, weylHeisX_apply_lt R h]; simp

/-- Polynomial differential realization $K^{\mu\nu}$ on `MvPolynomial Pair6 R` (eq. 368). -/
noncomputable def polyDiffHeisK (R : Type*) [CommRing R] (i : R) (μ ν : Fin 6) :
    Module.End R (MvPolynomial Pair6 R) :=
  WeylAlgebra.toPolynomialEndAlgHom R Pair6 (weylHeisK R i μ ν)
theorem polyDiffHeisK_def (R : Type*) [CommRing R] (i : R) : polyDiffHeisK R i = fun μ ν =>
    WeylAlgebra.toPolynomialEndAlgHom R Pair6 (weylHeisK R i μ ν) := by
  funext μ ν; rw [polyDiffHeisK]
@[simp] theorem polyDiffHeisK_apply (R : Type*) [CommRing R] (i : R) (μ ν : Fin 6)
    (f : MvPolynomial Pair6 R) : polyDiffHeisK R i μ ν f =
      WeylAlgebra.toPolynomialEndAlgHom R Pair6 (weylHeisK R i μ ν) f := by rw [polyDiffHeisK]
theorem polyDiffHeisK_apply_lt (R : Type*) [CommRing R] (i : R) {μ ν : Fin 6} (h : μ < ν)
    (f : MvPolynomial Pair6 R) :
    polyDiffHeisK R i μ ν f = (-i) • MvPolynomial.pderiv ⟨(μ, ν), h⟩ f := by
  rw [polyDiffHeisK_apply, weylHeisK_apply_lt R i h]; simp

/-- Polynomial differential operators `(polyDiffHeisX R, polyDiffHeisK R i)` form a
Heisenberg pair. -/
theorem polyDiffHeis_isHeisenbergPair {R : Type*} [CommRing R] (i : R) :
    IsHeisenbergPair i (polyDiffHeisX R) (polyDiffHeisK R i) := by
  simpa [polyDiffHeisX_def, polyDiffHeisK_def] using
    (weylHeis_isHeisenbergPair (R := R) i).map (WeylAlgebra.toPolynomialEndAlgHom R Pair6)

/-! ### 2. Metric index-lowering helpers and congruence pushforward (eqs. 297, 300–303, 387) -/

/-- Lowering the first index:
$K_\mu{}^\nu = \sum_\tau g_{\mu\tau} K^{\tau\nu}$ (eqs. 303, 387). -/
def lowerFirstIndex {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A :=
  ∑ τ : Fin 6, g μ τ • K τ ν
theorem lowerFirstIndex_def {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) :
    lowerFirstIndex g K = fun μ ν => ∑ τ : Fin 6, g μ τ • K τ ν := by
  funext μ ν; rw [lowerFirstIndex]
@[simp] theorem lowerFirstIndex_apply {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    lowerFirstIndex g K μ ν = ∑ τ : Fin 6, g μ τ • K τ ν := by rw [lowerFirstIndex]

/-- Lowering the second index:
$K^\mu{}_\nu = \sum_\tau g_{\tau\nu} K^{\mu\tau}$ (eqs. 303, 387). -/
def lowerSecondIndex {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A :=
  ∑ τ : Fin 6, g τ ν • K μ τ
theorem lowerSecondIndex_def {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) :
    lowerSecondIndex g K = fun μ ν => ∑ τ : Fin 6, g τ ν • K μ τ := by
  funext μ ν; rw [lowerSecondIndex]
@[simp] theorem lowerSecondIndex_apply {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    lowerSecondIndex g K μ ν = ∑ τ : Fin 6, g τ ν • K μ τ := by rw [lowerSecondIndex]

/-- Lowering both indices: $K_{\mu\nu} = (\mathrm{congruentGen}\; g\; K)_{\mu\nu}$ (eq. 303). -/
def lowerBothIndices {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) : A :=
  congruentGen g K μ ν
theorem lowerBothIndices_def {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) :
    lowerBothIndices g K = congruentGen g K := by funext μ ν; rw [lowerBothIndices]
@[simp] theorem lowerBothIndices_apply {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (g : Matrix (Fin 6) (Fin 6) R) (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    lowerBothIndices g K μ ν = congruentGen g K μ ν := by rw [lowerBothIndices]

theorem lowerBothIndices_eq_lowerFirstIndex_lowerSecondIndex {R A : Type*} [CommRing R]
    [AddCommMonoid A] [Module R A] {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g)
    (K : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    lowerBothIndices g K μ ν = lowerFirstIndex g (lowerSecondIndex g K) μ ν := by
  simp only [lowerBothIndices_apply, congruentGen_def, lowerFirstIndex_apply,
    lowerSecondIndex_apply, Finset.smul_sum, smul_smul]
  nth_rw 4 [← hg]; simp only [Matrix.transpose_apply]

theorem lowerSecondIndex_eq_neg_lowerFirstIndex {R A : Type*} [Ring R] [AddCommGroup A]
    [Module R A] {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) {K : Fin 6 → Fin 6 → A}
    (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (μ ν : Fin 6) :
    lowerSecondIndex g K μ ν = -lowerFirstIndex g K ν μ := by
  simp only [lowerSecondIndex_apply, lowerFirstIndex_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [show g ν τ = g τ ν by simpa using congrFun (congrFun hg τ) ν, hK μ τ, smul_neg]

private theorem congruentGen_antisymm {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (S : Matrix (Fin 6) (Fin 6) R) {x : Fin 6 → Fin 6 → A} (hx : ∀ μ ν, x μ ν = -x ν μ)
    (μ ν : Fin 6) : congruentGen S x μ ν = -congruentGen S x ν μ := by
  apply eq_neg_of_add_eq_zero_left; simp only [congruentGen_def]
  nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun γ _ => ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun δ _ => by
    rw [mul_comm (S ν δ) (S μ γ), ← smul_add, hx γ δ, neg_add_cancel, smul_zero]

private theorem congruentGen_diag {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (S : Matrix (Fin 6) (Fin 6) R) {x : Fin 6 → Fin 6 → A} (hx_anti : ∀ μ ν, x μ ν = -x ν μ)
    (hx_diag : ∀ μ, x μ μ = 0) (μ : Fin 6) : congruentGen S x μ μ = 0 := by
  simp only [congruentGen_def]
  exact fin_sum_skew_zero (fun γ δ => (S μ γ * S μ δ) • x γ δ)
    (fun γ δ => by rw [hx_anti γ δ, smul_neg, mul_comm (S μ γ) (S μ δ)])
    (fun γ => by rw [hx_diag γ, smul_zero])

private theorem finset_sum_lie {ι A : Type*} [Ring A] (s : Finset ι) (f : ι → A) (y : A) :
    ⁅∑ x ∈ s, f x, y⁆ = ∑ x ∈ s, ⁅f x, y⁆ :=
  map_sum (AddMonoidHom.mk' (fun z : A => ⁅z, y⁆) fun _ _ => add_lie _ _ _) f s

private theorem finset_lie_sum {ι A : Type*} [Ring A] (s : Finset ι) (x : A) (g : ι → A) :
    ⁅x, ∑ y ∈ s, g y⁆ = ∑ y ∈ s, ⁅x, g y⁆ :=
  map_sum (AddMonoidHom.mk' (fun z : A => ⁅x, z⁆) fun _ _ => lie_add _ _ _) g s

private theorem congruentGen_comm {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : Matrix (Fin 6) (Fin 6) R) {x : Fin 6 → Fin 6 → A} (hx : ∀ μ ν ρ σ, ⁅x μ ν, x ρ σ⁆ = 0)
    (μ ν ρ σ : Fin 6) : ⁅congruentGen S x μ ν, congruentGen S x ρ σ⁆ = 0 := by
  simp only [congruentGen_def, finset_sum_lie, smul_lie, finset_lie_sum, lie_smul, hx,
    smul_zero, Finset.sum_const_zero]

private theorem sum4_heis_delta {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (u₁ u₂ v₁ v₂ : Fin 6 → R) (c : R) :
    (∑ γ : Fin 6, ∑ δ : Fin 6, ∑ α : Fin 6, ∑ β : Fin 6,
      (u₁ γ * u₂ δ * (v₁ α * v₂ β * c)) • (if γ = α ∧ δ = β then (1 : A) else 0)) =
      ((∑ γ, u₁ γ * v₁ γ) * (∑ δ, u₂ δ * v₂ δ)) • (c • (1 : A)) := by
  have h1 (γ δ α : Fin 6) : (∑ β : Fin 6, (u₁ γ * u₂ δ * (v₁ α * v₂ β * c)) •
      (if γ = α ∧ δ = β then (1 : A) else 0)) =
      if γ = α then (u₁ γ * u₂ δ * (v₁ α * v₂ δ * c)) • (1 : A) else 0 := by
    by_cases h : γ = α <;> simp [h]
  simp_rw [h1]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_smul, ← Finset.sum_smul]
  congr 1; simp only [Finset.sum_mul]; simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Congruence pushforward preserves `IsHeisenbergPair` (eqs. 297, 301). -/
theorem IsHeisenbergPair.congruence {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {i : R} {x k : Fin 6 → Fin 6 → A} (h : IsHeisenbergPair i x k)
    (S SInv : Matrix (Fin 6) (Fin 6) R) (hSS : S * SInv = 1) (_hSS' : SInv * S = 1) :
    IsHeisenbergPair i (congruentGen S x) (congruentGen SInvᵀ k) where
  x_antisymm := congruentGen_antisymm S h.x_antisymm
  x_diag := congruentGen_diag S h.x_antisymm h.x_diag
  k_antisymm := congruentGen_antisymm SInvᵀ h.k_antisymm
  k_diag := congruentGen_diag SInvᵀ h.k_antisymm h.k_diag
  x_comm := congruentGen_comm S h.x_comm
  k_comm := congruentGen_comm SInvᵀ h.k_comm
  xk_comm μ ν ρ σ := by
    rw [congruentGen_def, congruentGen_def]
    simp_rw [finset_sum_lie, smul_lie, finset_lie_sum, lie_smul, h.xk_comm,
      Matrix.transpose_apply, Finset.smul_sum, smul_smul, smul_sub, Finset.sum_sub_distrib]
    have h1 := sum4_heis_delta (S μ) (S ν) (fun α => SInv α ρ) (fun β => SInv β σ) i (A := A)
    have h2' : (∑ γ : Fin 6, ∑ δ : Fin 6, ∑ α : Fin 6, ∑ β : Fin 6,
        (S μ γ * S ν δ * (SInv α ρ * SInv β σ * i)) •
          (if γ = β ∧ δ = α then (1 : A) else 0)) =
        ((∑ γ, S μ γ * SInv γ σ) * (∑ δ, S ν δ * SInv δ ρ)) • (i • (1 : A)) := by
      rw [← sum4_heis_delta (S μ) (S ν) (fun β => SInv β σ) (fun α => SInv α ρ) i (A := A)]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by congr 1; ring
    have hm (x y : Fin 6) : ∑ γ : Fin 6, S x γ * SInv γ y = if x = y then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hSS x) y
    have hr (a b c d : Fin 6) : ((if a = c then (1 : R) else 0) * (if b = d then 1 else 0)) •
        (i • (1 : A)) = i • (if a = c ∧ b = d then (1 : A) else 0) := by
      by_cases hac : a = c <;> by_cases hbd : b = d <;> simp [hac, hbd]
    rw [h1, h2', hm μ ρ, hm ν σ, hm μ σ, hm ν ρ, hr μ ν ρ σ, hr μ ν σ ρ]

/-- Specialization of `IsHeisenbergPair.congruence` to `lowerTriangularS` and
`lowerTriangularSInv`. -/
theorem IsHeisenbergPair.lowerTriangularS {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {i : R} {x k : Fin 6 → Fin 6 → A} (h : IsHeisenbergPair i x k)
    {σ σInv τ τInv : R} (υ : R) (a b : Fin 4 → R) (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) :
    IsHeisenbergPair i (congruentGen (Papers.arxiv_2404_01792.lowerTriangularS σ υ τ a b) x)
      (congruentGen (lowerTriangularSInv σInv υ τInv a b)ᵀ k) :=
  h.congruence _ _ (lowerTriangularS_mul_lowerTriangularSInv υ a b hσ hτ)
    (lowerTriangularSInv_mul_lowerTriangularS υ a b hσ hτ)

/-! ### 3. 4D decomposition and canonical brackets (eqs. 307, 329, 331, 335) -/

/-- Conjugate $4\mathrm{D}$ position-momentum $Q^i = \beta^{-1} K^{i4}$ (eqs. 329, 331). -/
def heisQ {R A : Type*} [SMul R A] (βInv : R) (K : Fin 6 → Fin 6 → A) (i : Fin 4) : A :=
  βInv • K (i.castAdd 2) 4
theorem heisQ_def {R A : Type*} [SMul R A] (βInv : R) (K : Fin 6 → Fin 6 → A) :
    heisQ βInv K = fun i => βInv • K (i.castAdd 2) 4 := by funext i; rw [heisQ]
@[simp] theorem heisQ_apply {R A : Type*} [SMul R A] (βInv : R) (K : Fin 6 → Fin 6 → A)
    (i : Fin 4) : heisQ βInv K i = βInv • K (i.castAdd 2) 4 := by rw [heisQ]

/-- Conjugate $4\mathrm{D}$ momentum-momentum $Y^i = \alpha^{-1} K^{i5}$ (eqs. 329, 331). -/
def heisY {R A : Type*} [SMul R A] (αInv : R) (K : Fin 6 → Fin 6 → A) (i : Fin 4) : A :=
  αInv • K (i.castAdd 2) 5
theorem heisY_def {R A : Type*} [SMul R A] (αInv : R) (K : Fin 6 → Fin 6 → A) :
    heisY αInv K = fun i => αInv • K (i.castAdd 2) 5 := by funext i; rw [heisY]
@[simp] theorem heisY_apply {R A : Type*} [SMul R A] (αInv : R) (K : Fin 6 → Fin 6 → A)
    (i : Fin 4) : heisY αInv K i = αInv • K (i.castAdd 2) 5 := by rw [heisY]

/-- Conjugate scalar momentum $W = \alpha^{-1}\beta^{-1} K^{45}$ (eqs. 329, 331). -/
def heisW {R A : Type*} [Mul R] [SMul R A] (αInv βInv : R) (K : Fin 6 → Fin 6 → A) : A :=
  (αInv * βInv) • K 4 5
theorem heisW_def {R A : Type*} [Mul R] [SMul R A] (αInv βInv : R) :
    heisW αInv βInv = fun K : Fin 6 → Fin 6 → A => (αInv * βInv) • K 4 5 := by
  funext K; rw [heisW]
@[simp] theorem heisW_apply {R A : Type*} [Mul R] [SMul R A] (αInv βInv : R)
    (K : Fin 6 → Fin 6 → A) : heisW αInv βInv K = (αInv * βInv) • K 4 5 := by rw [heisW]

section CanonicalBrackets

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable {i0 : R} {X K : Fin 6 → Fin 6 → A}

/-- Canonical $4\mathrm{D}$ bracket $[X_j, Q^l] = i\,\delta_{jl}$ (eq. 335). -/
theorem heis_X_Q_bracket (h : IsHeisenbergPair i0 X K) (β βInv : R) (hβ : β * βInv = 1)
    (j l : Fin 4) : ⁅yangX β X j, heisQ βInv K l⁆ = i0 • ((if j = l then 1 else 0) : A) := by
  simp only [yangX_def, heisQ_apply, smul_lie, lie_smul, h.xk_comm, castAdd2_eq_iff,
    castAdd_ne_four j, (castAdd_ne_four l).symm, false_and, ↓reduceIte, sub_zero, and_true]
  rw [smul_smul, mul_comm βInv β, hβ, one_smul]

/-- Canonical $4\mathrm{D}$ bracket $[P_j, Y^l] = i\,\delta_{jl}$ (eq. 335). -/
theorem heis_P_Y_bracket (h : IsHeisenbergPair i0 X K) (α αInv : R) (hα : α * αInv = 1)
    (j l : Fin 4) : ⁅yangP α X j, heisY αInv K l⁆ = i0 • ((if j = l then 1 else 0) : A) := by
  simp only [yangP_def, heisY_apply, smul_lie, lie_smul, h.xk_comm, castAdd2_eq_iff,
    castAdd_ne_five j, (castAdd_ne_five l).symm, false_and, ↓reduceIte, sub_zero, and_true]
  rw [smul_smul, mul_comm αInv α, hα, one_smul]

/-- Canonical $4\mathrm{D}$ bracket $[H, W] = i$ (eq. 335). -/
theorem heis_H_W_bracket (h : IsHeisenbergPair i0 X K) (α αInv β βInv : R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1) :
    ⁅yangH α β X, heisW αInv βInv K⁆ = i0 • (1 : A) := by
  simp only [yangH_def, heisW_apply, smul_lie, lie_smul, h.xk_comm]
  rw [smul_smul, show (αInv * βInv) * (α * β) = (α * αInv) * (β * βInv) by ring, hα, hβ, mul_one,
    one_smul]; norm_num

-- Vanishing cross-brackets of $X_j$
theorem heis_X_Y_bracket (h : IsHeisenbergPair i0 X K) (β αInv : R) (j l : Fin 4) :
    ⁅yangX β X j, heisY αInv K l⁆ = 0 := by
  simp [yangX_def, h.xk_comm, castAdd_ne_five j, (castAdd_ne_four l).symm]
theorem heis_X_W_bracket (h : IsHeisenbergPair i0 X K) (β αInv βInv : R) (j : Fin 4) :
    ⁅yangX β X j, heisW αInv βInv K⁆ = 0 := by
  simp [yangX_def, h.xk_comm, castAdd_ne_four j, castAdd_ne_five j]
theorem heis_X_K_bracket (h : IsHeisenbergPair i0 X K) (β : R) (j m n : Fin 4) :
    ⁅yangX β X j, yangM K m n⁆ = 0 := by
  simp [yangX_def, yangM_def, h.xk_comm, (castAdd_ne_four m).symm, (castAdd_ne_four n).symm]

-- Vanishing cross-brackets of $P_j$
theorem heis_P_Q_bracket (h : IsHeisenbergPair i0 X K) (α βInv : R) (j l : Fin 4) :
    ⁅yangP α X j, heisQ βInv K l⁆ = 0 := by
  simp [yangP_def, h.xk_comm, castAdd_ne_four j, (castAdd_ne_five l).symm]
theorem heis_P_W_bracket (h : IsHeisenbergPair i0 X K) (α αInv βInv : R) (j : Fin 4) :
    ⁅yangP α X j, heisW αInv βInv K⁆ = 0 := by
  simp [yangP_def, h.xk_comm, castAdd_ne_four j, castAdd_ne_five j]
theorem heis_P_K_bracket (h : IsHeisenbergPair i0 X K) (α : R) (j m n : Fin 4) :
    ⁅yangP α X j, yangM K m n⁆ = 0 := by
  simp [yangP_def, yangM_def, h.xk_comm, (castAdd_ne_five m).symm, (castAdd_ne_five n).symm]

-- Vanishing cross-brackets of $H$
theorem heis_H_Q_bracket (h : IsHeisenbergPair i0 X K) (α β βInv : R) (l : Fin 4) :
    ⁅yangH α β X, heisQ βInv K l⁆ = 0 := by
  simp [yangH_def, h.xk_comm, (castAdd_ne_four l).symm, (castAdd_ne_five l).symm]
theorem heis_H_Y_bracket (h : IsHeisenbergPair i0 X K) (α β αInv : R) (l : Fin 4) :
    ⁅yangH α β X, heisY αInv K l⁆ = 0 := by
  simp [yangH_def, h.xk_comm, (castAdd_ne_four l).symm, (castAdd_ne_five l).symm]
theorem heis_H_K_bracket (h : IsHeisenbergPair i0 X K) (α β : R) (m n : Fin 4) :
    ⁅yangH α β X, yangM K m n⁆ = 0 := by
  simp [yangH_def, yangM_def, h.xk_comm, (castAdd_ne_four m).symm, (castAdd_ne_four n).symm]

-- Vanishing cross-brackets of $X_{jl}$
theorem heis_M_Q_bracket (h : IsHeisenbergPair i0 X K) (βInv : R) (j l m : Fin 4) :
    ⁅yangM X j l, heisQ βInv K m⁆ = 0 := by
  simp [yangM_def, h.xk_comm, castAdd_ne_four j, castAdd_ne_four l]
theorem heis_M_Y_bracket (h : IsHeisenbergPair i0 X K) (αInv : R) (j l m : Fin 4) :
    ⁅yangM X j l, heisY αInv K m⁆ = 0 := by
  simp [yangM_def, h.xk_comm, castAdd_ne_five j, castAdd_ne_five l]
theorem heis_M_W_bracket (h : IsHeisenbergPair i0 X K) (αInv βInv : R) (j l : Fin 4) :
    ⁅yangM X j l, heisW αInv βInv K⁆ = 0 := by
  simp [yangM_def, h.xk_comm, castAdd_ne_four j, castAdd_ne_four l]

/-- Canonical $4\mathrm{D}$ tensor bracket
$[X_{jl}, K^{mn}] = i(\delta_j^m \delta_l^n - \delta_j^n \delta_l^m)$. -/
theorem heis_M_K_bracket (h : IsHeisenbergPair i0 X K) (j l m n : Fin 4) :
    ⁅yangM X j l, yangM K m n⁆ =
      i0 • (((if j = m ∧ l = n then 1 else 0) - (if j = n ∧ l = m then 1 else 0)) : A) := by
  simp [yangM_def, h.xk_comm, castAdd2_eq_iff]

end CanonicalBrackets

/-! ### 4. Forward & inverse $K$–$k$ component relations (eqs. 311–327) and errata -/

private def lowerTriangularSInvSpec {R : Type*} [CommRing R] (σInv υ τInv : R)
    (a b : Fin 4 → R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun μ ν =>
    if _hμ : μ.1 < 4 then (if _hν : ν.1 < 4 then if μ = ν then 1 else 0 else 0)
    else if μ = 4 then
      (if hν : ν.1 < 4 then -σInv * raise4 a ⟨ν.1, hν⟩ else if ν = 4 then σInv else 0)
    else if hν : ν.1 < 4 then τInv * υ * σInv * raise4 a ⟨ν.1, hν⟩ - τInv * raise4 b ⟨ν.1, hν⟩
      else if ν = 4 then -(τInv * υ * σInv) else τInv

private theorem sInvSpec_topLeft {R : Type*} [CommRing R] (σInv υ τInv : R) (a b : Fin 4 → R)
    (i : Fin 4) (γ : Fin 6) : lowerTriangularSInvSpec σInv υ τInv a b (i.castAdd 2) γ =
      if γ = i.castAdd 2 then 1 else 0 := by
  induction γ using fin6_cases_castAdd with
  | h4 k => by_cases hik : i = k <;> simp [lowerTriangularSInvSpec, i.isLt, k.isLt, hik, eq_comm]
  | p4 => simp [lowerTriangularSInvSpec, i.isLt, (castAdd_ne_four i).symm]
  | p5 => simp [lowerTriangularSInvSpec, i.isLt, (castAdd_ne_five i).symm]

private theorem lowerTriangularSInv_eq_spec {R : Type*} [CommRing R]
    {σ σInv τ τInv : R} (υ : R) (a b : Fin 4 → R) (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) :
    lowerTriangularSInv σInv υ τInv a b = lowerTriangularSInvSpec σInv υ τInv a b := by
  have h4 (j : Fin 4) : (4 : Fin 6) ≠ j.castAdd 2 := (castAdd_ne_four j).symm
  have h5 (j : Fin 4) : (5 : Fin 6) ≠ j.castAdd 2 := (castAdd_ne_five j).symm
  have h4k (k : Fin 4) : lowerTriangularSInvSpec σInv υ τInv a b 4 (k.castAdd 2) =
      -σInv * raise4 a k := by simp [lowerTriangularSInvSpec, k.isLt, -raise4_apply]
  have h5k (k : Fin 4) : lowerTriangularSInvSpec σInv υ τInv a b 5 (k.castAdd 2) =
      τInv * υ * σInv * raise4 a k - τInv * raise4 b k := by
    simp [lowerTriangularSInvSpec, k.isLt, -raise4_apply]
  have ⟨h44, h45, h54, h55⟩ : lowerTriangularSInvSpec σInv υ τInv a b 4 4 = σInv ∧
      lowerTriangularSInvSpec σInv υ τInv a b 4 5 = 0 ∧
      lowerTriangularSInvSpec σInv υ τInv a b 5 4 = -(τInv * υ * σInv) ∧
      lowerTriangularSInvSpec σInv υ τInv a b 5 5 = τInv := by simp [lowerTriangularSInvSpec]
  have hmul : lowerTriangularS σ υ τ a b * lowerTriangularSInvSpec σInv υ τInv a b = 1 := by
    ext μ ν; simp only [Matrix.mul_apply, sum_fin6_split]
    induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd
    · simp [sInvSpec_topLeft, castAdd2_eq_iff, Matrix.one_apply]
    · simp [sInvSpec_topLeft, h44, h54, h4, castAdd_ne_four]
    · simp [sInvSpec_topLeft, h45, h55, h5, castAdd_ne_five]
    · next j =>
      suffices raise4 a j + σ * (-σInv * raise4 a j) = 0 by
        simpa [sInvSpec_topLeft, h4k, h5k, castAdd2_eq_iff, h4]
      rw [show raise4 a j + σ * (-σInv * raise4 a j) = raise4 a j * (1 - σ * σInv) by ring,
        hσ, sub_self, mul_zero]
    · simp [sInvSpec_topLeft, h44, h54, h4, hσ]
    · simp [sInvSpec_topLeft, h45, h55, h5]
    · next j =>
      suffices raise4 b j + υ * (-σInv * raise4 a j) +
          τ * (τInv * υ * σInv * raise4 a j - τInv * raise4 b j) = 0 by
        simpa [sInvSpec_topLeft, h4k, h5k, castAdd2_eq_iff, h5]
      rw [show raise4 b j + υ * (-σInv * raise4 a j) +
          τ * (τInv * υ * σInv * raise4 a j - τInv * raise4 b j) =
          raise4 b j * (1 - τ * τInv) + υ * σInv * raise4 a j * (τ * τInv - 1) by ring,
        hτ, sub_self, mul_zero, mul_zero, add_zero]
    · suffices υ * σInv + τ * -(τInv * υ * σInv) = 0 by
        simpa [sInvSpec_topLeft, h44, h54, h4]
      rw [show υ * σInv + τ * -(τInv * υ * σInv) = υ * σInv * (1 - τ * τInv) by ring,
        hτ, sub_self, mul_zero]
    · simp [sInvSpec_topLeft, h45, h55, h5, hτ]
  nth_rw 1 [← Matrix.mul_one (lowerTriangularSInv σInv υ τInv a b)]
  rw [← hmul, ← Matrix.mul_assoc, lowerTriangularSInv_mul_lowerTriangularS υ a b hσ hτ]; simp

private theorem sInvSpecT_row_castAdd {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A]
    (σInv υ τInv : R) (a b : Fin 4 → R) (i : Fin 4) (f : Fin 6 → A) :
    ∑ γ : Fin 6, (lowerTriangularSInvSpec σInv υ τInv a b)ᵀ (i.castAdd 2) γ • f γ =
      f (i.castAdd 2) + (-σInv * raise4 a i) • f 4 +
        (τInv * υ * σInv * raise4 a i - τInv * raise4 b i) • f 5 := by
  rw [sum_fin6_split]
  simp [Matrix.transpose_apply, lowerTriangularSInvSpec, i.isLt, -raise4_apply, castAdd2_eq_iff]
private theorem sInvSpecT_row_four {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A]
    (σInv υ τInv : R) (a b : Fin 4 → R) (f : Fin 6 → A) :
    ∑ γ : Fin 6, (lowerTriangularSInvSpec σInv υ τInv a b)ᵀ 4 γ • f γ =
      σInv • f 4 + (-(τInv * υ * σInv)) • f 5 := by
  rw [sum_fin6_split]; simp [Matrix.transpose_apply, lowerTriangularSInvSpec]
private theorem sInvSpecT_row_five {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A]
    (σInv υ τInv : R) (a b : Fin 4 → R) (f : Fin 6 → A) :
    ∑ γ : Fin 6, (lowerTriangularSInvSpec σInv υ τInv a b)ᵀ 5 γ • f γ = τInv • f 5 := by
  rw [sum_fin6_split]; simp [Matrix.transpose_apply, lowerTriangularSInvSpec]

private theorem sT_row_castAdd {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A]
    (σ υ τ : R) (a b : Fin 4 → R) (i : Fin 4) (f : Fin 6 → A) :
    ∑ γ : Fin 6, (lowerTriangularS σ υ τ a b)ᵀ (i.castAdd 2) γ • f γ =
      f (i.castAdd 2) + raise4 a i • f 4 + raise4 b i • f 5 := by
  rw [sum_fin6_split]; simp [Matrix.transpose_apply]
private theorem sT_row_four {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A]
    (σ υ τ : R) (a b : Fin 4 → R) (f : Fin 6 → A) :
    ∑ γ : Fin 6, (lowerTriangularS σ υ τ a b)ᵀ 4 γ • f γ = σ • f 4 + υ • f 5 := by
  rw [sum_fin6_split]; simp [Matrix.transpose_apply]
private theorem sT_row_five {R A : Type*} [CommRing R] [AddCommMonoid A] [Module R A]
    (σ υ τ : R) (a b : Fin 4 → R) (f : Fin 6 → A) :
    ∑ γ : Fin 6, (lowerTriangularS σ υ τ a b)ᵀ 5 γ • f γ = τ • f 5 := by
  rw [sum_fin6_split]; simp [Matrix.transpose_apply]

private theorem congruentGen_sum_split {R A : Type*} [Ring R] [AddCommMonoid A] [Module R A]
    (M : Matrix (Fin 6) (Fin 6) R) (k : Fin 6 → Fin 6 → A) (μ ν : Fin 6) :
    congruentGen M k μ ν = ∑ γ : Fin 6, M μ γ • ∑ δ : Fin 6, M ν δ • k γ δ := by
  simp only [congruentGen_def, Finset.smul_sum, smul_smul]

private theorem cancel1 {R : Type*} [CommRing R] {a aInv x y : R} (h : a * aInv = 1)
    (heq : x = y * (a * aInv)) : x = y := by rw [heq, h, mul_one]

section TransformLaws

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Repaired forward relation for $K^{ij}$ (correcting eq. 311 by restoring $(\sigma\tau)^{-1}$
on the $\alpha\beta(a_i b_j - a_j b_i) w$ term). -/
theorem lowerTriangularS_heisK_ij {σ σInv τ τInv α αInv β βInv : R} (υ : R) (a b : Fin 4 → R)
    (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) (hα : α * αInv = 1) (hβ : β * βInv = 1)
    {k : Fin 6 → Fin 6 → A} (hk_anti : ∀ μ ν : Fin 6, k μ ν = -k ν μ)
    (hk_diag : ∀ μ : Fin 6, k μ μ = 0) (i j : Fin 4) :
    let K := congruentGen (lowerTriangularSInv σInv υ τInv a b)ᵀ k
    let q := heisQ βInv k; let y := heisY αInv k; let w := heisW αInv βInv k
    K (i.castAdd 2) (j.castAdd 2) = k (i.castAdd 2) (j.castAdd 2) +
      (σInv * β) • (raise4 a i • q j - raise4 a j • q i) +
      (τInv * α) • (raise4 b i • y j - raise4 b j • y i) -
      (σInv * τInv * α * υ) • (raise4 a i • y j - raise4 a j • y i) +
      (σInv * τInv * α * β) • ((raise4 a i * raise4 b j - raise4 a j * raise4 b i) • w) := by
  dsimp only; rw [lowerTriangularSInv_eq_spec υ a b hσ hτ, congruentGen_sum_split]
  simp_rw [sInvSpecT_row_castAdd]
  simp only [heisQ_apply, heisY_apply, heisW_apply, hk_anti 4 (j.castAdd 2),
    hk_anti 5 (j.castAdd 2), hk_anti 5 4, hk_diag 4, hk_diag 5, smul_add, smul_sub, smul_neg,
    smul_smul, sub_smul]
  have hb (r : R) : σInv * β * (r * βInv) = σInv * r := cancel1 hβ (by ring)
  have ha (r : R) : τInv * α * (r * αInv) = τInv * r := cancel1 hα (by ring)
  have hau (r : R) : σInv * τInv * α * υ * (r * αInv) = σInv * τInv * υ * r :=
    cancel1 hα (by ring)
  have hab (r : R) : σInv * τInv * α * β * (r * (αInv * βInv)) = σInv * τInv * r := by
    rw [show σInv * τInv * α * β * (r * (αInv * βInv)) =
      σInv * τInv * r * ((α * αInv) * (β * βInv)) by ring, hα, hβ, mul_one, mul_one]
  rw [hb, hb, ha, ha, hau, hau, hab]; module

/-- Repaired forward relation for $Q^i$ (correcting eq. 313 by swapping $\upsilon$ and $\tau$). -/
theorem lowerTriangularS_heisQ {σ σInv τ τInv α αInv βInv : R} (υ : R) (a b : Fin 4 → R)
    (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) (hα : α * αInv = 1)
    {k : Fin 6 → Fin 6 → A} (hk_anti : ∀ μ ν : Fin 6, k μ ν = -k ν μ)
    (hk_diag : ∀ μ : Fin 6, k μ μ = 0) (i : Fin 4) :
    let K := congruentGen (lowerTriangularSInv σInv υ τInv a b)ᵀ k
    let q := heisQ βInv k; let y := heisY αInv k; let w := heisW αInv βInv k
    heisQ βInv K i =
      (σInv * τInv) • (τ • q i - (α * υ * βInv) • y i + α • raise4 b i • w) := by
  dsimp only; rw [heisQ_apply, lowerTriangularSInv_eq_spec υ a b hσ hτ, congruentGen_sum_split]
  simp_rw [sInvSpecT_row_four]; rw [sInvSpecT_row_castAdd]
  simp only [heisQ_apply, heisY_apply, heisW_apply, hk_anti 5 4, hk_diag 4, hk_diag 5,
    smul_add, smul_sub, smul_neg, smul_smul]
  have h1 : σInv * τInv * (τ * βInv) = βInv * σInv := cancel1 hτ (by ring)
  have h2 : σInv * τInv * (α * υ * βInv * αInv) = βInv * (τInv * υ * σInv) :=
    cancel1 hα (by ring)
  have h3 : σInv * τInv * (α * (raise4 b i * (αInv * βInv))) =
      βInv * (τInv * raise4 b i * σInv) := cancel1 hα (by ring)
  rw [h1, h2, h3]; module

/-- Repaired forward relation for $Y^i$ (correcting eq. 315 by replacing $\alpha a_i w$ with
$\beta a_i w$). -/
theorem lowerTriangularS_heisY {σ σInv τ τInv αInv β βInv : R} (υ : R) (a b : Fin 4 → R)
    (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) (hβ : β * βInv = 1)
    {k : Fin 6 → Fin 6 → A} (hk_diag : ∀ μ : Fin 6, k μ μ = 0) (i : Fin 4) :
    let K := congruentGen (lowerTriangularSInv σInv υ τInv a b)ᵀ k
    let y := heisY αInv k; let w := heisW αInv βInv k
    heisY αInv K i = (σInv * τInv) • (σ • y i - β • raise4 a i • w) := by
  dsimp only; rw [heisY_apply, lowerTriangularSInv_eq_spec υ a b hσ hτ, congruentGen_sum_split]
  simp_rw [sInvSpecT_row_five]; rw [sInvSpecT_row_castAdd]
  simp only [heisY_apply, heisW_apply, hk_diag 5, smul_zero, add_zero, smul_add, smul_sub,
    smul_smul]
  have h1 : σInv * τInv * (σ * αInv) = αInv * τInv := cancel1 hσ (by ring)
  have h2 : σInv * τInv * (β * (raise4 a i * (αInv * βInv))) =
      -(αInv * (-σInv * raise4 a i * τInv)) := cancel1 hβ (by ring)
  rw [h1, h2]; module

/-- Forward relation for $W = (\sigma\tau)^{-1} w$ (eq. 317). -/
theorem lowerTriangularS_heisW {σ σInv τ τInv αInv βInv : R} (υ : R) (a b : Fin 4 → R)
    (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) {k : Fin 6 → Fin 6 → A}
    (hk_diag : ∀ μ : Fin 6, k μ μ = 0) :
    let K := congruentGen (lowerTriangularSInv σInv υ τInv a b)ᵀ k
    heisW αInv βInv K = (σInv * τInv) • heisW αInv βInv k := by
  dsimp only; rw [heisW_apply, heisW_apply, lowerTriangularSInv_eq_spec υ a b hσ hτ,
    congruentGen_sum_split]; simp_rw [sInvSpecT_row_five]; rw [sInvSpecT_row_four]
  simp only [hk_diag 5, smul_zero, add_zero, smul_smul]; congr 1; ring

/-- Inverse relation for $k^{ij}$ in terms of $K^{ij}, Q^i, Y^i, W$ (eq. 321). -/
theorem lowerTriangularSInv_heisK_ij {α αInv β βInv : R} (σ υ τ : R) (a b : Fin 4 → R)
    (hα : α * αInv = 1) (hβ : β * βInv = 1)
    {K : Fin 6 → Fin 6 → A} (hK_anti : ∀ μ ν : Fin 6, K μ ν = -K ν μ)
    (hK_diag : ∀ μ : Fin 6, K μ μ = 0) (i j : Fin 4) :
    let k := congruentGen (lowerTriangularS σ υ τ a b)ᵀ K
    let Q := heisQ βInv K; let Y := heisY αInv K; let W := heisW αInv βInv K
    k (i.castAdd 2) (j.castAdd 2) = K (i.castAdd 2) (j.castAdd 2) -
      β • (raise4 a i • Q j - raise4 a j • Q i) -
      α • (raise4 b i • Y j - raise4 b j • Y i) +
      (α * β) • ((raise4 a i * raise4 b j - raise4 a j * raise4 b i) • W) := by
  dsimp only; rw [congruentGen_sum_split]; simp_rw [sT_row_castAdd]
  simp only [heisQ_apply, heisY_apply, heisW_apply, hK_anti 4 (j.castAdd 2),
    hK_anti 5 (j.castAdd 2), hK_anti 5 4, hK_diag 4, hK_diag 5, smul_add, smul_sub, smul_neg,
    smul_smul]
  have hb (r : R) : β * (r * βInv) = r := cancel1 hβ (by ring)
  have ha (r : R) : α * (r * αInv) = r := cancel1 hα (by ring)
  have hab (r : R) : α * β * (r * (αInv * βInv)) = r := by
    rw [show α * β * (r * (αInv * βInv)) = r * ((α * αInv) * (β * βInv)) by ring, hα, hβ,
      mul_one, mul_one]
  rw [hb, hb, ha, ha, hab]; module

/-- Inverse relation for $q^i$ in terms of $Q^i, Y^i, W$ (eq. 323). -/
theorem lowerTriangularSInv_heisQ {α αInv βInv : R} (σ υ τ : R) (a b : Fin 4 → R)
    (hα : α * αInv = 1) {K : Fin 6 → Fin 6 → A} (hK_anti : ∀ μ ν : Fin 6, K μ ν = -K ν μ)
    (hK_diag : ∀ μ : Fin 6, K μ μ = 0) (i : Fin 4) :
    let k := congruentGen (lowerTriangularS σ υ τ a b)ᵀ K
    let Q := heisQ βInv K; let Y := heisY αInv K; let W := heisW αInv βInv K
    heisQ βInv k i =
      σ • (Q i - α • raise4 b i • W) + υ • ((α * βInv) • Y i + α • raise4 a i • W) := by
  dsimp only; rw [heisQ_apply, congruentGen_sum_split]
  simp_rw [sT_row_four]; rw [sT_row_castAdd]
  simp only [heisQ_apply, heisY_apply, heisW_apply, hK_anti 5 4, hK_diag 4, hK_diag 5,
    smul_add, smul_sub, smul_neg, smul_smul]
  have h1 : σ * (α * (raise4 b i * (αInv * βInv))) = βInv * (raise4 b i * σ) :=
    cancel1 hα (by ring)
  have h2 : υ * (α * βInv * αInv) = βInv * υ := cancel1 hα (by ring)
  have h3 : υ * (α * (raise4 a i * (αInv * βInv))) = βInv * (raise4 a i * υ) :=
    cancel1 hα (by ring)
  rw [h1, h2, h3]; module

/-- Inverse relation for $y^i$ in terms of $Y^i, W$ (eq. 325). -/
theorem lowerTriangularSInv_heisY {αInv β βInv : R} (σ υ τ : R) (a b : Fin 4 → R)
    (hβ : β * βInv = 1) {K : Fin 6 → Fin 6 → A} (hK_diag : ∀ μ : Fin 6, K μ μ = 0)
    (i : Fin 4) :
    let k := congruentGen (lowerTriangularS σ υ τ a b)ᵀ K
    let Y := heisY αInv K; let W := heisW αInv βInv K
    heisY αInv k i = τ • (Y i + β • raise4 a i • W) := by
  dsimp only; rw [heisY_apply, congruentGen_sum_split]
  simp_rw [sT_row_five]; rw [sT_row_castAdd]
  simp only [heisY_apply, heisW_apply, hK_diag 5, smul_zero, add_zero, smul_add, smul_smul]
  have h1 : τ * (β * (raise4 a i * (αInv * βInv))) = αInv * (raise4 a i * τ) :=
    cancel1 hβ (by ring)
  rw [h1]; module

/-- Inverse relation for $w = \sigma\tau W$ (eq. 327). -/
theorem lowerTriangularSInv_heisW (σ υ τ αInv βInv : R) (a b : Fin 4 → R)
    {K : Fin 6 → Fin 6 → A} (hK_diag : ∀ μ : Fin 6, K μ μ = 0) :
    let k := congruentGen (lowerTriangularS σ υ τ a b)ᵀ K
    heisW αInv βInv k = (σ * τ) • heisW αInv βInv K := by
  dsimp only; rw [heisW_apply, heisW_apply, congruentGen_sum_split]
  simp_rw [sT_row_five]; rw [sT_row_four]
  simp only [hK_diag 5, smul_zero, add_zero, smul_smul]; congr 1; ring

end TransformLaws

private theorem poly_im_eval {T₁ T₂ : WeylAlgebra ℂ Pair6} (p : Pair6) (h : T₁ = T₂) :
    (MvPolynomial.constantCoeff
      ((WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6 T₁) (MvPolynomial.X p))).im =
    (MvPolynomial.constantCoeff
      ((WeylAlgebra.toPolynomialEndAlgHom ℂ Pair6 T₂) (MvPolynomial.X p))).im := by rw [h]

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6` to eq. (311) of
`arXiv:2404.01792v1`, which omits $(\sigma\tau)^{-1}$ on $\alpha\beta(a_i b_j - a_j b_i) w$. -/
theorem heisK_eq311_paper_counterexample :
    let a : Fin 4 → ℂ := ![0, 1, 0, 0]; let b : Fin 4 → ℂ := ![0, 0, 1, 0]
    let x := weylHeisX ℂ; let k := weylHeisK ℂ Complex.I
    let S := lowerTriangularS (2 : ℂ) 0 1 a b
    let SInv := lowerTriangularSInv (2 : ℂ)⁻¹ 0 1 a b; let K := congruentGen SInvᵀ k
    let q := heisQ (1 : ℂ) k; let y := heisY (1 : ℂ) k; let w := heisW (1 : ℂ) 1 k
    IsHeisenbergPair Complex.I x k ∧ IsHeisenbergPair Complex.I (congruentGen S x) K ∧
      K ((1 : Fin 4).castAdd 2) ((2 : Fin 4).castAdd 2) ≠
        k ((1 : Fin 4).castAdd 2) ((2 : Fin 4).castAdd 2) +
          ((1 : ℂ) / 2) • (raise4 a 1 • q 2 - raise4 a 2 • q 1) +
          ((1 : ℂ) / 1) • (raise4 b 1 • y 2 - raise4 b 2 • y 1) -
          (((1 : ℂ) * 0) / (2 * 1)) • (raise4 a 1 • y 2 - raise4 a 2 • y 1) +
          ((1 : ℂ) * 1) • ((raise4 a 1 * raise4 b 2 - raise4 a 2 * raise4 b 1) • w) := by
  let a : Fin 4 → ℂ := ![0, 1, 0, 0]; let b : Fin 4 → ℂ := ![0, 0, 1, 0]
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, hk.lowerTriangularS 0 a b (by norm_num) (by norm_num), fun heq => ?_⟩
  rw [lowerTriangularS_heisK_ij (σ := (2 : ℂ)) (σInv := (2 : ℂ)⁻¹) (τ := 1) (τInv := 1)
    (α := 1) (αInv := 1) (β := 1) (βInv := 1) 0 a b (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk.k_antisymm hk.k_diag 1 2] at heq
  have hdiff : ((2 : ℂ)⁻¹ • heisW (1 : ℂ) 1 (weylHeisK ℂ Complex.I)) =
      heisW (1 : ℂ) 1 (weylHeisK ℂ Complex.I) := by simpa [a, b, raise4_apply] using heq
  have hev := poly_im_eval ⟨(4, 5), by decide⟩ hdiff
  simp [heisW_apply, Algebra.smul_def] at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6` to eq. (313) of
`arXiv:2404.01792v1`, which swaps $\upsilon$ and $\tau$. -/
theorem heisK_eq313_paper_counterexample :
    let x := weylHeisX ℂ; let k := weylHeisK ℂ Complex.I
    let S := lowerTriangularS (1 : ℂ) 1 2 0 0
    let SInv := lowerTriangularSInv (1 : ℂ) 1 (2 : ℂ)⁻¹ 0 0
    let K := congruentGen SInvᵀ k; let Q := heisQ (1 : ℂ) K
    let q := heisQ (1 : ℂ) k; let y := heisY (1 : ℂ) k; let w := heisW (1 : ℂ) 1 k
    IsHeisenbergPair Complex.I x k ∧ IsHeisenbergPair Complex.I (congruentGen S x) K ∧
      Q 1 ≠ ((1 : ℂ) * 2)⁻¹ •
        ((1 : ℂ) • q 1 - ((1 : ℂ) * 2 / 1) • y 1 + (1 : ℂ) • (0 : Fin 4 → ℂ) 1 • w) := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, hk.lowerTriangularS 1 0 0 (by norm_num) (by norm_num), fun heq => ?_⟩
  rw [lowerTriangularS_heisQ (σ := (1 : ℂ)) (σInv := 1) (τ := 2) (τInv := (2 : ℂ)⁻¹)
    (α := 1) (αInv := 1) (βInv := 1) 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    hk.k_antisymm hk.k_diag 1] at heq
  have hev := poly_im_eval ⟨((1 : Fin 4).castAdd 2, 4), by decide⟩ heq
  simp [heisQ_apply, heisY_apply, raise4_apply, Algebra.smul_def] at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6` to eq. (315) of
`arXiv:2404.01792v1`, which writes $\alpha a_i w$ instead of $\beta a_i w$. -/
theorem heisK_eq315_paper_counterexample :
    let a : Fin 4 → ℂ := ![0, 1, 0, 0]; let x := weylHeisX ℂ; let k := weylHeisK ℂ Complex.I
    let S := lowerTriangularS (1 : ℂ) 0 1 a 0; let SInv := lowerTriangularSInv (1 : ℂ) 0 1 a 0
    let K := congruentGen SInvᵀ k; let Y := heisY (1 : ℂ) K
    let y := heisY (1 : ℂ) k; let w := heisW (1 : ℂ) (2 : ℂ)⁻¹ k
    IsHeisenbergPair Complex.I x k ∧ IsHeisenbergPair Complex.I (congruentGen S x) K ∧
      Y 1 ≠ ((1 : ℂ) * 1)⁻¹ • ((1 : ℂ) • y 1 - (1 : ℂ) • raise4 a 1 • w) := by
  let a : Fin 4 → ℂ := ![0, 1, 0, 0]
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  refine ⟨hk, hk.lowerTriangularS 0 a 0 (by norm_num) (by norm_num), fun heq => ?_⟩
  rw [lowerTriangularS_heisY (σ := (1 : ℂ)) (σInv := 1) (τ := 1) (τInv := 1)
    (αInv := 1) (β := 2) (βInv := (2 : ℂ)⁻¹) 0 a 0 (by norm_num) (by norm_num) (by norm_num)
    hk.k_diag 1] at heq
  have hev := poly_im_eval ⟨(4, 5), by decide⟩ heq
  simp [heisY_apply, heisW_apply, raise4_apply, a, Algebra.smul_def] at hev

end Papers.arxiv_2404_01792
