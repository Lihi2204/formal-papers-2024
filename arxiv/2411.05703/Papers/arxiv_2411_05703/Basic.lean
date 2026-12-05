module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "On properties of Schmidt
   Decomposition", arXiv:2411.05703 (v1), https://arxiv.org/abs/2411.05703. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.OfFn
public import Papers.arxiv_2411_05703.Defs

import Mathlib.Tactic.FinCases

/-!
# Schmidt Decompositions, Schmidt Number, Schmidt Dimension, and Canonical Subsystem Carriers

Formalizes bipartite and multipartite Schmidt decompositions (`\label{eq:bischmidt}`,
`\label{eq:multischmidt}`), Schmidt number (Schmidt rank), Schmidt coefficient multisets, Schmidt
bases and local-unitary equivalence, Schmidt dimension (`Definition 1`, lines 417–419), and
canonical heterogeneous bipartite, tripartite, and $(n+1)$-partite purification carriers for
Mithilesh Kumar, *"On properties of Schmidt Decomposition"*, `arXiv:2411.05703v1`.

## Main declarations

- `Papers.«arxiv-2411.05703».IsSchmidtDecomposition`, `IsNonnegSchmidtDecomposition`,
  `HasSchmidtRank`, `hasSchmidtRank_iff_exists_nonneg`, `IsSchmidtDecomposable`, `schmidtNumber`,
  `HasSchmidtCoeffs`: positive and nonnegative Schmidt decompositions, Schmidt number, and Schmidt
  coefficient multisets.
- `Papers.«arxiv-2411.05703».IsSchmidtBasis`, `SchmidtBasisEquiv`: Schmidt bases and local unitary
  equivalence.
- `Papers.«arxiv-2411.05703».HasSchmidtDimension`: **Definition 1** (`main.tex`, lines 417–419).
- `Papers.«arxiv-2411.05703».TwoPart`, `ThreePart`, `AppendPart`, `twoPartStateEquiv`,
  `threePartStateEquiv`, `purificationMultiEquiv`: canonical 2-party, 3-party, and $(n+1)$-party
  isometric state equivalences.

## Source correspondence

- `main.tex`, Section I (`\label{eq:bischmidt}`,
  `\label{eq:multischmidt}`), Section II (Schmidt basis equivalence, lines 269–280;
  `Definition 1`, lines 417–419), and Section III (multipartite purification, lines 445–479).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_05703

open Matrix
open scoped ComplexInnerProductSpace

universe u

/-! ### 1. Schmidt Decompositions, Schmidt Number, Schmidt Coefficients, and Schmidt Bases -/

section SchmidtDefs

/-- Strict (positive-coefficient) multipartite Schmidt decomposition
$\lvert\psi\rangle = \sum_{\ell=1}^r \lambda_\ell \bigotimes_{i \in \iota} \lvert e_{i,\ell}\rangle$
with $\lambda_\ell > 0$ and $\{\lvert e_{i,\ell}\rangle\}_\ell$ orthonormal in each subsystem. -/
def IsSchmidtDecomposition {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {r : ℕ} (ψ : EuclideanSpace ℂ (∀ i, α i))
    (lam : Fin r → ℝ) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)) : Prop :=
  (∀ l, 0 < lam l) ∧ (∀ i, Orthonormal ℂ (e i)) ∧
    ψ = ∑ l, (lam l : ℂ) • piKet (fun i ↦ e i l)

theorem isSchmidtDecomposition_def {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {r : ℕ} (ψ : EuclideanSpace ℂ (∀ i, α i))
    (lam : Fin r → ℝ) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)) :
    IsSchmidtDecomposition ψ lam e =
      ((∀ l, 0 < lam l) ∧ (∀ i, Orthonormal ℂ (e i)) ∧
        ψ = ∑ l, (lam l : ℂ) • piKet (fun i ↦ e i l)) := by rfl

@[simp]
theorem isSchmidtDecomposition_iff {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {r : ℕ} {ψ : EuclideanSpace ℂ (∀ i, α i)}
    {lam : Fin r → ℝ} {e : ∀ i, Fin r → EuclideanSpace ℂ (α i)} :
    IsSchmidtDecomposition ψ lam e ↔
      (∀ l, 0 < lam l) ∧ (∀ i, Orthonormal ℂ (e i)) ∧
        ψ = ∑ l, (lam l : ℂ) • piKet (fun i ↦ e i l) := by rfl

/-- Nonnegative-coefficient Schmidt expansion
$\lvert\psi\rangle = \sum_\ell \lambda_\ell \bigotimes_i \lvert e_{i,\ell}\rangle$
($\lambda_\ell \ge 0$), where zero terms may appear (`\label{eq:bischmidt}`,
`\label{eq:multischmidt}`). -/
def IsNonnegSchmidtDecomposition {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {m : ℕ} (ψ : EuclideanSpace ℂ (∀ i, α i))
    (lam : Fin m → ℝ) (e : ∀ i, Fin m → EuclideanSpace ℂ (α i)) : Prop :=
  (∀ l, 0 ≤ lam l) ∧ (∀ i, Orthonormal ℂ (e i)) ∧
    ψ = ∑ l, (lam l : ℂ) • piKet (fun i ↦ e i l)

theorem isNonnegSchmidtDecomposition_def {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {m : ℕ}
    (ψ : EuclideanSpace ℂ (∀ i, α i))
    (lam : Fin m → ℝ) (e : ∀ i, Fin m → EuclideanSpace ℂ (α i)) :
    IsNonnegSchmidtDecomposition ψ lam e =
      ((∀ l, 0 ≤ lam l) ∧ (∀ i, Orthonormal ℂ (e i)) ∧
        ψ = ∑ l, (lam l : ℂ) • piKet (fun i ↦ e i l)) := by rfl

/-- A multipartite state $\lvert\psi\rangle$ has Schmidt rank (Schmidt number) `r` if it admits a
Schmidt decomposition with `r` positive terms. -/
def HasSchmidtRank {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) (r : ℕ) : Prop :=
  ∃ (lam : Fin r → ℝ) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)),
    IsSchmidtDecomposition ψ lam e

theorem hasSchmidtRank_def {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) (r : ℕ) :
    HasSchmidtRank ψ r =
      ∃ (lam : Fin r → ℝ) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)),
        IsSchmidtDecomposition ψ lam e := by rfl

@[simp]
theorem hasSchmidtRank_iff {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {r : ℕ} :
    HasSchmidtRank ψ r ↔
      ∃ (lam : Fin r → ℝ) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)),
        IsSchmidtDecomposition ψ lam e := by rfl

/-- Equivalence between `HasSchmidtRank ψ r` and existence of a nonnegative Schmidt expansion with
`r` nonzero terms (`\label{eq:bischmidt}`, `\label{eq:multischmidt}`). -/
theorem hasSchmidtRank_iff_exists_nonneg {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {r : ℕ} :
    HasSchmidtRank ψ r ↔
      ∃ (m : ℕ) (lam : Fin m → ℝ) (e : ∀ i, Fin m → EuclideanSpace ℂ (α i)),
        IsNonnegSchmidtDecomposition ψ lam e ∧
          (Finset.univ.filter fun l ↦ lam l ≠ 0).card = r := by
  classical
  constructor
  · rintro ⟨lam, e, hpos, horth, hsum⟩
    refine ⟨r, lam, e, ⟨fun l ↦ (hpos l).le, horth, hsum⟩, ?_⟩
    have hfilt : (Finset.univ.filter fun l : Fin r ↦ lam l ≠ 0) = Finset.univ := by
      ext l
      simp [(hpos l).ne']
    simp [hfilt]
  · rintro ⟨m, lam, e, ⟨hnn, horth, hsum⟩, hcard⟩
    let S := Finset.univ.filter fun l : Fin m ↦ lam l ≠ 0
    have hScard : Fintype.card S = r := by
      rw [Fintype.card_coe]
      exact hcard
    let eqv : Fin r ≃ S := (Fintype.equivFinOfCardEq hScard).symm
    refine ⟨fun k ↦ lam (eqv k).1, fun i k ↦ e i (eqv k).1, ?_, ?_, ?_⟩
    · intro k
      have hne : lam (eqv k).1 ≠ 0 := (Finset.mem_filter.mp (eqv k).2).2
      exact lt_of_le_of_ne (hnn _) hne.symm
    · intro i
      exact (horth i).comp (fun k ↦ (eqv k).1) fun k₁ k₂ hk ↦ eqv.injective (Subtype.ext hk)
    · rw [hsum]
      have hsub : ∑ l : Fin m, (lam l : ℂ) • piKet (fun i ↦ e i l) =
          ∑ l ∈ S, (lam l : ℂ) • piKet (fun i ↦ e i l) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_
        have hz : lam l = 0 := by simpa [S] using hl
        simp [hz]
      rw [hsub, ← Finset.sum_coe_sort S]
      exact (Equiv.sum_comp eqv fun s : S ↦ (lam s.1 : ℂ) • piKet (fun i ↦ e i s.1)).symm

/-- A multipartite state $\lvert\psi\rangle$ is *Schmidt decomposable* if it admits a Schmidt
decomposition (`\label{eq:multischmidt}`). -/
def IsSchmidtDecomposable {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) : Prop :=
  ∃ r, HasSchmidtRank ψ r

theorem isSchmidtDecomposable_def {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    IsSchmidtDecomposable ψ = ∃ r, HasSchmidtRank ψ r := by rfl

@[simp]
theorem isSchmidtDecomposable_iff {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} :
    IsSchmidtDecomposable ψ ↔ ∃ r, HasSchmidtRank ψ r := by rfl

/-- The *Schmidt number* (or *Schmidt rank*) $\mathrm{Sch}(\psi)$ of a Schmidt decomposable state,
defined as the number of nonzero terms in a Schmidt decomposition of $\lvert\psi\rangle$ (and `0`
if not Schmidt decomposable). Uniqueness across all Schmidt decompositions of $\lvert\psi\rangle$
for composite systems (`Nontrivial ι`) is proved in `ReducedRankAndTensor.lean`. -/
def schmidtNumber {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) : ℕ := by
  classical
  exact if h : ∃ r, HasSchmidtRank ψ r then Nat.find h else 0

theorem schmidtNumber_def {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) :
    schmidtNumber ψ =
      (by classical exact if h : ∃ r, HasSchmidtRank ψ r then Nat.find h else 0) := by
  rfl

theorem hasSchmidtRank_schmidtNumber {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} (h : IsSchmidtDecomposable ψ) :
    HasSchmidtRank ψ (schmidtNumber ψ) := by
  classical
  have hex : ∃ r, HasSchmidtRank ψ r := h
  simp only [schmidtNumber_def, hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem schmidtNumber_le_of_hasSchmidtRank {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {r : ℕ} (hr : HasSchmidtRank ψ r) :
    schmidtNumber ψ ≤ r := by
  classical
  have hex : ∃ k, HasSchmidtRank ψ k := ⟨r, hr⟩
  simp only [schmidtNumber_def, hex, ↓reduceDIte]
  exact Nat.find_min' hex hr

/-- Multiset of positive Schmidt coefficients of a Schmidt decomposition of $\lvert\psi\rangle$. -/
def HasSchmidtCoeffs {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) (s : Multiset ℝ) : Prop :=
  ∃ (r : ℕ) (lam : Fin r → ℝ) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)),
    IsSchmidtDecomposition ψ lam e ∧ (List.ofFn lam : Multiset ℝ) = s

theorem hasSchmidtCoeffs_def {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) (s : Multiset ℝ) :
    HasSchmidtCoeffs ψ s =
      ∃ (r : ℕ) (lam : Fin r → ℝ) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)),
        IsSchmidtDecomposition ψ lam e ∧ (List.ofFn lam : Multiset ℝ) = s := by rfl

@[simp]
theorem hasSchmidtCoeffs_iff {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {s : Multiset ℝ} :
    HasSchmidtCoeffs ψ s ↔
      ∃ (r : ℕ) (lam : Fin r → ℝ) (e : ∀ i, Fin r → EuclideanSpace ℂ (α i)),
        IsSchmidtDecomposition ψ lam e ∧ (List.ofFn lam : Multiset ℝ) = s := by rfl

/-- An $r$-element *Schmidt basis* on $\prod_i \alpha_i$ consists of separable product kets
$\{\bigotimes_i \lvert e_{i,\ell}\rangle\}_{\ell < r}$ whose local factors are orthonormal in each
subsystem (`main.tex`, lines 269–280). -/
def IsSchmidtBasis {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ}
    (b : Fin r → EuclideanSpace ℂ (∀ i, α i)) : Prop :=
  ∃ e : ∀ i, Fin r → EuclideanSpace ℂ (α i),
    (∀ i, Orthonormal ℂ (e i)) ∧ ∀ l, b l = piKet (fun i ↦ e i l)

theorem isSchmidtBasis_def {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {r : ℕ}
    (b : Fin r → EuclideanSpace ℂ (∀ i, α i)) :
    IsSchmidtBasis b =
      ∃ e : ∀ i, Fin r → EuclideanSpace ℂ (α i),
        (∀ i, Orthonormal ℂ (e i)) ∧ ∀ l, b l = piKet (fun i ↦ e i l) := by rfl

/-- Two $r$-element Schmidt bases are *locally unitarily equivalent* if a separable unitary
$U_1 \otimes \cdots \otimes U_n$ maps one basis elementwise onto the other. -/
def SchmidtBasisEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {r : ℕ}
    (b₁ b₂ : Fin r → EuclideanSpace ℂ (∀ i, α i)) : Prop :=
  ∃ U : ∀ i, Matrix.unitaryGroup (α i) ℂ, ∀ l, localUnitaryAct U (b₁ l) = b₂ l

theorem schmidtBasisEquiv_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {r : ℕ}
    (b₁ b₂ : Fin r → EuclideanSpace ℂ (∀ i, α i)) :
    SchmidtBasisEquiv b₁ b₂ =
      ∃ U : ∀ i, Matrix.unitaryGroup (α i) ℂ, ∀ l, localUnitaryAct U (b₁ l) = b₂ l := by rfl

end SchmidtDefs

/-! ### 2. Schmidt Dimension and Canonical 2-Party, 3-Party, and Purification Carriers -/

section DimensionAndCarriers

/-- **Definition 1** (`main.tex`, lines 417–419): An $n$-partite Schmidt decomposable state of
Schmidt rank $k$ has *Schmidt dimension* $(n, k)$. -/
def HasSchmidtDimension {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) (d : ℕ × ℕ) : Prop :=
  d.1 = n ∧ HasSchmidtRank ψ d.2

theorem hasSchmidtDimension_def {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (ψ : EuclideanSpace ℂ (∀ i, α i)) (d : ℕ × ℕ) :
    HasSchmidtDimension ψ d = (d.1 = n ∧ HasSchmidtRank ψ d.2) := by rfl

@[simp]
theorem hasSchmidtDimension_iff {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    {ψ : EuclideanSpace ℂ (∀ i, α i)} {d : ℕ × ℕ} :
    HasSchmidtDimension ψ d ↔ d.1 = n ∧ HasSchmidtRank ψ d.2 := by rfl

/-- Canonical 2-subsystem family `Fin 2 → Type u` for heterogeneous bipartite systems. -/
@[expose]
def TwoPart (α β : Type u) : Fin 2 → Type u
  | 0 => α
  | 1 => β

instance instFintypeTwoPart (α β : Type u) [Fintype α] [Fintype β] :
    ∀ i, Fintype (TwoPart α β i)
  | 0 => inferInstanceAs (Fintype α)
  | 1 => inferInstanceAs (Fintype β)

instance instDecidableEqTwoPart (α β : Type u) [DecidableEq α] [DecidableEq β] :
    ∀ i, DecidableEq (TwoPart α β i)
  | 0 => inferInstanceAs (DecidableEq α)
  | 1 => inferInstanceAs (DecidableEq β)

/-- Canonical coordinate equivalence `(∀ i, TwoPart α β i) ≃ α × β`. -/
def twoPartEquiv (α β : Type u) : (∀ i, TwoPart α β i) ≃ α × β where
  toFun f := (f 0, f 1)
  invFun p i := match i with
    | 0 => p.1
    | 1 => p.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- Isometric equivalence between bipartite states on `α × β` and 2-partite states on
`TwoPart α β`. -/
def twoPartStateEquiv (α β : Type u) [Fintype α] [Fintype β] :
    EuclideanSpace ℂ (α × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (∀ i, TwoPart α β i) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (twoPartEquiv α β)).symm

@[simp]
theorem twoPartStateEquiv_apply {α β : Type u} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × β)) (x : ∀ i, TwoPart α β i) :
    twoPartStateEquiv α β ψ x = ψ (x 0, x 1) := by
  simp [twoPartStateEquiv, twoPartEquiv]

/-- Canonical 3-subsystem family `Fin 3 → Type u` for heterogeneous tripartite systems. -/
@[expose]
def ThreePart (α β γ : Type u) : Fin 3 → Type u
  | 0 => α
  | 1 => β
  | 2 => γ

instance instFintypeThreePart (α β γ : Type u) [Fintype α] [Fintype β] [Fintype γ] :
    ∀ i, Fintype (ThreePart α β γ i)
  | 0 => inferInstanceAs (Fintype α)
  | 1 => inferInstanceAs (Fintype β)
  | 2 => inferInstanceAs (Fintype γ)

instance instDecidableEqThreePart (α β γ : Type u)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    ∀ i, DecidableEq (ThreePart α β γ i)
  | 0 => inferInstanceAs (DecidableEq α)
  | 1 => inferInstanceAs (DecidableEq β)
  | 2 => inferInstanceAs (DecidableEq γ)

/-- Canonical coordinate equivalence `(∀ i, ThreePart α β γ i) ≃ α × β × γ`. -/
def threePartEquiv (α β γ : Type u) : (∀ i, ThreePart α β γ i) ≃ α × β × γ where
  toFun f := (f 0, f 1, f 2)
  invFun p i := match i with
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
  left_inv f := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

/-- Isometric equivalence between tripartite states on `α × β × γ` and 3-partite states on
`ThreePart α β γ`. -/
def threePartStateEquiv (α β γ : Type u) [Fintype α] [Fintype β] [Fintype γ] :
    EuclideanSpace ℂ (α × β × γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (∀ i, ThreePart α β γ i) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (threePartEquiv α β γ)).symm

@[simp]
theorem threePartStateEquiv_apply {α β γ : Type u} [Fintype α] [Fintype β] [Fintype γ]
    (ψ : EuclideanSpace ℂ (α × β × γ)) (x : ∀ i, ThreePart α β γ i) :
    threePartStateEquiv α β γ ψ x = ψ (x 0, x 1, x 2) := by
  simp [threePartStateEquiv, threePartEquiv]

/-- $(n+1)$-partite subsystem family obtained by adjoining a purifying reference system `R` (at
`none`) to an existing multipartite family `α : ι → Type u` (at `some i`). -/
@[expose]
def AppendPart {ι : Type*} (α : ι → Type u) (R : Type u) : Option ι → Type u
  | none => R
  | some i => α i

instance instFintypeAppendPart {ι : Type*} (α : ι → Type u) [∀ i, Fintype (α i)]
    (R : Type u) [Fintype R] : ∀ o, Fintype (AppendPart α R o)
  | none => inferInstanceAs (Fintype R)
  | some i => inferInstanceAs (Fintype (α i))

instance instDecidableEqAppendPart {ι : Type*} (α : ι → Type u) [∀ i, DecidableEq (α i)]
    (R : Type u) [DecidableEq R] : ∀ o, DecidableEq (AppendPart α R o)
  | none => inferInstanceAs (DecidableEq R)
  | some i => inferInstanceAs (DecidableEq (α i))

/-- Coordinate equivalence between `(∀ i, α i) × R` and `∀ o : Option ι, AppendPart α R o`. -/
def appendPartEquiv {ι : Type*} (α : ι → Type u) (R : Type u) :
    (∀ o : Option ι, AppendPart α R o) ≃ (∀ i, α i) × R where
  toFun f := (fun i ↦ f (some i), f none)
  invFun p o := match o with
    | none => p.2
    | some i => p.1 i
  left_inv f := by
    funext o
    cases o <;> rfl
  right_inv _ := rfl

/-- Isometric equivalence viewing a purification
$\lvert AR\rangle \in \mathbb{C}^{(\prod_i \alpha_i) \times R}$ as an $(n+1)$-partite state on
`Option ι`. -/
def purificationMultiEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type u) [∀ i, Fintype (α i)] (R : Type u) [Fintype R] :
    EuclideanSpace ℂ ((∀ i, α i) × R) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (∀ o, AppendPart α R o) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (appendPartEquiv α R)).symm

@[simp]
theorem purificationMultiEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, Fintype (α i)] {R : Type u} [Fintype R]
    (ψ : EuclideanSpace ℂ ((∀ i, α i) × R)) (x : ∀ o, AppendPart α R o) :
    purificationMultiEquiv α R ψ x = ψ (fun i ↦ x (some i), x none) := by
  simp [purificationMultiEquiv, appendPartEquiv]

end DimensionAndCarriers

end Papers.arxiv_2411_05703
