module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonglun Cao, "On Hamiltonian Structures of
   Partial Difference Equations", arXiv:2404.02055 (v1), https://arxiv.org/abs/2404.02055.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2404_02055.ClusterQuivers
public import Papers.arxiv_2404_02055.DiscreteKdVQuiver
public import Papers.arxiv_2404_02055.ShiftOperators

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Tactic.Ring

/-!
# Hirota–Miwa Equation, Quiver Principles, and `(1, 1, 0)` Reductions

This module formalizes the Hirota–Miwa equation (`\eqref{equ:hirota-miwa}`), the two construction
principles for 3D Hirota–Miwa quivers (Section 5, `main2.tex:877-897`), the first Hirota–Miwa
quiver (`\eqref{quiver:hirota-miwa1}`), the second Hirota–Miwa quiver (`main2.tex:518-628`), and
their `(1, 1, 0)`-reductions to the discrete KdV equation and quivers (`quiver:dkdv1` and
`quiver:dkdv2`), following Sections 4 and 5 of Zhonglun Cao, *On Hamiltonian Structures of Partial
Difference Equations* (`arXiv:2404.02055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.02055».hirotaMiwaEq`, `Papers.«arxiv-2404.02055».hirotaMiwaSystem`:
  the Hirota–Miwa polynomial equation `\eqref{equ:hirota-miwa}`.
* `Papers.«arxiv-2404.02055».HasPrinciple1Forward`,
  `Papers.«arxiv-2404.02055».HasPrinciple1Backward`,
  `Papers.«arxiv-2404.02055».principle1_forward_exchange`,
  `Papers.«arxiv-2404.02055».principle1_backward_exchange`: Principle 1 local quiver structures
  and proof that cluster mutation produces the shifted Hirota–Miwa equation.
* `Papers.«arxiv-2404.02055».slabMutate`, `Papers.«arxiv-2404.02055».IsPeriodicSlabQuiver`,
  `Papers.«arxiv-2404.02055».slabQuiverOf`: simultaneous hyperplane mutation (bridged to finite
  folds of `TauCeti.matrixMutation`), Principle 2 periodicity plus full `ℤ³` coverage, and the
  reusable linear-slab quiver builder.
* `Papers.«arxiv-2404.02055».hmQuiver1`, `Papers.«arxiv-2404.02055».hmQuiver1_isPeriodicSlabQuiver`:
  the first Hirota–Miwa quiver (`\eqref{quiver:hirota-miwa1}`).
* `Papers.«arxiv-2404.02055».hmQuiver2`, `Papers.«arxiv-2404.02055».hmQuiver2_isPeriodicSlabQuiver`:
  the second Hirota–Miwa quiver (`main2.tex:518-628`).
* `Papers.«arxiv-2404.02055».reduce110Hom`, `Papers.«arxiv-2404.02055».hmReduce110`:
  `(1, 1, 0)`-reductions sending `\eqref{equ:hirota-miwa}` to `discreteKdVEq` and reducing
  `hmQuiver1` and `hmQuiver2` to `dkdvMatrix1` and `dkdvMatrix2`.

## Source correspondence

* Equation `\eqref{equ:hirota-miwa}` (`main2.tex:414-416`): `hirotaMiwaEq`,
  `shift3DAlgEquiv_hirotaMiwaEq`.
* Principle 1 (`main2.tex:877-895`): `HasPrinciple1Forward`, `HasPrinciple1Backward`,
  `principle1_forward_exchange`, `principle1_backward_exchange`.
* Principle 2 (`main2.tex:897`): `slabMutate`, `IsPeriodicSlabQuiver`,
  `IsPeriodicSlabQuiver.exists_step_principle1Forward`.
* First Hirota–Miwa quiver `\eqref{quiver:hirota-miwa1}` (`main2.tex:417-511`): `hmQuiver1Fn`,
  `hmQuiver1`, `hmQuiver1_isPeriodicSlabQuiver`, `hmQuiver1_reduce110_eq_dkdv1`.
  Note on source text: `main2.tex:417` writes the mutating hyperplane as `l + m + n = -1`,
  whereas the `(1, 1, 0)`-invariant quiver in `\eqref{quiver:hirota-miwa1}` has mutating
  hyperplane `l - m + n = -1` (agreeing at `m = 0`), and cell `(2, 3)` of the TikZ grid
  (`main2.tex:424`) writes `\tau^2_0_{-1}` instead of `\tau^2_0_{-2}`.
* Second Hirota–Miwa quiver (`main2.tex:518-634`): `hmQuiver2Fn`, `hmQuiver2`,
  `hmQuiver2_isPeriodicSlabQuiver`, `hmQuiver2_reduce110_eq_dkdv2`.
  Note on source TikZ (`main2.tex:519-628`): line 565 duplicates arrow `(0, 0, 0) → (0, 0, 1)`
  (already present at line 540), and line 612 draws `(3, 0, -1) → (2, 1, -1)` reversed relative
  to the `(1, 1, 0)`-invariant slab pattern `(2, 1, -1) → (3, 0, -1)`.
-/

public section

namespace Papers.arxiv_2404_02055

section HirotaMiwaEquation

/-- The Hirota–Miwa polynomial relation `\eqref{equ:hirota-miwa}` on `MvPolynomial (ℤ × ℤ × ℤ) ℚ`,
where coordinate `(l, m, n)` corresponds to `\sideset{^n}{^m_l}{\tau}`:
`τ(0,1,0) * τ(1,0,1) - τ(0,0,1) * τ(1,1,0) - τ(1,0,0) * τ(0,1,1)`. -/
noncomputable def hirotaMiwaEq : MvPolynomial (ℤ × ℤ × ℤ) ℚ :=
  MvPolynomial.X (0, 1, 0) * MvPolynomial.X (1, 0, 1) -
    MvPolynomial.X (0, 0, 1) * MvPolynomial.X (1, 1, 0) -
    MvPolynomial.X (1, 0, 0) * MvPolynomial.X (0, 1, 1)

theorem hirotaMiwaEq_def :
    hirotaMiwaEq =
      MvPolynomial.X (0, 1, 0) * MvPolynomial.X (1, 0, 1) -
        MvPolynomial.X (0, 0, 1) * MvPolynomial.X (1, 1, 0) -
        MvPolynomial.X (1, 0, 0) * MvPolynomial.X (0, 1, 1) := by rfl

/-- Single-equation difference system `Unit → MvPolynomial (ℤ × ℤ × ℤ) ℚ` for the Hirota–Miwa
equation. -/
noncomputable def hirotaMiwaSystem : Unit → MvPolynomial (ℤ × ℤ × ℤ) ℚ :=
  fun _ ↦ hirotaMiwaEq

@[simp]
theorem hirotaMiwaSystem_apply (u : Unit) : hirotaMiwaSystem u = hirotaMiwaEq := by rfl

/-- Translating `hirotaMiwaEq` by `(l, m, n)` yields `\eqref{equ:hirota-miwa}` at `(l, m, n)`. -/
theorem shift3DAlgEquiv_hirotaMiwaEq (l m n : ℤ) :
    shift3DAlgEquiv ℚ l m n hirotaMiwaEq =
      MvPolynomial.X (l, m + 1, n) * MvPolynomial.X (l + 1, m, n + 1) -
        MvPolynomial.X (l, m, n + 1) * MvPolynomial.X (l + 1, m + 1, n) -
        MvPolynomial.X (l + 1, m, n) * MvPolynomial.X (l, m + 1, n + 1) := by
  rw [hirotaMiwaEq_def]
  simp only [map_sub, map_mul, shift3DAlgEquiv_X, zero_add]
  have h1 : (1 : ℤ) + l = l + 1 := add_comm 1 l
  have h2 : (1 : ℤ) + m = m + 1 := add_comm 1 m
  have h3 : (1 : ℤ) + n = n + 1 := add_comm 1 n
  rw [h1, h2, h3]

end HirotaMiwaEquation

section Principle1

theorem isLocallyFiniteMatrix_of_skew {I : Type*} {B : Matrix I I ℤ}
    (hskew : IsSkewSymmetricMatrix B) (hcol : ∀ u : I, Set.Finite { v : I | B v u ≠ 0 }) :
    IsLocallyFiniteMatrix B := by
  rw [isSkewSymmetricMatrix_iff] at hskew
  rw [isLocallyFiniteMatrix_iff]
  refine ⟨hcol, fun i ↦ ?_⟩
  have hset : { j : I | B i j ≠ 0 } = { j : I | B j i ≠ 0 } := by
    ext j
    simp [hskew i j]
  rw [hset]
  exact hcol i

/-- Incoming monomial `∏_{v → u} X_v^{B_{v,u}}` at vertex `u` for a matrix `B : Matrix I I ℤ`. -/
noncomputable def infClusterPosMonomial {I : Type*} (B : Matrix I I ℤ) (u : I) :
    MvPolynomial I ℚ :=
  ∏ᶠ v : I, MvPolynomial.X v ^ (B v u)⁺.toNat

theorem infClusterPosMonomial_def {I : Type*} (B : Matrix I I ℤ) (u : I) :
    infClusterPosMonomial B u = ∏ᶠ v : I, MvPolynomial.X v ^ (B v u)⁺.toNat := by rfl

/-- Outgoing monomial `∏_{u → v} X_v^{B_{u,v}}` at vertex `u` for a matrix `B : Matrix I I ℤ`. -/
noncomputable def infClusterNegMonomial {I : Type*} (B : Matrix I I ℤ) (u : I) :
    MvPolynomial I ℚ :=
  ∏ᶠ v : I, MvPolynomial.X v ^ (B v u)⁻.toNat

theorem infClusterNegMonomial_def {I : Type*} (B : Matrix I I ℤ) (u : I) :
    infClusterNegMonomial B u = ∏ᶠ v : I, MvPolynomial.X v ^ (B v u)⁻.toNat := by rfl

/-- Cleared-denominator exchange polynomial `X_u * τ'_u - ∏_{v→u} X_v - ∏_{u→v} X_v`. -/
noncomputable def infExchangeRelation {I : Type*} (B : Matrix I I ℤ) (u : I)
    (tauPrime : MvPolynomial I ℚ) : MvPolynomial I ℚ :=
  MvPolynomial.X u * tauPrime - infClusterPosMonomial B u - infClusterNegMonomial B u

theorem infExchangeRelation_def {I : Type*} (B : Matrix I I ℤ) (u : I)
    (tauPrime : MvPolynomial I ℚ) :
    infExchangeRelation B u tauPrime =
      MvPolynomial.X u * tauPrime - infClusterPosMonomial B u - infClusterNegMonomial B u := by
  rfl

/-- Principle 1 backward structure (`main2.tex:881-888`, left diagram) centered at
`u = (l, m, n)`: incoming arrows from `(l - 1, m + 1, n)` and `(l, m, n - 1)`, outgoing arrows to
`(l - 1, m, n)` and `(l, m + 1, n - 1)`. -/
def HasPrinciple1Backward (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (u : ℤ × ℤ × ℤ) : Prop :=
  ∀ v : ℤ × ℤ × ℤ,
    B v u =
      if v = (u.1 - 1, u.2.1 + 1, u.2.2) ∨ v = (u.1, u.2.1, u.2.2 - 1) then 1
      else if v = (u.1 - 1, u.2.1, u.2.2) ∨ v = (u.1, u.2.1 + 1, u.2.2 - 1) then -1
      else 0

theorem hasPrinciple1Backward_def (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (u : ℤ × ℤ × ℤ) :
    HasPrinciple1Backward B u =
      ∀ v : ℤ × ℤ × ℤ,
        B v u =
          if v = (u.1 - 1, u.2.1 + 1, u.2.2) ∨ v = (u.1, u.2.1, u.2.2 - 1) then 1
          else if v = (u.1 - 1, u.2.1, u.2.2) ∨ v = (u.1, u.2.1 + 1, u.2.2 - 1) then -1
          else 0 := by rfl

@[simp]
theorem hasPrinciple1Backward_iff (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (u : ℤ × ℤ × ℤ) :
    HasPrinciple1Backward B u ↔
      ∀ v : ℤ × ℤ × ℤ,
        B v u =
          if v = (u.1 - 1, u.2.1 + 1, u.2.2) ∨ v = (u.1, u.2.1, u.2.2 - 1) then 1
          else if v = (u.1 - 1, u.2.1, u.2.2) ∨ v = (u.1, u.2.1 + 1, u.2.2 - 1) then -1
          else 0 := Iff.rfl

/-- Principle 1 forward structure (`main2.tex:881-892`, right diagram) centered at
`u = (l, m, n)`: incoming arrows from `(l + 1, m, n)` and `(l, m - 1, n + 1)`, outgoing arrows to
`(l, m, n + 1)` and `(l + 1, m - 1, n)`. -/
def HasPrinciple1Forward (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (u : ℤ × ℤ × ℤ) : Prop :=
  ∀ v : ℤ × ℤ × ℤ,
    B v u =
      if v = (u.1 + 1, u.2.1, u.2.2) ∨ v = (u.1, u.2.1 - 1, u.2.2 + 1) then 1
      else if v = (u.1, u.2.1, u.2.2 + 1) ∨ v = (u.1 + 1, u.2.1 - 1, u.2.2) then -1
      else 0

theorem hasPrinciple1Forward_def (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (u : ℤ × ℤ × ℤ) :
    HasPrinciple1Forward B u =
      ∀ v : ℤ × ℤ × ℤ,
        B v u =
          if v = (u.1 + 1, u.2.1, u.2.2) ∨ v = (u.1, u.2.1 - 1, u.2.2 + 1) then 1
          else if v = (u.1, u.2.1, u.2.2 + 1) ∨ v = (u.1 + 1, u.2.1 - 1, u.2.2) then -1
          else 0 := by rfl

@[simp]
theorem hasPrinciple1Forward_iff (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (u : ℤ × ℤ × ℤ) :
    HasPrinciple1Forward B u ↔
      ∀ v : ℤ × ℤ × ℤ,
        B v u =
          if v = (u.1 + 1, u.2.1, u.2.2) ∨ v = (u.1, u.2.1 - 1, u.2.2 + 1) then 1
          else if v = (u.1, u.2.1, u.2.2 + 1) ∨ v = (u.1 + 1, u.2.1 - 1, u.2.2) then -1
          else 0 := Iff.rfl

private theorem finprod_two_of_eq {I : Type*} {a b : I} (hab : a ≠ b)
    (e : I → ℕ) (ha : e a = 1) (hb : e b = 1) (hother : ∀ v, v ≠ a → v ≠ b → e v = 0) :
    (∏ᶠ v : I, (MvPolynomial.X v : MvPolynomial I ℚ) ^ e v) =
      MvPolynomial.X a * MvPolynomial.X b := by
  classical
  have hsub : Function.mulSupport (fun v : I ↦ (MvPolynomial.X v : MvPolynomial I ℚ) ^ e v) ⊆
      ({a, b} : Finset I) := by
    intro v hv
    by_contra hmem
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hmem
    rw [Function.mem_mulSupport, hother v hmem.1 hmem.2, pow_zero] at hv
    exact hv rfl
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub, Finset.prod_pair hab, ha, hb, pow_one, pow_one]

/-- Principle 1 (forward case, `main2.tex:877-895`): mutating a vertex with `HasPrinciple1Forward`
and replacing `τ(l, m, n)` by `τ(l + 1, m - 1, n + 1)` produces the Hirota–Miwa equation at
`(l, m - 1, n)`. -/
theorem principle1_forward_exchange {B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ} {l m n : ℤ}
    (hB : HasPrinciple1Forward B (l, m, n)) :
    infExchangeRelation B (l, m, n) (MvPolynomial.X (l + 1, m - 1, n + 1)) =
      shift3DAlgEquiv ℚ l (m - 1) n hirotaMiwaEq := by
  have hpos : infClusterPosMonomial B (l, m, n) =
      MvPolynomial.X (l + 1, m, n) * MvPolynomial.X (l, m - 1, n + 1) := by
    rw [infClusterPosMonomial_def]
    refine finprod_two_of_eq (by intro h; simp at h) _
      (by rw [hB _]; simp) (by rw [hB _]; simp) fun v hv1 hv2 ↦ ?_
    rw [hB v]; split_ifs with h1 <;> [exact False.elim (h1.elim hv1 hv2); decide; decide]
  have hneg : infClusterNegMonomial B (l, m, n) =
      MvPolynomial.X (l, m, n + 1) * MvPolynomial.X (l + 1, m - 1, n) := by
    rw [infClusterNegMonomial_def]
    refine finprod_two_of_eq (by intro h; simp at h) _ ?_ ?_ fun v hv1 hv2 ↦ ?_
    · rw [hB (l, m, n + 1)]
      split_ifs with h1 h2
      · exfalso; rcases h1 with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      · decide
      · exact False.elim (h2 (Or.inl rfl))
    · rw [hB (l + 1, m - 1, n)]
      split_ifs with h1 h2
      · exfalso; rcases h1 with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      · decide
      · exact False.elim (h2 (Or.inr rfl))
    · rw [hB v]; split_ifs with h1 h2 <;> [decide; exact False.elim (h2.elim hv1 hv2); decide]
  rw [infExchangeRelation_def, hpos, hneg, shift3DAlgEquiv_hirotaMiwaEq, sub_add_cancel]; ring

/-- Principle 1 (backward case, `main2.tex:877-895`): mutating a vertex with
`HasPrinciple1Backward` and replacing `τ(l, m, n)` by `τ(l - 1, m + 1, n - 1)` produces the
Hirota–Miwa equation at `(l - 1, m, n - 1)`. -/
theorem principle1_backward_exchange {B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ} {l m n : ℤ}
    (hB : HasPrinciple1Backward B (l, m, n)) :
    infExchangeRelation B (l, m, n) (MvPolynomial.X (l - 1, m + 1, n - 1)) =
      shift3DAlgEquiv ℚ (l - 1) m (n - 1) hirotaMiwaEq := by
  have hpos : infClusterPosMonomial B (l, m, n) =
      MvPolynomial.X (l - 1, m + 1, n) * MvPolynomial.X (l, m, n - 1) := by
    rw [infClusterPosMonomial_def]
    refine finprod_two_of_eq (by intro h; simp at h) _
      (by rw [hB _]; simp) (by rw [hB _]; simp) fun v hv1 hv2 ↦ ?_
    rw [hB v]; split_ifs with h1 <;> [exact False.elim (h1.elim hv1 hv2); decide; decide]
  have hneg : infClusterNegMonomial B (l, m, n) =
      MvPolynomial.X (l - 1, m, n) * MvPolynomial.X (l, m + 1, n - 1) := by
    rw [infClusterNegMonomial_def]
    refine finprod_two_of_eq (by intro h; simp at h) _ ?_ ?_ fun v hv1 hv2 ↦ ?_
    · rw [hB (l - 1, m, n)]
      split_ifs with h1 h2
      · exfalso; rcases h1 with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      · decide
      · exact False.elim (h2 (Or.inl rfl))
    · rw [hB (l, m + 1, n - 1)]
      split_ifs with h1 h2
      · exfalso; rcases h1 with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
      · decide
      · exact False.elim (h2 (Or.inr rfl))
    · rw [hB v]; split_ifs with h1 h2 <;> [decide; exact False.elim (h2.elim hv1 hv2); decide]
  rw [infExchangeRelation_def, hpos, hneg, shift3DAlgEquiv_hirotaMiwaEq, sub_add_cancel,
    sub_add_cancel]; ring

end Principle1

section Principle2

/-- Simultaneous matrix mutation at an independent vertex set `H : Set I`. When `B` is locally
finite and `H` has no internal edges, `slabMutate B H i j` equals any sufficiently large finite fold
of `TauCeti.matrixMutation` over `H`. -/
noncomputable def slabMutate {I : Type*} (B : Matrix I I ℤ) (H : Set I)
    [DecidablePred (· ∈ H)] : Matrix I I ℤ :=
  fun i j ↦
    if i ∈ H ∨ j ∈ H then -B i j
    else B i j + ∑ᶠ k : I, if k ∈ H then (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ else 0

theorem slabMutate_def {I : Type*} (B : Matrix I I ℤ) (H : Set I)
    [DecidablePred (· ∈ H)] :
    slabMutate B H = fun i j ↦
      if i ∈ H ∨ j ∈ H then -B i j
      else B i j + ∑ᶠ k : I, if k ∈ H then (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ else 0 := by
  rfl

@[simp]
theorem slabMutate_apply {I : Type*} (B : Matrix I I ℤ) (H : Set I)
    [DecidablePred (· ∈ H)] (i j : I) :
    slabMutate B H i j =
      if i ∈ H ∨ j ∈ H then -B i j
      else B i j + ∑ᶠ k : I, if k ∈ H then (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ else 0 := by
  rfl

private theorem foldl_matrixMutation_independent {I : Type*} [DecidableEq I]
    (H : Set I) (L : List I) (hL : L.Nodup) (hLH : ∀ k ∈ L, k ∈ H) :
    ∀ (B : Matrix I I ℤ) (i j : I),
      (∀ a ∈ H, ∀ b ∈ H, B a b = 0) →
      (L.foldl (fun M k ↦ TauCeti.matrixMutation (Function.Embedding.refl I) M k) B) i j =
        if i ∈ L ∨ j ∈ L then -B i j
        else B i j + (L.map fun k ↦ (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻).sum := by
  induction L with
  | nil => intro B i j _; simp
  | cons k t ih =>
    intro B i j hH
    have hkH : k ∈ H := hLH k List.mem_cons_self
    have ht_nodup : t.Nodup := (List.nodup_cons.mp hL).2
    have hkt : k ∉ t := (List.nodup_cons.mp hL).1
    have htH : ∀ x ∈ t, x ∈ H := fun x hx ↦ hLH x (List.mem_cons_of_mem k hx)
    let B' := TauCeti.matrixMutation (Function.Embedding.refl I) B k
    have hH' : ∀ a ∈ H, ∀ b ∈ H, B' a b = 0 := by
      intro a ha b hb
      change TauCeti.matrixMutation (Function.Embedding.refl I) B k a b = 0
      rw [TauCeti.matrixMutation_apply]
      simp only [Function.Embedding.refl_apply]
      split_ifs
      · rw [hH a ha b hb, neg_zero]
      · rw [hH a ha b hb, hH a ha k hkH, hH k hkH b hb]; simp
    have hstep := ih ht_nodup htH B' i j hH'
    rw [List.foldl_cons]
    change (t.foldl (fun M x ↦ TauCeti.matrixMutation (Function.Embedding.refl I) M x) B') i j = _
    rw [hstep]
    have hB'ik : ∀ x ∈ t, B' i x = B i x := by
      intro x hx
      have hxk : x ≠ k := fun h ↦ hkt (h ▸ hx)
      change TauCeti.matrixMutation (Function.Embedding.refl I) B k i x = B i x
      rw [TauCeti.matrixMutation_apply]
      simp only [Function.Embedding.refl_apply]
      split_ifs with h
      · rcases h with rfl | rfl
        · rw [hH i hkH x (htH x hx), neg_zero]
        · exact False.elim (hxk rfl)
      · rw [hH k hkH x (htH x hx)]
        simp
    have hB'kj : ∀ x ∈ t, B' x j = B x j := by
      intro x hx
      have hxk : x ≠ k := fun h ↦ hkt (h ▸ hx)
      change TauCeti.matrixMutation (Function.Embedding.refl I) B k x j = B x j
      rw [TauCeti.matrixMutation_apply]
      simp only [Function.Embedding.refl_apply]
      split_ifs with h
      · rcases h with rfl | rfl
        · exact False.elim (hxk rfl)
        · rw [hH x (htH x hx) j hkH, neg_zero]
      · rw [hH x (htH x hx) k hkH]
        simp
    by_cases hij : i = k ∨ j = k
    · rcases hij with rfl | rfl
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inl List.mem_cons_self)))]
        split_ifs with ht
        · rcases ht with hit | hjt
          · exact False.elim (hkt hit)
          · change -TauCeti.matrixMutation (Function.Embedding.refl I) B i i j = -B i j
            rw [TauCeti.matrixMutation_apply]
            simp only [Function.Embedding.refl_apply, true_or, ↓reduceIte,
              hH i hkH j (htH j hjt), neg_zero]
        · change TauCeti.matrixMutation (Function.Embedding.refl I) B i i j + _ = -B i j
          rw [TauCeti.matrixMutation_apply]
          simp only [Function.Embedding.refl_apply, true_or, ↓reduceIte]
          have hsum :
              (t.map fun x ↦ (B' i x)⁺ * (B' x j)⁺ - (B' i x)⁻ * (B' x j)⁻).sum = 0 := by
            refine List.sum_eq_zero fun y hy ↦ ?_
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            rw [hB'ik x hx, hH i hkH x (htH x hx)]
            simp
          rw [hsum, add_zero]
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inr List.mem_cons_self)))]
        split_ifs with ht
        · rcases ht with hit | hjt
          · change -TauCeti.matrixMutation (Function.Embedding.refl I) B j i j = -B i j
            rw [TauCeti.matrixMutation_apply]
            simp only [Function.Embedding.refl_apply, or_true, ↓reduceIte,
              hH i (htH i hit) j hkH, neg_zero]
          · exact False.elim (hkt hjt)
        · change TauCeti.matrixMutation (Function.Embedding.refl I) B j i j + _ = -B i j
          rw [TauCeti.matrixMutation_apply]
          simp only [Function.Embedding.refl_apply, or_true, ↓reduceIte]
          have hsum :
              (t.map fun x ↦ (B' i x)⁺ * (B' x j)⁺ - (B' i x)⁻ * (B' x j)⁻).sum = 0 := by
            refine List.sum_eq_zero fun y hy ↦ ?_
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            rw [hB'kj x hx, hH x (htH x hx) j hkH]
            simp
          rw [hsum, add_zero]
    · push Not at hij
      have hB'ij : B' i j = B i j + ((B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻) := by
        change TauCeti.matrixMutation (Function.Embedding.refl I) B k i j = _
        rw [TauCeti.matrixMutation_apply]
        simp only [Function.Embedding.refl_apply]
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h.elim hij.1 hij.2))]
        ring
      by_cases ht : i ∈ t ∨ j ∈ t
      · have hkt' : i ∈ k :: t ∨ j ∈ k :: t :=
          ht.elim (fun h ↦ Or.inl (List.mem_cons_of_mem k h))
            (fun h ↦ Or.inr (List.mem_cons_of_mem k h))
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkt')),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)), hB'ij]
        rcases ht with hit | hjt
        · rw [hH i (htH i hit) k hkH]; simp
        · rw [hH k hkH j (htH j hjt)]; simp
      · have hnot : ¬ (i ∈ k :: t ∨ j ∈ k :: t) := by
          rintro (h | h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact hij.1 rfl
            · exact ht (Or.inl h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact hij.2 rfl
            · exact ht (Or.inr h)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (ht h)), hB'ij]
        have hmap : (t.map fun x ↦ (B' i x)⁺ * (B' x j)⁺ - (B' i x)⁻ * (B' x j)⁻) =
            (t.map fun x ↦ (B i x)⁺ * (B x j)⁺ - (B i x)⁻ * (B x j)⁻) :=
          List.map_congr_left fun x hx ↦ by rw [hB'ik x hx, hB'kj x hx]
        rw [hmap, List.map_cons, List.sum_cons]; ring

/-- For an independent hyperplane `H` and any `Nodup` list `L ⊆ H` containing all active
intermediates for `(i, j)`, folding `TauCeti.matrixMutation` along `L` reproduces `slabMutate B H`
at entry `(i, j)`. -/
theorem foldl_matrixMutation_eq_slabMutate {I : Type*} [DecidableEq I]
    {B : Matrix I I ℤ} {H : Set I} [DecidablePred (· ∈ H)]
    (hH : ∀ a ∈ H, ∀ b ∈ H, B a b = 0) {i j : I} {L : List I} (hL : L.Nodup)
    (hLH : ∀ k ∈ L, k ∈ H)
    (hcov : ∀ k ∈ H, (k = i ∨ k = j ∨ (B i k ≠ 0 ∧ B k j ≠ 0)) → k ∈ L) :
    (L.foldl (fun M k ↦ TauCeti.matrixMutation (Function.Embedding.refl I) M k) B) i j =
      slabMutate B H i j := by
  rw [foldl_matrixMutation_independent H L hL hLH B i j hH, slabMutate_apply]
  by_cases hij : i ∈ H ∨ j ∈ H
  · have hijL : i ∈ L ∨ j ∈ L := by
      rcases hij with hi | hj
      · exact Or.inl (hcov i hi (Or.inl rfl))
      · exact Or.inr (hcov j hj (Or.inr (Or.inl rfl)))
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hijL)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij))]
  · have hijL : ¬ (i ∈ L ∨ j ∈ L) := by
      rintro (hi | hj)
      · exact hij (Or.inl (hLH i hi))
      · exact hij (Or.inr (hLH j hj))
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hijL h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    congr 1
    let g : I → ℤ := fun k ↦ if k ∈ H then (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ else 0
    have hsupp : Function.support g ⊆ (L.toFinset : Set I) := by
      intro k hk
      rw [Function.mem_support] at hk
      change (if k ∈ H then (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ else 0) ≠ 0 at hk
      split_ifs at hk with hkH
      · have hne : B i k ≠ 0 ∧ B k j ≠ 0 := by
          constructor <;> intro h0 <;> simp [h0] at hk
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hcov k hkH (Or.inr (Or.inr hne))))
      · exact False.elim (hk rfl)
    rw [finsum_eq_sum_of_support_subset g hsupp, ← List.sum_toFinset _ hL]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [g, hLH k (List.mem_toFinset.mp hk)]

/-- Explicit 4-neighbor formula for `slabMutate B {u | fn u = sMin}` whenever `B` satisfies
`HasPrinciple1Forward B` on `{u | fn u = sMin}`. -/
theorem slabMutate_eq_explicit_of_principle1Forward
    {B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ} {fn : ℤ × ℤ × ℤ → ℤ} {sMin : ℤ}
    (hp1 : ∀ k, fn k = sMin → HasPrinciple1Forward B k)
    (i j : ℤ × ℤ × ℤ) :
    slabMutate B { u | fn u = sMin } i j =
      if fn i = sMin ∨ fn j = sMin then -B i j
      else B i j
        + (if fn (i.1 - 1, i.2.1, i.2.2) = sMin then (B (i.1 - 1, i.2.1, i.2.2) j)⁺ else 0)
        + (if fn (i.1, i.2.1 + 1, i.2.2 - 1) = sMin
            then (B (i.1, i.2.1 + 1, i.2.2 - 1) j)⁺ else 0)
        - (if fn (i.1, i.2.1, i.2.2 - 1) = sMin then (B (i.1, i.2.1, i.2.2 - 1) j)⁻ else 0)
        - (if fn (i.1 - 1, i.2.1 + 1, i.2.2) = sMin
            then (B (i.1 - 1, i.2.1 + 1, i.2.2) j)⁻ else 0) := by
  rw [slabMutate_apply]
  by_cases hij : fn i = sMin ∨ fn j = sMin
  · have hij' : i ∈ { u | fn u = sMin } ∨ j ∈ { u | fn u = sMin } := hij
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij')),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hij))]
  · have hij' : ¬ (i ∈ { u | fn u = sMin } ∨ j ∈ { u | fn u = sMin }) := hij
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hij' h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hij h))]
    let k₁ : ℤ × ℤ × ℤ := (i.1 - 1, i.2.1, i.2.2)
    let k₂ : ℤ × ℤ × ℤ := (i.1, i.2.1 + 1, i.2.2 - 1)
    let k₃ : ℤ × ℤ × ℤ := (i.1, i.2.1, i.2.2 - 1)
    let k₄ : ℤ × ℤ × ℤ := (i.1 - 1, i.2.1 + 1, i.2.2)
    let g : ℤ × ℤ × ℤ → ℤ := fun k ↦
      if k ∈ { u | fn u = sMin } then (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ else 0
    let S : Finset (ℤ × ℤ × ℤ) := {k₁, k₂, k₃, k₄}
    have hsupp : Function.support g ⊆ (S : Set (ℤ × ℤ × ℤ)) := by
      intro k hk
      rw [Function.mem_support] at hk
      change (if fn k = sMin then (B i k)⁺ * (B k j)⁺ - (B i k)⁻ * (B k j)⁻ else 0) ≠ 0 at hk
      split_ifs at hk with hfk
      · have hBik : B i k ≠ 0 := by intro h0; simp [h0] at hk
        have hfp := hp1 k hfk i
        rw [hfp] at hBik
        split_ifs at hBik with hpos hneg
        · rcases hpos with h | h
          · simp [S, show k = k₁ from by
              dsimp only [k₁]; rw [h]; exact Prod.ext (by dsimp only; omega) rfl]
          · simp [S, show k = k₂ from by
              dsimp only [k₂]; rw [h]
              exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))]
        · rcases hneg with h | h
          · simp [S, show k = k₃ from by
              dsimp only [k₃]; rw [h]; exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))]
          · simp [S, show k = k₄ from by
              dsimp only [k₄]; rw [h]
              exact Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; omega) rfl)]
        · exact False.elim (hBik rfl)
      · exact False.elim (hk rfl)
    have hfin : (∑ᶠ k : ℤ × ℤ × ℤ, g k) = ∑ k ∈ S, g k :=
      finsum_eq_sum_of_support_subset g hsupp
    change B i j + (∑ᶠ k : ℤ × ℤ × ℤ, g k) = _
    rw [hfin]
    have h12 : k₁ ≠ k₂ := by intro h; simp only [k₁, k₂, Prod.mk.injEq] at h; omega
    have h13 : k₁ ≠ k₃ := by intro h; simp only [k₁, k₃, Prod.mk.injEq] at h; omega
    have h14 : k₁ ≠ k₄ := by intro h; simp only [k₁, k₄, Prod.mk.injEq] at h; omega
    have h23 : k₂ ≠ k₃ := by intro h; simp only [k₂, k₃, Prod.mk.injEq] at h; omega
    have h24 : k₂ ≠ k₄ := by intro h; simp only [k₂, k₄, Prod.mk.injEq] at h; omega
    have h34 : k₃ ≠ k₄ := by intro h; simp only [k₃, k₄, Prod.mk.injEq] at h; omega
    have hsum : ∑ k ∈ S, g k = g k₁ + g k₂ + g k₃ + g k₄ := by
      simp only [S]
      rw [Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
      ring
    rw [hsum]
    have hg1 : g k₁ = if fn k₁ = sMin then (B k₁ j)⁺ else 0 := by
      dsimp [g]
      change (if fn k₁ = sMin then (B i k₁)⁺ * (B k₁ j)⁺ - (B i k₁)⁻ * (B k₁ j)⁻ else 0) = _
      split_ifs with hk
      · have hi : i = (k₁.1 + 1, k₁.2.1, k₁.2.2) :=
          Prod.ext (by dsimp only [k₁]; omega) rfl
        rw [hi, hp1 k₁ hk _]; simp
      · rfl
    have hg2 : g k₂ = if fn k₂ = sMin then (B k₂ j)⁺ else 0 := by
      dsimp [g]
      change (if fn k₂ = sMin then (B i k₂)⁺ * (B k₂ j)⁺ - (B i k₂)⁻ * (B k₂ j)⁻ else 0) = _
      split_ifs with hk
      · have hi : i = (k₂.1, k₂.2.1 - 1, k₂.2.2 + 1) :=
          Prod.ext rfl (Prod.ext (by dsimp only [k₂]; omega) (by dsimp only [k₂]; omega))
        rw [hi, hp1 k₂ hk _]; simp
      · rfl
    have hg3 : g k₃ = -(if fn k₃ = sMin then (B k₃ j)⁻ else 0) := by
      dsimp [g]
      change (if fn k₃ = sMin then (B i k₃)⁺ * (B k₃ j)⁺ - (B i k₃)⁻ * (B k₃ j)⁻ else 0) = _
      split_ifs with hk
      · have hi : i = (k₃.1, k₃.2.1, k₃.2.2 + 1) :=
          Prod.ext rfl (Prod.ext rfl (by dsimp only [k₃]; omega))
        have hne : ¬ (i = (k₃.1 + 1, k₃.2.1, k₃.2.2) ∨
            i = (k₃.1, k₃.2.1 - 1, k₃.2.2 + 1)) := by
          rw [hi]; rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> omega
        rw [hp1 k₃ hk i, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inl hi)))]; simp
      · simp
    have hg4 : g k₄ = -(if fn k₄ = sMin then (B k₄ j)⁻ else 0) := by
      dsimp [g]
      change (if fn k₄ = sMin then (B i k₄)⁺ * (B k₄ j)⁺ - (B i k₄)⁻ * (B k₄ j)⁻ else 0) = _
      split_ifs with hk
      · have hi : i = (k₄.1 + 1, k₄.2.1 - 1, k₄.2.2) :=
          Prod.ext (by dsimp only [k₄]; omega) (Prod.ext (by dsimp only [k₄]; omega) rfl)
        have hne : ¬ (i = (k₄.1 + 1, k₄.2.1, k₄.2.2) ∨
            i = (k₄.1, k₄.2.1 - 1, k₄.2.2 + 1)) := by
          rw [hi]; rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> omega
        rw [hp1 k₄ hk i, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inr hi)))]; simp
      · simp
    rw [hg1, hg2, hg3, hg4]
    change B i j + ((if fn k₁ = sMin then (B k₁ j)⁺ else 0) +
      (if fn k₂ = sMin then (B k₂ j)⁺ else 0) +
      -(if fn k₃ = sMin then (B k₃ j)⁻ else 0) +
      -(if fn k₄ = sMin then (B k₄ j)⁻ else 0)) = _
    ring

private theorem slabSwap_involutive (fn : ℤ × ℤ × ℤ → ℤ) (sMin sMax : ℤ) (hle : sMin ≤ sMax)
    (hstep : ∀ u, fn (u.1 + 1, u.2.1 - 1, u.2.2 + 1) = fn u + (sMax - sMin + 1))
    (u : ℤ × ℤ × ℤ) :
    let f : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun x ↦
      if fn x = sMin then (x.1 + 1, x.2.1 - 1, x.2.2 + 1)
      else if fn x = sMax + 1 then (x.1 - 1, x.2.1 + 1, x.2.2 - 1)
      else x
    f (f u) = u := by
  intro f
  have hback : ∀ v, fn (v.1 - 1, v.2.1 + 1, v.2.2 - 1) = fn v - (sMax - sMin + 1) := by
    intro v
    have h := hstep (v.1 - 1, v.2.1 + 1, v.2.2 - 1)
    have heq : (v.1 - 1 + 1, v.2.1 + 1 - 1, v.2.2 - 1 + 1) = v := by
      ext <;> dsimp only <;> omega
    rw [heq] at h; omega
  dsimp only [f]
  by_cases h1 : fn u = sMin
  · have hfn : fn (u.1 + 1, u.2.1 - 1, u.2.2 + 1) = sMax + 1 := by rw [hstep, h1]; omega
    have hne : fn (u.1 + 1, u.2.1 - 1, u.2.2 + 1) ≠ sMin := by rw [hfn]; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h hfn))]
    ext <;> dsimp only <;> omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h))]
    by_cases h2 : fn u = sMax + 1
    · have hfn : fn (u.1 - 1, u.2.1 + 1, u.2.2 - 1) = sMin := by rw [hback, h2]; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h2)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hfn))]
      ext <;> dsimp only <;> omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h))]

/-- Relabeling involution on `ℤ × ℤ × ℤ` swapping `{fn = sMin}` and `{fn = sMax + 1}` via
`±(1, -1, 1)`. -/
def slabSwap (fn : ℤ × ℤ × ℤ → ℤ) (sMin sMax : ℤ) (hle : sMin ≤ sMax)
    (hstep : ∀ u, fn (u.1 + 1, u.2.1 - 1, u.2.2 + 1) = fn u + (sMax - sMin + 1)) :
    (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun u :=
    if fn u = sMin then (u.1 + 1, u.2.1 - 1, u.2.2 + 1)
    else if fn u = sMax + 1 then (u.1 - 1, u.2.1 + 1, u.2.2 - 1)
    else u
  invFun u :=
    if fn u = sMin then (u.1 + 1, u.2.1 - 1, u.2.2 + 1)
    else if fn u = sMax + 1 then (u.1 - 1, u.2.1 + 1, u.2.2 - 1)
    else u
  left_inv := slabSwap_involutive fn sMin sMax hle hstep
  right_inv := slabSwap_involutive fn sMin sMax hle hstep

@[simp]
theorem slabSwap_apply (fn : ℤ × ℤ × ℤ → ℤ) (sMin sMax : ℤ) (hle : sMin ≤ sMax)
    (hstep : ∀ u, fn (u.1 + 1, u.2.1 - 1, u.2.2 + 1) = fn u + (sMax - sMin + 1))
    (u : ℤ × ℤ × ℤ) :
    slabSwap fn sMin sMax hle hstep u =
      if fn u = sMin then (u.1 + 1, u.2.1 - 1, u.2.2 + 1)
      else if fn u = sMax + 1 then (u.1 - 1, u.2.1 + 1, u.2.2 - 1)
      else u := by
  rfl

/-- Principle 2 (`main2.tex:897`): a slab quiver `B` supported on `sMin ≤ fn u ≤ sMax` is periodic
under mutating `{u | fn u = sMin}` (where every vertex satisfies `HasPrinciple1Forward` and has no
internal edges) and replacing each mutated vertex `u` by `u + (1, -1, 1)` to reproduce `B` shifted
by `(1, 0, 0)`. -/
def IsPeriodicSlabQuiver (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (fn : ℤ × ℤ × ℤ → ℤ)
    (sMin sMax : ℤ) : Prop :=
  sMin ≤ sMax ∧
    (∀ u, fn (u.1 + 1, u.2.1, u.2.2) = fn u + 1) ∧
    (∀ u, fn (u.1 + 1, u.2.1 - 1, u.2.2 + 1) = fn u + (sMax - sMin + 1)) ∧
    IsSkewSymmetricMatrix B ∧
    IsLocallyFiniteMatrix B ∧
    (∀ u v, B u v ≠ 0 → sMin ≤ fn u ∧ fn u ≤ sMax ∧ sMin ≤ fn v ∧ fn v ≤ sMax) ∧
    (∀ u, fn u = sMin → (∀ v, fn v = sMin → B u v = 0) ∧ HasPrinciple1Forward B u) ∧
    ∀ (hle : sMin ≤ sMax)
      (hstep : ∀ u, fn (u.1 + 1, u.2.1 - 1, u.2.2 + 1) = fn u + (sMax - sMin + 1)),
      (slabMutate B { u | fn u = sMin }).submatrix
          (slabSwap fn sMin sMax hle hstep) (slabSwap fn sMin sMax hle hstep) =
        B.submatrix (shiftCoord3D (-1) 0 0) (shiftCoord3D (-1) 0 0)

theorem isPeriodicSlabQuiver_def (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ)
    (fn : ℤ × ℤ × ℤ → ℤ) (sMin sMax : ℤ) :
    IsPeriodicSlabQuiver B fn sMin sMax =
      (sMin ≤ sMax ∧
        (∀ u, fn (u.1 + 1, u.2.1, u.2.2) = fn u + 1) ∧
        (∀ u, fn (u.1 + 1, u.2.1 - 1, u.2.2 + 1) = fn u + (sMax - sMin + 1)) ∧
        IsSkewSymmetricMatrix B ∧
        IsLocallyFiniteMatrix B ∧
        (∀ u v, B u v ≠ 0 → sMin ≤ fn u ∧ fn u ≤ sMax ∧ sMin ≤ fn v ∧ fn v ≤ sMax) ∧
        (∀ u, fn u = sMin → (∀ v, fn v = sMin → B u v = 0) ∧ HasPrinciple1Forward B u) ∧
        ∀ (hle : sMin ≤ sMax)
          (hstep : ∀ u, fn (u.1 + 1, u.2.1 - 1, u.2.2 + 1) = fn u + (sMax - sMin + 1)),
          (slabMutate B { u | fn u = sMin }).submatrix
              (slabSwap fn sMin sMax hle hstep) (slabSwap fn sMin sMax hle hstep) =
            B.submatrix (shiftCoord3D (-1) 0 0) (shiftCoord3D (-1) 0 0)) := by
  rfl

/-- Principle 2 coverage (`main2.tex:897`): every lattice point `u ∈ ℤ³` lies on the mutating
hyperplane of the `k`-shifted quiver for `k = fn u - sMin`, where `B` shifted by `(-k, 0, 0)`
satisfies `HasPrinciple1Forward` at `u`. -/
theorem IsPeriodicSlabQuiver.exists_step_principle1Forward
    {B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ} {fn : ℤ × ℤ × ℤ → ℤ} {sMin sMax : ℤ}
    (hP : IsPeriodicSlabQuiver B fn sMin sMax) (u : ℤ × ℤ × ℤ) :
    ∃ k : ℤ,
      fn (shiftCoord3D (-k) 0 0 u) = sMin ∧
        HasPrinciple1Forward
          (B.submatrix (shiftCoord3D (-k) 0 0) (shiftCoord3D (-k) 0 0)) u := by
  have hfn_l : ∀ (k : ℤ) (w : ℤ × ℤ × ℤ), fn (w.1 - k, w.2.1, w.2.2) = fn w - k := by
    intro k w
    have hstep := hP.2.1
    have hpos : ∀ (n : ℕ) (x : ℤ × ℤ × ℤ), fn (x.1 + n, x.2.1, x.2.2) = fn x + n := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        have heq : (x.1 + ↑(n + 1), x.2.1, x.2.2) =
            ((x.1 + ↑n, x.2.1, x.2.2).1 + 1, x.2.1, x.2.2) :=
          Prod.ext (by dsimp only; omega) rfl
        rw [heq, hstep, ih]; omega
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · have h := hpos n (w.1 - ↑n, w.2.1, w.2.2)
      have heq : ((w.1 - ↑n) + ↑n, w.2.1, w.2.2) = w := Prod.ext (by ring) rfl
      rw [heq] at h; omega
    · have h := hpos n w
      have heq : (w.1 - -↑n, w.2.1, w.2.2) = (w.1 + ↑n, w.2.1, w.2.2) :=
        Prod.ext (by ring) rfl
      rw [heq, h]; omega
  rcases u with ⟨l, m, n⟩
  have hmu : fn (shiftCoord3D (-(fn (l, m, n) - sMin)) 0 0 (l, m, n)) = sMin := by
    rw [shiftCoord3D_apply, ← sub_eq_add_neg, add_zero, add_zero, hfn_l (fn (l, m, n) - sMin)
      (l, m, n)]
    omega
  refine ⟨fn (l, m, n) - sMin, hmu, ?_⟩
  have hp1 := (hP.2.2.2.2.2.2.1 _ hmu).2
  rintro ⟨vl, vm, vn⟩
  change B (shiftCoord3D (-(fn (l, m, n) - sMin)) 0 0 (vl, vm, vn))
      (shiftCoord3D (-(fn (l, m, n) - sMin)) 0 0 (l, m, n)) = _
  rw [hp1 (shiftCoord3D (-(fn (l, m, n) - sMin)) 0 0 (vl, vm, vn))]
  simp only [shiftCoord3D_apply, ← sub_eq_add_neg, add_zero, Prod.mk.injEq]
  have hl₁ : vl - (fn (l, m, n) - sMin) = l - (fn (l, m, n) - sMin) + 1 ↔ vl = l + 1 := by omega
  have hl₂ : vl - (fn (l, m, n) - sMin) = l - (fn (l, m, n) - sMin) ↔ vl = l := by omega
  simp only [hl₁, hl₂]

end Principle2

section SlabQuiverBuilder

/-- Linear slab level function `fn(l, m, n) = l + c₂ * m + c₃ * n`. -/
def slabLevelFn (c₂ c₃ : ℤ) (u : ℤ × ℤ × ℤ) : ℤ :=
  u.1 + c₂ * u.2.1 + c₃ * u.2.2

theorem slabLevelFn_def (c₂ c₃ : ℤ) (u : ℤ × ℤ × ℤ) :
    slabLevelFn c₂ c₃ u = u.1 + c₂ * u.2.1 + c₃ * u.2.2 := by rfl

@[simp]
theorem slabLevelFn_apply (c₂ c₃ l m n : ℤ) :
    slabLevelFn c₂ c₃ (l, m, n) = l + c₂ * m + c₃ * n := by rfl

/-- Skew-symmetric difference formula on a slab `[sMin, sMax]` induced by a directed arrow rule
`rule : ℤ → (ℤ × ℤ × ℤ) → ℤ`. -/
@[expose]
def slabMatrixFormula (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax s : ℤ)
    (d : ℤ × ℤ × ℤ) : ℤ :=
  let s2 := s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2)
  (if (sMin ≤ s ∧ s ≤ sMax) ∧ (sMin ≤ s2 ∧ s2 ≤ sMax) then rule s d else 0) -
    (if (sMin ≤ s2 ∧ s2 ≤ sMax) ∧ (sMin ≤ s ∧ s ≤ sMax) then
      rule s2 (-d.1, -d.2.1, -d.2.2) else 0)

theorem slabMatrixFormula_def (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax s : ℤ)
    (d : ℤ × ℤ × ℤ) :
    slabMatrixFormula rule c₂ c₃ sMin sMax s d =
      let s2 := s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2)
      (if (sMin ≤ s ∧ s ≤ sMax) ∧ (sMin ≤ s2 ∧ s2 ≤ sMax) then rule s d else 0) -
        (if (sMin ≤ s2 ∧ s2 ≤ sMax) ∧ (sMin ≤ s ∧ s ≤ sMax) then
          rule s2 (-d.1, -d.2.1, -d.2.2) else 0) := by rfl

/-- Skew-symmetric exchange matrix on `ℤ × ℤ × ℤ` built from a linear slab level `slabLevelFn`
and a directed rule `rule`. -/
def slabQuiverOf (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ) :
    Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ :=
  fun u v ↦
    slabMatrixFormula rule c₂ c₃ sMin sMax (slabLevelFn c₂ c₃ u)
      (v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2)

theorem slabQuiverOf_def (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ) :
    slabQuiverOf rule c₂ c₃ sMin sMax =
      fun u v ↦
        slabMatrixFormula rule c₂ c₃ sMin sMax (slabLevelFn c₂ c₃ u)
          (v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) := by rfl

@[simp]
theorem slabQuiverOf_apply (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ)
    (u v : ℤ × ℤ × ℤ) :
    slabQuiverOf rule c₂ c₃ sMin sMax u v =
      slabMatrixFormula rule c₂ c₃ sMin sMax (slabLevelFn c₂ c₃ u)
        (v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) := by rfl

theorem slabQuiverOf_skew (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ) :
    IsSkewSymmetricMatrix (slabQuiverOf rule c₂ c₃ sMin sMax) := by
  rw [isSkewSymmetricMatrix_iff]
  intro u v
  simp only [slabQuiverOf_apply, slabMatrixFormula_def, slabLevelFn_def]
  have h1 : (u.1 + c₂ * u.2.1 + c₃ * u.2.2) +
      ((v.1 - u.1) + c₂ * (v.2.1 - u.2.1) + c₃ * (v.2.2 - u.2.2)) =
      v.1 + c₂ * v.2.1 + c₃ * v.2.2 := by ring
  have h2 : (v.1 + c₂ * v.2.1 + c₃ * v.2.2) +
      ((u.1 - v.1) + c₂ * (u.2.1 - v.2.1) + c₃ * (u.2.2 - v.2.2)) =
      u.1 + c₂ * u.2.1 + c₃ * u.2.2 := by ring
  have hd1 : (-(v.1 - u.1), -(v.2.1 - u.2.1), -(v.2.2 - u.2.2)) =
      (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) := by ext <;> simp
  have hd2 : (-(u.1 - v.1), -(u.2.1 - v.2.1), -(u.2.2 - v.2.2)) =
      (v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) := by ext <;> simp
  rw [h1, h2, hd1, hd2]; ring

private theorem slabMatrixFormula_zero_of_s (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax s : ℤ)
    (d : ℤ × ℤ × ℤ) (hs : ¬ (sMin ≤ s ∧ s ≤ sMax)) :
    slabMatrixFormula rule c₂ c₃ sMin sMax s d = 0 := by
  rw [slabMatrixFormula_def]; dsimp only
  simp only [hs, false_and, and_false, ↓reduceIte, sub_self]

private theorem slabMatrixFormula_zero_of_target (rule : ℤ → ℤ × ℤ × ℤ → ℤ)
    (c₂ c₃ sMin sMax s : ℤ) (d : ℤ × ℤ × ℤ)
    (hs2 : ¬ (sMin ≤ s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2) ∧
      s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2) ≤ sMax)) :
    slabMatrixFormula rule c₂ c₃ sMin sMax s d = 0 := by
  rw [slabMatrixFormula_def]; dsimp only
  simp only [hs2, false_and, and_false, ↓reduceIte, sub_self]

private theorem slabMatrixFormula_zero_of_large (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ)
    (hbd : ∀ s d, ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧
      (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1)) → rule s d = 0)
    (s : ℤ) (d : ℤ × ℤ × ℤ)
    (hd : ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧ (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1))) :
    slabMatrixFormula rule c₂ c₃ sMin sMax s d = 0 := by
  rw [slabMatrixFormula_def]
  dsimp only
  rw [hbd s d hd, hbd _ (-d.1, -d.2.1, -d.2.2) (by dsimp only; omega)]
  simp

theorem slabQuiverOf_locallyFinite (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ)
    (hbd : ∀ s d, ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧
      (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1)) → rule s d = 0) :
    IsLocallyFiniteMatrix (slabQuiverOf rule c₂ c₃ sMin sMax) := by
  refine isLocallyFiniteMatrix_of_skew (slabQuiverOf_skew rule c₂ c₃ sMin sMax) fun u ↦ ?_
  let box : Finset (ℤ × ℤ × ℤ) :=
    (Finset.Icc (u.1 - 1) (u.1 + 1)) ×ˢ
      ((Finset.Icc (u.2.1 - 1) (u.2.1 + 1)) ×ˢ (Finset.Icc (u.2.2 - 1) (u.2.2 + 1)))
  refine box.finite_toSet.subset ?_
  intro v hv
  simp only [Set.mem_ofPred_eq, slabQuiverOf_apply, ne_eq] at hv
  by_contra hnot
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, box] at hnot
  have h0 := slabMatrixFormula_zero_of_large rule c₂ c₃ sMin sMax hbd
    (slabLevelFn c₂ c₃ v) (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2) (by dsimp only; omega)
  exact hv h0

/-- Mutated slab formula in `(s, d)` coordinates for `slabQuiverOf`. -/
@[expose]
def slabStepFormula (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax s : ℤ)
    (d : ℤ × ℤ × ℤ) : ℤ :=
  let s2 := s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2)
  let off : ℤ → ℤ × ℤ × ℤ := fun t ↦
    if t = sMin then (1, -1, 1) else if t = sMax + 1 then (-1, 1, -1) else (0, 0, 0)
  let oi := off s
  let oj := off s2
  let si := s + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2)
  let sj := s2 + (oj.1 + c₂ * oj.2.1 + c₃ * oj.2.2)
  let dd : ℤ × ℤ × ℤ := (d.1 + oj.1 - oi.1, d.2.1 + oj.2.1 - oi.2.1, d.2.2 + oj.2.2 - oi.2.2)
  let f := slabMatrixFormula rule c₂ c₃ sMin sMax
  if si = sMin ∨ sj = sMin then -f si dd
  else f si dd
    + (if si - 1 = sMin then (f (si - 1) (dd.1 + 1, dd.2.1, dd.2.2))⁺ else 0)
    + (if si - (-c₂ + c₃) = sMin then
        (f (si - (-c₂ + c₃)) (dd.1, dd.2.1 - 1, dd.2.2 + 1))⁺ else 0)
    - (if si - c₃ = sMin then (f (si - c₃) (dd.1, dd.2.1, dd.2.2 + 1))⁻ else 0)
    - (if si - (1 - c₂) = sMin then
        (f (si - (1 - c₂)) (dd.1 + 1, dd.2.1 - 1, dd.2.2))⁻ else 0)

private theorem slabSwap_linear_eq (c₂ c₃ sMin sMax : ℤ) (hle : sMin ≤ sMax)
    (hstep' : ∀ u, slabLevelFn c₂ c₃ (u.1 + 1, u.2.1 - 1, u.2.2 + 1) =
      slabLevelFn c₂ c₃ u + (sMax - sMin + 1)) (x : ℤ × ℤ × ℤ) :
    let off := if slabLevelFn c₂ c₃ x = sMin then (1, -1, 1)
      else if slabLevelFn c₂ c₃ x = sMax + 1 then (-1, 1, -1) else (0, 0, 0)
    slabSwap (slabLevelFn c₂ c₃) sMin sMax hle hstep' x =
      (x.1 + off.1, x.2.1 + off.2.1, x.2.2 + off.2.2) := by
  rw [slabSwap_apply]
  split_ifs <;> ext <;> simp [sub_eq_add_neg]

/-- Unified Principle 1 & Principle 2 verification for any linear-slab quiver built by
`slabQuiverOf`. -/
theorem slabQuiverOf_isPeriodicSlabQuiver (rule : ℤ → ℤ × ℤ × ℤ → ℤ)
    (c₂ c₃ sMin sMax : ℤ) (hle : sMin ≤ sMax) (hmut : 1 - c₂ + c₃ = sMax - sMin + 1)
    (hcpos : 1 ≤ -c₂ + c₃ ∧ 1 ≤ c₃ ∧ 1 ≤ 1 - c₂)
    (hbd : ∀ s d, ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧
      (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1)) → rule s d = 0)
    (hdiag : ∀ d₁ ∈ Finset.Icc (-1 : ℤ) 1, ∀ d₂ ∈ Finset.Icc (-1 : ℤ) 1,
      ∀ d₃ ∈ Finset.Icc (-1 : ℤ) 1, d₁ + c₂ * d₂ + c₃ * d₃ = 0 →
      slabMatrixFormula rule c₂ c₃ sMin sMax sMin (d₁, d₂, d₃) = 0)
    (hcol : ∀ d₁ ∈ Finset.Icc (-1 : ℤ) 1, ∀ d₂ ∈ Finset.Icc (-1 : ℤ) 1,
      ∀ d₃ ∈ Finset.Icc (-1 : ℤ) 1,
      -slabMatrixFormula rule c₂ c₃ sMin sMax sMin (d₁, d₂, d₃) =
        if (d₁, d₂, d₃) = (1, 0, 0) ∨ (d₁, d₂, d₃) = (0, -1, 1) then 1
        else if (d₁, d₂, d₃) = (0, 0, 1) ∨ (d₁, d₂, d₃) = (1, -1, 0) then -1 else 0)
    (hper : ∀ s ∈ Finset.Icc (sMin + 1) (sMax + 1),
      ∀ d₁ ∈ Finset.Icc (-3 : ℤ) 3, ∀ d₂ ∈ Finset.Icc (-3 : ℤ) 3, ∀ d₃ ∈ Finset.Icc (-3 : ℤ) 3,
      slabStepFormula rule c₂ c₃ sMin sMax s (d₁, d₂, d₃) =
        slabMatrixFormula rule c₂ c₃ sMin sMax (s - 1) (d₁, d₂, d₃)) :
    IsPeriodicSlabQuiver (slabQuiverOf rule c₂ c₃ sMin sMax) (slabLevelFn c₂ c₃) sMin sMax := by
  have hlin : ∀ u, slabLevelFn c₂ c₃ (u.1 + 1, u.2.1, u.2.2) = slabLevelFn c₂ c₃ u + 1 := by
    intro u; simp [slabLevelFn_def]; ring
  have hstep : ∀ u, slabLevelFn c₂ c₃ (u.1 + 1, u.2.1 - 1, u.2.2 + 1) =
      slabLevelFn c₂ c₃ u + (sMax - sMin + 1) := by
    intro u
    calc slabLevelFn c₂ c₃ (u.1 + 1, u.2.1 - 1, u.2.2 + 1)
        = (u.1 + c₂ * u.2.1 + c₃ * u.2.2) + (1 - c₂ + c₃) := by
          simp only [slabLevelFn_apply]; ring
      _ = slabLevelFn c₂ c₃ u + (sMax - sMin + 1) := by
          simp only [slabLevelFn_def, hmut]
  have hslab : ∀ u v, slabQuiverOf rule c₂ c₃ sMin sMax u v ≠ 0 →
      sMin ≤ slabLevelFn c₂ c₃ u ∧ slabLevelFn c₂ c₃ u ≤ sMax ∧
        sMin ≤ slabLevelFn c₂ c₃ v ∧ slabLevelFn c₂ c₃ v ≤ sMax := by
    intro u v hne
    by_cases h1 : (sMin ≤ slabLevelFn c₂ c₃ u ∧ slabLevelFn c₂ c₃ u ≤ sMax) ∧
        (sMin ≤ slabLevelFn c₂ c₃ v ∧ slabLevelFn c₂ c₃ v ≤ sMax)
    · exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩
    · exfalso; apply hne
      rw [slabQuiverOf_apply, slabMatrixFormula_def]
      have hfn : slabLevelFn c₂ c₃ u +
          ((v.1 - u.1) + c₂ * (v.2.1 - u.2.1) + c₃ * (v.2.2 - u.2.2)) =
          slabLevelFn c₂ c₃ v := by simp only [slabLevelFn_def]; ring
      dsimp only; rw [hfn]
      have h2 : ¬ ((sMin ≤ slabLevelFn c₂ c₃ v ∧ slabLevelFn c₂ c₃ v ≤ sMax) ∧
          (sMin ≤ slabLevelFn c₂ c₃ u ∧ slabLevelFn c₂ c₃ u ≤ sMax)) := fun h ↦ h1 ⟨h.2, h.1⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h1 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (h2 h)), sub_zero]
  have hp1 : ∀ u, slabLevelFn c₂ c₃ u = sMin →
      (∀ v, slabLevelFn c₂ c₃ v = sMin → slabQuiverOf rule c₂ c₃ sMin sMax u v = 0) ∧
        HasPrinciple1Forward (slabQuiverOf rule c₂ c₃ sMin sMax) u := by
    intro u hu
    refine ⟨?_, ?_⟩
    · intro v hv
      rw [slabQuiverOf_apply, hu]
      by_cases hd : (-1 ≤ v.1 - u.1 ∧ v.1 - u.1 ≤ 1) ∧
          (-1 ≤ v.2.1 - u.2.1 ∧ v.2.1 - u.2.1 ≤ 1) ∧
          (-1 ≤ v.2.2 - u.2.2 ∧ v.2.2 - u.2.2 ≤ 1)
      · have hfn : (v.1 - u.1) + c₂ * (v.2.1 - u.2.1) + c₃ * (v.2.2 - u.2.2) = 0 := by
          have heq : (v.1 - u.1) + c₂ * (v.2.1 - u.2.1) + c₃ * (v.2.2 - u.2.2) =
              slabLevelFn c₂ c₃ v - slabLevelFn c₂ c₃ u := by
            simp only [slabLevelFn_def]; ring
          rw [heq, hu, hv, sub_self]
        exact hdiag (v.1 - u.1) (Finset.mem_Icc.mpr hd.1)
          (v.2.1 - u.2.1) (Finset.mem_Icc.mpr hd.2.1)
          (v.2.2 - u.2.2) (Finset.mem_Icc.mpr hd.2.2) hfn
      · exact slabMatrixFormula_zero_of_large rule c₂ c₃ sMin sMax hbd _ _ hd
    · intro v
      rw [(isSkewSymmetricMatrix_iff _).mp (slabQuiverOf_skew rule c₂ c₃ sMin sMax) v u,
        slabQuiverOf_apply, hu]
      have hd_iff : ∀ a b c : ℤ,
          (v = (u.1 + a, u.2.1 + b, u.2.2 + c)) ↔
            (v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) = (a, b, c) := by
        intro a b c; constructor <;> intro h
        · simp only [h, add_sub_cancel_left]
        · simp only [Prod.mk.injEq] at h; ext <;> dsimp only <;> omega
      have h1 : (v = (u.1 + 1, u.2.1, u.2.2) ∨ v = (u.1, u.2.1 - 1, u.2.2 + 1)) ↔
          ((v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) = (1, 0, 0) ∨
           (v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) = (0, -1, 1)) := by
        have ha : (u.1 + 1, u.2.1, u.2.2) = (u.1 + 1, u.2.1 + 0, u.2.2 + 0) := by simp
        have hb : (u.1, u.2.1 - 1, u.2.2 + 1) = (u.1 + 0, u.2.1 + (-1), u.2.2 + 1) := by
          simp [sub_eq_add_neg]
        rw [ha, hb, hd_iff 1 0 0, hd_iff 0 (-1) 1]
      have h2 : (v = (u.1, u.2.1, u.2.2 + 1) ∨ v = (u.1 + 1, u.2.1 - 1, u.2.2)) ↔
          ((v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) = (0, 0, 1) ∨
           (v.1 - u.1, v.2.1 - u.2.1, v.2.2 - u.2.2) = (1, -1, 0)) := by
        have ha : (u.1, u.2.1, u.2.2 + 1) = (u.1 + 0, u.2.1 + 0, u.2.2 + 1) := by simp
        have hb : (u.1 + 1, u.2.1 - 1, u.2.2) = (u.1 + 1, u.2.1 + (-1), u.2.2 + 0) := by
          simp [sub_eq_add_neg]
        rw [ha, hb, hd_iff 0 0 1, hd_iff 1 (-1) 0]
      simp only [h1, h2]
      by_cases hd : (-1 ≤ v.1 - u.1 ∧ v.1 - u.1 ≤ 1) ∧
          (-1 ≤ v.2.1 - u.2.1 ∧ v.2.1 - u.2.1 ≤ 1) ∧
          (-1 ≤ v.2.2 - u.2.2 ∧ v.2.2 - u.2.2 ≤ 1)
      · exact hcol (v.1 - u.1) (Finset.mem_Icc.mpr hd.1)
          (v.2.1 - u.2.1) (Finset.mem_Icc.mpr hd.2.1)
          (v.2.2 - u.2.2) (Finset.mem_Icc.mpr hd.2.2)
      · rw [slabMatrixFormula_zero_of_large rule c₂ c₃ sMin sMax hbd _ _ hd, neg_zero]
        split_ifs with ha hb
        · rcases ha with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
        · rcases hb with h | h <;> simp only [Prod.mk.injEq] at h <;> omega
        · rfl
  refine ⟨hle, hlin, hstep, slabQuiverOf_skew rule c₂ c₃ sMin sMax,
    slabQuiverOf_locallyFinite rule c₂ c₃ sMin sMax hbd, hslab, hp1, ?_⟩
  intro hle' hstep'
  ext i j
  change slabMutate (slabQuiverOf rule c₂ c₃ sMin sMax) { u | slabLevelFn c₂ c₃ u = sMin }
      (slabSwap (slabLevelFn c₂ c₃) sMin sMax hle' hstep' i)
      (slabSwap (slabLevelFn c₂ c₃) sMin sMax hle' hstep' j) =
    slabQuiverOf rule c₂ c₃ sMin sMax (shiftCoord3D (-1) 0 0 i) (shiftCoord3D (-1) 0 0 j)
  rw [slabMutate_eq_explicit_of_principle1Forward (fun k hk ↦ (hp1 k hk).2)]
  let d : ℤ × ℤ × ℤ := (j.1 - i.1, j.2.1 - i.2.1, j.2.2 - i.2.2)
  have hrhs : slabQuiverOf rule c₂ c₃ sMin sMax (shiftCoord3D (-1) 0 0 i)
      (shiftCoord3D (-1) 0 0 j) =
      slabMatrixFormula rule c₂ c₃ sMin sMax (slabLevelFn c₂ c₃ i - 1) d := by
    rw [slabQuiverOf_apply]
    have hci : shiftCoord3D (-1) 0 0 i = (i.1 - 1, i.2.1, i.2.2) := by
      rcases i with ⟨il, im, in_⟩
      simp [shiftCoord3D_apply, sub_eq_add_neg]
    have hcj : shiftCoord3D (-1) 0 0 j = (j.1 - 1, j.2.1, j.2.2) := by
      rcases j with ⟨jl, jm, jn⟩
      simp [shiftCoord3D_apply, sub_eq_add_neg]
    have hfi' : slabLevelFn c₂ c₃ (shiftCoord3D (-1) 0 0 i) = slabLevelFn c₂ c₃ i - 1 := by
      rw [hci]; simp only [slabLevelFn_def]; ring
    have hd' : ((shiftCoord3D (-1) 0 0 j).1 - (shiftCoord3D (-1) 0 0 i).1,
        (shiftCoord3D (-1) 0 0 j).2.1 - (shiftCoord3D (-1) 0 0 i).2.1,
        (shiftCoord3D (-1) 0 0 j).2.2 - (shiftCoord3D (-1) 0 0 i).2.2) = d := by
      rw [hci, hcj]
      exact Prod.ext (by dsimp only [d]; ring) rfl
    rw [hfi', hd']
  rw [hrhs]
  refine Eq.trans (b := slabStepFormula rule c₂ c₃ sMin sMax (slabLevelFn c₂ c₃ i) d) ?_ ?_
  · rw [slabSwap_linear_eq c₂ c₃ sMin sMax hle' hstep' i,
      slabSwap_linear_eq c₂ c₃ sMin sMax hle' hstep' j, slabStepFormula]
    have hfnj : slabLevelFn c₂ c₃ j =
        slabLevelFn c₂ c₃ i + (d.1 + c₂ * d.2.1 + c₃ * d.2.2) := by
      simp only [slabLevelFn_def, d]; ring
    rw [← hfnj]
    dsimp only
    set oi := if slabLevelFn c₂ c₃ i = sMin then (1, -1, 1)
      else if slabLevelFn c₂ c₃ i = sMax + 1 then (-1, 1, -1) else (0, 0, 0)
    set oj := if slabLevelFn c₂ c₃ j = sMin then (1, -1, 1)
      else if slabLevelFn c₂ c₃ j = sMax + 1 then (-1, 1, -1) else (0, 0, 0)
    have hfi : slabLevelFn c₂ c₃ (i.1 + oi.1, i.2.1 + oi.2.1, i.2.2 + oi.2.2) =
        slabLevelFn c₂ c₃ i + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2) := by
      simp only [slabLevelFn_def]; ring
    have hfj : slabLevelFn c₂ c₃ (j.1 + oj.1, j.2.1 + oj.2.1, j.2.2 + oj.2.2) =
        slabLevelFn c₂ c₃ j + (oj.1 + c₂ * oj.2.1 + c₃ * oj.2.2) := by
      simp only [slabLevelFn_def]; ring
    have hk1 : slabLevelFn c₂ c₃ (i.1 + oi.1 - 1, i.2.1 + oi.2.1, i.2.2 + oi.2.2) =
        slabLevelFn c₂ c₃ i + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2) - 1 := by
      simp only [slabLevelFn_def]; ring
    have hk2 : slabLevelFn c₂ c₃ (i.1 + oi.1, i.2.1 + oi.2.1 + 1, i.2.2 + oi.2.2 - 1) =
        slabLevelFn c₂ c₃ i + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2) - (-c₂ + c₃) := by
      simp only [slabLevelFn_def]; ring
    have hk3 : slabLevelFn c₂ c₃ (i.1 + oi.1, i.2.1 + oi.2.1, i.2.2 + oi.2.2 - 1) =
        slabLevelFn c₂ c₃ i + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2) - c₃ := by
      simp only [slabLevelFn_def]; ring
    have hk4 : slabLevelFn c₂ c₃ (i.1 + oi.1 - 1, i.2.1 + oi.2.1 + 1, i.2.2 + oi.2.2) =
        slabLevelFn c₂ c₃ i + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2) - (1 - c₂) := by
      simp only [slabLevelFn_def]; ring
    have hd0 : ((j.1 + oj.1) - (i.1 + oi.1), (j.2.1 + oj.2.1) - (i.2.1 + oi.2.1),
        (j.2.2 + oj.2.2) - (i.2.2 + oi.2.2)) =
        (d.1 + oj.1 - oi.1, d.2.1 + oj.2.1 - oi.2.1, d.2.2 + oj.2.2 - oi.2.2) := by
      ext <;> dsimp only [d] <;> ring
    have hd1 : ((j.1 + oj.1) - (i.1 + oi.1 - 1), (j.2.1 + oj.2.1) - (i.2.1 + oi.2.1),
        (j.2.2 + oj.2.2) - (i.2.2 + oi.2.2)) =
        (d.1 + oj.1 - oi.1 + 1, d.2.1 + oj.2.1 - oi.2.1, d.2.2 + oj.2.2 - oi.2.2) := by
      ext <;> dsimp only [d] <;> ring
    have hd2 : ((j.1 + oj.1) - (i.1 + oi.1), (j.2.1 + oj.2.1) - (i.2.1 + oi.2.1 + 1),
        (j.2.2 + oj.2.2) - (i.2.2 + oi.2.2 - 1)) =
        (d.1 + oj.1 - oi.1, d.2.1 + oj.2.1 - oi.2.1 - 1, d.2.2 + oj.2.2 - oi.2.2 + 1) := by
      ext <;> dsimp only [d] <;> ring
    have hd3 : ((j.1 + oj.1) - (i.1 + oi.1), (j.2.1 + oj.2.1) - (i.2.1 + oi.2.1),
        (j.2.2 + oj.2.2) - (i.2.2 + oi.2.2 - 1)) =
        (d.1 + oj.1 - oi.1, d.2.1 + oj.2.1 - oi.2.1, d.2.2 + oj.2.2 - oi.2.2 + 1) := by
      ext <;> dsimp only [d] <;> ring
    have hd4 : ((j.1 + oj.1) - (i.1 + oi.1 - 1), (j.2.1 + oj.2.1) - (i.2.1 + oi.2.1 + 1),
        (j.2.2 + oj.2.2) - (i.2.2 + oi.2.2)) =
        (d.1 + oj.1 - oi.1 + 1, d.2.1 + oj.2.1 - oi.2.1 - 1, d.2.2 + oj.2.2 - oi.2.2) := by
      ext <;> dsimp only [d] <;> ring
    simp only [slabQuiverOf_apply]
    rw [hfi, hfj, hk1, hk2, hk3, hk4, hd0, hd1, hd2, hd3, hd4]
  set s := slabLevelFn c₂ c₃ i
  set s2 := s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2)
  by_cases hs : sMin + 1 ≤ s ∧ s ≤ sMax + 1
  · by_cases hs2 : sMin + 1 ≤ s2 ∧ s2 ≤ sMax + 1
    · by_cases hd : (-3 ≤ d.1 ∧ d.1 ≤ 3) ∧ (-3 ≤ d.2.1 ∧ d.2.1 ≤ 3) ∧
          (-3 ≤ d.2.2 ∧ d.2.2 ≤ 3)
      · exact hper s (Finset.mem_Icc.mpr hs) d.1 (Finset.mem_Icc.mpr hd.1)
          d.2.1 (Finset.mem_Icc.mpr hd.2.1) d.2.2 (Finset.mem_Icc.mpr hd.2.2)
      · have hs_ne : s ≠ sMin := by omega
        have hs2_ne : s2 ≠ sMin := by omega
        rw [slabStepFormula]
        dsimp only [s2]
        set oi := if s = sMin then (1, -1, 1)
          else if s = sMax + 1 then (-1, 1, -1) else (0, 0, 0)
        set oj := if s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2) = sMin then (1, -1, 1)
          else if s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2) = sMax + 1 then (-1, 1, -1) else (0, 0, 0)
        have hoi : -1 ≤ oi.1 ∧ oi.1 ≤ 0 ∧ 0 ≤ oi.2.1 ∧ oi.2.1 ≤ 1 ∧
            -1 ≤ oi.2.2 ∧ oi.2.2 ≤ 0 := by dsimp only [oi]; split_ifs <;> dsimp only <;> omega
        have hoj : -1 ≤ oj.1 ∧ oj.1 ≤ 0 ∧ 0 ≤ oj.2.1 ∧ oj.2.1 ≤ 1 ∧
            -1 ≤ oj.2.2 ∧ oj.2.2 ≤ 0 := by dsimp only [oj]; split_ifs <;> dsimp only <;> omega
        have hz := slabMatrixFormula_zero_of_large rule c₂ c₃ sMin sMax hbd
        have hf0 : slabMatrixFormula rule c₂ c₃ sMin sMax (s + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2))
            (d.1 + oj.1 - oi.1, d.2.1 + oj.2.1 - oi.2.1, d.2.2 + oj.2.2 - oi.2.2) = 0 :=
          hz _ _ (by dsimp only; omega)
        have hf1 : slabMatrixFormula rule c₂ c₃ sMin sMax
            (s + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2) - 1)
            (d.1 + oj.1 - oi.1 + 1, d.2.1 + oj.2.1 - oi.2.1, d.2.2 + oj.2.2 - oi.2.2) = 0 :=
          hz _ _ (by dsimp only; omega)
        have hf2 : slabMatrixFormula rule c₂ c₃ sMin sMax
            (s + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2) - (-c₂ + c₃))
            (d.1 + oj.1 - oi.1, d.2.1 + oj.2.1 - oi.2.1 - 1,
              d.2.2 + oj.2.2 - oi.2.2 + 1) = 0 := hz _ _ (by dsimp only; omega)
        have hf3 : slabMatrixFormula rule c₂ c₃ sMin sMax
            (s + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2) - c₃)
            (d.1 + oj.1 - oi.1, d.2.1 + oj.2.1 - oi.2.1, d.2.2 + oj.2.2 - oi.2.2 + 1) = 0 :=
          hz _ _ (by dsimp only; omega)
        have hf4 : slabMatrixFormula rule c₂ c₃ sMin sMax
            (s + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2) - (1 - c₂))
            (d.1 + oj.1 - oi.1 + 1, d.2.1 + oj.2.1 - oi.2.1 - 1,
              d.2.2 + oj.2.2 - oi.2.2) = 0 := hz _ _ (by dsimp only; omega)
        have hrhs0 : slabMatrixFormula rule c₂ c₃ sMin sMax (s - 1) d = 0 := hz _ _ (by omega)
        rw [hf0, hf1, hf2, hf3, hf4, hrhs0]
        split_ifs <;> simp
    · have hrhs0 : slabMatrixFormula rule c₂ c₃ sMin sMax (s - 1) d = 0 :=
        slabMatrixFormula_zero_of_target rule c₂ c₃ sMin sMax (s - 1) d (by omega)
      rw [hrhs0, slabStepFormula]
      dsimp only [s2]
      set oi := if s = sMin then (1, -1, 1) else if s = sMax + 1 then (-1, 1, -1) else (0, 0, 0)
      set oj := if s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2) = sMin then (1, -1, 1)
        else if s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2) = sMax + 1 then (-1, 1, -1) else (0, 0, 0)
      set si := s + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2)
      set sj := s + (d.1 + c₂ * d.2.1 + c₃ * d.2.2) + (oj.1 + c₂ * oj.2.1 + c₃ * oj.2.2)
      have hsj_out : sj < sMin ∨ sMax < sj := by
        dsimp only [sj, oj]; split_ifs <;> dsimp only <;> omega
      have hzt := slabMatrixFormula_zero_of_target rule c₂ c₃ sMin sMax
      have ht0 : si + ((d.1 + oj.1 - oi.1) + c₂ * (d.2.1 + oj.2.1 - oi.2.1) +
          c₃ * (d.2.2 + oj.2.2 - oi.2.2)) = sj := by dsimp only [si, sj]; ring
      have ht1 : (si - 1) + ((d.1 + oj.1 - oi.1 + 1) + c₂ * (d.2.1 + oj.2.1 - oi.2.1) +
          c₃ * (d.2.2 + oj.2.2 - oi.2.2)) = sj := by dsimp only [si, sj]; ring
      have ht2 : (si - (-c₂ + c₃)) + ((d.1 + oj.1 - oi.1) +
          c₂ * (d.2.1 + oj.2.1 - oi.2.1 - 1) + c₃ * (d.2.2 + oj.2.2 - oi.2.2 + 1)) = sj := by
        dsimp only [si, sj]; ring
      have ht3 : (si - c₃) + ((d.1 + oj.1 - oi.1) + c₂ * (d.2.1 + oj.2.1 - oi.2.1) +
          c₃ * (d.2.2 + oj.2.2 - oi.2.2 + 1)) = sj := by dsimp only [si, sj]; ring
      have ht4 : (si - (1 - c₂)) + ((d.1 + oj.1 - oi.1 + 1) +
          c₂ * (d.2.1 + oj.2.1 - oi.2.1 - 1) + c₃ * (d.2.2 + oj.2.2 - oi.2.2)) = sj := by
        dsimp only [si, sj]; ring
      rw [hzt si _ (by rw [ht0]; omega), hzt (si - 1) _ (by rw [ht1]; omega),
        hzt (si - (-c₂ + c₃)) _ (by rw [ht2]; omega), hzt (si - c₃) _ (by rw [ht3]; omega),
        hzt (si - (1 - c₂)) _ (by rw [ht4]; omega)]
      split_ifs <;> simp
  · have hrhs0 : slabMatrixFormula rule c₂ c₃ sMin sMax (s - 1) d = 0 :=
      slabMatrixFormula_zero_of_s rule c₂ c₃ sMin sMax (s - 1) d (by omega)
    rw [hrhs0, slabStepFormula]
    dsimp only
    set oi := if s = sMin then (1, -1, 1) else if s = sMax + 1 then (-1, 1, -1) else (0, 0, 0)
    set si := s + (oi.1 + c₂ * oi.2.1 + c₃ * oi.2.2)
    have hsi_out : si < sMin ∨ sMax < si := by
      dsimp only [si, oi]; split_ifs <;> dsimp only <;> omega
    have hn1 : si - 1 ≠ sMin := by omega
    have hn2 : si - (-c₂ + c₃) ≠ sMin := by omega
    have hn3 : si - c₃ ≠ sMin := by omega
    have hn4 : si - (1 - c₂) ≠ sMin := by omega
    rw [slabMatrixFormula_zero_of_s rule c₂ c₃ sMin sMax si _ (by omega),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hn1 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hn2 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hn3 h)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hn4 h))]
    split_ifs <;> simp

theorem slabQuiverOf_eq_zero_of_large (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ)
    (hbd : ∀ s d, ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧
      (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1)) → rule s d = 0) (u v : ℤ × ℤ × ℤ)
    (hd : ¬ ((-1 ≤ v.1 - u.1 ∧ v.1 - u.1 ≤ 1) ∧ (-1 ≤ v.2.1 - u.2.1 ∧ v.2.1 - u.2.1 ≤ 1) ∧
      (-1 ≤ v.2.2 - u.2.2 ∧ v.2.2 - u.2.2 ≤ 1))) :
    slabQuiverOf rule c₂ c₃ sMin sMax u v = 0 :=
  slabMatrixFormula_zero_of_large rule c₂ c₃ sMin sMax hbd _ _ hd

end SlabQuiverBuilder

section FirstHirotaMiwaQuiver

/-- Directed arrow rule for the first Hirota–Miwa quiver `\eqref{quiver:hirota-miwa1}`
(`main2.tex:420-508`) on slab `-1 ≤ l - m + n ≤ 1`. -/
def hmQuiver1Rule (s : ℤ) (d : ℤ × ℤ × ℤ) : ℤ :=
  if s = -1 then if d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
  else if s = 0 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, 0, -1) then 1 else 0
  else if s = 1 then if d = (-1, 0, 0) ∨ d = (0, 1, -1) then 1 else 0
  else 0

theorem hmQuiver1Rule_def (s : ℤ) (d : ℤ × ℤ × ℤ) :
    hmQuiver1Rule s d =
      if s = -1 then if d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
      else if s = 0 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, 0, -1) then 1 else 0
      else if s = 1 then if d = (-1, 0, 0) ∨ d = (0, 1, -1) then 1 else 0
      else 0 := by rfl

private theorem hmQuiver1Rule_bd (s : ℤ) (d : ℤ × ℤ × ℤ)
    (hd : ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧ (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1))) :
    hmQuiver1Rule s d = 0 := by
  rw [hmQuiver1Rule_def]
  split_ifs <;> try rfl
  all_goals exfalso; apply hd; rcases ‹_› with h | h <;>
    first | (rcases h with h | h <;> simp [h]) | simp [h]

/-- Linear slab level `l - m + n` for `hmQuiver1`. -/
def hmQuiver1Fn (u : ℤ × ℤ × ℤ) : ℤ := slabLevelFn (-1) 1 u

theorem hmQuiver1Fn_def (u : ℤ × ℤ × ℤ) : hmQuiver1Fn u = slabLevelFn (-1) 1 u := by rfl

@[simp]
theorem hmQuiver1Fn_apply (l m n : ℤ) : hmQuiver1Fn (l, m, n) = l - m + n := by
  rw [hmQuiver1Fn_def, slabLevelFn_apply]; ring

/-- First 3D Hirota–Miwa quiver `\eqref{quiver:hirota-miwa1}` (`main2.tex:420-508`). -/
def hmQuiver1 : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ :=
  slabQuiverOf hmQuiver1Rule (-1) 1 (-1) 1

theorem hmQuiver1_def : hmQuiver1 = slabQuiverOf hmQuiver1Rule (-1) 1 (-1) 1 := by rfl

theorem hmQuiver1_skew : IsSkewSymmetricMatrix hmQuiver1 :=
  slabQuiverOf_skew hmQuiver1Rule (-1) 1 (-1) 1

theorem hmQuiver1_locallyFinite : IsLocallyFiniteMatrix hmQuiver1 :=
  slabQuiverOf_locallyFinite hmQuiver1Rule (-1) 1 (-1) 1 hmQuiver1Rule_bd

/-- Both Principle 1 (`HasPrinciple1Forward` on `l - m + n = -1`) and Principle 2 periodicity hold
for `hmQuiver1`. -/
theorem hmQuiver1_isPeriodicSlabQuiver :
    IsPeriodicSlabQuiver hmQuiver1 hmQuiver1Fn (-1) 1 := by
  refine slabQuiverOf_isPeriodicSlabQuiver hmQuiver1Rule (-1) 1 (-1) 1
    (by decide) (by decide) (by decide) hmQuiver1Rule_bd (by decide) (by decide) (by decide)

/-- `(1, 1, 0)`-reduction algebra homomorphism `MvPolynomial (ℤ × ℤ × ℤ) ℚ →ₐ[ℚ]
MvPolynomial (ℤ × ℤ) ℚ` sending `X (l, m, n)` to `X (l - m, n)` (`main2.tex:511`). -/
noncomputable def reduce110Hom : MvPolynomial (ℤ × ℤ × ℤ) ℚ →ₐ[ℚ] MvPolynomial (ℤ × ℤ) ℚ :=
  MvPolynomial.rename fun u ↦ (u.1 - u.2.1, u.2.2)

theorem reduce110Hom_def :
    reduce110Hom = MvPolynomial.rename (R := ℚ) fun u : ℤ × ℤ × ℤ ↦ (u.1 - u.2.1, u.2.2) := by rfl

@[simp]
theorem reduce110Hom_X (l m n : ℤ) :
    reduce110Hom (MvPolynomial.X (l, m, n)) = MvPolynomial.X (l - m, n) := by
  rw [reduce110Hom_def, MvPolynomial.rename_X]

/-- The `(1, 1, 0)`-reduction sends `hirotaMiwaEq` to `discreteKdVEq` (`main2.tex:511`). -/
theorem reduce110Hom_hirotaMiwaEq : reduce110Hom hirotaMiwaEq = discreteKdVEq := by
  rw [hirotaMiwaEq_def, discreteKdVEq_def]
  simp only [map_sub, map_mul, reduce110Hom_X]
  norm_num; ring

/-- `(1, 1, 0)`-reduction of a 3D exchange matrix at slice `m₀`, matching the infinite sum
`∑_{t : ℤ} B (u.1, m₀, u.2) (v.1 + t, m₀ + t, v.2)` for locally finite unit-step quivers. -/
def hmReduce110 (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (m₀ : ℤ) (u v : ℤ × ℤ) : ℤ :=
  ∑ t ∈ Finset.Icc (-4 : ℤ) 4, B (u.1, m₀, u.2) (v.1 + t, m₀ + t, v.2)

theorem hmReduce110_def (B : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ) (m₀ : ℤ) (u v : ℤ × ℤ) :
    hmReduce110 B m₀ u v =
      ∑ t ∈ Finset.Icc (-4 : ℤ) 4, B (u.1, m₀, u.2) (v.1 + t, m₀ + t, v.2) := by rfl

theorem hmReduce110_eq_finsum (rule : ℤ → ℤ × ℤ × ℤ → ℤ) (c₂ c₃ sMin sMax : ℤ)
    (hbd : ∀ s d, ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧
      (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1)) → rule s d = 0) (m₀ : ℤ) (u v : ℤ × ℤ) :
    hmReduce110 (slabQuiverOf rule c₂ c₃ sMin sMax) m₀ u v =
      ∑ᶠ t : ℤ, slabQuiverOf rule c₂ c₃ sMin sMax (u.1, m₀, u.2) (v.1 + t, m₀ + t, v.2) := by
  rw [hmReduce110_def]; symm
  refine finsum_eq_sum_of_support_subset _ fun t ht ↦ ?_
  rw [Function.mem_support] at ht; by_contra hmem
  simp only [Finset.coe_Icc, Set.mem_Icc, not_and, not_le] at hmem
  exact ht (slabQuiverOf_eq_zero_of_large rule c₂ c₃ sMin sMax hbd _ _ (by dsimp only; omega))

/-- The `(1, 1, 0)`-reduction of `hmQuiver1` at `m₀ = 1` reproduces `dkdvMatrix1`
(`main2.tex:511, 719-725`) identically. -/
theorem hmQuiver1_reduce110_eq_dkdv1 (i j : ℤ) :
    hmReduce110 hmQuiver1 1 (dkdvToLattice i) (dkdvToLattice j) = dkdvMatrix1 i j := by
  have hr_bd : 0 ≤ i % 3 ∧ i % 3 ≤ 2 := by omega
  by_cases hoff : -4 ≤ j - i ∧ j - i ≤ 4
  · set r : ℤ := i % 3
    set off : ℤ := j - i
    have hr_eq : i % 3 = r := rfl
    have hoff_eq : j - i = off := rfl
    have hjdiv : j / 3 = i / 3 + (r + off) / 3 := by omega
    have hjmod : j % 3 = (r + off) % 3 := by omega
    rw [hmReduce110_def, dkdvMatrix1_apply]
    simp only [hmQuiver1_def, slabQuiverOf_apply, dkdvToLattice_def, slabLevelFn_apply,
      hjdiv, hjmod, hr_eq, hoff_eq]
    have hs : (i / 3 + r) + -1 * 1 + 1 * -(i / 3) = r - 1 := by ring
    have hd1 : ∀ t : ℤ, (i / 3 + (r + off) / 3 + (r + off) % 3 + t) - (i / 3 + r) =
        (r + off) / 3 + (r + off) % 3 - r + t := fun t ↦ by ring
    have hd2 : ∀ t : ℤ, 1 + t - 1 = t := fun t ↦ by ring
    have hd3 : -(i / 3 + (r + off) / 3) - -(i / 3) = -((r + off) / 3) := by ring
    simp_rw [hs, hd1, hd2, hd3]
    have hfin : ∀ r' ∈ Finset.Icc (0 : ℤ) 2, ∀ off' ∈ Finset.Icc (-4 : ℤ) 4,
        (∑ t ∈ Finset.Icc (-4 : ℤ) 4, slabMatrixFormula hmQuiver1Rule (-1) 1 (-1) 1 (r' - 1)
          ((r' + off') / 3 + (r' + off') % 3 - r' + t, t, -((r' + off') / 3))) =
        if r' = 0 then if off' = -2 ∨ off' = 2 then 1 else if off' = -1 ∨ off' = 1 then -1 else 0
        else if r' = 1 then
          if off' = -2 ∨ off' = -1 ∨ off' = 3 then 1
          else if off' = -3 ∨ off' = 1 ∨ off' = 2 then -1 else 0
        else if off' = -1 ∨ off' = 1 then 1 else if off' = -2 ∨ off' = 2 then -1 else 0 := by
      decide
    exact hfin r (Finset.mem_Icc.mpr hr_bd) off (Finset.mem_Icc.mpr hoff)
  · rw [hmReduce110_def, dkdvMatrix1_apply]
    have hsum0 : (∑ t ∈ Finset.Icc (-4 : ℤ) 4,
        hmQuiver1 ((dkdvToLattice i).1, 1, (dkdvToLattice i).2)
          ((dkdvToLattice j).1 + t, 1 + t, (dkdvToLattice j).2)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ slabQuiverOf_eq_zero_of_large hmQuiver1Rule (-1) 1 (-1) 1
        hmQuiver1Rule_bd _ _ ?_
      simp only [dkdvToLattice_def]; omega
    rw [hsum0]; dsimp only; split_ifs <;> omega

end FirstHirotaMiwaQuiver

section SecondHirotaMiwaQuiver

/-- Directed arrow rule for the second Hirota–Miwa quiver (`main2.tex:518-628`) on slab
`-1 ≤ l - m + 2n ≤ 2`. -/
def hmQuiver2Rule (s : ℤ) (d : ℤ × ℤ × ℤ) : ℤ :=
  if s = -1 then if d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
  else if s = 0 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
  else if s = 1 then if d = (-1, 0, 0) ∨ d = (0, 1, 0) ∨ d = (1, 0, -1) then 1 else 0
  else if s = 2 then if d = (-1, 0, 0) ∨ d = (0, 1, -1) then 1 else 0
  else 0

theorem hmQuiver2Rule_def (s : ℤ) (d : ℤ × ℤ × ℤ) :
    hmQuiver2Rule s d =
      if s = -1 then if d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
      else if s = 0 then if d = (-1, 0, 0) ∨ d = (0, 0, 1) ∨ d = (1, -1, 0) then 1 else 0
      else if s = 1 then if d = (-1, 0, 0) ∨ d = (0, 1, 0) ∨ d = (1, 0, -1) then 1 else 0
      else if s = 2 then if d = (-1, 0, 0) ∨ d = (0, 1, -1) then 1 else 0
      else 0 := by rfl

private theorem hmQuiver2Rule_bd (s : ℤ) (d : ℤ × ℤ × ℤ)
    (hd : ¬ ((-1 ≤ d.1 ∧ d.1 ≤ 1) ∧ (-1 ≤ d.2.1 ∧ d.2.1 ≤ 1) ∧ (-1 ≤ d.2.2 ∧ d.2.2 ≤ 1))) :
    hmQuiver2Rule s d = 0 := by
  rw [hmQuiver2Rule_def]
  split_ifs <;> try rfl
  all_goals exfalso; apply hd; rcases ‹_› with h | h <;>
    first | (rcases h with h | h <;> simp [h]) | simp [h]

/-- Linear slab level `l - m + 2n` for `hmQuiver2`. -/
def hmQuiver2Fn (u : ℤ × ℤ × ℤ) : ℤ := slabLevelFn (-1) 2 u

theorem hmQuiver2Fn_def (u : ℤ × ℤ × ℤ) : hmQuiver2Fn u = slabLevelFn (-1) 2 u := by rfl

@[simp]
theorem hmQuiver2Fn_apply (l m n : ℤ) : hmQuiver2Fn (l, m, n) = l - m + 2 * n := by
  rw [hmQuiver2Fn_def, slabLevelFn_apply]; ring

/-- Second 3D Hirota–Miwa quiver (`main2.tex:518-628`). -/
def hmQuiver2 : Matrix (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) ℤ :=
  slabQuiverOf hmQuiver2Rule (-1) 2 (-1) 2

theorem hmQuiver2_def : hmQuiver2 = slabQuiverOf hmQuiver2Rule (-1) 2 (-1) 2 := by rfl

theorem hmQuiver2_skew : IsSkewSymmetricMatrix hmQuiver2 :=
  slabQuiverOf_skew hmQuiver2Rule (-1) 2 (-1) 2

theorem hmQuiver2_locallyFinite : IsLocallyFiniteMatrix hmQuiver2 :=
  slabQuiverOf_locallyFinite hmQuiver2Rule (-1) 2 (-1) 2 hmQuiver2Rule_bd

/-- Both Principle 1 (`HasPrinciple1Forward` on `l - m + 2n = -1`) and Principle 2 periodicity hold
for `hmQuiver2`. -/
theorem hmQuiver2_isPeriodicSlabQuiver :
    IsPeriodicSlabQuiver hmQuiver2 hmQuiver2Fn (-1) 2 := by
  refine slabQuiverOf_isPeriodicSlabQuiver hmQuiver2Rule (-1) 2 (-1) 2
    (by decide) (by decide) (by decide) hmQuiver2Rule_bd (by decide) (by decide) (by decide)

/-- The `(1, 1, 0)`-reduction of `hmQuiver2` at `m₀ = 1` reproduces `dkdvMatrix2`
(`\eqref{quiver:dkdv2}`, `main2.tex:631-667`) identically. -/
theorem hmQuiver2_reduce110_eq_dkdv2 (i j : ℤ) :
    hmReduce110 hmQuiver2 1 (dkdv2ToLattice i) (dkdv2ToLattice j) = dkdvMatrix2 i j := by
  have hr_bd : 0 ≤ i % 4 ∧ i % 4 ≤ 3 := by omega
  by_cases hoff : -4 ≤ j - i ∧ j - i ≤ 4
  · set r : ℤ := i % 4
    set off : ℤ := j - i
    have hr_eq : i % 4 = r := rfl
    have hoff_eq : j - i = off := rfl
    have hjdiv : j / 4 = i / 4 + (r + off) / 4 := by omega
    have hjmod : j % 4 = (r + off) % 4 := by omega
    rw [hmReduce110_def, dkdvMatrix2_apply]
    simp only [hmQuiver2_def, slabQuiverOf_apply, dkdv2ToLattice_def, slabLevelFn_apply,
      hjdiv, hjmod, hr_eq, hoff_eq]
    have hs : (2 * (i / 4) + r) + -1 * 1 + 2 * -(i / 4) = r - 1 := by ring
    have hd1 : ∀ t : ℤ, (2 * (i / 4 + (r + off) / 4) + (r + off) % 4 + t) - (2 * (i / 4) + r) =
        2 * ((r + off) / 4) + (r + off) % 4 - r + t := fun t ↦ by ring
    have hd2 : ∀ t : ℤ, 1 + t - 1 = t := fun t ↦ by ring
    have hd3 : -(i / 4 + (r + off) / 4) - -(i / 4) = -((r + off) / 4) := by ring
    simp_rw [hs, hd1, hd2, hd3]
    have hfin : ∀ r' ∈ Finset.Icc (0 : ℤ) 3, ∀ off' ∈ Finset.Icc (-4 : ℤ) 4,
        (∑ t ∈ Finset.Icc (-4 : ℤ) 4, slabMatrixFormula hmQuiver2Rule (-1) 2 (-1) 2 (r' - 1)
          (2 * ((r' + off') / 4) + (r' + off') % 4 - r' + t, t, -((r' + off') / 4))) =
        if r' = 0 then if off' = -2 ∨ off' = 2 then 1 else if off' = -1 ∨ off' = 1 then -1 else 0
        else if r' = 1 then
          if off' = -3 then -1
          else if off' = -2 ∨ off' = -1 ∨ off' = 2 then 1
          else if off' = 1 then -2
          else 0
        else if r' = 2 then
          if off' = 1 then -1
          else if off' = -1 then 2
          else if off' = -2 ∨ off' = 2 then -1
          else if off' = 3 then 1
          else 0
        else if off' = -2 ∨ off' = 2 then -1 else if off' = -1 ∨ off' = 1 then 1 else 0 := by
      decide
    exact hfin r (Finset.mem_Icc.mpr hr_bd) off (Finset.mem_Icc.mpr hoff)
  · rw [hmReduce110_def, dkdvMatrix2_apply]
    have hsum0 : (∑ t ∈ Finset.Icc (-4 : ℤ) 4,
        hmQuiver2 ((dkdv2ToLattice i).1, 1, (dkdv2ToLattice i).2)
          ((dkdv2ToLattice j).1 + t, 1 + t, (dkdv2ToLattice j).2)) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ slabQuiverOf_eq_zero_of_large hmQuiver2Rule (-1) 2 (-1) 2
        hmQuiver2Rule_bd _ _ ?_
      simp only [dkdv2ToLattice_def]; omega
    rw [hsum0]; dsimp only; split_ifs <;> omega

end SecondHirotaMiwaQuiver

end Papers.arxiv_2404_02055
