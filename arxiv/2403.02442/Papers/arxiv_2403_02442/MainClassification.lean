module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grant Moles, "Non-Abelian extensions of
   degree $p^3$ and $p^4$ in characteristic $p>2$", arXiv:2403.02442 (v1),
   https://arxiv.org/abs/2403.02442v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2403_02442.BurnsideClassification
public import Papers.arxiv_2403_02442.DegreeP3Extensions
public import Papers.arxiv_2403_02442.DegreeP4Extensions
public import Papers.arxiv_2403_02442.DegreeP4Forward
public import Papers.arxiv_2403_02442.TenthP4Extensions

import PaperLib.FieldTheory.Galois.WittLifting
import Mathlib.Algebra.Field.ZMod

/-!
# Classification of Non-Abelian Galois Extensions of Degree $p^4$ ($p > 2$)

This module synthesizes Burnside's ten-group classification of non-abelian groups of order $p^4$
(`Papers.arxiv_2403_02442.BurnsideClassification`) with the Artin–Schreier characterizations for
$G_{\vec{a},\vec{b}}$ (`Papers.arxiv_2403_02442.DegreeP4Forward`,
`Papers.arxiv_2403_02442.DegreeP4Extensions`) and for $H$
(`Papers.arxiv_2403_02442.TenthP4Extensions`) to establish the complete Artin–Schreier
classification of non-abelian Galois extensions of degree $p^4$ in odd prime characteristic $p$,
together with explicit inverse Galois realizations over $\mathbb{F}_p(X)$ (`RatFunc (ZMod p)`) for
every parameter family. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02442.theorem_1_1_forward`: forward direction of the main classification for
  any non-abelian Galois extension $K_4 / K_0$ of degree $p^4$ ($p \neq 2$) and any quadratic
  non-residue $\alpha \in \mathrm{ZMod}\, p$, producing adapted Artin–Schreier generators and
  automorphism shifts for either a Table 1 group $G_{\vec{a},\vec{b}}$ or the tenth group $H$.
* `Papers.arxiv_2403_02442.theorem_1_1_converse_table1`,
  `Papers.arxiv_2403_02442.theorem_1_1_converse_tenth`: converse directions showing that any
  degree-$p^4$ Artin–Schreier tower of either form is Galois and non-abelian with the corresponding
  Galois group (`DegreeP4Group` for `IsTable1Param`, or `TenthP4Group` / `TenthP4GroupFourGen`).
* `Papers.arxiv_2403_02442.theorem_1_1_iff`,
  `Papers.arxiv_2403_02442.nonAbelian_degree_p_pow_four_iff`: two-way characterizations of
  non-abelian Galois extensions of degree $p^4$ in odd prime characteristic $p$.
* `Papers.arxiv_2403_02442.exists_ratFunc_realization_degreeP3Group`,
  `Papers.arxiv_2403_02442.exists_ratFunc_realization_table1`,
  `Papers.arxiv_2403_02442.exists_ratFunc_realization_tenthP4Group`: explicit realizations over
  $\mathbb{F}_p(X)$ inside $\overline{\mathbb{F}_p(X)}$ witnessing joint satisfiability of all
  hypotheses for every parameter tuple in `DegreeP3Group`, `IsTable1Param`, and `TenthP4Group`.

## Source correspondence

* `GaloisResearchPaper.tex`:
  * Section 1, Theorem 1.1 and Table 1 (lines 51–106), and Section 3 concluding synthesis
    (line 383): `theorem_1_1_forward`, `theorem_1_1_converse_table1`, `theorem_1_1_converse_tenth`,
    `theorem_1_1_iff`, `nonAbelian_degree_p_pow_four_iff`.
  * Section 1, Witt realization context over characteristic-$p$ rational function fields (line 49):
    `exists_ratFunc_realization_degreeP3Group`, `exists_ratFunc_realization_table1`,
    `exists_ratFunc_realization_tenthP4Group`.

## Formalization Notes

None in Theorem 1.1 when specialized to the nine parameter tuples of Table 1 (`IsTable1Param`), all
of which satisfy $a_1 b_3 = 0$; see `Papers.arxiv_2403_02442.DegreeP4Counterexample` and
`README.md#formalization-notes` for the converse of Theorem 3.1 when $a_1 b_3 \neq 0$.
-/

public section

open IntermediateField

namespace Papers.arxiv_2403_02442

/-! ### 1. Non-Commutativity Transfer Across Multiplicative Equivalences -/

private lemma not_isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hnc : ¬ IsMulCommutative H) : ¬ IsMulCommutative G := by
  intro hcomm
  refine hnc ⟨⟨fun x y ↦ ?_⟩⟩
  apply e.symm.injective
  rw [map_mul, map_mul]
  exact @mul_comm G ⟨hcomm.is_comm.comm⟩ (e.symm x) (e.symm y)

/-! ### 2. Forward and Converse Directions of the Degree-$p^4$ Non-Abelian Classification -/

/-- Forward direction of the degree-$p^4$ non-abelian classification: for any odd prime $p$, any
quadratic non-residue $\alpha \in \mathrm{ZMod}\, p$, and any non-abelian Galois extension
$K_4 / K_0$ of degree $p^4$ in characteristic $p$, either $\mathrm{Gal}(K_4 / K_0)$ is isomorphic
to `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃` for a tuple satisfying `IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃`
with adapted Artin–Schreier generators $x_1, x_2, x_3, x_4 \in K_4$ and shifts, or
$\mathrm{Gal}(K_4 / K_0)$ is isomorphic to `TenthP4Group p` with adapted Artin–Schreier generators
defined by $D_1$ and $D_2$. -/
theorem theorem_1_1_forward {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p] [IsGalois K₀ K₄]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4) {α : ZMod p} (hα : ¬ IsSquare α)
    (hnc : ¬ IsMulCommutative Gal(K₄/K₀)) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    (∃ (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p)
        (φ : Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃)
        (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
        IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃ ∧
        IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
        x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧
        x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
        x₃ ^ p - x₃ =
          (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
            (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
        x₄ ^ p - x₄ =
          (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
            (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
            (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
            (ZMod.cast b₃ : K₄) *
              ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
                algebraMap K₀ K₄ β₃ * x₁) +
            algebraMap K₀ K₄ β₄ ∧
        (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₁ - x₁ = 1 ∧
        (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₂ - x₂ = 1 ∧
        (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₂ - x₂ = 0 ∧
        (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ = 1 ∧
        (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ = 0 ∧
        (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₃ - x₃ =
          (ZMod.cast a₀ : K₄) * x₂ + (ZMod.cast a₁ : K₄) * wittC₁Eval p x₁ ∧
        (φ.symm (.σ₄ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ = 1 ∧
        (φ.symm (.σ₃ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ = 0 ∧
        (φ.symm (.σ₂ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ =
          (ZMod.cast b₂ : K₄) * wittC₁Eval p x₂ ∧
        (φ.symm (.σ₁ p a₀ a₁ b₀ b₁ b₂ b₃)) x₄ - x₄ =
          (ZMod.cast b₀ : K₄) * x₂ + (ZMod.cast b₁ : K₄) * wittC₁Eval p x₁ +
            (ZMod.cast b₃ : K₄) * x₃) ∨
      (∃ (φ : Gal(K₄/K₀) ≃* TenthP4Group p)
        (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
        IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
        x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧
        x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
        x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
        x₄ ^ p - x₄ =
          algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄ ∧
        (φ.symm (.σ₁ p)) x₁ - x₁ = 1 ∧
        (φ.symm (.σ₂ p)) x₂ - x₂ = 1 ∧
        (φ.symm (.σ₁ p)) x₂ - x₂ = 0 ∧
        (φ.symm (.σ₃ p)) x₃ - x₃ = 1 ∧
        (φ.symm (.σ₂ p)) x₃ - x₃ = 0 ∧
        (φ.symm (.σ₁ p)) x₃ - x₃ = wittC₁Eval p x₁ ∧
        (φ.symm (.σ₄ p)) x₄ - x₄ = 1 ∧
        (φ.symm (.σ₂ p)) x₄ - x₄ = 0 ∧
        (φ.symm (.σ₁ p)) x₄ - x₄ = x₂ + wittC₂Eval p x₁ x₃) := by
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  let _ : FiniteDimensional K₀ K₄ :=
    Module.finite_of_finrank_pos (hdeg ▸ pow_pos (Fact.out : p.Prime).pos 4)
  have hcard : Nat.card Gal(K₄/K₀) = p ^ 4 :=
    (IsGalois.card_aut_eq_finrank K₀ K₄).trans hdeg
  rcases exists_iso_table1_or_tenthP4Group hp hα hcard hnc with
    ⟨a₀, a₁, b₀, b₁, b₂, b₃, htab, ⟨φ⟩⟩ | htenth
  · obtain ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄,
        hσ₁x₁, hσ₂x₂, hσ₁x₂, hσ₃x₃, hσ₂x₃, hσ₁x₃, hσ₄x₄, hσ₃x₄, hσ₂x₄, hσ₁x₄⟩ :=
      theorem_3_1_forward hp hdeg φ
    exact Or.inl ⟨a₀, a₁, b₀, b₁, b₂, b₃, φ, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htab, htop,
      hwp₁, hwp₂, hwp₃, hwp₄, hσ₁x₁, hσ₂x₂, hσ₁x₂, hσ₃x₃, hσ₂x₃, hσ₁x₃,
      hσ₄x₄, hσ₃x₄, hσ₂x₄, hσ₁x₄⟩
  · obtain ⟨φ⟩ := htenth
    obtain ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, -, -, htop,
        hσ₁x₁, -, -, -, hσ₁x₂, hσ₂x₂, -, -,
        hσ₁x₃, hσ₂x₃, hσ₃x₃, -, hσ₁x₄, hσ₂x₄, hσ₄x₄,
        hwp₁, hwp₂, hwp₃, hwp₄⟩ :=
      theorem_3_3_forward hdeg φ
    exact Or.inr ⟨φ, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄,
      hσ₁x₁, hσ₂x₂, hσ₁x₂, hσ₃x₃, hσ₂x₃, hσ₁x₃, hσ₄x₄, hσ₂x₄, hσ₁x₄⟩

/-- Converse direction for the nine `IsTable1Param` families: in odd prime characteristic $p$, any
degree-$p^4$ Artin–Schreier tower $K_4 = K_0(x_1, x_2, x_3, x_4)$ satisfying the four equations for
a tuple in `IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃` is a non-abelian Galois extension with Galois
group isomorphic to `DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃`. -/
theorem theorem_1_1_converse_table1 {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4)
    {α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (htab : IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃)
    {x₁ x₂ x₃ x₄ : K₄} {β₁ β₂ β₃ β₄ : K₀}
    (htop : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤)
    (hwp₁ : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁)
    (hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂)
    (hwp₃ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₃ ^ p - x₃ =
        (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃)
    (hwp₄ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₄ ^ p - x₄ =
        (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
          (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
          (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
          (ZMod.cast b₃ : K₄) *
            ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
              algebraMap K₀ K₄ β₃ * x₁) +
          algebraMap K₀ K₄ β₄) :
    IsGalois K₀ K₄ ∧ ¬ IsMulCommutative Gal(K₄/K₀) ∧
      Nonempty (Gal(K₄/K₀) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) := by
  obtain ⟨hgal, ⟨φ⟩⟩ :=
    theorem_3_1_converse hp hdeg htab.mul_eq_zero htop hwp₁ hwp₂ hwp₃ hwp₄
  exact ⟨hgal, not_isMulCommutative_of_mulEquiv φ (htab.not_isMulCommutative hp), ⟨φ⟩⟩

/-- Converse direction for the tenth group $H$: in prime characteristic $p$, any degree-$p^4$
Artin–Schreier tower $K_4 = K_0(x_1, x_2, x_3, x_4)$ defined by $D_1$ and $D_2$ is a non-abelian
Galois extension with Galois group isomorphic to both `TenthP4Group p` and
`TenthP4GroupFourGen p`. -/
theorem theorem_1_1_converse_tenth {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] [CharP K₀ p]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4)
    {x₁ x₂ x₃ x₄ : K₄} {β₁ β₂ β₃ β₄ : K₀}
    (htop : IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤)
    (hwp₁ : x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁)
    (hwp₂ : x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂)
    (hwp₃ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃)
    (hwp₄ :
      have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
      x₄ ^ p - x₄ =
        algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄) :
    IsGalois K₀ K₄ ∧ ¬ IsMulCommutative Gal(K₄/K₀) ∧
      Nonempty (Gal(K₄/K₀) ≃* TenthP4Group p) ∧
      Nonempty (Gal(K₄/K₀) ≃* TenthP4GroupFourGen p) := by
  obtain ⟨hgal, ⟨φ⟩⟩ := theorem_3_3_converse hdeg htop hwp₁ hwp₂ hwp₃ hwp₄
  exact ⟨hgal, not_isMulCommutative_of_mulEquiv φ (TenthP4Group.not_isMulCommutative p),
    ⟨φ⟩, ⟨φ.trans (tenthP4GroupEquivFourGen p)⟩⟩

/-! ### 3. Two-Way Equivalence for Non-Abelian Degree-$p^4$ Extensions -/

/-- Full two-way Artin–Schreier classification of non-abelian Galois extensions of degree $p^4$ in
odd prime characteristic $p$, parameterized by any fixed quadratic non-residue
$\alpha \in \mathrm{ZMod}\, p$. -/
theorem theorem_1_1_iff {K₀ K₄ : Type*} [Field K₀] [Field K₄] [Algebra K₀ K₄]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p]
    (hdeg : Module.finrank K₀ K₄ = p ^ 4) {α : ZMod p} (hα : ¬ IsSquare α) :
    have : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
    (IsGalois K₀ K₄ ∧ ¬ IsMulCommutative Gal(K₄/K₀)) ↔
      ((∃ (a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
          IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃ ∧
          IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
          x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧
          x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
          x₃ ^ p - x₃ =
            (ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
              (ZMod.cast a₁ : K₄) * wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
          x₄ ^ p - x₄ =
            (ZMod.cast b₀ : K₄) * algebraMap K₀ K₄ β₂ * x₁ +
              (ZMod.cast b₁ : K₄) * wittD₁Eval p x₁ +
              (ZMod.cast b₂ : K₄) * wittD₁Eval p x₂ +
              (ZMod.cast b₃ : K₄) *
                ((ZMod.cast a₀ : K₄) * algebraMap K₀ K₄ β₂ * binomTwoEval p x₁ +
                  algebraMap K₀ K₄ β₃ * x₁) +
              algebraMap K₀ K₄ β₄) ∨
        (∃ (x₁ x₂ x₃ x₄ : K₄) (β₁ β₂ β₃ β₄ : K₀),
          IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set K₄) = ⊤ ∧
          x₁ ^ p - x₁ = algebraMap K₀ K₄ β₁ ∧
          x₂ ^ p - x₂ = algebraMap K₀ K₄ β₂ ∧
          x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ K₄ β₃ ∧
          x₄ ^ p - x₄ =
            algebraMap K₀ K₄ β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ K₄ β₄)) := by
  let _ : CharP K₄ p := charP_of_injective_algebraMap (algebraMap K₀ K₄).injective p
  refine ⟨?_, ?_⟩
  · rintro ⟨hgal, hnc⟩
    rcases theorem_1_1_forward hp hdeg hα hnc with
      ⟨a₀, a₁, b₀, b₁, b₂, b₃, -, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄,
        htab, htop, hwp₁, hwp₂, hwp₃, hwp₄, -⟩ |
      ⟨-, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄, -⟩
    · exact Or.inl ⟨a₀, a₁, b₀, b₁, b₂, b₃, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄,
        htab, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩
    · exact Or.inr ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩
  · rintro (⟨a₀, a₁, b₀, b₁, b₂, b₃, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄,
        htab, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩ |
      ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩)
    · obtain ⟨hgal, hnc, -⟩ :=
        theorem_1_1_converse_table1 hp hdeg htab htop hwp₁ hwp₂ hwp₃ hwp₄
      exact ⟨hgal, hnc⟩
    · obtain ⟨hgal, hnc, -⟩ :=
        theorem_1_1_converse_tenth hdeg htop hwp₁ hwp₂ hwp₃ hwp₄
      exact ⟨hgal, hnc⟩

/-- Parameter-free Artin–Schreier characterization of non-abelian Galois extensions of degree $p^4$
in odd prime characteristic $p$, existentially quantifying the quadratic non-residue
$\alpha \in \mathrm{ZMod}\, p$. -/
theorem nonAbelian_degree_p_pow_four_iff {K₀ L : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) [CharP K₀ p]
    (hdeg : Module.finrank K₀ L = p ^ 4) :
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
    (IsGalois K₀ L ∧ ¬ IsMulCommutative Gal(L/K₀)) ↔
      ((∃ (α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p) (x₁ x₂ x₃ x₄ : L) (β₁ β₂ β₃ β₄ : K₀),
          ¬ IsSquare α ∧ IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃ ∧
          IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set L) = ⊤ ∧
          x₁ ^ p - x₁ = algebraMap K₀ L β₁ ∧ x₂ ^ p - x₂ = algebraMap K₀ L β₂ ∧
          x₃ ^ p - x₃ =
            (ZMod.cast a₀ : L) * algebraMap K₀ L β₂ * x₁ +
              (ZMod.cast a₁ : L) * wittD₁Eval p x₁ + algebraMap K₀ L β₃ ∧
          x₄ ^ p - x₄ = (ZMod.cast b₀ : L) * algebraMap K₀ L β₂ * x₁ +
            (ZMod.cast b₁ : L) * wittD₁Eval p x₁ + (ZMod.cast b₂ : L) * wittD₁Eval p x₂ +
            (ZMod.cast b₃ : L) *
              ((ZMod.cast a₀ : L) * algebraMap K₀ L β₂ * binomTwoEval p x₁ +
                algebraMap K₀ L β₃ * x₁) + algebraMap K₀ L β₄) ∨
        (∃ (x₁ x₂ x₃ x₄ : L) (β₁ β₂ β₃ β₄ : K₀),
          IntermediateField.adjoin K₀ ({x₁, x₂, x₃, x₄} : Set L) = ⊤ ∧
          x₁ ^ p - x₁ = algebraMap K₀ L β₁ ∧ x₂ ^ p - x₂ = algebraMap K₀ L β₂ ∧
          x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap K₀ L β₃ ∧
          x₄ ^ p - x₄ = algebraMap K₀ L β₂ * x₁ + wittD₂Eval p x₁ x₃ + algebraMap K₀ L β₄)) := by
  let _ : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  obtain ⟨α₀, hα₀⟩ := exists_not_isSquare_zmod hp
  refine ⟨?_, ?_⟩
  · intro h
    rcases (theorem_1_1_iff hp hdeg hα₀).mp h with
      ⟨a₀, a₁, b₀, b₁, b₂, b₃, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄,
        htab, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩ | hH
    · exact Or.inl ⟨α₀, a₀, a₁, b₀, b₁, b₂, b₃, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄,
        hα₀, htab, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩
    · exact Or.inr hH
  · rintro (⟨α, a₀, a₁, b₀, b₁, b₂, b₃, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄,
        hα, htab, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩ | hH)
    · exact (theorem_1_1_iff hp hdeg hα).mpr
        (Or.inl ⟨a₀, a₁, b₀, b₁, b₂, b₃, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄,
          htab, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩)
    · exact (theorem_1_1_iff hp hdeg hα₀).mpr (Or.inr hH)

/-! ### 4. Concrete Realizations Over $\mathbb{F}_p(X)$ (`RatFunc (ZMod p)`) -/

/-- Every group `DegreeP3Group p a₀ a₁` ($p$ prime, $a_0, a_1 \in \mathrm{ZMod}\, p$) is realized
over $\mathbb{F}_p(X)$ inside $\overline{\mathbb{F}_p(X)}$ by an explicit degree-$p^3$
Artin–Schreier tower satisfying all three Artin–Schreier equations. -/
theorem exists_ratFunc_realization_degreeP3Group (p : ℕ) [Fact p.Prime] (a₀ a₁ : ZMod p) :
    ∃ (L : IntermediateField (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
      (x₁ x₂ x₃ : L) (β₁ β₂ β₃ : RatFunc (ZMod p)),
      IsGalois (RatFunc (ZMod p)) L ∧
      Module.finrank (RatFunc (ZMod p)) L = p ^ 3 ∧
      Nonempty (Gal(L/(RatFunc (ZMod p))) ≃* DegreeP3Group p a₀ a₁) ∧
      IntermediateField.adjoin (RatFunc (ZMod p)) ({x₁, x₂, x₃} : Set L) = ⊤ ∧
      x₁ ^ p - x₁ = algebraMap (RatFunc (ZMod p)) L β₁ ∧
      x₂ ^ p - x₂ = algebraMap (RatFunc (ZMod p)) L β₂ ∧
      (have : CharP L p := charP_of_injective_algebraMap
        (algebraMap (RatFunc (ZMod p)) L).injective p
       x₃ ^ p - x₃ =
        (ZMod.cast a₀ : L) * algebraMap (RatFunc (ZMod p)) L β₂ * x₁ +
          (ZMod.cast a₁ : L) * wittD₁Eval p x₁ + algebraMap (RatFunc (ZMod p)) L β₃) := by
  have hcard : Nat.card (DegreeP3Group p a₀ a₁) = p ^ 3 := DegreeP3Group.natCard p a₀ a₁
  have hfin : Finite (DegreeP3Group p a₀ a₁) :=
    Nat.finite_of_card_ne_zero (hcard ▸ (pow_pos (Fact.out : p.Prime).pos 3).ne')
  have hG : IsPGroup p (DegreeP3Group p a₀ a₁) := IsPGroup.of_card hcard
  obtain ⟨_, _, L, _, _, _, hfd_L, hgal_L, _, φ, -⟩ :=
    hG.exists_galois_ratFunc (F := ZMod p) (Ω := AlgebraicClosure (RatFunc (ZMod p)))
  have hdeg_L : Module.finrank (RatFunc (ZMod p)) L = p ^ 3 := by
    rw [← IsGalois.card_aut_eq_finrank (RatFunc (ZMod p)) L, Nat.card_congr φ.toEquiv, hcard]
  let _ : CharP L p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) L).injective p
  obtain ⟨x₁, x₂, x₃, β₁, β₂, β₃, htop, hwp₁, hwp₂, hwp₃⟩ :=
    (proposition_2_2_iff hdeg_L a₀ a₁).mp ⟨hgal_L, ⟨φ⟩⟩
  exact ⟨L, x₁, x₂, x₃, β₁, β₂, β₃, hgal_L, hdeg_L, ⟨φ⟩, htop, hwp₁, hwp₂, hwp₃⟩

/-- For every odd prime $p$ and every parameter tuple satisfying
`IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃`, there exists a concrete non-abelian Galois extension
$L / \mathbb{F}_p(X)$ of degree $p^4$ inside $\overline{\mathbb{F}_p(X)}$ with
$\mathrm{Gal}(L / \mathbb{F}_p(X)) \simeq_* G_{\vec{a},\vec{b}}$ generated by an explicit
four-step Artin–Schreier tower. -/
theorem exists_ratFunc_realization_table1 {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {α a₀ a₁ b₀ b₁ b₂ b₃ : ZMod p} (htab : IsTable1Param p α a₀ a₁ b₀ b₁ b₂ b₃) :
    ∃ (L : IntermediateField (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
      (x₁ x₂ x₃ x₄ : L) (β₁ β₂ β₃ β₄ : RatFunc (ZMod p)),
      IsGalois (RatFunc (ZMod p)) L ∧
      Module.finrank (RatFunc (ZMod p)) L = p ^ 4 ∧
      ¬ IsMulCommutative Gal(L/(RatFunc (ZMod p))) ∧
      Nonempty (Gal(L/(RatFunc (ZMod p))) ≃* DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) ∧
      IntermediateField.adjoin (RatFunc (ZMod p)) ({x₁, x₂, x₃, x₄} : Set L) = ⊤ ∧
      x₁ ^ p - x₁ = algebraMap (RatFunc (ZMod p)) L β₁ ∧
      x₂ ^ p - x₂ = algebraMap (RatFunc (ZMod p)) L β₂ ∧
      (have : CharP L p := charP_of_injective_algebraMap
        (algebraMap (RatFunc (ZMod p)) L).injective p
       x₃ ^ p - x₃ =
        (ZMod.cast a₀ : L) * algebraMap (RatFunc (ZMod p)) L β₂ * x₁ +
          (ZMod.cast a₁ : L) * wittD₁Eval p x₁ + algebraMap (RatFunc (ZMod p)) L β₃ ∧
       x₄ ^ p - x₄ =
        (ZMod.cast b₀ : L) * algebraMap (RatFunc (ZMod p)) L β₂ * x₁ +
          (ZMod.cast b₁ : L) * wittD₁Eval p x₁ +
          (ZMod.cast b₂ : L) * wittD₁Eval p x₂ +
          (ZMod.cast b₃ : L) *
            ((ZMod.cast a₀ : L) * algebraMap (RatFunc (ZMod p)) L β₂ * binomTwoEval p x₁ +
              algebraMap (RatFunc (ZMod p)) L β₃ * x₁) +
          algebraMap (RatFunc (ZMod p)) L β₄) := by
  have hG : IsPGroup p (DegreeP4Group p a₀ a₁ b₀ b₁ b₂ b₃) :=
    DegreeP4Group.isPGroup hp a₀ a₁ b₀ b₁ b₂ b₃
  obtain ⟨_, _, L, _, _, _, hfd_L, hgal_L, _, φ, -⟩ :=
    hG.exists_galois_ratFunc (F := ZMod p) (Ω := AlgebraicClosure (RatFunc (ZMod p)))
  have hdeg_L : Module.finrank (RatFunc (ZMod p)) L = p ^ 4 := by
    rw [← IsGalois.card_aut_eq_finrank (RatFunc (ZMod p)) L, Nat.card_congr φ.toEquiv,
      htab.natCard_degreeP4Group hp]
  have hnc_L : ¬ IsMulCommutative Gal(L/(RatFunc (ZMod p))) :=
    not_isMulCommutative_of_mulEquiv φ (htab.not_isMulCommutative hp)
  let _ : CharP L p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) L).injective p
  obtain ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩ :=
    (theorem_3_1_table1_iff hp hdeg_L htab).mp ⟨hgal_L, ⟨φ⟩⟩
  exact ⟨L, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, hgal_L, hdeg_L, hnc_L, ⟨φ⟩,
    htop, hwp₁, hwp₂, ⟨hwp₃, hwp₄⟩⟩

/-- For every prime $p$, there exists a concrete non-abelian Galois extension
$L / \mathbb{F}_p(X)$ of degree $p^4$ inside $\overline{\mathbb{F}_p(X)}$ with
$\mathrm{Gal}(L / \mathbb{F}_p(X)) \simeq_* H$ (`TenthP4Group p` and `TenthP4GroupFourGen p`)
generated by an explicit four-step Artin–Schreier tower defined by $D_1$ and $D_2$. -/
theorem exists_ratFunc_realization_tenthP4Group (p : ℕ) [Fact p.Prime] :
    ∃ (L : IntermediateField (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
      (x₁ x₂ x₃ x₄ : L) (β₁ β₂ β₃ β₄ : RatFunc (ZMod p)),
      IsGalois (RatFunc (ZMod p)) L ∧
      Module.finrank (RatFunc (ZMod p)) L = p ^ 4 ∧
      ¬ IsMulCommutative Gal(L/(RatFunc (ZMod p))) ∧
      Nonempty (Gal(L/(RatFunc (ZMod p))) ≃* TenthP4Group p) ∧
      Nonempty (Gal(L/(RatFunc (ZMod p))) ≃* TenthP4GroupFourGen p) ∧
      IntermediateField.adjoin (RatFunc (ZMod p)) ({x₁, x₂, x₃, x₄} : Set L) = ⊤ ∧
      x₁ ^ p - x₁ = algebraMap (RatFunc (ZMod p)) L β₁ ∧
      x₂ ^ p - x₂ = algebraMap (RatFunc (ZMod p)) L β₂ ∧
      (have : CharP L p := charP_of_injective_algebraMap
        (algebraMap (RatFunc (ZMod p)) L).injective p
       x₃ ^ p - x₃ = wittD₁Eval p x₁ + algebraMap (RatFunc (ZMod p)) L β₃ ∧
       x₄ ^ p - x₄ =
        algebraMap (RatFunc (ZMod p)) L β₂ * x₁ + wittD₂Eval p x₁ x₃ +
          algebraMap (RatFunc (ZMod p)) L β₄) := by
  have hG : IsPGroup p (TenthP4Group p) := TenthP4Group.isPGroup p
  obtain ⟨_, _, L, _, _, _, hfd_L, hgal_L, _, φ, -⟩ :=
    hG.exists_galois_ratFunc (F := ZMod p) (Ω := AlgebraicClosure (RatFunc (ZMod p)))
  have hdeg_L : Module.finrank (RatFunc (ZMod p)) L = p ^ 4 := by
    rw [← IsGalois.card_aut_eq_finrank (RatFunc (ZMod p)) L, Nat.card_congr φ.toEquiv,
      TenthP4Group.natCard p]
  have hnc_L : ¬ IsMulCommutative Gal(L/(RatFunc (ZMod p))) :=
    not_isMulCommutative_of_mulEquiv φ (TenthP4Group.not_isMulCommutative p)
  let _ : CharP L p :=
    charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) L).injective p
  obtain ⟨x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, htop, hwp₁, hwp₂, hwp₃, hwp₄⟩ :=
    (theorem_3_3_iff hdeg_L).mp ⟨hgal_L, ⟨φ⟩⟩
  exact ⟨L, x₁, x₂, x₃, x₄, β₁, β₂, β₃, β₄, hgal_L, hdeg_L, hnc_L, ⟨φ⟩,
    ⟨φ.trans (tenthP4GroupEquivFourGen p)⟩, htop, hwp₁, hwp₂, ⟨hwp₃, hwp₄⟩⟩

end Papers.arxiv_2403_02442
