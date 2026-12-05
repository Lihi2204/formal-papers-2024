module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Cartesian products of two
   $CR$ sets", arXiv:2402.09053, https://arxiv.org/abs/2402.09053v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CentralSet.OrderedProduct
public import PaperLib.Combinatorics.CentralSet.PiecewiseSyndetic
public import PaperLib.Combinatorics.IPSet.FinsetUnion
public import PaperLib.Combinatorics.Ramsey.CombinatoriallyRich

/-!
# Core Definitions for Cartesian Products of Two $CR$ Sets

This module formalizes the foundational definitions and specification lemmas for Sayan Goswami's
article *"Cartesian products of two $CR$ sets"* (`arXiv:2402.09053`), built on canonical shared
carriers (`Semigroup.NonemptyFinset`, `Semigroup.IncreasingTuple`, `Set.IsCRSet`, and
`Set.IsAddPiecewiseSyndeticSet`):

- Piecewise syndetic subsets of $\mathbb{N}_+$ (`IsPiecewiseSyndetic`) and the $CR$-set witness
  radius `crRadius` / `crRadius_spec` on `Set.IsCRSet`.
- Infinite and $r$-bounded ordered finite union families `finiteUnionsSeq` and `finiteUnionsFin`,
  and the families `IsIPSet`, `IsIPrSet`, `IsIPStar`, and `IsIPrStar` on
  `Semigroup.NonemptyFinset ℕ+`.
- The combinatorial word set `thetaSet` ($\Theta(A, F)$).

## Main declarations

- `IsPiecewiseSyndetic`, `isPiecewiseSyndetic_def`, `isPiecewiseSyndetic_iff`: piecewise syndetic
  subsets of $\mathbb{N}_+$.
- `crRadius`, `crRadius_spec`: witness bound $r = r(A, k)$ for combinatorially rich sets.
- `finiteUnionsSeq`, `finiteUnionsSeq_def`, `mem_finiteUnionsSeq_iff`, `IsIPSet`, `isIPSet_def`,
  `isIPSet_iff`: infinite ordered finite unions and $\mathrm{IP}$-sets in
  $\mathcal{P}_f(\mathbb{N}_+)$.
- `finiteUnionsFin`, `finiteUnionsFin_def`, `mem_finiteUnionsFin_iff`, `IsIPrSet`, `isIPrSet_def`,
  `isIPrSet_iff`: $r$-bounded ordered finite unions and $\mathrm{IP}_r$-sets in
  $\mathcal{P}_f(\mathbb{N}_+)$.
- `IsIPStar`, `isIPStar_def`, `isIPStar_iff`, `IsIPrStar`, `isIPrStar_def`, `isIPrStar_iff`:
  $\mathrm{IP}^*$- and $\mathrm{IP}_r^*$-sets in $\mathcal{P}_f(\mathbb{N}_+)$.
- `thetaSet`, `thetaSet_def`, `mem_thetaSet_iff`: the combinatorial word family $\Theta(A, F)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.09053`):
- Section 1: `IsPiecewiseSyndetic`, `crRadius`, `crRadius_spec`.
- Section 2: `finiteUnionsSeq`, `IsIPSet`, `finiteUnionsFin`, `IsIPrSet`, `IsIPStar`, `IsIPrStar`,
  `thetaSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2402_09053

/-! ### 1. Piecewise syndeticity and $CR$-set witness radii -/

/-- A subset $A \subseteq \mathbb{N}_+$ is piecewise syndetic if there exists a finite set
$F \subseteq \mathbb{N}_+$ such that for every finite set $G \subseteq \mathbb{N}_+$ there exists
$y \in \mathbb{N}_+$ with $G + y \subseteq \bigcup_{t \in F} (-t + A)$. -/
@[expose] def IsPiecewiseSyndetic (A : Set ℕ+) : Prop :=
  ∃ F : Finset ℕ+, ∀ G : Finset ℕ+, ∃ y : ℕ+, ∀ g ∈ G, ∃ t ∈ F, t + (g + y) ∈ A

/-- Definitional unfolding of `IsPiecewiseSyndetic`. -/
theorem isPiecewiseSyndetic_def (A : Set ℕ+) :
    IsPiecewiseSyndetic A =
      (∃ F : Finset ℕ+, ∀ G : Finset ℕ+, ∃ y : ℕ+, ∀ g ∈ G, ∃ t ∈ F, t + (g + y) ∈ A) := rfl

/-- Equivalence characterization of `IsPiecewiseSyndetic`. -/
@[simp, grind =] theorem isPiecewiseSyndetic_iff {A : Set ℕ+} :
    IsPiecewiseSyndetic A ↔
      ∃ F : Finset ℕ+, ∀ G : Finset ℕ+, ∃ y : ℕ+, ∀ g ∈ G, ∃ t ∈ F, t + (g + y) ∈ A := Iff.rfl

/-- For a combinatorially rich subset $A \subseteq S$ of a semigroup $S$ and $k \in \mathbb{N}_+$,
a witness bound $r = r(A, k) \in \mathbb{N}_+$ for $k$-$CR$-set membership. -/
noncomputable def crRadius {S : Type*} [Semigroup S] {A : Set S} (hA : A.IsCRSet)
    (k : ℕ+) : ℕ+ :=
  (hA k).choose

/-- Specification of `crRadius hA k`: every nonempty finite family
$F \in \mathcal{P}_f(\mathbb{N}_+ \to S)$ of cardinality at most $k$ admits a combinatorial word
in $A$ with indices bounded by `crRadius hA k`. -/
theorem crRadius_spec {S : Type*} [Semigroup S] {A : Set S} (hA : A.IsCRSet) (k : ℕ+) :
    ∀ F : Semigroup.NonemptyFinset (ℕ+ → S), F.card ≤ k →
      ∃ (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (t : Semigroup.IncreasingTuple m),
        (∀ i, t i ≤ crRadius hA k) ∧
          ∀ f ∈ (F : Finset (ℕ+ → S)), Semigroup.combWord m a t f ∈ A := by
  intro F hk
  obtain ⟨m, a, t, ht_mono, ht_le, hmem⟩ := (hA k).choose_spec F.1 F.2 hk
  exact ⟨m, a, ⟨t, ht_mono⟩, ht_le, hmem⟩

/-! ### 2. Ordered finite unions and $\mathrm{IP}_r$, $\mathrm{IP}_r^*$ families -/

/-- The collection $FU(\langle H_n \rangle_n)$ of nonempty finite unions of an infinite sequence
$H : \mathbb{N}_+ \to \mathcal{P}_f(\mathbb{N}_+)$. -/
@[expose] def finiteUnionsSeq (H : ℕ+ → Semigroup.NonemptyFinset ℕ+) :
    Set (Semigroup.NonemptyFinset ℕ+) :=
  {L : Semigroup.NonemptyFinset ℕ+ |
    ∃ K : Semigroup.NonemptyFinset ℕ+, ∀ x : ℕ+, x ∈ L ↔ ∃ n ∈ K, x ∈ H n}

/-- Definitional unfolding of `finiteUnionsSeq`. -/
theorem finiteUnionsSeq_def (H : ℕ+ → Semigroup.NonemptyFinset ℕ+) :
    finiteUnionsSeq H =
      {L : Semigroup.NonemptyFinset ℕ+ |
        ∃ K : Semigroup.NonemptyFinset ℕ+, ∀ x : ℕ+, x ∈ L ↔ ∃ n ∈ K, x ∈ H n} := rfl

/-- Membership characterization for `finiteUnionsSeq`. -/
@[simp, grind =] theorem mem_finiteUnionsSeq_iff
    {H : ℕ+ → Semigroup.NonemptyFinset ℕ+} {L : Semigroup.NonemptyFinset ℕ+} :
    L ∈ finiteUnionsSeq H ↔
      ∃ K : Semigroup.NonemptyFinset ℕ+, ∀ x : ℕ+, x ∈ L ↔ ∃ n ∈ K, x ∈ H n := Iff.rfl

/-- A subset $A \subseteq \mathcal{P}_f(\mathbb{N}_+)$ is an $\mathrm{IP}$-set if
$A = FU(\langle H_n \rangle_n)$ for some sequence
$H : \mathbb{N}_+ \to \mathcal{P}_f(\mathbb{N}_+)$ satisfying $\max H_n < \min H_{n+1}$ for all
$n \in \mathbb{N}_+$. -/
@[expose] def IsIPSet (A : Set (Semigroup.NonemptyFinset ℕ+)) : Prop :=
  ∃ H : ℕ+ → Semigroup.NonemptyFinset ℕ+,
    (∀ n : ℕ+, (H n).max' < (H (n + 1)).min') ∧
    A = finiteUnionsSeq H

/-- Definitional unfolding of `IsIPSet`. -/
theorem isIPSet_def (A : Set (Semigroup.NonemptyFinset ℕ+)) :
    IsIPSet A =
      (∃ H : ℕ+ → Semigroup.NonemptyFinset ℕ+,
        (∀ n : ℕ+, (H n).max' < (H (n + 1)).min') ∧
        A = finiteUnionsSeq H) := rfl

/-- Equivalence characterization of `IsIPSet`. -/
@[simp, grind =] theorem isIPSet_iff {A : Set (Semigroup.NonemptyFinset ℕ+)} :
    IsIPSet A ↔
      ∃ H : ℕ+ → Semigroup.NonemptyFinset ℕ+,
        (∀ n : ℕ+, (H n).max' < (H (n + 1)).min') ∧
        A = finiteUnionsSeq H := Iff.rfl

/-- The collection $FU(\langle H_n \rangle_{n=1}^r)$ of nonempty finite unions of an $r$-tuple
$H : \mathrm{Fin}\, r \to \mathcal{P}_f(\mathbb{N}_+)$. -/
@[expose] def finiteUnionsFin {r : ℕ+} (H : Fin r → Semigroup.NonemptyFinset ℕ+) :
    Set (Semigroup.NonemptyFinset ℕ+) :=
  {L : Semigroup.NonemptyFinset ℕ+ |
    ∃ K : Semigroup.NonemptyFinset (Fin r), ∀ x : ℕ+, x ∈ L ↔ ∃ i ∈ K, x ∈ H i}

/-- Definitional unfolding of `finiteUnionsFin`. -/
theorem finiteUnionsFin_def {r : ℕ+} (H : Fin r → Semigroup.NonemptyFinset ℕ+) :
    finiteUnionsFin H =
      {L : Semigroup.NonemptyFinset ℕ+ |
        ∃ K : Semigroup.NonemptyFinset (Fin r), ∀ x : ℕ+, x ∈ L ↔ ∃ i ∈ K, x ∈ H i} := rfl

/-- Membership characterization for `finiteUnionsFin`. -/
@[simp, grind =] theorem mem_finiteUnionsFin_iff {r : ℕ+}
    {H : Fin r → Semigroup.NonemptyFinset ℕ+} {L : Semigroup.NonemptyFinset ℕ+} :
    L ∈ finiteUnionsFin H ↔
      ∃ K : Semigroup.NonemptyFinset (Fin r), ∀ x : ℕ+, x ∈ L ↔ ∃ i ∈ K, x ∈ H i := Iff.rfl

/-- For $r \in \mathbb{N}_+$, a subset $B \subseteq \mathcal{P}_f(\mathbb{N}_+)$ is an
$\mathrm{IP}_r$-set if $B = FU(\langle H_n \rangle_{n=1}^r)$ for some $r$-tuple
$H : \mathrm{Fin}\, r \to \mathcal{P}_f(\mathbb{N}_+)$ satisfying $\max H_i < \min H_{i+1}$ for
all $i + 1 < r$. -/
@[expose] def IsIPrSet (r : ℕ+) (B : Set (Semigroup.NonemptyFinset ℕ+)) : Prop :=
  ∃ H : Fin r → Semigroup.NonemptyFinset ℕ+,
    (∀ i : Fin r, ∀ hi : i.1 + 1 < r, (H i).max' < (H ⟨i.1 + 1, hi⟩).min') ∧
    B = finiteUnionsFin H

/-- Definitional unfolding of `IsIPrSet`. -/
theorem isIPrSet_def (r : ℕ+) (B : Set (Semigroup.NonemptyFinset ℕ+)) :
    IsIPrSet r B =
      (∃ H : Fin r → Semigroup.NonemptyFinset ℕ+,
        (∀ i : Fin r, ∀ hi : i.1 + 1 < r, (H i).max' < (H ⟨i.1 + 1, hi⟩).min') ∧
        B = finiteUnionsFin H) := rfl

/-- Equivalence characterization of `IsIPrSet`. -/
@[simp, grind =] theorem isIPrSet_iff {r : ℕ+} {B : Set (Semigroup.NonemptyFinset ℕ+)} :
    IsIPrSet r B ↔
      ∃ H : Fin r → Semigroup.NonemptyFinset ℕ+,
        (∀ i : Fin r, ∀ hi : i.1 + 1 < r, (H i).max' < (H ⟨i.1 + 1, hi⟩).min') ∧
        B = finiteUnionsFin H := Iff.rfl

/-- A subset $A \subseteq \mathcal{P}_f(\mathbb{N}_+)$ is an $\mathrm{IP}^*$-set if it intersects
every $\mathrm{IP}$-set $B \subseteq \mathcal{P}_f(\mathbb{N}_+)$. -/
@[expose] def IsIPStar (A : Set (Semigroup.NonemptyFinset ℕ+)) : Prop :=
  ∀ ⦃B : Set (Semigroup.NonemptyFinset ℕ+)⦄, IsIPSet B → (A ∩ B).Nonempty

/-- Definitional unfolding of `IsIPStar`. -/
theorem isIPStar_def (A : Set (Semigroup.NonemptyFinset ℕ+)) :
    IsIPStar A =
      (∀ ⦃B : Set (Semigroup.NonemptyFinset ℕ+)⦄, IsIPSet B → (A ∩ B).Nonempty) := rfl

/-- Equivalence characterization of `IsIPStar`. -/
@[simp, grind =] theorem isIPStar_iff {A : Set (Semigroup.NonemptyFinset ℕ+)} :
    IsIPStar A ↔
      ∀ ⦃B : Set (Semigroup.NonemptyFinset ℕ+)⦄, IsIPSet B → (A ∩ B).Nonempty := Iff.rfl

/-- For $r \in \mathbb{N}_+$, a subset $A \subseteq \mathcal{P}_f(\mathbb{N}_+)$ is an
$\mathrm{IP}_r^*$-set if it intersects every $\mathrm{IP}_r$-set
$B \subseteq \mathcal{P}_f(\mathbb{N}_+)$. -/
@[expose] def IsIPrStar (r : ℕ+) (A : Set (Semigroup.NonemptyFinset ℕ+)) : Prop :=
  ∀ ⦃B : Set (Semigroup.NonemptyFinset ℕ+)⦄, IsIPrSet r B → (A ∩ B).Nonempty

/-- Definitional unfolding of `IsIPrStar`. -/
theorem isIPrStar_def (r : ℕ+) (A : Set (Semigroup.NonemptyFinset ℕ+)) :
    IsIPrStar r A =
      (∀ ⦃B : Set (Semigroup.NonemptyFinset ℕ+)⦄, IsIPrSet r B → (A ∩ B).Nonempty) := rfl

/-- Equivalence characterization of `IsIPrStar`. -/
@[simp, grind =] theorem isIPrStar_iff {r : ℕ+} {A : Set (Semigroup.NonemptyFinset ℕ+)} :
    IsIPrStar r A ↔
      ∀ ⦃B : Set (Semigroup.NonemptyFinset ℕ+)⦄, IsIPrSet r B → (A ∩ B).Nonempty := Iff.rfl

/-! ### 3. Combinatorial word set $\Theta(A, F)$ -/

/-- For a subset $A \subseteq S$ of a semigroup $S$ and a nonempty finite family
$F \in \mathcal{P}_f(\mathbb{N}_+ \to S)$, the set $\Theta(A, F)$ of all
$L = \{t_0 < t_1 < \dots < t_{m-1}\} \in \mathcal{P}_f(\mathbb{N}_+)$ admitting $a \in S^{m+1}$
with $a_0 f(t_0) a_1 \cdots a_{m-1} f(t_{m-1}) a_m \in A$ for every $f \in F$. -/
@[expose] def thetaSet {S : Type*} [Semigroup S] (A : Set S)
    (F : Semigroup.NonemptyFinset (ℕ+ → S)) : Set (Semigroup.NonemptyFinset ℕ+) :=
  {L : Semigroup.NonemptyFinset ℕ+ |
    ∃ a : Fin ((L.card : ℕ) + 1) → S,
      ∀ f ∈ (F : Finset (ℕ+ → S)), Semigroup.combWord L.card a L.toIncreasingTuple f ∈ A}

/-- Definitional unfolding of `thetaSet`. -/
theorem thetaSet_def {S : Type*} [Semigroup S] (A : Set S)
    (F : Semigroup.NonemptyFinset (ℕ+ → S)) :
    thetaSet A F = {L : Semigroup.NonemptyFinset ℕ+ |
      ∃ a : Fin ((L.card : ℕ) + 1) → S,
        ∀ f ∈ (F : Finset (ℕ+ → S)),
          Semigroup.combWord L.card a L.toIncreasingTuple f ∈ A} := rfl

/-- Membership characterization for `thetaSet`. -/
@[simp, grind =] theorem mem_thetaSet_iff {S : Type*} [Semigroup S] {A : Set S}
    {F : Semigroup.NonemptyFinset (ℕ+ → S)} {L : Semigroup.NonemptyFinset ℕ+} :
    L ∈ thetaSet A F ↔
      ∃ a : Fin ((L.card : ℕ) + 1) → S,
        ∀ f ∈ (F : Finset (ℕ+ → S)),
          Semigroup.combWord L.card a L.toIncreasingTuple f ∈ A := Iff.rfl

end Papers.arxiv_2402_09053
