module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfie Davies, Vishal Yadav, "Invertibility
   in the Misère Multiverse", arXiv:2410.06924v1, https://arxiv.org/abs/2410.06924, DOI:
   https://doi.org/10.37236/13504. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Game.MisereSimplest
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Shared Definitions, Quotients, and Subgroup Structure for `arXiv:2410.06924`

This module develops the shared algebraic and order-theoretic definitions for Alfie Davies and
Vishal Yadav, *"Invertibility in the Misère Multiverse"* (`arXiv:2410.06924`, *The Electronic
Journal of Combinatorics*, DOI `10.37236/13504`), formalized under standard Lean axioms:

1. **Pomonoid structure of $(\hat{\mathcal{U}}, \ge_{\mathcal{U}})$ (`HatQuot`, `thm_pomonoid`)**:
   the quotient commutative monoid and translation-invariant partial order on $\hat{\mathcal{U}}$
   modulo $\equiv_{\mathcal{U}}$.
2. **Game monoids, $\mathcal{A}$-invertibility, and conjugate $\mathcal{A}$-invertibility
   (`IsGameMonoid`, `IsMisereInverse`, `IsMisereInvertible`, `IsConjInvertible`)**:
   Definitions `def:invertible` and `def:conj-invertible`, together with `prop_zero_conjInvertible`
   (`prop:0-invertible`).
3. **Quotient monoid, unit group $\mathcal{A}^\times$, conjugate-invertible subgroup
   $\mathcal{A}^{\overline{\times}} \le \mathcal{A}^\times$, and the conjugate property
   (`MonoidQuot`, `conjInvSubgroup`, `prop_conj_subgroup`, `HasConjugateProperty`)**:
   Proposition `prop:conj-subgroup` and the conjugate property.
4. **Subpositions, reduced monoids/universes, and canonical game constructors
   (`IsSubposition`, `IsReducedSet`, `IsReducedUniverse`, `natGame`, `negNatGame`, `twoGame`,
   `leftEndTwo`)**: shared predicates and concrete games used across Sections 3–5.

## Main declarations

- `Papers.«arxiv-2410.06924».HatQuot`, `Papers.«arxiv-2410.06924».thm_pomonoid`: pomonoid
  structure on $(\hat{\mathcal{U}}, \ge_{\mathcal{U}})$.
- `Papers.«arxiv-2410.06924».IsGameMonoid`, `Papers.«arxiv-2410.06924».IsMisereInverse`,
  `Papers.«arxiv-2410.06924».IsMisereInvertible`, `Papers.«arxiv-2410.06924».IsConjInvertible`,
  `Papers.«arxiv-2410.06924».HasConjugateProperty`: invertibility and conjugate-invertibility API.
- `Papers.«arxiv-2410.06924».prop_zero_conjInvertible`,
  `Papers.«arxiv-2410.06924».conjInvSubgroup`, `Papers.«arxiv-2410.06924».prop_conj_subgroup`:
  conjugate invertibility of `0` and the subgroup $\mathcal{A}^{\overline{\times}} \le
  \mathcal{A}^\times$.
- `Papers.«arxiv-2410.06924».IsSubposition`, `Papers.«arxiv-2410.06924».IsReducedSet`,
  `Papers.«arxiv-2410.06924».IsReducedUniverse`: subpositions and reduced monoids/universes.

## Source correspondence

- `thm:pomonoid` (`paper.tex`, lines 441–467):
  `Papers.«arxiv-2410.06924».HatQuot`, `Papers.«arxiv-2410.06924».thm_pomonoid`.
- `def:invertible` (`paper.tex`, lines 478–484):
  `Papers.«arxiv-2410.06924».IsMisereInverse`, `Papers.«arxiv-2410.06924».IsMisereInvertible`,
  `Papers.«arxiv-2410.06924».invSet`.
- `def:conj-invertible` (`paper.tex`, lines 513–528):
  `Papers.«arxiv-2410.06924».IsConjInvertible`, `Papers.«arxiv-2410.06924».conjInvSet`.
- `prop:0-invertible` (`paper.tex`, lines 531–540):
  `Papers.«arxiv-2410.06924».prop_zero_conjInvertible`.
- `prop:conj-subgroup` (`paper.tex`, lines 550–567):
  `Papers.«arxiv-2410.06924».conjInvSubgroup`, `Papers.«arxiv-2410.06924».prop_conj_subgroup`.
- Unlabelled Definition (`paper.tex`, lines 577–581):
  `Papers.«arxiv-2410.06924».HasConjugateProperty`.
-/

public section

namespace Papers.arxiv_2410_06924

open SetTheory SetTheory.AugGame

/-! ### 1. Pomonoid Structure of $(\hat{\mathcal{U}}, \ge_{\mathcal{U}})$ -/

/-- Equivalence modulo a misère universe `U` restricted to $\hat{\mathcal{U}}$. -/
@[expose] def hatSetoid (U : MisereUniverse) : Setoid {G : AugGame // HasExpansion U G} where
  r x y := MisereEquiv U x.1 y.1
  iseqv :=
    { refl := fun x ↦ misereEquiv_refl U x.1
      symm := fun h ↦ misereEquiv_symm h
      trans := fun h₁ h₂ ↦ misereEquiv_trans h₁ h₂ }

@[simp] theorem hatSetoid_r_iff {U : MisereUniverse}
    {x y : {G : AugGame // HasExpansion U G}} :
    (hatSetoid U).r x y ↔ MisereEquiv U x.1 y.1 :=
  Iff.rfl

/-- Quotient carrier of $\hat{\mathcal{U}}$ modulo $\equiv_{\mathcal{U}}$. -/
@[expose] def HatQuot (U : MisereUniverse) : Type :=
  Quotient (hatSetoid U)

/-- Canonical quotient map $\hat{\mathcal{U}} \to \hat{\mathcal{U}} / {\equiv_{\mathcal{U}}}$. -/
@[expose] def toHatQuot {U : MisereUniverse} (G : AugGame) (hG : HasExpansion U G) :
    HatQuot U :=
  Quotient.mk (hatSetoid U) ⟨G, hG⟩

theorem toHatQuot_eq_iff {U : MisereUniverse} {G H : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) :
    toHatQuot G hG = toHatQuot H hH ↔ MisereEquiv U G H :=
  Quotient.eq

/-- Zero element of $\hat{\mathcal{U}} / {\equiv_{\mathcal{U}}}$. -/
noncomputable instance instZeroHatQuot (U : MisereUniverse) : Zero (HatQuot U) where
  zero := toHatQuot 0 (hasExpansion_zero U)

/-- Addition on $\hat{\mathcal{U}} / {\equiv_{\mathcal{U}}}$. -/
noncomputable instance instAddHatQuot (U : MisereUniverse) : Add (HatQuot U) where
  add := Quotient.lift₂
    (fun (x y : {G : AugGame // HasExpansion U G}) ↦ toHatQuot (x.1 + y.1) (x.2.add y.2))
    (fun x₁ y₁ x₂ y₂ (hx : MisereEquiv U x₁.1 x₂.1) (hy : MisereEquiv U y₁.1 y₂.1) ↦
      Quotient.sound <| by
        change MisereEquiv U (x₁.1 + y₁.1) (x₂.1 + y₂.1)
        have h1 : MisereEquiv U (x₁.1 + y₁.1) (x₂.1 + y₁.1) :=
          hasExpansion_add_congr x₁.2 x₂.2 y₁.2 hx
        have h2 : MisereEquiv U (y₁.1 + x₂.1) (y₂.1 + x₂.1) :=
          hasExpansion_add_congr y₁.2 y₂.2 x₂.2 hy
        rw [add_comm y₁.1 x₂.1, add_comm y₂.1 x₂.1] at h2
        exact misereEquiv_trans h1 h2)

@[simp] theorem toHatQuot_zero (U : MisereUniverse) :
    toHatQuot 0 (hasExpansion_zero U) = (0 : HatQuot U) :=
  rfl

@[simp] theorem toHatQuot_add {U : MisereUniverse} {G H : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) :
    toHatQuot (G + H) (hG.add hH) = toHatQuot G hG + toHatQuot H hH :=
  rfl

/-- Commutative additive monoid structure on $\hat{\mathcal{U}} / {\equiv_{\mathcal{U}}}$. -/
noncomputable instance instAddCommMonoidHatQuot (U : MisereUniverse) :
    AddCommMonoid (HatQuot U) where
  add_assoc a b c :=
    Quotient.inductionOn₃ a b c fun x y z ↦
      Quotient.sound (by
        change MisereEquiv U ((x.1 + y.1) + z.1) (x.1 + (y.1 + z.1))
        rw [add_assoc]
        exact misereEquiv_refl U _)
  zero_add a :=
    Quotient.inductionOn a fun x ↦
      Quotient.sound (by
        change MisereEquiv U (0 + x.1) x.1
        rw [zero_add]
        exact misereEquiv_refl U _)
  add_zero a :=
    Quotient.inductionOn a fun x ↦
      Quotient.sound (by
        change MisereEquiv U (x.1 + 0) x.1
        rw [add_zero]
        exact misereEquiv_refl U _)
  add_comm a b :=
    Quotient.inductionOn₂ a b fun x y ↦
      Quotient.sound (by
        change MisereEquiv U (x.1 + y.1) (y.1 + x.1)
        rw [add_comm]
        exact misereEquiv_refl U _)
  nsmul := nsmulRec

/-- Partial order on $\hat{\mathcal{U}} / {\equiv_{\mathcal{U}}}$ induced by $\le_{\mathcal{U}}$
(where $x \le y \iff y \ge_{\mathcal{U}} x$). -/
instance instPartialOrderHatQuot (U : MisereUniverse) : PartialOrder (HatQuot U) where
  le := Quotient.lift₂
    (fun (x y : {G : AugGame // HasExpansion U G}) ↦ MisereLE U y.1 x.1)
    (fun _ _ _ _ (hx : MisereEquiv U _ _) (hy : MisereEquiv U _ _) ↦ propext
      ⟨fun h ↦ misereLE_trans hy.2 (misereLE_trans h hx.1),
       fun h ↦ misereLE_trans hy.1 (misereLE_trans h hx.2)⟩)
  le_refl a := Quotient.inductionOn a fun x ↦ misereLE_refl U x.1
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ h₁ h₂ ↦ misereLE_trans h₂ h₁
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₂, h₁⟩

@[simp] theorem toHatQuot_le_iff {U : MisereUniverse} {G H : AugGame}
    (hG : HasExpansion U G) (hH : HasExpansion U H) :
    toHatQuot G hG ≤ toHatQuot H hH ↔ MisereLE U H G :=
  Iff.rfl

/-- **Pomonoid Theorem for $(\hat{\mathcal{U}}, \ge_{\mathcal{U}})$**: for every misère universe
`U`, $(\hat{\mathcal{U}}, +, 0, \ge_{\mathcal{U}})$ is a partially ordered commutative monoid:
$\hat{\mathcal{U}}$ contains `0`, is closed under `+`, and addition is monotone with respect to
`≥[U]` (hence inducing an `AddLeftMono` partial order on `HatQuot U`). -/
theorem thm_pomonoid (U : MisereUniverse) :
    HasExpansion U 0 ∧
    (∀ ⦃G H : AugGame⦄, HasExpansion U G → HasExpansion U H → HasExpansion U (G + H)) ∧
    (∀ ⦃G H J : AugGame⦄, HasExpansion U G → HasExpansion U H → HasExpansion U J →
      MisereLE U G H → MisereLE U (G + J) (H + J)) ∧
    AddLeftMono (HatQuot U) := by
  refine ⟨hasExpansion_zero U, fun _ _ hG hH ↦ hG.add hH,
    fun _ _ _ hG hH hJ hle ↦ hasExpansion_add_le_add hG hH hJ hle, ⟨?_⟩⟩
  intro c a b hab
  revert hab
  refine Quotient.inductionOn₃ a b c fun x y z (hle : MisereLE U y.1 x.1) ↦ ?_
  change MisereLE U (z.1 + y.1) (z.1 + x.1)
  rw [add_comm z.1 y.1, add_comm z.1 x.1]
  exact hasExpansion_add_le_add y.2 x.2 z.2 hle

/-! ### 2. Game Monoids, $\mathcal{A}$-Invertibility, and Conjugate $\mathcal{A}$-Invertibility -/

/-- A *monoid of games* (or misère game monoid) is a set `A ⊆ M` of plain games that is closed
under disjunctive sum `+` and possesses a modulo-`A` additive identity `e ∈ A` (`e ≡[A] 0`). This
encompasses both subsets containing `0` (such as misère universes and `S = {n : n ∈ ℤ}`) and
additive subsemigroups whose identity modulo `A` is a nontrivial form `e ≡[A] 0` (such as
`J = ⟨1̄, {· | 2}⟩` in Section 5, where `1̄ + {· | 2} ≡[J] 0`). -/
def IsGameMonoid (A : Set AugGame) : Prop :=
  (∀ ⦃G⦄, G ∈ A → G.IsPlain) ∧
  IsAdditiveSet A ∧
  ∃ e ∈ A, MisereEquiv A e 0

theorem isGameMonoid_def {A : Set AugGame} :
    IsGameMonoid A ↔
      (∀ ⦃G⦄, G ∈ A → G.IsPlain) ∧ IsAdditiveSet A ∧ ∃ e ∈ A, MisereEquiv A e 0 :=
  Iff.rfl

theorem IsGameMonoid.isPlain {A : Set AugGame} (hA : IsGameMonoid A) {G : AugGame}
    (hG : G ∈ A) : G.IsPlain :=
  hA.1 hG

theorem IsGameMonoid.additive {A : Set AugGame} (hA : IsGameMonoid A) : IsAdditiveSet A :=
  hA.2.1

theorem IsGameMonoid.exists_id {A : Set AugGame} (hA : IsGameMonoid A) :
    ∃ e ∈ A, MisereEquiv A e 0 :=
  hA.2.2

/-- Every misère universe is a monoid of games with identity `0`. -/
theorem MisereUniverse.isGameMonoid (U : MisereUniverse) : IsGameMonoid (U : Set AugGame) :=
  ⟨fun _ hG ↦ U.isPlain hG, U.additive, 0, U.zero_mem, misereEquiv_refl U 0⟩

/-- Any additive subset of plain games containing `0` is a monoid of games. -/
theorem isGameMonoid_of_zero_mem {A : Set AugGame}
    (hPlain : ∀ ⦃G⦄, G ∈ A → G.IsPlain) (h0 : (0 : AugGame) ∈ A) (hAdd : IsAdditiveSet A) :
    IsGameMonoid A :=
  ⟨hPlain, hAdd, 0, h0, misereEquiv_refl A 0⟩

/-- If `A` is closed under `+` and `G ≡[A] 0`, `H ≡[A] 0` with `H ∈ A`, then `G + H ≡[A] 0`. -/
theorem misereEquiv_zero_add {A : Set AugGame} (hAdd : IsAdditiveSet A)
    {G H : AugGame} (hH : H ∈ A) (hG0 : MisereEquiv A G 0) (hH0 : MisereEquiv A H 0) :
    MisereEquiv A (G + H) 0 := by
  have h1 : MisereEquiv A (G + H) (0 + H) := misereEquiv_add_right hAdd hH hG0
  rw [zero_add] at h1
  exact misereEquiv_trans h1 hH0

/-- `H` is an `A`-inverse of `G` if `H ∈ A` and `G + H ≡[A] 0`. -/
def IsMisereInverse (A : Set AugGame) (G H : AugGame) : Prop :=
  H ∈ A ∧ MisereEquiv A (G + H) 0

theorem isMisereInverse_iff {A : Set AugGame} {G H : AugGame} :
    IsMisereInverse A G H ↔ H ∈ A ∧ MisereEquiv A (G + H) 0 :=
  Iff.rfl

/-- `G ∈ M_aug` is `A`-invertible if there exists `H ∈ A` such that `G + H ≡[A] 0`. -/
def IsMisereInvertible (A : Set AugGame) (G : AugGame) : Prop :=
  ∃ H, IsMisereInverse A G H

theorem isMisereInvertible_iff {A : Set AugGame} {G : AugGame} :
    IsMisereInvertible A G ↔ ∃ H ∈ A, MisereEquiv A (G + H) 0 :=
  Iff.rfl

/-- `G ∈ M_aug` is conjugate `A`-invertible if `conj G` is an `A`-inverse of `G`
(i.e. `conj G ∈ A` and `G + conj G ≡[A] 0`). -/
def IsConjInvertible (A : Set AugGame) (G : AugGame) : Prop :=
  IsMisereInverse A G (conj G)

theorem isConjInvertible_iff {A : Set AugGame} {G : AugGame} :
    IsConjInvertible A G ↔ conj G ∈ A ∧ MisereEquiv A (G + conj G) 0 :=
  Iff.rfl

/-- Every conjugate `A`-invertible game is `A`-invertible. -/
theorem IsConjInvertible.isMisereInvertible {A : Set AugGame} {G : AugGame}
    (h : IsConjInvertible A G) : IsMisereInvertible A G :=
  ⟨conj G, h⟩

/-- Set `A^×` of `A`-invertible elements belonging to `A`. -/
def invSet (A : Set AugGame) : Set AugGame :=
  {G ∈ A | IsMisereInvertible A G}

@[simp] theorem mem_invSet_iff {A : Set AugGame} {G : AugGame} :
    G ∈ invSet A ↔ G ∈ A ∧ IsMisereInvertible A G :=
  Iff.rfl

/-- Set `A^{\overline{×}}` of conjugate `A`-invertible elements belonging to `A`. -/
def conjInvSet (A : Set AugGame) : Set AugGame :=
  {G ∈ A | IsConjInvertible A G}

@[simp] theorem mem_conjInvSet_iff {A : Set AugGame} {G : AugGame} :
    G ∈ conjInvSet A ↔ G ∈ A ∧ IsConjInvertible A G :=
  Iff.rfl

theorem conjInvSet_subset_invSet (A : Set AugGame) : conjInvSet A ⊆ invSet A :=
  fun _ ⟨hGA, hConj⟩ ↦ ⟨hGA, hConj.isMisereInvertible⟩

/-- In any additive set of games `A`, any two `A`-inverses `H₁, H₂ ∈ A` of `G` are equivalent
modulo `A`. -/
theorem inverse_unique_of_additive {A : Set AugGame} (hAdd : IsAdditiveSet A)
    {G H₁ H₂ : AugGame}
    (h₁ : IsMisereInverse A G H₁) (h₂ : IsMisereInverse A G H₂) :
    MisereEquiv A H₁ H₂ := by
  have hL : MisereEquiv A (H₁ + (G + H₂)) (H₁ + 0) :=
    misereEquiv_add_left hAdd h₁.1 h₂.2
  have hR : MisereEquiv A ((G + H₁) + H₂) (0 + H₂) :=
    misereEquiv_add_right hAdd h₂.1 h₁.2
  rw [add_zero] at hL
  rw [zero_add] at hR
  have hEq : H₁ + (G + H₂) = (G + H₁) + H₂ := by ac_rfl
  rw [hEq] at hL
  exact misereEquiv_trans (misereEquiv_symm hL) hR

/-- If `A` contains `0`, then `0` is conjugate `A`-invertible (`prop:0-invertible`). -/
theorem prop_zero_conjInvertible {A : Set AugGame} (h0 : (0 : AugGame) ∈ A) :
    IsConjInvertible A 0 := by
  rw [isConjInvertible_iff, conj_zero, add_zero]
  exact ⟨h0, misereEquiv_refl A 0⟩

@[simp] theorem zero_isMisereInvertible (U : MisereUniverse) : IsMisereInvertible U 0 :=
  (prop_zero_conjInvertible U.zero_mem).isMisereInvertible

/-- A set of games `A` has the *conjugate property* if `A^{\overline{×}} = A^×`. -/
def HasConjugateProperty (A : Set AugGame) : Prop :=
  conjInvSet A = invSet A

theorem hasConjugateProperty_iff {A : Set AugGame} :
    HasConjugateProperty A ↔ ∀ G ∈ A, IsMisereInvertible A G → IsConjInvertible A G := by
  constructor
  · intro h G hGA hInv
    have hMem : G ∈ invSet A := ⟨hGA, hInv⟩
    rw [← h] at hMem
    exact hMem.2
  · intro h
    ext G
    exact ⟨fun hC ↦ conjInvSet_subset_invSet A hC, fun ⟨hGA, hInv⟩ ↦ ⟨hGA, h G hGA hInv⟩⟩

/-! ### 3. Quotient Monoid of $\mathcal{A}$ and the Conjugate-Invertible Subgroup -/

/-- Closure of `conjInvSet A` under conjugation. -/
theorem conj_mem_conjInvSet {A : Set AugGame} {G : AugGame} (hG : G ∈ conjInvSet A) :
    conj G ∈ conjInvSet A := by
  rcases hG with ⟨hGA, hConjA, hEq⟩
  refine ⟨hConjA, ?_⟩
  rw [isConjInvertible_iff, conj_conj, add_comm]
  exact ⟨hGA, hEq⟩

/-- Closure of `conjInvSet A` under addition in any additive set of games `A`. -/
theorem add_mem_conjInvSet {A : Set AugGame} (hAdd : IsAdditiveSet A)
    {G H : AugGame} (hG : G ∈ conjInvSet A) (hH : H ∈ conjInvSet A) :
    G + H ∈ conjInvSet A := by
  rcases hG with ⟨hGA, hGcA, hG0⟩
  rcases hH with ⟨hHA, hHcA, hH0⟩
  have hGH : G + H ∈ A := hAdd G hGA H hHA
  have hGHc : conj (G + H) ∈ A := by
    rw [conj_add]
    exact hAdd (conj G) hGcA (conj H) hHcA
  refine ⟨hGH, hGHc, ?_⟩
  have hRearr : (G + H) + conj (G + H) = (G + conj G) + (H + conj H) := by
    rw [conj_add]
    ac_rfl
  rw [hRearr]
  exact misereEquiv_zero_add hAdd (hAdd H hHA (conj H) hHcA) hG0 hH0

/-- Setoid of equivalence modulo `A` restricted to `A`. -/
@[expose] def monoidSetoid (A : Set AugGame) : Setoid {G : AugGame // G ∈ A} where
  r x y := MisereEquiv A x.1 y.1
  iseqv :=
    { refl := fun x ↦ misereEquiv_refl A x.1
      symm := fun h ↦ misereEquiv_symm h
      trans := fun h₁ h₂ ↦ misereEquiv_trans h₁ h₂ }

/-- Quotient of a game monoid `A` by modulo-`A` equivalence `≡[A]`. -/
@[expose] def MonoidQuot (A : Set AugGame) : Type :=
  Quotient (monoidSetoid A)

/-- Canonical projection `A → A / ≡[A]`. -/
@[expose] def toMonoidQuot {A : Set AugGame} (G : AugGame) (hG : G ∈ A) : MonoidQuot A :=
  Quotient.mk (monoidSetoid A) ⟨G, hG⟩

theorem toMonoidQuot_eq_iff {A : Set AugGame} {G H : AugGame} (hG : G ∈ A) (hH : H ∈ A) :
    toMonoidQuot G hG = toMonoidQuot H hH ↔ MisereEquiv A G H :=
  Quotient.eq

/-- Multiplicative commutative monoid structure on `MonoidQuot A` (using multiplicative notation so
`(MonoidQuot A)ˣ` directly represents the invertible group $\mathcal{A}^\times$). -/
@[instance_reducible]
noncomputable def commMonoidMonoidQuot {A : Set AugGame} (hA : IsGameMonoid A) :
    CommMonoid (MonoidQuot A) where
  one := toMonoidQuot hA.exists_id.choose hA.exists_id.choose_spec.1
  mul := Quotient.lift₂
    (fun (x y : {G : AugGame // G ∈ A}) ↦
      toMonoidQuot (x.1 + y.1) (hA.additive x.1 x.2 y.1 y.2))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ Quotient.sound <|
      misereEquiv_trans
        (misereEquiv_add_right hA.additive y₁.2 hx)
        (misereEquiv_add_left hA.additive x₂.2 hy))
  mul_assoc a b c :=
    Quotient.inductionOn₃ a b c fun x y z ↦
      Quotient.sound (by
        change MisereEquiv A ((x.1 + y.1) + z.1) (x.1 + (y.1 + z.1))
        rw [add_assoc]
        exact misereEquiv_refl A _)
  one_mul a :=
    Quotient.inductionOn a fun x ↦
      Quotient.sound <| by
        change MisereEquiv A (hA.exists_id.choose + x.1) x.1
        have hid := hA.exists_id.choose_spec.2
        have h := misereEquiv_add_right hA.additive x.2 hid
        rwa [zero_add] at h
  mul_one a :=
    Quotient.inductionOn a fun x ↦
      Quotient.sound <| by
        change MisereEquiv A (x.1 + hA.exists_id.choose) x.1
        have hid := hA.exists_id.choose_spec.2
        have h := misereEquiv_add_left hA.additive x.2 hid
        rwa [add_zero] at h
  mul_comm a b :=
    Quotient.inductionOn₂ a b fun x y ↦
      Quotient.sound (by
        change MisereEquiv A (x.1 + y.1) (y.1 + x.1)
        rw [add_comm]
        exact misereEquiv_refl A _)

/-- An element `G ∈ A` projects to `1` in `MonoidQuot A` iff `G ≡[A] 0`. -/
theorem toMonoidQuot_eq_one_iff {A : Set AugGame} (hA : IsGameMonoid A)
    {G : AugGame} (hG : G ∈ A) :
    let _ : CommMonoid (MonoidQuot A) := commMonoidMonoidQuot hA
    toMonoidQuot G hG = 1 ↔ MisereEquiv A G 0 := by
  let _ : CommMonoid (MonoidQuot A) := commMonoidMonoidQuot hA
  change toMonoidQuot G hG = toMonoidQuot hA.exists_id.choose hA.exists_id.choose_spec.1 ↔ _
  rw [toMonoidQuot_eq_iff]
  exact ⟨fun h ↦ misereEquiv_trans h hA.exists_id.choose_spec.2,
    fun h ↦ misereEquiv_trans h (misereEquiv_symm hA.exists_id.choose_spec.2)⟩

/-- Every element `G ∈ conjInvSet A` yields a unit in `(MonoidQuot A)ˣ` whose inverse is the class
of `conj G`. -/
noncomputable def toConjUnit {A : Set AugGame} (hA : IsGameMonoid A)
    (G : AugGame) (hG : G ∈ conjInvSet A) :
    @Units (MonoidQuot A) (commMonoidMonoidQuot hA).toMonoid :=
  let _ : CommMonoid (MonoidQuot A) := commMonoidMonoidQuot hA
  { val := toMonoidQuot G hG.1
    inv := toMonoidQuot (conj G) hG.2.1
    val_inv := by
      change toMonoidQuot (G + conj G) (hA.additive G hG.1 (conj G) hG.2.1) = 1
      exact (toMonoidQuot_eq_one_iff hA (hA.additive G hG.1 (conj G) hG.2.1)).mpr hG.2.2
    inv_val := by
      change toMonoidQuot (conj G + G) (hA.additive (conj G) hG.2.1 G hG.1) = 1
      have hEq : MisereEquiv A (conj G + G) 0 := by
        rw [add_comm]
        exact hG.2.2
      exact (toMonoidQuot_eq_one_iff hA (hA.additive (conj G) hG.2.1 G hG.1)).mpr hEq }

@[simp] theorem val_toConjUnit {A : Set AugGame} (hA : IsGameMonoid A)
    (G : AugGame) (hG : G ∈ conjInvSet A) :
    let _ : CommMonoid (MonoidQuot A) := commMonoidMonoidQuot hA
    (toConjUnit hA G hG).val = toMonoidQuot G (mem_conjInvSet_iff.mp hG).1 := by
  rfl

/-- If `0 ∈ A`, then `conjInvSet A` is nonempty (witnessed by `0`). -/
theorem conjInvSet_nonempty_of_zero_mem {A : Set AugGame} (h0 : (0 : AugGame) ∈ A) :
    (conjInvSet A).Nonempty :=
  ⟨0, h0, prop_zero_conjInvertible h0⟩

/-- **Subgroup of Conjugate-Invertible Elements (`prop:conj-subgroup`)**: for any monoid of games
`A` with `(conjInvSet A).Nonempty` (e.g. whenever `0 ∈ A`), the image of `conjInvSet A` in
`(MonoidQuot A)ˣ` is a `Subgroup` of the invertible group `(MonoidQuot A)ˣ`. -/
noncomputable def conjInvSubgroup {A : Set AugGame} (hA : IsGameMonoid A)
    (hNe : (conjInvSet A).Nonempty) :
    @Subgroup (@Units (MonoidQuot A) (commMonoidMonoidQuot hA).toMonoid)
      (@Units.instGroup (MonoidQuot A) (commMonoidMonoidQuot hA).toMonoid) := by
  let _ : CommMonoid (MonoidQuot A) := commMonoidMonoidQuot hA
  let G₀ := hNe.choose
  have hG₀ : G₀ ∈ conjInvSet A := hNe.choose_spec
  have hSum : G₀ + conj G₀ ∈ conjInvSet A :=
    add_mem_conjInvSet hA.additive hG₀ (conj_mem_conjInvSet hG₀)
  exact
    { carrier := {u : (MonoidQuot A)ˣ |
        ∃ G, ∃ hG : G ∈ conjInvSet A, u = toConjUnit hA G hG}
      one_mem' := ⟨G₀ + conj G₀, hSum,
        Units.ext ((toMonoidQuot_eq_one_iff hA hSum.1).mpr hG₀.2.2).symm⟩
      mul_mem' := by
        rintro _ _ ⟨G, hG, rfl⟩ ⟨H, hH, rfl⟩
        exact ⟨G + H, add_mem_conjInvSet hA.additive hG hH, Units.ext rfl⟩
      inv_mem' := by
        rintro _ ⟨G, hG, rfl⟩
        exact ⟨conj G, conj_mem_conjInvSet hG, Units.ext rfl⟩ }

/-- When `conjInvSet A = ∅`, its image in `(MonoidQuot A)ˣ` is empty and cannot form a
subgroup. -/
theorem not_exists_subgroup_conjInvSet_of_empty {A : Set AugGame} (hA : IsGameMonoid A)
    (hEmpty : conjInvSet A = ∅) :
    ¬ ∃ H : @Subgroup (@Units (MonoidQuot A) (commMonoidMonoidQuot hA).toMonoid)
        (@Units.instGroup (MonoidQuot A) (commMonoidMonoidQuot hA).toMonoid),
        (H : Set (@Units (MonoidQuot A) (commMonoidMonoidQuot hA).toMonoid)) =
          {u | ∃ G, ∃ hG : G ∈ conjInvSet A, u = toConjUnit hA G hG} := by
  let _ : CommMonoid (MonoidQuot A) := commMonoidMonoidQuot hA
  rintro ⟨H, hH⟩
  have h1 : (1 : (MonoidQuot A)ˣ) ∈ (H : Set (MonoidQuot A)ˣ) := H.one_mem
  rw [hH] at h1
  obtain ⟨G, hG, _⟩ := h1
  rw [hEmpty] at hG
  exact hG

/-- **Proposition (`prop:conj-subgroup`)**: if `A` is a monoid of games, then `A^{\overline{×}}` is
a subset of `A^×` closed under conjugation and addition (`G, H ∈ A^{\overline{×}} →
conj G ∈ A^{\overline{×}} ∧ G + H ∈ A^{\overline{×}}`), and whenever `(conjInvSet A).Nonempty`
(in particular whenever `0 ∈ A`) its image defines the subgroup
`conjInvSubgroup hA hNe ≤ (MonoidQuot A)ˣ` whose carrier consists precisely of the units
represented by elements of `conjInvSet A`. -/
theorem prop_conj_subgroup {A : Set AugGame} (hA : IsGameMonoid A) :
    conjInvSet A ⊆ invSet A ∧
    (∀ ⦃G⦄, G ∈ conjInvSet A → conj G ∈ conjInvSet A) ∧
    (∀ ⦃G H⦄, G ∈ conjInvSet A → H ∈ conjInvSet A → G + H ∈ conjInvSet A) ∧
    ∀ (hNe : (conjInvSet A).Nonempty)
      (u : @Units (MonoidQuot A) (commMonoidMonoidQuot hA).toMonoid),
      u ∈ conjInvSubgroup hA hNe ↔ ∃ G, ∃ hG : G ∈ conjInvSet A, u = toConjUnit hA G hG := by
  refine ⟨conjInvSet_subset_invSet A, fun _ hG ↦ conj_mem_conjInvSet hG,
    fun _ _ hG hH ↦ add_mem_conjInvSet hA.additive hG hH, fun _ _ ↦ Iff.rfl⟩

/-! ### 4. Subpositions, Reduced Monoids/Universes, and Canonical Games -/

/-- Reflexive-transitive subposition relation on `AugGame`: `G'` is a subposition of `G` if
`G' = G` or `G'` is a subposition of some Left or Right ordinary option of `G`. -/
def IsSubposition (G' G : AugGame) : Prop :=
  G' = G ∨
    (∃ x : {x // x ∈ G.leftOpts}, IsSubposition G' x.1) ∨
    (∃ y : {y // y ∈ G.rightOpts}, IsSubposition G' y.1)
termination_by G.formalBirthday
decreasing_by
  · exact formalBirthday_lt_of_mem_left x.2
  · exact formalBirthday_lt_of_mem_right y.2

theorem isSubposition_iff {G' G : AugGame} :
    IsSubposition G' G ↔
      G' = G ∨ (∃ x ∈ G.leftOpts, IsSubposition G' x) ∨
        (∃ y ∈ G.rightOpts, IsSubposition G' y) := by
  conv_lhs => rw [IsSubposition]
  simp

@[simp] theorem isSubposition_refl (G : AugGame) : IsSubposition G G := by
  rw [isSubposition_iff]
  exact Or.inl rfl

theorem IsSubposition.of_mem_left {G' G x : AugGame} (hx : x ∈ G.leftOpts)
    (h : IsSubposition G' x) : IsSubposition G' G := by
  rw [isSubposition_iff]
  exact Or.inr (Or.inl ⟨x, hx, h⟩)

theorem IsSubposition.of_mem_right {G' G y : AugGame} (hy : y ∈ G.rightOpts)
    (h : IsSubposition G' y) : IsSubposition G' G := by
  rw [isSubposition_iff]
  exact Or.inr (Or.inr ⟨y, hy, h⟩)

theorem IsSubposition.formalBirthday_le {G' G : AugGame} (h : IsSubposition G' G) :
    G'.formalBirthday ≤ G.formalBirthday := by
  induction G using AugGame.inductionOn with
  | h G ihL ihR =>
    rw [isSubposition_iff] at h
    rcases h with rfl | ⟨x, hx, h'⟩ | ⟨y, hy, h'⟩
    · exact le_refl _
    · exact le_of_lt (lt_of_le_of_lt (ihL x hx h') (formalBirthday_lt_of_mem_left hx))
    · exact le_of_lt (lt_of_le_of_lt (ihR y hy h') (formalBirthday_lt_of_mem_right hy))

theorem IsSubposition.trans {G₁ G₂ G₃ : AugGame}
    (h₁₂ : IsSubposition G₁ G₂) (h₂₃ : IsSubposition G₂ G₃) : IsSubposition G₁ G₃ := by
  induction G₃ using AugGame.inductionOn with
  | h G₃ ihL ihR =>
    rw [isSubposition_iff] at h₂₃
    rcases h₂₃ with rfl | ⟨x, hx, h⟩ | ⟨y, hy, h⟩
    · exact h₁₂
    · exact IsSubposition.of_mem_left hx (ihL x hx h)
    · exact IsSubposition.of_mem_right hy (ihR y hy h)

/-- A set/monoid of games `A` is *reduced* if every `A`-invertible element `G ∈ A` is equivalent
modulo `A` to `0` (i.e. the invertible subgroup `A^×` is trivial). -/
def IsReducedSet (A : Set AugGame) : Prop :=
  ∀ G ∈ invSet A, MisereEquiv A G 0

theorem isReducedSet_iff {A : Set AugGame} :
    IsReducedSet A ↔ ∀ G ∈ A, IsMisereInvertible A G → MisereEquiv A G 0 :=
  ⟨fun h G hGA hInv ↦ h G ⟨hGA, hInv⟩, fun h G ⟨hGA, hInv⟩ ↦ h G hGA hInv⟩

/-- A misère universe `U` is *reduced* if `0` is the unique `U`-invertible element up to `≡[U]`. -/
def IsReducedUniverse (U : MisereUniverse) : Prop :=
  IsReducedSet (U : Set AugGame)

theorem isReducedUniverse_iff {U : MisereUniverse} :
    IsReducedUniverse U ↔ ∀ G ∈ U, IsMisereInvertible U G → MisereEquiv U G 0 :=
  isReducedSet_iff

/-- Plain natural-number game `n` defined recursively by `0 = {· | ·}` and `n + 1 = {n | ·}`
(note `natGame 1 = one`, and in general `natGame n` is the `n`-move Left integer game). -/
@[expose] noncomputable def natGame : ℕ → AugGame
  | 0 => 0
  | n + 1 => mk {natGame n} ∅ false false

@[simp] theorem natGame_zero : natGame 0 = 0 := rfl

@[simp] theorem natGame_succ (n : ℕ) : natGame (n + 1) = mk {natGame n} ∅ false false := rfl

theorem natGame_one : natGame 1 = one := rfl

theorem natGame_isPlain (n : ℕ) : (natGame n).IsPlain := by
  induction n with
  | zero => exact isPlain_zero
  | succ n ih =>
    rw [natGame_succ, isPlain_mk_iff]
    exact ⟨rfl, rfl, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact ih, by simp⟩

theorem natGame_formalBirthday (n : ℕ) : (natGame n).formalBirthday = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [natGame_succ, ih]

/-- Plain negative-integer game `\overline{n} = conj (natGame n)`, defined recursively by `0` and
`{· | \overline{n}}`. -/
@[expose] noncomputable def negNatGame (n : ℕ) : AugGame :=
  conj (natGame n)

@[simp] theorem negNatGame_zero : negNatGame 0 = 0 := by
  simp [negNatGame]

theorem negNatGame_one : negNatGame 1 = minusOne := by
  rw [negNatGame, natGame_one, conj_one]

theorem negNatGame_succ (n : ℕ) : negNatGame (n + 1) = mk ∅ {negNatGame n} false false := by
  simp [negNatGame, natGame_succ, conj_mk]

theorem negNatGame_isPlain (n : ℕ) : (negNatGame n).IsPlain :=
  (natGame_isPlain n).conj

theorem negNatGame_formalBirthday (n : ℕ) : (negNatGame n).formalBirthday = n := by
  simp [negNatGame, natGame_formalBirthday]

/-- The game `2 = {1 | ·}` (`natGame 2`). -/
@[expose] noncomputable def twoGame : AugGame :=
  natGame 2

/-- The weakening Left end `{· | 2}` central to Section 5. -/
@[expose] noncomputable def leftEndTwo : AugGame :=
  mk ∅ {twoGame} false false

@[simp] theorem leftOpts_leftEndTwo : leftEndTwo.leftOpts = ∅ := by
  simp [leftEndTwo]

@[simp] theorem rightOpts_leftEndTwo : leftEndTwo.rightOpts = {twoGame} := by
  simp [leftEndTwo]

theorem leftEndTwo_isPlain : leftEndTwo.IsPlain := by
  rw [leftEndTwo, isPlain_mk_iff]
  exact ⟨rfl, rfl, by simp, fun y hy ↦ by
    rw [Finset.mem_singleton.mp hy]
    exact natGame_isPlain 2⟩

theorem leftEndTwo_isLeftEnd : leftEndTwo.IsLeftEnd := by
  simp [leftEndTwo]

end Papers.arxiv_2410_06924
