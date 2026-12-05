module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Lawson, A. Vdovina, "Generalizations
   of free monoids", arXiv:2403.18449, https://arxiv.org/abs/2403.18449. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.PresentedMonoid.Basic
public import Papers.arxiv_2403_18449.Defs
public import Papers.arxiv_2403_18449.KMonoidBasics

/-!
# Normal Forms for Square-Presented Monoids

Defines complete sets of squares, the associativity cube condition, and the normal-form action
used to prove `thm:construction` (Section 3, lines 670–698) of Lawson and Vdovina,
*Generalizations of free monoids* (`arXiv:2403.18449`).

## Main declarations

- `CompleteSetOfSquares`, `SatisfiesAssociativity`: square relation axioms over `color : X → Fin k`.
- `squareRelsOfSwap`, `completeSetOfSquares_of_swap`: square relation builder from an involutive
  color-swapping map on pairs of distinct colors.
- `SquarePresentedMonoid`, `squareOf`, `squareMk`, `squarePresentedSizeHom`,
  `squarePresentedSizeHom_unique`: the presented monoid $X^* / \rho$ and its canonical size map.
- `ColorLetter`, `NormalForm`, `actLetter`, `evalNF`, `canonWord`: canonical normal form in
  $X_1^* \cdots X_k^*$ and letter-extraction lemma `exists_pull_letter_of_size_pos`.
-/

universe u v

public section

namespace Papers.arxiv_2403_18449

/-! ### 1. Complete Sets of Squares and Associativity Condition -/

section SquareDefinitions

/-- A relation `R` on `FreeMonoid X` is a *complete set of squares* over a $k$-coloring
`color : X → Fin k` if it is symmetric, relates only length-$2$ words `(of a * of b, of b' * of a')`
with `color a ≠ color b`, `color a' = color a`, `color b' = color b`, and assigns a unique such
pair `(b', a')` to each ordered pair `(a, b)` of distinct colors. -/
@[expose] def CompleteSetOfSquares {k : ℕ} {X : Type u} (color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) : Prop :=
  (∀ u v : FreeMonoid X, R u v →
    ∃ a b b' a' : X, color a ≠ color b ∧ color a' = color a ∧ color b' = color b ∧
      u = FreeMonoid.of a * FreeMonoid.of b ∧ v = FreeMonoid.of b' * FreeMonoid.of a') ∧
  (∀ u v : FreeMonoid X, R u v → R v u) ∧
  (∀ a b : X, color a ≠ color b →
    ∃! p : X × X, color p.1 = color b ∧ color p.2 = color a ∧
      R (FreeMonoid.of a * FreeMonoid.of b) (FreeMonoid.of p.1 * FreeMonoid.of p.2))

lemma completeSetOfSquares_def {k : ℕ} {X : Type u} (color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) :
    CompleteSetOfSquares color R =
      ((∀ u v : FreeMonoid X, R u v →
        ∃ a b b' a' : X, color a ≠ color b ∧ color a' = color a ∧ color b' = color b ∧
          u = FreeMonoid.of a * FreeMonoid.of b ∧ v = FreeMonoid.of b' * FreeMonoid.of a') ∧
      (∀ u v : FreeMonoid X, R u v → R v u) ∧
      (∀ a b : X, color a ≠ color b →
        ∃! p : X × X, color p.1 = color b ∧ color p.2 = color a ∧
          R (FreeMonoid.of a * FreeMonoid.of b) (FreeMonoid.of p.1 * FreeMonoid.of p.2))) := rfl

@[simp, grind =]
theorem completeSetOfSquares_iff {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} :
    CompleteSetOfSquares color R ↔
      (∀ u v : FreeMonoid X, R u v →
        ∃ a b b' a' : X, color a ≠ color b ∧ color a' = color a ∧ color b' = color b ∧
          u = FreeMonoid.of a * FreeMonoid.of b ∧ v = FreeMonoid.of b' * FreeMonoid.of a') ∧
      (∀ u v : FreeMonoid X, R u v → R v u) ∧
      (∀ a b : X, color a ≠ color b →
        ∃! p : X × X, color p.1 = color b ∧ color p.2 = color a ∧
          R (FreeMonoid.of a * FreeMonoid.of b) (FreeMonoid.of p.1 * FreeMonoid.of p.2)) :=
  Iff.rfl

/-- The *associativity condition* (`GenFree2.tex:679-685`) for a square relation `R`. -/
@[expose] def SatisfiesAssociativity {k : ℕ} {X : Type u} (_color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) : Prop :=
  ∀ a a₁ a₂ a' a'' b b₁ b₂ b' b'' c c₁ c₂ c' c'' : X,
    R (FreeMonoid.of a * FreeMonoid.of b) (FreeMonoid.of b' * FreeMonoid.of a') →
    R (FreeMonoid.of a' * FreeMonoid.of c) (FreeMonoid.of c' * FreeMonoid.of a'') →
    R (FreeMonoid.of b' * FreeMonoid.of c') (FreeMonoid.of c'' * FreeMonoid.of b'') →
    R (FreeMonoid.of b * FreeMonoid.of c) (FreeMonoid.of c₁ * FreeMonoid.of b₁) →
    R (FreeMonoid.of a * FreeMonoid.of c₁) (FreeMonoid.of c₂ * FreeMonoid.of a₁) →
    R (FreeMonoid.of a₁ * FreeMonoid.of b₁) (FreeMonoid.of b₂ * FreeMonoid.of a₂) →
    a'' = a₂ ∧ b'' = b₂ ∧ c'' = c₂

lemma satisfiesAssociativity_def {k : ℕ} {X : Type u} (color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) :
    SatisfiesAssociativity color R =
      (∀ a a₁ a₂ a' a'' b b₁ b₂ b' b'' c c₁ c₂ c' c'' : X,
        R (FreeMonoid.of a * FreeMonoid.of b) (FreeMonoid.of b' * FreeMonoid.of a') →
        R (FreeMonoid.of a' * FreeMonoid.of c) (FreeMonoid.of c' * FreeMonoid.of a'') →
        R (FreeMonoid.of b' * FreeMonoid.of c') (FreeMonoid.of c'' * FreeMonoid.of b'') →
        R (FreeMonoid.of b * FreeMonoid.of c) (FreeMonoid.of c₁ * FreeMonoid.of b₁) →
        R (FreeMonoid.of a * FreeMonoid.of c₁) (FreeMonoid.of c₂ * FreeMonoid.of a₁) →
        R (FreeMonoid.of a₁ * FreeMonoid.of b₁) (FreeMonoid.of b₂ * FreeMonoid.of a₂) →
        a'' = a₂ ∧ b'' = b₂ ∧ c'' = c₂) := rfl

@[simp, grind =]
theorem satisfiesAssociativity_iff {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} :
    SatisfiesAssociativity color R ↔
      ∀ a a₁ a₂ a' a'' b b₁ b₂ b' b'' c c₁ c₂ c' c'' : X,
        R (FreeMonoid.of a * FreeMonoid.of b) (FreeMonoid.of b' * FreeMonoid.of a') →
        R (FreeMonoid.of a' * FreeMonoid.of c) (FreeMonoid.of c' * FreeMonoid.of a'') →
        R (FreeMonoid.of b' * FreeMonoid.of c') (FreeMonoid.of c'' * FreeMonoid.of b'') →
        R (FreeMonoid.of b * FreeMonoid.of c) (FreeMonoid.of c₁ * FreeMonoid.of b₁) →
        R (FreeMonoid.of a * FreeMonoid.of c₁) (FreeMonoid.of c₂ * FreeMonoid.of a₁) →
        R (FreeMonoid.of a₁ * FreeMonoid.of b₁) (FreeMonoid.of b₂ * FreeMonoid.of a₂) →
        a'' = a₂ ∧ b'' = b₂ ∧ c'' = c₂ := Iff.rfl

/-- Square relation generated by an explicit involutive swap function on distinct-color pairs. -/
@[expose] def squareRelsOfSwap {k : ℕ} {X : Type u} (color : X → Fin k)
    (swap : ∀ a b : X, color a ≠ color b → X × X) (u v : FreeMonoid X) : Prop :=
  ∃ (a b : X) (h : color a ≠ color b),
    u = FreeMonoid.of a * FreeMonoid.of b ∧
    v = FreeMonoid.of (swap a b h).1 * FreeMonoid.of (swap a b h).2

lemma squareRelsOfSwap_def {k : ℕ} {X : Type u} (color : X → Fin k)
    (swap : ∀ a b : X, color a ≠ color b → X × X) (u v : FreeMonoid X) :
    squareRelsOfSwap color swap u v =
      (∃ (a b : X) (h : color a ≠ color b),
        u = FreeMonoid.of a * FreeMonoid.of b ∧
        v = FreeMonoid.of (swap a b h).1 * FreeMonoid.of (swap a b h).2) := rfl

@[simp, grind =]
theorem squareRelsOfSwap_iff {k : ℕ} {X : Type u} {color : X → Fin k}
    {swap : ∀ a b : X, color a ≠ color b → X × X} {u v : FreeMonoid X} :
    squareRelsOfSwap color swap u v ↔
      ∃ (a b : X) (h : color a ≠ color b),
        u = FreeMonoid.of a * FreeMonoid.of b ∧
        v = FreeMonoid.of (swap a b h).1 * FreeMonoid.of (swap a b h).2 := Iff.rfl

theorem squareRelsOfSwap_of_ne {k : ℕ} {X : Type u} {color : X → Fin k}
    (swap : ∀ a b : X, color a ≠ color b → X × X) {a b : X} (h : color a ≠ color b) :
    squareRelsOfSwap color swap (FreeMonoid.of a * FreeMonoid.of b)
      (FreeMonoid.of (swap a b h).1 * FreeMonoid.of (swap a b h).2) :=
  ⟨a, b, h, rfl, rfl⟩

/-- Injectivity of length-$2$ words `of a * of b` in `FreeMonoid X`. -/
theorem freeMonoid_of_mul_of_inj {X : Type u} {a₁ b₁ a₂ b₂ : X}
    (h : FreeMonoid.of a₁ * FreeMonoid.of b₁ = FreeMonoid.of a₂ * FreeMonoid.of b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hl := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
    List.cons.injEq, and_true] at hl
  exact hl

/-- Any color-swapping involution `swap` generates a `CompleteSetOfSquares`. -/
theorem completeSetOfSquares_of_swap {k : ℕ} {X : Type u} (color : X → Fin k)
    (swap : ∀ a b : X, color a ≠ color b → X × X)
    (hcol : ∀ a b (h : color a ≠ color b),
      color (swap a b h).1 = color b ∧ color (swap a b h).2 = color a)
    (hinv : ∀ a b (h : color a ≠ color b),
      swap (swap a b h).1 (swap a b h).2
        (by rw [(hcol a b h).1, (hcol a b h).2]; exact h.symm) = (a, b)) :
    CompleteSetOfSquares color (squareRelsOfSwap color swap) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro u v ⟨a, b, h, rfl, rfl⟩
    exact ⟨a, b, (swap a b h).1, (swap a b h).2, h, (hcol a b h).2, (hcol a b h).1, rfl, rfl⟩
  · rintro u v ⟨a, b, h, rfl, rfl⟩
    have h' : color (swap a b h).1 ≠ color (swap a b h).2 := by
      rw [(hcol a b h).1, (hcol a b h).2]; exact h.symm
    refine ⟨(swap a b h).1, (swap a b h).2, h', rfl, ?_⟩
    rw [hinv a b h]
  · intro a b hab
    refine ⟨swap a b hab, ⟨(hcol a b hab).1, (hcol a b hab).2, a, b, hab, rfl, rfl⟩, ?_⟩
    rintro ⟨p₁, p₂⟩ ⟨_, _, a', b', ha'b', heq₁, heq₂⟩
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq₁
    obtain ⟨hp₁, hp₂⟩ := freeMonoid_of_mul_of_inj heq₂
    exact Prod.ext hp₁ hp₂

/-- The monoid $X^* / \rho$ presented by a square relation `R`. -/
abbrev SquarePresentedMonoid {k : ℕ} {X : Type u} (_color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) : Type u :=
  PresentedMonoid R

/-- Canonical embedding of generators $X \to X^* / \rho$. -/
@[expose] def squareOf {k : ℕ} {X : Type u} (color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) (x : X) : SquarePresentedMonoid color R :=
  PresentedMonoid.of R x

lemma squareOf_def {k : ℕ} {X : Type u} (color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) (x : X) :
    squareOf color R x = PresentedMonoid.of R x := rfl

/-- Canonical quotient map $X^* \to^* X^* / \rho$. -/
@[expose] def squareMk {k : ℕ} {X : Type u} (color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) :
    FreeMonoid X →* SquarePresentedMonoid color R :=
  PresentedMonoid.mk R

lemma squareMk_def {k : ℕ} {X : Type u} (color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) (w : FreeMonoid X) :
    squareMk color R w = PresentedMonoid.mk R w := rfl

@[simp, grind =]
theorem squareMk_of {k : ℕ} {X : Type u} (color : X → Fin k)
    (R : FreeMonoid X → FreeMonoid X → Prop) (x : X) :
    squareMk color R (FreeMonoid.of x) = squareOf color R x := rfl

/-- The canonical size homomorphism $\delta \colon S \to \mathbb{N}^k$ sending $a \in X_i$ to
$\mathbf{e}_i$. -/
def squarePresentedSizeHom {k : ℕ} {X : Type u} (color : X → Fin k)
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R) :
    SquarePresentedMonoid color R →* Multiplicative (Fin k → ℕ) :=
  PresentedMonoid.lift (fun x ↦ Multiplicative.ofAdd (basisVec (color x))) fun u v huv ↦ by
    obtain ⟨a, b, b', a', _, ha', hb', rfl, rfl⟩ := hR.1 u v huv
    simp only [map_mul, FreeMonoid.lift_eval_of]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, ha', hb', add_comm]

@[simp, grind =]
theorem size_squarePresentedSizeHom_of {k : ℕ} {X : Type u} (color : X → Fin k)
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R) (x : X) :
    size (squarePresentedSizeHom color hR) (squareOf color R x) = basisVec (color x) := by
  change Multiplicative.toAdd (PresentedMonoid.lift _ _ (PresentedMonoid.of R x)) = _
  simp

/-- Uniqueness of the size homomorphism $\delta \colon S \to \mathbb{N}^k$ (`thm:construction`). -/
theorem squarePresentedSizeHom_unique {k : ℕ} {X : Type u} (color : X → Fin k)
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {δ' : SquarePresentedMonoid color R →* Multiplicative (Fin k → ℕ)}
    (hδ' : ∀ x : X, size δ' (squareOf color R x) = basisVec (color x)) :
    δ' = squarePresentedSizeHom color hR := by
  apply PresentedMonoid.ext
  intro x
  apply Multiplicative.toAdd.injective
  change size δ' (squareOf color R x) =
    size (squarePresentedSizeHom color hR) (squareOf color R x)
  rw [hδ' x, size_squarePresentedSizeHom_of]

end SquareDefinitions

/-! ### 2. Normal Form Action and Letter Extraction -/

section NormalFormAction

/-- Letters of color `i : Fin k` in an alphabet `X`. -/
abbrev ColorLetter {k : ℕ} {X : Type u} (color : X → Fin k) (i : Fin k) : Type u :=
  { x : X // color x = i }

/-- Normal forms in $X_1^* \cdots X_k^*$. -/
abbrev NormalForm {k : ℕ} {X : Type u} (color : X → Fin k) : Type u :=
  (i : Fin k) → FreeMonoid (ColorLetter color i)

private noncomputable def extractSwap {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {i j : Fin k} (_hij : i ≠ j) (a : ColorLetter color i) (b : ColorLetter color j) :
    ColorLetter color j × ColorLetter color i :=
  let h : color a.1 ≠ color b.1 := by rw [a.2, b.2]; exact _hij
  let p := Classical.choose (hR.2.2 a.1 b.1 h)
  have hp := (Classical.choose_spec (hR.2.2 a.1 b.1 h)).1
  (⟨p.1, hp.1.trans b.2⟩, ⟨p.2, hp.2.1.trans a.2⟩)

private lemma extractSwap_rel {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {i j : Fin k} (hij : i ≠ j) (a : ColorLetter color i) (b : ColorLetter color j) :
    R (FreeMonoid.of a.1 * FreeMonoid.of b.1)
      (FreeMonoid.of (extractSwap hR hij a b).1.1 * FreeMonoid.of (extractSwap hR hij a b).2.1) :=
  let h : color a.1 ≠ color b.1 := by rw [a.2, b.2]; exact hij
  (Classical.choose_spec (hR.2.2 a.1 b.1 h)).1.2.2

private lemma extractSwap_eq_of_rel {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {i j : Fin k} (hij : i ≠ j) {a : ColorLetter color i} {b : ColorLetter color j}
    {b' : ColorLetter color j} {a' : ColorLetter color i}
    (hrel : R (FreeMonoid.of a.1 * FreeMonoid.of b.1) (FreeMonoid.of b'.1 * FreeMonoid.of a'.1)) :
    (b', a') = extractSwap hR hij a b := by
  let h : color a.1 ≠ color b.1 := by rw [a.2, b.2]; exact hij
  have huniq := (Classical.choose_spec (hR.2.2 a.1 b.1 h)).2 (b'.1, a'.1)
    ⟨b'.2.trans b.2.symm, a'.2.trans a.2.symm, hrel⟩
  exact Prod.ext (Subtype.ext (congrArg Prod.fst huniq)) (Subtype.ext (congrArg Prod.snd huniq))

private lemma extractSwap_invol {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {i j : Fin k} (hij : i ≠ j) (a : ColorLetter color i) (b : ColorLetter color j) :
    extractSwap hR hij.symm (extractSwap hR hij a b).1 (extractSwap hR hij a b).2 = (a, b) :=
  (extractSwap_eq_of_rel hR hij.symm (hR.2.1 _ _ (extractSwap_rel hR hij a b))).symm

private lemma mk_extractSwap_eq {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {i j : Fin k} (hij : i ≠ j) (a : ColorLetter color i) (b : ColorLetter color j) :
    squareOf color R a.1 * squareOf color R b.1 =
      squareOf color R (extractSwap hR hij a b).1.1 *
        squareOf color R (extractSwap hR hij a b).2.1 := by
  have h := PresentedMonoid.mk_eq_mk_of_rel (extractSwap_rel hR hij a b)
  simp only [map_mul] at h
  exact h

private lemma extractSwap_assoc {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R)
    {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (a : ColorLetter color i) (b : ColorLetter color j) (c : ColorLetter color l) :
    let (b', a') := extractSwap hR hij a b
    let (c', a'') := extractSwap hR hil a' c
    let (c'', b'') := extractSwap hR hjl b' c'
    let (c₁, b₁) := extractSwap hR hjl b c
    let (c₂, a₁) := extractSwap hR hil a c₁
    let (b₂, a₂) := extractSwap hR hij a₁ b₁
    a'' = a₂ ∧ b'' = b₂ ∧ c'' = c₂ := by
  have hcube := hA a.1 _ _ _ _ b.1 _ _ _ _ c.1 _ _ _ _
    (extractSwap_rel hR hij a b)
    (extractSwap_rel hR hil (extractSwap hR hij a b).2 c)
    (extractSwap_rel hR hjl (extractSwap hR hij a b).1
      (extractSwap hR hil (extractSwap hR hij a b).2 c).1)
    (extractSwap_rel hR hjl b c)
    (extractSwap_rel hR hil a (extractSwap hR hjl b c).1)
    (extractSwap_rel hR hij (extractSwap hR hil a (extractSwap hR hjl b c).1).2
      (extractSwap hR hjl b c).2)
  exact ⟨Subtype.ext hcube.1, Subtype.ext hcube.2.1, Subtype.ext hcube.2.2⟩

private noncomputable def pushList {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {i j : Fin k} (hij : i ≠ j) :
    ColorLetter color i → List (ColorLetter color j) →
      List (ColorLetter color j) × ColorLetter color i
  | a, [] => ([], a)
  | a, b :: bs =>
    let p := extractSwap hR hij a b
    let q := pushList hR hij p.2 bs
    (p.1 :: q.1, q.2)

private lemma pushList_inj {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {i j : Fin k} (hij : i ≠ j) :
    ∀ {a₁ a₂ : ColorLetter color i} {bs₁ bs₂ : List (ColorLetter color j)},
      pushList hR hij a₁ bs₁ = pushList hR hij a₂ bs₂ → a₁ = a₂ ∧ bs₁ = bs₂
  | a₁, a₂, [], [], h => by
    simp only [pushList, Prod.mk.injEq, true_and] at h
    exact ⟨h, rfl⟩
  | a₁, a₂, [], b₂ :: bs₂, h => by simp [pushList] at h
  | a₁, a₂, b₁ :: bs₁, [], h => by simp [pushList] at h
  | a₁, a₂, b₁ :: bs₁, b₂ :: bs₂, h => by
    simp only [pushList, Prod.mk.injEq, List.cons.injEq] at h
    rcases h with ⟨⟨hb', htl⟩, ha''⟩
    obtain ⟨ha', hbs⟩ := pushList_inj hR hij (Prod.ext htl ha'')
    have hp : extractSwap hR hij a₁ b₁ = extractSwap hR hij a₂ b₂ := Prod.ext hb' ha'
    have hinv := congrArg (fun p : ColorLetter color j × ColorLetter color i ↦
      extractSwap hR hij.symm p.1 p.2) hp
    rw [extractSwap_invol, extractSwap_invol] at hinv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hinv
    exact ⟨rfl, congrArg (b₁ :: ·) hbs⟩

private lemma pushList_assoc {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R)
    {i j l : Fin k} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∀ (a : ColorLetter color i) (b : ColorLetter color j) (cs : List (ColorLetter color l)),
      let (b', a') := extractSwap hR hij a b
      let (cs₁, b₁) := pushList hR hjl b cs
      let (cs₂, a₁) := pushList hR hil a cs₁
      let (cs₃, a₂) := pushList hR hil a' cs
      let (cs₄, b₂) := pushList hR hjl b' cs₃
      cs₂ = cs₄ ∧ (b₂, a₂) = extractSwap hR hij a₁ b₁
  | a, b, [] => ⟨rfl, rfl⟩
  | a, b, c :: cs => by
    have hhead := extractSwap_assoc hR hA hij hil hjl a b c
    dsimp only at hhead
    rcases hhead with ⟨ha_eq, hb_eq, hc_eq⟩
    have htail := pushList_assoc hR hA hij hil hjl
      (extractSwap hR hil a (extractSwap hR hjl b c).1).2
      (extractSwap hR hjl b c).2 cs
    dsimp only at htail
    rcases htail with ⟨hcs_eq, hpair_eq⟩
    simp only [pushList, hc_eq, ha_eq, hb_eq] at hcs_eq hpair_eq ⊢
    exact ⟨congrArg _ hcs_eq, hpair_eq⟩

/-- Evaluate a monochromatic word in `SquarePresentedMonoid color R`. -/
@[expose] def evalColorWord {k : ℕ} {X : Type u} {color : X → Fin k}
    (R : FreeMonoid X → FreeMonoid X → Prop) {i : Fin k} (w : FreeMonoid (ColorLetter color i)) :
    SquarePresentedMonoid color R :=
  squareMk color R (w.map Subtype.val)

lemma evalColorWord_def {k : ℕ} {X : Type u} {color : X → Fin k}
    (R : FreeMonoid X → FreeMonoid X → Prop) {i : Fin k} (w : FreeMonoid (ColorLetter color i)) :
    evalColorWord R w = squareMk color R (w.map Subtype.val) := rfl

@[simp, grind =]
theorem evalColorWord_one {k : ℕ} {X : Type u} {color : X → Fin k}
    (R : FreeMonoid X → FreeMonoid X → Prop) {i : Fin k} :
    evalColorWord R (1 : FreeMonoid (ColorLetter color i)) = 1 := by
  simp [evalColorWord_def]

@[simp, grind =]
theorem evalColorWord_mul {k : ℕ} {X : Type u} {color : X → Fin k}
    (R : FreeMonoid X → FreeMonoid X → Prop) {i : Fin k}
    (u v : FreeMonoid (ColorLetter color i)) :
    evalColorWord R (u * v) = evalColorWord R u * evalColorWord R v := by
  simp [evalColorWord_def]

private lemma evalColorWord_ofList_cons {k : ℕ} {X : Type u} {color : X → Fin k}
    (R : FreeMonoid X → FreeMonoid X → Prop) {i : Fin k}
    (a : ColorLetter color i) (as : List (ColorLetter color i)) :
    evalColorWord R (FreeMonoid.ofList (a :: as)) =
      squareOf color R a.1 * evalColorWord R (FreeMonoid.ofList as) := by
  simp only [evalColorWord_def, FreeMonoid.ofList_cons, map_mul, FreeMonoid.map_of, squareMk_of]

private lemma mul_evalColorWord_pushList {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {i j : Fin k} (hij : i ≠ j) (a : ColorLetter color i) (bs : List (ColorLetter color j)) :
    squareOf color R a.1 * evalColorWord R (FreeMonoid.ofList bs) =
      evalColorWord R (FreeMonoid.ofList (pushList hR hij a bs).1) *
        squareOf color R (pushList hR hij a bs).2.1 := by
  induction bs generalizing a with
  | nil => simp [pushList, evalColorWord_def]
  | cons b bs ih =>
    simp only [pushList]
    rw [evalColorWord_ofList_cons, evalColorWord_ofList_cons, ← mul_assoc,
      mk_extractSwap_eq hR hij a b, mul_assoc, ih, ← mul_assoc]

private lemma exists_left_pull_of_colorList {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {i j : Fin k} (hji : j ≠ i) :
    ∀ (bs : List (ColorLetter color j)) (a : ColorLetter color i),
      ∃ (a' : ColorLetter color i) (bs' : List (ColorLetter color j)),
        bs'.length = bs.length ∧
        evalColorWord R (FreeMonoid.ofList bs) * squareOf color R a.1 =
          squareOf color R a'.1 * evalColorWord R (FreeMonoid.ofList bs')
  | [], a => ⟨a, [], rfl, by simp⟩
  | b :: bs, a => by
    obtain ⟨a₁, bs', hlen, hrec⟩ := exists_left_pull_of_colorList hR hji bs a
    let p := extractSwap hR hji b a₁
    refine ⟨p.1, p.2 :: bs', by simp [hlen], ?_⟩
    rw [evalColorWord_ofList_cons, evalColorWord_ofList_cons, mul_assoc, hrec, ← mul_assoc,
      mk_extractSwap_eq hR hji b a₁, mul_assoc]

private noncomputable def stepPrefix {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (i : Fin k) :
    (n : ℕ) → n ≤ i.1 → ColorLetter color i → NormalForm color →
      NormalForm color × ColorLetter color i
  | 0, _, a, w => (w, a)
  | n + 1, hn, a, w =>
    let res := stepPrefix hR i n (Nat.le_of_succ_le hn) a w
    let j : Fin k := ⟨n, lt_trans (Nat.lt_succ_self n) (lt_of_le_of_lt hn i.isLt)⟩
    let hji : i ≠ j := Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
    let q := pushList hR hji res.2 (res.1 j).toList
    (Function.update res.1 j (FreeMonoid.ofList q.1), q.2)

private lemma stepPrefix_apply_ge {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (i : Fin k) :
    ∀ (n : ℕ) (hn : n ≤ i.1) (a : ColorLetter color i) (w : NormalForm color)
      (m : Fin k), n ≤ m.1 → (stepPrefix hR i n hn a w).1 m = w m
  | 0, _, _, _, _, _ => rfl
  | n + 1, hn, a, w, m, hm => by
    simp only [stepPrefix]
    have hnk : n < k := lt_trans (Nat.lt_succ_self n) (lt_of_le_of_lt hn i.isLt)
    have hne : m ≠ ⟨n, hnk⟩ := by
      intro h; subst h; exact Nat.lt_irrefl n hm
    rw [Function.update_of_ne hne]
    exact stepPrefix_apply_ge hR i n (Nat.le_of_succ_le hn) a w m (Nat.le_of_succ_le hm)

private lemma stepPrefix_update_ge {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (i : Fin k) :
    ∀ (n : ℕ) (hn : n ≤ i.1) (a : ColorLetter color i) (w : NormalForm color)
      {m : Fin k} (_hm : n ≤ m.1) (v : FreeMonoid (ColorLetter color m)),
      stepPrefix hR i n hn a (Function.update w m v) =
        let res := stepPrefix hR i n hn a w
        (Function.update res.1 m v, res.2)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, hn, a, w, m, hm, v => by
    have hnk : n < k := lt_trans (Nat.lt_succ_self n) (lt_of_le_of_lt hn i.isLt)
    have hne : m ≠ ⟨n, hnk⟩ := by
      intro h; subst h; exact Nat.lt_irrefl n hm
    have hrec := stepPrefix_update_ge hR i n (Nat.le_of_succ_le hn) a w (Nat.le_of_succ_le hm) v
    simp only [stepPrefix, hrec]
    rw [Function.update_of_ne hne.symm, Function.update_comm hne]

private lemma stepPrefix_comm_of_lt {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R)
    {i j : Fin k} (hij : i < j) :
    ∀ (n : ℕ) (hni : n ≤ i.1) (a : ColorLetter color i) (b : ColorLetter color j)
      (w : NormalForm color),
      let b' := (extractSwap hR (Fin.ne_of_lt hij) a b).1
      let a' := (extractSwap hR (Fin.ne_of_lt hij) a b).2
      let p₁ := stepPrefix hR j n (le_trans hni (le_of_lt hij)) b w
      let p₂ := stepPrefix hR i n hni a p₁.1
      let q₁ := stepPrefix hR i n hni a' w
      let q₂ := stepPrefix hR j n (le_trans hni (le_of_lt hij)) b' q₁.1
      p₂.1 = q₂.1 ∧ (q₂.2, q₁.2) = extractSwap hR (Fin.ne_of_lt hij) p₂.2 p₁.2
  | 0, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, hni, a, b, w => by
    have ih := stepPrefix_comm_of_lt hR hA hij n (Nat.le_of_succ_le hni) a b w
    dsimp only at ih
    rcases ih with ⟨hw_eq, hpair_eq⟩
    let l : Fin k := ⟨n, lt_trans (Nat.lt_succ_self n) (lt_of_le_of_lt hni i.isLt)⟩
    have hil : i ≠ l := Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hni)
    have hjl : j ≠ l := Fin.ne_of_gt (lt_trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hni) hij)
    let p₁ := stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij)) b w
    let q₁ := stepPrefix hR i n (Nat.le_of_succ_le hni)
      (extractSwap hR (Fin.ne_of_lt hij) a b).2 w
    have hp₁l : p₁.1 l = w l := stepPrefix_apply_ge hR j n _ b w l (le_refl n)
    have hq₁l : q₁.1 l = w l := stepPrefix_apply_ge hR i n _ _ w l (le_refl n)
    have hpush_p : (stepPrefix hR i n (Nat.le_of_succ_le hni) a
        (Function.update p₁.1 l (FreeMonoid.ofList (pushList hR hjl p₁.2 (p₁.1 l).toList).1))).1 =
        Function.update (stepPrefix hR i n (Nat.le_of_succ_le hni) a p₁.1).1 l
          (FreeMonoid.ofList (pushList hR hjl p₁.2 (w l).toList).1) := by
      rw [stepPrefix_update_ge hR i n _ a p₁.1 (le_refl n), hp₁l]
    have hpush_p2 : (stepPrefix hR i n (Nat.le_of_succ_le hni) a
        (Function.update p₁.1 l (FreeMonoid.ofList (pushList hR hjl p₁.2 (p₁.1 l).toList).1))).2 =
        (stepPrefix hR i n (Nat.le_of_succ_le hni) a p₁.1).2 := by
      rw [stepPrefix_update_ge hR i n _ a p₁.1 (le_refl n)]
    have hpush_q : (stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
        (extractSwap hR (Fin.ne_of_lt hij) a b).1
        (Function.update q₁.1 l (FreeMonoid.ofList (pushList hR hil q₁.2 (q₁.1 l).toList).1))).1 =
        Function.update (stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
          (extractSwap hR (Fin.ne_of_lt hij) a b).1 q₁.1).1 l
          (FreeMonoid.ofList (pushList hR hil q₁.2 (w l).toList).1) := by
      rw [stepPrefix_update_ge hR j n _ _ q₁.1 (le_refl n), hq₁l]
    have hpush_q2 : (stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
        (extractSwap hR (Fin.ne_of_lt hij) a b).1
        (Function.update q₁.1 l (FreeMonoid.ofList (pushList hR hil q₁.2 (q₁.1 l).toList).1))).2 =
        (stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
          (extractSwap hR (Fin.ne_of_lt hij) a b).1 q₁.1).2 := by
      rw [stepPrefix_update_ge hR j n _ _ q₁.1 (le_refl n)]
    let p₂ := stepPrefix hR i n (Nat.le_of_succ_le hni) a p₁.1
    let q₂ := stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
      (extractSwap hR (Fin.ne_of_lt hij) a b).1 q₁.1
    have hp₂l : p₂.1 l = p₁.1 l := stepPrefix_apply_ge hR i n _ a p₁.1 l (le_refl n)
    have hq₂l : q₂.1 l = q₁.1 l := stepPrefix_apply_ge hR j n _ _ q₁.1 l (le_refl n)
    have hp_updl : Function.update p₂.1 l
        (FreeMonoid.ofList (pushList hR hjl p₁.2 (w l).toList).1) l =
        FreeMonoid.ofList (pushList hR hjl p₁.2 (w l).toList).1 :=
      Function.update_self _ _ _
    have hq_updl : Function.update q₂.1 l
        (FreeMonoid.ofList (pushList hR hil q₁.2 (w l).toList).1) l =
        FreeMonoid.ofList (pushList hR hil q₁.2 (w l).toList).1 :=
      Function.update_self _ _ _
    have hpa := pushList_assoc hR hA (Fin.ne_of_lt hij) hil hjl p₂.2 p₁.2 (w l).toList
    rw [← hpair_eq] at hpa
    dsimp only at hpa
    rcases hpa with ⟨hlist_eq, hpair'⟩
    refine ⟨?_, ?_⟩
    · simp only [stepPrefix]
      change Function.update (stepPrefix hR i n (Nat.le_of_succ_le hni) a
          (Function.update p₁.1 l
            (FreeMonoid.ofList (pushList hR hjl p₁.2 (p₁.1 l).toList).1))).1 l
          (FreeMonoid.ofList (pushList hR hil
            (stepPrefix hR i n (Nat.le_of_succ_le hni) a
              (Function.update p₁.1 l
                (FreeMonoid.ofList (pushList hR hjl p₁.2 (p₁.1 l).toList).1))).2
            ((stepPrefix hR i n (Nat.le_of_succ_le hni) a
              (Function.update p₁.1 l
                (FreeMonoid.ofList (pushList hR hjl p₁.2 (p₁.1 l).toList).1))).1 l).toList).1) =
        Function.update (stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
            (extractSwap hR (Fin.ne_of_lt hij) a b).1
            (Function.update q₁.1 l
              (FreeMonoid.ofList (pushList hR hil q₁.2 (q₁.1 l).toList).1))).1 l
          (FreeMonoid.ofList (pushList hR hjl
            (stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
              (extractSwap hR (Fin.ne_of_lt hij) a b).1
              (Function.update q₁.1 l
                (FreeMonoid.ofList (pushList hR hil q₁.2 (q₁.1 l).toList).1))).2
            ((stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
              (extractSwap hR (Fin.ne_of_lt hij) a b).1
              (Function.update q₁.1 l
                (FreeMonoid.ofList (pushList hR hil q₁.2 (q₁.1 l).toList).1))).1
              l).toList).1)
      rw [hpush_p, hpush_p2, hpush_q, hpush_q2]
      change Function.update (Function.update p₂.1 l _) l (FreeMonoid.ofList (pushList hR hil p₂.2
          ((Function.update p₂.1 l _ l).toList)).1) =
        Function.update (Function.update q₂.1 l _) l (FreeMonoid.ofList (pushList hR hjl q₂.2
          ((Function.update q₂.1 l _ l).toList)).1)
      rw [hp_updl, hq_updl, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList,
        Function.update_idem, Function.update_idem, hlist_eq, hw_eq]
    · simp only [stepPrefix]
      change ((pushList hR hjl
          (stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
            (extractSwap hR (Fin.ne_of_lt hij) a b).1
            (Function.update q₁.1 l
              (FreeMonoid.ofList (pushList hR hil q₁.2 (q₁.1 l).toList).1))).2
          ((stepPrefix hR j n (le_trans (Nat.le_of_succ_le hni) (le_of_lt hij))
            (extractSwap hR (Fin.ne_of_lt hij) a b).1
            (Function.update q₁.1 l
              (FreeMonoid.ofList (pushList hR hil q₁.2 (q₁.1 l).toList).1))).1 l).toList).2,
        (pushList hR hil q₁.2 (q₁.1 l).toList).2) =
        extractSwap hR (Fin.ne_of_lt hij)
          (pushList hR hil
            (stepPrefix hR i n (Nat.le_of_succ_le hni) a
              (Function.update p₁.1 l
                (FreeMonoid.ofList (pushList hR hjl p₁.2 (p₁.1 l).toList).1))).2
            ((stepPrefix hR i n (Nat.le_of_succ_le hni) a
              (Function.update p₁.1 l
                (FreeMonoid.ofList (pushList hR hjl p₁.2 (p₁.1 l).toList).1))).1 l).toList).2
          (pushList hR hjl p₁.2 (p₁.1 l).toList).2
      rw [hpush_p, hpush_p2, hpush_q, hpush_q2, hp₁l, hq₁l]
      change ((pushList hR hjl q₂.2 ((Function.update q₂.1 l _ l).toList)).2,
          (pushList hR hil q₁.2 (w l).toList).2) =
        extractSwap hR (Fin.ne_of_lt hij)
          (pushList hR hil p₂.2 ((Function.update p₂.1 l _ l).toList)).2
          (pushList hR hjl p₁.2 (w l).toList).2
      rw [hp_updl, hq_updl, FreeMonoid.toList_ofList, FreeMonoid.toList_ofList]
      exact hpair'

private lemma stepPrefix_inj {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (i : Fin k) :
    ∀ (n : ℕ) (hn : n ≤ i.1) {a₁ a₂ : ColorLetter color i} {w₁ w₂ : NormalForm color},
      (∀ m : Fin k, m.1 < n →
        (stepPrefix hR i n hn a₁ w₁).1 m = (stepPrefix hR i n hn a₂ w₂).1 m) →
      (stepPrefix hR i n hn a₁ w₁).2 = (stepPrefix hR i n hn a₂ w₂).2 →
      a₁ = a₂ ∧ ∀ m : Fin k, m.1 < n → w₁ m = w₂ m
  | 0, _, a₁, a₂, w₁, w₂, _, ha => ⟨ha, fun m hm ↦ absurd hm (Nat.not_lt_zero m.1)⟩
  | n + 1, hn, a₁, a₂, w₁, w₂, hw, ha => by
    let j : Fin k := ⟨n, lt_trans (Nat.lt_succ_self n) (lt_of_le_of_lt hn i.isLt)⟩
    let hji : i ≠ j := Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
    have hj_eq : (stepPrefix hR i (n + 1) hn a₁ w₁).1 j =
        (stepPrefix hR i (n + 1) hn a₂ w₂).1 j := hw j (Nat.lt_succ_self n)
    simp only [stepPrefix] at hj_eq ha
    change Function.update (stepPrefix hR i n (Nat.le_of_succ_le hn) a₁ w₁).1 j
        (FreeMonoid.ofList (pushList hR hji (stepPrefix hR i n _ a₁ w₁).2
          ((stepPrefix hR i n _ a₁ w₁).1 j).toList).1) j =
      Function.update (stepPrefix hR i n (Nat.le_of_succ_le hn) a₂ w₂).1 j
        (FreeMonoid.ofList (pushList hR hji (stepPrefix hR i n _ a₂ w₂).2
          ((stepPrefix hR i n _ a₂ w₂).1 j).toList).1) j at hj_eq
    rw [Function.update_self, Function.update_self] at hj_eq
    have hlist := FreeMonoid.toListEquiv.symm.injective hj_eq
    have hp := pushList_inj hR hji (Prod.ext hlist ha)
    have hw_n : (stepPrefix hR i n (Nat.le_of_succ_le hn) a₁ w₁).1 j =
        (stepPrefix hR i n (Nat.le_of_succ_le hn) a₂ w₂).1 j :=
      FreeMonoid.toListEquiv.injective hp.2
    rw [stepPrefix_apply_ge hR i n _ a₁ w₁ j (le_refl n),
      stepPrefix_apply_ge hR i n _ a₂ w₂ j (le_refl n)] at hw_n
    have hw_lt : ∀ m : Fin k, m.1 < n →
        (stepPrefix hR i n (Nat.le_of_succ_le hn) a₁ w₁).1 m =
          (stepPrefix hR i n (Nat.le_of_succ_le hn) a₂ w₂).1 m := fun m hm ↦ by
      have hne : m ≠ j := Fin.ne_of_lt hm
      have hmw := hw m (Nat.lt_succ_of_lt hm)
      simp only [stepPrefix] at hmw
      change Function.update (stepPrefix hR i n (Nat.le_of_succ_le hn) a₁ w₁).1 j _ m =
        Function.update (stepPrefix hR i n (Nat.le_of_succ_le hn) a₂ w₂).1 j _ m at hmw
      rw [Function.update_of_ne hne, Function.update_of_ne hne] at hmw
      exact hmw
    obtain ⟨ha_eq, hw_prev⟩ := stepPrefix_inj hR i n (Nat.le_of_succ_le hn) hw_lt hp.1
    refine ⟨ha_eq, fun m hm ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | hm'
    · exact hw_prev m hm'
    · have : m = j := Fin.ext hm'; subst this; exact hw_n

/-- Left action of a generator `x : X` on normal forms in $X_1^* \cdots X_k^*$. -/
noncomputable def actLetter {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (x : X) (w : NormalForm color) : NormalForm color :=
  let i := color x
  let res := stepPrefix hR i i.1 (le_refl i.1) ⟨x, rfl⟩ w
  Function.update res.1 i (FreeMonoid.of res.2 * res.1 i)

private lemma actLetter_apply_gt {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (x : X) (w : NormalForm color) {m : Fin k} (hm : color x < m) :
    actLetter hR x w m = w m := by
  simp only [actLetter]
  rw [Function.update_of_ne (Fin.ne_of_gt hm)]
  exact stepPrefix_apply_ge hR (color x) (color x).1 (le_refl _) ⟨x, rfl⟩ w m (le_of_lt hm)

private lemma actLetter_apply_self {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (x : X) (w : NormalForm color) :
    actLetter hR x w (color x) =
      FreeMonoid.of (stepPrefix hR (color x) (color x).1 (le_refl _) ⟨x, rfl⟩ w).2 *
        w (color x) := by
  simp only [actLetter, Function.update_self]
  rw [stepPrefix_apply_ge hR (color x) (color x).1 (le_refl _) ⟨x, rfl⟩ w (color x) (le_refl _)]

private lemma actLetter_apply_lt {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (x : X) (w : NormalForm color) {m : Fin k} (hm : m < color x) :
    actLetter hR x w m =
      (stepPrefix hR (color x) (color x).1 (le_refl _) ⟨x, rfl⟩ w).1 m := by
  simp only [actLetter]
  rw [Function.update_of_ne (Fin.ne_of_lt hm)]

private lemma actLetter_eq_of_color {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {x : X} {i : Fin k} (hx : color x = i) (w : NormalForm color) :
    actLetter hR x w =
      let res := stepPrefix hR i i.1 (le_refl i.1) ⟨x, hx⟩ w
      Function.update res.1 i (FreeMonoid.of res.2 * res.1 i) := by
  subst hx; rfl

/-- Two generators of the same color acting via `actLetter` determine both the letter and the
normal form uniquely. -/
theorem actLetter_inj_same_color {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {x₁ x₂ : X} (hcol : color x₁ = color x₂) {w₁ w₂ : NormalForm color}
    (heq : actLetter hR x₁ w₁ = actLetter hR x₂ w₂) :
    x₁ = x₂ ∧ w₁ = w₂ := by
  let i := color x₁
  have hi2 : color x₂ = i := hcol.symm
  let x₂' : ColorLetter color i := ⟨x₂, hi2⟩
  have hact₂ := actLetter_eq_of_color hR hi2 w₂
  have hi_eq := congrFun heq i
  rw [actLetter_apply_self] at hi_eq
  have hi_eq₂ : FreeMonoid.of (stepPrefix hR i i.1 (le_refl _) ⟨x₁, rfl⟩ w₁).2 * w₁ i =
      FreeMonoid.of (stepPrefix hR i i.1 (le_refl _) x₂' w₂).2 * w₂ i := by
    rw [hi_eq, hact₂, Function.update_self, stepPrefix_apply_ge hR i i.1 (le_refl _) x₂' w₂ i
      (le_refl _)]
  have hlist_i := congrArg FreeMonoid.toList hi_eq₂
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
    List.cons.injEq] at hlist_i
  have ha_step := hlist_i.1
  have hwi_eq : w₁ i = w₂ i := FreeMonoid.ext hlist_i.2
  have hw_lt : ∀ m : Fin k, m.1 < i.1 →
      (stepPrefix hR i i.1 (le_refl _) ⟨x₁, rfl⟩ w₁).1 m =
        (stepPrefix hR i i.1 (le_refl _) x₂' w₂).1 m := fun m hm ↦ by
    have hm_eq := congrFun heq m
    rw [actLetter_apply_lt hR x₁ w₁ hm] at hm_eq
    have hne : m ≠ i := Fin.ne_of_lt hm
    simpa [hact₂, Function.update_of_ne hne] using hm_eq
  obtain ⟨hx_sub, hw_prev⟩ := stepPrefix_inj hR i i.1 (le_refl _) hw_lt ha_step
  refine ⟨congrArg Subtype.val hx_sub, funext fun m ↦ ?_⟩
  rcases lt_trichotomy m i with hlt | rfl | hgt
  · exact hw_prev m hlt
  · exact hwi_eq
  · have hm_eq := congrFun heq m
    rw [actLetter_apply_gt hR x₁ w₁ hgt] at hm_eq
    have hm_gt₂ : color x₂ < m := hi2.symm ▸ hgt
    rw [actLetter_apply_gt hR x₂ w₂ hm_gt₂] at hm_eq
    exact hm_eq

private lemma actLetter_comm_of_lt {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R)
    {a b b' a' : X} (hab : color a < color b)
    (ha' : color a' = color a) (hb' : color b' = color b)
    (hrel : R (FreeMonoid.of a * FreeMonoid.of b) (FreeMonoid.of b' * FreeMonoid.of a'))
    (w : NormalForm color) :
    actLetter hR a (actLetter hR b w) = actLetter hR b' (actLetter hR a' w) := by
  let i := color a
  let j := color b
  let a₀ : ColorLetter color i := ⟨a, rfl⟩
  let b₀ : ColorLetter color j := ⟨b, rfl⟩
  let b'₀ : ColorLetter color j := ⟨b', hb'⟩
  let a'₀ : ColorLetter color i := ⟨a', ha'⟩
  have hsw := extractSwap_eq_of_rel hR (Fin.ne_of_lt hab) (a := a₀) (b := b₀) (b' := b'₀)
    (a' := a'₀) hrel
  have hcomm := stepPrefix_comm_of_lt hR hA hab i.1 (le_refl i.1) a₀ b₀ w
  rw [← hsw] at hcomm
  dsimp only at hcomm
  rcases hcomm with ⟨hw_eq, hpair⟩
  let p₁ := stepPrefix hR j i.1 (le_of_lt hab) b₀ w
  let p₂ := stepPrefix hR i i.1 (le_refl i.1) a₀ p₁.1
  let q₁ := stepPrefix hR i i.1 (le_refl i.1) a'₀ w
  let q₂ := stepPrefix hR j i.1 (le_of_lt hab) b'₀ q₁.1
  have hlift : ∀ (n : ℕ) (hnj : n ≤ j.1) (hni : i.1 < n),
      let r1 := stepPrefix hR j n hnj b₀ w
      let r2 := stepPrefix hR j n hnj b'₀
        (Function.update q₁.1 i (FreeMonoid.of q₁.2 * q₁.1 i))
      r2.2 = r1.2 ∧
      r2.1 i = FreeMonoid.of p₂.2 * r1.1 i ∧
      (∀ m : Fin k, m.1 < i.1 → r2.1 m = q₂.1 m) ∧
      (∀ m : Fin k, i.1 < m.1 → r2.1 m = r1.1 m) := by
    intro n
    induction n with
    | zero => intro _ hni; exact absurd hni (Nat.not_lt_zero _)
    | succ n ih =>
      intro hnj hni
      rcases Nat.lt_succ_iff_lt_or_eq.mp hni with hlt | heq
      · obtain ⟨hr2, hri, hlt_i, hgt_i⟩ := ih (Nat.le_of_succ_le hnj) hlt
        let l : Fin k := ⟨n, lt_trans (Nat.lt_succ_self n) (lt_of_le_of_lt hnj j.isLt)⟩
        have hli : i.1 < l.1 := hlt
        have hl_ne_i : l ≠ i := Fin.ne_of_gt hlt
        have hwl1 : (stepPrefix hR j n (Nat.le_of_succ_le hnj) b₀ w).1 l = w l :=
          stepPrefix_apply_ge hR j n _ b₀ w l (le_refl n)
        have hwl2 : (stepPrefix hR j n (Nat.le_of_succ_le hnj) b'₀
            (Function.update q₁.1 i (FreeMonoid.of q₁.2 * q₁.1 i))).1 l = w l := by
          rw [hgt_i l hli, hwl1]
        simp only [stepPrefix]
        refine ⟨?_, ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
        · rw [hr2, hwl1, hwl2]
        · rw [Function.update_of_ne hl_ne_i.symm, Function.update_of_ne hl_ne_i.symm, hri]
        · have hml : m ≠ l := Fin.ne_of_lt (lt_trans hm hlt)
          rw [Function.update_of_ne hml]
          exact hlt_i m hm
        · by_cases hm_eq : m = l
          · subst hm_eq
            rw [Function.update_self, Function.update_self, hr2, hwl1, hwl2]
          · rw [Function.update_of_ne hm_eq, Function.update_of_ne hm_eq]
            exact hgt_i m hm
      · subst heq
        have hjl : j ≠ i := Fin.ne_of_gt hab
        have hq₁_upd : stepPrefix hR j i.1 (le_of_lt hab) b'₀
            (Function.update q₁.1 i (FreeMonoid.of q₁.2 * q₁.1 i)) =
            (Function.update q₂.1 i (FreeMonoid.of q₁.2 * q₁.1 i), q₂.2) :=
          stepPrefix_update_ge hR j i.1 (le_of_lt hab) b'₀ q₁.1 (le_refl i.1) _
        have hqi : q₁.1 i = w i := stepPrefix_apply_ge hR i i.1 (le_refl _) a'₀ w i (le_refl _)
        have hpi : p₁.1 i = w i := stepPrefix_apply_ge hR j i.1 (le_of_lt hab) b₀ w i (le_refl _)
        have hpair' : (q₂.2, q₁.2) = extractSwap hR (Fin.ne_of_lt hab) p₂.2 p₁.2 := hpair
        have hpush_i : pushList hR hjl q₂.2 (FreeMonoid.of q₁.2 * w i).toList =
            (p₂.2 :: (pushList hR hjl p₁.2 (w i).toList).1,
              (pushList hR hjl p₁.2 (w i).toList).2) := by
          rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append]
          simp only [pushList]
          have hinv : extractSwap hR hjl q₂.2 q₁.2 = (p₂.2, p₁.2) := by
            have hc := congrArg (fun p ↦ extractSwap hR hjl p.1 p.2) hpair'
            simpa only [extractSwap_invol] using hc
          rw [hinv]
        simp only [stepPrefix]
        change let r1 := stepPrefix hR j i.1 (le_of_lt hab) b₀ w
          let r2 := stepPrefix hR j i.1 (le_of_lt hab) b'₀
            (Function.update q₁.1 i (FreeMonoid.of q₁.2 * q₁.1 i))
          let qi1 := pushList hR hjl r1.2 (r1.1 i).toList
          let qi2 := pushList hR hjl r2.2 (r2.1 i).toList
          qi2.2 = qi1.2 ∧
          Function.update r2.1 i (FreeMonoid.ofList qi2.1) i =
            FreeMonoid.of p₂.2 * Function.update r1.1 i (FreeMonoid.ofList qi1.1) i ∧
          (∀ m : Fin k, m.1 < i.1 →
            Function.update r2.1 i (FreeMonoid.ofList qi2.1) m = q₂.1 m) ∧
          (∀ m : Fin k, i.1 < m.1 →
            Function.update r2.1 i (FreeMonoid.ofList qi2.1) m =
              Function.update r1.1 i (FreeMonoid.ofList qi1.1) m)
        rw [hq₁_upd]
        dsimp only
        rw [Function.update_self, hqi, hpi, hpush_i]
        refine ⟨rfl, ?_, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
        · simp [FreeMonoid.ofList_cons]; rfl
        · rw [Function.update_of_ne (Fin.ne_of_lt hm),
            Function.update_of_ne (Fin.ne_of_lt hm)]
        · rw [Function.update_of_ne (Fin.ne_of_gt hm),
            Function.update_of_ne (Fin.ne_of_gt hm),
            Function.update_of_ne (Fin.ne_of_gt hm),
            stepPrefix_apply_ge hR j i.1 _ b'₀ q₁.1 m (le_of_lt hm),
            stepPrefix_apply_ge hR i i.1 _ a'₀ w m (le_of_lt hm),
            stepPrefix_apply_ge hR j i.1 _ b₀ w m (le_of_lt hm)]
  let wb := actLetter hR b w
  have hwb_lt : ∀ m : Fin k, m.1 < j.1 →
      wb m = (stepPrefix hR j j.1 (le_refl _) b₀ w).1 m := fun m hm ↦
    actLetter_apply_lt hR b w hm
  have hp₁_eq : ∀ l : Fin k, l.1 < i.1 → wb l = p₁.1 l := fun l hli ↦ by
    rw [hwb_lt l (lt_trans hli hab)]
    have hstable : ∀ (m : ℕ) (hmj : m ≤ j.1) (hmi : i.1 ≤ m),
        (stepPrefix hR j m hmj b₀ w).1 l = p₁.1 l := by
      intro m
      induction m with
      | zero => intro _ hmi; omega
      | succ m ihm =>
        intro hmj hmi
        rcases eq_or_lt_of_le hmi with heq | hlt_m
        · have hcast : ∀ (m' : ℕ) (hm' : m' ≤ j.1), m' = i.1 →
              (stepPrefix hR j m' hm' b₀ w).1 l = p₁.1 l := by
            rintro _ _ rfl; rfl
          exact hcast (m + 1) hmj heq.symm
        · have hne : l ≠ ⟨m, lt_trans (Nat.lt_succ_self m) (lt_of_le_of_lt hmj j.isLt)⟩ :=
            Fin.ne_of_lt (show l.1 < m from lt_of_lt_of_le hli (Nat.lt_succ_iff.mp hlt_m))
          simp only [stepPrefix, Function.update_of_ne hne]
          exact ihm (Nat.le_of_succ_le hmj) (Nat.lt_succ_iff.mp hlt_m)
    exact hstable j.1 (le_refl _) (le_of_lt hab)
  have hstep_wb : ∀ (n : ℕ) (hn : n ≤ i.1),
      (∀ m : Fin k, m.1 < n →
        (stepPrefix hR i n hn a₀ wb).1 m = (stepPrefix hR i n hn a₀ p₁.1).1 m) ∧
      (stepPrefix hR i n hn a₀ wb).2 = (stepPrefix hR i n hn a₀ p₁.1).2 := by
    intro n hn
    induction n with
    | zero => exact ⟨fun m hm ↦ absurd hm (Nat.not_lt_zero _), rfl⟩
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hn)
      let l : Fin k := ⟨n, lt_trans (Nat.lt_succ_self n) (lt_of_le_of_lt hn i.isLt)⟩
      have hl1 : (stepPrefix hR i n (Nat.le_of_succ_le hn) a₀ wb).1 l = wb l :=
        stepPrefix_apply_ge hR i n _ a₀ wb l (le_refl n)
      have hl2 : (stepPrefix hR i n (Nat.le_of_succ_le hn) a₀ p₁.1).1 l = p₁.1 l :=
        stepPrefix_apply_ge hR i n _ a₀ p₁.1 l (le_refl n)
      have hwl : wb l = p₁.1 l := hp₁_eq l (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
      have hq : pushList hR (Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn))
            (stepPrefix hR i n (Nat.le_of_succ_le hn) a₀ wb).2
            ((stepPrefix hR i n (Nat.le_of_succ_le hn) a₀ wb).1 l).toList =
          pushList hR (Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn))
            (stepPrefix hR i n (Nat.le_of_succ_le hn) a₀ p₁.1).2
            ((stepPrefix hR i n (Nat.le_of_succ_le hn) a₀ p₁.1).1 l).toList := by
        rw [ih2, hl1, hl2, hwl]
      refine ⟨fun m hm ↦ ?_, ?_⟩
      · simp only [stepPrefix]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm' | hm'
        · have hne : m ≠ l := Fin.ne_of_lt hm'
          rw [Function.update_of_ne hne, Function.update_of_ne hne]
          exact ih1 m hm'
        · have hml : m = l := Fin.ext hm'
          subst hml
          rw [Function.update_self, Function.update_self]
          exact congrArg FreeMonoid.ofList (congrArg Prod.fst hq)
      · simp only [stepPrefix]
        exact congrArg Prod.snd hq
  obtain ⟨hstep_lt, hstep_snd⟩ := hstep_wb i.1 (le_refl _)
  have hact_a' : actLetter hR a' w =
      Function.update q₁.1 i (FreeMonoid.of q₁.2 * q₁.1 i) :=
    actLetter_eq_of_color hR ha' w
  have hact_b' : actLetter hR b' (actLetter hR a' w) =
      let res := stepPrefix hR j j.1 (le_refl _) b'₀
        (Function.update q₁.1 i (FreeMonoid.of q₁.2 * q₁.1 i))
      Function.update res.1 j (FreeMonoid.of res.2 * res.1 j) := by
    rw [actLetter_eq_of_color hR hb', hact_a']
  have hlift_j := hlift j.1 (le_refl _) hab
  dsimp only at hlift_j
  rcases hlift_j with ⟨hr2, hri, hlt_i, hgt_i⟩
  ext m : 1
  rcases lt_trichotomy m i with hmi | rfl | hmi
  · rw [actLetter_apply_lt hR a wb hmi, hstep_lt m hmi, hact_b',
      Function.update_of_ne (Fin.ne_of_lt (lt_trans hmi hab)), hlt_i m hmi, ← hw_eq]
  · rw [actLetter_apply_self, hstep_snd, hact_b',
      Function.update_of_ne (Fin.ne_of_lt hab), hri]
    change FreeMonoid.of p₂.2 * wb i = _
    rw [hwb_lt i hab]
  · rw [actLetter_apply_gt hR a wb hmi, hact_b']
    rcases lt_trichotomy m j with hmj | rfl | hmj
    · rw [hwb_lt m hmj, Function.update_of_ne (Fin.ne_of_lt hmj), hgt_i m hmi]
    · rw [Function.update_self, hr2, stepPrefix_apply_ge hR j j.1 _ b'₀ _ j (le_refl _),
        Function.update_of_ne (Fin.ne_of_gt hmi),
        stepPrefix_apply_ge hR i i.1 _ a'₀ w j (le_of_lt hmi)]
      dsimp only [wb]
      rw [actLetter_apply_self]
    · rw [Function.update_of_ne (Fin.ne_of_gt hmj),
        stepPrefix_apply_ge hR j j.1 _ b'₀ _ m (le_of_lt hmj),
        Function.update_of_ne (Fin.ne_of_gt hmi),
        stepPrefix_apply_ge hR i i.1 _ a'₀ w m (le_of_lt hmi)]
      dsimp only [wb]
      rw [actLetter_apply_gt hR b w hmj]

private structure NFEnd {k : ℕ} {X : Type u} (color : X → Fin k) where
  toFun : NormalForm color → NormalForm color

private instance {k : ℕ} {X : Type u} (color : X → Fin k) : Monoid (NFEnd color) where
  one := ⟨id⟩
  mul f g := ⟨f.toFun ∘ g.toFun⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

private lemma actLetter_comm {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R)
    {u v : FreeMonoid X} (huv : R u v) :
    (FreeMonoid.lift (fun x ↦ (⟨actLetter hR x⟩ : NFEnd color)) u) =
      (FreeMonoid.lift (fun x ↦ (⟨actLetter hR x⟩ : NFEnd color)) v) := by
  obtain ⟨a, b, b', a', hab, ha', hb', rfl, rfl⟩ := hR.1 u v huv
  have hfn : ∀ w : NormalForm color,
      (FreeMonoid.lift (fun x ↦ (⟨actLetter hR x⟩ : NFEnd color))
        (FreeMonoid.of a * FreeMonoid.of b)).toFun w =
      (FreeMonoid.lift (fun x ↦ (⟨actLetter hR x⟩ : NFEnd color))
        (FreeMonoid.of b' * FreeMonoid.of a')).toFun w := fun w ↦ by
    simp only [map_mul, FreeMonoid.lift_eval_of]
    change actLetter hR a (actLetter hR b w) = actLetter hR b' (actLetter hR a' w)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact actLetter_comm_of_lt hR hA hlt ha' hb' huv w
    · exact (actLetter_comm_of_lt hR hA (by rw [hb', ha']; exact hgt)
        hb'.symm ha'.symm (hR.2.1 _ _ huv) w).symm
  cases h1 : FreeMonoid.lift (fun x ↦ (⟨actLetter hR x⟩ : NFEnd color))
      (FreeMonoid.of a * FreeMonoid.of b) with
  | mk f1 =>
    cases h2 : FreeMonoid.lift (fun x ↦ (⟨actLetter hR x⟩ : NFEnd color))
        (FreeMonoid.of b' * FreeMonoid.of a') with
    | mk f2 =>
      congr 1
      funext w
      simpa [h1, h2] using hfn w

private noncomputable def normalFormHom {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) :
    SquarePresentedMonoid color R →* NFEnd color :=
  PresentedMonoid.lift (fun x ↦ ⟨actLetter hR x⟩) fun _ _ huv ↦ actLetter_comm hR hA huv

/-- Canonical normal form associated to an element of `SquarePresentedMonoid color R`. -/
noncomputable def evalNF {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) (s : SquarePresentedMonoid color R) :
    NormalForm color :=
  (normalFormHom hR hA s).toFun (fun _ ↦ 1)

/-- Action of left-multiplying by a generator on `evalNF`. -/
@[simp, grind =]
theorem evalNF_squareOf_mul {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) (x : X) (s : SquarePresentedMonoid color R) :
    evalNF hR hA (squareOf color R x * s) = actLetter hR x (evalNF hR hA s) := by
  simp only [evalNF, map_mul]
  rfl

/-- Evaluate a `NormalForm color` as an element of `SquarePresentedMonoid color R`. -/
@[expose] def canonWord {k : ℕ} {X : Type u} {color : X → Fin k}
    (R : FreeMonoid X → FreeMonoid X → Prop) (w : NormalForm color) :
    SquarePresentedMonoid color R :=
  ((List.finRange k).map fun i ↦ evalColorWord R (w i)).prod

lemma canonWord_def {k : ℕ} {X : Type u} {color : X → Fin k}
    (R : FreeMonoid X → FreeMonoid X → Prop) (w : NormalForm color) :
    canonWord R w = ((List.finRange k).map fun i ↦ evalColorWord R (w i)).prod := rfl

theorem canonWord_eq_one_of {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} {w : NormalForm color}
    (hw : ∀ i : Fin k, w i = 1) :
    canonWord R w = 1 := by
  simp [canonWord, hw]

private lemma list_finRange_take_succ {k n : ℕ} (hn : n < k) :
    (List.finRange k).take (n + 1) = (List.finRange k).take n ++ [⟨n, hn⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hn]), Option.toList_some,
    List.getElem_finRange]
  simp

private lemma list_finRange_split {k : ℕ} (i : Fin k) :
    List.finRange k = (List.finRange k).take i.1 ++ i :: (List.finRange k).drop (i.1 + 1) := by
  have h1 := (List.take_append_drop i.1 (List.finRange k)).symm
  have hdrop : (List.finRange k).drop i.1 = i :: (List.finRange k).drop (i.1 + 1) := by
    have hcons := List.cons_getElem_drop_succ (l := List.finRange k) (n := i.1) (h := by simp)
    rw [← hcons]
    congr 1
    exact Fin.ext (by simp)
  rw [hdrop] at h1
  exact h1

private lemma squareOf_mul_canonWord {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (a : X) (w : NormalForm color) :
    squareOf color R a * canonWord R w = canonWord R (actLetter hR a w) := by
  let i := color a
  let a₀ : ColorLetter color i := ⟨a, rfl⟩
  have hprefix : ∀ (n : ℕ) (hn : n ≤ i.1),
      squareOf color R a * (((List.finRange k).take n).map fun l ↦ evalColorWord R (w l)).prod =
        (((List.finRange k).take n).map fun l ↦
          evalColorWord R ((stepPrefix hR i n hn a₀ w).1 l)).prod *
          squareOf color R (stepPrefix hR i n hn a₀ w).2.1 := by
    intro n hn
    induction n with
    | zero => simp [stepPrefix]; rfl
    | succ n ih =>
      have hn' : n ≤ i.1 := Nat.le_of_succ_le hn
      have hnk : n < k := lt_of_lt_of_le (Nat.lt_succ_self n) (le_trans hn (Nat.le_of_lt i.2))
      let j : Fin k := ⟨n, hnk⟩
      have hji : i ≠ j := Fin.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
      rw [list_finRange_take_succ hnk]
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
        ← mul_assoc, ih hn', mul_assoc]
      have hwj : (stepPrefix hR i n hn' a₀ w).1 j = w j :=
        stepPrefix_apply_ge hR i n hn' a₀ w j (le_refl n)
      have hpush := mul_evalColorWord_pushList hR hji (stepPrefix hR i n hn' a₀ w).2 (w j).toList
      rw [FreeMonoid.ofList_toList] at hpush
      have hstep : stepPrefix hR i (n + 1) hn a₀ w =
          (Function.update (stepPrefix hR i n hn' a₀ w).1 j
            (FreeMonoid.ofList (pushList hR hji (stepPrefix hR i n hn' a₀ w).2 (w j).toList).1),
          (pushList hR hji (stepPrefix hR i n hn' a₀ w).2 (w j).toList).2) := by
        simp only [stepPrefix]
        rw [show (stepPrefix hR i n hn' a₀ w).1 j = w j from hwj]
      rw [hpush, ← mul_assoc, hstep]
      dsimp only
      refine congrArg₂ (· * ·) ?_ rfl
      congr 1
      · apply congrArg List.prod
        refine List.map_congr_left fun m hm ↦ ?_
        have hm_lt : m.1 < n := by
          obtain ⟨idx, hidx, hget⟩ := List.mem_take_iff_getElem.mp hm
          simp only [List.getElem_finRange] at hget
          have hidx_n : idx < n := (Nat.lt_min.mp hidx).1
          rw [← hget]; exact hidx_n
        exact congrArg (evalColorWord R)
          (Function.update_of_ne (Fin.ne_of_lt (show m < j from hm_lt)) _ _).symm
      · rw [Function.update_self]
  have hlt_eq : ((List.finRange k).take i.1).map (fun l ↦ evalColorWord R (actLetter hR a w l)) =
      ((List.finRange k).take i.1).map
        (fun l ↦ evalColorWord R ((stepPrefix hR i i.1 (le_refl _) a₀ w).1 l)) := by
    refine List.map_congr_left fun m hm ↦ ?_
    obtain ⟨idx, hidx, hget⟩ := List.mem_take_iff_getElem.mp hm
    simp only [List.getElem_finRange] at hget
    have hm_lt : m < i := by
      have : idx < i.1 := (Nat.lt_min.mp hidx).1
      change m.1 < i.1; rw [← hget]; exact this
    rw [actLetter_apply_lt hR a w hm_lt]
  have hgt_eq :
      ((List.finRange k).drop (i.1 + 1)).map (fun l ↦ evalColorWord R (actLetter hR a w l)) =
        ((List.finRange k).drop (i.1 + 1)).map (fun l ↦ evalColorWord R (w l)) := by
    refine List.map_congr_left fun m hm ↦ ?_
    obtain ⟨idx, _, hget⟩ := List.mem_drop_iff_getElem.mp hm
    simp only [List.getElem_finRange] at hget
    have hm_val : m.1 = i.1 + 1 + idx := (congrArg Fin.val hget).symm
    have hm_gt : i < m := by change i.1 < m.1; omega
    rw [actLetter_apply_gt hR a w hm_gt]
  have hsplit := list_finRange_split i
  let P_pref := (((List.finRange k).take i.1).map fun l ↦
    evalColorWord R ((stepPrefix hR i i.1 (le_refl _) a₀ w).1 l)).prod
  let P_mid := evalColorWord R (w i)
  let P_suf := (((List.finRange k).drop (i.1 + 1)).map fun l ↦ evalColorWord R (w l)).prod
  have hlhs : squareOf color R a * canonWord R w =
      P_pref * ((squareOf color R (stepPrefix hR i i.1 (le_refl _) a₀ w).2.1 * P_mid) * P_suf) := by
    calc squareOf color R a * canonWord R w
        = squareOf color R a * ((((List.finRange k).take i.1).map fun l ↦
            evalColorWord R (w l)).prod * (P_mid * P_suf)) := by
          rw [canonWord]; conv_lhs => rhs; rw [hsplit, List.map_append, List.prod_append,
            List.map_cons, List.prod_cons]
      _ = (squareOf color R a * (((List.finRange k).take i.1).map fun l ↦
            evalColorWord R (w l)).prod) * (P_mid * P_suf) := by rw [← mul_assoc]
      _ = (P_pref * squareOf color R (stepPrefix hR i i.1 (le_refl _) a₀ w).2.1) *
            (P_mid * P_suf) := by rw [hprefix i.1 (le_refl _)]
      _ = P_pref * ((squareOf color R (stepPrefix hR i i.1 (le_refl _) a₀ w).2.1 * P_mid) *
            P_suf) := by simp only [mul_assoc]
  have hrhs : canonWord R (actLetter hR a w) =
      P_pref * (evalColorWord R (actLetter hR a w i) * P_suf) := by
    rw [canonWord]; conv_lhs => rw [hsplit, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, hlt_eq, hgt_eq]
  rw [hlhs, hrhs, actLetter_apply_self]
  simp only [P_mid, evalColorWord_def, map_mul, FreeMonoid.map_of, squareMk_of]
  rfl

/-- Evaluating a canonical normal form recovers the element in `SquarePresentedMonoid`. -/
theorem canonWord_evalNF {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) (s : SquarePresentedMonoid color R) :
    canonWord R (evalNF hR hA s) = s := by
  induction s using PresentedMonoid.inductionOn with
  | h u =>
    induction u using FreeMonoid.mulRecOn with
    | one =>
      simp only [map_one, evalNF]
      have h1 : ∀ l : Fin k, ((normalFormHom hR hA) 1).toFun (fun _ ↦ 1) l = 1 := fun _ ↦ by
        rw [map_one]; rfl
      exact canonWord_eq_one_of h1
    | of_mul a u ih =>
      have hmul : PresentedMonoid.mk R (FreeMonoid.of a * u) =
          squareOf color R a * PresentedMonoid.mk R u := by
        rw [map_mul]; rfl
      rw [hmul, evalNF_squareOf_mul, ← squareOf_mul_canonWord hR a, ih]

/-- Injectivity of `evalNF`. -/
theorem evalNF_injective {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) :
    Function.Injective (evalNF hR hA) := fun s₁ s₂ h ↦ by
  rw [← canonWord_evalNF hR hA s₁, ← canonWord_evalNF hR hA s₂, h]

private lemma normalFormHom_evalColorWord_of_vanish {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) {i : Fin k} (u : FreeMonoid (ColorLetter color i))
    (w : NormalForm color) (hw : ∀ m : Fin k, m < i → w m = 1) :
    (normalFormHom hR hA (evalColorWord R u)).toFun w = Function.update w i (u * w i) := by
  induction u using FreeMonoid.mulRecOn with
  | one =>
    rw [evalColorWord_one, map_one]
    change w = Function.update w i (1 * w i)
    simp
  | of_mul x u ih =>
    have hmul : evalColorWord R (FreeMonoid.of x * u) =
        squareOf color R x.1 * evalColorWord R u := by
      simp [evalColorWord_def, map_mul, squareMk_of]
    rw [hmul, map_mul]
    change (normalFormHom hR hA (squareOf color R x.1)).toFun
      ((normalFormHom hR hA (evalColorWord R u)).toFun w) = _
    rw [ih]
    have hact : (normalFormHom hR hA (squareOf color R x.1)).toFun
        (Function.update w i (u * w i)) = actLetter hR x.1 (Function.update w i (u * w i)) := rfl
    rw [hact, actLetter_eq_of_color hR x.2]
    have hstep : ∀ (n : ℕ) (hn : n ≤ i.1),
        stepPrefix hR i n hn x (Function.update w i (u * w i)) =
          (Function.update w i (u * w i), x) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ihn =>
        have hnk : n < k := lt_trans (Nat.lt_succ_self n) (lt_of_le_of_lt hn i.isLt)
        have hlt : (⟨n, hnk⟩ : Fin k) < i := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn
        have hne : (⟨n, hnk⟩ : Fin k) ≠ i := Fin.ne_of_lt hlt
        simp only [stepPrefix, ihn (Nat.le_of_succ_le hn), Function.update_of_ne hne,
          hw _ hlt, FreeMonoid.toList_one, pushList, FreeMonoid.ofList_nil]
        refine Prod.ext (funext fun m ↦ ?_) rfl
        by_cases hm : m = ⟨n, hnk⟩
        · subst hm; simp [Function.update_of_ne hne, hw _ hlt]
        · simp [Function.update_of_ne hm]
    rw [hstep i.1 (le_refl _)]
    simp [Function.update_idem, mul_assoc]

private lemma normalFormHom_list_of_sorted {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) (w : NormalForm color) :
    ∀ L : List (Fin k), L.Pairwise (· < ·) → (∀ m : Fin k, m ∉ L → w m = 1) →
      (normalFormHom hR hA ((L.map fun i ↦ evalColorWord R (w i)).prod)).toFun (fun _ ↦ 1) = w
  | [], _, hvan => by
    simp only [List.map_nil, List.prod_nil, map_one]
    exact funext fun m ↦ (hvan m (by simp)).symm
  | i :: L, hpair, hvan => by
    rw [List.pairwise_cons] at hpair
    let w' : NormalForm color := Function.update w i 1
    have hw'_van : ∀ m : Fin k, m ∉ L → w' m = 1 := fun m hm ↦ by
      by_cases hmi : m = i
      · subst hmi; simp [w']
      · dsimp only [w']; rw [Function.update_of_ne hmi]; exact hvan m (by simp [hmi, hm])
    have ih := normalFormHom_list_of_sorted hR hA w' L hpair.2 hw'_van
    have hL_eq : (L.map fun j ↦ evalColorWord R (w j)) =
        (L.map fun j ↦ evalColorWord R (w' j)) :=
      List.map_congr_left fun j hj ↦ by
        dsimp only [w']; rw [Function.update_of_ne (Fin.ne_of_gt (hpair.1 j hj))]
    simp only [List.map_cons, List.prod_cons, map_mul]
    change (normalFormHom hR hA (evalColorWord R (w i))).toFun
      ((normalFormHom hR hA ((L.map fun j ↦ evalColorWord R (w j)).prod)).toFun (fun _ ↦ 1)) = w
    rw [hL_eq, ih]
    have hw'_lt : ∀ m : Fin k, m < i → w' m = 1 := fun m hm ↦ by
      have hmL : m ∉ L := fun h ↦ lt_irrefl m (lt_trans hm (hpair.1 m h))
      exact hw'_van m hmL
    rw [normalFormHom_evalColorWord_of_vanish hR hA (w i) w' hw'_lt]
    ext m : 1
    by_cases hmi : m = i
    · subst hmi; simp [w']
    · simp [w', Function.update_of_ne hmi]

/-- Left inverse property of `evalNF` and `canonWord`. -/
theorem evalNF_canonWord {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) (w : NormalForm color) :
    evalNF hR hA (canonWord R w) = w :=
  normalFormHom_list_of_sorted hR hA w (List.finRange k)
    (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by simp [hij])
    (fun m hm ↦ absurd (List.mem_finRange m) hm)

/-- Evaluating `evalNF` on a single generator `squareOf color R x`. -/
theorem evalNF_squareOf {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) (x : X) :
    evalNF hR hA (squareOf color R x) =
      Function.update (fun _ ↦ 1) (color x) (FreeMonoid.of ⟨x, rfl⟩) := by
  have hact : evalNF hR hA (squareOf color R x) = actLetter hR x (fun _ ↦ 1) := rfl
  rw [hact, actLetter_eq_of_color hR rfl]
  have hstep : ∀ (n : ℕ) (hn : n ≤ (color x).1),
      stepPrefix hR (color x) n hn ⟨x, rfl⟩ (fun _ ↦ 1) = (fun _ ↦ 1, ⟨x, rfl⟩) := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ihn =>
      simp [stepPrefix, ihn (Nat.le_of_succ_le hn), pushList]
  rw [hstep (color x).1 (le_refl _)]
  simp

private lemma size_evalColorWord {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    {j : Fin k} (u : FreeMonoid (ColorLetter color j)) (i : Fin k) :
    size (squarePresentedSizeHom color hR) (evalColorWord R u) i =
      if i = j then u.toList.length else 0 := by
  induction u using FreeMonoid.mulRecOn with
  | one => simp
  | of_mul x u ih =>
    have hmul : evalColorWord R (FreeMonoid.of x * u) =
        squareOf color R x.1 * evalColorWord R u := by
      simp [evalColorWord_def, map_mul, squareMk_of]
    rw [hmul, size_mul, Pi.add_apply, size_squarePresentedSizeHom_of, x.2, ih,
      FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.length_cons]
    by_cases hij : i = j
    · subst hij; simp [basisVec_self]; omega
    · simp [hij]

/-- The size vector of `canonWord R w` counts the length of each color block `w i`. -/
theorem size_canonWord {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (w : NormalForm color) (i : Fin k) :
    size (squarePresentedSizeHom color hR) (canonWord R w) i = (w i).toList.length := by
  have hsum : ∀ (L : List (Fin k)), L.Nodup →
      size (squarePresentedSizeHom color hR) ((L.map fun l ↦ evalColorWord R (w l)).prod) i =
        if i ∈ L then (w i).toList.length else 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons j L ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.prod_cons, size_mul, Pi.add_apply, size_evalColorWord hR, ih hL.2]
      by_cases hij : i = j
      · subst hij; simp [hL.1]
      · simp [hij]
  simpa [canonWord, List.mem_finRange] using hsum (List.finRange k) (List.nodup_finRange k)

/-- If the $i$-th component of `size δ s` is positive, we can pull a color-$i$ letter to the
left of `s`. -/
theorem exists_pull_letter_of_size_pos {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) {s : SquarePresentedMonoid color R} {i : Fin k}
    (hs : 0 < size (squarePresentedSizeHom color hR) s i) :
    ∃ (a : ColorLetter color i) (t : SquarePresentedMonoid color R),
      s = squareOf color R a.1 * t ∧
      size (squarePresentedSizeHom color hR) t =
        size (squarePresentedSizeHom color hR) s - basisVec i := by
  let w := evalNF hR hA s
  have hlen : 0 < (w i).toList.length := by
    rw [← size_canonWord hR w i, canonWord_evalNF hR hA s]
    exact hs
  obtain ⟨x, xs, hxs⟩ := List.length_pos_iff_exists_cons.mp hlen
  have hwi : w i = FreeMonoid.of x * FreeMonoid.ofList xs := by
    apply FreeMonoid.toListEquiv.injective
    change (w i).toList = (FreeMonoid.of x * FreeMonoid.ofList xs).toList
    rw [hxs, FreeMonoid.toList_mul, FreeMonoid.toList_of, FreeMonoid.toList_ofList]; rfl
  have hsplit := list_finRange_split i
  have hpref : ∀ (L : List (Fin k)), (∀ j ∈ L, j ≠ i) →
      ∃ (a' : ColorLetter color i) (p' : SquarePresentedMonoid color R),
        (L.map fun j ↦ evalColorWord R (w j)).prod * squareOf color R x.1 =
          squareOf color R a'.1 * p' ∧
        size (squarePresentedSizeHom color hR) p' =
          size (squarePresentedSizeHom color hR) (L.map fun j ↦ evalColorWord R (w j)).prod := by
    intro L hL
    induction L with
    | nil => exact ⟨x, 1, by simp, by simp⟩
    | cons j L ih =>
      obtain ⟨a₁, p', hp', hsz'⟩ := ih fun m hm ↦ hL m (by simp [hm])
      have hji : j ≠ i := hL j (by simp)
      obtain ⟨a₂, js', _, hmul_j⟩ := exists_left_pull_of_colorList hR hji (w j).toList a₁
      rw [FreeMonoid.ofList_toList] at hmul_j
      have hsz_j :
          size (squarePresentedSizeHom color hR) (evalColorWord R (FreeMonoid.ofList js')) =
            size (squarePresentedSizeHom color hR) (evalColorWord R (w j)) := by
        have h := congrArg (size (squarePresentedSizeHom color hR)) hmul_j
        simp only [size_mul, size_squarePresentedSizeHom_of, a₁.2, a₂.2] at h
        ext m
        have hm := congrFun h m
        simp only [Pi.add_apply] at hm
        omega
      refine ⟨a₂, evalColorWord R (FreeMonoid.ofList js') * p', ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, mul_assoc, hp', ← mul_assoc, hmul_j, mul_assoc]
      · simp only [List.map_cons, List.prod_cons, size_mul, hsz_j, hsz']
  have htake_ne : ∀ j ∈ (List.finRange k).take i.1, j ≠ i := fun j hj ↦ by
    obtain ⟨idx, hidx, hget⟩ := List.mem_take_iff_getElem.mp hj
    simp only [List.getElem_finRange] at hget
    exact Fin.ne_of_lt (by change j.1 < i.1; rw [← hget]; exact (Nat.lt_min.mp hidx).1)
  obtain ⟨a', p', hp', hsz_p'⟩ := hpref _ htake_ne
  let tail : SquarePresentedMonoid color R :=
    evalColorWord R (FreeMonoid.ofList xs) *
      (((List.finRange k).drop (i.1 + 1)).map fun j ↦ evalColorWord R (w j)).prod
  have hcanon : s = (((List.finRange k).take i.1).map fun j ↦ evalColorWord R (w j)).prod *
      (squareOf color R x.1 * tail) := by
    rw [← canonWord_evalNF hR hA s, canonWord]
    change (((List.finRange k).map fun j ↦ evalColorWord R (w j)).prod) = _
    conv_lhs =>
      rw [hsplit, List.map_append, List.prod_append, List.map_cons, List.prod_cons, hwi,
        evalColorWord_mul]
    have hfx : evalColorWord R (FreeMonoid.of x) = squareOf color R x.1 := by
      simp [evalColorWord_def]
    rw [hfx, mul_assoc]
  refine ⟨a', p' * tail, ?_, ?_⟩
  · rw [hcanon, ← mul_assoc, hp', mul_assoc]
  · have hs_eq : squareOf color R a'.1 * (p' * tail) = s := by
      rw [hcanon, ← mul_assoc, ← hp', mul_assoc]
    have hsz := congrArg (size (squarePresentedSizeHom color hR)) hs_eq
    rw [size_mul, size_squarePresentedSizeHom_of, a'.2] at hsz
    ext m
    have hm := congrFun hsz m
    simp only [Pi.add_apply, Pi.sub_apply] at hm ⊢
    omega

end NormalFormAction

end Papers.arxiv_2403_18449
