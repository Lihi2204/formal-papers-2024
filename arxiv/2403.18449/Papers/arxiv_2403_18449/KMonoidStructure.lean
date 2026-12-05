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

public import PaperLib.GroupTheory.Semigroup.Equidivisible
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2403_18449.Defs
public import Papers.arxiv_2403_18449.KMonoidBasics

/-!
# Atoms, Component Free Monoids, Squares, and Associativity in $k$-Monoids

Formalizes Section 3 (lines 364–668) of Lawson and Vdovina, *Generalizations of free monoids*
(`arXiv:2403.18449`): atoms (`lem:atoms`), component free submonoids $S_l$ and alphabets $X_l$,
unique ordered factorization $S = S_1 \cdots S_k$, commutation squares (`lem:squares`), direct
product and $\mathbb{N}^k$ decompositions, the geometric rectangle example (`ex:scam`), the
$13$-generator non-$3$-monoid counterexample (L633–657), and the associativity cube
(`lem:associativity`).

## Source correspondence

- `GenFree2.tex`:
  - `lem:atoms` (L367–387): `irreducible_iff_exists_size_eq_basisVec`,
    `exists_list_irreducible_prod`, `exists_list_irreducible_prod_of_ne_one`
  - Component submonoids and alphabets (L392–410): `componentSubmonoid`, `componentAlphabet`,
    `componentSizeHom`, `hasOneUFP_componentSizeHom`, `componentSubmonoid_isFreeMonoid`,
    `freeMonoidComponentEquiv`, `existsUnique_component_prod`
  - `lem:squares` (L415–463): `existsUnique_comm_square`, `componentAlphabet_mul_comm`
    (generalized by dropping the unused `i ≠ j` hypothesis)
  - Proposition (L467–490): `mulEquivPiComponent_of_comm`, `mulEquivPiFreeMonoid_of_comm`,
    `commute_of_subsingleton_componentAlphabet`, `mulEquivMultiplicativeFinNat_of_subsingleton`,
    `mulEquivMultiplicativeFinNat_of_ncard_eq_one`
  - `ex:scam` (L496–552): `freeMonoidBoolPairSizeHom`, `isStrictKMonoid_freeMonoidBoolPair`,
    `scam_eq_paths`
  - Example (L633–657): `Ex633Gen`, `ex633Color`, `ex633Swap`, `ex633Rels`, `Ex633Monoid`,
    `ex633_squares`, `ex633_eq_witness`, `ex633_not_leftCancel`, `ex633_not_isKMonoid`
  - `lem:associativity` (L661–667): `associativity_cube_of_isKMonoid` (generalized by dropping
    unused distinct-color and non-terminal membership hypotheses)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_18449

open PaperLib

/-! ### 1. Atoms and Atomic Factorization (`lem:atoms`) -/

section Atoms

private lemma basisVec_le_of_ne_zero {k : ℕ} {v : Fin k → ℕ} {i : Fin k} (hi : v i ≠ 0) :
    basisVec i ≤ v := fun j ↦ by
  rw [basisVec_apply]; split_ifs with hj; exacts [hj ▸ Nat.pos_of_ne_zero hi, Nat.zero_le _]

private lemma list_map_sum_le_of_le {k : ℕ} {f g : Fin k → ℕ} (hle : ∀ j, f j ≤ g j) :
    ∀ M : List (Fin k), (M.map f).sum ≤ (M.map g).sum
  | [] => by simp
  | a :: M => by
    have := hle a
    have := list_map_sum_le_of_le hle M
    simp only [List.map_cons, List.sum_cons]
    omega

private lemma list_map_sum_lt_of_le {k : ℕ} {f g : Fin k → ℕ} (hle : ∀ j, f j ≤ g j)
    {i : Fin k} (hlt : f i < g i) : ∀ L : List (Fin k), i ∈ L → (L.map f).sum < (L.map g).sum
  | [], hi => by simp at hi
  | j :: L, hi => by
    rcases List.mem_cons.mp hi with rfl | hiL
    · have := list_map_sum_le_of_le hle L; simp only [List.map_cons, List.sum_cons]; omega
    · have := hle j; have := list_map_sum_lt_of_le hle hlt L hiL
      simp only [List.map_cons, List.sum_cons]; omega

variable {k : ℕ} {S : Type*} [Monoid S] {δ : S →* Multiplicative (Fin k → ℕ)}

/-- **Lemma `lem:atoms` (1)**: In a $k$-monoid `(S, δ)`, the irreducible elements (atoms) are
precisely the elements `a` satisfying `size δ a = basisVec i` for some `i : Fin k`. -/
theorem irreducible_iff_exists_size_eq_basisVec (hδ : IsKMonoid δ) {a : S} :
    Irreducible a ↔ ∃ i : Fin k, size δ a = basisVec i := by
  have hcon := (Monoid.isConical_iff_isUnit_eq_one S).mp (isConical_of_isKMonoid hδ)
  constructor
  · intro ha
    have hne : size δ a ≠ 0 := mt (size_eq_zero_iff_of_isKMonoid hδ).mp
      fun h ↦ ha.not_isUnit (h ▸ isUnit_one)
    have ⟨i, hi⟩ : ∃ i : Fin k, size δ a i ≠ 0 := by
      by_contra hnone; push Not at hnone; exact hne (funext hnone)
    obtain ⟨b, c, hbc, hb, _⟩ := hδ.exists_mul
      (funext fun j ↦ (Nat.add_sub_of_le (basisVec_le_of_ne_zero hi j)).symm)
    rcases ha.isUnit_or_isUnit hbc with hbu | hcu
    · exact absurd (by simpa [hcon b hbu, basisVec_self] using congrFun hb i) Nat.zero_ne_one
    · rw [hcon c hcu, mul_one] at hbc; exact ⟨i, hbc ▸ hb⟩
  · rintro ⟨i, hi⟩
    refine ⟨fun hu ↦ absurd (by simpa [hcon a hu, basisVec_self] using congrFun hi i)
      Nat.zero_ne_one, fun b c hbc ↦ ?_⟩
    have hsum : size δ b + size δ c = basisVec i := by rw [← size_mul, ← hbc, hi]
    have hcomp : size δ b i + size δ c i = 1 := by simpa [basisVec_self] using congrFun hsum i
    have hother : ∀ j ≠ i, size δ b j = 0 ∧ size δ c j = 0 := fun j hj ↦ by
      have hj0 := congrFun hsum j; simp only [Pi.add_apply, basisVec_ne hj] at hj0; omega
    rcases Nat.eq_zero_or_pos (size δ b i) with hb0 | _
    · left; have hbs : size δ b = 0 := funext fun j ↦
        if hj : j = i then hj ▸ hb0 else (hother j hj).1
      rw [(size_eq_zero_iff_of_isKMonoid hδ).mp hbs]; exact isUnit_one
    · right; have hcs : size δ c = 0 := funext fun j ↦
        if hj : j = i then hj ▸ (by omega : size δ c i = 0) else (hother j hj).2
      rw [(size_eq_zero_iff_of_isKMonoid hδ).mp hcs]; exact isUnit_one

/-- **Lemma `lem:atoms` (2, general form)**: Every element of a $k$-monoid is a product of
atoms (with the identity represented by the empty list). -/
theorem exists_list_irreducible_prod (hδ : IsKMonoid δ) (a : S) :
    ∃ l : List {x : S // Irreducible x}, a = (l.map Subtype.val).prod := by
  suffices h : ∀ n : ℕ, ∀ a : S, ((List.finRange k).map (size δ a)).sum = n →
      ∃ l : List {x : S // Irreducible x}, a = (l.map Subtype.val).prod from h _ a rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a hn; by_cases hn0 : n = 0
    · refine ⟨[], ?_⟩
      have hsz : size δ a = 0 := funext fun i ↦ List.sum_eq_zero_iff.mp (hn.trans hn0)
        (size δ a i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      simp [(size_eq_zero_iff_of_isKMonoid hδ).mp hsz]
    · have ⟨i, hi⟩ : ∃ i : Fin k, size δ a i ≠ 0 := by
        by_contra hnone; push Not at hnone
        exact hn0 (hn ▸ List.sum_eq_zero fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact hnone i)
      obtain ⟨x, b, hxb, hx, hb⟩ := hδ.exists_mul
        (funext fun j ↦ (Nat.add_sub_of_le (basisVec_le_of_ne_zero hi j)).symm)
      have hlt : ((List.finRange k).map (size δ b)).sum < n := by
        rw [← hn]; refine list_map_sum_lt_of_le (fun j ↦ hb ▸ Nat.sub_le _ _) (i := i) ?_
          (List.finRange k) (List.mem_finRange i)
        rw [hb]; change size δ a i - basisVec i i < size δ a i; rw [basisVec_self]; omega
      obtain ⟨l, rfl⟩ := ih _ hlt b rfl
      exact ⟨⟨x, (irreducible_iff_exists_size_eq_basisVec hδ).mpr ⟨i, hx⟩⟩ :: l,
        by simpa using hxb⟩

/-- **Lemma `lem:atoms` (2)**: Every non-identity element of a $k$-monoid is a nonempty
product of atoms. -/
theorem exists_list_irreducible_prod_of_ne_one (hδ : IsKMonoid δ) {a : S} (ha : a ≠ 1) :
    ∃ l : List {x : S // Irreducible x}, l ≠ [] ∧ a = (l.map Subtype.val).prod := by
  obtain ⟨l, hl⟩ := exists_list_irreducible_prod hδ a
  exact ⟨l, fun h ↦ ha (by simpa [h] using hl), hl⟩

end Atoms

/-! ### 2. Component Free Submonoids and Alphabets -/

section Components

/-- The $l$-th coordinate projection `Multiplicative (Fin k → ℕ) →* Multiplicative ℕ`. -/
@[expose] def componentProjHom {k : ℕ} (l : Fin k) :
    Multiplicative (Fin k → ℕ) →* Multiplicative ℕ where
  toFun v := Multiplicative.ofAdd (Multiplicative.toAdd v l)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma componentProjHom_def {k : ℕ} (l : Fin k) (v : Multiplicative (Fin k → ℕ)) :
    componentProjHom l v = Multiplicative.ofAdd (Multiplicative.toAdd v l) := rfl

@[simp, grind =]
theorem toAdd_componentProjHom {k : ℕ} (l : Fin k) (v : Multiplicative (Fin k → ℕ)) :
    Multiplicative.toAdd (componentProjHom l v) = Multiplicative.toAdd v l := rfl

variable {k : ℕ} {S : Type*} [Monoid S]

/-- The $l$-th component submonoid $S_l$ of elements whose size vanishes outside coordinate $l$.
-/
@[expose] def componentSubmonoid (δ : S →* Multiplicative (Fin k → ℕ)) (l : Fin k) :
    Submonoid S where
  carrier := {a : S | ∀ j ≠ l, size δ a j = 0}
  mul_mem' {a b} ha hb j hj := by simp [size_mul, ha j hj, hb j hj]
  one_mem' j _ := by simp

@[simp, grind =]
theorem mem_componentSubmonoid_iff {δ : S →* Multiplicative (Fin k → ℕ)} {l : Fin k} {a : S} :
    a ∈ componentSubmonoid δ l ↔ ∀ j ≠ l, size δ a j = 0 := Iff.rfl

/-- The $l$-th component alphabet $X_l = \delta^{-1}(\mathbf{e}_l)$. -/
@[expose] def componentAlphabet (δ : S →* Multiplicative (Fin k → ℕ)) (l : Fin k) : Set S :=
  {a : S | size δ a = basisVec l}

lemma componentAlphabet_def (δ : S →* Multiplicative (Fin k → ℕ)) (l : Fin k) :
    componentAlphabet δ l = {a : S | size δ a = basisVec l} := rfl

@[simp, grind =]
theorem mem_componentAlphabet_iff {δ : S →* Multiplicative (Fin k → ℕ)} {l : Fin k} {a : S} :
    a ∈ componentAlphabet δ l ↔ size δ a = basisVec l := Iff.rfl

/-- Every element of `componentAlphabet δ l` belongs to `componentSubmonoid δ l`. -/
theorem mem_componentSubmonoid_of_mem_componentAlphabet {δ : S →* Multiplicative (Fin k → ℕ)}
    {l : Fin k} {a : S} (ha : a ∈ componentAlphabet δ l) : a ∈ componentSubmonoid δ l :=
  fun j hj ↦ by rw [mem_componentAlphabet_iff.mp ha, basisVec_ne hj]

/-- In a $k$-monoid, every element of `componentAlphabet δ l` is irreducible. -/
theorem irreducible_of_mem_componentAlphabet {δ : S →* Multiplicative (Fin k → ℕ)}
    (hδ : IsKMonoid δ) {l : Fin k} {a : S} (ha : a ∈ componentAlphabet δ l) : Irreducible a :=
  (irreducible_iff_exists_size_eq_basisVec hδ).mpr ⟨l, mem_componentAlphabet_iff.mp ha⟩

/-- Restriction `π_l ∘ δ` on `componentSubmonoid δ l`. -/
@[expose] def componentSizeHom (δ : S →* Multiplicative (Fin k → ℕ)) (l : Fin k) :
    componentSubmonoid δ l →* Multiplicative ℕ :=
  (componentProjHom l).comp (δ.comp (componentSubmonoid δ l).subtype)

lemma componentSizeHom_def (δ : S →* Multiplicative (Fin k → ℕ)) (l : Fin k)
    (x : componentSubmonoid δ l) :
    componentSizeHom δ l x = Multiplicative.ofAdd (size δ x.1 l) := rfl

@[simp, grind =]
theorem toAdd_componentSizeHom (δ : S →* Multiplicative (Fin k → ℕ)) (l : Fin k)
    (x : componentSubmonoid δ l) :
    Multiplicative.toAdd (componentSizeHom δ l x) = size δ x.1 l := rfl

/-- On a $k$-monoid, `componentSizeHom δ l` satisfies `HasOneUFP`. -/
theorem hasOneUFP_componentSizeHom {δ : S →* Multiplicative (Fin k → ℕ)}
    (hδ : IsKMonoid δ) (l : Fin k) : HasOneUFP (componentSizeHom δ l) := by
  intro a m n hmn
  have single_eq : ∀ (x : componentSubmonoid δ l) (r : ℕ),
      size δ x.1 l = r → size δ x.1 = Pi.single l r := fun x r hr ↦ funext fun j ↦
    if hj : j = l then by subst hj; simpa using hr
    else by simp [hj, mem_componentSubmonoid_iff.mp x.2 j hj]
  obtain ⟨b, c, hbc, hb, hc, huniq⟩ := hδ a.1 (Pi.single l m) (Pi.single l n)
    (by rw [← Pi.single_add]; exact single_eq a (m + n) hmn)
  refine ⟨⟨b, fun j hj ↦ by rw [hb]; simp [hj]⟩, ⟨c, fun j hj ↦ by rw [hc]; simp [hj]⟩,
    Subtype.ext hbc, by simp [hb], by simp [hc], fun b' c' hbc' hb' hc' ↦ ?_⟩
  obtain ⟨hb_eq, hc_eq⟩ := huniq b'.1 c'.1 (congrArg Subtype.val hbc')
    (single_eq b' m hb') (single_eq c' n hc')
  exact ⟨Subtype.ext hb_eq, Subtype.ext hc_eq⟩

/-- Each component submonoid $S_l$ of a $k$-monoid is a free monoid. -/
theorem componentSubmonoid_isFreeMonoid {δ : S →* Multiplicative (Fin k → ℕ)}
    (hδ : IsKMonoid δ) (l : Fin k) : Monoid.IsFreeMonoid (componentSubmonoid δ l) :=
  isFreeMonoid_of_hasOneUFP (hasOneUFP_componentSizeHom hδ l)

private lemma mem_componentAlphabet_of_size_one {δ : S →* Multiplicative (Fin k → ℕ)} {l : Fin k}
    {a : componentSubmonoid δ l} (ha : size δ a.1 l = 1) : a.1 ∈ componentAlphabet δ l := by
  ext j; by_cases hj : j = l
  · subst hj; simpa [basisVec_self] using ha
  · rw [basisVec_ne hj]; exact mem_componentSubmonoid_iff.mp a.2 j hj

/-- Canonical homomorphism `FreeMonoid (componentAlphabet δ l) →* componentSubmonoid δ l`. -/
@[expose] def freeMonoidComponentHom (δ : S →* Multiplicative (Fin k → ℕ)) (l : Fin k) :
    FreeMonoid (componentAlphabet δ l) →* componentSubmonoid δ l :=
  FreeMonoid.lift fun a : componentAlphabet δ l ↦
    ⟨a.1, mem_componentSubmonoid_of_mem_componentAlphabet a.2⟩

/-- Bijectivity of `freeMonoidComponentHom δ l` in a $k$-monoid. -/
theorem freeMonoidComponentHom_bijective {δ : S →* Multiplicative (Fin k → ℕ)}
    (hδ : IsKMonoid δ) (l : Fin k) : Function.Bijective (freeMonoidComponentHom δ l) := by
  let φ := freeMonoidComponentHom δ l
  have hlen_ne : ∀ (b : componentAlphabet δ l) (u : FreeMonoid (componentAlphabet δ l)),
      (1 : componentSubmonoid δ l) ≠ φ (FreeMonoid.of b * u) := fun b u h ↦ by
    have hsz := congrArg (fun x : componentSubmonoid δ l ↦ size δ x.1 l) h
    have hb1 : size δ b.1 l = 1 := by rw [mem_componentAlphabet_iff.mp b.2, basisVec_self]
    have hfb : (φ (FreeMonoid.of b)).1 = b.1 := rfl
    rw [map_mul, Submonoid.coe_mul, OneMemClass.coe_one, size_one, Pi.zero_apply,
      size_mul, Pi.add_apply, hfb, hb1] at hsz; omega
  constructor
  · intro w₁; induction w₁ using FreeMonoid.mulRecOn with
    | one => intro w₂ hw; induction w₂ using FreeMonoid.mulCasesOn with
      | one => rfl | of_mul b u₂ => exact absurd hw (hlen_ne b u₂)
    | of_mul a u₁ ih => intro w₂ hw; induction w₂ using FreeMonoid.mulCasesOn with
      | one => exact absurd hw.symm (hlen_ne a u₁)
      | of_mul b u₂ =>
        have hmul : a.1 * (φ u₁).1 = b.1 * (φ u₂).1 := by
          simpa [φ, freeMonoidComponentHom, map_mul, FreeMonoid.lift_eval_of] using
            congrArg Subtype.val hw
        have hsz : size δ a.1 = size δ b.1 := by
          rw [mem_componentAlphabet_iff.mp a.2, mem_componentAlphabet_iff.mp b.2]
        obtain ⟨hab, hu⟩ := eq_of_mul_eq_of_size_eq hδ hmul hsz
        have hab' : a = b := Subtype.ext hab; subst hab'; rw [ih (Subtype.ext hu)]
  · intro x; suffices h : ∀ n : ℕ, ∀ y : componentSubmonoid δ l, size δ y.1 l = n →
        ∃ w : FreeMonoid (componentAlphabet δ l), φ w = y from h (size δ x.1 l) x rfl
    intro n; induction n with
    | zero =>
      intro y hy
      refine ⟨1, Subtype.ext ((size_eq_zero_iff_of_isKMonoid hδ).mp (funext fun j ↦
        if hj : j = l then hj ▸ hy else mem_componentSubmonoid_iff.mp y.2 j hj)).symm⟩
    | succ n ih =>
      intro y hy
      obtain ⟨a, z, hyz, ha, hz, _⟩ := hasOneUFP_componentSizeHom hδ l y 1 n
        (by rw [toAdd_componentSizeHom, hy, add_comm])
      obtain ⟨w, hw⟩ := ih z (by simpa using hz)
      refine ⟨FreeMonoid.of ⟨a.1, mem_componentAlphabet_of_size_one (by simpa using ha)⟩ * w, ?_⟩
      simp only [φ, freeMonoidComponentHom, map_mul, FreeMonoid.lift_eval_of]
      change a * φ w = y; rw [hw, ← hyz]

/-- Explicit isomorphism `FreeMonoid (componentAlphabet δ l) ≃* componentSubmonoid δ l`
sending each atom in $X_l$ to itself in $S_l$. -/
@[expose] noncomputable def freeMonoidComponentEquiv {δ : S →* Multiplicative (Fin k → ℕ)}
    (hδ : IsKMonoid δ) (l : Fin k) :
    FreeMonoid (componentAlphabet δ l) ≃* componentSubmonoid δ l :=
  MulEquiv.ofBijective (freeMonoidComponentHom δ l) (freeMonoidComponentHom_bijective hδ l)

@[simp, grind =]
theorem freeMonoidComponentEquiv_apply {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ)
    (l : Fin k) (w : FreeMonoid (componentAlphabet δ l)) :
    freeMonoidComponentEquiv hδ l w = freeMonoidComponentHom δ l w := rfl

theorem freeMonoidComponentEquiv_of {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ)
    (l : Fin k) (a : componentAlphabet δ l) :
    freeMonoidComponentEquiv hδ l (FreeMonoid.of a) =
      ⟨a.1, mem_componentSubmonoid_of_mem_componentAlphabet a.2⟩ := rfl

private lemma size_map_prod_of_nodup (δ : S →* Multiplicative (Fin k → ℕ))
    (f : (l : Fin k) → componentSubmonoid δ l) :
    ∀ L : List (Fin k), L.Nodup → ∀ j : Fin k,
      size δ ((L.map fun l ↦ (f l : S)).prod) j = if j ∈ L then size δ (f j : S) j else 0
  | [], _, _ => by simp
  | l :: L, hL, j => by
    rw [List.nodup_cons] at hL; have ih := size_map_prod_of_nodup δ f L hL.2 j
    simp only [List.map_cons, List.prod_cons, size_mul, Pi.add_apply, ih, List.mem_cons]
    by_cases hjl : j = l
    · subst hjl; simp [hL.1]
    · simp [hjl, mem_componentSubmonoid_iff.mp (f l).2 j hjl]

private lemma exists_component_prod_of_nodup {δ : S →* Multiplicative (Fin k → ℕ)}
    (hδ : IsKMonoid δ) :
    ∀ L : List (Fin k), L.Nodup → ∀ s : S, (∀ j ∉ L, size δ s j = 0) →
      ∃ f : (l : Fin k) → componentSubmonoid δ l, ((L.map fun l ↦ (f l : S)).prod = s)
  | [], _, s, hs =>
    ⟨fun _ ↦ 1, ((size_eq_zero_iff_of_isKMonoid hδ).mp (funext fun j ↦ hs j (by simp))).symm⟩
  | l :: L, hL, s, hs => by
    rw [List.nodup_cons] at hL
    let mv : Fin k → ℕ := Pi.single l (size δ s l)
    let nv : Fin k → ℕ := fun j ↦ if j ∈ L then size δ s j else 0
    have hsum : size δ s = mv + nv := funext fun j ↦ by
      by_cases hjl : j = l
      · subst hjl; simp [mv, nv, hL.1]
      · by_cases hjL : j ∈ L <;> simp [mv, nv, hjl, hjL, hs j]
    obtain ⟨u, s', hus, hu, hs'⟩ := hδ.exists_mul hsum
    obtain ⟨f', hf'⟩ := exists_component_prod_of_nodup hδ L hL.2 s'
      (fun j hj ↦ by rw [hs']; simp [nv, hj])
    classical
    let f : (i : Fin k) → componentSubmonoid δ i := fun i ↦
      if hi : i = l then hi ▸ ⟨u, fun j hj ↦ by rw [hu]; simp [mv, hj]⟩ else f' i
    have hmap : L.map (fun i ↦ (f i : S)) = L.map (fun i ↦ (f' i : S)) :=
      List.map_congr_left fun i hi ↦ by simp [f, show i ≠ l from fun heq ↦ hL.1 (heq ▸ hi)]
    refine ⟨f, ?_⟩; simp only [List.map_cons, List.prod_cons, hmap, hf']
    have hfl : (f l : S) = u := by simp [f]
    rw [hfl, ← hus]

private lemma eq_on_nodup_of_component_prod_eq {δ : S →* Multiplicative (Fin k → ℕ)}
    (hδ : IsKMonoid δ) (f₁ f₂ : (l : Fin k) → componentSubmonoid δ l) :
    ∀ L : List (Fin k), L.Nodup →
      ((L.map fun l ↦ (f₁ l : S)).prod = (L.map fun l ↦ (f₂ l : S)).prod) →
      ∀ l ∈ L, f₁ l = f₂ l
  | [], _, _, l, hl => by simp at hl
  | i :: L, hL, hprod, l, hl => by
    rw [List.nodup_cons] at hL; simp only [List.map_cons, List.prod_cons] at hprod
    have hsz_head : size δ (f₁ i : S) = size δ (f₂ i : S) := funext fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have h1 := size_map_prod_of_nodup δ f₁ (j :: L) (List.nodup_cons.mpr hL) j
        have h2 := size_map_prod_of_nodup δ f₂ (j :: L) (List.nodup_cons.mpr hL) j
        simp only [List.map_cons, List.prod_cons] at h1 h2
        simpa [h1, h2] using congrArg (fun s ↦ size δ s j) hprod
      · rw [mem_componentSubmonoid_iff.mp (f₁ i).2 j hji,
          mem_componentSubmonoid_iff.mp (f₂ i).2 j hji]
    obtain ⟨hhead, htail⟩ := eq_of_mul_eq_of_size_eq hδ hprod hsz_head
    rcases List.mem_cons.mp hl with rfl | hlL
    exacts [Subtype.ext hhead, eq_on_nodup_of_component_prod_eq hδ f₁ f₂ L hL.2 htail l hlL]

/-- Every element `s : S` of a $k$-monoid admits a unique tuple
`f : (l : Fin k) → componentSubmonoid δ l` whose ordered product along `List.finRange k`
equals `s`. -/
theorem existsUnique_component_prod {δ : S →* Multiplicative (Fin k → ℕ)}
    (hδ : IsKMonoid δ) (s : S) :
    ∃! f : (l : Fin k) → componentSubmonoid δ l,
      ((List.finRange k).map fun l ↦ (f l : S)).prod = s := by
  obtain ⟨f, hf⟩ := exists_component_prod_of_nodup hδ (List.finRange k)
    (List.nodup_finRange k) s (fun j hj ↦ absurd (List.mem_finRange j) hj)
  exact ⟨f, hf, fun g hg ↦ funext fun l ↦ eq_on_nodup_of_component_prod_eq hδ g f
    (List.finRange k) (List.nodup_finRange k) (hg.trans hf.symm) l (List.mem_finRange l)⟩

end Components

/-! ### 3. Commutation Squares (`lem:squares`) -/

section Squares

variable {k : ℕ} {S : Type*} [Monoid S] {δ : S →* Multiplicative (Fin k → ℕ)}

/-- **Lemma `lem:squares`**: In a $k$-monoid `(S, δ)`, for any `a ∈ componentAlphabet δ i` and
`b ∈ componentAlphabet δ j` (in particular when `i ≠ j`), there exists a unique pair
`(b', a') ∈ componentAlphabet δ j × componentAlphabet δ i` such that `a * b = b' * a'`. -/
theorem existsUnique_comm_square (hδ : IsKMonoid δ) {i j : Fin k} {a b : S}
    (ha : a ∈ componentAlphabet δ i) (hb : b ∈ componentAlphabet δ j) :
    ∃! p : componentAlphabet δ j × componentAlphabet δ i, a * b = p.1.1 * p.2.1 := by
  have hsum : size δ (a * b) = basisVec j + basisVec i := by
    rw [size_mul, mem_componentAlphabet_iff.mp ha, mem_componentAlphabet_iff.mp hb, add_comm]
  obtain ⟨b', a', hab, hb', ha', huniq⟩ := hδ (a * b) (basisVec j) (basisVec i) hsum
  refine ⟨(⟨b', hb'⟩, ⟨a', ha'⟩), hab, fun q hq ↦ ?_⟩
  obtain ⟨hq1, hq2⟩ := huniq q.1.1 q.2.1 hq
    (mem_componentAlphabet_iff.mp q.1.2) (mem_componentAlphabet_iff.mp q.2.2)
  exact Prod.ext (Subtype.ext hq1) (Subtype.ext hq2)

open scoped Pointwise in
/-- Set-level square commutation $X_i X_j = X_j X_i$ for component alphabets of a $k$-monoid. -/
theorem componentAlphabet_mul_comm (hδ : IsKMonoid δ) (i j : Fin k) :
    componentAlphabet δ i * componentAlphabet δ j =
      componentAlphabet δ j * componentAlphabet δ i := by
  ext x; simp only [Set.mem_mul]; constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; obtain ⟨p, hp, _⟩ := existsUnique_comm_square hδ ha hb
    exact ⟨p.1.1, p.1.2, p.2.1, p.2.2, hp.symm⟩
  · rintro ⟨b, hb, a, ha, rfl⟩; obtain ⟨p, hp, _⟩ := existsUnique_comm_square hδ hb ha
    exact ⟨p.1.1, p.1.2, p.2.1, p.2.2, hp.symm⟩

end Squares

/-! ### 4. Commutative and Single-Generator Decompositions -/

section Decompositions

variable {k : ℕ} {S : Type*} [Monoid S] {δ : S →* Multiplicative (Fin k → ℕ)}

private lemma commute_left_componentSubmonoid (hδ : IsKMonoid δ) {i : Fin k} {x y : S}
    (hx : x ∈ componentSubmonoid δ i) (h : ∀ a ∈ componentAlphabet δ i, a * y = y * a) :
    x * y = y * x := by
  obtain ⟨w, hw⟩ := (freeMonoidComponentEquiv hδ i).surjective ⟨x, hx⟩
  have hxw : (freeMonoidComponentEquiv hδ i w : S) = x := congrArg Subtype.val hw
  rw [← hxw]; clear hw hxw
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of a => exact h a.1 a.2
  | mul u v ihu ihv =>
    simp only [map_mul, Submonoid.coe_mul]; rw [mul_assoc, ihv, ← mul_assoc, ihu, mul_assoc]

private lemma commute_element_list_prod (hδ : IsKMonoid δ)
    (hcomm : ∀ i j : Fin k, i ≠ j →
      ∀ a ∈ componentAlphabet δ i, ∀ b ∈ componentAlphabet δ j, a * b = b * a)
    {l : Fin k} (x : componentSubmonoid δ l) (f : (i : Fin k) → componentSubmonoid δ i) :
    ∀ L : List (Fin k), l ∉ L →
      (x : S) * (L.map fun i ↦ (f i : S)).prod = (L.map fun i ↦ (f i : S)).prod * (x : S)
  | [], _ => by simp
  | i :: L, hl => by
    have hxi : (x : S) * (f i : S) = (f i : S) * (x : S) :=
      commute_left_componentSubmonoid hδ x.2 fun a ha ↦ (commute_left_componentSubmonoid hδ (f i).2
        fun b hb ↦ (hcomm l i (fun h ↦ hl (by simp [h])) a ha b hb).symm).symm
    have ih := commute_element_list_prod hδ hcomm x f L (fun h ↦ hl (by simp [h]))
    simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc, hxi, mul_assoc, ih, ← mul_assoc]

private lemma map_prod_mul_of_comm (hδ : IsKMonoid δ)
    (hcomm : ∀ i j : Fin k, i ≠ j →
      ∀ a ∈ componentAlphabet δ i, ∀ b ∈ componentAlphabet δ j, a * b = b * a)
    (f g : (l : Fin k) → componentSubmonoid δ l) :
    ∀ L : List (Fin k), L.Nodup →
      (L.map fun l ↦ ((f l * g l : componentSubmonoid δ l) : S)).prod =
        (L.map fun l ↦ (f l : S)).prod * (L.map fun l ↦ (g l : S)).prod
  | [], _ => by simp
  | l :: L, hL => by
    rw [List.nodup_cons] at hL
    have ih := map_prod_mul_of_comm hδ hcomm f g L hL.2
    have hcm := commute_element_list_prod hδ hcomm (g l) f L hL.1
    simp only [List.map_cons, List.prod_cons]; rw [ih]; simp only [Submonoid.coe_mul]
    rw [mul_assoc (f l : S), ← mul_assoc (g l : S), hcm, mul_assoc, ← mul_assoc]

/-- Multiplicativity of the ordered component product along `List.finRange k` when distinct
component alphabets commute. -/
theorem map_prod_mul_finRange_of_comm (hδ : IsKMonoid δ)
    (hcomm : ∀ i j : Fin k, i ≠ j →
      ∀ a ∈ componentAlphabet δ i, ∀ b ∈ componentAlphabet δ j, a * b = b * a)
    (f g : (l : Fin k) → componentSubmonoid δ l) :
    ((List.finRange k).map fun l ↦ ((f l * g l : componentSubmonoid δ l) : S)).prod =
      ((List.finRange k).map fun l ↦ (f l : S)).prod *
        ((List.finRange k).map fun l ↦ (g l : S)).prod :=
  map_prod_mul_of_comm hδ hcomm f g (List.finRange k) (List.nodup_finRange k)

/-- The ordered-product homomorphism `((l : Fin k) → componentSubmonoid δ l) →* S` when
distinct component alphabets commute. -/
@[expose] def piComponentProdHom (hδ : IsKMonoid δ)
    (hcomm : ∀ i j : Fin k, i ≠ j →
      ∀ a ∈ componentAlphabet δ i, ∀ b ∈ componentAlphabet δ j, a * b = b * a) :
    ((l : Fin k) → componentSubmonoid δ l) →* S where
  toFun f := ((List.finRange k).map fun l ↦ (f l : S)).prod
  map_one' := by simp
  map_mul' f g := map_prod_mul_finRange_of_comm hδ hcomm f g

/-- Bijectivity of `piComponentProdHom hδ hcomm`. -/
theorem piComponentProdHom_bijective (hδ : IsKMonoid δ)
    (hcomm : ∀ i j : Fin k, i ≠ j →
      ∀ a ∈ componentAlphabet δ i, ∀ b ∈ componentAlphabet δ j, a * b = b * a) :
    Function.Bijective (piComponentProdHom hδ hcomm) :=
  ⟨fun f g h ↦ funext fun l ↦ eq_on_nodup_of_component_prod_eq hδ f g (List.finRange k)
      (List.nodup_finRange k) h l (List.mem_finRange l),
    fun s ↦ let ⟨f, hf, _⟩ := existsUnique_component_prod hδ s; ⟨f, hf⟩⟩

/-- **Proposition (L467–490, part 1)**: If atoms from distinct component alphabets commute,
then `S` is isomorphic to the direct product `(l : Fin k) → componentSubmonoid δ l`. -/
@[expose] noncomputable def mulEquivPiComponent_of_comm (hδ : IsKMonoid δ)
    (hcomm : ∀ i j : Fin k, i ≠ j →
      ∀ a ∈ componentAlphabet δ i, ∀ b ∈ componentAlphabet δ j, a * b = b * a) :
    S ≃* ((l : Fin k) → componentSubmonoid δ l) :=
  (MulEquiv.ofBijective (piComponentProdHom hδ hcomm)
    (piComponentProdHom_bijective hδ hcomm)).symm

@[simp, grind =]
theorem mulEquivPiComponent_of_comm_symm_apply (hδ : IsKMonoid δ)
    (hcomm : ∀ i j : Fin k, i ≠ j →
      ∀ a ∈ componentAlphabet δ i, ∀ b ∈ componentAlphabet δ j, a * b = b * a)
    (f : (l : Fin k) → componentSubmonoid δ l) :
    (mulEquivPiComponent_of_comm hδ hcomm).symm f =
      ((List.finRange k).map fun l ↦ (f l : S)).prod := rfl

/-- **Proposition (L467–490, part 1, free monoid form)**: If atoms from distinct component
alphabets commute, then `S` is isomorphic to `(l : Fin k) → FreeMonoid (componentAlphabet δ l)`.
-/
noncomputable def mulEquivPiFreeMonoid_of_comm (hδ : IsKMonoid δ)
    (hcomm : ∀ i j : Fin k, i ≠ j →
      ∀ a ∈ componentAlphabet δ i, ∀ b ∈ componentAlphabet δ j, a * b = b * a) :
    S ≃* ((l : Fin k) → FreeMonoid (componentAlphabet δ l)) :=
  (mulEquivPiComponent_of_comm hδ hcomm).trans
    (MulEquiv.piCongrRight fun l ↦ (freeMonoidComponentEquiv hδ l).symm)

/-- If every component alphabet of a $k$-monoid has at most one element, then atoms from
different (in fact any) component alphabets commute. -/
theorem commute_of_subsingleton_componentAlphabet (hδ : IsKMonoid δ)
    (hsub : ∀ l : Fin k, (componentAlphabet δ l).Subsingleton)
    {i j : Fin k} {a b : S}
    (ha : a ∈ componentAlphabet δ i) (hb : b ∈ componentAlphabet δ j) : a * b = b * a := by
  obtain ⟨⟨b', a'⟩, hab, _⟩ := existsUnique_comm_square hδ ha hb
  simpa [hsub i a'.2 ha, hsub j b'.2 hb] using hab

private lemma eq_of_mem_componentSubmonoid_of_size_eq (hδ : IsKMonoid δ) {l : Fin k}
    (hsub : (componentAlphabet δ l).Subsingleton) :
    ∀ n : ℕ, ∀ u v : componentSubmonoid δ l, size δ u.1 l = n → size δ v.1 l = n → u = v
  | 0, u, v, hu, hv => by
    have mk0 : ∀ w : componentSubmonoid δ l, size δ w.1 l = 0 → size δ w.1 = 0 := fun w hw ↦
      funext fun j ↦ by
        by_cases hj : j = l; exacts [hj ▸ hw, mem_componentSubmonoid_iff.mp w.2 j hj]
    exact Subtype.ext (((size_eq_zero_iff_of_isKMonoid hδ).mp (mk0 u hu)).trans
      ((size_eq_zero_iff_of_isKMonoid hδ).mp (mk0 v hv)).symm)
  | n + 1, u, v, hu, hv => by
    obtain ⟨au, u', hu_eq, hau, hu', _⟩ :=
      hasOneUFP_componentSizeHom hδ l u 1 n (by rw [toAdd_componentSizeHom, hu, add_comm])
    obtain ⟨av, v', hv_eq, hav, hv', _⟩ :=
      hasOneUFP_componentSizeHom hδ l v 1 n (by rw [toAdd_componentSizeHom, hv, add_comm])
    have ha_eq : au = av := Subtype.ext (hsub
      (mem_componentAlphabet_of_size_one (by simpa using hau))
      (mem_componentAlphabet_of_size_one (by simpa using hav)))
    rw [hu_eq, hv_eq, ha_eq, eq_of_mem_componentSubmonoid_of_size_eq hδ hsub n u' v'
      (by simpa using hu') (by simpa using hv')]

/-- If every component alphabet is a singleton, then `δ` itself is bijective. -/
theorem bijective_of_subsingleton_componentAlphabet (hδ : IsKMonoid δ)
    (hcard : ∀ l : Fin k, (componentAlphabet δ l).Subsingleton ∧ (componentAlphabet δ l).Nonempty) :
    Function.Bijective δ := by
  constructor
  · intro s₁ s₂ hs
    obtain ⟨f₁, hf₁, _⟩ := existsUnique_component_prod hδ s₁
    obtain ⟨f₂, hf₂, _⟩ := existsUnique_component_prod hδ s₂
    have hf_eq : f₁ = f₂ := by
      ext l : 1
      have h1 := size_map_prod_of_nodup δ f₁ (List.finRange k) (List.nodup_finRange k) l
      have h2 := size_map_prod_of_nodup δ f₂ (List.finRange k) (List.nodup_finRange k) l
      rw [hf₁] at h1; rw [hf₂] at h2; simp only [List.mem_finRange, ↓reduceIte] at h1 h2
      have hsz : size δ s₁ l = size δ s₂ l :=
        congrArg (fun v : Multiplicative (Fin k → ℕ) ↦ Multiplicative.toAdd v l) hs
      exact eq_of_mem_componentSubmonoid_of_size_eq hδ (hcard l).1 (size δ (f₁ l : S) l)
        (f₁ l) (f₂ l) rfl (h1.symm.trans (hsz.trans h2)).symm
    rw [← hf₁, ← hf₂, hf_eq]
  · intro v
    let m : Fin k → ℕ := Multiplicative.toAdd v
    let x : (l : Fin k) → componentAlphabet δ l := fun l ↦ ⟨(hcard l).2.some, (hcard l).2.some_mem⟩
    let f : (l : Fin k) → componentSubmonoid δ l := fun l ↦
      ⟨(x l).1 ^ m l, pow_mem (mem_componentSubmonoid_of_mem_componentAlphabet (x l).2) (m l)⟩
    refine ⟨((List.finRange k).map fun l ↦ (f l : S)).prod,
      Multiplicative.toAdd.injective (funext fun j ↦ ?_)⟩
    change size δ ((List.finRange k).map fun l ↦ (f l : S)).prod j = m j
    rw [size_map_prod_of_nodup δ f (List.finRange k) (List.nodup_finRange k) j]
    simp only [List.mem_finRange, ↓reduceIte, f]
    induction (m j) with
    | zero => simp
    | succ n ihn =>
      have hx1 : size δ (x j).1 j = 1 := by rw [mem_componentAlphabet_iff.mp (x j).2, basisVec_self]
      rw [pow_succ, size_mul, Pi.add_apply, ihn, hx1]

/-- **Proposition (L467–490, part 2)**: If every component alphabet `componentAlphabet δ l` is
a singleton (`Subsingleton` and `Nonempty`), then `δ` itself is a monoid isomorphism
`S ≃* Multiplicative (Fin k → ℕ)`. -/
@[expose] noncomputable def mulEquivMultiplicativeFinNat_of_subsingleton (hδ : IsKMonoid δ)
    (hcard : ∀ l : Fin k, (componentAlphabet δ l).Subsingleton ∧ (componentAlphabet δ l).Nonempty) :
    S ≃* Multiplicative (Fin k → ℕ) :=
  MulEquiv.ofBijective δ (bijective_of_subsingleton_componentAlphabet hδ hcard)

@[simp, grind =]
theorem mulEquivMultiplicativeFinNat_of_subsingleton_apply (hδ : IsKMonoid δ)
    (hcard : ∀ l : Fin k, (componentAlphabet δ l).Subsingleton ∧ (componentAlphabet δ l).Nonempty)
    (s : S) :
    mulEquivMultiplicativeFinNat_of_subsingleton hδ hcard s = δ s := rfl

/-- **Proposition (L467–490, part 2, `Set.ncard` form)**: If every component alphabet
`componentAlphabet δ l` has `Set.ncard = 1`, then `S ≃* Multiplicative (Fin k → ℕ)`. -/
noncomputable def mulEquivMultiplicativeFinNat_of_ncard_eq_one (hδ : IsKMonoid δ)
    (hcard : ∀ l : Fin k, (componentAlphabet δ l).ncard = 1) :
    S ≃* Multiplicative (Fin k → ℕ) :=
  mulEquivMultiplicativeFinNat_of_subsingleton hδ fun l ↦ by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hcard l)
    rw [ha]; exact ⟨Set.subsingleton_singleton, Set.singleton_nonempty a⟩

end Decompositions

/-! ### 5. The Geometric Rectangle Example (`ex:scam`) -/

section ScamExample

/-- Canonical $2$-monoid size homomorphism on `FreeMonoid Bool × FreeMonoid Bool`. -/
@[expose] def freeMonoidBoolPairSizeHom :
    FreeMonoid Bool × FreeMonoid Bool →* Multiplicative (Fin 2 → ℕ) where
  toFun p := Multiplicative.ofAdd fun i ↦ if i = 0 then p.1.toList.length else p.2.toList.length
  map_one' := Multiplicative.toAdd.injective (funext fun i ↦ by fin_cases i <;> simp)
  map_mul' p q := Multiplicative.toAdd.injective (funext fun i ↦ by
    fin_cases i <;> simp [FreeMonoid.toList_mul])

lemma freeMonoidBoolPairSizeHom_def (p : FreeMonoid Bool × FreeMonoid Bool) :
    freeMonoidBoolPairSizeHom p =
      Multiplicative.ofAdd fun i ↦ if i = 0 then p.1.toList.length else p.2.toList.length := rfl

/-- `FreeMonoid Bool × FreeMonoid Bool` with `freeMonoidBoolPairSizeHom` is a strict
$2$-monoid. -/
theorem isStrictKMonoid_freeMonoidBoolPair : IsStrictKMonoid freeMonoidBoolPairSizeHom := by
  refine ⟨fun ⟨p₁, p₂⟩ m n hsum ↦ ?_, fun v ↦ ?_⟩
  · have hm0 : p₁.toList.length = m 0 + n 0 := by
      simpa [size_def, freeMonoidBoolPairSizeHom_def] using congrFun hsum 0
    have hm1 : p₂.toList.length = m 1 + n 1 := by
      simpa [size_def, freeMonoidBoolPairSizeHom_def] using congrFun hsum 1
    refine ⟨(FreeMonoid.ofList (p₁.toList.take (m 0)), FreeMonoid.ofList (p₂.toList.take (m 1))),
      (FreeMonoid.ofList (p₁.toList.drop (m 0)), FreeMonoid.ofList (p₂.toList.drop (m 1))),
      Prod.ext (FreeMonoid.toListEquiv.injective (List.take_append_drop _ _).symm)
        (FreeMonoid.toListEquiv.injective (List.take_append_drop _ _).symm),
      funext fun i ↦ by fin_cases i <;> simp [size_def, freeMonoidBoolPairSizeHom_def, hm0, hm1],
      funext fun i ↦ by fin_cases i <;> simp [size_def, freeMonoidBoolPairSizeHom_def, hm0, hm1],
      fun ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ hbc hb hc ↦ ?_⟩
    have h1 : p₁.toList = b₁.toList ++ c₁.toList := by
      simpa [FreeMonoid.toList_mul] using congrArg (fun p ↦ p.1.toList) hbc
    have h2 : p₂.toList = b₂.toList ++ c₂.toList := by
      simpa [FreeMonoid.toList_mul] using congrArg (fun p ↦ p.2.toList) hbc
    have hb0 : b₁.toList.length = m 0 := by
      simpa [size_def, freeMonoidBoolPairSizeHom_def] using congrFun hb 0
    have hb1 : b₂.toList.length = m 1 := by
      simpa [size_def, freeMonoidBoolPairSizeHom_def] using congrFun hb 1
    exact ⟨Prod.ext (FreeMonoid.toListEquiv.injective (by rw [h1, List.take_left' hb0]))
        (FreeMonoid.toListEquiv.injective (by rw [h2, List.take_left' hb1])),
      Prod.ext (FreeMonoid.toListEquiv.injective (by rw [h1, List.drop_left' hb0]))
        (FreeMonoid.toListEquiv.injective (by rw [h2, List.drop_left' hb1]))⟩
  · let m : Fin 2 → ℕ := Multiplicative.toAdd v
    refine ⟨(FreeMonoid.ofList (List.replicate (m 0) false),
        FreeMonoid.ofList (List.replicate (m 1) false)),
      Multiplicative.toAdd.injective (funext fun i ↦ ?_)⟩
    fin_cases i <;> simp [freeMonoidBoolPairSizeHom_def, m]

/-- **Example `ex:scam`**: In `FreeMonoid Bool × FreeMonoid Bool`, setting
`a = (of false, 1)`, `b = (of true, 1)`, `α = (1, of false)`, and `β = (1, of true)` yields
`a * b * α * β * β = α * a * β * b * β = α * β * β * a * b`. -/
theorem scam_eq_paths :
    let a : FreeMonoid Bool × FreeMonoid Bool := (FreeMonoid.of false, 1)
    let b : FreeMonoid Bool × FreeMonoid Bool := (FreeMonoid.of true, 1)
    let α : FreeMonoid Bool × FreeMonoid Bool := (1, FreeMonoid.of false)
    let β : FreeMonoid Bool × FreeMonoid Bool := (1, FreeMonoid.of true)
    a * b * α * β * β = α * a * β * b * β ∧
      a * b * α * β * β = α * β * β * a * b := ⟨rfl, rfl⟩

end ScamExample

/-! ### 6. Non-$3$-Monoid Satisfying All Square Relations (Example L633–657) -/

section Ex633

/-- The $13$ generators of the monoid in Example (L633–657), partitioned into three colors. -/
inductive Ex633Gen : Type
  | a | a1 | a2 | a3 | b | b1 | b2 | b3 | b4 | c | c1 | c2 | c3
  deriving DecidableEq

/-- Color partition $X_1 \sqcup X_2 \sqcup X_3$ on `Ex633Gen`. -/
@[expose] def ex633Color : Ex633Gen → Fin 3
  | .a | .a1 | .a2 | .a3 => 0
  | .b | .b1 | .b2 | .b3 | .b4 => 1
  | .c | .c1 | .c2 | .c3 => 2

/-- Square-exchange map implementing the six non-commuting relations of Example (L633–657)
and commuting all other pairs. -/
@[expose] def ex633Swap : Ex633Gen → Ex633Gen → Ex633Gen × Ex633Gen
  | .a, .b => (.b1, .a1)
  | .b, .c => (.c2, .b2)
  | .a1, .c => (.c1, .a2)
  | .a, .c2 => (.c3, .a3)
  | .a3, .b2 => (.b3, .a2)
  | .b1, .c1 => (.c3, .b4)
  | x, y => (y, x)

/-- Defining relations on `FreeMonoid Ex633Gen` for Example (L633–657). -/
@[expose] def ex633Rels (u v : FreeMonoid Ex633Gen) : Prop :=
  ∃ x y : Ex633Gen, ex633Color x ≠ ex633Color y ∧
    u = FreeMonoid.of x * FreeMonoid.of y ∧
    v = FreeMonoid.of (ex633Swap x y).1 * FreeMonoid.of (ex633Swap x y).2

/-- The finitely presented monoid of Example (L633–657). -/
abbrev Ex633Monoid : Type := PresentedMonoid ex633Rels

/-- Canonical embedding of generators into `Ex633Monoid`. -/
abbrev ex633Mk : Ex633Gen → Ex633Monoid := PresentedMonoid.of ex633Rels

private lemma ex633Mk_rel (x y : Ex633Gen) (hxy : ex633Color x ≠ ex633Color y) :
    ex633Mk x * ex633Mk y = ex633Mk (ex633Swap x y).1 * ex633Mk (ex633Swap x y).2 := by
  simpa [ex633Mk, PresentedMonoid.of, ← map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel (rels := ex633Rels) ⟨x, y, hxy, rfl, rfl⟩

/-- Every pair of differently colored generators in `Ex633Monoid` satisfies a color-preserving
square relation. -/
theorem ex633_squares (x y : Ex633Gen) (hxy : ex633Color x ≠ ex633Color y) :
    ∃ x' y' : Ex633Gen, ex633Color x' = ex633Color x ∧ ex633Color y' = ex633Color y ∧
      ex633Mk x * ex633Mk y = ex633Mk y' * ex633Mk x' := by
  refine ⟨(ex633Swap x y).2, (ex633Swap x y).1, ?_, ?_, ex633Mk_rel x y hxy⟩ <;>
    (cases x <;> cases y <;> rfl)

/-- Associativity identity $c_3 a_3 b_2 = c_3 a_2 b_4$ in `Ex633Monoid`. -/
theorem ex633_eq_witness :
    ex633Mk .c3 * ex633Mk .a3 * ex633Mk .b2 = ex633Mk .c3 * ex633Mk .a2 * ex633Mk .b4 := by
  have hab : ex633Mk .a * ex633Mk .b = ex633Mk .b1 * ex633Mk .a1 := ex633Mk_rel .a .b (by decide)
  have hbc : ex633Mk .b * ex633Mk .c = ex633Mk .c2 * ex633Mk .b2 := ex633Mk_rel .b .c (by decide)
  have ha1c : ex633Mk .a1 * ex633Mk .c = ex633Mk .c1 * ex633Mk .a2 :=
    ex633Mk_rel .a1 .c (by decide)
  have hac2 : ex633Mk .a * ex633Mk .c2 = ex633Mk .c3 * ex633Mk .a3 :=
    ex633Mk_rel .a .c2 (by decide)
  have hb1c1 : ex633Mk .b1 * ex633Mk .c1 = ex633Mk .c3 * ex633Mk .b4 :=
    ex633Mk_rel .b1 .c1 (by decide)
  have hb4a2 : ex633Mk .b4 * ex633Mk .a2 = ex633Mk .a2 * ex633Mk .b4 :=
    ex633Mk_rel .b4 .a2 (by decide)
  calc ex633Mk .c3 * ex633Mk .a3 * ex633Mk .b2
      = ex633Mk .a * (ex633Mk .b * ex633Mk .c) := by rw [← hac2, mul_assoc, ← hbc]
    _ = (ex633Mk .b1 * ex633Mk .c1) * ex633Mk .a2 := by
        rw [← mul_assoc, hab, mul_assoc, ha1c, ← mul_assoc]
    _ = ex633Mk .c3 * ex633Mk .a2 * ex633Mk .b4 := by
        rw [hb1c1, mul_assoc, hb4a2, ← mul_assoc]

private def isEx633SpecialTwo (x y : Ex633Gen) : Bool :=
  match x, y with
  | .a3, .b2 | .b3, .a2 | .a2, .b3 | .b2, .a3 => true
  | _, _ => false

private inductive Ex633Trunc : Type
  | empty | one (g : Ex633Gen) | two (flag : Bool) | overflow
  deriving DecidableEq

private def ex633TruncMul : Ex633Trunc → Ex633Trunc → Ex633Trunc
  | .empty, y => y | x, .empty => x
  | .one x, .one y => .two (isEx633SpecialTwo x y) | _, _ => .overflow

private local instance instMonoidEx633Trunc : Monoid Ex633Trunc where
  one := .empty; mul := ex633TruncMul
  one_mul _ := rfl; mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

private lemma ex633Mk_a3_b2_ne :
    ex633Mk .a3 * ex633Mk .b2 ≠ ex633Mk .a2 * ex633Mk .b4 := by
  let φ : Ex633Monoid →* Ex633Trunc :=
    PresentedMonoid.lift Ex633Trunc.one fun u v huv ↦ by
      rcases huv with ⟨x, y, _, rfl, rfl⟩; simp only [map_mul, FreeMonoid.lift_eval_of]
      change Ex633Trunc.two (isEx633SpecialTwo x y) =
        Ex633Trunc.two (isEx633SpecialTwo (ex633Swap x y).1 (ex633Swap x y).2)
      congr 1; cases x <;> cases y <;> rfl
  intro h; have hφ := congrArg φ h
  have h1 : φ (ex633Mk .a3 * ex633Mk .b2) = Ex633Trunc.two true := rfl
  have h2 : φ (ex633Mk .a2 * ex633Mk .b4) = Ex633Trunc.two false := rfl
  rw [h1, h2] at hφ; exact absurd (Ex633Trunc.two.inj hφ) (by decide)

/-- `Ex633Monoid` is not left cancellative. -/
theorem ex633_not_leftCancel : ¬ IsLeftCancelMul Ex633Monoid := fun h ↦ by
  have hmul : ex633Mk .c3 * (ex633Mk .a3 * ex633Mk .b2) =
      ex633Mk .c3 * (ex633Mk .a2 * ex633Mk .b4) := by simpa [mul_assoc] using ex633_eq_witness
  exact ex633Mk_a3_b2_ne (@mul_left_cancel _ _ h _ _ _ hmul)

/-- **Example (L633–657)**: `Ex633Monoid` satisfies all commutation square relations, yet
cannot be made a $k$-monoid for any `k : ℕ`. -/
theorem ex633_not_isKMonoid :
    ∀ (k : ℕ) (δ : Ex633Monoid →* Multiplicative (Fin k → ℕ)), ¬ IsKMonoid δ := fun _ _ hδ ↦
  ex633_not_leftCancel (isCancelMul_of_isKMonoid hδ).toIsLeftCancelMul

end Ex633

/-! ### 7. The Associativity Cube (`lem:associativity`) -/

section AssociativityCube

/-- **Lemma `lem:associativity`**: In a $k$-monoid `(S, δ)`, rewriting a triple product
`f * g * h` in two ways as `h'' * g'' * f''` and `h₂ * g₂ * f₂` with terminal factors in
`componentAlphabet δ i`, `componentAlphabet δ j`, and `componentAlphabet δ l` forces
`f'' = f₂`, `g'' = g₂`, and `h'' = h₂`. -/
theorem associativity_cube_of_isKMonoid {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ)
    {i j l : Fin k} {f f₁ f₂ f' f'' g g₁ g₂ g' g'' h h₁ h₂ h' h'' : S}
    (hf'' : f'' ∈ componentAlphabet δ i) (hf₂ : f₂ ∈ componentAlphabet δ i)
    (hg'' : g'' ∈ componentAlphabet δ j) (hg₂ : g₂ ∈ componentAlphabet δ j)
    (hh'' : h'' ∈ componentAlphabet δ l) (hh₂ : h₂ ∈ componentAlphabet δ l)
    (hfg : f * g = g' * f') (hf'h : f' * h = h' * f'') (hg'h' : g' * h' = h'' * g'')
    (hgh : g * h = h₁ * g₁) (hfh₁ : f * h₁ = h₂ * f₁) (hf₁g₁ : f₁ * g₁ = g₂ * f₂) :
    f'' = f₂ ∧ g'' = g₂ ∧ h'' = h₂ := by
  have heq : h'' * (g'' * f'') = h₂ * (g₂ * f₂) := calc
    h'' * (g'' * f'') = (h'' * g'') * f'' := (mul_assoc _ _ _).symm
    _ = f * (g * h) := by rw [← hg'h', mul_assoc, ← hf'h, ← mul_assoc, ← hfg, mul_assoc]
    _ = h₂ * (g₂ * f₂) := by rw [hgh, ← mul_assoc, hfh₁, mul_assoc, hf₁g₁]
  obtain ⟨hh_eq, hgf_eq⟩ := hδ.eq_of_mul_eq heq
    (by rw [mem_componentAlphabet_iff.mp hh'', mem_componentAlphabet_iff.mp hh₂])
    (by rw [size_mul, size_mul, mem_componentAlphabet_iff.mp hg'',
      mem_componentAlphabet_iff.mp hg₂, mem_componentAlphabet_iff.mp hf'',
      mem_componentAlphabet_iff.mp hf₂])
  obtain ⟨hg_eq, hf_eq⟩ := hδ.eq_of_mul_eq hgf_eq
    (by rw [mem_componentAlphabet_iff.mp hg'', mem_componentAlphabet_iff.mp hg₂])
    (by rw [mem_componentAlphabet_iff.mp hf'', mem_componentAlphabet_iff.mp hf₂])
  exact ⟨hf_eq, hg_eq, hh_eq⟩

end AssociativityCube

end Papers.arxiv_2403_18449
