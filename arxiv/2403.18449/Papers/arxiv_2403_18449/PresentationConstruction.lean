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

public import Papers.arxiv_2403_18449.KMonoidStructure
public import Papers.arxiv_2403_18449.PresentationNormalForm

/-!
# Presentation Construction for Strict $k$-Monoids (`thm:construction`, `ex:av1`)

Formalizes the end of Section 3 (lines 670–716) of Lawson and Vdovina,
*Generalizations of free monoids* (`arXiv:2403.18449`):

- Main presentation theorem (`thm:construction`):
  - `isKMonoid_squarePresentedSizeHom` and `isStrictKMonoid_squarePresentedSizeHom`: the presented
    monoid $S = X^* / \rho$ is a (strict) $k$-monoid.
  - `squarePresented_of_injective`: the canonical quotient map $X \to S$ is injective.
  - `exists_squarePresented_mulEquiv_of_isStrictKMonoid`: every strict $k$-monoid ($k \ge 1$) is
    isomorphic to one arising from a complete set of squares satisfying associativity.
- Concrete existence constructions (`ex:av1`): commuting square relations on arbitrary $k$-block
  partitions (`commSquareSwap`, `isStrictKMonoid_commSquarePresented`) and $2$-monoid
  presentations from arbitrary bijections (`twoColorSwap`, `isStrictKMonoid_twoColorSwap`).

## Source correspondence

- `GenFree2.tex`:
  - `thm:construction` (L691–698): `isKMonoid_squarePresentedSizeHom`,
    `isStrictKMonoid_squarePresentedSizeHom`, `squarePresented_of_injective`,
    `exists_squarePresented_mulEquiv_of_isStrictKMonoid`
  - `ex:av1` (L702–716): `commSquareSwap`, `completeSetOfSquares_commSquare`,
    `satisfiesAssociativity_commSquare`, `isStrictKMonoid_commSquarePresented`, `twoColorSwap`,
    `completeSetOfSquares_twoColorSwap`, `satisfiesAssociativity_twoColorSwap`,
    `isStrictKMonoid_twoColorSwap`

## Formalization Notes

None.
-/

universe u v

public section

namespace Papers.arxiv_2403_18449

/-! ### 1. Main Presentation Theorem (`thm:construction`) -/

section MainTheorem

/-- **Theorem `thm:construction` (part 1)**: if `R` is a complete set of squares satisfying the
associativity condition over `color : X → Fin k`, then `SquarePresentedMonoid color R` is a
$k$-monoid under `squarePresentedSizeHom color hR`. -/
theorem isKMonoid_squarePresentedSizeHom {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) :
    IsKMonoid (squarePresentedSizeHom color hR) := by
  let δ := squarePresentedSizeHom color hR
  have hex : ∀ (n : ℕ) (s : SquarePresentedMonoid color R) (m t : Fin k → ℕ),
      ∑ i : Fin k, m i = n → size δ s = m + t →
      ∃ s₁ s₂ : SquarePresentedMonoid color R, s = s₁ * s₂ ∧ size δ s₁ = m ∧ size δ s₂ = t := by
    intro n
    induction n with
    | zero =>
      intro s m t hsum hsz
      have hm0 : m = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      refine ⟨1, s, (one_mul s).symm, by simp [hm0], ?_⟩
      rw [hm0, zero_add] at hsz; exact hsz
    | succ n ih =>
      intro s m t hsum hsz
      have hpos : ∃ i : Fin k, 0 < m i := by
        by_contra hnone; push Not at hnone
        have hsum0 : ∑ i : Fin k, m i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hnone i)
        omega
      obtain ⟨i, hi⟩ := hpos
      have hsi : 0 < size δ s i := by
        have := congrFun hsz i; simp only [Pi.add_apply] at this; omega
      obtain ⟨a, s', hs_eq, hs'⟩ := exists_pull_letter_of_size_pos hR hA hsi
      let m' : Fin k → ℕ := m - basisVec i
      have hm_eq : basisVec i + m' = m := funext fun j ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, m', basisVec_apply]
        split_ifs with hj
        · subst hj; omega
        · simp
      have hm'_sum : ∑ j : Fin k, m' j = n := by
        have hsum_add : (∑ j : Fin k, basisVec i j) + (∑ j : Fin k, m' j) = ∑ j : Fin k, m j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ congrFun hm_eq j
        have h1 : ∑ j : Fin k, basisVec i j = 1 := by simp [basisVec_apply]
        rw [h1, hsum] at hsum_add; omega
      have hs'_sz : size δ s' = m' + t := by
        ext j
        have hj1 := congrFun hs' j
        have hj2 := congrFun hsz j
        have hmj := congrFun hm_eq j
        dsimp only [δ] at hj2 ⊢
        simp only [Pi.sub_apply, Pi.add_apply] at hj1 hj2 hmj ⊢
        omega
      obtain ⟨s₁', s₂, hs'_eq, hs₁', hs₂⟩ := ih s' m' t hm'_sum hs'_sz
      refine ⟨squareOf color R a.1 * s₁', s₂, ?_, ?_, hs₂⟩
      · rw [hs_eq, hs'_eq, mul_assoc]
      · rw [size_mul, size_squarePresentedSizeHom_of, a.2, hs₁', hm_eq]
  have huniq : ∀ (n : ℕ) (m : Fin k → ℕ) (s₁ s₂ s₁' s₂' : SquarePresentedMonoid color R),
      ∑ i : Fin k, m i = n → size δ s₁ = m → size δ s₁' = m →
      s₁ * s₂ = s₁' * s₂' → s₁ = s₁' ∧ s₂ = s₂' := by
    intro n
    induction n with
    | zero =>
      intro m s₁ s₂ s₁' s₂' hsum hm₁ hm₁' hmul
      have hm0 : m = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      have h1 : s₁ = 1 := by
        rw [← canonWord_evalNF hR hA s₁]
        have hw0 : ∀ i : Fin k, evalNF hR hA s₁ i = 1 := fun i ↦ by
          have := size_canonWord hR (evalNF hR hA s₁) i
          rw [canonWord_evalNF hR hA s₁, hm₁, hm0] at this
          exact FreeMonoid.ext (List.length_eq_zero_iff.mp this.symm)
        exact canonWord_eq_one_of hw0
      have h1' : s₁' = 1 := by
        rw [← canonWord_evalNF hR hA s₁']
        have hw0 : ∀ i : Fin k, evalNF hR hA s₁' i = 1 := fun i ↦ by
          have := size_canonWord hR (evalNF hR hA s₁') i
          rw [canonWord_evalNF hR hA s₁', hm₁', hm0] at this
          exact FreeMonoid.ext (List.length_eq_zero_iff.mp this.symm)
        exact canonWord_eq_one_of hw0
      subst h1; subst h1'
      simpa using hmul
    | succ n ih =>
      intro m s₁ s₂ s₁' s₂' hsum hm₁ hm₁' hmul
      have hpos : ∃ i : Fin k, 0 < m i := by
        by_contra hnone; push Not at hnone
        have hsum0 : ∑ i : Fin k, m i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hnone i)
        omega
      obtain ⟨i, hi⟩ := hpos
      obtain ⟨a, t₁, hs₁_eq, ht₁⟩ := exists_pull_letter_of_size_pos hR hA (hm₁.symm ▸ hi)
      obtain ⟨a', t₁', hs₁'_eq, ht₁'⟩ := exists_pull_letter_of_size_pos hR hA (hm₁'.symm ▸ hi)
      have hact : actLetter hR a.1 (evalNF hR hA (t₁ * s₂)) =
          actLetter hR a'.1 (evalNF hR hA (t₁' * s₂')) := by
        have hm : squareOf color R a.1 * (t₁ * s₂) = squareOf color R a'.1 * (t₁' * s₂') := by
          rw [← mul_assoc, ← hs₁_eq, ← mul_assoc, ← hs₁'_eq, hmul]
        have hev := congrArg (evalNF hR hA) hm
        rw [evalNF_squareOf_mul, evalNF_squareOf_mul] at hev
        exact hev
      obtain ⟨ha_eq, heval_eq⟩ :=
        actLetter_inj_same_color hR (a.2.trans a'.2.symm) hact
      have ht_mul : t₁ * s₂ = t₁' * s₂' := evalNF_injective hR hA heval_eq
      let m' : Fin k → ℕ := m - basisVec i
      have hm_eq : basisVec i + m' = m := funext fun j ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, m', basisVec_apply]
        split_ifs with hj
        · subst hj; omega
        · simp
      have hm'_sum : ∑ j : Fin k, m' j = n := by
        have hsum_add : (∑ j : Fin k, basisVec i j) + (∑ j : Fin k, m' j) = ∑ j : Fin k, m j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ congrFun hm_eq j
        have h1 : ∑ j : Fin k, basisVec i j = 1 := by simp [basisVec_apply]
        rw [h1, hsum] at hsum_add; omega
      have ht₁_m' : size δ t₁ = m' := by dsimp only [δ]; rw [ht₁, hm₁]
      have ht₁'_m' : size δ t₁' = m' := by dsimp only [δ]; rw [ht₁', hm₁']
      obtain ⟨ht_eq, hs₂_eq⟩ := ih m' t₁ s₂ t₁' s₂' hm'_sum ht₁_m' ht₁'_m' ht_mul
      exact ⟨by rw [hs₁_eq, hs₁'_eq, ha_eq, ht_eq], hs₂_eq⟩
  intro s m t hsz
  obtain ⟨s₁, s₂, hs, hs₁, hs₂⟩ := hex (∑ i : Fin k, m i) s m t rfl hsz
  exact ⟨s₁, s₂, hs, hs₁, hs₂, fun s₁' s₂' hs' hs₁' _ ↦
    (huniq (∑ i : Fin k, m i) m s₁' s₂' s₁ s₂ rfl hs₁' hs₁ (hs'.symm.trans hs))⟩

/-- **Theorem `thm:construction` (strictness)**: when every color block $X_i$ is nonempty
(`Function.Surjective color`), `SquarePresentedMonoid color R` is a strict $k$-monoid. -/
theorem isStrictKMonoid_squarePresentedSizeHom {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) (hsurj : Function.Surjective color) :
    IsStrictKMonoid (squarePresentedSizeHom color hR) := by
  refine ⟨isKMonoid_squarePresentedSizeHom hR hA, fun v ↦ ?_⟩
  let m : Fin k → ℕ := Multiplicative.toAdd v
  choose rep hrep using hsurj
  let w : NormalForm color := fun i ↦ FreeMonoid.ofList (List.replicate (m i) ⟨rep i, hrep i⟩)
  refine ⟨canonWord R w, Multiplicative.toAdd.injective (funext fun i ↦ ?_)⟩
  change size (squarePresentedSizeHom color hR) (canonWord R w) i = m i
  rw [size_canonWord hR w i]
  simp [w]

/-- **Theorem `thm:construction` (injectivity on $X$)**: the canonical map
`squareOf color R : X → SquarePresentedMonoid color R` is injective whenever `R` is a
complete set of squares satisfying associativity. -/
theorem squarePresented_of_injective {k : ℕ} {X : Type u} {color : X → Fin k}
    {R : FreeMonoid X → FreeMonoid X → Prop} (hR : CompleteSetOfSquares color R)
    (hA : SatisfiesAssociativity color R) :
    Function.Injective (squareOf color R) := by
  intro x₁ x₂ hx
  have hsz := congrArg (size (squarePresentedSizeHom color hR)) hx
  simp only [size_squarePresentedSizeHom_of] at hsz
  have hcol : color x₁ = color x₂ := basisVec_inj hsz
  have hev := congrArg (evalNF hR hA) hx
  have hrhs : ∀ (i₂ : Fin k) (_ : color x₁ = i₂) (y : ColorLetter color i₂),
      (Function.update (fun _ : Fin k ↦ (1 : FreeMonoid _)) i₂ (FreeMonoid.of y)
        (color x₁)).toList.map Subtype.val = [y.1] := by
    rintro _ rfl y; simp
  have hcon := congrArg (fun f : NormalForm color ↦ (f (color x₁)).toList.map Subtype.val) hev
  rw [evalNF_squareOf, evalNF_squareOf, Function.update_self,
    hrhs (color x₂) hcol ⟨x₂, rfl⟩] at hcon
  simpa using hcon

/-- **Theorem `thm:construction` (converse)**: every strict $k$-monoid `(S, δ)` (with $k \ge 1$ so
the partitioned generator set is nonempty) is isomorphic to `SquarePresentedMonoid color R` for a
complete set of squares `R` satisfying associativity, via an isomorphism intertwining `δ` with
`squarePresentedSizeHom`. -/
theorem exists_squarePresented_mulEquiv_of_isStrictKMonoid {k : ℕ} [NeZero k] {S : Type u}
    [Monoid S] {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsStrictKMonoid δ) :
    ∃ (X : Type u) (_ : Nonempty X) (color : X → Fin k)
      (R : FreeMonoid X → FreeMonoid X → Prop) (hR : CompleteSetOfSquares color R),
      Function.Surjective color ∧
      SatisfiesAssociativity color R ∧
      ∃ e : SquarePresentedMonoid color R ≃* S,
        ∀ s, δ (e s) = squarePresentedSizeHom color hR s := by
  let X := { a : S // ∃ i : Fin k, a ∈ componentAlphabet δ i }
  have hcol_ex : ∀ a : X, ∃ i : Fin k, a.1 ∈ componentAlphabet δ i := fun a ↦ a.2
  let color : X → Fin k := fun a ↦ Classical.choose (hcol_ex a)
  have hcolor : ∀ a : X, a.1 ∈ componentAlphabet δ (color a) :=
    fun a ↦ Classical.choose_spec (hcol_ex a)
  have hsurj : Function.Surjective color := fun i ↦ by
    obtain ⟨x, hx⟩ := hδ.exists_size_eq (basisVec i)
    refine ⟨⟨x, i, hx⟩, ?_⟩
    exact basisVec_inj ((mem_componentAlphabet_iff.mp (hcolor ⟨x, i, hx⟩)).symm.trans hx)
  let neX : Nonempty X := ⟨(hsurj 0).choose⟩
  let R : FreeMonoid X → FreeMonoid X → Prop := fun u v ↦
    ∃ a b b' a' : X, color a ≠ color b ∧ color a' = color a ∧ color b' = color b ∧
      u = FreeMonoid.of a * FreeMonoid.of b ∧ v = FreeMonoid.of b' * FreeMonoid.of a' ∧
      a.1 * b.1 = b'.1 * a'.1
  have hR : CompleteSetOfSquares color R := by
    refine ⟨?_, ?_, ?_⟩
    · rintro u v ⟨a, b, b', a', hab, ha', hb', rfl, rfl, _⟩
      exact ⟨a, b, b', a', hab, ha', hb', rfl, rfl⟩
    · rintro u v ⟨a, b, b', a', hab, ha', hb', rfl, rfl, hmul⟩
      exact ⟨b', a', a, b, by rw [hb', ha']; exact hab.symm, hb'.symm, ha'.symm, rfl, rfl,
        hmul.symm⟩
    · intro a b hab
      obtain ⟨⟨⟨b', hb'⟩, ⟨a', ha'⟩⟩, hmul, huniq⟩ :=
        existsUnique_comm_square hδ.1 (hcolor a) (hcolor b)
      have hb'c : color ⟨b', color b, hb'⟩ = color b :=
        basisVec_inj ((mem_componentAlphabet_iff.mp (hcolor ⟨b', color b, hb'⟩)).symm.trans hb')
      have ha'c : color ⟨a', color a, ha'⟩ = color a :=
        basisVec_inj ((mem_componentAlphabet_iff.mp (hcolor ⟨a', color a, ha'⟩)).symm.trans ha')
      refine ⟨(⟨b', color b, hb'⟩, ⟨a', color a, ha'⟩),
        ⟨hb'c, ha'c, a, b, _, _, hab, ha'c, hb'c, rfl, rfl, hmul⟩, ?_⟩
      rintro ⟨p₁, p₂⟩ ⟨hp₁, hp₂, u₁, v₁, v₁', u₁', _, hu₁', hv₁', heq₁, heq₂, hmul'⟩
      obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq₁
      obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq₂
      have hp1_mem : p₁.1 ∈ componentAlphabet δ (color b) := by rw [← hp₁]; exact hcolor p₁
      have hp2_mem : p₂.1 ∈ componentAlphabet δ (color a) := by rw [← hp₂]; exact hcolor p₂
      have hq := huniq (⟨p₁.1, hp1_mem⟩, ⟨p₂.1, hp2_mem⟩) hmul'
      exact Prod.ext (Subtype.ext (congrArg (fun q ↦ q.1.1) hq))
        (Subtype.ext (congrArg (fun q ↦ q.2.1) hq))
  have hA : SatisfiesAssociativity color R := by
    intro a a₁ a₂ a' a'' b b₁ b₂ b' b'' c c₁ c₂ c' c'' h1 h2 h3 h4 h5 h6
    rcases h1 with ⟨_, _, _, _, _, ha', hb', heq11, heq12, hm1⟩
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq11
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq12
    rcases h2 with ⟨_, _, _, _, _, ha'', hc', heq21, heq22, hm2⟩
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq21
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq22
    rcases h3 with ⟨_, _, _, _, _, hb'', hc'', heq31, heq32, hm3⟩
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq31
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq32
    rcases h4 with ⟨_, _, _, _, _, hb₁, hc₁, heq41, heq42, hm4⟩
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq41
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq42
    rcases h5 with ⟨_, _, _, _, _, ha₁, hc₂, heq51, heq52, hm5⟩
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq51
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq52
    rcases h6 with ⟨_, _, _, _, _, ha₂, hb₂, heq61, heq62, hm6⟩
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq61
    obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq62
    have ha''_m : a''.1 ∈ componentAlphabet δ (color a) := by
      rw [← ha', ← ha'']; exact hcolor a''
    have ha₂_m : a₂.1 ∈ componentAlphabet δ (color a) := by
      rw [← ha₁, ← ha₂]; exact hcolor a₂
    have hb''_m : b''.1 ∈ componentAlphabet δ (color b) := by
      rw [← hb', ← hb'']; exact hcolor b''
    have hb₂_m : b₂.1 ∈ componentAlphabet δ (color b) := by
      rw [← hb₁, ← hb₂]; exact hcolor b₂
    have hc''_m : c''.1 ∈ componentAlphabet δ (color c) := by
      rw [← hc', ← hc'']; exact hcolor c''
    have hc₂_m : c₂.1 ∈ componentAlphabet δ (color c) := by
      rw [← hc₁, ← hc₂]; exact hcolor c₂
    have hcube := associativity_cube_of_isKMonoid hδ.1 ha''_m ha₂_m hb''_m hb₂_m hc''_m hc₂_m
      hm1 hm2 hm3 hm4 hm5 hm6
    exact ⟨Subtype.ext hcube.1, Subtype.ext hcube.2.1, Subtype.ext hcube.2.2⟩
  let φ : SquarePresentedMonoid color R →* S :=
    PresentedMonoid.lift Subtype.val fun u v huv ↦ by
      obtain ⟨a, b, b', a', _, _, _, rfl, rfl, hmul⟩ := huv
      simpa [map_mul, FreeMonoid.lift_eval_of] using hmul
  have hφ_surj : Function.Surjective φ := fun s ↦ by
    obtain ⟨l, rfl⟩ := exists_list_irreducible_prod hδ.1 s
    have hl : ∀ p : {x : S // Irreducible x}, ∃ x : X, x.1 = p.1 := fun p ↦ by
      obtain ⟨i, hi⟩ := (irreducible_iff_exists_size_eq_basisVec hδ.1).mp p.2
      exact ⟨⟨p.1, i, hi⟩, rfl⟩
    choose g hg using hl
    refine ⟨PresentedMonoid.mk R (FreeMonoid.ofList (l.map g)), ?_⟩
    change FreeMonoid.lift Subtype.val (FreeMonoid.ofList (l.map g)) = (l.map Subtype.val).prod
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, hg,
        List.prod_cons, ih]
  have hφ_inj : Function.Injective φ := fun s₁ s₂ hs ↦ by
    let fComp : (i : Fin k) → ColorLetter color i → componentAlphabet δ i :=
      fun _ x ↦ ⟨x.1.1, by cases x with | mk x hx => cases hx; exact hcolor x⟩
    let mkComp : (i : Fin k) → FreeMonoid (ColorLetter color i) →* componentSubmonoid δ i :=
      fun i ↦ (freeMonoidComponentEquiv hδ.1 i).toMonoidHom.comp (FreeMonoid.map (fComp i))
    have hmkComp_inj : ∀ i : Fin k, Function.Injective (mkComp i) := fun i ↦ by
      refine (freeMonoidComponentEquiv hδ.1 i).injective.comp (fun u₁ u₂ hu ↦ ?_)
      have hf_inj : Function.Injective (fComp i) := fun _ _ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : componentAlphabet δ i ↦ z.1) h))
      have hlist : u₁.toList.map (fComp i) = u₂.toList.map (fComp i) := by
        simpa [FreeMonoid.toList_map] using congrArg FreeMonoid.toList hu
      exact FreeMonoid.ext (List.map_injective_iff.mpr hf_inj hlist)
    have hφ_canon : ∀ w : NormalForm color,
        φ (canonWord R w) = ((List.finRange k).map fun i ↦ (mkComp i (w i) : S)).prod := fun w ↦ by
      simp only [canonWord_def, map_list_prod, List.map_map]
      apply congrArg List.prod
      refine List.map_congr_left fun i _ ↦ ?_
      change φ (evalColorWord R (w i)) = (mkComp i (w i) : S)
      induction (w i) using FreeMonoid.mulRecOn with
      | one => simp
      | of_mul x u ih =>
        have hmul : evalColorWord R (FreeMonoid.of x * u) =
            squareOf color R x.1 * evalColorWord R u := by
          simp [evalColorWord_def, map_mul, squareMk_of]
        rw [hmul, map_mul, ih, map_mul, Submonoid.coe_mul]
        congr 1
    rw [← canonWord_evalNF hR hA s₁, ← canonWord_evalNF hR hA s₂] at hs
    rw [hφ_canon, hφ_canon] at hs
    have hf_eq : (fun i ↦ mkComp i (evalNF hR hA s₁ i)) =
        (fun i ↦ mkComp i (evalNF hR hA s₂ i)) := by
      obtain ⟨f, _, huniq⟩ := existsUnique_component_prod hδ.1
        ((List.finRange k).map fun i ↦ (mkComp i (evalNF hR hA s₁ i) : S)).prod
      exact (huniq _ rfl).trans (huniq _ hs.symm).symm
    have hev_eq : evalNF hR hA s₁ = evalNF hR hA s₂ := funext fun i ↦
      hmkComp_inj i (congrFun hf_eq i)
    exact evalNF_injective hR hA hev_eq
  refine ⟨X, neX, color, R, hR, hsurj, hA, MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, fun s ↦ ?_⟩
  induction s using PresentedMonoid.inductionOn with
  | h w =>
    induction w using FreeMonoid.mulRecOn with
    | one => simp
    | of_mul a u ih =>
      have hmk : PresentedMonoid.mk R (FreeMonoid.of a * u) =
          squareOf color R a * PresentedMonoid.mk R u := by
        rw [map_mul]; rfl
      rw [hmk, map_mul, map_mul, map_mul, ih]
      congr 1
      apply Multiplicative.toAdd.injective
      change size δ (φ (squareOf color R a)) =
        size (squarePresentedSizeHom color hR) (squareOf color R a)
      rw [size_squarePresentedSizeHom_of]
      exact hcolor a

end MainTheorem

/-! ### 2. Example `ex:av1`: Concrete Existences from `thm:construction` -/

section ExampleAv1

/-- Commuting square swap `a b ↦ (b, a)` on any $k$-colored alphabet `color : X → Fin k`. -/
@[expose] def commSquareSwap {k : ℕ} {X : Type u} (_color : X → Fin k) :
    ∀ a b : X, _color a ≠ _color b → X × X :=
  fun a b _ ↦ (b, a)

lemma commSquareSwap_def {k : ℕ} {X : Type u} (color : X → Fin k) (a b : X)
    (h : color a ≠ color b) : commSquareSwap color a b h = (b, a) := rfl

/-- Commuting squares satisfy `CompleteSetOfSquares`. -/
theorem completeSetOfSquares_commSquare {k : ℕ} {X : Type u} (color : X → Fin k) :
    CompleteSetOfSquares color (squareRelsOfSwap color (commSquareSwap color)) :=
  completeSetOfSquares_of_swap color (commSquareSwap color)
    (fun _ _ _ ↦ ⟨rfl, rfl⟩) (fun _ _ _ ↦ rfl)

/-- Commuting squares satisfy `SatisfiesAssociativity`. -/
theorem satisfiesAssociativity_commSquare {k : ℕ} {X : Type u} (color : X → Fin k) :
    SatisfiesAssociativity color (squareRelsOfSwap color (commSquareSwap color)) := by
  intro a a₁ a₂ a' a'' b b₁ b₂ b' b'' c c₁ c₂ c' c'' h1 h2 h3 h4 h5 h6
  rcases h1 with ⟨_, _, _, ha1, ha2⟩
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj ha1
  obtain ⟨hb', ha'⟩ := freeMonoid_of_mul_of_inj ha2
  rcases h2 with ⟨_, _, _, h21, h22⟩
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj h21
  obtain ⟨hc', ha''⟩ := freeMonoid_of_mul_of_inj h22
  rcases h3 with ⟨_, _, _, h31, h32⟩
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj h31
  obtain ⟨hc'', hb''⟩ := freeMonoid_of_mul_of_inj h32
  rcases h4 with ⟨_, _, _, h41, h42⟩
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj h41
  obtain ⟨hc₁, hb₁⟩ := freeMonoid_of_mul_of_inj h42
  rcases h5 with ⟨_, _, _, h51, h52⟩
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj h51
  obtain ⟨hc₂, ha₁⟩ := freeMonoid_of_mul_of_inj h52
  rcases h6 with ⟨_, _, _, h61, h62⟩
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj h61
  obtain ⟨hb₂, ha₂⟩ := freeMonoid_of_mul_of_inj h62
  simp only [commSquareSwap_def] at hb' ha' hc' ha'' hc'' hb'' hc₁ hb₁ hc₂ ha₁ hb₂ ha₂
  exact ⟨by rw [ha'', ha', ha₂, ha₁],
    by rw [hb'', hb', hb₂, hb₁],
    by rw [hc'', hc', hc₂, hc₁]⟩

/-- **Example `ex:av1` (part 1)**: any surjective $k$-coloring `color : X → Fin k` yields a
strict $k$-monoid via commuting square presentations. -/
theorem isStrictKMonoid_commSquarePresented {k : ℕ} {X : Type u} (color : X → Fin k)
    (hsurj : Function.Surjective color) :
    IsStrictKMonoid (squarePresentedSizeHom color (completeSetOfSquares_commSquare color)) :=
  isStrictKMonoid_squarePresentedSizeHom (completeSetOfSquares_commSquare color)
    (satisfiesAssociativity_commSquare color) hsurj

/-- **Example `ex:av1` (part 2, $k = 2$ non-commuting square builder)**: any bijection
`e : α × β ≃ β × α` defines a complete set of squares over `α ⊕ β` (`k = 2`) where
associativity holds vacuously, producing a strict $2$-monoid whenever `α` and `β` are nonempty. -/
@[expose] def twoColorSwap {α : Type u} {β : Type v} (e : α × β ≃ β × α) :
    ∀ x y : α ⊕ β, Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) x ≠
      Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) y → (α ⊕ β) × (α ⊕ β)
  | .inl a, .inr b, _ => (.inr (e (a, b)).1, .inl (e (a, b)).2)
  | .inr b, .inl a, _ => (.inl (e.symm (b, a)).1, .inr (e.symm (b, a)).2)
  | .inl _, .inl _, h => False.elim (h rfl)
  | .inr _, .inr _, h => False.elim (h rfl)

lemma twoColorSwap_inl_inr {α : Type u} {β : Type v} (e : α × β ≃ β × α) (a : α) (b : β)
    (h : Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) (.inl a) ≠
      Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (.inr b)) :
    twoColorSwap e (.inl a) (.inr b) h = (.inr (e (a, b)).1, .inl (e (a, b)).2) := rfl

lemma twoColorSwap_inr_inl {α : Type u} {β : Type v} (e : α × β ≃ β × α) (b : β) (a : α)
    (h : Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1) (.inr b) ≠
      Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (.inl a)) :
    twoColorSwap e (.inr b) (.inl a) h = (.inl (e.symm (b, a)).1, .inr (e.symm (b, a)).2) := rfl

/-- `twoColorSwap e` yields a `CompleteSetOfSquares` on `α ⊕ β`. -/
theorem completeSetOfSquares_twoColorSwap {α : Type u} {β : Type u} (e : α × β ≃ β × α) :
    CompleteSetOfSquares (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1))
      (squareRelsOfSwap (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) (twoColorSwap e)) := by
  refine completeSetOfSquares_of_swap _ (twoColorSwap e) ?_ ?_
  · intro x y h
    rcases x with a | b <;> rcases y with a' | b'
    · exact False.elim (h rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact False.elim (h rfl)
  · intro x y h
    rcases x with a | b <;> rcases y with a' | b'
    · exact False.elim (h rfl)
    · simp [twoColorSwap_inl_inr, twoColorSwap_inr_inl]
    · simp [twoColorSwap_inl_inr, twoColorSwap_inr_inl]
    · exact False.elim (h rfl)

/-- Associativity holds vacuously for `k = 2`. -/
theorem satisfiesAssociativity_twoColorSwap {α : Type u} {β : Type u} (e : α × β ≃ β × α) :
    SatisfiesAssociativity (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1))
      (squareRelsOfSwap (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)) (twoColorSwap e)) := by
  have hcol := completeSetOfSquares_twoColorSwap e
  let col : α ⊕ β → Fin 2 := Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1)
  intro a _ _ a' _ b _ _ b' _ c _ _ c' _ h1 h2 h3 _ _ _
  obtain ⟨_, _, _, _, hab, ha', hb', heq11, heq12⟩ := hcol.1 _ _ h1
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq11
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq12
  obtain ⟨_, _, _, _, ha'c, _, hc', heq21, heq22⟩ := hcol.1 _ _ h2
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq21
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq22
  obtain ⟨_, _, _, _, hb'c', _, _, heq31, _⟩ := hcol.1 _ _ h3
  obtain ⟨rfl, rfl⟩ := freeMonoid_of_mul_of_inj heq31
  change col a ≠ col b at hab
  change col a' = col a at ha'
  change col b' = col b at hb'
  change col a' ≠ col c at ha'c
  change col c' = col c at hc'
  change col b' ≠ col c' at hb'c'
  have h2_diff : ∀ i j l : Fin 2, i ≠ j → i ≠ l → j ≠ l → False := by
    intro i j l hij hil hjl
    omega
  exact False.elim (h2_diff (col a) (col b) (col c) hab (by rw [← ha']; exact ha'c)
    (by rw [← hb', ← hc']; exact hb'c'))

/-- **Example `ex:av1` (part 2)**: any bijection `e : α × β ≃ β × α` on nonempty types yields a
strict $2$-monoid. -/
theorem isStrictKMonoid_twoColorSwap {α : Type u} {β : Type u} [Nonempty α] [Nonempty β]
    (e : α × β ≃ β × α) :
    IsStrictKMonoid (squarePresentedSizeHom
      (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ 1))
      (completeSetOfSquares_twoColorSwap e)) := by
  refine isStrictKMonoid_squarePresentedSizeHom (completeSetOfSquares_twoColorSwap e)
    (satisfiesAssociativity_twoColorSwap e) fun i ↦ ?_
  fin_cases i
  · exact ⟨.inl (Classical.arbitrary α), rfl⟩
  · exact ⟨.inr (Classical.arbitrary β), rfl⟩

end ExampleAv1

end Papers.arxiv_2403_18449
