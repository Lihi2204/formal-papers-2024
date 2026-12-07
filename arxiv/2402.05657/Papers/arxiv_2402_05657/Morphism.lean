module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Renard, Michel Rigo, Markus A.
   Whiteland, "q-Parikh matrices and q-deformed binomial coefficients of words",
   arXiv:2402.05657, https://arxiv.org/abs/2402.05657, DOI:
   https://doi.org/10.1016/j.disc.2024.114381. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05657.SubwordWeights

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# $q$-Binomials Under Word Morphisms (`arXiv:2402.05657`)

This module formalizes under standard Lean axioms the expansion of $q$-binomial coefficients
$\binom{\varphi(w)}{u}_q$ under arbitrary and $r$-uniform word morphisms (for $u \ne \varepsilon$,
together with the $u = \varepsilon$ boundary counterexample), following Section 4.2 of Renard,
Rigo, and Whiteland (*$q$-Parikh matrices and $q$-deformed binomial coefficients of words*,
`arXiv:2402.05657`).

## Main declarations

- `Papers.arxiv_2402_05657.listConsEmb`,
  `Papers.arxiv_2402_05657.pairwiseDisjoint_listConsEmb`,
  `Papers.arxiv_2402_05657.nonemptyFactorizations`,
  `Papers.arxiv_2402_05657.pointedTail`,
  `Papers.arxiv_2402_05657.pointedFactorizations`,
  `Papers.arxiv_2402_05657.morphismFactorProd`,
  `Papers.arxiv_2402_05657.morphismExponent`,
  `Papers.arxiv_2402_05657.uniformMorphismExponent`:
  combinatorial block and pointed factorizations and exponents for $q$-binomials under word
  morphisms.
- `Papers.arxiv_2402_05657.qBinomial_flatMap_eq_sum`,
  `Papers.arxiv_2402_05657.qBinomial_flatMap_eq_sum_of_uniform`,
  `Papers.arxiv_2402_05657.not_morphismFormula_of_nil`:
  morphism expansion formula for $u \ne \varepsilon$, $r$-uniform specialization, and disproof of
  the unguarded $u = \varepsilon$ boundary case.

## Source correspondence

- `parikh.tex`, Section 4.2:
  - Preliminary morphism formula and $r$-uniform specialization (lines 1155–1164):
    `nonemptyFactorizations`, `pointedTail`, `pointedFactorizations`, `morphismFactorProd`,
    `morphismExponent`, `uniformMorphismExponent`, `qBinomial_flatMap_eq_sum`,
    `qBinomial_flatMap_eq_sum_of_uniform`, `not_morphismFormula_of_nil`.

## Formalization Notes

- **Preliminary morphism display formula (`parikh.tex`, lines 1155–1161)**: the displayed sum
  $\sum_{\ell=1}^{|u|} \cdots$ is stated for $u \in B^*$ rather than $u \in B^+$
  ($u \ne \varepsilon$).
  At $u = \varepsilon$, the outer sum $\sum_{\ell=1}^0$ evaluates to $0$ whereas
  $\binom{\varphi(w)}{\varepsilon}_q = 1 \ne 0$ (`not_morphismFormula_of_nil`); adding
  `hu : u ≠ []` repairs the identity (`qBinomial_flatMap_eq_sum`,
  `qBinomial_flatMap_eq_sum_of_uniform`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2402_05657

open scoped LaurentPolynomial Polynomial

/-! ### Preliminary helpers on `toLaurent` and list slices -/

section Helpers

private lemma coeff_toLaurent_natCast (p : Polynomial ℤ) (n : ℕ) :
    (Polynomial.toLaurent p).coeff (n : ℤ) = p.coeff n := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ _

private lemma toLaurent_inj {p q : Polynomial ℤ}
    (h : Polynomial.toLaurent p = Polynomial.toLaurent q) : p = q := by
  ext n
  rw [← coeff_toLaurent_natCast p n, ← coeff_toLaurent_natCast q n, h]

private lemma map_natCast_inj {p q : Polynomial ℕ}
    (h : p.map (Nat.castRingHom ℤ) = q.map (Nat.castRingHom ℤ)) : p = q :=
  Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective h

private lemma eq_of_toLaurent_map_eq {p q : Polynomial ℕ}
    (h : Polynomial.toLaurent (p.map (Nat.castRingHom ℤ)) =
      Polynomial.toLaurent (q.map (Nat.castRingHom ℤ))) : p = q :=
  map_natCast_inj (toLaurent_inj h)

private lemma drop_take_eq_cons {α : Type*} {z : List α} {i r : ℕ}
    (hr : 1 ≤ r) (hir : i + r ≤ z.length) :
    (z.drop i).take r = z[i]'(by omega) :: (z.drop (i + 1)).take (r - 1) := by
  have hi : i < z.length := by omega
  conv_lhs => rw [← List.cons_getElem_drop_succ (h := hi)]
  cases r with
  | zero => omega
  | succ m => rw [List.take_succ_cons]; simp

end Helpers

/-! ### Preliminary morphism formula -/

section MorphismFormula

/-- Embedding prepending a fixed list element `x : γ` onto `List γ`. -/
def listConsEmb {γ : Type*} (x : γ) : List γ ↪ List γ where
  toFun xs := x :: xs
  inj' _ _ h := (List.cons.inj h).2

@[simp] lemma listConsEmb_apply {γ : Type*} (x : γ) (xs : List γ) :
    listConsEmb x xs = x :: xs := by rfl

/-- Prepended-block images `f k` mapped by `listConsEmb (u.take k)` are pairwise disjoint over
`1 ≤ k ≤ u.length`. -/
lemma pairwiseDisjoint_listConsEmb {β : Type*} (u : List β) (f : ℕ → Finset (List (List β))) :
    (Finset.Icc 1 u.length : Set ℕ).PairwiseDisjoint
      (fun k ↦ (f k).map (listConsEmb (u.take k))) := by
  intro k₁ hk₁ k₂ hk₂ hne
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro xs h₁ h₂
  rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_map.mp h₂ with ⟨_, _, heq⟩
  rw [listConsEmb_apply, listConsEmb_apply] at heq
  have hlen := congrArg List.length (List.cons.inj heq).1
  simp only [List.length_take, min_eq_left (Finset.mem_Icc.mp hk₁).2,
    min_eq_left (Finset.mem_Icc.mp hk₂).2] at hlen
  exact hne hlen.symm

/-- All factorizations of a word $u$ into $\ell$ nonempty blocks $u_1, \dots, u_\ell \in B^+$
satisfying $u_1 \cdots u_\ell = u$. -/
def nonemptyFactorizations {β : Type*} : ℕ → List β → Finset (List (List β))
  | 0, u => match u with | [] => {[]} | _ :: _ => ∅
  | ℓ + 1, u =>
      (Finset.Icc 1 u.length).disjiUnion
        (fun k ↦ (nonemptyFactorizations ℓ (u.drop k)).map (listConsEmb (u.take k)))
        (pairwiseDisjoint_listConsEmb u fun k ↦ nonemptyFactorizations ℓ (u.drop k))

/-- Base unfolding of `nonemptyFactorizations 0`. -/
lemma nonemptyFactorizations_zero_def {β : Type*} (u : List β) :
    nonemptyFactorizations 0 u = match u with | [] => {[]} | _ :: _ => ∅ := by rfl

private lemma nonemptyFactorizations_succ_def {β : Type*} (ℓ : ℕ) (u : List β) :
    nonemptyFactorizations (ℓ + 1) u =
      (Finset.Icc 1 u.length).disjiUnion
        (fun k ↦ (nonemptyFactorizations ℓ (u.drop k)).map (listConsEmb (u.take k)))
        (pairwiseDisjoint_listConsEmb u fun k ↦ nonemptyFactorizations ℓ (u.drop k)) := by
  conv_lhs => rw [nonemptyFactorizations]

@[simp, grind =] lemma mem_nonemptyFactorizations {β : Type*} {ℓ : ℕ} {u : List β}
    {us : List (List β)} :
    us ∈ nonemptyFactorizations ℓ u ↔
      us.length = ℓ ∧ (∀ v ∈ us, v ≠ []) ∧ us.flatten = u := by
  induction ℓ generalizing u us with
  | zero =>
    cases u with
    | nil =>
      rw [nonemptyFactorizations_zero_def]
      simp only [Finset.mem_singleton]
      exact ⟨by rintro rfl; simp, fun ⟨hlen, _, _⟩ ↦ List.length_eq_zero_iff.mp hlen⟩
    | cons b u' =>
      rw [nonemptyFactorizations_zero_def]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hlen, _, hflat⟩
      rw [List.length_eq_zero_iff.mp hlen] at hflat
      simp at hflat
  | succ ℓ ih =>
    rw [nonemptyFactorizations_succ_def]
    simp only [Finset.mem_disjiUnion, Finset.mem_Icc, Finset.mem_map, listConsEmb_apply]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, us', hus', rfl⟩
      rw [ih] at hus'
      refine ⟨by simp [hus'.1], ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · intro hnil
          have := congrArg List.length hnil
          simp only [List.length_take, min_eq_left hk2, List.length_nil] at this
          omega
        · exact hus'.2.1 v hv'
      · simp only [List.flatten_cons, hus'.2.2, List.take_append_drop]
    · rintro ⟨hlen, hne, hflat⟩
      cases us with
      | nil => simp at hlen
      | cons v us' =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [List.flatten_cons] at hflat
        have hv_ne : v ≠ [] := hne v List.mem_cons_self
        have hv_pos : 1 ≤ v.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hv_ne)
        have hv_le : v.length ≤ u.length := by rw [← hflat, List.length_append]; omega
        refine ⟨v.length, ⟨hv_pos, hv_le⟩, us', ?_, ?_⟩
        · rw [ih]
          refine ⟨hlen, fun x hx ↦ hne x (List.mem_cons_of_mem v hx), ?_⟩
          simpa using congrArg (List.drop v.length) hflat
        · have htake := congrArg (List.take v.length) hflat
          simp only [List.take_left] at htake
          rw [← htake]

private lemma length_le_flatten_of_forall_ne_nil {β : Type*} :
    ∀ {us : List (List β)}, (∀ v ∈ us, v ≠ []) → us.length ≤ us.flatten.length
  | [], _ => by simp
  | v :: us, h => by
    have hv : 1 ≤ v.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr (h v List.mem_cons_self))
    have ih := length_le_flatten_of_forall_ne_nil fun x hx ↦ h x (List.mem_cons_of_mem v hx)
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

private lemma nonemptyFactorizations_eq_empty_of_gt {β : Type*} {ℓ : ℕ} {u : List β}
    (hgt : u.length < ℓ) : nonemptyFactorizations ℓ u = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro us hus
  rcases mem_nonemptyFactorizations.mp hus with ⟨hlen, hne, hflat⟩
  have hle := length_le_flatten_of_forall_ne_nil hne
  rw [hlen, hflat] at hle
  omega

/-- Concatenation $a_1 w_1 \cdots a_\ell w_\ell$ of a list of pointed word blocks
$[(a_1, w_1), \dots, (a_\ell, w_\ell)]$. -/
def pointedTail {α : Type*} (aws : List (α × List α)) : List α :=
  aws.flatMap fun p ↦ p.1 :: p.2

/-- Definitional unfolding of `pointedTail`. -/
lemma pointedTail_def {α : Type*} (aws : List (α × List α)) :
    pointedTail aws = aws.flatMap fun p ↦ p.1 :: p.2 := by rfl

@[simp, grind =] lemma pointedTail_nil {α : Type*} : pointedTail ([] : List (α × List α)) = [] := by
  rfl

@[simp, grind =] lemma pointedTail_cons {α : Type*} (p : α × List α) (aws : List (α × List α)) :
    pointedTail (p :: aws) = p.1 :: (p.2 ++ pointedTail aws) := by rfl

@[simp, grind =] lemma pointedTail_append {α : Type*} (xs ys : List (α × List α)) :
    pointedTail (xs ++ ys) = pointedTail xs ++ pointedTail ys := by
  simp [pointedTail_def, List.flatMap_append]

/-- All pointed factorizations $(w_0, [(a_1, w_1), \dots, (a_\ell, w_\ell)])$ of a word $w \in A^*$
satisfying $w = w_0 a_1 w_1 \cdots a_\ell w_\ell$ with $w_0, w_1, \dots, w_\ell \in A^*$ and
$a_1, \dots, a_\ell \in A$. -/
def pointedFactorizations {α : Type*} : ℕ → List α → Finset (List α × List (α × List α))
  | 0, w => {(w, [])}
  | _ + 1, [] => ∅
  | ℓ + 1, a :: w =>
      ((pointedFactorizations ℓ w).map
        ⟨fun f ↦ ([], (a, f.1) :: f.2),
          fun f₁ f₂ h ↦ by
            have h2 := (Prod.mk.inj h).2
            have hcons := List.cons.inj h2
            exact Prod.ext (Prod.mk.inj hcons.1).2 hcons.2⟩).disjUnion
      ((pointedFactorizations (ℓ + 1) w).map
        ⟨fun f ↦ (a :: f.1, f.2),
          fun f₁ f₂ h ↦ by
            have hp := Prod.mk.inj h
            exact Prod.ext (List.cons.inj hp.1).2 hp.2⟩)
      (by
        rw [Finset.disjoint_left]
        intro f h₁ h₂
        rcases Finset.mem_map.mp h₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp h₂ with ⟨_, _, heq⟩
        exact absurd (Prod.mk.inj heq).1 (by simp))

/-- Base unfolding of `pointedFactorizations 0`. -/
lemma pointedFactorizations_zero_def {α : Type*} (w : List α) :
    pointedFactorizations 0 w = {(w, [])} := by
  cases w <;> rfl

@[simp, grind =] lemma mem_pointedFactorizations {α : Type*} {ℓ : ℕ} {w : List α}
    {f : List α × List (α × List α)} :
    f ∈ pointedFactorizations ℓ w ↔ f.2.length = ℓ ∧ f.1 ++ pointedTail f.2 = w := by
  induction w generalizing ℓ f with
  | nil =>
    cases ℓ with
    | zero =>
      simp only [pointedFactorizations, Finset.mem_singleton]
      rcases f with ⟨w₀, aws⟩
      constructor
      · rintro ⟨rfl, rfl⟩; simp
      · rintro ⟨hlen, hcat⟩
        obtain rfl := List.length_eq_zero_iff.mp hlen
        simp only [pointedTail_nil, List.append_nil] at hcat
        subst hcat; rfl
    | succ ℓ =>
      simp only [pointedFactorizations, Finset.notMem_empty, false_iff]
      rintro ⟨hlen, hcat⟩
      cases haws : f.2 with
      | nil => simp [haws] at hlen
      | cons p rest => simp [haws] at hcat
  | cons a w ih =>
    cases ℓ with
    | zero =>
      simp only [pointedFactorizations, Finset.mem_singleton]
      rcases f with ⟨w₀, aws⟩
      constructor
      · rintro ⟨rfl, rfl⟩; simp
      · rintro ⟨hlen, hcat⟩
        obtain rfl := List.length_eq_zero_iff.mp hlen
        simp only [pointedTail_nil, List.append_nil] at hcat
        subst hcat; rfl
    | succ ℓ =>
      simp only [pointedFactorizations, Finset.mem_disjUnion, Finset.mem_map]
      rcases f with ⟨w₀, aws⟩
      constructor
      · rintro (⟨⟨w₁, aws'⟩, hf, heq⟩ | ⟨⟨w₀', aws'⟩, hf, heq⟩)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rw [ih] at hf
          simp [hf.1, hf.2]
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rw [ih] at hf
          simp [hf.1, hf.2]
      · rintro ⟨hlen, hcat⟩
        cases w₀ with
        | nil =>
          cases aws with
          | nil => simp at hlen
          | cons p aws' =>
            rcases p with ⟨a₁, w₁⟩
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            simp only [List.nil_append, pointedTail_cons, List.cons.injEq] at hcat
            rcases hcat with ⟨rfl, hcat'⟩
            left
            exact ⟨(w₁, aws'), ih.mpr ⟨hlen, hcat'⟩, rfl⟩
        | cons c w₀' =>
          simp only [List.cons_append, List.cons.injEq] at hcat
          rcases hcat with ⟨rfl, hcat'⟩
          right
          exact ⟨(w₀', aws), ih.mpr ⟨hlen, hcat'⟩, rfl⟩

/-- Product $\prod_{i=1}^\ell \binom{\varphi(a_i)}{u_i}_q$ of block $q$-binomials for a word
morphism $\varphi$. -/
noncomputable def morphismFactorProd {α β : Type*} [DecidableEq β] (φ : α → List β)
    (us : List (List β)) (aws : List (α × List α)) : Polynomial ℕ :=
  ∏ i : Fin (min us.length aws.length),
    qBinomial (φ (aws[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).1)
      (us[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))

/-- Definitional unfolding of `morphismFactorProd`. -/
lemma morphismFactorProd_def {α β : Type*} [DecidableEq β] (φ : α → List β)
    (us : List (List β)) (aws : List (α × List α)) :
    morphismFactorProd φ us aws =
      ∏ i : Fin (min us.length aws.length),
        qBinomial (φ (aws[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).1)
          (us[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))) := by rfl

@[simp, grind =] lemma morphismFactorProd_nil_left {α β : Type*} [DecidableEq β] (φ : α → List β)
    (aws : List (α × List α)) : morphismFactorProd φ [] aws = 1 := by
  simp [morphismFactorProd_def]

@[simp, grind =] lemma morphismFactorProd_cons_cons {α β : Type*} [DecidableEq β] (φ : α → List β)
    (u₁ : List β) (us : List (List β)) (p : α × List α) (aws : List (α × List α)) :
    morphismFactorProd φ (u₁ :: us) (p :: aws) =
      qBinomial (φ p.1) u₁ * morphismFactorProd φ us aws := by
  rw [morphismFactorProd_def, morphismFactorProd_def]
  have hmin : min (u₁ :: us).length (p :: aws).length = min us.length aws.length + 1 := by
    simp [Nat.succ_min_succ]
  let f : Fin (min us.length aws.length + 1) → Polynomial ℕ := fun i ↦
    qBinomial (φ ((p :: aws)[(i : ℕ)]'(by have := i.isLt; simp; omega)).1)
      ((u₁ :: us)[(i : ℕ)]'(by have := i.isLt; simp; omega))
  exact (Fin.prod_congr' f hmin).trans (Fin.prod_univ_succ f)

/-- Correction exponent
$\sum_{i=1}^\ell |u_i|(|\varphi(w_i a_{i+1} \cdots a_\ell w_\ell)| - |u_{i+1} \cdots u_\ell|)$
in the morphism formula for $\binom{\varphi(w)}{u}_q$. -/
def morphismExponent {α β : Type*} (φ : α → List β)
    (us : List (List β)) (aws : List (α × List α)) : ℕ :=
  ∑ i : Fin (min us.length aws.length),
    (us[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).length *
      ((((aws[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).2 ++
            pointedTail (aws.drop ((i : ℕ) + 1))).flatMap φ).length -
        (us.drop ((i : ℕ) + 1)).flatten.length)

/-- Definitional unfolding of `morphismExponent`. -/
lemma morphismExponent_def {α β : Type*} (φ : α → List β)
    (us : List (List β)) (aws : List (α × List α)) :
    morphismExponent φ us aws =
      ∑ i : Fin (min us.length aws.length),
        (us[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).length *
          ((((aws[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).2 ++
                pointedTail (aws.drop ((i : ℕ) + 1))).flatMap φ).length -
            (us.drop ((i : ℕ) + 1)).flatten.length) := by rfl

@[simp, grind =] lemma morphismExponent_nil_left {α β : Type*} (φ : α → List β)
    (aws : List (α × List α)) : morphismExponent φ [] aws = 0 := by
  simp [morphismExponent_def]

@[simp, grind =] lemma morphismExponent_cons_cons {α β : Type*} (φ : α → List β)
    (u₁ : List β) (us : List (List β)) (p : α × List α) (aws : List (α × List α)) :
    morphismExponent φ (u₁ :: us) (p :: aws) =
      u₁.length * (((p.2 ++ pointedTail aws).flatMap φ).length - us.flatten.length) +
        morphismExponent φ us aws := by
  rw [morphismExponent_def, morphismExponent_def]
  have hmin : min (u₁ :: us).length (p :: aws).length = min us.length aws.length + 1 := by
    simp [Nat.succ_min_succ]
  let f : Fin (min us.length aws.length + 1) → ℕ := fun i ↦
    ((u₁ :: us)[(i : ℕ)]'(by have := i.isLt; simp; omega)).length *
      (((((p :: aws)[(i : ℕ)]'(by have := i.isLt; simp; omega)).2 ++
            pointedTail ((p :: aws).drop ((i : ℕ) + 1))).flatMap φ).length -
        ((u₁ :: us).drop ((i : ℕ) + 1)).flatten.length)
  exact (Fin.sum_congr' f hmin).trans (Fin.sum_univ_succ f)

/-- Correction exponent $\sum_{i=1}^\ell |u_i|(r(\ell - i) + r|w_i \cdots w_\ell| -
|u_{i+1} \cdots u_\ell|)$ for an $r$-uniform morphism. -/
def uniformMorphismExponent {α β : Type*} (r : ℕ)
    (us : List (List β)) (aws : List (α × List α)) : ℕ :=
  let ℓ := min us.length aws.length
  ∑ i : Fin ℓ,
    (us[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).length *
      (r * (ℓ - 1 - (i : ℕ)) +
        r * ((aws.drop (i : ℕ)).map Prod.snd).flatten.length -
        (us.drop ((i : ℕ) + 1)).flatten.length)

/-- Definitional unfolding of `uniformMorphismExponent`. -/
lemma uniformMorphismExponent_def {α β : Type*} (r : ℕ)
    (us : List (List β)) (aws : List (α × List α)) :
    uniformMorphismExponent r us aws =
      ∑ i : Fin (min us.length aws.length),
        (us[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).length *
          (r * (min us.length aws.length - 1 - (i : ℕ)) +
            r * ((aws.drop (i : ℕ)).map Prod.snd).flatten.length -
            (us.drop ((i : ℕ) + 1)).flatten.length) := by rfl

private lemma length_flatMap_of_uniform {α β : Type*} {φ : α → List β} {r : ℕ}
    (hφ : ∀ a, (φ a).length = r) (w : List α) :
    (w.flatMap φ).length = r * w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [List.flatMap_cons, hφ a, ih]; ring

private lemma length_pointedTail {α : Type*} (aws : List (α × List α)) :
    (pointedTail aws).length = aws.length + (aws.map Prod.snd).flatten.length := by
  induction aws with
  | nil => simp
  | cons p aws ih =>
    simp only [pointedTail_cons, List.length_cons, List.length_append, ih, List.map_cons,
      List.flatten_cons]
    omega

/-- When $\varphi$ is $r$-uniform and `us.length = aws.length`, `morphismExponent` coincides
with `uniformMorphismExponent`. -/
lemma morphismExponent_eq_uniformMorphismExponent {α β : Type*} {φ : α → List β} {r : ℕ}
    (hφ : ∀ a, (φ a).length = r) {us : List (List β)} {aws : List (α × List α)}
    (hlen : us.length = aws.length) :
    morphismExponent φ us aws = uniformMorphismExponent r us aws := by
  rw [morphismExponent_def, uniformMorphismExponent_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_aws : (i : ℕ) < aws.length := by omega
  rw [length_flatMap_of_uniform hφ]
  have hpt :
      ((aws[(i : ℕ)]'hi_aws).2 ++ pointedTail (aws.drop ((i : ℕ) + 1))).length =
        (min us.length aws.length - 1 - (i : ℕ)) +
          ((aws.drop (i : ℕ)).map Prod.snd).flatten.length := by
    have hdrop_cons : aws.drop (i : ℕ) = aws[(i : ℕ)]'hi_aws :: aws.drop ((i : ℕ) + 1) :=
      (List.cons_getElem_drop_succ (h := hi_aws)).symm
    rw [List.length_append, length_pointedTail, List.length_drop, hdrop_cons, List.map_cons,
      List.flatten_cons, List.length_append]
    have hmin_eq : min us.length aws.length = aws.length := by omega
    omega
  rw [hpt, Nat.mul_add]

private lemma flatten_length_le_of_prod_ne_zero {α β : Type*} [DecidableEq β] (φ : α → List β) :
    ∀ {us : List (List β)} {aws : List (α × List α)},
      us.length = aws.length →
      morphismFactorProd φ us aws ≠ 0 →
      us.flatten.length ≤ ((pointedTail aws).flatMap φ).length
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | u₁ :: us, (a₁, w₁) :: aws, hlen, hne => by
    rw [morphismFactorProd_cons_cons] at hne
    have hq_ne : qBinomial (φ a₁) u₁ ≠ 0 := left_ne_zero_of_mul hne
    have hrest_ne : morphismFactorProd φ us aws ≠ 0 := right_ne_zero_of_mul hne
    have hu₁_le : u₁.length ≤ (φ a₁).length := by
      by_contra hlt
      exact hq_ne (qBinomial_eq_zero_of_length_lt (Nat.lt_of_not_ge hlt))
    have ih := flatten_length_le_of_prod_ne_zero φ (Nat.succ.inj hlen) hrest_ne
    simp only [List.flatten_cons, List.length_append, pointedTail_cons, List.flatMap_cons,
      List.flatMap_append]
    omega

/-- Non-truncation guard: on every contributing summand (`morphismFactorProd φ us aws ≠ 0`) with
`us.length = aws.length`, every subtraction in `morphismExponent` is non-negative. -/
lemma length_flatten_drop_le_of_morphismFactorProd_ne_zero {α β : Type*} [DecidableEq β]
    (φ : α → List β) {us : List (List β)} {aws : List (α × List α)}
    (hlen : us.length = aws.length) (hne : morphismFactorProd φ us aws ≠ 0)
    (i : Fin (min us.length aws.length)) :
    (us.drop ((i : ℕ) + 1)).flatten.length ≤
      (((aws[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).2 ++
          pointedTail (aws.drop ((i : ℕ) + 1))).flatMap φ).length := by
  induction us generalizing aws with
  | nil => exact Fin.elim0 i
  | cons u₁ us' ih =>
    cases aws with
    | nil => simp at hlen
    | cons p aws' =>
      rw [morphismFactorProd_cons_cons] at hne
      have hi' : (i : ℕ) < min us'.length aws'.length + 1 := by
        simpa [Nat.succ_min_succ] using i.isLt
      rcases Fin.eq_zero_or_eq_succ (⟨(i : ℕ), hi'⟩ : Fin (min us'.length aws'.length + 1)) with
        h0 | ⟨j, hj⟩
      · have hi0 : (i : ℕ) = 0 := congrArg Fin.val h0
        simp only [hi0, zero_add, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero,
          List.flatMap_append, List.length_append]
        have hle := flatten_length_le_of_prod_ne_zero φ (Nat.succ.inj hlen)
          (right_ne_zero_of_mul hne)
        omega
      · have hij : (i : ℕ) = (j : ℕ) + 1 := congrArg Fin.val hj
        have hrec := ih (Nat.succ.inj hlen) (right_ne_zero_of_mul hne) j
        simpa [hij] using hrec

private def morphismLaurentExp {α β : Type*} (φ : α → List β)
    (us : List (List β)) (aws : List (α × List α)) : ℤ :=
  ∑ i : Fin (min us.length aws.length),
    ((us[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).length : ℤ) *
      (((((aws[(i : ℕ)]'(Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).2 ++
            pointedTail (aws.drop ((i : ℕ) + 1))).flatMap φ).length : ℤ) -
        ((us.drop ((i : ℕ) + 1)).flatten.length : ℤ))

private lemma morphismLaurentExp_cons_cons {α β : Type*} (φ : α → List β)
    (u₁ : List β) (us : List (List β)) (p : α × List α) (aws : List (α × List α)) :
    morphismLaurentExp φ (u₁ :: us) (p :: aws) =
      (u₁.length : ℤ) *
          ((((p.2 ++ pointedTail aws).flatMap φ).length : ℤ) - (us.flatten.length : ℤ)) +
        morphismLaurentExp φ us aws := by
  unfold morphismLaurentExp
  have hmin : min (u₁ :: us).length (p :: aws).length = min us.length aws.length + 1 := by
    simp [Nat.succ_min_succ]
  let f : Fin (min us.length aws.length + 1) → ℤ := fun i ↦
    (((u₁ :: us)[(i : ℕ)]'(by have := i.isLt; simp; omega)).length : ℤ) *
      ((((((p :: aws)[(i : ℕ)]'(by have := i.isLt; simp; omega)).2 ++
            pointedTail ((p :: aws).drop ((i : ℕ) + 1))).flatMap φ).length : ℤ) -
        (((u₁ :: us).drop ((i : ℕ) + 1)).flatten.length : ℤ))
  exact (Fin.sum_congr' f hmin).trans (Fin.sum_univ_succ f)

private lemma toLaurent_morphismTerm_eq {α β : Type*} [DecidableEq β] (φ : α → List β)
    {us : List (List β)} {aws : List (α × List α)} (hlen : us.length = aws.length) :
    Polynomial.toLaurent
        ((morphismFactorProd φ us aws *
            Polynomial.X ^ morphismExponent φ us aws).map (Nat.castRingHom ℤ)) =
      Polynomial.toLaurent ((morphismFactorProd φ us aws).map (Nat.castRingHom ℤ)) *
        LaurentPolynomial.T (morphismLaurentExp φ us aws) := by
  by_cases hzero : morphismFactorProd φ us aws = 0
  · simp [hzero]
  · simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_mul,
      Polynomial.toLaurent_X_pow]
    congr 2
    rw [morphismExponent_def]
    unfold morphismLaurentExp
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hle := length_flatten_drop_le_of_morphismFactorProd_ne_zero φ hlen hzero i
    rw [Nat.cast_sub hle]

private lemma toLaurent_qBinomialInt_flatMap_eq_sum {α β : Type*} [DecidableEq β]
    (φ : α → List β) (w : List α) {u : List β} (hu : u ≠ []) :
    Polynomial.toLaurent (qBinomialInt (w.flatMap φ) u) =
      ∑ ℓ ∈ Finset.Icc 1 u.length,
        ∑ us ∈ nonemptyFactorizations ℓ u,
          ∑ f ∈ pointedFactorizations ℓ w,
            Polynomial.toLaurent ((morphismFactorProd φ us f.2).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ us f.2) := by
  induction w generalizing u with
  | nil =>
    simp only [List.flatMap_nil, qBinomialInt_nil_left hu, map_zero]
    symm
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ Finset.sum_eq_zero fun us _ ↦ ?_
    rcases Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hℓ).1 with ⟨ℓ', rfl⟩
    simp [pointedFactorizations]
  | cons a w ih =>
    have hu_pos : 1 ≤ u.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hu)
    rcases Nat.exists_eq_add_of_le' hu_pos with ⟨m, hm⟩
    rw [List.flatMap_cons, toLaurent_qBinomialInt_append (φ a) (w.flatMap φ) u,
      Fin.sum_univ_eq_sum_range (fun k ↦
        LaurentPolynomial.T ((k : ℤ) * (((w.flatMap φ).length : ℤ) - ((u.length : ℤ) - k))) *
          Polynomial.toLaurent (qBinomialInt (φ a) (u.take k)) *
            Polynomial.toLaurent (qBinomialInt (w.flatMap φ) (u.drop k))) (u.length + 1),
      Finset.sum_range_succ]
    conv_lhs => arg 1; rw [hm, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, LaurentPolynomial.T_zero, one_mul, List.take_zero,
      qBinomialInt_nil_right, map_one, List.drop_zero, sub_self, sub_zero, List.take_length,
      List.drop_length, mul_one]
    have hsplit_pf :
        (∑ ℓ ∈ Finset.Icc 1 u.length, ∑ us ∈ nonemptyFactorizations ℓ u,
          ∑ f ∈ pointedFactorizations ℓ (a :: w),
            Polynomial.toLaurent ((morphismFactorProd φ us f.2).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ us f.2)) =
        (∑ ℓ ∈ Finset.Icc 1 u.length, ∑ us ∈ nonemptyFactorizations ℓ u,
          ∑ f ∈ pointedFactorizations (ℓ - 1) w,
            Polynomial.toLaurent
                ((morphismFactorProd φ us ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ us ((a, f.1) :: f.2))) +
        (∑ ℓ ∈ Finset.Icc 1 u.length, ∑ us ∈ nonemptyFactorizations ℓ u,
          ∑ f ∈ pointedFactorizations ℓ w,
            Polynomial.toLaurent ((morphismFactorProd φ us f.2).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ us f.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun us _ ↦ ?_
      rcases Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hℓ).1 with ⟨ℓ', rfl⟩
      rw [pointedFactorizations, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]
      rfl
    rw [hsplit_pf, ih hu, add_right_comm _ _ (LaurentPolynomial.T
      ((u.length : ℤ) * ((w.flatMap φ).length : ℤ)) * Polynomial.toLaurent (qBinomialInt (φ a) u))]
    congr 1
    have hIcc_split : Finset.Icc 1 u.length = insert 1 (Finset.Icc 2 u.length) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 u.length := by simp
    have hterm1 :
        (∑ us ∈ nonemptyFactorizations 1 u, ∑ f ∈ pointedFactorizations (1 - 1) w,
          Polynomial.toLaurent
              ((morphismFactorProd φ us ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
            LaurentPolynomial.T (morphismLaurentExp φ us ((a, f.1) :: f.2))) =
        LaurentPolynomial.T ((u.length : ℤ) * ((w.flatMap φ).length : ℤ)) *
          Polynomial.toLaurent (qBinomialInt (φ a) u) := by
      have hnf1 : nonemptyFactorizations 1 u = {[u]} := by
        ext us; simp only [mem_nonemptyFactorizations, Finset.mem_singleton]
        constructor
        · rintro ⟨hlen, _, hflat⟩
          cases us with
          | nil => simp at hlen
          | cons v rest =>
            cases rest with | nil => simpa using hflat | cons _ _ => simp at hlen
        · rintro rfl; simp [hu]
      rw [hnf1, Finset.sum_singleton]
      simp only [tsub_self, pointedFactorizations_zero_def, Finset.sum_singleton,
        morphismFactorProd_cons_cons, morphismFactorProd_nil_left, mul_one,
        morphismLaurentExp_cons_cons, pointedTail_nil, List.append_nil, List.flatten_nil,
        List.length_nil, Nat.cast_zero, sub_zero]
      have h0 : morphismLaurentExp φ [] [] = 0 := by simp [morphismLaurentExp]
      rw [h0, add_zero, ← qBinomialInt_def, mul_comm]
    conv_rhs => rw [hIcc_split, Finset.sum_insert h1_not_mem, hterm1, add_comm]
    congr 1
    have hshift_Icc :
        (∑ ℓ ∈ Finset.Icc 2 u.length, ∑ us ∈ nonemptyFactorizations ℓ u,
          ∑ f ∈ pointedFactorizations (ℓ - 1) w,
            Polynomial.toLaurent
                ((morphismFactorProd φ us ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ us ((a, f.1) :: f.2))) =
        ∑ ℓ' ∈ Finset.Icc 1 m, ∑ us ∈ nonemptyFactorizations (ℓ' + 1) u,
          ∑ f ∈ pointedFactorizations ℓ' w,
            Polynomial.toLaurent
                ((morphismFactorProd φ us ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ us ((a, f.1) :: f.2)) :=
      Finset.sum_bij' (fun ℓ _ ↦ ℓ - 1) (fun ℓ' _ ↦ ℓ' + 1)
        (fun _ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ ⊢; omega)
        (fun _ hℓ' ↦ by simp only [Finset.mem_Icc] at hℓ' ⊢; omega)
        (fun _ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ; omega)
        (fun _ _ ↦ by omega)
        (fun ℓ hℓ ↦ by simp only [Finset.mem_Icc] at hℓ; rw [Nat.sub_add_cancel (by omega)])
    rw [hshift_Icc]
    have hexpand_nf :
        (∑ ℓ' ∈ Finset.Icc 1 m, ∑ us ∈ nonemptyFactorizations (ℓ' + 1) u,
          ∑ f ∈ pointedFactorizations ℓ' w,
            Polynomial.toLaurent
                ((morphismFactorProd φ us ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ us ((a, f.1) :: f.2))) =
        ∑ ℓ' ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m, ∑ us' ∈ nonemptyFactorizations ℓ' (u.drop k),
          ∑ f ∈ pointedFactorizations ℓ' w,
            Polynomial.toLaurent
                ((morphismFactorProd φ (u.take k :: us')
                  ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ (u.take k :: us') ((a, f.1) :: f.2)) := by
      refine Finset.sum_congr rfl fun ℓ' hℓ' ↦ ?_
      rw [nonemptyFactorizations_succ_def, Finset.sum_disjiUnion]
      have hIcc_u : Finset.Icc 1 u.length = insert u.length (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_u, Finset.sum_insert (by simp [hm])]
      have hempty : nonemptyFactorizations ℓ' (u.drop u.length) = ∅ :=
        nonemptyFactorizations_eq_empty_of_gt (by
          simp only [List.drop_length, List.length_nil]
          exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hℓ').1)
      rw [Finset.sum_map, hempty, Finset.sum_empty, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_map]; simp only [listConsEmb_apply]
    rw [hexpand_nf, Finset.sum_comm]
    have hshift_rng :
        (∑ x ∈ Finset.Icc 1 m,
          ∑ ℓ' ∈ Finset.Icc 1 m, ∑ us' ∈ nonemptyFactorizations ℓ' (u.drop x),
            ∑ f ∈ pointedFactorizations ℓ' w,
              Polynomial.toLaurent ((morphismFactorProd φ (u.take x :: us')
                ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
                LaurentPolynomial.T (morphismLaurentExp φ (u.take x :: us') ((a, f.1) :: f.2))) =
        ∑ k' ∈ Finset.range m,
          ∑ ℓ' ∈ Finset.Icc 1 m, ∑ us' ∈ nonemptyFactorizations ℓ' (u.drop (k' + 1)),
            ∑ f ∈ pointedFactorizations ℓ' w,
              Polynomial.toLaurent ((morphismFactorProd φ (u.take (k' + 1) :: us')
                ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
                LaurentPolynomial.T
                  (morphismLaurentExp φ (u.take (k' + 1) :: us') ((a, f.1) :: f.2)) :=
      Finset.sum_bij' (fun k _ ↦ k - 1) (fun k' _ ↦ k' + 1)
        (fun _ hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
        (fun _ hk' ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk' ⊢; omega)
        (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk; omega)
        (fun _ _ ↦ by omega)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1])
    conv_rhs => rw [hshift_rng]
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    let k := k' + 1
    have hk_lt : k < u.length := by have := Finset.mem_range.mp hk'; dsimp [k]; omega
    have hk_le : k ≤ u.length := hk_lt.le
    have hdrop_ne : u.drop k ≠ [] := fun hnil ↦ by
      have := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at this; omega
    have hdrop_len : (u.drop k).length = u.length - k := List.length_drop
    rw [ih hdrop_ne, Finset.mul_sum]
    have htrim :
        (∑ ℓ' ∈ Finset.Icc 1 m, ∑ us' ∈ nonemptyFactorizations ℓ' (u.drop k),
          ∑ f ∈ pointedFactorizations ℓ' w,
            Polynomial.toLaurent ((morphismFactorProd φ (u.take k :: us')
              ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ (u.take k :: us') ((a, f.1) :: f.2))) =
        ∑ ℓ' ∈ Finset.Icc 1 (u.drop k).length, ∑ us' ∈ nonemptyFactorizations ℓ' (u.drop k),
          ∑ f ∈ pointedFactorizations ℓ' w,
            Polynomial.toLaurent ((morphismFactorProd φ (u.take k :: us')
              ((a, f.1) :: f.2)).map (Nat.castRingHom ℤ)) *
              LaurentPolynomial.T (morphismLaurentExp φ (u.take k :: us') ((a, f.1) :: f.2)) := by
      symm
      refine Finset.sum_subset (fun x hx ↦ by
        simp only [Finset.mem_Icc, hdrop_len] at hx ⊢; exact ⟨hx.1, by omega⟩) fun x hx hnot ↦ ?_
      rw [nonemptyFactorizations_eq_empty_of_gt (by simp only [Finset.mem_Icc] at hx hnot; omega),
        Finset.sum_empty]
    rw [htrim]
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun us' hus' ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun f hf ↦ ?_
    have hus'_flat : us'.flatten = u.drop k := (mem_nonemptyFactorizations.mp hus').2.2
    have hf_cat : f.1 ++ pointedTail f.2 = w := (mem_pointedFactorizations.mp hf).2
    have htake_len : (u.take k).length = k := by simp [List.length_take, min_eq_left hk_le]
    rw [morphismFactorProd_cons_cons, Polynomial.map_mul, map_mul, ← qBinomialInt_def,
      morphismLaurentExp_cons_cons, hf_cat, hus'_flat, hdrop_len, htake_len,
      LaurentPolynomial.T_add, Nat.cast_sub hk_le]
    dsimp only [k]; rw [← hm]; ring_nf

/-- Morphism expansion formula for $q$-binomials: for any word morphism
$w \mapsto w.\mathrm{flatMap}\ \varphi$ and any nonempty target word $u \ne \varepsilon$,
$\binom{\varphi(w)}{u}_q$ expands over nonempty block factorizations $u = u_1 \cdots u_\ell$ and
pointed factorizations $w = w_0 a_1 w_1 \cdots a_\ell w_\ell$. -/
theorem qBinomial_flatMap_eq_sum {α β : Type*} [DecidableEq β] (φ : α → List β) (w : List α)
    {u : List β} (hu : u ≠ []) :
    qBinomial (w.flatMap φ) u =
      ∑ ℓ ∈ Finset.Icc 1 u.length,
        ∑ us ∈ nonemptyFactorizations ℓ u,
          ∑ f ∈ pointedFactorizations ℓ w,
            morphismFactorProd φ us f.2 * Polynomial.X ^ morphismExponent φ us f.2 := by
  apply eq_of_toLaurent_map_eq
  rw [← qBinomialInt_def, toLaurent_qBinomialInt_flatMap_eq_sum φ w hu]
  simp only [Polynomial.map_sum, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun us hus ↦
    Finset.sum_congr rfl fun f hf ↦ ?_
  have hlen : us.length = f.2.length :=
    (mem_nonemptyFactorizations.mp hus).1.trans (mem_pointedFactorizations.mp hf).1.symm
  exact (toLaurent_morphismTerm_eq φ hlen).symm

/-- Specialization of the morphism expansion formula to an $r$-uniform morphism: when
$|\varphi(a)| = r$ for all $a$, the exponent simplifies to
`uniformMorphismExponent r`. -/
theorem qBinomial_flatMap_eq_sum_of_uniform {α β : Type*} [DecidableEq β] {φ : α → List β}
    {r : ℕ} (hφ : ∀ a, (φ a).length = r) (w : List α) {u : List β} (hu : u ≠ []) :
    qBinomial (w.flatMap φ) u =
      ∑ ℓ ∈ Finset.Icc 1 u.length,
        ∑ us ∈ nonemptyFactorizations ℓ u,
          ∑ f ∈ pointedFactorizations ℓ w,
            morphismFactorProd φ us f.2 * Polynomial.X ^ uniformMorphismExponent r us f.2 := by
  rw [qBinomial_flatMap_eq_sum φ w hu]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun us hus ↦
    Finset.sum_congr rfl fun f hf ↦ ?_
  have hlen : us.length = f.2.length :=
    (mem_nonemptyFactorizations.mp hus).1.trans (mem_pointedFactorizations.mp hf).1.symm
  rw [morphismExponent_eq_uniformMorphismExponent hφ hlen]

/-- Counterexample at $u = \varepsilon$: for any morphism $\varphi$ (including non-erasing morphisms
such as `fun a ↦ [a]`) and
any word $w$, $\binom{\varphi(w)}{\varepsilon}_q = 1$, whereas $\sum_{\ell=1}^0 \cdots = 0$. -/
theorem not_morphismFormula_of_nil {α β : Type*} [DecidableEq β] (φ : α → List β) (w : List α) :
    qBinomial (w.flatMap φ) ([] : List β) ≠
      ∑ ℓ ∈ Finset.Icc 1 ([] : List β).length,
        ∑ us ∈ nonemptyFactorizations ℓ ([] : List β),
          ∑ f ∈ pointedFactorizations ℓ w,
            morphismFactorProd φ us f.2 * Polynomial.X ^ morphismExponent φ us f.2 := by
  simp

end MorphismFormula

end Papers.arxiv_2402_05657
