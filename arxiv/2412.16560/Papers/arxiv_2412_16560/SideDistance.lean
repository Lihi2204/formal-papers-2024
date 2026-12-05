module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16560.SimonCongruence
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith

/-!
# Characterizations of `h` and `ρ`, and Fundamental Properties of Side Distances

Formalization of Sections 3.1–3.3 and Equation `(eq-algo-ri)` of Section 4 of Philippe Schnoebelen
and Isa Vialard, "On the piecewise complexity of words" (`arXiv:2412.16560`).

## Main results

* `piecewiseComplexity_eq_sup_sideDist` (Proposition `prop-hu-delta-u-u1au2`, `(H)`):
  `h(u) = max_{u = u₁ u₂, a ∈ A} (δ(u, u₁ a u₂) + 1) = max (r(u₁, a) + ℓ(a, u₂) + 1)`.
* `isReduced_iff_forall_split` (Lemma `lem-reduced`): characterization of `m`-reduced words.
* `minimalityIndex_eq_sup_rVector_lVector` (Proposition `prop-rho-charac`, `(P)`, and Eq.
  `eq-rho-by-rl`): `ρ(u) = max_{u = v₁ a v₂} (r(v₁, a) + ℓ(a, v₂) + 1)`.
* `minimalityIndex_map_injective`, `piecewiseComplexity_map_injective` (Remark 3.5):
  alphabet-extension invariance.
* `rightDist_eq_iInf_letter` (`R1`), `rightDistLetter_eq_zero_of_not_mem` (`R2`),
  `rightDist_last_occ` (`R3`) (Lemma `lem-sld-comp`, plus mirror forms for `ℓ`).
* `rightDist_antitone_alphabet`, `rightDistLetter_append_le_of_not_mem` (Corollary
  `coro-monot-subalphabet` / `coro-dr-a-notin-v`).
* `rightDistLetter_concat` (`R4`, Lemma `lem-new-r-rule*`, plus mirror for `ℓ`).
* `rightDist_le_prepend`, `leftDist_le_append` (Lemma `lem-sld-mono`).
* `rightDistLetter_insert_le`, `leftDistLetter_insert_le` (Lemma `eq-mono-insert-1a`).
* `getElem_rVector_eq_succ_min` (Eq. `eq-algo-ri`): recursive formula for the `r`-vector.
-/

public section

namespace Papers.arxiv_2412_16560

universe u v

variable {A : Type u}

section CharacterizationsHRho

/-- Lower bound half of Proposition `prop-hu-delta-u-u1au2`: for every split `u = u₁ ++ u₂` and
letter `a`, `r(u₁, a) + ℓ(a, u₂) + 1 ≤ h(u)`. -/
theorem sideDist_add_one_le_piecewiseComplexity {u u₁ u₂ : List A} (hsplit : u = u₁ ++ u₂)
    (a : A) : rightDistLetter u₁ a + leftDistLetter a u₂ + 1 ≤ piecewiseComplexity u := by
  have hne : u ≠ u₁ ++ a :: u₂ := by
    intro h
    have := congrArg List.length h
    simp [hsplit] at this
  have hlt := subwordDist_lt_piecewiseComplexity hne
  have hdist : subwordDist u (u₁ ++ a :: u₂) =
      ((rightDistLetter u₁ a + leftDistLetter a u₂ : ℕ) : ENat) := by
    rw [hsplit, subwordDist_append_insert, ← coe_rightDistLetter, ← coe_leftDistLetter,
      ← Nat.cast_add]
  rw [hdist] at hlt
  have hlt_nat := Nat.cast_lt.mp hlt
  omega

/-- Attainment half of Proposition `prop-hu-delta-u-u1au2`: for a non-empty alphabet, there exist
`u₁, u₂` with `u = u₁ ++ u₂` and `a : A` attaining `h(u) = r(u₁, a) + ℓ(a, u₂) + 1`. -/
theorem exists_split_piecewiseComplexity [Nonempty A] (u : List A) :
    ∃ u₁ u₂ : List A, ∃ a : A, u = u₁ ++ u₂ ∧
      piecewiseComplexity u = rightDistLetter u₁ a + leftDistLetter a u₂ + 1 := by
  have hpos : 0 < piecewiseComplexity u := by
    by_contra h0
    have hz : piecewiseComplexity u = 0 := by omega
    obtain ⟨a⟩ := ‹Nonempty A›
    have heq := eq_of_simonEquiv_piecewiseComplexity (u := u) (v := a :: u) (by rw [hz]; simp)
    have := congrArg List.length heq
    simp at this
  have hlt : piecewiseComplexity u - 1 < piecewiseComplexity u := by omega
  obtain ⟨v, hne, hv_eq⟩ := lt_piecewiseComplexity_iff.mp hlt
  obtain ⟨w, hwu, hwv⟩ := simonEquiv_exists_upperbound hv_eq
  by_cases hstrict : u.length < w.length
  · obtain ⟨z, huz, hzw, hzlen⟩ :
        ∃ z : List A, u.Sublist z ∧ z.Sublist w ∧ u.length + 1 = z.length := by
      suffices ∀ d : ℕ, ∀ x : List A, u.Sublist x → x.length = u.length + 1 + d →
          ∃ z : List A, u.Sublist z ∧ z.Sublist x ∧ u.length + 1 = z.length by
        exact this (w.length - (u.length + 1)) w hwu.sublist (by omega)
      intro d
      induction d with
      | zero =>
        intro x hx hlen
        exact ⟨x, hx, List.Sublist.refl x, by omega⟩
      | succ d ih =>
        intro x hx hlen
        obtain ⟨y, huy, hyx, hylen⟩ := exists_sublist_length_pred hx (by omega)
        obtain ⟨z, huz, hzy, hzlen⟩ := ih y huy (by omega)
        exact ⟨z, huz, hzy.trans hyx, hzlen⟩
    have hconv := simonEquiv_convex hwu.equiv huz hzw
    obtain ⟨u₁, a, u₂, hz_eq, hu_eq⟩ := exists_delete_of_sublist_length_pred huz hzlen
    have hsim : SimonEquiv (piecewiseComplexity u - 1) (u₁ ++ u₂) (u₁ ++ a :: u₂) := by
      rw [← hu_eq, ← hz_eq]
      exact hconv.1.equiv
    have hge := simonEquiv_append_insert_iff.mp hsim
    have hle := sideDist_add_one_le_piecewiseComplexity hu_eq a
    exact ⟨u₁, u₂, a, hu_eq, by omega⟩
  · have huw : u = w := hwu.sublist.eq_of_length (le_antisymm hwu.sublist.length_le (by omega))
    subst huw
    have hv_lt : v.length < u.length := by
      rcases lt_or_eq_of_le hwv.sublist.length_le with h' | h'
      · exact h'
      · exact absurd (hwv.sublist.eq_of_length h').symm hne
    obtain ⟨y, hvy, hyu, hylen⟩ := exists_sublist_length_pred hwv.sublist hv_lt
    have hconv := simonEquiv_convex hv_eq.symm hvy hyu
    obtain ⟨w₁, a, w₂, hu_eq, hy_eq⟩ := exists_delete_of_sublist_length_pred hyu hylen
    have hstep : SimonEquiv (piecewiseComplexity u - 1) (w₁ ++ w₂) (w₁ ++ a :: w₂) := by
      rw [← hy_eq, ← hu_eq]; exact hconv.2.equiv
    have hpump : SimonEquiv (piecewiseComplexity u - 1) (w₁ ++ w₂) (w₁ ++ [a, a] ++ w₂) :=
      simonEquiv_pumping hstep 2
    have hu_eq2 : SimonEquiv (piecewiseComplexity u - 1) u (w₁ ++ [a, a] ++ w₂) := by
      have huy : SimonEquiv (piecewiseComplexity u - 1) u (w₁ ++ w₂) := by
        rw [← hy_eq]; exact hconv.2.equiv.symm
      exact huy.trans hpump
    have hstep2 : SimonEquiv (piecewiseComplexity u - 1) ((w₁ ++ [a]) ++ w₂)
        ((w₁ ++ [a]) ++ a :: w₂) := by
      simpa [hu_eq, List.append_assoc] using hu_eq2
    have hge := simonEquiv_append_insert_iff.mp hstep2
    have hsplit : u = (w₁ ++ [a]) ++ w₂ := by simpa [List.append_assoc] using hu_eq
    have hle := sideDist_add_one_le_piecewiseComplexity hsplit a
    exact ⟨w₁ ++ [a], w₂, a, hsplit, by omega⟩

/-- Proposition `prop-hu-delta-u-u1au2` (Eq. `eq-hu-delta-u1-u1a-u2-au2`, `(H)`):
over a finite non-empty alphabet,
`h(u) = max_{0 ≤ i ≤ |u|, a ∈ A} (r(u(0, i), a) + ℓ(a, u(i, |u|)) + 1)`. -/
theorem piecewiseComplexity_eq_sup_sideDist [Fintype A] [Nonempty A] (u : List A) :
    piecewiseComplexity u =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (u.length + 1) × A ↦ rTable u p.1.1 p.2 + lTable u p.1.1 p.2 + 1) := by
  apply le_antisymm
  · obtain ⟨u₁, u₂, a, hu_eq, hval⟩ := exists_split_piecewiseComplexity u
    have hi : u₁.length < u.length + 1 := by simp [hu_eq]
    have htake : u.take u₁.length = u₁ := by rw [hu_eq]; simp
    have hdrop : u.drop u₁.length = u₂ := by rw [hu_eq]; simp
    rw [hval]
    have hle := Finset.le_sup'
      (f := fun p : Fin (u.length + 1) × A ↦ rTable u p.1.1 p.2 + lTable u p.1.1 p.2 + 1)
      (Finset.mem_univ (⟨u₁.length, hi⟩, a))
    rw [rTable_eq, lTable_eq, htake, hdrop] at hle
    exact hle
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [rTable_eq, lTable_eq]
    exact sideDist_add_one_le_piecewiseComplexity (List.take_append_drop p.1.1 u).symm p.2

/-- Proposition `prop-hu-delta-u-u1au2` (Eq. `eq-hu-delta-u-u1au2`):
over a finite non-empty alphabet,
`h(u) = max_{0 ≤ i ≤ |u|, a ∈ A} (δ(u, u(0, i) a u(i, |u|)) + 1)`. -/
theorem piecewiseComplexity_eq_sup_subwordDist [Fintype A] [Nonempty A] (u : List A) :
    piecewiseComplexity u =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin (u.length + 1) × A ↦
          (subwordDist u (u.take p.1.1 ++ p.2 :: u.drop p.1.1)).toNat + 1) := by
  rw [piecewiseComplexity_eq_sup_sideDist]
  congr 1
  funext ⟨i, a⟩
  dsimp only
  have hsplit : u = u.take i.1 ++ u.drop i.1 := (List.take_append_drop i.1 u).symm
  have hsub := toNat_subwordDist_append_insert (u.take i.1) (u.drop i.1) a
  rw [← hsplit] at hsub
  rw [hsub, rTable_eq, lTable_eq]

/-- Lemma `lem-reduced` (Simon 1972, p. 72): a word `u` is `m`-reduced iff
`r(u₁, a) + ℓ(a, u₂) < m` for all factorizations `u = u₁ ++ a :: u₂`. -/
theorem isReduced_iff_forall_split {m : ℕ} {u : List A} :
    IsReduced m u ↔
      ∀ u₁ : List A, ∀ a : A, ∀ u₂ : List A, u = u₁ ++ a :: u₂ →
        rightDistLetter u₁ a + leftDistLetter a u₂ < m := by
  constructor
  · intro hred u₁ a u₂ hu_eq
    by_contra hge
    have hsim : SimonEquiv m (u₁ ++ u₂) (u₁ ++ a :: u₂) :=
      simonEquiv_append_insert_iff.mpr (by omega)
    refine hred.not_simonEquiv (u' := u₁ ++ u₂) ?_ ?_ (hu_eq ▸ hsim.symm)
    · rw [hu_eq]
      exact (List.Sublist.refl u₁).append (List.sublist_cons_self a u₂)
    · intro h
      have := congrArg List.length h
      simp [hu_eq] at this
  · intro h
    refine IsReduced.mk fun u' hsub hne heq ↦ ?_
    have hlt : u'.length < u.length := by
      rcases lt_or_eq_of_le hsub.length_le with hlt | heql
      · exact hlt
      · exact absurd (hsub.eq_of_length heql) hne
    obtain ⟨w, hu'w, hwu, hwlen⟩ := exists_sublist_length_pred hsub hlt
    have hconv := simonEquiv_convex heq.symm hu'w hwu
    obtain ⟨u₁, a, u₂, hu_eq, hw_eq⟩ := exists_delete_of_sublist_length_pred hwu hwlen
    have hsim : SimonEquiv m (u₁ ++ u₂) (u₁ ++ a :: u₂) := by
      rw [← hw_eq, ← hu_eq]
      exact hconv.2.equiv
    have hle := simonEquiv_append_insert_iff.mp hsim
    have hlt2 := h u₁ a u₂ hu_eq
    omega

/-- Lower bound half of Proposition `prop-rho-charac`: for every split `u = v₁ ++ a :: v₂`,
`r(v₁, a) + ℓ(a, v₂) + 1 ≤ ρ(u)`. -/
theorem sideDist_add_one_le_minimalityIndex {u v₁ v₂ : List A} {a : A}
    (hsplit : u = v₁ ++ a :: v₂) :
    rightDistLetter v₁ a + leftDistLetter a v₂ + 1 ≤ minimalityIndex u := by
  have hlt := isReduced_iff_forall_split.mp (isReduced_minimalityIndex u) v₁ a v₂ hsplit
  omega

/-- Attainment half of Proposition `prop-rho-charac`: for non-empty `u`, there exist `v₁, a, v₂`
with `u = v₁ ++ a :: v₂` and `ρ(u) = r(v₁, a) + ℓ(a, v₂) + 1`. -/
theorem exists_split_minimalityIndex {u : List A} (hu : u ≠ []) :
    ∃ v₁ : List A, ∃ a : A, ∃ v₂ : List A, u = v₁ ++ a :: v₂ ∧
      minimalityIndex u = rightDistLetter v₁ a + leftDistLetter a v₂ + 1 := by
  have hpos : 0 < minimalityIndex u := minimalityIndex_pos_of_ne_nil hu
  have hnot : ¬ IsReduced (minimalityIndex u - 1) u :=
    lt_minimalityIndex_iff.mp (by omega)
  rw [isReduced_iff_forall_split] at hnot
  push Not at hnot
  obtain ⟨v₁, a, v₂, hsplit, hge⟩ := hnot
  have hle := sideDist_add_one_le_minimalityIndex hsplit
  exact ⟨v₁, a, v₂, hsplit, by omega⟩

/-- Proposition `prop-rho-charac` (Eq. `eq-m-via-r&l`, `(P)`) and Eq. `eq-rho-by-rl`:
for any non-empty word `u`, `ρ(u) = max_{0 ≤ i < |u|} (r_i + ℓ_i + 1)`. -/
theorem minimalityIndex_eq_sup_rVector_lVector {u : List A} (hu : u ≠ []) :
    minimalityIndex u =
      Finset.univ.sup' ⟨⟨0, List.length_pos_of_ne_nil hu⟩, Finset.mem_univ _⟩
        (fun i : Fin u.length ↦
          (rVector u)[i.1]'(by simp) + (lVector u)[i.1]'(by simp) + 1) := by
  apply le_antisymm
  · obtain ⟨v₁, a, v₂, hu_eq, hval⟩ := exists_split_minimalityIndex hu
    have hi : v₁.length < u.length := by simp [hu_eq]
    have htake : u.take v₁.length = v₁ := by rw [hu_eq]; simp
    have hget : u[v₁.length]'hi = a := by simp [hu_eq]
    have hdrop : u.drop (v₁.length + 1) = v₂ := by rw [hu_eq]; simp
    rw [hval]
    have hle := Finset.le_sup'
      (f := fun i : Fin u.length ↦
        (rVector u)[i.1]'(by simp) + (lVector u)[i.1]'(by simp) + 1)
      (Finset.mem_univ ⟨v₁.length, hi⟩)
    simpa [getElem_rVector, getElem_lVector, htake, hget, hdrop] using hle
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    have hsplit : u = u.take i.1 ++ u[i.1] :: u.drop (i.1 + 1) := by
      have h1 := (List.take_append_drop i.1 u).symm
      rw [List.drop_eq_getElem_cons i.2] at h1
      exact h1
    simpa [getElem_rVector, getElem_lVector] using sideDist_add_one_le_minimalityIndex hsplit

end CharacterizationsHRho

section AlphabetInvariance

variable {B : Type v}

/-- An injective alphabet embedding preserves `SimonEquiv` on mapped words. -/
theorem simonEquiv_map_iff {f : A → B} (hf : Function.Injective f) {k : ℕ} {u v : List A} :
    SimonEquiv k (u.map f) (v.map f) ↔ SimonEquiv k u v := by
  have hsub_map : ∀ {s w : List A}, (s.map f).Sublist (w.map f) ↔ s.Sublist w := by
    intro s w
    constructor
    · intro h
      obtain ⟨t, ht, heq⟩ := List.sublist_map_iff.mp h
      rwa [← List.map_injective_iff.mpr hf heq] at ht
    · exact List.Sublist.map f
  constructor
  · intro h
    refine SimonEquiv.mk fun s hs ↦ ?_
    have hm := h.sublist_iff (s := s.map f) (by simpa using hs)
    simpa [hsub_map] using hm
  · intro h
    refine SimonEquiv.mk fun s hs ↦ ?_
    constructor
    · intro hsub
      obtain ⟨t, ht_sub, rfl⟩ := List.sublist_map_iff.mp hsub
      exact ((h.sublist_iff (by simpa using hs)).mp ht_sub).map f
    · intro hsub
      obtain ⟨t, ht_sub, rfl⟩ := List.sublist_map_iff.mp hsub
      exact ((h.sublist_iff (by simpa using hs)).mpr ht_sub).map f

/-- An injective alphabet embedding preserves `rightDistLetter`. -/
theorem rightDistLetter_map_injective {f : A → B} (hf : Function.Injective f)
    (u : List A) (a : A) : rightDistLetter (u.map f) (f a) = rightDistLetter u a := by
  apply le_antisymm
  · rw [le_rightDistLetter_iff, ← simonEquiv_map_iff hf]
    simpa using le_rightDistLetter_iff.mp (le_refl (rightDistLetter (u.map f) (f a)))
  · rw [le_rightDistLetter_iff]
    have h := le_rightDistLetter_iff.mp (le_refl (rightDistLetter u a))
    simpa using (simonEquiv_map_iff hf).mpr h

/-- An injective alphabet embedding preserves `leftDistLetter`. -/
theorem leftDistLetter_map_injective {f : A → B} (hf : Function.Injective f)
    (a : A) (u : List A) : leftDistLetter (f a) (u.map f) = leftDistLetter a u := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, leftDistLetter_eq_rightDistLetter_reverse,
    ← List.map_reverse]
  exact rightDistLetter_map_injective hf u.reverse a

/-- Remark 3.5: `ρ` is invariant under alphabet extensions `f : A ↪ B`. -/
theorem minimalityIndex_map_injective {f : A → B} (hf : Function.Injective f) (u : List A) :
    minimalityIndex (u.map f) = minimalityIndex u := by
  apply le_antisymm
  · rw [minimalityIndex_le_iff, isReduced_iff_forall_split]
    intro v₁ b v₂ hsplit
    have hlen : v₁.length < u.length := by
      have := congrArg List.length hsplit
      simp at this
      omega
    have htake : (u.take v₁.length).map f = v₁ := by
      have := congrArg (List.take v₁.length) hsplit
      simpa [List.map_take] using this
    have hdrop : (u.drop (v₁.length + 1)).map f = v₂ := by
      have := congrArg (List.drop (v₁.length + 1)) hsplit
      simpa [List.map_drop] using this
    have hget : f u[v₁.length] = b := by
      have := congrArg (fun l ↦ l[v₁.length]?) hsplit
      rw [List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at this
      exact Option.some.inj this
    rw [← htake, ← hdrop, ← hget, rightDistLetter_map_injective hf,
      leftDistLetter_map_injective hf]
    have hu_split : u = u.take v₁.length ++ u[v₁.length] :: u.drop (v₁.length + 1) := by
      have h1 := (List.take_append_drop v₁.length u).symm
      rw [List.drop_eq_getElem_cons hlen] at h1
      exact h1
    exact isReduced_iff_forall_split.mp (isReduced_minimalityIndex u) _ _ _ hu_split
  · rw [minimalityIndex_le_iff, isReduced_iff_forall_split]
    intro v₁ a v₂ hu_split
    have hmap : u.map f = v₁.map f ++ f a :: v₂.map f := by simp [hu_split]
    have hlt := isReduced_iff_forall_split.mp (isReduced_minimalityIndex (u.map f))
      (v₁.map f) (f a) (v₂.map f) hmap
    rwa [rightDistLetter_map_injective hf, leftDistLetter_map_injective hf] at hlt

end AlphabetInvariance

section SideDistanceProperties

/-- Lemma `lem-sld-comp` (`R2`, Eq. `eq-sld-0`, Simon 1972):
if `a` does not occur in `u`, then `r(u, a) = 0`. -/
theorem rightDistLetter_eq_zero_of_not_mem {u : List A} {a : A} (ha : a ∉ u) :
    rightDistLetter u a = 0 := by
  have hdist : IsDistinguisher [a] u (u ++ [a]) :=
    IsDistinguisher.of_right (by simpa [List.singleton_sublist] using ha)
      (List.singleton_sublist.mpr (by simp))
  have hlt := rightDistLetter_lt_length_of_distinguisher hdist
  simp only [List.length_singleton] at hlt
  omega

/-- Mirror of `R2`: if `a` does not occur in `u`, then `ℓ(a, u) = 0`. -/
theorem leftDistLetter_eq_zero_of_not_mem {a : A} {u : List A} (ha : a ∉ u) :
    leftDistLetter a u = 0 := by
  rw [leftDistLetter_eq_rightDistLetter_reverse]
  exact rightDistLetter_eq_zero_of_not_mem (by simpa using ha)

/-- `r([], a) = 0`. -/
@[simp]
theorem rightDistLetter_nil (a : A) : rightDistLetter ([] : List A) a = 0 :=
  rightDistLetter_eq_zero_of_not_mem (by simp)

/-- `ℓ(a, []) = 0`. -/
@[simp]
theorem leftDistLetter_nil (a : A) : leftDistLetter a ([] : List A) = 0 :=
  leftDistLetter_eq_zero_of_not_mem (by simp)

/-- If `a ∈ u`, then `1 ≤ r(u, a)`. -/
theorem one_le_rightDistLetter_of_mem {u : List A} {a : A} (ha : a ∈ u) :
    1 ≤ rightDistLetter u a := by
  rw [le_rightDistLetter_iff, simonEquiv_one_iff]
  intro b
  simp only [List.mem_append, List.mem_singleton]
  exact ⟨Or.inl, fun h ↦ h.elim id fun hba ↦ hba ▸ ha⟩

/-- If `a ∈ u`, then `1 ≤ ℓ(a, u)`. -/
theorem one_le_leftDistLetter_of_mem {a : A} {u : List A} (ha : a ∈ u) :
    1 ≤ leftDistLetter a u := by
  rw [leftDistLetter_eq_rightDistLetter_reverse]
  exact one_le_rightDistLetter_of_mem (by simpa using ha)

/-- Remark 3.5 (continued): `h` is invariant under alphabet extensions `f : A ↪ B` for every
non-empty word `u`. -/
theorem piecewiseComplexity_map_injective {B : Type v} {f : A → B} (hf : Function.Injective f)
    {u : List A} (hu : u ≠ []) :
    piecewiseComplexity (u.map f) = piecewiseComplexity u := by
  have : Nonempty A := ⟨u.head hu⟩
  have : Nonempty B := ⟨f (u.head hu)⟩
  apply le_antisymm
  · obtain ⟨v₁, v₂, b, hmap_eq, hval⟩ := exists_split_piecewiseComplexity (u.map f)
    have hlen : v₁.length ≤ u.length := by
      have := congrArg List.length hmap_eq
      simp at this
      omega
    have htake : (u.take v₁.length).map f = v₁ := by
      have := congrArg (List.take v₁.length) hmap_eq
      simpa [List.map_take] using this
    have hdrop : (u.drop v₁.length).map f = v₂ := by
      have := congrArg (List.drop v₁.length) hmap_eq
      simpa [List.map_drop] using this
    rw [hval]
    by_cases hb : b ∈ u.map f
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
      rw [← htake, ← hdrop, rightDistLetter_map_injective hf, leftDistLetter_map_injective hf]
      exact sideDist_add_one_le_piecewiseComplexity (List.take_append_drop v₁.length u).symm a
    · have hnb1 : b ∉ v₁ := fun h ↦ hb (hmap_eq ▸ List.mem_append_left v₂ h)
      have hnb2 : b ∉ v₂ := fun h ↦ hb (hmap_eq ▸ List.mem_append_right v₁ h)
      rw [rightDistLetter_eq_zero_of_not_mem hnb1, leftDistLetter_eq_zero_of_not_mem hnb2]
      have ha_mem : u.head hu ∈ u := List.head_mem hu
      have h1 := one_le_rightDistLetter_of_mem ha_mem
      have h2 := sideDist_add_one_le_piecewiseComplexity (u := u) (u₁ := u) (u₂ := [])
        (by simp) (u.head hu)
      omega
  · obtain ⟨u₁, u₂, a, hu_eq, hval⟩ := exists_split_piecewiseComplexity u
    rw [hval, ← rightDistLetter_map_injective hf u₁ a, ← leftDistLetter_map_injective hf a u₂]
    exact sideDist_add_one_le_piecewiseComplexity (by simp [hu_eq]) (f a)

/-- Lemma `lem-sld-comp` (`R1`, Eq. `eq-sld-t`, Simon 1972):
`r(u, t) = min {r(u, a) | a ∈ alph(t)}`. -/
theorem rightDist_eq_iInf_letter (u t : List A) :
    rightDist u t = ⨅ a ∈ t, rightDist u [a] := by
  apply le_antisymm
  · refine le_iInf₂ fun a ha ↦ ?_
    rw [← coe_rightDistLetter]
    obtain ⟨s, hs, hns, hslen⟩ := exists_rightDistLetter_distinguisher u a
    have hdist : IsDistinguisher (s ++ [a]) u (u ++ t) :=
      IsDistinguisher.of_right hns (hs.append (List.singleton_sublist.mpr ha))
    have hle := subwordDist_le_pred_of_isDistinguisher hdist
    rw [← rightDist_eq_subwordDist] at hle
    simpa [hslen] using hle
  · by_cases ht : t = []
    · subst ht; simp
    · obtain ⟨s, hs, _, hδ⟩ := exists_shortest_distinguisher (u := u) (v := u ++ t)
        (by intro h; have := congrArg List.length h; simp [ht] at this)
      have hsub : s.Sublist (u ++ t) ∧ ¬ s.Sublist u := by
        rcases isDistinguisher_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd (h1.trans (List.sublist_append_left u t)) h2
        · exact ⟨h2, h1⟩
      obtain ⟨s₁, a, s₂, rfl, hs₁, hns₁, has₂⟩ := sublist_append_split_left hsub.1 hsub.2
      have hamem : a ∈ t := has₂.subset List.mem_cons_self
      refine iInf₂_le_of_le a hamem ?_
      rw [rightDist_eq_subwordDist u t, hδ]
      have hdist_a : IsDistinguisher (s₁ ++ [a]) u (u ++ [a]) :=
        IsDistinguisher.of_right hns₁ (hs₁.append (List.Sublist.refl [a]))
      have hle_a := subwordDist_le_pred_of_isDistinguisher hdist_a
      rw [← rightDist_eq_subwordDist] at hle_a
      refine hle_a.trans (Nat.cast_le.mpr ?_)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega

/-- Mirror of `R1`: `ℓ(t, u) = min {ℓ(a, u) | a ∈ alph(t)}`. -/
theorem leftDist_eq_iInf_letter (t u : List A) :
    leftDist t u = ⨅ a ∈ t, leftDist [a] u := by
  rw [leftDist_eq_rightDist_reverse, rightDist_eq_iInf_letter]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun a ha ↦ iInf₂_le_of_le a (List.mem_reverse.mpr ha) ?_
    rw [leftDist_eq_rightDist_reverse, List.reverse_singleton]
  · refine le_iInf₂ fun a ha ↦ iInf₂_le_of_le a (List.mem_reverse.mp ha) ?_
    rw [leftDist_eq_rightDist_reverse, List.reverse_singleton]

/-- Lemma `lem-sld-comp` (`R3`, Eq. `eq-sld-u'`, Simon 1972) in `ENat`:
if `u = u' ++ a :: u''` with `a ∉ u''`, then `r(u, a) = 1 + r(u', a :: u'')`. -/
theorem rightDist_last_occ {u u' u'' : List A} {a : A}
    (hsplit : u = u' ++ a :: u'') (hna : a ∉ u'') :
    rightDist u [a] = 1 + rightDist u' (a :: u'') := by
  have hne : u' ≠ u' ++ a :: u'' := by
    intro h; have := congrArg List.length h; simp at this
  apply le_antisymm
  · obtain ⟨s, hs, _, hδ⟩ := exists_shortest_distinguisher hne
    have hsub : s.Sublist (u' ++ a :: u'') ∧ ¬ s.Sublist u' := by
      rcases isDistinguisher_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h1.trans (List.sublist_append_left u' _)) h2
      · exact ⟨h2, h1⟩
    have hsa_in : (s ++ [a]).Sublist (u ++ [a]) := by
      rw [hsplit]
      exact hsub.1.append (List.Sublist.refl [a])
    have hsa_out : ¬ (s ++ [a]).Sublist u := by
      intro h
      rw [hsplit] at h
      have h1 : (s ++ [a]).Sublist ((u' ++ [a]) ++ u'') := by simpa [List.append_assoc] using h
      have h2 : (s ++ [a]).Sublist (u' ++ [a]) := sublist_append_left_of_not_mem h1 hna
      obtain ⟨t₁, t₂, hteq, ht₁, ht₂⟩ := sublist_append_iff.mp h2
      cases ht₂ with
      | cons _ hnil =>
        cases hnil
        rw [List.append_nil] at hteq
        exact hsub.2 ((List.sublist_append_left s [a]).trans (hteq ▸ ht₁))
      | cons_cons _ hnil =>
        cases hnil
        exact hsub.2 (List.append_inj_left' hteq rfl ▸ ht₁)
    have hdist : IsDistinguisher (s ++ [a]) u (u ++ [a]) :=
      IsDistinguisher.of_right hsa_out hsa_in
    have hle := subwordDist_le_pred_of_isDistinguisher hdist
    rw [← rightDist_eq_subwordDist] at hle
    rw [rightDist_eq_subwordDist u' (a :: u''), hδ]
    have hpos : 0 < s.length := by
      by_contra h0
      have hnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact hsub.2 (hnil ▸ List.nil_sublist u')
    refine hle.trans ?_
    rw [show (1 : ENat) + ((s.length - 1 : ℕ) : ENat) = ((1 + (s.length - 1) : ℕ) : ENat) by simp]
    exact Nat.cast_le.mpr (by simp; omega)
  · obtain ⟨t, ht, hnt, htlen⟩ := exists_rightDistLetter_distinguisher u a
    have htnu' : ¬ t.Sublist u' := by
      intro htu'
      have h1 : (t ++ [a]).Sublist (u' ++ [a]) := htu'.append (List.Sublist.refl [a])
      have h2 : (u' ++ [a]).Sublist u := by
        rw [hsplit]
        exact (List.Sublist.refl u').append ((List.nil_sublist u'').cons_cons a)
      exact hnt (h1.trans h2)
    have hdist : IsDistinguisher t u' (u' ++ a :: u'') :=
      IsDistinguisher.of_right htnu' (hsplit ▸ ht)
    have hle := subwordDist_le_pred_of_isDistinguisher hdist
    rw [← rightDist_eq_subwordDist] at hle
    have ht_pos : 0 < t.length := by
      by_contra h0
      have hnil : t = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact htnu' (hnil ▸ List.nil_sublist u')
    rw [← coe_rightDistLetter, ← htlen]
    refine (add_le_add_right hle 1).trans ?_
    rw [show (1 : ENat) + ((t.length - 1 : ℕ) : ENat) = ((1 + (t.length - 1) : ℕ) : ENat) by simp]
    exact Nat.cast_le.mpr (by omega)

/-- Natural-number version of `R3` (`rightDist_last_occ`). -/
theorem rightDistLetter_last_occ {u u' u'' : List A} {a : A}
    (hsplit : u = u' ++ a :: u'') (hna : a ∉ u'') :
    rightDistLetter u a = 1 + (rightDist u' (a :: u'')).toNat := by
  have h := rightDist_last_occ hsplit hna
  have hne : rightDist u' (a :: u'') ≠ ⊤ := rightDist_ne_top_iff.mpr (List.cons_ne_nil a u'')
  rw [← coe_rightDistLetter, ← ENat.natCast_toNat hne, ← Nat.cast_one, ← Nat.cast_add] at h
  exact (Nat.cast_inj (R := ENat)).mp h

/-- Mirror of `R3` (`L3`): if `u = u' ++ a :: u''` with `a ∉ u'`, then
`ℓ(a, u) = 1 + ℓ(u' ++ [a], u'')`. -/
theorem leftDist_first_occ {u u' u'' : List A} {a : A}
    (hsplit : u = u' ++ a :: u'') (hna : a ∉ u') :
    leftDist [a] u = 1 + leftDist (u' ++ [a]) u'' := by
  rw [leftDist_eq_rightDist_reverse, leftDist_eq_rightDist_reverse, List.reverse_singleton]
  have hrev : u.reverse = u''.reverse ++ a :: u'.reverse := by
    simp [hsplit, List.reverse_append]
  have h := rightDist_last_occ hrev (by simpa using hna)
  simpa [List.reverse_append] using h

/-- Corollary `coro-monot-subalphabet` (Eq. `eq-monot-subalphabet`):
if `alph(t) ⊆ alph(t')`, then `r(u, t') ≤ r(u, t)` and `ℓ(t', u) ≤ ℓ(t, u)`. -/
theorem rightDist_antitone_alphabet {u t t' : List A} (hsub : ∀ a ∈ t, a ∈ t') :
    rightDist u t' ≤ rightDist u t := by
  rw [rightDist_eq_iInf_letter u t, rightDist_eq_iInf_letter u t']
  exact le_iInf₂ fun a ha ↦ iInf₂_le a (hsub a ha)

/-- Mirror of `coro-monot-subalphabet`: if `alph(t) ⊆ alph(t')`, then `ℓ(t', u) ≤ ℓ(t, u)`. -/
theorem leftDist_antitone_alphabet {u t t' : List A} (hsub : ∀ a ∈ t, a ∈ t') :
    leftDist t' u ≤ leftDist t u := by
  rw [leftDist_eq_rightDist_reverse, leftDist_eq_rightDist_reverse]
  exact rightDist_antitone_alphabet (by simpa using hsub)

/-- Corollary `coro-dr-a-notin-v` (Eq. `eq-dr-a-notin-v`):
if `a ∉ v`, then `r(u ++ v, a) ≤ r(u, a)`. -/
theorem rightDistLetter_append_le_of_not_mem {u v : List A} {a : A} (ha : a ∉ v) :
    rightDistLetter (u ++ v) a ≤ rightDistLetter u a := by
  classical
  by_cases hau : a ∈ u
  · -- Split u at the last occurrence of a
    have hrev : a ∈ u.reverse := List.mem_reverse.mpr hau
    have hex : ∃ i : ℕ, ∃ hi : i < u.reverse.length, u.reverse[i] = a := by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hrev
      exact ⟨i, hi, heq⟩
    let idx := Nat.find hex
    have ⟨hidx_lt, hidx_eq⟩ := Nat.find_spec hex
    let r₁ := u.reverse.take idx
    let r₂ := u.reverse.drop (idx + 1)
    have hrev_eq : u.reverse = r₁ ++ a :: r₂ := by
      have h1 := (List.take_append_drop idx u.reverse).symm
      have h2 : u.reverse.drop idx = a :: r₂ := by
        rw [List.drop_eq_getElem_cons hidx_lt, hidx_eq]
      rw [h1, h2]
    have ha_nr1 : a ∉ r₁ := by
      intro hm
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm
      have hj_lt : j < idx := by
        have : r₁.length ≤ idx := List.length_take_le _ _
        omega
      have hj_r : j < u.reverse.length := lt_trans hj_lt hidx_lt
      have hrj : u.reverse[j] = a := by simpa [r₁, List.getElem_take] using hjeq
      exact Nat.find_min hex hj_lt ⟨hj_r, hrj⟩
    let u' := r₂.reverse
    let u'' := r₁.reverse
    have hu_eq : u = u' ++ a :: u'' := by
      have := congrArg List.reverse hrev_eq
      simpa [u', u'', List.reverse_append] using this
    have ha_nu'' : a ∉ u'' := by simpa [u''] using ha_nr1
    have h1 := rightDist_last_occ (u := u ++ v) (u' := u') (u'' := u'' ++ v)
      (by rw [hu_eq, List.append_assoc]; rfl) (by simp [ha_nu'', ha])
    have h2 := rightDist_last_occ hu_eq ha_nu''
    have hle : rightDist u' (a :: (u'' ++ v)) ≤ rightDist u' (a :: u'') :=
      rightDist_antitone_alphabet fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hbu''
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (List.mem_append_left v hbu'')
    have hle' : rightDist (u ++ v) [a] ≤ rightDist u [a] := by
      rw [h1, h2]
      exact add_le_add_right hle 1
    rw [← coe_rightDistLetter, ← coe_rightDistLetter] at hle'
    exact Nat.cast_le.mp hle'
  · rw [rightDistLetter_eq_zero_of_not_mem (by simp [hau, ha])]
    exact Nat.zero_le _

/-- Mirror of `coro-dr-a-notin-v`: if `a ∉ v`, then `ℓ(a, v ++ u) ≤ ℓ(a, u)`. -/
theorem leftDistLetter_prepend_le_of_not_mem {u v : List A} {a : A} (ha : a ∉ v) :
    leftDistLetter a (v ++ u) ≤ leftDistLetter a u := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, leftDistLetter_eq_rightDistLetter_reverse,
    List.reverse_append]
  exact rightDistLetter_append_le_of_not_mem (by simpa using ha)

/-- Lemma `lem-new-r-rule*` (`R4`, Eq. `eq-new-r-rules*`), equal-letter case:
`r(u ++ [a], a) = r(u, a) + 1`. -/
theorem rightDistLetter_concat_self (u : List A) (a : A) :
    rightDistLetter (u ++ [a]) a = rightDistLetter u a + 1 := by
  have h := rightDist_last_occ (u := u ++ [a]) (u' := u) (u'' := []) rfl (by simp)
  rw [← coe_rightDistLetter, ← coe_rightDistLetter, ← Nat.cast_one, ← Nat.cast_add] at h
  have := (Nat.cast_inj (R := ENat)).mp h
  omega

/-- Lemma `lem-new-r-rule*` (`R4`, Eq. `eq-new-r-rules*`), distinct-letter case:
for `a ≠ b`, `r(u ++ [b], a) = min (r(u, b) + 1) (r(u, a))`. -/
theorem rightDistLetter_concat_of_ne (u : List A) {a b : A} (hab : a ≠ b) :
    rightDistLetter (u ++ [b]) a = min (rightDistLetter u b + 1) (rightDistLetter u a) := by
  apply le_antisymm
  · refine le_min ?_ ?_
    · obtain ⟨t, ht, hnt, htlen⟩ := exists_rightDistLetter_distinguisher u b
      have hsub_in : (t ++ [b, a]).Sublist (u ++ [b] ++ [a]) := by
        have h1 : (t ++ [b]).Sublist (u ++ [b]) := ht.append (List.Sublist.refl [b])
        simpa [List.append_assoc] using h1.append (List.Sublist.refl [a])
      have hsub_out : ¬ (t ++ [b, a]).Sublist (u ++ [b]) := by
        intro h
        obtain ⟨s₁, s₂, hseq, hs₁, hs₂⟩ := sublist_append_iff.mp h
        cases hs₂ with
        | cons _ hnil =>
          cases hnil
          rw [List.append_nil] at hseq
          have htb : (t ++ [b]).Sublist (t ++ [b, a]) :=
            (List.Sublist.refl t).append ((List.nil_sublist [a]).cons_cons b)
          exact hnt (htb.trans (hseq ▸ hs₁))
        | cons_cons _ hnil =>
          cases hnil
          have hlast : (s₁ ++ [b]).getLast (by simp) = (t ++ [b, a]).getLast (by simp) := by
            simp [hseq]
          simp at hlast
          exact hab hlast.symm
      have hdist : IsDistinguisher (t ++ [b, a]) (u ++ [b]) (u ++ [b] ++ [a]) :=
        IsDistinguisher.of_right hsub_out hsub_in
      have hlt := rightDistLetter_lt_length_of_distinguisher hdist
      simp only [List.length_append, List.length_cons, List.length_nil, htlen] at hlt
      omega
    · exact rightDistLetter_append_le_of_not_mem (by simp [hab])
  · obtain ⟨t, ht, hnt, htlen⟩ := exists_rightDistLetter_distinguisher (u ++ [b]) a
    by_cases htu : t.Sublist u
    · have hnta : ¬ (t ++ [a]).Sublist u := fun h ↦
        hnt (h.trans (List.sublist_append_left u [b]))
      have hdist : IsDistinguisher (t ++ [a]) u (u ++ [a]) :=
        IsDistinguisher.of_right hnta (htu.append (List.Sublist.refl [a]))
      have hlt := rightDistLetter_lt_length_of_distinguisher hdist
      simp only [List.length_append, List.length_singleton, htlen] at hlt
      exact le_trans (min_le_right _ _) (by omega)
    · have hdist : IsDistinguisher t u (u ++ [b]) := IsDistinguisher.of_right htu ht
      have hlt := rightDistLetter_lt_length_of_distinguisher hdist
      rw [htlen] at hlt
      exact le_trans (min_le_left _ _) hlt

/-- Lemma `lem-new-r-rule*` (`R4`, Eq. `eq-new-r-rules*`) in combined `if`-form. -/
theorem rightDistLetter_concat [DecidableEq A] (u : List A) (a b : A) :
    rightDistLetter (u ++ [b]) a =
      if a = b then rightDistLetter u a + 1
      else min (rightDistLetter u b + 1) (rightDistLetter u a) := by
  split_ifs with h
  · subst h; exact rightDistLetter_concat_self u a
  · exact rightDistLetter_concat_of_ne u h

/-- Mirror of `R4`, equal-letter case: `ℓ(a, a :: u) = ℓ(a, u) + 1`. -/
theorem leftDistLetter_cons_self (a : A) (u : List A) :
    leftDistLetter a (a :: u) = leftDistLetter a u + 1 := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, leftDistLetter_eq_rightDistLetter_reverse,
    List.reverse_cons]
  exact rightDistLetter_concat_self u.reverse a

/-- Mirror of `R4`, distinct-letter case:
for `a ≠ b`, `ℓ(a, b :: u) = min (ℓ(b, u) + 1) (ℓ(a, u))`. -/
theorem leftDistLetter_cons_of_ne {a b : A} (hab : a ≠ b) (u : List A) :
    leftDistLetter a (b :: u) = min (leftDistLetter b u + 1) (leftDistLetter a u) := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, leftDistLetter_eq_rightDistLetter_reverse,
    leftDistLetter_eq_rightDistLetter_reverse, List.reverse_cons]
  exact rightDistLetter_concat_of_ne u.reverse hab

/-- Mirror of `R4` in combined `if`-form. -/
theorem leftDistLetter_cons [DecidableEq A] (a b : A) (u : List A) :
    leftDistLetter a (b :: u) =
      if a = b then leftDistLetter a u + 1
      else min (leftDistLetter b u + 1) (leftDistLetter a u) := by
  split_ifs with h
  · subst h; exact leftDistLetter_cons_self a u
  · exact leftDistLetter_cons_of_ne h u

/-- Lemma `lem-sld-mono` (single-letter case): `r(v, a) ≤ r(u ++ v, a)`. -/
theorem rightDistLetter_le_prepend (u v : List A) (a : A) :
    rightDistLetter v a ≤ rightDistLetter (u ++ v) a := by
  classical
  induction v using List.reverseRecOn generalizing a with
  | nil => simp
  | append_singleton v' b ih =>
    rw [← List.append_assoc, rightDistLetter_concat, rightDistLetter_concat]
    split_ifs
    · exact Nat.add_le_add_right (ih a) 1
    · exact le_min (le_trans (min_le_left _ _) (Nat.add_le_add_right (ih b) 1))
        (le_trans (min_le_right _ _) (ih a))

/-- Lemma `lem-sld-mono` (Eq. `eq-sld-mono`, left half): `r(v, t) ≤ r(u ++ v, t)`. -/
theorem rightDist_le_prepend (u v t : List A) :
    rightDist v t ≤ rightDist (u ++ v) t := by
  rw [rightDist_eq_iInf_letter v t, rightDist_eq_iInf_letter (u ++ v) t]
  refine le_iInf₂ fun a ha ↦ iInf₂_le_of_le a ha ?_
  rw [← coe_rightDistLetter, ← coe_rightDistLetter]
  exact Nat.cast_le.mpr (rightDistLetter_le_prepend u v a)

/-- Lemma `lem-sld-mono` (single-letter mirror): `ℓ(a, u) ≤ ℓ(a, u ++ v)`. -/
theorem leftDistLetter_le_append (a : A) (u v : List A) :
    leftDistLetter a u ≤ leftDistLetter a (u ++ v) := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, leftDistLetter_eq_rightDistLetter_reverse,
    List.reverse_append]
  exact rightDistLetter_le_prepend v.reverse u.reverse a

/-- Lemma `lem-sld-mono` (Eq. `eq-sld-mono`, right half): `ℓ(t, u) ≤ ℓ(t, u ++ v)`. -/
theorem leftDist_le_append (t u v : List A) :
    leftDist t u ≤ leftDist t (u ++ v) := by
  rw [leftDist_eq_rightDist_reverse, leftDist_eq_rightDist_reverse, List.reverse_append]
  exact rightDist_le_prepend v.reverse u.reverse t.reverse

/-- Lemma `eq-mono-insert-1a` (left half): `r(u ++ a :: v, b) ≤ 1 + r(u ++ v, b)`. -/
theorem rightDistLetter_insert_le (u v : List A) (a b : A) :
    rightDistLetter (u ++ a :: v) b ≤ 1 + rightDistLetter (u ++ v) b := by
  classical
  induction v using List.reverseRecOn generalizing b with
  | nil =>
    have h1 : u ++ [a] = u ++ [a] := rfl
    rw [List.append_nil, rightDistLetter_concat]
    split_ifs
    · omega
    · exact le_trans (min_le_right _ _) (Nat.le_add_left _ _)
  | append_singleton v' c ih =>
    have heq1 : u ++ a :: (v' ++ [c]) = (u ++ a :: v') ++ [c] := by simp [List.append_assoc]
    have heq2 : u ++ (v' ++ [c]) = (u ++ v') ++ [c] := by simp [List.append_assoc]
    rw [heq1, heq2, rightDistLetter_concat, rightDistLetter_concat]
    split_ifs
    · have := ih b; omega
    · have h1 := ih c
      have h2 := ih b
      omega

/-- Lemma `eq-mono-insert-1a` (right half): `ℓ(b, u ++ a :: v) ≤ 1 + ℓ(b, u ++ v)`. -/
theorem leftDistLetter_insert_le (b : A) (u v : List A) (a : A) :
    leftDistLetter b (u ++ a :: v) ≤ 1 + leftDistLetter b (u ++ v) := by
  rw [leftDistLetter_eq_rightDistLetter_reverse, leftDistLetter_eq_rightDistLetter_reverse]
  simpa [List.reverse_append] using rightDistLetter_insert_le v.reverse u.reverse a b

/-- Consecutive entries of the `r`-vector increase by at most `1`: `r_{i+1} ≤ r_i + 1`. -/
theorem getElem_rVector_succ_le (u : List A) {i : ℕ} (hi : i + 1 < u.length) :
    (rVector u)[i + 1]'(by simpa using hi) ≤
      (rVector u)[i]'(by simp; omega) + 1 := by
  classical
  rw [getElem_rVector, getElem_rVector]
  have htake : u.take (i + 1) = u.take i ++ [u[i]'(by omega)] := by
    rw [List.take_add_one]
    simp [show i < u.length by omega]
  rw [htake, rightDistLetter_concat]
  split_ifs with heq
  · rw [heq]
  · exact min_le_left _ _

/-- Equation `eq-algo-ri` (first-occurrence case): if `u[i]` did not occur previously in `u`,
then `(rVector u)[i] = 0`. -/
theorem getElem_rVector_eq_zero_of_first_occ (u : List A) {i : ℕ} (hi : i < u.length)
    (hfirst : ∀ j : ℕ, (hj : j < i) → u[j]'(lt_trans hj hi) ≠ u[i]) :
    (rVector u)[i]'(by simpa using hi) = 0 := by
  rw [getElem_rVector]
  refine rightDistLetter_eq_zero_of_not_mem ?_
  intro hmem
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  have hj_lt : j < i := by
    have : (u.take i).length ≤ i := List.length_take_le _ _
    omega
  rw [List.getElem_take] at hjeq
  exact hfirst j hj_lt hjeq

/-- Helper for `getD` on `rVector`. -/
private theorem getD_rVector_eq (u : List A) {m : ℕ} (hm : m < u.length) :
    (rVector u).getD m 0 = rightDistLetter (u.take m) (u[m]'hm) := by
  have hm' : m < (rVector u).length := by simpa using hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some, getElem_rVector]

/-- Helper for `getD` on `lVector`. -/
private theorem getD_lVector_eq (u : List A) {m : ℕ} (hm : m < u.length) :
    (lVector u).getD m 0 = leftDistLetter (u[m]'hm) (u.drop (m + 1)) := by
  have hm' : m < (lVector u).length := by simpa using hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some, getElem_lVector]

/-- Equation `eq-algo-ri` (repeat-occurrence case): if `j < i` is the last occurrence of `u[i]`
before position `i`, then `(rVector u)[i] = 1 + min_{j ≤ m < i} (rVector u)[m]`. -/
theorem getElem_rVector_eq_succ_inf (u : List A) {j i : ℕ} (hji : j < i) (hi : i < u.length)
    (heq : u[j]'(lt_trans hji hi) = u[i])
    (hlast : ∀ m : ℕ, j < m → (hm : m < i) → u[m]'(lt_trans hm hi) ≠ u[i]) :
    (rVector u)[i]'(by simpa using hi) =
      1 + (Finset.Ico j i).inf' (Finset.nonempty_Ico.mpr hji) (fun m ↦ (rVector u).getD m 0) := by
  classical
  suffices h : ∀ d : ℕ, ∀ k : ℕ, (hk : k = j + 1 + d) → k ≤ i →
      rightDistLetter (u.take k) u[i] =
        1 + (Finset.Ico j k).inf' (Finset.nonempty_Ico.mpr (by omega))
          (fun m ↦ (rVector u).getD m 0) by
    rw [getElem_rVector]
    exact h (i - j - 1) i (by omega) le_rfl
  intro d
  induction d with
  | zero =>
    intro k hk hki
    have hkj : k = j + 1 := by omega
    subst hkj
    have htake : u.take (j + 1) = u.take j ++ [u[i]] := by
      rw [List.take_add_one]
      simp [lt_trans hji hi, heq]
    rw [htake, rightDistLetter_concat_self]
    have hico : Finset.Ico j (j + 1) = {j} := Nat.Ico_succ_singleton j
    simp only [hico, Finset.inf'_singleton]
    rw [getD_rVector_eq u (lt_trans hji hi), heq]
    omega
  | succ d ih =>
    intro k hk hki
    have hkm1_lt : k - 1 < u.length := by omega
    have htake : u.take k = u.take (k - 1) ++ [u[k - 1]'hkm1_lt] := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, List.take_add_one]
      simp [hkm1_lt]
    have hne : u[i] ≠ u[k - 1]'hkm1_lt := (hlast (k - 1) (by omega) (by omega)).symm
    rw [htake, rightDistLetter_concat_of_ne _ hne]
    have hih := ih (k - 1) (by omega) (by omega)
    rw [hih]
    have hico : Finset.Ico j k = insert (k - 1) (Finset.Ico j (k - 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hgetD : (rVector u).getD (k - 1) 0 =
        rightDistLetter (u.take (k - 1)) (u[k - 1]'hkm1_lt) :=
      getD_rVector_eq u hkm1_lt
    rw [← hgetD]
    have hinf_ins : (Finset.Ico j k).inf' (Finset.nonempty_Ico.mpr (by omega))
        (fun m ↦ (rVector u).getD m 0) =
        min ((rVector u).getD (k - 1) 0)
          ((Finset.Ico j (k - 1)).inf' (Finset.nonempty_Ico.mpr (by omega))
            (fun m ↦ (rVector u).getD m 0)) := by
      have hne' : (Finset.Ico j (k - 1)).Nonempty := Finset.nonempty_Ico.mpr (by omega)
      have := Finset.inf'_insert (f := fun m ↦ (rVector u).getD m 0) (b := k - 1) hne'
      convert this using 1
      simp only [hico]
    rw [hinf_ins]
    omega

/-- Equation `eq-algo-ri` (mirror for `ℓ`-vector): if `j > i` is the first occurrence of `u[i]`
after position `i`, then `(lVector u)[i] = 1 + min_{i < m ≤ j} (lVector u)[m]`. -/
theorem getElem_lVector_eq_succ_inf (u : List A) {i j : ℕ} (hij : i < j) (hj : j < u.length)
    (heq : u[j] = u[i]'(lt_trans hij hj))
    (hfirst : ∀ m : ℕ, i < m → (hm : m < j) → u[m]'(lt_trans hm hj) ≠ u[i]'(lt_trans hij hj)) :
    (lVector u)[i]'(by simp; omega) =
      1 + (Finset.Ioc i j).inf' (Finset.nonempty_Ioc.mpr hij) (fun m ↦ (lVector u).getD m 0) := by
  have hrev_len : u.reverse.length = u.length := List.length_reverse
  let i' := u.length - 1 - i
  let j' := u.length - 1 - j
  have hj'i' : j' < i' := by omega
  have hi' : i' < u.reverse.length := by omega
  have hget_i' : u.reverse[i']'hi' = u[i]'(lt_trans hij hj) := by
    rw [List.getElem_reverse]; congr 1; omega
  have hget_j' : u.reverse[j']'(lt_trans hj'i' hi') = u[j] := by
    rw [List.getElem_reverse]; congr 1; omega
  have hlast' : ∀ m : ℕ, j' < m → (hm : m < i') →
      u.reverse[m]'(lt_trans hm hi') ≠ u.reverse[i']'hi' := by
    intro m hjm hmi
    rw [hget_i', List.getElem_reverse]
    exact hfirst (u.length - 1 - m) (by omega) (by omega)
  have hr := getElem_rVector_eq_succ_inf u.reverse hj'i' hi' (by rw [hget_j', hget_i', heq]) hlast'
  have hl_eq : (lVector u)[i]'(by simp; omega) = (rVector u.reverse)[i']'(by simpa using hi') := by
    rw [getElem_lVector, getElem_rVector, leftDistLetter_eq_rightDistLetter_reverse, hget_i']
    congr 1
    rw [List.take_reverse]
    congr 2
    omega
  rw [hl_eq, hr]
  congr 1
  have hrev_getD : ∀ m : ℕ, (hm : m < u.length) →
      (lVector u).getD m 0 = (rVector u.reverse).getD (u.length - 1 - m) 0 := by
    intro m hm
    rw [getD_lVector_eq u hm, getD_rVector_eq u.reverse (by simp; omega),
      leftDistLetter_eq_rightDistLetter_reverse]
    congr 1
    · rw [List.take_reverse]
      congr 2
      omega
    · rw [List.getElem_reverse]
      congr 1
      omega
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun m hm ↦ ?_
    rw [Finset.mem_Ioc] at hm
    have hm' : u.length - 1 - m ∈ Finset.Ico j' i' := by
      rw [Finset.mem_Ico]; omega
    rw [hrev_getD m (by omega)]
    exact Finset.inf'_le (f := fun k ↦ (rVector u.reverse).getD k 0) hm'
  · refine Finset.le_inf' _ _ fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hm' : u.length - 1 - m ∈ Finset.Ioc i j := by
      rw [Finset.mem_Ioc]; omega
    have hidx : u.length - 1 - (u.length - 1 - m) = m := by omega
    have heq_m := hrev_getD (u.length - 1 - m) (by omega)
    rw [hidx] at heq_m
    rw [← heq_m]
    exact Finset.inf'_le (f := fun k ↦ (lVector u).getD k 0) hm'

end SideDistanceProperties

end Papers.arxiv_2412_16560
