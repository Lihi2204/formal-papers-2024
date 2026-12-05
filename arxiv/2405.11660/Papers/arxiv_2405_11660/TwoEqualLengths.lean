module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lages, Pedro Lopes, "On a
   Conjecture by Hayashi on Finite Connected Quandles", arXiv:2405.11660,
   https://arxiv.org/abs/2405.11660, DOI: https://doi.org/10.26493/1855-3974.3529.4e5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11660.CycleDecomposition

/-!
# Profiles with Two Equal Nontrivial Cycle Lengths

Formalization of Proposition 2.2 and Corollary 2.6 of Lages and Lopes (`arXiv:2405.11660`):
when the profile of a finite connected quandle is strictly increasing except for a single equal
pair `ℓ_i = ℓ_{i+1}` (`2 ≤ i ≤ c - 1`) and the distinct nontrivial lengths are pairwise
non-divisible, the maximum entry in the left-translation injectivity pattern is at most `2`, and
no such quandle exists when `c = 5`.

## Main declarations

- `Papers.«arxiv-2405.11660».maxInjectivityPattern_le_two_of_twoEqual`: upper bound `≤ 2` on
  every entry of `Quandle.injectivityPattern Q hconn` under the conditions of Proposition 2.2.
- `Papers.«arxiv-2405.11660».getLast_injectivityPattern_le_two_of_twoEqual`: equivalent bound on
  the last entry of `Quandle.injectivityPattern Q hconn`.
- `Papers.«arxiv-2405.11660».no_quandle_profile_length_five_with_twoEqual`: nonexistence of a
  finite connected quandle of profile length `c = 5` satisfying those hypotheses.

## Source correspondence

`hayashi-AMC-rev2.tex` (lines 1–738):
- `\label{prop:2equals}`: `maxInjectivityPattern_le_two_of_twoEqual`,
  `getLast_injectivityPattern_le_two_of_twoEqual`.
- `\label{cor:5with2equals}`: `no_quandle_profile_length_five_with_twoEqual`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Quandles Finset

namespace Papers.arxiv_2405_11660

private lemma pow_base_rightOp_eq' {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn) {m : ℕ} (x y : Q) :
    (rightTranslation d.base ^ m) (rightOp x y) =
      rightOp ((rightTranslation d.base ^ m) x) ((rightTranslation d.base ^ m) y) := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      rightTranslation_apply, rightTranslation_apply, rightTranslation_apply, ih]
    simp only [rightOp_def]
    exact Shelf.self_distrib (x := d.base) (y := (rightTranslation d.base ^ n) y)
      (z := (rightTranslation d.base ^ n) x)

private lemma eq_of_rightTranslation_apply_eq_of_unique_one {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] (hconn : Rack.IsConnected Q)
    (huniq : ∀ s : Fin (Quandle.profile Q hconn).length,
      (Quandle.profile Q hconn)[s] = 1 → s.1 = 0)
    {x y : Q} (hy : rightTranslation x y = y) : y = x := by
  have hp : (rightTranslation x).cycleLengths = Quandle.profile Q hconn :=
    Quandle.pointCycleLengths_eq_profile hconn x
  have hcnt : (rightTranslation x).cycleLengths.count 1 = 1 := by
    rw [hp]
    cases hprof : Quandle.profile Q hconn with
    | nil => exact absurd hprof (Quandle.profile_ne_nil hconn)
    | cons a t =>
      have ha : a = 1 := by
        have hh := Quandle.head_profile_eq_one hconn
        simpa [hprof] using hh
      subst ha
      have hnot : 1 ∉ t := by
        intro ht
        obtain ⟨k, hk, hk1⟩ := List.mem_iff_getElem.mp ht
        have hkL : k + 1 < (Quandle.profile Q hconn).length := by
          rw [hprof, List.length_cons]
          exact Nat.add_lt_add_right hk 1
        have hget : (Quandle.profile Q hconn)[k + 1]'hkL = 1 := by
          simp [hprof, hk1]
        have h0 := huniq ⟨k + 1, hkL⟩ hget
        change k + 1 = 0 at h0
        omega
      simp [List.count_cons_self, List.count_eq_zero.mpr hnot]
  have hcard : Fintype.card (Function.fixedPoints (rightTranslation x)) = 1 := by
    rw [← Equiv.Perm.count_one_cycleLengths, hcnt]
  have hsub : Subsingleton (Function.fixedPoints (rightTranslation x)) :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  exact congrArg Subtype.val
    (@Subsingleton.elim _ hsub ⟨y, hy⟩ ⟨x, Quandle.rightTrans_self x⟩)

private lemma list_getElem_eq_of_eq {α : Type*} (L : List α) {a b : ℕ}
    (ha : a < L.length) (hb : b < L.length) (hab : a = b) : L[a]'ha = L[b]'hb := by
  subst hab
  rfl

private lemma unique_one_of_twoEqual {L : List ℕ} (hne : L ≠ []) (hhead : L.head hne = 1)
    {i : ℕ} (hi1 : 1 ≤ i)
    (hlt : ∀ j k : Fin L.length,
      j.1 < k.1 → ¬ (j.1 = i ∧ k.1 = i + 1) → L[j] < L[k]) :
    ∀ s : Fin L.length, L[s] = 1 → s.1 = 0 := by
  intro s hs
  by_contra hs0
  have hpos : 0 < s.1 := Nat.pos_of_ne_zero hs0
  let zeroFin : Fin L.length := ⟨0, List.length_pos_of_ne_nil hne⟩
  have hnot_pair : ¬ (zeroFin.1 = i ∧ s.1 = i + 1) := by
    intro h
    change 0 = i ∧ s.1 = i + 1 at h
    omega
  have hlt0s : L[zeroFin] < L[s] := hlt zeroFin s hpos hnot_pair
  have hL0 : L[zeroFin] = 1 := by
    simpa [List.head_eq_getElem, zeroFin] using hhead
  omega

/-- **Proposition 2.2**: if `Q` is a finite connected quandle whose profile `L` satisfies
`1 = L[0] < L[1] < … < L[i] = L[i + 1] < … < L[c - 1]` (`1 ≤ i`, `i + 1 < c`) and `¬ L[j] ∣ L[k]`
for all distinct `j, k ∈ {1, …, c - 1} \ {i + 1}`, then every entry of
`Quandle.injectivityPattern Q hconn` is at most `2`. -/
theorem maxInjectivityPattern_le_two_of_twoEqual
    {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (i : ℕ) (hi1 : 1 ≤ i)
    (hic : i + 1 < (Quandle.profile Q hconn).length)
    (heq : (Quandle.profile Q hconn)[i] = (Quandle.profile Q hconn)[i + 1])
    (hlt : ∀ j k : Fin (Quandle.profile Q hconn).length,
      j.1 < k.1 → ¬ (j.1 = i ∧ k.1 = i + 1) →
        (Quandle.profile Q hconn)[j] < (Quandle.profile Q hconn)[k])
    (hndiv : ∀ j k : Fin (Quandle.profile Q hconn).length,
      j.1 ≠ 0 → j.1 ≠ i + 1 → k.1 ≠ 0 → k.1 ≠ i + 1 → j ≠ k →
        ¬ (Quandle.profile Q hconn)[j] ∣ (Quandle.profile Q hconn)[k]) :
    ∀ m ∈ Quandle.injectivityPattern Q hconn, m ≤ 2 := by
  obtain ⟨d⟩ := exists_cycleDecomposition Q hconn
  rw [← Quandle.injectivityPattern_leftTrans_eq hconn d.base,
    Function.forall_le_injectivityPattern_iff]
  intro y
  set L := Quandle.profile Q hconn
  have huniq : ∀ s : Fin L.length, L[s] = 1 → s.1 = 0 :=
    unique_one_of_twoEqual (Quandle.profile_ne_nil hconn)
      (Quandle.head_profile_eq_one hconn) hi1 hlt
  have hpos_len : 0 < L.length := List.length_pos_of_ne_nil (Quandle.profile_ne_nil hconn)
  let zeroFin : Fin L.length := ⟨0, hpos_len⟩
  obtain ⟨w, hw, _⟩ := d.existsUnique_mem_cycleSet y
  by_cases hw0 : w.1 = 0
  · have hw_eq : w = zeroFin := Fin.ext hw0
    have hy_base : y = d.base := by
      have hy0 : y ∈ d.cycleSet zeroFin := hw_eq ▸ hw
      rw [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hy0
      exact hy0
    have hsub_sing : (Finset.univ.filter fun x : Q ↦ leftTranslation d.base x = y) ⊆ {d.base} := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hx_fix : rightTranslation x d.base = d.base := by
        simpa [leftTranslation_apply, rightTranslation_apply, hy_base] using hx.2
      exact Finset.mem_singleton.mpr
        (eq_of_rightTranslation_apply_eq_of_unique_one hconn huniq hx_fix).symm
    exact (Finset.card_le_card hsub_sing).trans (by simp)
  · have hw_gt1 : 1 < L[w] := by
      have hpos : 0 < w.1 := Nat.pos_of_ne_zero hw0
      have hnot_pair : ¬ (zeroFin.1 = i ∧ w.1 = i + 1) := fun h ↦ by
        change 0 = i ∧ w.1 = i + 1 at h
        omega
      have hlt0w : L[zeroFin] < L[w] := hlt zeroFin w hpos hnot_pair
      have hL0 : L[zeroFin] = 1 := by
        simpa [L, List.head_eq_getElem, zeroFin] using Quandle.head_profile_eq_one hconn
      omega
    have hdvd_imp : ∀ u : Fin L.length, L[w] ∣ L[u] →
        (u = w ∨ (w.1 = i ∧ u.1 = i + 1) ∨ (w.1 = i + 1 ∧ u.1 = i)) := by
      intro u hwu
      by_cases hu0 : u.1 = 0
      · have h1 : L[u] = 1 :=
          (list_getElem_eq_of_eq L u.2 hpos_len hu0).trans
            (by simpa [List.head_eq_getElem] using Quandle.head_profile_eq_one hconn)
        have hle := Nat.le_of_dvd Nat.zero_lt_one (h1 ▸ hwu)
        omega
      · by_cases hpair : (w.1 = i ∧ u.1 = i + 1) ∨ (w.1 = i + 1 ∧ u.1 = i)
        · exact Or.inr hpair
        · by_cases huw : u = w
          · exact Or.inl huw
          · left
            exfalso
            let iFin : Fin L.length := ⟨i, Nat.lt_of_succ_lt hic⟩
            let w' : Fin L.length := if w.1 = i + 1 then iFin else w
            let u' : Fin L.length := if u.1 = i + 1 then iFin else u
            have hw'0 : w'.1 ≠ 0 := by
              by_cases h : w.1 = i + 1
              · simp only [w', h, ↓reduceIte, iFin]; omega
              · simp only [w', h, ↓reduceIte]; exact hw0
            have hu'0 : u'.1 ≠ 0 := by
              by_cases h : u.1 = i + 1
              · simp only [u', h, ↓reduceIte, iFin]; omega
              · simp only [u', h, ↓reduceIte]; exact hu0
            have hw'i1 : w'.1 ≠ i + 1 := by
              by_cases h : w.1 = i + 1
              · simp only [w', h, ↓reduceIte, iFin]; omega
              · simp only [w', h, ↓reduceIte]; exact h
            have hu'i1 : u'.1 ≠ i + 1 := by
              by_cases h : u.1 = i + 1
              · simp only [u', h, ↓reduceIte, iFin]; omega
              · simp only [u', h, ↓reduceIte]; exact h
            have hw'u' : w' ≠ u' := by
              intro h
              have hv : w'.1 = u'.1 := congrArg Fin.val h
              dsimp [w', u'] at hv
              by_cases h1 : w.1 = i + 1 <;> by_cases h2 : u.1 = i + 1 <;>
                simp only [h1, h2, ↓reduceIte] at hv
              · exact huw (Fin.ext (h2.trans h1.symm))
              · exact hpair (Or.inr ⟨h1, hv.symm⟩)
              · exact hpair (Or.inl ⟨hv, h2⟩)
              · exact huw (Fin.ext hv.symm)
            have hLw' : L[w'] = L[w] := by
              by_cases h : w.1 = i + 1
              · exact (list_getElem_eq_of_eq L w'.2 (Nat.lt_of_succ_lt hic)
                  (by simp [w', h, iFin])).trans
                  (heq.trans (list_getElem_eq_of_eq L hic w.2 h.symm))
              · simp [w', h]
            have hLu' : L[u'] = L[u] := by
              by_cases h : u.1 = i + 1
              · exact (list_getElem_eq_of_eq L u'.2 (Nat.lt_of_succ_lt hic)
                  (by simp [u', h, iFin])).trans
                  (heq.trans (list_getElem_eq_of_eq L hic u.2 h.symm))
              · simp [u', h]
            exact hndiv w' u' hw'0 hw'i1 hu'0 hu'i1 hw'u' (hLw' ▸ hLu' ▸ hwu)
    have hcard_block_le : ∀ u : Fin L.length,
        ((d.cycleSet u).filter fun x : Q ↦ rightOp d.base x = y).card ≤ 1 := by
      intro u
      by_cases hy_prod : y ∈ d.prodSet zeroFin u
      · obtain ⟨v, hdvd, hsub, hcnt⟩ :=
          d.prodSet_subset_singleton_cycleSet (u := u) d.cycleSet_zero_eq_singleton
        have hv_eq : v = w := (d.existsUnique_mem_cycleSet y).unique (hsub hy_prod) hw
        have hvw_eq : L[v] = L[w] := congrArg (fun x : Fin L.length ↦ L[x]) hv_eq
        have hw_in_v : y ∈ d.cycleSet v := (congrArg d.cycleSet hv_eq) ▸ hw
        have hdvd' : L[w] ∣ L[u] := hvw_eq ▸ hdvd
        rw [hcnt y hw_in_v]
        change L[u] / L[v] ≤ 1
        rw [hvw_eq]
        rcases hdvd_imp u hdvd' with rfl | ⟨hw0, hu1⟩ | ⟨hw1, hu0⟩
        · rw [Nat.div_self (by omega)]
        · have hLu : L[u] = (Quandle.profile Q hconn)[i + 1] :=
            list_getElem_eq_of_eq L u.2 hic hu1
          have hLw : L[w] = (Quandle.profile Q hconn)[i] :=
            list_getElem_eq_of_eq L w.2 (Nat.lt_of_succ_lt hic) hw0
          have hpos_i : 0 < (Quandle.profile Q hconn)[i] :=
            Quandle.pos_of_mem_profile (List.getElem_mem (Nat.lt_of_succ_lt hic))
          rw [hLu, hLw, heq, Nat.div_self (heq ▸ hpos_i)]
        · have hLu : L[u] = (Quandle.profile Q hconn)[i] :=
            list_getElem_eq_of_eq L u.2 (Nat.lt_of_succ_lt hic) hu0
          have hLw : L[w] = (Quandle.profile Q hconn)[i + 1] :=
            list_getElem_eq_of_eq L w.2 hic hw1
          have hpos_i : 0 < (Quandle.profile Q hconn)[i] :=
            Quandle.pos_of_mem_profile (List.getElem_mem (Nat.lt_of_succ_lt hic))
          rw [hLu, hLw, heq, Nat.div_self (heq ▸ hpos_i)]
      · have hempty : (d.cycleSet u).filter (fun x : Q ↦ rightOp d.base x = y) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hxy
          exact hy_prod (d.mem_prodSet_iff.mpr
            ⟨d.base, d.base_mem_cycleSet_zero, x, hx, hxy⟩)
        rw [hempty, Finset.card_empty]
        exact zero_le_one
    have hmem_pair : ∀ x : Q, rightOp d.base x = y →
        ∃ u : Fin L.length, x ∈ d.cycleSet u ∧
          (u = w ∨ (w.1 = i ∧ u.1 = i + 1) ∨ (w.1 = i + 1 ∧ u.1 = i)) := by
      intro x hxy
      obtain ⟨u, hu, _⟩ := d.existsUnique_mem_cycleSet x
      obtain ⟨v, hdvd, hsub, _⟩ :=
        d.prodSet_subset_singleton_cycleSet (u := u) d.cycleSet_zero_eq_singleton
      have hy_v : y ∈ d.cycleSet v :=
        hsub (d.mem_prodSet_iff.mpr ⟨d.base, d.base_mem_cycleSet_zero, x, hu, hxy⟩)
      have hv_eq : v = w := (d.existsUnique_mem_cycleSet y).unique hy_v hw
      subst hv_eq
      exact ⟨u, hu, hdvd_imp u hdvd⟩
    let iFin : Fin L.length := ⟨i, Nat.lt_of_succ_lt hic⟩
    let i1Fin : Fin L.length := ⟨i + 1, hic⟩
    by_cases hwi : w.1 = i ∨ w.1 = i + 1
    · have hsub_union : (Finset.univ.filter fun x : Q ↦ leftTranslation d.base x = y) ⊆
          ((d.cycleSet iFin).filter fun x : Q ↦ rightOp d.base x = y) ∪
            ((d.cycleSet i1Fin).filter fun x : Q ↦ rightOp d.base x = y) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨u, hu, hor⟩ := hmem_pair x hx.2
        have hu_pair : u = iFin ∨ u = i1Fin := by
          rcases hor with rfl | ⟨_, hu1⟩ | ⟨_, hu0⟩
          · rcases hwi with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          · exact Or.inr (Fin.ext hu1)
          · exact Or.inl (Fin.ext hu0)
        rcases hu_pair with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hx.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hx.2⟩)
      calc (Finset.univ.filter fun x : Q ↦ leftTranslation d.base x = y).card
          ≤ (((d.cycleSet iFin).filter fun x : Q ↦ rightOp d.base x = y) ∪
              ((d.cycleSet i1Fin).filter fun x : Q ↦ rightOp d.base x = y)).card :=
            Finset.card_le_card hsub_union
        _ ≤ ((d.cycleSet iFin).filter fun x : Q ↦ rightOp d.base x = y).card +
              ((d.cycleSet i1Fin).filter fun x : Q ↦ rightOp d.base x = y).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add (hcard_block_le iFin) (hcard_block_le i1Fin)
        _ = 2 := rfl
    · have hsub_single : (Finset.univ.filter fun x : Q ↦ leftTranslation d.base x = y) ⊆
          (d.cycleSet w).filter fun x : Q ↦ rightOp d.base x = y := by
        intro x hx
        rw [Finset.mem_filter] at hx
        obtain ⟨u, hu, hor⟩ := hmem_pair x hx.2
        have hu_eq : u = w := by
          rcases hor with rfl | ⟨hw1, _⟩ | ⟨hw1, _⟩
          · rfl
          · exact False.elim (hwi (Or.inl hw1))
          · exact False.elim (hwi (Or.inr hw1))
        subst hu_eq
        exact Finset.mem_filter.mpr ⟨hu, hx.2⟩
      exact (Finset.card_le_card hsub_single).trans ((hcard_block_le w).trans (by decide))

/-- Equivalent maximum-element formulation of Proposition 2.2 for the last entry of
`Quandle.injectivityPattern Q hconn`. -/
theorem getLast_injectivityPattern_le_two_of_twoEqual
    {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q) (i : ℕ) (hi1 : 1 ≤ i)
    (hic : i + 1 < (Quandle.profile Q hconn).length)
    (heq : (Quandle.profile Q hconn)[i] = (Quandle.profile Q hconn)[i + 1])
    (hlt : ∀ j k : Fin (Quandle.profile Q hconn).length,
      j.1 < k.1 → ¬ (j.1 = i ∧ k.1 = i + 1) →
        (Quandle.profile Q hconn)[j] < (Quandle.profile Q hconn)[k])
    (hndiv : ∀ j k : Fin (Quandle.profile Q hconn).length,
      j.1 ≠ 0 → j.1 ≠ i + 1 → k.1 ≠ 0 → k.1 ≠ i + 1 → j ≠ k →
        ¬ (Quandle.profile Q hconn)[j] ∣ (Quandle.profile Q hconn)[k])
    (hne : Quandle.injectivityPattern Q hconn ≠ []) :
    (Quandle.injectivityPattern Q hconn).getLast hne ≤ 2 :=
  maxInjectivityPattern_le_two_of_twoEqual hconn i hi1 hic heq hlt hndiv _
    (List.getLast_mem hne)

private lemma not_three_rightOp_eq {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q)
    (hmax : ∀ m ∈ Quandle.injectivityPattern Q hconn, m ≤ 2)
    (a b₁ b₂ b₃ : Q) (h12 : b₁ ≠ b₂) (h23 : b₂ ≠ b₃) (h13 : b₁ ≠ b₃)
    (heq12 : rightOp a b₁ = rightOp a b₂) (heq23 : rightOp a b₂ = rightOp a b₃) : False := by
  have hle : ∀ y : Q, #{x : Q | leftTranslation a x = y} ≤ 2 := by
    rw [← Function.forall_le_injectivityPattern_iff, leftTranslation_def,
      Quandle.injectivityPattern_leftTrans_eq hconn a]
    exact hmax
  set y := rightOp a b₁
  let S : Finset Q := insert b₁ (insert b₂ {b₃})
  have hS_sub : S ⊆ Finset.univ.filter fun x : Q ↦ leftTranslation a x = y := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact heq12.symm
    · exact (heq12.trans heq23).symm
  have hb23 : b₂ ∉ ({b₃} : Finset Q) := Finset.notMem_singleton.mpr h23
  have hb1 : b₁ ∉ insert b₂ ({b₃} : Finset Q) := by
    simp [h12, h13]
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem hb1, Finset.card_insert_of_notMem hb23,
      Finset.card_singleton]
  have hle2 := (Finset.card_le_card hS_sub).trans (hle y)
  omega

private lemma disjoint_prodSet_cycleSet_of_eq {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hmax : ∀ m ∈ Quandle.injectivityPattern Q hconn, m ≤ 2)
    {t u v : Fin (Quandle.profile Q hconn).length}
    (hpos : 0 < (Quandle.profile Q hconn)[t])
    (hlt : (Quandle.profile Q hconn)[t] < (Quandle.profile Q hconn)[u])
    (hndvd : ¬ (Quandle.profile Q hconn)[t] ∣ (Quandle.profile Q hconn)[u])
    (heq : (Quandle.profile Q hconn)[v] = (Quandle.profile Q hconn)[t]) :
    Disjoint (d.prodSet t u) (d.cycleSet v) := by
  rw [Finset.disjoint_left]
  intro k hk_prod hk_v
  obtain ⟨a, ha, b, hb, rfl⟩ := d.mem_prodSet_iff.mp hk_prod
  set m := (Quandle.profile Q hconn)[t]
  set b₁ := (rightTranslation d.base ^ m) b
  set b₂ := (rightTranslation d.base ^ (2 * m)) b
  have hma : (rightTranslation d.base ^ m) a = a :=
    (d.pow_base_apply_eq_self_iff ha m).mpr dvd_rfl
  have h2ma : (rightTranslation d.base ^ (2 * m)) a = a :=
    (d.pow_base_apply_eq_self_iff ha (2 * m)).mpr (dvd_mul_left m 2)
  have hmk : (rightTranslation d.base ^ m) (rightOp a b) = rightOp a b :=
    (d.pow_base_apply_eq_self_iff hk_v m).mpr (heq ▸ dvd_rfl)
  have h2mk : (rightTranslation d.base ^ (2 * m)) (rightOp a b) = rightOp a b :=
    (d.pow_base_apply_eq_self_iff hk_v (2 * m)).mpr (heq ▸ dvd_mul_left m 2)
  have heq1 : rightOp a b₁ = rightOp a b := by
    have hact := pow_base_rightOp_eq' d (m := m) a b
    rw [hma, hmk] at hact
    exact hact.symm
  have heq2 : rightOp a b₂ = rightOp a b := by
    have hact := pow_base_rightOp_eq' d (m := 2 * m) a b
    rw [h2ma, h2mk] at hact
    exact hact.symm
  have hb12 : b ≠ b₁ := by
    intro h
    have hdvd := (d.pow_base_apply_eq_self_iff hb m).mp h.symm
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hb23 : b₁ ≠ b₂ := by
    intro h
    have hb₁_mem : b₁ ∈ d.cycleSet u := d.pow_base_mem_cycleSet hb m
    have hb₂_eq : b₂ = (rightTranslation d.base ^ m) b₁ := by
      dsimp [b₂, b₁]
      rw [two_mul, pow_add, Equiv.Perm.mul_apply]
    have hdvd := (d.pow_base_apply_eq_self_iff hb₁_mem m).mp (hb₂_eq ▸ h.symm)
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hb13 : b ≠ b₂ := by
    intro h
    have hdvd := (d.pow_base_apply_eq_self_iff hb (2 * m)).mp h.symm
    obtain ⟨q, hq⟩ := hdvd
    rcases q with _ | _ | q
    · rw [mul_zero] at hq
      omega
    · simp only [zero_add, mul_one] at hq
      exact hndvd ⟨2, by rw [← hq, mul_comm]⟩
    · have hle : (Quandle.profile Q hconn)[u] * 2 ≤
          (Quandle.profile Q hconn)[u] * (q + 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hle2 : (Quandle.profile Q hconn)[u] * 2 ≤ 2 * m := hq ▸ hle
      omega
  exact not_three_rightOp_eq hconn hmax a b b₁ b₂ hb12 hb23 hb13 heq1.symm
    (heq1.trans heq2.symm)

private lemma prodSet_c2_c4_subset_c1_of_two_le {Q : Type*} [Quandle Q] [Fintype Q]
    [DecidableEq Q] {hconn : Rack.IsConnected Q} (d : CycleDecomposition Q hconn)
    (hmax : ∀ m ∈ Quandle.injectivityPattern Q hconn, m ≤ 2)
    (hlen5 : (Quandle.profile Q hconn).length = 5)
    {i : ℕ} (hi2 : i = 2 ∨ i = 3)
    (heq : (Quandle.profile Q hconn)[i]'(by omega) =
      (Quandle.profile Q hconn)[i + 1]'(by omega))
    (hlt : ∀ j k : Fin (Quandle.profile Q hconn).length,
      j.1 < k.1 → ¬ (j.1 = i ∧ k.1 = i + 1) →
        (Quandle.profile Q hconn)[j] < (Quandle.profile Q hconn)[k])
    (hndiv : ∀ j k : Fin (Quandle.profile Q hconn).length,
      j.1 ≠ 0 → j.1 ≠ i + 1 → k.1 ≠ 0 → k.1 ≠ i + 1 → j ≠ k →
        ¬ (Quandle.profile Q hconn)[j] ∣ (Quandle.profile Q hconn)[k]) : False := by
  set L := Quandle.profile Q hconn
  let c0 : Fin L.length := ⟨0, by omega⟩
  let c1 : Fin L.length := ⟨1, by omega⟩
  let c2 : Fin L.length := ⟨2, by omega⟩
  let c3 : Fin L.length := ⟨3, by omega⟩
  let c4 : Fin L.length := ⟨4, by omega⟩
  have hL0 : L[c0] = 1 := by
    simpa [L, List.head_eq_getElem, c0] using Quandle.head_profile_eq_one hconn
  have hlt12 : L[c1] < L[c2] := hlt c1 c2 (by simp [c1, c2]) (fun h ↦ by
    change 1 = i ∧ 2 = i + 1 at h
    omega)
  have hlt24 : L[c2] < L[c4] := hlt c2 c4 (by simp [c2, c4]) (fun h ↦ by
    change 2 = i ∧ 4 = i + 1 at h
    omega)
  have hndiv24 : ¬ L[c2] ∣ L[c4] := by
    rcases hi2 with rfl | rfl
    · exact hndiv c2 c4 (by simp [c2]) (by simp [c2]) (by simp [c4]) (by simp [c4])
        (Fin.ne_of_val_ne (by simp [c2, c4]))
    · have h23 := hndiv c2 c3 (by simp [c2]) (by simp [c2]) (by simp [c3]) (by simp [c3])
        (Fin.ne_of_val_ne (by simp [c2, c3]))
      have h34 : L[c3] = L[c4] := heq
      exact h34 ▸ h23
  have hsub : d.prodSet c2 c4 ⊆ d.cycleSet c1 := by
    intro z hz
    have hcu := d.prodSet_subset_cycleUnion_not_dvd (t := c2) (u := c4) hndiv24 hz
    rw [CycleDecomposition.mem_cycleUnion_iff] at hcu
    obtain ⟨w, hw_mem, hw⟩ := hcu
    rw [Finset.mem_filter] at hw_mem
    have hndiv_w4 : ¬ L[w] ∣ L[c4] := hw_mem.2.1
    rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 ∨ w.1 = 4) with
      hw0 | hw1 | hw2 | hw3 | hw4
    · have hw_eq : w = c0 := Fin.ext hw0
      exact False.elim (hndiv_w4 (hw_eq ▸ hL0 ▸ one_dvd _))
    · have hw_eq : w = c1 := Fin.ext hw1
      exact hw_eq ▸ hw
    · have hw_eq : w = c2 := Fin.ext hw2
      have hpos2 : 0 < L[c2] := Quandle.pos_of_mem_profile (List.getElem_mem c2.2)
      have hdisj := disjoint_prodSet_cycleSet_of_eq d hmax hpos2 hlt24 hndiv24
        (congrArg (fun x ↦ L[x]) hw_eq)
      exact False.elim (Finset.disjoint_left.mp hdisj hz (hw_eq ▸ hw))
    · have hw_eq : w = c3 := Fin.ext hw3
      rcases hi2 with rfl | rfl
      · have hpos2 : 0 < L[c2] := Quandle.pos_of_mem_profile (List.getElem_mem c2.2)
        have h32 : L[c3] = L[c2] := heq.symm
        have hdisj := disjoint_prodSet_cycleSet_of_eq d hmax hpos2 hlt24 hndiv24 h32
        exact False.elim (Finset.disjoint_left.mp hdisj hz (hw_eq ▸ hw))
      · have h34 : L[c3] = L[c4] := heq
        exact False.elim (hndiv_w4 (hw_eq ▸ h34 ▸ dvd_rfl))
    · have hw_eq : w = c4 := Fin.ext hw4
      exact False.elim (hndiv_w4 (hw_eq ▸ dvd_rfl))
  have himg_sub : (d.cycleSet c2).image (rightTranslation (d.rep c4)) ⊆ d.cycleSet c1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hsub (d.mem_prodSet_iff.mpr ⟨x, hx, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
  have hcard_le : L[c2] ≤ L[c1] := by
    rw [← d.card_cycleSet c2, ← d.card_cycleSet c1,
      ← Finset.card_image_of_injective (d.cycleSet c2) (rightTranslation (d.rep c4)).injective]
    exact Finset.card_le_card himg_sub
  omega

/-- **Corollary 2.6**: there exists no finite connected quandle of profile length `5` satisfying
the hypotheses of Proposition 2.2. -/
theorem no_quandle_profile_length_five_with_twoEqual
    {Q : Type*} [Quandle Q] [Fintype Q] [DecidableEq Q]
    (hconn : Rack.IsConnected Q)
    (hlen5 : (Quandle.profile Q hconn).length = 5)
    (i : ℕ) (hi1 : 1 ≤ i) (hic : i + 1 < 5)
    (heq : (Quandle.profile Q hconn)[i]'(by omega) =
      (Quandle.profile Q hconn)[i + 1]'(by omega))
    (hlt : ∀ j k : Fin (Quandle.profile Q hconn).length,
      j.1 < k.1 → ¬ (j.1 = i ∧ k.1 = i + 1) →
        (Quandle.profile Q hconn)[j] < (Quandle.profile Q hconn)[k])
    (hndiv : ∀ j k : Fin (Quandle.profile Q hconn).length,
      j.1 ≠ 0 → j.1 ≠ i + 1 → k.1 ≠ 0 → k.1 ≠ i + 1 → j ≠ k →
        ¬ (Quandle.profile Q hconn)[j] ∣ (Quandle.profile Q hconn)[k]) :
    False := by
  have hmax := maxInjectivityPattern_le_two_of_twoEqual hconn i hi1 (by omega) heq hlt hndiv
  obtain ⟨d⟩ := exists_cycleDecomposition Q hconn
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | hi2
  · set L := Quandle.profile Q hconn
    have huniq : ∀ s : Fin L.length, L[s] = 1 → s.1 = 0 :=
      unique_one_of_twoEqual (Quandle.profile_ne_nil hconn)
        (Quandle.head_profile_eq_one hconn) hi1 hlt
    let c0 : Fin L.length := ⟨0, by omega⟩
    let c1 : Fin L.length := ⟨1, by omega⟩
    let c2 : Fin L.length := ⟨2, by omega⟩
    let c3 : Fin L.length := ⟨3, by omega⟩
    let c4 : Fin L.length := ⟨4, by omega⟩
    have hL0 : L[c0] = 1 := by
      simpa [L, List.head_eq_getElem, c0] using Quandle.head_profile_eq_one hconn
    have h12 : L[c1] = L[c2] := heq
    have hpos1 : 0 < L[c1] := Quandle.pos_of_mem_profile (List.getElem_mem c1.2)
    have hpos2 : 0 < L[c2] := Quandle.pos_of_mem_profile (List.getElem_mem c2.2)
    have hpos3 : 0 < L[c3] := Quandle.pos_of_mem_profile (List.getElem_mem c3.2)
    have hlt14 : L[c1] < L[c4] := hlt c1 c4 (by simp [c1, c4]) (fun h ↦ by
      change 1 = 1 ∧ 4 = 1 + 1 at h
      omega)
    have hlt24 : L[c2] < L[c4] := hlt c2 c4 (by simp [c2, c4]) (fun h ↦ by
      change 2 = 1 ∧ 4 = 1 + 1 at h
      omega)
    have hlt34 : L[c3] < L[c4] := hlt c3 c4 (by simp [c3, c4]) (fun h ↦ by
      change 3 = 1 ∧ 4 = 1 + 1 at h
      omega)
    have hndiv13 : ¬ L[c1] ∣ L[c3] :=
      hndiv c1 c3 (by simp [c1]) (by simp [c1]) (by simp [c3]) (by simp [c3])
        (Fin.ne_of_val_ne (by simp [c1, c3]))
    have hndiv14 : ¬ L[c1] ∣ L[c4] :=
      hndiv c1 c4 (by simp [c1]) (by simp [c1]) (by simp [c4]) (by simp [c4])
        (Fin.ne_of_val_ne (by simp [c1, c4]))
    have hndiv34 : ¬ L[c3] ∣ L[c4] :=
      hndiv c3 c4 (by simp [c3]) (by simp [c3]) (by simp [c4]) (by simp [c4])
        (Fin.ne_of_val_ne (by simp [c3, c4]))
    have hdvd4_mem : ∀ w : Fin L.length, L[w] ∣ L[c4] → w.1 = 0 ∨ w.1 = 4 := by
      intro w hw4
      rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 ∨ w.1 = 4) with
        hw0 | hw1 | hw2 | hw3 | hw4'
      · exact Or.inl hw0
      · have hw_eq : w = c1 := Fin.ext hw1
        exact False.elim (hndiv14 (hw_eq ▸ hw4))
      · have hw_eq : w = c2 := Fin.ext hw2
        exact False.elim (hndiv14 (h12 ▸ hw_eq ▸ hw4))
      · have hw_eq : w = c3 := Fin.ext hw3
        exact False.elim (hndiv34 (hw_eq ▸ hw4))
      · exact Or.inr hw4'
    let f : Equiv.Perm Q := rightTranslation (d.rep c4)
    have hf_c0 : f d.base ∉ d.cycleUnion {c1, c2} := by
      have hcu := d.prodSet_subset_cycleUnion_dvd_lcm c0 c4
        (d.mem_prodSet_iff.mpr
          ⟨d.base, d.base_mem_cycleSet_zero, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
      rw [CycleDecomposition.mem_cycleUnion_iff] at hcu
      obtain ⟨w, hw_mem, hw⟩ := hcu
      rw [Finset.mem_filter] at hw_mem
      have hwlcm : L[w] ∣ Nat.lcm L[c0] L[c4] := hw_mem.2
      rw [hL0, Nat.lcm_one_left] at hwlcm
      have hw_eq : w = c4 := by
        rcases hdvd4_mem w hwlcm with hw0 | hw4
        · exfalso
          have h0 : w = c0 := Fin.ext hw0
          have hbase : f d.base ∈ d.cycleSet c0 := h0 ▸ hw
          rw [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hbase
          have hrep_eq := eq_of_rightTranslation_apply_eq_of_unique_one hconn huniq hbase
          exact Finset.disjoint_left.mp (d.disjoint_cycleSet (Fin.ne_of_val_ne (by simp [c4])))
            d.base_mem_cycleSet_zero (hrep_eq ▸ d.rep_mem_cycleSet c4)
        · exact Fin.ext hw4
      rw [hw_eq] at hw
      intro hmem
      rw [CycleDecomposition.mem_cycleUnion_iff] at hmem
      obtain ⟨u, hu_mem, hu⟩ := hmem
      have hne : u ≠ c4 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl <;> exact Fin.ne_of_val_ne (by simp [c1, c2, c4])
      exact Finset.disjoint_left.mp (d.disjoint_cycleSet hne) hu hw
    have hff : ∀ x : Q, f (f⁻¹ x) = x := fun x ↦ by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
    have hf_c12 : ∀ t : Fin L.length, (t = c1 ∨ t = c2) → ∀ z ∈ d.cycleSet t,
        f z ∉ d.cycleUnion {c1, c2} := by
      intro t ht z hz hmem
      rcases ht with rfl | rfl
      · have hcu := d.prodSet_subset_cycleUnion_not_dvd (t := c1) (u := c4) hndiv14
          (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
        rw [CycleDecomposition.mem_cycleUnion_iff] at hcu hmem
        obtain ⟨w, _, hw⟩ := hcu
        obtain ⟨u, hu_mem, hu⟩ := hmem
        have hu_eq : u = w := (d.existsUnique_mem_cycleSet (f z)).unique hu hw
        rcases hu_eq with rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl
        · have hdisj := disjoint_prodSet_cycleSet_of_eq d hmax hpos1 hlt14 hndiv14 rfl
          exact Finset.disjoint_left.mp hdisj
            (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩) hw
        · have hdisj := disjoint_prodSet_cycleSet_of_eq d hmax hpos1 hlt14 hndiv14 h12.symm
          exact Finset.disjoint_left.mp hdisj
            (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩) hw
      · have hcu := d.prodSet_subset_cycleUnion_not_dvd (t := c2) (u := c4) (h12 ▸ hndiv14)
          (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
        rw [CycleDecomposition.mem_cycleUnion_iff] at hcu hmem
        obtain ⟨w, _, hw⟩ := hcu
        obtain ⟨u, hu_mem, hu⟩ := hmem
        have hu_eq : u = w := (d.existsUnique_mem_cycleSet (f z)).unique hu hw
        rcases hu_eq with rfl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl
        · have hdisj := disjoint_prodSet_cycleSet_of_eq d hmax hpos2 hlt24 (h12 ▸ hndiv14) h12
          exact Finset.disjoint_left.mp hdisj
            (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩) hw
        · have hdisj := disjoint_prodSet_cycleSet_of_eq d hmax hpos2 hlt24 (h12 ▸ hndiv14) rfl
          exact Finset.disjoint_left.mp hdisj
            (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩) hw
    have hf_c4 : ∀ z ∈ d.cycleSet c4, f z ∉ d.cycleUnion {c1, c2} := by
      intro z hz hmem
      have hcu := d.prodSet_subset_cycleUnion_dvd_lcm c4 c4
        (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
      rw [CycleDecomposition.mem_cycleUnion_iff] at hcu
      obtain ⟨w, hw_mem, hw⟩ := hcu
      rw [Finset.mem_filter] at hw_mem
      have hwlcm : L[w] ∣ Nat.lcm L[c4] L[c4] := hw_mem.2
      rw [Nat.lcm_self] at hwlcm
      rw [CycleDecomposition.mem_cycleUnion_iff] at hmem
      obtain ⟨u, hu_mem, hu⟩ := hmem
      have hu_eq : u = w := (d.existsUnique_mem_cycleSet (f z)).unique hu hw
      rcases hu_eq with rfl
      rcases hdvd4_mem u hwlcm with hu0 | hu4
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl <;> simp [c1, c2] at hu0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
        rcases hu_mem with rfl | rfl <;> simp [c1, c2] at hu4
    have hunion_sub_img : d.cycleUnion {c1, c2} ⊆ (d.cycleSet c3).image f := by
      intro y hy
      rw [Finset.mem_image]
      refine ⟨f⁻¹ y, ?_, hff y⟩
      obtain ⟨s, hs, _⟩ := d.existsUnique_mem_cycleSet (f⁻¹ y)
      rcases (by omega : s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 ∨ s.1 = 3 ∨ s.1 = 4) with
        hs0 | hs1 | hs2 | hs3 | hs4
      · have hs_eq : s = c0 := Fin.ext hs0
        have hbase : f⁻¹ y ∈ d.cycleSet c0 := hs_eq ▸ hs
        rw [d.cycleSet_zero_eq_singleton, Finset.mem_singleton] at hbase
        have hy_eq : y = f d.base := by rw [← hbase, hff y]
        exact False.elim (hf_c0 (hy_eq ▸ hy))
      · have hs_eq : s = c1 := Fin.ext hs1
        have hbad := hf_c12 c1 (Or.inl rfl) (f⁻¹ y) (hs_eq ▸ hs)
        rw [hff y] at hbad
        exact False.elim (hbad hy)
      · have hs_eq : s = c2 := Fin.ext hs2
        have hbad := hf_c12 c2 (Or.inr rfl) (f⁻¹ y) (hs_eq ▸ hs)
        rw [hff y] at hbad
        exact False.elim (hbad hy)
      · exact (Fin.ext hs3 : s = c3) ▸ hs
      · have hs_eq : s = c4 := Fin.ext hs4
        have hbad := hf_c4 (f⁻¹ y) (hs_eq ▸ hs)
        rw [hff y] at hbad
        exact False.elim (hbad hy)
    have himg_sub_union : (d.cycleSet c3).image f ⊆ d.cycleUnion {c1, c2} := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hcu := d.prodSet_subset_cycleUnion_not_dvd (t := c3) (u := c4) hndiv34
        (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩)
      rw [CycleDecomposition.mem_cycleUnion_iff] at hcu ⊢
      obtain ⟨w, hw_mem, hw⟩ := hcu
      rw [Finset.mem_filter] at hw_mem
      have hndiv_w4 : ¬ L[w] ∣ L[c4] := hw_mem.2.1
      rcases (by omega : w.1 = 0 ∨ w.1 = 1 ∨ w.1 = 2 ∨ w.1 = 3 ∨ w.1 = 4) with
        hw0 | hw1 | hw2 | hw3 | hw4
      · have hw_eq : w = c0 := Fin.ext hw0
        exact False.elim (hndiv_w4 (hw_eq ▸ hL0 ▸ one_dvd _))
      · have hw_eq : w = c1 := Fin.ext hw1
        exact ⟨c1, Finset.mem_insert_self _ _, hw_eq ▸ hw⟩
      · have hw_eq : w = c2 := Fin.ext hw2
        exact ⟨c2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hw_eq ▸ hw⟩
      · have hw_eq : w = c3 := Fin.ext hw3
        have hdisj := disjoint_prodSet_cycleSet_of_eq d hmax hpos3 hlt34 hndiv34 rfl
        exact False.elim (Finset.disjoint_left.mp hdisj
          (d.mem_prodSet_iff.mpr ⟨z, hz, d.rep c4, d.rep_mem_cycleSet c4, rfl⟩) (hw_eq ▸ hw))
      · have hw_eq : w = c4 := Fin.ext hw4
        exact False.elim (hndiv_w4 (hw_eq ▸ dvd_rfl))
    have hcard_union : (d.cycleUnion {c1, c2}).card = L[c1] + L[c2] := by
      rw [d.card_cycleUnion, Finset.sum_pair (Fin.ne_of_val_ne (by simp [c1, c2]))]
    have hcard_img : ((d.cycleSet c3).image f).card = L[c3] := by
      rw [Finset.card_image_of_injective (d.cycleSet c3) f.injective, d.card_cycleSet c3]
    have hle1 : L[c1] + L[c2] ≤ L[c3] := by
      rw [← hcard_union, ← hcard_img]
      exact Finset.card_le_card hunion_sub_img
    have hle2 : L[c3] ≤ L[c1] + L[c2] := by
      rw [← hcard_union, ← hcard_img]
      exact Finset.card_le_card himg_sub_union
    have hL3 : L[c3] = L[c1] * 2 := by omega
    exact hndiv13 ⟨2, hL3⟩
  · exact prodSet_c2_c4_subset_c1_of_two_le d hmax hlen5 hi2 heq hlt hndiv

end Papers.arxiv_2405_11660
