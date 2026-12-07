module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Fernandes, Alexei Vernitski, "Groups
   of permutations preserving orientation (parity) of subsets of a fixed size, and related
   monoids", arXiv:2402.05777v2, https://arxiv.org/abs/2402.05777v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05777.Inversions

/-!
# Classification of $\Gamma_n^t$ for $t = 2, \dots, n - 2$

This module formalizes under standard Lean axioms the betweenness predicate, the inversion-parity
comparison lemma, the dihedral containment and generator membership lemmas, and the full
classification of the subset-parity permutation groups $\Gamma_n^t$ for $2 \le t \le n - 2$ from
Section 3 of Fernandes and Vernitski, *Groups of permutations preserving orientation (parity) of
subsets of a fixed size, and related monoids* (`arXiv:2402.05777v2`).

## Main declarations

* `Papers.arxiv_2402_05777.LiesBetween`,
  `Papers.arxiv_2402_05777.liesBetween_iff_inversions_ne`: the cyclic betweenness predicate and
  its two-element inversion-parity characterization.
* `Papers.arxiv_2402_05777.card_inversions_insert_mod_two`: Lemma 2 (`lem:between`).
* `Papers.arxiv_2402_05777.mem_dihedralPermGroup_iff_forall_adjacent`,
  `Papers.arxiv_2402_05777.gammaGroup_le_dihedralPermGroup`: adjacency characterization of $D_n$
  and Lemma 3 (`lem:in-D`).
* `Papers.arxiv_2402_05777.sigmaPerm_mem_gammaGroup_iff`,
  `Papers.arxiv_2402_05777.rhoPerm_mem_gammaGroup_iff`: Lemma 4 (`lem:sigma-in-Gamma`) and
  Lemma 5 (`lem:rho-in-Gamma`).
* `Papers.arxiv_2402_05777.gammaGroup_eq_bot_of_mod_four_eq_two`,
  `Papers.arxiv_2402_05777.gammaGroup_eq_cyclicShiftGroup_of_mod_four_eq_three`,
  `Papers.arxiv_2402_05777.gammaGroup_eq_rhoGroup_of_mod_four_eq_zero`,
  `Papers.arxiv_2402_05777.gammaGroup_eq_dihedralPermGroup_of_mod_four_eq_one`,
  `Papers.arxiv_2402_05777.gammaGroup_classify_two_to_sub_two`: Theorem 6 (`2ton-2`).

## Source correspondence

* Section 3 (lines 119–175): betweenness predicate (lines 127–131), Lemma 2 (`lem:between`),
  Lemma 3 (`lem:in-D`), Lemma 4 (`lem:sigma-in-Gamma`), Lemma 5 (`lem:rho-in-Gamma`), and
  Theorem 6 (`2ton-2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05777

private theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h h' => h' h)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-! ### Betweenness and two-element inversion parity -/

/-- `LiesBetween α a b` means `b ≠ a`, `b ≠ sigmaPerm n a`, and `α b` lies between `α a` and
`α (sigmaPerm n a)` in the cyclic sense: strictly inside the interval from
`min (α a) (α (sigmaPerm n a))` to `max (α a) (α (sigmaPerm n a))` when `a < sigmaPerm n a`, and
not strictly inside that interval when `sigmaPerm n a < a`. -/
def LiesBetween {n : ℕ} (α : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  b ≠ a ∧ b ≠ sigmaPerm n a ∧
    ((a < sigmaPerm n a ∧ min (α a) (α (sigmaPerm n a)) < α b ∧
        α b < max (α a) (α (sigmaPerm n a))) ∨
     (sigmaPerm n a < a ∧ ¬(min (α a) (α (sigmaPerm n a)) < α b ∧
        α b < max (α a) (α (sigmaPerm n a)))))

/-- Unfolding lemma for `LiesBetween`. -/
theorem liesBetween_def {n : ℕ} (α : Equiv.Perm (Fin n)) (a b : Fin n) :
    LiesBetween α a b ↔
      b ≠ a ∧ b ≠ sigmaPerm n a ∧
        ((a < sigmaPerm n a ∧ min (α a) (α (sigmaPerm n a)) < α b ∧
            α b < max (α a) (α (sigmaPerm n a))) ∨
         (sigmaPerm n a < a ∧ ¬(min (α a) (α (sigmaPerm n a)) < α b ∧
            α b < max (α a) (α (sigmaPerm n a))))) := by rfl

/-- Computable decidability of `LiesBetween`. -/
instance instDecidableLiesBetween {n : ℕ} (α : Equiv.Perm (Fin n)) (a b : Fin n) :
    Decidable (LiesBetween α a b) :=
  decidable_of_iff _ (liesBetween_def α a b).symm

/-- For `a : Fin n`, `a < sigmaPerm n a` holds if and only if `(a : ℕ) + 1 < n`. -/
theorem lt_sigmaPerm_iff {n : ℕ} (a : Fin n) : a < sigmaPerm n a ↔ (a : ℕ) + 1 < n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos a).ne'
  rw [Fin.lt_def, val_sigmaPerm hn]
  by_cases h : (a : ℕ) + 1 < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · have heq : (a : ℕ) + 1 = n := by omega
    rw [heq, Nat.mod_self]; omega

/-- For `2 ≤ n`, `sigmaPerm n` has no fixed points. -/
theorem ne_sigmaPerm {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : a ≠ sigmaPerm n a := by
  intro h
  have hval := congrArg Fin.val h
  rw [val_sigmaPerm (by omega)] at hval
  by_cases hlt : (a : ℕ) + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have heq : (a : ℕ) + 1 = n := by omega
    rw [heq, Nat.mod_self] at hval; omega

/-- When `a < sigmaPerm n a`, `LiesBetween α a b` simplifies to strict containment of `α b`
between `min (α a) (α (sigmaPerm n a))` and `max (α a) (α (sigmaPerm n a))`. -/
theorem liesBetween_iff_of_lt {n : ℕ} (α : Equiv.Perm (Fin n)) {a b : Fin n}
    (ha : a < sigmaPerm n a) :
    LiesBetween α a b ↔
      min (α a) (α (sigmaPerm n a)) < α b ∧ α b < max (α a) (α (sigmaPerm n a)) := by
  rw [liesBetween_def]
  refine ⟨fun ⟨_, _, h⟩ => h.elim And.right (fun h' => absurd (ha.trans h'.1) (lt_irrefl _)),
    fun ⟨hlo, hhi⟩ => ?_⟩
  have hba : b ≠ a := fun h => by
    subst h
    rcases le_total (α b) (α (sigmaPerm n b)) with hle | hle
    · exact lt_irrefl _ (min_eq_left hle ▸ hlo)
    · exact lt_irrefl _ (max_eq_left hle ▸ hhi)
  have hba' : b ≠ sigmaPerm n a := fun h => by
    subst h
    rcases le_total (α a) (α (sigmaPerm n a)) with hle | hle
    · exact lt_irrefl _ (max_eq_right hle ▸ hhi)
    · exact lt_irrefl _ (min_eq_right hle ▸ hlo)
  exact ⟨hba, hba', Or.inl ⟨ha, hlo, hhi⟩⟩

/-- Filtering `(Finset.univ.erase a).erase (sigmaPerm n a)` by `LiesBetween α a` agrees with
filtering `Finset.univ`. -/
theorem filter_liesBetween_erase_erase {n : ℕ} (α : Equiv.Perm (Fin n)) (a : Fin n) :
    ((Finset.univ.erase a).erase (sigmaPerm n a)).filter (LiesBetween α a) =
      Finset.univ.filter (LiesBetween α a) := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
  exact ⟨fun ⟨⟨_, _⟩, hb⟩ => hb, fun hb => ⟨⟨((liesBetween_def α a b).mp hb).2.1,
    ((liesBetween_def α a b).mp hb).1⟩, hb⟩⟩

/-- When `a < sigmaPerm n a`, the number of elements `b : Fin n` satisfying `LiesBetween α a b`
equals `Int.natAbs ((α a : ℤ) - (α (sigmaPerm n a) : ℤ)) - 1`. -/
theorem card_filter_liesBetween_of_lt {n : ℕ} (α : Equiv.Perm (Fin n)) {a : Fin n}
    (ha : a < sigmaPerm n a) :
    (Finset.univ.filter (LiesBetween α a)).card =
      Int.natAbs ((α a : ℤ) - (α (sigmaPerm n a) : ℤ)) - 1 := by
  let u : Fin n := min (α a) (α (sigmaPerm n a))
  let v : Fin n := max (α a) (α (sigmaPerm n a))
  have hbij : (Finset.univ.filter (LiesBetween α a)).card =
      (Finset.Ioo (u : ℕ) (v : ℕ)).card := by
    refine Finset.card_bij (fun b _ => (α b : ℕ)) (fun b hb => ?_)
      (fun b₁ _ b₂ _ h => α.injective (Fin.ext h)) (fun y hy => ?_)
    · rw [Finset.mem_filter] at hb
      have ⟨hlo, hhi⟩ := (liesBetween_iff_of_lt α ha).mp hb.2
      exact Finset.mem_Ioo.mpr ⟨Fin.lt_def.mp hlo, Fin.lt_def.mp hhi⟩
    · rw [Finset.mem_Ioo] at hy
      have hylt : y < n := hy.2.trans v.isLt
      refine ⟨α.symm ⟨y, hylt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      rw [liesBetween_iff_of_lt α ha, Equiv.apply_symm_apply]
      exact ⟨Fin.lt_def.mpr hy.1, Fin.lt_def.mpr hy.2⟩
  rw [hbij, Nat.card_Ioo]
  have hdiff : (v : ℕ) - (u : ℕ) = Int.natAbs ((α a : ℤ) - (α (sigmaPerm n a) : ℤ)) := by
    rcases le_total (α a) (α (sigmaPerm n a)) with h | h
    · have hu : (u : ℕ) = (α a : ℕ) := by simp [u, min_eq_left h]
      have hv : (v : ℕ) = (α (sigmaPerm n a) : ℕ) := by simp [v, max_eq_right h]
      have hle : (α a : ℕ) ≤ (α (sigmaPerm n a) : ℕ) := Fin.le_def.mp h
      rw [hu, hv]; omega
    · have hu : (u : ℕ) = (α (sigmaPerm n a) : ℕ) := by simp [u, min_eq_right h]
      have hv : (v : ℕ) = (α a : ℕ) := by simp [v, max_eq_left h]
      have hle : (α (sigmaPerm n a) : ℕ) ≤ (α a : ℕ) := Fin.le_def.mp h
      rw [hu, hv]; omega
  rw [← hdiff]

private theorem card_inversions_pair_eq_ite {n : ℕ} (f : Fin n → Fin n) {x b : Fin n}
    (hxb : x ≠ b) :
    (({x, b} : Finset (Fin n)).inversions f).card =
      if (b < x ∧ f x < f b) ∨ (x < b ∧ f b < f x) then 1 else 0 := by
  have hsingle : ({b} : Finset (Fin n)).inversions f = ∅ := by
    ext ⟨u, v⟩; simp only [Finset.mem_inversions, Finset.mem_singleton, Finset.notMem_empty,
      iff_false]; rintro ⟨rfl, rfl, hlt, -⟩; exact lt_irrefl _ hlt
  have hnotmem : x ∉ ({b} : Finset (Fin n)) := Finset.notMem_singleton.mpr hxb
  rw [Finset.card_inversions_insert f hnotmem, hsingle, Finset.card_empty, Nat.zero_add]
  by_cases h1 : b < x ∧ f x < f b
  · have h2 : ¬(x < b ∧ f b < f x) := fun h => absurd (h1.1.trans h.1) (lt_irrefl _)
    simp [Finset.filter_singleton, h1, h2]
  · by_cases h2 : x < b ∧ f b < f x
    · simp [Finset.filter_singleton, h1, h2]
    · simp [Finset.filter_singleton, h1, h2]

/-- Two-element inversion-parity characterization of `LiesBetween`: for `b ≠ a` and
`b ≠ sigmaPerm n a`, `LiesBetween α a b` holds if and only if `{a, b}` and `{sigmaPerm n a, b}`
have different inversion counts modulo `2`. -/
theorem liesBetween_iff_inversions_ne {n : ℕ} (α : Equiv.Perm (Fin n)) {a b : Fin n}
    (hba : b ≠ a) (hba' : b ≠ sigmaPerm n a) :
    LiesBetween α a b ↔
      (({a, b} : Finset (Fin n)).inversions α).card % 2 ≠
        (({sigmaPerm n a, b} : Finset (Fin n)).inversions α).card % 2 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos a).ne'
  rw [card_inversions_pair_eq_ite α hba.symm, card_inversions_pair_eq_ite α hba'.symm,
    liesBetween_def]
  have ha'_val : (sigmaPerm n a : ℕ) = ((a : ℕ) + 1) % n := val_sigmaPerm hn a
  have ha'_lt_iff : a < sigmaPerm n a ↔ (a : ℕ) + 1 < n := lt_sigmaPerm_iff a
  generalize sigmaPerm n a = a' at hba' ha'_val ha'_lt_iff ⊢
  have hne_aa' : a ≠ a' := by
    intro heq
    have hval := congrArg Fin.val heq
    rw [ha'_val] at hval
    by_cases hlt : (a : ℕ) + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hval; omega
    · have h1 : (a : ℕ) + 1 = n := by omega
      rw [h1, Nat.mod_self] at hval
      exact hba (Fin.ext (by omega))
  have hα_ba : α b ≠ α a := fun h => hba (α.injective h)
  have hα_ba' : α b ≠ α a' := fun h => hba' (α.injective h)
  have hα_aa' : α a ≠ α a' := fun h => hne_aa' (α.injective h)
  rcases lt_or_gt_of_ne hne_aa' with hlt | hgt
  · have ha'_eq : (a' : ℕ) = (a : ℕ) + 1 := by
      rw [ha'_val, Nat.mod_eq_of_lt (ha'_lt_iff.mp hlt)]
    have hnotgt : ¬(a' < a) := not_lt.mpr hlt.le
    have hcase : b < a ∨ a' < b := by
      rw [Fin.lt_def, Fin.lt_def]
      have := Fin.val_ne_of_ne hba; have := Fin.val_ne_of_ne hba'; omega
    rcases hcase with hba_lt | ha'b_lt
    · have hba'_lt : b < a' := hba_lt.trans hlt
      rcases lt_or_gt_of_ne hα_aa' with hα | hα <;>
        rcases lt_or_gt_of_ne hα_ba with h1 | h1 <;>
        rcases lt_or_gt_of_ne hα_ba' with h2 | h2 <;>
        first
        | exact absurd (hα.trans (h2.trans h1)) (lt_irrefl _)
        | exact absurd (hα.trans (h1.trans h2)) (lt_irrefl _)
        | simp [hba, hba', hlt, hnotgt, hba_lt, hba'_lt, not_lt.mpr hba_lt.le,
            not_lt.mpr hba'_lt.le, hα.le, h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le]
    · have hab_lt : a < b := hlt.trans ha'b_lt
      rcases lt_or_gt_of_ne hα_aa' with hα | hα <;>
        rcases lt_or_gt_of_ne hα_ba with h1 | h1 <;>
        rcases lt_or_gt_of_ne hα_ba' with h2 | h2 <;>
        first
        | exact absurd (hα.trans (h2.trans h1)) (lt_irrefl _)
        | exact absurd (hα.trans (h1.trans h2)) (lt_irrefl _)
        | simp [hba, hba', hlt, hnotgt, hab_lt, ha'b_lt, not_lt.mpr hab_lt.le,
            not_lt.mpr ha'b_lt.le, hα.le, h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le]
  · have hnotlt : ¬(a < a') := not_lt.mpr hgt.le
    have ha_last : (a : ℕ) + 1 = n := by
      have : ¬((a : ℕ) + 1 < n) := fun h => hnotlt (ha'_lt_iff.mpr h)
      omega
    have ha'_zero : (a' : ℕ) = 0 := by rw [ha'_val, ha_last, Nat.mod_self]
    have hba_lt : b < a := by
      rw [Fin.lt_def]; have := b.isLt; have := Fin.val_ne_of_ne hba; omega
    have ha'b_lt : a' < b := by
      rw [Fin.lt_def]; have := Fin.val_ne_of_ne hba'; omega
    rcases lt_or_gt_of_ne hα_aa' with hα | hα <;>
      rcases lt_or_gt_of_ne hα_ba with h1 | h1 <;>
      rcases lt_or_gt_of_ne hα_ba' with h2 | h2 <;>
      first
      | exact absurd (hα.trans (h2.trans h1)) (lt_irrefl _)
      | exact absurd (hα.trans (h1.trans h2)) (lt_irrefl _)
      | simp [hba, hba', hgt, hnotlt, hba_lt, ha'b_lt, not_lt.mpr hba_lt.le,
          not_lt.mpr ha'b_lt.le, hα.le, h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le]

/-- Additive modulo-`2` form of `liesBetween_iff_inversions_ne`. -/
theorem liesBetween_iff_inversions_add_one {n : ℕ} (α : Equiv.Perm (Fin n)) {a b : Fin n}
    (hba : b ≠ a) (hba' : b ≠ sigmaPerm n a) :
    LiesBetween α a b ↔
      (({a, b} : Finset (Fin n)).inversions α).card % 2 =
        ((({sigmaPerm n a, b} : Finset (Fin n)).inversions α).card + 1) % 2 := by
  rw [liesBetween_iff_inversions_ne α hba hba']; omega

/-! ### Inversion-parity comparison across adjacent inserts -/

private theorem card_inversions_insert_eq_sum {n : ℕ} (f : Fin n → Fin n)
    {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) :
    ((insert x S).inversions f).card =
      (S.inversions f).card + ∑ b ∈ S, (({x, b} : Finset (Fin n)).inversions f).card := by
  rw [Finset.card_inversions_insert f hx, add_assoc]
  congr 1
  have hsum : ∑ b ∈ S, (({x, b} : Finset (Fin n)).inversions f).card =
      ∑ b ∈ S, (if (b < x ∧ f x < f b) ∨ (x < b ∧ f b < f x) then 1 else 0) :=
    Finset.sum_congr rfl fun b hb =>
      card_inversions_pair_eq_ite f (fun h => hx (h ▸ hb))
  rw [hsum, Finset.sum_boole, Nat.cast_id]
  have hdisj : Disjoint (S.filter fun b => b < x ∧ f x < f b)
      (S.filter fun b => x < b ∧ f b < f x) := by
    rw [Finset.disjoint_filter]
    exact fun b _ h1 h2 => absurd (h1.1.trans h2.1) (lt_irrefl _)
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_or]

/-- Inserting `a` versus `sigmaPerm n a` into a subset `S` disjoint from `{a, sigmaPerm n a}`
changes the inversion count modulo `2` by the number of elements of `S` lying between `a` and
`sigmaPerm n a`. -/
theorem card_inversions_insert_mod_two {n : ℕ} (α : Equiv.Perm (Fin n)) (a : Fin n)
    {S : Finset (Fin n)} (ha : a ∉ S) (ha' : sigmaPerm n a ∉ S) :
    ((insert a S).inversions α).card % 2 =
      (((insert (sigmaPerm n a) S).inversions α).card +
        (S.filter (LiesBetween α a)).card) % 2 := by
  rw [card_inversions_insert_eq_sum α ha, card_inversions_insert_eq_sum α ha']
  suffices hsum : ∀ T : Finset (Fin n), a ∉ T → sigmaPerm n a ∉ T →
      (∑ b ∈ T, (({a, b} : Finset (Fin n)).inversions α).card) % 2 =
        ((∑ b ∈ T, (({sigmaPerm n a, b} : Finset (Fin n)).inversions α).card) +
          (T.filter (LiesBetween α a)).card) % 2 by
    have h := hsum S ha ha'; omega
  intro T
  induction T using Finset.cons_induction with
  | empty => intro _ _; simp
  | cons b T hbT ih =>
    intro haT ha'T
    have hba : b ≠ a := fun h => haT (h ▸ Finset.mem_cons_self b T)
    have hba' : b ≠ sigmaPerm n a := fun h => ha'T (h ▸ Finset.mem_cons_self b T)
    have hih := ih (fun h => haT (Finset.mem_cons_of_mem h))
      (fun h => ha'T (Finset.mem_cons_of_mem h))
    rw [Finset.sum_cons, Finset.sum_cons, Finset.filter_cons]
    by_cases hb : LiesBetween α a b
    · have hpair := (liesBetween_iff_inversions_add_one α hba hba').mp hb
      simp only [hb, ↓reduceIte, Finset.card_cons]; omega
    · have hpair : (({a, b} : Finset (Fin n)).inversions α).card % 2 =
          (({sigmaPerm n a, b} : Finset (Fin n)).inversions α).card % 2 := by
        have hne := (liesBetween_iff_inversions_ne α hba hba').not.mp hb
        exact not_ne_iff.mp hne
      simp only [hb, ↓reduceIte]; omega

/-- Deleting `a` versus `sigmaPerm n a` from `Finset.univ` changes the inversion count modulo `2`
by the number of elements satisfying `LiesBetween α a`. -/
theorem card_inversions_erase_sigmaPerm_mod_two {n : ℕ} (hn : 2 ≤ n)
    (α : Equiv.Perm (Fin n)) (a : Fin n) :
    ((Finset.univ.erase a).inversions α).card % 2 =
      (((Finset.univ.erase (sigmaPerm n a)).inversions α).card +
        (Finset.univ.filter (LiesBetween α a)).card) % 2 := by
  let S : Finset (Fin n) := (Finset.univ.erase a).erase (sigmaPerm n a)
  have hne : a ≠ sigmaPerm n a := ne_sigmaPerm hn a
  have ha : a ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have ha' : sigmaPerm n a ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
  have hins_a : insert a S = Finset.univ.erase (sigmaPerm n a) := by
    ext x; simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hx => hx.elim (fun h => h ▸ hne) And.left,
      fun hx => (eq_or_ne x a).imp id (fun hxa => ⟨hx, hxa⟩)⟩
  have hins_a' : insert (sigmaPerm n a) S = Finset.univ.erase a := by
    ext x; simp only [S, Finset.mem_insert, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hx => hx.elim (fun h => h ▸ hne.symm) And.right,
      fun hx => (eq_or_ne x (sigmaPerm n a)).imp id (fun hxa' => ⟨hxa', hx⟩)⟩
  have hmod := card_inversions_insert_mod_two α a ha ha'
  rw [hins_a, hins_a', filter_liesBetween_erase_erase] at hmod
  omega

/-! ### Dihedral group adjacency characterization and containment -/

private theorem rhoPerm_mul_sigmaPerm (n : ℕ) :
    rhoPerm n * sigmaPerm n = (sigmaPerm n)⁻¹ * rhoPerm n := by
  have h := congrArg (· * rhoPerm n) (rhoPerm_mul_sigmaPerm_mul_rhoPerm n)
  simpa only [mul_assoc, rhoPerm_mul_self, mul_one] using h

private theorem rhoPerm_mul_sigmaPerm_inv (n : ℕ) :
    rhoPerm n * (sigmaPerm n)⁻¹ = sigmaPerm n * rhoPerm n := by
  have h := congrArg (fun g => rhoPerm n * g * rhoPerm n) (rhoPerm_mul_sigmaPerm n)
  simpa only [mul_assoc, rhoPerm_mul_self, mul_one, ← mul_assoc (rhoPerm n) (rhoPerm n),
    one_mul] using h.symm

private theorem mem_cyclicShiftGroup_of_adjacent_pos {n : ℕ} (hn : 3 ≤ n)
    {α : Equiv.Perm (Fin n)}
    (hadj : ∀ a : Fin n, α (sigmaPerm n a) = sigmaPerm n (α a) ∨
      α (sigmaPerm n a) = (sigmaPerm n)⁻¹ (α a))
    (h0 : α (sigmaPerm n ⟨0, by omega⟩) = sigmaPerm n (α ⟨0, by omega⟩)) :
    α ∈ cyclicShiftGroup n := by
  let z : Fin n := ⟨0, by omega⟩
  have hpow : ∀ k : ℕ, α ((sigmaPerm n ^ k) z) = (sigmaPerm n ^ k) (α z) ∧
      α ((sigmaPerm n ^ (k + 1)) z) = (sigmaPerm n ^ (k + 1)) (α z) := by
    intro k
    induction k with
    | zero => exact ⟨by simp, by simpa using h0⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rcases hadj ((sigmaPerm n ^ (k + 1)) z) with hstep | hstep
      · rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih.2, ← Equiv.Perm.mul_apply, ← pow_succ']
      · exfalso
        have hstep' : α ((sigmaPerm n ^ (k + 2)) z) = α ((sigmaPerm n ^ k) z) := by
          calc α ((sigmaPerm n ^ (k + 2)) z)
              = α (sigmaPerm n ((sigmaPerm n ^ (k + 1)) z)) := by
                rw [pow_succ', Equiv.Perm.mul_apply]
            _ = (sigmaPerm n)⁻¹ (α ((sigmaPerm n ^ (k + 1)) z)) := hstep
            _ = (sigmaPerm n)⁻¹ (sigmaPerm n ((sigmaPerm n ^ k) (α z))) := by
                rw [ih.2, pow_succ', Equiv.Perm.mul_apply]
            _ = (sigmaPerm n ^ k) (α z) := by
                rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
            _ = α ((sigmaPerm n ^ k) z) := ih.1.symm
        have hinj : (sigmaPerm n ^ (k + 2)) z = (sigmaPerm n ^ k) z := α.injective hstep'
        have h2 : (sigmaPerm n ^ 2) z = z := by
          apply (sigmaPerm n ^ k).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, hinj]
        have hval := congrArg Fin.val h2
        rw [val_sigmaPerm_pow (by omega)] at hval
        simp only [z, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 2 < n)] at hval
        omega
  have hshift : ∀ x : Fin n, (sigmaPerm n ^ (x : ℕ)) z = x := fun x => by
    apply Fin.ext
    rw [val_sigmaPerm_pow (by omega)]
    simp [z, Nat.mod_eq_of_lt x.isLt]
  rw [mem_cyclicShiftGroup_iff]
  refine ⟨((α z : ℕ) : ℤ), Equiv.ext fun x => ?_⟩
  rw [zpow_natCast]
  calc (sigmaPerm n ^ (α z : ℕ)) x
      = (sigmaPerm n ^ (α z : ℕ)) ((sigmaPerm n ^ (x : ℕ)) z) := by rw [hshift x]
    _ = (sigmaPerm n ^ (x : ℕ)) ((sigmaPerm n ^ (α z : ℕ)) z) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
    _ = (sigmaPerm n ^ (x : ℕ)) (α z) := by rw [hshift (α z)]
    _ = α ((sigmaPerm n ^ (x : ℕ)) z) := (hpow (x : ℕ)).1.symm
    _ = α x := by rw [hshift x]

/-- A permutation `α : Equiv.Perm (Fin n)` belongs to `dihedralPermGroup n` if and only if it maps
cyclic neighbors `a` and `sigmaPerm n a` to cyclic neighbors. -/
theorem mem_dihedralPermGroup_iff_forall_adjacent {n : ℕ} {α : Equiv.Perm (Fin n)} :
    α ∈ dihedralPermGroup n ↔
      ∀ a : Fin n, α (sigmaPerm n a) = sigmaPerm n (α a) ∨
        α (sigmaPerm n a) = (sigmaPerm n)⁻¹ (α a) := by
  constructor
  · intro hα a
    rw [mem_dihedralPermGroup_iff] at hα
    rcases hα with hrot | hrefl
    · obtain ⟨k, rfl⟩ := mem_cyclicShiftGroup_iff.mp hrot
      left
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, Commute.zpow_left rfl k]
    · obtain ⟨k, hk⟩ := mem_cyclicShiftGroup_iff.mp hrefl
      have hαeq : α = sigmaPerm n ^ k * rhoPerm n := by
        simpa only [mul_assoc, rhoPerm_mul_self, mul_one] using congrArg (· * rhoPerm n) hk.symm
      right
      rw [hαeq, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_assoc (sigmaPerm n ^ k),
        rhoPerm_mul_sigmaPerm, ← mul_assoc, ← mul_assoc]
      have hcomm : sigmaPerm n ^ k * (sigmaPerm n)⁻¹ = (sigmaPerm n)⁻¹ * sigmaPerm n ^ k :=
        (Commute.inv_right rfl).zpow_left k
      rw [hcomm]
  · intro hadj
    by_cases hn3 : 3 ≤ n
    · let z : Fin n := ⟨0, by omega⟩
      rcases hadj z with h0 | h0
      · exact cyclicShiftGroup_le_dihedralPermGroup n
          (mem_cyclicShiftGroup_of_adjacent_pos hn3 hadj h0)
      · have hβadj : ∀ a : Fin n,
            (rhoPerm n * α) (sigmaPerm n a) = sigmaPerm n ((rhoPerm n * α) a) ∨
            (rhoPerm n * α) (sigmaPerm n a) = (sigmaPerm n)⁻¹ ((rhoPerm n * α) a) := by
          intro a
          rcases hadj a with h | h
          · right
            simp only [Equiv.Perm.mul_apply, h]
            rw [← Equiv.Perm.mul_apply, rhoPerm_mul_sigmaPerm, Equiv.Perm.mul_apply]
          · left
            simp only [Equiv.Perm.mul_apply, h]
            rw [← Equiv.Perm.mul_apply, rhoPerm_mul_sigmaPerm_inv, Equiv.Perm.mul_apply]
        have hβ0 : (rhoPerm n * α) (sigmaPerm n z) = sigmaPerm n ((rhoPerm n * α) z) := by
          simp only [Equiv.Perm.mul_apply, h0]
          rw [← Equiv.Perm.mul_apply, rhoPerm_mul_sigmaPerm_inv, Equiv.Perm.mul_apply]
        have hβmem : rhoPerm n * α ∈ dihedralPermGroup n :=
          cyclicShiftGroup_le_dihedralPermGroup n
            (mem_cyclicShiftGroup_of_adjacent_pos hn3 hβadj hβ0)
        have hαeq : α = rhoPerm n * (rhoPerm n * α) := by
          rw [← mul_assoc, rhoPerm_mul_self, one_mul]
        exact hαeq ▸ mul_mem (rhoPerm_mem_dihedralPermGroup n) hβmem
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
      · exact Subsingleton.elim α 1 ▸ Subgroup.one_mem _
      · exact Subsingleton.elim α 1 ▸ Subgroup.one_mem _
      · have h0val : (α 0 : ℕ) = 0 ∨ (α 0 : ℕ) = 1 := by have := (α 0).isLt; omega
        have h1val : (α 1 : ℕ) = 0 ∨ (α 1 : ℕ) = 1 := by have := (α 1).isLt; omega
        have hne01 : α 0 ≠ α 1 := fun h => absurd (α.injective h) (by decide)
        rcases h0val with h0 | h0
        · have h1 : (α 1 : ℕ) = 1 := by
            rcases h1val with h1 | h1
            · exact absurd (Fin.ext (h0.trans h1.symm)) hne01
            · exact h1
          have heq : α = 1 := Equiv.ext fun x => by
            apply Fin.ext; fin_cases x <;> simp [h0, h1]
          exact heq ▸ Subgroup.one_mem _
        · have h1 : (α 1 : ℕ) = 0 := by
            rcases h1val with h1 | h1
            · exact h1
            · exact absurd (Fin.ext (h0.trans h1.symm)) hne01
          have heq : α = sigmaPerm 2 := Equiv.ext fun x => by
            apply Fin.ext
            rw [val_sigmaPerm (by decide)]
            fin_cases x <;> simp [h0, h1]
          exact heq ▸ sigmaPerm_mem_dihedralPermGroup 2

private theorem exists_liesBetween_and_not_of_not_adjacent {n : ℕ} (hn : 3 ≤ n)
    (α : Equiv.Perm (Fin n)) (a : Fin n)
    (h1 : α (sigmaPerm n a) ≠ sigmaPerm n (α a))
    (h2 : α (sigmaPerm n a) ≠ (sigmaPerm n)⁻¹ (α a)) :
    (∃ b ∈ (Finset.univ.erase a).erase (sigmaPerm n a), LiesBetween α a b) ∧
    (∃ c ∈ (Finset.univ.erase a).erase (sigmaPerm n a), ¬ LiesBetween α a c) := by
  set a' := sigmaPerm n a
  have hne : a ≠ a' := ne_sigmaPerm (by omega) a
  have hαne : α a ≠ α a' := fun h => hne (α.injective h)
  let u : Fin n := min (α a) (α a')
  let v : Fin n := max (α a) (α a')
  have huv : (u : ℕ) < (v : ℕ) := by
    rcases lt_or_gt_of_ne hαne with h | h
    · simp [u, v, min_eq_left h.le, max_eq_right h.le, Fin.lt_def.mp h]
    · simp [u, v, min_eq_right h.le, max_eq_left h.le, Fin.lt_def.mp h]
  have hgap : (u : ℕ) + 1 < (v : ℕ) := by
    by_contra hle
    have hsucc : (v : ℕ) = (u : ℕ) + 1 := by omega
    rcases lt_or_gt_of_ne hαne with h | h
    · have hu : (u : ℕ) = (α a : ℕ) := by simp [u, min_eq_left h.le]
      have hv : (v : ℕ) = (α a' : ℕ) := by simp [v, max_eq_right h.le]
      have hlt : (α a : ℕ) + 1 < n := by have := (α a').isLt; omega
      apply h1; apply Fin.ext; rw [val_sigmaPerm (by omega), Nat.mod_eq_of_lt hlt]; omega
    · have hu : (u : ℕ) = (α a' : ℕ) := by simp [u, min_eq_right h.le]
      have hv : (v : ℕ) = (α a : ℕ) := by simp [v, max_eq_left h.le]
      have hlt : (α a' : ℕ) + 1 < n := by have := (α a).isLt; omega
      have hsig : sigmaPerm n (α a') = α a := by
        apply Fin.ext; rw [val_sigmaPerm (by omega), Nat.mod_eq_of_lt hlt]; omega
      exact h2 (by rw [← hsig]; exact (Equiv.symm_apply_apply (sigmaPerm n) (α a')).symm)
  have hout : 0 < (u : ℕ) ∨ (v : ℕ) + 1 < n := by
    by_contra hnot
    push Not at hnot
    have hu0 : (u : ℕ) = 0 := by omega
    have hvn : (v : ℕ) + 1 = n := by have := v.isLt; omega
    rcases lt_or_gt_of_ne hαne with h | h
    · have hu : (α a : ℕ) = 0 := by
        have : (u : ℕ) = (α a : ℕ) := by simp [u, min_eq_left h.le]
        omega
      have hv : (α a' : ℕ) + 1 = n := by
        have : (v : ℕ) = (α a' : ℕ) := by simp [v, max_eq_right h.le]
        omega
      have hsig : sigmaPerm n (α a') = α a := by
        apply Fin.ext; rw [val_sigmaPerm (by omega), hv, Nat.mod_self, hu]
      exact h2 (by rw [← hsig]; exact (Equiv.symm_apply_apply (sigmaPerm n) (α a')).symm)
    · have hu : (α a' : ℕ) = 0 := by
        have : (u : ℕ) = (α a' : ℕ) := by simp [u, min_eq_right h.le]
        omega
      have hv : (α a : ℕ) + 1 = n := by
        have : (v : ℕ) = (α a : ℕ) := by simp [v, max_eq_left h.le]
        omega
      apply h1; apply Fin.ext; rw [val_sigmaPerm (by omega), hv, Nat.mod_self, hu]
  let y_in : Fin n := ⟨(u : ℕ) + 1, by have := v.isLt; omega⟩
  have hy_in : u < y_in ∧ y_in < v :=
    ⟨Fin.lt_def.mpr (by dsimp [y_in]; omega), Fin.lt_def.mpr hgap⟩
  have hx_in_mem : α.symm y_in ∈ (Finset.univ.erase a).erase a' := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have heq : y_in = α a' := by simpa [Equiv.apply_symm_apply] using congrArg α h
      have h1' := hy_in.1; have h2' := hy_in.2; rw [heq] at h1' h2'
      rcases le_total (α a) (α a') with hle | hle
      · simp [v, max_eq_right hle] at h2'
      · simp [u, min_eq_right hle] at h1'
    · have heq : y_in = α a := by simpa [Equiv.apply_symm_apply] using congrArg α h
      have h1' := hy_in.1; have h2' := hy_in.2; rw [heq] at h1' h2'
      rcases le_total (α a) (α a') with hle | hle
      · simp [u, min_eq_left hle] at h1'
      · simp [v, max_eq_left hle] at h2'
  obtain ⟨y_out, hy_out_ne_u, hy_out_ne_v, hy_out_not⟩ :
      ∃ y : Fin n, y ≠ α a ∧ y ≠ α a' ∧ ¬(u < y ∧ y < v) := by
    rcases hout with hu_pos | hv_lt
    · refine ⟨⟨0, by omega⟩, ?_, ?_, ?_⟩
      · intro h; have : (u : ℕ) ≤ (α a : ℕ) := Fin.le_def.mp (min_le_left _ _)
        have := congrArg Fin.val h; dsimp at this; omega
      · intro h; have : (u : ℕ) ≤ (α a' : ℕ) := Fin.le_def.mp (min_le_right _ _)
        have := congrArg Fin.val h; dsimp at this; omega
      · rintro ⟨hlt, -⟩; rw [Fin.lt_def] at hlt; dsimp at hlt; omega
    · refine ⟨⟨n - 1, by omega⟩, ?_, ?_, ?_⟩
      · intro h; have : (α a : ℕ) ≤ (v : ℕ) := Fin.le_def.mp (le_max_left _ _)
        have := congrArg Fin.val h; dsimp at this; omega
      · intro h; have : (α a' : ℕ) ≤ (v : ℕ) := Fin.le_def.mp (le_max_right _ _)
        have := congrArg Fin.val h; dsimp at this; omega
      · rintro ⟨-, hlt⟩; rw [Fin.lt_def] at hlt; dsimp at hlt; omega
  have hx_out_mem : α.symm y_out ∈ (Finset.univ.erase a).erase a' := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hy_out_ne_v (by simpa using congrArg α h),
      fun h => hy_out_ne_u (by simpa using congrArg α h)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨⟨α.symm y_in, hx_in_mem, ?_⟩, ⟨α.symm y_out, hx_out_mem, ?_⟩⟩
    · rw [liesBetween_iff_of_lt α hlt, Equiv.apply_symm_apply]; exact hy_in
    · rw [liesBetween_iff_of_lt α hlt, Equiv.apply_symm_apply]; exact hy_out_not
  · refine ⟨⟨α.symm y_out, hx_out_mem, ?_⟩, ⟨α.symm y_in, hx_in_mem, ?_⟩⟩
    · rw [liesBetween_def, Equiv.apply_symm_apply]
      have hx := Finset.mem_erase.mp hx_out_mem
      have hx' := Finset.mem_erase.mp hx.2
      exact ⟨hx'.1, hx.1, Or.inr ⟨hgt, hy_out_not⟩⟩
    · rw [liesBetween_def, Equiv.apply_symm_apply]
      rintro ⟨-, -, ⟨h1', -⟩ | ⟨-, h2'⟩⟩
      · exact absurd (h1'.trans hgt) (lt_irrefl _)
      · exact h2' hy_in

/-- For every `2 ≤ t ≤ n - 2`, the subset-parity group `gammaGroup n t` is contained in the
dihedral group `dihedralPermGroup n`. -/
theorem gammaGroup_le_dihedralPermGroup {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2) :
    gammaGroup n t ≤ dihedralPermGroup n := by
  intro α hα
  by_contra hnotD
  have hn : 4 ≤ n := by omega
  rw [mem_dihedralPermGroup_iff_forall_adjacent] at hnotD
  push Not at hnotD
  obtain ⟨a, h1, h2⟩ := hnotD
  set a' := sigmaPerm n a
  have hne : a ≠ a' := ne_sigmaPerm (by omega) a
  let U : Finset (Fin n) := (Finset.univ.erase a).erase a'
  let B : Finset (Fin n) := U.filter (LiesBetween α a)
  let C : Finset (Fin n) := U.filter (fun x => ¬ LiesBetween α a x)
  have hUcard : U.card = n - 2 := by
    have ha'_mem : a' ∈ Finset.univ.erase a :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem ha'_mem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hpq : B.card + C.card = n - 2 := by
    rw [← hUcard]; exact card_filter_add_card_filter_not U (LiesBetween α a)
  obtain ⟨⟨b₀, hb₀U, hb₀⟩, ⟨c₀, hc₀U, hc₀⟩⟩ :=
    exists_liesBetween_and_not_of_not_adjacent (by omega) α a h1 h2
  have hp1 : 1 ≤ B.card := Finset.card_pos.mpr ⟨b₀, Finset.mem_filter.mpr ⟨hb₀U, hb₀⟩⟩
  have hq1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr ⟨hc₀U, hc₀⟩⟩
  obtain ⟨r, s, hr_odd, hr_le, hs_le, hrs⟩ :
      ∃ r s : ℕ, Odd r ∧ r ≤ B.card ∧ s ≤ C.card ∧ r + s = t - 1 := by
    by_cases hq : t - 1 ≤ C.card
    · exact ⟨1, t - 2, odd_one, hp1, by omega, by omega⟩
    · let r₀ := t - 1 - C.card
      by_cases hodd : Odd r₀
      · exact ⟨r₀, C.card, hodd, by omega, le_rfl, by omega⟩
      · have hodd' : Odd (r₀ + 1) := by
          rw [Nat.not_odd_iff_even] at hodd
          exact hodd.add_odd odd_one
        exact ⟨r₀ + 1, C.card - 1, hodd', by omega, by omega, by omega⟩
  obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq hr_le
  obtain ⟨C₀, hC₀sub, hC₀card⟩ := Finset.exists_subset_card_eq hs_le
  let S : Finset (Fin n) := B₀ ∪ C₀
  have hdisj : Disjoint B₀ C₀ :=
    (Finset.disjoint_filter.mpr fun _ _ h h' => h' h).mono hB₀sub hC₀sub
  have hScard : S.card = t - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hB₀card, hC₀card, hrs]
  have hSsubU : S ⊆ U := Finset.union_subset (hB₀sub.trans (Finset.filter_subset _ _))
    (hC₀sub.trans (Finset.filter_subset _ _))
  have haS : a ∉ S := fun h =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp (hSsubU h)).2).1 rfl
  have ha'S : a' ∉ S := fun h => (Finset.mem_erase.mp (hSsubU h)).1 rfl
  have hSfilter : S.filter (LiesBetween α a) = B₀ := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hx, hbet⟩ => hx.elim id (fun hxC =>
      absurd hbet (Finset.mem_filter.mp (hC₀sub hxC)).2),
      fun hxB => ⟨Or.inl hxB, (Finset.mem_filter.mp (hB₀sub hxB)).2⟩⟩
  have hev1 : Even ((insert a S).inversions α).card :=
    (mem_gammaGroup_iff.mp hα) (insert a S)
      (by rw [Finset.card_insert_of_notMem haS, hScard]; omega)
  have hev2 : Even ((insert (sigmaPerm n a) S).inversions α).card :=
    (mem_gammaGroup_iff.mp hα) (insert (sigmaPerm n a) S)
      (by rw [Finset.card_insert_of_notMem ha'S, hScard]; omega)
  have hmod := card_inversions_insert_mod_two α a haS ha'S
  rw [hSfilter, hB₀card] at hmod
  rw [Nat.even_iff] at hev1 hev2
  rw [Nat.odd_iff] at hr_odd
  omega

/-! ### Inversion counts for powers of `sigmaPerm` and for `rhoPerm` -/

/-- Exact inversion count of `sigmaPerm n ^ k` (`k < n`) on any subset `S : Finset (Fin n)`:
it equals the product of the sizes of `S ∩ [0, n - k)` and `S ∩ [n - k, n)`. -/
theorem card_inversions_sigmaPerm_pow {n k : ℕ} (hk : k < n) (S : Finset (Fin n)) :
    (S.inversions (sigmaPerm n ^ k)).card =
      (S.filter fun x : Fin n => (x : ℕ) < n - k).card *
      (S.filter fun x : Fin n => n - k ≤ (x : ℕ)).card := by
  have hn : 0 < n := by omega
  let A : Finset (Fin n) := S.filter fun x : Fin n => (x : ℕ) < n - k
  let B : Finset (Fin n) := S.filter fun x : Fin n => n - k ≤ (x : ℕ)
  have heq : S.inversions (sigmaPerm n ^ k) = A ×ˢ B := by
    ext ⟨x, y⟩
    simp only [Finset.mem_inversions, Finset.mem_product, Finset.mem_filter, A, B]
    have hx_val : ((sigmaPerm n ^ k) x : ℕ) = ((x : ℕ) + k) % n := val_sigmaPerm_pow hn k x
    have hy_val : ((sigmaPerm n ^ k) y : ℕ) = ((y : ℕ) + k) % n := val_sigmaPerm_pow hn k y
    have hxlt_n : (x : ℕ) < n := x.isLt
    have hylt_n : (y : ℕ) < n := y.isLt
    constructor
    · rintro ⟨hxS, hyS, hxy, hinv⟩
      rw [Fin.lt_def] at hxy hinv
      rw [hx_val, hy_val] at hinv
      have hxlt : (x : ℕ) < n - k := by
        by_contra hxge
        have h1 : ((x : ℕ) + k) % n = (x : ℕ) + k - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : ((y : ℕ) + k) % n = (y : ℕ) + k - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      have hyge : n - k ≤ (y : ℕ) := by
        by_contra hylt
        have h1 : ((x : ℕ) + k) % n = (x : ℕ) + k := Nat.mod_eq_of_lt (by omega)
        have h2 : ((y : ℕ) + k) % n = (y : ℕ) + k := Nat.mod_eq_of_lt (by omega)
        omega
      exact ⟨⟨hxS, hxlt⟩, ⟨hyS, hyge⟩⟩
    · rintro ⟨⟨hxS, hxlt⟩, ⟨hyS, hyge⟩⟩
      refine ⟨hxS, hyS, Fin.lt_def.mpr (by omega), ?_⟩
      rw [Fin.lt_def, hx_val, hy_val]
      have h1 : ((x : ℕ) + k) % n = (x : ℕ) + k := Nat.mod_eq_of_lt (by omega)
      have h2 : ((y : ℕ) + k) % n = (y : ℕ) + k - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  rw [heq, Finset.card_product]

private theorem card_univ_filter_lt_and_ge {n k : ℕ} (hk : k < n) :
    (Finset.univ.filter fun x : Fin n => (x : ℕ) < n - k).card = n - k ∧
    (Finset.univ.filter fun x : Fin n => n - k ≤ (x : ℕ)).card = k := by
  have hlt : (Finset.univ.filter fun x : Fin n => (x : ℕ) < n - k).card = n - k := by
    have hbij : (Finset.univ.filter fun x : Fin n => (x : ℕ) < n - k).card =
        (Finset.range (n - k)).card := by
      refine Finset.card_bij (fun x _ => (x : ℕ)) (fun x hx => ?_)
        (fun x₁ _ x₂ _ h => Fin.ext h) (fun m hm => ?_)
      · exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · have hmlt : m < n - k := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  have hsum : (Finset.univ.filter fun x : Fin n => (x : ℕ) < n - k).card +
      (Finset.univ.filter fun x : Fin n => ¬((x : ℕ) < n - k)).card = n := by
    rw [card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hge_eq : (Finset.univ.filter fun x : Fin n => n - k ≤ (x : ℕ)) =
      (Finset.univ.filter fun x : Fin n => ¬((x : ℕ) < n - k)) := by
    ext x; simp [not_lt]
  rw [hge_eq]
  exact ⟨hlt, by omega⟩

private theorem exists_subset_inversions_sigmaPerm_pow {n k a b : ℕ} (hk : k < n)
    (ha : a ≤ n - k) (hb : b ≤ k) :
    ∃ S : Finset (Fin n), S.card = a + b ∧ (S.inversions (sigmaPerm n ^ k)).card = a * b := by
  obtain ⟨hAcard, hBcard⟩ := card_univ_filter_lt_and_ge hk
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq (hAcard.symm ▸ ha)
  obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq (hBcard.symm ▸ hb)
  have hdisj : Disjoint A₀ B₀ := by
    refine (Finset.disjoint_filter.mpr fun x _ h1 h2 => ?_).mono hA₀sub hB₀sub
    omega
  refine ⟨A₀ ∪ B₀, by rw [Finset.card_union_of_disjoint hdisj, hA₀card, hB₀card], ?_⟩
  rw [card_inversions_sigmaPerm_pow hk]
  have hAf : (A₀ ∪ B₀).filter (fun x : Fin n => (x : ℕ) < n - k) = A₀ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hx, hlt⟩ => hx.elim id (fun hxB => by
      have := (Finset.mem_filter.mp (hB₀sub hxB)).2; omega),
      fun hxA => ⟨Or.inl hxA, (Finset.mem_filter.mp (hA₀sub hxA)).2⟩⟩
  have hBf : (A₀ ∪ B₀).filter (fun x : Fin n => n - k ≤ (x : ℕ)) = B₀ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    refine ⟨fun ⟨hx, hge⟩ => hx.elim (fun hxA => by
      have := (Finset.mem_filter.mp (hA₀sub hxA)).2; omega) id,
      fun hxB => ⟨Or.inr hxB, (Finset.mem_filter.mp (hB₀sub hxB)).2⟩⟩
  rw [hAf, hBf, hA₀card, hB₀card]

/-- For every `2 ≤ t ≤ n`, the cyclic shift `sigmaPerm n` belongs to `gammaGroup n t` if and only
if `t` is odd. -/
theorem sigmaPerm_mem_gammaGroup_iff {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n) :
    sigmaPerm n ∈ gammaGroup n t ↔ Odd t := by
  have h1lt : 1 < n := by omega
  constructor
  · intro hmem
    by_contra hnotodd
    rw [Nat.not_odd_iff_even] at hnotodd
    obtain ⟨S, hScard, hSinv⟩ :=
      exists_subset_inversions_sigmaPerm_pow h1lt (a := t - 1) (b := 1) (by omega) le_rfl
    have hev := (mem_gammaGroup_iff.mp hmem) S (by omega)
    rw [pow_one] at hSinv
    rw [hSinv, mul_one, Nat.even_iff] at hev
    rw [Nat.even_iff] at hnotodd
    omega
  · intro hodd
    rw [mem_gammaGroup_iff]
    intro S hScard
    have hinv := card_inversions_sigmaPerm_pow h1lt S
    rw [pow_one] at hinv
    have hsum : (S.filter fun x : Fin n => (x : ℕ) < n - 1).card +
        (S.filter fun x : Fin n => n - 1 ≤ (x : ℕ)).card = t := by
      have hge : (S.filter fun x : Fin n => n - 1 ≤ (x : ℕ)) =
          (S.filter fun x : Fin n => ¬((x : ℕ) < n - 1)) := by ext x; simp [not_lt]
      rw [hge, card_filter_add_card_filter_not, hScard]
    rw [hinv, Nat.even_mul]
    rw [Nat.odd_iff] at hodd
    by_cases he : Even (S.filter fun x : Fin n => (x : ℕ) < n - 1).card
    · exact Or.inl he
    · right; rw [Nat.even_iff] at he ⊢; omega

/-- Specialization of `sigmaPerm_mem_gammaGroup_iff` to the range `2 ≤ t ≤ n - 2`. -/
theorem sigmaPerm_mem_gammaGroup_iff_of_le_sub_two {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2) :
    sigmaPerm n ∈ gammaGroup n t ↔ Odd t :=
  sigmaPerm_mem_gammaGroup_iff ht1 (by omega)

/-- For `2 ≤ t ≤ n - 2` with `t` even, no nontrivial rotation `sigmaPerm n ^ k` (`0 < k < n`)
belongs to `gammaGroup n t`. -/
theorem sigmaPerm_pow_notMem_gammaGroup {n t k : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2)
    (heven : Even t) (hk0 : 0 < k) (hkn : k < n) :
    sigmaPerm n ^ k ∉ gammaGroup n t := by
  intro hmem
  obtain ⟨a, b, ha_odd, ha_le, hb_le, hab⟩ :
      ∃ a b : ℕ, Odd a ∧ a ≤ n - k ∧ b ≤ k ∧ a + b = t := by
    by_cases htk : t ≤ k
    · exact ⟨1, t - 1, odd_one, by omega, by omega, by omega⟩
    · let a₀ := t - k
      by_cases hodd : Odd a₀
      · exact ⟨a₀, k, hodd, by omega, le_rfl, by omega⟩
      · have hodd' : Odd (a₀ + 1) := (Nat.not_odd_iff_even.mp hodd).add_odd odd_one
        exact ⟨a₀ + 1, k - 1, hodd', by omega, by omega, by omega⟩
  obtain ⟨S, hScard, hSinv⟩ := exists_subset_inversions_sigmaPerm_pow hkn ha_le hb_le
  have hev := (mem_gammaGroup_iff.mp hmem) S (by omega)
  rw [hSinv] at hev
  rw [Nat.even_iff] at heven hev
  rw [Nat.odd_iff] at ha_odd
  have hb_odd : b % 2 = 1 := by omega
  have hmul : (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hb_odd]
  omega

/-- Any strictly antitone map reverses every pair in a finite subset `S`, producing
`S.card.choose 2` inversions. -/
theorem card_inversions_of_strictAnti {n : ℕ} {f : Fin n → Fin n} (hf : StrictAnti f)
    (S : Finset (Fin n)) : (S.inversions f).card = S.card.choose 2 := by
  induction S using Finset.cons_induction with
  | empty => simp [Finset.inversions_empty]
  | cons a S haS ih =>
    rw [Finset.cons_eq_insert, Finset.card_inversions_insert f haS, ih,
      Finset.card_insert_of_notMem haS, Nat.choose_succ_succ, Nat.choose_one_right]
    have h1 : (S.filter fun b => b < a ∧ f a < f b) = S.filter (· < a) := by
      ext b; simp only [Finset.mem_filter]; exact ⟨fun ⟨hb, hlt, _⟩ => ⟨hb, hlt⟩,
        fun ⟨hb, hlt⟩ => ⟨hb, hlt, hf hlt⟩⟩
    have h2 : (S.filter fun b => a < b ∧ f b < f a) = S.filter (a < ·) := by
      ext b; simp only [Finset.mem_filter]; exact ⟨fun ⟨hb, hlt, _⟩ => ⟨hb, hlt⟩,
        fun ⟨hb, hlt⟩ => ⟨hb, hlt, hf hlt⟩⟩
    have h2' : S.filter (a < ·) = S.filter (fun b => ¬(b < a)) := by
      ext b; simp only [Finset.mem_filter, not_lt]
      refine ⟨fun ⟨hb, hlt⟩ => ⟨hb, hlt.le⟩, fun ⟨hb, hle⟩ =>
        ⟨hb, lt_of_le_of_ne hle (fun h => haS (h ▸ hb))⟩⟩
    rw [h1, h2, h2', add_assoc, card_filter_add_card_filter_not, add_comm]

/-- On any subset `S : Finset (Fin n)`, the reflection `rhoPerm n` has `S.card.choose 2`
inversions. -/
theorem card_inversions_rhoPerm {n : ℕ} (S : Finset (Fin n)) :
    (S.inversions (rhoPerm n)).card = S.card.choose 2 :=
  card_inversions_of_strictAnti (rhoPerm_strictAnti n) S

private theorem even_choose_two_iff (t : ℕ) : Even (t.choose 2) ↔ t % 4 = 0 ∨ t % 4 = 1 := by
  rw [Nat.choose_two_right, Nat.even_iff]
  have hdiv : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
  set q := t / 4
  have hmod : t = 4 * q + t % 4 := (Nat.div_add_mod t 4).symm
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with hr | hr | hr | hr
  · have ht : t = 4 * q := by omega
    have hmul : t * (t - 1) = 4 * (q * (4 * q - 1)) := by
      rw [ht]; ring
    omega
  · have ht : t = 4 * q + 1 := by omega
    have hmul : t * (t - 1) = 4 * ((4 * q + 1) * q) := by
      rw [ht, show 4 * q + 1 - 1 = 4 * q by omega]; ring
    omega
  · have ht : t = 4 * q + 2 := by omega
    have hmul : t * (t - 1) = 4 * (q * (4 * q + 3)) + 2 := by
      rw [ht, show 4 * q + 2 - 1 = 4 * q + 1 by omega]; ring
    omega
  · have ht : t = 4 * q + 3 := by omega
    have hmul : t * (t - 1) = 4 * ((4 * q + 3) * q + 2 * q + 1) + 2 := by
      rw [ht, show 4 * q + 3 - 1 = 4 * q + 2 by omega]; ring
    omega

/-- For `t ≤ n`, the order-reversing permutation `rhoPerm n` belongs to `gammaGroup n t` if and
only if `t % 4 = 0` or `t % 4 = 1`. -/
theorem rhoPerm_mem_gammaGroup_iff {n t : ℕ} (ht : t ≤ n) :
    rhoPerm n ∈ gammaGroup n t ↔ t % 4 = 0 ∨ t % 4 = 1 := by
  rw [mem_gammaGroup_iff, ← even_choose_two_iff]
  constructor
  · intro h
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa using ht)
    have hev := h S hScard
    rwa [card_inversions_rhoPerm, hScard] at hev
  · intro hev S hScard
    rw [card_inversions_rhoPerm, hScard]
    exact hev

/-! ### Classification of $\Gamma_n^t$ for $2 \le t \le n - 2$ -/

private theorem mem_cyclicShiftGroup_iff_exists_lt {n : ℕ} (hn : 0 < n) {α : Equiv.Perm (Fin n)} :
    α ∈ cyclicShiftGroup n ↔ ∃ k : ℕ, k < n ∧ sigmaPerm n ^ k = α := by
  rw [mem_cyclicShiftGroup_iff_exists_fin]
  constructor
  · rintro ⟨k, hk⟩
    have hpow_n : sigmaPerm n ^ n = 1 := by
      simpa only [orderOf_sigmaPerm hn] using pow_orderOf_eq_one (sigmaPerm n)
    refine ⟨(k : ℕ) % n, Nat.mod_lt _ hn, ?_⟩
    have hpow : sigmaPerm n ^ (k : ℕ) = sigmaPerm n ^ ((k : ℕ) % n) := by
      conv_lhs => rw [← Nat.div_add_mod (k : ℕ) n]
      rw [pow_add, pow_mul, hpow_n, one_pow, one_mul]
    exact hpow.symm.trans hk
  · rintro ⟨k, hlt, hk⟩
    exact ⟨⟨k, Nat.lt_succ_of_lt hlt⟩, hk⟩

private theorem sigmaPerm_pow_mul_rhoPerm_notMem_of_mod_four_eq_two {n t k : ℕ}
    (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2) (hmod : t % 4 = 2) (hk0 : 0 < k) (hkn : k < n) :
    sigmaPerm n ^ k * rhoPerm n ∉ gammaGroup n t := by
  intro hmem
  obtain ⟨a, b, ha_even, ha_le, hb_le, hab⟩ :
      ∃ a b : ℕ, Even a ∧ a ≤ n - k ∧ b ≤ k ∧ a + b = t := by
    by_cases htk : t ≤ k
    · exact ⟨0, t, Even.zero, Nat.zero_le _, htk, zero_add t⟩
    · let a₀ := t - k
      by_cases hev : Even a₀
      · exact ⟨a₀, k, hev, by omega, le_rfl, by omega⟩
      · have hev' : Even (a₀ + 1) := (Nat.not_even_iff_odd.mp hev).add_odd odd_one
        exact ⟨a₀ + 1, k - 1, hev', by omega, by omega, by omega⟩
  obtain ⟨S', hS'card, hS'inv⟩ := exists_subset_inversions_sigmaPerm_pow hkn ha_le hb_le
  let S : Finset (Fin n) := S'.map (rhoPerm n).toEmbedding
  have hScard : S.card = t := by rw [Finset.card_map, hS'card, hab]
  have hSmap : S.map (rhoPerm n).toEmbedding = S' := by
    ext x
    simp only [S, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [← Equiv.Perm.mul_apply, rhoPerm_mul_self, Equiv.Perm.coe_one, id_eq] using hz
    · intro hx
      refine ⟨rhoPerm n x, ⟨x, hx, rfl⟩, ?_⟩
      simp only [← Equiv.Perm.mul_apply, rhoPerm_mul_self, Equiv.Perm.coe_one, id_eq]
  have hcomp := Finset.even_card_inversions_comp (f := (rhoPerm n).toEmbedding)
    (sigmaPerm n ^ k).injective S
  simp only [Equiv.coe_toEmbedding] at hcomp
  rw [hSmap, card_inversions_rhoPerm, hScard, hS'inv] at hcomp
  have hmemS : Even (S.inversions (sigmaPerm n ^ k * rhoPerm n)).card :=
    (mem_gammaGroup_iff.mp hmem) S hScard
  have hchoose_odd : ¬ Even (t.choose 2) := by
    rw [even_choose_two_iff]; omega
  have hab_even : Even (a * b) := ha_even.mul_right b
  change Even ((S.inversions (⇑(sigmaPerm n ^ k * rhoPerm n))).card + t.choose 2 + a * b) at hcomp
  rw [Nat.even_iff] at hcomp hmemS hab_even hchoose_odd
  omega

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 2`, `gammaGroup n t` is the trivial subgroup `⊥`. -/
theorem gammaGroup_eq_bot_of_mod_four_eq_two {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2)
    (hmod : t % 4 = 2) : gammaGroup n t = ⊥ := by
  have hn : 0 < n := by omega
  have heven : Even t := Nat.even_iff.mpr (by omega)
  apply le_antisymm _ bot_le
  intro α hα
  rw [Subgroup.mem_bot]
  have hD := mem_dihedralPermGroup_iff.mp (gammaGroup_le_dihedralPermGroup ht1 ht2 hα)
  rcases hD with hrot | hrefl
  · obtain ⟨k, hkn, rfl⟩ := (mem_cyclicShiftGroup_iff_exists_lt hn).mp hrot
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact pow_zero _
    · exact absurd hα (sigmaPerm_pow_notMem_gammaGroup ht1 ht2 heven hk0 hkn)
  · obtain ⟨k, hkn, hk⟩ := (mem_cyclicShiftGroup_iff_exists_lt hn).mp hrefl
    have hαeq : α = sigmaPerm n ^ k * rhoPerm n := by
      simpa only [mul_assoc, rhoPerm_mul_self, mul_one] using congrArg (· * rhoPerm n) hk.symm
    subst hαeq
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero, one_mul] at hα
      have := (rhoPerm_mem_gammaGroup_iff (by omega)).mp hα
      omega
    · exact absurd hα (sigmaPerm_pow_mul_rhoPerm_notMem_of_mod_four_eq_two ht1 ht2 hmod hk0 hkn)

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 3`, `gammaGroup n t` equals `cyclicShiftGroup n`. -/
theorem gammaGroup_eq_cyclicShiftGroup_of_mod_four_eq_three {n t : ℕ} (ht1 : 2 ≤ t)
    (ht2 : t ≤ n - 2) (hmod : t % 4 = 3) : gammaGroup n t = cyclicShiftGroup n := by
  have hZle : cyclicShiftGroup n ≤ gammaGroup n t := by
    rw [cyclicShiftGroup_eq_closure, Subgroup.closure_le, Set.singleton_subset_iff]
    exact (sigmaPerm_mem_gammaGroup_iff ht1 (by omega)).mpr (Nat.odd_iff.mpr (by omega))
  apply le_antisymm _ hZle
  intro α hα
  have hD := mem_dihedralPermGroup_iff.mp (gammaGroup_le_dihedralPermGroup ht1 ht2 hα)
  rcases hD with hrot | hrefl
  · exact hrot
  · exfalso
    have hρ : rhoPerm n ∈ gammaGroup n t := by
      have heq : rhoPerm n = α⁻¹ * (α * rhoPerm n) := by simp
      exact heq ▸ mul_mem (inv_mem hα) (hZle hrefl)
    have := (rhoPerm_mem_gammaGroup_iff (by omega)).mp hρ
    omega

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 0`, `gammaGroup n t` equals `rhoGroup n`. -/
theorem gammaGroup_eq_rhoGroup_of_mod_four_eq_zero {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2)
    (hmod : t % 4 = 0) : gammaGroup n t = rhoGroup n := by
  have hn : 0 < n := by omega
  have heven : Even t := Nat.even_iff.mpr (by omega)
  have hρmem : rhoPerm n ∈ gammaGroup n t :=
    (rhoPerm_mem_gammaGroup_iff (by omega)).mpr (Or.inl hmod)
  have hρle : rhoGroup n ≤ gammaGroup n t := by
    rw [rhoGroup_def, Subgroup.closure_le, Set.singleton_subset_iff]; exact hρmem
  apply le_antisymm _ hρle
  intro α hα
  rw [mem_rhoGroup_iff]
  have hD := mem_dihedralPermGroup_iff.mp (gammaGroup_le_dihedralPermGroup ht1 ht2 hα)
  rcases hD with hrot | hrefl
  · obtain ⟨k, hkn, rfl⟩ := (mem_cyclicShiftGroup_iff_exists_lt hn).mp hrot
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact Or.inl (pow_zero _)
    · exact absurd hα (sigmaPerm_pow_notMem_gammaGroup ht1 ht2 heven hk0 hkn)
  · obtain ⟨k, hkn, hk⟩ := (mem_cyclicShiftGroup_iff_exists_lt hn).mp hrefl
    have hmem' : sigmaPerm n ^ k ∈ gammaGroup n t := hk ▸ mul_mem hα hρmem
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [pow_zero] at hk
      right
      simpa only [mul_assoc, rhoPerm_mul_self, mul_one, one_mul] using
        congrArg (· * rhoPerm n) hk.symm
    · exact absurd hmem' (sigmaPerm_pow_notMem_gammaGroup ht1 ht2 heven hk0 hkn)

/-- For `2 ≤ t ≤ n - 2` with `t % 4 = 1`, `gammaGroup n t` equals `dihedralPermGroup n`. -/
theorem gammaGroup_eq_dihedralPermGroup_of_mod_four_eq_one {n t : ℕ} (ht1 : 2 ≤ t)
    (ht2 : t ≤ n - 2) (hmod : t % 4 = 1) : gammaGroup n t = dihedralPermGroup n := by
  apply le_antisymm (gammaGroup_le_dihedralPermGroup ht1 ht2)
  rw [dihedralPermGroup_def, Subgroup.closure_le]
  intro g hg
  rcases Set.mem_insert_iff.mp hg with rfl | hg'
  · exact (sigmaPerm_mem_gammaGroup_iff ht1 (by omega)).mpr (Nat.odd_iff.mpr (by omega))
  · rw [Set.mem_singleton_iff.mp hg']
    exact (rhoPerm_mem_gammaGroup_iff (by omega)).mpr (Or.inr hmod)

/-- Combined four-way classification of `gammaGroup n t` for `2 ≤ t ≤ n - 2` according to
`t % 4`. -/
theorem gammaGroup_classify_two_to_sub_two {n t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ n - 2) :
    (t % 4 = 2 → gammaGroup n t = ⊥) ∧
    (t % 4 = 3 → gammaGroup n t = cyclicShiftGroup n) ∧
    (t % 4 = 0 → gammaGroup n t = rhoGroup n) ∧
    (t % 4 = 1 → gammaGroup n t = dihedralPermGroup n) :=
  ⟨gammaGroup_eq_bot_of_mod_four_eq_two ht1 ht2,
   gammaGroup_eq_cyclicShiftGroup_of_mod_four_eq_three ht1 ht2,
   gammaGroup_eq_rhoGroup_of_mod_four_eq_zero ht1 ht2,
   gammaGroup_eq_dihedralPermGroup_of_mod_four_eq_one ht1 ht2⟩

end Papers.arxiv_2402_05777
