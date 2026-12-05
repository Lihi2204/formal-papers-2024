module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Minevich, Gabe Cunningham, Aditya
   Karan, Joshua V. Gyllinsky, "Parks: A Doubly Infinite Family of NP-Complete Puzzles and
   Generalizations of A002464", arXiv:2411.02251, https://arxiv.org/abs/2411.02251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2411_02251.Counting

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Hertzsprung Permutations and Contiguous Run Counting

Formalizes the bijection between `(1, 1)`-tree `n × n` Parks configurations and non-attacking
king permutations (`IsKingPerm`, OEIS A002464), together with the exact count of subsets of
`Fin m` of size `k` having `r` maximal contiguous runs (`card_finset_runCount`).
-/

public section

namespace Papers.arxiv_2411_02251

/-! ### Hertzsprung's Problem (OEIS A002464), Abramson–Moser, and Riordan Recurrence -/

/-- A permutation `σ : Equiv.Perm (Fin n)` is a non-attacking king permutation (Hertzsprung's
problem / OEIS A002464) if no two consecutive positions map to consecutive values. -/
def IsKingPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ (i : Fin n) (h : i.val + 1 < n),
    ¬((σ i).val + 1 = (σ ⟨i.val + 1, h⟩).val ∨ (σ ⟨i.val + 1, h⟩).val + 1 = (σ i).val)

lemma isKingPerm_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsKingPerm σ ↔
      ∀ (i : Fin n) (h : i.val + 1 < n),
        ¬((σ i).val + 1 = (σ ⟨i.val + 1, h⟩).val ∨ (σ ⟨i.val + 1, h⟩).val + 1 = (σ i).val) := by
  unfold IsKingPerm; rfl

instance instDecidableIsKingPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Decidable (IsKingPerm σ) :=
  inferInstanceAs (Decidable (∀ (i : Fin n) (h : i.val + 1 < n),
    ¬((σ i).val + 1 = (σ ⟨i.val + 1, h⟩).val ∨ (σ ⟨i.val + 1, h⟩).val + 1 = (σ i).val)))

/-- Bijection between valid `(1, 1)`-tree configurations on `n × n` and non-attacking king
permutations of `Fin n`: `c_{(1, 1)}(n, n)` equals OEIS A002464. -/
theorem configCount_1_1_eq_card_kingPerm (n : ℕ) :
    configCount 1 1 n n = Fintype.card {σ : Equiv.Perm (Fin n) // IsKingPerm σ} := by
  classical
  rw [configCount_eq, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun T ↦
        have hrow (i : Fin n) : ∃! j : Fin n, (i, j) ∈ T.1 := by
          have h1 := (Finset.mem_filter.mp T.2).2.rowCount i
          obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
          have hpm : p ∈ T.1.filter (fun q ↦ q.1 = i) := hp ▸ Finset.mem_singleton_self p
          rw [Finset.mem_filter] at hpm
          refine ⟨p.2, by dsimp; rw [← hpm.2]; exact hpm.1, fun j hj ↦ ?_⟩
          have hjm : (i, j) ∈ T.1.filter (fun q ↦ q.1 = i) := Finset.mem_filter.mpr ⟨hj, rfl⟩
          rw [hp, Finset.mem_singleton] at hjm
          exact congrArg Prod.snd hjm
        have hcol (j : Fin n) : ∃! i : Fin n, (i, j) ∈ T.1 := by
          have h1 := (Finset.mem_filter.mp T.2).2.colCount j
          obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
          have hpm : p ∈ T.1.filter (fun q ↦ q.2 = j) := hp ▸ Finset.mem_singleton_self p
          rw [Finset.mem_filter] at hpm
          refine ⟨p.1, by dsimp; rw [← hpm.2]; exact hpm.1, fun i hi ↦ ?_⟩
          have him : (i, j) ∈ T.1.filter (fun q ↦ q.2 = j) := Finset.mem_filter.mpr ⟨hi, rfl⟩
          rw [hp, Finset.mem_singleton] at him
          exact congrArg Prod.fst him
        let σ : Equiv.Perm (Fin n) :=
          { toFun := fun i ↦ (hrow i).choose
            invFun := fun j ↦ (hcol j).choose
            left_inv := fun i ↦ (hcol _).unique (hcol _).choose_spec.1 (hrow i).choose_spec.1
            right_inv := fun j ↦ (hrow _).unique (hrow _).choose_spec.1 (hcol j).choose_spec.1 }
        ⟨σ, fun i hi hbad ↦ by
          have hp := (hrow i).choose_spec.1
          have hq := (hrow ⟨i.val + 1, hi⟩).choose_spec.1
          dsimp [σ] at hbad
          have hne : (i, (hrow i).choose) ≠ (⟨i.val + 1, hi⟩, (hrow ⟨i.val + 1, hi⟩).choose) := by
            intro h; have := congrArg (fun p : Square n n ↦ p.1.val) h; dsimp at this; omega
          exact (Finset.mem_filter.mp T.2).2.noKingAdj _ hp _ hq
            (isKingAdj_iff.mpr
              ⟨hne, by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)⟩
      invFun := fun σ ↦
        ⟨Finset.univ.image (fun i : Fin n ↦ (i, σ.1 i)),
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, isValidTreeConfig_iff.mpr ⟨fun j ↦ by
           have heq : (Finset.univ.image (fun i : Fin n ↦ (i, σ.1 i))).filter (fun p ↦ p.2 = j) =
               {(σ.1.symm j, j)} := by
             ext ⟨i, j'⟩
             simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
               Finset.mem_singleton, Prod.mk.injEq]
             constructor
             · rintro ⟨⟨i', rfl, hj⟩, rfl⟩
               exact ⟨by rw [← hj, σ.1.symm_apply_apply], rfl⟩
             · rintro ⟨rfl, rfl⟩; exact ⟨⟨σ.1.symm j', rfl, σ.1.apply_symm_apply j'⟩, rfl⟩
           rw [heq, Finset.card_singleton],
         fun i ↦ by
           have heq : (Finset.univ.image (fun i : Fin n ↦ (i, σ.1 i))).filter (fun p ↦ p.1 = i) =
               {(i, σ.1 i)} := by
             ext ⟨i', j⟩
             simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
               Finset.mem_singleton, Prod.mk.injEq]
             constructor
             · rintro ⟨⟨i'', hi'', rfl⟩, rfl⟩; exact ⟨rfl, by rw [hi'']⟩
             · rintro ⟨rfl, rfl⟩; exact ⟨⟨i', rfl, rfl⟩, rfl⟩
           rw [heq, Finset.card_singleton],
         fun p hp q hq hka ↦ by
           rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
           rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
           rw [isKingAdj_iff] at hka
           rcases hka with ⟨hne, h1, h2, h3, h4⟩
           dsimp at h1 h2 h3 h4
           have hij : i ≠ j := fun h ↦ hne (by subst h; rfl)
           have hsne : σ.1 i ≠ σ.1 j := fun h ↦ hij (σ.1.injective h)
           have hdiff : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
             have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h); omega
           have hsdiff : (σ.1 i).val + 1 = (σ.1 j).val ∨ (σ.1 j).val + 1 = (σ.1 i).val := by
             have : (σ.1 i).val ≠ (σ.1 j).val := fun h ↦ hsne (Fin.ext h); omega
           rcases hdiff with hstep | hstep
           · have hi' : i.val + 1 < n := by omega
             have hj_eq : j = ⟨i.val + 1, hi'⟩ := Fin.ext hstep.symm
             rw [hj_eq] at hsdiff; exact σ.2 i hi' hsdiff
           · have hj' : j.val + 1 < n := by omega
             have hi_eq : i = ⟨j.val + 1, hj'⟩ := Fin.ext hstep.symm
             rw [hi_eq] at hsdiff; exact σ.2 j hj' hsdiff.symm⟩⟩⟩
      left_inv := fun ⟨T, hT⟩ ↦ by
        apply Subtype.ext
        ext ⟨i, j⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨i', rfl, rfl⟩
          have hrow (i : Fin n) : ∃! j : Fin n, (i, j) ∈ T := by
            have h1 := (Finset.mem_filter.mp hT).2.rowCount i
            obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
            have hpm : p ∈ T.filter (fun q ↦ q.1 = i) := hp ▸ Finset.mem_singleton_self p
            rw [Finset.mem_filter] at hpm
            refine ⟨p.2, by dsimp; rw [← hpm.2]; exact hpm.1, fun j hj ↦ ?_⟩
            have hjm : (i, j) ∈ T.filter (fun q ↦ q.1 = i) := Finset.mem_filter.mpr ⟨hj, rfl⟩
            rw [hp, Finset.mem_singleton] at hjm; exact congrArg Prod.snd hjm
          exact (hrow i').choose_spec.1
        · intro hij
          refine ⟨i, rfl, ?_⟩
          have hrow (i : Fin n) : ∃! j : Fin n, (i, j) ∈ T := by
            have h1 := (Finset.mem_filter.mp hT).2.rowCount i
            obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
            have hpm : p ∈ T.filter (fun q ↦ q.1 = i) := hp ▸ Finset.mem_singleton_self p
            rw [Finset.mem_filter] at hpm
            refine ⟨p.2, by dsimp; rw [← hpm.2]; exact hpm.1, fun j hj ↦ ?_⟩
            have hjm : (i, j) ∈ T.filter (fun q ↦ q.1 = i) := Finset.mem_filter.mpr ⟨hj, rfl⟩
            rw [hp, Finset.mem_singleton] at hjm; exact congrArg Prod.snd hjm
          exact (hrow i).unique (hrow i).choose_spec.1 hij
      right_inv := fun ⟨σ, hσ⟩ ↦ by
        apply Subtype.ext; apply Equiv.ext; intro i
        dsimp
        have hrow (i : Fin n) : ∃! j : Fin n, (i, j) ∈ Finset.univ.image (fun x : Fin n ↦ (x,
          σ x)) := by
          refine ⟨σ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, fun j hj ↦ ?_⟩
          rcases Finset.mem_image.mp hj with ⟨x, _, hx⟩
          rcases Prod.mk.inj hx with ⟨rfl, rfl⟩; rfl
        exact (hrow i).unique (hrow i).choose_spec.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _,
          rfl⟩) }

/-- Number of maximal contiguous runs of `S : Finset (Fin m)`: the number of elements `i ∈ S`
such that `i.val = 0` or `i.val - 1 ∉ S`. -/
def runCount {m : ℕ} (S : Finset (Fin m)) : ℕ :=
  (S.filter fun i ↦ i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin m) ∉ S).card

lemma runCount_eq {m : ℕ} (S : Finset (Fin m)) :
    runCount S =
      (S.filter fun i ↦ i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin m) ∉ S).card := by
  unfold runCount; rfl

/-- Exact closed form for the number of subsets `S : Finset (Fin m)` of size `k` with `r`
maximal contiguous runs (`1 ≤ r ≤ k ≤ m`): `(m + 1 - k).choose r * (k - 1).choose (r - 1)`. -/
theorem card_finset_runCount (m k r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) (hkm : k ≤ m) :
    (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card = k ∧ runCount S = r).card =
      (m + 1 - k).choose r * (k - 1).choose (r - 1) := by
  -- Prove the refined pair (subsets NOT containing `m-1` vs subsets CONTAINING `m-1`) by
  -- induction on `m`!
  suffices h : ∀ (m : ℕ),
      (∀ (k r : ℕ), 1 ≤ r → r ≤ k → k ≤ m →
        (Finset.univ.filter fun S : Finset (Fin m) ↦
          S.card = k ∧ runCount S = r ∧
            (∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S)).card =
          (m - k).choose r * (k - 1).choose (r - 1)) ∧
      (∀ (k r : ℕ), 1 ≤ r → r ≤ k → k ≤ m →
        (Finset.univ.filter fun S : Finset (Fin m) ↦
          S.card = k ∧ runCount S = r ∧
            (∃ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S)).card =
          (m - k).choose (r - 1) * (k - 1).choose (r - 1)) by
    have hout := (h m).1 k r hr hrk hkm
    have hin := (h m).2 k r hr hrk hkm
    have hdisj : Disjoint
        (Finset.univ.filter fun S : Finset (Fin m) ↦
          S.card = k ∧ runCount S = r ∧
            (∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S))
        (Finset.univ.filter fun S : Finset (Fin m) ↦
          S.card = k ∧ runCount S = r ∧
            (∃ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter] at h1 h2
      rcases h2.2.2.2 with ⟨hm, hmem⟩
      exact h1.2.2.2 hm hmem
    have hunion :
        (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card = k ∧ runCount S = r) =
        (Finset.univ.filter fun S : Finset (Fin m) ↦
          S.card = k ∧ runCount S = r ∧
            (∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S)) ∪
        (Finset.univ.filter fun S : Finset (Fin m) ↦
          S.card = k ∧ runCount S = r ∧
            (∃ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S)) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hc, hrc⟩
        by_cases hm : 0 < m
        · by_cases hmem : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S
          · exact Or.inr ⟨hc, hrc, hm, hmem⟩
          · exact Or.inl ⟨hc, hrc, fun _ ↦ hmem⟩
        · exact Or.inl ⟨hc, hrc, fun h ↦ absurd h hm⟩
      · rintro (⟨hc, hrc, _⟩ | ⟨hc, hrc, _⟩) <;> exact ⟨hc, hrc⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hout, hin]
    have h1 : m + 1 - k = (m - k) + 1 := by omega
    have hr1 : r = (r - 1) + 1 := by omega
    have hch : (m - k + 1).choose r = (m - k).choose (r - 1) + (m - k).choose r := by
      conv_lhs => rw [hr1]
      rw [Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one, ← hr1]
    rw [h1, hch]; ring
  intro m
  induction m with
  | zero =>
    refine ⟨fun k r hr hrk hkm ↦ by omega, fun k r hr hrk hkm ↦ by omega⟩
  | succ m ih =>
    -- Embed `Fin m` into `Fin (m + 1)` via `Fin.castSucc`; track `last m = ⟨m, _⟩`.
    let lift : Finset (Fin m) → Finset (Fin (m + 1)) := fun S ↦ S.map Fin.castSuccEmb
    let drop : Finset (Fin (m + 1)) → Finset (Fin m) := fun S ↦
      Finset.univ.filter fun i ↦ i.castSucc ∈ S
    have hdrop_lift : ∀ S : Finset (Fin m), drop (lift S) = S := by
      intro S; ext i; simp [drop, lift]
    have hlift_card : ∀ S : Finset (Fin m), (lift S).card = S.card := fun S ↦ Finset.card_map _
    have hrun_lift : ∀ S : Finset (Fin m), runCount (lift S) = runCount S := by
      intro S
      unfold runCount
      have himg : (lift S).filter (fun i : Fin (m + 1) ↦
          i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∉ lift S) =
          (S.filter fun i : Fin m ↦
            i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val -
              1, by omega⟩ : Fin m) ∉ S).map Fin.castSuccEmb := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_map, lift, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, hcond⟩
          refine ⟨j, ⟨hj, ?_⟩, rfl⟩
          rcases hcond with h0 | hprev
          · exact Or.inl h0
          · right; intro hpos hmem
            exact hprev hpos ⟨⟨j.val - 1, by omega⟩, hmem, rfl⟩
        · rintro ⟨j, ⟨hj, hcond⟩, rfl⟩
          refine ⟨⟨j, hj, rfl⟩, ?_⟩
          rcases hcond with h0 | hprev
          · exact Or.inl h0
          · right; intro hpos ⟨a, ha, ha_eq⟩
            have : a = ⟨j.val - 1, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val ha_eq)
            exact hprev hpos (this ▸ ha)
      rw [himg, Finset.card_map]
    have hrun_insert : ∀ S : Finset (Fin m),
        runCount (insert (Fin.last m) (lift S)) =
          if ∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S then runCount S +
            1 else runCount S := by
      intro S
      have hnotmem : Fin.last m ∉ lift S := by
        simp only [lift, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro i _ h; have := congrArg Fin.val h; simp at this; omega
      have hfilt_eq : ∀ i : Fin m,
          (i.castSucc.val = 0 ∨ ∀ h : 0 < i.castSucc.val,
            (⟨i.castSucc.val - 1, by omega⟩ : Fin (m + 1)) ∉ insert (Fin.last m) (lift S)) ↔
          (i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin m) ∉ S) := by
        intro i
        simp only [Fin.val_castSucc, Finset.mem_insert, lift, Finset.mem_map,
          Fin.castSuccEmb_apply, not_or, not_exists, not_and]
        refine or_congr_right (forall_congr' fun hi ↦ ⟨fun h hmem ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩)
        · exact (h.2 ⟨i.val - 1, by omega⟩ hmem (Fin.ext rfl)).elim
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
        · intro a ha heq
          exact h ((Fin.ext (by simpa using congrArg Fin.val heq) : a = ⟨i.val - 1, by omega⟩) ▸ ha)
      have hlast_cond :
          ((Fin.last m).val = 0 ∨ ∀ h : 0 < (Fin.last m).val,
            (⟨(Fin.last m).val - 1, by omega⟩ : Fin (m + 1)) ∉ insert (Fin.last m) (lift S)) ↔
          (∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S) := by
        simp only [Fin.val_last, Finset.mem_insert, lift, Finset.mem_map, Fin.castSuccEmb_apply,
          not_or, not_exists, not_and]
        constructor
        · rintro (hm0 | hprev) hm
          · omega
          · intro hmem
            exact (hprev hm).2 ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ hmem (Fin.ext (by simp))
        · intro hall
          by_cases hm : 0 < m
          · right; intro _
            refine ⟨fun heq ↦ by have := congrArg Fin.val heq; simp at this; omega,
              fun a ha heq ↦ ?_⟩
            have ha_eq : a = ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
              Fin.ext (by simpa using congrArg Fin.val heq)
            exact hall hm (ha_eq ▸ ha)
          · left; omega
      unfold runCount
      split_ifs with hcond
      · have hfilt : (insert (Fin.last m) (lift S)).filter (fun i : Fin (m + 1) ↦
            i.val = 0 ∨ ∀ h : 0 < i.val,
              (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∉ insert (Fin.last m) (lift S)) =
            insert (Fin.last m) ((S.filter fun i : Fin m ↦
              i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin m) ∉ S).map
                Fin.castSuccEmb) := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hi, hc⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact Finset.mem_insert_self _ _
            · rcases Finset.mem_map.mp hi' with ⟨j, hj, rfl⟩
              exact Finset.mem_insert_of_mem
                (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, (hfilt_eq j).mp hc⟩, rfl⟩)
          · intro hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact ⟨Finset.mem_insert_self _ _, hlast_cond.mpr hcond⟩
            · rcases Finset.mem_map.mp hi' with ⟨j, hjf, rfl⟩
              rcases Finset.mem_filter.mp hjf with ⟨hj, hc⟩
              exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩),
                (hfilt_eq j).mpr hc⟩
        rw [hfilt, Finset.card_insert_of_notMem (by
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro i _ h; have := congrArg Fin.val h; simp at this; omega), Finset.card_map]
      · have hfilt : (insert (Fin.last m) (lift S)).filter (fun i : Fin (m + 1) ↦
            i.val = 0 ∨ ∀ h : 0 < i.val,
              (⟨i.val - 1, by omega⟩ : Fin (m + 1)) ∉ insert (Fin.last m) (lift S)) =
            (S.filter fun i : Fin m ↦
              i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin m) ∉ S).map
                Fin.castSuccEmb := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · rintro ⟨hi, hc⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact absurd (hlast_cond.mp hc) hcond
            · rcases Finset.mem_map.mp hi' with ⟨j, hj, rfl⟩
              exact ⟨j, ⟨hj, (hfilt_eq j).mp hc⟩, rfl⟩
          · rintro ⟨j, ⟨hj, hc⟩, rfl⟩
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩), (hfilt_eq j).mpr hc⟩
        rw [hfilt, Finset.card_map]
    constructor
    · -- `m + 1` NOT containing `Fin.last m`: bijection with all `Fin m` sets of `(k, r)`.
      intro k r hr hrk hkm
      have heq : (Finset.univ.filter fun S : Finset (Fin (m + 1)) ↦
          S.card = k ∧ runCount S = r ∧
            (∀ hm : 0 < m + 1, (⟨m + 1 - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin (m + 1)) ∉ S)) =
          (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card = k ∧ runCount S = r).image lift := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hc, hrc, hnot⟩
          have hsub : lift (drop S) = S := by
            ext i
            simp only [lift, drop, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact hj
            · intro hi
              have hlt : i.val < m := by
                have hne : i ≠ ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ :=
                  fun h ↦ hnot (Nat.succ_pos m) (h ▸ hi)
                have := i.isLt
                exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp this)
                  (fun h ↦ hne (Fin.ext (by dsimp; omega)))
              exact ⟨⟨i.val, hlt⟩, by
                have hi' : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
                rwa [hi'], Fin.ext rfl⟩
          exact ⟨drop S, ⟨by rw [← hlift_card, hsub, hc], by rw [← hrun_lift, hsub, hrc]⟩, hsub⟩
        · rintro ⟨S', ⟨hc, hrc⟩, rfl⟩
          refine ⟨by rw [hlift_card, hc], by rw [hrun_lift, hrc], fun _ hmem ↦ ?_⟩
          simp only [lift, Finset.mem_map, Fin.castSuccEmb_apply] at hmem
          rcases hmem with ⟨j, _, hj⟩
          have := congrArg Fin.val hj; simp at this; omega
      have hlift_inj : Function.Injective lift := fun a b h ↦ by
        rw [← hdrop_lift a, ← hdrop_lift b, h]
      rw [heq, Finset.card_image_of_injective _ hlift_inj]
      by_cases hk_eq : k = m + 1
      · subst hk_eq
        have hemp : (Finset.univ.filter fun S : Finset (Fin m) ↦
            S.card = m + 1 ∧ runCount S = r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro S _ ⟨hc, _⟩
          have := Finset.card_le_univ S; simp at this; omega
        rw [hemp, Finset.card_empty]
        simp [Nat.choose_eq_zero_of_lt (by omega : 0 < r)]
      · have hkm' : k ≤ m := by omega
        have hout := ih.1 k r hr hrk hkm'
        have hin := ih.2 k r hr hrk hkm'
        have hdisj : Disjoint
            (Finset.univ.filter fun S : Finset (Fin m) ↦
              S.card = k ∧ runCount S = r ∧
                (∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S))
            (Finset.univ.filter fun S : Finset (Fin m) ↦
              S.card = k ∧ runCount S = r ∧
                (∃ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S)) := by
          rw [Finset.disjoint_left]; intro S h1 h2
          rw [Finset.mem_filter] at h1 h2
          rcases h2.2.2.2 with ⟨hm, hmem⟩; exact h1.2.2.2 hm hmem
        have hunion : (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card = k ∧ runCount S = r) =
            (Finset.univ.filter fun S : Finset (Fin m) ↦
              S.card = k ∧ runCount S = r ∧
                (∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S)) ∪
            (Finset.univ.filter fun S : Finset (Fin m) ↦
              S.card = k ∧ runCount S = r ∧
                (∃ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S)) := by
          ext S; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hc, hrc⟩
            by_cases hm : 0 < m
            · by_cases hmem : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S
              · exact Or.inr ⟨hc, hrc, hm, hmem⟩
              · exact Or.inl ⟨hc, hrc, fun _ ↦ hmem⟩
            · exact Or.inl ⟨hc, hrc, fun h ↦ absurd h hm⟩
          · rintro (⟨hc, hrc, _⟩ | ⟨hc, hrc, _⟩) <;> exact ⟨hc, hrc⟩
        rw [hunion, Finset.card_union_of_disjoint hdisj, hout, hin]
        have h1 : m + 1 - k = (m - k) + 1 := by omega
        have hr1 : r = (r - 1) + 1 := by omega
        have hch : (m - k + 1).choose r = (m - k).choose (r - 1) + (m - k).choose r := by
          conv_lhs => rw [hr1]
          rw [Nat.choose_succ_succ]
          simp only [Nat.succ_eq_add_one, ← hr1]
        rw [h1, hch]; ring
    · -- `m + 1` CONTAINING `Fin.last m`: split by whether `m - 1 ∈ drop S`!
      intro k r hr hrk hkm
      let ins : Finset (Fin m) → Finset (Fin (m + 1)) := fun S ↦ insert (Fin.last m) (lift S)
      have hins_inj : Function.Injective ins := by
        intro a b h
        have hdrop_ins : ∀ S : Finset (Fin m), drop (ins S) = S := by
          intro S; ext i
          simp only [drop, ins, lift, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
          constructor
          · rintro (heq | ⟨j, hj, heq⟩)
            · have := congrArg Fin.val heq; simp at this; omega
            · exact Fin.castSucc_inj.mp heq ▸ hj
          · intro hi; exact Or.inr ⟨i, hi, rfl⟩
        rw [← hdrop_ins a, ← hdrop_ins b, h]
      have hins_card : ∀ S : Finset (Fin m), (ins S).card = S.card + 1 := by
        intro S
        rw [Finset.card_insert_of_notMem (by
          simp only [lift, Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
          intro i _ h; have := congrArg Fin.val h; simp at this; omega), hlift_card]
      by_cases hk1 : k = 1
      · subst hk1
        have hr_eq : r = 1 := by omega
        subst hr_eq
        -- Unique subset of size 1 containing `Fin.last m` is `{Fin.last m}`!
        have heq : (Finset.univ.filter fun S : Finset (Fin (m + 1)) ↦
            S.card = 1 ∧ runCount S = 1 ∧
              (∃ hm : 0 < m + 1, (⟨m + 1 - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin (m + 1)) ∈ S)) =
            {{Fin.last m}} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hc, _, _, hmem⟩
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
            rw [Finset.mem_singleton] at hmem
            have hx : x = Fin.last m := hmem.symm
            subst hx; rfl
          · rintro rfl
            refine ⟨Finset.card_singleton _, ?_, Nat.succ_pos m, Finset.mem_singleton_self _⟩
            have := hrun_insert ∅
            simpa [ins, lift, runCount] using this
        rw [heq, Finset.card_singleton]; simp
      · have hk2 : 2 ≤ k := by omega
        have heq : (Finset.univ.filter fun S : Finset (Fin (m + 1)) ↦
            S.card = k ∧ runCount S = r ∧
              (∃ hm : 0 < m + 1, (⟨m + 1 - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin (m + 1)) ∈ S)) =
            ((Finset.univ.filter fun S : Finset (Fin m) ↦
                S.card = k - 1 ∧ runCount S = r - 1 ∧
                (∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S)) ∪
             (Finset.univ.filter fun S : Finset (Fin m) ↦
                S.card = k - 1 ∧ runCount S = r ∧
                (∃ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S))).image ins := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_union]
          constructor
          · rintro ⟨hc, hrc, _, hmem⟩
            have hS_eq : ins (drop S) = S := by
              ext i
              simp only [ins, lift, drop, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
              constructor
              · rintro (rfl | ⟨j, hj, rfl⟩)
                · exact hmem
                · exact hj
              · intro hi
                by_cases hlast : i = Fin.last m
                · exact Or.inl hlast
                · have hlt : i.val < m :=
                    Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) (fun h ↦ hlast (Fin.ext h))
                  exact Or.inr ⟨⟨i.val, hlt⟩, by
                    have hi' : (⟨i.val, hlt⟩ : Fin m).castSucc = i := Fin.ext rfl
                    rwa [hi'], Fin.ext rfl⟩
            refine ⟨drop S, ?_, hS_eq⟩
            have hcard_drop : (drop S).card = k - 1 := by
              have := hins_card (drop S); rw [hS_eq, hc] at this; omega
            have hrun_drop := hrun_insert (drop S)
            rw [show insert (Fin.last m) (lift (drop S)) = S from hS_eq, hrc] at hrun_drop
            split_ifs at hrun_drop with hprev
            · exact Or.inl ⟨hcard_drop, by omega, hprev⟩
            · push Not at hprev
              exact Or.inr ⟨hcard_drop, hrun_drop.symm, hprev⟩
          · rintro ⟨S', (⟨hc, hrc, hnot⟩ | ⟨hc, hrc, hm, hmem⟩), rfl⟩
            · refine ⟨by rw [hins_card, hc]; omega, ?_, Nat.succ_pos m, Finset.mem_insert_self _ _⟩
              have hri := hrun_insert S'
              split_ifs at hri
              rw [hri, hrc]; omega
            · refine ⟨by rw [hins_card, hc]; omega, ?_, Nat.succ_pos m, Finset.mem_insert_self _ _⟩
              have hri := hrun_insert S'
              split_ifs at hri with h'
              · exact absurd hmem (h' hm)
              · rw [hri, hrc]
        have hdisj : Disjoint
            (Finset.univ.filter fun S : Finset (Fin m) ↦
              S.card = k - 1 ∧ runCount S = r - 1 ∧
                (∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S))
            (Finset.univ.filter fun S : Finset (Fin m) ↦
              S.card = k - 1 ∧ runCount S = r ∧
                (∃ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S)) := by
          rw [Finset.disjoint_left]; intro S h1 h2
          rw [Finset.mem_filter] at h1 h2
          rcases h2.2.2.2 with ⟨hm, hmem⟩; exact h1.2.2.2 hm hmem
        rw [heq, Finset.card_image_of_injective _ hins_inj, Finset.card_union_of_disjoint hdisj]
        by_cases hr1 : r = 1
        · subst hr1
          have hemp1 : (Finset.univ.filter fun S : Finset (Fin m) ↦
              S.card = k - 1 ∧ runCount S = 0 ∧
                (∀ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ S)) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro S _ ⟨hc, hrc, _⟩
            have hne : S.Nonempty := Finset.card_pos.mp (by omega)
            let i0 := S.min' hne
            have hi0_mem : i0 ∈ S := Finset.min'_mem S hne
            have hi0_run : i0 ∈ S.filter (fun i : Fin m ↦
                i.val = 0 ∨ ∀ h : 0 < i.val, (⟨i.val - 1, by omega⟩ : Fin m) ∉ S) := by
              rw [Finset.mem_filter]
              refine ⟨hi0_mem, ?_⟩
              by_cases h0 : i0.val = 0
              · exact Or.inl h0
              · right; intro hpos hprev
                have hle := Finset.min'_le S ⟨i0.val - 1, by omega⟩ hprev
                change (⟨i0.val - 1, by omega⟩ : Fin m).val ≥ i0.val at hle
                simp at hle; omega
            have := Finset.card_pos.mpr ⟨i0, hi0_run⟩
            unfold runCount at hrc; omega
          rw [hemp1, Finset.card_empty, zero_add, ih.2 (k - 1) 1 (le_refl 1) (by omega) (by omega)]
          have hsub : m + 1 - k = m - (k - 1) := by omega
          simp [hsub]
        · have hr2 : 2 ≤ r := by omega
          rw [ih.1 (k - 1) (r - 1) (by omega) (by omega) (by omega)]
          by_cases hrk_eq : r = k
          · subst hrk_eq
            have hemp2 : (Finset.univ.filter fun S : Finset (Fin m) ↦
                S.card = r - 1 ∧ runCount S = r ∧
                  (∃ hm : 0 < m, (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∈ S)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro S _ ⟨hc, hrc, _⟩
              have hle : runCount S ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
              omega
            rw [hemp2, Finset.card_empty, add_zero]
            have hsub1 : m - (r - 1) = m + 1 - r := by omega
            have hsub2 : r - 1 - 1 = r - 2 := by omega
            have hc1 : (r - 2).choose (r - 2) = 1 := Nat.choose_self _
            have hc2 : (r - 1).choose (r - 1) = 1 := Nat.choose_self _
            rw [hsub1, hsub2, hc1, hc2, mul_one]
          · rw [ih.2 (k - 1) r (by omega) (by omega) (by omega)]
            have hsub1 : m - (k - 1) = m + 1 - k := by omega
            have hsub2 : k - 1 = (k - 2) + 1 := by omega
            have hsub3 : r - 1 = (r - 2) + 1 := by omega
            have hsub4 : k - 1 - 1 = k - 2 := by omega
            have hsub5 : r - 1 - 1 = r - 2 := by omega
            have hch : (k - 1).choose (r - 1) =
                (k - 2).choose (r - 2) + (k - 2).choose (r - 1) := by
              conv_lhs => rw [hsub2, hsub3]
              rw [Nat.choose_succ_succ]
              simp only [Nat.succ_eq_add_one, ← hsub3]
            rw [hsub1, hsub4, hsub5, hch]; ring

end Papers.arxiv_2411_02251
