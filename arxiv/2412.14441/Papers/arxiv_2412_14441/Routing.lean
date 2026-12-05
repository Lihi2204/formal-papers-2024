module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2412_14441.MeshModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3-D Mesh Oblivious Permutation Routing

This module implements deterministic oblivious permutation routing on cubical `L × L × L`
3-dimensional meshes, supporting Sections 2–5 of Quentin F. Stout, "Fine-Grained Computation in
3-Space: Matrix Multiplication and Graph Problems" (`arXiv:2412.14441`).

## Main definitions

* `Papers.arxiv_2412_14441.extendPartialInj`: extends any partial injection on a finite type to
  a full permutation `Equiv.Perm`.
* `Papers.arxiv_2412_14441.Mesh3D.routePerm3D`: 7-phase oblivious permutation router on
  `Coord3D L` running in `14 * L` steps via 1-D odd-even transposition networks and Kőnig's
  regular bipartite edge coloring (via Hall's marriage theorem).
* `Papers.arxiv_2412_14441.AlgebraicMesh3D.routePermRegs` and
  `Papers.arxiv_2412_14441.RingMesh3D.routePermRegs`: register-masked oblivious 3-D permutation
  routing in `14 * L` steps with zero multiplications.

## Main results

* `Papers.arxiv_2412_14441.Mesh3D.run_routePerm3D`: exactness of 3-D permutation routing.
* `Papers.arxiv_2412_14441.AlgebraicMesh3D.run_routePermRegs` and
  `Papers.arxiv_2412_14441.RingMesh3D.run_routePermRegs`: exactness on masked registers while
  preserving unmasked registers.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### Partial Injection Extension -/

/-- Extend a function `f : α → α` that is injective on a finset `S` of a finite type `α` to a full
permutation `Equiv.Perm α`. -/
noncomputable def extendPartialInj {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → α) (hf : Set.InjOn f S) : Equiv.Perm α := by
  classical
  have hcard : (Finset.univ \ S).card = (Finset.univ \ S.image f).card := by
    rw [Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ,
      Finset.card_image_of_injOn hf]
  let e : {x : α // x ∈ Finset.univ \ S} ≃ {y : α // y ∈ Finset.univ \ S.image f} :=
    Finset.equivOfCardEq hcard
  refine
    { toFun := fun a =>
        if ha : a ∈ S then f a
        else (e ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).val
      invFun := fun b =>
        if hb : b ∈ S.image f then Classical.choose (Finset.mem_image.mp hb)
        else (e.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).val
      left_inv := fun a => by
        by_cases ha : a ∈ S
        · have hfa : f a ∈ S.image f := Finset.mem_image_of_mem f ha
          simp only [ha, hfa, dite_true]
          have hspec := Classical.choose_spec (Finset.mem_image.mp hfa)
          exact hf hspec.1 ha hspec.2
        · have hmem : (e ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩).val ∉ S.image f :=
            (Finset.mem_sdiff.mp (e ⟨a, _⟩).property).2
          simp only [ha, hmem, dite_false]
          exact congrArg Subtype.val (e.symm_apply_apply ⟨a, _⟩)
      right_inv := fun b => by
        by_cases hb : b ∈ S.image f
        · have hspec := Classical.choose_spec (Finset.mem_image.mp hb)
          simp only [hb, hspec.1, dite_true, hspec.2]
        · have hmem :
              (e.symm ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩).val ∉ S :=
            (Finset.mem_sdiff.mp (e.symm ⟨b, _⟩).property).2
          simp only [hb, hmem, dite_false]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨b, _⟩) }

/-- On `S`, `extendPartialInj S f hf` agrees with `f`. -/
theorem extendPartialInj_apply {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → α) (hf : Set.InjOn f S) {a : α} (ha : a ∈ S) :
    extendPartialInj S f hf a = f a := by
  classical
  simp [extendPartialInj, ha]

/-! ### 1-D Odd-Even Transposition Network (`2 * L` Steps) -/

/-- One odd-even compare-exchange step on a `Bool` array (`false < true`). -/
private def oeBoolStep (L t : ℕ) (a : Fin L → Bool) (i : Fin L) : Bool :=
  if h1 : i.val % 2 = t % 2 ∧ i.val + 1 < L then
    a i && a ⟨i.val + 1, h1.2⟩
  else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2 then
    a ⟨i.val - 1, by omega⟩ || a i
  else
    a i

/-- Iterate `oeBoolStep` for `t` steps starting from time `0`. -/
private def oeBoolSteps (L : ℕ) : ℕ → (Fin L → Bool) → (Fin L → Bool)
  | 0, a => a
  | t + 1, a => oeBoolStep L t (oeBoolSteps L t a)

/-- Number of `true` entries strictly to the right of `i`. -/
private def rightOnes {L : ℕ} (a : Fin L → Bool) (i : Fin L) : ℕ :=
  (Finset.univ.filter fun j : Fin L => i.val < j.val ∧ a j = true).card

/-- Cut-preservation lemma: if no active pair at step `t` straddles the cut at `m`
(`m = 0 ∨ m % 2 = t % 2`), then `oeBoolStep` preserves the count of `true` entries at indices
`≥ m`. -/
private theorem card_true_ge_oeBoolStep {L t : ℕ} (a : Fin L → Bool) (m : ℕ)
    (hm : m = 0 ∨ m % 2 = t % 2) :
    (Finset.univ.filter fun x : Fin L => m ≤ x.val ∧ oeBoolStep L t a x = true).card =
      (Finset.univ.filter fun x : Fin L => m ≤ x.val ∧ a x = true).card := by
  let φ : Fin L → Fin L := fun x =>
    if h1 : x.val % 2 = t % 2 ∧ x.val + 1 < L then
      if a x = true ∧ a ⟨x.val + 1, h1.2⟩ = false then ⟨x.val + 1, h1.2⟩ else x
    else if h2 : 0 < x.val ∧ (x.val - 1) % 2 = t % 2 then
      if a ⟨x.val - 1, by omega⟩ = true ∧ a x = false then ⟨x.val - 1, by omega⟩ else x
    else x
  have hφ_inv : ∀ x : Fin L, φ (φ x) = x := by
    intro x
    by_cases h1 : x.val % 2 = t % 2 ∧ x.val + 1 < L
    · by_cases ha1 : a x = true ∧ a ⟨x.val + 1, h1.2⟩ = false
      · have hfx : φ x = ⟨x.val + 1, h1.2⟩ := by simp [φ, h1, ha1]
        rw [hfx]
        have hn1 : ¬ ((x.val + 1) % 2 = t % 2 ∧ x.val + 1 + 1 < L) := by omega
        have hy2 : 0 < x.val + 1 ∧ (x.val + 1 - 1) % 2 = t % 2 := by omega
        have hpred : (⟨x.val + 1 - 1, by omega⟩ : Fin L) = x := Fin.ext (by dsimp only; omega)
        have hay2 : a ⟨x.val + 1 - 1, by omega⟩ = true ∧ a ⟨x.val + 1, h1.2⟩ = false := by
          rw [hpred]; exact ha1
        simp only [φ, hn1, dite_false, hy2, dite_true, hay2, and_self, ite_true]
        exact hpred
      · have hfx : φ x = x := by simp [φ, h1, ha1]
        rw [hfx, hfx]
    · by_cases h2 : 0 < x.val ∧ (x.val - 1) % 2 = t % 2
      · by_cases ha2 : a ⟨x.val - 1, by omega⟩ = true ∧ a x = false
        · have hfx : φ x = ⟨x.val - 1, by omega⟩ := by simp [φ, h1, h2, ha2]
          rw [hfx]
          have hy1 : (x.val - 1) % 2 = t % 2 ∧ x.val - 1 + 1 < L := by omega
          have hsucc : (⟨x.val - 1 + 1, hy1.2⟩ : Fin L) = x := Fin.ext (by dsimp only; omega)
          have hay1 : a ⟨x.val - 1, by omega⟩ = true ∧ a ⟨x.val - 1 + 1, hy1.2⟩ = false := by
            rw [hsucc]; exact ha2
          simp only [φ, hy1, dite_true, hay1, and_self, ite_true]
          exact hsucc
        · have hfx : φ x = x := by simp [φ, h1, h2, ha2]
          rw [hfx, hfx]
      · have hfx : φ x = x := by simp [φ, h1, h2]
        rw [hfx, hfx]
  have hφ_val : ∀ x : Fin L, oeBoolStep L t a x = a (φ x) := by
    intro x
    dsimp only [oeBoolStep, φ]
    split_ifs with h1 ha1 h2 ha2
    · cases hx : a x <;> cases hy : a ⟨x.val + 1, h1.2⟩ <;> simp_all
    · cases hx : a x <;> cases hy : a ⟨x.val + 1, h1.2⟩ <;> simp_all
    · cases hx : a ⟨x.val - 1, by omega⟩ <;> cases hy : a x <;> simp_all
    · cases hx : a ⟨x.val - 1, by omega⟩ <;> cases hy : a x <;> simp_all
    · rfl
  have hφ_ge : ∀ x : Fin L, m ≤ x.val → m ≤ (φ x).val := by
    intro x hx
    dsimp only [φ]
    split_ifs with h1 ha1 h2 ha2
    · dsimp; omega
    · exact hx
    · dsimp
      rcases hm with rfl | hm
      · omega
      · omega
    · exact hx
    · exact hx
  refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨hφ_ge x hx.1, ?_⟩
    rw [← hφ_val x]
    exact hx.2
  · intro x _ y _ hxy
    have := congrArg φ hxy
    rwa [hφ_inv x, hφ_inv y] at this
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨φ y, ?_, hφ_inv y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hφ_ge y hy.1, ?_⟩
    rw [hφ_val (φ y), hφ_inv y]
    exact hy.2

/-- Key invariant of odd-even transposition sort on `0/1` arrays. -/
private def OEInv {L : ℕ} (t : ℕ) (a : Fin L → Bool) : Prop :=
  ∀ i : Fin L, a i = true → i.val + rightOnes a i = L - 1 ∨ t ≤ i.val + 2 * rightOnes a i

private theorem rightOnes_eq_card_ge {L : ℕ} (a : Fin L → Bool) (i : Fin L) :
    rightOnes a i =
      (Finset.univ.filter fun x : Fin L => i.val + 1 ≤ x.val ∧ a x = true).card :=
  rfl

private theorem card_ge_split_succ {L : ℕ} (a : Fin L → Bool) (i : Fin L) (hi : i.val + 1 < L) :
    (Finset.univ.filter fun x : Fin L => i.val + 1 ≤ x.val ∧ a x = true).card =
      (if a ⟨i.val + 1, hi⟩ = true then 1 else 0) +
      (Finset.univ.filter fun x : Fin L => i.val + 2 ≤ x.val ∧ a x = true).card := by
  set S₁ := Finset.univ.filter fun x : Fin L => i.val + 1 ≤ x.val ∧ a x = true
  set S₂ := Finset.univ.filter fun x : Fin L => i.val + 2 ≤ x.val ∧ a x = true
  set p : Fin L := ⟨i.val + 1, hi⟩
  have hnot : p ∉ S₂ := by
    simp only [S₂, p, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  by_cases hp : a p = true
  · have hEq : S₁ = insert p S₂ := by
      ext x
      simp only [S₁, S₂, p, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      constructor
      · intro ⟨hx, ha⟩
        by_cases hxeq : x.val = i.val + 1
        · exact Or.inl hxeq
        · exact Or.inr ⟨by omega, ha⟩
      · rintro (hxeq | ⟨hx, ha⟩)
        · refine ⟨by omega, ?_⟩
          have : x = p := Fin.ext hxeq
          rwa [this]
        · exact ⟨by omega, ha⟩
    simp only [hp, ite_true, hEq, Finset.card_insert_of_notMem hnot, Nat.add_comm]
  · have hEq : S₁ = S₂ := by
      ext x
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hx, ha⟩
        refine ⟨?_, ha⟩
        by_contra hlt
        have hxeq : x = p := Fin.ext (by dsimp [p]; omega)
        rw [hxeq] at ha
        exact hp ha
      · intro ⟨hx, ha⟩
        exact ⟨by omega, ha⟩
    rw [ite_eq_right_iff.mpr (fun h => False.elim (hp h)), zero_add, hEq]

private theorem rightOnes_le {L : ℕ} (a : Fin L → Bool) (i : Fin L) :
    rightOnes a i ≤ L - 1 - i.val := by
  by_cases hzero : L - 1 - i.val = 0
  · have hemp : (Finset.univ.filter fun j : Fin L => i.val < j.val ∧ a j = true) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [rightOnes, hemp, Finset.card_empty, hzero]
  · have hpos : 0 < L - 1 - i.val := Nat.pos_of_ne_zero hzero
    let g : Fin L → Fin (L - 1 - i.val) := fun x =>
      if h : x.val - (i.val + 1) < L - 1 - i.val then ⟨x.val - (i.val + 1), h⟩
      else ⟨0, hpos⟩
    have hinj : Set.InjOn g (Finset.univ.filter fun j : Fin L => i.val < j.val ∧ a j = true) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hxlt : x.val - (i.val + 1) < L - 1 - i.val := by omega
      have hylt : y.val - (i.val + 1) < L - 1 - i.val := by omega
      simp only [g, hxlt, hylt, dite_true, Fin.mk.injEq] at hxy
      exact Fin.ext (by omega)
    calc
      rightOnes a i
          = ((Finset.univ.filter fun j : Fin L => i.val < j.val ∧ a j = true).image g).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin (L - 1 - i.val))).card := Finset.card_le_univ _
      _ = L - 1 - i.val := Fintype.card_fin _

private theorem OEInv_step {L t : ℕ} {a : Fin L → Bool} (hinv : OEInv t a) :
    OEInv (t + 1) (oeBoolStep L t a) := by
  intro j hj
  set a' := oeBoolStep L t a
  by_cases h1 : j.val % 2 = t % 2 ∧ j.val + 1 < L
  · -- Case A: `j` is left endpoint of an active pair `(j, j + 1)`.
    have hj_eq : a' j = (a j && a ⟨j.val + 1, h1.2⟩) := by
      simp [a', oeBoolStep, h1]
    rw [hj_eq, Bool.and_eq_true] at hj
    have hjp1 : a' ⟨j.val + 1, h1.2⟩ = true := by
      have hnot : ¬ ((j.val + 1) % 2 = t % 2 ∧ j.val + 1 + 1 < L) := by omega
      have h2 : 0 < j.val + 1 ∧ (j.val + 1 - 1) % 2 = t % 2 := by omega
      simp only [a', oeBoolStep, hnot, dite_false, h2, and_self, dite_true, hj.2, Bool.or_true]
    have hcut : (j.val + 2) % 2 = t % 2 := by omega
    have hcard_ge2 := card_true_ge_oeBoolStep a (j.val + 2) (Or.inr hcut)
    have hr_eq : rightOnes a' j = rightOnes a j := by
      rw [rightOnes_eq_card_ge, rightOnes_eq_card_ge,
        card_ge_split_succ a' j h1.2, card_ge_split_succ a j h1.2]
      simp only [hjp1, hj.2, ite_true]
      exact congrArg (1 + ·) hcard_ge2
    have hr_succ : rightOnes a j = 1 + rightOnes a ⟨j.val + 1, h1.2⟩ := by
      rw [rightOnes_eq_card_ge, card_ge_split_succ a j h1.2]
      simp only [hj.2, ite_true, rightOnes_eq_card_ge]
    rcases hinv ⟨j.val + 1, h1.2⟩ hj.2 with hsat | hbound
    · left; dsimp at hsat; omega
    · right; dsimp at hbound; omega
  · by_cases h2 : 0 < j.val ∧ (j.val - 1) % 2 = t % 2
    · -- Case B: `j` is right endpoint of an active pair `(j - 1, j)`.
      have hj_eq : a' j = (a ⟨j.val - 1, by omega⟩ || a j) := by
        simp [a', oeBoolStep, h1, h2]
      rw [hj_eq, Bool.or_eq_true] at hj
      have hcut : (j.val + 1) % 2 = t % 2 := by omega
      have hr_eq : rightOnes a' j = rightOnes a j := by
        rw [rightOnes_eq_card_ge, rightOnes_eq_card_ge]
        exact card_true_ge_oeBoolStep a (j.val + 1) (Or.inr hcut)
      by_cases haj : a j = true
      · -- Subcase B2: `a j = true` stayed put; parity gives strict slack.
        rcases hinv j haj with hsat | hbound
        · left; omega
        · right; omega
      · -- Subcase B1: `a (j - 1) = true`, `a j = false` moved right into `j`.
        have haprev : a ⟨j.val - 1, by omega⟩ = true := by
          rcases hj with h | h
          · exact h
          · exact False.elim (haj h)
        have hr_prev : rightOnes a ⟨j.val - 1, by omega⟩ = rightOnes a j := by
          have hlt : (⟨j.val - 1, by omega⟩ : Fin L).val + 1 < L := by dsimp; omega
          rw [rightOnes_eq_card_ge, card_ge_split_succ a ⟨j.val - 1, by omega⟩ hlt]
          have hjeq : (⟨(⟨j.val - 1, by omega⟩ : Fin L).val + 1, hlt⟩ : Fin L) = j :=
            Fin.ext (by dsimp; omega)
          have h12 : (⟨j.val - 1, by omega⟩ : Fin L).val + 2 = j.val + 1 := by dsimp; omega
          rw [hjeq, ite_eq_right_iff.mpr (fun h => False.elim (haj h)), zero_add,
            rightOnes_eq_card_ge]
          simp only [h12]
        have hle := rightOnes_le a j
        rcases hinv ⟨j.val - 1, by omega⟩ haprev with hsat | hbound
        · dsimp at hsat; omega
        · right; dsimp at hbound; omega
    · -- Case C: `j` is unpaired at step `t`.
      have hj_eq : a' j = a j := by simp [a', oeBoolStep, h1, h2]
      rw [hj_eq] at hj
      by_cases hlast : j.val + 1 = L
      · left
        have hr0 : rightOnes a' j = 0 := by
          have hemp : (Finset.univ.filter fun x : Fin L => j.val < x.val ∧ a' x = true) = ∅ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            omega
          rw [rightOnes, hemp, Finset.card_empty]
        omega
      · have hj0 : j.val = 0 ∧ t % 2 = 1 := by omega
        have hcut : (j.val + 1) % 2 = t % 2 := by omega
        have hr_eq : rightOnes a' j = rightOnes a j := by
          rw [rightOnes_eq_card_ge, rightOnes_eq_card_ge]
          exact card_true_ge_oeBoolStep a (j.val + 1) (Or.inr hcut)
        rcases hinv j hj with hsat | hbound
        · left; omega
        · right; omega

private theorem OEInv_oeBoolSteps {L : ℕ} (a : Fin L → Bool) :
    ∀ t : ℕ, OEInv t (oeBoolSteps L t a)
  | 0 => fun _ _ => Or.inr (Nat.zero_le _)
  | t + 1 => OEInv_step (OEInv_oeBoolSteps a t)

private theorem monotone_oeBoolSteps_two_mul {L : ℕ} (a : Fin L → Bool) :
    Monotone (oeBoolSteps L (2 * L) a) := by
  have hinv := OEInv_oeBoolSteps a (2 * L)
  set b := oeBoolSteps L (2 * L) a
  intro i j hij
  by_cases hi : b i = true
  · have hsat : i.val + rightOnes b i = L - 1 := by
      rcases hinv i hi with h | h
      · exact h
      · have hle := rightOnes_le b i
        omega
    by_cases heq : i = j
    · subst heq; exact le_rfl
    · have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h => heq (Fin.ext h))
      have hj : b j = true := by
        by_contra hbj
        let T := Finset.univ.filter fun x : Fin L => i.val < x.val
        let S := Finset.univ.filter fun x : Fin L => i.val < x.val ∧ b x = true
        have hsub : S ⊂ T := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => by
            simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.1, ?_⟩
          intro hEq
          have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
          rw [← hEq] at hjT
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjT
          exact hbj hjT.2
        have hTcard : T.card ≤ L - 1 - i.val := by
          simpa [T, rightOnes] using rightOnes_le (fun _ => true) i
        have hScard : S.card < T.card := Finset.card_lt_card hsub
        have hSeq : S.card = rightOnes b i := rfl
        omega
      simp [hi, hj]
  · cases hbi : b i
    · exact Bool.false_le _
    · exact False.elim (hi hbi)

/-- A monotone bijection `Fin L → Fin L` is the identity. -/
private theorem monotone_bijective_fin_eq_id {L : ℕ} {f : Fin L → Fin L}
    (hmono : Monotone f) (hbij : Function.Bijective f) : ∀ i : Fin L, f i = i := by
  suffices h : ∀ k (hk : k < L), (f ⟨k, hk⟩).val = k by
    intro i
    exact Fin.ext (h i.val i.isLt)
  intro k
  induction k with
  | zero =>
    intro h0
    obtain ⟨j, hj⟩ := hbij.2 ⟨0, h0⟩
    have hle : f ⟨0, h0⟩ ≤ f j := hmono (Nat.zero_le j.val)
    rw [hj] at hle
    exact Nat.eq_zero_of_le_zero hle
  | succ k ih =>
    intro hk
    have hk' : k < L := by omega
    have hprev := ih hk'
    have hlt_prev : (f ⟨k, hk'⟩).val < (f ⟨k + 1, hk⟩).val := by
      have hle : f ⟨k, hk'⟩ ≤ f ⟨k + 1, hk⟩ := hmono (Nat.le_succ k)
      have hne : f ⟨k, hk'⟩ ≠ f ⟨k + 1, hk⟩ := fun h => by
        have := hbij.1 h
        simp only [Fin.mk.injEq] at this
        omega
      exact lt_of_le_of_ne hle (fun h => hne (Fin.ext h))
    obtain ⟨j, hj⟩ := hbij.2 ⟨k + 1, hk⟩
    have hjge : k + 1 ≤ j.val := by
      by_contra hlt
      have hle : f j ≤ f ⟨k, hk'⟩ := hmono (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt))
      have hval : (f j).val ≤ k := by
        have : (f j).val ≤ (f ⟨k, hk'⟩).val := hle
        omega
      rw [hj] at hval
      dsimp only at hval
      omega
    have hle : f ⟨k + 1, hk⟩ ≤ f j := hmono hjge
    rw [hj] at hle
    have hval : (f ⟨k + 1, hk⟩).val ≤ k + 1 := hle
    omega

/-- Direction of a single oblivious 1-D nearest-neighbor transfer. -/
private inductive Step1D : Type
  | stay
  | readNext
  | readPrev
  deriving DecidableEq

/-- Simultaneous construction of the odd-even routing trace `(arr, cumPerm)` for a permutation
`σ : Equiv.Perm (Fin L)`: at time `t`, `arr t i = σ (cumPerm t i)` and each step only swaps
adjacent pairs `(k, k + 1)` with `k % 2 = t % 2`. -/
private def oeStepSwap {L : ℕ} (t : ℕ) (arr : Fin L → Fin L) (i : Fin L) : Fin L :=
  if h1 : i.val % 2 = t % 2 ∧ i.val + 1 < L then
    if (arr ⟨i.val + 1, h1.2⟩).val < (arr i).val then ⟨i.val + 1, h1.2⟩ else i
  else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2 then
    if (arr i).val < (arr ⟨i.val - 1, by omega⟩).val then ⟨i.val - 1, by omega⟩ else i
  else i

private theorem oeStepSwap_invol {L : ℕ} (t : ℕ) (arr : Fin L → Fin L) (i : Fin L) :
    oeStepSwap t arr (oeStepSwap t arr i) = i := by
  by_cases h1 : i.val % 2 = t % 2 ∧ i.val + 1 < L
  · by_cases hc1 : (arr ⟨i.val + 1, h1.2⟩).val < (arr i).val
    · have hfx : oeStepSwap t arr i = ⟨i.val + 1, h1.2⟩ := by simp [oeStepSwap, h1, hc1]
      rw [hfx]
      have hn1 : ¬ ((i.val + 1) % 2 = t % 2 ∧ i.val + 1 + 1 < L) := by omega
      have hy2 : 0 < i.val + 1 ∧ (i.val + 1 - 1) % 2 = t % 2 := by omega
      have hpred : (⟨i.val + 1 - 1, by omega⟩ : Fin L) = i := Fin.ext (by dsimp only; omega)
      have hcy2 : (arr ⟨i.val + 1, h1.2⟩).val < (arr ⟨i.val + 1 - 1, by omega⟩).val := by
        rw [hpred]; exact hc1
      simp only [oeStepSwap, hn1, dite_false, hy2, and_self, dite_true, hcy2, ite_true]
      exact hpred
    · have hfx : oeStepSwap t arr i = i := by simp [oeStepSwap, h1, hc1]
      rw [hfx, hfx]
  · by_cases h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2
    · by_cases hc2 : (arr i).val < (arr ⟨i.val - 1, by omega⟩).val
      · have hfx : oeStepSwap t arr i = ⟨i.val - 1, by omega⟩ := by simp [oeStepSwap, h1, h2, hc2]
        rw [hfx]
        have hy1 : (i.val - 1) % 2 = t % 2 ∧ i.val - 1 + 1 < L := by omega
        have hsucc : (⟨i.val - 1 + 1, hy1.2⟩ : Fin L) = i := Fin.ext (by dsimp only; omega)
        have hcy1 : (arr ⟨i.val - 1 + 1, hy1.2⟩).val < (arr ⟨i.val - 1, by omega⟩).val := by
          rw [hsucc]; exact hc2
        simp only [oeStepSwap, hy1, and_self, dite_true, hcy1, ite_true]
        exact hsucc
      · have hfx : oeStepSwap t arr i = i := by simp [oeStepSwap, h1, h2, hc2]
        rw [hfx, hfx]
    · have hfx : oeStepSwap t arr i = i := by simp [oeStepSwap, h1, h2]
      rw [hfx, hfx]

private def oeStepPerm {L : ℕ} (t : ℕ) (arr : Fin L → Fin L) : Equiv.Perm (Fin L) where
  toFun := oeStepSwap t arr
  invFun := oeStepSwap t arr
  left_inv := oeStepSwap_invol t arr
  right_inv := oeStepSwap_invol t arr

private def oeStepDir {L : ℕ} (t : ℕ) (arr : Fin L → Fin L) (i : Fin L) : Step1D :=
  if h1 : i.val % 2 = t % 2 ∧ i.val + 1 < L then
    if (arr ⟨i.val + 1, h1.2⟩).val < (arr i).val then .readNext else .stay
  else if h2 : 0 < i.val ∧ (i.val - 1) % 2 = t % 2 then
    if (arr i).val < (arr ⟨i.val - 1, by omega⟩).val then .readPrev else .stay
  else .stay

private def oeTrace {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    ℕ → (Fin L → Fin L) × Equiv.Perm (Fin L)
  | 0 => (fun i => σ i, Equiv.refl (Fin L))
  | t + 1 =>
    let prev := oeTrace σ t
    let p := oeStepPerm t prev.1
    (fun i => prev.1 (p i), p.trans prev.2)

private theorem oeTrace_fst_eq {L : ℕ} (σ : Equiv.Perm (Fin L)) :
    ∀ t i, (oeTrace σ t).1 i = σ ((oeTrace σ t).2 i)
  | 0, _ => rfl
  | t + 1, i => oeTrace_fst_eq σ t (oeStepPerm t (oeTrace σ t).1 i)

private theorem oeTrace_threshold {L : ℕ} (σ : Equiv.Perm (Fin L)) (k : ℕ) :
    ∀ t i, decide (k ≤ ((oeTrace σ t).1 i).val) =
      oeBoolSteps L t (fun j => decide (k ≤ (σ j).val)) i
  | 0, _ => rfl
  | t + 1, i => by
    change decide (k ≤ ((oeTrace σ t).1 (oeStepSwap t (oeTrace σ t).1 i)).val) =
      oeBoolStep L t (oeBoolSteps L t (fun j => decide (k ≤ (σ j).val))) i
    have ih : ∀ j, oeBoolSteps L t (fun x => decide (k ≤ (σ x).val)) j =
        decide (k ≤ ((oeTrace σ t).1 j).val) := fun j => (oeTrace_threshold σ k t j).symm
    dsimp only [oeStepSwap, oeBoolStep]
    split_ifs with h1 hc1 h2 hc2
    · rw [ih i, ih ⟨i.val + 1, h1.2⟩]
      by_cases ha : k ≤ ((oeTrace σ t).1 ⟨i.val + 1, h1.2⟩).val <;>
        by_cases hb : k ≤ ((oeTrace σ t).1 i).val <;> simp [ha, hb]
      omega
    · rw [ih i, ih ⟨i.val + 1, h1.2⟩]
      by_cases ha : k ≤ ((oeTrace σ t).1 ⟨i.val + 1, h1.2⟩).val <;>
        by_cases hb : k ≤ ((oeTrace σ t).1 i).val <;> simp [ha, hb]
      omega
    · rw [ih ⟨i.val - 1, by omega⟩, ih i]
      by_cases ha : k ≤ ((oeTrace σ t).1 ⟨i.val - 1, by omega⟩).val <;>
        by_cases hb : k ≤ ((oeTrace σ t).1 i).val <;> simp [ha, hb]
      omega
    · rw [ih ⟨i.val - 1, by omega⟩, ih i]
      by_cases ha : k ≤ ((oeTrace σ t).1 ⟨i.val - 1, by omega⟩).val <;>
        by_cases hb : k ≤ ((oeTrace σ t).1 i).val <;> simp [ha, hb]
      omega
    · rw [ih i]

private theorem oeTrace_two_mul_snd {L : ℕ} (σ : Equiv.Perm (Fin L)) (i : Fin L) :
    (oeTrace σ (2 * L)).2 i = σ.symm i := by
  have hmono : Monotone (oeTrace σ (2 * L)).1 := by
    intro a b hab
    by_contra hlt
    have hlt' : ((oeTrace σ (2 * L)).1 b).val < ((oeTrace σ (2 * L)).1 a).val :=
      Nat.lt_of_not_ge hlt
    set k := ((oeTrace σ (2 * L)).1 a).val
    have hm := monotone_oeBoolSteps_two_mul (fun j => decide (k ≤ (σ j).val)) hab
    rw [← oeTrace_threshold σ k (2 * L) a, ← oeTrace_threshold σ k (2 * L) b] at hm
    have ha : decide (k ≤ ((oeTrace σ (2 * L)).1 a).val) = true := by simp [k]
    have hb : decide (k ≤ ((oeTrace σ (2 * L)).1 b).val) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [ha, hb] at hm
    exact absurd hm (by decide)
  have hbij : Function.Bijective (oeTrace σ (2 * L)).1 := by
    have hfun : (oeTrace σ (2 * L)).1 = fun x => σ ((oeTrace σ (2 * L)).2 x) :=
      funext (oeTrace_fst_eq σ (2 * L))
    rw [hfun]
    exact σ.bijective.comp (oeTrace σ (2 * L)).2.bijective
  have hid := monotone_bijective_fin_eq_id hmono hbij i
  rw [oeTrace_fst_eq σ (2 * L) i] at hid
  exact σ.injective (by simpa using hid)

/-! ### Kőnig Edge Coloring and 3-Phase / 7-Phase Permutation Factorization -/

/-- Kőnig's edge coloring for `d`-regular finite bipartite multigraphs via Hall's marriage
theorem. -/
private theorem regular_bipartite_edge_coloring (A : ℕ) :
    ∀ (d : ℕ) {E : Type} [Fintype E] (src dst : E → Fin A),
      (∀ u : Fin A, (Finset.univ.filter fun e : E => src e = u).card = d) →
      (∀ v : Fin A, (Finset.univ.filter fun e : E => dst e = v).card = d) →
      ∃ col : E → Fin d,
        (∀ u : Fin A, Function.Bijective (fun e : {e : E // src e = u} => col e.1)) ∧
        (∀ v : Fin A, Function.Bijective (fun e : {e : E // dst e = v} => col e.1))
  | 0, E, _, src, _, hsrc, _ => by
    have hemp : IsEmpty E := ⟨fun e => by
      have h0 := hsrc (src e)
      have hmem : e ∈ Finset.univ.filter (fun x : E => src x = src e) := by simp
      have hpos := Finset.card_pos.mpr ⟨e, hmem⟩
      omega⟩
    exact ⟨fun e => hemp.elim e, fun _ => ⟨fun e => hemp.elim e.1, fun i => Fin.elim0 i⟩,
      fun _ => ⟨fun e => hemp.elim e.1, fun i => Fin.elim0 i⟩⟩
  | d + 1, E, _, src, dst, hsrc, hdst => by
    classical
    let t : Fin A → Finset (Fin A) := fun u =>
      (Finset.univ.filter fun e : E => src e = u).image dst
    have hHall : ∀ s : Finset (Fin A), s.card ≤ (s.biUnion t).card := by
      intro s
      let Es := Finset.univ.filter fun e : E => src e ∈ s
      have hL : Es.card = s.card * (d + 1) := by
        have hEq : Es = s.biUnion (fun u => Finset.univ.filter fun e : E => src e = u) := by
          ext e; simp [Es]
        rw [hEq, Finset.card_biUnion]
        · simp only [hsrc, Finset.sum_const, smul_eq_mul]
        · intro u _ v _ huv
          rw [Function.onFun, Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
          exact huv (he1.symm.trans he2)
      have hsub : Es ⊆
          (s.biUnion t).biUnion (fun v => Finset.univ.filter fun e : E => dst e = v) := by
        intro e he
        simp only [Es, Finset.mem_filter, Finset.mem_univ, true_and] at he
        refine Finset.mem_biUnion.mpr ⟨dst e, ?_, by simp⟩
        refine Finset.mem_biUnion.mpr ⟨src e, he, ?_⟩
        exact Finset.mem_image.mpr ⟨e, by simp, rfl⟩
      have hR : ((s.biUnion t).biUnion (fun v => Finset.univ.filter fun e : E => dst e = v)).card ≤
          (s.biUnion t).card * (d + 1) := by
        calc
          ((s.biUnion t).biUnion (fun v => Finset.univ.filter fun e : E => dst e = v)).card
              ≤ ∑ v ∈ s.biUnion t, (Finset.univ.filter fun e : E => dst e = v).card :=
                Finset.card_biUnion_le
          _ = (s.biUnion t).card * (d + 1) := by
                simp only [hdst, Finset.sum_const, smul_eq_mul]
      have hle : s.card * (d + 1) ≤ (s.biUnion t).card * (d + 1) :=
        hL ▸ (Finset.card_le_card hsub).trans hR
      exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos d)
    obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
    have hf_bij : Function.Bijective f := (Finite.injective_iff_bijective).mp hf_inj
    have hex : ∀ u : Fin A, ∃ e : E, src e = u ∧ dst e = f u := fun u => by
      obtain ⟨e, he, hde⟩ := Finset.mem_image.mp (hf_mem u)
      exact ⟨e, (Finset.mem_filter.mp he).2, hde⟩
    let m : Fin A → E := fun u => Classical.choose (hex u)
    have hm_src : ∀ u : Fin A, src (m u) = u := fun u => (Classical.choose_spec (hex u)).1
    have hm_dst : ∀ u : Fin A, dst (m u) = f u := fun u => (Classical.choose_spec (hex u)).2
    let M : Finset E := Finset.univ.image m
    let E' := {e : E // e ∉ M}
    have hsrc' : ∀ u : Fin A, (Finset.univ.filter fun e : E' => src e.1 = u).card = d := by
      intro u
      let Su := Finset.univ.filter fun e : E => src e = u
      have hmu : m u ∈ Su := by simp [Su, hm_src]
      have hEq : (Finset.univ.filter fun e : E' => src e.1 = u).card = (Su.erase (m u)).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          refine Finset.mem_erase.mpr ⟨?_, by simp [Su, he]⟩
          intro hEqm
          exact e.2 (hEqm ▸ Finset.mem_image_of_mem m (Finset.mem_univ u))
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro e he
          obtain ⟨hne, heS⟩ := Finset.mem_erase.mp he
          simp only [Su, Finset.mem_filter, Finset.mem_univ, true_and] at heS
          have hnotM : e ∉ M := by
            intro hM
            obtain ⟨u', _, hu'⟩ := Finset.mem_image.mp hM
            have hu_eq : u' = u := by rw [← hm_src u', hu', heS]
            exact hne (hu_eq ▸ hu'.symm)
          exact ⟨⟨e, hnotM⟩, by simp [heS], rfl⟩
      rw [hEq, Finset.card_erase_of_mem hmu, hsrc u]
      omega
    have hdst' : ∀ v : Fin A, (Finset.univ.filter fun e : E' => dst e.1 = v).card = d := by
      intro v
      obtain ⟨u, hu⟩ := hf_bij.2 v
      let Tv := Finset.univ.filter fun e : E => dst e = v
      have hmu : m u ∈ Tv := by simp [Tv, hm_dst, hu]
      have hEq : (Finset.univ.filter fun e : E' => dst e.1 = v).card = (Tv.erase (m u)).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
          refine Finset.mem_erase.mpr ⟨?_, by simp [Tv, he]⟩
          intro hEqm
          exact e.2 (hEqm ▸ Finset.mem_image_of_mem m (Finset.mem_univ u))
        · intro e₁ _ e₂ _ h; exact Subtype.ext h
        · intro e he
          obtain ⟨hne, heT⟩ := Finset.mem_erase.mp he
          simp only [Tv, Finset.mem_filter, Finset.mem_univ, true_and] at heT
          have hnotM : e ∉ M := by
            intro hM
            obtain ⟨u', _, hu'⟩ := Finset.mem_image.mp hM
            have hfu : f u' = f u := by rw [← hm_dst u', hu', heT, hu]
            have hu_eq : u' = u := hf_inj hfu
            exact hne (hu_eq ▸ hu'.symm)
          exact ⟨⟨e, hnotM⟩, by simp [heT], rfl⟩
      rw [hEq, Finset.card_erase_of_mem hmu, hdst v]
      omega
    obtain ⟨col', hcol'_src, hcol'_dst⟩ :=
      regular_bipartite_edge_coloring A d (E := E') (fun e => src e.1) (fun e => dst e.1)
        hsrc' hdst'
    let col : E → Fin (d + 1) := fun e =>
      if h : e ∈ M then Fin.last d else (col' ⟨e, h⟩).castSucc
    refine ⟨col, ?_, ?_⟩
    · intro u
      constructor
      · intro e₁ e₂ hEq
        dsimp only [col] at hEq
        by_cases h1 : e₁.1 ∈ M <;> by_cases h2 : e₂.1 ∈ M
        · obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp h1
          obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp h2
          have : u₁ = u := by rw [← hm_src u₁, hu₁, e₁.2]
          have : u₂ = u := by rw [← hm_src u₂, hu₂, e₂.2]
          exact Subtype.ext (by subst_vars; rw [← hu₁, ← hu₂])
        · simp only [h1, h2, dite_true, dite_false] at hEq
          exact False.elim ((Fin.castSucc_lt_last _).ne hEq.symm)
        · simp only [h1, h2, dite_true, dite_false] at hEq
          exact False.elim ((Fin.castSucc_lt_last _).ne hEq)
        · simp only [h1, h2, dite_false] at hEq
          have h' := Fin.castSucc_injective d hEq
          have hsub := (hcol'_src u).1 (a₁ := ⟨⟨e₁.1, h1⟩, e₁.2⟩) (a₂ := ⟨⟨e₂.1, h2⟩, e₂.2⟩) h'
          exact Subtype.ext (congrArg (fun x => x.1.1) hsub)
      · intro c
        refine Fin.lastCases ?_ ?_ c
        · refine ⟨⟨m u, hm_src u⟩, ?_⟩
          simp [col, M]
        · intro c'
          obtain ⟨⟨⟨e, heM⟩, heu⟩, hc'⟩ := (hcol'_src u).2 c'
          refine ⟨⟨e, heu⟩, ?_⟩
          simp [col, heM, hc']
    · intro v
      obtain ⟨u, hu⟩ := hf_bij.2 v
      constructor
      · intro e₁ e₂ hEq
        dsimp only [col] at hEq
        by_cases h1 : e₁.1 ∈ M <;> by_cases h2 : e₂.1 ∈ M
        · obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp h1
          obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp h2
          have h1' : u₁ = u := hf_inj (by rw [← hm_dst u₁, hu₁, e₁.2, hu])
          have h2' : u₂ = u := hf_inj (by rw [← hm_dst u₂, hu₂, e₂.2, hu])
          exact Subtype.ext (by subst h1' h2'; rw [← hu₁, ← hu₂])
        · simp only [h1, h2, dite_true, dite_false] at hEq
          exact False.elim ((Fin.castSucc_lt_last _).ne hEq.symm)
        · simp only [h1, h2, dite_true, dite_false] at hEq
          exact False.elim ((Fin.castSucc_lt_last _).ne hEq)
        · simp only [h1, h2, dite_false] at hEq
          have h' := Fin.castSucc_injective d hEq
          have hsub := (hcol'_dst v).1 (a₁ := ⟨⟨e₁.1, h1⟩, e₁.2⟩) (a₂ := ⟨⟨e₂.1, h2⟩, e₂.2⟩) h'
          exact Subtype.ext (congrArg (fun x => x.1.1) hsub)
      · intro c
        refine Fin.lastCases ?_ ?_ c
        · refine ⟨⟨m u, by rw [hm_dst, hu]⟩, ?_⟩
          simp [col, M]
        · intro c'
          obtain ⟨⟨⟨e, heM⟩, hev⟩, hc'⟩ := (hcol'_dst v).2 c'
          refine ⟨⟨e, hev⟩, ?_⟩
          simp [col, heM, hc']

/-- 3-phase factorization of any permutation on `Fin A × Fin B` into axis-aligned permutations
(along `B`, then along `A`, then along `B`). -/
private theorem perm_prod_decomp (A B : ℕ) (π : Equiv.Perm (Fin A × Fin B)) :
    ∃ (f₁ : Fin A → Equiv.Perm (Fin B)) (f₂ : Fin B → Equiv.Perm (Fin A))
      (f₃ : Fin A → Equiv.Perm (Fin B)),
      ∀ a b,
        let b₁ := f₁ a b
        let a₂ := f₂ b₁ a
        let b₃ := f₃ a₂ b₁
        (a₂, b₃) = π (a, b) := by
  have hsrc : ∀ u : Fin A, (Finset.univ.filter fun e : Fin A × Fin B => e.1 = u).card = B := by
    intro u
    have hEq : (Finset.univ.filter fun e : Fin A × Fin B => e.1 = u).card =
        (Finset.univ : Finset (Fin B)).card := by
      refine Finset.card_bij (fun e _ => e.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro e₁ he₁ e₂ he₂ h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        exact Prod.ext (he₁.trans he₂.symm) h2
      · intro b _
        exact ⟨(u, b), by simp, rfl⟩
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  have hdst : ∀ v : Fin A,
      (Finset.univ.filter fun e : Fin A × Fin B => (π e).1 = v).card = B := by
    intro v
    have hEq : (Finset.univ.filter fun e : Fin A × Fin B => (π e).1 = v).card =
        (Finset.univ : Finset (Fin B)).card := by
      refine Finset.card_bij (fun e _ => (π e).2) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro e₁ he₁ e₂ he₂ h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
        exact π.injective (Prod.ext (he₁.trans he₂.symm) h2)
      · intro b _
        exact ⟨π.symm (v, b), by simp, by simp⟩
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  obtain ⟨col, hcol_src, hcol_dst⟩ :=
    regular_bipartite_edge_coloring A B (E := Fin A × Fin B) Prod.fst (fun e => (π e).1) hsrc hdst
  have hf1_bij : ∀ a : Fin A, Function.Bijective (fun b : Fin B => col (a, b)) := fun a => by
    constructor
    · intro b₁ b₂ h
      have hsub := (hcol_src a).1 (a₁ := ⟨(a, b₁), rfl⟩) (a₂ := ⟨(a, b₂), rfl⟩) h
      exact congrArg (fun x => x.1.2) hsub
    · intro c
      obtain ⟨⟨⟨a', b⟩, ha'⟩, hc⟩ := (hcol_src a).2 c
      dsimp at ha'
      subst ha'
      exact ⟨b, hc⟩
  let f₁ : Fin A → Equiv.Perm (Fin B) := fun a => Equiv.ofBijective _ (hf1_bij a)
  have hf2_bij : ∀ c : Fin B,
      Function.Bijective (fun a : Fin A => (π (a, (f₁ a).symm c)).1) := fun c => by
    refine (Finite.injective_iff_bijective).mp ?_
    intro a₁ a₂ h
    set e₁ : Fin A × Fin B := (a₁, (f₁ a₁).symm c)
    set e₂ : Fin A × Fin B := (a₂, (f₁ a₂).symm c)
    have hc1 : col e₁ = c := (f₁ a₁).apply_symm_apply c
    have hc2 : col e₂ = c := (f₁ a₂).apply_symm_apply c
    have hsub := (hcol_dst (π e₁).1).1 (a₁ := ⟨e₁, rfl⟩) (a₂ := ⟨e₂, h.symm⟩) (hc1.trans hc2.symm)
    exact congrArg (fun x => x.1.1) hsub
  let f₂ : Fin B → Equiv.Perm (Fin A) := fun c => Equiv.ofBijective _ (hf2_bij c)
  have hg3_bij : ∀ a' : Fin A,
      Function.Bijective (fun b' : Fin B => col (π.symm (a', b'))) := fun a' => by
    constructor
    · intro b₁ b₂ h
      have h1 : (π (π.symm (a', b₁))).1 = a' := by simp
      have h2 : (π (π.symm (a', b₂))).1 = a' := by simp
      have hsub := (hcol_dst a').1 (a₁ := ⟨π.symm (a', b₁), h1⟩)
        (a₂ := ⟨π.symm (a', b₂), h2⟩) h
      have hp : π.symm (a', b₁) = π.symm (a', b₂) := congrArg Subtype.val hsub
      exact congrArg Prod.snd (π.symm.injective hp)
    · intro c
      obtain ⟨⟨e, he⟩, hc⟩ := (hcol_dst a').2 c
      refine ⟨(π e).2, ?_⟩
      change col (π.symm (a', (π e).2)) = c
      rw [show (a', (π e).2) = π e from Prod.ext he.symm rfl, Equiv.symm_apply_apply]
      exact hc
  let f₃ : Fin A → Equiv.Perm (Fin B) := fun a' => (Equiv.ofBijective _ (hg3_bij a')).symm
  refine ⟨f₁, f₂, f₃, fun a b => ?_⟩
  have hb1 : (f₁ a).symm (f₁ a b) = b := (f₁ a).symm_apply_apply b
  have ha2 : f₂ (f₁ a b) a = (π (a, b)).1 := by
    change (π (a, (f₁ a).symm (f₁ a b))).1 = (π (a, b)).1
    rw [hb1]
  have hb3 : f₃ (f₂ (f₁ a b) a) (f₁ a b) = (π (a, b)).2 := by
    rw [ha2]
    apply (Equiv.ofBijective _ (hg3_bij (π (a, b)).1)).injective
    dsimp only [f₃]
    rw [Equiv.apply_symm_apply]
    change f₁ a b = col (π.symm ((π (a, b)).1, (π (a, b)).2))
    rw [Prod.mk.eta, Equiv.symm_apply_apply]
    rfl
  exact Prod.ext ha2 hb3

/-! ### Axis-Aligned 1-D Routing and 7-Phase 3-D Routing (`14 * L` Steps) -/

/-- Coordinate axis of a 3-D mesh. -/
private inductive Axis3D : Type
  | axX
  | axY
  | axZ
  deriving DecidableEq

/-- Apply a family of 1-D permutations along the chosen axis of `Coord3D L`. -/
private def axisPerm {L : ℕ} (ax : Axis3D) (σ : Fin L × Fin L → Equiv.Perm (Fin L)) :
    Equiv.Perm (Coord3D L) :=
  match ax with
  | .axX =>
    { toFun := fun p => (σ (p.2.1, p.2.2) p.1, p.2.1, p.2.2)
      invFun := fun p => ((σ (p.2.1, p.2.2)).symm p.1, p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  | .axY =>
    { toFun := fun p => (p.1, σ (p.1, p.2.2) p.2.1, p.2.2)
      invFun := fun p => (p.1, (σ (p.1, p.2.2)).symm p.2.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  | .axZ =>
    { toFun := fun p => (p.1, p.2.1, σ (p.1, p.2.1) p.2.2)
      invFun := fun p => (p.1, p.2.1, (σ (p.1, p.2.1)).symm p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

private def axisCoord {L : ℕ} (ax : Axis3D) (p : Coord3D L) : Fin L :=
  match ax with
  | .axX => p.1
  | .axY => p.2.1
  | .axZ => p.2.2

private def axisFiber {L : ℕ} (ax : Axis3D) (p : Coord3D L) : Fin L × Fin L :=
  match ax with
  | .axX => (p.2.1, p.2.2)
  | .axY => (p.1, p.2.2)
  | .axZ => (p.1, p.2.1)

private def axisSet {L : ℕ} (ax : Axis3D) (p : Coord3D L) (k : Fin L) : Coord3D L :=
  match ax with
  | .axX => (k, p.2.1, p.2.2)
  | .axY => (p.1, k, p.2.2)
  | .axZ => (p.1, p.2.1, k)

private def axisNextDir : Axis3D → Dir3D
  | .axX => .xp
  | .axY => .yp
  | .axZ => .zp

private def axisPrevDir : Axis3D → Dir3D
  | .axX => .xm
  | .axY => .ym
  | .axZ => .zm

private theorem neighbor3D_axisNext {L : ℕ} (ax : Axis3D) (p : Coord3D L)
    (h : (axisCoord ax p).val + 1 < L) :
    neighbor3D p (axisNextDir ax) = some (axisSet ax p ⟨(axisCoord ax p).val + 1, h⟩) := by
  cases ax <;> dsimp only [axisCoord, axisNextDir, axisSet] at h ⊢ <;> simp [h]

private theorem neighbor3D_axisPrev {L : ℕ} (ax : Axis3D) (p : Coord3D L)
    (h : 0 < (axisCoord ax p).val) :
    neighbor3D p (axisPrevDir ax) = some (axisSet ax p ⟨(axisCoord ax p).val - 1, by omega⟩) := by
  cases ax <;> dsimp only [axisCoord, axisPrevDir, axisSet] at h ⊢ <;> simp [h]

/-- Direction read by processor `p` at step `t` when executing `oeTrace` along axis `ax`. -/
private def axisStepDir {L : ℕ} (ax : Axis3D) (σ : Fin L × Fin L → Equiv.Perm (Fin L))
    (t : ℕ) (p : Coord3D L) : Step1D :=
  oeStepDir t (oeTrace (σ (axisFiber ax p)) t).1 (axisCoord ax p)

/-- Source register location for reading register `r` along `axisStepDir`. -/
private def axisStepSrc {L R : ℕ} (ax : Axis3D) (σ : Fin L × Fin L → Equiv.Perm (Fin L))
    (t : ℕ) (p : Coord3D L) (r : Fin R) : SrcLoc Dir3D R :=
  match axisStepDir ax σ t p with
  | .stay => .self r
  | .readNext => .nbr (axisNextDir ax) r
  | .readPrev => .nbr (axisPrevDir ax) r

private theorem axisSet_axisCoord {L : ℕ} (ax : Axis3D) (p : Coord3D L) :
    axisSet ax p (axisCoord ax p) = p := by
  cases ax <;> rfl

private theorem axisStep_read {L : ℕ} {α : Type*} (ax : Axis3D)
    (σ : Fin L × Fin L → Equiv.Perm (Fin L)) (t : ℕ) (cfg : Coord3D L → α) (p : Coord3D L) :
    (match axisStepDir ax σ t p with
      | .stay => cfg p
      | .readNext => (neighbor3D p (axisNextDir ax)).elim (cfg p) cfg
      | .readPrev => (neighbor3D p (axisPrevDir ax)).elim (cfg p) cfg) =
    cfg (axisSet ax p (oeStepPerm t (oeTrace (σ (axisFiber ax p)) t).1 (axisCoord ax p))) := by
  set arr := (oeTrace (σ (axisFiber ax p)) t).1
  set idx := axisCoord ax p
  change (match oeStepDir t arr idx with
      | .stay => cfg p
      | .readNext => (neighbor3D p (axisNextDir ax)).elim (cfg p) cfg
      | .readPrev => (neighbor3D p (axisPrevDir ax)).elim (cfg p) cfg) =
    cfg (axisSet ax p (oeStepSwap t arr idx))
  by_cases h1 : idx.val % 2 = t % 2 ∧ idx.val + 1 < L
  · by_cases hc1 : (arr ⟨idx.val + 1, h1.2⟩).val < (arr idx).val
    · simp only [oeStepDir, oeStepSwap, h1, and_self, dite_true, hc1, ite_true]
      rw [neighbor3D_axisNext ax p h1.2]; rfl
    · simp only [oeStepDir, oeStepSwap, h1, and_self, dite_true, hc1, ite_false, idx,
        axisSet_axisCoord]
  · by_cases h2 : 0 < idx.val ∧ (idx.val - 1) % 2 = t % 2
    · by_cases hc2 : (arr idx).val < (arr ⟨idx.val - 1, by omega⟩).val
      · simp only [oeStepDir, oeStepSwap, h1, dite_false, h2, and_self, dite_true, hc2, ite_true]
        rw [neighbor3D_axisPrev ax p h2.1]; rfl
      · simp only [oeStepDir, oeStepSwap, h1, dite_false, h2, and_self, dite_true, hc2, ite_false,
          idx, axisSet_axisCoord]
    · simp only [oeStepDir, oeStepSwap, h1, h2, dite_false, idx, axisSet_axisCoord]

/-- Route a family of 1-D permutations along `ax` on `Mesh3D L State` in `2 * L` steps. -/
private def routeAxisMesh3D {L : ℕ} {State : Type*} (ax : Axis3D)
    (σ : Fin L × Fin L → Equiv.Perm (Fin L)) : Mesh3D L State where
  steps := 2 * L
  trans := fun t p s nbr =>
    match axisStepDir ax σ t p with
    | .stay => s
    | .readNext => (nbr (axisNextDir ax)).getD s
    | .readPrev => (nbr (axisPrevDir ax)).getD s

private theorem axisFiber_axisSet {L : ℕ} (ax : Axis3D) (p : Coord3D L) (k : Fin L) :
    axisFiber ax (axisSet ax p k) = axisFiber ax p := by cases ax <;> rfl

private theorem axisCoord_axisSet {L : ℕ} (ax : Axis3D) (p : Coord3D L) (k : Fin L) :
    axisCoord ax (axisSet ax p k) = k := by cases ax <;> rfl

private theorem axisSet_axisSet {L : ℕ} (ax : Axis3D) (p : Coord3D L) (k₁ k₂ : Fin L) :
    axisSet ax (axisSet ax p k₁) k₂ = axisSet ax p k₂ := by cases ax <;> rfl

private theorem runSteps_routeAxisMesh3D {L : ℕ} {State : Type*} (ax : Axis3D)
    (σ : Fin L × Fin L → Equiv.Perm (Fin L)) (cfg : Coord3D L → State) :
    ∀ t p, Mesh3D.runSteps (routeAxisMesh3D ax σ).trans t cfg p =
      cfg (axisSet ax p ((oeTrace (σ (axisFiber ax p)) t).2 (axisCoord ax p)))
  | 0, p => by cases ax <;> rfl
  | t + 1, p => by
    have ih := runSteps_routeAxisMesh3D ax σ cfg t
    set prev := Mesh3D.runSteps (routeAxisMesh3D ax σ).trans t cfg
    change (match axisStepDir ax σ t p with
      | .stay => prev p
      | .readNext => ((neighbor3D p (axisNextDir ax)).map prev).getD (prev p)
      | .readPrev => ((neighbor3D p (axisPrevDir ax)).map prev).getD (prev p)) = _
    have hopt : ∀ o : Option (Coord3D L), (o.map prev).getD (prev p) = o.elim (prev p) prev := by
      intro o; cases o <;> rfl
    rw [hopt, hopt, axisStep_read ax σ t prev p, ih,
      axisFiber_axisSet, axisCoord_axisSet, axisSet_axisSet]
    rfl

private theorem run_routeAxisMesh3D {L : ℕ} {State : Type*} (ax : Axis3D)
    (σ : Fin L × Fin L → Equiv.Perm (Fin L)) (cfg : Coord3D L → State) (p : Coord3D L) :
    (routeAxisMesh3D ax σ).run cfg p = cfg ((axisPerm ax σ).symm p) := by
  rw [Mesh3D.run_eq_runSteps, show (routeAxisMesh3D (State := State) ax σ).steps = 2 * L by rfl,
    runSteps_routeAxisMesh3D, oeTrace_two_mul_snd]
  cases ax <;> rfl

/-- Route masked registers along `ax` on `AlgebraicMesh3D L R opBudget` in `2 * L` steps with zero
multiplications. -/
private def routeAxisAlg3D {L R opBudget : ℕ} (ax : Axis3D)
    (σ : Fin L × Fin L → Equiv.Perm (Fin L)) (mask : Fin R → Bool) :
    AlgebraicMesh3D L R opBudget where
  steps := 2 * L
  prog := fun t p r =>
    if mask r then .load (axisStepSrc ax σ t p r) else .load (.self r)
  mul_budget := fun t p => by
    refine (Finset.card_le_card (t := ∅) ?_).trans (Nat.zero_le _)
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    split_ifs at hr <;> simp at hr

private theorem run_routeAxisAlg3D {L R opBudget : ℕ} (ax : Axis3D)
    (σ : Fin L × Fin L → Equiv.Perm (Fin L)) (mask : Fin R → Bool)
    {α : Type*} (opAdd opMul : α → α → α) (cfg : Coord3D L → Fin R → Option α)
    (p : Coord3D L) (r : Fin R) :
    ((routeAxisAlg3D (opBudget := opBudget) ax σ mask).toMesh3D opAdd opMul).run cfg p r =
      if mask r then cfg ((axisPerm ax σ).symm p) r else cfg p r := by
  have hstep : ∀ t p,
      Mesh3D.runSteps ((routeAxisAlg3D (opBudget := opBudget) ax σ mask).toMesh3D opAdd opMul).trans
        t cfg p r =
      if mask r then
        cfg (axisSet ax p ((oeTrace (σ (axisFiber ax p)) t).2 (axisCoord ax p))) r
      else cfg p r := by
    intro t
    induction t with
    | zero =>
      intro p
      by_cases hm : mask r <;> simp [hm]
      cases ax <;> rfl
    | succ t ih =>
      intro p
      set prev := Mesh3D.runSteps
        ((routeAxisAlg3D (opBudget := opBudget) ax σ mask).toMesh3D opAdd opMul).trans t cfg
      rw [Mesh3D.runSteps_succ, Mesh3D.step_apply, AlgebraicMesh3D.trans_toMesh3D]
      change evalAlgOp opAdd opMul (prev p) (fun d => (neighbor3D p d).map prev)
        (if mask r then .load (axisStepSrc ax σ t p r) else .load (.self r)) = _
      by_cases hm : mask r
      · simp only [hm, ite_true, evalAlgOp_load, axisStepSrc]
        have hcase :
            evalSrc (prev p) (fun d => (neighbor3D p d).map prev)
              (match axisStepDir ax σ t p with
                | .stay => .self r
                | .readNext => .nbr (axisNextDir ax) r
                | .readPrev => .nbr (axisPrevDir ax) r) =
            prev (axisSet ax p (oeStepPerm t (oeTrace (σ (axisFiber ax p)) t).1 (axisCoord ax p)))
              r := by
          set arr := (oeTrace (σ (axisFiber ax p)) t).1
          set idx := axisCoord ax p
          change evalSrc (prev p) (fun d => (neighbor3D p d).map prev)
            (match oeStepDir t arr idx with
              | .stay => .self r
              | .readNext => .nbr (axisNextDir ax) r
              | .readPrev => .nbr (axisPrevDir ax) r) =
            prev (axisSet ax p (oeStepSwap t arr idx)) r
          by_cases h1 : idx.val % 2 = t % 2 ∧ idx.val + 1 < L
          · by_cases hc1 : (arr ⟨idx.val + 1, h1.2⟩).val < (arr idx).val
            · simp only [oeStepDir, oeStepSwap, h1, and_self, dite_true, hc1, ite_true, evalSrc_nbr,
                neighbor3D_axisNext ax p h1.2, Option.map_some, Option.bind_some]; rfl
            · simp only [oeStepDir, oeStepSwap, h1, and_self, dite_true, hc1, ite_false,
                evalSrc_self, idx, axisSet_axisCoord]
          · by_cases h2 : 0 < idx.val ∧ (idx.val - 1) % 2 = t % 2
            · by_cases hc2 : (arr idx).val < (arr ⟨idx.val - 1, by omega⟩).val
              · simp only [oeStepDir, oeStepSwap, h1, dite_false, h2, and_self, dite_true, hc2,
                  ite_true, evalSrc_nbr, neighbor3D_axisPrev ax p h2.1, Option.map_some,
                  Option.bind_some]; rfl
              · simp only [oeStepDir, oeStepSwap, h1, dite_false, h2, and_self, dite_true, hc2,
                  ite_false, evalSrc_self, idx, axisSet_axisCoord]
            · simp only [oeStepDir, oeStepSwap, h1, h2, dite_false, evalSrc_self, idx,
                axisSet_axisCoord]
        rw [hcase, ih]
        simp only [hm, ite_true, axisFiber_axisSet, axisCoord_axisSet, axisSet_axisSet]
        rfl
      · simpa [hm] using ih p
  rw [Mesh3D.run_eq_runSteps, AlgebraicMesh3D.steps_toMesh3D,
    show (routeAxisAlg3D ax σ mask).steps = 2 * L by rfl, hstep, oeTrace_two_mul_snd]
  by_cases hm : mask r
  · simp only [hm, ite_true]; cases ax <;> rfl
  · simp [hm]

/-- Route masked registers along `ax` on `RingMesh3D L R` in `2 * L` steps. -/
private def routeAxisRing3D {L R : ℕ} (ax : Axis3D)
    (σ : Fin L × Fin L → Equiv.Perm (Fin L)) (mask : Fin R → Bool) :
    RingMesh3D L R where
  steps := 2 * L
  prog := fun t p r =>
    if mask r then .load (axisStepSrc ax σ t p r) else .load (.self r)

private theorem run_routeAxisRing3D {L R : ℕ} (ax : Axis3D)
    (σ : Fin L × Fin L → Equiv.Perm (Fin L)) (mask : Fin R → Bool)
    (α : Type*) [Ring α] (cfg : Coord3D L → Fin R → α)
    (p : Coord3D L) (r : Fin R) :
    ((routeAxisRing3D ax σ mask).toMesh3D α).run cfg p r =
      if mask r then cfg ((axisPerm ax σ).symm p) r else cfg p r := by
  have hstep : ∀ t p,
      Mesh3D.runSteps ((routeAxisRing3D ax σ mask).toMesh3D α).trans t cfg p r =
      if mask r then
        cfg (axisSet ax p ((oeTrace (σ (axisFiber ax p)) t).2 (axisCoord ax p))) r
      else cfg p r := by
    intro t
    induction t with
    | zero =>
      intro p
      by_cases hm : mask r <;> simp [hm]
      cases ax <;> rfl
    | succ t ih =>
      intro p
      set prev := Mesh3D.runSteps ((routeAxisRing3D ax σ mask).toMesh3D α).trans t cfg
      rw [Mesh3D.runSteps_succ, Mesh3D.step_apply, RingMesh3D.trans_toMesh3D]
      change evalRingOp (prev p) (fun d => (neighbor3D p d).map prev)
        (if mask r then .load (axisStepSrc ax σ t p r) else .load (.self r)) = _
      by_cases hm : mask r
      · simp only [hm, ite_true, evalRingOp_load, axisStepSrc]
        have hcase :
            evalRingSrc (prev p) (fun d => (neighbor3D p d).map prev)
              (match axisStepDir ax σ t p with
                | .stay => .self r
                | .readNext => .nbr (axisNextDir ax) r
                | .readPrev => .nbr (axisPrevDir ax) r) =
            prev (axisSet ax p (oeStepPerm t (oeTrace (σ (axisFiber ax p)) t).1 (axisCoord ax p)))
              r := by
          set arr := (oeTrace (σ (axisFiber ax p)) t).1
          set idx := axisCoord ax p
          change evalRingSrc (prev p) (fun d => (neighbor3D p d).map prev)
            (match oeStepDir t arr idx with
              | .stay => .self r
              | .readNext => .nbr (axisNextDir ax) r
              | .readPrev => .nbr (axisPrevDir ax) r) =
            prev (axisSet ax p (oeStepSwap t arr idx)) r
          by_cases h1 : idx.val % 2 = t % 2 ∧ idx.val + 1 < L
          · by_cases hc1 : (arr ⟨idx.val + 1, h1.2⟩).val < (arr idx).val
            · simp only [oeStepDir, oeStepSwap, h1, and_self, dite_true, hc1, ite_true,
                evalRingSrc_nbr, neighbor3D_axisNext ax p h1.2, Option.map_some]; rfl
            · simp only [oeStepDir, oeStepSwap, h1, and_self, dite_true, hc1, ite_false,
                evalRingSrc_self, idx, axisSet_axisCoord]
          · by_cases h2 : 0 < idx.val ∧ (idx.val - 1) % 2 = t % 2
            · by_cases hc2 : (arr idx).val < (arr ⟨idx.val - 1, by omega⟩).val
              · simp only [oeStepDir, oeStepSwap, h1, dite_false, h2, and_self, dite_true, hc2,
                  ite_true, evalRingSrc_nbr, neighbor3D_axisPrev ax p h2.1, Option.map_some]; rfl
              · simp only [oeStepDir, oeStepSwap, h1, dite_false, h2, and_self, dite_true, hc2,
                  ite_false, evalRingSrc_self, idx, axisSet_axisCoord]
            · simp only [oeStepDir, oeStepSwap, h1, h2, dite_false, evalRingSrc_self, idx,
                axisSet_axisCoord]
        rw [hcase, ih]
        simp only [hm, ite_true, axisFiber_axisSet, axisCoord_axisSet, axisSet_axisSet]
        rfl
      · simpa [hm] using ih p
  rw [Mesh3D.run_eq_runSteps, RingMesh3D.steps_toMesh3D,
    show (routeAxisRing3D ax σ mask).steps = 2 * L by rfl, hstep, oeTrace_two_mul_snd]
  by_cases hm : mask r
  · simp only [hm, ite_true]; cases ax <;> rfl
  · simp [hm]

/-- 7-phase factorization of any permutation `π : Equiv.Perm (Coord3D L)` into axis-aligned 1-D
permutations along `(Z, Y, Z, X, Z, Y, Z)`. -/
private structure Perm3DFactor (L : ℕ) (π : Equiv.Perm (Coord3D L)) where
  s1 : Fin L × Fin L → Equiv.Perm (Fin L)
  s2 : Fin L × Fin L → Equiv.Perm (Fin L)
  s3 : Fin L × Fin L → Equiv.Perm (Fin L)
  s4 : Fin L × Fin L → Equiv.Perm (Fin L)
  s5 : Fin L × Fin L → Equiv.Perm (Fin L)
  s6 : Fin L × Fin L → Equiv.Perm (Fin L)
  s7 : Fin L × Fin L → Equiv.Perm (Fin L)
  eq_comp :
    (((((((axisPerm .axZ s1).trans (axisPerm .axY s2)).trans (axisPerm .axZ s3)).trans
      (axisPerm .axX s4)).trans (axisPerm .axZ s5)).trans (axisPerm .axY s6)).trans
      (axisPerm .axZ s7)) = π

private noncomputable def factorPerm3D {L : ℕ} (π : Equiv.Perm (Coord3D L)) :
    Perm3DFactor L π := by
  let e : Coord3D L ≃ Fin L × Fin (L * L) :=
    Equiv.prodCongr (Equiv.refl (Fin L)) finProdFinEquiv
  let π' : Equiv.Perm (Fin L × Fin (L * L)) := (e.symm.trans π).trans e
  have houter := perm_prod_decomp L (L * L) π'
  let f₁ := Classical.choose houter
  let f₂ := Classical.choose (Classical.choose_spec houter)
  let f₃ := Classical.choose (Classical.choose_spec (Classical.choose_spec houter))
  have hf_eq := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec houter))
  let g₁ : Fin L → Equiv.Perm (Fin L × Fin L) :=
    fun x => (finProdFinEquiv.trans (f₁ x)).trans finProdFinEquiv.symm
  let g₃ : Fin L → Equiv.Perm (Fin L × Fin L) :=
    fun x => (finProdFinEquiv.trans (f₃ x)).trans finProdFinEquiv.symm
  have h1 : ∀ x, ∃ (a : Fin L → Equiv.Perm (Fin L)) (b : Fin L → Equiv.Perm (Fin L))
      (c : Fin L → Equiv.Perm (Fin L)),
      ∀ y z, (b (a y z) y, c (b (a y z) y) (a y z)) = g₁ x (y, z) :=
    fun x => perm_prod_decomp L L (g₁ x)
  have h3 : ∀ x, ∃ (a : Fin L → Equiv.Perm (Fin L)) (b : Fin L → Equiv.Perm (Fin L))
      (c : Fin L → Equiv.Perm (Fin L)),
      ∀ y z, (b (a y z) y, c (b (a y z) y) (a y z)) = g₃ x (y, z) :=
    fun x => perm_prod_decomp L L (g₃ x)
  let a1 := fun x => Classical.choose (h1 x)
  let b1 := fun x => Classical.choose (Classical.choose_spec (h1 x))
  let c1 := fun x => Classical.choose (Classical.choose_spec (Classical.choose_spec (h1 x)))
  have h1_eq := fun x =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h1 x)))
  let a3 := fun x => Classical.choose (h3 x)
  let b3 := fun x => Classical.choose (Classical.choose_spec (h3 x))
  let c3 := fun x => Classical.choose (Classical.choose_spec (Classical.choose_spec (h3 x)))
  have h3_eq := fun x =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h3 x)))
  refine
    { s1 := fun p => a1 p.1 p.2
      s2 := fun p => b1 p.1 p.2
      s3 := fun p => c1 p.1 p.2
      s4 := fun p => f₂ (finProdFinEquiv p)
      s5 := fun p => a3 p.1 p.2
      s6 := fun p => b3 p.1 p.2
      s7 := fun p => c3 p.1 p.2
      eq_comp := ?_ }
  apply Equiv.ext
  rintro ⟨x, y, z⟩
  have hstep1 := h1_eq x y z
  have houter_xy := hf_eq x (finProdFinEquiv (y, z))
  have hstep3 := h3_eq (f₂ (f₁ x (finProdFinEquiv (y, z))) x)
    (g₁ x (y, z)).1 (g₁ x (y, z)).2
  have hprod1 : finProdFinEquiv (g₁ x (y, z)) = f₁ x (finProdFinEquiv (y, z)) := by
    simp only [g₁, Equiv.trans_apply, Equiv.apply_symm_apply]
  have hfinal :
      (f₂ (f₁ x (finProdFinEquiv (y, z))) x,
        g₃ (f₂ (f₁ x (finProdFinEquiv (y, z))) x) (g₁ x (y, z))) = π (x, y, z) := by
    have h' := congrArg e.symm houter_xy
    have hsym : e.symm (x, finProdFinEquiv (y, z)) = (x, y, z) := by
      simp only [e, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
        Equiv.refl_apply, Prod.map_apply, Equiv.symm_apply_apply]
    simp only [π', Equiv.trans_apply, Equiv.symm_apply_apply, hsym] at h'
    rw [← h']
    simp only [e, g₃, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm,
      Equiv.refl_apply, Prod.map_apply, Equiv.trans_apply, hprod1]
    rfl
  simp only [Equiv.trans_apply, axisPerm, Equiv.coe_fn_mk]
  have hc1 : c1 x (b1 x (a1 x y z) y) (a1 x y z) = (g₁ x (y, z)).2 := congrArg Prod.snd hstep1
  have hb1 : b1 x (a1 x y z) y = (g₁ x (y, z)).1 := congrArg Prod.fst hstep1
  rw [hc1, hb1, Prod.mk.eta, hprod1]
  set x' := f₂ (f₁ x (finProdFinEquiv (y, z))) x
  have hc3 : c3 x' (b3 x' (a3 x' (g₁ x (y, z)).1 (g₁ x (y, z)).2) (g₁ x (y, z)).1)
      (a3 x' (g₁ x (y, z)).1 (g₁ x (y, z)).2) = (g₃ x' (g₁ x (y, z))).2 := by
    simpa [x', Prod.mk.eta] using congrArg Prod.snd hstep3
  have hb3 : b3 x' (a3 x' (g₁ x (y, z)).1 (g₁ x (y, z)).2) (g₁ x (y, z)).1 =
      (g₃ x' (g₁ x (y, z))).1 := by
    simpa [x', Prod.mk.eta] using congrArg Prod.fst hstep3
  rw [hc3, hb3, Prod.mk.eta]
  exact hfinal

/-- 7-phase oblivious permutation router on `Mesh3D L State` running in `14 * L` steps. -/
noncomputable def Mesh3D.routePerm3D {L : ℕ} {State : Type*} (π : Equiv.Perm (Coord3D L)) :
    Mesh3D L State :=
  let F := factorPerm3D π
  ((((((routeAxisMesh3D .axZ F.s1).seq (routeAxisMesh3D .axY F.s2)).seq
      (routeAxisMesh3D .axZ F.s3)).seq (routeAxisMesh3D .axX F.s4)).seq
      (routeAxisMesh3D .axZ F.s5)).seq (routeAxisMesh3D .axY F.s6)).seq
      (routeAxisMesh3D .axZ F.s7)

@[simp] theorem Mesh3D.steps_routePerm3D {L : ℕ} {State : Type*} (π : Equiv.Perm (Coord3D L)) :
    (Mesh3D.routePerm3D (State := State) π).steps = 14 * L := by
  dsimp only [Mesh3D.routePerm3D]
  simp only [Mesh3D.steps_seq]
  dsimp only [routeAxisMesh3D]
  ring

theorem Mesh3D.run_routePerm3D {L : ℕ} {State : Type*} (π : Equiv.Perm (Coord3D L))
    (cfg : Coord3D L → State) (p : Coord3D L) :
    (Mesh3D.routePerm3D π).run cfg p = cfg (π.symm p) := by
  dsimp only [Mesh3D.routePerm3D]
  simp only [Mesh3D.run_seq, run_routeAxisMesh3D]
  congr 1
  have h := congrArg (fun e : Equiv.Perm (Coord3D L) => e.symm p) (factorPerm3D π).eq_comp
  simpa only [Equiv.symm_trans_apply] using h

/-- 7-phase oblivious register-masked permutation router on `AlgebraicMesh3D L R opBudget`
running in `14 * L` steps with zero multiplications. -/
noncomputable def AlgebraicMesh3D.routePermRegs {L R opBudget : ℕ}
    (π : Equiv.Perm (Coord3D L)) (mask : Fin R → Bool) : AlgebraicMesh3D L R opBudget :=
  let F := factorPerm3D π
  ((((((routeAxisAlg3D .axZ F.s1 mask).seq (routeAxisAlg3D .axY F.s2 mask)).seq
      (routeAxisAlg3D .axZ F.s3 mask)).seq (routeAxisAlg3D .axX F.s4 mask)).seq
      (routeAxisAlg3D .axZ F.s5 mask)).seq (routeAxisAlg3D .axY F.s6 mask)).seq
      (routeAxisAlg3D .axZ F.s7 mask)

@[simp] theorem AlgebraicMesh3D.steps_routePermRegs {L R opBudget : ℕ}
    (π : Equiv.Perm (Coord3D L)) (mask : Fin R → Bool) :
    (AlgebraicMesh3D.routePermRegs (opBudget := opBudget) π mask).steps = 14 * L := by
  dsimp only [AlgebraicMesh3D.routePermRegs]
  simp only [AlgebraicMesh3D.steps_seq]
  dsimp only [routeAxisAlg3D]
  ring

theorem AlgebraicMesh3D.run_routePermRegs {L R opBudget : ℕ}
    (π : Equiv.Perm (Coord3D L)) (mask : Fin R → Bool)
    {α : Type*} (opAdd opMul : α → α → α)
    (cfg : Coord3D L → Fin R → Option α) (p : Coord3D L) (r : Fin R) :
    ((AlgebraicMesh3D.routePermRegs (opBudget := opBudget) π mask).toMesh3D opAdd opMul).run cfg
        p r =
      if mask r then cfg (π.symm p) r else cfg p r := by
  dsimp only [AlgebraicMesh3D.routePermRegs]
  simp only [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq, run_routeAxisAlg3D]
  by_cases hm : mask r
  · simp only [hm, ite_true]
    congr 1
    have h := congrArg (fun e : Equiv.Perm (Coord3D L) => e.symm p) (factorPerm3D π).eq_comp
    simpa only [Equiv.symm_trans_apply] using h
  · simp [hm]

/-- 7-phase oblivious register-masked permutation router on `RingMesh3D L R` in `14 * L` steps. -/
noncomputable def RingMesh3D.routePermRegs {L R : ℕ}
    (π : Equiv.Perm (Coord3D L)) (mask : Fin R → Bool) : RingMesh3D L R :=
  let F := factorPerm3D π
  ((((((routeAxisRing3D .axZ F.s1 mask).seq (routeAxisRing3D .axY F.s2 mask)).seq
      (routeAxisRing3D .axZ F.s3 mask)).seq (routeAxisRing3D .axX F.s4 mask)).seq
      (routeAxisRing3D .axZ F.s5 mask)).seq (routeAxisRing3D .axY F.s6 mask)).seq
      (routeAxisRing3D .axZ F.s7 mask)

@[simp] theorem RingMesh3D.steps_routePermRegs {L R : ℕ}
    (π : Equiv.Perm (Coord3D L)) (mask : Fin R → Bool) :
    (RingMesh3D.routePermRegs π mask).steps = 14 * L := by
  dsimp only [RingMesh3D.routePermRegs]
  simp only [RingMesh3D.steps_seq]
  dsimp only [routeAxisRing3D]
  ring

theorem RingMesh3D.run_routePermRegs {L R : ℕ}
    (π : Equiv.Perm (Coord3D L)) (mask : Fin R → Bool)
    (α : Type*) [Ring α] (cfg : Coord3D L → Fin R → α) (p : Coord3D L) (r : Fin R) :
    ((RingMesh3D.routePermRegs π mask).toMesh3D α).run cfg p r =
      if mask r then cfg (π.symm p) r else cfg p r := by
  dsimp only [RingMesh3D.routePermRegs]
  simp only [RingMesh3D.toMesh3D_seq, Mesh3D.run_seq, run_routeAxisRing3D]
  by_cases hm : mask r
  · simp only [hm, ite_true]
    congr 1
    have h := congrArg (fun e : Equiv.Perm (Coord3D L) => e.symm p) (factorPerm3D π).eq_comp
    simpa only [Equiv.symm_trans_apply] using h
  · simp [hm]

end Papers.arxiv_2412_14441
