module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Todd, "Theorem Discovery Amongst
   Cyclic Polygons", arXiv:2401.13002, https://arxiv.org/abs/2401.13002, DOI:
   https://doi.org/10.4204/EPTCS.398.18. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2401_13002.SidePairingRotations

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reflection Fixed-Point Counts and Dihedral Side-Pairing Orbit Counts (`n = 2..7`)

This module proves the reflection fixed-point formulas and evaluates Burnside's lemma for the
dihedral group $D_{2n}$ acting on conforming side pairings of a $2n$-gon, establishing the
exact non-isomorphic pattern counts `1, 3, 5, 17, 53, 260` for $n = 2, \dots, 7$ in Section 3.1
(`main.tex:285`) of Philip Todd, *Theorem Discovery Amongst Cyclic Polygons* (`arXiv:2401.13002`).

## Main results

* `Papers.arxiv_2401_13002.card_fixedBy_sr_odd`, `card_fixedBy_sr_even_of_even`,
  `card_fixedBy_sr_even_of_odd`: fixed-point counts for reflections `DihedralGroup.sr k`.
* `Papers.arxiv_2401_13002.card_sidePairing_orbits_two` through
  `card_sidePairing_orbits_seven`: exact orbit counts `1, 3, 5, 17, 53, 260`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_13002

/-- Fixed-point count for an odd reflection `sr k` (`k.val % 2 = 1`):
`#Fix(sr k) = involutionCount n`. -/
theorem card_fixedBy_sr_odd {n : ℕ} [NeZero n] (k : ZMod (2 * n)) (hk : k.val % 2 = 1) :
    Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.sr k)) =
      involutionCount n := by
  classical
  have hk_par : sideParity n k = 1 := (sideParity_eq_one_iff k).mpr hk
  have he : Nonempty (MulAction.fixedBy (ParityMatching n) (DihedralGroup.sr k) ≃
      Involution n) := ⟨
    { toFun := fun ⟨M, hM⟩ =>
        have hMk : ∀ x, M.mate (k - x) = k - M.mate x := (mem_fixedBy_sr_iff k M).mp hM
        let f : Fin n → Fin n := fun i =>
          ⟨((k - M.mate ((2 * i.val : ℕ) : ZMod (2 * n))).val) / 2, by
            have := ZMod.val_lt (k - M.mate ((2 * i.val : ℕ) : ZMod (2 * n))); omega⟩
        have hf_eq : ∀ i : Fin n,
            ((2 * (f i).val : ℕ) : ZMod (2 * n)) =
            k - M.mate ((2 * i.val : ℕ) : ZMod (2 * n)) := by
          intro i
          set y := k - M.mate ((2 * i.val : ℕ) : ZMod (2 * n))
          have hy_even : y.val % 2 = 0 := by
            apply (sideParity_eq_zero_iff y).mp
            simp only [y, map_sub, hk_par, M.parity_mate]
            rw [sideParity_two_mul]; decide
          have hnat : 2 * (y.val / 2) = y.val := by omega
          exact (by rw [hnat, ZMod.natCast_zmod_val] : ((2 * (y.val / 2) : ℕ) : ZMod (2 * n)) = y)
        have hf_inv : Function.Involutive f := by
          intro i
          have hstep := hf_eq (f i)
          rw [hf_eq i, hMk, M.involutive, sub_sub_cancel] at hstep
          ext
          have hv := congrArg ZMod.val hstep
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega : 2 * (f (f i)).val < 2 * n),
            Nat.mod_eq_of_lt (by omega : 2 * i.val < 2 * n)] at hv
          omega
        ⟨⟨f, f, hf_inv, hf_inv⟩, hf_inv⟩
      invFun := fun ⟨σ, hσ⟩ =>
        let mateFn : ZMod (2 * n) → ZMod (2 * n) := fun x =>
          if x.val % 2 = 0 then
            k - ((2 * (σ ⟨x.val / 2, by have := ZMod.val_lt x; omega⟩).val : ℕ) : ZMod (2 * n))
          else
            let y := k - x
            ((2 * (σ ⟨y.val / 2, by have := ZMod.val_lt y; omega⟩).val : ℕ) : ZMod (2 * n))
        have hpar_y : ∀ x : ZMod (2 * n), x.val % 2 ≠ 0 → (k - x).val % 2 = 0 := by
          intro x hx
          apply (sideParity_eq_zero_iff _).mp
          rw [map_sub, hk_par, (sideParity_eq_one_iff x).mpr (by omega)]
          decide
        have hpar_sub : ∀ i : Fin n,
            (k - ((2 * i.val : ℕ) : ZMod (2 * n))).val % 2 = 1 := by
          intro i
          apply (sideParity_eq_one_iff _).mp
          rw [map_sub, hk_par]
          rw [sideParity_two_mul]; decide
        have hinv : Function.Involutive mateFn := by
          intro x
          have hxlt := ZMod.val_lt x
          by_cases hpar : x.val % 2 = 0
          · simp only [mateFn, hpar, ↓reduceIte]
            set i : Fin n := ⟨x.val / 2, by omega⟩
            have hodd' : ¬(k - ((2 * (σ i).val : ℕ) : ZMod (2 * n))).val % 2 = 0 := by
              have := hpar_sub (σ i); omega
            simp only [hodd', ↓reduceIte, sub_sub_cancel]
            have hval : (((2 * (σ i).val : ℕ) : ZMod (2 * n))).val = 2 * (σ i).val :=
              ZMod.val_natCast_of_lt (by have := (σ i).isLt; omega)
            have hfin : ∀ hlt,
                (⟨(((2 * (σ i).val : ℕ) : ZMod (2 * n))).val / 2, hlt⟩ : Fin n) = σ i :=
              fun _ => Fin.ext (by dsimp only; rw [hval]; omega)
            rw [hfin, hσ i]
            have hnat : 2 * (x.val / 2) = x.val := by omega
            simp only [i, hnat, ZMod.natCast_zmod_val]
          · simp only [mateFn, hpar, ↓reduceIte]
            set y := k - x
            set j : Fin n := ⟨y.val / 2, by have := ZMod.val_lt y; omega⟩
            have hval : (((2 * (σ j).val : ℕ) : ZMod (2 * n))).val = 2 * (σ j).val :=
              ZMod.val_natCast_of_lt (by have := (σ j).isLt; omega)
            have heven' : (((2 * (σ j).val : ℕ) : ZMod (2 * n))).val % 2 = 0 := by
              rw [hval]; omega
            simp only [heven', ↓reduceIte]
            have hfin : ∀ hlt,
                (⟨(((2 * (σ j).val : ℕ) : ZMod (2 * n))).val / 2, hlt⟩ : Fin n) = σ j :=
              fun _ => Fin.ext (by dsimp only; rw [hval]; omega)
            rw [hfin, hσ j]
            have hy_even : y.val % 2 = 0 := hpar_y x hpar
            have hnat : 2 * (y.val / 2) = y.val := by omega
            simp only [j, hnat, ZMod.natCast_zmod_val, y, sub_sub_cancel]
        have hflip : ∀ x, sideParity n (mateFn x) ≠ sideParity n x := by
          intro x
          by_cases hpar : x.val % 2 = 0
          · simp only [mateFn, hpar, ↓reduceIte]
            rw [(sideParity_eq_zero_iff x).mpr hpar, map_sub, hk_par]
            rw [sideParity_two_mul]; decide
          · simp only [mateFn, hpar, ↓reduceIte]
            rw [(sideParity_eq_one_iff x).mpr (by omega)]
            rw [sideParity_two_mul]; decide
        have heqv : ∀ x, mateFn (k - x) = k - mateFn x := by
          intro x
          by_cases hpar : x.val % 2 = 0
          · have hkx_odd : ¬(k - x).val % 2 = 0 := by
              have h1 : (k - x).val % 2 = 1 := by
                apply (sideParity_eq_one_iff _).mp
                rw [map_sub, hk_par, (sideParity_eq_zero_iff x).mpr hpar, sub_zero]
              omega
            simp only [mateFn, hpar, hkx_odd, ↓reduceIte, sub_sub_cancel]
          · have hkx_even := hpar_y x hpar
            simp only [mateFn, hkx_even, hpar, ↓reduceIte]
        ⟨⟨mateFn, hinv, hflip⟩, (mem_fixedBy_sr_iff k _).mpr heqv⟩
      left_inv := fun ⟨M, hM⟩ => by
        have hMk := (mem_fixedBy_sr_iff k M).mp hM
        apply Subtype.ext
        ext x
        have hxlt := ZMod.val_lt x
        dsimp only
        by_cases hpar : x.val % 2 = 0
        · simp only [hpar, ↓reduceIte, Equiv.coe_fn_mk]
          have hxrec : ((2 * (x.val / 2) : ℕ) : ZMod (2 * n)) = x := by
            have : 2 * (x.val / 2) = x.val := by omega
            rw [this, ZMod.natCast_zmod_val]
          rw [hxrec]
          set y := k - M.mate x
          have hy_even : y.val % 2 = 0 := by
            apply (sideParity_eq_zero_iff y).mp
            simp only [y, map_sub, hk_par, M.parity_mate, (sideParity_eq_zero_iff x).mpr hpar]
            decide
          have hnat : 2 * (y.val / 2) = y.val := by omega
          rw [hnat, ZMod.natCast_zmod_val]
          simp only [y, sub_sub_cancel]
        · simp only [hpar, ↓reduceIte, Equiv.coe_fn_mk]
          set y := k - x
          have hy_even : y.val % 2 = 0 := by
            apply (sideParity_eq_zero_iff y).mp
            rw [map_sub, hk_par, (sideParity_eq_one_iff x).mpr (by omega)]
            decide
          have hyrec : ((2 * (y.val / 2) : ℕ) : ZMod (2 * n)) = y := by
            have : 2 * (y.val / 2) = y.val := by omega
            rw [this, ZMod.natCast_zmod_val]
          rw [hyrec]
          have hmy : k - M.mate y = M.mate x := by
            simp only [y, hMk, sub_sub_cancel]
          rw [hmy]
          have hm_even : (M.mate x).val % 2 = 0 := by
            apply (sideParity_eq_zero_iff _).mp
            rw [M.parity_mate, (sideParity_eq_one_iff x).mpr (by omega)]
            decide
          have hnat : 2 * ((M.mate x).val / 2) = (M.mate x).val := by omega
          rw [hnat, ZMod.natCast_zmod_val]
      right_inv := fun ⟨σ, hσ⟩ => by
        apply Involution.ext
        ext i
        dsimp only [Equiv.coe_fn_mk]
        have hval : (((2 * i.val : ℕ) : ZMod (2 * n))).val = 2 * i.val := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have heven : (((2 * i.val : ℕ) : ZMod (2 * n))).val % 2 = 0 := by rw [hval]; omega
        simp only [heven, ↓reduceIte, sub_sub_cancel]
        have hfin : ∀ hlt, (⟨(((2 * i.val : ℕ) : ZMod (2 * n))).val / 2, hlt⟩ : Fin n) = i :=
          fun _ => Fin.ext (by dsimp only; rw [hval]; omega)
        rw [hfin, ZMod.val_natCast_of_lt (by have := (σ i).isLt; omega)]
        omega }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e, card_involution_eq]

/-- Fixed-point count for an even reflection `sr k` when `n` is even: `0`. -/
theorem card_fixedBy_sr_even_of_even {n : ℕ} [NeZero n] (heven : Even n)
    (k : ZMod (2 * n)) (hk : k.val % 2 = 0) :
    Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.sr k)) = 0 := by
  classical
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨M, hM⟩ => ?_⟩
  have hMk := (mem_fixedBy_sr_iff k M).mp hM
  let x₀ : ZMod (2 * n) := ((k.val / 2 : ℕ) : ZMod (2 * n))
  have hx₀_fix : k - x₀ = x₀ := by
    have h2 : x₀ + x₀ = k := by
      have hdiv : k.val / 2 + k.val / 2 = k.val := by omega
      calc x₀ + x₀ = ((k.val / 2 + k.val / 2 : ℕ) : ZMod (2 * n)) := (Nat.cast_add _ _).symm
        _ = k := by rw [hdiv, ZMod.natCast_zmod_val]
    exact eq_sub_of_add_eq h2 |>.symm
  have hmx_fix : k - M.mate x₀ = M.mate x₀ := by
    rw [← hMk, hx₀_fix]
  have h2diff : (M.mate x₀ - x₀) + (M.mate x₀ - x₀) = 0 := by
    have h1 : M.mate x₀ + M.mate x₀ = k := eq_add_of_sub_eq hmx_fix |>.symm
    have h2 : x₀ + x₀ = k := eq_add_of_sub_eq hx₀_fix |>.symm
    calc (M.mate x₀ - x₀) + (M.mate x₀ - x₀)
        = (M.mate x₀ + M.mate x₀) - (x₀ + x₀) := by ring
      _ = k - k := by rw [h1, h2]
      _ = 0 := sub_self k
  set d := M.mate x₀ - x₀
  have hd_val : d.val = 0 ∨ d.val = n := by
    have hdvd : 2 * n ∣ 2 * d.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h2d : ((2 * d.val : ℕ) : ZMod (2 * n)) = d + d := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [h2d]; exact h2diff
    have hlt := ZMod.val_lt d
    rcases hdvd with ⟨q, hq⟩
    have hqle : q = 0 ∨ q = 1 := by
      have : q ≤ 1 := by nlinarith [NeZero.pos n]
      omega
    rcases hqle with rfl | rfl
    · left; omega
    · right; nlinarith [NeZero.pos n]
  have hpar_d : sideParity n d = 0 := by
    rw [sideParity_eq_zero_iff]
    rcases hd_val with h | h
    · rw [h]
    · rw [h]; rcases heven with ⟨m, hm⟩; omega
  have hpar_eq : sideParity n (M.mate x₀) = sideParity n x₀ := by
    have hsub : sideParity n (M.mate x₀) - sideParity n x₀ = 0 := by
      rw [← map_sub]; exact hpar_d
    exact sub_eq_zero.mp hsub
  exact M.parity_flip x₀ hpar_eq

/-! ### Private helpers for even reflections with odd `n = 2m + 1` -/

private def oddEvenEmb (m : ℕ) (i : ZMod (2 * m + 1)) : ZMod (2 * (2 * m + 1)) :=
  ((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1)))

private def oddOddEmb (m : ℕ) (j : ZMod (2 * m + 1)) : ZMod (2 * (2 * m + 1)) :=
  oddEvenEmb m j + ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1)))

private lemma oddEvenEmb_val (m : ℕ) (i : ZMod (2 * m + 1)) :
    (oddEvenEmb m i).val = 2 * i.val := by
  unfold oddEvenEmb
  exact ZMod.val_natCast_of_lt (by have := i.val_lt; omega)

private lemma oddEvenEmb_inj (m : ℕ) : Function.Injective (oddEvenEmb m) := by
  intro a b h
  have hv := congrArg ZMod.val h
  rw [oddEvenEmb_val, oddEvenEmb_val] at hv
  exact ZMod.val_injective _ (by omega)

private lemma oddOddEmb_inj (m : ℕ) : Function.Injective (oddOddEmb m) := by
  intro a b h
  exact oddEvenEmb_inj m (add_right_cancel h)

private lemma sideParity_odd_half (m : ℕ) :
    sideParity (2 * m + 1) ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1))) = 1 := by
  rw [sideParity_natCast]
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast
  simp [h2]

private lemma sideParity_oddEvenEmb (m : ℕ) (i : ZMod (2 * m + 1)) :
    sideParity (2 * m + 1) (oddEvenEmb m i) = 0 := by
  rw [sideParity_eq_zero_iff, oddEvenEmb_val]
  omega

private lemma sideParity_oddOddEmb (m : ℕ) (j : ZMod (2 * m + 1)) :
    sideParity (2 * m + 1) (oddOddEmb m j) = 1 := by
  unfold oddOddEmb
  rw [map_add, sideParity_oddEvenEmb, zero_add, sideParity_odd_half]

private lemma oddEvenEmb_neg (m : ℕ) (i : ZMod (2 * m + 1)) :
    oddEvenEmb m (-i) = -oddEvenEmb m i := by
  apply eq_neg_of_add_eq_zero_left
  have hdvd : (2 * m + 1) ∣ ((-i).val + i.val) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
  have hdvd2 : 2 * (2 * m + 1) ∣ (2 * (-i).val + 2 * i.val) := by
    rcases hdvd with ⟨q, hq⟩
    exact ⟨q, by linarith⟩
  unfold oddEvenEmb
  rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact hdvd2

private lemma oddOddEmb_neg (m : ℕ) (j : ZMod (2 * m + 1)) :
    oddOddEmb m (-j) = -oddOddEmb m j := by
  apply eq_neg_of_add_eq_zero_left
  have h2n : ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1))) +
      ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1))) = 0 := by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact ⟨1, by omega⟩
  unfold oddOddEmb
  rw [oddEvenEmb_neg]
  calc (-oddEvenEmb m j + (2 * m + 1 : ℕ)) + (oddEvenEmb m j + (2 * m + 1 : ℕ))
      = (-oddEvenEmb m j + oddEvenEmb m j) +
        (((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1))) + (2 * m + 1 : ℕ)) := by ring
    _ = 0 := by rw [neg_add_cancel, h2n, add_zero]

private lemma oddEvenEmb_half (m : ℕ) (x : ZMod (2 * (2 * m + 1)))
    (hx : sideParity (2 * m + 1) x = 0) :
    oddEvenEmb m ((x.val / 2 : ℕ) : ZMod (2 * m + 1)) = x := by
  have hmod : x.val % 2 = 0 := (sideParity_eq_zero_iff x).mp hx
  have hlt : x.val / 2 < 2 * m + 1 := by have := x.val_lt; omega
  unfold oddEvenEmb
  rw [ZMod.val_natCast_of_lt hlt]
  have h2 : 2 * (x.val / 2) = x.val := by omega
  rw [h2, ZMod.natCast_zmod_val]

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma oddOddEmb_half (m : ℕ) (x : ZMod (2 * (2 * m + 1)))
    (hx : sideParity (2 * m + 1) x ≠ 0) :
    oddOddEmb m
      (((x - ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1)))).val / 2 : ℕ) : ZMod (2 * m + 1)) = x := by
  have hx1 : sideParity (2 * m + 1) x = 1 :=
    (zmod2_eq_zero_or_one _).resolve_left hx
  have hy0 : sideParity (2 * m + 1) (x - ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1)))) = 0 := by
    rw [map_sub, hx1, sideParity_odd_half, sub_self]
  unfold oddOddEmb
  rw [oddEvenEmb_half m _ hy0, sub_add_cancel]

private lemma oddEvenEmb_or_oddOddEmb (m : ℕ) (x : ZMod (2 * (2 * m + 1))) :
    (∃ i, x = oddEvenEmb m i) ∨ (∃ j, x = oddOddEmb m j) := by
  by_cases hx : sideParity (2 * m + 1) x = 0
  · exact Or.inl ⟨_, (oddEvenEmb_half m x hx).symm⟩
  · exact Or.inr ⟨_, (oddOddEmb_half m x hx).symm⟩

private lemma oddEvenEmb_half_apply (m : ℕ) (i : ZMod (2 * m + 1)) :
    (((oddEvenEmb m i).val / 2 : ℕ) : ZMod (2 * m + 1)) = i := by
  rw [oddEvenEmb_val, Nat.mul_div_right _ (by omega), ZMod.natCast_zmod_val]

private lemma oddOddEmb_half_apply (m : ℕ) (j : ZMod (2 * m + 1)) :
    (((oddOddEmb m j - ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1)))).val / 2 : ℕ) :
      ZMod (2 * m + 1)) = j := by
  unfold oddOddEmb
  rw [add_sub_cancel_right]
  exact oddEvenEmb_half_apply m j

private def zmodPos (m : ℕ) (i : Fin m) : ZMod (2 * m + 1) :=
  ((i.val + 1 : ℕ) : ZMod (2 * m + 1))

private lemma zmodPos_val (m : ℕ) (i : Fin m) : (zmodPos m i).val = i.val + 1 := by
  unfold zmodPos
  exact ZMod.val_natCast_of_lt (by omega)

private lemma neg_zmodPos_val (m : ℕ) (i : Fin m) : (-zmodPos m i).val = 2 * m - i.val := by
  have h1 : (((-zmodPos m i).val + (i.val + 1) : ℕ) : ZMod (2 * m + 1)) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]
    exact neg_add_cancel (zmodPos m i)
  rcases (ZMod.natCast_eq_zero_iff _ _).mp h1 with ⟨q, hq⟩
  have hlt := (-zmodPos m i).val_lt
  have hi := i.isLt
  have hq1 : q = 1 := by nlinarith
  subst hq1
  omega

private lemma zmodPos_ne_zero (m : ℕ) (i : Fin m) : zmodPos m i ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [zmodPos_val, ZMod.val_zero] at hv
  omega

private lemma neg_zmodPos_ne_zero (m : ℕ) (i : Fin m) : -zmodPos m i ≠ 0 :=
  fun h => zmodPos_ne_zero m i (neg_eq_zero.mp h)

private def zmodFold (m : ℕ) (x : ZMod (2 * m + 1)) (hx : x ≠ 0) : Fin m :=
  if h : x.val ≤ m then
    ⟨x.val - 1, by
      have hpos : 0 < x.val :=
        Nat.pos_of_ne_zero (fun h0 => hx (ZMod.val_injective _ (by rwa [ZMod.val_zero])))
      omega⟩
  else
    ⟨2 * m - x.val, by have := x.val_lt; omega⟩

private def zmodSgn (m : ℕ) (x : ZMod (2 * m + 1)) : Bool :=
  decide (x.val ≤ m)

private lemma zmodFold_congr {m : ℕ} {x y : ZMod (2 * m + 1)} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x = y) : zmodFold m x hx = zmodFold m y hy := by
  subst h; rfl

private lemma zmodFold_pos (m : ℕ) (i : Fin m) :
    zmodFold m (zmodPos m i) (zmodPos_ne_zero m i) = i := by
  unfold zmodFold
  have hle : (zmodPos m i).val ≤ m := by rw [zmodPos_val]; omega
  simp only [hle, ↓reduceDIte]
  exact Fin.ext (by dsimp only; rw [zmodPos_val]; omega)

private lemma zmodFold_neg_pos (m : ℕ) (i : Fin m) :
    zmodFold m (-zmodPos m i) (neg_zmodPos_ne_zero m i) = i := by
  unfold zmodFold
  have hgt : ¬(-zmodPos m i).val ≤ m := by rw [neg_zmodPos_val]; omega
  simp only [hgt, ↓reduceDIte]
  exact Fin.ext (by dsimp only; rw [neg_zmodPos_val]; omega)

private lemma zmodSgn_pos (m : ℕ) (i : Fin m) : zmodSgn m (zmodPos m i) = true := by
  unfold zmodSgn
  rw [zmodPos_val]
  exact decide_eq_true (by omega)

private lemma zmodSgn_neg_pos (m : ℕ) (i : Fin m) : zmodSgn m (-zmodPos m i) = false := by
  unfold zmodSgn
  rw [neg_zmodPos_val]
  exact decide_eq_false (by omega)

private lemma zmod_odd_cases (m : ℕ) (x : ZMod (2 * m + 1)) :
    x = 0 ∨ (∃ i : Fin m, x = zmodPos m i) ∨ (∃ i : Fin m, x = -zmodPos m i) := by
  by_cases hx : x = 0
  · exact Or.inl hx
  · have hpos : 0 < x.val :=
      Nat.pos_of_ne_zero (fun h0 => hx (ZMod.val_injective _ (by rwa [ZMod.val_zero])))
    by_cases hle : x.val ≤ m
    · refine Or.inr (Or.inl ⟨⟨x.val - 1, by omega⟩, ZMod.val_injective _ ?_⟩)
      rw [zmodPos_val]
      dsimp only
      omega
    · refine Or.inr (Or.inr ⟨⟨2 * m - x.val, by have := x.val_lt; omega⟩, ZMod.val_injective _ ?_⟩)
      rw [neg_zmodPos_val]
      dsimp only
      have := x.val_lt
      omega

private lemma zmod_reconstruct (m : ℕ) (x : ZMod (2 * m + 1)) (hx : x ≠ 0) :
    x = if zmodSgn m x then zmodPos m (zmodFold m x hx) else -zmodPos m (zmodFold m x hx) := by
  rcases zmod_odd_cases m x with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (hx rfl).elim
  · rw [zmodSgn_pos, zmodFold_pos]; rfl
  · rw [zmodSgn_neg_pos, zmodFold_neg_pos]; rfl

private lemma odd_perm_map_zero {m : ℕ} (f : ZMod (2 * m + 1) → ZMod (2 * m + 1))
    (hf : ∀ x, f (-x) = -f x) : f 0 = 0 := by
  have hfix : f 0 + f 0 = 0 := by
    have h0 := hf 0
    rw [neg_zero] at h0
    exact add_eq_zero_iff_eq_neg.mpr h0
  have hdvd : (2 * m + 1) ∣ ((f 0).val + (f 0).val) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
    exact hfix
  rcases hdvd with ⟨q, hq⟩
  have hlt := (f 0).val_lt
  have hq_lt : q < 2 := by nlinarith
  have hq_cases : q = 0 ∨ q = 1 := by omega
  rcases hq_cases with rfl | rfl
  · exact ZMod.val_injective _ (by rw [ZMod.val_zero]; omega)
  · omega

private def signedPermFun (m : ℕ) (σ : Equiv.Perm (Fin m)) (sgn : Fin m → Bool)
    (x : ZMod (2 * m + 1)) : ZMod (2 * m + 1) :=
  if hx : x = 0 then 0
  else if sgn (zmodFold m x hx) == zmodSgn m x then zmodPos m (σ (zmodFold m x hx))
  else -zmodPos m (σ (zmodFold m x hx))

private lemma signedPermFun_zero (m : ℕ) (σ : Equiv.Perm (Fin m)) (sgn : Fin m → Bool) :
    signedPermFun m σ sgn 0 = 0 := by
  simp [signedPermFun]

private lemma signedPermFun_pos (m : ℕ) (σ : Equiv.Perm (Fin m)) (sgn : Fin m → Bool) (i : Fin m) :
    signedPermFun m σ sgn (zmodPos m i) =
      if sgn i then zmodPos m (σ i) else -zmodPos m (σ i) := by
  unfold signedPermFun
  simp only [zmodPos_ne_zero, ↓reduceDIte, zmodFold_pos, zmodSgn_pos]
  cases sgn i <;> rfl

private lemma signedPermFun_neg_pos (m : ℕ) (σ : Equiv.Perm (Fin m)) (sgn : Fin m → Bool)
    (i : Fin m) :
    signedPermFun m σ sgn (-zmodPos m i) =
      -(if sgn i then zmodPos m (σ i) else -zmodPos m (σ i)) := by
  unfold signedPermFun
  simp only [neg_zmodPos_ne_zero, ↓reduceDIte, zmodFold_neg_pos, zmodSgn_neg_pos]
  cases sgn i <;> simp

private lemma signedPermFun_neg (m : ℕ) (σ : Equiv.Perm (Fin m)) (sgn : Fin m → Bool)
    (x : ZMod (2 * m + 1)) :
    signedPermFun m σ sgn (-x) = -signedPermFun m σ sgn x := by
  rcases zmod_odd_cases m x with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [signedPermFun_zero]
  · rw [signedPermFun_neg_pos, signedPermFun_pos]
  · rw [neg_neg, signedPermFun_pos, signedPermFun_neg_pos, neg_neg]

private lemma signedPermFun_left_inv (m : ℕ) (σ : Equiv.Perm (Fin m)) (sgn : Fin m → Bool)
    (x : ZMod (2 * m + 1)) :
    signedPermFun m σ.symm (fun j => sgn (σ.symm j)) (signedPermFun m σ sgn x) = x := by
  rcases zmod_odd_cases m x with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · simp [signedPermFun_zero]
  · rw [signedPermFun_pos]
    cases hs : sgn i
    · simp only [Bool.false_eq_true, ↓reduceIte, signedPermFun_neg_pos, Equiv.symm_apply_apply,
        hs, neg_neg]
    · simp only [↓reduceIte, signedPermFun_pos, Equiv.symm_apply_apply, hs]
  · rw [signedPermFun_neg_pos]
    cases hs : sgn i
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, signedPermFun_pos,
        Equiv.symm_apply_apply, hs]
    · simp only [↓reduceIte, signedPermFun_neg_pos, Equiv.symm_apply_apply, hs]

private lemma signedPermFun_right_inv (m : ℕ) (σ : Equiv.Perm (Fin m)) (sgn : Fin m → Bool)
    (x : ZMod (2 * m + 1)) :
    signedPermFun m σ sgn (signedPermFun m σ.symm (fun j => sgn (σ.symm j)) x) = x := by
  rcases zmod_odd_cases m x with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [signedPermFun_zero]
  · rw [signedPermFun_pos]
    cases hs : sgn (σ.symm j)
    · simp only [Bool.false_eq_true, ↓reduceIte, signedPermFun_neg_pos, Equiv.apply_symm_apply,
        hs, neg_neg]
    · simp only [↓reduceIte, signedPermFun_pos, Equiv.apply_symm_apply, hs]
  · rw [signedPermFun_neg_pos]
    cases hs : sgn (σ.symm j)
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_neg, signedPermFun_pos,
        Equiv.apply_symm_apply, hs]
    · simp only [↓reduceIte, signedPermFun_neg_pos, Equiv.apply_symm_apply, hs]

/-- Fixed-point count for an even reflection `sr k` when `n` is odd:
writing `m = (n - 1) / 2`, `#Fix(sr k) = m! * 2 ^ m`. -/
theorem card_fixedBy_sr_even_of_odd {n : ℕ} [NeZero n] (hodd : Odd n)
    (k : ZMod (2 * n)) (hk : k.val % 2 = 0) :
    Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.sr k)) =
      Nat.factorial ((n - 1) / 2) * 2 ^ ((n - 1) / 2) := by
  classical
  -- Conjugate `sr k` by `r (-k / 2)` so it suffices to count fixed points of `sr 0`.
  let h : ZMod (2 * n) := ((k.val / 2 : ℕ) : ZMod (2 * n))
  have h2h : h + h = k := by
    have hdiv : k.val / 2 + k.val / 2 = k.val := by omega
    calc h + h = ((k.val / 2 + k.val / 2 : ℕ) : ZMod (2 * n)) := (Nat.cast_add _ _).symm
      _ = k := by rw [hdiv, ZMod.natCast_zmod_val]
  have hconj : DihedralGroup.r (-h) * DihedralGroup.sr (0 : ZMod (2 * n)) *
      (DihedralGroup.r (-h))⁻¹ = DihedralGroup.sr k := by
    have hinv_r : (DihedralGroup.r (-h))⁻¹ = DihedralGroup.r h := by
      change DihedralGroup.r (-(-h)) = DihedralGroup.r h
      rw [neg_neg]
    rw [DihedralGroup.r_mul_sr, hinv_r, DihedralGroup.sr_mul_r]
    congr 1
    rw [zero_sub, neg_neg, h2h]
  have hcard_conj :
      Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.sr k)) =
      Fintype.card (MulAction.fixedBy (ParityMatching n)
        (DihedralGroup.sr (0 : ZMod (2 * n)))) := by
    let g := DihedralGroup.r (-h)
    let eqv : MulAction.fixedBy (ParityMatching n) (DihedralGroup.sr (0 : ZMod (2 * n))) ≃
        MulAction.fixedBy (ParityMatching n) (DihedralGroup.sr k) :=
      { toFun := fun ⟨M, hM⟩ =>
          ⟨g • M, by
            change DihedralGroup.sr k • (g • M) = g • M
            rw [← hconj, mul_smul, mul_smul, inv_smul_smul, hM]⟩
        invFun := fun ⟨M, hM⟩ =>
          ⟨g⁻¹ • M, by
            change DihedralGroup.sr (0 : ZMod (2 * n)) • (g⁻¹ • M) = g⁻¹ • M
            have h1 : g • (DihedralGroup.sr (0 : ZMod (2 * n)) • (g⁻¹ • M)) = M := by
              rw [← mul_smul, ← mul_smul, hconj, hM]
            exact smul_left_cancel g (by rw [h1, smul_inv_smul])⟩
        left_inv := fun ⟨M, _⟩ => Subtype.ext (inv_smul_smul g M)
        right_inv := fun ⟨M, _⟩ => Subtype.ext (smul_inv_smul g M) }
    exact (Fintype.card_congr eqv).symm
  rw [hcard_conj]
  rcases hodd with ⟨m, rfl⟩
  have hm_eq : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm_eq]
  -- Step 1: `Fix(sr 0)` on `ParityMatching (2m + 1)` corresponds to odd permutations of
  -- `ZMod (2m + 1)`, i.e. `g : Equiv.Perm (ZMod (2m + 1))` with `∀ i, g (-i) = -g i`.
  have he1 : Nonempty (MulAction.fixedBy (ParityMatching (2 * m + 1))
      (DihedralGroup.sr (0 : ZMod (2 * (2 * m + 1)))) ≃
      { g : Equiv.Perm (ZMod (2 * m + 1)) // ∀ i, g (-i) = -g i }) := ⟨
    { toFun := fun ⟨M, hM⟩ =>
        have hMneg : ∀ x, M.mate (-x) = -M.mate x := fun x => by
          have := (mem_fixedBy_sr_iff (0 : ZMod (2 * (2 * m + 1))) M).mp hM x
          simpa using this
        let f : ZMod (2 * m + 1) → ZMod (2 * m + 1) := fun i =>
          (((M.mate (oddEvenEmb m i) - ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1)))).val / 2 : ℕ) :
            ZMod (2 * m + 1))
        let fInv : ZMod (2 * m + 1) → ZMod (2 * m + 1) := fun j =>
          (((M.mate (oddOddEmb m j)).val / 2 : ℕ) : ZMod (2 * m + 1))
        have hf_eq : ∀ i, oddOddEmb m (f i) = M.mate (oddEvenEmb m i) := fun i =>
          oddOddEmb_half m _ (fun h0 =>
            M.parity_flip (oddEvenEmb m i) (h0.trans (sideParity_oddEvenEmb m i).symm))
        have hfInv_eq : ∀ j, oddEvenEmb m (fInv j) = M.mate (oddOddEmb m j) := fun j =>
          oddEvenEmb_half m _ (by
            have hne := M.parity_flip (oddOddEmb m j)
            rw [sideParity_oddOddEmb] at hne
            exact (zmod2_eq_zero_or_one _).resolve_right hne)
        ⟨{ toFun := f
           invFun := fInv
           left_inv := fun i => oddEvenEmb_inj m (by rw [hfInv_eq, hf_eq, M.involutive])
           right_inv := fun j => oddOddEmb_inj m (by rw [hf_eq, hfInv_eq, M.involutive]) },
         fun i => oddOddEmb_inj m (by
           dsimp only [Equiv.coe_fn_mk]
           rw [hf_eq, oddEvenEmb_neg, hMneg, oddOddEmb_neg, ← hf_eq])⟩
      invFun := fun ⟨g, hg⟩ =>
        have hg_symm : ∀ j, g.symm (-j) = -g.symm j := fun j =>
          g.injective (by rw [Equiv.apply_symm_apply, hg, Equiv.apply_symm_apply])
        let mate : ZMod (2 * (2 * m + 1)) → ZMod (2 * (2 * m + 1)) := fun x =>
          if sideParity (2 * m + 1) x = 0 then
            oddOddEmb m (g ((x.val / 2 : ℕ) : ZMod (2 * m + 1)))
          else
            oddEvenEmb m (g.symm
              (((x - ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1)))).val / 2 : ℕ) :
                ZMod (2 * m + 1)))
        have hmate_even : ∀ i, mate (oddEvenEmb m i) = oddOddEmb m (g i) := fun i => by
          simp only [mate, sideParity_oddEvenEmb, ↓reduceIte, oddEvenEmb_half_apply]
        have hmate_odd : ∀ j, mate (oddOddEmb m j) = oddEvenEmb m (g.symm j) := fun j => by
          have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [mate, sideParity_oddOddEmb, h10, ↓reduceIte, oddOddEmb_half_apply]
        ⟨{ mate := mate
           involutive := fun x => by
             rcases oddEvenEmb_or_oddOddEmb m x with ⟨i, rfl⟩ | ⟨j, rfl⟩
             · rw [hmate_even, hmate_odd, Equiv.symm_apply_apply]
             · rw [hmate_odd, hmate_even, Equiv.apply_symm_apply]
           parity_flip := fun x => by
             have h10 : (1 : ZMod 2) ≠ 0 := by decide
             rcases oddEvenEmb_or_oddOddEmb m x with ⟨i, rfl⟩ | ⟨j, rfl⟩
             · rw [hmate_even, sideParity_oddOddEmb, sideParity_oddEvenEmb]; exact h10
             · rw [hmate_odd, sideParity_oddEvenEmb, sideParity_oddOddEmb]; exact h10.symm },
         (mem_fixedBy_sr_iff (0 : ZMod (2 * (2 * m + 1))) _).mpr fun x => by
           simp only [zero_sub]
           rcases oddEvenEmb_or_oddOddEmb m x with ⟨i, rfl⟩ | ⟨j, rfl⟩
           · rw [← oddEvenEmb_neg, hmate_even, hmate_even, hg, oddOddEmb_neg]
           · rw [← oddOddEmb_neg, hmate_odd, hmate_odd, hg_symm, oddEvenEmb_neg]⟩
      left_inv := fun ⟨M, hM⟩ => by
        apply Subtype.ext
        ext x
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        rcases oddEvenEmb_or_oddOddEmb m x with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · simp only [sideParity_oddEvenEmb, ↓reduceIte, oddEvenEmb_half_apply, Equiv.coe_fn_mk]
          exact oddOddEmb_half m _ (fun h0 =>
            M.parity_flip (oddEvenEmb m i) (h0.trans (sideParity_oddEvenEmb m i).symm))
        · simp only [sideParity_oddOddEmb, h10, ↓reduceIte, oddOddEmb_half_apply,
            Equiv.coe_fn_symm_mk]
          refine oddEvenEmb_half m _ ?_
          have hne := M.parity_flip (oddOddEmb m j)
          rw [sideParity_oddOddEmb] at hne
          exact (zmod2_eq_zero_or_one _).resolve_right hne
      right_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        ext i
        simp only [Equiv.coe_fn_mk, sideParity_oddEvenEmb, ↓reduceIte, oddEvenEmb_half_apply,
          oddOddEmb_half_apply] }⟩
  -- Step 2: Odd permutations of `ZMod (2m + 1)` biject with `Equiv.Perm (Fin m) × (Fin m → Bool)`.
  have he2 : Nonempty ({ g : Equiv.Perm (ZMod (2 * m + 1)) // ∀ i, g (-i) = -g i } ≃
      Equiv.Perm (Fin m) × (Fin m → Bool)) := ⟨
    { toFun := fun ⟨g, hg⟩ =>
        have hg0 : g 0 = 0 := odd_perm_map_zero g hg
        have hg_symm : ∀ x, g.symm (-x) = -g.symm x := fun x =>
          g.injective (by rw [Equiv.apply_symm_apply, hg, Equiv.apply_symm_apply])
        have hgs0 : g.symm 0 = 0 := odd_perm_map_zero g.symm hg_symm
        have hne : ∀ i : Fin m, g (zmodPos m i) ≠ 0 := fun i h =>
          zmodPos_ne_zero m i (g.injective (h.trans hg0.symm))
        have hne_s : ∀ j : Fin m, g.symm (zmodPos m j) ≠ 0 := fun j h =>
          zmodPos_ne_zero m j (g.symm.injective (h.trans hgs0.symm))
        let σ : Equiv.Perm (Fin m) :=
          { toFun := fun i => zmodFold m (g (zmodPos m i)) (hne i)
            invFun := fun j => zmodFold m (g.symm (zmodPos m j)) (hne_s j)
            left_inv := fun i => by
              dsimp only
              have hrec := zmod_reconstruct m (g (zmodPos m i)) (hne i)
              cases hs : zmodSgn m (g (zmodPos m i))
              · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hrec
                have h2 : g.symm (zmodPos m (zmodFold m (g (zmodPos m i)) (hne i))) =
                    -zmodPos m i := by
                  apply g.injective
                  rw [Equiv.apply_symm_apply, hg]
                  exact ((congrArg Neg.neg hrec).trans (neg_neg _)).symm
                rw [zmodFold_congr _ (neg_zmodPos_ne_zero m i) h2, zmodFold_neg_pos]
              · simp only [hs, ↓reduceIte] at hrec
                have h2 : g.symm (zmodPos m (zmodFold m (g (zmodPos m i)) (hne i))) =
                    zmodPos m i := by
                  apply g.injective
                  rw [Equiv.apply_symm_apply]
                  exact hrec.symm
                rw [zmodFold_congr _ (zmodPos_ne_zero m i) h2, zmodFold_pos]
            right_inv := fun j => by
              dsimp only
              have hrec := zmod_reconstruct m (g.symm (zmodPos m j)) (hne_s j)
              cases hs : zmodSgn m (g.symm (zmodPos m j))
              · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hrec
                have h2 : g (zmodPos m (zmodFold m (g.symm (zmodPos m j)) (hne_s j))) =
                    -zmodPos m j := by
                  apply g.symm.injective
                  rw [Equiv.symm_apply_apply, hg_symm]
                  exact ((congrArg Neg.neg hrec).trans (neg_neg _)).symm
                rw [zmodFold_congr _ (neg_zmodPos_ne_zero m j) h2, zmodFold_neg_pos]
              · simp only [hs, ↓reduceIte] at hrec
                have h2 : g (zmodPos m (zmodFold m (g.symm (zmodPos m j)) (hne_s j))) =
                    zmodPos m j := by
                  apply g.symm.injective
                  rw [Equiv.symm_apply_apply]
                  exact hrec.symm
                rw [zmodFold_congr _ (zmodPos_ne_zero m j) h2, zmodFold_pos] }
        (σ, fun i => zmodSgn m (g (zmodPos m i)))
      invFun := fun ⟨σ, sgn⟩ =>
        ⟨{ toFun := signedPermFun m σ sgn
           invFun := signedPermFun m σ.symm (fun j => sgn (σ.symm j))
           left_inv := signedPermFun_left_inv m σ sgn
           right_inv := signedPermFun_right_inv m σ sgn },
         signedPermFun_neg m σ sgn⟩
      left_inv := fun ⟨g, hg⟩ => by
        apply Subtype.ext
        ext x
        have hg0 : g 0 = 0 := odd_perm_map_zero g hg
        rcases zmod_odd_cases m x with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
        · dsimp only [Equiv.coe_fn_mk]
          rw [signedPermFun_zero, hg0]
        · dsimp only [Equiv.coe_fn_mk]
          rw [signedPermFun_pos]
          have hne : g (zmodPos m i) ≠ 0 := fun h =>
            zmodPos_ne_zero m i (g.injective (h.trans hg0.symm))
          exact (zmod_reconstruct m (g (zmodPos m i)) hne).symm
        · dsimp only [Equiv.coe_fn_mk]
          rw [signedPermFun_neg_pos, hg]
          have hne : g (zmodPos m i) ≠ 0 := fun h =>
            zmodPos_ne_zero m i (g.injective (h.trans hg0.symm))
          exact congrArg Neg.neg (zmod_reconstruct m (g (zmodPos m i)) hne).symm
      right_inv := fun ⟨σ, sgn⟩ => by
        apply Prod.ext
        · ext i
          dsimp only [Equiv.coe_fn_mk]
          have hval := signedPermFun_pos m σ sgn i
          cases hs : sgn i
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hval
            rw [zmodFold_congr _ (neg_zmodPos_ne_zero m (σ i)) hval, zmodFold_neg_pos]
          · simp only [hs, ↓reduceIte] at hval
            rw [zmodFold_congr _ (zmodPos_ne_zero m (σ i)) hval, zmodFold_pos]
        · funext i
          dsimp only [Equiv.coe_fn_mk]
          rw [signedPermFun_pos]
          cases sgn i
          · simp only [Bool.false_eq_true, ↓reduceIte, zmodSgn_neg_pos]
          · simp only [↓reduceIte, zmodSgn_pos] }⟩
  rcases he1 with ⟨e1⟩
  rcases he2 with ⟨e2⟩
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### Burnside's lemma orbit counts for $n = 2, \dots, 7$ (`main.tex:285`) -/

private lemma burnside_dihedral (n : ℕ) [NeZero n] :
    (∑ k : ZMod (2 * n),
        Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.r k))) +
    (∑ k : ZMod (2 * n),
        Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.sr k))) =
      Nat.card (MulAction.orbitRel.Quotient (DihedralGroup (2 * n)) (ParityMatching n)) *
        (4 * n) := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (DihedralGroup (2 * n)) (ParityMatching n)
  have hcardG : Fintype.card (DihedralGroup (2 * n)) = 4 * n := by
    rw [DihedralGroup.card]; ring
  rw [hcardG] at hburn
  rw [← hburn]
  let eG : ZMod (2 * n) ⊕ ZMod (2 * n) ≃ DihedralGroup (2 * n) :=
    { toFun := Sum.elim DihedralGroup.r DihedralGroup.sr
      invFun := fun g => match g with
        | DihedralGroup.r k => Sum.inl k
        | DihedralGroup.sr k => Sum.inr k
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun g => by cases g <;> rfl }
  rw [← Equiv.sum_comp eG, Fintype.sum_sum_type]
  rfl

private lemma sum_zmod_nat {m : ℕ} [NeZero m] (f : ZMod m → ℕ) :
    ∑ k : ZMod m, f k = ∑ i : Fin m, f (i.val : ZMod m) := by
  refine Fintype.sum_equiv
    { toFun := fun k => ⟨k.val, k.val_lt⟩
      invFun := fun i => (i.val : ZMod m)
      left_inv := fun k => ZMod.natCast_zmod_val k
      right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
    f (fun i => f (i.val : ZMod m)) ?_
  intro k
  dsimp only [Equiv.coe_fn_mk]
  rw [ZMod.natCast_zmod_val]

private lemma sum_zmod_4 (f : ZMod (2 * 2) → ℕ) :
    ∑ k : ZMod (2 * 2), f k = f 0 + f 1 + f 2 + f 3 := by
  rw [sum_zmod_nat, ← Equiv.sum_comp (finCongr (show 4 = 2 * 2 from rfl))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, finCongr_apply, Fin.val_cast,
    Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring

private lemma sum_zmod_6 (f : ZMod (2 * 3) → ℕ) :
    ∑ k : ZMod (2 * 3), f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [sum_zmod_nat, ← Equiv.sum_comp (finCongr (show 6 = 2 * 3 from rfl))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, finCongr_apply, Fin.val_cast,
    Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring

private lemma sum_zmod_8 (f : ZMod (2 * 4) → ℕ) :
    ∑ k : ZMod (2 * 4), f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [sum_zmod_nat, ← Equiv.sum_comp (finCongr (show 8 = 2 * 4 from rfl))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, finCongr_apply, Fin.val_cast,
    Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring

private lemma sum_zmod_10 (f : ZMod (2 * 5) → ℕ) :
    ∑ k : ZMod (2 * 5), f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  rw [sum_zmod_nat, ← Equiv.sum_comp (finCongr (show 10 = 2 * 5 from rfl))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, finCongr_apply, Fin.val_cast,
    Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring

private lemma sum_zmod_12 (f : ZMod (2 * 6) → ℕ) :
    ∑ k : ZMod (2 * 6), f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  rw [sum_zmod_nat, ← Equiv.sum_comp (finCongr (show 12 = 2 * 6 from rfl))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, finCongr_apply, Fin.val_cast,
    Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring

private lemma sum_zmod_14 (f : ZMod (2 * 7) → ℕ) :
    ∑ k : ZMod (2 * 7), f k =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [sum_zmod_nat, ← Equiv.sum_comp (finCongr (show 14 = 2 * 7 from rfl))]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, finCongr_apply, Fin.val_cast,
    Fin.val_zero, Fin.val_succ, zero_add, Nat.reduceAdd, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat]
  ring

/-- Section 3.1 (`main.tex:285`): for `n = 2` (quadrilateral), there is `1` non-isomorphic
conforming side-pair pattern modulo $D_4$. -/
theorem card_sidePairing_orbits_two :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup (2 * 2)) (ParityMatching 2)) = 1 := by
  have hb := burnside_dihedral 2
  have hsum_r :
      ∑ k : ZMod (2 * 2),
        Fintype.card (MulAction.fixedBy (ParityMatching 2) (DihedralGroup.r k)) = 4 := by
    rw [sum_zmod_4]
    have h0 := card_fixedBy_r_even (n := 2) (0 : ZMod (2 * 2)) (by decide)
    have h1 := card_fixedBy_r_coprime (n := 2) (1 : ZMod (2 * 2)) (by decide)
    have h2 := card_fixedBy_r_even (n := 2) (2 : ZMod (2 * 2)) (by decide)
    have h3 := card_fixedBy_r_coprime (n := 2) (3 : ZMod (2 * 2)) (by decide)
    rw [h0, h1, h2, h3]
    simp only [show (0 : ZMod (2 * 2)).val = 0 from rfl,
      show (2 : ZMod (2 * 2)).val = 2 from rfl]
    norm_num [Nat.factorial, Nat.odd_iff]
  have hsum_sr :
      ∑ k : ZMod (2 * 2),
        Fintype.card (MulAction.fixedBy (ParityMatching 2) (DihedralGroup.sr k)) = 4 := by
    rw [sum_zmod_4]
    have h0 := card_fixedBy_sr_even_of_even (n := 2) ⟨1, rfl⟩ (0 : ZMod (2 * 2)) (by decide)
    have h1 := card_fixedBy_sr_odd (n := 2) (1 : ZMod (2 * 2)) (by decide)
    have h2 := card_fixedBy_sr_even_of_even (n := 2) ⟨1, rfl⟩ (2 : ZMod (2 * 2)) (by decide)
    have h3 := card_fixedBy_sr_odd (n := 2) (3 : ZMod (2 * 2)) (by decide)
    rw [h0, h1, h2, h3]
    norm_num [involutionCount_two]
  rw [hsum_r, hsum_sr] at hb
  omega

/-- Section 3.1 (`main.tex:285`): for `n = 3` (hexagon), there are `3` non-isomorphic
conforming side-pair patterns modulo $D_6$. -/
theorem card_sidePairing_orbits_three :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup (2 * 3)) (ParityMatching 3)) = 3 := by
  have hb := burnside_dihedral 3
  have hsum_r :
      ∑ k : ZMod (2 * 3),
        Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.r k)) = 18 := by
    rw [sum_zmod_6]
    have h0 := card_fixedBy_r_even (n := 3) (0 : ZMod (2 * 3)) (by decide)
    have h1 := card_fixedBy_r_coprime (n := 3) (1 : ZMod (2 * 3)) (by decide)
    have h2 := card_fixedBy_r_even (n := 3) (2 : ZMod (2 * 3)) (by decide)
    have h3 := card_fixedBy_r_half_odd (n := 3) ⟨1, rfl⟩
    rw [Nat.cast_ofNat] at h3
    have h4 := card_fixedBy_r_even (n := 3) (4 : ZMod (2 * 3)) (by decide)
    have h5 := card_fixedBy_r_coprime (n := 3) (5 : ZMod (2 * 3)) (by decide)
    rw [h0, h1, h2, h3, h4, h5]
    simp only [show (0 : ZMod (2 * 3)).val = 0 from rfl,
      show (2 : ZMod (2 * 3)).val = 2 from rfl,
      show (4 : ZMod (2 * 3)).val = 4 from rfl]
    norm_num [Nat.factorial, involutionCount_three, Nat.odd_iff]
  have hsum_sr :
      ∑ k : ZMod (2 * 3),
        Fintype.card (MulAction.fixedBy (ParityMatching 3) (DihedralGroup.sr k)) = 18 := by
    rw [sum_zmod_6]
    have h0 := card_fixedBy_sr_even_of_odd (n := 3) ⟨1, rfl⟩ (0 : ZMod (2 * 3)) (by decide)
    have h1 := card_fixedBy_sr_odd (n := 3) (1 : ZMod (2 * 3)) (by decide)
    have h2 := card_fixedBy_sr_even_of_odd (n := 3) ⟨1, rfl⟩ (2 : ZMod (2 * 3)) (by decide)
    have h3 := card_fixedBy_sr_odd (n := 3) (3 : ZMod (2 * 3)) (by decide)
    have h4 := card_fixedBy_sr_even_of_odd (n := 3) ⟨1, rfl⟩ (4 : ZMod (2 * 3)) (by decide)
    have h5 := card_fixedBy_sr_odd (n := 3) (5 : ZMod (2 * 3)) (by decide)
    rw [h0, h1, h2, h3, h4, h5]
    norm_num [Nat.factorial, involutionCount_three]
  rw [hsum_r, hsum_sr] at hb
  omega

/-- Section 3.1 (`main.tex:285`): for `n = 4` (octagon), there are `5` non-isomorphic
conforming side-pair patterns modulo $D_8$. -/
theorem card_sidePairing_orbits_four :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup (2 * 4)) (ParityMatching 4)) = 5 := by
  have hb := burnside_dihedral 4
  have hsum_r :
      ∑ k : ZMod (2 * 4),
        Fintype.card (MulAction.fixedBy (ParityMatching 4) (DihedralGroup.r k)) = 40 := by
    rw [sum_zmod_8]
    have h0 := card_fixedBy_r_even (n := 4) (0 : ZMod (2 * 4)) (by decide)
    have h1 := card_fixedBy_r_coprime (n := 4) (1 : ZMod (2 * 4)) (by decide)
    have h2 := card_fixedBy_r_even (n := 4) (2 : ZMod (2 * 4)) (by decide)
    have h3 := card_fixedBy_r_coprime (n := 4) (3 : ZMod (2 * 4)) (by decide)
    have h4 := card_fixedBy_r_even (n := 4) (4 : ZMod (2 * 4)) (by decide)
    have h5 := card_fixedBy_r_coprime (n := 4) (5 : ZMod (2 * 4)) (by decide)
    have h6 := card_fixedBy_r_even (n := 4) (6 : ZMod (2 * 4)) (by decide)
    have h7 := card_fixedBy_r_coprime (n := 4) (7 : ZMod (2 * 4)) (by decide)
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    simp only [show (0 : ZMod (2 * 4)).val = 0 from rfl,
      show (2 : ZMod (2 * 4)).val = 2 from rfl,
      show (4 : ZMod (2 * 4)).val = 4 from rfl,
      show (6 : ZMod (2 * 4)).val = 6 from rfl]
    norm_num [Nat.factorial, Nat.odd_iff]
  have hsum_sr :
      ∑ k : ZMod (2 * 4),
        Fintype.card (MulAction.fixedBy (ParityMatching 4) (DihedralGroup.sr k)) = 40 := by
    rw [sum_zmod_8]
    have h0 := card_fixedBy_sr_even_of_even (n := 4) ⟨2, rfl⟩ (0 : ZMod (2 * 4)) (by decide)
    have h1 := card_fixedBy_sr_odd (n := 4) (1 : ZMod (2 * 4)) (by decide)
    have h2 := card_fixedBy_sr_even_of_even (n := 4) ⟨2, rfl⟩ (2 : ZMod (2 * 4)) (by decide)
    have h3 := card_fixedBy_sr_odd (n := 4) (3 : ZMod (2 * 4)) (by decide)
    have h4 := card_fixedBy_sr_even_of_even (n := 4) ⟨2, rfl⟩ (4 : ZMod (2 * 4)) (by decide)
    have h5 := card_fixedBy_sr_odd (n := 4) (5 : ZMod (2 * 4)) (by decide)
    have h6 := card_fixedBy_sr_even_of_even (n := 4) ⟨2, rfl⟩ (6 : ZMod (2 * 4)) (by decide)
    have h7 := card_fixedBy_sr_odd (n := 4) (7 : ZMod (2 * 4)) (by decide)
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    norm_num [involutionCount_four]
  rw [hsum_r, hsum_sr] at hb
  omega

/-- Section 3.1 (`main.tex:285`): for `n = 5` (decagon), there are `17` non-isomorphic
conforming side-pair patterns modulo $D_{10}$. -/
theorem card_sidePairing_orbits_five :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup (2 * 5)) (ParityMatching 5)) = 17 := by
  have hb := burnside_dihedral 5
  have hsum_r :
      ∑ k : ZMod (2 * 5),
        Fintype.card (MulAction.fixedBy (ParityMatching 5) (DihedralGroup.r k)) = 170 := by
    rw [sum_zmod_10]
    have h0 := card_fixedBy_r_even (n := 5) (0 : ZMod (2 * 5)) (by decide)
    have h1 := card_fixedBy_r_coprime (n := 5) (1 : ZMod (2 * 5)) (by decide)
    have h2 := card_fixedBy_r_even (n := 5) (2 : ZMod (2 * 5)) (by decide)
    have h3 := card_fixedBy_r_coprime (n := 5) (3 : ZMod (2 * 5)) (by decide)
    have h4 := card_fixedBy_r_even (n := 5) (4 : ZMod (2 * 5)) (by decide)
    have h5 := card_fixedBy_r_half_odd (n := 5) ⟨2, rfl⟩
    rw [Nat.cast_ofNat] at h5
    have h6 := card_fixedBy_r_even (n := 5) (6 : ZMod (2 * 5)) (by decide)
    have h7 := card_fixedBy_r_coprime (n := 5) (7 : ZMod (2 * 5)) (by decide)
    have h8 := card_fixedBy_r_even (n := 5) (8 : ZMod (2 * 5)) (by decide)
    have h9 := card_fixedBy_r_coprime (n := 5) (9 : ZMod (2 * 5)) (by decide)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    simp only [show (0 : ZMod (2 * 5)).val = 0 from rfl,
      show (2 : ZMod (2 * 5)).val = 2 from rfl,
      show (4 : ZMod (2 * 5)).val = 4 from rfl,
      show (6 : ZMod (2 * 5)).val = 6 from rfl,
      show (8 : ZMod (2 * 5)).val = 8 from rfl]
    norm_num [Nat.factorial, involutionCount_five, Nat.odd_iff]
  have hsum_sr :
      ∑ k : ZMod (2 * 5),
        Fintype.card (MulAction.fixedBy (ParityMatching 5) (DihedralGroup.sr k)) = 170 := by
    rw [sum_zmod_10]
    have h0 := card_fixedBy_sr_even_of_odd (n := 5) ⟨2, rfl⟩ (0 : ZMod (2 * 5)) (by decide)
    have h1 := card_fixedBy_sr_odd (n := 5) (1 : ZMod (2 * 5)) (by decide)
    have h2 := card_fixedBy_sr_even_of_odd (n := 5) ⟨2, rfl⟩ (2 : ZMod (2 * 5)) (by decide)
    have h3 := card_fixedBy_sr_odd (n := 5) (3 : ZMod (2 * 5)) (by decide)
    have h4 := card_fixedBy_sr_even_of_odd (n := 5) ⟨2, rfl⟩ (4 : ZMod (2 * 5)) (by decide)
    have h5 := card_fixedBy_sr_odd (n := 5) (5 : ZMod (2 * 5)) (by decide)
    have h6 := card_fixedBy_sr_even_of_odd (n := 5) ⟨2, rfl⟩ (6 : ZMod (2 * 5)) (by decide)
    have h7 := card_fixedBy_sr_odd (n := 5) (7 : ZMod (2 * 5)) (by decide)
    have h8 := card_fixedBy_sr_even_of_odd (n := 5) ⟨2, rfl⟩ (8 : ZMod (2 * 5)) (by decide)
    have h9 := card_fixedBy_sr_odd (n := 5) (9 : ZMod (2 * 5)) (by decide)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
    norm_num [Nat.factorial, involutionCount_five]
  rw [hsum_r, hsum_sr] at hb
  omega

/-- Section 3.1 (`main.tex:285`): for `n = 6` (dodecagon), there are `53` non-isomorphic
conforming side-pair patterns modulo $D_{12}$. -/
theorem card_sidePairing_orbits_six :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup (2 * 6)) (ParityMatching 6)) = 53 := by
  have hb := burnside_dihedral 6
  have hsum_r :
      ∑ k : ZMod (2 * 6),
        Fintype.card (MulAction.fixedBy (ParityMatching 6) (DihedralGroup.r k)) = 816 := by
    rw [sum_zmod_12]
    have h0 := card_fixedBy_r_even (n := 6) (0 : ZMod (2 * 6)) (by decide)
    have h1 := card_fixedBy_r_coprime (n := 6) (1 : ZMod (2 * 6)) (by decide)
    have h2 := card_fixedBy_r_even (n := 6) (2 : ZMod (2 * 6)) (by decide)
    have h3 := card_fixedBy_r_odd_gcd_even_half (n := 6) (3 : ZMod (2 * 6)) (by decide) (by decide)
    have h4 := card_fixedBy_r_even (n := 6) (4 : ZMod (2 * 6)) (by decide)
    have h5 := card_fixedBy_r_coprime (n := 6) (5 : ZMod (2 * 6)) (by decide)
    have h6 := card_fixedBy_r_even (n := 6) (6 : ZMod (2 * 6)) (by decide)
    have h7 := card_fixedBy_r_coprime (n := 6) (7 : ZMod (2 * 6)) (by decide)
    have h8 := card_fixedBy_r_even (n := 6) (8 : ZMod (2 * 6)) (by decide)
    have h9 := card_fixedBy_r_odd_gcd_even_half (n := 6) (9 : ZMod (2 * 6)) (by decide) (by decide)
    have h10 := card_fixedBy_r_even (n := 6) (10 : ZMod (2 * 6)) (by decide)
    have h11 := card_fixedBy_r_coprime (n := 6) (11 : ZMod (2 * 6)) (by decide)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    simp only [show (0 : ZMod (2 * 6)).val = 0 from rfl,
      show (2 : ZMod (2 * 6)).val = 2 from rfl,
      show (4 : ZMod (2 * 6)).val = 4 from rfl,
      show (6 : ZMod (2 * 6)).val = 6 from rfl,
      show (8 : ZMod (2 * 6)).val = 8 from rfl,
      show (10 : ZMod (2 * 6)).val = 10 from rfl]
    norm_num [Nat.factorial, Nat.odd_iff]
  have hsum_sr :
      ∑ k : ZMod (2 * 6),
        Fintype.card (MulAction.fixedBy (ParityMatching 6) (DihedralGroup.sr k)) = 456 := by
    rw [sum_zmod_12]
    have h0 := card_fixedBy_sr_even_of_even (n := 6) ⟨3, rfl⟩ (0 : ZMod (2 * 6)) (by decide)
    have h1 := card_fixedBy_sr_odd (n := 6) (1 : ZMod (2 * 6)) (by decide)
    have h2 := card_fixedBy_sr_even_of_even (n := 6) ⟨3, rfl⟩ (2 : ZMod (2 * 6)) (by decide)
    have h3 := card_fixedBy_sr_odd (n := 6) (3 : ZMod (2 * 6)) (by decide)
    have h4 := card_fixedBy_sr_even_of_even (n := 6) ⟨3, rfl⟩ (4 : ZMod (2 * 6)) (by decide)
    have h5 := card_fixedBy_sr_odd (n := 6) (5 : ZMod (2 * 6)) (by decide)
    have h6 := card_fixedBy_sr_even_of_even (n := 6) ⟨3, rfl⟩ (6 : ZMod (2 * 6)) (by decide)
    have h7 := card_fixedBy_sr_odd (n := 6) (7 : ZMod (2 * 6)) (by decide)
    have h8 := card_fixedBy_sr_even_of_even (n := 6) ⟨3, rfl⟩ (8 : ZMod (2 * 6)) (by decide)
    have h9 := card_fixedBy_sr_odd (n := 6) (9 : ZMod (2 * 6)) (by decide)
    have h10 := card_fixedBy_sr_even_of_even (n := 6) ⟨3, rfl⟩ (10 : ZMod (2 * 6)) (by decide)
    have h11 := card_fixedBy_sr_odd (n := 6) (11 : ZMod (2 * 6)) (by decide)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    norm_num [involutionCount_six]
  rw [hsum_r, hsum_sr] at hb
  omega

/-- Section 3.1 (`main.tex:285`): for `n = 7` (tetradecagon), there are `260` non-isomorphic
conforming side-pair patterns modulo $D_{14}$. -/
theorem card_sidePairing_orbits_seven :
    Nat.card (MulAction.orbitRel.Quotient (DihedralGroup (2 * 7)) (ParityMatching 7)) = 260 := by
  have hb := burnside_dihedral 7
  have hsum_r :
      ∑ k : ZMod (2 * 7),
        Fintype.card (MulAction.fixedBy (ParityMatching 7) (DihedralGroup.r k)) = 5320 := by
    rw [sum_zmod_14]
    have h0 := card_fixedBy_r_even (n := 7) (0 : ZMod (2 * 7)) (by decide)
    have h1 := card_fixedBy_r_coprime (n := 7) (1 : ZMod (2 * 7)) (by decide)
    have h2 := card_fixedBy_r_even (n := 7) (2 : ZMod (2 * 7)) (by decide)
    have h3 := card_fixedBy_r_coprime (n := 7) (3 : ZMod (2 * 7)) (by decide)
    have h4 := card_fixedBy_r_even (n := 7) (4 : ZMod (2 * 7)) (by decide)
    have h5 := card_fixedBy_r_coprime (n := 7) (5 : ZMod (2 * 7)) (by decide)
    have h6 := card_fixedBy_r_even (n := 7) (6 : ZMod (2 * 7)) (by decide)
    have h7 := card_fixedBy_r_half_odd (n := 7) ⟨3, rfl⟩
    rw [Nat.cast_ofNat] at h7
    have h8 := card_fixedBy_r_even (n := 7) (8 : ZMod (2 * 7)) (by decide)
    have h9 := card_fixedBy_r_coprime (n := 7) (9 : ZMod (2 * 7)) (by decide)
    have h10 := card_fixedBy_r_even (n := 7) (10 : ZMod (2 * 7)) (by decide)
    have h11 := card_fixedBy_r_coprime (n := 7) (11 : ZMod (2 * 7)) (by decide)
    have h12 := card_fixedBy_r_even (n := 7) (12 : ZMod (2 * 7)) (by decide)
    have h13 := card_fixedBy_r_coprime (n := 7) (13 : ZMod (2 * 7)) (by decide)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
    simp only [show (0 : ZMod (2 * 7)).val = 0 from rfl,
      show (2 : ZMod (2 * 7)).val = 2 from rfl,
      show (4 : ZMod (2 * 7)).val = 4 from rfl,
      show (6 : ZMod (2 * 7)).val = 6 from rfl,
      show (8 : ZMod (2 * 7)).val = 8 from rfl,
      show (10 : ZMod (2 * 7)).val = 10 from rfl,
      show (12 : ZMod (2 * 7)).val = 12 from rfl]
    norm_num [Nat.factorial, involutionCount_seven, Nat.odd_iff]
  have hsum_sr :
      ∑ k : ZMod (2 * 7),
        Fintype.card (MulAction.fixedBy (ParityMatching 7) (DihedralGroup.sr k)) = 1960 := by
    rw [sum_zmod_14]
    have h0 := card_fixedBy_sr_even_of_odd (n := 7) ⟨3, rfl⟩ (0 : ZMod (2 * 7)) (by decide)
    have h1 := card_fixedBy_sr_odd (n := 7) (1 : ZMod (2 * 7)) (by decide)
    have h2 := card_fixedBy_sr_even_of_odd (n := 7) ⟨3, rfl⟩ (2 : ZMod (2 * 7)) (by decide)
    have h3 := card_fixedBy_sr_odd (n := 7) (3 : ZMod (2 * 7)) (by decide)
    have h4 := card_fixedBy_sr_even_of_odd (n := 7) ⟨3, rfl⟩ (4 : ZMod (2 * 7)) (by decide)
    have h5 := card_fixedBy_sr_odd (n := 7) (5 : ZMod (2 * 7)) (by decide)
    have h6 := card_fixedBy_sr_even_of_odd (n := 7) ⟨3, rfl⟩ (6 : ZMod (2 * 7)) (by decide)
    have h7 := card_fixedBy_sr_odd (n := 7) (7 : ZMod (2 * 7)) (by decide)
    have h8 := card_fixedBy_sr_even_of_odd (n := 7) ⟨3, rfl⟩ (8 : ZMod (2 * 7)) (by decide)
    have h9 := card_fixedBy_sr_odd (n := 7) (9 : ZMod (2 * 7)) (by decide)
    have h10 := card_fixedBy_sr_even_of_odd (n := 7) ⟨3, rfl⟩ (10 : ZMod (2 * 7)) (by decide)
    have h11 := card_fixedBy_sr_odd (n := 7) (11 : ZMod (2 * 7)) (by decide)
    have h12 := card_fixedBy_sr_even_of_odd (n := 7) ⟨3, rfl⟩ (12 : ZMod (2 * 7)) (by decide)
    have h13 := card_fixedBy_sr_odd (n := 7) (13 : ZMod (2 * 7)) (by decide)
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
    norm_num [Nat.factorial, involutionCount_seven]
  rw [hsum_r, hsum_sr] at hb
  omega

end Papers.arxiv_2401_13002
