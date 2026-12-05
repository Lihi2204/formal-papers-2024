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

public import Papers.arxiv_2401_13002.SidePairings

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rotation Fixed-Point Counts for Dihedral Side-Pairing Orbits

This module proves the fixed-point cardinality formulas for rotations `DihedralGroup.r k`
acting on `ParityMatching n`, used in the Burnside lemma proof of Section 3.1 (`main.tex:285`)
of Philip Todd, *Theorem Discovery Amongst Cyclic Polygons* (`arXiv:2401.13002`).

## Main results

* `Papers.arxiv_2401_13002.card_fixedBy_r_even`: fixed-point count for even rotations.
* `Papers.arxiv_2401_13002.card_fixedBy_r_coprime`: fixed-point count for rotations coprime
  to `2 * n`.
* `Papers.arxiv_2401_13002.card_fixedBy_r_half_odd`: fixed-point count for the half-turn
  when `n` is odd.
* `Papers.arxiv_2401_13002.card_fixedBy_r_odd_gcd_even_half`: vanishing fixed-point count
  when `gcd(2n, k)` is odd and `(2n / gcd(2n, k)) / 2` is even.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2401_13002

/-! ### Fixed-point cardinality formulas for Burnside's lemma -/

private lemma zmod_equivariant_of_gcd {n : ℕ} [NeZero n] (k : ZMod (2 * n))
    (f : ZMod (2 * n) → ZMod (2 * n))
    (h : ∀ x, f (x + k) = f x + k) :
    ∀ x, f (x + (Nat.gcd (2 * n) k.val : ZMod (2 * n))) =
      f x + (Nat.gcd (2 * n) k.val : ZMod (2 * n)) := by
  have hmul : ∀ c : ℤ, ∀ x : ZMod (2 * n), f (x + c * k) = f x + c * k := by
    intro c
    induction c using Int.induction_on with
    | zero => intro x; simp
    | succ a ih =>
      intro x
      have hrew : x + ((a + 1 : ℤ) : ZMod (2 * n)) * k =
          (x + ((a : ℤ) : ZMod (2 * n)) * k) + k := by
        push_cast; ring
      rw [hrew, h, ih]
      push_cast; ring
    | pred a ih =>
      intro x
      have hstep : ∀ y, f (y - k) = f y - k := by
        intro y
        have hy := h (y - k)
        rw [sub_add_cancel] at hy
        exact eq_sub_of_add_eq hy.symm
      have hrew : x + ((-a - 1 : ℤ) : ZMod (2 * n)) * k =
          (x + ((-a : ℤ) : ZMod (2 * n)) * k) - k := by
        push_cast; ring
      rw [hrew, hstep, ih]
      push_cast; ring
  intro x
  have hbez := Nat.gcd_eq_gcd_ab (2 * n) k.val
  have hcast : ((Nat.gcd (2 * n) k.val : ℕ) : ZMod (2 * n)) =
      (Nat.gcdB (2 * n) k.val : ZMod (2 * n)) * k := by
    have hz := congrArg (fun t : ℤ => (t : ZMod (2 * n))) hbez
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at hz
    rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val,
      mul_comm k (Nat.gcdB (2 * n) k.val : ZMod (2 * n))] at hz
    exact hz
  rw [hcast]
  exact hmul (Nat.gcdB (2 * n) k.val) x

private lemma zmod_equivariant_iff_gcd {n : ℕ} [NeZero n] (k : ZMod (2 * n))
    (f : ZMod (2 * n) → ZMod (2 * n)) :
    (∀ x, f (x + k) = f x + k) ↔
      ∀ x, f (x + (Nat.gcd (2 * n) k.val : ZMod (2 * n))) =
        f x + (Nat.gcd (2 * n) k.val : ZMod (2 * n)) := by
  constructor
  · exact zmod_equivariant_of_gcd k f
  · intro hg
    rcases Nat.gcd_dvd_right (2 * n) k.val with ⟨q, hq⟩
    have hmul : ∀ c : ℕ, ∀ x : ZMod (2 * n),
        f (x + (c : ZMod (2 * n)) * (Nat.gcd (2 * n) k.val : ZMod (2 * n))) =
          f x + (c : ZMod (2 * n)) * (Nat.gcd (2 * n) k.val : ZMod (2 * n)) := by
      intro c
      induction c with
      | zero => intro x; simp
      | succ c ih =>
        intro x
        have hrew : x + ((c + 1 : ℕ) : ZMod (2 * n)) * (Nat.gcd (2 * n) k.val : ZMod (2 * n)) =
            (x + (c : ZMod (2 * n)) * (Nat.gcd (2 * n) k.val : ZMod (2 * n))) +
              (Nat.gcd (2 * n) k.val : ZMod (2 * n)) := by push_cast; ring
        rw [hrew, hg, ih]
        push_cast; ring
    intro x
    have hk : k = (q : ZMod (2 * n)) * (Nat.gcd (2 * n) k.val : ZMod (2 * n)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val k, hq]
      push_cast; ring
    rw [hk]
    exact hmul q x

/-- Fixed-point count for an even rotation `r k` (`k.val % 2 = 0`):
letting `g = gcd(2n, k.val)`, `m = g / 2`, and `d = 2n / g`,
`#Fix(r k) = m! * d ^ m`. -/
theorem card_fixedBy_r_even {n : ℕ} [NeZero n] (k : ZMod (2 * n)) (hk : k.val % 2 = 0) :
    Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.r k)) =
      Nat.factorial (Nat.gcd (2 * n) k.val / 2) *
        (2 * n / Nat.gcd (2 * n) k.val) ^ (Nat.gcd (2 * n) k.val / 2) := by
  classical
  have hn : 0 < n := NeZero.pos n
  set g := Nat.gcd (2 * n) k.val
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k.val (by omega)
  have h2dvd : 2 ∣ g := Nat.dvd_gcd (dvd_mul_right 2 n) (Nat.dvd_of_mod_eq_zero hk)
  set m := g / 2
  set d := 2 * n / g
  have hg_eq : 2 * m = g := Nat.mul_div_cancel' h2dvd
  have hg_le : g ≤ 2 * n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (2 * n) k.val)
  have hgd : g * d = 2 * n := Nat.mul_div_cancel' (Nat.gcd_dvd_left (2 * n) k.val)
  have hmd : m * d = n := by nlinarith
  have hm_pos : 0 < m := by omega
  have hd_pos : 0 < d := Nat.div_pos hg_le hg_pos
  have : NeZero d := ⟨by omega⟩
  have hadd_g : ∀ f : ZMod (2 * n) → ZMod (2 * n),
      (∀ x, f (x + (g : ZMod (2 * n))) = f x + (g : ZMod (2 * n))) →
      ∀ q : ℕ, ∀ x, f (x + ((q * g : ℕ) : ZMod (2 * n))) =
        f x + ((q * g : ℕ) : ZMod (2 * n)) := by
    intro f hf q
    induction q with
    | zero => intro x; simp
    | succ q ih =>
      intro x
      have hrew : x + (((q + 1) * g : ℕ) : ZMod (2 * n)) =
          (x + ((q * g : ℕ) : ZMod (2 * n))) + (g : ZMod (2 * n)) := by
        push_cast; ring
      rw [hrew, hf, ih]; push_cast; ring
  have he : Nonempty (MulAction.fixedBy (ParityMatching n) (DihedralGroup.r k) ≃
      Equiv.Perm (Fin m) × (Fin m → ZMod d)) := ⟨
    { toFun := fun ⟨M, hM⟩ =>
        have hMg : ∀ x, M.mate (x + (g : ZMod (2 * n))) = M.mate x + (g : ZMod (2 * n)) :=
          (zmod_equivariant_iff_gcd k M.mate).mp ((mem_fixedBy_r_iff k M).mp hM)
        let σ : Equiv.Perm (Fin m) :=
          { toFun := fun i =>
              ⟨(M.mate ((2 * i.val : ℕ) : ZMod (2 * n))).val % g / 2, by
                have := Nat.mod_lt (M.mate ((2 * i.val : ℕ) : ZMod (2 * n))).val hg_pos; omega⟩
            invFun := fun j =>
              ⟨(M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val % g / 2, by
                have := Nat.mod_lt (M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n))).val hg_pos; omega⟩
            left_inv := fun i => by
              set y := M.mate ((2 * i.val : ℕ) : ZMod (2 * n))
              have hy_odd : y.val % 2 = 1 := by
                apply (sideParity_eq_one_iff y).mp
                rw [M.parity_mate, sideParity_two_mul, zero_add]
              have hy_mod_odd : y.val % g % 2 = 1 := by
                rw [Nat.mod_mod_of_dvd y.val h2dvd, hy_odd]
              have hrem : 2 * (y.val % g / 2) + 1 = y.val % g := by omega
              have hy_decomp : y =
                  ((2 * (y.val % g / 2) + 1 : ℕ) : ZMod (2 * n)) +
                    (((y.val / g) * g : ℕ) : ZMod (2 * n)) := by
                rw [hrem]
                have hnat : y.val = y.val % g + (y.val / g) * g := by
                  rw [mul_comm (y.val / g) g]; exact (Nat.mod_add_div y.val g).symm
                conv_lhs => rw [← ZMod.natCast_zmod_val y, hnat]
                push_cast; rfl
              have hmy : M.mate y = ((2 * i.val : ℕ) : ZMod (2 * n)) := M.involutive _
              rw [hy_decomp, hadd_g M.mate hMg] at hmy
              have hval_mod :
                  (M.mate ((2 * (y.val % g / 2) + 1 : ℕ) : ZMod (2 * n))).val % g = 2 * i.val := by
                have h1 : (M.mate ((2 * (y.val % g / 2) + 1 : ℕ) : ZMod (2 * n)) +
                    (((y.val / g) * g : ℕ) : ZMod (2 * n))).val % g =
                    (M.mate ((2 * (y.val % g / 2) + 1 : ℕ) : ZMod (2 * n))).val % g := by
                  rw [ZMod.val_add]
                  have hg_dvd_2n : g ∣ 2 * n := Nat.gcd_dvd_left (2 * n) k.val
                  rw [Nat.mod_mod_of_dvd _ hg_dvd_2n, ZMod.val_natCast,
                    Nat.add_mod, Nat.mod_mod_of_dvd _ hg_dvd_2n, Nat.mul_mod_left, add_zero,
                    Nat.mod_mod]
                rw [← h1, hmy, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 2 * i.val < 2 * n),
                  Nat.mod_eq_of_lt (by omega : 2 * i.val < g)]
              ext
              dsimp only
              rw [hval_mod]
              omega
            right_inv := fun j => by
              set y := M.mate ((2 * j.val + 1 : ℕ) : ZMod (2 * n))
              have hy_even : y.val % 2 = 0 := by
                apply (sideParity_eq_zero_iff y).mp
                rw [M.parity_mate, sideParity_two_mul_add_one]; decide
              have hy_mod_even : y.val % g % 2 = 0 := by
                rw [Nat.mod_mod_of_dvd y.val h2dvd, hy_even]
              have hrem : 2 * (y.val % g / 2) = y.val % g := by omega
              have hy_decomp : y =
                  ((2 * (y.val % g / 2) : ℕ) : ZMod (2 * n)) +
                    (((y.val / g) * g : ℕ) : ZMod (2 * n)) := by
                rw [hrem]
                have hnat : y.val = y.val % g + (y.val / g) * g := by
                  rw [mul_comm (y.val / g) g]; exact (Nat.mod_add_div y.val g).symm
                conv_lhs => rw [← ZMod.natCast_zmod_val y, hnat]
                push_cast; rfl
              have hmy : M.mate y = ((2 * j.val + 1 : ℕ) : ZMod (2 * n)) := M.involutive _
              rw [hy_decomp, hadd_g M.mate hMg] at hmy
              have hval_mod :
                  (M.mate ((2 * (y.val % g / 2) : ℕ) : ZMod (2 * n))).val % g = 2 * j.val + 1 := by
                have h1 : (M.mate ((2 * (y.val % g / 2) : ℕ) : ZMod (2 * n)) +
                    (((y.val / g) * g : ℕ) : ZMod (2 * n))).val % g =
                    (M.mate ((2 * (y.val % g / 2) : ℕ) : ZMod (2 * n))).val % g := by
                  rw [ZMod.val_add]
                  have hg_dvd_2n : g ∣ 2 * n := Nat.gcd_dvd_left (2 * n) k.val
                  rw [Nat.mod_mod_of_dvd _ hg_dvd_2n, ZMod.val_natCast,
                    Nat.add_mod, Nat.mod_mod_of_dvd _ hg_dvd_2n, Nat.mul_mod_left, add_zero,
                    Nat.mod_mod]
                rw [← h1, hmy, ZMod.val_natCast,
                  Nat.mod_eq_of_lt (by omega : 2 * j.val + 1 < 2 * n),
                  Nat.mod_eq_of_lt (by omega : 2 * j.val + 1 < g)]
              ext
              dsimp only
              rw [hval_mod]
              omega }
        let shift : Fin m → ZMod d := fun i =>
          (((M.mate ((2 * i.val : ℕ) : ZMod (2 * n))).val / g : ℕ) : ZMod d)
        (σ, shift)
      invFun := fun ⟨σ, shift⟩ =>
        let mateFn : ZMod (2 * n) → ZMod (2 * n) := fun x =>
          let r := x.val % g
          let q : ZMod d := ((x.val / g : ℕ) : ZMod d)
          if r % 2 = 0 then
            let i : Fin m := ⟨r / 2, by have := Nat.mod_lt x.val hg_pos; omega⟩
            ((2 * (σ i).val + 1 + (q + shift i).val * g : ℕ) : ZMod (2 * n))
          else
            let j : Fin m := ⟨r / 2, by have := Nat.mod_lt x.val hg_pos; omega⟩
            ((2 * (σ.symm j).val + (q - shift (σ.symm j)).val * g : ℕ) : ZMod (2 * n))
        have hmate_inv : Function.Involutive mateFn := by
          intro x
          have hxr := Nat.mod_lt x.val hg_pos
          have hxdiv : x.val / g < d := by
            have := ZMod.val_lt x
            exact Nat.div_lt_of_lt_mul (by rw [hgd]; exact this)
          by_cases hr : x.val % g % 2 = 0
          · simp only [mateFn, hr, ↓reduceIte]
            set i : Fin m := ⟨x.val % g / 2, by omega⟩
            set q : ZMod d := ((x.val / g : ℕ) : ZMod d)
            set y_nat := 2 * (σ i).val + 1 + (q + shift i).val * g
            have hylt : y_nat < 2 * n := by
              have hqlt := ZMod.val_lt (q + shift i)
              have h1 : (q + shift i).val + 1 ≤ d := hqlt
              have h2 : (q + shift i).val * g + g ≤ d * g := by
                calc (q + shift i).val * g + g = ((q + shift i).val + 1) * g := by ring
                  _ ≤ d * g := Nat.mul_le_mul_right g h1
              have h3 : 2 * (σ i).val + 1 < g := by omega
              have hdg : d * g = 2 * n := by rw [mul_comm, hgd]
              dsimp only [y_nat]; linarith
            have hyval : ((y_nat : ZMod (2 * n))).val = y_nat := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hylt]
            have hymod : y_nat % g = 2 * (σ i).val + 1 := by
              simp only [y_nat]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
            have hydiv : y_nat / g = (q + shift i).val := by
              simp only [y_nat]
              rw [Nat.add_mul_div_right _ _ hg_pos, Nat.div_eq_of_lt (by omega), zero_add]
            have hyodd : ¬((y_nat : ZMod (2 * n))).val % g % 2 = 0 := by
              rw [hyval, hymod]; omega
            simp only [hyodd, ↓reduceIte]
            have hj : (⟨((y_nat : ZMod (2 * n))).val % g / 2,
                by have := Nat.mod_lt ((y_nat : ZMod (2 * n))).val hg_pos; omega⟩ : Fin m) = σ i :=
              Fin.ext (by dsimp only; rw [hyval, hymod]; omega)
            have hq2 : ((((y_nat : ZMod (2 * n))).val / g : ℕ) : ZMod d) = q + shift i := by
              rw [hyval, hydiv, ZMod.natCast_zmod_val]
            simp only [hj, hq2, Equiv.symm_apply_apply, add_sub_cancel_right]
            have hqval : q.val = x.val / g := by
              simp only [q, ZMod.val_natCast, Nat.mod_eq_of_lt hxdiv]
            rw [hqval]
            have hrec : 2 * i.val + (x.val / g) * g = x.val := by
              have h1 : 2 * i.val = x.val % g := by simp only [i]; omega
              rw [h1, mul_comm (x.val / g) g]
              exact Nat.mod_add_div x.val g
            rw [hrec, ZMod.natCast_zmod_val]
          · simp only [mateFn, hr, ↓reduceIte]
            set j : Fin m := ⟨x.val % g / 2, by omega⟩
            set q : ZMod d := ((x.val / g : ℕ) : ZMod d)
            set y_nat := 2 * (σ.symm j).val + (q - shift (σ.symm j)).val * g
            have hylt : y_nat < 2 * n := by
              have hqlt := ZMod.val_lt (q - shift (σ.symm j))
              have h1 : (q - shift (σ.symm j)).val + 1 ≤ d := hqlt
              have h2 : (q - shift (σ.symm j)).val * g + g ≤ d * g := by
                calc (q - shift (σ.symm j)).val * g + g =
                      ((q - shift (σ.symm j)).val + 1) * g := by ring
                  _ ≤ d * g := Nat.mul_le_mul_right g h1
              have h3 : 2 * (σ.symm j).val < g := by have := (σ.symm j).isLt; omega
              have hdg : d * g = 2 * n := by rw [mul_comm, hgd]
              dsimp only [y_nat]; linarith
            have hyval : ((y_nat : ZMod (2 * n))).val = y_nat := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hylt]
            have hymod : y_nat % g = 2 * (σ.symm j).val := by
              simp only [y_nat]
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by have := (σ.symm j).isLt; omega)]
            have hydiv : y_nat / g = (q - shift (σ.symm j)).val := by
              simp only [y_nat]
              rw [Nat.add_mul_div_right _ _ hg_pos,
                Nat.div_eq_of_lt (by have := (σ.symm j).isLt; omega), zero_add]
            have hyeven : ((y_nat : ZMod (2 * n))).val % g % 2 = 0 := by
              rw [hyval, hymod]; omega
            simp only [hyeven, ↓reduceIte]
            have hi : (⟨((y_nat : ZMod (2 * n))).val % g / 2,
                by have := Nat.mod_lt ((y_nat : ZMod (2 * n))).val hg_pos; omega⟩ : Fin m) =
                σ.symm j :=
              Fin.ext (by dsimp only; rw [hyval, hymod]; omega)
            have hq2 : ((((y_nat : ZMod (2 * n))).val / g : ℕ) : ZMod d) =
                q - shift (σ.symm j) := by
              rw [hyval, hydiv, ZMod.natCast_zmod_val]
            simp only [hi, hq2, Equiv.apply_symm_apply, sub_add_cancel]
            have hqval : q.val = x.val / g := by
              simp only [q, ZMod.val_natCast, Nat.mod_eq_of_lt hxdiv]
            rw [hqval]
            have hrec : 2 * j.val + 1 + (x.val / g) * g = x.val := by
              have h1 : 2 * j.val + 1 = x.val % g := by simp only [j]; omega
              rw [h1, mul_comm (x.val / g) g]
              exact Nat.mod_add_div x.val g
            rw [hrec, ZMod.natCast_zmod_val]
        have hmate_par : ∀ x, sideParity n (mateFn x) ≠ sideParity n x := by
          intro x
          have hxpar : x.val % 2 = x.val % g % 2 := (Nat.mod_mod_of_dvd x.val h2dvd).symm
          have h2z : (2 : ZMod 2) = 0 := rfl
          have hg0 : (g : ZMod 2) = 0 := by
            rw [ZMod.natCast_eq_zero_iff]; exact h2dvd
          by_cases hr : x.val % g % 2 = 0
          · simp only [mateFn, hr, ↓reduceIte]
            have h1 : sideParity n x = 0 := (sideParity_eq_zero_iff x).mpr (by omega)
            rw [h1, sideParity_natCast]
            push_cast
            simp [h2z, hg0]
          · simp only [mateFn, hr, ↓reduceIte]
            have h1 : sideParity n x = 1 := (sideParity_eq_one_iff x).mpr (by omega)
            rw [h1, sideParity_natCast]
            push_cast
            simp [h2z, hg0]
        have hmate_eqv : ∀ x, mateFn (x + (g : ZMod (2 * n))) = mateFn x + (g : ZMod (2 * n)) := by
          intro x
          have hxlt := ZMod.val_lt x
          have hg_le : g ≤ 2 * n := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (2 * n) k.val)
          have hadd_mod : (x + (g : ZMod (2 * n))).val % g = x.val % g := by
            rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (2 * n) k.val),
              ZMod.val_natCast, Nat.add_mod,
              Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (2 * n) k.val),
              Nat.mod_self, add_zero, Nat.mod_mod]
          have hadd_div : ((((x + (g : ZMod (2 * n))).val / g : ℕ) : ZMod d)) =
              ((x.val / g : ℕ) : ZMod d) + 1 := by
            by_cases hwrap : x.val + g < 2 * n
            · have hv : (x + (g : ZMod (2 * n))).val = x.val + g := by
                rw [ZMod.val_add, ZMod.val_natCast]
                by_cases hgeq : g = 2 * n
                · omega
                · rw [Nat.mod_eq_of_lt (by omega : g < 2 * n), Nat.mod_eq_of_lt hwrap]
              rw [hv, Nat.add_div_right _ hg_pos]
              push_cast; rfl
            · have hv : (x + (g : ZMod (2 * n))).val = x.val + g - 2 * n := by
                rw [ZMod.val_add, ZMod.val_natCast]
                by_cases hgeq : g = 2 * n
                · have hsub : x.val + g - 2 * n = x.val := by omega
                  rw [hsub, hgeq, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hxlt]
                · rw [Nat.mod_eq_of_lt (by omega : g < 2 * n)]
                  have hlt2 : x.val + g - 2 * n < 2 * n := by omega
                  have hrew : x.val + g = (x.val + g - 2 * n) + 2 * n := by omega
                  conv_lhs => rw [hrew]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
              rw [hv]
              have hdiv_eq : (x.val + g - 2 * n) / g + d = x.val / g + 1 := by
                have h1 : (x.val + g - 2 * n) + 2 * n = x.val + g := by omega
                have h2 : ((x.val + g - 2 * n) + g * d) / g = (x.val + g) / g := by
                  rw [hgd, h1]
                rw [mul_comm g d, Nat.add_mul_div_right _ _ hg_pos,
                  Nat.add_div_right _ hg_pos] at h2
                exact h2
              have hcast := congrArg (fun t : ℕ => (t : ZMod d)) hdiv_eq
              push_cast at hcast
              simpa [ZMod.natCast_self] using hcast
          have hlift : ∀ z : ZMod d,
              (((z + 1).val : ℕ) : ZMod (2 * n)) * (g : ZMod (2 * n)) =
              ((z.val : ℕ) : ZMod (2 * n)) * (g : ZMod (2 * n)) + (g : ZMod (2 * n)) := by
            intro z
            have hz := ZMod.val_lt z
            by_cases hzd : z.val + 1 < d
            · have hv : (z + 1).val = z.val + 1 := by
                have h1 : (1 : ZMod d).val = 1 := by
                  rw [← Nat.cast_one (R := ZMod d), ZMod.val_natCast,
                    Nat.mod_eq_of_lt (by omega)]
                rw [ZMod.val_add, h1, Nat.mod_eq_of_lt hzd]
              rw [hv]; push_cast; ring
            · have hze : z.val + 1 = d := by omega
              have hz0 : z + 1 = 0 := by
                rw [← ZMod.natCast_zmod_val z]
                have : ((z.val : ℕ) : ZMod d) + 1 = ((z.val + 1 : ℕ) : ZMod d) := by push_cast; rfl
                rw [this, hze, ZMod.natCast_self]
              rw [hz0, ZMod.val_zero, Nat.cast_zero, zero_mul]
              have : ((z.val : ℕ) : ZMod (2 * n)) * (g : ZMod (2 * n)) + (g : ZMod (2 * n)) =
                  (((z.val + 1) * g : ℕ) : ZMod (2 * n)) := by push_cast; ring
              rw [this, hze, mul_comm d g, hgd, ZMod.natCast_self]
          simp only [mateFn, hadd_mod, hadd_div]
          have hrm : x.val % g / 2 < m := by have := Nat.mod_lt x.val hg_pos; omega
          by_cases hr : x.val % g % 2 = 0
          · simp only [hr, ↓reduceIte]
            have hassoc : (((x.val / g : ℕ) : ZMod d) + 1) + shift ⟨x.val % g / 2, hrm⟩ =
                (((x.val / g : ℕ) : ZMod d) + shift ⟨x.val % g / 2, hrm⟩) + 1 := by ring
            rw [hassoc]
            push_cast
            rw [hlift]
            ring
          · simp only [hr, ↓reduceIte]
            have hassoc : (((x.val / g : ℕ) : ZMod d) + 1) - shift (σ.symm ⟨x.val % g / 2, hrm⟩) =
                (((x.val / g : ℕ) : ZMod d) - shift (σ.symm ⟨x.val % g / 2, hrm⟩)) + 1 := by ring
            rw [hassoc]
            push_cast
            rw [hlift]
            ring
        ⟨⟨mateFn, hmate_inv, hmate_par⟩,
          (mem_fixedBy_r_iff k _).mpr ((zmod_equivariant_iff_gcd k mateFn).mpr hmate_eqv)⟩
      left_inv := fun ⟨M, hM⟩ => by
        have hMg : ∀ x, M.mate (x + (g : ZMod (2 * n))) = M.mate x + (g : ZMod (2 * n)) :=
          (zmod_equivariant_iff_gcd k M.mate).mp ((mem_fixedBy_r_iff k M).mp hM)
        apply Subtype.ext
        ext x
        have hxr := Nat.mod_lt x.val hg_pos
        have hxdiv : x.val / g < d := Nat.div_lt_of_lt_mul (by rw [hgd]; exact ZMod.val_lt x)
        have hqval : (((x.val / g : ℕ) : ZMod d)).val = x.val / g := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hxdiv]
        have hx_decomp : x = ((x.val % g : ℕ) : ZMod (2 * n)) +
            (((x.val / g) * g : ℕ) : ZMod (2 * n)) := by
          have hnat : x.val = x.val % g + (x.val / g) * g := by
            rw [mul_comm (x.val / g) g]; exact (Nat.mod_add_div x.val g).symm
          conv_lhs => rw [← ZMod.natCast_zmod_val x, hnat]
          push_cast; rfl
        have hval_add_g : ∀ a b : ℕ,
            ((((a : ZMod d) + (b : ZMod d)).val : ℕ) : ZMod (2 * n)) * (g : ZMod (2 * n)) =
            (((a + b) * g : ℕ) : ZMod (2 * n)) := by
          intro a b
          have hmod : ((a : ZMod d) + (b : ZMod d)).val = (a + b) % d := by
            rw [← Nat.cast_add, ZMod.val_natCast]
          rw [hmod]
          have hdiv := Nat.mod_add_div (a + b) d
          have : ((a + b) % d) * g + ((a + b) / d) * (2 * n) = (a + b) * g := by
            calc ((a + b) % d) * g + ((a + b) / d) * (2 * n)
                = ((a + b) % d + d * ((a + b) / d)) * g := by rw [← hgd]; ring
              _ = (a + b) * g := by rw [hdiv]
          have hcast := congrArg (fun t : ℕ => (t : ZMod (2 * n))) this
          have h2n0 : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
          simp only [Nat.cast_add, Nat.cast_mul, h2n0, mul_zero, add_zero] at hcast
          rw [hcast]
          push_cast; rfl
        dsimp only
        by_cases hr : x.val % g % 2 = 0
        · simp only [hr, ↓reduceIte, Equiv.coe_fn_mk]
          have hrem : 2 * (x.val % g / 2) = x.val % g := by omega
          set y := M.mate ((x.val % g : ℕ) : ZMod (2 * n))
          have hy_odd : y.val % 2 = 1 := by
            apply (sideParity_eq_one_iff y).mp
            rw [M.parity_mate]
            have hxe : sideParity n ((x.val % g : ℕ) : ZMod (2 * n)) = 0 := by
              rw [sideParity_eq_zero_iff, ZMod.val_natCast,
                Nat.mod_eq_of_lt (by omega : x.val % g < 2 * n)]
              omega
            rw [hxe, zero_add]
          have hy_mod_odd : y.val % g % 2 = 1 := by
            have := Nat.mod_mod_of_dvd y.val h2dvd; omega
          have hyrem : 2 * (y.val % g / 2) + 1 = y.val % g := by omega
          simp only [hrem]
          push_cast
          rw [hval_add_g]
          have hyrem_cast : (2 : ZMod (2 * n)) * ((y.val % g / 2 : ℕ) : ZMod (2 * n)) + 1 =
              ((y.val % g : ℕ) : ZMod (2 * n)) := by
            have h1 := congrArg (fun t : ℕ => (t : ZMod (2 * n))) hyrem
            push_cast at h1
            exact h1
          rw [hyrem_cast]
          have hrew : ((y.val % g : ℕ) : ZMod (2 * n)) +
              (((x.val / g + y.val / g) * g : ℕ) : ZMod (2 * n)) =
              y + (((x.val / g) * g : ℕ) : ZMod (2 * n)) := by
            have hy_nat : y.val = y.val % g + (y.val / g) * g := by
              rw [mul_comm (y.val / g) g]; exact (Nat.mod_add_div y.val g).symm
            conv_rhs => rw [← ZMod.natCast_zmod_val y, hy_nat]
            push_cast; ring
          rw [hrew, ← hadd_g M.mate hMg, ← hx_decomp]
        · simp only [hr, ↓reduceIte, Equiv.coe_fn_symm_mk]
          have hrem : 2 * (x.val % g / 2) + 1 = x.val % g := by omega
          set y := M.mate ((x.val % g : ℕ) : ZMod (2 * n))
          have hy_even : y.val % 2 = 0 := by
            apply (sideParity_eq_zero_iff y).mp
            rw [M.parity_mate, (sideParity_eq_one_iff _).mpr (by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : x.val % g < 2 * n)]; omega)]
            decide
          have hy_mod_even : y.val % g % 2 = 0 := by
            have := Nat.mod_mod_of_dvd y.val h2dvd; omega
          have hyrem : 2 * (y.val % g / 2) = y.val % g := by omega
          have hmy_eq : M.mate ((y.val % g : ℕ) : ZMod (2 * n)) +
              (((y.val / g) * g : ℕ) : ZMod (2 * n)) =
              ((x.val % g : ℕ) : ZMod (2 * n)) := by
            rw [← hadd_g M.mate hMg]
            have hy_nat : ((y.val % g : ℕ) : ZMod (2 * n)) +
                (((y.val / g) * g : ℕ) : ZMod (2 * n)) = y := by
              have hnat : y.val = y.val % g + (y.val / g) * g := by
                rw [mul_comm (y.val / g) g]; exact (Nat.mod_add_div y.val g).symm
              conv_rhs => rw [← ZMod.natCast_zmod_val y, hnat]
              push_cast; rfl
            rw [hy_nat, M.involutive]
          have hshift_add :
              (((M.mate ((y.val % g : ℕ) : ZMod (2 * n))).val / g : ℕ) : ZMod d) +
              ((y.val / g : ℕ) : ZMod d) = 0 := by
            set z := M.mate ((y.val % g : ℕ) : ZMod (2 * n))
            have hz_mod : z.val % g = x.val % g := by
              have h1 : (z + (((y.val / g) * g : ℕ) : ZMod (2 * n))).val % g = z.val % g := by
                rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (2 * n) k.val),
                  ZMod.val_natCast, Nat.add_mod,
                  Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left (2 * n) k.val),
                  Nat.mul_mod_left, add_zero, Nat.mod_mod]
              rw [← h1, hmy_eq, ZMod.val_natCast,
                Nat.mod_eq_of_lt (by omega : x.val % g < 2 * n), Nat.mod_eq_of_lt hxr]
            have hz_sum : (((z.val / g + y.val / g) * g : ℕ) : ZMod (2 * n)) = 0 := by
              have hz_nat : z = ((x.val % g : ℕ) : ZMod (2 * n)) +
                  (((z.val / g) * g : ℕ) : ZMod (2 * n)) := by
                have hnat : z.val = z.val % g + (z.val / g) * g := by
                  rw [mul_comm (z.val / g) g]; exact (Nat.mod_add_div z.val g).symm
                conv_lhs => rw [← ZMod.natCast_zmod_val z, hnat, hz_mod]
                push_cast; rfl
              have h2 := hmy_eq
              rw [hz_nat] at h2
              have h3 : ((x.val % g : ℕ) : ZMod (2 * n)) +
                  (((z.val / g + y.val / g) * g : ℕ) : ZMod (2 * n)) =
                  ((x.val % g : ℕ) : ZMod (2 * n)) + 0 := by
                calc ((x.val % g : ℕ) : ZMod (2 * n)) +
                      (((z.val / g + y.val / g) * g : ℕ) : ZMod (2 * n))
                    = ((x.val % g : ℕ) : ZMod (2 * n)) +
                        (((z.val / g) * g : ℕ) : ZMod (2 * n)) +
                        (((y.val / g) * g : ℕ) : ZMod (2 * n)) := by push_cast; ring
                  _ = ((x.val % g : ℕ) : ZMod (2 * n)) + 0 := by rw [h2, add_zero]
              exact add_left_cancel h3
            rw [ZMod.natCast_eq_zero_iff] at hz_sum
            have hdvd : d ∣ z.val / g + y.val / g := by
              rcases hz_sum with ⟨c, hc⟩
              refine ⟨c, Nat.eq_of_mul_eq_mul_right hg_pos ?_⟩
              calc (z.val / g + y.val / g) * g = 2 * n * c := hc
                _ = g * d * c := by rw [hgd]
                _ = d * c * g := by ring
            rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
            exact hdvd
          have hsub_eq :
              (((x.val / g : ℕ) : ZMod d) -
                (((M.mate ((2 * (y.val % g / 2) : ℕ) : ZMod (2 * n))).val / g : ℕ) : ZMod d)) =
              ((x.val / g : ℕ) : ZMod d) + ((y.val / g : ℕ) : ZMod d) := by
            rw [hyrem]
            have hneg : -(((M.mate ((y.val % g : ℕ) : ZMod (2 * n))).val / g : ℕ) : ZMod d) =
                ((y.val / g : ℕ) : ZMod d) :=
              neg_eq_of_add_eq_zero_right hshift_add
            rw [sub_eq_add_neg, hneg]
          simp only [hrem]
          rw [hsub_eq]
          push_cast
          rw [hval_add_g]
          have hyrem_cast : (2 : ZMod (2 * n)) * ((y.val % g / 2 : ℕ) : ZMod (2 * n)) =
              ((y.val % g : ℕ) : ZMod (2 * n)) := by
            have h1 := congrArg (fun t : ℕ => (t : ZMod (2 * n))) hyrem
            push_cast at h1
            exact h1
          rw [hyrem_cast]
          have hrew : ((y.val % g : ℕ) : ZMod (2 * n)) +
              (((x.val / g + y.val / g) * g : ℕ) : ZMod (2 * n)) =
              y + (((x.val / g) * g : ℕ) : ZMod (2 * n)) := by
            have hy_nat : y.val = y.val % g + (y.val / g) * g := by
              rw [mul_comm (y.val / g) g]; exact (Nat.mod_add_div y.val g).symm
            conv_rhs => rw [← ZMod.natCast_zmod_val y, hy_nat]
            push_cast; ring
          rw [hrew, ← hadd_g M.mate hMg, ← hx_decomp]
      right_inv := fun ⟨σ, shift⟩ => by
        apply Prod.ext
        · ext i
          dsimp only [Equiv.coe_fn_mk]
          have h1 : (((2 * i.val : ℕ) : ZMod (2 * n))).val = 2 * i.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have h2 : (2 * i.val) % g = 2 * i.val := Nat.mod_eq_of_lt (by omega)
          have h3 : (2 * i.val) / g = 0 := Nat.div_eq_of_lt (by omega)
          have heven : (((2 * i.val : ℕ) : ZMod (2 * n))).val % g % 2 = 0 := by
            rw [h1, h2]; omega
          simp only [heven, ↓reduceIte]
          have hi : ∀ hlt,
              (⟨(((2 * i.val : ℕ) : ZMod (2 * n))).val % g / 2, hlt⟩ : Fin m) = i :=
            fun _ => Fin.ext (by dsimp only; rw [h1, h2]; omega)
          have hq0 : ((((2 * i.val : ℕ) : ZMod (2 * n))).val / g : ℕ) = 0 := by rw [h1, h3]
          simp only [hi, hq0, Nat.cast_zero, zero_add]
          have hlt : 2 * (σ i).val + 1 + (shift i).val * g < 2 * n := by
            have hqlt := ZMod.val_lt (shift i)
            have hstep : (shift i).val * g + g ≤ d * g := by
              calc (shift i).val * g + g = ((shift i).val + 1) * g := by ring
                _ ≤ d * g := Nat.mul_le_mul_right g hqlt
            have hsi := (σ i).isLt
            have hdg : d * g = 2 * n := by rw [mul_comm, hgd]
            linarith
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by have := (σ i).isLt; omega)]
          omega
        · ext i
          dsimp only [Equiv.coe_fn_mk]
          have h1 : (((2 * i.val : ℕ) : ZMod (2 * n))).val = 2 * i.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have h2 : (2 * i.val) % g = 2 * i.val := Nat.mod_eq_of_lt (by omega)
          have h3 : (2 * i.val) / g = 0 := Nat.div_eq_of_lt (by omega)
          have heven : (((2 * i.val : ℕ) : ZMod (2 * n))).val % g % 2 = 0 := by
            rw [h1, h2]; omega
          simp only [heven, ↓reduceIte]
          have hi : ∀ hlt,
              (⟨(((2 * i.val : ℕ) : ZMod (2 * n))).val % g / 2, hlt⟩ : Fin m) = i :=
            fun _ => Fin.ext (by dsimp only; rw [h1, h2]; omega)
          have hq0 : ((((2 * i.val : ℕ) : ZMod (2 * n))).val / g : ℕ) = 0 := by rw [h1, h3]
          simp only [hi, hq0, Nat.cast_zero, zero_add]
          have hlt : 2 * (σ i).val + 1 + (shift i).val * g < 2 * n := by
            have hqlt := ZMod.val_lt (shift i)
            have hstep : (shift i).val * g + g ≤ d * g := by
              calc (shift i).val * g + g = ((shift i).val + 1) * g := by ring
                _ ≤ d * g := Nat.mul_le_mul_right g hqlt
            have hsi := (σ i).isLt
            have hdg : d * g = 2 * n := by rw [mul_comm, hgd]
            linarith
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hg_pos,
            Nat.div_eq_of_lt (by have := (σ i).isLt; omega), zero_add, ZMod.natCast_zmod_val] }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Fixed-point count for a rotation `r k` coprime to `2n`: `1` if `n` is odd, `0` if `n` is
even. -/
theorem card_fixedBy_r_coprime {n : ℕ} [NeZero n] (k : ZMod (2 * n))
    (hcop : Nat.Coprime (2 * n) k.val) :
    Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.r k)) =
      if Odd n then 1 else 0 := by
  classical
  have hiff : ∀ M : ParityMatching n,
      M ∈ MulAction.fixedBy (ParityMatching n) (DihedralGroup.r k) ↔
        ∀ x : ZMod (2 * n), M.mate x = x + (n : ZMod (2 * n)) := by
    intro M
    rw [mem_fixedBy_r_iff, zmod_equivariant_iff_gcd, hcop.gcd_eq_one, Nat.cast_one]
    constructor
    · intro h1
      have hadd : ∀ c : ℕ, M.mate (c : ZMod (2 * n)) = (c : ZMod (2 * n)) + M.mate 0 := by
        intro c
        induction c with
        | zero => simp
        | succ c ih =>
          have hstep := h1 (c : ZMod (2 * n))
          rw [ih] at hstep
          push_cast; rw [hstep]; ring
      have hall : ∀ x : ZMod (2 * n), M.mate x = x + M.mate 0 := fun x => by
        have := hadd x.val
        rwa [ZMod.natCast_zmod_val] at this
      have h2c : M.mate 0 + M.mate 0 = 0 := by
        have := M.involutive 0
        rw [hall, hall, zero_add] at this
        exact this
      have hc_ne : M.mate 0 ≠ 0 := fun h0 => M.parity_flip 0 (by rw [h0])
      have hc_eq : M.mate 0 = (n : ZMod (2 * n)) := by
        have hlt := ZMod.val_lt (M.mate 0)
        have hpos : 0 < (M.mate 0).val := Nat.pos_of_ne_zero fun h =>
          hc_ne (by rw [← ZMod.natCast_zmod_val (M.mate 0), h, Nat.cast_zero])
        have hdvd : 2 * n ∣ 2 * (M.mate 0).val := by
          rw [← ZMod.natCast_eq_zero_iff]
          have h2m : ((2 * (M.mate 0).val : ℕ) : ZMod (2 * n)) = M.mate 0 + M.mate 0 := by
            push_cast
            rw [ZMod.natCast_zmod_val]
            ring
          rw [h2m]
          exact h2c
        rcases hdvd with ⟨q, hq⟩
        have hq1 : q = 1 := by nlinarith [NeZero.pos n]
        have hval : (M.mate 0).val = n := by nlinarith [NeZero.pos n]
        rw [← ZMod.natCast_zmod_val (M.mate 0), hval]
      intro x
      rw [hall x, hc_eq]
    · intro h x
      rw [h, h]
      ring
  split_ifs with hodd
  · rw [Fintype.card_eq_one_iff]
    let M₀ : ParityMatching n :=
      { mate := fun x => x + (n : ZMod (2 * n))
        involutive := fun x => by
          have h2n : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
            have hsum : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) =
                ((2 * n : ℕ) : ZMod (2 * n)) := by push_cast; ring
            rw [hsum, ZMod.natCast_self]
          dsimp only
          rw [add_assoc, h2n, add_zero]
        parity_flip := fun x => by
          rw [map_add, sideParity_natCast]
          have hn1 : ((n : ℕ) : ZMod 2) = 1 := by
            rcases hodd with ⟨m, rfl⟩
            push_cast
            have : (2 : ZMod 2) = 0 := rfl
            simp [this]
          rw [hn1]
          intro h
          exact one_ne_zero (add_left_cancel (h.trans (add_zero _).symm)) }
    refine ⟨⟨M₀, (hiff M₀).mpr fun _ => rfl⟩, ?_⟩
    rintro ⟨M, hM⟩
    apply Subtype.ext
    ext x
    exact (hiff M).mp hM x
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨M, hM⟩ => ?_⟩
    have h0 := (hiff M).mp hM 0
    rw [zero_add] at h0
    have hpar := M.parity_flip 0
    rw [h0, map_zero] at hpar
    have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hn0 : sideParity n (n : ZMod (2 * n)) = 0 := by
      rcases heven with ⟨m, rfl⟩
      rw [sideParity_natCast, Nat.cast_add]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> decide
      exact h2 _
    exact hpar hn0

/-- Fixed-point count for the half-turn `r n` when `n` is odd: `#Fix(r n) = involutionCount n`. -/
theorem card_fixedBy_r_half_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.r (n : ZMod (2 * n)))) =
      involutionCount n := by
  classical
  have h2n : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
    have hsum : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = ((2 * n : ℕ) : ZMod (2 * n)) := by
      push_cast; ring
    rw [hsum, ZMod.natCast_self]
  have hn_par : sideParity n (n : ZMod (2 * n)) = 1 := by
    rw [sideParity_eq_one_iff, ZMod.val_natCast_of_lt (by have := NeZero.pos n; omega)]
    exact Nat.odd_iff.mp hodd
  have he : Nonempty (MulAction.fixedBy (ParityMatching n) (DihedralGroup.r (n : ZMod (2 * n))) ≃
      Involution n) := ⟨
    { toFun := fun ⟨M, hM⟩ =>
        have hMn : ∀ x, M.mate (x + (n : ZMod (2 * n))) = M.mate x + (n : ZMod (2 * n)) :=
          (mem_fixedBy_r_iff _ M).mp hM
        let f : Fin n → Fin n := fun i =>
          ⟨((M.mate ((2 * i.val : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n))).val) / 2, by
            have := ZMod.val_lt (M.mate ((2 * i.val : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)))
            omega⟩
        have hf_eq : ∀ i : Fin n,
            ((2 * (f i).val : ℕ) : ZMod (2 * n)) =
            M.mate ((2 * i.val : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) := by
          intro i
          set y := M.mate ((2 * i.val : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n))
          have hy_even : y.val % 2 = 0 := by
            apply (sideParity_eq_zero_iff y).mp
            simp only [y, map_add, M.parity_mate, hn_par]
            rw [sideParity_two_mul]; decide
          have hnat : 2 * (y.val / 2) = y.val := by omega
          exact (by rw [hnat, ZMod.natCast_zmod_val] : ((2 * (y.val / 2) : ℕ) : ZMod (2 * n)) = y)
        have hf_inv : Function.Involutive f := by
          intro i
          have hstep := hf_eq (f i)
          rw [hf_eq i, hMn, M.involutive, add_assoc, h2n, add_zero] at hstep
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
            ((2 * (σ ⟨x.val / 2, by have := ZMod.val_lt x; omega⟩).val : ℕ) : ZMod (2 * n)) +
              (n : ZMod (2 * n))
          else
            let y := x + (n : ZMod (2 * n))
            ((2 * (σ ⟨y.val / 2, by have := ZMod.val_lt y; omega⟩).val : ℕ) : ZMod (2 * n))
        have hpar_y : ∀ x : ZMod (2 * n), x.val % 2 ≠ 0 → (x + (n : ZMod (2 * n))).val % 2 = 0 := by
          intro x hx
          apply (sideParity_eq_zero_iff _).mp
          rw [map_add, (sideParity_eq_one_iff x).mpr (by omega), hn_par]
          decide
        have hpar_add : ∀ i : Fin n,
            (((2 * i.val : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n))).val % 2 = 1 := by
          intro i
          apply (sideParity_eq_one_iff _).mp
          rw [map_add, hn_par]
          rw [sideParity_two_mul]; decide
        have hinv : Function.Involutive mateFn := by
          intro x
          have hxlt := ZMod.val_lt x
          by_cases hpar : x.val % 2 = 0
          · simp only [mateFn, hpar, ↓reduceIte]
            set i : Fin n := ⟨x.val / 2, by omega⟩
            have hodd' :
                ¬(((2 * (σ i).val : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n))).val % 2 = 0 := by
              have := hpar_add (σ i); omega
            simp only [hodd', ↓reduceIte, add_assoc, h2n, add_zero]
            have hval : (((2 * (σ i).val : ℕ) : ZMod (2 * n))).val = 2 * (σ i).val :=
              ZMod.val_natCast_of_lt (by have := (σ i).isLt; omega)
            have hfin : ∀ hlt,
                (⟨(((2 * (σ i).val : ℕ) : ZMod (2 * n))).val / 2, hlt⟩ : Fin n) = σ i :=
              fun _ => Fin.ext (by dsimp only; rw [hval]; omega)
            rw [hfin, hσ i]
            have hnat : 2 * (x.val / 2) = x.val := by omega
            simp only [i, hnat, ZMod.natCast_zmod_val]
          · simp only [mateFn, hpar, ↓reduceIte]
            set y := x + (n : ZMod (2 * n))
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
            simp only [j, hnat, ZMod.natCast_zmod_val, y, add_assoc, h2n, add_zero]
        have hflip : ∀ x, sideParity n (mateFn x) ≠ sideParity n x := by
          intro x
          by_cases hpar : x.val % 2 = 0
          · simp only [mateFn, hpar, ↓reduceIte]
            rw [(sideParity_eq_zero_iff x).mpr hpar, map_add, hn_par]
            rw [sideParity_two_mul]; decide
          · simp only [mateFn, hpar, ↓reduceIte]
            rw [(sideParity_eq_one_iff x).mpr (by omega)]
            rw [sideParity_two_mul]; decide
        have heqv : ∀ x, mateFn (x + (n : ZMod (2 * n))) = mateFn x + (n : ZMod (2 * n)) := by
          intro x
          by_cases hpar : x.val % 2 = 0
          · have hxn_odd : ¬(x + (n : ZMod (2 * n))).val % 2 = 0 := by
              have h1 : (x + (n : ZMod (2 * n))).val % 2 = 1 := by
                apply (sideParity_eq_one_iff _).mp
                rw [map_add, (sideParity_eq_zero_iff x).mpr hpar, hn_par, zero_add]
              omega
            simp only [mateFn, hpar, hxn_odd, ↓reduceIte, add_assoc, h2n, add_zero]
          · have hxn_even := hpar_y x hpar
            simp only [mateFn, hxn_even, hpar, ↓reduceIte]
        ⟨⟨mateFn, hinv, hflip⟩, (mem_fixedBy_r_iff _ _).mpr heqv⟩
      left_inv := fun ⟨M, hM⟩ => by
        have hMn := (mem_fixedBy_r_iff _ M).mp hM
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
          set y := M.mate x + (n : ZMod (2 * n))
          have hy_even : y.val % 2 = 0 := by
            apply (sideParity_eq_zero_iff y).mp
            simp only [y, map_add, M.parity_mate, (sideParity_eq_zero_iff x).mpr hpar, hn_par]
            decide
          have hnat : 2 * (y.val / 2) = y.val := by omega
          rw [hnat, ZMod.natCast_zmod_val]
          simp only [y, add_assoc, h2n, add_zero]
        · simp only [hpar, ↓reduceIte, Equiv.coe_fn_mk]
          set y := x + (n : ZMod (2 * n))
          have hy_even : y.val % 2 = 0 := by
            apply (sideParity_eq_zero_iff y).mp
            rw [map_add, (sideParity_eq_one_iff x).mpr (by omega), hn_par]
            decide
          have hyrec : ((2 * (y.val / 2) : ℕ) : ZMod (2 * n)) = y := by
            have : 2 * (y.val / 2) = y.val := by omega
            rw [this, ZMod.natCast_zmod_val]
          rw [hyrec]
          have hmy : M.mate y + (n : ZMod (2 * n)) = M.mate x := by
            simp only [y, hMn, add_assoc, h2n, add_zero]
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
        simp only [heven, ↓reduceIte, add_assoc, h2n, add_zero]
        have hfin : ∀ hlt,
            (⟨(((2 * i.val : ℕ) : ZMod (2 * n))).val / 2, hlt⟩ : Fin n) = i :=
          fun _ => Fin.ext (by dsimp only; rw [hval]; omega)
        rw [hfin, ZMod.val_natCast_of_lt (by have := (σ i).isLt; omega)]
        omega }⟩
  rcases he with ⟨e⟩
  rw [Fintype.card_congr e, card_involution_eq]

/-- Fixed-point count is `0` when `g = gcd(2n, k.val)` is odd and `(2n / g) / 2` is even
(covering e.g. `n = 6, k = 3, 9`). -/
theorem card_fixedBy_r_odd_gcd_even_half {n : ℕ} [NeZero n] (k : ZMod (2 * n))
    (hg_odd : Odd (Nat.gcd (2 * n) k.val))
    (hhalf_even : Even (2 * n / Nat.gcd (2 * n) k.val / 2)) :
    Fintype.card (MulAction.fixedBy (ParityMatching n) (DihedralGroup.r k)) = 0 := by
  classical
  set g := Nat.gcd (2 * n) k.val
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k.val (by have := NeZero.pos n; omega)
  have : NeZero g := ⟨by omega⟩
  have hg_dvd : g ∣ 2 * n := Nat.gcd_dvd_left (2 * n) k.val
  set d := 2 * n / g
  have hgd : g * d = 2 * n := Nat.mul_div_cancel' hg_dvd
  have hd_even : 2 ∣ d := by
    have h2 : 2 ∣ g * d := by rw [hgd]; exact dvd_mul_right 2 n
    have hcop : Nat.Coprime 2 g := by
      rcases hg_odd with ⟨m, hm⟩
      rw [hm]; exact Nat.Coprime.symm (by simp [Nat.coprime_two_right])
    exact hcop.dvd_of_dvd_mul_left h2
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨M, hM⟩ => ?_⟩
  have hMg : ∀ x, M.mate (x + (g : ZMod (2 * n))) = M.mate x + (g : ZMod (2 * n)) :=
    (zmod_equivariant_iff_gcd k M.mate).mp ((mem_fixedBy_r_iff k M).mp hM)
  -- `M.mate` descends to an involution `π` on `ZMod g`.
  let proj : ZMod (2 * n) →+* ZMod g := ZMod.castHom hg_dvd (ZMod g)
  have hdesc : ∀ x y : ZMod (2 * n), proj x = proj y → proj (M.mate x) = proj (M.mate y) := by
    intro x y hxy
    have hsub : proj (y - x) = 0 := by rw [map_sub, hxy, sub_self]
    have hdvd_diff : g ∣ (y - x).val := by
      have hcast : (((y - x).val : ℕ) : ZMod g) = 0 := by
        have h1 : proj (((y - x).val : ℕ) : ZMod (2 * n)) = 0 := by
          rwa [ZMod.natCast_zmod_val]
        simpa [proj] using h1
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    rcases hdvd_diff with ⟨q, hq⟩
    have hy_eq : y = x + ((q * g : ℕ) : ZMod (2 * n)) := by
      have h1 : y - x = ((q * g : ℕ) : ZMod (2 * n)) := by
        rw [← ZMod.natCast_zmod_val (y - x), hq, mul_comm g q]
      exact eq_add_of_sub_eq' h1
    have hadd_g : ∀ c : ℕ, ∀ z, M.mate (z + ((c * g : ℕ) : ZMod (2 * n))) =
        M.mate z + ((c * g : ℕ) : ZMod (2 * n)) := by
      intro c
      induction c with
      | zero => intro z; simp
      | succ c ih =>
        intro z
        have hrew : z + (((c + 1) * g : ℕ) : ZMod (2 * n)) =
            (z + ((c * g : ℕ) : ZMod (2 * n))) + (g : ZMod (2 * n)) := by push_cast; ring
        rw [hrew, hMg, ih]; push_cast; ring
    rw [hy_eq, hadd_g q x, map_add]
    have hg0 : proj ((q * g : ℕ) : ZMod (2 * n)) = 0 := by
      rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [hg0, add_zero]
  let π : ZMod g → ZMod g := fun c => proj (M.mate (c.val : ZMod (2 * n)))
  have hπ_comp : ∀ x : ZMod (2 * n), π (proj x) = proj (M.mate x) := fun x => by
    apply hdesc
    simp [proj]
  have hπ_inv : Function.Involutive π := fun c => by
    change π (proj (M.mate (c.val : ZMod (2 * n)))) = c
    rw [hπ_comp, M.involutive]
    simp [proj]
  -- Every involution on an odd-cardinality finite set has a fixed point!
  have hex_fix : ∃ c : ZMod g, π c = c := by
    by_contra hnofix
    push Not at hnofix
    -- Partition `ZMod g` into unordered pairs `{c, π c}` of size 2 => `2 ∣ g`, contradiction!
    let S : Finset (Finset (ZMod g)) :=
      Finset.univ.image (fun c : ZMod g => ({c, π c} : Finset (ZMod g)))
    have hcard_eq : (Finset.univ : Finset (ZMod g)).card = ∑ p ∈ S, p.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext c
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_and, true_iff, S]
        exact ⟨{c, π c}, ⟨c, rfl⟩, by simp⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, S] at hp hq
        rcases hp with ⟨a, rfl⟩
        rcases hq with ⟨b, rfl⟩
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
        apply hpq
        rcases hxa with rfl | rfl <;> rcases hxb with h | h
        · subst h; rfl
        · rw [h, hπ_inv]; ext z; simp [or_comm]
        · rw [← h, hπ_inv]; ext z; simp [or_comm]
        · have := hπ_inv.injective h; subst this; rfl
    have hsum2 : ∑ p ∈ S, p.card = ∑ _p ∈ S, 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [Finset.mem_image, Finset.mem_univ, true_and, S] at hp
      rcases hp with ⟨a, rfl⟩
      exact Finset.card_pair (hnofix a).symm
    rw [hsum2, Finset.sum_const, smul_eq_mul, Finset.card_univ, ZMod.card] at hcard_eq
    rcases hg_odd with ⟨m, hm⟩
    omega
  rcases hex_fix with ⟨c, hc⟩
  set x : ZMod (2 * n) := (c.val : ZMod (2 * n))
  have hdiff_zero : proj (M.mate x - x) = 0 := by
    rw [map_sub]
    have h1 : proj (M.mate x) = c := hc
    have h2 : proj x = c := by simp [x, proj]
    rw [h1, h2, sub_self]
  have hdvd_diff : g ∣ (M.mate x - x).val := by
    have hcast : (((M.mate x - x).val : ℕ) : ZMod g) = 0 := by
      have h1 : proj (((M.mate x - x).val : ℕ) : ZMod (2 * n)) = 0 := by
        rwa [ZMod.natCast_zmod_val]
      simpa [proj] using h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  rcases hdvd_diff with ⟨t, ht⟩
  have hmx : M.mate x = x + ((t * g : ℕ) : ZMod (2 * n)) := by
    have h1 : M.mate x - x = ((t * g : ℕ) : ZMod (2 * n)) := by
      rw [← ZMod.natCast_zmod_val (M.mate x - x), ht, mul_comm g t]
    exact eq_add_of_sub_eq' h1
  -- Since `M` flips parity and `g` is odd, `t` must be odd.
  have ht_odd : t % 2 = 1 := by
    have hpar := M.parity_flip x
    rw [hmx, map_add] at hpar
    have ht_ne : sideParity n ((t * g : ℕ) : ZMod (2 * n)) ≠ 0 := fun h0 =>
      hpar (by rw [h0, add_zero])
    have hmod : (t * g) % 2 = 1 := by
      have h2 : sideParity n ((t * g : ℕ) : ZMod (2 * n)) = ((t * g : ℕ) : ZMod 2) :=
        sideParity_natCast n (t * g)
      rw [h2] at ht_ne
      have hne0 : ¬2 ∣ t * g := fun h => ht_ne ((ZMod.natCast_eq_zero_iff _ _).mpr h)
      omega
    rcases hg_odd with ⟨m, hm⟩
    rw [Nat.mul_mod, hm] at hmod
    have hg1 : (2 * m + 1) % 2 = 1 := by omega
    rw [hg1, mul_one, Nat.mod_mod] at hmod
    exact hmod
  -- Since `M` is an involution and commutes with `+ g`, `2 * t * g ≡ 0 (mod 2 * n)`.
  have hadd_g : ∀ q : ℕ, ∀ z, M.mate (z + ((q * g : ℕ) : ZMod (2 * n))) =
      M.mate z + ((q * g : ℕ) : ZMod (2 * n)) := by
    intro q
    induction q with
    | zero => intro z; simp
    | succ q ih =>
      intro z
      have hrew : z + (((q + 1) * g : ℕ) : ZMod (2 * n)) =
          (z + ((q * g : ℕ) : ZMod (2 * n))) + (g : ZMod (2 * n)) := by push_cast; ring
      rw [hrew, hMg, ih]; push_cast; ring
  have h2tg : (((2 * t * g : ℕ) : ZMod (2 * n))) = 0 := by
    have hinv := M.involutive x
    rw [hmx, hadd_g t x, hmx] at hinv
    have hsum : x + ((2 * t * g : ℕ) : ZMod (2 * n)) = x + 0 := by
      calc x + ((2 * t * g : ℕ) : ZMod (2 * n))
          = x + ((t * g : ℕ) : ZMod (2 * n)) + ((t * g : ℕ) : ZMod (2 * n)) := by push_cast; ring
        _ = x + 0 := by rw [hinv, add_zero]
    exact add_left_cancel hsum
  rw [ZMod.natCast_eq_zero_iff] at h2tg
  have hd_dvd : d ∣ 2 * t := by
    rw [← hgd, mul_comm g d] at h2tg
    exact (Nat.mul_dvd_mul_iff_right hg_pos).mp h2tg
  have hhalf_dvd : d / 2 ∣ t := by
    rcases hd_even with ⟨d2, hd2⟩
    have hd2_eq : d / 2 = d2 := by omega
    rw [hd2_eq]
    rw [hd2] at hd_dvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd_dvd
  rcases hhalf_even with ⟨r, hr⟩
  have h2_dvd_t : 2 ∣ t := dvd_trans ⟨r, by omega⟩ hhalf_dvd
  omega

end Papers.arxiv_2401_13002
