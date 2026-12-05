module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Peralta Castro, "The Evolution of
   Cryptography through Number Theory", arXiv:2411.14451, https://arxiv.org/abs/2411.14451.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic

/-!
# Alphabet Encodings Modulo 26

Canonical encodings of the 26-letter Latin alphabet into `ZMod 26`, capturing both conventions
used in Fernando Peralta Castro, *"The Evolution of Cryptography through Number Theory"*
(`arXiv:2411.14451`, `paper.md:41, 57`):

* The **0-indexed Vigenère encoding** `vigenereIndex : Fin 26 ≃ ZMod 26`, mapping `A ↦ 0`,
  `B ↦ 1`, ..., `Z ↦ 25` (`paper.md:57`, Tables 5–6).
* The **1-indexed Caesar encoding** `caesarIndex : Fin 26 ≃ ZMod 26`, mapping `A ↦ 1`, `B ↦ 2`,
  ..., `Y ↦ 25`, `Z ↦ 26 = 0` in `ZMod 26` (`paper.md:41, 57`, Tables 2–3).

## Main definitions

* `Papers.arxiv_2411_14451.vigenereIndex`: 0-indexed bijection `Fin 26 ≃ ZMod 26`.
* `Papers.arxiv_2411_14451.caesarIndex`: 1-indexed bijection `Fin 26 ≃ ZMod 26`.
* `Papers.arxiv_2411_14451.caesarIndexNat`: 1-indexed natural value in `{1, ..., 26}`.

## Main results

* `Papers.arxiv_2411_14451.caesarIndex_eq_vigenereIndex_add_one`:
  `caesarIndex i = vigenereIndex i + 1`.
* `Papers.arxiv_2411_14451.caesarIndex_add_commute`: shifting in `ZMod 26` induces the exact
  same permutation on `Fin 26` under the 1-indexed Caesar and 0-indexed Vigenère encodings.
-/

public section

namespace Papers.arxiv_2411_14451

/-- The 0-indexed bijection `Fin 26 ≃ ZMod 26` (`A = 0, B = 1, ..., Z = 25`),
matching the Vigenère convention in `paper.md:57`. -/
@[expose] def vigenereIndex : Fin 26 ≃ ZMod 26 :=
  (ZMod.finEquiv 26).toEquiv

/-- The 1-indexed bijection `Fin 26 ≃ ZMod 26` (`A = 1, B = 2, ..., Y = 25, Z = 26 = 0`),
matching the Caesar convention in `paper.md:41, 57`. -/
@[expose] def caesarIndex : Fin 26 ≃ ZMod 26 :=
  vigenereIndex.trans (Equiv.addRight (1 : ZMod 26))

/-- The 1-indexed natural-number letter position in `{1, ..., 26}` (`A ↦ 1, ..., Z ↦ 26`),
matching Tables 2–3 and the RSA example (`B = 2`, `D = 4`) in `paper.md:41, 126, 136`. -/
@[expose] def caesarIndexNat (i : Fin 26) : ℕ :=
  i.val + 1

/-- Every 0-indexed letter maps to its natural cast in `ZMod 26`. -/
theorem vigenereIndex_eq_natCast (i : Fin 26) :
    vigenereIndex i = (i.val : ZMod 26) := by
  exact (ZMod.natCast_zmod_val (vigenereIndex i)).symm

/-- The canonical natural value of `vigenereIndex i` is `i.val`. -/
theorem val_vigenereIndex (i : Fin 26) :
    (vigenereIndex i).val = i.val :=
  rfl

/-- Every 1-indexed letter maps to `vigenereIndex i + 1` in `ZMod 26`. -/
theorem caesarIndex_eq_vigenereIndex_add_one (i : Fin 26) :
    caesarIndex i = vigenereIndex i + 1 :=
  rfl

/-- The 1-indexed natural position lies in `[1, 26]`. -/
theorem one_le_caesarIndexNat (i : Fin 26) :
    1 ≤ caesarIndexNat i ∧ caesarIndexNat i ≤ 26 :=
  ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt i.isLt⟩

/-- Casting the 1-indexed natural position into `ZMod 26` equals `caesarIndex i`. -/
theorem caesarIndexNat_cast (i : Fin 26) :
    (caesarIndexNat i : ZMod 26) = caesarIndex i := by
  rw [caesarIndexNat, Nat.cast_add, Nat.cast_one, ← vigenereIndex_eq_natCast,
    caesarIndex_eq_vigenereIndex_add_one]

/-- Shifting by `k : ZMod 26` under the 1-indexed Caesar encoding induces the exact same
permutation on `Fin 26` as shifting by `k` under the 0-indexed Vigenère encoding. -/
theorem caesarIndex_add_commute (i : Fin 26) (k : ZMod 26) :
    caesarIndex.symm (caesarIndex i + k) = vigenereIndex.symm (vigenereIndex i + k) := by
  apply caesarIndex.injective
  rw [Equiv.apply_symm_apply, caesarIndex_eq_vigenereIndex_add_one,
    caesarIndex_eq_vigenereIndex_add_one, Equiv.apply_symm_apply, add_right_comm]

/-- Subtracting `k : ZMod 26` under the 1-indexed Caesar encoding induces the exact same
permutation on `Fin 26` as subtracting `k` under the 0-indexed Vigenère encoding. -/
theorem caesarIndex_sub_commute (i : Fin 26) (k : ZMod 26) :
    caesarIndex.symm (caesarIndex i - k) = vigenereIndex.symm (vigenereIndex i - k) := by
  simpa [sub_eq_add_neg] using caesarIndex_add_commute i (-k)

/-- Explicit 0-indexed letter values for the boundary letters `A`, `B`, `L`, `M`, `Z`
referenced in `paper.md:57, 248`. -/
theorem vigenereIndex_boundary_values :
    (vigenereIndex ⟨0, by decide⟩).val = 0 ∧
      (vigenereIndex ⟨1, by decide⟩).val = 1 ∧
      (vigenereIndex ⟨11, by decide⟩).val = 11 ∧
      (vigenereIndex ⟨12, by decide⟩).val = 12 ∧
      (vigenereIndex ⟨25, by decide⟩).val = 25 := by
  decide

/-- Explicit 1-indexed letter values for `A = 1`, `B = 2`, `C = 3`, `D = 4`, `Z = 26`
referenced in `paper.md:41, 57, 126, 136`. -/
theorem caesarIndexNat_boundary_values :
    caesarIndexNat ⟨0, by decide⟩ = 1 ∧
      caesarIndexNat ⟨1, by decide⟩ = 2 ∧
      caesarIndexNat ⟨2, by decide⟩ = 3 ∧
      caesarIndexNat ⟨3, by decide⟩ = 4 ∧
      caesarIndexNat ⟨25, by decide⟩ = 26 := by
  decide

end Papers.arxiv_2411_14451
