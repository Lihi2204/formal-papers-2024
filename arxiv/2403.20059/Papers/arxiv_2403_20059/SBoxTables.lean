module

public import Papers.arxiv_2403_20059.Idea2LocalHelpers
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Function.Defs

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Calderini, Roberto Civino, Riccardo
   Invernizzi, "Optimal s-boxes against alternative operations and linear propagation",
   arXiv:2403.20059 (v1), https://arxiv.org/abs/2403.20059, DOI:
   https://doi.org/10.1016/j.disc.2025.114870. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


/-!
# Optimal 4-Bit S-Box Tables and Section 4 Experimental S-Box

This module formalizes the MSB-first $4$-bit binary encoding on $\mathbb{F}_2^4$, the $16$ optimal
$4$-bit S-box class representatives $G_0, \dots, G_{15}$ from Leander and Poschmann (2007) as
tabulated in Section 3 (Table 1) of Calderini, Civino, and Invernizzi (arXiv:2403.20059v1), and
the $4$-bit experimental permutation $\gamma$ from Section 4:

1. **MSB-first $4$-bit encoding**: `BitVec4` (`Fin 4 → ZMod 2`) and the explicit bijection
   `bitVec4EquivFin16 : BitVec4 ≃ Fin 16`.
2. **Leander–Poschmann optimal $4$-bit S-boxes**: `leanderPoschmannTable`, `leanderPoschmannSBox`,
   `bijective_leanderPoschmannSBox`, `leanderPoschmannPerm`, and
   `differentialUniformity_leanderPoschmannSBox` ($\delta_{G_i} = 4$ for all $0 \le i < 16$).
3. **Section 4 experimental S-box $\gamma$**: `experimentSBoxTable`, `experimentSBox`,
   `bijective_experimentSBox`, `experimentSBoxPerm`, explicit $\mathbb{F}_2$-affine equivalence
   `areAffineEquivalent_leanderPoschmann0_experimentSBox` between $G_0$ and $\gamma$, and
   `differentialUniformity_experimentSBox` ($\delta_\gamma = 4$).

All results in this file are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_20059

/-! ### MSB-First 4-Bit Encoding -/

/-- The $4$-dimensional binary vector space $\mathbb{F}_2^4$ indexed MSB-first (`0` is bit $3$,
`3` is bit $0$). -/
abbrev BitVec4 := Fin 4 → ZMod 2

/-- Explicit MSB-first bijection between `BitVec4` and `Fin 16`, mapping `(x₀, x₁, x₂, x₃)` to
`8 * x₀.val + 4 * x₁.val + 2 * x₂.val + x₃.val`. -/
def bitVec4EquivFin16 : BitVec4 ≃ Fin 16 where
  toFun x :=
    ⟨8 * (x 0).val + 4 * (x 1).val + 2 * (x 2).val + (x 3).val, by
      have h0 := (x 0).val_lt
      have h1 := (x 1).val_lt
      have h2 := (x 2).val_lt
      have h3 := (x 3).val_lt
      omega⟩
  invFun n i := ((n.val / 2 ^ (3 - i.val) : ℕ) : ZMod 2)
  left_inv := by decide
  right_inv := by decide

theorem bitVec4EquivFin16_def :
    bitVec4EquivFin16 =
      { toFun := fun x ↦
          ⟨8 * (x 0).val + 4 * (x 1).val + 2 * (x 2).val + (x 3).val, by
            have h0 := (x 0).val_lt
            have h1 := (x 1).val_lt
            have h2 := (x 2).val_lt
            have h3 := (x 3).val_lt
            omega⟩
        invFun := fun n i ↦ ((n.val / 2 ^ (3 - i.val) : ℕ) : ZMod 2)
        left_inv := by decide
        right_inv := by decide } := by rfl

@[simp]
theorem bitVec4EquivFin16_apply (x : BitVec4) :
    (bitVec4EquivFin16 x).val =
      8 * (x 0).val + 4 * (x 1).val + 2 * (x 2).val + (x 3).val := by rfl

@[simp]
theorem bitVec4EquivFin16_symm_apply (n : Fin 16) (i : Fin 4) :
    bitVec4EquivFin16.symm n i = ((n.val / 2 ^ (3 - i.val) : ℕ) : ZMod 2) := by rfl

@[simp]
theorem bitVec4EquivFin16_zero : bitVec4EquivFin16 0 = 0 := by decide

@[simp]
theorem bitVec4EquivFin16_symm_zero : bitVec4EquivFin16.symm 0 = 0 := by decide

/-- `BitVec4` has cardinality `16`. -/
theorem card_bitVec4 : Nat.card BitVec4 = 16 := by
  rw [Nat.card_congr bitVec4EquivFin16, Nat.card_eq_fintype_card]
  decide

/-! ### Leander–Poschmann Table 1 Representatives -/

private def lookupRow (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : Fin 16)
    (x : Fin 16) : Fin 16 :=
  match x.val with
  | 0  => r0  | 1  => r1  | 2  => r2  | 3  => r3
  | 4  => r4  | 5  => r5  | 6  => r6  | 7  => r7
  | 8  => r8  | 9  => r9  | 10 => r10 | 11 => r11
  | 12 => r12 | 13 => r13 | 14 => r14 | _  => r15

/-- Lookup table of the $16$ optimal $4$-bit S-box class representatives $G_0, \dots, G_{15}$
from Leander and Poschmann (2007), Table 1 (MSB-first hexadecimal encoding). -/
def leanderPoschmannTable (i x : Fin 16) : Fin 16 :=
  match i.val with
  | 0  => lookupRow 0 1 2 13 4 7 15 6 8 11 12 9 3 14 10 5 x
  | 1  => lookupRow 0 1 2 13 4 7 15 6 8 11 14 3 5 9 10 12 x
  | 2  => lookupRow 0 1 2 13 4 7 15 6 8 11 14 3 10 12 5 9 x
  | 3  => lookupRow 0 1 2 13 4 7 15 6 8 12 5 3 10 14 11 9 x
  | 4  => lookupRow 0 1 2 13 4 7 15 6 8 12 9 11 10 14 5 3 x
  | 5  => lookupRow 0 1 2 13 4 7 15 6 8 12 11 9 10 14 3 5 x
  | 6  => lookupRow 0 1 2 13 4 7 15 6 8 12 11 9 10 14 5 3 x
  | 7  => lookupRow 0 1 2 13 4 7 15 6 8 12 14 11 10 9 3 5 x
  | 8  => lookupRow 0 1 2 13 4 7 15 6 8 14 9 5 10 11 3 12 x
  | 9  => lookupRow 0 1 2 13 4 7 15 6 8 14 11 3 5 9 10 12 x
  | 10 => lookupRow 0 1 2 13 4 7 15 6 8 14 11 5 10 9 3 12 x
  | 11 => lookupRow 0 1 2 13 4 7 15 6 8 14 11 10 5 9 12 3 x
  | 12 => lookupRow 0 1 2 13 4 7 15 6 8 14 11 10 9 3 12 5 x
  | 13 => lookupRow 0 1 2 13 4 7 15 6 8 14 12 9 5 11 10 3 x
  | 14 => lookupRow 0 1 2 13 4 7 15 6 8 14 12 11 3 9 5 10 x
  | _  => lookupRow 0 1 2 13 4 7 15 6 8 14 12 11 9 3 10 5 x

theorem leanderPoschmannTable_def (i x : Fin 16) :
    leanderPoschmannTable i x =
      match i.val with
      | 0  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 11, 12, 9, 3, 14, 10, 5] x
      | 1  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 11, 14, 3, 5, 9, 10, 12] x
      | 2  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 11, 14, 3, 10, 12, 5, 9] x
      | 3  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 12, 5, 3, 10, 14, 11, 9] x
      | 4  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 12, 9, 11, 10, 14, 5, 3] x
      | 5  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 12, 11, 9, 10, 14, 3, 5] x
      | 6  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 12, 11, 9, 10, 14, 5, 3] x
      | 7  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 12, 14, 11, 10, 9, 3, 5] x
      | 8  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 14, 9, 5, 10, 11, 3, 12] x
      | 9  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 14, 11, 3, 5, 9, 10, 12] x
      | 10 => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 14, 11, 5, 10, 9, 3, 12] x
      | 11 => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 14, 11, 10, 5, 9, 12, 3] x
      | 12 => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 14, 11, 10, 9, 3, 12, 5] x
      | 13 => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 14, 12, 9, 5, 11, 10, 3] x
      | 14 => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 14, 12, 11, 3, 9, 5, 10] x
      | _  => ![0, 1, 2, 13, 4, 7, 15, 6, 8, 14, 12, 11, 9, 3, 10, 5] x := by
  revert i x; decide

@[simp]
theorem leanderPoschmannTable_zero (i : Fin 16) : leanderPoschmannTable i 0 = 0 := by
  revert i; decide

/-- Each Leander–Poschmann lookup table row `leanderPoschmannTable i` is injective. -/
theorem injective_leanderPoschmannTable (i : Fin 16) :
    Function.Injective (leanderPoschmannTable i) := by
  revert i; decide

/-- Each Leander–Poschmann lookup table row `leanderPoschmannTable i` is bijective. -/
theorem bijective_leanderPoschmannTable (i : Fin 16) :
    Function.Bijective (leanderPoschmannTable i) :=
  Finite.injective_iff_bijective.mp (injective_leanderPoschmannTable i)

/-- The $i$-th Leander–Poschmann optimal $4$-bit S-box $G_i : \mathbb{F}_2^4 \to \mathbb{F}_2^4$
($0 \le i < 16$). -/
def leanderPoschmannSBox (i : Fin 16) : BitVec4 → BitVec4 :=
  bitVec4EquivFin16.symm ∘ leanderPoschmannTable i ∘ bitVec4EquivFin16

theorem leanderPoschmannSBox_def (i : Fin 16) :
    leanderPoschmannSBox i =
      bitVec4EquivFin16.symm ∘ leanderPoschmannTable i ∘ bitVec4EquivFin16 := by rfl

@[simp]
theorem leanderPoschmannSBox_apply (i : Fin 16) (x : BitVec4) :
    leanderPoschmannSBox i x =
      bitVec4EquivFin16.symm (leanderPoschmannTable i (bitVec4EquivFin16 x)) := by rfl

/-- Each Leander–Poschmann representative $G_i$ fixes `0`. -/
theorem leanderPoschmannSBox_zero (i : Fin 16) : leanderPoschmannSBox i 0 = 0 := by
  simp [leanderPoschmannSBox_apply]

/-- Each Leander–Poschmann representative $G_i$ is a bijection on `BitVec4`. -/
theorem bijective_leanderPoschmannSBox (i : Fin 16) :
    Function.Bijective (leanderPoschmannSBox i) :=
  bitVec4EquivFin16.symm.bijective.comp
    ((bijective_leanderPoschmannTable i).comp bitVec4EquivFin16.bijective)

/-- The $i$-th Leander–Poschmann optimal $4$-bit S-box bundled as a permutation in
$\mathrm{Sym}(\mathbb{F}_2^4)$. -/
noncomputable def leanderPoschmannPerm (i : Fin 16) : Equiv.Perm BitVec4 :=
  Equiv.ofBijective (leanderPoschmannSBox i) (bijective_leanderPoschmannSBox i)

theorem leanderPoschmannPerm_def (i : Fin 16) :
    leanderPoschmannPerm i =
      Equiv.ofBijective (leanderPoschmannSBox i) (bijective_leanderPoschmannSBox i) := by rfl

@[simp]
theorem coe_leanderPoschmannPerm (i : Fin 16) :
    ⇑(leanderPoschmannPerm i) = leanderPoschmannSBox i := by rfl

@[simp]
theorem leanderPoschmannPerm_apply (i : Fin 16) (x : BitVec4) :
    leanderPoschmannPerm i x = leanderPoschmannSBox i x := by rfl

/-! ### Computable `Fin 16` DDT Transfer and Differential Uniformity of $G_0, \dots, G_{15}$ -/

private def fin16Xor (u v : Fin 16) : Fin 16 :=
  ⟨(u.val ^^^ v.val) % 16, Nat.mod_lt _ (by decide)⟩

private lemma bitVec4EquivFin16_add (x y : BitVec4) :
    bitVec4EquivFin16 (x + y) = fin16Xor (bitVec4EquivFin16 x) (bitVec4EquivFin16 y) := by
  revert x y; decide

private def fin16DdtEntry (T : Fin 16 → Fin 16) (da db : Fin 16) : ℕ :=
  (List.finRange 16).countP fun u ↦ decide (fin16Xor (T u) (T (fin16Xor u da)) = db)

private lemma fin16DdtEntry_eq_card_filter (T : Fin 16 → Fin 16) (da db : Fin 16) :
    fin16DdtEntry T da db =
      (Finset.univ.filter fun u : Fin 16 ↦ fin16Xor (T u) (T (fin16Xor u da)) = db).card := by
  rw [Finset.card_filter, fin16DdtEntry]
  suffices ∀ l : List (Fin 16),
      (l.countP fun u ↦ decide (fin16Xor (T u) (T (fin16Xor u da)) = db)) =
        (l.map fun u ↦ if fin16Xor (T u) (T (fin16Xor u da)) = db then 1 else 0).sum from
    this (List.finRange 16)
  intro l
  induction l with
  | nil => rfl
  | cons u us ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : fin16Xor (T u) (T (fin16Xor u da)) = db <;> simp [h, Nat.add_comm]

private lemma ddtEntry_eq_fin16DdtEntry (T : Fin 16 → Fin 16) (a b : BitVec4) :
    BooleanFunction.ddtEntry (bitVec4EquivFin16.symm ∘ T ∘ bitVec4EquivFin16) a b =
      fin16DdtEntry T (bitVec4EquivFin16 a) (bitVec4EquivFin16 b) := by
  rw [BooleanFunction.ddtEntry_eq_card_filter_add_zmod2, fin16DdtEntry_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ bitVec4EquivFin16 x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx ⊢
    have h1 : bitVec4EquivFin16
        (bitVec4EquivFin16.symm (T (bitVec4EquivFin16 x)) +
          bitVec4EquivFin16.symm (T (bitVec4EquivFin16 (x + a)))) =
        bitVec4EquivFin16 b := congrArg bitVec4EquivFin16 hx
    rwa [bitVec4EquivFin16_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      bitVec4EquivFin16_add] at h1
  · intro x₁ _ x₂ _ h
    exact bitVec4EquivFin16.injective h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨bitVec4EquivFin16.symm u, ?_, Equiv.apply_symm_apply _ u⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    apply bitVec4EquivFin16.injective
    rw [bitVec4EquivFin16_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      bitVec4EquivFin16_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hu

private lemma fin16DdtEntry_leanderPoschmannTable_le_four (i da db : Fin 16) (hda : da ≠ 0) :
    fin16DdtEntry (leanderPoschmannTable i) da db ≤ 4 := by
  revert da db hda
  fin_cases i <;> decide

private lemma exists_fin16DdtEntry_leanderPoschmannTable_eq_four (i : Fin 16) :
    ∃ da db : Fin 16, da ≠ 0 ∧ fin16DdtEntry (leanderPoschmannTable i) da db = 4 := by
  fin_cases i <;> decide

/-- Every Leander–Poschmann class representative $G_i$ ($0 \le i < 16$) has classical differential
uniformity $\delta_{G_i} = 4$. -/
theorem differentialUniformity_leanderPoschmannSBox (i : Fin 16) :
    BooleanFunction.differentialUniformity (leanderPoschmannSBox i) = 4 := by
  apply le_antisymm
  · rw [BooleanFunction.differentialUniformity_le_iff]
    intro a ha b
    rw [leanderPoschmannSBox_def, ddtEntry_eq_fin16DdtEntry]
    have hda : bitVec4EquivFin16 a ≠ 0 := by
      intro h0
      exact ha (bitVec4EquivFin16.injective (h0.trans bitVec4EquivFin16_zero.symm))
    exact fin16DdtEntry_leanderPoschmannTable_le_four i (bitVec4EquivFin16 a)
      (bitVec4EquivFin16 b) hda
  · obtain ⟨da, db, hda, h4⟩ := exists_fin16DdtEntry_leanderPoschmannTable_eq_four i
    have ha : bitVec4EquivFin16.symm da ≠ 0 := by
      intro h0
      exact hda (bitVec4EquivFin16.symm.injective (h0.trans bitVec4EquivFin16_symm_zero.symm))
    calc
      4 = fin16DdtEntry (leanderPoschmannTable i) da db := h4.symm
      _ = BooleanFunction.ddtEntry (leanderPoschmannSBox i)
            (bitVec4EquivFin16.symm da) (bitVec4EquivFin16.symm db) := by
          rw [leanderPoschmannSBox_def, ddtEntry_eq_fin16DdtEntry, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
      _ ≤ BooleanFunction.differentialUniformity (leanderPoschmannSBox i) :=
          BooleanFunction.ddtEntry_le_differentialUniformity ha (bitVec4EquivFin16.symm db)

/-! ### Section 4 Experimental S-Box $\gamma$ and Affine Equivalence to $G_0$ -/

/-- Lookup table of the Section 4 experimental $4$-bit S-box $\gamma$:
`(0, E, B, 1, 7, C, 9, 6, D, 3, 4, F, 2, 8, A, 5)` (MSB-first hexadecimal encoding). -/
def experimentSBoxTable (x : Fin 16) : Fin 16 :=
  lookupRow 0 14 11 1 7 12 9 6 13 3 4 15 2 8 10 5 x

theorem experimentSBoxTable_def (x : Fin 16) :
    experimentSBoxTable x = ![0, 14, 11, 1, 7, 12, 9, 6, 13, 3, 4, 15, 2, 8, 10, 5] x := by
  revert x; decide

@[simp]
theorem experimentSBoxTable_zero : experimentSBoxTable 0 = 0 := by decide

/-- `experimentSBoxTable` is injective on `Fin 16`. -/
theorem injective_experimentSBoxTable : Function.Injective experimentSBoxTable := by decide

/-- `experimentSBoxTable` is bijective on `Fin 16`. -/
theorem bijective_experimentSBoxTable : Function.Bijective experimentSBoxTable :=
  Finite.injective_iff_bijective.mp injective_experimentSBoxTable

/-- The Section 4 experimental $4$-bit S-box $\gamma : \mathbb{F}_2^4 \to \mathbb{F}_2^4$. -/
def experimentSBox : BitVec4 → BitVec4 :=
  bitVec4EquivFin16.symm ∘ experimentSBoxTable ∘ bitVec4EquivFin16

theorem experimentSBox_def :
    experimentSBox = bitVec4EquivFin16.symm ∘ experimentSBoxTable ∘ bitVec4EquivFin16 := by rfl

@[simp]
theorem experimentSBox_apply (x : BitVec4) :
    experimentSBox x = bitVec4EquivFin16.symm (experimentSBoxTable (bitVec4EquivFin16 x)) := by rfl

/-- `experimentSBox` fixes `0`. -/
theorem experimentSBox_zero : experimentSBox 0 = 0 := by
  simp [experimentSBox_apply]

/-- The Section 4 experimental S-box $\gamma$ is a bijection on `BitVec4`. -/
theorem bijective_experimentSBox : Function.Bijective experimentSBox :=
  bitVec4EquivFin16.symm.bijective.comp
    (bijective_experimentSBoxTable.comp bitVec4EquivFin16.bijective)

/-- The Section 4 experimental $4$-bit S-box $\gamma$ bundled as a permutation in
$\mathrm{Sym}(\mathbb{F}_2^4)$. -/
noncomputable def experimentSBoxPerm : Equiv.Perm BitVec4 :=
  Equiv.ofBijective experimentSBox bijective_experimentSBox

theorem experimentSBoxPerm_def :
    experimentSBoxPerm = Equiv.ofBijective experimentSBox bijective_experimentSBox := by rfl

@[simp]
theorem coe_experimentSBoxPerm : ⇑experimentSBoxPerm = experimentSBox := by rfl

@[simp]
theorem experimentSBoxPerm_apply (x : BitVec4) : experimentSBoxPerm x = experimentSBox x := by rfl

private def linFun (c0 c1 c2 c3 : BitVec4) (x : BitVec4) : BitVec4 :=
  x 0 • c0 + x 1 • c1 + x 2 • c2 + x 3 • c3

private def linEquivOfCols (c0 c1 c2 c3 d0 d1 d2 d3 : BitVec4)
    (hleft : ∀ x : BitVec4, linFun d0 d1 d2 d3 (linFun c0 c1 c2 c3 x) = x)
    (hright : ∀ x : BitVec4, linFun c0 c1 c2 c3 (linFun d0 d1 d2 d3 x) = x) :
    BitVec4 ≃ₗ[ZMod 2] BitVec4 where
  toFun := linFun c0 c1 c2 c3
  map_add' x y := by
    simp only [linFun, Pi.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [linFun, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
  invFun := linFun d0 d1 d2 d3
  left_inv := hleft
  right_inv := hright

private def affineEquivOfCols (c0 c1 c2 c3 d0 d1 d2 d3 t : BitVec4)
    (hleft : ∀ x : BitVec4, linFun d0 d1 d2 d3 (linFun c0 c1 c2 c3 x) = x)
    (hright : ∀ x : BitVec4, linFun c0 c1 c2 c3 (linFun d0 d1 d2 d3 x) = x) :
    BitVec4 ≃ᵃ[ZMod 2] BitVec4 :=
  (linEquivOfCols c0 c1 c2 c3 d0 d1 d2 d3 hleft hright).toAffineEquiv.trans
    (AffineEquiv.vaddConst (ZMod 2) t)

private def alphaEquiv : BitVec4 ≃ᵃ[ZMod 2] BitVec4 :=
  affineEquivOfCols
    (bitVec4EquivFin16.symm 2) (bitVec4EquivFin16.symm 1)
    (bitVec4EquivFin16.symm 7) (bitVec4EquivFin16.symm 11)
    (bitVec4EquivFin16.symm 13) (bitVec4EquivFin16.symm 14)
    (bitVec4EquivFin16.symm 8) (bitVec4EquivFin16.symm 4)
    (bitVec4EquivFin16.symm 2)
    (by decide) (by decide)

private def betaEquiv : BitVec4 ≃ᵃ[ZMod 2] BitVec4 :=
  affineEquivOfCols
    (bitVec4EquivFin16.symm 1) (bitVec4EquivFin16.symm 4)
    (bitVec4EquivFin16.symm 13) (bitVec4EquivFin16.symm 15)
    (bitVec4EquivFin16.symm 14) (bitVec4EquivFin16.symm 4)
    (bitVec4EquivFin16.symm 3) (bitVec4EquivFin16.symm 8)
    (bitVec4EquivFin16.symm 13)
    (by decide) (by decide)

/-- The Section 4 experimental S-box $\gamma$ belongs to the affine equivalence class of
Leander–Poschmann's first representative $G_0$ (`experimentSBox = β ∘ leanderPoschmannSBox 0 ∘ α`).
-/
theorem areAffineEquivalent_leanderPoschmann0_experimentSBox :
    BooleanFunction.AreAffineEquivalent (ZMod 2) (leanderPoschmannSBox 0) experimentSBox := by
  refine BooleanFunction.areAffineEquivalent_iff.mpr ⟨alphaEquiv, betaEquiv, ?_⟩
  ext x : 1
  revert x
  decide

/-- The Section 4 experimental S-box $\gamma$ has classical differential uniformity
$\delta_\gamma = 4$. -/
theorem differentialUniformity_experimentSBox :
    BooleanFunction.differentialUniformity experimentSBox = 4 :=
  areAffineEquivalent_leanderPoschmann0_experimentSBox.differentialUniformity_eq.trans
    (differentialUniformity_leanderPoschmannSBox 0)

end Papers.arxiv_2403_20059
