module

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

public import Papers.arxiv_2403_20059.OptimalSBoxes
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 4: $\delta^\circ_\gamma = 16$ and 16-Bit SPN Weak-Key Round Propagation

This module formalizes Section 4 (`sec4_experiments.tex`) of Calderini, Civino, and Invernizzi
(*Optimal s-boxes against alternative operations and linear propagation*, `arXiv:2403.20059v1`):

1. **4-bit experimental operation `expAltSubgroup4`**: `expAltMul4`, `expAltTrans4`,
   `expAltSubgroup4`, and `isRegularElemAbelianTwoSubgroup_expAltSubgroup4` for the non-classical
   operation on $\mathbb{F}_2^4$ defined by $b = (0, 1)$.
2. **Probability-`1` `∘`-differential of $\gamma$ (`experimentSBox`)**: `expInputDiff4` (`0x7`),
   `expOutputDiff4` (`0x6`), `altDDTEntry_experimentSBox_eq_sixteen`
   ($\delta^\circ_\gamma(\mathrm{0x7}, \mathrm{0x6}) = 16$), and
   `altDifferentialUniformity_experimentSBox` ($\delta^\circ_\gamma = 16$).
3. **16-bit parallel operation and deterministic SPN round propagation**: `BitVec16`
   (`Fin 4 → BitVec4`), `expAltTrans16`, `expParallelSubgroup16`, `spnSBoxLayer16`, `spnRound`,
   `spnRound_altAdd_eq_of_mem_altAutGroup`, and `altDDTEntry_spnRound_eq_two_pow_sixteen`.

All results are proved under standard Lean axioms.
-/

public section

open scoped Affine

namespace Papers.arxiv_2403_20059

private lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h1 : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = (1 : ZMod 2) • x + (1 : ZMod 2) • x := by simp
    _ = ((1 : ZMod 2) + 1) • x := (add_smul 1 1 x).symm
    _ = 0 := by rw [h1, zero_smul]

/-! ### Section 4 $\delta^\circ_\gamma = 16$ and 16-Bit SPN Weak-Key Round Propagation -/

section Section4Experiment

/-- The quadratic error term `(0, 0, 0, x₀ a₁ + x₁ a₀)` of the Section 4 alternative operation
on `BitVec4` determined by `b = (0, 1)`. -/
def expAltMul4 (x a : BitVec4) : BitVec4 := fun i ↦ if i = 3 then x 0 * a 1 + x 1 * a 0 else 0

theorem expAltMul4_def (x a : BitVec4) :
    expAltMul4 x a = fun i ↦ if i = 3 then x 0 * a 1 + x 1 * a 0 else 0 := by
  ext i; rw [expAltMul4]

@[simp]
theorem expAltMul4_apply (x a : BitVec4) (i : Fin 4) :
    expAltMul4 x a i = if i = 3 then x 0 * a 1 + x 1 * a 0 else 0 := by rw [expAltMul4_def]

private lemma expAltMul4_self (x : BitVec4) : expAltMul4 x x = 0 := by
  ext i; simp only [expAltMul4_apply, Pi.zero_apply]; split_ifs
  · rw [mul_comm (x 1)]; exact zmod2_add_self _
  · rfl

private lemma expAltMul4_add_left (x y a : BitVec4) :
    expAltMul4 (x + y) a = expAltMul4 x a + expAltMul4 y a := by
  ext i; simp only [expAltMul4_apply, Pi.add_apply]; split_ifs <;> ring

private lemma expAltMul4_add_right (x a b : BitVec4) :
    expAltMul4 x (a + b) = expAltMul4 x a + expAltMul4 x b := by
  ext i; simp only [expAltMul4_apply, Pi.add_apply]; split_ifs <;> ring

private lemma expAltMul4_smul_left (c : ZMod 2) (x a : BitVec4) :
    expAltMul4 (c • x) a = c • expAltMul4 x a := by
  ext i; simp only [expAltMul4_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma expAltMul4_left_expAltMul4 (u x a : BitVec4) : expAltMul4 (expAltMul4 u x) a = 0 := by
  ext i; simp [expAltMul4_apply]

private lemma expAltMul4_right_expAltMul4 (x u a : BitVec4) :
    expAltMul4 x (expAltMul4 u a) = 0 := by
  ext i; simp [expAltMul4_apply]

private lemma expAltMul4_zero_left (a : BitVec4) : expAltMul4 0 a = 0 := by
  ext i; simp [expAltMul4_apply]

private lemma expAltMul4_zero_right (x : BitVec4) : expAltMul4 x 0 = 0 := by
  ext i; simp [expAltMul4_apply]

private lemma expAltTrans4_inv_fn (a x : BitVec4) :
    (x + a + expAltMul4 x a) + a + expAltMul4 (x + a + expAltMul4 x a) a = x := by
  rw [expAltMul4_add_left, expAltMul4_add_left, expAltMul4_self, add_zero,
    expAltMul4_left_expAltMul4, add_zero]
  calc (x + a + expAltMul4 x a) + a + expAltMul4 x a
        = x + (a + a) + (expAltMul4 x a + expAltMul4 x a) := by abel
    _ = x := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

/-- Translation `τ_a(x) = x + a + (0, 0, 0, x₀ a₁ + x₁ a₀)` for the Section 4 operation on
`BitVec4`. -/
def expAltTrans4 (a : BitVec4) : BitVec4 ≃ᵃ[ZMod 2] BitVec4 where
  toFun x := x + a + expAltMul4 x a
  invFun x := x + a + expAltMul4 x a
  left_inv := expAltTrans4_inv_fn a
  right_inv := expAltTrans4_inv_fn a
  linear :=
    { toFun := fun x ↦ x + expAltMul4 x a
      invFun := fun x ↦ x + expAltMul4 x a
      left_inv := fun x ↦ by
        dsimp only; rw [expAltMul4_add_left, expAltMul4_left_expAltMul4, add_zero, add_assoc,
          zmod2_add_self, add_zero]
      right_inv := fun x ↦ by
        dsimp only; rw [expAltMul4_add_left, expAltMul4_left_expAltMul4, add_zero, add_assoc,
          zmod2_add_self, add_zero]
      map_add' := fun _ _ ↦ by simp only [expAltMul4_add_left]; abel
      map_smul' := fun _ _ ↦ by simp only [expAltMul4_smul_left, smul_add, RingHom.id_apply] }
  map_vadd' p v := by
    change (v + p) + a + expAltMul4 (v + p) a = (v + expAltMul4 v a) + (p + a + expAltMul4 p a)
    simp only [expAltMul4_add_left]; abel

@[simp]
theorem expAltTrans4_apply (a x : BitVec4) : expAltTrans4 a x = x + a + expAltMul4 x a := by
  ext i; rw [expAltTrans4]; rfl

@[simp]
theorem expAltTrans4_zero : expAltTrans4 0 = 1 := by
  ext x; simp [expAltTrans4_apply, expAltMul4_zero_right]

theorem expAltTrans4_mul (a c : BitVec4) :
    expAltTrans4 a * expAltTrans4 c = expAltTrans4 (a + c + expAltMul4 c a) := by
  refine AffineEquiv.ext fun x ↦ funext fun i ↦ ?_
  simp only [AffineEquiv.coe_mul, Function.comp_apply, expAltTrans4_apply, expAltMul4_add_left,
    expAltMul4_add_right, expAltMul4_left_expAltMul4, expAltMul4_right_expAltMul4, add_zero,
    Pi.add_apply]; abel

@[simp]
theorem expAltTrans4_mul_self (a : BitVec4) : expAltTrans4 a * expAltTrans4 a = 1 := by
  rw [expAltTrans4_mul, expAltMul4_self, add_zero, zmod2_add_self, expAltTrans4_zero]

/-- The regular elementary abelian $2$-subgroup `T_∘ ≤ AGL(BitVec4, +)` for the Section 4
operation defined by `b = (0, 1)`. -/
def expAltSubgroup4 : Subgroup (BitVec4 ≃ᵃ[ZMod 2] BitVec4) where
  carrier := Set.range expAltTrans4
  one_mem' := ⟨0, expAltTrans4_zero⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩; exact ⟨_, (expAltTrans4_mul a c).symm⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a, mul_eq_one_iff_eq_inv.mp (expAltTrans4_mul_self a)⟩

theorem expAltSubgroup4_def :
    (expAltSubgroup4 : Set (BitVec4 ≃ᵃ[ZMod 2] BitVec4)) = Set.range expAltTrans4 :=
  Set.ext fun _ ↦ Iff.rfl

theorem isRegularElemAbelianTwoSubgroup_expAltSubgroup4 :
    IsRegularElemAbelianTwoSubgroup expAltSubgroup4 := by
  refine ⟨?_, fun a ↦ ⟨expAltTrans4 a, ⟨⟨a, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩; exact expAltTrans4_mul_self a
  · simp [expAltTrans4_apply, expAltMul4_zero_left]
  · rintro _ ⟨⟨c, rfl⟩, hc0⟩
    simp only [expAltTrans4_apply, zero_add, expAltMul4_zero_left, add_zero] at hc0; rw [hc0]

@[simp]
theorem altAdd_expAltSubgroup4_apply (x a : BitVec4) :
    altAdd isRegularElemAbelianTwoSubgroup_expAltSubgroup4 x a = x + a + expAltMul4 x a := by
  rw [altAdd_def, (altTrans_eq_iff isRegularElemAbelianTwoSubgroup_expAltSubgroup4).mpr
    ⟨⟨a, rfl⟩, by simp [expAltTrans4_apply, expAltMul4_zero_left]⟩, expAltTrans4_apply]

/-- The input difference `a₀ = (0, 1, 1, 1)` (`0x7`) for which `experimentSBox` has
probability-`1` `∘`-differential `a₀ → b₀`. -/
def expInputDiff4 : BitVec4 := bitVec4EquivFin16.symm 7

theorem expInputDiff4_def : expInputDiff4 = bitVec4EquivFin16.symm 7 := by ext i; rw [expInputDiff4]

theorem expInputDiff4_ne_zero : expInputDiff4 ≠ 0 := fun h0 ↦ by
  have h1 := congrFun h0 3
  rw [expInputDiff4_def, bitVec4EquivFin16_def] at h1; revert h1; decide

/-- The output difference `b₀ = (0, 1, 1, 0)` (`0x6`) for which `experimentSBox` has
probability-`1` `∘`-differential `a₀ → b₀`. -/
def expOutputDiff4 : BitVec4 := bitVec4EquivFin16.symm 6

theorem expOutputDiff4_def : expOutputDiff4 = bitVec4EquivFin16.symm 6 := by
  ext i; rw [expOutputDiff4]

private lemma experimentSBox_altAdd_expInputDiff4 (x : BitVec4) :
    altAdd isRegularElemAbelianTwoSubgroup_expAltSubgroup4
      (experimentSBox x)
      (experimentSBox
        (altAdd isRegularElemAbelianTwoSubgroup_expAltSubgroup4 x expInputDiff4)) =
      expOutputDiff4 := by
  rw [← bitVec4EquivFin16.symm_apply_apply x]; generalize bitVec4EquivFin16 x = u; ext i
  simp only [altAdd_expAltSubgroup4_apply, experimentSBox_apply, expInputDiff4_def,
    expOutputDiff4_def, Equiv.apply_symm_apply, experimentSBoxTable_def, bitVec4EquivFin16_def]
  fin_cases u <;> fin_cases i <;> decide

/-- Section 4 (`sec4_experiments.tex` L10): `experimentSBox` (`γ`) maps the `∘`-difference
`0x7` to `0x6` with probability `1` (`δ^∘_γ(0x7, 0x6) = 16`). -/
theorem altDDTEntry_experimentSBox_eq_sixteen :
    altDDTEntry isRegularElemAbelianTwoSubgroup_expAltSubgroup4
      experimentSBox expInputDiff4 expOutputDiff4 = 16 := by
  rw [altDDTEntry_eq_card_filter, Finset.filter_true_of_mem fun x _ ↦
    experimentSBox_altAdd_expInputDiff4 x, Finset.card_univ]; decide

/-- Section 4 (`sec4_experiments.tex` L10): `δ^∘_γ = 16`. -/
theorem altDifferentialUniformity_experimentSBox :
    altDifferentialUniformity isRegularElemAbelianTwoSubgroup_expAltSubgroup4
      experimentSBox = 16 := by
  apply le_antisymm
  · rw [altDifferentialUniformity_le_iff]; intro a _ b; rw [altDDTEntry_eq_card_filter]
    exact (Finset.card_filter_le _ _).trans (by decide)
  · rw [← altDDTEntry_experimentSBox_eq_sixteen]
    exact altDDTEntry_le_altDifferentialUniformity
      isRegularElemAbelianTwoSubgroup_expAltSubgroup4 expInputDiff4_ne_zero expOutputDiff4

/-- The $16$-bit cipher state space `Fin 4 → BitVec4` (`4` blocks of `4` bits). -/
abbrev BitVec16 := Fin 4 → BitVec4

/-- Blockwise parallel translation on `BitVec16` induced by `expAltTrans4`. -/
def expAltTrans16 (a : BitVec16) : BitVec16 ≃ᵃ[ZMod 2] BitVec16 where
  toFun x i := expAltTrans4 (a i) (x i)
  invFun x i := (expAltTrans4 (a i)).symm (x i)
  left_inv x := funext fun i ↦ (expAltTrans4 (a i)).symm_apply_apply (x i)
  right_inv x := funext fun i ↦ (expAltTrans4 (a i)).apply_symm_apply (x i)
  linear :=
    { toFun := fun x i ↦ (expAltTrans4 (a i)).linear (x i)
      invFun := fun x i ↦ (expAltTrans4 (a i)).linear.symm (x i)
      left_inv := fun x ↦ funext fun i ↦ (expAltTrans4 (a i)).linear.symm_apply_apply (x i)
      right_inv := fun x ↦ funext fun i ↦ (expAltTrans4 (a i)).linear.apply_symm_apply (x i)
      map_add' := fun x y ↦ funext fun i ↦ (expAltTrans4 (a i)).linear.map_add (x i) (y i)
      map_smul' := fun c x ↦ funext fun i ↦ (expAltTrans4 (a i)).linear.map_smul c (x i) }
  map_vadd' p v := funext fun i ↦ (expAltTrans4 (a i)).map_vadd (p i) (v i)

@[simp]
theorem expAltTrans16_apply (a x : BitVec16) (i : Fin 4) :
    expAltTrans16 a x i = expAltTrans4 (a i) (x i) := by ext j; rw [expAltTrans16]; rfl

@[simp]
theorem expAltTrans16_zero : expAltTrans16 0 = 1 := by ext x i; simp

theorem expAltTrans16_mul (a c : BitVec16) :
    expAltTrans16 a * expAltTrans16 c =
      expAltTrans16 (fun i ↦ a i + c i + expAltMul4 (c i) (a i)) := by
  ext x i j
  exact congrFun (congrFun (congrArg DFunLike.coe (expAltTrans4_mul (a i) (c i))) (x i)) j

@[simp]
theorem expAltTrans16_mul_self (a : BitVec16) : expAltTrans16 a * expAltTrans16 a = 1 := by
  ext x i j
  exact congrFun (congrFun (congrArg DFunLike.coe (expAltTrans4_mul_self (a i))) (x i)) j

/-- The $16$-bit parallel regular elementary abelian $2$-subgroup `T_∘ ≤ AGL(BitVec16, +)`
obtained by applying the `b = (0, 1)` operation independently on each of the `4` blocks. -/
def expParallelSubgroup16 : Subgroup (BitVec16 ≃ᵃ[ZMod 2] BitVec16) where
  carrier := Set.range expAltTrans16
  one_mem' := ⟨0, expAltTrans16_zero⟩
  mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨c, rfl⟩; exact ⟨_, (expAltTrans16_mul a c).symm⟩
  inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a, mul_eq_one_iff_eq_inv.mp (expAltTrans16_mul_self a)⟩

theorem expParallelSubgroup16_def :
    (expParallelSubgroup16 : Set (BitVec16 ≃ᵃ[ZMod 2] BitVec16)) = Set.range expAltTrans16 :=
  Set.ext fun _ ↦ Iff.rfl

theorem isRegularElemAbelianTwoSubgroup_expParallelSubgroup16 :
    IsRegularElemAbelianTwoSubgroup expParallelSubgroup16 := by
  refine ⟨?_, fun a ↦ ⟨expAltTrans16 a, ⟨⟨a, rfl⟩, ?_⟩, ?_⟩⟩
  · rintro _ ⟨a, rfl⟩; exact expAltTrans16_mul_self a
  · ext x i; simp [expAltTrans16_apply, expAltTrans4_apply, expAltMul4_zero_left]
  · rintro _ ⟨⟨c, rfl⟩, hc0⟩; ext x i j
    have hi := congrFun hc0 i
    simp only [expAltTrans16_apply, expAltTrans4_apply, Pi.zero_apply, zero_add,
      expAltMul4_zero_left, add_zero] at hi
    simp only [expAltTrans16_apply, hi]

@[simp]
theorem altAdd_expParallelSubgroup16_apply (x a : BitVec16) (i : Fin 4) :
    altAdd isRegularElemAbelianTwoSubgroup_expParallelSubgroup16 x a i =
      altAdd isRegularElemAbelianTwoSubgroup_expAltSubgroup4 (x i) (a i) := by
  rw [altAdd_def, (altTrans_eq_iff isRegularElemAbelianTwoSubgroup_expParallelSubgroup16).mpr
    ⟨⟨a, rfl⟩, by ext j; simp [expAltTrans16_apply, expAltTrans4_apply, expAltMul4_zero_left]⟩,
    expAltTrans16_apply, altAdd_expAltSubgroup4_apply, expAltTrans4_apply]

/-- The $16$-bit parallel S-box layer applying `experimentSBox` (`γ`) to each $4$-bit block. -/
def spnSBoxLayer16 (x : BitVec16) : BitVec16 := fun i ↦ experimentSBox (x i)

theorem spnSBoxLayer16_def : spnSBoxLayer16 = fun x i ↦ experimentSBox (x i) := by
  ext x i; rw [spnSBoxLayer16]

@[simp]
theorem spnSBoxLayer16_apply (x : BitVec16) (i : Fin 4) :
    spnSBoxLayer16 x i = experimentSBox (x i) := by rw [spnSBoxLayer16_def]

/-- One round of the Section 4 $16$-bit SPN: parallel `experimentSBox` layer, followed by linear
diffusion `l ∈ GL(BitVec16, +)`, followed by XOR with round key `k`. -/
def spnRound (l : BitVec16 ≃ₗ[ZMod 2] BitVec16) (k : BitVec16) (x : BitVec16) : BitVec16 :=
  l (spnSBoxLayer16 x) + k

theorem spnRound_def (l : BitVec16 ≃ₗ[ZMod 2] BitVec16) (k : BitVec16) (x : BitVec16) :
    spnRound l k x = l (spnSBoxLayer16 x) + k := by rw [spnRound]

@[simp]
theorem spnRound_apply (l : BitVec16 ≃ₗ[ZMod 2] BitVec16) (k : BitVec16) (x : BitVec16) :
    spnRound l k x = l (spnSBoxLayer16 x) + k := by rw [spnRound_def]

/-- Deterministic $1$-round `∘`-differential propagation on `BitVec16` (`sec4_experiments.tex`
L12–18): for any diffusion layer `l ∈ H_∘`, any weak round key `k ∈ W_∘`, and any input
difference `Δ` with active blocks equal to `expInputDiff4`, the `∘`-output difference after one
SPN round is deterministically `l (fun i ↦ if Δ i = 0 then 0 else expOutputDiff4)` for every
`x : BitVec16`. -/
theorem spnRound_altAdd_eq_of_mem_altAutGroup
    {l : BitVec16 ≃ₗ[ZMod 2] BitVec16}
    (hl : l ∈ altAutGroup isRegularElemAbelianTwoSubgroup_expParallelSubgroup16)
    {k : BitVec16}
    (hk : k ∈ weakKeySubspace isRegularElemAbelianTwoSubgroup_expParallelSubgroup16)
    {Δ : BitVec16} (hΔ : ∀ i : Fin 4, Δ i = 0 ∨ Δ i = expInputDiff4) (x : BitVec16) :
    altAdd isRegularElemAbelianTwoSubgroup_expParallelSubgroup16
        (spnRound l k x)
        (spnRound l k (altAdd isRegularElemAbelianTwoSubgroup_expParallelSubgroup16 x Δ)) =
      l (fun i ↦ if Δ i = 0 then 0 else expOutputDiff4) := by
  let hExp16 := isRegularElemAbelianTwoSubgroup_expParallelSubgroup16
  have hsbox_prop :
      altAdd hExp16 (spnSBoxLayer16 x) (spnSBoxLayer16 (altAdd hExp16 x Δ)) =
        fun i ↦ if Δ i = 0 then 0 else expOutputDiff4 := by
    refine funext fun i ↦ ?_
    simp only [altAdd_expParallelSubgroup16_apply, spnSBoxLayer16_apply]
    rcases hΔ i with hi0 | hia
    · simp [hi0]
    · simp only [hia, expInputDiff4_ne_zero, ↓reduceIte]
      exact experimentSBox_altAdd_expInputDiff4 _
  have hk_prop : ∀ y : BitVec16, y + k = altAdd hExp16 y k := fun y ↦
    ((mem_weakKeySubspace_iff hExp16).mp hk y).symm
  simp only [spnRound_apply]
  rw [hk_prop (l (spnSBoxLayer16 x)), hk_prop (l (spnSBoxLayer16 (altAdd hExp16 x Δ)))]
  calc
    altAdd hExp16 (altAdd hExp16 (l (spnSBoxLayer16 x)) k)
        (altAdd hExp16 (l (spnSBoxLayer16 (altAdd hExp16 x Δ))) k)
      = altAdd hExp16 (l (spnSBoxLayer16 x))
          (altAdd hExp16 (altAdd hExp16 (l (spnSBoxLayer16 (altAdd hExp16 x Δ))) k) k) := by
          rw [altAdd_assoc hExp16]; congr 1; exact altAdd_comm hExp16 k _
    _ = altAdd hExp16 (altAdd hExp16 (l (spnSBoxLayer16 x))
          (l (spnSBoxLayer16 (altAdd hExp16 x Δ)))) (altAdd hExp16 k k) := by
          rw [altAdd_assoc hExp16 (l _), ← altAdd_assoc hExp16]
    _ = altAdd hExp16 (l (spnSBoxLayer16 x)) (l (spnSBoxLayer16 (altAdd hExp16 x Δ))) := by
          rw [altAdd_self hExp16, altAdd_zero hExp16]
    _ = l (altAdd hExp16 (spnSBoxLayer16 x) (spnSBoxLayer16 (altAdd hExp16 x Δ))) :=
          ((mem_altAutGroup_iff hExp16).mp hl _ _).symm
    _ = l (fun i ↦ if Δ i = 0 then 0 else expOutputDiff4) := by rw [hsbox_prop]

/-- Probability-`1` $16$-bit `∘`-DDT entry (`2 ^ 16 = 65536`) for one SPN round under
`l ∈ H_∘` and `k ∈ W_∘`. -/
theorem altDDTEntry_spnRound_eq_two_pow_sixteen
    {l : BitVec16 ≃ₗ[ZMod 2] BitVec16}
    (hl : l ∈ altAutGroup isRegularElemAbelianTwoSubgroup_expParallelSubgroup16)
    {k : BitVec16}
    (hk : k ∈ weakKeySubspace isRegularElemAbelianTwoSubgroup_expParallelSubgroup16)
    {Δ : BitVec16} (hΔ : ∀ i : Fin 4, Δ i = 0 ∨ Δ i = expInputDiff4) :
    altDDTEntry isRegularElemAbelianTwoSubgroup_expParallelSubgroup16
      (spnRound l k) Δ (l (fun i ↦ if Δ i = 0 then 0 else expOutputDiff4)) = 2 ^ 16 := by
  rw [altDDTEntry_eq_card_filter,
    Finset.filter_true_of_mem fun x _ ↦ spnRound_altAdd_eq_of_mem_altAutGroup hl hk hΔ x,
    Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num

end Section4Experiment

end Papers.arxiv_2403_20059
