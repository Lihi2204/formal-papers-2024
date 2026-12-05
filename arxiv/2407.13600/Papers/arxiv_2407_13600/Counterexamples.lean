module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Spherically
   orderable groups", arXiv:2407.13600, https://arxiv.org/abs/2407.13600. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Rat
public import Papers.arxiv_2407_13600.AbelianGroups
public import Papers.arxiv_2407_13600.EmptySpectrum
public import Papers.arxiv_2407_13600.FiniteAndCyclic

import Mathlib.Tactic.FinCases

/-!
# Source Discrepancies, Sharp Counterexamples, and Joint Non-Vacuity Witnesses

This module proves compiled counterexamples on the paper's exact shared definitions for all four
mathematical discrepancies in `main.tex` (paired with their sharp
repaired theorems in `CriterionAndSpectrum.lean`, `FiniteAndCyclic.lean`, `AbelianGroups.lean`, and
below), together with concrete joint-hypothesis non-vacuity witnesses across all spherical spectrum
classes:

1. **$3$-Spherical Orders vs. Circular Orders (`main.tex:102–103, 163–166`)**:
   - **Set level**: `nonCircularSpherical3` is a genuine $3$-spherical order on `Fin 4`
     (`isSphericalOrder_nonCircularSpherical3`) whose $4$-simplex coboundary equals $+2 \ne 0$, so
     it is not induced by any circular order cocycle (`not_exists_cocycle_nonCircularSpherical3`).
   - **Group level**: `ZMod 3 × ZMod 3` satisfies `3 ∈ addSphericalSpectrum (ZMod 3 × ZMod 3)`
     (`mem_addSphericalSpectrum_three_zmod3_prod`), whereas `Multiplicative (ZMod 3 × ZMod 3)` is
     neither circularly orderable nor bi-circularly orderable
     (`not_isCircularlyOrderable_zmod3_prod`, `not_isBiCircularlyOrderable_zmod3_prod`), via
     Świerczkowski's representation theorem into `Γ × Multiplicative UnitAddCircle`.
2. **`Corollary \label{cor_circ_cr2}` (`main.tex:322–324`)**:
   - The Klein four-group `ZMod 2 × ZMod 2` refutes the literal claim that every abelian group
     satisfies `3 ∈ sphericalSpectrum G` (`not_mem_addSphericalSpectrum_three_zmod2_prod`,
     `not_forall_commGroup_mem_sphericalSpectrum_three`), and has exact spherical spectrum
     `addSphericalSpectrum (ZMod 2 × ZMod 2) = {n : ℕ | 4 ≤ n}` (`addSphericalSpectrum_zmod2_prod`).
3. **`Proposition \label{pr_so1}` and `Theorem \label{th_Z_m}` (`main.tex:455–489`)**:
   - Sudoplatov's `<`-coordinated `linearSphericalOrder n (ZMod m)` fails bi-invariance for
     **every** even `n` with `2 ≤ n ≤ m`
     (`not_isAddBiInvariantSphericalOrder_linearSphericalOrder_zmod_of_even`).
   - Both `4 ∉ addSphericalSpectrum (ZMod 5)` (with `2 < 4 < 5` and `¬ (4 ∣ 5)`) and
     `6 ∉ addSphericalSpectrum (ZMod 8)` (with `2 < 6 < 8` and `¬ (6 ∣ 8)`) refute the literal
     divisibility formulas of `pr_so1` and `th_Z_m` (`not_forall_pr_so1_literal`).
4. **`Remark \label{rem_sp_perm}` (`main.tex:251–253`)**:
   - When `Nat.card G = n` with `4 ≤ n`, the derivative subgroup `derivativeSubgroup hK` is
     **never** equal to `derivativeEvenPermSubgroup hK.isSphericalOrder`
     (`derivativeSubgroup_ne_evenPermSubgroup_of_card_eq_of_four_le`), with a concrete witness at
     `n = 5` on `Multiplicative (ZMod 5)`
     (`exists_card_five_derivativeSubgroup_ne_evenPermSubgroup`), while for `Nat.card G = 3`
     equality always holds (`derivativeSubgroup_eq_evenPermSubgroup_of_card_eq_three`).
5. **Concrete Joint-Hypothesis Non-Vacuity Witnesses**:
   - Concrete witnesses simultaneously instantiating all spectrum taxonomy classes (`ℤ × ℚ`,
     `ZMod 3 × ZMod 5`, `ZMod 2 × ZMod 2`, `ZMod 6`, and `TorsionFreeEmptySpectrumGroup`).

## Main declarations

- `Papers.arxiv_2407_13600.nonCircularSpherical3`,
  `Papers.arxiv_2407_13600.isSphericalOrder_nonCircularSpherical3`,
  `Papers.arxiv_2407_13600.not_exists_cocycle_nonCircularSpherical3`.
- `Papers.arxiv_2407_13600.isCircularlyOrderable_iff_isBiCircularlyOrderable_of_commGroup`,
  `Papers.arxiv_2407_13600.mem_addSphericalSpectrum_three_zmod3_prod`,
  `Papers.arxiv_2407_13600.not_isBiCircularlyOrderable_zmod3_prod`,
  `Papers.arxiv_2407_13600.not_isCircularlyOrderable_zmod3_prod`,
  `exists_commGroup_mem_sphericalSpectrum_three_and_not_circularlyOrderable`
  (group-level separation of $3$-spherical and circular orderability).
- `Papers.arxiv_2407_13600.not_mem_addSphericalSpectrum_three_zmod2_prod`,
  `Papers.arxiv_2407_13600.not_forall_commGroup_mem_sphericalSpectrum_three`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum_zmod2_prod`.
- `Papers.arxiv_2407_13600.not_isAddBiInvariantSphericalOrder_linearSphericalOrder_zmod_of_even`,
  `Papers.arxiv_2407_13600.not_mem_addSphericalSpectrum_four_zmod5_counterexample`,
  `Papers.arxiv_2407_13600.not_mem_addSphericalSpectrum_six_zmod8_counterexample`,
  `Papers.arxiv_2407_13600.not_forall_pr_so1_literal`.
- `Papers.arxiv_2407_13600.derivativeSubgroup_ne_evenPermSubgroup_of_card_eq_of_four_le`,
  `Papers.arxiv_2407_13600.exists_card_five_derivativeSubgroup_ne_evenPermSubgroup`,
  `Papers.arxiv_2407_13600.derivativeSubgroup_eq_evenPermSubgroup_of_card_eq_three`.
- `Papers.arxiv_2407_13600.witness_int_prod_rat_totally_spherically_orderable`,
  `Papers.arxiv_2407_13600.witness_zmod3_prod_zmod5_odd_abelian`,
  `Papers.arxiv_2407_13600.witness_spectrum_taxonomy_complete`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.13600`, Section 2,
lines 102–103, 163–166, 251–253, 322–324, 455–489) and `Papers/arxiv_2407_13600/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2407_13600

/-! ### Discrepancy 1: $3$-spherical orders vs. circular orders (`main.tex:102–103, 163–166`) -/

/-- Decidable classifier on `Fin 4` selecting all repeated triples together with the positive
`A_3`-orbits of `(0, 1, 2)`, `(1, 2, 3)`, `(0, 3, 2)`, and `(0, 1, 3)` (giving coboundary `+2` on
the 4-simplex `(0, 1, 2, 3)`). -/
def nonCircular3Bool (a b c : Fin 4) : Bool :=
  decide (a = b ∨ b = c ∨ a = c) ||
    ((a, b, c) == (0, 1, 2) || (a, b, c) == (1, 2, 0) || (a, b, c) == (2, 0, 1)) ||
    ((a, b, c) == (1, 2, 3) || (a, b, c) == (2, 3, 1) || (a, b, c) == (3, 1, 2)) ||
    ((a, b, c) == (0, 3, 2) || (a, b, c) == (3, 2, 0) || (a, b, c) == (2, 0, 3)) ||
    ((a, b, c) == (0, 1, 3) || (a, b, c) == (1, 3, 0) || (a, b, c) == (3, 0, 1))

/-- Explicit $3$-spherical order on `Fin 4` that is not induced by any circular order cocycle
(`main.tex:102–103`). -/
def nonCircularSpherical3 (x : Fin 3 → Fin 4) : Prop :=
  nonCircular3Bool (x 0) (x 1) (x 2) = true

private lemma nonCircular3Bool_even :
    ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ = 1 → ∀ a b c : Fin 4,
      nonCircular3Bool a b c = true →
      nonCircular3Bool (![a, b, c] (σ 0)) (![a, b, c] (σ 1)) (![a, b, c] (σ 2)) = true := by
  decide

private lemma nonCircular3Bool_swap :
    ∀ i j : Fin 3, i < j → ∀ a b c : Fin 4,
      (nonCircular3Bool a b c = true ∧
        nonCircular3Bool (![a, b, c] (Equiv.swap i j 0))
          (![a, b, c] (Equiv.swap i j 1)) (![a, b, c] (Equiv.swap i j 2)) = true) ↔
        (a = b ∨ b = c ∨ a = c) := by
  decide

private lemma nonCircular3Bool_update :
    ∀ a b c t : Fin 4, nonCircular3Bool a b c = true →
      nonCircular3Bool t b c = true ∨
      nonCircular3Bool a t c = true ∨
      nonCircular3Bool a b t = true := by
  decide

private lemma nonCircular3Bool_total :
    ∀ i j : Fin 3, i < j → ∀ a b c : Fin 4,
      nonCircular3Bool a b c = true ∨
      nonCircular3Bool (![a, b, c] (Equiv.swap i j 0))
        (![a, b, c] (Equiv.swap i j 1)) (![a, b, c] (Equiv.swap i j 2)) = true := by
  decide

/-- `nonCircularSpherical3` satisfies all four axioms `(nso1)`–`(nso4)` of a $3$-spherical order
on `Fin 4`. -/
theorem isSphericalOrder_nonCircularSpherical3 :
    IsSphericalOrder (by omega : 2 ≤ 3) nonCircularSpherical3 where
  perm_even σ hσ x hx := by
    have hvec : (![x 0, x 1, x 2] : Fin 3 → Fin 4) = x := by ext k; fin_cases k <;> rfl
    have h := nonCircular3Bool_even σ hσ (x 0) (x 1) (x 2) hx
    simpa only [nonCircularSpherical3, Function.comp_apply, hvec] using h
  swap_iff_not_injective {i j} hij x := by
    have hvec : (![x 0, x 1, x 2] : Fin 3 → Fin 4) = x := by ext k; fin_cases k <;> rfl
    have h := nonCircular3Bool_swap i j hij (x 0) (x 1) (x 2)
    simp only [hvec] at h
    change (nonCircular3Bool (x 0) (x 1) (x 2) = true ∧
      nonCircular3Bool (x (Equiv.swap i j 0)) (x (Equiv.swap i j 1))
        (x (Equiv.swap i j 2)) = true) ↔ ¬ Function.Injective x
    rw [h]
    constructor
    · rintro (h01 | h12 | h02) hinj
      · exact absurd (hinj h01) (by decide)
      · exact absurd (hinj h12) (by decide)
      · exact absurd (hinj h02) (by decide)
    · intro hninj
      by_contra hdist
      push Not at hdist
      rcases hdist with ⟨h01, h12, h02⟩
      apply hninj
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all
  exists_update x hx t := by
    rcases nonCircular3Bool_update (x 0) (x 1) (x 2) t hx with h0 | h1 | h2
    · refine ⟨0, ?_⟩
      simpa [nonCircularSpherical3] using h0
    · refine ⟨1, ?_⟩
      simpa [nonCircularSpherical3] using h1
    · refine ⟨2, ?_⟩
      simpa [nonCircularSpherical3] using h2
  mem_or_swap {i j} hij x := by
    have hvec : (![x 0, x 1, x 2] : Fin 3 → Fin 4) = x := by ext k; fin_cases k <;> rfl
    have h := nonCircular3Bool_total i j hij (x 0) (x 1) (x 2)
    simpa only [nonCircularSpherical3, Function.comp_apply, hvec] using h

/-- **Set-Level Counterexample (`main.tex:102–103`)**: `nonCircularSpherical3` is a genuine
$3$-spherical order on `Fin 4`, yet there does **not** exist any circular order cocycle `φ` on
`Fin 4` with `nonCircularSpherical3 = sphericalThreeOfCocycle φ`. -/
theorem not_exists_cocycle_nonCircularSpherical3 :
    ¬ ∃ φ : Fin 4 × Fin 4 × Fin 4 → ℤ,
      Order.Circular.IsCircularOrderCocycle φ ∧
      nonCircularSpherical3 = sphericalThreeOfCocycle φ := by
  rintro ⟨φ, hφ, heq⟩
  have hmem : ∀ a b c : Fin 4,
      nonCircular3Bool a b c = true → 0 ≤ φ (a, b, c) := fun a b c hb ↦ by
    have hx : nonCircularSpherical3 ![a, b, c] := hb
    rw [heq] at hx
    exact hx
  have hpos : ∀ a b c : Fin 4,
      a ≠ b → b ≠ c → a ≠ c → nonCircular3Bool a b c = true → φ (a, b, c) = 1 := by
    intro a b c hab hbc hac hb
    have hle := hmem a b c hb
    have hne0 : φ (a, b, c) ≠ 0 := fun h0 ↦ by
      have hd := (hφ.eq_zero_iff (a, b, c)).mp h0
      rw [Order.Circular.mem_tripleDiag_iff] at hd
      dsimp only at hd
      rcases hd with h1 | h2 | h3
      · exact hab h1
      · exact hbc h2
      · exact hac h3
    rcases hφ.val_cases (a, b, c) with hn | hz | hp
    · omega
    · exact absurd hz hne0
    · exact hp
  have h012 : φ (0, 1, 2) = 1 :=
    hpos 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have h123 : φ (1, 2, 3) = 1 :=
    hpos 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have h032 : φ (0, 3, 2) = 1 :=
    hpos 0 3 2 (by decide) (by decide) (by decide) (by decide)
  have h013 : φ (0, 1, 3) = 1 :=
    hpos 0 1 3 (by decide) (by decide) (by decide) (by decide)
  have h023 : φ (0, 2, 3) = -1 := by
    have hsw := hφ.swap_snd_thd 0 2 3
    omega
  have hcoc := hφ.cocycle 0 1 2 3
  omega

/-- On any commutative group `G`, circular orderability (`Order.Circular.IsCircularlyOrderable G`)
is equivalent to bi-circular orderability (`Order.Circular.IsBiCircularlyOrderable G`). -/
theorem isCircularlyOrderable_iff_isBiCircularlyOrderable_of_commGroup
    (G : Type*) [CommGroup G] :
    Order.Circular.IsCircularlyOrderable G ↔ Order.Circular.IsBiCircularlyOrderable G := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, Order.Circular.IsBiCircularlyOrderable.isCircularlyOrderable⟩
  let φ := Order.Circular.toHomCircularOrder f
  have hL : Order.Circular.IsLeftInvariantCircularOrder φ :=
    hf.isLeftInvariantCircularOrder_toHom
  refine ⟨φ, hL, hL.isCircularOrderCocycle, fun h g₀ g₁ g₂ ↦ ?_⟩
  rw [mul_comm g₀ h, mul_comm g₁ h, mul_comm g₂ h]
  exact (hL.map_mul_left h g₀ g₁ g₂).symm

/-- `ZMod 3 × ZMod 3` is $3$-spherically orderable (`3 ∈ addSphericalSpectrum (ZMod 3 × ZMod 3)`),
since it is a finite abelian group of odd order `9` with no involutions. -/
theorem mem_addSphericalSpectrum_three_zmod3_prod :
    3 ∈ addSphericalSpectrum (ZMod 3 × ZMod 3) := by
  rw [mem_addSphericalSpectrum_three_addCommGroup_iff]
  have hno2 : ∀ a : ZMod 3 × ZMod 3, 2 • a = 0 → a = 0 := by decide
  intro a _ ha _
  exact Or.inl (hno2 a ha)

private lemma eq_one_of_cube_eq_one_of_mulLeftMono {Γ : Type*} [Group Γ] [LinearOrder Γ]
    (hML : MulLeftMono Γ) {g : Γ} (hg : g ^ 3 = 1) : g = 1 := by
  have hp3 : g * (g * g) = 1 := by simpa [pow_three, mul_assoc] using hg
  rcases le_total 1 g with hge | hle
  · have h2 : g ≤ g * g := by simpa using hML.elim g hge
    have h3 : g * g ≤ g * (g * g) := hML.elim g h2
    rw [hp3] at h3
    exact le_antisymm (h2.trans h3) hge
  · have h2 : g * g ≤ g := by simpa using hML.elim g hle
    have h3 : g * (g * g) ≤ g * g := hML.elim g h2
    rw [hp3] at h3
    exact le_antisymm hle (h3.trans h2)

/-- **Group-Level Counterexample (`main.tex:163–166`, Bi-Circular Form)**:
`Multiplicative (ZMod 3 × ZMod 3)` is **not** bi-circularly orderable, even though
`3 ∈ sphericalSpectrum (Multiplicative (ZMod 3 × ZMod 3))`. -/
theorem not_isBiCircularlyOrderable_zmod3_prod :
    ¬ Order.Circular.IsBiCircularlyOrderable (Multiplicative (ZMod 3 × ZMod 3)) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨Γ, _, l, hML, _, ι₀, hι₀, _⟩ :=
    Order.Circular.exists_biOrdered_prod_unitAddCircle_embedding hφ
  let _ : LinearOrder Γ := l
  have _ : MulLeftMono Γ := hML
  have hcube : ∀ v : ZMod 3 × ZMod 3, 3 • v = 0 := by decide
  have hfst_one : ∀ v : ZMod 3 × ZMod 3, (ι₀ (Multiplicative.ofAdd v)).1 = 1 := fun v ↦ by
    have hv3 : (Multiplicative.ofAdd v) ^ 3 = 1 := by
      rw [← ofAdd_nsmul, hcube v, ofAdd_zero]
    have hpow : ι₀ (Multiplicative.ofAdd v) ^ 3 = 1 := by
      rw [← map_pow, hv3, map_one]
    exact eq_one_of_cube_eq_one_of_mulLeftMono hML (congrArg Prod.fst hpow)
  let α : ZMod 3 × ZMod 3 → UnitAddCircle :=
    fun v ↦ Multiplicative.toAdd (ι₀ (Multiplicative.ofAdd v)).2
  have hα_inj : Function.Injective α := fun u v huv ↦ by
    apply Multiplicative.ofAdd.injective
    apply hι₀
    exact Prod.ext ((hfst_one u).trans (hfst_one v).symm) (Multiplicative.toAdd.injective huv)
  have hα_three : ∀ v : ZMod 3 × ZMod 3, 3 • α v = 0 := fun v ↦ by
    dsimp only [α]
    have hv3 : (Multiplicative.ofAdd v) ^ 3 = 1 := by
      rw [← ofAdd_nsmul, hcube v, ofAdd_zero]
    have hpow : ι₀ (Multiplicative.ofAdd v) ^ 3 = 1 := by
      rw [← map_pow, hv3, map_one]
    have hsnd : (ι₀ (Multiplicative.ofAdd v)).2 ^ 3 = 1 := congrArg Prod.snd hpow
    simpa [← toAdd_pow] using congrArg Multiplicative.toAdd hsnd
  let pts : Fin 4 → ZMod 3 × ZMod 3 := ![(0, 0), (1, 0), (0, 1), (1, 1)]
  have hpts_inj : Function.Injective pts := by decide
  have hrep_spec : ∀ i : Fin 4,
      ∃ k : Fin 3, (AddCircle.equivIco (1 : ℝ) 0 (α (pts i)) : ℝ) = (k.val : ℝ) / 3 := by
    intro i
    set z := α (pts i)
    set y : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z : ℝ)
    have hy_mem : 0 ≤ y ∧ y < 0 + 1 := (AddCircle.equivIco (1 : ℝ) 0 z).2
    have hy_coe : (y : UnitAddCircle) = z := AddCircle.coe_equivIco
    have h3y : (((3 * y : ℝ) : UnitAddCircle)) = ((0 : ℝ) : UnitAddCircle) := by
      have h1 : (3 : ℕ) • (y : UnitAddCircle) = 0 := by rw [hy_coe]; exact hα_three (pts i)
      have h2 : (3 : ℕ) • (y : UnitAddCircle) = (((3 * y : ℝ) : UnitAddCircle)) := by
        have heq3 : 3 * y = y + y + y := by ring
        rw [heq3, AddCircle.coe_add, AddCircle.coe_add]
        abel
      rw [← h2, h1, AddCircle.coe_zero]
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (3 * y) 0).mp h3y
    have hk_eq : (k : ℝ) = 3 * y := by linarith
    have hk0 : (0 : ℤ) ≤ k := by
      have : (0 : ℝ) ≤ (k : ℝ) := by linarith [hy_mem.1]
      exact_mod_cast this
    have hk3 : k < (3 : ℤ) := by
      have : (k : ℝ) < (3 : ℝ) := by linarith [hy_mem.2]
      exact_mod_cast this
    refine ⟨⟨k.toNat, by omega⟩, ?_⟩
    have hknat : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
      have hk_nat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
      exact_mod_cast hk_nat
    rw [hknat, hk_eq]
    ring
  choose idx hidx using hrep_spec
  have hidx_inj : Function.Injective idx := fun i j hij ↦ by
    have hy_eq : (AddCircle.equivIco (1 : ℝ) 0 (α (pts i)) : ℝ) =
        (AddCircle.equivIco (1 : ℝ) 0 (α (pts j)) : ℝ) := by
      rw [hidx i, hidx j, hij]
    have hcoe_eq : (((AddCircle.equivIco (1 : ℝ) 0 (α (pts i)) : ℝ)) : UnitAddCircle) =
        (((AddCircle.equivIco (1 : ℝ) 0 (α (pts j)) : ℝ)) : UnitAddCircle) :=
      congrArg ((↑) : ℝ → UnitAddCircle) hy_eq
    rw [AddCircle.coe_equivIco, AddCircle.coe_equivIco] at hcoe_eq
    exact hpts_inj (hα_inj hcoe_eq)
  have hcard := Fintype.card_le_of_injective idx hidx_inj
  simp only [Fintype.card_fin] at hcard
  omega

/-- **Group-Level Counterexample (`main.tex:163–166`, Left-Circular Form)**:
`Multiplicative (ZMod 3 × ZMod 3)` is **not** circularly orderable either. -/
theorem not_isCircularlyOrderable_zmod3_prod :
    ¬ Order.Circular.IsCircularlyOrderable (Multiplicative (ZMod 3 × ZMod 3)) := by
  rw [isCircularlyOrderable_iff_isBiCircularlyOrderable_of_commGroup]
  exact not_isBiCircularlyOrderable_zmod3_prod

/-- **Existential Separation Theorem (`main.tex:163–166`)**:
there exists a finite abelian group `G` that is $3$-spherically orderable
(`3 ∈ sphericalSpectrum G`) yet neither circularly orderable nor bi-circularly orderable, refuting
the claim in `main.tex:164–166` that $3$-spherical orderability coincides with circular
orderability. -/
theorem exists_commGroup_mem_sphericalSpectrum_three_and_not_circularlyOrderable :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G),
      3 ∈ sphericalSpectrum G ∧
      ¬ Order.Circular.IsCircularlyOrderable G ∧
      ¬ Order.Circular.IsBiCircularlyOrderable G := by
  refine ⟨Multiplicative (ZMod 3 × ZMod 3), inferInstance, inferInstance, ?_,
    not_isCircularlyOrderable_zmod3_prod, not_isBiCircularlyOrderable_zmod3_prod⟩
  rw [← addSphericalSpectrum_eq]
  exact mem_addSphericalSpectrum_three_zmod3_prod

/-! ### Discrepancy 2: `Corollary \label{cor_circ_cr2}` (`main.tex:322–324`) -/

/-- **Counterexample to `Corollary \label{cor_circ_cr2}` (`main.tex:322–324`)**:
the Klein four-group `ZMod 2 × ZMod 2` is abelian yet
`3 ∉ addSphericalSpectrum (ZMod 2 × ZMod 2)`. -/
theorem not_mem_addSphericalSpectrum_three_zmod2_prod :
    3 ∉ addSphericalSpectrum (ZMod 2 × ZMod 2) := by
  rw [mem_addSphericalSpectrum_three_addCommGroup_iff]
  intro hall
  have h := hall (1, 0) (0, 1) (by decide) (by decide)
  revert h
  decide

/-- Refutation of the literal universal statement of `Corollary \label{cor_circ_cr2}`
(`main.tex:322–324`). -/
theorem not_forall_commGroup_mem_sphericalSpectrum_three :
    ¬ (∀ (G : Type) [CommGroup G], 3 ∈ sphericalSpectrum G) := by
  intro hall
  have h := hall (Multiplicative (ZMod 2 × ZMod 2))
  rw [← addSphericalSpectrum_eq] at h
  exact not_mem_addSphericalSpectrum_three_zmod2_prod h

private def kleinEquivFin4 : ZMod 2 × ZMod 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by
    have h1 := p.1.val_lt
    have h2 := p.2.val_lt
    omega⟩
  invFun i := ((i.val / 2 : ℕ), (i.val % 2 : ℕ))
  left_inv := by decide
  right_inv := by decide

private def kleinTransPerm (y : ZMod 2 × ZMod 2) : Equiv.Perm (Fin 4) where
  toFun i := kleinEquivFin4 (kleinEquivFin4.symm i + y)
  invFun i := kleinEquivFin4 (kleinEquivFin4.symm i - y)
  left_inv i := by simp
  right_inv i := by simp

private lemma sign_kleinTransPerm_eq_one :
    ∀ y : ZMod 2 × ZMod 2, Equiv.Perm.sign (kleinTransPerm y) = 1 := by
  decide

/-- The Klein four-group `ZMod 2 × ZMod 2` is $4$-spherically orderable (`4 ∈ Sp_so`), because
every translation on `ZMod 2 × ZMod 2` acts as an element of the Klein subgroup $V_4 \le A_4$ of
even permutations. -/
theorem mem_addSphericalSpectrum_four_zmod2_prod :
    4 ∈ addSphericalSpectrum (ZMod 2 × ZMod 2) := by
  let K : (Fin 4 → ZMod 2 × ZMod 2) → Prop :=
    fun x ↦ linearSphericalOrder 4 (Fin 4) (kleinEquivFin4 ∘ x)
  have hK_so : IsSphericalOrder (by omega : 2 ≤ 4) K :=
    (isSphericalOrder_linearSphericalOrder (by omega : 2 ≤ 4) (Fin 4)).comp_injective
      kleinEquivFin4.injective
  have hright : ∀ (x : Fin 4 → ZMod 2 × ZMod 2) (y : ZMod 2 × ZMod 2),
      K x → K (fun i ↦ x i + y) := by
    intro x y hx
    by_cases hinj : Function.Injective x
    · let f : Fin 4 → Fin 4 := kleinEquivFin4 ∘ x
      have hf_inj : Function.Injective f := kleinEquivFin4.injective.comp hinj
      let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hτ_coe : ∀ i : Fin 4, τ i = kleinEquivFin4 (x i) := fun _ ↦ rfl
      let σ : Equiv.Perm (Fin 4) := τ⁻¹ * kleinTransPerm y * τ
      have hσ_sign : Equiv.Perm.sign σ = 1 := by
        simp [σ, sign_kleinTransPerm_eq_one y]
      have hcomp : kleinEquivFin4 ∘ (fun i ↦ x i + y) = (kleinEquivFin4 ∘ x) ∘ σ := by
        funext i
        simp only [Function.comp_apply, σ, Equiv.Perm.coe_mul]
        have h1 : τ (τ⁻¹ (kleinTransPerm y (τ i))) = kleinTransPerm y (τ i) :=
          τ.apply_symm_apply _
        change kleinEquivFin4 (x i + y) = kleinEquivFin4 (x (τ⁻¹ (kleinTransPerm y (τ i))))
        rw [← hτ_coe, h1]
        simp [kleinTransPerm, hτ_coe]
      change linearSphericalOrder 4 (Fin 4) (kleinEquivFin4 ∘ (fun i ↦ x i + y))
      rw [hcomp]
      exact (isSphericalOrder_linearSphericalOrder (by omega : 2 ≤ 4) (Fin 4)).perm_even
        σ hσ_sign (kleinEquivFin4 ∘ x) hx
    · refine hK_so.not_injective_mem fun hinj' ↦ hinj fun i j hij ↦ hinj' ?_
      dsimp only
      rw [hij]
  exact ⟨by omega, K,
    { isSphericalOrder := hK_so
      add_right := hright
      add_left := fun x y hx ↦ by
        have heq : (fun i ↦ y + x i) = fun i ↦ x i + y :=
          funext fun i ↦ add_comm y (x i)
        rw [heq]
        exact hright x y hx }⟩

/-- Exact closed-form spherical spectrum of the Klein four-group:
`addSphericalSpectrum (ZMod 2 × ZMod 2) = {n : ℕ | 4 ≤ n}`. -/
theorem addSphericalSpectrum_zmod2_prod :
    addSphericalSpectrum (ZMod 2 × ZMod 2) = {n : ℕ | 4 ≤ n} := by
  ext n
  change n ∈ addSphericalSpectrum (ZMod 2 × ZMod 2) ↔ 4 ≤ n
  constructor
  · intro hn
    have hn2 : 2 ≤ n := two_le_of_mem_addSphericalSpectrum hn
    by_contra hlt4
    have h23 : n = 2 ∨ n = 3 := by omega
    rcases h23 with rfl | rfl
    · rw [addSphericalSpectrum_eq,
        mem_sphericalSpectrum_two_iff_card_eq_one_of_finite] at hn
      have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
        rw [Nat.card_eq_fintype_card]
        decide
      omega
    · exact not_mem_addSphericalSpectrum_three_zmod2_prod hn
  · intro hn4
    rcases eq_or_lt_of_le hn4 with rfl | hgt4
    · exact mem_addSphericalSpectrum_four_zmod2_prod
    · rw [addSphericalSpectrum_eq]
      apply sphericalSpectrum_superset_gt_card
      change Nat.card (Multiplicative (ZMod 2 × ZMod 2)) < n
      have hcard : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
        rw [Nat.card_eq_fintype_card]
        decide
      omega

/-! ### Discrepancy 3: `Proposition pr_so1` & `Theorem th_Z_m` (`main.tex:455–489`) -/

/-- **Exact Proof-Gap Theorem for `Proposition \label{pr_so1}` (`main.tex:459–479`)**:
for **every** `m ≥ 2` and **every** even `n` with `2 ≤ n ≤ m`, Sudoplatov's `<`-coordinated
`linearSphericalOrder n (ZMod m)` (with respect to `0 < 1 < ... < m - 1`) is **not** bi-invariant
on `ZMod m`, because `+ 1` sends `(m - n, ..., m - 1)` to `(m - n + 1, ..., m - 1, 0)`, which is
an odd cyclic shift (`finRotate n`) of `(0, m - n + 1, ..., m - 1)`. -/
theorem not_isAddBiInvariantSphericalOrder_linearSphericalOrder_zmod_of_even
    {m n : ℕ} [NeZero m] (hn2 : 2 ≤ n) (hnm : n ≤ m) (heven : Even n) :
    ¬ @IsAddBiInvariantSphericalOrder (ZMod m) _ n hn2
        (@linearSphericalOrder n (ZMod m) (zmodValLinearOrder m)) := by
  let _ : LinearOrder (ZMod m) := zmodValLinearOrder m
  have hlt_iff : ∀ u v : ZMod m, u < v ↔ u.val < v.val := fun _ _ ↦ Iff.rfl
  intro hbi
  let x : Fin n → ZMod m := fun i ↦ ((m - n + i.val : ℕ) : ZMod m)
  have hx_val : ∀ i : Fin n, (x i).val = m - n + i.val := fun i ↦ by
    dsimp only [x]
    exact ZMod.val_natCast_of_lt (by have := i.isLt; omega)
  have hx_mono : StrictMono x := fun i j hij ↦ by
    rw [hlt_iff, hx_val, hx_val]
    have : i.val < j.val := hij
    omega
  have hx_mem : linearSphericalOrder n (ZMod m) x :=
    Or.inr ⟨1, map_one _, hx_mono⟩
  let z : Fin n → ZMod m := fun j ↦
    if j.val = 0 then 0 else ((m - n + j.val : ℕ) : ZMod m)
  have hz_val : ∀ j : Fin n,
      (z j).val = if j.val = 0 then 0 else m - n + j.val := fun j ↦ by
    dsimp only [z]
    split_ifs with hj0
    · exact ZMod.val_zero
    · exact ZMod.val_natCast_of_lt (by have := j.isLt; omega)
  have hz_mono : StrictMono z := fun i j hij ↦ by
    rw [hlt_iff, hz_val, hz_val]
    have hij_val : i.val < j.val := hij
    split_ifs with hi0 hj0
    · omega
    · omega
    · omega
    · omega
  have hz_inj : Function.Injective z := hz_mono.injective
  have hz_mem : linearSphericalOrder n (ZMod m) z :=
    Or.inr ⟨1, map_one _, hz_mono⟩
  have hshift_eq : (fun i : Fin n ↦ x i + 1) = z ∘ finRotate n := by
    ext i
    apply ZMod.val_injective m
    simp only [Function.comp_apply]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    by_cases hilast : i = Fin.last k
    · subst hilast
      rw [finRotate_last]
      have h1 : x (Fin.last k) + 1 = 0 := by
        dsimp only [x]
        rw [Fin.val_last]
        have hm_eq : (((m - (k + 1) + k + 1 : ℕ) : ZMod m)) = 0 := by
          rw [show m - (k + 1) + k + 1 = m by omega, ZMod.natCast_self]
        rw [← hm_eq]
        push_cast
        ring
      have h2 : z 0 = 0 := by simp [z]
      rw [h1, h2]
    · have hi_lt : i.val < k := by
        have hne : i.val ≠ k := fun h ↦ hilast (Fin.ext h)
        have := i.isLt
        omega
      have hrot_val : (finRotate (k + 1) i).val = i.val + 1 :=
        coe_finRotate_of_ne_last hilast
      have h1_eq : x i + 1 = ((m - (k + 1) + (i.val + 1) : ℕ) : ZMod m) := by
        dsimp only [x]
        push_cast
        ring
      have h1 : (x i + 1).val = m - (k + 1) + (i.val + 1) := by
        rw [h1_eq]
        exact ZMod.val_natCast_of_lt (by omega)
      have h2 : (z (finRotate (k + 1) i)).val = m - (k + 1) + (i.val + 1) := by
        rw [hz_val, hrot_val]
        simp
      rw [h1, h2]
  have hy_mem : linearSphericalOrder n (ZMod m) (fun i ↦ x i + 1) :=
    hbi.add_right x 1 hx_mem
  rw [hshift_eq] at hy_mem
  have hodd : Odd n :=
    ((hbi.isSphericalOrder.finRotate_iff_odd hz_inj).mp hy_mem).mp hz_mem
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- **Hyperplane Counterexample (`n = 4, m = 5`) to `Proposition \label{pr_so1}` and
`Theorem \label{th_Z_m}` (`main.tex:455–458, 485–489`)**: `2 < 4 < 5` and `¬ (4 ∣ 5)`, yet
`4 ∉ addSphericalSpectrum (ZMod 5)`. -/
theorem not_mem_addSphericalSpectrum_four_zmod5_counterexample :
    (2 < 4 ∧ 4 < 5 ∧ ¬ (4 ∣ 5)) ∧ 4 ∉ addSphericalSpectrum (ZMod 5) :=
  ⟨by omega, not_mem_addSphericalSpectrum_pred_zmod_of_odd (d := 5) (by omega) ⟨2, by omega⟩⟩

/-- **Coset-Parity Counterexample (`n = 6, m = 8`) to `Proposition \label{pr_so1}` and
`Theorem \label{th_Z_m}` (`main.tex:455–458, 485–489`)**: `2 < 6 < 8` and `¬ (6 ∣ 8)`, yet
`6 ∉ addSphericalSpectrum (ZMod 8)`. -/
theorem not_mem_addSphericalSpectrum_six_zmod8_counterexample :
    (2 < 6 ∧ 6 < 8 ∧ ¬ (6 ∣ 8)) ∧ 6 ∉ addSphericalSpectrum (ZMod 8) :=
  ⟨by omega, not_mem_addSphericalSpectrum_zmod_of_odd_mul_even_dvd
    (k := 2) (q := 3) (m := 8) (by omega) ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨4, by omega⟩ (by omega)⟩

/-- Refutation of the literal universal statement of `Proposition \label{pr_so1}`
(`main.tex:455–458`). -/
theorem not_forall_pr_so1_literal :
    ¬ (∀ m n : ℕ, 1 ≤ m → 2 < n → n < m → ¬ (n ∣ m) → n ∈ addSphericalSpectrum (ZMod m)) := by
  intro hall
  exact not_mem_addSphericalSpectrum_four_zmod5_counterexample.2
    (hall 5 4 (by omega) (by omega) (by omega) (by omega))

/-! ### Discrepancy 4: `Remark \label{rem_sp_perm}` (`main.tex:251–253`, $|G| = n$ and $S = A_n$) -/

private lemma mem_derivativeEvenPermSubgroup_iff {X : Type*} {n : ℕ} {hn : 2 ≤ n}
    {K : (Fin n → X) → Prop} (hK : IsSphericalOrder hn K)
    (f : Equiv.Perm (StrictSphericalCarrier K)) :
    f ∈ derivativeEvenPermSubgroup hK ↔
      ∃ (σ : Equiv.Perm (Fin n)) (hσ : Equiv.Perm.sign σ = 1),
        f = derivativeEvenPerm hK σ hσ := by
  refine ⟨fun hf ↦ ?_, fun ⟨σ, hσ, hf⟩ ↦ hf ▸ Subgroup.subset_closure ⟨σ, hσ, rfl⟩⟩
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hf
  · rintro g ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, rfl⟩
  · exact ⟨1, map_one _, by ext x i; rfl⟩
  · rintro g₁ g₂ _ _ ⟨σ₁, hσ₁, rfl⟩ ⟨σ₂, hσ₂, rfl⟩
    exact ⟨σ₂ * σ₁, by simp [hσ₁, hσ₂], by ext x i; rfl⟩
  · rintro g _ ⟨σ, hσ, rfl⟩
    exact ⟨σ⁻¹, by simp [hσ], by ext x i; rfl⟩

/-- **Universal `n ≥ 4` Refutation of `Remark \label{rem_sp_perm}` (`main.tex:251–253`)**:
for **every** finite group `G` of order `Nat.card G = n` with `4 ≤ n` and **every** bi-invariant
$n$-spherical order `K` on `G`,
`derivativeSubgroup hK ≠ derivativeEvenPermSubgroup hK.isSphericalOrder`
(because `r_b` for `b ≠ 1` centralizes `A_n`, whereas `Z(A_n) = {1}` for `n ≥ 4`). -/
theorem derivativeSubgroup_ne_evenPermSubgroup_of_card_eq_of_four_le
    {G : Type*} [Group G] [Finite G] {n : ℕ} {hn : 2 ≤ n} (hn4 : 4 ≤ n)
    (hcard : Nat.card G = n) {K : (Fin n → G) → Prop}
    (hK : IsBiInvariantSphericalOrder hn K) :
    derivativeSubgroup hK ≠ derivativeEvenPermSubgroup hK.isSphericalOrder := by
  let _ : Fintype G := Fintype.ofFinite G
  have hfcard : Fintype.card G = n := by rwa [← Nat.card_eq_fintype_card]
  let eqG : Fin n ≃ G := (Fintype.equivFinOfCardEq hfcard).symm
  obtain ⟨x₀⟩ := nonempty_strictSphericalCarrier_of_embedding hK.isSphericalOrder eqG.toEmbedding
  have hb_ex : ∃ b : G, b ≠ 1 := by
    by_cases h0 : eqG ⟨0, by omega⟩ = 1
    · refine ⟨eqG ⟨1, by omega⟩, fun h1 ↦ ?_⟩
      have heq01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
        eqG.injective (h0.trans h1.symm)
      have hval01 : (0 : ℕ) = 1 := congrArg Fin.val heq01
      omega
    · exact ⟨eqG ⟨0, by omega⟩, h0⟩
  obtain ⟨b, hb_ne⟩ := hb_ex
  intro hsub_eq
  have hrb_mem : derivativeRightAct hK b ∈ derivativeEvenPermSubgroup hK.isSphericalOrder := by
    rw [← hsub_eq]
    exact Subgroup.subset_closure (Or.inr ⟨b, Or.inr rfl⟩)
  obtain ⟨σ, hσ, hrb_eq⟩ := (mem_derivativeEvenPermSubgroup_iff hK.isSphericalOrder _).mp hrb_mem
  have hσ_ne1 : σ ≠ 1 := by
    rintro rfl
    have heval := congrArg (fun f : Equiv.Perm (StrictSphericalCarrier K) ↦
      (f x₀).1 ⟨0, by omega⟩) hrb_eq
    simp only [derivativeRightAct_apply_coe, derivativeEvenPerm_apply_coe,
      Equiv.Perm.coe_one, id_eq] at heval
    exact hb_ne (mul_left_cancel (heval.trans (mul_one _).symm))
  have hex_move : ∃ i : Fin n, σ i ≠ i := by
    by_contra hall
    push Not at hall
    exact hσ_ne1 (Equiv.ext hall)
  obtain ⟨i, hi_move⟩ := hex_move
  set j : Fin n := σ i
  have hji : j ≠ i := hi_move
  let rem : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hrem_card : 1 < rem.card := by
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
    omega
  obtain ⟨k, l, hk, hl, hkl⟩ := Finset.one_lt_card_iff.mp hrem_card
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
  have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
  let τ : Equiv.Perm (Fin n) := Equiv.swap i k * Equiv.swap k l
  have hτ_sign : Equiv.Perm.sign τ = 1 := by
    simp [τ, Equiv.Perm.sign_swap hki.symm, Equiv.Perm.sign_swap hkl]
  have hcomm := (derivativeEvenPerm_comm_derivativeAct hK τ hτ_sign b).2
  rw [hrb_eq] at hcomm
  have heval := congrArg (fun f : Equiv.Perm (StrictSphericalCarrier K) ↦ (f x₀).1 i) hcomm
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, derivativeEvenPerm_apply_coe] at heval
  have hcoord_eq : σ (τ i) = τ (σ i) := x₀.2.2 heval
  have hτ_i : τ i = k := by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hki.symm hli.symm]
  have hτ_j : τ j = j := by
    change Equiv.swap i k (Equiv.swap k l j) = j
    rw [Equiv.swap_apply_of_ne_of_ne hkj.symm hlj.symm,
      Equiv.swap_apply_of_ne_of_ne hji hkj.symm]
  have hτ_σi : τ (σ i) = j := hτ_j
  rw [hτ_i, hτ_σi] at hcoord_eq
  exact hki (σ.injective hcoord_eq)

/-- Concrete `n = 5` witness on `Multiplicative (ZMod 5)` refuting "$|G| = n \implies S = A_n$"
(`main.tex:251–253`). -/
theorem exists_card_five_derivativeSubgroup_ne_evenPermSubgroup :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (K : (Fin 5 → G) → Prop)
      (hK : IsBiInvariantSphericalOrder (by omega : 2 ≤ 5) K),
      Nat.card G = 5 ∧
      derivativeSubgroup hK ≠ derivativeEvenPermSubgroup hK.isSphericalOrder := by
  have h5 : 5 ∈ sphericalSpectrum (Multiplicative (ZMod 5)) := by
    rw [← addSphericalSpectrum_eq]
    exact mem_addSphericalSpectrum_zmod_of_odd (by omega) (by omega) ⟨2, by omega⟩
  obtain ⟨_, K, hK⟩ := h5
  have hcard : Nat.card (Multiplicative (ZMod 5)) = 5 := by
    rw [Nat.card_eq_fintype_card]
    decide
  exact ⟨Multiplicative (ZMod 5), inferInstance, inferInstance, K, hK, hcard,
    derivativeSubgroup_ne_evenPermSubgroup_of_card_eq_of_four_le (by omega) hcard hK⟩

/-- **Sharp Repaired `n = 3` Theorem for `Remark \label{rem_sp_perm}` (`main.tex:251–253`)**:
when `G` is a finite group of order `Nat.card G = 3` and `K` is any bi-invariant $3$-spherical
order on `G`, `derivativeSubgroup hK = derivativeEvenPermSubgroup hK.isSphericalOrder` (because
`A_3` acts simply transitively on `StrictSphericalCarrier K` and is abelian). -/
theorem derivativeSubgroup_eq_evenPermSubgroup_of_card_eq_three
    {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 3)
    {K : (Fin 3 → G) → Prop} (hK : IsBiInvariantSphericalOrder (by omega : 2 ≤ 3) K) :
    derivativeSubgroup hK = derivativeEvenPermSubgroup hK.isSphericalOrder := by
  let _ : Fintype G := Fintype.ofFinite G
  have hfcard : Fintype.card G = 3 := by rwa [← Nat.card_eq_fintype_card]
  let eqG : Fin 3 ≃ G := (Fintype.equivFinOfCardEq hfcard).symm
  obtain ⟨x₀⟩ := nonempty_strictSphericalCarrier_of_embedding hK.isSphericalOrder eqG.toEmbedding
  have hx₀_bij : Function.Bijective x₀.1 :=
    (Fintype.bijective_iff_injective_and_card x₀.1).mpr
      ⟨x₀.2.2, by rw [Fintype.card_fin, hfcard]⟩
  let ex₀ : Fin 3 ≃ G := Equiv.ofBijective x₀.1 hx₀_bij
  have hall_orbit : ∀ x : StrictSphericalCarrier K,
      ∃ (σ : Equiv.Perm (Fin 3)) (hσ : Equiv.Perm.sign σ = 1),
        x = derivativeEvenPerm hK.isSphericalOrder σ hσ x₀ := by
    intro x
    have hx_bij : Function.Bijective x.1 :=
      (Fintype.bijective_iff_injective_and_card x.1).mpr
        ⟨x.2.2, by rw [Fintype.card_fin, hfcard]⟩
    let ex : Fin 3 ≃ G := Equiv.ofBijective x.1 hx_bij
    let σ : Equiv.Perm (Fin 3) := ex.trans ex₀.symm
    have hx_comp : x.1 = x₀.1 ∘ σ := by
      ext i
      simp only [Function.comp_apply, σ, Equiv.trans_apply]
      change ex i = ex₀ (ex₀.symm (ex i))
      exact (ex₀.apply_symm_apply (ex i)).symm
    have hKxσ : K (x₀.1 ∘ σ) := hx_comp ▸ x.2.1
    have hσ_sign : Equiv.Perm.sign σ = 1 :=
      ((hK.isSphericalOrder.perm_iff_sign_eq_one x₀.2.2 σ).mp hKxσ).mp x₀.2.1
    refine ⟨σ, hσ_sign, ?_⟩
    ext i
    exact congrFun hx_comp i
  have heven3_comm : ∀ τ σ : Equiv.Perm (Fin 3),
      Equiv.Perm.sign τ = 1 → Equiv.Perm.sign σ = 1 →
      ∀ i : Fin 3, τ (σ i) = σ (τ i) := by decide
  refine le_antisymm ?_ (Subgroup.closure_mono Set.subset_union_left)
  change Subgroup.closure _ ≤ _
  rw [Subgroup.closure_le]
  rintro f (hf_even | ⟨b, rfl | rfl⟩)
  · exact Subgroup.subset_closure hf_even
  · obtain ⟨τ, hτ, hbx₀⟩ := hall_orbit (derivativeLeftAct hK b x₀)
    refine Subgroup.subset_closure ⟨τ, hτ, ?_⟩
    ext x i
    obtain ⟨σ, hσ, rfl⟩ := hall_orbit x
    have hcomm := (derivativeEvenPerm_comm_derivativeAct hK σ hσ b).1
    have heval := congrArg (fun g : Equiv.Perm (StrictSphericalCarrier K) ↦ (g x₀).1 i) hcomm.symm
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, derivativeEvenPerm_apply_coe] at heval
    rw [heval, hbx₀, derivativeEvenPerm_apply_coe, derivativeEvenPerm_apply_coe,
      heven3_comm τ σ hτ hσ i]
    rfl
  · obtain ⟨τ, hτ, hbx₀⟩ := hall_orbit (derivativeRightAct hK b x₀)
    refine Subgroup.subset_closure ⟨τ, hτ, ?_⟩
    ext x i
    obtain ⟨σ, hσ, rfl⟩ := hall_orbit x
    have hcomm := (derivativeEvenPerm_comm_derivativeAct hK σ hσ b).2
    have heval := congrArg (fun g : Equiv.Perm (StrictSphericalCarrier K) ↦ (g x₀).1 i) hcomm.symm
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, derivativeEvenPerm_apply_coe] at heval
    rw [heval, hbx₀, derivativeEvenPerm_apply_coe, derivativeEvenPerm_apply_coe,
      heven3_comm τ σ hτ hσ i]
    rfl

/-! ### Concrete Joint-Hypothesis Non-Vacuity Witnesses -/

/-- **Concrete Non-Cyclic Infinite Torsion-Free Abelian Witness (`ℤ × ℚ`)**:
`ℤ × ℚ` satisfies `IsAddTorsionFree (ℤ × ℚ)` and `IsAddTotallySphericallyOrderable (ℤ × ℚ)` with
`addSphericalSpectrum (ℤ × ℚ) = {n : ℕ | 2 ≤ n}` (`Theorem \label{th_tf_tot}`). -/
theorem witness_int_prod_rat_totally_spherically_orderable :
    IsAddTorsionFree (ℤ × ℚ) ∧
    IsAddTotallySphericallyOrderable (ℤ × ℚ) ∧
    addSphericalSpectrum (ℤ × ℚ) = {n : ℕ | 2 ≤ n} := by
  have htf : IsAddTorsionFree (ℤ × ℚ) :=
    ⟨fun {n} hn a b _ hpow ↦ by
      have h1 : n • a.1 = n • b.1 := congrArg Prod.fst hpow
      have h2 : n • a.2 = n • b.2 := congrArg Prod.snd hpow
      simp only [nsmul_eq_mul] at h1 h2
      have hn_z : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hn_q : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      exact Prod.ext (mul_left_cancel₀ hn_z h1) (mul_left_cancel₀ hn_q h2)⟩
  have _ : IsAddTorsionFree (ℤ × ℚ) := htf
  have htot : IsAddTotallySphericallyOrderable (ℤ × ℚ) :=
    isAddTotallySphericallyOrderable_of_addCommGroup_isAddTorsionFree (ℤ × ℚ)
  exact ⟨htf, htot, htot⟩

/-- **Concrete Odd Non-Prime-Power Abelian Witness (`ZMod 3 × ZMod 5`)**:
`ZMod 3 × ZMod 5` is a finite abelian group with `2 ∉ addSphericalSpectrum (ZMod 3 × ZMod 5)`,
`3 ∈ addSphericalSpectrum (ZMod 3 × ZMod 5)`, and `IsAlmostTotallySphericallyOrderable`. -/
theorem witness_zmod3_prod_zmod5_odd_abelian :
    ¬ Group.IsBiOrderable (Multiplicative (ZMod 3 × ZMod 5)) ∧
    2 ∉ addSphericalSpectrum (ZMod 3 × ZMod 5) ∧
    3 ∈ addSphericalSpectrum (ZMod 3 × ZMod 5) ∧
    IsAlmostTotallySphericallyOrderable (Multiplicative (ZMod 3 × ZMod 5)) := by
  have hn2 : 2 ∉ addSphericalSpectrum (ZMod 3 × ZMod 5) := by
    rw [addSphericalSpectrum_eq, mem_sphericalSpectrum_two_iff_card_eq_one_of_finite]
    have hcard : Nat.card (Multiplicative (ZMod 3 × ZMod 5)) = 15 := by
      rw [Nat.card_eq_fintype_card]
      decide
    omega
  have hnbo : ¬ Group.IsBiOrderable (Multiplicative (ZMod 3 × ZMod 5)) := by
    rw [← mem_sphericalSpectrum_two_iff_isBiOrderable, ← addSphericalSpectrum_eq]
    exact hn2
  have h3 : 3 ∈ addSphericalSpectrum (ZMod 3 × ZMod 5) := by
    rw [mem_addSphericalSpectrum_three_addCommGroup_iff]
    have hno2 : ∀ a : ZMod 3 × ZMod 5, 2 • a = 0 → a = 0 := by decide
    intro a _ ha _
    exact Or.inl (hno2 a ha)
  exact ⟨hnbo, hn2, h3,
    isAlmostTotallySphericallyOrderable_of_finite (Multiplicative (ZMod 3 × ZMod 5))⟩

/-- **Unified Spherical Spectrum Taxonomy Witness**:
simultaneously exhibits concrete non-trivial groups realizing all major spherical orderability
classes studied in `arXiv:2407.13600`:
1. Infinite non-cyclic totally $s$-orderable abelian group (`Multiplicative (ℤ × ℚ)`).
2. Finite abelian group with `3 ∈ Sp_so` and `2 ∉ Sp_so`, almost totally $s$-orderable, yet not
   circularly orderable (`Multiplicative (ZMod 3 × ZMod 3)`).
3. Finite abelian group with `3 ∉ Sp_so` and `Sp_so = {n | 4 ≤ n}`
   (`Multiplicative (ZMod 2 × ZMod 2)`).
4. Cyclic group with non-`<`-coordinated even arity `4 ∈ Sp_so` and `6 ∉ Sp_so` (`ZMod 6`).
5. Torsion-free non-abelian group with `Sp_so = ∅` (`TorsionFreeEmptySpectrumGroup`). -/
theorem witness_spectrum_taxonomy_complete :
    (IsTotallySphericallyOrderable (Multiplicative (ℤ × ℚ)) ∧
      IsMulTorsionFree (Multiplicative (ℤ × ℚ))) ∧
    (IsAlmostTotallySphericallyOrderable (Multiplicative (ZMod 3 × ZMod 3)) ∧
      2 ∉ sphericalSpectrum (Multiplicative (ZMod 3 × ZMod 3)) ∧
      3 ∈ sphericalSpectrum (Multiplicative (ZMod 3 × ZMod 3)) ∧
      ¬ Order.Circular.IsCircularlyOrderable (Multiplicative (ZMod 3 × ZMod 3))) ∧
    (sphericalSpectrum (Multiplicative (ZMod 2 × ZMod 2)) = {n : ℕ | 4 ≤ n} ∧
      3 ∉ sphericalSpectrum (Multiplicative (ZMod 2 × ZMod 2))) ∧
    (4 ∈ addSphericalSpectrum (ZMod 6) ∧ 6 ∉ addSphericalSpectrum (ZMod 6)) ∧
    (IsMulTorsionFree TorsionFreeEmptySpectrumGroup ∧
      ¬ (∀ x y : TorsionFreeEmptySpectrumGroup, x * y = y * x) ∧
      IsNotSphericallyOrderable TorsionFreeEmptySpectrumGroup) := by
  obtain ⟨_, htot_zq, hsp_zq⟩ := witness_int_prod_rat_totally_spherically_orderable
  have htot_mul : IsTotallySphericallyOrderable (Multiplicative (ℤ × ℚ)) := by
    rwa [isTotallySphericallyOrderable_iff, ← addSphericalSpectrum_eq]
  have h2_zq : 2 ∈ sphericalSpectrum (Multiplicative (ℤ × ℚ)) := by
    rw [← addSphericalSpectrum_eq, hsp_zq]
    exact (by omega : 2 ≤ 2)
  refine ⟨⟨htot_mul, isMulTorsionFree_of_mem_sphericalSpectrum_two h2_zq⟩,
    ⟨isAlmostTotallySphericallyOrderable_of_finite (Multiplicative (ZMod 3 × ZMod 3)), ?_, ?_,
      not_isCircularlyOrderable_zmod3_prod⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨isMulTorsionFree_torsionFreeEmptySpectrumGroup,
      not_comm_torsionFreeEmptySpectrumGroup,
      isNotSphericallyOrderable_torsionFreeEmptySpectrumGroup⟩⟩
  · rw [mem_sphericalSpectrum_two_iff_card_eq_one_of_finite]
    have hcard : Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 := by
      rw [Nat.card_eq_fintype_card]
      decide
    omega
  · rw [← addSphericalSpectrum_eq]
    exact mem_addSphericalSpectrum_three_zmod3_prod
  · rw [← addSphericalSpectrum_eq]
    exact addSphericalSpectrum_zmod2_prod
  · rw [← addSphericalSpectrum_eq]
    exact not_mem_addSphericalSpectrum_three_zmod2_prod
  · rw [addSphericalSpectrum_zmod6]
    exact ⟨by omega, by omega⟩
  · rw [addSphericalSpectrum_zmod6]
    intro h6
    exact h6.2 rfl

end Papers.arxiv_2407_13600
