module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Emir Molina, "Generalized
   nonautonomous dynamics through groupoid morphisms", arXiv:2406.16887,
   https://arxiv.org/abs/2406.16887. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2406_16887.CyclicDihedralExamples
public import Papers.arxiv_2406_16887.SkewProduct

/-!
# Formalization Notes Counterexamples and Repaired Theorems

This module formalizes compiling Lean counterexamples on canonical carriers and repaired
statements for the genuine compiled-source discrepancies in Néstor Jara and Emir Molina,
*Generalized nonautonomous dynamics through groupoid morphisms* (`arXiv:2406.16887`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_16887.dihedralThreeSmul`,
  `Papers.arxiv_2406_16887.dihedralThreeActionKernel`,
  `Papers.arxiv_2406_16887.dihedralThree_kernel_quotient_card_ne`,
  `Papers.arxiv_2406_16887.dihedralThreeSkewProductSystem`,
  `Papers.arxiv_2406_16887.dihedralThree_skewProduct_hull_card_ne`:
  `DihedralGroup 3` (`D_6`) transitive-action and skew-product counterexamples showing that a
  transitive hull `Y` of cardinality `3` is equivariant with the point-stabilizer coset space
  `G ⧸ Stab_G(ψ₀)` rather than the action-kernel quotient group `G ⧸ stab(σ)` of cardinality `6`
  (Section 3, Theorem 3.7 proof, line 318).
- `Papers.arxiv_2406_16887.dijkstraCounterexampleCotranslation`,
  `Papers.arxiv_2406_16887.isCotranslation_dijkstraCounterexample`,
  `Papers.arxiv_2406_16887.continuous_dijkstraCounterexample`,
  `Papers.arxiv_2406_16887.not_exists_skewProduct_for_dijkstraCounterexample`:
  locally compact Hausdorff space `X = Homeomorph.dijkstraSet` and discrete locally compact
  Hausdorff group `G = Multiplicative ℤ` admitting a continuous cotranslation `Z` into Arens's
  bilateral compact-open topology for which no skew-product system `(S, ψ₀)` can realize `Z`
  (demonstrating the necessity of Arens's compact-open coincidence hypothesis in Theorem 3.7 /
  `\label{325}`, lines 309–338).
- `Papers.arxiv_2406_16887.ex315ShiftedCotranslation`,
  `Papers.arxiv_2406_16887.ex315Shifted_skewProduct_eq_and_ne`:
  concrete non-uniqueness on `(ℝ, Multiplicative (ZMod 3))` showing that distinct continuous
  cotranslations `Z₁ ≠ Z₂` yield the same unpointed transitive skew-product system unless a
  basepoint `ψ₀ ∈ Y` is fixed (Section 3, Theorem 3.7 / `\label{325}`).
- `Papers.arxiv_2406_16887.ex316R3RotXY`, `Papers.arxiv_2406_16887.ex316R3RotYZ`,
  `Papers.arxiv_2406_16887.example316_planes_do_not_commute`,
  `Papers.arxiv_2406_16887.example316_r3_cycle_fails_one`:
  `ℝ³` counterexample showing that rotations in non-orthogonal planes through the origin (`XY` and
  `YZ`) neither commute nor satisfy the `C_4` cyclic closure condition without pairwise
  orthogonality of the planes (Section 3.1, Example 3.17, line 567).
- `Papers.arxiv_2406_16887.paperExample318Ar`, `Papers.arxiv_2406_16887.paperExample318As`,
  `Papers.arxiv_2406_16887.paperExample318_fails_dihedral_rel`,
  `Papers.arxiv_2406_16887.repairedExample318Ar`,
  `Papers.arxiv_2406_16887.IsDihedral3CotranslationData`,
  `Papers.arxiv_2406_16887.repairedExample318_satisfies_dihedral_rel`:
  counterexample on `(ℝ × ℝ) × ℤ` at `(α, β, γ) = (0, π, π)` showing that the reversed reflection
  assignment violates `(sr)^2 = e`, together with the repaired cyclic-shift assignment
  (Section 3.1, Example 3.19, lines 653–679).
- `Papers.arxiv_2406_16887.paperEx319MapBr`, `Papers.arxiv_2406_16887.paperEx319CounterexA`,
  `Papers.arxiv_2406_16887.paperEx319CounterexA_cycle`,
  `Papers.arxiv_2406_16887.not_dihedralCotranslationConds_paperEx319`:
  general counterexample for every `n ≥ 3` showing that `B_r(s r^i) = (A_o(a^{n - 1 - i}))⁻¹`
  violates `DihedralCotranslationConds` on `ℝ × ℤ` (Section 3.1, Example 3.20, lines 682–702).
-/

@[expose] public section

namespace Papers.arxiv_2406_16887

open Filter Set Topology TopologicalSpace

/-! ### 1. Theorem 3.7: Action kernel `G / stab(σ)` vs. stabilizer cosets `G / Stab_G(ψ₀)` -/

section Erratum1b

/-- Standard transitive left action of `D_6 = DihedralGroup 3` on the 3-element set `ZMod 3`,
where rotations act by `r i • x = x - i` and reflections act by `sr i • x = i - x`. -/
def dihedralThreeSmul : DihedralGroup 3 → ZMod 3 → ZMod 3
  | .r i, x => x - i
  | .sr i, x => i - x

@[simp]
theorem dihedralThreeSmul_one (x : ZMod 3) :
    dihedralThreeSmul 1 x = x :=
  sub_zero x

theorem dihedralThreeSmul_mul (g h : DihedralGroup 3) (x : ZMod 3) :
    dihedralThreeSmul (g * h) x = dihedralThreeSmul g (dihedralThreeSmul h x) := by
  revert g h x
  decide

/-- Transitive left `DihedralGroup 3` action on `ZMod 3`. -/
local instance instMulActionDihedralThreeZModThree : MulAction (DihedralGroup 3) (ZMod 3) where
  smul := dihedralThreeSmul
  one_smul := dihedralThreeSmul_one
  mul_smul := dihedralThreeSmul_mul

local instance instPretransitiveDihedralThreeZModThree :
    MulAction.IsPretransitive (DihedralGroup 3) (ZMod 3) where
  exists_smul_eq x y := ⟨.r (x - y), sub_sub_cancel x y⟩

/-- The global action kernel `stab(σ) = {g ∈ D_6 : ∀ y ∈ ZMod 3, g • y = y}` considered in the
proof of Theorem 3.7 (Section 3, line 318). -/
def dihedralThreeActionKernel : Subgroup (DihedralGroup 3) where
  carrier := {g : DihedralGroup 3 | ∀ y : ZMod 3, dihedralThreeSmul g y = y}
  mul_mem' {a b} ha hb y := by
    rw [dihedralThreeSmul_mul, hb y, ha y]
  one_mem' y := sub_zero y
  inv_mem' {a} ha y := by
    have h := ha (dihedralThreeSmul a⁻¹ y)
    rw [← dihedralThreeSmul_mul, mul_inv_cancel, dihedralThreeSmul_one] at h
    exact h.symm

private theorem dihedralThreeActionKernel_eq_bot :
    dihedralThreeActionKernel = ⊥ := by
  ext g
  simp only [Subgroup.mem_bot]
  change (∀ y : ZMod 3, dihedralThreeSmul g y = y) ↔ g = 1
  revert g
  decide

/-- For the transitive action of `D_6 = DihedralGroup 3` on `Y = ZMod 3` (of cardinality `3`), the
point-stabilizer coset space `D_6 ⧸ Stab(0)` has cardinality `3`, whereas the kernel quotient group
`D_6 ⧸ stab(σ)` has cardinality `6` (counterexample to Section 3, line 318). -/
theorem dihedralThree_kernel_quotient_card_ne :
    ∃ (_ : Fintype (DihedralGroup 3 ⧸ MulAction.stabilizer (DihedralGroup 3) (0 : ZMod 3)))
      (_ : Fintype (DihedralGroup 3 ⧸ dihedralThreeActionKernel)),
      Fintype.card (DihedralGroup 3 ⧸ MulAction.stabilizer (DihedralGroup 3) (0 : ZMod 3)) = 3 ∧
      Fintype.card (DihedralGroup 3 ⧸ dihedralThreeActionKernel) = 6 ∧
      Fintype.card (DihedralGroup 3 ⧸ MulAction.stabilizer (DihedralGroup 3) (0 : ZMod 3)) ≠
        Fintype.card (DihedralGroup 3 ⧸ dihedralThreeActionKernel) := by
  classical
  have horb : MulAction.orbit (DihedralGroup 3) (0 : ZMod 3) = Set.univ :=
    MulAction.orbit_eq_univ (DihedralGroup 3) (0 : ZMod 3)
  have h1 :
      Fintype.card (DihedralGroup 3 ⧸ MulAction.stabilizer (DihedralGroup 3) (0 : ZMod 3)) = 3 := by
    rw [← Fintype.card_congr
      (MulAction.orbitEquivQuotientStabilizer (DihedralGroup 3) (0 : ZMod 3))]
    simp [horb]
  have h2 : Fintype.card (DihedralGroup 3 ⧸ dihedralThreeActionKernel) = 6 := by
    rw [dihedralThreeActionKernel_eq_bot]
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (⊥ : Subgroup (DihedralGroup 3))
    simp only [Nat.card_eq_fintype_card, Fintype.card_unique, mul_one] at h
    exact h.symm
  exact ⟨inferInstance, inferInstance, h1, h2, by omega⟩

/-- Discrete topology on `DihedralGroup 3` for the counterexample skew-product system. -/
local instance instTopologicalSpaceDihedralThree : TopologicalSpace (DihedralGroup 3) := ⊥

local instance instDiscreteTopologyDihedralThree : DiscreteTopology (DihedralGroup 3) := ⟨rfl⟩

/-- Discrete topology on `ZMod 3` for the counterexample skew-product system. -/
local instance instTopologicalSpaceZModThree : TopologicalSpace (ZMod 3) := ⊥

local instance instDiscreteTopologyZModThree : DiscreteTopology (ZMod 3) := ⟨rfl⟩

/-- Coboundary homeomorphism `f(g) = swap(0, g • 0)` on `ZMod 3` used to construct a transitive
skew-product system over `D_6` with a 3-element hull. -/
def dihedralThreeCoboundary (g : DihedralGroup 3) : ZMod 3 ≃ₜ ZMod 3 :=
  (Equiv.swap (0 : ZMod 3) (dihedralThreeSmul g 0)).toHomeomorphOfDiscrete

/-- Coboundary cotranslation `Z(g, h) = f(h * g) * f(g)⁻¹` of `DihedralGroup 3` on `ZMod 3`. -/
def dihedralThreeCoboundaryCotranslation (g h : DihedralGroup 3) : ZMod 3 ≃ₜ ZMod 3 :=
  dihedralThreeCoboundary (h * g) * (dihedralThreeCoboundary g)⁻¹

theorem isCotranslation_dihedralThreeCoboundaryCotranslation :
    IsCotranslation dihedralThreeCoboundaryCotranslation := by
  intro g h k
  ext x
  simp [dihedralThreeCoboundaryCotranslation, mul_assoc]

/-- Concrete transitive skew-product dynamical system `(ZMod 3, DihedralGroup 3, Y, σ)` over
compact Hausdorff spaces whose hull `Y` has cardinality `3` while `D_6 ⧸ stab(σ)` has
cardinality `6` (Section 3, Theorem 3.7 / `\label{325}`, line 318). -/
noncomputable def dihedralThreeSkewProductSystem :
    SkewProductSystem (ZMod 3) (DihedralGroup 3) :=
  skewProductOfCotranslation
    isCotranslation_dihedralThreeCoboundaryCotranslation
    continuous_of_discreteTopology
    Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2

/-- The hull `dihedralThreeSkewProductSystem.Y` has cardinality `3` and transitive action `σ`
with trivial kernel (`|D_6 ⧸ stab(σ)| = 6 ≠ 3`). -/
theorem dihedralThree_skewProduct_hull_card_ne :
    dihedralThreeSkewProductSystem.IsTransitive ∧
    Nat.card dihedralThreeSkewProductSystem.Y = 3 ∧
    (∀ g : DihedralGroup 3,
      (∀ y : dihedralThreeSkewProductSystem.Y, dihedralThreeSkewProductSystem.σ g y = y) ↔
        g = 1) := by
  refine ⟨skewProductOfCotranslation_isTransitive _ _ _, ?_, ?_⟩
  · let ψ : ZMod 3 → C(DihedralGroup 3 × ZMod 3, ZMod 3) := fun i ↦
      cotranslationSkewMap
        (continuous_of_discreteTopology :
          Continuous (Function.uncurry dihedralThreeCoboundaryCotranslation))
        (.r (-i))
    have hψ_eq : ∀ g : DihedralGroup 3,
        cotranslationSkewMap
          (continuous_of_discreteTopology :
            Continuous (Function.uncurry dihedralThreeCoboundaryCotranslation)) g =
        ψ (dihedralThreeSmul g 0) := by
      intro g
      ext ⟨h, x⟩
      simp only [cotranslationSkewMap_apply, ψ, dihedralThreeCoboundaryCotranslation,
        dihedralThreeCoboundary, Homeomorph.mul_apply, Homeomorph.inv_apply]
      have h0 : dihedralThreeSmul (.r (-dihedralThreeSmul g 0)) 0 = dihedralThreeSmul g 0 := by
        change (0 : ZMod 3) - (-dihedralThreeSmul g 0) = dihedralThreeSmul g 0
        ring
      have hh : dihedralThreeSmul (h * .r (-dihedralThreeSmul g 0)) 0 =
          dihedralThreeSmul (h * g) 0 := by
        rw [dihedralThreeSmul_mul, dihedralThreeSmul_mul, h0]
      simp [h0, hh]
    have hrange : dihedralThreeSkewProductSystem.Y = Set.range ψ := by
      ext φ
      change φ ∈ Set.range (cotranslationSkewMap _) ↔ φ ∈ Set.range ψ
      refine ⟨?_, ?_⟩
      · rintro ⟨g, rfl⟩
        exact ⟨dihedralThreeSmul g 0, (hψ_eq g).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨.r (-i), rfl⟩
    have hinj : Function.Injective ψ := by
      intro i j hij
      have h1 : dihedralThreeCoboundaryCotranslation (.r (-i)) (.r 1) 0 =
          dihedralThreeCoboundaryCotranslation (.r (-j)) (.r 1) 0 :=
        congrArg (fun f : C(DihedralGroup 3 × ZMod 3, ZMod 3) ↦ f (.r 1, 0)) hij
      have h2 : dihedralThreeCoboundaryCotranslation (.r (-i)) (.r 2) 0 =
          dihedralThreeCoboundaryCotranslation (.r (-j)) (.r 2) 0 :=
        congrArg (fun f : C(DihedralGroup 3 × ZMod 3, ZMod 3) ↦ f (.r 2, 0)) hij
      clear ψ hψ_eq hrange hij
      revert i j
      decide
    rw [hrange, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card]
    exact ZMod.card 3
  · intro g
    refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ dihedralThreeSkewProductSystem.one_action⟩
    have h0 :
        cotranslationSkewMap
          (continuous_of_discreteTopology :
            Continuous (Function.uncurry dihedralThreeCoboundaryCotranslation)) (g * 1) =
        cotranslationSkewMap
          (continuous_of_discreteTopology :
            Continuous (Function.uncurry dihedralThreeCoboundaryCotranslation)) 1 := by
      have hspec := congrArg Subtype.val
        (hg ⟨cotranslationSkewMap _ 1, ⟨1, rfl⟩⟩)
      have hact := congrArg Subtype.val
        (cotranslationSkewAction_apply isCotranslation_dihedralThreeCoboundaryCotranslation
          (continuous_of_discreteTopology :
            Continuous (Function.uncurry dihedralThreeCoboundaryCotranslation)) g 1)
      exact hact.symm.trans hspec
    have h1 :
        cotranslationSkewMap
          (continuous_of_discreteTopology :
            Continuous (Function.uncurry dihedralThreeCoboundaryCotranslation)) (g * .r 1) =
        cotranslationSkewMap
          (continuous_of_discreteTopology :
            Continuous (Function.uncurry dihedralThreeCoboundaryCotranslation)) (.r 1) := by
      have hspec := congrArg Subtype.val
        (hg ⟨cotranslationSkewMap _ (.r 1), ⟨.r 1, rfl⟩⟩)
      have hact := congrArg Subtype.val
        (cotranslationSkewAction_apply isCotranslation_dihedralThreeCoboundaryCotranslation
          (continuous_of_discreteTopology :
            Continuous (Function.uncurry dihedralThreeCoboundaryCotranslation)) g (.r 1))
      exact hact.symm.trans hspec
    have h0a : dihedralThreeCoboundaryCotranslation (g * 1) (.r 1) 0 =
        dihedralThreeCoboundaryCotranslation 1 (.r 1) 0 :=
      congrArg (fun f : C(DihedralGroup 3 × ZMod 3, ZMod 3) ↦ f (.r 1, 0)) h0
    have h0b : dihedralThreeCoboundaryCotranslation (g * 1) (.r 1) 2 =
        dihedralThreeCoboundaryCotranslation 1 (.r 1) 2 :=
      congrArg (fun f : C(DihedralGroup 3 × ZMod 3, ZMod 3) ↦ f (.r 1, 2)) h0
    have h1a : dihedralThreeCoboundaryCotranslation (g * .r 1) (.r 1) 0 =
        dihedralThreeCoboundaryCotranslation (.r 1) (.r 1) 0 :=
      congrArg (fun f : C(DihedralGroup 3 × ZMod 3, ZMod 3) ↦ f (.r 1, 0)) h1
    clear hg h0 h1
    revert g
    decide

end Erratum1b

/-! ### 2. Theorem 3.7: Necessity of Arens's compact-open coincidence on `dijkstraSet × ℤ` -/

section Erratum1c

/-- Coboundary homeomorphism family `H(n) : dijkstraSet ≃ₜ dijkstraSet` controlled by the
2-adic valuation of `n - 1`: `H(2^(i + 2) + 1) = dijkstraHomeomorph i`, while `H(n) = 1` when
`n = 1` or `multiplicity 2 (n - 1).natAbs < 2`. -/
noncomputable def dijkstraH (n : ℤ) : Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet :=
  if n ≠ 1 ∧ 2 ≤ multiplicity 2 (n - 1).natAbs then
    Homeomorph.dijkstraHomeomorph (multiplicity 2 (n - 1).natAbs - 2)
  else
    1

/-- Continuous coboundary cotranslation `Z(m, k) = H(m + k) * H(m)⁻¹` on
`Homeomorph.dijkstraSet` over `Multiplicative ℤ` (Section 3, Theorem 3.7 / `\label{325}`). -/
noncomputable def dijkstraCounterexampleCotranslation
    (m k : Multiplicative ℤ) : Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet :=
  dijkstraH (m.toAdd + k.toAdd) * (dijkstraH m.toAdd)⁻¹

theorem isCotranslation_dijkstraCounterexample :
    IsCotranslation dijkstraCounterexampleCotranslation := by
  intro g h k
  dsimp only [dijkstraCounterexampleCotranslation]
  rw [toAdd_mul, toAdd_mul, add_assoc]
  group

theorem continuous_dijkstraCounterexample :
    Continuous (Function.uncurry dijkstraCounterexampleCotranslation) :=
  continuous_of_discreteTopology

private theorem multiplicity_two_eq_zero_of_not_dvd {n : ℕ} (hn : n ≠ 0) (h2 : ¬ 2 ∣ n) :
    multiplicity 2 n = 0 := by
  by_contra hne
  have h1 : 1 ≤ multiplicity 2 n := Nat.one_le_iff_ne_zero.mpr hne
  have hdvd : 2 ^ 1 ∣ n := (Nat.pow_dvd_iff_le_multiplicity (by decide) hn).mpr h1
  rw [pow_one] at hdvd
  exact h2 hdvd

private theorem dijkstraH_zero : dijkstraH 0 = 1 := by
  have hm : multiplicity 2 ((0 : ℤ) - 1).natAbs = 0 := by
    have hnat : ((0 : ℤ) - 1).natAbs = 1 := by decide
    rw [hnat]
    exact multiplicity_two_eq_zero_of_not_dvd (by decide) (by decide)
  dsimp only [dijkstraH]
  split_ifs with hc
  · exfalso
    have := hc.2
    rw [hm] at this
    omega
  · rfl

private theorem dijkstraH_one : dijkstraH 1 = 1 := by
  simp [dijkstraH]

private theorem dijkstraH_two_pow (i : ℕ) :
    dijkstraH ((2 : ℤ) ^ (i + 2)) = 1 := by
  set M : ℕ := 2 ^ (i + 2)
  have hM4 : 4 ≤ M := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i + 2 by omega)
  have hMint : ((M : ℤ) - 1).natAbs = M - 1 := by omega
  have hne : M - 1 ≠ 0 := by omega
  have h2dvd : 2 ∣ M := by
    rw [show M = 2 * 2 ^ (i + 1) by dsimp [M]; ring]
    exact dvd_mul_right 2 _
  have hndvd : ¬ 2 ∣ M - 1 := by omega
  have hm : multiplicity 2 ((2 : ℤ) ^ (i + 2) - 1).natAbs = 0 := by
    change multiplicity 2 ((M : ℤ) - 1).natAbs = 0
    rw [hMint]
    exact multiplicity_two_eq_zero_of_not_dvd hne hndvd
  dsimp only [dijkstraH]
  split_ifs with hc
  · exfalso
    have := hc.2
    rw [hm] at this
    omega
  · rfl

private theorem dijkstraH_two_pow_add_one (i : ℕ) :
    dijkstraH ((2 : ℤ) ^ (i + 2) + 1) = Homeomorph.dijkstraHomeomorph i := by
  have h4 : (1 : ℤ) ≤ (2 : ℤ) ^ (i + 2) := one_le_pow₀ (by norm_num)
  have hne : (2 : ℤ) ^ (i + 2) + 1 ≠ 1 := by linarith
  have hnat : ((2 : ℤ) ^ (i + 2) + 1 - 1).natAbs = 2 ^ (i + 2) := by
    rw [add_sub_cancel_right]
    norm_cast
  have hm : multiplicity 2 ((2 : ℤ) ^ (i + 2) + 1 - 1).natAbs = i + 2 := by
    rw [hnat]
    exact multiplicity_base_pow (by decide : 1 < 2) (i + 2)
  have hcond : (2 : ℤ) ^ (i + 2) + 1 ≠ 1 ∧ 2 ≤ multiplicity 2 ((2 : ℤ) ^ (i + 2) + 1 - 1).natAbs :=
    ⟨hne, by omega⟩
  dsimp only [dijkstraH]
  split_ifs
  rw [hm]
  rfl

private theorem multiplicity_two_pow_add_int {i : ℕ} {a : ℤ} (ha : a ≠ 0)
    (hlt : a.natAbs < 2 ^ (i + 2)) :
    multiplicity 2 ((2 : ℤ) ^ (i + 2) + a).natAbs = multiplicity 2 a.natAbs := by
  set v := multiplicity 2 a.natAbs
  have ha_nat : a.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ha
  have hsum_pos : (0 : ℤ) < (2 : ℤ) ^ (i + 2) + a := by
    have h1 : (a.natAbs : ℤ) < (2 : ℤ) ^ (i + 2) := by exact_mod_cast hlt
    have h2 : -a ≤ (a.natAbs : ℤ) := by
      rw [← Int.natAbs_neg a]
      exact Int.le_natAbs (a := -a)
    linarith
  have hsum_nat : ((2 : ℤ) ^ (i + 2) + a).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hsum_pos.ne'
  have hv_dvd : 2 ^ v ∣ a.natAbs := (Nat.pow_dvd_iff_le_multiplicity (by decide) ha_nat).mpr le_rfl
  have hv_pow_lt : 2 ^ v < 2 ^ (i + 2) :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero ha_nat) hv_dvd).trans_lt hlt
  have hv_lt : v < i + 2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hv_pow_lt
  have hv_dvd_pow : 2 ^ v ∣ 2 ^ (i + 2) := Nat.pow_dvd_pow 2 hv_lt.le
  have hv1_dvd_pow : 2 ^ (v + 1) ∣ 2 ^ (i + 2) := Nat.pow_dvd_pow 2 hv_lt
  have hv_dvd_sum : 2 ^ v ∣ ((2 : ℤ) ^ (i + 2) + a).natAbs := by
    rw [← Int.natCast_dvd]
    refine Int.dvd_add ?_ (Int.natCast_dvd.mpr hv_dvd)
    exact_mod_cast hv_dvd_pow
  have hv_le : v ≤ multiplicity 2 ((2 : ℤ) ^ (i + 2) + a).natAbs :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide) hsum_nat).mp hv_dvd_sum
  have hv1_ndvd : ¬ 2 ^ (v + 1) ∣ ((2 : ℤ) ^ (i + 2) + a).natAbs := by
    intro hdvd
    rw [← Int.natCast_dvd] at hdvd
    have hpowZ : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (i + 2) := by exact_mod_cast hv1_dvd_pow
    have haZ : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ a := (Int.dvd_add_right hpowZ).mp hdvd
    have ha_dvd : 2 ^ (v + 1) ∣ a.natAbs := Int.natCast_dvd.mp haZ
    have hle := (Nat.pow_dvd_iff_le_multiplicity (by decide) ha_nat).mp ha_dvd
    omega
  have hlt_v1 : multiplicity 2 ((2 : ℤ) ^ (i + 2) + a).natAbs < v + 1 := by
    by_contra hge
    exact hv1_ndvd ((Nat.pow_dvd_iff_le_multiplicity (by decide) hsum_nat).mpr (by omega))
  omega

private theorem dijkstraH_two_pow_add_eq {i : ℕ} {k : ℤ} (hk : k ≠ 1)
    (hlt : (k - 1).natAbs < 2 ^ (i + 2)) :
    dijkstraH ((2 : ℤ) ^ (i + 2) + k) = dijkstraH k := by
  have ha : k - 1 ≠ 0 := sub_ne_zero.mpr hk
  have hsum_pos : (0 : ℤ) < (2 : ℤ) ^ (i + 2) + (k - 1) := by
    have h1 : ((k - 1).natAbs : ℤ) < (2 : ℤ) ^ (i + 2) := by exact_mod_cast hlt
    have h2 : -(k - 1) ≤ ((k - 1).natAbs : ℤ) := by
      rw [← Int.natAbs_neg (k - 1)]
      exact Int.le_natAbs (a := -(k - 1))
    linarith
  have hne1 : (2 : ℤ) ^ (i + 2) + k ≠ 1 := by linarith
  have hmult : multiplicity 2 ((2 : ℤ) ^ (i + 2) + k - 1).natAbs =
      multiplicity 2 (k - 1).natAbs := by
    rw [show (2 : ℤ) ^ (i + 2) + k - 1 = (2 : ℤ) ^ (i + 2) + (k - 1) by ring]
    exact multiplicity_two_pow_add_int ha hlt
  simp only [dijkstraH, hmult, hne1, hk, ne_eq, not_false_eq_true, true_and]

theorem dijkstraCounterexample_two_pow_one (i : ℕ) :
    dijkstraCounterexampleCotranslation
      (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))) (Multiplicative.ofAdd 1) =
      Homeomorph.dijkstraHomeomorph i := by
  simp [dijkstraCounterexampleCotranslation, dijkstraH_two_pow, dijkstraH_two_pow_add_one]

theorem dijkstraCounterexample_one_one :
    dijkstraCounterexampleCotranslation (1 : Multiplicative ℤ) (Multiplicative.ofAdd 1) = 1 := by
  simp [dijkstraCounterexampleCotranslation, dijkstraH_zero, dijkstraH_one]

theorem tendsto_cotranslationSkewMap_dijkstraCounterexample :
    Tendsto
      (fun i : ℕ ↦
        cotranslationSkewMap continuous_dijkstraCounterexample
          (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))))
      atTop
      (𝓝 (cotranslationSkewMap continuous_dijkstraCounterexample 1)) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  let fstSet : Set (Multiplicative ℤ) := Prod.fst '' K
  have hfstFin : fstSet.Finite := (hK.image continuous_fst).finite_of_discrete
  let N : ℕ := hfstFin.toFinset.sup (fun k ↦ (Multiplicative.toAdd k - 1).natAbs) + 1
  let K₁ : Set Homeomorph.dijkstraSet := (Prod.mk (Multiplicative.ofAdd 1)) ⁻¹' K
  have hK₁_eq : K₁ = Prod.snd '' (K ∩ (Prod.fst ⁻¹' {Multiplicative.ofAdd 1})) := by
    ext x
    simp [K₁]
  have hK₁ : IsCompact K₁ := by
    rw [hK₁_eq]
    exact (hK.inter_right ((isClosed_discrete _).preimage continuous_fst)).image continuous_snd
  have hK₁U : MapsTo (ContinuousMap.id Homeomorph.dijkstraSet) K₁ U := by
    intro x hx
    have hmem := hKU hx
    simp only [cotranslationSkewMap_apply, dijkstraCounterexample_one_one] at hmem
    simpa [ContinuousMap.id_apply] using hmem
  have hdijk : Tendsto
      (fun i : ℕ ↦ (Homeomorph.dijkstraHomeomorph i).toContinuousMap)
      atTop (𝓝 (ContinuousMap.id Homeomorph.dijkstraSet)) := by
    have h := Homeomorph.tendsto_dijkstraHomeomorph_forwardCompactOpen
    rw [Homeomorph.forwardCompactOpen_def, nhds_induced, tendsto_comap_iff] at h
    simpa only [Function.comp_def, Homeomorph.toContinuousMap_refl] using h
  rw [ContinuousMap.tendsto_nhds_compactOpen] at hdijk
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hdijk K₁ hK₁ U hU hK₁U)
  refine eventually_atTop.mpr ⟨max N M, fun i hi p hp ↦ ?_⟩
  rcases p with ⟨k, x⟩
  by_cases hk : k = Multiplicative.ofAdd 1
  · subst hk
    have hxK₁ : x ∈ K₁ := hp
    have hres := hM i (le_trans (le_max_right _ _) hi) hxK₁
    simpa [cotranslationSkewMap_apply, dijkstraCounterexample_two_pow_one] using hres
  · have hka : k.toAdd ≠ 1 := fun h1 ↦ hk (congrArg Multiplicative.ofAdd h1)
    have hmemF : k ∈ hfstFin.toFinset := hfstFin.mem_toFinset.mpr ⟨(k, x), hp, rfl⟩
    have hsup : (k.toAdd - 1).natAbs < N :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun g ↦ (Multiplicative.toAdd g - 1).natAbs) hmemF)
    have hlt2 : (k.toAdd - 1).natAbs < 2 ^ (i + 2) := by
      have hpow : N < 2 ^ (i + 2) :=
        lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 2))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by
            have := le_trans (le_max_left N M) hi
            omega))
      exact hsup.trans hpow
    have hzeq :
        dijkstraCounterexampleCotranslation (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))) k =
          dijkstraCounterexampleCotranslation 1 k := by
      simp only [dijkstraCounterexampleCotranslation, toAdd_ofAdd, toAdd_one, zero_add,
        dijkstraH_two_pow, dijkstraH_zero, inv_one, mul_one]
      exact dijkstraH_two_pow_add_eq hka hlt2
    have hmem := hKU hp
    simpa [cotranslationSkewMap_apply, hzeq] using hmem

/-- **Counterexample to unguarded Theorem 3.7**: `X = Homeomorph.dijkstraSet` is
locally compact Hausdorff, `G = Multiplicative ℤ` is a discrete locally compact Hausdorff
topological group, and `dijkstraCounterexampleCotranslation` is a continuous cotranslation into
`Homeomorph.instTopologicalSpace` (`bilateralCompactOpen`), yet NO skew-product dynamical system
`S : SkewProductSystem Homeomorph.dijkstraSet (Multiplicative ℤ)` and basepoint `ψ₀ : S.Y` can
realize it as `cotranslationOfSkewProduct S ψ₀` without Arens's compact-open coincidence. -/
theorem not_exists_skewProduct_for_dijkstraCounterexample :
    LocallyCompactSpace Homeomorph.dijkstraSet ∧
    T2Space Homeomorph.dijkstraSet ∧
    DiscreteTopology (Multiplicative ℤ) ∧
    IsCotranslation dijkstraCounterexampleCotranslation ∧
    Continuous (Function.uncurry dijkstraCounterexampleCotranslation) ∧
    ¬ ∃ (S : SkewProductSystem Homeomorph.dijkstraSet (Multiplicative ℤ))
      (ψ₀ : S.Y),
      cotranslationOfSkewProduct S ψ₀ = dijkstraCounterexampleCotranslation := by
  refine ⟨inferInstance, inferInstance, ⟨rfl⟩, isCotranslation_dijkstraCounterexample,
    continuous_dijkstraCounterexample, ?_⟩
  rintro ⟨S, ψ₀, hS⟩
  have hσ_eq : ∀ g : Multiplicative ℤ,
      (S.σ g ψ₀).1 = cotranslationSkewMap continuous_dijkstraCounterexample g := by
    intro g
    refine ContinuousMap.ext fun ⟨h, x⟩ ↦ ?_
    exact congrArg (fun Z ↦ Z g h x) hS
  have htend_orb :
      Tendsto (fun i : ℕ ↦ S.σ (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))) ψ₀)
        atTop (𝓝 (S.σ 1 ψ₀)) := by
    rw [tendsto_subtype_rng]
    have hfn :
        (fun i : ℕ ↦ (S.σ (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))) ψ₀).1) =
          fun i : ℕ ↦ cotranslationSkewMap continuous_dijkstraCounterexample
            (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))) :=
      funext fun i ↦ hσ_eq _
    rw [hfn, hσ_eq 1]
    exact tendsto_cotranslationSkewMap_dijkstraCounterexample
  have hact_cont : Continuous (fun y : S.Y ↦ S.σ (Multiplicative.ofAdd 1) y) :=
    S.continuous_action.comp (continuous_const.prodMk continuous_id)
  have htend_shift :
      Tendsto
        (fun i : ℕ ↦
          S.σ (Multiplicative.ofAdd 1) (S.σ (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))) ψ₀))
        atTop (𝓝 (S.σ (Multiplicative.ofAdd 1) (S.σ 1 ψ₀))) :=
    (hact_cont.continuousAt.tendsto).comp htend_orb
  let sliceMap : C(Multiplicative ℤ × Homeomorph.dijkstraSet, Homeomorph.dijkstraSet) →
      C(Homeomorph.dijkstraSet, Homeomorph.dijkstraSet) :=
    fun f ↦ f.comp ⟨fun x ↦ (Multiplicative.ofAdd (-1), x), continuous_const.prodMk continuous_id⟩
  have hslice_cont : Continuous sliceMap :=
    ContinuousMap.continuous_precomp
      ⟨fun x ↦ (Multiplicative.ofAdd (-1), x), continuous_const.prodMk continuous_id⟩
  have htend_slice :
      Tendsto
        (fun i : ℕ ↦
          sliceMap (S.σ (Multiplicative.ofAdd 1)
            (S.σ (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))) ψ₀)).1)
        atTop (𝓝 (sliceMap (S.σ (Multiplicative.ofAdd 1) (S.σ 1 ψ₀)).1)) :=
    (hslice_cont.comp continuous_subtype_val).continuousAt.tendsto.comp htend_shift
  have hLHS :
      (fun i : ℕ ↦
        sliceMap (S.σ (Multiplicative.ofAdd 1)
          (S.σ (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))) ψ₀)).1) =
        fun i : ℕ ↦ (Homeomorph.dijkstraHomeomorph i).symm.toContinuousMap := by
    funext i
    refine ContinuousMap.ext fun x ↦ ?_
    dsimp only [sliceMap]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ← S.mul_action, hσ_eq,
      cotranslationSkewMap_apply, Homeomorph.toContinuousMap_apply]
    have hneg : Multiplicative.ofAdd (-1 : ℤ) = (Multiplicative.ofAdd (1 : ℤ))⁻¹ := rfl
    rw [hneg]
    have hinv := cotranslation_inv isCotranslation_dijkstraCounterexample
      (Multiplicative.ofAdd ((2 : ℤ) ^ (i + 2))) (Multiplicative.ofAdd 1)
    rw [dijkstraCounterexample_two_pow_one] at hinv
    exact congrArg (fun e : Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet ↦ e x) hinv.symm
  have hRHS :
      sliceMap (S.σ (Multiplicative.ofAdd 1) (S.σ 1 ψ₀)).1 =
        ContinuousMap.id Homeomorph.dijkstraSet := by
    refine ContinuousMap.ext fun x ↦ ?_
    dsimp only [sliceMap]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, ← S.mul_action, mul_one, hσ_eq,
      cotranslationSkewMap_apply]
    have hinv := cotranslation_inv isCotranslation_dijkstraCounterexample
      (1 : Multiplicative ℤ) (Multiplicative.ofAdd 1)
    rw [dijkstraCounterexample_one_one, inv_one] at hinv
    exact congrArg (fun e : Homeomorph.dijkstraSet ≃ₜ Homeomorph.dijkstraSet ↦ e x) hinv.symm
  rw [hLHS, hRHS] at htend_slice
  apply Homeomorph.not_tendsto_dijkstraHomeomorph_symm_forwardCompactOpen
  rw [Homeomorph.forwardCompactOpen_def, nhds_induced, tendsto_comap_iff]
  simpa only [Function.comp_def, Homeomorph.toContinuousMap_refl] using htend_slice

end Erratum1c

/-! ### 3. Theorem 3.7: Unpointed non-uniqueness (`ex315Cotranslation`) -/

section Erratum1d

/-- Discrete topology on `ZMod 3` for the unpointed Theorem 3.7 non-uniqueness counterexample. -/
local instance instTopologicalSpaceZMod3Unpointed : TopologicalSpace (ZMod 3) := ⊥

local instance instDiscreteTopologyZMod3Unpointed : DiscreteTopology (ZMod 3) := ⟨rfl⟩

local instance instDiscreteTopologyMulZMod3 : DiscreteTopology (Multiplicative (ZMod 3)) := ⟨rfl⟩

local instance instCompactSpaceMulZMod3 : CompactSpace (Multiplicative (ZMod 3)) :=
  Finite.compactSpace

local instance instIsTopologicalGroupMulZMod3 : IsTopologicalGroup (Multiplicative (ZMod 3)) where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- Right-shifted version `Z₂ g h = Z₁ (g * ofAdd 1) h` of the `C_3` cotranslation
`ex315Cotranslation` from Example 3.16. -/
noncomputable def ex315ShiftedCotranslation
    (g h : Multiplicative (ZMod 3)) : ℝ ≃ₜ ℝ :=
  ex315Cotranslation (g * Multiplicative.ofAdd 1) h

theorem isCotranslation_ex315Shifted : IsCotranslation ex315ShiftedCotranslation := by
  intro g h k
  simp only [ex315ShiftedCotranslation]
  rw [mul_assoc h g (Multiplicative.ofAdd 1)]
  exact isCotranslation_ex315 (g * Multiplicative.ofAdd 1) h k

/-- Distinct continuous cotranslations `ex315Cotranslation ≠ ex315ShiftedCotranslation` on `ℝ`
over `C_3 = Multiplicative (ZMod 3)` produce the exact same unpointed skew-product system
`skewProductOfCotranslation`, showing that Theorem 3.7 requires pointed systems `(S, ψ₀)` to
yield a bijection. -/
theorem ex315Shifted_skewProduct_eq_and_ne :
    ex315Cotranslation ≠ ex315ShiftedCotranslation ∧
    skewProductOfCotranslation isCotranslation_ex315
        (continuous_of_discreteTopology : Continuous (Function.uncurry ex315Cotranslation))
        Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected =
      skewProductOfCotranslation isCotranslation_ex315Shifted
        (continuous_of_discreteTopology :
          Continuous (Function.uncurry ex315ShiftedCotranslation))
        Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected := by
  refine ⟨?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun Z ↦ Z (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) (0 : ℝ)) heq
    have htab := ex315_table 0
    have hLHS : ex315Cotranslation (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) 0 = 1 := by
      linarith [htab.2.2.2.1]
    have hRHS :
        ex315ShiftedCotranslation (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1) 0 = 0 := by
      change ex315Cotranslation (Multiplicative.ofAdd 0 * Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1) 0 = 0
      rw [ofAdd_zero, one_mul]
      linarith [htab.2.2.2.2.1]
    linarith
  · exact (skewProductOfCotranslation_eq_iff
      Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_locallyConnected
      isCotranslation_ex315 continuous_of_discreteTopology
      isCotranslation_ex315Shifted continuous_of_discreteTopology).mpr
      ⟨Multiplicative.ofAdd 1, fun _ _ ↦ rfl⟩

end Erratum1d

/-! ### 4. Example 3.17: Non-commuting rotation planes in `ℝ³` -/

section Erratum316

theorem r3_basis_norm (i : Fin 3) :
    ‖EuclideanSpace.basisFun (Fin 3) ℝ i‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i

theorem r3_basis_inner {i j : Fin 3} (hij : i ≠ j) :
    inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ j) = 0 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 hij

private theorem r3_basis_inner_self (i : Fin 3) :
    inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i) (EuclideanSpace.basisFun (Fin 3) ℝ i) = 1 := by
  rw [real_inner_self_eq_norm_sq, r3_basis_norm i, one_pow]

/-- Counterclockwise rotation by angle `r` in the `XY`-plane `span{e₀, e₁}` of `ℝ³`. -/
noncomputable def ex316R3RotXY (r : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  planeRotationHomeo (r3_basis_norm 0) (r3_basis_norm 1) (r3_basis_inner (by decide)) r

/-- Counterclockwise rotation by angle `r` in the `YZ`-plane `span{e₁, e₂}` of `ℝ³`. -/
noncomputable def ex316R3RotYZ (r : ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  planeRotationHomeo (r3_basis_norm 1) (r3_basis_norm 2) (r3_basis_inner (by decide)) r

private theorem planeRotationHomeo_eval {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    planeRotationHomeo hu hv huv r x =
      x + ((Real.cos r - 1) * inner ℝ u x - Real.sin r * inner ℝ v x) • u +
        (Real.sin r * inner ℝ u x + (Real.cos r - 1) * inner ℝ v x) • v :=
  rfl

private theorem ex316R3_sin_three_pi_div_two : Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]

private theorem ex316R3_cos_three_pi_div_two : Real.cos (3 * Real.pi / 2) = 0 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
    neg_zero]

private theorem ex316R3RotXY_pi_div_two_e0 :
    ex316R3RotXY (Real.pi / 2) (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  rw [ex316R3RotXY, planeRotationHomeo_eval]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, r3_basis_inner_self,
    r3_basis_inner (show (1 : Fin 3) ≠ 0 by decide)]
  module

private theorem ex316R3RotXY_three_pi_div_two_e2 :
    ex316R3RotXY (3 * Real.pi / 2) (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  rw [ex316R3RotXY, planeRotationHomeo_eval]
  simp only [ex316R3_cos_three_pi_div_two, ex316R3_sin_three_pi_div_two,
    r3_basis_inner (show (0 : Fin 3) ≠ 2 by decide),
    r3_basis_inner (show (1 : Fin 3) ≠ 2 by decide)]
  module

private theorem ex316R3RotYZ_pi_div_two_e0 :
    ex316R3RotYZ (Real.pi / 2) (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  rw [ex316R3RotYZ, planeRotationHomeo_eval]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two,
    r3_basis_inner (show (1 : Fin 3) ≠ 0 by decide),
    r3_basis_inner (show (2 : Fin 3) ≠ 0 by decide)]
  module

private theorem ex316R3RotYZ_pi_div_two_e1 :
    ex316R3RotYZ (Real.pi / 2) (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  rw [ex316R3RotYZ, planeRotationHomeo_eval]
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, r3_basis_inner_self,
    r3_basis_inner (show (2 : Fin 3) ≠ 1 by decide)]
  module

private theorem ex316R3RotYZ_three_pi_div_two_e2 :
    ex316R3RotYZ (3 * Real.pi / 2) (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  rw [ex316R3RotYZ, planeRotationHomeo_eval]
  simp only [ex316R3_cos_three_pi_div_two, ex316R3_sin_three_pi_div_two, r3_basis_inner_self,
    r3_basis_inner (show (1 : Fin 3) ≠ 2 by decide)]
  module

/-- Non-orthogonal planes in `ℝ³` (`span{e₀, e₁}` and `span{e₁, e₂}`) fail to commute:
`R_{XY}(π/2) ∘ R_{YZ}(π/2)` sends `e₀ ↦ e₁`, whereas `R_{YZ}(π/2) ∘ R_{XY}(π/2)` sends
`e₀ ↦ e₂` (counterexample to Example 3.17, line 567). -/
theorem example316_planes_do_not_commute :
    (ex316R3RotXY (Real.pi / 2) * ex316R3RotYZ (Real.pi / 2))
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      EuclideanSpace.basisFun (Fin 3) ℝ 1 ∧
    (ex316R3RotYZ (Real.pi / 2) * ex316R3RotXY (Real.pi / 2))
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      EuclideanSpace.basisFun (Fin 3) ℝ 2 ∧
    (ex316R3RotXY (Real.pi / 2) * ex316R3RotYZ (Real.pi / 2))
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) ≠
      (ex316R3RotYZ (Real.pi / 2) * ex316R3RotXY (Real.pi / 2))
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) := by
  have h1 : (ex316R3RotXY (Real.pi / 2) * ex316R3RotYZ (Real.pi / 2))
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) = EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    rw [Homeomorph.mul_apply, ex316R3RotYZ_pi_div_two_e0, ex316R3RotXY_pi_div_two_e0]
  have h2 : (ex316R3RotYZ (Real.pi / 2) * ex316R3RotXY (Real.pi / 2))
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) = EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
    rw [Homeomorph.mul_apply, ex316R3RotXY_pi_div_two_e0, ex316R3RotYZ_pi_div_two_e1]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  simp [EuclideanSpace.basisFun_apply] at hcoord

/-- With `R₀ = R₁ = {π/2, 3π/2}` (each summing to `2π`), alternating `XY` and `YZ` rotations
along `C_4` fails the cycle relation `A(a³) ∘ A(a²) ∘ A(a) ∘ A(e) = 1`, mapping `e₀ ↦ e₁ ≠ e₀`
(Section 3.1, Example 3.17, line 567). -/
theorem example316_r3_cycle_fails_one :
    (∑ r ∈ ({Real.pi / 2, 3 * Real.pi / 2} : Finset ℝ), r = 2 * Real.pi) ∧
    (ex316R3RotYZ (3 * Real.pi / 2) * ex316R3RotXY (3 * Real.pi / 2) *
        ex316R3RotYZ (Real.pi / 2) * ex316R3RotXY (Real.pi / 2))
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) = EuclideanSpace.basisFun (Fin 3) ℝ 1 ∧
    ex316R3RotYZ (3 * Real.pi / 2) * ex316R3RotXY (3 * Real.pi / 2) *
      ex316R3RotYZ (Real.pi / 2) * ex316R3RotXY (Real.pi / 2) ≠ 1 := by
  have hne : Real.pi / 2 ≠ 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hsum : ∑ r ∈ ({Real.pi / 2, 3 * Real.pi / 2} : Finset ℝ), r = 2 * Real.pi := by
    rw [Finset.sum_pair hne]
    ring
  have heval :
      (ex316R3RotYZ (3 * Real.pi / 2) * ex316R3RotXY (3 * Real.pi / 2) *
          ex316R3RotYZ (Real.pi / 2) * ex316R3RotXY (Real.pi / 2))
        (EuclideanSpace.basisFun (Fin 3) ℝ 0) = EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    rw [Homeomorph.mul_apply, Homeomorph.mul_apply, Homeomorph.mul_apply,
      ex316R3RotXY_pi_div_two_e0, ex316R3RotYZ_pi_div_two_e1,
      ex316R3RotXY_three_pi_div_two_e2, ex316R3RotYZ_three_pi_div_two_e2]
  refine ⟨hsum, heval, ?_⟩
  intro h1
  have h0 := congrArg (fun e : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) ↦
    (e (EuclideanSpace.basisFun (Fin 3) ℝ 0)) 0) h1
  rw [heval] at h0
  simp [EuclideanSpace.basisFun_apply] at h0

end Erratum316

/-! ### 5. Examples 3.19–3.20: Dihedral cotranslation on `(ℝ × ℝ) × ℤ` and general `D_{2n}` -/

section Erratum2

/-- Counterclockwise rotation `θ_ζ : ℝ × ℝ ≃ₜ ℝ × ℝ` of the Euclidean plane by angle `ζ`
(Section 3.1, Example 3.19, line 655). -/
noncomputable def planarRotationHomeomorph (ζ : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun v := (v.1 * Real.cos ζ - v.2 * Real.sin ζ, v.1 * Real.sin ζ + v.2 * Real.cos ζ)
  invFun v :=
    (v.1 * Real.cos (-ζ) - v.2 * Real.sin (-ζ), v.1 * Real.sin (-ζ) + v.2 * Real.cos (-ζ))
  left_inv v := by
    rcases v with ⟨x, y⟩
    simp only [Real.cos_neg, Real.sin_neg]
    ext <;> dsimp only
    · calc
        (x * Real.cos ζ - y * Real.sin ζ) * Real.cos ζ -
            (x * Real.sin ζ + y * Real.cos ζ) * -Real.sin ζ
            = x * (Real.cos ζ ^ 2 + Real.sin ζ ^ 2) := by ring
        _ = x := by rw [Real.cos_sq_add_sin_sq, mul_one]
    · calc
        (x * Real.cos ζ - y * Real.sin ζ) * -Real.sin ζ +
            (x * Real.sin ζ + y * Real.cos ζ) * Real.cos ζ
            = y * (Real.cos ζ ^ 2 + Real.sin ζ ^ 2) := by ring
        _ = y := by rw [Real.cos_sq_add_sin_sq, mul_one]
  right_inv v := by
    rcases v with ⟨x, y⟩
    simp only [Real.cos_neg, Real.sin_neg]
    ext <;> dsimp only
    · calc
        (x * Real.cos ζ - y * -Real.sin ζ) * Real.cos ζ -
            (x * -Real.sin ζ + y * Real.cos ζ) * Real.sin ζ
            = x * (Real.cos ζ ^ 2 + Real.sin ζ ^ 2) := by ring
        _ = x := by rw [Real.cos_sq_add_sin_sq, mul_one]
    · calc
        (x * Real.cos ζ - y * -Real.sin ζ) * Real.sin ζ +
            (x * -Real.sin ζ + y * Real.cos ζ) * Real.cos ζ
            = y * (Real.cos ζ ^ 2 + Real.sin ζ ^ 2) := by ring
        _ = y := by rw [Real.cos_sq_add_sin_sq, mul_one]
  continuous_toFun :=
    ((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)).prodMk
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
  continuous_invFun :=
    ((continuous_fst.mul continuous_const).sub (continuous_snd.mul continuous_const)).prodMk
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))

@[simp, grind =]
theorem planarRotationHomeomorph_apply (ζ x y : ℝ) :
    planarRotationHomeomorph ζ (x, y) =
      (x * Real.cos ζ - y * Real.sin ζ, x * Real.sin ζ + y * Real.cos ζ) :=
  rfl

private theorem planarRotationHomeomorph_trans (ζ₁ ζ₂ : ℝ) :
    (planarRotationHomeomorph ζ₂).trans (planarRotationHomeomorph ζ₁) =
      planarRotationHomeomorph (ζ₁ + ζ₂) := by
  ext ⟨x, y⟩ <;> dsimp only [Homeomorph.trans_apply, planarRotationHomeomorph_apply]
  · rw [Real.cos_add, Real.sin_add]
    ring
  · rw [Real.cos_add, Real.sin_add]
    ring

private theorem planarRotationHomeomorph_zero :
    planarRotationHomeomorph 0 = Homeomorph.refl (ℝ × ℝ) := by
  ext ⟨x, y⟩ <;> simp

private theorem planarRotationHomeomorph_two_pi_mul_int (m : ℤ) :
    planarRotationHomeomorph (2 * Real.pi * m) = Homeomorph.refl (ℝ × ℝ) := by
  have hm1 : (2 * Real.pi * (m : ℝ)) = (m : ℝ) * (2 * Real.pi) := by ring
  have hm2 : (2 * Real.pi * (m : ℝ)) = ((2 * m : ℤ) : ℝ) * Real.pi := by push_cast; ring
  have hcos : Real.cos (2 * Real.pi * (m : ℝ)) = 1 := by
    rw [hm1]
    exact Real.cos_int_mul_two_pi m
  have hsin : Real.sin (2 * Real.pi * (m : ℝ)) = 0 := by
    rw [hm2]
    exact Real.sin_int_mul_pi (2 * m)
  ext ⟨x, y⟩ <;> simp [hcos, hsin]

/-- Layer-wise homeomorphism `R_{e,ζ} : (ℝ × ℝ) × ℤ ≃ₜ (ℝ × ℝ) × ℤ` rotating even `ℤ`-fibers by
angle `ζ` and fixing odd `ℤ`-fibers (Section 3.1, Example 3.19, lines 656–661). -/
noncomputable def evenLayerRotation (ζ : ℝ) : ((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ) where
  toFun p := if Even p.2 then (planarRotationHomeomorph ζ p.1, p.2) else p
  invFun p := if Even p.2 then ((planarRotationHomeomorph ζ).symm p.1, p.2) else p
  left_inv p := by
    dsimp only
    split_ifs with h
    · simp
    · rfl
  right_inv p := by
    dsimp only
    split_ifs with h
    · simp
    · rfl
  continuous_toFun := by
    refine continuous_prod_of_discrete_right.mpr fun k ↦ ?_
    dsimp only
    split_ifs with h
    · exact (planarRotationHomeomorph ζ).continuous.prodMk continuous_const
    · exact continuous_id.prodMk continuous_const
  continuous_invFun := by
    refine continuous_prod_of_discrete_right.mpr fun k ↦ ?_
    dsimp only
    split_ifs with h
    · exact (planarRotationHomeomorph ζ).symm.continuous.prodMk continuous_const
    · exact continuous_id.prodMk continuous_const

@[simp, grind =]
theorem evenLayerRotation_apply (ζ : ℝ) (v : ℝ × ℝ) (k : ℤ) :
    evenLayerRotation ζ (v, k) =
      if Even k then (planarRotationHomeomorph ζ v, k) else (v, k) :=
  rfl

/-- Layer-wise homeomorphism `R_{o,ζ} : (ℝ × ℝ) × ℤ ≃ₜ (ℝ × ℝ) × ℤ` rotating odd `ℤ`-fibers by
angle `ζ` and fixing even `ℤ`-fibers (Section 3.1, Example 3.19, lines 663–668). -/
noncomputable def oddLayerRotation (ζ : ℝ) : ((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ) where
  toFun p := if Even p.2 then p else (planarRotationHomeomorph ζ p.1, p.2)
  invFun p := if Even p.2 then p else ((planarRotationHomeomorph ζ).symm p.1, p.2)
  left_inv p := by
    dsimp only
    split_ifs with h
    · rfl
    · simp
  right_inv p := by
    dsimp only
    split_ifs with h
    · rfl
    · simp
  continuous_toFun := by
    refine continuous_prod_of_discrete_right.mpr fun k ↦ ?_
    dsimp only
    split_ifs with h
    · exact continuous_id.prodMk continuous_const
    · exact (planarRotationHomeomorph ζ).continuous.prodMk continuous_const
  continuous_invFun := by
    refine continuous_prod_of_discrete_right.mpr fun k ↦ ?_
    dsimp only
    split_ifs with h
    · exact continuous_id.prodMk continuous_const
    · exact (planarRotationHomeomorph ζ).symm.continuous.prodMk continuous_const

@[simp, grind =]
theorem oddLayerRotation_apply (ζ : ℝ) (v : ℝ × ℝ) (k : ℤ) :
    oddLayerRotation ζ (v, k) =
      if Even k then (v, k) else (planarRotationHomeomorph ζ v, k) :=
  rfl

/-- Vertical shift `σ(v, k) = (v, k - 1)` on `(ℝ × ℝ) × ℤ` (Section 3.1, Example 3.19,
line 669). -/
def intLayerShift : ((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ) where
  toFun p := (p.1, p.2 - 1)
  invFun p := (p.1, p.2 + 1)
  left_inv p := Prod.ext rfl (sub_add_cancel p.2 1)
  right_inv p := Prod.ext rfl (add_sub_cancel_right p.2 1)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add continuous_const)

@[simp, grind =]
theorem intLayerShift_apply (v : ℝ × ℝ) (k : ℤ) :
    intLayerShift (v, k) = (v, k - 1) :=
  rfl

@[simp, grind =]
theorem intLayerShift_symm_apply (v : ℝ × ℝ) (k : ℤ) :
    intLayerShift.symm (v, k) = (v, k + 1) :=
  rfl

/-- The paper's unshifted map `A_r : DihedralGroup 3 → (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ))`
from Example 3.19 (lines 673–675), specializing `B_r(s r^i) = (A_o(a^{n-1-i}))⁻¹` (line 699). -/
noncomputable def paperExample318Ar (α β γ : ℝ) :
    DihedralGroup 3 → (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ))
  | .r i =>
      if i = 0 then evenLayerRotation α
      else if i = 1 then evenLayerRotation β
      else evenLayerRotation γ
  | .sr i =>
      if i = 0 then oddLayerRotation (-γ)
      else if i = 1 then oddLayerRotation (-β)
      else oddLayerRotation (-α)

/-- The map `A_s : DihedralGroup 3 → (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ))` from Example 3.19
(line 677). -/
def paperExample318As : DihedralGroup 3 → (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ))
  | .r _ => intLayerShift
  | .sr _ => intLayerShift.symm

/-- For `(α, β, γ) = (0, π, π)`, which satisfies `α + β + γ = 2π ∈ 2πℤ`, the paper's unshifted
maps `paperExample318Ar` and `paperExample318As` fail the `(sr)^2 = e` cotranslation relation
at `i = 0` and `((1, 0), 0)` (Section 3.1, Examples 3.19 and 3.20, lines 617, 673–700). -/
theorem paperExample318_fails_dihedral_rel :
    (∃ m : ℤ, (0 : ℝ) + Real.pi + Real.pi = 2 * Real.pi * m) ∧
    (paperExample318As (.sr 0) * paperExample318Ar 0 Real.pi Real.pi (.sr 1) *
        paperExample318As (.r 1) * paperExample318Ar 0 Real.pi Real.pi (.r 0))
      ((1, 0), 0) = ((-1, 0), 0) ∧
    (paperExample318As (.sr 0) * paperExample318Ar 0 Real.pi Real.pi (.sr 1) *
        paperExample318As (.r 1) * paperExample318Ar 0 Real.pi Real.pi (.r 0))
      ((1, 0), 0) ≠ ((1, 0), 0) := by
  have hnotEven : ¬ Even (-1 : ℤ) := by decide
  have heval :
      (paperExample318As (.sr 0) * paperExample318Ar 0 Real.pi Real.pi (.sr 1) *
          paperExample318As (.r 1) * paperExample318Ar 0 Real.pi Real.pi (.r 0))
        ((1, 0), 0) = ((-1, 0), 0) := by
    simp [paperExample318Ar, paperExample318As, Homeomorph.mul_apply, hnotEven]
  refine ⟨⟨1, by ring⟩, heval, ?_⟩
  rw [heval]
  norm_num

/-- The repaired cyclic-shift map `A_r : DihedralGroup 3 → (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ))`
corresponding to `B_r(s r^i) = (A_o(a^{i-1}))⁻¹` modulo `3`:
`A_r(s) = R_{o,-γ}`, `A_r(sr) = R_{o,-α}`, `A_r(sr^2) = R_{o,-β}`. -/
noncomputable def repairedExample318Ar (α β γ : ℝ) :
    DihedralGroup 3 → (((ℝ × ℝ) × ℤ) ≃ₜ ((ℝ × ℝ) × ℤ))
  | .r i =>
      if i = 0 then evenLayerRotation α
      else if i = 1 then evenLayerRotation β
      else evenLayerRotation γ
  | .sr i =>
      if i = 0 then oddLayerRotation (-γ)
      else if i = 1 then oddLayerRotation (-α)
      else oddLayerRotation (-β)

/-- The five cotranslation defining relations for `A_r, A_s : DihedralGroup 3 → (X ≃ₜ X)`
(Section 3.1, lines 614–618 for `n = 3`). -/
def IsDihedral3CotranslationData {X : Type*} [TopologicalSpace X]
    (Ar As : DihedralGroup 3 → (X ≃ₜ X)) : Prop :=
  (∀ i : ZMod 3, Ar (.r (i + 2)) * Ar (.r (i + 1)) * Ar (.r i) = 1) ∧
  (∀ i : ZMod 3, Ar (.sr (i - 2)) * Ar (.sr (i - 1)) * Ar (.sr i) = 1) ∧
  (∀ i : ZMod 3, As (.sr i) * As (.r i) = 1 ∧ As (.r i) * As (.sr i) = 1) ∧
  (∀ i : ZMod 3, As (.sr i) * Ar (.sr (i + 1)) * As (.r (i + 1)) * Ar (.r i) = 1) ∧
  (∀ i : ZMod 3, As (.r i) * Ar (.r (i - 1)) * As (.sr (i - 1)) * Ar (.sr i) = 1)

private theorem evenLayerRotation_mul (ζ₁ ζ₂ : ℝ) :
    evenLayerRotation ζ₁ * evenLayerRotation ζ₂ = evenLayerRotation (ζ₁ + ζ₂) := by
  refine Homeomorph.ext fun ⟨v, k⟩ ↦ ?_
  by_cases hk : Even k
  · simp only [Homeomorph.mul_apply, evenLayerRotation_apply, hk, ↓reduceIte, Prod.mk.injEq,
      and_true]
    exact congrArg (fun e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) ↦ e v) (planarRotationHomeomorph_trans ζ₁ ζ₂)
  · simp only [Homeomorph.mul_apply, evenLayerRotation_apply, hk, ↓reduceIte]

private theorem oddLayerRotation_mul (ζ₁ ζ₂ : ℝ) :
    oddLayerRotation ζ₁ * oddLayerRotation ζ₂ = oddLayerRotation (ζ₁ + ζ₂) := by
  refine Homeomorph.ext fun ⟨v, k⟩ ↦ ?_
  by_cases hk : Even k
  · simp only [Homeomorph.mul_apply, oddLayerRotation_apply, hk, ↓reduceIte]
  · simp only [Homeomorph.mul_apply, oddLayerRotation_apply, hk, ↓reduceIte, Prod.mk.injEq,
      and_true]
    exact congrArg (fun e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) ↦ e v) (planarRotationHomeomorph_trans ζ₁ ζ₂)

private theorem evenLayerRotation_zero : evenLayerRotation 0 = 1 := by
  refine Homeomorph.ext fun ⟨v, k⟩ ↦ ?_
  simp [planarRotationHomeomorph_zero]

private theorem oddLayerRotation_zero : oddLayerRotation 0 = 1 := by
  refine Homeomorph.ext fun ⟨v, k⟩ ↦ ?_
  simp [planarRotationHomeomorph_zero]

private theorem evenLayerRotation_two_pi_mul_int (m : ℤ) :
    evenLayerRotation (2 * Real.pi * m) = 1 := by
  refine Homeomorph.ext fun ⟨v, k⟩ ↦ ?_
  simp [planarRotationHomeomorph_two_pi_mul_int]

private theorem oddLayerRotation_two_pi_mul_int (m : ℤ) :
    oddLayerRotation (2 * Real.pi * m) = 1 := by
  refine Homeomorph.ext fun ⟨v, k⟩ ↦ ?_
  simp [planarRotationHomeomorph_two_pi_mul_int]

private theorem shift_conj_oddLayerRotation (ζ : ℝ) :
    intLayerShift.symm * oddLayerRotation ζ * intLayerShift = evenLayerRotation ζ := by
  refine Homeomorph.ext fun ⟨v, k⟩ ↦ ?_
  by_cases hk : Even k
  · have hk1 : ¬ Even (k - 1) := mt Int.even_sub_one.mp (not_not.mpr hk)
    simp [Homeomorph.mul_apply, hk, hk1]
  · have hk1 : Even (k - 1) := Int.even_sub_one.mpr hk
    simp [Homeomorph.mul_apply, hk, hk1]

private theorem shift_conj_evenLayerRotation (ζ : ℝ) :
    intLayerShift * evenLayerRotation ζ * intLayerShift.symm = oddLayerRotation ζ := by
  refine Homeomorph.ext fun ⟨v, k⟩ ↦ ?_
  by_cases hk : Even k
  · have hk1 : ¬ Even (k + 1) := mt Int.even_add_one.mp (not_not.mpr hk)
    simp [Homeomorph.mul_apply, hk, hk1]
  · have hk1 : Even (k + 1) := Int.even_add_one.mpr hk
    simp [Homeomorph.mul_apply, hk, hk1]

private theorem zmod3_cases {P : ZMod 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : ZMod 3) :
    P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem repairedExample318Ar_r_zero (α β γ : ℝ) :
    repairedExample318Ar α β γ (.r 0) = evenLayerRotation α := rfl

private theorem repairedExample318Ar_r_one (α β γ : ℝ) :
    repairedExample318Ar α β γ (.r 1) = evenLayerRotation β := by
  simp [repairedExample318Ar]

private theorem repairedExample318Ar_r_two (α β γ : ℝ) :
    repairedExample318Ar α β γ (.r 2) = evenLayerRotation γ := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [repairedExample318Ar, h20, h21]

private theorem repairedExample318Ar_sr_zero (α β γ : ℝ) :
    repairedExample318Ar α β γ (.sr 0) = oddLayerRotation (-γ) := rfl

private theorem repairedExample318Ar_sr_one (α β γ : ℝ) :
    repairedExample318Ar α β γ (.sr 1) = oddLayerRotation (-α) := by
  simp [repairedExample318Ar]

private theorem repairedExample318Ar_sr_two (α β γ : ℝ) :
    repairedExample318Ar α β γ (.sr 2) = oddLayerRotation (-β) := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [repairedExample318Ar, h20, h21]

/-- For every triple `(α, β, γ)` with `α + β + γ ∈ 2πℤ`, the repaired cyclic-shift assignment
`repairedExample318Ar α β γ` together with `paperExample318As` satisfies all five dihedral
cotranslation relations of `D_6` on `(ℝ × ℝ) × ℤ`. -/
theorem repairedExample318_satisfies_dihedral_rel {α β γ : ℝ}
    (hsum : ∃ m : ℤ, α + β + γ = 2 * Real.pi * m) :
    IsDihedral3CotranslationData (repairedExample318Ar α β γ) paperExample318As := by
  rcases hsum with ⟨m, hm⟩
  refine ⟨zmod3_cases ?_ ?_ ?_, zmod3_cases ?_ ?_ ?_, ?_, zmod3_cases ?_ ?_ ?_,
    zmod3_cases ?_ ?_ ?_⟩
  · have h02 : (0 + 2 : ZMod 3) = 2 := by decide
    have h01 : (0 + 1 : ZMod 3) = 1 := by decide
    rw [h02, h01, repairedExample318Ar_r_two, repairedExample318Ar_r_one,
      repairedExample318Ar_r_zero, evenLayerRotation_mul, evenLayerRotation_mul]
    have ha : γ + β + α = 2 * Real.pi * m := by linarith
    rw [ha, evenLayerRotation_two_pi_mul_int]
  · have h12 : (1 + 2 : ZMod 3) = 0 := by decide
    have h11 : (1 + 1 : ZMod 3) = 2 := by decide
    rw [h12, h11, repairedExample318Ar_r_zero, repairedExample318Ar_r_two,
      repairedExample318Ar_r_one, evenLayerRotation_mul, evenLayerRotation_mul]
    have ha : α + γ + β = 2 * Real.pi * m := by linarith
    rw [ha, evenLayerRotation_two_pi_mul_int]
  · have h22 : (2 + 2 : ZMod 3) = 1 := by decide
    have h21 : (2 + 1 : ZMod 3) = 0 := by decide
    rw [h22, h21, repairedExample318Ar_r_one, repairedExample318Ar_r_zero,
      repairedExample318Ar_r_two, evenLayerRotation_mul, evenLayerRotation_mul]
    have ha : β + α + γ = 2 * Real.pi * m := by linarith
    rw [ha, evenLayerRotation_two_pi_mul_int]
  · have h02 : (0 - 2 : ZMod 3) = 1 := by decide
    have h01 : (0 - 1 : ZMod 3) = 2 := by decide
    rw [h02, h01, repairedExample318Ar_sr_one, repairedExample318Ar_sr_two,
      repairedExample318Ar_sr_zero, oddLayerRotation_mul, oddLayerRotation_mul]
    have ha : -α + -β + -γ = 2 * Real.pi * ((-m : ℤ) : ℝ) := by push_cast; linarith
    rw [ha, oddLayerRotation_two_pi_mul_int]
  · have h12 : (1 - 2 : ZMod 3) = 2 := by decide
    have h11 : (1 - 1 : ZMod 3) = 0 := by decide
    rw [h12, h11, repairedExample318Ar_sr_two, repairedExample318Ar_sr_zero,
      repairedExample318Ar_sr_one, oddLayerRotation_mul, oddLayerRotation_mul]
    have ha : -β + -γ + -α = 2 * Real.pi * ((-m : ℤ) : ℝ) := by push_cast; linarith
    rw [ha, oddLayerRotation_two_pi_mul_int]
  · have h22 : (2 - 2 : ZMod 3) = 0 := by decide
    have h21 : (2 - 1 : ZMod 3) = 1 := by decide
    rw [h22, h21, repairedExample318Ar_sr_zero, repairedExample318Ar_sr_one,
      repairedExample318Ar_sr_two, oddLayerRotation_mul, oddLayerRotation_mul]
    have ha : -γ + -α + -β = 2 * Real.pi * ((-m : ℤ) : ℝ) := by push_cast; linarith
    rw [ha, oddLayerRotation_two_pi_mul_int]
  · intro i
    refine ⟨?_, ?_⟩ <;> refine Homeomorph.ext fun ⟨v, k⟩ ↦ ?_ <;>
      simp [paperExample318As, Homeomorph.mul_apply]
  · have h01 : (0 + 1 : ZMod 3) = 1 := by decide
    rw [h01, repairedExample318Ar_sr_one, repairedExample318Ar_r_zero]
    change intLayerShift.symm * oddLayerRotation (-α) * intLayerShift * evenLayerRotation α = 1
    rw [shift_conj_oddLayerRotation, evenLayerRotation_mul, neg_add_cancel, evenLayerRotation_zero]
  · have h11 : (1 + 1 : ZMod 3) = 2 := by decide
    rw [h11, repairedExample318Ar_sr_two, repairedExample318Ar_r_one]
    change intLayerShift.symm * oddLayerRotation (-β) * intLayerShift * evenLayerRotation β = 1
    rw [shift_conj_oddLayerRotation, evenLayerRotation_mul, neg_add_cancel, evenLayerRotation_zero]
  · have h21 : (2 + 1 : ZMod 3) = 0 := by decide
    rw [h21, repairedExample318Ar_sr_zero, repairedExample318Ar_r_two]
    change intLayerShift.symm * oddLayerRotation (-γ) * intLayerShift * evenLayerRotation γ = 1
    rw [shift_conj_oddLayerRotation, evenLayerRotation_mul, neg_add_cancel, evenLayerRotation_zero]
  · have h01 : (0 - 1 : ZMod 3) = 2 := by decide
    rw [h01, repairedExample318Ar_r_two, repairedExample318Ar_sr_zero]
    change intLayerShift * evenLayerRotation γ * intLayerShift.symm * oddLayerRotation (-γ) = 1
    rw [shift_conj_evenLayerRotation, oddLayerRotation_mul, add_neg_cancel, oddLayerRotation_zero]
  · have h11 : (1 - 1 : ZMod 3) = 0 := by decide
    rw [h11, repairedExample318Ar_r_zero, repairedExample318Ar_sr_one]
    change intLayerShift * evenLayerRotation α * intLayerShift.symm * oddLayerRotation (-α) = 1
    rw [shift_conj_evenLayerRotation, oddLayerRotation_mul, add_neg_cancel, oddLayerRotation_zero]
  · have h21 : (2 - 1 : ZMod 3) = 1 := by decide
    rw [h21, repairedExample318Ar_r_one, repairedExample318Ar_sr_two]
    change intLayerShift * evenLayerRotation β * intLayerShift.symm * oddLayerRotation (-β) = 1
    rw [shift_conj_evenLayerRotation, oddLayerRotation_mul, add_neg_cancel, oddLayerRotation_zero]

end Erratum2

section Erratum319

/-- The paper's verbatim rotational generator map `B_r` from Example 3.20 (line 699):
`B_r(r^i) = A_e(a^i)` and `B_r(s r^i) = (A_o(a^{n - 1 - i}))⁻¹`. -/
def paperEx319MapBr {n : ℕ} {X : Type*} [TopologicalSpace X]
    (A : Multiplicative (ZMod n) → (X ≃ₜ X)) : DihedralGroup n → ((X × ℤ) ≃ₜ (X × ℤ))
  | DihedralGroup.r i => evenFiberHomeo (A (Multiplicative.ofAdd i))
  | DihedralGroup.sr i =>
      (oddFiberHomeo (A (Multiplicative.ofAdd ((n - 1 - i.val : ℕ) : ZMod n))))⁻¹

/-- Real translation shift taking `+1` at `0 : ZMod n`, `-1` at `1 : ZMod n`, and `0` elsewhere.
-/
def paperEx319Delta (n : ℕ) (j : ZMod n) : ℝ :=
  if j = 0 then 1 else if j = 1 then -1 else 0

/-- Explicit `C_n` generator map `A : Multiplicative (ZMod n) → (ℝ ≃ₜ ℝ)` translating by `+1` at
`0`, by `-1` at `1`, and trivially elsewhere. -/
def paperEx319CounterexA (n : ℕ) (g : Multiplicative (ZMod n)) : ℝ ≃ₜ ℝ :=
  Homeomorph.addRight (paperEx319Delta n (Multiplicative.toAdd g))

private theorem addRight_mul (a b : ℝ) :
    Homeomorph.addRight a * Homeomorph.addRight b = Homeomorph.addRight (a + b) := by
  ext x
  simp only [Homeomorph.mul_apply]
  change (x + b) + a = x + (a + b)
  ring

private theorem addRight_zero : Homeomorph.addRight (0 : ℝ) = 1 := by
  ext x
  simp

private theorem prodForward_addRight (f : ℤ → ℝ) (m : ℕ) :
    prodForward (fun t : ℤ ↦ Homeomorph.addRight (f t)) 0 m =
      Homeomorph.addRight (∑ k ∈ Finset.range m, f k) := by
  induction m with
  | zero => simp [addRight_zero]
  | succ m ih =>
    rw [prodForward_succ, ih, addRight_mul, Finset.sum_range_succ, zero_add]
    congr 1
    ring

theorem paperEx319CounterexA_cycle (n : ℕ) (hn : 3 ≤ n) (i : ZMod n) :
    prodForward (fun t : ℤ ↦ paperEx319CounterexA n (Multiplicative.ofAdd (i + t))) 0 n = 1 := by
  let _ : NeZero n := ⟨by omega⟩
  have hfn : (fun t : ℤ ↦ paperEx319CounterexA n (Multiplicative.ofAdd (i + t))) =
      fun t : ℤ ↦ Homeomorph.addRight (paperEx319Delta n (i + t)) := by
    funext t
    simp [paperEx319CounterexA]
  rw [hfn, prodForward_addRight]
  have hsum_eq : (∑ k ∈ Finset.range n, paperEx319Delta n (i + (k : ℤ))) =
      ∑ j : ZMod n, paperEx319Delta n j := by
    have hrange : (∑ k ∈ Finset.range n, paperEx319Delta n (i + (k : ℤ))) =
        ∑ k : Fin n, paperEx319Delta n (i + (k.val : ZMod n)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ paperEx319Delta n (i + (k : ℤ)))]
      simp
    rw [hrange]
    let e : Fin n ≃ ZMod n :=
      { toFun := fun k ↦ i + (k.val : ZMod n)
        invFun := fun j ↦ ⟨(j - i).val, ZMod.val_lt _⟩
        left_inv := fun k ↦ by
          ext
          simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt]
        right_inv := fun j ↦ by simp }
    exact Fintype.sum_equiv e _ (paperEx319Delta n) fun _ ↦ rfl
  have hzero_ne_one : (0 : ZMod n) ≠ 1 := by
    intro h
    have hval := congrArg ZMod.val h
    let _ : Fact (1 < n) := ⟨by omega⟩
    rw [ZMod.val_zero, ZMod.val_one n] at hval
    omega
  have hsum_zero : (∑ j : ZMod n, paperEx319Delta n j) = 0 := by
    have h0 : paperEx319Delta n 0 = 1 := by simp [paperEx319Delta]
    have h1 : paperEx319Delta n 1 = -1 := by
      simp [paperEx319Delta, hzero_ne_one.symm]
    have hsplit : (∑ j : ZMod n, paperEx319Delta n j) =
        paperEx319Delta n 0 + paperEx319Delta n 1 +
          ∑ j ∈ Finset.univ.erase 0 |>.erase 1, paperEx319Delta n j := by
      rw [← Finset.add_sum_erase Finset.univ (paperEx319Delta n) (Finset.mem_univ (0 : ZMod n)),
        ← Finset.add_sum_erase (Finset.univ.erase 0) (paperEx319Delta n)
          (Finset.mem_erase.mpr ⟨hzero_ne_one.symm, Finset.mem_univ 1⟩)]
      ring
    have hrest : (∑ j ∈ (Finset.univ.erase 0).erase 1, paperEx319Delta n j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [paperEx319Delta, hj0, hj1]
    rw [hsplit, h0, h1, hrest]
    ring
  rw [hsum_eq, hsum_zero, addRight_zero]

/-- For every `n ≥ 3`, the paper's verbatim Example 3.20 assignment
`B_r(s r^i) = (A_o(a^{n - 1 - i}))⁻¹` violates `DihedralCotranslationConds` for the valid
`C_n` cotranslation generator `paperEx319CounterexA n` (Section 3.1, Example 3.20, line 699). -/
theorem not_dihedralCotranslationConds_paperEx319 (n : ℕ) (hn : 3 ≤ n) :
    ¬ @DihedralCotranslationConds n ⟨by omega⟩ ((ℝ × ℤ) ≃ₜ (ℝ × ℤ)) _
      (paperEx319MapBr (paperEx319CounterexA n)) (ex319MapBs (n := n)) := by
  let _ : NeZero n := ⟨by omega⟩
  intro hCond
  have hrel := congrArg (fun e : (ℝ × ℤ) ≃ₜ (ℝ × ℤ) ↦ (e ((0 : ℝ), (0 : ℤ))).1)
    (hCond.rel_sr_r 0)
  let _ : Fact (1 < n) := ⟨by omega⟩
  have heven0 : Even (0 : ℤ) := by decide
  have hodd1 : ¬ Even (-1 : ℤ) := by decide
  have h01 : (0 + 1 : ZMod n) = 1 := zero_add 1
  have hr0 : (paperEx319MapBr (paperEx319CounterexA n) (.r 0)) ((0 : ℝ), (0 : ℤ)) = (1, 0) := by
    dsimp only [paperEx319MapBr]
    simp [heven0, paperEx319CounterexA, paperEx319Delta]
  have hs1 : (ex319MapBs (n := n) (.r 1)) ((1 : ℝ), (0 : ℤ)) = (1, -1) := by
    simp
  have hval1 : (1 : ZMod n).val = 1 := ZMod.val_one n
  have hsub : n - 1 - (1 : ZMod n).val = n - 2 := by rw [hval1]; omega
  have hne0 : ((n - 2 : ℕ) : ZMod n) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hval
    omega
  have hge1 : 1 ≤
      (paperEx319MapBr (paperEx319CounterexA n) (.sr (1 : ZMod n)) ((1 : ℝ), (-1 : ℤ))).1 := by
    dsimp only [paperEx319MapBr]
    rw [hsub, Homeomorph.inv_apply, oddFiberHomeo_symm_apply]
    simp only [hodd1]
    dsimp only [paperEx319CounterexA, toAdd_ofAdd]
    have hsymm : ∀ d x : ℝ, (Homeomorph.addRight d).symm x = x - d := fun d x ↦ by
      change x + (-d) = x - d; ring
    rw [hsymm]
    dsimp only [paperEx319Delta]
    by_cases hz : ((n - 2 : ℕ) : ZMod n) = 0
    · exact absurd hz hne0
    · simp only [hz, ↓reduceIte]
      split_ifs <;> linarith
  have hs0 : ∀ p : ℝ × ℤ, (ex319MapBs (n := n) (.sr 0) p).1 = p.1 := fun p ↦ by
    simp
  simp only [Homeomorph.mul_apply, h01, hr0, hs1, hs0, Homeomorph.one_apply] at hrel
  linarith

end Erratum319

end Papers.arxiv_2406_16887
