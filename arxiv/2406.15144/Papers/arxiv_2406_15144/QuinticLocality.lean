module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Sergej Parkhomenko,
   "Conformal bootstrap and Heterotic string Gepner models", arXiv:2406.15144 (v1),
   https://arxiv.org/abs/2406.15144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15144.QuinticSpectrum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quintic Gepner Model `(3)^5`: Full Vertex Realization and Pairwise Mutual Locality

Formalizes the complete vertex-operator realization, physicality, `(Loc)` locality, and pairwise
mutual locality across the quintic massless matter spectrum (`version_14.tex:870–975`) of
Alexander Belavin and Sergej Parkhomenko, *"Conformal bootstrap and Heterotic string Gepner
models"* (`arXiv:2406.15144v1`), under standard Lean axioms.

## Main declarations
- `QuinticMatterIndex`: unified family index over all five massless quintic sectors (`(7.27)`
  `27` highest weight, `101 × 10` `\bar{27}` weights, `305` untwisted singlets `(7.305)`, `5`
  twisted descendant singlets `(7.5)`, and `20` twisted primary singlets `(7.20)`).
- `quinticMatterSeedLeft`, `quinticMatterRight`, `quinticMatterTwist`, `quinticMatterBetaShift`,
  and `quinticMatterLeft`: realization of every physical vertex via `twistLeftShift` and
  `betaSpan` shifts from repaired `InQuasiDiagonalClass` seeds, bridged via
  `N2MinimalModelLabel.fieldIdent` to minimal-weight physical labels.
- `quinticMatter_seed_inQuasiDiagonalClass`, `quinticMatter_loc`, `quinticMatter_physical`,
  `quintic_spectrum_mutuallyLocalFull`, and `quintic_spectrum_joint_nonvacuity`: simultaneous
  verification of left `N = 1` consistency, `LeftGSO`, right gauge consistency, `RightGSO`,
  `(Loc)`, masslessness (`Δ_L = Δ_R = 1`), pairwise `MutuallyLocalFull` across all `432+`
  states, and explicit `E_6` spinor `16`-partner realization (`right_27_spinorPartner_physical`).
-/

public section

namespace Papers.arxiv_2406_15144

open TauCeti.IntegralLattice Superconformal

/-! ### 1. Minimal-Model Labels and Lattice Helpers for the Quintic Sectors -/

section QuinticLabels

/-- Minimal-weight NS chiral primary label `(2, 2, 0)` of the `27` highest weight (`(7.27)`). -/
def quintic27PhysLabel (i : Fin 5) : N2MinimalModelLabel (quinticLevels i) :=
  N2MinimalModelLabel.chiral (quinticLevels i) 2 (by rw [quinticLevels_apply]; decide)

/-- Field-identified representative `(1, 7, 2) = (2, 2, 0).fieldIdent` used in the `w = 2 γ₀`
vertex construction of `(7.27)`. -/
def quintic27IdentLabel (i : Fin 5) : N2MinimalModelLabel (quinticLevels i) :=
  (quintic27PhysLabel i).fieldIdent

/-- Physical chiral primary label `(l_i, l_i, 0)` for the `\bar{27}` sector. -/
def quintic27BarLabel (l : Fin 5 → Fin 4) (i : Fin 5) :
    N2MinimalModelLabel (quinticLevels i) :=
  N2MinimalModelLabel.chiral (quinticLevels i) (l i).1 (by rw [quinticLevels_apply]; omega)

/-- Physical NS descendant label `(l_i, l_i, 2 δ_{i,j})` for `(7.305)`. -/
def quintic305Label (l : Fin 5 → Fin 4) (j i : Fin 5) :
    N2MinimalModelLabel (quinticLevels i) where
  l := (l i).1
  q := (l i).1
  s := if i = j then 2 else 0
  l_le := by rw [quinticLevels_apply]; omega
  parity := by
    split_ifs
    · exact ⟨(l i).1 + 1, by ring⟩
    · exact ⟨(l i).1, by ring⟩

/-- Physical NS descendant label `(1, 1, 2 δ_{i,j})` for `(7.5)`. -/
def quintic5Label (j i : Fin 5) : N2MinimalModelLabel (quinticLevels i) where
  l := 1
  q := 1
  s := if i = j then 2 else 0
  l_le := by rw [quinticLevels_apply]; decide
  parity := by split_ifs <;> decide

/-- Seed minimal-model label for the `20` twisted primary singlets `(7.20)`, carrying the
field-identified label `(0, -2, -2)` at `i₀`, `(2, 0, 0)` at `i₂`, and `(1, -1, 0)` elsewhere. -/
def quintic20SeedLabel (i₀ i₂ i : Fin 5) : N2MinimalModelLabel (quinticLevels i) :=
  if i = i₀ then
    { l := 0, q := -2, s := -2, l_le := Nat.zero_le _, parity := by decide }
  else if i = i₂ then
    { l := 2, q := 0, s := 0, l_le := by rw [quinticLevels_apply]; decide, parity := by decide }
  else
    N2MinimalModelLabel.antiChiral (quinticLevels i) 1 (by rw [quinticLevels_apply]; decide)

/-- Minimal-weight NS primary label for `(7.20)` with `(3, 3, 0)` at `i₀`, `(2, 0, 0)` at `i₂`,
and `(1, -1, 0)` elsewhere. -/
def quintic20PhysLabel (i₀ i₂ i : Fin 5) : N2MinimalModelLabel (quinticLevels i) :=
  if i = i₀ then
    { l := 3, q := 3, s := 0, l_le := by rw [quinticLevels_apply], parity := by decide }
  else if i = i₂ then
    { l := 2, q := 0, s := 0, l_le := by rw [quinticLevels_apply]; decide, parity := by decide }
  else
    N2MinimalModelLabel.antiChiral (quinticLevels i) 1 (by rw [quinticLevels_apply]; decide)

@[simp]
theorem quintic27IdentLabel_q (i : Fin 5) : (quintic27IdentLabel i).q = 7 := by
  simp [quintic27IdentLabel, quintic27PhysLabel, quinticLevels_apply]

@[simp]
theorem quintic27IdentLabel_s (i : Fin 5) : (quintic27IdentLabel i).s = 2 := by
  simp [quintic27IdentLabel, quintic27PhysLabel]

@[simp]
theorem quintic27IdentLabel_charge (i : Fin 5) :
    (quintic27IdentLabel i).charge = 2 / 5 := by
  rw [quintic27IdentLabel, N2MinimalModelLabel.charge_fieldIdent, quintic27PhysLabel,
    N2MinimalModelLabel.charge_chiral, quinticLevels_apply]
  norm_num

@[simp]
theorem quintic305Label_q (l : Fin 5 → Fin 4) (j i : Fin 5) :
    (quintic305Label l j i).q = (l i).1 := by rfl

@[simp]
theorem quintic305Label_s (l : Fin 5 → Fin 4) (j i : Fin 5) :
    (quintic305Label l j i).s = if i = j then 2 else 0 := by rfl

@[simp]
theorem quintic5Label_q (j i : Fin 5) : (quintic5Label j i).q = 1 := by rfl

@[simp]
theorem quintic5Label_s (j i : Fin 5) :
    (quintic5Label j i).s = if i = j then 2 else 0 := by rfl

/-- At `i₀`, `fieldIdent` carries `quintic20SeedLabel` to `quintic20PhysLabel`, while matching
every other coordinate identically. -/
theorem quintic20SeedLabel_fieldIdent_eq_phys {i₀ i₂ : Fin 5} (hne : i₀ ≠ i₂) (i : Fin 5) :
    (if i = i₀ then (quintic20SeedLabel i₀ i₂ i).fieldIdent else quintic20SeedLabel i₀ i₂ i) =
      quintic20PhysLabel i₀ i₂ i := by
  by_cases h0 : i = i₀
  · subst h0
    ext <;> simp [quintic20SeedLabel, quintic20PhysLabel, quinticLevels_apply]
  · by_cases h2 : i = i₂
    · subst h2
      simp [quintic20SeedLabel, quintic20PhysLabel, hne.symm]
    · simp [quintic20SeedLabel, quintic20PhysLabel, h0, h2]

private theorem neg_checkerboardVector_two_isD2Vector :
    IsD2Vector (-checkerboardVector 2) := by
  have hlast : (⊤ : Fin 2) = 1 := rfl
  rw [isD2Vector_def, checkerboardLattice_carrier, mem_checkerboardCarrier_iff]
  refine ⟨fun a ↦ ?_, -1, ?_⟩
  · fin_cases a <;>
      [exact ⟨0, by simp [checkerboardVector_apply, hlast]⟩;
       exact ⟨-2, by simp [checkerboardVector_apply, hlast]; norm_num⟩]
  · simp [checkerboardVector_apply, hlast]
    norm_num

private theorem pm_single_isD5Vector (α : Fin 5) (sgn : Bool) :
    IsD5Vector (if sgn then Pi.single α 1 else -Pi.single α 1) := by
  have hlast : (⊤ : Fin 5) = 4 := rfl
  rw [isD5Vector_def, checkerboardLattice_carrier, mem_checkerboardCarrier_iff]
  cases sgn
  · refine ⟨fun β ↦ ⟨(if β = α then -1 else 0) - (if β = 4 then 1 else 0), ?_⟩, -1, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.neg_apply, Pi.single_apply,
        checkerboardVector_apply, hlast]
      split_ifs <;> norm_num
    · fin_cases α <;> simp [checkerboardVector_apply, hlast] <;> norm_num
  · refine ⟨fun β ↦ ⟨(if β = α then 1 else 0) - (if β = 4 then 1 else 0), ?_⟩, 0, ?_⟩
    · simp only [↓reduceIte, Pi.sub_apply, Pi.single_apply, checkerboardVector_apply, hlast]
      split_ifs <;> norm_num
    · fin_cases α <;> simp [checkerboardVector_apply, hlast]

private theorem rightGaugeWeight_pm_single (α : Fin 5) (sgn : Bool) :
    rightGaugeWeight 0 (if sgn then Pi.single α 1 else -Pi.single α 1) = 1 / 2 := by
  rw [rightGaugeWeight_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  cases sgn <;> fin_cases α <;> simp [Fin.sum_univ_five]

private theorem inFundamentalRange_quintic27Phys (i : Fin 5) :
    (quintic27PhysLabel i).InFundamentalRange :=
  N2MinimalModelLabel.chiral_inFundamentalRange _ _ _

private theorem inFundamentalRange_quintic27Bar (l : Fin 5 → Fin 4) (i : Fin 5) :
    (quintic27BarLabel l i).InFundamentalRange :=
  N2MinimalModelLabel.chiral_inFundamentalRange _ _ _

private theorem inFundamentalRange_quintic305 {l : Fin 5 → Fin 4} {j : Fin 5}
    (hj : 0 < (l j).1) (i : Fin 5) : (quintic305Label l j i).InFundamentalRange := by
  rw [N2MinimalModelLabel.inFundamentalRange_iff]
  dsimp [quintic305Label]
  split_ifs with hij
  · subst hij
    rw [abs_le]
    have hlt := (l i).2
    omega
  · simp

private theorem inFundamentalRange_quintic5 (j i : Fin 5) :
    (quintic5Label j i).InFundamentalRange := by
  rw [N2MinimalModelLabel.inFundamentalRange_iff]
  dsimp [quintic5Label]
  split_ifs <;> norm_num

private theorem inFundamentalRange_quintic20Seed (i₀ i₂ i : Fin 5) :
    (quintic20SeedLabel i₀ i₂ i).InFundamentalRange := by
  rw [quintic20SeedLabel]
  split_ifs
  · rw [N2MinimalModelLabel.inFundamentalRange_iff]; norm_num
  · rw [N2MinimalModelLabel.inFundamentalRange_iff]; norm_num
  · exact N2MinimalModelLabel.antiChiral_inFundamentalRange _ _ _

private theorem inFundamentalRange_quintic20Phys (i₀ i₂ i : Fin 5) :
    (quintic20PhysLabel i₀ i₂ i).InFundamentalRange := by
  rw [quintic20PhysLabel]
  split_ifs
  · rw [N2MinimalModelLabel.inFundamentalRange_iff]; norm_num
  · rw [N2MinimalModelLabel.inFundamentalRange_iff]; norm_num
  · exact N2MinimalModelLabel.antiChiral_inFundamentalRange _ _ _

end QuinticLabels

/-! ### 2. Complete Quintic Massless Spectrum and Pairwise Mutual Locality -/

section QuinticMutualLocality

/-- Complete index over all five massless matter sectors of the quintic Gepner model `(3)^5`:
1. `twentySeven`: `1` multiplet (`(7.27)`),
2. `twentySevenBar`: `101 × 10` `\bar{27}` weights,
3. `singlet305`: `305` untwisted singlets (`(7.305)`),
4. `singlet5`: `5` twisted descendant singlets (`(7.5)`),
5. `singlet20`: `20` twisted `N = 2` primary singlets (`(7.20)`). -/
inductive QuinticMatterIndex
  /-- The unique `27` multiplet in `w = 2 γ₀` (`(7.27)`). -/
  | twentySeven
  /-- The `101 × 10` `\bar{27}` weights `(l, ±e_α)` in `w = 0`. -/
  | twentySevenBar (l : Fin 5 → Fin 4) (hl : l ∈ quinticChiralFinset) (α : Fin 5) (sgn : Bool)
  /-- The `305` untwisted `G^-_{j,-1/2}` singlets `(l, j)` (`(7.305)`). -/
  | singlet305 (l : Fin 5 → Fin 4) (hl : l ∈ quinticChiralFinset) (j : Fin 5) (hj : 0 < (l j).1)
  /-- The `5` twisted `G^-_{j,-1/2}` singlets in `w = γ₀` (`(7.5)`). -/
  | singlet5 (j : Fin 5)
  /-- The `20` twisted primary singlets in `w = γ₀` (`(7.20)`). -/
  | singlet20 (i₀ i₂ : Fin 5) (hne : i₀ ≠ i₂)
  deriving DecidableEq

/-- Quasi-diagonal seed left vector before orbifold twist and `β`-shift. -/
def quinticMatterSeedLeft : QuinticMatterIndex → LeftVec
  | .twentySeven =>
      LeftVec.ofLabels quinticLevels (-1) (checkerboardVector 2) quintic27IdentLabel
  | .twentySevenBar l _ _ _ =>
      leftChiralScalarVec quinticLevels (fun i ↦ (l i).1)
        (fun i ↦ by rw [quinticLevels_apply]; omega)
  | .singlet305 l _ j _ =>
      LeftVec.ofLabels quinticLevels (-1) (-checkerboardVector 2) (quintic305Label l j)
  | .singlet5 j =>
      LeftVec.ofLabels quinticLevels (-1) (-checkerboardVector 2) (quintic5Label j)
  | .singlet20 i₀ i₂ _ =>
      LeftVec.ofLabels quinticLevels (-1) (checkerboardVector 2) (quintic20SeedLabel i₀ i₂)

/-- Right-moving charge/weight vector realizing each quintic matter sector. -/
def quinticMatterRight : QuinticMatterIndex → RightVec
  | .twentySeven =>
      RightVec.ofLabels quinticLevels 0 0 quintic27IdentLabel
  | .twentySevenBar l _ α sgn =>
      RightVec.ofLabels quinticLevels 0 (if sgn then Pi.single α 1 else -Pi.single α 1)
        (quintic27BarLabel l)
  | .singlet305 l _ j _ =>
      RightVec.ofLabels quinticLevels 0 0 (quintic305Label l j)
  | .singlet5 j =>
      RightVec.ofLabels quinticLevels 0 0 (quintic5Label j)
  | .singlet20 i₀ i₂ _ =>
      RightVec.ofLabels quinticLevels 0 0 (quintic20SeedLabel i₀ i₂)

/-- Orbifold twist vector `w` in the minimal admissible group `{n γ₀}` for each sector. -/
def quinticMatterTwist : QuinticMatterIndex → Fin 5 → ℤ
  | .twentySeven => 2 • quinticGen
  | .twentySevenBar _ _ _ _ => 0
  | .singlet305 _ _ _ _ => 0
  | .singlet5 _ => quinticGen
  | .singlet20 _ _ _ => -quinticGen

/-- `betaSpan` shift carrying each twisted quasi-diagonal seed to its canonical `s_L = 0` scalar
representative. -/
def quinticMatterBetaShift : QuinticMatterIndex → LeftVec
  | .twentySeven => -2 • beta0 + beta1
  | .twentySevenBar _ _ _ _ => 0
  | .singlet305 _ _ j _ => beta2 - betaCompact j
  | .singlet5 j => beta2 - betaCompact j
  | .singlet20 i₀ _ _ => betaCompact i₀ - beta2

/-- Complete left-moving vertex vector `seed + twistLeftShift w + β_shift` for each quintic
matter state. -/
def quinticMatterLeft (x : QuinticMatterIndex) : LeftVec :=
  quinticMatterSeedLeft x + twistLeftShift (quinticMatterTwist x) + quinticMatterBetaShift x

/-- Explicit normal-form formulas showing that `quinticMatterLeft` lands on the canonical massless
chiral/anti-chiral scalar vertices of `(7.27)`, `\bar{27}`, `(7.305)`, `(7.5)`, and `(7.20)`. -/
theorem quinticMatterLeft_eq (x : QuinticMatterIndex) :
    match x with
    | .twentySeven =>
        quinticMatterLeft x =
          leftChiralScalarVec quinticLevels (fun _ ↦ 1)
            (by intro i; rw [quinticLevels_apply]; decide)
    | .twentySevenBar l _ _ _ =>
        quinticMatterLeft x =
          leftChiralScalarVec quinticLevels (fun i ↦ (l i).1)
            (fun i ↦ by rw [quinticLevels_apply]; omega)
    | .singlet305 l _ _ _ =>
        quinticMatterLeft x =
          leftChiralScalarVec quinticLevels (fun i ↦ (l i).1)
            (fun i ↦ by rw [quinticLevels_apply]; omega)
    | .singlet5 _ =>
        quinticMatterLeft x =
          leftAntiChiralScalarVec quinticLevels (fun _ ↦ 1)
            (by intro i; rw [quinticLevels_apply]; decide)
    | .singlet20 i₀ i₂ _ =>
        quinticMatterLeft x =
          leftChiralScalarVec quinticLevels (fun i ↦ (mkTwentiesL i₀ i₂ i).1)
            (fun i ↦ by rw [quinticLevels_apply]; omega) := by
  have hlast : (⊤ : Fin 2) = 1 := rfl
  cases x with
  | twentySeven =>
      ext a
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
      · fin_cases a <;>
          simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist,
            quinticMatterBetaShift, checkerboardVector_apply, hlast]
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
  | twentySevenBar l hl α sgn =>
      ext i <;>
        simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
  | singlet305 l hl j hj =>
      ext i
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
      · fin_cases i <;>
          simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist,
            quinticMatterBetaShift, checkerboardVector_apply, hlast]
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
  | singlet5 j =>
      ext i
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
      · fin_cases i <;>
          simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist,
            quinticMatterBetaShift, checkerboardVector_apply, hlast]
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
  | singlet20 i₀ i₂ hne =>
      ext i
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
      · fin_cases i <;>
          simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist,
            quinticMatterBetaShift, checkerboardVector_apply, hlast]
      · rw [leftChiralScalarVec_qL, mkTwentiesL_apply]
        by_cases h0 : i = i₀
        · simp [h0, quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist,
            quinticMatterBetaShift, quintic20SeedLabel]
        · by_cases h2 : i = i₂
          · simp [h2, hne.symm, quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist,
              quinticMatterBetaShift, quintic20SeedLabel]
          · simp [h0, h2, quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist,
              quinticMatterBetaShift, quintic20SeedLabel]
      · simp [quinticMatterLeft, quinticMatterSeedLeft, quinticMatterTwist, quinticMatterBetaShift]
        by_cases h0 : i = i₀
        · simp [h0, quintic20SeedLabel]
        · by_cases h2 : i = i₂
          · simp [h2, hne.symm, quintic20SeedLabel]
          · simp [h0, h2, quintic20SeedLabel]

/-- Every `quinticMatterBetaShift x` lies in `betaSpan`. -/
theorem quinticMatterBetaShift_mem_betaSpan (x : QuinticMatterIndex) :
    quinticMatterBetaShift x ∈ betaSpan := by
  have hb0 : beta0 ∈ betaSpan := by simpa using betaAll_mem_betaSpan 0
  have hb1 : beta1 ∈ betaSpan := by
    have h := betaAll_mem_betaSpan (0 : Fin 7).succ
    rwa [betaAll_succ, betaConstraint_zero] at h
  have hb2 : beta2 ∈ betaSpan := by
    have h := betaAll_mem_betaSpan (1 : Fin 7).succ
    rwa [betaAll_succ, betaConstraint_one] at h
  have hbc : ∀ a : Fin 5, betaCompact a ∈ betaSpan := fun a ↦ by
    have h := betaAll_mem_betaSpan (⟨a.1 + 2, by omega⟩ : Fin 7).succ
    rwa [betaAll_succ, betaConstraint_add_two] at h
  cases x with
  | twentySeven =>
      exact Submodule.add_mem _ (Submodule.smul_mem _ (-2) hb0) hb1
  | twentySevenBar =>
      exact Submodule.zero_mem _
  | singlet305 _ _ j _ =>
      exact Submodule.sub_mem _ hb2 (hbc j)
  | singlet5 j =>
      exact Submodule.sub_mem _ hb2 (hbc j)
  | singlet20 i₀ _ _ =>
      exact Submodule.sub_mem _ (hbc i₀) hb2

/-- Every twist vector `quinticMatterTwist x` lies in the minimal admissible group generated by
`{quinticGen}`. -/
theorem quinticMatterTwist_mem_orbifoldGroup (x : QuinticMatterIndex) :
    twistZModHom quinticLevels (quinticMatterTwist x) ∈
      orbifoldGroupOfGenerators quinticLevels {quinticGen} := by
  cases x with
  | twentySeven => exact zsmul_quinticGen_mem_orbifoldGroup 2
  | twentySevenBar =>
      rw [quinticMatterTwist, map_zero]
      exact AddSubgroup.zero_mem _
  | singlet305 =>
      rw [quinticMatterTwist, map_zero]
      exact AddSubgroup.zero_mem _
  | singlet5 => simpa [quinticMatterTwist] using zsmul_quinticGen_mem_orbifoldGroup 1
  | singlet20 => simpa [quinticMatterTwist] using zsmul_quinticGen_mem_orbifoldGroup (-1)

/-- Every seed pair `(quinticMatterSeedLeft x, quinticMatterRight x)` belongs to its repaired
`QuasiDiagonalClass` (`.zeroV` for `\bar{27}` and `.v0` for the other four families). -/
theorem quinticMatter_seed_inQuasiDiagonalClass (x : QuinticMatterIndex) :
    match x with
    | .twentySevenBar _ _ _ _ =>
        InQuasiDiagonalClass .zeroV quinticLevels (quinticMatterSeedLeft x) (quinticMatterRight x)
    | _ =>
        InQuasiDiagonalClass .v0 quinticLevels (quinticMatterSeedLeft x)
          (quinticMatterRight x) := by
  have hlast : (⊤ : Fin 2) = 1 := rfl
  have hlast5 : (⊤ : Fin 5) = 4 := rfl
  have hd2vec : IsD2Vector (checkerboardVector 2) := by
    rw [isD2Vector_def, sub_self]; exact zero_mem _
  have hn1_vec : ∀ (μ : LeftVec), μ.q = -1 → μ.lam = checkerboardVector 2 →
      (∀ i : Fin 5, Even (μ.sL i)) → SatisfiesLeftN1Consistency quinticLevels μ := by
    intro μ hq hlam hs
    rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
    refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ?_⟩
    · simp [hq, hlam, checkerboardVector_apply, hlast]
    · simp [hq, hlam, checkerboardVector_apply, hlast]; norm_num
    · obtain ⟨t, ht⟩ := hs i
      refine ⟨1 + t, ?_⟩
      simp [hq, ht]
  have hn1_negVec : ∀ (μ : LeftVec), μ.q = -1 → μ.lam = -checkerboardVector 2 →
      (∀ i : Fin 5, Even (μ.sL i)) → SatisfiesLeftN1Consistency quinticLevels μ := by
    intro μ hq hlam hs
    rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
    refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩, fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ?_⟩
    · simp [hq, hlam, checkerboardVector_apply, hlast]
    · simp [hq, hlam, checkerboardVector_apply, hlast]
    · obtain ⟨t, ht⟩ := hs i
      refine ⟨1 + t, ?_⟩
      simp [hq, ht]
  cases x with
  | twentySeven =>
      dsimp only
      rw [inQuasiDiagonalClass_def]
      refine ⟨hn1_vec _ (by simp [quinticMatterSeedLeft]) (by simp [quinticMatterSeedLeft])
          (fun _ ↦ by simp [quinticMatterSeedLeft]), ?_,
        (satisfiesRightGaugeConsistency_def _).mpr (by
          simp only [quinticMatterRight, RightVec.ofLabels_eta, RightVec.ofLabels_lamR]
          exact ⟨zero_mem _, zero_mem _⟩), ?_,
        (isQuasiDiagonalSeed_def _ _).mpr
          ⟨funext fun i ↦ by simp [quinticMatterSeedLeft, quinticMatterRight],
           funext fun i ↦ by simp [quinticMatterSeedLeft, quinticMatterRight]⟩,
        by simp [quinticMatterSeedLeft],
        by simp [quinticMatterSeedLeft, hd2vec],
        by simp only [quinticMatterRight, RightVec.ofLabels_lamR, isD5Zero_def]; exact zero_mem _⟩
      · rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, quinticMatterSeedLeft,
          LeftVec.leftQ_ofLabels]
        refine ⟨0, ?_⟩
        simp only [LeftVec.ofLabels_q, LeftVec.ofLabels_lam, checkerboardVector_apply, hlast,
          Fin.ext_iff, Fin.val_zero, Fin.val_one, quintic27IdentLabel_charge, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      · rw [rightGSO_iff, quinticMatterRight, RightVec.rightQ_ofLabels]
        simp only [RightVec.ofLabels_lamR, map_zero, LinearMap.zero_apply, zero_add,
          quintic27IdentLabel_charge, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        exact ⟨1, by norm_num⟩
  | twentySevenBar l hl α sgn =>
      have hsum : ∑ i : Fin 5, ((l i).1 : ℚ) / (3 + 2) = 1 := by
        have hr := (mem_quinticChiralFinset_iff l).mp hl
        rw [← Finset.sum_div]
        have hq : ((∑ i : Fin 5, (l i).1 : ℕ) : ℚ) = 5 := by exact_mod_cast hr
        push_cast at hq
        rw [hq]; norm_num
      have h1 : ∑ i : Fin 5, ((l i).1 : ℚ) / ((quinticLevels i : ℚ) + 2) = 1 := by
        simpa [quinticLevels_apply] using hsum
      have hV := pm_single_isD5Vector α sgn
      dsimp only
      rw [inQuasiDiagonalClass_def]
      refine ⟨satisfiesLeftN1Consistency_leftChiralScalarVec _, leftGSO_leftChiralScalarVec _ h1,
        (satisfiesRightGaugeConsistency_def _).mpr (by
          simp only [quinticMatterRight, RightVec.ofLabels_eta, RightVec.ofLabels_lamR]
          exact ⟨zero_mem _, isD5Vector_mem_dual hV⟩),
        ?_, (isQuasiDiagonalSeed_def _ _).mpr ⟨
          funext fun i ↦ by
            simp [quinticMatterSeedLeft, quinticMatterRight, quintic27BarLabel],
          funext fun i ↦ by
            simp [quinticMatterSeedLeft, quinticMatterRight, quintic27BarLabel]⟩,
        leftChiralScalarVec_q _ _ _,
        by simp only [quinticMatterSeedLeft, leftChiralScalarVec_lam, isD2Zero_def]
           exact zero_mem _,
        by simp only [quinticMatterRight, RightVec.ofLabels_lamR]; exact hV⟩
      rw [rightGSO_iff, quinticMatterRight, RightVec.ofLabels_lamR, RightVec.rightQ_ofLabels,
        checkerboardLattice_form_apply]
      have hch : ∑ i : Fin 5, (quintic27BarLabel l i).charge = 1 := by
        simpa [quintic27BarLabel, N2MinimalModelLabel.charge_chiral] using h1
      rw [hch]
      have hspin : ∀ x : Fin 5, checkerboardSpinor 5 x = 1 / 2 := checkerboardSpinor_apply
      simp_rw [hspin, ← Finset.sum_mul]
      cases sgn
      · refine ⟨0, ?_⟩
        simp
      · refine ⟨1, ?_⟩
        simp; norm_num
  | singlet305 l hl j hj =>
      have hsum : ∑ i : Fin 5, ((l i).1 : ℚ) / 5 = 1 := (mem_quinticChiralFinset_iff_rat l).mp hl
      have hq : (quinticMatterSeedLeft (.singlet305 l hl j hj)).leftQ quinticLevels = 0 := by
        simp [quinticMatterSeedLeft, LeftVec.leftQ_ofLabels, N2MinimalModelLabel.charge_def,
          quintic305Label, quinticLevels_apply, show (3 : ℚ) + 2 = 5 by norm_num, hsum,
          apply_ite (fun t : ℚ ↦ t / 2), Finset.sum_ite_eq']
      dsimp only
      rw [inQuasiDiagonalClass_def]
      refine ⟨hn1_negVec _ (by simp [quinticMatterSeedLeft]) (by simp [quinticMatterSeedLeft])
          (fun i ↦ by
            simp only [quinticMatterSeedLeft, LeftVec.ofLabels_sL, quintic305Label_s]
            split_ifs <;> decide), ?_,
        (satisfiesRightGaugeConsistency_def _).mpr (by
          simp only [quinticMatterRight, RightVec.ofLabels_eta, RightVec.ofLabels_lamR]
          exact ⟨zero_mem _, zero_mem _⟩), ?_,
        (isQuasiDiagonalSeed_def _ _).mpr
          ⟨funext fun i ↦ by simp [quinticMatterSeedLeft, quinticMatterRight],
           funext fun i ↦ by simp [quinticMatterSeedLeft, quinticMatterRight]⟩,
        by simp [quinticMatterSeedLeft],
        by simp [quinticMatterSeedLeft, neg_checkerboardVector_two_isD2Vector],
        by simp only [quinticMatterRight, RightVec.ofLabels_lamR, isD5Zero_def]; exact zero_mem _⟩
      · rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, hq]
        refine ⟨0, ?_⟩
        simp only [quinticMatterSeedLeft, LeftVec.ofLabels_q, LeftVec.ofLabels_lam, Pi.neg_apply,
          checkerboardVector_apply, hlast, Fin.ext_iff, Fin.val_zero, Fin.val_one]
        norm_num
      · rw [rightGSO_iff, quinticMatterRight, RightVec.rightQ_ofLabels]
        have hrq : ∑ i : Fin 5, (quintic305Label l j i).charge = 0 := by
          simpa [quinticMatterSeedLeft, LeftVec.leftQ_ofLabels] using hq
        simp only [RightVec.ofLabels_lamR, map_zero, LinearMap.zero_apply, hrq]
        exact ⟨0, by norm_num⟩
  | singlet5 j =>
      have hq : (quinticMatterSeedLeft (.singlet5 j)).leftQ quinticLevels = 0 := by
        simp [quinticMatterSeedLeft, LeftVec.leftQ_ofLabels, N2MinimalModelLabel.charge_def,
          quintic5Label, quinticLevels_apply, show (3 : ℚ) + 2 = 5 by norm_num,
          apply_ite (fun t : ℚ ↦ t / 2), Finset.sum_ite_eq']
      dsimp only
      rw [inQuasiDiagonalClass_def]
      refine ⟨hn1_negVec _ (by simp [quinticMatterSeedLeft]) (by simp [quinticMatterSeedLeft])
          (fun i ↦ by
            simp only [quinticMatterSeedLeft, LeftVec.ofLabels_sL, quintic5Label_s]
            split_ifs <;> decide), ?_,
        (satisfiesRightGaugeConsistency_def _).mpr (by
          simp only [quinticMatterRight, RightVec.ofLabels_eta, RightVec.ofLabels_lamR]
          exact ⟨zero_mem _, zero_mem _⟩), ?_,
        (isQuasiDiagonalSeed_def _ _).mpr
          ⟨funext fun i ↦ by simp [quinticMatterSeedLeft, quinticMatterRight],
           funext fun i ↦ by simp [quinticMatterSeedLeft, quinticMatterRight]⟩,
        by simp [quinticMatterSeedLeft],
        by simp [quinticMatterSeedLeft, neg_checkerboardVector_two_isD2Vector],
        by simp only [quinticMatterRight, RightVec.ofLabels_lamR, isD5Zero_def]; exact zero_mem _⟩
      · rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, hq]
        refine ⟨0, ?_⟩
        simp only [quinticMatterSeedLeft, LeftVec.ofLabels_q, LeftVec.ofLabels_lam, Pi.neg_apply,
          checkerboardVector_apply, hlast, Fin.ext_iff, Fin.val_zero, Fin.val_one]
        norm_num
      · rw [rightGSO_iff, quinticMatterRight, RightVec.rightQ_ofLabels]
        have hrq : ∑ i : Fin 5, (quintic5Label j i).charge = 0 := by
          simpa [quinticMatterSeedLeft, LeftVec.leftQ_ofLabels] using hq
        simp only [RightVec.ofLabels_lamR, map_zero, LinearMap.zero_apply, hrq]
        exact ⟨0, by norm_num⟩
  | singlet20 i₀ i₂ hne =>
      have hq : (quinticMatterSeedLeft (.singlet20 i₀ i₂ hne)).leftQ quinticLevels = 0 := by
        simp only [quinticMatterSeedLeft, LeftVec.leftQ_ofLabels]
        have heq : ∀ i : Fin 5, (quintic20SeedLabel i₀ i₂ i).charge =
            (if i = i₀ then (3 / 5 : ℚ) else if i = i₂ then 0 else -(1 / 5)) := fun i ↦ by
          dsimp [quintic20SeedLabel]
          by_cases h0 : i = i₀
          · simp [h0, N2MinimalModelLabel.charge_def, quinticLevels_apply]; norm_num
          · by_cases h2 : i = i₂
            · simp [h2, hne.symm, N2MinimalModelLabel.charge_def, quinticLevels_apply]
            · simp [h0, h2, N2MinimalModelLabel.charge_antiChiral, quinticLevels_apply]; norm_num
        simp_rw [heq]
        have hsum : ∑ i ∈ (Finset.univ.erase i₀).erase i₂, (-(1 / 5 : ℚ)) = -(3 / 5) := by
          rw [Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          norm_num
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
        have h0_val :
            (if i₀ = i₀ then (3 / 5 : ℚ) else if i₀ = i₂ then 0 else -(1 / 5)) = 3 / 5 := by
          simp
        have h2_val : (if i₂ = i₀ then (3 / 5 : ℚ) else if i₂ = i₂ then 0 else -(1 / 5)) = 0 := by
          simp [hne.symm]
        have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₂,
              (if i = i₀ then (3 / 5 : ℚ) else if i = i₂ then 0 else -(1 / 5)) = -(3 / 5) := by
          rw [← hsum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hi0, hi2]
        rw [h0_val, h2_val, hrest]
        norm_num
      dsimp only
      rw [inQuasiDiagonalClass_def]
      refine ⟨hn1_vec _ (by simp [quinticMatterSeedLeft]) (by simp [quinticMatterSeedLeft])
          (fun i ↦ by
            simp only [quinticMatterSeedLeft, LeftVec.ofLabels_sL, quintic20SeedLabel]
            split_ifs <;> simp [N2MinimalModelLabel.antiChiral_s]),
        ?_, (satisfiesRightGaugeConsistency_def _).mpr (by
          simp only [quinticMatterRight, RightVec.ofLabels_eta, RightVec.ofLabels_lamR]
          exact ⟨zero_mem _, zero_mem _⟩), ?_,
        (isQuasiDiagonalSeed_def _ _).mpr
          ⟨funext fun i ↦ by simp [quinticMatterSeedLeft, quinticMatterRight],
           funext fun i ↦ by simp [quinticMatterSeedLeft, quinticMatterRight]⟩,
        by simp [quinticMatterSeedLeft],
        by simp [quinticMatterSeedLeft, hd2vec],
        by simp only [quinticMatterRight, RightVec.ofLabels_lamR, isD5Zero_def]; exact zero_mem _⟩
      · rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, hq]
        refine ⟨1, ?_⟩
        simp only [quinticMatterSeedLeft, LeftVec.ofLabels_q, LeftVec.ofLabels_lam,
          checkerboardVector_apply, hlast, Fin.ext_iff, Fin.val_zero, Fin.val_one]
        norm_num
      · rw [rightGSO_iff, quinticMatterRight, RightVec.rightQ_ofLabels]
        have hrq : ∑ i : Fin 5, (quintic20SeedLabel i₀ i₂ i).charge = 0 := by
          simpa [quinticMatterSeedLeft, LeftVec.leftQ_ofLabels] using hq
        simp only [RightVec.ofLabels_lamR, map_zero, LinearMap.zero_apply, hrq]
        exact ⟨0, by norm_num⟩

/-- Every quintic matter state satisfies the orbifold mutual-locality equation `(Loc)` with
respect to `{quinticGen}`. -/
theorem quinticMatter_loc (x : QuinticMatterIndex) :
    SatisfiesOrbifoldLocality quinticLevels {quinticGen} (quinticMatterRight x).qR
      (quinticMatterTwist x) := by
  rw [satisfiesOrbifoldLocality_def]
  intro γ hγ
  rw [Finset.mem_singleton.mp hγ]
  cases x with
  | twentySeven =>
      refine ⟨5, ?_⟩
      simp [quinticMatterRight, quinticMatterTwist, quinticLevels_apply]
      norm_num
  | twentySevenBar l hl _ _ =>
      refine ⟨1, ?_⟩
      simpa [quinticMatterRight, quinticMatterTwist, quinticLevels_apply,
        quintic27BarLabel, N2MinimalModelLabel.chiral_q,
        show (3 : ℚ) + 2 = 5 by norm_num] using (mem_quinticChiralFinset_iff_rat l).mp hl
  | singlet305 l hl j hj =>
      refine ⟨1, ?_⟩
      simpa [quinticMatterRight, quinticMatterTwist, quinticLevels_apply,
        show (3 : ℚ) + 2 = 5 by norm_num] using (mem_quinticChiralFinset_iff_rat l).mp hl
  | singlet5 j =>
      refine ⟨0, ?_⟩
      simp [quinticMatterRight, quinticMatterTwist]
  | singlet20 i₀ i₂ hne =>
      refine ⟨0, ?_⟩
      have hterm : ∀ i : Fin 5,
          ((quinticGen i : ℚ) *
            (((quinticMatterRight (.singlet20 i₀ i₂ hne)).qR i : ℚ) -
              (quinticMatterTwist (.singlet20 i₀ i₂ hne) i : ℚ)) /
            ((quinticLevels i : ℚ) + 2)) =
            if i = i₀ then -(1 / 5 : ℚ) else if i = i₂ then (1 / 5 : ℚ) else 0 := fun i ↦ by
        simp only [quinticMatterRight, quinticMatterTwist, quinticLevels_apply, quinticGen_apply,
          RightVec.ofLabels_qR, quintic20SeedLabel, Pi.neg_apply, Int.cast_one, Int.cast_neg,
          one_mul]
        by_cases h0 : i = i₀
        · simp [h0]; norm_num
        · by_cases h2 : i = i₂
          · simp [h2, hne.symm]; norm_num
          · simp [h0, h2]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      have h0_val : (if i₀ = i₀ then -(1 / 5 : ℚ) else if i₀ = i₂ then 1 / 5 else 0) = -(1 / 5) :=
        by simp
      have h2_val : (if i₂ = i₀ then -(1 / 5 : ℚ) else if i₂ = i₂ then 1 / 5 else 0) = 1 / 5 :=
        by simp [hne.symm]
      have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₂,
            (if i = i₀ then -(1 / 5 : ℚ) else if i = i₂ then 1 / 5 else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [hi0, hi2]
      rw [h0_val, h2_val, hrest]
      norm_num

/-- **Physicality and masslessness of all quintic matter vertices**: every state indexed by
`QuinticMatterIndex` satisfies diagonal `N = 1` consistency, `LeftGSO`, right gauge consistency,
`RightGSO`, `leftWeight = 1`, and physical right weight `rightWeight = 1`. -/
theorem quinticMatter_physical (x : QuinticMatterIndex) :
    SatisfiesLeftN1Consistency quinticLevels (quinticMatterLeft x) ∧
    LeftGSO quinticLevels (quinticMatterLeft x) ∧
    SatisfiesRightGaugeConsistency (quinticMatterRight x) ∧
    RightGSO quinticLevels (quinticMatterRight x) ∧
    (match x with
      | .twentySeven =>
          leftWeight (quinticMatterLeft x).q (quinticMatterLeft x).lam
            (∑ i : Fin 5, (N2MinimalModelLabel.chiral (quinticLevels i) 1
              (by rw [quinticLevels_apply]; decide)).weight) = 1 ∧
          rightWeight 0 0 (∑ i : Fin 5, (quintic27PhysLabel i).weight) = 1
      | .twentySevenBar l _ α sgn =>
          leftWeight (quinticMatterLeft x).q (quinticMatterLeft x).lam
            (∑ i : Fin 5, (quintic27BarLabel l i).weight) = 1 ∧
          rightWeight 0 (if sgn then Pi.single α 1 else -Pi.single α 1)
            (∑ i : Fin 5, (quintic27BarLabel l i).weight) = 1
      | .singlet305 l _ j _ =>
          leftWeight (quinticMatterLeft x).q (quinticMatterLeft x).lam
            (∑ i : Fin 5, (quintic27BarLabel l i).weight) = 1 ∧
          rightWeight 0 0 (∑ i : Fin 5, (quintic305Label l j i).weight) = 1
      | .singlet5 j =>
          leftWeight (quinticMatterLeft x).q (quinticMatterLeft x).lam
            (∑ i : Fin 5, (N2MinimalModelLabel.antiChiral (quinticLevels i) 1
              (by rw [quinticLevels_apply]; decide)).weight) = 1 ∧
          rightWeight 0 0 (∑ i : Fin 5, (quintic5Label j i).weight) = 1
      | .singlet20 i₀ i₂ _ =>
          leftWeight (quinticMatterLeft x).q (quinticMatterLeft x).lam
            (∑ i : Fin 5, (N2MinimalModelLabel.chiral (quinticLevels i) (mkTwentiesL i₀ i₂ i).1
              (by rw [quinticLevels_apply]; omega)).weight) = 1 ∧
          rightWeight 0 0 (∑ i : Fin 5, (quintic20PhysLabel i₀ i₂ i).weight) = 1) := by
  have hseed := quinticMatter_seed_inQuasiDiagonalClass x
  have hβ := quinticMatterBetaShift_mem_betaSpan x
  have hw := quinticMatterTwist_mem_orbifoldGroup x
  have hadm : ∀ γ ∈ ({quinticGen} : Finset (Fin 5 → ℤ)), IsAdmissibleTwist quinticLevels γ := by
    intro γ hγ
    rw [Finset.mem_singleton.mp hγ]
    exact quinticGen_isAdmissible
  have hcore :
      SatisfiesLeftN1Consistency quinticLevels (quinticMatterLeft x) ∧
      LeftGSO quinticLevels (quinticMatterLeft x) ∧
      SatisfiesRightGaugeConsistency (quinticMatterRight x) ∧
      RightGSO quinticLevels (quinticMatterRight x) := by
    cases x with
    | twentySevenBar l hl α sgn =>
        dsimp only at hseed
        rw [inQuasiDiagonalClass_def] at hseed
        refine ⟨satisfiesLeftN1Consistency_twistLeftShift_add_betaSpan _ hseed.1 hβ,
          leftGSO_twistLeftShift_add_betaSpan quinticLevels_isCriticalModel hadm hseed.2.1 hw hβ,
          hseed.2.2.1, hseed.2.2.2.1⟩
    | _ =>
        dsimp only at hseed
        rw [inQuasiDiagonalClass_def] at hseed
        refine ⟨satisfiesLeftN1Consistency_twistLeftShift_add_betaSpan _ hseed.1 hβ,
          leftGSO_twistLeftShift_add_betaSpan quinticLevels_isCriticalModel hadm hseed.2.1 hw hβ,
          hseed.2.2.1, hseed.2.2.2.1⟩
  refine ⟨hcore.1, hcore.2.1, hcore.2.2.1, hcore.2.2.2, ?_⟩
  have hleft := quinticMatterLeft_eq x
  cases x with
  | twentySeven =>
      rw [hleft]
      refine ⟨leftWeight_leftChiralScalarVec _ (by simp [quinticLevels_apply]; norm_num), ?_⟩
      rw [rightWeight_def, rightGaugeWeight_def]
      simp [quintic27PhysLabel, N2MinimalModelLabel.weight_chiral, quinticLevels_apply]
      norm_num
  | twentySevenBar l hl α sgn =>
      have h1 : ∑ i : Fin 5, ((l i).1 : ℚ) / ((quinticLevels i : ℚ) + 2) = 1 := by
        simpa [quinticLevels_apply, show (3 : ℚ) + 2 = 5 by norm_num] using
          (mem_quinticChiralFinset_iff_rat l).mp hl
      rw [hleft]
      refine ⟨leftWeight_leftChiralScalarVec _ h1, ?_⟩
      rw [rightWeight_def, rightGaugeWeight_pm_single]
      have hsum : ∑ i : Fin 5, (quintic27BarLabel l i).weight = 1 / 2 := by
        have hr := (mem_quinticChiralFinset_iff l).mp hl
        have hq : ∑ i : Fin 5, ((l i).1 : ℚ) = 5 := by exact_mod_cast hr
        simp only [quintic27BarLabel, N2MinimalModelLabel.weight_chiral, quinticLevels_apply,
          ← Finset.sum_div, hq]
        norm_num
      rw [hsum]; norm_num
  | singlet305 l hl j hj =>
      have h1 : ∑ i : Fin 5, ((l i).1 : ℚ) / ((quinticLevels i : ℚ) + 2) = 1 := by
        simpa [quinticLevels_apply, show (3 : ℚ) + 2 = 5 by norm_num] using
          (mem_quinticChiralFinset_iff_rat l).mp hl
      rw [hleft]
      refine ⟨leftWeight_leftChiralScalarVec _ h1, ?_⟩
      rw [rightWeight_def, rightGaugeWeight_def]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_div, zero_add]
      have hterm : ∀ i : Fin 5, (quintic305Label l j i).weight =
          ((l i).1 : ℚ) / 10 + (if i = j then (1 / 2 : ℚ) else 0) := fun i ↦ by
        rw [N2MinimalModelLabel.weight_def]
        dsimp [quintic305Label]
        rw [quinticLevels_apply]
        split_ifs <;> [push_cast; push_cast] <;> norm_num <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hr : ((∑ i : Fin 5, (l i).1 : ℕ) : ℚ) = 5 := by
        exact_mod_cast (mem_quinticChiralFinset_iff l).mp hl
      push_cast at hr ⊢
      rw [hr]; norm_num
  | singlet5 j =>
      rw [hleft]
      refine ⟨leftWeight_leftAntiChiralScalarVec _ (by simp [quinticLevels_apply]; norm_num), ?_⟩
      rw [rightWeight_def, rightGaugeWeight_def]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_div, zero_add]
      have hterm : ∀ i : Fin 5, (quintic5Label j i).weight =
          (1 / 10 : ℚ) + (if i = j then (1 / 2 : ℚ) else 0) := fun i ↦ by
        rw [N2MinimalModelLabel.weight_def]
        dsimp [quintic5Label]
        rw [quinticLevels_apply]
        split_ifs <;> norm_num
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      norm_num
  | singlet20 i₀ i₂ hne =>
      have hsumL :
          ∑ i : Fin 5, ((mkTwentiesL i₀ i₂ i).1 : ℚ) / ((quinticLevels i : ℚ) + 2) = 1 := by
        have hterm : ∀ i : Fin 5, ((mkTwentiesL i₀ i₂ i).1 : ℚ) =
            if i = i₀ then 0 else if i = i₂ then 2 else 1 := fun i ↦ by
          rw [mkTwentiesL_apply]
          by_cases h0 : i = i₀
          · simp [h0]
          · by_cases h2 : i = i₂
            · simp [h2, hne.symm]
            · simp [h0, h2]
        have hnat : ∑ i : Fin 5, ((mkTwentiesL i₀ i₂ i).1 : ℚ) = 5 := by
          simp_rw [hterm]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
          have h0v : (if i₀ = i₀ then (0 : ℚ) else if i₀ = i₂ then 2 else 1) = 0 := by simp
          have h2v : (if i₂ = i₀ then (0 : ℚ) else if i₂ = i₂ then 2 else 1) = 2 := by
            simp [hne.symm]
          have hrv : ∑ i ∈ (Finset.univ.erase i₀).erase i₂,
                (if i = i₀ then (0 : ℚ) else if i = i₂ then 2 else 1) = 3 := by
            have hconst : ∑ i ∈ (Finset.univ.erase i₀).erase i₂,
                (if i = i₀ then (0 : ℚ) else if i = i₂ then 2 else 1) =
                ∑ _ ∈ (Finset.univ.erase i₀).erase i₂, (1 : ℚ) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
                have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                simp [hi0, hi2]
            rw [hconst, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            norm_num
          rw [h0v, h2v, hrv]; norm_num
        simp only [quinticLevels_apply, ← Finset.sum_div, hnat]
        norm_num
      rw [hleft]
      refine ⟨leftWeight_leftChiralScalarVec _ hsumL, ?_⟩
      rw [rightWeight_def, rightGaugeWeight_def]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, zero_div, zero_add]
      have hterm : ∀ i : Fin 5, (quintic20PhysLabel i₀ i₂ i).weight =
          if i = i₀ then (3 / 10 : ℚ) else if i = i₂ then (4 / 10 : ℚ) else (1 / 10 : ℚ) :=
        fun i ↦ by
          dsimp [quintic20PhysLabel]
          by_cases h0 : i = i₀
          · simp [h0, N2MinimalModelLabel.weight_def, quinticLevels_apply]; norm_num
          · by_cases h2 : i = i₂
            · simp [h2, hne.symm, N2MinimalModelLabel.weight_def, quinticLevels_apply]; norm_num
            · simp [h0, h2, N2MinimalModelLabel.weight_antiChiral, quinticLevels_apply]; norm_num
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
      have h0v : (if i₀ = i₀ then (3 / 10 : ℚ) else if i₀ = i₂ then 4 / 10 else 1 / 10) = 3 / 10 :=
        by simp
      have h2v : (if i₂ = i₀ then (3 / 10 : ℚ) else if i₂ = i₂ then 4 / 10 else 1 / 10) = 4 / 10 :=
        by simp [hne.symm]
      have hrv : ∑ i ∈ (Finset.univ.erase i₀).erase i₂,
            (if i = i₀ then (3 / 10 : ℚ) else if i = i₂ then 4 / 10 else 1 / 10) = 3 / 10 := by
        have hconst : ∑ i ∈ (Finset.univ.erase i₀).erase i₂,
              (if i = i₀ then (3 / 10 : ℚ) else if i = i₂ then 4 / 10 else 1 / 10) =
              ∑ _ ∈ (Finset.univ.erase i₀).erase i₂, (1 / 10 : ℚ) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
            have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [hi0, hi2]
        rw [hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        norm_num
      rw [h0v, h2v, hrv]; norm_num

/-- **Pairwise mutual locality across the entire quintic matter spectrum**: any two physical
vertices in `QuinticMatterIndex` (across all `25` sector pairs `(7.27)`, `\bar{27}`, `(7.305)`,
`(7.5)`, `(7.20)`) are mutually local (`MutuallyLocalFull`). -/
theorem quintic_spectrum_mutuallyLocalFull (x y : QuinticMatterIndex) :
    MutuallyLocalFull quinticLevels (quinticMatterLeft x) (quinticMatterLeft y)
      (quinticMatterRight x) (quinticMatterRight y) := by
  have hadm : ∀ γ ∈ ({quinticGen} : Finset (Fin 5 → ℤ)), IsAdmissibleTwist quinticLevels γ := by
    intro γ hγ
    rw [Finset.mem_singleton.mp hγ]
    exact quinticGen_isAdmissible
  have hseed₁ := quinticMatter_seed_inQuasiDiagonalClass x
  have hseed₂ := quinticMatter_seed_inQuasiDiagonalClass y
  have hloc₀ : MutuallyLocalFull quinticLevels (quinticMatterSeedLeft x)
      (quinticMatterSeedLeft y) (quinticMatterRight x) (quinticMatterRight y) := by
    cases x <;> cases y <;>
      exact mutuallyLocalFull_of_inQuasiDiagonalClass _ _ quinticLevels hseed₁ hseed₂
  have unpack : ∀ z : QuinticMatterIndex,
      SatisfiesLeftN1Consistency quinticLevels (quinticMatterSeedLeft z) ∧
      LeftGSO quinticLevels (quinticMatterSeedLeft z) ∧
      IsQuasiDiagonalSeed (quinticMatterSeedLeft z) (quinticMatterRight z) := fun z ↦ by
    have hz := quinticMatter_seed_inQuasiDiagonalClass z
    cases z <;> dsimp only at hz <;> rw [inQuasiDiagonalClass_def] at hz <;>
      exact ⟨hz.1, hz.2.1, hz.2.2.2.2.1⟩
  exact mutuallyLocalFull_twistLeftShift_add_betaSpan_of_loc quinticLevels_isCriticalModel
    {quinticGen} hadm (unpack x).1 (unpack x).2.1 (unpack y).1 (unpack y).2.1 hloc₀
    (unpack x).2.2 (unpack y).2.2 (quinticMatter_loc x) (quinticMatter_loc y)
    (quinticMatterTwist_mem_orbifoldGroup x) (quinticMatterTwist_mem_orbifoldGroup y)
    (quinticMatterBetaShift_mem_betaSpan x) (quinticMatterBetaShift_mem_betaSpan y)

/-- **Ramond `16`-spinor `E_6` partners of the quintic `(7.27)` multiplet (`version_14.tex:886`)**:
spectral flow of `(quintic27PhysLabel i)` by `+1` paired with any of the `16` cospinor weights
`ωd` (`IsD5CospinorSign ωd`) yields a massless (`rightWeight = 1`) physical right-moving vertex
satisfying gauge consistency and `RightGSO`. -/
theorem right_27_spinorPartner_physical {ωd : Fin 5 → ℚ} (hωd : IsD5CospinorSign ωd) :
    let xR : ∀ i : Fin 5, N2MinimalModelLabel (quinticLevels i) :=
      fun i ↦ (quintic27PhysLabel i).spectralFlow 1
    let μR := RightVec.ofLabels quinticLevels 0 ωd xR
    SatisfiesRightGaugeConsistency μR ∧
    RightGSO quinticLevels μR ∧
    rightWeight 0 ωd (∑ i : Fin 5, (xR i).weight) = 1 ∧
    (∀ i : Fin 5, (xR i).InFundamentalRange) := by
  dsimp only
  have hcos : IsD5Cospinor ωd := isD5Cospinor_of_isD5CospinorSign hωd
  obtain ⟨hvals, m, hm⟩ := (isD5CospinorSign_def ωd).mp hωd
  have hw_sum : ∑ i : Fin 5, ((quintic27PhysLabel i).spectralFlow 1).weight = 3 / 8 := by
    have hterm : ∀ i : Fin 5, ((quintic27PhysLabel i).spectralFlow 1).weight =
        n2MinimalCentralCharge (quinticLevels i) / 24 := fun i ↦
      N2MinimalModelLabel.weight_spectralFlow_chiral_one _ _ _
    simp_rw [hterm, ← Finset.sum_div, ← totalN2CentralCharge_def,
      (isCriticalModel_def quinticLevels).mp quinticLevels_isCriticalModel]
    norm_num
  have hsq : ∑ α : Fin 5, ωd α * ωd α = 5 / 4 := by
    have hterm : ∀ α : Fin 5, ωd α * ωd α = 1 / 4 := fun α ↦ by
      rcases hvals α with h | h <;> rw [h] <;> norm_num
    simp [hterm]; norm_num
  refine ⟨(satisfiesRightGaugeConsistency_def _).mpr ?_, ?_, ?_,
    fun i ↦ (N2MinimalModelLabel.inFundamentalRange_spectralFlow _ _).mpr
      (inFundamentalRange_quintic27Phys i)⟩
  · rw [RightVec.ofLabels_eta, RightVec.ofLabels_lamR]
    exact ⟨zero_mem _, isD5Cospinor_mem_dual hcos⟩
  · rw [rightGSO_iff, RightVec.ofLabels_lamR, RightVec.rightQ_ofLabels,
      checkerboardLattice_form_checkerboardSpinor]
    have hch : ∀ i : Fin 5, ((quintic27PhysLabel i).spectralFlow 1).charge = (1 / 10 : ℚ) :=
      fun i ↦ by
        rw [N2MinimalModelLabel.charge_def, N2MinimalModelLabel.spectralFlow_q,
          N2MinimalModelLabel.spectralFlow_s, quintic27PhysLabel, N2MinimalModelLabel.chiral_q,
          N2MinimalModelLabel.chiral_s, quinticLevels_apply]
        norm_num
    simp_rw [hch, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm]
    refine ⟨m, ?_⟩
    push_cast; ring
  · rw [rightWeight_def, rightGaugeWeight_def, hw_sum, hsq]
    norm_num

/-- **Joint non-vacuity theorem for the quintic heterotic model**: `quinticLevels` is critical,
and there exist explicit physical, `(Loc)`-satisfying representatives in all five matter sectors
(`27`, `\bar{27}`, `(7.305)`, `(7.5)`, `(7.20)`) that are jointly mutually local with one
another. -/
theorem quintic_spectrum_joint_nonvacuity :
    IsCriticalModel quinticLevels ∧
    ∃ (l₀ : Fin 5 → Fin 4) (hl₀ : l₀ ∈ quinticChiralFinset) (hj₀ : 0 < (l₀ 0).1)
      (hne : (0 : Fin 5) ≠ 1),
      let reps : Fin 5 → QuinticMatterIndex := ![
        .twentySeven,
        .twentySevenBar l₀ hl₀ 0 true,
        .singlet305 l₀ hl₀ 0 hj₀,
        .singlet5 0,
        .singlet20 0 1 hne
      ]
      (∀ a : Fin 5,
        SatisfiesLeftN1Consistency quinticLevels (quinticMatterLeft (reps a)) ∧
        LeftGSO quinticLevels (quinticMatterLeft (reps a)) ∧
        SatisfiesRightGaugeConsistency (quinticMatterRight (reps a)) ∧
        RightGSO quinticLevels (quinticMatterRight (reps a)) ∧
        SatisfiesOrbifoldLocality quinticLevels {quinticGen}
          (quinticMatterRight (reps a)).qR (quinticMatterTwist (reps a))) ∧
      (∀ a b : Fin 5,
        MutuallyLocalFull quinticLevels (quinticMatterLeft (reps a)) (quinticMatterLeft (reps b))
          (quinticMatterRight (reps a)) (quinticMatterRight (reps b))) := by
  let l₀ : Fin 5 → Fin 4 := ![1, 1, 1, 1, 1]
  have hl₀ : l₀ ∈ quinticChiralFinset := by
    rw [mem_quinticChiralFinset_iff]
    decide
  have hj₀ : 0 < (l₀ 0).1 := by decide
  have hne : (0 : Fin 5) ≠ 1 := by decide
  refine ⟨quinticLevels_isCriticalModel, l₀, hl₀, hj₀, hne, ?_, ?_⟩
  · intro a
    have hp := quinticMatter_physical (![QuinticMatterIndex.twentySeven,
      QuinticMatterIndex.twentySevenBar l₀ hl₀ 0 true,
      QuinticMatterIndex.singlet305 l₀ hl₀ 0 hj₀,
      QuinticMatterIndex.singlet5 0,
      QuinticMatterIndex.singlet20 0 1 hne] a)
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, quinticMatter_loc _⟩
  · intro a b
    exact quintic_spectrum_mutuallyLocalFull _ _

end QuinticMutualLocality

end Papers.arxiv_2406_15144
