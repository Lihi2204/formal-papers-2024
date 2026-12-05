module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Hartl, Conrad Gstöttner, Bernd Kolar,
   Markus Schöberl, "On the Exact Linearization of Minimally Underactuated Configuration Flat
   Lagrangian Systems in Generalized State Representation", arXiv:2402.05023,
   https://arxiv.org/abs/2402.05023, DOI: https://doi.org/10.1016/j.ifacol.2024.10.176. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05023.AerialManipulatorGenLeftInv

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Generalized Flatness Witness, Generalized LC Instance, and Lemma 1 for Aerial Manipulator

This module packages the generalized differential flatness witness `aerialManipulatorGenFlat`
for the 3-DOF generalized
planar aerial manipulator `aerialManipulatorGenDynamics P`, builds
the `GeneralizedLCSystem` instance `aerialManipulatorGenSystem`, and
identifies `jacFqTilde0 = I₃` and `jacFqTilde2` with the equilibrium Jacobian blocks of
Section 6.1 to specialize Lemma 1 (`aerialManipulator_gen_lem1`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2402_05023.aerialManipulatorGenFlat`
* `Papers.arxiv_2402_05023.aerialManipulatorGenSystem`
* `Papers.arxiv_2402_05023.jacFqTilde0_aerialManipulatorGenSystem`
* `Papers.arxiv_2402_05023.jacFqTilde2_aerialManipulatorGenSystem`
* `Papers.arxiv_2402_05023.aerialManipulator_gen_lem1`

## Source correspondence

Corresponds to `main.tex`:
* Section 5:
  `aerialManipulatorGenSystem`.
* Section 5.1: `aerialManipulatorGenFlat`.
* Section 6 and Section 6.1:
  `jacFqTilde0_aerialManipulatorGenSystem`, `jacFqTilde2_aerialManipulatorGenSystem`,
  `aerialManipulator_gen_lem1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

section GeneralizedFlatnessWitness

private lemma h42 : (![2, 2, 2] : MultiIndex 3) ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma hR1_2 : ![2, 2, 2] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide
private lemma hR1_3 : ![3, 3, 3] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 :=
  fun j ↦ by fin_cases j <;> decide
private lemma h6_4 : (![4, 4, 4] : MultiIndex 3) ≤ ![6, 6, 6] :=
  fun j ↦ by fin_cases j <;> decide
private lemma hR1_add1_le_4 :
    ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) + MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide
private lemma hR1_le_4 : (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1 ≤ ![4, 4, 4] :=
  fun j ↦ by fin_cases j <;> decide

private lemma M_gen_eq (P : AerialManipulatorParams) :
    (![4, 4, 4] : MultiIndex 3) ⊔
      (![4, 4, 4] +
        MultiIndex.const 3 (MultiIndex.natBound (aerialManipulatorGenDynamics P).B : ℤ)) =
      ![6, 6, 6] := by
  have hB : MultiIndex.natBound (aerialManipulatorGenDynamics P).B = 2 := by
    rw [MultiIndex.natBound_def, aerialManipulatorGenDynamics_B]
    simp [Fin.sum_univ_three]
  rw [hB]
  ext j; fin_cases j <;> decide

private lemma prod_tendsto_restrict (m n : ℕ) {l₁ l₂ : ℕ} (h : l₁ ≤ l₂)
    (x₀ : Fin n → ℝ) (seq : ℕ → Fin m → ℝ) :
    Filter.Tendsto (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (l₂ : ℤ)) ↦
      (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le h) p.2))
      (𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m (l₂ : ℤ)) seq))
      (𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m (l₁ : ℤ)) seq)) := by
  have hcont : Continuous (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (l₂ : ℤ)) ↦
      (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le h) p.2)) :=
    continuous_fst.prodMk ((contDiff_jetRestrict le_rfl (MultiIndex.const_nat_le h)).continuous.comp
      continuous_snd)
  have hpt : (x₀, jetRestrict le_rfl (MultiIndex.const_nat_le h)
      (jetOfSeq 0 (MultiIndex.const m (l₂ : ℤ)) seq)) =
      (x₀, jetOfSeq 0 (MultiIndex.const m (l₁ : ℤ)) seq) := by
    rw [jetRestrict_jetOfSeq]
  rw [← hpt]
  exact hcont.continuousAt.tendsto

/-- Smoothness of `aerialManipulatorGenParamState P` at the equilibrium jet `eqJet 0 ![3, 3, 3] ys`
(as a `C^∞` germ on `JetSpace 0 (![4, 4, 4] - MultiIndex.const 3 1)`). -/
theorem aerialManipulatorGenFlat_smooth_paramState (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    ContDiffAt ℝ ∞ (aerialManipulatorGenParamState P)
      (jetOfSeq 0 (![4, 4, 4] - MultiIndex.const 3 1) (eqSeq ys)) :=
  (smooth_aerialManipulatorGenParamState P).contDiffAt
    ((isOpen_aerialManipulatorFlatDom3 P).preimage
      (contDiff_jetRestrict le_rfl hR1_3).continuous |>.mem_nhds (by
        change jetRestrict le_rfl hR1_3 _ ∈ aerialManipulatorFlatDom3 P
        rw [← eqJet_def, jetRestrict_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom3 P ys))

/-- Smoothness of `aerialManipulatorFuTilde P` at the equilibrium jet `eqJet 0 ![4, 4, 4] ys`. -/
theorem aerialManipulatorGenFlat_smooth_paramInput (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    ContDiffAt ℝ ∞ (aerialManipulatorFuTilde P) (jetOfSeq 0 ![4, 4, 4] (eqSeq ys)) :=
  (smooth_aerialManipulatorFuTilde P).contDiffAt ((isOpen_aerialManipulatorFlatDom4 P).mem_nhds
    (by rw [← eqJet_def]; exact eqJet_mem_aerialManipulatorFlatDom4 P ys))

/-- Local ODE compatibility around the equilibrium jet `eqJet 0 _ ys` for
`(aerialManipulatorGenParamState P, aerialManipulatorFuTilde P)` wrt
`aerialManipulatorGenDynamics P`. -/
theorem aerialManipulatorGenFlat_ode_compat (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    let sys := aerialManipulatorGenDynamics P
    let K_B := MultiIndex.natBound sys.B
    let M := (![4, 4, 4] : MultiIndex 3) ⊔ (![4, 4, 4] + MultiIndex.const 3 (K_B : ℤ))
    ∀ᶠ Y in 𝓝 (jetOfSeq 0 M (eqSeq ys)),
      jetTotalDeriv (aerialManipulatorGenParamState P)
        (jetRestrict le_rfl
          (le_trans (Pi.le_def.mpr fun j ↦ by fin_cases j <;> decide)
            (le_sup_left : (![4, 4, 4] : MultiIndex 3) ≤ M)) Y) =
      sys.rhs
        (aerialManipulatorGenParamState P
          (jetRestrict le_rfl
            (le_trans (Pi.le_def.mpr fun j ↦ by fin_cases j <;> decide)
              (le_sup_left : (![4, 4, 4] : MultiIndex 3) ≤ M)) Y))
        (prolongMap (aerialManipulatorFuTilde P) sys.B (MultiIndex.le_const_natBound sys.B)
          (jetRestrict le_rfl le_sup_right Y)) := by
  intro sys _ M
  have hM6 : ![6, 6, 6] ≤ M := le_of_eq (M_gen_eq P).symm
  have hdom_open : IsOpen {Y : JetSpace 0 M |
      jetRestrict le_rfl (h6_4.trans hM6) Y ∈ aerialManipulatorFlatDom4 P} :=
    (isOpen_aerialManipulatorFlatDom4 P).preimage (contDiff_jetRestrict le_rfl _).continuous
  filter_upwards [hdom_open.mem_nhds (by
    change jetRestrict le_rfl (h6_4.trans hM6) _ ∈ aerialManipulatorFlatDom4 P
    rw [← eqJet_def, jetRestrict_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom4 P ys)]
    with Y hY
  exact aerialManipulatorGenFlat_ode_compat_on_dom4 P (Y := jetRestrict le_rfl hM6 Y) hY

/-- Right-inverse property around the equilibrium jet `eqJet 0 _ ys` at every
differentiation order `k`. -/
theorem aerialManipulatorGenFlat_right_inv (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    let sys := aerialManipulatorGenDynamics P
    let hl₀ := aerialManipulatorGenDynamics_B_le_two P
    ∀ k : ℕ,
      let M := (![4, 4, 4] - MultiIndex.const 3 1) ⊔
        (![4, 4, 4] + MultiIndex.const 3 ((2 + k : ℕ) : ℤ)) ⊔ MultiIndex.const 3 (k : ℤ)
      ∀ᶠ Y in 𝓝 (eqJet 0 M ys),
        sysIterDeriv sys hl₀ k (aerialManipulatorGenFlatOutput P)
          (aerialManipulatorGenParamState P
            (jetRestrict le_rfl (le_trans le_sup_left le_sup_left) Y))
          (prolongMap (aerialManipulatorFuTilde P) (MultiIndex.const 3 ((2 + k : ℕ) : ℤ)) le_rfl
            (jetRestrict le_rfl (le_trans le_sup_right le_sup_left) Y)) =
        fun j ↦ Y ⟨j, ⟨k, Nat.cast_nonneg k, by
          have h : MultiIndex.const 3 (k : ℤ) j ≤ M j := le_sup_right
          simpa only [MultiIndex.const_apply] using h⟩⟩ := by
  intro sys hl₀
  have hFx_cd := aerialManipulatorGenFlat_smooth_paramState P ys
  have hFu_cd := aerialManipulatorGenFlat_smooth_paramInput P ys
  have hFu_base : ∀ γ : ℕ, jetIterTotalDeriv γ (aerialManipulatorFuTilde P)
      (jetOfSeq 0 (![4, 4, 4] + MultiIndex.const 3 (γ : ℤ)) (eqSeq ys)) =
      eqSeq (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys)) γ := by
    intro γ; rcases γ with _ | γ
    · rfl
    · rw [← eqJet_def, jetIterTotalDeriv_eqJet_succ]; rfl
  have hode := aerialManipulatorGenFlat_ode_compat P ys
  have hbase : ∀ᶠ Y in 𝓝 (jetOfSeq 0 ((![4, 4, 4] - MultiIndex.const 3 1) ⊔
        (![4, 4, 4] + MultiIndex.const 3 (2 : ℤ)) ⊔ MultiIndex.const 3 0) (eqSeq ys)),
      aerialManipulatorGenFlatOutput P
          (aerialManipulatorGenParamState P
            (jetRestrict le_rfl (le_trans le_sup_left le_sup_left) Y))
          (prolongMap (aerialManipulatorFuTilde P) (MultiIndex.const 3 (2 : ℤ)) le_rfl
            (jetRestrict le_rfl (le_trans le_sup_right le_sup_left) Y)) =
        fun j ↦ Y ⟨j, ⟨0, Nat.cast_nonneg 0, by
          simpa only [MultiIndex.const_apply, Nat.cast_zero] using
            (le_sup_right : MultiIndex.const 3 (0 : ℤ) ≤ _ ) j⟩⟩ := by
    let M0 : MultiIndex 3 := (![4, 4, 4] - MultiIndex.const 3 1) ⊔
      (![4, 4, 4] + MultiIndex.const 3 (2 : ℤ)) ⊔ MultiIndex.const 3 0
    have h2M : ![2, 2, 2] ≤ M0 := fun j ↦ by
      have h1 : (![2, 2, 2] : MultiIndex 3) j ≤
          ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) j := by
        fin_cases j <;> decide
      have h2 : ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 1) ≤ M0 :=
        le_trans le_sup_left le_sup_left
      exact h1.trans (h2 j)
    have hopen : IsOpen {Y : JetSpace 0 M0 |
        jetRestrict le_rfl h2M Y ∈ aerialManipulatorFlatDom2 P} :=
      (isOpen_aerialManipulatorFlatDom2 P).preimage (contDiff_jetRestrict le_rfl h2M).continuous
    filter_upwards [hopen.mem_nhds (by
      change jetRestrict le_rfl h2M _ ∈ aerialManipulatorFlatDom2 P
      rw [← eqJet_def, jetRestrict_eqJet]; exact eqJet_mem_aerialManipulatorFlatDom2 P ys)]
      with Y _
    have hrec := aerialManipulatorFlatOutput_reconstruct P (jetRestrict le_rfl h2M Y)
    have hphi : prolongMap (aerialManipulatorFuTilde P) (MultiIndex.const 3 (2 : ℤ)) le_rfl
        (jetRestrict le_rfl (le_trans le_sup_right le_sup_left) Y)
        ⟨0, ⟨0, by decide, by decide⟩⟩ =
        aerialManipulatorPhi P (jetRestrict le_rfl h2M Y) := rfl
    rw [aerialManipulatorGenFlatOutput_def, hphi]
    ext j; have hj := congr_fun hrec j; fin_cases j <;> exact hj
  exact right_inv_of_ode_compat_and_zero sys hl₀ (Set.mem_univ _)
    (smooth_aerialManipulatorGenFlatOutput P).contDiffAt hFx_cd hFu_cd
    (aerialManipulatorGenParamState_eqJet P ys) hFu_base hode hbase

/-- Equilibrium evaluation of `sysIterDeriv` on `(x₀, uSeq₀)` matching `eqSeq ys`. -/
theorem aerialManipulatorGenFlat_outputMap_base (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (β : ℕ) :
    let sys := aerialManipulatorGenDynamics P
    let hl₀ := aerialManipulatorGenDynamics_B_le_two P
    let x₀ : Fin 6 → ℝ := ![ys 0, ys 1 + P.re, ys 2, 0, 0, 0]
    let uSeq₀ := eqSeq (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys))
    sysIterDeriv sys hl₀ β (aerialManipulatorGenFlatOutput P) x₀
      (jetOfSeq 0 (MultiIndex.const 3 ((2 + β : ℕ) : ℤ)) uSeq₀) = eqSeq ys β := by
  intro sys hl₀ x₀ uSeq₀
  let M := (![4, 4, 4] - MultiIndex.const 3 1) ⊔
    (![4, 4, 4] + MultiIndex.const 3 ((2 + β : ℕ) : ℤ)) ⊔ MultiIndex.const 3 (β : ℤ)
  have hself := (aerialManipulatorGenFlat_right_inv P ys β).self_of_nhds
  have hx : aerialManipulatorGenParamState P
      (jetRestrict le_rfl (le_trans le_sup_left le_sup_left) (eqJet 0 M ys)) = x₀ := by
    rw [jetRestrict_eqJet]; exact aerialManipulatorGenParamState_eqJet P ys
  have hu : prolongMap (aerialManipulatorFuTilde P) (MultiIndex.const 3 ((2 + β : ℕ) : ℤ)) le_rfl
      (jetRestrict le_rfl (le_trans le_sup_right le_sup_left) (eqJet 0 M ys)) =
      jetOfSeq 0 (MultiIndex.const 3 ((2 + β : ℕ) : ℤ)) uSeq₀ := by
    ext ⟨j, ⟨γ, h0, hK⟩⟩
    rw [prolongMap_apply _ _ _ _ j γ (Nat.cast_nonneg γ) hK, jetRestrict_eqJet]
    rcases γ with _ | γ
    · rfl
    · rw [jetRestrict_eqJet, jetIterTotalDeriv_eqJet_succ]; rfl
  rw [hx, hu] at hself
  exact hself.trans (by ext j; rfl)

/-- Local left-inverse state recovery for `(aerialManipulatorGenFlat P ys).paramState`. -/
theorem aerialManipulatorGenFlat_left_inv_state (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    let sys := aerialManipulatorGenDynamics P
    let hl₀ := aerialManipulatorGenDynamics_B_le_two P
    let x₀ : Fin 6 → ℝ := ![ys 0, ys 1 + P.re, ys 2, 0, 0, 0]
    let uSeq₀ := eqSeq (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys))
    let K_R := MultiIndex.natBound (![4, 4, 4] - MultiIndex.const 3 1)
    ∀ᶠ Z in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const 3 ((2 + K_R : ℕ) : ℤ)) uSeq₀),
      aerialManipulatorGenParamState P
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) (![4, 4, 4] - MultiIndex.const 3 1)
          (fun j ↦ by
            have h := le_const_natBound_self (![4, 4, 4] - MultiIndex.const 3 1) j
            dsimp only [K_R]; omega)
          (Nat.le_add_right 2 K_R) Z.1 Z.2) = Z.1 := by
  intro sys hl₀ x₀ uSeq₀ K_R
  have hK_R : K_R = 9 := by
    dsimp only [K_R]; rw [MultiIndex.natBound_def, Fin.sum_univ_three]; decide
  have h4le : 4 ≤ 2 + K_R := by omega
  have h5le : 5 ≤ 2 + K_R := by omega
  have h2 := (prod_tendsto_restrict 3 6 h4le x₀ uSeq₀).eventually
    (aerialManipulatorGenFlat_left_inv_order2 P ys)
  have h3 := (prod_tendsto_restrict 3 6 h5le x₀ uSeq₀).eventually
    (aerialManipulatorGenFlat_left_inv_order3 P ys)
  filter_upwards [h2, h3] with p ⟨_, _, _, hfq⟩ ⟨_, _, hfv⟩
  have hjet2 : jetRestrict le_rfl hR1_2 (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        (![4, 4, 4] - MultiIndex.const 3 1)
        (fun j ↦ by
          have h := le_const_natBound_self (![4, 4, 4] - MultiIndex.const 3 1) j
          dsimp only [K_R]; omega)
        (Nat.le_add_right 2 K_R) p.1 p.2) =
      sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![2, 2, 2]
        (L := 4) (fun j ↦ by fin_cases j <;> decide) (by decide) p.1
        (jetRestrict le_rfl (MultiIndex.const_nat_le h4le) p.2) := by
    ext ⟨j, ⟨β, h0, hM⟩⟩
    rw [jetRestrict_def, sysOutputJet_def, sysOutputJet_def]; dsimp only; rw [jetRestrict_comp]
  have hjet3 : jetRestrict le_rfl hR1_3 (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        (![4, 4, 4] - MultiIndex.const 3 1)
        (fun j ↦ by
          have h := le_const_natBound_self (![4, 4, 4] - MultiIndex.const 3 1) j
          dsimp only [K_R]; omega)
        (Nat.le_add_right 2 K_R) p.1 p.2) =
      sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P) ![3, 3, 3]
        (L := 5) (fun j ↦ by fin_cases j <;> decide) (by decide) p.1
        (jetRestrict le_rfl (MultiIndex.const_nat_le h5le) p.2) := by
    ext ⟨j, ⟨β, h0, hM⟩⟩
    rw [jetRestrict_def, sysOutputJet_def, sysOutputJet_def]; dsimp only; rw [jetRestrict_comp]
  have hfq' : aerialManipulatorFqTilde P
      (jetRestrict le_rfl hR1_2 (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        (![4, 4, 4] - MultiIndex.const 3 1)
        (fun j ↦ by
          have h := le_const_natBound_self (![4, 4, 4] - MultiIndex.const 3 1) j
          dsimp only [K_R]; omega)
        (Nat.le_add_right 2 K_R) p.1 p.2)) = ![p.1 0, p.1 1, p.1 2] := by
    rw [hjet2]; exact hfq
  have hfv' : aerialManipulatorFvTilde P
      (jetRestrict le_rfl hR1_3 (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
        (![4, 4, 4] - MultiIndex.const 3 1)
        (fun j ↦ by
          have h := le_const_natBound_self (![4, 4, 4] - MultiIndex.const 3 1) j
          dsimp only [K_R]; omega)
        (Nat.le_add_right 2 K_R) p.1 p.2)) = ![p.1 3, p.1 4, p.1 5] := by
    rw [hjet3]; exact hfv
  rw [aerialManipulatorGenParamState_def]
  ext i; fin_cases i
  · exact congrFun hfq' 0
  · exact congrFun hfq' 1
  · exact congrFun hfq' 2
  · exact congrFun hfv' 0
  · exact congrFun hfv' 1
  · exact congrFun hfv' 2

/-- Local left-inverse input recovery at all orders `γ` for
`aerialManipulatorFuTilde P`. -/
theorem aerialManipulatorGenFlat_left_inv_input (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (γ : ℕ) :
    let sys := aerialManipulatorGenDynamics P
    let hl₀ := aerialManipulatorGenDynamics_B_le_two P
    let x₀ : Fin 6 → ℝ := ![ys 0, ys 1 + P.re, ys 2, 0, 0, 0]
    let uSeq₀ := eqSeq (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys))
    let K_S := MultiIndex.natBound ((![4, 4, 4] : MultiIndex 3) + MultiIndex.const 3 (γ : ℤ))
    ∀ᶠ Z in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const 3 ((2 + K_S : ℕ) : ℤ)) uSeq₀),
      jetIterTotalDeriv γ (aerialManipulatorFuTilde P)
        (sysOutputJet sys hl₀ (aerialManipulatorGenFlatOutput P)
          ((![4, 4, 4] : MultiIndex 3) + MultiIndex.const 3 (γ : ℤ))
          (fun j ↦ by
            have h := le_const_natBound_self
              ((![4, 4, 4] : MultiIndex 3) + MultiIndex.const 3 (γ : ℤ)) j
            dsimp only [K_S]; omega)
          (Nat.le_add_right 2 K_S) Z.1 Z.2) =
      fun j ↦ Z.2 ⟨j, ⟨γ, Nat.cast_nonneg γ, by
        have hS : 0 ≤ (![4, 4, 4] : MultiIndex 3) j := by fin_cases j <;> decide
        have htoNat : (((![4, 4, 4] : MultiIndex 3) j + (γ : ℤ)).toNat : ℤ) =
            (![4, 4, 4] : MultiIndex 3) j + (γ : ℤ) :=
          Int.toNat_of_nonneg (add_nonneg hS (Int.natCast_nonneg γ))
        have hle : ((![4, 4, 4] : MultiIndex 3) j + (γ : ℤ)).toNat ≤ K_S :=
          Finset.single_le_sum (f := fun r ↦ ((![4, 4, 4] : MultiIndex 3) r + (γ : ℤ)).toNat)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        simp only [MultiIndex.const_apply]; omega⟩⟩ := by
  intro sys hl₀ x₀ uSeq₀ K_S
  have hK_S : MultiIndex.natBound (![4, 4, 4] : MultiIndex 3) = 12 := by
    rw [MultiIndex.natBound_def, Fin.sum_univ_three]; decide
  have h6le : 6 ≤ 2 + MultiIndex.natBound (![4, 4, 4] : MultiIndex 3) := by omega
  have hbase := (prod_tendsto_restrict 3 6 h6le x₀ uSeq₀).eventually
    (aerialManipulatorGenFlat_left_inv_order4 P ys)
  exact left_inv_input_of_zero sys hl₀ (fun j ↦ by fin_cases j <;> decide) (Set.mem_univ _)
    (smooth_aerialManipulatorGenFlatOutput P).contDiffAt
    (aerialManipulatorGenFlat_smooth_paramInput P ys)
    (aerialManipulatorGenFlat_outputMap_base P ys) hbase γ

/-- Differential flatness witness (`GeneralizedFlatOutput`) for the 3-DOF generalized planar
aerial manipulator `aerialManipulatorGenDynamics P` around equilibrium `ys`. -/
@[expose] noncomputable def aerialManipulatorGenFlat (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) : GeneralizedFlatOutput (aerialManipulatorGenDynamics P) where
  x₀ := ![ys 0, ys 1 + P.re, ys 2, 0, 0, 0]
  uSeq₀ := eqSeq (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys))
  ySeq₀ := eqSeq ys
  l₀ := 2
  hB_le := aerialManipulatorGenDynamics_B_le_two P
  outputMap := aerialManipulatorGenFlatOutput P
  R := ![4, 4, 4]
  S := ![4, 4, 4]
  nonneg_R j := by fin_cases j <;> decide
  nonneg_S j := by fin_cases j <;> decide
  paramState := aerialManipulatorGenParamState P
  paramInput := aerialManipulatorFuTilde P
  mem_domain₀ := Set.mem_univ _
  smooth_outputMap := (smooth_aerialManipulatorGenFlatOutput P).contDiffAt
  smooth_paramState := aerialManipulatorGenFlat_smooth_paramState P ys
  smooth_paramInput := aerialManipulatorGenFlat_smooth_paramInput P ys
  paramState_base := aerialManipulatorGenParamState_eqJet P ys
  paramInput_base γ := by
    rcases γ with _ | γ
    · rfl
    · rw [← eqJet_def, jetIterTotalDeriv_eqJet_succ]; rfl
  outputMap_base := aerialManipulatorGenFlat_outputMap_base P ys
  ode_compat := aerialManipulatorGenFlat_ode_compat P ys
  right_inv := aerialManipulatorGenFlat_right_inv P ys
  left_inv_state := aerialManipulatorGenFlat_left_inv_state P ys
  left_inv_input := aerialManipulatorGenFlat_left_inv_input P ys

@[simp] theorem aerialManipulatorGenFlat_x₀ (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenFlat P ys).x₀ = ![ys 0, ys 1 + P.re, ys 2, 0, 0, 0] := rfl

@[simp] theorem aerialManipulatorGenFlat_uSeq₀ (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenFlat P ys).uSeq₀ =
      eqSeq (aerialManipulatorFuTilde P (eqJet 0 ![4, 4, 4] ys)) := rfl

@[simp] theorem aerialManipulatorGenFlat_ySeq₀ (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenFlat P ys).ySeq₀ = eqSeq ys := rfl

@[simp] theorem aerialManipulatorGenFlat_l₀ (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenFlat P ys).l₀ = 2 := rfl

@[simp] theorem aerialManipulatorGenFlat_outputMap (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenFlat P ys).outputMap = aerialManipulatorGenFlatOutput P := rfl

@[simp] theorem aerialManipulatorGenFlat_R (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenFlat P ys).R = ![4, 4, 4] := rfl

@[simp] theorem aerialManipulatorGenFlat_S (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenFlat P ys).S = ![4, 4, 4] := rfl

@[simp] theorem aerialManipulatorGenFlat_paramState (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenFlat P ys).paramState = aerialManipulatorGenParamState P := rfl

@[simp] theorem aerialManipulatorGenFlat_paramInput (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenFlat P ys).paramInput = aerialManipulatorFuTilde P := rfl

end GeneralizedFlatnessWitness

section GeneralizedLagrangianSystemInstance

/-- Generalized Lagrangian control system structure (`GeneralizedLCSystem`)
for the planar aerial manipulator around any equilibrium `ys : Fin 3 → ℝ`. -/
@[expose] noncomputable def aerialManipulatorGenSystem (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) :
    GeneralizedLCSystem (aerialManipulatorConfigFlat P ys) ActuationSplit.aerialManipulator where
  hk1 := le_rfl
  hkp := by decide
  sys := aerialManipulatorGenDynamics P
  B_le_two := aerialManipulatorGenDynamics_B_le_two P
  flat := aerialManipulatorGenFlat P ys
  two_le_R j := by rw [aerialManipulatorGenFlat_R]; fin_cases j <;> decide
  R_le_four j := by rw [aerialManipulatorGenFlat_R]; fin_cases j <;> decide
  R_eq := rfl
  ys_eq := rfl
  flatOutput_is_config x U q hq_gen hq_prom := by
    have hq0 : q 0 = x 0 := hq_gen 0
    have hq1 : q 1 = x 1 := hq_gen 1
    have hq2 : q 2 = x 2 := hq_gen 2
    have hq3 : q 3 = U ⟨0, ⟨0, le_rfl, Nat.cast_nonneg _⟩⟩ := hq_prom 0
    let U2 : JetSpace 0 (MultiIndex.const 3 (2 : ℤ)) := U
    have hq3' : q 3 = U2 ⟨0, ⟨0, le_rfl, Nat.cast_nonneg _⟩⟩ := hq3
    change aerialManipulatorGenFlatOutput P x U2 = aerialManipulatorFlatOutput P q
    rw [aerialManipulatorGenFlatOutput_def]
    congr 1; ext i; fin_cases i <;>
      first | exact hq0.symm | exact hq1.symm | exact hq2.symm | exact hq3'.symm
  paramState_q_eq Y Y_q j h := by
    have hR1 : (aerialManipulatorGenFlat P ys).R = ![4, 4, 4] := aerialManipulatorGenFlat_R P ys
    have hR2 : (aerialManipulatorConfigFlat P ys).R = ![4, 4, 4] :=
      aerialManipulatorConfigFlat_R P ys
    have h2Y : ![2, 2, 2] ≤ (aerialManipulatorGenFlat P ys).R - MultiIndex.const (4 - 1) 1 :=
      fun r ↦ by rw [hR1]; fin_cases r <;> decide
    have h2R : ![2, 2, 2] ≤ (aerialManipulatorConfigFlat P ys).R - MultiIndex.const (4 - 1) 2 :=
      fun r ↦ by rw [hR2]; fin_cases r <;> decide
    have hjet : jetRestrict le_rfl h2Y Y = jetRestrict le_rfl h2R Y_q := by
      ext ⟨r, ⟨α, h0, h2⟩⟩
      exact (h r α h0 (h2.trans (h2R r)) (h2.trans (h2Y r))).symm
    have hq_eq : (aerialManipulatorGenFlat P ys).paramState Y
          (Fin.castLT j (by have := j.2; omega)) =
        aerialManipulatorFqTilde P (jetRestrict le_rfl h2Y Y) j := by
      have hps : (aerialManipulatorGenFlat P ys).paramState = aerialManipulatorGenParamState P :=
        aerialManipulatorGenFlat_paramState P ys
      rw [hps]
      change aerialManipulatorGenParamState P (jetRestrict le_rfl (fun r ↦ by rw [hR1]) Y)
          (Fin.castLT j (by have := j.2; omega)) =
        aerialManipulatorFqTilde P (jetRestrict le_rfl h2Y Y) j
      rw [aerialManipulatorGenParamState_def]
      fin_cases j <;> rfl
    have hcq_eq : (aerialManipulatorConfigFlat P ys).Fq Y_q
          (ActuationSplit.aerialManipulator.configEquiv (Sum.inr j)) =
        aerialManipulatorFqTilde P (jetRestrict le_rfl h2R Y_q) j := by
      have hFq : (aerialManipulatorConfigFlat P ys).Fq = aerialManipulatorClassicalFq P :=
        aerialManipulatorConfigFlat_Fq P ys
      rw [hFq]
      change aerialManipulatorClassicalFq P
          (jetRestrict le_rfl (fun r ↦ by rw [hR2]) Y_q)
          (ActuationSplit.aerialManipulator.configEquiv (Sum.inr j)) = _
      rw [aerialManipulatorClassicalFq_eq]
      fin_cases j
      · dsimp; rw [ActuationSplit.aerialManipulator_configEquiv_inr0]; rfl
      · dsimp; rw [ActuationSplit.aerialManipulator_configEquiv_inr1]; rfl
      · dsimp; rw [ActuationSplit.aerialManipulator_configEquiv_inr2]; rfl
    rw [hq_eq, hcq_eq, hjet]
  paramState_v_eq Y Y_v j h := by
    have hR1 : (aerialManipulatorGenFlat P ys).R = ![4, 4, 4] := aerialManipulatorGenFlat_R P ys
    have hR2 : (aerialManipulatorConfigFlat P ys).R = ![4, 4, 4] :=
      aerialManipulatorConfigFlat_R P ys
    have h3Y : ![3, 3, 3] ≤ (aerialManipulatorGenFlat P ys).R - MultiIndex.const (4 - 1) 1 :=
      fun r ↦ by rw [hR1]; fin_cases r <;> decide
    have h3R : ![3, 3, 3] ≤ (aerialManipulatorConfigFlat P ys).R - MultiIndex.const (4 - 1) 1 :=
      fun r ↦ by rw [hR2]; fin_cases r <;> decide
    have hjet : jetRestrict le_rfl h3Y Y = jetRestrict le_rfl h3R Y_v := by
      ext ⟨r, ⟨α, h0, h3⟩⟩
      exact (h r α h0 (h3.trans (h3R r)) (h3.trans (h3Y r))).symm
    have hv_eq : (aerialManipulatorGenFlat P ys).paramState Y ⟨(4 - 1) + j.1, by omega⟩ =
        aerialManipulatorFvTilde P (jetRestrict le_rfl h3Y Y) j := by
      have hps : (aerialManipulatorGenFlat P ys).paramState = aerialManipulatorGenParamState P :=
        aerialManipulatorGenFlat_paramState P ys
      rw [hps]
      change aerialManipulatorGenParamState P (jetRestrict le_rfl (fun r ↦ by rw [hR1]) Y)
          ⟨(4 - 1) + j.1, by omega⟩ =
        aerialManipulatorFvTilde P (jetRestrict le_rfl h3Y Y) j
      rw [aerialManipulatorGenParamState_def]
      fin_cases j <;> rfl
    have hcv_eq : (aerialManipulatorConfigFlat P ys).Fv Y_v
          (ActuationSplit.aerialManipulator.configEquiv (Sum.inr j)) =
        aerialManipulatorFvTilde P (jetRestrict le_rfl h3R Y_v) j := by
      have hFv : (aerialManipulatorConfigFlat P ys).Fv = aerialManipulatorClassicalFv P :=
        aerialManipulatorConfigFlat_Fv P ys
      rw [hFv]
      change aerialManipulatorClassicalFv P
          (jetRestrict le_rfl (fun r ↦ by rw [hR2]) Y_v)
          (ActuationSplit.aerialManipulator.configEquiv (Sum.inr j)) = _
      rw [aerialManipulatorClassicalFv_eq]
      fin_cases j
      · dsimp; rw [ActuationSplit.aerialManipulator_configEquiv_inr0]; rfl
      · dsimp; rw [ActuationSplit.aerialManipulator_configEquiv_inr1]; rfl
      · dsimp; rw [ActuationSplit.aerialManipulator_configEquiv_inr2]; rfl
    rw [hv_eq, hcv_eq, hjet]
  paramInput_promoted_eq Y Y_q i h := by
    have hS4 : (aerialManipulatorGenFlat P ys).S = ![4, 4, 4] := aerialManipulatorGenFlat_S P ys
    have hR2 : (aerialManipulatorConfigFlat P ys).R = ![4, 4, 4] :=
      aerialManipulatorConfigFlat_R P ys
    have h2S : ![2, 2, 2] ≤ (aerialManipulatorGenFlat P ys).S :=
      fun r ↦ by rw [hS4]; fin_cases r <;> decide
    have h2R : ![2, 2, 2] ≤ (aerialManipulatorConfigFlat P ys).R - MultiIndex.const (4 - 1) 2 :=
      fun r ↦ by rw [hR2]; fin_cases r <;> decide
    have hjet : jetRestrict le_rfl h2S Y = jetRestrict le_rfl h2R Y_q := by
      ext ⟨r, ⟨α, h0, h2⟩⟩
      exact (h r α h0 (h2.trans (h2R r)) (h2.trans (h2S r))).symm
    have hpi : (aerialManipulatorGenFlat P ys).paramInput Y
          (ActuationSplit.aerialManipulator.genInputEquiv (Sum.inl 0)) =
        aerialManipulatorPhi P (jetRestrict le_rfl h2S Y) := by
      have hpin : (aerialManipulatorGenFlat P ys).paramInput = aerialManipulatorFuTilde P :=
        aerialManipulatorGenFlat_paramInput P ys
      rw [hpin, ActuationSplit.aerialManipulator_genInputEquiv_inl]
      rfl
    have hcq : (aerialManipulatorConfigFlat P ys).Fq Y_q
          (ActuationSplit.aerialManipulator.configEquiv (Sum.inl 0)) =
        aerialManipulatorPhi P (jetRestrict le_rfl h2R Y_q) := by
      have hFq : (aerialManipulatorConfigFlat P ys).Fq = aerialManipulatorClassicalFq P :=
        aerialManipulatorConfigFlat_Fq P ys
      rw [hFq, ActuationSplit.aerialManipulator_configEquiv_inl]
      change aerialManipulatorClassicalFq P
          (jetRestrict le_rfl (fun r ↦ by rw [hR2]) Y_q) 3 = _
      rw [aerialManipulatorClassicalFq_eq]; rfl
    fin_cases i; dsimp
    have hg0 : ActuationSplit.aerialManipulator.genInputEquiv (Sum.inl (0 : Fin 1)) = 0 :=
      ActuationSplit.aerialManipulator_genInputEquiv_inl
    have hc0 : ActuationSplit.aerialManipulator.configEquiv (Sum.inl (0 : Fin 1)) = 3 :=
      ActuationSplit.aerialManipulator_configEquiv_inl
    change (aerialManipulatorGenFlat P ys).paramInput Y
        (ActuationSplit.aerialManipulator.genInputEquiv (Sum.inl (0 : Fin 1))) =
      (aerialManipulatorConfigFlat P ys).Fq Y_q
        (ActuationSplit.aerialManipulator.configEquiv (Sum.inl (0 : Fin 1)))
    rw [hpi, hcq, hjet]
  paramInput_retained_eq Y Y_u l h := by
    have hS4 : (aerialManipulatorGenFlat P ys).S = ![4, 4, 4] := aerialManipulatorGenFlat_S P ys
    have hR4 : (aerialManipulatorConfigFlat P ys).R = ![4, 4, 4] :=
      aerialManipulatorConfigFlat_R P ys
    have h4S : ![4, 4, 4] ≤ (aerialManipulatorGenFlat P ys).S :=
      fun r ↦ by rw [hS4]
    have h4R : ![4, 4, 4] ≤ (aerialManipulatorConfigFlat P ys).R :=
      fun r ↦ by rw [hR4]
    have hjet : jetRestrict le_rfl h4S Y = jetRestrict le_rfl h4R Y_u := by
      ext ⟨r, ⟨α, h0, h4⟩⟩
      exact (h r α h0 (h4.trans (h4R r)) (h4.trans (h4S r))).symm
    have hpin : (aerialManipulatorGenFlat P ys).paramInput = aerialManipulatorFuTilde P :=
      aerialManipulatorGenFlat_paramInput P ys
    have hFu : (aerialManipulatorConfigFlat P ys).Fu = aerialManipulatorClassicalFu P :=
      aerialManipulatorConfigFlat_Fu P ys
    rw [hpin, hFu]
    have hl1 : aerialManipulatorFuTilde P Y =
        aerialManipulatorFuTilde P (jetRestrict le_rfl h4S Y) := rfl
    have hl2 : aerialManipulatorClassicalFu P Y_u 0 =
        aerialManipulatorFuTilde P (jetRestrict le_rfl h4R Y_u) 1 := by
      change aerialManipulatorClassicalFu P (jetRestrict le_rfl h4R Y_u) 0 = _
      rw [aerialManipulatorClassicalFu_eq]; rfl
    have hl3 : aerialManipulatorClassicalFu P Y_u 1 =
        aerialManipulatorFuTilde P (jetRestrict le_rfl h4R Y_u) 2 := by
      change aerialManipulatorClassicalFu P (jetRestrict le_rfl h4R Y_u) 1 = _
      rw [aerialManipulatorClassicalFu_eq]; rfl
    have hg0 : ActuationSplit.aerialManipulator.genInputEquiv (Sum.inr (0 : Fin (4 - 1 - 1))) =
        1 := ActuationSplit.aerialManipulator_genInputEquiv_inr0
    have hg1 : ActuationSplit.aerialManipulator.genInputEquiv (Sum.inr (1 : Fin (4 - 1 - 1))) =
        2 := ActuationSplit.aerialManipulator_genInputEquiv_inr1
    have hc0 : ActuationSplit.aerialManipulator.classicalInputEquiv
        (Sum.inr (0 : Fin (4 - 1 - 1))) = 0 :=
      ActuationSplit.aerialManipulator_classicalInputEquiv_inr0
    have hc1 : ActuationSplit.aerialManipulator.classicalInputEquiv
        (Sum.inr (1 : Fin (4 - 1 - 1))) = 1 :=
      ActuationSplit.aerialManipulator_classicalInputEquiv_inr1
    fin_cases l
    · dsimp; rw [hg0, hc0, hl1, hl2, hjet]
    · dsimp; rw [hg1, hc1, hl1, hl3, hjet]

@[simp] theorem aerialManipulatorGenSystem_sys (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenSystem P ys).sys = aerialManipulatorGenDynamics P := rfl

@[simp] theorem aerialManipulatorGenSystem_flat (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    (aerialManipulatorGenSystem P ys).flat = aerialManipulatorGenFlat P ys := rfl

private lemma coordJacobian_aerialManipulatorClassicalFq_eqJet (P : AerialManipulatorParams)
    (ys : Fin 3 → ℝ) (j : Fin 3) (idx : JetIdx 0 (![4, 4, 4] - MultiIndex.const 3 2)) :
    AdjointSensitivity.coordJacobian (aerialManipulatorClassicalFq P)
        (eqJet 0 (![4, 4, 4] - MultiIndex.const 3 2) ys) j.castSucc idx =
      if idx.2.1 = 0 then (if j = idx.1 then 1 else 0)
      else if idx.2.1 = 2 ∧ j = 0 then
        if idx.1 = 0 then aerialManipulatorAlpha P (ys 2)
        else if idx.1 = 2 then aerialManipulatorBeta P (ys 2)
        else 0
      else 0 := by
  let hle : ![2, 2, 2] ≤ (![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2 :=
    fun k ↦ by fin_cases k <;> decide
  let πq : JetSpace 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) →L[ℝ]
      JetSpace 0 ![2, 2, 2] :=
    { toFun := jetRestrict le_rfl hle
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (contDiff_jetRestrict le_rfl hle).continuous }
  have hfn : (fun Y ↦ aerialManipulatorClassicalFq P Y j.castSucc) =
      (fun W ↦ aerialManipulatorFqTilde P W j) ∘ πq := funext fun Y ↦ by
    rw [aerialManipulatorClassicalFq_eq]; fin_cases j <;> rfl
  have hf2 := (hasFDerivAt_aerialManipulatorFqTilde_eqJet P ys).differentiableAt
  have hbase : πq (eqJet 0 ((![4, 4, 4] : MultiIndex 3) - MultiIndex.const 3 2) ys) =
      eqJet 0 ![2, 2, 2] ys := rfl
  rw [AdjointSensitivity.coordJacobian_apply, hfn,
    fderiv_comp _ (by rw [hbase]; exact differentiableAt_pi.mp hf2 j) πq.differentiableAt,
    ContinuousLinearMap.comp_apply, πq.fderiv, hbase]
  rcases idx with ⟨r, ⟨α, h0, h2⟩⟩
  have hle2 : (α : ℤ) ≤ 2 := by
    have hr : (![4, 4, 4] : MultiIndex 3) r = 4 := by fin_cases r <;> rfl
    simp only [Pi.sub_apply, MultiIndex.const_apply] at h2; omega
  let idx₂ : JetIdx 0 ![2, 2, 2] :=
    ⟨r, ⟨α, h0, by fin_cases r <;> simpa using hle2⟩⟩
  have hpi : πq (Pi.single ⟨r, ⟨α, h0, h2⟩⟩ (1 : ℝ)) = Pi.single idx₂ (1 : ℝ) := by
    ext ⟨k, ⟨β, h0', h2'⟩⟩
    change (Pi.single ⟨r, ⟨α, h0, h2⟩⟩ (1 : ℝ) : JetSpace 0 _)
        ⟨k, ⟨β, h0', h2'.trans (hle k)⟩⟩ =
      (Pi.single idx₂ (1 : ℝ) : JetSpace 0 ![2, 2, 2]) ⟨k, ⟨β, h0', h2'⟩⟩
    rcases eq_or_ne k r with rfl | hkr
    · rcases eq_or_ne β α with rfl | hβα
      · simp only [idx₂, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (fun h ↦ hβα (congrArg (fun z ↦ z.2.1) h)),
          Pi.single_eq_of_ne (fun h ↦ hβα (congrArg (fun z ↦ z.2.1) h))]
    · rw [Pi.single_eq_of_ne (fun h ↦ hkr (congrArg Sigma.fst h)),
        Pi.single_eq_of_ne (fun h ↦ hkr (congrArg Sigma.fst h))]
  rw [hpi, ← AdjointSensitivity.coordJacobian_apply,
    coordJacobian_aerialManipulatorFqTilde_eqJet]

private lemma coordJacobian_eq_of_R {R₁ R₂ : MultiIndex 3} (hR : R₁ = R₂)
    (F₁ : JetSpace 0 (R₁ - MultiIndex.const 3 2) → Fin 4 → ℝ)
    (F₂ : JetSpace 0 (R₂ - MultiIndex.const 3 2) → Fin 4 → ℝ)
    (y₁ y₂ : Fin 3 → ℝ) (hy : y₁ = y₂) (hF : HEq F₁ F₂) (j : Fin 4)
    (idx₁ : JetIdx 0 (R₁ - MultiIndex.const 3 2))
    (idx₂ : JetIdx 0 (R₂ - MultiIndex.const 3 2))
    (h1 : idx₁.1 = idx₂.1) (h2 : idx₁.2.1 = idx₂.2.1) :
    AdjointSensitivity.coordJacobian F₁ (eqJet 0 (R₁ - MultiIndex.const 3 2) y₁) j idx₁ =
      AdjointSensitivity.coordJacobian F₂ (eqJet 0 (R₂ - MultiIndex.const 3 2) y₂) j idx₂ := by
  subst hR hy
  cases hF
  have hidx : idx₁ = idx₂ := by
    rcases idx₁ with ⟨a, ⟨b, _, _⟩⟩
    rcases idx₂ with ⟨c, ⟨d, _, _⟩⟩
    dsimp only at h1 h2; subst h1 h2; rfl
  subst hidx; rfl

private lemma jacFq0_aerialManipulatorConfigFlat (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (j r : Fin 3) :
    jacFq0 (aerialManipulatorConfigFlat P ys) j.castSucc r =
      aerialManipulatorFqTildeEqJac P ys j (0, r) := by
  have h0R : (0 : ℤ) ≤ ((aerialManipulatorConfigFlat P ys).R - MultiIndex.const (4 - 1) 2) r := by
    rw [aerialManipulatorConfigFlat_R]; fin_cases r <;> decide
  have hR4 : (aerialManipulatorConfigFlat P ys).R = ![4, 4, 4] :=
    aerialManipulatorConfigFlat_R P ys
  have hFq : (aerialManipulatorConfigFlat P ys).Fq = aerialManipulatorClassicalFq P :=
    aerialManipulatorConfigFlat_Fq P ys
  have hys : (aerialManipulatorConfigFlat P ys).ys = ys := aerialManipulatorConfigFlat_ys P ys
  rw [jacFq0_apply]
  have h1 := coordJacobian_eq_of_R hR4 (aerialManipulatorConfigFlat P ys).Fq
    (aerialManipulatorClassicalFq P) (aerialManipulatorConfigFlat P ys).ys ys hys
    (heq_of_eq hFq) j.castSucc ⟨r, ⟨0, le_rfl, h0R⟩⟩
    ⟨r, ⟨0, le_rfl, by fin_cases r <;> decide⟩⟩ rfl rfl
  rw [h1, coordJacobian_aerialManipulatorClassicalFq_eqJet,
    aerialManipulatorFqTildeEqJac_eq_case4, aerialManipulatorFqTildeCase4Matrix_apply]
  fin_cases j <;> fin_cases r <;> simp

private lemma jacFq2_aerialManipulatorConfigFlat (P : AerialManipulatorParams) (ys : Fin 3 → ℝ)
    (j r : Fin 3) :
    jacFq2 (aerialManipulatorConfigFlat P ys) j.castSucc r =
      aerialManipulatorFqTildeEqJac P ys j (2, r) := by
  have h4r : 4 ≤ (aerialManipulatorConfigFlat P ys).R r := by
    rw [aerialManipulatorConfigFlat_R]; fin_cases r <;> decide
  have hR4 : (aerialManipulatorConfigFlat P ys).R = ![4, 4, 4] :=
    aerialManipulatorConfigFlat_R P ys
  have hFq : (aerialManipulatorConfigFlat P ys).Fq = aerialManipulatorClassicalFq P :=
    aerialManipulatorConfigFlat_Fq P ys
  have hys : (aerialManipulatorConfigFlat P ys).ys = ys := aerialManipulatorConfigFlat_ys P ys
  rw [jacFq2_apply, dite_eq_left h4r]
  have h1 := coordJacobian_eq_of_R hR4 (aerialManipulatorConfigFlat P ys).Fq
    (aerialManipulatorClassicalFq P) (aerialManipulatorConfigFlat P ys).ys ys hys
    (heq_of_eq hFq) j.castSucc
    ⟨r, ⟨2, by simp, by
      have hRr : (aerialManipulatorConfigFlat P ys).R r = 4 := by rw [hR4]; fin_cases r <;> rfl
      simp only [Pi.sub_apply, MultiIndex.const_apply]; omega⟩⟩
    ⟨r, ⟨2, by simp, by fin_cases r <;> decide⟩⟩ rfl rfl
  rw [h1, coordJacobian_aerialManipulatorClassicalFq_eqJet,
    aerialManipulatorFqTildeEqJac_eq_case4, aerialManipulatorFqTildeCase4Matrix_apply]
  fin_cases j <;> fin_cases r <;> simp

/-- `jacFqTilde0` of `aerialManipulatorGenSystem P ys` equals `aerialManipulatorJac0 P ys`
(`I₃`). -/
theorem jacFqTilde0_aerialManipulatorGenSystem (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    jacFqTilde0 (aerialManipulatorGenSystem P ys) = aerialManipulatorJac0 P ys := by
  ext j r
  rw [jacFqTilde0_apply, aerialManipulatorJac0_apply]
  have hj : ActuationSplit.aerialManipulator.configEquiv (Sum.inr j) = j.castSucc := by
    fin_cases j
    · exact ActuationSplit.aerialManipulator_configEquiv_inr0
    · exact ActuationSplit.aerialManipulator_configEquiv_inr1
    · exact ActuationSplit.aerialManipulator_configEquiv_inr2
  rw [hj]
  exact jacFq0_aerialManipulatorConfigFlat P ys j r

/-- `jacFqTilde2` of `aerialManipulatorGenSystem P ys` equals the order-2 block of
`aerialManipulatorFqTildeEqJac P ys`. -/
theorem jacFqTilde2_aerialManipulatorGenSystem (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    jacFqTilde2 (aerialManipulatorGenSystem P ys) =
      Matrix.of fun j r ↦ aerialManipulatorFqTildeEqJac P ys j (2, r) := by
  ext j r
  rw [jacFqTilde2_apply, Matrix.of_apply]
  have hj : ActuationSplit.aerialManipulator.configEquiv (Sum.inr j) = j.castSucc := by
    fin_cases j
    · exact ActuationSplit.aerialManipulator_configEquiv_inr0
    · exact ActuationSplit.aerialManipulator_configEquiv_inr1
    · exact ActuationSplit.aerialManipulator_configEquiv_inr2
  rw [hj]
  exact jacFq2_aerialManipulatorConfigFlat P ys j r

/-- Specialization of Lemma 1 / block Jacobian structure to
`aerialManipulatorGenSystem P ys`, verifying `genStateEqJacobian = genStateEqBlockMatrix`,
`jacFqTilde0 = I₃` (rank `3`), and `rank(jacFqTilde2) ≤ 1`. -/
theorem aerialManipulator_gen_lem1 (P : AerialManipulatorParams) (ys : Fin 3 → ℝ) :
    genStateEqJacobian (aerialManipulatorGenSystem P ys) =
      genStateEqBlockMatrix (aerialManipulatorGenSystem P ys) ∧
    (jacFqTilde0 (aerialManipulatorGenSystem P ys)).rank = 3 ∧
    (jacFqTilde2 (aerialManipulatorGenSystem P ys)).rank ≤ 1 := by
  refine ⟨genState_eq_jacobian_block_structure (aerialManipulatorGenSystem P ys), ?_,
    gen_rank_FqTilde2_le_one (aerialManipulatorGenSystem P ys)⟩
  rw [jacFqTilde0_aerialManipulatorGenSystem, aerialManipulatorJac0_rank]

end GeneralizedLagrangianSystemInstance

end Papers.arxiv_2402_05023
