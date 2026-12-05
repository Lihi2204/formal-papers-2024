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

public import Papers.arxiv_2402_05023.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Flatness of Generalized Systems and Quasi-Static Feedback Prolongations

This module develops Section 4 flatness compatibility results, smoothness of iterated system
output jets and total derivatives, and
quasi-static state feedback laws under standard Lean axioms.

## Main declarations

* **Section 4 flatness compatibility**: `Papers.arxiv_2402_05023.IsFlatParamMap`,
  `Papers.arxiv_2402_05023.GeneralizedFlatOutput.def2_iff`,
  `Papers.arxiv_2402_05023.GeneralizedFlatOutput.isFlatParamMap`,
  `Papers.arxiv_2402_05023.GeneralizedFlatOutput.rhs_equilibrium_eq_zero`,
  `Papers.arxiv_2402_05023.GeneralizedFlatOutput.equilibrium_isSolution`.
* **Smoothness of jet derivatives and output prolongations**:
  `Papers.arxiv_2402_05023.contDiffAt_jetTotalDeriv`,
  `Papers.arxiv_2402_05023.contDiffAt_jetIterTotalDeriv`,
  `Papers.arxiv_2402_05023.contDiffAt_prolongMap`,
  `Papers.arxiv_2402_05023.contDiffAt_sysLieDeriv`,
  `Papers.arxiv_2402_05023.contDiffAt_sysIterDeriv`,
  `Papers.arxiv_2402_05023.contDiffAt_sysOutputJet`.
* **Quasi-static feedback and linearizing input-output behavior**:
  `Papers.arxiv_2402_05023.shiftedSeq`,
  `Papers.arxiv_2402_05023.jetSplice_jetOfSeq_shifted`,
  `Papers.arxiv_2402_05023.QuasiStaticFeedback`,
  `Papers.arxiv_2402_05023.prolongFeedback`,
  `Papers.arxiv_2402_05023.QuasiStaticFeedback.IsCompatibleWith`,
  `Papers.arxiv_2402_05023.IsLinearizingFeedback`.

## Source correspondence

Corresponds to `main.tex`:
* Section 4:
  `IsFlatParamMap`, `GeneralizedFlatOutput.def2_iff`,
  `GeneralizedFlatOutput.equilibrium_isSolution`.
* Section 6:
  `QuasiStaticFeedback`, `prolongFeedback`, `IsLinearizingFeedback`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05023

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Section 4 Flatness Trajectory Compatibility and Equilibrium Solutions -/

section Section4Compatibility

lemma le_const_natBound_self {m : ℕ} (M : MultiIndex m) (j : Fin m) :
    M j ≤ (M.natBound : ℤ) := by
  have h := MultiIndex.le_const_natBound M j; simp only [MultiIndex.const_apply] at h ⊢; omega

lemma le_const_natBound_add {m : ℕ} (M : MultiIndex m) (l₀ : ℕ) (j : Fin m) :
    M j ≤ ((l₀ + M.natBound : ℕ) : ℤ) := by
  have h := le_const_natBound_self M j; omega

/-- Local parameterizing-map compatibility predicate corresponding to Definition 1
(`\label{def_2}`, eq. `\label{para_map_def}`): `(Fx, Fu)` parameterizes `(x̃, u)` via
`y_{[0, R - 1]}` and `y_{[0, S]}` and locally inverts `φ` around `(x₀, uSeq₀, ySeq₀)`. -/
def IsFlatParamMap {n m : ℕ} (sys : GeneralizedDynamics n m)
    (x₀ : Fin n → ℝ) (uSeq₀ : ℕ → Fin m → ℝ) (ySeq₀ : ℕ → Fin m → ℝ)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ))
    (φ : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (Fin m → ℝ))
    (R S : MultiIndex m) (hS : 0 ≤ S)
    (Fx : JetSpace 0 (R - MultiIndex.const m 1) → (Fin n → ℝ))
    (Fu : JetSpace 0 S → (Fin m → ℝ)) : Prop :=
  Fx (jetOfSeq 0 (R - MultiIndex.const m 1) ySeq₀) = x₀ ∧
    (∀ γ : ℕ, jetIterTotalDeriv γ Fu (jetOfSeq 0 (S + MultiIndex.const m (γ : ℤ)) ySeq₀) =
      uSeq₀ γ) ∧
    (∀ β : ℕ, sysIterDeriv sys hl₀ β φ x₀
      (jetOfSeq 0 (MultiIndex.const m ((l₀ + β : ℕ) : ℤ)) uSeq₀) = ySeq₀ β) ∧
    (let K_B := MultiIndex.natBound sys.B
     let M := R ⊔ (S + MultiIndex.const m (K_B : ℤ))
     ∀ᶠ Y in 𝓝 (jetOfSeq 0 M ySeq₀),
       jetTotalDeriv Fx (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
         have h : R j ≤ (R ⊔ (S + MultiIndex.const m (MultiIndex.natBound sys.B : ℤ))) j :=
           le_sup_left
         simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega) Y) =
       sys.rhs
         (Fx (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
           have h : R j ≤ (R ⊔ (S + MultiIndex.const m (MultiIndex.natBound sys.B : ℤ))) j :=
             le_sup_left
           simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y))
         (prolongMap Fu sys.B (MultiIndex.le_const_natBound sys.B)
           (jetRestrict le_rfl le_sup_right Y))) ∧
    (∀ k : ℕ,
      let M := (R - MultiIndex.const m 1) ⊔ (S + MultiIndex.const m ((l₀ + k : ℕ) : ℤ)) ⊔
        MultiIndex.const m (k : ℤ)
      ∀ᶠ Y in 𝓝 (jetOfSeq 0 M ySeq₀),
        sysIterDeriv sys hl₀ k φ
          (Fx (jetRestrict le_rfl (le_trans le_sup_left le_sup_left) Y))
          (prolongMap Fu (MultiIndex.const m ((l₀ + k : ℕ) : ℤ)) le_rfl
            (jetRestrict le_rfl (le_trans le_sup_right le_sup_left) Y)) =
        fun j ↦ Y ⟨j, ⟨k, Nat.cast_nonneg k, by
          have h : MultiIndex.const m (k : ℤ) j ≤ M j := le_sup_right
          simpa only [MultiIndex.const_apply] using h⟩⟩) ∧
    (let K_R := MultiIndex.natBound (R - MultiIndex.const m 1)
     ∀ᶠ Z in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m ((l₀ + K_R : ℕ) : ℤ)) uSeq₀),
       Fx (sysOutputJet sys hl₀ φ (R - MultiIndex.const m 1)
         (fun j ↦ by have h := le_const_natBound_self (R - MultiIndex.const m 1) j; omega)
         (Nat.le_add_right l₀ K_R) Z.1 Z.2) = Z.1) ∧
    (∀ γ : ℕ,
      let K_S := MultiIndex.natBound (S + MultiIndex.const m (γ : ℤ))
      ∀ᶠ Z in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m ((l₀ + K_S : ℕ) : ℤ)) uSeq₀),
        jetIterTotalDeriv γ Fu
          (sysOutputJet sys hl₀ φ (S + MultiIndex.const m (γ : ℤ))
            (fun j ↦ by have h := le_const_natBound_self (S + MultiIndex.const m (γ : ℤ)) j; omega)
            (Nat.le_add_right l₀ K_S) Z.1 Z.2) =
        fun j ↦ Z.2 ⟨j, ⟨γ, Nat.cast_nonneg γ, by
          have hSj : 0 ≤ S j := hS j
          have htoNat : ((S j + (γ : ℤ)).toNat : ℤ) = S j + (γ : ℤ) :=
            Int.toNat_of_nonneg (add_nonneg hSj (Int.natCast_nonneg γ))
          have hle : (S j + (γ : ℤ)).toNat ≤ K_S :=
            Finset.single_le_sum (f := fun r ↦ (S r + (γ : ℤ)).toNat)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          simp only [MultiIndex.const_apply]; omega⟩⟩)

/-- Characterization of Definition 1 parameterizing map compatibility for a
`GeneralizedFlatOutput`. -/
theorem GeneralizedFlatOutput.def2_iff {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) :
    IsFlatParamMap sys F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap F.R F.S F.nonneg_S
      F.paramState F.paramInput ↔
    (F.paramState (jetOfSeq 0 (F.R - MultiIndex.const m 1) F.ySeq₀) = F.x₀ ∧
      (∀ γ : ℕ, jetIterTotalDeriv γ F.paramInput
        (jetOfSeq 0 (F.S + MultiIndex.const m (γ : ℤ)) F.ySeq₀) = F.uSeq₀ γ) ∧
      (∀ β : ℕ, sysIterDeriv sys F.hB_le β F.outputMap F.x₀
        (jetOfSeq 0 (MultiIndex.const m ((F.l₀ + β : ℕ) : ℤ)) F.uSeq₀) = F.ySeq₀ β) ∧
      (let K_B := MultiIndex.natBound sys.B
       let M := F.R ⊔ (F.S + MultiIndex.const m (K_B : ℤ))
       ∀ᶠ Y in 𝓝 (jetOfSeq 0 M F.ySeq₀),
         jetTotalDeriv F.paramState (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
           have h : F.R j ≤ (F.R ⊔ (F.S + MultiIndex.const m (MultiIndex.natBound sys.B : ℤ))) j :=
             le_sup_left
           simp only [Pi.add_apply, Pi.sub_apply, MultiIndex.const_apply]; omega) Y) =
         sys.rhs
           (F.paramState (jetRestrict le_rfl (Pi.le_def.mpr fun j ↦ by
             have h : F.R j ≤
                 (F.R ⊔ (F.S + MultiIndex.const m (MultiIndex.natBound sys.B : ℤ))) j :=
               le_sup_left
             simp only [Pi.sub_apply, MultiIndex.const_apply]; omega) Y))
           (prolongMap F.paramInput sys.B (MultiIndex.le_const_natBound sys.B)
             (jetRestrict le_rfl le_sup_right Y))) ∧
      (∀ k : ℕ,
        let M := (F.R - MultiIndex.const m 1) ⊔
          (F.S + MultiIndex.const m ((F.l₀ + k : ℕ) : ℤ)) ⊔ MultiIndex.const m (k : ℤ)
        ∀ᶠ Y in 𝓝 (jetOfSeq 0 M F.ySeq₀),
          sysIterDeriv sys F.hB_le k F.outputMap
            (F.paramState (jetRestrict le_rfl (le_trans le_sup_left le_sup_left) Y))
            (prolongMap F.paramInput (MultiIndex.const m ((F.l₀ + k : ℕ) : ℤ)) le_rfl
              (jetRestrict le_rfl (le_trans le_sup_right le_sup_left) Y)) =
          fun j ↦ Y ⟨j, ⟨k, Nat.cast_nonneg k, by
            have h : MultiIndex.const m (k : ℤ) j ≤ M j := le_sup_right
            simpa only [MultiIndex.const_apply] using h⟩⟩) ∧
      (let K_R := MultiIndex.natBound (F.R - MultiIndex.const m 1)
       ∀ᶠ Z in 𝓝 (F.x₀, jetOfSeq 0 (MultiIndex.const m ((F.l₀ + K_R : ℕ) : ℤ)) F.uSeq₀),
         F.paramState (sysOutputJet sys F.hB_le F.outputMap (F.R - MultiIndex.const m 1)
           (fun j ↦ by have h := le_const_natBound_self (F.R - MultiIndex.const m 1) j; omega)
           (Nat.le_add_right F.l₀ K_R) Z.1 Z.2) = Z.1) ∧
      (∀ γ : ℕ,
        let K_S := MultiIndex.natBound (F.S + MultiIndex.const m (γ : ℤ))
        ∀ᶠ Z in 𝓝 (F.x₀, jetOfSeq 0 (MultiIndex.const m ((F.l₀ + K_S : ℕ) : ℤ)) F.uSeq₀),
          jetIterTotalDeriv γ F.paramInput
            (sysOutputJet sys F.hB_le F.outputMap (F.S + MultiIndex.const m (γ : ℤ))
              (fun j ↦ by
                have h := le_const_natBound_self (F.S + MultiIndex.const m (γ : ℤ)) j; omega)
              (Nat.le_add_right F.l₀ K_S) Z.1 Z.2) =
          fun j ↦ Z.2 ⟨j, ⟨γ, Nat.cast_nonneg γ, by
            have hS : 0 ≤ F.S j := F.nonneg_S j
            have htoNat : ((F.S j + (γ : ℤ)).toNat : ℤ) = F.S j + (γ : ℤ) :=
              Int.toNat_of_nonneg (add_nonneg hS (Int.natCast_nonneg γ))
            have hle : (F.S j + (γ : ℤ)).toNat ≤ K_S :=
              Finset.single_le_sum (f := fun r ↦ (F.S r + (γ : ℤ)).toNat)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            simp only [MultiIndex.const_apply]; omega⟩⟩)) := Iff.rfl

/-- Every `GeneralizedFlatOutput` satisfies `IsFlatParamMap`. -/
theorem GeneralizedFlatOutput.isFlatParamMap {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) :
    IsFlatParamMap sys F.x₀ F.uSeq₀ F.ySeq₀ F.hB_le F.outputMap F.R F.S F.nonneg_S
      F.paramState F.paramInput :=
  ⟨F.paramState_base, F.paramInput_base, F.outputMap_base, F.ode_compat, F.right_inv,
    F.left_inv_state, F.left_inv_input⟩

private lemma uSeq_eq_eqSeq_of_ySeq_eq {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) {ys : Fin m → ℝ} (hy : F.ySeq₀ = eqSeq ys) :
    F.uSeq₀ = eqSeq (F.uSeq₀ 0) := by
  ext γ j
  cases γ with
  | zero => simp [eqSeq_apply]
  | succ k =>
    have hbase := F.paramInput_base (k + 1)
    rw [hy, ← eqJet_def, jetIterTotalDeriv_eqJet_succ] at hbase
    simp [← hbase, eqSeq_apply]

/-- At a constant equilibrium output `ys` (`ySeq₀ = eqSeq ys`), the generalized vector field
vanishes at `(F.x₀, eqJet 0 sys.B (F.uSeq₀ 0))`. -/
theorem GeneralizedFlatOutput.rhs_equilibrium_eq_zero {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) {ys : Fin m → ℝ} (hy : F.ySeq₀ = eqSeq ys) :
    sys.rhs F.x₀ (eqJet 0 sys.B (F.uSeq₀ 0)) = 0 := by
  have hode := F.ode_compat.self_of_nhds
  rw [hy, ← eqJet_def] at hode
  simp only [jetRestrict_eqJet] at hode
  have hx : F.paramState (eqJet 0 (F.R - MultiIndex.const m 1) ys) = F.x₀ := by
    have hb := F.paramState_base; rwa [hy, ← eqJet_def] at hb
  have hu : prolongMap F.paramInput sys.B (MultiIndex.le_const_natBound sys.B)
      (eqJet 0 (F.S + MultiIndex.const m (MultiIndex.natBound sys.B : ℤ)) ys) =
      eqJet 0 sys.B (F.uSeq₀ 0) := by
    ext ⟨j, ⟨α, h0, hB⟩⟩
    rw [prolongMap_apply _ _ _ _ j α (Nat.cast_nonneg α) hB, jetRestrict_eqJet]
    cases α with
    | zero =>
      have hb0 := F.paramInput_base 0
      rw [hy, ← eqJet_def] at hb0
      rw [hb0, eqJet_apply _ _ _ _ _ h0 hB]; rfl
    | succ k =>
      rw [jetIterTotalDeriv_eqJet_succ, Pi.zero_apply, eqJet_apply _ _ _ _ _ h0 hB]; rfl
  rw [jetTotalDeriv_eqJet, hx, hu] at hode
  exact hode.symm

/-- At a constant equilibrium output `ys` (`ySeq₀ = eqSeq ys`), the constant state-input pair
`(fun _ ↦ F.x₀, fun _ ↦ F.uSeq₀ 0)` is a global `GeneralizedDynamics.IsSolution` on `Set.univ`. -/
theorem GeneralizedFlatOutput.equilibrium_isSolution {n m : ℕ} {sys : GeneralizedDynamics n m}
    (F : GeneralizedFlatOutput sys) {ys : Fin m → ℝ} (hy : F.ySeq₀ = eqSeq ys) :
    sys.IsSolution Set.univ (fun _ ↦ F.x₀) (fun _ ↦ F.uSeq₀ 0) := by
  intro t _
  have hjet : jetEval 0 sys.B (fun _ ↦ F.uSeq₀ 0) t = jetOfSeq 0 sys.B F.uSeq₀ := by
    rw [jetEval_const_eq_eqJet, eqJet_def]; congr 1; exact (uSeq_eq_eqSeq_of_ySeq_eq F hy).symm
  refine ⟨by rw [hjet]; exact F.mem_domain₀, ?_⟩
  rw [jetEval_const_eq_eqJet, F.rhs_equilibrium_eq_zero hy]
  exact hasDerivAt_const t F.x₀

end Section4Compatibility

/-! ### 2. Smoothness of Jet Total Derivatives and System Output Jets -/

section SmoothJetCalculus

private lemma eventually_differentiableAt_of_contDiffAt_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀) :
    ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x := by
  obtain ⟨u, hu_nhds, hu_cd⟩ := hf.contDiffOn (m := 1) (by decide) (by decide)
  obtain ⟨V, hVu, hV_open, hx₀V⟩ := mem_nhds_iff.mp hu_nhds
  filter_upwards [hV_open.mem_nhds hx₀V] with x hxV
  exact (hu_cd.contDiffAt (Filter.mem_of_superset (hV_open.mem_nhds hxV) hVu)).differentiableAt
    (by decide)

private lemma contDiffAt_coordJacobian_entry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ)} {z₀ : ι → ℝ} (hF : ContDiffAt ℝ ∞ F z₀) (i : κ) (j : ι) :
    ContDiffAt ℝ ∞ (fun z ↦ AdjointSensitivity.coordJacobian F z i j) z₀ :=
  (((contDiff_apply ℝ (fun _ : κ ↦ ℝ) i).contDiffAt.comp z₀ hF).fderiv_right le_rfl).clm_apply
    contDiffAt_const

lemma contDiffAt_fderiv_uncurry_dir {XIdx UIdx RIdx : Type*}
    [Fintype XIdx] [Fintype UIdx] [Fintype RIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {p₀ : (XIdx → ℝ) × (UIdx → ℝ)}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) p₀) (i : RIdx) (v : (XIdx → ℝ) × (UIdx → ℝ)) :
    ContDiffAt ℝ ∞
      (fun p : (XIdx → ℝ) × (UIdx → ℝ) ↦ fderiv ℝ (Function.uncurry g) p v i) p₀ := by
  have hi : ContDiffAt ℝ ∞ (fun p : (XIdx → ℝ) × (UIdx → ℝ) ↦ g p.1 p.2 i) p₀ :=
    (contDiff_apply ℝ (fun _ : RIdx ↦ ℝ) i).contDiffAt.comp p₀ hg
  refine ((hi.fderiv_right le_rfl).clm_apply (contDiffAt_const (c := v))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_differentiableAt_of_contDiffAt_one hg] with p hp
  have hp' : ∀ r, DifferentiableAt ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ g q.1 q.2 r) p :=
    fun r ↦ differentiableAt_pi.mp hp r
  change (fderiv ℝ (fun q : (XIdx → ℝ) × (UIdx → ℝ) ↦ g q.1 q.2) p) v i = _
  rw [fderiv_pi hp']; rfl

private lemma contDiffAt_partialJacX_entry {XIdx UIdx RIdx : Type*}
    [Fintype XIdx] [Fintype UIdx] [Fintype RIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {p₀ : (XIdx → ℝ) × (UIdx → ℝ)}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) p₀) (i : RIdx) (k : XIdx) :
    ContDiffAt ℝ ∞ (fun p : (XIdx → ℝ) × (UIdx → ℝ) ↦ AdjointSensitivity.partialJacX g p.1 p.2 i k)
      p₀ := by
  classical
  refine (contDiffAt_fderiv_uncurry_dir hg i (Pi.single k 1, 0)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_differentiableAt_of_contDiffAt_one hg] with p hp
  have hvec := congr_fun (AdjointSensitivity.fderiv_uncurry_vec hp (Pi.single k 1) 0) i
  have hmul : (AdjointSensitivity.partialJacX g p.1 p.2 *ᵥ Pi.single k 1) i =
      AdjointSensitivity.partialJacX g p.1 p.2 i k := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simpa [hmul] using hvec.symm

private lemma contDiffAt_partialJacU_entry {XIdx UIdx RIdx : Type*}
    [Fintype XIdx] [Fintype UIdx] [Fintype RIdx] [DecidableEq UIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {p₀ : (XIdx → ℝ) × (UIdx → ℝ)}
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g) p₀) (i : RIdx) (j : UIdx) :
    ContDiffAt ℝ ∞ (fun p : (XIdx → ℝ) × (UIdx → ℝ) ↦ AdjointSensitivity.partialJacU g p.1 p.2 i j)
      p₀ := by
  classical
  refine (contDiffAt_fderiv_uncurry_dir hg i (0, Pi.single j 1)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_differentiableAt_of_contDiffAt_one hg] with p hp
  have hvec := congr_fun (AdjointSensitivity.fderiv_uncurry_vec hp 0 (Pi.single j 1)) i
  have hmul : (AdjointSensitivity.partialJacU g p.1 p.2 *ᵥ Pi.single j 1) i =
      AdjointSensitivity.partialJacU g p.1 p.2 i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  simpa [hmul] using hvec.symm

/-- Smoothness (`C^∞`) of `jetTotalDeriv F` at `Y₀` from `C^∞` smoothness of `F` at the
restricted basepoint. -/
theorem contDiffAt_jetTotalDeriv {m : ℕ} {ι : Type*} [Fintype ι] {B : MultiIndex m}
    {F : JetSpace 0 B → (ι → ℝ)} {Y₀ : JetSpace 0 (B + MultiIndex.const m 1)}
    (hF : ContDiffAt ℝ ∞ F (jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le) Y₀)) :
    ContDiffAt ℝ ∞ (jetTotalDeriv F) Y₀ := by
  classical
  refine contDiffAt_pi.mpr fun i ↦ ?_
  let rB : JetSpace 0 (B + MultiIndex.const m 1) → JetSpace 0 B :=
    jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le)
  have hsum : (fun Y : JetSpace 0 (B + MultiIndex.const m 1) ↦ jetTotalDeriv F Y i) =
      fun Y ↦ ∑ idx : JetIdx 0 B, AdjointSensitivity.coordJacobian F (rB Y) i idx *
        Y ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
          by have := idx.2.2.2; simp only [Pi.add_apply, MultiIndex.const_apply]; omega⟩⟩ := by
    ext Y; simp [jetTotalDeriv_def, rB, Matrix.mulVec, dotProduct]
  rw [hsum]
  exact ContDiffAt.sum fun idx _ ↦
    ((contDiffAt_coordJacobian_entry hF i idx).comp Y₀
        (contDiff_jetRestrict le_rfl (MultiIndex.le_add_const B one_pos.le)).contDiffAt).mul
      (contDiff_apply ℝ (fun _ : JetIdx 0 (B + MultiIndex.const m 1) ↦ ℝ) _).contDiffAt

/-- Smoothness (`C^∞`) of the `k`-th iterated total derivative `jetIterTotalDeriv k F` at `Y₀`. -/
theorem contDiffAt_jetIterTotalDeriv {m : ℕ} {ι : Type*} [Fintype ι] {B : MultiIndex m}
    (k : ℕ) {F : JetSpace 0 B → (ι → ℝ)} {Y₀ : JetSpace 0 (B + MultiIndex.const m (k : ℤ))}
    (hF : ContDiffAt ℝ ∞ F
      (jetRestrict le_rfl (MultiIndex.le_add_const B (Int.natCast_nonneg k)) Y₀)) :
    ContDiffAt ℝ ∞ (jetIterTotalDeriv k F) Y₀ := by
  induction k with
  | zero =>
    exact hF.comp Y₀ (contDiff_jetRestrict le_rfl (MultiIndex.le_add_const B le_rfl)).contDiffAt
  | succ k ih =>
    have hk : ContDiffAt ℝ ∞ (jetIterTotalDeriv k F)
        (jetRestrict le_rfl (MultiIndex.le_add_const (B + MultiIndex.const m (k : ℤ)) one_pos.le)
          (jetRestrict le_rfl (MultiIndex.add_const_add_one_le B k) Y₀)) :=
      ih (by rw [jetRestrict_comp]; exact hF)
    exact (contDiffAt_jetTotalDeriv hk).comp Y₀
      (contDiff_jetRestrict le_rfl (MultiIndex.add_const_add_one_le B k)).contDiffAt

/-- Smoothness (`C^∞`) of `prolongMap Fu K hKL` at `Y₀` from `C^∞` smoothness of `Fu`. -/
theorem contDiffAt_prolongMap {m : ℕ} {S : MultiIndex m}
    {Fu : JetSpace 0 S → (Fin m → ℝ)} (K : MultiIndex m)
    {L : ℕ} (hKL : K ≤ MultiIndex.const m (L : ℤ))
    {Y₀ : JetSpace 0 (S + MultiIndex.const m (L : ℤ))}
    (hFu : ContDiffAt ℝ ∞ Fu
      (jetRestrict le_rfl (MultiIndex.le_add_const S (Int.natCast_nonneg L)) Y₀)) :
    ContDiffAt ℝ ∞ (prolongMap Fu K hKL) Y₀ := by
  refine contDiffAt_pi.mpr fun idx ↦ ?_
  let hle : S + MultiIndex.const m (idx.2.1 : ℤ) ≤ S + MultiIndex.const m (L : ℤ) :=
    Pi.le_def.mpr fun i ↦ by
      have hj := hKL idx.1; have hidx := idx.2.2.2
      simp only [Pi.add_apply, MultiIndex.const_apply] at hj hidx ⊢; omega
  have hγ : ContDiffAt ℝ ∞ (jetIterTotalDeriv idx.2.1 Fu) (jetRestrict le_rfl hle Y₀) :=
    contDiffAt_jetIterTotalDeriv idx.2.1 (by rw [jetRestrict_comp]; exact hFu)
  exact ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) idx.1).contDiffAt.comp _ hγ).comp Y₀
    (contDiff_jetRestrict le_rfl hle).contDiffAt

/-- Smoothness (`C^∞`) of `Function.uncurry (sysLieDeriv sys hl g)` at `(x₀, U₀)`. -/
theorem contDiffAt_sysLieDeriv {n m : ℕ} {ι : Type*} [Fintype ι] (sys : GeneralizedDynamics n m)
    {l : ℕ} (hl : sys.B ≤ MultiIndex.const m (l : ℤ))
    {g : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l : ℤ)) → (ι → ℝ)}
    {x₀ : Fin n → ℝ} {U₀ : JetSpace 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ))}
    (hmem : (x₀, jetRestrict le_rfl (hl.trans (MultiIndex.const_nat_le (Nat.le_succ l))) U₀) ∈
      sys.domain)
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g)
      (x₀, jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ l)) U₀)) :
    ContDiffAt ℝ ∞ (Function.uncurry (sysLieDeriv sys hl g)) (x₀, U₀) := by
  classical
  refine contDiffAt_pi.mpr fun i ↦ ?_
  let rB := jetRestrict (A := 0) le_rfl (hl.trans (MultiIndex.const_nat_le (Nat.le_succ l)))
  let rX : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) →
      (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (l : ℤ)) :=
    fun p ↦ (p.1, jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ l)) p.2)
  have hrX : ContDiff ℝ ∞ rX :=
    contDiff_fst.prodMk ((contDiff_jetRestrict le_rfl _).comp contDiff_snd)
  have hrhs : ContDiffAt ℝ ∞
      (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) ↦
        sys.rhs p.1 (rB p.2)) (x₀, U₀) :=
    ContDiffAt.comp (g := Function.uncurry sys.rhs) (x₀, U₀)
      (sys.smooth_rhs.contDiffAt (sys.isOpen_domain.mem_nhds hmem))
      (contDiff_fst.prodMk ((contDiff_jetRestrict le_rfl _).comp contDiff_snd)).contDiffAt
  have hterm1 : ContDiffAt ℝ ∞
      (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) ↦
        (AdjointSensitivity.partialJacX g (rX p).1 (rX p).2 *ᵥ sys.rhs p.1 (rB p.2)) i)
      (x₀, U₀) := by
    have hsum : (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) ↦
        (AdjointSensitivity.partialJacX g (rX p).1 (rX p).2 *ᵥ sys.rhs p.1 (rB p.2)) i) =
        fun p ↦ ∑ k : Fin n,
          AdjointSensitivity.partialJacX g (rX p).1 (rX p).2 i k * sys.rhs p.1 (rB p.2) k := by
      ext p; simp [Matrix.mulVec, dotProduct]
    rw [hsum]
    exact ContDiffAt.sum fun k _ ↦
      (ContDiffAt.comp
          (g := fun q : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (l : ℤ)) ↦
            AdjointSensitivity.partialJacX g q.1 q.2 i k)
          (x₀, U₀) (contDiffAt_partialJacX_entry hg i k) hrX.contDiffAt).mul
        ((contDiff_apply ℝ (fun _ ↦ ℝ) k).contDiffAt.comp (x₀, U₀) hrhs)
  have hterm2 : ContDiffAt ℝ ∞
      (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) ↦
        jetTotalDeriv (g p.1) (jetRestrict le_rfl MultiIndex.const_add_one_le_succ p.2) i)
      (x₀, U₀) := by
    have hsum : (fun p : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((l + 1 : ℕ) : ℤ)) ↦
        jetTotalDeriv (g p.1) (jetRestrict le_rfl MultiIndex.const_add_one_le_succ p.2) i) =
        fun p ↦ ∑ idx : JetIdx 0 (MultiIndex.const m (l : ℤ)),
          AdjointSensitivity.partialJacU g (rX p).1 (rX p).2 i idx *
          p.2 ⟨idx.1, ⟨idx.2.1 + 1, by have := idx.2.2.1; omega,
            by have := idx.2.2.2; simp only [MultiIndex.const_apply] at this ⊢; omega⟩⟩ := by
      ext p; simp only [jetTotalDeriv_def, Matrix.mulVec, dotProduct,
        AdjointSensitivity.partialJacU_def, jetRestrict_comp, rX]; rfl
    rw [hsum]
    exact ContDiffAt.sum fun idx _ ↦
      (ContDiffAt.comp
          (g := fun q : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m (l : ℤ)) ↦
            AdjointSensitivity.partialJacU g q.1 q.2 i idx)
          (x₀, U₀) (contDiffAt_partialJacU_entry hg i idx) hrX.contDiffAt).mul
        ((contDiff_apply ℝ (fun _ ↦ ℝ) _).comp contDiff_snd).contDiffAt
  exact hterm1.add hterm2

/-- Smoothness (`C^∞`) of `Function.uncurry (sysIterDeriv sys hl₀ k g)` at `(x₀, U₀)`. -/
theorem contDiffAt_sysIterDeriv {n m : ℕ} {ι : Type*} [Fintype ι] (sys : GeneralizedDynamics n m)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ)) (k : ℕ)
    {g : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (ι → ℝ)}
    {x₀ : Fin n → ℝ} {U₀ : JetSpace 0 (MultiIndex.const m ((l₀ + k : ℕ) : ℤ))}
    (hmem : (x₀, jetRestrict le_rfl
      (hl₀.trans (MultiIndex.const_nat_le (Nat.le_add_right l₀ k))) U₀) ∈ sys.domain)
    (hg : ContDiffAt ℝ ∞ (Function.uncurry g)
      (x₀, jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_add_right l₀ k)) U₀)) :
    ContDiffAt ℝ ∞ (Function.uncurry (sysIterDeriv sys hl₀ k g)) (x₀, U₀) := by
  induction k with
  | zero =>
    exact hg.comp (x₀, U₀)
      (contDiff_fst.prodMk ((contDiff_jetRestrict le_rfl _).comp contDiff_snd)).contDiffAt
  | succ k ih =>
    have hmemk : (x₀, jetRestrict le_rfl
        (hl₀.trans (MultiIndex.const_nat_le (Nat.le_add_right l₀ k)))
        (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ (l₀ + k))) U₀)) ∈ sys.domain := by
      rw [jetRestrict_comp]; exact hmem
    have hgk : ContDiffAt ℝ ∞ (Function.uncurry g)
        (x₀, jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_add_right l₀ k))
          (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_succ (l₀ + k))) U₀)) := by
      rw [jetRestrict_comp]; exact hg
    exact contDiffAt_sysLieDeriv sys (hl₀.trans (MultiIndex.const_nat_le (Nat.le_add_right l₀ k)))
      hmem (ih hmemk hgk)

/-- Smoothness (`C^∞`) of `Function.uncurry (sysOutputJet sys hl₀ φ M hML hL)` at `(x₀, U₀)`. -/
theorem contDiffAt_sysOutputJet {n m : ℕ} (sys : GeneralizedDynamics n m)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ))
    {φ : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (Fin m → ℝ)}
    (M : MultiIndex m) {L : ℕ} (hML : ∀ j, M j ≤ ((L - l₀ : ℕ) : ℤ)) (hL : l₀ ≤ L)
    {x₀ : Fin n → ℝ} {U₀ : JetSpace 0 (MultiIndex.const m (L : ℤ))}
    (hmem : (x₀, jetRestrict le_rfl (hl₀.trans (MultiIndex.const_nat_le hL)) U₀) ∈ sys.domain)
    (hφ : ContDiffAt ℝ ∞ (Function.uncurry φ)
      (x₀, jetRestrict le_rfl (MultiIndex.const_nat_le hL) U₀)) :
    ContDiffAt ℝ ∞ (Function.uncurry (sysOutputJet sys hl₀ φ M hML hL)) (x₀, U₀) := by
  refine contDiffAt_pi.mpr fun idx ↦ ?_
  let hle : MultiIndex.const m ((l₀ + idx.2.1 : ℕ) : ℤ) ≤ MultiIndex.const m (L : ℤ) :=
    MultiIndex.const_nat_le (by have h1 := hML idx.1; have h2 := idx.2.2.2; omega)
  have hβ : ContDiffAt ℝ ∞ (Function.uncurry (sysIterDeriv sys hl₀ idx.2.1 φ))
      (x₀, jetRestrict le_rfl hle U₀) :=
    contDiffAt_sysIterDeriv sys hl₀ idx.2.1 (by rw [jetRestrict_comp]; exact hmem)
      (by rw [jetRestrict_comp]; exact hφ)
  exact ContDiffAt.comp
    (g := fun q : (Fin n → ℝ) × JetSpace 0 (MultiIndex.const m ((l₀ + idx.2.1 : ℕ) : ℤ)) ↦
      sysIterDeriv sys hl₀ idx.2.1 φ q.1 q.2 idx.1) (x₀, U₀)
    ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) idx.1).contDiffAt.comp _ hβ)
    (contDiff_fst.prodMk ((contDiff_jetRestrict le_rfl hle).comp contDiff_snd)).contDiffAt

end SmoothJetCalculus

/-! ### 3. Quasi-Static Feedback and Exact Input-Output Linearization -/

section QuasiStaticFeedback

/-- Shifted output derivative sequence `k ↦ ySeq (k + (κ j).toNat) j` representing `w_{[k]}`
under the integrator-chain relation `y^j_{[κ^j]} = w^j`. -/
@[expose] def shiftedSeq {m : ℕ} (κ : MultiIndex m) (ySeq : ℕ → Fin m → ℝ) : ℕ → Fin m → ℝ :=
  fun k j ↦ ySeq (k + (κ j).toNat) j

lemma shiftedSeq_def {m : ℕ} (κ : MultiIndex m) (ySeq : ℕ → Fin m → ℝ) :
    shiftedSeq κ ySeq = fun k j ↦ ySeq (k + (κ j).toNat) j := rfl

@[simp, grind =] lemma shiftedSeq_apply {m : ℕ} (κ : MultiIndex m) (ySeq : ℕ → Fin m → ℝ)
    (k : ℕ) (j : Fin m) :
    shiftedSeq κ ySeq k j = ySeq (k + (κ j).toNat) j := rfl

@[simp] lemma jetSplice_jetOfSeq_shifted {m : ℕ} {κ : MultiIndex m} (hκ : 0 ≤ κ)
    (S : MultiIndex m) (ySeq : ℕ → Fin m → ℝ) :
    jetSplice hκ S (jetOfSeq 0 (κ - MultiIndex.const m 1) ySeq)
      (jetOfSeq 0 (S - κ) (shiftedSeq κ ySeq)) = jetOfSeq 0 S ySeq := by
  rw [shiftedSeq_def]; exact jetSplice_jetOfSeq hκ S ySeq

/-- A quasi-static state feedback law `u = α(x̃, w, w_{[1]}, ..., w_{[M]})`
together with its prolonged input jet maps `u_{[0, L]} = α_{[0, L]}(x̃, w_{[0, M + L]})`. -/
structure QuasiStaticFeedback (n m M : ℕ) where
  /-- Feedback map `u = α(x̃, w_{[0, M]})`. -/
  feedback : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (M : ℤ)) → (Fin m → ℝ)
  /-- Prolonged input jet map `u_{[0, L]} = α_{[0, L]}(x̃, w_{[0, M + L]})`. -/
  prolong : (L : ℕ) → (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) →
    JetSpace 0 (MultiIndex.const m (L : ℤ))
  /-- Zeroth prolongation agrees with `feedback`. -/
  prolong_zero : ∀ x W j h0 hM,
    prolong 0 x W ⟨j, ⟨0, h0, hM⟩⟩ =
      feedback x (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.le_add_right M 0)) W) j
  /-- Prolongations commute with jet restriction. -/
  prolong_restrict : ∀ {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) x W,
    jetRestrict le_rfl (MultiIndex.const_nat_le hL) (prolong L₂ x W) =
      prolong L₁ x (jetRestrict le_rfl (MultiIndex.const_nat_le (Nat.add_le_add_left hL M)) W)

/-- Prolonged input jet `u_{[0, L]} = α_{[0, L]}(x̃, w_{[0, M + L]})` of a `QuasiStaticFeedback`. -/
@[expose] def prolongFeedback {n m M : ℕ} (_sys : GeneralizedDynamics n m)
    (fb : QuasiStaticFeedback n m M) (L : ℕ) (x : Fin n → ℝ)
    (W : JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ))) :
    JetSpace 0 (MultiIndex.const m (L : ℤ)) :=
  fb.prolong L x W

lemma prolongFeedback_def {n m M : ℕ} (sys : GeneralizedDynamics n m)
    (fb : QuasiStaticFeedback n m M) (L : ℕ) (x : Fin n → ℝ)
    (W : JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ))) :
    prolongFeedback sys fb L x W = fb.prolong L x W := rfl

@[simp, grind =] lemma prolongFeedback_apply {n m M : ℕ} (sys : GeneralizedDynamics n m)
    (fb : QuasiStaticFeedback n m M) (L : ℕ) (x : Fin n → ℝ)
    (W : JetSpace 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)))
    (idx : JetIdx 0 (MultiIndex.const m (L : ℤ))) :
    prolongFeedback sys fb L x W idx = fb.prolong L x W idx := rfl

/-- Smoothness and closed-loop prolongation compatibility of a
`QuasiStaticFeedback` with `sys` around `(x₀, wSeq₀)`. -/
@[expose] def QuasiStaticFeedback.IsCompatibleWith {n m M : ℕ} (fb : QuasiStaticFeedback n m M)
    (sys : GeneralizedDynamics n m) (x₀ : Fin n → ℝ) (wSeq₀ : ℕ → Fin m → ℝ) : Prop :=
  (∀ L : ℕ, ContDiffAt ℝ ∞ (Function.uncurry (fb.prolong L))
    (x₀, jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) wSeq₀)) ∧
  (∀ k : ℕ,
    let K_B := MultiIndex.natBound sys.B
    let L_k := max (k + 1) K_B
    ∀ᶠ p in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m ((M + L_k : ℕ) : ℤ)) wSeq₀),
      let uJetB := jetRestrict le_rfl (MultiIndex.le_const_natBound sys.B)
        (jetRestrict le_rfl (MultiIndex.const_nat_le (le_max_right (k + 1) K_B))
          (fb.prolong L_k p.1 p.2))
      let uk : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m ((M + k : ℕ) : ℤ)) → (Fin m → ℝ) :=
        fun x' W' j ↦ fb.prolong k x' W' ⟨j, ⟨k, Nat.cast_nonneg k, le_rfl⟩⟩
      AdjointSensitivity.partialJacX uk p.1
          (jetRestrict le_rfl (MultiIndex.const_nat_le
            (Nat.add_le_add_left (Nat.le_of_succ_le (le_max_left (k + 1) K_B)) M)) p.2) *ᵥ
        sys.rhs p.1 uJetB +
      jetTotalDeriv (uk p.1)
        (jetRestrict le_rfl (MultiIndex.const_nat_le (by dsimp only [L_k, K_B]; omega)) p.2) =
      fun j ↦ fb.prolong L_k p.1 p.2 ⟨j, ⟨k + 1, Nat.cast_nonneg (k + 1), by
        dsimp only [L_k, K_B]; simp only [MultiIndex.const_apply]; omega⟩⟩)

/-- Exact input-output linearization predicate: around
`(x₀, uSeq₀, ySeq₀)` with integrator chain lengths `κ ≥ 0`, the closed-loop prolongation maps
`(x₀, w_{[0, M + L]})` to `u_{[0, L]}` and realizes `y^j_{[κ^j + γ]} = w^j_{[γ]}` locally. -/
@[expose] def IsLinearizingFeedback {n m : ℕ} (sys : GeneralizedDynamics n m)
    (x₀ : Fin n → ℝ) (uSeq₀ : ℕ → Fin m → ℝ) (ySeq₀ : ℕ → Fin m → ℝ)
    {l₀ : ℕ} (hl₀ : sys.B ≤ MultiIndex.const m (l₀ : ℤ))
    (φ : (Fin n → ℝ) → JetSpace 0 (MultiIndex.const m (l₀ : ℤ)) → (Fin m → ℝ))
    (κ : MultiIndex m) (hκ : 0 ≤ κ) (M : ℕ) (fb : QuasiStaticFeedback n m M) : Prop :=
  fb.IsCompatibleWith sys x₀ (shiftedSeq κ ySeq₀) ∧
  (∀ L : ℕ,
    fb.prolong L x₀ (jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) (shiftedSeq κ ySeq₀)) =
      jetOfSeq 0 (MultiIndex.const m (L : ℤ)) uSeq₀) ∧
  (∀ N : ℕ,
    let K := κ + MultiIndex.const m (N : ℤ)
    let L := l₀ + MultiIndex.natBound K
    ∀ᶠ p in 𝓝 (x₀, jetOfSeq 0 (MultiIndex.const m ((M + L : ℕ) : ℤ)) (shiftedSeq κ ySeq₀)),
      ∀ (j : Fin m) (α : ℕ) (hκj : κ j ≤ (α : ℤ)) (hKj : (α : ℤ) ≤ K j),
        sysOutputJet sys hl₀ φ K (fun j ↦ by
          have h := MultiIndex.le_const_natBound K j
          simp only [MultiIndex.const_apply] at h ⊢; omega) (Nat.le_add_right l₀ _)
          p.1 (prolongFeedback sys fb L p.1 p.2) ⟨j, ⟨α, (hκ j).trans hκj, hKj⟩⟩ =
        p.2 ⟨j, ⟨α - (κ j).toNat, Nat.cast_nonneg _, by
          have h0 : (0 : ℤ) ≤ κ j := hκ j
          have hN_le : (N : ℤ) ≤ (K.natBound : ℤ) :=
            (by simp only [K, Pi.add_apply, MultiIndex.const_apply]; omega : (N : ℤ) ≤ K j).trans
              (MultiIndex.le_const_natBound K j)
          dsimp only [L]; simp only [K, Pi.add_apply, MultiIndex.const_apply] at hKj
          simp only [MultiIndex.const_apply]; omega⟩⟩)

end QuasiStaticFeedback

end Papers.arxiv_2402_05023
