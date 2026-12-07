module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrishabh Patil, Kara Hoppe, Yonatan Mintz,
   "Applications of 0-1 Neural Networks in Prescription and Prediction", arXiv:2402.18851 (v1),
   https://arxiv.org/abs/2402.18851, DOI: https://doi.org/10.1007/s10729-025-09751-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18851.NetworkMIP

import Mathlib.Tactic.Linarith

/-!
# Single-Sample SOS1-MIP Witness Space and Feasibility Correspondence

This module formalizes the auxiliary mixed-integer witness space and single-sample (`n = 1`)
SOS1-MIP feasibility correspondence from Section 3.3 and Appendix B.4 (`lines 795–817`) of
Vrishabh Patil, Kara Hoppe, and Yonatan Mintz, *"Applications of 0-1 Neural Networks in Prescription
and Prediction"* (`arXiv:2402.18851v1`), under standard Lean axioms:

1. **Compact MIP witness space (`MIPUnitWitness`, `unitWitnessBox`)**: represents the auxiliary
   variables `(hHid, zH, hOut, zOut, z0, z0Atom, ν)` of the single-sample (`n = 1`) SOS1 input
   linearization with subspace topology induced from the canonical product space, coordinate
   continuity lemmas, and compactness of `unitWitnessBox A M`.
2. **Closed-graph feasible correspondence (`IsUnitFeasible`, `unitFeasibleSet`,
   `feasibleParamBox`)**: encodes the big-$M$, McCormick, and SOS1 constraints from Appendix B.4,
   proves automatic containment in `unitWitnessBox A M` for `0 ≤ M`, closedness of the joint graph
   (`isClosed_isUnitFeasible_prod`), fiber compactness (`isCompact_unitFeasibleSet`), compactness
   of the feasible parameter subset (`isCompact_feasibleParamBox`), and constructive feasibility
   sufficient conditions at `ε = 0` (`exists_isUnitFeasible_zero_eps`) and `0 < ε`
   (`exists_isUnitFeasible_pos`).

## Main declarations

- `Papers.arxiv_2402_18851.MIPUnitWitness`, `Papers.arxiv_2402_18851.unitHHid`,
  `Papers.arxiv_2402_18851.unitZH`, `Papers.arxiv_2402_18851.unitHOut`,
  `Papers.arxiv_2402_18851.unitZOut`, `Papers.arxiv_2402_18851.unitZ0`,
  `Papers.arxiv_2402_18851.unitZ0Atom`, `Papers.arxiv_2402_18851.unitNu`,
  `Papers.arxiv_2402_18851.mkMIPUnitWitness`, `Papers.arxiv_2402_18851.unitWitnessBox`,
  `Papers.arxiv_2402_18851.isCompact_unitWitnessBox`
- `Papers.arxiv_2402_18851.IsUnitFeasible`, `Papers.arxiv_2402_18851.unitFeasibleSet`,
  `Papers.arxiv_2402_18851.isClosed_isUnitFeasible_prod`,
  `Papers.arxiv_2402_18851.isCompact_unitFeasibleSet`,
  `Papers.arxiv_2402_18851.feasibleParamBox`,
  `Papers.arxiv_2402_18851.isCompact_feasibleParamBox`,
  `Papers.arxiv_2402_18851.exists_isUnitFeasible_zero_eps`,
  `Papers.arxiv_2402_18851.exists_isUnitFeasible_pos`

## Source correspondence

- Appendix B.4 (`lines 795–817`): `MIPUnitWitness`, `IsUnitFeasible`, `unitFeasibleSet`,
  `feasibleParamBox`.
-/

public section

namespace Papers.arxiv_2402_18851

open Filter Topology

/-! ### 1. Auxiliary MIP Variable Space and Compact Witness Box -/

section WitnessSpace

/-- Auxiliary witness variables `(hHid, zH, hOut, zOut, z0, z0Atom, ν)` for the single-sample
(`n = 1`) SOS1 input-layer MIP reformulation. -/
@[ext]
structure MIPUnitWitness (F T : Type*) (K m : ℕ) (A : Finset ℝ) : Type _ where
  /-- Hidden unit binary variables $h_{\cdot,\ell}$ across layers `Fin (m + 1)`. -/
  hHid : Fin (m + 1) → Fin K → ℝ
  /-- Interior hidden bilinear linearization variables $z_{k',k,\ell}$ for `ℓ : Fin m`. -/
  zH : Fin m → Fin K → Fin K → ℝ
  /-- Output-layer one-hot binary variables $h_{t,L}$. -/
  hOut : T → ℝ
  /-- Output-layer bilinear linearization variables $z_{k',t,L}$. -/
  zOut : T → Fin K → ℝ
  /-- Aggregated first-layer input-product variables $z^0_{d,k}$. -/
  z0 : F → Fin K → ℝ
  /-- Disaggregated SOS1 atomic input-product variables $z^0_{d,k,a}$. -/
  z0Atom : F → Fin K → A → ℝ
  /-- SOS1 finite-alphabet selector variables $\nu_{d,k,a} \in \{0, 1\}$. -/
  nu : F → Fin K → A → ℝ

variable {F T : Type*} {K m : ℕ} {A : Finset ℝ}

private abbrev MIPUnitWitnessTuple (F T : Type*) (K m : ℕ) (A : Finset ℝ) : Type _ :=
  (Fin (m + 1) → Fin K → ℝ) ×
  (Fin m → Fin K → Fin K → ℝ) ×
  (T → ℝ) ×
  (T → Fin K → ℝ) ×
  (F → Fin K → ℝ) ×
  (F → Fin K → A → ℝ) ×
  (F → Fin K → A → ℝ)

instance instTopologicalSpaceMIPUnitWitness :
    TopologicalSpace (MIPUnitWitness F T K m A) :=
  TopologicalSpace.induced
    (fun v : MIPUnitWitness F T K m A ↦
      (v.hHid, v.zH, v.hOut, v.zOut, v.z0, v.z0Atom, v.nu))
    inferInstance

/-- Hidden unit binary variables $h_{\cdot,\ell}$ across layers `Fin (m + 1)`. -/
def unitHHid (v : MIPUnitWitness F T K m A) : Fin (m + 1) → Fin K → ℝ := v.hHid

/-- Interior hidden bilinear linearization variables $z_{k',k,\ell}$ for `ℓ : Fin m`. -/
def unitZH (v : MIPUnitWitness F T K m A) : Fin m → Fin K → Fin K → ℝ := v.zH

/-- Output-layer one-hot binary variables $h_{t,L}$. -/
def unitHOut (v : MIPUnitWitness F T K m A) : T → ℝ := v.hOut

/-- Output-layer bilinear linearization variables $z_{k',t,L}$. -/
def unitZOut (v : MIPUnitWitness F T K m A) : T → Fin K → ℝ := v.zOut

/-- Aggregated first-layer input-product variables $z^0_{d,k}$. -/
def unitZ0 (v : MIPUnitWitness F T K m A) : F → Fin K → ℝ := v.z0

/-- Disaggregated SOS1 atomic input-product variables $z^0_{d,k,a}$. -/
def unitZ0Atom (v : MIPUnitWitness F T K m A) : F → Fin K → A → ℝ := v.z0Atom

/-- SOS1 finite-alphabet selector variables $\nu_{d,k,a} \in \{0, 1\}$. -/
def unitNu (v : MIPUnitWitness F T K m A) : F → Fin K → A → ℝ := v.nu

/-- Constructor assembling a `MIPUnitWitness` from its seven variable arrays. -/
def mkMIPUnitWitness (hHid : Fin (m + 1) → Fin K → ℝ)
    (zH : Fin m → Fin K → Fin K → ℝ) (hOut : T → ℝ) (zOut : T → Fin K → ℝ)
    (z0 : F → Fin K → ℝ) (z0Atom : F → Fin K → A → ℝ)
    (ν : F → Fin K → A → ℝ) : MIPUnitWitness F T K m A :=
  ⟨hHid, zH, hOut, zOut, z0, z0Atom, ν⟩

theorem mkMIPUnitWitness_def (hHid : Fin (m + 1) → Fin K → ℝ)
    (zH : Fin m → Fin K → Fin K → ℝ) (hOut : T → ℝ) (zOut : T → Fin K → ℝ)
    (z0 : F → Fin K → ℝ) (z0Atom : F → Fin K → A → ℝ)
    (ν : F → Fin K → A → ℝ) :
    mkMIPUnitWitness hHid zH hOut zOut z0 z0Atom ν =
      ⟨hHid, zH, hOut, zOut, z0, z0Atom, ν⟩ := by rfl

theorem unitHHid_def (v : MIPUnitWitness F T K m A) : unitHHid v = v.hHid := by rfl
theorem unitZH_def (v : MIPUnitWitness F T K m A) : unitZH v = v.zH := by rfl
theorem unitHOut_def (v : MIPUnitWitness F T K m A) : unitHOut v = v.hOut := by rfl
theorem unitZOut_def (v : MIPUnitWitness F T K m A) : unitZOut v = v.zOut := by rfl
theorem unitZ0_def (v : MIPUnitWitness F T K m A) : unitZ0 v = v.z0 := by rfl
theorem unitZ0Atom_def (v : MIPUnitWitness F T K m A) :
    unitZ0Atom v = v.z0Atom := by rfl
theorem unitNu_def (v : MIPUnitWitness F T K m A) : unitNu v = v.nu := by rfl

theorem mkMIPUnitWitness_eta (v : MIPUnitWitness F T K m A) :
    mkMIPUnitWitness (unitHHid v) (unitZH v) (unitHOut v) (unitZOut v)
      (unitZ0 v) (unitZ0Atom v) (unitNu v) = v := by
  cases v; rfl

section WitnessMkProjections

variable (hHid : Fin (m + 1) → Fin K → ℝ) (zH : Fin m → Fin K → Fin K → ℝ)
  (hOut : T → ℝ) (zOut : T → Fin K → ℝ) (z0 : F → Fin K → ℝ)
  (z0Atom : F → Fin K → A → ℝ) (ν : F → Fin K → A → ℝ)

@[simp, grind =]
theorem unitHHid_mkMIPUnitWitness :
    unitHHid (mkMIPUnitWitness hHid zH hOut zOut z0 z0Atom ν) = hHid := by rfl

@[simp, grind =]
theorem unitZH_mkMIPUnitWitness :
    unitZH (mkMIPUnitWitness hHid zH hOut zOut z0 z0Atom ν) = zH := by rfl

@[simp, grind =]
theorem unitHOut_mkMIPUnitWitness :
    unitHOut (mkMIPUnitWitness hHid zH hOut zOut z0 z0Atom ν) = hOut := by rfl

@[simp, grind =]
theorem unitZOut_mkMIPUnitWitness :
    unitZOut (mkMIPUnitWitness hHid zH hOut zOut z0 z0Atom ν) = zOut := by rfl

@[simp, grind =]
theorem unitZ0_mkMIPUnitWitness :
    unitZ0 (mkMIPUnitWitness hHid zH hOut zOut z0 z0Atom ν) = z0 := by rfl

@[simp, grind =]
theorem unitZ0Atom_mkMIPUnitWitness :
    unitZ0Atom (mkMIPUnitWitness hHid zH hOut zOut z0 z0Atom ν) = z0Atom := by rfl

@[simp, grind =]
theorem unitNu_mkMIPUnitWitness :
    unitNu (mkMIPUnitWitness hHid zH hOut zOut z0 z0Atom ν) = ν := by rfl

end WitnessMkProjections

private lemma continuous_mipToTuple :
    Continuous (fun v : MIPUnitWitness F T K m A ↦
      (v.hHid, v.zH, v.hOut, v.zOut, v.z0, v.z0Atom, v.nu)) :=
  continuous_induced_dom

/-- Continuity of `v ↦ unitHHid v ℓ k`. -/
theorem continuous_unitHHid_apply (ℓ : Fin (m + 1)) (k : Fin K) :
    Continuous (fun v : MIPUnitWitness F T K m A ↦ unitHHid v ℓ k) :=
  (continuous_apply k).comp ((continuous_apply ℓ).comp
    (continuous_fst.comp (continuous_mipToTuple (F := F) (T := T) (K := K) (m := m) (A := A))))

/-- Continuity of `v ↦ unitZH v ℓ k k'`. -/
theorem continuous_unitZH_apply (ℓ : Fin m) (k k' : Fin K) :
    Continuous (fun v : MIPUnitWitness F T K m A ↦ unitZH v ℓ k k') :=
  (continuous_apply k').comp ((continuous_apply k).comp ((continuous_apply ℓ).comp
    (continuous_fst.comp (continuous_snd.comp
      (continuous_mipToTuple (F := F) (T := T) (K := K) (m := m) (A := A))))))

/-- Continuity of `v ↦ unitHOut v t`. -/
theorem continuous_unitHOut_apply (t : T) :
    Continuous (fun v : MIPUnitWitness F T K m A ↦ unitHOut v t) :=
  (continuous_apply t).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
    (continuous_mipToTuple (F := F) (T := T) (K := K) (m := m) (A := A)))))

/-- Continuity of `v ↦ unitZOut v t k'`. -/
theorem continuous_unitZOut_apply (t : T) (k' : Fin K) :
    Continuous (fun v : MIPUnitWitness F T K m A ↦ unitZOut v t k') :=
  (continuous_apply k').comp ((continuous_apply t).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_mipToTuple (F := F) (T := T) (K := K) (m := m) (A := A)))))))

/-- Continuity of `v ↦ unitZ0 v d k`. -/
theorem continuous_unitZ0_apply (d : F) (k : Fin K) :
    Continuous (fun v : MIPUnitWitness F T K m A ↦ unitZ0 v d k) :=
  (continuous_apply k).comp ((continuous_apply d).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp
        (continuous_mipToTuple (F := F) (T := T) (K := K) (m := m) (A := A))))))))

/-- Continuity of `v ↦ unitZ0Atom v d k a`. -/
theorem continuous_unitZ0Atom_apply (d : F) (k : Fin K) (a : A) :
    Continuous (fun v : MIPUnitWitness F T K m A ↦ unitZ0Atom v d k a) :=
  (continuous_apply a).comp ((continuous_apply k).comp ((continuous_apply d).comp
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_mipToTuple (F := F) (T := T) (K := K) (m := m) (A := A))))))))))

/-- Continuity of `v ↦ unitNu v d k a`. -/
theorem continuous_unitNu_apply (d : F) (k : Fin K) (a : A) :
    Continuous (fun v : MIPUnitWitness F T K m A ↦ unitNu v d k a) :=
  (continuous_apply a).comp ((continuous_apply k).comp ((continuous_apply d).comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp
        (continuous_mipToTuple (F := F) (T := T) (K := K) (m := m) (A := A))))))))))

/-- Compact ambient box containing every feasible `MIPUnitWitness` for big-$M$ constant `M ≥ 0`. -/
def unitWitnessBox (A : Finset ℝ) (M : ℝ) : Set (MIPUnitWitness F T K m A) :=
  {v | (∀ ℓ k, unitHHid v ℓ k ∈ Set.Icc 0 1) ∧
    (∀ ℓ k k', unitZH v ℓ k k' ∈ Set.Icc (-M) M) ∧
    (∀ t, unitHOut v t ∈ Set.Icc 0 1) ∧
    (∀ t k', unitZOut v t k' ∈ Set.Icc (-M) M) ∧
    (∀ d k, unitZ0 v d k ∈ Set.Icc (-((A.card : ℝ) * M)) ((A.card : ℝ) * M)) ∧
    (∀ d k a, unitZ0Atom v d k a ∈ Set.Icc (-M) M) ∧
    (∀ d k a, unitNu v d k a ∈ Set.Icc 0 1)}

theorem unitWitnessBox_def (A : Finset ℝ) (M : ℝ) :
    unitWitnessBox (F := F) (T := T) (K := K) (m := m) A M =
      {v | (∀ ℓ k, unitHHid v ℓ k ∈ Set.Icc 0 1) ∧
        (∀ ℓ k k', unitZH v ℓ k k' ∈ Set.Icc (-M) M) ∧
        (∀ t, unitHOut v t ∈ Set.Icc 0 1) ∧
        (∀ t k', unitZOut v t k' ∈ Set.Icc (-M) M) ∧
        (∀ d k, unitZ0 v d k ∈ Set.Icc (-((A.card : ℝ) * M)) ((A.card : ℝ) * M)) ∧
        (∀ d k a, unitZ0Atom v d k a ∈ Set.Icc (-M) M) ∧
        (∀ d k a, unitNu v d k a ∈ Set.Icc 0 1)} := by rfl

@[simp, grind =]
theorem mem_unitWitnessBox_iff {A : Finset ℝ} {M : ℝ} {v : MIPUnitWitness F T K m A} :
    v ∈ unitWitnessBox A M ↔
      (∀ ℓ k, unitHHid v ℓ k ∈ Set.Icc 0 1) ∧
      (∀ ℓ k k', unitZH v ℓ k k' ∈ Set.Icc (-M) M) ∧
      (∀ t, unitHOut v t ∈ Set.Icc 0 1) ∧
      (∀ t k', unitZOut v t k' ∈ Set.Icc (-M) M) ∧
      (∀ d k, unitZ0 v d k ∈ Set.Icc (-((A.card : ℝ) * M)) ((A.card : ℝ) * M)) ∧
      (∀ d k a, unitZ0Atom v d k a ∈ Set.Icc (-M) M) ∧
      (∀ d k a, unitNu v d k a ∈ Set.Icc 0 1) := by
  simp [unitWitnessBox]

/-- Compactness of `unitWitnessBox A M` in the topology on `MIPUnitWitness F T K m A`. -/
theorem isCompact_unitWitnessBox (A : Finset ℝ) (M : ℝ) :
    IsCompact (unitWitnessBox (F := F) (T := T) (K := K) (m := m) A M) := by
  let B : Set (MIPUnitWitnessTuple F T K m A) :=
    (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.univ.pi fun _ : Fin K ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    ((Set.univ.pi fun _ : Fin m ↦ Set.univ.pi fun _ : Fin K ↦
        Set.univ.pi fun _ : Fin K ↦ Set.Icc (-M) M) ×ˢ
      ((Set.univ.pi fun _ : T ↦ Set.Icc (0 : ℝ) 1) ×ˢ
        ((Set.univ.pi fun _ : T ↦ Set.univ.pi fun _ : Fin K ↦ Set.Icc (-M) M) ×ˢ
          ((Set.univ.pi fun _ : F ↦ Set.univ.pi fun _ : Fin K ↦
              Set.Icc (-((A.card : ℝ) * M)) ((A.card : ℝ) * M)) ×ˢ
            ((Set.univ.pi fun _ : F ↦ Set.univ.pi fun _ : Fin K ↦
                Set.univ.pi fun _ : A ↦ Set.Icc (-M) M) ×ˢ
              (Set.univ.pi fun _ : F ↦ Set.univ.pi fun _ : Fin K ↦
                Set.univ.pi fun _ : A ↦ Set.Icc (0 : ℝ) 1))))))
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
          isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
            ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
              ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
                  isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
                (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
                  isCompact_univ_pi fun _ ↦ isCompact_Icc))))))
  let toWit : MIPUnitWitnessTuple F T K m A → MIPUnitWitness F T K m A :=
    fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  have htoWit : Continuous toWit := continuous_induced_rng.mpr continuous_id
  have heq : unitWitnessBox (F := F) (T := T) (K := K) (m := m) A M = toWit '' B := by
    ext v
    simp only [unitWitnessBox, B, toWit, Set.mem_image, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_univ_pi]
    constructor
    · intro hv
      exact ⟨(v.hHid, v.zH, v.hOut, v.zOut, v.z0, v.z0Atom, v.nu), hv, by cases v; rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp
  rw [heq]
  exact hB.image htoWit

end WitnessSpace

/-! ### 2. Single-Sample SOS1-MIP Feasibility and Closed-Graph Compactness -/

section Feasibility

variable {F T : Type*} {K m : ℕ}

/-- Single-sample (`n = 1`) mixed-integer linear constraints with SOS1 input-layer
disaggregation (`IsInputLayerSOS1`) and one-hot simplex output (`Optimization.IsSos1`). -/
def IsUnitFeasible [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ)
    (θ : NetworkParams F T K m) (x : F → ℝ) (v : MIPUnitWitness F T K m A) : Prop :=
  IsInputLayerSOS1 A M θ x (unitHHid v 0) (unitZ0 v) (unitZ0Atom v) (unitNu v) ε ∧
  (∀ ℓ : Fin m, ∀ k : Fin K, Optimization.IsBinary (unitHHid v ℓ.succ k)) ∧
  (∀ ℓ : Fin m, ∀ k : Fin K,
    IsStepMIP M ε ((∑ k' : Fin K, unitZH v ℓ k k') + hiddenBias θ ℓ k)
      (unitHHid v ℓ.succ k)) ∧
  (∀ ℓ : Fin m, ∀ k k' : Fin K,
    IsBilinearMIP M (hiddenWeights θ ℓ k k') (unitHHid v ℓ.castSucc k') (unitZH v ℓ k k')) ∧
  Optimization.IsSos1 (unitHOut v) ∧
  (∀ t : T, IsStepMIP M ε ((∑ k' : Fin K, unitZOut v t k') + outputBias θ t) (unitHOut v t)) ∧
  (∀ t : T, ∀ k' : Fin K,
    IsBilinearMIP M (outputWeights θ t k') (unitHHid v ⟨m, Nat.lt_succ_self m⟩ k')
      (unitZOut v t k'))

theorem isUnitFeasible_def [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ)
    (θ : NetworkParams F T K m) (x : F → ℝ) (v : MIPUnitWitness F T K m A) :
    IsUnitFeasible A M ε θ x v =
      (IsInputLayerSOS1 A M θ x (unitHHid v 0) (unitZ0 v) (unitZ0Atom v) (unitNu v) ε ∧
      (∀ ℓ : Fin m, ∀ k : Fin K, Optimization.IsBinary (unitHHid v ℓ.succ k)) ∧
      (∀ ℓ : Fin m, ∀ k : Fin K,
        IsStepMIP M ε ((∑ k' : Fin K, unitZH v ℓ k k') + hiddenBias θ ℓ k)
          (unitHHid v ℓ.succ k)) ∧
      (∀ ℓ : Fin m, ∀ k k' : Fin K,
        IsBilinearMIP M (hiddenWeights θ ℓ k k') (unitHHid v ℓ.castSucc k') (unitZH v ℓ k k')) ∧
      Optimization.IsSos1 (unitHOut v) ∧
      (∀ t : T, IsStepMIP M ε ((∑ k' : Fin K, unitZOut v t k') + outputBias θ t)
        (unitHOut v t)) ∧
      (∀ t : T, ∀ k' : Fin K,
        IsBilinearMIP M (outputWeights θ t k') (unitHHid v ⟨m, Nat.lt_succ_self m⟩ k')
          (unitZOut v t k'))) := by rfl

@[simp, grind =]
theorem isUnitFeasible_iff [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ)
    (θ : NetworkParams F T K m) (x : F → ℝ) (v : MIPUnitWitness F T K m A) :
    IsUnitFeasible A M ε θ x v ↔
      IsInputLayerSOS1 A M θ x (unitHHid v 0) (unitZ0 v) (unitZ0Atom v) (unitNu v) ε ∧
      (∀ ℓ : Fin m, ∀ k : Fin K, Optimization.IsBinary (unitHHid v ℓ.succ k)) ∧
      (∀ ℓ : Fin m, ∀ k : Fin K,
        IsStepMIP M ε ((∑ k' : Fin K, unitZH v ℓ k k') + hiddenBias θ ℓ k)
          (unitHHid v ℓ.succ k)) ∧
      (∀ ℓ : Fin m, ∀ k k' : Fin K,
        IsBilinearMIP M (hiddenWeights θ ℓ k k') (unitHHid v ℓ.castSucc k') (unitZH v ℓ k k')) ∧
      Optimization.IsSos1 (unitHOut v) ∧
      (∀ t : T, IsStepMIP M ε ((∑ k' : Fin K, unitZOut v t k') + outputBias θ t)
        (unitHOut v t)) ∧
      (∀ t : T, ∀ k' : Fin K,
        IsBilinearMIP M (outputWeights θ t k') (unitHHid v ⟨m, Nat.lt_succ_self m⟩ k')
          (unitZOut v t k')) := by rfl

/-- Feasible single-sample witness set `unitFeasibleSet A M ε θ x`. -/
def unitFeasibleSet [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ)
    (θ : NetworkParams F T K m) (x : F → ℝ) : Set (MIPUnitWitness F T K m A) :=
  {v | IsUnitFeasible A M ε θ x v}

theorem unitFeasibleSet_def [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ)
    (θ : NetworkParams F T K m) (x : F → ℝ) :
    unitFeasibleSet A M ε θ x = {v | IsUnitFeasible A M ε θ x v} := by rfl

@[simp, grind =]
theorem mem_unitFeasibleSet_iff [Fintype F] [Fintype T] {A : Finset ℝ} {M ε : ℝ}
    {θ : NetworkParams F T K m} {x : F → ℝ} {v : MIPUnitWitness F T K m A} :
    v ∈ unitFeasibleSet A M ε θ x ↔ IsUnitFeasible A M ε θ x v := Iff.rfl

/-- Every feasible witness satisfies the output simplex constraint
`Optimization.IsSos1 (unitHOut v)`. -/
theorem IsUnitFeasible.isSos1_unitHOut [Fintype F] [Fintype T] {A : Finset ℝ} {M ε : ℝ}
    {θ : NetworkParams F T K m} {x : F → ℝ} {v : MIPUnitWitness F T K m A}
    (hf : IsUnitFeasible A M ε θ x v) : Optimization.IsSos1 (unitHOut v) :=
  hf.2.2.2.2.1

private lemma mem_Icc_neg_self_of_isBilinearMIP {M α h z : ℝ} (hM : 0 ≤ M)
    (hh : Optimization.IsBinary h) (hmip : IsBilinearMIP M α h z) : z ∈ Set.Icc (-M) M := by
  rcases (isBilinearMIP_iff M α h z).mp hmip with ⟨_, _, h3, h4⟩
  rcases hh with rfl | rfl <;> constructor <;> linarith

/-- Every feasible witness `v ∈ unitFeasibleSet A M ε θ x` automatically lies in the compact
ambient box `unitWitnessBox A M` whenever `0 ≤ M`. -/
theorem IsUnitFeasible.mem_unitWitnessBox [Fintype F] [Fintype T] {A : Finset ℝ} {M ε : ℝ}
    {θ : NetworkParams F T K m} {x : F → ℝ} {v : MIPUnitWitness F T K m A}
    (hM : 0 ≤ M) (hf : IsUnitFeasible A M ε θ x v) : v ∈ unitWitnessBox A M := by
  rcases hf with ⟨hIn, hhSBin, _, hzHBilin, hOutSos, _, hzOutBilin⟩
  rcases (isInputLayerSOS1_iff _ _ _ _ _ _ _ _ _).mp hIn with
    ⟨hh0Bin, _, hz0Bilin, hNuSos, hz0Sum, _⟩
  have hNuBin : ∀ d k a, Optimization.IsBinary (unitNu v d k a) :=
    fun d k a ↦ ((Optimization.isSos1_iff (unitNu v d k)).mp (hNuSos d k)).1 a
  have hOutBin : ∀ t, Optimization.IsBinary (unitHOut v t) :=
    fun t ↦ ((Optimization.isSos1_iff (unitHOut v)).mp hOutSos).1 t
  have hhBin : ∀ ℓ k, Optimization.IsBinary (unitHHid v ℓ k) := by
    intro ℓ k
    refine Fin.cases (hh0Bin k) (fun ℓ' ↦ hhSBin ℓ' k) ℓ
  have hz0AtomIcc : ∀ d k a, unitZ0Atom v d k a ∈ Set.Icc (-M) M := fun d k a ↦
    mem_Icc_neg_self_of_isBilinearMIP hM (hNuBin d k a) (hz0Bilin d k a)
  refine mem_unitWitnessBox_iff.mpr ⟨fun ℓ k ↦ ⟨(hhBin ℓ k).nonneg, (hhBin ℓ k).le_one⟩,
    fun ℓ k k' ↦ mem_Icc_neg_self_of_isBilinearMIP hM (hhBin ℓ.castSucc k') (hzHBilin ℓ k k'),
    fun t ↦ ⟨(hOutBin t).nonneg, (hOutBin t).le_one⟩,
    fun t k' ↦ mem_Icc_neg_self_of_isBilinearMIP hM (hhBin ⟨m, Nat.lt_succ_self m⟩ k')
      (hzOutBilin t k'),
    fun d k ↦ ?_, hz0AtomIcc, fun d k a ↦ ⟨(hNuBin d k a).nonneg, (hNuBin d k a).le_one⟩⟩
  rw [← hz0Sum d k]
  have hsum : ∑ a : A, unitZ0Atom v d k a ∈
      Set.Icc (∑ _a : A, (-M)) (∑ _a : A, M) :=
    ⟨Finset.sum_le_sum fun a _ ↦ (hz0AtomIcc d k a).1,
      Finset.sum_le_sum fun a _ ↦ (hz0AtomIcc d k a).2⟩
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe] using hsum

private lemma isClosed_forall {P α : Type*} [TopologicalSpace P] {Q : α → P → Prop}
    (h : ∀ a, IsClosed {p : P | Q a p}) : IsClosed {p : P | ∀ a, Q a p} := by
  have heq : {p : P | ∀ a, Q a p} = ⋂ a, {p : P | Q a p} := by
    ext p; simp
  rw [heq]
  exact isClosed_iInter h

private lemma isClosed_isBinary_comp {P : Type*} [TopologicalSpace P] {f : P → ℝ}
    (hf : Continuous f) : IsClosed {p : P | Optimization.IsBinary (f p)} := by
  have heq : {p : P | Optimization.IsBinary (f p)} = (f ⁻¹' {0}) ∪ (f ⁻¹' {1}) := by
    ext p; simp [Optimization.isBinary_iff]
  rw [heq]
  exact (isClosed_singleton.preimage hf).union (isClosed_singleton.preimage hf)

private lemma isClosed_isStepMIP_comp {P : Type*} [TopologicalSpace P] (M ε : ℝ)
    {a h : P → ℝ} (ha : Continuous a) (hh : Continuous h) :
    IsClosed {p : P | IsStepMIP M ε (a p) (h p)} := by
  have heq : {p : P | IsStepMIP M ε (a p) (h p)} =
      ((fun p ↦ a p - M * h p) ⁻¹' Set.Iic 0) ∩
      ((fun p ↦ (ε + (-M - ε) * (1 - h p)) - a p) ⁻¹' Set.Iic 0) := by
    ext p
    simp only [Set.mem_ofPred_eq, isStepMIP_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
      sub_nonpos]
  rw [heq]
  exact (isClosed_Iic.preimage (ha.sub (continuous_const.mul hh))).inter
    (isClosed_Iic.preimage
      ((continuous_const.add (continuous_const.mul (continuous_const.sub hh))).sub ha))

private lemma isClosed_isBilinearMIP_comp {P : Type*} [TopologicalSpace P] (M : ℝ)
    {α h z : P → ℝ} (hα : Continuous α) (hh : Continuous h) (hz : Continuous z) :
    IsClosed {p : P | IsBilinearMIP M (α p) (h p) (z p)} := by
  have heq : {p : P | IsBilinearMIP M (α p) (h p) (z p)} =
      ((fun p ↦ z p - (α p + M * (1 - h p))) ⁻¹' Set.Iic 0) ∩
      (((fun p ↦ (α p - M * (1 - h p)) - z p) ⁻¹' Set.Iic 0) ∩
      (((fun p ↦ -M * h p - z p) ⁻¹' Set.Iic 0) ∩
      ((fun p ↦ z p - M * h p) ⁻¹' Set.Iic 0))) := by
    ext p
    simp only [Set.mem_ofPred_eq, isBilinearMIP_iff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Iic, sub_nonpos]
  rw [heq]
  refine (isClosed_Iic.preimage
    (hz.sub (hα.add (continuous_const.mul (continuous_const.sub hh))))).inter
    ((isClosed_Iic.preimage
      ((hα.sub (continuous_const.mul (continuous_const.sub hh))).sub hz)).inter
      ((isClosed_Iic.preimage ((continuous_const.mul hh).sub hz)).inter
        (isClosed_Iic.preimage (hz.sub (continuous_const.mul hh)))))

private lemma isClosed_isSos1_comp {P ι : Type*} [TopologicalSpace P] [Fintype ι]
    {f : ι → P → ℝ} (hf : ∀ i, Continuous (f i)) :
    IsClosed {p : P | Optimization.IsSos1 (fun i ↦ f i p)} := by
  have heq : {p : P | Optimization.IsSos1 (fun i ↦ f i p)} =
      (⋂ i : ι, {p : P | Optimization.IsBinary (f i p)}) ∩
      ((fun p ↦ ∑ i : ι, f i p) ⁻¹' {1}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Optimization.isSos1_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact (isClosed_iInter fun i ↦ isClosed_isBinary_comp (hf i)).inter
    (isClosed_singleton.preimage (continuous_finsetSum _ fun i _ ↦ hf i))

/-- Joint closedness of the SOS1-MIP feasibility relation in `(θ, x, v)`. -/
theorem isClosed_isUnitFeasible_prod [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ) :
    IsClosed {q : (NetworkParams F T K m × (F → ℝ)) × MIPUnitWitness F T K m A |
      IsUnitFeasible A M ε q.1.1 q.1.2 q.2} := by
  let Q := (NetworkParams F T K m × (F → ℝ)) × MIPUnitWitness F T K m A
  let θ_of : Q → NetworkParams F T K m := fun q ↦ q.1.1
  let x_of : Q → (F → ℝ) := fun q ↦ q.1.2
  let v_of : Q → MIPUnitWitness F T K m A := fun q ↦ q.2
  have hθc : Continuous θ_of := continuous_fst.comp continuous_fst
  have hxc : Continuous x_of := continuous_snd.comp continuous_fst
  have hvc : Continuous v_of := continuous_snd
  let S1 : Set Q := {q | ∀ k, Optimization.IsBinary (unitHHid (v_of q) 0 k)}
  let S2 : Set Q := {q | ∀ k,
    IsStepMIP M ε ((∑ d : F, unitZ0 (v_of q) d k) + inputBias (θ_of q) k)
      (unitHHid (v_of q) 0 k)}
  let S3 : Set Q := {q | ∀ d k (a : A),
    IsBilinearMIP M ((a : ℝ) * x_of q d) (unitNu (v_of q) d k a) (unitZ0Atom (v_of q) d k a)}
  let S4 : Set Q := {q | ∀ d k, Optimization.IsSos1 (unitNu (v_of q) d k)}
  let S5 : Set Q := {q | ∀ d k, ∑ a : A, unitZ0Atom (v_of q) d k a = unitZ0 (v_of q) d k}
  let S6 : Set Q := {q | ∀ d k, ∑ a : A, (a : ℝ) * unitNu (v_of q) d k a =
    inputWeights (θ_of q) k d}
  let S7 : Set Q := {q | ∀ ℓ : Fin m, ∀ k, Optimization.IsBinary (unitHHid (v_of q) ℓ.succ k)}
  let S8 : Set Q := {q | ∀ ℓ : Fin m, ∀ k,
    IsStepMIP M ε ((∑ k' : Fin K, unitZH (v_of q) ℓ k k') + hiddenBias (θ_of q) ℓ k)
      (unitHHid (v_of q) ℓ.succ k)}
  let S9 : Set Q := {q | ∀ ℓ : Fin m, ∀ k k',
    IsBilinearMIP M (hiddenWeights (θ_of q) ℓ k k')
      (unitHHid (v_of q) ℓ.castSucc k') (unitZH (v_of q) ℓ k k')}
  let S10 : Set Q := {q | Optimization.IsSos1 (unitHOut (v_of q))}
  let S11 : Set Q := {q | ∀ t,
    IsStepMIP M ε ((∑ k' : Fin K, unitZOut (v_of q) t k') + outputBias (θ_of q) t)
      (unitHOut (v_of q) t)}
  let S12 : Set Q := {q | ∀ t k',
    IsBilinearMIP M (outputWeights (θ_of q) t k')
      (unitHHid (v_of q) ⟨m, Nat.lt_succ_self m⟩ k') (unitZOut (v_of q) t k')}
  have c1 : IsClosed S1 := isClosed_forall fun k ↦
    isClosed_isBinary_comp ((continuous_unitHHid_apply 0 k).comp hvc)
  have c2 : IsClosed S2 := isClosed_forall fun k ↦ isClosed_isStepMIP_comp M ε
    ((continuous_finsetSum _ fun d _ ↦ (continuous_unitZ0_apply d k).comp hvc).add
      ((continuous_inputBias_apply k).comp hθc))
    ((continuous_unitHHid_apply 0 k).comp hvc)
  have c3 : IsClosed S3 := isClosed_forall fun d ↦ isClosed_forall fun k ↦
    isClosed_forall fun a ↦ isClosed_isBilinearMIP_comp M
      (continuous_const.mul ((continuous_apply d).comp hxc))
      ((continuous_unitNu_apply d k a).comp hvc)
      ((continuous_unitZ0Atom_apply d k a).comp hvc)
  have c4 : IsClosed S4 := isClosed_forall fun d ↦ isClosed_forall fun k ↦
    isClosed_isSos1_comp fun a ↦ (continuous_unitNu_apply d k a).comp hvc
  have c5 : IsClosed S5 := isClosed_forall fun d ↦ isClosed_forall fun k ↦ isClosed_eq
    (continuous_finsetSum _ fun a _ ↦ (continuous_unitZ0Atom_apply d k a).comp hvc)
    ((continuous_unitZ0_apply d k).comp hvc)
  have c6 : IsClosed S6 := isClosed_forall fun d ↦ isClosed_forall fun k ↦ isClosed_eq
    (continuous_finsetSum _ fun a _ ↦
      continuous_const.mul ((continuous_unitNu_apply d k a).comp hvc))
    ((continuous_inputWeights_apply k d).comp hθc)
  have c7 : IsClosed S7 := isClosed_forall fun ℓ : Fin m ↦ isClosed_forall fun k ↦
    isClosed_isBinary_comp ((continuous_unitHHid_apply ℓ.succ k).comp hvc)
  have c8 : IsClosed S8 := isClosed_forall fun ℓ : Fin m ↦ isClosed_forall fun k ↦
    isClosed_isStepMIP_comp M ε
      ((continuous_finsetSum _ fun k' _ ↦ (continuous_unitZH_apply ℓ k k').comp hvc).add
        ((continuous_hiddenBias_apply ℓ k).comp hθc))
      ((continuous_unitHHid_apply ℓ.succ k).comp hvc)
  have c9 : IsClosed S9 := isClosed_forall fun ℓ : Fin m ↦ isClosed_forall fun k ↦
    isClosed_forall fun k' ↦ isClosed_isBilinearMIP_comp M
      ((continuous_hiddenWeights_apply ℓ k k').comp hθc)
      ((continuous_unitHHid_apply ℓ.castSucc k').comp hvc)
      ((continuous_unitZH_apply ℓ k k').comp hvc)
  have c10 : IsClosed S10 :=
    isClosed_isSos1_comp fun t ↦ (continuous_unitHOut_apply t).comp hvc
  have c11 : IsClosed S11 := isClosed_forall fun t ↦ isClosed_isStepMIP_comp M ε
    ((continuous_finsetSum _ fun k' _ ↦ (continuous_unitZOut_apply t k').comp hvc).add
      ((continuous_outputBias_apply t).comp hθc))
    ((continuous_unitHOut_apply t).comp hvc)
  have c12 : IsClosed S12 := isClosed_forall fun t ↦ isClosed_forall fun k' ↦
    isClosed_isBilinearMIP_comp M
      ((continuous_outputWeights_apply t k').comp hθc)
      ((continuous_unitHHid_apply ⟨m, Nat.lt_succ_self m⟩ k').comp hvc)
      ((continuous_unitZOut_apply t k').comp hvc)
  have heq : {q : Q | IsUnitFeasible A M ε q.1.1 q.1.2 q.2} =
      (((S1 ∩ S2) ∩ (S3 ∩ S4) ∩ (S5 ∩ S6)) ∩
        ((S7 ∩ S8) ∩ (S9 ∩ S10) ∩ (S11 ∩ S12))) := by
    ext q
    simp only [Set.mem_ofPred_eq, isUnitFeasible_iff, isInputLayerSOS1_iff, Set.mem_inter_iff,
      S1, S2, S3, S4, S5, S6, S7, S8, S9, S10, S11, S12]
    tauto
  rw [heq]
  exact (((c1.inter c2).inter (c3.inter c4)).inter (c5.inter c6)).inter
    (((c7.inter c8).inter (c9.inter c10)).inter (c11.inter c12))

/-- Closedness of each feasible fiber `unitFeasibleSet A M ε θ x`. -/
theorem isClosed_unitFeasibleSet [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ)
    (θ : NetworkParams F T K m) (x : F → ℝ) :
    IsClosed (unitFeasibleSet A M ε θ x) :=
  (isClosed_isUnitFeasible_prod A M ε).preimage (Continuous.prodMk_right (θ, x))

/-- Compactness of each feasible fiber `unitFeasibleSet A M ε θ x` when `0 ≤ M`. -/
theorem isCompact_unitFeasibleSet [Fintype F] [Fintype T] {A : Finset ℝ} {M ε : ℝ}
    (hM : 0 ≤ M) (θ : NetworkParams F T K m) (x : F → ℝ) :
    IsCompact (unitFeasibleSet A M ε θ x) :=
  (isCompact_unitWitnessBox A M).of_isClosed_subset
    (isClosed_unitFeasibleSet A M ε θ x) fun _ hv ↦ hv.mem_unitWitnessBox hM

/-- Parameters inside `paramBox A αL αU βL βU` for which `unitFeasibleSet A M ε θ x` is
nonempty at every covariate vector `x ∈ 𝒳₀`. -/
def feasibleParamBox [Fintype F] [Fintype T] (A : Finset ℝ) (αL αU βL βU M ε : ℝ)
    (𝒳₀ : Set (F → ℝ)) : Set (NetworkParams F T K m) :=
  {θ ∈ paramBox A αL αU βL βU | ∀ x ∈ 𝒳₀, (unitFeasibleSet A M ε θ x).Nonempty}

theorem feasibleParamBox_def [Fintype F] [Fintype T] (A : Finset ℝ) (αL αU βL βU M ε : ℝ)
    (𝒳₀ : Set (F → ℝ)) :
    feasibleParamBox (F := F) (T := T) (K := K) (m := m) A αL αU βL βU M ε 𝒳₀ =
      {θ : NetworkParams F T K m |
        θ ∈ paramBox A αL αU βL βU ∧ ∀ x ∈ 𝒳₀, (unitFeasibleSet A M ε θ x).Nonempty} := by
  rfl

@[simp, grind =]
theorem mem_feasibleParamBox_iff [Fintype F] [Fintype T] {A : Finset ℝ} {αL αU βL βU M ε : ℝ}
    {𝒳₀ : Set (F → ℝ)} {θ : NetworkParams F T K m} :
    θ ∈ feasibleParamBox A αL αU βL βU M ε 𝒳₀ ↔
      θ ∈ paramBox A αL αU βL βU ∧ ∀ x ∈ 𝒳₀, (unitFeasibleSet A M ε θ x).Nonempty := Iff.rfl

private lemma isClosed_exists_isUnitFeasible_fixed_x [Fintype F] [Fintype T] (A : Finset ℝ)
    {M ε : ℝ} (hM : 0 ≤ M) (x : F → ℝ) :
    IsClosed {θ : NetworkParams F T K m | (unitFeasibleSet A M ε θ x).Nonempty} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro θ₀ hθ₀
  let Fset : Set (NetworkParams F T K m × MIPUnitWitness F T K m A) :=
    {p | IsUnitFeasible A M ε p.1 x p.2}
  have hFclosed : IsClosed Fset :=
    (isClosed_isUnitFeasible_prod A M ε).preimage
      ((continuous_fst.prodMk (continuous_const (y := x))).prodMk continuous_snd)
  have hsub : ({θ₀} : Set (NetworkParams F T K m)) ×ˢ unitWitnessBox A M ⊆ Fsetᶜ := by
    rintro ⟨θ, v⟩ ⟨rfl, _⟩ hv
    exact hθ₀ ⟨v, hv⟩
  obtain ⟨U, V, hUo, _, hθ₀U, hBV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_unitWitnessBox A M)
      hFclosed.isOpen_compl hsub
  refine mem_nhds_iff.mpr ⟨U, fun θ hθU ⟨v, hv⟩ ↦ ?_, hUo, hθ₀U rfl⟩
  have hmem : (θ, v) ∈ U ×ˢ V :=
    ⟨hθU, hBV ((mem_unitFeasibleSet_iff.mp hv).mem_unitWitnessBox hM)⟩
  exact hUV hmem (mem_unitFeasibleSet_iff.mp hv)

/-- Compactness of `feasibleParamBox A αL αU βL βU M ε 𝒳₀` for any `0 ≤ M`. -/
theorem isCompact_feasibleParamBox [Fintype F] [Fintype T] (A : Finset ℝ) (αL αU βL βU : ℝ)
    {M ε : ℝ} (hM : 0 ≤ M) (𝒳₀ : Set (F → ℝ)) :
    IsCompact (feasibleParamBox (F := F) (T := T) (K := K) (m := m) A αL αU βL βU M ε 𝒳₀) := by
  have heq : feasibleParamBox (F := F) (T := T) (K := K) (m := m) A αL αU βL βU M ε 𝒳₀ =
      paramBox A αL αU βL βU ∩ ⋂ x ∈ 𝒳₀,
        {θ : NetworkParams F T K m | (unitFeasibleSet A M ε θ x).Nonempty} := by
    ext θ
    simp only [mem_feasibleParamBox_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact (isCompact_paramBox A αL αU βL βU).inter_right
    (isClosed_biInter fun x _ ↦ isClosed_exists_isUnitFeasible_fixed_x A hM x)

private lemma exists_isUnitFeasible_of_output [Fintype F] [Fintype T] {A : Finset ℝ} {M ε : ℝ}
    {θ : NetworkParams F T K m} {x : F → ℝ}
    (hwA : HasFiniteInputAlphabet A θ)
    (hwH : ∀ ℓ k k', |hiddenWeights θ ℓ k k'| ≤ M)
    (hwOut : ∀ t k', |outputWeights θ t k'| ≤ M)
    (h0Step : IsInputLayerSOS1 A M θ x (hiddenEval θ x 0)
      (fun d k ↦ inputWeights θ k d * x d)
      (fun d k a ↦ ((a : ℝ) * x d) *
        if a = ⟨inputWeights θ k d, (hasFiniteInputAlphabet_iff A θ).mp hwA k d⟩ then 1 else 0)
      (fun d k a ↦
        if a = ⟨inputWeights θ k d, (hasFiniteInputAlphabet_iff A θ).mp hwA k d⟩ then 1 else 0)
      ε)
    (hhStep : ∀ ℓ k, IsStepMIP M ε (hiddenPreactivation θ x ℓ k) (hiddenEval θ x ℓ.succ k))
    (t₀ : T) (ht₀ : IsStepMIP M ε (outputPreactivation θ x t₀) 1)
    (hOther : ∀ t ≠ t₀, IsStepMIP M ε (outputPreactivation θ x t) 0) :
    ∃ v : MIPUnitWitness F T K m A, IsUnitFeasible A M ε θ x v := by
  classical
  let hOut : T → ℝ := fun t ↦ if t = t₀ then 1 else 0
  let aStar : Fin K → F → A := fun k d ↦
    ⟨inputWeights θ k d, (hasFiniteInputAlphabet_iff A θ).mp hwA k d⟩
  refine ⟨mkMIPUnitWitness (hiddenEval θ x)
    (fun ℓ k k' ↦ hiddenWeights θ ℓ k k' * hiddenEval θ x ℓ.castSucc k')
    hOut (fun t k' ↦ outputWeights θ t k' * hiddenEval θ x ⟨m, Nat.lt_succ_self m⟩ k')
    (fun d k ↦ inputWeights θ k d * x d)
    (fun d k a ↦ ((a : ℝ) * x d) * if a = aStar k d then 1 else 0)
    (fun d k a ↦ if a = aStar k d then 1 else 0), ?_⟩
  refine ⟨h0Step, fun ℓ k ↦ isBinary_hiddenEval θ x ℓ.succ k, fun ℓ k ↦ ?_, fun ℓ k k' ↦ ?_,
    Optimization.isSos1_single t₀, fun t ↦ ?_, fun t k' ↦ ?_⟩
  · simpa [hiddenPreactivation_def] using hhStep ℓ k
  · exact (isBilinearMIP_iff_eq_mul (hwH ℓ k k')
      (isBinary_hiddenEval θ x ℓ.castSucc k')).mpr rfl
  · by_cases ht : t = t₀
    · subst ht; simpa [hOut, outputPreactivation_def] using ht₀
    · simpa [hOut, ht, outputPreactivation_def] using hOther t ht
  · exact (isBilinearMIP_iff_eq_mul (hwOut t k')
      (isBinary_hiddenEval θ x ⟨m, Nat.lt_succ_self m⟩ k')).mpr rfl

/-- Completeness of `unitFeasibleSet` at tolerance `ε = 0`: whenever weights, input products,
and preactivations lie in `[-M, M]`, at least one output preactivation is nonnegative, and at
most one output preactivation is strictly positive, `unitFeasibleSet A M 0 θ x` is nonempty. -/
theorem exists_isUnitFeasible_zero_eps [Fintype F] [Fintype T] {A : Finset ℝ} {M : ℝ}
    {θ : NetworkParams F T K m} {x : F → ℝ}
    (hwA : HasFiniteInputAlphabet A θ) (hBound : ∀ d : F, ∀ a ∈ A, |a * x d| ≤ M)
    (hwH : ∀ ℓ k k', |hiddenWeights θ ℓ k k'| ≤ M)
    (hwOut : ∀ t k', |outputWeights θ t k'| ≤ M)
    (hb0 : ∀ k, |inputPreactivation θ x k| ≤ M)
    (hbH : ∀ ℓ k, |hiddenPreactivation θ x ℓ k| ≤ M)
    (hbOut : ∀ t, |outputPreactivation θ x t| ≤ M)
    (t₀ : T) (ht₀ : 0 ≤ outputPreactivation θ x t₀)
    (hOther : ∀ t ≠ t₀, outputPreactivation θ x t ≤ 0) :
    (unitFeasibleSet A M 0 θ x).Nonempty := by
  classical
  let aStar : Fin K → F → A := fun k d ↦
    ⟨inputWeights θ k d, (hasFiniteInputAlphabet_iff A θ).mp hwA k d⟩
  let ν : F → Fin K → A → ℝ := fun d k a ↦ if a = aStar k d then 1 else 0
  have h0Step : IsInputLayerSOS1 A M θ x (hiddenEval θ x 0)
      (fun d k ↦ inputWeights θ k d * x d) (fun d k a ↦ ((a : ℝ) * x d) * ν d k a) ν 0 := by
    rw [isInputLayerSOS1_iff]
    refine ⟨fun k ↦ isBinary_hiddenEval θ x 0 k, fun k ↦ ?_,
      fun d k a ↦ (isBilinearMIP_iff_eq_mul (hBound d a.1 a.2)
        (Optimization.isBinary_ite _)).mpr rfl,
      fun d k ↦ Optimization.isSos1_single (aStar k d),
      fun d k ↦ by simp [ν, aStar], fun d k ↦ by simp [ν, aStar]⟩
    simpa [inputPreactivation_def, hiddenEval_zero] using isStepMIP_zero_eps_of_le (hb0 k)
  refine exists_isUnitFeasible_of_output hwA hwH hwOut h0Step
    (fun ℓ k ↦ by rw [hiddenEval_succ]; exact isStepMIP_zero_eps_of_le (hbH ℓ k))
    t₀ ?_ fun t ht ↦ ?_
  · rw [isStepMIP_iff, mul_one]; refine ⟨(abs_le.mp (hbOut t₀)).2, by linarith⟩
  · rw [isStepMIP_iff]; refine ⟨by linarith [hOther t ht], by linarith [(abs_le.mp (hbOut t)).1]⟩

/-- Completeness of `unitFeasibleSet` at tolerance `0 < ε`: whenever weights, input products, and
preactivations lie in `[-M, M]`, hidden preactivations avoid `[0, ε)`, one output preactivation
is `≥ ε`, and all other output preactivations are `≤ 0`, `unitFeasibleSet A M ε θ x` is nonempty.
-/
theorem exists_isUnitFeasible_pos [Fintype F] [Fintype T] {A : Finset ℝ} {M ε : ℝ} (hε : 0 < ε)
    {θ : NetworkParams F T K m} {x : F → ℝ}
    (hwA : HasFiniteInputAlphabet A θ) (hBound : ∀ d : F, ∀ a ∈ A, |a * x d| ≤ M)
    (hwH : ∀ ℓ k k', |hiddenWeights θ ℓ k k'| ≤ M)
    (hwOut : ∀ t k', |outputWeights θ t k'| ≤ M)
    (hb0 : ∀ k, |inputPreactivation θ x k| ≤ M ∧
      (inputPreactivation θ x k < 0 ∨ ε ≤ inputPreactivation θ x k))
    (hbH : ∀ ℓ k, |hiddenPreactivation θ x ℓ k| ≤ M ∧
      (hiddenPreactivation θ x ℓ k < 0 ∨ ε ≤ hiddenPreactivation θ x ℓ k))
    (hbOut : ∀ t, |outputPreactivation θ x t| ≤ M)
    (t₀ : T) (ht₀ : ε ≤ outputPreactivation θ x t₀)
    (hOther : ∀ t ≠ t₀, outputPreactivation θ x t ≤ 0) :
    (unitFeasibleSet A M ε θ x).Nonempty := by
  classical
  let aStar : Fin K → F → A := fun k d ↦
    ⟨inputWeights θ k d, (hasFiniteInputAlphabet_iff A θ).mp hwA k d⟩
  let ν : F → Fin K → A → ℝ := fun d k a ↦ if a = aStar k d then 1 else 0
  have h0Step : IsInputLayerSOS1 A M θ x (hiddenEval θ x 0)
      (fun d k ↦ inputWeights θ k d * x d) (fun d k a ↦ ((a : ℝ) * x d) * ν d k a) ν ε := by
    rw [isInputLayerSOS1_iff]
    refine ⟨fun k ↦ isBinary_hiddenEval θ x 0 k, fun k ↦ ?_,
      fun d k a ↦ (isBilinearMIP_iff_eq_mul (hBound d a.1 a.2)
        (Optimization.isBinary_ite _)).mpr rfl,
      fun d k ↦ Optimization.isSos1_single (aStar k d),
      fun d k ↦ by simp [ν, aStar], fun d k ↦ by simp [ν, aStar]⟩
    simpa [inputPreactivation_def, hiddenEval_zero] using
      (isStepMIP_iff_eq_heaviside hε (hb0 k).1 (hb0 k).2
        ((Optimization.isBinary_iff _).mpr (NeuralNetwork.heaviside_eq_zero_or_one _))).mpr rfl
  refine exists_isUnitFeasible_of_output hwA hwH hwOut h0Step
    (fun ℓ k ↦ by
      rw [hiddenEval_succ]
      exact (isStepMIP_iff_eq_heaviside hε (hbH ℓ k).1 (hbH ℓ k).2
        ((Optimization.isBinary_iff _).mpr (NeuralNetwork.heaviside_eq_zero_or_one _))).mpr rfl)
    t₀ ?_ fun t ht ↦ ?_
  · rw [isStepMIP_iff, mul_one]; refine ⟨by simpa using (abs_le.mp (hbOut t₀)).2, by linarith⟩
  · rw [isStepMIP_iff]; refine ⟨by linarith [hOther t ht], by linarith [(abs_le.mp (hbOut t)).1]⟩

end Feasibility

end Papers.arxiv_2402_18851

end
