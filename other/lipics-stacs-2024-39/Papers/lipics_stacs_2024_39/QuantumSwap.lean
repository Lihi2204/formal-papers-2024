module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Papers.lipics_stacs_2024_39.QuantumProto
public import Papers.lipics_stacs_2024_39.QuantumQAEProto

import CslibFrontier.Computability.Communication.Protocol
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_stacs_2024_39.ClassicalSampling
import Papers.lipics_stacs_2024_39.QuantumOracle
import Papers.lipics_stacs_2024_39.QuantumQAE
import Papers.lipics_stacs_2024_39.QuantumStep

/-!
# Player-Swap, Symmetry Helpers, and Generic QAE Gap Sampler

This module provides unentanglement-preserving protocol symmetries for `PublicCoinQuantum`
(`publicCoinQuantum_comap_solves`, `publicCoinQuantum_flipOutput_solves`,
`publicCoinQuantum_swapPlayers`) together with the generic QAE gap sampler
`qaeGapSampleProto_solves` used by Lemma 21 (`QuantumAmpEst`).
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Cslib.Quantum Finset Real

/-! ### Unentanglement-Preserving Symmetries for `PublicCoinQuantum` -/

theorem publicCoinQuantum_cost_le_of_support {X Y : Type*} (μ : PublicCoinQuantum X Y)
    {C : ℕ} (hc : ∀ P ∈ μ.support, P.cost ≤ C) : μ.cost ≤ (C : ℕ∞) :=
  PMF.maxCost_le_iff.mpr fun P hP ↦ Nat.cast_le.mpr (hc P hP)

theorem publicCoinQuantum_isUnentangled_comap {X Y X' Y' : Type*}
    (α : X' → X) (β : Y' → Y) {μ : PublicCoinQuantum X Y} (hu : μ.IsUnentangled) :
    PublicCoinQuantum.IsUnentangled (μ.map (QuantumProtocol.comap α β) : PublicCoinQuantum X' Y')
      := by
  intro Q hQ
  rw [PMF.mem_support_map_iff] at hQ
  obtain ⟨P, hP, rfl⟩ := hQ
  exact QuantumProtocol.isUnentangled_comap α β (hu P hP)

theorem publicCoinQuantum_isUnentangled_flip {X Y : Type*}
    {μ : PublicCoinQuantum X Y} (hu : μ.IsUnentangled) :
    PublicCoinQuantum.IsUnentangled (μ.map QuantumProtocol.flipOutput : PublicCoinQuantum X Y) := by
  intro Q hQ
  rw [PMF.mem_support_map_iff] at hQ
  obtain ⟨P, hP, rfl⟩ := hQ
  exact QuantumProtocol.isUnentangled_flipOutput (hu P hP)

theorem publicCoinQuantum_acceptProb_map_uniform {X Y α : Type*}
    [Fintype α] [Nonempty α] (g : α → QuantumProtocol X Y) (x : X) (y : Y) :
    PublicCoinQuantum.acceptProb ((PMF.uniformOfFintype α).map g : PublicCoinQuantum X Y) x y =
      (Fintype.card α : ℝ)⁻¹ * ∑ v : α, (g v).acceptProb x y := by
  classical
  rw [PublicCoinQuantum.acceptProb_def]
  let img : Finset (QuantumProtocol X Y) := univ.image g
  rw [tsum_eq_sum (s := img)]
  · have hsum_each : ∀ Q : QuantumProtocol X Y,
        (((PMF.uniformOfFintype α).map g) Q).toReal * Q.acceptProb x y =
          ∑ v ∈ univ.filter (fun v ↦ g v = Q),
            (Fintype.card α : ℝ)⁻¹ * (g v).acceptProb x y := by
      intro Q
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by
        split_ifs
        · exact (PMF.uniformOfFintype α).apply_ne_top _
        · exact ENNReal.zero_ne_top)]
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : Q = g v <;>
        simp [hv, eq_comm, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hsum_each]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset α)) (t := img)
      (fun v _ ↦ Finset.mem_image_of_mem g (mem_univ v))
      (fun v ↦ (Fintype.card α : ℝ)⁻¹ * (g v).acceptProb x y)
    rw [Finset.mul_sum]
    exact hfib
  · intro Q hQ
    have hzero : ((PMF.uniformOfFintype α).map g) Q = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun hgv ↦ ?_
      exact absurd (mem_image.mpr ⟨v, mem_univ v, hgv.symm⟩) hQ
    simp [hzero]

private def swapEmbB (dB : ℕ) : Bool × Fin dB ≃ Fin (2 * dB) :=
  (boolFinTwoEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

private def swapChanAliceEquiv (d : ℕ) : Fin d × Bool ≃ Bool × Fin d :=
  Equiv.prodComm (Fin d) Bool

private def swapLiftEquiv (dB : ℕ) : Bool × (Bool × Fin dB) ≃ Fin (2 * dB) × Bool where
  toFun p := (swapEmbB dB (p.1, p.2.2), p.2.1)
  invFun q := let p := (swapEmbB dB).symm q.1; (p.1, (q.2, p.2))
  left_inv p := by simp
  right_inv q := by simp

private def swapOutEquiv (dB : ℕ) : (Bool × Fin dB) × Bool ≃ Fin (2 * dB) × Bool where
  toFun p := (swapEmbB dB p.1, p.2)
  invFun q := ((swapEmbB dB).symm q.1, q.2)
  left_inv p := by simp
  right_inv q := by simp

private noncomputable def swapLiftStep {X Y : Type*} {dA dB : ℕ} :
    QuantumStep X Y dA dB → QuantumStep Y X (2 * dB) dA
  | .alice U => .bob fun x ↦ conjUnitary (swapChanAliceEquiv dA) (U x)
  | .bob V => .alice fun y ↦ conjUnitary (swapLiftEquiv dB) (controlledFiberUnitary fun _ ↦ V y)

private noncomputable def swapFinalStep1 {X Y : Type*} (P : QuantumProtocol X Y) :
    QuantumStep Y X (2 * P.dB) P.dA :=
  .alice fun y ↦ conjUnitary (swapLiftEquiv P.dB) (controlledFiberUnitary fun _ ↦ P.finalB y)

private noncomputable def swapFinalPerm {X Y : Type*} (P : QuantumProtocol X Y) (y : Y) :
    Equiv.Perm ((Bool × Fin P.dB) × Bool) where
  toFun p := ((p.2, p.1.2), Bool.xor p.1.1 (decide ((p.2, p.1.2) ∈ P.accept y)))
  invFun q := ((Bool.xor q.2 (decide (q.1 ∈ P.accept y)), q.1.2), q.1.1)
  left_inv p := by
    rcases p with ⟨⟨ans, b⟩, ch⟩
    cases ans <;> cases hd : decide ((ch, b) ∈ P.accept y) <;> simp [hd]
  right_inv q := by
    rcases q with ⟨⟨ch, b⟩, ans⟩
    cases ans <;> cases hd : decide ((ch, b) ∈ P.accept y) <;> simp [hd]

private noncomputable def swapFinalStep2 {X Y : Type*} (P : QuantumProtocol X Y) :
    QuantumStep Y X (2 * P.dB) P.dA :=
  .alice fun y ↦ conjUnitary (swapOutEquiv P.dB) (permUnitary (swapFinalPerm P y))

private noncomputable def swapEmbed (dA dB : ℕ)
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    EuclideanSpace ℂ (Fin (2 * dB) × Bool × Fin dA) :=
  WithLp.toLp 2 fun (a', ch, b') ↦
    let (ans, b) := (swapEmbB dB).symm a'
    if ans = false then ψ.ofLp (b', ch, b) else 0

private noncomputable def swapQuantumProto {X Y : Type*} (P : QuantumProtocol X Y) :
    QuantumProtocol Y X :=
  let embB := swapEmbB P.dB
  let initVec : EuclideanSpace ℂ (Fin (2 * P.dB) × Fin P.dA) :=
    WithLp.toLp 2 fun (a', b') ↦
      let (ans, b) := embB.symm a'
      if ans = false then P.init.ofLp (b', b) else 0
  have hnorm : ‖initVec‖ = 1 := by
    have hsq : ‖initVec‖ ^ 2 = ‖P.init‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcomm : (∑ x : Fin P.dA × Fin P.dB, ‖P.init.ofLp x‖ ^ 2) =
          ∑ b : Fin P.dB, ∑ a : Fin P.dA, ‖P.init.ofLp (a, b)‖ ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      rw [hcomm]
      rw [← Equiv.sum_comp (embB.prodCongr (Equiv.refl (Fin P.dA)))]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      have hsumT : (∑ b : Fin P.dB, ∑ a : Fin P.dA,
          ‖initVec.ofLp ((embB.prodCongr (Equiv.refl (Fin P.dA))) ((true, b), a))‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ by
          have hfe : ((embB.prodCongr (Equiv.refl (Fin P.dA))) ((true, b), a)) =
              (embB (true, b), a) := rfl
          dsimp only [initVec]
          rw [hfe, embB.symm_apply_apply]
          simp
      rw [hsumT, zero_add]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hfe : ((embB.prodCongr (Equiv.refl (Fin P.dA))) ((false, b), a)) =
          (embB (false, b), a) := rfl
      dsimp only [initVec]
      rw [hfe, embB.symm_apply_apply]
      rfl
    rw [P.norm_init, one_pow] at hsq
    nlinarith [norm_nonneg initVec]
  { dA := 2 * P.dB
    dB := P.dA
    init := initVec
    norm_init := hnorm
    initA := fun y ↦ conjUnitary embB (controlledFiberUnitary fun _ ↦ P.initB y)
    initB := fun x ↦ P.initA x
    steps := P.steps.map swapLiftStep ++ [swapFinalStep1 P, swapFinalStep2 P]
    finalB := fun _ ↦ LinearIsometryEquiv.refl _ _
    accept := fun _ ↦ univ.filter fun p : Bool × Fin P.dA ↦ p.1 = true }

private theorem swapQuantumProto_cost {X Y : Type*} (P : QuantumProtocol X Y) :
    (swapQuantumProto P).cost = P.cost + 2 := by
  rw [QuantumProtocol.cost_def, QuantumProtocol.cost_def]
  simp [swapQuantumProto]

private theorem swapQuantumProto_isUnentangled {X Y : Type*} {P : QuantumProtocol X Y}
    (hu : P.IsUnentangled) : (swapQuantumProto P).IsUnentangled := by
  obtain ⟨ψA, ψB, hA, hB, hprod⟩ := hu
  let embB := swapEmbB P.dB
  let φA : EuclideanSpace ℂ (Fin (2 * P.dB)) :=
    WithLp.toLp 2 fun a' ↦
      let (ans, b) := embB.symm a'
      if ans = false then ψB.ofLp b else 0
  have hφA : ‖φA‖ = 1 := by
    have hsq : ‖φA‖ ^ 2 = ‖ψB‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp embB]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      have h0 : (∑ b : Fin P.dB, ‖φA.ofLp (embB (true, b))‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [φA]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [φA]
    rw [hB, one_pow] at hsq
    nlinarith [norm_nonneg φA]
  refine ⟨φA, ψA, hφA, hA, fun a' b' ↦ ?_⟩
  rcases hba : embB.symm a' with ⟨ans, b⟩
  change (let p := embB.symm a'; if p.1 = false then P.init.ofLp (b', p.2) else 0) =
    (let p := embB.symm a'; if p.1 = false then ψB.ofLp p.2 else 0) * ψA.ofLp b'
  rw [hba]
  dsimp only
  cases ans
  · simp [hprod b' b, mul_comm]
  · simp

private theorem swapLiftBob_eq {X Y : Type*} {dA dB : ℕ} (y : Y) (x : X)
    (V : EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    applyStep y x (.alice fun _ ↦
        conjUnitary (swapLiftEquiv dB) (controlledFiberUnitary fun _ ↦ V))
      (swapEmbed dA dB ψ) =
    swapEmbed dA dB (liftBobChannel V ψ) := by
  ext ⟨a', ch, b'⟩
  have hL0 : (applyStep y x (.alice fun _ ↦
        conjUnitary (swapLiftEquiv dB) (controlledFiberUnitary fun _ ↦ V))
      (swapEmbed dA dB ψ)).ofLp (a', ch, b') =
    (conjUnitary (swapLiftEquiv dB) (controlledFiberUnitary fun _ ↦ V)
      (WithLp.toLp 2 fun q : Fin (2 * dB) × Bool ↦
        (swapEmbed dA dB ψ).ofLp (q.1, q.2, b'))).ofLp (a', ch) := rfl
  rw [hL0, conjUnitary_apply]
  rcases hba : (swapEmbB dB).symm a' with ⟨ans, b⟩
  have hsymm : (swapLiftEquiv dB).symm (a', ch) = (ans, (ch, b)) := by
    simp [swapLiftEquiv, hba]
  rw [hsymm, controlledFiberUnitary_apply]
  have hin : (WithLp.toLp 2 fun q : Bool × Fin dB ↦
        (equivUnitary (swapLiftEquiv dB).symm
          (WithLp.toLp 2 fun q₁ : Fin (2 * dB) × Bool ↦
            (swapEmbed dA dB ψ).ofLp (q₁.1, q₁.2, b'))).ofLp (ans, q)) =
      if ans = false then WithLp.toLp 2 fun q : Bool × Fin dB ↦ ψ.ofLp (b', q.1, q.2)
      else 0 := by
    ext ⟨c₁, b₁⟩
    rw [equivUnitary_apply]
    have harg : (swapLiftEquiv dB).symm.symm (ans, (c₁, b₁)) =
        (swapEmbB dB (ans, b₁), c₁) := by
      simp [swapLiftEquiv]
    rw [harg]
    change (let p := (swapEmbB dB).symm (swapEmbB dB (ans, b₁));
        if p.1 = false then ψ.ofLp (b', c₁, p.2) else 0) = _
    rw [(swapEmbB dB).symm_apply_apply]
    cases ans <;> simp
  rw [hin]
  dsimp only [swapEmbed]
  rw [hba]
  cases ans
  · simp only [↓reduceIte]; rfl
  · simp only [Bool.true_eq_false, ↓reduceIte, map_zero]; rfl

private theorem swapFoldSteps_eq {X Y : Type*} {dA dB : ℕ} (y : Y) (x : X)
    (l : List (QuantumStep X Y dA dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    (l.map swapLiftStep).foldl (fun φ s ↦ applyStep y x s φ) (swapEmbed dA dB ψ) =
      swapEmbed dA dB (l.foldl (fun φ s ↦ applyStep x y s φ) ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s rest ih =>
    have hstep : applyStep y x (swapLiftStep s) (swapEmbed dA dB ψ) =
        swapEmbed dA dB (applyStep x y s ψ) := by
      cases s with
      | alice U =>
        ext ⟨a', ch, b'⟩
        have hL0 : (applyStep y x (swapLiftStep (.alice U))
              (swapEmbed dA dB ψ)).ofLp (a', ch, b') =
            (conjUnitary (swapChanAliceEquiv dA) (U x)
              (WithLp.toLp 2 fun q : Bool × Fin dA ↦
                (swapEmbed dA dB ψ).ofLp (a', q.1, q.2))).ofLp (ch, b') := rfl
        rw [hL0, conjUnitary_apply]
        have hsymm : (swapChanAliceEquiv dA).symm (ch, b') = (b', ch) := rfl
        rw [hsymm]
        rcases hba : (swapEmbB dB).symm a' with ⟨ans, b⟩
        have hin : (equivUnitary (swapChanAliceEquiv dA).symm
              (WithLp.toLp 2 fun q : Bool × Fin dA ↦
                (swapEmbed dA dB ψ).ofLp (a', q.1, q.2))) =
            if ans = false then WithLp.toLp 2 fun q : Fin dA × Bool ↦ ψ.ofLp (q.1, q.2, b)
            else 0 := by
          ext ⟨a₁, c₁⟩
          rw [equivUnitary_apply]
          change (let p := (swapEmbB dB).symm a';
              if p.1 = false then ψ.ofLp (a₁, c₁, p.2) else 0) = _
          rw [hba]
          cases ans <;> simp
        rw [hin]
        dsimp only [swapEmbed]
        rw [hba]
        cases ans
        · simp only [↓reduceIte]; rfl
        · simp only [Bool.true_eq_false, ↓reduceIte, map_zero]; rfl
      | bob V => exact swapLiftBob_eq y x (V y) ψ
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep, ih]

private noncomputable def swapInitState {X Y : Type*} (P : QuantumProtocol X Y) :
    EuclideanSpace ℂ (Fin (2 * P.dB) × Bool × Fin P.dA) :=
  WithLp.toLp 2 fun p ↦
    if p.2.1 then 0
    else let (ans, b) := (swapEmbB P.dB).symm p.1
      if ans = false then P.init.ofLp (p.2.2, b) else 0

private theorem swapInit_eq {X Y : Type*} (P : QuantumProtocol X Y) (y : Y) (x : X) :
    liftBobWorkspace (P.initA x)
      (liftAliceWorkspace
        (conjUnitary (swapEmbB P.dB) (controlledFiberUnitary fun _ ↦ P.initB y))
        (swapInitState P)) =
    swapEmbed P.dA P.dB
      (liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x) P.initState)) := by
  classical
  let initS := swapInitState P
  ext ⟨a', ch, b'⟩
  have hL0 : (liftBobWorkspace (P.initA x)
        (liftAliceWorkspace
          (conjUnitary (swapEmbB P.dB) (controlledFiberUnitary fun _ ↦ P.initB y)) initS)).ofLp
        (a', ch, b') =
      ((P.initA x) (WithLp.toLp 2 fun b₁ : Fin P.dA ↦
        (liftAliceWorkspace
          (conjUnitary (swapEmbB P.dB) (controlledFiberUnitary fun _ ↦ P.initB y)) initS).ofLp
          (a', ch, b₁))).ofLp b' := rfl
  rw [hL0]
  rcases hba : (swapEmbB P.dB).symm a' with ⟨ans, b⟩
  have hA_step : ∀ b₁ : Fin P.dA,
      (liftAliceWorkspace
        (conjUnitary (swapEmbB P.dB) (controlledFiberUnitary fun _ ↦ P.initB y)) initS).ofLp
        (a', ch, b₁) =
      if ch = false ∧ ans = false then
        ((P.initB y) (WithLp.toLp 2 fun q : Fin P.dB ↦ P.init.ofLp (b₁, q))).ofLp b
      else 0 := fun b₁ ↦ by
    have h1 : (liftAliceWorkspace
          (conjUnitary (swapEmbB P.dB) (controlledFiberUnitary fun _ ↦ P.initB y)) initS).ofLp
          (a', ch, b₁) =
        (conjUnitary (swapEmbB P.dB) (controlledFiberUnitary fun _ ↦ P.initB y)
          (WithLp.toLp 2 fun a₁ : Fin (2 * P.dB) ↦
            initS.ofLp (a₁, ch, b₁))).ofLp a' := rfl
    rw [h1, conjUnitary_apply, hba, controlledFiberUnitary_apply]
    have hin : (WithLp.toLp 2 fun q : Fin P.dB ↦
          (equivUnitary (swapEmbB P.dB).symm (WithLp.toLp 2 fun a₁ : Fin (2 * P.dB) ↦
            initS.ofLp (a₁, ch, b₁))).ofLp (ans, q)) =
        if ch = false ∧ ans = false then WithLp.toLp 2 fun q : Fin P.dB ↦ P.init.ofLp (b₁, q)
        else 0 := by
      refine PiLp.ext fun q ↦ ?_
      rw [equivUnitary_apply]
      have hterm : (WithLp.toLp 2 fun a₁ : Fin (2 * P.dB) ↦ initS.ofLp (a₁, ch, b₁)).ofLp
          ((swapEmbB P.dB).symm.symm (ans, q)) =
          if ch then 0 else if ans = false then P.init.ofLp (b₁, q) else 0 := by
        dsimp only [initS, swapInitState]
        simp [(swapEmbB P.dB).symm_apply_apply]
      change (WithLp.toLp 2 fun a₁ : Fin (2 * P.dB) ↦ initS.ofLp (a₁, ch, b₁)).ofLp
          ((swapEmbB P.dB).symm.symm (ans, q)) = _
      rw [hterm]
      cases ch <;> cases ans <;> simp
    rw [hin]
    split_ifs
    · rfl
    · simp [map_zero]
  simp_rw [hA_step]
  have hR0 : (swapEmbed P.dA P.dB (liftBobWorkspace (P.initB y)
        (liftAliceWorkspace (P.initA x) P.initState))).ofLp (a', ch, b') =
      if ans = false then
        ((P.initB y) (WithLp.toLp 2 fun q : Fin P.dB ↦
          if ch = false then
            ((P.initA x) (WithLp.toLp 2 fun a : Fin P.dA ↦ P.init.ofLp (a, q))).ofLp b'
          else 0)).ofLp b
      else 0 := by
    dsimp only [swapEmbed]
    rw [liftBobWorkspace_apply, hba]
    cases ans
    · simp only [↓reduceIte]
      refine congrArg (fun v : EuclideanSpace ℂ (Fin P.dB) ↦ ((P.initB y) v).ofLp b) ?_
      refine PiLp.ext fun q ↦ ?_
      cases ch
      · rw [liftAliceWorkspace_apply]; simp_rw [QuantumProtocol.initState_apply]; simp
      · change ((P.initA x) (WithLp.toLp 2 fun a : Fin P.dA ↦
          (P.initState).ofLp (a, true, q))).ofLp b' = 0
        have hz : (WithLp.toLp 2 fun a : Fin P.dA ↦ (P.initState).ofLp (a, true, q)) = 0 := by
          ext a; rw [QuantumProtocol.initState_apply]; simp
        rw [hz, map_zero]; rfl
    · simp only [Bool.true_eq_false, ↓reduceIte]
  rw [hR0]
  cases ch <;> cases ans
  · simp only [↓reduceIte]
    have hbasis_A : ∀ (v : Fin P.dA → ℂ),
        WithLp.toLp 2 v = ∑ b₁ : Fin P.dA,
          v b₁ • WithLp.toLp 2 (Pi.single b₁ (1 : ℂ) : Fin P.dA → ℂ) := fun v ↦ by
      ext i; simp only [ofLp_sum, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (mem_univ i) hi
    have hbasis_B : ∀ (w : Fin P.dB → ℂ),
        WithLp.toLp 2 w = ∑ q : Fin P.dB,
          w q • WithLp.toLp 2 (Pi.single q (1 : ℂ) : Fin P.dB → ℂ) := fun w ↦ by
      ext j; simp only [ofLp_sum, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro hj; exact absurd (mem_univ j) hj
    have hL_sum :
        ((P.initA x) (WithLp.toLp 2 fun b₁ : Fin P.dA ↦
          ((P.initB y) (WithLp.toLp 2 fun q : Fin P.dB ↦ P.init.ofLp (b₁, q))).ofLp b)).ofLp b' =
        ∑ b₁ : Fin P.dA, ∑ q : Fin P.dB,
          P.init.ofLp (b₁, q) *
            ((P.initA x) (WithLp.toLp 2 (Pi.single b₁ (1 : ℂ) : Fin P.dA → ℂ))).ofLp b' *
            ((P.initB y) (WithLp.toLp 2 (Pi.single q (1 : ℂ) : Fin P.dB → ℂ))).ofLp b := by
      conv_lhs =>
        rw [hbasis_A (fun b₁ ↦
          ((P.initB y) (WithLp.toLp 2 fun q : Fin P.dB ↦ P.init.ofLp (b₁, q))).ofLp b),
          map_sum]
      rw [ofLp_sum]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      conv_lhs =>
        rw [hbasis_B (fun q ↦ P.init.ofLp (b₁, q)), map_sum]
      rw [ofLp_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      ring
    have hR_sum :
        ((P.initB y) (WithLp.toLp 2 fun q : Fin P.dB ↦
          ((P.initA x) (WithLp.toLp 2 fun a : Fin P.dA ↦ P.init.ofLp (a, q))).ofLp b')).ofLp b =
        ∑ b₁ : Fin P.dA, ∑ q : Fin P.dB,
          P.init.ofLp (b₁, q) *
            ((P.initA x) (WithLp.toLp 2 (Pi.single b₁ (1 : ℂ) : Fin P.dA → ℂ))).ofLp b' *
            ((P.initB y) (WithLp.toLp 2 (Pi.single q (1 : ℂ) : Fin P.dB → ℂ))).ofLp b := by
      conv_lhs =>
        rw [hbasis_B (fun q ↦
          ((P.initA x) (WithLp.toLp 2 fun a : Fin P.dA ↦ P.init.ofLp (a, q))).ofLp b'),
          map_sum]
      rw [ofLp_sum]
      have hstep : (∑ q : Fin P.dB,
          (((P.initA x) (WithLp.toLp 2 fun a : Fin P.dA ↦ P.init.ofLp (a, q))).ofLp b' •
            (P.initB y) (WithLp.toLp 2 (Pi.single q (1 : ℂ) : Fin P.dB → ℂ))).ofLp b) =
        ∑ q : Fin P.dB, ∑ b₁ : Fin P.dA,
          P.init.ofLp (b₁, q) *
            ((P.initA x) (WithLp.toLp 2 (Pi.single b₁ (1 : ℂ) : Fin P.dA → ℂ))).ofLp b' *
            ((P.initB y) (WithLp.toLp 2 (Pi.single q (1 : ℂ) : Fin P.dB → ℂ))).ofLp b := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [PiLp.smul_apply, smul_eq_mul]
        conv_lhs =>
          rw [hbasis_A (fun a ↦ P.init.ofLp (a, q)), map_sum]
        rw [ofLp_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      simp_rw [map_smul]
      rw [hstep, Finset.sum_comm]
    exact hL_sum.trans hR_sum.symm
  · simp only [Bool.true_eq_false, and_false, ↓reduceIte]
    change ((P.initA x) (0 : EuclideanSpace ℂ (Fin P.dA))).ofLp b' = 0
    rw [map_zero]; rfl
  · simp only [Bool.true_eq_false, false_and, ↓reduceIte]
    have hzero : (WithLp.toLp 2 fun _ : Fin P.dB ↦ (0 : ℂ)) = 0 := rfl
    change ((P.initA x) (0 : EuclideanSpace ℂ (Fin P.dA))).ofLp b' =
      ((P.initB y) (WithLp.toLp 2 fun _ : Fin P.dB ↦ (0 : ℂ))).ofLp b
    rw [hzero, map_zero, map_zero]; rfl
  · simp only [Bool.true_eq_false, and_self, ↓reduceIte]
    change ((P.initA x) (0 : EuclideanSpace ℂ (Fin P.dA))).ofLp b' = 0
    rw [map_zero]; rfl

private theorem swapFinalStep2_coord {X Y : Type*} (P : QuantumProtocol X Y) (y : Y) (x : X)
    (ψ : EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB))
    (a' : Fin (2 * P.dB)) (ch : Bool) (b' : Fin P.dA) :
    (applyStep y x (swapFinalStep2 P) (swapEmbed P.dA P.dB ψ)).ofLp (a', ch, b') =
      let (ch₁, b₁) := (swapEmbB P.dB).symm a'
      if ch = decide ((ch₁, b₁) ∈ P.accept y) then ψ.ofLp (b', ch₁, b₁) else 0 := by
  have hstep2 : (applyStep y x (swapFinalStep2 P) (swapEmbed P.dA P.dB ψ)).ofLp (a', ch, b') =
      (conjUnitary (swapOutEquiv P.dB) (permUnitary (swapFinalPerm P y))
        (WithLp.toLp 2 fun q : Fin (2 * P.dB) × Bool ↦
          (swapEmbed P.dA P.dB ψ).ofLp (q.1, q.2, b'))).ofLp (a', ch) := rfl
  rw [hstep2, conjUnitary_apply, permUnitary_apply, equivUnitary_apply]
  rcases hba : (swapEmbB P.dB).symm a' with ⟨ch₁, b₁⟩
  simp only [swapOutEquiv, Equiv.coe_fn_symm_mk, Equiv.symm_symm, Equiv.coe_fn_mk, hba,
    swapFinalPerm, swapEmbed, (swapEmbB P.dB).symm_apply_apply]
  cases ch <;> cases decide ((ch₁, b₁) ∈ P.accept y) <;> simp

private theorem swapQuantumProto_acceptProb {X Y : Type*} (P : QuantumProtocol X Y)
    (y : Y) (x : X) :
    (swapQuantumProto P).acceptProb y x = P.acceptProb x y := by
  classical
  let embB := swapEmbB P.dB
  have hfinal_state : (swapQuantumProto P).finalState y x =
      applyStep y x (swapFinalStep2 P) (swapEmbed P.dA P.dB (P.finalState x y)) := by
    have h1 : (swapQuantumProto P).finalState y x =
        (P.steps.map swapLiftStep ++ [swapFinalStep1 P, swapFinalStep2 P]).foldl
          (fun (ψ : EuclideanSpace ℂ (Fin (2 * P.dB) × Bool × Fin P.dA)) s ↦
            applyStep y x s ψ)
          (liftBobWorkspace (P.initA x)
            (liftAliceWorkspace
              (conjUnitary (swapEmbB P.dB) (controlledFiberUnitary fun _ ↦ P.initB y))
              (swapInitState P))) := by
      have hrefl : ∀ {dA dB : ℕ} (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)),
          liftBobChannel (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Bool × Fin dB))) ψ =
            ψ := fun _ ↦ by ext ⟨_, _, _⟩; rfl
      rw [QuantumProtocol.finalState_def]
      change liftBobChannel (LinearIsometryEquiv.refl _ _) _ = _
      erw [hrefl]
      have hinit : (swapQuantumProto P).initState = swapInitState P := by
        ext ⟨a', ch, b'⟩
        rw [QuantumProtocol.initState_apply]
        dsimp only [swapQuantumProto, swapInitState]
      change ((swapQuantumProto P).steps.foldl (fun ψ s ↦ applyStep y x s ψ)
          (liftBobWorkspace ((swapQuantumProto P).initB x)
            (liftAliceWorkspace ((swapQuantumProto P).initA y)
              (swapQuantumProto P).initState))) = _
      rw [hinit]; rfl
    rw [h1, swapInit_eq, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil,
      swapFoldSteps_eq, QuantumProtocol.finalState_def]
    exact congrArg (applyStep y x (swapFinalStep2 P))
      (swapLiftBob_eq y x (P.finalB y) _)
  rw [QuantumProtocol.acceptProb_def, QuantumProtocol.acceptProb_def]
  dsimp only [measureProb]
  rw [Finset.sum_filter, Finset.sum_filter, hfinal_state]
  change (∑ a : Fin (2 * P.dB) × Bool × Fin P.dA,
      if (a.2.1, a.2.2) ∈ univ.filter (fun p : Bool × Fin P.dA ↦ p.1 = true) then
        ‖(applyStep y x (swapFinalStep2 P)
          (swapEmbed P.dA P.dB (P.finalState x y))).ofLp a‖ ^ 2 else 0) = _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  conv_lhs =>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [Fintype.sum_prod_type]
    arg 2; ext b'
    rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [← Equiv.sum_comp embB, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ch₁ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [swapFinalStep2_coord P y x (P.finalState x y) (embB (ch₁, b₁)) true b']
  dsimp only [embB]
  rw [(swapEmbB P.dB).symm_apply_apply]
  by_cases hm : (ch₁, b₁) ∈ P.accept y <;> simp [hm]

theorem publicCoinQuantum_swapPlayers {X Y : Type*} {f : X → Y → Option Bool}
    {ε : ℝ} {μ : PublicCoinQuantum Y X} {C : ℕ} (hu : μ.IsUnentangled)
    (hcost : ∀ P ∈ μ.support, P.cost ≤ C) (hsol : μ.Solves ε (fun y x ↦ f x y)) :
    ∃ ν : PublicCoinQuantum X Y,
      ν.IsUnentangled ∧
        (∀ Q ∈ ν.support, Q.cost ≤ C + 2) ∧
        ν.Solves ε f := by
  classical
  let ν : PublicCoinQuantum X Y := μ.map (swapQuantumProto (X := Y) (Y := X))
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro Q hQ
    rw [PMF.mem_support_map_iff] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    exact swapQuantumProto_isUnentangled (hu P hP)
  · intro Q hQ
    rw [PMF.mem_support_map_iff] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    rw [swapQuantumProto_cost]
    exact Nat.add_le_add_right (hcost P hP) 2
  · intro x y
    have hacc : ν.acceptProb x y = μ.acceptProb y x := by
      rw [PublicCoinQuantum.acceptProb_def, PublicCoinQuantum.acceptProb_def]
      let F : QuantumProtocol X Y → QuantumProtocol Y X → ℝ := fun Q P ↦
        if Q = swapQuantumProto P then (μ P).toReal * P.acceptProb y x else 0
      have h1 : ∀ Q : QuantumProtocol X Y,
          (ν Q).toReal * Q.acceptProb x y = ∑' P, F Q P := fun Q ↦ by
        rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun P ↦ by
            split_ifs
            · exact μ.apply_ne_top _
            · exact ENNReal.zero_ne_top), ← tsum_mul_right]
        refine tsum_congr fun P ↦ ?_
        dsimp only [F]; split_ifs with h
        · rw [h, swapQuantumProto_acceptProb]
        · simp
      simp_rw [h1]
      have hs : Summable (Function.uncurry F) := by
        refine (summable_prod_of_nonneg (f := Function.uncurry F) fun ⟨Q, P⟩ ↦ ?_).mpr
          ⟨fun Q ↦ ?_, ?_⟩
        · dsimp only [Function.uncurry, F]; split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg (P.acceptProb_nonneg _ _)
          · exact le_rfl
        · refine Summable.of_nonneg_of_le
            (fun P ↦ by dsimp only [Function.uncurry, F]; split_ifs
                        · exact mul_nonneg ENNReal.toReal_nonneg (P.acceptProb_nonneg _ _)
                        · exact le_rfl)
            (fun P ↦ by dsimp only [Function.uncurry, F]; split_ifs
                        · exact le_rfl
                        · exact mul_nonneg ENNReal.toReal_nonneg (P.acceptProb_nonneg _ _))
            (μ.summable_acceptProb y x)
        · have hle : (fun Q ↦ ∑' P, Function.uncurry F (Q, P)) =
              fun Q ↦ (ν Q).toReal * Q.acceptProb x y :=
            funext fun Q ↦ (h1 Q).symm
          rw [hle]
          exact ν.summable_acceptProb x y
      rw [← Summable.tsum_comm hs]
      refine tsum_congr fun P ↦ ?_
      dsimp only [F]
      rw [tsum_eq_single (swapQuantumProto P)]
      · simp
      · intro Q hQ; simp [hQ]
    have hxy := hsol y x
    rw [PublicCoinQuantum.errorProb_def] at hxy ⊢
    rw [hacc]
    exact hxy

theorem publicCoinQuantum_comap_solves {X Y X' Y' : Type*}
    (α : X' → X) (β : Y' → Y) (f : X → Y → Option Bool) {ε : ℝ}
    {μ : PublicCoinQuantum X Y} {C : ℕ} (hu : μ.IsUnentangled)
    (hcost : ∀ P ∈ μ.support, P.cost ≤ C) (hsol : μ.Solves ε f) :
    ∃ ν : PublicCoinQuantum X' Y',
      ν.IsUnentangled ∧ (∀ Q ∈ ν.support, Q.cost ≤ C) ∧
        ν.Solves ε (fun x' y' ↦ f (α x') (β y')) := by
  refine ⟨μ.map (QuantumProtocol.comap α β), publicCoinQuantum_isUnentangled_comap α β hu, ?_, ?_⟩
  · intro Q hQ
    rw [PMF.mem_support_map_iff] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    rw [QuantumProtocol.cost_comap]
    exact hcost P hP
  · intro x' y'
    have hacc := PublicCoinQuantum.acceptProb_map_comap α β μ x' y'
    have hxy := hsol (α x') (β y')
    rw [PublicCoinQuantum.errorProb_def] at hxy ⊢
    rwa [hacc]

theorem publicCoinQuantum_flipOutput_solves {X Y : Type*}
    (f : X → Y → Option Bool) {ε : ℝ}
    {μ : PublicCoinQuantum X Y} {C : ℕ} (hu : μ.IsUnentangled)
    (hcost : ∀ P ∈ μ.support, P.cost ≤ C) (hsol : μ.Solves ε f) :
    ∃ ν : PublicCoinQuantum X Y,
      ν.IsUnentangled ∧ (∀ Q ∈ ν.support, Q.cost ≤ C) ∧
        ν.Solves ε (fun x y ↦ (f x y).map Bool.not) := by
  classical
  let ν : PublicCoinQuantum X Y := μ.map QuantumProtocol.flipOutput
  refine ⟨ν, publicCoinQuantum_isUnentangled_flip hu, ?_, ?_⟩
  · intro Q hQ
    rw [PMF.mem_support_map_iff] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    rw [QuantumProtocol.cost_flipOutput]
    exact hcost P hP
  · have hacc (x : X) (y : Y) : ν.acceptProb x y = 1 - μ.acceptProb x y := by
      let F : QuantumProtocol X Y → QuantumProtocol X Y → ℝ := fun Q P ↦
        if Q = P.flipOutput then (μ P).toReal * (1 - P.acceptProb x y) else 0
      have h1 : ∀ Q : QuantumProtocol X Y,
          (ν Q).toReal * Q.acceptProb x y = ∑' P, F Q P := by
        intro Q
        rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun P ↦ by
            split_ifs
            · exact μ.apply_ne_top _
            · exact ENNReal.zero_ne_top), ← tsum_mul_right]
        refine tsum_congr fun P ↦ ?_
        dsimp only [F]; split_ifs with h
        · rw [h, QuantumProtocol.acceptProb_flipOutput]
        · simp
      rw [PublicCoinQuantum.acceptProb_def, PublicCoinQuantum.acceptProb_def]
      simp_rw [h1]
      have hs : Summable (Function.uncurry F) := by
        refine (summable_prod_of_nonneg (f := Function.uncurry F) fun ⟨Q, P⟩ ↦ ?_).mpr
          ⟨fun Q ↦ ?_, ?_⟩
        · dsimp only [Function.uncurry, F]; split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg (by linarith [P.acceptProb_le_one x y])
          · exact le_rfl
        · refine Summable.of_nonneg_of_le
            (fun P ↦ by dsimp only [Function.uncurry, F]; split_ifs
                        · exact mul_nonneg ENNReal.toReal_nonneg
                            (by linarith [P.acceptProb_le_one x y])
                        · exact le_rfl)
            (fun P ↦ by dsimp only [Function.uncurry, F]; split_ifs
                        · exact mul_le_of_le_one_right ENNReal.toReal_nonneg
                            (by linarith [P.acceptProb_nonneg x y])
                        · exact ENNReal.toReal_nonneg)
            (ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top))
        · have hle : (fun Q ↦ ∑' P, Function.uncurry F (Q, P)) =
              fun Q ↦ (ν Q).toReal * Q.acceptProb x y :=
            funext fun Q ↦ (h1 Q).symm
          rw [hle]
          exact ν.summable_acceptProb x y
      rw [← Summable.tsum_comm hs]
      have heq : ∀ P : QuantumProtocol X Y, (∑' Q, F Q P) =
          (μ P).toReal - (μ P).toReal * P.acceptProb x y := fun P ↦ by
        dsimp only [F]
        rw [tsum_eq_single P.flipOutput]
        · simp; ring
        · intro Q hQ; simp [hQ]
      simp_rw [heq]
      have hs1 : Summable fun P : QuantumProtocol X Y ↦ (μ P).toReal :=
        ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
      rw [hs1.tsum_sub (μ.summable_acceptProb x y)]
      have hts1 : ∑' P : QuantumProtocol X Y, (μ P).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq (fun P ↦ μ.apply_ne_top P), μ.tsum_coe, ENNReal.toReal_one]
      rw [hts1]
    intro x y
    have hxy := hsol x y
    rw [PublicCoinQuantum.errorProb_def] at hxy ⊢
    rw [hacc]
    cases hf : f x y with
    | none => simpa [hf] using hxy
    | some b =>
      cases b <;>
        simp only [hf, Option.map_some, Bool.not_true, Bool.not_false] at hxy ⊢ <;> linarith

/-! ### Generic QAE Gap Sampler -/

theorem qaeGapSampleProto_solves {X Y S : Type*} [Fintype S] [Nonempty S]
    (baseProto : S → Protocol X Y Bool) {D : ℕ} (hd : ∀ s, (baseProto s).depth ≤ D)
    (F : X → Y → Option Bool) {β ε : ℝ} (hε_pos : 0 < ε) (hεβ : ε ≤ β) (hβ1 : β + ε ≤ 1)
    (hgap : ∀ x y,
      let p := (#(univ.filter fun s : S ↦ (baseProto s).run x y = true) : ℝ) / Fintype.card S
      (F x y = some true → p ≤ β - ε) ∧ (F x y = some false → β + ε ≤ p))
    (mK : ℕ) (hmK : 1 ≤ mK)
    (hgap_sqrt : 32 / ((2 ^ mK : ℕ) : ℝ) <
      (Real.sqrt (β + ε / 2) - Real.sqrt (β - ε / 2)) / 2) :
    let M := Nat.ceil (144 * β / ε ^ 2)
    let mM := Nat.clog 2 (max 2 M)
    ∃ μ : PublicCoinQuantum X Y,
      μ.IsUnentangled ∧
        (∀ P ∈ μ.support, P.cost ≤ 2 ^ mK * (4 * mM + 6 * D + 7) + 1 + 2 * mK) ∧
        μ.Solves (1 / 6) F := by
  classical
  intro M mM
  have hβ_pos : 0 < β := lt_of_lt_of_le hε_pos hεβ
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_ge : 144 * β / ε ^ 2 ≤ (M : ℝ) := Nat.le_ceil _
  have hdA₀ : 0 < 2 ^ D := Nat.pow_pos two_pos
  have hdB₀ : 0 < 2 * (2 ^ mM * 2 ^ D) := mul_pos two_pos (mul_pos (Nat.pow_pos two_pos) hdA₀)
  let mid : ℝ := (Real.sqrt (β - ε / 2) + Real.sqrt (β + ε / 2)) / 2
  let S_acc : Finset (Fin (2 ^ mK)) :=
    univ.filter fun z ↦ |Real.sin (Real.pi * (z.val : ℝ) / (2 ^ mK : ℕ))| ≤ mid
  let protoOf : (Fin M → S) → QuantumProtocol X Y := fun v ↦
    qaeProtocol mK M (2 ^ D) (2 * (2 ^ mM * 2 ^ D)) hmK hM_pos hdA₀ hdB₀
      (protocolToPhaseOracleSteps (D := D) fun j ↦ baseProto (v j)) S_acc
  let μ : PublicCoinQuantum X Y := (PMF.uniformOfFintype (Fin M → S)).map protoOf
  refine ⟨μ, ?_, ?_, ?_⟩
  · intro Q hQ
    rw [PMF.mem_support_map_iff] at hQ
    obtain ⟨v, _, rfl⟩ := hQ
    exact qaeProtocol_isUnentangled mK M (2 ^ D) (2 * (2 ^ mM * 2 ^ D)) hmK hM_pos hdA₀ hdB₀
      _ S_acc
  · intro Q hQ
    rw [PMF.mem_support_map_iff] at hQ
    obtain ⟨v, _, rfl⟩ := hQ
    rw [qaeProtocol_cost, protocolToPhaseOracleSteps_length]
  · intro x y
    have hOracle (v : Fin M → S) (x' : X) (y' : Y) (ctrl : Bool) (j : Fin M) :
        stepsUnitary x' y' (protocolToPhaseOracleSteps (D := D) fun j' ↦ baseProto (v j'))
            (ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
          (if ctrl = true ∧ (baseProto (v j)).run x' y' = true then (-1 : ℂ) else 1) •
            ketBasis (aliceBaseEquiv M (2 ^ D) (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩) :=
      protocolToPhaseOracleSteps_spec hM_pos (fun j' ↦ baseProto (v j'))
        (fun j' ↦ hd (v j')) x' y' ctrl j
    have hacc_avg : μ.acceptProb x y =
        ((Fintype.card S : ℝ) ^ M)⁻¹ * ∑ v : Fin M → S, (protoOf v).acceptProb x y := by
      have hu := publicCoinQuantum_acceptProb_map_uniform protoOf x y
      simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hu
    have hcard_pos : (0 : ℝ) < (Fintype.card S : ℝ) ^ M := by positivity
    have hsq_mono : Real.sqrt (β - ε / 2) ≤ Real.sqrt (β + ε / 2) :=
      Real.sqrt_le_sqrt (by linarith only [hε_pos])
    cases hf : F x y with
    | none => rw [PublicCoinQuantum.errorProb_none _ _ _ _ hf]; norm_num
    | some expected =>
      let P_xy : S → Bool := fun s ↦ (baseProto s).run x y
      let β₁ : ℝ := β - ε / 2
      let β₂ : ℝ := β + ε / 2
      let ε₁ : ℝ := ε / 2
      have hε₁_pos : 0 < ε₁ := by positivity
      have hβ₁_ge : ε₁ ≤ β₁ := by dsimp [ε₁, β₁]; linarith
      have hβ₁_le : β₁ + ε₁ ≤ 1 := by dsimp [ε₁, β₁]; linarith
      have hβ₂_ge : ε₁ ≤ β₂ := by dsimp [ε₁, β₂]; linarith
      have hβ₂_le : β₂ + ε₁ ≤ 1 := by dsimp [ε₁, β₂]; linarith
      have hM₁ : 24 * β₁ / ε₁ ^ 2 ≤ (M : ℝ) := by
        have h1 : 24 * β₁ / ε₁ ^ 2 ≤ 144 * β / ε ^ 2 := by
          have : 24 * (β - ε / 2) / (ε / 2) ^ 2 = 96 * (β - ε / 2) / ε ^ 2 := by ring
          dsimp [β₁, ε₁]; rw [this]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          linarith
        exact h1.trans hM_ge
      have hM₂ : 24 * β₂ / ε₁ ^ 2 ≤ (M : ℝ) := by
        have h1 : 24 * β₂ / ε₁ ^ 2 ≤ 144 * β / ε ^ 2 := by
          have : 24 * (β + ε / 2) / (ε / 2) ^ 2 = 96 * (β + ε / 2) / ε ^ 2 := by ring
          dsimp [β₂, ε₁]; rw [this]
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          linarith
        exact h1.trans hM_ge
      cases expected
      · have hp_ge : β₂ + ε₁ ≤
            (#(univ.filter fun s : S ↦ P_xy s = true) : ℝ) / Fintype.card S := by
          dsimp [β₂, ε₁, P_xy]; linarith [(hgap x y).2 hf]
        have hbad := fact22_gap_sampling_general P_xy hε₁_pos hβ₂_ge hβ₂_le 24 (by norm_num) M hM₂
          false (fun h ↦ by cases h) (fun _ ↦ hp_ge)
        have hbad_div : (#(univ.filter fun v : Fin M → S ↦
              gapSampleDecision P_xy β₂ v ≠ false) : ℝ) / (Fintype.card S : ℝ) ^ M ≤ 1 / 12 := by
          linarith
        have herr_v : ∀ v : Fin M → S,
            (protoOf v).acceptProb x y ≤
              if gapSampleDecision P_xy β₂ v ≠ false then 1 else 1 / 14 := fun v ↦ by
          split_ifs with hv
          · exact (protoOf v).acceptProb_le_one x y
          · have hv_false : gapSampleDecision P_xy β₂ v = false := by
              cases h : gapSampleDecision P_xy β₂ v <;> simp_all
            have hp_v : β₂ < (#(univ.filter fun j : Fin M ↦ P_xy (v j) = true) : ℝ) / M := by
              rw [gapSampleDecision_eq_false_iff] at hv_false
              rw [lt_div_iff₀ (Nat.cast_pos.mpr hM_pos)]
              exact hv_false
            refine qaeProtocol_error_sqrt_le mK M (2 ^ D) (2 * (2 ^ mM * 2 ^ D)) hmK hM_pos
              hdA₀ hdB₀ (fun x' y' j ↦ (baseProto (v j)).run x' y')
              (protocolToPhaseOracleSteps (D := D) fun j' ↦ baseProto (v j'))
              (hOracle v) S_acc x y fun z hz ↦ ?_
            have hz_le : |Real.sin (Real.pi * (z.val : ℝ) / (2 ^ mK : ℕ))| ≤ mid :=
              (mem_filter.mp hz).2
            have hsqrt_le : Real.sqrt β₂ ≤
                Real.sqrt ((#(univ.filter fun j : Fin M ↦
                  (baseProto (v j)).run x y = true) : ℝ) / M) :=
              Real.sqrt_le_sqrt hp_v.le
            have habs : (Real.sqrt (β + ε / 2) - Real.sqrt (β - ε / 2)) / 2 ≤
                abs (|Real.sin (Real.pi * (z.val : ℝ) / (2 ^ mK : ℕ))| -
                  Real.sqrt ((#(univ.filter fun j : Fin M ↦
                    (baseProto (v j)).run x y = true) : ℝ) / M)) := by
              dsimp [mid, β₂] at hz_le hsqrt_le ⊢
              rw [abs_of_nonpos (by linarith only [hz_le, hsqrt_le, hsq_mono])]
              linarith only [hz_le, hsqrt_le, hsq_mono]
            exact hgap_sqrt.trans_le habs
        have hsum_le : ∑ v : Fin M → S, (protoOf v).acceptProb x y ≤
            ∑ v : Fin M → S, if gapSampleDecision P_xy β₂ v ≠ false then (1 : ℝ) else 1 / 14 :=
          Finset.sum_le_sum fun v _ ↦ herr_v v
        have hrhs : ∑ v : Fin M → S,
              (if gapSampleDecision P_xy β₂ v ≠ false then (1 : ℝ) else 1 / 14) ≤
            (Fintype.card S : ℝ) ^ M * (1 / 12 + 1 / 14) := by
          let B := univ.filter fun v : Fin M → S ↦ gapSampleDecision P_xy β₂ v ≠ false
          have hB : (#B : ℝ) ≤ (1 / 12 : ℝ) * (Fintype.card S : ℝ) ^ M := by
            rw [div_le_iff₀ hcard_pos] at hbad_div
            exact hbad_div
          have hsplit : ∑ v : Fin M → S,
                (if gapSampleDecision P_xy β₂ v ≠ false then (1 : ℝ) else 1 / 14) =
              (#B : ℝ) * 1 + ((Fintype.card S : ℝ) ^ M - #B) * (1 / 14) := by
            have h1 : ∀ v : Fin M → S,
                (if gapSampleDecision P_xy β₂ v ≠ false then (1 : ℝ) else 1 / 14) =
                (1 / 14 : ℝ) +
                  if gapSampleDecision P_xy β₂ v ≠ false then (13 / 14 : ℝ) else 0 := by
              intro v; split_ifs <;> norm_num
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
              Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
            change (Fintype.card S : ℝ) ^ M * (1 / 14 : ℝ) + (#B : ℝ) * (13 / 14 : ℝ) = _
            ring
          rw [hsplit]
          linarith
        rw [PublicCoinQuantum.errorProb_some_false _ _ _ _ hf]
        rw [hacc_avg]
        have hmul_le : ((Fintype.card S : ℝ) ^ M)⁻¹ *
              ∑ v : Fin M → S, (protoOf v).acceptProb x y ≤
            ((Fintype.card S : ℝ) ^ M)⁻¹ * ((Fintype.card S : ℝ) ^ M * (1 / 12 + 1 / 14)) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hrhs) (by positivity)
        have hcancel : ((Fintype.card S : ℝ) ^ M)⁻¹ *
            ((Fintype.card S : ℝ) ^ M * (1 / 12 + 1 / 14)) = 1 / 12 + 1 / 14 := by
          field_simp [hcard_pos.ne']
        linarith
      · have hp_le : (#(univ.filter fun s : S ↦ P_xy s = true) : ℝ) / Fintype.card S ≤
            β₁ - ε₁ := by
          dsimp [β₁, ε₁, P_xy]; linarith [(hgap x y).1 hf]
        have hbad := fact22_gap_sampling_general P_xy hε₁_pos hβ₁_ge hβ₁_le 24 (by norm_num) M hM₁
          true (fun _ ↦ hp_le) (fun h ↦ by cases h)
        have hbad_div : (#(univ.filter fun v : Fin M → S ↦
              gapSampleDecision P_xy β₁ v ≠ true) : ℝ) / (Fintype.card S : ℝ) ^ M ≤ 1 / 12 := by
          linarith
        have hcomp_v : ∀ v : Fin M → S,
            1 - (protoOf v).acceptProb x y ≤
              if gapSampleDecision P_xy β₁ v ≠ true then 1 else 1 / 14 := fun v ↦ by
          split_ifs with hv
          · linarith [(protoOf v).acceptProb_nonneg x y]
          · have hv_true : gapSampleDecision P_xy β₁ v = true := by
              cases h : gapSampleDecision P_xy β₁ v <;> simp_all
            have hp_v : (#(univ.filter fun j : Fin M ↦ P_xy (v j) = true) : ℝ) / M ≤ β₁ := by
              rw [gapSampleDecision_eq_true_iff] at hv_true
              rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
              exact hv_true
            have hadd := qaeProtocol_acceptProb_add_compl mK M (2 ^ D) (2 * (2 ^ mM * 2 ^ D))
              hmK hM_pos hdA₀ hdB₀ (fun x' y' j ↦ (baseProto (v j)).run x' y')
              (protocolToPhaseOracleSteps (D := D) fun j' ↦ baseProto (v j'))
              (hOracle v) S_acc x y
            have h1_sub : 1 - (protoOf v).acceptProb x y =
                (qaeProtocol mK M (2 ^ D) (2 * (2 ^ mM * 2 ^ D)) hmK hM_pos hdA₀ hdB₀
                  (protocolToPhaseOracleSteps (D := D) fun j' ↦ baseProto (v j'))
                  S_accᶜ).acceptProb x y := by linarith
            rw [h1_sub]
            refine qaeProtocol_error_sqrt_le mK M (2 ^ D) (2 * (2 ^ mM * 2 ^ D)) hmK hM_pos
              hdA₀ hdB₀ (fun x' y' j ↦ (baseProto (v j)).run x' y')
              (protocolToPhaseOracleSteps (D := D) fun j' ↦ baseProto (v j'))
              (hOracle v) S_accᶜ x y fun z hz ↦ ?_
            have hz_gt : mid < |Real.sin (Real.pi * (z.val : ℝ) / (2 ^ mK : ℕ))| := by
              simp only [S_acc, mem_compl, mem_filter, mem_univ, true_and, not_le] at hz
              exact hz
            have hsqrt_le : Real.sqrt ((#(univ.filter fun j : Fin M ↦
                  (baseProto (v j)).run x y = true) : ℝ) / M) ≤ Real.sqrt β₁ :=
              Real.sqrt_le_sqrt hp_v
            have habs : (Real.sqrt (β + ε / 2) - Real.sqrt (β - ε / 2)) / 2 ≤
                abs (|Real.sin (Real.pi * (z.val : ℝ) / (2 ^ mK : ℕ))| -
                  Real.sqrt ((#(univ.filter fun j : Fin M ↦
                    (baseProto (v j)).run x y = true) : ℝ) / M)) := by
              dsimp [mid, β₁] at hz_gt hsqrt_le ⊢
              rw [abs_of_nonneg (by linarith only [hz_gt, hsqrt_le, hsq_mono])]
              linarith only [hz_gt, hsqrt_le, hsq_mono]
            exact hgap_sqrt.trans_le habs
        have hsum_le : ∑ v : Fin M → S, (1 - (protoOf v).acceptProb x y) ≤
            ∑ v : Fin M → S, if gapSampleDecision P_xy β₁ v ≠ true then (1 : ℝ) else 1 / 14 :=
          Finset.sum_le_sum fun v _ ↦ hcomp_v v
        have htot_eq : ((Fintype.card S : ℝ) ^ M)⁻¹ *
              ∑ v : Fin M → S, (1 - (protoOf v).acceptProb x y) =
            1 - μ.acceptProb x y := by
          rw [hacc_avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_sub]
          have h1 : ((Fintype.card S : ℝ) ^ M)⁻¹ * (Fintype.card S : ℝ) ^ M = 1 :=
            inv_mul_cancel₀ hcard_pos.ne'
          rw [mul_one, h1]
        have hrhs : ∑ v : Fin M → S,
              (if gapSampleDecision P_xy β₁ v ≠ true then (1 : ℝ) else 1 / 14) ≤
            (Fintype.card S : ℝ) ^ M * (1 / 12 + 1 / 14) := by
          let B := univ.filter fun v : Fin M → S ↦ gapSampleDecision P_xy β₁ v ≠ true
          have hB : (#B : ℝ) ≤ (1 / 12 : ℝ) * (Fintype.card S : ℝ) ^ M := by
            rw [div_le_iff₀ hcard_pos] at hbad_div
            exact hbad_div
          have hsplit : ∑ v : Fin M → S,
                (if gapSampleDecision P_xy β₁ v ≠ true then (1 : ℝ) else 1 / 14) =
              (#B : ℝ) * 1 + ((Fintype.card S : ℝ) ^ M - #B) * (1 / 14) := by
            have h1 : ∀ v : Fin M → S,
                (if gapSampleDecision P_xy β₁ v ≠ true then (1 : ℝ) else 1 / 14) =
                (1 / 14 : ℝ) + if gapSampleDecision P_xy β₁ v ≠ true then (13 / 14 : ℝ) else 0 := by
              intro v; split_ifs <;> norm_num
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
              Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
            change (Fintype.card S : ℝ) ^ M * (1 / 14 : ℝ) + (#B : ℝ) * (13 / 14 : ℝ) = _
            ring
          rw [hsplit]
          linarith
        rw [PublicCoinQuantum.errorProb_some_true _ _ _ _ hf]
        rw [← htot_eq]
        have hmul_le : ((Fintype.card S : ℝ) ^ M)⁻¹ *
              ∑ v : Fin M → S, (1 - (protoOf v).acceptProb x y) ≤
            ((Fintype.card S : ℝ) ^ M)⁻¹ * ((Fintype.card S : ℝ) ^ M * (1 / 12 + 1 / 14)) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hrhs) (by positivity)
        have hcancel : ((Fintype.card S : ℝ) ^ M)⁻¹ *
            ((Fintype.card S : ℝ) ^ M * (1 / 12 + 1 / 14)) = 1 / 12 + 1 / 14 := by
          field_simp [hcard_pos.ne']
        linarith

end Papers.lipics_stacs_2024_39
