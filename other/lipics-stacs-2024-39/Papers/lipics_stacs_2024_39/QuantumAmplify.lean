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

public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.QuantumQAE
public import Papers.lipics_stacs_2024_39.QuantumStep

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Majority Amplification for Unentangled Public-Coin Quantum Protocols

Defines `quantumSeqMajority` (sequential `k`-fold composition with threshold voting) and proves
`publicCoinQuantum_seq_amplify`, boosting `1 / 6` error to `(5 / 9 : ℝ) ^ r` while preserving
`IsUnentangled` and bounded cost `2 * r * (C + 4)`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.Communication Cslib.Probability Cslib.Quantum Finset

/-! ### Part 2: Sequential Product Majority Amplification for Unentangled Protocols -/

private theorem quantumProtocol_dA_pos {X Y : Type*} (P : QuantumProtocol X Y) : 0 < P.dA := by
  by_contra h
  have hd : P.dA = 0 := by omega
  have h0 : P.init = 0 := by ext ⟨a, _⟩; exact Fin.elim0 (hd ▸ a)
  have hn := P.norm_init; rw [h0, norm_zero] at hn; exact zero_ne_one hn

private theorem quantumProtocol_dB_pos {X Y : Type*} (P : QuantumProtocol X Y) : 0 < P.dB := by
  by_contra h
  have hd : P.dB = 0 := by omega
  have h0 : P.init = 0 := by ext ⟨_, b⟩; exact Fin.elim0 (hd ▸ b)
  have hn := P.norm_init; rw [h0, norm_zero] at hn; exact zero_ne_one hn

private theorem liftBobChannel_refl {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    liftBobChannel (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Bool × Fin dB))) ψ = ψ :=
  by ext ⟨_, _, _⟩; rfl

private theorem liftAliceWorkspace_refl {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    liftAliceWorkspace (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin dA))) ψ = ψ :=
  by ext ⟨_, _, _⟩; rfl

private theorem liftBobWorkspace_refl {dA dB : ℕ}
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    liftBobWorkspace (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin dB))) ψ = ψ :=
  by ext ⟨_, _, _⟩; rfl

private theorem take_finRange_succ' (n r : ℕ) (hr : r < n) :
    (List.finRange n).take (r + 1) = (List.finRange n).take r ++ [⟨r, hr⟩] := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  by_cases hir : i < r
  · have hl : i < ((List.finRange n).take r).length := by simp; omega
    rw [List.getElem_take, List.getElem_append_left hl, List.getElem_take]
  · have hieq : i = r := by simp at hi1; omega
    subst hieq
    have hr' : ((List.finRange n).take i).length ≤ i := by simp
    simp [List.getElem_append_right hr']

private abbrev ketFn (α : Type*) (f : α → ℂ) : EuclideanSpace ℂ α := WithLp.toLp 2 f

/-- Split dependent tuple type `∀ j, α j` at coordinate `i`. -/
@[expose] def splitAtEquiv {k : ℕ} (i : Fin k) (α : Fin k → Type*) :
    (∀ j, α j) ≃ α i × (∀ j : {j : Fin k // j ≠ i}, α j.1) where
  toFun f := (f i, fun j ↦ f j.1)
  invFun p j := if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv f := funext fun j ↦ by by_cases h : j = i; (· subst h; simp); simp [h]
  right_inv p := Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj])

/-- Equivalence between `k`-fold Alice register product and `Fin (card ...)`. -/
@[expose] noncomputable def seqAliceEquiv {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) :
    (∀ i, Fin (Ps i).dA) ≃ Fin (Fintype.card (∀ i, Fin (Ps i).dA)) :=
  Fintype.equivFin _

/-- Equivalence between `k`-fold Bob registers plus channel ancillas and `Fin (card ...)`. -/
@[expose] noncomputable def seqBobEquiv {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) :
    ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)) ≃
      Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool))) :=
  Fintype.equivFin _

/-- Lift an Alice channel unitary of `Ps i` into the sequential product workspace. -/
@[expose] noncomputable def seqLiftAliceChannel {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k)
    (U : EuclideanSpace ℂ (Fin (Ps i).dA × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (Ps i).dA × Bool)) :
    EuclideanSpace ℂ (Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool) :=
  let e : ((∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dA) × (Fin (Ps i).dA × Bool)) ≃
      (Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool) :=
    { toFun := fun (rest, (ai, ch)) ↦
        (seqAliceEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA)).symm (ai, rest)), ch)
      invFun := fun (a, ch) ↦
        let (ai, rest) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        (rest, (ai, ch))
      left_inv := fun (rest, (ai, ch)) ↦ by simp
      right_inv := fun (a, ch) ↦ by simp }
  conjUnitary e (controlledFiberUnitary fun _ ↦ U)

/-- Lift a Bob channel unitary of `Ps i` into the sequential product workspace. -/
@[expose] noncomputable def seqLiftBobChannel {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k)
    (V : EuclideanSpace ℂ (Bool × Fin (Ps i).dB) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bool × Fin (Ps i).dB)) :
    EuclideanSpace ℂ (Bool × Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bool × Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))) :=
  let e : ((∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dB) × (Fin k → Bool)) ×
        (Bool × Fin (Ps i).dB) ≃
      Bool × Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool))) :=
    { toFun := fun ((restB, chAnc), (ch, bi)) ↦
        (ch, seqBobEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dB)).symm (bi, restB), chAnc))
      invFun := fun (ch, b) ↦
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, restB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        ((restB, chAnc), (ch, bi))
      left_inv := fun ((restB, chAnc), (ch, bi)) ↦ by simp
      right_inv := fun (ch, b) ↦ by simp }
  conjUnitary e (controlledFiberUnitary fun _ ↦ V)

/-- Lift Alice's local initialization unitary of `Ps i` into the sequential workspace. -/
@[expose] noncomputable def seqLiftAliceWs {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k)
    (U : EuclideanSpace ℂ (Fin (Ps i).dA) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Ps i).dA)) :
    EuclideanSpace ℂ (Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool) :=
  let e : ((∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dA) × Bool) × Fin (Ps i).dA ≃
      (Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool) :=
    { toFun := fun ((rest, ch), ai) ↦
        (seqAliceEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA)).symm (ai, rest)), ch)
      invFun := fun (a, ch) ↦
        let (ai, rest) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        ((rest, ch), ai)
      left_inv := fun ((rest, ch), ai) ↦ by simp
      right_inv := fun (a, ch) ↦ by simp }
  conjUnitary e (controlledFiberUnitary fun _ ↦ U)

/-- Lift Bob's local initialization unitary of `Ps i` into the sequential workspace. -/
@[expose] noncomputable def seqLiftBobWs {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k)
    (V : EuclideanSpace ℂ (Fin (Ps i).dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Ps i).dB)) :
    EuclideanSpace ℂ (Bool × Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bool × Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))) :=
  let e : ((Bool × (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dB)) × (Fin k → Bool)) ×
        Fin (Ps i).dB ≃
      Bool × Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool))) :=
    { toFun := fun (((ch, restB), chAnc), bi) ↦
        (ch, seqBobEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dB)).symm (bi, restB), chAnc))
      invFun := fun (ch, b) ↦
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, restB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        (((ch, restB), chAnc), bi)
      left_inv := fun (((ch, restB), chAnc), bi) ↦ by simp
      right_inv := fun (ch, b) ↦ by simp }
  conjUnitary e (controlledFiberUnitary fun _ ↦ V)

/-- Bob step swapping the channel qubit into ancilla bit `i`, resetting channel to `false`. -/
@[expose] noncomputable def seqSwapChAncStep {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k) :
    QuantumStep X Y (Fintype.card (∀ i, Fin (Ps i).dA))
      (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool))) :=
  let eB := seqBobEquiv Ps
  .bob fun _ ↦ permUnitary
    { toFun := fun (ch, b) ↦
        let (bs, chAnc) := eB.symm b
        (chAnc i, eB (bs, Function.update chAnc i ch))
      invFun := fun (ch, b) ↦
        let (bs, chAnc) := eB.symm b
        (chAnc i, eB (bs, Function.update chAnc i ch))
      left_inv := fun (ch, b) ↦ by
        simp only [Equiv.symm_apply_apply, Function.update_self, Function.update_idem,
          Function.update_eq_self]
        exact Prod.ext rfl (eB.apply_symm_apply b)
      right_inv := fun (ch, b) ↦ by
        simp only [Equiv.symm_apply_apply, Function.update_self, Function.update_idem,
          Function.update_eq_self]
        exact Prod.ext rfl (eB.apply_symm_apply b) }

private theorem step_seqSwapChAncStep {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k) (x : X) (y : Y)
    (ψ : EuclideanSpace ℂ (Fin (Fintype.card (∀ j, Fin (Ps j).dA)) × Bool ×
      Fin (Fintype.card ((∀ j, Fin (Ps j).dB) × (Fin k → Bool)))))
    (a : Fin (Fintype.card (∀ j, Fin (Ps j).dA))) (ch : Bool)
    (b : Fin (Fintype.card ((∀ j, Fin (Ps j).dB) × (Fin k → Bool)))) :
    (stepEquiv x y (seqSwapChAncStep Ps i) ψ).ofLp (a, ch, b) =
      let (bs, chAnc) := (seqBobEquiv Ps).symm b
      ψ.ofLp (a, chAnc i, seqBobEquiv Ps (bs, Function.update chAnc i ch)) := rfl

/-- Sequence of quantum communication steps simulating instance `i` in `quantumSeqMajority`. -/
@[expose] noncomputable def seqRoundSteps {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k) :
    List (QuantumStep X Y (Fintype.card (∀ i, Fin (Ps i).dA))
      (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))) :=
  [ .alice fun x ↦ seqLiftAliceWs Ps i ((Ps i).initA x),
    .bob fun y ↦ seqLiftBobWs Ps i ((Ps i).initB y) ] ++
  ((Ps i).steps.map fun
    | .alice U => .alice fun x ↦ seqLiftAliceChannel Ps i (U x)
    | .bob V => .bob fun y ↦ seqLiftBobChannel Ps i (V y)) ++
  [ .bob fun y ↦ seqLiftBobChannel Ps i ((Ps i).finalB y),
    seqSwapChAncStep Ps i ]

/-- Sequential execution of `k` quantum protocols followed by threshold-`t` acceptance vote on
Bob's measurement registers. -/
@[expose] noncomputable def quantumSeqMajority {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (t : ℕ) : QuantumProtocol X Y where
  dA := Fintype.card (∀ i, Fin (Ps i).dA)
  dB := Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool))
  init := WithLp.toLp 2 fun (a, b) ↦
    let a' := (seqAliceEquiv Ps).symm a
    let b' := (seqBobEquiv Ps).symm b
    if b'.2 = (fun _ ↦ false) then ∏ i : Fin k, (Ps i).init.ofLp (a' i, b'.1 i) else 0
  norm_init := by
    have hsq : ‖WithLp.toLp 2 (fun p : Fin (Fintype.card (∀ i, Fin (Ps i).dA)) ×
        Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool))) ↦
        let a' := (seqAliceEquiv Ps).symm p.1
        let b' := (seqBobEquiv Ps).symm p.2
        if b'.2 = (fun _ ↦ false) then ∏ i : Fin k, (Ps i).init.ofLp (a' i, b'.1 i) else 0)‖ ^ 2 =
        1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hterm : ∀ (a : Fin (Fintype.card (∀ i, Fin (Ps i).dA)))
          (b : Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))),
          ‖if ((seqBobEquiv Ps).symm b).2 = (fun _ ↦ false) then
              ∏ i : Fin k, (Ps i).init.ofLp ((seqAliceEquiv Ps).symm a i,
                ((seqBobEquiv Ps).symm b).1 i)
            else 0‖ ^ 2 =
          if ((seqBobEquiv Ps).symm b).2 = (fun _ ↦ false) then
            ∏ i : Fin k, ‖(Ps i).init.ofLp ((seqAliceEquiv Ps).symm a i,
              ((seqBobEquiv Ps).symm b).1 i)‖ ^ 2 else 0 := fun a b ↦ by
        split_ifs <;> simp [norm_prod, Finset.prod_pow]
      simp_rw [hterm]
      rw [← Equiv.sum_comp (seqAliceEquiv Ps)]
      simp_rw [← Equiv.sum_comp (seqBobEquiv Ps)]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hswapA : ∀ bs : (∀ i, Fin (Ps i).dB),
          (∑ as : (∀ i, Fin (Ps i).dA), ∑ ch : Fin k → Bool,
            if ch = (fun _ ↦ false) then
              ∏ i : Fin k, ‖(Ps i).init.ofLp (as i, bs i)‖ ^ 2 else 0) =
          ∑ ch : Fin k → Bool, ∑ as : (∀ i, Fin (Ps i).dA),
            if ch = (fun _ ↦ false) then
              ∏ i : Fin k, ‖(Ps i).init.ofLp (as i, bs i)‖ ^ 2 else 0 := fun _ ↦
        Finset.sum_comm
      simp_rw [hswapA]
      have hsum_ch : ∀ bs : (∀ i, Fin (Ps i).dB),
          ∑ ch : Fin k → Bool, ∑ as : (∀ i, Fin (Ps i).dA),
            (if ch = (fun _ ↦ false) then
              ∏ i : Fin k, ‖(Ps i).init.ofLp (as i, bs i)‖ ^ 2 else 0) =
          ∑ as : (∀ i, Fin (Ps i).dA),
            ∏ i : Fin k, ‖(Ps i).init.ofLp (as i, bs i)‖ ^ 2 := fun bs ↦ by
        rw [Finset.sum_eq_single (fun _ ↦ false)]
        · simp
        · intro ch _ hch; simp [hch]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsum_ch]
      have hprod_sum : (∑ bs : (∀ i, Fin (Ps i).dB), ∑ as : (∀ i, Fin (Ps i).dA),
            ∏ i : Fin k, ‖(Ps i).init.ofLp (as i, bs i)‖ ^ 2) =
          ∏ i : Fin k, ‖(Ps i).init‖ ^ 2 := by
        have hswap : (∑ bs : (∀ i, Fin (Ps i).dB), ∑ as : (∀ i, Fin (Ps i).dA),
              ∏ i : Fin k, ‖(Ps i).init.ofLp (as i, bs i)‖ ^ 2) =
            ∑ q : (∀ i, Fin (Ps i).dA × Fin (Ps i).dB),
              ∏ i : Fin k, ‖(Ps i).init.ofLp (q i)‖ ^ 2 := by
          rw [← Fintype.sum_prod_type']
          refine Fintype.sum_equiv
            { toFun := fun (bs, as) i ↦ (as i, bs i)
              invFun := fun q ↦ (fun i ↦ (q i).2, fun i ↦ (q i).1)
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl
        rw [hswap, ← Fintype.prod_sum (fun i (q : Fin (Ps i).dA × Fin (Ps i).dB) ↦
          ‖(Ps i).init.ofLp q‖ ^ 2)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
      rw [hprod_sum]
      simp_rw [QuantumProtocol.norm_init, one_pow, Finset.prod_const_one]
    nlinarith [norm_nonneg (WithLp.toLp 2 fun p : Fin (Fintype.card (∀ i, Fin (Ps i).dA)) ×
        Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool))) ↦
        let a' := (seqAliceEquiv Ps).symm p.1
        let b' := (seqBobEquiv Ps).symm p.2
        if b'.2 = (fun _ ↦ false) then ∏ i : Fin k, (Ps i).init.ofLp (a' i, b'.1 i) else 0)]
  initA := fun _ ↦ LinearIsometryEquiv.refl _ _
  initB := fun _ ↦ LinearIsometryEquiv.refl _ _
  steps := (List.finRange k).flatMap (seqRoundSteps Ps)
  finalB := fun _ ↦ LinearIsometryEquiv.refl _ _
  accept := fun y ↦ univ.filter fun (_, b) ↦
    let b' := (seqBobEquiv Ps).symm b
    t ≤ #(univ.filter fun i : Fin k ↦ decide ((b'.2 i, b'.1 i) ∈ (Ps i).accept y))

theorem quantumSeqMajority_isUnentangled {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (hU : ∀ i, (Ps i).IsUnentangled) (t : ℕ) :
    (quantumSeqMajority Ps t).IsUnentangled := by
  classical
  choose ψA ψB hnA hnB hinit using hU
  let uA : EuclideanSpace ℂ (Fin (Fintype.card (∀ i, Fin (Ps i).dA))) :=
    WithLp.toLp 2 fun a ↦ ∏ i : Fin k, (ψA i).ofLp ((seqAliceEquiv Ps).symm a i)
  let uB : EuclideanSpace ℂ (Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))) :=
    WithLp.toLp 2 fun b ↦
      let b' := (seqBobEquiv Ps).symm b
      if b'.2 = (fun _ ↦ false) then ∏ i : Fin k, (ψB i).ofLp (b'.1 i) else 0
  have huA : ‖uA‖ = 1 := by
    have hsq : ‖uA‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have htermA : ∀ a, ‖uA.ofLp a‖ ^ 2 =
          ∏ i : Fin k, ‖(ψA i).ofLp ((seqAliceEquiv Ps).symm a i)‖ ^ 2 := fun a ↦ by
        dsimp [uA]; simp [norm_prod, Finset.prod_pow]
      simp_rw [htermA]
      rw [← Equiv.sum_comp (seqAliceEquiv Ps)]
      simp_rw [Equiv.symm_apply_apply]
      rw [← Fintype.prod_sum (fun i (a : Fin (Ps i).dA) ↦ ‖(ψA i).ofLp a‖ ^ 2)]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [← EuclideanSpace.norm_sq_eq, hnA i, one_pow]
    nlinarith [norm_nonneg uA]
  have huB : ‖uB‖ = 1 := by
    have hsq : ‖uB‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ b, ‖uB.ofLp b‖ ^ 2 =
          if ((seqBobEquiv Ps).symm b).2 = (fun _ ↦ false) then
            ∏ i : Fin k, ‖(ψB i).ofLp (((seqBobEquiv Ps).symm b).1 i)‖ ^ 2 else 0 := fun b ↦ by
        dsimp [uB]; split_ifs <;> simp [norm_prod, Finset.prod_pow]
      simp_rw [hterm]
      rw [← Equiv.sum_comp (seqBobEquiv Ps)]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_eq_single (fun _ ↦ false)]
      · simp only [↓reduceIte]
        rw [← Fintype.prod_sum (fun i b ↦ ‖(ψB i).ofLp b‖ ^ 2)]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        rw [← EuclideanSpace.norm_sq_eq, hnB i, one_pow]
      · intro ch _ hch; simp [hch]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg uB]
  refine ⟨uA, uB, huA, huB, fun a b ↦ ?_⟩
  dsimp [quantumSeqMajority, uA, uB]
  split_ifs with h
  · simp_rw [hinit, Finset.prod_mul_distrib]
  · simp

theorem quantumSeqMajority_cost {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (t : ℕ) :
    (quantumSeqMajority Ps t).cost = ∑ i : Fin k, ((Ps i).cost + 4) := by
  rw [QuantumProtocol.cost_def]; dsimp [quantumSeqMajority]
  rw [List.length_flatMap]
  have hlen : ∀ i : Fin k, (seqRoundSteps Ps i).length = (Ps i).cost + 4 := fun i ↦ by
    rw [QuantumProtocol.cost_def]; simp [seqRoundSteps]
  have hsum_eq : ∀ n (f : Fin n → ℕ),
      ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro f
      rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
        List.map_map, ih (f ∘ Fin.succ)]
      rfl
  rw [hsum_eq k (fun i ↦ (seqRoundSteps Ps i).length)]
  exact Finset.sum_congr rfl fun i _ ↦ hlen i

private noncomputable def seqStateAt {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (x : X) (y : Y) (r : ℕ) :
    EuclideanSpace ℂ (Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool ×
      Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))) :=
  ketFn _ fun (a, ch, b) ↦
    let a' := (seqAliceEquiv Ps).symm a
    let (b', chAnc) := (seqBobEquiv Ps).symm b
    (if ch = false then (1 : ℂ) else 0) *
      ∏ i : Fin k,
        if i.val < r then ((Ps i).finalState x y).ofLp (a' i, chAnc i, b' i)
        else if chAnc i = false then (Ps i).init.ofLp (a' i, b' i) else 0

private theorem liftAliceChannelEquiv_conj_controlled_apply
    {dA dB : ℕ} {γ α : Type*} [Fintype γ] [Fintype α]
    (e : γ × α ≃ Fin dA × Bool) (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (ch : Bool) (b : Fin dB) :
    (liftAliceChannelEquiv (conjUnitary e (controlledFiberUnitary fun _ ↦ U)) ψ).ofLp
        (a, ch, b) =
      (U (ketFn α fun a' ↦ ψ.ofLp ((e ((e.symm (a, ch)).1, a')).1,
        (e ((e.symm (a, ch)).1, a')).2, b))).ofLp (e.symm (a, ch)).2 := rfl

private theorem liftBobChannelEquiv_conj_controlled_apply
    {dA dB : ℕ} {γ α : Type*} [Fintype γ] [Fintype α]
    (e : γ × α ≃ Bool × Fin dB) (V : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (ch : Bool) (b : Fin dB) :
    (liftBobChannelEquiv (conjUnitary e (controlledFiberUnitary fun _ ↦ V)) ψ).ofLp
        (a, ch, b) =
      (V (ketFn α fun b' ↦ ψ.ofLp (a, (e ((e.symm (ch, b)).1, b')).1,
        (e ((e.symm (ch, b)).1, b')).2))).ofLp (e.symm (ch, b)).2 := rfl

private theorem seqLiftAliceWs_apply {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k)
    (U : EuclideanSpace ℂ (Fin (Ps i).dA) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Ps i).dA))
    (gA : Fin (Ps i).dA → ℂ)
    (rest : Bool × Fin (Fintype.card ((∀ j : Fin k, Fin (Ps j).dB) × (Fin k → Bool))) ×
      (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dA) → ℂ) :
    liftAliceChannelEquiv (seqLiftAliceWs Ps i U)
        (ketFn _ fun (a, ch, b) ↦
          let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          gA ai * rest (ch, b, rA)) =
      ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        (U (ketFn _ gA)).ofLp ai * rest (ch, b, rA) := by
  ext ⟨a, ch, b⟩
  dsimp [seqLiftAliceWs]
  rw [liftAliceChannelEquiv_conj_controlled_apply]
  dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  set p := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
  have h1 : (ketFn (Fin (Ps i).dA) fun a' ↦
      gA (splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm (seqAliceEquiv Ps
        ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA)).symm (a', p.2))))).1 *
        rest (ch, b, (splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm
          (seqAliceEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA)).symm (a', p.2))))).2)) =
      rest (ch, b, p.2) • ketFn (Fin (Ps i).dA) gA := by
    ext ai
    dsimp only [ketFn]
    simp only [PiLp.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    ring
  rw [h1, LinearIsometryEquiv.map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

private theorem seqLiftBobWs_apply {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k)
    (V : EuclideanSpace ℂ (Fin (Ps i).dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Ps i).dB))
    (gB : Fin (Ps i).dB → ℂ)
    (rest : Fin (Fintype.card (∀ j : Fin k, Fin (Ps j).dA)) × Bool ×
      (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dB) × (Fin k → Bool) → ℂ) :
    liftBobChannelEquiv (seqLiftBobWs Ps i V)
        (ketFn _ fun (a, ch, b) ↦
          let (bs, chAnc) := (seqBobEquiv Ps).symm b
          let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
          gB bi * rest (a, ch, rB, chAnc)) =
      ketFn _ fun (a, ch, b) ↦
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        (V (ketFn _ gB)).ofLp bi * rest (a, ch, rB, chAnc) := by
  ext ⟨a, ch, b⟩
  dsimp [seqLiftBobWs]
  rw [liftBobChannelEquiv_conj_controlled_apply]
  dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  set p := (seqBobEquiv Ps).symm b
  set q := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) p.1
  have h1 : (ketFn (Fin (Ps i).dB) fun b' ↦
      gB (splitAtEquiv i (fun j ↦ Fin (Ps j).dB) ((seqBobEquiv Ps).symm (seqBobEquiv Ps
        ((splitAtEquiv i (fun j ↦ Fin (Ps j).dB)).symm (b', q.2), p.2))).1).1 *
        rest (a, ch, (splitAtEquiv i (fun j ↦ Fin (Ps j).dB) ((seqBobEquiv Ps).symm (seqBobEquiv Ps
          ((splitAtEquiv i (fun j ↦ Fin (Ps j).dB)).symm (b', q.2), p.2))).1).2,
          ((seqBobEquiv Ps).symm (seqBobEquiv Ps
            ((splitAtEquiv i (fun j ↦ Fin (Ps j).dB)).symm (b', q.2), p.2))).2)) =
      rest (a, ch, q.2, p.2) • ketFn (Fin (Ps i).dB) gB := by
    ext bi
    dsimp only [ketFn]
    simp only [PiLp.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    ring
  rw [h1, LinearIsometryEquiv.map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

private theorem seqLiftAliceChannel_apply {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k)
    (U : EuclideanSpace ℂ (Fin (Ps i).dA × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (Ps i).dA × Bool))
    (φ : EuclideanSpace ℂ (Fin (Ps i).dA × Bool × Fin (Ps i).dB))
    (bi : Fin (Ps i).dB)
    (rest : (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dA) ×
      (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dB) × (Fin k → Bool) → ℂ) :
    liftAliceChannelEquiv (seqLiftAliceChannel Ps i U)
        (ketFn _ fun (a, ch, b) ↦
          let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          let (bs, chAnc) := (seqBobEquiv Ps).symm b
          let (bi', rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
          (if bi' = bi then φ.ofLp (ai, ch, bi) else 0) * rest (rA, rB, chAnc)) =
      ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi', rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        (if bi' = bi then (liftAliceChannelEquiv U φ).ofLp (ai, ch, bi) else 0) *
          rest (rA, rB, chAnc) := by
  ext ⟨a, ch, b⟩
  dsimp [seqLiftAliceChannel]
  rw [liftAliceChannelEquiv_conj_controlled_apply]
  dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  set p := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
  set pB := (seqBobEquiv Ps).symm b
  set q := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) pB.1
  by_cases hbi : q.1 = bi
  · have h1 : (ketFn (Fin (Ps i).dA × Bool) fun ((ai, ch') : Fin (Ps i).dA × Bool) ↦
        (if q.1 = bi then
          φ.ofLp ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm
            (seqAliceEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA)).symm (ai, p.2))))).1,
            ch', bi)
        else 0) *
          rest ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm
            (seqAliceEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA)).symm (ai, p.2))))).2,
            q.2, pB.2)) =
        rest (p.2, q.2, pB.2) •
          ketFn (Fin (Ps i).dA × Bool) fun ((ai, ch') : Fin (Ps i).dA × Bool) ↦
            φ.ofLp (ai, ch', bi) := by
      ext ⟨ai, ch'⟩
      dsimp only [ketFn]
      simp only [PiLp.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        hbi, ↓reduceIte]
      ring
    rw [h1, LinearIsometryEquiv.map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
    have hl : (U (ketFn (Fin (Ps i).dA × Bool) fun (ai, ch') ↦ φ.ofLp (ai, ch', bi))).ofLp
        (p.1, ch) = (liftAliceChannelEquiv U φ).ofLp (p.1, ch, bi) := rfl
    rw [hl]
    simp [pB, q, hbi]
  · have h0 : (ketFn (Fin (Ps i).dA × Bool) fun ((ai, ch') : Fin (Ps i).dA × Bool) ↦
        (if q.1 = bi then
          φ.ofLp ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm
            (seqAliceEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA)).symm (ai, p.2))))).1,
            ch', bi)
        else 0) *
          rest ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm
            (seqAliceEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dA)).symm (ai, p.2))))).2,
            q.2, pB.2)) = 0 := by
      ext ⟨ai, ch'⟩; simp [hbi]
    rw [h0, map_zero]
    simp [pB, q, hbi]

private theorem seqLiftBobChannel_apply {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k)
    (V : EuclideanSpace ℂ (Bool × Fin (Ps i).dB) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Bool × Fin (Ps i).dB))
    (φ : EuclideanSpace ℂ (Fin (Ps i).dA × Bool × Fin (Ps i).dB))
    (rest : (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dA) ×
      (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dB) × (Fin k → Bool) → ℂ) :
    liftBobChannelEquiv (seqLiftBobChannel Ps i V)
        (ketFn _ fun (a, ch, b) ↦
          let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          let (bs, chAnc) := (seqBobEquiv Ps).symm b
          let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
          φ.ofLp (ai, ch, bi) * rest (rA, rB, chAnc)) =
      ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        (liftBobChannelEquiv V φ).ofLp (ai, ch, bi) * rest (rA, rB, chAnc) := by
  ext ⟨a, ch, b⟩
  dsimp [seqLiftBobChannel]
  rw [liftBobChannelEquiv_conj_controlled_apply]
  dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  set pA := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
  set pB := (seqBobEquiv Ps).symm b
  set q := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) pB.1
  have h1 : (ketFn (Bool × Fin (Ps i).dB) fun ((ch', bi) : Bool × Fin (Ps i).dB) ↦
      φ.ofLp (pA.1, ch', (splitAtEquiv i (fun j ↦ Fin (Ps j).dB) ((seqBobEquiv Ps).symm
        (seqBobEquiv Ps ((splitAtEquiv i (fun j ↦ Fin (Ps j).dB)).symm (bi, q.2), pB.2))).1).1) *
        rest (pA.2, (splitAtEquiv i (fun j ↦ Fin (Ps j).dB) ((seqBobEquiv Ps).symm (seqBobEquiv Ps
          ((splitAtEquiv i (fun j ↦ Fin (Ps j).dB)).symm (bi, q.2), pB.2))).1).2,
          ((seqBobEquiv Ps).symm (seqBobEquiv Ps
            ((splitAtEquiv i (fun j ↦ Fin (Ps j).dB)).symm (bi, q.2), pB.2))).2)) =
      rest (pA.2, q.2, pB.2) •
        ketFn (Bool × Fin (Ps i).dB) fun ((ch', bi) : Bool × Fin (Ps i).dB) ↦
          φ.ofLp (pA.1, ch', bi) := by
    ext ⟨ch', bi⟩
    dsimp only [ketFn]
    simp only [PiLp.smul_apply, smul_eq_mul, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    ring
  rw [h1, LinearIsometryEquiv.map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rfl

private theorem seqLiftBobChannel_comp_step {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (i : Fin k) (x : X) (y : Y)
    (l : List (QuantumStep X Y (Ps i).dA (Ps i).dB))
    (φ : EuclideanSpace ℂ (Fin (Ps i).dA × Bool × Fin (Ps i).dB))
    (rest : (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dA) ×
      (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dB) × (Fin k → Bool) → ℂ) :
    let dATot := Fintype.card (∀ j, Fin (Ps j).dA)
    let dBTot := Fintype.card ((∀ j, Fin (Ps j).dB) × (Fin k → Bool))
    let liftStep : QuantumStep X Y (Ps i).dA (Ps i).dB → QuantumStep X Y dATot dBTot := fun
      | .alice U => .alice fun x' ↦ seqLiftAliceChannel Ps i (U x')
      | .bob V => .bob fun y' ↦ seqLiftBobChannel Ps i (V y')
    stepsUnitary x y (l.map liftStep)
        (ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
          let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          let (bs, chAnc) := (seqBobEquiv Ps).symm b
          let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
          φ.ofLp (ai, ch, bi) * rest (rA, rB, chAnc)) =
      ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        (stepsUnitary x y l φ).ofLp (ai, ch, bi) * rest (rA, rB, chAnc) := by
  intro dATot dBTot liftStep
  induction l generalizing φ with
  | nil => rfl
  | cons s restSteps ih =>
    simp only [List.map_cons, stepsUnitary_cons, LinearIsometryEquiv.trans_apply]
    cases s with
    | alice U =>
      have hsplit : (ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
          let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a);
          let (bs, chAnc) := (seqBobEquiv Ps).symm b;
          let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs;
          φ.ofLp (ai, ch, bi) * rest (rA, rB, chAnc)) =
          ∑ bi : Fin (Ps i).dB, (ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
            let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a);
            let (bs, chAnc) := (seqBobEquiv Ps).symm b;
            let (bi', rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs;
            (if bi' = bi then φ.ofLp (ai, ch, bi) else 0) * rest (rA, rB, chAnc)) := by
        ext ⟨a, ch, b⟩
        rw [ofLp_sum]
        set bi0 := (splitAtEquiv i (fun j ↦ Fin (Ps j).dB) ((seqBobEquiv Ps).symm b).1).1
        rw [Finset.sum_eq_single bi0]
        · simp [bi0]
        · intro bi _ hbi; simp [bi0, hbi.symm]
        · intro h; exact absurd (Finset.mem_univ bi0) h
      have hstep : stepEquiv x y (liftStep (.alice U))
          (ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
            let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a);
            let (bs, chAnc) := (seqBobEquiv Ps).symm b;
            let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs;
            φ.ofLp (ai, ch, bi) * rest (rA, rB, chAnc)) =
          ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
            let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a);
            let (bs, chAnc) := (seqBobEquiv Ps).symm b;
            let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs;
            (stepEquiv x y (.alice U) φ).ofLp (ai, ch, bi) * rest (rA, rB, chAnc) := by
        rw [hsplit, map_sum]
        have hsum_term : ∀ bi : Fin (Ps i).dB,
            stepEquiv x y (liftStep (.alice U))
              (ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
                let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA)
                  ((seqAliceEquiv Ps).symm a);
                let (bs, chAnc) := (seqBobEquiv Ps).symm b;
                let (bi', rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs;
                (if bi' = bi then φ.ofLp (ai, ch, bi) else 0) * rest (rA, rB, chAnc)) =
            ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
              let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA)
                ((seqAliceEquiv Ps).symm a);
              let (bs, chAnc) := (seqBobEquiv Ps).symm b;
              let (bi', rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs;
              (if bi' = bi then (stepEquiv x y (.alice U) φ).ofLp (ai, ch, bi) else 0) *
                rest (rA, rB, chAnc) := fun bi ↦
          seqLiftAliceChannel_apply Ps i (U x) φ bi rest
        simp_rw [hsum_term]
        ext ⟨a, ch, b⟩
        rw [ofLp_sum]
        set bi0 := (splitAtEquiv i (fun j ↦ Fin (Ps j).dB) ((seqBobEquiv Ps).symm b).1).1
        rw [Finset.sum_eq_single bi0]
        · simp [bi0]
        · intro bi _ hbi; simp [bi0, hbi.symm]
        · intro h; exact absurd (Finset.mem_univ bi0) h
      change stepsUnitary x y (restSteps.map liftStep) (stepEquiv x y (liftStep (.alice U)) _) = _
      rw [hstep]
      exact ih (stepEquiv x y (.alice U) φ)
    | bob V =>
      have hstep : stepEquiv x y (liftStep (.bob V))
          (ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
            let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a);
            let (bs, chAnc) := (seqBobEquiv Ps).symm b;
            let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs;
            φ.ofLp (ai, ch, bi) * rest (rA, rB, chAnc)) =
          ketFn (Fin dATot × Bool × Fin dBTot) fun (a, ch, b) ↦
            let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a);
            let (bs, chAnc) := (seqBobEquiv Ps).symm b;
            let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs;
            (stepEquiv x y (.bob V) φ).ofLp (ai, ch, bi) * rest (rA, rB, chAnc) :=
        seqLiftBobChannel_apply Ps i (V y) φ rest
      change stepsUnitary x y (restSteps.map liftStep) (stepEquiv x y (liftStep (.bob V)) _) = _
      rw [hstep]
      exact ih (stepEquiv x y (.bob V) φ)

private theorem seqRoundSteps_spec {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (x : X) (y : Y) (r : ℕ) (hr : r < k) :
    stepsUnitary x y (seqRoundSteps Ps ⟨r, hr⟩) (seqStateAt Ps x y r) =
      seqStateAt Ps x y (r + 1) := by
  let i : Fin k := ⟨r, hr⟩
  let restFn : (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dA) ×
      (∀ j : {j : Fin k // j ≠ i}, Fin (Ps j.1).dB) × (Fin k → Bool) → ℂ :=
    fun (rA, rB, chAnc) ↦
      if chAnc i = false then
        ∏ j : {j : Fin k // j ≠ i},
          if j.1.val < r then ((Ps j.1).finalState x y).ofLp (rA j, chAnc j.1, rB j)
          else if chAnc j.1 = false then (Ps j.1).init.ofLp (rA j, rB j) else 0
      else 0
  have hprod_split : ∀ (f : Fin k → ℂ),
      (∏ j : Fin k, f j) = f i * ∏ j : {j : Fin k // j ≠ i}, f j.1 := fun f ↦ by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j ↦ j = i)]
    congr 1
    convert Fintype.prod_unique (fun j : {j // j = i} ↦ f j.1)
  have hpre_eq : seqStateAt Ps x y r =
      ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        ((if ch = false then (1 : ℂ) else 0) * (Ps i).init.ofLp (ai, bi)) *
          restFn (rA, rB, chAnc) := by
    ext ⟨a, ch, b⟩
    dsimp [seqStateAt, ketFn, restFn]
    rw [hprod_split]
    have hlt : ¬ (i.val < r) := by simp [i]
    simp only [hlt, ↓reduceIte, splitAtEquiv]
    cases ch <;> cases ((seqBobEquiv Ps).symm b).2 i <;> simp
  let φ0 := (Ps i).initState
  let φ1 := liftAliceWorkspace ((Ps i).initA x) φ0
  let φ2 := liftBobWorkspace ((Ps i).initB y) φ1
  let φ3 := stepsUnitary x y (Ps i).steps φ2
  let φ4 := liftBobChannelEquiv ((Ps i).finalB y) φ3
  have hφ4 : φ4 = (Ps i).finalState x y := by
    rw [QuantumProtocol.finalState_def, foldl_applyStep_eq_stepsUnitary]; rfl
  rw [show seqRoundSteps Ps i =
      ([.alice fun x' ↦ seqLiftAliceWs Ps i ((Ps i).initA x'),
        .bob fun y' ↦ seqLiftBobWs Ps i ((Ps i).initB y')] ++
        ((Ps i).steps.map fun
          | .alice U => .alice fun x' ↦ seqLiftAliceChannel Ps i (U x')
          | .bob V => .bob fun y' ↦ seqLiftBobChannel Ps i (V y'))) ++
      [.bob fun y' ↦ seqLiftBobChannel Ps i ((Ps i).finalB y'), seqSwapChAncStep Ps i] from rfl]
  rw [stepsUnitary_append, stepsUnitary_append, hpre_eq]
  have hs1 : stepsUnitary x y [.alice fun x' ↦ seqLiftAliceWs Ps i ((Ps i).initA x'),
      .bob fun y' ↦ seqLiftBobWs Ps i ((Ps i).initB y')]
      (ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        ((if ch = false then (1 : ℂ) else 0) * (Ps i).init.ofLp (ai, bi)) *
          restFn (rA, rB, chAnc)) =
      ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        φ2.ofLp (ai, ch, bi) * restFn (rA, rB, chAnc) := by
    simp only [stepsUnitary_cons, stepsUnitary_nil, LinearIsometryEquiv.trans_refl,
      LinearIsometryEquiv.trans_apply]
    change stepEquiv x y (.bob fun y' ↦ seqLiftBobWs Ps i ((Ps i).initB y'))
        (stepEquiv x y (.alice fun x' ↦ seqLiftAliceWs Ps i ((Ps i).initA x')) _) = _
    have hsplitA : (ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        ((if ch = false then (1 : ℂ) else 0) * (Ps i).init.ofLp (ai, bi)) *
          restFn (rA, rB, chAnc)) =
        ∑ bi : Fin (Ps i).dB, ketFn _ fun (a, ch, b) ↦
          let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          let (bs, chAnc) := (seqBobEquiv Ps).symm b
          let (bi', rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
          (Ps i).init.ofLp (ai, bi) *
            ((if bi' = bi ∧ ch = false then (1 : ℂ) else 0) * restFn (rA, rB, chAnc)) := by
      ext ⟨a, ch, b⟩
      rw [ofLp_sum]
      set bi0 := (splitAtEquiv i (fun j ↦ Fin (Ps j).dB) ((seqBobEquiv Ps).symm b).1).1
      rw [Finset.sum_eq_single bi0]
      · simp [bi0]
      · intro bi _ hbi; simp [bi0, hbi.symm]
      · intro h; exact absurd (Finset.mem_univ bi0) h
    have hstepA : stepEquiv x y (.alice fun x' ↦ seqLiftAliceWs Ps i ((Ps i).initA x'))
        (ketFn _ fun (a, ch, b) ↦
          let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          let (bs, chAnc) := (seqBobEquiv Ps).symm b
          let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
          ((if ch = false then (1 : ℂ) else 0) * (Ps i).init.ofLp (ai, bi)) *
            restFn (rA, rB, chAnc)) =
        ketFn _ fun (a, ch, b) ↦
          let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          let (bs, chAnc) := (seqBobEquiv Ps).symm b
          let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
          φ1.ofLp (ai, ch, bi) * restFn (rA, rB, chAnc) := by
      rw [hsplitA, map_sum]
      have hterm : ∀ bi : Fin (Ps i).dB,
          stepEquiv x y (.alice fun x' ↦ seqLiftAliceWs Ps i ((Ps i).initA x'))
            (ketFn _ fun (a, ch, b) ↦
              let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
              let (bs, chAnc) := (seqBobEquiv Ps).symm b
              let (bi', rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
              (Ps i).init.ofLp (ai, bi) *
                ((if bi' = bi ∧ ch = false then (1 : ℂ) else 0) * restFn (rA, rB, chAnc))) =
          ketFn _ fun (a, ch, b) ↦
            let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
            let (bs, chAnc) := (seqBobEquiv Ps).symm b
            let (bi', rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
            ((Ps i).initA x (ketFn (Fin (Ps i).dA) fun ai ↦ (Ps i).init.ofLp (ai, bi))).ofLp ai *
              ((if bi' = bi ∧ ch = false then (1 : ℂ) else 0) * restFn (rA, rB, chAnc)) :=
        fun bi ↦ by
          simpa only [stepEquiv_alice] using seqLiftAliceWs_apply Ps i ((Ps i).initA x)
            (fun ai ↦ (Ps i).init.ofLp (ai, bi))
            (fun (ch, b, rA) ↦
              let (bs, chAnc) := (seqBobEquiv Ps).symm b
              let (bi', rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
              (if bi' = bi ∧ ch = false then (1 : ℂ) else 0) * restFn (rA, rB, chAnc))
      simp_rw [hterm]
      ext ⟨a, ch, b⟩
      rw [ofLp_sum]
      set bi0 := (splitAtEquiv i (fun j ↦ Fin (Ps j).dB) ((seqBobEquiv Ps).symm b).1).1
      rw [Finset.sum_eq_single bi0]
      · have hzero : (WithLp.toLp 2 fun _ : Fin (Ps i).dA ↦ (0 : ℂ)) = 0 := rfl
        simp only [φ1, φ0, liftAliceWorkspace_apply, QuantumProtocol.initState_apply, ketFn]
        cases ch <;> simp [bi0, hzero]
      · intro bi _ hbi; simp [bi0, hbi.symm]
      · intro h; exact absurd (Finset.mem_univ bi0) h
    rw [hstepA]
    have hsplitB : (ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        φ1.ofLp (ai, ch, bi) * restFn (rA, rB, chAnc)) =
        ∑ ai : Fin (Ps i).dA, ∑ ch₀ : Bool, ketFn _ fun (a, ch, b) ↦
          let (ai', rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          let (bs, chAnc) := (seqBobEquiv Ps).symm b
          let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
          φ1.ofLp (ai, ch₀, bi) *
            ((if ai' = ai ∧ ch = ch₀ then (1 : ℂ) else 0) * restFn (rA, rB, chAnc)) := by
      ext ⟨a, ch, b⟩
      rw [ofLp_sum]
      set ai0 := (splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)).1
      rw [Finset.sum_eq_single ai0]
      · rw [ofLp_sum, Finset.sum_eq_single ch]
        · simp [ai0]
        · intro ch₀ _ hch₀; simp [ai0, hch₀.symm]
        · intro h; exact absurd (Finset.mem_univ ch) h
      · intro ai _ hai
        rw [ofLp_sum]
        refine Finset.sum_eq_zero fun ch₀ _ ↦ by simp [ai0, hai.symm]
      · intro h; exact absurd (Finset.mem_univ ai0) h
    rw [hsplitB, map_sum]
    have htermB : ∀ (ai : Fin (Ps i).dA),
        stepEquiv x y (.bob fun y' ↦ seqLiftBobWs Ps i ((Ps i).initB y'))
          (∑ ch₀ : Bool, ketFn _ fun (a, ch, b) ↦
            let (ai', rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
            let (bs, chAnc) := (seqBobEquiv Ps).symm b
            let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
            φ1.ofLp (ai, ch₀, bi) *
              ((if ai' = ai ∧ ch = ch₀ then (1 : ℂ) else 0) * restFn (rA, rB, chAnc))) =
        ∑ ch₀ : Bool, ketFn _ fun (a, ch, b) ↦
          let (ai', rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          let (bs, chAnc) := (seqBobEquiv Ps).symm b
          let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
          ((Ps i).initB y (ketFn (Fin (Ps i).dB) fun bi ↦ φ1.ofLp (ai, ch₀, bi))).ofLp bi *
            ((if ai' = ai ∧ ch = ch₀ then (1 : ℂ) else 0) * restFn (rA, rB, chAnc)) := fun ai ↦ by
      rw [map_sum]
      refine Finset.sum_congr rfl fun ch₀ _ ↦ ?_
      simpa only [stepEquiv_bob] using seqLiftBobWs_apply Ps i ((Ps i).initB y)
        (fun bi ↦ φ1.ofLp (ai, ch₀, bi))
        (fun (a, ch, rB, chAnc) ↦
          let (ai', rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
          (if ai' = ai ∧ ch = ch₀ then (1 : ℂ) else 0) * restFn (rA, rB, chAnc))
    simp_rw [htermB]
    ext ⟨a, ch, b⟩
    rw [ofLp_sum]
    set ai0 := (splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)).1
    rw [Finset.sum_eq_single ai0]
    · rw [ofLp_sum, Finset.sum_eq_single ch]
      · simp [φ2, liftBobWorkspace_apply, ketFn, ai0]
      · intro ch₀ _ hch₀; simp [ai0, hch₀.symm]
      · intro h; exact absurd (Finset.mem_univ ch) h
    · intro ai _ hai
      rw [ofLp_sum]
      refine Finset.sum_eq_zero fun ch₀ _ ↦ by simp [ai0, hai.symm]
    · intro h; exact absurd (Finset.mem_univ ai0) h
  rw [hs1, seqLiftBobChannel_comp_step Ps i x y (Ps i).steps φ2 restFn]
  have htail : stepsUnitary x y
      [.bob fun y' ↦ seqLiftBobChannel Ps i ((Ps i).finalB y'), seqSwapChAncStep Ps i] =
      (stepEquiv x y (.bob fun y' ↦ seqLiftBobChannel Ps i ((Ps i).finalB y'))).trans
        (stepEquiv x y (seqSwapChAncStep Ps i)) := rfl
  have hfinalB : stepEquiv x y (.bob fun y' ↦ seqLiftBobChannel Ps i ((Ps i).finalB y'))
      (ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        φ3.ofLp (ai, ch, bi) * restFn (rA, rB, chAnc)) =
      ketFn _ fun (a, ch, b) ↦
        let (ai, rA) := splitAtEquiv i (fun j ↦ Fin (Ps j).dA) ((seqAliceEquiv Ps).symm a)
        let (bs, chAnc) := (seqBobEquiv Ps).symm b
        let (bi, rB) := splitAtEquiv i (fun j ↦ Fin (Ps j).dB) bs
        φ4.ofLp (ai, ch, bi) * restFn (rA, rB, chAnc) :=
    seqLiftBobChannel_apply Ps i ((Ps i).finalB y) φ3 restFn
  rw [htail, LinearIsometryEquiv.trans_apply, hfinalB, hφ4]
  ext ⟨a, ch, b⟩
  rw [step_seqSwapChAncStep]
  dsimp [seqStateAt, ketFn, restFn]
  simp only [Equiv.symm_apply_apply, Function.update_self]
  have hupd_eq : Function.update ((seqBobEquiv Ps).symm b).2 i ch =
      fun j ↦ if j = i then ch else ((seqBobEquiv Ps).symm b).2 j := by
    ext j; by_cases hj : j = i <;> simp [hj]
  simp_rw [hupd_eq]
  rw [hprod_split]
  have hir1 : i.val < r + 1 := by simp [i]
  simp only [hir1, ↓reduceIte, splitAtEquiv, Equiv.coe_fn_mk]
  have hother : ∀ j : {j : Fin k // j ≠ i},
      (if (j.1 : ℕ) < r then
        ((Ps j.1).finalState x y).ofLp ((seqAliceEquiv Ps).symm a j.1,
          (if j.1 = i then ch else ((seqBobEquiv Ps).symm b).2 j.1),
          ((seqBobEquiv Ps).symm b).1 j.1)
      else if (if j.1 = i then ch else ((seqBobEquiv Ps).symm b).2 j.1) = false then
        (Ps j.1).init.ofLp ((seqAliceEquiv Ps).symm a j.1, ((seqBobEquiv Ps).symm b).1 j.1)
      else 0) =
      (if (j.1 : ℕ) < r + 1 then
        ((Ps j.1).finalState x y).ofLp ((seqAliceEquiv Ps).symm a j.1,
          ((seqBobEquiv Ps).symm b).2 j.1, ((seqBobEquiv Ps).symm b).1 j.1)
      else if ((seqBobEquiv Ps).symm b).2 j.1 = false then
        (Ps j.1).init.ofLp ((seqAliceEquiv Ps).symm a j.1, ((seqBobEquiv Ps).symm b).1 j.1)
      else 0) := fun ⟨j, hj⟩ ↦ by
    have hjr : j.val < r + 1 ↔ j.val < r := by
      have : j.val ≠ r := fun h ↦ hj (Fin.ext h)
      omega
    simp [hj, hjr]
  have hprod_other : (∏ j : {j : Fin k // j ≠ i},
      if (j.1 : ℕ) < r then
        ((Ps j.1).finalState x y).ofLp ((seqAliceEquiv Ps).symm a j.1,
          (if j.1 = i then ch else ((seqBobEquiv Ps).symm b).2 j.1),
          ((seqBobEquiv Ps).symm b).1 j.1)
      else if (if j.1 = i then ch else ((seqBobEquiv Ps).symm b).2 j.1) = false then
        (Ps j.1).init.ofLp ((seqAliceEquiv Ps).symm a j.1, ((seqBobEquiv Ps).symm b).1 j.1)
      else 0) =
      ∏ j : {j : Fin k // j ≠ i},
        if (j.1 : ℕ) < r + 1 then
          ((Ps j.1).finalState x y).ofLp ((seqAliceEquiv Ps).symm a j.1,
            ((seqBobEquiv Ps).symm b).2 j.1, ((seqBobEquiv Ps).symm b).1 j.1)
        else if ((seqBobEquiv Ps).symm b).2 j.1 = false then
          (Ps j.1).init.ofLp ((seqAliceEquiv Ps).symm a j.1, ((seqBobEquiv Ps).symm b).1 j.1)
        else 0 :=
    Finset.prod_congr rfl fun j _ ↦ hother j
  cases ch
  · simp only [↓reduceIte, one_mul]
    exact congrArg (((Ps i).finalState x y).ofLp ((seqAliceEquiv Ps).symm a i,
      ((seqBobEquiv Ps).symm b).2 i, ((seqBobEquiv Ps).symm b).1 i) * ·) hprod_other
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, mul_zero]

private theorem quantumSeqMajority_finalState {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (t : ℕ) (x : X) (y : Y) :
    (quantumSeqMajority Ps t).finalState x y = seqStateAt Ps x y k := by
  rw [QuantumProtocol.finalState_def]
  have hidA : (quantumSeqMajority Ps t).initA x = LinearIsometryEquiv.refl _ _ := rfl
  have hidB : (quantumSeqMajority Ps t).initB y = LinearIsometryEquiv.refl _ _ := rfl
  have hidF : (quantumSeqMajority Ps t).finalB y = LinearIsometryEquiv.refl _ _ := rfl
  rw [hidF, liftBobChannel_refl]
  change ((quantumSeqMajority Ps t).steps.foldl (fun ψ s ↦ applyStep x y s ψ)
    (liftBobWorkspace ((quantumSeqMajority Ps t).initB y)
      (liftAliceWorkspace ((quantumSeqMajority Ps t).initA x)
        (quantumSeqMajority Ps t).initState))) = _
  rw [hidA, hidB, liftAliceWorkspace_refl, liftBobWorkspace_refl, foldl_applyStep_eq_stepsUnitary]
  have hinit_eq : (quantumSeqMajority Ps t).initState =
      ketFn (Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool ×
          Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))) (fun (a, ch, b) ↦
        let a' := (seqAliceEquiv Ps).symm a
        let b' := (seqBobEquiv Ps).symm b
        if ch = false ∧ b'.2 = (fun _ ↦ false) then
          ∏ i : Fin k, (Ps i).init.ofLp (a' i, b'.1 i)
        else 0) := by
    ext ⟨a, ch, b⟩
    rw [QuantumProtocol.initState_apply]; dsimp [quantumSeqMajority, ketFn]
    cases ch <;> simp
  have hstep_eq : (quantumSeqMajority Ps t).steps = (List.finRange k).flatMap (seqRoundSteps Ps) :=
    rfl
  change stepsUnitary x y (quantumSeqMajority Ps t).steps (quantumSeqMajority Ps t).initState = _
  rw [hstep_eq, hinit_eq]
  have hpart : ∀ r ≤ k,
      stepsUnitary x y (((List.finRange k).take r).flatMap (seqRoundSteps Ps))
          (ketFn (Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool ×
              Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool)))) fun (a, ch, b) ↦
            let a' := (seqAliceEquiv Ps).symm a
            let b' := (seqBobEquiv Ps).symm b
            if ch = false ∧ b'.2 = (fun _ ↦ false) then
              ∏ i : Fin k, (Ps i).init.ofLp (a' i, b'.1 i)
            else 0) = seqStateAt Ps x y r := by
    intro r hr
    induction r with
    | zero =>
      rw [List.take_zero, List.flatMap_nil]
      ext ⟨a, ch, b⟩
      rw [stepsUnitary_nil, LinearIsometryEquiv.coe_refl]; dsimp [ketFn, seqStateAt]
      cases ch
      · simp only [↓reduceIte, true_and, one_mul]
        split_ifs with h
        · simp [h]
        · symm
          refine Finset.prod_eq_zero_iff.mpr ?_
          by_contra hall
          push Not at hall
          have hall' : ((seqBobEquiv Ps).symm b).2 = fun _ ↦ false := by
            ext i
            by_contra hi
            exact (hall i (Finset.mem_univ i)) (by simp [hi])
          exact h hall'
      · simp
    | succ r ih =>
      rw [take_finRange_succ' k r hr, List.flatMap_append, List.flatMap_singleton,
        stepsUnitary_append, ih (Nat.le_of_lt hr), seqRoundSteps_spec Ps x y r hr]
  have hfin := hpart k le_rfl
  rw [List.take_of_length_le (by simp)] at hfin
  exact hfin

theorem quantumSeqMajority_acceptProb {X Y : Type*} {k : ℕ}
    (Ps : Fin k → QuantumProtocol X Y) (t : ℕ) (x : X) (y : Y) :
    (quantumSeqMajority Ps t).acceptProb x y =
      ∑ v ∈ (univ.filter fun v : Fin k → Bool ↦
          t ≤ #(univ.filter fun i : Fin k ↦ v i = true)),
        ∏ i : Fin k, if v i then (Ps i).acceptProb x y else 1 - (Ps i).acceptProb x y := by
  classical
  have hfs := quantumSeqMajority_finalState Ps t x y
  rw [QuantumProtocol.acceptProb_def, hfs]; dsimp only [measureProb]
  change ∑ p : Fin (Fintype.card (∀ i, Fin (Ps i).dA)) × Bool ×
      Fin (Fintype.card ((∀ i, Fin (Ps i).dB) × (Fin k → Bool))) with (p.2.1, p.2.2) ∈
      univ.filter (fun p ↦ t ≤ #(univ.filter fun i : Fin k ↦
        decide ((((seqBobEquiv Ps).symm p.2).2 i,
          ((seqBobEquiv Ps).symm p.2).1 i) ∈ (Ps i).accept y))),
      ‖(seqStateAt Ps x y k).ofLp p‖ ^ 2 = _
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsum_a : ∀ (ch : Bool)
      (b : Fin (Fintype.card ((∀ i : Fin k, Fin (Ps i).dB) × (Fin k → Bool)))),
      ∑ a : Fin (Fintype.card (∀ i : Fin k, Fin (Ps i).dA)),
        (if (ch, b) ∈ univ.filter (fun p : Bool ×
            Fin (Fintype.card ((∀ i : Fin k, Fin (Ps i).dB) × (Fin k → Bool))) ↦
            t ≤ #(univ.filter fun i : Fin k ↦
              decide ((((seqBobEquiv Ps).symm p.2).2 i,
                ((seqBobEquiv Ps).symm p.2).1 i) ∈ (Ps i).accept y))) then
          ‖(seqStateAt Ps x y k).ofLp (a, ch, b)‖ ^ 2 else 0) =
      if ch = false ∧ t ≤ #(univ.filter fun i : Fin k ↦
          decide ((((seqBobEquiv Ps).symm b).2 i,
            ((seqBobEquiv Ps).symm b).1 i) ∈ (Ps i).accept y)) then
        ∏ i : Fin k, ∑ ai : Fin (Ps i).dA,
          ‖((Ps i).finalState x y).ofLp (ai, ((seqBobEquiv Ps).symm b).2 i,
            ((seqBobEquiv Ps).symm b).1 i)‖ ^ 2
      else 0 := by
    intro ch b
    simp only [mem_filter, mem_univ, true_and]
    by_cases hcond : ch = false ∧ t ≤ #(univ.filter fun i : Fin k ↦
        decide ((((seqBobEquiv Ps).symm b).2 i,
          ((seqBobEquiv Ps).symm b).1 i) ∈ (Ps i).accept y))
    · rcases hcond with ⟨rfl, ht⟩
      simp only [ht, ↓reduceIte, true_and]
      have hterm : ∀ a, ‖(seqStateAt Ps x y k).ofLp (a, false, b)‖ ^ 2 =
          ∏ i : Fin k, ‖((Ps i).finalState x y).ofLp ((seqAliceEquiv Ps).symm a i,
            ((seqBobEquiv Ps).symm b).2 i, ((seqBobEquiv Ps).symm b).1 i)‖ ^ 2 := fun a ↦ by
        dsimp [seqStateAt, ketFn]
        simp [norm_prod, Finset.prod_pow]
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
      rw [← Equiv.sum_comp (seqAliceEquiv Ps)]
      simp_rw [Equiv.symm_apply_apply]
      exact (Fintype.prod_sum (fun i (ai : Fin (Ps i).dA) ↦
        ‖((Ps i).finalState x y).ofLp (ai, ((seqBobEquiv Ps).symm b).2 i,
          ((seqBobEquiv Ps).symm b).1 i)‖ ^ 2)).symm
    · cases ch
      · have hnot : ¬ (t ≤ #(univ.filter fun i : Fin k ↦
            decide ((((seqBobEquiv Ps).symm b).2 i,
              ((seqBobEquiv Ps).symm b).1 i) ∈ (Ps i).accept y))) :=
          fun h ↦ hcond ⟨rfl, h⟩
        simp only [decide_eq_true_eq] at hnot
        simp [hnot]
      · simp [seqStateAt, ketFn]
  rw [Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type, hsum_a, Fintype.sum_bool]
  simp only [Bool.true_eq_false, false_and, ↓reduceIte, true_and, Finset.sum_const_zero, zero_add]
  rw [← Equiv.sum_comp (seqBobEquiv Ps)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hpartition : ∀ v : Fin k → Bool,
      (∑ bs : (∀ i : Fin k, Fin (Ps i).dB), ∑ chAnc : Fin k → Bool,
        if (fun i ↦ decide ((chAnc i, bs i) ∈ (Ps i).accept y)) = v ∧
            t ≤ #(univ.filter fun i : Fin k ↦ v i = true) then
          ∏ i : Fin k, ∑ ai : Fin (Ps i).dA,
            ‖((Ps i).finalState x y).ofLp (ai, chAnc i, bs i)‖ ^ 2
        else 0) =
      if t ≤ #(univ.filter fun i : Fin k ↦ v i = true) then
        ∏ i : Fin k, if v i then (Ps i).acceptProb x y else 1 - (Ps i).acceptProb x y
      else 0 := fun v ↦ by
    by_cases hv : t ≤ #(univ.filter fun i : Fin k ↦ v i = true)
    · simp only [hv, and_true, ↓reduceIte]
      have hswap : (∑ bs : (∀ i : Fin k, Fin (Ps i).dB), ∑ chAnc : Fin k → Bool,
            if (fun i ↦ decide ((chAnc i, bs i) ∈ (Ps i).accept y)) = v then
              ∏ i : Fin k, ∑ ai : Fin (Ps i).dA,
                ‖((Ps i).finalState x y).ofLp (ai, chAnc i, bs i)‖ ^ 2
            else 0) =
          ∑ q : (∀ i : Fin k, Bool × Fin (Ps i).dB),
            ∏ i : Fin k, if decide (q i ∈ (Ps i).accept y) = v i then
              ∑ ai : Fin (Ps i).dA, ‖((Ps i).finalState x y).ofLp (ai, (q i).1, (q i).2)‖ ^ 2
            else 0 := by
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv
          { toFun := fun (bs, chAnc) i ↦ (chAnc i, bs i)
            invFun := fun q ↦ (fun i ↦ (q i).2, fun i ↦ (q i).1)
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun (bs, chAnc) ↦ ?_
        by_cases hfeq : (fun i ↦ decide ((chAnc i, bs i) ∈ (Ps i).accept y)) = v
        · have hpt : ∀ i, decide ((chAnc i, bs i) ∈ (Ps i).accept y) = v i := congrFun hfeq
          simp [hpt]
        · have hne : ∃ i, decide ((chAnc i, bs i) ∈ (Ps i).accept y) ≠ v i := by
            by_contra hall
            push Not at hall
            exact hfeq (funext hall)
          rcases hne with ⟨i₀, hi₀⟩
          simp only [hfeq, ↓reduceIte]
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hswap, ← Fintype.prod_sum (fun i (q : Bool × Fin (Ps i).dB) ↦
        if decide (q ∈ (Ps i).accept y) = v i then
          ∑ ai : Fin (Ps i).dA, ‖((Ps i).finalState x y).ofLp (ai, q.1, q.2)‖ ^ 2
        else 0)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have htot : (∑ q : Bool × Fin (Ps i).dB, ∑ ai : Fin (Ps i).dA,
          ‖((Ps i).finalState x y).ofLp (ai, q.1, q.2)‖ ^ 2) = 1 := by
        have h1 : (∑ q : Bool × Fin (Ps i).dB, ∑ ai : Fin (Ps i).dA,
            ‖((Ps i).finalState x y).ofLp (ai, q.1, q.2)‖ ^ 2) =
            ‖(Ps i).finalState x y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          nth_rw 2 [Fintype.sum_prod_type]
          rw [Finset.sum_comm]
        rw [h1, QuantumProtocol.norm_finalState, one_pow]
      have hacc : (Ps i).acceptProb x y = ∑ q : Bool × Fin (Ps i).dB,
          if q ∈ (Ps i).accept y then
            ∑ ai : Fin (Ps i).dA, ‖((Ps i).finalState x y).ofLp (ai, q.1, q.2)‖ ^ 2
          else 0 := by
        rw [QuantumProtocol.acceptProb_def]; dsimp [measureProb]
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only
        by_cases hq : q ∈ (Ps i).accept y <;> simp [hq]
      cases hvi : v i
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
        have hsub : (∑ q : Bool × Fin (Ps i).dB,
            if q ∉ (Ps i).accept y then
              ∑ ai : Fin (Ps i).dA, ‖((Ps i).finalState x y).ofLp (ai, q.1, q.2)‖ ^ 2 else 0) +
            (Ps i).acceptProb x y = 1 := by
          rw [hacc, ← Finset.sum_add_distrib, ← htot]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hq : q ∈ (Ps i).accept y <;> simp [hq]
        linarith
      · simp [hacc]
    · simp only [hv, and_false, ↓reduceIte, Finset.sum_const_zero]
  have hsum_v :
      (∑ chAnc : Fin k → Bool, ∑ bs : (∀ i : Fin k, Fin (Ps i).dB),
        if t ≤ #(univ.filter fun i : Fin k ↦ decide ((chAnc i, bs i) ∈ (Ps i).accept y)) then
          ∏ i : Fin k, ∑ ai : Fin (Ps i).dA,
            ‖((Ps i).finalState x y).ofLp (ai, chAnc i, bs i)‖ ^ 2
        else 0) =
      ∑ v : Fin k → Bool,
        if t ≤ #(univ.filter fun i : Fin k ↦ v i = true) then
          ∏ i : Fin k, if v i then (Ps i).acceptProb x y else 1 - (Ps i).acceptProb x y
        else 0 := by
    have hpt_sum : ∀ (chAnc : Fin k → Bool) (bs : ∀ i : Fin k, Fin (Ps i).dB),
        (if t ≤ #(univ.filter fun i : Fin k ↦ decide ((chAnc i, bs i) ∈ (Ps i).accept y)) then
          ∏ i : Fin k, ∑ ai : Fin (Ps i).dA,
            ‖((Ps i).finalState x y).ofLp (ai, chAnc i, bs i)‖ ^ 2
        else 0) =
        ∑ v : Fin k → Bool,
          if (fun i ↦ decide ((chAnc i, bs i) ∈ (Ps i).accept y)) = v ∧
              t ≤ #(univ.filter fun i : Fin k ↦ v i = true) then
            ∏ i : Fin k, ∑ ai : Fin (Ps i).dA,
              ‖((Ps i).finalState x y).ofLp (ai, chAnc i, bs i)‖ ^ 2
          else 0 := fun chAnc bs ↦ by
      rw [Finset.sum_eq_single (fun i ↦ decide ((chAnc i, bs i) ∈ (Ps i).accept y))]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hpt_sum]
    conv_lhs =>
      enter [2, chAnc]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    exact hpartition v
  rw [hsum_v, Finset.sum_filter]

private theorem tsum_toReal_map_mul {α β : Type*} (μ : PMF α) (f : α → β) (g : β → ℝ)
    (hg0 : ∀ b, 0 ≤ g b) (hg1 : ∀ b, g b ≤ 1) :
    (∑' b : β, ((μ.map f) b).toReal * g b) = ∑' a : α, (μ a).toReal * g (f a) := by
  classical
  let F : β → α → ℝ := fun b a ↦ if b = f a then (μ a).toReal * g (f a) else 0
  have h1 : ∀ b : β, ((μ.map f) b).toReal * g b = ∑' a : α, F b a := by
    intro b
    rw [PMF.map_apply]
    have hne : ∀ a : α, (if b = f a then μ a else 0) ≠ ⊤ := fun a ↦ by
      split_ifs
      · exact μ.apply_ne_top a
      · exact ENNReal.zero_ne_top
    rw [ENNReal.tsum_toReal_eq hne, ← tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    dsimp only [F]
    split_ifs with h
    · rw [h]
    · simp
  simp_rw [h1]
  have hμ_sum : Summable fun a : α ↦ (μ a).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hfg : Summable fun a : α ↦ (μ a).toReal * g (f a) :=
    Summable.of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 (f a)))
      (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 (f a))) hμ_sum
  have hb_sum : Summable fun b : β ↦ ((μ.map f) b).toReal * g b :=
    Summable.of_nonneg_of_le (fun b ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 b))
      (fun b ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 b))
      (ENNReal.summable_toReal (by rw [(μ.map f).tsum_coe]; exact ENNReal.one_ne_top))
  have hs : Summable (Function.uncurry F) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry F) fun ⟨b, a⟩ ↦ ?_).mpr
      ⟨fun b ↦ ?_, ?_⟩
    · dsimp only [Function.uncurry, F]
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (hg0 (f a))
      · exact le_rfl
    · refine Summable.of_nonneg_of_le
        (fun a ↦ by
          dsimp only [Function.uncurry, F]
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg (hg0 (f a))
          · exact le_rfl)
        (fun a ↦ by
          dsimp only [Function.uncurry, F]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg ENNReal.toReal_nonneg (hg0 (f a)))
        hfg
    · have hle : (fun b ↦ ∑' a, Function.uncurry F (b, a)) =
          fun b ↦ ((μ.map f) b).toReal * g b := funext fun b ↦ (h1 b).symm
      rw [hle]
      exact hb_sum
  rw [← Summable.tsum_comm hs]
  refine tsum_congr fun a ↦ ?_
  dsimp only [F]
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hb; simp [hb]

private theorem tsum_iid_prod {α : Type*} (μ : PMF α) :
    ∀ k : ℕ, (g : Fin k → α → ℝ) → (∀ i a, 0 ≤ g i a) → (∀ i a, g i a ≤ 1) →
      (∑' Ps : Fin k → α, ((PMF.iid μ k) Ps).toReal * ∏ i : Fin k, g i (Ps i)) =
        ∏ i : Fin k, ∑' a : α, (μ a).toReal * g i a := by
  intro k
  induction k with
  | zero =>
    intro g _ _
    simp [PMF.iid, Subsingleton.elim (default : Fin 0 → α) Fin.elim0]
  | succ k ih =>
    intro g hg0 hg1
    have hμ_sum : Summable fun a : α ↦ (μ a).toReal :=
      ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
    have hsum_g0 : Summable fun a : α ↦ (μ a).toReal * g 0 a :=
      Summable.of_nonneg_of_le (fun a ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 0 a))
        (fun a ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 0 a)) hμ_sum
    have hsum_tail : Summable fun q : Fin k → α ↦
        ((PMF.iid μ k) q).toReal * ∏ i : Fin k, g i.succ (q i) := by
      have hq : Summable fun q : Fin k → α ↦ ((PMF.iid μ k) q).toReal :=
        ENNReal.summable_toReal (by rw [(PMF.iid μ k).tsum_coe]; exact ENNReal.one_ne_top)
      refine Summable.of_nonneg_of_le
        (fun q ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ ↦ hg0 i.succ (q i)))
        (fun q ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Finset.prod_le_one₀ (fun i _ ↦ hg0 i.succ (q i)) (fun i _ ↦ hg1 i.succ (q i)))) hq
    have heq_fn : (fun p : α × (Fin k → α) ↦
        ((PMF.iid μ (k + 1)) (Fin.cons (α := fun _ ↦ α) p.1 p.2)).toReal *
          ∏ i : Fin (k + 1), g i (Fin.cons (α := fun _ ↦ α) p.1 p.2 i)) =
        fun p : α × (Fin k → α) ↦
          ((μ p.1).toReal * g 0 p.1) *
            (((PMF.iid μ k) p.2).toReal * ∏ i : Fin k, g i.succ (p.2 i)) := by
      ext p
      rw [PMF.iid_apply, ENNReal.toReal_prod, Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0 : Fin.cons (α := fun _ ↦ α) p.1 p.2 0 = p.1 := rfl
      have hsucc : ∀ i : Fin k, Fin.cons (α := fun _ ↦ α) p.1 p.2 i.succ = p.2 i := fun _ ↦ rfl
      simp only [h0, hsucc]
      rw [PMF.iid_apply, ENNReal.toReal_prod]
      ring
    have htot_sum : Summable fun Ps : Fin (k + 1) → α ↦
        ((PMF.iid μ (k + 1)) Ps).toReal * ∏ i : Fin (k + 1), g i (Ps i) := by
      have hq : Summable fun Ps : Fin (k + 1) → α ↦ ((PMF.iid μ (k + 1)) Ps).toReal :=
        ENNReal.summable_toReal
          (by rw [(PMF.iid μ (k + 1)).tsum_coe]; exact ENNReal.one_ne_top)
      refine Summable.of_nonneg_of_le
        (fun Ps ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ ↦ hg0 i (Ps i)))
        (fun Ps ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
          (Finset.prod_le_one₀ (fun i _ ↦ hg0 i (Ps i)) (fun i _ ↦ hg1 i (Ps i)))) hq
    have hfg : Summable fun p : α × (Fin k → α) ↦
        ((μ p.1).toReal * g 0 p.1) *
          (((PMF.iid μ k) p.2).toReal * ∏ i : Fin k, g i.succ (p.2 i)) := by
      rw [← heq_fn]
      exact (Equiv.summable_iff (Fin.consEquiv fun _ ↦ α)).mpr htot_sum
    have heq : (∑' Ps : Fin (k + 1) → α,
          ((PMF.iid μ (k + 1)) Ps).toReal * ∏ i : Fin (k + 1), g i (Ps i)) =
        ∑' p : α × (Fin k → α),
          ((μ p.1).toReal * g 0 p.1) *
            (((PMF.iid μ k) p.2).toReal * ∏ i : Fin k, g i.succ (p.2 i)) := by
      rw [← Equiv.tsum_eq (Fin.consEquiv fun _ ↦ α)]
      exact tsum_congr fun p ↦ congrFun heq_fn p
    rw [heq, ← hsum_g0.tsum_mul_tsum hsum_tail hfg, Fin.prod_univ_succ]
    congr 1
    exact ih (fun i ↦ g i.succ) (fun i ↦ hg0 i.succ) (fun i ↦ hg1 i.succ)

/-- Sequential `2 * r`-fold majority amplification for `PublicCoinQuantum`, preserving
`IsUnentangled` and boosting error `1 / 6` to `(5 / 9 : ℝ) ^ r`. -/
theorem publicCoinQuantum_seq_amplify {X Y : Type*} (f : X → Y → Option Bool)
    (μ : PublicCoinQuantum X Y) (C : ℕ) (hcost : ∀ P ∈ μ.support, P.cost ≤ C)
    (hunent : μ.IsUnentangled) (hsol : μ.Solves (1 / 6) f) (r : ℕ) :
    ∃ ν : PublicCoinQuantum X Y,
      ν.IsUnentangled ∧
        ν.cost ≤ ((2 * r * (C + 4) : ℕ) : ℕ∞) ∧
        ν.Solves ((5 / 9 : ℝ) ^ r) f := by
  classical
  let ν : PublicCoinQuantum X Y := (PMF.iid μ (2 * r)).map fun Ps ↦ quantumSeqMajority Ps r
  refine ⟨ν, ?_, ?_, ?_⟩
  · intro Q hQ
    rw [PMF.mem_support_map_iff] at hQ
    rcases hQ with ⟨Ps, hPs, rfl⟩
    rw [PMF.mem_support_iid_iff] at hPs
    exact quantumSeqMajority_isUnentangled Ps (fun i ↦ hunent (Ps i) (hPs i)) r
  · refine PMF.maxCost_le_iff.mpr fun Q hQ ↦ ?_
    rw [PMF.mem_support_map_iff] at hQ
    rcases hQ with ⟨Ps, hPs, rfl⟩
    rw [PMF.mem_support_iid_iff] at hPs
    rw [quantumSeqMajority_cost]
    have hle : ∑ i : Fin (2 * r), ((Ps i).cost + 4) ≤ 2 * r * (C + 4) := by
      calc ∑ i : Fin (2 * r), ((Ps i).cost + 4)
          ≤ ∑ _i : Fin (2 * r), (C + 4) :=
            Finset.sum_le_sum fun i _ ↦ Nat.add_le_add_right (hcost (Ps i) (hPs i)) 4
        _ = 2 * r * (C + 4) := by simp
    exact_mod_cast hle
  · intro x y
    have hν_acc : ν.acceptProb x y =
        ∑ v ∈ (univ.filter fun v : Fin (2 * r) → Bool ↦
            r ≤ #(univ.filter fun i : Fin (2 * r) ↦ v i = true)),
          ∏ i : Fin (2 * r), if v i then μ.acceptProb x y else 1 - μ.acceptProb x y := by
      rw [PublicCoinQuantum.acceptProb_def]; dsimp [ν]
      have hts : (∑' Q : QuantumProtocol X Y,
            (((PMF.iid μ (2 * r)).map fun Ps ↦ quantumSeqMajority Ps r) Q).toReal *
              Q.acceptProb x y) =
          ∑' Ps : Fin (2 * r) → QuantumProtocol X Y,
            ((PMF.iid μ (2 * r)) Ps).toReal * (quantumSeqMajority Ps r).acceptProb x y :=
        tsum_toReal_map_mul (PMF.iid μ (2 * r)) (fun Ps ↦ quantumSeqMajority Ps r)
          (fun Q ↦ Q.acceptProb x y) (fun Q ↦ Q.acceptProb_nonneg x y)
          (fun Q ↦ Q.acceptProb_le_one x y)
      rw [hts]
      simp_rw [quantumSeqMajority_acceptProb]
      simp_rw [Finset.mul_sum]
      rw [Summable.tsum_finsetSum]
      · refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hterm := tsum_iid_prod μ
          (2 * r) (fun i P ↦ if v i then P.acceptProb x y else 1 - P.acceptProb x y)
          (fun i P ↦ by cases v i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
            [exact sub_nonneg.mpr (P.acceptProb_le_one x y); exact P.acceptProb_nonneg x y])
          (fun i P ↦ by cases v i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
            [linarith [P.acceptProb_nonneg x y]; exact P.acceptProb_le_one x y])
        rw [hterm]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases v i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hμs : Summable fun P : QuantumProtocol X Y ↦ (μ P).toReal :=
            ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
          have h1 : (∑' P : QuantumProtocol X Y, (μ P).toReal) = 1 := by
            rw [← ENNReal.tsum_toReal_eq (fun P ↦ μ.apply_ne_top P), μ.tsum_coe, ENNReal.toReal_one]
          have hsub : (∑' P : QuantumProtocol X Y, (μ P).toReal * (1 - P.acceptProb x y)) =
              (∑' P : QuantumProtocol X Y, (μ P).toReal) -
                (∑' P : QuantumProtocol X Y, (μ P).toReal * P.acceptProb x y) := by
            simp_rw [mul_sub, mul_one]
            exact hμs.tsum_sub (μ.summable_acceptProb x y)
          rw [hsub, h1, PublicCoinQuantum.acceptProb_def]
        · simp [PublicCoinQuantum.acceptProb_def]
      · intro v _
        have hq : Summable fun Ps : Fin (2 * r) → QuantumProtocol X Y ↦
            ((PMF.iid μ (2 * r)) Ps).toReal :=
          ENNReal.summable_toReal (by rw [(PMF.iid μ (2 * r)).tsum_coe]; exact ENNReal.one_ne_top)
        refine Summable.of_nonneg_of_le
          (fun Ps ↦ mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ ↦ by
            cases v i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
              [exact sub_nonneg.mpr ((Ps i).acceptProb_le_one x y);
                exact (Ps i).acceptProb_nonneg x y]))
          (fun Ps ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (Finset.prod_le_one₀
            (fun i _ ↦ by cases v i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
              [exact sub_nonneg.mpr ((Ps i).acceptProb_le_one x y);
                exact (Ps i).acceptProb_nonneg x y])
            (fun i _ ↦ by cases v i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
              [linarith [(Ps i).acceptProb_nonneg x y];
                exact (Ps i).acceptProb_le_one x y]))) hq
    let p : ℝ := μ.acceptProb x y
    have hp0 : 0 ≤ p := μ.acceptProb_nonneg x y
    have hp1 : p ≤ 1 := μ.acceptProb_le_one x y
    let q : PMF Bool := PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then p else 1 - p))
      (by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]
          simp)
    have hq_true : (q true).toReal = p := by
      simp [q, ENNReal.toReal_ofReal hp0]
    have hν_eq_iid : ν.acceptProb x y =
        ((PMF.iid q (2 * r)).toOuterMeasure
          {v : Fin (2 * r) → Bool | r ≤ #(univ.filter fun i ↦ v i = true)}).toReal := by
      rw [hν_acc, PMF.toOuterMeasure_apply_toReal]
      simp only [Set.mem_ofPred_eq]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs with hv
      · rw [PMF.iid_apply, ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        cases v i <;> simp [q, p, ENNReal.toReal_ofReal hp0,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
      · rfl
    cases hf : f x y with
    | none => rw [PublicCoinQuantum.errorProb_none _ _ _ _ hf]; positivity
    | some b =>
      have herr := hsol x y
      cases b
      · rw [PublicCoinQuantum.errorProb_some_false _ _ _ _ hf] at herr ⊢
        rw [hν_eq_iid]
        calc ((PMF.iid q (2 * r)).toOuterMeasure
                {v | r ≤ #(univ.filter fun i ↦ v i = true)}).toReal
            ≤ (4 * (1 / 6 : ℝ) * (1 - 1 / 6)) ^ r :=
              PMF.iid_card_ge_le (hq_true.symm ▸ herr) (by norm_num) r
          _ = (5 / 9 : ℝ) ^ r := by norm_num
      · rw [PublicCoinQuantum.errorProb_some_true _ _ _ _ hf] at herr ⊢
        let q' : PMF Bool := PMF.ofFintype (fun c : Bool ↦ ENNReal.ofReal (if c then 1 - p else p))
          (by simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
              rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
              simp)
        have hq'_true : (q' true).toReal = 1 - p := by
          simp [q', ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
        have hcomp_sum : 1 - ν.acceptProb x y =
            ∑ v ∈ (univ.filter fun v : Fin (2 * r) → Bool ↦
                #(univ.filter fun i : Fin (2 * r) ↦ v i = true) < r),
              ∏ i : Fin (2 * r), if v i then p else 1 - p := by
          have htot : (∑ v : Fin (2 * r) → Bool,
              ∏ i : Fin (2 * r), if v i then p else 1 - p) = 1 := by
            rw [← Fintype.prod_sum (fun (_ : Fin (2 * r)) (c : Bool) ↦ if c then p else 1 - p)]
            simp
          have hcompl : 1 - ν.acceptProb x y =
              (∑ v : Fin (2 * r) → Bool, ∏ i : Fin (2 * r), if v i then p else 1 - p) -
                ∑ v ∈ (univ.filter fun v : Fin (2 * r) → Bool ↦
                    r ≤ #(univ.filter fun i : Fin (2 * r) ↦ v i = true)),
                  ∏ i : Fin (2 * r), if v i then p else 1 - p := by
            rw [htot, hν_acc]
          rw [hcompl, ← Finset.sum_sdiff (Finset.filter_subset
            (fun v : Fin (2 * r) → Bool ↦
              r ≤ #(univ.filter fun i : Fin (2 * r) ↦ v i = true)) univ)]
          have hsdiff : univ \ (univ.filter fun v : Fin (2 * r) → Bool ↦
              r ≤ #(univ.filter fun i : Fin (2 * r) ↦ v i = true)) =
              univ.filter fun v : Fin (2 * r) → Bool ↦
                #(univ.filter fun i : Fin (2 * r) ↦ v i = true) < r := by
            ext v; simp
          rw [hsdiff]; ring
        have hneg_bij : (∑ v ∈ (univ.filter fun v : Fin (2 * r) → Bool ↦
                #(univ.filter fun i : Fin (2 * r) ↦ v i = true) < r),
              ∏ i : Fin (2 * r), if v i then p else 1 - p) ≤
            ((PMF.iid q' (2 * r)).toOuterMeasure
              {v | r ≤ #(univ.filter fun i ↦ v i = true)}).toReal := by
          rw [PMF.toOuterMeasure_apply_toReal]
          simp only [Set.mem_ofPred_eq]
          let S := univ.filter fun v : Fin (2 * r) → Bool ↦
            #(univ.filter fun i : Fin (2 * r) ↦ v i = true) < r
          let T := univ.filter fun w : Fin (2 * r) → Bool ↦
            r ≤ #(univ.filter fun i : Fin (2 * r) ↦ w i = true)
          have himg_eq : (∑ v ∈ S, ∏ i : Fin (2 * r), if v i then p else 1 - p) =
              ∑ w ∈ S.image (fun v i ↦ !v i), ∏ i : Fin (2 * r), (q' (w i)).toReal := by
            rw [Finset.sum_image (by
              intro v₁ _ v₂ _ h
              ext i
              have := congrFun h i
              cases h1 : v₁ i <;> cases h2 : v₂ i <;> simp_all)]
            refine Finset.sum_congr rfl fun v _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
            cases hvi : v i
            · simp [hvi, q', ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
            · simp [hvi, q', ENNReal.toReal_ofReal hp0]
          have himg_sub : S.image (fun v i ↦ !v i) ⊆ T := by
            intro w hw
            rw [Finset.mem_image] at hw
            rcases hw with ⟨v, hv, rfl⟩
            have hvlt : #(univ.filter fun i : Fin (2 * r) ↦ v i = true) < r :=
              (Finset.mem_filter.mp hv).2
            have hcompl_card : #(univ.filter fun i : Fin (2 * r) ↦ !v i = true) +
                #(univ.filter fun i : Fin (2 * r) ↦ v i = true) = 2 * r := by
              have hflt : (univ.filter fun i : Fin (2 * r) ↦ !v i = true) =
                  (univ.filter fun i : Fin (2 * r) ↦ v i = true)ᶜ := by
                ext i; cases v i <;> simp
              rw [hflt, Finset.card_compl_add_card, Fintype.card_fin]
            have hcard_ge : r ≤ #(univ.filter fun i : Fin (2 * r) ↦ !v i = true) := by omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_ge⟩
          have hle_T : (∑ w ∈ S.image (fun v i ↦ !v i), ∏ i : Fin (2 * r), (q' (w i)).toReal) ≤
              ∑ w ∈ T, ∏ i : Fin (2 * r), (q' (w i)).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦
              Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
          have hT_eq : (∑ w ∈ T, ∏ i : Fin (2 * r), (q' (w i)).toReal) =
              ∑ w : Fin (2 * r) → Bool,
                if r ≤ #(univ.filter fun i ↦ w i = true) then ((PMF.iid q' (2 * r)) w).toReal
                else 0 := by
            dsimp [T]
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            split_ifs with hw
            · rw [PMF.iid_apply, ENNReal.toReal_prod]
            · rfl
          convert (himg_eq ▸ hle_T).trans_eq hT_eq
        calc 1 - ν.acceptProb x y
            ≤ ((PMF.iid q' (2 * r)).toOuterMeasure
                {v | r ≤ #(univ.filter fun i ↦ v i = true)}).toReal := by
              linarith
          _ ≤ (4 * (1 / 6 : ℝ) * (1 - 1 / 6)) ^ r :=
              PMF.iid_card_ge_le (hq'_true.symm ▸ herr) (by norm_num) r
          _ = (5 / 9 : ℝ) ^ r := by norm_num

end Papers.lipics_stacs_2024_39
