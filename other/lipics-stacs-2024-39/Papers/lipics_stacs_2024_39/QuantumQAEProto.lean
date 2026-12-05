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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.QuantumQAE
public import Papers.lipics_stacs_2024_39.QuantumStep

import CslibFrontier.Foundations.Quantum.Measurement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generic Unentangled Quantum Amplitude Estimation Protocol (`qaeProtocol`)

This module builds the generic unentangled quantum amplitude estimation protocol (`qaeProtocol`)
and proves its BHMT amplitude estimation error bound (`qaeProtocol_error_sqrt_le`), using helper
`ψInitA_re`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Quantum Finset Complex Real

/-! ### Phase-Estimation Lifting and Generic QAE Protocol -/

/-- Lift a single `QuantumStep` on `(wA, dB₀)` to act uniformly across Alice and Bob
`Fin K` phase-estimation registers. -/
@[expose] noncomputable def liftQaeStep {X Y : Type*} (K wA dB₀ : ℕ) :
    QuantumStep X Y wA dB₀ → QuantumStep X Y (K * wA) (K * dB₀)
  | .alice U => .alice fun x ↦
      let e : Fin K × (Fin wA × Bool) ≃ Fin (K * wA) × Bool :=
        (Equiv.prodAssoc (Fin K) (Fin wA) Bool).symm.trans
          (finProdFinEquiv.prodCongr (Equiv.refl Bool))
      conjUnitary e (controlledFiberUnitary fun _ : Fin K ↦ U x)
  | .bob V => .bob fun y ↦
      let e : Fin K × (Bool × Fin dB₀) ≃ Bool × Fin (K * dB₀) :=
        { toFun := fun (yB, c, b₀) ↦ (c, finProdFinEquiv (yB, b₀))
          invFun := fun (c, b) ↦ let q := finProdFinEquiv.symm b; (q.1, c, q.2)
          left_inv := fun (yB, c, b₀) ↦ by simp
          right_inv := fun (c, b) ↦ Prod.ext rfl (finProdFinEquiv.apply_symm_apply b) }
      conjUnitary e (controlledFiberUnitary fun _ : Fin K ↦ V y)

/-- Embed a single `(Fin wA × Bool × Fin dB₀)` state into slice `(k, yB)` of QAE workspace. -/
@[expose] noncomputable def embedQaeSlice {K wA dB₀ : ℕ} (k yB : Fin K)
    (φ : EuclideanSpace ℂ (Fin wA × Bool × Fin dB₀)) :
    EuclideanSpace ℂ (Fin (K * wA) × Bool × Fin (K * dB₀)) :=
  WithLp.toLp 2 fun (a, ch, b) ↦
    let pA := finProdFinEquiv.symm a
    let pB := finProdFinEquiv.symm b
    if pA.1 = k ∧ pB.1 = yB then φ.ofLp (pA.2, ch, pB.2) else 0

theorem embedQaeSlice_add {K wA dB₀ : ℕ} (k yB : Fin K)
    (φ₁ φ₂ : EuclideanSpace ℂ (Fin wA × Bool × Fin dB₀)) :
    embedQaeSlice k yB (φ₁ + φ₂) = embedQaeSlice k yB φ₁ + embedQaeSlice k yB φ₂ := by
  ext ⟨a, ch, b⟩; dsimp [embedQaeSlice]; split_ifs <;> simp

theorem embedQaeSlice_smul {K wA dB₀ : ℕ} (k yB : Fin K) (c : ℂ)
    (φ : EuclideanSpace ℂ (Fin wA × Bool × Fin dB₀)) :
    embedQaeSlice k yB (c • φ) = c • embedQaeSlice k yB φ := by
  ext ⟨a, ch, b⟩; dsimp [embedQaeSlice]; split_ifs <;> simp

theorem stepEquiv_liftQaeStep {X Y : Type*} (K wA dB₀ : ℕ) (x : X) (y : Y)
    (k yB : Fin K) (s : QuantumStep X Y wA dB₀)
    (φ : EuclideanSpace ℂ (Fin wA × Bool × Fin dB₀)) :
    stepEquiv x y (liftQaeStep K wA dB₀ s) (embedQaeSlice k yB φ) =
      embedQaeSlice k yB (stepEquiv x y s φ) := by
  cases s with
  | alice U =>
    ext ⟨a, ch, b⟩
    dsimp only [liftQaeStep]
    rw [stepEquiv_alice, stepEquiv_alice, liftAliceChannelEquiv_apply, liftAliceChannel_apply]
    let pA := finProdFinEquiv.symm a; let pB := finProdFinEquiv.symm b
    rw [conjUnitary_apply, controlledFiberUnitary_apply]
    have heq_in : (WithLp.toLp 2 fun q : Fin wA × Bool ↦
        (equivUnitary ((Equiv.prodAssoc (Fin K) (Fin wA) Bool).symm.trans
          (finProdFinEquiv.prodCongr (Equiv.refl Bool))).symm
          (WithLp.toLp 2 fun q' : Fin (K * wA) × Bool ↦
            (embedQaeSlice k yB φ).ofLp (q'.1, q'.2, b))).ofLp (pA.1, q)) =
        if pA.1 = k ∧ pB.1 = yB then
          WithLp.toLp 2 (fun q : Fin wA × Bool ↦ φ.ofLp (q.1, q.2, pB.2)) else 0 := by
      ext q; rw [equivUnitary_apply]; dsimp only [embedQaeSlice, pA, pB]
      simp only [Equiv.symm_symm, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.prodAssoc_symm_apply, Prod.map_apply, Equiv.symm_apply_apply]
      split_ifs <;> simp
    have hsymm1 : ((Equiv.prodAssoc (Fin K) (Fin wA) Bool).symm.trans
        (finProdFinEquiv.prodCongr (Equiv.refl Bool))).symm (a, ch) = (pA.1, (pA.2, ch)) := rfl
    rw [hsymm1] at *
    change ((U x) _).ofLp (pA.2, ch) =
      (embedQaeSlice k yB (liftAliceChannelEquiv (U x) φ)).ofLp (a, ch, b)
    rw [heq_in]
    dsimp only [embedQaeSlice]
    rw [liftAliceChannelEquiv_apply, liftAliceChannel_apply]
    split_ifs <;> simp [pA, pB]
  | bob V =>
    ext ⟨a, ch, b⟩
    dsimp only [liftQaeStep]
    rw [stepEquiv_bob, stepEquiv_bob, liftBobChannelEquiv_apply, liftBobChannel_apply]
    let pA := finProdFinEquiv.symm a; let pB := finProdFinEquiv.symm b
    rw [conjUnitary_apply, controlledFiberUnitary_apply]
    let eB : Fin K × (Bool × Fin dB₀) ≃ Bool × Fin (K * dB₀) :=
      { toFun := fun (yB', c, b₀) ↦ (c, finProdFinEquiv (yB', b₀))
        invFun := fun (c, b') ↦ let q := finProdFinEquiv.symm b'; (q.1, c, q.2)
        left_inv := fun (yB', c, b₀) ↦ by simp
        right_inv := fun (c, b') ↦ Prod.ext rfl (finProdFinEquiv.apply_symm_apply b') }
    have heq_in : (WithLp.toLp 2 fun q : Bool × Fin dB₀ ↦
        (equivUnitary eB.symm (WithLp.toLp 2 fun q' : Bool × Fin (K * dB₀) ↦
            (embedQaeSlice k yB φ).ofLp (a, q'.1, q'.2))).ofLp (pB.1, q)) =
        if pA.1 = k ∧ pB.1 = yB then
          WithLp.toLp 2 (fun q : Bool × Fin dB₀ ↦ φ.ofLp (pA.2, q.1, q.2)) else 0 := by
      ext q; rw [equivUnitary_apply]; dsimp [eB, embedQaeSlice, pA, pB]
      simp only [Equiv.symm_apply_apply]; split_ifs <;> simp
    change ((V y) (WithLp.toLp 2 fun q : Bool × Fin dB₀ ↦
      (equivUnitary eB.symm (WithLp.toLp 2 fun q' : Bool × Fin (K * dB₀) ↦
          (embedQaeSlice k yB φ).ofLp (a, q'.1, q'.2))).ofLp (pB.1, q))).ofLp (ch, pB.2) =
      (embedQaeSlice k yB (liftBobChannelEquiv (V y) φ)).ofLp (a, ch, b)
    rw [heq_in]
    dsimp only [embedQaeSlice]
    rw [liftBobChannelEquiv_apply, liftBobChannel_apply]
    split_ifs <;> simp [pA, pB]

theorem stepsUnitary_liftQaeStep {X Y : Type*} (K wA dB₀ : ℕ) (x : X) (y : Y)
    (k yB : Fin K) (l : List (QuantumStep X Y wA dB₀))
    (φ : EuclideanSpace ℂ (Fin wA × Bool × Fin dB₀)) :
    stepsUnitary x y (l.map (liftQaeStep K wA dB₀)) (embedQaeSlice k yB φ) =
      embedQaeSlice k yB (stepsUnitary x y l φ) := by
  induction l generalizing φ with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, stepsUnitary_cons, LinearIsometryEquiv.trans_apply]
    have heq : (stepEquiv x y (liftQaeStep K wA dB₀ s)) (embedQaeSlice k yB φ) =
        embedQaeSlice k yB (stepEquiv x y s φ) := stepEquiv_liftQaeStep K wA dB₀ x y k yB s φ
    change (stepsUnitary x y (rest.map (liftQaeStep K wA dB₀)))
      ((stepEquiv x y (liftQaeStep K wA dB₀ s)) (embedQaeSlice k yB φ)) =
      embedQaeSlice k yB ((stepsUnitary x y rest) (stepEquiv x y s φ))
    rw [heq, ih (stepEquiv x y s φ)]

/-- Uniform superposition vector `|+⟩_M` on `Fin M` (`0 < M`). -/
@[expose] noncomputable def uniformFinVec (M : ℕ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun _ : Fin M ↦ ((Real.sqrt M : ℝ)⁻¹ : ℂ)

theorem norm_uniformFinVec {M : ℕ} (hM : 0 < M) : ‖uniformFinVec M‖ = 1 := by
  have hsq : ‖uniformFinVec M‖ ^ 2 = 1 := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    simp only [EuclideanSpace.norm_sq_eq, uniformFinVec, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hM_pos.le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hM_pos.ne']
  nlinarith [norm_nonneg (uniformFinVec M)]

/-- Flip bit `t` of index `y : Fin (2 ^ m)`. -/
@[expose] def flipBitFin {m : ℕ} (t : Fin m) (y : Fin (2 ^ m)) : Fin (2 ^ m) :=
  ⟨y.val ^^^ 2 ^ t.val, Nat.xor_lt_two_pow y.isLt (Nat.pow_lt_pow_right one_lt_two t.isLt)⟩

theorem flipBitFin_involutive {m : ℕ} (t : Fin m) :
    Function.Involutive (flipBitFin t) := fun y ↦ by
  ext; simp [flipBitFin, Nat.xor_assoc, Nat.xor_self]

theorem testBit_flipBitFin {m : ℕ} (t : Fin m) (y : Fin (2 ^ m)) (s : ℕ) :
    (flipBitFin t y).val.testBit s = if s = t.val then !y.val.testBit s else y.val.testBit s := by
  dsimp [flipBitFin]; rw [Nat.testBit_xor, Nat.testBit_two_pow]
  split_ifs with h <;> simp [eq_comm, h]

/-- Full QAE coordinate bijection on Alice's workspace. -/
@[expose] def qaeAliceEquiv (K M dA₀ : ℕ) :
    Fin K × Bool × Fin M × Fin dA₀ ≃ Fin (K * (2 * (M * dA₀))) :=
  ((Equiv.refl (Fin K)).prodCongr (aliceBaseEquiv M dA₀)).trans finProdFinEquiv

/-- Full QAE coordinate bijection on Bob's workspace. -/
@[expose] def qaeBobEquiv (K dB₀ : ℕ) : Fin K × Fin dB₀ ≃ Fin (K * dB₀) :=
  finProdFinEquiv

/-- Embed `φ : EuclideanSpace ℂ (Fin M)` at QAE register
`(k, ctrl, a₀ = 0, ch = false, yB, b₀ = 0)`. -/
@[expose] noncomputable def embedQaeM (K M dA₀ dB₀ : ℕ) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (k yB : Fin K) (ctrl : Bool) (φ : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin (K * (2 * (M * dA₀))) × Bool × Fin (K * dB₀)) :=
  embedQaeSlice k yB (WithLp.toLp 2 fun (a₀, ch, b₀) ↦
    let q := (aliceBaseEquiv M dA₀).symm a₀
    if q.1 = ctrl ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ b₀ = ⟨0, hdB₀⟩ then φ.ofLp q.2.1 else 0)

private theorem embedQaeM_eq_sum (K M dA₀ dB₀ : ℕ) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (k yB : Fin K) (ctrl : Bool) (φ : EuclideanSpace ℂ (Fin M)) :
    embedQaeM K M dA₀ dB₀ hdA₀ hdB₀ k yB ctrl φ =
      ∑ j : Fin M, φ.ofLp j •
        embedQaeSlice k yB (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0,
          hdB₀⟩)) := by
  ext ⟨a, ch, b⟩; dsimp [embedQaeM]; rw [ofLp_sum]; simp_rw [PiLp.smul_apply, smul_eq_mul]
  dsimp only [embedQaeSlice]
  let pA := finProdFinEquiv.symm a; let pB := finProdFinEquiv.symm b
  have hpA : finProdFinEquiv.symm a = pA := rfl
  have hpB : finProdFinEquiv.symm b = pB := rfl
  simp_rw [hpA, hpB]
  by_cases hk : pA.1 = k ∧ pB.1 = yB
  · simp only [hk, and_self, ↓reduceIte, ketBasis_apply, Prod.mk.injEq]
    set q := (aliceBaseEquiv M dA₀).symm pA.2
    have hq_iff : ∀ j : Fin M,
        pA.2 = aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩) ↔ q = (ctrl, j, ⟨0, hdA₀⟩) :=
      fun j ↦ (Equiv.symm_apply_eq (aliceBaseEquiv M dA₀)).symm
    simp only [hq_iff]; rw [Finset.sum_eq_single q.2.1]
    · by_cases hrest : q.1 = ctrl ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩
      · have hae : q = (ctrl, q.2.1, ⟨0, hdA₀⟩) := Prod.ext hrest.1 (Prod.ext rfl hrest.2.1)
        have hL : q = (ctrl, q.2.1, ⟨0, hdA₀⟩) ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩ :=
          ⟨hae, hrest.2.2.1, hrest.2.2.2⟩
        simp only [eq_true hL, eq_true hrest, ↓reduceIte, mul_one]
      · have hnae : ¬(q = (ctrl, q.2.1, ⟨0, hdA₀⟩) ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩) := by
          rintro ⟨hae, hch, hb0⟩
          exact hrest ⟨congrArg Prod.fst hae, congrArg (fun z ↦ z.2.2) hae, hch, hb0⟩
        simp only [hrest, hnae, ↓reduceIte, mul_zero]
    · intro j _ hj
      have hne : q ≠ (ctrl, j, ⟨0, hdA₀⟩) := fun hae ↦ hj (congrArg (fun z ↦ z.2.1) hae).symm
      simp only [hne, false_and, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ q.2.1) h
  · simp only [hk, ↓reduceIte, mul_zero, Finset.sum_const_zero]

/-- Conditional Alice control-bit flip for QAE register `s < k`. -/
@[expose] noncomputable def qaeFlipCtrlIf (mK M dA₀ : ℕ) (s : Fin (2 ^ mK)) :
    EuclideanSpace ℂ (Fin (2 ^ mK * (2 * (M * dA₀))) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (2 ^ mK * (2 * (M * dA₀))) × Bool) :=
  let eA := qaeAliceEquiv (2 ^ mK) M dA₀
  let eMid : (Fin (2 ^ mK) × Bool × Fin M × Fin dA₀) × Bool ≃
      (Fin (2 ^ mK) × Bool × Fin M × Fin dA₀) × Bool :=
    { toFun := fun (p, ch) ↦ ((p.1, if s.val < p.1.val then !p.2.1 else p.2.1, p.2.2), ch)
      invFun := fun (p, ch) ↦ ((p.1, if s.val < p.1.val then !p.2.1 else p.2.1, p.2.2), ch)
      left_inv := fun (p, ch) ↦ by by_cases h : s.val < p.1.val <;> simp [h]
      right_inv := fun (p, ch) ↦ by by_cases h : s.val < p.1.val <;> simp [h] }
  permUnitary (((eA.symm.prodCongr (Equiv.refl Bool)).trans eMid).trans
    (eA.prodCongr (Equiv.refl Bool)))

/-- Grover reflection diffuser on Alice's QAE register controlled on `s < k`. -/
@[expose] noncomputable def qaeDiffuserStep (mK M dA₀ : ℕ) (hM : 0 < M) (s : Fin (2 ^ mK)) :
    EuclideanSpace ℂ (Fin (2 ^ mK * (2 * (M * dA₀))) × Bool) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (2 ^ mK * (2 * (M * dA₀))) × Bool) :=
  let eA := qaeAliceEquiv (2 ^ mK) M dA₀
  let ePerm : ((Fin (2 ^ mK) × Bool × Fin dA₀ × Bool) × Fin M) ≃
      Fin (2 ^ mK * (2 * (M * dA₀))) × Bool :=
    { toFun := fun ((k, c, a₀, ch), j) ↦ (eA (k, c, j, a₀), ch)
      invFun := fun (a, ch) ↦ let p := eA.symm a; ((p.1, p.2.1, p.2.2.2, ch), p.2.2.1)
      left_inv := fun ((k, c, a₀, ch), j) ↦ by simp
      right_inv := fun (a, ch) ↦ by simp }
  let diffuserU := reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM)
  let reflK := conjUnitary ePerm (controlledFiberUnitary fun q ↦
    if s.val < q.1.val then diffuserU else LinearIsometryEquiv.refl _ _)
  (qaeFlipCtrlIf mK M dA₀ s).trans reflK

/-- Communication step list for one controlled Grover iterate in `qaeProtocol`. -/
@[expose] noncomputable def qaeGroverRoundSteps {X Y : Type*} (mK M dA₀ dB₀ : ℕ) (hM : 0 < M)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀)) (s : Fin (2 ^ mK)) :
    List (QuantumStep X Y (2 ^ mK * (2 * (M * dA₀))) (2 ^ mK * dB₀)) :=
  [.alice (fun _ ↦ qaeFlipCtrlIf mK M dA₀ s)] ++
    oracleSteps.map (liftQaeStep (2 ^ mK) (2 * (M * dA₀)) dB₀) ++
    [.alice (fun _ ↦ qaeDiffuserStep mK M dA₀ hM s)]

/-- Inverse QFT `QuantumStep` on Alice's QAE phase register. -/
@[expose] noncomputable def qaeQftStep {X Y : Type*} (mK M dA₀ dB₀ : ℕ) :
    QuantumStep X Y (2 ^ mK * (2 * (M * dA₀))) (2 ^ mK * dB₀) :=
  let K := 2 ^ mK
  let hK : 0 < K := Nat.pow_pos (by omega)
  let eA := qaeAliceEquiv K M dA₀
  let ePerm : (Fin K × (Bool × Fin M × Fin dA₀ × Bool)) ≃
      Fin (K * (2 * (M * dA₀))) × Bool :=
    { toFun := fun (k, c, j, a₀, ch) ↦ (eA (k, c, j, a₀), ch)
      invFun := fun (a, ch) ↦ let p := eA.symm a; (p.1, p.2.1, p.2.2.1, p.2.2.2, ch)
      left_inv := fun (k, c, j, a₀, ch) ↦ by simp
      right_inv := fun (a, ch) ↦ by simp }
  .alice fun _ ↦
    conjUnitary ePerm ((equivUnitary (Equiv.prodComm _ _)).trans
      ((controlledFiberUnitary fun _ ↦ invQftUnitary K hK).trans
        (equivUnitary (Equiv.prodComm _ _))))

/-- Alice's involutive channel permutation transferring bit `t` of the phase index. -/
@[expose] def qaeXferAliceEquiv (mK M dA₀ : ℕ) (t : Fin mK) :
    Fin (2 ^ mK * (2 * (M * dA₀))) × Bool ≃ Fin (2 ^ mK * (2 * (M * dA₀))) × Bool :=
  let eA := qaeAliceEquiv (2 ^ mK) M dA₀
  { toFun := fun (a, ch) ↦ (a, if (eA.symm a).1.val.testBit t.val then !ch else ch)
    invFun := fun (a, ch) ↦ (a, if (eA.symm a).1.val.testBit t.val then !ch else ch)
    left_inv := fun (a, ch) ↦ by dsimp only; split_ifs <;> simp
    right_inv := fun (a, ch) ↦ by dsimp only; split_ifs <;> simp }

/-- Bob's involutive channel update receiving bit `t` of the phase index from Alice. -/
@[expose] def qaeXferBobFun (mK dB₀ : ℕ) (t : Fin mK) :
    Bool × Fin (2 ^ mK * dB₀) → Bool × Fin (2 ^ mK * dB₀) := fun (ch, b) ↦
  let eB := qaeBobEquiv (2 ^ mK) dB₀
  let (yB, b₀) := eB.symm b
  (yB.val.testBit t.val, eB (if ch = yB.val.testBit t.val then yB else flipBitFin t yB, b₀))

theorem qaeXferBobFun_involutive (mK dB₀ : ℕ) (t : Fin mK) :
    Function.Involutive (qaeXferBobFun mK dB₀ t) := fun (ch, b) ↦ by
  dsimp only [qaeXferBobFun]; simp only [Equiv.symm_apply_apply]
  by_cases h : ch = ((qaeBobEquiv (2 ^ mK) dB₀).symm b).1.val.testBit t.val
  · simp [h]
  · simp only [h, ↓reduceIte, testBit_flipBitFin]
    cases hch : ch <;> cases htb : ((qaeBobEquiv (2 ^ mK) dB₀).symm b).1.val.testBit t.val
    all_goals first
      | exact absurd (hch.trans htb.symm) h
      | (simp only [Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true,
          ↓reduceIte, Prod.mk.injEq, true_and];
         rw [flipBitFin_involutive]; exact Equiv.apply_symm_apply _ _)

/-- Equivalence packaging Bob's involutive phase-bit transfer map `qaeXferBobFun`. -/
@[expose] def qaeXferBobEquiv (mK dB₀ : ℕ) (t : Fin mK) :
    Bool × Fin (2 ^ mK * dB₀) ≃ Bool × Fin (2 ^ mK * dB₀) where
  toFun := qaeXferBobFun mK dB₀ t
  invFun := qaeXferBobFun mK dB₀ t
  left_inv := qaeXferBobFun_involutive mK dB₀ t
  right_inv := qaeXferBobFun_involutive mK dB₀ t

/-- Two-step Alice-to-Bob transfer of bit `t` of the QAE phase register. -/
@[expose] noncomputable def qaeXferStep {X Y : Type*} (mK M dA₀ dB₀ : ℕ) (t : Fin mK) :
    List (QuantumStep X Y (2 ^ mK * (2 * (M * dA₀))) (2 ^ mK * dB₀)) :=
  [ .alice fun _ ↦ permUnitary (qaeXferAliceEquiv mK M dA₀ t),
    .bob fun _ ↦ permUnitary (qaeXferBobEquiv mK dB₀ t) ]

/-- Initial uniform superposition over `Fin K × Fin M` on Alice's QAE registers. -/
@[expose] noncomputable def ψInitA (K M dA₀ : ℕ) (hdA₀ : 0 < dA₀) :
    EuclideanSpace ℂ (Fin K × Bool × Fin M × Fin dA₀) :=
  WithLp.toLp 2 fun p ↦
    if p.2.1 = false ∧ p.2.2.2 = ⟨0, hdA₀⟩ then ((Real.sqrt (K * M) : ℝ)⁻¹ : ℂ) else 0

theorem norm_ψInitA {K M dA₀ : ℕ} (hK : 0 < K) (hM : 0 < M) (hdA₀ : 0 < dA₀) :
    ‖ψInitA K M dA₀ hdA₀‖ = 1 := by
  have hKM_pos : (0 : ℝ) < K * M := mul_pos (Nat.cast_pos.mpr hK) (Nat.cast_pos.mpr hM)
  have hsq : ‖ψInitA K M dA₀ hdA₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : ∀ (k : Fin K) (j : Fin M) (a₀ : Fin dA₀),
        ‖(ψInitA K M dA₀ hdA₀).ofLp (k, true, j, a₀)‖ ^ 2 = 0 := fun _ _ _ ↦ by simp [ψInitA]
    have hcard : ∀ (k : Fin K) (j : Fin M),
        ∑ a₀ : Fin dA₀, ‖(ψInitA K M dA₀ hdA₀).ofLp (k, false, j, a₀)‖ ^ 2 =
          ((K * M : ℝ))⁻¹ := fun k j ↦ by
      rw [Finset.sum_eq_single ⟨0, hdA₀⟩]
      · simp only [ψInitA, ↓reduceIte, and_self, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hKM_pos.le]
      · intro a₀ _ ha₀; simp [ψInitA, ha₀]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [hfalse, Finset.sum_const_zero, zero_add, hcard, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKM_pos.ne']
  nlinarith [norm_nonneg (ψInitA K M dA₀ hdA₀)]

theorem ψInitA_im {K M dA₀ : ℕ} (hK : 0 < K) (hM : 0 < M) (hdA₀ : 0 < dA₀) :
    ((ψInitA K M dA₀ hdA₀).ofLp (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩)).im = 0 :=
  by dsimp [ψInitA]; simp

theorem ψInitA_re {K M dA₀ : ℕ} (hK : 0 < K) (hM : 0 < M) (hdA₀ : 0 < dA₀) :
    0 ≤ ((ψInitA K M dA₀ hdA₀).ofLp (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩)).re := by
  simp only [ψInitA, ↓reduceIte, and_self, ← Complex.ofReal_inv, Complex.ofReal_re]; positivity

/-- **Generic Quantum Amplitude Estimation protocol (`K = 2^mK`, `1 ≤ mK`)**: compiles any
reversible phase-flip oracle `oracleSteps` (with zero-ancilla `hdA₀, hdB₀`) into an unentangled
`QuantumProtocol` estimating `p(x, y) = #{j : Fin M | R x y j} / M`. -/
@[expose] noncomputable def qaeProtocol {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (_hmK : 1 ≤ mK) (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (S : Finset (Fin (2 ^ mK))) : QuantumProtocol X Y :=
  let K := 2 ^ mK; have hK : 0 < K := Nat.pow_pos (by omega)
  let eA := qaeAliceEquiv K M dA₀; let eB := qaeBobEquiv K dB₀
  { dA := K * (2 * (M * dA₀)), dB := K * dB₀
    init := ketBasis (eA (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩), eB (⟨0, hK⟩, ⟨0, hdB₀⟩))
    norm_init := norm_ketBasis _
    initA := fun _ ↦
      conjUnitary eA (prepRealUnitary (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩)
        (ψInitA K M dA₀ hdA₀) (norm_ψInitA hK hM hdA₀)
        (ψInitA_im hK hM hdA₀) (ψInitA_re hK hM hdA₀))
    initB := fun _ ↦ LinearIsometryEquiv.refl _ _
    steps := ((List.finRange K).flatMap (qaeGroverRoundSteps mK M dA₀ dB₀ hM oracleSteps)) ++
      [qaeQftStep mK M dA₀ dB₀] ++ ((List.finRange mK).flatMap (qaeXferStep mK M dA₀ dB₀))
    finalB := fun _ ↦ LinearIsometryEquiv.refl _ _
    accept := fun _ ↦ univ.filter fun (_, b) ↦ (eB.symm b).1 ∈ S }

theorem qaeProtocol_isUnentangled {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hmK : 1 ≤ mK) (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (S : Finset (Fin (2 ^ mK))) :
    (qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps S).IsUnentangled := by
  have hK : 0 < 2 ^ mK := Nat.pow_pos (by omega)
  let a₀ : Fin (2 ^ mK * (2 * (M * dA₀))) :=
    qaeAliceEquiv (2 ^ mK) M dA₀ (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩)
  let b₀ : Fin (2 ^ mK * dB₀) := qaeBobEquiv (2 ^ mK) dB₀ (⟨0, hK⟩, ⟨0, hdB₀⟩)
  rw [QuantumProtocol.isUnentangled_def]; dsimp only [qaeProtocol]
  refine ⟨ketBasis a₀, ketBasis b₀, norm_ketBasis a₀, norm_ketBasis b₀, fun a b ↦ ?_⟩
  rw [ketBasis_apply, ketBasis_apply, ketBasis_apply]
  change (if (a, b) = (a₀, b₀) then (1 : ℂ) else 0) =
    (if a = a₀ then 1 else 0) * if b = b₀ then 1 else 0
  by_cases ha : a = a₀ <;> by_cases hb : b = b₀ <;> simp [ha, hb]

theorem qaeProtocol_cost {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hmK : 1 ≤ mK) (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (S : Finset (Fin (2 ^ mK))) :
    (qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps S).cost =
      2 ^ mK * (oracleSteps.length + 2) + 1 + 2 * mK := by
  rw [QuantumProtocol.cost_def]; dsimp [qaeProtocol]
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h1 : ((List.finRange (2 ^ mK)).flatMap
      (qaeGroverRoundSteps mK M dA₀ dB₀ hM oracleSteps)).length =
      2 ^ mK * (oracleSteps.length + 2) := by
    rw [List.length_flatMap]
    have hm : (List.finRange (2 ^ mK)).map
        (fun s ↦ (qaeGroverRoundSteps mK M dA₀ dB₀ hM oracleSteps s).length) =
        List.replicate (2 ^ mK) (oracleSteps.length + 2) :=
      List.ext_getElem (by simp) fun i _ _ ↦ by
        simp [qaeGroverRoundSteps, List.length_append, List.length_map]
    rw [hm, List.sum_replicate, smul_eq_mul]
  have h2 : ((List.finRange mK).flatMap (qaeXferStep (X := X) (Y := Y) mK M dA₀ dB₀)).length =
      2 * mK := by
    rw [List.length_flatMap]
    have hm : (List.finRange mK).map
        (fun t ↦ (qaeXferStep (X := X) (Y := Y) mK M dA₀ dB₀ t).length) = List.replicate mK 2 :=
      List.ext_getElem (by simp) fun i _ _ ↦ by simp [qaeXferStep]
    rw [hm, List.sum_replicate, smul_eq_mul, mul_comm]
  rw [h1, h2]

/-! ### Exact Final State Evolution and BHMT Error Bound -/

/-- Phase-flip oracle unitary on `Fin M` negating indices `j` where `P j = true`. -/
@[expose] noncomputable def oracleM {M : ℕ} (P : Fin M → Bool) :
    EuclideanSpace ℂ (Fin M) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M) :=
  phaseUnitary (fun j ↦ if P j then (-1 : ℂ) else 1) (fun j ↦ by split_ifs <;> simp)

private theorem qaeInitState_eq {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hmK : 1 ≤ mK) (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (S : Finset (Fin (2 ^ mK))) (x : X) (y : Y) :
    let P := qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps S
    liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x) P.initState) =
      ∑ k : Fin (2 ^ mK), ((Real.sqrt (2 ^ mK : ℕ) : ℝ)⁻¹ : ℂ) •
        embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k 0 false (uniformFinVec M) := by
  let K : ℕ := 2 ^ mK
  have hK : 0 < K := Nat.pow_pos (by omega)
  let eA := qaeAliceEquiv K M dA₀
  let eB := qaeBobEquiv K dB₀
  have hKM_eq : ((Real.sqrt (K * M : ℕ) : ℝ)⁻¹ : ℂ) =
      ((Real.sqrt K : ℝ)⁻¹ : ℂ) * ((Real.sqrt M : ℝ)⁻¹ : ℂ) := by
    have hs : Real.sqrt ((K : ℝ) * M) = Real.sqrt K * Real.sqrt M :=
      Real.sqrt_mul (Nat.cast_nonneg K) M
    push_cast [Nat.cast_mul, hs]; rw [mul_inv]
  intro P
  rw [QuantumProtocol.initState_def]; dsimp only [P, qaeProtocol]
  ext ⟨a, ch, b⟩
  change (conjUnitary eA (prepRealUnitary (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩)
        (ψInitA K M dA₀ hdA₀) (norm_ψInitA hK hM hdA₀) (ψInitA_im hK hM hdA₀)
        (ψInitA_re hK hM hdA₀))
      (WithLp.toLp 2 fun a' : Fin (K * (2 * (M * dA₀))) ↦
        if ch then (0 : ℂ) else (ketBasis (eA (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩),
          eB (⟨0, hK⟩, ⟨0, hdB₀⟩))).ofLp (a', b))).ofLp a =
    (∑ k : Fin K, ((Real.sqrt K : ℝ)⁻¹ : ℂ) •
      embedQaeM K M dA₀ dB₀ hdA₀ hdB₀ k 0 false (uniformFinVec M)).ofLp (a, ch, b)
  by_cases hcb : ch = false ∧ b = eB (⟨0, hK⟩, ⟨0, hdB₀⟩)
  · have hslice : (WithLp.toLp 2 fun a' : Fin (K * (2 * (M * dA₀))) ↦
        if ch then (0 : ℂ) else (ketBasis (eA (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩),
          eB (⟨0, hK⟩, ⟨0, hdB₀⟩))).ofLp (a', b)) =
        ketBasis (eA (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩)) := by
      ext a'; simp [ketBasis_apply, hcb.1, hcb.2]
    have hket_eq : equivUnitary eA (ketBasis (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩)) =
        ketBasis (eA (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩)) := by
      ext a'; simp [equivUnitary_apply, ketBasis_apply, Equiv.symm_apply_eq]
    have heq_u : ∀ ψ (x' : Fin (K * (2 * (M * dA₀)))),
        (equivUnitary eA ψ).ofLp x' = ψ.ofLp (eA.symm x') := fun _ _ ↦ rfl
    rw [hslice, ← hket_eq, conjUnitary_equivUnitary, prepRealUnitary_apply, heq_u, ofLp_sum]
    simp only [PiLp.toLp_apply, ψInitA, PiLp.smul_apply, smul_eq_mul, embedQaeM, embedQaeSlice]
    set pA := finProdFinEquiv.symm a
    have hb_eq : (finProdFinEquiv.symm b).1 = 0 ∧ (finProdFinEquiv.symm b).2 = ⟨0, hdB₀⟩ := by
      have : b = finProdFinEquiv (⟨0, hK⟩, ⟨0, hdB₀⟩) := hcb.2
      rw [this, finProdFinEquiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
    have hq_eq : (eA.symm a).2 = (aliceBaseEquiv M dA₀).symm pA.2 := rfl
    rw [Finset.sum_eq_single pA.1]
    · simp only [hq_eq, hcb.1, hb_eq.1, hb_eq.2, and_self, and_true, uniformFinVec, PiLp.toLp_apply]
      by_cases h : ((aliceBaseEquiv M dA₀).symm pA.2).1 = false ∧
          ((aliceBaseEquiv M dA₀).symm pA.2).2.2 = ⟨0, hdA₀⟩
      · simp only [eq_true h, ↓reduceIte]; simpa [Nat.cast_mul] using hKM_eq
      · simp only [eq_false h, ↓reduceIte, mul_zero]
    · intro k _ hk; simp only [Ne.symm hk, false_and, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ pA.1) h
  · have hslice0 : (WithLp.toLp 2 fun a' : Fin (K * (2 * (M * dA₀))) ↦
        if ch then (0 : ℂ) else (ketBasis (eA (⟨0, hK⟩, false, ⟨0, hM⟩, ⟨0, hdA₀⟩),
          eB (⟨0, hK⟩, ⟨0, hdB₀⟩))).ofLp (a', b)) = 0 := by
      ext a'; simp only [PiLp.zero_apply, ketBasis_apply, Prod.mk.injEq]
      cases hch : ch
      · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs with h1
        · exact absurd ⟨hch, h1.2⟩ hcb
        · rfl
      · rfl
    rw [hslice0, map_zero, PiLp.zero_apply, ofLp_sum]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul, embedQaeM, embedQaeSlice]
    by_cases h1 : (finProdFinEquiv.symm a).1 = k ∧ (finProdFinEquiv.symm b).1 = 0
    · by_cases h2 : ((aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm a).2).1 = false ∧
          ((aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm a).2).2.2 = ⟨0, hdA₀⟩ ∧
          ch = false ∧ (finProdFinEquiv.symm b).2 = ⟨0, hdB₀⟩
      · have : ch = false ∧ b = eB (⟨0, hK⟩, ⟨0, hdB₀⟩) := by
          refine ⟨h2.2.2.1, ?_⟩; rw [← finProdFinEquiv.apply_symm_apply b]
          exact congrArg finProdFinEquiv (Prod.ext h1.2 h2.2.2.2)
        exact absurd this hcb
      · simp only [eq_false h2, ↓reduceIte, ite_self, mul_zero]
    · simp only [eq_false h1, ↓reduceIte, mul_zero]

private theorem step_qaeFlipCtrlIf_embedQaeM {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀) (x : X) (y : Y)
    (s k yB : Fin (2 ^ mK)) (ctrl : Bool) (φ : EuclideanSpace ℂ (Fin M)) :
    stepEquiv x y (.alice fun _ ↦ qaeFlipCtrlIf mK M dA₀ s)
        (embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB ctrl φ) =
      embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB (if s.val < k.val then !ctrl else ctrl) φ := by
  ext ⟨a, ch, b⟩
  rw [stepEquiv_alice, liftAliceChannelEquiv_apply, liftAliceChannel_apply]
  dsimp only [qaeFlipCtrlIf]
  rw [permUnitary_apply]
  dsimp [embedQaeM, embedQaeSlice]
  set pA := finProdFinEquiv.symm a
  set pB := finProdFinEquiv.symm b
  set q := (aliceBaseEquiv M dA₀).symm pA.2
  have h1 : finProdFinEquiv.symm (qaeAliceEquiv (2 ^ mK) M dA₀
      (pA.1, if s.val < pA.1.val then !q.1 else q.1, q.2.1, q.2.2)) =
      (pA.1, aliceBaseEquiv M dA₀ (if s.val < pA.1.val then !q.1 else q.1, q.2.1, q.2.2)) := by
    change finProdFinEquiv.symm (finProdFinEquiv (pA.1, _)) = _
    exact finProdFinEquiv.symm_apply_apply _
  change (if (finProdFinEquiv.symm ((qaeAliceEquiv (2 ^ mK) M dA₀)
      (pA.1, if s.val < pA.1.val then !q.1 else q.1, q.2.1, q.2.2))).1 = k ∧ pB.1 = yB then
      let q' := (aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm ((qaeAliceEquiv (2 ^ mK) M dA₀)
        (pA.1, if s.val < pA.1.val then !q.1 else q.1, q.2.1, q.2.2))).2
      if q'.1 = ctrl ∧ q'.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩ then φ.ofLp q'.2.1 else 0
    else 0) = _
  rw [h1]; simp only [Equiv.symm_apply_apply]; dsimp only [pA, pB, q]
  by_cases hpk : (finProdFinEquiv.symm a).1 = k ∧ (finProdFinEquiv.symm b).1 = yB
  · have hsk_eq : (s.val < (finProdFinEquiv.symm a).1.val) ↔ (s.val < k.val) := by rw [hpk.1]
    by_cases hsk : s.val < k.val
    · have hbool : ∀ b₁ b₂ : Bool, ((!b₁) = b₂) ↔ (b₁ = !b₂) := by decide
      simp only [hpk, hsk, hbool, and_self, ↓reduceIte]
    · simp only [hpk, hsk, and_self, ↓reduceIte]
  · simp only [hpk, ↓reduceIte]

private theorem stepsUnitary_oracle_embedQaeM {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀) (R : X → Y → Fin M → Bool)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (hOracle : ∀ (x : X) (y : Y) (ctrl : Bool) (j : Fin M),
      stepsUnitary x y oracleSteps
          (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
        (if ctrl = true ∧ R x y j = true then (-1 : ℂ) else 1) •
          ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))
    (x : X) (y : Y) (k yB : Fin (2 ^ mK)) (ctrl : Bool) (φ : EuclideanSpace ℂ (Fin M)) :
    stepsUnitary x y (oracleSteps.map (liftQaeStep (2 ^ mK) (2 * (M * dA₀)) dB₀))
        (embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB ctrl φ) =
      embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB ctrl
        (if ctrl then oracleM (R x y) φ else φ) := by
  rw [embedQaeM_eq_sum, map_sum]
  have hterm : ∀ j : Fin M,
      stepsUnitary x y (oracleSteps.map (liftQaeStep (2 ^ mK) (2 * (M * dA₀)) dB₀))
        (φ.ofLp j • embedQaeSlice k yB
          (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))) =
      ((if ctrl then oracleM (R x y) φ else φ).ofLp j) •
        embedQaeSlice k yB
          (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) := fun j ↦ by
    rw [map_smul, stepsUnitary_liftQaeStep, hOracle x y ctrl j, embedQaeSlice_smul, smul_smul]
    congr 1; dsimp [oracleM]; cases ctrl <;> simp [phaseUnitary_apply, mul_comm]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← embedQaeM_eq_sum]

private theorem step_qaeDiffuserStep_embedQaeM {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀) (x : X) (y : Y)
    (s k yB : Fin (2 ^ mK)) (ctrl : Bool) (φ : EuclideanSpace ℂ (Fin M)) :
    stepEquiv x y (.alice fun _ ↦ qaeDiffuserStep mK M dA₀ hM s)
        (embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB ctrl φ) =
      embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB (if s.val < k.val then !ctrl else ctrl)
        (if s.val < k.val then reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM) φ
          else φ) := by
  let eA := qaeAliceEquiv (2 ^ mK) M dA₀
  let ePerm : ((Fin (2 ^ mK) × Bool × Fin dA₀ × Bool) × Fin M) ≃
      Fin (2 ^ mK * (2 * (M * dA₀))) × Bool :=
    { toFun := fun ((k', c', a₀', ch'), j') ↦ (eA (k', c', j', a₀'), ch')
      invFun := fun (a', ch') ↦ let p := eA.symm a'; ((p.1, p.2.1, p.2.2.2, ch'), p.2.2.1)
      left_inv := fun ((k', c', a₀', ch'), j') ↦ by simp
      right_inv := fun (a', ch') ↦ by simp }
  have hdecomp : stepEquiv (X := X) (Y := Y) (dB := 2 ^ mK * dB₀) x y
      (.alice fun _ ↦ qaeDiffuserStep mK M dA₀ hM s) =
      (stepEquiv x y (.alice fun _ ↦ qaeFlipCtrlIf mK M dA₀ s)).trans
        (liftAliceChannelEquiv (conjUnitary ePerm (controlledFiberUnitary fun q ↦
          if s.val < q.1.val then reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM)
          else LinearIsometryEquiv.refl _ _))) := by
    ext ψ ⟨a, ch, b⟩; rfl
  rw [hdecomp, LinearIsometryEquiv.trans_apply, step_qaeFlipCtrlIf_embedQaeM]
  set ctrl' := if s.val < k.val then !ctrl else ctrl
  ext ⟨a, ch, b⟩
  set pA := finProdFinEquiv.symm a
  set pB := finProdFinEquiv.symm b
  set q := (aliceBaseEquiv M dA₀).symm pA.2
  have hin : (WithLp.toLp 2 fun j : Fin M ↦
      (embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB ctrl' φ).ofLp
        (eA (pA.1, q.1, j, q.2.2), ch, b)) =
      if pA.1 = k ∧ pB.1 = yB ∧ q.1 = ctrl' ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩
      then φ else 0 := by
    ext j; dsimp [embedQaeM, embedQaeSlice, eA, qaeAliceEquiv, pA, pB, q]
    simp only [finProdFinEquiv.symm_apply_apply]; split_ifs <;> simp_all
  change ((if s.val < pA.1.val then reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM)
      else LinearIsometryEquiv.refl _ _)
    (WithLp.toLp 2 fun j : Fin M ↦
      (embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB ctrl' φ).ofLp
        (eA (pA.1, q.1, j, q.2.2), ch, b))).ofLp q.2.1 =
    if pA.1 = k ∧ pB.1 = yB then
      if q.1 = ctrl' ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩ then
        (if s.val < k.val then reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM) φ
          else φ).ofLp q.2.1
      else 0
    else 0
  rw [hin]
  by_cases hcond : pA.1 = k ∧ pB.1 = yB ∧ q.1 = ctrl' ∧ q.2.2 = ⟨0, hdA₀⟩ ∧
      ch = false ∧ pB.2 = ⟨0, hdB₀⟩
  · simp only [hcond.1, hcond.2.1, eq_true hcond.2.2, true_and, ↓reduceIte]
    by_cases hsk : s.val < k.val <;> simp [hsk]
  · simp only [eq_false hcond, ↓reduceIte]
    by_cases hsk : s.val < pA.1.val <;> simp only [hsk, ite_true, ite_false, map_zero,
      PiLp.zero_apply]
    all_goals
      by_cases hL : pA.1 = k ∧ pB.1 = yB
      · simp only [eq_true hL, eq_false (fun h ↦ hcond ⟨hL.1, hL.2, h⟩), ↓reduceIte]
      · simp only [eq_false hL, ↓reduceIte]

private theorem stepsUnitary_groverRound_embedQaeM {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀) (R : X → Y → Fin M → Bool)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (hOracle : ∀ (x : X) (y : Y) (ctrl : Bool) (j : Fin M),
      stepsUnitary x y oracleSteps
          (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
        (if ctrl = true ∧ R x y j = true then (-1 : ℂ) else 1) •
          ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))
    (x : X) (y : Y) (s k yB : Fin (2 ^ mK)) (φ : EuclideanSpace ℂ (Fin M)) :
    stepsUnitary x y (qaeGroverRoundSteps mK M dA₀ dB₀ hM oracleSteps s)
        (embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB false φ) =
      embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB false
        (if s.val < k.val then
          reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM) (oracleM (R x y) φ)
        else φ) := by
  rw [show qaeGroverRoundSteps mK M dA₀ dB₀ hM oracleSteps s =
      ([.alice fun _ ↦ qaeFlipCtrlIf mK M dA₀ s] ++
        oracleSteps.map (liftQaeStep (2 ^ mK) (2 * (M * dA₀)) dB₀)) ++
        [.alice fun _ ↦ qaeDiffuserStep mK M dA₀ hM s] from rfl]
  rw [stepsUnitary_append, stepsUnitary_append]
  have h1 : stepsUnitary x y [.alice (fun _ ↦ qaeFlipCtrlIf mK M dA₀ s)]
      (embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB false φ) =
      embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k yB (decide (s.val < k.val)) φ := by
    simp [stepsUnitary_cons, stepsUnitary_nil, step_qaeFlipCtrlIf_embedQaeM]
  rw [h1, stepsUnitary_oracle_embedQaeM mK M dA₀ dB₀ hdA₀ hdB₀ R oracleSteps hOracle]
  simp only [stepsUnitary_cons, stepsUnitary_nil, LinearIsometryEquiv.trans_refl]
  rw [step_qaeDiffuserStep_embedQaeM]
  by_cases hsk : s.val < k.val <;> simp [hsk]

private theorem take_finRange_succ (n r : ℕ) (hr : r < n) :
    (List.finRange n).take (r + 1) = (List.finRange n).take r ++ [⟨r, hr⟩] := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
  by_cases hir : i < r
  · have hl : i < ((List.finRange n).take r).length := by simp; omega
    simp [List.getElem_append_left hl]
  · have hieq : i = r := by simp at hi1; omega
    subst hieq
    have hr' : ((List.finRange n).take i).length ≤ i := by simp
    simp [List.getElem_append_right hr']

private theorem stepsUnitary_groverAll {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀) (R : X → Y → Fin M → Bool)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (hOracle : ∀ (x : X) (y : Y) (ctrl : Bool) (j : Fin M),
      stepsUnitary x y oracleSteps
          (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
        (if ctrl = true ∧ R x y j = true then (-1 : ℂ) else 1) •
          ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))
    (x : X) (y : Y) :
    let G := (reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM)).toLinearMap ∘ₗ
      (oracleM (R x y)).toLinearMap
    stepsUnitary x y ((List.finRange (2 ^ mK)).flatMap
        (qaeGroverRoundSteps mK M dA₀ dB₀ hM oracleSteps))
        (∑ k : Fin (2 ^ mK), ((Real.sqrt (2 ^ mK : ℕ) : ℝ)⁻¹ : ℂ) •
          embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k 0 false (uniformFinVec M)) =
      ∑ k : Fin (2 ^ mK), ((Real.sqrt (2 ^ mK : ℕ) : ℝ)⁻¹ : ℂ) •
        embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k 0 false ((G ^ k.val) (uniformFinVec M)) := by
  intro G
  have hpart : ∀ t ≤ 2 ^ mK,
      stepsUnitary x y (((List.finRange (2 ^ mK)).take t).flatMap
          (qaeGroverRoundSteps mK M dA₀ dB₀ hM oracleSteps))
          (∑ k : Fin (2 ^ mK), ((Real.sqrt (2 ^ mK : ℕ) : ℝ)⁻¹ : ℂ) •
            embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k 0 false (uniformFinVec M)) =
        ∑ k : Fin (2 ^ mK), ((Real.sqrt (2 ^ mK : ℕ) : ℝ)⁻¹ : ℂ) •
          embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k 0 false
            ((G ^ min t k.val) (uniformFinVec M)) := by
    intro t ht
    induction t with
    | zero => simp [stepsUnitary_nil]
    | succ t ih =>
      have ht' : t < 2 ^ mK := ht
      rw [take_finRange_succ (2 ^ mK) t ht', List.flatMap_append, List.flatMap_singleton,
        stepsUnitary_append, ih (Nat.le_of_lt ht'), map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, stepsUnitary_groverRound_embedQaeM mK M dA₀ dB₀ hM hdA₀ hdB₀ R
        oracleSteps hOracle]
      congr 2
      by_cases htk : t < k.val
      · have hmin : min (t + 1) k.val = min t k.val + 1 := by omega
        simp only [htk, ↓reduceIte, hmin, pow_succ', mul_apply_eq_comp]; rfl
      · have hmin : min (t + 1) k.val = min t k.val := by omega
        simp only [htk, ↓reduceIte, hmin]
  have heq := hpart (2 ^ mK) le_rfl
  rw [List.take_of_length_le (by simp)] at heq
  simpa only [Fin.isLt, Nat.min_eq_right (Nat.le_of_lt (Fin.isLt _))] using heq

private theorem step_qaeQftStep {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀) (x : X) (y : Y)
    (φ : Fin (2 ^ mK) → EuclideanSpace ℂ (Fin M)) :
    stepEquiv x y (qaeQftStep mK M dA₀ dB₀)
        (∑ k : Fin (2 ^ mK), ((Real.sqrt (2 ^ mK : ℕ) : ℝ)⁻¹ : ℂ) •
          embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k 0 false (φ k)) =
      ∑ z : Fin (2 ^ mK), embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z 0 false
        (((2 ^ mK : ℕ) : ℂ)⁻¹ • ∑ k : Fin (2 ^ mK),
          Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (z.val : ℂ) /
            (2 ^ mK : ℕ)) • φ k) := by
  let K : ℕ := 2 ^ mK
  have hK : 0 < K := Nat.pow_pos (by omega)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hsq : ((Real.sqrt K : ℝ)⁻¹ : ℂ) * ((Real.sqrt K : ℝ)⁻¹ : ℂ) = (K : ℂ)⁻¹ := by
    have hmul : (Real.sqrt K : ℂ) * (Real.sqrt K : ℂ) = (K : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hK_pos.le
    rw [← mul_inv, hmul]
  ext ⟨a, ch, b⟩
  set pA := finProdFinEquiv.symm a
  set pB := finProdFinEquiv.symm b
  set q := (aliceBaseEquiv M dA₀).symm pA.2
  have hlhs : (stepEquiv x y (qaeQftStep mK M dA₀ dB₀)
      (∑ k : Fin K, ((Real.sqrt K : ℝ)⁻¹ : ℂ) •
        embedQaeM K M dA₀ dB₀ hdA₀ hdB₀ k 0 false (φ k))).ofLp (a, ch, b) =
      (invQftUnitary K hK (WithLp.toLp 2 fun k' : Fin K ↦
        (∑ k : Fin K, ((Real.sqrt K : ℝ)⁻¹ : ℂ) •
          embedQaeM K M dA₀ dB₀ hdA₀ hdB₀ k 0 false (φ k)).ofLp
            (qaeAliceEquiv K M dA₀ (k', q.1, q.2.1, q.2.2), ch, b))).ofLp pA.1 := by
    refine congrArg (fun v ↦ (invQftUnitary K hK v).ofLp pA.1) ?_
    ext k'; rfl
  rw [hlhs]
  change ((Real.sqrt K : ℝ)⁻¹ : ℂ) * ∑ k' : Fin K,
      Complex.exp (-2 * Real.pi * Complex.I * (k'.val : ℂ) * (pA.1.val : ℂ) / (K : ℂ)) *
        (∑ k : Fin K, ((Real.sqrt K : ℝ)⁻¹ : ℂ) •
          embedQaeM K M dA₀ dB₀ hdA₀ hdB₀ k 0 false (φ k)).ofLp
            (qaeAliceEquiv K M dA₀ (k', q.1, q.2.1, q.2.2), ch, b) = _
  have h_qa : ∀ k' : Fin K, finProdFinEquiv.symm (qaeAliceEquiv K M dA₀ (k', q.1, q.2.1, q.2.2)) =
      (k', aliceBaseEquiv M dA₀ (q.1, q.2.1, q.2.2)) := fun k' ↦ by
    dsimp only [qaeAliceEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply]
    exact finProdFinEquiv.symm_apply_apply _
  have hsum_in : ∀ k' : Fin K,
      (∑ k : Fin K, ((Real.sqrt K : ℝ)⁻¹ : ℂ) •
        embedQaeM K M dA₀ dB₀ hdA₀ hdB₀ k 0 false (φ k)).ofLp
          (qaeAliceEquiv K M dA₀ (k', q.1, q.2.1, q.2.2), ch, b) =
      if pB.1 = 0 ∧ q.1 = false ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩ then
        ((Real.sqrt K : ℝ)⁻¹ : ℂ) * (φ k').ofLp q.2.1
      else 0 := fun k' ↦ by
    rw [ofLp_sum, Finset.sum_eq_single k']
    · dsimp only [embedQaeM, embedQaeSlice]
      simp only [PiLp.smul_apply, smul_eq_mul, h_qa, (aliceBaseEquiv M dA₀).symm_apply_apply]
      change ((Real.sqrt K : ℝ)⁻¹ : ℂ) *
          (if True ∧ pB.1 = 0 then
            if q.1 = false ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩ then
              (φ k').ofLp q.2.1 else 0 else 0) = _
      by_cases hcond : pB.1 = 0 ∧ q.1 = false ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩
      · simp only [hcond.1, eq_true hcond.2, true_and, ↓reduceIte]
      · simp only [eq_false hcond, ↓reduceIte]
        by_cases h1 : True ∧ pB.1 = 0
        · have h2 : ¬(q.1 = false ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩) :=
            fun h ↦ hcond ⟨h1.2, h⟩
          simp only [h1, eq_false h2, ↓reduceIte, ite_self, mul_zero]
        · simp only [h1, ite_false, mul_zero]
    · intro k _ hk; dsimp only [embedQaeM, embedQaeSlice]
      simp only [PiLp.smul_apply, smul_eq_mul, h_qa]
      change ((Real.sqrt K : ℝ)⁻¹ : ℂ) * (if k' = k ∧ pB.1 = 0 then _ else 0) = 0
      simp only [Ne.symm hk, false_and, ite_false, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k') h
  simp_rw [hsum_in]
  have hrhs : (∑ z : Fin K, embedQaeM K M dA₀ dB₀ hdA₀ hdB₀ z 0 false
      ((K : ℂ)⁻¹ • ∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
        (z.val : ℂ) / (K : ℂ)) • φ k)).ofLp (a, ch, b) =
      if pB.1 = 0 ∧ q.1 = false ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩ then
        (K : ℂ)⁻¹ * ∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
          (pA.1.val : ℂ) / (K : ℂ)) * (φ k).ofLp q.2.1
      else 0 := by
    rw [ofLp_sum, Finset.sum_eq_single pA.1]
    · dsimp only [embedQaeM, embedQaeSlice]
      rw [PiLp.smul_apply, smul_eq_mul, ofLp_sum]; simp only [PiLp.smul_apply, smul_eq_mul]
      have hpa1 : (finProdFinEquiv.symm a).1 = pA.1 := rfl
      have hpb1 : (finProdFinEquiv.symm b).1 = pB.1 := rfl
      have hpb2 : (finProdFinEquiv.symm b).2 = pB.2 := rfl
      have hqeq : (aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm a).2 = q := rfl
      simp only [hpa1, hpb1, hpb2, hqeq, true_and]
      by_cases hcond : pB.1 = 0 ∧ q.1 = false ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩
      · simp only [hcond.1, eq_true hcond.2, true_and, ↓reduceIte]
      · simp only [eq_false hcond, ↓reduceIte]
        by_cases h1 : pB.1 = 0
        · have h2 : ¬(q.1 = false ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩) :=
            fun h ↦ hcond ⟨h1, h⟩
          simp only [eq_true h1, eq_false h2, ↓reduceIte]
        · simp only [eq_false h1, ↓reduceIte]
    · intro z _ hz; dsimp only [embedQaeM, embedQaeSlice]
      by_cases h1 : (finProdFinEquiv.symm a).1 = z ∧ (finProdFinEquiv.symm b).1 = 0
      · exact absurd h1.1.symm hz
      · simp only [eq_false h1, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ pA.1) h
  change _ = (∑ z : Fin K, embedQaeM K M dA₀ dB₀ hdA₀ hdB₀ z 0 false
    ((K : ℂ)⁻¹ • ∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
      (z.val : ℂ) / (K : ℂ)) • φ k)).ofLp (a, ch, b)
  rw [hrhs]
  by_cases hcond : pB.1 = 0 ∧ q.1 = false ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩
  · simp only [eq_true hcond, ↓reduceIte]
    have hterm_eq : ∀ k' : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k'.val : ℂ) *
        (pA.1.val : ℂ) / (K : ℂ)) * (((Real.sqrt K : ℝ)⁻¹ : ℂ) * (φ k').ofLp q.2.1) =
        ((Real.sqrt K : ℝ)⁻¹ : ℂ) * (Complex.exp (-2 * Real.pi * Complex.I * (k'.val : ℂ) *
          (pA.1.val : ℂ) / (K : ℂ)) * (φ k').ofLp q.2.1) := fun k' ↦ by ring
    simp_rw [hterm_eq]; rw [← Finset.mul_sum, ← mul_assoc, hsq]
  · simp only [eq_false hcond, ↓reduceIte, mul_zero, Finset.sum_const_zero]

private def copyBitsPrefix {mK : ℕ} : ℕ → Fin (2 ^ mK) → Fin (2 ^ mK)
  | 0, _ => 0
  | r + 1, z =>
    if h : r < mK then
      if z.val.testBit r then flipBitFin ⟨r, h⟩ (copyBitsPrefix r z) else copyBitsPrefix r z
    else copyBitsPrefix r z

private theorem testBit_copyBitsPrefix {mK : ℕ} (z : Fin (2 ^ mK)) :
    ∀ r ≤ mK, ∀ s : ℕ,
      (copyBitsPrefix r z).val.testBit s = (decide (s < r) && z.val.testBit s) := by
  intro r hr
  induction r with
  | zero => intro s; simp [copyBitsPrefix]
  | succ r ih =>
    intro s; have hr' : r < mK := hr; dsimp [copyBitsPrefix]; simp only [hr', ↓reduceDIte]
    split_ifs with hz
    · rw [testBit_flipBitFin, ih (Nat.le_of_lt hr) s]
      by_cases hsr : s = r
      · subst hsr; simp [hz]
      · simp only [hsr, ↓reduceIte]; have : s < r + 1 ↔ s < r := by omega
        by_cases hlt : s < r <;> simp [this, hlt]
    · rw [ih (Nat.le_of_lt hr) s]
      by_cases hsr : s = r
      · subst hsr; simp [hz]
      · have : s < r + 1 ↔ s < r := by omega
        simp [this]

private theorem copyBitsPrefix_eq_self {mK : ℕ} (z : Fin (2 ^ mK)) :
    copyBitsPrefix mK z = z := by
  ext; refine Nat.eq_of_testBit_eq fun s ↦ ?_; rw [testBit_copyBitsPrefix z mK le_rfl s]
  by_cases hs : s < mK
  · simp [hs]
  · have hfalse : z.val.testBit s = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le z.isLt (Nat.pow_le_pow_right two_pos (le_of_not_gt hs)))
    simp [hs, hfalse]

private theorem stepsUnitary_xferAll {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀) (x : X) (y : Y)
    (ψ : Fin (2 ^ mK) → EuclideanSpace ℂ (Fin M)) :
    stepsUnitary x y ((List.finRange mK).flatMap (qaeXferStep mK M dA₀ dB₀))
        (∑ z : Fin (2 ^ mK), embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z 0 false (ψ z)) =
      ∑ z : Fin (2 ^ mK), embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z z false (ψ z) := by
  have hpart : ∀ r ≤ mK,
      stepsUnitary x y (((List.finRange mK).take r).flatMap (qaeXferStep mK M dA₀ dB₀))
          (∑ z : Fin (2 ^ mK), embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z 0 false (ψ z)) =
        ∑ z : Fin (2 ^ mK),
          embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z (copyBitsPrefix r z) false (ψ z) := by
    intro r hr
    induction r with
    | zero => simp [stepsUnitary_nil, copyBitsPrefix]
    | succ r ih =>
      rw [take_finRange_succ mK r hr, List.flatMap_append, List.flatMap_singleton,
        stepsUnitary_append, ih (Nat.le_of_lt hr), map_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [embedQaeM_eq_sum, embedQaeM_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      congr 1
      dsimp only [qaeXferStep]; rw [stepsUnitary_cons, stepsUnitary_cons, stepsUnitary_nil]
      change stepEquiv x y (.bob fun _ ↦ permUnitary (qaeXferBobEquiv mK dB₀ ⟨r, hr⟩))
          (stepEquiv x y (.alice fun _ ↦ permUnitary (qaeXferAliceEquiv mK M dA₀ ⟨r, hr⟩)) _) = _
      ext ⟨a, ch, b⟩
      set t : Fin mK := ⟨r, hr⟩
      have htb_pre : (copyBitsPrefix r z).val.testBit r = false := by
        rw [testBit_copyBitsPrefix z r (Nat.le_of_lt hr) r]; simp
      set pA := finProdFinEquiv.symm a
      set pB := finProdFinEquiv.symm b
      have heval : (stepEquiv x y (.bob fun _ ↦ permUnitary (qaeXferBobEquiv mK dB₀ t))
          (stepEquiv x y (.alice fun _ ↦ permUnitary (qaeXferAliceEquiv mK M dA₀ t))
            (embedQaeSlice z (copyBitsPrefix r z)
              (ketBasis (aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))))).ofLp
          (a, ch, b) =
        if (pA.1 = z ∧ (if pB.1.val.testBit r = ch then pB.1 else flipBitFin t pB.1) =
            copyBitsPrefix r z) ∧
            pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) ∧
            (if z.val.testBit r = true then !ch else ch) = pB.1.val.testBit r ∧
            pB.2 = ⟨0, hdB₀⟩ then 1 else 0 := by
        have hbob : ∀ (V : EuclideanSpace ℂ (Bool × Fin (2 ^ mK * dB₀)) ≃ₗᵢ[ℂ]
            EuclideanSpace ℂ (Bool × Fin (2 ^ mK * dB₀)))
            (ψ : EuclideanSpace ℂ (Fin (2 ^ mK * (2 * (M * dA₀))) × Bool × Fin (2 ^ mK * dB₀)))
            a ch b,
            (stepEquiv x y (.bob fun _ ↦ V) ψ).ofLp (a, ch, b) =
              (V (WithLp.toLp 2 fun q ↦ ψ.ofLp (a, q.1, q.2))).ofLp (ch, b) :=
          fun _ _ _ _ _ ↦ rfl
        have halice : ∀ (U : EuclideanSpace ℂ (Fin (2 ^ mK * (2 * (M * dA₀))) × Bool) ≃ₗᵢ[ℂ]
            EuclideanSpace ℂ (Fin (2 ^ mK * (2 * (M * dA₀))) × Bool))
            (ψ : EuclideanSpace ℂ (Fin (2 ^ mK * (2 * (M * dA₀))) × Bool × Fin (2 ^ mK * dB₀)))
            a ch b,
            (stepEquiv x y (.alice fun _ ↦ U) ψ).ofLp (a, ch, b) =
              (U (WithLp.toLp 2 fun q ↦ ψ.ofLp (q.1, q.2, b))).ofLp (a, ch) :=
          fun _ _ _ _ _ ↦ rfl
        rw [hbob, permUnitary_apply, halice, permUnitary_apply]
        have h_fin : finProdFinEquiv.symm (finProdFinEquiv
            (if ch = pB.1.val.testBit r then pB.1 else flipBitFin t pB.1, pB.2)) =
            (if ch = pB.1.val.testBit r then pB.1 else flipBitFin t pB.1, pB.2) :=
          finProdFinEquiv.symm_apply_apply _
        change (embedQaeSlice z (copyBitsPrefix r z)
            (ketBasis (aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))).ofLp
            (a, if pA.1.val.testBit r then !(pB.1.val.testBit r) else pB.1.val.testBit r,
              finProdFinEquiv
                (if ch = pB.1.val.testBit r then pB.1 else flipBitFin t pB.1, pB.2)) = _
        dsimp only [embedQaeSlice]; rw [ketBasis_apply, h_fin]; simp only [Prod.mk.injEq]
        have hpa1 : (finProdFinEquiv.symm a).1 = pA.1 := rfl
        have hpa2 : (finProdFinEquiv.symm a).2 = pA.2 := rfl
        rw [hpa1, hpa2]
        have h_b : pB.1 = copyBitsPrefix r z → pB.1.val.testBit r = false := fun h ↦ h ▸ htb_pre
        have h_fb : flipBitFin t pB.1 = copyBitsPrefix r z → pB.1.val.testBit r = true :=
          fun h ↦ by
            have hb := congrArg (fun u : Fin (2 ^ mK) ↦ u.val.testBit r) h
            rw [testBit_flipBitFin] at hb; simpa [t, htb_pre] using hb
        by_cases ha1 : pA.1 = z <;>
          by_cases ha2 : pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) <;>
          by_cases hb2 : pB.2 = ⟨0, hdB₀⟩
        · simp only [ha1, ha2, hb2, true_and, and_true]
          by_cases hpb1 : pB.1 = copyBitsPrefix r z <;>
            by_cases hpb2 : flipBitFin t pB.1 = copyBitsPrefix r z
          · exact absurd ((h_b hpb1).symm.trans (h_fb hpb2)) Bool.false_ne_true
          · have hp0 : pB.1.val.testBit r = false := h_b hpb1
            cases hz : z.val.testBit r <;> cases hch : ch <;> simp_all
          · have hp1 : pB.1.val.testBit r = true := h_fb hpb2
            cases hz : z.val.testBit r <;> cases hch : ch <;> simp_all
          · cases hch : ch <;> cases hpb : pB.1.val.testBit r <;> simp_all
        all_goals simp [ha1, ha2, hb2]
      rw [heval]; dsimp only [embedQaeSlice]; rw [ketBasis_apply]; simp only [Prod.mk.injEq]
      have hrm : r < mK := hr
      have hcopy_eq : copyBitsPrefix (r + 1) z =
          if z.val.testBit r then flipBitFin t (copyBitsPrefix r z) else copyBitsPrefix r z := by
        dsimp [copyBitsPrefix, t]; simp [hrm]
      rw [hcopy_eq]
      change (if (pA.1 = z ∧ (if pB.1.val.testBit r = ch then pB.1 else flipBitFin t pB.1) =
            copyBitsPrefix r z) ∧ pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) ∧
            (if z.val.testBit r = true then !ch else ch) = pB.1.val.testBit r ∧
            pB.2 = ⟨0, hdB₀⟩ then (1 : ℂ) else 0) =
          if pA.1 = z ∧ pB.1 = (if z.val.testBit r = true then flipBitFin t (copyBitsPrefix r z)
              else copyBitsPrefix r z) then
            if pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) ∧
                ch = false ∧ pB.2 = ⟨0, hdB₀⟩ then 1 else 0
          else 0
      by_cases ha : pA.1 = z ∧ pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩)
      · have hcond_equiv :
            ((if z.val.testBit r = true then !ch else ch) = pB.1.val.testBit r ∧
              (if pB.1.val.testBit r = ch then pB.1 else flipBitFin t pB.1) =
                copyBitsPrefix r z) ↔
            (ch = false ∧
              pB.1 = if z.val.testBit r then flipBitFin t (copyBitsPrefix r z)
                else copyBitsPrefix r z) := by
          constructor
          · rintro ⟨hc, h2⟩
            by_cases heq : pB.1.val.testBit r = ch
            · simp only [heq, ↓reduceIte] at h2
              have hp0 : pB.1.val.testBit r = false := by rw [h2, htb_pre]
              have hch0 : ch = false := by rw [← heq, hp0]
              have hz0 : z.val.testBit r = false := by
                cases hz : z.val.testBit r <;> simp [hz, hch0, hp0] at hc ⊢
              exact ⟨hch0, by simp [hz0, h2]⟩
            · simp only [heq, ↓reduceIte] at h2
              have hp_eq : pB.1 = flipBitFin t (copyBitsPrefix r z) := by
                have := congrArg (flipBitFin t) h2
                simpa [flipBitFin_involutive t pB.1] using this
              have hp1 : pB.1.val.testBit r = true := by
                rw [hp_eq, testBit_flipBitFin]; simp [htb_pre, t]
              have hch0 : ch = false := by cases ch <;> simp [hp1] at heq ⊢
              have hz1 : z.val.testBit r = true := by
                cases hz : z.val.testBit r <;> simp [hz, hch0, hp1] at hc ⊢
              exact ⟨hch0, by simp [hz1, hp_eq]⟩
          · rintro ⟨rfl, hp_eq⟩
            by_cases hz1 : z.val.testBit r = true
            · simp only [hz1, ↓reduceIte] at hp_eq
              have hp1 : pB.1.val.testBit r = true := by
                rw [hp_eq, testBit_flipBitFin]; simp [htb_pre, t]
              refine ⟨by simp [hz1, hp1], ?_⟩
              rw [hp_eq, testBit_flipBitFin]
              simpa [t, htb_pre] using flipBitFin_involutive t (copyBitsPrefix r z)
            · have hz0 : z.val.testBit r = false := by cases h : z.val.testBit r <;> simp_all
              simp only [hz1, Bool.false_eq_true, ↓reduceIte] at hp_eq
              have hp0 : pB.1.val.testBit r = false := by rw [hp_eq, htb_pre]
              refine ⟨by simp [hz0, hp0], ?_⟩
              rw [hp_eq, htb_pre]; simp
        by_cases hR : ch = false ∧
            pB.1 = (if z.val.testBit r then flipBitFin t (copyBitsPrefix r z)
              else copyBitsPrefix r z) ∧ pB.2 = ⟨0, hdB₀⟩
        · have hL := hcond_equiv.mpr ⟨hR.1, hR.2.1⟩
          have hLfull : (pA.1 = z ∧ (if pB.1.val.testBit r = ch then pB.1
              else flipBitFin t pB.1) = copyBitsPrefix r z) ∧
              pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) ∧
              (if z.val.testBit r = true then !ch else ch) = pB.1.val.testBit r ∧
              pB.2 = ⟨0, hdB₀⟩ := ⟨⟨ha.1, hL.2⟩, ha.2, hL.1, hR.2.2⟩
          have hR1 : pA.1 = z ∧ pB.1 = (if z.val.testBit r = true then
              flipBitFin t (copyBitsPrefix r z) else copyBitsPrefix r z) := ⟨ha.1, hR.2.1⟩
          have hR2 : pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) ∧ ch = false ∧
              pB.2 = ⟨0, hdB₀⟩ := ⟨ha.2, hR.1, hR.2.2⟩
          simp only [eq_true hLfull, eq_true hR1, eq_true hR2, ↓reduceIte]
        · have hnotL : ¬ ((pA.1 = z ∧ (if pB.1.val.testBit r = ch then pB.1
              else flipBitFin t pB.1) = copyBitsPrefix r z) ∧
              pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) ∧
              (if z.val.testBit r = true then !ch else ch) = pB.1.val.testBit r ∧
              pB.2 = ⟨0, hdB₀⟩) := by
            rintro ⟨⟨_, h2⟩, _, h1, h3⟩; have h := hcond_equiv.mp ⟨h1, h2⟩; exact hR ⟨h.1, h.2, h3⟩
          simp only [eq_false hnotL, ↓reduceIte]
          by_cases hR1 : pA.1 = z ∧ pB.1 = if z.val.testBit r = true then
              flipBitFin t (copyBitsPrefix r z) else copyBitsPrefix r z
          · have hnotR2 : ¬ (pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) ∧
                ch = false ∧ pB.2 = ⟨0, hdB₀⟩) := fun ⟨_, h2, h3⟩ ↦ hR ⟨h2, hR1.2, h3⟩
            simp only [eq_false hnotR2, ↓reduceIte, ite_self]
          · simp only [eq_false hR1, ↓reduceIte]
      · have hnotL : ¬ ((pA.1 = z ∧ (if pB.1.val.testBit r = ch then pB.1
            else flipBitFin t pB.1) = copyBitsPrefix r z) ∧
            pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) ∧
            (if z.val.testBit r = true then !ch else ch) = pB.1.val.testBit r ∧
            pB.2 = ⟨0, hdB₀⟩) := fun ⟨⟨h1, _⟩, h2, _⟩ ↦ ha ⟨h1, h2⟩
        simp only [eq_false hnotL, ↓reduceIte]
        by_cases hR1 : pA.1 = z ∧ pB.1 = if z.val.testBit r = true then
            flipBitFin t (copyBitsPrefix r z) else copyBitsPrefix r z
        · have hnotR2 : ¬ (pA.2 = aliceBaseEquiv M dA₀ (false, j, ⟨0, hdA₀⟩) ∧
              ch = false ∧ pB.2 = ⟨0, hdB₀⟩) := fun ⟨h2, _⟩ ↦ ha ⟨hR1.1, h2⟩
          simp only [eq_false hnotR2, ↓reduceIte, ite_self]
        · simp only [eq_false hR1, ↓reduceIte]
  have hfin := hpart mK le_rfl
  rw [List.take_of_length_le (by simp)] at hfin
  simpa only [copyBitsPrefix_eq_self] using hfin

/-- Post-QFT `Fin M` slice vector at phase outcome `z` in `qaeProtocol`. -/
@[expose] noncomputable def qaePostQftVec {M : ℕ} (mK : ℕ) (hM : 0 < M)
    (P : Fin M → Bool) (z : Fin (2 ^ mK)) : EuclideanSpace ℂ (Fin M) :=
  let K : ℕ := 2 ^ mK
  let G := (reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM)).toLinearMap ∘ₗ
    (oracleM P).toLinearMap
  (K : ℂ)⁻¹ • ∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
    (z.val : ℂ) / (K : ℂ)) • ((G ^ k.val) (uniformFinVec M))

private theorem qaeProtocol_finalState_eq {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hmK : 1 ≤ mK) (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (R : X → Y → Fin M → Bool)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (hOracle : ∀ (x : X) (y : Y) (ctrl : Bool) (j : Fin M),
      stepsUnitary x y oracleSteps
          (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
        (if ctrl = true ∧ R x y j = true then (-1 : ℂ) else 1) •
          ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))
    (S : Finset (Fin (2 ^ mK))) (x : X) (y : Y) :
    (qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps S).finalState x y =
      ∑ z : Fin (2 ^ mK), embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z z false
        (qaePostQftVec mK hM (R x y) z) := by
  rw [QuantumProtocol.finalState_def]
  have hid : ∀ {dA dB : ℕ} (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)),
      liftBobChannel (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Bool × Fin dB))) ψ = ψ :=
    fun _ ↦ by ext ⟨_, _, _⟩; rfl
  have hinit : let P := qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps S
      liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x) P.initState) =
      ∑ k : Fin (2 ^ mK), ((Real.sqrt (2 ^ mK : ℕ) : ℝ)⁻¹ : ℂ) •
        embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k 0 false (uniformFinVec M) :=
    qaeInitState_eq mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps S x y
  dsimp only at hinit
  rw [show (qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps S).finalB y =
      LinearIsometryEquiv.refl _ _ from rfl, hid, foldl_applyStep_eq_stepsUnitary, hinit]
  change stepsUnitary (dA := 2 ^ mK * (2 * (M * dA₀))) (dB := 2 ^ mK * dB₀) x y
      (((List.finRange (2 ^ mK)).flatMap (qaeGroverRoundSteps mK M dA₀ dB₀ hM oracleSteps)) ++
        [qaeQftStep mK M dA₀ dB₀] ++
        ((List.finRange mK).flatMap (qaeXferStep mK M dA₀ dB₀))) _ = _
  rw [stepsUnitary_append, stepsUnitary_append,
    stepsUnitary_groverAll mK M dA₀ dB₀ hM hdA₀ hdB₀ R oracleSteps hOracle x y]
  let G := (reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM)).toLinearMap ∘ₗ
    (oracleM (R x y)).toLinearMap
  have hqft : stepsUnitary x y [qaeQftStep mK M dA₀ dB₀]
      (∑ k : Fin (2 ^ mK), ((Real.sqrt (2 ^ mK : ℕ) : ℝ)⁻¹ : ℂ) •
        embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ k 0 false ((G ^ k.val) (uniformFinVec M))) =
      ∑ z : Fin (2 ^ mK), embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z 0 false
        (qaePostQftVec mK hM (R x y) z) := by
    simp only [stepsUnitary_cons, stepsUnitary_nil, LinearIsometryEquiv.trans_refl]
    exact step_qaeQftStep mK M dA₀ dB₀ hdA₀ hdB₀ x y
      (fun k : Fin (2 ^ mK) ↦ (G ^ k.val) (uniformFinVec M))
  rw [hqft, stepsUnitary_xferAll]

theorem qaeProtocol_acceptProb_eq {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hmK : 1 ≤ mK) (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (R : X → Y → Fin M → Bool)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (hOracle : ∀ (x : X) (y : Y) (ctrl : Bool) (j : Fin M),
      stepsUnitary x y oracleSteps
          (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
        (if ctrl = true ∧ R x y j = true then (-1 : ℂ) else 1) •
          ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))
    (S : Finset (Fin (2 ^ mK))) (x : X) (y : Y) :
    (qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps S).acceptProb x y =
      ∑ z ∈ S, ‖qaePostQftVec mK hM (R x y) z‖ ^ 2 := by
  rw [QuantumProtocol.acceptProb_def,
    qaeProtocol_finalState_eq mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ R oracleSteps hOracle S x y]
  dsimp only [measureProb]
  change ∑ p : Fin (2 ^ mK * (2 * (M * dA₀))) × Bool × Fin (2 ^ mK * dB₀) with
      (p.2.1, p.2.2) ∈ univ.filter (fun p : Bool × Fin (2 ^ mK * dB₀) ↦
        ((qaeBobEquiv (2 ^ mK) dB₀).symm p.2).1 ∈ S),
      ‖(∑ z : Fin (2 ^ mK), embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z z false
        (qaePostQftVec mK hM (R x y) z)).ofLp p‖ ^ 2 = _
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hsum_a : ∀ (ch : Bool) (b : Fin (2 ^ mK * dB₀)),
      ∑ a : Fin (2 ^ mK * (2 * (M * dA₀))),
        (if (ch, b) ∈ univ.filter (fun p : Bool × Fin (2 ^ mK * dB₀) ↦
            ((qaeBobEquiv (2 ^ mK) dB₀).symm p.2).1 ∈ S) then
          ‖(∑ z : Fin (2 ^ mK), embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z z false
            (qaePostQftVec mK hM (R x y) z)).ofLp (a, ch, b)‖ ^ 2 else 0) =
      let pB := (qaeBobEquiv (2 ^ mK) dB₀).symm b
      if pB.1 ∈ S ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩ then
        ‖qaePostQftVec mK hM (R x y) pB.1‖ ^ 2 else 0 := by
    intro ch b; simp only [mem_filter, mem_univ, true_and]
    set pB := (qaeBobEquiv (2 ^ mK) dB₀).symm b
    by_cases hcond : pB.1 ∈ S ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩
    · have hterm : ∀ a : Fin (2 ^ mK * (2 * (M * dA₀))),
          ‖(∑ z : Fin (2 ^ mK), embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z z false
            (qaePostQftVec mK hM (R x y) z)).ofLp (a, ch, b)‖ ^ 2 =
          let qA := (qaeAliceEquiv (2 ^ mK) M dA₀).symm a
          if qA.1 = pB.1 ∧ qA.2.1 = false ∧ qA.2.2.2 = ⟨0, hdA₀⟩ then
            ‖(qaePostQftVec mK hM (R x y) pB.1).ofLp qA.2.2.1‖ ^ 2 else 0 := fun a ↦ by
        rw [ofLp_sum, Finset.sum_eq_single pB.1]
        · dsimp only [embedQaeM, embedQaeSlice]
          change ‖if (finProdFinEquiv.symm a).1 = pB.1 ∧ (finProdFinEquiv.symm b).1 = pB.1 then
              let q := (aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm a).2
              if q.1 = false ∧ q.2.2 = ⟨0, hdA₀⟩ ∧ ch = false ∧
                  (finProdFinEquiv.symm b).2 = ⟨0, hdB₀⟩ then
                (qaePostQftVec mK hM (R x y) pB.1).ofLp q.2.1 else 0 else 0‖ ^ 2 = _
          have hpB1 : (finProdFinEquiv.symm b).1 = pB.1 := rfl
          have hpB2 : (finProdFinEquiv.symm b).2 = pB.2 := rfl
          simp only [hpB1, hpB2, hcond.2.1, hcond.2.2, and_self, and_true]
          have hqa1 : ((qaeAliceEquiv (2 ^ mK) M dA₀).symm a).1 = (finProdFinEquiv.symm a).1 := rfl
          have hqa21 : ((qaeAliceEquiv (2 ^ mK) M dA₀).symm a).2.1 =
              ((aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm a).2).1 := rfl
          have hqa222 : ((qaeAliceEquiv (2 ^ mK) M dA₀).symm a).2.2.2 =
              ((aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm a).2).2.2 := rfl
          have hqa221 : ((qaeAliceEquiv (2 ^ mK) M dA₀).symm a).2.2.1 =
              ((aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm a).2).2.1 := rfl
          rw [hqa1, hqa21, hqa222, hqa221]
          by_cases ha1 : (finProdFinEquiv.symm a).1 = pB.1
          · by_cases hq : ((aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm a).2).1 = false ∧
                ((aliceBaseEquiv M dA₀).symm (finProdFinEquiv.symm a).2).2.2 = ⟨0, hdA₀⟩
            · simp only [ha1, hq, ite_true, true_and]
            · simp only [ha1, eq_false hq, ↓reduceIte, true_and, norm_zero,
                zero_pow two_ne_zero]
          · simp only [ha1, ite_false, false_and, norm_zero, zero_pow two_ne_zero]
        · intro z _ hz; dsimp only [embedQaeM, embedQaeSlice]
          by_cases h : (finProdFinEquiv.symm a).1 = z ∧ (finProdFinEquiv.symm b).1 = z
          · exact absurd h.2.symm hz
          · simp only [h, ite_false]
        · intro h; exact absurd (Finset.mem_univ pB.1) h
      have hrhs_if : (if pB.1 ∈ S ∧ ch = false ∧ pB.2 = ⟨0, hdB₀⟩ then
          ‖qaePostQftVec mK hM (R x y) pB.1‖ ^ 2 else 0) =
          ‖qaePostQftVec mK hM (R x y) pB.1‖ ^ 2 := by simp [hcond]
      rw [hrhs_if]
      simp only [eq_true hcond.1, ↓reduceIte]
      simp_rw [hterm]
      rw [← Equiv.sum_comp (qaeAliceEquiv (2 ^ mK) M dA₀)]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fintype.sum_bool]
      rw [Finset.sum_eq_single pB.1]
      · simp [EuclideanSpace.norm_sq_eq]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hcond, ite_false]
      by_cases hpS : pB.1 ∈ S
      · simp only [hpS, ite_true]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [ofLp_sum]
        have hz0 : ∀ z : Fin (2 ^ mK), (embedQaeM (2 ^ mK) M dA₀ dB₀ hdA₀ hdB₀ z z false
            (qaePostQftVec mK hM (R x y) z)).ofLp (a, ch, b) = 0 := fun z ↦ by
          dsimp [embedQaeM, embedQaeSlice, qaeBobEquiv]
          split_ifs with h1 h2
          · exact absurd ⟨hpS, h2.2.2.1, h2.2.2.2⟩ hcond
          · rfl
          · rfl
        simp [Finset.sum_eq_zero fun z _ ↦ hz0 z]
      · simp only [hpS, ite_false, Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp_rw [Fintype.sum_prod_type, hsum_a]
  rw [Fintype.sum_bool]
  simp only [Bool.true_eq_false, false_and, and_false, ↓reduceIte, Finset.sum_const_zero,
    zero_add]
  rw [← Equiv.sum_comp (qaeBobEquiv (2 ^ mK) dB₀)]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single ⟨0, hdB₀⟩]
  · simp only [and_true, Finset.sum_ite_mem, Finset.univ_inter]
  · intro b₀ _ hb₀; simp [hb₀]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem qaeProtocol_acceptProb_add_compl {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hmK : 1 ≤ mK) (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (R : X → Y → Fin M → Bool)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (hOracle : ∀ (x : X) (y : Y) (ctrl : Bool) (j : Fin M),
      stepsUnitary x y oracleSteps
          (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
        (if ctrl = true ∧ R x y j = true then (-1 : ℂ) else 1) •
          ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))
    (S : Finset (Fin (2 ^ mK))) (x : X) (y : Y) :
    (qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps S).acceptProb x y +
      (qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps Sᶜ).acceptProb x y = 1 := by
  rw [qaeProtocol_acceptProb_eq mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ R oracleSteps hOracle S x y,
    qaeProtocol_acceptProb_eq mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ R oracleSteps hOracle Sᶜ x y,
    Finset.sum_add_sum_compl]
  have huniv :
      (qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps univ).acceptProb x y = 1 := by
    classical
    let P := qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps univ
    have hacc : ∀ q : Bool × Fin P.dB, q ∈ P.accept y := by
      change ∀ q : Bool × Fin (2 ^ mK * dB₀), q ∈ univ.filter fun (_, b) ↦
        ((qaeBobEquiv (2 ^ mK) dB₀).symm b).1 ∈ (univ : Finset (Fin (2 ^ mK)))
      intro _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    have hfilt : (univ.filter fun p : Fin P.dA × Bool × Fin P.dB ↦ (p.2.1, p.2.2) ∈ P.accept y) =
        univ := by ext p; simp [hacc]
    change P.acceptProb x y = 1
    rw [QuantumProtocol.acceptProb_def, hfilt, measureProb_univ,
      QuantumProtocol.norm_finalState, one_pow]
  rw [← huniv, qaeProtocol_acceptProb_eq mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ R oracleSteps hOracle
    univ x y]

theorem qaeProtocol_error_sqrt_le {X Y : Type*} (mK M dA₀ dB₀ : ℕ)
    (hmK : 1 ≤ mK) (hM : 0 < M) (hdA₀ : 0 < dA₀) (hdB₀ : 0 < dB₀)
    (R : X → Y → Fin M → Bool)
    (oracleSteps : List (QuantumStep X Y (2 * (M * dA₀)) dB₀))
    (hOracle : ∀ (x : X) (y : Y) (ctrl : Bool) (j : Fin M),
      stepsUnitary x y oracleSteps
          (ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩)) =
        (if ctrl = true ∧ R x y j = true then (-1 : ℂ) else 1) •
          ketBasis (aliceBaseEquiv M dA₀ (ctrl, j, ⟨0, hdA₀⟩), false, ⟨0, hdB₀⟩))
    (T : Finset (Fin (2 ^ mK))) (x : X) (y : Y)
    (hT : ∀ z ∈ T, 32 / ((2 ^ mK : ℕ) : ℝ) <
      abs (|Real.sin (Real.pi * (z.val : ℝ) / (2 ^ mK : ℕ))| -
        Real.sqrt ((#(univ.filter fun j : Fin M ↦ R x y j = true) : ℝ) / M))) :
    (qaeProtocol mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ oracleSteps T).acceptProb x y ≤ 1 / 14 := by
  rw [qaeProtocol_acceptProb_eq mK M dA₀ dB₀ hmK hM hdA₀ hdB₀ R oracleSteps hOracle T x y]
  let K : ℕ := 2 ^ mK
  have hK : 0 < K := Nat.pow_pos (by omega)
  let c : ℕ := #(univ.filter fun j : Fin M ↦ R x y j = true)
  let p : ℝ := (c : ℝ) / M
  have hc_le : c ≤ M := (card_le_univ _).trans_eq (card_fin M)
  let S0 := reflectionUnitary (uniformFinVec M) (norm_uniformFinVec hM)
  let G := S0.toLinearMap ∘ₗ (oracleM (R x y)).toLinearMap
  have hnorm_u : ‖uniformFinVec M‖ = 1 := norm_uniformFinVec hM
  have huu : inner ℂ (uniformFinVec M) (uniformFinVec M) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm_u]; norm_num
  by_cases hc0 : c = 0
  · have hfalse : ∀ j : Fin M, R x y j = false := fun j ↦ by
      by_contra hnt
      have hj : j ∈ univ.filter fun j' : Fin M ↦ R x y j' = true := by
        simp [mem_filter, Bool.eq_true_of_not_eq_false hnt]
      rw [card_eq_zero.mp hc0] at hj; exact notMem_empty j hj
    have hO_id : oracleM (R x y) (uniformFinVec M) = uniformFinVec M := by
      ext j; simp [oracleM, phaseUnitary_apply, hfalse j]
    have hS_id : S0 (uniformFinVec M) = uniformFinVec M := by
      change ((2 : ℂ) * inner ℂ (uniformFinVec M) (uniformFinVec M)) • uniformFinVec M -
        uniformFinVec M = uniformFinVec M; rw [huu]; module
    have hpow : ∀ k : ℕ, (G ^ k) (uniformFinVec M) = uniformFinVec M := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.comp_apply]
        change S0 (oracleM (R x y) (uniformFinVec M)) = _; rw [hO_id, hS_id]
    have hterm0 : ∀ z ∈ T, ‖qaePostQftVec mK hM (R x y) z‖ ^ 2 = 0 := fun z hz ↦ by
      have hne0 : z.val ≠ 0 := fun h0 ↦ by
        have hlt := hT z hz
        change 32 / (K : ℝ) < abs (|Real.sin (Real.pi * (z.val : ℝ) / K)| - Real.sqrt p) at hlt
        simp [p, hc0, h0] at hlt; linarith [show (0 : ℝ) < 32 / (K : ℝ) by positivity]
      have hvec : qaePostQftVec mK hM (R x y) z = 0 := by
        unfold qaePostQftVec
        have hs := sum_fourier_mode hK 0 z.val hK z.isLt
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, one_mul,
          Ne.symm hne0, ↓reduceIte] at hs
        have hsum0 : (∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
            (z.val : ℂ) / (K : ℂ))) = 0 :=
          (Finset.sum_congr rfl fun k _ ↦ by congr 1; ring).trans hs
        have hsum_v : (∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
              (z.val : ℂ) / (K : ℂ)) • (((S0.toLinearMap ∘ₗ
                (oracleM (R x y)).toLinearMap) ^ k.val) (uniformFinVec M))) = 0 := by
          rw [Finset.sum_congr rfl fun k _ ↦ by rw [hpow k.val], ← Finset.sum_smul, hsum0,
            zero_smul]
        change (K : ℂ)⁻¹ • (∑ k : Fin K, _) = 0; rw [hsum_v, smul_zero]
      rw [hvec, norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_eq_zero hterm0]; norm_num
  · by_cases hcM : c = M
    · have hfull : (univ.filter fun j' : Fin M ↦ R x y j' = true) = univ :=
        Finset.eq_univ_of_card _ (hcM.trans (Fintype.card_fin M).symm)
      have htrue : ∀ j : Fin M, R x y j = true := fun j ↦ by
        have hj : j ∈ univ.filter fun j' : Fin M ↦ R x y j' = true := by
          rw [hfull]; exact mem_univ j
        exact (mem_filter.mp hj).2
      have hO_neg : oracleM (R x y) (uniformFinVec M) = -uniformFinVec M := by
        ext j; simp [oracleM, phaseUnitary_apply, htrue j]
      have hS_neg : S0 (-uniformFinVec M) = -uniformFinVec M := by
        change ((2 : ℂ) * inner ℂ (uniformFinVec M) (-uniformFinVec M)) • uniformFinVec M -
          (-uniformFinVec M) = -uniformFinVec M; rw [inner_neg_right, huu]; module
      have hpow : ∀ k : ℕ, (G ^ k) (uniformFinVec M) = (-1 : ℂ) ^ k • uniformFinVec M := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.comp_apply, map_smul, map_smul]
          change (-1 : ℂ) ^ k • S0 (oracleM (R x y) (uniformFinVec M)) = _
          rw [hO_neg, hS_neg, smul_neg, ← neg_smul, pow_succ', neg_one_mul]
      have hK_even : K = 2 * (K / 2) := by
        have h2 : 2 ∣ K := dvd_pow_self 2 (by omega : mK ≠ 0); omega
      have hterm0 : ∀ z ∈ T, ‖qaePostQftVec mK hM (R x y) z‖ ^ 2 = 0 := fun z hz ↦ by
        have hne_half : z.val ≠ K / 2 := fun hhalf ↦ by
          have hlt := hT z hz
          change 32 / (K : ℝ) < abs (|Real.sin (Real.pi * (z.val : ℝ) / K)| - Real.sqrt p) at hlt
          have harg : Real.pi * (z.val : ℝ) / K = Real.pi / 2 := by
            have hK2 : (K : ℝ) = 2 * ((K / 2 : ℕ) : ℝ) := by exact_mod_cast hK_even
            rw [hhalf, hK2]; field_simp [Nat.cast_ne_zero.mpr (by omega : K / 2 ≠ 0)]
          have hp1 : p = 1 := by dsimp [p]; rw [hcM, div_self (Nat.cast_ne_zero.mpr hM.ne')]
          rw [harg, Real.sin_pi_div_two, abs_one, hp1, Real.sqrt_one, sub_self, abs_zero] at hlt
          linarith [show (0 : ℝ) < 32 / (K : ℝ) by positivity]
        have hvec : qaePostQftVec mK hM (R x y) z = 0 := by
          unfold qaePostQftVec
          have hs := sum_fourier_mode hK (K / 2) z.val (by omega) z.isLt
          simp only [Ne.symm hne_half, ↓reduceIte] at hs
          have hneg1 : ∀ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
              (z.val : ℂ) / (K : ℂ)) * (-1 : ℂ) ^ k.val =
              Complex.exp (2 * Real.pi * Complex.I * ((K / 2 : ℕ) : ℂ) * (k.val : ℂ) / (K : ℂ)) *
                Complex.exp (-2 * Real.pi * Complex.I * (z.val : ℂ) * (k.val : ℂ) / (K : ℂ)) :=
            fun k ↦ by
              have hKh_c : ((K / 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hK2 : (K : ℂ) = 2 * ((K / 2 : ℕ) : ℂ) := by exact_mod_cast hK_even
              have harg : 2 * Real.pi * Complex.I * ((K / 2 : ℕ) : ℂ) * (k.val : ℂ) / (K : ℂ) =
                  (k.val : ℕ) * (Real.pi * Complex.I) := by rw [hK2]; field_simp [hKh_c]
              rw [show (-1 : ℂ) ^ k.val = Complex.exp (2 * Real.pi * Complex.I *
                ((K / 2 : ℕ) : ℂ) * (k.val : ℂ) / (K : ℂ)) by
                rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I], mul_comm (Complex.exp _)]
              congr 1; congr 1; ring
          have hsum_v : (∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                (z.val : ℂ) / (K : ℂ)) • (((S0.toLinearMap ∘ₗ
                  (oracleM (R x y)).toLinearMap) ^ k.val) (uniformFinVec M))) = 0 := by
            rw [Finset.sum_congr rfl fun k _ ↦ by rw [hpow k.val, smul_smul], ← Finset.sum_smul]
            simp_rw [hneg1]; rw [hs, zero_smul]
          change (K : ℂ)⁻¹ • (∑ k : Fin K, _) = 0; rw [hsum_v, smul_zero]
        rw [hvec, norm_zero, zero_pow two_ne_zero]
      rw [Finset.sum_eq_zero hterm0]; norm_num
    · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
      have hmc_pos : 0 < M - c := by omega
      let u₀ : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 fun j ↦
        if R x y j = false then ((Real.sqrt (M - c : ℕ) : ℝ)⁻¹ : ℂ) else 0
      let u₁ : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 fun j ↦
        if R x y j = true then ((Real.sqrt c : ℝ)⁻¹ : ℂ) else 0
      have hcard_f : #(univ.filter fun j : Fin M ↦ R x y j = false) = M - c := by
        have hcpl : (univ.filter fun j : Fin M ↦ R x y j = false) =
            (univ.filter fun j : Fin M ↦ R x y j = true)ᶜ := by
          ext j; cases hR : R x y j <;> simp [hR]
        rw [hcpl, Finset.card_compl, Fintype.card_fin]
      have hu₀ : ‖u₀‖ = 1 := by
        have hsq : ‖u₀‖ ^ 2 = 1 := by
          have hpos : (0 : ℝ) < (M - c : ℕ) := Nat.cast_pos.mpr hmc_pos
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ j : Fin M, ‖u₀.ofLp j‖ ^ 2 =
              if R x y j = false then ((M - c : ℕ) : ℝ)⁻¹ else 0 := fun j ↦ by
            cases hR : R x y j <;> simp [u₀, hR, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]
          simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard_f]
          field_simp [hpos.ne']
        nlinarith [norm_nonneg u₀]
      have hu₁ : ‖u₁‖ = 1 := by
        have hsq : ‖u₁‖ ^ 2 = 1 := by
          have hpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc_pos
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ j : Fin M, ‖u₁.ofLp j‖ ^ 2 =
              if R x y j = true then (c : ℝ)⁻¹ else 0 := fun j ↦ by
            cases hR : R x y j <;> simp [u₁, hR, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hpos.le]
          simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          change (c : ℝ) * (c : ℝ)⁻¹ = 1; field_simp [hpos.ne']
        nlinarith [norm_nonneg u₁]
      have horth : inner ℂ u₀ u₁ = 0 := by
        rw [PiLp.inner_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        cases hR : R x y j <;> simp [u₀, u₁, hR]
      set θ : ℝ := Real.arcsin (Real.sqrt p)
      have hp0 : 0 ≤ p := by positivity
      have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hc_le) (by positivity)
      have hsqp0 : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
      have hsqp1 : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
      have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hsqp0
      have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have hsinθ : Real.sin θ = Real.sqrt p := Real.sin_arcsin (by linarith) hsqp1
      have hcosθ : Real.cos θ = Real.sqrt (1 - p) := by rw [Real.cos_arcsin, Real.sq_sqrt hp0]
      have hpsi0_eq : (Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁ = uniformFinVec M := by
        have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
        have hmc_eq : (1 - p) = ((M - c : ℕ) : ℝ) / M := by
          rw [Nat.cast_sub hc_le]; dsimp [p]; field_simp [hM_pos.ne']
        ext j; cases hR : R x y j
        · simp only [u₀, u₁, uniformFinVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.toLp_apply, hR, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
          rw [hcosθ, hmc_eq, Real.sqrt_div (Nat.cast_nonneg _)]; push_cast
          have hmc_ne : (Real.sqrt ((M - c : ℕ) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hmc_pos))
          field_simp [hmc_ne]
        · simp only [u₀, u₁, uniformFinVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.toLp_apply, hR, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_add]
          rw [hsinθ]; dsimp [p]; rw [Real.sqrt_div (Nat.cast_nonneg _)]; push_cast
          have hc_ne : (Real.sqrt (c : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hc_pos))
          field_simp [hc_ne]
      have hO_u0 : oracleM (R x y) u₀ = u₀ := by
        ext j; cases hR : R x y j <;> simp [oracleM, phaseUnitary_apply, u₀, hR]
      have hO_u1 : oracleM (R x y) u₁ = -u₁ := by
        ext j; cases hR : R x y j <;> simp [oracleM, phaseUnitary_apply, u₁, hR]
      let O2d := reflectionUnitary u₀ hu₀
      have hO2d_0 : O2d u₀ = u₀ := by
        have hu00 : inner ℂ u₀ u₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu₀]; norm_num
        change ((2 : ℂ) * inner ℂ u₀ u₀) • u₀ - u₀ = u₀; rw [hu00]; module
      have hO2d_1 : O2d u₁ = -u₁ := by
        change ((2 : ℂ) * inner ℂ u₀ u₁) • u₀ - u₁ = -u₁; rw [horth]; module
      have hgrover : ∀ k : ℕ, (G ^ k) (uniformFinVec M) =
          (Real.cos ((2 * k + 1 : ℕ) * θ) : ℂ) • u₀ +
            (Real.sin ((2 * k + 1 : ℕ) * θ) : ℂ) • u₁ := fun k ↦ by
        have hnorm_ab : ‖(Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁‖ = 1 := by
          rw [hpsi0_eq]; exact hnorm_u
        let Sab := reflectionUnitary ((Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁) hnorm_ab
        have hS_eq : ∀ ψ : EuclideanSpace ℂ (Fin M), S0 ψ = Sab ψ := fun ψ ↦ by
          change ((2 : ℂ) * inner ℂ (uniformFinVec M) ψ) • uniformFinVec M - ψ =
            ((2 : ℂ) * inner ℂ ((Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁) ψ) •
              ((Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁) - ψ
          rw [hpsi0_eq]
        have hG_eq : (G ^ k) (uniformFinVec M) = ((Sab.toLinearMap ∘ₗ O2d.toLinearMap) ^ k)
              ((Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁) := by
          induction k with
          | zero => exact hpsi0_eq.symm
          | succ k ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.comp_apply,
              pow_succ', mul_apply_eq_comp, LinearMap.comp_apply]
            have hk_eq' : ((Sab.toLinearMap ∘ₗ O2d.toLinearMap) ^ k)
                ((Real.cos θ : ℂ) • u₀ + (Real.sin θ : ℂ) • u₁) =
                (Real.cos ((2 * k + 1 : ℕ) * θ) : ℂ) • u₀ +
                  (Real.sin ((2 * k + 1 : ℕ) * θ) : ℂ) • u₁ :=
              grover_pow_2d_subspace u₀ u₁ hu₀ hu₁ horth θ k
            rw [hk_eq']; change S0 (oracleM (R x y) _) = Sab (O2d _); rw [hS_eq]; congr 1
            simp only [map_add, map_smul, hO_u0, hO_u1, hO2d_0, hO2d_1]
        exact hG_eq.trans (grover_pow_2d_subspace u₀ u₁ hu₀ hu₁ horth θ k)
      have hnorm_fejer : ∀ z : Fin K, ‖qaePostQftVec mK hM (R x y) z‖ ^ 2 =
          (1 / 2 : ℝ) * (fejerProb K (K * θ / Real.pi) z + fejerProb K (-K * θ / Real.pi) z) := by
        intro z
        let α := (K : ℂ)⁻¹ * ∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
          (z.val : ℂ) / (K : ℂ)) * (Real.cos ((2 * k.val + 1 : ℕ) * θ) : ℂ)
        let β := (K : ℂ)⁻¹ * ∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
          (z.val : ℂ) / (K : ℂ)) * (Real.sin ((2 * k.val + 1 : ℕ) * θ) : ℂ)
        have hdecomp : qaePostQftVec mK hM (R x y) z = α • u₀ + β • u₁ := by
          unfold qaePostQftVec
          change (K : ℂ)⁻¹ • ∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
              (z.val : ℂ) / (K : ℂ)) • (((S0.toLinearMap ∘ₗ
                (oracleM (R x y)).toLinearMap) ^ k.val) (uniformFinVec M)) = α • u₀ + β • u₁
          have hsum_v : (∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                (z.val : ℂ) / (K : ℂ)) • (((S0.toLinearMap ∘ₗ
                  (oracleM (R x y)).toLinearMap) ^ k.val) (uniformFinVec M))) =
              (∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                (z.val : ℂ) / (K : ℂ)) * (Real.cos ((2 * k.val + 1 : ℕ) * θ) : ℂ)) • u₀ +
              (∑ k : Fin K, Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) *
                (z.val : ℂ) / (K : ℂ)) * (Real.sin ((2 * k.val + 1 : ℕ) * θ) : ℂ)) • u₁ := by
            rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show ((S0.toLinearMap ∘ₗ (oracleM (R x y)).toLinearMap) ^ k.val)
              (uniformFinVec M) = (Real.cos ((2 * k.val + 1 : ℕ) * θ) : ℂ) • u₀ +
                (Real.sin ((2 * k.val + 1 : ℕ) * θ) : ℂ) • u₁ from hgrover k.val,
              smul_add, smul_smul, smul_smul]
          rw [hsum_v, smul_add, smul_smul, smul_smul]
        rw [hdecomp, norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, hu₀, hu₁, mul_one, mul_one,
          inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero, RCLike.zero_re,
          mul_zero, add_zero]
        exact qae_2d_prob_eq_fejer_avg K hK θ z
      simp_rw [hnorm_fejer]
      have hsub : T ⊆ univ.filter fun z : Fin K ↦
          32 / (K : ℝ) < abs (|Real.sin (Real.pi * (z.val : ℝ) / K)| - Real.sin θ) := by
        intro z hz; rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
        dsimp only [K, p] at *; simpa [hsinθ] using hT z hz
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦
        mul_nonneg (by norm_num)
          (add_nonneg (fejerProb_nonneg _ _ _) (fejerProb_nonneg _ _ _)))).trans
        (qae_tail_abs_sin_le K hK θ hθ0 hθpi)

end Papers.lipics_stacs_2024_39
