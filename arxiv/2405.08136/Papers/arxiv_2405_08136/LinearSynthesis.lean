module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08136.BasisMovers
public import Papers.arxiv_2405_08136.CircuitConstructions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Size `O(n + 1)` Synthesis of `genSet (3 ^ n)` over `G_1` (arXiv:2405.08136)

This module proves `genSet_representable_G1_linear`: every element `U ∈ genSet (3 ^ n)` is
representable over `G_1` using `2` fresh ancillae and `O(n + 1)` gates via compute-act-uncompute
with the linear-size multi-controlled `X` gate (`multiCtrlX_linear_G1`) and linear basis-state
movers (`single_mover_linear`, `pair_mover_linear`, `triple_mover_linear`).
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

private theorem ite_of_true' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private theorem ite_of_false' {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private def snocZ {m : ℕ} (u : Fin m → ZMod 3) (a : ZMod 3) : Fin (m + 1) → ZMod 3 :=
  Fin.snoc (α := fun _ ↦ ZMod 3) u a

private theorem snocZ_castSucc {m : ℕ} (u : Fin m → ZMod 3) (a : ZMod 3) (j : Fin m) :
    snocZ u a (Fin.castSucc j) = u j :=
  Fin.snoc_castSucc (α := fun _ ↦ ZMod 3) a u j

private theorem snocZ_last {m : ℕ} (u : Fin m → ZMod 3) (a : ZMod 3) :
    snocZ u a (Fin.last m) = a :=
  Fin.snoc_last (α := fun _ ↦ ZMod 3) a u

private theorem sum_fixed_prefix (m : ℕ) (x : Fin (m + 1) → ZMod 3)
    (f : (Fin (m + 1) → ZMod 3) → ℂ)
    (hf : ∀ z, (¬ ∀ j : Fin m, x (Fin.castSucc j) = z (Fin.castSucc j)) → f z = 0) :
    ∑ z : Fin (m + 1) → ZMod 3, f z =
      ∑ t : Fin 1 → ZMod 3, f (snocZ (fun j : Fin m ↦ x (Fin.castSucc j)) (t 0)) := by
  let emb : (Fin 1 → ZMod 3) → (Fin (m + 1) → ZMod 3) :=
    fun t ↦ snocZ (fun j : Fin m ↦ x (Fin.castSucc j)) (t 0)
  have hinj : Function.Injective emb := fun t₁ t₂ h ↦ funext fun i ↦ by
    fin_cases i
    have hlast := congrFun h (Fin.last m)
    simpa [emb, snocZ_last] using hlast
  have hsub : ∑ z : Fin (m + 1) → ZMod 3, f z = ∑ z ∈ Finset.univ.image emb, f z := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ hf z fun hpref ↦ hz ?_
    refine Finset.mem_image.mpr ⟨fun _ ↦ z (Fin.last m), Finset.mem_univ _, ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [emb, snocZ_last]
    · simp [emb, snocZ_castSucc, hpref j]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

/-! ### Linear `O(n + 1)`-Gate Representation of `genSet (3 ^ n)` with 2 Fresh Ancillae -/

/-- Helper: trit-vector `mulVec` criterion for `CircuitRepresentsFresh C (ofTritMatrix M)`. -/
private theorem circuitRepresentsFresh_of_tritMulVec {n a : ℕ} {C : QutritCircuit (n + a)}
    {M : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ}
    (h : ∀ v : (Fin n → ZMod 3) → ℂ,
      QutritCircuit.matrix C *ᵥ
        (fun z : Fin (n + a) → ZMod 3 ↦
          if ∀ j : Fin a, z (Fin.natAdd n j) = 0 then
            v (fun i ↦ z (Fin.castAddEmb a i))
          else 0) =
      fun z : Fin (n + a) → ZMod 3 ↦
        if ∀ j : Fin a, z (Fin.natAdd n j) = 0 then
          (M *ᵥ v) (fun i ↦ z (Fin.castAddEmb a i))
        else 0) :
    CircuitRepresentsFresh C (ofTritMatrix M) := by
  rw [circuitRepresentsFresh_iff, toTritMatrix_ofTritMatrix]
  intro x w y
  have h1 := congrFun (h (Pi.single (M := fun _ ↦ ℂ) y 1)) (Fin.append x w)
  have hvec : (fun z : Fin (n + a) → ZMod 3 ↦
      if ∀ j : Fin a, z (Fin.natAdd n j) = 0 then
        Pi.single (M := fun _ ↦ ℂ) y (1 : ℂ) (fun i ↦ z (Fin.castAddEmb a i))
      else 0) = Pi.single (M := fun _ ↦ ℂ) (Fin.append y (fun _ ↦ 0)) (1 : ℂ) := by
    ext z
    by_cases hz : z = Fin.append y (fun _ ↦ 0)
    · subst hz
      have h0 : ∀ j : Fin a, Fin.append y (fun _ : Fin a ↦ (0 : ZMod 3)) (Fin.natAdd n j) = 0 :=
        fun j ↦ Fin.append_right y _ j
      have hy : (fun i : Fin n ↦
          Fin.append y (fun _ : Fin a ↦ (0 : ZMod 3)) (Fin.castAddEmb a i)) = y :=
        funext fun i ↦ Fin.append_left y _ i
      rw [ite_of_true' h0, hy, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hz]
      split_ifs with h0
      · have hne : (fun i : Fin n ↦ z (Fin.castAddEmb a i)) ≠ y := fun hy ↦ hz <|
          funext fun k ↦ Fin.addCases
            (fun i ↦ by
              have := congrFun hy i
              simpa [Fin.castAddEmb_apply, Fin.append_left] using this)
            (fun j ↦ by simpa [Fin.append_right] using h0 j) k
        rw [Pi.single_eq_of_ne hne]
      · rfl
  rw [hvec] at h1
  have hlhs : (QutritCircuit.matrix C *ᵥ Pi.single (M := fun _ ↦ ℂ) (Fin.append y (fun _ ↦ 0)) 1)
      (Fin.append x w) = QutritCircuit.matrix C (Fin.append x w) (Fin.append y (fun _ ↦ 0)) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (Fin.append y (fun _ ↦ 0))]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrhs_mv : (M *ᵥ Pi.single (M := fun _ ↦ ℂ) y 1) x = M x y := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
    · simp
    · intro k _ hk; simp [hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hleft : (fun i : Fin n ↦ Fin.append x w (Fin.castAddEmb a i)) = x :=
    funext fun i ↦ Fin.append_left x w i
  have hiff : (∀ j : Fin a, Fin.append x w (Fin.natAdd n j) = 0) ↔ w = fun _ ↦ 0 := by
    constructor
    · intro ha; ext j; simpa [Fin.append_right] using ha j
    · intro hw j; rw [hw, Fin.append_right]
  rw [hlhs, hleft, hrhs_mv] at h1
  by_cases hw : w = fun _ ↦ 0
  · rw [ite_of_true' (hiff.mpr hw)] at h1; rw [h1, ite_of_true' hw]
  · rw [ite_of_false' (mt hiff.mp hw)] at h1; rw [h1, ite_of_false' hw]

/-- Helper: fresh-ancilla conjugation by a `{X, C_{|0⟩} X}` mover on `n + 2` wires (`n ≥ 1`). -/
private theorem circuitRepresentsFresh_conj_perm {n : ℕ}
    {M : Matrix (Fin n → ZMod 3) (Fin n → ZMod 3) ℂ}
    {C : QutritCircuit (n + 2)} (hC : CircuitRepresentsFresh C (ofTritMatrix M))
    {Cσ Cσi : QutritCircuit (n + 2)} {σ : Equiv.Perm (Fin n → ZMod 3)}
    (h1 : QutritCircuit.matrix Cσ =
      placeQutrit (permGate σ : Matrix (Fin n → ZMod 3) _ ℂ) (Fin.castAddEmb 2))
    (h2 : QutritCircuit.matrix Cσi =
      placeQutrit (permGate σ⁻¹ : Matrix (Fin n → ZMod 3) _ ℂ) (Fin.castAddEmb 2)) :
    CircuitRepresentsFresh (Cσi ++ C ++ Cσ)
      (ofTritMatrix ((permGate σ⁻¹ : Matrix _ _ ℂ) * M * (permGate σ : Matrix _ _ ℂ))) := by
  have h1r : CircuitRepresentsFresh Cσ
      (ofTritMatrix (permGate σ : Matrix (Fin n → ZMod 3) _ ℂ)) :=
    (circuitRepresentsBorrowed_iff.mpr (by rw [toTritMatrix_ofTritMatrix, h1])).toFresh
  have h2r : CircuitRepresentsFresh Cσi
      (ofTritMatrix (permGate σ⁻¹ : Matrix (Fin n → ZMod 3) _ ℂ)) :=
    (circuitRepresentsBorrowed_iff.mpr (by rw [toTritMatrix_ofTritMatrix, h2])).toFresh
  have hmul := (h2r.mul hC).mul h1r
  simpa only [ofTritMatrix_mul] using hmul

/-- Helper: compute-act-uncompute with `C^n_{|2…2⟩}(X)` into fresh ancilla `b = n` (borrowing
`a = n + 1`) applies any 1-qutrit phase `c` on `topState2 n` in `O(n + 1)` gates. -/
private theorem compute_act_uncompute_phase {n : ℕ} (hn : 1 ≤ n) (c : ℂ)
    {Cmcx : QutritCircuit ((n + 1) + 1)}
    (hCmcx : CircuitRepresentsBorrowed Cmcx
      (ofTritMatrix (gateMultiCtrlX n : Matrix (Fin (n + 1) → ZMod 3) _ ℂ)))
    {Cph : QutritCircuit (1 + 2)}
    (hCph : CircuitRepresentsBorrowed Cph
      (ofTritMatrix (Matrix.diagonal (fun u : Fin 1 → ZMod 3 ↦ if u 0 = 1 then c else 1)))) :
    let wph : Fin 3 ↪ Fin (n + 2) :=
      wire3 ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ⟨0, by omega⟩
        (by intro h; have := Fin.mk.inj h; omega)
        (by intro h; have := Fin.mk.inj h; omega)
        (by intro h; have := Fin.mk.inj h; omega)
    CircuitRepresentsFresh (n := n) (a := 2)
      (Cmcx ++ Cmcx ++ QutritCircuit.mapWires wph Cph ++ Cmcx)
      (ofTritMatrix (phase1LevelMat n c)) := by
  intro wph
  have hmcx_m := circuitRepresentsBorrowed_iff.mp hCmcx
  rw [toTritMatrix_ofTritMatrix, gateMultiCtrlX, placeQutrit_permGate] at hmcx_m
  let σmcx : Equiv.Perm (Fin (n + 2) → ZMod 3) := liftPerm (permMultiCtrlX n) (Fin.castAddEmb 1)
  have hph_m : QutritCircuit.matrix (QutritCircuit.mapWires wph Cph) =
      Matrix.diagonal (fun z : Fin (n + 2) → ZMod 3 ↦ if z ⟨n, by omega⟩ = 1 then c else 1) := by
    rw [hCph.matrix_mapWires wph, toTritMatrix_ofTritMatrix]
    ext u v
    have hcomp : (Fin.castAddEmb 2 : Fin 1 ↪ Fin 3).trans wph = wire1 ⟨n, by omega⟩ := by
      ext a; fin_cases a; rfl
    rw [hcomp]
    simp only [placeQutrit_apply, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; rw [ite_of_true' (fun _ _ ↦ rfl), ite_of_true' rfl, ite_of_true' rfl]; rfl
    · rw [ite_of_false' huv]
      by_cases hc : ∀ i : Fin (n + 2),
          (∀ a : Fin 1, wire1 ⟨n, by omega⟩ a ≠ i) → u i = v i
      · have hne : u ∘ wire1 ⟨n, by omega⟩ ≠ v ∘ wire1 ⟨n, by omega⟩ := fun h ↦
          huv (funext fun i ↦ by
            by_cases hi : i = ⟨n, by omega⟩
            · subst hi; exact congrFun h 0
            · exact hc i fun a ha ↦ hi (by have := congrArg Fin.val ha; exact Fin.ext this.symm))
        rw [ite_of_true' hc, ite_of_false' hne]
      · rw [ite_of_false' hc]
  apply circuitRepresentsFresh_of_tritMulVec (n := n) (a := 2)
  intro v
  have hσ_eval : ∀ (z : Fin (n + 2) → ZMod 3) (k : Fin (n + 2)),
      σmcx z k = if k.1 = n then
        z k + if ∀ j : Fin n, z ⟨j.1, by omega⟩ = 2 then 1 else 0
      else z k := fun z k ↦ by
    by_cases hk : k.1 = n
    · rw [ite_of_true' hk]
      have hk' : k = Fin.castAddEmb 1 (Fin.last n) := Fin.ext (by simp [hk])
      rw [hk']
      have hc := congrFun (liftPerm_comp (permMultiCtrlX n) (Fin.castAddEmb 1) z) (Fin.last n)
      rw [Function.comp_apply] at hc; rw [hc]
      simp only [permMultiCtrlX_apply, ↓reduceIte, Function.comp_apply,
        Fin.castAddEmb_apply]
      have hiff : (∀ j : Fin n, z (Fin.castAdd 1 (Fin.castSucc j)) = 2) ↔
          ∀ j : Fin n, z ⟨j.1, by omega⟩ = 2 :=
        forall_congr' fun j ↦ by
          have : Fin.castAdd 1 (Fin.castSucc j) = (⟨j.1, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
          rw [this]
      simp only [hiff]
    · by_cases hk1 : k.1 = n + 1
      · rw [ite_of_false' hk]
        exact liftPerm_not_mem _ _ z fun a ha ↦ by have := congrArg Fin.val ha; simp at this; omega
      · have hk' : k = Fin.castAddEmb 1 ⟨k.1, by omega⟩ := Fin.ext rfl
        rw [ite_of_false' hk, hk']
        have hc := congrFun (liftPerm_comp (permMultiCtrlX n) (Fin.castAddEmb 1) z) ⟨k.1, by omega⟩
        rw [Function.comp_apply] at hc; rw [hc]
        simp [permMultiCtrlX_apply, show (⟨k.1, by omega⟩ : Fin (n + 1)) ≠ Fin.last n by
          intro h; have := congrArg Fin.val h; simp at this; omega]
  have hP3 : σmcx * σmcx * σmcx = 1 := by
    ext z k; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    have hpref : ∀ u : Fin (n + 2) → ZMod 3,
        (∀ j : Fin n, u ⟨j.1, by omega⟩ = z ⟨j.1, by omega⟩) →
          (∀ j : Fin n, σmcx u ⟨j.1, by omega⟩ = z ⟨j.1, by omega⟩) := fun u hu j ↦ by
      rw [hσ_eval, ite_of_false' (by change j.1 ≠ n; omega)]; exact hu j
    have h1 := hpref z (fun _ ↦ rfl)
    have h2 := hpref (σmcx z) h1
    by_cases hk : k.1 = n
    · rw [hσ_eval, hσ_eval, hσ_eval]
      simp only [hk, ↓reduceIte, h1, h2]
      by_cases hcond : ∀ j : Fin n, z ⟨j.1, by omega⟩ = 2
      · rw [ite_of_true' hcond]
        rw [show z k + 1 + 1 + 1 = z k + (3 : ZMod 3) by ring,
          show (3 : ZMod 3) = 0 by decide, add_zero]
      · rw [ite_of_false' hcond]
        simp only [add_zero]
    · rw [hσ_eval, hσ_eval, hσ_eval]; simp only [hk, ↓reduceIte]
  have hperm_mulVec : ∀ (τ : Equiv.Perm (Fin (n + 2) → ZMod 3)) (w : (Fin (n + 2) → ZMod 3) → ℂ) z,
      ((permGate τ : Matrix _ _ ℂ) *ᵥ w) z = w (τ⁻¹ z) := fun τ w z ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (τ⁻¹ z)]
    · rw [permGate_apply, ite_of_true' (perm_apply_inv_self τ z).symm, one_mul]
    · intro y _ hy; rw [permGate_apply, ite_of_false' (fun h ↦ hy (by rw [h, perm_inv_apply_self])),
        zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdiag_mulVec : ∀ (f : (Fin (n + 2) → ZMod 3) → ℂ) (w : (Fin (n + 2) → ZMod 3) → ℂ) z,
      (Matrix.diagonal f *ᵥ w) z = f z * w z := fun f w z ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single z]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ z) h
  ext z
  simp only [QutritCircuit.matrix_append, hmcx_m, hph_m, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec]
  rw [hperm_mulVec, hperm_mulVec, hdiag_mulVec, hperm_mulVec]
  have hinv_eq : σmcx⁻¹ (σmcx⁻¹ (σmcx⁻¹ z)) = z := by
    have : σmcx⁻¹ * σmcx⁻¹ * σmcx⁻¹ = 1 := by
      have := congrArg Inv.inv hP3; simpa [mul_assoc] using this
    have h := congrFun (congrArg Equiv.toFun this) z
    simpa [Equiv.Perm.mul_apply] using h
  rw [hinv_eq]
  have hinv2 : σmcx⁻¹ (σmcx⁻¹ z) = σmcx z := by
    have h : (σmcx * σmcx * σmcx)⁻¹ = 1 := by rw [hP3, inv_one]
    have h' : σmcx⁻¹ * σmcx⁻¹ = σmcx := by
      calc σmcx⁻¹ * σmcx⁻¹ = (σmcx⁻¹ * σmcx⁻¹ * σmcx⁻¹) * σmcx := by simp [mul_assoc]
        _ = 1 * σmcx := by simpa [mul_assoc] using congrArg (· * σmcx) h
        _ = σmcx := one_mul _
    simpa [Equiv.Perm.mul_apply] using congrFun (congrArg Equiv.toFun h') z
  rw [hinv2]
  -- Evaluate RHS = `(phase1LevelMat n c *ᵥ v) (prefix z) * [suffix z = 0]`
  have hrhs : (Matrix.mulVec (phase1LevelMat n c) v (fun i ↦ z (Fin.castAddEmb 2 i))) =
      (if (fun i : Fin n ↦ z (Fin.castAddEmb 2 i)) = topState2 n then c else 1) *
        v (fun i ↦ z (Fin.castAddEmb 2 i)) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun i ↦ z (Fin.castAddEmb 2 i))]
    · rw [phase1LevelMat_apply, ite_of_true' rfl]
    · intro y _ hy; rw [phase1LevelMat_apply, ite_of_false' (Ne.symm hy), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hanc : ∀ j : Fin 2, z (Fin.natAdd n j) = 0
  · have hzn : z ⟨n, by omega⟩ = 0 := hanc 0
    have hσn : σmcx z ⟨n, by omega⟩ = if ∀ j : Fin n, z ⟨j.1, by omega⟩ = 2 then 1 else 0 := by
      rw [hσ_eval, ite_of_true' rfl, hzn, zero_add]
    have hcond : (σmcx z ⟨n, by omega⟩ = 1) ↔
        (fun i : Fin n ↦ z (Fin.castAddEmb 2 i)) = topState2 n := by
      rw [hσn]; constructor
      · intro h; funext i
        by_contra hne
        have hnot : ¬ ∀ j : Fin n, z ⟨j.1, by omega⟩ = 2 := fun hall ↦ hne (hall i)
        rw [ite_of_false' hnot] at h; revert h; decide
      · intro h; have hall : ∀ j : Fin n, z ⟨j.1, by omega⟩ = 2 := fun j ↦ congrFun h j
        rw [ite_of_true' hall]
    simp only [hanc, forall_const, ↓reduceIte, hrhs, hcond]
  · simp only [hanc, ↓reduceIte, mul_zero]

/-- Helper: compute-act-uncompute with `C^m_{|2…2⟩}(X)` into fresh ancilla `b = m + 1` (borrowing
`a = m + 2`) applies `ctrlMat m U` (for `U ∈ {gateP12, gateH}`) in `O(m + 2)` gates. -/
private theorem compute_act_uncompute_ctrl {m : ℕ} (_hm : 1 ≤ m)
    (U : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
    {Cmcx : QutritCircuit ((m + 1) + 1)}
    (hCmcx : CircuitRepresentsBorrowed Cmcx
      (ofTritMatrix (gateMultiCtrlX m : Matrix (Fin (m + 1) → ZMod 3) _ ℂ)))
    {CcU : QutritCircuit (2 + 1)}
    (hCcU : CircuitRepresentsBorrowed CcU
      (ofTritMatrix (Matrix.of fun (x y : Fin 2 → ZMod 3) ↦
        if x 0 = y 0 then
          if x 0 = 1 then U (fun _ ↦ x 1) (fun _ ↦ y 1) else if x 1 = y 1 then 1 else 0
        else 0))) :
    let wmcx : Fin ((m + 1) + 1) ↪ Fin ((m + 1) + 2) :=
      { toFun := fun i ↦
          if h1 : i.1 < m then ⟨i.1, by omega⟩
          else if i.1 = m then ⟨m + 1, by omega⟩
          else ⟨m + 2, by omega⟩
        inj' := fun i j hij ↦ by
          dsimp at hij
          split_ifs at hij <;> (have := Fin.mk.inj hij; exact Fin.ext (by omega)) }
    let wcu : Fin 3 ↪ Fin ((m + 1) + 2) :=
      wire3 ⟨m + 1, by omega⟩ ⟨m, by omega⟩ ⟨m + 2, by omega⟩
        (by intro h; have := Fin.mk.inj h; omega)
        (by intro h; have := Fin.mk.inj h; omega)
        (by intro h; have := Fin.mk.inj h; omega)
    let Cmcx' := QutritCircuit.mapWires wmcx Cmcx
    CircuitRepresentsFresh (Cmcx' ++ Cmcx' ++ QutritCircuit.mapWires wcu CcU ++ Cmcx')
      (ofTritMatrix (ctrlMat m U)) := by
  intro wmcx wcu Cmcx'
  have hmcx_m : QutritCircuit.matrix Cmcx' =
      (permGate (liftPerm (permMultiCtrlX m) ((Fin.castAddEmb 1).trans wmcx)) :
        Matrix (Fin ((m + 1) + 2) → ZMod 3) _ ℂ) := by
    rw [hCmcx.matrix_mapWires wmcx, toTritMatrix_ofTritMatrix, gateMultiCtrlX, placeQutrit_permGate]
  let σmcx := liftPerm (permMultiCtrlX m) ((Fin.castAddEmb 1).trans wmcx)
  have hwmcx_val : ∀ i : Fin (m + 2), (wmcx i).1 =
      if i.1 < m then i.1 else if i.1 = m then m + 1 else m + 2 := fun i ↦ by
    change (if h1 : i.1 < m then (⟨i.1, _⟩ : Fin ((m + 1) + 2))
      else if h2 : i.1 = m then ⟨m + 1, _⟩ else ⟨m + 2, _⟩).1 = _
    split_ifs <;> rfl
  have hσ_eval : ∀ (z : Fin ((m + 1) + 2) → ZMod 3) (k : Fin ((m + 1) + 2)),
      σmcx z k = if k.1 = m + 1 then
        z k + if ∀ j : Fin m, z ⟨j.1, by omega⟩ = 2 then 1 else 0
      else z k := fun z k ↦ by
    by_cases hk : k.1 = m + 1
    · have hk' : ((Fin.castAddEmb 1).trans wmcx) (Fin.last m) = k := by
        apply Fin.ext; simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply,
          hwmcx_val, Fin.val_castAdd, Fin.val_last, lt_irrefl, ↓reduceIte]; omega
      have hc := congrFun (liftPerm_comp (permMultiCtrlX m) ((Fin.castAddEmb 1).trans wmcx) z)
        (Fin.last m)
      rw [Function.comp_apply, hk'] at hc; rw [hc]
      simp only [hk, ↓reduceIte, permMultiCtrlX_apply, Function.comp_apply, hk']
      have hiff : (∀ j : Fin m, z (((Fin.castAddEmb 1).trans wmcx) (Fin.castSucc j)) = 2) ↔
          ∀ j : Fin m, z ⟨j.1, by omega⟩ = 2 :=
        forall_congr' fun j ↦ by
          have hj : ((Fin.castAddEmb 1).trans wmcx) (Fin.castSucc j) = ⟨j.1, by omega⟩ := by
            apply Fin.ext; simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply,
              hwmcx_val, Fin.val_castAdd, Fin.val_castSucc, j.isLt, ↓reduceIte]
          rw [hj]
      rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    · rw [ite_of_false' hk]
      by_cases hk_lt : k.1 < m
      · have hk' : ((Fin.castAddEmb 1).trans wmcx) ⟨k.1, by omega⟩ = k := by
          apply Fin.ext; simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply,
            hwmcx_val, Fin.val_castAdd, hk_lt, ↓reduceIte]
        have hc := congrFun (liftPerm_comp (permMultiCtrlX m) ((Fin.castAddEmb 1).trans wmcx) z)
          ⟨k.1, by omega⟩
        rw [Function.comp_apply, hk'] at hc; rw [hc]
        simp only [permMultiCtrlX_apply,
          show (⟨k.1, by omega⟩ : Fin (m + 1)) ≠ Fin.last m by
            intro h; have := congrArg Fin.val h; simp at this; omega,
          ↓reduceIte, Function.comp_apply, hk']
      · exact liftPerm_not_mem _ _ z fun a ha ↦ by
          have hv := congrArg Fin.val ha
          simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply, hwmcx_val,
            Fin.val_castAdd] at hv
          have ha_lt : a.1 < m + 1 := a.isLt
          split_ifs at hv <;> omega
  have hP3 : σmcx * σmcx * σmcx = 1 := by
    ext z k; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    have hpref : ∀ u : Fin ((m + 1) + 2) → ZMod 3,
        (∀ j : Fin m, u ⟨j.1, by omega⟩ = z ⟨j.1, by omega⟩) →
          (∀ j : Fin m, σmcx u ⟨j.1, by omega⟩ = z ⟨j.1, by omega⟩) := fun u hu j ↦ by
      rw [hσ_eval, ite_of_false' (by change j.1 ≠ m + 1; omega)]; exact hu j
    have h1 := hpref z (fun _ ↦ rfl)
    have h2 := hpref (σmcx z) h1
    by_cases hk : k.1 = m + 1
    · rw [hσ_eval, hσ_eval, hσ_eval]
      simp only [hk, ↓reduceIte, h1, h2]
      by_cases hcond : ∀ j : Fin m, z ⟨j.1, by omega⟩ = 2
      · rw [ite_of_true' hcond]
        rw [show z k + 1 + 1 + 1 = z k + (3 : ZMod 3) by ring,
          show (3 : ZMod 3) = 0 by decide, add_zero]
      · rw [ite_of_false' hcond]
        simp only [add_zero]
    · rw [hσ_eval, hσ_eval, hσ_eval]; simp only [hk, ↓reduceIte]
  have hperm_mulVec : ∀ (τ : Equiv.Perm (Fin ((m + 1) + 2) → ZMod 3))
      (w : (Fin ((m + 1) + 2) → ZMod 3) → ℂ) z,
      ((permGate τ : Matrix _ _ ℂ) *ᵥ w) z = w (τ⁻¹ z) := fun τ w z ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (τ⁻¹ z)]
    · rw [permGate_apply, ite_of_true' (perm_apply_inv_self τ z).symm, one_mul]
    · intro y _ hy; rw [permGate_apply, ite_of_false' (fun h ↦ hy (by rw [h, perm_inv_apply_self])),
        zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinv_eq : ∀ z, σmcx⁻¹ (σmcx⁻¹ (σmcx⁻¹ z)) = z := fun z ↦ by
    have : σmcx⁻¹ * σmcx⁻¹ * σmcx⁻¹ = 1 := by
      have := congrArg Inv.inv hP3; simpa [mul_assoc] using this
    simpa [Equiv.Perm.mul_apply] using congrFun (congrArg Equiv.toFun this) z
  have hinv2 : ∀ z, σmcx⁻¹ (σmcx⁻¹ z) = σmcx z := fun z ↦ by
    have h : (σmcx * σmcx * σmcx)⁻¹ = 1 := by rw [hP3, inv_one]
    have h' : σmcx⁻¹ * σmcx⁻¹ = σmcx := by
      calc σmcx⁻¹ * σmcx⁻¹ = (σmcx⁻¹ * σmcx⁻¹ * σmcx⁻¹) * σmcx := by simp [mul_assoc]
        _ = 1 * σmcx := by simpa [mul_assoc] using congrArg (· * σmcx) h
        _ = σmcx := one_mul _
    simpa [Equiv.Perm.mul_apply] using congrFun (congrArg Equiv.toFun h') z
  have hcU_mulVec : ∀ (w : (Fin ((m + 1) + 2) → ZMod 3) → ℂ) (z : Fin ((m + 1) + 2) → ZMod 3),
      (QutritCircuit.matrix (QutritCircuit.mapWires wcu CcU) *ᵥ w) z =
        if z ⟨m + 1, by omega⟩ = 1 then
          ∑ t : Fin 1 → ZMod 3, U (fun _ ↦ z ⟨m, by omega⟩) t *
            w (Function.update z ⟨m, by omega⟩ (t 0))
        else w z := fun w z ↦ by
    rw [hCcU.matrix_mapWires wcu, toTritMatrix_ofTritMatrix, Matrix.mulVec, dotProduct]
    let w2 : Fin 2 ↪ Fin ((m + 1) + 2) :=
      wire2 ⟨m + 1, by omega⟩ ⟨m, by omega⟩ (by intro h; have := Fin.mk.inj h; omega)
    have hw2 : (Fin.castAddEmb 1 : Fin 2 ↪ Fin 3).trans wcu = w2 := by
      ext a; fin_cases a <;> rfl
    rw [hw2]
    let M0 : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ :=
      Matrix.of fun (a b : Fin 2 → ZMod 3) ↦
        if a 0 = b 0 then
          if a 0 = 1 then U (fun _ ↦ a 1) (fun _ ↦ b 1) else if a 1 = b 1 then 1 else 0
        else 0
    let emb : (Fin 1 → ZMod 3) → (Fin ((m + 1) + 2) → ZMod 3) :=
      fun t ↦ Function.update z ⟨m, by omega⟩ (t 0)
    have hinj : Function.Injective emb := fun t₁ t₂ h ↦ funext fun i ↦ by
      fin_cases i; have := congrFun h ⟨m, by omega⟩; simpa [emb] using this
    have hsub : ∑ y, placeQutrit M0 w2 z y * w y =
        ∑ y ∈ Finset.univ.image emb, placeQutrit M0 w2 z y * w y := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
      have hzero : placeQutrit M0 w2 z y = 0 := by
        rw [placeQutrit_apply]
        by_cases hc : ∀ i : Fin ((m + 1) + 2), (∀ a : Fin 2, w2 a ≠ i) → z i = y i
        · rw [ite_of_true' hc]; dsimp only [M0]; rw [Matrix.of_apply]
          by_cases h0 : z ⟨m + 1, by omega⟩ = y ⟨m + 1, by omega⟩
          · exfalso; apply hy
            refine Finset.mem_image.mpr
              ⟨fun _ ↦ y ⟨m, by omega⟩, Finset.mem_univ _, funext fun i ↦ ?_⟩
            by_cases him : i = ⟨m, by omega⟩
            · subst him; simp [emb]
            · simp only [emb, Function.update_of_ne him]
              by_cases him1 : i = ⟨m + 1, by omega⟩
              · subst him1; exact h0
              · exact hc i fun a ha ↦ by
                  fin_cases a
                  · exact him1 (by simpa [w2, wire2_apply] using ha.symm)
                  · exact him (by simpa [w2, wire2_apply] using ha.symm)
          · exact ite_of_false' h0
        · exact ite_of_false' hc
      rw [hzero, zero_mul]
    change ∑ y, placeQutrit M0 w2 z y * w y = _
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    have hterm : ∀ t : Fin 1 → ZMod 3,
        placeQutrit M0 w2 z (emb t) =
          if z ⟨m + 1, by omega⟩ = 1 then U (fun _ ↦ z ⟨m, by omega⟩) t
          else if z ⟨m, by omega⟩ = t 0 then 1 else 0 := fun t ↦ by
      rw [placeQutrit_apply]
      have hc : ∀ i : Fin ((m + 1) + 2), (∀ a : Fin 2, w2 a ≠ i) → z i = emb t i :=
        fun i hi ↦ by
          have him : i ≠ ⟨m, by omega⟩ := fun h ↦ hi 1 (by simp [w2, wire2_apply, h])
          simp [emb, him]
      rw [ite_of_true' hc]; dsimp only [M0]; rw [Matrix.of_apply]
      have hm1_ne : (⟨m + 1, by omega⟩ : Fin ((m + 1) + 2)) ≠ ⟨m, by omega⟩ := by
        intro h; have := Fin.mk.inj h; omega
      have hw2_0 : w2 0 = ⟨m + 1, by omega⟩ := rfl
      have hw2_1 : w2 1 = ⟨m, by omega⟩ := rfl
      have h0eq : (z ∘ w2) 0 = (emb t ∘ w2) 0 := by
        simp [hw2_0, emb, hm1_ne]
      rw [ite_of_true' h0eq]
      simp only [Function.comp_apply, hw2_0, hw2_1, emb, Function.update_self]
      have ht : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by fin_cases i; rfl
      rw [ht]
    simp_rw [hterm]
    by_cases hz1 : z ⟨m + 1, by omega⟩ = 1
    · simp only [hz1, ↓reduceIte]; rfl
    · simp only [hz1, ↓reduceIte]
      rw [Finset.sum_eq_single (fun _ ↦ z ⟨m, by omega⟩)]
      · simp [emb, Function.update_eq_self]
      · intro t _ ht
        have hne : z ⟨m, by omega⟩ ≠ t 0 := fun h ↦ ht (funext fun i ↦ by fin_cases i; exact h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  apply circuitRepresentsFresh_of_tritMulVec (n := m + 1) (a := 2)
  intro v
  ext z
  simp only [QutritCircuit.matrix_append, hmcx_m, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hperm_mulVec, hperm_mulVec, hinv2, hcU_mulVec]
  have hσ_upd : ∀ t : Fin 1 → ZMod 3,
      σmcx⁻¹ (Function.update (σmcx z) ⟨m, by omega⟩ (t 0)) =
        Function.update z ⟨m, by omega⟩ (t 0) := fun t ↦ by
    apply Equiv.Perm.inv_eq_iff_eq.mpr
    ext k; rw [hσ_eval]
    have hpref : ∀ j : Fin m, Function.update z ⟨m, by omega⟩ (t 0) ⟨j.1, by omega⟩ =
        z ⟨j.1, by omega⟩ := fun j ↦
          Function.update_of_ne (by intro h; have := Fin.mk.inj h; omega) _ _
    by_cases hkm : k = ⟨m, by omega⟩
    · subst hkm; rw [Function.update_self, ite_of_false' (by change m ≠ m + 1; omega),
        Function.update_self]
    · rw [Function.update_of_ne hkm, hσ_eval]
      by_cases hk1 : k.1 = m + 1
      · rw [ite_of_true' hk1, ite_of_true' hk1, Function.update_of_ne hkm]
        have hiff : (∀ j : Fin m, Function.update z ⟨m, by omega⟩ (t 0) ⟨j.1, by omega⟩ = 2) ↔
            ∀ j : Fin m, z ⟨j.1, by omega⟩ = 2 := forall_congr' fun j ↦ by rw [hpref j]
        rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      · rw [ite_of_false' hk1, ite_of_false' hk1, Function.update_of_ne hkm]
  by_cases hanc : ∀ j : Fin 2, z (Fin.natAdd (m + 1) j) = 0
  · have hzm1 : z ⟨m + 1, by omega⟩ = 0 := hanc 0
    have hσm1 : σmcx z ⟨m + 1, by omega⟩ = if ∀ j : Fin m, z ⟨j.1, by omega⟩ = 2 then 1 else 0 := by
      rw [hσ_eval, ite_of_true' rfl, hzm1, zero_add]
    have hanc_upd : ∀ t : Fin 1 → ZMod 3,
        ∀ j : Fin 2, Function.update z ⟨m, by omega⟩ (t 0) (Fin.natAdd (m + 1) j) = 0 :=
        fun t j ↦ by
      rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      exact hanc j
    rw [ite_of_true' hanc]
    have hcf : (∀ j : Fin m, z (Fin.castAddEmb 2 (Fin.castSucc j)) = 2) ↔
        ∀ j : Fin m, z ⟨j.1, by omega⟩ = 2 :=
      forall_congr' fun j ↦ by
        have : Fin.castAddEmb 2 (Fin.castSucc j) = (⟨j.1, by omega⟩ : Fin ((m + 1) + 2)) :=
          Fin.ext rfl
        rw [this]
    have hσm : σmcx z ⟨m, by omega⟩ = z ⟨m, by omega⟩ := by
      rw [hσ_eval, ite_of_false' (by change m ≠ m + 1; omega)]
    by_cases hc : ∀ j : Fin m, z ⟨j.1, by omega⟩ = 2
    · have h1 : σmcx z ⟨m + 1, by omega⟩ = 1 := by rw [hσm1, ite_of_true' hc]
      rw [ite_of_true' h1]
      rw [Matrix.mulVec, dotProduct, sum_fixed_prefix m (fun i ↦ z (Fin.castAddEmb 2 i))]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [hperm_mulVec, hσ_upd, ite_of_true' (hanc_upd t), hσm]
        have hpref : ∀ j : Fin m, z (Fin.castAddEmb 2 (Fin.castSucc j)) =
            snocZ (fun r : Fin m ↦ z (Fin.castAddEmb 2 (Fin.castSucc r))) (t 0)
              (Fin.castSucc j) := fun j ↦
          (snocZ_castSucc (fun r : Fin m ↦ z (Fin.castAddEmb 2 (Fin.castSucc r))) (t 0) j).symm
        rw [ctrlMat_apply, ite_of_true' hpref, ite_of_true' (hcf.mpr hc), snocZ_last]
        have ht : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by fin_cases i; rfl
        rw [ht]
        congr 2
        funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · have hlast : Fin.castAddEmb 2 (Fin.last m) = (⟨m, by omega⟩ : Fin ((m + 1) + 2)) :=
            Fin.ext (by simp)
          rw [hlast, Function.update_self, snocZ_last]
        · simp only [snocZ_castSucc, Function.update_of_ne
            (by intro h; have := congrArg Fin.val h; simp at this; omega :
              Fin.castAddEmb 2 (Fin.castSucc j) ≠ ⟨m, by omega⟩)]
      · intro y hy; rw [ctrlMat_apply, ite_of_false' hy, zero_mul]
    · have h0 : σmcx z ⟨m + 1, by omega⟩ ≠ 1 := by rw [hσm1, ite_of_false' hc]; decide
      rw [ite_of_false' h0, hperm_mulVec, perm_inv_apply_self, ite_of_true' hanc]
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun i ↦ z (Fin.castAddEmb 2 i))]
      · rw [ctrlMat_apply, ite_of_true' (fun _ ↦ rfl), ite_of_false' (mt hcf.mp hc),
          ite_of_true' rfl, one_mul]
      · intro y _ hy
        by_cases hp : ∀ j : Fin m, z (Fin.castAddEmb 2 (Fin.castSucc j)) = y (Fin.castSucc j)
        · have hne : z (Fin.castAddEmb 2 (Fin.last m)) ≠ y (Fin.last m) := fun hl ↦
            hy (funext fun i ↦ Fin.lastCases hl.symm (fun j ↦ (hp j).symm) i)
          rw [ctrlMat_apply, ite_of_true' hp, ite_of_false' (mt hcf.mp hc),
            ite_of_false' hne, zero_mul]
        · rw [ctrlMat_apply, ite_of_false' hp, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_of_false' hanc]
    have hanc_upd : ∀ t : Fin 1 → ZMod 3,
        ¬ ∀ j : Fin 2, Function.update z ⟨m, by omega⟩ (t 0) (Fin.natAdd (m + 1) j) = 0 := by
      intro t h; apply hanc; intro j
      have := h j
      rwa [Function.update_of_ne (by intro he; have := congrArg Fin.val he; simp at this; omega)]
        at this
    by_cases h1 : σmcx z ⟨m + 1, by omega⟩ = 1
    · rw [ite_of_true' h1]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hperm_mulVec, hσ_upd, ite_of_false' (hanc_upd t), mul_zero]
    · rw [ite_of_false' h1, hperm_mulVec, perm_inv_apply_self, ite_of_false' hanc]

/-- Linear-size `O(n + 1)`-gate representation of every generator `U ∈ genSet (3 ^ n)` over `G_1`
using `2` fresh ancillae (`thm:complexitystep` base ingredient). -/
theorem genSet_representable_G1_linear :
    ∃ C_gen : ℕ, ∀ (n : ℕ) (U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ),
      U ∈ genSet (3 ^ n) →
        ∃ C : QutritCircuit (n + 2),
          QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) C ∧
          CircuitRepresentsFresh C U ∧
          C.length ≤ C_gen * (n + 1) := by
  obtain ⟨C_mcx, h_mcx⟩ := multiCtrlX_linear_G1
  -- Pre-build the 2 constant-size `n = 0` circuits (`(-1)` and `(ω)`)
  obtain ⟨C_n0_neg, h_n0_neg_o, h_n0_neg_r⟩ :=
    representsBorrowed_iff.mp (lem_minus1 0 ⟨0, by norm_num⟩)
  obtain ⟨C_n0_om, h_n0_om_o, h_n0_om_r⟩ :=
    representsBorrowed_iff.mp ((lem_w1lvl 0 ⟨0, by norm_num⟩).pad (b := 2) (by omega))
  -- Pre-build the 4 constant-size 3-wire circuits for compute-act-uncompute (`n ≥ 1`):
  -- 1. `(-1)_{[1]}` on 1 qutrit + 2 borrowed ancillae
  obtain ⟨C_ph_neg, h_ph_neg_o, h_ph_neg_r⟩ :=
    representsBorrowed_iff.mp (lem_minus1 1 ⟨1, by norm_num⟩)
  -- 2. `(ω)_{[1]}` on 1 qutrit + 2 borrowed ancillae
  obtain ⟨C_ph_om, h_ph_om_o, h_ph_om_r⟩ :=
    representsBorrowed_iff.mp ((lem_w1lvl 1 ⟨1, by norm_num⟩).pad (b := 2) (by omega))
  -- 3. `C^1_{|1⟩}(P_{12})` on 2 qutrits + 1 borrowed ancilla = `genSwap 4 5` on `Fin 9`!
  obtain ⟨C_c1P, h_c1P_o, h_c1P_r⟩ :=
    representsBorrowed_iff.mp
      (swap_2level_G1 (n := 2) ⟨4, by norm_num⟩ ⟨5, by norm_num⟩ (by decide))
  -- 4. `C^1_{|1⟩}(H)` on 2 qutrits + 1 borrowed ancilla = `genHadamard 3 4 5` on `Fin 9`!
  obtain ⟨C_c1H, h_c1H_o, h_c1H_r⟩ :=
    representsBorrowed_iff.mp (lem_TCH (n := 2) ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ ⟨5, by norm_num⟩
      (by decide) (by decide))
  -- Also handle `n = 1` swaps and Hadamards (`Fin 3`, finite set of constant circuits!):
  obtain ⟨C_s01, h_s01_o, h_s01_r⟩ :=
    representsBorrowed_iff.mp ((swap_2level_G1 (n := 1) 0 1 (by decide)).pad (b := 2) (by omega))
  obtain ⟨C_s02, h_s02_o, h_s02_r⟩ :=
    representsBorrowed_iff.mp ((swap_2level_G1 (n := 1) 0 2 (by decide)).pad (b := 2) (by omega))
  obtain ⟨C_s12, h_s12_o, h_s12_r⟩ :=
    representsBorrowed_iff.mp ((swap_2level_G1 (n := 1) 1 2 (by decide)).pad (b := 2) (by omega))
  obtain ⟨C_h012, h_h012_o, h_h012_r⟩ :=
    representsBorrowed_iff.mp
      ((lem_TCH (n := 1) 0 1 2 (by decide) (by decide)).pad (b := 2) (by omega))
  let K0 := max (max C_n0_neg.length C_n0_om.length) (max C_ph_neg.length C_ph_om.length)
  let K1 := max (max C_c1P.length C_c1H.length)
    (max (max C_s01.length C_s02.length) (max C_s12.length C_h012.length))
  let K := max K0 K1
  -- Helper showing `genNegOne ⟨1, _⟩` / `genOmega ⟨1, _⟩` equal `ofTritMatrix (diagGate ...)`
  have h1_eq : ∀ (c : ℂ),
      levelMatrix (Matrix.of fun (_ _ : Fin 1) ↦ c) (emb1 (⟨1, by norm_num⟩ : Fin (3 ^ 1))) =
        ofTritMatrix (Matrix.diagonal (fun u : Fin 1 → ZMod 3 ↦ if u 0 = 1 then c else 1)) :=
      fun c ↦ by
    rw [← ofTritMatrix_toTritMatrix (levelMatrix _ _)]
    congr 1; ext u v; rw [toTritMatrix_apply, Matrix.diagonal_apply]
    by_cases huv : u = v
    · subst huv; rw [ite_of_true' rfl]
      by_cases hu1 : u 0 = 1
      · have htr : tritEquiv 1 u = ⟨1, by norm_num⟩ :=
          Fin.ext (by rw [tritEquiv_one_val, hu1]; rfl)
        rw [ite_of_true' hu1, htr]
        have h := levelMatrix_apply_range (Matrix.of fun (_ _ : Fin 1) ↦ c)
          (emb1 (⟨1, by norm_num⟩ : Fin (3 ^ 1))) 0 0
        exact h
      · have hnot : tritEquiv 1 u ∉ Set.range (emb1 (⟨1, by norm_num⟩ : Fin (3 ^ 1))) := by
          rintro ⟨a, ha⟩
          have hv := congrArg Fin.val ha; rw [tritEquiv_one_val] at hv
          have ha1 : (emb1 (⟨1, by norm_num⟩ : Fin (3 ^ 1)) a).1 = 1 := rfl
          rw [ha1] at hv
          exact hu1 (by
            rcases zmod3_cases (u 0) with h | h | h <;> rw [h] at hv
            · exact absurd hv (by decide)
            · exact h
            · exact absurd hv (by decide))
        rw [ite_of_false' hu1, levelMatrix_apply_of_not_mem_left _ _ hnot, ite_of_true' rfl]
    · rw [ite_of_false' huv]
      have hne : tritEquiv 1 u ≠ tritEquiv 1 v := fun h ↦ huv ((tritEquiv 1).injective h)
      by_cases hu : tritEquiv 1 u ∈ Set.range (emb1 (⟨1, by norm_num⟩ : Fin (3 ^ 1)))
      · obtain ⟨a, ha⟩ := hu
        have hv : tritEquiv 1 v ∉ Set.range (emb1 (⟨1, by norm_num⟩ : Fin (3 ^ 1))) := by
          rintro ⟨b, hb⟩; fin_cases a; fin_cases b; exact hne (ha.symm.trans hb)
        rw [levelMatrix_apply_of_not_mem_right _ _ _ hv, ite_of_false' hne]
      · rw [levelMatrix_apply_of_not_mem_left _ _ hu, ite_of_false' hne]
  have hc1P_eq : genSwap (n := 3 ^ 2) ⟨4, by norm_num⟩ ⟨5, by norm_num⟩ (by decide) =
      ofTritMatrix (Matrix.of fun (x y : Fin 2 → ZMod 3) ↦
        if x 0 = y 0 then
          if x 0 = 1 then
            (gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (fun _ ↦ x 1) (fun _ ↦ y 1)
          else if x 1 = y 1 then 1 else 0
        else 0) := by
    rw [← ofTritMatrix_toTritMatrix (genSwap _ _ _)]
    congr 1; ext x y; rw [toTritMatrix_apply, genSwap_eq_levelMatrix, Matrix.of_apply]
    have htr : ∀ u : Fin 2 → ZMod 3, (tritEquiv 2 u).1 = 3 * (u 0).val + (u 1).val := fun u ↦ by
      rw [tritEquiv_succ_val, tritEquiv_one_val]; rfl
    have he4 : emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 0 =
        ⟨4, by norm_num⟩ := rfl
    have he5 : emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 1 =
        ⟨5, by norm_num⟩ := rfl
    have h45 : ∀ (u : Fin 2 → ZMod 3),
        (tritEquiv 2 u ∈ Set.range (emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2))
          ⟨5, by norm_num⟩ (by decide))) ↔ u 0 = 1 ∧ (u 1 = 1 ∨ u 1 = 2) := fun u ↦ by
      have hv0 : (0 : ZMod 3).val = 0 := rfl
      have hv1 : (1 : ZMod 3).val = 1 := rfl
      have hv2 : (2 : ZMod 3).val = 2 := rfl
      constructor
      · rintro ⟨a, ha⟩
        have hv := congrArg Fin.val ha; rw [htr] at hv
        fin_cases a <;>
          (rcases zmod3_cases (u 0) with h0 | h0 | h0 <;>
            rcases zmod3_cases (u 1) with h1 | h1 | h1 <;>
            simp [h0, h1, hv0, hv1, hv2, emb2_apply] at hv ⊢)
      · rintro ⟨hu0, hu1 | hu1⟩
        · exact ⟨0, Fin.ext (by rw [htr, hu0, hu1]; decide)⟩
        · exact ⟨1, Fin.ext (by rw [htr, hu0, hu1]; decide)⟩
    have htr_eq : (tritEquiv 2 x = tritEquiv 2 y) ↔ x 0 = y 0 ∧ x 1 = y 1 := by
      rw [Equiv.apply_eq_iff_eq, funext_iff]
      exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption⟩
    by_cases hx : tritEquiv 2 x ∈ Set.range
        (emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide))
    · obtain ⟨hx0, hx1⟩ := (h45 x).mp hx
      by_cases hy : tritEquiv 2 y ∈ Set.range
          (emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide))
      · obtain ⟨hy0, hy1⟩ := (h45 y).mp hy
        rw [ite_of_true' (hx0.trans hy0.symm), ite_of_true' hx0, gateP12_eq_permGate,
          permGate_apply]
        have hpf : ((fun _ : Fin 1 ↦ x 1) = permP12 (fun _ : Fin 1 ↦ y 1)) ↔ x 1 = -(y 1) :=
          ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
        simp only [hpf]
        rcases hx1 with hx1 | hx1 <;> rcases hy1 with hy1 | hy1
        · have hxe : tritEquiv 2 x =
              emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 0 :=
            Fin.ext (by rw [htr, hx0, hx1]; decide)
          have hye : tritEquiv 2 y =
              emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 0 :=
            Fin.ext (by rw [htr, hy0, hy1]; decide)
          rw [hxe, hye, levelMatrix_apply_range, hx1, hy1]
          simp [matSwap_apply, show (1 : ZMod 3) ≠ -(1 : ZMod 3) by decide]
        · have hxe : tritEquiv 2 x =
              emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 0 :=
            Fin.ext (by rw [htr, hx0, hx1]; decide)
          have hye : tritEquiv 2 y =
              emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 1 :=
            Fin.ext (by rw [htr, hy0, hy1]; decide)
          rw [hxe, hye, levelMatrix_apply_range, hx1, hy1]
          simp [matSwap_apply, show (1 : ZMod 3) = -(2 : ZMod 3) by decide]
        · have hxe : tritEquiv 2 x =
              emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 1 :=
            Fin.ext (by rw [htr, hx0, hx1]; decide)
          have hye : tritEquiv 2 y =
              emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 0 :=
            Fin.ext (by rw [htr, hy0, hy1]; decide)
          rw [hxe, hye, levelMatrix_apply_range, hx1, hy1]
          simp [matSwap_apply, show (2 : ZMod 3) = -(1 : ZMod 3) by decide]
        · have hxe : tritEquiv 2 x =
              emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 1 :=
            Fin.ext (by rw [htr, hx0, hx1]; decide)
          have hye : tritEquiv 2 y =
              emb2 (⟨4, by norm_num⟩ : Fin (3 ^ 2)) ⟨5, by norm_num⟩ (by decide) 1 :=
            Fin.ext (by rw [htr, hy0, hy1]; decide)
          rw [hxe, hye, levelMatrix_apply_range, hx1, hy1]
          simp [matSwap_apply, show (2 : ZMod 3) ≠ -(2 : ZMod 3) by decide]
      · rw [levelMatrix_apply_of_not_mem_right _ _ _ hy]
        have hne : tritEquiv 2 x ≠ tritEquiv 2 y := fun h ↦ hy (h ▸ hx)
        rw [ite_of_false' hne]
        by_cases hxy0 : x 0 = y 0
        · rw [ite_of_true' hxy0, ite_of_true' hx0, gateP12_eq_permGate, permGate_apply]
          have hy10 : y 1 = 0 := by
            rcases zmod3_cases (y 1) with h | h | h
            · exact h
            · exact absurd ((h45 y).mpr ⟨hxy0.symm.trans hx0, Or.inl h⟩) hy
            · exact absurd ((h45 y).mpr ⟨hxy0.symm.trans hx0, Or.inr h⟩) hy
          have hnp : (fun _ : Fin 1 ↦ x 1) ≠ permP12 (fun _ : Fin 1 ↦ y 1) := fun h ↦ by
            have := congrFun h 0
            simp only [permP12_apply, hy10, neg_zero] at this
            rcases hx1 with hx1 | hx1 <;> rw [hx1] at this <;> revert this <;> decide
          rw [ite_of_false' hnp]
        · rw [ite_of_false' hxy0]
    · rw [levelMatrix_apply_of_not_mem_left _ _ hx]
      by_cases hxy0 : x 0 = y 0
      · rw [ite_of_true' hxy0]
        by_cases hx0 : x 0 = 1
        · rw [ite_of_true' hx0, gateP12_eq_permGate, permGate_apply]
          have hx10 : x 1 = 0 := by
            rcases zmod3_cases (x 1) with h | h | h
            · exact h
            · exact absurd ((h45 x).mpr ⟨hx0, Or.inl h⟩) hx
            · exact absurd ((h45 x).mpr ⟨hx0, Or.inr h⟩) hx
          have hiff : (tritEquiv 2 x = tritEquiv 2 y) ↔
              (fun _ : Fin 1 ↦ x 1) = permP12 (fun _ : Fin 1 ↦ y 1) := by
            rw [htr_eq]
            constructor
            · rintro ⟨_, h1⟩; funext i; fin_cases i
              simp only [permP12_apply, ← h1, hx10, neg_zero]
            · intro h; refine ⟨hxy0, ?_⟩
              have := congrFun h 0
              simp only [permP12_apply, hx10] at this
              rw [hx10]; exact (neg_eq_zero.mp this.symm).symm
          simp only [hiff]
        · rw [ite_of_false' hx0]
          simp only [htr_eq, hxy0, true_and]
      · rw [ite_of_false' hxy0]
        have hne : tritEquiv 2 x ≠ tritEquiv 2 y := fun h ↦ hxy0 ((htr_eq.mp h).1)
        rw [ite_of_false' hne]
  have hc1H_eq : genHadamard (n := 3 ^ 2) ⟨3, by norm_num⟩ ⟨4, by norm_num⟩ ⟨5, by norm_num⟩
      (by decide) (by decide) =
      ofTritMatrix (Matrix.of fun (x y : Fin 2 → ZMod 3) ↦
        if x 0 = y 0 then
          if x 0 = 1 then
            (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) (fun _ ↦ x 1) (fun _ ↦ y 1)
          else if x 1 = y 1 then 1 else 0
        else 0) := by
    rw [← ofTritMatrix_toTritMatrix (genHadamard _ _ _ _ _)]
    congr 1; ext x y; rw [toTritMatrix_apply, genHadamard_eq_levelMatrix, Matrix.of_apply]
    have htr : ∀ u : Fin 2 → ZMod 3, (tritEquiv 2 u).1 = 3 * (u 0).val + (u 1).val := fun u ↦ by
      rw [tritEquiv_succ_val, tritEquiv_one_val]; rfl
    have h345 : ∀ (u : Fin 2 → ZMod 3),
        (tritEquiv 2 u ∈ Set.range (emb3 (⟨3, by norm_num⟩ : Fin (3 ^ 2)) ⟨4, by norm_num⟩
          ⟨5, by norm_num⟩ (by decide) (by decide))) ↔ u 0 = 1 := fun u ↦ by
      have hv0 : (0 : ZMod 3).val = 0 := rfl
      have hv1 : (1 : ZMod 3).val = 1 := rfl
      have hv2 : (2 : ZMod 3).val = 2 := rfl
      constructor
      · rintro ⟨a, ha⟩
        have hv := congrArg Fin.val ha; rw [htr] at hv
        fin_cases a <;>
          (rcases zmod3_cases (u 0) with h0 | h0 | h0 <;>
            rcases zmod3_cases (u 1) with h1 | h1 | h1 <;>
            simp [h0, h1, hv0, hv1, hv2, emb3_apply] at hv ⊢)
      · intro hu0
        refine ⟨⟨(u 1).val, (u 1).val_lt⟩, Fin.ext ?_⟩
        rw [htr, hu0]
        rcases zmod3_cases (u 1) with h | h | h <;> simp [h, hv0, hv1, hv2, emb3_apply]
    by_cases hx0 : x 0 = 1
    · by_cases hy0 : y 0 = 1
      · have hv0 : (0 : ZMod 3).val = 0 := rfl
        have hv1 : (1 : ZMod 3).val = 1 := rfl
        have hv2 : (2 : ZMod 3).val = 2 := rfl
        have hxe : tritEquiv 2 x = emb3 (⟨3, by norm_num⟩ : Fin (3 ^ 2)) ⟨4, by norm_num⟩
            ⟨5, by norm_num⟩ (by decide) (by decide) ⟨(x 1).val, (x 1).val_lt⟩ := Fin.ext (by
          rw [htr, hx0]
          rcases zmod3_cases (x 1) with h | h | h <;> simp [h, hv0, hv1, hv2, emb3_apply])
        have hye : tritEquiv 2 y = emb3 (⟨3, by norm_num⟩ : Fin (3 ^ 2)) ⟨4, by norm_num⟩
            ⟨5, by norm_num⟩ (by decide) (by decide) ⟨(y 1).val, (y 1).val_lt⟩ := Fin.ext (by
          rw [htr, hy0]
          rcases zmod3_cases (y 1) with h | h | h <;> simp [h, hv0, hv1, hv2, emb3_apply])
        rw [hxe, hye, levelMatrix_apply_range, ite_of_true' (hx0.trans hy0.symm), ite_of_true' hx0]
        have hH : (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
            (fun _ ↦ x 1) (fun _ ↦ y 1) =
            matHadamard (tritEquiv 1 (fun _ ↦ x 1)) (tritEquiv 1 (fun _ ↦ y 1)) := by
          rw [coe_gateH]; exact toTritMatrix_apply (n := 1) matHadamard _ _
        rw [hH]
        congr 1 <;> (apply Fin.ext; rw [tritEquiv_one_val])
      · have hnot : tritEquiv 2 y ∉ Set.range (emb3 ⟨3, by norm_num⟩ ⟨4, by norm_num⟩
            ⟨5, by norm_num⟩ (by decide) (by decide)) := fun h ↦ hy0 ((h345 y).mp h)
        have hne : x 0 ≠ y 0 := fun h ↦ hy0 (h.symm.trans hx0)
        rw [levelMatrix_apply_of_not_mem_right _ _ _ hnot, ite_of_false' hne,
          ite_of_false' (fun h ↦ hne (congrFun ((tritEquiv 2).injective h) 0))]
    · have hnot : tritEquiv 2 x ∉ Set.range (emb3 ⟨3, by norm_num⟩ ⟨4, by norm_num⟩
          ⟨5, by norm_num⟩ (by decide) (by decide)) := fun h ↦ hx0 ((h345 x).mp h)
      rw [levelMatrix_apply_of_not_mem_left _ _ hnot]
      by_cases h0 : x 0 = y 0
      · rw [ite_of_true' h0, ite_of_false' hx0]
        have hiff : tritEquiv 2 x = tritEquiv 2 y ↔ x 1 = y 1 :=
          ⟨fun h ↦ congrFun ((tritEquiv 2).injective h) 1,
            fun h1 ↦ congrArg (tritEquiv 2) (funext fun i ↦ by fin_cases i <;> assumption)⟩
        simp only [hiff]
      · rw [ite_of_false' h0,
          ite_of_false' (fun h ↦ h0 (congrFun ((tritEquiv 2).injective h) 0))]
  rw [show genNegOne (⟨1, by norm_num⟩ : Fin 3) = _ from h1_eq (-1)] at h_ph_neg_r
  rw [show genOmega (⟨1, by norm_num⟩ : Fin 3) = _ from h1_eq (omega 1)] at h_ph_om_r
  rw [hc1P_eq] at h_c1P_r
  rw [hc1H_eq] at h_c1H_r
  -- Explicit linear constant covering all 4 generator types!
  refine ⟨3 * C_mcx + 300 + K, fun n U hU ↦ ?_⟩
  rcases hU with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x₁, x₂, h12, rfl⟩ | ⟨x₁, x₂, x₃, h12, h23, rfl⟩
  · -- Case 1: `(-1)_{[x]}`
    cases n with
    | zero =>
      have hx : x = ⟨0, by norm_num⟩ := Fin.ext (by have := x.isLt; norm_num at this; omega)
      subst hx
      exact ⟨C_n0_neg, h_n0_neg_o, h_n0_neg_r.toFresh, by omega⟩
    | succ m =>
      let n1 := m + 1
      obtain ⟨Cmcx, hmcx_o, hmcx_r, hmcx_l⟩ := h_mcx n1
      let s : Fin n1 → ZMod 3 := fun i ↦ 2 - (tritEquiv n1).symm x i
      let Cmv := shiftAllCircuit s
      let Cmvi := shiftAllCircuit (-s)
      have hmv_G1 : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) Cmv :=
        shiftAllCircuit_isOver_G (cliffordCyclotomicGateSet 1)
          (by simp [mem_cliffordCyclotomicGateSet_iff]) s
      have hmvi_G1 : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) Cmvi :=
        shiftAllCircuit_isOver_G (cliffordCyclotomicGateSet 1)
          (by simp [mem_cliffordCyclotomicGateSet_iff]) (-s)
      have hmv_m := (shiftAllCircuit_spec s).2.1
      have hmvi_m : QutritCircuit.matrix Cmvi =
          (permGate (shiftAllPerm s)⁻¹ : Matrix _ _ ℂ) := by
        have hinv : shiftAllPerm (-s) = (shiftAllPerm s)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one]; ext u i; simp [Equiv.Perm.mul_apply, shiftAllPerm_apply]
        simpa [Cmvi, hinv] using (shiftAllCircuit_spec (-s)).2.1
      have hmv_top : shiftAllPerm s ((tritEquiv n1).symm x) = topState2 n1 := by
        ext i; simp [shiftAllPerm_apply, s, topState2_apply]
      have hmv_l : Cmv.length ≤ 2 * n1 := (shiftAllCircuit_spec s).2.2
      have hmvi_l : Cmvi.length ≤ 2 * n1 := (shiftAllCircuit_spec (-s)).2.2
      let wph : Fin 3 ↪ Fin (n1 + 2) :=
        wire3 ⟨n1, by omega⟩ ⟨n1 + 1, by omega⟩ ⟨0, by omega⟩
          (by intro h; have := Fin.mk.inj h; omega)
          (by intro h; have := Fin.mk.inj h; omega)
          (by intro h; have := Fin.mk.inj h; omega)
      let Ccore := Cmcx ++ Cmcx ++ QutritCircuit.mapWires wph C_ph_neg ++ Cmcx
      let Cfull := QutritCircuit.mapWires (Fin.castAddEmb 2) Cmvi ++ Ccore ++
        QutritCircuit.mapWires (Fin.castAddEmb 2) Cmv
      have hcore_r : CircuitRepresentsFresh (n := n1) (a := 2) Ccore
          (ofTritMatrix (phase1LevelMat n1 (-1))) :=
        compute_act_uncompute_phase (by omega : 1 ≤ n1) (-1) hmcx_r h_ph_neg_r
      have hfull_r := circuitRepresentsFresh_conj_perm hcore_r
        (by rw [QutritCircuit.matrix_mapWires, hmv_m])
        (by rw [QutritCircuit.matrix_mapWires, hmvi_m])
      rw [permGate_conj_phase1LevelMat (-1) x (shiftAllPerm s) hmv_top,
        ofTritMatrix_toTritMatrix] at hfull_r
      refine ⟨Cfull,
        ((hmvi_G1.mapWires _).append
          (((hmcx_o.append hmcx_o).append (h_ph_neg_o.mapWires wph)).append hmcx_o)).append
          (hmv_G1.mapWires _),
        hfull_r, ?_⟩
      simp only [Cfull, Ccore, List.length_append, QutritCircuit.length_mapWires]
      have hK : C_ph_neg.length ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_left _ _)
      have hmul_le : (3 * C_mcx + 300 + K) * (n1 + 1) =
          3 * (C_mcx * (n1 + 1)) + 300 * (n1 + 1) + K * (n1 + 1) := by ring
      have hK_le : K ≤ K * (n1 + 1) := Nat.le_mul_of_pos_right K (by omega)
      dsimp only [n1] at hmul_le hK_le hmv_l hmvi_l hmcx_l ⊢
      omega
  · -- Case 2: `(ω)_{[x]}`
    cases n with
    | zero =>
      have hx : x = ⟨0, by norm_num⟩ := Fin.ext (by have := x.isLt; norm_num at this; omega)
      subst hx
      exact ⟨C_n0_om, h_n0_om_o, h_n0_om_r.toFresh, by omega⟩
    | succ m =>
      let n1 := m + 1
      obtain ⟨Cmcx, hmcx_o, hmcx_r, hmcx_l⟩ := h_mcx n1
      let s : Fin n1 → ZMod 3 := fun i ↦ 2 - (tritEquiv n1).symm x i
      let Cmv := shiftAllCircuit s
      let Cmvi := shiftAllCircuit (-s)
      have hmv_G1 : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) Cmv :=
        shiftAllCircuit_isOver_G (cliffordCyclotomicGateSet 1)
          (by simp [mem_cliffordCyclotomicGateSet_iff]) s
      have hmvi_G1 : QutritCircuit.IsOver (cliffordCyclotomicGateSet 1) Cmvi :=
        shiftAllCircuit_isOver_G (cliffordCyclotomicGateSet 1)
          (by simp [mem_cliffordCyclotomicGateSet_iff]) (-s)
      have hmv_m := (shiftAllCircuit_spec s).2.1
      have hmvi_m : QutritCircuit.matrix Cmvi =
          (permGate (shiftAllPerm s)⁻¹ : Matrix _ _ ℂ) := by
        have hinv : shiftAllPerm (-s) = (shiftAllPerm s)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one]; ext u i; simp [Equiv.Perm.mul_apply, shiftAllPerm_apply]
        simpa [Cmvi, hinv] using (shiftAllCircuit_spec (-s)).2.1
      have hmv_top : shiftAllPerm s ((tritEquiv n1).symm x) = topState2 n1 := by
        ext i; simp [shiftAllPerm_apply, s, topState2_apply]
      have hmv_l : Cmv.length ≤ 2 * n1 := (shiftAllCircuit_spec s).2.2
      have hmvi_l : Cmvi.length ≤ 2 * n1 := (shiftAllCircuit_spec (-s)).2.2
      let wph : Fin 3 ↪ Fin (n1 + 2) :=
        wire3 ⟨n1, by omega⟩ ⟨n1 + 1, by omega⟩ ⟨0, by omega⟩
          (by intro h; have := Fin.mk.inj h; omega)
          (by intro h; have := Fin.mk.inj h; omega)
          (by intro h; have := Fin.mk.inj h; omega)
      let Ccore := Cmcx ++ Cmcx ++ QutritCircuit.mapWires wph C_ph_om ++ Cmcx
      let Cfull := QutritCircuit.mapWires (Fin.castAddEmb 2) Cmvi ++ Ccore ++
        QutritCircuit.mapWires (Fin.castAddEmb 2) Cmv
      have hcore_r : CircuitRepresentsFresh (n := n1) (a := 2) Ccore
          (ofTritMatrix (phase1LevelMat n1 (omega 1))) :=
        compute_act_uncompute_phase (by omega : 1 ≤ n1) (omega 1) hmcx_r h_ph_om_r
      have hfull_r := circuitRepresentsFresh_conj_perm hcore_r
        (by rw [QutritCircuit.matrix_mapWires, hmv_m])
        (by rw [QutritCircuit.matrix_mapWires, hmvi_m])
      rw [permGate_conj_phase1LevelMat (omega 1) x (shiftAllPerm s) hmv_top,
        ofTritMatrix_toTritMatrix] at hfull_r
      refine ⟨Cfull,
        ((hmvi_G1.mapWires _).append
          (((hmcx_o.append hmcx_o).append (h_ph_om_o.mapWires wph)).append hmcx_o)).append
          (hmv_G1.mapWires _),
        hfull_r, ?_⟩
      simp only [Cfull, Ccore, List.length_append, QutritCircuit.length_mapWires]
      have hK : C_ph_om.length ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_left _ _)
      have hmul_le : (3 * C_mcx + 300 + K) * (n1 + 1) =
          3 * (C_mcx * (n1 + 1)) + 300 * (n1 + 1) + K * (n1 + 1) := by ring
      have hK_le : K ≤ K * (n1 + 1) := Nat.le_mul_of_pos_right K (by omega)
      dsimp only [n1] at hmul_le hK_le hmv_l hmvi_l hmcx_l ⊢
      omega
  · -- Case 3: `X_{[x₁, x₂]}`
    cases n with
    | zero => exact absurd h12 (by omega)
    | succ m =>
      cases m with
      | zero =>
        have hlt : x₁.1 < x₂.1 := h12
        fin_cases x₁ <;> fin_cases x₂
        all_goals try (dsimp only at hlt; omega)
        · exact ⟨C_s01, h_s01_o, h_s01_r.toFresh, by
            have hK : C_s01.length ≤ K := le_trans (le_trans (le_trans (le_max_left _ _)
              (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
            omega⟩
        · exact ⟨C_s02, h_s02_o, h_s02_r.toFresh, by
            have hK : C_s02.length ≤ K := le_trans (le_trans (le_trans (le_max_right _ _)
              (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)
            omega⟩
        · exact ⟨C_s12, h_s12_o, h_s12_r.toFresh, by
            have hK : C_s12.length ≤ K := le_trans (le_trans (le_trans (le_max_left _ _)
              (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
            omega⟩
      | succ m' =>
        let m1 := m' + 1
        let n1 := m1 + 1
        obtain ⟨Cmcx, hmcx_o, hmcx_r, hmcx_l⟩ := h_mcx m1
        let e := tritEquiv n1
        obtain ⟨Cmv, σ, hmv_o, hmv_m, hmv_pair, hmv_l⟩ :=
          pair_mover_linear (by omega : 1 ≤ n1) (e.symm x₁) (e.symm x₂)
            (fun h ↦ ne_of_lt h12 (e.symm.injective h))
        obtain ⟨Cmv_G1, hmv_G1_o, hmv_G1_m, hmv_G1_l⟩ :=
          compile_in_place_classicalRev (by omega : 3 ≤ n1 + 2) 1
            (QutritCircuit.mapWires (Fin.castAddEmb 2) Cmv) (hmv_o.mapWires _)
        obtain ⟨Cmvi_G1, hmvi_G1_o, hmvi_G1_m, hmvi_G1_l⟩ :=
          compile_in_place_classicalRev (by omega : 3 ≤ n1 + 2) 1
            (QutritCircuit.mapWires (Fin.castAddEmb 2) (invertClassicalRevCircuit Cmv))
            ((invertClassicalRevCircuit_isOver hmv_o).mapWires _)
        let wmcx : Fin ((m1 + 1) + 1) ↪ Fin (n1 + 2) :=
          { toFun := fun i ↦
              if h1 : i.1 < m1 then ⟨i.1, by omega⟩
              else if i.1 = m1 then ⟨m1 + 1, by omega⟩
              else ⟨m1 + 2, by omega⟩
            inj' := fun i j hij ↦ by
              dsimp at hij
              split_ifs at hij <;> (have := Fin.mk.inj hij; exact Fin.ext (by omega)) }
        let wcu : Fin 3 ↪ Fin (n1 + 2) :=
          wire3 ⟨m1 + 1, by omega⟩ ⟨m1, by omega⟩ ⟨m1 + 2, by omega⟩
            (by intro h; have := Fin.mk.inj h; omega)
            (by intro h; have := Fin.mk.inj h; omega)
            (by intro h; have := Fin.mk.inj h; omega)
        let Cmcx' := QutritCircuit.mapWires wmcx Cmcx
        let Ccore := Cmcx' ++ Cmcx' ++ QutritCircuit.mapWires wcu C_c1P ++ Cmcx'
        have hcore_r : CircuitRepresentsFresh Ccore
            (ofTritMatrix (ctrlMat m1 (gateP12 : Matrix _ _ ℂ))) :=
          compute_act_uncompute_ctrl (by omega : 1 ≤ m1) (gateP12 : Matrix _ _ ℂ) hmcx_r h_c1P_r
        have hfull_r := circuitRepresentsFresh_conj_perm hcore_r
          (by rw [hmv_G1_m, QutritCircuit.matrix_mapWires, hmv_m])
          (by rw [hmvi_G1_m, QutritCircuit.matrix_mapWires,
                invertClassicalRevCircuit_matrix hmv_o hmv_m])
        rw [permGate_conj_ctrlMat_P12 x₁ x₂ h12 σ hmv_pair, ofTritMatrix_toTritMatrix] at hfull_r
        refine ⟨Cmvi_G1 ++ Ccore ++ Cmv_G1,
          (hmvi_G1_o.append ((((hmcx_o.mapWires wmcx).append (hmcx_o.mapWires wmcx)).append
            (h_c1P_o.mapWires wcu)).append (hmcx_o.mapWires wmcx))).append hmv_G1_o,
          hfull_r, ?_⟩
        simp only [Ccore, Cmcx', List.length_append, QutritCircuit.length_mapWires,
          invertClassicalRevCircuit_length] at hmv_G1_l hmvi_G1_l ⊢
        have hK : C_c1P.length ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
          (le_max_right _ _)
        have hmcx_n : C_mcx * (m1 + 1) ≤ C_mcx * (n1 + 1) := Nat.mul_le_mul_left _ (by omega)
        have hmul_le : (3 * C_mcx + 300 + K) * (n1 + 1) =
            3 * (C_mcx * (n1 + 1)) + 300 * (n1 + 1) + K * (n1 + 1) := by ring
        have hK_le : K ≤ K * (n1 + 1) := Nat.le_mul_of_pos_right K (by omega)
        dsimp only [n1, m1] at hmul_le hmcx_n hmcx_l hK_le hmv_l hmv_G1_l hmvi_G1_l ⊢
        omega
  · -- Case 4: `H_{[x₁, x₂, x₃]}`
    cases n with
    | zero => exact absurd (lt_trans h12 h23) (by omega)
    | succ m =>
      cases m with
      | zero =>
        have hx12 : x₁.1 < x₂.1 := h12
        have hx23 : x₂.1 < x₃.1 := h23
        have hx3lt : x₃.1 < 3 := x₃.isLt
        have hx1 : x₁ = 0 := Fin.ext (by dsimp; omega)
        have hx2 : x₂ = 1 := Fin.ext (by dsimp; omega)
        have hx3 : x₃ = 2 := Fin.ext (by dsimp; omega)
        subst hx1 hx2 hx3
        exact ⟨C_h012, h_h012_o, h_h012_r.toFresh, by
          have hK : C_h012.length ≤ K := le_trans (le_trans (le_trans (le_max_right _ _)
            (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
          omega⟩
      | succ m' =>
        let m1 := m' + 1
        let n1 := m1 + 1
        obtain ⟨Cmcx, hmcx_o, hmcx_r, hmcx_l⟩ := h_mcx m1
        let e := tritEquiv n1
        obtain ⟨Cmv, σ, hmv_o, hmv_m, hmv_1, hmv_23, hmv_l⟩ :=
          triple_mover_linear (by omega : 1 ≤ n1) (e.symm x₁) (e.symm x₂) (e.symm x₃)
            (fun h ↦ ne_of_lt h12 (e.symm.injective h))
            (fun h ↦ ne_of_lt (lt_trans h12 h23) (e.symm.injective h))
            (fun h ↦ ne_of_lt h23 (e.symm.injective h))
        obtain ⟨Cmv_G1, hmv_G1_o, hmv_G1_m, hmv_G1_l⟩ :=
          compile_in_place_classicalRev (by omega : 3 ≤ n1 + 2) 1
            (QutritCircuit.mapWires (Fin.castAddEmb 2) Cmv) (hmv_o.mapWires _)
        obtain ⟨Cmvi_G1, hmvi_G1_o, hmvi_G1_m, hmvi_G1_l⟩ :=
          compile_in_place_classicalRev (by omega : 3 ≤ n1 + 2) 1
            (QutritCircuit.mapWires (Fin.castAddEmb 2) (invertClassicalRevCircuit Cmv))
            ((invertClassicalRevCircuit_isOver hmv_o).mapWires _)
        let wmcx : Fin ((m1 + 1) + 1) ↪ Fin (n1 + 2) :=
          { toFun := fun i ↦
              if h1 : i.1 < m1 then ⟨i.1, by omega⟩
              else if i.1 = m1 then ⟨m1 + 1, by omega⟩
              else ⟨m1 + 2, by omega⟩
            inj' := fun i j hij ↦ by
              dsimp at hij
              split_ifs at hij <;> (have := Fin.mk.inj hij; exact Fin.ext (by omega)) }
        let wcu : Fin 3 ↪ Fin (n1 + 2) :=
          wire3 ⟨m1 + 1, by omega⟩ ⟨m1, by omega⟩ ⟨m1 + 2, by omega⟩
            (by intro h; have := Fin.mk.inj h; omega)
            (by intro h; have := Fin.mk.inj h; omega)
            (by intro h; have := Fin.mk.inj h; omega)
        let Cmcx' := QutritCircuit.mapWires wmcx Cmcx
        let Ccore := Cmcx' ++ Cmcx' ++ QutritCircuit.mapWires wcu C_c1H ++ Cmcx'
        have hcore_r : CircuitRepresentsFresh Ccore
            (ofTritMatrix (ctrlMat m1 (gateH : Matrix _ _ ℂ))) :=
          compute_act_uncompute_ctrl (by omega : 1 ≤ m1) (gateH : Matrix _ _ ℂ) hmcx_r h_c1H_r
        have hfull_r := circuitRepresentsFresh_conj_perm hcore_r
          (by rw [hmv_G1_m, QutritCircuit.matrix_mapWires, hmv_m])
          (by rw [hmvi_G1_m, QutritCircuit.matrix_mapWires,
                invertClassicalRevCircuit_matrix hmv_o hmv_m])
        rw [permGate_conj_ctrlMat_H x₁ x₂ x₃ h12 h23 σ hmv_1 hmv_23,
          ofTritMatrix_toTritMatrix] at hfull_r
        refine ⟨Cmvi_G1 ++ Ccore ++ Cmv_G1,
          (hmvi_G1_o.append ((((hmcx_o.mapWires wmcx).append (hmcx_o.mapWires wmcx)).append
            (h_c1H_o.mapWires wcu)).append (hmcx_o.mapWires wmcx))).append hmv_G1_o,
          hfull_r, ?_⟩
        simp only [Ccore, Cmcx', List.length_append, QutritCircuit.length_mapWires,
          invertClassicalRevCircuit_length] at hmv_G1_l hmvi_G1_l ⊢
        have hK : C_c1H.length ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
          (le_max_right _ _)
        have hmcx_n : C_mcx * (m1 + 1) ≤ C_mcx * (n1 + 1) := Nat.mul_le_mul_left _ (by omega)
        have hmul_le : (3 * C_mcx + 300 + K) * (n1 + 1) =
            3 * (C_mcx * (n1 + 1)) + 300 * (n1 + 1) + K * (n1 + 1) := by ring
        have hK_le : K ≤ K * (n1 + 1) := Nat.le_mul_of_pos_right K (by omega)
        dsimp only [n1, m1] at hmul_le hmcx_n hmcx_l hK_le hmv_l hmv_G1_l hmvi_G1_l ⊢
        omega

end

end Papers.arxiv_2405_08136
