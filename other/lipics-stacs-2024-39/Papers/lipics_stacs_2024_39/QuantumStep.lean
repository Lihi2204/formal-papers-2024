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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.QuantumQAE

import Mathlib.Tactic.Ring

/-!
# Step-List Unitaries and Channel Lifting Helpers

Provides `conjUnitary`, `boolFinTwoEquiv`, `aliceBaseEquiv`, `liftAliceChannelEquiv`,
`liftBobChannelEquiv`, `stepEquiv`, `stepsUnitary`, and `stepsUnitary_reverse_symm` for composing
and uncomputing quantum communication steps cleanly.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib.Quantum Finset

theorem ofLp_sum {ι α : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ α) (a : α) :
    (∑ i ∈ s, f i).ofLp a = ∑ i ∈ s, (f i).ofLp a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Conjugate a unitary on `α` across an equivalence `e : α ≃ β`. -/
@[expose] noncomputable def conjUnitary {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β :=
  (equivUnitary e.symm).trans (U.trans (equivUnitary e))

theorem conjUnitary_def {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    conjUnitary e U = (equivUnitary e.symm).trans (U.trans (equivUnitary e)) := rfl

theorem conjUnitary_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ β) (b : β) :
    (conjUnitary e U ψ).ofLp b = (U (equivUnitary e.symm ψ)).ofLp (e.symm b) := rfl

theorem conjUnitary_equivUnitary {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) :
    conjUnitary e U (equivUnitary e ψ) = equivUnitary e (U ψ) := by
  ext b
  rw [conjUnitary_apply, equivUnitary_apply]
  have h : equivUnitary e.symm (equivUnitary e ψ) = ψ := by
    ext a
    simp [equivUnitary_apply]
  rw [h]

/-- Equivalence between `Bool` and `Fin 2` (`false ↦ 0, true ↦ 1`). -/
@[expose] def boolFinTwoEquiv : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val = 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem boolFinTwoEquiv_apply (b : Bool) : boolFinTwoEquiv b = if b then 1 else 0 := rfl

theorem boolFinTwoEquiv_symm_apply (i : Fin 2) :
    boolFinTwoEquiv.symm i = decide (i.val = 1) := rfl

/-- Canonical bijection `(Bool × Fin M × Fin dA₀) ≃ Fin (2 * (M * dA₀))`. -/
@[expose] def aliceBaseEquiv (M dA₀ : ℕ) : Bool × Fin M × Fin dA₀ ≃ Fin (2 * (M * dA₀)) :=
  ((boolFinTwoEquiv.prodCongr finProdFinEquiv).trans finProdFinEquiv)

theorem aliceBaseEquiv_apply (M dA₀ : ℕ) (q : Bool × Fin M × Fin dA₀) :
    aliceBaseEquiv M dA₀ q = finProdFinEquiv (boolFinTwoEquiv q.1, finProdFinEquiv q.2) := rfl

/-- Promote `liftAliceChannel` to a linear isometry equivalence. -/
@[expose] noncomputable def liftAliceChannelEquiv {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool)) :
    EuclideanSpace ℂ (Fin dA × Bool × Fin dB) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin dA × Bool × Fin dB) where
  toLinearMap := liftAliceChannel U
  invFun := liftAliceChannel U.symm
  left_inv ψ := by
    ext ⟨a, c, b⟩
    change (U.symm (WithLp.toLp 2 fun q : Fin dA × Bool ↦
      (U (WithLp.toLp 2 fun q' : Fin dA × Bool ↦ ψ.ofLp (q'.1, q'.2, b))).ofLp q)).ofLp (a, c) =
      ψ.ofLp (a, c, b)
    have h0 : (WithLp.toLp 2 fun q : Fin dA × Bool ↦
        (U (WithLp.toLp 2 fun q' : Fin dA × Bool ↦ ψ.ofLp (q'.1, q'.2, b))).ofLp q) =
        U (WithLp.toLp 2 fun q' : Fin dA × Bool ↦ ψ.ofLp (q'.1, q'.2, b)) := rfl
    rw [h0, U.symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, c, b⟩
    change (U (WithLp.toLp 2 fun q : Fin dA × Bool ↦
      (U.symm (WithLp.toLp 2 fun q' : Fin dA × Bool ↦ ψ.ofLp (q'.1, q'.2, b))).ofLp q)).ofLp (a,
        c) =
      ψ.ofLp (a, c, b)
    have h0 : (WithLp.toLp 2 fun q : Fin dA × Bool ↦
        (U.symm (WithLp.toLp 2 fun q' : Fin dA × Bool ↦ ψ.ofLp (q'.1, q'.2, b))).ofLp q) =
        U.symm (WithLp.toLp 2 fun q' : Fin dA × Bool ↦ ψ.ofLp (q'.1, q'.2, b)) := rfl
    rw [h0, U.apply_symm_apply]
  norm_map' ψ := norm_liftAliceChannel U ψ

theorem liftAliceChannelEquiv_apply {dA dB : ℕ}
    (U : EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftAliceChannelEquiv U ψ).ofLp (a, c, b) = (liftAliceChannel U ψ).ofLp (a, c, b) := rfl

/-- Promote `liftBobChannel` to a linear isometry equivalence. -/
@[expose] noncomputable def liftBobChannelEquiv {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB)) :
    EuclideanSpace ℂ (Fin dA × Bool × Fin dB) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin dA × Bool × Fin dB) where
  toLinearMap := liftBobChannel V
  invFun := liftBobChannel V.symm
  left_inv ψ := by
    ext ⟨a, c, b⟩
    change (V.symm (WithLp.toLp 2 fun q : Bool × Fin dB ↦
      (V (WithLp.toLp 2 fun q' : Bool × Fin dB ↦ ψ.ofLp (a, q'.1, q'.2))).ofLp q)).ofLp (c, b) =
      ψ.ofLp (a, c, b)
    have h0 : (WithLp.toLp 2 fun q : Bool × Fin dB ↦
        (V (WithLp.toLp 2 fun q' : Bool × Fin dB ↦ ψ.ofLp (a, q'.1, q'.2))).ofLp q) =
        V (WithLp.toLp 2 fun q' : Bool × Fin dB ↦ ψ.ofLp (a, q'.1, q'.2)) := rfl
    rw [h0, V.symm_apply_apply]
  right_inv ψ := by
    ext ⟨a, c, b⟩
    change (V (WithLp.toLp 2 fun q : Bool × Fin dB ↦
      (V.symm (WithLp.toLp 2 fun q' : Bool × Fin dB ↦ ψ.ofLp (a, q'.1, q'.2))).ofLp q)).ofLp (c,
        b) =
      ψ.ofLp (a, c, b)
    have h0 : (WithLp.toLp 2 fun q : Bool × Fin dB ↦
        (V.symm (WithLp.toLp 2 fun q' : Bool × Fin dB ↦ ψ.ofLp (a, q'.1, q'.2))).ofLp q) =
        V.symm (WithLp.toLp 2 fun q' : Bool × Fin dB ↦ ψ.ofLp (a, q'.1, q'.2)) := rfl
    rw [h0, V.apply_symm_apply]
  norm_map' ψ := norm_liftBobChannel V ψ

theorem liftBobChannelEquiv_apply {dA dB : ℕ}
    (V : EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (c : Bool) (b : Fin dB) :
    (liftBobChannelEquiv V ψ).ofLp (a, c, b) = (liftBobChannel V ψ).ofLp (a, c, b) := rfl

/-- The linear isometry equivalence corresponding to one `QuantumStep`. -/
@[expose] noncomputable def stepEquiv {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y) :
    QuantumStep X Y dA dB →
      (EuclideanSpace ℂ (Fin dA × Bool × Fin dB) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Fin dA × Bool × Fin dB))
  | .alice U => liftAliceChannelEquiv (U x)
  | .bob V => liftBobChannelEquiv (V y)

theorem stepEquiv_alice {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y)
    (U : X → (EuclideanSpace ℂ (Fin dA × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin dA × Bool))) :
    stepEquiv (dB := dB) x y (.alice U) = liftAliceChannelEquiv (U x) := rfl

theorem stepEquiv_bob {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y)
    (V : Y → (EuclideanSpace ℂ (Bool × Fin dB) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin dB))) :
    stepEquiv (dA := dA) x y (.bob V) = liftBobChannelEquiv (V y) := rfl

/-- The unitary operator executed by a list of `QuantumStep`s. -/
@[expose] noncomputable def stepsUnitary {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y)
    (steps : List (QuantumStep X Y dA dB)) :
    EuclideanSpace ℂ (Fin dA × Bool × Fin dB) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin dA × Bool × Fin dB) :=
  steps.foldr (fun s U ↦ (stepEquiv x y s).trans U) (LinearIsometryEquiv.refl _ _)

theorem stepsUnitary_nil {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y) :
    stepsUnitary x y ([] : List (QuantumStep X Y dA dB)) = LinearIsometryEquiv.refl _ _ := rfl

theorem stepsUnitary_cons {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y)
    (s : QuantumStep X Y dA dB) (ss : List (QuantumStep X Y dA dB)) :
    stepsUnitary x y (s :: ss) = (stepEquiv x y s).trans (stepsUnitary x y ss) := rfl

private theorem applyStep_eq_stepEquiv {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y)
    (s : QuantumStep X Y dA dB) (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    applyStep x y s ψ = stepEquiv x y s ψ := by
  cases s <;> rfl

theorem foldl_applyStep_eq_stepsUnitary {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y)
    (steps : List (QuantumStep X Y dA dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    steps.foldl (fun φ s ↦ applyStep x y s φ) ψ = stepsUnitary x y steps ψ := by
  induction steps generalizing ψ with
  | nil => rfl
  | cons s rest ih =>
    rw [List.foldl_cons, applyStep_eq_stepEquiv, ih]
    rfl

theorem stepsUnitary_append {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y)
    (l₁ l₂ : List (QuantumStep X Y dA dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    stepsUnitary x y (l₁ ++ l₂) ψ = stepsUnitary x y l₂ (stepsUnitary x y l₁ ψ) := by
  induction l₁ generalizing ψ with
  | nil => rfl
  | cons s rest ih =>
    rw [List.cons_append]
    exact ih (stepEquiv x y s ψ)

/-- Adjoint of a `QuantumStep`. -/
@[expose] noncomputable def quantumStepSymm {X Y : Type*} {dA dB : ℕ} :
    QuantumStep X Y dA dB → QuantumStep X Y dA dB
  | .alice U => .alice fun x ↦ (U x).symm
  | .bob V => .bob fun y ↦ (V y).symm

theorem stepsUnitary_reverse_symm {X Y : Type*} {dA dB : ℕ} (x : X) (y : Y)
    (l : List (QuantumStep X Y dA dB))
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    stepsUnitary x y (l.reverse.map quantumStepSymm) (stepsUnitary x y l ψ) = ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s rest ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, stepsUnitary_append]
    have htop : stepsUnitary x y (s :: rest) ψ =
        stepsUnitary x y rest (stepEquiv x y s ψ) := rfl
    rw [htop, ih (stepEquiv x y s ψ)]
    have hinv : stepEquiv x y (quantumStepSymm s) = (stepEquiv x y s).symm := by
      cases s <;> (ext φ ⟨a, c, b⟩; rfl)
    simp [stepsUnitary, hinv]

end Papers.lipics_stacs_2024_39
