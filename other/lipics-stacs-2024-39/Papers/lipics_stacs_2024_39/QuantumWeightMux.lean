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
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.QuantumBinSearch

import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_stacs_2024_39.ClassicalSampling
import Papers.lipics_stacs_2024_39.QuantumQAE
import Papers.lipics_stacs_2024_39.QuantumStep

/-!
# Hamming-Weight Exchange Multiplexer (`altWeightExchange`)

Implements the coherent weight-exchange and controlled-branch multiplexer for Theorem 14:
given a family `Q : Fin (n + 1) × Fin (n + 1) → AltQuantumProto (BitString n) (BitString n)` of
uniform round length `m`, `altWeightExchange Q m hm`:

1. Exchanges `(weight x, weight y)` in `3 * Nat.clog 2 (n + 1)` alternating `[alice, bob]` rounds;
2. Uses `1` controlled preparation round to prepare `(Q (weight x, weight y))`'s post-init state;
3. Executes the `m` rounds and `finalB` of `Q (weight x, weight y)` coherently, achieving exact
   acceptance probability `(Q (weight x, weight y)).toQuantumProtocol.acceptProb x y` in
   `3 * Nat.clog 2 (n + 1) + 1 + m` alternating rounds.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Quantum Finset

section WeightMuxHelpers

private noncomputable def wmFiberLift {κ α γ : Type*} [Fintype κ] [Fintype α] [Fintype γ]
    (e : (κ × α) ≃ γ) (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)) :
    EuclideanSpace ℂ γ ≃ₗᵢ[ℂ] EuclideanSpace ℂ γ :=
  conjUnitary e (controlledFiberUnitary U)

private theorem wmFiberLift_ofLp {κ α γ : Type*} [Fintype κ] [Fintype α] [Fintype γ]
    (e : (κ × α) ≃ γ) (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (ψ : EuclideanSpace ℂ γ) (k : κ) (a : α) :
    (wmFiberLift e U ψ).ofLp (e (k, a)) =
      (U k (WithLp.toLp 2 fun a' ↦ ψ.ofLp (e (k, a')))).ofLp a := by
  dsimp only [wmFiberLift]
  rw [conjUnitary_apply, e.symm_apply_apply, controlledFiberUnitary_apply]
  congr 2

private theorem wmFiberLift_ofLp_mul {κ α γ : Type*} [Fintype κ] [Fintype α] [Fintype γ]
    (e : (κ × α) ≃ γ) (U : κ → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (ψ : EuclideanSpace ℂ γ) (k : κ) (a : α) (s : ℂ) (φ : EuclideanSpace ℂ α)
    (hψ : ∀ a', ψ.ofLp (e (k, a')) = s * φ.ofLp a') :
    (wmFiberLift e U ψ).ofLp (e (k, a)) = s * (U k φ).ofLp a := by
  rw [wmFiberLift_ofLp]
  have hvec : (WithLp.toLp 2 fun a' ↦ ψ.ofLp (e (k, a'))) = s • φ := by
    ext a'; simp [hψ a']
  rw [hvec, (U k).map_smul]; rfl

private theorem wmMeasureProb_filter_univ {α β : Type*} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × Bool × β)) (S : Finset (Bool × β)) :
    measureProb ψ (@Finset.filter _ (fun p : α × Bool × β ↦ (p.2.1, p.2.2) ∈ S)
        (Classical.decPred _) Finset.univ) =
      ∑ a : α, ∑ c : Bool, ∑ b : β,
        @ite ℝ ((c, b) ∈ S) (Classical.propDecidable _) (‖ψ.ofLp (a, c, b)‖ ^ 2) 0 := by
  classical
  rw [measureProb, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]

private noncomputable def sumLeftUnitary {α γ : Type} [Fintype α] [Fintype γ]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ (α ⊕ γ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α ⊕ γ) where
  toFun ψ := WithLp.toLp 2 fun
    | .inl a => (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (.inl a'))).ofLp a
    | .inr c => ψ.ofLp (.inr c)
  invFun ψ := WithLp.toLp 2 fun
    | .inl a => (U.symm (WithLp.toLp 2 fun a' ↦ ψ.ofLp (.inl a'))).ofLp a
    | .inr c => ψ.ofLp (.inr c)
  left_inv ψ := by
    ext x
    cases x with
    | inl a =>
      have h : (WithLp.toLp 2 fun a' ↦
          (U (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (.inl a''))).ofLp a') =
          U (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (.inl a'')) := rfl
      change (U.symm _).ofLp a = ψ.ofLp (.inl a)
      rw [h, U.symm_apply_apply]
    | inr c => rfl
  right_inv ψ := by
    ext x
    cases x with
    | inl a =>
      have h : (WithLp.toLp 2 fun a' ↦
          (U.symm (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (.inl a''))).ofLp a') =
          U.symm (WithLp.toLp 2 fun a'' ↦ ψ.ofLp (.inl a'')) := rfl
      change (U _).ofLp a = ψ.ofLp (.inl a)
      rw [h, U.apply_symm_apply]
    | inr c => rfl
  map_add' ψ₁ ψ₂ := by
    ext x
    cases x with
    | inl a =>
      have h : (WithLp.toLp 2 fun a' ↦ (ψ₁ + ψ₂).ofLp (.inl a')) =
          (WithLp.toLp 2 fun a' ↦ ψ₁.ofLp (.inl a')) +
          (WithLp.toLp 2 fun a' ↦ ψ₂.ofLp (.inl a')) := rfl
      change (U _).ofLp a = (U _).ofLp a + (U _).ofLp a
      rw [h, U.map_add]; rfl
    | inr c => rfl
  map_smul' r ψ := by
    ext x
    cases x with
    | inl a =>
      have h : (WithLp.toLp 2 fun a' ↦ (r • ψ).ofLp (.inl a')) =
          r • (WithLp.toLp 2 fun a' ↦ ψ.ofLp (.inl a')) := rfl
      change (U _).ofLp a = r * (U _).ofLp a
      rw [h, U.map_smul]; rfl
    | inr c => rfl
  norm_map' ψ := by
    have hsq : ‖WithLp.toLp 2 (fun x : α ⊕ γ ↦
        match x with
        | .inl a => (U (WithLp.toLp 2 fun a' ↦ ψ.ofLp (.inl a'))).ofLp a
        | .inr c => ψ.ofLp (.inr c))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      have hU := congrArg (· ^ 2) (U.norm_map (WithLp.toLp 2 fun a' ↦ ψ.ofLp (.inl a')))
      simp only [EuclideanSpace.norm_sq_eq] at hU
      rw [hU]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def finProdLeftEquiv (d D : ℕ) (hd : d ≤ D) :
    ((Fin d × Bool) ⊕ (Fin (D - d) × Bool)) ≃ (Fin D × Bool) where
  toFun
    | .inl (i, c) => (Fin.castLE hd i, c)
    | .inr (j, c) => (⟨d + j.val, by omega⟩, c)
  invFun p :=
    if h : p.1.val < d then .inl (⟨p.1.val, h⟩, p.2)
    else .inr (⟨p.1.val - d, by omega⟩, p.2)
  left_inv x := by
    rcases x with ⟨i, c⟩ | ⟨j, c⟩
    · simp [i.isLt]
    · have hnot : ¬ d + j.val < d := by omega
      simp [hnot]
  right_inv p := by
    by_cases h : p.1.val < d
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by simp [Nat.add_sub_cancel' (not_lt.mp h)])) rfl

private def finBoolProdLeftEquiv (d D : ℕ) (hd : d ≤ D) :
    ((Bool × Fin d) ⊕ (Bool × Fin (D - d))) ≃ (Bool × Fin D) where
  toFun
    | .inl (c, i) => (c, Fin.castLE hd i)
    | .inr (c, j) => (c, ⟨d + j.val, by omega⟩)
  invFun p :=
    if h : p.2.val < d then .inl (p.1, ⟨p.2.val, h⟩)
    else .inr (p.1, ⟨p.2.val - d, by omega⟩)
  left_inv x := by
    rcases x with ⟨c, i⟩ | ⟨c, j⟩
    · simp [i.isLt]
    · have hnot : ¬ d + j.val < d := by omega
      simp [hnot]
  right_inv p := by
    by_cases h : p.2.val < d
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by simp [Nat.add_sub_cancel' (not_lt.mp h)]))

private noncomputable def extendAliceCh (d D : ℕ) (hd : d ≤ D)
    (U : EuclideanSpace ℂ (Fin d × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d × Bool)) :
    EuclideanSpace ℂ (Fin D × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin D × Bool) :=
  conjUnitary (finProdLeftEquiv d D hd) (sumLeftUnitary U)

private noncomputable def extendBobCh (d D : ℕ) (hd : d ≤ D)
    (V : EuclideanSpace ℂ (Bool × Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin d)) :
    EuclideanSpace ℂ (Bool × Fin D) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin D) :=
  conjUnitary (finBoolProdLeftEquiv d D hd) (sumLeftUnitary V)

private theorem extendAliceCh_ofLp_lt {d D : ℕ} (hd : d ≤ D)
    (U : EuclideanSpace ℂ (Fin d × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d × Bool))
    (ψ : EuclideanSpace ℂ (Fin D × Bool)) (i : Fin D) (hi : i.val < d) (c : Bool) :
    (extendAliceCh d D hd U ψ).ofLp (i, c) =
      (U (WithLp.toLp 2 fun q : Fin d × Bool ↦ ψ.ofLp (Fin.castLE hd q.1, q.2))).ofLp
        (⟨i.val, hi⟩, c) := by
  dsimp only [extendAliceCh]
  rw [conjUnitary_apply]
  change (sumLeftUnitary U (equivUnitary _ ψ)).ofLp ((finProdLeftEquiv d D hd).symm (i, c)) = _
  simp only [finProdLeftEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]
  exact congrArg (fun x ↦ x.ofLp (⟨i.val, hi⟩, c))
    (congrArg U (by ext ⟨i', c'⟩; rfl))

private theorem extendAliceCh_ofLp_ge {d D : ℕ} (hd : d ≤ D)
    (U : EuclideanSpace ℂ (Fin d × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d × Bool))
    (ψ : EuclideanSpace ℂ (Fin D × Bool)) (i : Fin D) (hi : d ≤ i.val) (c : Bool) :
    (extendAliceCh d D hd U ψ).ofLp (i, c) = ψ.ofLp (i, c) := by
  dsimp only [extendAliceCh]
  rw [conjUnitary_apply]
  change (sumLeftUnitary U (equivUnitary _ ψ)).ofLp ((finProdLeftEquiv d D hd).symm (i, c)) = _
  have hnot : ¬ i.val < d := Nat.not_lt.mpr hi
  simp only [finProdLeftEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
  change (equivUnitary (finProdLeftEquiv d D hd).symm ψ).ofLp (.inr (⟨i.val - d, _⟩, c)) = _
  rw [equivUnitary_apply]
  change ψ.ofLp (finProdLeftEquiv d D hd (.inr (⟨i.val - d, _⟩, c))) = ψ.ofLp (i, c)
  exact congrArg ψ.ofLp (Prod.ext (Fin.ext (by
    dsimp [finProdLeftEquiv]
    simp [Nat.add_sub_cancel' hi])) rfl)

private theorem extendBobCh_ofLp_lt {d D : ℕ} (hd : d ≤ D)
    (V : EuclideanSpace ℂ (Bool × Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin d))
    (ψ : EuclideanSpace ℂ (Bool × Fin D)) (c : Bool) (i : Fin D) (hi : i.val < d) :
    (extendBobCh d D hd V ψ).ofLp (c, i) =
      (V (WithLp.toLp 2 fun q : Bool × Fin d ↦ ψ.ofLp (q.1, Fin.castLE hd q.2))).ofLp
        (c, ⟨i.val, hi⟩) := by
  dsimp only [extendBobCh]
  rw [conjUnitary_apply]
  change (sumLeftUnitary V (equivUnitary _ ψ)).ofLp ((finBoolProdLeftEquiv d D hd).symm (c, i)) = _
  simp only [finBoolProdLeftEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]
  exact congrArg (fun x ↦ x.ofLp (c, ⟨i.val, hi⟩))
    (congrArg V (by ext ⟨c', i'⟩; rfl))

private theorem extendBobCh_ofLp_ge {d D : ℕ} (hd : d ≤ D)
    (V : EuclideanSpace ℂ (Bool × Fin d) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × Fin d))
    (ψ : EuclideanSpace ℂ (Bool × Fin D)) (c : Bool) (i : Fin D) (hi : d ≤ i.val) :
    (extendBobCh d D hd V ψ).ofLp (c, i) = ψ.ofLp (c, i) := by
  dsimp only [extendBobCh]
  rw [conjUnitary_apply]
  change (sumLeftUnitary V (equivUnitary _ ψ)).ofLp ((finBoolProdLeftEquiv d D hd).symm (c, i)) = _
  have hnot : ¬ i.val < d := Nat.not_lt.mpr hi
  simp only [finBoolProdLeftEquiv, Equiv.coe_fn_symm_mk, hnot, ↓reduceDIte]
  change (equivUnitary (finBoolProdLeftEquiv d D hd).symm ψ).ofLp (.inr (c, ⟨i.val - d, _⟩)) = _
  rw [equivUnitary_apply]
  change ψ.ofLp (finBoolProdLeftEquiv d D hd (.inr (c, ⟨i.val - d, _⟩))) = ψ.ofLp (c, i)
  exact congrArg ψ.ofLp (Prod.ext rfl (Fin.ext (by
    dsimp [finBoolProdLeftEquiv]
    simp [Nat.add_sub_cancel' hi])))

private noncomputable def padVec (D d : ℕ) (_hd : d ≤ D) (v : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (Fin D) :=
  WithLp.toLp 2 fun i ↦ if hi : i.val < d then v.ofLp ⟨i.val, hi⟩ else 0

private theorem norm_padVec {D d : ℕ} (hd : d ≤ D) (v : EuclideanSpace ℂ (Fin d)) :
    ‖padVec D d hd v‖ = ‖v‖ := by
  have hsq : ‖padVec D d hd v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hL : (∑ i : Fin D, ‖(padVec D d hd v).ofLp i‖ ^ 2) =
        ∑ i : Fin d, ‖v.ofLp i‖ ^ 2 := by
      let eFin : Fin d ⊕ Fin (D - d) ≃ Fin D :=
        { toFun := fun
            | .inl i => Fin.castLE hd i
            | .inr j => ⟨d + j.val, by omega⟩
          invFun := fun i ↦
            if h : i.val < d then .inl ⟨i.val, h⟩ else .inr ⟨i.val - d, by omega⟩
          left_inv := fun
            | .inl i => by simp [i.isLt]
            | .inr j => by
              have hnot : ¬ d + j.val < d := by omega
              simp [hnot]
          right_inv := fun i ↦ by
            by_cases h : i.val < d
            · simp [h]
            · simp only [h, ↓reduceDIte]
              exact Fin.ext (by simp [Nat.add_sub_cancel' (not_lt.mp h)]) }
      let g : Fin d ⊕ Fin (D - d) → ℝ := fun
        | .inl i => ‖v.ofLp i‖ ^ 2
        | .inr _ => 0
      rw [← Fintype.sum_equiv eFin g (fun i ↦ ‖(padVec D d hd v).ofLp i‖ ^ 2) fun x ↦ by
          rcases x with i | j
          · simp [eFin, padVec, i.isLt, g]
          · have hnot : ¬ d + j.val < d := by omega
            simp [eFin, padVec, hnot, g]]
      rw [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
    exact hL
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Complex phase-adjusted Householder unitary mapping `ketBasis e₀` to `v`. -/
private noncomputable def vecPrepUnitary {α : Type*} [Fintype α] [DecidableEq α]
    (e₀ : α) (v : EuclideanSpace ℂ α) (_hv : ‖v‖ = 1) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  let c : ℂ := v.ofLp e₀
  let ω : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  let v' : EuclideanSpace ℂ α := (star ω) • v
  let w : EuclideanSpace ℂ α := ketBasis e₀ - v'
  if h1 : ‖c‖ = 1 then
    have hω_mul : ω * star ω = 1 := by
      dsimp [ω]
      split_ifs with hc
      · simp
      · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hc)
        rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, sq]
        push_cast
        exact div_self (mul_ne_zero hn hn)
    have hω : star ω * ω = 1 := by rw [mul_comm, hω_mul]
    have hωn : ‖ω‖ = 1 := by
      dsimp [ω]
      split_ifs with hc
      · simp
      · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hc)]
    { toFun := fun x ↦ ω • x
      invFun := fun y ↦ (star ω) • y
      left_inv := fun x ↦ by dsimp only; rw [smul_smul, hω, one_smul]
      right_inv := fun y ↦ by dsimp only; rw [smul_smul, hω_mul, one_smul]
      map_add' := fun x y ↦ smul_add ω x y
      map_smul' := fun r x ↦ smul_comm ω r x
      norm_map' := fun x ↦ by
        change ‖ω • x‖ = ‖x‖
        rw [norm_smul, hωn, one_mul] }
  else
    let kR : ℝ := 2 / ‖w‖ ^ 2
    let k : ℂ := (kR : ℂ)
    have hω_mul : ω * star ω = 1 := by
      dsimp [ω]
      split_ifs with hc
      · simp
      · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hc)
        rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, sq]
        push_cast
        exact div_self (mul_ne_zero hn hn)
    have hω : star ω * ω = 1 := by rw [mul_comm, hω_mul]
    have hωn : ‖ω‖ = 1 := by
      dsimp [ω]
      split_ifs with hc
      · simp
      · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hc)]
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hv' : v' = ketBasis e₀ := (sub_eq_zero.mp hw0).symm
      have hv'n : ‖v'.ofLp e₀‖ = ‖c‖ := by simp [v', hωn, c]
      have hkn : ‖(ketBasis e₀).ofLp e₀‖ = 1 := by simp [ketBasis_apply]
      have hr1 : ‖c‖ = 1 :=
        hv'n.symm.trans ((congrArg (fun u : EuclideanSpace ℂ α ↦ ‖u.ofLp e₀‖) hv').trans hkn)
      exact h1 hr1
    have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)
    have hw2 : (‖w‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hw2_ne
    have hself : k * inner ℂ w w = 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      dsimp [k, kR]
      push_cast
      exact div_mul_cancel₀ 2 hw2
    { toFun := fun x ↦ ω • (x - (k * inner ℂ w x) • w)
      invFun := fun y ↦ (star ω) • y - (k * inner ℂ w ((star ω) • y)) • w
      left_inv := fun x ↦ by
        dsimp only
        set t := k * inner ℂ w x
        set z := x - t • w
        have hsw : (star ω) • (ω • z) = z := by rw [smul_smul, hω, one_smul]
        rw [hsw]
        have hinn : k * inner ℂ w z = -t := by
          calc k * inner ℂ w z
              = k * (inner ℂ w x - t * inner ℂ w w) := by
                  dsimp [z]; rw [inner_sub_right, inner_smul_right]
            _ = k * inner ℂ w x - t * (k * inner ℂ w w) := by ring
            _ = t - t * 2 := by rw [hself]
            _ = -t := by ring
        rw [hinn, neg_smul, sub_neg_eq_add]
        dsimp [z]; abel
      right_inv := fun y ↦ by
        dsimp only
        set u := (star ω) • y
        set t := k * inner ℂ w u
        set z := u - t • w
        have hinn : k * inner ℂ w z = -t := by
          have hs : inner ℂ w z = inner ℂ w u - t * inner ℂ w w := by
            dsimp [z]
            rw [inner_sub_right, show inner ℂ w (t • w) =
              t * inner ℂ w w from inner_smul_right w w t]
          rw [hs, mul_sub]
          calc k * inner ℂ w u - k * (t * inner ℂ w w)
              = t - t * (k * inner ℂ w w) := by dsimp [t, u]; rw [inner_smul_right]; ring
            _ = t - t * 2 := by rw [hself]
            _ = -t := by ring
        rw [hinn, neg_smul, sub_neg_eq_add]
        have hz : z + t • w = u := by dsimp [z]; abel
        rw [hz, smul_smul, hω_mul, one_smul]
      map_add' := fun x y ↦ by
        ext i; simp [inner_add_right]; ring
      map_smul' := fun r x ↦ by
        ext i; simp [inner_smul_right]; ring
      norm_map' := fun x ↦ by
        have hsq : ‖x - (k * inner ℂ w x) • w‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [norm_sub_sq (𝕜 := ℂ) x ((k * inner ℂ w x) • w)]
          have hn2 : ‖(k * inner ℂ w x) • w‖ ^ 2 =
              4 / ‖w‖ ^ 2 * ‖inner ℂ w x‖ ^ 2 := by
            rw [norm_smul, norm_mul, mul_pow, mul_pow]
            dsimp [k, kR]
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            field_simp [hw2_ne]
            ring
          have hre : 2 * RCLike.re (inner ℂ x ((k * inner ℂ w x) • w)) =
              4 / ‖w‖ ^ 2 * ‖inner ℂ w x‖ ^ 2 := by
            rw [inner_smul_right]
            have hzz : inner ℂ w x * inner ℂ x w = ((‖inner ℂ w x‖ ^ 2 : ℝ) : ℂ) := by
              rw [← inner_conj_symm x w, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [show k * inner ℂ w x * inner ℂ x w = k * (inner ℂ w x * inner ℂ x w) by ring, hzz]
            dsimp [k, kR]
            rw [show ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * ((‖inner ℂ w x‖ ^ 2 : ℝ) : ℂ) =
              ((2 / ‖w‖ ^ 2 * ‖inner ℂ w x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
            change 2 * (Complex.re ((2 / ‖w‖ ^ 2 * ‖inner ℂ w x‖ ^ 2 : ℝ) : ℂ)) = _
            rw [Complex.ofReal_re]
            ring
          linarith
        have hn : ‖x - (k * inner ℂ w x) • w‖ = ‖x‖ :=
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
        change ‖ω • (x - (k * inner ℂ w x) • w)‖ = ‖x‖
        rw [norm_smul, hωn, one_mul, hn] }

private theorem vecPrepUnitary_apply_ketBasis {α : Type*} [Fintype α] [DecidableEq α]
    (e₀ : α) (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) :
    vecPrepUnitary e₀ v hv (ketBasis e₀) = v := by
  let c : ℂ := v.ofLp e₀
  let ω : ℂ := if c = 0 then 1 else c / (‖c‖ : ℂ)
  let v' : EuclideanSpace ℂ α := (star ω) • v
  let w : EuclideanSpace ℂ α := ketBasis e₀ - v'
  have hω_mul : ω * star ω = 1 := by
    dsimp [ω]
    split_ifs with hc
    · simp
    · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hc)
      rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, sq]
      push_cast
      exact div_self (mul_ne_zero hn hn)
  have hωn : ‖ω‖ = 1 := by
    dsimp [ω]
    split_ifs with hc
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hc)]
  have hv'_norm : ‖v'‖ = 1 := by simp [v', norm_smul, hωn, hv]
  have hv'_e0 : v'.ofLp e₀ = (‖c‖ : ℂ) := by
    dsimp [v', ω]
    split_ifs with hc
    · simp [c, hc]
    · have hn : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hc)
      change (star (c / (‖c‖ : ℂ))) * c = _
      rw [Complex.star_def, map_div₀]
      have hsr : (starRingEnd ℂ) (‖c‖ : ℂ) = (‖c‖ : ℂ) := Complex.conj_ofReal _
      rw [hsr, div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      field_simp [hn]
  dsimp only [vecPrepUnitary]
  by_cases h1 : ‖c‖ = 1
  · have h1' : ‖v.ofLp e₀‖ = 1 := h1
    simp only [h1', ↓reduceDIte]
    have hω_eq : (if v.ofLp e₀ = 0 then (1 : ℂ) else v.ofLp e₀ / ↑(1 : ℝ)) = ω := by
      dsimp [ω, c]; rw [h1]; simp
    change (if v.ofLp e₀ = 0 then (1 : ℂ) else v.ofLp e₀ / ↑(1 : ℝ)) • ketBasis e₀ = v
    rw [hω_eq]
    suffices h : ketBasis e₀ = v' by
      rw [h, smul_smul, hω_mul, one_smul]
    ext i
    by_cases hi : i = e₀
    · subst hi; simp [ketBasis_apply, hv'_e0, h1]
    · have hsum1 : ∑ j : α, ‖v'.ofLp j‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hv'_norm, one_pow]
      have hsplit : ‖v'.ofLp e₀‖ ^ 2 +
          ∑ j ∈ Finset.univ.erase e₀, ‖v'.ofLp j‖ ^ 2 = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun j ↦ ‖v'.ofLp j‖ ^ 2)
          (Finset.mem_univ e₀)]
        exact hsum1
      have he0 : ‖v'.ofLp e₀‖ ^ 2 = 1 := by simp [hv'_e0, h1]
      have hrest : ∑ j ∈ Finset.univ.erase e₀, ‖v'.ofLp j‖ ^ 2 = 0 := by linarith
      have hi0 : ‖v'.ofLp i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hrest i
          (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      have hvi0 : v'.ofLp i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      simp [ketBasis_apply, hi, hvi0]
  · have h1' : ¬‖v.ofLp e₀‖ = 1 := h1
    simp only [h1', ↓reduceDIte]
    change ω • (ketBasis e₀ - (((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * inner ℂ w (ketBasis e₀)) • w) = v
    have hin_ve : inner ℂ v' (ketBasis e₀) = (‖c‖ : ℂ) := by
      rw [inner_ketBasis_right, hv'_e0]
      exact Complex.conj_ofReal _
    have hin_ev : inner ℂ (ketBasis e₀) v' = (‖c‖ : ℂ) := by
      rw [inner_ketBasis_left, hv'_e0]
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - ‖c‖) := by
      rw [norm_sub_sq (𝕜 := ℂ) (ketBasis e₀) v', norm_ketBasis, hv'_norm, hin_ev]
      change 1 ^ 2 - 2 * Complex.re (‖c‖ : ℂ) + 1 ^ 2 = _
      rw [Complex.ofReal_re]
      ring
    have hlt1 : ‖c‖ < 1 := by
      exact lt_of_le_of_ne (by
        have hsqle : ‖v'.ofLp e₀‖ ^ 2 ≤ ‖v'‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun j ↦ ‖v'.ofLp j‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ e₀)
        rw [hv'_norm, hv'_e0, Complex.norm_real, norm_norm] at hsqle
        nlinarith [norm_nonneg c]) h1
    have h1mc_ne : (1 - (‖c‖ : ℂ)) ≠ 0 := by
      intro hz
      have : (1 - ‖c‖ : ℝ) = 0 := by exact_mod_cast hz
      linarith
    have hin_we : inner ℂ w (ketBasis e₀) = (1 : ℂ) - (‖c‖ : ℂ) := by
      dsimp [w]
      rw [inner_sub_left, inner_self_eq_norm_sq_to_K, norm_ketBasis, hin_ve]
      simp
    have hcoef : ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * inner ℂ w (ketBasis e₀) = 1 := by
      rw [hw_sq, hin_we]
      push_cast
      field_simp [h1mc_ne]
    rw [hcoef, one_smul]
    dsimp [w]
    rw [sub_sub_cancel, smul_smul, hω_mul, one_smul]

end WeightMuxHelpers

section WeightExchange

private def xorAliceChPerm {α : Type*} (b : Bool) : (α × Bool) ≃ (α × Bool) where
  toFun p := (p.1, p.2 ^^ b)
  invFun p := (p.1, p.2 ^^ b)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def swapBobChPerm {dW dB : ℕ} (j : Fin dW) :
    (Bool × (BitString dW × Fin dB)) ≃ (Bool × (BitString dW × Fin dB)) where
  toFun p := (p.2.1 j, (Function.update p.2.1 j p.1, p.2.2))
  invFun q := (q.2.1 j, (Function.update q.2.1 j q.1, q.2.2))
  left_inv p := by
    refine Prod.ext (by simp) (Prod.ext ?_ rfl)
    ext i
    by_cases hi : i = j <;> simp [hi]
  right_inv q := by
    refine Prod.ext (by simp) (Prod.ext ?_ rfl)
    ext i
    by_cases hi : i = j <;> simp [hi]

private def xorBobChPerm {β : Type*} (b : Bool) : (Bool × β) ≃ (Bool × β) where
  toFun p := (p.1 ^^ b, p.2)
  invFun p := (p.1 ^^ b, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private def swapAliceChPerm {dW dA : ℕ} (j : Fin dW) :
    ((BitString dW × Fin dA) × Bool) ≃ ((BitString dW × Fin dA) × Bool) where
  toFun p := ((Function.update p.1.1 j p.2, p.1.2), p.1.1 j)
  invFun q := ((Function.update q.1.1 j q.2, q.1.2), q.1.1 j)
  left_inv p := by
    refine Prod.ext (Prod.ext ?_ rfl) (by simp)
    ext i
    by_cases hi : i = j <;> simp [hi]
  right_inv q := by
    refine Prod.ext (Prod.ext ?_ rfl) (by simp)
    ext i
    by_cases hi : i = j <;> simp [hi]

private def decodeWeight (n dW : ℕ) (bs : BitString dW) : Fin (n + 1) :=
  ⟨min n (bitsToNat bs), Nat.lt_succ_of_le (min_le_left _ _)⟩

private theorem decodeWeight_natToBits {n : ℕ} (k : Fin (n + 1)) :
    decodeWeight n (Nat.clog 2 (n + 1)) (natToBits (Nat.clog 2 (n + 1)) k.val) = k := by
  have hk_lt : k.val < 2 ^ Nat.clog 2 (n + 1) :=
    lt_of_lt_of_le k.isLt (Nat.le_pow_clog (by decide) (n + 1))
  dsimp [decodeWeight]
  ext
  simp only [bitsToNat_natToBits _ _ hk_lt, min_eq_right (Nat.le_of_lt_succ k.isLt)]

private def wmAlicePrepEquiv (dW DA : ℕ) :
    ((BitString dW × Bool) × Fin DA) ≃ ((BitString dW × Fin DA) × Bool) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def wmBobPrepEquiv (dW DB : ℕ) :
    ((BitString dW × Bool) × Fin DB) ≃ (Bool × (BitString dW × Fin DB)) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun q := ((q.2.1, q.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private def wmAliceChEquiv (dW DA : ℕ) :
    (BitString dW × (Fin DA × Bool)) ≃ ((BitString dW × Fin DA) × Bool) where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun q := (q.1.1, (q.1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def wmBobChEquiv (dW DB : ℕ) :
    (BitString dW × (Bool × Fin DB)) ≃ (Bool × (BitString dW × Fin DB)) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exchange Hamming weights `(weight x, weight y)` in `3 * Nat.clog 2 (n + 1)` rounds, prepare
`Q (weight x, weight y)`'s initial state in `1` round, and execute `Q (weight x, weight y)` in
`m` alternating rounds. -/
noncomputable def altWeightExchange {n : ℕ}
    (Q : Fin (n + 1) × Fin (n + 1) → AltQuantumProto (BitString n) (BitString n))
    (m : ℕ) (hm : ∀ k, (Q k).rounds.length = m) :
    AltQuantumProto (BitString n) (BitString n) :=
  let dW := Nat.clog 2 (n + 1)
  let DA := max 1 ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).sup fun k ↦ (Q k).dA)
  let DB := max 1 ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).sup fun k ↦ (Q k).dB)
  have hDA_pos : 0 < DA := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hDB_pos : 0 < DB := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hdA : ∀ k, (Q k).dA ≤ DA := fun k ↦
    le_trans (Finset.le_sup (f := fun k ↦ (Q k).dA) (Finset.mem_univ k)) (le_max_right _ _)
  have hdB : ∀ k, (Q k).dB ≤ DB := fun k ↦
    le_trans (Finset.le_sup (f := fun k ↦ (Q k).dB) (Finset.mem_univ k)) (le_max_right _ _)
  let α := BitString dW × Fin DA
  let β := BitString dW × Fin DB
  let eA : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let eB : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let initA_vec : EuclideanSpace ℂ α := ketBasis (fun _ ↦ false, ⟨0, hDA_pos⟩)
  let initB_vec : EuclideanSpace ℂ β := ketBasis (fun _ ↦ false, ⟨0, hDB_pos⟩)
  have hA : ‖initA_vec‖ = 1 := norm_ketBasis _
  have hB : ‖initB_vec‖ = 1 := norm_ketBasis _
  let initA : BitString n → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :=
    fun _ ↦ LinearIsometryEquiv.refl _ _
  let initB : BitString n → (EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ β) :=
    fun _ ↦ LinearIsometryEquiv.refl _ _
  let sendA : List ((BitString n →
    (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (BitString n → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))) :=
    (List.finRange dW).map fun j ↦
      (fun x ↦ permUnitary (xorAliceChPerm (natToBits dW (weight x) j)),
       fun _ ↦ permUnitary (swapBobChPerm j))
  let sendB : List ((BitString n →
    (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (BitString n → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))) :=
    (List.finRange dW).flatMap fun j ↦
      [ (fun _ ↦ LinearIsometryEquiv.refl _ _,
         fun y ↦ permUnitary (xorBobChPerm (natToBits dW (weight y) j))),
        (fun _ ↦ permUnitary (swapAliceChPerm j),
         fun _ ↦ LinearIsometryEquiv.refl _ _) ]
  let prep : List ((BitString n →
    (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (BitString n → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))) :=
    [ (fun x ↦ wmFiberLift (wmAlicePrepEquiv dW DA) fun (bA, _) ↦
          let k : Fin (n + 1) × Fin (n + 1) :=
            (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩, decodeWeight n dW bA)
          let v := padVec DA (Q k).dA (hdA k) ((Q k).initA x (Q k).initA_vec)
          have hv : ‖v‖ = 1 := by
            rw [norm_padVec, (Q k).initA x |>.norm_map, (Q k).norm_initA]
          vecPrepUnitary ⟨0, hDA_pos⟩ v hv,
       fun y ↦ wmFiberLift (wmBobPrepEquiv dW DB) fun (aB, _) ↦
          let k : Fin (n + 1) × Fin (n + 1) :=
            (decodeWeight n dW aB, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)
          let v := padVec DB (Q k).dB (hdB k) ((Q k).initB y (Q k).initB_vec)
          have hv : ‖v‖ = 1 := by
            rw [norm_padVec, (Q k).initB y |>.norm_map, (Q k).norm_initB]
          vecPrepUnitary ⟨0, hDB_pos⟩ v hv) ]
  let sim : List ((BitString n →
      (EuclideanSpace ℂ (α × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (α × Bool))) ×
      (BitString n → (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)))) :=
    (List.finRange m).map fun t ↦
      (fun x ↦ wmFiberLift (wmAliceChEquiv dW DA) fun bA ↦
          let k : Fin (n + 1) × Fin (n + 1) :=
            (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩, decodeWeight n dW bA)
          extendAliceCh (Q k).dA DA (hdA k)
            (((Q k).rounds[t.val]'(by rw [hm k]; exact t.isLt)).1 x),
       fun y ↦ wmFiberLift (wmBobChEquiv dW DB) fun aB ↦
          let k : Fin (n + 1) × Fin (n + 1) :=
            (decodeWeight n dW aB, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)
          extendBobCh (Q k).dB DB (hdB k)
            (((Q k).rounds[t.val]'(by rw [hm k]; exact t.isLt)).2 y))
  let finalB : BitString n →
      (EuclideanSpace ℂ (Bool × β) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bool × β)) :=
    fun y ↦ wmFiberLift (wmBobChEquiv dW DB) fun aB ↦
      let k : Fin (n + 1) × Fin (n + 1) :=
        (decodeWeight n dW aB, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)
      extendBobCh (Q k).dB DB (hdB k) ((Q k).finalB y)
  let accept : BitString n → Finset (Bool × β) := fun y ↦ by
    classical
    exact Finset.univ.filter fun cb : Bool × β ↦
      let k : Fin (n + 1) × Fin (n + 1) :=
        (decodeWeight n dW cb.2.1, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)
      if h : cb.2.2.val < (Q k).dB then
        (cb.1, ⟨cb.2.2.val, h⟩) ∈ (Q k).accept y
      else false
  mkAltProto eA eB initA_vec initB_vec hA hB initA initB (sendA ++ sendB ++ prep ++ sim)
    finalB accept

private theorem alt_finalState_eq {X Y : Type*} (P : AltQuantumProto X Y) (x : X) (y : Y) :
    P.toQuantumProtocol.finalState x y =
      genLiftBobCh (P.finalB y) (genRoundsState x y P.rounds
        (genLiftBobWs (P.initB y) (genLiftAliceWs (P.initA x)
          (genInitState P.initA_vec P.initB_vec)))) := by
  change liftBobChannel (P.finalB y)
      ((P.rounds.flatMap fun r ↦ [QuantumStep.alice r.1, QuantumStep.bob r.2]).foldl
        (fun ψ s ↦ applyStep x y s ψ)
        (liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x)
          (WithLp.toLp 2 fun p : Fin P.dA × Bool × Fin P.dB ↦
            if p.2.1 then 0 else P.initA_vec.ofLp p.1 * P.initB_vec.ofLp p.2.2)))) = _
  rw [foldl_applyStep_eq_stepsUnitary]
  have hinit : liftBobWorkspace (P.initB y) (liftAliceWorkspace (P.initA x)
      (WithLp.toLp 2 fun p : Fin P.dA × Bool × Fin P.dB ↦
        if p.2.1 then 0 else P.initA_vec.ofLp p.1 * P.initB_vec.ofLp p.2.2)) =
      genLiftBobWs (P.initB y) (genLiftAliceWs (P.initA x)
        (genInitState P.initA_vec P.initB_vec)) := by
    ext ⟨a, c, b⟩
    cases c <;> rfl
  rw [hinit]
  have hsteps : ∀ (rs : List _) (ψ : EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB)),
      stepsUnitary x y (rs.flatMap fun r ↦ [QuantumStep.alice r.1, QuantumStep.bob r.2]) ψ =
        genRoundsState x y rs ψ := by
    intro rs
    induction rs with
    | nil => intro ψ; rfl
    | cons r rest ih =>
      intro ψ
      rw [List.flatMap_cons, stepsUnitary_append]
      exact ih _
  exact congrArg (liftBobChannel (P.finalB y)) (hsteps P.rounds _)

@[simp] theorem rounds_length_altWeightExchange {n : ℕ}
    (Q : Fin (n + 1) × Fin (n + 1) → AltQuantumProto (BitString n) (BitString n))
    (m : ℕ) (hm : ∀ k, (Q k).rounds.length = m) :
    (altWeightExchange Q m hm).rounds.length = 3 * Nat.clog 2 (n + 1) + 1 + m := by
  dsimp only [altWeightExchange]
  erw [rounds_length_mkAltProto]
  rw [List.length_append, List.length_append, List.length_append,
    List.length_map, List.length_finRange, List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.length_cons, List.length_nil]
  have hsum2 : ∀ {γ : Type} (l : List γ) (f : γ → ℕ),
      (∀ a, f a = 2) → (l.map f).sum = 2 * l.length := fun l f hf ↦ by
    induction l <;> simp [*]; ring
  rw [hsum2 (List.finRange _) (fun _ ↦ 0 + 1 + 1) (fun _ ↦ by omega), List.length_finRange]
  omega

private theorem genLiftAliceCh_perm_ketBasis {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : (α × Bool) ≃ (α × Bool)) (a : α) (c : Bool) (b : β) :
    genLiftAliceCh (permUnitary σ) (ketBasis (a, c, b)) =
      ketBasis ((σ (a, c)).1, (σ (a, c)).2, b) := by
  ext ⟨a', c', b'⟩
  change (ketBasis (a, c, b)).ofLp ((σ.symm (a', c')).1, (σ.symm (a', c')).2, b') = _
  rw [ketBasis_apply, ketBasis_apply]
  have hiff : ((σ.symm (a', c')).1, (σ.symm (a', c')).2, b') = (a, c, b) ↔
      (a', c', b') = ((σ (a, c)).1, (σ (a, c)).2, b) := by
    simp only [Prod.mk.injEq]
    constructor
    · intro ⟨h1, h2, h3⟩
      have hs : σ.symm (a', c') = (a, c) := Prod.ext h1 h2
      have hss : (a', c') = σ (a, c) := (Equiv.symm_apply_eq σ).mp hs
      exact ⟨congrArg Prod.fst hss, congrArg Prod.snd hss, h3⟩
    · intro ⟨h1, h2, h3⟩
      have hs : (a', c') = σ (a, c) := Prod.ext h1 h2
      have hss : σ.symm (a', c') = (a, c) := (Equiv.symm_apply_eq σ).mpr hs
      exact ⟨congrArg Prod.fst hss, congrArg Prod.snd hss, h3⟩
  by_cases hc : (a', c', b') = ((σ (a, c)).1, (σ (a, c)).2, b)
  · simp [hc, hiff.mpr hc]
  · simp [hc, mt hiff.mp hc]

private theorem genLiftBobCh_perm_ketBasis {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : (Bool × β) ≃ (Bool × β)) (a : α) (c : Bool) (b : β) :
    genLiftBobCh (permUnitary σ) (ketBasis (a, c, b)) =
      ketBasis (a, (σ (c, b)).1, (σ (c, b)).2) := by
  ext ⟨a', c', b'⟩
  change (ketBasis (a, c, b)).ofLp (a', (σ.symm (c', b')).1, (σ.symm (c', b')).2) = _
  rw [ketBasis_apply, ketBasis_apply]
  have hiff : (a', (σ.symm (c', b')).1, (σ.symm (c', b')).2) = (a, c, b) ↔
      (a', c', b') = (a, (σ (c, b)).1, (σ (c, b)).2) := by
    constructor <;> intro h
    · have ha : a' = a := congrArg Prod.fst h
      have h1 : σ.symm (c', b') = (c, b) := congrArg Prod.snd h
      have h2 : (c', b') = σ (c, b) := (Equiv.symm_apply_eq σ).mp h1
      exact Prod.ext ha h2
    · have ha : a' = a := congrArg Prod.fst h
      have h1 : (c', b') = σ (c, b) := congrArg Prod.snd h
      have h2 : σ.symm (c', b') = (c, b) := (Equiv.symm_apply_eq σ).mpr h1
      exact Prod.ext ha h2
  by_cases hc : (a', c', b') = (a, (σ (c, b)).1, (σ (c, b)).2)
  · simp [hc, hiff.mpr hc]
  · simp [hc, mt hiff.mp hc]

private def prefBits (dW w t : ℕ) : BitString dW :=
  fun i ↦ if i.val < t then natToBits dW w i else false

private theorem prefBits_zero (dW w : ℕ) : prefBits dW w 0 = fun _ ↦ false := by
  ext i; simp [prefBits]

private theorem prefBits_self (dW w : ℕ) : prefBits dW w dW = natToBits dW w := by
  ext i; simp [prefBits, i.isLt]

private theorem prefBits_at_ge (dW w t : ℕ) (i : Fin dW) (hi : t ≤ i.val) :
    prefBits dW w t i = false := by
  simp [prefBits, Nat.not_lt.mpr hi]

private theorem update_prefBits_succ (dW w t : ℕ) (ht : t < dW) :
    Function.update (prefBits dW w t) ⟨t, ht⟩ (natToBits dW w ⟨t, ht⟩) =
      prefBits dW w (t + 1) := by
  ext i
  by_cases hi : i = ⟨t, ht⟩
  · subst hi; simp [prefBits]
  · have hval : i.val ≠ t := fun h ↦ hi (Fin.ext h)
    simp only [Function.update_apply, hi, ↓reduceIte, prefBits]
    have hiff : i.val < t + 1 ↔ i.val < t := by omega
    simp [hiff]

private theorem genLiftAliceCh_refl {α β : Type*} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × Bool × β)) :
    genLiftAliceCh (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (α × Bool))) ψ = ψ := by
  ext ⟨a, c, b⟩; rfl

private theorem genLiftBobCh_refl {α β : Type*} [Fintype α] [Fintype β]
    (ψ : EuclideanSpace ℂ (α × Bool × β)) :
    genLiftBobCh (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Bool × β))) ψ = ψ := by
  ext ⟨a, c, b⟩; rfl

theorem acceptProb_altWeightExchange {n : ℕ}
    (Q : Fin (n + 1) × Fin (n + 1) → AltQuantumProto (BitString n) (BitString n))
    (m : ℕ) (hm : ∀ k, (Q k).rounds.length = m) (x y : BitString n) :
    (altWeightExchange Q m hm).toQuantumProtocol.acceptProb x y =
      (Q (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩,
        ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)).toQuantumProtocol.acceptProb x y := by
  classical
  dsimp only [altWeightExchange]
  rw [mkAltProto_acceptProb]
  set dW := Nat.clog 2 (n + 1)
  set DA := max 1 ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).sup fun k ↦ (Q k).dA)
  set DB := max 1 ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).sup fun k ↦ (Q k).dB)
  have hDA_pos : 0 < DA := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hDB_pos : 0 < DB := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hdA : ∀ k, (Q k).dA ≤ DA := fun k ↦
    le_trans (Finset.le_sup (f := fun k ↦ (Q k).dA) (Finset.mem_univ k)) (le_max_right _ _)
  have hdB : ∀ k, (Q k).dB ≤ DB := fun k ↦
    le_trans (Finset.le_sup (f := fun k ↦ (Q k).dB) (Finset.mem_univ k)) (le_max_right _ _)
  let kX : Fin (n + 1) := ⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩
  let kY : Fin (n + 1) := ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩
  let kStar : Fin (n + 1) × Fin (n + 1) := (kX, kY)
  let aX : BitString dW := natToBits dW (weight x)
  let bY : BitString dW := natToBits dW (weight y)
  -- Helper lemmas for finRange take:
  have htake_fr : ∀ {M t : ℕ} (ht : t < M),
      (List.finRange M).take (t + 1) = (List.finRange M).take t ++ [⟨t, ht⟩] := by
    intro M t ht
    refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
    by_cases hit : i < t
    · have hl : i < ((List.finRange M).take t).length := by simp; omega
      rw [List.getElem_take, List.getElem_append_left hl, List.getElem_take]
    · have hieq : i = t := by simp at hi1; omega
      rcases hieq with rfl
      have hlast :
          ((List.finRange M).take i ++ [⟨i, ht⟩])[i]'(by simp; omega) = ⟨i, ht⟩ := by
        rw [List.getElem_append_right (by simp)]; simp
      rw [List.getElem_take, hlast, List.getElem_finRange]
      ext; simp
  -- Initial post-ws state:
  have hinit0 : genLiftBobWs (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (BitString dW × Fin DB)))
      (genLiftAliceWs (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (BitString dW × Fin DA)))
        (genInitState (ketBasis ((fun _ ↦ false, ⟨0, hDA_pos⟩) : BitString dW × Fin DA))
          (ketBasis ((fun _ ↦ false, ⟨0, hDB_pos⟩) : BitString dW × Fin DB)))) =
      ketBasis (((fun _ ↦ false, ⟨0, hDA_pos⟩) : BitString dW × Fin DA), false,
        ((fun _ ↦ false, ⟨0, hDB_pos⟩) : BitString dW × Fin DB)) := by
    ext ⟨u, c, v⟩
    change (if c then (0 : ℂ) else (ketBasis _).ofLp u * (ketBasis _).ofLp v) = _
    rw [ketBasis_apply, ketBasis_apply, ketBasis_apply]
    cases c <;> by_cases hu : u = (fun _ ↦ false, ⟨0, hDA_pos⟩) <;>
      by_cases hv : v = (fun _ ↦ false, ⟨0, hDB_pos⟩) <;> simp [hu, hv]
  -- Stage 1: sendA puts aX into Bob's BitString:
  let rA : Fin dW → (BitString n →
      (EuclideanSpace ℂ ((BitString dW × Fin DA) × Bool) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((BitString dW × Fin DA) × Bool))) ×
      (BitString n → (EuclideanSpace ℂ (Bool × (BitString dW × Fin DB)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Bool × (BitString dW × Fin DB)))) := fun j ↦
    (fun x' ↦ permUnitary (xorAliceChPerm (natToBits dW (weight x') j)),
     fun _ ↦ permUnitary (swapBobChPerm (dB := DB) j))
  have hsendA : ∀ t ≤ dW,
      genRoundsState x y (((List.finRange dW).take t).map rA)
        (ketBasis (((fun _ ↦ false, ⟨0, hDA_pos⟩) : BitString dW × Fin DA), false,
          ((fun _ ↦ false, ⟨0, hDB_pos⟩) : BitString dW × Fin DB))) =
      ketBasis (((fun _ ↦ false, ⟨0, hDA_pos⟩) : BitString dW × Fin DA), false,
        (prefBits dW (weight x) t, ⟨0, hDB_pos⟩)) := by
    intro t
    induction t with
    | zero => intro _; simp [genRoundsState_nil, prefBits_zero]
    | succ t ih =>
      intro ht
      rw [htake_fr (by omega), List.map_append, List.map_singleton, genRoundsState_append,
        ih (by omega)]
      dsimp only [rA]; rw [genRoundsState_cons, genRoundsState_nil]
      rw [genLiftAliceCh_perm_ketBasis, genLiftBobCh_perm_ketBasis]
      simp [xorAliceChPerm, swapBobChPerm, prefBits_at_ge dW (weight x) t ⟨t, by omega⟩ le_rfl,
        update_prefBits_succ dW (weight x) t (by omega)]
  -- Stage 2: sendB puts bY into Alice's BitString:
  let rB : Fin dW → List ((BitString n →
      (EuclideanSpace ℂ ((BitString dW × Fin DA) × Bool) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((BitString dW × Fin DA) × Bool))) ×
      (BitString n → (EuclideanSpace ℂ (Bool × (BitString dW × Fin DB)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Bool × (BitString dW × Fin DB))))) := fun j ↦
    [ (fun _ ↦ LinearIsometryEquiv.refl _ _,
       fun y' ↦ permUnitary (xorBobChPerm (natToBits dW (weight y') j))),
      (fun _ ↦ permUnitary (swapAliceChPerm (dA := DA) j),
       fun _ ↦ LinearIsometryEquiv.refl _ _) ]
  have hsendB : ∀ t ≤ dW,
      genRoundsState x y (((List.finRange dW).take t).flatMap rB)
        (ketBasis (((fun _ ↦ false, ⟨0, hDA_pos⟩) : BitString dW × Fin DA), false,
          (aX, ⟨0, hDB_pos⟩))) =
      ketBasis ((prefBits dW (weight y) t, ⟨0, hDA_pos⟩), false, (aX, ⟨0, hDB_pos⟩)) := by
    intro t
    induction t with
    | zero => intro _; simp [genRoundsState_nil, prefBits_zero]
    | succ t ih =>
      intro ht
      rw [htake_fr (by omega), List.flatMap_append, List.flatMap_singleton, genRoundsState_append,
        ih (by omega)]
      dsimp only [rB]
      rw [genRoundsState_cons, genRoundsState_cons, genRoundsState_nil]
      rw [genLiftAliceCh_refl, genLiftBobCh_perm_ketBasis, genLiftAliceCh_perm_ketBasis,
        genLiftBobCh_refl]
      simp [xorBobChPerm, swapAliceChPerm, prefBits_at_ge dW (weight y) t ⟨t, by omega⟩ le_rfl,
        update_prefBits_succ dW (weight y) t (by omega)]
  have hAB : genRoundsState x y (((List.finRange dW).map rA) ++ ((List.finRange dW).flatMap rB))
      (ketBasis (((fun _ ↦ false, ⟨0, hDA_pos⟩) : BitString dW × Fin DA), false,
        ((fun _ ↦ false, ⟨0, hDB_pos⟩) : BitString dW × Fin DB))) =
      ketBasis ((bY, ⟨0, hDA_pos⟩), false, (aX, ⟨0, hDB_pos⟩)) := by
    rw [genRoundsState_append]
    have hA' : ((List.finRange dW).map rA) = ((List.finRange dW).take dW).map rA := by
      simp [List.take_of_length_le]
    have hB' : ((List.finRange dW).flatMap rB) = ((List.finRange dW).take dW).flatMap rB := by
      simp [List.take_of_length_le]
    rw [hA', hsendA dW le_rfl, prefBits_self]
    rw [hB', hsendB dW le_rfl, prefBits_self]
  -- Stage 3: prep round prepares ψ₀(Q kStar) padded into (DA, DB):
  let ψInitS := genInitState (Q kStar).initA_vec (Q kStar).initB_vec
  let ψ0S := genLiftBobWs ((Q kStar).initB y) (genLiftAliceWs ((Q kStar).initA x) ψInitS)
  let uS := (Q kStar).initA x (Q kStar).initA_vec
  let vS := (Q kStar).initB y (Q kStar).initB_vec
  have hψ0S_coord : ∀ (iA : Fin (Q kStar).dA) (c : Bool) (iB : Fin (Q kStar).dB),
      ψ0S.ofLp (iA, c, iB) = if c then 0 else uS.ofLp iA * vS.ofLp iB := by
    intro iA c iB
    cases c
    · have h1 : ∀ iB', (genLiftAliceWs ((Q kStar).initA x) ψInitS).ofLp (iA, false, iB') =
          uS.ofLp iA * (Q kStar).initB_vec.ofLp iB' := fun iB' ↦ by
        rw [genLiftAliceWs_ofLp]
        have hva : (WithLp.toLp 2 fun iA' ↦ ψInitS.ofLp (iA', false, iB')) =
            (Q kStar).initB_vec.ofLp iB' • (Q kStar).initA_vec := by
          ext iA'; simp [ψInitS, genInitState_ofLp, mul_comm]
        change ((Q kStar).initA x _).ofLp iA = _
        rw [hva, ((Q kStar).initA x).map_smul]; simp [uS, mul_comm]
      dsimp only [ψ0S]; rw [genLiftBobWs_ofLp]
      have hvb : (WithLp.toLp 2 fun iB' ↦
            (genLiftAliceWs ((Q kStar).initA x) ψInitS).ofLp (iA, false, iB')) =
          uS.ofLp iA • (Q kStar).initB_vec := by
        ext iB'; simp [h1 iB']
      change ((Q kStar).initB y _).ofLp iB = _
      rw [hvb, ((Q kStar).initB y).map_smul]; rfl
    · have h1 : ∀ iB', (genLiftAliceWs ((Q kStar).initA x) ψInitS).ofLp (iA, true, iB') = 0 := by
        intro iB'
        have hva : (WithLp.toLp 2 fun iA' ↦ ψInitS.ofLp (iA', true, iB')) = 0 := by
          ext iA'; simp [ψInitS, genInitState_ofLp]
        change ((Q kStar).initA x _).ofLp iA = 0
        rw [hva, ((Q kStar).initA x).map_zero]; rfl
      dsimp only [ψ0S]; rw [genLiftBobWs_ofLp]
      have hvb : (WithLp.toLp 2 fun iB' ↦
            (genLiftAliceWs ((Q kStar).initA x) ψInitS).ofLp (iA, true, iB')) = 0 := by
        ext iB'; simp [h1 iB']
      change ((Q kStar).initB y _).ofLp iB = 0
      rw [hvb, ((Q kStar).initB y).map_zero]; rfl
  let prepA := fun x' ↦ wmFiberLift (wmAlicePrepEquiv dW DA) fun (bA, _) ↦
    let k : Fin (n + 1) × Fin (n + 1) :=
      (⟨weight x', Nat.lt_succ_of_le (weight_le_length x')⟩, decodeWeight n dW bA)
    let v := padVec DA (Q k).dA (hdA k) ((Q k).initA x' (Q k).initA_vec)
    have hv : ‖v‖ = 1 := by
      rw [norm_padVec, (Q k).initA x' |>.norm_map, (Q k).norm_initA]
    vecPrepUnitary ⟨0, hDA_pos⟩ v hv
  let prepB := fun y' ↦ wmFiberLift (wmBobPrepEquiv dW DB) fun (aB, _) ↦
    let k : Fin (n + 1) × Fin (n + 1) :=
      (decodeWeight n dW aB, ⟨weight y', Nat.lt_succ_of_le (weight_le_length y')⟩)
    let v := padVec DB (Q k).dB (hdB k) ((Q k).initB y' (Q k).initB_vec)
    have hv : ‖v‖ = 1 := by
      rw [norm_padVec, (Q k).initB y' |>.norm_map, (Q k).norm_initB]
    vecPrepUnitary ⟨0, hDB_pos⟩ v hv
  let stPrep := genLiftBobCh (prepB y) (genLiftAliceCh (prepA x)
    (ketBasis ((bY, ⟨0, hDA_pos⟩), false, (aX, ⟨0, hDB_pos⟩))))
  have hprep : ∀ bA iA c aB iB,
      stPrep.ofLp ((bA, iA), c, (aB, iB)) =
        if hb : bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB then
          ψ0S.ofLp (⟨iA.val, hb.2.2.1⟩, c, ⟨iB.val, hb.2.2.2⟩)
        else 0 := by
    intro bA iA c aB iB
    have hpA : ∀ (bA' : BitString dW) (iA' : Fin DA) (c' : Bool)
        (aB' : BitString dW) (iB' : Fin DB),
        (genLiftAliceCh (prepA x)
          (ketBasis ((bY, (⟨0, hDA_pos⟩ : Fin DA)), false,
            (aX, (⟨0, hDB_pos⟩ : Fin DB))))).ofLp ((bA', iA'), c', (aB', iB')) =
          if bA' = bY ∧ c' = false ∧ aB' = aX ∧ iB' = (⟨0, hDB_pos⟩ : Fin DB) then
            (padVec DA (Q kStar).dA (hdA kStar) uS).ofLp iA'
          else 0 := fun bA' iA' c' aB' iB' ↦ by
      rw [genLiftAliceCh_ofLp]
      rw [show ((bA', iA'), c') = wmAlicePrepEquiv dW DA ((bA', c'), iA') from rfl]
      rw [wmFiberLift_ofLp]
      dsimp only [wmAlicePrepEquiv, Equiv.coe_fn_mk]
      by_cases hcond : bA' = bY ∧ c' = false ∧ aB' = aX ∧ iB' = (⟨0, hDB_pos⟩ : Fin DB)
      · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
        have hvec : (WithLp.toLp 2 fun i'' : Fin DA ↦
            (ketBasis ((bY, (⟨0, hDA_pos⟩ : Fin DA)), false,
              (aX, (⟨0, hDB_pos⟩ : Fin DB)))).ofLp
              ((bY, i''), false, (aX, (⟨0, hDB_pos⟩ : Fin DB)))) =
            ketBasis (⟨0, hDA_pos⟩ : Fin DA) := by
          ext i''; simp [ketBasis_apply, Prod.mk.injEq]
        rw [hvec]
        have hk : (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩, decodeWeight n dW bY) =
            kStar :=
          Prod.ext rfl (decodeWeight_natToBits kY)
        simp only [true_and, ↓reduceIte]
        have hprep_eq : (let k : Fin (n + 1) × Fin (n + 1) :=
              (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩, decodeWeight n dW bY)
            let v := padVec DA (Q k).dA (hdA k) ((Q k).initA x (Q k).initA_vec)
            have hv : ‖v‖ = 1 := by
              rw [norm_padVec, (Q k).initA x |>.norm_map, (Q k).norm_initA]
            vecPrepUnitary ⟨0, hDA_pos⟩ v hv) =
            (let v := padVec DA (Q kStar).dA (hdA kStar) ((Q kStar).initA x (Q kStar).initA_vec)
            have hv : ‖v‖ = 1 := by
              rw [norm_padVec, (Q kStar).initA x |>.norm_map, (Q kStar).norm_initA]
            vecPrepUnitary ⟨0, hDA_pos⟩ v hv) :=
          congrArg (fun k : Fin (n + 1) × Fin (n + 1) ↦
            let v := padVec DA (Q k).dA (hdA k) ((Q k).initA x (Q k).initA_vec)
            have hv : ‖v‖ = 1 := by
              rw [norm_padVec, (Q k).initA x |>.norm_map, (Q k).norm_initA]
            vecPrepUnitary ⟨0, hDA_pos⟩ v hv) hk
        rw [hprep_eq]
        rw [vecPrepUnitary_apply_ketBasis]
      · have hzero : (WithLp.toLp 2 fun i'' : Fin DA ↦
            (ketBasis ((bY, (⟨0, hDA_pos⟩ : Fin DA)), false,
              (aX, (⟨0, hDB_pos⟩ : Fin DB)))).ofLp
              ((bA', i''), c', (aB', iB'))) = 0 := by
          ext i''
          have hne : ((bA', i''), c', (aB', iB')) ≠
              ((bY, (⟨0, hDA_pos⟩ : Fin DA)), false, (aX, (⟨0, hDB_pos⟩ : Fin DB))) := fun heq ↦
            hcond ⟨congrArg (Prod.fst ∘ Prod.fst) heq,
              congrArg (Prod.fst ∘ Prod.snd) heq,
              congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) heq,
              congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) heq⟩
          simp [ketBasis_apply, hne]
        rw [hzero, LinearIsometryEquiv.map_zero]
        simp [hcond]
    rw [genLiftBobCh_ofLp]
    rw [show (c, (aB, iB)) = wmBobPrepEquiv dW DB ((aB, c), iB) from rfl]
    rw [wmFiberLift_ofLp]
    dsimp only [wmBobPrepEquiv, Equiv.coe_fn_mk]
    by_cases hc0 : bA = bY ∧ aB = aX ∧ c = false
    · rcases hc0 with ⟨rfl, rfl, rfl⟩
      have hvec : (WithLp.toLp 2 fun i'' : Fin DB ↦
          (genLiftAliceCh (prepA x)
            (ketBasis ((bY, (⟨0, hDA_pos⟩ : Fin DA)), false,
              (aX, (⟨0, hDB_pos⟩ : Fin DB))))).ofLp ((bY, iA), false, (aX, i''))) =
          (padVec DA (Q kStar).dA (hdA kStar) uS).ofLp iA • ketBasis ⟨0, hDB_pos⟩ := by
        ext i''
        rw [PiLp.toLp_apply, hpA, PiLp.smul_apply, smul_eq_mul, ketBasis_apply]
        by_cases hi'' : i'' = ⟨0, hDB_pos⟩ <;> simp [hi'']
      rw [hvec, LinearIsometryEquiv.map_smul]
      have hk : (decodeWeight n dW aX, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩) =
          kStar :=
        Prod.ext (decodeWeight_natToBits kX) rfl
      dsimp only [prepB]
      have hprepB_eq : (let k : Fin (n + 1) × Fin (n + 1) :=
            (decodeWeight n dW aX, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)
          let v := padVec DB (Q k).dB (hdB k) ((Q k).initB y (Q k).initB_vec)
          have hv : ‖v‖ = 1 := by
            rw [norm_padVec, (Q k).initB y |>.norm_map, (Q k).norm_initB]
          vecPrepUnitary ⟨0, hDB_pos⟩ v hv) =
          (let v := padVec DB (Q kStar).dB (hdB kStar) ((Q kStar).initB y (Q kStar).initB_vec)
          have hv : ‖v‖ = 1 := by
            rw [norm_padVec, (Q kStar).initB y |>.norm_map, (Q kStar).norm_initB]
          vecPrepUnitary ⟨0, hDB_pos⟩ v hv) :=
        congrArg (fun k : Fin (n + 1) × Fin (n + 1) ↦
          let v := padVec DB (Q k).dB (hdB k) ((Q k).initB y (Q k).initB_vec)
          have hv : ‖v‖ = 1 := by
            rw [norm_padVec, (Q k).initB y |>.norm_map, (Q k).norm_initB]
          vecPrepUnitary ⟨0, hDB_pos⟩ v hv) hk
      rw [hprepB_eq]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [vecPrepUnitary_apply_ketBasis]
      by_cases hiA : iA.val < (Q kStar).dA <;> by_cases hiB : iB.val < (Q kStar).dB
      · simp [hiA, hiB, padVec, hψ0S_coord, uS, vS]
      · simp [hiA, hiB, padVec]
      · simp [hiA, hiB, padVec]
      · simp [hiA, hiB, padVec]
    · have hzero : (WithLp.toLp 2 fun i'' : Fin DB ↦
          (genLiftAliceCh (prepA x)
            (ketBasis ((bY, (⟨0, hDA_pos⟩ : Fin DA)), false,
              (aX, (⟨0, hDB_pos⟩ : Fin DB))))).ofLp ((bA, iA), c, (aB, i''))) = 0 := by
        ext i''
        have hne : ¬ (bA = bY ∧ c = false ∧ aB = aX ∧ i'' = ⟨0, hDB_pos⟩) := fun heq ↦
          hc0 ⟨heq.1, heq.2.2.1, heq.2.1⟩
        simp [hpA, hne]
      rw [hzero, LinearIsometryEquiv.map_zero]
      by_cases hb : bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB
      · have hct : c = true := by
          cases c
          · exfalso; exact hc0 ⟨hb.1, hb.2.1, rfl⟩
          · rfl
        subst hct
        simp [hb, hψ0S_coord]
      · simp [hb]
  -- Stage 4: simulation rounds preserve subspace & execute Q kStar:
  let rSim : Fin m → (BitString n →
      (EuclideanSpace ℂ ((BitString dW × Fin DA) × Bool) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((BitString dW × Fin DA) × Bool))) ×
      (BitString n → (EuclideanSpace ℂ (Bool × (BitString dW × Fin DB)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Bool × (BitString dW × Fin DB)))) := fun t ↦
    (fun x' ↦ wmFiberLift (wmAliceChEquiv dW DA) fun bA ↦
        let k : Fin (n + 1) × Fin (n + 1) :=
          (⟨weight x', Nat.lt_succ_of_le (weight_le_length x')⟩, decodeWeight n dW bA)
        extendAliceCh (Q k).dA DA (hdA k)
          (((Q k).rounds[t.val]'(by rw [hm k]; exact t.isLt)).1 x'),
     fun y' ↦ wmFiberLift (wmBobChEquiv dW DB) fun aB ↦
        let k : Fin (n + 1) × Fin (n + 1) :=
          (decodeWeight n dW aB, ⟨weight y', Nat.lt_succ_of_le (weight_le_length y')⟩)
        extendBobCh (Q k).dB DB (hdB k)
          (((Q k).rounds[t.val]'(by rw [hm k]; exact t.isLt)).2 y'))
  have hsim : ∀ t ≤ m, ∀ bA iA c aB iB,
      (genRoundsState x y (((List.finRange m).take t).map rSim) stPrep).ofLp
          ((bA, iA), c, (aB, iB)) =
        if hb : bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB then
          (genRoundsState x y ((Q kStar).rounds.take t) ψ0S).ofLp
            (⟨iA.val, hb.2.2.1⟩, c, ⟨iB.val, hb.2.2.2⟩)
        else 0 := by
    intro t
    induction t with
    | zero => intro _ bA iA c aB iB; simp [genRoundsState_nil, hprep]
    | succ t ih =>
      intro ht bA iA c aB iB
      have htkQ : (Q kStar).rounds.take (t + 1) =
          (Q kStar).rounds.take t ++
            [(Q kStar).rounds[t]'(by rw [hm kStar]; omega)] := by
        refine List.ext_getElem (by simp [hm kStar]) fun i hi1 _ ↦ ?_
        by_cases hit : i < t
        · have hl : i < ((Q kStar).rounds.take t).length := by simp [hm kStar]; omega
          rw [List.getElem_take, List.getElem_append_left hl, List.getElem_take]
        · have hieq : i = t := by simp [hm kStar] at hi1; omega
          rcases hieq with rfl
          have hle : ((Q kStar).rounds.take i).length ≤ i := by simp [hm kStar]
          have hlast : ((Q kStar).rounds.take i ++
              [(Q kStar).rounds[i]'(by rw [hm kStar]; omega)])[i]'(by simp [hm kStar]; omega) =
              (Q kStar).rounds[i]'(by rw [hm kStar]; omega) := by
            rw [List.getElem_append_right hle]
            simp [List.length_take, hm kStar, Nat.min_eq_left (by omega : i ≤ m)]
          rw [List.getElem_take, hlast]
      rw [htake_fr (by omega), List.map_append, List.map_singleton, genRoundsState_append,
        htkQ, genRoundsState_append]
      rw [genRoundsState_cons, genRoundsState_nil, genRoundsState_cons, genRoundsState_nil]
      set φ := genRoundsState x y (((List.finRange m).take t).map rSim) stPrep
      set φS := genRoundsState x y ((Q kStar).rounds.take t) ψ0S
      have hih : ∀ bA' iA' c' aB' iB',
          φ.ofLp ((bA', iA'), c', (aB', iB')) =
            if hb : bA' = bY ∧ aB' = aX ∧ iA'.val < (Q kStar).dA ∧ iB'.val < (Q kStar).dB then
              φS.ofLp (⟨iA'.val, hb.2.2.1⟩, c', ⟨iB'.val, hb.2.2.2⟩)
            else 0 := ih (by omega)
      have ha : ∀ bA' iA' c' aB' iB',
          (genLiftAliceCh ((rSim ⟨t, by omega⟩).1 x) φ).ofLp ((bA', iA'), c', (aB', iB')) =
            if hb : bA' = bY ∧ aB' = aX ∧ iA'.val < (Q kStar).dA ∧ iB'.val < (Q kStar).dB then
              (genLiftAliceCh (((Q kStar).rounds[t]'(by rw [hm kStar]; omega)).1 x) φS).ofLp
                (⟨iA'.val, hb.2.2.1⟩, c', ⟨iB'.val, hb.2.2.2⟩)
            else 0 := fun bA' iA' c' aB' iB' ↦ by
        rw [genLiftAliceCh_ofLp]
        dsimp only [rSim]
        rw [show ((bA', iA'), c') = wmAliceChEquiv dW DA (bA', (iA', c')) from rfl]
        rw [wmFiberLift_ofLp]
        dsimp only [wmAliceChEquiv, Equiv.coe_fn_mk]
        by_cases hsub : bA' = bY ∧ aB' = aX ∧ iB'.val < (Q kStar).dB
        · rcases hsub with ⟨rfl, rfl, hiB'⟩
          have hk : (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩, decodeWeight n dW bY) =
              kStar :=
            Prod.ext rfl (decodeWeight_natToBits kY)
          have hstep_eq : extendAliceCh
              (Q (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩, decodeWeight n dW bY)).dA DA
              (hdA _)
              (((Q (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩,
                decodeWeight n dW bY)).rounds[
                (⟨t, by omega⟩ : Fin m).val]'(by rw [hm _]; exact (⟨t,
                  by omega⟩ : Fin m).isLt)).1 x) =
              extendAliceCh (Q kStar).dA DA (hdA kStar)
                (((Q kStar).rounds[t]'(by rw [hm kStar]; omega)).1 x) :=
            congrArg (fun k : Fin (n + 1) × Fin (n + 1) ↦
              extendAliceCh (Q k).dA DA (hdA k)
                (((Q k).rounds[(⟨t, by omega⟩ : Fin m).val]'(by
                  rw [hm k]; exact (⟨t, by omega⟩ : Fin m).isLt)).1 x)) hk
          rw [hstep_eq]
          by_cases hiA' : iA'.val < (Q kStar).dA
          · rw [extendAliceCh_ofLp_lt (hdA kStar) _ _ iA' hiA' c']
            simp only [hiA', hiB', and_self, ↓reduceDIte]
            have hvec_eq : (WithLp.toLp 2 fun q : Fin (Q kStar).dA × Bool ↦
                (WithLp.toLp 2 fun a' : Fin DA × Bool ↦
                  φ.ofLp ((bY, a'.1), a'.2, (aX, iB'))).ofLp
                    (Fin.castLE (hdA kStar) q.1, q.2)) =
                WithLp.toLp 2 fun q : Fin (Q kStar).dA × Bool ↦
                  φS.ofLp (q.1, q.2, ⟨iB'.val, hiB'⟩) := by
              ext ⟨j, cj⟩
              rw [PiLp.toLp_apply, PiLp.toLp_apply, PiLp.toLp_apply, hih]
              simp only [Fin.val_castLE, j.isLt, hiB', and_self, ↓reduceDIte]
            rw [hvec_eq]
            rfl
          · rw [extendAliceCh_ofLp_ge (hdA kStar) _ _ iA' (Nat.not_lt.mp hiA') c']
            rw [PiLp.toLp_apply, hih]
            simp only [hiA', and_false, false_and, ↓reduceDIte]
        · have hnot : ¬ (bA' = bY ∧ aB' = aX ∧ iA'.val < (Q kStar).dA ∧ iB'.val < (Q kStar).dB) :=
            fun hb ↦ hsub ⟨hb.1, hb.2.1, hb.2.2.2⟩
          have hzero : (WithLp.toLp 2 fun q : Fin DA × Bool ↦
              φ.ofLp ((bA', q.1), q.2, (aB', iB'))) = 0 := by
            ext ⟨j, cj⟩
            have hnotj : ¬ (bA' = bY ∧ aB' = aX ∧ j.val < (Q kStar).dA ∧ iB'.val < (Q kStar).dB) :=
              fun hb ↦ hsub ⟨hb.1, hb.2.1, hb.2.2.2⟩
            rw [PiLp.toLp_apply, hih]
            simp only [hnotj, ↓reduceDIte]
            rfl
          rw [hzero, LinearIsometryEquiv.map_zero]
          simp only [hnot, ↓reduceDIte]
          rfl
      -- Bob step:
      rw [genLiftBobCh_ofLp]
      dsimp only [rSim]
      rw [show (c, (aB, iB)) = wmBobChEquiv dW DB (aB, (c, iB)) from rfl]
      rw [wmFiberLift_ofLp]
      dsimp only [wmBobChEquiv, Equiv.coe_fn_mk]
      by_cases hsub : bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA
      · rcases hsub with ⟨rfl, rfl, hiA⟩
        have hk : (decodeWeight n dW aX, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩) =
            kStar :=
          Prod.ext (decodeWeight_natToBits kX) rfl
        have hstep_eq : extendBobCh
            (Q (decodeWeight n dW aX, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)).dB DB
            (hdB _)
            (((Q (decodeWeight n dW aX, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)).rounds[
              (⟨t, by omega⟩ : Fin m).val]'(by rw [hm _]; exact (⟨t,
                by omega⟩ : Fin m).isLt)).2 y) =
            extendBobCh (Q kStar).dB DB (hdB kStar)
              (((Q kStar).rounds[t]'(by rw [hm kStar]; omega)).2 y) :=
          congrArg (fun k : Fin (n + 1) × Fin (n + 1) ↦
            extendBobCh (Q k).dB DB (hdB k)
              (((Q k).rounds[(⟨t, by omega⟩ : Fin m).val]'(by
                rw [hm k]; exact (⟨t, by omega⟩ : Fin m).isLt)).2 y)) hk
        rw [hstep_eq]
        by_cases hiB : iB.val < (Q kStar).dB
        · rw [extendBobCh_ofLp_lt (hdB kStar) _ _ c iB hiB]
          simp only [hiA, hiB, and_self, ↓reduceDIte]
          have hvec_eq : (WithLp.toLp 2 fun q : Bool × Fin (Q kStar).dB ↦
              (WithLp.toLp 2 fun a' : Bool × Fin DB ↦
                (genLiftAliceCh ((rSim ⟨t, by omega⟩).1 x) φ).ofLp
                  ((bY, iA), a'.1, (aX, a'.2))).ofLp
                    (q.1, Fin.castLE (hdB kStar) q.2)) =
              WithLp.toLp 2 fun q : Bool × Fin (Q kStar).dB ↦
                (genLiftAliceCh (((Q kStar).rounds[t]'(by rw [hm kStar]; omega)).1 x) φS).ofLp
                  (⟨iA.val, hiA⟩, q.1, q.2) := by
            ext ⟨cj, j⟩
            rw [PiLp.toLp_apply, PiLp.toLp_apply, PiLp.toLp_apply, ha]
            simp only [Fin.val_castLE, hiA, j.isLt, and_self, ↓reduceDIte]
          rw [hvec_eq]
          rfl
        · rw [extendBobCh_ofLp_ge (hdB kStar) _ _ c iB (Nat.not_lt.mp hiB)]
          rw [PiLp.toLp_apply, ha]
          simp only [hiB, and_false, ↓reduceDIte]
      · have hnot : ¬ (bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB) :=
          fun hb ↦ hsub ⟨hb.1, hb.2.1, hb.2.2.1⟩
        have hzero : (WithLp.toLp 2 fun q : Bool × Fin DB ↦
            (genLiftAliceCh ((rSim ⟨t, by omega⟩).1 x) φ).ofLp ((bA, iA), q.1, (aB, q.2))) = 0 := by
          ext ⟨cj, j⟩
          have hnotj : ¬ (bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA ∧ j.val < (Q kStar).dB) :=
            fun hb ↦ hsub ⟨hb.1, hb.2.1, hb.2.2.1⟩
          rw [PiLp.toLp_apply, ha]
          simp only [hnotj, ↓reduceDIte]
          rfl
        rw [hzero, LinearIsometryEquiv.map_zero]
        simp only [hnot, ↓reduceDIte]
        rfl
  -- Combine all phases through finalB:
  let ψFinS := genLiftBobCh ((Q kStar).finalB y) (genRoundsState x y (Q kStar).rounds ψ0S)
  have hfinS : (Q kStar).toQuantumProtocol.finalState x y = ψFinS :=
    alt_finalState_eq (Q kStar) x y
  let finalB' : BitString n →
      (EuclideanSpace ℂ (Bool × BitString dW × Fin DB) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (Bool × BitString dW × Fin DB)) :=
    fun y' ↦ wmFiberLift (wmBobChEquiv dW DB) fun aB ↦
      let k : Fin (n + 1) × Fin (n + 1) :=
        (decodeWeight n dW aB, ⟨weight y', Nat.lt_succ_of_le (weight_le_length y')⟩)
      extendBobCh (Q k).dB DB (hdB k) ((Q k).finalB y')
  have hfinAll : ∀ (bA : BitString dW) (iA : Fin DA) (c : Bool) (aB : BitString dW) (iB : Fin DB),
      (genFinalState (ketBasis (fun _ ↦ false, ⟨0, hDA_pos⟩))
        (ketBasis (fun _ ↦ false, ⟨0, hDB_pos⟩))
        (fun _ ↦ LinearIsometryEquiv.refl _ _)
        (fun _ ↦ LinearIsometryEquiv.refl _ _)
        ((List.finRange dW).map rA ++ (List.finRange dW).flatMap rB ++
          [(prepA, prepB)] ++ (List.finRange m).map rSim)
        finalB' x y).ofLp ((bA, iA), c, (aB, iB)) =
        if hb : bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB then
          ψFinS.ofLp (⟨iA.val, hb.2.2.1⟩, c, ⟨iB.val, hb.2.2.2⟩)
        else 0 := by
    intro bA iA c aB iB
    dsimp only [finalB']; rw [genFinalState_def]
    rw [hinit0]
    rw [show ((List.finRange dW).map rA ++ (List.finRange dW).flatMap rB ++
        [(prepA, prepB)] ++ (List.finRange m).map rSim) =
        (((List.finRange dW).map rA ++ (List.finRange dW).flatMap rB) ++
          ([(prepA, prepB)] ++ (List.finRange m).map rSim)) by simp [List.append_assoc]]
    rw [genRoundsState_append, hAB, genRoundsState_append]
    change (genLiftBobCh _ (genRoundsState x y ((List.finRange m).map rSim) stPrep)).ofLp
      ((bA, iA), c, (aB, iB)) = _
    have hsim' : ∀ bA' iA' c' aB' iB',
        (genRoundsState x y ((List.finRange m).map rSim) stPrep).ofLp ((bA', iA'), c', (aB', iB')) =
          if hb : bA' = bY ∧ aB' = aX ∧ iA'.val < (Q kStar).dA ∧ iB'.val < (Q kStar).dB then
            (genRoundsState x y (Q kStar).rounds ψ0S).ofLp
              (⟨iA'.val, hb.2.2.1⟩, c', ⟨iB'.val, hb.2.2.2⟩)
          else 0 := by
      have htk1 : (List.finRange m).map rSim = ((List.finRange m).take m).map rSim := by
        simp [List.take_of_length_le]
      have htk2 : (Q kStar).rounds = (Q kStar).rounds.take m := by
        simp [List.take_of_length_le, hm kStar]
      rw [htk1, htk2]
      exact hsim m le_rfl
    rw [genLiftBobCh_ofLp]
    rw [show (c, (aB, iB)) = wmBobChEquiv dW DB (aB, (c, iB)) from rfl]
    rw [wmFiberLift_ofLp]
    dsimp only [wmBobChEquiv, Equiv.coe_fn_mk]
    by_cases hsub : bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA
    · rcases hsub with ⟨rfl, rfl, hiA⟩
      have hk : (decodeWeight n dW aX, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩) =
          kStar :=
        Prod.ext (decodeWeight_natToBits kX) rfl
      have hfin_eq : extendBobCh
          (Q (decodeWeight n dW aX, ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)).dB DB
          (hdB _)
          ((Q (decodeWeight n dW aX, ⟨weight y,
            Nat.lt_succ_of_le (weight_le_length y)⟩)).finalB y) =
          extendBobCh (Q kStar).dB DB (hdB kStar) ((Q kStar).finalB y) :=
        congrArg (fun k : Fin (n + 1) × Fin (n + 1) ↦
          extendBobCh (Q k).dB DB (hdB k) ((Q k).finalB y)) hk
      rw [hfin_eq]
      by_cases hiB : iB.val < (Q kStar).dB
      · rw [extendBobCh_ofLp_lt (hdB kStar) _ _ c iB hiB]
        simp only [hiA, hiB, and_self, ↓reduceDIte]
        have hvec_eq : (WithLp.toLp 2 fun q : Bool × Fin (Q kStar).dB ↦
            (WithLp.toLp 2 fun a' : Bool × Fin DB ↦
              (genRoundsState x y ((List.finRange m).map rSim) stPrep).ofLp
                ((bY, iA), a'.1, (aX, a'.2))).ofLp
                  (q.1, Fin.castLE (hdB kStar) q.2)) =
            WithLp.toLp 2 fun q : Bool × Fin (Q kStar).dB ↦
              (genRoundsState x y (Q kStar).rounds ψ0S).ofLp (⟨iA.val, hiA⟩, q.1, q.2) := by
          ext ⟨cj, j⟩
          rw [PiLp.toLp_apply, PiLp.toLp_apply, PiLp.toLp_apply, hsim']
          simp only [Fin.val_castLE, hiA, j.isLt, and_self, ↓reduceDIte]
        rw [hvec_eq]
        rfl
      · rw [extendBobCh_ofLp_ge (hdB kStar) _ _ c iB (Nat.not_lt.mp hiB)]
        rw [PiLp.toLp_apply, hsim']
        simp only [hiB, and_false, ↓reduceDIte]
    · have hnot : ¬ (bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB) :=
        fun hb ↦ hsub ⟨hb.1, hb.2.1, hb.2.2.1⟩
      have hzero : (WithLp.toLp 2 fun q : Bool × Fin DB ↦
          (genRoundsState x y ((List.finRange m).map rSim) stPrep).ofLp
            ((bA, iA), q.1, (aB, q.2))) = 0 := by
        ext ⟨cj, j⟩
        have hnotj : ¬ (bA = bY ∧ aB = aX ∧ iA.val < (Q kStar).dA ∧ j.val < (Q kStar).dB) :=
          fun hb ↦ hsub ⟨hb.1, hb.2.1, hb.2.2.1⟩
        rw [PiLp.toLp_apply, hsim']
        simp only [hnotj, ↓reduceDIte]
        rfl
      rw [hzero, LinearIsometryEquiv.map_zero]
      simp only [hnot, ↓reduceDIte]
      rfl
  -- Collapse the sum over Finset.univ to acceptProb of Q kStar:
  change measureProb (genFinalState (ketBasis (fun _ ↦ false, ⟨0, hDA_pos⟩))
    (ketBasis (fun _ ↦ false, ⟨0, hDB_pos⟩))
    (fun _ ↦ LinearIsometryEquiv.refl _ _)
    (fun _ ↦ LinearIsometryEquiv.refl _ _)
    ((List.finRange dW).map rA ++ (List.finRange dW).flatMap rB ++
      [(prepA, prepB)] ++ (List.finRange m).map rSim)
    finalB' x y) _ = _
  rw [wmMeasureProb_filter_univ]
  simp only [Fintype.sum_prod_type, Finset.mem_filter, Finset.mem_univ, true_and]
  simp_rw [hfinAll]
  -- Move bA inside c, iA:
  trans ∑ iA : Fin DA, ∑ c : Bool, ∑ iB : Fin DB,
      if h : iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB then
        if (c, ⟨iB.val, h.2⟩) ∈ (Q kStar).accept y then
          ‖ψFinS.ofLp (⟨iA.val, h.1⟩, c, ⟨iB.val, h.2⟩)‖ ^ 2 else 0
      else 0
  · rw [Finset.sum_eq_single bY]
    · refine Finset.sum_congr rfl fun iA _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_eq_single aX]
      · refine Finset.sum_congr rfl fun iB _ ↦ ?_
        have hk : (decodeWeight n dW aX, kY) = kStar :=
          Prod.ext (decodeWeight_natToBits kX) rfl
        have hstep : ∀ k', k' = kStar →
            (if (if h : iB.val < (Q k').dB then (c, ⟨iB.val, h⟩) ∈ (Q k').accept y else false) then
              ‖if hb : bY = bY ∧ aX = aX ∧ iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB then
                ψFinS.ofLp (⟨iA.val, hb.2.2.1⟩, c, ⟨iB.val, hb.2.2.2⟩) else 0‖ ^ 2 else 0) =
            if h : iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB then
              if (c, ⟨iB.val, h.2⟩) ∈ (Q kStar).accept y then
                ‖ψFinS.ofLp (⟨iA.val, h.1⟩, c, ⟨iB.val, h.2⟩)‖ ^ 2 else 0 else 0 := by
          rintro k' rfl
          by_cases hi : iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB
          · simp only [hi, and_self, ↓reduceDIte]
          · simp only [hi, and_false, ↓reduceDIte, norm_zero, zero_pow two_ne_zero, ite_self]
        exact hstep _ hk
      · intro aB _ haB
        refine Finset.sum_eq_zero fun iB _ ↦ ?_
        simp [haB]
      · intro h; exact absurd (mem_univ _) h
    · intro bA _ hbA
      refine Finset.sum_eq_zero fun iA _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun aB _ ↦ Finset.sum_eq_zero fun iB _ ↦ ?_
      simp [hbA]
    · intro h; exact absurd (mem_univ _) h
  · rw [AltQuantumProto.acceptProb_eq_sum_univ, hfinS]
    change (∑ iA : Fin DA, ∑ c : Bool, ∑ iB : Fin DB, _) =
      ∑ p : Fin (Q kStar).dA × Bool × Fin (Q kStar).dB,
        if (p.2.1, p.2.2) ∈ (Q kStar).accept y then ‖ψFinS.ofLp p‖ ^ 2 else 0
    simp only [Fintype.sum_prod_type]
    let eFinA : Fin (Q kStar).dA ⊕ Fin (DA - (Q kStar).dA) ≃ Fin DA :=
      { toFun := fun
          | .inl i => Fin.castLE (hdA kStar) i
          | .inr j => ⟨(Q kStar).dA + j.val, by omega⟩
        invFun := fun i ↦
          if h : i.val < (Q kStar).dA then .inl ⟨i.val, h⟩
          else .inr ⟨i.val - (Q kStar).dA, by omega⟩
        left_inv := fun
          | .inl i => by simp [i.isLt]
          | .inr j => by
            have hnot : ¬ (Q kStar).dA + j.val < (Q kStar).dA := by omega
            simp [hnot]
        right_inv := fun i ↦ by
          by_cases h : i.val < (Q kStar).dA
          · simp [h]
          · simp only [h, ↓reduceDIte]; ext; exact Nat.add_sub_cancel' (not_lt.mp h) }
    let eFinB : Fin (Q kStar).dB ⊕ Fin (DB - (Q kStar).dB) ≃ Fin DB :=
      { toFun := fun
          | .inl i => Fin.castLE (hdB kStar) i
          | .inr j => ⟨(Q kStar).dB + j.val, by omega⟩
        invFun := fun i ↦
          if h : i.val < (Q kStar).dB then .inl ⟨i.val, h⟩
          else .inr ⟨i.val - (Q kStar).dB, by omega⟩
        left_inv := fun
          | .inl i => by simp [i.isLt]
          | .inr j => by
            have hnot : ¬ (Q kStar).dB + j.val < (Q kStar).dB := by omega
            simp [hnot]
        right_inv := fun i ↦ by
          by_cases h : i.val < (Q kStar).dB
          · simp [h]
          · simp only [h, ↓reduceDIte]; ext; exact Nat.add_sub_cancel' (not_lt.mp h) }
    rw [← Equiv.sum_comp eFinA (fun iA : Fin DA ↦ ∑ c : Bool, ∑ iB : Fin DB,
      if h : iA.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB then
        if (c, ⟨iB.val, h.2⟩) ∈ (Q kStar).accept y then
          ‖ψFinS.ofLp (⟨iA.val, h.1⟩, c, ⟨iB.val, h.2⟩)‖ ^ 2 else 0
      else 0), Fintype.sum_sum_type]
    have hA_zero : ∑ j : Fin (DA - (Q kStar).dA), ∑ c : Bool, ∑ iB : Fin DB,
        (if h : (eFinA (.inr j)).val < (Q kStar).dA ∧ iB.val < (Q kStar).dB then
          if (c, ⟨iB.val, h.2⟩) ∈ (Q kStar).accept y then
            ‖ψFinS.ofLp (⟨(eFinA (.inr j)).val, h.1⟩, c, ⟨iB.val, h.2⟩)‖ ^ 2 else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦
        Finset.sum_eq_zero fun iB _ ↦ ?_
      have hnot : ¬ ((Q kStar).dA + j.val < (Q kStar).dA ∧ iB.val < (Q kStar).dB) := by omega
      simp [eFinA]
    rw [hA_zero, add_zero]
    refine Finset.sum_congr rfl fun iA _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Equiv.sum_comp eFinB (fun iB : Fin DB ↦
      if h : (eFinA (.inl iA)).val < (Q kStar).dA ∧ iB.val < (Q kStar).dB then
        if (c, ⟨iB.val, h.2⟩) ∈ (Q kStar).accept y then
          ‖ψFinS.ofLp (⟨(eFinA (.inl iA)).val, h.1⟩, c, ⟨iB.val, h.2⟩)‖ ^ 2 else 0
      else 0), Fintype.sum_sum_type]
    have hB_zero : ∑ j : Fin (DB - (Q kStar).dB),
        (if h : (eFinA (.inl iA)).val < (Q kStar).dA ∧ (eFinB (.inr j)).val < (Q kStar).dB then
          if (c, ⟨(eFinB (.inr j)).val, h.2⟩) ∈ (Q kStar).accept y then
            ‖ψFinS.ofLp (⟨(eFinA (.inl iA)).val, h.1⟩, c, ⟨(eFinB (.inr j)).val, h.2⟩)‖ ^ 2 else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hnot : ¬ (iA.val < (Q kStar).dA ∧ (Q kStar).dB + j.val < (Q kStar).dB) := by omega
      simp [eFinA, eFinB]
    rw [hB_zero, add_zero]
    refine Finset.sum_congr rfl fun iB _ ↦ ?_
    simp [eFinA, eFinB, iA.isLt, iB.isLt, ψFinS]

end WeightExchange

end Papers.lipics_stacs_2024_39
