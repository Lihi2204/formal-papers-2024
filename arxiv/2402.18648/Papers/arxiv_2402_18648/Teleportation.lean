module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18648.GardenHoseModel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-hop quantum Bell teleportation and `12 n`-EPR-pair garden-hose wiring (Section 5.3)

This module provides the pointwise multi-hop quantum Bell teleportation engine and constructs the
explicit `12 n`-EPR-pair garden-hose `f`-routing protocol `ipGardenHoseProtocol n` for `IP_n`
(Section 5.3 of `arXiv:2402.18648`), unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_18648.Wire`, `wireStateEquiv`, `wireBellProj`, `wireBellSeq`: pointwise
  action of two-qubit Bell-basis projectors on the `1 + 2 q`-qubit register.
* `Papers.arxiv_2402_18648.pauliXZList` and `pauliCorrList`: composed Pauli-frame distortions
  and inverse single-qubit Pauli corrections along a teleportation chain.
* `Papers.arxiv_2402_18648.ipGardenHoseProtocol`: explicit `12 n`-EPR-pair garden-hose protocol
  for `IP_n` with `q = 12 n + 1` qubits per side and `C_M ≤ 12 n` Bell measurements.
* `Papers.arxiv_2402_18648.extractWireChannel`: single-qubit extraction-and-unitary decoder.

## Main results

* `Papers.arxiv_2402_18648.wireBellSeq_teleport_chain`: exact `L`-hop quantum Bell teleportation
  along any simple alternating EPR/Bell-measurement chain.
* `Papers.arxiv_2402_18648.extractWireChannel_of_factor`: tracing out an independent environment
  and applying the Pauli correction yields exact `|Ψ⁺⟩⟨Ψ⁺|` scaled by the outcome probability.
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Pointwise multi-hop quantum Bell teleportation engine -/

section QuantumTeleportation

/-- Combined set of `1 + 2 q` qubits: `none` is verifier qubit `R`, `some (false, i)` is Alice's
wire `i`, and `some (true, j)` is Bob's wire `j`. -/
abbrev Wire (q : ℕ) := Option (Bool × Fin q)

/-- Canonical equivalence between wire assignments `Wire q → Bool` and register basis states
`Bool × (BitString q × BitString q)`. -/
@[expose] def wireStateEquiv (q : ℕ) : (Wire q → Bool) ≃ Bool × (BitString q × BitString q) where
  toFun s := (s none, (fun i => s (some (false, i)), fun j => s (some (true, j))))
  invFun p w :=
    match w with
    | none => p.1
    | some (false, i) => p.2.1 i
    | some (true, j) => p.2.2 j
  left_inv s := by
    funext w
    rcases w with _ | ⟨_ | _, _⟩ <;> rfl
  right_inv p := by
    rcases p with ⟨r, ⟨a, b⟩⟩; rfl

/-- Explicit inverse formula for `wireStateEquiv`. -/
theorem wireStateEquiv_symm_apply (q : ℕ) (r : Bool) (a b : BitString q) (w : Wire q) :
    (wireStateEquiv q).symm (r, (a, b)) w =
      match w with
      | none => r
      | some (false, i) => a i
      | some (true, j) => b j :=
  rfl

/-- Action of a single Bell-basis projector on wires `(u, v)` on a state vector `φ`. -/
@[expose] noncomputable def wireBellProj (q : ℕ) (u v : Wire q) (a b : Bool)
    (φ : (Wire q → Bool) → ℂ) (s : Wire q → Bool) : ℂ :=
  if u = v then
    if a = false ∧ b = false then φ s else 0
  else
    bellVec a b (s u, s v) *
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        star (bellVec a b (b₁, b₂)) * φ (Function.update (Function.update s u b₁) v b₂)

/-- Alice's two-qubit Bell projector acts pointwise via `wireBellProj`. -/
theorem wireBellProj_alice_eq {q : ℕ} (i j : Fin q) (a b : Bool)
    (φ : (Wire q → Bool) → ℂ) (s : Wire q → Bool) :
    (((1 : Matrix Bool Bool ℂ) ⊗ₖ
        (bellMeasProj q i j a b ⊗ₖ (1 : Matrix (BitString q) (BitString q) ℂ))) *ᵥ
      (φ ∘ (wireStateEquiv q).symm)) (wireStateEquiv q s) =
    wireBellProj q (some (false, i)) (some (false, j)) a b φ s := by
  unfold wireBellProj
  by_cases hij : i = j
  · subst hij
    rw [bellMeasProj_self]
    simp only [ite_true]
    split_ifs with hab
    · simp only [one_kronecker_one, Matrix.one_mulVec, Function.comp_apply,
        Equiv.symm_apply_apply]
    · simp
  · rw [bellMeasProj_of_ne q hij]
    have hNe : (some (false, i) : Wire q) ≠ some (false, j) := by
      intro h; exact hij (congrArg (fun x => x.2) (Option.some.inj h))
    simp only [hNe, ite_false]
    simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Function.comp_apply]
    rw [Finset.sum_eq_single (s none)]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single (fun k => s (some (true, k)))]
      · simp only [wireStateEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ite_true, one_mul,
          mul_one]
        let f : Bool × Bool → BitString q :=
          fun p => Function.update (Function.update (fun k => s (some (false, k))) i p.1) j p.2
        have hfinj : Function.Injective f := by
          intro ⟨p1, p2⟩ ⟨q1, q2⟩ heq
          have hi := congrFun heq i
          have hj := congrFun heq j
          simp only [f, Function.update_self, Function.update_of_ne hij] at hi hj
          exact Prod.ext hi hj
        have hsupp (t : BitString q) (ht : t ∉ Finset.univ.image f) (x : ℂ) :
            (if ∀ k : Fin q, k ≠ i → k ≠ j → s (some (false, k)) = t k then
              pureState (bellVec a b) (s (some (false, i)), s (some (false, j))) (t i, t j)
            else 0) * x = 0 := by
          have hnot : ¬∀ k : Fin q, k ≠ i → k ≠ j → s (some (false, k)) = t k := by
            intro hEq
            apply ht
            refine Finset.mem_image.mpr ⟨(t i, t j), Finset.mem_univ _, ?_⟩
            funext k
            by_cases hkj : k = j
            · subst hkj; simp [f]
            · by_cases hki : k = i
              · subst hki; simp [f, hij]
              · simp [f, hkj, hki, hEq k hki hkj]
          simp [hnot]
        trans ∑ t ∈ Finset.univ.image f,
          (if ∀ k : Fin q, k ≠ i → k ≠ j → s (some (false, k)) = t k then
            pureState (bellVec a b) (s (some (false, i)), s (some (false, j))) (t i, t j)
          else 0) * φ (fun w => match w with
            | none => s none
            | some (false, k) => t k
            | some (true, k) => s (some (true, k)))
        · exact (Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
            (fun t _ ht => hsupp t ht _)).symm
        · rw [Finset.sum_image (fun p _ r _ h => hfinj h), Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          have hrest : ∀ k : Fin q, k ≠ i → k ≠ j → s (some (false, k)) = f (b₁, b₂) k :=
            fun k hki hkj => by simp [f, hki, hkj]
          have hfi : f (b₁, b₂) i = b₁ := by simp [f, hij]
          have hfj : f (b₁, b₂) j = b₂ := by simp [f]
          have hupd : (fun w : Wire q => match w with
              | none => s none
              | some (false, k) => f (b₁, b₂) k
              | some (true, k) => s (some (true, k))) =
              Function.update (Function.update s (some (false, i)) b₁) (some (false, j)) b₂ := by
            funext w
            rcases w with _ | ⟨_ | _, k⟩
            · simp
            · by_cases hkj : k = j
              · subst hkj; simp [f]
              · by_cases hki : k = i
                · subst hki; simp [f, hij]
                · simp [f, hkj, hki]
            · simp
          rw [ite_eq_left_of_eq_true _ _ (eq_true hrest)]
          simp only [hfi, hfj, pureState_apply, hupd]
          ring
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun a' _ => ?_
        simp [wireStateEquiv, Ne.symm hb']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
      simp [wireStateEquiv, Ne.symm hr']
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Bob's two-qubit Bell projector acts pointwise via `wireBellProj`. -/
theorem wireBellProj_bob_eq {q : ℕ} (i j : Fin q) (a b : Bool)
    (φ : (Wire q → Bool) → ℂ) (s : Wire q → Bool) :
    (((1 : Matrix Bool Bool ℂ) ⊗ₖ
        ((1 : Matrix (BitString q) (BitString q) ℂ) ⊗ₖ bellMeasProj q i j a b)) *ᵥ
      (φ ∘ (wireStateEquiv q).symm)) (wireStateEquiv q s) =
    wireBellProj q (some (true, i)) (some (true, j)) a b φ s := by
  unfold wireBellProj
  by_cases hij : i = j
  · subst hij
    rw [bellMeasProj_self]
    simp only [ite_true]
    split_ifs with hab
    · simp only [one_kronecker_one, Matrix.one_mulVec, Function.comp_apply,
        Equiv.symm_apply_apply]
    · simp
  · rw [bellMeasProj_of_ne q hij]
    have hNe : (some (true, i) : Wire q) ≠ some (true, j) := by
      intro h; exact hij (congrArg (fun x => x.2) (Option.some.inj h))
    simp only [hNe, ite_false]
    simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Function.comp_apply]
    rw [Finset.sum_eq_single (s none)]
    · rw [Finset.sum_eq_single (fun k => s (some (false, k)))]
      · simp only [wireStateEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, ite_true, one_mul]
        let f : Bool × Bool → BitString q :=
          fun p => Function.update (Function.update (fun k => s (some (true, k))) i p.1) j p.2
        have hfinj : Function.Injective f := by
          intro ⟨p1, p2⟩ ⟨q1, q2⟩ heq
          have hi := congrFun heq i
          have hj := congrFun heq j
          simp only [f, Function.update_self, Function.update_of_ne hij] at hi hj
          exact Prod.ext hi hj
        have hsupp (t : BitString q) (ht : t ∉ Finset.univ.image f) (x : ℂ) :
            (if ∀ k : Fin q, k ≠ i → k ≠ j → s (some (true, k)) = t k then
              pureState (bellVec a b) (s (some (true, i)), s (some (true, j))) (t i, t j)
            else 0) * x = 0 := by
          have hnot : ¬∀ k : Fin q, k ≠ i → k ≠ j → s (some (true, k)) = t k := by
            intro hEq
            apply ht
            refine Finset.mem_image.mpr ⟨(t i, t j), Finset.mem_univ _, ?_⟩
            funext k
            by_cases hkj : k = j
            · subst hkj; simp [f]
            · by_cases hki : k = i
              · subst hki; simp [f, hij]
              · simp [f, hkj, hki, hEq k hki hkj]
          simp [hnot]
        trans ∑ t ∈ Finset.univ.image f,
          (if ∀ k : Fin q, k ≠ i → k ≠ j → s (some (true, k)) = t k then
            pureState (bellVec a b) (s (some (true, i)), s (some (true, j))) (t i, t j)
          else 0) * φ (fun w => match w with
            | none => s none
            | some (false, k) => s (some (false, k))
            | some (true, k) => t k)
        · exact (Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
            (fun t _ ht => hsupp t ht _)).symm
        · rw [Finset.sum_image (fun p _ r _ h => hfinj h), Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          have hrest : ∀ k : Fin q, k ≠ i → k ≠ j → s (some (true, k)) = f (b₁, b₂) k :=
            fun k hki hkj => by simp [f, hki, hkj]
          have hfi : f (b₁, b₂) i = b₁ := by simp [f, hij]
          have hfj : f (b₁, b₂) j = b₂ := by simp [f]
          have hupd : (fun w : Wire q => match w with
              | none => s none
              | some (false, k) => s (some (false, k))
              | some (true, k) => f (b₁, b₂) k) =
              Function.update (Function.update s (some (true, i)) b₁) (some (true, j)) b₂ := by
            funext w
            rcases w with _ | ⟨_ | _, k⟩
            · simp
            · simp
            · by_cases hkj : k = j
              · subst hkj; simp [f]
              · by_cases hki : k = i
                · subst hki; simp [f, hij]
                · simp [f, hkj, hki]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hrest)]
          simp only [hfi, hfj, pureState_apply, hupd]
          ring
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => ?_
        simp [wireStateEquiv, Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r' _ hr'
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun b' _ => ?_
      simp [wireStateEquiv, Ne.symm hr']
    · intro h; exact absurd (Finset.mem_univ _) h

/-- List-based sequential Bell-projector action on `(Wire q → Bool) → ℂ`. -/
@[expose] noncomputable def wireBellSeq (q : ℕ) :
    List ((Wire q × Wire q) × (Bool × Bool)) → ((Wire q → Bool) → ℂ) → ((Wire q → Bool) → ℂ)
  | [], φ => φ
  | ((u, v), (a, b)) :: rest, φ => wireBellSeq q rest (wireBellProj q u v a b φ)

/-- Empty-list evaluation of `wireBellSeq`. -/
theorem wireBellSeq_nil (q : ℕ) (φ : (Wire q → Bool) → ℂ) :
    wireBellSeq q [] φ = φ :=
  rfl

/-- Cons-step evaluation of `wireBellSeq`. -/
theorem wireBellSeq_cons (q : ℕ) (e : (Wire q × Wire q) × (Bool × Bool))
    (rest : List ((Wire q × Wire q) × (Bool × Bool))) (φ : (Wire q → Bool) → ℂ) :
    wireBellSeq q (e :: rest) φ =
      wireBellSeq q rest (wireBellProj q e.1.1 e.1.2 e.2.1 e.2.2 φ) :=
  rfl

/-- `wireBellSeq` composes along list concatenation. -/
theorem wireBellSeq_append (q : ℕ)
    (l₁ l₂ : List ((Wire q × Wire q) × (Bool × Bool))) (φ : (Wire q → Bool) → ℂ) :
    wireBellSeq q (l₁ ++ l₂) φ = wireBellSeq q l₂ (wireBellSeq q l₁ φ) := by
  induction l₁ generalizing φ with
  | nil => rfl
  | cons hd tl ih => exact ih _

/-- A function `f : (Wire q → Bool) → ℂ` depends only on coordinates in `S : Finset (Wire q)`. -/
@[expose] def DependsOn {q : ℕ} (S : Finset (Wire q)) (f : (Wire q → Bool) → ℂ) : Prop :=
  ∀ s₁ s₂, (∀ w ∈ S, s₁ w = s₂ w) → f s₁ = f s₂

/-- Bell projector on `S` commutes past a factor supported on disjoint `T`. -/
theorem wireBellProj_mul_left {q : ℕ} {S T : Finset (Wire q)} (hdisj : Disjoint S T)
    {u v : Wire q} (hu : u ∈ S) (hv : v ∈ S) (a b : Bool)
    {f g : (Wire q → Bool) → ℂ} (hg : DependsOn T g) :
    wireBellProj q u v a b (fun s => f s * g s) = fun s => wireBellProj q u v a b f s * g s := by
  funext s
  unfold wireBellProj
  split_ifs with huv hab
  · rfl
  · simp
  · have hgu : ∀ b₁ b₂, g (Function.update (Function.update s u b₁) v b₂) = g s := fun b₁ b₂ =>
      hg _ _ fun w hw => by
        have hwu : w ≠ u := fun h => Finset.disjoint_left.mp hdisj hu (h ▸ hw)
        have hwv : w ≠ v := fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hw)
        simp [hwu, hwv]
    simp_rw [hgu]
    rw [mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₂ _ => by ring

/-- Bell projector on `T` commutes past a factor supported on disjoint `S`. -/
theorem wireBellProj_mul_right {q : ℕ} {S T : Finset (Wire q)} (hdisj : Disjoint S T)
    {u v : Wire q} (hu : u ∈ T) (hv : v ∈ T) (a b : Bool)
    {f g : (Wire q → Bool) → ℂ} (hf : DependsOn S f) :
    wireBellProj q u v a b (fun s => f s * g s) = fun s => f s * wireBellProj q u v a b g s := by
  have h1 := wireBellProj_mul_left hdisj.symm hu hv a b hf (f := g)
  funext s
  have h2 := congrFun h1 s
  simpa only [mul_comm] using h2

/-- Bell projector on `S` preserves support inside `S`. -/
theorem wireBellProj_dependsOn {q : ℕ} {S : Finset (Wire q)} {u v : Wire q}
    (hu : u ∈ S) (hv : v ∈ S) (a b : Bool) {f : (Wire q → Bool) → ℂ} (hf : DependsOn S f) :
    DependsOn S (wireBellProj q u v a b f) := by
  intro s₁ s₂ hEq
  unfold wireBellProj
  split_ifs with huv hab
  · exact hf s₁ s₂ hEq
  · rfl
  · rw [hEq u hu, hEq v hv]
    congr 1
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    congr 1
    refine hf _ _ fun w hw => ?_
    by_cases hwv : w = v
    · subst hwv; simp
    · by_cases hwu : w = u
      · subst hwu; simp [huv]
      · simp [hwv, hwu, hEq w hw]

/-- Disjoint Bell projectors commute. -/
theorem wireBellProj_comm {q : ℕ} {u₁ v₁ u₂ v₂ : Wire q}
    (h1 : u₁ ≠ u₂) (h2 : u₁ ≠ v₂) (h3 : v₁ ≠ u₂) (h4 : v₁ ≠ v₂)
    (a₁ b₁ a₂ b₂ : Bool) (φ : (Wire q → Bool) → ℂ) :
    wireBellProj q u₁ v₁ a₁ b₁ (wireBellProj q u₂ v₂ a₂ b₂ φ) =
      wireBellProj q u₂ v₂ a₂ b₂ (wireBellProj q u₁ v₁ a₁ b₁ φ) := by
  funext s
  unfold wireBellProj
  by_cases huv1 : u₁ = v₁ <;> by_cases huv2 : u₂ = v₂
  · simp only [huv1, huv2, ite_true]
    split_ifs <;> rfl
  · simp only [huv1, huv2, ite_true, ite_false]
    split_ifs <;> simp
  · simp only [huv1, huv2, ite_true, ite_false]
    split_ifs <;> simp
  · simp only [huv1, huv2, ite_false]
    have hupd_comm (c₁ d₁ c₂ d₂ : Bool) :
        Function.update (Function.update
          (Function.update (Function.update s u₁ c₁) v₁ d₁) u₂ c₂) v₂ d₂ =
        Function.update (Function.update
          (Function.update (Function.update s u₂ c₂) v₂ d₂) u₁ c₁) v₁ d₁ := by
      funext w
      by_cases hw1 : w = v₂
      · subst hw1; simp [h2.symm, h4.symm]
      · by_cases hw2 : w = u₂
        · subst hw2; simp [h1.symm, h3.symm, hw1]
        · by_cases hw3 : w = v₁
          · subst hw3; simp [hw1, hw2]
          · by_cases hw4 : w = u₁
            · subst hw4; simp [hw1, hw2, hw3]
            · simp [hw1, hw2, hw3, hw4]
    have hLHS :
        bellVec a₁ b₁ (s u₁, s v₁) * ∑ c₁ : Bool, ∑ d₁ : Bool,
          star (bellVec a₁ b₁ (c₁, d₁)) *
            (bellVec a₂ b₂ (s u₂, s v₂) * ∑ c₂ : Bool, ∑ d₂ : Bool,
              star (bellVec a₂ b₂ (c₂, d₂)) *
                φ (Function.update (Function.update
                  (Function.update (Function.update s u₁ c₁) v₁ d₁) u₂ c₂) v₂ d₂)) =
        bellVec a₂ b₂ (s u₂, s v₂) * ∑ c₂ : Bool, ∑ d₂ : Bool,
          star (bellVec a₂ b₂ (c₂, d₂)) *
            (bellVec a₁ b₁ (s u₁, s v₁) * ∑ c₁ : Bool, ∑ d₁ : Bool,
              star (bellVec a₁ b₁ (c₁, d₁)) *
                φ (Function.update (Function.update
                  (Function.update (Function.update s u₂ c₂) v₂ d₂) u₁ c₁) v₁ d₁)) := by
      simp_rw [hupd_comm, Finset.mul_sum]
      simp only [Fintype.sum_bool]
      ring
    simpa only [Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
      Function.update_of_ne h3.symm, Function.update_of_ne h4.symm,
      Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3, Function.update_of_ne h4] using hLHS

/-- Pauli distortion `X^a Z^b` acting on the second qubit of a two-qubit amplitude `M`. -/
@[expose] def pauliXZ (a b : Bool) (M : Bool × Bool → ℂ) : Bool × Bool → ℂ :=
  fun p => (if b && (p.2 ^^ a) then (-1 : ℂ) else 1) * M (p.1, p.2 ^^ a)

/-- Single-qubit Pauli correction unitary `Z^b X^a` inverting `pauliXZ a b`. -/
@[expose] def pauliCorr (a b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun x y => if y = (x ^^ a) then (if b && x then (-1 : ℂ) else 1) else 0

/-- Single-qubit Pauli correction `Z^b X^a` is unitary. -/
theorem pauliCorr_mem_unitaryGroup (a b : Bool) :
    pauliCorr a b ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff']
  ext x y
  simp only [Matrix.mul_apply, pauliCorr, Matrix.of_apply, Matrix.one_apply, Fintype.sum_bool]
  cases a <;> cases b <;> cases x <;> cases y <;> simp

/-- Exact one-hop quantum Bell teleportation on wires `(z, u, v, w)` (pairwise distinct):
projecting `(u, v)` onto `|Φ_{a,b}⟩` teleports any two-qubit state `M` on `(z, u)` across an EPR
pair on `(v, w)` to `pauliXZ a b M` on `(z, w)` with scalar factor `1/2`. -/
private theorem wireBellProj_teleport_step {q : ℕ} {z u v w : Wire q}
    (hzu : z ≠ u) (hzv : z ≠ v) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (a b : Bool) (M : Bool × Bool → ℂ) :
    wireBellProj q u v a b (fun s => M (s z, s u) * bell.ofLp (s v, s w)) =
      fun s => ((2⁻¹ : ℝ) : ℂ) * bellVec a b (s u, s v) * pauliXZ a b M (s z, s w) := by
  funext s
  unfold wireBellProj
  simp only [huv, ite_false]
  have hinner :
      ∑ b₁ : Bool, ∑ b₂ : Bool,
        star (bellVec a b (b₁, b₂)) *
          (M (Function.update (Function.update s u b₁) v b₂ z,
              Function.update (Function.update s u b₁) v b₂ u) *
            bell.ofLp (Function.update (Function.update s u b₁) v b₂ v,
              Function.update (Function.update s u b₁) v b₂ w)) =
      ((2⁻¹ : ℝ) : ℂ) * pauliXZ a b M (s z, s w) := by
    simp only [Function.update_of_ne hzv, Function.update_of_ne hzu, Function.update_of_ne huv,
      Function.update_of_ne hvw.symm, Function.update_of_ne huw.symm, Function.update_self,
      Fintype.sum_bool, bellVec_apply, bell_apply, pauliXZ]
    have hs2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    cases a <;> cases b <;> cases s w <;>
      simp [Complex.conj_ofReal] <;> ring_nf <;> simp [hs2] <;> ring
  rw [hinner]
  ring

/-- Composed Pauli distortion along a list of Bell outcomes. -/
@[expose] def pauliXZList : List (Bool × Bool) → (Bool × Bool → ℂ) → (Bool × Bool → ℂ)
  | [], M => M
  | (a, b) :: rest, M => pauliXZList rest (pauliXZ a b M)

/-- Composed single-qubit unitary correction inverting `pauliXZList`. -/
@[expose] def pauliCorrList : List (Bool × Bool) → Matrix Bool Bool ℂ
  | [] => 1
  | (a, b) :: rest => pauliCorr a b * pauliCorrList rest

/-- Composed Pauli correction along a list of Bell outcomes is unitary. -/
theorem pauliCorrList_mem_unitaryGroup (L : List (Bool × Bool)) :
    pauliCorrList L ∈ unitaryGroup Bool ℂ := by
  induction L with
  | nil => exact one_mem _
  | cons hd tl ih =>
      exact mul_mem (pauliCorr_mem_unitaryGroup hd.1 hd.2) ih

private theorem pauliCorr_apply_pauliXZ (a b : Bool) (M : Bool × Bool → ℂ) (r x : Bool) :
    ∑ y : Bool, pauliCorr a b x y * pauliXZ a b M (r, y) = M (r, x) := by
  rw [Fintype.sum_bool]
  simp only [pauliCorr, Matrix.of_apply, pauliXZ]
  cases a <;> cases b <;> cases x <;> simp

/-- Composed Pauli correction inverts `pauliXZList`. -/
theorem pauliCorrList_apply (L : List (Bool × Bool)) (M : Bool × Bool → ℂ) (r x : Bool) :
    ∑ y : Bool, pauliCorrList L x y * pauliXZList L M (r, y) = M (r, x) := by
  induction L generalizing M x with
  | nil => simp [pauliCorrList, pauliXZList, Matrix.one_apply]
  | cons hd tl ih =>
      simp only [pauliCorrList, pauliXZList, Matrix.mul_apply]
      calc
        ∑ y : Bool, (∑ z : Bool, pauliCorr hd.1 hd.2 x z * pauliCorrList tl z y) *
            pauliXZList tl (pauliXZ hd.1 hd.2 M) (r, y)
            = ∑ z : Bool, pauliCorr hd.1 hd.2 x z *
                (∑ y : Bool, pauliCorrList tl z y *
                  pauliXZList tl (pauliXZ hd.1 hd.2 M) (r, y)) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ z : Bool, pauliCorr hd.1 hd.2 x z * pauliXZ hd.1 hd.2 M (r, z) := by
              simp_rw [ih]
        _ = M (r, x) := pauliCorr_apply_pauliXZ hd.1 hd.2 M r x

/-- Multi-hop Bell teleportation along a simple alternating chain
`z — u₀ — v₀ — u₁ — v₁ — ... — u_{L-1} — v_{L-1}`: given `L` EPR pairs `(u_k, v_k)` and `L`
Bell measurements on `(prev_k, u_k)` starting from `prev_0 = w₀` (paired with `z`), the resulting
state on the path wires equals a scalar times the product of measured Bell states times
`pauliXZList outs bell.ofLp (s z, s last)`. -/
theorem wireBellSeq_teleport_chain {q : ℕ} (z : Wire q) :
    ∀ (chain : List ((Wire q × Wire q) × (Bool × Bool))) (w₀ : Wire q) (M : Bool × Bool → ℂ),
      (z :: w₀ :: chain.flatMap fun e => [e.1.1, e.1.2]).Nodup →
      ∃ (c : ℂ) (tailAmp : (Wire q → Bool) → ℂ),
        DependsOn ((w₀ :: chain.flatMap fun e => [e.1.1, e.1.2]).toFinset.erase
          (chain.foldl (fun _ e => e.1.2) w₀)) tailAmp ∧
        wireBellSeq q
          ((chain.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
            (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (w₀, [])).2)
          (fun s => M (s z, s w₀) * ∏ e ∈ chain.toFinset, bell.ofLp (s e.1.1, s e.1.2)) =
        fun s => c * tailAmp s *
          pauliXZList (chain.map Prod.snd) M (s z, s (chain.foldl (fun _ e => e.1.2) w₀)) := by
  intro chain
  induction chain with
  | nil =>
      intro w₀ M _
      refine ⟨1, fun _ => 1, fun _ _ _ => rfl, ?_⟩
      funext s; simp [wireBellSeq, pauliXZList]
  | cons hd tl ih =>
      intro w₀ M hnod
      rcases hd with ⟨⟨u, v⟩, ⟨a, b⟩⟩
      simp only [List.flatMap_cons, List.cons_append, List.nil_append] at hnod
      -- Unpack pairwise distinctness from `hnod`.
      have hnod_tail := (List.nodup_cons.mp hnod).2
      have hnod_uv := (List.nodup_cons.mp hnod_tail).2
      have hnod_v := (List.nodup_cons.mp hnod_uv).2
      have hnod_rest := (List.nodup_cons.mp hnod_v).2
      have hzw₀ : z ≠ w₀ := fun h => (List.nodup_cons.mp hnod).1 (by simp [h])
      have hzu : z ≠ u := fun h => (List.nodup_cons.mp hnod).1 (by simp [h])
      have hzv : z ≠ v := fun h => (List.nodup_cons.mp hnod).1 (by simp [h])
      have hw₀u : w₀ ≠ u := fun h => (List.nodup_cons.mp hnod_tail).1 (by simp [h])
      have hw₀v : w₀ ≠ v := fun h => (List.nodup_cons.mp hnod_tail).1 (by simp [h])
      have huv : u ≠ v := fun h => (List.nodup_cons.mp hnod_uv).1 (by simp [h])
      have hhd_not_tl : ((u, v), (a, b)) ∉ tl := by
        intro hmem
        have hu_in : u ∈ tl.flatMap fun e => [e.1.1, e.1.2] :=
          List.mem_flatMap.mpr ⟨((u, v), (a, b)), hmem, by simp⟩
        exact (List.nodup_cons.mp hnod_uv).1 (List.mem_cons_of_mem v hu_in)
      -- Rewrite `foldl` of `(hd :: tl)` as step `((w₀, u), (a, b))` followed by `tl`.
      have hfold_meas :
          ((List.cons ((u, v), (a, b)) tl).foldl
            (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
              (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (w₀, [])).2 =
          ((w₀, u), (a, b)) ::
            (tl.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
              (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (v, [])).2 := by
        have hgen : ∀ (l : List ((Wire q × Wire q) × (Bool × Bool))) (cur : Wire q)
            (pref : List ((Wire q × Wire q) × (Bool × Bool))),
            (l.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
              (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (cur, pref)).2 =
            pref ++ (l.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
              (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (cur, [])).2 := by
          intro l
          induction l with
          | nil => intro cur pref; simp
          | cons e' l' ihl =>
              intro cur pref
              simp only [List.foldl_cons, List.nil_append]
              rw [ihl e'.1.2 (pref ++ [((cur, e'.1.1), e'.2)]), ihl e'.1.2 [((cur, e'.1.1), e'.2)],
                List.append_assoc]
        simp only [List.foldl_cons, List.nil_append]
        exact hgen tl v [((w₀, u), (a, b))]
      rw [hfold_meas]
      have hnotmem : ((u, v), (a, b)) ∉ tl.toFinset := by
        simpa [List.mem_toFinset] using hhd_not_tl
      simp only [wireBellSeq, List.toFinset_cons, Finset.prod_insert hnotmem]
      -- Step 1: apply Bell projector `(w₀, u)` to `M(z, w₀) * bell(u, v)`.
      let S1 : Finset (Wire q) := {z, w₀, u, v}
      let T1 : Finset (Wire q) := (tl.flatMap fun e => [e.1.1, e.1.2]).toFinset
      have hdisj1 : Disjoint S1 T1 := by
        rw [Finset.disjoint_left]
        intro x hx hxT
        rw [List.mem_toFinset] at hxT
        simp only [S1, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact (List.nodup_cons.mp hnod).1 (by simp [hxT])
        · exact (List.nodup_cons.mp hnod_tail).1 (by simp [hxT])
        · exact (List.nodup_cons.mp hnod_uv).1 (by simp [hxT])
        · exact (List.nodup_cons.mp hnod_v).1 hxT
      have hdep_tl : DependsOn T1 (fun s => ∏ e ∈ tl.toFinset, bell.ofLp (s e.1.1, s e.1.2)) := by
        intro s₁ s₂ hEq
        refine Finset.prod_congr rfl fun e he => ?_
        have heL : e ∈ tl := List.mem_toFinset.mp he
        have h1 : e.1.1 ∈ T1 := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, heL, by simp⟩)
        have h2 : e.1.2 ∈ T1 := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, heL, by simp⟩)
        rw [hEq _ h1, hEq _ h2]
      have hrew1 :
          (fun s : Wire q → Bool => M (s z, s w₀) * (bell.ofLp (s u, s v) *
            ∏ e ∈ tl.toFinset, bell.ofLp (s e.1.1, s e.1.2))) =
          (fun s : Wire q → Bool => (M (s z, s w₀) * bell.ofLp (s u, s v)) *
            ∏ e ∈ tl.toFinset, bell.ofLp (s e.1.1, s e.1.2)) := by
        funext s; ring
      rw [hrew1, wireBellProj_mul_left hdisj1 (by simp [S1]) (by simp [S1]) a b hdep_tl,
        wireBellProj_teleport_step hzw₀ hzu hw₀u hw₀v huv a b M]
      -- Step 2: pull out `((2⁻¹ : ℝ) : ℂ) * bellVec a b (s w₀, s u)` past all `tl` Bell projectors!
      let S2 : Finset (Wire q) := {w₀, u}
      let T2 : Finset (Wire q) := insert z (insert v T1)
      have hdisj2 : Disjoint S2 T2 := by
        rw [Finset.disjoint_left]
        intro x hx hxT
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [T2, Finset.mem_insert] at hxT
        rcases hx with rfl | rfl
        · rcases hxT with rfl | rfl | hxT
          · exact hzw₀ rfl
          · exact hw₀v rfl
          · exact (List.nodup_cons.mp hnod_tail).1 (by simp [List.mem_toFinset.mp hxT])
        · rcases hxT with rfl | rfl | hxT
          · exact hzu rfl
          · exact huv rfl
          · exact (List.nodup_cons.mp hnod_uv).1 (by simp [List.mem_toFinset.mp hxT])
      have hdep_bell : DependsOn S2 (fun s => ((2⁻¹ : ℝ) : ℂ) * bellVec a b (s w₀, s u)) := by
        intro s₁ s₂ hEq
        dsimp only
        rw [hEq w₀ (by simp [S2]), hEq u (by simp [S2])]
      have hseq_pull : ∀ (ms : List ((Wire q × Wire q) × (Bool × Bool)))
          (g : (Wire q → Bool) → ℂ),
          (∀ m ∈ ms, m.1.1 ∈ T2 ∧ m.1.2 ∈ T2) →
          wireBellSeq q ms (fun s => (((2⁻¹ : ℝ) : ℂ) * bellVec a b (s w₀, s u)) * g s) =
          fun s => (((2⁻¹ : ℝ) : ℂ) * bellVec a b (s w₀, s u)) * wireBellSeq q ms g s := by
        intro ms
        induction ms with
        | nil => intro g _; rfl
        | cons m ms' ihms =>
            intro g hm
            simp only [wireBellSeq]
            have hm0 := hm m (List.mem_cons_self ..)
            rw [wireBellProj_mul_right hdisj2 hm0.1 hm0.2 m.2.1 m.2.2 hdep_bell]
            exact ihms _ fun m' hm' => hm m' (List.mem_cons_of_mem _ hm')
      have hms_in_T2 : ∀ m ∈ (tl.foldl
          (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
            (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (v, [])).2,
          m.1.1 ∈ T2 ∧ m.1.2 ∈ T2 := by
        have hgen : ∀ (l : List ((Wire q × Wire q) × (Bool × Bool))) (cur : Wire q),
            cur ∈ T2 →
            (∀ e ∈ l, e.1.1 ∈ T2 ∧ e.1.2 ∈ T2) →
            ∀ m ∈ (l.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
              (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (cur, [])).2,
            m.1.1 ∈ T2 ∧ m.1.2 ∈ T2 := by
          intro l
          induction l with
          | nil => intro _ _ _ m hm; simp at hm
          | cons e' l' ihl =>
              intro cur hcur hl m hm
              have hsplit : (List.foldl
                  (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                  (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (cur, []) (e' :: l')).2 =
                  ((cur, e'.1.1), e'.2) ::
                    (l'.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                      (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (e'.1.2, [])).2 := by
                have hgen2 : ∀ (ls : List ((Wire q × Wire q) × (Bool × Bool))) (c0 : Wire q)
                    (pref : List ((Wire q × Wire q) × (Bool × Bool))),
                    (ls.foldl (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                      (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (c0, pref)).2 =
                    pref ++ (ls.foldl
                      (fun (acc : Wire q × List ((Wire q × Wire q) × (Bool × Bool))) e =>
                      (e.1.2, acc.2 ++ [((acc.1, e.1.1), e.2)])) (c0, [])).2 := by
                  intro ls; induction ls with
                  | nil => intros; simp
                  | cons x xs ihx =>
                      intro c0 pref; simp only [List.foldl_cons, List.nil_append]
                      rw [ihx x.1.2 (pref ++ [((c0, x.1.1), x.2)]), ihx x.1.2 [((c0, x.1.1), x.2)],
                        List.append_assoc]
                simp only [List.foldl_cons, List.nil_append]
                exact hgen2 l' e'.1.2 [((cur, e'.1.1), e'.2)]
              rw [hsplit, List.mem_cons] at hm
              have he' := hl e' (List.mem_cons_self ..)
              rcases hm with rfl | hm'
              · exact ⟨hcur, he'.1⟩
              · exact ihl e'.1.2 he'.2 (fun e he => hl e (List.mem_cons_of_mem _ he)) m hm'
        refine hgen tl v (by simp [T2]) fun e he => ?_
        have h1 : e.1.1 ∈ T1 := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
        have h2 : e.1.2 ∈ T1 := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
        exact ⟨by simp [T2, h1], by simp [T2, h2]⟩
      have hrew2 :
          (fun s : Wire q → Bool => ((2⁻¹ : ℝ) : ℂ) * bellVec a b (s w₀, s u) *
            pauliXZ a b M (s z, s v) *
            ∏ e ∈ tl.toFinset, bell.ofLp (s e.1.1, s e.1.2)) =
          (fun s : Wire q → Bool => (((2⁻¹ : ℝ) : ℂ) * bellVec a b (s w₀, s u)) *
            (pauliXZ a b M (s z, s v) * ∏ e ∈ tl.toFinset, bell.ofLp (s e.1.1, s e.1.2))) := by
        funext s; ring
      rw [hrew2, hseq_pull _ _ hms_in_T2]
      -- Step 3: apply induction hypothesis `ih` to `tl` starting from `v` with `pauliXZ a b M`!
      have hnod_next : (z :: v :: tl.flatMap fun e => [e.1.1, e.1.2]).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, hnod_v⟩
        simp only [List.mem_cons, not_or]
        exact ⟨hzv, fun h => (List.nodup_cons.mp hnod).1 (by simp [h])⟩
      obtain ⟨c_tl, tail_tl, hdep_tail, heq_tl⟩ := ih v (pauliXZ a b M) hnod_next
      rw [heq_tl]
      refine ⟨((2⁻¹ : ℝ) : ℂ) * c_tl, fun s => bellVec a b (s w₀, s u) * tail_tl s, ?_, ?_⟩
      · intro s₁ s₂ hEq
        have hlast_in_T2 : tl.foldl (fun _ e => e.1.2) v ∈ insert v T1 := by
          have hgen : ∀ (l : List ((Wire q × Wire q) × (Bool × Bool))) (cur : Wire q),
              cur ∈ insert v T1 → (∀ e ∈ l, e.1.2 ∈ T1) →
              l.foldl (fun _ e => e.1.2) cur ∈ insert v T1 := by
            intro l; induction l with
            | nil => intro cur h _; exact h
            | cons e' l' ihl =>
                intro cur _ hl
                exact ihl e'.1.2 (Finset.mem_insert_of_mem (hl e' (List.mem_cons_self ..)))
                  fun e he => hl e (List.mem_cons_of_mem _ he)
          exact hgen tl v (Finset.mem_insert_self _ _) fun e he =>
            List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
        have hlast_ne_w₀ : tl.foldl (fun _ e => e.1.2) v ≠ w₀ := fun h =>
          Finset.disjoint_left.mp hdisj2 (by simp [S2]) (Finset.mem_insert_of_mem (h ▸ hlast_in_T2))
        have hlast_ne_u : tl.foldl (fun _ e => e.1.2) v ≠ u := fun h =>
          Finset.disjoint_left.mp hdisj2 (by simp [S2]) (Finset.mem_insert_of_mem (h ▸ hlast_in_T2))
        have hw₀_mem : w₀ ∈ (insert w₀ ((((u, v), (a, b)) :: tl).flatMap
            fun e => [e.1.1, e.1.2]).toFinset).erase
            ((((u, v), (a, b)) :: tl).foldl (fun _ e => e.1.2) w₀) := by
          simp [hlast_ne_w₀.symm]
        have hu_mem : u ∈ (insert w₀ ((((u, v), (a, b)) :: tl).flatMap
            fun e => [e.1.1, e.1.2]).toFinset).erase
            ((((u, v), (a, b)) :: tl).foldl (fun _ e => e.1.2) w₀) := by
          simp [hlast_ne_u.symm]
        dsimp only
        rw [hEq w₀ hw₀_mem, hEq u hu_mem]
        congr 1
        refine hdep_tail s₁ s₂ fun w hw => hEq w ?_
        rw [Finset.mem_erase] at hw ⊢
        simp only [List.foldl_cons, List.flatMap_cons, List.cons_append, List.nil_append,
          List.toFinset_cons, Finset.mem_insert] at hw ⊢
        exact ⟨hw.1, Or.inr (Or.inr hw.2)⟩
      · funext s
        simp only [List.foldl_cons, List.map_cons, pauliXZList]
        ring

end QuantumTeleportation

/-! ### Explicit `12 n`-EPR-pair garden-hose upper bound for `IP_n` (Section 5.3, L1187-1210) -/

section GardenHoseUpperBound

/-- Encode `(i : Fin n, s : Bool, k : Fin 6)` into an EPR-pair index `Fin (12 * n)`. -/
@[expose] def hoseIdx {n : ℕ} (i : Fin n) (s : Bool) (k : Fin 6) : Fin (12 * n) :=
  ⟨12 * i.1 + (if s then 6 else 0) + k.1, by cases s <;> simp <;> omega⟩

/-- Alice's or Bob's wire index (`Fin (12 * n + 1)`) for EPR pair `(i, s, k)`. -/
@[expose] def hoseWire {n : ℕ} (i : Fin n) (s : Bool) (k : Fin 6) : Fin (12 * n + 1) :=
  (hoseIdx i s k).succ

/-- Explicit successor formula for `hoseWire`. -/
theorem hoseWire_eq_succ {n : ℕ} (i : Fin n) (s : Bool) (k : Fin 6) :
    hoseWire i s k = (hoseIdx i s k).succ :=
  rfl

/-- Distinct `(i, s, k)` tuples map to distinct wire indices. -/
theorem hoseWire_injective {n : ℕ} {i₁ i₂ : Fin n} {s₁ s₂ : Bool} {k₁ k₂ : Fin 6}
    (h : hoseWire i₁ s₁ k₁ = hoseWire i₂ s₂ k₂) : i₁ = i₂ ∧ s₁ = s₂ ∧ k₁ = k₂ := by
  have hv : 12 * i₁.1 + (if s₁ then 6 else 0) + k₁.1 =
      12 * i₂.1 + (if s₂ then 6 else 0) + k₂.1 := by
    have := congrArg Fin.val h
    simp only [hoseWire, hoseIdx, Fin.val_succ] at this
    omega
  have hi : i₁ = i₂ := Fin.ext (by cases s₁ <;> cases s₂ <;> simp at hv <;> omega)
  have hs : s₁ = s₂ := by cases s₁ <;> cases s₂ <;> simp at hv ⊢ <;> omega
  have hk : k₁ = k₂ := Fin.ext (by cases s₁ <;> cases s₂ <;> simp at hv <;> omega)
  exact ⟨hi, hs, hk⟩

/-- Every hose wire index is nonzero (distinct from input wire `0`). -/
theorem hoseWire_ne_zero {n : ℕ} (i : Fin n) (s : Bool) (k : Fin 6) :
    hoseWire i s k ≠ 0 := Fin.succ_ne_zero _

/-- Pure state vector of `12 * n` EPR pairs shared between Alice's wires `1..12n` and Bob's wires
`1..12n`, plus `|0⟩` on Bob's unused wire `0`. -/
@[expose] noncomputable def eprResourceVec (n : ℕ) :
    EuclideanSpace ℂ (BitString (12 * n) × BitString (12 * n + 1)) :=
  WithLp.toLp 2 fun p =>
    (if p.2 0 = false then (1 : ℂ) else 0) *
      ∏ e : Fin (12 * n), bell.ofLp (p.1 e, p.2 e.succ)

/-- Component formula for `eprResourceVec n`. -/
theorem eprResourceVec_apply (n : ℕ) (a : BitString (12 * n)) (b : BitString (12 * n + 1)) :
    (eprResourceVec n).ofLp (a, b) =
      (if b 0 = false then (1 : ℂ) else 0) *
        ∏ e : Fin (12 * n), bell.ofLp (a e, b e.succ) :=
  rfl

/-- `eprResourceVec n` is a unit vector. -/
theorem norm_eprResourceVec (n : ℕ) : ‖eprResourceVec n‖ = 1 := by
  have hsq : ‖eprResourceVec n‖ ^ 2 = 1 := by
    simp only [EuclideanSpace.norm_sq_eq, eprResourceVec, Fintype.sum_prod_type]
    let eB : BitString (12 * n + 1) ≃ Bool × BitString (12 * n) :=
      bitStringHeadEquiv (Nat.succ_pos _)
    have hsplit (a : BitString (12 * n)) :
        ∑ b : BitString (12 * n + 1),
          ‖(if b 0 = false then (1 : ℂ) else 0) *
            ∏ e : Fin (12 * n), bell.ofLp (a e, b e.succ)‖ ^ 2 =
        ∑ c : BitString (12 * n),
          ∏ e : Fin (12 * n), ‖bell.ofLp (a e, c e)‖ ^ 2 := by
      rw [← eB.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      have htrue : ∑ c : BitString (12 * n),
          ‖(if (eB.symm (true, c)) 0 = false then (1 : ℂ) else 0) *
            ∏ e : Fin (12 * n), bell.ofLp (a e, (eB.symm (true, c)) e.succ)‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun c _ => ?_
        have ht : (eB.symm (true, c)) 0 = true := bitStringHeadEquiv_symm_zero true c
        simp [ht]
      rw [htrue, zero_add]
      refine Finset.sum_congr rfl fun c _ => ?_
      have h0 : (eB.symm (false, c)) 0 = false := bitStringHeadEquiv_symm_zero false c
      have hsucc (e : Fin (12 * n)) : (eB.symm (false, c)) e.succ = c e :=
        bitStringHeadEquiv_symm_succ false c e
      simp_rw [h0, hsucc, ite_true, one_mul, norm_prod, Finset.prod_pow]
    simp_rw [hsplit]
    -- `∑ a, ∑ c, ∏ e, ‖bell(a e, c e)‖² = ∏ e, ∑ (u, v), ‖bell(u, v)‖² = ∏ e, 1 = 1`!
    let ePair : (BitString (12 * n) × BitString (12 * n)) ≃ (Fin (12 * n) → Bool × Bool) :=
      { toFun := fun p e => (p.1 e, p.2 e)
        invFun := fun f => (fun e => (f e).1, fun e => (f e).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type (f := fun p : BitString (12 * n) × BitString (12 * n) =>
        ∏ e : Fin (12 * n), ‖bell.ofLp (p.1 e, p.2 e)‖ ^ 2), ← ePair.symm.sum_comp]
    have hprod_sum :
        ∑ f : Fin (12 * n) → Bool × Bool, ∏ e : Fin (12 * n), ‖bell.ofLp (f e)‖ ^ 2 =
        ∏ _e : Fin (12 * n), ∑ p : Bool × Bool, ‖bell.ofLp p‖ ^ 2 :=
      (Fintype.prod_sum (fun (_e : Fin (12 * n)) (p : Bool × Bool) => ‖bell.ofLp p‖ ^ 2)).symm
    change ∑ f : Fin (12 * n) → Bool × Bool, ∏ e : Fin (12 * n), ‖bell.ofLp (f e)‖ ^ 2 = 1
    rw [hprod_sum]
    have hbell1 : ∑ p : Bool × Bool, ‖bell.ofLp p‖ ^ 2 = 1 := by
      have h : ‖bell‖ ^ 2 = 1 := by rw [norm_bell]; norm_num
      rwa [EuclideanSpace.norm_sq_eq] at h
    simp [hbell1]
  nlinarith [norm_nonneg (eprResourceVec n)]

/-- Alice's `6 * m + 2` Bell-measurement pairs for `n = m + 1` (`m : ℕ`):
- index `0`: `(Q = 0, hoseWire 0 false (alicePerm (x 0) 0))` (tap into round 0);
- index `1`: `(hoseWire last true (alicePerm (x last) 1), hoseWire 0 false 5)` (`IP = 1` → Bob);
- indices `2 + 6 * i + k` (`i < m, k < 6`): link `(i, true, k)` to
  `(i+1, false, (alicePerm (x (i+1)) * alicePerm (x i)) k)`. -/
@[expose] def ipAlicePairs {m : ℕ} (x : BitString (m + 1)) :
    Fin (6 * m + 2) → Fin (12 * (m + 1) + 1) × Fin (12 * (m + 1) + 1) :=
  fun idx =>
    if h0 : idx.1 = 0 then
      (0, hoseWire ⟨0, Nat.succ_pos m⟩ false (alicePerm (x ⟨0, Nat.succ_pos m⟩) 0))
    else if h1 : idx.1 = 1 then
      (hoseWire ⟨m, Nat.lt_succ_self m⟩ true (alicePerm (x ⟨m, Nat.lt_succ_self m⟩) 1),
        hoseWire ⟨0, Nat.succ_pos m⟩ false 5)
    else
      let t := idx.1 - 2
      let i : Fin m := ⟨t / 6, by omega⟩
      let k : Fin 6 := ⟨t % 6, Nat.mod_lt t (by norm_num)⟩
      let i0 : Fin (m + 1) := ⟨i.1, by omega⟩
      let i1 : Fin (m + 1) := ⟨i.1 + 1, by omega⟩
      (hoseWire i0 true k,
        hoseWire i1 false ((alicePerm (x i1) * alicePerm (x i0)) k))

/-- Explicit piecewise formula for Alice's Bell-measurement pairs `ipAlicePairs`. -/
theorem ipAlicePairs_eq {m : ℕ} (x : BitString (m + 1)) (idx : Fin (6 * m + 2)) :
    ipAlicePairs x idx =
      if h0 : idx.1 = 0 then
        (0, hoseWire ⟨0, Nat.succ_pos m⟩ false (alicePerm (x ⟨0, Nat.succ_pos m⟩) 0))
      else if h1 : idx.1 = 1 then
        (hoseWire ⟨m, Nat.lt_succ_self m⟩ true (alicePerm (x ⟨m, Nat.lt_succ_self m⟩) 1),
          hoseWire ⟨0, Nat.succ_pos m⟩ false 5)
      else
        let t := idx.1 - 2
        let i : Fin m := ⟨t / 6, by omega⟩
        let k : Fin 6 := ⟨t % 6, Nat.mod_lt t (by norm_num)⟩
        let i0 : Fin (m + 1) := ⟨i.1, by omega⟩
        let i1 : Fin (m + 1) := ⟨i.1 + 1, by omega⟩
        (hoseWire i0 true k,
          hoseWire i1 false ((alicePerm (x i1) * alicePerm (x i0)) k)) :=
  rfl

/-- Bob's `6 * m + 2` Bell-measurement pairs for `n = m + 1` (`m : ℕ`):
- index `0`: `(hoseWire 0 false 0, hoseWire 0 true (bobPerm (y 0) 0))`;
- index `1`: `(hoseWire 0 false 2, hoseWire 0 true (bobPerm (y 0) 2))`;
- indices `2 + 6 * i + k` (`i < m, k < 6`): link `(i+1, false, k)` to
  `(i+1, true, bobPerm (y (i+1)) k)`. -/
@[expose] def ipBobPairs {m : ℕ} (y : BitString (m + 1)) :
    Fin (6 * m + 2) → Fin (12 * (m + 1) + 1) × Fin (12 * (m + 1) + 1) :=
  fun idx =>
    if h0 : idx.1 = 0 then
      (hoseWire ⟨0, Nat.succ_pos m⟩ false 0,
        hoseWire ⟨0, Nat.succ_pos m⟩ true (bobPerm (y ⟨0, Nat.succ_pos m⟩) 0))
    else if h1 : idx.1 = 1 then
      (hoseWire ⟨0, Nat.succ_pos m⟩ false 2,
        hoseWire ⟨0, Nat.succ_pos m⟩ true (bobPerm (y ⟨0, Nat.succ_pos m⟩) 2))
    else
      let t := idx.1 - 2
      let i : Fin m := ⟨t / 6, by omega⟩
      let k : Fin 6 := ⟨t % 6, Nat.mod_lt t (by norm_num)⟩
      let i1 : Fin (m + 1) := ⟨i.1 + 1, by omega⟩
      (hoseWire i1 false k, hoseWire i1 true (bobPerm (y i1) k))

/-- Explicit piecewise formula for Bob's Bell-measurement pairs `ipBobPairs`. -/
theorem ipBobPairs_eq {m : ℕ} (y : BitString (m + 1)) (idx : Fin (6 * m + 2)) :
    ipBobPairs y idx =
      if h0 : idx.1 = 0 then
        (hoseWire ⟨0, Nat.succ_pos m⟩ false 0,
          hoseWire ⟨0, Nat.succ_pos m⟩ true (bobPerm (y ⟨0, Nat.succ_pos m⟩) 0))
      else if h1 : idx.1 = 1 then
        (hoseWire ⟨0, Nat.succ_pos m⟩ false 2,
          hoseWire ⟨0, Nat.succ_pos m⟩ true (bobPerm (y ⟨0, Nat.succ_pos m⟩) 2))
      else
        let t := idx.1 - 2
        let i : Fin m := ⟨t / 6, by omega⟩
        let k : Fin 6 := ⟨t % 6, Nat.mod_lt t (by norm_num)⟩
        let i1 : Fin (m + 1) := ⟨i.1 + 1, by omega⟩
        (hoseWire i1 false k, hoseWire i1 true (bobPerm (y i1) k)) :=
  rfl

/-- The explicit `12 n`-EPR-pair quantum garden-hose protocol for `IP_n` (Section 5.3,
L1187-1210), with zero round-1 quantum communication (`routeEquiv = Equiv.refl _`). -/
@[expose] noncomputable def ipGardenHoseProtocol : (n : ℕ) → GardenHoseProtocol n
  | 0 =>
    { q := 1
      hq := le_rfl
      M := BitString 1
      M' := BitString 1
      instFintypeM := inferInstance
      instDecidableEqM := inferInstance
      instFintypeM' := inferInstance
      instDecidableEqM' := inferInstance
      routeEquiv := Equiv.refl _
      resource := pureState (eprResourceVec 0)
      resource_isDensity := isDensityMatrix_pureState (norm_eprResourceVec 0)
      cA := 0
      cB := 0
      alicePairs := fun _ i => Fin.elim0 i
      bobPairs := fun _ i => Fin.elim0 i }
  | m + 1 =>
    { q := 12 * (m + 1) + 1
      hq := by omega
      M := BitString (12 * (m + 1) + 1)
      M' := BitString (12 * (m + 1) + 1)
      instFintypeM := inferInstance
      instDecidableEqM := inferInstance
      instFintypeM' := inferInstance
      instDecidableEqM' := inferInstance
      routeEquiv := Equiv.refl _
      resource := pureState (eprResourceVec (m + 1))
      resource_isDensity := isDensityMatrix_pureState (norm_eprResourceVec (m + 1))
      cA := 6 * m + 2
      cB := 6 * m + 2
      alicePairs := ipAlicePairs
      bobPairs := ipBobPairs }

/-- Resource state of `ipGardenHoseProtocol 0` is `pureState (eprResourceVec 0)`. -/
theorem ipGardenHoseProtocol_zero_resource :
    (ipGardenHoseProtocol 0).resource = pureState (eprResourceVec 0) :=
  rfl

/-- Resource state of `ipGardenHoseProtocol (m + 1)` is `pureState (eprResourceVec (m + 1))`. -/
theorem ipGardenHoseProtocol_succ_resource (m : ℕ) :
    (ipGardenHoseProtocol (m + 1)).resource = pureState (eprResourceVec (m + 1)) :=
  rfl

/-- Measurement count of `ipGardenHoseProtocol (m + 1)` is `12 * m + 4`. -/
theorem ipGardenHoseProtocol_succ_numMeas (m : ℕ) :
    (ipGardenHoseProtocol (m + 1)).numMeas = 12 * m + 4 := by
  rw [GardenHoseProtocol.numMeas_eq]
  dsimp only [ipGardenHoseProtocol]
  omega

/-- Single Kraus operator of `extractWireChannel`, projecting non-target wires onto `ref` (with
`ref w = false`) and applying `U` to wire `w`. -/
@[expose] def extractWireKraus {q : ℕ} (w : Fin q) (U : Matrix Bool Bool ℂ)
    (ref : BitString q) : Matrix Bool (BitString q) ℂ :=
  Matrix.of fun b s =>
    if ref w = false ∧ (∀ k : Fin q, k ≠ w → s k = ref k) then U b (s w) else 0

/-- Single-qubit extraction-and-unitary-correction channel on `BitString q`: traces out all wires
other than `w : Fin q` and applies unitary `U : Matrix Bool Bool ℂ` to wire `w`. -/
@[expose] noncomputable def extractWireChannel {q : ℕ} (w : Fin q)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ unitaryGroup Bool ℂ) :
    QuantumChannel (BitString q) Bool where
  numKraus := Fintype.card (BitString q)
  kraus := fun j => extractWireKraus w U ((Fintype.equivFin (BitString q)).symm j)
  tracePreserving := by
    let e := Fintype.equivFin (BitString q)
    rw [e.symm.sum_comp (fun ref : BitString q =>
      (extractWireKraus w U ref)ᴴ * extractWireKraus w U ref)]
    ext s₁ s₂
    rw [Matrix.sum_apply]
    have hU' : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU
    let ref0 : BitString q := Function.update s₁ w false
    rw [Finset.sum_eq_single ref0]
    · simp only [extractWireKraus, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, ref0, Function.update_self, true_and]
      have h1 : ∀ k : Fin q, k ≠ w → s₁ k = Function.update s₁ w false k := fun k hk => by
        simp [hk]
      by_cases hrest : ∀ k : Fin q, k ≠ w → s₂ k = Function.update s₁ w false k
      · trans ∑ j : Bool, star (U j (s₁ w)) * U j (s₂ w)
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true hrest)]
        · have hu := congrFun (congrFun hU' (s₁ w)) (s₂ w)
          simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hu
          rw [hu]
          by_cases heq : s₁ = s₂
          · subst heq; simp
          · have hne : s₁ w ≠ s₂ w := by
              intro hsw
              apply heq; funext k
              by_cases hkw : k = w
              · subst hkw; exact hsw
              · have hk2 := hrest k hkw
                simp only [Function.update_of_ne hkw] at hk2
                exact hk2.symm
            simp [heq, hne]
      · have hne : s₁ ≠ s₂ := fun h => hrest (by subst h; exact h1)
        simp [hrest, hne]
    · intro ref _ hne
      simp only [extractWireKraus, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
      have hnot : ¬(ref w = false ∧ ∀ k : Fin q, k ≠ w → s₁ k = ref k) := by
        rintro ⟨hrw, hrest⟩
        apply hne
        funext k
        by_cases hkw : k = w
        · subst hkw; simp [ref0, hrw]
        · simp [ref0, hkw, hrest k hkw]
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- If a pure state vector `ψ : (Wire q → Bool) → ℂ` factors as
`ψ s = M (s none, s (some (side, w))) * env s`, where `env` is independent of `none` and
`some (side, w)` and `U` maps `M` back to `bell`, then applying `extractWireChannel w U` to the
corresponding marginal of `pureState ψ` produces `‖env_reduced‖² • pureState bell`! -/
theorem extractWireChannel_of_factor {q : ℕ} (side : Bool) (w : Fin q)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ unitaryGroup Bool ℂ)
    (M : Bool × Bool → ℂ) (hUM : ∀ r x, ∑ y : Bool, U x y * M (r, y) = bell.ofLp (r, x))
    (ψ env : (Wire q → Bool) → ℂ)
    (hfac : ∀ s, ψ s = M (s none, s (some (side, w))) * env s)
    (henv : DependsOn (Finset.univ.erase none |>.erase (some (side, w))) env) :
    let ρ : Matrix (Bool × (BitString q × BitString q)) (Bool × (BitString q × BitString q)) ℂ :=
      pureState (WithLp.toLp 2 (ψ ∘ (wireStateEquiv q).symm))
    let marg := if side then traceOutSecond ρ else traceOutThird ρ
    ∃ c : ℝ, 0 ≤ c ∧
      (QuantumChannel.idTensor Bool (extractWireChannel w U hU)).apply marg =
        (c : ℂ) • pureState bell ∧
      ρ.trace = (c : ℂ) := by
  intro ρ marg
  -- Define `c = ∑_{other wires} ‖env‖²`.
  let base : Wire q → Bool := fun _ => false
  let envVal (r' : BitString q) (other : BitString q) : ℂ :=
    env (fun v =>
      match v with
      | none => false
      | some (b, k) => if b = side then (if k = w then false else r' k) else other k)
  let c : ℝ := ∑ r' : BitString q, if r' w = false then
      ∑ other : BitString q, ‖envVal r' other‖ ^ 2 else 0
  have hc_nn : 0 ≤ c :=
    Finset.sum_nonneg fun r' _ => by
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      · exact le_rfl
  -- Helper: `env s` equals `envVal` on `(side-register updated to false at w, opposite-register)`.
  have henv_eq (s : Wire q → Bool) :
      env s = envVal (Function.update (fun k => s (some (side, k))) w false)
        (fun k => s (some (!side, k))) := by
    refine henv _ _ fun v hv => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hv
    rcases v with _ | ⟨b, k⟩
    · exact absurd rfl hv.2.1
    · by_cases hbs : b = side
      · subst hbs
        have hkw : k ≠ w := fun h => hv.1 (by rw [h])
        simp [hkw]
      · have hbn : b = !side := by cases b <;> cases side <;> simp_all
        subst hbn
        simp [hbs]
  -- Compute `(id ⊗ extractWireChannel)(marg) = c • pureState bell`.
  have happly :
      (QuantumChannel.idTensor Bool (extractWireChannel w U hU)).apply marg =
        (c : ℂ) • pureState bell := by
    let e := Fintype.equivFin (BitString q)
    ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
    rw [QuantumChannel.apply_eq_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    change ∑ j : Fin (Fintype.card (BitString q)),
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ extractWireKraus w U (e.symm j)) * marg *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ extractWireKraus w U (e.symm j))ᴴ) (r₁, x₁) (r₂, x₂) =
      (c : ℂ) * pureState bell (r₁, x₁) (r₂, x₂)
    rw [e.symm.sum_comp (fun ref : BitString q =>
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ extractWireKraus w U ref) * marg *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ extractWireKraus w U ref)ᴴ) (r₁, x₁) (r₂, x₂))]
    simp only [extractWireKraus, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply, Fintype.sum_prod_type]
    have hstar_ite (p : Prop) [Decidable p] (z : ℂ) :
        star ((if p then (1 : ℂ) else 0) * z) = (if p then 1 else 0) * star z := by
      split_ifs <;> simp
    simp_rw [hstar_ite]
    have hterm (ref : BitString q) :
        (∑ r' : Bool, ∑ s' : BitString q,
          (∑ r'' : Bool, ∑ s'' : BitString q,
            (if r₁ = r'' then 1 else 0) *
              (if ref w = false ∧ ∀ k : Fin q, k ≠ w → s'' k = ref k then U x₁ (s'' w) else 0) *
              marg (r'', s'') (r', s')) *
          ((if r₂ = r' then 1 else 0) *
            star (if ref w = false ∧ ∀ k : Fin q, k ≠ w → s' k = ref k then U x₂ (s' w) else 0))) =
        if ref w = false then
          ((∑ other : BitString q, ‖envVal ref other‖ ^ 2 : ℝ) : ℂ) *
            pureState bell (r₁, x₁) (r₂, x₂)
        else 0 := by
      by_cases href : ref w = false
      · simp only [href, true_and, ite_true]
        let f (b : Bool) : BitString q := Function.update ref w b
        have hfinj : Function.Injective f := fun b₁ b₂ h => by
          have := congrFun h w; simpa [f] using this
        -- Collapse `r' = r₂`, `r'' = r₁`, `s' = f b'`, `s'' = f b''`.
        rw [Finset.sum_eq_single r₂]
        · have hsupp' (s' : BitString q) (hs' : s' ∉ Finset.univ.image f) :
              (∑ r'' : Bool, ∑ s'' : BitString q,
                (if r₁ = r'' then 1 else 0) *
                  (if ∀ k : Fin q, k ≠ w → s'' k = ref k then U x₁ (s'' w) else 0) *
                  marg (r'', s'') (r₂, s')) *
                ((if r₂ = r₂ then 1 else 0) *
                  star (if ∀ k : Fin q, k ≠ w → s' k = ref k then U x₂ (s' w) else 0)) = 0 := by
            have hnot : ¬∀ k : Fin q, k ≠ w → s' k = ref k := by
              intro hEq; apply hs'
              refine Finset.mem_image.mpr ⟨s' w, Finset.mem_univ _, ?_⟩
              funext k; by_cases hkw : k = w
              · subst hkw; simp [f]
              · simp [f, hkw, hEq k hkw]
            simp [hnot]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
            (fun s' _ hs' => hsupp' s' hs'),
            Finset.sum_image (fun a _ b _ h => hfinj h)]
          have hinner (y₂ : Bool) :
              (∑ r'' : Bool, ∑ s'' : BitString q,
                (if r₁ = r'' then 1 else 0) *
                  (if ∀ k : Fin q, k ≠ w → s'' k = ref k then U x₁ (s'' w) else 0) *
                  marg (r'', s'') (r₂, f y₂)) *
                ((if r₂ = r₂ then 1 else 0) *
                  star (if ∀ k : Fin q, k ≠ w → f y₂ k = ref k then U x₂ (f y₂ w) else 0)) =
              (∑ y₁ : Bool, U x₁ y₁ * marg (r₁, f y₁) (r₂, f y₂)) * star (U x₂ y₂) := by
            rw [Finset.sum_eq_single r₁]
            · have hsupp'' (s'' : BitString q) (hs'' : s'' ∉ Finset.univ.image f) :
                  (if r₁ = r₁ then 1 else 0) *
                    (if ∀ k : Fin q, k ≠ w → s'' k = ref k then U x₁ (s'' w) else 0) *
                    marg (r₁, s'') (r₂, f y₂) = 0 := by
                have hnot : ¬∀ k : Fin q, k ≠ w → s'' k = ref k := by
                  intro hEq; apply hs''
                  refine Finset.mem_image.mpr ⟨s'' w, Finset.mem_univ _, ?_⟩
                  funext k; by_cases hkw : k = w
                  · subst hkw; simp [f]
                  · simp [f, hkw, hEq k hkw]
                simp [hnot]
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
                (fun s'' _ hs'' => hsupp'' s'' hs''),
                Finset.sum_image (fun a _ b _ h => hfinj h)]
              have hf2 : ∀ k : Fin q, k ≠ w → f y₂ k = ref k := fun k hk => by simp [f, hk]
              have hfw2 : f y₂ w = y₂ := by simp [f]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hf2)]
              simp only [hfw2, ite_true, one_mul]
              congr 1
              refine Finset.sum_congr rfl fun y₁ _ => ?_
              have hf1 : ∀ k : Fin q, k ≠ w → f y₁ k = ref k := fun k hk => by simp [f, hk]
              have hfw1 : f y₁ w = y₁ := by simp [f]
              rw [ite_eq_left_of_eq_true _ _ (eq_true hf1), hfw1]
            · intro r'' _ hr''; simp [Ne.symm hr'']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [Finset.sum_congr rfl fun y₂ _ => hinner y₂]
          -- Evaluate `marg (r₁, f y₁) (r₂, f y₂)` using `hfac` and `henv_eq`!
          have hmarg_val (y₁ y₂ : Bool) :
              marg (r₁, f y₁) (r₂, f y₂) =
                ((∑ other : BitString q, ‖envVal ref other‖ ^ 2 : ℝ) : ℂ) *
                  (M (r₁, y₁) * star (M (r₂, y₂))) := by
            have hside_eval (other : BitString q) :
                (if side then
                  ρ (r₁, (other, f y₁)) (r₂, (other, f y₂))
                else
                  ρ (r₁, (f y₁, other)) (r₂, (f y₂, other))) =
                (M (r₁, y₁) * star (M (r₂, y₂))) * ((‖envVal ref other‖ ^ 2 : ℝ) : ℂ) := by
              have h1 : ∀ (r : Bool) (y : Bool),
                  ψ ((wireStateEquiv q).symm (r, if side then (other, f y) else (f y, other))) =
                  M (r, y) * envVal ref other := by
                intro r y
                rw [hfac, henv_eq]
                have hnone : ((wireStateEquiv q).symm
                    (r, if side then (other, f y) else (f y, other))) none = r := by
                  cases side <;> rfl
                have hsw : ((wireStateEquiv q).symm
                    (r, if side then (other, f y) else (f y, other))) (some (side, w)) = y := by
                  cases side <;> simp [wireStateEquiv, f]
                have hreg1 : Function.update
                    (fun k => ((wireStateEquiv q).symm
                      (r, if side then (other, f y) else (f y, other))) (some (side, k))) w false =
                    ref := by
                  funext k
                  by_cases hkw : k = w
                  · subst hkw; simp [href]
                  · cases side <;> simp [wireStateEquiv, f, hkw]
                have hreg2 : (fun k => ((wireStateEquiv q).symm
                    (r, if side then (other, f y) else (f y, other))) (some (!side, k))) =
                    other := by
                  funext k; cases side <;> rfl
                rw [hnone, hsw, hreg1, hreg2]
              have hcc : envVal ref other * star (envVal ref other) =
                  ((‖envVal ref other‖ ^ 2 : ℝ) : ℂ) := by
                rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
              cases hsd : side
              · simp only [Bool.false_eq_true, ite_false, ρ, pureState_apply, Function.comp_apply]
                have e1 := h1 r₁ y₁; have e2 := h1 r₂ y₂
                simp only [hsd, Bool.false_eq_true, ite_false] at e1 e2
                rw [e1, e2, star_mul', ← hcc]; ring
              · simp only [ite_true, ρ, pureState_apply, Function.comp_apply]
                have e1 := h1 r₁ y₁; have e2 := h1 r₂ y₂
                simp only [hsd, ite_true] at e1 e2
                rw [e1, e2, star_mul', ← hcc]; ring
            have hmarg_sum : marg (r₁, f y₁) (r₂, f y₂) =
                ∑ other : BitString q,
                  if side then ρ (r₁, (other, f y₁)) (r₂, (other, f y₂))
                  else ρ (r₁, (f y₁, other)) (r₂, (f y₂, other)) := by
              cases side
              · simp [marg, traceOutThird_apply]
              · simp [marg, traceOutSecond_apply]
            rw [hmarg_sum]
            simp_rw [hside_eval]
            rw [← Finset.mul_sum, ← Complex.ofReal_sum, mul_comm]
          simp_rw [hmarg_val]
          -- Now pull `∑ other ‖envVal ref other‖²` out and apply `hUM` twice!
          calc
            ∑ y₂ : Bool, (∑ y₁ : Bool, U x₁ y₁ *
                (((∑ other : BitString q, ‖envVal ref other‖ ^ 2 : ℝ) : ℂ) *
                  (M (r₁, y₁) * star (M (r₂, y₂))))) * star (U x₂ y₂)
                = ((∑ other : BitString q, ‖envVal ref other‖ ^ 2 : ℝ) : ℂ) *
                    ((∑ y₁ : Bool, U x₁ y₁ * M (r₁, y₁)) *
                      star (∑ y₂ : Bool, U x₂ y₂ * M (r₂, y₂))) := by
                  rw [star_sum, Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun y₂ _ => ?_
                  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun y₁ _ => ?_
                  simp only [star_mul']; ring
            _ = ((∑ other : BitString q, ‖envVal ref other‖ ^ 2 : ℝ) : ℂ) *
                  pureState bell (r₁, x₁) (r₂, x₂) := by
                  rw [hUM r₁ x₁, hUM r₂ x₂, pureState_apply]
        · intro r' _ hr'
          refine Finset.sum_eq_zero fun s' _ => ?_
          simp [Ne.symm hr']
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [href]
    simp_rw [hterm]
    dsimp only [c]
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ref _ => by
      split_ifs <;> simp
  -- Take traces of both sides to get `ρ.trace = c`!
  have htr : ρ.trace = (c : ℂ) := by
    have ht1 := congrArg Matrix.trace happly
    rw [(QuantumChannel.idTensor Bool (extractWireChannel w U hU)).trace_apply,
      trace_smul, trace_pureState, norm_bell] at ht1
    simp only [one_pow, Complex.ofReal_one, smul_eq_mul, mul_one] at ht1
    have hmarg_tr : marg.trace = ρ.trace := by
      cases side
      · simp [marg, traceOutThird_apply, Matrix.trace, Fintype.sum_prod_type]
      · simp only [marg, ite_true, traceOutSecond_apply, Matrix.trace, Matrix.diag_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
    rw [hmarg_tr] at ht1
    exact ht1
  exact ⟨c, hc_nn, happly, htr⟩


end GardenHoseUpperBound

end Papers.arxiv_2402_18648
