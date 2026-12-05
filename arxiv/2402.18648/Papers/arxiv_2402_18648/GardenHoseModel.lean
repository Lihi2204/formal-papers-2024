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

public import Papers.arxiv_2402_18648.Reduction
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nearly matching garden-hose upper and lower bounds for inner product (Section 5.3)

This module formalizes Section 5.3 of `arXiv:2402.18648` ("Linear gate bounds against natural
functions for position-verification" by Vahid Asadi, Richard Cleve, Eric Culf, and Alex May),
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_18648.bellVec` and `bellMeasProj`: the four two-qubit Bell basis states
  `|Φ_{a,b}⟩ = (I ⊗ X^a Z^b)|Ψ⁺⟩` and two-qubit Bell-basis projective measurements on `q` qubits.
* `Papers.arxiv_2402_18648.GardenHoseProtocol`: non-adaptive two-qubit Bell-measurement
  `f`-routing protocol on `q` qubits per side.
* `Papers.arxiv_2402_18648.permA`, `permB`, `permF`, `stepPerm`, `ipHosePerm`: the 6-hose
  permutations `A = (13)(24)`, `B = (35)(46)`, `F = (56)`, and
  `S_i = A^{x_i} B^{y_i} F B^{y_i} A^{x_i}` (Section 5.3, L1197-1208).

## Main results

* `Papers.arxiv_2402_18648.gardenHose_ip_lower_bound` (Section 5.3, L1183-1186): any non-adaptive
  garden-hose `f`-routing protocol for `IP_n` on `q` qubits per side that is `ε`-correct
  (`0 ≤ ε < √3 / 8`, in particular exact `ε = 0`) satisfies `n ≤ 2 log₂(q) · C_M`.
* `Papers.arxiv_2402_18648.ipHosePerm_apply_zero` (Section 5.3, L1208): `∏ S_i` maps hose `0`
  to hose `1` iff `IP_n(x, y) = true` and back to hose `0` iff `IP_n(x, y) = false`.
* `Papers.arxiv_2402_18648.gardenHose_ip_upper_bound` (Section 5.3, L1187-1210): for every
  `n : ℕ`, there exists an exact (`0`-error, zero round-1 quantum communication) quantum
  garden-hose `f`-routing protocol for `IP_n` using `12 n` EPR pairs (`q = 12 n + 1` qubits per
  side) and `C_M ≤ 12 n` (hence `≤ 24 n` and `≤ 30 n`) pairwise disjoint two-qubit Bell-basis
  measurements, with explicit Pauli-frame teleportation decoders.
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Bell basis states and two-qubit Bell-basis projective measurements -/

section BellMeasurements

/-- The four two-qubit Bell basis states `|Φ_{a, b}⟩ = (I ⊗ X^a Z^b)|Ψ⁺⟩` on `Bool × Bool`:
`(false, false)` is `|Ψ⁺⟩`, `(false, true)` is `|Ψ⁻⟩`, `(true, false)` is `|Φ⁺⟩`, and
`(true, true)` is `|Φ⁻⟩`. -/
@[expose] noncomputable def bellVec (a b : Bool) : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun p : Bool × Bool =>
    if p.2 = (p.1 ^^ a) then
      (if b && p.1 then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else 0

/-- Component formula for the Bell basis vector `bellVec a b`. -/
theorem bellVec_apply (a b u v : Bool) :
    bellVec a b (u, v) =
      if v = (u ^^ a) then
        (if b && u then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 :=
  rfl

private theorem bellVec_false_false : bellVec false false = bell := by
  ext ⟨u, v⟩
  cases u <;> cases v <;> simp [bellVec, bell_apply]

/-- `(√2)⁻¹ * (√2)⁻¹ = 2⁻¹` in `ℂ`. -/
private theorem inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]

/-- The four Bell basis vectors are orthonormal. -/
theorem inner_bellVec (a₁ b₁ a₂ b₂ : Bool) :
    inner ℂ (bellVec a₁ b₁) (bellVec a₂ b₂) = if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := by
  have hs2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ * 2 = 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply, bellVec]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [Complex.conj_ofReal] <;> ring_nf <;> simp [hs2]

/-- Each Bell basis vector has unit norm. -/
theorem norm_bellVec (a b : Bool) : ‖bellVec a b‖ = 1 := by
  have h := congrArg Complex.re (inner_bellVec a b a b)
  rw [show (inner ℂ (bellVec a b) (bellVec a b)).re = ‖bellVec a b‖ ^ 2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) (bellVec a b)).symm] at h
  simp only [and_self, ite_true, Complex.one_re] at h
  nlinarith [norm_nonneg (bellVec a b)]

/-- Completeness of the four two-qubit Bell projectors: `∑_{a, b} |Φ_{a,b}⟩⟨Φ_{a,b}| = 1`. -/
theorem sum_pureState_bellVec :
    ∑ o : Bool × Bool, pureState (bellVec o.1 o.2) = 1 := by
  have hs2 : ((Real.sqrt 2 : ℂ) ^ 2)⁻¹ * 2 = 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pureState_apply, bellVec, Matrix.one_apply]
  cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂ <;>
    simp [Complex.conj_ofReal] <;> ring_nf <;> simp [hs2]

/-- Two-qubit Bell-basis measurement projector on wires `(i, j)` of `BitString q` for outcome
`(a, b) : Bool × Bool` (for degenerate `i = j`, reduces to trivial outcome `(false, false)`). -/
@[expose] noncomputable def bellMeasProj (q : ℕ) (i j : Fin q) (a b : Bool) :
    Matrix (BitString q) (BitString q) ℂ :=
  if i = j then
    if a = false ∧ b = false then 1 else 0
  else
    Matrix.of fun s₁ s₂ =>
      if ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s₂ k then
        pureState (bellVec a b) (s₁ i, s₁ j) (s₂ i, s₂ j)
      else 0

/-- Degenerate (`i = j`) evaluation of `bellMeasProj`. -/
theorem bellMeasProj_self (q : ℕ) (i : Fin q) (a b : Bool) :
    bellMeasProj q i i a b = if a = false ∧ b = false then 1 else 0 := by
  simp [bellMeasProj]

/-- Non-degenerate (`i ≠ j`) matrix formula for `bellMeasProj`. -/
theorem bellMeasProj_of_ne (q : ℕ) {i j : Fin q} (hij : i ≠ j) (a b : Bool) :
    bellMeasProj q i j a b =
      Matrix.of fun s₁ s₂ =>
        if ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s₂ k then
          pureState (bellVec a b) (s₁ i, s₁ j) (s₂ i, s₂ j)
        else 0 := by
  simp [bellMeasProj, hij]

/-- `bellMeasProj q i j a b` is Hermitian. -/
theorem bellMeasProj_conjTranspose (q : ℕ) (i j : Fin q) (a b : Bool) :
    (bellMeasProj q i j a b)ᴴ = bellMeasProj q i j a b := by
  unfold bellMeasProj
  split_ifs with hij hab
  · simp
  · simp
  · ext s₁ s₂
    simp only [conjTranspose_apply, Matrix.of_apply]
    have hiff : (∀ k : Fin q, k ≠ i → k ≠ j → s₂ k = s₁ k) ↔
        (∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s₂ k) :=
      ⟨fun h k h1 h2 => (h k h1 h2).symm, fun h k h1 h2 => (h k h1 h2).symm⟩
    by_cases hrest : ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s₂ k
    · have hrest' := hiff.mpr hrest
      rw [ite_eq_left_of_eq_true _ _ (eq_true hrest'), ite_eq_left_of_eq_true _ _ (eq_true hrest)]
      simp [pureState_apply, star_mul', mul_comm]
    · have hrest' : ¬∀ k : Fin q, k ≠ i → k ≠ j → s₂ k = s₁ k := fun h => hrest (hiff.mp h)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hrest'),
        ite_eq_right_of_eq_false _ _ (eq_false hrest), star_zero]

/-- `bellMeasProj q i j a b` is idempotent: `Pᴴ P = P`. -/
theorem bellMeasProj_conjTranspose_mul_self (q : ℕ) (i j : Fin q) (a b : Bool) :
    (bellMeasProj q i j a b)ᴴ * bellMeasProj q i j a b = bellMeasProj q i j a b := by
  rw [bellMeasProj_conjTranspose]
  unfold bellMeasProj
  split_ifs with hij hab
  · simp
  · simp
  · ext s₁ s₂
    simp only [Matrix.mul_apply, Matrix.of_apply]
    by_cases hrest : ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s₂ k
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest)]
      let f : Bool × Bool → BitString q := fun p => Function.update (Function.update s₁ i p.1) j p.2
      have hfinj : Function.Injective f := by
        intro ⟨p1, p2⟩ ⟨q1, q2⟩ heq
        have hi := congrFun heq i
        have hj := congrFun heq j
        simp only [f, Function.update_self, Function.update_of_ne hij] at hi hj
        exact Prod.ext hi hj
      have hsupp (s : BitString q) (hs : s ∉ Finset.univ.image f) :
          (if ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s k then
            pureState (bellVec a b) (s₁ i, s₁ j) (s i, s j) else 0) *
          (if ∀ k : Fin q, k ≠ i → k ≠ j → s k = s₂ k then
            pureState (bellVec a b) (s i, s j) (s₂ i, s₂ j) else 0) = 0 := by
        have hnot : ¬∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s k := by
          intro hEq
          apply hs
          refine Finset.mem_image.mpr ⟨(s i, s j), Finset.mem_univ _, ?_⟩
          funext k
          by_cases hkj : k = j
          · subst hkj; simp [f]
          · by_cases hki : k = i
            · subst hki; simp [f, hij]
            · simp [f, hkj, hki, hEq k hki hkj]
        simp [hnot]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun s _ hs => hsupp s hs),
        Finset.sum_image (fun p _ q _ hpq => hfinj hpq)]
      have hterm (p : Bool × Bool) :
          (if ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = f p k then
            pureState (bellVec a b) (s₁ i, s₁ j) (f p i, f p j) else 0) *
          (if ∀ k : Fin q, k ≠ i → k ≠ j → f p k = s₂ k then
            pureState (bellVec a b) (f p i, f p j) (s₂ i, s₂ j) else 0) =
          pureState (bellVec a b) (s₁ i, s₁ j) p * pureState (bellVec a b) p (s₂ i, s₂ j) := by
        have h1 : ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = f p k := fun k hki hkj => by
          simp [f, hki, hkj]
        have h2 : ∀ k : Fin q, k ≠ i → k ≠ j → f p k = s₂ k := fun k hki hkj => by
          rw [← h1 k hki hkj]; exact hrest k hki hkj
        have hfi : f p i = p.1 := by simp [f, hij]
        have hfj : f p j = p.2 := by simp [f]
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          hfi, hfj]
      simp_rw [hterm]
      have hinner : ∑ p : Bool × Bool, star ((bellVec a b).ofLp p) * (bellVec a b).ofLp p = 1 := by
        have h := inner_bellVec a b a b
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct] at h
        simpa [Pi.star_apply] using h
      calc
        ∑ p : Bool × Bool,
            pureState (bellVec a b) (s₁ i, s₁ j) p * pureState (bellVec a b) p (s₂ i, s₂ j)
            = pureState (bellVec a b) (s₁ i, s₁ j) (s₂ i, s₂ j) *
                ∑ p : Bool × Bool, star ((bellVec a b).ofLp p) * (bellVec a b).ofLp p := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => by simp only [pureState_apply]; ring
        _ = pureState (bellVec a b) (s₁ i, s₁ j) (s₂ i, s₂ j) := by rw [hinner, mul_one]
    · simp only [hrest, ite_false]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h1 : ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s k
      · have h2 : ¬∀ k : Fin q, k ≠ i → k ≠ j → s k = s₂ k := fun h2 =>
          hrest fun k hki hkj => (h1 k hki hkj).trans (h2 k hki hkj)
        simp [h2]
      · simp [h1]

/-- Completeness of two-qubit Bell measurement on `(i, j)`: `∑_{a, b} P_{a, b} = 1`. -/
theorem sum_bellMeasProj (q : ℕ) (i j : Fin q) :
    ∑ o : Bool × Bool, bellMeasProj q i j o.1 o.2 = 1 := by
  unfold bellMeasProj
  split_ifs with hij
  · rw [Finset.sum_eq_single (false, false)]
    · simp
    · intro ⟨a, b⟩ _ hne
      have hfalse : ¬(a = false ∧ b = false) := fun ⟨ha, hb⟩ => hne (Prod.ext ha hb)
      simp [hfalse]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext s₁ s₂
    rw [Matrix.sum_apply]
    by_cases hrest : ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s₂ k
    · have h1 : (∑ o : Bool × Bool,
          (if ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s₂ k then
            pureState (bellVec o.1 o.2) (s₁ i, s₁ j) (s₂ i, s₂ j) else 0)) =
          (∑ o : Bool × Bool, pureState (bellVec o.1 o.2)) (s₁ i, s₁ j) (s₂ i, s₂ j) := by
        rw [Matrix.sum_apply]
        refine Finset.sum_congr rfl fun o _ => ite_eq_left_of_eq_true _ _ (eq_true hrest)
      change _ = (1 : Matrix (BitString q) (BitString q) ℂ) s₁ s₂
      rw [show (∑ x : Bool × Bool, (Matrix.of fun s₁ s₂ =>
        if ∀ k : Fin q, k ≠ i → k ≠ j → s₁ k = s₂ k then
          pureState (bellVec x.1 x.2) (s₁ i, s₁ j) (s₂ i, s₂ j) else 0) s₁ s₂) =
        (∑ o : Bool × Bool, pureState (bellVec o.1 o.2)) (s₁ i, s₁ j) (s₂ i, s₂ j) from by
          simpa using h1, sum_pureState_bellVec, Matrix.one_apply, Matrix.one_apply]
      by_cases heq : s₁ = s₂
      · subst heq; simp
      · have hne : (s₁ i, s₁ j) ≠ (s₂ i, s₂ j) := by
          intro hpair
          apply heq; funext k
          by_cases hki : k = i
          · subst hki; exact congrArg Prod.fst hpair
          · by_cases hkj : k = j
            · subst hkj; exact congrArg Prod.snd hpair
            · exact hrest k hki hkj
        simp [heq, hne]
    · have hne : s₁ ≠ s₂ := fun h => hrest (by subst h; intros; rfl)
      simp [hrest, hne]

/-- Sequential composition of `c` two-qubit Bell-basis projectors on `BitString q`. -/
@[expose] noncomputable def bellSeqOp (q : ℕ) : {c : ℕ} → (Fin c → Fin q × Fin q) →
    (Fin c → Bool × Bool) → Matrix (BitString q) (BitString q) ℂ
  | 0, _, _ => 1
  | _ + 1, pairs, out =>
      bellSeqOp q (fun k => pairs k.succ) (fun k => out k.succ) *
        bellMeasProj q (pairs 0).1 (pairs 0).2 (out 0).1 (out 0).2

/-- Zero-step `bellSeqOp` is the identity matrix. -/
theorem bellSeqOp_zero (q : ℕ) (pairs : Fin 0 → Fin q × Fin q) (out : Fin 0 → Bool × Bool) :
    bellSeqOp q pairs out = 1 :=
  rfl

/-- Successor step recursion for `bellSeqOp`. -/
theorem bellSeqOp_succ (q : ℕ) {c : ℕ} (pairs : Fin (c + 1) → Fin q × Fin q)
    (out : Fin (c + 1) → Bool × Bool) :
    bellSeqOp q pairs out =
      bellSeqOp q (fun k => pairs k.succ) (fun k => out k.succ) *
        bellMeasProj q (pairs 0).1 (pairs 0).2 (out 0).1 (out 0).2 :=
  rfl

/-- Completeness of `bellSeqOp`: `∑_o (K_o)ᴴ K_o = 1`. -/
theorem sum_bellSeqOp_conjTranspose_mul_self (q : ℕ) :
    ∀ {c : ℕ} (pairs : Fin c → Fin q × Fin q),
      ∑ out : Fin c → Bool × Bool,
        (bellSeqOp q pairs out)ᴴ * bellSeqOp q pairs out = 1
  | 0, _ => by
      have : Unique (Fin 0 → Bool × Bool) := inferInstance
      rw [Fintype.sum_unique]
      simp [bellSeqOp]
  | c + 1, pairs => by
      let e : (Fin (c + 1) → Bool × Bool) ≃ (Bool × Bool) × (Fin c → Bool × Bool) :=
        { toFun := fun f => (f 0, fun k => f k.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by funext k; refine Fin.cases ?_ ?_ k <;> simp
          right_inv := fun ⟨_, _⟩ => by ext <;> simp }
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      have hinner (o0 : Bool × Bool) :
          ∑ rest : Fin c → Bool × Bool,
            (bellSeqOp q pairs (Fin.cons o0 rest))ᴴ * bellSeqOp q pairs (Fin.cons o0 rest) =
          bellMeasProj q (pairs 0).1 (pairs 0).2 o0.1 o0.2 := by
        have hterm (rest : Fin c → Bool × Bool) :
            (bellSeqOp q pairs (Fin.cons o0 rest))ᴴ * bellSeqOp q pairs (Fin.cons o0 rest) =
            (bellMeasProj q (pairs 0).1 (pairs 0).2 o0.1 o0.2)ᴴ *
              ((bellSeqOp q (fun k => pairs k.succ) rest)ᴴ *
                bellSeqOp q (fun k => pairs k.succ) rest) *
              bellMeasProj q (pairs 0).1 (pairs 0).2 o0.1 o0.2 := by
          simp only [bellSeqOp, Fin.cons_zero, Fin.cons_succ, conjTranspose_mul, Matrix.mul_assoc]
        simp_rw [hterm]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum,
          sum_bellSeqOp_conjTranspose_mul_self q (fun k => pairs k.succ),
          Matrix.mul_one, bellMeasProj_conjTranspose_mul_self]
      simp_rw [e, Equiv.coe_fn_symm_mk]
      simp_rw [hinner]
      exact sum_bellMeasProj q (pairs 0).1 (pairs 0).2

end BellMeasurements

/-! ### Quantum Garden-Hose Protocol and Lower Bound `2 log₂(q) C_M ≥ n` (L1183-1186) -/

section GardenHoseModel

/-- A non-adaptive quantum garden-hose `f`-routing protocol on `n`-bit inputs with `q ≥ 1` qubits
held by each of Alice and Bob: given `(x, y)`, Alice performs `cA` two-qubit Bell measurements
`alicePairs x` and Bob performs `cB` two-qubit Bell measurements `bobPairs y` (Section 5.3,
L1181-1193). -/
structure GardenHoseProtocol (n : ℕ) where
  /-- Number of qubits held by each party (`q ≥ 1`; Alice's wire `0` is the input qubit `Q`). -/
  q : ℕ
  /-- Each party holds at least one qubit. -/
  hq : 1 ≤ q
  /-- Output register on Alice's side (`M`). -/
  M : Type
  /-- Output register on Bob's side (`M'`). -/
  M' : Type
  /-- `M` is finite. -/
  instFintypeM : Fintype M
  /-- `M` has decidable equality. -/
  instDecidableEqM : DecidableEq M
  /-- `M'` is finite. -/
  instFintypeM' : Fintype M'
  /-- `M'` has decidable equality. -/
  instDecidableEqM' : DecidableEq M'
  /-- Fixed wire partition mapping Alice and Bob's `q + q` qubits to `M × M'`. -/
  routeEquiv : BitString q × BitString q ≃ M × M'
  /-- Shared entangled resource state on Alice's `q - 1` auxiliary qubits and Bob's `q` qubits. -/
  resource : Matrix (BitString (q - 1) × BitString q) (BitString (q - 1) × BitString q) ℂ
  /-- The shared resource is a valid density matrix. -/
  resource_isDensity : IsDensityMatrix resource
  /-- Number of two-qubit Bell measurements performed by Alice. -/
  cA : ℕ
  /-- Number of two-qubit Bell measurements performed by Bob. -/
  cB : ℕ
  /-- Alice's non-adaptive Bell-measurement pairs as a function of `x`. -/
  alicePairs : BitString n → Fin cA → Fin q × Fin q
  /-- Bob's non-adaptive Bell-measurement pairs as a function of `y`. -/
  bobPairs : BitString n → Fin cB → Fin q × Fin q

attribute [instance] GardenHoseProtocol.instFintypeM GardenHoseProtocol.instDecidableEqM
  GardenHoseProtocol.instFintypeM' GardenHoseProtocol.instDecidableEqM'

namespace GardenHoseProtocol

variable {n : ℕ} (P : GardenHoseProtocol n)

/-- Total number of two-qubit Bell measurements `C_M = cA + cB`. -/
@[expose] def numMeas : ℕ := P.cA + P.cB

/-- Measurement count formula `P.numMeas = P.cA + P.cB`. -/
theorem numMeas_eq : P.numMeas = P.cA + P.cB :=
  rfl

/-- Joint initial state `|Ψ⁺⟩⟨Ψ⁺|_{RQ} ⊗ ρ_{res}` on `R × (A × B)`. -/
@[expose] noncomputable def initState :
    Matrix (Bool × (BitString P.q × BitString P.q))
      (Bool × (BitString P.q × BitString P.q)) ℂ :=
  reindex (initRegisterEquiv P.hq) (initRegisterEquiv P.hq) (pureState bell ⊗ₖ P.resource)

/-- Matrix entry formula for `P.initState`. -/
theorem initState_apply (r₁ r₂ : Bool) (a₁ b₁ a₂ b₂ : BitString P.q) :
    P.initState (r₁, (a₁, b₁)) (r₂, (a₂, b₂)) =
      pureState bell (r₁, a₁ ⟨0, P.hq⟩) (r₂, a₂ ⟨0, P.hq⟩) *
        P.resource (fun i : Fin (P.q - 1) => a₁ ⟨i.1 + 1, by omega⟩, b₁)
          (fun i : Fin (P.q - 1) => a₂ ⟨i.1 + 1, by omega⟩, b₂) := by
  simp only [initState, reindex_apply, submatrix_apply, initRegisterEquiv_symm_apply,
    kroneckerMap_apply]

/-- `P.initState` is a valid density matrix. -/
theorem isDensityMatrix_initState : IsDensityMatrix P.initState :=
  isDensityMatrix_reindex (initRegisterEquiv P.hq)
    (isDensityMatrix_kronecker (isDensityMatrix_pureState norm_bell) P.resource_isDensity)

/-- Routing equivalence extended by identity on `R`. -/
@[expose] def fullRouteEquiv : Bool × (BitString P.q × BitString P.q) ≃ Bool × (P.M × P.M') :=
  Equiv.prodCongr (Equiv.refl Bool) P.routeEquiv

/-- Unnormalized post-measurement state for wiring `(pA, pB)` and Bell outcomes `(oA, oB)`. -/
@[expose] noncomputable def unnormState
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
    Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ :=
  let K : Matrix (Bool × (BitString P.q × BitString P.q))
      (Bool × (BitString P.q × BitString P.q)) ℂ :=
    (1 : Matrix Bool Bool ℂ) ⊗ₖ (bellSeqOp P.q pA oA ⊗ₖ bellSeqOp P.q pB oB)
  reindex P.fullRouteEquiv P.fullRouteEquiv (K * P.initState * Kᴴ)

/-- Explicit formula for `P.unnormState`. -/
theorem unnormState_eq
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
    P.unnormState pA pB oA oB =
      reindex P.fullRouteEquiv P.fullRouteEquiv
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ (bellSeqOp P.q pA oA ⊗ₖ bellSeqOp P.q pB oB)) *
          P.initState *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ (bellSeqOp P.q pA oA ⊗ₖ bellSeqOp P.q pB oB))ᴴ) :=
  rfl

/-- `unnormState` is positive semidefinite. -/
theorem posSemidef_unnormState
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
    (P.unnormState pA pB oA oB).PosSemidef := by
  have h1 : (((1 : Matrix Bool Bool ℂ) ⊗ₖ (bellSeqOp P.q pA oA ⊗ₖ bellSeqOp P.q pB oB)) *
      P.initState *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ (bellSeqOp P.q pA oA ⊗ₖ bellSeqOp P.q pB oB))ᴴ).PosSemidef :=
    P.isDensityMatrix_initState.posSemidef.mul_mul_conjTranspose_same _
  simpa only [unnormState, reindex_apply] using h1.submatrix P.fullRouteEquiv.symm

/-- Probability of Bell outcome `(oA, oB)` under wiring `(pA, pB)`. -/
@[expose] noncomputable def outProb
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) : ℝ :=
  (P.unnormState pA pB oA oB).trace.re

/-- Trace formula for `P.outProb`. -/
theorem outProb_eq
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
    P.outProb pA pB oA oB = (P.unnormState pA pB oA oB).trace.re :=
  rfl

/-- `outProb` is nonnegative. -/
theorem outProb_nonneg
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
    0 ≤ P.outProb pA pB oA oB :=
  (Complex.nonneg_iff.mp (P.posSemidef_unnormState pA pB oA oB).trace_nonneg).1

/-- Complex trace of `unnormState` equals `outProb` coerced to `ℂ`. -/
theorem trace_unnormState_eq_ofReal
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
    ((P.outProb pA pB oA oB : ℝ) : ℂ) = (P.unnormState pA pB oA oB).trace :=
  Complex.ext rfl (by
    simpa using (Complex.nonneg_iff.mp (P.posSemidef_unnormState pA pB oA oB).trace_nonneg).2)

/-- Outcome probabilities sum to `1` for any fixed wiring `(pA, pB)`. -/
theorem sum_outProb_eq_one
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q) :
    ∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool), P.outProb pA pB o.1 o.2 = 1 := by
  have htr (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
      (P.unnormState pA pB oA oB).trace =
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ
          (((bellSeqOp P.q pA oA)ᴴ * bellSeqOp P.q pA oA) ⊗ₖ
            ((bellSeqOp P.q pB oB)ᴴ * bellSeqOp P.q pB oB))) * P.initState).trace := by
    unfold unnormState
    rw [trace_reindex, trace_mul_cycle]
    congr 1
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker, ← mul_kronecker_mul,
      Matrix.one_mul, ← mul_kronecker_mul]
  unfold outProb
  rw [← Complex.re_sum, Fintype.sum_prod_type]
  simp_rw [htr]
  have hsum :
      ∑ oA : Fin P.cA → Bool × Bool, ∑ oB : Fin P.cB → Bool × Bool,
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ
          (((bellSeqOp P.q pA oA)ᴴ * bellSeqOp P.q pA oA) ⊗ₖ
            ((bellSeqOp P.q pB oB)ᴴ * bellSeqOp P.q pB oB))) * P.initState).trace =
      P.initState.trace := by
    simp_rw [← trace_sum, ← Finset.sum_mul]
    have h1 :
        ∑ oA : Fin P.cA → Bool × Bool, ∑ oB : Fin P.cB → Bool × Bool,
          (1 : Matrix Bool Bool ℂ) ⊗ₖ
            (((bellSeqOp P.q pA oA)ᴴ * bellSeqOp P.q pA oA) ⊗ₖ
              ((bellSeqOp P.q pB oB)ᴴ * bellSeqOp P.q pB oB)) = 1 := by
      ext ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩
      rw [Matrix.sum_apply]
      simp_rw [Matrix.sum_apply, kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Matrix.sum_apply, sum_bellSeqOp_conjTranspose_mul_self]
      by_cases h1 : r₁ = r₂ <;> by_cases h2 : a₁ = a₂ <;> by_cases h3 : b₁ = b₂ <;>
        simp [Matrix.one_apply, h1, h2, h3]
    rw [h1, Matrix.one_mul]
  rw [hsum, P.isDensityMatrix_initState.trace_eq_one, Complex.one_re]

/-- Dummy fallback density matrix on `Bool × (P.M × P.M')` used on zero-probability outcomes. -/
@[expose] noncomputable def fallbackState :
    Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ :=
  let m0 : P.M × P.M' := P.routeEquiv (fun _ => false, fun _ => false)
  Matrix.single (false, m0) (false, m0) 1

private theorem isDensityMatrix_fallbackState : IsDensityMatrix P.fallbackState :=
  isDensityMatrix_single _

/-- Normalized conditional post-measurement state for wiring `(pA, pB)` and outcomes `(oA, oB)`. -/
@[expose] noncomputable def condState
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
    Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ :=
  if 0 < P.outProb pA pB oA oB then (P.outProb pA pB oA oB)⁻¹ • P.unnormState pA pB oA oB
  else P.fallbackState

/-- Explicit conditional-state formula for `P.condState`. -/
theorem condState_eq
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
    P.condState pA pB oA oB =
      if 0 < P.outProb pA pB oA oB then (P.outProb pA pB oA oB)⁻¹ • P.unnormState pA pB oA oB
      else P.fallbackState :=
  rfl

/-- `P.condState` is always a valid density matrix. -/
theorem isDensityMatrix_condState
    (pA : Fin P.cA → Fin P.q × Fin P.q) (pB : Fin P.cB → Fin P.q × Fin P.q)
    (oA : Fin P.cA → Bool × Bool) (oB : Fin P.cB → Bool × Bool) :
    IsDensityMatrix (P.condState pA pB oA oB) := by
  unfold condState
  split_ifs with hpos
  · refine ⟨(P.posSemidef_unnormState pA pB oA oB).smul (inv_nonneg.mpr hpos.le), ?_⟩
    rw [trace_smul, ← P.trace_unnormState_eq_ofReal, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · exact P.isDensityMatrix_fallbackState

/-- Operational `ε`-correctness of a garden-hose protocol on input `(x, y)` for target bit `b`. -/
@[expose] def IsCorrectOn (x y : BitString n) (b : Bool) (ε : ℝ) : Prop :=
  match b with
  | false =>
      ∃ 𝒟 : (Fin P.cA → Bool × Bool) → (Fin P.cB → Bool × Bool) → QuantumChannel P.M Bool,
        purifiedDistance
          (∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
            (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) •
              (QuantumChannel.idTensor Bool (𝒟 o.1 o.2)).apply
                (traceOutThird (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)))
          (pureState bell) ≤ ε
  | true =>
      ∃ 𝒟 : (Fin P.cA → Bool × Bool) → (Fin P.cB → Bool × Bool) → QuantumChannel P.M' Bool,
        purifiedDistance
          (∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
            (P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 : ℂ) •
              (QuantumChannel.idTensor Bool (𝒟 o.1 o.2)).apply
                (traceOutSecond (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)))
          (pureState bell) ≤ ε

/-- `P` is `ε`-correct for `f` on every input `(x, y) ∈ {0,1}^n × {0,1}^n`. -/
@[expose] def IsCorrect (f : BitString n → BitString n → Bool) (ε : ℝ) : Prop :=
  ∀ x y : BitString n, P.IsCorrectOn x y (f x y) ε

end GardenHoseProtocol

/-- **Garden-hose lower bound for inner product (Section 5.3, L1183-1186)**:
Any non-adaptive quantum garden-hose `f`-routing protocol `P` for `IP_n` on `q` qubits per side
that is `ε`-correct (`0 ≤ ε < √3 / 8`, in particular exact `ε = 0`) uses `C_M` two-qubit Bell
measurements satisfying `n ≤ 2 log₂(q) · C_M`. -/
theorem gardenHose_ip_lower_bound {n : ℕ} (P : GardenHoseProtocol n) {ε : ℝ}
    (hε_lt : ε < Real.sqrt 3 / 8)
    (hcorr : P.IsCorrect (ipFunc (n := n)) ε) :
    (n : ℝ) ≤ 2 * Real.logb 2 (P.q : ℝ) * (P.numMeas : ℝ) := by
  let θ : ℝ := Real.sqrt 3 / 4
  have hθ_pos : 0 < θ := by positivity
  let PairA := Fin P.cA → Fin P.q × Fin P.q
  let PairB := Fin P.cB → Fin P.q × Fin P.q
  let eA : PairA ≃ Fin (Fintype.card PairA) := Fintype.equivFin PairA
  let eB : PairB ≃ Fin (Fintype.card PairB) := Fintype.equivFin PairB
  have hcardA : Fintype.card PairA = (P.q * P.q) ^ P.cA := by
    simp [PairA, Fintype.card_prod]
  have hcardB : Fintype.card PairB = (P.q * P.q) ^ P.cB := by
    simp [PairB, Fintype.card_prod]
  -- Deterministic referee: probability weight of outcomes landing in `⋃_{ε'<θ} S̃^{ε'}_1`.
  let _ : DecidablePred (fun s : Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ =>
      ∃ ε' < θ, s ∈ froutingSet1 ε') := fun _ => Classical.propDecidable _
  let weight1 (pA : PairA) (pB : PairB) : ℝ :=
    ∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
      if ∃ ε' < θ, P.condState pA pB o.1 o.2 ∈ froutingSet1 ε' then
        P.outProb pA pB o.1 o.2
      else 0
  let refBit (pA : PairA) (pB : PairB) : Bool :=
    @decide (1 / 2 < weight1 pA pB) (Classical.propDecidable _)
  let Q : EntangledSMPProtocol n :=
    { dA := 1
      dB := 1
      state := 1
      isDensity := ⟨Matrix.PosSemidef.one, by simp⟩
      msgA := Fintype.card PairA
      msgB := Fintype.card PairB
      msgA_pos := by rw [hcardA]; exact pow_pos (Nat.mul_pos P.hq P.hq) _
      msgB_pos := by rw [hcardB]; exact pow_pos (Nat.mul_pos P.hq P.hq) _
      alicePOVM := fun x => POVM.const (eA (P.alicePairs x))
      bobPOVM := fun y => POVM.const (eB (P.bobPairs y))
      referee := fun mA mB => PMF.pure (refBit (eA.symm mA) (eB.symm mB)) }
  have hQ_corr : Q.IsCorrect (ipFunc (n := n)) 0 0 := by
    refine ⟨Finset.univ, ?_, fun ⟨x, y⟩ _ => ?_⟩
    · simp [Fintype.card_prod, two_mul, pow_add]
    · have hout_eq (b : Bool) :
          Q.outputProb x y b =
            if refBit (P.alicePairs x) (P.bobPairs y) = b then 1 else 0 := by
        rw [EntangledSMPProtocol.outputProb_eq]
        simp_rw [EntangledSMPProtocol.jointProb_eq]
        dsimp only [Q]
        rw [Finset.sum_eq_single (eA (P.alicePairs x))]
        · rw [Finset.sum_eq_single (eB (P.bobPairs y))]
          · simp only [POVM.const, ite_true, one_kronecker_one, Matrix.mul_one,
              Equiv.symm_apply_apply, PMF.pure_apply]
            have htr1 : (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ).trace.re = 1 := by
              simp [Matrix.trace]
            rw [htr1, one_mul]
            by_cases hb : refBit (P.alicePairs x) (P.bobPairs y) = b
            · rw [hb]; simp
            · have hne : b ≠ refBit (P.alicePairs x) (P.bobPairs y) := fun h => hb h.symm
              simp [hb, hne]
          · intro mB _ hmB; simp [POVM.const, hmB]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro mA _ hmA
          refine Finset.sum_eq_zero fun mB _ => ?_
          simp [POVM.const, hmA]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hout_eq (ipFunc x y)]
      have hdec : refBit (P.alicePairs x) (P.bobPairs y) = ipFunc x y := by
        have hxy := hcorr x y
        have hp_sum := P.sum_outProb_eq_one (P.alicePairs x) (P.bobPairs y)
        cases hf : ipFunc x y
        · -- `ipFunc x y = false`: `weight1 ≤ ε / θ < 1 / 2`.
          rw [hf] at hxy
          obtain ⟨𝒟, h𝒟⟩ := hxy
          have hmean :
              ∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
                P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 *
                  froutingError0 (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)
                    (𝒟 o.1 o.2) ≤ ε := by
            simp_rw [froutingError0_eq]
            refine le_trans ?_ h𝒟
            exact sum_mul_purifiedDistance_pureState_le
              (Finset.univ : Finset ((Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool)))
              (fun o => P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2)
              (fun o _ => P.outProb_nonneg (P.alicePairs x) (P.bobPairs y) o.1 o.2) hp_sum
              (fun o => (QuantumChannel.idTensor Bool (𝒟 o.1 o.2)).apply
                (traceOutThird (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)))
              (fun o _ => (QuantumChannel.idTensor Bool (𝒟 o.1 o.2)).isDensityMatrix_apply
                (isDensityMatrix_traceOutThird
                  (P.isDensityMatrix_condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)))
              norm_bell
          have hθ_mul : θ * weight1 (P.alicePairs x) (P.bobPairs y) ≤ ε := by
            refine le_trans ?_ hmean
            unfold weight1
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun o _ => ?_
            split_ifs with hex
            · rcases hex with ⟨ε', hε'_lt, hmem1⟩
              have hge : θ ≤ froutingError0
                  (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2) (𝒟 o.1 o.2) := by
                by_contra hlt
                push Not at hlt
                let εmax := max (froutingError0
                  (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2) (𝒟 o.1 o.2)) ε'
                have hempty := frouting_disjoint_sets (M := P.M) (M' := P.M')
                  (max_lt hlt hε'_lt)
                have h0' : P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2 ∈
                    froutingSet0 εmax :=
                  ⟨P.isDensityMatrix_condState _ _ o.1 o.2, 𝒟 o.1 o.2, le_max_left _ _⟩
                have h1' : P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2 ∈
                    froutingSet1 εmax := by
                  obtain ⟨hd, 𝒟', h𝒟'⟩ := hmem1
                  exact ⟨hd, 𝒟', h𝒟'.trans (le_max_right _ _)⟩
                have hcontra : P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2 ∈
                    (∅ : Set _) := hempty ▸ ⟨h0', h1'⟩
                exact hcontra
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hge (P.outProb_nonneg _ _ o.1 o.2)
            · rw [mul_zero]
              exact mul_nonneg (P.outProb_nonneg _ _ o.1 o.2) (purifiedDistance_nonneg _ _)
          have hlt_half : weight1 (P.alicePairs x) (P.bobPairs y) < 1 / 2 := by
            have h1 : weight1 (P.alicePairs x) (P.bobPairs y) ≤ ε / θ := by
              rw [le_div_iff₀ hθ_pos, mul_comm]; exact hθ_mul
            have h2 : ε / θ < 1 / 2 := by
              rw [div_lt_iff₀ hθ_pos]; dsimp only [θ]; linarith
            exact h1.trans_lt h2
          simp only [refBit, decide_eq_false_iff_not]
          linarith
        · -- `ipFunc x y = true`: `weight1 ≥ 1 - ε / θ > 1 / 2`.
          rw [hf] at hxy
          obtain ⟨𝒟, h𝒟⟩ := hxy
          have hmean :
              ∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
                P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2 *
                  froutingError1 (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)
                    (𝒟 o.1 o.2) ≤ ε := by
            simp_rw [froutingError1_eq]
            refine le_trans ?_ h𝒟
            exact sum_mul_purifiedDistance_pureState_le
              (Finset.univ : Finset ((Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool)))
              (fun o => P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2)
              (fun o _ => P.outProb_nonneg (P.alicePairs x) (P.bobPairs y) o.1 o.2) hp_sum
              (fun o => (QuantumChannel.idTensor Bool (𝒟 o.1 o.2)).apply
                (traceOutSecond (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)))
              (fun o _ => (QuantumChannel.idTensor Bool (𝒟 o.1 o.2)).isDensityMatrix_apply
                (isDensityMatrix_traceOutSecond
                  (P.isDensityMatrix_condState (P.alicePairs x) (P.bobPairs y) o.1 o.2)))
              norm_bell
          have hbad_le : θ * (1 - weight1 (P.alicePairs x) (P.bobPairs y)) ≤ ε := by
            have hcompl : 1 - weight1 (P.alicePairs x) (P.bobPairs y) =
                ∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
                  if ¬∃ ε' < θ, P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2 ∈
                      froutingSet1 ε' then
                    P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2
                  else 0 := by
              have hadd : weight1 (P.alicePairs x) (P.bobPairs y) +
                  (∑ o : (Fin P.cA → Bool × Bool) × (Fin P.cB → Bool × Bool),
                    if ¬∃ ε' < θ, P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2 ∈
                        froutingSet1 ε' then
                      P.outProb (P.alicePairs x) (P.bobPairs y) o.1 o.2
                    else 0) = 1 := by
                unfold weight1
                rw [← Finset.sum_add_distrib, ← hp_sum]
                refine Finset.sum_congr rfl fun o _ => by split_ifs <;> simp
              linarith
            rw [hcompl, Finset.mul_sum]
            refine le_trans ?_ hmean
            refine Finset.sum_le_sum fun o _ => ?_
            split_ifs with hex
            · rw [mul_zero]
              exact mul_nonneg (P.outProb_nonneg _ _ o.1 o.2) (purifiedDistance_nonneg _ _)
            · have hge : θ ≤ froutingError1
                  (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2) (𝒟 o.1 o.2) := by
                by_contra hlt
                push Not at hlt
                exact hex ⟨froutingError1
                  (P.condState (P.alicePairs x) (P.bobPairs y) o.1 o.2) (𝒟 o.1 o.2),
                  hlt, P.isDensityMatrix_condState _ _ o.1 o.2, 𝒟 o.1 o.2, le_rfl⟩
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hge (P.outProb_nonneg _ _ o.1 o.2)
          have hgt_half : 1 / 2 < weight1 (P.alicePairs x) (P.bobPairs y) := by
            have h1 : 1 - weight1 (P.alicePairs x) (P.bobPairs y) ≤ ε / θ := by
              rw [le_div_iff₀ hθ_pos, mul_comm]; exact hbad_le
            have h2 : ε / θ < 1 / 2 := by
              rw [div_lt_iff₀ hθ_pos]; dsimp only [θ]; linarith
            linarith
          simp only [refBit, decide_eq_true_eq]
          linarith
      simp [hdec]
  have hQ_cost : Q.cost ≤ 2 * Real.logb 2 (P.q : ℝ) * (P.numMeas : ℝ) := by
    rw [EntangledSMPProtocol.cost_eq, GardenHoseProtocol.numMeas_eq]
    dsimp only [Q]
    rw [hcardA, hcardB]
    push_cast
    have hq_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast P.hq
    have hlog_nn : 0 ≤ Real.logb 2 (P.q : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast P.hq)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_mul hq_pos.ne' hq_pos.ne']
    refine max_le ?_ ?_ <;> nlinarith [Nat.cast_nonneg (α := ℝ) P.cA, Nat.cast_nonneg (α := ℝ) P.cB]
  have hn_le : (n : ℝ) ≤ twoWayStarComplexity (ipFunc (n := n)) 0 := by
    have h := twoWay_ip_lower_bound n le_rfl (by norm_num)
    simpa using h
  calc
    (n : ℝ) ≤ twoWayStarComplexity (ipFunc (n := n)) 0 := hn_le
    _ = twoWayStarComplexity (ipFunc (n := n)) (0 + (1 - 0) * 0) := by norm_num
    _ ≤ oneWayStarComplexity (ipFunc (n := n)) 0 0 :=
          twoWayStarComplexity_le_oneWayStarComplexity ipFunc le_rfl (by norm_num) le_rfl
    _ ≤ smpStarComplexity (ipFunc (n := n)) 0 0 :=
          oneWayStarComplexity_le_smpStarComplexity ipFunc le_rfl le_rfl
    _ ≤ Q.cost :=
          csInf_le ⟨0, by rintro c ⟨R, _, hc⟩; exact R.cost_nonneg.trans hc⟩ ⟨Q, hQ_corr, le_rfl⟩
    _ ≤ 2 * Real.logb 2 (P.q : ℝ) * (P.numMeas : ℝ) := hQ_cost

end GardenHoseModel

/-! ### 6-hose permutations for `IP_n` (Section 5.3, L1197-1208) -/

section HosePermutations

/-- Permutation `A = (0 2)(1 3)` on `Fin 6` (paper's `(1 3)(2 4)`, L1199). -/
@[expose] def permA : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 2 * Equiv.swap 1 3

/-- Permutation `B = (2 4)(3 5)` on `Fin 6` (paper's `(3 5)(4 6)`, L1200). -/
@[expose] def permB : Equiv.Perm (Fin 6) :=
  Equiv.swap 2 4 * Equiv.swap 3 5

/-- Permutation `F = (4 5)` on `Fin 6` (paper's `(5 6)`, L1201). -/
@[expose] def permF : Equiv.Perm (Fin 6) :=
  Equiv.swap 4 5

/-- `permA` is an involution: `A² = 1`. -/
theorem permA_mul_self : permA * permA = 1 := by decide

/-- `permB` is an involution: `B² = 1`. -/
theorem permB_mul_self : permB * permB = 1 := by decide

/-- `permF` is an involution: `F² = 1`. -/
theorem permF_mul_self : permF * permF = 1 := by decide

/-- Alice's conditional permutation `A^x` on `Fin 6`. -/
@[expose] def alicePerm (x : Bool) : Equiv.Perm (Fin 6) :=
  if x then permA else 1

/-- Bob's conditional permutation `B^y F B^y` on `Fin 6`. -/
@[expose] def bobPerm (y : Bool) : Equiv.Perm (Fin 6) :=
  (if y then permB else 1) * permF * (if y then permB else 1)

/-- Single-bit garden-hose permutation `S(a, b) = A^a B^b F B^b A^a` (L1205). -/
@[expose] def stepPerm (a b : Bool) : Equiv.Perm (Fin 6) :=
  alicePerm a * bobPerm b * alicePerm a

/-- Factorization of `stepPerm a b` into Alice and Bob permutations. -/
theorem stepPerm_eq (a b : Bool) :
    stepPerm a b = alicePerm a * bobPerm b * alicePerm a :=
  rfl

/-- `alicePerm x` is an involution. -/
theorem alicePerm_mul_self (x : Bool) : alicePerm x * alicePerm x = 1 := by
  cases x <;> decide

/-- `stepPerm a b` swaps hoses `0` and `1` iff `a && b = true` (Section 5.3, L1208). -/
theorem stepPerm_apply_zero (a b : Bool) :
    stepPerm a b 0 = if a && b then 1 else 0 := by
  cases a <;> cases b <;> decide

/-- `stepPerm a b` swaps hoses `1` and `0` iff `a && b = true` (Section 5.3, L1208). -/
theorem stepPerm_apply_one (a b : Bool) :
    stepPerm a b 1 = if a && b then 0 else 1 := by
  cases a <;> cases b <;> decide

/-- Prefix composition `S_{k-1} ⋯ S_0` of the first `k` garden-hose permutations. -/
@[expose] def ipHosePrefix {n : ℕ} (x y : BitString n) : (k : ℕ) → k ≤ n → Equiv.Perm (Fin 6)
  | 0, _ => 1
  | k + 1, hk => stepPerm (x ⟨k, hk⟩) (y ⟨k, hk⟩) * ipHosePrefix x y k (Nat.le_of_succ_le hk)

/-- Full garden-hose permutation `S_{n-1} ⋯ S_0` for `(x, y) ∈ {0,1}^n × {0,1}^n`. -/
@[expose] def ipHosePerm {n : ℕ} (x y : BitString n) : Equiv.Perm (Fin 6) :=
  ipHosePrefix x y n le_rfl

/-- Prefix parity of `x · y` on coordinates `< k`. -/
@[expose] def ipPrefix {n : ℕ} (x y : BitString n) : (k : ℕ) → k ≤ n → Bool
  | 0, _ => false
  | k + 1, hk => xor (ipPrefix x y k (Nat.le_of_succ_le hk)) (x ⟨k, hk⟩ && y ⟨k, hk⟩)

/-- Empty prefix parity is `false`. -/
theorem ipPrefix_zero {n : ℕ} (x y : BitString n) (hk : 0 ≤ n) :
    ipPrefix x y 0 hk = false :=
  rfl

/-- Full prefix parity equals `ipFunc x y`. -/
theorem ipPrefix_full {n : ℕ} (x y : BitString n) :
    ipPrefix x y n le_rfl = ipFunc x y := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ n),
      ipPrefix x y k hk =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (x i && y i) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hempty : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ := by
        ext i; simp
      rw [hempty, Finset.sum_empty]; rfl
    | succ k ih =>
      intro hk
      let idx : Fin n := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin n => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, idx,
          Fin.ext_iff]
        omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin n => i.1 < k) := by
        simp [idx]
      rw [ipPrefix, ih (Nat.le_of_succ_le hk), hfilt, Finset.sum_insert hnotmem]
      generalize ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k), (x i && y i) = s
      cases s <;> cases (x idx && y idx) <;> rfl
  have huniv : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by
    ext i; simp
  rw [hgen n le_rfl, huniv, ipFunc_eq_dotProduct]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> rfl

/-- Prefix invariant: after `k` steps, hose `0` maps to `1` iff the prefix parity is `true` and
to `0` otherwise. -/
private theorem ipHosePrefix_apply_zero {n : ℕ} (x y : BitString n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ipHosePrefix x y k hk 0 = if ipPrefix x y k hk then 1 else 0
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [ipHosePrefix, Equiv.Perm.mul_apply, ipHosePrefix_apply_zero x y k
        (Nat.le_of_succ_le hk), ipPrefix]
      by_cases hp : ipPrefix x y k (Nat.le_of_succ_le hk) = true
      · simp only [hp, ite_true, Bool.true_xor]
        rw [stepPerm_apply_one]
        cases (x ⟨k, hk⟩ && y ⟨k, hk⟩) <;> rfl
      · have hpf : ipPrefix x y k (Nat.le_of_succ_le hk) = false :=
          Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ite_false, Bool.false_xor]
        exact stepPerm_apply_zero _ _

/-- **Combinatorial correctness of the 6-hose permutation construction (Section 5.3, L1208)**:
`ipHosePerm x y 0 = 1` if `IP_n(x, y) = true` and `0` if `IP_n(x, y) = false`. -/
theorem ipHosePerm_apply_zero {n : ℕ} (x y : BitString n) :
    ipHosePerm x y 0 = if ipFunc x y then 1 else 0 := by
  rw [ipHosePerm, ipHosePrefix_apply_zero, ipPrefix_full]

end HosePermutations

end Papers.arxiv_2402_18648
