module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.NLQC
public import CslibFrontier.Foundations.Quantum.POVM.Density

/-!
# Qubit $f$-BB84 definitions, Hadamard symmetry, and explicit 0-error protocol

Formalizes Definition 7 (`def:qubitfbb84`), the Hadamard-input symmetry `pFBB84(¬f) = pFBB84(f)`,
and an explicit 0-error teleportation `f`-BB84 protocol establishing non-vacuity of
`fBB84CostPerfect` (`arXiv:2402.18647`, Section 3.2).

## Main definitions

* `Papers.arxiv_2402_18647.hadamard2`, `Papers.arxiv_2402_18647.bb84Proj`: the single-qubit
  Hadamard gate `H` and BB84 projectors `Π^{q, b} = H^q |b⟩⟨b| H^q`.
* `Papers.arxiv_2402_18647.IsFBB84Correct`: Definition 7 (`def:qubitfbb84`), `ε`-correctness of a
  qubit `f`-BB84 protocol.
* `Papers.arxiv_2402_18647.fBB84Cost`, `Papers.arxiv_2402_18647.fBB84CostPerfect`: minimal
  entanglement cost `pFBB84(f)`.
* `Papers.arxiv_2402_18647.teleportFBB84Protocol`: explicit 0-error teleportation `f`-BB84
  protocol.

## Main results

* `Papers.arxiv_2402_18647.fBB84Cost_not`: Hadamard-input symmetry `pFBB84(¬f) = pFBB84(f)`.
* `Papers.arxiv_2402_18647.exists_fBB84Correct_zero`: every Boolean function on finite `X` admits
  a `0`-correct qubit `f`-BB84 protocol.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset QuantumChannel
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Hadamard gate and BB84 projectors -/

section BB84Projectors

/-- Single-qubit Hadamard matrix `H = (1 / √2) [[1, 1], [1, -1]]` on `Bool`. -/
noncomputable def hadamard2 : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if a && b then -1 else 1

theorem hadamard2_apply (a b : Bool) :
    hadamard2 a b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * if a && b then -1 else 1 := by rfl

theorem hadamard2_isHermitian : hadamard2.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [hadamard2, conjTranspose_apply]

theorem hadamard2_transpose : hadamard2ᵀ = hadamard2 := by
  ext a b
  cases a <;> cases b <;> simp [hadamard2]

theorem hadamard2_mul_self : hadamard2 * hadamard2 = 1 := by
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, hadamard2_apply, Matrix.one_apply]
  cases a <;> cases b <;> simp only [Bool.and_false, Bool.and_true,
    ↓reduceIte, mul_one, mul_neg, neg_mul, neg_neg, reduceCtorEq]
  · calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [hsq]
      _ = 1 := by norm_num
  · ring
  · ring
  · calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        = (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [hsq]
      _ = 1 := by norm_num

theorem hadamard2_mem_unitaryGroup : hadamard2 ∈ unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, hadamard2_isHermitian.eq,
    hadamard2_mul_self]

/-- BB84 projector `Π^{q, b} = H^q |b⟩⟨b| H^q` (`q = false` for computational basis,
`q = true` for Hadamard basis). -/
noncomputable def bb84Proj (q b : Bool) : Matrix Bool Bool ℂ :=
  if q then hadamard2 * single b b (1 : ℂ) * hadamard2 else single b b (1 : ℂ)

theorem bb84Proj_false (b : Bool) : bb84Proj false b = single b b (1 : ℂ) := by rfl

theorem bb84Proj_true (b : Bool) :
    bb84Proj true b = hadamard2 * single b b (1 : ℂ) * hadamard2 := by rfl

theorem bb84Proj_posSemidef (q b : Bool) : (bb84Proj q b).PosSemidef := by
  have hsingle : (single b b (1 : ℂ)).PosSemidef := by
    have heq : single b b (1 : ℂ) = (single b b (1 : ℂ))ᴴ * single b b (1 : ℂ) := by
      ext i j; simp only [Matrix.mul_apply, single_apply, conjTranspose_apply, Fintype.sum_bool]
      cases b <;> cases i <;> cases j <;> simp
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  cases q
  · exact hsingle
  · rw [bb84Proj_true]
    have hmul := hsingle.mul_mul_conjTranspose_same hadamard2
    rwa [hadamard2_isHermitian.eq] at hmul

theorem bb84Proj_isHermitian (q b : Bool) : (bb84Proj q b).IsHermitian :=
  (bb84Proj_posSemidef q b).isHermitian

theorem sum_bb84Proj (q : Bool) : ∑ b : Bool, bb84Proj q b = 1 := by
  have h1 : ∑ b : Bool, single b b (1 : ℂ) = 1 := by
    ext i j
    simp only [Matrix.sum_apply, single_apply, Matrix.one_apply, Fintype.sum_bool]
    cases i <;> cases j <;> simp
  cases q
  · simpa [bb84Proj] using h1
  · simp only [bb84Proj, ↓reduceIte, ← Matrix.mul_sum, ← Matrix.sum_mul, h1, Matrix.mul_one,
      hadamard2_mul_self]

theorem hadamard2_mul_bb84Proj_mul_hadamard2 (q b : Bool) :
    hadamard2 * bb84Proj (!q) b * hadamard2 = bb84Proj q b := by
  cases q
  · simp only [Bool.not_false, bb84Proj_true, bb84Proj_false]
    calc
      hadamard2 * (hadamard2 * single b b 1 * hadamard2) * hadamard2
        = (hadamard2 * hadamard2) * single b b 1 * (hadamard2 * hadamard2) := by
            simp only [Matrix.mul_assoc]
      _ = single b b 1 := by rw [hadamard2_mul_self, Matrix.one_mul, Matrix.mul_one]
  · simp [bb84Proj_false, bb84Proj_true]

theorem bb84Proj_true_apply_false_false (b : Bool) :
    bb84Proj true b false false = (2 : ℂ)⁻¹ := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h1]; push_cast; rfl
  rw [bb84Proj_true]
  simp only [Matrix.mul_apply, Fintype.sum_bool, hadamard2_apply, single_apply]
  cases b <;> simp [hsq]

end BB84Projectors

/-! ### Definition 7 (`def:qubitfbb84`): $f$-BB84 correctness, cost, and Hadamard symmetry -/

section FBB84Defs

/-- **Definition 7 (`def:qubitfbb84`)**: a qubit NLQC protocol `P` completes the `f`-BB84 task
`ε`-correctly if for every `(x, y)` there exist binary POVMs `ΛM` on `P.M` and `ΛM'` on `P.M'`
such that Alice, Bob, and the referee (measuring `R` in basis `H^{f(x,y)}`) obtain the same
outcome with probability at least `1 - ε`. -/
@[expose] def IsFBB84Correct {X Y : Type*} (P : NLQCProtocol X Y Bool)
    (f : X × Y → Bool) (ε : ℝ) : Prop :=
  ∀ x y, ∃ (ΛM : POVM Bool P.M) (ΛM' : POVM Bool P.M'),
    1 - ε ≤ ∑ b : Bool,
      (((bb84Proj (f (x, y)) b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) * P.midState x y).trace).re

/-- Minimal entanglement cost `log₂ d_E` of an `ε`-correct qubit `f`-BB84 protocol. -/
@[expose] noncomputable def fBB84Cost {X Y : Type} (f : X × Y → Bool) (ε : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ P : NLQCProtocol X Y Bool, IsFBB84Correct P f ε ∧ P.entanglementCost = c }

/-- Minimal entanglement cost `pFBB84(f)` of a perfectly correct (`ε = 0`) qubit `f`-BB84
protocol. -/
@[expose] noncomputable def fBB84CostPerfect {X Y : Type} (f : X × Y → Bool) : ℝ :=
  fBB84Cost f 0

theorem fBB84Cost_eq_sInf {X Y : Type} (f : X × Y → Bool) (ε : ℝ) :
    fBB84Cost f ε =
      sInf { c : ℝ | ∃ P : NLQCProtocol X Y Bool, IsFBB84Correct P f ε ∧ P.entanglementCost = c } :=
  rfl

theorem fBB84CostPerfect_eq {X Y : Type} (f : X × Y → Bool) :
    fBB84CostPerfect f = fBB84Cost f 0 :=
  rfl

/-- Pre-composing Alice's input register `Q = Bool` with a local Hadamard gate `H`, preserving the
exact resource state and Schmidt rank. -/
@[expose] noncomputable def NLQCProtocol.hadamardInput {X Y : Type*}
    (P : NLQCProtocol X Y Bool) : NLQCProtocol X Y Bool where
  L := P.L
  R_E := P.R_E
  M₀ := P.M₀
  M₀' := P.M₀'
  M₁ := P.M₁
  M₁' := P.M₁'
  resource := P.resource
  resource_norm := P.resource_norm
  alice x := (P.alice x).comp
    (ofIsometry (hadamard2 ⊗ₖ (1 : Matrix P.L P.L ℂ)) (by
      rw [conjTranspose_kronecker, hadamard2_isHermitian.eq, conjTranspose_one,
        ← mul_kronecker_mul, hadamard2_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]))
  bob := P.bob

theorem NLQCProtocol.resourceSchmidtRank_hadamardInput {X Y : Type*}
    (P : NLQCProtocol X Y Bool) :
    P.hadamardInput.resourceSchmidtRank = P.resourceSchmidtRank := by
  rw [resourceSchmidtRank_eq, resourceSchmidtRank_eq]
  rfl

theorem NLQCProtocol.entanglementCost_hadamardInput {X Y : Type*}
    (P : NLQCProtocol X Y Bool) :
    P.hadamardInput.entanglementCost = P.entanglementCost := by
  rw [entanglementCost_eq, entanglementCost_eq, resourceSchmidtRank_hadamardInput]

private theorem apply_idTensor_conj_left {Q A B : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Φ : QuantumChannel A B) (U : Matrix Q Q ℂ) (ρ : Matrix (Q × A) (Q × A) ℂ) :
    (Φ.idTensor Q).apply ((U ⊗ₖ (1 : Matrix A A ℂ)) * ρ * (U ⊗ₖ (1 : Matrix A A ℂ))ᴴ) =
      (U ⊗ₖ (1 : Matrix B B ℂ)) * ((Φ.idTensor Q).apply ρ) * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
  rw [apply_idTensor_eq, apply_idTensor_eq, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun c _ => ?_
  have h1 : ((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c) * (U ⊗ₖ (1 : Matrix A A ℂ)) =
      (U ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  have h2 : (U ⊗ₖ (1 : Matrix A A ℂ))ᴴ * ((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c)ᴴ =
      ((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c)ᴴ * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, h1]
  calc
    ((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c) *
        ((U ⊗ₖ (1 : Matrix A A ℂ)) * ρ * (U ⊗ₖ (1 : Matrix A A ℂ))ᴴ) *
        ((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c)ᴴ
      = (((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c) * (U ⊗ₖ (1 : Matrix A A ℂ))) * ρ *
          ((U ⊗ₖ (1 : Matrix A A ℂ))ᴴ * ((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c)ᴴ) := by
            simp only [Matrix.mul_assoc]
    _ = ((U ⊗ₖ (1 : Matrix B B ℂ)) * ((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c)) * ρ *
          (((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c)ᴴ * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ) := by
            rw [h1, h2]
    _ = (U ⊗ₖ (1 : Matrix B B ℂ)) *
          (((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c) * ρ * ((1 : Matrix Q Q ℂ) ⊗ₖ Φ.kraus c)ᴴ) *
          (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ := by
            simp only [Matrix.mul_assoc]

theorem NLQCProtocol.firstRoundChannel_hadamardInput {X Y : Type*}
    (P : NLQCProtocol X Y Bool) (x : X) (y : Y) (ρ : Matrix Bool Bool ℂ) :
    (P.hadamardInput.firstRoundChannel x y).apply ρ =
      (P.firstRoundChannel x y).apply (hadamard2 * ρ * hadamard2ᴴ) := by
  have hV : (hadamard2 ⊗ₖ (1 : Matrix P.L P.L ℂ))ᴴ * (hadamard2 ⊗ₖ (1 : Matrix P.L P.L ℂ)) = 1 := by
    rw [conjTranspose_kronecker, hadamard2_isHermitian.eq, conjTranspose_one,
      ← mul_kronecker_mul, hadamard2_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]
  have happ : P.hadamardInput.appendResourceChan.apply ρ = P.appendResourceChan.apply ρ := by
    rw [apply_appendResourceChan, apply_appendResourceChan]
    rfl
  rw [apply_firstRoundChannel, apply_firstRoundChannel, happ]
  change reindex P.regroupEquiv P.regroupEquiv
      ((((P.alice x).comp (ofIsometry (hadamard2 ⊗ₖ (1 : Matrix P.L P.L ℂ)) hV)).tensor
        (P.bob y)).apply (P.appendResourceChan.apply ρ)) =
    reindex P.regroupEquiv P.regroupEquiv
      (((P.alice x).tensor (P.bob y)).apply
        (P.appendResourceChan.apply (hadamard2 * ρ * hadamard2ᴴ)))
  congr 1
  have hstep : ∀ (A : Matrix (Bool × P.L) (Bool × P.L) ℂ) (B : Matrix P.R_E P.R_E ℂ),
      (((P.alice x).comp (ofIsometry (hadamard2 ⊗ₖ (1 : Matrix P.L P.L ℂ)) hV)).tensor
        (P.bob y)).apply (A ⊗ₖ B) =
      ((P.alice x).tensor (P.bob y)).apply
        (((hadamard2 ⊗ₖ (1 : Matrix P.L P.L ℂ)) * A *
          (hadamard2 ⊗ₖ (1 : Matrix P.L P.L ℂ))ᴴ) ⊗ₖ B) := fun A B => by
    rw [apply_tensor_kronecker, apply_tensor_kronecker, apply_comp, apply_ofIsometry]
  have hres : ∀ (M : Matrix Bool Bool ℂ),
      P.appendResourceChan.apply M =
        ∑ r₁ : P.R_E, ∑ r₂ : P.R_E,
          (M ⊗ₖ Matrix.of fun l₁ l₂ => (pureState P.resource) (l₁, r₁) (l₂, r₂)) ⊗ₖ
            single r₁ r₂ (1 : ℂ) := fun M => by
    rw [apply_appendResourceChan]
    ext ⟨⟨q₁, l₁⟩, r₁⟩ ⟨⟨q₂, l₂⟩, r₂⟩
    simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      kroneckerMap_apply, Matrix.sum_apply, single_apply, of_apply]
    rw [Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single r₂]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ ha; simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hres ρ, hres (hadamard2 * ρ * hadamard2ᴴ), map_sum, map_sum]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun r₂ _ => ?_
  rw [hstep]
  congr 1
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

theorem NLQCProtocol.midState_hadamardInput {X Y : Type*}
    (P : NLQCProtocol X Y Bool) (x : X) (y : Y) :
    P.hadamardInput.midState x y =
      (hadamard2 ⊗ₖ (1 : Matrix (P.M × P.M') (P.M × P.M') ℂ)) *
        P.midState x y *
        (hadamard2 ⊗ₖ (1 : Matrix (P.M × P.M') (P.M × P.M') ℂ))ᴴ := by
  have hBell : ((1 : Matrix Bool Bool ℂ) ⊗ₖ hadamard2) * pureState (maxEntangled Bool) *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ hadamard2)ᴴ =
      (hadamard2 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * pureState (maxEntangled Bool) *
      (hadamard2 ⊗ₖ (1 : Matrix Bool Bool ℂ))ᴴ := by
    have hvec : ((1 : Matrix Bool Bool ℂ) ⊗ₖ hadamard2) *ᵥ (maxEntangled Bool).ofLp =
        (hadamard2 ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ (maxEntangled Bool).ofLp := by
      ext ⟨r, q⟩
      cases r <;> cases q <;>
        simp [mulVec, dotProduct, Fintype.sum_prod_type,
          kroneckerMap_apply, maxEntangled_apply, hadamard2_apply]
    have hps : ∀ (U : Matrix (Bool × Bool) (Bool × Bool) ℂ),
        U * pureState (maxEntangled Bool) * Uᴴ =
        pureState (WithLp.toLp 2 (U *ᵥ (maxEntangled Bool).ofLp)) := fun U => by
      ext i j
      simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, mulVec, dotProduct,
        Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [hps, hps, hvec]
  rw [NLQCProtocol.midState_eq, NLQCProtocol.midState_eq, ← apply_idTensor_conj_left, ← hBell]
  have hΨ : pureState (maxEntangled Bool) = ∑ r₁ : Bool, ∑ r₂ : Bool,
      single r₁ r₂ (1 : ℂ) ⊗ₖ
        Matrix.of fun q₁ q₂ => (pureState (maxEntangled Bool)) (r₁, q₁) (r₂, q₂) := by
    ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
    rw [Finset.sum_eq_single r₁]
    · rw [Finset.sum_eq_single r₂]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ ha; simp [ha]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  conv_lhs => rw [hΨ]
  conv_rhs => rw [hΨ]
  rw [map_sum, Matrix.mul_sum, Matrix.sum_mul, map_sum]
  refine sum_congr rfl fun r₁ _ => ?_
  rw [map_sum, Matrix.mul_sum, Matrix.sum_mul, map_sum]
  refine sum_congr rfl fun r₂ _ => ?_
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, apply_idTensor_kronecker, apply_idTensor_kronecker,
    P.firstRoundChannel_hadamardInput]
  rfl

/-- Applying a local Hadamard gate on Alice's input qubit turns any `ε`-correct `f`-BB84 protocol
into an `ε`-correct `(¬f)`-BB84 protocol with identical entanglement cost. -/
theorem isFBB84Correct_hadamardInput {X Y : Type*} {P : NLQCProtocol X Y Bool}
    {f : X × Y → Bool} {ε : ℝ} (hP : IsFBB84Correct P f ε) :
    IsFBB84Correct P.hadamardInput (fun p => !(f p)) ε := by
  intro x y
  obtain ⟨ΛM, ΛM', hΛ⟩ := hP x y
  refine ⟨ΛM, ΛM', ?_⟩
  refine le_trans hΛ (le_of_eq ?_)
  refine sum_congr rfl fun b _ => ?_
  congr 1
  rw [P.midState_hadamardInput]
  let U : Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ :=
    hadamard2 ⊗ₖ (1 : Matrix (P.M × P.M') (P.M × P.M') ℂ)
  have hU_herm : Uᴴ = U := by
    simp only [U, conjTranspose_kronecker, hadamard2_isHermitian.eq, conjTranspose_one]
  change ((bb84Proj (f (x, y)) b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) * P.midState x y).trace =
    ((bb84Proj (!(f (x, y))) b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) * (U * P.midState x y * Uᴴ)).trace
  rw [show ((bb84Proj (!(f (x, y))) b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) *
        (U * P.midState x y * Uᴴ)).trace =
      ((Uᴴ * (bb84Proj (!(f (x, y))) b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) * U) *
        P.midState x y).trace by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]]
  rw [hU_herm]
  have hconj : U * (bb84Proj (!(f (x, y))) b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b)) * U =
      bb84Proj (f (x, y)) b ⊗ₖ (ΛM.effect b ⊗ₖ ΛM'.effect b) := by
    simp only [U, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hadamard2_mul_bb84Proj_mul_hadamard2]
  rw [hconj]

theorem fBB84Cost_not {X Y : Type} (f : X × Y → Bool) (ε : ℝ) :
    fBB84Cost (fun p => !(f p)) ε = fBB84Cost f ε := by
  unfold fBB84Cost
  congr 1
  ext c
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨P.hadamardInput, ?_, P.entanglementCost_hadamardInput⟩
    have h := isFBB84Correct_hadamardInput hP
    simpa only [Bool.not_not] using h
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P.hadamardInput, isFBB84Correct_hadamardInput hP, P.entanglementCost_hadamardInput⟩

end FBB84Defs

/-! ### Explicit 0-error $f$-BB84 protocol (non-vacuity of `fBB84CostPerfect`) -/

section FBB84Teleportation

private def fbb84Phase (b q : Bool) : ℂ :=
  if b && q then -1 else 1

private theorem fbb84Phase_star (b q : Bool) : star (fbb84Phase b q) = fbb84Phase b q := by
  cases b <;> cases q <;> simp [fbb84Phase]

private theorem fbb84Phase_sq (b q : Bool) : fbb84Phase b q * fbb84Phase b q = 1 := by
  cases b <;> cases q <;> simp [fbb84Phase]

private theorem sum_fbb84Phase_mul (q q' : Bool) :
    ∑ b : Bool, fbb84Phase b q * fbb84Phase b q' = if q = q' then 2 else 0 := by
  cases q <;> cases q' <;> norm_num [fbb84Phase]

private noncomputable def basisGate (q : Bool) : Matrix Bool Bool ℂ :=
  if q then hadamard2 else 1

private theorem basisGate_isHermitian (q : Bool) : (basisGate q).IsHermitian := by
  cases q
  · exact Matrix.isHermitian_one
  · exact hadamard2_isHermitian

private theorem basisGate_mul_self (q : Bool) : basisGate q * basisGate q = 1 := by
  cases q
  · simp [basisGate]
  · exact hadamard2_mul_self

private theorem sum_star_basisGate_mul (q u₁ u₂ : Bool) :
    ∑ c : Bool, star (basisGate q c u₁) * basisGate q c u₂ = if u₁ = u₂ then 1 else 0 := by
  have h := congrFun (congrFun (basisGate_mul_self q) u₁) u₂
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hEq : ∀ c : Bool, basisGate q u₁ c = star (basisGate q c u₁) := fun c => by
    simpa only [conjTranspose_apply] using
      (congrFun (congrFun (basisGate_isHermitian q).eq u₁) c).symm
  simpa only [hEq] using h

private theorem sum_basisGate_mul_star (q c : Bool) :
    ∑ t : Bool, basisGate q c t * star (basisGate q c t) = 1 := by
  have h := congrFun (congrFun (basisGate_mul_self q) c) c
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [↓reduceIte] at h
  have hEq : ∀ t : Bool, basisGate q t c = star (basisGate q c t) := fun t => by
    simpa only [conjTranspose_apply] using
      (congrFun (congrFun (basisGate_isHermitian q).eq t) c).symm
  simpa only [hEq] using h

private theorem bb84_single_wire_overlap (q a b cx : Bool) :
    ∑ r₁ : Bool, ∑ r₂ : Bool,
      bb84Proj q (xor cx (if q then b else a)) r₂ r₁ *
        (fbb84Phase b (xor a r₁) * basisGate q cx (xor a r₁)) *
        star (fbb84Phase b (xor a r₂) * basisGate q cx (xor a r₂)) = 1 := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, h1]; push_cast; rfl
  have hsq' : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    simpa only [Complex.ofReal_inv] using hsq
  have hH : ∀ i j : Bool, bb84Proj true i j false =
      if i then (2 : ℂ)⁻¹ * (if j then -1 else 1) else (2 : ℂ)⁻¹ := fun i j => by
    rw [bb84Proj_true]
    simp only [Matrix.mul_apply, Fintype.sum_bool, hadamard2_apply, single_apply]
    cases i <;> cases j <;> simp [hsq]
  have hH1 : ∀ i j : Bool, bb84Proj true i j true =
      if i then (2 : ℂ)⁻¹ * (if j then 1 else -1) else (2 : ℂ)⁻¹ := fun i j => by
    rw [bb84Proj_true]
    simp only [Matrix.mul_apply, Fintype.sum_bool, hadamard2_apply, single_apply]
    cases i <;> cases j <;> simp [hsq]
  cases q
  · simp only [Bool.false_eq_true, ↓reduceIte, bb84Proj_false, basisGate, Fintype.sum_bool,
      single_apply, Matrix.one_apply, fbb84Phase, star_mul']
    cases a <;> cases b <;> cases cx <;> simp
  · simp only [↓reduceIte, basisGate, Fintype.sum_bool, hH, hH1, hadamard2_apply, fbb84Phase,
      star_mul', RCLike.star_def, Complex.conj_ofReal]
    cases a <;> cases b <;> cases cx <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true,
        mul_one, one_mul, mul_neg, neg_mul, neg_neg] <;>
      · ring_nf
        have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsq']
        rw [hsq2]
        norm_num

/-- Explicit 0-error teleportation `f`-BB84 protocol for any `f : X × Y → Bool` on finite `X`:
Alice performs a Bell measurement on `(Q, L_x)` and sends `(a, b)` to both Alice and Bob; Bob
measures every wire `x'` of `R_E` in basis `H^{f(x', y)}` and sends `c : X → Bool` to both. -/
noncomputable def teleportFBB84Protocol {X Y : Type} [Fintype X] [DecidableEq X]
    (f : X × Y → Bool) : NLQCProtocol X Y Bool where
  L := X → Bool
  R_E := X → Bool
  M₀ := Bool × Bool
  M₀' := Bool × Bool
  M₁ := X → Bool
  M₁' := X → Bool
  resource := maxEntangled (X → Bool)
  resource_norm := norm_maxEntangled
  alice x :=
    let K : (Bool × Bool × (X → Bool)) →
        Matrix ((Bool × Bool) × (Bool × Bool)) (Bool × (X → Bool)) ℂ :=
      fun ⟨a, b, u⟩ =>
        Matrix.of fun out inp =>
          if u x = false ∧ out = ((a, b), (a, b)) ∧ (∀ x', x' ≠ x → inp.2 x' = u x') ∧
              inp.1 = xor a (inp.2 x) then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b (inp.2 x)
          else 0
    { numKraus := Fintype.card (Bool × Bool × (X → Bool))
      kraus := fun i => K ((Fintype.equivFin _).symm i)
      tracePreserving := by
        rw [← (Fintype.equivFin (Bool × Bool × (X → Bool))).sum_comp]
        simp only [Equiv.symm_apply_apply]
        have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
          have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
          rw [← Complex.ofReal_mul, h1]; push_cast; rfl
        ext ⟨q₁, v₁⟩ ⟨q₂, v₂⟩
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
          K, of_apply]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type (f := fun p : Bool × (X → Bool) => _)]
        have hinner : ∀ a b : Bool, ∀ u : X → Bool,
            ∑ out : (Bool × Bool) × (Bool × Bool),
              star (if u x = false ∧ out = ((a, b), (a, b)) ∧ (∀ x', x' ≠ x → v₁ x' = u x') ∧
                  q₁ = xor a (v₁ x) then
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b (v₁ x) else 0) *
              (if u x = false ∧ out = ((a, b), (a, b)) ∧ (∀ x', x' ≠ x → v₂ x' = u x') ∧
                  q₂ = xor a (v₂ x) then
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b (v₂ x) else 0) =
            if u = Function.update v₁ x false ∧ (∀ x', x' ≠ x → v₂ x' = v₁ x') ∧
                q₁ = xor a (v₁ x) ∧ q₂ = xor a (v₂ x) then
              (2 : ℂ)⁻¹ * (fbb84Phase b (v₁ x) * fbb84Phase b (v₂ x))
            else 0 := by
          intro a b u
          rw [Finset.sum_eq_single ((a, b), (a, b))]
          · by_cases hcond : u = Function.update v₁ x false ∧ (∀ x', x' ≠ x → v₂ x' = v₁ x') ∧
                q₁ = xor a (v₁ x) ∧ q₂ = xor a (v₂ x)
            · rcases hcond with ⟨rfl, hoff, hq1, hq2⟩
              have hux : Function.update v₁ x false x = false := Function.update_self x false v₁
              have h1 : ∀ x', x' ≠ x → v₁ x' = Function.update v₁ x false x' := fun x' hx' =>
                (Function.update_of_ne hx' false v₁).symm
              have h2 : ∀ x', x' ≠ x → v₂ x' = Function.update v₁ x false x' := fun x' hx' =>
                (hoff x' hx').trans (h1 x' hx')
              rw [ite_eq_left_iff.mpr (fun h => (h ⟨hux, rfl, h1, hq1⟩).elim),
                ite_eq_left_iff.mpr (fun h => (h ⟨hux, rfl, h2, hq2⟩).elim),
                ite_eq_left_iff.mpr (fun h => (h ⟨rfl, hoff, hq1, hq2⟩).elim)]
              simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, fbb84Phase_star]
              calc
                (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b (v₁ x) *
                    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b (v₂ x))
                  = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                      (fbb84Phase b (v₁ x) * fbb84Phase b (v₂ x)) := by ring
                _ = (2 : ℂ)⁻¹ * (fbb84Phase b (v₁ x) * fbb84Phase b (v₂ x)) := by rw [hsq]
            · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
              split_ifs with h1 h2
              · exfalso
                apply hcond
                refine ⟨?_, fun x' hx' => (h2.2.2.1 x' hx').trans (h1.2.2.1 x' hx').symm,
                  h1.2.2.2, h2.2.2.2⟩
                funext x'
                by_cases hx' : x' = x
                · subst hx'; rw [Function.update_self, h1.1]
                · rw [Function.update_of_ne hx']; exact (h1.2.2.1 x' hx').symm
              · simp
              · simp
              · simp
          · intro out _ hout; simp [hout]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp_rw [hinner]
        have hsum_u : ∀ a b : Bool,
            ∑ u : X → Bool,
              (if u = Function.update v₁ x false ∧ (∀ x', x' ≠ x → v₂ x' = v₁ x') ∧
                  q₁ = xor a (v₁ x) ∧ q₂ = xor a (v₂ x) then
                (2 : ℂ)⁻¹ * (fbb84Phase b (v₁ x) * fbb84Phase b (v₂ x)) else 0) =
            if (∀ x', x' ≠ x → v₂ x' = v₁ x') ∧ q₁ = xor a (v₁ x) ∧ q₂ = xor a (v₂ x) then
              (2 : ℂ)⁻¹ * (fbb84Phase b (v₁ x) * fbb84Phase b (v₂ x)) else 0 := by
          intro a b
          rw [Finset.sum_eq_single (Function.update v₁ x false)]
          · simp
          · intro u _ hu; simp [hu]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp_rw [hsum_u]
        have hsum_b : ∀ a : Bool,
            ∑ b : Bool,
              (if (∀ x', x' ≠ x → v₂ x' = v₁ x') ∧ q₁ = xor a (v₁ x) ∧ q₂ = xor a (v₂ x) then
                (2 : ℂ)⁻¹ * (fbb84Phase b (v₁ x) * fbb84Phase b (v₂ x)) else 0) =
            if (∀ x', x' ≠ x → v₂ x' = v₁ x') ∧ q₁ = xor a (v₁ x) ∧ q₂ = xor a (v₂ x) ∧
                v₁ x = v₂ x then 1 else 0 := by
          intro a
          by_cases hc : (∀ x', x' ≠ x → v₂ x' = v₁ x') ∧ q₁ = xor a (v₁ x) ∧ q₂ = xor a (v₂ x)
          · simp_rw [ite_eq_left_iff.mpr (fun h => (h hc).elim)]
            rw [← Finset.mul_sum, sum_fbb84Phase_mul]
            by_cases hvx : v₁ x = v₂ x
            · rw [ite_eq_left_iff.mpr (fun h => (h hvx).elim),
                ite_eq_left_iff.mpr (fun h => (h ⟨hc.1, hc.2.1, hc.2.2, hvx⟩).elim)]
              norm_num
            · rw [ite_eq_right_iff.mpr (fun h => (hvx h).elim),
                ite_eq_right_iff.mpr (fun h => (hvx h.2.2.2).elim), mul_zero]
          · rw [ite_eq_right_iff.mpr (fun h => (hc ⟨h.1, h.2.1, h.2.2.1⟩).elim)]
            exact Finset.sum_eq_zero fun b _ => ite_eq_right_iff.mpr (fun h => (hc h).elim)
        simp_rw [hsum_b]
        by_cases heq : (q₁, v₁) = (q₂, v₂)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          simp only [↓reduceIte, implies_true, true_and]
          rw [Finset.sum_eq_single (xor q₁ (v₁ x))]
          · have hx : xor (xor q₁ (v₁ x)) (v₁ x) = q₁ := by cases q₁ <;> cases v₁ x <;> rfl
            simp [hx]
          · intro a _ ha
            have hne : q₁ ≠ xor a (v₁ x) := by
              intro hq; apply ha; revert hq; cases q₁ <;> cases a <;> cases v₁ x <;> decide
            simp [hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · simp only [heq, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hnc : ¬ ((∀ x', x' ≠ x → v₂ x' = v₁ x') ∧ q₁ = xor a (v₁ x) ∧
              q₂ = xor a (v₂ x) ∧ v₁ x = v₂ x) := by
            rintro ⟨hoff, h1, h2, hvx⟩
            apply heq
            have hv : v₁ = v₂ := by
              funext x'
              by_cases hx' : x' = x
              · subst hx'; exact hvx
              · exact (hoff x' hx').symm
            subst hv
            exact Prod.ext (h1.trans h2.symm) rfl
          simp [hnc] }
  bob y :=
    let L : (X → Bool) → Matrix ((X → Bool) × (X → Bool)) (X → Bool) ℂ :=
      fun c => Matrix.of fun out v =>
        if out = (c, c) then ∏ x' : X, basisGate (f (x', y)) (c x') (v x') else 0
    { numKraus := Fintype.card (X → Bool)
      kraus := fun i => L ((Fintype.equivFin _).symm i)
      tracePreserving := by
        rw [← (Fintype.equivFin (X → Bool)).sum_comp]
        simp only [Equiv.symm_apply_apply]
        ext v₁ v₂
        simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
          L, of_apply]
        have hstep : ∀ c : X → Bool,
            ∑ out : (X → Bool) × (X → Bool),
              star (if out = (c, c) then ∏ x' : X, basisGate (f (x', y)) (c x') (v₁ x') else 0) *
              (if out = (c, c) then ∏ x' : X, basisGate (f (x', y)) (c x') (v₂ x') else 0) =
            ∏ x' : X, star (basisGate (f (x', y)) (c x') (v₁ x')) *
              basisGate (f (x', y)) (c x') (v₂ x') := fun c => by
          rw [Finset.sum_eq_single (c, c)]
          · simp only [↓reduceIte, star_prod, Finset.prod_mul_distrib]
          · intro out _ hout; simp [hout]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp_rw [hstep]
        rw [← Fintype.prod_sum (fun (x' : X) (b : Bool) =>
          star (basisGate (f (x', y)) b (v₁ x')) * basisGate (f (x', y)) b (v₂ x'))]
        simp_rw [sum_star_basisGate_mul]
        by_cases hv : v₁ = v₂
        · subst hv; simp
        · simp only [hv, ↓reduceIte]
          obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, v₁ x₀ ≠ v₂ x₀ := Function.ne_iff.mp hv
          exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀]) }

/-- Exact 0-error correctness of `teleportFBB84Protocol f`. -/
theorem isFBB84Correct_teleport {X Y : Type} [Fintype X] [DecidableEq X]
    (f : X × Y → Bool) :
    IsFBB84Correct (teleportFBB84Protocol f) f 0 := by
  intro x y
  let dec : ((Bool × Bool) × (X → Bool)) → Bool :=
    fun ⟨⟨a, b⟩, c⟩ => xor (c x) (if f (x, y) then b else a)
  let Λ : POVM Bool ((Bool × Bool) × (X → Bool)) :=
    { effect := fun b_out => diagonal fun m => if dec m = b_out then 1 else 0
      posSemidef := fun b_out => by
        rw [Matrix.posSemidef_diagonal_iff]
        intro m
        by_cases h : dec m = b_out <;> simp [h]
      sum_effect := by
        ext m₁ m₂
        simp only [Matrix.sum_apply, diagonal_apply, Matrix.one_apply, Fintype.sum_bool]
        by_cases hm : m₁ = m₂
        · subst hm; cases dec m₁ <;> simp
        · simp [hm] }
  refine ⟨Λ, Λ, ?_⟩
  rw [sub_zero]
  let ρM : Matrix (Bool × (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool))))
      (Bool × (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool)))) ℂ :=
    (teleportFBB84Protocol f).midState x y
  change 1 ≤ ∑ b : Bool,
    (((bb84Proj (f (x, y)) b ⊗ₖ (Λ.effect b ⊗ₖ Λ.effect b)) * ρM).trace).re
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    have h1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, h1]; push_cast; rfl
  -- Evaluate the diagonal `m = m'` block of `ρM`.
  have hmid_diag : ∀ (r₁ r₂ : Bool) (a b : Bool) (c : X → Bool),
      ρM (r₁, (((a, b), c), ((a, b), c))) (r₂, (((a, b), c), ((a, b), c))) =
        (4 : ℂ)⁻¹ * (Fintype.card (X → Bool) : ℂ)⁻¹ *
          (fbb84Phase b (xor a r₁) * basisGate (f (x, y)) (c x) (xor a r₁)) *
          star (fbb84Phase b (xor a r₂) * basisGate (f (x, y)) (c x) (xor a r₂)) := by
    intro r₁ r₂ a b c
    have hstep1 : ρM (r₁, (((a, b), c), ((a, b), c)))
        (r₂, (((a, b), c), ((a, b), c))) =
        (2 : ℂ)⁻¹ * (Fintype.card (X → Bool) : ℂ)⁻¹ *
          ∑ u₁ : X → Bool, ∑ u₂ : X → Bool,
            (((teleportFBB84Protocol f).alice x).apply (single r₁ r₂ 1 ⊗ₖ single u₁ u₂ 1))
              ((a, b), (a, b)) ((a, b), (a, b)) *
            (((teleportFBB84Protocol f).bob y).apply (single u₁ u₂ 1)) (c, c) (c, c) := by
      let ch : Bool × Bool →
          Matrix (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool)))
            (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool))) ℂ :=
        fun p => ((teleportFBB84Protocol f).firstRoundChannel x y).apply (single p.1 p.2 (1 : ℂ))
      let F : Bool × Bool →
          Matrix (Bool × (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool))))
            (Bool × (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool)))) ℂ :=
        fun p => (Fintype.card Bool : ℂ)⁻¹ • (single p.1 p.2 (1 : ℂ) ⊗ₖ ch p)
      have hmid_eq : ρM = ∑ p : Bool × Bool, F p := by
        dsimp only [ρM, F, ch]
        rw [NLQCProtocol.midState_eq, pureState_maxEntangled_decomp Bool, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, apply_idTensor_kronecker]
        rfl
      rw [hmid_eq, Matrix.sum_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single r₂]
        · dsimp only [F]
          simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, single_apply, and_self,
            ↓reduceIte, one_mul, Fintype.card_bool, Nat.cast_ofNat]
          dsimp only [ch]
          rw [NLQCProtocol.apply_firstRoundChannel, NLQCProtocol.apply_appendResourceChan]
          let A_ch : QuantumChannel (Bool × (X → Bool)) ((Bool × Bool) × (Bool × Bool)) :=
            (teleportFBB84Protocol f).alice x
          let B_ch : QuantumChannel (X → Bool) ((X → Bool) × (X → Bool)) :=
            (teleportFBB84Protocol f).bob y
          let T := A_ch.tensor B_ch
          let reg : (((Bool × Bool) × (Bool × Bool)) × ((X → Bool) × (X → Bool))) ≃
              (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool))) :=
            (teleportFBB84Protocol f).regroupEquiv
          change (2 : ℂ)⁻¹ * (reindex reg reg
              (T.apply
                (reindex (Equiv.prodAssoc Bool (X → Bool) (X → Bool)).symm
                  (Equiv.prodAssoc Bool (X → Bool) (X → Bool)).symm
                  (single r₁ r₂ (1 : ℂ) ⊗ₖ pureState (maxEntangled (X → Bool))))))
              (((a, b), c), ((a, b), c)) (((a, b), c), ((a, b), c)) = _
          rw [pureState_maxEntangled_decomp (X → Bool)]
          have hre : reindex (Equiv.prodAssoc Bool (X → Bool) (X → Bool)).symm
              (Equiv.prodAssoc Bool (X → Bool) (X → Bool)).symm
              (single r₁ r₂ (1 : ℂ) ⊗ₖ
                ∑ p : (X → Bool) × (X → Bool),
                  (Fintype.card (X → Bool) : ℂ)⁻¹ • (single p.1 p.2 1 ⊗ₖ single p.1 p.2 1)) =
              ∑ u₁ : X → Bool, ∑ u₂ : X → Bool,
                (Fintype.card (X → Bool) : ℂ)⁻¹ •
                  ((single r₁ r₂ (1 : ℂ) ⊗ₖ single u₁ u₂ 1) ⊗ₖ single u₁ u₂ 1) := by
            ext ⟨⟨q₁, l₁⟩, e₁⟩ ⟨⟨q₂, l₂⟩, e₂⟩
            simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
              kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
              Fintype.sum_prod_type, Finset.mul_sum]
            refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ => by ring
          rw [hre, map_sum, reindex_apply, submatrix_apply, Matrix.sum_apply]
          change (2 : ℂ)⁻¹ * ∑ u₁ : X → Bool,
              (T.apply (∑ u₂ : X → Bool, (Fintype.card (X → Bool) : ℂ)⁻¹ •
                ((single r₁ r₂ (1 : ℂ) ⊗ₖ single u₁ u₂ 1) ⊗ₖ single u₁ u₂ 1)))
              (((a, b), (a, b)), (c, c)) (((a, b), (a, b)), (c, c)) = _
          rw [Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun u₁ _ => ?_
          rw [map_sum, Matrix.sum_apply, Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun u₂ _ => ?_
          rw [map_smul, Matrix.smul_apply, smul_eq_mul, apply_tensor_kronecker, kroneckerMap_apply,
            ← mul_assoc]
          rfl
        · intro q _ hq
          dsimp only [F]; simp [Matrix.smul_apply, kroneckerMap_apply, hq]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro q _ hq
        refine Finset.sum_eq_zero fun q' _ => ?_
        dsimp only [F]; simp [Matrix.smul_apply, kroneckerMap_apply, hq]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hA_eval : ∀ u₁ u₂ : X → Bool,
        (((teleportFBB84Protocol f).alice x).apply (single r₁ r₂ 1 ⊗ₖ single u₁ u₂ 1))
          ((a, b), (a, b)) ((a, b), (a, b)) =
        if (∀ x', x' ≠ x → u₁ x' = u₂ x') ∧ u₁ x = xor a r₁ ∧ u₂ x = xor a r₂ then
          (2 : ℂ)⁻¹ * (fbb84Phase b (xor a r₁) * fbb84Phase b (xor a r₂))
        else 0 := fun u₁ u₂ => by
      rw [QuantumChannel.apply_eq, Matrix.sum_apply]
      let K : (Bool × Bool × (X → Bool)) →
          Matrix ((Bool × Bool) × (Bool × Bool)) (Bool × (X → Bool)) ℂ :=
        fun ⟨a', b', u⟩ =>
          Matrix.of fun out inp =>
            if u x = false ∧ out = ((a', b'), (a', b')) ∧ (∀ x', x' ≠ x → inp.2 x' = u x') ∧
                inp.1 = xor a' (inp.2 x) then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b' (inp.2 x)
            else 0
      change ∑ i : Fin (Fintype.card (Bool × Bool × (X → Bool))),
          (K ((Fintype.equivFin _).symm i) * (single r₁ r₂ (1 : ℂ) ⊗ₖ single u₁ u₂ (1 : ℂ)) *
            (K ((Fintype.equivFin _).symm i))ᴴ) ((a, b), (a, b)) ((a, b), (a, b)) = _
      rw [← (Fintype.equivFin (Bool × Bool × (X → Bool))).sum_comp]
      simp only [Equiv.symm_apply_apply, K, Matrix.mul_apply, conjTranspose_apply,
        kroneckerMap_apply, single_apply, of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single (Function.update u₁ x false)]
          · rw [Finset.sum_eq_single r₂]
            · rw [Finset.sum_eq_single u₂]
              · rw [Finset.sum_eq_single r₁]
                · rw [Finset.sum_eq_single u₁]
                  · have hux : Function.update u₁ x false x = false :=
                      Function.update_self x false u₁
                    have h1 : ∀ x', x' ≠ x → u₁ x' = Function.update u₁ x false x' :=
                      fun x' hx' => (Function.update_of_ne hx' false u₁).symm
                    simp only [↓reduceIte, and_self, mul_one]
                    by_cases hc : (∀ x', x' ≠ x → u₁ x' = u₂ x') ∧
                        u₁ x = xor a r₁ ∧ u₂ x = xor a r₂
                    · rcases hc with ⟨hoff, hu1, hu2⟩
                      have h2 : ∀ x', x' ≠ x → u₂ x' = Function.update u₁ x false x' :=
                        fun x' hx' => (hoff x' hx').symm.trans (h1 x' hx')
                      have hr1 : r₁ = xor a (u₁ x) := by
                        rw [hu1]; cases a <;> cases r₁ <;> rfl
                      have hr2 : r₂ = xor a (u₂ x) := by
                        rw [hu2]; cases a <;> cases r₂ <;> rfl
                      rw [ite_eq_left_iff.mpr (fun h => (h ⟨hux, trivial, h1, hr1⟩).elim),
                        ite_eq_left_iff.mpr (fun h => (h ⟨hux, trivial, h2, hr2⟩).elim),
                        ite_eq_left_iff.mpr (fun h => (h ⟨hoff, hu1, hu2⟩).elim)]
                      simp only [star_mul', RCLike.star_def, Complex.conj_ofReal, fbb84Phase_star]
                      rw [hu1, hu2]
                      calc
                        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b (xor a r₁) *
                            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b (xor a r₂))
                          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                              (fbb84Phase b (xor a r₁) * fbb84Phase b (xor a r₂)) := by ring
                        _ = (2 : ℂ)⁻¹ * (fbb84Phase b (xor a r₁) * fbb84Phase b (xor a r₂)) := by
                              rw [hsq]
                    · rw [ite_eq_right_iff.mpr (fun h => (hc h).elim)]
                      split_ifs with hL1 hL2
                      · exfalso
                        apply hc
                        refine ⟨fun x' hx' => (h1 x' hx').trans (hL2.2.2.1 x' hx').symm, ?_, ?_⟩
                        · rw [hL1.2.2.2]; cases a <;> cases u₁ x <;> rfl
                        · rw [hL2.2.2.2]; cases a <;> cases u₂ x <;> rfl
                      · simp
                      · simp
                      · simp
                  · intro v _ hv; simp [Ne.symm hv]
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
                · intro q _ hq; simp [Ne.symm hq]
                · intro hm; exact (hm (Finset.mem_univ _)).elim
              · intro v _ hv; simp [Ne.symm hv]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
            · intro q _ hq; simp [Ne.symm hq]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · intro u _ hu
            refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun v₂ _ => ?_
            have h0 : ∑ q₁ : Bool, ∑ v₁ : X → Bool,
                (if u x = false ∧ ((a, b), (a, b)) = ((a, b), (a, b)) ∧
                    (∀ x', x' ≠ x → v₁ x' = u x') ∧ q₁ = xor a (v₁ x) then
                  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b (v₁ x) else 0) *
                ((if r₁ = q₁ ∧ r₂ = q₂ then (1 : ℂ) else 0) *
                  (if u₁ = v₁ ∧ u₂ = v₂ then 1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun v₁ _ => ?_
              by_cases hvu : v₁ = u₁
              · subst hvu
                have hn : ¬ (u x = false ∧ (∀ x', x' ≠ x → v₁ x' = u x')) := by
                  rintro ⟨hux, hoff⟩
                  apply hu
                  funext x'
                  by_cases hx' : x' = x
                  · subst hx'; rw [Function.update_self, hux]
                  · rw [Function.update_of_ne hx']; exact (hoff x' hx').symm
                rw [ite_eq_right_iff.mpr (fun h => (hn ⟨h.1, h.2.2.1⟩).elim), zero_mul]
              · simp [Ne.symm hvu]
            rw [h0, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro b' _ hb'
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun q₂ _ =>
            Finset.sum_eq_zero fun v₂ _ => by simp [Ne.symm hb']
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun u _ =>
          Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun v₂ _ => by simp [Ne.symm ha']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hB_eval : ∀ u₁ u₂ : X → Bool,
        (((teleportFBB84Protocol f).bob y).apply (single u₁ u₂ 1)) (c, c) (c, c) =
        (∏ x' : X, basisGate (f (x', y)) (c x') (u₁ x')) *
          star (∏ x' : X, basisGate (f (x', y)) (c x') (u₂ x')) := fun u₁ u₂ => by
      rw [QuantumChannel.apply_eq, Matrix.sum_apply]
      let L : (X → Bool) → Matrix ((X → Bool) × (X → Bool)) (X → Bool) ℂ :=
        fun c' => Matrix.of fun out v =>
          if out = (c', c') then ∏ x' : X, basisGate (f (x', y)) (c' x') (v x') else 0
      change ∑ i : Fin (Fintype.card (X → Bool)),
          (L ((Fintype.equivFin _).symm i) * single u₁ u₂ (1 : ℂ) *
            (L ((Fintype.equivFin _).symm i))ᴴ) (c, c) (c, c) = _
      rw [← (Fintype.equivFin (X → Bool)).sum_comp]
      simp only [Equiv.symm_apply_apply, L, Matrix.mul_apply, conjTranspose_apply,
        single_apply, of_apply]
      rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single u₂]
        · rw [Finset.sum_eq_single u₁]
          · simp
          · intro v _ hv; simp [Ne.symm hv]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro v _ hv; simp [Ne.symm hv]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro c' _ hc'
        refine Finset.sum_eq_zero fun v₂ _ => by simp [Ne.symm hc']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hstep1]
    simp_rw [hA_eval, hB_eval]
    -- Collapse `u₂` to `Function.update u₁ x (xor a r₂)` and evaluate the sum over `u₁`!
    have hsum_u₂ : ∀ u₁ : X → Bool,
        ∑ u₂ : X → Bool,
          (if (∀ x', x' ≠ x → u₁ x' = u₂ x') ∧ u₁ x = xor a r₁ ∧ u₂ x = xor a r₂ then
            (2 : ℂ)⁻¹ * (fbb84Phase b (xor a r₁) * fbb84Phase b (xor a r₂)) else 0) *
          ((∏ x' : X, basisGate (f (x', y)) (c x') (u₁ x')) *
            star (∏ x' : X, basisGate (f (x', y)) (c x') (u₂ x'))) =
        if u₁ x = xor a r₁ then
          (2 : ℂ)⁻¹ *
            (fbb84Phase b (xor a r₁) * basisGate (f (x, y)) (c x) (xor a r₁)) *
            star (fbb84Phase b (xor a r₂) * basisGate (f (x, y)) (c x) (xor a r₂)) *
            ∏ x' ∈ Finset.univ.erase x,
              (basisGate (f (x', y)) (c x') (u₁ x') *
                star (basisGate (f (x', y)) (c x') (u₁ x')))
        else 0 := fun u₁ => by
      rw [Finset.sum_eq_single (Function.update u₁ x (xor a r₂))]
      · by_cases hu1 : u₁ x = xor a r₁
        · have hoff : ∀ x', x' ≠ x → u₁ x' = Function.update u₁ x (xor a r₂) x' :=
            fun x' hx' => (Function.update_of_ne hx' _ _).symm
          have hu2 : Function.update u₁ x (xor a r₂) x = xor a r₂ := Function.update_self _ _ _
          have hcond : (∀ x', x' ≠ x → u₁ x' = Function.update u₁ x (xor a r₂) x') ∧
              u₁ x = xor a r₁ ∧ Function.update u₁ x (xor a r₂) x = xor a r₂ := ⟨hoff, hu1, hu2⟩
          rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim),
            ite_eq_left_iff.mpr (fun h => (h hu1).elim)]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
          have hprod_eq : ∏ x' ∈ Finset.univ.erase x,
              basisGate (f (x', y)) (c x') (Function.update u₁ x (xor a r₂) x') =
              ∏ x' ∈ Finset.univ.erase x, basisGate (f (x', y)) (c x') (u₁ x') :=
            Finset.prod_congr rfl fun x' hx' => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hx')]
          rw [hprod_eq, hu1, hu2, star_mul', star_mul', star_prod, Finset.prod_mul_distrib,
            fbb84Phase_star]
          ring
        · simp [hu1]
      · intro u₂ _ hu₂
        have hnc : ¬ ((∀ x', x' ≠ x → u₁ x' = u₂ x') ∧ u₁ x = xor a r₁ ∧ u₂ x = xor a r₂) := by
          rintro ⟨hoff, _, hu2x⟩
          apply hu₂
          funext x'
          by_cases hx' : x' = x
          · subst hx'; rw [Function.update_self, hu2x]
          · rw [Function.update_of_ne hx']; exact (hoff x' hx').symm
        simp [hnc]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hsum_u₂]
    -- Sum `∏_{x' ≠ x} |W(c x', u₁ x')|^2` over `u₁` with `u₁ x = xor a r₁` equals `1`!
    have hsum_rest :
        ∑ u₁ : X → Bool,
          (if u₁ x = xor a r₁ then
            ∏ x' ∈ Finset.univ.erase x,
              (basisGate (f (x', y)) (c x') (u₁ x') *
                star (basisGate (f (x', y)) (c x') (u₁ x')))
          else 0) = 1 := by
      let e : (X → Bool) ≃ Bool × ({ x' : X // x' ≠ x } → Bool) :=
        { toFun := fun u => (u x, fun p => u p.1)
          invFun := fun ⟨t, g⟩ x' => if h : x' = x then t else g ⟨x', h⟩
          left_inv := fun u => by funext x'; by_cases h : x' = x <;> simp [h]
          right_inv := fun ⟨t, g⟩ => by
            ext
            · simp
            · rename_i p; simp [p.2] }
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (xor a r₁)]
      · simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte, ↓reduceIte]
        have hprod_sub : ∀ g : { x' : X // x' ≠ x } → Bool,
            ∏ x' ∈ Finset.univ.erase x,
              (basisGate (f (x', y)) (c x') (if h : x' = x then xor a r₁ else g ⟨x', h⟩) *
                star (basisGate (f (x', y)) (c x')
                  (if h : x' = x then xor a r₁ else g ⟨x', h⟩))) =
            ∏ p : { x' : X // x' ≠ x },
              (basisGate (f (p.1, y)) (c p.1) (g p) *
                star (basisGate (f (p.1, y)) (c p.1) (g p))) := fun g => by
          rw [← Finset.prod_attach (Finset.univ.erase x)]
          refine Finset.prod_bij
            (fun (p : { x' : X // x' ∈ Finset.univ.erase x }) _ =>
              (⟨p.1, Finset.ne_of_mem_erase p.2⟩ : { x' : X // x' ≠ x }))
            (fun _ _ => Finset.mem_univ _)
            (fun p₁ _ p₂ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun p _ => ⟨⟨p.1, Finset.mem_erase.mpr ⟨p.2, Finset.mem_univ _⟩⟩,
              Finset.mem_attach _ _, rfl⟩)
            (fun p _ => by
              have hne : p.1 ≠ x := Finset.ne_of_mem_erase p.2
              simp [hne])
        simp_rw [hprod_sub]
        rw [← Fintype.prod_sum (fun (p : { x' : X // x' ≠ x }) (b : Bool) =>
          basisGate (f (p.1, y)) (c p.1) b * star (basisGate (f (p.1, y)) (c p.1) b))]
        simp_rw [sum_basisGate_mul_star, Finset.prod_const_one]
      · intro t _ ht; simp [e, ht]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hfactor :
        ∑ u₁ : X → Bool,
          (if u₁ x = xor a r₁ then
            (2 : ℂ)⁻¹ *
              (fbb84Phase b (xor a r₁) * basisGate (f (x, y)) (c x) (xor a r₁)) *
              star (fbb84Phase b (xor a r₂) * basisGate (f (x, y)) (c x) (xor a r₂)) *
              ∏ x' ∈ Finset.univ.erase x,
                (basisGate (f (x', y)) (c x') (u₁ x') *
                  star (basisGate (f (x', y)) (c x') (u₁ x')))
          else 0) =
        ((2 : ℂ)⁻¹ *
          (fbb84Phase b (xor a r₁) * basisGate (f (x, y)) (c x) (xor a r₁)) *
          star (fbb84Phase b (xor a r₂) * basisGate (f (x, y)) (c x) (xor a r₂))) *
        ∑ u₁ : X → Bool,
          (if u₁ x = xor a r₁ then
            ∏ x' ∈ Finset.univ.erase x,
              (basisGate (f (x', y)) (c x') (u₁ x') *
                star (basisGate (f (x', y)) (c x') (u₁ x')))
          else 0) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun u₁ _ => ?_
      by_cases h : u₁ x = xor a r₁ <;> simp [h]
    rw [hfactor, hsum_rest, mul_one]
    ring
  -- Now evaluate the trace sum `∑ b_out, Tr((Π^{f(x,y), b_out} ⊗ Λ^{b_out} ⊗ Λ^{b_out}) ρ) = 1`.
  have hΛ_apply : ∀ (b_out : Bool) (m₁ m₂ : ((Bool × Bool) × (X → Bool))),
      Λ.effect b_out m₁ m₂ = if m₁ = m₂ then if dec m₁ = b_out then 1 else 0 else 0 := by
    intro b_out m₁ m₂; simp [Λ, diagonal_apply]
  have htr_eq : ∑ b_out : Bool,
      ((bb84Proj (f (x, y)) b_out ⊗ₖ (Λ.effect b_out ⊗ₖ Λ.effect b_out)) * ρM).trace = 1 := by
    have htr_term : ∀ b_out : Bool,
        ((bb84Proj (f (x, y)) b_out ⊗ₖ (Λ.effect b_out ⊗ₖ Λ.effect b_out)) * ρM).trace =
        ∑ r₂ : Bool, ∑ m₁ : ((Bool × Bool) × (X → Bool)), ∑ m₁' : ((Bool × Bool) × (X → Bool)),
          ∑ r₁ : Bool, ∑ m₂ : ((Bool × Bool) × (X → Bool)), ∑ m₂' : ((Bool × Bool) × (X → Bool)),
            bb84Proj (f (x, y)) b_out r₂ r₁ *
              ((if m₁ = m₂ then if dec m₁ = b_out then (1 : ℂ) else 0 else 0) *
                (if m₁' = m₂' then if dec m₁' = b_out then (1 : ℂ) else 0 else 0)) *
              ρM (r₁, (m₂, m₂')) (r₂, (m₁, m₁')) := fun b_out => by
      rw [Matrix.trace, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₁' _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m₂ _ => Finset.sum_congr rfl fun m₂' _ => ?_
      simp only [kroneckerMap_apply, hΛ_apply]
    simp_rw [htr_term]
    have hcollapse : ∀ (b_out r₂ : Bool) (m₁ m₁' : ((Bool × Bool) × (X → Bool))),
        ∑ r₁ : Bool, ∑ m₂ : ((Bool × Bool) × (X → Bool)), ∑ m₂' : ((Bool × Bool) × (X → Bool)),
          bb84Proj (f (x, y)) b_out r₂ r₁ *
            ((if m₁ = m₂ then if dec m₁ = b_out then (1 : ℂ) else 0 else 0) *
              (if m₁' = m₂' then if dec m₁' = b_out then (1 : ℂ) else 0 else 0)) *
            ρM (r₁, (m₂, m₂')) (r₂, (m₁, m₁')) =
        if dec m₁ = b_out ∧ dec m₁' = b_out then
          ∑ r₁ : Bool, bb84Proj (f (x, y)) b_out r₂ r₁ *
            ρM (r₁, (m₁, m₁')) (r₂, (m₁, m₁'))
        else 0 := fun b_out r₂ m₁ m₁' => by
      have hinner : ∀ r₁ : Bool,
          ∑ m₂ : ((Bool × Bool) × (X → Bool)), ∑ m₂' : ((Bool × Bool) × (X → Bool)),
            bb84Proj (f (x, y)) b_out r₂ r₁ *
              ((if m₁ = m₂ then if dec m₁ = b_out then (1 : ℂ) else 0 else 0) *
                (if m₁' = m₂' then if dec m₁' = b_out then (1 : ℂ) else 0 else 0)) *
              ρM (r₁, (m₂, m₂')) (r₂, (m₁, m₁')) =
          if dec m₁ = b_out ∧ dec m₁' = b_out then
            bb84Proj (f (x, y)) b_out r₂ r₁ * ρM (r₁, (m₁, m₁')) (r₂, (m₁, m₁'))
          else 0 := fun r₁ => by
        rw [Finset.sum_eq_single m₁]
        · rw [Finset.sum_eq_single m₁']
          · by_cases h1 : dec m₁ = b_out <;> by_cases h2 : dec m₁' = b_out <;> simp [h1, h2]
          · intro m₂' _ hm'; simp [Ne.symm hm']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · intro m₂ _ hm; simp [Ne.symm hm]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      simp_rw [hinner]
      by_cases h : dec m₁ = b_out ∧ dec m₁' = b_out <;> simp [h]
    simp_rw [hcollapse]
    -- Show `ρM (r₁, (m₁, m₁')) (r₂, (m₁, m₁')) = 0` whenever `m₁ ≠ m₁'`.
    have hoff_zero : ∀ (r₁ r₂ : Bool) (m₁ m₁' : ((Bool × Bool) × (X → Bool))), m₁ ≠ m₁' →
        ρM (r₁, (m₁, m₁')) (r₂, (m₁, m₁')) = 0 := by
      intro r₁ r₂ ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₁', b₁'⟩, c₁'⟩ hne
      let ch : Bool × Bool →
          Matrix (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool)))
            (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool))) ℂ :=
        fun p => ((teleportFBB84Protocol f).firstRoundChannel x y).apply (single p.1 p.2 (1 : ℂ))
      let F : Bool × Bool →
          Matrix (Bool × (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool))))
            (Bool × (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool)))) ℂ :=
        fun p => (Fintype.card Bool : ℂ)⁻¹ • (single p.1 p.2 (1 : ℂ) ⊗ₖ ch p)
      have hmid_eq : ρM = ∑ p : Bool × Bool, F p := by
        dsimp only [ρM, F, ch]
        rw [NLQCProtocol.midState_eq, pureState_maxEntangled_decomp Bool, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, apply_idTensor_kronecker]
        rfl
      rw [hmid_eq, Matrix.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun q₁ _ => Finset.sum_eq_zero fun q₂ _ => ?_
      dsimp only [F]
      by_cases hq : q₁ = r₁ ∧ q₂ = r₂
      · rcases hq with ⟨rfl, rfl⟩
        simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, single_apply, and_self,
          ↓reduceIte, one_mul]
        dsimp only [ch]
        rw [NLQCProtocol.apply_firstRoundChannel, NLQCProtocol.apply_appendResourceChan]
        let A_ch : QuantumChannel (Bool × (X → Bool)) ((Bool × Bool) × (Bool × Bool)) :=
          (teleportFBB84Protocol f).alice x
        let B_ch : QuantumChannel (X → Bool) ((X → Bool) × (X → Bool)) :=
          (teleportFBB84Protocol f).bob y
        let T := A_ch.tensor B_ch
        let reg : (((Bool × Bool) × (Bool × Bool)) × ((X → Bool) × (X → Bool))) ≃
            (((Bool × Bool) × (X → Bool)) × ((Bool × Bool) × (X → Bool))) :=
          (teleportFBB84Protocol f).regroupEquiv
        change (Fintype.card Bool : ℂ)⁻¹ *
            (reindex reg reg
              (T.apply
                (reindex (Equiv.prodAssoc Bool (X → Bool) (X → Bool)).symm
                  (Equiv.prodAssoc Bool (X → Bool) (X → Bool)).symm
                  (single q₁ q₂ (1 : ℂ) ⊗ₖ pureState (maxEntangled (X → Bool))))))
              (((a₁, b₁), c₁), ((a₁', b₁'), c₁')) (((a₁, b₁), c₁), ((a₁', b₁'), c₁')) = 0
        rw [pureState_maxEntangled_decomp (X → Bool)]
        have hre : reindex (Equiv.prodAssoc Bool (X → Bool) (X → Bool)).symm
            (Equiv.prodAssoc Bool (X → Bool) (X → Bool)).symm
            (single q₁ q₂ (1 : ℂ) ⊗ₖ
              ∑ p : (X → Bool) × (X → Bool),
                (Fintype.card (X → Bool) : ℂ)⁻¹ • (single p.1 p.2 1 ⊗ₖ single p.1 p.2 1)) =
            ∑ u₁ : X → Bool, ∑ u₂ : X → Bool,
              (Fintype.card (X → Bool) : ℂ)⁻¹ •
                ((single q₁ q₂ (1 : ℂ) ⊗ₖ single u₁ u₂ 1) ⊗ₖ single u₁ u₂ 1) := by
          ext ⟨⟨p₁, l₁⟩, e₁⟩ ⟨⟨p₂, l₂⟩, e₂⟩
          simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
            kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Fintype.sum_prod_type, Finset.mul_sum]
          refine sum_congr rfl fun u₁ _ => sum_congr rfl fun u₂ _ => by ring
        rw [hre, map_sum, reindex_apply, submatrix_apply, Matrix.sum_apply]
        change (Fintype.card Bool : ℂ)⁻¹ * ∑ u₁ : X → Bool,
            (T.apply (∑ u₂ : X → Bool, (Fintype.card (X → Bool) : ℂ)⁻¹ •
              ((single q₁ q₂ (1 : ℂ) ⊗ₖ single u₁ u₂ 1) ⊗ₖ single u₁ u₂ 1)))
            (((a₁, b₁), (a₁', b₁')), (c₁, c₁')) (((a₁, b₁), (a₁', b₁')), (c₁, c₁')) = 0
        suffices h0 : ∑ u₁ : X → Bool, ∑ u₂ : X → Bool,
            (T.apply
              ((Fintype.card (X → Bool) : ℂ)⁻¹ •
                ((single q₁ q₂ (1 : ℂ) ⊗ₖ single u₁ u₂ 1) ⊗ₖ single u₁ u₂ 1)))
              (((a₁, b₁), (a₁', b₁')), (c₁, c₁')) (((a₁, b₁), (a₁', b₁')), (c₁, c₁')) = 0 by
          simp_rw [map_sum, Matrix.sum_apply]
          rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun u₂ _ => ?_
        rw [map_smul, Matrix.smul_apply, smul_eq_mul, apply_tensor_kronecker, kroneckerMap_apply]
        by_cases hab : (a₁, b₁) = (a₁', b₁')
        · have hc : c₁ ≠ c₁' := fun h => hne (Prod.ext hab h)
          have hB0 : (B_ch.apply (single u₁ u₂ (1 : ℂ))) (c₁, c₁') (c₁, c₁') = 0 := by
            rw [QuantumChannel.apply_eq, Matrix.sum_apply]
            let L : (X → Bool) → Matrix ((X → Bool) × (X → Bool)) (X → Bool) ℂ :=
              fun c' => Matrix.of fun out v =>
                if out = (c', c') then ∏ x' : X, basisGate (f (x', y)) (c' x') (v x') else 0
            change ∑ i : Fin (Fintype.card (X → Bool)),
                (L ((Fintype.equivFin _).symm i) * single u₁ u₂ (1 : ℂ) *
                  (L ((Fintype.equivFin _).symm i))ᴴ) (c₁, c₁') (c₁, c₁') = 0
            rw [← (Fintype.equivFin (X → Bool)).sum_comp]
            simp only [Equiv.symm_apply_apply, L, Matrix.mul_apply, conjTranspose_apply, of_apply]
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun v₂ _ => ?_
            have hne' : (c₁, c₁') ≠ (c, c) := fun h => by
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hc rfl
            simp [hne']
          rw [hB0, mul_zero, mul_zero]
        · have hA0 : (A_ch.apply (single q₁ q₂ (1 : ℂ) ⊗ₖ single u₁ u₂ (1 : ℂ)))
              ((a₁, b₁), (a₁', b₁')) ((a₁, b₁), (a₁', b₁')) = 0 := by
            rw [QuantumChannel.apply_eq, Matrix.sum_apply]
            let K : (Bool × Bool × (X → Bool)) →
                Matrix ((Bool × Bool) × (Bool × Bool)) (Bool × (X → Bool)) ℂ :=
              fun ⟨a', b', u⟩ =>
                Matrix.of fun out inp =>
                  if u x = false ∧ out = ((a', b'), (a', b')) ∧
                      (∀ x', x' ≠ x → inp.2 x' = u x') ∧ inp.1 = xor a' (inp.2 x) then
                    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * fbb84Phase b' (inp.2 x)
                  else 0
            change ∑ i : Fin (Fintype.card (Bool × Bool × (X → Bool))),
                (K ((Fintype.equivFin _).symm i) * (single q₁ q₂ (1 : ℂ) ⊗ₖ single u₁ u₂ (1 : ℂ)) *
                  (K ((Fintype.equivFin _).symm i))ᴴ)
                  ((a₁, b₁), (a₁', b₁')) ((a₁, b₁), (a₁', b₁')) = 0
            rw [← (Fintype.equivFin (Bool × Bool × (X → Bool))).sum_comp]
            simp only [Equiv.symm_apply_apply, K, Matrix.mul_apply, conjTranspose_apply, of_apply,
              Fintype.sum_prod_type]
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
              Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun i₂ _ =>
              Finset.sum_eq_zero fun v₂ _ => ?_
            have hne' : ((a₁, b₁), (a₁', b₁')) ≠ ((a, b), (a, b)) := fun h => by
              rcases Prod.mk.inj h with ⟨h1, h2⟩; exact hab (h1.trans h2.symm)
            simp [hne']
          rw [hA0, zero_mul, mul_zero]
      · simp [Matrix.smul_apply, kroneckerMap_apply, hq]
    -- Collapse `m₁' = m₁` and `b_out = dec m₁`.
    have hsum_m' : ∀ (b_out r₂ : Bool) (m₁ : ((Bool × Bool) × (X → Bool))),
        ∑ m₁' : ((Bool × Bool) × (X → Bool)),
          (if dec m₁ = b_out ∧ dec m₁' = b_out then
            ∑ r₁ : Bool, bb84Proj (f (x, y)) b_out r₂ r₁ *
              ρM (r₁, (m₁, m₁')) (r₂, (m₁, m₁'))
          else 0) =
        if dec m₁ = b_out then
          ∑ r₁ : Bool, bb84Proj (f (x, y)) b_out r₂ r₁ *
            ρM (r₁, (m₁, m₁)) (r₂, (m₁, m₁))
        else 0 := fun b_out r₂ m₁ => by
      rw [Finset.sum_eq_single m₁]
      · simp
      · intro m₁' _ hm'
        split_ifs
        · exact Finset.sum_eq_zero fun r₁ _ => by
            rw [hoff_zero r₁ r₂ m₁ m₁' (Ne.symm hm'), mul_zero]
        · rfl
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hsum_m']
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Bool))
      (t := Finset.univ (α := ((Bool × Bool) × (X → Bool))))]
    have hsum_b : ∀ (r₂ : Bool) (m₁ : ((Bool × Bool) × (X → Bool))),
        ∑ b_out : Bool,
          (if dec m₁ = b_out then
            ∑ r₁ : Bool, bb84Proj (f (x, y)) b_out r₂ r₁ *
              ρM (r₁, (m₁, m₁)) (r₂, (m₁, m₁))
          else 0) =
        ∑ r₁ : Bool, bb84Proj (f (x, y)) (dec m₁) r₂ r₁ *
          ρM (r₁, (m₁, m₁)) (r₂, (m₁, m₁)) := fun r₂ m₁ => by
      rw [Finset.sum_eq_single (dec m₁)]
      · simp
      · intro b' _ hb'; simp [Ne.symm hb']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp_rw [hsum_b]
    have hper_m : ∀ m₁ : ((Bool × Bool) × (X → Bool)),
        ∑ r₂ : Bool, ∑ r₁ : Bool,
          bb84Proj (f (x, y)) (dec m₁) r₂ r₁ * ρM (r₁, (m₁, m₁)) (r₂, (m₁, m₁)) =
        (4 : ℂ)⁻¹ * (Fintype.card (X → Bool) : ℂ)⁻¹ := by
      rintro ⟨⟨a, b⟩, c⟩
      rw [Finset.sum_comm]
      have hterm : ∀ r₁ r₂ : Bool,
          bb84Proj (f (x, y)) (dec ((a, b), c)) r₂ r₁ *
            ρM (r₁, (((a, b), c), ((a, b), c))) (r₂, (((a, b), c), ((a, b), c))) =
          ((4 : ℂ)⁻¹ * (Fintype.card (X → Bool) : ℂ)⁻¹) *
            (bb84Proj (f (x, y)) (xor (c x) (if f (x, y) then b else a)) r₂ r₁ *
              (fbb84Phase b (xor a r₁) * basisGate (f (x, y)) (c x) (xor a r₁)) *
              star (fbb84Phase b (xor a r₂) * basisGate (f (x, y)) (c x) (xor a r₂))) := by
        intro r₁ r₂
        rw [hmid_diag]
        dsimp only [dec]
        ring
      simp_rw [hterm, ← Finset.mul_sum, bb84_single_wire_overlap, mul_one]
    rw [Finset.sum_congr rfl fun m₁ _ => hper_m m₁, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hcardM : (Fintype.card ((Bool × Bool) × (X → Bool)) : ℂ) =
        4 * (Fintype.card (X → Bool) : ℂ) := by
      simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hcard_ne : (Fintype.card (X → Bool) : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos (α := X → Bool)).ne'
    rw [hcardM]
    field_simp [hcard_ne]
  have hre : (∑ b_out : Bool,
      ((bb84Proj (f (x, y)) b_out ⊗ₖ (Λ.effect b_out ⊗ₖ Λ.effect b_out)) * ρM).trace).re = 1 := by
    rw [htr_eq, Complex.one_re]
  rw [Complex.re_sum] at hre
  exact hre.ge

/-- Every Boolean function `f : X × Y → Bool` on finite `X` admits a `0`-correct qubit `f`-BB84
protocol (ensuring `fBB84CostPerfect` is taken over a nonempty set). -/
theorem exists_fBB84Correct_zero {X Y : Type} [Finite X] (f : X × Y → Bool) :
    ∃ P : NLQCProtocol X Y Bool, IsFBB84Correct P f 0 := by
  classical
  let : Fintype X := Fintype.ofFinite X
  exact ⟨teleportFBB84Protocol f, isFBB84Correct_teleport f⟩

end FBB84Teleportation

end Papers.arxiv_2402_18647
