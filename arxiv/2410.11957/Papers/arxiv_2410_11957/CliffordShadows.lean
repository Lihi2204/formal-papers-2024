module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Wadhwa, Laura Lewis, Elham Kashefi,
   Mina Doosti, "Agnostic Process Tomography", arXiv:2410.11957,
   https://arxiv.org/abs/2410.11957, DOI: https://doi.org/10.1103/q2nb-zg9m. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2410_11957.CliffordGroup
public import Papers.arxiv_2410_11957.PauliShadows
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer 3-Design and Random Clifford Classical Shadows (Lemma 4, Part 1 & Combined Lemma 4)

This module completes the zero-axiom formalization of **Lemma 4** (`\label{lem:classical-shadows}`,
`main.tex:356-393`; Huang–Kueng–Preskill 2020 Theorem 1):
1. Proves via the Welch-bound frame potential that the uniform ensemble of `n`-qubit stabilizer
   states `StabState n` forms an exact projective 3-design (`stabState_three_design`) and
   2-design (`stabState_two_design_trace`).
2. Defines the random Clifford measurement primitive `cliffordShadowPMF` on `CliffordPermGroup n`,
   the inverse-channel snapshot `cliffordSnapshot`, and the single-shot observable estimator
   `cliffordShadowObs`, proving unbiasedness (`cliffordShadowObs_expect`) and the exact shadow-norm
   variance bound `Var[cliffordShadowObs O] ≤ 3 Tr(O²)` (`cliffordShadowObs_variance_le`).
3. Proves **Lemma 4, Part 1** (`lemma_4_clifford`, `lemma_4_clifford_max`, and the stabilizer-state
   observable specialization `lemma_4_clifford_stabilizer_observables`) and bundles Parts 1–3 into
   `lemma_4_classical_shadows`.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Perm3`, `permMat3`, `symProj3`: `S₃` permutation operators and the symmetric-subspace projector
  on `((Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool))`.
* `cliffordShadowPMF`: joint `PMF` of a random Clifford measurement on an `n`-qubit state `ρ`.
* `cliffordSnapshot`, `cliffordShadowObs`: Clifford classical shadow snapshot
  `(2^n + 1) U_gᴴ |b⟩⟨b| U_g - I` and single-shot estimator `Re Tr(O ρ̂)`.

## Main results

* `stabState_three_design`: exact projective 3-design identity for `n`-qubit stabilizer states.
* `stabState_three_design_trace`, `stabState_two_design_trace`: 3-copy and 2-copy trace formulas.
* `cliffordShadowObs_expect`, `cliffordShadowObs_variance_le`: unbiasedness and `≤ 3 Tr(O²)` bound.
* `lemma_4_clifford`, `lemma_4_clifford_max`, `lemma_4_clifford_stabilizer_observables`:
  Lemma 4, Part 1 (`\label{lem:classical-shadows}`, `main.tex:367-376`).
* `lemma_4_classical_shadows`: combined statement of Lemma 4, Parts 1–3.
-/

public section

namespace Papers.arxiv_2410_11957

open Matrix Finset Cslib.Quantum Cslib.Probability
open scoped Kronecker BigOperators ComplexOrder

/-! ### `S₃` permutation operators and the symmetric-subspace projector `symProj3` -/

/-- Explicit 6-element symmetric group `S₃` for the 3-copy tensor space. -/
inductive Perm3 : Type
  /-- Identity permutation `(1)(2)(3)`. -/
  | e
  /-- Transposition `(1 2)`. -/
  | s12
  /-- Transposition `(1 3)`. -/
  | s13
  /-- Transposition `(2 3)`. -/
  | s23
  /-- 3-cycle `(1 2 3)`. -/
  | c123
  /-- 3-cycle `(1 3 2)`. -/
  | c132
  deriving DecidableEq, Repr

instance instFintypePerm3 : Fintype Perm3 where
  elems := {.e, .s12, .s13, .s23, .c123, .c132}
  complete := fun p => by cases p <;> simp

@[simp] theorem card_perm3 : Fintype.card Perm3 = 6 := rfl

/-- Action of `Perm3` on a triple `ι × (ι × ι)`. -/
def Perm3.act {ι : Type*} : Perm3 → ι × (ι × ι) → ι × (ι × ι)
  | .e, ⟨a, b, c⟩ => ⟨a, b, c⟩
  | .s12, ⟨a, b, c⟩ => ⟨b, a, c⟩
  | .s13, ⟨a, b, c⟩ => ⟨c, b, a⟩
  | .s23, ⟨a, b, c⟩ => ⟨a, c, b⟩
  | .c123, ⟨a, b, c⟩ => ⟨b, c, a⟩
  | .c132, ⟨a, b, c⟩ => ⟨c, a, b⟩

/-- Group multiplication on `Perm3` satisfying `(p.mul q).act t = p.act (q.act t)`. -/
def Perm3.mul : Perm3 → Perm3 → Perm3
  | .e, q => q
  | p, .e => p
  | .s12, .s12 => .e
  | .s12, .s13 => .c123
  | .s12, .s23 => .c132
  | .s12, .c123 => .s13
  | .s12, .c132 => .s23
  | .s13, .s12 => .c132
  | .s13, .s13 => .e
  | .s13, .s23 => .c123
  | .s13, .c123 => .s23
  | .s13, .c132 => .s12
  | .s23, .s12 => .c123
  | .s23, .s13 => .c132
  | .s23, .s23 => .e
  | .s23, .c123 => .s12
  | .s23, .c132 => .s13
  | .c123, .s12 => .s23
  | .c123, .s13 => .s12
  | .c123, .s23 => .s13
  | .c123, .c123 => .c132
  | .c123, .c132 => .e
  | .c132, .s12 => .s13
  | .c132, .s13 => .s23
  | .c132, .s23 => .s12
  | .c132, .c123 => .e
  | .c132, .c132 => .c123

/-- Group inverse on `Perm3`. -/
def Perm3.inv : Perm3 → Perm3
  | .e => .e
  | .s12 => .s12
  | .s13 => .s13
  | .s23 => .s23
  | .c123 => .c132
  | .c132 => .c123

private theorem Perm3.act_mul {ι : Type*} (p q : Perm3) (t : ι × (ι × ι)) :
    (p.mul q).act t = p.act (q.act t) := by
  rcases t with ⟨a, b, c⟩
  cases p <;> cases q <;> rfl

private theorem Perm3.act_inv_left {ι : Type*} (p : Perm3) (t : ι × (ι × ι)) :
    p.inv.act (p.act t) = t := by
  rcases t with ⟨a, b, c⟩
  cases p <;> rfl

private theorem Perm3.act_inv_right {ι : Type*} (p : Perm3) (t : ι × (ι × ι)) :
    p.act (p.inv.act t) = t := by
  rcases t with ⟨a, b, c⟩
  cases p <;> rfl

private theorem Perm3.mul_left_bijective (p : Perm3) : Function.Bijective (Perm3.mul p) := by
  have hinv : ∀ q : Perm3, p.inv.mul (p.mul q) = q := by cases p <;> intro q <;> cases q <;> rfl
  have hinv' : ∀ q : Perm3, p.mul (p.inv.mul q) = q := by cases p <;> intro q <;> cases q <;> rfl
  exact ⟨fun q₁ q₂ h => by rw [← hinv q₁, ← hinv q₂, h], fun q => ⟨p.inv.mul q, hinv' q⟩⟩

private theorem Perm3.inv_involutive : Function.Involutive Perm3.inv := by
  intro p; cases p <;> rfl

/-- Permutation matrix of `p : Perm3` on the 3-copy space `ι × (ι × ι)`. -/
def permMat3 {ι : Type*} [DecidableEq ι] (p : Perm3) :
    Matrix (ι × (ι × ι)) (ι × (ι × ι)) ℂ :=
  fun t t' => if t = p.act t' then 1 else 0

/-- Orthogonal projector `P_sym = (1/6) ∑_{p ∈ S₃} permMat3 p` onto the symmetric subspace
`Sym³(ℂ^ι)`. -/
noncomputable def symProj3 {ι : Type*} [DecidableEq ι] :
    Matrix (ι × (ι × ι)) (ι × (ι × ι)) ℂ :=
  (1 / 6 : ℂ) • ∑ p : Perm3, permMat3 p

private theorem permMat3_conjTranspose {ι : Type*} [DecidableEq ι] (p : Perm3) :
    (permMat3 (ι := ι) p)ᴴ = permMat3 p.inv := by
  ext t t'
  simp only [conjTranspose_apply, permMat3]
  have hiff : t' = p.act t ↔ t = p.inv.act t' := by
    constructor <;> rintro rfl
    · exact (p.act_inv_left t).symm
    · exact (p.act_inv_right t').symm
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

private theorem permMat3_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : Perm3) :
    permMat3 (ι := ι) p * permMat3 q = permMat3 (p.mul q) := by
  ext t t'
  simp only [Matrix.mul_apply, permMat3]
  let r0 := q.act t'
  have hpt : ∀ r : ι × (ι × ι),
      (if t = p.act r then (1 : ℂ) else 0) * (if r = q.act t' then 1 else 0) =
        if r = r0 then (if t = (p.mul q).act t' then 1 else 0) else 0 := by
    intro r
    by_cases hr : r = r0
    · subst hr
      simp [r0, Perm3.act_mul]
    · simp [hr, r0]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem symProj3_isHermitian {ι : Type*} [DecidableEq ι] :
    (symProj3 (ι := ι)).IsHermitian := by
  rw [Matrix.IsHermitian, symProj3, conjTranspose_smul, conjTranspose_sum]
  have hhalf : star (1 / 6 : ℂ) = 1 / 6 := by norm_num
  rw [hhalf]
  congr 1
  simp_rw [permMat3_conjTranspose]
  exact Fintype.sum_equiv (Equiv.ofBijective Perm3.inv Perm3.inv_involutive.bijective) _ _
    (fun _ => rfl)

private theorem symProj3_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    symProj3 (ι := ι) * symProj3 = symProj3 := by
  rw [symProj3, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  have hinner : ∀ p : Perm3, permMat3 (ι := ι) p * ∑ q : Perm3, permMat3 q =
      ∑ r : Perm3, permMat3 r := by
    intro p
    rw [Finset.mul_sum]
    simp_rw [permMat3_mul]
    exact Fintype.sum_equiv (Equiv.ofBijective (Perm3.mul p) (Perm3.mul_left_bijective p)) _ _
      (fun _ => rfl)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_perm3]
  ext t t'
  simp only [Matrix.smul_apply, Matrix.sum_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private theorem trace_permMat3_mul_kron3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Perm3) (A B C : Matrix ι ι ℂ) :
    (permMat3 p * (A ⊗ₖ (B ⊗ₖ C))).trace =
      match p with
      | .e => A.trace * B.trace * C.trace
      | .s12 => (A * B).trace * C.trace
      | .s13 => (A * C).trace * B.trace
      | .s23 => A.trace * (B * C).trace
      | .c123 => (A * B * C).trace
      | .c132 => (A * C * B).trace := by
  have htr : (permMat3 p * (A ⊗ₖ (B ⊗ₖ C))).trace =
      ∑ t : ι × (ι × ι), (A ⊗ₖ (B ⊗ₖ C)) t (p.act t) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMat3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have hpt : ∀ t : ι × (ι × ι),
        (if t = p.act t' then (1 : ℂ) else 0) * (A ⊗ₖ (B ⊗ₖ C)) t' t =
          if t = p.act t' then (A ⊗ₖ (B ⊗ₖ C)) t' (p.act t') else 0 := by
      intro t; by_cases h : t = p.act t' <;> simp [h]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [htr]
  simp only [Fintype.sum_prod_type]
  cases p
  · simp only [Perm3.act, kroneckerMap_apply, Matrix.trace, Matrix.diag]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  · simp only [Perm3.act, kroneckerMap_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp_rw [← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
  · simp only [Perm3.act, kroneckerMap_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hswap : ∀ a : ι,
        ∑ b : ι, ∑ c : ι, A a c * (B b b * C c a) =
          ∑ c : ι, ∑ b : ι, (A a c * C c a) * B b b := fun a => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hswap, ← Finset.mul_sum, ← Finset.sum_mul]
  · simp only [Perm3.act, kroneckerMap_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  · simp only [Perm3.act, kroneckerMap_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  · simp only [Perm3.act, kroneckerMap_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring

private theorem trace_symProj3_mul_kron3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C : Matrix ι ι ℂ) :
    (symProj3 * (A ⊗ₖ (B ⊗ₖ C))).trace =
      (1 / 6 : ℂ) * (A.trace * B.trace * C.trace + (A * B).trace * C.trace +
        (A * C).trace * B.trace + A.trace * (B * C).trace +
        (A * B * C).trace + (A * C * B).trace) := by
  have hsum : ∀ f : Perm3 → ℂ, ∑ p : Perm3, f p =
      f .e + f .s12 + f .s13 + f .s23 + f .c123 + f .c132 := by
    intro f
    change Finset.sum ({.e, .s12, .s13, .s23, .c123, .c132} : Finset Perm3) f = _
    simp [add_assoc]
  rw [symProj3, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum,
    hsum]
  simp only [trace_permMat3_mul_kron3]

private theorem trace_symProj3 {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (symProj3 (ι := ι)).trace =
      ((Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1) * ((Fintype.card ι : ℂ) + 2)) / 6 := by
  have h1 : (1 : Matrix ι ι ℂ) ⊗ₖ ((1 : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix ι ι ℂ)) = 1 := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> by_cases h3 : c = c' <;>
      simp [h1, h2, h3]
  have h := trace_symProj3_mul_kron3 (1 : Matrix ι ι ℂ) 1 1
  simp only [h1, mul_one, Matrix.trace_one] at h
  rw [h]
  ring

private theorem permMat3_mul_pureState_kron3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Perm3) (ψ : EuclideanSpace ℂ ι) :
    permMat3 p * (pureState ψ ⊗ₖ (pureState ψ ⊗ₖ pureState ψ)) =
      pureState ψ ⊗ₖ (pureState ψ ⊗ₖ pureState ψ) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.mul_apply, permMat3]
  let r0 := p.inv.act (a, b, c)
  have hpt : ∀ r : ι × (ι × ι),
      (if (a, b, c) = p.act r then (1 : ℂ) else 0) *
        (pureState ψ ⊗ₖ (pureState ψ ⊗ₖ pureState ψ)) r (a', b', c') =
      if r = r0 then (pureState ψ ⊗ₖ (pureState ψ ⊗ₖ pureState ψ)) r0 (a', b', c') else 0 := by
    intro r
    have hiff : (a, b, c) = p.act r ↔ r = r0 := by
      constructor <;> intro h
      · change r = p.inv.act (a, b, c)
        rw [h, p.act_inv_left]
      · rw [h]
        exact (p.act_inv_right (a, b, c)).symm
    by_cases hr : r = r0
    · subst hr; simp [hiff.mpr rfl]
    · simp [hr, mt hiff.mp hr]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  dsimp only [r0]
  cases p <;> simp only [Perm3.inv, Perm3.act, kroneckerMap_apply, pureState_apply] <;> ring

private theorem symProj3_mul_pureState_kron3 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : EuclideanSpace ℂ ι) :
    symProj3 * (pureState ψ ⊗ₖ (pureState ψ ⊗ₖ pureState ψ)) =
      pureState ψ ⊗ₖ (pureState ψ ⊗ₖ pureState ψ) := by
  rw [symProj3, Matrix.smul_mul, Finset.sum_mul]
  simp_rw [permMat3_mul_pureState_kron3, Finset.sum_const, Finset.card_univ, card_perm3]
  ext t t'
  simp only [Matrix.smul_apply]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-! ### Welch-bound proof of the exact `n`-qubit stabilizer 3-design and 2-design -/

/-- **Exact stabilizer projective 3-design**:
the uniform 3rd moment operator over all canonical `n`-qubit stabilizer states equals
`6 / (2^n (2^n + 1)(2^n + 2)) • symProj3`. -/
theorem stabState_three_design (n : ℕ) :
    ((Fintype.card (StabState n) : ℂ)⁻¹) •
        ∑ s : StabState n, s.proj ⊗ₖ (s.proj ⊗ₖ s.proj) =
      (6 / ((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 1) * ((2 : ℂ) ^ n + 2))) •
        symProj3 (ι := Fin n → Bool) := by
  set d : ℂ := (2 : ℂ) ^ n
  set D : ℂ := d * (d + 1) * (d + 2) / 6
  set τ : Matrix ((Fin n → Bool) × ((Fin n → Bool) × (Fin n → Bool)))
      ((Fin n → Bool) × ((Fin n → Bool) × (Fin n → Bool))) ℂ :=
    ((Fintype.card (StabState n) : ℂ)⁻¹) •
      ∑ s : StabState n, s.proj ⊗ₖ (s.proj ⊗ₖ s.proj)
  have hD_eq : (6 / (d * (d + 1) * (d + 2))) = D⁻¹ := by
    simp only [D, inv_div]
  have hd_card : (Fintype.card (Fin n → Bool) : ℂ) = d := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  have hD_ne : D ≠ 0 := by
    have hd_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hD_real : D = ((((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) * ((2 : ℝ) ^ n + 2) / 6 : ℝ) : ℂ)) := by
      simp only [D, d]; push_cast; rfl
    rw [hD_real]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hS_pos : 0 < Fintype.card (StabState n) := by
    have : Nonempty (StabState n) := ⟨StabState.basisStab (fun _ => false)⟩
    exact Fintype.card_pos
  have hS_ne : (Fintype.card (StabState n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  have hkron_herm : ∀ s : StabState n, (s.proj ⊗ₖ (s.proj ⊗ₖ s.proj)).IsHermitian := by
    intro s
    have hH : s.proj.IsHermitian := s.isDensityMatrix_proj.posSemidef.isHermitian
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp only [conjTranspose_apply, kroneckerMap_apply, star_mul']
    have ha := congrFun (congrFun hH a) a'
    have hb := congrFun (congrFun hH b) b'
    have hc := congrFun (congrFun hH c) c'
    simp only [conjTranspose_apply] at ha hb hc
    rw [ha, hb, hc]
  have hτ_herm : τ.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [τ, conjTranspose_smul, conjTranspose_sum, star_inv₀, Complex.star_def,
      Complex.conj_natCast]
    congr 1
    refine Finset.sum_congr rfl fun s _ => (hkron_herm s).eq
  have hsym_τ : symProj3 * τ = τ := by
    simp only [τ, Matrix.mul_smul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [StabState.proj_eq_pureState]
    exact symProj3_mul_pureState_kron3 s.vec
  have hτ_sym : τ * symProj3 = τ := by
    calc
      τ * symProj3 = (symProj3ᴴ * τᴴ)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose]
      _ = (symProj3 * τ)ᴴ := by rw [symProj3_isHermitian.eq, hτ_herm.eq]
      _ = τᴴ := by rw [hsym_τ]
      _ = τ := hτ_herm.eq
  have hτ_tr : τ.trace = 1 := by
    simp only [τ, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have h1 : ∀ s : StabState n, (s.proj ⊗ₖ (s.proj ⊗ₖ s.proj)).trace = 1 := by
      intro s
      rw [Matrix.trace_kronecker, Matrix.trace_kronecker, s.isDensityMatrix_proj.trace_eq_one]
      ring
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hS_ne
  have hτ_sq_tr : (τᴴ * τ).trace = D⁻¹ := by
    have hmul_kron : ∀ s t : StabState n,
        ((s.proj ⊗ₖ (s.proj ⊗ₖ s.proj)) * (t.proj ⊗ₖ (t.proj ⊗ₖ t.proj))).trace =
          ((s.proj * t.proj).trace) ^ 3 := by
      intro s t
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
        Matrix.trace_kronecker]
      ring
    have hinner : ∀ s : StabState n,
        ∑ t : StabState n, ((s.proj * t.proj).trace) ^ 3 =
          ∑ t : StabState n, ((‖t.vec.ofLp (fun _ => false)‖ ^ 6 : ℝ) : ℂ) := by
      intro s
      set s0 : StabState n := StabState.basisStab (fun _ => false)
      obtain ⟨g, hg⟩ := cliffordPermGroup_transitive s
      have hs_eq : s.proj = cliffordMatrix g * s0.proj * (cliffordMatrix g)ᴴ := by
        rw [cliffordMatrix_conj_proj, hg]
      have hterm : ∀ t : StabState n,
          ((s.proj * t.proj).trace) ^ 3 = ((s0.proj * ((g⁻¹).1 t).proj).trace) ^ 3 := by
        intro t
        have htr : (s.proj * t.proj).trace = (s0.proj * ((g⁻¹).1 t).proj).trace :=
          calc
            (s.proj * t.proj).trace
                = ((cliffordMatrix g * s0.proj) * ((cliffordMatrix g)ᴴ * t.proj)).trace := by
              rw [hs_eq]; simp only [Matrix.mul_assoc]
            _ = (((cliffordMatrix g)ᴴ * t.proj) * (cliffordMatrix g * s0.proj)).trace :=
              Matrix.trace_mul_comm _ _
            _ = (((cliffordMatrix g)ᴴ * t.proj * cliffordMatrix g) * s0.proj).trace := by
              simp only [Matrix.mul_assoc]
            _ = (((g⁻¹).1 t).proj * s0.proj).trace := by
              rw [cliffordMatrix_conjTranspose_conj_proj]
            _ = (s0.proj * ((g⁻¹).1 t).proj).trace := Matrix.trace_mul_comm _ _
        rw [htr]
      simp_rw [hterm]
      trans ∑ t : StabState n, ((s0.proj * t.proj).trace) ^ 3
      · exact Fintype.sum_equiv (g⁻¹).1 _ _ (fun _ => rfl)
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show s0.proj = pureState (ket (fun _ : Fin n => false)) from
        StabState.basisStab_proj _]
      have hoverlap : (pureState (ket (fun _ : Fin n => false)) * t.proj).trace =
          ((‖t.vec.ofLp (fun _ => false)‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, ket_apply,
          StabState.proj_eq_pureState]
        have h1 : ∀ a : Fin n → Bool,
            (∑ b : Fin n → Bool,
              (if a = fun _ => false then (1 : ℂ) else 0) *
                star (if b = fun _ => false then (1 : ℂ) else 0) *
              (t.vec.ofLp b * star (t.vec.ofLp a))) =
            if a = fun _ => false then
              t.vec.ofLp (fun _ => false) * star (t.vec.ofLp (fun _ => false))
            else 0 := by
          intro a
          by_cases ha : a = fun _ => false
          · subst ha
            simp only [↓reduceIte, one_mul]
            have h2 : ∀ b : Fin n → Bool,
                star (if b = fun _ => false then (1 : ℂ) else 0) *
                  (t.vec.ofLp b * star (t.vec.ofLp (fun _ => false))) =
                if b = fun _ => false then
                  t.vec.ofLp (fun _ => false) * star (t.vec.ofLp (fun _ => false))
                else 0 := fun b => by by_cases hb : b = fun _ => false <;> simp [hb]
            simp_rw [h2]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          · simp [ha]
        simp_rw [h1]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [hoverlap, ← Complex.ofReal_pow, ← pow_mul]
    rw [hτ_herm.eq]
    have hττ : τ * τ = (((Fintype.card (StabState n) : ℂ)⁻¹) *
        ((Fintype.card (StabState n) : ℂ)⁻¹)) •
        ∑ s : StabState n, ∑ t : StabState n,
          (s.proj ⊗ₖ (s.proj ⊗ₖ s.proj)) * (t.proj ⊗ₖ (t.proj ⊗ₖ t.proj)) := by
      rw [show τ = ((Fintype.card (StabState n) : ℂ)⁻¹) •
        ∑ s : StabState n, s.proj ⊗ₖ (s.proj ⊗ₖ s.proj) from rfl]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    rw [hττ, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    simp_rw [Matrix.trace_sum, hmul_kron, hinner, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hwelch := congrArg Complex.ofReal (StabState.overlap_six_mul_symDim_eq n)
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_add,
      Complex.ofReal_ofNat, Complex.ofReal_one, Complex.ofReal_natCast] at hwelch
    have hdiv : (∑ s : StabState n, ((‖s.vec.ofLp (fun _ => false)‖ ^ 6 : ℝ) : ℂ)) =
        (Fintype.card (StabState n) : ℂ) * D⁻¹ := by
      have h2n : (((2 : ℝ) ^ n : ℝ) : ℂ) = d := by simp [d]
      rw [h2n] at hwelch
      have hD6 : d * (d + 1) * (d + 2) = 6 * D := by simp only [D]; ring
      rw [hD6] at hwelch
      have h6 : (6 : ℂ) ≠ 0 := by norm_num
      have hmul : (∑ s : StabState n, ((‖s.vec.ofLp (fun _ => false)‖ ^ 6 : ℝ) : ℂ)) * D =
          (Fintype.card (StabState n) : ℂ) := by
        apply mul_left_cancel₀ h6
        linear_combination hwelch
      rw [eq_mul_inv_iff_mul_eq₀ hD_ne]
      exact hmul
    rw [hdiv]
    field_simp [hS_ne, hD_ne]
  have hD_star : star (D⁻¹) = D⁻¹ := by
    have hD_real : D = ((((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) * ((2 : ℝ) ^ n + 2) / 6 : ℝ) : ℂ)) := by
      simp only [D, d]; push_cast; rfl
    rw [hD_real, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hdiff_zero : frobeniusNormSq (τ - D⁻¹ • symProj3) = 0 := by
    have hexp : ∀ A : Matrix ((Fin n → Bool) × ((Fin n → Bool) × (Fin n → Bool)))
        ((Fin n → Bool) × ((Fin n → Bool) × (Fin n → Bool))) ℂ,
        A.IsHermitian → A * symProj3 = A → symProj3 * A = A →
        ((A - D⁻¹ • symProj3)ᴴ * (A - D⁻¹ • symProj3)).trace =
          (Aᴴ * A).trace - D⁻¹ * A.trace - D⁻¹ * A.trace +
            D⁻¹ * D⁻¹ * (symProj3 (ι := Fin n → Bool)).trace := by
      intro A hAh hAs hsA
      rw [conjTranspose_sub, conjTranspose_smul, hAh.eq, symProj3_isHermitian.eq, hD_star]
      simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hAs, hsA,
        symProj3_mul_self, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [frobeniusNormSq_eq_trace_re, hexp τ hτ_herm hτ_sym hsym_τ, hτ_sq_tr, hτ_tr,
      trace_symProj3, hd_card]
    have htr_D : d * (d + 1) * (d + 2) / 6 = D := rfl
    rw [htr_D, mul_one, mul_assoc, inv_mul_cancel₀ hD_ne, mul_one]
    simp
  have hsub0 : τ - D⁻¹ • symProj3 = 0 := (frobeniusNormSq_eq_zero_iff _).mp hdiff_zero
  rw [hD_eq]
  exact sub_eq_zero.mp hsub0

/-- **Exact stabilizer 3-design trace formula**: for any three `n`-qubit operators `A, B, C`,
the uniform expectation of `Tr(A |ψ_s⟩⟨ψ_s|) Tr(B |ψ_s⟩⟨ψ_s|) Tr(C |ψ_s⟩⟨ψ_s|)` over
`s : StabState n` equals `(d (d + 1)(d + 2))⁻¹ ∑_{π ∈ S₃} Tr(π (A ⊗ B ⊗ C))`. -/
theorem stabState_three_design_trace {n : ℕ}
    (A B C : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ((Fintype.card (StabState n) : ℂ)⁻¹) *
        ∑ s : StabState n, (A * s.proj).trace * (B * s.proj).trace * (C * s.proj).trace =
      ((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 1) * ((2 : ℂ) ^ n + 2))⁻¹ *
        (A.trace * B.trace * C.trace + (A * B).trace * C.trace +
          (A * C).trace * B.trace + A.trace * (B * C).trace +
          (A * B * C).trace + (A * C * B).trace) := by
  have h3 := congrArg (fun M => (M * (A ⊗ₖ (B ⊗ₖ C))).trace) (stabState_three_design n)
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.sum_mul, Matrix.trace_sum,
    trace_symProj3_mul_kron3] at h3
  have hterm : ∀ s : StabState n,
      ((s.proj ⊗ₖ (s.proj ⊗ₖ s.proj)) * (A ⊗ₖ (B ⊗ₖ C))).trace =
        (A * s.proj).trace * (B * s.proj).trace * (C * s.proj).trace := by
    intro s
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      Matrix.trace_kronecker, Matrix.trace_mul_comm s.proj A, Matrix.trace_mul_comm s.proj B,
      Matrix.trace_mul_comm s.proj C]
    ring
  simp_rw [hterm] at h3
  rw [h3]
  ring

/-- **Exact stabilizer 2-design trace formula**: specializing `C = 1` in
`stabState_three_design_trace` yields
`|StabState n|⁻¹ ∑_s Tr(A |ψ_s⟩⟨ψ_s|) Tr(B |ψ_s⟩⟨ψ_s|) = (d (d + 1))⁻¹ (Tr(A) Tr(B) + Tr(AB))`. -/
theorem stabState_two_design_trace {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ((Fintype.card (StabState n) : ℂ)⁻¹) *
        ∑ s : StabState n, (A * s.proj).trace * (B * s.proj).trace =
      ((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 1))⁻¹ * (A.trace * B.trace + (A * B).trace) := by
  have h3 := stabState_three_design_trace A B 1
  have h1 : ∀ s : StabState n, s.proj.trace = 1 := fun s => s.isDensityMatrix_proj.trace_eq_one
  have htr1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace = (2 : ℂ) ^ n := by
    rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  simp only [one_mul, h1, htr1, mul_one] at h3
  rw [h3]
  have hd2 : (2 : ℂ) ^ n + 2 ≠ 0 := by
    have hr : (2 : ℂ) ^ n + 2 = (((2 : ℝ) ^ n + 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hr]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hd : (2 : ℂ) ^ n ≠ 0 := by positivity
  have hd1 : (2 : ℂ) ^ n + 1 ≠ 0 := by
    have hr : (2 : ℂ) ^ n + 1 = (((2 : ℝ) ^ n + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hr]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [hd, hd1, hd2]
  ring

/-! ### Random Clifford classical shadows: unbiasedness and `3 Tr(O²)` variance bound -/

/-- Joint `PMF` of a single random Clifford measurement on an `n`-qubit state `ρ`:
choose `g : CliffordPermGroup n` uniformly, apply `U_g`, and measure in the computational basis
`{|b⟩}` with Born probability `Tr(ρ U_gᴴ |b⟩⟨b| U_g) = Tr(ρ (g⁻¹ |b⟩).proj)`. -/
noncomputable def cliffordShadowPMF {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ) :
    PMF (CliffordPermGroup n × (Fin n → Bool)) :=
  PMF.ofFintype
    (fun p => ENNReal.ofReal ((Fintype.card (CliffordPermGroup n) : ℝ)⁻¹ *
      (ρ * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re))
    (by
      have hnn : ∀ p : CliffordPermGroup n × (Fin n → Bool),
          0 ≤ (Fintype.card (CliffordPermGroup n) : ℝ)⁻¹ *
            (ρ * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re := by
        intro ⟨g, b⟩
        have htr := (Complex.nonneg_iff.mp
          (hρ.posSemidef.trace_mul_nonneg
            (((g⁻¹).1 (StabState.basisStab b)).isDensityMatrix_proj.posSemidef))).1
        exact mul_nonneg (by positivity) htr
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => hnn p)]
      have hsum : ∑ p : CliffordPermGroup n × (Fin n → Bool),
          (Fintype.card (CliffordPermGroup n) : ℝ)⁻¹ *
            (ρ * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re = 1 := by
        rw [Fintype.sum_prod_type]
        have hg : ∀ g : CliffordPermGroup n,
            ∑ b : Fin n → Bool,
              (Fintype.card (CliffordPermGroup n) : ℝ)⁻¹ *
                (ρ * ((g⁻¹).1 (StabState.basisStab b)).proj).trace.re =
              (Fintype.card (CliffordPermGroup n) : ℝ)⁻¹ := by
          intro g
          rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum]
          have hcomp : ∑ b : Fin n → Bool, ((g⁻¹).1 (StabState.basisStab b)).proj = 1 := by
            have hstep : ∀ b : Fin n → Bool, ((g⁻¹).1 (StabState.basisStab b)).proj =
                (cliffordMatrix g)ᴴ * pureState (ket b) * cliffordMatrix g := fun b => by
              rw [← cliffordMatrix_conjTranspose_conj_proj, StabState.basisStab_proj]
            simp_rw [hstep, ← Finset.sum_mul, ← Finset.mul_sum]
            have hket : ∑ b : Fin n → Bool, pureState (ket b) = 1 := by
              ext u v
              simp only [Matrix.sum_apply, pureState_apply, ket_apply, Matrix.one_apply]
              have hpt : ∀ b : Fin n → Bool,
                  (if u = b then (1 : ℂ) else 0) * star (if v = b then (1 : ℂ) else 0) =
                    if b = u then (if u = v then 1 else 0) else 0 := by
                intro b
                by_cases hb : b = u
                · subst hb
                  by_cases huv : b = v
                  · subst huv; simp
                  · simp [huv, Ne.symm huv]
                · simp [hb, Ne.symm hb]
              simp_rw [hpt]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hUU : (cliffordMatrix g)ᴴ * cliffordMatrix g = 1 := by
              simpa only [star_eq_conjTranspose] using
                Matrix.mem_unitaryGroup_iff'.mp (cliffordMatrix_mem_unitaryGroup g)
            rw [hket, mul_one, hUU]
          rw [hcomp, mul_one, hρ.trace_eq_one, Complex.one_re, mul_one]
        simp_rw [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (0 : ℝ) < Fintype.card (CliffordPermGroup n) := by
          have : Nonempty (CliffordPermGroup n) := ⟨1⟩
          exact Nat.cast_pos.mpr Fintype.card_pos
        exact mul_inv_cancel₀ hpos.ne'
      rw [hsum, ENNReal.ofReal_one])

theorem cliffordShadowPMF_toReal {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (g : CliffordPermGroup n) (b : Fin n → Bool) :
    (cliffordShadowPMF hρ (g, b)).toReal =
      (Fintype.card (CliffordPermGroup n) : ℝ)⁻¹ *
        (ρ * ((g⁻¹).1 (StabState.basisStab b)).proj).trace.re := by
  have htr : 0 ≤ (ρ * ((g⁻¹).1 (StabState.basisStab b)).proj).trace.re :=
    (Complex.nonneg_iff.mp
      (hρ.posSemidef.trace_mul_nonneg
        (((g⁻¹).1 (StabState.basisStab b)).isDensityMatrix_proj.posSemidef))).1
  simp only [cliffordShadowPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (mul_nonneg (by positivity) htr)

/-- Random-Clifford classical shadow snapshot
`ρ̂(g, b) = (2^n + 1) U_gᴴ |b⟩⟨b| U_g - I = (2^n + 1) (g⁻¹ |b⟩).proj - I`. -/
noncomputable def cliffordSnapshot {n : ℕ} (g : CliffordPermGroup n) (b : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 : ℂ) ^ n + 1) • ((g⁻¹).1 (StabState.basisStab b)).proj - 1

/-- Single-shot random-Clifford classical shadow estimator `Re Tr(O ρ̂(g, b))`. -/
noncomputable def cliffordShadowObs {n : ℕ} (O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (p : CliffordPermGroup n × (Fin n → Bool)) : ℝ :=
  (O * cliffordSnapshot p.1 p.2).trace.re

/-- Orbit-stabilizer reduction of any expectation under `cliffordShadowPMF hρ` to a uniform
expectation over `StabState n`. -/
private theorem cliffordShadowPMF_expect_eq_stabState {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (F : StabState n → ℝ) :
    ∑ p : CliffordPermGroup n × (Fin n → Bool),
      (cliffordShadowPMF hρ p).toReal * F ((p.1⁻¹).1 (StabState.basisStab p.2)) =
      (2 : ℝ) ^ n * ((Fintype.card (StabState n) : ℝ)⁻¹ *
        ∑ s : StabState n, (ρ * s.proj).trace.re * F s) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hb : ∀ b : Fin n → Bool,
      ∑ g : CliffordPermGroup n,
        (cliffordShadowPMF hρ (g, b)).toReal * F ((g⁻¹).1 (StabState.basisStab b)) =
      (Fintype.card (StabState n) : ℝ)⁻¹ *
        ∑ s : StabState n, (ρ * s.proj).trace.re * F s := by
    intro b
    have hreal_inv : ∀ m : ℕ, (((m : ℂ)⁻¹).re) = (m : ℝ)⁻¹ ∧ (((m : ℂ)⁻¹).im) = 0 := by
      intro m
      have hcast : ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
    have hL : ∑ g : CliffordPermGroup n,
        (cliffordShadowPMF hρ (g, b)).toReal * F ((g⁻¹).1 (StabState.basisStab b)) =
        (((Fintype.card (CliffordPermGroup n) : ℂ)⁻¹) *
          ∑ g : CliffordPermGroup n,
            (((ρ * ((g⁻¹).1 (StabState.basisStab b)).proj).trace.re *
              F ((g⁻¹).1 (StabState.basisStab b)) : ℝ) : ℂ)).re := by
      rw [Complex.mul_re, (hreal_inv _).1, (hreal_inv _).2, zero_mul, sub_zero, Complex.re_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [cliffordShadowPMF_toReal, Complex.ofReal_re]
      ring
    have hR : (Fintype.card (StabState n) : ℝ)⁻¹ *
        ∑ s : StabState n, (ρ * s.proj).trace.re * F s =
        (((Fintype.card (StabState n) : ℂ)⁻¹) *
          ∑ s : StabState n, (((ρ * s.proj).trace.re * F s : ℝ) : ℂ)).re := by
      rw [Complex.mul_re, (hreal_inv _).1, (hreal_inv _).2, zero_mul, sub_zero, Complex.re_sum]
      congr 1
    rw [hL, hR]
    exact congrArg Complex.re (clifford_avg_eq_stabState_avg (StabState.basisStab b)
      (fun s => (((ρ * s.proj).trace.re * F s : ℝ) : ℂ)))
  simp_rw [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

/-- Real trace of the product of two Hermitian matrices: `Im Tr(A B) = 0`. -/
private theorem trace_mul_im_eq_zero_of_isHermitian {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hconj : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Unbiasedness of random Clifford classical shadows for any Hermitian observable `O`:
`𝔼[Re Tr(O ρ̂)] = Re Tr(O ρ)`. -/
theorem cliffordShadowObs_expect {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : O.IsHermitian) :
    ∑ p : CliffordPermGroup n × (Fin n → Bool),
      (cliffordShadowPMF hρ p).toReal * cliffordShadowObs O p = (O * ρ).trace.re := by
  let F : StabState n → ℝ := fun s =>
    ((2 : ℝ) ^ n + 1) * (O * s.proj).trace.re - O.trace.re
  have hobs : ∀ p : CliffordPermGroup n × (Fin n → Bool),
      cliffordShadowObs O p = F ((p.1⁻¹).1 (StabState.basisStab p.2)) := by
    intro ⟨g, b⟩
    simp only [cliffordShadowObs, cliffordSnapshot, F, mul_sub, Matrix.mul_smul, mul_one,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re]
    have hre : (((2 : ℂ) ^ n + 1)).re = (2 : ℝ) ^ n + 1 := by
      have hc : ((2 : ℂ) ^ n + 1) = (((2 : ℝ) ^ n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_re]
    have him : (((2 : ℂ) ^ n + 1)).im = 0 := by
      have hc : ((2 : ℂ) ^ n + 1) = (((2 : ℝ) ^ n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.ofReal_im]
    rw [hre, him, zero_mul, sub_zero]
  simp_rw [hobs]
  rw [cliffordShadowPMF_expect_eq_stabState hρ F]
  have hsplit : ∑ s : StabState n, (ρ * s.proj).trace.re * F s =
      ((2 : ℝ) ^ n + 1) * (∑ s : StabState n, (ρ * s.proj).trace.re * (O * s.proj).trace.re) -
        O.trace.re * (∑ s : StabState n, (ρ * s.proj).trace.re) := by
    simp only [F, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [hsplit]
  have h2_O := congrArg Complex.re (stabState_two_design_trace ρ O)
  have h2_1 := congrArg Complex.re (stabState_two_design_trace ρ 1)
  have hreal_prod : ∀ s : StabState n,
      ((ρ * s.proj).trace * (O * s.proj).trace).re =
        (ρ * s.proj).trace.re * (O * s.proj).trace.re := by
    intro s
    rw [Complex.mul_re,
      trace_mul_im_eq_zero_of_isHermitian hρ.posSemidef.isHermitian
        s.isDensityMatrix_proj.posSemidef.isHermitian,
      trace_mul_im_eq_zero_of_isHermitian hO
        s.isDensityMatrix_proj.posSemidef.isHermitian,
      mul_zero, sub_zero]
  have hreal_one : ∀ s : StabState n,
      ((ρ * s.proj).trace * ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * s.proj).trace).re =
        (ρ * s.proj).trace.re := by
    intro s
    rw [one_mul, s.isDensityMatrix_proj.trace_eq_one, mul_one]
  have htr_ρO : (Fintype.card (StabState n) : ℝ)⁻¹ *
      ∑ s : StabState n, (ρ * s.proj).trace.re * (O * s.proj).trace.re =
      ((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))⁻¹ * (O.trace.re + (O * ρ).trace.re) := by
    have hL : (Fintype.card (StabState n) : ℝ)⁻¹ *
        ∑ s : StabState n, (ρ * s.proj).trace.re * (O * s.proj).trace.re =
        (((Fintype.card (StabState n) : ℂ)⁻¹) *
          ∑ s : StabState n, (ρ * s.proj).trace * (O * s.proj).trace).re := by
      have hc : ((Fintype.card (StabState n) : ℂ)⁻¹) =
          (((Fintype.card (StabState n) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl fun s _ => (hreal_prod s).symm
    rw [hL, h2_O]
    have hc : (((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 1))⁻¹) =
        ((((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hρ.trace_eq_one, one_mul, Complex.add_re, Matrix.trace_mul_comm ρ O]
  have htr_ρ1 : (Fintype.card (StabState n) : ℝ)⁻¹ *
      ∑ s : StabState n, (ρ * s.proj).trace.re = ((2 : ℝ) ^ n)⁻¹ := by
    have hL : (Fintype.card (StabState n) : ℝ)⁻¹ *
        ∑ s : StabState n, (ρ * s.proj).trace.re =
        (((Fintype.card (StabState n) : ℂ)⁻¹) *
          ∑ s : StabState n, (ρ * s.proj).trace *
            ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) * s.proj).trace).re := by
      have hc : ((Fintype.card (StabState n) : ℂ)⁻¹) =
          (((Fintype.card (StabState n) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl fun s _ => (hreal_one s).symm
    rw [hL, h2_1]
    have hc : (((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 1))⁻¹) =
        ((((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    have htr1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace = (2 : ℂ) ^ n := by
      rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rfl
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hρ.trace_eq_one, one_mul, mul_one, htr1, hρ.trace_eq_one]
    have hre1 : ((2 : ℂ) ^ n + 1).re = (2 : ℝ) ^ n + 1 := by
      have h : (2 : ℂ) ^ n + 1 = (((2 : ℝ) ^ n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [h, Complex.ofReal_re]
    rw [hre1]
    have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hd1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
    field_simp [hd, hd1]
  have hd : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hd1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
  calc
    (2 : ℝ) ^ n * ((Fintype.card (StabState n) : ℝ)⁻¹ *
        (((2 : ℝ) ^ n + 1) * ∑ s : StabState n, (ρ * s.proj).trace.re * (O * s.proj).trace.re -
          O.trace.re * ∑ s : StabState n, (ρ * s.proj).trace.re))
        = (2 : ℝ) ^ n * (((2 : ℝ) ^ n + 1) *
            ((Fintype.card (StabState n) : ℝ)⁻¹ *
              ∑ s : StabState n, (ρ * s.proj).trace.re * (O * s.proj).trace.re) -
          O.trace.re * ((Fintype.card (StabState n) : ℝ)⁻¹ *
            ∑ s : StabState n, (ρ * s.proj).trace.re)) := by ring
    _ = (2 : ℝ) ^ n * (((2 : ℝ) ^ n + 1) *
          (((2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1))⁻¹ * (O.trace.re + (O * ρ).trace.re)) -
        O.trace.re * ((2 : ℝ) ^ n)⁻¹) := by rw [htr_ρO, htr_ρ1]
    _ = (O * ρ).trace.re := by field_simp [hd, hd1]; ring

/-- For every density matrix `ρ`, `1 - ρ` is positive semidefinite. -/
private theorem posSemidef_one_sub_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : (1 - ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one.sub hρ.posSemidef.isHermitian, fun w => ?_⟩
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  by_cases hw : w = 0
  · subst hw; simp
  · set v : EuclideanSpace ℂ ι := WithLp.toLp 2 w
    have hv_pos : 0 < ‖v‖ :=
      norm_pos_iff.mpr fun h0 => hw (funext fun i => congrFun (congrArg WithLp.ofLp h0) i)
    set u : EuclideanSpace ℂ ι := (((‖v‖⁻¹ : ℝ) : ℂ)) • v
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hv_pos.ne']
    have hdiff_psd : (1 - pureState u).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_one.sub (posSemidef_pureState u).isHermitian, fun z => ?_⟩
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
      have h1 : star z ⬝ᵥ z = ((‖WithLp.toLp 2 z‖ ^ 2 : ℝ) : ℂ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
          Complex.ofReal_pow]
        exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
      have h2 : star z ⬝ᵥ (pureState u *ᵥ z) = ((‖inner ℂ u (WithLp.toLp 2 z)‖ ^ 2 : ℝ) : ℂ) := by
        have hin : inner ℂ u (WithLp.toLp 2 z) = ∑ i, star (u.ofLp i) * z i := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hmul : star z ⬝ᵥ (pureState u *ᵥ z) =
            star (inner ℂ u (WithLp.toLp 2 z)) * inner ℂ u (WithLp.toLp 2 z) := by
          rw [hin, star_sum, Finset.sum_mul]
          simp only [dotProduct, mulVec, pureState_apply, Pi.star_apply, star_mul', star_star]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hmul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, h2, ← Complex.ofReal_sub, Complex.nonneg_iff]
      refine ⟨?_, (Complex.ofReal_im _).symm⟩
      rw [Complex.ofReal_re]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) u (WithLp.toLp 2 z)
      rw [hu1, one_mul] at hcs
      nlinarith [norm_nonneg (inner ℂ u (WithLp.toLp 2 z)), norm_nonneg (WithLp.toLp 2 z)]
    have htr_nn : 0 ≤ (ρ * (1 - pureState u)).trace.re :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.trace_mul_nonneg hdiff_psd)).1
    rw [mul_sub, mul_one, Matrix.trace_sub, hρ.trace_eq_one, Complex.sub_re,
      Complex.one_re] at htr_nn
    have htr_eq : (ρ * pureState u).trace = star u.ofLp ⬝ᵥ (ρ *ᵥ u.ofLp) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState_apply, dotProduct, mulVec,
        Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hquad_u : star u.ofLp ⬝ᵥ (ρ *ᵥ u.ofLp) =
        (((‖v‖⁻¹ ^ 2 : ℝ) : ℂ)) * (star w ⬝ᵥ (ρ *ᵥ w)) := by
      simp only [u, v, dotProduct, mulVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hnorm_w : star w ⬝ᵥ w = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [v, dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
        Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
    have hpsd_w := Complex.nonneg_iff.mp (hρ.posSemidef.dotProduct_mulVec_nonneg w)
    rw [htr_eq, hquad_u, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at htr_nn
    rw [hnorm_w, Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · simp only [Complex.sub_re, Complex.ofReal_re]
      have hmul : (‖v‖ ^ 2) * (‖v‖⁻¹ ^ 2 * (star w ⬝ᵥ (ρ *ᵥ w)).re) ≤ (‖v‖ ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have hcancel : ‖v‖ ^ 2 * ‖v‖⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hv_pos.ne', one_pow]
      nlinarith
    · simp only [Complex.sub_im, Complex.ofReal_im, ← hpsd_w.2, sub_zero]

/-- **Variance bound for random Clifford classical shadows**:
for any density matrix `ρ` and any Hermitian observable `O`,
`Var[cliffordShadowObs O] ≤ 3 · Re Tr(O²)`. -/
theorem cliffordShadowObs_variance_le {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    {O : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hO : O.IsHermitian) :
    ∑ p : CliffordPermGroup n × (Fin n → Bool),
      (cliffordShadowPMF hρ p).toReal *
        (cliffordShadowObs O p -
          ∑ q : CliffordPermGroup n × (Fin n → Bool),
            (cliffordShadowPMF hρ q).toReal * cliffordShadowObs O q) ^ 2 ≤
      3 * (O * O).trace.re := by
  set d : ℝ := (2 : ℝ) ^ n
  have hd_pos : 0 < d := by positivity
  set c : ℝ := O.trace.re / d
  set O0 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := O - (c : ℂ) • 1
  have hO_tr_im : O.trace.im = 0 := by
    have h := trace_mul_im_eq_zero_of_isHermitian hO Matrix.isHermitian_one
    simpa only [mul_one] using h
  have hO0_herm : O0.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, hO.eq, conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hO0_tr : O0.trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
    have hcast : ((2 ^ n : ℕ) : ℂ) = (d : ℂ) := by simp [d]
    rw [hcast]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, zero_mul, sub_zero]
      rw [div_mul_cancel₀ _ hd_pos.ne', sub_self]
    · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, hO_tr_im, zero_mul, mul_zero, add_zero, sub_zero]
  have hshift : ∀ p : CliffordPermGroup n × (Fin n → Bool),
      cliffordShadowObs O p - (O * ρ).trace.re =
        (d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re -
          (O0 * ρ).trace.re := by
    intro ⟨g, b⟩
    set s := (g⁻¹).1 (StabState.basisStab b)
    have hO_eq : O = O0 + (c : ℂ) • 1 := by simp [O0]
    have hs_tr : s.proj.trace = 1 := s.isDensityMatrix_proj.trace_eq_one
    have htr1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace = (d : ℂ) := by
      rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      simp [d]
    have h1 : (O * cliffordSnapshot g b).trace =
        ((d + 1 : ℝ) : ℂ) * (O0 * s.proj).trace + (c : ℂ) := by
      have hsnap : cliffordSnapshot g b = ((2 : ℂ) ^ n + 1) • s.proj - 1 := rfl
      conv_lhs => rw [hO_eq, hsnap]
      simp only [add_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hO0_tr, hs_tr, htr1]
      simp only [d]
      push_cast
      ring
    have h2 : (O * ρ).trace = (O0 * ρ).trace + (c : ℂ) := by
      conv_lhs => rw [hO_eq]
      rw [add_mul, Matrix.smul_mul, one_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
        hρ.trace_eq_one, mul_one]
    rw [cliffordShadowObs, h1, h2, Complex.add_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [cliffordShadowObs_expect hρ hO]
  simp_rw [hshift]
  have hmean_O0 : ∑ p : CliffordPermGroup n × (Fin n → Bool),
      (cliffordShadowPMF hρ p).toReal *
        ((d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re) =
      (O0 * ρ).trace.re := by
    have hE := cliffordShadowObs_expect hρ hO0_herm
    have heq : ∀ p : CliffordPermGroup n × (Fin n → Bool),
        cliffordShadowObs O0 p =
          (d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re := by
      intro ⟨g, b⟩
      simp only [cliffordShadowObs, cliffordSnapshot, mul_sub, Matrix.mul_smul, mul_one,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hO0_tr, sub_zero]
      have hd_cast : ((2 : ℂ) ^ n + 1) = (((d + 1 : ℝ) : ℂ)) := by simp [d]
      rw [hd_cast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [← heq]
    exact hE
  have hvar_le_second :
      ∑ p : CliffordPermGroup n × (Fin n → Bool),
        (cliffordShadowPMF hρ p).toReal *
          ((d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re -
            (O0 * ρ).trace.re) ^ 2 ≤
      ∑ p : CliffordPermGroup n × (Fin n → Bool),
        (cliffordShadowPMF hρ p).toReal *
          ((d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re) ^ 2 := by
    set μ0 := (O0 * ρ).trace.re
    have hexp :
        ∑ p : CliffordPermGroup n × (Fin n → Bool),
          (cliffordShadowPMF hρ p).toReal *
            ((d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re - μ0) ^ 2 =
        (∑ p : CliffordPermGroup n × (Fin n → Bool),
          (cliffordShadowPMF hρ p).toReal *
            ((d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re) ^ 2) -
          μ0 ^ 2 := by
      have h1 : ∀ p : CliffordPermGroup n × (Fin n → Bool),
          (cliffordShadowPMF hρ p).toReal *
            ((d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re - μ0) ^ 2 =
          (cliffordShadowPMF hρ p).toReal *
            ((d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re) ^ 2 -
          2 * μ0 * ((cliffordShadowPMF hρ p).toReal *
            ((d + 1) * (O0 * ((p.1⁻¹).1 (StabState.basisStab p.2)).proj).trace.re)) +
          μ0 ^ 2 * (cliffordShadowPMF hρ p).toReal := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hmean_O0, Cslib.Probability.PMF.sum_toReal]
      ring
    rw [hexp]
    linarith [sq_nonneg μ0]
  refine hvar_le_second.trans ?_
  rw [cliffordShadowPMF_expect_eq_stabState hρ (fun s => ((d + 1) * (O0 * s.proj).trace.re) ^ 2)]
  have hsecond : d * ((Fintype.card (StabState n) : ℝ)⁻¹ *
      ∑ s : StabState n, (ρ * s.proj).trace.re * ((d + 1) * (O0 * s.proj).trace.re) ^ 2) =
      ((d + 1) / (d + 2)) * ((O0 * O0).trace.re + 2 * (ρ * (O0 * O0)).trace.re) := by
    have h3 := congrArg Complex.re (stabState_three_design_trace ρ O0 O0)
    have hreal3 : ∀ s : StabState n,
        ((ρ * s.proj).trace * (O0 * s.proj).trace * (O0 * s.proj).trace).re =
          (ρ * s.proj).trace.re * (O0 * s.proj).trace.re ^ 2 := by
      intro s
      have himρ := trace_mul_im_eq_zero_of_isHermitian hρ.posSemidef.isHermitian
        s.isDensityMatrix_proj.posSemidef.isHermitian
      have himO := trace_mul_im_eq_zero_of_isHermitian hO0_herm
        s.isDensityMatrix_proj.posSemidef.isHermitian
      simp only [Complex.mul_re, Complex.mul_im, himρ, himO, mul_zero, zero_mul, sub_zero,
        add_zero, sq]
      ring
    have hL : (Fintype.card (StabState n) : ℝ)⁻¹ *
        ∑ s : StabState n, (ρ * s.proj).trace.re * (O0 * s.proj).trace.re ^ 2 =
        (((Fintype.card (StabState n) : ℂ)⁻¹) *
          ∑ s : StabState n,
            (ρ * s.proj).trace * (O0 * s.proj).trace * (O0 * s.proj).trace).re := by
      have hc : ((Fintype.card (StabState n) : ℂ)⁻¹) =
          (((Fintype.card (StabState n) : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
      congr 1
      exact Finset.sum_congr rfl fun s _ => (hreal3 s).symm
    have hsum_pull : ∑ s : StabState n,
        (ρ * s.proj).trace.re * ((d + 1) * (O0 * s.proj).trace.re) ^ 2 =
        (d + 1) ^ 2 * ∑ s : StabState n, (ρ * s.proj).trace.re * (O0 * s.proj).trace.re ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hsum_pull, show d * ((Fintype.card (StabState n) : ℝ)⁻¹ *
        ((d + 1) ^ 2 * ∑ s : StabState n, (ρ * s.proj).trace.re * (O0 * s.proj).trace.re ^ 2)) =
        d * (d + 1) ^ 2 * ((Fintype.card (StabState n) : ℝ)⁻¹ *
          ∑ s : StabState n, (ρ * s.proj).trace.re * (O0 * s.proj).trace.re ^ 2) by ring]
    rw [hL, h3]
    have hc : (((2 : ℂ) ^ n * ((2 : ℂ) ^ n + 1) * ((2 : ℂ) ^ n + 2))⁻¹) =
        (((d * (d + 1) * (d + 2))⁻¹ : ℝ) : ℂ) := by simp [d]
    rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hρ.trace_eq_one, hO0_tr]
    simp only [mul_zero, add_zero, zero_add, one_mul, Matrix.mul_assoc, Complex.add_re]
    have hd1 : d + 1 ≠ 0 := by positivity
    have hd2 : d + 2 ≠ 0 := by positivity
    field_simp [hd_pos.ne', hd1, hd2]
    ring
  rw [hsecond]
  have hO0_sq_psd : (O0 * O0).PosSemidef := by
    simpa only [hO0_herm.eq] using Matrix.posSemidef_conjTranspose_mul_self O0
  have hO0_sq_nn : 0 ≤ (O0 * O0).trace.re := by
    have h := hO0_sq_psd.trace_mul_nonneg Matrix.PosSemidef.one
    rw [mul_one] at h
    exact (Complex.nonneg_iff.mp h).1
  have hρO0_le : (ρ * (O0 * O0)).trace.re ≤ (O0 * O0).trace.re := by
    have h := (posSemidef_one_sub_of_isDensityMatrix hρ).trace_mul_nonneg hO0_sq_psd
    rw [sub_mul, one_mul, Matrix.trace_sub] at h
    have hre := (Complex.nonneg_iff.mp h).1
    rw [Complex.sub_re] at hre
    linarith
  have hratio_le : (d + 1) / (d + 2) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < d + 2)]
    linarith
  have hO0_le_O : (O0 * O0).trace.re ≤ (O * O).trace.re := by
    have hexp : (O0 * O0).trace.re = (O * O).trace.re - O.trace.re ^ 2 / d := by
      have htr1 : (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ).trace = (d : ℂ) := by
        rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        simp [d]
      have hmul : O0 * O0 = O * O - ((2 * c : ℝ) : ℂ) • O + ((c ^ 2 : ℝ) : ℂ) • 1 := by
        simp only [O0, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one,
          one_mul]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul, htr1]
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
      have hc_eq : c = O.trace.re / d := rfl
      rw [hc_eq]
      field_simp [hd_pos.ne']
      ring
    rw [hexp]
    have hsq : 0 ≤ O.trace.re ^ 2 / d := by positivity
    linarith
  calc
    (d + 1) / (d + 2) * ((O0 * O0).trace.re + 2 * (ρ * (O0 * O0)).trace.re)
        ≤ (d + 1) / (d + 2) * (3 * (O0 * O0).trace.re) := by
      gcongr; linarith
    _ ≤ 1 * (3 * (O0 * O0).trace.re) := by gcongr
    _ = 3 * (O0 * O0).trace.re := one_mul _
    _ ≤ 3 * (O * O).trace.re := by linarith

/-! ### Lemma 4, Part 1 and Combined Lemma 4 -/

/-- **Lemma 4, Part 1** (`\label{lem:classical-shadows}`, `main.tex:367-376`):
for any `n`-qubit quantum state `ρ` and `M` Hermitian observables `O_1, …, O_M` with
`Tr(O_i²) ≤ Tmax`, random Clifford classical shadows with `N = K * B` copies of `ρ`, where
`B ≥ 12 · Tmax / ε²` (`B ≥ 1`) and `K ≥ 8 log(M / δ)` (hence
`N = O((log(M / δ) / ε²) max_i Tr(O_i²))`), produce Median-of-Means estimates `ô_i` satisfying
`|ô_i - Re Tr(O_i ρ)| ≤ ε` simultaneously for all `i ∈ Fin M` with probability at least `1 - δ`. -/
theorem lemma_4_clifford {n M : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hOherm : ∀ i : Fin M, (O i).IsHermitian)
    {Tmax ε δ : ℝ} (hTmax : ∀ i : Fin M, ((O i * O i).trace).re ≤ Tmax)
    (hε : 0 < ε) (hδ : 0 < δ) {K B : ℕ} (hB_pos : 1 ≤ B)
    (hB : 12 * Tmax / ε ^ 2 ≤ (B : ℝ))
    (hK : 8 * Real.log ((M : ℝ) / δ) ≤ (K : ℝ)) :
    1 - δ ≤ ((pmfBatchedSamples (cliffordShadowPMF hρ) K B).toOuterMeasure
      {ω | ∀ i : Fin M,
        |pmfMedianOfMeans (cliffordShadowObs (O i)) ω - (O i * ρ).trace.re| ≤ ε}).toReal := by
  have hB' : 4 * (3 * Tmax) / ε ^ 2 ≤ (B : ℝ) := by
    have : 4 * (3 * Tmax) / ε ^ 2 = 12 * Tmax / ε ^ 2 := by ring
    linarith
  have h := pmf_medianOfMeans_simultaneous (cliffordShadowPMF hρ)
    (fun i => cliffordShadowObs (O i)) (Vmax := 3 * Tmax)
    (fun i => (cliffordShadowObs_variance_le hρ (hOherm i)).trans (by linarith [hTmax i]))
    hε hδ hB_pos hB' hK
  have hmean : ∀ i : Fin M,
      ∑ p : CliffordPermGroup n × (Fin n → Bool),
        (cliffordShadowPMF hρ p).toReal * cliffordShadowObs (O i) p = (O i * ρ).trace.re :=
    fun i => cliffordShadowObs_expect hρ (hOherm i)
  simpa only [hmean] using h

/-- Explicit `max_{i ∈ [M]} Tr(O_i²)` formulation of **Lemma 4, Part 1** for `M ≥ 1`
(`main.tex:369`). -/
theorem lemma_4_clifford_max {n M : ℕ} (hM : (Finset.univ : Finset (Fin M)).Nonempty)
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hOherm : ∀ i : Fin M, (O i).IsHermitian)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {K B : ℕ} (hB_pos : 1 ≤ B)
    (hB : 12 * (Finset.univ.sup' hM fun i => ((O i * O i).trace).re) / ε ^ 2 ≤ (B : ℝ))
    (hK : 8 * Real.log ((M : ℝ) / δ) ≤ (K : ℝ)) :
    1 - δ ≤ ((pmfBatchedSamples (cliffordShadowPMF hρ) K B).toOuterMeasure
      {ω | ∀ i : Fin M,
        |pmfMedianOfMeans (cliffordShadowObs (O i)) ω - (O i * ρ).trace.re| ≤ ε}).toReal :=
  lemma_4_clifford hρ O hOherm
    (fun i => Finset.le_sup' (fun j => ((O j * O j).trace).re) (Finset.mem_univ i))
    hε hδ hB_pos hB hK

/-- Specialization of **Lemma 4, Part 1** (`main.tex:373-376`) to stabilizer-state observables
`O_i = |φ_i⟩⟨φ_i|` (`φ_i : StabState n`): since `Tr((O_i)²) = 1`, `B ≥ 12 / ε²` and
`K ≥ 8 log(M / δ)` (`N = O(log(M / δ) / ε²)` copies) suffice. -/
theorem lemma_4_clifford_stabilizer_observables {n M : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (s : Fin M → StabState n)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {K B : ℕ} (hB_pos : 1 ≤ B)
    (hB : 12 / ε ^ 2 ≤ (B : ℝ))
    (hK : 8 * Real.log ((M : ℝ) / δ) ≤ (K : ℝ)) :
    1 - δ ≤ ((pmfBatchedSamples (cliffordShadowPMF hρ) K B).toOuterMeasure
      {ω | ∀ i : Fin M,
        |pmfMedianOfMeans (cliffordShadowObs (s i).proj) ω -
          ((s i).proj * ρ).trace.re| ≤ ε}).toReal := by
  have htr1 : ∀ i : Fin M, (((s i).proj * (s i).proj).trace).re ≤ 1 := by
    intro i
    have hidem : (s i).proj * (s i).proj = (s i).proj := by
      ext u v
      simp only [Matrix.mul_apply, StabState.proj_eq_pureState, pureState_apply]
      have hnorm : ∑ w : Fin n → Bool, star ((s i).vec.ofLp w) * (s i).vec.ofLp w = 1 := by
        have hsq : ‖(s i).vec‖ ^ 2 = 1 := by rw [(s i).norm_vec, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at hsq
        have hc := congrArg Complex.ofReal hsq
        simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] at hc
        rw [← hc]
        exact Finset.sum_congr rfl fun w _ => Complex.conj_mul' _
      calc
        ∑ w : Fin n → Bool,
            (s i).vec.ofLp u * star ((s i).vec.ofLp w) *
              ((s i).vec.ofLp w * star ((s i).vec.ofLp v))
            = (s i).vec.ofLp u * star ((s i).vec.ofLp v) *
                ∑ w : Fin n → Bool, star ((s i).vec.ofLp w) * (s i).vec.ofLp w := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
        _ = (s i).vec.ofLp u * star ((s i).vec.ofLp v) := by rw [hnorm, mul_one]
    rw [hidem, (s i).isDensityMatrix_proj.trace_eq_one, Complex.one_re]
  exact lemma_4_clifford hρ (fun i => (s i).proj)
    (fun i => (s i).isDensityMatrix_proj.posSemidef.isHermitian)
    (Tmax := 1) htr1 hε hδ hB_pos (by simpa using hB) hK

/-- **Lemma 4 (Classical Shadows; Theorem 1 in Huang–Kueng–Preskill 2020)**
(`\label{lem:classical-shadows}`, `main.tex:356-393`):
bundled statement combining all three measurement regimes on an `n`-qubit quantum state `ρ`
and `M` Hermitian observables `‖O_i‖_∞ ≤ 1`:
1. Random Clifford measurements (`N = K * B` with `B ≥ 12 max_i Tr(O_i²) / ε²`, `K ≥ 8 log(M/δ)`).
2. Random Pauli measurements for `k`-local observables (`B ≥ 4 · 4^k / ε²`, `K ≥ 8 log(M/δ)`).
3. Random Pauli measurements for `k`-local Pauli strings (`B ≥ 4 · 3^k / ε²`, `K ≥ 8 log(M/δ)`). -/
theorem lemma_4_classical_shadows {n k M : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hOherm : ∀ i : Fin M, (O i).IsHermitian)
    (hOnorm : ∀ i : Fin M, OpNormLE (O i) 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∀ {Tmax : ℝ} {K B : ℕ},
      (∀ i : Fin M, ((O i * O i).trace).re ≤ Tmax) → 1 ≤ B →
      12 * Tmax / ε ^ 2 ≤ (B : ℝ) → 8 * Real.log ((M : ℝ) / δ) ≤ (K : ℝ) →
      1 - δ ≤ ((pmfBatchedSamples (cliffordShadowPMF hρ) K B).toOuterMeasure
        {ω | ∀ i : Fin M,
          |pmfMedianOfMeans (cliffordShadowObs (O i)) ω - (O i * ρ).trace.re| ≤ ε}).toReal) ∧
    (∀ {K B : ℕ},
      (∀ i : Fin M, IsKLocal k (O i)) → 1 ≤ B →
      4 * (4 : ℝ) ^ k / ε ^ 2 ≤ (B : ℝ) → 8 * Real.log ((M : ℝ) / δ) ≤ (K : ℝ) →
      1 - δ ≤ ((pmfBatchedSamples (pauliShadowPMF hρ) K B).toOuterMeasure
        {ω | ∀ i : Fin M,
          |pmfMedianOfMeans (pauliShadowObs (O i)) ω - (O i * ρ).trace.re| ≤ ε}).toReal) ∧
    (∀ (P : Fin M → PauliString n) {K B : ℕ},
      (∀ i : Fin M, pauliWeight (P i) ≤ k) → 1 ≤ B →
      4 * (3 : ℝ) ^ k / ε ^ 2 ≤ (B : ℝ) → 8 * Real.log ((M : ℝ) / δ) ≤ (K : ℝ) →
      1 - δ ≤ ((pmfBatchedSamples (pauliShadowPMF hρ) K B).toOuterMeasure
        {ω | ∀ i : Fin M,
          |pmfMedianOfMeans (pauliShadowObs (pauliStringMatrix (P i))) ω -
            (pauliStringMatrix (P i) * ρ).trace.re| ≤ ε}).toReal) :=
  ⟨fun hT hBp hB hK => lemma_4_clifford hρ O hOherm hT hε hδ hBp hB hK,
   fun hloc hBp hB hK => lemma_4_pauli_k_local hρ O hOherm hOnorm hloc hε hδ hBp hB hK,
   fun P {_ _} hP hBp hB hK => lemma_4_pauli_k_local_pauli hρ P hP hε hδ hBp hB hK⟩

/-- Non-vacuity witness for Lemma 4, Part 1 on a 2-qubit state `|00⟩⟨00|` with `M = 2` distinct
stabilizer-state observables (`|00⟩⟨00|` and `|11⟩⟨11|`), `ε = 1/2`, `δ = 1/4`, `B = 48`,
`K = 64`. -/
theorem lemma_4_clifford_nonvacuity_witness :
    let ρ := pureState (ket (fun _ : Fin 2 => false))
    let hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ket _)
    let s : Fin 2 → StabState 2 := fun i =>
      StabState.basisStab (fun _ => decide (i.1 = 1))
    (3 / 4 : ℝ) ≤ ((pmfBatchedSamples (cliffordShadowPMF hρ) 64 48).toOuterMeasure
      {ω | ∀ i : Fin 2,
        |pmfMedianOfMeans (cliffordShadowObs (s i).proj) ω -
          ((s i).proj * ρ).trace.re| ≤ (1 / 2 : ℝ)}).toReal := by
  intro ρ hρ s
  have hlog : Real.log ((2 : ℝ) / (1 / 4 : ℝ)) ≤ 7 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ) / (1 / 4 : ℝ) by norm_num)
    linarith
  have hB : 12 / (1 / 2 : ℝ) ^ 2 ≤ (48 : ℕ) := by norm_num
  have hK : 8 * Real.log ((2 : ℕ) / (1 / 4 : ℝ)) ≤ (64 : ℕ) := by
    push_cast
    linarith
  have h := lemma_4_clifford_stabilizer_observables hρ s (ε := 1 / 2) (δ := 1 / 4)
    (by norm_num) (by norm_num) (by decide) hB hK
  simpa only [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] using h

end Papers.arxiv_2410_11957
