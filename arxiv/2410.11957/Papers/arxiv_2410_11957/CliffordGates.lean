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
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2410_11957.StabilizerStates
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary `n`-Qubit Clifford Generators (`S`, `CNOT`, `H`) on Stabilizer States

This module constructs the elementary `n`-qubit Clifford generators (`cliffS`, `cliffCNOT`,
`cliffH`), verifies that each is unitary and conjugates every canonical `n`-qubit stabilizer
projector `StabState.proj` into another canonical stabilizer projector via closed-form updates
(`applyS`, `applyCNOT`, `applyH`), and packages them as permutations `permS`, `permCNOT`, `permH`
of `StabState n` together with the subspace-rank reduction lemmas needed for Clifford transitivity.

## Main definitions

* `coordLin`, `stdBasisZ2`, `flipAt`: coordinate functional, binary standard basis vector, bit-flip.
* `cliffS`, `cliffCNOT`, `cliffH`: unitary matrices of single-qubit `S`, two-qubit `CNOT`, and
  single-qubit Hadamard `H` on `n` qubits.
* `applyS`, `applyCNOT`, `applyH` and `permS`, `permCNOT`, `permH`: induced actions and
  permutations on `StabState n`.

## Main results

* `cliffS_conj_proj`, `cliffCNOT_conj_proj`, `cliffH_conj_proj`: exact stabilizer-projector
  conjugation laws.
* `applyS_two_mul_phase_stdBasis`, `applyH_finrank_case2`: phase normalization and rank-drop lemmas
  driving the inductive transitivity proof in `CliffordGroup`.
-/

public section

namespace Papers.arxiv_2410_11957

open Matrix Finset Cslib.Quantum
open scoped BigOperators

/-! ### Helper linear functionals and unit-vector projector conjugation -/

/-- Coordinate projection `w ↦ w.1 j` on a binary subspace `W ≤ (Fin n → ZMod 2)`. -/
def coordLin {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) (j : Fin n) :
    W →ₗ[ZMod 2] ZMod 2 where
  toFun w := w.1 j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordLin_apply {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (j : Fin n) (w : W) : coordLin W j w = w.1 j := by rfl

/-- Standard basis vector `e_j : Fin n → ZMod 2` with `1` at `j` and `0` elsewhere. -/
def stdBasisZ2 {n : ℕ} (j : Fin n) : Fin n → ZMod 2 := Pi.single j 1

@[simp] theorem stdBasisZ2_self {n : ℕ} (j : Fin n) : stdBasisZ2 j j = 1 := by
  simp [stdBasisZ2]

@[simp] theorem stdBasisZ2_of_ne {n : ℕ} {j m : Fin n} (hm : m ≠ j) : stdBasisZ2 j m = 0 := by
  simp [stdBasisZ2, Pi.single_eq_of_ne hm]

/-- Bit-flip of a Boolean string at coordinate `j`. -/
def flipAt {n : ℕ} (j : Fin n) (b : Fin n → Bool) : Fin n → Bool :=
  Function.update b j (!(b j))

@[simp] theorem flipAt_self {n : ℕ} (j : Fin n) (b : Fin n → Bool) :
    flipAt j b j = !(b j) := by
  simp [flipAt]

theorem flipAt_of_ne {n : ℕ} {j m : Fin n} (hm : m ≠ j) (b : Fin n → Bool) :
    flipAt j b m = b m := by
  simp [flipAt, Function.update_of_ne hm]

@[simp] theorem flipAt_flipAt {n : ℕ} (j : Fin n) (b : Fin n → Bool) :
    flipAt j (flipAt j b) = b := by
  funext m
  by_cases hm : m = j
  · subst hm; simp [flipAt]
  · simp [flipAt_of_ne hm]

theorem flipAt_ne {n : ℕ} (j : Fin n) (b : Fin n → Bool) : flipAt j b ≠ b := by
  intro h
  have hj := congrFun h j
  rw [flipAt_self] at hj
  cases h0 : b j <;> simp [h0] at hj

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

theorem boolVecEquivZ2_flipAt {n : ℕ} (j : Fin n) (b : Fin n → Bool) :
    boolVecEquivZ2 n (flipAt j b) = boolVecEquivZ2 n b + stdBasisZ2 j := by
  funext m
  by_cases hm : m = j
  · subst hm
    simp only [boolVecEquivZ2_apply, flipAt_self, Pi.add_apply, stdBasisZ2_self]
    cases b m <;> simp [zmod2_add_self]
  · simp [boolVecEquivZ2_apply, flipAt_of_ne hm, stdBasisZ2_of_ne hm]

/-- Conjugating `pureState ψ` by `U` equals `pureState (U *ᵥ ψ)`. -/
private theorem conj_pureState_eq {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    U * pureState ψ * Uᴴ = pureState (WithLp.toLp 2 (U *ᵥ ψ.ofLp)) := by
  ext u v
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, mulVec, dotProduct,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Global unit phase cancels in `pureState`: if `U *ᵥ ψ = ω • φ` with `ω * star ω = 1`, then
`U * pureState ψ * Uᴴ = pureState φ`. -/
theorem conj_pureState_of_phase {ι : Type*} [Fintype ι]
    (U : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) (ω : ℂ) (hω : ω * star ω = 1)
    (h : ∀ u : ι, (U *ᵥ ψ.ofLp) u = ω * φ.ofLp u) :
    U * pureState ψ * Uᴴ = pureState φ := by
  rw [conj_pureState_eq]
  ext u v
  simp only [pureState_apply, h, star_mul']
  calc
    ω * φ.ofLp u * (star ω * star (φ.ofLp v)) = (ω * star ω) * (φ.ofLp u * star (φ.ofLp v)) := by
      ring
    _ = φ.ofLp u * star (φ.ofLp v) := by rw [hω, one_mul]

private theorem stabVec_apply_pos {n : ℕ} (s : StabState n) (b : Fin n → Bool)
    (h : boolVecEquivZ2 n b - s.coset.out ∈ s.subspace) :
    s.vec.ofLp b =
      (((Real.sqrt (Nat.card s.subspace))⁻¹ : ℝ) : ℂ) *
        iPow (s.phase.toFun ⟨boolVecEquivZ2 n b - s.coset.out, h⟩) := by
  rw [StabState.vec_apply]
  simp only [h, ↓reduceDIte]

private theorem stabVec_apply_neg {n : ℕ} (s : StabState n) (b : Fin n → Bool)
    (h : boolVecEquivZ2 n b - s.coset.out ∉ s.subspace) :
    s.vec.ofLp b = 0 := by
  rw [StabState.vec_apply]
  simp only [h, ↓reduceDIte]

/-! ### Phase gate `S_j` -/

/-- Single-qubit phase gate `S_j = diag(1, i)` acting on qubit `j` of an `n`-qubit system. -/
noncomputable def cliffS {n : ℕ} (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v => if u = v then (if u j then Complex.I else 1) else 0

theorem cliffS_mulVec {n : ℕ} (j : Fin n) (f : (Fin n → Bool) → ℂ) (w : Fin n → Bool) :
    (cliffS j *ᵥ f) w = (if w j then Complex.I else 1) * f w := by
  simp only [mulVec, dotProduct, cliffS]
  have hpt : ∀ r : Fin n → Bool,
      (if w = r then (if w j then Complex.I else 1) else 0) * f r =
        if r = w then (if w j then Complex.I else 1) * f w else 0 := fun r => by
    by_cases hrw : r = w
    · subst hrw; simp
    · simp [hrw, Ne.symm hrw]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem cliffS_mem_unitaryGroup {n : ℕ} (j : Fin n) :
    cliffS j ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext u v
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, cliffS,
    Matrix.one_apply]
  have hpt : ∀ w : Fin n → Bool,
      star (if w = u then (if w j then Complex.I else 1) else 0) *
        (if w = v then (if w j then Complex.I else 1) else 0) =
      if w = u then (if u = v then (if u j then (-Complex.I) * Complex.I else 1) else 0)
      else 0 := by
    intro w
    by_cases hwu : w = u
    · subst hwu
      by_cases huv : w = v
      · subst huv
        cases w j <;> simp [Complex.conj_I]
      · simp [huv]
    · simp [hwu]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases huv : u = v
  · subst huv
    cases u j <;> simp [Complex.I_mul_I]
  · simp [huv]

theorem cliffS_pow_four {n : ℕ} (j : Fin n) : cliffS j ^ 4 = 1 := by
  have hdiag : cliffS j =
      Matrix.diagonal (fun u : Fin n → Bool => if u j then Complex.I else 1) := by
    ext u v
    simp [cliffS, Matrix.diagonal_apply]
  rw [hdiag, Matrix.diagonal_pow]
  ext u v
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.pow_apply]
  by_cases huv : u = v
  · subst huv
    cases h : u j
    · simp
    · simp only [↓reduceIte]
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Complex.I_sq]
      norm_num
  · simp [huv]

/-- Action of `S_j` on a canonical stabilizer state `s`. -/
noncomputable def applyS {n : ℕ} (j : Fin n) (s : StabState n) : StabState n :=
  ⟨s.subspace, s.coset,
    s.phase + QuadPhase.ofLinear (coordLin s.subspace j) +
      QuadPhase.ofLinearDouble ((s.coset.out j) • coordLin s.subspace j)⟩

theorem cliffS_conj_proj {n : ℕ} (j : Fin n) (s : StabState n) :
    cliffS j * s.proj * (cliffS j)ᴴ = (applyS j s).proj := by
  rw [StabState.proj_eq_pureState, StabState.proj_eq_pureState]
  refine conj_pureState_of_phase (cliffS j) s.vec (applyS j s).vec
    (iPow (z2Lift (s.coset.out j))) (iPow_mul_star_self _) fun u => ?_
  rw [cliffS_mulVec]
  set x := boolVecEquivZ2 n u
  by_cases hx : x - s.coset.out ∈ s.subspace
  · rw [stabVec_apply_pos s u hx, stabVec_apply_pos (applyS j s) u hx]
    simp only [applyS, QuadPhase.add_toFun, QuadPhase.ofLinear_toFun,
      QuadPhase.ofLinearDouble_toFun, coordLin_apply, LinearMap.smul_apply, smul_eq_mul]
    have hxj : (if u j then Complex.I else 1) = iPow (z2Lift (x j)) := by
      simp only [x, boolVecEquivZ2_apply]
      cases u j <;> simp
    rw [hxj]
    have hadd : x j = s.coset.out j + (x - s.coset.out) j := by
      simp [Pi.sub_apply]
    have hexp : z2Lift (x j) + s.phase.toFun ⟨x - s.coset.out, hx⟩ =
        z2Lift (s.coset.out j) +
          (s.phase.toFun ⟨x - s.coset.out, hx⟩ + z2Lift ((x - s.coset.out) j) +
            z2Double (s.coset.out j * (x - s.coset.out) j)) := by
      rw [hadd, z2Lift_add]
      ring
    calc
      iPow (z2Lift (x j)) *
          ((((Real.sqrt (Nat.card s.subspace))⁻¹ : ℝ) : ℂ) *
            iPow (s.phase.toFun ⟨x - s.coset.out, hx⟩))
          = (((Real.sqrt (Nat.card s.subspace))⁻¹ : ℝ) : ℂ) *
              iPow (z2Lift (x j) + s.phase.toFun ⟨x - s.coset.out, hx⟩) := by
        rw [iPow_add]; ring
      _ = (((Real.sqrt (Nat.card s.subspace))⁻¹ : ℝ) : ℂ) *
            iPow (z2Lift (s.coset.out j) +
              (s.phase.toFun ⟨x - s.coset.out, hx⟩ + z2Lift ((x - s.coset.out) j) +
                z2Double (s.coset.out j * (x - s.coset.out) j))) := by
        rw [hexp]
      _ = iPow (z2Lift (s.coset.out j)) *
            ((((Real.sqrt (Nat.card s.subspace))⁻¹ : ℝ) : ℂ) *
              iPow (s.phase.toFun ⟨x - s.coset.out, hx⟩ + z2Lift ((x - s.coset.out) j) +
                z2Double (s.coset.out j * (x - s.coset.out) j))) := by
        rw [iPow_add]; ring
  · rw [stabVec_apply_neg s u hx, stabVec_apply_neg (applyS j s) u hx, mul_zero, mul_zero]

/-- Permutation of `StabState n` induced by `S_j`. -/
noncomputable def permS {n : ℕ} (j : Fin n) : Equiv.Perm (StabState n) where
  toFun := applyS j
  invFun s := applyS j (applyS j (applyS j s))
  left_inv s := StabState.proj_injective <| by
    have h4 : (applyS j (applyS j (applyS j (applyS j s)))).proj =
        cliffS j ^ 4 * s.proj * (cliffS j ^ 4)ᴴ := by
      simp only [← cliffS_conj_proj, pow_succ, pow_zero, one_mul, conjTranspose_mul,
        Matrix.mul_assoc]
    rw [h4, cliffS_pow_four, conjTranspose_one, one_mul, mul_one]
  right_inv s := StabState.proj_injective <| by
    have h4 : (applyS j (applyS j (applyS j (applyS j s)))).proj =
        cliffS j ^ 4 * s.proj * (cliffS j ^ 4)ᴴ := by
      simp only [← cliffS_conj_proj, pow_succ, pow_zero, one_mul, conjTranspose_mul,
        Matrix.mul_assoc]
    rw [h4, cliffS_pow_four, conjTranspose_one, one_mul, mul_one]

@[simp] theorem permS_apply {n : ℕ} (j : Fin n) (s : StabState n) :
    permS j s = applyS j s := by rfl

/-- Applying `S_j` when `e_j ∈ W` and `2 · φ(e_j) ≠ 0` preserves `W` (and its `finrank`) and turns
`2 · φ'(e_j)` into `0`. -/
theorem applyS_two_mul_phase_stdBasis {n : ℕ} (j : Fin n) (s : StabState n)
    (he : stdBasisZ2 j ∈ s.subspace) (h2 : 2 * s.phase.toFun ⟨stdBasisZ2 j, he⟩ ≠ 0) :
    Module.finrank (ZMod 2) (applyS j s).subspace = Module.finrank (ZMod 2) s.subspace ∧
    ∃ he' : stdBasisZ2 j ∈ (applyS j s).subspace,
      2 * (applyS j s).phase.toFun ⟨stdBasisZ2 j, he'⟩ = 0 := by
  refine ⟨rfl, he, ?_⟩
  simp only [applyS, QuadPhase.add_toFun, QuadPhase.ofLinear_toFun, QuadPhase.ofLinearDouble_toFun,
    coordLin_apply, LinearMap.smul_apply, smul_eq_mul, stdBasisZ2_self, z2Lift_one, mul_one]
  rcases zmod4_cases (s.phase.toFun ⟨stdBasisZ2 j, he⟩) with hval | hval | hval | hval
  · exfalso; rw [hval] at h2; exact h2 (by decide)
  · rcases zmod2_cases (s.coset.out j) with hv | hv <;> rw [hval, hv] <;>
      simp only [z2Double_zero, z2Double_one, add_zero] <;> decide
  · exfalso; rw [hval] at h2; exact h2 (by decide)
  · rcases zmod2_cases (s.coset.out j) with hv | hv <;> rw [hval, hv] <;>
      simp only [z2Double_zero, z2Double_one, add_zero] <;> decide

/-! ### Controlled-NOT gate `CNOT_{j, k}` -/

/-- Invertible linear involution `x ↦ x[k := x_k + x_j]` on `Fin n → ZMod 2` (`j ≠ k`). -/
def cnotLin {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) where
  toFun x m := if m = k then x k + x j else x m
  invFun x m := if m = k then x k + x j else x m
  map_add' x y := funext fun m => by
    by_cases hm : m = k
    · subst hm; simp only [↓reduceIte, Pi.add_apply]; ring
    · simp [hm]
  map_smul' c x := funext fun m => by
    by_cases hm : m = k
    · subst hm; simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp [hm]
  left_inv x := funext fun m => by
    by_cases hm : m = k
    · subst hm
      simp only [↓reduceIte, hjk]
      linear_combination zmod2_add_self (x j)
    · simp [hm]
  right_inv x := funext fun m => by
    by_cases hm : m = k
    · subst hm
      simp only [↓reduceIte, hjk]
      linear_combination zmod2_add_self (x j)
    · simp [hm]

@[simp] theorem cnotLin_apply {n : ℕ} (j k : Fin n) (hjk : j ≠ k)
    (x : Fin n → ZMod 2) (m : Fin n) :
    cnotLin j k hjk x m = if m = k then x k + x j else x m := by rfl

@[simp] theorem cnotLin_symm_eq {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    (cnotLin j k hjk).symm = cnotLin j k hjk := by rfl

@[simp] theorem cnotLin_cnotLin {n : ℕ} (j k : Fin n) (hjk : j ≠ k) (x : Fin n → ZMod 2) :
    cnotLin j k hjk (cnotLin j k hjk x) = x :=
  (cnotLin j k hjk).left_inv x

/-- Two-qubit `CNOT_{j, k}` matrix (`j ≠ k`) on `n` qubits. -/
noncomputable def cliffCNOT {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v => if boolVecEquivZ2 n u = cnotLin j k hjk (boolVecEquivZ2 n v) then 1 else 0

theorem cliffCNOT_isHermitian {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    (cliffCNOT j k hjk).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, cliffCNOT]
  have hiff : boolVecEquivZ2 n v = cnotLin j k hjk (boolVecEquivZ2 n u) ↔
      boolVecEquivZ2 n u = cnotLin j k hjk (boolVecEquivZ2 n v) := by
    constructor <;> intro h
    · rw [h, cnotLin_cnotLin]
    · rw [h, cnotLin_cnotLin]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

theorem cliffCNOT_mul_self {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    cliffCNOT j k hjk * cliffCNOT j k hjk = 1 := by
  ext u v
  simp only [Matrix.mul_apply, cliffCNOT, Matrix.one_apply]
  let w0 : Fin n → Bool := (boolVecEquivZ2 n).symm (cnotLin j k hjk (boolVecEquivZ2 n u))
  have hpt : ∀ w : Fin n → Bool,
      (if boolVecEquivZ2 n u = cnotLin j k hjk (boolVecEquivZ2 n w) then (1 : ℂ) else 0) *
        (if boolVecEquivZ2 n w = cnotLin j k hjk (boolVecEquivZ2 n v) then 1 else 0) =
      if w = w0 then (if u = v then 1 else 0) else 0 := by
    intro w
    have hw_iff : boolVecEquivZ2 n u = cnotLin j k hjk (boolVecEquivZ2 n w) ↔ w = w0 := by
      constructor
      · intro h
        apply (boolVecEquivZ2 n).injective
        simp only [w0, Equiv.apply_symm_apply, h, cnotLin_cnotLin]
      · rintro rfl
        simp only [w0, Equiv.apply_symm_apply, cnotLin_cnotLin]
    by_cases hw : w = w0
    · subst hw
      have h1 : boolVecEquivZ2 n u = cnotLin j k hjk (boolVecEquivZ2 n w0) := hw_iff.mpr rfl
      have h2 : boolVecEquivZ2 n w0 = cnotLin j k hjk (boolVecEquivZ2 n v) ↔ u = v := by
        simp only [w0, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]
      simp only [h1, ↓reduceIte, one_mul]
      by_cases huv : u = v <;> simp [huv, h2]
    · simp [hw, mt hw_iff.mp hw]
  simp_rw [hpt]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem cliffCNOT_mem_unitaryGroup {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    cliffCNOT j k hjk ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (cliffCNOT_isHermitian j k hjk).mem_unitaryGroup_of_mul_self (cliffCNOT_mul_self j k hjk)

/-- Action of `CNOT_{j, k}` on a canonical stabilizer state `s`. -/
noncomputable def applyCNOT {n : ℕ} (j k : Fin n) (hjk : j ≠ k) (s : StabState n) :
    StabState n :=
  let L := cnotLin j k hjk
  let W' := s.subspace.map L.toLinearMap
  let backMap : W' →ₗ[ZMod 2] s.subspace :=
    { toFun := fun w' => ⟨L w'.1, by
        obtain ⟨w, hw, hw'⟩ := Submodule.mem_map.mp w'.2
        rw [← hw', show L (L.toLinearMap w) = w from L.left_inv w]
        exact hw⟩
      map_add' := fun _ _ => Subtype.ext (map_add L _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul L _ _) }
  StabState.mkFromRep W' (L s.coset.out) (s.phase.comap backMap)

theorem applyCNOT_subspace {n : ℕ} (j k : Fin n) (hjk : j ≠ k) (s : StabState n) :
    (applyCNOT j k hjk s).subspace = s.subspace.map (cnotLin j k hjk).toLinearMap := by
  simp only [applyCNOT, StabState.mkFromRep_subspace]

theorem cliffCNOT_conj_proj {n : ℕ} (j k : Fin n) (hjk : j ≠ k) (s : StabState n) :
    cliffCNOT j k hjk * s.proj * (cliffCNOT j k hjk)ᴴ = (applyCNOT j k hjk s).proj := by
  rw [StabState.proj_eq_pureState, StabState.proj_eq_pureState]
  let L := cnotLin j k hjk
  let W' := s.subspace.map L.toLinearMap
  let backMap : W' →ₗ[ZMod 2] s.subspace :=
    { toFun := fun w' => ⟨L w'.1, by
        obtain ⟨w, hw, hw'⟩ := Submodule.mem_map.mp w'.2
        rw [← hw', show L (L.toLinearMap w) = w from L.left_inv w]
        exact hw⟩
      map_add' := fun _ _ => Subtype.ext (map_add L _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul L _ _) }
  obtain ⟨ω, hω, hvec⟩ := StabState.mkFromRep_vec_phase W' (L s.coset.out) (s.phase.comap backMap)
  have hcard : Nat.card W' = Nat.card s.subspace := by
    let eW : s.subspace ≃ W' :=
      { toFun := fun w => ⟨L w.1, Submodule.mem_map_of_mem w.2⟩
        invFun := backMap
        left_inv := fun w => Subtype.ext (L.left_inv w.1)
        right_inv := fun w' => Subtype.ext (L.right_inv w'.1) }
    exact (Nat.card_congr eW).symm
  refine conj_pureState_of_phase (cliffCNOT j k hjk) s.vec (applyCNOT j k hjk s).vec
    (star ω) (by rw [star_star, mul_comm, hω]) fun u => ?_
  have hmv : (cliffCNOT j k hjk *ᵥ s.vec.ofLp) u =
      s.vec.ofLp ((boolVecEquivZ2 n).symm (L (boolVecEquivZ2 n u))) := by
    simp only [mulVec, dotProduct, cliffCNOT]
    let v0 := (boolVecEquivZ2 n).symm (L (boolVecEquivZ2 n u))
    have hpt : ∀ v : Fin n → Bool,
        (if boolVecEquivZ2 n u = cnotLin j k hjk (boolVecEquivZ2 n v) then (1 : ℂ) else 0) *
          s.vec.ofLp v = if v = v0 then s.vec.ofLp v0 else 0 := by
      intro v
      have hiff : boolVecEquivZ2 n u = cnotLin j k hjk (boolVecEquivZ2 n v) ↔ v = v0 := by
        constructor
        · intro h
          apply (boolVecEquivZ2 n).injective
          simp only [v0, Equiv.apply_symm_apply, h, L, cnotLin_cnotLin]
        · rintro rfl
          simp only [v0, Equiv.apply_symm_apply]
          exact (cnotLin_cnotLin j k hjk _).symm
      by_cases hv : v = v0
      · subst hv; simp [hiff.mpr rfl]
      · simp [hv, mt hiff.mp hv]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rfl
  rw [hmv]
  have hvec_u := hvec u
  change (applyCNOT j k hjk s).vec.ofLp u = _ at hvec_u
  rw [hvec_u, ← mul_assoc, mul_comm (star ω) ω, hω, one_mul]
  set x := boolVecEquivZ2 n u
  have hmem : L x - s.coset.out ∈ s.subspace ↔ x - L s.coset.out ∈ W' := by
    constructor
    · intro h
      have heq : x - L s.coset.out = L.toLinearMap (L x - s.coset.out) := by
        rw [map_sub, LinearEquiv.coe_toLinearMap]
        exact congrArg (· - L s.coset.out) (cnotLin_cnotLin j k hjk x).symm
      rw [heq]
      exact Submodule.mem_map_of_mem h
    · intro h
      have hback : L (x - L s.coset.out) ∈ s.subspace := (backMap ⟨x - L s.coset.out, h⟩).2
      have heq : L (x - L s.coset.out) = L x - s.coset.out := by
        rw [map_sub]
        exact congrArg (L x - ·) (cnotLin_cnotLin j k hjk s.coset.out)
      rwa [heq] at hback
  by_cases hx : x - L s.coset.out ∈ W'
  · have hx' : boolVecEquivZ2 n ((boolVecEquivZ2 n).symm (L x)) - s.coset.out ∈ s.subspace := by
      rw [Equiv.apply_symm_apply]; exact hmem.mpr hx
    rw [stabVec_apply_pos s _ hx']
    simp only [hx, ↓reduceDIte, hcard, QuadPhase.comap_toFun]
    have harg : (⟨boolVecEquivZ2 n ((boolVecEquivZ2 n).symm (L x)) - s.coset.out, hx'⟩ :
        s.subspace) = backMap ⟨x - L s.coset.out, hx⟩ := by
      ext i
      change (boolVecEquivZ2 n ((boolVecEquivZ2 n).symm (L x)) - s.coset.out) i =
        L (x - L s.coset.out) i
      rw [Equiv.apply_symm_apply, map_sub]
      exact congrFun (congrArg (L x - ·) (cnotLin_cnotLin j k hjk s.coset.out).symm) i
    rw [harg]
  · have hx' : boolVecEquivZ2 n ((boolVecEquivZ2 n).symm (L x)) - s.coset.out ∉ s.subspace := by
      rw [Equiv.apply_symm_apply]; exact fun h => hx (hmem.mp h)
    rw [stabVec_apply_neg s _ hx']
    simp only [hx, ↓reduceDIte]

/-- Permutation of `StabState n` induced by `CNOT_{j, k}`. -/
noncomputable def permCNOT {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    Equiv.Perm (StabState n) where
  toFun := applyCNOT j k hjk
  invFun := applyCNOT j k hjk
  left_inv s := StabState.proj_injective <| by
    calc
      (applyCNOT j k hjk (applyCNOT j k hjk s)).proj
          = cliffCNOT j k hjk * (cliffCNOT j k hjk * s.proj * (cliffCNOT j k hjk)ᴴ) *
              (cliffCNOT j k hjk)ᴴ := by rw [cliffCNOT_conj_proj, cliffCNOT_conj_proj]
      _ = (cliffCNOT j k hjk * cliffCNOT j k hjk) * s.proj *
            (cliffCNOT j k hjk * cliffCNOT j k hjk)ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = s.proj := by rw [cliffCNOT_mul_self, conjTranspose_one, one_mul, mul_one]
  right_inv s := StabState.proj_injective <| by
    calc
      (applyCNOT j k hjk (applyCNOT j k hjk s)).proj
          = cliffCNOT j k hjk * (cliffCNOT j k hjk * s.proj * (cliffCNOT j k hjk)ᴴ) *
              (cliffCNOT j k hjk)ᴴ := by rw [cliffCNOT_conj_proj, cliffCNOT_conj_proj]
      _ = (cliffCNOT j k hjk * cliffCNOT j k hjk) * s.proj *
            (cliffCNOT j k hjk * cliffCNOT j k hjk)ᴴ := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = s.proj := by rw [cliffCNOT_mul_self, conjTranspose_one, one_mul, mul_one]

@[simp] theorem permCNOT_apply {n : ℕ} (j k : Fin n) (hjk : j ≠ k) (s : StabState n) :
    permCNOT j k hjk s = applyCNOT j k hjk s := by rfl

/-! ### Hadamard gate `H_j` -/

/-- Single-qubit Hadamard gate `H_j` acting on qubit `j` of an `n`-qubit system. -/
noncomputable def cliffH {n : ℕ} (j : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun u v =>
    if ∀ m : Fin n, m ≠ j → u m = v m then
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if u j && v j then (-1 : ℂ) else 1)
    else 0

theorem cliffH_isHermitian {n : ℕ} (j : Fin n) : (cliffH j).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, cliffH]
  have hiff : (∀ m, m ≠ j → v m = u m) ↔ (∀ m, m ≠ j → u m = v m) :=
    ⟨fun h m hm => (h m hm).symm, fun h m hm => (h m hm).symm⟩
  by_cases h : ∀ m, m ≠ j → u m = v m
  · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
    cases u j <;> cases v j <;> simp
  · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte, star_zero]

/-- Closed-form action of `cliffH j` on any `n`-qubit state vector `ψ`:
`(H_j ψ)(u) = (1/√2) (i^{2 x_j} ψ(u) + ψ(flipAt j u))` where `x = boolVecEquivZ2 n u`. -/
theorem cliffH_mulVec {n : ℕ} (j : Fin n) (ψ : (Fin n → Bool) → ℂ) (u : Fin n → Bool) :
    (cliffH j *ᵥ ψ) u =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (iPow (z2Double (boolVecEquivZ2 n u j)) * ψ u + ψ (flipAt j u)) := by
  simp only [mulVec, dotProduct, cliffH]
  have hne : flipAt j u ≠ u := flipAt_ne j u
  have hpt : ∀ v : Fin n → Bool,
      (if ∀ m, m ≠ j → u m = v m then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if u j && v j then (-1 : ℂ) else 1) else 0) * ψ v =
      (if v = u then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          iPow (z2Double (boolVecEquivZ2 n u j)) * ψ u else 0) +
      (if v = flipAt j u then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ (flipAt j u) else 0) := by
    intro v
    by_cases hv1 : v = u
    · subst hv1
      simp only [↓reduceIte, Ne.symm hne, add_zero]
      cases h0 : v j <;> simp [h0]
    · by_cases hv2 : v = flipAt j u
      · subst hv2
        have hother : ∀ m, m ≠ j → u m = flipAt j u m := fun m hm => (flipAt_of_ne hm u).symm
        simp only [eq_true hother, hv1, ↓reduceIte, zero_add]
        cases h0 : u j <;> simp [flipAt_self, h0]
      · have hnot : ¬ (∀ m, m ≠ j → u m = v m) := by
          intro hall
          by_cases hbj : v j = u j
          · exact hv1 (funext fun m => by
              by_cases hm : m = j
              · subst hm; exact hbj
              · exact (hall m hm).symm)
          · exact hv2 (funext fun m => by
              by_cases hm : m = j
              · subst hm
                rw [flipAt_self]
                cases h1 : u m <;> cases h2 : v m <;> simp_all
              · rw [flipAt_of_ne hm]
                exact (hall m hm).symm)
        simp only [hnot, hv1, hv2, ↓reduceIte, zero_mul, add_zero]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem cliffH_mul_self {n : ℕ} (j : Fin n) : cliffH j * cliffH j = 1 := by
  have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  ext u v
  change (cliffH j *ᵥ (fun w => cliffH j w v)) u =
    (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) u v
  rw [cliffH_mulVec]
  have hcol : ∀ w : Fin n → Bool, cliffH j w v = (cliffH j *ᵥ (ket v).ofLp) w := by
    intro w
    simp only [mulVec, dotProduct, ket_apply]
    have hpt : ∀ r : Fin n → Bool, cliffH j w r * (if r = v then (1 : ℂ) else 0) =
        if r = v then cliffH j w v else 0 := fun r => by
      by_cases hr : r = v
      · subst hr; simp
      · simp [hr]
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcol u, hcol (flipAt j u), cliffH_mulVec, cliffH_mulVec, flipAt_flipAt, ket_apply, ket_apply,
    Matrix.one_apply]
  have hsum_sign : iPow (z2Double (boolVecEquivZ2 n u j)) +
      iPow (z2Double (boolVecEquivZ2 n (flipAt j u) j)) = 0 := by
    rw [boolVecEquivZ2_flipAt]
    simp only [Pi.add_apply, stdBasisZ2_self, boolVecEquivZ2_apply]
    cases u j <;> simp [zmod2_add_self]
  have hsq_sign : iPow (z2Double (boolVecEquivZ2 n u j)) *
      iPow (z2Double (boolVecEquivZ2 n u j)) = 1 := by
    rw [← iPow_add, ← z2Double_add, zmod2_add_self, z2Double_zero, iPow_zero]
  by_cases huv : u = v
  · subst huv
    have hne : flipAt j u ≠ u := flipAt_ne j u
    simp only [hne, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (iPow (z2Double (boolVecEquivZ2 n u j)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * iPow (z2Double (boolVecEquivZ2 n u j))) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (iPow (z2Double (boolVecEquivZ2 n u j)) *
                iPow (z2Double (boolVecEquivZ2 n u j)) + 1) := by ring
      _ = (1 / 2 : ℂ) * (1 + 1) := by rw [hc2, hsq_sign]
      _ = 1 := by ring
  · by_cases hfv : flipAt j u = v
    · subst hfv
      simp only [huv, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
      calc
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (iPow (z2Double (boolVecEquivZ2 n u j)) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) +
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                iPow (z2Double (boolVecEquivZ2 n (flipAt j u) j)))
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                (iPow (z2Double (boolVecEquivZ2 n u j)) +
                  iPow (z2Double (boolVecEquivZ2 n (flipAt j u) j))) := by ring
        _ = 0 := by rw [hsum_sign, mul_zero]
    · simp [huv, hfv]

theorem cliffH_mem_unitaryGroup {n : ℕ} (j : Fin n) :
    cliffH j ∈ unitaryGroup (Fin n → Bool) ℂ :=
  (cliffH_isHermitian j).mem_unitaryGroup_of_mul_self (cliffH_mul_self j)

/-- Key complex identity for Case 3 of Hadamard on stabilizer states (`s ∈ {1, 3}`). -/
private theorem hadamard_case3_complex (a b : ZMod 2) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (iPow (z2Double a) + iPow (1 + z2Double b)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) *
        iPow (z2Lift a - z2Lift b + z2Double (a * b)) := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [z2Double_zero, z2Double_one, z2Lift_zero, z2Lift_one, mul_zero, mul_one,
      add_zero, sub_zero, iPow_zero, iPow_one, iPow_two, iPow_three,
      show (1 : ZMod 4) + 2 = 3 by decide,
      show (0 : ZMod 4) - 1 = 3 by decide,
      show (1 : ZMod 4) - 1 + 2 = 2 by decide] <;>
    ring_nf <;>
    simp only [Complex.I_sq] <;>
    ring

/-- Key `ZMod 4` quadratic expansion for Case 3 of Hadamard on stabilizer states. -/
private theorem hadamard_case3_phase_diff (v0 t0 w l : ZMod 2) :
    (z2Lift (v0 + w) - z2Lift (t0 + l) + z2Double ((v0 + w) * (t0 + l))) -
        (z2Lift v0 - z2Lift t0 + z2Double (v0 * t0)) =
      z2Lift w - z2Lift l + z2Double ((v0 + t0) * (w + l)) + z2Double (w * l) := by
  rcases zmod2_cases v0 with rfl | rfl <;> rcases zmod2_cases t0 with rfl | rfl <;>
    rcases zmod2_cases w with rfl | rfl <;> rcases zmod2_cases l with rfl | rfl <;>
    simp only [add_zero, zero_add, mul_zero, mul_one,
      show (1 : ZMod 2) + 1 = 0 by decide,
      z2Lift_zero, z2Lift_one, z2Double_zero, z2Double_one] <;>
    decide

/-- Closed-form action of `H_j` on a canonical stabilizer state `s`, splitting into the three
exhaustive cases: (1) `e_j ∉ W`, (2) `e_j ∈ W ∧ 2 φ(e_j) = 0`, (3) `e_j ∈ W ∧ 2 φ(e_j) ≠ 0`. -/
noncomputable def applyH {n : ℕ} (j : Fin n) (s : StabState n) : StabState n := by
  classical
  let W := s.subspace
  let v0 := s.coset.out
  let φ := s.phase
  let ej := stdBasisZ2 j
  if he : ej ∈ W then
    if h2 : 2 * φ.toFun ⟨ej, he⟩ = 0 then
      -- Case 2: `e_j ∈ W` and `φ(e_j) ∈ {0, 2}` — subspace shrinks to codimension 1.
      let c : ZMod 2 := halfZ2 (φ.toFun ⟨ej, he⟩)
      let lam : W →ₗ[ZMod 2] ZMod 2 := coordLin W j + φ.halfBilinLin ⟨ej, he⟩
      let W' : Submodule (ZMod 2) (Fin n → ZMod 2) := (LinearMap.ker lam).map W.subtype
      let u0 : W := (v0 j + c) • ⟨ej, he⟩
      let incl : W' →ₗ[ZMod 2] W :=
        { toFun := fun w' => ⟨w'.1, by
            obtain ⟨w, _, hw⟩ := Submodule.mem_map.mp w'.2
            rw [← hw]; exact w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let φ' : QuadPhase W' :=
        (φ.shift u0 + QuadPhase.ofLinearDouble (coordLin W j)).comap incl
      exact StabState.mkFromRep W' (v0 + u0.1) φ'
    else
      -- Case 3: `e_j ∈ W` and `φ(e_j) ∈ {1, 3}` — subspace `W` unchanged.
      let t0 : ZMod 2 := if φ.toFun ⟨ej, he⟩ = 1 then 0 else 1
      let ℓ : W →ₗ[ZMod 2] ZMod 2 := φ.halfBilinLin ⟨ej, he⟩
      let φ' : QuadPhase W :=
        φ + QuadPhase.ofLinear (coordLin W j) - QuadPhase.ofLinear ℓ +
          QuadPhase.ofLinearDouble ((v0 j + t0) • (coordLin W j + ℓ)) +
          QuadPhase.ofBilinDouble (coordLin W j) ℓ
      exact ⟨W, s.coset, φ'⟩
  else
    -- Case 1: `e_j ∉ W` — subspace grows to `W ⊔ span {e_j}`.
    let W' : Submodule (ZMod 2) (Fin n → ZMod 2) := W ⊔ Submodule.span (ZMod 2) {ej}
    let coeffE : W' →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w' => if w'.1 ∈ W then 0 else 1
        map_add' := fun a b => by
          have hdecomp : ∀ x : W', x.1 ∈ W ∨ x.1 + ej ∈ W := by
            intro ⟨x, hx⟩
            rw [Submodule.mem_sup] at hx
            obtain ⟨w, hw, z, hz, rfl⟩ := hx
            rw [Submodule.mem_span_singleton] at hz
            obtain ⟨c, rfl⟩ := hz
            rcases zmod2_cases c with rfl | rfl
            · left; simpa using hw
            · right
              have he2 : ej + ej = 0 := funext fun m => zmod2_add_self (ej m)
              have : w + (1 : ZMod 2) • ej + ej = w := by
                rw [one_smul, add_assoc, he2, add_zero]
              rw [this]; exact hw
          rcases hdecomp a with ha | ha <;> rcases hdecomp b with hb | hb
          · simp [ha, hb, W.add_mem ha hb]
          · have hnb : b.1 ∉ W := fun h => he (by
              have : ej = (b.1 + ej) - b.1 := by abel
              rw [this]; exact W.sub_mem hb h)
            have hnab : a.1 + b.1 ∉ W := fun h => hnb (by
              have : b.1 = (a.1 + b.1) - a.1 := by abel
              rw [this]; exact W.sub_mem h ha)
            simp [ha, hnb, hnab]
          · have hna : a.1 ∉ W := fun h => he (by
              have : ej = (a.1 + ej) - a.1 := by abel
              rw [this]; exact W.sub_mem ha h)
            have hnab : a.1 + b.1 ∉ W := fun h => hna (by
              have : a.1 = (a.1 + b.1) - b.1 := by abel
              rw [this]; exact W.sub_mem h hb)
            simp [hna, hb, hnab]
          · have hna : a.1 ∉ W := fun h => he (by
              have : ej = (a.1 + ej) - a.1 := by abel
              rw [this]; exact W.sub_mem ha h)
            have hnb : b.1 ∉ W := fun h => he (by
              have : ej = (b.1 + ej) - b.1 := by abel
              rw [this]; exact W.sub_mem hb h)
            have hab : a.1 + b.1 ∈ W := by
              have he2 : ej + ej = 0 := funext fun m => zmod2_add_self (ej m)
              have : a.1 + b.1 = (a.1 + ej) + (b.1 + ej) := by
                calc
                  a.1 + b.1 = a.1 + b.1 + (ej + ej) := by rw [he2, add_zero]
                  _ = (a.1 + ej) + (b.1 + ej) := by abel
              rw [this]; exact W.add_mem ha hb
            change (if a.1 + b.1 ∈ W then (0 : ZMod 2) else 1) =
              (if a.1 ∈ W then 0 else 1) + (if b.1 ∈ W then 0 else 1)
            simp only [hab, hna, hnb, ↓reduceIte]
            exact (zmod2_add_self 1).symm
        map_smul' := fun c a => by
          rcases zmod2_cases c with rfl | rfl
          · simp [W.zero_mem]
          · simp }
    let projW : W' →ₗ[ZMod 2] W :=
      { toFun := fun w' => ⟨w'.1 + (coeffE w') • ej, by
          by_cases hw : w'.1 ∈ W
          · simp [coeffE, hw]
          · have hmem := w'.2
            rw [Submodule.mem_sup] at hmem
            obtain ⟨w, hwW, z, hz, hsum⟩ := hmem
            rw [Submodule.mem_span_singleton] at hz
            obtain ⟨c, rfl⟩ := hz
            rcases zmod2_cases c with rfl | rfl
            · exfalso; apply hw; rw [← hsum]; simpa using hwW
            · have he2 : ej + ej = 0 := funext fun m => zmod2_add_self (ej m)
              have heq : w'.1 + (1 : ZMod 2) • ej = w := by
                rw [← hsum, one_smul, add_assoc, he2, add_zero]
              have hval : coeffE w' = 1 := by simp [coeffE, hw]
              rw [hval, heq]
              exact hwW⟩
        map_add' := fun a b => Subtype.ext <| by
          simp only [Submodule.coe_add, map_add, add_smul]
          abel
        map_smul' := fun c a => Subtype.ext <| by
          simp only [SetLike.val_smul, map_smul, smul_eq_mul, smul_add, mul_smul,
            RingHom.id_apply] }
    let φ' : QuadPhase W' :=
      φ.comap projW +
        QuadPhase.ofLinearDouble ((v0 j) • coeffE + (coordLin W j).comp projW) +
        QuadPhase.ofBilinDouble coeffE ((coordLin W j).comp projW)
    exact StabState.mkFromRep W' v0 φ'

/-- Rank-drop lemma for Case 2 of Hadamard (`e_j ∈ W` and `2 · φ(e_j) = 0`):
`finrank (applyH j s).subspace + 1 = finrank s.subspace`. -/
theorem applyH_finrank_case2 {n : ℕ} (j : Fin n) (s : StabState n)
    (he : stdBasisZ2 j ∈ s.subspace) (h2 : 2 * s.phase.toFun ⟨stdBasisZ2 j, he⟩ = 0) :
    Module.finrank (ZMod 2) (applyH j s).subspace + 1 =
      Module.finrank (ZMod 2) s.subspace := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set lam : s.subspace →ₗ[ZMod 2] ZMod 2 :=
    coordLin s.subspace j + s.phase.halfBilinLin ⟨stdBasisZ2 j, he⟩
  have hsub : (applyH j s).subspace = (LinearMap.ker lam).map s.subspace.subtype := by
    simp only [applyH, he, h2, ↓reduceDIte, StabState.mkFromRep_subspace, lam]
  rw [hsub, Submodule.finrank_map_subtype_eq]
  have hlam_ej : lam ⟨stdBasisZ2 j, he⟩ = 1 := by
    simp only [lam, LinearMap.add_apply, coordLin_apply, stdBasisZ2_self,
      QuadPhase.halfBilinLin_apply, QuadPhase.bilin_self, h2, halfZ2_zero, add_zero]
  have hsurj : LinearMap.range lam = ⊤ := by
    rw [eq_top_iff]
    intro r _
    exact ⟨r • ⟨stdBasisZ2 j, he⟩, by rw [map_smul, hlam_ej, smul_eq_mul, mul_one]⟩
  have hrl := LinearMap.finrank_range_add_finrank_ker lam
  rw [hsurj, finrank_top, Module.finrank_self] at hrl
  omega

/-- Exact Hadamard conjugation identity `H_j * s.proj * H_jᴴ = (applyH j s).proj`. -/
theorem cliffH_conj_proj {n : ℕ} (j : Fin n) (s : StabState n) :
    cliffH j * s.proj * (cliffH j)ᴴ = (applyH j s).proj := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set W := s.subspace
  set v0 := s.coset.out
  set φ := s.phase
  set ej := stdBasisZ2 j
  have he2 : ej + ej = 0 := funext fun m => zmod2_add_self (ej m)
  by_cases he : ej ∈ W
  · by_cases h2 : 2 * φ.toFun ⟨ej, he⟩ = 0
    · -- Case 2: `e_j ∈ W ∧ 2 φ(e_j) = 0`
      set c : ZMod 2 := halfZ2 (φ.toFun ⟨ej, he⟩)
      set lam : W →ₗ[ZMod 2] ZMod 2 := coordLin W j + φ.halfBilinLin ⟨ej, he⟩
      set W' : Submodule (ZMod 2) (Fin n → ZMod 2) := (LinearMap.ker lam).map W.subtype
      set u0 : W := (v0 j + c) • ⟨ej, he⟩
      let incl : W' →ₗ[ZMod 2] W :=
        { toFun := fun w' => ⟨w'.1, by
            obtain ⟨w, _, hw⟩ := Submodule.mem_map.mp w'.2
            rw [← hw]; exact w.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let φ' : QuadPhase W' :=
        (φ.shift u0 + QuadPhase.ofLinearDouble (coordLin W j)).comap incl
      have happly : applyH j s = StabState.mkFromRep W' (v0 + u0.1) φ' := by
        simp only [applyH, he, h2, ↓reduceDIte, W, v0, φ, ej, c, lam, W', u0, incl, φ']
      rw [happly, StabState.proj_eq_pureState, StabState.proj_eq_pureState]
      have hlam_ej : lam ⟨ej, he⟩ = 1 := by
        simp only [lam, LinearMap.add_apply, coordLin_apply, ej, stdBasisZ2_self,
          QuadPhase.halfBilinLin_apply, QuadPhase.bilin_self, h2, halfZ2_zero, add_zero]
      have hcard_W' : 2 * Nat.card W' = Nat.card W := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hsurj : LinearMap.range lam = ⊤ := by
          rw [eq_top_iff]
          intro r _
          refine ⟨r • ⟨ej, he⟩, ?_⟩
          rw [map_smul, hlam_ej, smul_eq_mul, mul_one]
        have hrank := LinearMap.finrank_range_add_finrank_ker lam
        rw [hsurj, finrank_top, Module.finrank_self] at hrank
        have hW'_rank : Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) (LinearMap.ker lam) :=
          Submodule.finrank_map_subtype_eq W (LinearMap.ker lam)
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W'),
          Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, hW'_rank, ← pow_succ']
        congr 1
        omega
      have hsqrt_rel :
          (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ)) =
            (((Real.sqrt (Nat.card W'))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul]
        congr 1
        rw [← hcard_W', Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_inv]
        have h2sq : (2 : ℝ) * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
          rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            mul_inv_cancel₀ (by norm_num)]
        calc
          2 * ((Real.sqrt 2)⁻¹ * ((Real.sqrt 2)⁻¹ * (Real.sqrt (Nat.card W'))⁻¹))
              = (2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * (Real.sqrt (Nat.card W'))⁻¹ := by ring
          _ = (Real.sqrt (Nat.card W'))⁻¹ := by rw [h2sq, one_mul]
      obtain ⟨ω, hω, hvec⟩ := StabState.mkFromRep_vec_phase W' (v0 + u0.1) φ'
      let γ : ℂ := star ω * iPow (φ.toFun u0 + z2Double (v0 j + u0.1 j))
      have hγ : γ * star γ = 1 := by
        simp only [γ, star_mul', star_star]
        calc
          star ω * iPow (φ.toFun u0 + z2Double (v0 j + u0.1 j)) *
              (ω * star (iPow (φ.toFun u0 + z2Double (v0 j + u0.1 j))))
              = (ω * star ω) * (iPow (φ.toFun u0 + z2Double (v0 j + u0.1 j)) *
                  star (iPow (φ.toFun u0 + z2Double (v0 j + u0.1 j)))) := by ring
          _ = 1 := by rw [hω, iPow_mul_star_self, mul_one]
      refine conj_pureState_of_phase (cliffH j) s.vec (StabState.mkFromRep W' (v0 + u0.1) φ').vec
        γ hγ fun u => ?_
      rw [cliffH_mulVec, hvec u]
      set x := boolVecEquivZ2 n u
      have hflip : boolVecEquivZ2 n (flipAt j u) - v0 = (x - v0) + ej := by
        rw [boolVecEquivZ2_flipAt]; abel
      by_cases hxW : x - v0 ∈ W
      · have hxW' : (x - v0) + ej ∈ W := W.add_mem hxW he
        have hflip_mem : boolVecEquivZ2 n (flipAt j u) - s.coset.out ∈ s.subspace := by
          change boolVecEquivZ2 n (flipAt j u) - v0 ∈ W; rw [hflip]; exact hxW'
        set w : W := ⟨x - v0, hxW⟩
        have hmem_iff : x - (v0 + u0.1) ∈ W' ↔ lam w = v0 j + c := by
          have hsub_eq : x - (v0 + u0.1) = (w - u0).1 := by
            change x - (v0 + u0.1) = (x - v0) - u0.1; abel
          rw [hsub_eq]
          simp only [W', Submodule.mem_map, Submodule.coe_subtype, LinearMap.mem_ker]
          constructor
          · rintro ⟨z, hz, hzeq⟩
            have hzw : z = w - u0 := Subtype.ext hzeq
            rw [hzw, map_sub, sub_eq_zero] at hz
            rw [hz]
            simp only [u0, map_smul, hlam_ej, smul_eq_mul, mul_one]
          · intro hlam
            refine ⟨w - u0, ?_, rfl⟩
            rw [map_sub, hlam, show lam u0 = v0 j + c by
              simp only [u0, map_smul, hlam_ej, smul_eq_mul, mul_one], sub_self]
        have hphase_ej : φ.toFun ⟨boolVecEquivZ2 n (flipAt j u) - s.coset.out, hflip_mem⟩ =
            φ.toFun w + z2Double (c + φ.halfBilinLin ⟨ej, he⟩ w) := by
          have hsum : (⟨boolVecEquivZ2 n (flipAt j u) - s.coset.out, hflip_mem⟩ : W) =
              w + ⟨ej, he⟩ := Subtype.ext hflip
          have hbil : φ.toFun (w + ⟨ej, he⟩) =
              φ.toFun w + φ.toFun ⟨ej, he⟩ + φ.bilin ⟨ej, he⟩ w := by
            rw [φ.bilin_comm, QuadPhase.bilin_eq]; ring
          rw [hsum, hbil, ← z2Double_halfZ2 h2, ← φ.z2Double_halfBilinLin ⟨ej, he⟩ w, z2Double_add]
          ring
        rw [stabVec_apply_pos s u hxW, stabVec_apply_pos s (flipAt j u) hflip_mem]
        change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (iPow (z2Double (x j)) * ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun w)) +
              (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
                iPow (φ.toFun ⟨boolVecEquivZ2 n (flipAt j u) - s.coset.out, hflip_mem⟩)) = _
        rw [hphase_ej, iPow_add]
        have hx_j : x j = v0 j + w.1 j := by simp [w, Pi.sub_apply]
        by_cases hcond : x - (v0 + u0.1) ∈ W'
        · have hlam_eq : lam w = v0 j + c := hmem_iff.mp hcond
          have hsign_eq : c + φ.halfBilinLin ⟨ej, he⟩ w = x j := by
            rw [hx_j]
            have h1 : w.1 j + φ.halfBilinLin ⟨ej, he⟩ w = v0 j + c := hlam_eq
            linear_combination h1 + zmod2_add_self c - zmod2_add_self (w.1 j)
          rw [hsign_eq]
          simp only [hcond, ↓reduceDIte]
          have hw_eq : incl ⟨x - (v0 + u0.1), hcond⟩ = w - u0 := by
            ext i; change (x - (v0 + u0.1)) i = (x - v0) i - u0.1 i; simp [Pi.sub_apply]; abel
          have hu0_add : u0 + (w - u0) = w := by abel
          have hphi'_val : φ'.toFun ⟨x - (v0 + u0.1), hcond⟩ =
              φ.toFun w - φ.toFun u0 + z2Double (w.1 j - u0.1 j) := by
            simp only [φ', QuadPhase.comap_toFun, hw_eq, QuadPhase.add_toFun,
              QuadPhase.shift_toFun, hu0_add, QuadPhase.ofLinearDouble_toFun, coordLin_apply]
            rfl
          rw [hphi'_val]
          have hcancel : γ * ω = iPow (φ.toFun u0 + z2Double (v0 j + u0.1 j)) := by
            simp only [γ]
            calc
              star ω * iPow (φ.toFun u0 + z2Double (v0 j + u0.1 j)) * ω
                  = (ω * star ω) * iPow (φ.toFun u0 + z2Double (v0 j + u0.1 j)) := by ring
              _ = iPow (φ.toFun u0 + z2Double (v0 j + u0.1 j)) := by rw [hω, one_mul]
          have hphase_match :
              (φ.toFun u0 + z2Double (v0 j + u0.1 j)) +
                  (φ.toFun w - φ.toFun u0 + z2Double (w.1 j - u0.1 j)) =
                z2Double (x j) + φ.toFun w := by
            have hadd2 : (v0 j + u0.1 j) + (w.1 j - u0.1 j) = x j := by
              rw [hx_j]; abel
            calc
              (φ.toFun u0 + z2Double (v0 j + u0.1 j)) +
                  (φ.toFun w - φ.toFun u0 + z2Double (w.1 j - u0.1 j))
                  = (z2Double (v0 j + u0.1 j) + z2Double (w.1 j - u0.1 j)) + φ.toFun w := by ring
              _ = z2Double ((v0 j + u0.1 j) + (w.1 j - u0.1 j)) + φ.toFun w := by
                rw [← z2Double_add]
              _ = z2Double (x j) + φ.toFun w := by rw [hadd2]
          calc
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (iPow (z2Double (x j)) *
                    ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun w)) +
                  (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
                    (iPow (φ.toFun w) * iPow (z2Double (x j))))
                = (2 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ)) *
                    iPow (z2Double (x j) + φ.toFun w) := by
              rw [iPow_add]; ring
            _ = (((Real.sqrt (Nat.card W'))⁻¹ : ℝ) : ℂ) *
                  iPow ((φ.toFun u0 + z2Double (v0 j + u0.1 j)) +
                    (φ.toFun w - φ.toFun u0 + z2Double (w.1 j - u0.1 j))) := by
              rw [hsqrt_rel, hphase_match]
            _ = γ * (ω * ((((Real.sqrt (Nat.card W'))⁻¹ : ℝ) : ℂ) *
                  iPow (φ.toFun w - φ.toFun u0 + z2Double (w.1 j - u0.1 j)))) := by
              rw [← mul_assoc, hcancel, iPow_add]; ring
        · have hlam_ne : lam w ≠ v0 j + c := mt hmem_iff.mpr hcond
          simp only [hcond, ↓reduceDIte, mul_zero]
          have hsign_ne : x j ≠ c + φ.halfBilinLin ⟨ej, he⟩ w := by
            intro heq
            apply hlam_ne
            change w.1 j + φ.halfBilinLin ⟨ej, he⟩ w = v0 j + c
            linear_combination (hx_j.symm.trans heq) +
              zmod2_add_self (φ.halfBilinLin ⟨ej, he⟩ w) - zmod2_add_self (v0 j)
          have hsum0 : iPow (z2Double (x j)) + iPow (z2Double (c + φ.halfBilinLin ⟨ej, he⟩ w)) =
              0 := by
            rcases zmod2_cases (x j) with ha | ha <;>
              rcases zmod2_cases (c + φ.halfBilinLin ⟨ej, he⟩ w) with hb | hb <;>
              simp_all [iPow_z2Double]
          calc
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (iPow (z2Double (x j)) *
                    ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun w)) +
                  (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
                    (iPow (φ.toFun w) * iPow (z2Double (c + φ.halfBilinLin ⟨ej, he⟩ w))))
                = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
                    iPow (φ.toFun w) *
                    (iPow (z2Double (x j)) +
                      iPow (z2Double (c + φ.halfBilinLin ⟨ej, he⟩ w))) := by ring
            _ = 0 := by rw [hsum0, mul_zero]
      · have hxW' : (x - v0) + ej ∉ W := fun h => hxW (by
          have : x - v0 = ((x - v0) + ej) - ej := by abel
          rw [this]; exact W.sub_mem h he)
        have hflip_nmem : boolVecEquivZ2 n (flipAt j u) - s.coset.out ∉ s.subspace := by
          change boolVecEquivZ2 n (flipAt j u) - v0 ∉ W; rw [hflip]; exact hxW'
        have hnotW' : x - (v0 + u0.1) ∉ W' := fun h => hxW (by
          obtain ⟨z, _, hzeq⟩ := Submodule.mem_map.mp h
          have hzeq' : z.1 = x - (v0 + u0.1) := hzeq
          have : x - v0 = z.1 + u0.1 := by rw [hzeq']; abel
          rw [this]; exact W.add_mem z.2 u0.2)
        rw [stabVec_apply_neg s u hxW, stabVec_apply_neg s (flipAt j u) hflip_nmem]
        simp only [hnotW', ↓reduceDIte]
        ring
    · -- Case 3: `e_j ∈ W ∧ 2 φ(e_j) ≠ 0`
      set t0 : ZMod 2 := if φ.toFun ⟨ej, he⟩ = 1 then 0 else 1
      set ℓ : W →ₗ[ZMod 2] ZMod 2 := φ.halfBilinLin ⟨ej, he⟩
      let φ' : QuadPhase W :=
        φ + QuadPhase.ofLinear (coordLin W j) - QuadPhase.ofLinear ℓ +
          QuadPhase.ofLinearDouble ((v0 j + t0) • (coordLin W j + ℓ)) +
          QuadPhase.ofBilinDouble (coordLin W j) ℓ
      have happly : applyH j s = ⟨W, s.coset, φ'⟩ := by
        simp only [applyH, he, h2, ↓reduceDIte, W, v0, φ, ej, t0, ℓ, φ']
      rw [happly, StabState.proj_eq_pureState, StabState.proj_eq_pureState]
      have hphi_ej : φ.toFun ⟨ej, he⟩ = 1 + z2Double t0 := by
        dsimp only [t0]
        rcases zmod4_cases (φ.toFun ⟨ej, he⟩) with hval | hval | hval | hval
        · exfalso; rw [hval] at h2; exact h2 (by decide)
        · rw [hval]; simp
        · exfalso; rw [hval] at h2; exact h2 (by decide)
        · rw [hval]
          simp only [show (3 : ZMod 4) ≠ 1 by decide, ↓reduceIte, z2Double_one]
          decide
      let ω0 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I)
      have hω0 : ω0 * star ω0 = 1 := by
        have hc2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast; ring
        simp only [ω0, star_mul', star_add, Complex.star_def, Complex.conj_ofReal, map_one,
          Complex.conj_I]
        calc
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + -Complex.I))
              = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                  (1 - Complex.I * Complex.I) := by ring
          _ = (1 / 2 : ℂ) * (1 - (-1)) := by rw [hc2, Complex.I_mul_I]
          _ = 1 := by ring
      let c0 : ZMod 4 := z2Lift (v0 j) - z2Lift t0 + z2Double (v0 j * t0)
      let γ : ℂ := ω0 * iPow c0
      have hγ : γ * star γ = 1 := by
        simp only [γ, star_mul']
        calc
          ω0 * iPow c0 * (star ω0 * star (iPow c0)) =
              (ω0 * star ω0) * (iPow c0 * star (iPow c0)) := by ring
          _ = 1 := by rw [hω0, iPow_mul_star_self, mul_one]
      refine conj_pureState_of_phase (cliffH j) s.vec (StabState.mk W s.coset φ').vec
        γ hγ fun u => ?_
      rw [cliffH_mulVec]
      set x := boolVecEquivZ2 n u
      have hflip : boolVecEquivZ2 n (flipAt j u) - v0 = (x - v0) + ej := by
        rw [boolVecEquivZ2_flipAt]; abel
      by_cases hxW : x - v0 ∈ W
      · have hxW' : (x - v0) + ej ∈ W := W.add_mem hxW he
        have hflip_mem : boolVecEquivZ2 n (flipAt j u) - s.coset.out ∈ s.subspace := by
          change boolVecEquivZ2 n (flipAt j u) - v0 ∈ W; rw [hflip]; exact hxW'
        set w : W := ⟨x - v0, hxW⟩
        have hphase_ej : φ.toFun ⟨boolVecEquivZ2 n (flipAt j u) - s.coset.out, hflip_mem⟩ =
            φ.toFun w + (1 + z2Double (t0 + ℓ w)) := by
          have hsum : (⟨boolVecEquivZ2 n (flipAt j u) - s.coset.out, hflip_mem⟩ : W) =
              w + ⟨ej, he⟩ := Subtype.ext hflip
          have hbil : φ.toFun (w + ⟨ej, he⟩) =
              φ.toFun w + φ.toFun ⟨ej, he⟩ + φ.bilin ⟨ej, he⟩ w := by
            rw [φ.bilin_comm, QuadPhase.bilin_eq]; ring
          rw [hsum, hbil, hphi_ej, ← φ.z2Double_halfBilinLin ⟨ej, he⟩ w, z2Double_add]
          ring
        rw [stabVec_apply_pos s u hxW, stabVec_apply_pos s (flipAt j u) hflip_mem,
          stabVec_apply_pos (StabState.mk W s.coset φ') u hxW]
        change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (iPow (z2Double (x j)) * ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun w)) +
              (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
                iPow (φ.toFun ⟨boolVecEquivZ2 n (flipAt j u) - s.coset.out, hflip_mem⟩)) =
          γ * ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ'.toFun w))
        rw [hphase_ej, iPow_add]
        have hx_j : x j = v0 j + w.1 j := by simp [w, Pi.sub_apply]
        have hkey := hadamard_case3_complex (v0 j + w.1 j) (t0 + ℓ w)
        have hdiff := hadamard_case3_phase_diff (v0 j) t0 (w.1 j) (ℓ w)
        have hphi'_val : φ'.toFun w =
            φ.toFun w + z2Lift (w.1 j) - z2Lift (ℓ w) +
              z2Double ((v0 j + t0) * (w.1 j + ℓ w)) + z2Double (w.1 j * ℓ w) := by
          simp only [φ', QuadPhase.add_toFun, QuadPhase.sub_toFun, QuadPhase.ofLinear_toFun,
            QuadPhase.ofLinearDouble_toFun, QuadPhase.ofBilinDouble_toFun, LinearMap.smul_apply,
            LinearMap.add_apply, smul_eq_mul, coordLin_apply]
        have hexp : φ.toFun w + (z2Lift (v0 j + w.1 j) - z2Lift (t0 + ℓ w) +
            z2Double ((v0 j + w.1 j) * (t0 + ℓ w))) = c0 + φ'.toFun w := by
          rw [hphi'_val]
          dsimp only [c0]
          linear_combination hdiff
        calc
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (iPow (z2Double (x j)) *
                  ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun w)) +
                (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
                  (iPow (φ.toFun w) * iPow (1 + z2Double (t0 + ℓ w))))
              = (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun w) *
                  ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                    (iPow (z2Double (v0 j + w.1 j)) + iPow (1 + z2Double (t0 + ℓ w)))) := by
            rw [hx_j]; ring
          _ = (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun w) *
                (ω0 * iPow (z2Lift (v0 j + w.1 j) - z2Lift (t0 + ℓ w) +
                  z2Double ((v0 j + w.1 j) * (t0 + ℓ w)))) := by
            rw [hkey]
          _ = ω0 * (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
                iPow (φ.toFun w + (z2Lift (v0 j + w.1 j) - z2Lift (t0 + ℓ w) +
                  z2Double ((v0 j + w.1 j) * (t0 + ℓ w)))) := by
            rw [iPow_add (φ.toFun w)]; ring
          _ = ω0 * (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (c0 + φ'.toFun w) := by
            rw [hexp]
          _ = γ * ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ'.toFun w)) := by
            rw [iPow_add]; dsimp only [γ]; ring
      · have hxW' : (x - v0) + ej ∉ W := fun h => hxW (by
          have : x - v0 = ((x - v0) + ej) - ej := by abel
          rw [this]; exact W.sub_mem h he)
        have hflip_nmem : boolVecEquivZ2 n (flipAt j u) - s.coset.out ∉ s.subspace := by
          change boolVecEquivZ2 n (flipAt j u) - v0 ∉ W; rw [hflip]; exact hxW'
        rw [stabVec_apply_neg s u hxW, stabVec_apply_neg s (flipAt j u) hflip_nmem,
          stabVec_apply_neg (StabState.mk W s.coset φ') u hxW]
        ring
  · -- Case 1: `e_j ∉ W`
    set W' : Submodule (ZMod 2) (Fin n → ZMod 2) := W ⊔ Submodule.span (ZMod 2) {ej}
    have hdecomp : ∀ x : W', x.1 ∈ W ∨ x.1 + ej ∈ W := by
      intro ⟨x, hx⟩
      rw [Submodule.mem_sup] at hx
      obtain ⟨w, hw, z, hz, rfl⟩ := hx
      rw [Submodule.mem_span_singleton] at hz
      obtain ⟨c, rfl⟩ := hz
      rcases zmod2_cases c with rfl | rfl
      · left; simpa using hw
      · right
        have : w + (1 : ZMod 2) • ej + ej = w := by
          rw [one_smul, add_assoc, he2, add_zero]
        rw [this]; exact hw
    let coeffE : W' →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w' => if w'.1 ∈ W then 0 else 1
        map_add' := fun a b => by
          rcases hdecomp a with ha | ha <;> rcases hdecomp b with hb | hb
          · simp [ha, hb, W.add_mem ha hb]
          · have hnb : b.1 ∉ W := fun h => he (by
              have : ej = (b.1 + ej) - b.1 := by abel
              rw [this]; exact W.sub_mem hb h)
            have hnab : a.1 + b.1 ∉ W := fun h => hnb (by
              have : b.1 = (a.1 + b.1) - a.1 := by abel
              rw [this]; exact W.sub_mem h ha)
            simp [ha, hnb, hnab]
          · have hna : a.1 ∉ W := fun h => he (by
              have : ej = (a.1 + ej) - a.1 := by abel
              rw [this]; exact W.sub_mem ha h)
            have hnab : a.1 + b.1 ∉ W := fun h => hna (by
              have : a.1 = (a.1 + b.1) - b.1 := by abel
              rw [this]; exact W.sub_mem h hb)
            simp [hna, hb, hnab]
          · have hna : a.1 ∉ W := fun h => he (by
              have : ej = (a.1 + ej) - a.1 := by abel
              rw [this]; exact W.sub_mem ha h)
            have hnb : b.1 ∉ W := fun h => he (by
              have : ej = (b.1 + ej) - b.1 := by abel
              rw [this]; exact W.sub_mem hb h)
            have hab : a.1 + b.1 ∈ W := by
              have : a.1 + b.1 = (a.1 + ej) + (b.1 + ej) := by
                calc
                  a.1 + b.1 = a.1 + b.1 + (ej + ej) := by rw [he2, add_zero]
                  _ = (a.1 + ej) + (b.1 + ej) := by abel
              rw [this]; exact W.add_mem ha hb
            change (if a.1 + b.1 ∈ W then (0 : ZMod 2) else 1) =
              (if a.1 ∈ W then 0 else 1) + (if b.1 ∈ W then 0 else 1)
            simp only [hab, hna, hnb, ↓reduceIte]
            exact (zmod2_add_self 1).symm
        map_smul' := fun c a => by
          rcases zmod2_cases c with rfl | rfl <;> simp [W.zero_mem] }
    let projW : W' →ₗ[ZMod 2] W :=
      { toFun := fun w' => ⟨w'.1 + (coeffE w') • ej, by
          by_cases hw : w'.1 ∈ W
          · simp [coeffE, hw]
          · rcases hdecomp w' with h | h
            · exact (hw h).elim
            · have hval : coeffE w' = 1 := by simp [coeffE, hw]
              rw [hval, one_smul]; exact h⟩
        map_add' := fun a b => Subtype.ext <| by
          simp only [Submodule.coe_add, map_add, add_smul]; abel
        map_smul' := fun c a => Subtype.ext <| by
          simp only [SetLike.val_smul, map_smul, smul_eq_mul, smul_add, mul_smul,
            RingHom.id_apply] }
    let φ' : QuadPhase W' :=
      φ.comap projW +
        QuadPhase.ofLinearDouble ((v0 j) • coeffE + (coordLin W j).comp projW) +
        QuadPhase.ofBilinDouble coeffE ((coordLin W j).comp projW)
    have happly : applyH j s = StabState.mkFromRep W' v0 φ' := by
      simp only [applyH, he, ↓reduceDIte, W, v0, φ, ej, W', coeffE, projW, φ']
    rw [happly, StabState.proj_eq_pureState, StabState.proj_eq_pureState]
    have hcard_W' : Nat.card W' = 2 * Nat.card W := by
      let eW' : W' ≃ W × ZMod 2 :=
        { toFun := fun w' => (projW w', coeffE w')
          invFun := fun ⟨w, a⟩ => ⟨w.1 + a • ej,
            Submodule.add_mem _ (Submodule.mem_sup_left w.2)
              (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span rfl)))⟩
          left_inv := fun w' => Subtype.ext <| by
            change (w'.1 + (coeffE w') • ej) + (coeffE w') • ej = w'.1
            rw [add_assoc, ← add_smul, zmod2_add_self, zero_smul, add_zero]
          right_inv := fun ⟨w, a⟩ => by
            rcases zmod2_cases a with rfl | rfl
            · ext
              · simp [projW, coeffE, w.2]
              · simp [coeffE, w.2]
            · have hnot : w.1 + ej ∉ W := fun h => he (by
                have : ej = (w.1 + ej) - w.1 := by abel
                rw [this]; exact W.sub_mem h w.2)
              ext
              · change (w.1 + (1 : ZMod 2) • ej +
                  (if w.1 + (1 : ZMod 2) • ej ∈ W then (0 : ZMod 2) else 1) • ej) _ = w.1 _
                simp only [one_smul, hnot, ↓reduceIte, add_assoc, he2, add_zero]
              · change (if w.1 + (1 : ZMod 2) • ej ∈ W then (0 : ZMod 2) else 1) = 1
                simp only [one_smul, hnot, ↓reduceIte] }
      rw [Nat.card_congr eW', Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
        mul_comm]
    have hsqrt_rel :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (Nat.card W'))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hcard_W', Nat.cast_mul, Nat.cast_ofNat,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
    obtain ⟨ω, hω, hvec⟩ := StabState.mkFromRep_vec_phase W' v0 φ'
    let γ : ℂ := star ω * iPow (z2Double (v0 j))
    have hγ : γ * star γ = 1 := by
      simp only [γ, star_mul', star_star]
      calc
        star ω * iPow (z2Double (v0 j)) * (ω * star (iPow (z2Double (v0 j))))
            = (ω * star ω) * (iPow (z2Double (v0 j)) * star (iPow (z2Double (v0 j)))) := by ring
        _ = 1 := by rw [hω, iPow_mul_star_self, mul_one]
    refine conj_pureState_of_phase (cliffH j) s.vec (StabState.mkFromRep W' v0 φ').vec
      γ hγ fun u => ?_
    rw [cliffH_mulVec, hvec u]
    set x := boolVecEquivZ2 n u
    have hflip : boolVecEquivZ2 n (flipAt j u) - v0 = (x - v0) + ej := by
      rw [boolVecEquivZ2_flipAt]; abel
    have hcancel : γ * ω = iPow (z2Double (v0 j)) := by
      simp only [γ]
      calc
        star ω * iPow (z2Double (v0 j)) * ω = (ω * star ω) * iPow (z2Double (v0 j)) := by ring
        _ = iPow (z2Double (v0 j)) := by rw [hω, one_mul]
    by_cases hxW : x - v0 ∈ W
    · have hxW' : x - v0 ∈ W' := Submodule.mem_sup_left hxW
      have hnot_flip : (x - v0) + ej ∉ W := fun h => he (by
        have : ej = ((x - v0) + ej) - (x - v0) := by abel
        rw [this]; exact W.sub_mem h hxW)
      have hflip_nmem : boolVecEquivZ2 n (flipAt j u) - s.coset.out ∉ s.subspace := by
        change boolVecEquivZ2 n (flipAt j u) - v0 ∉ W; rw [hflip]; exact hnot_flip
      rw [stabVec_apply_pos s u hxW, stabVec_apply_neg s (flipAt j u) hflip_nmem]
      simp only [hxW', ↓reduceDIte, add_zero]
      have hcoeff0 : coeffE ⟨x - v0, hxW'⟩ = 0 := by simp [coeffE, hxW]
      have hproj0 : projW ⟨x - v0, hxW'⟩ = ⟨x - v0, hxW⟩ := by
        ext i; simp [projW, hcoeff0]
      have hphi'_val : φ'.toFun ⟨x - v0, hxW'⟩ =
          φ.toFun ⟨x - v0, hxW⟩ + z2Double ((x - v0) j) := by
        simp [φ', hcoeff0, hproj0]
      rw [hphi'_val, ← mul_assoc γ, hcancel]
      have hxj : z2Double (x j) = z2Double (v0 j) + z2Double ((x - v0) j) := by
        have hx : x j = v0 j + (x - v0) j := by simp [Pi.sub_apply]
        rw [hx, z2Double_add]
      calc
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (iPow (z2Double (x j)) *
              ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun ⟨x - v0, hxW⟩)))
            = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ)) *
                iPow (z2Double (v0 j) + (φ.toFun ⟨x - v0, hxW⟩ + z2Double ((x - v0) j))) := by
          rw [hxj, iPow_add, iPow_add, iPow_add]; ring
        _ = iPow (z2Double (v0 j)) *
              ((((Real.sqrt (Nat.card W'))⁻¹ : ℝ) : ℂ) *
                iPow (φ.toFun ⟨x - v0, hxW⟩ + z2Double ((x - v0) j))) := by
          rw [hsqrt_rel, iPow_add]; ring
    · by_cases hxflip : (x - v0) + ej ∈ W
      · have hxW' : x - v0 ∈ W' := by
          have : x - v0 = ((x - v0) + ej) + ej := by rw [add_assoc, he2, add_zero]
          rw [this]
          exact Submodule.add_mem _ (Submodule.mem_sup_left hxflip)
            (Submodule.mem_sup_right (Submodule.subset_span rfl))
        have hflip_mem : boolVecEquivZ2 n (flipAt j u) - s.coset.out ∈ s.subspace := by
          change boolVecEquivZ2 n (flipAt j u) - v0 ∈ W; rw [hflip]; exact hxflip
        rw [stabVec_apply_neg s u hxW, stabVec_apply_pos s (flipAt j u) hflip_mem]
        simp only [hxW', ↓reduceDIte, mul_zero, zero_add]
        have hsub_eq : (⟨boolVecEquivZ2 n (flipAt j u) - s.coset.out, hflip_mem⟩ : W) =
            ⟨(x - v0) + ej, hxflip⟩ := Subtype.ext hflip
        change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) *
              iPow (φ.toFun ⟨boolVecEquivZ2 n (flipAt j u) - s.coset.out, hflip_mem⟩)) = _
        rw [hsub_eq]
        have hcoeff1 : coeffE ⟨x - v0, hxW'⟩ = 1 := by simp [coeffE, hxW]
        have hproj1 : projW ⟨x - v0, hxW'⟩ = ⟨(x - v0) + ej, hxflip⟩ := by
          ext i; simp [projW, hcoeff1]
        have hphi'_val : φ'.toFun ⟨x - v0, hxW'⟩ =
            φ.toFun ⟨(x - v0) + ej, hxflip⟩ + z2Double (v0 j) := by
          simp only [φ', QuadPhase.add_toFun, QuadPhase.comap_toFun, QuadPhase.ofLinearDouble_toFun,
            QuadPhase.ofBilinDouble_toFun, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.comp_apply, coordLin_apply, smul_eq_mul, hcoeff1, hproj1, mul_one, one_mul]
          rw [z2Double_add, add_assoc (φ.toFun _), add_assoc (z2Double (v0 j))]
          have h2a : z2Double (((x - v0) + ej) j) + z2Double (((x - v0) + ej) j) = 0 := by
            rw [← z2Double_add, zmod2_add_self, z2Double_zero]
          rw [h2a, add_zero]
        rw [hphi'_val, ← mul_assoc γ, hcancel]
        have h2v0 : z2Double (v0 j) + z2Double (v0 j) = 0 := by
          rw [← z2Double_add, zmod2_add_self, z2Double_zero]
        calc
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              ((((Real.sqrt (Nat.card W))⁻¹ : ℝ) : ℂ) * iPow (φ.toFun ⟨(x - v0) + ej, hxflip⟩))
              = (((Real.sqrt (Nat.card W'))⁻¹ : ℝ) : ℂ) *
                  iPow (φ.toFun ⟨(x - v0) + ej, hxflip⟩ + (z2Double (v0 j) + z2Double (v0 j))) := by
            rw [← mul_assoc, hsqrt_rel, h2v0, add_zero]
          _ = iPow (z2Double (v0 j)) *
                ((((Real.sqrt (Nat.card W'))⁻¹ : ℝ) : ℂ) *
                  iPow (φ.toFun ⟨(x - v0) + ej, hxflip⟩ + z2Double (v0 j))) := by
            simp only [iPow_add]; ring
      · have hnotW' : x - v0 ∉ W' := fun h => by
          rcases hdecomp ⟨x - v0, h⟩ with h1 | h2
          · exact hxW h1
          · exact hxflip h2
        have hflip_nmem : boolVecEquivZ2 n (flipAt j u) - s.coset.out ∉ s.subspace := by
          change boolVecEquivZ2 n (flipAt j u) - v0 ∉ W; rw [hflip]; exact hxflip
        rw [stabVec_apply_neg s u hxW, stabVec_apply_neg s (flipAt j u) hflip_nmem]
        simp only [hnotW', ↓reduceDIte]
        ring

/-- Permutation of `StabState n` induced by `H_j`. -/
noncomputable def permH {n : ℕ} (j : Fin n) : Equiv.Perm (StabState n) where
  toFun := applyH j
  invFun := applyH j
  left_inv s := StabState.proj_injective <| by
    calc
      (applyH j (applyH j s)).proj
          = cliffH j * (cliffH j * s.proj * (cliffH j)ᴴ) * (cliffH j)ᴴ := by
        rw [cliffH_conj_proj, cliffH_conj_proj]
      _ = (cliffH j * cliffH j) * s.proj * (cliffH j * cliffH j)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = s.proj := by rw [cliffH_mul_self, conjTranspose_one, one_mul, mul_one]
  right_inv s := StabState.proj_injective <| by
    calc
      (applyH j (applyH j s)).proj
          = cliffH j * (cliffH j * s.proj * (cliffH j)ᴴ) * (cliffH j)ᴴ := by
        rw [cliffH_conj_proj, cliffH_conj_proj]
      _ = (cliffH j * cliffH j) * s.proj * (cliffH j * cliffH j)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = s.proj := by rw [cliffH_mul_self, conjTranspose_one, one_mul, mul_one]

@[simp] theorem permH_apply {n : ℕ} (j : Fin n) (s : StabState n) :
    permH j s = applyH j s := by rfl

end Papers.arxiv_2410_11957
