module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Karnamohit
   Ranka, Christine M. Isborn, "Incorporating memory into propagation of 1-electron reduced
   density matrices", arXiv:2403.15596, https://arxiv.org/abs/2403.15596, DOI:
   https://doi.org/10.1063/5.0223327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2403_15596.LinearDelay

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.RCLike.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Mori–Zwanzig Memory Decomposition and Continuous-Time Delay Generalization

This module formalizes the partially observed linear systems / Mori–Zwanzig comparison (Section 2.2)
and the continuous-time linear delay differential generalization (Appendix D) from
`mainREVISED.tex` (Harish S. Bhat, Hardeep Bassi, Karnamohit Ranka,
and Christine M. Isborn, *Incorporating Memory into Propagation of 1-Electron Reduced Density
Matrices*, `arXiv:2403.15596v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_15596.exists_complRows_rank_eq`
- `Papers.arxiv_2403_15596.moriZwanzigMatrix`,
  `Papers.arxiv_2403_15596.moriZwanzigB11`,
  `Papers.arxiv_2403_15596.moriZwanzigB12`,
  `Papers.arxiv_2403_15596.moriZwanzigB21`,
  `Papers.arxiv_2403_15596.moriZwanzigB22`
- `Papers.arxiv_2403_15596.moriZwanzig_memory_eq`,
  `Papers.arxiv_2403_15596.moriZwanzig_eigenvalue_norm_eq_one`,
  `Papers.arxiv_2403_15596.moriZwanzig_witness_nondecay_and_delay_exact`
- `Papers.arxiv_2403_15596.cont_state_eq_fundamental_mulVec`,
  `Papers.arxiv_2403_15596.contTransitionMatrix`,
  `Papers.arxiv_2403_15596.contDelayObsVec`,
  `Papers.arxiv_2403_15596.contDelaySysMatrix`,
  `Papers.arxiv_2403_15596.hasDerivAt_cont_delay_propagation`

## Source correspondence

- `\label{sect:pols}`, `\label{eqn:ourMZ}`:
  `Papers.arxiv_2403_15596.exists_complRows_rank_eq`,
  `Papers.arxiv_2403_15596.moriZwanzigMatrix`,
  `Papers.arxiv_2403_15596.moriZwanzigB11`,
  `Papers.arxiv_2403_15596.moriZwanzigB12`,
  `Papers.arxiv_2403_15596.moriZwanzigB21`,
  `Papers.arxiv_2403_15596.moriZwanzigB22`,
  `Papers.arxiv_2403_15596.moriZwanzig_memory_eq`,
  `Papers.arxiv_2403_15596.moriZwanzig_eigenvalue_norm_eq_one`,
  `Papers.arxiv_2403_15596.moriZwanzig_witness_nondecay_and_delay_exact`.
- `\label{sect:continuoustime}`, `\label{eqn:contmls}`:
  `Papers.arxiv_2403_15596.cont_state_eq_fundamental_mulVec`,
  `Papers.arxiv_2403_15596.contTransitionMatrix`,
  `Papers.arxiv_2403_15596.cont_state_eq_contTransitionMatrix_mulVec_sub`,
  `Papers.arxiv_2403_15596.contTransitionMatrix_inv_sub`,
  `Papers.arxiv_2403_15596.cont_state_sub_eq_contTransitionMatrix_mulVec`,
  `Papers.arxiv_2403_15596.cont_obs_sub_eq_mul_contTransitionMatrix_mulVec`,
  `Papers.arxiv_2403_15596.contDelayObsVec`,
  `Papers.arxiv_2403_15596.contDelaySysMatrix`,
  `Papers.arxiv_2403_15596.contDelayObsVec_eq_contDelaySysMatrix_mulVec`,
  `Papers.arxiv_2403_15596.hasDerivAt_cont_delay_propagation`.
-/

public section

open scoped Matrix ComplexOrder Matrix.Norms.Elementwise

namespace Papers.arxiv_2403_15596

/-! ### Partially observed linear systems and Mori–Zwanzig memory decomposition -/

section BasisCompletion

/-- **Row-basis completion for full-row-rank observation matrices.** Given `m ≤ n` and
`R : Matrix (Fin m) (Fin n) ℂ` of full row rank `R.rank = m`, there exists a complementary
`(n - m) × n` matrix `Rtilde` such that the vertically stacked matrix
`Matrix.of (Sum.elim R Rtilde) : Matrix (Fin m ⊕ Fin (n - m)) (Fin n) ℂ` has rank `n`, induces a
bijective linear operator `mulVec`, and admits a two-sided matrix inverse. -/
theorem exists_complRows_rank_eq {m n : ℕ} (hm : m ≤ n) (R : Matrix (Fin m) (Fin n) ℂ)
    (hR : R.rank = m) :
    ∃ Rtilde : Matrix (Fin (n - m)) (Fin n) ℂ,
      (Matrix.of (Sum.elim R Rtilde)).rank = n ∧
      Function.Bijective (Matrix.of (Sum.elim R Rtilde)).mulVec ∧
      ∃ RfullInv : Matrix (Fin n) (Fin m ⊕ Fin (n - m)) ℂ,
        Matrix.of (Sum.elim R Rtilde) * RfullInv = 1 ∧
        RfullInv * Matrix.of (Sum.elim R Rtilde) = 1 := by
  let S : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (Set.range R.row)
  have hSfin : Module.finrank ℂ S = m := by
    change Module.finrank ℂ (Submodule.span ℂ (Set.range R.row)) = m
    rw [← Matrix.rank_eq_finrank_span_row, hR]
  obtain ⟨T, hCompl⟩ := Submodule.exists_isCompl S
  have hST : Module.finrank ℂ S + Module.finrank ℂ T = n := by
    simpa only [Module.finrank_fin_fun] using Submodule.finrank_add_eq_of_isCompl hCompl
  have hTfin : Module.finrank ℂ T = n - m := by omega
  let b : Module.Basis (Fin (n - m)) ℂ T := Module.finBasisOfFinrankEq ℂ T hTfin
  let Rtilde : Matrix (Fin (n - m)) (Fin n) ℂ := Matrix.of fun i j ↦ (b i : Fin n → ℂ) j
  let Rfull : Matrix (Fin m ⊕ Fin (n - m)) (Fin n) ℂ := Matrix.of (Sum.elim R Rtilde)
  have hrange : Set.range Rfull.row =
      Set.range R.row ∪ Set.range (fun i : Fin (n - m) ↦ (b i : Fin n → ℂ)) := by
    ext v
    simp only [Set.mem_range, Sum.exists, Set.mem_union]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, hi⟩) (fun ⟨i, hi⟩ ↦ Or.inr ⟨i, hi⟩),
      fun h ↦ h.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, hi⟩) (fun ⟨i, hi⟩ ↦ Or.inr ⟨i, hi⟩)⟩
  have hspanT : Submodule.span ℂ (Set.range (fun i : Fin (n - m) ↦ (b i : Fin n → ℂ))) = T := by
    have hmap : Set.range (fun i : Fin (n - m) ↦ (b i : Fin n → ℂ)) =
        T.subtype '' Set.range b := by
      ext v
      simp only [Set.mem_range, Set.mem_image, Submodule.coe_subtype]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨b i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hv⟩ ↦ ⟨i, hv⟩⟩
    rw [hmap, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspanFull : Submodule.span ℂ (Set.range Rfull.row) = ⊤ := by
    rw [hrange, Submodule.span_union, hspanT]
    exact hCompl.sup_eq_top
  have hrankFull : Rfull.rank = n := by
    rw [Matrix.rank_eq_finrank_span_row, hspanFull, finrank_top, Module.finrank_fin_fun]
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  let Msq : Matrix (Fin n) (Fin n) ℂ := Rfull.submatrix e.symm (Equiv.refl (Fin n))
  have hrankSq : Msq.rank = Fintype.card (Fin n) := by
    rw [Rfull.rank_submatrix e.symm (Equiv.refl (Fin n)), hrankFull, Fintype.card_fin]
  have hInjSq : Function.Injective Msq.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective Msq).mp hrankSq
  have hUnitSq : IsUnit Msq.det :=
    (Matrix.isUnit_iff_isUnit_det Msq).mp (Matrix.mulVec_injective_iff_isUnit.mp hInjSq)
  let RfullInv : Matrix (Fin n) (Fin m ⊕ Fin (n - m)) ℂ := Msq⁻¹.submatrix id e
  have hRight : Rfull * RfullInv = 1 := by
    have h1 : Msq * Msq⁻¹ = 1 := Msq.mul_nonsing_inv hUnitSq
    ext i j
    have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X (e i) (e j)) h1
    simpa only [Msq, RfullInv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.refl_apply,
      Equiv.symm_apply_apply, Matrix.one_apply, e.apply_eq_iff_eq] using hij
  have hLeft : RfullInv * Rfull = 1 := by
    have h2 : Msq⁻¹ * Msq = 1 := Msq.nonsing_inv_mul hUnitSq
    ext i j
    have hij := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X i j) h2
    simp only [Msq, RfullInv, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Equiv.refl_apply,
      Matrix.one_apply] at hij ⊢
    rw [← e.sum_comp] at hij
    simpa only [Equiv.symm_apply_apply] using hij
  have hBij : Function.Bijective Rfull.mulVec := by
    refine ⟨fun u v huv ↦ ?_, fun w ↦ ⟨RfullInv *ᵥ w, ?_⟩⟩
    · calc u = (RfullInv * Rfull) *ᵥ u := by rw [hLeft, Matrix.one_mulVec]
        _ = RfullInv *ᵥ (Rfull *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = RfullInv *ᵥ (Rfull *ᵥ v) := by rw [huv]
        _ = (RfullInv * Rfull) *ᵥ v := Matrix.mulVec_mulVec _ _ _
        _ = v := by rw [hLeft, Matrix.one_mulVec]
    · rw [Matrix.mulVec_mulVec, hRight, Matrix.one_mulVec]
  exact ⟨Rtilde, hrankFull, hBij, RfullInv, hRight, hLeft⟩

end BasisCompletion

section MoriZwanzig

variable {mIdx mComplIdx nIdx : Type*} [Fintype nIdx]

/-- Conjugated propagator `B = Rfull * A * RfullInv` in the completed `(y, ytilde)` coordinates,
where `Rfull = Matrix.of (Sum.elim R Rtilde)`. -/
def moriZwanzigMatrix (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    Matrix (mIdx ⊕ mComplIdx) (mIdx ⊕ mComplIdx) ℂ :=
  Matrix.of (Sum.elim R Rtilde) * A * RfullInv

theorem moriZwanzigMatrix_def (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    moriZwanzigMatrix R Rtilde RfullInv A = Matrix.of (Sum.elim R Rtilde) * A * RfullInv := by rfl

/-- Upper-left Markovian block `B₁₁ : Matrix mIdx mIdx ℂ` of `moriZwanzigMatrix`. -/
def moriZwanzigB11 (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    Matrix mIdx mIdx ℂ := (moriZwanzigMatrix R Rtilde RfullInv A).toBlocks₁₁

theorem moriZwanzigB11_def (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    moriZwanzigB11 R Rtilde RfullInv A =
      (moriZwanzigMatrix R Rtilde RfullInv A).toBlocks₁₁ := by rfl

/-- Upper-right coupling block `B₁₂ : Matrix mIdx mComplIdx ℂ` of `moriZwanzigMatrix`. -/
def moriZwanzigB12 (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    Matrix mIdx mComplIdx ℂ := (moriZwanzigMatrix R Rtilde RfullInv A).toBlocks₁₂

theorem moriZwanzigB12_def (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    moriZwanzigB12 R Rtilde RfullInv A =
      (moriZwanzigMatrix R Rtilde RfullInv A).toBlocks₁₂ := by rfl

/-- Lower-left coupling block `B₂₁ : Matrix mComplIdx mIdx ℂ` of `moriZwanzigMatrix`. -/
def moriZwanzigB21 (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    Matrix mComplIdx mIdx ℂ := (moriZwanzigMatrix R Rtilde RfullInv A).toBlocks₂₁

theorem moriZwanzigB21_def (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    moriZwanzigB21 R Rtilde RfullInv A =
      (moriZwanzigMatrix R Rtilde RfullInv A).toBlocks₂₁ := by rfl

/-- Lower-right orthogonal-dynamics block `B₂₂ : Matrix mComplIdx mComplIdx ℂ` of
`moriZwanzigMatrix`. -/
def moriZwanzigB22 (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    Matrix mComplIdx mComplIdx ℂ := (moriZwanzigMatrix R Rtilde RfullInv A).toBlocks₂₂

theorem moriZwanzigB22_def (R : Matrix mIdx nIdx ℂ) (Rtilde : Matrix mComplIdx nIdx ℂ)
    (RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ) (A : Matrix nIdx nIdx ℂ) :
    moriZwanzigB22 R Rtilde RfullInv A =
      (moriZwanzigMatrix R Rtilde RfullInv A).toBlocks₂₂ := by rfl

variable [Fintype mIdx] [Fintype mComplIdx]

private lemma mulVec_finset_sum {rIdx cIdx ι : Type*} [Fintype cIdx]
    (M : Matrix rIdx cIdx ℂ) (S : Finset ι) (f : ι → cIdx → ℂ) :
    M *ᵥ ∑ s ∈ S, f s = ∑ s ∈ S, M *ᵥ f s := by
  simp only [← Matrix.mulVecLin_apply, map_sum]

private lemma fromBlocks_mulVec_sum_elim
    (B₁₁ : Matrix mIdx mIdx ℂ) (B₁₂ : Matrix mIdx mComplIdx ℂ)
    (B₂₁ : Matrix mComplIdx mIdx ℂ) (B₂₂ : Matrix mComplIdx mComplIdx ℂ)
    (u : mIdx → ℂ) (v : mComplIdx → ℂ) :
    Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ *ᵥ Sum.elim u v =
      Sum.elim (B₁₁ *ᵥ u + B₁₂ *ᵥ v) (B₂₁ *ᵥ u + B₂₂ *ᵥ v) := by
  ext idx
  cases idx <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **Exact discrete Mori–Zwanzig memory equation.** For a time-independent linear system
`z (s + 1) = A *ᵥ z s` with observed component `y s = R *ᵥ z s`, complementary initial coordinate
`ytilde0 = Rtilde *ᵥ z 0`, and left-inverse `RfullInv * Matrix.of (Sum.elim R Rtilde) = 1`, the
observed trajectory satisfies
`y (t + 1) = B₁₁ *ᵥ y t + (∑ s ∈ Finset.range t, (B₁₂ * B₂₂ ^ s * B₂₁) *ᵥ y (t - 1 - s)) +`
`(B₁₂ * B₂₂ ^ t) *ᵥ ytilde0` for every `t : ℕ`. -/
theorem moriZwanzig_memory_eq [DecidableEq mComplIdx] [DecidableEq nIdx]
    {R : Matrix mIdx nIdx ℂ} {Rtilde : Matrix mComplIdx nIdx ℂ}
    {RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ} {A : Matrix nIdx nIdx ℂ}
    {z : ℕ → nIdx → ℂ} {y : ℕ → mIdx → ℂ} {ytilde0 : mComplIdx → ℂ}
    (hLeftInv : RfullInv * Matrix.of (Sum.elim R Rtilde) = 1)
    (hz : ∀ s, z (s + 1) = A *ᵥ z s) (hy : ∀ s, y s = R *ᵥ z s)
    (hytilde0 : ytilde0 = Rtilde *ᵥ z 0) (t : ℕ) :
    let B₁₁ := moriZwanzigB11 R Rtilde RfullInv A
    let B₁₂ := moriZwanzigB12 R Rtilde RfullInv A
    let B₂₁ := moriZwanzigB21 R Rtilde RfullInv A
    let B₂₂ := moriZwanzigB22 R Rtilde RfullInv A
    y (t + 1) = B₁₁ *ᵥ y t + (∑ s ∈ Finset.range t, (B₁₂ * B₂₂ ^ s * B₂₁) *ᵥ y (t - 1 - s)) +
      (B₁₂ * B₂₂ ^ t) *ᵥ ytilde0 := by
  intro B₁₁ B₁₂ B₂₁ B₂₂
  let Rfull : Matrix (mIdx ⊕ mComplIdx) nIdx ℂ := Matrix.of (Sum.elim R Rtilde)
  let ytilde : ℕ → mComplIdx → ℂ := fun s ↦ Rtilde *ᵥ z s
  have hStack (s : ℕ) : Sum.elim (y s) (ytilde s) = Rfull *ᵥ z s := by
    ext idx
    cases idx with
    | inl i => simp [Rfull, hy s, Matrix.mulVec, dotProduct, Sum.elim]
    | inr j => simp [Rfull, ytilde, Matrix.mulVec, dotProduct, Sum.elim]
  have hBlockStep (s : ℕ) :
      Sum.elim (y (s + 1)) (ytilde (s + 1)) =
        Sum.elim (B₁₁ *ᵥ y s + B₁₂ *ᵥ ytilde s) (B₂₁ *ᵥ y s + B₂₂ *ᵥ ytilde s) := by
    calc Sum.elim (y (s + 1)) (ytilde (s + 1))
        = Rfull *ᵥ z (s + 1) := hStack (s + 1)
      _ = Rfull *ᵥ (A *ᵥ ((1 : Matrix nIdx nIdx ℂ) *ᵥ z s)) := by rw [Matrix.one_mulVec, hz s]
      _ = Rfull *ᵥ (A *ᵥ ((RfullInv * Rfull) *ᵥ z s)) := by rw [hLeftInv]
      _ = Rfull *ᵥ (A *ᵥ (RfullInv *ᵥ (Rfull *ᵥ z s))) := by rw [← Matrix.mulVec_mulVec]
      _ = Rfull *ᵥ (A *ᵥ (RfullInv *ᵥ Sum.elim (y s) (ytilde s))) := by rw [← hStack s]
      _ = moriZwanzigMatrix R Rtilde RfullInv A *ᵥ Sum.elim (y s) (ytilde s) := by
          simp only [Rfull, moriZwanzigMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ *ᵥ Sum.elim (y s) (ytilde s) := by
          dsimp only [B₁₁, B₁₂, B₂₁, B₂₂, moriZwanzigB11, moriZwanzigB12, moriZwanzigB21,
            moriZwanzigB22]
          rw [Matrix.fromBlocks_toBlocks]
      _ = Sum.elim (B₁₁ *ᵥ y s + B₁₂ *ᵥ ytilde s) (B₂₁ *ᵥ y s + B₂₂ *ᵥ ytilde s) :=
          fromBlocks_mulVec_sum_elim B₁₁ B₁₂ B₂₁ B₂₂ (y s) (ytilde s)
  have hyStep (s : ℕ) : y (s + 1) = B₁₁ *ᵥ y s + B₁₂ *ᵥ ytilde s :=
    funext fun i ↦ congrFun (hBlockStep s) (Sum.inl i)
  have hytildeStep (s : ℕ) : ytilde (s + 1) = B₂₁ *ᵥ y s + B₂₂ *ᵥ ytilde s :=
    funext fun j ↦ congrFun (hBlockStep s) (Sum.inr j)
  have hytildeClosed (m : ℕ) :
      ytilde m =
        (∑ s ∈ Finset.range m, (B₂₂ ^ s * B₂₁) *ᵥ y (m - 1 - s)) + B₂₂ ^ m *ᵥ ytilde0 := by
    induction m with
    | zero => simp [ytilde, hytilde0]
    | succ m ih =>
      rw [hytildeStep m, ih, Matrix.mulVec_add, mulVec_finset_sum]
      have hpow0 : B₂₂ *ᵥ (B₂₂ ^ m *ᵥ ytilde0) = B₂₂ ^ (m + 1) *ᵥ ytilde0 := by
        rw [Matrix.mulVec_mulVec, ← pow_succ']
      have hsum :
          B₂₁ *ᵥ y m + ∑ x ∈ Finset.range m, B₂₂ *ᵥ ((B₂₂ ^ x * B₂₁) *ᵥ y (m - 1 - x)) =
            ∑ s ∈ Finset.range (m + 1), (B₂₂ ^ s * B₂₁) *ᵥ y (m + 1 - 1 - s) := by
        rw [Finset.sum_range_succ', pow_zero, Matrix.one_mul, Nat.add_sub_cancel, Nat.sub_zero,
          add_comm]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hidx : m - 1 - s = m - (s + 1) := by omega
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', hidx]
      rw [← add_assoc, hsum, hpow0]
  rw [hyStep t, hytildeClosed t, Matrix.mulVec_add, mulVec_finset_sum, ← add_assoc]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · rw [Matrix.mulVec_mulVec]

/-- **Unit-modulus eigenvalues of the Mori–Zwanzig propagator.** When `A` is unitary and
`Rfull = Matrix.of (Sum.elim R Rtilde)` has two-sided inverse `RfullInv`, every eigenvalue `μ : ℂ`
of `B = moriZwanzigMatrix R Rtilde RfullInv A` satisfies `‖μ‖ = 1`. -/
theorem moriZwanzig_eigenvalue_norm_eq_one [DecidableEq (mIdx ⊕ mComplIdx)] [DecidableEq nIdx]
    {R : Matrix mIdx nIdx ℂ} {Rtilde : Matrix mComplIdx nIdx ℂ}
    {RfullInv : Matrix nIdx (mIdx ⊕ mComplIdx) ℂ} {A : Matrix nIdx nIdx ℂ}
    (hA : A ∈ Matrix.unitaryGroup nIdx ℂ)
    (hRightInv : Matrix.of (Sum.elim R Rtilde) * RfullInv = 1)
    (hLeftInv : RfullInv * Matrix.of (Sum.elim R Rtilde) = 1)
    {μ : ℂ} {v : mIdx ⊕ mComplIdx → ℂ} (hv : v ≠ 0)
    (heig : moriZwanzigMatrix R Rtilde RfullInv A *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  let w : nIdx → ℂ := RfullInv *ᵥ v
  have hw0 : w ≠ 0 := fun hw ↦ hv <| by
    calc v = (1 : Matrix (mIdx ⊕ mComplIdx) (mIdx ⊕ mComplIdx) ℂ) *ᵥ v :=
          (Matrix.one_mulVec v).symm
      _ = (Matrix.of (Sum.elim R Rtilde) * RfullInv) *ᵥ v := by rw [hRightInv]
      _ = Matrix.of (Sum.elim R Rtilde) *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw, Matrix.mulVec_zero]
  have hAw : A *ᵥ w = μ • w := by
    calc A *ᵥ w = (1 : Matrix nIdx nIdx ℂ) *ᵥ (A *ᵥ (RfullInv *ᵥ v)) := (Matrix.one_mulVec _).symm
      _ = (RfullInv * Matrix.of (Sum.elim R Rtilde)) *ᵥ (A *ᵥ (RfullInv *ᵥ v)) := by rw [hLeftInv]
      _ = RfullInv *ᵥ (moriZwanzigMatrix R Rtilde RfullInv A *ᵥ v) := by
          simp only [moriZwanzigMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = RfullInv *ᵥ (μ • v) := by rw [heig]
      _ = μ • w := Matrix.mulVec_smul RfullInv μ v
  have hU : Aᴴ * A = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hA)
  have hdot1 : star (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = star w ⬝ᵥ w := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  have hdot2 : star (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = (star μ * μ) * (star w ⬝ᵥ w) := by
    rw [hAw, dotProduct_smul]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, star_mul', smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hwnorm : star w ⬝ᵥ w ≠ 0 := by
    intro hzero
    apply hw0
    ext i
    have hre0 : ∑ j : nIdx, ‖w j‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re hzero
      simpa only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self,
        Complex.zero_re] using hre
    have hi0 : ‖w i‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖w j‖)).mp hre0 i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi0)
  have hμ1 : star μ * μ = 1 := mul_right_cancel₀ hwnorm (by rw [← hdot2, hdot1, one_mul])
  have hsq : ‖μ‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hμ1
    rwa [re_star_mul_self, Complex.one_re] at hre
  nlinarith [norm_nonneg μ]

end MoriZwanzig

section MoriZwanzigWitness

/-- Explicit `2 × 2` diagonal unitary propagator `diag(1, -1)` witnessing non-decay of the
Mori–Zwanzig closure term alongside exact `l = 1` linear time-delay closure. -/
def moriZwanzigWitnessA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 1, 1 => -1 | _, _ => 0

/-- Explicit `1 × 2` full-row-rank observation matrix `R = [1, 1]`. -/
def moriZwanzigWitnessR : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1

/-- Explicit `1 × 2` complementary row `Rtilde = [0, 1]`. -/
def moriZwanzigWitnessRtilde : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ j ↦ match j with | 0 => 0 | 1 => 1

/-- Explicit two-sided inverse `[[1, -1], [0, 1]]` of the stacked witness matrix. -/
def moriZwanzigWitnessRfullInv : Matrix (Fin 2) (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.of fun i col ↦
    match i, col with
    | 0, Sum.inl _ => 1 | 0, Sum.inr _ => -1 | 1, Sum.inl _ => 0 | 1, Sum.inr _ => 1

/-- Explicit initial state `z₀ = [0, 1]ᵀ` for the non-decay witness. -/
def moriZwanzigWitnessZ0 : Fin 2 → ℂ | 0 => 0 | 1 => 1

private lemma moriZwanzigWitnessA_mem_unitaryGroup :
    moriZwanzigWitnessA ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [moriZwanzigWitnessA, Matrix.mul_apply, Fin.sum_univ_two]

private lemma moriZwanzigWitnessR_rank : moriZwanzigWitnessR.rank = 1 := by
  refine le_antisymm ?_ ?_
  · simpa only [Fintype.card_fin] using moriZwanzigWitnessR.rank_le_card_height
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Function.Embedding.refl (Fin 1), ⟨![0], fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
    simp [moriZwanzigWitnessR]

private lemma moriZwanzigWitnessRfull_mul_inv :
    Matrix.of (Sum.elim moriZwanzigWitnessR moriZwanzigWitnessRtilde) *
      moriZwanzigWitnessRfullInv = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Sum.elim] <;>
    simp [moriZwanzigWitnessR, moriZwanzigWitnessRtilde, moriZwanzigWitnessRfullInv]

private lemma moriZwanzigWitnessRfullInv_mul :
    moriZwanzigWitnessRfullInv *
      Matrix.of (Sum.elim moriZwanzigWitnessR moriZwanzigWitnessRtilde) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim] <;>
    simp [moriZwanzigWitnessR, moriZwanzigWitnessRtilde, moriZwanzigWitnessRfullInv]

private lemma moriZwanzigWitnessB22_pow (t : ℕ) :
    moriZwanzigB22 moriZwanzigWitnessR moriZwanzigWitnessRtilde
        moriZwanzigWitnessRfullInv moriZwanzigWitnessA ^ t =
      Matrix.of fun _ _ ↦ (-1 : ℂ) ^ t := by
  have hB22 :
      moriZwanzigB22 moriZwanzigWitnessR moriZwanzigWitnessRtilde
          moriZwanzigWitnessRfullInv moriZwanzigWitnessA = Matrix.of fun _ _ ↦ (-1 : ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [moriZwanzigB22, moriZwanzigMatrix, Matrix.toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_two,
      Sum.elim, moriZwanzigWitnessRtilde, moriZwanzigWitnessRfullInv, moriZwanzigWitnessA]
  rw [hB22]
  induction t with
  | zero =>
    ext i j
    fin_cases i
    fin_cases j
    simp
  | succ t ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, pow_succ]

private lemma moriZwanzigWitness_closure_apply (t : ℕ) :
    ((moriZwanzigB12 moriZwanzigWitnessR moriZwanzigWitnessRtilde
          moriZwanzigWitnessRfullInv moriZwanzigWitnessA *
        moriZwanzigB22 moriZwanzigWitnessR moriZwanzigWitnessRtilde
          moriZwanzigWitnessRfullInv moriZwanzigWitnessA ^ t) *ᵥ
      (moriZwanzigWitnessRtilde *ᵥ moriZwanzigWitnessZ0)) 0 = -2 * (-1 : ℂ) ^ t := by
  have hB12 :
      moriZwanzigB12 moriZwanzigWitnessR moriZwanzigWitnessRtilde
          moriZwanzigWitnessRfullInv moriZwanzigWitnessA = Matrix.of fun _ _ ↦ (-2 : ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [moriZwanzigB12, moriZwanzigMatrix, Matrix.toBlocks₁₂, Matrix.mul_apply, Fin.sum_univ_two,
      Sum.elim, moriZwanzigWitnessR, moriZwanzigWitnessRfullInv, moriZwanzigWitnessA]
    norm_num
  rw [hB12, moriZwanzigWitnessB22_pow t]
  simp [moriZwanzigWitnessRtilde, moriZwanzigWitnessZ0, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_two]

private lemma moriZwanzigWitness_delaySysMatrix_rank (t : ℕ) :
    (delaySysMatrix moriZwanzigWitnessR (fun _ ↦ moriZwanzigWitnessA) 1 1 t).rank =
      Fintype.card (Fin 2) := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  intro u v huv
  have h0 := congrFun huv (0, 0)
  have h1 := congrFun huv (1, 0)
  simp only [Matrix.mulVec, dotProduct, delaySysMatrix_apply, Fin.val_zero, zero_mul,
    backwardUnitaryProd_zero, moriZwanzigWitnessR, Matrix.of_apply, one_mul,
    Fin.sum_univ_two, Fin.val_one, backwardUnitaryProd_one, Matrix.mul_apply,
    Matrix.conjTranspose_apply, moriZwanzigWitnessA] at h0 h1
  norm_num at h0 h1
  ext i
  fin_cases i
  · change u 0 = v 0
    linear_combination (h0 + h1) / 2
  · change u 1 = v 1
    linear_combination (h0 - h1) / 2

/-- **Concrete Mori–Zwanzig non-decay witness contrasted with exact `l = 1` delay closure.**
For `moriZwanzigWitnessA`, `moriZwanzigWitnessR`, `moriZwanzigWitnessRtilde`, and
`moriZwanzigWitnessZ0`, the Mori–Zwanzig closure term has constant norm `2` and does not tend to
`0` as `t → ∞`, whereas for all `t ≥ 1` the `l = 1`, `k = 1` delay matrix has full rank `2` and
`delayPropagator` reproduces `y (t + 1)` exactly with zero closure term. -/
theorem moriZwanzig_witness_nondecay_and_delay_exact :
    let A := moriZwanzigWitnessA
    let R := moriZwanzigWitnessR
    let Rtilde := moriZwanzigWitnessRtilde
    let RfullInv := moriZwanzigWitnessRfullInv
    let z₀ := moriZwanzigWitnessZ0
    let z : ℕ → Fin 2 → ℂ := fun t ↦ (A ^ t) *ᵥ z₀
    let y : ℕ → Fin 1 → ℂ := fun t ↦ R *ᵥ z t
    let B₁₂ := moriZwanzigB12 R Rtilde RfullInv A
    let B₂₂ := moriZwanzigB22 R Rtilde RfullInv A
    A ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      R.rank = 1 ∧
      Matrix.of (Sum.elim R Rtilde) * RfullInv = 1 ∧
      RfullInv * Matrix.of (Sum.elim R Rtilde) = 1 ∧
      ¬ Filter.Tendsto (fun t : ℕ ↦ (B₁₂ * B₂₂ ^ t) *ᵥ (Rtilde *ᵥ z₀)) Filter.atTop (nhds 0) ∧
      ∀ t : ℕ, 1 ≤ t →
        (delaySysMatrix R (fun _ ↦ A) 1 1 t).rank = Fintype.card (Fin 2) ∧
        y (t + 1) = delayPropagator R (fun _ ↦ A) 1 1 t *ᵥ delayObsVec y 1 1 t := by
  intro A R Rtilde RfullInv z₀ z y B₁₂ B₂₂
  refine ⟨moriZwanzigWitnessA_mem_unitaryGroup, moriZwanzigWitnessR_rank,
    moriZwanzigWitnessRfull_mul_inv, moriZwanzigWitnessRfullInv_mul, ?_, ?_⟩
  · intro hTendsto
    have h0 : Filter.Tendsto (fun t : ℕ ↦ ((B₁₂ * B₂₂ ^ t) *ᵥ (Rtilde *ᵥ z₀)) 0)
        Filter.atTop (nhds 0) := (continuous_apply 0).continuousAt.tendsto.comp hTendsto
    have hnorm : Filter.Tendsto (fun t : ℕ ↦ ‖((B₁₂ * B₂₂ ^ t) *ᵥ (Rtilde *ᵥ z₀)) 0‖)
        Filter.atTop (nhds ‖(0 : ℂ)‖) := Filter.Tendsto.norm h0
    have hconst : (fun t : ℕ ↦ ‖((B₁₂ * B₂₂ ^ t) *ᵥ (Rtilde *ᵥ z₀)) 0‖) = fun _ ↦ (2 : ℝ) := by
      ext t
      rw [moriZwanzigWitness_closure_apply t, norm_mul, norm_pow]
      norm_num
    rw [hconst, norm_zero] at hnorm
    have hlim : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm
    norm_num at hlim
  · intro t ht
    have hrank := moriZwanzigWitness_delaySysMatrix_rank t
    refine ⟨hrank, delay_propagation_unitary (z := z) (by omega) ?_ (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ moriZwanzigWitnessA_mem_unitaryGroup) hrank⟩
    intro s _
    simp only [z, pow_succ', Matrix.mulVec_mulVec]

end MoriZwanzigWitness

/-! ### Continuous-time linear delay differential generalization -/

section ContinuousTime

private lemma hasDerivAt_matrix_entry {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℂ} {F' : Matrix m n ℂ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact (hasDerivAt_pi (φ := fun s i j ↦ F s i j) (φ' := fun i j ↦ F' i j)).trans
    (forall_congr' fun i ↦ hasDerivAt_pi (φ := fun s j ↦ F s i j) (φ' := fun j ↦ F' i j))

private lemma differentiableAt_matrix_entry {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℂ} {t : ℝ} :
    DifferentiableAt ℝ F t ↔ ∀ i j, DifferentiableAt ℝ (fun s ↦ F s i j) t := by
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  exact (differentiableAt_pi (Φ := fun s i j ↦ F s i j)).trans
    (forall_congr' fun i ↦ differentiableAt_pi (Φ := fun s j ↦ F s i j))

private lemma differentiableAt_finset_prod {ι : Type*} (S : Finset ι)
    {g : ι → ℝ → ℂ} {t : ℝ} (hg : ∀ i ∈ S, DifferentiableAt ℝ (g i) t) :
    DifferentiableAt ℝ (fun s ↦ ∏ i ∈ S, g i s) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℂ)
  | insert a S ha ih =>
    have haDiff : DifferentiableAt ℝ (g a) t := hg a (Finset.mem_insert_self a S)
    have hSDiff : DifferentiableAt ℝ (fun s ↦ ∏ i ∈ S, g i s) t :=
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha] using haDiff.fun_mul hSDiff

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {F : ℝ → Matrix l m ℂ} {F' : Matrix l m ℂ} {G : ℝ → Matrix m n ℂ} {G' : Matrix m n ℂ}
    {t : ℝ} (hF : HasDerivAt F F' t) (hG : HasDerivAt G G' t) :
    HasDerivAt (fun s ↦ F s * G s) (F' * G t + F t * G') t := by
  rw [hasDerivAt_matrix_entry] at hF hG ⊢
  intro i j
  have hsum : HasDerivAt (fun s ↦ ∑ k : m, F s i k * G s k j)
      (∑ k : m, (F' i k * G t k j + F t i k * G' k j)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hF i k).mul (hG k j)
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using hsum

private lemma hasDerivAt_matrix_mulVec {m n : Type*} [Finite m] [Fintype n]
    {F : ℝ → Matrix m n ℂ} {F' : Matrix m n ℂ} {v : ℝ → n → ℂ} {v' : n → ℂ}
    {t : ℝ} (hF : HasDerivAt F F' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ F s *ᵥ v s) (F' *ᵥ v t + F t *ᵥ v') t := by
  rw [hasDerivAt_matrix_entry] at hF
  rw [hasDerivAt_pi] at hv ⊢
  intro i
  have hsum : HasDerivAt (fun s ↦ ∑ k : n, F s i k * v s k)
      (∑ k : n, (F' i k * v t k + F t i k * v' k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hF i k).mul (hv k)
  simpa only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using hsum

private lemma differentiableAt_matrix_det {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {t : ℝ} (hM : DifferentiableAt ℝ M t) :
    DifferentiableAt ℝ (fun s ↦ (M s).det) t := by
  have hEntry : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t :=
    differentiableAt_matrix_entry.mp hM
  have hsum : DifferentiableAt ℝ
      (fun s ↦ ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, M s (σ i) i) t := by
    refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
    have hprod : DifferentiableAt ℝ (fun s ↦ ∏ i : n, M s (σ i) i) t :=
      differentiableAt_finset_prod Finset.univ fun i _ ↦ hEntry (σ i) i
    exact hprod.const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
  simpa only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul] using hsum

private lemma differentiableAt_matrix_inv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {t : ℝ} (hM : DifferentiableAt ℝ M t) (hUnit : IsUnit (M t)) :
    DifferentiableAt ℝ (fun s ↦ (M s)⁻¹) t := by
  have hEntry : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t :=
    differentiableAt_matrix_entry.mp hM
  have hdetDiff : DifferentiableAt ℝ (fun s ↦ (M s).det) t := differentiableAt_matrix_det hM
  have hdetNe : (M t).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hUnit).ne_zero
  have hInvDet : DifferentiableAt ℝ (fun s ↦ ((M s).det)⁻¹) t := hdetDiff.inv hdetNe
  rw [differentiableAt_matrix_entry]
  intro i j
  have hadj : DifferentiableAt ℝ (fun s ↦ (M s).adjugate i j) t := by
    have hUpd : DifferentiableAt ℝ (fun s ↦ (M s).updateRow j (Pi.single i 1)) t := by
      rw [differentiableAt_matrix_entry]
      intro r c
      by_cases hrj : r = j
      · subst hrj
        simp only [Matrix.updateRow_self, differentiableAt_const]
      · simp only [Matrix.updateRow_ne hrj, hEntry r c]
    simpa only [Matrix.adjugate_apply] using differentiableAt_matrix_det hUpd
  have hprod : DifferentiableAt ℝ (fun s ↦ ((M s).det)⁻¹ * (M s).adjugate i j) t :=
    hInvDet.fun_mul hadj
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul] using hprod

variable {nIdx mIdx : Type*} [Fintype nIdx] [DecidableEq nIdx]

/-- **Fundamental-matrix representation of continuous-time state trajectories.** If `Φ 0 = 1`,
`Φ t` is invertible for all `t : ℝ`, `dΦ/dt = A(t) Φ(t)`, and `dz/dt = A(t) z(t)`, then
`z t = Φ t *ᵥ z 0` for all `t : ℝ`. -/
theorem cont_state_eq_fundamental_mulVec {A Φ : ℝ → Matrix nIdx nIdx ℂ} {z : ℝ → nIdx → ℂ}
    (hΦ0 : Φ 0 = 1) (hΦUnit : ∀ t, IsUnit (Φ t))
    (hΦDeriv : ∀ t, HasDerivAt Φ (A t * Φ t) t)
    (hzDeriv : ∀ t, HasDerivAt z (A t *ᵥ z t) t) (t : ℝ) :
    z t = Φ t *ᵥ z 0 := by
  let w : ℝ → nIdx → ℂ := fun s ↦ (Φ s)⁻¹ *ᵥ z s
  have hwDeriv : ∀ s : ℝ, HasDerivAt w 0 s := by
    intro s
    have hdetS : IsUnit (Φ s).det := (Matrix.isUnit_iff_isUnit_det _).mp (hΦUnit s)
    have hΨDiff : DifferentiableAt ℝ (fun u ↦ (Φ u)⁻¹) s :=
      differentiableAt_matrix_inv (hΦDeriv s).differentiableAt (hΦUnit s)
    let Ψ' : Matrix nIdx nIdx ℂ := deriv (fun u ↦ (Φ u)⁻¹) s
    have hΨ : HasDerivAt (fun u ↦ (Φ u)⁻¹) Ψ' s := hΨDiff.hasDerivAt
    have hProd : HasDerivAt (fun u ↦ (Φ u)⁻¹ * Φ u) (Ψ' * Φ s + (Φ s)⁻¹ * (A s * Φ s)) s :=
      hasDerivAt_matrix_mul hΨ (hΦDeriv s)
    have hConst : (fun u ↦ (Φ u)⁻¹ * Φ u) = fun _ ↦ (1 : Matrix nIdx nIdx ℂ) := by
      ext u i j
      rw [(Φ u).nonsing_inv_mul ((Matrix.isUnit_iff_isUnit_det _).mp (hΦUnit u))]
    have hZero : HasDerivAt (fun u ↦ (Φ u)⁻¹ * Φ u) 0 s := hConst ▸ hasDerivAt_const s 1
    have hΨEq : Ψ' = -((Φ s)⁻¹ * A s) := by
      have hmul := congrArg (· * (Φ s)⁻¹) (hProd.unique hZero)
      simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc,
        (Φ s).mul_nonsing_inv hdetS, Matrix.mul_one] at hmul
      exact eq_neg_of_add_eq_zero_left hmul
    have hwS := hasDerivAt_matrix_mulVec hΨ (hzDeriv s)
    rwa [hΨEq, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel] at hwS
  have hwConst : w t = w 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hwDeriv s).differentiableAt)
      (fun s ↦ (hwDeriv s).deriv) t 0
  have hw0 : w 0 = z 0 := by simp [w, hΦ0]
  have hdetT : IsUnit (Φ t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hΦUnit t)
  calc z t = (1 : Matrix nIdx nIdx ℂ) *ᵥ z t := (Matrix.one_mulVec _).symm
    _ = (Φ t * (Φ t)⁻¹) *ᵥ z t := by rw [(Φ t).mul_nonsing_inv hdetT]
    _ = Φ t *ᵥ w t := (Matrix.mulVec_mulVec _ _ _).symm
    _ = Φ t *ᵥ z 0 := by rw [hwConst, hw0]

/-- Two-parameter continuous-time state transition matrix `Φ(t, s) = Φ(t) * Φ(s)⁻¹`. -/
noncomputable def contTransitionMatrix (Φ : ℝ → Matrix nIdx nIdx ℂ) (t s : ℝ) :
    Matrix nIdx nIdx ℂ := Φ t * (Φ s)⁻¹

theorem contTransitionMatrix_def (Φ : ℝ → Matrix nIdx nIdx ℂ) (t s : ℝ) :
    contTransitionMatrix Φ t s = Φ t * (Φ s)⁻¹ := by rfl

/-- At equal times `t = s`, `contTransitionMatrix Φ t t = 1` when `IsUnit (Φ t)`. -/
theorem contTransitionMatrix_self {Φ : ℝ → Matrix nIdx nIdx ℂ} {t : ℝ} (hΦt : IsUnit (Φ t)) :
    contTransitionMatrix Φ t t = 1 :=
  (Φ t).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hΦt)

/-- Inverse of `contTransitionMatrix Φ t s` reverses time arguments:
`(contTransitionMatrix Φ t s)⁻¹ = contTransitionMatrix Φ s t`. -/
theorem contTransitionMatrix_inv {Φ : ℝ → Matrix nIdx nIdx ℂ} {t s : ℝ}
    (hΦt : IsUnit (Φ t)) (hΦs : IsUnit (Φ s)) :
    (contTransitionMatrix Φ t s)⁻¹ = contTransitionMatrix Φ s t := by
  have hdetT : IsUnit (Φ t).det := (Matrix.isUnit_iff_isUnit_det _).mp hΦt
  have hdetS : IsUnit (Φ s).det := (Matrix.isUnit_iff_isUnit_det _).mp hΦs
  refine Matrix.inv_eq_right_inv ?_
  calc (Φ t * (Φ s)⁻¹) * (Φ s * (Φ t)⁻¹)
      = Φ t * ((Φ s)⁻¹ * Φ s) * (Φ t)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [(Φ s).nonsing_inv_mul hdetS, Matrix.mul_one, (Φ t).mul_nonsing_inv hdetT]

/-- Delay-argument inverse identity
`(contTransitionMatrix Φ t (t - s))⁻¹ = contTransitionMatrix Φ (t - s) t`. -/
theorem contTransitionMatrix_inv_sub {Φ : ℝ → Matrix nIdx nIdx ℂ}
    (hΦUnit : ∀ u, IsUnit (Φ u)) (t s : ℝ) :
    (contTransitionMatrix Φ t (t - s))⁻¹ = contTransitionMatrix Φ (t - s) t :=
  contTransitionMatrix_inv (hΦUnit t) (hΦUnit (t - s))

/-- Forward transition relation `z t = contTransitionMatrix Φ t (t - s) *ᵥ z (t - s)`. -/
theorem cont_state_eq_contTransitionMatrix_mulVec_sub {A Φ : ℝ → Matrix nIdx nIdx ℂ}
    {z : ℝ → nIdx → ℂ} (hΦ0 : Φ 0 = 1) (hΦUnit : ∀ u, IsUnit (Φ u))
    (hΦDeriv : ∀ u, HasDerivAt Φ (A u * Φ u) u) (hzDeriv : ∀ u, HasDerivAt z (A u *ᵥ z u) u)
    (t s : ℝ) : z t = contTransitionMatrix Φ t (t - s) *ᵥ z (t - s) := by
  have hzt := cont_state_eq_fundamental_mulVec hΦ0 hΦUnit hΦDeriv hzDeriv t
  have hzts := cont_state_eq_fundamental_mulVec hΦ0 hΦUnit hΦDeriv hzDeriv (t - s)
  have hdet : IsUnit (Φ (t - s)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hΦUnit (t - s))
  rw [hzts, contTransitionMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    (Φ (t - s)).nonsing_inv_mul hdet, Matrix.mul_one, ← hzt]

/-- Backward continuous-time state relation
`z (t - s) = contTransitionMatrix Φ (t - s) t *ᵥ z t`. -/
theorem cont_state_sub_eq_contTransitionMatrix_mulVec {A Φ : ℝ → Matrix nIdx nIdx ℂ}
    {z : ℝ → nIdx → ℂ} (hΦ0 : Φ 0 = 1) (hΦUnit : ∀ u, IsUnit (Φ u))
    (hΦDeriv : ∀ u, HasDerivAt Φ (A u * Φ u) u) (hzDeriv : ∀ u, HasDerivAt z (A u *ᵥ z u) u)
    (t s : ℝ) : z (t - s) = contTransitionMatrix Φ (t - s) t *ᵥ z t := by
  have hzt := cont_state_eq_fundamental_mulVec hΦ0 hΦUnit hΦDeriv hzDeriv t
  have hzts := cont_state_eq_fundamental_mulVec hΦ0 hΦUnit hΦDeriv hzDeriv (t - s)
  have hdet : IsUnit (Φ t).det := (Matrix.isUnit_iff_isUnit_det _).mp (hΦUnit t)
  rw [hzt, contTransitionMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    (Φ t).nonsing_inv_mul hdet, Matrix.mul_one, ← hzts]

/-- Delayed continuous-time reduced observable equation
`y (t - s) = (R * contTransitionMatrix Φ (t - s) t) *ᵥ z t`. -/
theorem cont_obs_sub_eq_mul_contTransitionMatrix_mulVec {R : Matrix mIdx nIdx ℂ}
    {A Φ : ℝ → Matrix nIdx nIdx ℂ} {z : ℝ → nIdx → ℂ} {y : ℝ → mIdx → ℂ} {t s : ℝ}
    (hΦ0 : Φ 0 = 1) (hΦUnit : ∀ u, IsUnit (Φ u))
    (hΦDeriv : ∀ u, HasDerivAt Φ (A u * Φ u) u) (hzDeriv : ∀ u, HasDerivAt z (A u *ᵥ z u) u)
    (hy : y (t - s) = R *ᵥ z (t - s)) :
    y (t - s) = (R * contTransitionMatrix Φ (t - s) t) *ᵥ z t := by
  rw [hy, cont_state_sub_eq_contTransitionMatrix_mulVec hΦ0 hΦUnit hΦDeriv hzDeriv t s,
    Matrix.mulVec_mulVec]

end ContinuousTime

section ContDelayObsVec

variable {mIdx : Type*}

/-- Continuous-time stacked delay vector `Y_l(t)` collecting
`[y(t), y(t - Δs), ..., y(t - l * Δs)]ᵀ`. -/
def contDelayObsVec (y : ℝ → mIdx → ℂ) (l : ℕ) (Δs t : ℝ) : Fin (l + 1) × mIdx → ℂ :=
  fun ji ↦ y (t - (ji.1.val : ℝ) * Δs) ji.2

theorem contDelayObsVec_def (y : ℝ → mIdx → ℂ) (l : ℕ) (Δs t : ℝ) :
    contDelayObsVec y l Δs t = fun ji ↦ y (t - (ji.1.val : ℝ) * Δs) ji.2 := by rfl

@[simp, grind =] theorem contDelayObsVec_apply (y : ℝ → mIdx → ℂ) (l : ℕ) (Δs t : ℝ)
    (ji : Fin (l + 1) × mIdx) :
    contDelayObsVec y l Δs t ji = y (t - (ji.1.val : ℝ) * Δs) ji.2 := by rfl

end ContDelayObsVec

section ContDelayPropagation

variable {nIdx mIdx : Type*} [Fintype nIdx] [DecidableEq nIdx]

/-- Continuous-time stacked delay system matrix `M(t)` whose `j`-th block row is
`R * contTransitionMatrix Φ (t - j * Δs) t`. -/
noncomputable def contDelaySysMatrix (R : Matrix mIdx nIdx ℂ) (Φ : ℝ → Matrix nIdx nIdx ℂ)
    (l : ℕ) (Δs t : ℝ) : Matrix (Fin (l + 1) × mIdx) nIdx ℂ :=
  Matrix.of fun ji col ↦ (R * contTransitionMatrix Φ (t - (ji.1.val : ℝ) * Δs) t) ji.2 col

theorem contDelaySysMatrix_def (R : Matrix mIdx nIdx ℂ) (Φ : ℝ → Matrix nIdx nIdx ℂ)
    (l : ℕ) (Δs t : ℝ) :
    contDelaySysMatrix R Φ l Δs t =
      Matrix.of fun ji col ↦
        (R * contTransitionMatrix Φ (t - (ji.1.val : ℝ) * Δs) t) ji.2 col := by rfl

@[simp, grind =] theorem contDelaySysMatrix_apply (R : Matrix mIdx nIdx ℂ)
    (Φ : ℝ → Matrix nIdx nIdx ℂ) (l : ℕ) (Δs t : ℝ) (ji : Fin (l + 1) × mIdx) (col : nIdx) :
    contDelaySysMatrix R Φ l Δs t ji col =
      (R * contTransitionMatrix Φ (t - (ji.1.val : ℝ) * Δs) t) ji.2 col := by rfl

/-- Continuous-time stacked delay observation equation
`contDelayObsVec y l Δs t = contDelaySysMatrix R Φ l Δs t *ᵥ z t`. -/
theorem contDelayObsVec_eq_contDelaySysMatrix_mulVec {R : Matrix mIdx nIdx ℂ}
    {A Φ : ℝ → Matrix nIdx nIdx ℂ} {z : ℝ → nIdx → ℂ} {y : ℝ → mIdx → ℂ}
    (hΦ0 : Φ 0 = 1) (hΦUnit : ∀ u, IsUnit (Φ u))
    (hΦDeriv : ∀ u, HasDerivAt Φ (A u * Φ u) u) (hzDeriv : ∀ u, HasDerivAt z (A u *ᵥ z u) u)
    (hy : ∀ u, y u = R *ᵥ z u) (l : ℕ) (Δs t : ℝ) :
    contDelayObsVec y l Δs t = contDelaySysMatrix R Φ l Δs t *ᵥ z t := by
  ext ji
  have hobs := cont_obs_sub_eq_mul_contTransitionMatrix_mulVec (R := R)
    hΦ0 hΦUnit hΦDeriv hzDeriv (hy (t - (ji.1.val : ℝ) * Δs))
  simpa only [contDelayObsVec_apply, Matrix.mulVec, dotProduct, contDelaySysMatrix_apply] using
    congrFun hobs ji.2

variable [Fintype mIdx]

/-- Left-inverse property `M(t).pinv * M(t) = 1` for the continuous-time stacked delay matrix when
`contDelaySysMatrix R Φ l Δs t` has full column rank `Fintype.card nIdx`. -/
theorem pinv_mul_contDelaySysMatrix_eq_one {R : Matrix mIdx nIdx ℂ}
    {Φ : ℝ → Matrix nIdx nIdx ℂ} {l : ℕ} {Δs t : ℝ}
    (hrank : (contDelaySysMatrix R Φ l Δs t).rank = Fintype.card nIdx) :
    (contDelaySysMatrix R Φ l Δs t).pinv * contDelaySysMatrix R Φ l Δs t = 1 :=
  pinv_mul_self_of_rank_eq_card hrank

/-- **Closed continuous-time linear time-delay differential equation.** If `Φ` is a fundamental
solution matrix for `dz/dt = A(t) z(t)` with `Φ 0 = 1`, `y u = R *ᵥ z u` for all `u : ℝ`, and
`contDelaySysMatrix R Φ l Δs t` has full column rank `Fintype.card nIdx`, then `y` has derivative
`(R * A t * (contDelaySysMatrix R Φ l Δs t).pinv) *ᵥ contDelayObsVec y l Δs t` at `t`. -/
theorem hasDerivAt_cont_delay_propagation {R : Matrix mIdx nIdx ℂ}
    {A Φ : ℝ → Matrix nIdx nIdx ℂ} {z : ℝ → nIdx → ℂ} {y : ℝ → mIdx → ℂ} {l : ℕ} {Δs t : ℝ}
    (hΦ0 : Φ 0 = 1) (hΦUnit : ∀ u, IsUnit (Φ u))
    (hΦDeriv : ∀ u, HasDerivAt Φ (A u * Φ u) u) (hzDeriv : ∀ u, HasDerivAt z (A u *ᵥ z u) u)
    (hy : ∀ u, y u = R *ᵥ z u)
    (hrank : (contDelaySysMatrix R Φ l Δs t).rank = Fintype.card nIdx) :
    HasDerivAt y
      ((R * A t * (contDelaySysMatrix R Φ l Δs t).pinv) *ᵥ contDelayObsVec y l Δs t) t := by
  have hyEq : y = fun u ↦ R *ᵥ z u := funext hy
  have hyDeriv : HasDerivAt y ((R * A t) *ᵥ z t) t := by
    rw [hyEq]
    have hMulVec := hasDerivAt_matrix_mulVec (hasDerivAt_const t R) (hzDeriv t)
    simpa only [Matrix.zero_mulVec, zero_add, Matrix.mulVec_mulVec] using hMulVec
  have hY := contDelayObsVec_eq_contDelaySysMatrix_mulVec hΦ0 hΦUnit hΦDeriv hzDeriv hy l Δs t
  have hRHS :
      (R * A t * (contDelaySysMatrix R Φ l Δs t).pinv) *ᵥ contDelayObsVec y l Δs t =
        (R * A t) *ᵥ z t := by
    rw [hY, Matrix.mulVec_mulVec, Matrix.mul_assoc (R * A t),
      pinv_mul_contDelaySysMatrix_eq_one hrank, Matrix.mul_one]
  rwa [hRHS]

end ContDelayPropagation

end Papers.arxiv_2403_15596
