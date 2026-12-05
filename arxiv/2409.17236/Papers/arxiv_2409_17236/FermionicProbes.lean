module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Azodi, Benjamin Lienhard, Herschel
   A. Rabitz, "Measuring Entanglement by Exploiting its Anti-symmetric Nature", arXiv:2409.17236
   (v1), https://arxiv.org/abs/2409.17236v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2409_17236.FockCAR
public import Papers.arxiv_2409_17236.HigherOrderVolumes

import Mathlib.Tactic.FinCases

/-!
# Measuring `|v₂|²` via Fermionic Anti-Symmetries and Beamsplitter Bunching

This module formalizes the fermionic entanglement probe protocol from `arXiv:2409.17236v1`
(`MainV3.tex`, lines 394–469), connecting two-copy 50:50 beamsplitter fermion bunching to the
second-order collective squared volume `|v₂|²`, the entanglement measure `Q̃_M^(2)`, linear
entropy `S_L`, Rényi-2 entropy `H^(2)`, and second elementary symmetric polynomial `e_2`.

## Main declarations

- `singleFermionState`, `norm_singleFermionState_eq`: single-fermion state (Eq. (396)) and isometry.
- `twoCopyInputState`, `norm_twoCopyInputState_eq`: two-copy joint input state
  (`Eq.`) with norm `‖ψ‖²`.
- `bsCreate`, `bsCreate_anticomm`, `beamsplitterOutputState`, `norm_beamsplitterOutputState_eq`:
  50:50 beamsplitter transformation (`Eq.`) preserving CAR and norm.
- `bunchingProj`, `totalBunchingProj`, `bunchingState`: same-output-port projection and
  decompositions (`Eqs.`, , ).
- `fermionBunchingProb`, `fermionBunchingProb_eq_sum_antisym_norm_sq`,
  `fermionBunchingProb_eq_higherOrderVolumeSq_two`, `fermionBunchingProb_eq_entanglementMeasureQ2`,
  `fermionBunchingProb_eq_half_linearEntropy`, `fermionBunchingProb_eq_esymm_two`,
  `fermionBunchingProb_le`, `fermionBunchingProb_lt_half`, `fermionBunchingProb_tmul_eq_zero`,
  `fermionBunchingProb_eq_zero_iff_purity_eq_one`, `fermionBunchingProb_eq_of_orthonormalBasis`:
  `P_{Fermion bunching} = |v₂|² = Q̃_M^(2)`, dimension bound `< 1/2`, purity criterion, and basis
  invariance.

## Source correspondence

- `MainV3.tex` (`arXiv:2409.17236v1`, lines 394–469):
  - Eq. (396): `singleFermionState`, `norm_singleFermionState_eq`.
  - Eq.: `twoCopyInputState`, `norm_twoCopyInputState_eq`.
  - Eq.: `bsCreate`, `bsCreate_anticomm`, `beamsplitterOutputState`,
    `norm_beamsplitterOutputState_eq`.
  - Eqs.,,: `bunchingProj`,
    `totalBunchingProj`, `bunchingState`, `bunchingState_eq_sum`, `bunchingState_eq_stat3`,
    `bunchingState_eq_sum_orderEmb`, `bunchingState_eq_sum_lt`.
  - Eqs. (456)–(462) & line 468: `fermionBunchingProb_eq_sum_antisym_norm_sq`,
    `fermionBunchingProb_eq_sum_det`, `fermionBunchingProb_eq_higherOrderVolumeSq_two`,
    `fermionBunchingProb_eq_entanglementMeasureQ2`, `fermionBunchingProb_le`,
    `fermionBunchingProb_lt_half`, `fermionBunchingProb_tmul_eq_zero`,
    `fermionBunchingProb_eq_zero_iff_purity_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17236

open scoped InnerProductSpace TensorProduct

section SingleAndTwoCopy

section ProjectedDecomposition

variable {HM HR MIdx : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR] [Fintype MIdx]

/-- Decomposition `|ψ⟩ = ∑ j, |j⟩ ⊗ |j ψ⟩` of a bipartite state using `projectedR`. -/
theorem eq_sum_tmul_projectedR (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ∑ j : MIdx, bM j ⊗ₜ[ℂ] projectedR (bM j) ψ = ψ := by
  induction ψ using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [projectedR_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    congr 1
    simpa [OrthonormalBasis.repr_apply_apply] using bM.sum_repr x
  | add x y hx hy =>
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]

/-- Parseval identity `∑ j, ⟨j ψ | j ψ⟩ = ‖ψ‖²` in `ℂ`. -/
theorem sum_inner_projectedR_self (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ∑ j : MIdx, ⟪projectedR (bM j) ψ, projectedR (bM j) ψ⟫_ℂ = (‖ψ‖ ^ 2 : ℂ) := by
  classical
  have hnorm : (‖ψ‖ ^ 2 : ℂ) = ⟪ψ, ψ⟫_ℂ := by
    simp
  rw [hnorm]
  conv_rhs => rw [← eq_sum_tmul_projectedR bM ψ]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_inner, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [bM.inner_eq_ite, hj']
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Parseval identity `∑ j, ‖|j ψ⟩‖² = ‖ψ‖²` in `ℝ`. -/
theorem sum_norm_sq_projectedR (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ∑ j : MIdx, ‖projectedR (bM j) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h := congrArg Complex.re (sum_inner_projectedR_self bM ψ)
  rw [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]

end ProjectedDecomposition

variable {HM HR MIdx : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR] [LinearOrder MIdx] [Fintype MIdx]

/-- Single-fermion representation `|ψ⟩ = ∑ j, a†_j |0⟩ ⊗ |j ψ⟩` (Eq. (396)). -/
noncomputable def singleFermionState (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    FockSpace MIdx ⊗[ℂ] HR :=
  ∑ j : MIdx, fermionCreate j (fockVacuum MIdx) ⊗ₜ[ℂ] projectedR (bM j) ψ

/-- Definitional unfolding of `singleFermionState`. -/
theorem singleFermionState_def (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    singleFermionState bM ψ =
      ∑ j : MIdx, fermionCreate j (fockVacuum MIdx) ⊗ₜ[ℂ] projectedR (bM j) ψ := by rfl

/-- The single-fermion representation preserves the squared norm of `ψ`. -/
theorem norm_sq_singleFermionState_eq (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ‖singleFermionState bM ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
    singleFermionState_def, inner_sum]
  have hsum : (∑ j : MIdx, ⟪∑ j' : MIdx, fermionCreate j' (fockVacuum MIdx) ⊗ₜ[ℂ]
      projectedR (bM j') ψ, fermionCreate j (fockVacuum MIdx) ⊗ₜ[ℂ]
      projectedR (bM j) ψ⟫_ℂ) =
      ∑ j : MIdx, ⟪projectedR (bM j) ψ, projectedR (bM j) ψ⟫_ℂ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single j]
    · simp only [TensorProduct.inner_tmul, inner_fermionCreate_fockVacuum, ↓reduceIte, one_mul]
    · intro j' _ hj'
      rw [TensorProduct.inner_tmul, inner_fermionCreate_fockVacuum,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj'), zero_mul]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hsum, sum_inner_projectedR_self, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The single-fermion state is isometric to `ψ`: `‖singleFermionState bM ψ‖ = ‖ψ‖`. -/
theorem norm_singleFermionState_eq (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ‖singleFermionState bM ψ‖ = ‖ψ‖ := by
  have h := norm_sq_singleFermionState_eq bM ψ
  nlinarith [norm_nonneg (singleFermionState bM ψ), norm_nonneg ψ]

/-- Two-copy fermionic Fock space `Fock2 MIdx`, indexed by lexicographically ordered `(c, j)`
where `c : Fin 2` indexes copy/port `(1)/(3)` (`0`) vs `(2)/(4)` (`1`). -/
abbrev Fock2 (MIdx : Type*) := FockSpace (Lex (Fin 2 × MIdx))

/-- Two-copy joint input state (`Eq.`) before the 50:50 beamsplitter. -/
noncomputable def twoCopyInputState (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    Fock2 MIdx ⊗[ℂ] (HR ⊗[ℂ] HR) :=
  ∑ j₁ : MIdx, ∑ j₂ : MIdx,
    fermionCreate (toLex (0, j₁)) (fermionCreate (toLex (1, j₂)) (fockVacuum _)) ⊗ₜ[ℂ]
      (projectedR (bM j₁) ψ ⊗ₜ[ℂ] projectedR (bM j₂) ψ)

/-- Definitional unfolding of `twoCopyInputState`. -/
theorem twoCopyInputState_def (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    twoCopyInputState bM ψ =
      ∑ j₁ : MIdx, ∑ j₂ : MIdx,
        fermionCreate (toLex (0, j₁)) (fermionCreate (toLex (1, j₂)) (fockVacuum _)) ⊗ₜ[ℂ]
          (projectedR (bM j₁) ψ ⊗ₜ[ℂ] projectedR (bM j₂) ψ) := by rfl

omit [Fintype MIdx] in
private theorem toLex_zero_lt_one (j₁ j₂ : MIdx) :
    toLex ((0 : Fin 2), j₁) < toLex ((1 : Fin 2), j₂) := by
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl Fin.zero_lt_one

private theorem inner_twoCopy_fock (j₁ j₂ j₁' j₂' : MIdx) :
    ⟪fermionCreate (toLex ((0 : Fin 2), j₁))
        (fermionCreate (toLex ((1 : Fin 2), j₂)) (fockVacuum (Lex (Fin 2 × MIdx)))),
      fermionCreate (toLex ((0 : Fin 2), j₁'))
        (fermionCreate (toLex ((1 : Fin 2), j₂')) (fockVacuum (Lex (Fin 2 × MIdx))))⟫_ℂ =
      if j₁ = j₁' ∧ j₂ = j₂' then 1 else 0 := by
  rw [inner_fermionCreate_pair_of_lt (toLex_zero_lt_one j₁ j₂) (toLex_zero_lt_one j₁' j₂')]
  simp [toLex.injective.eq_iff]

private theorem norm_sq_sum_sum_tmul (e : MIdx → MIdx → Fock2 MIdx)
    (he : ∀ j₁ j₂ j₁' j₂', ⟪e j₁ j₂, e j₁' j₂'⟫_ℂ = if j₁ = j₁' ∧ j₂ = j₂' then 1 else 0)
    (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ‖∑ j₁ : MIdx, ∑ j₂ : MIdx,
        e j₁ j₂ ⊗ₜ[ℂ] (projectedR (bM j₁) ψ ⊗ₜ[ℂ] projectedR (bM j₂) ψ)‖ ^ 2 =
      (‖ψ‖ ^ 2) ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_sum]
  have houter : (∑ j₁ : MIdx, ⟪∑ j₁' : MIdx, ∑ j₂' : MIdx,
      e j₁' j₂' ⊗ₜ[ℂ] (projectedR (bM j₁') ψ ⊗ₜ[ℂ] projectedR (bM j₂') ψ),
      ∑ j₂ : MIdx, e j₁ j₂ ⊗ₜ[ℂ] (projectedR (bM j₁) ψ ⊗ₜ[ℂ] projectedR (bM j₂) ψ)⟫_ℂ) =
      ∑ j₁ : MIdx, ∑ j₂ : MIdx,
        ⟪projectedR (bM j₁) ψ, projectedR (bM j₁) ψ⟫_ℂ *
          ⟪projectedR (bM j₂) ψ, projectedR (bM j₂) ψ⟫_ℂ := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single j₁]
    · rw [sum_inner, Finset.sum_eq_single j₂]
      · rw [TensorProduct.inner_tmul, TensorProduct.inner_tmul, he,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, rfl⟩ h), one_mul]
      · intro j₂' _ hj₂'
        rw [TensorProduct.inner_tmul, he,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hj₂'), zero_mul]
      · intro hj₂; exact (hj₂ (Finset.mem_univ j₂)).elim
    · intro j₁' _ hj₁'
      rw [sum_inner]
      refine Finset.sum_eq_zero fun j₂' _ ↦ ?_
      rw [TensorProduct.inner_tmul, he,
        ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hj₁'), zero_mul]
    · intro hj₁; exact (hj₁ (Finset.mem_univ j₁)).elim
  rw [houter, ← Finset.sum_mul_sum, sum_inner_projectedR_self, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Squared norm of the two-copy joint input state equals `(‖ψ‖²)²`. -/
theorem norm_sq_twoCopyInputState_eq (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ‖twoCopyInputState bM ψ‖ ^ 2 = (‖ψ‖ ^ 2) ^ 2 := by
  rw [twoCopyInputState_def]
  exact norm_sq_sum_sum_tmul _ inner_twoCopy_fock bM ψ

/-- Norm of the two-copy joint input state equals `‖ψ‖²`. -/
theorem norm_twoCopyInputState_eq (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ‖twoCopyInputState bM ψ‖ = ‖ψ‖ ^ 2 := by
  have h := norm_sq_twoCopyInputState_eq bM ψ
  nlinarith [norm_nonneg (twoCopyInputState bM ψ), sq_nonneg ‖ψ‖]

end SingleAndTwoCopy

section BeamsplitterAndBunching

variable {HM HR MIdx : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR] [LinearOrder MIdx] [Fintype MIdx]

/-- 50:50 beamsplitter mode transformation (`Eq.`), mapping input creation
operators `c ∈ {0, 1}` (ports `(1), (2)`) to output ports `(3), (4)`. -/
noncomputable def bsCreate (c : Fin 2) (j : MIdx) : Module.End ℂ (Fock2 MIdx) :=
  if c = 0 then
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (fermionCreate (toLex (0, j)) - fermionCreate (toLex (1, j)))
  else
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (fermionCreate (toLex (0, j)) + fermionCreate (toLex (1, j)))

/-- Definitional unfolding of `bsCreate`. -/
theorem bsCreate_def (c : Fin 2) (j : MIdx) :
    bsCreate c j =
      if c = 0 then
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (fermionCreate (toLex (0, j)) - fermionCreate (toLex (1, j)))
      else
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
          (fermionCreate (toLex (0, j)) + fermionCreate (toLex (1, j))) := by rfl

@[simp]
theorem bsCreate_zero (j : MIdx) :
    bsCreate 0 j =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (fermionCreate (toLex (0, j)) - fermionCreate (toLex (1, j))) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem bsCreate_one (j : MIdx) :
    bsCreate 1 j =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (fermionCreate (toLex (0, j)) + fermionCreate (toLex (1, j))) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)

private theorem fin_two_cases (c : Fin 2) : c = 0 ∨ c = 1 := by
  fin_cases c <;> simp

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num),
    one_div, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- The beamsplitter creation operators satisfy `{bsCreate c₁ j₁, bsCreate c₂ j₂} = 0`. -/
theorem bsCreate_anticomm (c₁ c₂ : Fin 2) (j₁ j₂ : MIdx) :
    bsCreate c₁ j₁ * bsCreate c₂ j₂ + bsCreate c₂ j₂ * bsCreate c₁ j₁ = 0 := by
  have hlin : ∀ X Y : Module.End ℂ (Fock2 MIdx),
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • X) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Y) +
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Y) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • X) =
        (1 / 2 : ℂ) • (X * Y + Y * X) := fun X Y ↦ by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_mul_self, ← smul_add]
  have h00 : fermionCreate (toLex ((0 : Fin 2), j₂)) * fermionCreate (toLex ((0 : Fin 2), j₁)) =
      -(fermionCreate (toLex ((0 : Fin 2), j₁)) * fermionCreate (toLex ((0 : Fin 2), j₂))) :=
    eq_neg_of_add_eq_zero_right (fermionCreate_anticomm _ _)
  have h01 : fermionCreate (toLex ((1 : Fin 2), j₂)) * fermionCreate (toLex ((0 : Fin 2), j₁)) =
      -(fermionCreate (toLex ((0 : Fin 2), j₁)) * fermionCreate (toLex ((1 : Fin 2), j₂))) :=
    eq_neg_of_add_eq_zero_right (fermionCreate_anticomm _ _)
  have h10 : fermionCreate (toLex ((0 : Fin 2), j₂)) * fermionCreate (toLex ((1 : Fin 2), j₁)) =
      -(fermionCreate (toLex ((1 : Fin 2), j₁)) * fermionCreate (toLex ((0 : Fin 2), j₂))) :=
    eq_neg_of_add_eq_zero_right (fermionCreate_anticomm _ _)
  have h11 : fermionCreate (toLex ((1 : Fin 2), j₂)) * fermionCreate (toLex ((1 : Fin 2), j₁)) =
      -(fermionCreate (toLex ((1 : Fin 2), j₁)) * fermionCreate (toLex ((1 : Fin 2), j₂))) :=
    eq_neg_of_add_eq_zero_right (fermionCreate_anticomm _ _)
  rcases fin_two_cases c₁ with rfl | rfl <;> rcases fin_two_cases c₂ with rfl | rfl
  · rw [bsCreate_zero, bsCreate_zero, hlin]
    simp only [sub_mul, mul_sub]
    rw [h00, h01, h10, h11]; exact smul_eq_zero_of_right _ (by abel)
  · rw [bsCreate_zero, bsCreate_one, hlin]
    simp only [sub_mul, mul_add, add_mul, mul_sub]
    rw [h00, h01, h10, h11]; exact smul_eq_zero_of_right _ (by abel)
  · rw [bsCreate_one, bsCreate_zero, hlin]
    simp only [add_mul, mul_sub, sub_mul, mul_add]
    rw [h00, h01, h10, h11]; exact smul_eq_zero_of_right _ (by abel)
  · rw [bsCreate_one, bsCreate_one, hlin]
    simp only [add_mul, mul_add]
    rw [h00, h01, h10, h11]; exact smul_eq_zero_of_right _ (by abel)

/-- The beamsplitter-transformed creation operators square to zero. -/
theorem bsCreate_mul_self (c : Fin 2) (j : MIdx) :
    bsCreate c j * bsCreate c j = 0 := by
  have h := bsCreate_anticomm c c j j
  rw [← two_smul ℂ (bsCreate c j * bsCreate c j)] at h
  exact smul_eq_zero.mp h |>.resolve_left two_ne_zero

private theorem bsCreate_zero_one_fockVacuum (j₁ j₂ : MIdx) :
    bsCreate 0 j₁ (bsCreate 1 j₂ (fockVacuum (Lex (Fin 2 × MIdx)))) =
      (1 / 2 : ℂ) •
        (fermionCreate (toLex (0, j₁)) (fermionCreate (toLex (0, j₂)) (fockVacuum _)) +
         fermionCreate (toLex (0, j₁)) (fermionCreate (toLex (1, j₂)) (fockVacuum _)) +
         fermionCreate (toLex (0, j₂)) (fermionCreate (toLex (1, j₁)) (fockVacuum _)) -
         fermionCreate (toLex (1, j₁)) (fermionCreate (toLex (1, j₂)) (fockVacuum _))) := by
  simp only [bsCreate_zero, bsCreate_one, LinearMap.smul_apply, map_smul, smul_smul,
    inv_sqrt_two_mul_self]
  congr 1
  simp only [LinearMap.sub_apply, LinearMap.add_apply, map_add]
  rw [fermionCreate_apply_swap (toLex ((1 : Fin 2), j₁)) (toLex ((0 : Fin 2), j₂))]
  abel

private theorem inner_port_pair_ne {p₁ q₁ p₂ q₂ : Fin 2}
    (hne : ({p₁, q₁} : Finset (Fin 2)) ≠ {p₂, q₂}) (a b c d : MIdx) :
    ⟪fermionCreate (toLex (p₁, a)) (fermionCreate (toLex (q₁, b)) (fockVacuum _)),
      fermionCreate (toLex (p₂, c)) (fermionCreate (toLex (q₂, d)) (fockVacuum _))⟫_ℂ = 0 := by
  refine inner_fermionCreate_pair_eq_zero fun h ↦ hne ?_
  have h' := congrArg (Finset.image (fun x : Lex (Fin 2 × MIdx) ↦ (ofLex x).1)) h
  simpa [Finset.image_insert, Finset.image_singleton] using h'

private theorem inner_samePort_pair (p : Fin 2) (a b c d : MIdx) :
    ⟪fermionCreate (toLex (p, a)) (fermionCreate (toLex (p, b)) (fockVacuum _)),
      fermionCreate (toLex (p, c)) (fermionCreate (toLex (p, d)) (fockVacuum _))⟫_ℂ =
      if a = b ∨ c = d then 0
      else if a = c ∧ b = d then 1
      else if a = d ∧ b = c then -1
      else 0 := by
  by_cases hab : a = b
  · subst hab; simp [fermionCreate_pair_eq_zero_of_eq]
  by_cases hcd : c = d
  · subst hcd; simp [fermionCreate_pair_eq_zero_of_eq]
  simp only [hab, hcd, or_self, ↓reduceIte]
  by_cases h1 : a = c ∧ b = d
  · rcases h1 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    exact inner_fermionCreate_pair_eq_one (by simp [toLex.injective.eq_iff, hab])
  rw [ite_eq_right_iff.mpr (fun H ↦ absurd H h1)]
  by_cases h2 : a = d ∧ b = c
  · rcases h2 with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [fermionCreate_apply_swap (toLex (p, b)) (toLex (p, a)), inner_neg_right,
      inner_fermionCreate_pair_eq_one (by simp [toLex.injective.eq_iff, hab])]
  · rw [ite_eq_right_iff.mpr (fun H ↦ absurd H h2)]
    refine inner_fermionCreate_pair_eq_zero fun heq ↦ ?_
    have hm₁ : toLex (p, a) ∈
        ({toLex (p, c), toLex (p, d)} : Finset (Lex (Fin 2 × MIdx))) := by
      rw [← heq]; exact Finset.mem_insert_self _ _
    have hm₂ : toLex (p, b) ∈
        ({toLex (p, c), toLex (p, d)} : Finset (Lex (Fin 2 × MIdx))) := by
      rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, toLex.injective.eq_iff, Prod.mk.injEq,
      true_and] at hm₁ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · exact hab rfl
    · exact h1 ⟨rfl, rfl⟩
    · exact h2 ⟨rfl, rfl⟩
    · exact hab rfl

/-- Beamsplitter-transformed two-fermion Fock states `bsCreate 0 j₁ (bsCreate 1 j₂ |0⟩)` are
orthonormal. -/
theorem inner_bsCreate_pair (j₁ j₂ j₁' j₂' : MIdx) :
    ⟪bsCreate 0 j₁ (bsCreate 1 j₂ (fockVacuum _)),
      bsCreate 0 j₁' (bsCreate 1 j₂' (fockVacuum _))⟫_ℂ =
      if j₁ = j₁' ∧ j₂ = j₂' then 1 else 0 := by
  rw [bsCreate_zero_one_fockVacuum, bsCreate_zero_one_fockVacuum, inner_smul_left,
    inner_smul_right]
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by
    simp only [map_div₀, map_one, map_ofNat]
    norm_num
  rw [← mul_assoc, hhalf]
  simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right]
  have h00_01 : ∀ a b c d : MIdx, ⟪fermionCreate (toLex ((0 : Fin 2), a))
      (fermionCreate (toLex ((0 : Fin 2), b)) (fockVacuum _)),
      fermionCreate (toLex ((0 : Fin 2), c))
        (fermionCreate (toLex ((1 : Fin 2), d)) (fockVacuum _))⟫_ℂ = 0 :=
    inner_port_pair_ne (by decide)
  have h01_00 : ∀ a b c d : MIdx, ⟪fermionCreate (toLex ((0 : Fin 2), a))
      (fermionCreate (toLex ((1 : Fin 2), b)) (fockVacuum _)),
      fermionCreate (toLex ((0 : Fin 2), c))
        (fermionCreate (toLex ((0 : Fin 2), d)) (fockVacuum _))⟫_ℂ = 0 :=
    inner_port_pair_ne (by decide)
  have h00_11 : ∀ a b c d : MIdx, ⟪fermionCreate (toLex ((0 : Fin 2), a))
      (fermionCreate (toLex ((0 : Fin 2), b)) (fockVacuum _)),
      fermionCreate (toLex ((1 : Fin 2), c))
        (fermionCreate (toLex ((1 : Fin 2), d)) (fockVacuum _))⟫_ℂ = 0 :=
    inner_port_pair_ne (by decide)
  have h11_00 : ∀ a b c d : MIdx, ⟪fermionCreate (toLex ((1 : Fin 2), a))
      (fermionCreate (toLex ((1 : Fin 2), b)) (fockVacuum _)),
      fermionCreate (toLex ((0 : Fin 2), c))
        (fermionCreate (toLex ((0 : Fin 2), d)) (fockVacuum _))⟫_ℂ = 0 :=
    inner_port_pair_ne (by decide)
  have h01_11 : ∀ a b c d : MIdx, ⟪fermionCreate (toLex ((0 : Fin 2), a))
      (fermionCreate (toLex ((1 : Fin 2), b)) (fockVacuum _)),
      fermionCreate (toLex ((1 : Fin 2), c))
        (fermionCreate (toLex ((1 : Fin 2), d)) (fockVacuum _))⟫_ℂ = 0 :=
    inner_port_pair_ne (by decide)
  have h11_01 : ∀ a b c d : MIdx, ⟪fermionCreate (toLex ((1 : Fin 2), a))
      (fermionCreate (toLex ((1 : Fin 2), b)) (fockVacuum _)),
      fermionCreate (toLex ((0 : Fin 2), c))
        (fermionCreate (toLex ((1 : Fin 2), d)) (fockVacuum _))⟫_ℂ = 0 :=
    inner_port_pair_ne (by decide)
  simp only [h00_01, h01_00, h00_11, h11_00, h01_11, h11_01,
    inner_samePort_pair, inner_twoCopy_fock]
  by_cases h11' : j₁ = j₁' <;> by_cases h22' : j₂ = j₂' <;>
    by_cases h12' : j₁ = j₂' <;> by_cases h21' : j₂ = j₁' <;> simp_all <;> norm_num

/-- Output state after the 50:50 beamsplitter transformation (`Eq.`). -/
noncomputable def beamsplitterOutputState (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    Fock2 MIdx ⊗[ℂ] (HR ⊗[ℂ] HR) :=
  ∑ j₁ : MIdx, ∑ j₂ : MIdx,
    bsCreate 0 j₁ (bsCreate 1 j₂ (fockVacuum _)) ⊗ₜ[ℂ]
      (projectedR (bM j₁) ψ ⊗ₜ[ℂ] projectedR (bM j₂) ψ)

/-- Definitional unfolding of `beamsplitterOutputState`. -/
theorem beamsplitterOutputState_def (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    beamsplitterOutputState bM ψ =
      ∑ j₁ : MIdx, ∑ j₂ : MIdx,
        bsCreate 0 j₁ (bsCreate 1 j₂ (fockVacuum _)) ⊗ₜ[ℂ]
          (projectedR (bM j₁) ψ ⊗ₜ[ℂ] projectedR (bM j₂) ψ) := by rfl

/-- The beamsplitter preserves the squared norm of the two-copy state. -/
theorem norm_sq_beamsplitterOutputState_eq (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ‖beamsplitterOutputState bM ψ‖ ^ 2 = ‖twoCopyInputState bM ψ‖ ^ 2 := by
  rw [norm_sq_twoCopyInputState_eq, beamsplitterOutputState_def]
  exact norm_sq_sum_sum_tmul _ inner_bsCreate_pair bM ψ

/-- Unitarity of the 50:50 beamsplitter on the two-copy state:
`‖beamsplitterOutputState bM ψ‖ = ‖twoCopyInputState bM ψ‖`. -/
theorem norm_beamsplitterOutputState_eq (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    ‖beamsplitterOutputState bM ψ‖ = ‖twoCopyInputState bM ψ‖ := by
  have h := norm_sq_beamsplitterOutputState_eq bM ψ
  nlinarith [norm_nonneg (beamsplitterOutputState bM ψ), norm_nonneg (twoCopyInputState bM ψ)]

end BeamsplitterAndBunching

section BunchingProjection

/-- Same-output-port (bunching) projection on `Fock2 MIdx`, keeping occupations supported
purely on port `0` (`(3)`) or purely on port `1` (`(4)`). -/
noncomputable def bunchingProj (MIdx : Type*) : Fock2 MIdx →ₗ[ℂ] Fock2 MIdx where
  toFun φ := WithLp.toLp 2 fun s ↦ by
    classical
    exact if (∀ x ∈ s, (ofLex x).1 = 0) ∨ (∀ x ∈ s, (ofLex x).1 = 1) then φ.ofLp s else 0
  map_add' φ ψ := by
    ext s; classical
    change (if _ then φ.ofLp s + ψ.ofLp s else 0) = (if _ then φ.ofLp s else 0) +
      (if _ then ψ.ofLp s else 0)
    split_ifs <;> simp
  map_smul' c φ := by
    ext s; classical
    change (if _ then c * φ.ofLp s else 0) = c * (if _ then φ.ofLp s else 0)
    split_ifs <;> simp

private theorem bunchingProj_single_of_samePort {MIdx : Type*} [DecidableEq MIdx]
    {s : Finset (Lex (Fin 2 × MIdx))} (a : ℂ)
    (hs : (∀ x ∈ s, (ofLex x).1 = 0) ∨ (∀ x ∈ s, (ofLex x).1 = 1)) :
    bunchingProj MIdx (EuclideanSpace.single s a) = EuclideanSpace.single s a := by
  ext t; classical
  change (if (∀ x ∈ t, (ofLex x).1 = 0) ∨ (∀ x ∈ t, (ofLex x).1 = 1) then
      (EuclideanSpace.single s a).ofLp t else 0) = (EuclideanSpace.single s a).ofLp t
  by_cases hst : t = s
  · subst hst; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
  · simp [hst]

private theorem bunchingProj_single_of_mixed {MIdx : Type*} [DecidableEq MIdx]
    {s : Finset (Lex (Fin 2 × MIdx))} (a : ℂ)
    (h0 : ∃ x ∈ s, (ofLex x).1 = 0) (h1 : ∃ y ∈ s, (ofLex y).1 = 1) :
    bunchingProj MIdx (EuclideanSpace.single s a) = 0 := by
  ext t; classical
  change (if (∀ x ∈ t, (ofLex x).1 = 0) ∨ (∀ x ∈ t, (ofLex x).1 = 1) then
      (EuclideanSpace.single s a).ofLp t else 0) = 0
  by_cases hst : t = s
  · subst hst
    rcases h0 with ⟨x, hx, hx0⟩
    rcases h1 with ⟨y, hy, hy1⟩
    have hnot : ¬((∀ z ∈ t, (ofLex z).1 = 0) ∨ (∀ z ∈ t, (ofLex z).1 = 1)) := by
      rintro (H | H)
      · exact absurd (H y hy) (by simp [hy1])
      · exact absurd (H x hx) (by simp [hx0])
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  · simp [hst]

private theorem bunchingProj_samePort_pair {MIdx : Type*} [LinearOrder MIdx] [Fintype MIdx]
    (p : Fin 2) (j₁ j₂ : MIdx) :
    bunchingProj MIdx
        (fermionCreate (toLex (p, j₁)) (fermionCreate (toLex (p, j₂)) (fockVacuum _))) =
      fermionCreate (toLex (p, j₁)) (fermionCreate (toLex (p, j₂)) (fockVacuum _)) := by
  by_cases h : j₁ = j₂
  · subst h; rw [fermionCreate_pair_eq_zero_of_eq, map_zero]
  · have hne : toLex (p, j₁) ≠ toLex (p, j₂) := by simp [toLex.injective.eq_iff, h]
    rw [fermionCreate_pair_of_ne hne, Units.smul_def, map_zsmul]
    congr 1
    refine bunchingProj_single_of_samePort _ ?_
    rcases fin_two_cases p with rfl | rfl
    · left; intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rfl
    · right; intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rfl

private theorem bunchingProj_mixed_pair {MIdx : Type*} [LinearOrder MIdx] [Fintype MIdx]
    (j₁ j₂ : MIdx) :
    bunchingProj MIdx
        (fermionCreate (toLex ((0 : Fin 2), j₁))
          (fermionCreate (toLex ((1 : Fin 2), j₂)) (fockVacuum _))) = 0 := by
  rw [fermionCreate_pair_of_lt (toLex_zero_lt_one j₁ j₂)]
  refine bunchingProj_single_of_mixed _ ?_ ?_
  · exact ⟨toLex (0, j₁), Finset.mem_insert_self _ _, rfl⟩
  · exact ⟨toLex (1, j₂), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩

/-- Bunching projection lifted to `Fock2 MIdx ⊗[ℂ] (HR ⊗[ℂ] HR)`. -/
noncomputable def totalBunchingProj {HR : Type*} (MIdx : Type*)
    [AddCommGroup HR] [Module ℂ HR] :
    Fock2 MIdx ⊗[ℂ] (HR ⊗[ℂ] HR) →ₗ[ℂ] Fock2 MIdx ⊗[ℂ] (HR ⊗[ℂ] HR) :=
  (bunchingProj MIdx).rTensor (HR ⊗[ℂ] HR)

/-- Definitional unfolding of `totalBunchingProj`. -/
theorem totalBunchingProj_def {HR : Type*} (MIdx : Type*) [AddCommGroup HR] [Module ℂ HR] :
    totalBunchingProj (HR := HR) MIdx = (bunchingProj MIdx).rTensor (HR ⊗[ℂ] HR) := by rfl

@[simp]
theorem totalBunchingProj_tmul {HR : Type*} (MIdx : Type*) [AddCommGroup HR] [Module ℂ HR]
    (φ : Fock2 MIdx) (w : HR ⊗[ℂ] HR) :
    totalBunchingProj MIdx (φ ⊗ₜ[ℂ] w) = bunchingProj MIdx φ ⊗ₜ[ℂ] w := by
  rw [totalBunchingProj_def, LinearMap.rTensor_tmul]

private def pairLtEquivOrderEmb (MIdx : Type*) [LinearOrder MIdx] :
    {p : MIdx × MIdx // p.1 < p.2} ≃ (Fin 2 ↪o MIdx) where
  toFun p :=
    { toFun := ![p.1.1, p.1.2]
      inj' := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij p.2.ne
        · exact absurd hij.symm p.2.ne
        · rfl
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j
        · exact iff_of_true le_rfl (by decide)
        · exact iff_of_true p.2.le (by decide)
        · exact iff_of_false (not_le_of_gt p.2) (by decide)
        · exact iff_of_true le_rfl (by decide) }
  invFun a := ⟨(a 0, a 1), a.strictMono Fin.zero_lt_one⟩
  left_inv p := by ext <;> rfl
  right_inv a := by ext i; fin_cases i <;> rfl

end BunchingProjection

section BunchingDecomposition

variable {HM HR MIdx : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR] [LinearOrder MIdx] [Fintype MIdx]

/-- Same-output-port (bunching) component of the beamsplitter output state. -/
noncomputable def bunchingState (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    Fock2 MIdx ⊗[ℂ] (HR ⊗[ℂ] HR) :=
  totalBunchingProj MIdx (beamsplitterOutputState bM ψ)

/-- Definitional unfolding of `bunchingState`. -/
theorem bunchingState_def (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    bunchingState bM ψ = totalBunchingProj MIdx (beamsplitterOutputState bM ψ) := by rfl

/-- Eq.: bunching component expanded over all pairs `(j₁, j₂)`. -/
theorem bunchingState_eq_sum (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    bunchingState bM ψ =
      (1 / 2 : ℂ) • ∑ j₁ : MIdx, ∑ j₂ : MIdx,
        (fermionCreate (toLex (0, j₁)) (fermionCreate (toLex (0, j₂)) (fockVacuum _)) -
         fermionCreate (toLex (1, j₁)) (fermionCreate (toLex (1, j₂)) (fockVacuum _))) ⊗ₜ[ℂ]
          (projectedR (bM j₁) ψ ⊗ₜ[ℂ] projectedR (bM j₂) ψ) := by
  rw [bunchingState_def, beamsplitterOutputState_def, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [totalBunchingProj_tmul, bsCreate_zero_one_fockVacuum, map_smul, map_sub, map_add, map_add,
    bunchingProj_samePort_pair 0, bunchingProj_samePort_pair 1, bunchingProj_mixed_pair,
    bunchingProj_mixed_pair, add_zero, add_zero, TensorProduct.smul_tmul']

private theorem sum_prod_eq_sum_orderEmb {E : Type*} [AddCommMonoid E]
    (g : MIdx → MIdx → E) (hdiag : ∀ j : MIdx, g j j = 0) :
    ∑ j₁ : MIdx, ∑ j₂ : MIdx, g j₁ j₂ =
      ∑ a : Fin 2 ↪o MIdx, (g (a 0) (a 1) + g (a 1) (a 0)) := by
  rw [← Fintype.sum_prod_type']
  have hsplit : ∀ p : MIdx × MIdx,
      g p.1 p.2 = (if p.1 < p.2 then g p.1 p.2 else 0) +
        (if p.2 < p.1 then g p.1 p.2 else 0) := by
    intro ⟨a, b⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h),
        ite_eq_right_iff.mpr (fun h ↦ absurd (hab.trans h) (lt_irrefl _)), add_zero]
    · rw [hdiag a, ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)), add_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hba.trans h) (lt_irrefl _)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hba h), zero_add]
  have hsum1 : ∑ p : MIdx × MIdx, g p.1 p.2 =
      ∑ p : MIdx × MIdx, ((if p.1 < p.2 then g p.1 p.2 else 0) +
        (if p.2 < p.1 then g p.1 p.2 else 0)) :=
    Finset.sum_congr rfl fun p _ ↦ hsplit p
  rw [hsum1, Finset.sum_add_distrib]
  have hswap : (∑ p : MIdx × MIdx, if p.2 < p.1 then g p.1 p.2 else 0) =
      ∑ p : MIdx × MIdx, if p.1 < p.2 then g p.2 p.1 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm MIdx MIdx) _ _ fun _ ↦ rfl
  rw [hswap, ← Finset.sum_add_distrib]
  have hcomb : (∑ p : MIdx × MIdx,
      ((if p.1 < p.2 then g p.1 p.2 else 0) + (if p.1 < p.2 then g p.2 p.1 else 0))) =
      ∑ p : MIdx × MIdx, if p.1 < p.2 then g p.1 p.2 + g p.2 p.1 else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  rw [hcomb, ← Finset.sum_filter,
    Finset.sum_subtype (p := fun p : MIdx × MIdx ↦ p.1 < p.2)
      (Finset.univ.filter fun p : MIdx × MIdx ↦ p.1 < p.2) (fun _ ↦ by simp)]
  exact Fintype.sum_equiv (pairLtEquivOrderEmb MIdx) _ _ fun _ ↦ rfl

/-- Eq.: expanded four-term bunching decomposition over `a : Fin 2 ↪o MIdx`. -/
theorem bunchingState_eq_stat3 (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    bunchingState bM ψ =
      (1 / 2 : ℂ) • ∑ a : Fin 2 ↪o MIdx,
        (fermionCreate (toLex (0, a 0)) (fermionCreate (toLex (0, a 1)) (fockVacuum _)) ⊗ₜ[ℂ]
          (projectedR (bM (a 0)) ψ ⊗ₜ[ℂ] projectedR (bM (a 1)) ψ) -
         fermionCreate (toLex (0, a 0)) (fermionCreate (toLex (0, a 1)) (fockVacuum _)) ⊗ₜ[ℂ]
          (projectedR (bM (a 1)) ψ ⊗ₜ[ℂ] projectedR (bM (a 0)) ψ) -
         fermionCreate (toLex (1, a 0)) (fermionCreate (toLex (1, a 1)) (fockVacuum _)) ⊗ₜ[ℂ]
          (projectedR (bM (a 0)) ψ ⊗ₜ[ℂ] projectedR (bM (a 1)) ψ) +
         fermionCreate (toLex (1, a 0)) (fermionCreate (toLex (1, a 1)) (fockVacuum _)) ⊗ₜ[ℂ]
          (projectedR (bM (a 1)) ψ ⊗ₜ[ℂ] projectedR (bM (a 0)) ψ)) := by
  rw [bunchingState_eq_sum]
  congr 1
  rw [sum_prod_eq_sum_orderEmb]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [fermionCreate_apply_swap (toLex ((0 : Fin 2), a 1)) (toLex ((0 : Fin 2), a 0)),
      fermionCreate_apply_swap (toLex ((1 : Fin 2), a 1)) (toLex ((1 : Fin 2), a 0))]
    simp only [TensorProduct.sub_tmul, TensorProduct.neg_tmul]
    abel
  · intro j; simp [fermionCreate_pair_eq_zero_of_eq]

/-- Eq.: factorized bunching decomposition over `a : Fin 2 ↪o MIdx`. -/
theorem bunchingState_eq_sum_orderEmb (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    bunchingState bM ψ =
      ∑ a : Fin 2 ↪o MIdx,
        (fermionCreate (toLex (0, a 0)) (fermionCreate (toLex (0, a 1)) (fockVacuum _)) -
         fermionCreate (toLex (1, a 0)) (fermionCreate (toLex (1, a 1)) (fockVacuum _))) ⊗ₜ[ℂ]
          ((1 / 2 : ℂ) •
            (projectedR (bM (a 0)) ψ ⊗ₜ[ℂ] projectedR (bM (a 1)) ψ -
             projectedR (bM (a 1)) ψ ⊗ₜ[ℂ] projectedR (bM (a 0)) ψ)) := by
  rw [bunchingState_eq_stat3, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [TensorProduct.tmul_smul, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.tmul_sub]
  congr 1
  abel

/-- Eq., written equivalently over `{p : MIdx × MIdx | p.1 < p.2}`. -/
theorem bunchingState_eq_sum_lt (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    bunchingState bM ψ =
      ∑ p ∈ Finset.univ.filter (fun p : MIdx × MIdx ↦ p.1 < p.2),
        (fermionCreate (toLex (0, p.1)) (fermionCreate (toLex (0, p.2)) (fockVacuum _)) -
         fermionCreate (toLex (1, p.1)) (fermionCreate (toLex (1, p.2)) (fockVacuum _))) ⊗ₜ[ℂ]
          ((1 / 2 : ℂ) •
            (projectedR (bM p.1) ψ ⊗ₜ[ℂ] projectedR (bM p.2) ψ -
             projectedR (bM p.2) ψ ⊗ₜ[ℂ] projectedR (bM p.1) ψ)) := by
  rw [bunchingState_eq_sum_orderEmb]
  symm
  rw [Finset.sum_subtype (p := fun p : MIdx × MIdx ↦ p.1 < p.2)
    (Finset.univ.filter fun p : MIdx × MIdx ↦ p.1 < p.2) (fun _ ↦ by simp)]
  exact Fintype.sum_equiv (pairLtEquivOrderEmb MIdx) _ _ fun _ ↦ rfl

end BunchingDecomposition

section BunchingProbability

variable {HM HR MIdx : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR] [LinearOrder MIdx] [Fintype MIdx]

/-- Probability `P_{Fermion bunching}` of detecting both fermions at the same output port. -/
noncomputable def fermionBunchingProb (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) : ℝ :=
  ‖bunchingState bM ψ‖ ^ 2

/-- Definitional unfolding of `fermionBunchingProb`. -/
theorem fermionBunchingProb_def (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    fermionBunchingProb bM ψ = ‖bunchingState bM ψ‖ ^ 2 := by rfl

/-- The fermion bunching probability is nonnegative. -/
theorem fermionBunchingProb_nonneg (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    0 ≤ fermionBunchingProb bM ψ :=
  sq_nonneg _

private theorem inner_bunching_fock_same (p : Fin 2) (x y : Fin 2 ↪o MIdx) :
    ⟪fermionCreate (toLex (p, x 0))
        (fermionCreate (toLex (p, x 1)) (fockVacuum (Lex (Fin 2 × MIdx)))),
      fermionCreate (toLex (p, y 0))
        (fermionCreate (toLex (p, y 1)) (fockVacuum _))⟫_ℂ =
      if x 0 = y 0 ∧ x 1 = y 1 then 1 else 0 := by
  have hx : toLex (p, x 0) < toLex (p, x 1) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, x.strictMono Fin.zero_lt_one⟩)
  have hy : toLex (p, y 0) < toLex (p, y 1) :=
    Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, y.strictMono Fin.zero_lt_one⟩)
  rw [inner_fermionCreate_pair_of_lt hx hy]
  simp [toLex.injective.eq_iff]

private theorem inner_bunching_fock_self (a : Fin 2 ↪o MIdx) :
    ⟪fermionCreate (toLex ((0 : Fin 2), a 0))
        (fermionCreate (toLex ((0 : Fin 2), a 1)) (fockVacuum (Lex (Fin 2 × MIdx)))) -
      fermionCreate (toLex ((1 : Fin 2), a 0))
        (fermionCreate (toLex ((1 : Fin 2), a 1)) (fockVacuum _)),
      fermionCreate (toLex ((0 : Fin 2), a 0))
        (fermionCreate (toLex ((0 : Fin 2), a 1)) (fockVacuum _)) -
      fermionCreate (toLex ((1 : Fin 2), a 0))
        (fermionCreate (toLex ((1 : Fin 2), a 1)) (fockVacuum _))⟫_ℂ = 2 := by
  have h01 : ∀ x y : Fin 2 ↪o MIdx, ⟪fermionCreate (toLex ((0 : Fin 2), x 0))
      (fermionCreate (toLex ((0 : Fin 2), x 1)) (fockVacuum (Lex (Fin 2 × MIdx)))),
      fermionCreate (toLex ((1 : Fin 2), y 0))
        (fermionCreate (toLex ((1 : Fin 2), y 1)) (fockVacuum _))⟫_ℂ = 0 := fun x y ↦
    inner_port_pair_ne (by decide) (x 0) (x 1) (y 0) (y 1)
  have h10 : ∀ x y : Fin 2 ↪o MIdx, ⟪fermionCreate (toLex ((1 : Fin 2), x 0))
      (fermionCreate (toLex ((1 : Fin 2), x 1)) (fockVacuum (Lex (Fin 2 × MIdx)))),
      fermionCreate (toLex ((0 : Fin 2), y 0))
        (fermionCreate (toLex ((0 : Fin 2), y 1)) (fockVacuum _))⟫_ℂ = 0 := fun x y ↦
    inner_port_pair_ne (by decide) (x 0) (x 1) (y 0) (y 1)
  simp only [inner_sub_left, inner_sub_right, h01, h10, inner_bunching_fock_same,
    and_self, ↓reduceIte]
  norm_num

private theorem inner_bunching_fock_ne {a a' : Fin 2 ↪o MIdx} (hne : a' ≠ a) :
    ⟪fermionCreate (toLex ((0 : Fin 2), a' 0))
        (fermionCreate (toLex ((0 : Fin 2), a' 1)) (fockVacuum (Lex (Fin 2 × MIdx)))) -
      fermionCreate (toLex ((1 : Fin 2), a' 0))
        (fermionCreate (toLex ((1 : Fin 2), a' 1)) (fockVacuum _)),
      fermionCreate (toLex ((0 : Fin 2), a 0))
        (fermionCreate (toLex ((0 : Fin 2), a 1)) (fockVacuum _)) -
      fermionCreate (toLex ((1 : Fin 2), a 0))
        (fermionCreate (toLex ((1 : Fin 2), a 1)) (fockVacuum _))⟫_ℂ = 0 := by
  have hnot : ¬(a' 0 = a 0 ∧ a' 1 = a 1) := by
    rintro ⟨h0, h1⟩
    apply hne
    ext i
    fin_cases i <;> assumption
  have h01 : ∀ x y : Fin 2 ↪o MIdx, ⟪fermionCreate (toLex ((0 : Fin 2), x 0))
      (fermionCreate (toLex ((0 : Fin 2), x 1)) (fockVacuum (Lex (Fin 2 × MIdx)))),
      fermionCreate (toLex ((1 : Fin 2), y 0))
        (fermionCreate (toLex ((1 : Fin 2), y 1)) (fockVacuum _))⟫_ℂ = 0 := fun x y ↦
    inner_port_pair_ne (by decide) (x 0) (x 1) (y 0) (y 1)
  have h10 : ∀ x y : Fin 2 ↪o MIdx, ⟪fermionCreate (toLex ((1 : Fin 2), x 0))
      (fermionCreate (toLex ((1 : Fin 2), x 1)) (fockVacuum (Lex (Fin 2 × MIdx)))),
      fermionCreate (toLex ((0 : Fin 2), y 0))
        (fermionCreate (toLex ((0 : Fin 2), y 1)) (fockVacuum _))⟫_ℂ = 0 := fun x y ↦
    inner_port_pair_ne (by decide) (x 0) (x 1) (y 0) (y 1)
  simp only [inner_sub_left, inner_sub_right, h01, h10, inner_bunching_fock_same,
    ite_eq_right_iff.mpr (fun H ↦ absurd H hnot)]
  norm_num

/-- Eq. (456):
`P_{Fermion bunching} = (2 / 4) * ∑_{j₁ < j₂} ‖|j₁ ψ⟩⊗|j₂ ψ⟩ - |j₂ ψ⟩⊗|j₁ ψ⟩‖²`. -/
theorem fermionBunchingProb_eq_sum_antisym_norm_sq
    (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    fermionBunchingProb bM ψ =
      (2 / 4 : ℝ) * ∑ a : Fin 2 ↪o MIdx,
        ‖projectedR (bM (a 0)) ψ ⊗ₜ[ℂ] projectedR (bM (a 1)) ψ -
          projectedR (bM (a 1)) ψ ⊗ₜ[ℂ] projectedR (bM (a 0)) ψ‖ ^ 2 := by
  rw [fermionBunchingProb_def, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    RCLike.re_to_complex, bunchingState_eq_sum_orderEmb, inner_sum]
  have hsum : (∑ a : Fin 2 ↪o MIdx, ⟪∑ a' : Fin 2 ↪o MIdx,
      (fermionCreate (toLex ((0 : Fin 2), a' 0))
          (fermionCreate (toLex ((0 : Fin 2), a' 1)) (fockVacuum _)) -
        fermionCreate (toLex ((1 : Fin 2), a' 0))
          (fermionCreate (toLex ((1 : Fin 2), a' 1)) (fockVacuum _))) ⊗ₜ[ℂ]
        ((1 / 2 : ℂ) •
          (projectedR (bM (a' 0)) ψ ⊗ₜ[ℂ] projectedR (bM (a' 1)) ψ -
           projectedR (bM (a' 1)) ψ ⊗ₜ[ℂ] projectedR (bM (a' 0)) ψ)),
      (fermionCreate (toLex ((0 : Fin 2), a 0))
          (fermionCreate (toLex ((0 : Fin 2), a 1)) (fockVacuum _)) -
        fermionCreate (toLex ((1 : Fin 2), a 0))
          (fermionCreate (toLex ((1 : Fin 2), a 1)) (fockVacuum _))) ⊗ₜ[ℂ]
        ((1 / 2 : ℂ) •
          (projectedR (bM (a 0)) ψ ⊗ₜ[ℂ] projectedR (bM (a 1)) ψ -
           projectedR (bM (a 1)) ψ ⊗ₜ[ℂ] projectedR (bM (a 0)) ψ))⟫_ℂ) =
      (2 / 4 : ℂ) * ∑ a : Fin 2 ↪o MIdx,
        ⟪projectedR (bM (a 0)) ψ ⊗ₜ[ℂ] projectedR (bM (a 1)) ψ -
          projectedR (bM (a 1)) ψ ⊗ₜ[ℂ] projectedR (bM (a 0)) ψ,
         projectedR (bM (a 0)) ψ ⊗ₜ[ℂ] projectedR (bM (a 1)) ψ -
          projectedR (bM (a 1)) ψ ⊗ₜ[ℂ] projectedR (bM (a 0)) ψ⟫_ℂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_inner, Finset.sum_eq_single a]
    · rw [TensorProduct.inner_tmul, inner_bunching_fock_self, inner_smul_left, inner_smul_right]
      have hquarter : (starRingEnd ℂ) (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by
        simp only [map_div₀, map_one, map_ofNat]
        norm_num
      rw [← mul_assoc _ _ ⟪_, _⟫_ℂ, ← mul_assoc 2 _ _, hquarter]
      ring
    · intro a' _ ha'
      rw [TensorProduct.inner_tmul, inner_bunching_fock_ne ha', zero_mul]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [hsum]
  have h24 : (2 / 4 : ℂ) = ((2 / 4 : ℝ) : ℂ) := by norm_num
  rw [h24, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← RCLike.re_to_complex, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

private theorem norm_sq_tmul_sub_swap (u v : HR) :
    ‖u ⊗ₜ[ℂ] v - v ⊗ₜ[ℂ] u‖ ^ 2 =
      2 * (⟪u, u⟫_ℂ * ⟪v, v⟫_ℂ - ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  have hcalc :
      ⟪u ⊗ₜ[ℂ] v - v ⊗ₜ[ℂ] u, u ⊗ₜ[ℂ] v - v ⊗ₜ[ℂ] u⟫_ℂ =
        (2 : ℝ) * (⟪u, u⟫_ℂ * ⟪v, v⟫_ℂ - ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ) := by
    simp only [inner_sub_left, inner_sub_right, TensorProduct.inner_tmul]
    push_cast
    ring
  rw [hcalc, Complex.re_ofReal_mul]

/-- Eqs. (457)–(461): `P_{Fermion bunching}` equals the sum of 2×2 Gram determinants of
`|j₁ ψ⟩, |j₂ ψ⟩` over `j₁ < j₂`. -/
theorem fermionBunchingProb_eq_sum_det (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    fermionBunchingProb bM ψ =
      ∑ a : Fin 2 ↪o MIdx,
        (⟪projectedR (bM (a 0)) ψ, projectedR (bM (a 0)) ψ⟫_ℂ *
          ⟪projectedR (bM (a 1)) ψ, projectedR (bM (a 1)) ψ⟫_ℂ -
         ⟪projectedR (bM (a 0)) ψ, projectedR (bM (a 1)) ψ⟫_ℂ *
          ⟪projectedR (bM (a 1)) ψ, projectedR (bM (a 0)) ψ⟫_ℂ).re := by
  rw [fermionBunchingProb_eq_sum_antisym_norm_sq]
  simp_rw [norm_sq_tmul_sub_swap]
  rw [← Finset.mul_sum]
  ring

omit [LinearOrder MIdx] in
/-- Direct 2×2 Gram determinant expansion of `projectedWedgePairing bM ψ a` at `r = 2` from
`Defs.lean` and `exteriorPower.toTensorPower_apply_ιMulti` + `TensorPower.pairingDual_tprod_tprod`.
-/
theorem projectedWedgePairing_two (bM : OrthonormalBasis MIdx ℂ HM)
    (ψ : HM ⊗[ℂ] HR) (a : Fin 2 → MIdx) :
    projectedWedgePairing bM ψ a =
      ⟪projectedR (bM (a 0)) ψ, projectedR (bM (a 0)) ψ⟫_ℂ *
        ⟪projectedR (bM (a 1)) ψ, projectedR (bM (a 1)) ψ⟫_ℂ -
      ⟪projectedR (bM (a 0)) ψ, projectedR (bM (a 1)) ψ⟫_ℂ *
        ⟪projectedR (bM (a 1)) ψ, projectedR (bM (a 0)) ψ⟫_ℂ := by
  rw [projectedWedgePairing_def, evalBraWedge_def, braWedge_def, ketTensor_def,
    exteriorPower.toTensorPower_apply_ιMulti, map_sum]
  change (∑ σ : Equiv.Perm (Fin 2), (TensorPower.pairingDual ℂ HR 2)
      (Equiv.Perm.sign σ • PiTensorProduct.tprod ℂ fun i ↦
        braDual (projectedR (bM (a (σ i))) ψ)))
      (PiTensorProduct.tprod ℂ fun k ↦ projectedR (bM (a k)) ψ) = _
  simp only [LinearMap.sum_apply, Units.smul_def, map_zsmul, LinearMap.smul_apply,
    TensorPower.pairingDual_tprod_tprod, braDual_apply]
  have hdet :
      (∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) •
        ∏ i : Fin 2, ⟪projectedR (bM (a (σ i))) ψ, projectedR (bM (a i)) ψ⟫_ℂ) =
      (Matrix.of fun i j : Fin 2 ↦
        ⟪projectedR (bM (a i)) ψ, projectedR (bM (a j)) ψ⟫_ℂ).det := by
    rw [Matrix.det_apply]
    simp only [Units.smul_def, Matrix.of_apply]
  rw [hdet, Matrix.det_fin_two]
  rfl

/-- Eq. (462): `P_{Fermion bunching}` equals the second-order collective squared volume `|v₂|²`
(`higherOrderVolumeSq bM ψ 2`). -/
theorem fermionBunchingProb_eq_higherOrderVolumeSq_two
    (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    fermionBunchingProb bM ψ = higherOrderVolumeSq bM ψ 2 := by
  rw [fermionBunchingProb_eq_sum_det, higherOrderVolumeSq_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [projectedWedgePairing_two]

/-- Line 468: for any unentangled (product) state `ψ = x ⊗ₜ[ℂ] y`, `bunchingState` vanishes. -/
theorem bunchingState_tmul_eq_zero (bM : OrthonormalBasis MIdx ℂ HM) (x : HM) (y : HR) :
    bunchingState bM (x ⊗ₜ[ℂ] y) = 0 := by
  rw [bunchingState_eq_sum_orderEmb]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  simp only [projectedR_tmul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul,
    mul_comm ⟪bM (a 0), x⟫_ℂ ⟪bM (a 1), x⟫_ℂ, sub_self, smul_zero, TensorProduct.tmul_zero]

/-- Line 468: fermion bunching vanishes (`P_{Fermion bunching} = 0`) on product states. -/
theorem fermionBunchingProb_tmul_eq_zero (bM : OrthonormalBasis MIdx ℂ HM) (x : HM) (y : HR) :
    fermionBunchingProb bM (x ⊗ₜ[ℂ] y) = 0 := by
  rw [fermionBunchingProb_def, bunchingState_tmul_eq_zero, norm_zero, sq, mul_zero]

/-- For any normalized bipartite state `ψ`, `P_{Fermion bunching}` equals the second-order
entanglement measure `Q̃_M^(2)`. -/
theorem fermionBunchingProb_eq_entanglementMeasureQ2 {RIdx : Type*} [Fintype RIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    fermionBunchingProb bM ψ = entanglementMeasureQ2 bM bR ψ := by
  rw [fermionBunchingProb_eq_higherOrderVolumeSq_two,
    entanglementMeasureQ2_eq_higherOrderVolumeSq_two bM bR hψ]

/-- For any normalized bipartite state `ψ`, `P_{Fermion bunching} = (1 / 2) * S_L(ρ_M)`. -/
theorem fermionBunchingProb_eq_half_linearEntropy {RIdx : Type*} [Fintype RIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    fermionBunchingProb bM ψ = (1 / 2 : ℝ) * (reducedDensityMatrix bM bR ψ).linearEntropy := by
  rw [fermionBunchingProb_eq_entanglementMeasureQ2 bM bR hψ, entanglementMeasureQ2_def]

/-- For any normalized bipartite state `ψ`,
`P_{Fermion bunching} = (1 / 2) * (1 - exp (-H^(2)(ρ_M)))`. -/
theorem fermionBunchingProb_eq_half_one_sub_exp_neg_renyiTwo {RIdx : Type*} [Fintype RIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    fermionBunchingProb bM ψ =
      (1 / 2 : ℝ) * (1 - Real.exp (-renyiTwoEntropy (reducedDensityMatrix bM bR ψ))) := by
  rw [fermionBunchingProb_eq_entanglementMeasureQ2 bM bR hψ,
    entanglementMeasureQ2_eq_half_one_sub_exp_neg_renyiTwo bM bR hψ]

/-- For any normalized bipartite state `ψ`, `P_{Fermion bunching}` equals the second elementary
symmetric polynomial `e_2(λ)` of the eigenvalues of `ρ_M`. -/
theorem fermionBunchingProb_eq_esymm_two {RIdx : Type*} [Fintype RIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    fermionBunchingProb bM ψ =
      (Finset.univ.val.map (isHermitian_reducedDensityMatrix bM bR ψ).eigenvalues).esymm 2 := by
  rw [fermionBunchingProb_eq_entanglementMeasureQ2 bM bR hψ,
    entanglementMeasureQ2_eq_esymm_two bM bR hψ]

/-- Dimension bound for normalized states: `P_{Fermion bunching} ≤ (1 / 2) * (1 - 1 / n)`. -/
theorem fermionBunchingProb_le [FiniteDimensional ℂ HR]
    (bM : OrthonormalBasis MIdx ℂ HM)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    fermionBunchingProb bM ψ ≤ (1 / 2 : ℝ) * (1 - (Fintype.card MIdx : ℝ)⁻¹) := by
  let bR := stdOrthonormalBasis ℂ HR
  have hdm := isDensityMatrix_reducedDensityMatrix bM bR hψ
  rw [fermionBunchingProb_eq_half_linearEntropy bM bR hψ]
  nlinarith [hdm.linearEntropy_le]

/-- Universal upper bound for normalized states: `P_{Fermion bunching} < 1 / 2`. -/
theorem fermionBunchingProb_lt_half [FiniteDimensional ℂ HR]
    (bM : OrthonormalBasis MIdx ℂ HM)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    fermionBunchingProb bM ψ < (1 / 2 : ℝ) := by
  let bR := stdOrthonormalBasis ℂ HR
  have hdm := isDensityMatrix_reducedDensityMatrix bM bR hψ
  have : Nonempty MIdx := hdm.nonempty
  have hinv : (0 : ℝ) < (Fintype.card MIdx : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hle := fermionBunchingProb_le bM hψ
  nlinarith

/-- For a normalized state `ψ`, fermion bunching vanishes iff `ρ_M` is pure (`purity = 1`). -/
theorem fermionBunchingProb_eq_zero_iff_purity_eq_one {RIdx : Type*} [Fintype RIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    fermionBunchingProb bM ψ = 0 ↔ (reducedDensityMatrix bM bR ψ).purity = 1 := by
  rw [fermionBunchingProb_eq_half_linearEntropy bM bR hψ, Matrix.linearEntropy_def]
  constructor <;> intro h <;> linarith

/-- Fermion bunching probability is invariant under arbitrary subsystem orthonormal basis
changes. -/
theorem fermionBunchingProb_eq_of_orthonormalBasis
    [FiniteDimensional ℂ HR] {MIdx₁ MIdx₂ : Type*}
    [Fintype MIdx₁] [Fintype MIdx₂] [LinearOrder MIdx₁] [LinearOrder MIdx₂]
    (bM₁ : OrthonormalBasis MIdx₁ ℂ HM) (bM₂ : OrthonormalBasis MIdx₂ ℂ HM)
    (ψ : HM ⊗[ℂ] HR) :
    fermionBunchingProb bM₁ ψ = fermionBunchingProb bM₂ ψ := by
  rw [fermionBunchingProb_eq_higherOrderVolumeSq_two,
    fermionBunchingProb_eq_higherOrderVolumeSq_two]
  exact higherOrderVolumeSq_eq_of_orthonormalBasis bM₁ bM₂ ψ 2

end BunchingProbability

section NonVacuity

/-- Non-vacuity check on a maximally entangled Bell state in `EuclideanSpace ℂ (Fin 2)`:
`fermionBunchingProb` equals `1 / 4` on the Bell state and `0` on a product state. -/
theorem fermionBunchingProb_bellState_pos :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    let e₀ := b 0
    let e₁ := b 1
    let ψBell : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (e₀ ⊗ₜ[ℂ] e₀ + e₁ ⊗ₜ[ℂ] e₁)
    fermionBunchingProb b ψBell = (1 / 4 : ℝ) ∧ fermionBunchingProb b (e₀ ⊗ₜ[ℂ] e₀) = 0 := by
  intro b e₀ e₁ ψBell
  refine ⟨?_, fermionBunchingProb_tmul_eq_zero b e₀ e₀⟩
  rw [fermionBunchingProb_eq_sum_det]
  have huniq : ∀ a : Fin 2 ↪o Fin 2, a = RelEmbedding.refl (· ≤ ·) := fun a ↦ by
    have hlt : (a 0).val < (a 1).val := a.strictMono Fin.zero_lt_one
    have h0 := (a 0).isLt
    have h1 := (a 1).isLt
    have ha0 : a 0 = 0 := Fin.ext (by omega)
    have ha1 : a 1 = 1 := Fin.ext (by omega)
    ext i
    fin_cases i
    · simpa using congrArg Fin.val ha0
    · simpa using congrArg Fin.val ha1
  have hsum : (∑ a : Fin 2 ↪o Fin 2,
      (⟪projectedR (b (a 0)) ψBell, projectedR (b (a 0)) ψBell⟫_ℂ *
        ⟪projectedR (b (a 1)) ψBell, projectedR (b (a 1)) ψBell⟫_ℂ -
       ⟪projectedR (b (a 0)) ψBell, projectedR (b (a 1)) ψBell⟫_ℂ *
        ⟪projectedR (b (a 1)) ψBell, projectedR (b (a 0)) ψBell⟫_ℂ).re) =
      (⟪projectedR e₀ ψBell, projectedR e₀ ψBell⟫_ℂ *
        ⟪projectedR e₁ ψBell, projectedR e₁ ψBell⟫_ℂ -
       ⟪projectedR e₀ ψBell, projectedR e₁ ψBell⟫_ℂ *
        ⟪projectedR e₁ ψBell, projectedR e₀ ψBell⟫_ℂ).re := by
    rw [Finset.sum_eq_single (RelEmbedding.refl (· ≤ ·))]
    · rfl
    · intro a _ ha; exact absurd (huniq a) ha
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  have hp0 : projectedR e₀ ψBell = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • e₀ := by
    simp [ψBell, e₀, e₁, b.inner_eq_ite]
  have hp1 : projectedR e₁ ψBell = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • e₁ := by
    simp [ψBell, e₀, e₁, b.inner_eq_ite]
  rw [hp0, hp1]
  have he00 : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
  have he11 : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁]
  have he01 : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, b.inner_eq_ite]
  have he10 : ⟪e₁, e₀⟫_ℂ = 0 := by simp [e₀, e₁, b.inner_eq_ite]
  simp only [inner_smul_left, inner_smul_right, he00, he11, he01, he10, mul_one, mul_zero,
    sub_zero, map_inv₀, Complex.conj_ofReal]
  have hpow : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
      (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = (1 / 4 : ℂ) := by
    rw [inv_sqrt_two_mul_self]; norm_num
  rw [hpow]
  norm_num

end NonVacuity

end Papers.arxiv_2409_17236
