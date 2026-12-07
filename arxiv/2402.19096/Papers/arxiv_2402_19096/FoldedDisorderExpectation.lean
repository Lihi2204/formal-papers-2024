module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v2), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.DoubleMomentum
public import Papers.arxiv_2402_19096.FloquetTransfer
public import Papers.arxiv_2402_19096.FoldedTransfer
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Tactic.FinCases

/-!
# Disorder-Averaged Space-Time Folded Expectations (`eq:appn2`, `eq:expansionterm`, `eq:TtoB`)

Connects the inhomogeneous chain of disorder-averaged SFF transfer matrices
`sffTransferMatrix t (Vs c) (Ws c) μ u v` in the `(0, 0)` double-momentum sector to the
`Measure.pi` ensemble average of space-time folded transfer-matrix traces `foldedTransferBZero` and
`foldedTransferBTau`, via boundary-channel fixed-point telescoping and Fubini factorization.

## Main declarations
- `cellForward_eq_cellForwardTransfer`, `sffTransferMatrix_dirac_one_eq_cellSpaceTransfer`,
  `cellChain_zero_expectation_eq_folded_ratio`: deterministic (`cellSpaceTransfer`) chain to
  folded-trace ratio reduction.
- `leftDisorderOp_mulVec_doubleMomentumZero`: both-sided fixed-point property of the left-qubit
  disorder factor `OL` on `|Y^{(0)}\rangle`.
- `sffChain_zero_expectation_eq_folded_ratio`, `sffCell_zero_expectation_eq_folded_ratio`:
  exact disorder-averaged `(0, 0)` expectation identities equating `sffTransferMatrix` chains
  to `Measure.pi` / `μ^4` integrals of `tr(B_{n,0}^t)` and `tr(B_{n,\tau}^t)`.

## Source correspondence
- `arxiv_draft_1.tex` (`arXiv:2402.19096v2`), Sec. 5
  (`sec:discussion`, Eqs. `eq:appn2`, `eq:expansionterm`, `eq:TtoB`, lines 1198–1438).
-/

public section

namespace Papers.arxiv_2402_19096

open Matrix Complex MeasureTheory
open scoped Kronecker

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
private abbrev M4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-! ### 1. Deterministic `cellSpaceTransfer` Folded-Ratio Reduction -/

/-- Exact identification of `cellForwardTransfer` with `cellForward` for single-site unitary
gates `(uO, vO, uE, vE)` folded into `(V, W)`. -/
theorem cellForward_eq_cellForwardTransfer (t : ℕ) [NeZero t]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (uO vO uE vE : Matrix (Fin 2) (Fin 2) ℂ) :
    cellForwardTransfer V W uO vO uE vE t =
      cellForward (V * (uO ⊗ₖ vO)) (W * (uE ⊗ₖ vE)) t := by
  rw [cellForwardTransfer_def, cellForward_def]
  simp_rw [reshuffleGate_mul_kronecker, ← evenBrickLayer_mul, Matrix.mul_assoc]

/-- Deterministic (`Measure.dirac ()`, `u = v = 1`) transfer matrix `sffTransferMatrix` equals
`cellSpaceTransfer`. -/
theorem sffTransferMatrix_dirac_one_eq_cellSpaceTransfer (t : ℕ) [NeZero t]
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    sffTransferMatrix t V W (Measure.dirac ())
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ))
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      cellSpaceTransfer V W t := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hevL : evenBrickLayer (fun _ : Fin t ↦ (1 : M2) ⊗ₖ (1 : M2)) = 1 := by
    rw [Matrix.one_kronecker_one]
    ext σ τ
    rw [evenBrickLayer_apply, Matrix.one_apply]
    by_cases h : σ = τ
    · subst h; simp
    · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
      have hne : ∃ k : Fin t, pairEquiv t σ k ≠ pairEquiv t τ k := by
        by_contra hall; push Not at hall
        exact h ((pairEquiv t).injective (funext hall))
      rcases hne with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k)
        (by rw [Matrix.one_apply, ite_eq_right_iff.mpr fun heq ↦ absurd heq hk])
  have hO : disorderChannel (Measure.dirac ()) (fun _ ↦ (1 : M2)) (fun _ ↦ (1 : M2)) t = 1 := by
    have hfactor : ∀ M : Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
        ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ,
        matrixExpectation (Measure.dirac ()) (fun _ ↦ M) = M := fun M ↦ by
      ext i j; simp [matrixExpectation_apply]
    rw [disorderChannel_def]
    simp_rw [hfactor, hevL, conjMat_one, Matrix.one_kronecker_one, Matrix.one_mul]
  have hST : conjMat (siteShift (2 * t))ᴴ = (siteShift (2 * t))ᵀ := by
    ext σ ρ; simp [conjMat_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [sffTransferMatrix_def]
  dsimp only
  rw [hO, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one, cellSpaceTransfer_def,
    cellForward_def]
  dsimp only
  rw [conjMat_mul, conjMat_mul, conjMat_mul, hST, Matrix.mul_kronecker_mul,
    Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

private lemma cellForward_comm_siteShift_two_mul (t : ℕ) [NeZero t] (τ : ℕ) (V W : M4) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    Commute (siteShift (2 * t) ^ (2 * τ)) (cellForward V W t) := by
  dsimp only
  have hS := siteShift_mem_unitaryGroup (2 * t)
  have hSS : Commute (siteShift (2 * t) ^ (2 * τ)) (siteShift (2 * t)) := by
    dsimp [Commute, SemiconjBy]; rw [← pow_succ', ← pow_succ]
  have hSSH : Commute (siteShift (2 * t) ^ (2 * τ)) (siteShift (2 * t))ᴴ := by
    have h1 : siteShift (2 * t) * (siteShift (2 * t))ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS
    have h2 : (siteShift (2 * t))ᴴ * siteShift (2 * t) = 1 := Matrix.mem_unitaryGroup_iff'.mp hS
    exact Commute.pow_left (h1.trans h2.symm) _
  rw [cellForward_def]
  exact ((siteShift_two_mul_comm_evenBrickLayer t τ _).mul_right hSS |>.mul_right
    (siteShift_two_mul_comm_evenBrickLayer t τ _)).mul_right hSSH

private lemma cellSpaceTransfer_comm_doubleMomentumZero (t : ℕ) [NeZero t] (V W : M4) :
    Commute (doubleMomentumProj t 0 ⊗ₖ (1 : Matrix (Fin (2 * t) → Fin 2) _ ℂ))
      (cellSpaceTransfer V W t) := by
  have : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hF : Commute (doubleMomentumProj t 0) (cellForward V W t) := by
    rw [doubleMomentumProj_def]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun τ _ ↦ Commute.smul_left
      (cellForward_comm_siteShift_two_mul t τ.1 V W) _) _
  dsimp [Commute, SemiconjBy] at hF ⊢
  rw [cellSpaceTransfer_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hF,
    Matrix.one_mul, Matrix.mul_one]

private lemma siteShift_two_mul_conjTranspose_eq (t : ℕ) [NeZero t] (τ : Fin t) :
    let : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
    (siteShift (2 * t) ^ (2 * τ.1))ᴴ = siteShift (2 * t) ^ (2 * (-τ).1) := by
  dsimp only
  have hU : siteShift (2 * t) ^ (2 * τ.1) ∈ Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ :=
    Submonoid.pow_mem _ (siteShift_mem_unitaryGroup (2 * t)) (2 * τ.1)
  have h1 : (siteShift (2 * t) ^ (2 * τ.1))ᴴ * siteShift (2 * t) ^ (2 * τ.1) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hU
  have hpow : siteShift (2 * t) ^ (2 * τ.1) * siteShift (2 * t) ^ (2 * (-τ).1) = 1 := by
    rw [← pow_add, ← mul_add]
    have hmod : (τ.1 + (-τ).1) % t = 0 := by rw [← Fin.val_add, add_neg_cancel, Fin.val_zero]
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have heq : 2 * (τ.1 + (-τ).1) = (2 * t) * q := by rw [hq]; ring
    rw [heq, pow_mul, siteShift_pow_two_mul_t t, one_pow]
  calc (siteShift (2 * t) ^ (2 * τ.1))ᴴ
      = (siteShift (2 * t) ^ (2 * τ.1))ᴴ *
          (siteShift (2 * t) ^ (2 * τ.1) * siteShift (2 * t) ^ (2 * (-τ).1)) := by
        rw [hpow, Matrix.mul_one]
    _ = ((siteShift (2 * t) ^ (2 * τ.1))ᴴ * siteShift (2 * t) ^ (2 * τ.1)) *
          siteShift (2 * t) ^ (2 * (-τ).1) := by simp only [Matrix.mul_assoc]
    _ = siteShift (2 * t) ^ (2 * (-τ).1) := by rw [h1, Matrix.one_mul]

/-- Exact folded-transfer ratio formula for the `(0, 0)`-sector expectation of an `n`-cell chain
`M = \prod_c T_{cell}(V_c, W_c)` (Eqs. `eq:expansionterm`, `eq:TtoB`, `1420`). -/
theorem cellChain_zero_expectation_eq_folded_ratio (n t : ℕ) (hn : 0 < n) [NeZero t]
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    let M := (List.ofFn fun c : Fin n ↦ cellSpaceTransfer (V c) (W c) t).prod
    let Y₀ := doubleMomentumProj t 0
    (star (opToState Y₀) ⬝ᵥ (M *ᵥ opToState Y₀)) / (star (opToState Y₀) ⬝ᵥ opToState Y₀) =
      (((foldedTransferBZero n hn V W ^ t).trace +
          ∑ k : Fin (t - 1),
            (foldedTransferBTau n (k.1 + 1) hn (Nat.succ_pos k.1) V W ^ t).trace) /
        (1 + (2 : ℂ) ^ (-(2 * t : ℤ)) *
          ∑ k : Fin (t - 1), (2 : ℂ) ^ (2 * Nat.gcd t (k.1 + 1)))) := by
  intro M Y₀
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hcomm : Commute (Y₀ ⊗ₖ (1 : Matrix (Fin (2 * t) → Fin 2) _ ℂ)) M :=
    Commute.list_prod_right _ _ fun A hA ↦ by
      rcases List.mem_ofFn.mp hA with ⟨c, rfl⟩
      exact cellSpaceTransfer_comm_doubleMomentumZero t (V c) (W c)
  rw [doubleMomentum_zero_expectation_eq_sum_shift t M hcomm]
  let v₁ : (Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2) → ℂ :=
    opToState (1 : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ)
  have htpos : 0 < t := NeZero.pos t
  let eSplit : Fin t ≃ Option (Fin (t - 1)) :=
    { toFun := fun τ ↦ if h : τ.1 = 0 then none else some ⟨τ.1 - 1, by omega⟩
      invFun := fun o ↦ match o with | none => 0 | some k => ⟨k.1 + 1, by omega⟩
      left_inv := fun τ ↦ by
        by_cases h : τ.1 = 0
        · simp [h, Fin.ext_iff]
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega
      right_inv := fun o ↦ by
        cases o with
        | none => simp
        | some k => simp }
  have hnum_neg :
      (∑ τ : Fin t, star v₁ ⬝ᵥ (M *ᵥ opToState (siteShift (2 * t) ^ (2 * τ.1)))) =
        (2 : ℂ) ^ (2 * t) * ((foldedTransferBZero n hn V W ^ t).trace +
          ∑ k : Fin (t - 1),
            (foldedTransferBTau n (k.1 + 1) hn (Nat.succ_pos k.1) V W ^ t).trace) := by
    calc (∑ τ : Fin t, star v₁ ⬝ᵥ (M *ᵥ opToState (siteShift (2 * t) ^ (2 * τ.1))))
        = ∑ τ : Fin t, star v₁ ⬝ᵥ (M *ᵥ opToState ((siteShift (2 * t) ^ (2 * τ.1))ᴴ)) := by
          refine (Fintype.sum_equiv (Equiv.neg (Fin t)) _ _ fun τ ↦ ?_).symm
          rw [Equiv.neg_apply, siteShift_two_mul_conjTranspose_eq]
      _ = star v₁ ⬝ᵥ (M *ᵥ opToState (1 : Matrix (Fin (2 * t) → Fin 2) _ ℂ)) +
          ∑ k : Fin (t - 1), star v₁ ⬝ᵥ (M *ᵥ opToState
            ((siteShift (2 * t) ^ (2 * (k.1 + 1)))ᴴ)) := by
          rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_option]
          simp [eSplit]
      _ = (2 : ℂ) ^ (2 * t) * (foldedTransferBZero n hn V W ^ t).trace +
          ∑ k : Fin (t - 1), (2 : ℂ) ^ (2 * t) *
            (foldedTransferBTau n (k.1 + 1) hn (Nat.succ_pos k.1) V W ^ t).trace := by
          rw [cellSpaceTransfer_eq_foldedTransferBZero n t hn V W]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact cellSpaceTransfer_eq_foldedTransferBTau n t (k.1 + 1) hn (Nat.succ_pos k.1) V W
      _ = _ := by rw [← Finset.mul_sum, ← mul_add]
  have hden_eq :
      (∑ τ : Fin t, star v₁ ⬝ᵥ opToState (siteShift (2 * t) ^ (2 * τ.1))) =
        (2 : ℂ) ^ (2 * t) * (1 + (2 : ℂ) ^ (-(2 * t : ℤ)) *
          ∑ k : Fin (t - 1), (2 : ℂ) ^ (2 * Nat.gcd t (k.1 + 1))) := by
    have hsplit :
        (∑ τ : Fin t, star v₁ ⬝ᵥ opToState (siteShift (2 * t) ^ (2 * τ.1))) =
          (2 : ℂ) ^ (2 * t) + ∑ k : Fin (t - 1), (2 : ℂ) ^ (2 * Nat.gcd t (k.1 + 1)) := by
      have h0 : (eSplit.symm none).1 = 0 := rfl
      have hs : ∀ k : Fin (t - 1), (eSplit.symm (some k)).1 = k.1 + 1 := fun _ ↦ rfl
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_option, h0]
      simp_rw [hs]
      rw [star_opToState_one_dotProduct_siteShift_pow t 0, Nat.gcd_zero_right]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact star_opToState_one_dotProduct_siteShift_pow t (k.1 + 1)
    have hz : (2 : ℂ) ^ (2 * t) * (2 : ℂ) ^ (-(2 * t : ℤ)) = 1 := by
      rw [← zpow_natCast (2 : ℂ) (2 * t), ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
      push_cast
      rw [add_neg_cancel, zpow_zero]
    rw [hsplit, mul_add, mul_one, ← mul_assoc, hz, one_mul]
  rw [hnum_neg, hden_eq, mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]

/-! ### 2. Left Disorder Operator Fixed-Point Property and Chain Telescoping -/

private lemma unitary_entry_norm_le_one' {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (i j : m) : ‖U i j‖ ≤ 1 := by
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have h1 : (U * Uᴴ) i i = 1 := by simp [hUU]
  have hre : ∑ k : m, ((U i k).re * (U i k).re + (U i k).im * (U i k).im) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_re] using
      congrArg Complex.re h1
  have hsum : ∑ k : m, ‖U i k‖ ^ 2 = (1 : ℝ) := by
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).symm.trans hre
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hj : ‖U i j‖ ^ 2 ≤ (1 : ℝ) := by
    rw [← hsum]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖U i k‖) (Finset.mem_univ j)
  nlinarith [norm_nonneg (U i j)]

private lemma leftBrickLayer_mem_unitaryGroup (t : ℕ) {X : M2}
    (hX : X ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    evenBrickLayer (fun _ : Fin t ↦ X ⊗ₖ (1 : M2)) ∈
      Matrix.unitaryGroup (Fin (2 * t) → Fin 2) ℂ := by
  refine evenBrickLayer_mem_unitaryGroup fun _ ↦ ?_
  rw [Matrix.mem_unitaryGroup_iff]
  change (X ⊗ₖ (1 : M2)) * (X ⊗ₖ (1 : M2))ᴴ = 1
  have hc : (X ⊗ₖ (1 : M2))ᴴ = Xᴴ ⊗ₖ 1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.one_apply, eq_comm, apply_ite star]
  have hX1 : X * Xᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hX
  rw [hc, ← Matrix.mul_kronecker_mul, hX1, Matrix.mul_one, Matrix.one_kronecker_one]

private lemma unitary_comm_kron_conj_mulVec_state {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hcomm : Commute A U) :
    (U ⊗ₖ conjMat U) *ᵥ opToState A = opToState A := by
  have hU1 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [kronecker_mulVec_opToState, ← hcomm.eq, Matrix.mul_assoc, hU1, Matrix.mul_one]

private lemma unitary_comm_kron_conj_adj_mulVec_state {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hcomm : Commute A U) :
    ((U ⊗ₖ conjMat U)ᴴ) *ᵥ opToState A = opToState A := by
  have hconj : (U ⊗ₖ conjMat U)ᴴ = Uᴴ ⊗ₖ conjMat Uᴴ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩; simp [Matrix.conjTranspose_apply, star_mul, mul_comm]
  have hU1 : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hU2 : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [hconj, kronecker_mulVec_opToState, Matrix.conjTranspose_conjTranspose]
  have hUH : Commute A Uᴴ := by
    calc A * Uᴴ = (Uᴴ * U) * A * Uᴴ := by rw [hU1, Matrix.one_mul]
      _ = Uᴴ * (U * A) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A * U) * Uᴴ := by rw [← hcomm.eq]
      _ = Uᴴ * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = Uᴴ * A := by rw [hU2, Matrix.mul_one]
  rw [← hUH.eq, Matrix.mul_assoc, hU1, Matrix.mul_one]

private lemma integrable_leftBrick_kron_conj {Ω : Type*} [MeasurableSpace Ω] (t : ℕ)
    (μ : Measure Ω) [IsFiniteMeasure μ] (u : Ω → M2) (hu : Measurable u)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) (i j) :
    Integrable (fun ω ↦
      (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2)) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2)))) i j) μ := by
  let L := fun ω ↦ evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2))
  have hm : Measurable (fun ω ↦ (L ω ⊗ₖ conjMat (L ω)) i j) := by
    simp only [L, Matrix.kroneckerMap_apply, conjMat_apply, Complex.star_def, evenBrickLayer_apply]
    exact (Finset.measurable_prod _ fun _ _ ↦
      (Matrix.measurable_apply.comp hu).mul measurable_const).mul
      (continuous_conj.measurable.comp (Finset.measurable_prod _ fun _ _ ↦
        (Matrix.measurable_apply.comp hu).mul measurable_const))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Matrix.kroneckerMap_apply, conjMat_apply, norm_mul, norm_star]
  have h1 := unitary_entry_norm_le_one' (leftBrickLayer_mem_unitaryGroup t (hu_u ω)) i.1 j.1
  have h2 := unitary_entry_norm_le_one' (leftBrickLayer_mem_unitaryGroup t (hu_u ω)) i.2 j.2
  nlinarith [norm_nonneg (L ω i.1 j.1), norm_nonneg (L ω i.2 j.2)]

private lemma matrixExpectation_mulVec_fixed' {Ω m : Type*} [MeasurableSpace Ω] [Fintype m]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Ω → Matrix m m ℂ) (v : m → ℂ)
    (hF_int : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) (hfix : ∀ ω, F ω *ᵥ v = v) :
    matrixExpectation μ F *ᵥ v = v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, matrixExpectation_apply]
  have hterm : ∀ j : m, (∫ ω, F ω i j ∂μ) * v j = ∫ ω, F ω i j * v j ∂μ := fun j ↦
    (integral_mul_const (v j) _).symm
  simp_rw [hterm]
  rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ (hF_int i j).mul_const (v j)]
  have hpt : (fun ω ↦ ∑ j : m, F ω i j * v j) = fun _ ↦ v i := funext fun ω ↦ by
    simpa [Matrix.mulVec, dotProduct] using congrFun (hfix ω) i
  rw [hpt, integral_const]
  simp

private lemma matrixExpectation_conjTranspose' {Ω m n : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → Matrix m n ℂ) (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ) :
    (matrixExpectation μ F)ᴴ = matrixExpectation μ (fun ω ↦ (F ω)ᴴ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, matrixExpectation_apply, Complex.star_def]
  exact (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm (hF j i)).symm

/-- The left-qubit disorder-averaging factor `OL` appearing in the `exactSFFTransferMatrix` /
`sffTransferMatrix` commutation relation fixes `|Y^{(0)}\rangle` on both the left and right. -/
theorem leftDisorderOp_mulVec_doubleMomentumZero {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let OL := matrixExpectation μ fun ω ↦
      evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    let v₀ := opToState (doubleMomentumProj t 0)
    OL *ᵥ v₀ = v₀ ∧ OLᴴ *ᵥ v₀ = v₀ := by
  intro OL v₀
  have hcomm : ∀ ω, Commute (doubleMomentumProj t 0)
      (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2))) := fun ω ↦ by
    rw [doubleMomentumProj_def]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun τ _ ↦ Commute.smul_left
      (siteShift_two_mul_comm_evenBrickLayer t τ.1 _) _) _
  have hint := integrable_leftBrick_kron_conj t μ u hu hu_u
  have hintH : ∀ i j, Integrable (fun ω ↦
      (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2)) ⊗ₖ
        conjMat (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2))))ᴴ i j) μ := fun i j ↦ by
    have hc := Complex.conjCLE.integrable_comp_iff.mpr (hint j i)
    simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conjCLE_apply] using hc
  refine ⟨matrixExpectation_mulVec_fixed' μ _ v₀ hint fun ω ↦
      unitary_comm_kron_conj_mulVec_state (leftBrickLayer_mem_unitaryGroup t (hu_u ω)) (hcomm ω),
    ?_⟩
  rw [matrixExpectation_conjTranspose' μ _ hint]
  exact matrixExpectation_mulVec_fixed' μ _ v₀ hintH fun ω ↦
    unitary_comm_kron_conj_adj_mulVec_state (leftBrickLayer_mem_unitaryGroup t (hu_u ω)) (hcomm ω)

private lemma mul_list_prod_telescope {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (OL : Matrix ι ι ℂ) (N : Fin n → Matrix ι ι ℂ) :
    OL * (List.ofFn fun c : Fin n ↦ N c * OL).prod =
      (List.ofFn fun c : Fin n ↦ OL * N c).prod * OL := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      ← Matrix.mul_assoc OL (N 0 * OL), ← Matrix.mul_assoc OL (N 0) OL, Matrix.mul_assoc (OL * N 0),
      ih fun c ↦ N c.succ]
    simp only [Matrix.mul_assoc]

/-! ### 3. Multi-Cell `Measure.pi` Fubini Factorization and Measurability -/

private lemma transpose_mem_unitaryGroup' {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) : Uᵀ ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hU' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj : (Uᵀ)ᴴ = (Uᴴ)ᵀ := by ext i j; simp
  change Uᵀ * (Uᵀ)ᴴ = 1
  rw [hconj, ← Matrix.transpose_mul, hU', Matrix.transpose_one]

private lemma conjTranspose_mem_unitaryGroup' {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) : Uᴴ ∈ Matrix.unitaryGroup m ℂ := by
  simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mem hU

private lemma list_ofFn_prod_apply' {Y : Type*} [Fintype Y] [DecidableEq Y]
    (n : ℕ) (A : Fin n → Matrix Y Y ℂ) (r s : Y) :
    (List.ofFn A).prod r s =
      ∑ f : {f : Fin (n + 1) → Y // f 0 = r ∧ f (Fin.last n) = s},
        ∏ i : Fin n, A i (f.1 i.castSucc) (f.1 i.succ) := by
  induction n generalizing r s with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty]
    by_cases hrs : r = s
    · subst hrs
      have : Unique {f : Fin 1 → Y // f 0 = r ∧ f (Fin.last 0) = r} :=
        ⟨⟨fun _ ↦ r, rfl, rfl⟩, fun ⟨f, hf0, _⟩ ↦
          Subtype.ext (funext fun i ↦ by fin_cases i; exact hf0)⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Fintype.sum_unique]
    · have : IsEmpty {f : Fin 1 → Y // f 0 = r ∧ f (Fin.last 0) = s} :=
        ⟨fun ⟨f, h0, h1⟩ ↦ hrs (h0.symm.trans h1)⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrs), Fintype.sum_empty]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    have hsig :
        (∑ x : Y, ∑ g : {g : Fin (n + 1) → Y // g 0 = x ∧ g (Fin.last n) = s},
          A 0 r x * ∏ i : Fin n, A i.succ (g.1 i.castSucc) (g.1 i.succ)) =
        ∑ p : (Σ y : Y, {g : Fin (n + 1) → Y // g 0 = y ∧ g (Fin.last n) = s}),
          A 0 r p.1 * ∏ i : Fin n, A i.succ (p.2.1 i.castSucc) (p.2.1 i.succ) :=
      (Fintype.sum_sigma (fun p :
          (Σ y : Y, {g : Fin (n + 1) → Y // g 0 = y ∧ g (Fin.last n) = s}) ↦
        A 0 r p.1 * ∏ i : Fin n, A i.succ (p.2.1 i.castSucc) (p.2.1 i.succ))).symm
    rw [hsig]
    let φ : (Σ y : Y, {g : Fin (n + 1) → Y // g 0 = y ∧ g (Fin.last n) = s}) →
        {f : Fin (n + 2) → Y // f 0 = r ∧ f (Fin.last (n + 1)) = s} :=
      fun ⟨_, g⟩ ↦ ⟨Fin.cons r g.1, rfl, by rw [← Fin.succ_last, Fin.cons_succ]; exact g.2.2⟩
    refine Fintype.sum_bijective φ ⟨?_, ?_⟩ _ _ fun ⟨y, g⟩ ↦ ?_
    · rintro ⟨y₁, g₁⟩ ⟨y₂, g₂⟩ h
      have hg : g₁.1 = g₂.1 := funext fun i ↦ by
        simpa [φ] using congrFun (congrArg Subtype.val h) i.succ
      have hy : y₁ = y₂ := g₁.2.1.symm.trans ((congrFun hg 0).trans g₂.2.1)
      subst hy; congr 1; exact Subtype.ext hg
    · intro f
      refine ⟨⟨f.1 1, ⟨fun i ↦ f.1 i.succ, rfl, f.2.2⟩⟩, Subtype.ext (funext fun k ↦ ?_)⟩
      refine Fin.cases ?_ (fun i ↦ rfl) k
      exact f.2.1.symm
    · dsimp only [φ]
      rw [Fin.prod_univ_succ]
      have h0 : (Fin.cons r g.1 : Fin (n + 2) → Y) (0 : Fin (n + 1)).castSucc = r := by simp
      have h1 : (Fin.cons r g.1 : Fin (n + 2) → Y) (0 : Fin (n + 1)).succ = y := g.2.1
      rw [h0, h1]; rfl

private lemma finset_prod_le_pow {α : Type*} (s : Finset α) (f : α → ℝ) (B : ℝ)
    (hf0 : ∀ a ∈ s, 0 ≤ f a) (hfB : ∀ a ∈ s, f a ≤ B) (hB : 0 ≤ B) :
    ∏ a ∈ s, f a ≤ B ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact mul_le_mul (hfB a (Finset.mem_insert_self a s))
      (ih (fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfB x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx)) hB

private lemma cellSpaceTransfer_kron_meas_bd {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t] (V W : M4) (u v : Ω → M2) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let F : Ω × Ω × Ω × Ω →
        Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
          ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ :=
      fun ω ↦ cellSpaceTransfer (V * ((u ω.1)ᵀ ⊗ₖ (u ω.2.1)ᴴ))
        (W * (conjMat (v ω.2.2.1) ⊗ₖ v ω.2.2.2)) t
    (∀ i j, Measurable fun ω ↦ F ω i j) ∧ (∃ C : ℝ, ∀ ω i j, ‖F ω i j‖ ≤ C) := by
  intro F
  have hne : NeZero (2 * t) := ⟨by simp [NeZero.ne t]⟩
  have hmul_mb :
      ∀ A B : Ω × Ω × Ω × Ω → Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ,
      ((∀ i j, Measurable fun ω ↦ A ω i j) ∧ ∃ C₁ : ℝ, ∀ ω i j, ‖A ω i j‖ ≤ C₁) →
      ((∀ i j, Measurable fun ω ↦ B ω i j) ∧ ∃ C₂ : ℝ, ∀ ω i j, ‖B ω i j‖ ≤ C₂) →
      (∀ i j, Measurable fun ω ↦ (A ω * B ω) i j) ∧
        ∃ C : ℝ, ∀ ω i j, ‖(A ω * B ω) i j‖ ≤ C := by
    rintro A B ⟨hAm, C₁, hAb⟩ ⟨hBm, C₂, hBb⟩
    refine ⟨fun i j ↦ ?_,
      (Fintype.card (Fin (2 * t) → Fin 2) : ℝ) * (max C₁ 0 * max C₂ 0), fun ω i j ↦ ?_⟩
    · simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun k _ ↦ (hAm i k).mul (hBm k j)
    · rw [Matrix.mul_apply]
      calc ‖∑ k, A ω i k * B ω k j‖ ≤ ∑ k, ‖A ω i k * B ω k j‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin (2 * t) → Fin 2, max C₁ 0 * max C₂ 0 := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul ((hAb ω i k).trans (le_max_left _ _))
              ((hBb ω k j).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hgate_mb : ∀ (G : M4) (g₁ g₂ : Ω × Ω × Ω × Ω → M2),
      (∀ a b, Measurable fun ω ↦ g₁ ω a b) → (∀ a b, Measurable fun ω ↦ g₂ ω a b) →
      (∀ ω, g₁ ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
      (∀ ω, g₂ ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) →
      (∀ σ τ, Measurable fun ω ↦ evenBrickLayer (fun _ : Fin t ↦
        reshuffleGate (G * (g₁ ω ⊗ₖ g₂ ω))) σ τ) ∧
      ∃ C : ℝ, ∀ ω σ τ, ‖evenBrickLayer (fun _ : Fin t ↦
        reshuffleGate (G * (g₁ ω ⊗ₖ g₂ ω))) σ τ‖ ≤ C := by
    intro G g₁ g₂ hg₁ hg₂ hg₁u hg₂u
    have hmat : (∀ i j : Fin 2 × Fin 2,
          Measurable fun ω ↦ reshuffleGate (G * (g₁ ω ⊗ₖ g₂ ω)) i j) ∧
        ∃ C : ℝ, ∀ (ω) (i j : Fin 2 × Fin 2),
          ‖reshuffleGate (G * (g₁ ω ⊗ₖ g₂ ω)) i j‖ ≤ C := by
      refine ⟨fun i j ↦ ?_, ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, ‖G p q‖, fun ω i j ↦ ?_⟩
      · simp only [reshuffleGate_def, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
        exact Finset.measurable_sum _ fun p _ ↦
          measurable_const.mul ((hg₁ p.1 i.1).mul (hg₂ p.2 j.1))
      · simp only [reshuffleGate_def, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply]
        calc ‖∑ p : Fin 2 × Fin 2, G (i.2, j.2) p * (g₁ ω p.1 i.1 * g₂ ω p.2 j.1)‖
            ≤ ∑ p : Fin 2 × Fin 2, ‖G (i.2, j.2) p * (g₁ ω p.1 i.1 * g₂ ω p.2 j.1)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ p : Fin 2 × Fin 2, ‖G (i.2, j.2) p‖ := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [norm_mul, norm_mul]
              have hu1 := unitary_entry_norm_le_one' (hg₁u ω) p.1 i.1
              have hu2 := unitary_entry_norm_le_one' (hg₂u ω) p.2 j.1
              calc ‖G (i.2, j.2) p‖ * (‖g₁ ω p.1 i.1‖ * ‖g₂ ω p.2 j.1‖)
                  ≤ ‖G (i.2, j.2) p‖ * (1 * 1) := mul_le_mul_of_nonneg_left
                    (mul_le_mul hu1 hu2 (norm_nonneg _) zero_le_one) (norm_nonneg _)
                _ = ‖G (i.2, j.2) p‖ := by ring
          _ ≤ ∑ a : Fin 2 × Fin 2, ∑ p : Fin 2 × Fin 2, ‖G a p‖ :=
              Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun p _ ↦ norm_nonneg (G a p))
                (Finset.mem_univ (i.2, j.2))
    rcases hmat with ⟨hm, C, hC⟩
    refine ⟨fun σ τ ↦ ?_, (max C 0) ^ t, fun ω σ τ ↦ ?_⟩
    · simp only [evenBrickLayer_apply]
      exact Finset.measurable_prod _ fun j _ ↦ hm _ _
    · rw [evenBrickLayer_apply, norm_prod]
      have hle := finset_prod_le_pow Finset.univ
        (fun j : Fin t ↦ ‖reshuffleGate (G * (g₁ ω ⊗ₖ g₂ ω))
          (pairEquiv t σ j) (pairEquiv t τ j)‖)
        (max C 0) (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ (hC ω _ _).trans (le_max_left C 0))
        (le_max_right C 0)
      simpa only [Finset.card_univ, Fintype.card_fin] using hle
  let S : Matrix (Fin (2 * t) → Fin 2) (Fin (2 * t) → Fin 2) ℂ := siteShift (2 * t)
  let u1Mat (ω : Ω × Ω × Ω × Ω) :=
    evenBrickLayer (fun _ : Fin t ↦ reshuffleGate (V * ((u ω.1)ᵀ ⊗ₖ (u ω.2.1)ᴴ)))
  let w2Mat (ω : Ω × Ω × Ω × Ω) :=
    evenBrickLayer (fun _ : Fin t ↦ reshuffleGate (W * (conjMat (v ω.2.2.1) ⊗ₖ v ω.2.2.2)))
  have hu1_mb := hgate_mb V (fun ω ↦ (u ω.1)ᵀ) (fun ω ↦ (u ω.2.1)ᴴ)
    (fun a b ↦ (Matrix.measurable_apply.comp hu).comp measurable_fst)
    (fun a b ↦ continuous_conj.measurable.comp
      ((Matrix.measurable_apply.comp hu).comp (measurable_fst.comp measurable_snd)))
    (fun ω ↦ transpose_mem_unitaryGroup' (hu_u ω.1))
    (fun ω ↦ conjTranspose_mem_unitaryGroup' (hu_u ω.2.1))
  have hw2_mb := hgate_mb W (fun ω ↦ conjMat (v ω.2.2.1)) (fun ω ↦ v ω.2.2.2)
    (fun a b ↦ by
      simp only [conjMat_apply, Complex.star_def]
      exact continuous_conj.measurable.comp
        ((Matrix.measurable_apply.comp hv).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))))
    (fun a b ↦ (Matrix.measurable_apply.comp hv).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    (fun ω ↦ conjMat_mem_unitaryGroup (hv_u ω.2.2.1))
    (fun ω ↦ hv_u ω.2.2.2)
  have hS_mb : (∀ i j, Measurable fun _ : Ω × Ω × Ω × Ω ↦ S i j) ∧
      ∃ C : ℝ, ∀ (_ : Ω × Ω × Ω × Ω) i j, ‖S i j‖ ≤ C :=
    ⟨fun _ _ ↦ measurable_const, 1, fun _ i j ↦ by
      simp only [S, siteShift_apply]; split_ifs <;> norm_num⟩
  have hSH_mb : (∀ i j, Measurable fun _ : Ω × Ω × Ω × Ω ↦ Sᴴ i j) ∧
      ∃ C : ℝ, ∀ (_ : Ω × Ω × Ω × Ω) i j, ‖Sᴴ i j‖ ≤ C :=
    ⟨fun _ _ ↦ measurable_const, 1, fun _ i j ↦ by
      simp only [S, siteShift_conjTranspose_apply]; split_ifs <;> norm_num⟩
  have hcf_mb := hmul_mb (fun ω ↦ (u1Mat ω * S) * w2Mat ω) (fun _ ↦ Sᴴ)
    (hmul_mb (fun ω ↦ u1Mat ω * S) w2Mat
      (hmul_mb u1Mat (fun _ ↦ S) hu1_mb hS_mb) hw2_mb)
    hSH_mb
  rcases hcf_mb with ⟨hcf_m, C, hcf_b⟩
  dsimp only [u1Mat, w2Mat, S] at hcf_m hcf_b
  refine ⟨fun i j ↦ ?_, max C 0 * max C 0, fun ω i j ↦ ?_⟩
  · simp only [F, cellSpaceTransfer_def, cellForward_def, Matrix.kroneckerMap_apply,
      conjMat_apply, Complex.star_def]
    exact (hcf_m i.1 j.1).mul (continuous_conj.measurable.comp (hcf_m i.2 j.2))
  · simp only [F, cellSpaceTransfer_def, cellForward_def, Matrix.kroneckerMap_apply,
      conjMat_apply, norm_mul, norm_star]
    exact mul_le_mul ((hcf_b ω i.1 j.1).trans (le_max_left C 0))
      ((hcf_b ω i.2 j.2).trans (le_max_left C 0)) (norm_nonneg _) (le_max_right C 0)

private lemma integrable_list_ofFn_prod {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    [DecidableEq Y] (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ)
    (A : Fin n → X → Matrix Y Y ℂ)
    (hA_meas : ∀ c i j, Measurable fun x ↦ A c x i j)
    (hA_bd : ∀ c, ∃ C : ℝ, ∀ x i j, ‖A c x i j‖ ≤ C) (r s : Y) :
    Integrable (fun cfg : Fin n → X ↦ (List.ofFn fun c : Fin n ↦ A c (cfg c)).prod r s)
      (Measure.pi fun _ : Fin n ↦ ν) := by
  have hterm : ∀ f : {f : Fin (n + 1) → Y // f 0 = r ∧ f (Fin.last n) = s},
      Integrable (fun cfg : Fin n → X ↦
        ∏ c : Fin n, A c (cfg c) (f.1 c.castSucc) (f.1 c.succ))
        (Measure.pi fun _ : Fin n ↦ ν) := fun f ↦ by
    refine Integrable.fintype_prod
      (f := fun c x ↦ A c x (f.1 c.castSucc) (f.1 c.succ)) fun c ↦ ?_
    rcases hA_bd c with ⟨C, hC⟩
    exact Integrable.of_bound (hA_meas c _ _).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC x _ _)
  simp_rw [list_ofFn_prod_apply']
  exact MeasureTheory.integrable_finsetSum _ fun f _ ↦ hterm f

private lemma matrixExpectation_list_prod_pi {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    [DecidableEq Y] (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ)
    (A : Fin n → X → Matrix Y Y ℂ)
    (hA_meas : ∀ c i j, Measurable fun x ↦ A c x i j)
    (hA_bd : ∀ c, ∃ C : ℝ, ∀ x i j, ‖A c x i j‖ ≤ C) :
    (List.ofFn fun c : Fin n ↦ matrixExpectation ν (A c)).prod =
      matrixExpectation (Measure.pi fun _ : Fin n ↦ ν)
        fun cfg ↦ (List.ofFn fun c : Fin n ↦ A c (cfg c)).prod := by
  ext r s
  rw [list_ofFn_prod_apply', matrixExpectation_apply]
  have hterm : ∀ f : {f : Fin (n + 1) → Y // f 0 = r ∧ f (Fin.last n) = s},
      Integrable (fun cfg : Fin n → X ↦
        ∏ c : Fin n, A c (cfg c) (f.1 c.castSucc) (f.1 c.succ))
        (Measure.pi fun _ : Fin n ↦ ν) := fun f ↦ by
    refine Integrable.fintype_prod
      (f := fun c x ↦ A c x (f.1 c.castSucc) (f.1 c.succ)) fun c ↦ ?_
    rcases hA_bd c with ⟨C, hC⟩
    exact Integrable.of_bound (hA_meas c _ _).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x ↦ hC x _ _)
  simp_rw [list_ofFn_prod_apply', matrixExpectation_apply]
  rw [MeasureTheory.integral_finsetSum _ fun f _ ↦ hterm f]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact (MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ ν)
    (fun c x ↦ A c x (f.1 c.castSucc) (f.1 c.succ))).symm

private lemma dotProduct_matrixExpectation_mulVec {X Y : Type*} [MeasurableSpace X] [Fintype Y]
    (ρ : Measure X) (G : X → Matrix Y Y ℂ) (v w : Y → ℂ)
    (hG : ∀ i j, Integrable (fun x ↦ G x i j) ρ) :
    star v ⬝ᵥ (matrixExpectation ρ G *ᵥ w) = ∫ x, (star v ⬝ᵥ (G x *ᵥ w)) ∂ρ := by
  have hint_term : ∀ i j : Y, Integrable (fun x ↦ star (v i) * (G x i j * w j)) ρ := fun i j ↦
    ((hG i j).mul_const (w j)).const_mul (star (v i))
  have hint_row : ∀ i : Y, Integrable (fun x ↦ star (v i) * ∑ j : Y, G x i j * w j) ρ :=
    fun i ↦ by
      simpa only [Finset.mul_sum] using
        MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_term i j
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, matrixExpectation_apply]
  conv_rhs => rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_row i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (∫ x, star (v i) * ∑ j : Y, G x i j * w j ∂ρ) =
      ∑ j : Y, ∫ x, star (v i) * (G x i j * w j) ∂ρ := by
    simp_rw [Finset.mul_sum]
    exact MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_term i j
  rw [hrow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_mul_const (w j) (fun x ↦ G x i j),
    ← integral_const_mul (star (v i)) (fun x ↦ G x i j * w j)]

private lemma dotProduct_conjTranspose_mulVec' {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (v w : ι → ℂ) :
    star (Mᴴ *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (M *ᵥ w) := by
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Exact disorder-averaged folded-transfer ratio formula for the `(0, 0)`-sector expectation
of an inhomogeneous `n`-cell chain `\prod_c \mathcal{T}(V_c, W_c)` (Eqs. `eq:appn2`,
`eq:expansionterm`, `eq:TtoB`, `1420`). -/
theorem sffChain_zero_expectation_eq_folded_ratio {Ω : Type*} [MeasurableSpace Ω]
    (n t : ℕ) (hn : 0 < n) [NeZero t]
    (V W : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let M := (List.ofFn fun c : Fin n ↦ sffTransferMatrix t (V c) (W c) μ u v).prod
    let Y₀ := doubleMomentumProj t 0
    let μ4 := μ.prod (μ.prod (μ.prod μ))
    let Vcfg (cfg : Fin n → Ω × Ω × Ω × Ω) (c : Fin n) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      V c * ((u (cfg c).1)ᵀ ⊗ₖ (u (cfg c).2.1)ᴴ)
    let Wcfg (cfg : Fin n → Ω × Ω × Ω × Ω) (c : Fin n) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      W c * (conjMat (v (cfg c).2.2.1) ⊗ₖ v (cfg c).2.2.2)
    let Bsum (Vs Ws : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℂ :=
      (foldedTransferBZero n hn Vs Ws ^ t).trace +
        ∑ k : Fin (t - 1),
          (foldedTransferBTau n (k.1 + 1) hn (Nat.succ_pos k.1) Vs Ws ^ t).trace
    (star (opToState Y₀) ⬝ᵥ (M *ᵥ opToState Y₀)) / (star (opToState Y₀) ⬝ᵥ opToState Y₀) =
      (∫ cfg : Fin n → Ω × Ω × Ω × Ω, Bsum (Vcfg cfg) (Wcfg cfg)
          ∂(Measure.pi fun _ ↦ μ4)) /
        (1 + (2 : ℂ) ^ (-(2 * t : ℤ)) *
          ∑ k : Fin (t - 1), (2 : ℂ) ^ (2 * Nat.gcd t (k.1 + 1))) := by
  intro M Y₀ μ4 Vcfg Wcfg Bsum
  let uOdd : Ω → M2 := fun ω ↦ (u ω)ᵀ
  let vOdd : Ω → M2 := fun ω ↦ (u ω)ᴴ
  let uEven : Ω → M2 := fun ω ↦ conjMat (v ω)
  let vEven : Ω → M2 := v
  have huO : Measurable uOdd := Matrix.measurable_iff.mpr fun i j ↦ by
    simp only [uOdd, Matrix.transpose_apply]
    exact Matrix.measurable_apply.comp hu
  have hvO : Measurable vOdd := Matrix.measurable_iff.mpr fun i j ↦ by
    simp only [vOdd, Matrix.conjTranspose_apply, Complex.star_def]
    exact continuous_conj.measurable.comp (Matrix.measurable_apply.comp hu)
  have huE : Measurable uEven := Matrix.measurable_iff.mpr fun i j ↦ by
    simp only [uEven, conjMat_apply, Complex.star_def]
    exact continuous_conj.measurable.comp (Matrix.measurable_apply.comp hv)
  have huO_u : ∀ ω, uOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun ω ↦
    transpose_mem_unitaryGroup' (hu_u ω)
  have hvO_u : ∀ ω, vOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun ω ↦
    conjTranspose_mem_unitaryGroup' (hu_u ω)
  have huE_u : ∀ ω, uEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun ω ↦
    conjMat_mem_unitaryGroup (hv_u ω)
  have hmap1 : Measure.map (fun ω ↦ (uOdd ω)ᵀ) μ = Measure.map u μ := by
    have hfun : (fun ω ↦ (uOdd ω)ᵀ) = u := funext fun ω ↦ Matrix.transpose_transpose (u ω)
    rw [hfun]
  have hmap2 : Measure.map vOdd μ = Measure.map (fun ω ↦ (u ω)ᴴ) μ := rfl
  have hmap3 : Measure.map (fun ω ↦ (uEven ω)ᵀ) μ = Measure.map (fun ω ↦ (v ω)ᴴ) μ := by
    have hfun : (fun ω ↦ (uEven ω)ᵀ) = fun ω ↦ (v ω)ᴴ :=
      funext fun ω ↦ by ext i j; simp [uEven, conjMat_apply, Matrix.conjTranspose_apply]
    rw [hfun]
  have hmap4 : Measure.map vEven μ = Measure.map v μ := rfl
  let OL := matrixExpectation μ fun ω ↦
    evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2)) ⊗ₖ
      conjMat (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2)))
  have hfac : ∀ c : Fin n, ∃ N : Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ,
      exactSFFTransferMatrix t (V c) (W c) μ uOdd vOdd uEven vEven = OL * N ∧
        sffTransferMatrix t (V c) (W c) μ u v = N * OL := fun c ↦
    exists_exactSFFTransferMatrix_sffTransferMatrix_comm_factor t (V c) (W c) μ
      uOdd vOdd uEven vEven u v huO hvO huE hv hu hv huO_u hvO_u huE_u hv_u
      hmap1 hmap2 hmap3 hmap4
  let N : Fin n → Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
      ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ := fun c ↦ (hfac c).choose
  have hExact : ∀ c, exactSFFTransferMatrix t (V c) (W c) μ uOdd vOdd uEven vEven = OL * N c :=
    fun c ↦ (hfac c).choose_spec.1
  have hSff : ∀ c, sffTransferMatrix t (V c) (W c) μ u v = N c * OL :=
    fun c ↦ (hfac c).choose_spec.2
  have ⟨hOLR, hOLL⟩ := leftDisorderOp_mulVec_doubleMomentumZero t μ u hu hu_u
  let v₀ := opToState Y₀
  let ME := (List.ofFn fun c : Fin n ↦
    exactSFFTransferMatrix t (V c) (W c) μ uOdd vOdd uEven vEven).prod
  have hM_dot : star v₀ ⬝ᵥ (M *ᵥ v₀) = star v₀ ⬝ᵥ (ME *ᵥ v₀) := by
    have hMS_eq : M = (List.ofFn fun c : Fin n ↦ N c * OL).prod := by
      dsimp only [M]; simp_rw [hSff]
    have hME_eq : ME = (List.ofFn fun c : Fin n ↦ OL * N c).prod := by
      dsimp only [ME]; simp_rw [hExact]
    calc star v₀ ⬝ᵥ (M *ᵥ v₀)
        = star (OLᴴ *ᵥ v₀) ⬝ᵥ (M *ᵥ v₀) := by rw [hOLL]
      _ = star v₀ ⬝ᵥ (OL *ᵥ (M *ᵥ v₀)) := dotProduct_conjTranspose_mulVec' OL v₀ _
      _ = star v₀ ⬝ᵥ ((OL * M) *ᵥ v₀) := by rw [Matrix.mulVec_mulVec]
      _ = star v₀ ⬝ᵥ ((ME * OL) *ᵥ v₀) := by
          rw [hMS_eq, hME_eq, mul_list_prod_telescope n OL N]
      _ = star v₀ ⬝ᵥ (ME *ᵥ (OL *ᵥ v₀)) := by rw [← Matrix.mulVec_mulVec]
      _ = star v₀ ⬝ᵥ (ME *ᵥ v₀) := by rw [hOLR]
  let F : Fin n → (Ω × Ω × Ω × Ω) →
      Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
        ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ := fun c ω ↦
    cellSpaceTransfer (V c * ((u ω.1)ᵀ ⊗ₖ (u ω.2.1)ᴴ))
      (W c * (conjMat (v ω.2.2.1) ⊗ₖ v ω.2.2.2)) t
  have hExact_eq : ∀ c,
      exactSFFTransferMatrix t (V c) (W c) μ uOdd vOdd uEven vEven = matrixExpectation μ4 (F c) :=
    fun c ↦ by
      rw [exactSFFTransferMatrix_def]
      congr 1; ext1 ω
      dsimp only [F]
      rw [cellForward_eq_cellForwardTransfer, cellSpaceTransfer_def]
  have hmb : ∀ c : Fin n,
      (∀ i j, Measurable fun ω ↦ F c ω i j) ∧ (∃ C : ℝ, ∀ ω i j, ‖F c ω i j‖ ≤ C) :=
    fun c ↦ cellSpaceTransfer_kron_meas_bd t (V c) (W c) u v hu hv hu_u hv_u
  have hME_eq : ME = matrixExpectation (Measure.pi fun _ : Fin n ↦ μ4)
      (fun cfg ↦ (List.ofFn fun c : Fin n ↦ F c (cfg c)).prod) := by
    dsimp only [ME]
    simp_rw [hExact_eq]
    exact matrixExpectation_list_prod_pi μ4 n F (fun c ↦ (hmb c).1) (fun c ↦ (hmb c).2)
  have hint_prod : ∀ i j, Integrable
      (fun cfg : Fin n → Ω × Ω × Ω × Ω ↦
        (List.ofFn fun c : Fin n ↦ F c (cfg c)).prod i j)
      (Measure.pi fun _ : Fin n ↦ μ4) := fun i j ↦
    integrable_list_ofFn_prod μ4 n F (fun c ↦ (hmb c).1) (fun c ↦ (hmb c).2) i j
  rw [hM_dot, hME_eq, dotProduct_matrixExpectation_mulVec _ _ v₀ v₀ hint_prod]
  let d : ℂ := star v₀ ⬝ᵥ v₀
  let denom : ℂ := 1 + (2 : ℂ) ^ (-(2 * t : ℤ)) *
    ∑ k : Fin (t - 1), (2 : ℂ) ^ (2 * Nat.gcd t (k.1 + 1))
  calc (∫ cfg, star v₀ ⬝ᵥ ((List.ofFn fun c : Fin n ↦ F c (cfg c)).prod *ᵥ v₀)
          ∂(Measure.pi fun _ ↦ μ4)) / d
      = (∫ cfg, star v₀ ⬝ᵥ ((List.ofFn fun c : Fin n ↦ F c (cfg c)).prod *ᵥ v₀)
          ∂(Measure.pi fun _ ↦ μ4)) * d⁻¹ := div_eq_mul_inv _ _
    _ = ∫ cfg, (star v₀ ⬝ᵥ ((List.ofFn fun c : Fin n ↦ F c (cfg c)).prod *ᵥ v₀)) * d⁻¹
          ∂(Measure.pi fun _ ↦ μ4) := (integral_mul_const d⁻¹ _).symm
    _ = ∫ cfg, Bsum (Vcfg cfg) (Wcfg cfg) * denom⁻¹ ∂(Measure.pi fun _ ↦ μ4) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun cfg ↦ ?_)
          dsimp only
          rw [← div_eq_mul_inv, ← div_eq_mul_inv]
          exact cellChain_zero_expectation_eq_folded_ratio n t hn (Vcfg cfg) (Wcfg cfg)
    _ = (∫ cfg, Bsum (Vcfg cfg) (Wcfg cfg) ∂(Measure.pi fun _ ↦ μ4)) * denom⁻¹ :=
          integral_mul_const denom⁻¹ _
    _ = (∫ cfg, Bsum (Vcfg cfg) (Wcfg cfg) ∂(Measure.pi fun _ ↦ μ4)) / denom :=
          (div_eq_mul_inv _ _).symm

/-- Exact disorder-averaged folded-transfer ratio formula for the single-cell `(0, 0)`-sector
expectation `\langle Y^{(0)} | \mathcal{T}(V, W) | Y^{(0)} \rangle / \langle Y^{(0)} |
Y^{(0)} \rangle` over `μ^{\otimes 4}`. -/
theorem sffCell_zero_expectation_eq_folded_ratio {Ω : Type*} [MeasurableSpace Ω]
    (t : ℕ) [NeZero t] (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (u v : Ω → Matrix (Fin 2) (Fin 2) ℂ) (hu : Measurable u) (hv : Measurable v)
    (hu_u : ∀ ω, u ω ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (hv_u : ∀ ω, v ω ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    let T := sffTransferMatrix t V W μ u v
    let Y₀ := doubleMomentumProj t 0
    let μ4 := μ.prod (μ.prod (μ.prod μ))
    let Vω (ω : Ω × Ω × Ω × Ω) : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun _ ↦ V * ((u ω.1)ᵀ ⊗ₖ (u ω.2.1)ᴴ)
    let Wω (ω : Ω × Ω × Ω × Ω) : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun _ ↦ W * (conjMat (v ω.2.2.1) ⊗ₖ v ω.2.2.2)
    let Bsum (Vs Ws : Fin 1 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℂ :=
      (foldedTransferBZero 1 (by omega) Vs Ws ^ t).trace +
        ∑ k : Fin (t - 1),
          (foldedTransferBTau 1 (k.1 + 1) (by omega) (Nat.succ_pos k.1) Vs Ws ^ t).trace
    (star (opToState Y₀) ⬝ᵥ (T *ᵥ opToState Y₀)) / (star (opToState Y₀) ⬝ᵥ opToState Y₀) =
      (∫ ω : Ω × Ω × Ω × Ω, Bsum (Vω ω) (Wω ω) ∂μ4) /
        (1 + (2 : ℂ) ^ (-(2 * t : ℤ)) *
          ∑ k : Fin (t - 1), (2 : ℂ) ^ (2 * Nat.gcd t (k.1 + 1))) := by
  intro T Y₀ μ4 Vω Wω Bsum
  let uOdd : Ω → M2 := fun ω ↦ (u ω)ᵀ
  let vOdd : Ω → M2 := fun ω ↦ (u ω)ᴴ
  let uEven : Ω → M2 := fun ω ↦ conjMat (v ω)
  let vEven : Ω → M2 := v
  have huO : Measurable uOdd := Matrix.measurable_iff.mpr fun i j ↦ by
    simp only [uOdd, Matrix.transpose_apply]
    exact Matrix.measurable_apply.comp hu
  have hvO : Measurable vOdd := Matrix.measurable_iff.mpr fun i j ↦ by
    simp only [vOdd, Matrix.conjTranspose_apply, Complex.star_def]
    exact continuous_conj.measurable.comp (Matrix.measurable_apply.comp hu)
  have huE : Measurable uEven := Matrix.measurable_iff.mpr fun i j ↦ by
    simp only [uEven, conjMat_apply, Complex.star_def]
    exact continuous_conj.measurable.comp (Matrix.measurable_apply.comp hv)
  have huO_u : ∀ ω, uOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun ω ↦
    transpose_mem_unitaryGroup' (hu_u ω)
  have hvO_u : ∀ ω, vOdd ω ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun ω ↦
    conjTranspose_mem_unitaryGroup' (hu_u ω)
  have huE_u : ∀ ω, uEven ω ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun ω ↦
    conjMat_mem_unitaryGroup (hv_u ω)
  have hmap1 : Measure.map (fun ω ↦ (uOdd ω)ᵀ) μ = Measure.map u μ := by
    have hfun : (fun ω ↦ (uOdd ω)ᵀ) = u := funext fun ω ↦ Matrix.transpose_transpose (u ω)
    rw [hfun]
  have hmap2 : Measure.map vOdd μ = Measure.map (fun ω ↦ (u ω)ᴴ) μ := rfl
  have hmap3 : Measure.map (fun ω ↦ (uEven ω)ᵀ) μ = Measure.map (fun ω ↦ (v ω)ᴴ) μ := by
    have hfun : (fun ω ↦ (uEven ω)ᵀ) = fun ω ↦ (v ω)ᴴ :=
      funext fun ω ↦ by ext i j; simp [uEven, conjMat_apply, Matrix.conjTranspose_apply]
    rw [hfun]
  have hmap4 : Measure.map vEven μ = Measure.map v μ := rfl
  let OL := matrixExpectation μ fun ω ↦
    evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2)) ⊗ₖ
      conjMat (evenBrickLayer (fun _ : Fin t ↦ u ω ⊗ₖ (1 : M2)))
  obtain ⟨N, hExact, hSff⟩ := exists_exactSFFTransferMatrix_sffTransferMatrix_comm_factor t V W μ
    uOdd vOdd uEven vEven u v huO hvO huE hv hu hv huO_u hvO_u huE_u hv_u
    hmap1 hmap2 hmap3 hmap4
  change exactSFFTransferMatrix t V W μ uOdd vOdd uEven vEven = OL * N at hExact
  change sffTransferMatrix t V W μ u v = N * OL at hSff
  have ⟨hOLR, hOLL⟩ := leftDisorderOp_mulVec_doubleMomentumZero t μ u hu hu_u
  change OL *ᵥ opToState Y₀ = opToState Y₀ at hOLR
  change OLᴴ *ᵥ opToState Y₀ = opToState Y₀ at hOLL
  let v₀ := opToState Y₀
  let TE := exactSFFTransferMatrix t V W μ uOdd vOdd uEven vEven
  have hT_dot : star v₀ ⬝ᵥ (T *ᵥ v₀) = star v₀ ⬝ᵥ (TE *ᵥ v₀) := by
    calc star v₀ ⬝ᵥ (T *ᵥ v₀)
        = star v₀ ⬝ᵥ ((N * OL) *ᵥ v₀) := by dsimp only [T]; rw [hSff]
      _ = star v₀ ⬝ᵥ (N *ᵥ (OL *ᵥ v₀)) := by rw [← Matrix.mulVec_mulVec]
      _ = star v₀ ⬝ᵥ (N *ᵥ v₀) := by rw [hOLR]
      _ = star (OLᴴ *ᵥ v₀) ⬝ᵥ (N *ᵥ v₀) := by rw [hOLL]
      _ = star v₀ ⬝ᵥ (OL *ᵥ (N *ᵥ v₀)) := dotProduct_conjTranspose_mulVec' OL v₀ _
      _ = star v₀ ⬝ᵥ (TE *ᵥ v₀) := by rw [Matrix.mulVec_mulVec, ← hExact]
  let F₀ : Ω × Ω × Ω × Ω →
      Matrix ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2))
        ((Fin (2 * t) → Fin 2) × (Fin (2 * t) → Fin 2)) ℂ := fun ω ↦
    cellSpaceTransfer (V * ((u ω.1)ᵀ ⊗ₖ (u ω.2.1)ᴴ))
      (W * (conjMat (v ω.2.2.1) ⊗ₖ v ω.2.2.2)) t
  have hTE_eq : TE = matrixExpectation μ4 F₀ := by
    dsimp only [TE]; rw [exactSFFTransferMatrix_def]
    congr 1; ext1 ω; dsimp only [F₀]
    rw [cellForward_eq_cellForwardTransfer, cellSpaceTransfer_def]
  have hmb := cellSpaceTransfer_kron_meas_bd t V W u v hu hv hu_u hv_u
  have hint_F : ∀ i j, Integrable (fun ω ↦ F₀ ω i j) μ4 := fun i j ↦ by
    rcases hmb.2 with ⟨C, hC⟩
    exact Integrable.of_bound (hmb.1 i j).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ hC ω i j)
  rw [hT_dot, hTE_eq, dotProduct_matrixExpectation_mulVec μ4 F₀ v₀ v₀ hint_F]
  let d : ℂ := star v₀ ⬝ᵥ v₀
  let denom : ℂ := 1 + (2 : ℂ) ^ (-(2 * t : ℤ)) *
    ∑ k : Fin (t - 1), (2 : ℂ) ^ (2 * Nat.gcd t (k.1 + 1))
  calc (∫ ω, star v₀ ⬝ᵥ (F₀ ω *ᵥ v₀) ∂μ4) / d
      = (∫ ω, star v₀ ⬝ᵥ (F₀ ω *ᵥ v₀) ∂μ4) * d⁻¹ := div_eq_mul_inv _ _
    _ = ∫ ω, (star v₀ ⬝ᵥ (F₀ ω *ᵥ v₀)) * d⁻¹ ∂μ4 := (integral_mul_const d⁻¹ _).symm
    _ = ∫ ω, Bsum (Vω ω) (Wω ω) * denom⁻¹ ∂μ4 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp only
          rw [← div_eq_mul_inv, ← div_eq_mul_inv]
          have h1 := cellChain_zero_expectation_eq_folded_ratio 1 t (by omega) (Vω ω) (Wω ω)
          have hlist : (List.ofFn fun c : Fin 1 ↦ cellSpaceTransfer (Vω ω c) (Wω ω c) t).prod =
              F₀ ω := by
            simp [List.ofFn_succ, List.ofFn_zero, Vω, Wω, F₀]
          simpa only [hlist] using h1
    _ = (∫ ω, Bsum (Vω ω) (Wω ω) ∂μ4) * denom⁻¹ := integral_mul_const denom⁻¹ _
    _ = (∫ ω, Bsum (Vω ω) (Wω ω) ∂μ4) / denom := (div_eq_mul_inv _ _).symm

end Papers.arxiv_2402_19096
