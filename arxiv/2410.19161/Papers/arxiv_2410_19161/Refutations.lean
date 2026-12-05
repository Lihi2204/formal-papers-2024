module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Falkowski, Carl-Fredrik Lidgren,
   "Conjugating by singular operators: On the boundedness of similarity transforms near singular
   points", arXiv:2410.19161v1, https://arxiv.org/abs/2410.19161. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Papers.arxiv_2410_19161.Duality
public import Papers.arxiv_2410_19161.Preorder
import Mathlib.Tactic.FinCases

/-!
# Corank-Two Counterexample and Disproofs of General Modified Inf-Boundedness Claims

This module constructs an explicit finite-dimensional Hilbert-space counterexample on
`EuclideanSpace ℂ (Fin 3)` with `corankTwoZ = diagProjOp 3 1` (`finrank (ker corankTwoZ) = 2`)
and Hilbert codomain `EuclideanSpace ℂ (Fin 3 × Fin 3)` showing that the general modified
inf-boundedness union identities and equivalence characterizations in Falkowski and Lidgren
(`arXiv:2410.19161v1`) fail when `dim_ℂ (ker Z) ≥ 2`, under standard Lean axioms.

Specifically, the bounded linear modifier `corankTwoPhi` has one-dimensional kernel spanned by the
order-`3` nilpotent operator `corankTwoA = E₀₁ + E₁₂`, hence is injective on all square-zero
operators (`T ^ 2 = 0`) and satisfies `frakSCMod corankTwoPhi C Z' = frakSC C Z'` for every `Z'`
and `C ∈ frakCInv Z'`. Nevertheless, an explicit invertible family approaching `corankTwoZ`
cancels the singular `ε⁻¹` term along `corankTwoA`, placing `corankTwoA` in
`frakSCup corankTwoPhi corankTwoZ` while `corankTwoA ∉ frakSIdCup corankTwoZ` and
`corankTwoA ∉ ⋃ C ∈ frakCInv corankTwoZ, frakSCMod corankTwoPhi C corankTwoZ`. A dual construction
`corankTwoADual`, `corankTwoPhiDual` disproves the corresponding dual union identity.

## Source correspondence

* `conjecture:hadamard-general` (`conjugating-by-singular-operators-v11.tex`, lines 1293–1296):
  `not_banachModifiedCupUnionConjecture`.
* `thm:hilbert-hadamard-general` (lines 1328–1368) and Introduction Theorem 1.3 (lines 170–173):
  `not_hilbert_hadamard_general`, `not_intro_hilbert_hadamard_general`.
* `thm:hilbert-hadamard-general-dual` (lines 1370–1383):
  `not_hilbert_hadamard_general_dual`, `not_intro_hilbert_hadamard_general_dual`.
* `prop:S_V^phi=S_V-iff-S_C^phi=S_C` (lines 1451–1461):
  `not_prop_frakSCup_eq_iff_frakSCMod_eq`, `not_prop_frakSCup_eq_iff_frakSCMod_eq_hilbert`.
* `thm:S_V^phi=S_V-implies-phi(2nd-ord-nilp)-nonzero` (lines 1493–1510) and Introduction
  Theorem 1.4 (lines 179–185): `not_thm_frakSCup_eq_iff_sq_eq_zero`,
  `not_intro_thm_frakSCup_eq_iff_sq_eq_zero`.
* Standing-hypothesis non-vacuity witness: `corankTwo_standing_hyps_witness`.

## Formalization notes

All refutations and witnesses in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with every standing and local hypothesis intact.
-/

public section

namespace Papers.arxiv_2410_19161

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Corank-`2` Nilpotent Block Cancellation on `EuclideanSpace ℂ (Fin 3)` -/

section CorankTwoCounterexample

private abbrev e3Basis (i : Fin 3) : EuclideanSpace ℂ (Fin 3) :=
  EuclideanSpace.single i (1 : ℂ)

private def basisRankOne (i j : Fin 3) :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  InnerProductSpace.rankOne ℂ (e3Basis i) (e3Basis j)

private lemma inner_e3Basis (i : Fin 3) (v : EuclideanSpace ℂ (Fin 3)) :
    ⟪e3Basis i, v⟫_ℂ = v i := by
  simp [e3Basis, EuclideanSpace.inner_single_left]

private lemma inner_e3Basis_self (i j : Fin 3) :
    ⟪e3Basis i, e3Basis j⟫_ℂ = if j = i then 1 else 0 := by
  rw [inner_e3Basis]
  simp [e3Basis, EuclideanSpace.single, eq_comm]

private lemma basisRankOne_apply_basis (i j k : Fin 3) :
    basisRankOne i j (e3Basis k) = if k = j then e3Basis i else 0 := by
  rw [basisRankOne, InnerProductSpace.rankOne_apply, inner_e3Basis_self]
  split_ifs <;> simp

private lemma basisRankOne_mul (i j k l : Fin 3) :
    basisRankOne i j * basisRankOne k l = if k = j then basisRankOne i l else 0 := by
  change basisRankOne i j ∘L basisRankOne k l = _
  rw [basisRankOne, basisRankOne, InnerProductSpace.rankOne_comp_rankOne, inner_e3Basis_self]
  split_ifs <;> simp [basisRankOne]

private lemma norm_basisRankOne (i j : Fin 3) : ‖basisRankOne i j‖ = 1 := by
  rw [basisRankOne, InnerProductSpace.norm_rankOne]
  have hn : ∀ k : Fin 3, ‖e3Basis k‖ = 1 := fun k ↦ by
    have hsqC : ((‖e3Basis k‖ : ℂ) ^ 2) = 1 := by simp
    have hsq : ‖e3Basis k‖ ^ 2 = 1 := by exact_mod_cast hsqC
    nlinarith [norm_nonneg (e3Basis k)]
  rw [hn i, hn j, mul_one]

private lemma e3_eq_sum_basis (v : EuclideanSpace ℂ (Fin 3)) :
    v = v 0 • e3Basis 0 + v 1 • e3Basis 1 + v 2 • e3Basis 2 := by
  ext k
  fin_cases k <;> simp [e3Basis, EuclideanSpace.single]

private lemma clm_eq_of_basis_eq
    {S T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)}
    (h : ∀ j : Fin 3, S (e3Basis j) = T (e3Basis j)) : S = T := by
  ext v i
  rw [e3_eq_sum_basis v, map_add, map_add, map_smul, map_smul, map_smul,
    map_add, map_add, map_smul, map_smul, map_smul, h 0, h 1, h 2]

private lemma clm_eq_zero_iff_matrix_entries
    (T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    T = 0 ↔ ∀ i j : Fin 3, ⟪e3Basis i, T (e3Basis j)⟫_ℂ = 0 := by
  refine ⟨fun h i j ↦ by simp [h], fun h ↦ clm_eq_of_basis_eq fun j ↦ ?_⟩
  ext i
  rw [← inner_e3Basis i (T (e3Basis j)), h i j]
  rfl

/-- Rank-`1`, corank-`2` diagonal projection `diag(1, 0, 0)` on `EuclideanSpace ℂ (Fin 3)`. -/
def corankTwoZ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  diagProjOp 3 1

theorem corankTwoZ_def : corankTwoZ = diagProjOp 3 1 := by rfl

private lemma corankTwoZ_eq_basisRankOne : corankTwoZ = basisRankOne 0 0 := by
  ext v k
  rw [corankTwoZ_def, diagProjOp_apply_coordinate, basisRankOne, InnerProductSpace.rankOne_apply,
    inner_e3Basis]
  fin_cases k <;> simp [e3Basis, EuclideanSpace.single]

/-- `corankTwoZ` has generalized index zero on `EuclideanSpace ℂ (Fin 3)`. -/
theorem isGenIndexZero_corankTwoZ : IsGenIndexZero corankTwoZ := by
  rw [isGenIndexZero_iff, corankTwoZ_def]
  let R := LinearMap.range
    (diagProjOp 3 1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  let K := LinearMap.ker
    (diagProjOp 3 1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  have : IsClosed (R : Set (EuclideanSpace ℂ (Fin 3))) := R.isClosed_of_finiteDimensional
  have hR : Module.finrank ℂ R = 1 := finrank_range_diagProjOp (by decide)
  have hKR := LinearMap.finrank_range_add_finrank_ker
    (diagProjOp 3 1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  have hQR := Submodule.finrank_quotient_add_finrank R
  rw [finrank_euclideanSpace_fin] at hKR hQR
  have hKQ : Module.finrank ℂ K = Module.finrank ℂ (EuclideanSpace ℂ (Fin 3) ⧸ R) := by
    dsimp [R, K] at hR hKR hQR ⊢; omega
  exact ⟨(LinearEquiv.ofFinrankEq K (EuclideanSpace ℂ (Fin 3) ⧸ R) hKQ).toContinuousLinearEquiv⟩

/-- `ker corankTwoZ` has dimension `2`. -/
theorem finrank_ker_corankTwoZ :
    Module.finrank ℂ
      (LinearMap.ker
        (corankTwoZ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) = 2 := by
  rw [corankTwoZ_def]
  have hR := finrank_range_diagProjOp (n := 3) (m := 1) (by decide)
  have hKR := LinearMap.finrank_range_add_finrank_ker
    (diagProjOp 3 1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))
  rw [finrank_euclideanSpace_fin, hR] at hKR
  omega

/-- Order-`3` nilpotent Jordan operator `E₀₁ + E₁₂` on `EuclideanSpace ℂ (Fin 3)`. -/
def corankTwoA : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  basisRankOne 0 1 + basisRankOne 1 2

theorem corankTwoA_def :
    corankTwoA =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 (1 : ℂ))
          (EuclideanSpace.single 1 (1 : ℂ)) +
        InnerProductSpace.rankOne ℂ (EuclideanSpace.single 1 (1 : ℂ))
          (EuclideanSpace.single 2 (1 : ℂ)) := by rfl

private def opToHilbertLM :
    (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin 3 × Fin 3) where
  toFun T := WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦ ⟪e3Basis p.1, T (e3Basis p.2)⟫_ℂ)
  map_add' S T := by ext p; simp [inner_add_right]
  map_smul' c T := by ext p; simp [inner_smul_right]

private lemma opToHilbertLM_eq_zero_iff
    (T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    opToHilbertLM T = 0 ↔ T = 0 := by
  rw [clm_eq_zero_iff_matrix_entries]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
  · exact congr($(h) (i, j))
  · ext ⟨i, j⟩; exact h i j

private def corankTwoFunctional :
    (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ] ℂ where
  toFun T := ⟪e3Basis 0, T (e3Basis 1)⟫_ℂ + ⟪e3Basis 1, T (e3Basis 2)⟫_ℂ
  map_add' S T := by simp [inner_add_right]; ring
  map_smul' c T := by simp [inner_smul_right]; ring

/-- Bounded linear modifier `corankTwoPhi` from `End(ℂ³)` to the Hilbert space `ℂ^(3 × 3)` with
one-dimensional kernel `ℂ ∙ corankTwoA`. -/
def corankTwoPhi :
    (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) →L[ℂ]
      EuclideanSpace ℂ (Fin 3 × Fin 3) :=
  LinearMap.toContinuousLinearMap
    (opToHilbertLM.comp
      (LinearMap.id - ((2 : ℂ)⁻¹ • corankTwoFunctional).smulRight corankTwoA))

/-- `corankTwoPhi T = 0` if and only if `T` is a scalar multiple of `corankTwoA`. -/
theorem corankTwoPhi_eq_zero_iff
    (T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    corankTwoPhi T = 0 ↔ ∃ c : ℂ, T = c • corankTwoA := by
  change opToHilbertLM (T - ((2 : ℂ)⁻¹ * corankTwoFunctional T) • corankTwoA) = 0 ↔ _
  rw [opToHilbertLM_eq_zero_iff, sub_eq_zero]
  constructor
  · intro hT
    exact ⟨(2 : ℂ)⁻¹ * corankTwoFunctional T, hT⟩
  · rintro ⟨c, rfl⟩
    have hfA : corankTwoFunctional corankTwoA = 2 := by
      dsimp [corankTwoFunctional, corankTwoA]
      simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single]
      norm_num
    rw [LinearMap.map_smul, hfA, smul_eq_mul]
    have hc : (2 : ℂ)⁻¹ * (c * 2) = c := by ring
    rw [hc]

@[simp]
theorem corankTwoPhi_corankTwoA : corankTwoPhi corankTwoA = 0 :=
  (corankTwoPhi_eq_zero_iff corankTwoA).mpr ⟨1, (one_smul ℂ corankTwoA).symm⟩

/-- `corankTwoPhi` has trivial kernel on the cone of square-zero operators (`T ^ 2 = 0`). -/
theorem corankTwoPhi_eq_zero_iff_of_sq_eq_zero
    {T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)} (hT : T ^ 2 = 0) :
    corankTwoPhi T = 0 ↔ T = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  obtain ⟨c, rfl⟩ := (corankTwoPhi_eq_zero_iff T).mp h0
  have heval := congr((($hT) (e3Basis 2)) 0)
  simp [sq, corankTwoA, basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] at heval
  ext v i; simp [heval]

/-- For every operator `Z'` on `ℂ³` and every `C ∈ frakCInv Z'`, the `corankTwoPhi`-modified
annihilator `frakSCMod corankTwoPhi C Z'` equals `frakSC C Z'`. -/
theorem frakSCMod_corankTwoPhi_eq_frakSC
    (Z' C : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) (hC : C ∈ frakCInv Z') :
    frakSCMod corankTwoPhi C Z' = frakSC C Z' := by
  have hCZ : C * Z' = 0 := (cInv_mul_and_mul_cInv_of_mem_frakCInv hC).1
  ext B
  rw [mem_frakSCMod_iff, mem_frakSC_iff]
  refine corankTwoPhi_eq_zero_iff_of_sq_eq_zero ?_
  calc
    (Z' * B * C) ^ 2 = Z' * B * (C * Z') * B * C := by rw [sq]; simp [mul_assoc]
    _ = 0 := by rw [hCZ]; simp

private def corankTwoUnit {ε : ℝ} (hε : 0 < ε) :
    (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))ˣ where
  val := basisRankOne 0 0 + (ε : ℂ) • basisRankOne 1 1 + (ε : ℂ) • basisRankOne 2 0 +
    ((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2
  inv := basisRankOne 0 0 + ((ε⁻¹ : ℝ) : ℂ) • basisRankOne 1 1 -
    ((ε⁻¹ : ℝ) : ℂ) • basisRankOne 2 0 + (((ε ^ 2)⁻¹ : ℝ) : ℂ) • basisRankOne 2 2
  val_inv := by
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    refine clm_eq_of_basis_eq fun j ↦ ?_
    fin_cases j <;> ext k <;> fin_cases k <;>
      simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] <;>
      field_simp [hεC]; ring
  inv_val := by
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    refine clm_eq_of_basis_eq fun j ↦ ?_
    fin_cases j <;> ext k <;> fin_cases k <;>
      simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] <;>
      field_simp [hεC]; ring

private lemma corankTwoUnit_conj_corankTwoA {ε : ℝ} (hε : 0 < ε) :
    (corankTwoUnit hε : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) * corankTwoA *
        ↑(corankTwoUnit hε)⁻¹ =
      ((ε⁻¹ : ℝ) : ℂ) • corankTwoA - basisRankOne 1 0 + basisRankOne 2 1 := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  dsimp [corankTwoUnit, corankTwoA]
  refine clm_eq_of_basis_eq fun j ↦ ?_
  fin_cases j <;> ext k <;> fin_cases k <;>
    simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] <;>
    field_simp [hεC]

private lemma norm_corankTwoUnit_sub_le {ε : ℝ} (hε : 0 < ε) :
    ‖(corankTwoUnit hε : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) - corankTwoZ‖ ≤
      2 * ε + ε ^ 2 := by
  have hdiff :
      (corankTwoUnit hε : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) - corankTwoZ =
        (ε : ℂ) • basisRankOne 1 1 + (ε : ℂ) • basisRankOne 2 0 +
          ((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2 := by
    rw [corankTwoZ_eq_basisRankOne]; dsimp [corankTwoUnit]; abel
  rw [hdiff]
  calc
    ‖(ε : ℂ) • basisRankOne 1 1 + (ε : ℂ) • basisRankOne 2 0 +
        ((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2‖
        ≤ ‖(ε : ℂ) • basisRankOne 1 1 + (ε : ℂ) • basisRankOne 2 0‖ +
            ‖((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2‖ := norm_add_le _ _
    _ ≤ ‖(ε : ℂ) • basisRankOne 1 1‖ + ‖(ε : ℂ) • basisRankOne 2 0‖ +
          ‖((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = 2 * ε + ε ^ 2 := by
        simp [norm_smul, abs_of_pos hε, norm_basisRankOne]
        ring

/-- `corankTwoA` is inf-bounded at `corankTwoZ` with respect to `corankTwoPhi`. -/
theorem corankTwoA_mem_frakSCup : corankTwoA ∈ frakSCup corankTwoPhi corankTwoZ := by
  rw [mem_frakSCup_iff, frakNCup_lt_top_iff]
  let L := corankTwoPhi (-basisRankOne 1 0 + basisRankOne 2 1)
  refine ⟨‖L‖₊, fun r hr ↦ ?_⟩
  let ε : ℝ := min (r / 4) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hε_lt : 2 * ε + ε ^ 2 < r := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have h4 : ε ≤ r / 4 := min_le_left _ _
    linarith
  refine ⟨corankTwoUnit hε, (norm_corankTwoUnit_sub_le hε).trans_lt hε_lt, ?_⟩
  have hphi : corankTwoPhi ((corankTwoUnit hε :
      EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) * corankTwoA *
      ↑(corankTwoUnit hε)⁻¹) = L := by
    rw [corankTwoUnit_conj_corankTwoA hε]
    have hlin : ((ε⁻¹ : ℝ) : ℂ) • corankTwoA - basisRankOne 1 0 + basisRankOne 2 1 =
        ((ε⁻¹ : ℝ) : ℂ) • corankTwoA + (-basisRankOne 1 0 + basisRankOne 2 1) := by abel
    rw [hlin, map_add, map_smul, corankTwoPhi_corankTwoA, smul_zero, zero_add]
  rw [hphi]

/-- `corankTwoA` does not belong to the unmodified inf-boundedness set `frakSIdCup corankTwoZ`. -/
theorem corankTwoA_notMem_frakSIdCup : corankTwoA ∉ frakSIdCup corankTwoZ := by
  intro hmem
  have hker := frakSIdCup_subset_frakSKer corankTwoZ hmem
  have he1 : e3Basis 1 ∈ LinearMap.ker
      (corankTwoZ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, corankTwoZ_eq_basisRankOne]
    simp [basisRankOne_apply_basis]
  have hAe1 := hker he1
  rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    corankTwoZ_eq_basisRankOne] at hAe1
  have hval : (basisRankOne 0 0 (corankTwoA (e3Basis 1))) 0 = 1 := by
    dsimp [corankTwoA]
    simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single]
  have h0 : (basisRankOne 0 0 (corankTwoA (e3Basis 1))) 0 = 0 := by rw [hAe1]; rfl
  exact zero_ne_one (h0.symm.trans hval)

/-- Although `corankTwoPhi` is injective on square-zero operators,
`frakSCup corankTwoPhi corankTwoZ ≠ frakSIdCup corankTwoZ`. -/
theorem frakSCup_corankTwoPhi_ne_frakSIdCup :
    frakSCup corankTwoPhi corankTwoZ ≠ frakSIdCup corankTwoZ := by
  intro heq
  exact corankTwoA_notMem_frakSIdCup (heq ▸ corankTwoA_mem_frakSCup)

/-- `corankTwoA` does not belong to `⋃ C ∈ frakCInv corankTwoZ, frakSCMod corankTwoPhi C
corankTwoZ`. -/
theorem corankTwoA_notMem_biUnion_frakSCMod :
    corankTwoA ∉ ⋃ C ∈ frakCInv corankTwoZ, frakSCMod corankTwoPhi C corankTwoZ := by
  simp only [Set.mem_iUnion]
  rintro ⟨C, hC, hmem⟩
  rw [frakSCMod_corankTwoPhi_eq_frakSC corankTwoZ C hC, mem_frakSC_iff] at hmem
  have hZA : corankTwoZ * corankTwoA = basisRankOne 0 1 := by
    rw [corankTwoZ_eq_basisRankOne]
    dsimp [corankTwoA]
    simp [mul_add, basisRankOne_mul]
  rw [hZA] at hmem
  have hrange := (range_eq_ker_and_ker_eq_range_of_mem_frakCInv hC).1
  have he1 : e3Basis 1 ∈ LinearMap.ker
      (corankTwoZ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, corankTwoZ_eq_basisRankOne]
    simp [basisRankOne_apply_basis]
  rw [← hrange] at he1
  obtain ⟨v, hv⟩ := he1
  have hv0 : ((basisRankOne 0 1 * C) v) 0 = 0 := by rw [hmem]; rfl
  have hv1 : ((basisRankOne 0 1 * C) v) 0 = 1 := by
    change (basisRankOne 0 1 (C v)) 0 = 1
    rw [ContinuousLinearMap.coe_coe] at hv
    rw [hv, basisRankOne_apply_basis]
    simp [e3Basis, EuclideanSpace.single]
  exact zero_ne_one (hv0.symm.trans hv1)

/-! ### Dual Corank-`2` Counterexample -/

/-- Dual order-`3` nilpotent operator `E₁₀ + E₂₁` on `EuclideanSpace ℂ (Fin 3)`. -/
def corankTwoADual : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  basisRankOne 1 0 + basisRankOne 2 1

theorem corankTwoADual_def :
    corankTwoADual =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single 1 (1 : ℂ))
          (EuclideanSpace.single 0 (1 : ℂ)) +
        InnerProductSpace.rankOne ℂ (EuclideanSpace.single 2 (1 : ℂ))
          (EuclideanSpace.single 1 (1 : ℂ)) := by rfl

private def corankTwoFunctionalDual :
    (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) →ₗ[ℂ] ℂ where
  toFun T := ⟪e3Basis 1, T (e3Basis 0)⟫_ℂ + ⟪e3Basis 2, T (e3Basis 1)⟫_ℂ
  map_add' S T := by simp [inner_add_right]; ring
  map_smul' c T := by simp [inner_smul_right]; ring

/-- Dual bounded linear modifier `corankTwoPhiDual` with kernel `ℂ ∙ corankTwoADual`. -/
def corankTwoPhiDual :
    (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) →L[ℂ]
      EuclideanSpace ℂ (Fin 3 × Fin 3) :=
  LinearMap.toContinuousLinearMap
    (opToHilbertLM.comp
      (LinearMap.id - ((2 : ℂ)⁻¹ • corankTwoFunctionalDual).smulRight corankTwoADual))

/-- `corankTwoPhiDual T = 0` if and only if `T` is a scalar multiple of `corankTwoADual`. -/
theorem corankTwoPhiDual_eq_zero_iff
    (T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
    corankTwoPhiDual T = 0 ↔ ∃ c : ℂ, T = c • corankTwoADual := by
  change opToHilbertLM (T - ((2 : ℂ)⁻¹ * corankTwoFunctionalDual T) • corankTwoADual) = 0 ↔ _
  rw [opToHilbertLM_eq_zero_iff, sub_eq_zero]
  constructor
  · intro hT
    exact ⟨(2 : ℂ)⁻¹ * corankTwoFunctionalDual T, hT⟩
  · rintro ⟨c, rfl⟩
    have hfA : corankTwoFunctionalDual corankTwoADual = 2 := by
      dsimp [corankTwoFunctionalDual, corankTwoADual]
      simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single]
      norm_num
    rw [LinearMap.map_smul, hfA, smul_eq_mul]
    have hc : (2 : ℂ)⁻¹ * (c * 2) = c := by ring
    rw [hc]

@[simp]
theorem corankTwoPhiDual_corankTwoADual : corankTwoPhiDual corankTwoADual = 0 :=
  (corankTwoPhiDual_eq_zero_iff corankTwoADual).mpr ⟨1, (one_smul ℂ corankTwoADual).symm⟩

/-- `corankTwoPhiDual` is injective on square-zero operators (`T ^ 2 = 0`). -/
theorem corankTwoPhiDual_eq_zero_iff_of_sq_eq_zero
    {T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)} (hT : T ^ 2 = 0) :
    corankTwoPhiDual T = 0 ↔ T = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  obtain ⟨c, rfl⟩ := (corankTwoPhiDual_eq_zero_iff T).mp h0
  have heval := congr((($hT) (e3Basis 0)) 2)
  simp [sq, corankTwoADual, basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] at heval
  ext v i; simp [heval]

private def corankTwoDualUnit {ε : ℝ} (hε : 0 < ε) :
    (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))ˣ where
  val := basisRankOne 0 0 + (ε : ℂ) • basisRankOne 1 1 + (ε : ℂ) • basisRankOne 0 2 +
    ((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2
  inv := basisRankOne 0 0 + ((ε⁻¹ : ℝ) : ℂ) • basisRankOne 1 1 -
    ((ε⁻¹ : ℝ) : ℂ) • basisRankOne 0 2 + (((ε ^ 2)⁻¹ : ℝ) : ℂ) • basisRankOne 2 2
  val_inv := by
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    refine clm_eq_of_basis_eq fun j ↦ ?_
    fin_cases j <;> ext k <;> fin_cases k <;>
      simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] <;>
      field_simp [hεC]; ring
  inv_val := by
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    refine clm_eq_of_basis_eq fun j ↦ ?_
    fin_cases j <;> ext k <;> fin_cases k <;>
      simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] <;>
      field_simp [hεC]; ring

private lemma corankTwoDualUnit_conj_corankTwoADual {ε : ℝ} (hε : 0 < ε) :
    (↑(corankTwoDualUnit hε)⁻¹ :
        EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) * corankTwoADual *
      (corankTwoDualUnit hε : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) =
      ((ε⁻¹ : ℝ) : ℂ) • corankTwoADual - basisRankOne 0 1 + basisRankOne 1 2 := by
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  dsimp [corankTwoDualUnit, corankTwoADual]
  refine clm_eq_of_basis_eq fun j ↦ ?_
  fin_cases j <;> ext k <;> fin_cases k <;>
    simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] <;>
    field_simp [hεC]

private lemma norm_corankTwoDualUnit_sub_le {ε : ℝ} (hε : 0 < ε) :
    ‖(corankTwoDualUnit hε : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) -
        corankTwoZ‖ ≤ 2 * ε + ε ^ 2 := by
  have hdiff :
      (corankTwoDualUnit hε : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) -
          corankTwoZ =
        (ε : ℂ) • basisRankOne 1 1 + (ε : ℂ) • basisRankOne 0 2 +
          ((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2 := by
    rw [corankTwoZ_eq_basisRankOne]; dsimp [corankTwoDualUnit]; abel
  rw [hdiff]
  calc
    ‖(ε : ℂ) • basisRankOne 1 1 + (ε : ℂ) • basisRankOne 0 2 +
        ((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2‖
        ≤ ‖(ε : ℂ) • basisRankOne 1 1 + (ε : ℂ) • basisRankOne 0 2‖ +
            ‖((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2‖ := norm_add_le _ _
    _ ≤ ‖(ε : ℂ) • basisRankOne 1 1‖ + ‖(ε : ℂ) • basisRankOne 0 2‖ +
          ‖((ε ^ 2 : ℝ) : ℂ) • basisRankOne 2 2‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = 2 * ε + ε ^ 2 := by
        simp [norm_smul, abs_of_pos hε, norm_basisRankOne]
        ring

/-- `corankTwoADual` belongs to the modified dual inf-boundedness set
`frakSCupModDual corankTwoPhiDual corankTwoZ`. -/
theorem corankTwoADual_mem_frakSCupModDual :
    corankTwoADual ∈ frakSCupModDual corankTwoPhiDual corankTwoZ := by
  rw [mem_frakSCupModDual_iff, frakNCupModDual_lt_top_iff]
  let L := corankTwoPhiDual (-basisRankOne 0 1 + basisRankOne 1 2)
  refine ⟨‖L‖₊, fun r hr ↦ ?_⟩
  let ε : ℝ := min (r / 4) 1
  have hε : 0 < ε := lt_min (by positivity) zero_lt_one
  have hε_le1 : ε ≤ 1 := min_le_right _ _
  have hε_lt : 2 * ε + ε ^ 2 < r := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have h4 : ε ≤ r / 4 := min_le_left _ _
    linarith
  refine ⟨corankTwoDualUnit hε, (norm_corankTwoDualUnit_sub_le hε).trans_lt hε_lt, ?_⟩
  have hphi : corankTwoPhiDual ((↑(corankTwoDualUnit hε)⁻¹ :
      EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) * corankTwoADual *
      (corankTwoDualUnit hε : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))) = L := by
    rw [corankTwoDualUnit_conj_corankTwoADual hε]
    have hlin : ((ε⁻¹ : ℝ) : ℂ) • corankTwoADual - basisRankOne 0 1 + basisRankOne 1 2 =
        ((ε⁻¹ : ℝ) : ℂ) • corankTwoADual + (-basisRankOne 0 1 + basisRankOne 1 2) := by abel
    rw [hlin, map_add, map_smul, corankTwoPhiDual_corankTwoADual, smul_zero, zero_add]
  rw [hphi]

/-- `corankTwoADual` does not belong to the unmodified dual inf-boundedness set
`frakSCupDual corankTwoZ`. -/
theorem corankTwoADual_notMem_frakSCupDual :
    corankTwoADual ∉ frakSCupDual corankTwoZ := by
  intro hmem
  have himg := frakSCupDual_subset_frakSImg_hilbert corankTwoZ hmem
  have he0 : e3Basis 0 ∈ LinearMap.range
      (corankTwoZ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
    refine ⟨e3Basis 0, ?_⟩
    rw [ContinuousLinearMap.coe_coe, corankTwoZ_eq_basisRankOne]
    simp [basisRankOne_apply_basis]
  obtain ⟨w, hw⟩ := himg he0
  have hw1 := congr($hw 1)
  rw [ContinuousLinearMap.coe_coe, corankTwoZ_def, diagProjOp_apply_coordinate] at hw1
  dsimp [corankTwoADual] at hw1
  simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] at hw1

/-- `corankTwoADual` does not belong to
`⋃ C ∈ frakCInv corankTwoZ, frakSCModDual corankTwoPhiDual C corankTwoZ`. -/
theorem corankTwoADual_notMem_biUnion_frakSCModDual :
    corankTwoADual ∉
      ⋃ C ∈ frakCInv corankTwoZ, frakSCModDual corankTwoPhiDual C corankTwoZ := by
  simp only [Set.mem_iUnion]
  rintro ⟨C, hC, hmem⟩
  rw [mem_frakSCModDual_iff] at hmem
  have hsq : (C * corankTwoADual * corankTwoZ) ^ 2 = 0 := by
    calc
      (C * corankTwoADual * corankTwoZ) ^ 2
          = C * corankTwoADual * corankTwoZ * (C * corankTwoADual * corankTwoZ) := sq _
      _ = C * corankTwoADual * (corankTwoZ * C) * corankTwoADual * corankTwoZ := by
          simp [mul_assoc]
      _ = 0 := by rw [(cInv_mul_and_mul_cInv_of_mem_frakCInv hC).2]; simp
  have h0 : C * corankTwoADual * corankTwoZ = 0 :=
    (corankTwoPhiDual_eq_zero_iff_of_sq_eq_zero hsq).mp hmem
  have hAZ : corankTwoADual * corankTwoZ = basisRankOne 1 0 := by
    rw [corankTwoZ_eq_basisRankOne]
    dsimp [corankTwoADual]
    simp [add_mul, basisRankOne_mul]
  rw [mul_assoc, hAZ] at h0
  have hCe1 : C (e3Basis 1) = 0 := by
    have hev := congr($h0 (e3Basis 0))
    simpa [basisRankOne_apply_basis] using hev
  have hker_eq := (range_eq_ker_and_ker_eq_range_of_mem_frakCInv hC).2
  have he1_ker : e3Basis 1 ∈ LinearMap.ker
      (C : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := hCe1
  rw [hker_eq] at he1_ker
  obtain ⟨w, hw⟩ := he1_ker
  have hw1 := congr($hw 1)
  rw [ContinuousLinearMap.coe_coe, corankTwoZ_def, diagProjOp_apply_coordinate] at hw1
  simp [e3Basis, EuclideanSpace.single] at hw1

/-! ### Standing-Hypothesis Non-Vacuity Witness and Disproofs -/

private def corankTwoGoodPath : GoodPath corankTwoZ :=
  let Q : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    basisRankOne 1 1 + basisRankOne 2 2
  GoodPath.mk'
    (fun _ ↦ Q) (constFormalMultilinearSeries ℝ ℝ Q) hasFPowerSeriesAt_const
    Q (fun _ ↦ corankTwoZ) (constFormalMultilinearSeries ℝ ℝ corankTwoZ) hasFPowerSeriesAt_const
    (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [corankTwoZ_eq_basisRankOne]
      refine clm_eq_of_basis_eq fun j ↦ ?_
      fin_cases j <;> ext k <;> fin_cases k <;>
        simp [Q, basisRankOne_apply_basis, e3Basis, EuclideanSpace.single,
          ← Complex.coe_smul] <;>
        field_simp [htC])
    (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      rw [corankTwoZ_eq_basisRankOne]
      refine clm_eq_of_basis_eq fun j ↦ ?_
      fin_cases j <;> ext k <;> fin_cases k <;>
        simp [Q, basisRankOne_apply_basis, e3Basis, EuclideanSpace.single,
          ← Complex.coe_smul] <;>
        field_simp [htC])

/-- Standing-hypothesis non-vacuity witness for the corank-`2` counterexample on
`EuclideanSpace ℂ (Fin 3)`: `corankTwoZ` is nonzero, singular, has generalized index zero, admits
a nonempty polar residue set `frakCInv corankTwoZ`, and has two-dimensional kernel, while both
modifiers `corankTwoPhi` and `corankTwoPhiDual` are nonzero. -/
theorem corankTwo_standing_hyps_witness :
    corankTwoZ ≠ 0 ∧
      ¬ IsUnit corankTwoZ ∧
      IsGenIndexZero corankTwoZ ∧
      (frakCInv corankTwoZ).Nonempty ∧
      Module.finrank ℂ
        (LinearMap.ker
          (corankTwoZ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) = 2 ∧
      corankTwoPhi ≠ 0 ∧
      corankTwoPhiDual ≠ 0 := by
  refine ⟨?_, ?_, isGenIndexZero_corankTwoZ, ⟨_, corankTwoGoodPath, rfl⟩,
    finrank_ker_corankTwoZ, ?_, ?_⟩
  · intro h0
    have hval := congr(($h0 (e3Basis 0)) 0)
    rw [corankTwoZ_eq_basisRankOne] at hval
    simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] at hval
  · intro hunit
    let u := hunit.unit
    have h1 : ((↑u⁻¹ * corankTwoZ) (e3Basis 1)) 1 = 1 := by
      have hmul : (↑u⁻¹ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) *
          corankTwoZ = 1 := u.inv_val
      rw [hmul]; simp [e3Basis, EuclideanSpace.single]
    have h0 : ((↑u⁻¹ * corankTwoZ) (e3Basis 1)) 1 = 0 := by
      change (↑u⁻¹ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
        (corankTwoZ (e3Basis 1)) 1 = 0
      rw [corankTwoZ_eq_basisRankOne]
      simp [basisRankOne_apply_basis]
    exact zero_ne_one (h0.symm.trans h1)
  · intro hphi0
    have h0 : corankTwoPhi (basisRankOne 0 0) = 0 := by rw [hphi0]; rfl
    obtain ⟨c, hc⟩ := (corankTwoPhi_eq_zero_iff (basisRankOne 0 0)).mp h0
    have hval := congr(($hc (e3Basis 0)) 0)
    dsimp [corankTwoA] at hval
    simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] at hval
  · intro hphi0
    have h0 : corankTwoPhiDual (basisRankOne 0 0) = 0 := by rw [hphi0]; rfl
    obtain ⟨c, hc⟩ := (corankTwoPhiDual_eq_zero_iff (basisRankOne 0 0)).mp h0
    have hval := congr(($hc (e3Basis 0)) 0)
    dsimp [corankTwoADual] at hval
    simp [basisRankOne_apply_basis, e3Basis, EuclideanSpace.single] at hval

/-- `BanachModifiedCupUnionConjecture` fails on `End(ℂ³)` when `dim_ℂ (ker Z) = 2`. -/
theorem not_banachModifiedCupUnionConjecture : ¬ BanachModifiedCupUnionConjecture.{0, 0} := by
  intro hconj
  rw [banachModifiedCupUnionConjecture_iff] at hconj
  have huniv := hconj (EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
    (EuclideanSpace ℂ (Fin 3 × Fin 3)) corankTwoPhi corankTwoZ
  have hmem : corankTwoA ∈
      ⋃ C ∈ frakCInv corankTwoZ, frakSCMod corankTwoPhi C corankTwoZ := by
    rw [← huniv]
    exact corankTwoA_mem_frakSCup
  exact corankTwoA_notMem_biUnion_frakSCMod hmem

/-- The Hilbert-space modified inf-boundedness union identity (`X, Y` Hilbert spaces) fails on
`EuclideanSpace ℂ (Fin 3)` for `corankTwoZ = diag(1, 0, 0)` (`dim_ℂ (ker Z) = 2`). -/
theorem not_hilbert_hadamard_general :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y) (Z' : X →L[ℂ] X),
        IsGenIndexZero Z' →
        frakSCup φ Z' = ⋃ C ∈ frakCInv Z', frakSCMod φ C Z' := by
  intro hthm
  have heq := hthm (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3 × Fin 3))
    corankTwoPhi corankTwoZ isGenIndexZero_corankTwoZ
  exact corankTwoA_notMem_biUnion_frakSCMod (heq ▸ corankTwoA_mem_frakSCup)

/-- The Banach-codomain modified inf-boundedness union identity (`X` Hilbert, `Y` Banach) fails on
`EuclideanSpace ℂ (Fin 3)` for `corankTwoZ = diag(1, 0, 0)`. -/
theorem not_intro_hilbert_hadamard_general :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y) (Z' : X →L[ℂ] X),
        IsGenIndexZero Z' →
        frakSCup φ Z' = ⋃ C ∈ frakCInv Z', frakSCMod φ C Z' :=
  fun h ↦ not_hilbert_hadamard_general fun X Y _ _ _ _ _ _ φ Z' hZ ↦ h X Y φ Z' hZ

/-- The dual Hilbert-space modified inf-boundedness union identity (`X, Y` Hilbert spaces) fails on
`EuclideanSpace ℂ (Fin 3)` for `corankTwoZ = diag(1, 0, 0)`. -/
theorem not_hilbert_hadamard_general_dual :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y) (Z : X →L[ℂ] X),
        IsGenIndexZero Z →
        frakSCupModDual φ Z = ⋃ C ∈ frakCInv Z, frakSCModDual φ C Z := by
  intro hthm
  have heq := hthm (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3 × Fin 3))
    corankTwoPhiDual corankTwoZ isGenIndexZero_corankTwoZ
  exact corankTwoADual_notMem_biUnion_frakSCModDual (heq ▸ corankTwoADual_mem_frakSCupModDual)

/-- The dual Banach-codomain modified inf-boundedness union identity (`X` Hilbert, `Y` Banach)
fails on `EuclideanSpace ℂ (Fin 3)` for `corankTwoZ = diag(1, 0, 0)`. -/
theorem not_intro_hilbert_hadamard_general_dual :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y) (Z : X →L[ℂ] X),
        IsGenIndexZero Z →
        frakSCupModDual φ Z = ⋃ C ∈ frakCInv Z, frakSCModDual φ C Z :=
  fun h ↦ not_hilbert_hadamard_general_dual fun X Y _ _ _ _ _ _ φ Z hZ ↦ h X Y φ Z hZ

/-- The pointwise modified-annihilator equivalence for `frakSCup` fails even when both `X` and `Y`
are Hilbert spaces: `∀ C ∈ frakCInv corankTwoZ, frakSCMod corankTwoPhi C corankTwoZ =
frakSC C corankTwoZ`, yet `frakSCup corankTwoPhi corankTwoZ ≠ frakSIdCup corankTwoZ`. -/
theorem not_prop_frakSCup_eq_iff_frakSCMod_eq_hilbert :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y) (Z : X →L[ℂ] X),
        IsGenIndexZero Z →
        (frakSCup φ Z = frakSIdCup Z ↔ ∀ C ∈ frakCInv Z, frakSCMod φ C Z = frakSC C Z) := by
  intro hprop
  have hiff := hprop (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3 × Fin 3))
    corankTwoPhi corankTwoZ isGenIndexZero_corankTwoZ
  exact frakSCup_corankTwoPhi_ne_frakSIdCup
    (hiff.mpr fun C hC ↦ frakSCMod_corankTwoPhi_eq_frakSC corankTwoZ C hC)

/-- The pointwise modified-annihilator equivalence for `frakSCup` (`X` Hilbert, `Y` Banach) fails
on `EuclideanSpace ℂ (Fin 3)` for `corankTwoZ = diag(1, 0, 0)` and `corankTwoPhi`. -/
theorem not_prop_frakSCup_eq_iff_frakSCMod_eq :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y) (Z : X →L[ℂ] X),
        IsGenIndexZero Z →
        (frakSCup φ Z = frakSIdCup Z ↔ ∀ C ∈ frakCInv Z, frakSCMod φ C Z = frakSC C Z) :=
  fun h ↦ not_prop_frakSCup_eq_iff_frakSCMod_eq_hilbert fun X Y _ _ _ _ _ _ φ Z hZ ↦ h X Y φ Z hZ

/-- The Hilbert-space square-zero characterization of identity-equivalent modifiers (`X, Y` Hilbert
spaces) fails on `EuclideanSpace ℂ (Fin 3)`: `corankTwoPhi` vanishes on no nonzero square-zero
operator, yet `frakSCup corankTwoPhi corankTwoZ ≠ frakSIdCup corankTwoZ`. -/
theorem not_thm_frakSCup_eq_iff_sq_eq_zero :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y),
        (∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCup φ Z = frakSIdCup Z) ↔
          (∀ T : X →L[ℂ] X, T ^ 2 = 0 → (φ T = 0 ↔ T = 0)) := by
  intro hthm
  have hiff := hthm (EuclideanSpace ℂ (Fin 3)) (EuclideanSpace ℂ (Fin 3 × Fin 3))
    corankTwoPhi
  have hcup := hiff.mpr fun _ hT ↦ corankTwoPhi_eq_zero_iff_of_sq_eq_zero hT
  exact frakSCup_corankTwoPhi_ne_frakSIdCup (hcup corankTwoZ isGenIndexZero_corankTwoZ)

/-- The Banach-codomain square-zero characterization of identity-equivalent modifiers (`X` Hilbert,
`Y` Banach) fails on `EuclideanSpace ℂ (Fin 3)`. -/
theorem not_intro_thm_frakSCup_eq_iff_sq_eq_zero :
    ¬ ∀ (X Y : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
        (φ : (X →L[ℂ] X) →L[ℂ] Y),
        (∀ Z : X →L[ℂ] X, IsGenIndexZero Z → frakSCup φ Z = frakSIdCup Z) ↔
          (∀ T : X →L[ℂ] X, T ^ 2 = 0 → (φ T = 0 ↔ T = 0)) :=
  fun h ↦ not_thm_frakSCup_eq_iff_sq_eq_zero fun X Y _ _ _ _ _ _ φ ↦ h X Y φ

end CorankTwoCounterexample

end

end Papers.arxiv_2410_19161
