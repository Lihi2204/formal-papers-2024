module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided MIMO Systems",
   arXiv:2411.06309 (v2), https://arxiv.org/abs/2411.06309v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2411_06309.ChannelModel
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Single-RIS Equivalent Channels and Bilinear Optimization for Multipath Multi-RIS MIMO

This module formalizes the single-RIS equivalent channel factorizations and subproblem optimality
theory from Section VII-A and Section VII-B of Nerini–Gradoni–Clerckx (`arXiv:2411.06309v2`)
under standard Lean axioms: single-RIS equivalent channel matrices and coordinate-update
invariance for both the physics-compliant and widely used multi-hop models, the auxiliary
unit-vector bilinear reformulation of spectral-norm maximization, dominant singular-vector
attainment, and closed-form global optimality of the diagonal phase update for fixed auxiliary
vectors `(u, v)`.

## Main declarations

* `Papers.arxiv_2411_06309.l2_opNorm_unitary_le_one`,
  `Papers.arxiv_2411_06309.l2_opNorm_unitary_eq_one`,
  `Papers.arxiv_2411_06309.l2_opNorm_unitary_sub_one_le_two`,
  `Papers.arxiv_2411_06309.l2_opNorm_descProd_le`: unitary spectral-norm identities and
  descending-product submultiplicative bounds.
* `Papers.arxiv_2411_06309.equivChannelRI`, `Papers.arxiv_2411_06309.equivChannelIT`,
  `Papers.arxiv_2411_06309.channelPhysics_eq_equiv_single_ris`,
  `Papers.arxiv_2411_06309.equivChannelRI_update_self`,
  `Papers.arxiv_2411_06309.equivChannelIT_update_self`: physics-compliant single-RIS
  factorization and coordinate-update invariance.
* `Papers.arxiv_2411_06309.equivWidelyUsedRI`, `Papers.arxiv_2411_06309.equivWidelyUsedIT`,
  `Papers.arxiv_2411_06309.channelWidelyUsed_eq_equiv_single_ris`,
  `Papers.arxiv_2411_06309.equivWidelyUsedRI_update_self`,
  `Papers.arxiv_2411_06309.equivWidelyUsedIT_update_self`: widely used single-RIS factorization
  and coordinate-update invariance.
* `Papers.arxiv_2411_06309.norm_dotProduct_mulVec_sq_le_opNorm_sq`,
  `Papers.arxiv_2411_06309.exists_dominant_singular_vectors_eq_opNorm_sq`,
  `Papers.arxiv_2411_06309.singleRIS_maximizer_iff_exists_unit_bilinear_maximizer`,
  `Papers.arxiv_2411_06309.sSup_singleRIS_gain_eq_bilinear`,
  `Papers.arxiv_2411_06309.singleRIS_widelyUsed_maximizer_iff_exists_unit_bilinear_maximizer`,
  `Papers.arxiv_2411_06309.sSup_singleRIS_widelyUsed_gain_eq_bilinear`: bilinear spectral-norm
  equivalence and dominant singular-vector attainment for both models.
* `Papers.arxiv_2411_06309.multipathStepIPhase`,
  `Papers.arxiv_2411_06309.multipathStepIPhase_optimal`,
  `Papers.arxiv_2411_06309.widelyUsedStepIPhase`,
  `Papers.arxiv_2411_06309.widelyUsedStepIPhase_optimal`: closed-form global optimal D-RIS phase
  solutions for the fixed-`(u, v)` subproblem under both channel models.

## Source correspondence

* `main.tex`: `\label{sec:gain-multipath}`, and Section VII-B equivalent channels and bilinear
  reformulation.

## Formalization Notes

None in the mathematical claims formalized in this module. (Prose in `main.tex` writes `1 × N_I`
and `N_I × 1` for the auxiliary vectors `u` and `v`, whereas multiplying `H_{RI,ℓ} ∈ ℂ^{N_R × N_I}`
on the left and `H_{IT,ℓ} ∈ ℂ^{N_I × N_T}` on the right uniquely determines `u ∈ ℂ^{1 × N_R}` and
`v ∈ ℂ^{N_T × 1}`.)
-/

public section

namespace Papers.arxiv_2411_06309

open scoped Matrix Matrix.Norms.L2Operator BigOperators

/-! ### Unitary Spectral Norm Helpers -/

section UnitaryNorm

/-- Every unitary matrix has spectral (`L2` operator) norm at most `1`. -/
theorem l2_opNorm_unitary_le_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖U‖ ≤ 1 := by
  have hU' : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  nlinarith [norm_nonneg U, show ‖U‖ * ‖U‖ ≤ 1 by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, hU']; exact Matrix.l2_opNorm_one_le]

/-- Every nonempty unitary matrix has spectral (`L2` operator) norm equal to `1`. -/
theorem l2_opNorm_unitary_eq_one {n : ℕ} (hn : 0 < n) {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖U‖ = 1 := by
  have hU' : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hone : (1 : ℝ) ≤ ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
    simpa using Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin n) (Fin n) ℂ) ⟨0, hn⟩ ⟨0, hn⟩
  nlinarith [norm_nonneg U, l2_opNorm_unitary_le_one hU, show 1 ≤ ‖U‖ * ‖U‖ by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U, hU']; exact hone]

/-- Spectral norm of `U - I` is at most `2` for any unitary matrix `U`. -/
lemma l2_opNorm_unitary_sub_one_le_two {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : ‖U - 1‖ ≤ 2 :=
  (norm_sub_le U 1).trans (by
    linarith [l2_opNorm_unitary_le_one hU, (Matrix.l2_opNorm_one_le :
      ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1)])

/-- Submultiplicativity bound for descending matrix products `descProd f lo count`. -/
lemma l2_opNorm_descProd_le {n : ℕ} (f : ℕ → Matrix (Fin n) (Fin n) ℂ) (lo count : ℕ) :
    ‖descProd f lo count‖ ≤ ∏ t ∈ Finset.range count, ‖f (lo + t)‖ := by
  induction count with
  | zero => rw [descProd_zero, Finset.prod_range_zero]; exact Matrix.l2_opNorm_one_le
  | succ count ih =>
    rw [descProd_succ_left, Finset.prod_range_succ, mul_comm]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

end UnitaryNorm

/-! ### Single-RIS Equivalent Channel Factorizations -/

section EquivalentChannels

variable {N_T N_R L N_I : ℕ}

/-- Equivalent RIS-to-receiver channel for the `ℓ`-th RIS in the widely used multi-hop model:
`H'_{RI,ℓ} = H_{RI,L} ∏_{k=L}^{ℓ+1} (Θ_k H_{k,k-1})`. -/
noncomputable def equivWidelyUsedRI (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) : Matrix (Fin N_R) (Fin N_I) ℂ :=
  H_RI_L * descProd (fun k ↦ if hk : k < L - 1 then
    Θ ⟨k + 1, by omega⟩ * H_hop ⟨k, hk⟩ else 1) ℓ.1 (L - 1 - ℓ.1)

lemma equivWidelyUsedRI_def (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) :
    equivWidelyUsedRI H_RI_L H_hop Θ ℓ = H_RI_L * descProd (fun k ↦ if hk : k < L - 1 then
      Θ ⟨k + 1, by omega⟩ * H_hop ⟨k, hk⟩ else 1) ℓ.1 (L - 1 - ℓ.1) := by rfl

/-- Equivalent transmitter-to-RIS channel for the `ℓ`-th RIS in the widely used multi-hop model:
`H'_{IT,ℓ} = (∏_{k=ℓ-1}^{1} (H_{k+1,k} Θ_k)) H_{IT,1}`. -/
noncomputable def equivWidelyUsedIT (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) : Matrix (Fin N_I) (Fin N_T) ℂ :=
  descProd (fun k ↦ if hk : k < L - 1 then H_hop ⟨k, hk⟩ * Θ ⟨k, by omega⟩ else 1) 0 ℓ.1 * H_IT_1

lemma equivWidelyUsedIT_def (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) :
    equivWidelyUsedIT H_hop H_IT_1 Θ ℓ = descProd (fun k ↦ if hk : k < L - 1 then
      H_hop ⟨k, hk⟩ * Θ ⟨k, by omega⟩ else 1) 0 ℓ.1 * H_IT_1 := by rfl

/-- Equivalent RIS-to-receiver channel for the `ℓ`-th RIS in the physics-compliant multi-hop
model: `H_{RI,ℓ} = H_{RI,L} ∏_{k=L}^{ℓ+1} ((Θ_k - I) H_{k,k-1})`. -/
noncomputable def equivChannelRI (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) : Matrix (Fin N_R) (Fin N_I) ℂ :=
  H_RI_L * descProd (fun k ↦ if hk : k < L - 1 then
    (Θ ⟨k + 1, by omega⟩ - 1) * H_hop ⟨k, hk⟩ else 1) ℓ.1 (L - 1 - ℓ.1)

lemma equivChannelRI_def (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) :
    equivChannelRI H_RI_L H_hop Θ ℓ = H_RI_L * descProd (fun k ↦ if hk : k < L - 1 then
      (Θ ⟨k + 1, by omega⟩ - 1) * H_hop ⟨k, hk⟩ else 1) ℓ.1 (L - 1 - ℓ.1) := by rfl

/-- Equivalent transmitter-to-RIS channel for the `ℓ`-th RIS in the physics-compliant multi-hop
model: `H_{IT,ℓ} = (∏_{k=ℓ-1}^{1} (H_{k+1,k} (Θ_k - I))) H_{IT,1}`. -/
noncomputable def equivChannelIT (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) : Matrix (Fin N_I) (Fin N_T) ℂ :=
  descProd (fun k ↦ if hk : k < L - 1 then
    H_hop ⟨k, hk⟩ * (Θ ⟨k, by omega⟩ - 1) else 1) 0 ℓ.1 * H_IT_1

lemma equivChannelIT_def (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) :
    equivChannelIT H_hop H_IT_1 Θ ℓ = descProd (fun k ↦ if hk : k < L - 1 then
      H_hop ⟨k, hk⟩ * (Θ ⟨k, by omega⟩ - 1) else 1) 0 ℓ.1 * H_IT_1 := by rfl

@[simp] lemma equivWidelyUsedRI_last (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    equivWidelyUsedRI H_RI_L H_hop Θ ⟨L - 1, by omega⟩ = H_RI_L := by simp [equivWidelyUsedRI_def]

@[simp] lemma equivWidelyUsedIT_first (hL : 1 ≤ L)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    equivWidelyUsedIT H_hop H_IT_1 Θ ⟨0, hL⟩ = H_IT_1 := by simp [equivWidelyUsedIT_def]

@[simp] lemma equivChannelRI_last (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    equivChannelRI H_RI_L H_hop Θ ⟨L - 1, by omega⟩ = H_RI_L := by simp [equivChannelRI_def]

@[simp] lemma equivChannelIT_first (hL : 1 ≤ L)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    equivChannelIT H_hop H_IT_1 Θ ⟨0, hL⟩ = H_IT_1 := by simp [equivChannelIT_def]

/-- Exact single-RIS factorization `H' = H'_{RI,ℓ} Θ_ℓ H'_{IT,ℓ}` for every RIS `ℓ : Fin L` in the
widely used multi-hop channel model. -/
theorem channelWidelyUsed_eq_equiv_single_ris (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) :
    channelWidelyUsed hL H_RI_L H_hop H_IT_1 Θ =
      equivWidelyUsedRI H_RI_L H_hop Θ ℓ * Θ ℓ * equivWidelyUsedIT H_hop H_IT_1 Θ ℓ := by
  rw [channelWidelyUsed_def, equivWidelyUsedRI_def, equivWidelyUsedIT_def]
  let A : ℕ → Matrix (Fin N_I) (Fin N_I) ℂ := fun k ↦ if hk : k < L then Θ ⟨k, hk⟩ else 1
  let B : ℕ → Matrix (Fin N_I) (Fin N_I) ℂ := fun k ↦ if hk : k < L - 1 then H_hop ⟨k, hk⟩ else 1
  have hcongr_full :
      descProd (fun p ↦ if hp : p < L - 1 then H_hop ⟨p, hp⟩ * Θ ⟨p, by omega⟩ else 1) 0 (L - 1) =
        descProd (fun p ↦ B p * A p) 0 (L - 1) :=
    descProd_congr fun k _ hk ↦ by simp [A, B, show k < L - 1 by omega, show k < L by omega]
  have hsplit : descProd (fun p ↦ B p * A p) 0 (L - 1) =
      descProd (fun p ↦ B p * A p) ℓ.1 (L - 1 - ℓ.1) * descProd (fun p ↦ B p * A p) 0 ℓ.1 := by
    have h := descProd_add (fun p ↦ B p * A p) 0 (L - 1 - ℓ.1) ℓ.1
    rwa [show (L - 1 - ℓ.1) + ℓ.1 = L - 1 by omega, Nat.zero_add] at h
  have hshift : Θ ⟨L - 1, by omega⟩ * descProd (fun p ↦ B p * A p) ℓ.1 (L - 1 - ℓ.1) =
      descProd (fun k ↦ if hk : k < L - 1 then Θ ⟨k + 1, by omega⟩ * H_hop ⟨k, hk⟩ else 1)
        ℓ.1 (L - 1 - ℓ.1) * Θ ℓ := by
    have hm := mul_descProd_shift A B ℓ.1 (L - 1 - ℓ.1)
    rw [show A (ℓ.1 + (L - 1 - ℓ.1)) = Θ ⟨L - 1, by omega⟩ by
      simp [A, show ℓ.1 + (L - 1 - ℓ.1) = L - 1 by omega, show L - 1 < L by omega],
      show A ℓ.1 = Θ ℓ by simp [A, ℓ.2]] at hm
    exact hm.trans (congrArg (· * Θ ℓ) (descProd_congr fun k _ hk ↦ by
      simp [A, B, show k < L - 1 by omega, show k + 1 < L by omega]))
  have hlow : descProd (fun p ↦ B p * A p) 0 ℓ.1 =
      descProd (fun k ↦ if hk : k < L - 1 then H_hop ⟨k, hk⟩ * Θ ⟨k, by omega⟩ else 1) 0 ℓ.1 :=
    descProd_congr fun k _ hk ↦ by simp [A, B, show k < L - 1 by omega, show k < L by omega]
  rw [hcongr_full, hsplit, hlow]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Θ ⟨L - 1, by omega⟩), hshift]; simp only [Matrix.mul_assoc]

/-- Exact single-RIS factorization `H = H_{RI,ℓ} (Θ_ℓ - I) H_{IT,ℓ}` for every RIS `ℓ : Fin L` in
the physics-compliant multi-hop channel model. -/
theorem channelPhysics_eq_equiv_single_ris (hL : 1 ≤ L) (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ) (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) :
    channelPhysics hL H_RI_L H_hop H_IT_1 Θ =
      equivChannelRI H_RI_L H_hop Θ ℓ * (Θ ℓ - 1) * equivChannelIT H_hop H_IT_1 Θ ℓ := by
  rw [channelPhysics_eq_channelWidelyUsed_sub_one]
  exact channelWidelyUsed_eq_equiv_single_ris hL H_RI_L H_hop H_IT_1 (fun m ↦ Θ m - 1) ℓ

/-- Updating `Θ` at coordinate `ℓ` leaves `equivWidelyUsedRI` at `ℓ` invariant. -/
lemma equivWidelyUsedRI_update_self (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) (M : Matrix (Fin N_I) (Fin N_I) ℂ) :
    equivWidelyUsedRI H_RI_L H_hop (Function.update Θ ℓ M) ℓ =
      equivWidelyUsedRI H_RI_L H_hop Θ ℓ := by
  rw [equivWidelyUsedRI_def, equivWidelyUsedRI_def]
  congr 1
  refine descProd_congr fun k _ hkhi ↦ ?_
  by_cases hk : k < L - 1
  · have hne : (⟨k + 1, by omega⟩ : Fin L) ≠ ℓ := fun h ↦ by
      have : k + 1 = ℓ.1 := congrArg Fin.val h; omega
    simp [hk, Function.update_of_ne hne]
  · simp [hk]

/-- Updating `Θ` at coordinate `ℓ` leaves `equivWidelyUsedIT` at `ℓ` invariant. -/
lemma equivWidelyUsedIT_update_self (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L)
    (M : Matrix (Fin N_I) (Fin N_I) ℂ) :
    equivWidelyUsedIT H_hop H_IT_1 (Function.update Θ ℓ M) ℓ =
      equivWidelyUsedIT H_hop H_IT_1 Θ ℓ := by
  rw [equivWidelyUsedIT_def, equivWidelyUsedIT_def]
  congr 1
  refine descProd_congr fun k _ hkhi ↦ ?_
  have hne : (⟨k, by omega⟩ : Fin L) ≠ ℓ := fun h ↦ by
    have : k = ℓ.1 := congrArg Fin.val h; omega
  simp [show k < L - 1 by omega, Function.update_of_ne hne]

/-- Updating `Θ` at coordinate `ℓ` leaves `equivChannelRI` at `ℓ` invariant. -/
lemma equivChannelRI_update_self (H_RI_L : Matrix (Fin N_R) (Fin N_I) ℂ)
    (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L) (M : Matrix (Fin N_I) (Fin N_I) ℂ) :
    equivChannelRI H_RI_L H_hop (Function.update Θ ℓ M) ℓ = equivChannelRI H_RI_L H_hop Θ ℓ := by
  rw [equivChannelRI_def, equivChannelRI_def]; congr 1; refine descProd_congr fun k _ hkhi ↦ ?_
  by_cases hk : k < L - 1
  · have hne : (⟨k + 1, by omega⟩ : Fin L) ≠ ℓ := fun h ↦ by
      have : k + 1 = ℓ.1 := congrArg Fin.val h; omega
    simp [hk, Function.update_of_ne hne]
  · simp [hk]

/-- Updating `Θ` at coordinate `ℓ` leaves `equivChannelIT` at `ℓ` invariant. -/
lemma equivChannelIT_update_self (H_hop : Fin (L - 1) → Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT_1 : Matrix (Fin N_I) (Fin N_T) ℂ) (Θ : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (ℓ : Fin L)
    (M : Matrix (Fin N_I) (Fin N_I) ℂ) :
    equivChannelIT H_hop H_IT_1 (Function.update Θ ℓ M) ℓ = equivChannelIT H_hop H_IT_1 Θ ℓ := by
  rw [equivChannelIT_def, equivChannelIT_def]; congr 1; refine descProd_congr fun k _ hkhi ↦ ?_
  have hne : (⟨k, by omega⟩ : Fin L) ≠ ℓ := fun h ↦ by have : k = ℓ.1 := congrArg Fin.val h; omega
  simp [show k < L - 1 by omega, Function.update_of_ne hne]

end EquivalentChannels

/-! ### Bilinear Reformulation and Dominant Singular-Vector Optimality -/

section BilinearSingularVectors

private lemma norm_toLp_star_eq {m : ℕ} (u : EuclideanSpace ℂ (Fin m)) :
    ‖WithLp.toLp 2 (star u.ofLp)‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma dotProduct_eq_inner_toLp_star {m : ℕ} (u y : EuclideanSpace ℂ (Fin m)) :
    u.ofLp ⬝ᵥ y.ofLp = @inner ℂ _ _ (WithLp.toLp 2 (star u.ofLp)) y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

/-- Cauchy–Schwarz / operator-norm upper bound `|u A v|^2 ≤ ‖A‖^2` for unit vectors `u` and `v`. -/
theorem norm_dotProduct_mulVec_sq_le_opNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    {u : EuclideanSpace ℂ (Fin m)} {v : EuclideanSpace ℂ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
  have hy : ‖(WithLp.toLp 2 (A *ᵥ v.ofLp) : EuclideanSpace ℂ (Fin m))‖ ≤ ‖A‖ := by
    simpa [hv] using Matrix.l2_opNorm_mulVec A v
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [dotProduct_eq_inner_toLp_star u (WithLp.toLp 2 (A *ᵥ v.ofLp))]
  exact (norm_inner_le_norm _ _).trans (by rw [norm_toLp_star_eq, hu, one_mul]; exact hy)

/-- Dominant singular value of `Matrix.toEuclideanLin A` equals the spectral norm `‖A‖`. -/
theorem singularValues_zero_toEuclideanLin_eq_opNorm {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.toEuclideanLin A).singularValues 0 = ‖A‖ := by
  let T := Matrix.toEuclideanLin A
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) := ⟨0, by omega⟩
  have hop_le : ‖A‖ ≤ T.singularValues 0 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _
      ((norm_nonneg _).trans_eq (T.norm_apply_rightSingularBasis i₀)) fun x ↦
      T.norm_apply_le_singularValues_mul_norm ?_
    rw [show {i : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) | 0 ≤ (i : ℕ)} = Set.univ by
      ext i; simp]; simp
  have hle_op : T.singularValues 0 ≤ ‖A‖ := by
    rw [Matrix.l2_opNorm_def, (T.norm_apply_rightSingularBasis i₀).symm]
    simpa [T.rightSingularBasis.orthonormal.1 i₀] using
      T.toContinuousLinearMap.le_opNorm (T.rightSingularBasis i₀)
  exact le_antisymm hle_op hop_le

/-- Existence of unit dominant left and right singular vectors `(u_left, v)` of `A` satisfying
`A v = ‖A‖ u_left`, `Aᴴ u_left = ‖A‖ v`, and achieving `|u A v|^2 = ‖A‖^2` with `u = conj(u_left)`.
-/
theorem exists_dominant_singular_vectors_eq_opNorm_sq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    ∃ (u_left u : EuclideanSpace ℂ (Fin m)) (v : EuclideanSpace ℂ (Fin n)),
      ‖u_left‖ = 1 ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      Matrix.toEuclideanLin A v = (‖A‖ : ℂ) • u_left ∧
      Matrix.toEuclideanLin Aᴴ u_left = (‖A‖ : ℂ) • v ∧
      u = WithLp.toLp 2 (star u_left.ofLp) ∧
      u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = (‖A‖ : ℂ) ∧
      ‖u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)‖ ^ 2 = ‖A‖ ^ 2 := by
  let T := Matrix.toEuclideanLin A
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := by simp
  let i₀ : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) := ⟨0, by omega⟩
  have hσ : T.singularValues i₀ = ‖A‖ := by
    simpa [i₀] using singularValues_zero_toEuclideanLin_eq_opNorm hn A
  let v : EuclideanSpace ℂ (Fin n) := T.rightSingularBasis i₀
  have hv_norm : ‖v‖ = 1 := T.rightSingularBasis.orthonormal.1 i₀
  by_cases hA0 : ‖A‖ = 0
  · have hA_zero : A = 0 := norm_eq_zero.mp hA0
    let u_left : EuclideanSpace ℂ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
    have hu_left : ‖u_left‖ = 1 := by simp [u_left]
    exact ⟨u_left, _, v, hu_left, by rw [norm_toLp_star_eq, hu_left], hv_norm,
      by simp [hA_zero], by simp [hA_zero], rfl, by simp [hA_zero], by simp [hA_zero]⟩
  · have hσ0 : T.singularValues i₀ ≠ 0 := hσ.trans_ne hA0
    let u_left : EuclideanSpace ℂ (Fin m) := T.leftSingularVector i₀
    let u : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (star u_left.ofLp)
    have hu_inner : @inner ℂ _ _ u_left u_left = 1 := by
      simpa [u_left, hσ0] using T.inner_leftSingularVector i₀ i₀
    have hu_left : ‖u_left‖ = 1 := by
      have hre := inner_self_eq_norm_sq (𝕜 := ℂ) u_left
      rw [hu_inner] at hre
      nlinarith [norm_nonneg u_left, show ‖u_left‖ ^ 2 = 1 by simpa using hre.symm]
    have hTv : T v = (‖A‖ : ℂ) • u_left := by simpa [hσ] using T.apply_rightSingularBasis i₀
    have hadj_u : Matrix.toEuclideanLin Aᴴ u_left = (‖A‖ : ℂ) • v := by
      have hadj := T.adjoint_leftSingularVector i₀
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]; rwa [hσ] at hadj
    have hdot : u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = (‖A‖ : ℂ) := by
      have h1 : u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = @inner ℂ _ _ u_left (T v) := by
        rw [show (A *ᵥ v.ofLp) = (T v).ofLp from rfl, dotProduct_eq_inner_toLp_star u (T v),
          show WithLp.toLp 2 (star u.ofLp) = u_left by ext k; simp [u]]
      rw [h1, hTv, inner_smul_right, hu_inner, mul_one]
    exact ⟨u_left, u, v, hu_left, by rw [norm_toLp_star_eq, hu_left], hv_norm, hTv, hadj_u, rfl,
      hdot, by rw [hdot, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg A)]⟩

/-- For any matrix `A`, `‖A‖^2` is the greatest value of `|u A v|^2` over unit vectors `u, v`. -/
theorem isGreatest_bilinear_unit_eq_opNorm_sq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℂ) :
    IsGreatest {val : ℝ | ∃ (u : EuclideanSpace ℂ (Fin m)) (v : EuclideanSpace ℂ (Fin n)),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ val = ‖u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)‖ ^ 2} (‖A‖ ^ 2) :=
  ⟨by obtain ⟨_, u, v, _, hu, hv, _, _, _, _, hsq⟩ :=
        exists_dominant_singular_vectors_eq_opNorm_sq hm hn A; exact ⟨u, v, hu, hv, hsq.symm⟩,
    by rintro _ ⟨u, v, hu, hv, rfl⟩; exact norm_dotProduct_mulVec_sq_le_opNorm_sq A hu hv⟩

/-- Exact equivalence between maximizing the single-RIS spectral-norm objective
`‖H_{RI} (Θ - I) H_{IT}‖^2` over a constraint set `S` and jointly maximizing the auxiliary
unit-vector bilinear objective `|u H_{RI} (Θ - I) H_{IT} v|^2` over `Θ ∈ S`, `‖u‖ = 1`, `‖v‖ = 1`.
-/
theorem singleRIS_maximizer_iff_exists_unit_bilinear_maximizer {N_R N_I N_T : ℕ}
    (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    (S : Set (Matrix (Fin N_I) (Fin N_I) ℂ)) (Θ_opt : Matrix (Fin N_I) (Fin N_I) ℂ) :
    (∀ Θ ∈ S, ‖H_RI * (Θ - 1) * H_IT‖ ^ 2 ≤ ‖H_RI * (Θ_opt - 1) * H_IT‖ ^ 2) ↔
      ∃ (u_opt : EuclideanSpace ℂ (Fin N_R)) (v_opt : EuclideanSpace ℂ (Fin N_T)),
        ‖u_opt‖ = 1 ∧ ‖v_opt‖ = 1 ∧
        ∀ Θ ∈ S, ∀ (u : EuclideanSpace ℂ (Fin N_R)) (v : EuclideanSpace ℂ (Fin N_T)),
          ‖u‖ = 1 → ‖v‖ = 1 →
          ‖u.ofLp ⬝ᵥ ((H_RI * (Θ - 1) * H_IT) *ᵥ v.ofLp)‖ ^ 2 ≤
            ‖u_opt.ofLp ⬝ᵥ ((H_RI * (Θ_opt - 1) * H_IT) *ᵥ v_opt.ofLp)‖ ^ 2 := by
  refine ⟨fun hmax ↦ ?_, fun ⟨u_opt, v_opt, hu_opt, hv_opt, hmax⟩ Θ hΘ ↦ ?_⟩
  · obtain ⟨_, u_opt, v_opt, _, hu_opt, hv_opt, _, _, _, _, hsq⟩ :=
      exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT (H_RI * (Θ_opt - 1) * H_IT)
    exact ⟨u_opt, v_opt, hu_opt, hv_opt, fun Θ hΘ u v hu hv ↦ by
      rw [hsq]; exact (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu hv).trans (hmax Θ hΘ)⟩
  · obtain ⟨_, u, v, _, hu, hv, _, _, _, _, hsq⟩ :=
      exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT (H_RI * (Θ - 1) * H_IT)
    exact hsq.symm.trans_le ((hmax Θ hΘ u v hu hv).trans
      (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu_opt hv_opt))

/-- Optimal-value (`sSup`) equivalence between the D-RIS spectral-norm problem and its auxiliary
unit-vector bilinear reformulation. -/
theorem sSup_singleRIS_gain_eq_bilinear {N_R N_I N_T : ℕ} (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ) :
    (⨆ θ : Fin N_I → ℝ, ‖H_RI * (diagPhase θ - 1) * H_IT‖ ^ 2) =
      sSup {val : ℝ | ∃ (θ : Fin N_I → ℝ)
        (u : EuclideanSpace ℂ (Fin N_R)) (v : EuclideanSpace ℂ (Fin N_T)),
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        val = ‖u.ofLp ⬝ᵥ ((H_RI * (diagPhase θ - 1) * H_IT) *ᵥ v.ofLp)‖ ^ 2} := by
  let B : ℝ := (2 * ‖H_RI‖ * ‖H_IT‖) ^ 2
  have hB : ∀ θ : Fin N_I → ℝ, ‖H_RI * (diagPhase θ - 1) * H_IT‖ ^ 2 ≤ B := fun θ ↦ by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := (Matrix.l2_opNorm_mul (H_RI * (diagPhase θ - 1)) H_IT).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul H_RI (diagPhase θ - 1)) (norm_nonneg _))
    exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (l2_opNorm_unitary_sub_one_le_two (diagPhase_mem_unitaryGroup θ)) (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring))
  let S_bi : Set ℝ := {val : ℝ | ∃ (θ : Fin N_I → ℝ)
    (u : EuclideanSpace ℂ (Fin N_R)) (v : EuclideanSpace ℂ (Fin N_T)),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ val = ‖u.ofLp ⬝ᵥ ((H_RI * (diagPhase θ - 1) * H_IT) *ᵥ v.ofLp)‖ ^ 2}
  have hne : S_bi.Nonempty := by
    obtain ⟨_, u, v, _, hu, hv, _, _, _, _, _⟩ := exists_dominant_singular_vectors_eq_opNorm_sq
      hNR hNT (H_RI * (diagPhase (fun _ ↦ 0) - 1) * H_IT)
    exact ⟨_, (fun _ ↦ 0), u, v, hu, hv, rfl⟩
  have hbdd : BddAbove S_bi := ⟨B, by
    rintro _ ⟨θ, u, v, hu, hv, rfl⟩
    exact (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu hv).trans (hB θ)⟩
  refine le_antisymm (ciSup_le fun θ ↦ ?_) (csSup_le hne ?_)
  · obtain ⟨_, u, v, _, hu, hv, _, _, _, _, hsq⟩ :=
      exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT (H_RI * (diagPhase θ - 1) * H_IT)
    rw [← hsq]; exact le_csSup hbdd ⟨θ, u, v, hu, hv, rfl⟩
  · rintro _ ⟨θ, u, v, hu, hv, rfl⟩
    exact (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu hv).trans
      (le_ciSup ⟨B, by rintro _ ⟨θ', rfl⟩; exact hB θ'⟩ θ)

/-- Exact equivalence between maximizing the widely used single-RIS spectral-norm objective
`‖H'_{RI} Θ H'_{IT}‖^2` over a constraint set `S` and jointly maximizing the auxiliary
unit-vector bilinear objective `|u H'_{RI} Θ H'_{IT} v|^2` over `Θ ∈ S`, `‖u‖ = 1`, `‖v‖ = 1`.
-/
theorem singleRIS_widelyUsed_maximizer_iff_exists_unit_bilinear_maximizer {N_R N_I N_T : ℕ}
    (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ)
    (S : Set (Matrix (Fin N_I) (Fin N_I) ℂ)) (Θ_opt : Matrix (Fin N_I) (Fin N_I) ℂ) :
    (∀ Θ ∈ S, ‖H_RI * Θ * H_IT‖ ^ 2 ≤ ‖H_RI * Θ_opt * H_IT‖ ^ 2) ↔
      ∃ (u_opt : EuclideanSpace ℂ (Fin N_R)) (v_opt : EuclideanSpace ℂ (Fin N_T)),
        ‖u_opt‖ = 1 ∧ ‖v_opt‖ = 1 ∧
        ∀ Θ ∈ S, ∀ (u : EuclideanSpace ℂ (Fin N_R)) (v : EuclideanSpace ℂ (Fin N_T)),
          ‖u‖ = 1 → ‖v‖ = 1 →
          ‖u.ofLp ⬝ᵥ ((H_RI * Θ * H_IT) *ᵥ v.ofLp)‖ ^ 2 ≤
            ‖u_opt.ofLp ⬝ᵥ ((H_RI * Θ_opt * H_IT) *ᵥ v_opt.ofLp)‖ ^ 2 := by
  refine ⟨fun hmax ↦ ?_, fun ⟨u_opt, v_opt, hu_opt, hv_opt, hmax⟩ Θ hΘ ↦ ?_⟩
  · obtain ⟨_, u_opt, v_opt, _, hu_opt, hv_opt, _, _, _, _, hsq⟩ :=
      exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT (H_RI * Θ_opt * H_IT)
    exact ⟨u_opt, v_opt, hu_opt, hv_opt, fun Θ hΘ u v hu hv ↦ by
      rw [hsq]; exact (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu hv).trans (hmax Θ hΘ)⟩
  · obtain ⟨_, u, v, _, hu, hv, _, _, _, _, hsq⟩ :=
      exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT (H_RI * Θ * H_IT)
    exact hsq.symm.trans_le ((hmax Θ hΘ u v hu hv).trans
      (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu_opt hv_opt))

/-- Optimal-value (`sSup`) equivalence between the widely used single-RIS D-RIS spectral-norm
problem and its auxiliary unit-vector bilinear reformulation. -/
theorem sSup_singleRIS_widelyUsed_gain_eq_bilinear {N_R N_I N_T : ℕ}
    (hNR : 0 < N_R) (hNT : 0 < N_T)
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ) :
    (⨆ θ : Fin N_I → ℝ, ‖H_RI * diagPhase θ * H_IT‖ ^ 2) =
      sSup {val : ℝ | ∃ (θ : Fin N_I → ℝ)
        (u : EuclideanSpace ℂ (Fin N_R)) (v : EuclideanSpace ℂ (Fin N_T)),
        ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
        val = ‖u.ofLp ⬝ᵥ ((H_RI * diagPhase θ * H_IT) *ᵥ v.ofLp)‖ ^ 2} := by
  let B : ℝ := (‖H_RI‖ * ‖H_IT‖) ^ 2
  have hB : ∀ θ : Fin N_I → ℝ, ‖H_RI * diagPhase θ * H_IT‖ ^ 2 ≤ B := fun θ ↦ by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h1 := (Matrix.l2_opNorm_mul (H_RI * diagPhase θ) H_IT).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul H_RI (diagPhase θ)) (norm_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_right (by
      simpa using mul_le_mul_of_nonneg_left
        (l2_opNorm_unitary_le_one (diagPhase_mem_unitaryGroup θ)) (norm_nonneg _))
      (norm_nonneg _))
  let S_bi : Set ℝ := {val : ℝ | ∃ (θ : Fin N_I → ℝ)
    (u : EuclideanSpace ℂ (Fin N_R)) (v : EuclideanSpace ℂ (Fin N_T)),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ val = ‖u.ofLp ⬝ᵥ ((H_RI * diagPhase θ * H_IT) *ᵥ v.ofLp)‖ ^ 2}
  have hne : S_bi.Nonempty := by
    obtain ⟨_, u, v, _, hu, hv, _, _, _, _, _⟩ := exists_dominant_singular_vectors_eq_opNorm_sq
      hNR hNT (H_RI * diagPhase (fun _ ↦ 0) * H_IT)
    exact ⟨_, (fun _ ↦ 0), u, v, hu, hv, rfl⟩
  have hbdd : BddAbove S_bi := ⟨B, by
    rintro _ ⟨θ, u, v, hu, hv, rfl⟩
    exact (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu hv).trans (hB θ)⟩
  refine le_antisymm (ciSup_le fun θ ↦ ?_) (csSup_le hne ?_)
  · obtain ⟨_, u, v, _, hu, hv, _, _, _, _, hsq⟩ :=
      exists_dominant_singular_vectors_eq_opNorm_sq hNR hNT (H_RI * diagPhase θ * H_IT)
    rw [← hsq]; exact le_csSup hbdd ⟨θ, u, v, hu, hv, rfl⟩
  · rintro _ ⟨θ, u, v, hu, hv, rfl⟩
    exact (norm_dotProduct_mulVec_sq_le_opNorm_sq _ hu hv).trans
      (le_ciSup ⟨B, by rintro _ ⟨θ', rfl⟩; exact hB θ'⟩ θ)

end BilinearSingularVectors

/-! ### Closed-Form Diagonal Phase Optimality -/

section StepIPhaseOptimality

/-- Bilinear decomposition `u (H_{RI} Θ H_{IT} v) = (H_{RI}ᵀ u) ⬝ᵥ (Θ (H_{IT} v))` for the widely
used single-RIS subproblem. -/
theorem bilinear_widelyUsed_eq {N_R N_I N_T : ℕ}
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (Θ : Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ) (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    u ⬝ᵥ ((H_RI * Θ * H_IT) *ᵥ v) = (H_RIᵀ *ᵥ u) ⬝ᵥ (Θ *ᵥ (H_IT *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Bilinear decomposition `u (H_{RI} (Θ - I) H_{IT} v) = g_{RT} + g_{RI} ⬝ᵥ (Θ g_{IT})` with
`g_{RT} = -u (H_{RI} H_{IT} v)`, `g_{RI} = H_{RI}ᵀ u`, and `g_{IT} = H_{IT} v`. -/
theorem bilinear_physics_eq_prob3 {N_R N_I N_T : ℕ}
    (H_RI : Matrix (Fin N_R) (Fin N_I) ℂ) (Θ : Matrix (Fin N_I) (Fin N_I) ℂ)
    (H_IT : Matrix (Fin N_I) (Fin N_T) ℂ) (u : Fin N_R → ℂ) (v : Fin N_T → ℂ) :
    u ⬝ᵥ ((H_RI * (Θ - 1) * H_IT) *ᵥ v) =
      -(u ⬝ᵥ ((H_RI * H_IT) *ᵥ v)) + (H_RIᵀ *ᵥ u) ⬝ᵥ (Θ *ᵥ (H_IT *ᵥ v)) := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mulVec, dotProduct_sub,
    bilinear_widelyUsed_eq]; abel

private lemma dotProduct_diagPhase_mulVec {N_I : ℕ} (θ : Fin N_I → ℝ) (g_RI g_IT : Fin N_I → ℂ) :
    g_RI ⬝ᵥ (diagPhase θ *ᵥ g_IT) =
      ∑ n : Fin N_I, g_RI n * (Complex.exp (Complex.I * (θ n : ℂ)) * g_IT n) := by
  rw [diagPhase_def]; simp [dotProduct, Matrix.mulVec_diagonal]

private lemma norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_mul_exp_I_mul_arg (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) = z := by
  rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I z

/-- Closed-form optimal D-RIS phase vector `θ_n = arg(g_{RT}) - arg(g_{RI,n}) - arg(g_{IT,n})`
for the fixed-`(u, v)` physics-compliant subproblem. -/
noncomputable def multipathStepIPhase {N_I : ℕ} (g_RT : ℂ) (g_RI g_IT : Fin N_I → ℂ)
    (n : Fin N_I) : ℝ :=
  Complex.arg g_RT - Complex.arg (g_RI n) - Complex.arg (g_IT n)

lemma multipathStepIPhase_def {N_I : ℕ} (g_RT : ℂ) (g_RI g_IT : Fin N_I → ℂ) :
    multipathStepIPhase g_RT g_RI g_IT =
      fun n ↦ Complex.arg g_RT - Complex.arg (g_RI n) - Complex.arg (g_IT n) := by rfl

@[simp] lemma multipathStepIPhase_apply {N_I : ℕ} (g_RT : ℂ) (g_RI g_IT : Fin N_I → ℂ)
    (n : Fin N_I) : multipathStepIPhase g_RT g_RI g_IT n =
      Complex.arg g_RT - Complex.arg (g_RI n) - Complex.arg (g_IT n) := by rfl

/-- Global optimality of `multipathStepIPhase`: for every phase vector `θ`,
`|g_{RT} + g_{RI} Θ g_{IT}|^2 ≤ (|g_{RT}| + ∑_n |g_{RI,n}| |g_{IT,n}|)^2`, with exact equality at
`θ = multipathStepIPhase g_RT g_RI g_IT`. -/
theorem multipathStepIPhase_optimal {N_I : ℕ} (g_RT : ℂ) (g_RI g_IT : Fin N_I → ℂ) :
    (∀ θ : Fin N_I → ℝ, ‖g_RT + g_RI ⬝ᵥ (diagPhase θ *ᵥ g_IT)‖ ^ 2 ≤
      (‖g_RT‖ + ∑ n : Fin N_I, ‖g_RI n‖ * ‖g_IT n‖) ^ 2) ∧
    ‖g_RT + g_RI ⬝ᵥ (diagPhase (multipathStepIPhase g_RT g_RI g_IT) *ᵥ g_IT)‖ ^ 2 =
      (‖g_RT‖ + ∑ n : Fin N_I, ‖g_RI n‖ * ‖g_IT n‖) ^ 2 := by
  refine ⟨fun θ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2, ?_⟩
  · rw [dotProduct_diagPhase_mulVec]
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans_eq ?_) _)
    exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_mul, norm_exp_I_mul_ofReal, one_mul]
  · let e₀ : ℂ := Complex.exp (Complex.I * (Complex.arg g_RT : ℂ))
    have hterm (n : Fin N_I) :
        g_RI n * (Complex.exp (Complex.I * (multipathStepIPhase g_RT g_RI g_IT n : ℂ)) * g_IT n) =
          ((‖g_RI n‖ * ‖g_IT n‖ : ℝ) : ℂ) * e₀ := by
      conv_lhs =>
        rw [(norm_mul_exp_I_mul_arg (g_RI n)).symm, (norm_mul_exp_I_mul_arg (g_IT n)).symm]
      simp only [multipathStepIPhase_apply, Complex.ofReal_sub, Complex.ofReal_mul]
      have hexp : Complex.exp (Complex.I * (Complex.arg (g_RI n) : ℂ)) *
          Complex.exp (Complex.I * ((Complex.arg g_RT : ℂ) - (Complex.arg (g_RI n) : ℂ) -
            (Complex.arg (g_IT n) : ℂ))) *
          Complex.exp (Complex.I * (Complex.arg (g_IT n) : ℂ)) = e₀ := by
        rw [← Complex.exp_add, ← Complex.exp_add]; dsimp [e₀]; congr 1; ring
      linear_combination ((‖g_RI n‖ : ℂ) * (‖g_IT n‖ : ℂ)) * hexp
    have hsum : g_RT + g_RI ⬝ᵥ (diagPhase (multipathStepIPhase g_RT g_RI g_IT) *ᵥ g_IT) =
        ((‖g_RT‖ + ∑ n : Fin N_I, ‖g_RI n‖ * ‖g_IT n‖ : ℝ) : ℂ) * e₀ := by
      rw [dotProduct_diagPhase_mulVec]
      conv_lhs => arg 1; rw [← norm_mul_exp_I_mul_arg g_RT]
      simp_rw [hterm, ← Finset.sum_mul]; push_cast; ring
    have hnn : 0 ≤ ‖g_RT‖ + ∑ n : Fin N_I, ‖g_RI n‖ * ‖g_IT n‖ :=
      add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hsum, norm_mul, norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]

/-- Closed-form optimal D-RIS phase vector `θ_n = -arg(g_{RI,n}) - arg(g_{IT,n})` for the
fixed-`(u, v)` widely used channel subproblem. -/
noncomputable def widelyUsedStepIPhase {N_I : ℕ} (g_RI g_IT : Fin N_I → ℂ) (n : Fin N_I) : ℝ :=
  -Complex.arg (g_RI n) - Complex.arg (g_IT n)

lemma widelyUsedStepIPhase_def {N_I : ℕ} (g_RI g_IT : Fin N_I → ℂ) :
    widelyUsedStepIPhase g_RI g_IT = fun n ↦ -Complex.arg (g_RI n) - Complex.arg (g_IT n) := by rfl

@[simp] lemma widelyUsedStepIPhase_apply {N_I : ℕ} (g_RI g_IT : Fin N_I → ℂ) (n : Fin N_I) :
    widelyUsedStepIPhase g_RI g_IT n = -Complex.arg (g_RI n) - Complex.arg (g_IT n) := by rfl

/-- Global optimality of `widelyUsedStepIPhase`: for every phase vector `θ`,
`|g_{RI} Θ g_{IT}|^2 ≤ (∑_n |g_{RI,n}| |g_{IT,n}|)^2`, with exact equality at
`θ = widelyUsedStepIPhase g_RI g_IT`. -/
theorem widelyUsedStepIPhase_optimal {N_I : ℕ} (g_RI g_IT : Fin N_I → ℂ) :
    (∀ θ : Fin N_I → ℝ,
      ‖g_RI ⬝ᵥ (diagPhase θ *ᵥ g_IT)‖ ^ 2 ≤ (∑ n : Fin N_I, ‖g_RI n‖ * ‖g_IT n‖) ^ 2) ∧
    ‖g_RI ⬝ᵥ (diagPhase (widelyUsedStepIPhase g_RI g_IT) *ᵥ g_IT)‖ ^ 2 =
      (∑ n : Fin N_I, ‖g_RI n‖ * ‖g_IT n‖) ^ 2 := by
  rw [show widelyUsedStepIPhase g_RI g_IT = multipathStepIPhase 0 g_RI g_IT by ext n; simp]
  simpa using multipathStepIPhase_optimal 0 g_RI g_IT

end StepIPhaseOptimality

end Papers.arxiv_2411_06309
