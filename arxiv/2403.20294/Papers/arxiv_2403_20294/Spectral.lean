module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Poe, Enrique Mallada, Rene Vidal,
   "Invertibility of Discrete-Time Linear Systems with Sparse Inputs", arXiv:2403.20294,
   https://arxiv.org/abs/2403.20294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.StdBasis
public import Papers.arxiv_2403_20294.ClassicalInvertibility
public import Papers.arxiv_2403_20294.GeometricAndRank
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
/-! # Spectral Characterizations of Left Sparse Invertibility

Formalizes Section III.C spectral characterizations of left `s`-sparse invertibility in Lean with
standard axioms: `R_S(z)`, `U_τ(s)`, basis-restricted and basis-free criteria, and counterexamples.

## Main declarations
* `periodicSparseInputSeqs`, `LinearSystem.supportRosenbrockMatrix`,
  `not_isLeftSetInvertible_periodic_of_rank_lt`,
  `isLeftSetInvertible_periodic_iff_exists_rosenbrock_rank`,
  `isLeftSetInvertible_constantSupport_iff`
* `basisMatrix`, `LinearSystem.basisSpectralMatrix`,
  `isLeftSparseInvertible_iff_basisSpectralMatrix_rank`, `LinearSystem.prefixCtrbPadMatrix`,
  `LinearSystem.reachSpectralMatrix`, `isLeftSparseInvertible_iff_reachSpectralMatrix_rank`
* `constSupportCounterexample`, `counterexample_constantSupport_forall_z`,
  `counterexample_spectral_tau_zero`, `periodTwoSpectralCounterexample`,
  `counterexample_spectral_bound_cT`, `counterexample_cor3_bound_cT`

## Source correspondence
* Section III.C (`cdc2024_kpoe_sparse-inversion.tex`, lines 401–488, `arXiv:2403.20294v1`).

## Formalization Notes
* Constant-support specialization (lines 436–442): `∀ S ∈ Δ_{2s}, ∃ z ∈ ℂ`
  (`counterexample_constantSupport_forall_z`).
* Spectral period bounds (lines 447–487): requires `0 < τ` (`counterexample_spectral_tau_zero`) and
  bound `c(T(2s) ∩ V(2s))` (`counterexample_spectral_bound_cT`, `counterexample_cor3_bound_cT`). -/
@[expose] public section
open scoped Matrix
namespace Papers.arxiv_2403_20294

private abbrev cMat {α β : Type*} (M : Matrix α β ℝ) : Matrix α β ℂ := M.map Complex.ofReal
private theorem rank_lt_of_ker_ne_zero {K α β : Type*} [Field K] [Fintype β] (M : Matrix α β K)
    {v : β → K} (hv_ne : v ≠ 0) (hv_ker : M *ᵥ v = 0) : M.rank < Fintype.card β := by
  have _ : Nontrivial (LinearMap.ker M.mulVecLin) :=
    ⟨⟨⟨v, by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply]⟩, 0, Subtype.coe_ne_coe.mp hv_ne⟩⟩
  have hpos : 0 < Module.finrank K (LinearMap.ker M.mulVecLin) := Module.finrank_pos
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  change M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = Fintype.card β at hrn; omega
private theorem rank_eq_card_of_mulVec_eq_zero {K α β : Type*} [Field K] [Fintype β]
    (M : Matrix α β K) (h : ∀ v : β → K, M *ᵥ v = 0 → v = 0) : M.rank = Fintype.card β := by
  have hker : LinearMap.ker M.mulVecLin = ⊥ := (Submodule.eq_bot_iff _).mpr fun v hv ↦
    h v (by rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv)
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rwa [Module.finrank_fintype_fun_eq_card, Submodule.finrank_eq_zero.mpr hker, add_zero] at hrn
private theorem flattenTuple_seqSlice_of_eq_coordExtend {m τ : ℕ} {u : ℕ → Fin m → ℝ} {t₀ : ℕ}
    {S : Fin τ → Finset (Fin m)} {v : (Σ i : Fin τ, S i) → ℝ}
    (hu : ∀ i : Fin τ, u (t₀ + i) = coordExtend (S i) (fun j ↦ v ⟨i, j⟩)) :
    flattenTuple (seqSlice u t₀ τ) = tupleExtend S v := by
  ext ⟨i, j⟩; rw [flattenTuple_apply, seqSlice_apply, hu i]; by_cases hj : j ∈ S i
  · rw [coordExtend_apply_of_mem _ _ hj, tupleExtend_apply_of_mem S v hj]
  · rw [coordExtend_apply_of_notMem _ _ hj, tupleExtend_apply_of_notMem S v hj]
private theorem map_ofReal_mul {α β γ : Type*} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    cMat (A * B) = cMat A * cMat B := by ext i j; simp [cMat, Matrix.mul_apply]
private theorem map_ofReal_add {α β : Type*} (A B : Matrix α β ℝ) :
    cMat (A + B) = cMat A + cMat B := by ext i j; simp [cMat]
private theorem map_ofReal_mulVec_re {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (ξ : β → ℂ)
    (a : α) : ((cMat M *ᵥ ξ) a).re = (M *ᵥ fun b ↦ (ξ b).re) a := by
  simp [cMat, Matrix.mulVec, dotProduct, Complex.re_sum]
private theorem map_ofReal_mulVec_im {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (ξ : β → ℂ)
    (a : α) : ((cMat M *ᵥ ξ) a).im = (M *ᵥ fun b ↦ (ξ b).im) a := by
  simp [cMat, Matrix.mulVec, dotProduct, Complex.im_sum]
private theorem map_ofReal_mulVec_eq_zero_iff {α β : Type*} [Fintype β] (M : Matrix α β ℝ)
    (ξ : β → ℂ) : cMat M *ᵥ ξ = 0 ↔
      M *ᵥ (fun b ↦ (ξ b).re) = 0 ∧ M *ᵥ (fun b ↦ (ξ b).im) = 0 :=
  ⟨fun h ↦ ⟨funext fun a ↦ by rw [← map_ofReal_mulVec_re, h]; simp,
      funext fun a ↦ by rw [← map_ofReal_mulVec_im, h]; simp⟩,
    fun ⟨h1, h2⟩ ↦ funext fun a ↦ Complex.ext
      (by rw [map_ofReal_mulVec_re, h1]; rfl) (by rw [map_ofReal_mulVec_im, h2]; rfl)⟩
private def complexVecMk {α : Type*} (x y : α → ℝ) : α → ℂ :=
  fun a ↦ Complex.ofReal (x a) + Complex.ofReal (y a) * Complex.I
private theorem map_ofReal_mulVec_complexVecMk {α β : Type*} [Fintype β] (M : Matrix α β ℝ)
    (x y : β → ℝ) : cMat M *ᵥ complexVecMk x y = complexVecMk (M *ᵥ x) (M *ᵥ y) := by
  ext a; refine Complex.ext ?_ ?_ <;> [rw [map_ofReal_mulVec_re]; rw [map_ofReal_mulVec_im]]
  · rw [show (fun b ↦ (complexVecMk x y b).re) = x by ext; simp [complexVecMk]]; simp [complexVecMk]
  · rw [show (fun b ↦ (complexVecMk x y b).im) = y by ext; simp [complexVecMk]]; simp [complexVecMk]
private theorem exists_smul_re_ne_zero {α : Type*} {v : α → ℂ} (hv : v ≠ 0) :
    ∃ c : ℂ, (c = 1 ∨ c = -Complex.I) ∧ (fun a ↦ ((c • v) a).re) ≠ 0 := by
  by_cases hre : (fun a ↦ (v a).re) ≠ 0
  · exact ⟨1, Or.inl rfl, by simpa using hre⟩
  · push Not at hre
    have him : (fun a ↦ (v a).im) ≠ 0 := fun him0 ↦
      hv (funext fun a ↦ Complex.ext (congrFun hre a) (congrFun him0 a))
    exact ⟨-Complex.I, Or.inr rfl, by convert him using 1; ext a; simp⟩

/-! ### `τ`-periodic `s`-sparse input sequences `U_τ(s)` -/
/-- The class `U_τ(s)` of `s`-sparse input sequences subordinate to a `τ`-periodic `S ∈ Δ_s^τ`. -/
noncomputable def periodicSparseInputSeqs (m s τ : ℕ) : Set (ℕ → Fin m → ℝ) :=
  {u | u ∈ sparseInputSeqs m s ∧ ∃ S : Fin τ → Finset (Fin m),
    (∀ i, S i ∈ sparseSupports m s) ∧ ∀ k : ℕ, ∃ h : k % τ < τ, u k ∈ coordSubspace (S ⟨k % τ, h⟩)}
/-- Unfolding equation for `periodicSparseInputSeqs`. -/
theorem periodicSparseInputSeqs_def (m s τ : ℕ) :
    periodicSparseInputSeqs m s τ = {u | u ∈ sparseInputSeqs m s ∧ ∃ S : Fin τ → Finset (Fin m),
      (∀ i, S i ∈ sparseSupports m s) ∧
        ∀ k : ℕ, ∃ h : k % τ < τ, u k ∈ coordSubspace (S ⟨k % τ, h⟩)} := rfl
/-- Every `τ`-periodic `s`-sparse input sequence is pointwise `s`-sparse. -/
theorem periodicSparseInputSeqs_subset_sparseInputSeqs (m s τ : ℕ) :
    periodicSparseInputSeqs m s τ ⊆ sparseInputSeqs m s := fun _ hu ↦ hu.1
/-- Membership characterization for `periodicSparseInputSeqs m s τ` when `0 < τ`. -/
theorem mem_periodicSparseInputSeqs_iff_of_pos {m s τ : ℕ} (hτ : 0 < τ) {u : ℕ → Fin m → ℝ} :
    u ∈ periodicSparseInputSeqs m s τ ↔ ∃ S : Fin τ → Finset (Fin m),
      (∀ i, S i ∈ sparseSupports m s) ∧
        ∀ k : ℕ, u k ∈ coordSubspace (S ⟨k % τ, Nat.mod_lt k hτ⟩) := by
  rw [periodicSparseInputSeqs_def, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, S, hS, hk⟩ ↦ ⟨S, hS, fun k ↦ (hk k).2⟩, fun ⟨S, hS, hk⟩ ↦
    ⟨fun k ↦ mem_sparseVectors_iff.mpr ⟨S ⟨k % τ, Nat.mod_lt k hτ⟩, hS _, hk k⟩,
      S, hS, fun k ↦ ⟨Nat.mod_lt k hτ, hk k⟩⟩⟩
/-- When `0 < τ`, the zero sequence belongs to `periodicSparseInputSeqs m s τ`. -/
theorem zero_mem_periodicSparseInputSeqs_of_pos {m s τ : ℕ} (hτ : 0 < τ) :
    (0 : ℕ → Fin m → ℝ) ∈ periodicSparseInputSeqs m s τ :=
  (mem_periodicSparseInputSeqs_iff_of_pos hτ).mpr
    ⟨fun _ ↦ ∅, fun _ ↦ empty_mem_sparseSupports m s, fun _ ↦ Submodule.zero_mem _⟩
private theorem periodic_diff_decomp_of_pos {m s τ : ℕ} (hτ : 0 < τ)
    {S : Fin τ → Finset (Fin m)} (hS : ∀ i, S i ∈ sparseSupports m (2 * s))
    {w : ℕ → Fin m → ℝ} (hw : ∀ k : ℕ, w k ∈ coordSubspace (S ⟨k % τ, Nat.mod_lt k hτ⟩)) :
    ∃ u ∈ periodicSparseInputSeqs m s τ, ∃ u' ∈ periodicSparseInputSeqs m s τ, w = u - u' := by
  choose T hT hrest using fun i : Fin τ ↦ exists_union_eq_of_mem_sparseSupports_two_mul (hS i)
  choose T' hT' hTT' using hrest
  choose u hu hrest_w using fun k : ℕ ↦
    exists_sub_of_mem_coordSubspace_union (hTT' ⟨k % τ, Nat.mod_lt k hτ⟩ ▸ hw k)
  choose u' hu' hw_eq using hrest_w
  exact ⟨u, (mem_periodicSparseInputSeqs_iff_of_pos hτ).mpr ⟨T, hT, hu⟩,
    u', (mem_periodicSparseInputSeqs_iff_of_pos hτ).mpr ⟨T', hT', hu'⟩, funext hw_eq⟩

namespace LinearSystem
variable {n m p : ℕ}
/-- Support-generalized Rosenbrock pencil `R_S(z) = [[A^τ - z I, C_S], [O_τ, Γ_S]]`. -/
noncomputable def supportRosenbrockMatrix (sys : LinearSystem n m p) {τ : ℕ}
    (S : Fin τ → Finset (Fin m)) (z : ℂ) :
    Matrix (Fin n ⊕ (Fin τ × Fin p)) (Fin n ⊕ (Σ i : Fin τ, S i)) ℂ :=
  Matrix.fromBlocks ((sys.A ^ τ).map Complex.ofReal - z • 1)
    ((sys.ctrbSubmatrix S).map Complex.ofReal) ((sys.obsMatrix τ).map Complex.ofReal)
    ((sys.respSubmatrix S).map Complex.ofReal)
/-- Unfolding equation for `supportRosenbrockMatrix`. -/
theorem supportRosenbrockMatrix_def (sys : LinearSystem n m p) {τ : ℕ}
    (S : Fin τ → Finset (Fin m)) (z : ℂ) :
    sys.supportRosenbrockMatrix S z =
      Matrix.fromBlocks ((sys.A ^ τ).map Complex.ofReal - z • 1)
        ((sys.ctrbSubmatrix S).map Complex.ofReal) ((sys.obsMatrix τ).map Complex.ofReal)
        ((sys.respSubmatrix S).map Complex.ofReal) := rfl
/-- Block-vector action of `supportRosenbrockMatrix S z` on `Sum.elim x w`. -/
@[simp] theorem supportRosenbrockMatrix_mulVec (sys : LinearSystem n m p) {τ : ℕ}
    (S : Fin τ → Finset (Fin m)) (z : ℂ) (x : Fin n → ℂ) (w : (Σ i : Fin τ, S i) → ℂ) :
    sys.supportRosenbrockMatrix S z *ᵥ Sum.elim x w =
      Sum.elim (((sys.A ^ τ).map Complex.ofReal - z • 1) *ᵥ x +
          (sys.ctrbSubmatrix S).map Complex.ofReal *ᵥ w)
        ((sys.obsMatrix τ).map Complex.ofReal *ᵥ x +
          (sys.respSubmatrix S).map Complex.ofReal *ᵥ w) := by
  simp [supportRosenbrockMatrix_def, Matrix.fromBlocks_mulVec]
/-- Left `U_τ(s)`-invertibility (`0 < τ`) via `γ₀(w) = 0 → w = 0` on `Δ_{2s}^τ`. -/
theorem isLeftSetInvertible_periodic_iff_zeroResponse_eq_zero (sys : LinearSystem n m p)
    (s : ℕ) {τ : ℕ} (hτ : 0 < τ) :
    sys.IsLeftSetInvertible (periodicSparseInputSeqs m s τ) ↔
      ∀ S : Fin τ → Finset (Fin m), (∀ i, S i ∈ sparseSupports m (2 * s)) →
        ∀ w : ℕ → Fin m → ℝ, (∀ k : ℕ, w k ∈ coordSubspace (S ⟨k % τ, Nat.mod_lt k hτ⟩)) →
          sys.zeroResponse w = 0 → w = 0 := by
  rw [sys.isLeftSetInvertible_iff]; constructor
  · intro hinv S hS w hw hzw
    obtain ⟨u, hu, u', hu', rfl⟩ := periodic_diff_decomp_of_pos hτ hS hw
    rw [hinv u hu u' hu' (by rwa [sys.zeroResponse_sub, sub_eq_zero] at hzw), sub_self]
  · intro h u hu u' hu' heq
    obtain ⟨S, hS, huS⟩ := (mem_periodicSparseInputSeqs_iff_of_pos hτ).mp hu
    obtain ⟨S', hS', huS'⟩ := (mem_periodicSparseInputSeqs_iff_of_pos hτ).mp hu'
    let U : Fin τ → Finset (Fin m) := supportUnion S S'
    have hU : ∀ i, U i ∈ sparseSupports m (2 * s) := fun i ↦ by
      simpa [U, Nat.two_mul] using union_mem_sparseSupports (hS i) (hS' i)
    have hwU : ∀ k : ℕ, (u - u') k ∈ coordSubspace (U ⟨k % τ, Nat.mod_lt k hτ⟩) := fun k ↦
      Submodule.sub_mem _ (coordSubspace_mono Finset.subset_union_left (huS k))
        (coordSubspace_mono Finset.subset_union_right (huS' k))
    exact sub_eq_zero.mp (h U hU (u - u') hwU (by rw [sys.zeroResponse_sub, heq, sub_self]))
/-- Rank deficiency of `[C_S; Γ_S]` (`S ∈ Δ_{2s}^τ`, `0 < τ`) obstructs `U_τ(s)`-invertibility. -/
theorem not_isLeftSetInvertible_periodic_of_rank_lt (sys : LinearSystem n m p) {s τ : ℕ}
    (hτ : 0 < τ) {S : Fin τ → Finset (Fin m)} (hS : ∀ i, S i ∈ sparseSupports m (2 * s))
    (hrank : (Matrix.fromRows (sys.ctrbSubmatrix S) (sys.respSubmatrix S)).rank <
      ∑ i : Fin τ, (S i).card) :
    ¬ sys.IsLeftSetInvertible (periodicSparseInputSeqs m s τ) := by
  have ⟨v, hv_ker, hv_ne⟩ : ∃ v,
      Matrix.fromRows (sys.ctrbSubmatrix S) (sys.respSubmatrix S) *ᵥ v = 0 ∧ v ≠ 0 := by
    by_contra! hall
    exact hrank.ne (by rw [rank_eq_card_of_mulVec_eq_zero _ hall, Fintype.card_sigma]; simp)
  rw [Matrix.fromRows_mulVec] at hv_ker
  have hctrb : sys.ctrbSubmatrix S *ᵥ v = 0 := funext fun i ↦ congrFun hv_ker (Sum.inl i)
  have hresp : sys.respSubmatrix S *ᵥ v = 0 := funext fun q ↦ congrFun hv_ker (Sum.inr q)
  let w : ℕ → Fin m → ℝ := fun k ↦
    if hk : k < τ then coordExtend (S ⟨k, hk⟩) (fun j ↦ v ⟨⟨k, hk⟩, j⟩) else 0
  have hw_slice : flattenTuple (seqSlice w 0 τ) = tupleExtend S v :=
    flattenTuple_seqSlice_of_eq_coordExtend fun i ↦ by
      have hi_lt : 0 + (i : ℕ) < τ := by omega
      simp only [w, hi_lt, ↓reduceDIte]; let i' : Fin τ := ⟨0 + (i : ℕ), hi_lt⟩
      have hi' : i' = i := Fin.ext (Nat.zero_add _)
      change coordExtend (S i') (fun l ↦ v ⟨i', l⟩) = _; rw [hi']
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne (tupleExtend_injective S
    (by rw [← hw_slice, hw0, seqSlice_zero, flattenTuple_zero, tupleExtend_zero]))
  have hw_coord : ∀ k : ℕ, w k ∈ coordSubspace (S ⟨k % τ, Nat.mod_lt k hτ⟩) := fun k ↦ by
    by_cases hk : k < τ
    · rw [show (⟨k % τ, Nat.mod_lt k hτ⟩ : Fin τ) = ⟨k, hk⟩ from Fin.ext (Nat.mod_eq_of_lt hk)]
      simp only [w, hk, ↓reduceDIte]; exact coordExtend_mem_coordSubspace _ _
    · simp only [w, hk, ↓reduceDIte]; exact Submodule.zero_mem _
  have hw_shift : seqShift^[τ] w = 0 := by ext k j; simp [w, show ¬ k + τ < τ by omega]
  have hzw : sys.zeroResponse w = 0 := by
    ext k j; by_cases hk : k < τ
    · have hwin := sys.flattenTuple_seqSlice_infResponse 0 w 0 τ
      rw [stateTraj_zero, Matrix.mulVec_zero, zero_add, hw_slice,
        ← sys.respSubmatrix_mulVec_eq S v, hresp] at hwin
      simpa [← sys.zeroResponse_def] using congrFun hwin (⟨k, hk⟩, j)
    · have htail := congrFun (sys.iterate_seqShift_infResponse 0 w τ) (k - τ)
      rw [Matrix.mulVec_zero, zero_add, hw_slice, ← sys.ctrbSubmatrix_mulVec_eq S v, hctrb,
        hw_shift, sys.infResponse_zero_zero, iterate_seqShift_apply,
        Nat.sub_add_cancel (Nat.le_of_not_lt hk), ← sys.zeroResponse_def] at htail
      exact congrFun htail j
  exact fun hinv ↦ hw_ne ((sys.isLeftSetInvertible_periodic_iff_zeroResponse_eq_zero s hτ).mp
    hinv S hS w hw_coord hzw)
/-- Rank deficiency of `[C_S; Γ_S]` (`S ∈ Δ_{2s}^τ`, `0 < τ`) obstructs `s`-sparse invertibility. -/
theorem not_isLeftSparseInvertible_of_rank_lt (sys : LinearSystem n m p) {s τ : ℕ}
    (hτ : 0 < τ) {S : Fin τ → Finset (Fin m)} (hS : ∀ i, S i ∈ sparseSupports m (2 * s))
    (hrank : (Matrix.fromRows (sys.ctrbSubmatrix S) (sys.respSubmatrix S)).rank <
      ∑ i : Fin τ, (S i).card) : ¬ sys.IsLeftSparseInvertible s :=
  fun hinv ↦ sys.not_isLeftSetInvertible_periodic_of_rank_lt hτ hS hrank
    (sys.isLeftSetInvertible_anti (periodicSparseInputSeqs_subset_sparseInputSeqs m s τ) hinv)

/-! ### `τ`-lifted system and Rosenbrock characterization of `U_τ(s)`-invertibility -/
private noncomputable def periodicLiftedSystem (sys : LinearSystem n m p) {τ : ℕ}
    (S : Fin τ → Finset (Fin m)) : LinearSystem n (Fintype.card (Σ i : Fin τ, S i)) (τ * p) where
  A := sys.A ^ τ
  B := (sys.ctrbSubmatrix S).submatrix id (Fintype.equivFin (Σ i : Fin τ, S i)).symm
  C := (sys.obsMatrix τ).submatrix finProdFinEquiv.symm id
  D := (sys.respSubmatrix S).submatrix finProdFinEquiv.symm
    (Fintype.equivFin (Σ i : Fin τ, S i)).symm
private theorem periodicLiftedSystem_rosenbrock_rank (sys : LinearSystem n m p) {τ : ℕ}
    (S : Fin τ → Finset (Fin m)) (z : ℂ) :
    ((sys.periodicLiftedSystem S).rosenbrockMatrix z).rank =
      (sys.supportRosenbrockMatrix S z).rank := by
  let e_row := Equiv.sumCongr (Equiv.refl (Fin n)) (@finProdFinEquiv τ p).symm
  let e_col := Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFin (Σ i : Fin τ, S i)).symm
  have hsub : (sys.periodicLiftedSystem S).rosenbrockMatrix z =
      (sys.supportRosenbrockMatrix S z).submatrix e_row e_col := by
    ext (i | q) (j | r) <;> simp [periodicLiftedSystem, supportRosenbrockMatrix_def, e_row, e_col]
  rw [hsub, Matrix.rank_submatrix]
private noncomputable def unrollPeriodicInput {m τ : ℕ} (hτ : 0 < τ) (S : Fin τ → Finset (Fin m))
    (v : ℕ → Fin (Fintype.card (Σ i : Fin τ, S i)) → ℝ) : ℕ → Fin m → ℝ := fun k ↦
  let i : Fin τ := ⟨k % τ, Nat.mod_lt k hτ⟩
  coordExtend (S i) (fun j ↦ v (k / τ) (Fintype.equivFin (Σ r : Fin τ, S r) ⟨i, j⟩))
private theorem unrollPeriodicInput_mem_coordSubspace {m τ : ℕ} (hτ : 0 < τ)
    (S : Fin τ → Finset (Fin m)) (v : ℕ → Fin (Fintype.card (Σ i : Fin τ, S i)) → ℝ) (k : ℕ) :
    unrollPeriodicInput hτ S v k ∈ coordSubspace (S ⟨k % τ, Nat.mod_lt k hτ⟩) := by
  dsimp only [unrollPeriodicInput]; exact coordExtend_mem_coordSubspace _ _
private theorem mod_fin_add_mul {τ : ℕ} (hτ : 0 < τ) (b : ℕ) (i : Fin τ) :
    (⟨(b * τ + (i : ℕ)) % τ, Nat.mod_lt _ hτ⟩ : Fin τ) = i := by
  apply Fin.ext; change (b * τ + (i : ℕ)) % τ = (i : ℕ)
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
private theorem div_add_mul_fin {τ : ℕ} (hτ : 0 < τ) (b : ℕ) (i : Fin τ) :
    (b * τ + (i : ℕ)) / τ = b := by
  rw [Nat.mul_comm, Nat.mul_add_div hτ, Nat.div_eq_of_lt i.isLt, add_zero]
private theorem flattenTuple_seqSlice_unrollPeriodicInput {m τ : ℕ} (hτ : 0 < τ)
    (S : Fin τ → Finset (Fin m)) (v : ℕ → Fin (Fintype.card (Σ i : Fin τ, S i)) → ℝ) (b : ℕ) :
    flattenTuple (seqSlice (unrollPeriodicInput hτ S v) (b * τ) τ) =
      tupleExtend S (v b ∘ Fintype.equivFin (Σ r : Fin τ, S r)) :=
  flattenTuple_seqSlice_of_eq_coordExtend fun i ↦ by
    dsimp only [unrollPeriodicInput]; let i' : Fin τ := ⟨(b * τ + (i : ℕ)) % τ, Nat.mod_lt _ hτ⟩
    have hi' : i' = i := mod_fin_add_mul hτ b i
    have hdiv : (b * τ + (i : ℕ)) / τ = b := div_add_mul_fin hτ b i
    change coordExtend (S i')
      (fun l ↦ v ((b * τ + (i : ℕ)) / τ) (Fintype.equivFin (Σ r : Fin τ, S r) ⟨i', l⟩)) = _
    rw [hdiv, hi']; rfl
private theorem periodicLiftedSystem_stateTraj (sys : LinearSystem n m p) {τ : ℕ} (hτ : 0 < τ)
    (S : Fin τ → Finset (Fin m)) (v : ℕ → Fin (Fintype.card (Σ i : Fin τ, S i)) → ℝ) (b : ℕ) :
    sys.stateTraj 0 (unrollPeriodicInput hτ S v) (b * τ) =
      (sys.periodicLiftedSystem S).stateTraj 0 v b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul, sys.stateTraj_add 0 _ (b * τ) τ, sys.stateTraj_eq_pow_add_ctrbMatrix, ih,
      iterate_seqShift_seqSlice, Nat.zero_add, flattenTuple_seqSlice_unrollPeriodicInput hτ S v b,
      ← sys.ctrbSubmatrix_mulVec_eq S]
    simp [periodicLiftedSystem, Matrix.submatrix_mulVec_equiv]
private theorem periodicLiftedSystem_zeroResponse_iff (sys : LinearSystem n m p) {τ : ℕ}
    (hτ : 0 < τ) (S : Fin τ → Finset (Fin m))
    (v : ℕ → Fin (Fintype.card (Σ i : Fin τ, S i)) → ℝ) :
    sys.zeroResponse (unrollPeriodicInput hτ S v) = 0 ↔
      (sys.periodicLiftedSystem S).zeroResponse v = 0 := by
  have hblock : ∀ b : ℕ,
      flattenTuple (seqSlice (sys.zeroResponse (unrollPeriodicInput hτ S v)) (b * τ) τ) =
        (sys.periodicLiftedSystem S).zeroResponse v b ∘ finProdFinEquiv := fun b ↦ by
    rw [sys.zeroResponse_def, sys.flattenTuple_seqSlice_infResponse 0 _ (b * τ) τ,
      sys.periodicLiftedSystem_stateTraj hτ S v b,
      flattenTuple_seqSlice_unrollPeriodicInput hτ S v b, ← sys.respSubmatrix_mulVec_eq S]
    ext q
    have hC : ((sys.periodicLiftedSystem S).C *ᵥ
        (sys.periodicLiftedSystem S).stateTraj 0 v b) (finProdFinEquiv q) =
        (sys.obsMatrix τ *ᵥ (sys.periodicLiftedSystem S).stateTraj 0 v b) q := by
      simp [periodicLiftedSystem, Matrix.mulVec, dotProduct]
    have hD : ((sys.periodicLiftedSystem S).D *ᵥ v b) (finProdFinEquiv q) =
        (sys.respSubmatrix S *ᵥ (v b ∘ Fintype.equivFin (Σ r : Fin τ, S r))) q := by
      simp [periodicLiftedSystem, Matrix.submatrix_mulVec_equiv]
    simp only [Pi.add_apply, Function.comp_apply, zeroResponse_apply, hC, hD]
  constructor
  · intro hzw; ext b r; obtain ⟨q, rfl⟩ := finProdFinEquiv.surjective r
    simpa [hzw] using (congrFun (hblock b) q).symm
  · intro hzv; ext k j; let b := k / τ; let i : Fin τ := ⟨k % τ, Nat.mod_lt k hτ⟩
    have hk_eq : b * τ + (i : ℕ) = k := by dsimp [b, i]; rw [Nat.mul_comm, Nat.div_add_mod]
    have hb := congrFun (hblock b) (i, j)
    rw [hzv, Function.comp_apply, Pi.zero_apply, Pi.zero_apply] at hb
    rwa [flattenTuple_apply, seqSlice_apply, hk_eq] at hb
/-- Spectral Rosenbrock pencil characterization of left `U_τ(s)`-invertibility (`0 < τ`). -/
theorem isLeftSetInvertible_periodic_iff_exists_rosenbrock_rank (sys : LinearSystem n m p)
    (s : ℕ) {τ : ℕ} (hτ : 0 < τ) :
    sys.IsLeftSetInvertible (periodicSparseInputSeqs m s τ) ↔
      ∀ S : Fin τ → Finset (Fin m), (∀ i, S i ∈ sparseSupports m (2 * s)) →
        ∃ z : ℂ, (sys.supportRosenbrockMatrix S z).rank = n + ∑ i : Fin τ, (S i).card := by
  rw [sys.isLeftSetInvertible_periodic_iff_zeroResponse_eq_zero s hτ]
  have hfor_S : ∀ S : Fin τ → Finset (Fin m),
      (∀ w : ℕ → Fin m → ℝ, (∀ k : ℕ, w k ∈ coordSubspace (S ⟨k % τ, Nat.mod_lt k hτ⟩)) →
        sys.zeroResponse w = 0 → w = 0) ↔
      (sys.periodicLiftedSystem S).IsLeftInvertible := fun S ↦ by
    rw [(sys.periodicLiftedSystem S).isLeftInvertible_iff_eq_zero]; constructor
    · intro hw v hv
      have hw0 := hw (unrollPeriodicInput hτ S v) (unrollPeriodicInput_mem_coordSubspace hτ S v)
        ((sys.periodicLiftedSystem_zeroResponse_iff hτ S v).mpr hv)
      ext b r; let q := (Fintype.equivFin (Σ i : Fin τ, S i)).symm r
      have hk := congrFun (congrFun hw0 (b * τ + (q.1 : ℕ))) q.2.1
      simp only [unrollPeriodicInput, Pi.zero_apply] at hk
      let i' : Fin τ := ⟨(b * τ + (q.1 : ℕ)) % τ, Nat.mod_lt _ hτ⟩
      have hi' : i' = q.1 := mod_fin_add_mul hτ b q.1
      have hdiv : (b * τ + (q.1 : ℕ)) / τ = b := div_add_mul_fin hτ b q.1
      change coordExtend (S i') (fun l ↦ v ((b * τ + (q.1 : ℕ)) / τ)
        (Fintype.equivFin (Σ i : Fin τ, S i) ⟨i', l⟩)) q.2.1 = 0 at hk
      rwa [hdiv, hi', coordExtend_apply_of_mem _ _ q.2.2,
        (Fintype.equivFin (Σ i : Fin τ, S i)).apply_symm_apply] at hk
    · intro hv w hw hzw
      let v : ℕ → Fin (Fintype.card (Σ i : Fin τ, S i)) → ℝ := fun b r ↦
        let q := (Fintype.equivFin (Σ i : Fin τ, S i)).symm r; w (b * τ + (q.1 : ℕ)) q.2.1
      have hunroll : unrollPeriodicInput hτ S v = w := by
        ext k j; let i : Fin τ := ⟨k % τ, Nat.mod_lt k hτ⟩
        have hk_eq : (k / τ) * τ + (i : ℕ) = k := by dsimp [i]; rw [Nat.mul_comm, Nat.div_add_mod]
        simp only [unrollPeriodicInput]; by_cases hj : j ∈ S i
        · rw [coordExtend_apply_of_mem (S i) _ hj]; dsimp only [v]
          rw [(Fintype.equivFin (Σ r : Fin τ, S r)).symm_apply_apply]
          exact congrFun (congrArg w hk_eq) j
        · rw [coordExtend_apply_of_notMem (S i) _ hj]
          exact (mem_coordSubspace_iff.mp (hw k) j hj).symm
      rw [← hunroll] at hzw ⊢
      have hv0 := hv v ((sys.periodicLiftedSystem_zeroResponse_iff hτ S v).mp hzw)
      ext k j; simp only [unrollPeriodicInput, hv0, Pi.zero_apply]
      exact congrFun (coordExtend_zero _) j
  constructor
  · intro h S hS
    obtain ⟨z, hz⟩ := ((sys.periodicLiftedSystem S).isLeftInvertible_iff_exists_rosenbrock_rank).mp
      ((hfor_S S).mp (h S hS))
    rw [sys.periodicLiftedSystem_rosenbrock_rank S z, Fintype.card_sigma] at hz
    exact ⟨z, by simpa using hz⟩
  · intro h S hS; obtain ⟨z, hz⟩ := h S hS
    refine (hfor_S S).mpr
      (((sys.periodicLiftedSystem S).isLeftInvertible_iff_exists_rosenbrock_rank).mpr ⟨z, ?_⟩)
    rw [sys.periodicLiftedSystem_rosenbrock_rank S z, Fintype.card_sigma]; simpa using hz
/-- Constant-support (`τ = 1`) Rosenbrock characterization of left `U_1(s)`-invertibility. -/
theorem isLeftSetInvertible_constantSupport_iff (sys : LinearSystem n m p) (s : ℕ) :
    sys.IsLeftSetInvertible (periodicSparseInputSeqs m s 1) ↔
      ∀ S ∈ sparseSupports m (2 * s), ∃ z : ℂ,
        (Matrix.fromBlocks (sys.A.map Complex.ofReal - z • 1)
          ((colSubmatrix sys.B S).map Complex.ofReal) (sys.C.map Complex.ofReal)
          ((colSubmatrix sys.D S).map Complex.ofReal)).rank = n + S.card := by
  rw [sys.isLeftSetInvertible_periodic_iff_exists_rosenbrock_rank s Nat.one_pos]
  have hmat_rank : ∀ (S₀ : Finset (Fin m)) (z : ℂ),
      (sys.supportRosenbrockMatrix (fun _ : Fin 1 ↦ S₀) z).rank =
        (Matrix.fromBlocks (cMat sys.A - z • 1) (cMat (colSubmatrix sys.B S₀)) (cMat sys.C)
          (cMat (colSubmatrix sys.D S₀))).rank := fun S₀ z ↦ by
    let e_row := Equiv.sumCongr (Equiv.refl (Fin n)) (oneProdEquiv p)
    let e_col : Fin n ⊕ S₀ ≃ Fin n ⊕ (Σ _ : Fin 1, S₀) := Equiv.sumCongr (Equiv.refl (Fin n))
      { toFun := fun j ↦ ⟨0, j⟩, invFun := fun q ↦ q.2, left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨i, _⟩ ↦ Sigma.ext (Subsingleton.elim 0 i) HEq.rfl }
    have hsub : (sys.supportRosenbrockMatrix (fun _ : Fin 1 ↦ S₀) z).submatrix e_row e_col =
        Matrix.fromBlocks (cMat sys.A - z • 1) (cMat (colSubmatrix sys.B S₀)) (cMat sys.C)
          (cMat (colSubmatrix sys.D S₀)) := by
      ext (i | q) (j | r) <;> simp [supportRosenbrockMatrix_def, e_row, e_col]
    rw [← hsub, Matrix.rank_submatrix]
  have hfn1 : ∀ S : Fin 1 → Finset (Fin m), S = fun _ ↦ S 0 :=
    fun S ↦ funext fun i ↦ congrArg S (Subsingleton.elim i 0)
  exact ⟨fun h S₀ hS₀ ↦ let ⟨z, hz⟩ := h (fun _ ↦ S₀) (fun _ ↦ hS₀)
      ⟨z, by rwa [hmat_rank S₀ z, Fin.sum_univ_one] at hz⟩,
    fun h S hS ↦ let ⟨z, hz⟩ := h (S 0) (hS 0)
      ⟨z, by rw [hfn1 S, hmat_rank (S 0) z, Fin.sum_univ_one]; exact hz⟩⟩
end LinearSystem

/-- Explicit `1 × 1` system `Σ = (0, 1, 1, 1)` losing Rosenbrock rank at `z = -1`. -/
def constSupportCounterexample : LinearSystem 1 1 1 where A := 0; B := 1; C := 1; D := 1
/-- `constSupportCounterexample` is left invertible, yet loses Rosenbrock rank at `z = -1`. -/
theorem counterexample_constantSupport_forall_z :
    constSupportCounterexample.IsLeftInvertible ∧
    constSupportCounterexample.IsLeftSetInvertible (periodicSparseInputSeqs 1 1 1) ∧
    ¬ (∀ S ∈ sparseSupports 1 (2 * 1), ∀ z : ℂ,
      (Matrix.fromBlocks (constSupportCounterexample.A.map Complex.ofReal - z • 1)
        ((colSubmatrix constSupportCounterexample.B S).map Complex.ofReal)
        (constSupportCounterexample.C.map Complex.ofReal)
        ((colSubmatrix constSupportCounterexample.D S).map Complex.ofReal)).rank = 1 + S.card) := by
  have hinv : constSupportCounterexample.IsLeftInvertible := by
    rw [constSupportCounterexample.isLeftInvertible_iff_eq_zero]; intro u hu
    have hall : ∀ k : ℕ, constSupportCounterexample.stateTraj 0 u k = 0 ∧ u k = 0 := fun k ↦ by
      induction k with
      | zero => exact ⟨rfl, funext fun j ↦
          by simpa [constSupportCounterexample] using congrFun (congrFun hu 0) j⟩
      | succ k ih =>
        have hxk1 : constSupportCounterexample.stateTraj 0 u (k + 1) = 0 := by
          rw [LinearSystem.stateTraj_succ, ih.1, ih.2]; simp
        refine ⟨hxk1, funext fun j ↦ ?_⟩; have hj := congrFun (congrFun hu (k + 1)) j
        rw [LinearSystem.zeroResponse_apply, hxk1] at hj
        simpa [constSupportCounterexample] using hj
    ext k j; exact congrFun (hall k).2 j
  refine ⟨hinv, fun u _ u' _ hresp ↦ hinv u u' hresp, fun hall ↦ ?_⟩
  let S : Finset (Fin 1) := Finset.univ; have hrank := hall S (by simp [S]) (-1 : ℂ)
  set R := Matrix.fromBlocks (constSupportCounterexample.A.map Complex.ofReal - (-1 : ℂ) • 1)
    ((colSubmatrix constSupportCounterexample.B S).map Complex.ofReal)
    (constSupportCounterexample.C.map Complex.ofReal)
    ((colSubmatrix constSupportCounterexample.D S).map Complex.ofReal)
  let v : Fin 1 ⊕ S → ℂ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
  have hv_ne : v ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 (Sum.inl 0); norm_num [v] at h1
  have hlt := rank_lt_of_ker_ne_zero R hv_ne (by
    ext (i | i) <;> fin_cases i <;>
      simp [R, v, constSupportCounterexample, Matrix.mulVec, dotProduct, S])
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hlt; exact hlt.ne hrank

/-! ### Subspace basis matrices, controlled-invariant cycles, and spectral characterization -/
/-- Matrix `Ψ ∈ ℝ^{n × ι}` whose `j`-th column is `(Ψ j : Fin n → ℝ)`. -/
noncomputable def basisMatrix {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*}
    (Ψ : Module.Basis ι ℝ V) : Matrix (Fin n) ι ℝ := Matrix.of fun r j ↦ (Ψ j : Fin n → ℝ) r
/-- Unfolding equation for `basisMatrix`. -/
theorem basisMatrix_def {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*}
    (Ψ : Module.Basis ι ℝ V) : basisMatrix Ψ = Matrix.of fun r j ↦ (Ψ j : Fin n → ℝ) r := rfl
/-- Entrywise evaluation of `basisMatrix`. -/
@[simp, grind =] theorem basisMatrix_apply {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*}
    (Ψ : Module.Basis ι ℝ V) (r : Fin n) (j : ι) : basisMatrix Ψ r j = (Ψ j : Fin n → ℝ) r := rfl
/-- Multiplying `basisMatrix Ψ` by `c : ι → ℝ` evaluates `Ψ.equivFun.symm c` in `ℝ^n`. -/
theorem basisMatrix_mulVec_eq {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*} [Fintype ι]
    (Ψ : Module.Basis ι ℝ V) (c : ι → ℝ) :
    basisMatrix Ψ *ᵥ c = ((Ψ.equivFun.symm c : V) : Fin n → ℝ) := by
  ext r; rw [Ψ.equivFun_symm_apply]
  have hcoe : ((∑ j : ι, c j • Ψ j : V) : Fin n → ℝ) = ∑ j : ι, c j • (Ψ j : Fin n → ℝ) :=
    map_sum V.subtype _ _
  rw [hcoe, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, basisMatrix_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
/-- For every `c : ι → ℝ`, `basisMatrix Ψ *ᵥ c` belongs to `V`. -/
theorem basisMatrix_mulVec_mem {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*} [Fintype ι]
    (Ψ : Module.Basis ι ℝ V) (c : ι → ℝ) : basisMatrix Ψ *ᵥ c ∈ V := by
  rw [basisMatrix_mulVec_eq]; exact (Ψ.equivFun.symm c).2
/-- Every `x ∈ V` has coordinates `c : ι → ℝ` with `basisMatrix Ψ *ᵥ c = x`. -/
theorem exists_basisMatrix_mulVec_of_mem {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*}
    [Fintype ι] (Ψ : Module.Basis ι ℝ V) {x : Fin n → ℝ} (hx : x ∈ V) :
    ∃ c : ι → ℝ, basisMatrix Ψ *ᵥ c = x :=
  ⟨Ψ.equivFun ⟨x, hx⟩, by rw [basisMatrix_mulVec_eq, LinearEquiv.symm_apply_apply]⟩
/-- `(basisMatrix Ψ).mulVecLin` is injective over `ℝ`. -/
theorem basisMatrix_mulVec_injective {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*} [Fintype ι]
    (Ψ : Module.Basis ι ℝ V) : Function.Injective (basisMatrix Ψ).mulVecLin := by
  intro c₁ c₂ h; change basisMatrix Ψ *ᵥ c₁ = basisMatrix Ψ *ᵥ c₂ at h
  rw [basisMatrix_mulVec_eq, basisMatrix_mulVec_eq] at h
  exact Ψ.equivFun.symm.injective (Subtype.ext h)
/-- `((basisMatrix Ψ).map Complex.ofReal).mulVecLin` is injective over `ℂ`. -/
theorem basisMatrix_map_ofReal_mulVec_injective {n : ℕ} {V : Submodule ℝ (Fin n → ℝ)}
    {ι : Type*} [Fintype ι] (Ψ : Module.Basis ι ℝ V) :
    Function.Injective ((basisMatrix Ψ).map Complex.ofReal).mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ξ hξ
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, map_ofReal_mulVec_eq_zero_iff] at hξ
  have hre0 := basisMatrix_mulVec_injective Ψ (hξ.1.trans (map_zero _).symm)
  have him0 := basisMatrix_mulVec_injective Ψ (hξ.2.trans (map_zero _).symm)
  ext j; exact Complex.ext (congrFun hre0 j) (congrFun him0 j)

namespace LinearSystem
variable {n m p : ℕ}
private theorem fin1_submatrix_mulVec_eq (sys : LinearSystem n m p) (S : Fin 1 → Finset (Fin m))
    (w : (Σ k : Fin 1, S k) → ℂ) (x : Fin n → ℂ) :
    cMat (sys.ctrbSubmatrix S) *ᵥ w = cMat (colSubmatrix sys.B (S 0)) *ᵥ (fun j ↦ w ⟨0, j⟩) ∧
      (∀ j : Fin p, (cMat (sys.respSubmatrix S) *ᵥ w) (0, j) =
        (cMat (colSubmatrix sys.D (S 0)) *ᵥ (fun l ↦ w ⟨0, l⟩)) j) ∧
      (∀ j : Fin p, (cMat (sys.obsMatrix 1) *ᵥ x) (0, j) = (cMat sys.C *ᵥ x) j) :=
  ⟨by ext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma],
    fun j ↦ by simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma],
    fun j ↦ by simp [Matrix.mulVec, dotProduct]⟩
private theorem exists_fin1_complex_ker_of_DB_ker (sys : LinearSystem n m p) {S₀ : Finset (Fin m)}
    (hker_ne : LinearMap.ker
      (Matrix.fromRows (colSubmatrix sys.D S₀) (colSubmatrix sys.B S₀)).mulVecLin ≠ ⊥) :
    ∃ w : (Σ _ : Fin 1, S₀) → ℂ, w ≠ 0 ∧
      cMat (sys.ctrbSubmatrix (fun _ : Fin 1 ↦ S₀)) *ᵥ w = 0 ∧
      cMat (sys.respSubmatrix (fun _ : Fin 1 ↦ S₀)) *ᵥ w = 0 := by
  obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.fromRows_mulVec] at hw₀_ker
  have hDw₀ : colSubmatrix sys.D S₀ *ᵥ w₀ = 0 := funext fun j ↦ congrFun hw₀_ker (Sum.inl j)
  have hBw₀ : colSubmatrix sys.B S₀ *ᵥ w₀ = 0 := funext fun r ↦ congrFun hw₀_ker (Sum.inr r)
  let S : Fin 1 → Finset (Fin m) := fun _ ↦ S₀
  let w : (Σ k : Fin 1, S k) → ℂ := fun q ↦ Complex.ofReal (w₀ q.2)
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw₀_ne
  obtain ⟨hc, hr, _⟩ := sys.fin1_submatrix_mulVec_eq S w 0
  refine ⟨w, fun hw0 ↦ hj₀ (Complex.ofReal_eq_zero.mp (by simpa [w] using congrFun hw0 ⟨0, j₀⟩)),
    ?_, ?_⟩
  · rw [hc]; exact (map_ofReal_mulVec_eq_zero_iff _ _).mpr
      ⟨by simpa [w] using hBw₀, by convert Matrix.mulVec_zero _⟩
  · ext ⟨k, j⟩; cases Subsingleton.elim k 0; rw [hr j]
    exact congrFun ((map_ofReal_mulVec_eq_zero_iff _ _).mpr
      ⟨by simpa [w] using hDw₀, by convert Matrix.mulVec_zero _⟩) j
/-- Basis-restricted spectral matrix `[[(A^τ - z I) Ψ, C_S], [O_τ Ψ, Γ_S]]` over `ℂ`. -/
noncomputable def basisSpectralMatrix (sys : LinearSystem n m p)
    {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*} (Ψ : Module.Basis ι ℝ V)
    {τ : ℕ} (S : Fin τ → Finset (Fin m)) (z : ℂ) :
    Matrix (Fin n ⊕ (Fin τ × Fin p)) (ι ⊕ (Σ k : Fin τ, S k)) ℂ :=
  Matrix.fromBlocks (((sys.A ^ τ).map Complex.ofReal - z • 1) * (basisMatrix Ψ).map Complex.ofReal)
    ((sys.ctrbSubmatrix S).map Complex.ofReal)
    ((sys.obsMatrix τ * basisMatrix Ψ).map Complex.ofReal)
    ((sys.respSubmatrix S).map Complex.ofReal)
/-- Unfolding equation for `basisSpectralMatrix`. -/
theorem basisSpectralMatrix_def (sys : LinearSystem n m p)
    {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*} (Ψ : Module.Basis ι ℝ V)
    {τ : ℕ} (S : Fin τ → Finset (Fin m)) (z : ℂ) : sys.basisSpectralMatrix Ψ S z =
      Matrix.fromBlocks
        (((sys.A ^ τ).map Complex.ofReal - z • 1) * (basisMatrix Ψ).map Complex.ofReal)
        ((sys.ctrbSubmatrix S).map Complex.ofReal)
        ((sys.obsMatrix τ * basisMatrix Ψ).map Complex.ofReal)
        ((sys.respSubmatrix S).map Complex.ofReal) := rfl
/-- Block-vector action of `basisSpectralMatrix Ψ S z` on `Sum.elim ξ w`. -/
@[simp] theorem basisSpectralMatrix_mulVec (sys : LinearSystem n m p)
    {V : Submodule ℝ (Fin n → ℝ)} {ι : Type*} [Fintype ι] (Ψ : Module.Basis ι ℝ V)
    {τ : ℕ} (S : Fin τ → Finset (Fin m)) (z : ℂ) (ξ : ι → ℂ) (w : (Σ k : Fin τ, S k) → ℂ) :
    sys.basisSpectralMatrix Ψ S z *ᵥ Sum.elim ξ w =
      Sum.elim (((sys.A ^ τ).map Complex.ofReal - z • 1) *ᵥ
          ((basisMatrix Ψ).map Complex.ofReal *ᵥ ξ) + (sys.ctrbSubmatrix S).map Complex.ofReal *ᵥ w)
        ((sys.obsMatrix τ).map Complex.ofReal *ᵥ ((basisMatrix Ψ).map Complex.ofReal *ᵥ ξ) +
          (sys.respSubmatrix S).map Complex.ofReal *ᵥ w) := by
  simp [basisSpectralMatrix_def, Matrix.fromBlocks_mulVec, map_ofReal_mul, Matrix.mulVec_mulVec]
private theorem mem_weaklySparseUnobsSet_of_complex_cycle (sys : LinearSystem n m p)
    {s τ : ℕ} (hτ : 0 < τ) {S : Fin τ → Finset (Fin m)} (hS : ∀ k, S k ∈ sparseSupports m s)
    {z : ℂ} {v : Fin n → ℂ} {w : (Σ k : Fin τ, S k) → ℂ}
    (hdyn : (cMat (sys.A ^ τ) - z • 1) *ᵥ v + cMat (sys.ctrbSubmatrix S) *ᵥ w = 0)
    (hout : cMat (sys.obsMatrix τ) *ᵥ v + cMat (sys.respSubmatrix S) *ᵥ w = 0) :
    (fun r ↦ (v r).re) ∈ sys.weaklySparseUnobsSet s := by
  have hdyn_eq : cMat (sys.A ^ τ) *ᵥ v + cMat (sys.ctrbSubmatrix S) *ᵥ w = z • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hdyn; ext r
    have hr := congrFun hdyn r; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hr ⊢
    exact sub_eq_zero.mp (by linear_combination hr)
  let xSeq : ℕ → Fin n → ℝ := fun b r ↦ ((z ^ b • v) r).re
  let wSeq : ℕ → (Σ k : Fin τ, S k) → ℝ := fun b q ↦ ((z ^ b • w) q).re
  have hstep_dyn : ∀ b : ℕ, sys.A ^ τ *ᵥ xSeq b + sys.ctrbSubmatrix S *ᵥ wSeq b = xSeq (b + 1) :=
    fun b ↦ funext fun r ↦ by
      have hb : cMat (sys.A ^ τ) *ᵥ (z ^ b • v) + cMat (sys.ctrbSubmatrix S) *ᵥ (z ^ b • w) =
          z ^ (b + 1) • v := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, hdyn_eq, smul_smul, ← pow_succ]
      simpa only [Pi.add_apply, Complex.add_re, map_ofReal_mulVec_re, xSeq, wSeq] using
        congrArg Complex.re (congrFun hb r)
  have hstep_out : ∀ b : ℕ, sys.obsMatrix τ *ᵥ xSeq b + sys.respSubmatrix S *ᵥ wSeq b = 0 :=
    fun b ↦ funext fun q ↦ by
      have hb : cMat (sys.obsMatrix τ) *ᵥ (z ^ b • v) + cMat (sys.respSubmatrix S) *ᵥ (z ^ b • w) =
          0 := by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, hout, smul_zero]
      simpa only [Pi.add_apply, Pi.zero_apply, Complex.add_re, Complex.zero_re,
        map_ofReal_mulVec_re, xSeq, wSeq] using congrArg Complex.re (congrFun hb q)
  let u : ℕ → Fin m → ℝ := fun k ↦
    let i : Fin τ := ⟨k % τ, Nat.mod_lt k hτ⟩; coordExtend (S i) (fun j ↦ wSeq (k / τ) ⟨i, j⟩)
  have hu_sp : u ∈ sparseInputSeqs m s := fun k ↦
    mem_sparseVectors_iff.mpr ⟨S ⟨k % τ, Nat.mod_lt k hτ⟩, hS _, coordExtend_mem_coordSubspace _ _⟩
  have hu_slice : ∀ b : ℕ, flattenTuple (seqSlice u (b * τ) τ) = tupleExtend S (wSeq b) :=
    fun b ↦ flattenTuple_seqSlice_of_eq_coordExtend fun i ↦ by
      dsimp only [u]; let i' : Fin τ := ⟨(b * τ + (i : ℕ)) % τ, Nat.mod_lt _ hτ⟩
      have hi' : i' = i := mod_fin_add_mul hτ b i
      change coordExtend (S i') (fun l ↦ wSeq ((b * τ + (i : ℕ)) / τ) ⟨i', l⟩) = _
      rw [div_add_mul_fin hτ b i, hi']
  have hx0 : xSeq 0 = fun r ↦ (v r).re := by ext r; simp [xSeq]
  have htraj : ∀ b : ℕ, sys.stateTraj (xSeq 0) u (b * τ) = xSeq b := fun b ↦ by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul, sys.stateTraj_add _ u (b * τ) τ, sys.stateTraj_eq_pow_add_ctrbMatrix,
        ih, iterate_seqShift_seqSlice, Nat.zero_add, hu_slice b,
        ← sys.ctrbSubmatrix_mulVec_eq S (wSeq b), hstep_dyn b]
  refine ⟨u, hu_sp, ?_⟩; rw [← hx0]; ext k j
  let b := k / τ; let i : Fin τ := ⟨k % τ, Nat.mod_lt k hτ⟩
  have hk_eq : b * τ + (i : ℕ) = k := by dsimp [b, i]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hwin := sys.flattenTuple_seqSlice_infResponse (xSeq 0) u (b * τ) τ
  rw [htraj b, hu_slice b, ← sys.respSubmatrix_mulVec_eq S (wSeq b), hstep_out b] at hwin
  have hij := congrFun hwin (i, j); rwa [flattenTuple_apply, seqSlice_apply, hk_eq] at hij
private theorem not_isLeftSparseInvertible_of_complex_ctrb_resp_ker (sys : LinearSystem n m p)
    {s τ : ℕ} (hτ : 0 < τ) {S : Fin τ → Finset (Fin m)} (hS : ∀ k, S k ∈ sparseSupports m (2 * s))
    {w : (Σ k : Fin τ, S k) → ℂ} (hw_ne : w ≠ 0) (hc : cMat (sys.ctrbSubmatrix S) *ᵥ w = 0)
    (hr : cMat (sys.respSubmatrix S) *ᵥ w = 0) : ¬ sys.IsLeftSparseInvertible s := by
  obtain ⟨c, _, hc_ne⟩ := exists_smul_re_ne_zero hw_ne
  have hc_re : sys.ctrbSubmatrix S *ᵥ (fun q ↦ ((c • w) q).re) = 0 :=
    ((map_ofReal_mulVec_eq_zero_iff _ _).mp (by rw [Matrix.mulVec_smul, hc, smul_zero])).1
  have hr_re : sys.respSubmatrix S *ᵥ (fun q ↦ ((c • w) q).re) = 0 :=
    ((map_ofReal_mulVec_eq_zero_iff _ _).mp (by rw [Matrix.mulVec_smul, hr, smul_zero])).1
  have hlt := rank_lt_of_ker_ne_zero (Matrix.fromRows (sys.ctrbSubmatrix S) (sys.respSubmatrix S))
    hc_ne (by rw [Matrix.fromRows_mulVec, hc_re, hr_re]; ext (_ | _) <;> rfl)
  rw [Fintype.card_sigma] at hlt; simp only [Fintype.card_coe] at hlt
  exact sys.not_isLeftSparseInvertible_of_rank_lt hτ hS hlt
/-- Unbounded necessity for `basisSpectralMatrix` when `V ⊆ T(2s)` and `0 < τ`. -/
theorem basisSpectralMatrix_rank_eq_of_isLeftSparseInvertible (sys : LinearSystem n m p)
    {s : ℕ} (hinv : sys.IsLeftSparseInvertible s) {V : Submodule ℝ (Fin n → ℝ)}
    (hV : (V : Set (Fin n → ℝ)) ⊆ sys.stronglySparseReachSet (2 * s))
    {ι : Type*} [Fintype ι] (Ψ : Module.Basis ι ℝ V) {τ : ℕ} (hτ : 0 < τ)
    (S : Fin τ → Finset (Fin m)) (hS : ∀ k, S k ∈ sparseSupports m (2 * s)) (z : ℂ) :
    (sys.basisSpectralMatrix Ψ S z).rank = Module.finrank ℝ V + ∑ k : Fin τ, (S k).card := by
  classical
  rw [← (by rw [Fintype.card_sum, ← Module.finrank_eq_card_basis Ψ, Fintype.card_sigma]; simp :
    Fintype.card (ι ⊕ (Σ k : Fin τ, S k)) = Module.finrank ℝ V + ∑ k : Fin τ, (S k).card)]
  refine rank_eq_card_of_mulVec_eq_zero _ fun u hu ↦ ?_
  let ξ : ι → ℂ := u ∘ Sum.inl; let w : (Σ k : Fin τ, S k) → ℂ := u ∘ Sum.inr
  have hu_eq : u = Sum.elim ξ w := by ext (_ | _) <;> rfl
  rw [hu_eq, sys.basisSpectralMatrix_mulVec Ψ S z ξ w] at hu
  let v : Fin n → ℂ := cMat (basisMatrix Ψ) *ᵥ ξ
  have hdyn : (cMat (sys.A ^ τ) - z • 1) *ᵥ v + cMat (sys.ctrbSubmatrix S) *ᵥ w = 0 :=
    funext fun r ↦ congrFun hu (Sum.inl r)
  have hout : cMat (sys.obsMatrix τ) *ᵥ v + cMat (sys.respSubmatrix S) *ᵥ w = 0 :=
    funext fun q ↦ congrFun hu (Sum.inr q)
  by_cases hξ : ξ = 0
  · have hv0 : v = 0 := by simp [v, hξ]
    rw [hv0, Matrix.mulVec_zero, zero_add] at hdyn hout; by_contra hu_ne
    exact sys.not_isLeftSparseInvertible_of_complex_ctrb_resp_ker hτ hS
      (fun hw0 ↦ hu_ne (by simp [hu_eq, hξ, hw0])) hdyn hout hinv
  · exfalso
    have hv_ne : v ≠ 0 := fun hv0 ↦
      hξ (basisMatrix_map_ofReal_mulVec_injective Ψ (hv0.trans (map_zero _).symm))
    obtain ⟨c, _, hc_ne⟩ := exists_smul_re_ne_zero hv_ne
    have hc_memV : (fun r ↦ ((c • v) r).re) ∈ V := by
      rw [show (fun r ↦ ((c • v) r).re) = basisMatrix Ψ *ᵥ fun j ↦ ((c • ξ) j).re by
        ext r; rw [← map_ofReal_mulVec_re, Matrix.mulVec_smul]]
      exact basisMatrix_mulVec_mem Ψ _
    have hdyn_c : (cMat (sys.A ^ τ) - z • 1) *ᵥ (c • v) + cMat (sys.ctrbSubmatrix S) *ᵥ (c • w) =
        0 := by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, hdyn, smul_zero]
    have hout_c : cMat (sys.obsMatrix τ) *ᵥ (c • v) + cMat (sys.respSubmatrix S) *ᵥ (c • w) =
        0 := by rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, hout, smul_zero]
    have hmem_inter : (fun r ↦ ((c • v) r).re) ∈
        sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s) :=
      ⟨hV hc_memV, sys.mem_weaklySparseUnobsSet_of_complex_cycle hτ hS hdyn_c hout_c⟩
    rw [(sys.isLeftSparseInvertible_iff_geom_arrangements s).mp hinv |>.1,
      Set.mem_singleton_iff] at hmem_inter
    exact hc_ne hmem_inter
private noncomputable def stepPreimageSubspace (sys : LinearSystem n m p)
    (S₀ : Finset (Fin m)) (W : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) :=
  let fst := LinearMap.fst ℝ (Fin n → ℝ) (S₀ → ℝ); let snd := LinearMap.snd ℝ (Fin n → ℝ) (S₀ → ℝ)
  Submodule.map fst <| Submodule.comap (LinearMap.prod
    (sys.C.mulVecLin.comp fst + (colSubmatrix sys.D S₀).mulVecLin.comp snd)
    (sys.A.mulVecLin.comp fst + (colSubmatrix sys.B S₀).mulVecLin.comp snd)) (Submodule.prod ⊥ W)
private theorem mem_stepPreimageSubspace_iff (sys : LinearSystem n m p)
    (S₀ : Finset (Fin m)) (W : Submodule ℝ (Fin n → ℝ)) {x : Fin n → ℝ} :
    x ∈ sys.stepPreimageSubspace S₀ W ↔
      ∃ w : S₀ → ℝ, sys.C *ᵥ x + colSubmatrix sys.D S₀ *ᵥ w = 0 ∧
        sys.A *ᵥ x + colSubmatrix sys.B S₀ *ᵥ w ∈ W := by
  simp only [stepPreimageSubspace, Submodule.mem_map, Submodule.mem_comap, Submodule.mem_prod,
    Submodule.mem_bot, LinearMap.prod_apply, LinearMap.fst_apply, Prod.exists]
  exact ⟨fun ⟨x', w, h, hx⟩ ↦ hx ▸ ⟨w, h⟩, fun ⟨w, h⟩ ↦ ⟨x, w, h, rfl⟩⟩
private theorem exists_linear_step_of_le_stepPreimageSubspace (sys : LinearSystem n m p)
    {S₀ : Finset (Fin m)} {U W : Submodule ℝ (Fin n → ℝ)}
    (hle : U ≤ sys.stepPreimageSubspace S₀ W) :
    ∃ (F : U →ₗ[ℝ] (S₀ → ℝ)) (L : U →ₗ[ℝ] W), ∀ x : U,
      sys.C *ᵥ x.1 + colSubmatrix sys.D S₀ *ᵥ F x = 0 ∧
      (L x).1 = sys.A *ᵥ x.1 + colSubmatrix sys.B S₀ *ᵥ F x := by
  let b := Module.finBasis ℝ U
  choose wb hwb_CD hwb_AB using fun j : Fin (Module.finrank ℝ U) ↦
    (sys.mem_stepPreimageSubspace_iff S₀ W).mp (hle (b j).2)
  let F : U →ₗ[ℝ] (S₀ → ℝ) := b.constr ℝ wb
  have hCD : ∀ x : U, sys.C *ᵥ x.1 + colSubmatrix sys.D S₀ *ᵥ F x = 0 := by
    let g₁ : U →ₗ[ℝ] (Fin p → ℝ) :=
      sys.C.mulVecLin.comp U.subtype + (colSubmatrix sys.D S₀).mulVecLin.comp F
    exact fun x ↦ LinearMap.congr_fun (b.ext fun j ↦ by simpa [g₁, F] using hwb_CD j : g₁ = 0) x
  let g₂ : U →ₗ[ℝ] (Fin n → ℝ) :=
    sys.A.mulVecLin.comp U.subtype + (colSubmatrix sys.B S₀).mulVecLin.comp F
  have hg₂_mem : ∀ x : U, g₂ x ∈ W := fun x ↦ by
    rw [← b.sum_repr x, map_sum]; refine Submodule.sum_mem W fun j _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem W (b.repr x j) ?_
    change sys.A *ᵥ (b j).1 + colSubmatrix sys.B S₀ *ᵥ F (b j) ∈ W
    rw [Module.Basis.constr_basis]; exact hwb_AB j
  exact ⟨F, g₂.codRestrict W hg₂_mem, fun x ↦ ⟨hCD x, rfl⟩⟩
/-- Existence of a controlled-invariant output-nulling subspace cycle of length
`0 < τ ≤ c(T(2s) ∩ V(2s))` and a nonzero complex eigenmode when `T(2s) ∩ V(2s) ≠ {0}`. -/
theorem exists_invariant_cycle_of_inter_ne_singleton_zero (sys : LinearSystem n m p) {s : ℕ}
    (hT : IsFiniteSubspaceArrangement (sys.stronglySparseReachSet (2 * s)))
    (hW_ne : sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s) ≠ {0}) :
    ∃ (W₀ : Submodule ℝ (Fin n → ℝ)) (τ : ℕ) (S : Fin τ → Finset (Fin m)) (z : ℂ)
      (v : Fin n → ℂ) (w : (Σ k : Fin τ, S k) → ℂ),
      (W₀ : Set (Fin n → ℝ)) ⊆ sys.stronglySparseReachSet (2 * s) ∧ 0 < τ ∧
      τ ≤ arrangementSize (sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s)) ∧
      (∀ k, S k ∈ sparseSupports m (2 * s)) ∧ v ≠ 0 ∧
      (∃ v_re ∈ W₀, ∃ v_im ∈ W₀,
        v = fun r ↦ Complex.ofReal (v_re r) + Complex.ofReal (v_im r) * Complex.I) ∧
      ((sys.A ^ τ).map Complex.ofReal - z • 1) *ᵥ v +
        (sys.ctrbSubmatrix S).map Complex.ofReal *ᵥ w = 0 ∧
      (sys.obsMatrix τ).map Complex.ofReal *ᵥ v +
        (sys.respSubmatrix S).map Complex.ofReal *ᵥ w = 0 := by
  classical
  set W_set := sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s)
  have hW_fin : IsFiniteSubspaceArrangement W_set :=
    hT.inter (sys.isFiniteSubspaceArrangement_weaklySparseUnobsSet (2 * s))
  set r := arrangementSize W_set
  have hr_pos : 0 < r := arrangementSize_pos_of_nonempty hW_fin
    ⟨0, sys.zero_mem_stronglySparseReachSet (2 * s), sys.zero_mem_weaklySparseUnobsSet (2 * s)⟩
  obtain ⟨U, hU⟩ := exists_minimal_cover hW_fin
  have hcov : W_set ⊆ ⋃ p : {T : Finset (Fin m) // T ∈ sparseSupports m (2 * s)} × Fin r,
      (sys.stepPreimageSubspace p.1.1 (U p.2) : Set (Fin n → ℝ)) := by
    intro x hx
    obtain ⟨u, hu, hresp, htraj⟩ :=
      sys.exists_traj_mem_stronglySparseReachSet_inter_weaklySparseUnobsSet hx
    obtain ⟨S₀, hS₀, hu0⟩ := mem_sparseVectors_iff.mp (hu 0)
    have hx1 : sys.A *ᵥ x + sys.B *ᵥ u 0 ∈ W_set := by
      have h1 := htraj 1; rwa [stateTraj_succ, stateTraj_zero] at h1
    rw [hU] at hx1; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx1
    let w₀ : S₀ → ℝ := (coordSubspaceLinearEquiv S₀).symm ⟨u 0, hu0⟩
    have hcw₀ : coordExtend S₀ w₀ = u 0 :=
      (coe_coordSubspaceLinearEquiv_apply S₀ w₀).symm.trans
        (congrArg Subtype.val ((coordSubspaceLinearEquiv S₀).apply_symm_apply ⟨u 0, hu0⟩))
    refine Set.mem_iUnion.mpr ⟨(⟨S₀, hS₀⟩, j), ?_⟩
    rw [SetLike.mem_coe, sys.mem_stepPreimageSubspace_iff]
    exact ⟨w₀,
      by rw [colSubmatrix_mulVec_eq_mulVec_coordExtend, hcw₀]; simpa using congrFun hresp 0,
      by rwa [colSubmatrix_mulVec_eq_mulVec_coordExtend, hcw₀]⟩
  choose p_step hp_step using fun i : Fin r ↦
    exists_le_of_subset_iUnion_finite (W := U i) <| by
      refine Set.Subset.trans ?_ hcov; rw [hU]
      exact Set.subset_iUnion (fun k ↦ (U k : Set (Fin n → ℝ))) i
  let nextIdx : Fin r → Fin r := fun i ↦ (p_step i).2
  let S_step : Fin r → Finset (Fin m) := fun i ↦ (p_step i).1.1
  choose F_step L_step hFL_step using fun i : Fin r ↦
    sys.exists_linear_step_of_le_stepPreimageSubspace (hp_step i)
  let seqIdx : Fin (r + 1) → Fin r := fun t ↦ nextIdx^[(t : ℕ)] ⟨0, hr_pos⟩
  obtain ⟨t_a, t_b, hne_t, heq_seq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt seqIdx (by simp : Fintype.card (Fin r) < _)
  obtain ⟨t₀, t₁, ht_lt, hseq_eq⟩ : ∃ t₀ t₁, t₀ < t₁ ∧ seqIdx t₀ = seqIdx t₁ :=
    (lt_or_gt_of_ne hne_t).elim (fun h ↦ ⟨t_a, t_b, h, heq_seq⟩)
      (fun h ↦ ⟨t_b, t_a, h, heq_seq.symm⟩)
  let istar : Fin r := seqIdx t₀; let τ : ℕ := (t₁ : ℕ) - (t₀ : ℕ)
  have hτ_pos : 0 < τ := by dsimp [τ]; omega
  have hτ_le : τ ≤ r := by have := Nat.lt_succ_iff.mp t₁.isLt; dsimp [τ]; omega
  have hcycle : nextIdx^[τ] istar = istar := by
    have hadd : τ + (t₀ : ℕ) = (t₁ : ℕ) := Nat.sub_add_cancel (Nat.le_of_lt ht_lt)
    dsimp [istar, seqIdx]; rw [← Function.iterate_add_apply, hadd]; exact hseq_eq.symm
  let W₀ : Submodule ℝ (Fin n → ℝ) := U istar
  have hW₀_sub : (W₀ : Set (Fin n → ℝ)) ⊆ sys.stronglySparseReachSet (2 * s) := fun x hx ↦
    (by rw [hU]; exact Set.mem_iUnion.mpr ⟨istar, hx⟩ : x ∈ W_set).1
  let cycIdx : ℕ → Fin r := fun k ↦ nextIdx^[k] istar
  let S : Fin τ → Finset (Fin m) := fun k ↦ S_step (cycIdx (k : ℕ))
  have hS : ∀ k : Fin τ, S k ∈ sparseSupports m (2 * s) := fun k ↦ (p_step (cycIdx (k : ℕ))).1.2
  let chainMap : ∀ k : ℕ, W₀ →ₗ[ℝ] U (cycIdx k) := fun k ↦
    Nat.rec (LinearMap.id : U istar →ₗ[ℝ] U (cycIdx 0)) (fun t acc ↦
      have hidx : cycIdx (t + 1) = nextIdx (cycIdx t) := Function.iterate_succ_apply' _ t istar
      (LinearEquiv.ofEq (U (nextIdx (cycIdx t))) (U (cycIdx (t + 1)))
        (congrArg U hidx.symm)).toLinearMap.comp ((L_step (cycIdx t)).comp acc)) k
  let L_end : W₀ →ₗ[ℝ] W₀ :=
    (LinearEquiv.ofEq (U (cycIdx τ)) W₀ (congrArg U hcycle)).toLinearMap.comp (chainMap τ)
  let F_all : W₀ →ₗ[ℝ] ((Σ k : Fin τ, S k) → ℝ) :=
    { toFun := fun x q ↦ F_step (cycIdx (q.1 : ℕ)) (chainMap (q.1 : ℕ) x) q.2
      map_add' := fun _ _ ↦ by ext q; simp
      map_smul' := fun _ _ ↦ by ext q; simp }
  have hroll : ∀ x : W₀,
      (L_end x).1 = sys.A ^ τ *ᵥ x.1 + sys.ctrbSubmatrix S *ᵥ F_all x ∧
      sys.obsMatrix τ *ᵥ x.1 + sys.respSubmatrix S *ᵥ F_all x = 0 := by
    intro x; let u_x : ℕ → Fin m → ℝ := fun k ↦
      if hk : k < τ then coordExtend (S ⟨k, hk⟩) (fun j ↦ F_all x ⟨⟨k, hk⟩, j⟩) else 0
    have htraj_x : ∀ k ≤ τ, sys.stateTraj x.1 u_x k = (chainMap k x).1 := fun k hk ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk_lt : k < τ := Nat.lt_of_succ_le hk; rw [stateTraj_succ, ih (Nat.le_of_lt hk_lt)]
        change sys.A *ᵥ _ + sys.B *ᵥ _ = (L_step (cycIdx k) (chainMap k x)).1
        rw [(hFL_step (cycIdx k) (chainMap k x)).2]
        simp only [u_x, hk_lt, ↓reduceDIte, ← colSubmatrix_mulVec_eq_mulVec_coordExtend]; rfl
    have hslice_x : flattenTuple (seqSlice u_x 0 τ) = tupleExtend S (F_all x) :=
      flattenTuple_seqSlice_of_eq_coordExtend fun i ↦ by
        have hi_lt : 0 + (i : ℕ) < τ := by omega
        simp only [u_x, hi_lt, ↓reduceDIte]; let i' : Fin τ := ⟨0 + (i : ℕ), hi_lt⟩
        have hi' : i' = i := Fin.ext (Nat.zero_add _)
        change coordExtend (S i') (fun l ↦ F_all x ⟨i', l⟩) = _; rw [hi']
    have hout_lt : ∀ k < τ, sys.infResponse x.1 u_x k = 0 := fun k hk ↦ by
      rw [infResponse_apply, htraj_x k (Nat.le_of_lt hk)]
      simp only [u_x, hk, ↓reduceDIte, ← colSubmatrix_mulVec_eq_mulVec_coordExtend]
      exact (hFL_step (cycIdx k) (chainMap k x)).1
    refine ⟨?_, ?_⟩
    · change (chainMap τ x).1 = _
      rw [← htraj_x τ le_rfl, sys.stateTraj_eq_pow_add_ctrbMatrix x.1 u_x τ,
        hslice_x, ← sys.ctrbSubmatrix_mulVec_eq S (F_all x)]
    · have hwin := sys.flattenTuple_seqSlice_infResponse x.1 u_x 0 τ
      have hzero_win : flattenTuple (seqSlice (sys.infResponse x.1 u_x) 0 τ) = 0 := by
        ext ⟨i, j⟩; simpa using congrFun (hout_lt i i.isLt) j
      rw [hzero_win, stateTraj_zero, hslice_x, ← sys.respSubmatrix_mulVec_eq S (F_all x)] at hwin
      exact hwin.symm
  let d := Module.finrank ℝ W₀; have hd_pos : 0 < d := finrank_pos_of_minimal_cover hU hW_ne istar
  let Ψ₀ : Module.Basis (Fin d) ℝ W₀ := Module.finBasis ℝ W₀
  let M_ℝ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b ↦ Ψ₀.equivFun (L_end (Ψ₀ b)) a
  let F_ℝ : Matrix (Σ k : Fin τ, S k) (Fin d) ℝ := Matrix.of fun q b ↦ F_all (Ψ₀ b) q
  have hΨ_L : basisMatrix Ψ₀ * M_ℝ = sys.A ^ τ * basisMatrix Ψ₀ + sys.ctrbSubmatrix S * F_ℝ := by
    ext row col
    have hcol : (basisMatrix Ψ₀ *ᵥ fun a ↦ M_ℝ a col) = (L_end (Ψ₀ col)).1 := by
      change (basisMatrix Ψ₀ *ᵥ Ψ₀.equivFun (L_end (Ψ₀ col))) = _
      rw [basisMatrix_mulVec_eq, LinearEquiv.symm_apply_apply]
    have hmul1 : (basisMatrix Ψ₀ * M_ℝ) row col = (basisMatrix Ψ₀ *ᵥ fun a ↦ M_ℝ a col) row := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hmul2 : (sys.A ^ τ * basisMatrix Ψ₀ + sys.ctrbSubmatrix S * F_ℝ) row col =
        (sys.A ^ τ *ᵥ (Ψ₀ col).1 + sys.ctrbSubmatrix S *ᵥ F_all (Ψ₀ col)) row := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, basisMatrix_apply, F_ℝ]
    rw [hmul1, hcol, congrFun (hroll (Ψ₀ col)).1 row, hmul2]
  have hΨ_O : sys.obsMatrix τ * basisMatrix Ψ₀ + sys.respSubmatrix S * F_ℝ = 0 := by
    ext q col
    have hmul : (sys.obsMatrix τ * basisMatrix Ψ₀ + sys.respSubmatrix S * F_ℝ) q col =
        (sys.obsMatrix τ *ᵥ (Ψ₀ col).1 + sys.respSubmatrix S *ᵥ F_all (Ψ₀ col)) q := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, basisMatrix_apply, F_ℝ]
    rw [hmul, congrFun (hroll (Ψ₀ col)).2 q, Pi.zero_apply, Matrix.zero_apply]
  let M_ℂ : Matrix (Fin d) (Fin d) ℂ := cMat M_ℝ
  have _ : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩; have _ : Nontrivial (Fin d → ℂ) := Function.nontrivial
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue M_ℂ.mulVecLin
  obtain ⟨ξ, hξ⟩ := hz.exists_hasUnifEigenvector
  obtain ⟨hξ_mem, hξ_ne⟩ := Module.End.hasEigenvector_iff.mp hξ
  have hMξ : M_ℂ *ᵥ ξ = z • ξ := Module.End.mem_eigenspace_iff.mp hξ_mem
  let v : Fin n → ℂ := cMat (basisMatrix Ψ₀) *ᵥ ξ; let w : (Σ k : Fin τ, S k) → ℂ := cMat F_ℝ *ᵥ ξ
  have hv_ne : v ≠ 0 := fun hv0 ↦
    hξ_ne (basisMatrix_map_ofReal_mulVec_injective Ψ₀ (hv0.trans (map_zero _).symm))
  have hv_re_mem : (fun row ↦ (v row).re) ∈ W₀ := by
    rw [show (fun row ↦ (v row).re) = basisMatrix Ψ₀ *ᵥ fun j ↦ (ξ j).re from
      funext (map_ofReal_mulVec_re (basisMatrix Ψ₀) ξ)]; exact basisMatrix_mulVec_mem Ψ₀ _
  have hv_im_mem : (fun row ↦ (v row).im) ∈ W₀ := by
    rw [show (fun row ↦ (v row).im) = basisMatrix Ψ₀ *ᵥ fun j ↦ (ξ j).im from
      funext (map_ofReal_mulVec_im (basisMatrix Ψ₀) ξ)]; exact basisMatrix_mulVec_mem Ψ₀ _
  refine ⟨W₀, τ, S, z, v, w, hW₀_sub, hτ_pos, hτ_le, hS, hv_ne,
    ⟨_, hv_re_mem, _, hv_im_mem, funext fun a ↦ (Complex.re_add_im (v a)).symm⟩, ?_, ?_⟩
  · have hmap_L := congrArg (fun A ↦ cMat A *ᵥ ξ) hΨ_L
    simp only [cMat, map_ofReal_add, map_ofReal_mul, Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec] at hmap_L
    change cMat (basisMatrix Ψ₀) *ᵥ (M_ℂ *ᵥ ξ) =
      cMat (sys.A ^ τ) *ᵥ v + cMat (sys.ctrbSubmatrix S) *ᵥ w at hmap_L
    rw [hMξ, Matrix.mulVec_smul] at hmap_L; change z • v = _ at hmap_L
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; ext row
    have hrow := congrFun hmap_L row
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hrow ⊢; linear_combination -hrow
  · have hmap_O := congrArg (fun A ↦ cMat A *ᵥ ξ) hΨ_O
    have hz_mat : cMat (0 : Matrix (Fin τ × Fin p) (Fin d) ℝ) = 0 := by ext; simp
    rw [map_ofReal_add, map_ofReal_mul, map_ofReal_mul, hz_mat] at hmap_O
    simpa only [cMat, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec, v, w]
      using hmap_O
/-- Spectral characterization over bases of `T(2s) = ⋃ i, V_i` for `0 < τ ≤ c(T(2s) ∩ V(2s))`. -/
theorem isLeftSparseInvertible_iff_basisSpectralMatrix_rank (sys : LinearSystem n m p) (s : ℕ)
    {I : Type*} [Finite I] {V : I → Submodule ℝ (Fin n → ℝ)}
    (hT : sys.stronglySparseReachSet (2 * s) = ⋃ i : I, (V i : Set (Fin n → ℝ)))
    {ι : I → Type*} [∀ i, Fintype (ι i)] (Ψ : ∀ i, Module.Basis (ι i) ℝ (V i)) :
    sys.IsLeftSparseInvertible s ↔ ∀ (i : I) (τ : ℕ), 0 < τ →
      τ ≤ arrangementSize (sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s)) →
      ∀ S : Fin τ → Finset (Fin m), (∀ k, S k ∈ sparseSupports m (2 * s)) →
        ∀ z : ℂ, (sys.basisSpectralMatrix (Ψ i) S z).rank =
          Module.finrank ℝ (V i) + ∑ k : Fin τ, (S k).card := by
  classical
  have hVi_sub : ∀ i : I, (V i : Set (Fin n → ℝ)) ⊆ sys.stronglySparseReachSet (2 * s) := fun i ↦ by
    rw [hT]; exact Set.subset_iUnion (fun j ↦ (V j : Set (Fin n → ℝ))) i
  constructor
  · intro hinv i τ hτ _ S hS z
    exact sys.basisSpectralMatrix_rank_eq_of_isLeftSparseInvertible hinv (hVi_sub i) (Ψ i) hτ S hS z
  · intro hrank; rw [sys.isLeftSparseInvertible_iff_geom_arrangements s]
    have hT_fin : IsFiniteSubspaceArrangement (sys.stronglySparseReachSet (2 * s)) := by
      rw [hT]; exact isFiniteSubspaceArrangement_iUnion V
    have hW_fin : IsFiniteSubspaceArrangement
        (sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s)) :=
      hT_fin.inter (sys.isFiniteSubspaceArrangement_weaklySparseUnobsSet (2 * s))
    have h1_le : 1 ≤ arrangementSize
        (sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s)) :=
      arrangementSize_pos_of_nonempty hW_fin
        ⟨0, sys.zero_mem_stronglySparseReachSet (2 * s), sys.zero_mem_weaklySparseUnobsSet (2 * s)⟩
    obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hT ▸ sys.zero_mem_stronglySparseReachSet (2 * s))
    by_contra hnot; rcases not_and_or.mp hnot with hW_ne | hDB_ne
    · obtain ⟨W₀, τ, S, z, v, w, hW₀_sub, hτ_pos, hτ_le, hS, hv_ne,
        ⟨v_re, hv_re, v_im, hv_im, hv_eq⟩, hdyn, hout⟩ :=
        sys.exists_invariant_cycle_of_inter_ne_singleton_zero hT_fin hW_ne
      obtain ⟨i, hW₀_le⟩ := exists_le_of_subset_iUnion_finite (hT ▸ hW₀_sub)
      obtain ⟨c_re, hc_re⟩ := exists_basisMatrix_mulVec_of_mem (Ψ i) (hW₀_le hv_re)
      obtain ⟨c_im, hc_im⟩ := exists_basisMatrix_mulVec_of_mem (Ψ i) (hW₀_le hv_im)
      let ξ : ι i → ℂ := complexVecMk c_re c_im
      have hΨξ : cMat (basisMatrix (Ψ i)) *ᵥ ξ = v := by
        rw [cMat, map_ofReal_mulVec_complexVecMk, hc_re, hc_im, hv_eq]; rfl
      have hξ_ne : ξ ≠ 0 := fun h0 ↦ hv_ne (by rw [← hΨξ, h0, Matrix.mulVec_zero])
      let u : (ι i ⊕ (Σ k : Fin τ, S k)) → ℂ := Sum.elim ξ w
      have hu_ne : u ≠ 0 := fun hu0 ↦ hξ_ne (funext fun j ↦ congrFun hu0 (Sum.inl j))
      have hlt := rank_lt_of_ker_ne_zero (sys.basisSpectralMatrix (Ψ i) S z) hu_ne
        (by dsimp only [u]; rw [sys.basisSpectralMatrix_mulVec (Ψ i) S z ξ w, hΨξ, hdyn, hout]
            ext (_ | _) <;> rfl)
      rw [Fintype.card_sum, ← Module.finrank_eq_card_basis (Ψ i), Fintype.card_sigma] at hlt
      simp only [Fintype.card_coe] at hlt; exact hlt.ne (hrank i τ hτ_pos hτ_le S hS z)
    · push Not at hDB_ne; obtain ⟨S₀, hS₀, hker_ne⟩ := hDB_ne
      obtain ⟨w, hw_ne, hctrb_w, hresp_w⟩ := sys.exists_fin1_complex_ker_of_DB_ker hker_ne
      let S : Fin 1 → Finset (Fin m) := fun _ ↦ S₀
      let u : (ι i₀ ⊕ (Σ k : Fin 1, S k)) → ℂ := Sum.elim 0 w
      have hu_ne : u ≠ 0 := fun hu0 ↦ hw_ne (funext fun q ↦ congrFun hu0 (Sum.inr q))
      have hlt := rank_lt_of_ker_ne_zero (sys.basisSpectralMatrix (Ψ i₀) S 0) hu_ne
        (by dsimp only [u]
            rw [sys.basisSpectralMatrix_mulVec (Ψ i₀) S 0 0 w, Matrix.mulVec_zero,
              Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, zero_add, hctrb_w, hresp_w]
            ext (_ | _) <;> rfl)
      rw [Fintype.card_sum, ← Module.finrank_eq_card_basis (Ψ i₀), Fintype.card_sigma] at hlt
      simp only [Fintype.card_coe] at hlt
      exact hlt.ne (hrank i₀ 1 Nat.one_pos h1_le S (fun _ ↦ hS₀) 0)
/-- Product-bound corollary via `c(T(2s) ∩ V(2s)) ≤ c(T(2s)) * c(V(2s))`. -/
theorem isLeftSparseInvertible_iff_basisSpectralMatrix_rank_mul_le (sys : LinearSystem n m p)
    (s : ℕ) {I : Type*} [Finite I] {V : I → Submodule ℝ (Fin n → ℝ)}
    (hT : sys.stronglySparseReachSet (2 * s) = ⋃ i : I, (V i : Set (Fin n → ℝ)))
    {ι : I → Type*} [∀ i, Fintype (ι i)] (Ψ : ∀ i, Module.Basis (ι i) ℝ (V i)) :
    sys.IsLeftSparseInvertible s ↔ ∀ (i : I) (τ : ℕ), 0 < τ →
      τ ≤ arrangementSize (sys.stronglySparseReachSet (2 * s)) *
        arrangementSize (sys.weaklySparseUnobsSet (2 * s)) →
      ∀ S : Fin τ → Finset (Fin m), (∀ k, S k ∈ sparseSupports m (2 * s)) →
        ∀ z : ℂ, (sys.basisSpectralMatrix (Ψ i) S z).rank =
          Module.finrank ℝ (V i) + ∑ k : Fin τ, (S k).card := by
  have hVi_sub : ∀ i : I, (V i : Set (Fin n → ℝ)) ⊆ sys.stronglySparseReachSet (2 * s) := fun i ↦ by
    rw [hT]; exact Set.subset_iUnion (fun j ↦ (V j : Set (Fin n → ℝ))) i
  have hT_fin : IsFiniteSubspaceArrangement (sys.stronglySparseReachSet (2 * s)) := by
    rw [hT]; exact isFiniteSubspaceArrangement_iUnion V
  have hmul := arrangementSize_inter_le hT_fin
    (sys.isFiniteSubspaceArrangement_weaklySparseUnobsSet (2 * s))
  exact ⟨fun hinv i τ hτ _ S hS z ↦
      sys.basisSpectralMatrix_rank_eq_of_isLeftSparseInvertible hinv (hVi_sub i) (Ψ i) hτ S hS z,
    fun hrank ↦ (sys.isLeftSparseInvertible_iff_basisSpectralMatrix_rank s hT Ψ).mpr
      fun i τ hτ hle S hS z ↦ hrank i τ hτ (hle.trans hmul) S hS z⟩

/-! ### Basis-free reachability-horizon spectral characterization -/
/-- Padded prefix controllability matrix `[C_{[S]_0^M}, 0]` on `(Σ i : Fin N, S i)`. -/
noncomputable def prefixCtrbPadMatrix (sys : LinearSystem n m p) {N : ℕ} (M : ℕ)
    (S : Fin N → Finset (Fin m)) : Matrix (Fin n) (Σ i : Fin N, S i) ℝ :=
  Matrix.of fun r q ↦ if (q.1 : ℕ) < M then (sys.A ^ (M - 1 - (q.1 : ℕ)) * sys.B) r q.2.1 else 0
/-- Unfolding equation for `prefixCtrbPadMatrix`. -/
theorem prefixCtrbPadMatrix_def (sys : LinearSystem n m p) {N : ℕ} (M : ℕ)
    (S : Fin N → Finset (Fin m)) : sys.prefixCtrbPadMatrix M S = Matrix.of fun r q ↦
      if (q.1 : ℕ) < M then (sys.A ^ (M - 1 - (q.1 : ℕ)) * sys.B) r q.2.1 else 0 := rfl
/-- Entrywise evaluation of `prefixCtrbPadMatrix`. -/
@[simp, grind =] theorem prefixCtrbPadMatrix_apply (sys : LinearSystem n m p) {N : ℕ} (M : ℕ)
    (S : Fin N → Finset (Fin m)) (r : Fin n) (q : Σ i : Fin N, S i) :
    sys.prefixCtrbPadMatrix M S r q =
      if (q.1 : ℕ) < M then (sys.A ^ (M - 1 - (q.1 : ℕ)) * sys.B) r q.2.1 else 0 := rfl
/-- Basis-free reachability-horizon spectral matrix `[[Γ_S], [C_S - z [C_{[S]_0^M}, 0]]]`. -/
noncomputable def reachSpectralMatrix (sys : LinearSystem n m p) {N : ℕ} (M : ℕ)
    (S : Fin N → Finset (Fin m)) (z : ℂ) :
    Matrix ((Fin N × Fin p) ⊕ Fin n) (Σ i : Fin N, S i) ℂ :=
  Matrix.fromRows ((sys.respSubmatrix S).map Complex.ofReal)
    ((sys.ctrbSubmatrix S).map Complex.ofReal -
      z • (sys.prefixCtrbPadMatrix M S).map Complex.ofReal)
/-- Unfolding equation for `reachSpectralMatrix`. -/
theorem reachSpectralMatrix_def (sys : LinearSystem n m p) {N : ℕ} (M : ℕ)
    (S : Fin N → Finset (Fin m)) (z : ℂ) : sys.reachSpectralMatrix M S z =
      Matrix.fromRows ((sys.respSubmatrix S).map Complex.ofReal)
        ((sys.ctrbSubmatrix S).map Complex.ofReal -
          z • (sys.prefixCtrbPadMatrix M S).map Complex.ofReal) := rfl
/-- Block-vector action of `reachSpectralMatrix M S z` on `w`. -/
@[simp] theorem reachSpectralMatrix_mulVec (sys : LinearSystem n m p) {N : ℕ} (M : ℕ)
    (S : Fin N → Finset (Fin m)) (z : ℂ) (w : (Σ i : Fin N, S i) → ℂ) :
    sys.reachSpectralMatrix M S z *ᵥ w =
      Sum.elim ((sys.respSubmatrix S).map Complex.ofReal *ᵥ w)
        ((sys.ctrbSubmatrix S).map Complex.ofReal *ᵥ w -
          z • ((sys.prefixCtrbPadMatrix M S).map Complex.ofReal *ᵥ w)) := by
  simp [reachSpectralMatrix_def, Matrix.fromRows_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec]
private theorem prefix_add_split_real (sys : LinearSystem n m p) (M τ : ℕ)
    (S : Fin (M + τ) → Finset (Fin m)) (w : (Σ i : Fin (M + τ), S i) → ℝ) :
    let S_init : Fin M → Finset (Fin m) := fun i ↦ S (Fin.castAdd τ i)
    let S_tail : Fin τ → Finset (Fin m) := fun k ↦ S (Fin.natAdd M k)
    let w_init : (Σ i : Fin M, S_init i) → ℝ := fun q ↦ w ⟨Fin.castAdd τ q.1, q.2⟩
    let w_tail : (Σ k : Fin τ, S_tail k) → ℝ := fun q ↦ w ⟨Fin.natAdd M q.1, q.2⟩
    sys.prefixCtrbPadMatrix M S *ᵥ w = sys.ctrbSubmatrix S_init *ᵥ w_init ∧
    sys.ctrbSubmatrix S *ᵥ w =
      sys.A ^ τ *ᵥ (sys.ctrbSubmatrix S_init *ᵥ w_init) + sys.ctrbSubmatrix S_tail *ᵥ w_tail ∧
    (sys.respSubmatrix S *ᵥ w = 0 ↔ sys.respSubmatrix S_init *ᵥ w_init = 0 ∧
      sys.obsMatrix τ *ᵥ (sys.ctrbSubmatrix S_init *ᵥ w_init) +
        sys.respSubmatrix S_tail *ᵥ w_tail = 0) := by
  intro S_init S_tail w_init w_tail
  let u_w : ℕ → Fin m → ℝ := fun t ↦
    if ht : t < M + τ then coordExtend (S ⟨t, ht⟩) (fun j ↦ w ⟨⟨t, ht⟩, j⟩) else 0
  have hslice_all : flattenTuple (seqSlice u_w 0 (M + τ)) = tupleExtend S w :=
    flattenTuple_seqSlice_of_eq_coordExtend fun i ↦ by
      have hi_lt : 0 + (i : ℕ) < M + τ := by omega
      simp only [u_w, hi_lt, ↓reduceDIte]; let i' : Fin (M + τ) := ⟨0 + (i : ℕ), hi_lt⟩
      have hi' : i' = i := Fin.ext (Nat.zero_add _)
      change coordExtend (S i') (fun j ↦ w ⟨i', j⟩) = _; rw [hi']
  have hslice_M : flattenTuple (seqSlice u_w 0 M) = tupleExtend S_init w_init :=
    flattenTuple_seqSlice_of_eq_coordExtend fun i ↦ by
      have hi_lt : 0 + (i : ℕ) < M + τ := by omega
      simp only [u_w, hi_lt, ↓reduceDIte]; let i' : Fin (M + τ) := ⟨0 + (i : ℕ), hi_lt⟩
      have hi' : i' = Fin.castAdd τ i := Fin.ext (Nat.zero_add _)
      change coordExtend (S i') (fun j ↦ w ⟨i', j⟩) = _; rw [hi']
  have hslice_tail : flattenTuple (seqSlice u_w M τ) = tupleExtend S_tail w_tail :=
    flattenTuple_seqSlice_of_eq_coordExtend fun k ↦ by
      have hk_lt : M + (k : ℕ) < M + τ := by omega
      simp only [u_w, hk_lt, ↓reduceDIte]; rfl
  have hpad : sys.prefixCtrbPadMatrix M S *ᵥ w = sys.ctrbSubmatrix S_init *ᵥ w_init := by
    ext r; simp only [Matrix.mulVec, dotProduct, prefixCtrbPadMatrix_apply, ctrbSubmatrix_apply,
      Fintype.sum_sigma, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]
    have h2 : ∑ x : Fin τ, ∑ j : S (Fin.natAdd M x),
        (if M + (x : ℕ) < M then (sys.A ^ (M - 1 - (M + (x : ℕ))) * sys.B) r j.1 else 0) *
          w ⟨Fin.natAdd M x, j⟩ = 0 := Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun j _ ↦
      by simp [show ¬ M + (x : ℕ) < M by omega]
    rw [h2, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [i.isLt, w_init]
  have htraj_M : sys.stateTraj 0 u_w M = sys.ctrbSubmatrix S_init *ᵥ w_init := by
    rw [sys.stateTraj_eq_pow_add_ctrbMatrix, Matrix.mulVec_zero, zero_add, hslice_M,
      ← sys.ctrbSubmatrix_mulVec_eq]
  have htraj_all : sys.ctrbSubmatrix S *ᵥ w =
      sys.A ^ τ *ᵥ (sys.ctrbSubmatrix S_init *ᵥ w_init) + sys.ctrbSubmatrix S_tail *ᵥ w_tail := by
    rw [show sys.ctrbSubmatrix S *ᵥ w = sys.stateTraj 0 u_w (M + τ) by
        rw [sys.stateTraj_eq_pow_add_ctrbMatrix, Matrix.mulVec_zero, zero_add, hslice_all,
          ← sys.ctrbSubmatrix_mulVec_eq],
      sys.stateTraj_add 0 u_w M τ, sys.stateTraj_eq_pow_add_ctrbMatrix, htraj_M,
      iterate_seqShift_seqSlice, Nat.zero_add, hslice_tail, ← sys.ctrbSubmatrix_mulVec_eq]
  have hwin_all : flattenTuple (seqSlice (sys.infResponse 0 u_w) 0 (M + τ)) =
      sys.respSubmatrix S *ᵥ w := by
    rw [sys.flattenTuple_seqSlice_infResponse, stateTraj_zero, Matrix.mulVec_zero, zero_add,
      hslice_all, ← sys.respSubmatrix_mulVec_eq]
  have hwin_M : flattenTuple (seqSlice (sys.infResponse 0 u_w) 0 M) =
      sys.respSubmatrix S_init *ᵥ w_init := by
    rw [sys.flattenTuple_seqSlice_infResponse, stateTraj_zero, Matrix.mulVec_zero, zero_add,
      hslice_M, ← sys.respSubmatrix_mulVec_eq]
  have hwin_tail : flattenTuple (seqSlice (sys.infResponse 0 u_w) M τ) =
      sys.obsMatrix τ *ᵥ (sys.ctrbSubmatrix S_init *ᵥ w_init) +
        sys.respSubmatrix S_tail *ᵥ w_tail := by
    rw [sys.flattenTuple_seqSlice_infResponse, htraj_M, hslice_tail, ← sys.respSubmatrix_mulVec_eq]
  refine ⟨hpad, htraj_all, ?_⟩; rw [← hwin_all, ← hwin_M, ← hwin_tail]
  exact ⟨fun h0 ↦ ⟨funext fun ⟨i, j⟩ ↦ by simpa using congrFun h0 (Fin.castAdd τ i, j),
      funext fun ⟨k, j⟩ ↦ by simpa using congrFun h0 (Fin.natAdd M k, j)⟩,
    fun ⟨h0M, h0T⟩ ↦ funext fun ⟨i, j⟩ ↦ Fin.addCases
      (fun a ↦ by simpa using congrFun h0M (a, j))
      (fun b ↦ by simpa using congrFun h0T (b, j)) i⟩
private theorem prefix_add_split_complex (sys : LinearSystem n m p) (M τ : ℕ)
    (S : Fin (M + τ) → Finset (Fin m)) (w : (Σ i : Fin (M + τ), S i) → ℂ) :
    let S_init : Fin M → Finset (Fin m) := fun i ↦ S (Fin.castAdd τ i)
    let S_tail : Fin τ → Finset (Fin m) := fun k ↦ S (Fin.natAdd M k)
    let w_init : (Σ i : Fin M, S_init i) → ℂ := fun q ↦ w ⟨Fin.castAdd τ q.1, q.2⟩
    let w_tail : (Σ k : Fin τ, S_tail k) → ℂ := fun q ↦ w ⟨Fin.natAdd M q.1, q.2⟩
    cMat (sys.prefixCtrbPadMatrix M S) *ᵥ w = cMat (sys.ctrbSubmatrix S_init) *ᵥ w_init ∧
    cMat (sys.ctrbSubmatrix S) *ᵥ w =
      cMat (sys.A ^ τ) *ᵥ (cMat (sys.ctrbSubmatrix S_init) *ᵥ w_init) +
        cMat (sys.ctrbSubmatrix S_tail) *ᵥ w_tail ∧
    (cMat (sys.respSubmatrix S) *ᵥ w = 0 ↔ cMat (sys.respSubmatrix S_init) *ᵥ w_init = 0 ∧
      cMat (sys.obsMatrix τ) *ᵥ (cMat (sys.ctrbSubmatrix S_init) *ᵥ w_init) +
        cMat (sys.respSubmatrix S_tail) *ᵥ w_tail = 0) := by
  intro S_init S_tail w_init w_tail
  obtain ⟨hp_re, hc_re, hr_re⟩ := sys.prefix_add_split_real M τ S (fun q ↦ (w q).re)
  obtain ⟨hp_im, hc_im, hr_im⟩ := sys.prefix_add_split_real M τ S (fun q ↦ (w q).im)
  refine ⟨funext fun r ↦ Complex.ext
      (by rw [cMat, map_ofReal_mulVec_re, cMat, map_ofReal_mulVec_re]; exact congrFun hp_re r)
      (by rw [cMat, map_ofReal_mulVec_im, cMat, map_ofReal_mulVec_im]; exact congrFun hp_im r),
    funext fun r ↦ Complex.ext
      (by simpa only [cMat, Pi.add_apply, Complex.add_re, map_ofReal_mulVec_re] using
        congrFun hc_re r)
      (by simpa only [cMat, Pi.add_apply, Complex.add_im, map_ofReal_mulVec_im] using
        congrFun hc_im r), ?_⟩
  dsimp only [cMat, S_init, S_tail, w_init, w_tail]
  rw [map_ofReal_mulVec_eq_zero_iff, hr_re, hr_im, map_ofReal_mulVec_eq_zero_iff]
  exact ⟨fun ⟨⟨i1, t1⟩, ⟨i2, t2⟩⟩ ↦ ⟨⟨i1, i2⟩, funext fun q ↦ Complex.ext
      (by simpa only [Pi.add_apply, Pi.zero_apply, Complex.add_re, Complex.zero_re,
        map_ofReal_mulVec_re] using congrFun t1 q)
      (by simpa only [Pi.add_apply, Pi.zero_apply, Complex.add_im, Complex.zero_im,
        map_ofReal_mulVec_im] using congrFun t2 q)⟩,
    fun ⟨⟨i1, i2⟩, ht⟩ ↦
      ⟨⟨i1, funext fun q ↦ by simpa only [Pi.add_apply, Pi.zero_apply, Complex.add_re,
          Complex.zero_re, map_ofReal_mulVec_re] using congrArg Complex.re (congrFun ht q)⟩,
      ⟨i2, funext fun q ↦ by simpa only [Pi.add_apply, Pi.zero_apply, Complex.add_im,
          Complex.zero_im, map_ofReal_mulVec_im] using congrArg Complex.im (congrFun ht q)⟩⟩⟩
/-- Unbounded necessity for `reachSpectralMatrix` when `M < N`. -/
theorem reachSpectralMatrix_rank_eq_of_isLeftSparseInvertible (sys : LinearSystem n m p)
    {s : ℕ} (hinv : sys.IsLeftSparseInvertible s) {N M : ℕ} (hMN : M < N)
    (S : Fin N → Finset (Fin m)) (hS : ∀ i, S i ∈ sparseSupports m (2 * s)) (z : ℂ) :
    (sys.reachSpectralMatrix M S z).rank = ∑ i : Fin N, (S i).card := by
  obtain ⟨τ, hτ_pos, rfl⟩ : ∃ τ, 0 < τ ∧ M + τ = N :=
    ⟨N - M, Nat.sub_pos_of_lt hMN, Nat.add_sub_of_le hMN.le⟩
  rw [← (by simp [Fintype.card_sigma] :
    Fintype.card (Σ i : Fin (M + τ), S i) = ∑ i : Fin (M + τ), (S i).card)]
  refine rank_eq_card_of_mulVec_eq_zero _ fun w hw ↦ ?_; rw [sys.reachSpectralMatrix_mulVec] at hw
  have hresp : cMat (sys.respSubmatrix S) *ᵥ w = 0 := funext fun q ↦ congrFun hw (Sum.inl q)
  have hctrb_sub : cMat (sys.ctrbSubmatrix S) *ᵥ w - z • (cMat (sys.prefixCtrbPadMatrix M S) *ᵥ w) =
      0 := funext fun r ↦ congrFun hw (Sum.inr r)
  let S_init : Fin M → Finset (Fin m) := fun i ↦ S (Fin.castAdd τ i)
  let S_tail : Fin τ → Finset (Fin m) := fun k ↦ S (Fin.natAdd M k)
  let w_init : (Σ i : Fin M, S_init i) → ℂ := fun q ↦ w ⟨Fin.castAdd τ q.1, q.2⟩
  let w_tail : (Σ k : Fin τ, S_tail k) → ℂ := fun q ↦ w ⟨Fin.natAdd M q.1, q.2⟩
  obtain ⟨hpad, hc_split, hr_split⟩ := sys.prefix_add_split_complex M τ S w
  obtain ⟨hr_init, hr_tail⟩ := hr_split.mp hresp
  let v : Fin n → ℂ := cMat (sys.ctrbSubmatrix S_init) *ᵥ w_init
  have hdyn_tail : (cMat (sys.A ^ τ) - z • 1) *ᵥ v + cMat (sys.ctrbSubmatrix S_tail) *ᵥ w_tail =
      0 := by
    rw [hpad, hc_split] at hctrb_sub; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext r; have hr := congrFun hctrb_sub r
    simp only [v, w_tail, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hr ⊢; linear_combination hr
  have hr_tail_v : cMat (sys.obsMatrix τ) *ᵥ v + cMat (sys.respSubmatrix S_tail) *ᵥ w_tail = 0 :=
    hr_tail
  by_contra hw_ne; by_cases hv : v = 0
  · by_cases hw_init0 : w_init = 0
    · have hw_tail_ne : w_tail ≠ 0 := fun hwt0 ↦ hw_ne <| funext fun ⟨i, j⟩ ↦
        Fin.addCases (fun a (ja : S (Fin.castAdd τ a)) ↦ congrFun hw_init0 ⟨a, ja⟩)
          (fun b (jb : S (Fin.natAdd M b)) ↦ congrFun hwt0 ⟨b, jb⟩) i j
      rw [hv, Matrix.mulVec_zero, zero_add] at hdyn_tail hr_tail_v
      exact sys.not_isLeftSparseInvertible_of_complex_ctrb_resp_ker hτ_pos (fun _ ↦ hS _)
        hw_tail_ne hdyn_tail hr_tail_v hinv
    · have hM_pos : 0 < M := by
        by_contra! hM0; exact hw_init0 (funext fun ⟨i, _⟩ ↦ Fin.elim0 (Nat.le_zero.mp hM0 ▸ i))
      exact sys.not_isLeftSparseInvertible_of_complex_ctrb_resp_ker hM_pos (fun _ ↦ hS _)
        hw_init0 hv hr_init hinv
  · obtain ⟨c, _, hc_ne⟩ := exists_smul_re_ne_zero hv
    have hmem_TM : (fun r ↦ ((c • v) r).re) ∈ sys.stronglySparseApprox (2 * s) M := by
      rw [sys.stronglySparseApprox_eq_iUnion (2 * s) M, Set.mem_iUnion]
      refine ⟨fun i ↦ ⟨S_init i, hS _⟩, ?_⟩; rw [SetLike.mem_coe, Submodule.mem_map]
      refine ⟨fun q ↦ ((c • w_init) q).re, ?_, ?_⟩
      · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact ((map_ofReal_mulVec_eq_zero_iff _ _).mp
          (by rw [Matrix.mulVec_smul, hr_init, smul_zero])).1
      · ext r; rw [Matrix.mulVecLin_apply, ← map_ofReal_mulVec_re,
          show cMat (sys.ctrbSubmatrix S_init) *ᵥ (c • w_init) = c • v from
            Matrix.mulVec_smul _ c w_init]
    have hdyn_c : (cMat (sys.A ^ τ) - z • 1) *ᵥ (c • v) +
        cMat (sys.ctrbSubmatrix S_tail) *ᵥ (c • w_tail) = 0 := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, hdyn_tail, smul_zero]
    have hout_c : cMat (sys.obsMatrix τ) *ᵥ (c • v) +
        cMat (sys.respSubmatrix S_tail) *ᵥ (c • w_tail) = 0 := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, hr_tail_v, smul_zero]
    have hmem_inter : (fun r ↦ ((c • v) r).re) ∈
        sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s) :=
      ⟨sys.iUnion_stronglySparseApprox_eq (2 * s) ▸ Set.mem_iUnion.mpr ⟨M, hmem_TM⟩,
        sys.mem_weaklySparseUnobsSet_of_complex_cycle hτ_pos (fun _ ↦ hS _) hdyn_c hout_c⟩
    rw [(sys.isLeftSparseInvertible_iff_geom_arrangements s).mp hinv |>.1,
      Set.mem_singleton_iff] at hmem_inter
    exact hc_ne hmem_inter
/-- Basis-free spectral characterization up to horizon `τ_{2s} + c(T(2s) ∩ V(2s))`. -/
theorem isLeftSparseInvertible_iff_reachSpectralMatrix_rank (sys : LinearSystem n m p) (s : ℕ)
    (hT : IsFiniteSubspaceArrangement (sys.stronglySparseReachSet (2 * s))) :
    sys.IsLeftSparseInvertible s ↔
      ∀ N ≤ sys.strongSparseReachIndex (2 * s) +
          arrangementSize (sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s)),
        ∀ M < N, ∀ S : Fin N → Finset (Fin m), (∀ i, S i ∈ sparseSupports m (2 * s)) →
          ∀ z : ℂ, (sys.reachSpectralMatrix M S z).rank = ∑ i : Fin N, (S i).card := by
  constructor
  · intro hinv N _ M hMN S hS z
    exact sys.reachSpectralMatrix_rank_eq_of_isLeftSparseInvertible hinv hMN S hS z
  · intro hrank; rw [sys.isLeftSparseInvertible_iff_geom_arrangements s]
    have hW_fin : IsFiniteSubspaceArrangement
        (sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s)) :=
      hT.inter (sys.isFiniteSubspaceArrangement_weaklySparseUnobsSet (2 * s))
    have h1_le : 1 ≤ arrangementSize
        (sys.stronglySparseReachSet (2 * s) ∩ sys.weaklySparseUnobsSet (2 * s)) :=
      arrangementSize_pos_of_nonempty hW_fin
        ⟨0, sys.zero_mem_stronglySparseReachSet (2 * s), sys.zero_mem_weaklySparseUnobsSet (2 * s)⟩
    by_contra hnot; rcases not_and_or.mp hnot with hW_ne | hDB_ne
    · obtain ⟨W₀, τ, S_cyc, z, v, w_cyc, hW₀_sub, hτ_pos, hτ_le, hS_cyc, hv_ne,
        ⟨v_re, hv_re, v_im, hv_im, hv_eq⟩, hdyn, hout⟩ :=
        sys.exists_invariant_cycle_of_inter_ne_singleton_zero hT hW_ne
      let M := sys.strongSparseReachIndex (2 * s)
      have hW₀_cov : (W₀ : Set (Fin n → ℝ)) ⊆
          ⋃ P : Fin M → {T : Finset (Fin m) // T ∈ sparseSupports m (2 * s)},
            (Submodule.map (sys.ctrbSubmatrix fun i ↦ (P i).1).mulVecLin
              (LinearMap.ker (sys.respSubmatrix fun i ↦ (P i).1).mulVecLin) : Set (Fin n → ℝ)) := by
        rw [← sys.stronglySparseApprox_eq_iUnion (2 * s) M,
          sys.stronglySparseApprox_strongSparseReachIndex hT]; exact hW₀_sub
      obtain ⟨P, hW₀_le⟩ := exists_le_of_subset_iUnion_finite hW₀_cov
      let S_init : Fin M → Finset (Fin m) := fun i ↦ (P i).1
      obtain ⟨wi_re, hwi_re_ker, hwi_re_eq⟩ := Submodule.mem_map.mp (hW₀_le hv_re)
      obtain ⟨wi_im, hwi_im_ker, hwi_im_eq⟩ := Submodule.mem_map.mp (hW₀_le hv_im)
      let w_init : (Σ i : Fin M, S_init i) → ℂ := complexVecMk wi_re wi_im
      have hwi_ctrb : cMat (sys.ctrbSubmatrix S_init) *ᵥ w_init = v := by
        rw [cMat, map_ofReal_mulVec_complexVecMk]
        change complexVecMk ((sys.ctrbSubmatrix S_init).mulVecLin wi_re)
          ((sys.ctrbSubmatrix S_init).mulVecLin wi_im) = v; rw [hwi_re_eq, hwi_im_eq, hv_eq]; rfl
      have hwi_resp : cMat (sys.respSubmatrix S_init) *ᵥ w_init = 0 := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hwi_re_ker hwi_im_ker
        rw [cMat, map_ofReal_mulVec_complexVecMk, hwi_re_ker, hwi_im_ker]; ext; simp [complexVecMk]
      have hwi_ne : w_init ≠ 0 := fun h0 ↦ hv_ne (by rw [← hwi_ctrb, h0, Matrix.mulVec_zero])
      let S : Fin (M + τ) → Finset (Fin m) := Fin.addCases S_init S_cyc
      have hS_l : ∀ a, S (Fin.castAdd τ a) = S_init a := Fin.addCases_left
      have hS_r : ∀ b, S (Fin.natAdd M b) = S_cyc b := Fin.addCases_right
      have hS : ∀ i, S i ∈ sparseSupports m (2 * s) := fun i ↦
        Fin.addCases (fun a ↦ (hS_l a).symm ▸ (P a).2) (fun b ↦ (hS_r b).symm ▸ hS_cyc b) i
      let u_l : ∀ a : Fin M, S (Fin.castAdd τ a) → ℂ := fun a ja ↦ w_init ⟨a, ⟨ja.1, hS_l a ▸ ja.2⟩⟩
      let u_r : ∀ b : Fin τ, S (Fin.natAdd M b) → ℂ := fun b jb ↦ w_cyc ⟨b, ⟨jb.1, hS_r b ▸ jb.2⟩⟩
      let w : (Σ i : Fin (M + τ), S i) → ℂ :=
        fun q ↦ Fin.addCases (motive := fun x ↦ S x → ℂ) u_l u_r q.1 q.2
      have hw_ne : w ≠ 0 := by
        obtain ⟨q₀, hq₀⟩ := Function.ne_iff.mp hwi_ne; intro hw0
        let j₀ : S (Fin.castAdd τ q₀.1) := ⟨q₀.2.1, (hS_l q₀.1).symm ▸ q₀.2.2⟩
        have hval := congrArg (fun f : (Σ i, S i) → ℂ ↦ f ⟨Fin.castAdd τ q₀.1, j₀⟩) hw0
        exact hq₀ ((congrFun (Fin.addCases_left (motive := fun x ↦ S x → ℂ)
          (left := u_l) (right := u_r) q₀.1) j₀).symm.trans hval)
      obtain ⟨hpad, hc_split, hr_split⟩ := sys.prefix_add_split_complex M τ S w
      have hcongr : ∀ {L : ℕ} {S₁ S₂ : Fin L → Finset (Fin m)} (h : S₁ = S₂)
          {w₁ : (Σ i, S₁ i) → ℂ} {w₂ : (Σ i, S₂ i) → ℂ},
          (∀ i j h₁ h₂, w₁ ⟨i, ⟨j, h₁⟩⟩ = w₂ ⟨i, ⟨j, h₂⟩⟩) →
          cMat (sys.ctrbSubmatrix S₁) *ᵥ w₁ = cMat (sys.ctrbSubmatrix S₂) *ᵥ w₂ ∧
          cMat (sys.respSubmatrix S₁) *ᵥ w₁ = cMat (sys.respSubmatrix S₂) *ᵥ w₂ := by
        intro L S₁ S₂ h w₁ w₂ hw; subst h
        rw [show w₁ = w₂ from funext fun ⟨i, j, hj⟩ ↦ hw i j hj hj]; exact ⟨rfl, rfl⟩
      obtain ⟨hinit_ctrb, hinit_resp⟩ := hcongr (funext hS_l)
        (w₁ := fun q ↦ w ⟨Fin.castAdd τ q.1, q.2⟩) (w₂ := w_init) fun i j h₁ _ ↦
        congrFun (Fin.addCases_left (motive := fun x ↦ S x → ℂ)
          (left := u_l) (right := u_r) i) ⟨j, h₁⟩
      obtain ⟨htail_ctrb, htail_resp⟩ := hcongr (funext hS_r)
        (w₁ := fun q ↦ w ⟨Fin.natAdd M q.1, q.2⟩) (w₂ := w_cyc) fun k j h₁ _ ↦
        congrFun (Fin.addCases_right (motive := fun x ↦ S x → ℂ)
          (left := u_l) (right := u_r) k) ⟨j, h₁⟩
      rw [hwi_ctrb] at hinit_ctrb; rw [hwi_resp] at hinit_resp
      have hw_resp : cMat (sys.respSubmatrix S) *ᵥ w = 0 :=
        hr_split.mpr ⟨hinit_resp, by rw [hinit_ctrb, htail_resp, hout]⟩
      have hw_ctrb : cMat (sys.ctrbSubmatrix S) *ᵥ w -
          z • (cMat (sys.prefixCtrbPadMatrix M S) *ᵥ w) = 0 := by
        rw [hc_split, hpad, hinit_ctrb, htail_ctrb]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hdyn
        ext r; have hr := congrFun hdyn r
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hr ⊢; linear_combination hr
      have hlt := rank_lt_of_ker_ne_zero (sys.reachSpectralMatrix M S z) hw_ne
        (by rw [sys.reachSpectralMatrix_mulVec, hw_resp, hw_ctrb]; ext (_ | _) <;> rfl)
      rw [Fintype.card_sigma] at hlt; simp only [Fintype.card_coe] at hlt
      exact hlt.ne (hrank (M + τ) (Nat.add_le_add_left hτ_le M) M (by omega) S hS z)
    · push Not at hDB_ne; obtain ⟨S₀, hS₀, hker_ne⟩ := hDB_ne
      obtain ⟨w, hw_ne, hctrb_w, hresp_w⟩ := sys.exists_fin1_complex_ker_of_DB_ker hker_ne
      let S : Fin 1 → Finset (Fin m) := fun _ ↦ S₀
      have hpad0 : cMat (sys.prefixCtrbPadMatrix 0 S) *ᵥ w = 0 := by
        ext r; simp [Matrix.mulVec, dotProduct]
      have hlt := rank_lt_of_ker_ne_zero (sys.reachSpectralMatrix 0 S 0) hw_ne
        (by rw [sys.reachSpectralMatrix_mulVec, hresp_w, hctrb_w, hpad0, smul_zero, sub_zero]
            ext (_ | _) <;> rfl)
      rw [Fintype.card_sigma] at hlt; simp only [Fintype.card_coe] at hlt
      exact hlt.ne (hrank 1 (by omega) 0 Nat.one_pos S (fun _ ↦ hS₀) 0)
end LinearSystem

/-! ### Counterexamples for period positivity and intersection arrangement bounds -/
private theorem unitDelayCounterexample_B : unitDelayCounterexample.B = 1 := rfl
private theorem unitDelayCounterexample_D : unitDelayCounterexample.D = 0 := rfl
private theorem unitDelayCounterexample_stronglySparseReachSet :
    unitDelayCounterexample.stronglySparseReachSet (2 * 1) =
      ((⊤ : Submodule ℝ (Fin 1 → ℝ)) : Set (Fin 1 → ℝ)) := by
  ext x; simp only [SetLike.mem_coe, Submodule.mem_top, iff_true]
  have hsp : x ∈ sparseVectors 1 (2 * 1) := by
    rw [sparseVectors_of_le (by omega)]; exact Set.mem_univ x
  refine ⟨fun _ ↦ x, fun _ ↦ hsp, 1, ?_, ?_⟩
  · ext ⟨i, j⟩; fin_cases i; fin_cases j
    simp [Matrix.mulVec, dotProduct, unitDelayCounterexample_D]
  · ext r; fin_cases r
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, unitDelayCounterexample_B]
/-- At `τ = 0`, `z = 1`, `unitDelayCounterexample` witnesses necessity of `0 < τ`. -/
theorem counterexample_spectral_tau_zero :
    let V : Unit → Submodule ℝ (Fin 1 → ℝ) := fun _ ↦ ⊤
    let Ψ : ∀ u : Unit, Module.Basis (Fin 1) ℝ (V u) :=
      fun _ ↦ (Pi.basisFun ℝ (Fin 1)).map (LinearEquiv.ofTop ⊤ rfl).symm
    unitDelayCounterexample.IsLeftSparseInvertible 1 ∧
    unitDelayCounterexample.stronglySparseReachSet (2 * 1) = ⋃ u : Unit, (V u : Set (Fin 1 → ℝ)) ∧
    0 ≤ arrangementSize (unitDelayCounterexample.stronglySparseReachSet (2 * 1)) ∧
    (unitDelayCounterexample.basisSpectralMatrix (Ψ ()) Fin.elim0 (1 : ℂ)).rank ≠
      Module.finrank ℝ (V ()) + ∑ k : Fin 0, ((Fin.elim0 : Fin 0 → Finset (Fin 1)) k).card := by
  intro V Ψ; refine ⟨unitDelayCounterexample_isLeftSparseInvertible, ?_, Nat.zero_le _, ?_⟩
  · rw [unitDelayCounterexample_stronglySparseReachSet]; ext x; simp [V]
  · have hmat0 : unitDelayCounterexample.basisSpectralMatrix (Ψ ()) Fin.elim0 (1 : ℂ) = 0 := by
      ext (_ | q) (_ | q') <;> first
        | exact Fin.elim0 q.1 | exact Fin.elim0 q'.1 | simp [LinearSystem.basisSpectralMatrix_def]
    rw [hmat0, Matrix.rank_zero, (LinearEquiv.ofTop (⊤ : Submodule ℝ (Fin 1 → ℝ)) rfl).finrank_eq,
      Module.finrank_fin_fun]; simp
/-- `2`-state, `6`-input, `4`-output system with `c(T(2)) = 1`, `τ_2 = 1`, `c(T(2) ∩ V(2)) = 2`. -/
def periodTwoSpectralCounterexample : LinearSystem 2 6 4 where
  A := Matrix.of ![![0, 1], ![1, 0]]
  B := Matrix.of ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0]]
  C := Matrix.of ![![1, 0], ![1, 0], ![0, 1], ![0, 1]]
  D := Matrix.of ![![0, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, -1]]
local notation "Σ₂" => periodTwoSpectralCounterexample
private theorem periodTwo_not_isLeftSparseInvertible : ¬ Σ₂.IsLeftSparseInvertible 1 := by
  rw [Σ₂.isLeftSparseInvertible_iff_zeroResponse_eq_zero]; push Not
  let w : ℕ → Fin 6 → ℝ := fun k ↦ if k = 0 then ![1, 0, 0, 0, 0, 0]
    else if k % 2 = 1 then ![0, 0, 1, 1, 0, 0] else ![0, 0, 0, 0, 1, 1]
  have hw_sp : w ∈ sparseInputSeqs 6 (2 * 1) := fun k ↦ by
    rw [mem_sparseVectors_iff]; by_cases hk0 : k = 0
    · refine ⟨{0}, by decide, mem_coordSubspace_iff.mpr fun j hj ↦ ?_⟩
      fin_cases j <;> simp [w, hk0] at hj ⊢
    · by_cases hk1 : k % 2 = 1
      · refine ⟨{2, 3}, by decide, mem_coordSubspace_iff.mpr fun j hj ↦ ?_⟩
        fin_cases j <;> simp [w, hk0, hk1] at hj ⊢
      · refine ⟨{4, 5}, by decide, mem_coordSubspace_iff.mpr fun j hj ↦ ?_⟩
        fin_cases j <;> simp [w, hk0, hk1] at hj ⊢
  have htraj : ∀ k > 0, Σ₂.stateTraj 0 w k = if k % 2 = 1 then ![1, 0] else ![0, 1] := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · ext r; fin_cases r <;> simp [periodTwoSpectralCounterexample, w]
      · rw [LinearSystem.stateTraj_succ, ih hk_pos]; have hkn0 : k ≠ 0 := by omega
        by_cases hk1 : k % 2 = 1
        · have hk2 : (k + 1) % 2 = 0 := by omega
          ext r; fin_cases r <;> simp [periodTwoSpectralCounterexample, w, hkn0, hk1, hk2]
        · have hk2 : (k + 1) % 2 = 1 := by omega
          ext r; fin_cases r <;> simp [periodTwoSpectralCounterexample, w, hkn0, hk1, hk2]
  have hzw : Σ₂.zeroResponse w = 0 := by
    ext k j; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · fin_cases j <;> simp [periodTwoSpectralCounterexample, w]
    · have hkn0 : k ≠ 0 := by omega
      rw [LinearSystem.zeroResponse_apply, htraj k hk_pos]; by_cases hk1 : k % 2 = 1 <;>
        fin_cases j <;> simp [periodTwoSpectralCounterexample, w, hkn0, hk1]
  exact ⟨w, hw_sp, hzw, fun h0 ↦ by simpa [w] using congrFun (congrFun h0 0) 0⟩
private theorem periodTwo_approx_one_eq_univ : Σ₂.stronglySparseApprox (2 * 1) 1 = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true, LinearSystem.stronglySparseApprox_one]
  let u₀ : Fin 6 → ℝ := ![x 0, x 1, 0, 0, 0, 0]
  have hu₀ : u₀ ∈ sparseVectors 6 (2 * 1) := by
    rw [mem_sparseVectors_iff]; refine ⟨{0, 1}, by decide, mem_coordSubspace_iff.mpr fun j hj ↦ ?_⟩
    fin_cases j <;> simp [u₀] at hj ⊢
  exact ⟨u₀, ⟨by ext j; fin_cases j <;> simp [periodTwoSpectralCounterexample, u₀], hu₀⟩,
    by ext r; fin_cases r <;> simp [periodTwoSpectralCounterexample, u₀]⟩
private theorem periodTwo_reachSet_and_index :
    Σ₂.stronglySparseReachSet (2 * 1) = Set.univ ∧
    IsFiniteSubspaceArrangement (Σ₂.stronglySparseReachSet (2 * 1)) ∧
    arrangementSize (Σ₂.stronglySparseReachSet (2 * 1)) = 1 ∧
    Σ₂.strongSparseReachIndex (2 * 1) = 1 := by
  have hT_univ := Set.eq_univ_of_univ_subset <| periodTwo_approx_one_eq_univ ▸
    (Σ₂.iUnion_stronglySparseApprox_eq (2 * 1) ▸ Set.subset_iUnion _ 1 :
      Σ₂.stronglySparseApprox (2 * 1) 1 ⊆ Σ₂.stronglySparseReachSet (2 * 1))
  have hfin : IsFiniteSubspaceArrangement (Σ₂.stronglySparseReachSet (2 * 1)) :=
    hT_univ.symm ▸ isFiniteSubspaceArrangement_univ
  have hsize : arrangementSize (Σ₂.stronglySparseReachSet (2 * 1)) = 1 :=
    hT_univ.symm ▸ arrangementSize_univ
  have hle1 := Σ₂.strongSparseReachIndex_le <| Set.Subset.antisymm
    (Σ₂.monotone_stronglySparseApprox (2 * 1) (Nat.le_succ 1))
    (periodTwo_approx_one_eq_univ ▸ Set.subset_univ _)
  have hne0 : Σ₂.strongSparseReachIndex (2 * 1) ≠ 0 := fun h0 ↦ by
    have heq := Σ₂.stronglySparseApprox_strongSparseReachIndex hfin
    rw [h0, LinearSystem.stronglySparseApprox_zero, hT_univ] at heq
    have hmem : (![1, 0] : Fin 2 → ℝ) ∈ ({0} : Set (Fin 2 → ℝ)) := heq ▸ Set.mem_univ _
    simpa using congrFun (Set.mem_singleton_iff.mp hmem) 0
  exact ⟨hT_univ, hfin, hsize, by omega⟩
private theorem periodTwo_oneStep_ker_trivial {S₀ : Finset (Fin 6)} (hS₀ : S₀ ∈ sparseSupports 6 2)
    (z : ℂ) {x : Fin 2 → ℂ} {w : S₀ → ℂ}
    (hdyn : (cMat Σ₂.A - z • 1) *ᵥ x + cMat (colSubmatrix Σ₂.B S₀) *ᵥ w = 0)
    (hout : cMat Σ₂.C *ᵥ x + cMat (colSubmatrix Σ₂.D S₀) *ᵥ w = 0) : x = 0 ∧ w = 0 := by
  let u : Fin 6 → ℂ := fun j ↦ if hj : j ∈ S₀ then w ⟨j, hj⟩ else 0
  have hcol_u : ∀ {r : ℕ} (M : Matrix (Fin r) (Fin 6) ℝ),
      cMat (colSubmatrix M S₀) *ᵥ w = cMat M *ᵥ u := fun M ↦ by
    ext i; simp only [cMat, Matrix.mulVec, dotProduct, colSubmatrix_apply, Matrix.map_apply, u]
    have hsub := Finset.sum_subset (Finset.subset_univ S₀)
      (f := fun j : Fin 6 ↦ Complex.ofReal (M i j) * if hj : j ∈ S₀ then w ⟨j, hj⟩ else 0)
      (fun j _ hj ↦ by simp [hj])
    rw [← hsub, ← Finset.sum_attach S₀]; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [hcol_u] at hdyn hout
  have hu2 : u 2 = x 0 := by
    have h := congrFun hout 0; simp [cMat, periodTwoSpectralCounterexample, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] at h; linear_combination -h
  have hu3 : u 3 = x 0 := by
    have h := congrFun hout 1; simp [cMat, periodTwoSpectralCounterexample, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] at h; linear_combination -h
  have hu4 : u 4 = x 1 := by
    have h := congrFun hout 2; simp [cMat, periodTwoSpectralCounterexample, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] at h; linear_combination -h
  have hu5 : u 5 = x 1 := by
    have h := congrFun hout 3; simp [cMat, periodTwoSpectralCounterexample, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] at h; linear_combination -h
  have hdyn0 : (x 1 - z * x 0) + u 0 = 0 := by
    have h := congrFun hdyn 0; simp [cMat, periodTwoSpectralCounterexample, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] at h; linear_combination h
  have hdyn1 : (x 0 - z * x 1) + u 1 = 0 := by
    have h := congrFun hdyn 1; simp [cMat, periodTwoSpectralCounterexample, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.sum_univ_six] at h; linear_combination h
  have hcard : S₀.card ≤ 2 := mem_sparseSupports_iff.mp hS₀
  have hmem : ∀ j : Fin 6, u j ≠ 0 → j ∈ S₀ := fun j hj ↦ by
    by_contra hnot; exact hj (by simp [u, hnot])
  have hpair_eq : ∀ {a b : Fin 6}, a ≠ b → u a ≠ 0 → u b ≠ 0 → ({a, b} : Finset (Fin 6)) = S₀ := by
    intro a b hab ha hb
    have hsub : ({a, b} : Finset (Fin 6)) ⊆ S₀ := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjb
      · exact hmem _ ha
      · rw [Finset.mem_singleton.mp hjb]; exact hmem _ hb
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab]; exact hcard)
  have hx0 : x 0 = 0 := by
    by_contra hx0_ne
    have hS_eq := hpair_eq (a := 2) (b := 3) (by decide) (hu2.symm ▸ hx0_ne) (hu3.symm ▸ hx0_ne)
    have hx1_0 : x 1 = 0 := by rw [← hu4]; simp [u, ← hS_eq]
    have hu1_0 : u 1 = 0 := by simp [u, ← hS_eq]
    rw [hx1_0, hu1_0, mul_zero, sub_zero, add_zero] at hdyn1; exact hx0_ne hdyn1
  have hx1 : x 1 = 0 := by
    by_contra hx1_ne
    have hS_eq := hpair_eq (a := 4) (b := 5) (by decide) (hu4.symm ▸ hx1_ne) (hu5.symm ▸ hx1_ne)
    have hu0_0 : u 0 = 0 := by simp [u, ← hS_eq]
    rw [hx0, hu0_0, mul_zero, sub_zero, add_zero] at hdyn0; exact hx1_ne hdyn0
  have hu0 : u 0 = 0 := by rw [hx0, hx1] at hdyn0; linear_combination hdyn0
  have hu1 : u 1 = 0 := by rw [hx0, hx1] at hdyn1; linear_combination hdyn1
  refine ⟨by ext r; fin_cases r <;> simp [hx0, hx1], funext fun ⟨j, hj⟩ ↦ ?_⟩
  have huj : u j = 0 := by fin_cases j <;> simp [hu0, hu1, hu2, hu3, hu4, hu5, hx0, hx1]
  simpa [u, hj] using huj
/-- `periodTwoSpectralCounterexample` refutes the period bound `τ ≤ c(T(2s))`. -/
theorem counterexample_spectral_bound_cT :
    let V : Unit → Submodule ℝ (Fin 2 → ℝ) := fun _ ↦ ⊤
    let Ψ : ∀ u : Unit, Module.Basis (Fin 2) ℝ (V u) :=
      fun _ ↦ (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.ofTop ⊤ rfl).symm
    ¬ periodTwoSpectralCounterexample.IsLeftSparseInvertible 1 ∧
    periodTwoSpectralCounterexample.stronglySparseReachSet (2 * 1) =
      ⋃ u : Unit, (V u : Set (Fin 2 → ℝ)) ∧
    arrangementSize (periodTwoSpectralCounterexample.stronglySparseReachSet (2 * 1)) = 1 ∧
    ∀ (i : Unit) (τ : ℕ), 0 < τ →
      τ ≤ arrangementSize (periodTwoSpectralCounterexample.stronglySparseReachSet (2 * 1)) →
      ∀ S : Fin τ → Finset (Fin 6), (∀ k, S k ∈ sparseSupports 6 (2 * 1)) →
        ∀ z : ℂ, (periodTwoSpectralCounterexample.basisSpectralMatrix (Ψ i) S z).rank =
          Module.finrank ℝ (V i) + ∑ k : Fin τ, (S k).card := by
  intro V Ψ; obtain ⟨hT_univ, _, hsize, _⟩ := periodTwo_reachSet_and_index
  refine ⟨periodTwo_not_isLeftSparseInvertible, by ext x; simp [hT_univ, V], hsize, ?_⟩
  intro ⟨⟩ τ hτ hle S hS z; obtain rfl : τ = 1 := by omega
  rw [← (by rw [Fintype.card_sum, ← Module.finrank_eq_card_basis (Ψ ()), Fintype.card_sigma]; simp :
    Fintype.card (Fin 2 ⊕ (Σ k : Fin 1, S k)) = Module.finrank ℝ (V ()) + ∑ k : Fin 1, (S k).card)]
  refine rank_eq_card_of_mulVec_eq_zero _ fun u hu ↦ ?_
  let ξ : Fin 2 → ℂ := u ∘ Sum.inl; let w : (Σ k : Fin 1, S k) → ℂ := u ∘ Sum.inr
  have hu_eq : u = Sum.elim ξ w := by ext (_ | _) <;> rfl
  rw [hu_eq, Σ₂.basisSpectralMatrix_mulVec] at hu
  have hΨ_id : cMat (basisMatrix (Ψ ())) *ᵥ ξ = ξ := by
    ext r; fin_cases r <;> simp [cMat, Matrix.mulVec, dotProduct, basisMatrix_apply, Ψ]
  obtain ⟨hB, hD, hC⟩ := Σ₂.fin1_submatrix_mulVec_eq S w ξ
  have hdyn : (cMat Σ₂.A - z • 1) *ᵥ ξ + cMat (colSubmatrix Σ₂.B (S 0)) *ᵥ
      (fun j ↦ w ⟨0, j⟩) = 0 := by
    ext r; have hr := congrFun hu (Sum.inl r); rwa [hΨ_id, pow_one, hB] at hr
  have hout : cMat Σ₂.C *ᵥ ξ + cMat (colSubmatrix Σ₂.D (S 0)) *ᵥ (fun j ↦ w ⟨0, j⟩) = 0 := by
    ext j; have hj := congrFun hu (Sum.inr (0, j)); rw [hΨ_id] at hj
    change (cMat (Σ₂.obsMatrix 1) *ᵥ ξ) (0, j) + (cMat (Σ₂.respSubmatrix S) *ᵥ w) (0, j) =
      0 at hj; rwa [hC j, hD j] at hj
  obtain ⟨hξ0, hw₀0⟩ := periodTwo_oneStep_ker_trivial (hS 0) z hdyn hout
  have hw0 : w = 0 := by ext ⟨k, j⟩; cases Subsingleton.elim k 0; exact congrFun hw₀0 j
  simp [hu_eq, hξ0, hw0]
/-- `periodTwoSpectralCounterexample` refutes the horizon bound `N ≤ τ_{2s} + c(T(2s))`. -/
theorem counterexample_cor3_bound_cT :
    IsFiniteSubspaceArrangement (periodTwoSpectralCounterexample.stronglySparseReachSet (2 * 1)) ∧
    periodTwoSpectralCounterexample.strongSparseReachIndex (2 * 1) = 1 ∧
    arrangementSize (periodTwoSpectralCounterexample.stronglySparseReachSet (2 * 1)) = 1 ∧
    ¬ periodTwoSpectralCounterexample.IsLeftSparseInvertible 1 ∧
    ∀ N ≤ periodTwoSpectralCounterexample.strongSparseReachIndex (2 * 1) +
        arrangementSize (periodTwoSpectralCounterexample.stronglySparseReachSet (2 * 1)),
      ∀ M < N, ∀ S : Fin N → Finset (Fin 6), (∀ i, S i ∈ sparseSupports 6 (2 * 1)) →
        ∀ z : ℂ, (periodTwoSpectralCounterexample.reachSpectralMatrix M S z).rank =
          ∑ i : Fin N, (S i).card := by
  obtain ⟨_, hfin, hsize, hidx⟩ := periodTwo_reachSet_and_index
  refine ⟨hfin, hidx, hsize, periodTwo_not_isLeftSparseInvertible, ?_⟩
  rw [hidx, hsize]; intro N hN M hMN S hS z
  rw [← (by simp [Fintype.card_sigma] : Fintype.card (Σ i : Fin N, S i) = ∑ i : Fin N, (S i).card)]
  refine rank_eq_card_of_mulVec_eq_zero _ fun w hw ↦ ?_; rw [Σ₂.reachSpectralMatrix_mulVec] at hw
  have hresp : cMat (Σ₂.respSubmatrix S) *ᵥ w = 0 := funext fun q ↦ congrFun hw (Sum.inl q)
  have hctrb_sub : cMat (Σ₂.ctrbSubmatrix S) *ᵥ w - z • (cMat (Σ₂.prefixCtrbPadMatrix M S) *ᵥ w) =
      0 := funext fun r ↦ congrFun hw (Sum.inr r)
  have hBD_zero : ∀ {S₀ : Finset (Fin 6)}, S₀ ∈ sparseSupports 6 2 → ∀ w₀ : S₀ → ℂ,
      cMat (colSubmatrix Σ₂.B S₀) *ᵥ w₀ = 0 → cMat (colSubmatrix Σ₂.D S₀) *ᵥ w₀ = 0 → w₀ = 0 :=
    fun hS₀ w₀ hB0 hD0 ↦ (periodTwo_oneStep_ker_trivial hS₀ (0 : ℂ) (x := 0)
      (by rw [Matrix.mulVec_zero, zero_add]; exact hB0)
      (by rw [Matrix.mulVec_zero, zero_add]; exact hD0)).2
  have hpad0_eq : ∀ {L : ℕ} (S' : Fin L → Finset (Fin 6)) (w' : (Σ i, S' i) → ℂ),
      cMat (Σ₂.prefixCtrbPadMatrix 0 S') *ᵥ w' = 0 :=
    fun _ _ ↦ by ext; simp [Matrix.mulVec, dotProduct]
  rcases (show N = 1 ∨ N = 2 by omega) with rfl | rfl
  · obtain rfl : M = 0 := by omega
    rw [hpad0_eq S w, smul_zero, sub_zero] at hctrb_sub
    obtain ⟨hB, hD, _⟩ := Σ₂.fin1_submatrix_mulVec_eq S w 0
    have hw₀0 := hBD_zero (hS 0) (fun j ↦ w ⟨0, j⟩) (hB ▸ hctrb_sub)
      (funext fun j ↦ (hD j).symm.trans (congrFun hresp (0, j)))
    ext ⟨k, j⟩; cases Subsingleton.elim k 0; exact congrFun hw₀0 j
  · obtain ⟨hpad1, hc_split, hr_split⟩ := Σ₂.prefix_add_split_complex 1 1 S w
    obtain ⟨hr_init, hr_tail⟩ := hr_split.mp hresp
    let S₀f : Fin 1 → Finset (Fin 6) := fun i ↦ S (Fin.castAdd 1 i)
    let S₁f : Fin 1 → Finset (Fin 6) := fun k ↦ S (Fin.natAdd 1 k)
    let w_i : (Σ i : Fin 1, S₀f i) → ℂ := fun q ↦ w ⟨Fin.castAdd 1 q.1, q.2⟩
    let w_t : (Σ k : Fin 1, S₁f k) → ℂ := fun q ↦ w ⟨Fin.natAdd 1 q.1, q.2⟩
    let x : Fin 2 → ℂ := cMat (Σ₂.ctrbSubmatrix S₀f) *ᵥ w_i
    obtain ⟨hB0, hD0, _⟩ := Σ₂.fin1_submatrix_mulVec_eq S₀f w_i 0
    obtain ⟨hB1, hD1, hC1⟩ := Σ₂.fin1_submatrix_mulVec_eq S₁f w_t x
    let zeff : ℂ := if M = 0 then 0 else z
    have hpad_eff : z • (cMat (Σ₂.prefixCtrbPadMatrix M S) *ᵥ w) = zeff • x := by
      rcases (show M = 0 ∨ M = 1 by omega) with rfl | rfl
      · simp [hpad0_eq S w, zeff]
      · simp [hpad1, zeff, x, S₀f, w_i]
    rw [hpad_eff, hc_split, pow_one] at hctrb_sub
    have hdyn1 : (cMat Σ₂.A - zeff • 1) *ᵥ x +
        cMat (colSubmatrix Σ₂.B (S₁f 0)) *ᵥ (fun j ↦ w_t ⟨0, j⟩) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]; ext r
      have hr := congrFun hctrb_sub r
      change ((cMat Σ₂.A *ᵥ x) r + (cMat (Σ₂.ctrbSubmatrix S₁f) *ᵥ w_t) r) - (zeff • x) r =
        0 at hr; rw [hB1] at hr; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hr ⊢
      linear_combination hr
    have hout1 : cMat Σ₂.C *ᵥ x + cMat (colSubmatrix Σ₂.D (S₁f 0)) *ᵥ (fun j ↦ w_t ⟨0, j⟩) = 0 := by
      ext j; have hj := congrFun hr_tail (0, j)
      change (cMat (Σ₂.obsMatrix 1) *ᵥ x) (0, j) + (cMat (Σ₂.respSubmatrix S₁f) *ᵥ w_t) (0, j) =
        0 at hj; rwa [hC1 j, hD1 j] at hj
    obtain ⟨hx0, hw₁0⟩ := periodTwo_oneStep_ker_trivial (hS _) zeff hdyn1 hout1
    have hw₀0 := hBD_zero (hS _) (fun j ↦ w_i ⟨0, j⟩) (hB0 ▸ hx0)
      (funext fun j ↦ (hD0 j).symm.trans (congrFun hr_init (0, j)))
    ext ⟨k, j⟩; fin_cases k
    · exact congrFun hw₀0 j
    · exact congrFun hw₁0 j

end Papers.arxiv_2403_20294
