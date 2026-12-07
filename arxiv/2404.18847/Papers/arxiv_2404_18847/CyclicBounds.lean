module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gonzalez Avella, Jakub Czartowski,
   Dardo Goyeneche, Karol Życzkowski, "Cyclic measurements and simplified quantum state
   tomography", arXiv:2404.18847 (v4), https://arxiv.org/abs/2404.18847, DOI:
   https://doi.org/10.22331/q-2025-06-04-1763. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18847.Defs
public import Papers.arxiv_2404_18847.SimplexMoments
public import Papers.arxiv_2404_18847.WelchBound

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Cyclic Design Degree Bounds, Qubit Upgrade, and Open Conjectures

This module formalizes the structural decoherence theorems, general degree bound $t \le 3$,
qubit $2 \to 3$ cyclic design upgrade, and open conjectures from Section 3.1 and Appendices A and D
of Gonzalez Avella, Czartowski, Goyeneche, and Życzkowski, *"Cyclic measurements and simplified
quantum state tomography"* (`arXiv:2404.18847v4`):

1. **Decoherence necessity and no-go criterion** (Observation 11, Corollary 12, Theorem 13):
   `IsComplexProjectiveDesign.isSimplexDesign_decohereEnsemble`,
   `not_isComplexProjectiveDesign_of_not_isSimplexDesign_decohere`, and
   `IsCyclicDesign.isSimplexDesign_eigenbasis_decohere`.
2. **Spectral decomposition and general degree bound $t \le 3$** (Theorem 15, Appendix D):
   `exists_unitary_diagonal_of_mem_unitaryGroup`, `not_isCyclicDesign_of_gt_three`, and
   `appendixD_symmetry_system_unique_zero`.
3. **Qubit $2$-to-$3$ cyclic design upgrade and Appendix A Bloch-cone family** (Theorem 14,
   Appendix A): `framePotential_three_eq_of_unitary_two`, `isCyclicDesign_three_of_two_dim_two`,
   `not_isCyclicDesign_four_dim_two`, `qubitConeBasis`, `qubitConeUnitary`,
   `framePotential_three_qubitConeUnitary`, and `isCyclicDesign_three_qubitConeUnitary_iff`.
4. **Open conjectures and logical implication** (Conjectures 16, 17, 21, and Appendix D
   Conjecture 28): `NoSimplexThreeDesignConjecture`, `CyclicDesignDegreeLeTwoConjecture`,
   `CyclicTwoDesignAllDimConjecture`, `SimplexDesignCardLowerBoundConjecture`, and
   `noSimplexThreeDesignConjecture_implies_cyclic_deg_le_two`.

## Main declarations

In `Papers.arxiv_2404_18847`:
- `IsComplexProjectiveDesign.isSimplexDesign_decohereEnsemble`,
  `not_isComplexProjectiveDesign_of_not_isSimplexDesign_decohere`,
  `IsCyclicDesign.isSimplexDesign_eigenbasis_decohere`.
- `exists_unitary_diagonal_of_mem_unitaryGroup`, `not_isCyclicDesign_of_gt_three`,
  `appendixD_symmetry_system_unique_zero`.
- `framePotential_three_eq_of_unitary_two`, `isCyclicDesign_three_of_two_dim_two`,
  `not_isCyclicDesign_four_dim_two`, `qubitConeBasis`, `qubitConeUnitary`,
  `framePotential_three_qubitConeUnitary`, `isCyclicDesign_three_qubitConeUnitary_iff`.
- `NoSimplexThreeDesignConjecture`, `CyclicDesignDegreeLeTwoConjecture`,
  `CyclicTwoDesignAllDimConjecture`, `SimplexDesignCardLowerBoundConjecture`,
  `noSimplexThreeDesignConjecture_implies_cyclic_deg_le_two`.

## Source correspondence

Corresponds to `Paper.tex` (`arXiv:2404.18847v4`), Section 3.1
(Observation 11, Corollary 12, Theorems 13–15, Conjectures 16, 17, 21), Appendix A, and
Appendix D (`\label{app:rank_M_matrix}`, Conjecture 28).

## Formalization Notes

None for the statements in this module (the Appendix D Eq. (D5) coefficient discrepancy is
documented and witnessed in `Papers.arxiv_2404_18847.SimplexMoments`, and
`appendixD_symmetry_system_unique_zero` uses the corrected coefficient).
-/

public section

open scoped InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2404_18847

private lemma mul_star_self_c (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma star_mul_self_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_c]

private lemma inner_eq_sum_star_c {d : ℕ} (φ ψ : EuclideanSpace ℂ (Fin d)) :
    ⟪φ, ψ⟫_ℂ = ∑ α : Fin d, star (φ α) * ψ α := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [RCLike.inner_apply, Complex.star_def, mul_comm]

private lemma one_le_dim_of_design {d t : ℕ} {ι : Type*} {s : Finset ι}
    {ψ : ι → EuclideanSpace ℂ (Fin d)} (hψ : IsComplexProjectiveDesign d t s ψ) : 1 ≤ d := by
  have hψ' := (isComplexProjectiveDesign_iff d t s ψ).mp hψ
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨i, hi⟩ := hψ'.1
    have h1 := hψ'.2.1 i hi
    have h0 : ψ i = 0 := by ext α; exact Fin.elim0 α
    rw [h0, norm_zero] at h1
    exact absurd h1 zero_ne_one
  · exact hd

private lemma unitary_of_orthonormal {d : ℕ} {b : Fin d → EuclideanSpace ℂ (Fin d)}
    (hb : Orthonormal ℂ b) :
    (Matrix.of fun γ β ↦ b β γ) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun γ β ↦ b β γ
  change B ∈ Matrix.unitaryGroup (Fin d) ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext α β
  have hinner : ⟪b α, b β⟫_ℂ = (Bᴴ * B) α β := by
    rw [inner_eq_sum_star_c]; simp [B, Matrix.mul_apply]
  rw [← hinner, orthonormal_iff_ite.mp hb α β, Matrix.one_apply]

private lemma conjTranspose_mem_unitaryGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : Uᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
  exact hU

/-! ### 1. Decoherence Necessity and No-Go Criterion (Observation 11, Corollary 12, Theorem 13) -/

section DecoherenceAndCyclicNecessary

private def finCast {a b : ℕ} (h : a = b) (x : Fin a) : Fin b := cast (congrArg Fin h) x

private lemma finCast_heq {a b : ℕ} (h : a = b) (x : Fin a) : finCast h x ≍ x :=
  cast_heq (congrArg Fin h) x

private lemma sigma_perm_symm_fst {d : ℕ} {κ : Fin d → ℕ}
    (τ : Equiv.Perm (Σ α : Fin d, Fin (κ α))) (hτ : ∀ p, (τ p).1 = p.1)
    (p : Σ α : Fin d, Fin (κ α)) : (τ.symm p).1 = p.1 := by
  conv_rhs => rw [← τ.apply_symm_apply p, hτ]

private def sigmaFiberPermEquiv {d : ℕ} (κ : Fin d → ℕ) :
    {τ : Equiv.Perm (Σ α : Fin d, Fin (κ α)) // ∀ p, (τ p).1 = p.1} ≃
      ∀ α : Fin d, Equiv.Perm (Fin (κ α)) where
  toFun τ α :=
    { toFun := fun k ↦ finCast (congrArg κ (τ.2 ⟨α, k⟩)) (τ.1 ⟨α, k⟩).2
      invFun := fun k ↦
        finCast (congrArg κ (sigma_perm_symm_fst τ.1 τ.2 ⟨α, k⟩)) (τ.1.symm ⟨α, k⟩).2
      left_inv := fun k ↦ by
        have h1 : (τ.1 ⟨α, k⟩).1 = α := τ.2 ⟨α, k⟩
        have hp : (⟨α, finCast (congrArg κ h1) (τ.1 ⟨α, k⟩).2⟩ : Σ β, Fin (κ β)) =
            τ.1 ⟨α, k⟩ := Sigma.ext h1.symm (finCast_heq (congrArg κ h1) (τ.1 ⟨α, k⟩).2)
        have h2 : τ.1.symm ⟨α, finCast (congrArg κ h1) (τ.1 ⟨α, k⟩).2⟩ = ⟨α, k⟩ := by
          rw [hp, τ.1.symm_apply_apply]
        exact eq_of_heq ((finCast_heq _ _).trans (by rw [h2]))
      right_inv := fun k ↦ by
        have hinv : (τ.1.symm ⟨α, k⟩).1 = α := sigma_perm_symm_fst τ.1 τ.2 ⟨α, k⟩
        have hp : (⟨α, finCast (congrArg κ hinv) (τ.1.symm ⟨α, k⟩).2⟩ : Σ β, Fin (κ β)) =
            τ.1.symm ⟨α, k⟩ :=
          Sigma.ext hinv.symm (finCast_heq (congrArg κ hinv) (τ.1.symm ⟨α, k⟩).2)
        have h2 : τ.1 ⟨α, finCast (congrArg κ hinv) (τ.1.symm ⟨α, k⟩).2⟩ = ⟨α, k⟩ := by
          rw [hp, τ.1.apply_symm_apply]
        exact eq_of_heq ((finCast_heq _ _).trans (by rw [h2])) }
  invFun g := ⟨Equiv.sigmaCongrRight g, fun _ ↦ rfl⟩
  left_inv τ := Subtype.ext (Equiv.ext fun ⟨α, k⟩ ↦ by
    dsimp only [Equiv.coe_fn_mk, Equiv.sigmaCongrRight_apply]
    exact Sigma.ext (τ.2 ⟨α, k⟩).symm (finCast_heq (congrArg κ (τ.2 ⟨α, k⟩)) (τ.1 ⟨α, k⟩).2))
  right_inv g := by
    funext α
    exact Equiv.ext fun k ↦ by
      dsimp only [Equiv.coe_fn_mk, Equiv.sigmaCongrRight_apply]
      exact eq_of_heq (finCast_heq _ _)

private lemma card_perm_fixing_tuple {d m : ℕ} (κ : Fin d → ℕ)
    (e : (Σ α : Fin d, Fin (κ α)) ≃ Fin m) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
      ∀ r : Fin m, (e.symm r).1 = (e.symm (σ r)).1).card = ∏ α : Fin d, Nat.factorial (κ α) := by
  let P : Equiv.Perm (Fin m) → Prop := fun σ ↦ ∀ r : Fin m, (e.symm r).1 = (e.symm (σ r)).1
  let Q : Equiv.Perm (Σ α : Fin d, Fin (κ α)) → Prop := fun τ ↦ ∀ p, (τ p).1 = p.1
  have hP_iff : ∀ σ : Equiv.Perm (Fin m), P σ ↔ Q (e.trans (σ.trans e.symm)) := fun σ ↦
    ⟨fun h p ↦ by simpa [Q] using (h (e p)).symm, fun h r ↦ by simpa [Q] using (h (e.symm r)).symm⟩
  have heq1 : {σ : Equiv.Perm (Fin m) // P σ} ≃
      {τ : Equiv.Perm (Σ α : Fin d, Fin (κ α)) // Q τ} :=
    { toFun := fun σ ↦ ⟨e.trans (σ.1.trans e.symm), (hP_iff σ.1).mp σ.2⟩
      invFun := fun τ ↦ ⟨e.symm.trans (τ.1.trans e),
        (hP_iff _).mpr (fun p ↦ by simp [Q, τ.2 p])⟩
      left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun r ↦ by simp)
      right_inv := fun τ ↦ Subtype.ext (Equiv.ext fun p ↦ by simp) }
  rw [← Fintype.card_subtype, Fintype.card_congr heq1,
    Fintype.card_congr (sigmaFiberPermEquiv κ), Fintype.card_pi]
  simp [Fintype.card_perm]

private lemma card_fiber_tuple {d m : ℕ} (κ : Fin d → ℕ)
    (e : (Σ α : Fin d, Fin (κ α)) ≃ Fin m) (α : Fin d) :
    (Finset.univ.filter fun r : Fin m ↦ (e.symm r).1 = α).card = κ α := by
  let P : Fin m → Prop := fun r ↦ (e.symm r).1 = α
  have heq : {r : Fin m // P r} ≃ Fin (κ α) :=
    { toFun := fun r ↦ finCast (congrArg κ r.2) (e.symm r.1).2
      invFun := fun k ↦ ⟨e ⟨α, k⟩, by simp [P]⟩
      left_inv := fun r ↦ Subtype.ext (by
        have hp : (⟨α, finCast (congrArg κ r.2) (e.symm r.1).2⟩ : Σ β, Fin (κ β)) = e.symm r.1 :=
          Sigma.ext r.2.symm (finCast_heq (congrArg κ r.2) (e.symm r.1).2)
        dsimp only
        rw [hp, e.apply_symm_apply])
      right_inv := fun k ↦ by
        have h1 : e.symm (e ⟨α, k⟩) = ⟨α, k⟩ := e.symm_apply_apply ⟨α, k⟩
        exact eq_of_heq ((finCast_heq _ _).trans (by rw [h1])) }
  rw [← Fintype.card_subtype, Fintype.card_congr heq, Fintype.card_fin]

/-- **Observation 11** (`obs:nec_cond` of `arXiv:2404.18847v4`): decohering a complex projective
$t$-design in any orthonormal basis $B$ yields a simplex $t$-design in $\Delta_d$. -/
theorem IsComplexProjectiveDesign.isSimplexDesign_decohereEnsemble
    {d t : ℕ} {ι : Type*} {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    (hψ : IsComplexProjectiveDesign d t s ψ)
    {b : Fin d → EuclideanSpace ℂ (Fin d)} (hb : Orthonormal ℂ b) :
    IsSimplexDesign d t s (decohereEnsemble b ψ) := by
  have hd : 1 ≤ d := one_le_dim_of_design hψ
  have hψ' := (isComplexProjectiveDesign_iff d t s ψ).mp hψ
  rw [isSimplexDesign_iff_monomials]
  refine ⟨hψ'.1, fun i hi ↦ by
    simpa only [decohereEnsemble_def] using decohereState_isProbDist hb (hψ'.2.1 i hi),
    fun κ hκ ↦ ?_⟩
  set m : ℕ := ∑ α : Fin d, κ α
  have hψm : IsComplexProjectiveDesign d m s ψ := isComplexProjectiveDesign_mono hκ hψ
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun γ β ↦ b β γ
  have hBh_unit : Bᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    conjTranspose_mem_unitaryGroup (unitary_of_orthonormal hb)
  let φ : ι → EuclideanSpace ℂ (Fin d) := fun i ↦ Matrix.toEuclideanLin Bᴴ (ψ i)
  have hφm : IsComplexProjectiveDesign d m s φ :=
    isComplexProjectiveDesign_unitary_image hψm hBh_unit
  have hφm' := (isComplexProjectiveDesign_iff d m s φ).mp hφm
  have hφ_coord : ∀ (i : ι) (α : Fin d), ‖φ i α‖ ^ 2 = decohereEnsemble b ψ i α := fun i α ↦ by
    have hval : φ i α = ⟪b α, ψ i⟫_ℂ := by
      rw [inner_eq_sum_star_c]
      simp [φ, B, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hval, norm_inner_symm, decohereEnsemble_apply]
  let e : (Σ α : Fin d, Fin (κ α)) ≃ Fin m := Fintype.equivFinOfCardEq (by simp [m])
  let a : Fin m → Fin d := fun r ↦ (e.symm r).1
  have hentry := congrArg (fun M : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ ↦ M a a) hφm'.2.2
  simp only [Matrix.smul_apply, Matrix.sum_apply, tensorPowerProj_apply, symSubspaceProj_def,
    permMatrix_apply, smul_eq_mul] at hentry
  have hlhs : ∀ i ∈ s,
      ((∏ r : Fin m, φ i (a r)) * star (∏ r : Fin m, φ i (a r))) =
        ((∏ α : Fin d, decohereEnsemble b ψ i α ^ κ α : ℝ) : ℂ) := fun i _ ↦ by
    rw [mul_star_self_c]; congr 1
    rw [Complex.norm_prod, ← Finset.prod_pow, ← Finset.prod_fiberwise_of_maps_to
      (g := a) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    have hconst : ∀ r ∈ Finset.univ.filter (fun r : Fin m ↦ a r = α),
        ‖φ i (a r)‖ ^ 2 = decohereEnsemble b ψ i α := fun r hr ↦ by
      rw [(Finset.mem_filter.mp hr).2, hφ_coord]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_fiber_tuple κ e α]
  have hrhs : (∑ σ : Equiv.Perm (Fin m), if ∀ r : Fin m, a r = a (σ r) then (1 : ℂ) else 0) =
      ((∏ α : Fin d, Nat.factorial (κ α) : ℝ) : ℂ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_perm_fixing_tuple κ e]; norm_cast
  rw [Finset.sum_congr rfl hlhs, hrhs] at hentry
  have hre := congrArg Complex.re hentry
  have hlhs_re : ((1 / (s.card : ℂ)) *
      ∑ i ∈ s, ((∏ α : Fin d, decohereEnsemble b ψ i α ^ κ α : ℝ) : ℂ)).re =
      (1 / (s.card : ℝ)) * ∑ i ∈ s, ∏ α : Fin d, decohereEnsemble b ψ i α ^ κ α := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div,
      ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs_re : ((1 / (Nat.choose (d + m - 1) m : ℂ)) *
      ((1 / (Nat.factorial m : ℂ)) *
        ((∏ α : Fin d, Nat.factorial (κ α) : ℝ) : ℂ))).re =
      (1 / (Nat.choose (d + m - 1) m : ℝ)) *
        ((1 / (Nat.factorial m : ℝ)) * (∏ α : Fin d, (Nat.factorial (κ α) : ℝ))) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [hlhs_re, hrhs_re] at hre
  rw [hre, simplexMonomialExpectation_def]
  change _ = ((Nat.factorial (d - 1) : ℝ) * ∏ α, (Nat.factorial (κ α) : ℝ)) /
    (Nat.factorial (d - 1 + m) : ℝ)
  have hadd : d + m - 1 = d - 1 + m := by omega
  rw [hadd] at hre ⊢
  have hchoose_facR : (Nat.choose (d - 1 + m) m : ℝ) * (Nat.factorial m : ℝ) *
      (Nat.factorial (d - 1) : ℝ) = (Nat.factorial (d - 1 + m) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ d - 1 + m)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hne1 : (Nat.choose (d - 1 + m) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hne2 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hne3 : (Nat.factorial (d - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1))
  have hne4 : (Nat.factorial (d - 1 + m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 1 + m))
  field_simp
  exact hchoose_facR.symm

/-- **Corollary 12** (`cor:nogoCPdes` of `arXiv:2404.18847v4`): if decohering an ensemble in some
orthonormal basis fails to form a simplex $t$-design, then the ensemble is not a complex projective
$t$-design. -/
theorem not_isComplexProjectiveDesign_of_not_isSimplexDesign_decohere
    {d t : ℕ} {ι : Type*} {s : Finset ι} {ψ : ι → EuclideanSpace ℂ (Fin d)}
    {b : Fin d → EuclideanSpace ℂ (Fin d)} (hb : Orthonormal ℂ b)
    (h : ¬ IsSimplexDesign d t s (decohereEnsemble b ψ)) :
    ¬ IsComplexProjectiveDesign d t s ψ :=
  fun hψ ↦ h (hψ.isSimplexDesign_decohereEnsemble hb)

private lemma isSimplexDesign_prod_snd_iff {d k t : ℕ} (q : Fin d → Fin d → ℝ) :
    IsSimplexDesign d t (Finset.univ : Finset (Fin (k + 1) × Fin d)) (fun p ↦ q p.2) ↔
      IsSimplexDesign d t (Finset.univ : Finset (Fin d)) q := by
  rw [isSimplexDesign_iff_monomials, isSimplexDesign_iff_monomials]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  constructor
  · rintro ⟨hne, hmem, hmon⟩
    have hd_ne : ¬ IsEmpty (Fin d) := fun hemp ↦ let ⟨p, _⟩ := hne; hemp.false p.2
    have hd_nonempty : (Finset.univ : Finset (Fin d)).Nonempty := by
      rw [not_isEmpty_iff] at hd_ne; exact Finset.univ_nonempty
    refine ⟨hd_nonempty, fun β _ ↦ hmem ⟨0, β⟩ (Finset.mem_univ _), fun κ hκ ↦ ?_⟩
    have h := hmon κ hκ
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type,
      Finset.sum_const, nsmul_eq_mul] at h ⊢
    push_cast at h ⊢; rw [← h]; field_simp
  · rintro ⟨hne, hmem, hmon⟩
    obtain ⟨β₀, _⟩ := hne
    refine ⟨⟨⟨0, β₀⟩, Finset.mem_univ _⟩, fun p _ ↦ hmem p.2 (Finset.mem_univ _), fun κ hκ ↦ ?_⟩
    have h := hmon κ hκ
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.sum_prod_type,
      Finset.sum_const, nsmul_eq_mul] at h ⊢
    push_cast at h ⊢; rw [← h]; field_simp

private lemma unitary_diag_pow {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (lam : Fin d → ℂ) (n : ℕ) :
    (V * Matrix.diagonal lam * Vᴴ) ^ n = V * Matrix.diagonal (fun α ↦ lam α ^ n) * Vᴴ := by
  have hVhV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hV
  induction n with
  | zero =>
    simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one]
    exact (mul_eq_one_comm.mp hVhV).symm
  | succ n ih =>
    rw [pow_succ, ih]
    calc V * Matrix.diagonal (fun α ↦ lam α ^ n) * Vᴴ * (V * Matrix.diagonal lam * Vᴴ)
      _ = V * Matrix.diagonal (fun α ↦ lam α ^ n) * (Vᴴ * V) * Matrix.diagonal lam * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun α ↦ lam α ^ n) * Matrix.diagonal lam) * Vᴴ := by
          rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun α ↦ lam α ^ (n + 1)) * Vᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp_rw [← pow_succ]

/-- **Theorem 13** (`Section 3.1` of `arXiv:2404.18847v4`): if $U = V \Lambda V^\dagger$ generates a
cyclic $t$-design, then decohering the columns of $V^\dagger$ in the computational basis yields a
$d$-point simplex $t$-design in $\Delta_d$. -/
theorem IsCyclicDesign.isSimplexDesign_eigenbasis_decohere
    {d k t : ℕ} {U V : Matrix (Fin d) (Fin d) ℂ} {lam : Fin d → ℂ}
    (hU_diag : U = V * Matrix.diagonal lam * Vᴴ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) (hlam : ∀ α, ‖lam α‖ = 1)
    (hcyc : IsCyclicDesign d k t U) :
    IsSimplexDesign d t Finset.univ
      (fun β : Fin d ↦ decohereState (stdBasisVec d) (matColState Vᴴ β)) := by
  have hcyc' := (isCyclicDesign_iff d k t U).mp hcyc
  have hdec := hcyc'.2.isSimplexDesign_decohereEnsemble (unitary_col_orthonormal hV)
  have hVhV : Vᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hV
  have heq : decohereEnsemble (matColState V) (cyclicMeasurementVectors d k U) =
      fun p : Fin (k + 1) × Fin d ↦ decohereState (stdBasisVec d) (matColState Vᴴ p.2) := by
    ext ⟨j, β⟩ α
    rw [decohereEnsemble_apply, cyclicMeasurementVectors_apply, decohereState_apply,
      inner_matColState, hU_diag, unitary_diag_pow hV lam (j : ℕ)]
    have hconj : (V * Matrix.diagonal (fun γ ↦ lam γ ^ (j : ℕ)) * Vᴴ)ᴴ * V =
        V * Matrix.diagonal (fun γ ↦ star (lam γ ^ (j : ℕ))) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose]
      calc V * (Matrix.diagonal (star fun γ ↦ lam γ ^ (j : ℕ)) * Vᴴ) * V
        _ = V * Matrix.diagonal (star fun γ ↦ lam γ ^ (j : ℕ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun γ ↦ star (lam γ ^ (j : ℕ))) := by
            rw [hVhV, Matrix.mul_one]; rfl
    rw [hconj, Matrix.mul_diagonal, norm_mul, norm_star, norm_pow, hlam α, one_pow, mul_one]
    have hstd : ⟪matColState Vᴴ β, stdBasisVec d α⟫_ℂ = star (Vᴴ α β) := by
      rw [← matColState_one, inner_matColState]; simp [Matrix.conjTranspose_apply]
    rw [hstd, norm_star, Matrix.conjTranspose_apply, norm_star]
  rw [heq] at hdec
  exact (isSimplexDesign_prod_snd_iff _).mp hdec

/-! ### 2. Spectral Decomposition of Unitary Matrices and Degree Bound $t \le 3$ (Theorem 15) -/

private lemma block_diag_one_mem_unitaryGroup {d : ℕ} {V' : Matrix (Fin d) (Fin d) ℂ}
    (hV' : V' ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    (Matrix.of fun i j : Fin (d + 1) ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ V' i' j') j) i) ∈
      Matrix.unitaryGroup (Fin (d + 1)) ℂ := by
  have hV'u : V'ᴴ * V' = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hV'
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Ne.symm (Fin.succ_ne_zero _)]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
  · have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i' j') hV'u
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] using h

private lemma unitary_zero_col_eig_block {d : ℕ} {U₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ) {c : ℂ} (hc : ‖c‖ = 1)
    (hcol0 : ∀ i : Fin (d + 1), U₁ i 0 = if i = 0 then c else 0) :
    (∀ j : Fin d, U₁ 0 j.succ = 0) ∧
      (Matrix.of fun i' j' : Fin d ↦ U₁ i'.succ j'.succ) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hrow0 : (∑ j : Fin (d + 1), ‖U₁ 0 j‖ ^ 2) = 1 := by
    have h := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ ↦ M 0 0)
      (Matrix.mem_unitaryGroup_iff.mp hU₁)
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq] at h
    exact Complex.ofReal_injective (by
      simpa [Complex.ofReal_sum] using
        (Finset.sum_congr rfl fun j _ ↦ (mul_star_self_c (U₁ 0 j)).symm).trans h)
  rw [Fin.sum_univ_succ, hcol0 0] at hrow0
  simp only [ite_true, hc, one_pow] at hrow0
  have hsum_zero : (∑ i : Fin d, ‖U₁ 0 i.succ‖ ^ 2) = 0 := by linarith
  have hrow_tail : ∀ j' : Fin d, U₁ 0 j'.succ = 0 := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_zero
    intro j'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero j' (Finset.mem_univ j')))
  refine ⟨hrow_tail, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff']
  ext i' j'
  have h := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ ↦ M i'.succ j'.succ)
    (Matrix.mem_unitaryGroup_iff'.mp hU₁)
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.one_apply, hrow_tail, star_zero, zero_mul, zero_add] at h
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

/-- Every unitary matrix $U \in \mathcal{U}(d)$ admits a unitary eigendecomposition
$U = V \mathrm{diag}(\lambda) V^\dagger$ with $|\lambda_\alpha| = 1$. -/
theorem exists_unitary_diagonal_of_mem_unitaryGroup {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ (V : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℂ),
      V ∈ Matrix.unitaryGroup (Fin d) ℂ ∧ (∀ α, ‖lam α‖ = 1) ∧
        U = V * Matrix.diagonal lam * Vᴴ := by
  induction d with
  | zero =>
    refine ⟨1, Fin.elim0, one_mem _, fun α ↦ Fin.elim0 α, ?_⟩
    ext i; exact Fin.elim0 i
  | succ d ih =>
    have : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin (d + 1))) = d + 1) := ⟨by simp⟩
    let T : EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
      Matrix.toEuclideanLin U
    obtain ⟨c, hc_eig⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).mp hc_eig
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    let e₀ : EuclideanSpace ℂ (Fin (d + 1)) := ‖v‖⁻¹ • v
    have he₀_norm : ‖e₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)
    have he₀_eig : T e₀ = c • e₀ := by
      calc T e₀ = ‖v‖⁻¹ • T v := (T.restrictScalars ℝ).map_smul ‖v‖⁻¹ v
        _ = ‖v‖⁻¹ • (c • v) := by rw [hv_mem]
        _ = c • e₀ := smul_comm ‖v‖⁻¹ c v
    have hc_norm : ‖c‖ = 1 := by
      have hiso : ⟪T e₀, T e₀⟫_ℂ = ⟪e₀, e₀⟫_ℂ := inner_toEuclideanLin_of_unitary hU e₀ e₀
      rw [he₀_eig, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀_norm] at hiso
      have hsq : ‖c‖ ^ 2 = 1 := by
        calc ‖c‖ ^ 2 = (starRingEnd ℂ c * c).re := by
              rw [← Complex.star_def, star_mul_self_c, Complex.ofReal_re]
          _ = 1 := by
              have hre' := congrArg Complex.re hiso
              simpa [Complex.ofReal_one, one_pow, mul_one] using hre'
      nlinarith [norm_nonneg c]
    let bW := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℂ) d he₀_ne
    let b : Fin (d + 1) → EuclideanSpace ℂ (Fin (d + 1)) := Fin.cases e₀ (fun i ↦ (bW i : _))
    have hb_orth : Orthonormal ℂ b := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [b, inner_self_eq_norm_sq_to_K, he₀_norm]
      · have horth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (bW j').2
        simp [b, horth, Ne.symm (Fin.succ_ne_zero j')]
      · have horth := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW i').2
        simp [b, horth, Fin.succ_ne_zero i']
      · simpa [b] using orthonormal_iff_ite.mp bW.orthonormal i' j'
    let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.of fun γ β ↦ b β γ
    have hQ : Q ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := unitary_of_orthonormal hb_orth
    have hQh : Qᴴ ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := conjTranspose_mem_unitaryGroup hQ
    let U₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Qᴴ * U * Q
    have hU₁ : U₁ ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hQh hU) hQ
    have hU₁_col0 : ∀ i : Fin (d + 1), U₁ i 0 = if i = 0 then c else 0 := by
      intro i
      have hvec : (U *ᵥ (fun γ ↦ b 0 γ)) = fun γ ↦ c * b 0 γ := by
        ext γ
        have h := congrArg (fun w : EuclideanSpace ℂ (Fin (d + 1)) ↦ w γ) he₀_eig
        simpa [T, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, b] using h
      have h1 : U₁ i 0 = ∑ γ : Fin (d + 1), star (b i γ) * (c * b 0 γ) := by
        calc U₁ i 0 = ∑ γ : Fin (d + 1), Qᴴ i γ * (U * Q) γ 0 := by
              simp [U₁, Matrix.mul_assoc, Matrix.mul_apply]
          _ = ∑ γ : Fin (d + 1), star (b i γ) * (U *ᵥ (fun δ ↦ b 0 δ)) γ := by
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              simp [Q, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
          _ = ∑ γ : Fin (d + 1), star (b i γ) * (c * b 0 γ) := by rw [hvec]
      rw [h1]
      have h2 : (∑ γ : Fin (d + 1), star (b i γ) * (c * b 0 γ)) = c * ⟪b i, b 0⟫_ℂ := by
        rw [inner_eq_sum_star_c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by ring
      rw [h2, orthonormal_iff_ite.mp hb_orth i 0]
      split_ifs <;> simp
    obtain ⟨hU₁_row0, hU'⟩ := unitary_zero_col_eig_block hU₁ hc_norm hU₁_col0
    let U' : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i' j' ↦ U₁ i'.succ j'.succ
    obtain ⟨V', lam', hV', hlam', hU'_diag⟩ := ih hU'
    let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.of fun i j : Fin (d + 1) ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ V' i' j') j) i
    let lam : Fin (d + 1) → ℂ := Fin.cases c lam'
    have hB : B ∈ Matrix.unitaryGroup (Fin (d + 1)) ℂ := block_diag_one_mem_unitaryGroup hV'
    have hU₁_eq : U₁ = B * Matrix.diagonal lam * Bᴴ := by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [hU₁_col0 0, B, lam, Matrix.mul_apply, Fin.sum_univ_succ]
      · simp [hU₁_row0 j', B, lam, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply]
      · simp [hU₁_col0 i'.succ, B, lam, Matrix.mul_apply, Fin.sum_univ_succ]
      · have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M i' j') hU'_diag
        simpa [U', B, lam, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] using h
    refine ⟨Q * B, lam, Submonoid.mul_mem _ hQ hB, fun α ↦ Fin.cases hc_norm hlam' α, ?_⟩
    have hQQh : Q * Qᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hQ
    calc U = Q * (Qᴴ * U * Q) * Qᴴ := by
          calc U = (Q * Qᴴ) * U * (Q * Qᴴ) := by rw [hQQh, Matrix.one_mul, Matrix.mul_one]
            _ = Q * (Qᴴ * U * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (B * Matrix.diagonal lam * Bᴴ) * Qᴴ := by rw [← hU₁_eq]
      _ = (Q * B) * Matrix.diagonal lam * (Q * B)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- **Theorem 15** (`thm:deg_less_4` of `arXiv:2404.18847v4`): for every dimension $d \ge 2$,
every $k \in \mathbb{N}$, and every $t > 3$, no unitary matrix $U \in \mathcal{U}(d)$ generates a
cyclic $t$-design. -/
theorem not_isCyclicDesign_of_gt_three {d k t : ℕ} (hd : 2 ≤ d) (ht : 3 < t)
    (U : Matrix (Fin d) (Fin d) ℂ) : ¬ IsCyclicDesign d k t U := by
  intro hU
  have hU4 : IsCyclicDesign d k 4 U := isCyclicDesign_mono (by omega : 4 ≤ t) hU
  have hU4' := (isCyclicDesign_iff d k 4 U).mp hU4
  obtain ⟨V, lam, hV, hlam, hU_diag⟩ := exists_unitary_diagonal_of_mem_unitaryGroup hU4'.1
  have hsimp4 := hU4.isSimplexDesign_eigenbasis_decohere hU_diag hV hlam
  rw [isSimplexDesign_iff_monomials] at hsimp4
  refine not_forall_fourth_moment_eq_of_card_le Finset.univ
    (fun β : Fin d ↦ decohereState (stdBasisVec d) (matColState Vᴴ β)) hd
    (by simp) fun α β μ ν ↦ ?_
  let κ : Fin d → ℕ := fun γ ↦
    (if γ = α then 1 else 0) + (if γ = β then 1 else 0) +
      (if γ = μ then 1 else 0) + (if γ = ν then 1 else 0)
  have hsum_κ : ∑ γ : Fin d, κ γ = 4 := by simp [κ, Finset.sum_add_distrib]
  have hmon := hsimp4.2.2 κ (by omega)
  have hprod : ∀ p : Fin d → ℝ, (∏ γ : Fin d, p γ ^ κ γ) = p α * p β * p μ * p ν := by
    intro p
    have h1 : ∀ δ : Fin d, (∏ γ : Fin d, p γ ^ (if γ = δ then 1 else 0)) = p δ := by
      intro δ
      have hterm : ∀ γ : Fin d, p γ ^ (if γ = δ then 1 else 0) = if γ = δ then p γ else 1 := by
        intro γ; split_ifs <;> simp
      simp_rw [hterm, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    have hpow : ∀ γ : Fin d, p γ ^ κ γ =
        p γ ^ (if γ = α then 1 else 0) * p γ ^ (if γ = β then 1 else 0) *
          p γ ^ (if γ = μ then 1 else 0) * p γ ^ (if γ = ν then 1 else 0) := fun γ ↦ by
      simp [κ, pow_add]
    simp_rw [hpow, Finset.prod_mul_distrib, h1]
  simp_rw [hprod] at hmon
  rw [hmon, simplexMonomialExpectation_def, hsum_κ, simplexFourthMomentEntry_def]
  have hidx : d - 1 + 4 = d + 3 := by omega
  rw [hidx]

/-- **Appendix D symmetry linear system**: the permutation-invariant
kernel equations $A_1 + \frac{(d-1)(d+4)}{2(d+5)} A_2 = 0$ and
$A_1 + \frac{d^2 + 3d - 2}{2(d+4)} A_2 = 0$ admit only the trivial solution $A_1 = A_2 = 0$. -/
theorem appendixD_symmetry_system_unique_zero (d : ℕ) {A₁ A₂ : ℝ}
    (h1 : A₁ + (((d : ℝ) - 1) * ((d : ℝ) + 4)) / (2 * ((d : ℝ) + 5)) * A₂ = 0)
    (h2 : A₁ + ((d : ℝ) ^ 2 + 3 * (d : ℝ) - 2) / (2 * ((d : ℝ) + 4)) * A₂ = 0) :
    A₁ = 0 ∧ A₂ = 0 := by
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  have hd5 : (d : ℝ) + 5 ≠ 0 := by positivity
  have hsub : (((d : ℝ) ^ 2 + 3 * (d : ℝ) - 2) / (2 * ((d : ℝ) + 4)) -
      (((d : ℝ) - 1) * ((d : ℝ) + 4)) / (2 * ((d : ℝ) + 5))) * A₂ = 0 := by
    linear_combination h2 - h1
  have hdiff : ((d : ℝ) ^ 2 + 3 * (d : ℝ) - 2) / (2 * ((d : ℝ) + 4)) -
      (((d : ℝ) - 1) * ((d : ℝ) + 4)) / (2 * ((d : ℝ) + 5)) =
      (((d : ℝ) + 2) * ((d : ℝ) + 3)) / (2 * ((d : ℝ) + 4) * ((d : ℝ) + 5)) := by
    field_simp; ring
  rw [hdiff, mul_eq_zero] at hsub
  have hdet_ne : (((d : ℝ) + 2) * ((d : ℝ) + 3)) / (2 * ((d : ℝ) + 4) * ((d : ℝ) + 5)) ≠ 0 := by
    positivity
  have hA₂ : A₂ = 0 := hsub.resolve_left hdet_ne
  rw [hA₂, mul_zero, add_zero] at h1
  exact ⟨h1, hA₂⟩

end DecoherenceAndCyclicNecessary

/-! ### 3. Qubit $2 \to 3$ Cyclic Design Upgrade and Appendix A Cone Family (Theorem 14) -/

section QubitCyclicUpgrade

private lemma bistochastic2_cube_eq_sq (a b c d : ℝ)
    (hab : a + b = 1) (hac : a + c = 1) (hbd : b + d = 1) :
    a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = (3 / 2 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - 1 := by
  have hb : b = 1 - a := by linarith
  have hc : c = 1 - a := by linarith
  have hd : d = a := by linarith
  rw [hb, hc, hd]; ring

private lemma bistochastic2_sq_eq (a b c d s c1 : ℝ)
    (hab : a + b = 1) (hac : a + c = 1) (hbd : b + d = 1)
    (ha : a = 1 - s * (1 - c1) / 2) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 =
      2 - 2 * s + (3 / 2 : ℝ) * s ^ 2 + (2 * s - 2 * s ^ 2) * c1 +
        ((1 / 2 : ℝ) * s ^ 2) * (2 * c1 ^ 2 - 1) := by
  have hb : b = 1 - a := by linarith
  have hc : c = 1 - a := by linarith
  have hd : d = a := by linarith
  rw [hb, hc, hd, ha]; ring

private lemma two_by_two_bistochastic_frame_sum
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (j ℓ : ℕ) :
    (∑ α : Fin 2, ∑ β : Fin 2,
      ‖⟪matColState (U ^ j) α, matColState (U ^ ℓ) β⟫_ℂ‖ ^ 6) =
    (3 / 2 : ℝ) * (∑ α : Fin 2, ∑ β : Fin 2,
      ‖⟪matColState (U ^ j) α, matColState (U ^ ℓ) β⟫_ℂ‖ ^ 4) - 1 := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := (U ^ j)ᴴ * U ^ ℓ
  have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup (Submonoid.pow_mem _ hU j))
      (Submonoid.pow_mem _ hU ℓ)
  have hbist := mem_doublyStochastic_iff_sum.mp
    ((isUnistochastic_iff).mp (isUnistochastic_entrywiseNormSq hW)).1
  have hp_eq : ∀ α β : Fin 2,
      ‖⟪matColState (U ^ j) α, matColState (U ^ ℓ) β⟫_ℂ‖ ^ 2 = ‖W α β‖ ^ 2 := fun α β ↦ by
    simp only [inner_matColState, W]
  have hr0 : ‖⟪matColState (U ^ j) 0, matColState (U ^ ℓ) 0⟫_ℂ‖ ^ 2 +
      ‖⟪matColState (U ^ j) 0, matColState (U ^ ℓ) 1⟫_ℂ‖ ^ 2 = 1 := by
    simpa [hp_eq, Fin.sum_univ_two] using hbist.2.1 0
  have hc0 : ‖⟪matColState (U ^ j) 0, matColState (U ^ ℓ) 0⟫_ℂ‖ ^ 2 +
      ‖⟪matColState (U ^ j) 1, matColState (U ^ ℓ) 0⟫_ℂ‖ ^ 2 = 1 := by
    simpa [hp_eq, Fin.sum_univ_two] using hbist.2.2 0
  have hc1 : ‖⟪matColState (U ^ j) 0, matColState (U ^ ℓ) 1⟫_ℂ‖ ^ 2 +
      ‖⟪matColState (U ^ j) 1, matColState (U ^ ℓ) 1⟫_ℂ‖ ^ 2 = 1 := by
    simpa [hp_eq, Fin.sum_univ_two] using hbist.2.2 1
  simp only [Fin.sum_univ_two]
  have hid := bistochastic2_cube_eq_sq
    (‖⟪matColState (U ^ j) 0, matColState (U ^ ℓ) 0⟫_ℂ‖ ^ 2)
    (‖⟪matColState (U ^ j) 0, matColState (U ^ ℓ) 1⟫_ℂ‖ ^ 2)
    (‖⟪matColState (U ^ j) 1, matColState (U ^ ℓ) 0⟫_ℂ‖ ^ 2)
    (‖⟪matColState (U ^ j) 1, matColState (U ^ ℓ) 1⟫_ℂ‖ ^ 2) hr0 hc0 hc1
  linarith [show ∀ z : ℂ, ‖z‖ ^ 6 = (‖z‖ ^ 2) ^ 3 from fun z ↦ by ring,
    show ∀ z : ℂ, ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 from fun z ↦ by ring]

/-- **Theorem 14 (frame potential identity)** (`2d_3-design` of `arXiv:2404.18847v4`): for any
single-qubit unitary $U \in \mathcal{U}(2)$ and any $k \in \mathbb{N}$,
$F_3 = \frac{3}{2} F_2 - \frac{1}{4}$. -/
theorem framePotential_three_eq_of_unitary_two {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (k : ℕ) :
    framePotential 3 Finset.univ (cyclicMeasurementVectors 2 k U) =
      (3 / 2 : ℝ) * framePotential 2 Finset.univ (cyclicMeasurementVectors 2 k U) - 1 / 4 := by
  rw [framePotential_def, framePotential_def, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, cyclicMeasurementVectors_apply]
  have hreord : ∀ (t : ℕ) (j : Fin (k + 1)),
      (∑ α : Fin 2, ∑ ℓ : Fin (k + 1), ∑ β : Fin 2,
        ‖⟪matColState (U ^ (j : ℕ)) α, matColState (U ^ (ℓ : ℕ)) β⟫_ℂ‖ ^ (2 * t)) =
      ∑ ℓ : Fin (k + 1), ∑ α : Fin 2, ∑ β : Fin 2,
        ‖⟪matColState (U ^ (j : ℕ)) α, matColState (U ^ (ℓ : ℕ)) β⟫_ℂ‖ ^ (2 * t) := fun t j ↦ by
    rw [Finset.sum_comm]
  simp_rw [hreord 3, hreord 2, two_by_two_bistochastic_frame_sum hU, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

/-- **Theorem 14 (first part)** (`2d_3-design` of `arXiv:2404.18847v4`): every cyclic $2$-design in
dimension $d = 2$ is automatically a cyclic $3$-design. -/
theorem isCyclicDesign_three_of_two_dim_two {k : ℕ} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsCyclicDesign 2 k 2 U) : IsCyclicDesign 2 k 3 U := by
  rw [isCyclicDesign_iff_welchBound_eq (by omega) U] at hU ⊢
  refine ⟨hU.1, ?_⟩
  rw [framePotential_three_eq_of_unitary_two hU.1 k, hU.2, welchBound_def, welchBound_def]
  norm_num

/-- **Theorem 14 (second part)** (`2d_3-design` of `arXiv:2404.18847v4`): cyclic $4$-designs do not
exist in dimension $d = 2$. -/
theorem not_isCyclicDesign_four_dim_two (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ¬ IsCyclicDesign 2 k 4 U :=
  not_isCyclicDesign_of_gt_three (by omega : 2 ≤ 2) (by omega : 3 < 4) U

/-- The Bloch-cone eigenbasis matrix $V(\theta)$ from Appendix A of
`arXiv:2404.18847v4`, with columns $(\cos(\theta/2), \sin(\theta/2))^T$ and
$(\sin(\theta/2), -\cos(\theta/2))^T$. -/
noncomputable def qubitConeBasis (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then ((Real.cos (θ / 2) : ℝ) : ℂ) else ((Real.sin (θ / 2) : ℝ) : ℂ))
    else (if j = 0 then ((Real.sin (θ / 2) : ℝ) : ℂ) else -((Real.cos (θ / 2) : ℝ) : ℂ))

/-- Definitional unfolding of `qubitConeBasis`. -/
lemma qubitConeBasis_def (θ : ℝ) :
    qubitConeBasis θ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then ((Real.cos (θ / 2) : ℝ) : ℂ) else ((Real.sin (θ / 2) : ℝ) : ℂ))
      else (if j = 0 then ((Real.sin (θ / 2) : ℝ) : ℂ) else -((Real.cos (θ / 2) : ℝ) : ℂ)) := by
  rfl

/-- The Appendix A single-qubit unitary $U(\theta, \gamma) = V(\theta) \mathrm{diag}(1,
e^{i\gamma}) V(\theta)^\dagger$ rotating the Bloch sphere by angle $\gamma$ around the axis at
polar angle $\theta$. -/
noncomputable def qubitConeUnitary (θ γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qubitConeBasis θ * Matrix.diagonal ![1, Complex.exp (Complex.I * γ)] * (qubitConeBasis θ)ᴴ

/-- Definitional unfolding of `qubitConeUnitary`. -/
lemma qubitConeUnitary_def (θ γ : ℝ) :
    qubitConeUnitary θ γ =
      qubitConeBasis θ * Matrix.diagonal ![1, Complex.exp (Complex.I * γ)] *
        (qubitConeBasis θ)ᴴ := by
  rfl

/-- For every $\theta \in \mathbb{R}$, `qubitConeBasis θ` is unitary. -/
theorem qubitConeBasis_mem_unitaryGroup (θ : ℝ) :
    qubitConeBasis θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [qubitConeBasis_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte,
      Complex.star_def, Complex.conj_ofReal, map_neg]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- For all $\theta, \gamma \in \mathbb{R}$, `qubitConeUnitary θ γ` is unitary. -/
theorem qubitConeUnitary_mem_unitaryGroup (θ γ : ℝ) :
    qubitConeUnitary θ γ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hV := qubitConeBasis_mem_unitaryGroup θ
  have hexp : starRingEnd ℂ (Complex.exp (Complex.I * (γ : ℂ))) *
      Complex.exp (Complex.I * (γ : ℂ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hD : Matrix.diagonal ![1, Complex.exp (Complex.I * γ)] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hexp]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hV hD) (conjTranspose_mem_unitaryGroup hV)

private lemma sum_cos_grid_eq_zero {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r < k + 1) :
    (∑ j : Fin (k + 1), ∑ ℓ : Fin (k + 1),
      Real.cos ((r : ℝ) * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ)))) = 0 := by
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / ((k : ℂ) + 1))
  have hk1C : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hz_pow : z ^ (k + 1) = 1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    push_cast
    have hexp : ((k : ℂ) + 1) * (2 * Real.pi * Complex.I * (r : ℂ) / ((k : ℂ) + 1)) =
        ((r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨n, hn⟩ := hz1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : 2 * Real.pi * Complex.I * (r : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) * ((k : ℂ) + 1) := (div_eq_iff hk1C).mp hn
    have hcancel : (r : ℂ) = (n : ℂ) * ((k : ℂ) + 1) :=
      mul_left_cancel₀ h2pi (by linear_combination hmul)
    have hre : (r : ℝ) = (n : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hcancel
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_lt : (r : ℝ) < (k : ℝ) + 1 := by exact_mod_cast hrk
    rcases le_or_gt n 0 with hn0 | hn1
    · have hnR : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr hn0; nlinarith
    · have hnR : (1 : ℝ) ≤ (n : ℝ) := Int.cast_one_le_of_pos hn1; nlinarith
  have hgeom : (∑ ℓ : Fin (k + 1), z ^ (ℓ : ℕ)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    have htel : (∑ m ∈ Finset.range (k + 1), z ^ m) * (z - 1) = z ^ (k + 1) - 1 := by
      have h1 : (∑ m ∈ Finset.range (k + 1), z ^ m) * (z - 1) =
          ∑ m ∈ Finset.range (k + 1), (z ^ (m + 1) - z ^ m) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [pow_succ]; ring
      rw [h1, Finset.sum_range_sub (fun m ↦ z ^ m) (k + 1), pow_zero]
    rw [hz_pow, sub_self] at htel
    exact (mul_eq_zero.mp htel).resolve_right (sub_ne_zero.mpr hz_ne)
  have hterm : ∀ j ℓ : Fin (k + 1),
      (Real.cos ((r : ℝ) * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ))) : ℂ) =
        (1 / 2 : ℂ) * (z ^ (ℓ : ℕ) * (z⁻¹) ^ (j : ℕ) + (z⁻¹) ^ (ℓ : ℕ) * z ^ (j : ℕ)) := by
    intro j ℓ
    have harg : (Complex.I * (((r : ℝ) * (2 * Real.pi / ((k : ℝ) + 1)) *
        ((ℓ : ℝ) - (j : ℝ)) : ℝ) : ℂ)) =
        (ℓ : ℕ) * (2 * Real.pi * Complex.I * (r : ℂ) / ((k : ℂ) + 1)) -
        (j : ℕ) * (2 * Real.pi * Complex.I * (r : ℂ) / ((k : ℂ) + 1)) := by
      push_cast; field_simp
    have hexp1 : Complex.exp (Complex.I * (((r : ℝ) * (2 * Real.pi / ((k : ℝ) + 1)) *
        ((ℓ : ℝ) - (j : ℝ)) : ℝ) : ℂ)) = z ^ (ℓ : ℕ) * (z⁻¹) ^ (j : ℕ) := by
      rw [harg, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul,
        Complex.exp_nat_mul, inv_pow]
    have hexp2 : Complex.exp (-(Complex.I * (((r : ℝ) * (2 * Real.pi / ((k : ℝ) + 1)) *
        ((ℓ : ℝ) - (j : ℝ)) : ℝ) : ℂ))) = (z⁻¹) ^ (ℓ : ℕ) * z ^ (j : ℕ) := by
      rw [Complex.exp_neg, hexp1, mul_inv, inv_pow, ← inv_pow, inv_inv, mul_comm]
    rw [Complex.ofReal_cos, Complex.cos,
      show -(((r : ℝ) * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ)) : ℝ) : ℂ) *
        Complex.I = -(Complex.I * (((r : ℝ) * (2 * Real.pi / ((k : ℝ) + 1)) *
        ((ℓ : ℝ) - (j : ℝ)) : ℝ) : ℂ)) by ring,
      mul_comm _ Complex.I, hexp1, hexp2]
    ring
  have hsumC : (∑ j : Fin (k + 1), ∑ ℓ : Fin (k + 1),
      (Real.cos ((r : ℝ) * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ))) : ℂ)) = 0 := by
    rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ hterm j ℓ]
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hgeom, zero_mul,
      zero_add, mul_zero]
  simp_rw [← Complex.ofReal_sum] at hsumC
  exact Complex.ofReal_injective hsumC

private lemma normSq_ofReal_add_mul_I (x y z w : ℝ) :
    ‖((x : ℂ) + (y : ℂ) * ((z : ℂ) + (w : ℂ) * Complex.I))‖ ^ 2 =
      (x + y * z) ^ 2 + (y * w) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

private lemma qubitConeUnitary_inner_sq (θ γ : ℝ) (j ℓ : ℕ) :
    ‖⟪matColState ((qubitConeUnitary θ γ) ^ j) 0,
      matColState ((qubitConeUnitary θ γ) ^ ℓ) 0⟫_ℂ‖ ^ 2 =
      1 - Real.sin θ ^ 2 * (1 - Real.cos (γ * ((ℓ : ℝ) - (j : ℝ)))) / 2 := by
  have hV := qubitConeBasis_mem_unitaryGroup θ
  let lam : Fin 2 → ℂ := ![1, Complex.exp (Complex.I * γ)]
  rw [qubitConeUnitary_def, unitary_diag_pow hV lam j, unitary_diag_pow hV lam ℓ,
    inner_matColState]
  have hVhV : (qubitConeBasis θ)ᴴ * qubitConeBasis θ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hV
  have hprod : (qubitConeBasis θ * Matrix.diagonal (fun α ↦ lam α ^ j) *
      (qubitConeBasis θ)ᴴ)ᴴ *
      (qubitConeBasis θ * Matrix.diagonal (fun α ↦ lam α ^ ℓ) * (qubitConeBasis θ)ᴴ) =
      qubitConeBasis θ * Matrix.diagonal (fun α ↦ star (lam α ^ j) * lam α ^ ℓ) *
        (qubitConeBasis θ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose]
    calc qubitConeBasis θ * (Matrix.diagonal (star fun α ↦ lam α ^ j) * (qubitConeBasis θ)ᴴ) *
          (qubitConeBasis θ * Matrix.diagonal (fun α ↦ lam α ^ ℓ) * (qubitConeBasis θ)ᴴ)
      _ = qubitConeBasis θ * Matrix.diagonal (star fun α ↦ lam α ^ j) *
            ((qubitConeBasis θ)ᴴ * qubitConeBasis θ) * Matrix.diagonal (fun α ↦ lam α ^ ℓ) *
            (qubitConeBasis θ)ᴴ := by simp only [Matrix.mul_assoc]
      _ = qubitConeBasis θ *
            (Matrix.diagonal (star fun α ↦ lam α ^ j) * Matrix.diagonal (fun α ↦ lam α ^ ℓ)) *
            (qubitConeBasis θ)ᴴ := by
          rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = qubitConeBasis θ * Matrix.diagonal (fun α ↦ star (lam α ^ j) * lam α ^ ℓ) *
            (qubitConeBasis θ)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]; rfl
  rw [hprod]
  have hentry : (qubitConeBasis θ * Matrix.diagonal (fun α ↦ star (lam α ^ j) * lam α ^ ℓ) *
      (qubitConeBasis θ)ᴴ) 0 0 =
      ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) +
        ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (γ * ((ℓ : ℝ) - (j : ℝ)))) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, qubitConeBasis_def, Matrix.diagonal,
      Matrix.conjTranspose_apply, lam, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero,
      zero_ne_one, ↓reduceIte, one_pow, mul_one, mul_zero, add_zero, zero_add,
      Complex.star_def, Complex.conj_ofReal, map_one]
    have hexp : starRingEnd ℂ (Complex.exp (Complex.I * (γ : ℂ)) ^ j) *
        Complex.exp (Complex.I * (γ : ℂ)) ^ ℓ =
        Complex.exp (Complex.I * (γ * ((ℓ : ℝ) - (j : ℝ)))) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
      push_cast; ring
    rw [hexp, Complex.ofReal_pow, Complex.ofReal_pow]
    ring
  rw [hentry, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, normSq_ofReal_add_mul_I]
  have hcs1 := Real.cos_sq_add_sin_sq (θ / 2)
  have hcs2 := Real.cos_sq_add_sin_sq (γ * ((ℓ : ℝ) - (j : ℝ)))
  have hsin_half : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [two_mul] using Real.sin_two_mul (θ / 2)
  rw [hsin_half]
  linear_combination
    (Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 + 1) * hcs1 +
    (Real.sin (θ / 2) ^ 4) * hcs2

/-- **Appendix A frame potential formula**: for $k \ge 2$ and
$\gamma = \frac{2\pi}{k+1}$, the order-3 frame potential of `qubitConeUnitary θ γ` equals
$\frac{1}{2}\left(1 - \frac{3}{2}\sin^2\theta + \frac{9}{8}\sin^4\theta\right)$. -/
theorem framePotential_three_qubitConeUnitary {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    framePotential 3 Finset.univ
      (cyclicMeasurementVectors 2 k (qubitConeUnitary θ (2 * Real.pi / ((k : ℝ) + 1)))) =
    (1 / 2 : ℝ) * (1 - (3 / 2 : ℝ) * Real.sin θ ^ 2 + (9 / 8 : ℝ) * Real.sin θ ^ 4) := by
  let γ : ℝ := 2 * Real.pi / ((k : ℝ) + 1)
  have hU := qubitConeUnitary_mem_unitaryGroup θ γ
  have hfp2 : framePotential 2 Finset.univ (cyclicMeasurementVectors 2 k (qubitConeUnitary θ γ)) =
      1 / 2 - (1 / 2 : ℝ) * Real.sin θ ^ 2 + (3 / 8 : ℝ) * Real.sin θ ^ 4 := by
    rw [framePotential_def, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, cyclicMeasurementVectors_apply]
    have hreord : ∀ j : Fin (k + 1),
        (∑ α : Fin 2, ∑ ℓ : Fin (k + 1), ∑ β : Fin 2,
          ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) α,
            matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) β⟫_ℂ‖ ^ (2 * 2)) =
        ∑ ℓ : Fin (k + 1), ∑ α : Fin 2, ∑ β : Fin 2,
          ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) α,
            matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) β⟫_ℂ‖ ^ (2 * 2) := fun j ↦ by
      rw [Finset.sum_comm]
    simp_rw [hreord]
    have hinner : ∀ j ℓ : Fin (k + 1),
        (∑ α : Fin 2, ∑ β : Fin 2,
          ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) α,
            matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) β⟫_ℂ‖ ^ (2 * 2)) =
        2 - 2 * Real.sin θ ^ 2 + (3 / 2 : ℝ) * Real.sin θ ^ 4 +
          (2 * Real.sin θ ^ 2 - 2 * Real.sin θ ^ 4) *
            Real.cos (1 * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ))) +
          ((1 / 2 : ℝ) * Real.sin θ ^ 4) *
            Real.cos (2 * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ))) := by
      intro j ℓ
      let W : Matrix (Fin 2) (Fin 2) ℂ :=
        ((qubitConeUnitary θ γ) ^ (j : ℕ))ᴴ * (qubitConeUnitary θ γ) ^ (ℓ : ℕ)
      have hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
        Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup (Submonoid.pow_mem _ hU (j : ℕ)))
          (Submonoid.pow_mem _ hU (ℓ : ℕ))
      have hbist := mem_doublyStochastic_iff_sum.mp
        ((isUnistochastic_iff).mp (isUnistochastic_entrywiseNormSq hW)).1
      have hp_eq : ∀ α β : Fin 2,
          ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) α,
            matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) β⟫_ℂ‖ ^ 2 = ‖W α β‖ ^ 2 :=
        fun α β ↦ by simp only [inner_matColState, W]
      have hr0 : ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 0,
          matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 0⟫_ℂ‖ ^ 2 +
          ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 0,
            matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 1⟫_ℂ‖ ^ 2 = 1 := by
        simpa [hp_eq, Fin.sum_univ_two] using hbist.2.1 0
      have hc0 : ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 0,
          matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 0⟫_ℂ‖ ^ 2 +
          ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 1,
            matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 0⟫_ℂ‖ ^ 2 = 1 := by
        simpa [hp_eq, Fin.sum_univ_two] using hbist.2.2 0
      have hc1 : ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 0,
          matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 1⟫_ℂ‖ ^ 2 +
          ‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 1,
            matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 1⟫_ℂ‖ ^ 2 = 1 := by
        simpa [hp_eq, Fin.sum_univ_two] using hbist.2.2 1
      have hp00 := qubitConeUnitary_inner_sq θ γ (j : ℕ) (ℓ : ℕ)
      have hcos2 : Real.cos (2 * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ))) =
          2 * Real.cos (γ * ((ℓ : ℝ) - (j : ℝ))) ^ 2 - 1 := by
        have h := Real.cos_two_mul (γ * ((ℓ : ℝ) - (j : ℝ)))
        have harg : 2 * (γ * ((ℓ : ℝ) - (j : ℝ))) =
            2 * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ)) := by dsimp only [γ]; ring
        rwa [harg] at h
      have hcos1 : Real.cos (1 * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ))) =
          Real.cos (γ * ((ℓ : ℝ) - (j : ℝ))) := by dsimp only [γ]; ring_nf
      simp only [Fin.sum_univ_two]
      rw [hcos1, hcos2]
      have hid := bistochastic2_sq_eq
        (‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 0,
          matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 0⟫_ℂ‖ ^ 2)
        (‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 0,
          matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 1⟫_ℂ‖ ^ 2)
        (‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 1,
          matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 0⟫_ℂ‖ ^ 2)
        (‖⟪matColState ((qubitConeUnitary θ γ) ^ (j : ℕ)) 1,
          matColState ((qubitConeUnitary θ γ) ^ (ℓ : ℕ)) 1⟫_ℂ‖ ^ 2)
        (Real.sin θ ^ 2) (Real.cos (γ * ((ℓ : ℝ) - (j : ℝ)))) hr0 hc0 hc1 hp00
      linarith [show ∀ z : ℂ, ‖z‖ ^ (2 * 2) = (‖z‖ ^ 2) ^ 2 from fun z ↦ by ring]
    have hgrid1 : (∑ j : Fin (k + 1), ∑ ℓ : Fin (k + 1),
        Real.cos (1 * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ)))) = 0 := by
      simpa using sum_cos_grid_eq_zero (by omega : 1 ≤ 1) (by omega : 1 < k + 1)
    have hgrid2 : (∑ j : Fin (k + 1), ∑ ℓ : Fin (k + 1),
        Real.cos (2 * (2 * Real.pi / ((k : ℝ) + 1)) * ((ℓ : ℝ) - (j : ℝ)))) = 0 := by
      simpa using sum_cos_grid_eq_zero (by omega : 1 ≤ 2) (by omega : 2 < k + 1)
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hgrid1, hgrid2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero,
      add_zero]
    push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  rw [framePotential_three_eq_of_unitary_two hU k, hfp2]
  ring

/-- **Appendix A design characterization**: for $k \ge 2$, the Bloch-cone unitary
`qubitConeUnitary θ (2 * π / (k + 1))` generates a cyclic $3$-design (and $2$-design) if and only
if $\sin^2 \theta = \frac{2}{3}$, achieving the global minimum $\frac{1}{4}$ of the order-3 frame
potential. -/
theorem isCyclicDesign_three_qubitConeUnitary_iff {k : ℕ} (hk : 2 ≤ k) (θ : ℝ) :
    IsCyclicDesign 2 k 3 (qubitConeUnitary θ (2 * Real.pi / ((k : ℝ) + 1))) ↔
      Real.sin θ ^ 2 = 2 / 3 := by
  rw [isCyclicDesign_iff_welchBound_eq (by omega) _]
  refine ⟨fun ⟨_, hfp⟩ ↦ ?_, fun hsin ↦ ⟨qubitConeUnitary_mem_unitaryGroup _ _, ?_⟩⟩
  · rw [framePotential_three_qubitConeUnitary hk θ, welchBound_def] at hfp
    norm_num at hfp
    have hsq : (Real.sin θ ^ 2 - 2 / 3) ^ 2 = 0 := by
      linarith [show (Real.sin θ ^ 2 - 2 / 3) ^ 2 =
        Real.sin θ ^ 4 - (4 / 3) * Real.sin θ ^ 2 + 4 / 9 by ring]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rw [framePotential_three_qubitConeUnitary hk θ,
      show Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 by ring, hsin, welchBound_def]
    norm_num

end QubitCyclicUpgrade

/-! ### 4. Open Conjectures and Implication (Conjectures 16, 17, 21, and Conjecture 28) -/

section OpenConjectures

/-- **Conjecture 16** (`Section 3.1` of `arXiv:2404.18847v4`): for every $d \ge 3$, there is no
$d$-point simplex $3$-design in $\Delta_d$. -/
def NoSimplexThreeDesignConjecture : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ {ι : Type} (s : Finset ι) (p : ι → Fin d → ℝ),
    s.card = d → ¬ IsSimplexDesign d 3 s p

/-- Definitional unfolding of `NoSimplexThreeDesignConjecture`. -/
lemma noSimplexThreeDesignConjecture_def :
    NoSimplexThreeDesignConjecture =
      (∀ d : ℕ, 3 ≤ d → ∀ {ι : Type} (s : Finset ι) (p : ι → Fin d → ℝ),
        s.card = d → ¬ IsSimplexDesign d 3 s p) := by
  rfl

/-- Characterization of `NoSimplexThreeDesignConjecture`. -/
@[simp, grind =] lemma noSimplexThreeDesignConjecture_iff :
    NoSimplexThreeDesignConjecture ↔
      ∀ d : ℕ, 3 ≤ d → ∀ {ι : Type} (s : Finset ι) (p : ι → Fin d → ℝ),
        s.card = d → ¬ IsSimplexDesign d 3 s p := by
  exact Iff.rfl

/-- **Conjecture 17** (`\label{always_2-design}` of `arXiv:2404.18847v4`): for every $d \ge 3$,
every cyclic $t$-design has degree $t \le 2$. -/
def CyclicDesignDegreeLeTwoConjecture : Prop :=
  ∀ d k t : ℕ, 3 ≤ d → ∀ U : Matrix (Fin d) (Fin d) ℂ, IsCyclicDesign d k t U → t ≤ 2

/-- Definitional unfolding of `CyclicDesignDegreeLeTwoConjecture`. -/
lemma cyclicDesignDegreeLeTwoConjecture_def :
    CyclicDesignDegreeLeTwoConjecture =
      (∀ d k t : ℕ, 3 ≤ d → ∀ U : Matrix (Fin d) (Fin d) ℂ,
        IsCyclicDesign d k t U → t ≤ 2) := by
  rfl

/-- Characterization of `CyclicDesignDegreeLeTwoConjecture`. -/
@[simp, grind =] lemma cyclicDesignDegreeLeTwoConjecture_iff :
    CyclicDesignDegreeLeTwoConjecture ↔
      ∀ d k t : ℕ, 3 ≤ d → ∀ U : Matrix (Fin d) (Fin d) ℂ, IsCyclicDesign d k t U → t ≤ 2 := by
  exact Iff.rfl

/-- **Conjecture 21** (`\label{conj:all_dim}` of `arXiv:2404.18847v4`): cyclic $2$-designs exist
in every dimension $d \ge 2$. -/
def CyclicTwoDesignAllDimConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ), IsCyclicDesign d k 2 U

/-- Definitional unfolding of `CyclicTwoDesignAllDimConjecture`. -/
lemma cyclicTwoDesignAllDimConjecture_def :
    CyclicTwoDesignAllDimConjecture =
      (∀ d : ℕ, 2 ≤ d → ∃ (k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ),
        IsCyclicDesign d k 2 U) := by
  rfl

/-- Characterization of `CyclicTwoDesignAllDimConjecture`. -/
@[simp, grind =] lemma cyclicTwoDesignAllDimConjecture_iff :
    CyclicTwoDesignAllDimConjecture ↔
      ∀ d : ℕ, 2 ≤ d → ∃ (k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ), IsCyclicDesign d k 2 U := by
  exact Iff.rfl

/-- **Conjecture 28** (`Appendix D` of `arXiv:2404.18847v4`): for every $d \ge 1$ and every even
$t$, any simplex $t$-design in $\Delta_d$ has cardinality at least $\binom{d + t/2 - 1}{t/2}$. -/
def SimplexDesignCardLowerBoundConjecture : Prop :=
  ∀ d t : ℕ, 1 ≤ d → Even t → ∀ {ι : Type} (s : Finset ι) (p : ι → Fin d → ℝ),
    IsSimplexDesign d t s p → Nat.choose (d + t / 2 - 1) (t / 2) ≤ s.card

/-- Definitional unfolding of `SimplexDesignCardLowerBoundConjecture`. -/
lemma simplexDesignCardLowerBoundConjecture_def :
    SimplexDesignCardLowerBoundConjecture =
      (∀ d t : ℕ, 1 ≤ d → Even t → ∀ {ι : Type} (s : Finset ι) (p : ι → Fin d → ℝ),
        IsSimplexDesign d t s p → Nat.choose (d + t / 2 - 1) (t / 2) ≤ s.card) := by
  rfl

/-- Characterization of `SimplexDesignCardLowerBoundConjecture`. -/
@[simp, grind =] lemma simplexDesignCardLowerBoundConjecture_iff :
    SimplexDesignCardLowerBoundConjecture ↔
      ∀ d t : ℕ, 1 ≤ d → Even t → ∀ {ι : Type} (s : Finset ι) (p : ι → Fin d → ℝ),
        IsSimplexDesign d t s p → Nat.choose (d + t / 2 - 1) (t / 2) ≤ s.card := by
  exact Iff.rfl

/-- **Implication between Conjecture 16 and Conjecture 17** (`Section 3.1` of
`arXiv:2404.18847v4`): nonexistence of $d$-point simplex $3$-designs for $d \ge 3$ implies that
every cyclic $t$-design in dimension $d \ge 3$ has $t \le 2$. -/
theorem noSimplexThreeDesignConjecture_implies_cyclic_deg_le_two
    (hconj : NoSimplexThreeDesignConjecture) : CyclicDesignDegreeLeTwoConjecture := by
  intro d k t hd U hU
  by_contra ht
  have ht3 : 3 ≤ t := by omega
  have hU3 : IsCyclicDesign d k 3 U := isCyclicDesign_mono ht3 hU
  have hU3' := (isCyclicDesign_iff d k 3 U).mp hU3
  obtain ⟨V, lam, hV, hlam, hU_diag⟩ := exists_unitary_diagonal_of_mem_unitaryGroup hU3'.1
  have hsimp3 := hU3.isSimplexDesign_eigenbasis_decohere hU_diag hV hlam
  exact hconj d hd Finset.univ _ (Finset.card_fin d) hsimp3

end OpenConjectures

end Papers.arxiv_2404_18847
