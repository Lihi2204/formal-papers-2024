module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Bruce Fang, Pico Gilman, Raul
   Marquez, Steven J. Miller, Beni Prapashtica, Daeyoung Son, Saad Waheed, Janine Wang, "A
   closed formula for linear recurrences with constant coefficients", arXiv:2408.12660v2,
   https://arxiv.org/abs/2408.12660v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.Algebra.LinearRecurrence.Companion
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import Mathlib.Algebra.LinearRecurrence

/-!
# Core Definitions for Closed-Form Linear Recurrences

This module defines the paper's coefficients, `(a_1, ..., a_j)`-nacci sequence, reversed companion
matrix, auxiliary root-coefficient sums `s_{r,k,h}` and normalization factors `N_r`, and the
explicit subset-sum coefficient formula `\kappa_{r,i}` on `Mathlib.Algebra.LinearRecurrence`.

## Main declarations

* `Papers.«arxiv-2408.12660».paperCoeff`: 1-indexed recurrence coefficients `a_ℓ` associated to
  `E : LinearRecurrence R`.
* `Papers.«arxiv-2408.12660».nacciSeq`: the `(a_1, ..., a_j)`-nacci sequence `F_n^{(a_1,...,a_j)}`
  (`Definition \ref{S_nacci}`).
* `Papers.«arxiv-2408.12660».companionQ`: the `j × j` companion matrix `Q(a_1, ..., a_j)`.
* `Papers.«arxiv-2408.12660».rootCoeffS`: the coefficient sum `s_{r,k,h}`.
* `Papers.«arxiv-2408.12660».normFactorN`: the normalization factor `N_r`.
* `Papers.«arxiv-2408.12660».kappaSubsets`, `Papers.«arxiv-2408.12660».closedKappaTerm`,
  `Papers.«arxiv-2408.12660».closedKappa`: the explicit subset formula for `\kappa_{r,i}`.
* `Papers.«arxiv-2408.12660».binetPoly`: the characteristic-root polynomial `p_r^u(X)`.
* `Papers.«arxiv-2408.12660».closedKappaRec`: recursive relation characterizing `\kappa_{r,i}`.

## Source correspondence

* `S_nacci`: `Papers.«arxiv-2408.12660».nacciSeq`, `nacciSeq_isSolution`, `nacciSeq_lt`,
  `nacciSeq_pred_order`
* `main_theorem`: `Papers.«arxiv-2408.12660».rootCoeffS`, `normFactorN`, `closedKappa`,
  `binetPoly`
* `thm:mtp`: `Papers.«arxiv-2408.12660».companionQ`
* `kappa_recurrence`: `Papers.«arxiv-2408.12660».closedKappaRec`
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2408_12660

section Coefficients

variable {R : Type*} [CommRing R]

/-- The 1-indexed recurrence coefficient `a_ℓ` of `E : LinearRecurrence R`, equal to
`E.coeffs ⟨E.order - ℓ, _⟩` for `1 ≤ ℓ ≤ E.order` and `0` otherwise. -/
def paperCoeff (E : LinearRecurrence R) (ℓ : ℕ) : R :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ E.order then E.coeffs ⟨E.order - ℓ, by omega⟩ else 0

/-- Defining formula for `paperCoeff`. -/
theorem paperCoeff_def (E : LinearRecurrence R) (ℓ : ℕ) :
    paperCoeff E ℓ =
      if h : 1 ≤ ℓ ∧ ℓ ≤ E.order then E.coeffs ⟨E.order - ℓ, by omega⟩ else 0 := by
  rfl

@[simp]
theorem paperCoeff_zero (E : LinearRecurrence R) : paperCoeff E 0 = 0 := by
  simp [paperCoeff_def]

@[simp]
theorem paperCoeff_of_gt {E : LinearRecurrence R} {ℓ : ℕ} (h : E.order < ℓ) :
    paperCoeff E ℓ = 0 := by
  rw [paperCoeff_def, dite_eq_right]
  intro hle
  omega

@[simp]
theorem paperCoeff_of_pos_le {E : LinearRecurrence R} {ℓ : ℕ} (h₁ : 1 ≤ ℓ) (h₂ : ℓ ≤ E.order) :
    paperCoeff E ℓ = E.coeffs ⟨E.order - ℓ, by omega⟩ := by
  rw [paperCoeff_def, dite_eq_left ⟨h₁, h₂⟩]

/-- Expressing `E.coeffs i` in terms of `paperCoeff E`. -/
theorem coeffs_eq_paperCoeff (E : LinearRecurrence R) (i : Fin E.order) :
    E.coeffs i = paperCoeff E (E.order - i) := by
  have hi := i.isLt
  rw [paperCoeff_of_pos_le (by omega) (by omega)]
  congr 1
  ext
  simp only
  omega

private lemma sum_fin_eq_sum_Icc {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    ∑ i : Fin d, f i = ∑ ℓ ∈ Finset.Icc 1 d, f (d - ℓ) := by
  refine Finset.sum_bij (fun (i : Fin d) _ ↦ d - i) ?_ ?_ ?_ ?_
  · intro i _
    have hi := i.isLt
    simp only [Finset.mem_Icc]
    omega
  · intro i₁ _ i₂ _ heq
    have h1 := i₁.isLt
    have h2 := i₂.isLt
    ext
    omega
  · intro ℓ hℓ
    simp only [Finset.mem_Icc] at hℓ
    refine ⟨⟨d - ℓ, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · intro i _
    have hi := i.isLt
    congr 1
    omega

/-- Rewriting the `IsSolution` recurrence in 1-indexed paper form
`∑ ℓ ∈ Icc 1 j, a_ℓ c_{n+j-ℓ}`. -/
theorem isSolution_iff_sum_paperCoeff (E : LinearRecurrence R) (c : ℕ → R) :
    E.IsSolution c ↔
      ∀ n : ℕ, c (n + E.order) =
        ∑ ℓ ∈ Finset.Icc 1 E.order, paperCoeff E ℓ * c (n + E.order - ℓ) := by
  have hsum (n : ℕ) :
      ∑ i : Fin E.order, E.coeffs i * c (n + i) =
        ∑ ℓ ∈ Finset.Icc 1 E.order, paperCoeff E ℓ * c (n + E.order - ℓ) := by
    calc ∑ i : Fin E.order, E.coeffs i * c (n + i)
        = ∑ i : Fin E.order, paperCoeff E (E.order - i) * c (n + i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [coeffs_eq_paperCoeff]
      _ = ∑ ℓ ∈ Finset.Icc 1 E.order,
            paperCoeff E (E.order - (E.order - ℓ)) * c (n + (E.order - ℓ)) :=
          sum_fin_eq_sum_Icc E.order fun k ↦ paperCoeff E (E.order - k) * c (n + k)
      _ = ∑ ℓ ∈ Finset.Icc 1 E.order, paperCoeff E ℓ * c (n + E.order - ℓ) := by
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          simp only [Finset.mem_Icc] at hℓ
          rw [Nat.sub_sub_self hℓ.2, Nat.add_sub_assoc hℓ.2]
  constructor <;> intro h n
  · rw [h n, hsum n]
  · rw [h n, ← hsum n]

/-- The characteristic polynomial of `E` in 1-indexed paper form:
`X ^ j - ∑ ℓ ∈ Icc 1 j, monomial (j - ℓ) a_ℓ`. -/
theorem charPoly_eq_X_pow_sub_sum_paperCoeff (E : LinearRecurrence R) :
    E.charPoly = Polynomial.X ^ E.order -
      ∑ ℓ ∈ Finset.Icc 1 E.order, Polynomial.monomial (E.order - ℓ) (paperCoeff E ℓ) := by
  rw [LinearRecurrence.charPoly, Polynomial.monomial_one_right_eq_X_pow]
  congr 1
  calc ∑ i : Fin E.order, Polynomial.monomial (i : ℕ) (E.coeffs i)
      = ∑ i : Fin E.order, Polynomial.monomial (i : ℕ) (paperCoeff E (E.order - i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeffs_eq_paperCoeff]
    _ = ∑ ℓ ∈ Finset.Icc 1 E.order,
          Polynomial.monomial (E.order - ℓ) (paperCoeff E (E.order - (E.order - ℓ))) :=
        sum_fin_eq_sum_Icc E.order fun k ↦ Polynomial.monomial k (paperCoeff E (E.order - k))
    _ = ∑ ℓ ∈ Finset.Icc 1 E.order, Polynomial.monomial (E.order - ℓ) (paperCoeff E ℓ) := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Nat.sub_sub_self (Finset.mem_Icc.mp hℓ).2]

/-- The reciprocal characteristic polynomial `E.denomPoly` in 1-indexed paper form:
`1 - ∑ ℓ ∈ Icc 1 j, monomial ℓ a_ℓ`. -/
theorem denomPoly_eq_one_sub_sum_paperCoeff (E : LinearRecurrence R) :
    E.denomPoly = 1 - ∑ ℓ ∈ Finset.Icc 1 E.order, Polynomial.monomial ℓ (paperCoeff E ℓ) := by
  rw [LinearRecurrence.denomPoly_def]
  congr 1
  calc ∑ i : Fin E.order, Polynomial.monomial (E.order - (i : ℕ)) (E.coeffs i)
      = ∑ i : Fin E.order,
          Polynomial.monomial (E.order - (i : ℕ)) (paperCoeff E (E.order - i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeffs_eq_paperCoeff]
    _ = ∑ ℓ ∈ Finset.Icc 1 E.order,
          Polynomial.monomial (E.order - (E.order - ℓ))
            (paperCoeff E (E.order - (E.order - ℓ))) :=
        sum_fin_eq_sum_Icc E.order fun k ↦
          Polynomial.monomial (E.order - k) (paperCoeff E (E.order - k))
    _ = ∑ ℓ ∈ Finset.Icc 1 E.order, Polynomial.monomial ℓ (paperCoeff E ℓ) := by
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [Nat.sub_sub_self (Finset.mem_Icc.mp hℓ).2]

end Coefficients

section NacciAndCompanion

variable {R : Type*} [CommRing R]

/-- Initial vector for the `(a_1, ..., a_j)`-nacci sequence: `0` on `0, ..., j - 2` and `1` at
`j - 1`. -/
def nacciInit (E : LinearRecurrence R) : Fin E.order → R :=
  fun i ↦ if (i : ℕ) + 1 = E.order then 1 else 0

/-- Defining formula for `nacciInit`. -/
theorem nacciInit_def (E : LinearRecurrence R) :
    nacciInit E = fun i : Fin E.order ↦ if (i : ℕ) + 1 = E.order then 1 else 0 := by
  rfl

@[simp]
theorem nacciInit_apply (E : LinearRecurrence R) (i : Fin E.order) :
    nacciInit E i = if (i : ℕ) + 1 = E.order then 1 else 0 := by
  rfl

/-- The `(a_1, ..., a_j)`-nacci sequence `F_n^{(a_1,...,a_j)}`, defined via `E.mkSol` with
initial conditions `F_0 = ... = F_{j-2} = 0` and `F_{j-1} = 1`. -/
noncomputable def nacciSeq (E : LinearRecurrence R) : ℕ → R :=
  E.mkSol (nacciInit E)

/-- Unfolding identity for `nacciSeq`. -/
theorem nacciSeq_def (E : LinearRecurrence R) :
    nacciSeq E = E.mkSol (nacciInit E) := by
  rfl

/-- The `(a_1, ..., a_j)`-nacci sequence is a solution of `E`. -/
theorem nacciSeq_isSolution (E : LinearRecurrence R) : E.IsSolution (nacciSeq E) :=
  E.is_sol_mkSol (nacciInit E)

/-- For `n < E.order - 1`, `nacciSeq E n = 0`. -/
@[simp]
theorem nacciSeq_lt {E : LinearRecurrence R} {n : ℕ} (hn : n < E.order - 1) :
    nacciSeq E n = 0 := by
  have hlt : n < E.order := by omega
  have hne : n + 1 ≠ E.order := by omega
  rw [nacciSeq_def]
  change E.mkSol (nacciInit E) (⟨n, hlt⟩ : Fin E.order) = 0
  rw [E.mkSol_eq_init, nacciInit_apply, ite_eq_right]
  intro h
  exact hne h

/-- For `0 < E.order`, `nacciSeq E (E.order - 1) = 1`. -/
@[simp]
theorem nacciSeq_pred_order {E : LinearRecurrence R} (h : 0 < E.order) :
    nacciSeq E (E.order - 1) = 1 := by
  have hlt : E.order - 1 < E.order := Nat.sub_lt h one_pos
  have heq : E.order - 1 + 1 = E.order := Nat.sub_add_cancel h
  rw [nacciSeq_def]
  change E.mkSol (nacciInit E) (⟨E.order - 1, hlt⟩ : Fin E.order) = 1
  rw [E.mkSol_eq_init, nacciInit_apply, ite_eq_left heq]

/-- Recurrence relation for `nacciSeq` at index `n + E.order`. -/
theorem nacciSeq_add_order (E : LinearRecurrence R) (n : ℕ) :
    nacciSeq E (n + E.order) =
      ∑ ℓ ∈ Finset.Icc 1 E.order, paperCoeff E ℓ * nacciSeq E (n + E.order - ℓ) :=
  (isSolution_iff_sum_paperCoeff E (nacciSeq E)).mp (nacciSeq_isSolution E) n

/-- The `j × j` companion matrix `Q(a_1, ..., a_j)` from the paper, whose top row is
`(a_1, ..., a_j)` and subdiagonal rows shift downward. -/
def companionQ (E : LinearRecurrence R) : Matrix (Fin E.order) (Fin E.order) R :=
  Matrix.of fun (i j : Fin E.order) ↦
    if (i : ℕ) = 0 then paperCoeff E ((j : ℕ) + 1)
    else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Defining formula for `companionQ`. -/
theorem companionQ_def (E : LinearRecurrence R) :
    companionQ E = Matrix.of fun (i j : Fin E.order) ↦
      if (i : ℕ) = 0 then paperCoeff E ((j : ℕ) + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rfl

@[simp]
theorem companionQ_apply (E : LinearRecurrence R) (i j : Fin E.order) :
    companionQ E i j =
      if (i : ℕ) = 0 then paperCoeff E ((j : ℕ) + 1)
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  rfl

/-- Top row of `companionQ E` equals `paperCoeff E (j + 1)`. -/
theorem companionQ_zero_row (E : LinearRecurrence R) {i j : Fin E.order} (hi : (i : ℕ) = 0) :
    companionQ E i j = paperCoeff E ((j : ℕ) + 1) := by
  simp [hi]

/-- Sub-top rows of `companionQ E` have `1` on the subdiagonal and `0` elsewhere. -/
theorem companionQ_succ_row (E : LinearRecurrence R) {i j : Fin E.order} (hi : (i : ℕ) ≠ 0) :
    companionQ E i j = if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by
  simp [hi]

/-- `companionQ E` is `E.companionMatrix` conjugated by index reversal `Fin.rev`. -/
theorem companionQ_eq_submatrix_companionMatrix (E : LinearRecurrence R) :
    companionQ E = E.companionMatrix.submatrix Fin.rev Fin.rev := by
  ext i j
  rw [Matrix.submatrix_apply, companionQ_apply]
  have hi : (Fin.rev i : ℕ) = E.order - ((i : ℕ) + 1) := Fin.val_rev i
  have hj : (Fin.rev j : ℕ) = E.order - ((j : ℕ) + 1) := Fin.val_rev j
  by_cases hi0 : (i : ℕ) = 0
  · rw [ite_eq_left hi0]
    have hnot : ¬ ((Fin.rev i : ℕ) + 1 < E.order) := by
      have := i.isLt
      omega
    rw [LinearRecurrence.companionMatrix_apply_of_not_lt E hnot, coeffs_eq_paperCoeff]
    congr 1
    have hjlt := j.isLt
    omega
  · rw [ite_eq_right]
    · have hlt : (Fin.rev i : ℕ) + 1 < E.order := by
        have := i.isLt
        omega
      rw [LinearRecurrence.companionMatrix_apply_of_lt E hlt]
      have hiff : (⟨(Fin.rev i : ℕ) + 1, hlt⟩ = Fin.rev j) ↔ ((i : ℕ) = (j : ℕ) + 1) := by
        rw [Fin.ext_iff]
        simp only [hi, hj]
        have hilt := i.isLt
        have hjlt := j.isLt
        omega
      simp only [hiff]
    · exact hi0

end NacciAndCompanion

section KappaDefinitions

variable {K : Type*} [Field K]

/-- The auxiliary root-coefficient sum
`s_{r,k,h} = ∑ ℓ ∈ Icc (max 1 (j - k)) j, choose (k + ℓ) h * a_ℓ * r ^ (-(k + ℓ))`.
For `k < j`, `max 1 (j - k) = j - k`, matching `∑_{ℓ ≥ j - k} \binom{k+ℓ}{h} a_ℓ r^{-k-ℓ}`. -/
noncomputable def rootCoeffS (E : LinearRecurrence K) (r : K) (k h : ℕ) : K :=
  ∑ ℓ ∈ Finset.Icc (max 1 (E.order - k)) E.order,
    (Nat.choose (k + ℓ) h : K) * paperCoeff E ℓ * (r⁻¹) ^ (k + ℓ)

/-- Defining formula for `rootCoeffS`. -/
theorem rootCoeffS_def (E : LinearRecurrence K) (r : K) (k h : ℕ) :
    rootCoeffS E r k h =
      ∑ ℓ ∈ Finset.Icc (max 1 (E.order - k)) E.order,
        (Nat.choose (k + ℓ) h : K) * paperCoeff E ℓ * (r⁻¹) ^ (k + ℓ) := by
  rfl

/-- For `k < E.order`, `rootCoeffS E r k h` reduces to `Icc (E.order - k) E.order`. -/
@[simp]
theorem rootCoeffS_eq_sum_Icc {E : LinearRecurrence K} (r : K) {k : ℕ} (hk : k < E.order)
    (h : ℕ) :
    rootCoeffS E r k h =
      ∑ ℓ ∈ Finset.Icc (E.order - k) E.order,
        (Nat.choose (k + ℓ) h : K) * paperCoeff E ℓ * (r⁻¹) ^ (k + ℓ) := by
  rw [rootCoeffS_def, max_eq_right (by omega)]

/-- The normalization factor
`N_r = (-1)^{m_r - 1} (∑_{ℓ ≥ m_r} \binom{ℓ}{m_r} a_ℓ r^{-ℓ})^{-1}`. -/
noncomputable def normFactorN (E : LinearRecurrence K) (r : K) : K :=
  let m := E.charPoly.rootMultiplicity r
  (-1 : K) ^ (m - 1) *
    (∑ ℓ ∈ Finset.Icc m E.order, (Nat.choose ℓ m : K) * paperCoeff E ℓ * (r⁻¹) ^ ℓ)⁻¹

/-- Defining formula for `normFactorN`. -/
theorem normFactorN_def (E : LinearRecurrence K) (r : K) :
    normFactorN E r =
      (-1 : K) ^ (E.charPoly.rootMultiplicity r - 1) *
        (∑ ℓ ∈ Finset.Icc (E.charPoly.rootMultiplicity r) E.order,
          (Nat.choose ℓ (E.charPoly.rootMultiplicity r) : K) *
            paperCoeff E ℓ * (r⁻¹) ^ ℓ)⁻¹ := by
  rfl

/-- The family of nonempty subsets `{d_1 < ... < d_p} ⊆ {0, ..., i - 1}` with `d_p = i - 1`. -/
def kappaSubsets (i : ℕ) : Finset (Finset ℕ) :=
  (Finset.range i).powerset.filter (fun S ↦ i - 1 ∈ S)

/-- Defining formula for `kappaSubsets`. -/
theorem kappaSubsets_def (i : ℕ) :
    kappaSubsets i = (Finset.range i).powerset.filter (fun S ↦ i - 1 ∈ S) := by
  rfl

@[simp]
theorem mem_kappaSubsets {i : ℕ} {S : Finset ℕ} :
    S ∈ kappaSubsets i ↔ S ⊆ Finset.range i ∧ i - 1 ∈ S := by
  simp [kappaSubsets_def]

@[simp]
theorem kappaSubsets_zero : kappaSubsets 0 = ∅ := by
  ext S
  simp only [mem_kappaSubsets, Finset.range_zero, Finset.subset_empty,
    Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  exact Finset.notMem_empty 0

@[simp]
theorem kappaSubsets_one : kappaSubsets 1 = {{0}} := by
  ext S
  simp only [mem_kappaSubsets, Finset.range_one, Finset.subset_singleton_iff,
    Finset.mem_singleton, tsub_self]
  constructor
  · rintro ⟨rfl | rfl, h0⟩
    · exact absurd h0 (Finset.notMem_empty 0)
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, Finset.mem_singleton_self 0⟩

/-- Single transition factor in the product for `\kappa_{r,i}` between consecutive elements
`d_1 < d_2`:
`∑ k_2 < j, k_2^{m_r - 1 - d_1} r^{k_2} s_{r, k_2, d_2} / ((-1)^{d_1 - 1} (m_r - 1 - d_1)!)`. -/
noncomputable def closedKappaStep (E : LinearRecurrence K) (r : K) (d₁ d₂ : ℕ) : K :=
  let m := E.charPoly.rootMultiplicity r
  ∑ k₂ ∈ Finset.range E.order,
    (k₂ : K) ^ (m - 1 - d₁) * r ^ k₂ * rootCoeffS E r k₂ d₂ /
      ((-1 : K) ^ ((d₁ : ℤ) - 1) * ((m - 1 - d₁).factorial : K))

/-- Defining formula for `closedKappaStep`. -/
theorem closedKappaStep_def (E : LinearRecurrence K) (r : K) (d₁ d₂ : ℕ) :
    closedKappaStep E r d₁ d₂ =
      ∑ k₂ ∈ Finset.range E.order,
        (k₂ : K) ^ (E.charPoly.rootMultiplicity r - 1 - d₁) * r ^ k₂ *
          rootCoeffS E r k₂ d₂ /
          ((-1 : K) ^ ((d₁ : ℤ) - 1) *
            ((E.charPoly.rootMultiplicity r - 1 - d₁).factorial : K)) := by
  rfl

/-- Subset term `\Pi(S)` in the formula for `\kappa_{r,i}`, where `S = {d_1 < ... < d_p}`. -/
noncomputable def closedKappaTerm (E : LinearRecurrence K) (c : ℕ → K) (r : K)
    (S : Finset ℕ) : K :=
  match S.sort (· ≤ ·) with
  | [] => 0
  | d₁ :: rest =>
    (∑ k₁ ∈ Finset.range E.order, c k₁ * rootCoeffS E r k₁ d₁) *
      (((d₁ :: rest).zip rest).map fun p ↦ closedKappaStep E r p.1 p.2).prod

/-- Defining formula for `closedKappaTerm` on a nonempty sorted list `d₁ :: rest`. -/
theorem closedKappaTerm_def (E : LinearRecurrence K) (c : ℕ → K) (r : K) (S : Finset ℕ) :
    closedKappaTerm E c r S =
      match S.sort (· ≤ ·) with
      | [] => 0
      | d₁ :: rest =>
        (∑ k₁ ∈ Finset.range E.order, c k₁ * rootCoeffS E r k₁ d₁) *
          (((d₁ :: rest).zip rest).map fun p ↦ closedKappaStep E r p.1 p.2).prod := by
  rfl

/-- On a singleton `{d}`, `closedKappaTerm` reduces to `∑ k_1 < j, c k_1 * s_{r, k_1, d}`. -/
@[simp]
theorem closedKappaTerm_singleton (E : LinearRecurrence K) (c : ℕ → K) (r : K) (d : ℕ) :
    closedKappaTerm E c r {d} = ∑ k₁ ∈ Finset.range E.order, c k₁ * rootCoeffS E r k₁ d := by
  simp [closedKappaTerm_def]

/-- Explicit closed subset-sum coefficient `\kappa_{r,i}` for root `r` and index `i`. -/
noncomputable def closedKappa (E : LinearRecurrence K) (c : ℕ → K) (r : K) (i : ℕ) : K :=
  ((-1 : K) ^ (i - 1) / ((E.charPoly.rootMultiplicity r - i).factorial : K)) *
    ∑ S ∈ kappaSubsets i, normFactorN E r ^ S.card * closedKappaTerm E c r S

/-- Defining formula for `closedKappa`. -/
theorem closedKappa_def (E : LinearRecurrence K) (c : ℕ → K) (r : K) (i : ℕ) :
    closedKappa E c r i =
      ((-1 : K) ^ (i - 1) / ((E.charPoly.rootMultiplicity r - i).factorial : K)) *
        ∑ S ∈ kappaSubsets i, normFactorN E r ^ S.card * closedKappaTerm E c r S := by
  rfl

/-- The characteristic-root polynomial `p_r^u(X) = ∑_{i=1}^{m_r} \kappa_{r,i} X^{m_r - i}`
associated to a sequence `c` and root `r` of multiplicity `m_r`. -/
noncomputable def binetPoly (E : LinearRecurrence K) (c : ℕ → K) (r : K) : K[X] :=
  ∑ i ∈ Finset.Icc 1 (E.charPoly.rootMultiplicity r),
    Polynomial.monomial (E.charPoly.rootMultiplicity r - i) (closedKappa E c r i)

/-- Defining formula for `binetPoly`. -/
theorem binetPoly_def (E : LinearRecurrence K) (c : ℕ → K) (r : K) :
    binetPoly E c r =
      ∑ i ∈ Finset.Icc 1 (E.charPoly.rootMultiplicity r),
        Polynomial.monomial (E.charPoly.rootMultiplicity r - i) (closedKappa E c r i) := by
  rfl

/-- Evaluation of `binetPoly E c r` at `x : K`. -/
theorem binetPoly_eval (E : LinearRecurrence K) (c : ℕ → K) (r x : K) :
    (binetPoly E c r).eval x =
      ∑ i ∈ Finset.Icc 1 (E.charPoly.rootMultiplicity r),
        closedKappa E c r i * x ^ (E.charPoly.rootMultiplicity r - i) := by
  rw [binetPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_monomial]

/-- The degree of `binetPoly E c r` is strictly less than `E.charPoly.rootMultiplicity r`. -/
theorem binetPoly_degree_lt (E : LinearRecurrence K) (c : ℕ → K) (r : K) :
    (binetPoly E c r).degree < E.charPoly.rootMultiplicity r := by
  rcases Nat.eq_zero_or_pos (E.charPoly.rootMultiplicity r) with hm0 | hm
  · rw [binetPoly_def, hm0]
    simp
  · rw [binetPoly_def]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    exact Polynomial.degree_monomial_le _ _ |>.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.sub_lt hm hi'.1))

/-- For `1 ≤ i ≤ m_r`, the `(m_r - i)`-th coefficient of `binetPoly E c r` is
`closedKappa E c r i`. -/
theorem binetPoly_coeff_sub (E : LinearRecurrence K) (c : ℕ → K) (r : K) {i : ℕ}
    (hi₁ : 1 ≤ i) (hi₂ : i ≤ E.charPoly.rootMultiplicity r) :
    (binetPoly E c r).coeff (E.charPoly.rootMultiplicity r - i) = closedKappa E c r i := by
  rw [binetPoly_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
  · intro j hj hne
    have hj' := Finset.mem_Icc.mp hj
    rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne (by omega)]
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩)).elim

/-- Recursive sequence characterizing `\kappa_{r,i}` (`1 ≤ i ≤ m_r`), returning `0` at `i = 0`. -/
noncomputable def closedKappaRec (E : LinearRecurrence K) (c : ℕ → K) (r : K) : ℕ → K
  | 0 => 0
  | i + 1 =>
    ((-1 : K) ^ i * normFactorN E r /
        ((E.charPoly.rootMultiplicity r - (i + 1)).factorial : K)) *
      ∑ k ∈ Finset.range E.order,
        (c k - (Finset.Ico 1 (i + 1)).attach.sum fun v ↦
          closedKappaRec E c r v.1 * (k : K) ^ (E.charPoly.rootMultiplicity r - v.1) * r ^ k) *
        rootCoeffS E r k i
  decreasing_by
    have hv := (Finset.mem_Ico.mp v.2).2
    omega

/-- Base case `closedKappaRec E c r 0 = 0`. -/
@[simp]
theorem closedKappaRec_zero (E : LinearRecurrence K) (c : ℕ → K) (r : K) :
    closedKappaRec E c r 0 = 0 := by
  rw [closedKappaRec]

/-- Recursive step unfolding `closedKappaRec E c r (i + 1)` over `Finset.Ico 1 (i + 1)`. -/
theorem closedKappaRec_succ (E : LinearRecurrence K) (c : ℕ → K) (r : K) (i : ℕ) :
    closedKappaRec E c r (i + 1) =
      ((-1 : K) ^ i * normFactorN E r /
          ((E.charPoly.rootMultiplicity r - (i + 1)).factorial : K)) *
        ∑ k ∈ Finset.range E.order,
          (c k - ∑ v ∈ Finset.Ico 1 (i + 1),
            closedKappaRec E c r v * (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k) *
          rootCoeffS E r k i := by
  rw [closedKappaRec]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  exact Finset.sum_attach (Finset.Ico 1 (i + 1))
    (fun v ↦ closedKappaRec E c r v * (k : K) ^ (E.charPoly.rootMultiplicity r - v) * r ^ k)

end KappaDefinitions

end Papers.arxiv_2408_12660
