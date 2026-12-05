module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2402_01367.AlternateBase

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Preperiod/Period Polynomials, Periodic Value Formulas, and the Polynomial Matrix Lemma

This module formalizes the preperiod and period polynomials $g_i(X), f_i(X) \in \mathbb{Z}[X]$,
the closed-form value equations `\eqref{eq:expevper}` and `\eqref{eq:Xperiodic}` for eventually
periodic alternate-base expansions, and Lemma 5 (`\label{l:omatici}`) of
`main.tex` (`arXiv:2402.01367`, Section 3).

## Main declarations

* `Papers.«arxiv-2402.01367».altPreperiodPoly`, `Papers.«arxiv-2402.01367».altPeriodPoly`,
  `Papers.«arxiv-2402.01367».eventuallyPeriodic_altSeq_value`,
  `Papers.«arxiv-2402.01367».eventuallyPeriodic_altBlockDigit_value`,
  `Papers.«arxiv-2402.01367».altWeightVec_mem_adjoin`,
  `Papers.«arxiv-2402.01367».altAlphabet_subset_adjoin`
* `Papers.«arxiv-2402.01367».isAlgebraic_altProd_of_poly_matrix`,
  `Papers.«arxiv-2402.01367».mem_adjoin_altProd_of_poly_matrix_rank`,
  `Papers.«arxiv-2402.01367».isAlgebraic_and_mem_adjoin_of_poly_matrix`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Section 3 (`\label{sec:ThmA}`),
  Equations (`\eqref{eq:expevper}`, `\eqref{eq:Xperiodic}`) and Lemma 5 (`\label{l:omatici}`):
  `Papers.«arxiv-2402.01367».altPreperiodPoly`, `Papers.«arxiv-2402.01367».altPeriodPoly`,
  `Papers.«arxiv-2402.01367».eval_altPreperiodPoly`,
  `Papers.«arxiv-2402.01367».eval_altPeriodPoly`,
  `Papers.«arxiv-2402.01367».eventuallyPeriodic_altSeq_value`,
  `Papers.«arxiv-2402.01367».eventuallyPeriodic_altBlockDigit_value`,
  `Papers.«arxiv-2402.01367».altWeightVec_mem_adjoin`,
  `Papers.«arxiv-2402.01367».altAlphabet_subset_adjoin`,
  `Papers.«arxiv-2402.01367».isAlgebraic_altProd_of_poly_matrix`,
  `Papers.«arxiv-2402.01367».mem_adjoin_altProd_of_poly_matrix_rank`,
  `Papers.«arxiv-2402.01367».isAlgebraic_and_mem_adjoin_of_poly_matrix`.
-/

@[expose] public section

namespace Papers.arxiv_2402_01367

open Filter Finset Matrix Numeration Polynomial
open scoped IntermediateField Topology

/-- When every component `B j` belongs to `ℚ⟮altProd B⟯`, every weight component
`altWeightVec B j` belongs to `ℚ⟮altProd B⟯`. -/
theorem altWeightVec_mem_adjoin {p : ℕ} {B : Fin p → ℝ}
    (hmem : ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯) (j : Fin p) :
    altWeightVec B j ∈ ℚ⟮altProd B⟯ := by
  rw [altWeightVec_def]
  exact prod_mem fun i _ ↦ hmem i

/-- When every component `B j` belongs to `ℚ⟮altProd B⟯`, the grouped digit alphabet
`altAlphabet B` is contained in `ℚ⟮altProd B⟯`. -/
theorem altAlphabet_subset_adjoin {p : ℕ} {B : Fin p → ℝ}
    (hmem : ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯) :
    altAlphabet B ⊆ (ℚ⟮altProd B⟯ : Set ℝ) := by
  intro d hd
  rw [mem_altAlphabet_iff] at hd
  obtain ⟨a, _, rfl⟩ := hd
  exact sum_mem fun j _ ↦ mul_mem (natCast_mem _ (a j)) (altWeightVec_mem_adjoin hmem j)

/-- Preperiod polynomial `g_i(X) = ∑ k ∈ Finset.range r, x_{p * k + i} * X^(r - 1 - k)`. -/
noncomputable def altPreperiodPoly {p : ℕ} (x : ℕ → ℕ) (r : ℕ) (i : Fin p) : ℤ[X] :=
  ∑ k ∈ Finset.range r, C (x (k * p + i.val) : ℤ) * X ^ (r - 1 - k)

/-- Definitional expansion of `altPreperiodPoly`. -/
theorem altPreperiodPoly_def {p : ℕ} (x : ℕ → ℕ) (r : ℕ) (i : Fin p) :
    altPreperiodPoly x r i =
      ∑ k ∈ Finset.range r, C (x (k * p + i.val) : ℤ) * X ^ (r - 1 - k) := rfl

/-- Period polynomial `f_i(X) = ∑ k ∈ Finset.range s, x_{p * (r + k) + i} * X^(s - 1 - k)`. -/
noncomputable def altPeriodPoly {p : ℕ} (x : ℕ → ℕ) (r s : ℕ) (i : Fin p) : ℤ[X] :=
  ∑ k ∈ Finset.range s, C (x ((r + k) * p + i.val) : ℤ) * X ^ (s - 1 - k)

/-- Definitional expansion of `altPeriodPoly`. -/
theorem altPeriodPoly_def {p : ℕ} (x : ℕ → ℕ) (r s : ℕ) (i : Fin p) :
    altPeriodPoly x r s i =
      ∑ k ∈ Finset.range s, C (x ((r + k) * p + i.val) : ℤ) * X ^ (s - 1 - k) := rfl

/-- Evaluates `altPreperiodPoly` at `δ : ℝ`. -/
theorem eval_altPreperiodPoly {p : ℕ} (x : ℕ → ℕ) (r : ℕ) (i : Fin p) (δ : ℝ) :
    aeval δ (altPreperiodPoly x r i) =
      ∑ k ∈ Finset.range r, (x (k * p + i.val) : ℝ) * δ ^ (r - 1 - k) := by
  rw [altPreperiodPoly_def]
  simp [map_sum, map_mul, map_pow]

/-- Evaluates `altPeriodPoly` at `δ : ℝ`. -/
theorem eval_altPeriodPoly {p : ℕ} (x : ℕ → ℕ) (r s : ℕ) (i : Fin p) (δ : ℝ) :
    aeval δ (altPeriodPoly x r s i) =
      ∑ k ∈ Finset.range s, (x ((r + k) * p + i.val) : ℝ) * δ ^ (s - 1 - k) := by
  rw [altPeriodPoly_def]
  simp [map_sum, map_mul, map_pow]

/-- Closed-form value formula for an eventually periodic `altSeq B`-representation `x` of `z`
with preperiod `p * r` and period `p * s` (`s > 0`):
`z * δ^r * (δ^s - 1) = ∑ i : Fin p, ((δ^s - 1) * aeval δ (g_i) + aeval δ (f_i)) * v_i`. -/
theorem eventuallyPeriodic_altSeq_value {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {z : ℝ} {x : ℕ → ℕ} (hz : IsCantorRep (altSeq B) z x)
    {r s : ℕ} (hs : 0 < s) (hper : ∀ t ≥ r * p, x (t + s * p) = x t) :
    let δ := altProd B
    z * δ ^ r * (δ ^ s - 1) =
      ∑ i : Fin p,
        ((δ ^ s - 1) * aeval δ (altPreperiodPoly x r i) + aeval δ (altPeriodPoly x r s i)) *
          altWeightVec B i := by
  intro δ
  have hδ : 1 < δ := hB.one_lt_altProd
  have hδ0 : δ ≠ 0 := (zero_lt_one.trans hδ).ne'
  have hds : 1 < δ ^ s := one_lt_pow₀ hδ hs.ne'
  have hhas : HasSum (fun k : ℕ ↦ altBlockDigit B x k / δ ^ (k + 1)) z :=
    (isCantorRep_altSeq_iff_hasSum_altBlockDigit hB).mp hz
  have hdper : ∀ k ≥ r, altBlockDigit B x (k + s) = altBlockDigit B x k := by
    intro k hk
    simp only [altBlockDigit_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (k + s) * p + j.val = (k * p + j.val) + s * p by ring, hper _ (by
      calc r * p ≤ k * p := Nat.mul_le_mul_right p hk
        _ ≤ k * p + j.val := Nat.le_add_right _ _)]
  let preSum : ℝ := ∑ k ∈ Finset.range r, altBlockDigit B x k / δ ^ (k + 1)
  have hhas_shift :
      HasSum (fun m : ℕ ↦ altBlockDigit B x (r + m) / δ ^ (r + m + 1)) (z - preSum) := by
    have h1 := (hasSum_nat_add_iff' (f := fun k ↦ altBlockDigit B x k / δ ^ (k + 1)) r).mpr hhas
    simpa only [add_comm _ r, preSum] using h1
  have hblock : ∀ n k : ℕ, altBlockDigit B x (r + (n * s + k)) = altBlockDigit B x (r + k) := by
    intro n k
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, show r + (n * s + s + k) = r + (n * s + k) + s by ring,
        hdper _ (by omega), ih]
  have hsum_tail : ∑' m : ℕ, altBlockDigit B x (r + m) / δ ^ (r + m + 1) =
      (∑ k ∈ Finset.range s, altBlockDigit B x (r + k) / δ ^ (r + k + 1)) *
        (1 - (δ ^ s)⁻¹)⁻¹ := by
    have hsplit_t : ∀ N : ℕ,
        ∑ m ∈ Finset.range (N * s), altBlockDigit B x (r + m) / δ ^ (r + m + 1) =
          (∑ k ∈ Finset.range s, altBlockDigit B x (r + k) / δ ^ (r + k + 1)) *
            ∑ n ∈ Finset.range N, ((δ ^ s)⁻¹) ^ n := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hblock N k, show r + (N * s + k) + 1 = (r + k + 1) + N * s by ring, pow_add,
          mul_comm (δ ^ (r + k + 1)), mul_comm N s, pow_mul, inv_pow, ← div_eq_mul_inv,
          div_div, mul_comm ((δ ^ s) ^ N)]
    have hmul_tendsto : Tendsto (fun N : ℕ ↦ N * s) atTop atTop :=
      tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun N hN ↦ hN.trans (Nat.le_mul_of_pos_right N hs)⟩
    have htend : Tendsto (fun N : ℕ ↦
        ∑ m ∈ Finset.range (N * s), altBlockDigit B x (r + m) / δ ^ (r + m + 1))
        atTop (𝓝 (z - preSum)) :=
      hhas_shift.tendsto_sum_nat.comp hmul_tendsto
    have hgeom : Tendsto (fun N : ℕ ↦
        (∑ k ∈ Finset.range s, altBlockDigit B x (r + k) / δ ^ (r + k + 1)) *
          ∑ n ∈ Finset.range N, ((δ ^ s)⁻¹) ^ n)
        atTop (𝓝 ((∑ k ∈ Finset.range s, altBlockDigit B x (r + k) / δ ^ (r + k + 1)) *
          (1 - (δ ^ s)⁻¹)⁻¹)) :=
      tendsto_const_nhds.mul
        ((hasSum_geometric_of_lt_one (inv_nonneg.mpr (pow_pos (zero_lt_one.trans hδ) s).le)
          (inv_lt_one_of_one_lt₀ hds)).tendsto_sum_nat)
    have htend_eq : Tendsto (fun N : ℕ ↦
        ∑ m ∈ Finset.range (N * s), altBlockDigit B x (r + m) / δ ^ (r + m + 1))
        atTop (𝓝 ((∑ k ∈ Finset.range s, altBlockDigit B x (r + k) / δ ^ (r + k + 1)) *
          (1 - (δ ^ s)⁻¹)⁻¹)) :=
      hgeom.congr fun N ↦ (hsplit_t N).symm
    rw [hhas_shift.tsum_eq]
    exact tendsto_nhds_unique htend htend_eq
  have hz_eq : z - preSum =
      (∑ k ∈ Finset.range s, altBlockDigit B x (r + k) / δ ^ (r + k + 1)) *
        (1 - (δ ^ s)⁻¹)⁻¹ :=
    hhas_shift.tsum_eq.symm.trans hsum_tail
  have hz_mul : z * δ ^ r * (δ ^ s - 1) =
      (δ ^ s - 1) * (∑ k ∈ Finset.range r, altBlockDigit B x k * δ ^ (r - 1 - k)) +
        ∑ k ∈ Finset.range s, altBlockDigit B x (r + k) * δ ^ (s - 1 - k) := by
    have h1inv_ne : 1 - (δ ^ s)⁻¹ ≠ 0 := by
      have hpos : (δ ^ s)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hds
      linarith
    have hmul1 : (z - preSum) * (1 - (δ ^ s)⁻¹) =
        ∑ k ∈ Finset.range s, altBlockDigit B x (r + k) / δ ^ (r + k + 1) := by
      rw [hz_eq, mul_assoc, inv_mul_cancel₀ h1inv_ne, mul_one]
    have hmul2 : (z - preSum) * δ ^ r * (δ ^ s - 1) =
        ∑ k ∈ Finset.range s, altBlockDigit B x (r + k) * δ ^ (s - 1 - k) := by
      have hfactor : (z - preSum) * δ ^ r * (δ ^ s - 1) =
          (z - preSum) * (1 - (δ ^ s)⁻¹) * (δ ^ r * δ ^ s) := by
        field_simp [hδ0, pow_ne_zero s hδ0]
      rw [hfactor, hmul1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < s := Finset.mem_range.mp hk
      have hexp : r + s = (r + k + 1) + (s - 1 - k) := by omega
      field_simp [pow_ne_zero _ hδ0]
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, hexp]
    have hpre_mul :
        preSum * δ ^ r = ∑ k ∈ Finset.range r, altBlockDigit B x k * δ ^ (r - 1 - k) := by
      dsimp [preSum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < r := Finset.mem_range.mp hk
      have hexp : (k + 1) + (r - 1 - k) = r := by omega
      rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hδ0), mul_assoc, ← pow_add,
        add_comm (r - 1 - k), hexp]
    calc z * δ ^ r * (δ ^ s - 1)
        = (δ ^ s - 1) * (preSum * δ ^ r) + (z - preSum) * δ ^ r * (δ ^ s - 1) := by ring
      _ = (δ ^ s - 1) * (∑ k ∈ Finset.range r, altBlockDigit B x k * δ ^ (r - 1 - k)) +
            ∑ k ∈ Finset.range s, altBlockDigit B x (r + k) * δ ^ (s - 1 - k) := by
          rw [hpre_mul, hmul2]
  rw [hz_mul]
  simp only [altBlockDigit_def, eval_altPreperiodPoly, eval_altPeriodPoly]
  have hsum_pre : ∑ k ∈ Finset.range r,
        (∑ i : Fin p, (x (k * p + i.val) : ℝ) * altWeightVec B i) * δ ^ (r - 1 - k) =
      ∑ i : Fin p,
        (∑ k ∈ Finset.range r, (x (k * p + i.val) : ℝ) * δ ^ (r - 1 - k)) * altWeightVec B i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hsum_per : ∑ k ∈ Finset.range s,
        (∑ i : Fin p, (x ((r + k) * p + i.val) : ℝ) * altWeightVec B i) * δ ^ (s - 1 - k) =
      ∑ i : Fin p, (∑ k ∈ Finset.range s,
        (x ((r + k) * p + i.val) : ℝ) * δ ^ (s - 1 - k)) * altWeightVec B i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum_pre, hsum_per, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Grouped block-digit form of the eventually periodic value equation:
`z * δ^r * (δ^s - 1) = (δ^s - 1) * ∑_{u < r} d_u δ^{r - 1 - u} + ∑_{v < s} d_{r + v} δ^{s - 1 - v}`.
-/
theorem eventuallyPeriodic_altBlockDigit_value {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {z : ℝ} {x : ℕ → ℕ} (hz : IsCantorRep (altSeq B) z x)
    {r s : ℕ} (hs : 0 < s) (hper : ∀ t ≥ r * p, x (t + s * p) = x t) :
    let δ := altProd B
    z * δ ^ r * (δ ^ s - 1) =
      (δ ^ s - 1) * (∑ u ∈ Finset.range r, altBlockDigit B x u * δ ^ (r - 1 - u)) +
        ∑ v ∈ Finset.range s, altBlockDigit B x (r + v) * δ ^ (s - 1 - v) := by
  intro δ
  rw [eventuallyPeriodic_altSeq_value hB hz hs hper]
  simp only [altBlockDigit_def, eval_altPreperiodPoly, eval_altPeriodPoly]
  have hcomm (N sh : ℕ) : ∑ u ∈ Finset.range N,
        (∑ i : Fin p, (x ((sh + u) * p + i.val) : ℝ) * altWeightVec B i) * δ ^ (N - 1 - u) =
      ∑ i : Fin p,
        (∑ u ∈ Finset.range N, (x ((sh + u) * p + i.val) : ℝ) * δ ^ (N - 1 - u)) *
          altWeightVec B i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
  have hpre := hcomm r 0
  simp only [zero_add] at hpre
  rw [hpre, hcomm s r, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If `M : Matrix (Fin p) (Fin p) ℤ[X]` has nonzero determinant and
`(M.map (aeval δ)) *ᵥ altWeightVec B = 0` where `δ = altProd B`, then `δ` is algebraic over
`ℚ`. -/
theorem isAlgebraic_altProd_of_poly_matrix {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (M : Matrix (Fin p) (Fin p) ℤ[X]) (hM_det : M.det ≠ 0)
    (hMv : (M.map (aeval (altProd B))) *ᵥ altWeightVec B = 0) :
    IsAlgebraic ℚ (altProd B) := by
  let δ := altProd B
  let F : ℚ[X] := M.det.map (algebraMap ℤ ℚ)
  have hF_ne : F ≠ 0 := by
    intro h0
    apply hM_det
    ext n
    have hcoeff := congrArg (fun q : ℚ[X] ↦ q.coeff n) h0
    simp only [F, Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
      Int.cast_eq_zero] at hcoeff
    exact hcoeff
  have hdet_zero : (M.map (aeval δ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨altWeightVec B, altWeightVec_ne_zero B, hMv⟩
  have hFeval : aeval δ F = 0 := by
    have hmap : aeval δ F = aeval δ M.det := by
      dsimp [F]
      rw [← Polynomial.aeval_eq_aeval_map (by rfl)]
    have hdet_map : (aeval δ).toRingHom.mapMatrix M = M.map (aeval δ) := by ext i j; rfl
    rw [hmap]
    change (aeval δ).toRingHom M.det = 0
    rw [RingHom.map_det (aeval δ).toRingHom M, hdet_map, hdet_zero]
  exact ⟨F, hF_ne, hFeval⟩

/-- If `M : Matrix (Fin p) (Fin p) ℤ[X]` satisfies `(M.map (aeval δ)) *ᵥ altWeightVec B = 0` and
`(M.map (aeval δ)).rank = p - 1`, then every `B j` belongs to `ℚ⟮δ⟯`. -/
theorem mem_adjoin_altProd_of_poly_matrix_rank {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (M : Matrix (Fin p) (Fin p) ℤ[X])
    (hMv : (M.map (aeval (altProd B))) *ᵥ altWeightVec B = 0)
    (hrank : (M.map (aeval (altProd B))).rank = p - 1) (j : Fin p) :
    B j ∈ ℚ⟮altProd B⟯ := by
  let δ := altProd B
  let K := ℚ⟮δ⟯
  let φ : K →+* ℝ := K.val
  let MK : Matrix (Fin p) (Fin p) K :=
    M.map fun q ↦ aeval (⟨δ, IntermediateField.mem_adjoin_simple_self ℚ δ⟩ : K) q
  let MR : Matrix (Fin p) (Fin p) ℝ := M.map (aeval δ)
  have hMR_eq : MR = MK.map φ := by
    ext i k
    simp only [MR, MK, Matrix.map_apply]
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
      RingHom.ext_int (φ.comp (algebraMap ℤ K)) (algebraMap ℤ ℝ)]
    rfl
  have hMK_det : MK.det = 0 := by
    have hdet_R : (MK.map φ).det = 0 := by
      rw [← hMR_eq, ← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨altWeightVec B, altWeightVec_ne_zero B, hMv⟩
    have hmap : φ.mapMatrix MK = MK.map φ := rfl
    rw [← hmap, ← RingHom.map_det φ MK] at hdet_R
    exact φ.injective hdet_R
  obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMK_det
  let uR : Fin p → ℝ := fun i ↦ φ (u i)
  have huR_ne : uR ≠ 0 := by
    intro h0
    apply hu_ne
    refine funext fun i ↦ φ.injective ?_
    simpa [uR] using congrFun h0 i
  have huR_mul : MR *ᵥ uR = 0 := by
    rw [hMR_eq]
    ext i
    have hrow := congrFun hu_mul i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, uR] at hrow ⊢
    calc ∑ k : Fin p, φ (MK i k) * φ (u k)
        = φ (∑ k : Fin p, MK i k * u k) := by rw [map_sum]; simp [map_mul]
      _ = φ 0 := by rw [hrow]
      _ = 0 := map_zero φ
  have hker_dim : Module.finrank ℝ (LinearMap.ker MR.mulVecLin) = 1 := by
    have hrr := MR.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrr
    have hp : 1 ≤ p := NeZero.pos p
    omega
  have hv_mem : altWeightVec B ∈ LinearMap.ker MR.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact hMv
  have huR_mem : uR ∈ LinearMap.ker MR.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact huR_mul
  have hv_sub_ne : (⟨altWeightVec B, hv_mem⟩ : LinearMap.ker MR.mulVecLin) ≠ 0 := by
    intro h0
    exact altWeightVec_ne_zero B (congrArg Subtype.val h0)
  obtain ⟨α, hα⟩ := (finrank_eq_one_iff_of_ne_zero'
    (⟨altWeightVec B, hv_mem⟩ : LinearMap.ker MR.mulVecLin) hv_sub_ne).mp hker_dim
    ⟨uR, huR_mem⟩
  have hα_val : ∀ k : Fin p, uR k = α * altWeightVec B k := fun k ↦ by
    have h := congrFun (congrArg Subtype.val hα) k
    simpa [smul_eq_mul] using h.symm
  have hα_ne : α ≠ 0 := by
    intro h0
    apply huR_ne
    ext k
    rw [hα_val k, h0, zero_mul, Pi.zero_apply]
  have hratio : ∀ k : Fin p,
      altWeightVec B k / altWeightVec B ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ ∈
        (K : Set ℝ) := fun k ↦ by
    let last : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
    have heq : altWeightVec B k / altWeightVec B last = φ (u k / u last) := by
      rw [map_div₀]
      change altWeightVec B k / altWeightVec B last = uR k / uR last
      rw [hα_val k, hα_val last, mul_div_mul_left _ _ hα_ne]
    rw [heq]
    exact (u k / u last).2
  have hmem_w : ∀ k : Fin p, altWeightVec B k ∈ (K : Set ℝ) := fun k ↦ by
    have hk := hratio k
    rw [altWeightVec_last, div_one] at hk
    exact hk
  rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
  · have hsplit : altProd B = B j * altWeightVec B j := by
      rw [altProd_def, altWeightVec_def]
      have hIoi : Finset.Ioi j = Finset.univ.erase j := by
        ext i
        simp only [Finset.mem_Ioi, Finset.mem_erase, Finset.mem_univ, and_true, Fin.lt_def, hj0]
        omega
      rw [hIoi, Finset.mul_prod_erase Finset.univ B (Finset.mem_univ j)]
    have hBj_eq : B j = δ / altWeightVec B j := by
      change B j = altProd B / altWeightVec B j
      rw [hsplit, mul_div_cancel_right₀ _ (hB.altWeightVec_pos j).ne']
    rw [hBj_eq]
    exact K.div_mem (IntermediateField.mem_adjoin_simple_self ℚ δ) (hmem_w j)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    have hk_lt : k + 1 < p := by omega
    let k0 : Fin p := ⟨k, Nat.lt_of_succ_lt hk_lt⟩
    let k1 : Fin p := ⟨k + 1, hk_lt⟩
    have hj_eq : j = k1 := Fin.ext hk
    have hrec := altWeightVec_succ B k hk_lt
    have hBj_eq : B j = altWeightVec B k0 / altWeightVec B k1 := by
      rw [hj_eq]
      rw [hrec, mul_div_cancel_right₀ _ (hB.altWeightVec_pos k1).ne']
    rw [hBj_eq]
    exact K.div_mem (hmem_w k0) (hmem_w k1)

/-- If `M : Matrix (Fin p) (Fin p) ℤ[X]` has nonzero determinant, annihilates `altWeightVec B`
at `δ = altProd B`, and has rank `p - 1` at `δ`, then `δ` is algebraic over `ℚ` and every
`B j` belongs to `ℚ⟮δ⟯`. -/
theorem isAlgebraic_and_mem_adjoin_of_poly_matrix {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (M : Matrix (Fin p) (Fin p) ℤ[X]) (hM_det : M.det ≠ 0)
    (hMv : (M.map (aeval (altProd B))) *ᵥ altWeightVec B = 0)
    (hrank : (M.map (aeval (altProd B))).rank = p - 1) :
    IsAlgebraic ℚ (altProd B) ∧ ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯ :=
  ⟨isAlgebraic_altProd_of_poly_matrix M hM_det hMv,
    mem_adjoin_altProd_of_poly_matrix_rank hB M hMv hrank⟩

end Papers.arxiv_2402_01367
