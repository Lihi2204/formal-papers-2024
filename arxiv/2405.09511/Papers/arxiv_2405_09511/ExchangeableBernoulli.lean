module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Stability via resampling: statistical problems beyond the real line",
   arXiv:2405.09511v2, https://arxiv.org/abs/2405.09511v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Exchangeable Bernoulli Supremum Inequality (`lem:Bernoulli_exch`)

This module formalizes the harmonic-number parameter `η_n` and Lemma 12 (`lem:Bernoulli_exch`)
from Appendix B.1 of Soloff, Barber, and Willett (`arXiv:2405.09511`):

1. `etaParam`: `η_n = (H_n - 1) / (n - H_n)` and positivity bounds for `2 ≤ n`.
2. `canonicalBinaryVec`: the canonical binary vector `(1, …, 1, 0, …, 0) ∈ ℝ^n` with `k` ones,
   together with permutation-averaged coordinate expectation `k / n`.
3. `BarberExchangeableBernsteinBound`: explicit named `Prop` hypothesis encoding the MGF bound
   of Barber (2024, `arXiv:2404.06457`, Theorem 10) for uniformly permuted binary vectors.
4. `lem_Bernoulli_exch`: expected maximum of `c^{(j)⊤}(B - p 1_n)` over `j ∈ Fin K` via
   exponential moment generating functions, Jensen's inequality, and MGF optimization.

## Main declarations

- `Papers.«arxiv-2405.09511».etaParam`, `Papers.«arxiv-2405.09511».etaParam_pos`,
  `Papers.«arxiv-2405.09511».one_add_etaParam_pos`
- `Papers.«arxiv-2405.09511».canonicalBinaryVec`
- `Papers.«arxiv-2405.09511».BarberExchangeableBernsteinBound`
- `Papers.«arxiv-2405.09511».lem_Bernoulli_exch`

## Source correspondence

- `src/body.tex`:
  - Theorem `thm:banach` definition of `η_n = (H_n - 1) / (n - H_n)`: `etaParam`.
- `src/appendix.tex`:
  - `\label{lem:Bernoulli_exch}`: `lem_Bernoulli_exch`.
  - Citation `\cite[Theorem 10]{barber2024hoeffding}`: `BarberExchangeableBernsteinBound`.
-/

@[expose] public section

open Finset Set

namespace Papers.arxiv_2405_09511

/-- Harmonic-number ratio `η_n = (H_n - 1) / (n - H_n)`. -/
noncomputable def etaParam (n : ℕ) : ℝ :=
  ((harmonic n : ℝ) - 1) / ((n : ℝ) - (harmonic n : ℝ))

/-- Defining formula for `etaParam`. -/
lemma etaParam_def (n : ℕ) :
    etaParam n = ((harmonic n : ℝ) - 1) / ((n : ℝ) - (harmonic n : ℝ)) := rfl

/-- For `2 ≤ n`, the `n`-th harmonic number satisfies `1 < H_n`. -/
lemma one_lt_harmonic {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) < (harmonic n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : harmonic 2 = (3 : ℚ) / 2 := by simp [harmonic, Finset.sum_range_succ]; norm_num
    rw [h2]; norm_num
  | succ m hm ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hpos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith

/-- For `2 ≤ n`, the `n`-th harmonic number satisfies `H_n < n`. -/
lemma harmonic_lt_nat {n : ℕ} (hn : 2 ≤ n) : (harmonic n : ℝ) < (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : harmonic 2 = (3 : ℚ) / 2 := by simp [harmonic, Finset.sum_range_succ]; norm_num
    rw [h2]; norm_num
  | succ m hm ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ]
    have hm1 : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 1)
    have hinv : (((m + 1 : ℕ) : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm1
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    rw [hcast] at hinv; linarith

/-- For `2 ≤ n`, `0 < η_n`. -/
lemma etaParam_pos {n : ℕ} (hn : 2 ≤ n) : 0 < etaParam n :=
  div_pos (sub_pos.mpr (one_lt_harmonic hn)) (sub_pos.mpr (harmonic_lt_nat hn))

/-- For `2 ≤ n`, `0 < 1 + η_n`. -/
lemma one_add_etaParam_pos {n : ℕ} (hn : 2 ≤ n) : 0 < 1 + etaParam n := by
  linarith [etaParam_pos hn]

/-- Canonical binary vector `(1, …, 1, 0, …, 0) ∈ ℝ^n` with `k` leading ones. -/
def canonicalBinaryVec (n k : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val < k then 1 else 0

@[simp]
lemma canonicalBinaryVec_apply (n k : ℕ) (i : Fin n) :
    canonicalBinaryVec n k i = if i.val < k then 1 else 0 :=
  rfl

/-- Exchangeable Bernstein MGF inequality of Barber (2024, `arXiv:2404.06457`, Theorem 10) cited in
`src/appendix.tex` for a uniformly random permutation `B` of `k` ones and `n - k` zeros
(`p = k / n`, `2 ≤ n`, `k ≤ n`), `c : Fin n → ℝ`, and `0 < l < 3 / (2 ‖c‖_∞ (1 + η_n))`. -/
def BarberExchangeableBernsteinBound : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → k ≤ n →
    ∀ (c : Fin n → ℝ) (l : ℝ),
      0 < l → l < 3 / (2 * (⨆ i : Fin n, |c i|) * (1 + etaParam n)) →
        let p : ℝ := (k : ℝ) / (n : ℝ)
        (n.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n),
            Real.exp (l * ∑ i : Fin n, c i * (canonicalBinaryVec n k (σ i) - p)) ≤
          Real.exp
            ((l ^ 2 * (∑ i : Fin n, c i ^ 2) * (1 + etaParam n)) /
              (2 * (1 - (2 * l / 3) * (⨆ i : Fin n, |c i|) * (1 + etaParam n))) *
              (p * (1 - p) + 4 * etaParam n))

@[simp]
lemma barberExchangeableBernsteinBound_iff :
    BarberExchangeableBernsteinBound ↔
      ∀ (n k : ℕ), 2 ≤ n → k ≤ n →
        ∀ (c : Fin n → ℝ) (l : ℝ),
          0 < l → l < 3 / (2 * (⨆ i : Fin n, |c i|) * (1 + etaParam n)) →
            let p : ℝ := (k : ℝ) / (n : ℝ)
            (n.factorial : ℝ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin n),
                Real.exp (l * ∑ i : Fin n, c i * (canonicalBinaryVec n k (σ i) - p)) ≤
              Real.exp
                ((l ^ 2 * (∑ i : Fin n, c i ^ 2) * (1 + etaParam n)) /
                  (2 * (1 - (2 * l / 3) * (⨆ i : Fin n, |c i|) * (1 + etaParam n))) *
                  (p * (1 - p) + 4 * etaParam n)) :=
  Iff.rfl

/-- Number of indices `j : Fin n` with `j.val < k` equals `k` when `k ≤ n`. -/
lemma card_fin_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ j.val < k).card = k := by
  have himg : (Finset.univ.filter fun j : Fin n ↦ j.val < k).image Fin.val = Finset.range k := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hj, fun hx ↦ ⟨⟨x, lt_of_lt_of_le hx hk⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Under a uniformly random permutation `σ ∈ 𝒮_n`, each coordinate of `canonicalBinaryVec n k ∘ σ`
has expectation `k / n`. -/
lemma perm_sum_canonicalBinaryVec_coord {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (i : Fin n) :
    (n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), canonicalBinaryVec n k (σ i) = (k : ℝ) / (n : ℝ) := by
  classical
  have hfib : ∀ j₁ j₂ : Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j₁).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j₂).card := by
    intro j₁ j₂
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap j₁ j₂ * σ)
      (fun σ hσ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; simp [hσ])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun σ hσ ↦ ⟨Equiv.swap j₁ j₂ * σ, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢; simp [hσ],
        by simp [← mul_assoc]⟩)
  let i₀ : Fin n := ⟨0, by omega⟩
  let c : ℕ := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = i₀).card
  have htot : n * c = n.factorial := by
    have hpart : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ j : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ σ i = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ; simp
      · intro j₁ _ j₂ _ hj
        refine Finset.disjoint_left.mpr fun σ h₁ h₂ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hj (h₁.symm.trans h₂)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
    simp_rw [hfib _ i₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hpart
    exact hpart.symm
  have hsum : ∑ σ : Equiv.Perm (Fin n), canonicalBinaryVec n k (σ i) = (k : ℝ) * (c : ℝ) := by
    rw [← Finset.sum_fiberwise (g := fun σ : Equiv.Perm (Fin n) ↦ σ i)
      (f := fun σ ↦ canonicalBinaryVec n k (σ i))]
    have hfib_sum : ∀ j : Fin n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
          canonicalBinaryVec n k (σ i) = (c : ℝ) * canonicalBinaryVec n k j := by
      intro j
      calc ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
              canonicalBinaryVec n k (σ i)
          = ∑ _ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
              canonicalBinaryVec n k j :=
            Finset.sum_congr rfl fun σ hσ ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ; rw [hσ]
        _ = (c : ℝ) * canonicalBinaryVec n k j := by
            rw [Finset.sum_const, hfib j i₀, nsmul_eq_mul]
    simp_rw [hfib_sum, ← Finset.mul_sum, canonicalBinaryVec, Finset.sum_ite, Finset.sum_const,
      card_fin_lt hk, nsmul_eq_mul, mul_one, mul_zero, add_zero, mul_comm (c : ℝ)]
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hfact_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have htot' : (n : ℝ) * (c : ℝ) = (n.factorial : ℝ) := by exact_mod_cast htot
  rw [hsum, ← htot']
  have hc_ne : (c : ℝ) ≠ 0 := fun hc0 ↦ hfact_ne (by rw [← htot', hc0, mul_zero])
  field_simp [hn_ne, hc_ne]

/-- **Lemma 12 (`lem:Bernoulli_exch`)**: expected maximum of `c^{(j)⊤}(B - p 1_n)` over
`j ∈ Fin K` for a uniformly permuted binary vector `B` with `k` ones and `n - k` zeros
(`p = k / n`). -/
theorem lem_Bernoulli_exch (hBarber : BarberExchangeableBernsteinBound)
    {n k K : ℕ} (hn : 2 ≤ n) (hk : k ≤ n) (hK : 1 ≤ K)
    (c : Fin K → Fin n → ℝ) {C2 CInf : ℝ} (hC2_nonneg : 0 ≤ C2)
    (hC2 : ∀ j : Fin K, ∑ i : Fin n, c j i ^ 2 ≤ C2 ^ 2)
    (hCInf : ∀ j : Fin K, ∀ i : Fin n, |c j i| ≤ CInf) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    (n.factorial : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n),
        ⨆ j : Fin K, ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p) ≤
      C2 * Real.sqrt (2 * (1 + etaParam n) * (p * (1 - p) + 4 * etaParam n) * Real.log K) +
        (2 * CInf / 3) * (1 + etaParam n) * Real.log K := by
  intro p
  have hn1 : 1 ≤ n := by omega
  have hK_pos : 0 < K := by omega
  have hneK : Nonempty (Fin K) := ⟨⟨0, hK_pos⟩⟩
  have hneN : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hCInf_nonneg : 0 ≤ CInf := le_trans (abs_nonneg _) (hCInf ⟨0, hK_pos⟩ ⟨0, by omega⟩)
  have hη_pos : 0 < etaParam n := etaParam_pos hn
  have h1η_pos : 0 < 1 + etaParam n := one_add_etaParam_pos hn
  have hp_nonneg : 0 ≤ p := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)
  have hp_le_one : p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
  have hv_pos : 0 < p * (1 - p) + 4 * etaParam n := by
    have : 0 ≤ p * (1 - p) := mul_nonneg hp_nonneg (sub_nonneg.mpr hp_le_one); linarith
  have hlogK_nonneg : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  by_cases hdeg : C2 = 0 ∨ K = 1
  · rcases hdeg with rfl | rfl
    · have hc0 : ∀ (j : Fin K) (i : Fin n), c j i = 0 := by
        intro j i
        have hsum0 : ∑ i' : Fin n, c j i' ^ 2 ≤ 0 := by simpa using hC2 j
        exact sq_eq_zero_iff.mp (le_antisymm
          ((Finset.single_le_sum (fun i' _ ↦ sq_nonneg (c j i')) (Finset.mem_univ i)).trans hsum0)
          (sq_nonneg _))
      have hLHS0 :
          (n.factorial : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin n),
              ⨆ j : Fin K, ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p) = 0 := by
        simp [hc0]
      rw [hLHS0]; positivity
    · simp only [Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero, add_zero]
      have hsup_eq : ∀ σ : Equiv.Perm (Fin n),
          (⨆ j : Fin 1, ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p)) =
            ∑ i : Fin n, c 0 i * (canonicalBinaryVec n k (σ i) - p) := fun σ ↦ by
        rw [ciSup_unique, Subsingleton.elim default (0 : Fin 1)]
      simp_rw [hsup_eq]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      have hcoord := perm_sum_canonicalBinaryVec_coord hn1 hk i
      have hfact_ne : (n.factorial : ℝ) ≠ 0 := by positivity
      have hzero :
          (n.factorial : ℝ)⁻¹ *
            ((∑ σ : Equiv.Perm (Fin n), canonicalBinaryVec n k (σ i)) - (n.factorial : ℝ) * p) =
          0 := by
        rw [mul_sub, hcoord]; dsimp [p]; field_simp [hfact_ne]; ring
      rw [mul_left_comm, hzero, mul_zero]
  push Not at hdeg
  have hC2_pos : 0 < C2 := lt_of_le_of_ne hC2_nonneg (Ne.symm hdeg.1)
  have hlogK_pos : 0 < Real.log K := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  set η : ℝ := etaParam n
  set v : ℝ := p * (1 - p) + 4 * η
  set u : ℝ := Real.sqrt ((2 * (1 + η) * Real.log K) / (C2 ^ 2 * v))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 = (2 * (1 + η) * Real.log K) / (C2 ^ 2 * v) := Real.sq_sqrt (by positivity)
  set denom_u : ℝ := 1 + (2 * CInf / 3) * u
  have hdenom_u_pos : 0 < denom_u := by positivity
  set l : ℝ := u / ((1 + η) * denom_u)
  have hl_pos : 0 < l := by positivity
  have h1η_ne : 1 + η ≠ 0 := h1η_pos.ne'
  have hdu_ne : denom_u ≠ 0 := hdenom_u_pos.ne'
  have hl_upper_CInf : (2 * l / 3) * CInf * (1 + η) = ((2 * CInf / 3) * u) / denom_u := by
    dsimp [l]; field_simp [h1η_ne, hdu_ne]
  have h1_sub_CInf : 1 - (2 * l / 3) * CInf * (1 + η) = 1 / denom_u := by
    rw [hl_upper_CInf]; dsimp [denom_u]; field_simp [hdu_ne]; ring
  have h1_sub_CInf_pos : 0 < 1 - (2 * l / 3) * CInf * (1 + η) := by
    rw [h1_sub_CInf]; exact one_div_pos.mpr hdenom_u_pos
  set M : ℝ := (l ^ 2 * C2 ^ 2 * (1 + η)) / (2 * (1 - (2 * l / 3) * CInf * (1 + η))) * v
  have hmgf : ∀ j : Fin K,
      (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          Real.exp (l * ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p)) ≤
        Real.exp M := by
    intro j
    set cInf_j : ℝ := ⨆ i : Fin n, |c j i|
    have hcInf_j_nonneg : 0 ≤ cInf_j :=
      le_trans (abs_nonneg _)
        (le_ciSup (f := fun i : Fin n ↦ |c j i|) (Set.toFinite _).bddAbove (⟨0, by omega⟩ : Fin n))
    have hcInf_j_le : cInf_j ≤ CInf := ciSup_le fun i ↦ hCInf j i
    by_cases hc0 : cInf_j = 0
    · have hcj0 : ∀ i : Fin n, c j i = 0 := fun i ↦ by
        have hle : |c j i| ≤ 0 := hc0 ▸ le_ciSup (f := fun i' : Fin n ↦ |c j i'|)
          (Set.toFinite _).bddAbove i
        exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
      have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
      have hLHS1 :
          (n.factorial : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin n),
              Real.exp (l * ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p)) = 1 := by
        simp [hcj0, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, inv_mul_cancel₀ (by positivity : (n.factorial : ℝ) ≠ 0)]
      rw [hLHS1]
      exact Real.one_le_exp hM_nonneg
    · have hc_pos : 0 < cInf_j := lt_of_le_of_ne hcInf_j_nonneg (Ne.symm hc0)
      have hl_lt_j : l < 3 / (2 * cInf_j * (1 + η)) := by
        rw [lt_div_iff₀ (by positivity)]
        calc l * (2 * cInf_j * (1 + η)) ≤ l * (2 * CInf * (1 + η)) := by gcongr
          _ = 3 * (((2 * CInf / 3) * u) / denom_u) := by rw [← hl_upper_CInf]; ring
          _ < 3 * 1 := by
              gcongr; rw [div_lt_one hdenom_u_pos]; dsimp [denom_u]; linarith
          _ = 3 := mul_one 3
      have h1_sub_j_ge :
          1 - (2 * l / 3) * CInf * (1 + η) ≤ 1 - (2 * l / 3) * cInf_j * (1 + η) := by
        have : (2 * l / 3) * cInf_j * (1 + η) ≤ (2 * l / 3) * CInf * (1 + η) := by gcongr
        linarith
      refine (hBarber n k hn hk (c j) l hl_pos hl_lt_j).trans ?_
      rw [Real.exp_le_exp]; dsimp [M]; gcongr; exact hC2 j
  have hexp_jensen :
      Real.exp (l * ((n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          ⨆ j : Fin K, ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p))) ≤
      (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          Real.exp (l * ⨆ j : Fin K, ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p)) := by
    have hw_sum : ∑ _ : Equiv.Perm (Fin n), (n.factorial : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ (by positivity)]
    have hjen := ConvexOn.map_sum_le convexOn_exp
      (p := fun σ : Equiv.Perm (Fin n) ↦
        l * ⨆ j : Fin K, ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p))
      (fun _ _ ↦ by positivity) hw_sum (fun _ _ ↦ Set.mem_univ _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjen
    rwa [← mul_assoc, mul_comm l, mul_assoc]
  have hexp_sup_le :
      (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          Real.exp (l * ⨆ j : Fin K, ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p)) ≤
      (K : ℝ) * Real.exp M := by
    calc (n.factorial : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n),
            Real.exp (l * ⨆ j : Fin K, ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p))
        ≤ (n.factorial : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin n),
              ∑ j : Fin K,
                Real.exp (l * ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p)) := by
          gcongr with σ _
          obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite
            (f := fun j : Fin K ↦ ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p))
          rw [← hj₀]
          exact Finset.single_le_sum
            (f := fun j : Fin K ↦
              Real.exp (l * ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p)))
            (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
      _ = ∑ j : Fin K,
            (n.factorial : ℝ)⁻¹ *
              ∑ σ : Equiv.Perm (Fin n),
                Real.exp (l * ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _ : Fin K, Real.exp M := Finset.sum_le_sum fun j _ ↦ hmgf j
      _ = (K : ℝ) * Real.exp M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlog := Real.log_le_log (Real.exp_pos _) (hexp_jensen.trans hexp_sup_le)
  rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos M).ne', Real.log_exp] at hlog
  have hdiv_l :
      (n.factorial : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin n),
          ⨆ j : Fin K, ∑ i : Fin n, c j i * (canonicalBinaryVec n k (σ i) - p) ≤
      (Real.log K + M) / l := by rwa [le_div_iff₀ hl_pos, mul_comm]
  refine hdiv_l.trans_eq ?_
  have hl_ne : l ≠ 0 := hl_pos.ne'
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hC2_ne : C2 ≠ 0 := hC2_pos.ne'
  have hv_ne : v ≠ 0 := hv_pos.ne'
  have hM_div_l : M / l = u * C2 ^ 2 * v / 2 := by
    dsimp [M]; rw [h1_sub_CInf]; dsimp [l]; field_simp [hl_ne, hu_ne, h1η_ne, hdu_ne]
  have hlog_eq : Real.log K = u ^ 2 * C2 ^ 2 * v / (2 * (1 + η)) := by
    rw [hu_sq]; field_simp [hC2_ne, hv_ne, h1η_ne]
  have hlog_div_l : Real.log K / l =
      u * C2 ^ 2 * v / 2 + (2 * CInf / 3) * (1 + η) * Real.log K := by
    calc Real.log K / l
        = (Real.log K * (1 + η) * (1 + (2 * CInf / 3) * u)) / u := by
            dsimp [l, denom_u]; field_simp [hu_ne, h1η_ne, hdu_ne]
      _ = (Real.log K * (1 + η)) / u + (2 * CInf / 3) * (1 + η) * Real.log K := by
            field_simp [hu_ne]
      _ = ((u ^ 2 * C2 ^ 2 * v / (2 * (1 + η))) * (1 + η)) / u +
            (2 * CInf / 3) * (1 + η) * Real.log K := by rw [← hlog_eq]
      _ = u * C2 ^ 2 * v / 2 + (2 * CInf / 3) * (1 + η) * Real.log K := by
            field_simp [hu_ne, h1η_ne]
  have harg : 2 * (1 + η) * v * Real.log K =
      ((2 * (1 + η) * Real.log K) / (C2 ^ 2 * v)) * (C2 * v) ^ 2 := by
    field_simp [hC2_ne, hv_ne]
  have hsqrt_id : u * C2 ^ 2 * v = C2 * Real.sqrt (2 * (1 + η) * v * Real.log K) := by
    rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    dsimp [u]; ring
  calc (Real.log K + M) / l = Real.log K / l + M / l := add_div _ _ _
    _ = u * C2 ^ 2 * v + (2 * CInf / 3) * (1 + η) * Real.log K := by rw [hlog_div_l, hM_div_l]; ring
    _ = C2 * Real.sqrt (2 * (1 + η) * v * Real.log K) +
          (2 * CInf / 3) * (1 + η) * Real.log K := by rw [hsqrt_id]

end Papers.arxiv_2405_09511
