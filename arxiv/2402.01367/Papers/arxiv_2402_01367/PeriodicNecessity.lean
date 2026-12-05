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

public import Papers.arxiv_2402_01367.AlgebraicUnits
public import Papers.arxiv_2402_01367.PolynomialMatrix

import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Algebraic and Integrality Necessity for Rational Periodicity in Alternate Bases

Formalizes Section 3 (`\label{sec:ThmA}`), Lemmas 6 and 7 (`\label{l:deltaAlgebraic}`,
`\label{l:deltaAlgebraic2}`) of `main.tex` (`arXiv:2402.01367`).

## Main declarations

* `Papers.«arxiv-2402.01367».isAlgebraic_and_mem_adjoin_of_rat_eventuallyPeriodic`
* `Papers.«arxiv-2402.01367».isIntegral_altProd_of_rat_eventuallyPeriodic`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Lemmas 6 and 7
  (`\label{l:deltaAlgebraic}`, `\label{l:deltaAlgebraic2}`):
  `Papers.«arxiv-2402.01367».isAlgebraic_and_mem_adjoin_of_rat_eventuallyPeriodic`,
  `Papers.«arxiv-2402.01367».isIntegral_altProd_of_rat_eventuallyPeriodic`.
-/

public section

namespace Papers.arxiv_2402_01367

open Filter Finset Matrix Numeration Polynomial
open scoped IntermediateField ComplexOrder Topology

private lemma exists_pow_gt_of_one_lt {a : ℝ} (ha : 1 < a) (M : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ M < a ^ n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha) (M + 1))
  exact ⟨n₀ + 1, Nat.succ_pos n₀, by linarith [hn₀ (n₀ + 1) (Nat.le_succ n₀)]⟩

private lemma sum_Ico_pow_sub_le {K r : ℕ} (hr : K ≤ r) {f : ℕ → ℝ} {M a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ u ∈ Finset.Ico K r, f u ≤ M) :
    ∑ u ∈ Finset.Ico K r, f u * a ^ (r - 1 - u) ≤ M * ∑ t ∈ Finset.range (r - K), a ^ t := by
  calc ∑ u ∈ Finset.Ico K r, f u * a ^ (r - 1 - u)
      ≤ ∑ u ∈ Finset.Ico K r, M * a ^ (r - 1 - u) :=
        Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_right (hf u hu) (pow_nonneg ha _)
    _ = M * ∑ t ∈ Finset.range (r - K), a ^ t := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun u _ ↦ r - 1 - u)
          (fun u hu ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hu; omega))
          (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [Finset.mem_Ico] at hu₁ hu₂; omega)
          (fun t ht ↦ ⟨r - 1 - t, Finset.mem_Ico.mpr (by rw [Finset.mem_range] at ht; omega),
            by rw [Finset.mem_range] at ht; omega⟩)
          (fun _ _ ↦ rfl)

private lemma sum_range_pow_sub_le {s : ℕ} {f : ℕ → ℝ} {M a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ v < s, f v ≤ M) :
    ∑ v ∈ Finset.range s, f v * a ^ (s - 1 - v) ≤ M * ∑ t ∈ Finset.range s, a ^ t := by
  calc ∑ v ∈ Finset.range s, f v * a ^ (s - 1 - v)
      ≤ ∑ v ∈ Finset.range s, M * a ^ (s - 1 - v) :=
        Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right
          (hf v (Finset.mem_range.mp hv)) (pow_nonneg ha _)
    _ = M * ∑ t ∈ Finset.range s, a ^ t := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun t ↦ a ^ t) s]

private lemma mul_add_finVal_eq_iff {p : ℕ} [NeZero p] {u k : ℕ} {i j : Fin p} :
    u * p + i.val = k * p + j.val ↔ u = k ∧ i = j := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  rw [mul_comm u p, mul_comm k p] at h
  have hdiv := congrArg (· / p) h; have hmod := congrArg (· % p) h
  rw [Nat.mul_add_div (NeZero.pos p), Nat.div_eq_of_lt i.isLt, add_zero,
    Nat.mul_add_div (NeZero.pos p), Nat.div_eq_of_lt j.isLt, add_zero] at hdiv
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt, Nat.mul_add_mod,
    Nat.mod_eq_of_lt j.isLt] at hmod
  exact ⟨hdiv, Fin.ext hmod⟩

private lemma periodic_mul_of_periodic {x : ℕ → ℕ} {r₀ s₀ : ℕ}
    (hper : ∀ k ≥ r₀, x (k + s₀) = x k) (m : ℕ) :
    ∀ k ≥ r₀, x (k + s₀ * m) = x k := by
  induction m with
  | zero => simp
  | succ m ih => intro k hk; rw [Nat.mul_succ, ← add_assoc, hper _ (by omega), ih k hk]

private lemma exists_common_period {p : ℕ} [NeZero p] {x : Fin p → ℕ → ℕ}
    (hper : ∀ j : Fin p, IsEventuallyPeriodicSeq (x j)) (N : ℕ) :
    ∃ r s : ℕ, N < r ∧ 0 < s ∧ ∀ j : Fin p, ∀ t ≥ r * p, x j (t + s * p) = x j t := by
  choose r₀ s₀ hs₀ hper₀ using fun j ↦ (isEventuallyPeriodicSeq_iff.mp (hper j))
  let r : ℕ := (N + 1) + ∑ j : Fin p, r₀ j; let s : ℕ := ∏ j : Fin p, s₀ j
  refine ⟨r, s, by omega, Finset.prod_pos fun j _ ↦ hs₀ j, fun j t ht ↦ ?_⟩
  obtain ⟨c, hc⟩ := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem s₀ (Finset.mem_univ j)) p
  have hrj : r₀ j ≤ r := Nat.le_trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) (Nat.le_add_left _ _)
  have hrp : r ≤ r * p := Nat.le_mul_of_pos_right r (NeZero.pos p)
  exact hc ▸ periodic_mul_of_periodic (hper₀ j) c t (by omega)

/-! ### 2. Polynomial Matrix Construction and Determinant Leading Coefficient -/

private noncomputable def altRowPoly {p : ℕ} (x : ℕ → ℕ) (r s : ℕ) (i : Fin p) : ℤ[X] :=
  (X ^ s - 1) * altPreperiodPoly x r i + altPeriodPoly x r s i

private noncomputable def altPeriodicMatrix {p : ℕ} [NeZero p] (x : Fin p → ℕ → ℕ)
    (num den : Fin p → ℕ) (r s : ℕ) : Matrix (Fin p) (Fin p) ℤ[X] :=
  let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
  Matrix.of fun j i ↦
    C (den j : ℤ) * altRowPoly (x j) r s i -
      if i = lastIdx then C (num j : ℤ) * X ^ r * (X ^ s - 1) else 0

private lemma altPeriodicMatrix_mulVec_altWeightVec {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {x : Fin p → ℕ → ℕ} {num den : Fin p → ℕ}
    (hden : ∀ j, 0 < den j)
    (hrep : ∀ j, IsCantorRep (altSeq B) ((num j : ℝ) / (den j : ℝ)) (x j))
    {r s : ℕ} (hs : 0 < s) (hper : ∀ j, ∀ t ≥ r * p, x j (t + s * p) = x j t) :
    ((altPeriodicMatrix x num den r s).map (aeval (altProd B))) *ᵥ altWeightVec B = 0 := by
  let δ := altProd B; let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩; ext j
  simp only [mulVec, dotProduct, Matrix.map_apply, altPeriodicMatrix, of_apply, Pi.zero_apply]
  have hval := eventuallyPeriodic_altSeq_value hB (hrep j) hs (hper j)
  have hden_ne : (den j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hden j).ne'
  have hsum : ∑ i : Fin p, aeval δ (C (den j : ℤ) * altRowPoly (x j) r s i -
        if i = lastIdx then C (num j : ℤ) * X ^ r * (X ^ s - 1) else 0) * altWeightVec B i =
      (den j : ℝ) * ∑ i : Fin p,
        ((δ ^ s - 1) * aeval δ (altPreperiodPoly (x j) r i) +
          aeval δ (altPeriodPoly (x j) r s i)) * altWeightVec B i -
        (num j : ℝ) * δ ^ r * (δ ^ s - 1) * altWeightVec B lastIdx := by
    simp only [altRowPoly, map_sub, map_mul, map_add, map_pow, map_one, map_natCast, aeval_X,
      apply_ite (aeval δ), map_zero, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, ← hval, altWeightVec_last]
  field_simp [hden_ne]
  ring

private lemma degree_altPeriodPoly_le {p : ℕ} (x : ℕ → ℕ) (r : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (i : Fin p) :
    (altPeriodPoly x r s i).degree ≤ ((s - 1 : ℕ) : WithBot ℕ) := by
  rw [altPeriodPoly_def]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk_lt : k < s := Finset.mem_range.mp hk
  exact (degree_C_mul_X_pow_le _ _).trans (by norm_cast; omega)

private lemma altPreperiodPoly_split_of_prefix {p : ℕ} [NeZero p] {x : ℕ → ℕ}
    {n m r : ℕ} (hm : 1 ≤ m) (hr : n + m < r) {j : Fin p}
    (hpref : ∀ t < (n + m) * p, x t = if t = n * p + j.val then 1 else 0) (i : Fin p) :
    altPreperiodPoly x r i =
      (if i = j then X ^ (r - 1 - n) else 0) +
        ∑ u ∈ Finset.Ico (n + m) r, C (x (u * p + i.val) : ℤ) * X ^ (r - 1 - u) := by
  rw [altPreperiodPoly_def]
  have hsplit : Finset.range r = Finset.range (n + m) ∪ Finset.Ico (n + m) r := by
    ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (n + m)) (Finset.Ico (n + m) r) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  have hterm : ∀ u ∈ Finset.range (n + m),
      C (x (u * p + i.val) : ℤ) * X ^ (r - 1 - u) =
        if u = n ∧ i = j then X ^ (r - 1 - n) else 0 := by
    intro u hu
    have hu_lt : u < n + m := Finset.mem_range.mp hu
    have ht_lt : u * p + i.val < (n + m) * p :=
      (Nat.add_lt_add_left i.isLt _).trans_le
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hu_lt)
    rw [hpref _ ht_lt]
    by_cases hcond : u = n ∧ i = j
    · rw [ite_eq_left (mul_add_finVal_eq_iff.mpr hcond), ite_eq_left hcond, hcond.1]; simp
    · rw [ite_eq_right (mt mul_add_finVal_eq_iff.mp hcond), ite_eq_right hcond]; simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hij : i = j
  · subst hij
    simp only [and_true, ↓reduceIte]
    rw [Finset.sum_ite_eq' (Finset.range (n + m)) n (fun _ ↦ X ^ (r - 1 - n)),
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  · simp [hij]

private lemma degree_X_pow_sub_one_int {s : ℕ} (hs : 1 ≤ s) :
    (X ^ s - 1 : ℤ[X]).degree = (s : WithBot ℕ) := by
  rw [sub_eq_add_neg, degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow s
  · rw [degree_neg, degree_one, degree_X_pow]; exact Nat.cast_pos.mpr hs

private lemma degree_altRowPoly_offDiag_le {p : ℕ} [NeZero p] {x : ℕ → ℕ}
    {n m r s : ℕ} (hm : 1 ≤ m) (hr : n + m < r) (hs : 1 ≤ s) {j i : Fin p} (hij : i ≠ j)
    (hpref : ∀ t < (n + m) * p, x t = if t = n * p + j.val then 1 else 0) :
    (altRowPoly x r s i).degree ≤ ((s + r - n - m - 1 : ℕ) : WithBot ℕ) := by
  rw [altRowPoly, altPreperiodPoly_split_of_prefix hm hr hpref i, ite_eq_right hij, zero_add]
  refine (degree_add_le _ _).trans (max_le ?_ ?_)
  · refine (degree_mul_le _ _).trans ?_
    have hsum : (∑ u ∈ Finset.Ico (n + m) r,
        C (x (u * p + i.val) : ℤ) * X ^ (r - 1 - u)).degree ≤
        ((r - n - m - 1 : ℕ) : WithBot ℕ) := by
      refine (degree_sum_le _ _).trans (Finset.sup_le fun u hu ↦ ?_)
      rw [Finset.mem_Ico] at hu
      exact (degree_C_mul_X_pow_le _ _).trans (by norm_cast; omega)
    exact (add_le_add (degree_X_pow_sub_one_int hs).le hsum).trans (by norm_cast; omega)
  · exact (degree_altPeriodPoly_le x r hs i).trans (by norm_cast; omega)

private lemma degree_and_leadingCoeff_altRowPoly_diag {p : ℕ} [NeZero p] {x : ℕ → ℕ}
    {n m r s : ℕ} (hm : 1 ≤ m) (hr : n + m < r) (hs : 1 ≤ s) (j : Fin p)
    (hpref : ∀ t < (n + m) * p, x t = if t = n * p + j.val then 1 else 0) :
    (altRowPoly x r s j).degree = ((s + r - n - 1 : ℕ) : WithBot ℕ) ∧
      (altRowPoly x r s j).leadingCoeff = 1 := by
  have hXs_monic : (X ^ s - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by omega)
  let tail : ℤ[X] := ∑ u ∈ Finset.Ico (n + m) r, C (x (u * p + j.val) : ℤ) * X ^ (r - 1 - u)
  have htail_le : tail.degree ≤ ((r - n - m - 1 : ℕ) : WithBot ℕ) :=
    (degree_sum_le _ _).trans (Finset.sup_le fun u hu ↦
      (degree_C_mul_X_pow_le _ _).trans (by rw [Finset.mem_Ico] at hu; norm_cast; omega))
  have hlt_pre : tail.degree < (X ^ (r - 1 - n) : ℤ[X]).degree :=
    htail_le.trans_lt (by rw [degree_X_pow]; norm_cast; omega)
  have hpre_deg : (altPreperiodPoly x r j).degree = ((r - 1 - n : ℕ) : WithBot ℕ) := by
    rw [altPreperiodPoly_split_of_prefix hm hr hpref j, ite_eq_left rfl,
      degree_add_eq_left_of_degree_lt hlt_pre, degree_X_pow]
  have hpre_lc : (altPreperiodPoly x r j).leadingCoeff = 1 := by
    rw [altPreperiodPoly_split_of_prefix hm hr hpref j, ite_eq_left rfl, add_comm,
      leadingCoeff_add_of_degree_lt hlt_pre, (monic_X_pow (r - 1 - n)).leadingCoeff]
  have hmul_deg : ((X ^ s - 1) * altPreperiodPoly x r j).degree =
      ((s + r - n - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow_sub_one_int hs, hpre_deg]; norm_cast; omega
  have hmul_lc : ((X ^ s - 1) * altPreperiodPoly x r j).leadingCoeff = 1 := by
    rw [leadingCoeff_mul, hXs_monic.leadingCoeff, hpre_lc, mul_one]
  have hlt_per :
      (altPeriodPoly x r s j).degree < ((X ^ s - 1) * altPreperiodPoly x r j).degree := by
    rw [hmul_deg]
    exact (degree_altPeriodPoly_le x r hs j).trans_lt (by norm_cast; omega)
  rw [altRowPoly]
  refine ⟨(degree_add_eq_left_of_degree_lt hlt_per).trans hmul_deg, ?_⟩
  rw [add_comm]
  exact (leadingCoeff_add_of_degree_lt hlt_per).trans hmul_lc

private lemma degree_and_leadingCoeff_altPeriodicMatrix_lastCol {p : ℕ} [NeZero p]
    {x : Fin p → ℕ → ℕ} {num den : Fin p → ℕ} (hnum : ∀ j, 0 < num j) (hden : ∀ j, 0 < den j)
    {n m r s : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : n + m < r) (hs : 1 ≤ s)
    (hpref : ∀ j : Fin p, ∀ t < (n + m) * p, x j t = if t = n * p + j.val then 1 else 0)
    (j : Fin p) :
    let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
    ((altPeriodicMatrix x num den r s) j lastIdx).degree = ((r + s : ℕ) : WithBot ℕ) ∧
      ((altPeriodicMatrix x num den r s) j lastIdx).leadingCoeff = -(num j : ℤ) := by
  intro lastIdx
  have hMj : (altPeriodicMatrix x num den r s) j lastIdx =
      C (den j : ℤ) * altRowPoly (x j) r s lastIdx + -(C (num j : ℤ) * X ^ r * (X ^ s - 1)) := by
    simp [altPeriodicMatrix, lastIdx, sub_eq_add_neg]
  have h1_le : (C (den j : ℤ) * altRowPoly (x j) r s lastIdx).degree ≤
      ((s + r - n - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_C_mul (Int.natCast_ne_zero.mpr (hden j).ne')]
    by_cases hjl : lastIdx = j
    · subst hjl
      exact (degree_and_leadingCoeff_altRowPoly_diag hm hr hs lastIdx (hpref lastIdx)).1.le
    · exact (degree_altRowPoly_offDiag_le hm hr hs hjl (hpref j)).trans (by norm_cast; omega)
  have hXs_monic : (X ^ s - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 (by omega)
  have hnum_ne : (num j : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (hnum j).ne'
  have h2_eq : (-(C (num j : ℤ) * X ^ r * (X ^ s - 1))).degree = ((r + s : ℕ) : WithBot ℕ) := by
    rw [degree_neg, mul_assoc, degree_C_mul hnum_ne, degree_mul, degree_X_pow,
      degree_X_pow_sub_one_int hs]
    norm_cast
  have h2_lc : (-(C (num j : ℤ) * X ^ r * (X ^ s - 1))).leadingCoeff = -(num j : ℤ) := by
    rw [leadingCoeff_neg, mul_assoc, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul,
      (monic_X_pow r).leadingCoeff, hXs_monic.leadingCoeff, mul_one, mul_one]
  have hlt : (C (den j : ℤ) * altRowPoly (x j) r s lastIdx).degree <
      (-(C (num j : ℤ) * X ^ r * (X ^ s - 1))).degree := by
    rw [h2_eq]; exact h1_le.trans_lt (by norm_cast; omega)
  rw [hMj]
  exact ⟨(degree_add_eq_right_of_degree_lt hlt).trans h2_eq,
    (leadingCoeff_add_of_degree_lt hlt).trans h2_lc⟩

private lemma det_altPeriodicMatrix_degree_and_leadingCoeff {p : ℕ} [NeZero p]
    {x : Fin p → ℕ → ℕ} {num den : Fin p → ℕ} (hnum : ∀ j, 0 < num j) (hden : ∀ j, 0 < den j)
    {n m r s : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hr : n + m < r) (hs : 1 ≤ s)
    (hpref : ∀ j : Fin p, ∀ t < (n + m) * p, x j t = if t = n * p + j.val then 1 else 0) :
    let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
    let M := altPeriodicMatrix x num den r s
    M.det.degree = (((p - 1) * (s + r - n - 1) + (r + s) : ℕ) : WithBot ℕ) ∧
      M.det.leadingCoeff =
        -((∏ i ∈ Finset.univ.erase lastIdx, (den i : ℤ)) * (num lastIdx : ℤ)) := by
  intro lastIdx M
  have hM_diag : ∀ i ∈ Finset.univ.erase lastIdx,
      (M i i).degree = ((s + r - n - 1 : ℕ) : WithBot ℕ) ∧ (M i i).leadingCoeff = (den i : ℤ) := by
    intro i hi
    have hne : i ≠ lastIdx := Finset.ne_of_mem_erase hi
    obtain ⟨hdeg, hlc⟩ := degree_and_leadingCoeff_altRowPoly_diag hm hr hs i (hpref i)
    have hMii : M i i = C (den i : ℤ) * altRowPoly (x i) r s i := by
      simp [M, altPeriodicMatrix, lastIdx, hne]
    rw [hMii, degree_C_mul (Int.natCast_ne_zero.mpr (hden i).ne'), hdeg,
      leadingCoeff_mul, leadingCoeff_C, hlc, mul_one]
    exact ⟨rfl, rfl⟩
  have hM_off : ∀ i ∈ Finset.univ.erase lastIdx, ∀ j : Fin p, j ≠ i →
      (M j i).degree ≤ ((s + r - n - m - 1 : ℕ) : WithBot ℕ) := by
    intro i hi j hji
    have hMji : M j i = C (den j : ℤ) * altRowPoly (x j) r s i := by
      simp [M, altPeriodicMatrix, lastIdx, Finset.ne_of_mem_erase hi]
    rw [hMji, degree_C_mul (Int.natCast_ne_zero.mpr (hden j).ne')]
    exact degree_altRowPoly_offDiag_le hm hr hs hji.symm (hpref j)
  have hM_last := degree_and_leadingCoeff_altPeriodicMatrix_lastCol
    hnum hden hn hm hr hs hpref
  let D : ℕ := (p - 1) * (s + r - n - 1) + (r + s)
  let term : Equiv.Perm (Fin p) → ℤ[X] :=
    fun σ ↦ (Equiv.Perm.sign σ : ℤ[X]) * ∏ i : Fin p, M (σ i) i
  have hcard_er : (Finset.univ.erase lastIdx).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ lastIdx), Finset.card_fin]
  have hterm_one : (term 1).degree = (D : WithBot ℕ) ∧
      (term 1).leadingCoeff =
        -((∏ i ∈ Finset.univ.erase lastIdx, (den i : ℤ)) * (num lastIdx : ℤ)) := by
    have ht1 : term 1 = M lastIdx lastIdx * ∏ i ∈ Finset.univ.erase lastIdx, M i i := by
      dsimp [term]
      rw [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ M i i) (Finset.mem_univ lastIdx)]
    rw [ht1, degree_mul, leadingCoeff_mul, (hM_last lastIdx).1, (hM_last lastIdx).2,
      degree_prod, leadingCoeff_prod,
      Finset.sum_congr rfl fun i hi ↦ (hM_diag i hi).1, Finset.sum_const, hcard_er, nsmul_eq_mul,
      Finset.prod_congr rfl fun i hi ↦ (hM_diag i hi).2]
    exact ⟨by norm_cast; dsimp [D]; omega, by ring⟩
  have hterm_lt : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin p)),
      (term σ).degree < (D : WithBot ℕ) := by
    intro σ hσ
    have hex_mov : ∃ i₀ ∈ Finset.univ.erase lastIdx, σ i₀ ≠ i₀ := by
      by_contra! hfix
      refine Finset.ne_of_mem_erase hσ (Equiv.ext fun i ↦ ?_)
      by_cases hi : i = lastIdx
      · subst hi
        by_contra hmov
        exact hmov (σ.injective (hfix (σ lastIdx) (Finset.mem_erase.mpr ⟨hmov, Finset.mem_univ _⟩)))
      · exact hfix i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hex_mov
    have hsign_le : (term σ).degree ≤ (∏ i : Fin p, M (σ i) i).degree := by
      dsimp [term]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs1 | hs1 <;> simp [hs1]
    refine hsign_le.trans_lt ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ M (σ i) i) (Finset.mem_univ lastIdx)]
    refine (degree_mul_le _ _).trans_lt ?_
    rw [(hM_last (σ lastIdx)).1, ← Finset.mul_prod_erase (Finset.univ.erase lastIdx)
      (fun i ↦ M (σ i) i) hi₀_mem]
    have hrest_le : (∏ i ∈ (Finset.univ.erase lastIdx).erase i₀, M (σ i) i).degree ≤
        (((p - 2) * (s + r - n - 1) : ℕ) : WithBot ℕ) := by
      refine (degree_prod_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ ↦ ((s + r - n - 1 : ℕ) : WithBot ℕ)) fun i hi ↦ ?_).trans
          ?_)
      · have hi_er := Finset.mem_of_mem_erase hi
        by_cases hσi : σ i = i
        · rw [hσi, (hM_diag i hi_er).1]
        · exact (hM_off i hi_er (σ i) hσi).trans (by norm_cast; omega)
      · have hcard2 : ((Finset.univ.erase lastIdx).erase i₀).card = p - 2 := by
          rw [Finset.card_erase_of_mem hi₀_mem, hcard_er]; omega
        rw [Finset.sum_const, hcard2, nsmul_eq_mul]; norm_cast
    have hmul_sub : (M (σ i₀) i₀ * ∏ i ∈ (Finset.univ.erase lastIdx).erase i₀, M (σ i) i).degree ≤
        (((s + r - n - m - 1) + (p - 2) * (s + r - n - 1) : ℕ) : WithBot ℕ) :=
      (degree_mul_le _ _).trans ((add_le_add (hM_off i₀ hi₀_mem (σ i₀) hi₀_ne) hrest_le).trans
        (by norm_cast))
    have hp2 : 2 ≤ p := by
      have := i₀.isLt
      have : i₀.val ≠ p - 1 := fun h ↦ (Finset.ne_of_mem_erase hi₀_mem) (Fin.ext h)
      omega
    refine (add_le_add le_rfl hmul_sub).trans_lt ?_
    norm_cast
    have hp1 : p - 1 = 1 + (p - 2) := by omega
    dsimp [D]; rw [hp1, add_mul, one_mul]; omega
  have hdet_eq : M.det = (∑ σ ∈ Finset.univ.erase 1, term σ) + term 1 := by
    rw [add_comm, Matrix.det_apply']
    exact (Finset.add_sum_erase Finset.univ term (Finset.mem_univ 1)).symm
  have hsum_lt : (∑ σ ∈ Finset.univ.erase 1, term σ).degree < (term 1).degree := by
    rw [hterm_one.1]
    exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe D)).mpr hterm_lt)
  rw [hdet_eq]
  exact ⟨(degree_add_eq_right_of_degree_lt hsum_lt).trans hterm_one.1,
    (leadingCoeff_add_of_degree_lt hsum_lt).trans hterm_one.2⟩

/-! ### 3. Diagonal Dominance and Algebraic Rationality of `B` -/

private lemma eval_altRowPoly_offDiag_le {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {x : ℕ → ℕ} (hx_lt : ∀ t, (x t : ℝ) < altSeq B t)
    {n m r s : ℕ} (hm : 1 ≤ m) (hr : n + m < r) (hs : 1 ≤ s) {j i : Fin p} (hij : i ≠ j)
    (hpref : ∀ t < (n + m) * p, x t = if t = n * p + j.val then 1 else 0) :
    let δ := altProd B
    0 ≤ aeval δ (altRowPoly x r s i) ∧
      aeval δ (altRowPoly x r s i) ≤
        2 * δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1)) * (⌊B i⌋₊ : ℝ) := by
  intro δ
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ1
  have hδ_sub : 0 < δ - 1 := sub_pos.mpr hδ1
  have hds_sub : 0 < δ ^ s - 1 := sub_pos.mpr (one_lt_pow₀ hδ1 (by omega))
  have hdigit_le : ∀ u : ℕ, (x (u * p + i.val) : ℝ) ≤ (⌊B i⌋₊ : ℝ) := fun u ↦ by
    have hlt := hx_lt (u * p + i.val)
    rw [altSeq_apply] at hlt
    have hmod : (u * p + i.val) % p = i.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    have hfin : (⟨(u * p + i.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) = i := Fin.ext hmod
    rw [hfin] at hlt
    exact_mod_cast Nat.le_floor hlt.le
  have hpre_eq : aeval δ (altPreperiodPoly x r i) =
      ∑ u ∈ Finset.Ico (n + m) r, (x (u * p + i.val) : ℝ) * δ ^ (r - 1 - u) := by
    rw [altPreperiodPoly_split_of_prefix hm hr hpref i, ite_eq_right hij, zero_add]
    simp [map_sum, map_mul, map_pow]
  have hpre_nn : 0 ≤ aeval δ (altPreperiodPoly x r i) :=
    hpre_eq ▸ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ_pos.le _)
  have hper_nn : 0 ≤ aeval δ (altPeriodPoly x r s i) :=
    eval_altPeriodPoly x r s i δ ▸
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ_pos.le _)
  have hpre_le : aeval δ (altPreperiodPoly x r i) ≤
      (⌊B i⌋₊ : ℝ) * (δ ^ (r - n - m) / (δ - 1)) := by
    rw [hpre_eq]
    refine (sum_Ico_pow_sub_le hr.le hδ_pos.le fun u _ ↦ hdigit_le u).trans ?_
    rw [geom_sum_eq hδ1.ne', Nat.sub_sub]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hδ_sub.le)
      (Nat.cast_nonneg _)
  have hper_le : aeval δ (altPeriodPoly x r s i) ≤ (⌊B i⌋₊ : ℝ) * ((δ ^ s - 1) / (δ - 1)) := by
    rw [eval_altPeriodPoly]
    exact (sum_range_pow_sub_le hδ_pos.le fun v _ ↦ hdigit_le (r + v)).trans
      (by rw [geom_sum_eq hδ1.ne'])
  have hrow_eval : aeval δ (altRowPoly x r s i) =
      (δ ^ s - 1) * aeval δ (altPreperiodPoly x r i) + aeval δ (altPeriodPoly x r s i) := by
    simp [altRowPoly]
  rw [hrow_eval]
  refine ⟨add_nonneg (mul_nonneg hds_sub.le hpre_nn) hper_nn, ?_⟩
  have h1_le_pow : 1 ≤ δ ^ (r - n - m) := one_le_pow₀ hδ1.le
  calc (δ ^ s - 1) * aeval δ (altPreperiodPoly x r i) + aeval δ (altPeriodPoly x r s i)
      ≤ (δ ^ s - 1) * ((⌊B i⌋₊ : ℝ) * (δ ^ (r - n - m) / (δ - 1))) +
          (⌊B i⌋₊ : ℝ) * ((δ ^ s - 1) / (δ - 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpre_le hds_sub.le) hper_le
    _ = (δ ^ (r - n - m) + 1) * ((δ ^ s - 1) / (δ - 1)) * (⌊B i⌋₊ : ℝ) := by ring
    _ ≤ 2 * δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1)) * (⌊B i⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hds_sub.le hδ_sub.le))
          (Nat.cast_nonneg _)

private lemma eval_altRowPoly_diag_ge {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {x : ℕ → ℕ} {n m r s : ℕ} (hm : 1 ≤ m) (hr : n + m < r) (hs : 1 ≤ s)
    (j : Fin p) (hpref : ∀ t < (n + m) * p, x t = if t = n * p + j.val then 1 else 0) :
    let δ := altProd B
    δ ^ (r - 1 - n) * (δ ^ s - 1) ≤ aeval δ (altRowPoly x r s j) := by
  intro δ
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ1
  have hds_sub : 0 < δ ^ s - 1 := sub_pos.mpr (one_lt_pow₀ hδ1 (by omega))
  have hpre_ge : δ ^ (r - 1 - n) ≤ aeval δ (altPreperiodPoly x r j) := by
    rw [altPreperiodPoly_split_of_prefix hm hr hpref j, ite_eq_left rfl]
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, map_natCast, le_add_iff_nonneg_right]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ_pos.le _)
  have hper_nn : 0 ≤ aeval δ (altPeriodPoly x r s j) :=
    eval_altPeriodPoly x r s j δ ▸
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ_pos.le _)
  simp only [altRowPoly, map_add, map_mul, map_sub, map_pow, map_one, aeval_X]
  linarith [mul_le_mul_of_nonneg_left hpre_ge hds_sub.le]

private lemma rank_altPeriodicMatrix_map_aeval {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {x : Fin p → ℕ → ℕ} {num den : Fin p → ℕ}
    (hden : ∀ j, 0 < den j) (hx_lt : ∀ j t, (x j t : ℝ) < altSeq B t)
    {n m r s : ℕ} (hm : 1 ≤ m) (hr : n + m < r) (hs : 1 ≤ s)
    (hm_dom : 2 * ∑ i : Fin p, (⌊B i⌋₊ : ℝ) < (altProd B) ^ (m - 1) * (altProd B - 1))
    (hpref : ∀ j : Fin p, ∀ t < (n + m) * p, x j t = if t = n * p + j.val then 1 else 0)
    (hMv : ((altPeriodicMatrix x num den r s).map (aeval (altProd B))) *ᵥ altWeightVec B = 0) :
    ((altPeriodicMatrix x num den r s).map (aeval (altProd B))).rank = p - 1 := by
  let δ := altProd B
  let MR : Matrix (Fin p) (Fin p) ℝ := (altPeriodicMatrix x num den r s).map (aeval δ)
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ1
  have hδ_sub : 0 < δ - 1 := sub_pos.mpr hδ1
  have hds_sub : 0 < δ ^ s - 1 := sub_pos.mpr (one_lt_pow₀ hδ1 (by omega))
  have hrank_le : MR.rank ≤ p - 1 := by
    have hrr := MR.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrr
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker MR.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨altWeightVec B, LinearMap.mem_ker.mpr hMv⟩,
        fun h0 ↦ altWeightVec_ne_zero B (congrArg Subtype.val h0)⟩
    omega
  let ι : Fin (p - 1) → Fin p := fun k ↦ ⟨k.val, by omega⟩
  let A : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ := MR.submatrix ι ι
  have hA_det : A.det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun k ↦ ?_
    have hι_ne_last : ∀ l : Fin (p - 1),
        ι l ≠ ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ := fun l h ↦
      absurd (congrArg Fin.val h) (by dsimp [ι]; omega)
    have hA_entry : ∀ l : Fin (p - 1),
        A k l = (den (ι k) : ℝ) * aeval δ (altRowPoly (x (ι k)) r s (ι l)) := fun l ↦ by
      simp [A, MR, altPeriodicMatrix, hι_ne_last l]
    have hden_k_pos : (0 : ℝ) < (den (ι k) : ℝ) := Nat.cast_pos.mpr (hden (ι k))
    have hdiag_ge := eval_altRowPoly_diag_ge hB hm hr hs (ι k) (hpref (ι k))
    have hdiag_pos : 0 < aeval δ (altRowPoly (x (ι k)) r s (ι k)) :=
      lt_of_lt_of_le (mul_pos (pow_pos hδ_pos _) hds_sub) hdiag_ge
    rw [hA_entry k, Real.norm_of_nonneg (mul_pos hden_k_pos hdiag_pos).le]
    have hinj : Function.Injective ι := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)
    have hsum_off : ∑ l ∈ Finset.univ.erase k, ‖A k l‖ =
        (den (ι k) : ℝ) * ∑ l ∈ Finset.univ.erase k,
          aeval δ (altRowPoly (x (ι k)) r s (ι l)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      obtain ⟨hnn, _⟩ := eval_altRowPoly_offDiag_le hB (hx_lt (ι k)) hm hr hs
        (hinj.ne (Finset.ne_of_mem_erase hl)) (hpref (ι k))
      rw [hA_entry l, Real.norm_of_nonneg (mul_nonneg hden_k_pos.le hnn)]
    rw [hsum_off]
    refine mul_lt_mul_of_pos_left ?_ hden_k_pos
    let S_fl : ℝ := ∑ i : Fin p, (⌊B i⌋₊ : ℝ)
    have hoff_le : ∑ l ∈ Finset.univ.erase k, aeval δ (altRowPoly (x (ι k)) r s (ι l)) ≤
        2 * δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1)) * S_fl := by
      calc ∑ l ∈ Finset.univ.erase k, aeval δ (altRowPoly (x (ι k)) r s (ι l))
          ≤ ∑ l ∈ Finset.univ.erase k,
              2 * δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1)) * (⌊B (ι l)⌋₊ : ℝ) :=
            Finset.sum_le_sum fun l hl ↦ (eval_altRowPoly_offDiag_le hB (hx_lt (ι k)) hm hr hs
              (hinj.ne (Finset.ne_of_mem_erase hl)) (hpref (ι k))).2
        _ = 2 * δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1)) *
              ∑ l ∈ Finset.univ.erase k, (⌊B (ι l)⌋₊ : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ 2 * δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1)) * S_fl := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∑ l ∈ Finset.univ.erase k, (⌊B (ι l)⌋₊ : ℝ)
                ≤ ∑ l : Fin (p - 1), (⌊B (ι l)⌋₊ : ℝ) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
              _ = ∑ i ∈ Finset.univ.image ι, (⌊B i⌋₊ : ℝ) :=
                  (Finset.sum_image (f := fun i ↦ (⌊B i⌋₊ : ℝ)) fun _ _ _ _ h ↦ hinj h).symm
              _ ≤ S_fl := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hexp_split : δ ^ (r - 1 - n) = δ ^ (r - n - m) * δ ^ (m - 1) := by
      rw [← pow_add]; congr 1; omega
    have hpos_fac : 0 < δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1)) :=
      mul_pos (pow_pos hδ_pos _) (div_pos hds_sub hδ_sub)
    have hstrict : 2 * δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1)) * S_fl <
        δ ^ (r - 1 - n) * (δ ^ s - 1) := by
      rw [hexp_split]
      calc 2 * δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1)) * S_fl
          = (2 * S_fl) * (δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1))) := by ring
        _ < (δ ^ (m - 1) * (δ - 1)) * (δ ^ (r - n - m) * ((δ ^ s - 1) / (δ - 1))) :=
            mul_lt_mul_of_pos_right hm_dom hpos_fac
        _ = δ ^ (r - n - m) * δ ^ (m - 1) * (δ ^ s - 1) := by field_simp [hδ_sub.ne']
    exact hoff_le.trans_lt (hstrict.trans_le hdiag_ge)
  have hrank_ge : p - 1 ≤ MR.rank := by
    have hA_rank : A.rank = p - 1 := by rw [Matrix.rank_of_det_ne_zero hA_det, Fintype.card_fin]
    exact hA_rank ▸ Matrix.rank_submatrix_le MR ι ι
  exact le_antisymm hrank_le hrank_ge

/-- If `B : Fin p → ℝ` is an alternate base and there exists `γ > 0` such that every rational
`q ∈ [0, γ)` has an eventually periodic greedy `altSeq B`-expansion, then `altProd B` is algebraic
over `ℚ` and `B j ∈ ℚ⟮altProd B⟯` for every `j : Fin p`. -/
theorem isAlgebraic_and_mem_adjoin_of_rat_eventuallyPeriodic {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {γ : ℝ} (hγ : 0 < γ)
    (hper : ∀ q : ℚ, (q : ℝ) ∈ Set.Ico 0 γ →
      IsEventuallyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ))) :
    IsAlgebraic ℚ (altProd B) ∧ ∀ j : Fin p, B j ∈ ℚ⟮altProd B⟯ := by
  let δ := altProd B
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ1
  have hδ_sub : 0 < δ - 1 := sub_pos.mpr hδ1
  obtain ⟨n, hn1, hδn_gt⟩ := exists_pow_gt_of_one_lt hδ1 (1 / γ)
  have hinv_δn_lt : 1 / δ ^ n < γ := (div_lt_iff₀ (pow_pos hδ_pos n)).mpr
    ((div_lt_iff₀ hγ).mp hδn_gt |>.trans_eq (mul_comm _ _))
  have hinv_δn_lt_one : 1 / δ ^ n < 1 :=
    (div_lt_one (pow_pos hδ_pos n)).mpr (one_lt_pow₀ hδ1 (by omega))
  let S_fl : ℝ := ∑ i : Fin p, (⌊B i⌋₊ : ℝ)
  obtain ⟨m_sub, _, hm_gt⟩ := exists_pow_gt_of_one_lt hδ1 ((2 * S_fl) / (δ - 1))
  obtain ⟨m, hm1, hm_dom⟩ : ∃ m : ℕ, 1 ≤ m ∧ 2 * S_fl < δ ^ (m - 1) * (δ - 1) :=
    ⟨m_sub + 1, Nat.succ_pos m_sub, (div_lt_iff₀ hδ_sub).mp hm_gt⟩
  have hex_rat : ∀ j : Fin p, ∃ q : ℚ, 0 < q ∧ (q : ℝ) < min 1 γ ∧
      ∀ t < (n + m) * p,
        greedyDigit (altSeq B) (q : ℝ) t = if t = n * p + j.val then 1 else 0 := by
    intro j
    let kj : ℕ := n * p + j.val; let ℓj : ℕ := m * p - 1 - j.val
    have hkj_ℓj : kj + ℓj = (n + m) * p - 1 := by
      have : j.val + 1 ≤ m * p := j.isLt.trans_le (by simpa using Nat.mul_le_mul_right p hm1)
      dsimp [kj, ℓj]; rw [Nat.add_mul]; omega
    obtain ⟨bj, hbj_gt, _, hbj_pref⟩ :=
      exists_Ioo_subset_Ico_with_prefix hB.isCantorBase_altSeq kj ℓj
    let aj : ℝ := 1 / baseProd (altSeq B) (kj + 1)
    have haj_pos : 0 < aj := div_pos zero_lt_one (hB.isCantorBase_altSeq.baseProd_pos (kj + 1))
    have haj_lt_δn : aj < 1 / δ ^ n := by
      dsimp [aj]; rw [← baseProd_altSeq_mul_period B n]
      exact one_div_lt_one_div_of_lt (hB.isCantorBase_altSeq.baseProd_pos (n * p))
        (hB.isCantorBase_altSeq.strictMono_baseProd (by dsimp [kj]; omega))
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_min hbj_gt haj_lt_δn)
    obtain ⟨hp1, hp2, hp3⟩ := hbj_pref (q : ℝ) ⟨hq_gt.le, hq_lt.trans_le (min_le_left _ _)⟩
    refine ⟨q, by exact_mod_cast haj_pos.trans hq_gt,
      (hq_lt.trans_le (min_le_right _ _)).trans (lt_min hinv_δn_lt_one hinv_δn_lt), fun t ht ↦ ?_⟩
    rcases lt_trichotomy t kj with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne, hp1 t hlt]
    · rw [ite_eq_left rfl, hp2]
    · rw [ite_eq_right hgt.ne', hp3 t hgt (by rw [hkj_ℓj]; omega)]
  choose q hq_pos hq_lt_min hq_pref using hex_rat
  let x : Fin p → ℕ → ℕ := fun j ↦ greedyDigit (altSeq B) (q j : ℝ)
  let num : Fin p → ℕ := fun j ↦ (q j).num.natAbs; let den : Fin p → ℕ := fun j ↦ (q j).den
  have hnum_pos : ∀ j, 0 < num j := fun j ↦ Int.natAbs_pos.mpr (Rat.num_pos.mpr (hq_pos j)).ne'
  have hden_pos : ∀ j, 0 < den j := fun j ↦ (q j).den_pos
  have hq_eq_div : ∀ j, (q j : ℝ) = (num j : ℝ) / (den j : ℝ) := fun j ↦ by
    have hcast : ((num j : ℤ) : ℝ) = ((q j).num : ℝ) := by
      dsimp [num]; exact_mod_cast Int.natAbs_of_nonneg (Rat.num_pos.mpr (hq_pos j)).le
    rw [Rat.cast_def, ← hcast]; rfl
  obtain ⟨r, s, hr_gt, hs_pos, hper_rs⟩ := exists_common_period
    (fun j ↦ hper (q j) ⟨(Rat.cast_pos.mpr (hq_pos j)).le,
      (hq_lt_min j).trans_le (min_le_right _ _)⟩) (n + m)
  have hrep : ∀ j, IsCantorRep (altSeq B) ((num j : ℝ) / (den j : ℝ)) (x j) := fun j ↦ by
    rw [← hq_eq_div j]
    exact isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
      ⟨(Rat.cast_pos.mpr (hq_pos j)).le, ((hq_lt_min j).trans_le (min_le_left _ _)).le⟩
  let M : Matrix (Fin p) (Fin p) ℤ[X] := altPeriodicMatrix x num den r s
  have hMv : (M.map (aeval δ)) *ᵥ altWeightVec B = 0 :=
    altPeriodicMatrix_mulVec_altWeightVec hB hden_pos hrep hs_pos hper_rs
  obtain ⟨hdet_deg, _⟩ :=
    det_altPeriodicMatrix_degree_and_leadingCoeff hnum_pos hden_pos hn1 hm1 hr_gt hs_pos hq_pref
  have hM_det : M.det ≠ 0 := fun h0 ↦ by
    rw [h0, degree_zero] at hdet_deg; exact WithBot.bot_ne_coe hdet_deg
  have hx_lt : ∀ j t, (x j t : ℝ) < altSeq B t := fun j ↦
    greedyDigit_lt_base hB.isCantorBase_altSeq
      ⟨(Rat.cast_pos.mpr (hq_pos j)).le, (hq_lt_min j).trans_le (min_le_left _ _)⟩
  have hrank : (M.map (aeval δ)).rank = p - 1 :=
    rank_altPeriodicMatrix_map_aeval hB hden_pos hx_lt hm1 hr_gt hs_pos hm_dom hq_pref hMv
  exact isAlgebraic_and_mem_adjoin_of_poly_matrix hB M hM_det hMv hrank

/-! ### 4. Algebraic Integrality of `altProd B` -/

private lemma exists_annihilating_poly_leadingCoeff {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {γ : ℝ}
    (hper : ∀ q : ℚ, (q : ℝ) ∈ Set.Ico 0 γ →
      IsEventuallyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ)))
    {n : ℕ} (hn1 : 1 ≤ n) (den : Fin p → ℕ) (hden_pos : ∀ j, 0 < den j)
    (hq_lt : ∀ j, (1 / (den j : ℝ)) < min 1 γ)
    (hpref : ∀ j : Fin p, ∀ t < (n + 1) * p,
      greedyDigit (altSeq B) (1 / (den j : ℝ)) t = if t = n * p + j.val then 1 else 0) :
    let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
    ∃ F : ℤ[X], F ≠ 0 ∧ aeval (altProd B) F = 0 ∧
      F.leadingCoeff = -(∏ i ∈ Finset.univ.erase lastIdx, (den i : ℤ)) := by
  intro lastIdx; let δ := altProd B; let q_rat : Fin p → ℚ := fun j ↦ 1 / (den j : ℚ)
  have hq_cast : ∀ j, (q_rat j : ℝ) = 1 / (den j : ℝ) := fun j ↦ by simp [q_rat]
  let x : Fin p → ℕ → ℕ := fun j ↦ greedyDigit (altSeq B) (1 / (den j : ℝ))
  have hx_per : ∀ j, IsEventuallyPeriodicSeq (x j) := fun j ↦ by
    have h := hper (q_rat j) ⟨by rw [hq_cast]; positivity,
      by rw [hq_cast]; exact (hq_lt j).trans_le (min_le_right _ _)⟩
    rwa [hq_cast] at h
  obtain ⟨r, s, hr_gt, hs_pos, hper_rs⟩ := exists_common_period hx_per (n + 1)
  have hrep : ∀ j, IsCantorRep (altSeq B) ((1 : ℕ) / (den j : ℝ)) (x j) := fun j ↦ by
    rw [Nat.cast_one]
    exact isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
      ⟨by positivity, ((hq_lt j).trans_le (min_le_left _ _)).le⟩
  let M : Matrix (Fin p) (Fin p) ℤ[X] := altPeriodicMatrix x (fun _ ↦ 1) den r s
  have hMv : (M.map (aeval δ)) *ᵥ altWeightVec B = 0 :=
    altPeriodicMatrix_mulVec_altWeightVec hB hden_pos hrep hs_pos hper_rs
  obtain ⟨hdeg, hlc⟩ := det_altPeriodicMatrix_degree_and_leadingCoeff
    (fun _ ↦ Nat.one_pos) hden_pos hn1 le_rfl hr_gt hs_pos hpref
  have hF_ne : M.det ≠ 0 := fun h0 ↦ by
    rw [h0, degree_zero] at hdeg; exact WithBot.bot_ne_coe hdeg
  have hdet_zero : (M.map (aeval δ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨altWeightVec B, altWeightVec_ne_zero B, hMv⟩
  have haeval : aeval δ M.det = 0 := by
    have hmap : (aeval δ).toRingHom.mapMatrix M = M.map (aeval δ) := by ext; rfl
    change (aeval δ).toRingHom M.det = 0
    rw [RingHom.map_det (aeval δ).toRingHom M, hmap, hdet_zero]
  exact ⟨M.det, hF_ne, haeval, by rw [hlc, Nat.cast_one, mul_one]⟩

/-- If `B : Fin p → ℝ` is an alternate base and there exists `γ > 0` such that every rational
`q ∈ [0, γ)` has an eventually periodic greedy `altSeq B`-expansion, then `altProd B` is an
algebraic integer (`IsIntegral ℤ (altProd B)`). -/
theorem isIntegral_altProd_of_rat_eventuallyPeriodic {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {γ : ℝ} (hγ : 0 < γ)
    (hper : ∀ q : ℚ, (q : ℝ) ∈ Set.Ico 0 γ →
      IsEventuallyPeriodicSeq (greedyDigit (altSeq B) (q : ℝ))) :
    IsIntegral ℤ (altProd B) := by
  let δ := altProd B
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ1
  let ℓ : Fin p → ℝ := fun j ↦ 1 / baseProd (altSeq B) (j.val + 1)
  have hℓ_pos : ∀ j, 0 < ℓ j := fun j ↦
    div_pos zero_lt_one (hB.isCantorBase_altSeq.baseProd_pos (j.val + 1))
  have hex_r : ∀ j : Fin p, ∃ rj : ℝ, ℓ j < rj ∧ rj < 1 ∧
      ∀ t ∈ Set.Ioo (ℓ j) rj, ∀ v < p,
        greedyDigit (altSeq B) t v = if v = j.val then 1 else 0 := by
    intro j
    obtain ⟨rj, hrj_gt, hrj_lt, hrj_pref⟩ :=
      exists_Ioo_subset_Ico_with_prefix hB.isCantorBase_altSeq j.val (p - 1 - j.val)
    refine ⟨rj, hrj_gt, hrj_lt, fun t ht v hv ↦ ?_⟩
    obtain ⟨hp1, hp2, hp3⟩ := hrj_pref t ⟨ht.1.le, ht.2⟩
    rcases lt_trichotomy v j.val with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne, hp1 v hlt]
    · rw [ite_eq_left rfl, hp2]
    · rw [ite_eq_right hgt.ne', hp3 v hgt (by have := j.isLt; omega)]
  choose r hr_gt hr_lt hr_pref using hex_r
  have hr_pos : ∀ j, 0 < r j := fun j ↦ (hℓ_pos j).trans (hr_gt j)
  have hIoo_disj : ∀ i j : Fin p, i ≠ j → Disjoint (Set.Ioo (ℓ i) (r i)) (Set.Ioo (ℓ j) (r j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    have h1 := hr_pref i t hti i.val i.isLt
    have h2 := hr_pref j t htj i.val i.isLt
    rw [ite_eq_left rfl] at h1
    rw [ite_eq_right (fun h ↦ hij (Fin.ext h))] at h2
    omega
  let ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j : Fin p ↦ r j / ℓ j)
  have hρ_gt1 : 1 < ρ := by
    rw [Finset.lt_inf'_iff]; exact fun j _ ↦ (one_lt_div (hℓ_pos j)).mpr (hr_gt j)
  let ε : ℝ := Real.sqrt ρ - 1
  have hε_pos : 0 < ε := by
    have : 1 < Real.sqrt ρ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hρ_gt1
    dsimp [ε]; linarith
  have hε_sq : ∀ j : Fin p, (1 + ε) ^ 2 ≤ r j / ℓ j := fun j ↦ by
    rw [show 1 + ε = Real.sqrt ρ by dsimp [ε]; ring, Real.sq_sqrt (zero_le_one.trans hρ_gt1.le)]
    exact Finset.inf'_le (fun k : Fin p ↦ r k / ℓ k) (Finset.mem_univ j)
  obtain ⟨A₁, hA₁⟩ := exists_nat_forall_gt_exists_prime_mem_Ioo hε_pos
  obtain ⟨n, hn1, hδn_gt_max⟩ := exists_pow_gt_of_one_lt hδ1 (max (1 / γ) (A₁ : ℝ))
  have hinv_δn_lt_γ : 1 / δ ^ n < γ := (div_lt_iff₀ (pow_pos hδ_pos n)).mpr
    ((div_lt_iff₀ hγ).mp ((le_max_left _ _).trans_lt hδn_gt_max) |>.trans_eq (mul_comm _ _))
  have hA₁_lt_δn : (A₁ : ℝ) < δ ^ n := (le_max_right _ _).trans_lt hδn_gt_max
  have hex_primes : ∀ j : Fin p, ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧
      δ ^ n / (q₁ : ℝ) ∈ Set.Ioo (ℓ j) (r j) ∧
      δ ^ n / (q₂ : ℝ) ∈ Set.Ioo (ℓ j) (r j) := by
    intro j
    let A : ℝ := δ ^ n / r j
    have hA_pos : 0 < A := div_pos (pow_pos hδ_pos n) (hr_pos j)
    have hA_gt : (A₁ : ℝ) < A := hA₁_lt_δn.trans
      ((lt_div_iff₀ (hr_pos j)).mpr (mul_lt_of_lt_one_right (pow_pos hδ_pos n) (hr_lt j)))
    obtain ⟨q₁, hq₁_prime, hq₁_Ioo⟩ := hA₁ A hA_gt
    obtain ⟨q₂, hq₂_prime, hq₂_Ioo⟩ := hA₁ (A * (1 + ε))
      (hA_gt.trans (lt_mul_of_one_lt_right hA_pos (by linarith)))
    have hlt_q : (q₁ : ℝ) < (q₂ : ℝ) := hq₁_Ioo.2.trans hq₂_Ioo.1
    have hright : A * (1 + ε) * (1 + ε) ≤ δ ^ n / ℓ j := by
      calc A * (1 + ε) * (1 + ε) = (δ ^ n / r j) * (1 + ε) ^ 2 := by dsimp [A]; ring
        _ ≤ (δ ^ n / r j) * (r j / ℓ j) := mul_le_mul_of_nonneg_left (hε_sq j) hA_pos.le
        _ = δ ^ n / ℓ j := by field_simp [(hr_pos j).ne', (hℓ_pos j).ne']
    have h_in_Ioo : ∀ q : ℕ, (q : ℝ) ∈ Set.Ioo (δ ^ n / r j) (δ ^ n / ℓ j) →
        δ ^ n / (q : ℝ) ∈ Set.Ioo (ℓ j) (r j) := fun q hq ↦ by
      have hq_pos : 0 < (q : ℝ) := hA_pos.trans hq.1
      exact ⟨(lt_div_iff₀ hq_pos).mpr (by linarith [(lt_div_iff₀ (hℓ_pos j)).mp hq.2]),
        (div_lt_iff₀ hq_pos).mpr (by linarith [(div_lt_iff₀ (hr_pos j)).mp hq.1])⟩
    have h1_lt : 1 < 1 + ε := by linarith
    exact ⟨q₁, q₂, hq₁_prime, hq₂_prime, fun h ↦ hlt_q.ne (by rw [h]),
      h_in_Ioo q₁ ⟨hq₁_Ioo.1, hq₁_Ioo.2.trans (lt_of_lt_of_le
        (lt_mul_of_one_lt_right (mul_pos hA_pos (by linarith)) h1_lt) hright)⟩,
      h_in_Ioo q₂ ⟨(lt_mul_of_one_lt_right hA_pos h1_lt).trans hq₂_Ioo.1,
        hq₂_Ioo.2.trans_le hright⟩⟩
  choose q₁ q₂ hq₁_prime hq₂_prime hq_ne hq₁_mem hq₂_mem using hex_primes
  have hscaled : ∀ (den : Fin p → ℕ), (∀ j, 0 < den j) →
      (∀ j, δ ^ n / (den j : ℝ) ∈ Set.Ioo (ℓ j) (r j)) →
      (∀ j, 1 / (den j : ℝ) < min 1 γ) ∧
        (∀ j : Fin p, ∀ t < (n + 1) * p,
          greedyDigit (altSeq B) (1 / (den j : ℝ)) t = if t = n * p + j.val then 1 else 0) := by
    intro den hden_pos hmem
    refine ⟨fun j ↦ ?_, fun j t ht ↦ ?_⟩
    · have ht_lt1 : δ ^ n / (den j : ℝ) < 1 := (hmem j).2.trans (hr_lt j)
      have hdiv_lt : 1 / (den j : ℝ) < 1 / δ ^ n := (lt_div_iff₀ (pow_pos hδ_pos n)).mpr
        (by simpa [div_eq_mul_inv, mul_comm] using ht_lt1)
      exact hdiv_lt.trans (lt_min ((div_lt_one (pow_pos hδ_pos n)).mpr
        (one_lt_pow₀ hδ1 (by omega))) hinv_δn_lt_γ)
    · let tj : ℝ := δ ^ n / (den j : ℝ)
      have htj_Ico : tj ∈ Set.Ico 0 1 :=
        ⟨((hℓ_pos j).trans (hmem j).1).le, (hmem j).2.trans (hr_lt j)⟩
      have hdiv_eq : 1 / (den j : ℝ) = tj / baseProd (altSeq B) (n * p) := by
        rw [baseProd_altSeq_mul_period]; dsimp [tj, δ]
        rw [div_right_comm, div_self (pow_pos hδ_pos n).ne']
      have ht_add : t < n * p + p := by rwa [Nat.add_mul, one_mul] at ht
      rw [hdiv_eq, greedyDigit_div_baseProd hB.isCantorBase_altSeq htj_Ico (n * p) t,
        shiftBase_altSeq_mul]
      split_ifs with hlt_np heq1 heq2
      · omega
      · rfl
      · rw [show t - n * p = j.val by omega]
        simpa using hr_pref j tj (hmem j) j.val j.isLt
      · rw [hr_pref j tj (hmem j) (t - n * p) (by omega), ite_eq_right (by omega)]
  obtain ⟨hq₁_lt, hq₁_pref⟩ := hscaled q₁ (fun j ↦ (hq₁_prime j).pos) hq₁_mem
  obtain ⟨hq₂_lt, hq₂_pref⟩ := hscaled q₂ (fun j ↦ (hq₂_prime j).pos) hq₂_mem
  obtain ⟨F, hF_ne, hF_eval, hF_lc⟩ :=
    exists_annihilating_poly_leadingCoeff hB hper hn1 q₁ (fun j ↦ (hq₁_prime j).pos) hq₁_lt hq₁_pref
  obtain ⟨G, hG_ne, hG_eval, hG_lc⟩ :=
    exists_annihilating_poly_leadingCoeff hB hper hn1 q₂ (fun j ↦ (hq₂_prime j).pos) hq₂_lt hq₂_pref
  have hcop : IsCoprime F.leadingCoeff G.leadingCoeff := by
    rw [hF_lc, hG_lc, IsCoprime.neg_left_iff, IsCoprime.neg_right_iff]
    refine IsCoprime.prod_left fun i _ ↦ IsCoprime.prod_right fun j _ ↦ ?_
    have hne_ij : q₁ i ≠ q₂ j := by
      by_cases hij : i = j
      · subst hij; exact hq_ne i
      · exact fun heq ↦ Set.disjoint_left.mp (hIoo_disj i j hij) (hq₁_mem i) (heq ▸ hq₂_mem j)
    exact Nat.Coprime.isCoprime ((Nat.coprime_primes (hq₁_prime i) (hq₂_prime j)).mpr hne_ij)
  obtain ⟨u, v, huv⟩ := hcop
  let N : ℕ := max F.natDegree G.natDegree
  let F₁ : ℤ[X] := F * X ^ (N - F.natDegree); let G₁ : ℤ[X] := G * X ^ (N - G.natDegree)
  let P : ℤ[X] := C u * F₁ + C v * G₁
  have hF₁_deg : F₁.natDegree = N := by
    dsimp [F₁]; rw [natDegree_mul hF_ne (monic_X_pow _).ne_zero, natDegree_X_pow]
    have : F.natDegree ≤ N := le_max_left _ _; omega
  have hG₁_deg : G₁.natDegree = N := by
    dsimp [G₁]; rw [natDegree_mul hG_ne (monic_X_pow _).ne_zero, natDegree_X_pow]
    have : G.natDegree ≤ N := le_max_right _ _; omega
  have hF₁_lc : F₁.coeff N = F.leadingCoeff := by
    rw [← hF₁_deg, ← leadingCoeff, leadingCoeff_mul, (monic_X_pow _).leadingCoeff, mul_one]
  have hG₁_lc : G₁.coeff N = G.leadingCoeff := by
    rw [← hG₁_deg, ← leadingCoeff, leadingCoeff_mul, (monic_X_pow _).leadingCoeff, mul_one]
  have hP_deg_le : P.natDegree ≤ N := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    simp only [P, coeff_add, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hF₁_deg ▸ hk),
      coeff_eq_zero_of_natDegree_lt (hG₁_deg ▸ hk), mul_zero, add_zero]
  have hP_monic : P.Monic := monic_of_natDegree_le_of_coeff_eq_one N hP_deg_le
    (by simp only [P, coeff_add, coeff_C_mul, hF₁_lc, hG₁_lc, huv])
  exact ⟨P, hP_monic, by rw [← aeval_def]; simp [P, F₁, G₁, hF_eval, hG_eval]⟩

end Papers.arxiv_2402_01367
