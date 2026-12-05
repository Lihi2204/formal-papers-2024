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
# Finiteness Property `(F)`, Two-Way Finiteness Closure, and Zero-Padding Admissibility

This module formalizes the finiteness-property closure infrastructure
(Masáková–Pelantová–Studeničová `[MPS23-LNCS]`) and Remark 13 (`\label{re:hodneNul}`) in Section 5
(`\label{sec:sufficient}`) of `main.tex` (`arXiv:2402.01367`):

* shift invariance of `HasFinitenessProperty`, additive-group and `altProd`-scaling closure of
  `twoWayFinSet B`, inclusion `Algebra.adjoin ℤ {altProd B} ⊆ twoWayFinSet B`, finiteness of the
  greedy expansion of `1` in every cyclic shift `altShift B i`, and rationality
  `B j ∈ ℚ⟮altProd B⟯` of every base component from `HasFinitenessProperty B`;
* Remark 13 (`\label{re:hodneNul}`): uniform boundedness of zero-runs in
  `quasiGreedyOne (shiftBase (altSeq B) i)` under `HasFinitenessProperty B`, yielding both
  concatenation admissibility across `r * p` zero digits and admissibility of periodic repetitions
  of finite expansions with `r * p` leading zeros.

## Main declarations

* `Papers.«arxiv-2402.01367».mem_altFinSet_altShift_iff`,
  `Papers.«arxiv-2402.01367».HasFinitenessProperty.altShift`
* `Papers.«arxiv-2402.01367».mem_altFinSet_of_mem_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».altFinSet_subset_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».zero_mem_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».one_mem_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».neg_mem_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».altProd_mul_mem_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».div_altProd_mem_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».add_mem_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».sub_mem_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».adjoin_int_subset_twoWayFinSet`
* `Papers.«arxiv-2402.01367».isFiniteSeq_greedyDigit_one_of_hasFinitenessProperty`,
  `Papers.«arxiv-2402.01367».mul_altProd_pow_eq_sum_altPreperiodPoly`,
  `Papers.«arxiv-2402.01367».mem_adjoin_altProd_of_hasFinitenessProperty`
* `Papers.«arxiv-2402.01367».exists_zero_pad_admissible_of_hasFinitenessProperty`,
  `Papers.«arxiv-2402.01367».exists_periodic_zero_prefix_admissible_of_hasFinitenessProperty`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Section 2 (`\label{sec:preli}`),
  Equation (`\eqref{eq:F}`), and Section 5 (`\label{sec:sufficient}`):
  `Papers.«arxiv-2402.01367».mem_altFinSet_altShift_iff`,
  `Papers.«arxiv-2402.01367».HasFinitenessProperty.altShift`,
  `Papers.«arxiv-2402.01367».adjoin_int_subset_twoWayFinSet`,
  `Papers.«arxiv-2402.01367».isFiniteSeq_greedyDigit_one_of_hasFinitenessProperty`,
  `Papers.«arxiv-2402.01367».mem_adjoin_altProd_of_hasFinitenessProperty`.
- `main.tex` (`arXiv:2402.01367`), Remark 13 (`\label{re:hodneNul}`):
  `Papers.«arxiv-2402.01367».exists_zero_pad_admissible_of_hasFinitenessProperty`,
  `Papers.«arxiv-2402.01367».exists_periodic_zero_prefix_admissible_of_hasFinitenessProperty`.
-/

public section

namespace Papers.arxiv_2402_01367

open Filter Finset Matrix Numeration Polynomial
open scoped IntermediateField Topology

/-! ### 1. Finiteness Property Infrastructure (`[MPS23-LNCS]`) -/

/-- For `z ∈ [0, 1)`, `z` has a finite greedy expansion in `altShift B i` if and only if
`z / baseProd (altSeq B) i` has a finite greedy expansion in `B`. -/
theorem mem_altFinSet_altShift_iff {p : ℕ} [NeZero p] {B : Fin p → ℝ} (hB : IsAlternateBase B)
    (i : ℕ) {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) :
    z ∈ altFinSet (altShift B i) ↔ z / baseProd (altSeq B) i ∈ altFinSet B := by
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  rw [mem_altFinSet_iff, mem_altFinSet_iff, isFiniteSeq_iff, isFiniteSeq_iff]
  refine ⟨fun ⟨_, hfin⟩ ↦ ⟨div_baseProd_mem_Ico hβ hz i, ?_⟩, fun ⟨_, hfin⟩ ↦ ⟨hz, ?_⟩⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hfin
    refine eventually_atTop.mpr ⟨i + N, fun k hk ↦ ?_⟩
    rw [greedyDigit_div_baseProd hβ hz i k, ite_eq_right (by omega), shiftBase_altSeq]
    exact hN (k - i) (by omega)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp hfin
    refine eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
    have hstep := hN (i + t) (by omega)
    rwa [greedyDigit_div_baseProd hβ hz i (i + t), ite_eq_right (by omega), shiftBase_altSeq,
      Nat.add_sub_cancel_left] at hstep

/-- If an alternate base `B` satisfies `HasFinitenessProperty`, then so does every cyclic shift
`altShift B i`. -/
theorem HasFinitenessProperty.altShift {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hF : HasFinitenessProperty B) (i : ℕ) :
    HasFinitenessProperty (altShift B i) := by
  rw [hasFinitenessProperty_iff] at hF ⊢
  intro x hx y hy
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  have hx_div : x / baseProd (altSeq B) i ∈ altFinSet B :=
    (mem_altFinSet_altShift_iff hB i hx.1).mp hx
  have hy_div : y / baseProd (altSeq B) i ∈ altFinSet B :=
    (mem_altFinSet_altShift_iff hB i hy.1).mp hy
  refine ⟨fun hadd ↦ (mem_altFinSet_altShift_iff hB i hadd).mpr ?_,
    fun hsub ↦ (mem_altFinSet_altShift_iff hB i hsub).mpr ?_⟩
  · have hmem := div_baseProd_mem_Ico hβ hadd i
    rw [add_div] at hmem ⊢; exact (hF _ hx_div _ hy_div).1 hmem
  · have hmem := div_baseProd_mem_Ico hβ hsub i
    rw [sub_div] at hmem ⊢; exact (hF _ hx_div _ hy_div).2 hmem

private lemma div_altProd_pow_mem_altFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {z : ℝ} (hz : z ∈ altFinSet B) (m : ℕ) :
    z / (altProd B) ^ m ∈ altFinSet B := by
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  rw [mem_altFinSet_iff, isFiniteSeq_iff] at hz ⊢
  rw [← baseProd_altSeq_mul_period]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hz.2
  refine ⟨div_baseProd_mem_Ico hβ hz.1 (m * p), eventually_atTop.mpr ⟨m * p + N, fun t ht ↦ ?_⟩⟩
  rw [greedyDigit_div_baseProd hβ hz.1 (m * p) t, ite_eq_right (by omega), shiftBase_altSeq_mul]
  exact hN (t - m * p) (by omega)

/-- Any element of `twoWayFinSet B` lying in `[0, 1)` belongs to `altFinSet B`. -/
theorem mem_altFinSet_of_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {x : ℝ} (hx : x ∈ twoWayFinSet B) (hIco : x ∈ Set.Ico (0 : ℝ) 1) :
    x ∈ altFinSet B := by
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  rw [mem_twoWayFinSet_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rw [abs_of_nonneg hIco.1, ← baseProd_altSeq_mul_period, mem_altFinSet_iff, isFiniteSeq_iff] at hk
  obtain ⟨N, hN⟩ := eventually_atTop.mp hk.2
  rw [mem_altFinSet_iff, isFiniteSeq_iff]
  refine ⟨hIco, eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩⟩
  have hstep := hN (k * p + t) (by omega)
  rwa [greedyDigit_div_baseProd hβ hIco (k * p) (k * p + t), ite_eq_right (by omega),
    shiftBase_altSeq_mul, Nat.add_sub_cancel_left] at hstep

/-- Every element of `altFinSet B` belongs to `twoWayFinSet B`. -/
theorem altFinSet_subset_twoWayFinSet {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    altFinSet B ⊆ twoWayFinSet B := fun x hx ↦
  mem_twoWayFinSet_iff B x |>.mpr ⟨0, by rw [abs_of_nonneg hx.1.1, pow_zero, div_one]; exact hx⟩

/-- Zero belongs to `twoWayFinSet B`. -/
theorem zero_mem_twoWayFinSet {p : ℕ} [NeZero p] (B : Fin p → ℝ) :
    (0 : ℝ) ∈ twoWayFinSet B := by
  refine altFinSet_subset_twoWayFinSet B ?_
  rw [mem_altFinSet_iff, isFiniteSeq_iff, greedyDigit_zero]
  exact ⟨⟨le_rfl, zero_lt_one⟩, eventually_atTop.mpr ⟨0, fun _ _ ↦ rfl⟩⟩

/-- One belongs to `twoWayFinSet B` for every alternate base `B`. -/
theorem one_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ} (hB : IsAlternateBase B) :
    (1 : ℝ) ∈ twoWayFinSet B := by
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  have hp : 1 ≤ p := NeZero.pos p
  rw [mem_twoWayFinSet_iff]
  refine ⟨1, ?_⟩
  rw [abs_one, pow_one, ← baseProd_altSeq_period, mem_altFinSet_iff, isFiniteSeq_iff]
  refine ⟨Set.Ioo_subset_Ico_self (inv_baseProd_mem_Ioo hβ hp),
    eventually_atTop.mpr ⟨p, fun t ht ↦ ?_⟩⟩
  rw [greedyDigit_inv_baseProd hβ hp t, ite_eq_right (by omega)]

/-- `twoWayFinSet B` is closed under negation. -/
theorem neg_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ} {x : ℝ}
    (hx : x ∈ twoWayFinSet B) : -x ∈ twoWayFinSet B := by
  rw [mem_twoWayFinSet_iff] at hx ⊢
  simpa only [abs_neg] using hx

/-- `twoWayFinSet B` is closed under multiplication by `altProd B`. -/
theorem altProd_mul_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ} (hB : IsAlternateBase B)
    {x : ℝ} (hx : x ∈ twoWayFinSet B) : altProd B * x ∈ twoWayFinSet B := by
  rw [mem_twoWayFinSet_iff] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k + 1, ?_⟩
  have heq : |altProd B * x| / (altProd B) ^ (k + 1) = |x| / (altProd B) ^ k := by
    rw [abs_mul, abs_of_pos hB.altProd_pos, pow_succ, mul_comm ((altProd B) ^ k),
      mul_div_mul_left _ _ hB.altProd_ne_zero]
  rwa [heq]

/-- `twoWayFinSet B` is closed under division by `altProd B`. -/
theorem div_altProd_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ} (hB : IsAlternateBase B)
    {x : ℝ} (hx : x ∈ twoWayFinSet B) : x / altProd B ∈ twoWayFinSet B := by
  rw [mem_twoWayFinSet_iff] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  have heq : |x / altProd B| / (altProd B) ^ k = (|x| / (altProd B) ^ k) / (altProd B) ^ 1 := by
    rw [abs_div, abs_of_pos hB.altProd_pos, pow_one, div_div, div_div, mul_comm (altProd B)]
  exact heq ▸ div_altProd_pow_mem_altFinSet hB hk 1

private lemma exists_pow_gt_of_one_lt {a : ℝ} (ha : 1 < a) (M : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ M < a ^ n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt ha) (M + 1))
  exact ⟨n₀ + 1, Nat.succ_pos n₀, by linarith [hn₀ (n₀ + 1) (Nat.le_succ n₀)]⟩

/-- Under `HasFinitenessProperty B`, `twoWayFinSet B` is closed under addition. -/
theorem add_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ} (hB : IsAlternateBase B)
    (hF : HasFinitenessProperty B) {x y : ℝ} (hx : x ∈ twoWayFinSet B)
    (hy : y ∈ twoWayFinSet B) : x + y ∈ twoWayFinSet B := by
  let δ := altProd B
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := hB.altProd_pos
  rw [mem_twoWayFinSet_iff] at hx hy ⊢
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hx, hy
  obtain ⟨M, _, hM⟩ := exists_pow_gt_of_one_lt hδ1 2
  let K : ℕ := k₁ + k₂ + M
  have ha_eq : |x| / δ ^ K = (|x| / δ ^ k₁) / δ ^ (k₂ + M) := by
    rw [div_div, ← pow_add]; congr 2; omega
  have hb_eq : |y| / δ ^ K = (|y| / δ ^ k₂) / δ ^ (k₁ + M) := by
    rw [div_div, ← pow_add]; congr 2; omega
  have ha_fin : |x| / δ ^ K ∈ altFinSet B := ha_eq ▸ div_altProd_pow_mem_altFinSet hB hk₁ (k₂ + M)
  have hb_fin : |y| / δ ^ K ∈ altFinSet B := hb_eq ▸ div_altProd_pow_mem_altFinSet hB hk₂ (k₁ + M)
  have ha_half : |x| / δ ^ K < 1 / 2 := by
    rw [ha_eq, div_lt_iff₀ (pow_pos hδ_pos _)]
    have hpow : 2 < δ ^ (k₂ + M) := hM.trans_le (pow_le_pow_right₀ hδ1.le (Nat.le_add_left M k₂))
    linarith [hk₁.1.2]
  have hb_half : |y| / δ ^ K < 1 / 2 := by
    rw [hb_eq, div_lt_iff₀ (pow_pos hδ_pos _)]
    have hpow : 2 < δ ^ (k₁ + M) := hM.trans_le (pow_le_pow_right₀ hδ1.le (Nat.le_add_left M k₁))
    linarith [hk₂.1.2]
  rw [hasFinitenessProperty_iff] at hF
  have hsum_fin : |x| / δ ^ K + |y| / δ ^ K ∈ altFinSet B :=
    (hF _ ha_fin _ hb_fin).1 ⟨add_nonneg ha_fin.1.1 hb_fin.1.1, by linarith⟩
  have hdiff_fin : |(|x| / δ ^ K - |y| / δ ^ K)| ∈ altFinSet B := by
    rcases le_or_gt (|y| / δ ^ K) (|x| / δ ^ K) with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (hF _ ha_fin _ hb_fin).2 ⟨sub_nonneg.mpr hle, by linarith [hb_fin.1.1]⟩
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
      exact (hF _ hb_fin _ ha_fin).2 ⟨(sub_pos.mpr hgt).le, by linarith [ha_fin.1.1]⟩
  refine ⟨K, ?_⟩
  have hsign : |x + y| = |x| + |y| ∨ |x + y| = |(|x| - |y|)| := by
    rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
    · left; rw [abs_of_nonneg (add_nonneg hx0 hy0), abs_of_nonneg hx0, abs_of_nonneg hy0]
    · right; rw [abs_of_nonneg hx0, abs_of_neg hy0, sub_neg_eq_add]
    · right; rw [abs_of_neg hx0, abs_of_nonneg hy0, abs_sub_comm, sub_neg_eq_add, add_comm]
    · left; rw [abs_of_neg (add_neg hx0 hy0), abs_of_neg hx0, abs_of_neg hy0, neg_add]
  rcases hsign with h1 | h2
  · rwa [h1, add_div]
  · have hdiv_abs : |(|x| - |y|)| / δ ^ K = |(|x| / δ ^ K - |y| / δ ^ K)| := by
      rw [← sub_div, abs_div, abs_of_pos (pow_pos hδ_pos K)]
    rwa [h2, hdiv_abs]

/-- Under `HasFinitenessProperty B`, `twoWayFinSet B` is closed under subtraction. -/
theorem sub_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ} (hB : IsAlternateBase B)
    (hF : HasFinitenessProperty B) {x y : ℝ} (hx : x ∈ twoWayFinSet B)
    (hy : y ∈ twoWayFinSet B) : x - y ∈ twoWayFinSet B := by
  rw [sub_eq_add_neg]
  exact add_mem_twoWayFinSet hB hF hx (neg_mem_twoWayFinSet hy)

private lemma natCast_mul_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hF : HasFinitenessProperty B) (n : ℕ) {x : ℝ}
    (hx : x ∈ twoWayFinSet B) : (n : ℝ) * x ∈ twoWayFinSet B := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul]; exact zero_mem_twoWayFinSet B
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul]; exact add_mem_twoWayFinSet hB hF ih hx

private lemma intCast_mul_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hF : HasFinitenessProperty B) (n : ℤ) {x : ℝ}
    (hx : x ∈ twoWayFinSet B) : (n : ℝ) * x ∈ twoWayFinSet B := by
  rcases n with k | k
  · rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact natCast_mul_mem_twoWayFinSet hB hF k hx
  · rw [Int.cast_negSucc, neg_mul]
    exact neg_mem_twoWayFinSet (natCast_mul_mem_twoWayFinSet hB hF (k + 1) hx)

/-- Under `HasFinitenessProperty B`, the subalgebra `Algebra.adjoin ℤ {altProd B}` is contained in
`twoWayFinSet B`. -/
theorem adjoin_int_subset_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hF : HasFinitenessProperty B) :
    (Algebra.adjoin ℤ ({altProd B} : Set ℝ) : Set ℝ) ⊆ twoWayFinSet B := by
  let δ := altProd B
  have hpow : ∀ n : ℕ, δ ^ n ∈ twoWayFinSet B := fun n ↦ by
    induction n with
    | zero => rw [pow_zero]; exact one_mem_twoWayFinSet hB
    | succ n ih => rw [pow_succ']; exact altProd_mul_mem_twoWayFinSet hB ih
  intro z hz
  rw [SetLike.mem_coe, Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨P, rfl⟩ := hz
  refine P.induction_on' (fun Q R hQ hR ↦ ?_) (fun n a ↦ ?_)
  · rw [map_add]; exact add_mem_twoWayFinSet hB hF hQ hR
  · change aeval δ (monomial n a) ∈ twoWayFinSet B
    rw [aeval_monomial, eq_intCast]
    exact intCast_mul_mem_twoWayFinSet hB hF a (hpow n)

/-- Under `HasFinitenessProperty B`, the greedy expansion of `1` in every cyclic shift
`altShift B i` is finite. -/
theorem isFiniteSeq_greedyDigit_one_of_hasFinitenessProperty {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hF : HasFinitenessProperty B) (i : ℕ) :
    IsFiniteSeq (greedyDigit (altSeq (altShift B i)) 1) := by
  have hzero : ∀ {B' : Fin p → ℝ}, IsAlternateBase B' → HasFinitenessProperty B' →
      IsFiniteSeq (greedyDigit (altSeq B') 1) := by
    intro B' hB' hF'
    let β := altSeq B'
    have hβ : IsCantorBase β := hB'.isCantorBase_altSeq
    have hinv_fin : 1 / baseProd β 1 ∈ altFinSet B' := by
      rw [mem_altFinSet_iff, isFiniteSeq_iff]
      refine ⟨Set.Ioo_subset_Ico_self (inv_baseProd_mem_Ioo hβ le_rfl),
        eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
      rw [greedyDigit_inv_baseProd hβ le_rfl k, ite_eq_right (by omega)]
    let r₁ : ℝ := greedyRem β 1 1
    have hr₁_Ico : r₁ ∈ Set.Ico (0 : ℝ) 1 := greedyRem_one_mem_Ico hβ le_rfl
    let y : ℝ := r₁ / baseProd β 1
    have hy_eq : y = 1 - (greedyDigit β 1 0 : ℝ) * (1 / baseProd β 1) := by
      have hr₁_def : r₁ = β 0 * 1 - (greedyDigit β 1 0 : ℝ) := greedyRem_succ β 1 0
      have hb0_eq : β 0 = baseProd β 1 := by rw [baseProd_succ, baseProd_zero, one_mul]
      change r₁ / baseProd β 1 = _
      rw [hr₁_def, mul_one, hb0_eq, sub_div, div_self (hβ.baseProd_ne_zero 1), mul_one_div]
    have hy_two : y ∈ twoWayFinSet B' := hy_eq ▸
      sub_mem_twoWayFinSet hB' hF' (one_mem_twoWayFinSet hB')
        (natCast_mul_mem_twoWayFinSet hB' hF' (greedyDigit β 1 0)
          (altFinSet_subset_twoWayFinSet B' hinv_fin))
    have hy_fin : y ∈ altFinSet B' :=
      mem_altFinSet_of_mem_twoWayFinSet hB' hy_two (div_baseProd_mem_Ico hβ hr₁_Ico 1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hy_fin.2
    rw [isFiniteSeq_iff]
    refine eventually_atTop.mpr ⟨N + 1, fun t ht ↦ ?_⟩
    rw [show t = 1 + (t - 1) by omega, greedyDigit_add]
    have hdiv := greedyDigit_div_baseProd hβ hr₁_Ico 1 (1 + (t - 1))
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at hdiv
    exact hdiv.symm.trans (hN (1 + (t - 1)) (by omega))
  exact hzero (hB.altShift i) (hF.altShift hB i)

private lemma div_altProd_pow_mem_twoWayFinSet {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {x : ℝ} (hx : x ∈ twoWayFinSet B) (n : ℕ) :
    x / (altProd B) ^ n ∈ twoWayFinSet B := by
  induction n with
  | zero => rw [pow_zero, div_one]; exact hx
  | succ n ih => rw [pow_succ, ← div_div]; exact div_altProd_mem_twoWayFinSet hB ih

/-- If `u ∈ [0, 1)` has zero greedy digits in `altSeq B` from index `N * p` onward, then
`u * (altProd B) ^ N` equals the weighted sum of the preperiod polynomials evaluated at
`altProd B`. -/
theorem mul_altProd_pow_eq_sum_altPreperiodPoly {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) {N : ℕ}
    (hz : ∀ t ≥ N * p, greedyDigit (altSeq B) u t = 0) :
    u * (altProd B) ^ N =
      ∑ i : Fin p,
        aeval (altProd B) (altPreperiodPoly (greedyDigit (altSeq B) u) N i) * altWeightVec B i := by
  let δ := altProd B
  have hδ_sub : δ - 1 ≠ 0 := (sub_pos.mpr hB.one_lt_altProd).ne'
  have hrep := isCantorRep_greedyDigit hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
    ⟨hu.1, hu.2.le⟩
  have hval := eventuallyPeriodic_altSeq_value hB hrep (r := N) (s := 1) Nat.one_pos
    (fun t ht ↦ (hz (t + 1 * p) (by omega)).trans (hz t ht).symm)
  change u * δ ^ N * (δ ^ 1 - 1) =
    ∑ i : Fin p,
      ((δ ^ 1 - 1) * aeval δ (altPreperiodPoly (greedyDigit (altSeq B) u) N i) +
        aeval δ (altPeriodPoly (greedyDigit (altSeq B) u) N 1 i)) * altWeightVec B i at hval
  have hper0 : ∀ i : Fin p, aeval δ (altPeriodPoly (greedyDigit (altSeq B) u) N 1 i) = 0 := by
    intro i
    rw [eval_altPeriodPoly, Finset.sum_range_one, add_zero,
      hz (N * p + i.val) (Nat.le_add_right _ _), Nat.cast_zero, zero_mul]
  apply mul_left_cancel₀ hδ_sub
  calc (δ - 1) * (u * δ ^ N)
      = u * δ ^ N * (δ ^ 1 - 1) := by ring
    _ = ∑ i : Fin p,
          ((δ ^ 1 - 1) * aeval δ (altPreperiodPoly (greedyDigit (altSeq B) u) N i) +
            aeval δ (altPeriodPoly (greedyDigit (altSeq B) u) N 1 i)) * altWeightVec B i := hval
    _ = (δ - 1) * ∑ i : Fin p,
          aeval δ (altPreperiodPoly (greedyDigit (altSeq B) u) N i) * altWeightVec B i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hper0 i, pow_one, add_zero, mul_assoc]

/-- Under `HasFinitenessProperty B`, every base component `B j` belongs to the simple extension
`ℚ⟮altProd B⟯`. -/
theorem mem_adjoin_altProd_of_hasFinitenessProperty {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hF : HasFinitenessProperty B) (j : Fin p) :
    B j ∈ ℚ⟮altProd B⟯ := by
  let δ := altProd B
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  have hδ1 : 1 < δ := hB.one_lt_altProd
  have hδ_pos : 0 < δ := hB.altProd_pos
  have hδ_sub : 0 < δ - 1 := sub_pos.mpr hδ1
  let S_fl : ℝ := ∑ i : Fin p, (⌊B i⌋₊ : ℝ)
  obtain ⟨m₀, _, hm₀⟩ := exists_pow_gt_of_one_lt hδ1 (S_fl / (δ - 1))
  let m : ℕ := m₀ + 1
  have hm_dom : S_fl < δ ^ (m - 1) * (δ - 1) := (div_lt_iff₀ hδ_sub).mp hm₀
  have hex_cyl : ∀ k : Fin p, ∃ c N : ℕ, 1 ≤ N ∧
      let x := (c : ℝ) / δ ^ N
      x ∈ altFinSet B ∧ ∀ t < m * p, greedyDigit (altSeq B) x t = if t = k.val then 1 else 0 := by
    intro k
    obtain ⟨b, hab, hb1, hpref⟩ :=
      exists_Ioo_subset_Ico_with_prefix hβ k.val (m * p - 1 - k.val)
    let a : ℝ := 1 / baseProd (altSeq B) (k.val + 1)
    have ha_pos : 0 < a := div_pos zero_lt_one (hβ.baseProd_pos (k.val + 1))
    obtain ⟨N, hN1, hN_gt⟩ := exists_pow_gt_of_one_lt hδ1 (1 / (b - a))
    have hgap : 1 < (b - a) * δ ^ N := by
      have hmul := mul_lt_mul_of_pos_left hN_gt (sub_pos.mpr hab)
      rwa [mul_one_div_cancel (sub_pos.mpr hab).ne'] at hmul
    let c : ℕ := ⌊a * δ ^ N⌋₊ + 1
    let x : ℝ := (c : ℝ) / δ ^ N
    have hc_gt : a * δ ^ N < (c : ℝ) := by dsimp [c]; push_cast; exact Nat.lt_floor_add_one _
    have hc_lt : (c : ℝ) < b * δ ^ N := by
      have hfl := Nat.floor_le (mul_nonneg ha_pos.le (pow_pos hδ_pos N).le)
      dsimp [c]; push_cast; linarith
    have hx_ab : x ∈ Set.Ico a b :=
      ⟨((lt_div_iff₀ (pow_pos hδ_pos N)).mpr hc_gt).le,
        (div_lt_iff₀ (pow_pos hδ_pos N)).mpr hc_lt⟩
    have hx_Ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨ha_pos.le.trans hx_ab.1, hx_ab.2.trans hb1⟩
    have hc_two : (c : ℝ) ∈ twoWayFinSet B :=
      adjoin_int_subset_twoWayFinSet hB hF (Subalgebra.natCast_mem _ c)
    have hx_fin : x ∈ altFinSet B :=
      mem_altFinSet_of_mem_twoWayFinSet hB (div_altProd_pow_mem_twoWayFinSet hB hc_two N) hx_Ico
    refine ⟨c, N, hN1, hx_fin, fun t ht ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hpref x hx_ab
    have hk_lt_mp : k.val < m * p := k.isLt.trans_le (Nat.le_mul_of_pos_left p (Nat.succ_pos m₀))
    rcases lt_trichotomy t k.val with hlt | rfl | hgt
    · rw [ite_eq_right hlt.ne, h1 t hlt]
    · rw [ite_eq_left rfl, h2]
    · rw [ite_eq_right hgt.ne', h3 t hgt (by omega)]
  choose c N _ hx_fin hpref using hex_cyl
  let d : Fin p → ℕ → ℕ := fun k ↦ greedyDigit (altSeq B) ((c k : ℝ) / δ ^ N k)
  choose R hR using fun k ↦ eventually_atTop.mp (hx_fin k).2
  let r : ℕ := m + 1 + ∑ k : Fin p, (N k + R k)
  have hm_lt_r : m < r := by dsimp [r]; omega
  have hle_sum : ∀ k : Fin p, N k + R k ≤ ∑ i : Fin p, (N i + R i) := fun k ↦
    Finset.single_le_sum (f := fun i ↦ N i + R i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  have hNr : ∀ k : Fin p, N k ≤ r := fun k ↦ by have := hle_sum k; dsimp [r]; omega
  have hdr_zero : ∀ k : Fin p, ∀ t ≥ r * p, d k t = 0 := fun k t ht ↦
    hR k t (calc R k ≤ N k + R k := Nat.le_add_left _ _
      _ ≤ ∑ i : Fin p, (N i + R i) := hle_sum k
      _ ≤ r := by dsimp [r]; omega
      _ ≤ r * p := Nat.le_mul_of_pos_right r (NeZero.pos p)
      _ ≤ t := ht)
  let lastIdx : Fin p := ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩
  let M : Matrix (Fin p) (Fin p) ℤ[X] := Matrix.of fun k i ↦
    altPreperiodPoly (d k) r i - if i = lastIdx then C (c k : ℤ) * X ^ (r - N k) else 0
  have hMv : (M.map (aeval δ)) *ᵥ altWeightVec B = 0 := by
    ext k
    simp only [mulVec, dotProduct, Matrix.map_apply, M, of_apply, Pi.zero_apply]
    have hpre_eq : ∑ i : Fin p, aeval δ (altPreperiodPoly (d k) r i) * altWeightVec B i =
        (c k : ℝ) * δ ^ (r - N k) := by
      have h1 := mul_altProd_pow_eq_sum_altPreperiodPoly hB (hx_fin k).1 (hdr_zero k)
      have hpow_eq : δ ^ r = δ ^ N k * δ ^ (r - N k) := by
        rw [← pow_add, Nat.add_sub_of_le (hNr k)]
      change ((c k : ℝ) / δ ^ N k) * δ ^ r = _ at h1
      rw [← h1, hpow_eq, ← mul_assoc, div_mul_cancel₀ _ (pow_pos hδ_pos (N k)).ne']
    have hw_last : altWeightVec B lastIdx = 1 := altWeightVec_last B
    simp only [map_sub, apply_ite (aeval δ), map_mul, map_pow, map_natCast, aeval_X, map_zero,
      sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, hw_last, mul_one]
    linarith
  have hrank : (M.map (aeval δ)).rank = p - 1 := by
    let MR : Matrix (Fin p) (Fin p) ℝ := M.map (aeval δ)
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
      have hι_ne_last : ∀ l : Fin (p - 1), ι l ≠ lastIdx := fun l h ↦
        absurd (congrArg Fin.val h) (by dsimp [ι, lastIdx]; omega)
      have hA_entry : ∀ l : Fin (p - 1), A k l = aeval δ (altPreperiodPoly (d (ι k)) r (ι l)) :=
        fun l ↦ by simp [A, MR, M, hι_ne_last l]
      have hsplit_range : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
        ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj_range : Disjoint (Finset.range m) (Finset.Ico m r) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hdiag_ge : δ ^ (r - 1) ≤ A k k := by
        rw [hA_entry k, eval_altPreperiodPoly]
        have h0_mem : (0 : ℕ) ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have h0_val : (d (ι k) (0 * p + (ι k).val) : ℝ) * δ ^ (r - 1 - 0) = δ ^ (r - 1) := by
          have hp0 := hpref (ι k) (ι k).val
            ((ι k).isLt.trans_le (Nat.le_mul_of_pos_left p (Nat.succ_pos m₀)))
          rw [ite_eq_left rfl] at hp0
          simp [d, hp0]
        calc δ ^ (r - 1)
            = (d (ι k) (0 * p + (ι k).val) : ℝ) * δ ^ (r - 1 - 0) := h0_val.symm
          _ ≤ ∑ u ∈ Finset.range r, (d (ι k) (u * p + (ι k).val) : ℝ) * δ ^ (r - 1 - u) :=
              Finset.single_le_sum
                (f := fun u ↦ (d (ι k) (u * p + (ι k).val) : ℝ) * δ ^ (r - 1 - u))
                (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ_pos.le _)) h0_mem
      rw [Real.norm_of_nonneg ((pow_pos hδ_pos _).trans_le hdiag_ge).le]
      have hinj : Function.Injective ι := fun _ _ h ↦
        Fin.ext (by simpa [ι] using congrArg Fin.val h)
      have hoff_entry : ∀ l ∈ Finset.univ.erase k,
          0 ≤ A k l ∧ A k l ≤ (⌊B (ι l)⌋₊ : ℝ) * (δ ^ (r - m) / (δ - 1)) := by
        intro l hl
        have hne : ι l ≠ ι k := hinj.ne (Finset.ne_of_mem_erase hl)
        rw [hA_entry l, eval_altPreperiodPoly]
        refine ⟨Finset.sum_nonneg fun _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hδ_pos.le _), ?_⟩
        rw [hsplit_range, Finset.sum_union hdisj_range]
        have hhead_zero : ∑ u ∈ Finset.range m,
            (d (ι k) (u * p + (ι l).val) : ℝ) * δ ^ (r - 1 - u) = 0 := by
          refine Finset.sum_eq_zero fun u hu ↦ ?_
          have hu_lt : u < m := Finset.mem_range.mp hu
          have ht_lt : u * p + (ι l).val < m * p :=
            (Nat.add_lt_add_left (ι l).isLt _).trans_le
              (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hu_lt)
          have hp_u := hpref (ι k) (u * p + (ι l).val) ht_lt
          have hne_val : u * p + (ι l).val ≠ (ι k).val := by
            intro heq
            rcases Nat.eq_zero_or_pos u with rfl | hu_pos
            · exact hne (Fin.ext (by simpa using heq))
            · have := Nat.le_mul_of_pos_left p hu_pos
              have := (ι k).isLt
              omega
          rw [ite_eq_right hne_val] at hp_u
          simp [d, hp_u]
        rw [hhead_zero, zero_add]
        have hdigit_le : ∀ u : ℕ, (d (ι k) (u * p + (ι l).val) : ℝ) ≤ (⌊B (ι l)⌋₊ : ℝ) := by
          intro u
          have hlt := greedyDigit_lt_base hβ (hx_fin (ι k)).1 (u * p + (ι l).val)
          rw [altSeq_apply] at hlt
          have hmod : (u * p + (ι l).val) % p = (ι l).val := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (ι l).isLt]
          have hfin_eq : (⟨(u * p + (ι l).val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) = ι l :=
            Fin.ext hmod
          rw [hfin_eq] at hlt
          exact_mod_cast Nat.le_floor hlt.le
        calc ∑ u ∈ Finset.Ico m r, (d (ι k) (u * p + (ι l).val) : ℝ) * δ ^ (r - 1 - u)
            ≤ ∑ u ∈ Finset.Ico m r, (⌊B (ι l)⌋₊ : ℝ) * δ ^ (r - 1 - u) :=
              Finset.sum_le_sum fun u _ ↦
                mul_le_mul_of_nonneg_right (hdigit_le u) (pow_nonneg hδ_pos.le _)
          _ = (⌊B (ι l)⌋₊ : ℝ) * ∑ t ∈ Finset.range (r - m), δ ^ t := by
              rw [← Finset.mul_sum]
              congr 1
              exact Finset.sum_bij (fun u _ ↦ r - 1 - u)
                (fun u hu ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hu; omega))
                (fun u₁ hu₁ u₂ hu₂ h ↦ by rw [Finset.mem_Ico] at hu₁ hu₂; omega)
                (fun t ht ↦ ⟨r - 1 - t, Finset.mem_Ico.mpr (by rw [Finset.mem_range] at ht; omega),
                  by rw [Finset.mem_range] at ht; omega⟩)
                (fun _ _ ↦ rfl)
          _ ≤ (⌊B (ι l)⌋₊ : ℝ) * (δ ^ (r - m) / (δ - 1)) := by
              rw [geom_sum_eq hδ1.ne']
              exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_right (by linarith) hδ_sub.le) (Nat.cast_nonneg _)
      have hsum_off : ∑ l ∈ Finset.univ.erase k, ‖A k l‖ ≤ S_fl * (δ ^ (r - m) / (δ - 1)) := by
        calc ∑ l ∈ Finset.univ.erase k, ‖A k l‖
            = ∑ l ∈ Finset.univ.erase k, A k l :=
              Finset.sum_congr rfl fun l hl ↦ Real.norm_of_nonneg (hoff_entry l hl).1
          _ ≤ ∑ l ∈ Finset.univ.erase k, (⌊B (ι l)⌋₊ : ℝ) * (δ ^ (r - m) / (δ - 1)) :=
              Finset.sum_le_sum fun l hl ↦ (hoff_entry l hl).2
          _ = (∑ l ∈ Finset.univ.erase k, (⌊B (ι l)⌋₊ : ℝ)) * (δ ^ (r - m) / (δ - 1)) := by
              rw [← Finset.sum_mul]
          _ ≤ S_fl * (δ ^ (r - m) / (δ - 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (pow_nonneg hδ_pos.le _) hδ_sub.le)
              calc ∑ l ∈ Finset.univ.erase k, (⌊B (ι l)⌋₊ : ℝ)
                  ≤ ∑ l : Fin (p - 1), (⌊B (ι l)⌋₊ : ℝ) :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
                _ = ∑ i ∈ Finset.univ.image ι, (⌊B i⌋₊ : ℝ) :=
                    (Finset.sum_image (f := fun i ↦ (⌊B i⌋₊ : ℝ)) fun _ _ _ _ h ↦ hinj h).symm
                _ ≤ S_fl := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      have hexp : δ ^ (r - 1) = δ ^ (m - 1) * δ ^ (r - m) := by
        rw [← pow_add]; congr 1; dsimp [m]; omega
      have hstrict : S_fl * (δ ^ (r - m) / (δ - 1)) < δ ^ (r - 1) := by
        rw [hexp]
        calc S_fl * (δ ^ (r - m) / (δ - 1))
            < (δ ^ (m - 1) * (δ - 1)) * (δ ^ (r - m) / (δ - 1)) :=
              mul_lt_mul_of_pos_right hm_dom (div_pos (pow_pos hδ_pos _) hδ_sub)
          _ = δ ^ (m - 1) * δ ^ (r - m) := by field_simp [hδ_sub.ne']
      exact hsum_off.trans_lt (hstrict.trans_le hdiag_ge)
    have hA_rank : A.rank = p - 1 := by rw [Matrix.rank_of_det_ne_zero hA_det, Fintype.card_fin]
    exact le_antisymm hrank_le (hA_rank ▸ Matrix.rank_submatrix_le MR ι ι)
  exact mem_adjoin_altProd_of_poly_matrix_rank hB M hMv hrank j

/-! ### 2. Remark 13 (`\label{re:hodneNul}`): Window Nonvanishing and Zero-Padding Admissibility -/

private lemma exists_quasiGreedyOne_window_of_hasFinitenessProperty {p : ℕ} [NeZero p]
    {B : Fin p → ℝ} (hB : IsAlternateBase B) (hF : HasFinitenessProperty B) :
    ∃ r : ℕ, 0 < r ∧
      ∀ a i : ℕ, ∃ t < r * p, quasiGreedyOne (shiftBase (altSeq B) i) (a + t) ≠ 0 := by
  classical
  have hex_last : ∀ j : Fin p, ∃ m : ℕ,
      greedyDigit (altSeq (altShift B j.val)) 1 m ≠ 0 ∧
        ∀ k > m, greedyDigit (altSeq (altShift B j.val)) 1 k = 0 := by
    intro j
    let d := greedyDigit (altSeq (altShift B j.val)) 1
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (isFiniteSeq_greedyDigit_one_of_hasFinitenessProperty hB hF j.val)
    let S := (Finset.range (N + 1)).filter fun k ↦ d k ≠ 0
    have hd0 : d 0 ≠ 0 := Nat.one_le_iff_ne_zero.mp
      (one_le_greedyDigit_one_zero (hB.altShift j.val).isCantorBase_altSeq)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hd0⟩⟩
    refine ⟨S.max' hS_ne, (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2, fun k hk ↦ ?_⟩
    by_cases hkN : k < N + 1
    · by_contra hne
      have hle := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkN, hne⟩)
      omega
    · exact hN k (by omega)
  choose m hm_ne hm_zero using hex_last
  let r : ℕ := 1 + ∑ j : Fin p, m j
  have hr_pos : 0 < r := by dsimp [r]; omega
  have hm_lt : ∀ j : Fin p, m j < r * p := fun j ↦
    calc m j ≤ ∑ l : Fin p, m l :=
          Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      _ < r := by dsimp [r]; omega
      _ ≤ r * p := Nat.le_mul_of_pos_right r (NeZero.pos p)
  refine ⟨r, hr_pos, fun a ↦ ?_⟩
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro i
    let j : Fin p := ⟨i % p, Nat.mod_lt i (NeZero.pos p)⟩
    have hshift_eq : shiftBase (altSeq B) i = altSeq (altShift B j.val) := by
      ext k; simp [shiftBase_apply, altSeq_apply, altShift_apply, j, Nat.add_mod]
    let β' := altSeq (altShift B j.val)
    have hβ' : IsCantorBase β' := (hB.altShift j.val).isCantorBase_altSeq
    have hdiv' : HasDivergentProd β' := (hB.altShift j.val).hasDivergentProd_altSeq
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · refine ⟨0, Nat.mul_pos hr_pos (NeZero.pos p), ?_⟩
      rw [hshift_eq, zero_add]
      exact Nat.one_le_iff_ne_zero.mp (one_le_quasiGreedyOne_zero hβ')
    · by_cases ha_le : a ≤ m j + 1
      · refine ⟨m j + 1 - a, lt_of_le_of_lt (by omega) (hm_lt j), ?_⟩
        rw [hshift_eq, show a + (m j + 1 - a) = m j + 1 by omega,
          quasiGreedyOne_of_greedyDigit_one_eq_zero_after hβ' hdiv' (hm_ne j) (hm_zero j) (m j + 1),
          ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_self]
        exact Nat.one_le_iff_ne_zero.mp (one_le_quasiGreedyOne_zero (hβ'.shiftBase (m j + 1)))
      · obtain ⟨t, ht_lt, ht_ne⟩ := ih (a - (m j + 1)) (by omega) (i + (m j + 1))
        refine ⟨t, ht_lt, ?_⟩
        rw [hshift_eq,
          quasiGreedyOne_of_greedyDigit_one_eq_zero_after hβ' hdiv' (hm_ne j) (hm_zero j) (a + t),
          ite_eq_right (by omega), ite_eq_right (by omega),
          show β' = shiftBase (altSeq B) i from hshift_eq.symm, shiftBase_shiftBase,
          show a + t - (m j + 1) = a - (m j + 1) + t by omega]
        exact ht_ne

private lemma toLex_shiftSeq_lt_of_prefix_agree {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) {r : ℕ}
    (hwin : ∀ a i : ℕ, ∃ t < r * p, quasiGreedyOne (shiftBase (altSeq B) i) (a + t) ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) {M : ℕ}
    (hx_zero : ∀ s ≥ M, greedyDigit (altSeq B) x s = 0)
    {c : ℕ → ℕ} (hc : ∀ s < M + r * p, c s = greedyDigit (altSeq B) x s)
    {i : ℕ} (hi : i < M) :
    toLex (shiftSeq c i) < toLex (quasiGreedyOne (shiftBase (altSeq B) i)) := by
  have hadm := (exists_mem_Ico_greedyDigit_eq_iff hB.isCantorBase_altSeq
    hB.hasDivergentProd_altSeq (greedyDigit (altSeq B) x)).mp ⟨x, hx, rfl⟩ i
  obtain ⟨m, hpre, hm⟩ := hadm
  change ∀ j < m, greedyDigit (altSeq B) x (i + j) =
    quasiGreedyOne (shiftBase (altSeq B) i) j at hpre
  change greedyDigit (altSeq B) x (i + m) < quasiGreedyOne (shiftBase (altSeq B) i) m at hm
  have him_lt : i + m < M + r * p := by
    by_contra hge
    obtain ⟨t, ht_lt, ht_ne⟩ := hwin (M - i) i
    have hq_eq := hpre (M - i + t) (by omega)
    rw [show i + (M - i + t) = M + t by omega, hx_zero (M + t) (by omega)] at hq_eq
    exact ht_ne hq_eq.symm
  refine ⟨m, fun j hj ↦ ?_, ?_⟩
  · change c (i + j) = quasiGreedyOne (shiftBase (altSeq B) i) j
    rw [hc (i + j) (by omega)]
    exact hpre j hj
  · change c (i + m) < quasiGreedyOne (shiftBase (altSeq B) i) m
    rw [hc (i + m) him_lt]
    exact hm

/-- Under `HasFinitenessProperty B`, there exists `r > 0` such that concatenating any finite
`B`-admissible prefix of length `k * p` with `r * p` zeros and any `B`-admissible sequence yields
a `B`-admissible sequence. -/
theorem exists_zero_pad_admissible_of_hasFinitenessProperty {p : ℕ} [NeZero p] {B : Fin p → ℝ}
    (hB : IsAlternateBase B) (hF : HasFinitenessProperty B) :
    ∃ r : ℕ, 0 < r ∧ ∀ (k : ℕ) {x y : ℝ},
      x ∈ Set.Ico (0 : ℝ) 1 → (∀ t ≥ k * p, greedyDigit (altSeq B) x t = 0) →
      y ∈ Set.Ico (0 : ℝ) 1 →
      ∃ z ∈ Set.Ico (0 : ℝ) 1, greedyDigit (altSeq B) z =
        fun t ↦ if t < k * p then greedyDigit (altSeq B) x t
          else if t < (k + r) * p then 0
          else greedyDigit (altSeq B) y (t - (k + r) * p) := by
  have hβ : IsCantorBase (altSeq B) := hB.isCantorBase_altSeq
  have hdiv : HasDivergentProd (altSeq B) := hB.hasDivergentProd_altSeq
  obtain ⟨r, hr_pos, hwin⟩ := exists_quasiGreedyOne_window_of_hasFinitenessProperty hB hF
  refine ⟨r, hr_pos, fun k {x y} hx hx_zero hy ↦ ?_⟩
  let c : ℕ → ℕ := fun t ↦ if t < k * p then greedyDigit (altSeq B) x t
    else if t < (k + r) * p then 0 else greedyDigit (altSeq B) y (t - (k + r) * p)
  refine (exists_mem_Ico_greedyDigit_eq_iff hβ hdiv c).mpr fun i ↦ ?_
  by_cases hi1 : i < k * p
  · refine toLex_shiftSeq_lt_of_prefix_agree hB hwin hx hx_zero (fun s hs ↦ ?_) hi1
    dsimp [c]; split_ifs with hs1 hs2
    · rfl
    · exact (hx_zero s (by omega)).symm
    · exfalso; rw [add_mul] at hs2; omega
  · by_cases hi2 : i < (k + r) * p
    · refine ⟨0, fun j hj ↦ absurd hj (Nat.not_lt_zero j), ?_⟩
      change c (i + 0) < quasiGreedyOne (shiftBase (altSeq B) i) 0
      dsimp [c]; rw [ite_eq_right hi1, ite_eq_left hi2]
      exact one_le_quasiGreedyOne_zero (hβ.shiftBase i)
    · let j : ℕ := i - (k + r) * p
      have hshift_c : shiftSeq c i = shiftSeq (greedyDigit (altSeq B) y) j := by
        ext s; rw [shiftSeq_apply, shiftSeq_apply]; dsimp [c]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
      have hshift_b : shiftBase (altSeq B) i = shiftBase (altSeq B) j := by
        rw [show i = (k + r) * p + j by omega, ← shiftBase_shiftBase, shiftBase_altSeq_mul]
      rw [hshift_c, hshift_b]
      exact (exists_mem_Ico_greedyDigit_eq_iff hβ hdiv (greedyDigit (altSeq B) y)).mp
        ⟨y, hy, rfl⟩ j

/-- Under `HasFinitenessProperty B`, there exists `r > 0` such that if `u ∈ [0, 1)` has `r * p`
leading zero greedy digits and vanishes from `N * p` onward (`r < N`), then the `(N * p)`-periodic
repetition of its first `N * p` greedy digits is `B`-admissible. -/
theorem exists_periodic_zero_prefix_admissible_of_hasFinitenessProperty {p : ℕ} [NeZero p]
    {B : Fin p → ℝ} (hB : IsAlternateBase B) (hF : HasFinitenessProperty B) :
    ∃ r : ℕ, 0 < r ∧ ∀ {u : ℝ} {N : ℕ},
      u ∈ Set.Ico (0 : ℝ) 1 → r < N →
      (∀ t < r * p, greedyDigit (altSeq B) u t = 0) →
      (∀ t ≥ N * p, greedyDigit (altSeq B) u t = 0) →
      ∃ x' ∈ Set.Ico (0 : ℝ) 1,
        greedyDigit (altSeq B) x' = fun t ↦ greedyDigit (altSeq B) u (t % (N * p)) := by
  obtain ⟨r, hr_pos, hwin⟩ := exists_quasiGreedyOne_window_of_hasFinitenessProperty hB hF
  refine ⟨r, hr_pos, fun {u N} hu hrN hu_pre hu_post ↦ ?_⟩
  have hNp_pos : 0 < N * p := Nat.mul_pos (hr_pos.trans hrN) (NeZero.pos p)
  let c : ℕ → ℕ := fun t ↦ greedyDigit (altSeq B) u (t % (N * p))
  refine (exists_mem_Ico_greedyDigit_eq_iff hB.isCantorBase_altSeq hB.hasDivergentProd_altSeq
    c).mpr fun i ↦ ?_
  let i₀ : ℕ := i % (N * p)
  have hshift_c : shiftSeq c i = shiftSeq c i₀ := by
    ext s; simp only [shiftSeq_apply, c, i₀, Nat.mod_add_mod]
  have hshift_b : shiftBase (altSeq B) i = shiftBase (altSeq B) i₀ := by
    have hdiv_mod : i = ((i / (N * p)) * N) * p + i₀ := by
      have h := Nat.div_add_mod i (N * p); dsimp [i₀]; linarith
    rw [hdiv_mod, ← shiftBase_shiftBase, shiftBase_altSeq_mul]
  rw [hshift_c, hshift_b]
  refine toLex_shiftSeq_lt_of_prefix_agree hB hwin hu hu_post (fun s hs ↦ ?_)
    (Nat.mod_lt i hNp_pos)
  dsimp [c]
  by_cases hsN : s < N * p
  · rw [Nat.mod_eq_of_lt hsN]
  · have hmod : s % (N * p) = s - N * p := by
      have hrp_le : r * p ≤ N * p := Nat.mul_le_mul_right p hrN.le
      conv_lhs => rw [show s = (s - N * p) + N * p by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, hu_pre (s - N * p) (by omega), hu_post s (by omega)]


end Papers.arxiv_2402_01367
