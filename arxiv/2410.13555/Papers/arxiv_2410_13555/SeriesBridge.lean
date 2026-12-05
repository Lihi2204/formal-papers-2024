module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Abdo Saeed Bulkhali, Gedela Kavya
   Keerthana, Ranganatha Dasappa, "On a product of three theta functions and the number of
   representations of integers as mixed ternary sums involving squares, triangular, pentagonal
   and octagonal numbers", arXiv:2410.13555v1, https://arxiv.org/abs/2410.13555, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129676. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Papers.arxiv_2410_13555.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.RingTheory.PowerSeries.Radius

/-!
# Formal Power Series and Open-Disc Taylor Uniqueness Bridge

Formal power series definitions `thetaXPS` and `thetaYPS` over arbitrary semirings, coefficient
lemmas, integer-to-complex ring casts, `OnOpenDisc 1` membership, complex evaluation identities
matching `phiC`, `psiC`, `fNegC`, `thetaXC`, and `thetaYC` on the open unit disc, and the Taylor
uniqueness bridge `eq_of_onOpenDisc_map_evalAt_eq`.

## Main declarations

* `Papers.arxiv_2410_13555.thetaXPS`, `thetaYPS`: formal $q$-series for $X(q)$ and $Y(q)$.
* `Papers.arxiv_2410_13555.map_ramanujanPhi_int`, `map_ramanujanPsi_int`,
  `map_pentagonalSeries_int`, `map_thetaXPS_int`, `map_thetaYPS_int`: `ℤ⟦X⟧ →+* ℂ⟦X⟧` maps.
* `Papers.arxiv_2410_13555.onOpenDisc_expand`, `evalAt_expand`: `PowerSeries.expand`
  compatibility on the open unit disc.
* `Papers.arxiv_2410_13555.evalAt_ramanujanPhi`, `evalAt_ramanujanPsi`,
  `evalAt_pentagonalSeries`, `evalAt_thetaXPS`, `evalAt_thetaYPS`: complex evaluation on
  `‖q‖ < 1`.
* `Papers.arxiv_2410_13555.eq_of_onOpenDisc_map_evalAt_eq`: analytic identity on `0 < ‖q‖ < 1`
  implies equality in `ℤ⟦X⟧`.

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): formal
  $q$-series correspondence used in Sections 2–5 (`X(q)`, `Y(q)`, `\varphi(q)`, `\psi(q)`,
  `f(-q)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

open PowerSeries Filter
open scoped Topology

private lemma nat_tri_mul_two_sb (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma nat_triPred_mul_two_sb (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, Nat.mul_comm (m + 1) m]; exact nat_tri_mul_two_sb m

private lemma neg_one_zpow_natAbs_sb (n : ℤ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ n.natAbs := by
  cases n with
  | ofNat k => simp
  | negSucc k => rw [zpow_negSucc, ← inv_pow, inv_neg, inv_one, Int.natAbs_negSucc]

private lemma mem_Icc_of_pentagonal_eq {k : ℤ} {n : ℕ} (hk : pentagonal k = n) :
    k ∈ Finset.Icc (-(n : ℤ)) n := by
  rw [Finset.mem_Icc]
  have h2 := two_mul_natCast_pentagonal k
  have hk2 : (pentagonal k : ℤ) = (n : ℤ) := congrArg Nat.cast hk
  rw [hk2] at h2
  have hlo : -(n : ℤ) ≤ k := by
    by_contra hlt
    have hk_le : k ≤ -((n : ℤ) + 1) := by omega
    nlinarith
  have hhi : k ≤ (n : ℤ) := by
    by_contra hlt
    have hk_ge : (n : ℤ) + 1 ≤ k := by omega
    nlinarith
  exact ⟨hlo, hhi⟩

private lemma int_octagonal_nonneg (k : ℤ) : 0 ≤ k * (3 * k + 2) := by
  rcases le_or_gt 0 k with hk | hk <;> nlinarith

private lemma octagonal_injective : Function.Injective fun k : ℤ ↦ (k * (3 * k + 2)).toNat := by
  intro k₁ k₂ h
  dsimp only at h
  have h1 : 0 ≤ k₁ * (3 * k₁ + 2) := int_octagonal_nonneg k₁
  have h2 : 0 ≤ k₂ * (3 * k₂ + 2) := int_octagonal_nonneg k₂
  have heq : k₁ * (3 * k₁ + 2) = k₂ * (3 * k₂ + 2) := by omega
  have hfac : (k₁ - k₂) * (3 * (k₁ + k₂) + 2) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hfac with hd | hd <;> omega

private lemma mem_Icc_of_octagonal_eq {k : ℤ} {n : ℕ} (hk : (k * (3 * k + 2)).toNat = n) :
    k ∈ Finset.Icc (-(n : ℤ)) n := by
  rw [Finset.mem_Icc]
  have hn : k * (3 * k + 2) = (n : ℤ) := by
    have h0 := int_octagonal_nonneg k; omega
  have hlo : -(n : ℤ) ≤ k := by
    by_contra hlt
    have hk_le : k ≤ -((n : ℤ) + 1) := by omega
    nlinarith
  have hhi : k ≤ (n : ℤ) := by
    by_contra hlt
    have hk_ge : (n : ℤ) + 1 ≤ k := by omega
    nlinarith
  exact ⟨hlo, hhi⟩

/-- Formal power series for Ramanujan's pentagonal theta function
$X(q) = \sum_{x \in \mathbb{Z}} q^{x(3x+1)/2}$. -/
def thetaXPS (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if ∃ k ∈ Finset.Icc (-(n : ℤ)) n, pentagonal k = n then 1 else 0

/-- Definitional unfolding of `thetaXPS`. -/
theorem thetaXPS_def (R : Type*) [Semiring R] :
    thetaXPS R = PowerSeries.mk fun n ↦
      if ∃ k ∈ Finset.Icc (-(n : ℤ)) n, pentagonal k = n then (1 : R) else 0 := rfl

/-- Coefficient of `thetaXPS` at any generalized pentagonal number `pentagonal k`. -/
@[simp] theorem coeff_thetaXPS_pentagonal (R : Type*) [Semiring R] (k : ℤ) :
    coeff (pentagonal k) (thetaXPS R) = 1 := by
  rw [thetaXPS_def, coeff_mk]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, mem_Icc_of_pentagonal_eq rfl, rfl⟩ h

/-- Vanishing of coefficients of `thetaXPS` away from `Set.range pentagonal`. -/
theorem coeff_thetaXPS_eq_zero (R : Type*) [Semiring R] {n : ℕ}
    (hn : n ∉ Set.range pentagonal) : coeff n (thetaXPS R) = 0 := by
  rw [thetaXPS_def, coeff_mk]
  exact ite_eq_right_iff.mpr fun ⟨k, _, hk⟩ ↦ absurd ⟨k, hk⟩ hn

/-- Formal power series for Ramanujan's octagonal theta function
$Y(q) = \sum_{x \in \mathbb{Z}} q^{x(3x+2)}$. -/
def thetaYPS (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if ∃ k ∈ Finset.Icc (-(n : ℤ)) n, (k * (3 * k + 2)).toNat = n then 1 else 0

/-- Definitional unfolding of `thetaYPS`. -/
theorem thetaYPS_def (R : Type*) [Semiring R] :
    thetaYPS R = PowerSeries.mk fun n ↦
      if ∃ k ∈ Finset.Icc (-(n : ℤ)) n, (k * (3 * k + 2)).toNat = n then (1 : R) else 0 := rfl

/-- Coefficient of `thetaYPS` at any generalized octagonal number `(k * (3 * k + 2)).toNat`. -/
@[simp] theorem coeff_thetaYPS_octagonal (R : Type*) [Semiring R] (k : ℤ) :
    coeff (k * (3 * k + 2)).toNat (thetaYPS R) = 1 := by
  rw [thetaYPS_def, coeff_mk]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, mem_Icc_of_octagonal_eq rfl, rfl⟩ h

/-- Vanishing of coefficients of `thetaYPS` away from `Set.range (fun k ↦ (k*(3*k+2)).toNat)`. -/
theorem coeff_thetaYPS_eq_zero (R : Type*) [Semiring R] {n : ℕ}
    (hn : n ∉ Set.range (fun k : ℤ ↦ (k * (3 * k + 2)).toNat)) :
    coeff n (thetaYPS R) = 0 := by
  rw [thetaYPS_def, coeff_mk]
  exact ite_eq_right_iff.mpr fun ⟨k, _, hk⟩ ↦ absurd ⟨k, hk⟩ hn

/-- Mapping `ramanujanPhi ℤ` to `ℂ⟦X⟧`. -/
@[scoped simp] theorem map_ramanujanPhi_int :
    PowerSeries.map (Int.castRingHom ℂ) (ramanujanPhi ℤ) = ramanujanPhi ℂ := by
  ext n; simp [coeff_ramanujanPhi]

/-- Mapping `ramanujanPsi ℤ` to `ℂ⟦X⟧`. -/
@[scoped simp] theorem map_ramanujanPsi_int :
    PowerSeries.map (Int.castRingHom ℂ) (ramanujanPsi ℤ) = ramanujanPsi ℂ := by
  ext n; simp [coeff_ramanujanPsi]

/-- Mapping `pentagonalSeries ℤ` to `ℂ⟦X⟧`. -/
@[scoped simp] theorem map_pentagonalSeries_int :
    PowerSeries.map (Int.castRingHom ℂ) (pentagonalSeries ℤ) = pentagonalSeries ℂ := by
  ext n
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn; simp
  · simp [coeff_pentagonalSeries_eq_zero _ hn]

/-- Mapping `thetaXPS ℤ` to `ℂ⟦X⟧`. -/
@[simp] theorem map_thetaXPS_int :
    PowerSeries.map (Int.castRingHom ℂ) (thetaXPS ℤ) = thetaXPS ℂ := by
  ext n
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn; simp
  · simp [coeff_thetaXPS_eq_zero _ hn]

/-- Mapping `thetaYPS ℤ` to `ℂ⟦X⟧`. -/
@[simp] theorem map_thetaYPS_int :
    PowerSeries.map (Int.castRingHom ℂ) (thetaYPS ℤ) = thetaYPS ℂ := by
  ext n
  by_cases hn : n ∈ Set.range (fun k : ℤ ↦ (k * (3 * k + 2)).toNat)
  · obtain ⟨k, rfl⟩ := hn; simp
  · simp [coeff_thetaYPS_eq_zero _ hn]

/-- `ramanujanPhi ℂ` lies on the open unit disc. -/
theorem onOpenDisc_ramanujanPhi : (ramanujanPhi ℂ).OnOpenDisc 1 :=
  onOpenDisc_of_bddAbove_norm_coeff ⟨2, by
    rintro _ ⟨n, rfl⟩; dsimp only; rw [coeff_ramanujanPhi]; split_ifs <;> norm_num⟩

/-- `ramanujanPsi ℂ` lies on the open unit disc. -/
theorem onOpenDisc_ramanujanPsi : (ramanujanPsi ℂ).OnOpenDisc 1 :=
  onOpenDisc_of_bddAbove_norm_coeff ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp only
    by_cases hn : ∃ k : ℕ, k * (k + 1) / 2 = n
    · obtain ⟨k, rfl⟩ := hn; simp
    · simp [coeff_ramanujanPsi_eq_zero _ fun k hk ↦ hn ⟨k, hk⟩]⟩

/-- `pentagonalSeries ℂ` lies on the open unit disc. -/
theorem onOpenDisc_pentagonalSeries : (pentagonalSeries ℂ).OnOpenDisc 1 :=
  onOpenDisc_of_bddAbove_norm_coeff ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp only
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn; simp
    · simp [coeff_pentagonalSeries_eq_zero _ hn]⟩

/-- `thetaXPS ℂ` lies on the open unit disc. -/
theorem onOpenDisc_thetaXPS : (thetaXPS ℂ).OnOpenDisc 1 :=
  onOpenDisc_of_bddAbove_norm_coeff ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp only
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn; simp
    · simp [coeff_thetaXPS_eq_zero _ hn]⟩

/-- `thetaYPS ℂ` lies on the open unit disc. -/
theorem onOpenDisc_thetaYPS : (thetaYPS ℂ).OnOpenDisc 1 :=
  onOpenDisc_of_bddAbove_norm_coeff ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp only
    by_cases hn : n ∈ Set.range (fun k : ℤ ↦ (k * (3 * k + 2)).toNat)
    · obtain ⟨k, rfl⟩ := hn; simp
    · simp [coeff_thetaYPS_eq_zero _ hn]⟩

/-- `PowerSeries.expand m hm` preserves `OnOpenDisc 1`. -/
theorem onOpenDisc_expand {m : ℕ} (hm : m ≠ 0) {f : ℂ⟦X⟧} (hf : f.OnOpenDisc 1) :
    (expand m hm f).OnOpenDisc 1 := by
  rw [onOpenDisc_iff]
  intro r hr0 hr1
  have hrm : r ^ m < 1 := pow_lt_one₀ hr0.le hr1 hm
  have hres : f.IsRestricted (r ^ m) := hf.isRestricted (by rwa [abs_of_pos (pow_pos hr0 m)])
  rw [isRestricted_iff'] at hres ⊢
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ((tendsto_zero_iff_norm_tendsto_zero.mp hres).comp
      (Nat.tendsto_div_const_atTop hm)) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_))
  by_cases hd : m ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have hdiv : m * k / m = k := Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm)
    simp only [coeff_expand_mul, Function.comp_apply, hdiv]
    rw [norm_mul, norm_pow, norm_mul, norm_pow, Real.norm_of_nonneg (pow_nonneg hr0.le m),
      Real.norm_of_nonneg hr0.le, pow_mul]
  · rw [coeff_expand_of_not_dvd m hm f hd, norm_zero, zero_mul, norm_zero]
    exact norm_nonneg _

/-- Evaluating `expand m hm f` at `q` equals evaluating `f` at `q ^ m`. -/
theorem evalAt_expand {m : ℕ} (hm : m ≠ 0) {f : ℂ⟦X⟧} (hf : f.OnOpenDisc 1) {q : ℂ}
    (hq : ‖q‖ < 1) : (expand m hm f).evalAt q = f.evalAt (q ^ m) := by
  have hqm : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm
  have hsum : HasSum (fun k : ℕ ↦ coeff k f • (q ^ m) ^ k) (f.evalAt (q ^ m)) :=
    hf.hasSum_evalAt hqm
  have h0 : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ m * k) →
      coeff n (expand m hm f) • q ^ n = 0 := by
    intro n hn
    have hnd : ¬ m ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    rw [coeff_expand_of_not_dvd m hm f hnd, zero_smul]
  have hrew : HasSum (fun n : ℕ ↦ coeff n (expand m hm f) • q ^ n) (f.evalAt (q ^ m)) :=
    ((mul_right_injective₀ hm).hasSum_iff h0).mp (hsum.congr_fun fun k ↦ by
      simp [coeff_expand_mul, pow_mul])
  exact ((onOpenDisc_expand hm hf).hasSum_evalAt hq).unique hrew

/-- Evaluating `ramanujanPhi ℂ` on the open unit disc recovers `phiC`. -/
theorem evalAt_ramanujanPhi {q : ℂ} (hq : ‖q‖ < 1) : (ramanujanPhi ℂ).evalAt q = phiC q := by
  rw [phiC_eq_tsum, ← (onOpenDisc_ramanujanPhi.hasSum_evalAt hq).tsum_eq]
  have hs : Summable fun k : ℤ ↦ q ^ k.natAbs ^ 2 := by
    refine Summable.of_norm_bounded (summable_norm_jacobiTerm (a := q) (b := q)
      (by rw [norm_mul, ← sq]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero)) ?_
    intro k
    cases k with
    | ofNat m =>
      rw [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, Int.natAbs_natCast, ← pow_add,
        norm_pow, norm_pow]
      have h1 := nat_tri_mul_two_sb m; have h2 := nat_triPred_mul_two_sb m
      have heq : 2 * (m * (m + 1) / 2 + m * (m - 1) / 2) = 2 * m ^ 2 := by
        rw [mul_add, h1, h2]; rcases m with _ | t <;> [simp; (rw [Nat.add_sub_cancel]; ring)]
      rw [Nat.eq_of_mul_eq_mul_left two_pos heq]
    | negSucc m =>
      rw [QAnalogue.jacobiTerm_negSucc, Int.natAbs_negSucc, ← pow_add, norm_pow, norm_pow]
      have h1 := nat_tri_mul_two_sb m; have h2 := nat_tri_mul_two_sb (m + 1)
      have heq : 2 * (m * (m + 1) / 2 + (m + 1) * (m + 1 + 1) / 2) = 2 * (m + 1) ^ 2 := by
        rw [mul_add, h1, h2]; ring
      rw [Nat.eq_of_mul_eq_mul_left two_pos heq]
  let e : Bool × ℕ ≃ ℤ :=
    { toFun := fun p ↦ if p.1 then ((p.2 + 1 : ℕ) : ℤ) else -((p.2 : ℕ) : ℤ)
      invFun := fun n ↦ if 0 < n then (true, (n - 1).toNat) else (false, (-n).toNat)
      left_inv := by rintro ⟨_ | _, k⟩ <;> simp
      right_inv := fun n ↦ by by_cases h : 0 < n <;> simp [h]; omega }
  have hre : (∑' k : ℤ, q ^ k.natAbs ^ 2) = ∑' p : Bool × ℕ, q ^ (e p).natAbs ^ 2 :=
    (e.tsum_eq _).symm
  have hts := (e.summable_iff.mpr hs).tsum_prod
  dsimp only [Function.comp_apply] at hts
  rw [hre, hts]
  conv_rhs => rw [tsum_fintype, Fintype.sum_bool]
  have ht : ∀ b : ℕ, (e (true, b)).natAbs = b + 1 := fun b ↦ by
    change ((b + 1 : ℕ) : ℤ).natAbs = b + 1; exact Int.natAbs_natCast _
  have hf : ∀ b : ℕ, (e (false, b)).natAbs = b := fun b ↦ by
    change (-((b : ℕ) : ℤ)).natAbs = b; rw [Int.natAbs_neg, Int.natAbs_natCast]
  have h1 : (∑' b : ℕ, q ^ (e (true, b)).natAbs ^ 2) = ∑' b : ℕ, q ^ (b + 1) ^ 2 :=
    tsum_congr fun b ↦ by rw [ht b]
  have h2 : (∑' b : ℕ, q ^ (e (false, b)).natAbs ^ 2) = 1 + ∑' b : ℕ, q ^ (b + 1) ^ 2 := by
    have hs0 : Summable fun b : ℕ ↦ q ^ (e (false, b)).natAbs ^ 2 :=
      (e.summable_iff.mpr hs).prod_factor false
    rw [hs0.tsum_eq_zero_add]
    simp_rw [hf]
    norm_num
  rw [h1, h2]
  have hs_nat : Summable fun b : ℕ ↦ q ^ (b + 1) ^ 2 :=
    ((e.summable_iff.mpr hs).prod_factor true).congr fun b ↦ by
      dsimp only [Function.comp_apply]; rw [ht b]
  rw [← add_assoc, add_comm (∑' b : ℕ, q ^ (b + 1) ^ 2) 1, add_assoc, ← two_mul,
    ← tsum_mul_left]
  have hzero : ∀ n : ℕ, n ≠ 0 → n ∉ Set.range (fun b : ℕ ↦ (b + 1) ^ 2) →
      coeff n (ramanujanPhi ℂ) • q ^ n = 0 := by
    intro n hn0 hnr
    have hnsq : ¬ IsSquare n := by
      rintro ⟨m, rfl⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · exact hn0 rfl
      · exact hnr ⟨m - 1, by dsimp only; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0), sq]⟩
    rw [coeff_ramanujanPhi_eq_zero _ hnsq, zero_smul]
  have hhas : HasSum (fun n : ℕ ↦ coeff n (ramanujanPhi ℂ) • q ^ n)
      (1 + ∑' b : ℕ, (2 : ℂ) * q ^ (b + 1) ^ 2) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, coeff_ramanujanPhi_zero, pow_zero,
      smul_eq_mul, one_mul, add_sub_cancel_left]
    have hsh := (hs_nat.mul_left 2).hasSum
    have hinj' : Function.Injective fun b : ℕ ↦ (b + 1) ^ 2 - 1 := fun a b h ↦ by
      dsimp only at h
      have ha1 : 1 ≤ (a + 1) ^ 2 := Nat.one_le_pow 2 (a + 1) (Nat.succ_pos a)
      have hb1 : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow 2 (b + 1) (Nat.succ_pos b)
      have : (a + 1) ^ 2 = (b + 1) ^ 2 := by omega
      exact Nat.succ_injective (Nat.pow_left_injective two_ne_zero this)
    have hz' : ∀ n : ℕ, n ∉ Set.range (fun b : ℕ ↦ (b + 1) ^ 2 - 1) →
        coeff (n + 1) (ramanujanPhi ℂ) • q ^ (n + 1) = 0 := fun n hn ↦
      hzero (n + 1) n.succ_ne_zero fun ⟨b, hb⟩ ↦ by
        dsimp only at hb
        have hb1 : 1 ≤ (b + 1) ^ 2 := Nat.one_le_pow 2 (b + 1) (Nat.succ_pos b)
        exact hn ⟨b, by dsimp only; omega⟩
    refine (hinj'.hasSum_iff hz').mp ?_
    refine hsh.congr_fun fun b ↦ ?_
    dsimp only [Function.comp_apply]
    have hb1 : (b + 1) ^ 2 - 1 + 1 = (b + 1) ^ 2 :=
      Nat.sub_add_cancel (Nat.one_le_pow 2 (b + 1) (Nat.succ_pos b))
    rw [hb1, coeff_ramanujanPhi_sq _ b.succ_ne_zero, smul_eq_mul]
  exact hhas.tsum_eq

/-- Evaluating `ramanujanPsi ℂ` on the open unit disc recovers `psiC`. -/
theorem evalAt_ramanujanPsi {q : ℂ} (hq : ‖q‖ < 1) : (ramanujanPsi ℂ).evalAt q = psiC q := by
  have hinj : Function.Injective (fun k : ℕ ↦ k * (k + 1) / 2) :=
    (strictMono_nat_of_lt_succ fun k ↦ by
      have h1 := nat_tri_mul_two_sb k; have h2 := nat_tri_mul_two_sb (k + 1); nlinarith).injective
  have h0 : ∀ n : ℕ, n ∉ Set.range (fun k : ℕ ↦ k * (k + 1) / 2) →
      coeff n (ramanujanPsi ℂ) • q ^ n = 0 := fun n hn ↦ by
    rw [coeff_ramanujanPsi_eq_zero _ fun k hk ↦ hn ⟨k, hk⟩, zero_smul]
  have hs := ((hinj.hasSum_iff h0).mpr (onOpenDisc_ramanujanPsi.hasSum_evalAt hq)).tsum_eq
  rw [psiC_eq_tsum_nat hq, ← hs]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply]; rw [coeff_ramanujanPsi_tri, one_smul]

/-- Evaluating `pentagonalSeries ℂ` on the open unit disc recovers `fNegC`. -/
theorem evalAt_pentagonalSeries {q : ℂ} (hq : ‖q‖ < 1) :
    (pentagonalSeries ℂ).evalAt q = fNegC q := by
  have h0 : ∀ n : ℕ, n ∉ Set.range pentagonal → coeff n (pentagonalSeries ℂ) • q ^ n = 0 :=
    fun n hn ↦ by rw [coeff_pentagonalSeries_eq_zero _ hn, zero_smul]
  have hs := ((pentagonal_injective.hasSum_iff h0).mpr
    (onOpenDisc_pentagonalSeries.hasSum_evalAt hq)).tsum_eq
  rw [fNegC_eq_tsum, ← hs,
    ← (Equiv.neg ℤ).tsum_eq fun k : ℤ ↦ (-1 : ℂ) ^ k * q ^ (k * (3 * k + 1) / 2).toNat]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Equiv.neg_apply, coeff_pentagonalSeries_pentagonal, smul_eq_mul]
  congr 1
  · rw [Int.coe_negOnePow, neg_one_zpow_natAbs_sb (-k), Int.natAbs_neg]
  · rw [pentagonal_def]; congr 3; ring

/-- Evaluating `thetaXPS ℂ` on the open unit disc recovers `thetaXC`. -/
theorem evalAt_thetaXPS {q : ℂ} (hq : ‖q‖ < 1) : (thetaXPS ℂ).evalAt q = thetaXC q := by
  have h0 : ∀ n : ℕ, n ∉ Set.range pentagonal → coeff n (thetaXPS ℂ) • q ^ n = 0 :=
    fun n hn ↦ by rw [coeff_thetaXPS_eq_zero _ hn, zero_smul]
  have hs := ((pentagonal_injective.hasSum_iff h0).mpr
    (onOpenDisc_thetaXPS.hasSum_evalAt hq)).tsum_eq
  rw [thetaXC_eq_tsum, ← hs, ← (Equiv.neg ℤ).tsum_eq fun k : ℤ ↦ q ^ (k * (3 * k + 1) / 2).toNat]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Equiv.neg_apply, coeff_thetaXPS_pentagonal, one_smul, pentagonal_def]
  congr 3; ring

/-- Evaluating `thetaYPS ℂ` on the open unit disc recovers `thetaYC`. -/
theorem evalAt_thetaYPS {q : ℂ} (hq : ‖q‖ < 1) : (thetaYPS ℂ).evalAt q = thetaYC q := by
  have h0 : ∀ n : ℕ, n ∉ Set.range (fun k : ℤ ↦ (k * (3 * k + 2)).toNat) →
      coeff n (thetaYPS ℂ) • q ^ n = 0 :=
    fun n hn ↦ by rw [coeff_thetaYPS_eq_zero _ hn, zero_smul]
  have hs := ((octagonal_injective.hasSum_iff h0).mpr
    (onOpenDisc_thetaYPS.hasSum_evalAt hq)).tsum_eq
  rw [thetaYC_eq_tsum, ← hs]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [coeff_thetaYPS_octagonal, one_smul]

/-- **Open-disc Taylor uniqueness bridge**: if two integer formal power series `f, g : ℤ⟦X⟧`
lie on the open unit disc after casting to `ℂ⟦X⟧` and have equal evaluations for all
`0 < ‖q‖ < 1`, then `f = g`. -/
theorem eq_of_onOpenDisc_map_evalAt_eq {f g : ℤ⟦X⟧}
    (hf : (f.map (Int.castRingHom ℂ)).OnOpenDisc 1)
    (hg : (g.map (Int.castRingHom ℂ)).OnOpenDisc 1)
    (heq : ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 →
      (f.map (Int.castRingHom ℂ)).evalAt q = (g.map (Int.castRingHom ℂ)).evalAt q) :
    f = g := by
  set fC : ℂ⟦X⟧ := f.map (Int.castRingHom ℂ)
  set gC : ℂ⟦X⟧ := g.map (Int.castRingHom ℂ)
  let pf := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n fC
  let pg := FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n gC
  have hrf : 0 < pf.radius := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ fC, PowerSeries.radius_pos_iff]
    exact ⟨1 / 2, by norm_num, hf.isRestricted (by norm_num)⟩
  have hrg : 0 < pg.radius := by
    rw [← PowerSeries.radius_eq_radius_ofScalars ℂ gC, PowerSeries.radius_pos_iff]
    exact ⟨1 / 2, by norm_num, hg.isRestricted (by norm_num)⟩
  have hbf : HasFPowerSeriesOnBall (fun z : ℂ ↦ fC.evalAt z) pf (0 : ℂ) pf.radius := by
    have h := pf.hasFPowerSeriesOnBall hrf
    have hfun : pf.sum = fun z : ℂ ↦ fC.evalAt z :=
      funext fun z ↦ (evalAt_eq_ofScalarsSum fC z).symm
    rwa [hfun] at h
  have hbg : HasFPowerSeriesOnBall (fun z : ℂ ↦ gC.evalAt z) pg (0 : ℂ) pg.radius := by
    have h := pg.hasFPowerSeriesOnBall hrg
    have hfun : pg.sum = fun z : ℂ ↦ gC.evalAt z :=
      funext fun z ↦ (evalAt_eq_ofScalarsSum gC z).symm
    rwa [hfun] at h
  have hcf : ContinuousAt (fun z : ℂ ↦ fC.evalAt z) (0 : ℂ) :=
    hbf.continuousOn.continuousAt (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hrf))
  have hcg : ContinuousAt (fun z : ℂ ↦ gC.evalAt z) (0 : ℂ) :=
    hbg.continuousOn.continuousAt (Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hrg))
  have hne_ev :
      (fun z : ℂ ↦ fC.evalAt z) =ᶠ[𝓝[≠] (0 : ℂ)] fun z : ℂ ↦ gC.evalAt z := by
    filter_upwards [inter_mem_nhdsWithin {(0 : ℂ)}ᶜ (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with
      q hq
    exact heq q (norm_pos_iff.mpr hq.1) (by simpa [Metric.mem_ball, dist_zero_right] using hq.2)
  have h0 : fC.evalAt (0 : ℂ) = gC.evalAt (0 : ℂ) :=
    tendsto_nhds_unique (hcf.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcg.tendsto.mono_left nhdsWithin_le_nhds).congr' hne_ev.symm)
  have hev : (fun z : ℂ ↦ fC.evalAt z) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ gC.evalAt z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    by_cases hq0 : q = 0
    · subst hq0; exact h0
    · exact heq q (norm_pos_iff.mpr hq0) (by simpa [Metric.mem_ball, dist_zero_right] using hq)
  have hp : pf = pg :=
    hbf.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hbg.hasFPowerSeriesAt hev
  ext n
  have hcn : coeff n fC = coeff n gC := by
    have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n (fun _ ↦ 1)) hp
    dsimp only [pf, pg] at h
    rw [FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.ofScalars_apply_eq,
      one_pow, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
    exact h
  simp only [fC, gC, coeff_map, Int.coe_castRingHom] at hcn
  exact Int.cast_injective hcn

end Papers.arxiv_2410_13555
