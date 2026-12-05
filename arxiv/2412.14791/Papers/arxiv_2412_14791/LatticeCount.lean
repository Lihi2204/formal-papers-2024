module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791v1,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2412_14791.Basic
public import Papers.arxiv_2412_14791.Tractability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Lattice Ball Counting and Worst-Case Information Complexity

Defines the closed and open `ℓ_p^d` integer lattice balls `lpLatticeBall`, `lpLatticeBallLt` and
their cardinalities `lpLatticeCard`, `lpLatticeCardLt`, proves the sharp two-sided logarithmic
estimates (Lemma 3.1), universal and fixed-dimension cardinality bounds, and establishes the
exact worst-case information complexity characterization via `TauCeti.decreasingRearrangement`.

## Main declarations

- `lpLatticeBall`, `lpLatticeBallLt`, `lpLatticeCard`, `lpLatticeCardLt`
- `lpLatticeCard_le_pow_d`, `pow_d_le_lpLatticeCard`: fixed-dimension polynomial bounds
- `sparse_log_lpLatticeCard_lower`, `sparse_log_lpLatticeCard_upper`,
  `dense_log_lpLatticeCard_lower`, `dense_log_lpLatticeCard_upper`, `lemma_3_1`:
  sharp two-sided bounds on `ln #{k ∈ ℤ^d | |k|_p^p ≤ m}` (Lemma 3.1)
- `exists_const_log_lpLatticeCard_le_mul_log_d`, `exists_const_log_lpLatticeCard_le_d_mul_log`:
  universal upper bounds for real radii `R ≥ 1`
- `infoComplexity_spectralWorErr_eq_ncard`, `one_le_infoComplexity_spectralWorErr`:
  exact worst-case information complexity characterization

## Source correspondence

Section 3 Lemma 3.1 (`\label{l3.4.1}`) and Section 2.2 and Section 2.4 worst-case information
complexity in `main.tex` (`arXiv:2412.14791`).
-/

public section

open Filter Finset

namespace Papers.arxiv_2412_14791

/-! ### Lattice ball definitions and basic API -/

/-- The closed `ℓ_p^d` lattice ball `{k ∈ ℤ^d | ∑_j |k_j|^p ≤ R}`. -/
def lpLatticeBall (d : ℕ) (R p : ℝ) : Set (Fin d → ℤ) :=
  {k | lpPowSum p k ≤ R}

/-- The open `ℓ_p^d` lattice ball `{k ∈ ℤ^d | ∑_j |k_j|^p < R}`. -/
def lpLatticeBallLt (d : ℕ) (R p : ℝ) : Set (Fin d → ℤ) :=
  {k | lpPowSum p k < R}

/-- Cardinality `#{k ∈ ℤ^d | ∑_j |k_j|^p ≤ R}` of the closed `ℓ_p^d` lattice ball. -/
noncomputable def lpLatticeCard (d : ℕ) (R p : ℝ) : ℕ :=
  (lpLatticeBall d R p).ncard

/-- Cardinality `#{k ∈ ℤ^d | ∑_j |k_j|^p < R}` of the open `ℓ_p^d` lattice ball. -/
noncomputable def lpLatticeCardLt (d : ℕ) (R p : ℝ) : ℕ :=
  (lpLatticeBallLt d R p).ncard

lemma lpLatticeBall_def (d : ℕ) (R p : ℝ) :
    lpLatticeBall d R p = {k | lpPowSum p k ≤ R} := by rfl

lemma lpLatticeBallLt_def (d : ℕ) (R p : ℝ) :
    lpLatticeBallLt d R p = {k | lpPowSum p k < R} := by rfl

lemma lpLatticeCard_def (d : ℕ) (R p : ℝ) :
    lpLatticeCard d R p = (lpLatticeBall d R p).ncard := by rfl

lemma lpLatticeCardLt_def (d : ℕ) (R p : ℝ) :
    lpLatticeCardLt d R p = (lpLatticeBallLt d R p).ncard := by rfl

@[simp]
lemma mem_lpLatticeBall {d : ℕ} {R p : ℝ} {k : Fin d → ℤ} :
    k ∈ lpLatticeBall d R p ↔ lpPowSum p k ≤ R := by rfl

@[simp]
lemma mem_lpLatticeBallLt {d : ℕ} {R p : ℝ} {k : Fin d → ℤ} :
    k ∈ lpLatticeBallLt d R p ↔ lpPowSum p k < R := by rfl

lemma lpLatticeBall_finite {d : ℕ} {p : ℝ} (hp : 0 < p) (R : ℝ) :
    (lpLatticeBall d R p).Finite :=
  finite_setOf_lpPowSum_le hp R

lemma lpLatticeBallLt_finite {d : ℕ} {p : ℝ} (hp : 0 < p) (R : ℝ) :
    (lpLatticeBallLt d R p).Finite :=
  (lpLatticeBall_finite hp R).subset fun _ hk ↦ le_of_lt (mem_lpLatticeBallLt.mp hk)

lemma one_le_lpLatticeCard {d : ℕ} {R p : ℝ} (hR : 0 ≤ R) (hp : 0 < p) :
    1 ≤ lpLatticeCard d R p := by
  rw [lpLatticeCard_def]
  have hmem : (0 : Fin d → ℤ) ∈ lpLatticeBall d R p := by
    rw [mem_lpLatticeBall, lpPowSum_zero hp.ne']
    exact hR
  exact (Set.ncard_pos (lpLatticeBall_finite hp R)).mpr ⟨0, hmem⟩

lemma one_le_lpLatticeCardLt {d : ℕ} {R p : ℝ} (hR : 0 < R) (hp : 0 < p) :
    1 ≤ lpLatticeCardLt d R p := by
  rw [lpLatticeCardLt_def]
  have hmem : (0 : Fin d → ℤ) ∈ lpLatticeBallLt d R p := by
    rw [mem_lpLatticeBallLt, lpPowSum_zero hp.ne']
    exact hR
  exact (Set.ncard_pos (lpLatticeBallLt_finite hp R)).mpr ⟨0, hmem⟩

lemma lpLatticeCard_mono {d : ℕ} {R₁ R₂ p : ℝ} (hp : 0 < p) (hR : R₁ ≤ R₂) :
    lpLatticeCard d R₁ p ≤ lpLatticeCard d R₂ p :=
  Set.ncard_le_ncard (fun _ hk ↦ le_trans hk hR) (lpLatticeBall_finite hp R₂)

lemma lpLatticeCardLt_mono {d : ℕ} {R₁ R₂ p : ℝ} (hp : 0 < p) (hR : R₁ ≤ R₂) :
    lpLatticeCardLt d R₁ p ≤ lpLatticeCardLt d R₂ p :=
  Set.ncard_le_ncard (fun _ hk ↦ lt_of_lt_of_le hk hR) (lpLatticeBallLt_finite hp R₂)

lemma lpLatticeCardLt_le_lpLatticeCard {d : ℕ} {R p : ℝ} (hp : 0 < p) :
    lpLatticeCardLt d R p ≤ lpLatticeCard d R p :=
  Set.ncard_le_ncard (fun _ hk ↦ le_of_lt (mem_lpLatticeBallLt.mp hk)) (lpLatticeBall_finite hp R)

lemma lpLatticeCard_le_lpLatticeCardLt {d : ℕ} {R₁ R₂ p : ℝ} (hp : 0 < p) (hR : R₁ < R₂) :
    lpLatticeCard d R₁ p ≤ lpLatticeCardLt d R₂ p :=
  Set.ncard_le_ncard (fun _ hk ↦ lt_of_le_of_lt hk hR) (lpLatticeBallLt_finite hp R₂)

lemma lpLatticeCardLt_eq_one_of_le_one {d : ℕ} {R p : ℝ}
    (hR0 : 0 < R) (hR1 : R ≤ 1) (hp : 0 < p) :
    lpLatticeCardLt d R p = 1 := by
  have heq : lpLatticeBallLt d R p = {0} := by
    ext k
    simp only [mem_lpLatticeBallLt, Set.mem_singleton_iff]
    constructor
    · intro hk
      by_contra hne
      have h1 := one_le_lpPowSum_of_ne_zero hp hne
      linarith
    · intro hk
      rw [hk, lpPowSum_zero hp.ne']
      exact hR0
  rw [lpLatticeCardLt_def, heq, Set.ncard_singleton]

/-! ### Fixed-dimension polynomial bounds -/

private lemma card_Icc_neg_nat (L : ℕ) :
    (Finset.Icc (-(L : ℤ)) (L : ℤ)).card = 2 * L + 1 := by
  rw [Int.card_Icc]
  omega

/-- Fixed-`d` upper bound: `lpLatticeCard d R p ≤ (2 * ⌊R ^ (1 / p)⌋₊ + 1) ^ d`. -/
theorem lpLatticeCard_le_pow_d {d : ℕ} {R p : ℝ} (hp : 0 < p) :
    lpLatticeCard d R p ≤ (2 * ⌊R ^ (1 / p)⌋₊ + 1) ^ d := by
  set L : ℕ := ⌊R ^ (1 / p)⌋₊
  set box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hsub : lpLatticeBall d R p ⊆ (box : Set (Fin d → ℤ)) := by
    intro k hk
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have habs : |(k i : ℝ)| ≤ R ^ (1 / p) := abs_coord_le_of_lpPowSum_le hp hk i
    have hnat : ((k i).natAbs : ℝ) ≤ R ^ (1 / p) := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      exact habs
    have hle : (k i).natAbs ≤ L := Nat.le_floor hnat
    have hleZ : |k i| ≤ (L : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hle
    exact abs_le.mp hleZ
  calc lpLatticeCard d R p
      ≤ (box : Set (Fin d → ℤ)).ncard := Set.ncard_le_ncard hsub box.finite_toSet
    _ = box.card := Set.ncard_coe_finset box
    _ = (2 * L + 1) ^ d := by
        simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, card_Icc_neg_nat]

/-- Fixed-`d` lower bound: `(2 * ⌊(R / d) ^ (1 / p)⌋₊ + 1) ^ d ≤ lpLatticeCard d R p`. -/
theorem pow_d_le_lpLatticeCard {d : ℕ} (hd : 1 ≤ d) {R p : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    (2 * ⌊(R / (d : ℝ)) ^ (1 / p)⌋₊ + 1) ^ d ≤ lpLatticeCard d R p := by
  set L : ℕ := ⌊(R / (d : ℝ)) ^ (1 / p)⌋₊
  set box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hsub : (box : Set (Fin d → ℤ)) ⊆ lpLatticeBall d R p := by
    intro k hk
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hk
    rw [mem_lpLatticeBall, lpPowSum_def]
    have hterm : ∀ i : Fin d, (|(k i : ℝ)|) ^ p ≤ R / (d : ℝ) := by
      intro i
      have hi := Finset.mem_Icc.mp (hk i)
      have habs : |(k i : ℝ)| ≤ (L : ℝ) := by
        rw [abs_le]
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      have hL : (L : ℝ) ≤ (R / (d : ℝ)) ^ (1 / p) :=
        Nat.floor_le (Real.rpow_nonneg (div_nonneg hR hd_pos.le) _)
      have hpow := Real.rpow_le_rpow (abs_nonneg _) (habs.trans hL) hp.le
      rwa [← Real.rpow_mul (div_nonneg hR hd_pos.le), one_div_mul_cancel hp.ne',
        Real.rpow_one] at hpow
    calc ∑ i : Fin d, (|(k i : ℝ)|) ^ p
        ≤ ∑ _ : Fin d, (R / (d : ℝ)) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = R := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel₀ R hd_pos.ne'
  calc (2 * L + 1) ^ d
      = box.card := by
        simp only [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, card_Icc_neg_nat]
    _ = (box : Set (Fin d → ℤ)).ncard := (Set.ncard_coe_finset box).symm
    _ ≤ lpLatticeCard d R p := Set.ncard_le_ncard hsub (lpLatticeBall_finite hp R)

/-! ### Combinatorial and Laplace-tilting helpers -/

private lemma div_pow_le_choose {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    ((d : ℝ) / (m : ℝ)) ^ m ≤ (d.choose m : ℝ) := by
  induction m generalizing d with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp [Nat.choose_one_right]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have hmd' : m ≤ d' := by omega
      have hratio : ((d' + 1 : ℝ) / (m + 1 : ℝ)) ≤ (d' : ℝ) / (m : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (d' + 1) * m ≤ d' * (m + 1) := by nlinarith
        exact_mod_cast this
      have hstep : ((d' + 1 : ℝ) / (m + 1 : ℝ)) ^ m ≤ (d'.choose m : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hratio m).trans (ih hm1 hmd')
      have hchoose : ((d' + 1 : ℝ) / (m + 1 : ℝ)) * (d'.choose m : ℝ) =
          ((d' + 1).choose (m + 1) : ℝ) := by
        have hnat : (d' + 1) * d'.choose m = (d' + 1).choose (m + 1) * (m + 1) :=
          Nat.add_one_mul_choose_eq d' m
        have hreal : ((d' + 1 : ℝ) * (d'.choose m : ℝ)) =
            ((d' + 1).choose (m + 1) : ℝ) * (m + 1 : ℝ) := by exact_mod_cast hnat
        rw [div_mul_eq_mul_div, hreal, mul_div_cancel_right₀ _ (by positivity)]
      calc (((d' + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
          = ((d' + 1 : ℝ) / (m + 1 : ℝ)) * ((d' + 1 : ℝ) / (m + 1 : ℝ)) ^ m := by
            push_cast
            rw [pow_succ']
        _ ≤ ((d' + 1 : ℝ) / (m + 1 : ℝ)) * (d'.choose m : ℝ) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = ((d' + 1).choose (m + 1) : ℝ) := hchoose

private lemma choose_le_exp_mul_div_pow {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    (d.choose m : ℝ) ≤ (Real.exp 1 * (d : ℝ) / (m : ℝ)) ^ m := by
  have hd1 : 1 ≤ d := le_trans hm hmd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set x : ℝ := (m : ℝ) / (d : ℝ)
  have hx_pos : 0 < x := div_pos hm_pos hd_pos
  have hbinom : x ^ m * (d.choose m : ℝ) ≤ (x + 1) ^ d := by
    rw [add_pow]
    have hmem : m ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hmd)
    simpa [one_pow, mul_one] using Finset.single_le_sum
      (f := fun k ↦ x ^ k * (1 : ℝ) ^ (d - k) * (d.choose k : ℝ))
      (fun k _ ↦ by positivity) hmem
  have hexp : (x + 1) ^ d ≤ (Real.exp 1) ^ m := by
    calc (x + 1) ^ d ≤ (Real.exp x) ^ d :=
          pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) d
      _ = Real.exp ((d : ℝ) * x) := (Real.exp_nat_mul x d).symm
      _ = Real.exp ((m : ℝ) * 1) := by
          congr 1
          simp only [x, mul_one]
          exact mul_div_cancel₀ (m : ℝ) hd_pos.ne'
      _ = (Real.exp 1) ^ m := Real.exp_nat_mul 1 m
  have hle : x ^ m * (d.choose m : ℝ) ≤ (Real.exp 1) ^ m := hbinom.trans hexp
  have hdiv : (d.choose m : ℝ) ≤ (Real.exp 1) ^ m / x ^ m :=
    (le_div_iff₀' (pow_pos hx_pos m)).mpr hle
  calc (d.choose m : ℝ) ≤ (Real.exp 1) ^ m / x ^ m := hdiv
    _ = (Real.exp 1 / x) ^ m := (div_pow _ _ _).symm
    _ = (Real.exp 1 * (d : ℝ) / (m : ℝ)) ^ m := by
        congr 1
        simp only [x, div_div_eq_mul_div]

private lemma summable_exp_neg_mul_abs_rpow {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    Summable fun h : ℤ ↦ Real.exp (-t * (|(h : ℝ)|) ^ p) := by
  have h1 := summable_exp_neg_mul_lpNorm_rpow (d := 1) hp ht hp
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  refine (h1.comp_injective e.injective).congr fun h ↦ ?_
  dsimp [Function.comp_def]
  rw [lpNorm_rpow_p hp, lpPowSum_def, Fin.sum_univ_one]
  rfl

private lemma summable_exp_neg_mul_nat_rpow {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    Summable fun n : ℕ ↦ Real.exp (-t * (n : ℝ) ^ p) := by
  have h1 := summable_exp_neg_mul_abs_rpow ht hp
  refine (h1.comp_injective Int.ofNat_injective).congr fun n ↦ ?_
  simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

private lemma summable_and_tsum_prod_fin_int {d : ℕ} {f : ℤ → ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hf : Summable f) :
    Summable (fun k : Fin d → ℤ ↦ ∏ i : Fin d, f (k i)) ∧
      (∑' k : Fin d → ℤ, ∏ i : Fin d, f (k i)) = (∑' z : ℤ, f z) ^ d := by
  induction d with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | succ d ih =>
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        invFun := fun k ↦ (k 0, Fin.tail k)
        left_inv := fun p ↦ by ext <;> simp [Fin.tail]
        right_inv := fun k ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
    have hprod_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦ f p.1 * ∏ i : Fin d, f (p.2 i) :=
      Summable.mul_of_nonneg hf ih.1 hf0 (fun k ↦ Finset.prod_nonneg fun i _ ↦ hf0 (k i))
    have hcongr : ∀ p : ℤ × (Fin d → ℤ),
        (∏ i : Fin (d + 1), f (e p i)) = f p.1 * ∏ i : Fin d, f (p.2 i) := by
      intro p
      change ∏ i : Fin (d + 1), f (Fin.cons (α := fun _ ↦ ℤ) p.1 p.2 i) =
        f p.1 * ∏ i : Fin d, f (p.2 i)
      rw [Fin.prod_univ_succ]
      simp
    have hsum : Summable fun k : Fin (d + 1) → ℤ ↦ ∏ i : Fin (d + 1), f (k i) := by
      rw [← e.summable_iff]
      exact hprod_sum.congr fun p ↦ (hcongr p).symm
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq]
    simp_rw [hcongr]
    rw [← Summable.tsum_mul_tsum hf ih.1 hprod_sum, ih.2, pow_succ']

/-- Laplace tilting upper bound for `lpLatticeCard`. -/
private lemma lpLatticeCard_le_laplace {d : ℕ} {R p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (lpLatticeCard d R p : ℝ) ≤
      Real.exp (t * R) * (∑' h : ℤ, Real.exp (-t * (|(h : ℝ)|) ^ p)) ^ d := by
  classical
  have hfin := lpLatticeBall_finite (d := d) hp R
  have h1d := summable_exp_neg_mul_abs_rpow ht hp
  have hprod := summable_and_tsum_prod_fin_int (d := d)
    (f := fun h : ℤ ↦ Real.exp (-t * (|(h : ℝ)|) ^ p)) (fun _ ↦ (Real.exp_pos _).le) h1d
  have hcard : (lpLatticeCard d R p : ℝ) = ∑ _k ∈ hfin.toFinset, (1 : ℝ) := by
    rw [lpLatticeCard_def, Set.ncard_eq_toFinset_card _ hfin]
    simp
  rw [hcard, ← hprod.2, ← tsum_mul_left]
  calc ∑ _k ∈ hfin.toFinset, (1 : ℝ)
      ≤ ∑ k ∈ hfin.toFinset,
          Real.exp (t * R) * ∏ i : Fin d, Real.exp (-t * (|(k i : ℝ)|) ^ p) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : lpPowSum p k ≤ R := (hfin.mem_toFinset.mp hk)
        rw [← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff]
        have hsum_eq : ∑ i : Fin d, (-t * (|(k i : ℝ)|) ^ p) = -t * lpPowSum p k := by
          rw [lpPowSum_def, ← Finset.mul_sum]
        rw [hsum_eq]
        nlinarith
    _ ≤ ∑' k : Fin d → ℤ,
          Real.exp (t * R) * ∏ i : Fin d, Real.exp (-t * (|(k i : ℝ)|) ^ p) :=
        (hprod.1.mul_left _).sum_le_tsum hfin.toFinset fun k _ ↦
          mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)

private lemma lpLatticeCard_le_choose_mul_diag {d m : ℕ} (hmd : m ≤ d) {p : ℝ} (hp : 0 < p) :
    lpLatticeCard d (m : ℝ) p ≤ d.choose m * lpLatticeCard m (m : ℝ) p := by
  classical
  have hfin_m := lpLatticeBall_finite hp (m : ℝ) (d := m)
  let extFun : (T : Finset (Fin d)) → (Fin m → ℤ) → (Fin d → ℤ) := fun T u i ↦
    if hi : i ∈ T then
      if hcard : T.card = m then
        u (Fin.cast hcard (T.equivFin ⟨i, hi⟩))
      else 0
    else 0
  let S : Finset (Fin d → ℤ) :=
    (Finset.univ.powersetCard m).biUnion fun T ↦ hfin_m.toFinset.image (extFun T)
  have hsub : lpLatticeBall d (m : ℝ) p ⊆ (S : Set (Fin d → ℤ)) := by
    intro k hk
    rw [Finset.mem_coe]
    let supp : Finset (Fin d) := Finset.univ.filter fun i ↦ k i ≠ 0
    have hsupp_card : supp.card ≤ m := by
      have hle : (supp.card : ℝ) ≤ (m : ℝ) := by
        calc (supp.card : ℝ) = ∑ _i ∈ supp, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ supp, (|(k i : ℝ)|) ^ p := by
              apply Finset.sum_le_sum
              intro i hi
              have hne : k i ≠ 0 := (Finset.mem_filter.mp hi).2
              have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
                have : (1 : ℤ) ≤ |k i| := Int.one_le_abs hne
                exact_mod_cast this
              exact Real.one_le_rpow h1 hp.le
          _ ≤ ∑ i : Fin d, (|(k i : ℝ)|) ^ p :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          _ = lpPowSum p k := (lpPowSum_def p k).symm
          _ ≤ (m : ℝ) := hk
      exact_mod_cast hle
    have hcomp : m - supp.card ≤ (Finset.univ \ supp).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hcomp
    let T : Finset (Fin d) := supp ∪ A
    have hdisj : Disjoint supp A :=
      Finset.disjoint_left.mpr fun i hi hA ↦ (Finset.mem_sdiff.mp (hAsub hA)).2 hi
    have hTcard : T.card = m := by
      rw [Finset.card_union_of_disjoint hdisj, hAcard]
      omega
    let u : Fin m → ℤ := fun j ↦ k (T.equivFin.symm (Fin.cast hTcard.symm j)).1
    have hu_mem : u ∈ hfin_m.toFinset := by
      rw [hfin_m.mem_toFinset, mem_lpLatticeBall, lpPowSum_def]
      let eT : Fin m ≃ T := (Fin.castOrderIso hTcard.symm).toEquiv.trans T.equivFin.symm
      have hsum : ∑ j : Fin m, (|(u j : ℝ)|) ^ p = ∑ x : T, (|(k x.1 : ℝ)|) ^ p :=
        Fintype.sum_equiv eT _ _ fun _ ↦ rfl
      rw [hsum, Finset.sum_coe_sort T (fun i ↦ (|(k i : ℝ)|) ^ p)]
      calc ∑ i ∈ T, (|(k i : ℝ)|) ^ p
          ≤ ∑ i : Fin d, (|(k i : ℝ)|) ^ p :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        _ = lpPowSum p k := (lpPowSum_def p k).symm
        _ ≤ (m : ℝ) := hk
    have hk_eq : extFun T u = k := by
      funext i
      by_cases hi : i ∈ T
      · simp [extFun, hi, hTcard, u]
      · simp only [extFun, hi, ↓reduceDIte]
        by_contra hne
        apply hi
        exact Finset.mem_union_left A (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩)
    rw [Finset.mem_biUnion]
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨u, hu_mem, hk_eq⟩
  calc lpLatticeCard d (m : ℝ) p
      ≤ (S : Set (Fin d → ℤ)).ncard := Set.ncard_le_ncard hsub S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ ∑ T ∈ Finset.univ.powersetCard m, (hfin_m.toFinset.image (extFun T)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ Finset.univ.powersetCard m, hfin_m.toFinset.card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = d.choose m * lpLatticeCard m (m : ℝ) p := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, lpLatticeCard_def, Set.ncard_eq_toFinset_card _ hfin_m]

/-! ### Sharp two-sided bounds (Lemma 3.1) -/

/-- Sparse lower bound (`1 ≤ m ≤ d`): `m * log (2 * d / m) ≤ log (lpLatticeCard d m p)`. -/
theorem sparse_log_lpLatticeCard_lower {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d)
    {p : ℝ} (hp : 0 < p) :
    (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) ≤ Real.log (lpLatticeCard d (m : ℝ) p) := by
  classical
  let mkVec : (Finset (Fin d)) × (Fin m → Bool) → (Fin d → ℤ) := fun q i ↦
    if hi : i ∈ q.1 then
      if hcard : q.1.card = m then
        if q.2 (Fin.cast hcard (q.1.equivFin ⟨i, hi⟩)) then 1 else -1
      else 0
    else 0
  let dom : Finset (Finset (Fin d) × (Fin m → Bool)) :=
    (Finset.univ.powersetCard m) ×ˢ (Finset.univ : Finset (Fin m → Bool))
  have hinj : Set.InjOn mkVec (dom : Set _) := by
    rintro ⟨T₁, s₁⟩ h₁ ⟨T₂, s₂⟩ h₂ heq
    have hT₁ : T₁.card = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h₁).1).2
    have hT₂ : T₂.card = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h₂).1).2
    have hTeq : T₁ = T₂ := by
      ext i
      have hne : ∀ (T : Finset (Fin d)) (s : Fin m → Bool), T.card = m →
          (mkVec (T, s) i ≠ 0 ↔ i ∈ T) := by
        intro T s hT
        by_cases hi : i ∈ T
        · simp only [mkVec, hi, hT, ↓reduceDIte, iff_true]
          split_ifs <;> decide
        · simp [mkVec, hi]
      rw [← hne T₁ s₁ hT₁, ← hne T₂ s₂ hT₂, heq]
    subst hTeq
    congr 1
    funext j
    let x : T₁ := T₁.equivFin.symm (Fin.cast hT₁.symm j)
    have hval := congrFun heq x.1
    simp only [mkVec, x.2, hT₁, ↓reduceDIte] at hval
    have hidx : Fin.cast hT₁ (T₁.equivFin ⟨x.1, x.2⟩) = j := by
      ext
      simp [x]
    rw [hidx] at hval
    cases h1 : s₁ j <;> cases h2 : s₂ j <;> simp_all
  have hsub : (dom.image mkVec : Set (Fin d → ℤ)) ⊆ lpLatticeBall d (m : ℝ) p := by
    intro k hk
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hk) with ⟨⟨T, s⟩, hmem, rfl⟩
    have hT : T.card = m := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hmem).1).2
    rw [mem_lpLatticeBall, lpPowSum_def]
    have hterm : ∀ i : Fin d, (|(mkVec (T, s) i : ℝ)|) ^ p = if i ∈ T then 1 else 0 := by
      intro i
      by_cases hi : i ∈ T
      · simp only [mkVec, hi, hT, ↓reduceDIte, ↓reduceIte]
        split_ifs <;> simp [Real.one_rpow]
      · simp [mkVec, hi, Real.zero_rpow hp.ne']
    simp_rw [hterm]
    simp [hT]
  have hcard_le : d.choose m * 2 ^ m ≤ lpLatticeCard d (m : ℝ) p := by
    calc d.choose m * 2 ^ m
        = dom.card := by
          simp [dom, Finset.card_product, Finset.card_powersetCard]
      _ = (dom.image mkVec).card := (Finset.card_image_of_injOn hinj).symm
      _ = (dom.image mkVec : Set (Fin d → ℤ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ lpLatticeCard d (m : ℝ) p := Set.ncard_le_ncard hsub (lpLatticeBall_finite hp (m : ℝ))
  have hd1 : 1 ≤ d := le_trans hm hmd
  have hpos : 0 < 2 * (d : ℝ) / (m : ℝ) := by positivity
  have hpow : (2 * (d : ℝ) / (m : ℝ)) ^ m ≤ (lpLatticeCard d (m : ℝ) p : ℝ) := by
    calc (2 * (d : ℝ) / (m : ℝ)) ^ m
        = ((d : ℝ) / (m : ℝ)) ^ m * (2 : ℝ) ^ m := by
          rw [← mul_pow]
          congr 1
          ring
      _ ≤ (d.choose m : ℝ) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (div_pow_le_choose hm hmd) (by positivity)
      _ ≤ (lpLatticeCard d (m : ℝ) p : ℝ) := by exact_mod_cast hcard_le
  calc (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ))
      = Real.log ((2 * (d : ℝ) / (m : ℝ)) ^ m) := (Real.log_pow _ m).symm
    _ ≤ Real.log (lpLatticeCard d (m : ℝ) p) := Real.log_le_log (pow_pos hpos m) hpow

/-- Sparse upper bound (`1 ≤ m ≤ d`). -/
theorem sparse_log_lpLatticeCard_upper {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ d m : ℕ, 1 ≤ m → m ≤ d →
      Real.log (lpLatticeCard d (m : ℝ) p) ≤ C * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) := by
  set S : ℝ := ∑' h : ℤ, Real.exp (-(|(h : ℝ)|) ^ p)
  have hsum1 : Summable fun h : ℤ ↦ Real.exp (-1 * (|(h : ℝ)|) ^ p) :=
    summable_exp_neg_mul_abs_rpow zero_lt_one hp
  have hS_ge : 1 ≤ S := by
    have hsum : Summable fun h : ℤ ↦ Real.exp (-(|(h : ℝ)|) ^ p) :=
      hsum1.congr fun h ↦ by ring_nf
    calc (1 : ℝ) = Real.exp (-(|((0 : ℤ) : ℝ)|) ^ p) := by simp [Real.zero_rpow hp.ne']
      _ ≤ S := hsum.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge
  set A : ℝ := Real.exp 2 * S / 2
  have hA_pos : 0 < A := by positivity
  set C : ℝ := |Real.log A| / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun d m hm hmd ↦ ?_⟩
  have hcard1 : (lpLatticeCard d (m : ℝ) p : ℝ) ≤
      (d.choose m : ℝ) * (lpLatticeCard m (m : ℝ) p : ℝ) := by
    exact_mod_cast lpLatticeCard_le_choose_mul_diag hmd hp
  have hlap := lpLatticeCard_le_laplace (d := m) (R := (m : ℝ)) hp zero_lt_one
  have hlap' : (lpLatticeCard m (m : ℝ) p : ℝ) ≤ (Real.exp 1 * S) ^ m := by
    have hS_eq : (∑' h : ℤ, Real.exp (-1 * (|(h : ℝ)|) ^ p)) = S :=
      tsum_congr fun h ↦ by ring_nf
    rw [one_mul, hS_eq] at hlap
    have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      simp
    rw [hexp_m, ← mul_pow] at hlap
    exact hlap
  have hcard_le : (lpLatticeCard d (m : ℝ) p : ℝ) ≤ (A * (2 * (d : ℝ) / (m : ℝ))) ^ m := by
    calc (lpLatticeCard d (m : ℝ) p : ℝ)
        ≤ (d.choose m : ℝ) * (lpLatticeCard m (m : ℝ) p : ℝ) := hcard1
      _ ≤ (Real.exp 1 * (d : ℝ) / (m : ℝ)) ^ m * (Real.exp 1 * S) ^ m :=
          mul_le_mul (choose_le_exp_mul_div_pow hm hmd) hlap' (Nat.cast_nonneg _) (by positivity)
      _ = (Real.exp 1 * (d : ℝ) / (m : ℝ) * (Real.exp 1 * S)) ^ m := (mul_pow _ _ m).symm
      _ = (A * (2 * (d : ℝ) / (m : ℝ))) ^ m := by
          congr 1
          have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
            rw [← Real.exp_add]; norm_num
          simp only [A]
          calc Real.exp 1 * (d : ℝ) / (m : ℝ) * (Real.exp 1 * S)
              = (Real.exp 1 * Real.exp 1) * S * (d : ℝ) / (m : ℝ) := by ring
            _ = Real.exp 2 * S / 2 * (2 * (d : ℝ) / (m : ℝ)) := by rw [hexp2]; ring
  have hpos_card : (0 : ℝ) < (lpLatticeCard d (m : ℝ) p : ℝ) := by
    have := one_le_lpLatticeCard (d := d) (Nat.cast_nonneg m) hp
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hratio_ge : (2 : ℝ) ≤ 2 * (d : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)]
    have : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log (2 * (d : ℝ) / (m : ℝ)) :=
    Real.log_le_log (by norm_num) hratio_ge
  have hA_le : Real.log A ≤ (|Real.log A| / Real.log 2) * Real.log (2 * (d : ℝ) / (m : ℝ)) := by
    calc Real.log A ≤ |Real.log A| := le_abs_self _
      _ = (|Real.log A| / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ (|Real.log A| / Real.log 2) * Real.log (2 * (d : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  calc Real.log (lpLatticeCard d (m : ℝ) p)
      ≤ Real.log ((A * (2 * (d : ℝ) / (m : ℝ))) ^ m) := Real.log_le_log hpos_card hcard_le
    _ = (m : ℝ) * (Real.log A + Real.log (2 * (d : ℝ) / (m : ℝ))) := by
        rw [Real.log_pow, Real.log_mul hA_pos.ne' (by positivity)]
    _ ≤ (m : ℝ) * ((|Real.log A| / Real.log 2) * Real.log (2 * (d : ℝ) / (m : ℝ)) +
          Real.log (2 * (d : ℝ) / (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hA_le le_rfl) (Nat.cast_nonneg m)
    _ = C * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) := by
        simp only [C]; ring

/-- Dense lower bound (`1 ≤ d ≤ m`). -/
theorem dense_log_lpLatticeCard_lower {p : ℝ} (hp : 0 < p) :
    ∃ c > 0, ∀ d m : ℕ, 1 ≤ d → d ≤ m →
      c * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) ≤ Real.log (lpLatticeCard d (m : ℝ) p) := by
  refine ⟨1 / (1 + p), by positivity, fun d m hd hdm ↦ ?_⟩
  set L : ℕ := ⌊((m : ℝ) / (d : ℝ)) ^ (1 / p)⌋₊
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hratio_ge : (1 : ℝ) ≤ (m : ℝ) / (d : ℝ) := by
    rw [one_le_div hd_pos]
    exact_mod_cast hdm
  have hpow_ge : (1 : ℝ) ≤ ((m : ℝ) / (d : ℝ)) ^ (1 / p) :=
    Real.one_le_rpow hratio_ge (one_div_pos.mpr hp).le
  have hL_ge : 1 ≤ L := Nat.le_floor (by exact_mod_cast hpow_ge)
  have hbox : (2 * L + 1) ^ d ≤ lpLatticeCard d (m : ℝ) p :=
    pow_d_le_lpLatticeCard hd hp (Nat.cast_nonneg m)
  have hlog_card : (d : ℝ) * Real.log (2 * (L : ℝ) + 1) ≤ Real.log (lpLatticeCard d (m : ℝ) p) := by
    have hpow_le : ((2 * (L : ℝ) + 1) ^ d) ≤ (lpLatticeCard d (m : ℝ) p : ℝ) := by
      exact_mod_cast hbox
    calc (d : ℝ) * Real.log (2 * (L : ℝ) + 1)
        = Real.log ((2 * (L : ℝ) + 1) ^ d) := (Real.log_pow _ d).symm
      _ ≤ Real.log (lpLatticeCard d (m : ℝ) p) :=
          Real.log_le_log (pow_pos (by positivity) d) hpow_le
  have hlog2 : Real.log 2 ≤ Real.log (2 * (L : ℝ) + 1) := by
    apply Real.log_le_log (by norm_num)
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
    linarith
  have hlog_ratio : Real.log ((m : ℝ) / (d : ℝ)) ≤ p * Real.log (2 * (L : ℝ) + 1) := by
    have hlt : ((m : ℝ) / (d : ℝ)) ^ (1 / p) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : ((m : ℝ) / (d : ℝ)) ^ (1 / p) ≤ 2 * (L : ℝ) + 1 := by linarith
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hle
    rw [Real.log_rpow (by positivity : (0 : ℝ) < (m : ℝ) / (d : ℝ))] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hp.le
    rwa [← mul_assoc, mul_one_div_cancel hp.ne', one_mul] at hmul
  have hlog_comb : Real.log (2 * (m : ℝ) / (d : ℝ)) ≤ (1 + p) * Real.log (2 * (L : ℝ) + 1) := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hdiv : (1 / (1 + p)) * Real.log (2 * (m : ℝ) / (d : ℝ)) ≤ Real.log (2 * (L : ℝ) + 1) := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  calc (1 / (1 + p)) * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ))
      = (d : ℝ) * ((1 / (1 + p)) * Real.log (2 * (m : ℝ) / (d : ℝ))) := by ring
    _ ≤ (d : ℝ) * Real.log (2 * (L : ℝ) + 1) := mul_le_mul_of_nonneg_left hdiv hd_pos.le
    _ ≤ Real.log (lpLatticeCard d (m : ℝ) p) := hlog_card

/-- Block-grouping upper bound on `∑'_{n : ℕ} exp (-t * n^p)` for `0 < t ≤ 1`. -/
private lemma tsum_exp_neg_mul_nat_rpow_le {t p : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hp : 0 < p) :
    (∑' n : ℕ, Real.exp (-t * (n : ℝ) ^ p)) ≤
      2 * (t⁻¹) ^ (1 / p) * (∑' q : ℕ, Real.exp (-(q : ℝ) ^ p)) := by
  set x : ℝ := (t⁻¹) ^ (1 / p)
  have hx_ge : 1 ≤ x := Real.one_le_rpow ((one_le_inv₀ ht0).mpr ht1) (one_div_pos.mpr hp).le
  set M : ℕ := ⌈x⌉₊
  have hM_ge : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := hx_ge.trans (Nat.le_ceil x)
    exact_mod_cast this
  have hM_pos : 0 < M := hM_ge
  have hM_le : (M : ℝ) ≤ 2 * x := by
    have hlt : (M : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have htMp : 1 ≤ t * (M : ℝ) ^ p := by
    have h1 : x ≤ (M : ℝ) := Nat.le_ceil x
    have hpow := Real.rpow_le_rpow (by positivity) h1 hp.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow ht0.le
    rwa [mul_inv_cancel₀ ht0.ne'] at hmul
  let e : ℕ × Fin M ≃ ℕ :=
    { toFun := fun qr ↦ qr.1 * M + qr.2.1
      invFun := fun n ↦ (n / M, ⟨n % M, Nat.mod_lt n hM_pos⟩)
      left_inv := fun ⟨q, ⟨r, hr⟩⟩ ↦ by
        ext
        · dsimp
          rw [mul_comm q M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hr, add_zero]
        · dsimp
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      right_inv := fun n ↦ by
        dsimp
        rw [mul_comm, Nat.div_add_mod] }
  have hsum_lhs : Summable fun n : ℕ ↦ Real.exp (-t * (n : ℝ) ^ p) :=
    summable_exp_neg_mul_nat_rpow ht0 hp
  have hsum_q : Summable fun q : ℕ ↦ Real.exp (-(q : ℝ) ^ p) :=
    (summable_exp_neg_mul_nat_rpow zero_lt_one hp).congr fun q ↦ by ring_nf
  have hsum_rhs : Summable fun qr : ℕ × Fin M ↦ Real.exp (-(qr.1 : ℝ) ^ p) := by
    have h := Summable.mul_of_nonneg hsum_q (Summable.of_finite (f := fun _ : Fin M ↦ (1 : ℝ)))
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ zero_le_one)
    exact h.congr fun qr ↦ by simp
  have hpoint : ∀ qr : ℕ × Fin M,
      Real.exp (-t * ((e qr : ℕ) : ℝ) ^ p) ≤ Real.exp (-(qr.1 : ℝ) ^ p) := by
    intro ⟨q, r⟩
    apply Real.exp_le_exp.mpr
    have hle1 : ((q * M : ℕ) : ℝ) ≤ ((q * M + r.1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ _
    have hpow1 : ((q * M : ℕ) : ℝ) ^ p ≤ ((q * M + r.1 : ℕ) : ℝ) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hle1 hp.le
    have hmul_pow : ((q * M : ℕ) : ℝ) ^ p = (q : ℝ) ^ p * (M : ℝ) ^ p := by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg q) (Nat.cast_nonneg M)]
    have hge2 : (q : ℝ) ^ p ≤ t * ((q * M : ℕ) : ℝ) ^ p := by
      rw [hmul_pow]
      have := mul_le_mul_of_nonneg_left htMp (Real.rpow_nonneg (Nat.cast_nonneg q) p)
      linarith
    have hge3 : t * ((q * M : ℕ) : ℝ) ^ p ≤ t * ((q * M + r.1 : ℕ) : ℝ) ^ p :=
      mul_le_mul_of_nonneg_left hpow1 ht0.le
    change -t * ((q * M + r.1 : ℕ) : ℝ) ^ p ≤ -(q : ℝ) ^ p
    linarith
  have htsum_rhs : (∑' qr : ℕ × Fin M, Real.exp (-(qr.1 : ℝ) ^ p)) =
      (M : ℝ) * (∑' q : ℕ, Real.exp (-(q : ℝ) ^ p)) := by
    have h := Summable.tsum_mul_tsum hsum_q (Summable.of_finite (f := fun _ : Fin M ↦ (1 : ℝ)))
      (by simpa using hsum_rhs)
    simp only [mul_one, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    rw [← h, mul_comm]
  calc (∑' n : ℕ, Real.exp (-t * (n : ℝ) ^ p))
      = ∑' qr : ℕ × Fin M, Real.exp (-t * ((e qr : ℕ) : ℝ) ^ p) := (e.tsum_eq _).symm
    _ ≤ ∑' qr : ℕ × Fin M, Real.exp (-(qr.1 : ℝ) ^ p) :=
        (hsum_lhs.comp_injective e.injective).tsum_le_tsum hpoint hsum_rhs
    _ = (M : ℝ) * (∑' q : ℕ, Real.exp (-(q : ℝ) ^ p)) := htsum_rhs
    _ ≤ (2 * x) * (∑' q : ℕ, Real.exp (-(q : ℝ) ^ p)) :=
        mul_le_mul_of_nonneg_right hM_le (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)

private lemma tsum_int_exp_le_two_mul_nat {t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    (∑' h : ℤ, Real.exp (-t * (|(h : ℝ)|) ^ p)) ≤
      2 * (∑' n : ℕ, Real.exp (-t * (n : ℝ) ^ p)) := by
  have h1 := summable_exp_neg_mul_abs_rpow ht hp
  have hnat := summable_exp_neg_mul_nat_rpow ht hp
  have habs_neg : ∀ n : ℕ, |((-((n : ℤ) + 1) : ℤ) : ℝ)| = ((n + 1 : ℕ) : ℝ) := by
    intro n
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
  have heq : (∑' h : ℤ, Real.exp (-t * (|(h : ℝ)|) ^ p)) =
      (∑' n : ℕ, Real.exp (-t * (n : ℝ) ^ p)) +
        (∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ p)) := by
    rw [tsum_of_nat_of_neg_add_one]
    · congr 1
      · refine tsum_congr fun n ↦ ?_
        simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      · refine tsum_congr fun n ↦ ?_
        rw [habs_neg n]
    · exact hnat.congr fun n ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · have hshift : Summable fun n : ℕ ↦ Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ p) :=
        hnat.comp_injective (add_left_injective 1)
      refine hshift.congr fun n ↦ ?_
      rw [habs_neg n]
  rw [heq]
  have hshift_le : (∑' n : ℕ, Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ p)) ≤
      ∑' n : ℕ, Real.exp (-t * (n : ℝ) ^ p) := by
    have hshift : Summable fun n : ℕ ↦ Real.exp (-t * ((n + 1 : ℕ) : ℝ) ^ p) :=
      hnat.comp_injective (add_left_injective 1)
    refine hshift.tsum_le_tsum (fun n ↦ ?_) hnat
    apply Real.exp_le_exp.mpr
    have hle : (n : ℝ) ^ p ≤ ((n + 1 : ℕ) : ℝ) ^ p :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast Nat.le_succ n) hp.le
    nlinarith
  linarith

/-- Dense upper bound (`1 ≤ d ≤ m`). -/
theorem dense_log_lpLatticeCard_upper {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ d m : ℕ, 1 ≤ d → d ≤ m →
      Real.log (lpLatticeCard d (m : ℝ) p) ≤ C * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) := by
  set S : ℝ := ∑' q : ℕ, Real.exp (-(q : ℝ) ^ p)
  have hsum_q : Summable fun q : ℕ ↦ Real.exp (-(q : ℝ) ^ p) :=
    (summable_exp_neg_mul_nat_rpow zero_lt_one hp).congr fun q ↦ by ring_nf
  have hS_ge : 1 ≤ S := by
    calc (1 : ℝ) = Real.exp (-((0 : ℕ) : ℝ) ^ p) := by simp [Real.zero_rpow hp.ne']
      _ ≤ S := hsum_q.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS_ge
  set B : ℝ := Real.exp 1 * (4 * S)
  have hB_pos : 0 < B := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := |Real.log B| / Real.log 2 + 1 / p
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun d m hd hdm ↦ ?_⟩
  have hm1 : 1 ≤ m := le_trans hd hdm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set t : ℝ := (d : ℝ) / (m : ℝ)
  have ht0 : 0 < t := div_pos hd_pos hm_pos
  have ht1 : t ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hdm)
  have hlap := lpLatticeCard_le_laplace (d := d) (R := (m : ℝ)) hp ht0
  have htm : t * (m : ℝ) = (d : ℝ) := div_mul_cancel₀ (d : ℝ) hm_pos.ne'
  have hint_le : (∑' h : ℤ, Real.exp (-t * (|(h : ℝ)|) ^ p)) ≤
      4 * S * ((m : ℝ) / (d : ℝ)) ^ (1 / p) := by
    have h1 := tsum_int_exp_le_two_mul_nat ht0 hp
    have h2 := tsum_exp_neg_mul_nat_rpow_le ht0 ht1 hp
    have htinv : t⁻¹ = (m : ℝ) / (d : ℝ) := inv_div (d : ℝ) (m : ℝ)
    rw [htinv] at h2
    calc (∑' h : ℤ, Real.exp (-t * (|(h : ℝ)|) ^ p))
        ≤ 2 * (∑' n : ℕ, Real.exp (-t * (n : ℝ) ^ p)) := h1
      _ ≤ 2 * (2 * ((m : ℝ) / (d : ℝ)) ^ (1 / p) * S) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 4 * S * ((m : ℝ) / (d : ℝ)) ^ (1 / p) := by ring
  have hcard_le : (lpLatticeCard d (m : ℝ) p : ℝ) ≤
      (B * ((m : ℝ) / (d : ℝ)) ^ (1 / p)) ^ d := by
    calc (lpLatticeCard d (m : ℝ) p : ℝ)
        ≤ Real.exp (t * (m : ℝ)) * (∑' h : ℤ, Real.exp (-t * (|(h : ℝ)|) ^ p)) ^ d := hlap
      _ = (Real.exp 1) ^ d * (∑' h : ℤ, Real.exp (-t * (|(h : ℝ)|) ^ p)) ^ d := by
          rw [htm, ← Real.exp_nat_mul 1 d, mul_one]
      _ ≤ (Real.exp 1) ^ d * (4 * S * ((m : ℝ) / (d : ℝ)) ^ (1 / p)) ^ d :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ (Real.exp_pos _).le) hint_le d)
            (by positivity)
      _ = (B * ((m : ℝ) / (d : ℝ)) ^ (1 / p)) ^ d := by
          rw [← mul_pow]
          congr 1
          simp only [B]; ring
  have hpos_card : (0 : ℝ) < (lpLatticeCard d (m : ℝ) p : ℝ) := by
    have := one_le_lpLatticeCard (d := d) (Nat.cast_nonneg m) hp
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hratio_ge : (2 : ℝ) ≤ 2 * (m : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdm
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log (2 * (m : ℝ) / (d : ℝ)) :=
    Real.log_le_log (by norm_num) hratio_ge
  have hlog_ratio : Real.log ((m : ℝ) / (d : ℝ)) ≤ Real.log (2 * (m : ℝ) / (d : ℝ)) := by
    apply Real.log_le_log (div_pos hm_pos hd_pos)
    have : 0 ≤ (m : ℝ) / (d : ℝ) := by positivity
    linarith [mul_div_assoc (2 : ℝ) (m : ℝ) (d : ℝ)]
  have hB_le : Real.log B ≤ (|Real.log B| / Real.log 2) * Real.log (2 * (m : ℝ) / (d : ℝ)) := by
    calc Real.log B ≤ |Real.log B| := le_abs_self _
      _ = (|Real.log B| / Real.log 2) * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
      _ ≤ (|Real.log B| / Real.log 2) * Real.log (2 * (m : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  calc Real.log (lpLatticeCard d (m : ℝ) p)
      ≤ Real.log ((B * ((m : ℝ) / (d : ℝ)) ^ (1 / p)) ^ d) := Real.log_le_log hpos_card hcard_le
    _ = (d : ℝ) * (Real.log B + (1 / p) * Real.log ((m : ℝ) / (d : ℝ))) := by
        rw [Real.log_pow, Real.log_mul hB_pos.ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
          Real.log_rpow (by positivity)]
    _ ≤ (d : ℝ) * ((|Real.log B| / Real.log 2) * Real.log (2 * (m : ℝ) / (d : ℝ)) +
          (1 / p) * Real.log (2 * (m : ℝ) / (d : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hd_pos.le
        exact add_le_add hB_le (mul_le_mul_of_nonneg_left hlog_ratio (by positivity))
    _ = C * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) := by
        simp only [C]; ring

/-- Sharp two-sided logarithmic bounds for `#{k ∈ ℤ^d | |k|_p^p ≤ m}` for `d, m ≥ 2`. -/
theorem lemma_3_1 {p : ℝ} (hp : 0 < p) :
    ∃ c > 0, ∃ C > 0, ∀ d m : ℕ, 2 ≤ d → 2 ≤ m →
      (d ≤ m → c * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) ≤
          Real.log (lpLatticeCard d (m : ℝ) p) ∧
        Real.log (lpLatticeCard d (m : ℝ) p) ≤
          C * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ))) ∧
      (m ≤ d → c * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) ≤
          Real.log (lpLatticeCard d (m : ℝ) p) ∧
        Real.log (lpLatticeCard d (m : ℝ) p) ≤
          C * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ))) := by
  obtain ⟨c_d, hc_d, hdl⟩ := dense_log_lpLatticeCard_lower hp
  obtain ⟨C_s, hC_s, hsu⟩ := sparse_log_lpLatticeCard_upper hp
  obtain ⟨C_d, hC_d, hdu⟩ := dense_log_lpLatticeCard_upper hp
  refine ⟨min 1 c_d, lt_min zero_lt_one hc_d, max C_s C_d, lt_max_of_lt_left hC_s,
    fun d m hd hm ↦ ⟨fun hdm ↦ ?_, fun hmd ↦ ?_⟩⟩
  · have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) / (d : ℝ)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity : (0 : ℝ) < d)]
      have : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdm
      linarith
    refine ⟨?_, ?_⟩
    · calc min 1 c_d * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ))
          ≤ c_d * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) := by
            gcongr
            exact min_le_right 1 c_d
        _ ≤ Real.log (lpLatticeCard d (m : ℝ) p) := hdl d m (by omega) hdm
    · calc Real.log (lpLatticeCard d (m : ℝ) p)
          ≤ C_d * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) := hdu d m (by omega) hdm
        _ ≤ max C_s C_d * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) := by
            gcongr
            exact le_max_right C_s C_d
  · have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) / (m : ℝ)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity : (0 : ℝ) < m)]
      have : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
      linarith
    refine ⟨?_, ?_⟩
    · calc min 1 c_d * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ))
          ≤ 1 * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) := by
            gcongr
            exact min_le_left 1 c_d
        _ = (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) := by ring
        _ ≤ Real.log (lpLatticeCard d (m : ℝ) p) :=
            sparse_log_lpLatticeCard_lower (by omega) hmd hp
    · calc Real.log (lpLatticeCard d (m : ℝ) p)
          ≤ C_s * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) := hsu d m (by omega) hmd
        _ ≤ max C_s C_d * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) := by
            gcongr
            exact le_max_left C_s C_d

/-! ### Universal upper bounds for real radius `R ≥ 1` -/

/-- Universal bound `log (lpLatticeCard d R p) ≤ C * R * log (2 * d)` for `d ≥ 1`, `R ≥ 1`. -/
theorem exists_const_log_lpLatticeCard_le_mul_log_d {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ R : ℝ, 1 ≤ R →
      Real.log (lpLatticeCard d R p) ≤ C * R * Real.log (2 * (d : ℝ)) := by
  obtain ⟨C_s, hC_s, hsu⟩ := sparse_log_lpLatticeCard_upper hp
  obtain ⟨C_d, hC_d, hdu⟩ := dense_log_lpLatticeCard_upper hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := max (2 * C_s) (4 * C_d / Real.log 2)
  refine ⟨C, lt_max_of_lt_left (by positivity), fun d hd R hR ↦ ?_⟩
  set m : ℕ := ⌈R⌉₊
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := hR.trans (Nat.le_ceil R)
    exact_mod_cast this
  have hm_le : (m : ℝ) ≤ 2 * R := by
    have hlt : (m : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hpos_card : (0 : ℝ) < (lpLatticeCard d R p : ℝ) := by
    have := one_le_lpLatticeCard (d := d) (by linarith : (0 : ℝ) ≤ R) hp
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hmono : Real.log (lpLatticeCard d R p) ≤ Real.log (lpLatticeCard d (m : ℝ) p) :=
    Real.log_le_log hpos_card (Nat.cast_le.mpr (lpLatticeCard_mono hp (Nat.le_ceil R)))
  have hlogd_ge : Real.log 2 ≤ Real.log (2 * (d : ℝ)) := by
    apply Real.log_le_log (by norm_num)
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlogd_nn : 0 ≤ Real.log (2 * (d : ℝ)) := le_trans hlog2.le hlogd_ge
  rcases le_total m d with hmd | hdm
  · have hlog_le : Real.log (2 * (d : ℝ) / (m : ℝ)) ≤ Real.log (2 * (d : ℝ)) := by
      apply Real.log_le_log (by positivity)
      exact div_le_self (by positivity) (by exact_mod_cast hm1)
    calc Real.log (lpLatticeCard d R p)
        ≤ Real.log (lpLatticeCard d (m : ℝ) p) := hmono
      _ ≤ C_s * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) := hsu d m hm1 hmd
      _ ≤ C_s * (2 * R) * Real.log (2 * (d : ℝ)) := by
          have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) / (m : ℝ)) := by
            apply Real.log_nonneg
            rw [one_le_div (by positivity : (0 : ℝ) < m)]
            have : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
            linarith
          calc C_s * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ))
              ≤ C_s * (2 * R) * Real.log (2 * (d : ℝ) / (m : ℝ)) := by gcongr
            _ ≤ C_s * (2 * R) * Real.log (2 * (d : ℝ)) := by gcongr
      _ = (2 * C_s) * R * Real.log (2 * (d : ℝ)) := by ring
      _ ≤ C * R * Real.log (2 * (d : ℝ)) := by
          gcongr
          exact le_max_left _ _
  · have hlog_lin : Real.log (2 * (m : ℝ) / (d : ℝ)) ≤ 2 * (m : ℝ) / (d : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ) / (d : ℝ))
      linarith
    have hmul_le : (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) ≤ 4 * R := by
      calc (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ))
          ≤ (d : ℝ) * (2 * (m : ℝ) / (d : ℝ)) := mul_le_mul_of_nonneg_left hlog_lin (by positivity)
        _ = 2 * (m : ℝ) := mul_div_cancel₀ (2 * (m : ℝ)) (by positivity)
        _ ≤ 4 * R := by linarith
    calc Real.log (lpLatticeCard d R p)
        ≤ Real.log (lpLatticeCard d (m : ℝ) p) := hmono
      _ ≤ C_d * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) := hdu d m hd hdm
      _ = C_d * ((d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ))) := by ring
      _ ≤ C_d * (4 * R) := mul_le_mul_of_nonneg_left hmul_le hC_d.le
      _ = (4 * C_d / Real.log 2) * R * Real.log 2 := by
          field_simp [hlog2.ne']
      _ ≤ (4 * C_d / Real.log 2) * R * Real.log (2 * (d : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hlogd_ge (by positivity)
      _ ≤ C * R * Real.log (2 * (d : ℝ)) := by
          gcongr
          exact le_max_right _ _

/-- Universal bound `log (lpLatticeCard d R p) ≤ C * d * log (2 * max d R)` for `d ≥ 1`, `R ≥ 1`. -/
theorem exists_const_log_lpLatticeCard_le_d_mul_log {p : ℝ} (hp : 0 < p) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d → ∀ R : ℝ, 1 ≤ R →
      Real.log (lpLatticeCard d R p) ≤ C * (d : ℝ) * Real.log (2 * max (d : ℝ) R) := by
  obtain ⟨C_s, hC_s, hsu⟩ := sparse_log_lpLatticeCard_upper hp
  obtain ⟨C_d, hC_d, hdu⟩ := dense_log_lpLatticeCard_upper hp
  set C : ℝ := max C_s (2 * C_d)
  refine ⟨C, lt_max_of_lt_left hC_s, fun d hd R hR ↦ ?_⟩
  set m : ℕ := ⌈R⌉₊
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ (m : ℝ) := hR.trans (Nat.le_ceil R)
    exact_mod_cast this
  have hm_le : (m : ℝ) ≤ 2 * R := by
    have hlt : (m : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hpos_card : (0 : ℝ) < (lpLatticeCard d R p : ℝ) := by
    have := one_le_lpLatticeCard (d := d) (by linarith : (0 : ℝ) ≤ R) hp
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
  have hmono : Real.log (lpLatticeCard d R p) ≤ Real.log (lpLatticeCard d (m : ℝ) p) :=
    Real.log_le_log hpos_card (Nat.cast_le.mpr (lpLatticeCard_mono hp (Nat.le_ceil R)))
  have hmax_ge : (1 : ℝ) ≤ max (d : ℝ) R := le_trans hR (le_max_right _ _)
  have hlog2_le : Real.log 2 ≤ Real.log (2 * max (d : ℝ) R) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 * max (d : ℝ) R) :=
    le_trans (Real.log_pos (by norm_num)).le hlog2_le
  rcases le_total m d with hmd | hdm
  · have hlog_le : Real.log (2 * (d : ℝ) / (m : ℝ)) ≤ Real.log (2 * max (d : ℝ) R) := by
      apply Real.log_le_log (by positivity)
      calc 2 * (d : ℝ) / (m : ℝ) ≤ 2 * (d : ℝ) :=
            div_le_self (by positivity) (by exact_mod_cast hm1)
        _ ≤ 2 * max (d : ℝ) R := by gcongr; exact le_max_left _ _
    have hlog_s_nn : 0 ≤ Real.log (2 * (d : ℝ) / (m : ℝ)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity : (0 : ℝ) < m)]
      have : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
      linarith
    calc Real.log (lpLatticeCard d R p)
        ≤ Real.log (lpLatticeCard d (m : ℝ) p) := hmono
      _ ≤ C_s * (m : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) := hsu d m hm1 hmd
      _ ≤ C_s * (d : ℝ) * Real.log (2 * (d : ℝ) / (m : ℝ)) := by
          gcongr
      _ ≤ C_s * (d : ℝ) * Real.log (2 * max (d : ℝ) R) := by gcongr
      _ ≤ C * (d : ℝ) * Real.log (2 * max (d : ℝ) R) := by
          gcongr
          exact le_max_left _ _
  · have hlog_le : Real.log (2 * (m : ℝ) / (d : ℝ)) ≤ 2 * Real.log (2 * max (d : ℝ) R) := by
      have harg : 2 * (m : ℝ) / (d : ℝ) ≤ 2 * (2 * max (d : ℝ) R) := by
        calc 2 * (m : ℝ) / (d : ℝ) ≤ 2 * (m : ℝ) :=
              div_le_self (by positivity) (by exact_mod_cast hd)
          _ ≤ 2 * (2 * R) := by linarith
          _ ≤ 2 * (2 * max (d : ℝ) R) := by gcongr; exact le_max_right _ _
      calc Real.log (2 * (m : ℝ) / (d : ℝ))
          ≤ Real.log (2 * (2 * max (d : ℝ) R)) := Real.log_le_log (by positivity) harg
        _ = Real.log 2 + Real.log (2 * max (d : ℝ) R) :=
            Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (2 * max (d : ℝ) R) := by linarith
    calc Real.log (lpLatticeCard d R p)
        ≤ Real.log (lpLatticeCard d (m : ℝ) p) := hmono
      _ ≤ C_d * (d : ℝ) * Real.log (2 * (m : ℝ) / (d : ℝ)) := hdu d m hd hdm
      _ ≤ C_d * (d : ℝ) * (2 * Real.log (2 * max (d : ℝ) R)) := by gcongr
      _ = (2 * C_d) * (d : ℝ) * Real.log (2 * max (d : ℝ) R) := by ring
      _ ≤ C * (d : ℝ) * Real.log (2 * max (d : ℝ) R) := by
          gcongr
          exact le_max_right _ _

/-! ### Exact worst-case information complexity characterization -/

/-- Exact worst-case information complexity: for `0 < ε < 1`,
`n^{wor, ★}(ε, d) = #{k ∈ ℤ^d | |k|_p^p < (ln (ε⁻¹) / β)^{p / α}}`. -/
theorem infoComplexity_spectralWorErr_eq_ncard {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    infoComplexity (spectralWorErr α β p) cri ε d =
      lpLatticeCardLt d ((Real.log ε⁻¹ / β) ^ (p / α)) p := by
  set R : ℝ := (Real.log ε⁻¹ / β) ^ (p / α)
  have hlogε : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
  have hlogβ : 0 < Real.log ε⁻¹ / β := div_pos hlogε hβ
  have hset_k : {k : Fin d → ℤ | ε ^ 2 < gevreyWeight α β p k} = lpLatticeBallLt d R p := by
    ext k
    simp only [Set.mem_ofPred_eq, mem_lpLatticeBallLt]
    rw [gevreyWeight_def]
    have h1 : ε ^ 2 < Real.exp (-2 * β * (lpNorm p k) ^ α) ↔
        Real.log (ε ^ 2) < -2 * β * (lpNorm p k) ^ α :=
      (Real.log_lt_iff_lt_exp (pow_pos hε0 2)).symm
    have hlog_sq : Real.log (ε ^ 2) = -2 * Real.log ε⁻¹ := by
      rw [Real.log_pow, Real.log_inv]
      push_cast
      ring
    rw [h1, hlog_sq]
    have h2 : -2 * Real.log ε⁻¹ < -2 * β * (lpNorm p k) ^ α ↔
        (lpNorm p k) ^ α < Real.log ε⁻¹ / β := by
      rw [lt_div_iff₀ hβ]
      constructor <;> intro h <;> linarith
    rw [h2, lpNorm_rpow_eq_lpPowSum_rpow]
    have ha : 0 ≤ lpPowSum p k := lpPowSum_nonneg p k
    constructor
    · intro h
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg ha _) h (div_pos hp hα)
      have hexp : (α / p) * (p / α) = 1 := by field_simp [hα.ne', hp.ne']
      rwa [← Real.rpow_mul ha, hexp, Real.rpow_one] at hpow
    · intro h
      have hpow := Real.rpow_lt_rpow ha h (div_pos hα hp)
      have hexp : (p / α) * (α / p) = 1 := by field_simp [hα.ne', hp.ne']
      rwa [← Real.rpow_mul hlogβ.le, hexp, Real.rpow_one] at hpow
  have hfin : {k : Fin d → ℤ | ε ^ 2 < gevreyWeight α β p k}.Finite := by
    rw [hset_k]
    exact lpLatticeBallLt_finite hp R
  have hlt_set : {n : ℕ | ε ^ 2 < gevreyEig d α β p n} = Set.Iio hfin.toFinset.card := by
    simpa [gevreyEig_def] using
      TauCeti.setOf_lt_decreasingRearrangement (r := gevreyWeight (d := d) α β p)
        (sq_nonneg ε) hfin
  have hcard_eq : hfin.toFinset.card = lpLatticeCardLt d R p := by
    rw [← Set.ncard_eq_toFinset_card _ hfin, hset_k, lpLatticeCardLt_def]
  have hcri : criValue (spectralWorErr α β p 0 d) cri = 1 := by
    rw [spectralWorErr_zero hα hβ.le hp]
    cases cri <;> simp
  have hset_n : {n : ℕ | spectralWorErr α β p n d ≤ ε * criValue (spectralWorErr α β p 0 d) cri} =
      Set.Ici (lpLatticeCardLt d R p) := by
    ext n
    rw [hcri, mul_one, Set.mem_ofPred_eq, Set.mem_Ici, spectralWorErr_def,
      Real.sqrt_le_left hε0.le]
    have hmem : ε ^ 2 < gevreyEig d α β p n ↔ n < lpLatticeCardLt d R p := by
      rw [← hcard_eq]
      exact Set.ext_iff.mp hlt_set n
    constructor
    · intro hle
      by_contra hlt
      push Not at hlt
      exact absurd (hmem.mpr hlt) (not_lt.mpr hle)
    · intro hge
      by_contra hlt
      push Not at hlt
      exact absurd (hmem.mp hlt) (not_lt.mpr hge)
  rw [infoComplexity_def, hset_n]
  exact csInf_Ici

/-- Worst-case information complexity is always at least `1` for `0 < ε < 1`. -/
theorem one_le_infoComplexity_spectralWorErr {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 ≤ infoComplexity (spectralWorErr α β p) cri ε d := by
  rw [infoComplexity_spectralWorErr_eq_ncard hα hβ hp cri hε0 hε1]
  have hlogε : 0 < Real.log ε⁻¹ := Real.log_pos ((one_lt_inv₀ hε0).mpr hε1)
  exact one_le_lpLatticeCardLt (Real.rpow_pos_of_pos (div_pos hlogε hβ) _) hp

end Papers.arxiv_2412_14791
