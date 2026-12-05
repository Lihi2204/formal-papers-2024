module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunjing Shan, Junling Zhou, "$d$-Degree
   Erd\H{o}s-Ko-Rado theorem for finite vector spaces", arXiv:2411.17985 (v1),
   https://arxiv.org/abs/2411.17985v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.JohnsonIncidence

/-!
# Combinatorial and Spectral Estimates for the Huang–Zhang `d ≥ 2` Set Degree Bound

Helper estimates, proved unconditionally under standard Lean axioms, for the proof of the
Huang–Zhang `d ≥ 2` set degree Erdős–Ko–Rado theorem recalled in
`main.tex` (`arXiv:2411.17985v1`, `\ref{dd2}`):

1. Falling factorial arithmetic `hzFall` and binomial ratio identities.
2. Johnson disjointness quadratic form expansion `hz_johnson_disj_quad_expand` and
   inclusion-disjoint spectral contraction `hz_inner_disjOp_inclOp_eq`.
3. Eigenvalue chain `hz_choose_l200` and odd-mode elimination inequality `hz_c3_ineq`.

## Main declarations

- `Papers.arxiv_2411_17985.hzFall`
- `Papers.arxiv_2411_17985.hz_johnson_disj_quad_expand`
- `Papers.arxiv_2411_17985.hz_inner_disjOp_inclOp_eq`
- `Papers.arxiv_2411_17985.hz_choose_l200`
- `Papers.arxiv_2411_17985.hz_c3_ineq`

## Source correspondence

Supporting estimates for `\ref{dd2}` in `main.tex`
(`arXiv:2411.17985v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_17985

open Finset
open scoped RealInnerProductSpace

/-- Falling factorial `(x)_m := x (x - 1) ⋯ (x - m + 1)` in `ℕ`. -/
def hzFall (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (x - m) * hzFall x m

/-- Definitional base equation `hzFall x 0 = 1`. -/
@[simp]
theorem hzFall_zero (x : ℕ) : hzFall x 0 = 1 := rfl

/-- Definitional step equation `hzFall x (m + 1) = (x - m) * hzFall x m`. -/
@[simp]
theorem hzFall_succ (x m : ℕ) : hzFall x (m + 1) = (x - m) * hzFall x m := rfl

private lemma hzChoose_sub_antitone {a b r : ℕ} (hba : b ≤ a) :
    (a - r).choose (b - r) ≤ a.choose b := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases lt_or_ge b (r + 1) with hlt | hle
    · rw [show b - (r + 1) = 0 by omega, Nat.choose_zero_right]; exact Nat.choose_pos hba
    · refine le_trans ?_ ih
      rw [show a - r = (a - (r + 1)) + 1 by omega, show b - r = (b - (r + 1)) + 1 by omega,
        Nat.choose_succ_succ]
      exact Nat.le_add_right _ _

/-- Binomial absorption identity `C(a - 1, b - 1) * a = b * C(a, b)` in `ℝ`. -/
theorem hz_choose_pred_mul_cast {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((a - 1).choose (b - 1) : ℝ) * (a : ℝ) = (b : ℝ) * (a.choose b : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (a - 1) (b - 1)
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb] at h
  exact_mod_cast (by linarith only [h] : (a - 1).choose (b - 1) * a = b * a.choose b)

/-- Binomial step identity `C(a - 1, b) * b = C(a - 1, b - 1) * (a - b)` in `ℝ`. -/
theorem hz_choose_succ_right_cast {a b : ℕ} (hb : 1 ≤ b) (hba : b ≤ a) :
    ((a - 1).choose b : ℝ) * (b : ℝ) = ((a - 1).choose (b - 1) : ℝ) * ((a - b : ℕ) : ℝ) := by
  have h := Nat.choose_succ_right_eq (a - 1) (b - 1)
  rw [Nat.sub_add_cancel hb, show a - 1 - (b - 1) = a - b by omega] at h
  exact_mod_cast h

/-- Binomial absorption identity `C(a - 1, b) * a = C(a, b) * (a - b)` in `ℝ`. -/
theorem hz_choose_pred_mul_sub_cast {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ a) :
    ((a - 1).choose b : ℝ) * (a : ℝ) = (a.choose b : ℝ) * ((a - b : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hba with hba' | hlt
  · rw [hba', Nat.choose_eq_zero_of_lt (by omega : a - 1 < a), Nat.sub_self]; simp
  · have h := Nat.add_one_mul_choose_eq (a - 1) (a - b - 1)
    rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by omega : 1 ≤ a - b),
      Nat.choose_symm hba, show a - b - 1 = a - 1 - b by omega,
      Nat.choose_symm (by omega : b ≤ a - 1)] at h
    exact_mod_cast (by linarith only [h] : (a - 1).choose b * a = a.choose b * (a - b))

private lemma hzSlice_disjoint_card {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ}
    (S : Johnson.Slice α d) :
    #(Finset.univ.filter fun T : Johnson.Slice α d ↦ Disjoint S.1 T.1) =
      (Fintype.card α - d).choose d := by
  have h := Johnson.card_slice_filter_subset (empty_subset (Finset.univ \ S.1)) d
  simp only [card_empty, Nat.zero_le, ↓reduceIte, Nat.sub_zero, empty_subset, true_and,
    card_sdiff_of_subset (subset_univ S.1), card_univ, S.2] at h
  rw [show (Finset.univ.filter fun T : Johnson.Slice α d ↦ Disjoint S.1 T.1) =
      Finset.univ.filter fun T : Johnson.Slice α d ↦ T.1 ⊆ Finset.univ \ S.1 by
    ext T; simp [subset_sdiff, subset_univ, disjoint_comm]]
  exact h

/-- Quadratic expansion of the shifted disjoint-pair sum for
`u = inclOp d k (sliceIndicator k ℱ)`. -/
theorem hz_johnson_disj_quad_expand {α : Type*} [Fintype α] [DecidableEq α]
    {ℱ : Finset (Finset α)} {k d : ℕ} (hsz : (ℱ : Set (Finset α)).Sized k) (M : ℕ) :
    let u := Johnson.inclOp d k (Johnson.sliceIndicator k ℱ)
    ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      (if Disjoint S.1 T.1 then (u S - (M : ℝ)) * (u T - (M : ℝ)) else 0) =
      ⟪u, Johnson.disjOp d d u⟫ -
        2 * (((Fintype.card α - d).choose d : ℕ) : ℝ) * (M : ℝ) * ((k.choose d : ℕ) : ℝ) *
          (#ℱ : ℝ) +
        ((Fintype.card α).choose d : ℝ) * (((Fintype.card α - d).choose d : ℕ) : ℝ) *
          (M : ℝ) ^ 2 := by
  intro u
  have hsum_u : ∑ S : Johnson.Slice α d, u S = (k.choose d : ℝ) * (#ℱ : ℝ) := by
    have h1 : ∑ S : Johnson.Slice α d, u S =
        ∑ S ∈ (Finset.univ : Finset α).powersetCard d, (#(ℱ.starAt S) : ℝ) := by
      refine Finset.sum_bij (fun S _ ↦ S.1)
        (fun S _ ↦ mem_powersetCard.mpr ⟨subset_univ S.1, S.2⟩)
        (fun _ _ _ _ hST ↦ Subtype.ext hST)
        (fun S hS ↦ ⟨⟨S, (mem_powersetCard.mp hS).2⟩, mem_univ _, rfl⟩)
        fun S _ ↦ Johnson.inclOp_sliceIndicator_apply hsz S
    rw [h1]; exact_mod_cast Finset.sum_card_starAt_powersetCard (d := d) hsz
  have hsplit : ∀ S T : Johnson.Slice α d,
      (if Disjoint S.1 T.1 then (u S - (M : ℝ)) * (u T - (M : ℝ)) else 0) =
        (u S * (if Disjoint S.1 T.1 then u T else 0)) -
        (M : ℝ) * (if Disjoint S.1 T.1 then u S else 0) -
        (M : ℝ) * (if Disjoint S.1 T.1 then u T else 0) +
        (M : ℝ) ^ 2 * (if Disjoint S.1 T.1 then (1 : ℝ) else 0) := fun S T ↦ by
    by_cases hd : Disjoint S.1 T.1 <;> simp [hd]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      u S * (if Disjoint S.1 T.1 then u T else 0) = ⟪u, Johnson.disjOp d d u⟫ := by
    rw [Johnson.inner_space_eq]
    exact sum_congr rfl fun S _ ↦ by rw [Johnson.disjOp_apply, ← Finset.mul_sum]
  have hcard1 : ∀ S : Johnson.Slice α d,
      ∑ T : Johnson.Slice α d, (if Disjoint S.1 T.1 then (1 : ℝ) else 0) =
        ((Fintype.card α - d).choose d : ℝ) := fun S ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hzSlice_disjoint_card S
  have ht2 : ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      (M : ℝ) * (if Disjoint S.1 T.1 then u S else 0) =
      ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) * ((k.choose d : ℝ) * (#ℱ : ℝ)) := by
    have hrow : ∀ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
        (M : ℝ) * (if Disjoint S.1 T.1 then u S else 0) =
        ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) * u S := fun S ↦ by
      calc ∑ T : Johnson.Slice α d, (M : ℝ) * (if Disjoint S.1 T.1 then u S else 0)
          = (M : ℝ) * u S *
              ∑ T : Johnson.Slice α d, (if Disjoint S.1 T.1 then (1 : ℝ) else 0) :=
            by rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        _ = ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) * u S := by rw [hcard1 S]; ring
    rw [sum_congr rfl fun S _ ↦ hrow S, ← Finset.mul_sum, hsum_u]
  have ht3 : ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      (M : ℝ) * (if Disjoint S.1 T.1 then u T else 0) =
      ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) * ((k.choose d : ℝ) * (#ℱ : ℝ)) := by
    rw [Finset.sum_comm]
    simp_rw [fun T S : Johnson.Slice α d ↦ disjoint_comm (a := S.1) (b := T.1)]
    exact ht2
  have ht4 : ∑ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
      (M : ℝ) ^ 2 * (if Disjoint S.1 T.1 then (1 : ℝ) else 0) =
      ((Fintype.card α).choose d : ℝ) * ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) ^ 2 := by
    have hrow : ∀ S : Johnson.Slice α d, ∑ T : Johnson.Slice α d,
        (M : ℝ) ^ 2 * (if Disjoint S.1 T.1 then (1 : ℝ) else 0) =
        ((Fintype.card α - d).choose d : ℝ) * (M : ℝ) ^ 2 := fun S ↦ by
      rw [← Finset.mul_sum, hcard1 S]; ring
    rw [sum_congr rfl fun S _ ↦ hrow S, Finset.sum_const, Finset.card_univ, Johnson.card_slice,
      nsmul_eq_mul]
    ring
  rw [ht1, ht2, ht3, ht4]; ring

/-- Positivity of `hzFall x m` when `m ≤ x`. -/
theorem hzFall_pos {x m : ℕ} (hm : m ≤ x) : 0 < hzFall x m := by
  induction m with
  | zero => simp
  | succ m ih => exact Nat.mul_pos (by omega) (ih (by omega))

/-- Left monotonicity of `hzFall`. -/
theorem hzFall_le_hzFall {x y m : ℕ} (hxy : x ≤ y) : hzFall x m ≤ hzFall y m := by
  induction m with
  | zero => simp
  | succ m ih => exact Nat.mul_le_mul (by omega) ih

/-- Strict left monotonicity of `hzFall` when `1 ≤ m ≤ x < y`. -/
theorem hzFall_lt_hzFall {x y m : ℕ} (hm : 1 ≤ m) (hmx : m ≤ x) (hxy : x < y) :
    hzFall x m < hzFall y m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with hm0 | hm1
    · subst hm0; simp; omega
    · exact Nat.mul_lt_mul_of_le_of_lt' (by omega) (ih hm1 (by omega)) (by omega)

private lemma hzFall_succ_left (x m : ℕ) : hzFall (x + 1) (m + 1) = (x + 1) * hzFall x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    change (x + 1 - (m + 1)) * hzFall (x + 1) (m + 1) = (x + 1) * ((x - m) * hzFall x m)
    rw [ih, show x + 1 - (m + 1) = x - m by omega]; ring

private lemma hzFall_eq_div_factorial {x m : ℕ} (hm : m ≤ x) :
    (hzFall x m : ℝ) = (x.factorial : ℝ) / ((x - m).factorial : ℝ) := by
  induction m with
  | zero => simp only [hzFall_zero, Nat.cast_one, Nat.sub_zero]; rw [div_self (by positivity)]
  | succ m ih =>
    have hstep : (hzFall x (m + 1) : ℝ) = ((x - m : ℕ) : ℝ) * (hzFall x m : ℝ) := by
      rw [hzFall_succ, Nat.cast_mul]
    have hfac : ((x - m).factorial : ℝ) = ((x - m : ℕ) : ℝ) * ((x - (m + 1)).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega : x - m ≠ 0)).symm
    have hxm : ((x - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : x - m ≠ 0)
    rw [hstep, ih (by omega), hfac]; field_simp [hxm]

/-- Ratio of `C(a - i, b - i)` to `C(a - 1, b - 1)` in terms of `hzFall`. -/
theorem hz_choose_sub_ratio_eq_fall {a b i : ℕ} (hi : 1 ≤ i) (hib : i ≤ b) (hba : b ≤ a) :
    ((a - i).choose (b - i) : ℝ) / ((a - 1).choose (b - 1) : ℝ) =
      (hzFall (b - 1) (i - 1) : ℝ) / (hzFall (a - 1) (i - 1) : ℝ) := by
  rw [Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
    hzFall_eq_div_factorial (by omega), hzFall_eq_div_factorial (by omega),
    show a - i - (b - i) = a - b by omega, show a - 1 - (b - 1) = a - b by omega,
    show b - 1 - (i - 1) = b - i by omega, show a - 1 - (i - 1) = a - i by omega]
  field_simp

/-- Ratio of `C(n - d - i, k - d)` to `C(n - d - 1, k - d)` in terms of `hzFall`. -/
theorem hz_choose_sub_fixed_ratio_eq_fall {n k d i : ℕ} (hi : 1 ≤ i) (hid : i ≤ d)
    (hdk : d < k) (hkn : k + d ≤ n) :
    ((n - d - i).choose (k - d) : ℝ) / ((n - d - 1).choose (k - d) : ℝ) =
      (hzFall (n - k - 1) (i - 1) : ℝ) / (hzFall (n - d - 1) (i - 1) : ℝ) := by
  rw [Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
    hzFall_eq_div_factorial (by omega), hzFall_eq_div_factorial (by omega),
    show n - d - i - (k - d) = n - k - i by omega,
    show n - d - 1 - (k - d) = n - k - 1 by omega,
    show n - k - 1 - (i - 1) = n - k - i by omega,
    show n - d - 1 - (i - 1) = n - d - i by omega]
  field_simp

/-- Ratio of `C(n - k - i, k - i)` to `C(n - k, k)` in terms of `hzFall`. -/
theorem hz_choose_sub_top_ratio_eq_fall {n k i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k)
    (hk2 : 2 * k ≤ n) :
    ((n - k - i).choose (k - i) : ℝ) / ((n - k).choose k : ℝ) =
      ((k : ℝ) / ((n - k : ℕ) : ℝ)) *
        ((hzFall (k - 1) (i - 1) : ℝ) / (hzFall (n - k - 1) (i - 1) : ℝ)) := by
  rw [Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
    hzFall_eq_div_factorial (by omega), hzFall_eq_div_factorial (by omega),
    show n - k - i - (k - i) = n - 2 * k by omega, show n - k - k = n - 2 * k by omega,
    show k - 1 - (i - 1) = k - i by omega, show n - k - 1 - (i - 1) = n - k - i by omega]
  have hkf : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
  have hnkf : ((n - k).factorial : ℝ) = ((n - k : ℕ) : ℝ) * ((n - k - 1).factorial : ℝ) := by
    exact_mod_cast (Nat.mul_factorial_pred (by omega : n - k ≠ 0)).symm
  rw [hkf, hnkf]; field_simp

private lemma choose_e11 {n k d r : ℕ} (hrd : r ≤ d) (hdk : d < k) (hk2 : 2 * k ≤ n) :
    ∑ i ∈ Ico r (d + 1), (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 *
        ((k - r).choose (k - i) : ℝ) * ((n - i - r).choose (k - i) : ℝ) =
      (-1 : ℝ) ^ r * ((k - r).choose (d - r) : ℝ) * ((n - d - r).choose (d - r) : ℝ) *
        ((n - d - r).choose (k - d) : ℝ) := by
  have hterm : ∀ i ∈ Ico r (d + 1),
      (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 *
        ((k - r).choose (k - i) : ℝ) * ((n - i - r).choose (k - i) : ℝ) =
      (-1 : ℝ) ^ r * ((k - r).choose (d - r) : ℝ) * ((n - d - r).choose (k - d) : ℝ) *
        ((-1 : ℝ) ^ (i - r) * ((n - i - r).choose (d - i) : ℝ) *
          ((d - r).choose (i - r) : ℝ)) := fun i hi ↦ by
    have hri : r ≤ i := (mem_Ico.mp hi).1
    have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_Ico.mp hi).2
    rw [Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
      Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
      Johnson.choose_cast_eq_div (by omega), Johnson.choose_cast_eq_div (by omega),
      Johnson.choose_cast_eq_div (by omega),
      show k - i - (d - i) = k - d by omega, show k - r - (k - i) = i - r by omega,
      show n - i - r - (k - i) = n - k - r by omega, show k - r - (d - r) = k - d by omega,
      show n - d - r - (k - d) = n - k - r by omega, show n - i - r - (d - i) = n - d - r by omega,
      show d - r - (i - r) = d - i by omega,
      show (-1 : ℝ) ^ i = (-1 : ℝ) ^ r * (-1 : ℝ) ^ (i - r) by
        rw [← pow_add, Nat.add_sub_of_le hri]]
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  have hvan : ∑ i ∈ Ico r (d + 1), (-1 : ℝ) ^ (i - r) *
      ((n - i - r).choose (d - i) : ℝ) * ((d - r).choose (i - r) : ℝ) =
      ((n - d - r).choose (d - r) : ℝ) := by
    rw [sum_Ico_eq_sum_range, show d + 1 - r = (d - r) + 1 by omega]
    have hcast : ∀ s ∈ range ((d - r) + 1),
        (-1 : ℝ) ^ (r + s - r) * ((n - (r + s) - r).choose (d - (r + s)) : ℝ) *
          ((d - r).choose (r + s - r) : ℝ) =
        ((-1 : ℤ) ^ s * (((n - d - r) + (d - r) - s).choose ((d - r) - s) : ℤ) *
          ((d - r).choose s : ℤ) : ℝ) := fun s hs ↦ by
      have hsle : s ≤ d - r := Nat.lt_succ_iff.mp (mem_range.mp hs)
      rw [show r + s - r = s by omega, show n - (r + s) - r = (n - d - r) + (d - r) - s by omega,
        show d - (r + s) = (d - r) - s by omega]
      push_cast; rfl
    rw [sum_congr rfl hcast]
    have hev := Johnson.altVandermonde_eval (n - d - r) (d - r) (d - r)
    rw [ite_eq_right (by omega : ¬ n - d - r < d - r),
      Nat.sub_add_cancel (by omega : d - r ≤ n - d - r)] at hev
    have hevR : ((Johnson.altVandermonde (n - d - r) (d - r) (d - r) : ℤ) : ℝ) =
        ((n - d - r).choose (d - r) : ℝ) := by exact_mod_cast hev
    rw [← hevR, Johnson.altVandermonde_def]; push_cast; rfl
  rw [hvan]; ring

/-- Spectral contraction identity for
`⟪Johnson.inclOp d k h, Johnson.disjOp d d (Johnson.inclOp d k h)⟫`. -/
theorem hz_inner_disjOp_inclOp_eq {α : Type*} [Fintype α] [DecidableEq α] {k d : ℕ}
    (h : Johnson.Space α k) (hdk : d < k) (hk2 : 2 * k ≤ Fintype.card α) :
    ⟪Johnson.inclOp d k h, Johnson.disjOp d d (Johnson.inclOp d k h)⟫ =
      ∑ r ∈ range (d + 1), (-1 : ℝ) ^ r * ((k - r).choose (d - r) : ℝ) *
        ((Fintype.card α - d - r).choose (d - r) : ℝ) *
        ((Fintype.card α - d - r).choose (k - d) : ℝ) *
        ‖Johnson.harmonicProj k r h‖ ^ 2 := by
  rw [Johnson.inner_disjOp_self_eq_sum_norm_sq_inclOp]
  have hterm : ∀ i ∈ range (d + 1),
      (-1 : ℝ) ^ i * ‖Johnson.inclOp i d (Johnson.inclOp d k h)‖ ^ 2 =
      ∑ r ∈ range (d + 1), if r ≤ i then
        (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 *
          ((k - r).choose (k - i) : ℝ) * ((Fintype.card α - i - r).choose (k - i) : ℝ) *
          ‖Johnson.harmonicProj k r h‖ ^ 2 else 0 := fun i hi ↦ by
    have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Johnson.inclOp_comp_inclOp hid, norm_smul, Real.norm_eq_abs, Nat.abs_cast, mul_pow,
      Johnson.norm_sq_inclOp_eq_sum_harmonicProj hk2 (by omega : i ≤ k) h, mul_sum, mul_sum]
    have hs : (∑ r ∈ range (i + 1), (-1 : ℝ) ^ i * (((k - i).choose (d - i) : ℝ) ^ 2 *
          (((k - r).choose (k - i) : ℝ) * ((Fintype.card α - i - r).choose (k - i) : ℝ) *
            ‖Johnson.harmonicProj k r h‖ ^ 2))) =
        ∑ r ∈ range (i + 1), if r ≤ i then
          (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 * ((k - r).choose (k - i) : ℝ) *
            ((Fintype.card α - i - r).choose (k - i) : ℝ) * ‖Johnson.harmonicProj k r h‖ ^ 2
        else 0 := by
      refine sum_congr rfl fun r hr ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hr))]; ring
    rw [hs]
    exact sum_subset (range_mono (Nat.succ_le_succ hid)) fun r hr hri ↦ by
      simp only [mem_range] at hr hri; rw [ite_eq_right (by omega : ¬ r ≤ i)]
  rw [sum_congr rfl hterm, sum_comm]
  refine sum_congr rfl fun r hr ↦ ?_
  have hrd : r ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hr)
  rw [← sum_filter, show (range (d + 1)).filter (r ≤ ·) = Ico r (d + 1) by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega]
  have hfac : ∀ i ∈ Ico r (d + 1),
      (-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 *
        ((k - r).choose (k - i) : ℝ) * ((Fintype.card α - i - r).choose (k - i) : ℝ) *
        ‖Johnson.harmonicProj k r h‖ ^ 2 =
      ((-1 : ℝ) ^ i * ((k - i).choose (d - i) : ℝ) ^ 2 *
        ((k - r).choose (k - i) : ℝ) * ((Fintype.card α - i - r).choose (k - i) : ℝ)) *
        ‖Johnson.harmonicProj k r h‖ ^ 2 := fun _ _ ↦ rfl
  rw [sum_congr rfl hfac, ← sum_mul, choose_e11 hrd hdk hk2]

/-- Binomial eigenvalue tail bound for Huang–Zhang `d ≥ 2`. -/
theorem hz_choose_l200 {n k d i : ℕ} (hdk : d < k) (hk2 : 2 * k + 1 ≤ n)
    (hdi : d + 1 ≤ i) (hik : i ≤ k) :
    ((n - k - i).choose (k - i) : ℝ) ≤ ((n - k - d - 1).choose (k - d - 1) : ℝ) ∧
      ((n - k - d - 1).choose (k - d - 1) : ℝ) ≤
        ((k - d : ℕ) : ℝ) / ((n - k : ℕ) : ℝ) * ((n - k).choose k : ℝ) := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast (by
      rw [show n - k - i = (n - k - d - 1) - (i - (d + 1)) by omega,
        show k - i = (k - d - 1) - (i - (d + 1)) by omega]
      exact hzChoose_sub_antitone (by omega : k - d - 1 ≤ n - k - d - 1))
  · have hnat : ∀ j : ℕ, j < k →
        (n - k) * (n - k - j - 1).choose (k - j - 1) ≤ (k - j) * (n - k).choose k := by
      intro j
      induction j with
      | zero =>
        intro _; have h := Nat.add_one_mul_choose_eq (n - k - 1) (k - 1)
        rw [show n - k - 1 + 1 = n - k by omega, show k - 1 + 1 = k by omega] at h
        rw [Nat.sub_zero, Nat.sub_zero, h, mul_comm]
      | succ j ih =>
        intro hj
        have hstep := Nat.add_one_mul_choose_eq (n - k - j - 2) (k - j - 2)
        rw [show n - k - j - 2 + 1 = n - k - j - 1 by omega,
          show k - j - 2 + 1 = k - j - 1 by omega] at hstep
        have hle1 : (k - j) * (n - k - (j + 1) - 1).choose (k - (j + 1) - 1) ≤
            (k - (j + 1)) * (n - k - j - 1).choose (k - j - 1) := by
          rw [show n - k - (j + 1) - 1 = n - k - j - 2 by omega,
            show k - (j + 1) - 1 = k - j - 2 by omega,
            show k - (j + 1) = k - j - 1 by omega]
          exact (Nat.mul_le_mul_right _ (by omega : k - j ≤ n - k - j - 1)).trans_eq
            (by linarith only [hstep])
        have hmul1 : (k - j) * ((n - k) * (n - k - (j + 1) - 1).choose (k - (j + 1) - 1)) ≤
            (k - (j + 1)) * ((k - j) * (n - k).choose k) := by
          calc (k - j) * ((n - k) * (n - k - (j + 1) - 1).choose (k - (j + 1) - 1))
              = (n - k) * ((k - j) * (n - k - (j + 1) - 1).choose (k - (j + 1) - 1)) := by ring
            _ ≤ (n - k) * ((k - (j + 1)) * (n - k - j - 1).choose (k - j - 1)) :=
                Nat.mul_le_mul_left _ hle1
            _ = (k - (j + 1)) * ((n - k) * (n - k - j - 1).choose (k - j - 1)) := by ring
            _ ≤ (k - (j + 1)) * ((k - j) * (n - k).choose k) :=
                Nat.mul_le_mul_left _ (ih (by omega))
        exact Nat.le_of_mul_le_mul_left (by linarith only [hmul1]) (by omega : 0 < k - j)
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    rw [mul_comm (_ / _), ← mul_div_assoc, le_div_iff₀ hnk_pos, mul_comm]
    exact_mod_cast (hnat d hdk).trans_eq (mul_comm _ _)

private lemma poly_hz_base (r t m : ℕ) :
    let R := (r : ℝ); let T := (t : ℝ); let M := (m : ℝ)
    let d := R + 3; let k := R + T + 4; let n := 4 * R + 2 * T + M + 11
    let u := n - k - 1; let v := n - d - 1; let pk := (k - 1) * (k - 2); let pd := (d - 1) * (d - 2)
    d * (pk + pd) * ((k + d - 3) * u * (u - 1) + pk * (u + v - 1)) <
      (n - 2 * k) * (n - 3) * pk * v * (v - 1) := by
  intro R T M d k n u v pk pd
  have hr : 0 ≤ R := Nat.cast_nonneg r
  have ht : 0 ≤ T := Nat.cast_nonneg t
  have hm : 0 ≤ M := Nat.cast_nonneg m
  have hdiff : (n - 2 * k) * (n - 3) * pk * v * (v - 1) -
      d * (pk + pd) * ((k + d - 3) * u * (u - 1) + pk * (u + v - 1)) =
      1440 + 3768 * T + 3036 * T ^ 2 + 1098 * T ^ 3 + 186 * T ^ 4 + 12 * T ^ 5 + 4656 * R +
      10616 * R * T + 7170 * R * T ^ 2 + 2092 * R * T ^ 3 + 270 * R * T ^ 4 + 12 * R * T ^ 5 +
      6072 * R ^ 2 + 11494 * R ^ 2 * T + 6002 * R ^ 2 * T ^ 2 + 1218 * R ^ 2 * T ^ 3 +
      84 * R ^ 2 * T ^ 4 + 4116 * R ^ 3 + 6040 * R ^ 3 * T + 2148 * R ^ 3 * T ^ 2 +
      224 * R ^ 3 * T ^ 3 + 1536 * R ^ 4 + 1550 * R ^ 4 * T + 280 * R ^ 4 * T ^ 2 +
      300 * R ^ 5 + 156 * R ^ 5 * T + 24 * R ^ 6 + 3300 * M + 5598 * T * M +
      3515 * T ^ 2 * M + 1045 * T ^ 3 * M + 148 * T ^ 4 * M + 8 * T ^ 5 * M + 7868 * R * M +
      10889 * R * T * M + 5210 * R * T ^ 2 * M + 1051 * R * T ^ 3 * M + 76 * R * T ^ 4 * M +
      7437 * R ^ 2 * M + 7861 * R ^ 2 * T * M + 2541 * R ^ 2 * T ^ 2 * M +
      260 * R ^ 2 * T ^ 3 * M + 3482 * R ^ 3 * M + 2496 * R ^ 3 * T * M +
      408 * R ^ 3 * T ^ 2 * M + 807 * R ^ 4 * M + 294 * R ^ 4 * T * M + 74 * R ^ 5 * M +
      1158 * M ^ 2 + 1573 * T * M ^ 2 + 764 * T ^ 2 * M ^ 2 + 159 * T ^ 3 * M ^ 2 +
      12 * T ^ 4 * M ^ 2 + 2135 * R * M ^ 2 + 2189 * R * T * M ^ 2 + 714 * R * T ^ 2 * M ^ 2 +
      75 * R * T ^ 3 * M ^ 2 + 1462 * R ^ 2 * M ^ 2 + 1005 * R ^ 2 * T * M ^ 2 +
      165 * R ^ 2 * T ^ 2 * M ^ 2 + 440 * R ^ 3 * M ^ 2 + 152 * R ^ 3 * T * M ^ 2 +
      49 * R ^ 4 * M ^ 2 + 144 * M ^ 3 + 156 * T * M ^ 3 + 54 * T ^ 2 * M ^ 3 +
      6 * T ^ 3 * M ^ 3 + 192 * R * M ^ 3 + 138 * R * T * M ^ 3 + 24 * R * T ^ 2 * M ^ 3 +
      84 * R ^ 2 * M ^ 3 + 30 * R ^ 2 * T * M ^ 3 + 12 * R ^ 3 * M ^ 3 + 6 * M ^ 4 +
      5 * T * M ^ 4 + T ^ 2 * M ^ 4 + 5 * R * M ^ 4 + 2 * R * T * M ^ 4 + R ^ 2 * M ^ 4 := by
    dsimp only [R, T, M, d, k, n, u, v, pk, pd]; ring
  have hpos : 0 < (n - 2 * k) * (n - 3) * pk * v * (v - 1) -
      d * (pk + pd) * ((k + d - 3) * u * (u - 1) + pk * (u + v - 1)) := by
    rw [hdiff]; positivity
  linarith only [hpos]

private lemma fall_ratio_step_diff {x y j : ℕ} (hj : 1 ≤ j) (hxy : x ≤ y) (hjm : j ≤ x) :
    (hzFall x (j - 1) : ℝ) / (hzFall y (j - 1) : ℝ) - (hzFall x j : ℝ) / (hzFall y j : ℝ) =
      ((y - x : ℕ) : ℝ) * ((hzFall x (j - 1) : ℝ) / (hzFall y j : ℝ)) := by
  have hx : (hzFall x j : ℝ) = ((x - (j - 1) : ℕ) : ℝ) * (hzFall x (j - 1) : ℝ) := by
    have : hzFall x ((j - 1) + 1) = (x - (j - 1)) * hzFall x (j - 1) := rfl
    rw [show (j - 1) + 1 = j by omega] at this; exact_mod_cast this
  have hy : (hzFall y j : ℝ) = ((y - (j - 1) : ℕ) : ℝ) * (hzFall y (j - 1) : ℝ) := by
    have : hzFall y ((j - 1) + 1) = (y - (j - 1)) * hzFall y (j - 1) := rfl
    rw [show (j - 1) + 1 = j by omega] at this; exact_mod_cast this
  have hyj_pos : ((y - (j - 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : y - (j - 1) ≠ 0)
  have hfy_pos : (hzFall y (j - 1) : ℝ) ≠ 0 := by
    exact_mod_cast (hzFall_pos (by omega : j - 1 ≤ y)).ne'
  have hsub : ((y - (j - 1) : ℕ) : ℝ) = ((x - (j - 1) : ℕ) : ℝ) + ((y - x : ℕ) : ℝ) := by
    exact_mod_cast (by omega : y - (j - 1) = (x - (j - 1)) + (y - x))
  rw [hx, hy]; field_simp [hyj_pos, hfy_pos]; rw [hsub]; ring

private lemma fall_step_div {x y j : ℕ} (hj : 1 ≤ j) :
    (hzFall x j : ℝ) / (hzFall y j : ℝ) =
      ((x - (j - 1) : ℕ) : ℝ) / ((y - (j - 1) : ℕ) : ℝ) *
        ((hzFall x (j - 1) : ℝ) / (hzFall y (j - 1) : ℝ)) := by
  have hx : hzFall x j = (x - (j - 1)) * hzFall x (j - 1) := by
    (conv_lhs => rw [show j = (j - 1) + 1 by omega]); rfl
  have hy : hzFall y j = (y - (j - 1)) * hzFall y (j - 1) := by
    (conv_lhs => rw [show j = (j - 1) + 1 by omega]); rfl
  rw [hx, hy, Nat.cast_mul, Nat.cast_mul]; ring

/-- Odd-index ratio elimination inequality for Huang–Zhang `d ≥ 2`. -/
theorem hz_c3_ineq {n k d i : ℕ} (hi : 3 ≤ i) (hid : i ≤ d) (hdk : d < k)
    (hkn : 2 * k + 2 * d - 3 ≤ n) :
    let alpha : ℕ → ℝ := fun j ↦ (hzFall (k - 1) (j - 1) : ℝ) / (hzFall (n - k - 1) (j - 1) : ℝ)
    let beta : ℕ → ℝ := fun j ↦ (hzFall (d - 1) (j - 1) : ℝ) / (hzFall (n - d - 1) (j - 1) : ℝ)
    (k : ℝ) * alpha i - (d : ℝ) * (beta i ^ 2 / alpha i) < (k : ℝ) - (d : ℝ) := by
  intro alpha beta
  have hd3 : 3 ≤ d := hi.trans hid
  have hba_lt : ∀ j, 3 ≤ j → j ≤ d → 0 < beta j ∧ beta j < alpha j ∧ 0 < alpha j :=
    fun j hj3 hjd ↦ by
      have hfk : 0 < hzFall (k - 1) (j - 1) := hzFall_pos (by omega)
      have hfd : 0 < hzFall (d - 1) (j - 1) := hzFall_pos (by omega)
      have hfnk : 0 < hzFall (n - k - 1) (j - 1) := hzFall_pos (by omega)
      have hfnd : 0 < hzFall (n - d - 1) (j - 1) := hzFall_pos (by omega)
      refine ⟨div_pos (by exact_mod_cast hfd) (by exact_mod_cast hfnd), ?_,
        div_pos (by exact_mod_cast hfk) (by exact_mod_cast hfnk)⟩
      rw [div_lt_div_iff₀ (by exact_mod_cast hfnd) (by exact_mod_cast hfnk)]
      exact_mod_cast Nat.mul_lt_mul_of_lt_of_lt
        (hzFall_lt_hzFall (by omega : 1 ≤ j - 1) (by omega) (by omega : d - 1 < k - 1))
        (hzFall_lt_hzFall (by omega : 1 ≤ j - 1) (by omega) (by omega : n - k - 1 < n - d - 1))
  have hmono : ∀ m : ℕ, 3 + m ≤ d →
      (k : ℝ) * alpha (3 + m) - (d : ℝ) * (beta (3 + m) ^ 2 / alpha (3 + m)) ≤
        (k : ℝ) * alpha 3 - (d : ℝ) * (beta 3 ^ 2 / alpha 3) := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm; refine le_trans ?_ (ih (by omega))
      set j := 3 + m
      obtain ⟨hbj_pos, hbj_lt, haj_pos⟩ := hba_lt j (by omega) (by omega)
      obtain ⟨_, _, haj1_pos⟩ := hba_lt (j + 1) (by omega) hm
      have hstep_a : alpha (j + 1) = ((k - j : ℕ) : ℝ) / ((n - k - j : ℕ) : ℝ) * alpha j := by
        simpa only [alpha, Nat.add_sub_cancel, show k - 1 - (j - 1) = k - j by omega,
          show n - k - 1 - (j - 1) = n - k - j by omega] using
          fall_step_div (x := k - 1) (y := n - k - 1) (j := j) (by omega)
      have hstep_b : beta (j + 1) = ((d - j : ℕ) : ℝ) / ((n - d - j : ℕ) : ℝ) * beta j := by
        simpa only [beta, Nat.add_sub_cancel, show d - 1 - (j - 1) = d - j by omega,
          show n - d - 1 - (j - 1) = n - d - j by omega] using
          fall_step_div (x := d - 1) (y := n - d - 1) (j := j) (by omega)
      have ha_lt : alpha (j + 1) < alpha j := by
        rw [hstep_a]
        have hfrac : ((k - j : ℕ) : ℝ) / ((n - k - j : ℕ) : ℝ) < 1 := by
          rw [div_lt_one (by exact_mod_cast (by omega : 0 < n - k - j))]
          exact_mod_cast (by omega : k - j < n - k - j)
        nlinarith only [hfrac, haj_pos]
      have hratio_lt : beta (j + 1) / alpha (j + 1) < beta j / alpha j := by
        have hfrac : (((d - j : ℕ) : ℝ) * ((n - k - j : ℕ) : ℝ)) /
            (((k - j : ℕ) : ℝ) * ((n - d - j : ℕ) : ℝ)) < 1 := by
          rw [div_lt_one (mul_pos (by exact_mod_cast (by omega : 0 < k - j))
            (by exact_mod_cast (by omega : 0 < n - d - j)))]
          exact_mod_cast (by nlinarith only [show d - j < k - j by omega,
            show n - k - j < n - d - j by omega, show 0 < k - j by omega,
            show 0 < n - k - j by omega] : (d - j) * (n - k - j) < (k - j) * (n - d - j))
        have hdiv : beta (j + 1) / alpha (j + 1) =
            ((((d - j : ℕ) : ℝ) * ((n - k - j : ℕ) : ℝ)) /
              (((k - j : ℕ) : ℝ) * ((n - d - j : ℕ) : ℝ))) * (beta j / alpha j) := by
          rw [hstep_a, hstep_b]
          have hk0 : ((k - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k - j ≠ 0)
          have hnk0 : ((n - k - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - k - j ≠ 0)
          have hnd0 : ((n - d - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - d - j ≠ 0)
          field_simp [hk0, hnk0, hnd0, haj_pos.ne']
        rw [hdiv]; exact mul_lt_of_lt_one_left (div_pos hbj_pos haj_pos) hfrac
      have hdiff_lt : beta j - beta (j + 1) < alpha j - alpha (j + 1) := by
        have hda : alpha j - alpha (j + 1) = ((n - 2 * k : ℕ) : ℝ) *
            ((hzFall (k - 1) (j - 1) : ℝ) / (hzFall (n - k - 1) j : ℝ)) := by
          simpa only [alpha, Nat.add_sub_cancel, show (n - k - 1) - (k - 1) = n - 2 * k by omega]
            using fall_ratio_step_diff (by omega : 1 ≤ j) (by omega : k - 1 ≤ n - k - 1)
              (by omega : j ≤ k - 1)
        have hdb : beta j - beta (j + 1) = ((n - 2 * d : ℕ) : ℝ) *
            ((hzFall (d - 1) (j - 1) : ℝ) / (hzFall (n - d - 1) j : ℝ)) := by
          simpa only [beta, Nat.add_sub_cancel, show (n - d - 1) - (d - 1) = n - 2 * d by omega]
            using fall_ratio_step_diff (by omega : 1 ≤ j) (by omega : d - 1 ≤ n - d - 1)
              (by omega : j ≤ d - 1)
        rw [hda, hdb, mul_div_assoc', mul_div_assoc',
          div_lt_div_iff₀ (by exact_mod_cast hzFall_pos (by omega : j ≤ n - d - 1))
            (by exact_mod_cast hzFall_pos (by omega : j ≤ n - k - 1))]
        have hquad_lt : (n - 2 * d) * (d - 1) * (d - 2) < (n - 2 * k) * (k - 1) * (k - 2) := by
          set rr := d - 3; set tt := k - d - 1; set mm := n - (2 * k + 2 * d - 3)
          have hnk_cast : ((n - 2 * k : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hnd_cast : ((n - 2 * d : ℕ) : ℝ) = (n : ℝ) - 2 * (d : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hd1_cast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hd2_cast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hpoly : ((n - 2 * k : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) -
              ((n - 2 * d : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ) =
              ((tt : ℝ) + 1) * (2 * (rr : ℝ) ^ 2 + 8 * (rr : ℝ) + 8 +
                (2 * (rr : ℝ) + 3) * (tt : ℝ) +
                (mm : ℝ) * (2 * (rr : ℝ) + (tt : ℝ) + 4)) := by
            rw [hnk_cast, hnd_cast, hk1_cast, hk2_cast, hd1_cast, hd2_cast,
              show (d : ℝ) = (rr : ℝ) + 3 by exact_mod_cast (by omega : d = rr + 3),
              show (k : ℝ) = (rr : ℝ) + (tt : ℝ) + 4 by exact_mod_cast (by omega : k = rr + tt + 4),
              show (n : ℝ) = 4 * (rr : ℝ) + 2 * (tt : ℝ) + (mm : ℝ) + 11 by
                exact_mod_cast (by omega : n = 4 * rr + 2 * tt + mm + 11)]
            ring
          exact_mod_cast sub_pos.mp (by rw [hpoly]; positivity :
            (0 : ℝ) < ((n - 2 * k : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) -
              ((n - 2 * d : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * ((d - 2 : ℕ) : ℝ))
        have hf_split : ∀ x, 3 ≤ x →
            hzFall (x - 1) (j - 1) = (x - 1) * (x - 2) * hzFall (x - 3) (j - 3) :=
          fun x hx ↦ by
            rw [show x - 1 = (x - 3 + 1) + 1 by omega, show j - 1 = (j - 3 + 1) + 1 by omega,
              hzFall_succ_left, hzFall_succ_left, show x - 3 + 1 + 1 = x - 1 by omega,
              show x - 3 + 1 = x - 2 by omega, mul_assoc]
        have hnat_prod : (n - 2 * d) * hzFall (d - 1) (j - 1) * hzFall (n - k - 1) j <
            (n - 2 * k) * hzFall (k - 1) (j - 1) * hzFall (n - d - 1) j := by
          rw [hf_split k (by omega), hf_split d (by omega)]
          have h1 : (n - 2 * d) * ((d - 1) * (d - 2) * hzFall (d - 3) (j - 3)) <
              (n - 2 * k) * ((k - 1) * (k - 2) * hzFall (k - 3) (j - 3)) :=
            calc (n - 2 * d) * ((d - 1) * (d - 2) * hzFall (d - 3) (j - 3))
                = ((n - 2 * d) * (d - 1) * (d - 2)) * hzFall (d - 3) (j - 3) := by ring
              _ < ((n - 2 * k) * (k - 1) * (k - 2)) * hzFall (d - 3) (j - 3) :=
                  Nat.mul_lt_mul_of_pos_right hquad_lt (hzFall_pos (by omega))
              _ ≤ ((n - 2 * k) * (k - 1) * (k - 2)) * hzFall (k - 3) (j - 3) :=
                  Nat.mul_le_mul_left _ (hzFall_le_hzFall (by omega))
              _ = (n - 2 * k) * ((k - 1) * (k - 2) * hzFall (k - 3) (j - 3)) := by ring
          exact Nat.mul_lt_mul_of_lt_of_le' h1 (hzFall_le_hzFall (by omega)) (hzFall_pos (by omega))
        exact_mod_cast hnat_prod
      have hrearr : ∀ x, 0 < alpha x → (k : ℝ) * alpha x - (d : ℝ) * (beta x ^ 2 / alpha x) =
          ((k : ℝ) - (d : ℝ)) * alpha x +
            (d : ℝ) * ((alpha x - beta x) * (1 + beta x / alpha x)) := fun x hx ↦ by
        field_simp [hx.ne']; ring
      change (k : ℝ) * alpha (j + 1) - (d : ℝ) * (beta (j + 1) ^ 2 / alpha (j + 1)) ≤
        (k : ℝ) * alpha j - (d : ℝ) * (beta j ^ 2 / alpha j)
      rw [hrearr j haj_pos, hrearr (j + 1) haj1_pos]
      have hprod_lt : (alpha (j + 1) - beta (j + 1)) * (1 + beta (j + 1) / alpha (j + 1)) <
          (alpha j - beta j) * (1 + beta j / alpha j) :=
        mul_lt_mul' (by linarith only [hdiff_lt]) (by linarith only [hratio_lt])
          (by positivity) (by linarith only [hbj_lt])
      nlinarith only [sub_pos.mpr (by exact_mod_cast hdk : (d : ℝ) < (k : ℝ)),
        show (0 : ℝ) < (d : ℝ) by exact_mod_cast (by omega : 0 < d), ha_lt, hprod_lt]
  have hle3 : (k : ℝ) * alpha i - (d : ℝ) * (beta i ^ 2 / alpha i) ≤
      (k : ℝ) * alpha 3 - (d : ℝ) * (beta 3 ^ 2 / alpha 3) := by
    have h := hmono (i - 3) (by omega)
    rwa [show 3 + (i - 3) = i by omega] at h
  refine hle3.trans_lt ?_
  set rr := d - 3; set tt := k - d - 1; set mm := n - (2 * k + 2 * d - 3)
  have hd_r : (d : ℝ) = (rr : ℝ) + 3 := by exact_mod_cast (by omega : d = rr + 3)
  have hk_rt : (k : ℝ) = (rr : ℝ) + (tt : ℝ) + 4 := by exact_mod_cast (by omega : k = rr + tt + 4)
  have hn_rtm : (n : ℝ) = 4 * (rr : ℝ) + 2 * (tt : ℝ) + (mm : ℝ) + 11 := by
    exact_mod_cast (by omega : n = 4 * rr + 2 * tt + mm + 11)
  let u : ℝ := (n : ℝ) - (k : ℝ) - 1; let v : ℝ := (n : ℝ) - (d : ℝ) - 1
  let pk : ℝ := ((k : ℝ) - 1) * ((k : ℝ) - 2); let pd : ℝ := ((d : ℝ) - 1) * ((d : ℝ) - 2)
  have hf2 : ∀ x : ℕ, 2 ≤ x → (hzFall x 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) := fun x hx ↦ by
    change (((x - 1) * ((x - 0) * 1) : ℕ) : ℝ) = _
    rw [Nat.sub_zero]; push_cast [Nat.cast_sub (by omega : 1 ≤ x)]; ring
  have ha3 : alpha 3 = pk / (u * (u - 1)) := by
    dsimp only [alpha, pk, u]
    rw [show 3 - 1 = 2 by rfl, hf2 (k - 1) (by omega), hf2 (n - k - 1) (by omega),
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ n - k),
      Nat.cast_sub (by omega : k ≤ n)]
    push_cast; ring
  have hb3 : beta 3 = pd / (v * (v - 1)) := by
    dsimp only [beta, pd, v]
    rw [show 3 - 1 = 2 by rfl, hf2 (d - 1) (by omega), hf2 (n - d - 1) (by omega),
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 1 ≤ n - d),
      Nat.cast_sub (by omega : d ≤ n)]
    push_cast; ring
  have hpoly := poly_hz_base rr tt mm
  dsimp only at hpoly; rw [← hd_r, ← hk_rt, ← hn_rtm] at hpoly
  have hrr0 : (0 : ℝ) ≤ (rr : ℝ) := Nat.cast_nonneg rr
  have htt0 : (0 : ℝ) ≤ (tt : ℝ) := Nat.cast_nonneg tt
  have hmm0 : (0 : ℝ) ≤ (mm : ℝ) := Nat.cast_nonneg mm
  have hu_pos : 0 < u := by simp only [u, hk_rt, hn_rtm]; linarith
  have hu1_pos : 0 < u - 1 := by simp only [u, hk_rt, hn_rtm]; linarith
  have hv_pos : 0 < v := by simp only [v, hd_r, hn_rtm]; linarith
  have hv1_pos : 0 < v - 1 := by simp only [v, hd_r, hn_rtm]; linarith
  have hpk_pos : 0 < pk := by
    have hk1 : 0 < (k : ℝ) - 1 := by linarith
    have hk2 : 0 < (k : ℝ) - 2 := by linarith
    exact mul_pos hk1 hk2
  have hpd_pos : 0 < pd := by
    have hd1 : 0 < (d : ℝ) - 1 := by linarith
    have hd2 : 0 < (d : ℝ) - 2 := by linarith
    exact mul_pos hd1 hd2
  have ha3_pos : 0 < alpha 3 := by rw [ha3]; positivity
  have hratio3 : beta 3 / alpha 3 < pd / pk := by
    rw [ha3, hb3]
    have hden_lt : u * (u - 1) < v * (v - 1) := by
      have huv : u < v := by simp only [u, v, hd_r, hk_rt]; linarith
      nlinarith only [huv, hu_pos, hu1_pos]
    rw [show (pd / (v * (v - 1))) / (pk / (u * (u - 1))) =
        ((u * (u - 1)) / (v * (v - 1))) * (pd / pk) by
      field_simp [hu_pos.ne', hu1_pos.ne', hv_pos.ne', hv1_pos.ne', hpk_pos.ne']]
    exact mul_lt_of_lt_one_left (div_pos hpd_pos hpk_pos)
      ((div_lt_one (mul_pos hv_pos hv1_pos)).mpr hden_lt)
  have hkd_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) := sub_pos.mpr (by exact_mod_cast hdk)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hstep_rearr : (k : ℝ) * alpha 3 - (d : ℝ) * (beta 3 ^ 2 / alpha 3) < (k : ℝ) - (d : ℝ) ↔
      (d : ℝ) * (alpha 3 - beta 3) * (1 + beta 3 / alpha 3) <
        ((k : ℝ) - (d : ℝ)) * (1 - alpha 3) := by
    have heq1 : ((k : ℝ) - (d : ℝ)) - ((k : ℝ) * alpha 3 - (d : ℝ) * (beta 3 ^ 2 / alpha 3)) =
        ((k : ℝ) - (d : ℝ)) * (1 - alpha 3) -
          (d : ℝ) * (alpha 3 - beta 3) * (1 + beta 3 / alpha 3) := by
      field_simp [ha3_pos.ne']; ring
    constructor <;> intro h <;> linarith only [h, heq1]
  rw [hstep_rearr]
  have hlt_fac : 1 + beta 3 / alpha 3 < 1 + pd / pk := by linarith only [hratio3]
  refine (mul_lt_mul_of_pos_left hlt_fac
    (mul_pos hd_pos (sub_pos.mpr (hba_lt 3 le_rfl hd3).2.1))).trans ?_
  have h1a3 : 1 - alpha 3 = (((n : ℝ) - 2 * (k : ℝ)) * ((n : ℝ) - 3)) / (u * (u - 1)) := by
    rw [ha3]; field_simp [hu_pos.ne', hu1_pos.ne']; dsimp only [u, pk]; ring
  have hab3 : alpha 3 - beta 3 = ((k : ℝ) - (d : ℝ)) *
      ((((k : ℝ) + (d : ℝ) - 3) * u * (u - 1) + pk * (u + v - 1)) /
        (u * (u - 1) * v * (v - 1))) := by
    rw [ha3, hb3]
    field_simp [hu_pos.ne', hu1_pos.ne', hv_pos.ne', hv1_pos.ne']
    dsimp only [u, v, pk, pd]; ring
  rw [h1a3, hab3]
  have hid : ((k : ℝ) - (d : ℝ)) * ((((n : ℝ) - 2 * (k : ℝ)) * ((n : ℝ) - 3)) / (u * (u - 1))) -
      (d : ℝ) * (((k : ℝ) - (d : ℝ)) *
        ((((k : ℝ) + (d : ℝ) - 3) * u * (u - 1) + pk * (u + v - 1)) /
          (u * (u - 1) * v * (v - 1)))) * (1 + pd / pk) =
      ((k : ℝ) - (d : ℝ)) * (((n : ℝ) - 2 * (k : ℝ)) * ((n : ℝ) - 3) * pk * v * (v - 1) -
        (d : ℝ) * (pk + pd) * (((k : ℝ) + (d : ℝ) - 3) * u * (u - 1) + pk * (u + v - 1))) /
        (u * (u - 1) * v * (v - 1) * pk) := by
    field_simp [hu_pos.ne', hu1_pos.ne', hv_pos.ne', hv1_pos.ne', hpk_pos.ne']
  have hgap : 0 < ((k : ℝ) - (d : ℝ)) *
        ((((n : ℝ) - 2 * (k : ℝ)) * ((n : ℝ) - 3)) / (u * (u - 1))) -
      (d : ℝ) * (((k : ℝ) - (d : ℝ)) *
        ((((k : ℝ) + (d : ℝ) - 3) * u * (u - 1) + pk * (u + v - 1)) /
          (u * (u - 1) * v * (v - 1)))) * (1 + pd / pk) := by
    rw [hid]; refine div_pos (mul_pos hkd_pos ?_) (by positivity)
    dsimp only [u, v, pk, pd] at hpoly ⊢; linarith only [hpoly]
  linarith only [hgap]

end Papers.arxiv_2411_17985

end
