module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger,
"Explicit Expressions for the First 20 Moments of the Area Under Dyck and Motzkin Paths",
arXiv:2405.03079 (v1), https://arxiv.org/abs/2405.03079v1. Original paper copyright (c) 2024
AJ Bu, Shalosh B. Ekhad, and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.LatticePath.ExcursionArea
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Combinatorics.LatticePath.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Area Power Sums, Normalized Moments, and Brownian Excursion Area Moments

Definitions, base cases, and recurrence relations for the `r`-th power sums of areas under Dyck and
Motzkin excursions, their raw, central, and centralized-scaled moments, Janson's rational recurrence
`K_k`, and the raw, central, and centralized-scaled moments of the Brownian excursion area.

## Main declarations

- **Dyck and Motzkin area power sums**:
  `Papers.arxiv_2405_03079.dyckAreaPowerSum`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_zero`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_zero_cast_eq_factorial_div`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_zero_right`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_one_right`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_succ`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_zero`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_zero_cast_eq_sum_factorial_div`,
  `Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_at_one`,
  `Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_gt`,
  `Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_ne`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_zero_right`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_one_right`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_succ`.
- **Raw, central, and centralized-scaled discrete moments**:
  `Papers.arxiv_2405_03079.dyckRawMoment`, `Papers.arxiv_2405_03079.motzkinRawMoment`,
  `Papers.arxiv_2405_03079.dyckCentralMoment`,
  `Papers.arxiv_2405_03079.dyckCentralMoment_eq_sum_choose`,
  `Papers.arxiv_2405_03079.dyckCentralMoment_two`,
  `Papers.arxiv_2405_03079.dyckCentralMoment_two_nonneg`,
  `Papers.arxiv_2405_03079.dyckCentralMoment_two_pos`,
  `Papers.arxiv_2405_03079.motzkinCentralMoment`,
  `Papers.arxiv_2405_03079.motzkinCentralMoment_eq_sum_choose`,
  `Papers.arxiv_2405_03079.motzkinCentralMoment_two`,
  `Papers.arxiv_2405_03079.motzkinCentralMoment_two_nonneg`,
  `Papers.arxiv_2405_03079.motzkinCentralMoment_two_pos`,
  `Papers.arxiv_2405_03079.dyckScaledCentralMoment`,
  `Papers.arxiv_2405_03079.dyckScaledCentralMoment_eq_rpow`,
  `Papers.arxiv_2405_03079.motzkinScaledCentralMoment`,
  `Papers.arxiv_2405_03079.motzkinScaledCentralMoment_eq_rpow`.
- **Janson's recurrence and Brownian excursion area moments**:
  `Papers.arxiv_2405_03079.jansonK`, `Papers.arxiv_2405_03079.jansonK_succ`,
  `Papers.arxiv_2405_03079.jansonK_eq_rec`, `Papers.arxiv_2405_03079.jansonK_pos`,
  `Papers.arxiv_2405_03079.brownianExcursionMoment`,
  `Papers.arxiv_2405_03079.brownianExcursionMoment_pos`,
  `Papers.arxiv_2405_03079.brownianExcursionCentralMoment`,
  `Papers.arxiv_2405_03079.brownianExcursionCentralMoment_two`,
  `Papers.arxiv_2405_03079.brownianExcursionCentralMoment_two_pos`,
  `Papers.arxiv_2405_03079.brownianExcursionScaledCentralMoment`,
  `Papers.arxiv_2405_03079.brownianExcursionScaledCentralMoment_eq_rpow`.

## Source correspondence

Source file: `main.tex` (`arXiv:2405.03079v1`, lines 66–131):

- Fact 1 (lines 83–88): `Papers.arxiv_2405_03079.dyckAreaPowerSum`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_zero`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_zero_cast_eq_factorial_div`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_zero_right`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_one_right`,
  `Papers.arxiv_2405_03079.dyckAreaPowerSum_succ`.
- Fact 2 (lines 94–99): `Papers.arxiv_2405_03079.motzkinAreaPowerSum`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_zero`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_zero_cast_eq_sum_factorial_div`,
  `Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_at_one`,
  `Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_gt`,
  `Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_ne`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_zero_right`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_one_right`,
  `Papers.arxiv_2405_03079.motzkinAreaPowerSum_succ`.
- Raw, central, and centralized-scaled moments (lines 110–113, 127):
  `Papers.arxiv_2405_03079.dyckRawMoment`, `Papers.arxiv_2405_03079.motzkinRawMoment`,
  `Papers.arxiv_2405_03079.dyckCentralMoment`, `Papers.arxiv_2405_03079.motzkinCentralMoment`,
  `Papers.arxiv_2405_03079.dyckScaledCentralMoment`,
  `Papers.arxiv_2405_03079.motzkinScaledCentralMoment`.
- Janson's recurrence and Brownian excursion area moments (lines 118–127):
  `Papers.arxiv_2405_03079.jansonK`, `Papers.arxiv_2405_03079.brownianExcursionMoment`,
  `Papers.arxiv_2405_03079.brownianExcursionCentralMoment`,
  `Papers.arxiv_2405_03079.brownianExcursionScaledCentralMoment`.

## Formalization Notes

On line 98 of `arXiv:2405.03079v1` (`main.tex`), the inline factorial sum
$\sum_{r=0}^n \frac{n!(2r)!}{r!^2(r+1)!(n-r)!}$ for the Motzkin numbers $M_n$ evaluates to
$\sum_{r=0}^n \binom{n}{r} C_r$, which equals $2$ at $n = 1$ whereas $M_1 = M_0(1) = 1$, and
strictly exceeds $M_n$ for every $n \ge 1$
(`Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_at_one`,
`Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_gt`,
`Papers.arxiv_2405_03079.motzkin_binomial_catalan_sum_ne`).
The intended Motzkin formula replaces $(r!)^2 (n - r)!$ in the denominator by $r! (2r)! (n - 2r)!$
over $0 \le r \le \lfloor n / 2 \rfloor$, simplifying to
$\sum_{r=0}^{\lfloor n / 2 \rfloor} \frac{n!}{r!(r+1)!(n-2r)!}$
(`Papers.arxiv_2405_03079.motzkinAreaPowerSum_zero_cast_eq_sum_factorial_div`).
-/

public section

open scoped Nat

namespace Papers.arxiv_2405_03079

open Combinatorics

/-! ### Area power sums $C_r(n)$ and $M_r(n)$, base cases, and first-return recurrences -/

private lemma sum_prod_add_pow {α β : Type*} [Fintype α] [Fintype β]
    (a : α → ℕ) (b : β → ℕ) (c r : ℕ) :
    (∑ x : α, ∑ y : β, (a x + b y + c) ^ r) =
      ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        r.choose s * (r - s).choose i * c ^ s *
          (∑ x : α, a x ^ i) * (∑ y : β, b y ^ (r - s - i)) := by
  have hexp : ∀ x y, (a x + b y + c) ^ r =
      ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        r.choose s * (r - s).choose i * c ^ s * a x ^ i * b y ^ (r - s - i) := fun x y ↦ by
    rw [show a x + b y + c = c + (a x + b y) by omega, add_pow]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Nat.cast_id]
    ring
  symm
  calc
    ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        r.choose s * (r - s).choose i * c ^ s * (∑ x : α, a x ^ i) * (∑ y : β, b y ^ (r - s - i))
      = ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
          ∑ x : α, ∑ y : β,
            r.choose s * (r - s).choose i * c ^ s * a x ^ i * b y ^ (r - s - i) := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_assoc (r.choose s * (r - s).choose i * c ^ s), Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← mul_assoc, Finset.mul_sum]
    _ = ∑ x : α, ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
          ∑ y : β, r.choose s * (r - s).choose i * c ^ s * a x ^ i * b y ^ (r - s - i) := by
        simp_rw [Finset.sum_comm (t := (Finset.univ : Finset α))]
    _ = ∑ x : α, ∑ y : β, ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
          r.choose s * (r - s).choose i * c ^ s * a x ^ i * b y ^ (r - s - i) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [Finset.sum_comm (t := (Finset.univ : Finset β))]
    _ = ∑ x : α, ∑ y : β, (a x + b y + c) ^ r :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ (hexp x y).symm

/-- Sum of the `r`-th powers of the areas under Dyck excursions from `(0, 0)` to `(2 * n, 0)`. -/
def dyckAreaPowerSum (r n : ℕ) : ℕ :=
  ∑ ω : DyckPath (2 * n) 0 0, ω.1.area ^ r

/-- Defining equation for `Papers.arxiv_2405_03079.dyckAreaPowerSum`. -/
theorem dyckAreaPowerSum_def (r n : ℕ) :
    dyckAreaPowerSum r n = ∑ ω : DyckPath (2 * n) 0 0, ω.1.area ^ r := by rfl

/-- Zeroth area power sum of Dyck excursions of semilength `n` equals `catalan n`. -/
@[simp, grind =]
theorem dyckAreaPowerSum_zero (n : ℕ) : dyckAreaPowerSum 0 n = catalan n := by
  simp [dyckAreaPowerSum_def, card_dyckPath_zero]

/-- Closed factorial formula for the zeroth Dyck area power sum over `ℚ`. -/
theorem dyckAreaPowerSum_zero_cast_eq_factorial_div (n : ℕ) :
    (dyckAreaPowerSum 0 n : ℚ) = ((2 * n)! : ℚ) / ((n ! : ℚ) * ((n + 1)! : ℚ)) := by
  rw [dyckAreaPowerSum_zero, catalan_cast_eq_factorial_div]

/-- For every positive exponent `r ≥ 1`, the `r`-th Dyck area power sum at `n = 0` vanishes. -/
theorem dyckAreaPowerSum_zero_right {r : ℕ} (hr : 1 ≤ r) : dyckAreaPowerSum r 0 = 0 := by
  rw [dyckAreaPowerSum_def]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  rcases ω with ⟨ω, _⟩
  cases ω with
  | nil => simp [zero_pow (by omega : r ≠ 0)]

/-- For every exponent `r`, the `r`-th Dyck area power sum at `n = 1` equals `1`. -/
@[simp]
theorem dyckAreaPowerSum_one_right (r : ℕ) : dyckAreaPowerSum r 1 = 1 := by
  have harea0 : ∀ ω : DyckPath 0 0 0, ω.1.area = 0 := by
    rintro ⟨ω, _⟩; cases ω; simp
  have hc0 : Fintype.card (DyckPath 0 0 0) = 1 := by simpa using card_dyckPath_zero 0
  rw [dyckAreaPowerSum_def, show (1 : ℕ) = 0 + 1 from rfl, sum_dyckPath_area_pow_succ,
    Fin.sum_univ_one]
  simp [harea0, hc0]

/-- Binomial first-return recurrence for the `r`-th Dyck area power sum at `n + 1`. -/
theorem dyckAreaPowerSum_succ (r n : ℕ) :
    dyckAreaPowerSum r (n + 1) =
      ∑ k ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        r.choose s * (r - s).choose i * (2 * k + 1) ^ s *
          dyckAreaPowerSum i k * dyckAreaPowerSum (r - s - i) (n - k) := by
  rw [dyckAreaPowerSum_def, sum_dyckPath_area_pow_succ,
    Fin.sum_univ_eq_sum_range (fun k ↦ ∑ ω₁ : DyckPath (2 * k) 0 0,
      ∑ ω₂ : DyckPath (2 * (n - k)) 0 0, (ω₁.1.area + ω₂.1.area + (2 * k + 1)) ^ r)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_prod_add_pow (fun ω₁ : DyckPath (2 * k) 0 0 ↦ ω₁.1.area)
    (fun ω₂ : DyckPath (2 * (n - k)) 0 0 ↦ ω₂.1.area) (2 * k + 1) r]
  simp only [← dyckAreaPowerSum_def]

/-- Sum of the `r`-th powers of the areas under Motzkin excursions from `(0, 0)` to `(n, 0)`. -/
def motzkinAreaPowerSum (r n : ℕ) : ℕ :=
  ∑ ω : MotzkinPath n 0 0, ω.area ^ r

/-- Defining equation for `Papers.arxiv_2405_03079.motzkinAreaPowerSum`. -/
theorem motzkinAreaPowerSum_def (r n : ℕ) :
    motzkinAreaPowerSum r n = ∑ ω : MotzkinPath n 0 0, ω.area ^ r := by rfl

/-- Zeroth area power sum of Motzkin excursions of length `n` equals `Nat.motzkin n`. -/
@[simp, grind =]
theorem motzkinAreaPowerSum_zero (n : ℕ) : motzkinAreaPowerSum 0 n = Nat.motzkin n := by
  simp [motzkinAreaPowerSum_def, card_motzkinPath_zero]

/-- Closed factorial-sum formula for the zeroth Motzkin area power sum over `ℚ`. -/
theorem motzkinAreaPowerSum_zero_cast_eq_sum_factorial_div (n : ℕ) :
    (motzkinAreaPowerSum 0 n : ℚ) = ∑ r ∈ Finset.range (n / 2 + 1),
      (n ! : ℚ) / ((r ! : ℚ) * ((r + 1)! : ℚ) * ((n - 2 * r)! : ℚ)) := by
  rw [motzkinAreaPowerSum_zero, motzkin_cast_eq_sum_factorial_div]

private lemma catalan_monotone : Monotone catalan := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun i ↦ catalan i * catalan (k - i))]
  have hle := Finset.single_le_sum (f := fun i ↦ catalan i * catalan (k - i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos k))
  simpa using hle

private lemma sum_binomial_catalan_factorial_eq (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1),
      ((n ! : ℚ) * ((2 * r)! : ℚ)) / (((r ! : ℚ) ^ 2) * ((r + 1)! : ℚ) * ((n - r)! : ℚ))) =
      ((∑ r ∈ Finset.range (n + 1), n.choose r * catalan r : ℕ) : ℚ) := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hchoose : (n.choose r : ℚ) * (r ! : ℚ) * ((n - r)! : ℚ) = (n ! : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by have := Finset.mem_range.mp hr; omega)
  have hr0 : (r ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hr1 : ((r + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnr : ((n - r)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hchoose, Nat.cast_mul, catalan_cast_eq_factorial_div r]
  field_simp

/-- At `n = 1`, the unhalved binomial-Catalan factorial sum equals `2` whereas the zeroth Motzkin
area power sum equals `1`. -/
theorem motzkin_binomial_catalan_sum_at_one :
    (∑ r ∈ Finset.range (1 + 1),
      ((1 ! : ℚ) * ((2 * r)! : ℚ)) / (((r ! : ℚ) ^ 2) * ((r + 1)! : ℚ) * ((1 - r)! : ℚ))) = 2 ∧
    (motzkinAreaPowerSum 0 1 : ℚ) = 1 := by
  constructor
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.factorial]
  · rw [motzkinAreaPowerSum_zero, Nat.motzkin_one, Nat.cast_one]

/-- For every `n ≥ 1`, the unhalved binomial-Catalan factorial sum strictly exceeds the zeroth
Motzkin area power sum. -/
theorem motzkin_binomial_catalan_sum_gt {n : ℕ} (hn : 1 ≤ n) :
    (motzkinAreaPowerSum 0 n : ℚ) <
      ∑ r ∈ Finset.range (n + 1),
        ((n ! : ℚ) * ((2 * r)! : ℚ)) / (((r ! : ℚ) ^ 2) * ((r + 1)! : ℚ) * ((n - r)! : ℚ)) := by
  rw [motzkinAreaPowerSum_zero, Nat.motzkin_eq_sum_choose_mul_catalan,
    sum_binomial_catalan_factorial_eq]
  suffices hlt : ∑ r ∈ Finset.range (n / 2 + 1), n.choose (2 * r) * catalan r <
      ∑ r ∈ Finset.range (n + 1), n.choose r * catalan r from by exact_mod_cast hlt
  set S : Finset ℕ := (Finset.range (n / 2 + 1)).image (2 * ·)
  have hinj : Set.InjOn (2 * ·) ↑(Finset.range (n / 2 + 1)) := fun _ _ _ _ h ↦ by dsimp at h; omega
  have hle1 : ∑ r ∈ Finset.range (n / 2 + 1), n.choose (2 * r) * catalan r ≤
      ∑ k ∈ S, n.choose k * catalan k := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_le_sum fun r _ ↦
      Nat.mul_le_mul_left _ (catalan_monotone (by omega : r ≤ 2 * r))
  have h1_not_mem : 1 ∉ S := by
    simp only [S, Finset.mem_image]
    rintro ⟨r, _, hr⟩
    omega
  have hsub : insert 1 S ⊆ Finset.range (n + 1) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hkS
    · exact Finset.mem_range.mpr (by omega)
    · rcases Finset.mem_image.mp hkS with ⟨r, hr, rfl⟩
      exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega)
  have hle2 : ∑ k ∈ insert 1 S, n.choose k * catalan k ≤
      ∑ r ∈ Finset.range (n + 1), n.choose r * catalan r :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_insert h1_not_mem, Nat.choose_one_right, catalan_one, mul_one] at hle2
  omega

/-- For every `n ≥ 1`, the zeroth Motzkin area power sum differs from the unhalved binomial-Catalan
factorial sum. -/
theorem motzkin_binomial_catalan_sum_ne {n : ℕ} (hn : 1 ≤ n) :
    (motzkinAreaPowerSum 0 n : ℚ) ≠
      ∑ r ∈ Finset.range (n + 1),
        ((n ! : ℚ) * ((2 * r)! : ℚ)) / (((r ! : ℚ) ^ 2) * ((r + 1)! : ℚ) * ((n - r)! : ℚ)) :=
  (motzkin_binomial_catalan_sum_gt hn).ne

/-- For every positive exponent `r ≥ 1`, the `r`-th Motzkin area power sum at `n = 0` vanishes. -/
theorem motzkinAreaPowerSum_zero_right {r : ℕ} (hr : 1 ≤ r) :
    motzkinAreaPowerSum r 0 = 0 := by
  rw [motzkinAreaPowerSum_def]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  cases ω with
  | nil => simp [zero_pow (by omega : r ≠ 0)]

/-- For every positive exponent `r ≥ 1`, the `r`-th Motzkin area power sum at `n = 1` vanishes. -/
theorem motzkinAreaPowerSum_one_right {r : ℕ} (hr : 1 ≤ r) :
    motzkinAreaPowerSum r 1 = 0 := by
  rw [motzkinAreaPowerSum_def, show (1 : ℕ) = 0 + 1 from rfl, sum_motzkinPath_area_pow_succ,
    ← motzkinAreaPowerSum_def, motzkinAreaPowerSum_zero_right hr]
  simp

/-- Binomial first-return recurrence for the `r`-th Motzkin area power sum at `n + 1`. -/
theorem motzkinAreaPowerSum_succ (r n : ℕ) :
    motzkinAreaPowerSum r (n + 1) = motzkinAreaPowerSum r n +
      ∑ k ∈ Finset.range n, ∑ s ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r - s + 1),
        r.choose s * (r - s).choose i * (k + 1) ^ s *
          motzkinAreaPowerSum i k * motzkinAreaPowerSum (r - s - i) (n - 1 - k) := by
  rw [motzkinAreaPowerSum_def, sum_motzkinPath_area_pow_succ, ← motzkinAreaPowerSum_def,
    Fin.sum_univ_eq_sum_range (fun k ↦ ∑ ω₁ : MotzkinPath k 0 0,
      ∑ ω₂ : MotzkinPath (n - 1 - k) 0 0, (ω₁.area + ω₂.area + (k + 1)) ^ r)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_prod_add_pow (fun ω₁ : MotzkinPath k 0 0 ↦ ω₁.area)
    (fun ω₂ : MotzkinPath (n - 1 - k) 0 0 ↦ ω₂.area) (k + 1) r]
  simp only [← motzkinAreaPowerSum_def]

/-! ### Raw moments, central moments, and centralized-scaled moments -/

private lemma uniform_central_eq_sum_choose {ι : Type*} [Fintype ι] (X : ι → ℚ) (μ N : ℚ) (r : ℕ) :
    (∑ ω : ι, (X ω - μ) ^ r) / N =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℚ) * (-1 : ℚ) ^ (r - j) * ((∑ ω : ι, X ω ^ j) / N) * μ ^ (r - j) := by
  have hexp : ∀ ω : ι, (X ω - μ) ^ r =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℚ) * (-1 : ℚ) ^ (r - j) * μ ^ (r - j) * X ω ^ j := fun ω ↦ by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show -μ = (-1 : ℚ) * μ by ring, mul_pow]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

private lemma uniform_variance_pos {ι : Type*} [Fintype ι] {X : ι → ℚ} {μ N : ℚ}
    (hN : 0 < N) {ω₁ ω₂ : ι} (hne : X ω₁ ≠ X ω₂) :
    0 < (∑ ω : ι, (X ω - μ) ^ 2) / N := by
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : ι, X ω₀ - μ ≠ 0 := by
    by_cases h1 : X ω₁ = μ
    · exact ⟨ω₂, sub_ne_zero.mpr (h1 ▸ hne.symm)⟩
    · exact ⟨ω₁, sub_ne_zero.mpr h1⟩
  have hpos : 0 < (X ω₀ - μ) ^ 2 := sq_pos_of_ne_zero hω₀
  have hle : (X ω₀ - μ) ^ 2 ≤ ∑ ω : ι, (X ω - μ) ^ 2 :=
    Finset.single_le_sum (fun ω _ ↦ sq_nonneg (X ω - μ)) (Finset.mem_univ ω₀)
  exact div_pos (hpos.trans_le hle) hN

private lemma sqrt_pow_eq_rpow {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    (Real.sqrt x) ^ r = x ^ ((r : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_eq_div]

private lemma catalan_pos (n : ℕ) : 0 < catalan n :=
  Nat.pos_of_mul_pos_left (succ_mul_catalan_eq_centralBinom n ▸ n.centralBinom_pos)

/-- Uniform `r`-th raw moment of the area under a random Dyck excursion of semilength `n`. -/
def dyckRawMoment (r n : ℕ) : ℚ :=
  (dyckAreaPowerSum r n : ℚ) / (catalan n : ℚ)

/-- Defining equation for `Papers.arxiv_2405_03079.dyckRawMoment`. -/
theorem dyckRawMoment_def (r n : ℕ) :
    dyckRawMoment r n = (dyckAreaPowerSum r n : ℚ) / (catalan n : ℚ) := by rfl

/-- Zeroth raw moment of Dyck excursion area equals `1`. -/
@[simp, grind =]
theorem dyckRawMoment_zero (n : ℕ) : dyckRawMoment 0 n = 1 := by
  rw [dyckRawMoment_def, dyckAreaPowerSum_zero,
    div_self (Nat.cast_ne_zero.mpr (catalan_pos n).ne')]

/-- Uniform `r`-th raw moment of the area under a random Motzkin excursion of length `n`. -/
def motzkinRawMoment (r n : ℕ) : ℚ :=
  (motzkinAreaPowerSum r n : ℚ) / (Nat.motzkin n : ℚ)

/-- Defining equation for `Papers.arxiv_2405_03079.motzkinRawMoment`. -/
theorem motzkinRawMoment_def (r n : ℕ) :
    motzkinRawMoment r n = (motzkinAreaPowerSum r n : ℚ) / (Nat.motzkin n : ℚ) := by rfl

/-- Zeroth raw moment of Motzkin excursion area equals `1`. -/
@[simp, grind =]
theorem motzkinRawMoment_zero (n : ℕ) : motzkinRawMoment 0 n = 1 := by
  rw [motzkinRawMoment_def, motzkinAreaPowerSum_zero,
    div_self (Nat.cast_ne_zero.mpr (Nat.motzkin_pos n).ne')]

/-- Uniform `r`-th central moment (moment about the mean) of the area under a random Dyck
excursion of semilength `n`. -/
def dyckCentralMoment (r n : ℕ) : ℚ :=
  (∑ ω : DyckPath (2 * n) 0 0, ((ω.1.area : ℚ) - dyckRawMoment 1 n) ^ r) / (catalan n : ℚ)

/-- Defining equation for `Papers.arxiv_2405_03079.dyckCentralMoment`. -/
theorem dyckCentralMoment_def (r n : ℕ) :
    dyckCentralMoment r n =
      (∑ ω : DyckPath (2 * n) 0 0, ((ω.1.area : ℚ) - dyckRawMoment 1 n) ^ r) / (catalan n : ℚ) := by
  rfl

/-- Binomial expansion of the `r`-th Dyck central moment in terms of raw moments. -/
theorem dyckCentralMoment_eq_sum_choose (r n : ℕ) :
    dyckCentralMoment r n =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℚ) * (-1 : ℚ) ^ (r - j) *
          dyckRawMoment j n * (dyckRawMoment 1 n) ^ (r - j) := by
  rw [dyckCentralMoment_def, uniform_central_eq_sum_choose]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ ω : DyckPath (2 * n) 0 0, (ω.1.area : ℚ) ^ j) / (catalan n : ℚ) =
      dyckRawMoment j n := by
    rw [dyckRawMoment_def, dyckAreaPowerSum_def, Nat.cast_sum]
    simp only [Nat.cast_pow]
  rw [hsum]

/-- Zeroth central moment of Dyck excursion area equals `1`. -/
@[simp, grind =]
theorem dyckCentralMoment_zero (n : ℕ) : dyckCentralMoment 0 n = 1 := by
  rw [dyckCentralMoment_eq_sum_choose]
  simp

/-- First central moment of Dyck excursion area vanishes. -/
@[simp, grind =]
theorem dyckCentralMoment_one (n : ℕ) : dyckCentralMoment 1 n = 0 := by
  rw [dyckCentralMoment_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Variance identity for Dyck excursion area in terms of the first two raw moments. -/
theorem dyckCentralMoment_two (n : ℕ) :
    dyckCentralMoment 2 n = dyckRawMoment 2 n - (dyckRawMoment 1 n) ^ 2 := by
  rw [dyckCentralMoment_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, even_two, Even.neg_one_pow,
    dyckRawMoment_zero, Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self, Nat.sub_self,
    pow_zero]
  ring

/-- Non-negativity of the Dyck area variance for all `n`. -/
theorem dyckCentralMoment_two_nonneg (n : ℕ) : 0 ≤ dyckCentralMoment 2 n :=
  div_nonneg (Finset.sum_nonneg fun ω _ ↦ sq_nonneg ((ω.1.area : ℚ) - dyckRawMoment 1 n))
    (Nat.cast_nonneg _)

/-- Strict positivity of the Dyck area variance for `n ≥ 2`. -/
theorem dyckCentralMoment_two_pos {n : ℕ} (hn : 2 ≤ n) : 0 < dyckCentralMoment 2 n := by
  obtain ⟨ω₁, ω₂, hne⟩ := exists_dyckPath_area_ne hn
  exact uniform_variance_pos (Nat.cast_pos.mpr (catalan_pos n)) (Nat.cast_injective.ne hne)

/-- Uniform `r`-th central moment (moment about the mean) of the area under a random Motzkin
excursion of length `n`. -/
def motzkinCentralMoment (r n : ℕ) : ℚ :=
  (∑ ω : MotzkinPath n 0 0, ((ω.area : ℚ) - motzkinRawMoment 1 n) ^ r) / (Nat.motzkin n : ℚ)

/-- Defining equation for `Papers.arxiv_2405_03079.motzkinCentralMoment`. -/
theorem motzkinCentralMoment_def (r n : ℕ) :
    motzkinCentralMoment r n =
      (∑ ω : MotzkinPath n 0 0, ((ω.area : ℚ) - motzkinRawMoment 1 n) ^ r) /
        (Nat.motzkin n : ℚ) := by
  rfl

/-- Binomial expansion of the `r`-th Motzkin central moment in terms of raw moments. -/
theorem motzkinCentralMoment_eq_sum_choose (r n : ℕ) :
    motzkinCentralMoment r n =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℚ) * (-1 : ℚ) ^ (r - j) *
          motzkinRawMoment j n * (motzkinRawMoment 1 n) ^ (r - j) := by
  rw [motzkinCentralMoment_def, uniform_central_eq_sum_choose]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ ω : MotzkinPath n 0 0, (ω.area : ℚ) ^ j) / (Nat.motzkin n : ℚ) =
      motzkinRawMoment j n := by
    rw [motzkinRawMoment_def, motzkinAreaPowerSum_def, Nat.cast_sum]
    simp only [Nat.cast_pow]
  rw [hsum]

/-- Zeroth central moment of Motzkin excursion area equals `1`. -/
@[simp, grind =]
theorem motzkinCentralMoment_zero (n : ℕ) : motzkinCentralMoment 0 n = 1 := by
  rw [motzkinCentralMoment_eq_sum_choose]
  simp

/-- First central moment of Motzkin excursion area vanishes. -/
@[simp, grind =]
theorem motzkinCentralMoment_one (n : ℕ) : motzkinCentralMoment 1 n = 0 := by
  rw [motzkinCentralMoment_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Variance identity for Motzkin excursion area in terms of the first two raw moments. -/
theorem motzkinCentralMoment_two (n : ℕ) :
    motzkinCentralMoment 2 n = motzkinRawMoment 2 n - (motzkinRawMoment 1 n) ^ 2 := by
  rw [motzkinCentralMoment_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, even_two, Even.neg_one_pow,
    motzkinRawMoment_zero, Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self, Nat.sub_self,
    pow_zero]
  ring

/-- Non-negativity of the Motzkin area variance for all `n`. -/
theorem motzkinCentralMoment_two_nonneg (n : ℕ) : 0 ≤ motzkinCentralMoment 2 n :=
  div_nonneg (Finset.sum_nonneg fun ω _ ↦ sq_nonneg ((ω.area : ℚ) - motzkinRawMoment 1 n))
    (Nat.cast_nonneg _)

/-- Strict positivity of the Motzkin area variance for `n ≥ 2`. -/
theorem motzkinCentralMoment_two_pos {n : ℕ} (hn : 2 ≤ n) : 0 < motzkinCentralMoment 2 n := by
  obtain ⟨ω₁, ω₂, hne⟩ := exists_motzkinPath_area_ne hn
  exact uniform_variance_pos (Nat.cast_pos.mpr (Nat.motzkin_pos n)) (Nat.cast_injective.ne hne)

/-- Centralized-scaled `r`-th moment of the area under a random Dyck excursion of semilength `n`. -/
noncomputable def dyckScaledCentralMoment (r n : ℕ) : ℝ :=
  (dyckCentralMoment r n : ℝ) / (Real.sqrt (dyckCentralMoment 2 n : ℝ)) ^ r

/-- Defining equation for `Papers.arxiv_2405_03079.dyckScaledCentralMoment`. -/
theorem dyckScaledCentralMoment_def (r n : ℕ) :
    dyckScaledCentralMoment r n =
      (dyckCentralMoment r n : ℝ) / (Real.sqrt (dyckCentralMoment 2 n : ℝ)) ^ r := by rfl

/-- Real-power expression for `Papers.arxiv_2405_03079.dyckScaledCentralMoment`. -/
theorem dyckScaledCentralMoment_eq_rpow (r n : ℕ) :
    dyckScaledCentralMoment r n =
      (dyckCentralMoment r n : ℝ) / ((dyckCentralMoment 2 n : ℝ) ^ ((r : ℝ) / 2)) := by
  rw [dyckScaledCentralMoment_def,
    sqrt_pow_eq_rpow (Rat.cast_nonneg.mpr (dyckCentralMoment_two_nonneg n))]

/-- Zeroth centralized-scaled moment of Dyck excursion area equals `1`. -/
@[simp, grind =]
theorem dyckScaledCentralMoment_zero (n : ℕ) : dyckScaledCentralMoment 0 n = 1 := by
  simp [dyckScaledCentralMoment_def]

/-- First centralized-scaled moment of Dyck excursion area vanishes. -/
@[simp, grind =]
theorem dyckScaledCentralMoment_one (n : ℕ) : dyckScaledCentralMoment 1 n = 0 := by
  simp [dyckScaledCentralMoment_def]

/-- Second centralized-scaled moment of Dyck excursion area equals `1` for `n ≥ 2`. -/
theorem dyckScaledCentralMoment_two {n : ℕ} (hn : 2 ≤ n) : dyckScaledCentralMoment 2 n = 1 := by
  have hpos : (0 : ℝ) < (dyckCentralMoment 2 n : ℝ) :=
    Rat.cast_pos.mpr (dyckCentralMoment_two_pos hn)
  rw [dyckScaledCentralMoment_def, Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- Centralized-scaled `r`-th moment of the area under a random Motzkin excursion of length `n`. -/
noncomputable def motzkinScaledCentralMoment (r n : ℕ) : ℝ :=
  (motzkinCentralMoment r n : ℝ) / (Real.sqrt (motzkinCentralMoment 2 n : ℝ)) ^ r

/-- Defining equation for `Papers.arxiv_2405_03079.motzkinScaledCentralMoment`. -/
theorem motzkinScaledCentralMoment_def (r n : ℕ) :
    motzkinScaledCentralMoment r n =
      (motzkinCentralMoment r n : ℝ) / (Real.sqrt (motzkinCentralMoment 2 n : ℝ)) ^ r := by rfl

/-- Real-power expression for `Papers.arxiv_2405_03079.motzkinScaledCentralMoment`. -/
theorem motzkinScaledCentralMoment_eq_rpow (r n : ℕ) :
    motzkinScaledCentralMoment r n =
      (motzkinCentralMoment r n : ℝ) / ((motzkinCentralMoment 2 n : ℝ) ^ ((r : ℝ) / 2)) := by
  rw [motzkinScaledCentralMoment_def,
    sqrt_pow_eq_rpow (Rat.cast_nonneg.mpr (motzkinCentralMoment_two_nonneg n))]

/-- Zeroth centralized-scaled moment of Motzkin excursion area equals `1`. -/
@[simp, grind =]
theorem motzkinScaledCentralMoment_zero (n : ℕ) : motzkinScaledCentralMoment 0 n = 1 := by
  simp [motzkinScaledCentralMoment_def]

/-- First centralized-scaled moment of Motzkin excursion area vanishes. -/
@[simp, grind =]
theorem motzkinScaledCentralMoment_one (n : ℕ) : motzkinScaledCentralMoment 1 n = 0 := by
  simp [motzkinScaledCentralMoment_def]

/-- Second centralized-scaled moment of Motzkin excursion area equals `1` for `n ≥ 2`. -/
theorem motzkinScaledCentralMoment_two {n : ℕ} (hn : 2 ≤ n) :
    motzkinScaledCentralMoment 2 n = 1 := by
  have hpos : (0 : ℝ) < (motzkinCentralMoment 2 n : ℝ) :=
    Rat.cast_pos.mpr (motzkinCentralMoment_two_pos hn)
  rw [motzkinScaledCentralMoment_def, Real.sq_sqrt hpos.le, div_self hpos.ne']

/-! ### Janson's recurrence $K_k$ and Brownian excursion area moments -/

/-- Janson's rational sequence $K_k$ governing the moments of the Brownian excursion area,
defined by $K_0 = -1 / 2$ and
$K_{k + 1} = \frac{3(k + 1) - 4}{4} K_k + \sum_{j = 1}^{k} K_j K_{k + 1 - j}$. -/
def jansonK : ℕ → ℚ
  | 0 => -1 / 2
  | k + 1 =>
      ((3 * ((k + 1 : ℕ) : ℚ) - 4) / 4) * jansonK k +
        ∑ j : Fin k, jansonK (j.1 + 1) * jansonK (k - j.1)

/-- Initial value `jansonK 0 = -1 / 2`. -/
@[simp, grind =]
theorem jansonK_zero : jansonK 0 = -1 / 2 := by rw [jansonK]

/-- Successor recurrence for `Papers.arxiv_2405_03079.jansonK` indexed over
`Finset.Ico 1 (k + 1)`. -/
theorem jansonK_succ (k : ℕ) :
    jansonK (k + 1) =
      ((3 * ((k + 1 : ℕ) : ℚ) - 4) / 4) * jansonK k +
        ∑ j ∈ Finset.Ico 1 (k + 1), jansonK j * jansonK (k + 1 - j) := by
  rw [jansonK]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Ico.mpr ⟨by omega, by have := i.isLt; omega⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun j hj ↦ ?_)
    (fun i _ ↦ by rw [show k + 1 - (i.1 + 1) = k - i.1 by omega])
  obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
  exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩

/-- Unshifted recurrence for `Papers.arxiv_2405_03079.jansonK` for every `k ≥ 1`. -/
theorem jansonK_eq_rec {k : ℕ} (hk : 1 ≤ k) :
    jansonK k =
      ((3 * (k : ℚ) - 4) / 4) * jansonK (k - 1) +
        ∑ j ∈ Finset.Ico 1 k, jansonK j * jansonK (k - j) := by
  cases k with
  | zero => omega
  | succ m => simpa using jansonK_succ m

/-- Exact value `jansonK 1 = 1 / 8`. -/
@[simp]
theorem jansonK_one : jansonK 1 = 1 / 8 := by
  rw [jansonK_succ 0]
  norm_num

/-- Exact value `jansonK 2 = 5 / 64`. -/
@[simp]
theorem jansonK_two : jansonK 2 = 5 / 64 := by
  rw [jansonK_succ 1, show Finset.Ico 1 2 = {1} from rfl, Finset.sum_singleton]
  norm_num

/-- Exact value `jansonK 3 = 15 / 128`. -/
@[simp]
theorem jansonK_three : jansonK 3 = 15 / 128 := by
  rw [jansonK_succ 2, show Finset.Ico 1 3 = {1, 2} from rfl]
  norm_num

/-- Exact value `jansonK 4 = 1105 / 4096`. -/
@[simp]
theorem jansonK_four : jansonK 4 = 1105 / 4096 := by
  rw [jansonK_succ 3, show Finset.Ico 1 4 = {1, 2, 3} from rfl]
  norm_num

/-- Exact value `jansonK 5 = 1695 / 2048`. -/
@[simp]
theorem jansonK_five : jansonK 5 = 1695 / 2048 := by
  rw [jansonK_succ 4, show Finset.Ico 1 5 = {1, 2, 3, 4} from rfl]
  norm_num

/-- Strict positivity of `jansonK k` for every `k ≥ 1`. -/
theorem jansonK_pos {k : ℕ} (hk : 1 ≤ k) : 0 < jansonK k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · omega
    · rw [jansonK_one]; norm_num
    · rw [jansonK_succ (m + 1)]
      have hm0 : (0 : ℚ) ≤ m := Nat.cast_nonneg m
      have hcoef : (0 : ℚ) < (3 * ((m + 1 + 1 : ℕ) : ℚ) - 4) / 4 := by push_cast; linarith
      have h1 : 0 < ((3 * ((m + 1 + 1 : ℕ) : ℚ) - 4) / 4) * jansonK (m + 1) :=
        mul_pos hcoef (ih (m + 1) (by omega) (by omega))
      have h2 : 0 ≤ ∑ j ∈ Finset.Ico 1 (m + 1 + 1), jansonK j * jansonK (m + 1 + 1 - j) := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        obtain ⟨hj1, hjm⟩ := Finset.mem_Ico.mp hj
        exact mul_nonneg (ih j hjm hj1).le (ih (m + 1 + 1 - j) (by omega) (by omega)).le
      exact add_pos_of_pos_of_nonneg h1 h2

/-- Raw `k`-th moment of the area under a standard Brownian excursion:
$\mathbb{E}[\mathcal{B}_{\mathrm{ex}}^k] =
\frac{4 \sqrt{\pi} 2^{-k / 2} k!}{\Gamma((3k - 1) / 2)} K_k$. -/
noncomputable def brownianExcursionMoment (k : ℕ) : ℝ :=
  (4 * Real.sqrt Real.pi * (2 : ℝ) ^ (-(k : ℝ) / 2) * (k ! : ℝ) /
    Real.Gamma ((3 * (k : ℝ) - 1) / 2)) * (jansonK k : ℝ)

/-- Defining equation for `Papers.arxiv_2405_03079.brownianExcursionMoment`. -/
theorem brownianExcursionMoment_def (k : ℕ) :
    brownianExcursionMoment k =
      (4 * Real.sqrt Real.pi * (2 : ℝ) ^ (-(k : ℝ) / 2) * (k ! : ℝ) /
        Real.Gamma ((3 * (k : ℝ) - 1) / 2)) * (jansonK k : ℝ) := by rfl

/-- Zeroth raw moment of the Brownian excursion area equals `1`. -/
@[simp, grind =]
theorem brownianExcursionMoment_zero : brownianExcursionMoment 0 = 1 := by
  rw [brownianExcursionMoment_def, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
    Nat.factorial_zero, Nat.cast_one, mul_zero, zero_sub, Real.Gamma_neg_one_half, jansonK_zero]
  push_cast
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  norm_num

/-- Mean of the Brownian excursion area: $\sqrt{\pi} / (2 \sqrt{2})$. -/
theorem brownianExcursionMoment_one :
    brownianExcursionMoment 1 = Real.sqrt Real.pi / (2 * Real.sqrt 2) := by
  rw [brownianExcursionMoment_def, Nat.cast_one, show (3 * (1 : ℝ) - 1) / 2 = 1 by norm_num,
    Real.Gamma_one, Nat.factorial_one, Nat.cast_one, jansonK_one,
    show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg zero_le_two,
    ← Real.sqrt_eq_rpow]
  push_cast
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hs2]
  norm_num

/-- Second raw moment of the Brownian excursion area: `5 / 12`. -/
theorem brownianExcursionMoment_two : brownianExcursionMoment 2 = 5 / 12 := by
  have hG1 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := by
    rw [show (1 / 2 : ℝ) = -(1 : ℝ) / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_neg_one_half]
    ring
  have hG3 : Real.Gamma (3 / 2 : ℝ) = (1 / 2) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG1]
  have hG5 : Real.Gamma ((3 * ((2 : ℕ) : ℝ) - 1) / 2) = (3 / 4) * Real.sqrt Real.pi := by
    rw [show (3 * ((2 : ℕ) : ℝ) - 1) / 2 = (3 / 2 : ℝ) + 1 by push_cast; norm_num,
      Real.Gamma_add_one (by norm_num), hG3]
    ring
  rw [brownianExcursionMoment_def, hG5, show -((2 : ℕ) : ℝ) / 2 = -1 by push_cast; norm_num,
    Real.rpow_neg_one, Nat.factorial_two, jansonK_two]
  push_cast
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  norm_num

/-- Strict positivity of the `k`-th Brownian excursion area moment for every `k`. -/
theorem brownianExcursionMoment_pos (k : ℕ) : 0 < brownianExcursionMoment k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · rw [brownianExcursionMoment_zero]; exact zero_lt_one
  · rw [brownianExcursionMoment_def]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have h2 : 0 < (2 : ℝ) ^ (-(k : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
    have hfac : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hG : 0 < Real.Gamma ((3 * (k : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hK : (0 : ℝ) < (jansonK k : ℝ) := Rat.cast_pos.mpr (jansonK_pos hk)
    positivity

/-- Central `r`-th moment (moment about the mean) of the Brownian excursion area. -/
noncomputable def brownianExcursionCentralMoment (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1),
    (r.choose j : ℝ) * (-1 : ℝ) ^ (r - j) *
      brownianExcursionMoment j * (brownianExcursionMoment 1) ^ (r - j)

/-- Defining equation for `Papers.arxiv_2405_03079.brownianExcursionCentralMoment`. -/
theorem brownianExcursionCentralMoment_def (r : ℕ) :
    brownianExcursionCentralMoment r =
      ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * (-1 : ℝ) ^ (r - j) *
          brownianExcursionMoment j * (brownianExcursionMoment 1) ^ (r - j) := by rfl

/-- Zeroth central moment of the Brownian excursion area equals `1`. -/
@[simp, grind =]
theorem brownianExcursionCentralMoment_zero : brownianExcursionCentralMoment 0 = 1 := by
  simp [brownianExcursionCentralMoment_def]

/-- First central moment of the Brownian excursion area vanishes. -/
@[simp, grind =]
theorem brownianExcursionCentralMoment_one : brownianExcursionCentralMoment 1 = 0 := by
  rw [brownianExcursionCentralMoment_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Variance of the Brownian excursion area: `(10 - 3 * π) / 24`. -/
theorem brownianExcursionCentralMoment_two :
    brownianExcursionCentralMoment 2 = (10 - 3 * Real.pi) / 24 := by
  have h2 : brownianExcursionCentralMoment 2 =
      brownianExcursionMoment 2 - (brownianExcursionMoment 1) ^ 2 := by
    rw [brownianExcursionCentralMoment_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, even_two, Even.neg_one_pow,
      brownianExcursionMoment_zero, Nat.choose_one_right, Nat.cast_ofNat, Nat.choose_self,
      Nat.sub_self, pow_zero]
    ring
  rw [h2, brownianExcursionMoment_two, brownianExcursionMoment_one, div_pow, mul_pow,
    Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt zero_le_two]
  ring

/-- Strict positivity of the variance of the Brownian excursion area. -/
theorem brownianExcursionCentralMoment_two_pos : 0 < brownianExcursionCentralMoment 2 := by
  rw [brownianExcursionCentralMoment_two]
  have hpi := Real.pi_lt_d2
  linarith

/-- Centralized-scaled `r`-th moment of the Brownian excursion area. -/
noncomputable def brownianExcursionScaledCentralMoment (r : ℕ) : ℝ :=
  brownianExcursionCentralMoment r / (Real.sqrt (brownianExcursionCentralMoment 2)) ^ r

/-- Defining equation for `Papers.arxiv_2405_03079.brownianExcursionScaledCentralMoment`. -/
theorem brownianExcursionScaledCentralMoment_def (r : ℕ) :
    brownianExcursionScaledCentralMoment r =
      brownianExcursionCentralMoment r / (Real.sqrt (brownianExcursionCentralMoment 2)) ^ r := by
  rfl

/-- Real-power expression for `Papers.arxiv_2405_03079.brownianExcursionScaledCentralMoment`. -/
theorem brownianExcursionScaledCentralMoment_eq_rpow (r : ℕ) :
    brownianExcursionScaledCentralMoment r =
      brownianExcursionCentralMoment r / ((brownianExcursionCentralMoment 2) ^ ((r : ℝ) / 2)) := by
  rw [brownianExcursionScaledCentralMoment_def,
    sqrt_pow_eq_rpow brownianExcursionCentralMoment_two_pos.le]

/-- Zeroth centralized-scaled moment of the Brownian excursion area equals `1`. -/
@[simp, grind =]
theorem brownianExcursionScaledCentralMoment_zero :
    brownianExcursionScaledCentralMoment 0 = 1 := by
  simp [brownianExcursionScaledCentralMoment_def]

/-- First centralized-scaled moment of the Brownian excursion area vanishes. -/
@[simp, grind =]
theorem brownianExcursionScaledCentralMoment_one : brownianExcursionScaledCentralMoment 1 = 0 := by
  simp [brownianExcursionScaledCentralMoment_def]

/-- Second centralized-scaled moment of the Brownian excursion area equals `1`. -/
@[simp, grind =]
theorem brownianExcursionScaledCentralMoment_two : brownianExcursionScaledCentralMoment 2 = 1 := by
  have hpos := brownianExcursionCentralMoment_two_pos
  rw [brownianExcursionScaledCentralMoment_def, Real.sq_sqrt hpos.le, div_self hpos.ne']

end Papers.arxiv_2405_03079
