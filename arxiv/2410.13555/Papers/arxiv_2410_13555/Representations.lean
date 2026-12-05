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

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2410_13555.SeriesBridge

import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre

/-!
# Ternary Polygonal Representation Counts, Generating Functions, and Classical Positivity

Canonical polygonal evaluators (`sqVal`, `triVal`, `pentVal`, `octVal`), all 20 ternary
representation counts from Section 5, finite-preimage positivity criteria, `ℤ⟦X⟧`
generating-function bridges via `PowerSeries.expand`, open-disc evaluation and modular dissection
extractors, and classical positivity theorems via the Gauss–Legendre Three-Square Theorem.

## Main declarations

* `sqVal`, `triVal`, `pentVal`, `octVal`: canonical polygonal evaluators.
* `repCount`, `repCount_neg`, `repCount_eq_zero_of_not_dvd`, `repCount_pos_iff`: generic
  ternary representation count, vanishing, and positivity lemmas.
* `r`, `T`, `P`, `G`, `Rt`, `Rp`, `Rg`, `Tp`, `Tg`, `rT`, `rP`, `rG`, `pG`, `tP`, `tG`, `Pg`,
  `rtp`, `rtg`, `rpg`, `tpg`: all 20 ternary counts, with `*_pos_iff` and `coeff_*` bridges.
* `repCount_eq_coeff_expand_mul`, `coeff_X_pow_mul_eq_zero_of_lt`, `coeff_sub_cast_nat`,
  `coeff_X_pow_mul_sub`: `ℤ⟦X⟧` generating-function and shifted-coefficient bridges.
* `map_int_expand`, `onOpenDisc_*`, `evalAt_*`, `coeff_dissect_*`: open-disc evaluation and
  modular dissection extractors.
* `gauss_three_triangular`, `sun_sq_two_triangular`, `exists_sq_sq_four_tri_four_mul_add_one`,
  `exists_sq_two_sq_four_sq_two_mul_add_one`: Gauss, Sun, and Panaitopol positivity theorems.

## Source correspondence

* `pro-3theta-repers.tex` (`arXiv:2410.13555v1`): Section 5
  (`\label{Applications}`, lines 822–847) and Section 1 classical results (Gauss, Sun, Liouville,
  Panaitopol).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_13555

open PowerSeries PaperLib

/-! ### Canonical Polygonal Evaluators and Generic Representation Count -/

/-- Canonical square evaluator $x \mapsto x^2 \in \mathbb{N}$ on `ℤ`. -/
def sqVal (x : ℤ) : ℕ := x.natAbs ^ 2
theorem sqVal_def (x : ℤ) : sqVal x = x.natAbs ^ 2 := rfl
/-- Integer cast of `sqVal x` equals $x^2$. -/
@[simp] theorem coe_sqVal (x : ℤ) : (sqVal x : ℤ) = x ^ 2 := by
  rw [sqVal_def, Nat.cast_pow, Int.natCast_natAbs, sq_abs]

/-- Canonical triangular-number evaluator $t_n = n(n+1)/2$ on `ℕ`. -/
def triVal (n : ℕ) : ℕ := Nat.polygonalNumber 3 n
theorem triVal_def (n : ℕ) : triVal n = Nat.polygonalNumber 3 n := rfl
/-- Closed formula `triVal n = n * (n + 1) / 2`. -/
theorem triVal_eq (n : ℕ) : triVal n = n * (n + 1) / 2 := Nat.polygonalNumber_three_left n

/-- Every $n(n+1)/2$ ($n \in \mathbb{Z}$) equals `triVal m` for some $m \in \mathbb{N}$. -/
theorem triVal_int (n : ℤ) : ∃ m : ℕ, (triVal m : ℤ) = n * (n + 1) / 2 := by
  refine ⟨if 0 ≤ n then n.toNat else (-n - 1).toNat, ?_⟩; rw [triVal_eq]
  split_ifs with hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn; simp [Int.toNat_natCast, Int.natCast_ediv]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
    rw [hk, Int.toNat_natCast, show n = -((k : ℤ) + 1) by omega,
      show (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) + 1) = ((k * (k + 1) : ℕ) : ℤ) by push_cast; ring]
    exact_mod_cast (Int.natCast_ediv (k * (k + 1)) 2).symm

/-- Canonical generalized pentagonal evaluator $p_n = n(3n+1)/2 \in \mathbb{N}$ on `ℤ`. -/
def pentVal (n : ℤ) : ℕ := (Nat.genPolygonal 5 (-n)).toNat
theorem pentVal_def (n : ℤ) : pentVal n = (Nat.genPolygonal 5 (-n)).toNat := rfl
/-- Integer cast of `pentVal n` equals `Nat.genPolygonal 5 (-n)`. -/
theorem coe_pentVal (n : ℤ) : (pentVal n : ℤ) = Nat.genPolygonal 5 (-n) :=
  Int.toNat_of_nonneg (Nat.genPolygonal_nonneg (by decide : 3 ≤ 5) (-n))
/-- Closed formula `(pentVal n : ℤ) = n * (3 * n + 1) / 2`. -/
theorem pentVal_eq (n : ℤ) : (pentVal n : ℤ) = n * (3 * n + 1) / 2 := by
  rw [coe_pentVal, Nat.genPolygonal_five_eq]; congr 1; ring

/-- Canonical generalized octagonal evaluator $g_n = n(3n+2) \in \mathbb{N}$ on `ℤ`. -/
def octVal (n : ℤ) : ℕ := (Nat.genPolygonal 8 (-n)).toNat
theorem octVal_def (n : ℤ) : octVal n = (Nat.genPolygonal 8 (-n)).toNat := rfl
/-- Integer cast of `octVal n` equals `Nat.genPolygonal 8 (-n)`. -/
theorem coe_octVal (n : ℤ) : (octVal n : ℤ) = Nat.genPolygonal 8 (-n) :=
  Int.toNat_of_nonneg (Nat.genPolygonal_nonneg (by decide : 3 ≤ 8) (-n))
/-- Closed formula `(octVal n : ℤ) = n * (3 * n + 2)`. -/
theorem octVal_eq (n : ℤ) : (octVal n : ℤ) = n * (3 * n + 2) := by
  rw [coe_octVal, Nat.genPolygonal_eight_eq]; ring

private lemma pentVal_eq_pentagonal (n : ℤ) : pentVal n = pentagonal (-n) := by
  rw [← Int.ofNat_inj, pentVal_eq, natCast_pentagonal]; congr 1; ring

private lemma octVal_eq_toNat (n : ℤ) : octVal n = (n * (3 * n + 2)).toNat := by
  rw [← Int.ofNat_inj, octVal_eq, Int.toNat_of_nonneg]
  rcases le_or_gt 0 n with h | h <;> nlinarith

private lemma mem_Icc_of_sqVal_le {k : ℕ} {x : ℤ} (hx : sqVal x ≤ k) :
    x ∈ Finset.Icc (-(k : ℤ)) k := by
  have h1 : x.natAbs ≤ sqVal x := Nat.le_self_pow two_ne_zero _
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma mem_range_of_triVal_le {k n : ℕ} (hn : triVal n ≤ k) :
    n ∈ Finset.range (k + 1) := by
  rw [Finset.mem_range]; rw [triVal_eq] at hn
  have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n)); nlinarith

private lemma mem_Icc_of_pentVal_le {k : ℕ} {x : ℤ} (hx : pentVal x ≤ k) :
    x ∈ Finset.Icc (-(k : ℤ)) k := by
  have h2 : 2 * (pentVal x : ℤ) = x * (3 * x + 1) := by
    rw [coe_pentVal, Nat.two_mul_genPolygonal]; ring
  exact Finset.mem_Icc.mpr ⟨by rcases le_or_gt x (-1) with h | h <;> nlinarith,
    by rcases le_or_gt x 0 with h | h <;> nlinarith⟩

private lemma mem_Icc_of_octVal_le {k : ℕ} {x : ℤ} (hx : octVal x ≤ k) :
    x ∈ Finset.Icc (-(k : ℤ)) k := by
  have := octVal_eq x
  exact Finset.mem_Icc.mpr ⟨by rcases le_or_gt x (-1) with h | h <;> nlinarith,
    by rcases le_or_gt x 0 with h | h <;> nlinarith⟩

section RepCount
variable {σ₁ σ₂ σ₃ : Type*} (f₁ : σ₁ → ℕ) (f₂ : σ₂ → ℕ) (f₃ : σ₃ → ℕ) (a₁ a₂ a₃ : ℕ)

/-- Generic ternary representation count
$|\{(x_1, x_2, x_3) \mid a_1 f_1(x_1) + a_2 f_2(x_2) + a_3 f_3(x_3) = N\}|$. -/
noncomputable def repCount (N : ℤ) : ℕ :=
  Set.ncard { p : σ₁ × σ₂ × σ₃ | ((a₁ * f₁ p.1 + a₂ * f₂ p.2.1 + a₃ * f₃ p.2.2 : ℕ) : ℤ) = N }

theorem repCount_def (N : ℤ) :
    repCount f₁ f₂ f₃ a₁ a₂ a₃ N = Set.ncard { p : σ₁ × σ₂ × σ₃ |
      ((a₁ * f₁ p.1 + a₂ * f₂ p.2.1 + a₃ * f₃ p.2.2 : ℕ) : ℤ) = N } := rfl

/-- Any ternary representation count vanishes at negative $N < 0$. -/
theorem repCount_neg {N : ℤ} (hN : N < 0) : repCount f₁ f₂ f₃ a₁ a₂ a₃ N = 0 := by
  rw [repCount_def, ← Set.ncard_empty (σ₁ × σ₂ × σ₃)]; congr 1
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ (hp : _ = N) ↦ by omega

end RepCount

/-- If `m` divides `a₁`, `a₂`, and `a₃`, and `¬ (m : ℤ) ∣ N`, then `repCount` vanishes at `N`. -/
theorem repCount_eq_zero_of_not_dvd {σ₁ σ₂ σ₃ : Type*} (f₁ : σ₁ → ℕ) (f₂ : σ₂ → ℕ)
    (f₃ : σ₃ → ℕ) {a₁ a₂ a₃ m : ℕ} (hm₁ : m ∣ a₁) (hm₂ : m ∣ a₂) (hm₃ : m ∣ a₃) {N : ℤ}
    (hN : ¬ (m : ℤ) ∣ N) : repCount f₁ f₂ f₃ a₁ a₂ a₃ N = 0 := by
  rw [repCount_def, ← Set.ncard_empty (σ₁ × σ₂ × σ₃)]; congr 1
  refine Set.eq_empty_iff_forall_notMem.mpr fun p (hp : _ = N) ↦ hN ?_
  rw [← hp]; exact_mod_cast dvd_add (dvd_add (dvd_mul_of_dvd_left hm₁ _)
    (dvd_mul_of_dvd_left hm₂ _)) (dvd_mul_of_dvd_left hm₃ _)

/-- Positivity of a bounded ternary representation count is equivalent to representability. -/
theorem repCount_pos_iff {σ₁ σ₂ σ₃ : Type*} {f₁ : σ₁ → ℕ} {f₂ : σ₂ → ℕ} {f₃ : σ₃ → ℕ}
    {B₁ : ℕ → Finset σ₁} {B₂ : ℕ → Finset σ₂} {B₃ : ℕ → Finset σ₃}
    (hB₁ : ∀ {k : ℕ} {x : σ₁}, f₁ x ≤ k → x ∈ B₁ k)
    (hB₂ : ∀ {k : ℕ} {x : σ₂}, f₂ x ≤ k → x ∈ B₂ k)
    (hB₃ : ∀ {k : ℕ} {x : σ₃}, f₃ x ≤ k → x ∈ B₃ k)
    {a₁ a₂ a₃ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (N : ℕ) :
    0 < repCount f₁ f₂ f₃ a₁ a₂ a₃ (N : ℤ) ↔ ∃ l m n, a₁ * f₁ l + a₂ * f₂ m + a₃ * f₃ n = N := by
  rw [repCount_def]
  have hsub : { p : σ₁ × σ₂ × σ₃ |
      ((a₁ * f₁ p.1 + a₂ * f₂ p.2.1 + a₃ * f₃ p.2.2 : ℕ) : ℤ) = (N : ℤ) } ⊆
      ↑(B₁ N ×ˢ (B₂ N ×ˢ B₃ N)) := by
    rintro ⟨x, y, z⟩ (hp : _ = (N : ℤ)); rw [Int.ofNat_inj] at hp
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe]
    exact ⟨hB₁ (by nlinarith), hB₂ (by nlinarith), hB₃ (by nlinarith)⟩
  rw [Set.ncard_pos ((B₁ N ×ˢ (B₂ N ×ˢ B₃ N)).finite_toSet.subset hsub)]
  exact ⟨fun ⟨⟨l, m, n⟩, hp⟩ ↦ ⟨l, m, n, Int.ofNat.inj hp⟩,
    fun ⟨l, m, n, hp⟩ ↦ ⟨(l, m, n), congrArg Nat.cast hp⟩⟩

/-! ### The 20 Section 5 Ternary Representation Counts -/

section Counts
variable (a₁ a₂ a₃ : ℕ) (N : ℤ)

/-- Count of $N$ as $a_1 l^2 + a_2 m^2 + a_3 n^2$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def r : ℕ := repCount sqVal sqVal sqVal a₁ a₂ a₃ N
theorem r_def : r a₁ a₂ a₃ N = repCount sqVal sqVal sqVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 t_l + a_2 t_m + a_3 t_n$ ($l, m, n \in \mathbb{N}_0$). -/
noncomputable def T : ℕ := repCount triVal triVal triVal a₁ a₂ a₃ N
theorem T_def : T a₁ a₂ a₃ N = repCount triVal triVal triVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 p_l + a_2 p_m + a_3 p_n$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def P : ℕ := repCount pentVal pentVal pentVal a₁ a₂ a₃ N
theorem P_def : P a₁ a₂ a₃ N = repCount pentVal pentVal pentVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 g_l + a_2 g_m + a_3 g_n$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def G : ℕ := repCount octVal octVal octVal a₁ a₂ a₃ N
theorem G_def : G a₁ a₂ a₃ N = repCount octVal octVal octVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 l^2 + a_2 m^2 + a_3 t_n$ ($l,m \in \mathbb{Z}, n \in \mathbb{N}_0$). -/
noncomputable def Rt : ℕ := repCount sqVal sqVal triVal a₁ a₂ a₃ N
theorem Rt_def : Rt a₁ a₂ a₃ N = repCount sqVal sqVal triVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 l^2 + a_2 m^2 + a_3 p_n$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def Rp : ℕ := repCount sqVal sqVal pentVal a₁ a₂ a₃ N
theorem Rp_def : Rp a₁ a₂ a₃ N = repCount sqVal sqVal pentVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 l^2 + a_2 m^2 + a_3 g_n$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def Rg : ℕ := repCount sqVal sqVal octVal a₁ a₂ a₃ N
theorem Rg_def : Rg a₁ a₂ a₃ N = repCount sqVal sqVal octVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 t_l + a_2 t_m + a_3 p_n$ ($l,m \in \mathbb{N}_0, n \in \mathbb{Z}$). -/
noncomputable def Tp : ℕ := repCount triVal triVal pentVal a₁ a₂ a₃ N
theorem Tp_def : Tp a₁ a₂ a₃ N = repCount triVal triVal pentVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 t_l + a_2 t_m + a_3 g_n$ ($l,m \in \mathbb{N}_0, n \in \mathbb{Z}$). -/
noncomputable def Tg : ℕ := repCount triVal triVal octVal a₁ a₂ a₃ N
theorem Tg_def : Tg a₁ a₂ a₃ N = repCount triVal triVal octVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 l^2 + a_2 t_m + a_3 t_n$ ($l \in \mathbb{Z}, m,n \in \mathbb{N}_0$). -/
noncomputable def rT : ℕ := repCount sqVal triVal triVal a₁ a₂ a₃ N
theorem rT_def : rT a₁ a₂ a₃ N = repCount sqVal triVal triVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 l^2 + a_2 p_m + a_3 p_n$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def rP : ℕ := repCount sqVal pentVal pentVal a₁ a₂ a₃ N
theorem rP_def : rP a₁ a₂ a₃ N = repCount sqVal pentVal pentVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 l^2 + a_2 g_m + a_3 g_n$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def rG : ℕ := repCount sqVal octVal octVal a₁ a₂ a₃ N
theorem rG_def : rG a₁ a₂ a₃ N = repCount sqVal octVal octVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 p_l + a_2 g_m + a_3 g_n$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def pG : ℕ := repCount pentVal octVal octVal a₁ a₂ a₃ N
theorem pG_def : pG a₁ a₂ a₃ N = repCount pentVal octVal octVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 t_l + a_2 p_m + a_3 p_n$ ($l \in \mathbb{N}_0, m,n \in \mathbb{Z}$). -/
noncomputable def tP : ℕ := repCount triVal pentVal pentVal a₁ a₂ a₃ N
theorem tP_def : tP a₁ a₂ a₃ N = repCount triVal pentVal pentVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 t_l + a_2 g_m + a_3 g_n$ ($l \in \mathbb{N}_0, m,n \in \mathbb{Z}$). -/
noncomputable def tG : ℕ := repCount triVal octVal octVal a₁ a₂ a₃ N
theorem tG_def : tG a₁ a₂ a₃ N = repCount triVal octVal octVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 p_l + a_2 p_m + a_3 g_n$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def Pg : ℕ := repCount pentVal pentVal octVal a₁ a₂ a₃ N
theorem Pg_def : Pg a₁ a₂ a₃ N = repCount pentVal pentVal octVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 l^2 + a_2 t_m + a_3 p_n$ ($l,n \in \mathbb{Z}, m \in \mathbb{N}_0$). -/
noncomputable def rtp : ℕ := repCount sqVal triVal pentVal a₁ a₂ a₃ N
theorem rtp_def : rtp a₁ a₂ a₃ N = repCount sqVal triVal pentVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 l^2 + a_2 t_m + a_3 g_n$ ($l,n \in \mathbb{Z}, m \in \mathbb{N}_0$). -/
noncomputable def rtg : ℕ := repCount sqVal triVal octVal a₁ a₂ a₃ N
theorem rtg_def : rtg a₁ a₂ a₃ N = repCount sqVal triVal octVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 l^2 + a_2 p_m + a_3 g_n$ ($l, m, n \in \mathbb{Z}$). -/
noncomputable def rpg : ℕ := repCount sqVal pentVal octVal a₁ a₂ a₃ N
theorem rpg_def : rpg a₁ a₂ a₃ N = repCount sqVal pentVal octVal a₁ a₂ a₃ N := rfl
/-- Count of $N$ as $a_1 t_l + a_2 p_m + a_3 g_n$ ($l \in \mathbb{N}_0, m,n \in \mathbb{Z}$). -/
noncomputable def tpg : ℕ := repCount triVal pentVal octVal a₁ a₂ a₃ N
theorem tpg_def : tpg a₁ a₂ a₃ N = repCount triVal pentVal octVal a₁ a₂ a₃ N := rfl

end Counts

section PosIff
variable {a₁ a₂ a₃ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (N : ℕ)
include ha₁ ha₂ ha₃

theorem r_pos_iff :
    0 < r a₁ a₂ a₃ N ↔ ∃ l m n : ℤ, a₁ * sqVal l + a₂ * sqVal m + a₃ * sqVal n = N :=
  repCount_pos_iff mem_Icc_of_sqVal_le mem_Icc_of_sqVal_le mem_Icc_of_sqVal_le ha₁ ha₂ ha₃ N
theorem T_pos_iff :
    0 < T a₁ a₂ a₃ N ↔ ∃ l m n : ℕ, a₁ * triVal l + a₂ * triVal m + a₃ * triVal n = N :=
  repCount_pos_iff mem_range_of_triVal_le mem_range_of_triVal_le mem_range_of_triVal_le
    ha₁ ha₂ ha₃ N
theorem Rt_pos_iff :
    0 < Rt a₁ a₂ a₃ N ↔ ∃ (l m : ℤ) (n : ℕ), a₁ * sqVal l + a₂ * sqVal m + a₃ * triVal n = N :=
  repCount_pos_iff mem_Icc_of_sqVal_le mem_Icc_of_sqVal_le mem_range_of_triVal_le ha₁ ha₂ ha₃ N
theorem rT_pos_iff :
    0 < rT a₁ a₂ a₃ N ↔ ∃ (l : ℤ) (m n : ℕ), a₁ * sqVal l + a₂ * triVal m + a₃ * triVal n = N :=
  repCount_pos_iff mem_Icc_of_sqVal_le mem_range_of_triVal_le mem_range_of_triVal_le ha₁ ha₂ ha₃ N
theorem tG_pos_iff :
    0 < tG a₁ a₂ a₃ N ↔ ∃ (l : ℕ) (m n : ℤ), a₁ * triVal l + a₂ * octVal m + a₃ * octVal n = N :=
  repCount_pos_iff mem_range_of_triVal_le mem_Icc_of_octVal_le mem_Icc_of_octVal_le
    ha₁ ha₂ ha₃ N
theorem pG_pos_iff :
    0 < pG a₁ a₂ a₃ N ↔ ∃ l m n : ℤ, a₁ * pentVal l + a₂ * octVal m + a₃ * octVal n = N :=
  repCount_pos_iff mem_Icc_of_pentVal_le mem_Icc_of_octVal_le mem_Icc_of_octVal_le ha₁ ha₂ ha₃ N
theorem rtg_pos_iff : 0 < rtg a₁ a₂ a₃ N ↔
    ∃ (l : ℤ) (m : ℕ) (n : ℤ), a₁ * sqVal l + a₂ * triVal m + a₃ * octVal n = N :=
  repCount_pos_iff mem_Icc_of_sqVal_le mem_range_of_triVal_le mem_Icc_of_octVal_le ha₁ ha₂ ha₃ N
theorem rpg_pos_iff :
    0 < rpg a₁ a₂ a₃ N ↔ ∃ l m n : ℤ, a₁ * sqVal l + a₂ * pentVal m + a₃ * octVal n = N :=
  repCount_pos_iff mem_Icc_of_sqVal_le mem_Icc_of_pentVal_le mem_Icc_of_octVal_le ha₁ ha₂ ha₃ N
theorem Rp_pos_iff :
    0 < Rp a₁ a₂ a₃ N ↔ ∃ l m n : ℤ, a₁ * sqVal l + a₂ * sqVal m + a₃ * pentVal n = N :=
  repCount_pos_iff mem_Icc_of_sqVal_le mem_Icc_of_sqVal_le mem_Icc_of_pentVal_le ha₁ ha₂ ha₃ N

end PosIff

/-! ### PowerSeries Generating-Function Bridges (`ℤ⟦X⟧`) -/

private lemma coeff_mul_eq_sum_ite {α β : Type*} {F G : ℤ⟦X⟧} {s : Finset α} {t : Finset β}
    {g : α → ℕ} {h : β → ℕ} {N : ℕ}
    (hF : ∀ n ≤ N, coeff n F = ∑ x ∈ s, if g x = n then (1 : ℤ) else 0)
    (hG : ∀ n ≤ N, coeff n G = ∑ y ∈ t, if h y = n then (1 : ℤ) else 0) :
    ∀ m ≤ N, coeff m (F * G) = ∑ p ∈ s ×ˢ t, if g p.1 + h p.2 = m then (1 : ℤ) else 0 := by
  intro m hm; rw [coeff_mul, Finset.sum_product]
  have hrew : ∀ q ∈ Finset.antidiagonal m, coeff q.1 F * coeff q.2 G = ∑ x ∈ s, ∑ y ∈ t,
      (if g x = q.1 then (1 : ℤ) else 0) * (if h y = q.2 then 1 else 0) := fun q hq ↦ by
    rw [Finset.mem_antidiagonal] at hq
    rw [hF q.1 (by omega), hG q.2 (by omega), Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum ..
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hsum : g x + h y = m
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hsum hc, Finset.sum_eq_single (g x, h y)
      (fun q _ hne ↦ by
        rcases eq_or_ne (g x) q.1 with h1 | h1 <;> rcases eq_or_ne (h y) q.2 with h2 | h2 <;>
          first | exact absurd (Prod.ext h1.symm h2.symm) hne | simp [h1, h2])
      (fun hn ↦ absurd (Finset.mem_antidiagonal.mpr hsum) hn)]
    simp
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hsum]
    refine Finset.sum_eq_zero fun q hq ↦ ?_; rw [Finset.mem_antidiagonal] at hq
    rcases eq_or_ne (g x) q.1 with h1 | h1 <;> [simp [h1, show h y ≠ q.2 by omega]; simp [h1]]

private lemma coeff_expand_eq_sum_ite {σ : Type*} {f : σ → ℕ} {B : ℕ → Finset σ}
    (hB : ∀ {k : ℕ} {x : σ}, f x ≤ k → x ∈ B k) {F : ℤ⟦X⟧}
    (hF : ∀ k : ℕ, coeff k F = (((B k).filter fun x ↦ f x = k).card : ℤ))
    {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    ∀ n ≤ N, coeff n (expand a ha F) = ∑ x ∈ B N, if a * f x = n then (1 : ℤ) else 0 := by
  intro n hn; classical
  have hcard : (∑ x ∈ B N, if a * f x = n then (1 : ℤ) else 0) =
      (((B N).filter fun x ↦ a * f x = n).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [coeff_expand, hcard]
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    have hkN : k ≤ N := by have := Nat.pos_of_ne_zero ha; nlinarith
    rw [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero ha), hF k]; congr 2; ext x
    simp only [Finset.mem_filter, mul_eq_mul_left_iff, ha, or_false]
    exact ⟨fun ⟨_, hfx⟩ ↦ ⟨hB (hfx.le.trans hkN), hfx⟩, fun ⟨_, hfx⟩ ↦ ⟨hB hfx.le, hfx⟩⟩
  · rw [Finset.filter_eq_empty_iff.mpr (fun x _ hx ↦ hd ⟨f x, hx.symm⟩),
      Finset.card_empty, Nat.cast_zero]

/-- General `ℤ⟦X⟧` generating-function bridge for bounded ternary representation counts. -/
theorem repCount_eq_coeff_expand_mul {σ₁ σ₂ σ₃ : Type*} {f₁ : σ₁ → ℕ} {f₂ : σ₂ → ℕ}
    {f₃ : σ₃ → ℕ} {B₁ : ℕ → Finset σ₁} {B₂ : ℕ → Finset σ₂} {B₃ : ℕ → Finset σ₃}
    (hB₁ : ∀ {k : ℕ} {x : σ₁}, f₁ x ≤ k → x ∈ B₁ k)
    (hB₂ : ∀ {k : ℕ} {x : σ₂}, f₂ x ≤ k → x ∈ B₂ k)
    (hB₃ : ∀ {k : ℕ} {x : σ₃}, f₃ x ≤ k → x ∈ B₃ k)
    {F₁ F₂ F₃ : ℤ⟦X⟧}
    (hF₁ : ∀ k : ℕ, coeff k F₁ = (((B₁ k).filter fun x ↦ f₁ x = k).card : ℤ))
    (hF₂ : ∀ k : ℕ, coeff k F₂ = (((B₂ k).filter fun x ↦ f₂ x = k).card : ℤ))
    (hF₃ : ∀ k : ℕ, coeff k F₃ = (((B₃ k).filter fun x ↦ f₃ x = k).card : ℤ))
    {a₁ a₂ a₃ : ℕ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (N : ℕ) :
    (repCount f₁ f₂ f₃ a₁ a₂ a₃ (N : ℤ) : ℤ) =
      coeff N (expand a₁ ha₁ F₁ * expand a₂ ha₂ F₂ * expand a₃ ha₃ F₃) := by
  classical
  have h123 := coeff_mul_eq_sum_ite (coeff_expand_eq_sum_ite hB₁ hF₁ ha₁ N)
    (coeff_mul_eq_sum_ite (coeff_expand_eq_sum_ite hB₂ hF₂ ha₂ N)
      (coeff_expand_eq_sum_ite hB₃ hF₃ ha₃ N)) N le_rfl
  rw [mul_assoc, h123]
  have hfilt :
      { p : σ₁ × σ₂ × σ₃ | ((a₁ * f₁ p.1 + a₂ * f₂ p.2.1 + a₃ * f₃ p.2.2 : ℕ) : ℤ) = (N : ℤ) } =
        ↑((B₁ N ×ˢ (B₂ N ×ˢ B₃ N)).filter
          fun p ↦ a₁ * f₁ p.1 + (a₂ * f₂ p.2.1 + a₃ * f₃ p.2.2) = N) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Int.ofNat_inj, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product]
    refine ⟨fun hp ↦ ?_, fun ⟨_, hp⟩ ↦ by omega⟩
    have := Nat.pos_of_ne_zero ha₁; have := Nat.pos_of_ne_zero ha₂; have := Nat.pos_of_ne_zero ha₃
    refine ⟨⟨hB₁ (by nlinarith), hB₂ (by nlinarith), hB₃ (by nlinarith)⟩, by omega⟩
  rw [repCount_def, hfilt, Set.ncard_coe_finset, Finset.card_filter]; push_cast; rfl

private lemma coeff_ramanujanPhi_eq_card (k : ℕ) :
    coeff k (ramanujanPhi ℤ) =
      (((Finset.Icc (-(k : ℤ)) k).filter fun x ↦ sqVal x = k).card : ℤ) := by
  rw [coeff_ramanujanPhi]; split_ifs with hk0 hsq
  · subst hk0
    have hf : (Finset.Icc (-(0 : ℕ) : ℤ) (0 : ℕ)).filter (fun x ↦ sqVal x = 0) = {0} := by
      ext x; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      exact ⟨fun h ↦ by omega, fun h ↦ by subst h; simp [sqVal]⟩
    rw [hf, Finset.card_singleton, Nat.cast_one]
  · set m : ℕ := Nat.sqrt k
    have hm0 : m ≠ 0 := fun h ↦ hk0 (by rw [← hsq, h]; norm_num)
    have hle : m ≤ k := Nat.sqrt_le_self k
    have hf : (Finset.Icc (-(k : ℤ)) k).filter (fun x ↦ sqVal x = k) = {(m : ℤ), -(m : ℤ)} := by
      ext x; rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun h ↦ ?_⟩
      · have habs : x.natAbs = m := Nat.pow_left_injective two_ne_zero (hx.trans hsq.symm)
        rcases Int.natAbs_eq x with h1 | h1 <;> [left; right] <;> omega
      · rcases h with rfl | rfl <;> exact ⟨⟨by omega, by omega⟩, by simpa [sqVal] using hsq⟩
    rw [hf, Finset.card_pair (by omega : (m : ℤ) ≠ -(m : ℤ))]; norm_num
  · rw [Finset.filter_eq_empty_iff.mpr (fun x _ (h : x.natAbs ^ 2 = k) ↦ hsq
      (by rw [← h, show x.natAbs ^ 2 = x.natAbs * x.natAbs from sq _, Nat.sqrt_eq, sq])),
      Finset.card_empty, Nat.cast_zero]

private lemma coeff_eq_card_of_injective {σ : Type*} {f : σ → ℕ} (hf_inj : Function.Injective f)
    {B : ℕ → Finset σ} (hB : ∀ {k : ℕ} {x : σ}, f x ≤ k → x ∈ B k) {F : ℤ⟦X⟧}
    (h1 : ∀ x : σ, coeff (f x) F = 1) (h0 : ∀ k : ℕ, (∀ x : σ, f x ≠ k) → coeff k F = 0)
    (k : ℕ) : coeff k F = (((B k).filter fun x ↦ f x = k).card : ℤ) := by
  classical
  by_cases hx : ∃ x : σ, f x = k
  · obtain ⟨x, rfl⟩ := hx
    have hflt : (B (f x)).filter (fun y ↦ f y = f x) = {x} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun hy ↦ hf_inj hy.2, fun hy ↦ hy ▸ ⟨hB le_rfl, rfl⟩⟩
    rw [hflt, Finset.card_singleton, Nat.cast_one, h1 x]
  · rw [h0 k fun x hfx ↦ hx ⟨x, hfx⟩, Finset.filter_eq_empty_iff.mpr (fun y _ hy ↦ hx ⟨y, hy⟩),
      Finset.card_empty, Nat.cast_zero]

private lemma triVal_injective : Function.Injective triVal := by
  intro a b h; rw [triVal_eq, triVal_eq] at h
  have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
  have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self b)); nlinarith

private lemma pentVal_injective : Function.Injective pentVal := by
  intro x y h
  have h1 : 2 * (pentVal x : ℤ) = x * (3 * x + 1) := by
    rw [coe_pentVal, Nat.two_mul_genPolygonal]; ring
  have h2 : 2 * (pentVal y : ℤ) = y * (3 * y + 1) := by
    rw [coe_pentVal, Nat.two_mul_genPolygonal]; ring
  have hmul : x * (3 * x + 1) = y * (3 * y + 1) := by omega
  rcases mul_eq_zero.mp (show (x - y) * (3 * (x + y) + 1) = 0 by linear_combination hmul) with
    hd | hd <;> omega

private lemma octVal_injective : Function.Injective octVal := by
  intro x y h; have heq : (octVal x : ℤ) = (octVal y : ℤ) := congrArg Nat.cast h
  rw [octVal_eq, octVal_eq] at heq
  rcases mul_eq_zero.mp (show (x - y) * (3 * (x + y) + 2) = 0 by linear_combination heq) with
    hd | hd <;> omega

private abbrev GFProp {σ : Type*} (f : σ → ℕ) (B : ℕ → Finset σ) (F : ℤ⟦X⟧) : Prop :=
  (∀ {k : ℕ} {x : σ}, f x ≤ k → x ∈ B k) ∧
    ∀ k : ℕ, coeff k F = (((B k).filter fun x ↦ f x = k).card : ℤ)

private lemma sqGF : GFProp sqVal (fun k ↦ Finset.Icc (-(k : ℤ)) k) (ramanujanPhi ℤ) :=
  ⟨mem_Icc_of_sqVal_le, coeff_ramanujanPhi_eq_card⟩

private lemma triGF : GFProp triVal (fun k ↦ Finset.range (k + 1)) (ramanujanPsi ℤ) :=
  ⟨mem_range_of_triVal_le, coeff_eq_card_of_injective triVal_injective mem_range_of_triVal_le
    (fun n ↦ by rw [triVal_eq, coeff_ramanujanPsi_tri])
    (fun m hm ↦ coeff_ramanujanPsi_eq_zero _ fun n hn ↦ hm n (by rw [triVal_eq]; exact hn))⟩

private lemma pentGF : GFProp pentVal (fun k ↦ Finset.Icc (-(k : ℤ)) k) (thetaXPS ℤ) :=
  ⟨mem_Icc_of_pentVal_le, coeff_eq_card_of_injective pentVal_injective mem_Icc_of_pentVal_le
    (fun x ↦ by rw [pentVal_eq_pentagonal, coeff_thetaXPS_pentagonal])
    (fun m hm ↦ coeff_thetaXPS_eq_zero _ fun ⟨x, hx⟩ ↦
      hm (-x) (by rw [pentVal_eq_pentagonal, neg_neg]; exact hx))⟩

private lemma octGF : GFProp octVal (fun k ↦ Finset.Icc (-(k : ℤ)) k) (thetaYPS ℤ) :=
  ⟨mem_Icc_of_octVal_le, coeff_eq_card_of_injective octVal_injective mem_Icc_of_octVal_le
    (fun x ↦ by rw [octVal_eq_toNat, coeff_thetaYPS_octagonal])
    (fun m hm ↦ coeff_thetaYPS_eq_zero _ fun ⟨x, hx⟩ ↦
      hm x (by rw [octVal_eq_toNat]; exact hx))⟩

private lemma coeff_bridge {σ₁ σ₂ σ₃ : Type*} {f₁ : σ₁ → ℕ} {f₂ : σ₂ → ℕ} {f₃ : σ₃ → ℕ}
    {B₁ : ℕ → Finset σ₁} {B₂ : ℕ → Finset σ₂} {B₃ : ℕ → Finset σ₃} {F₁ F₂ F₃ : ℤ⟦X⟧}
    (h₁ : GFProp f₁ B₁ F₁) (h₂ : GFProp f₂ B₂ F₂) (h₃ : GFProp f₃ B₃ F₃)
    {a₁ a₂ a₃ : ℕ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (N : ℕ) :
    coeff N (expand a₁ ha₁ F₁ * expand a₂ ha₂ F₂ * expand a₃ ha₃ F₃) =
      (repCount f₁ f₂ f₃ a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  (repCount_eq_coeff_expand_mul h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2 ha₁ ha₂ ha₃ N).symm

section GFBridges
variable {a₁ a₂ a₃ : ℕ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (N : ℕ)

/-- Generating-function coefficient identity for `r`. -/
theorem coeff_r : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (ramanujanPhi ℤ) *
    expand a₃ ha₃ (ramanujanPhi ℤ)) = (r a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF sqGF sqGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `T`. -/
theorem coeff_T : coeff N (expand a₁ ha₁ (ramanujanPsi ℤ) * expand a₂ ha₂ (ramanujanPsi ℤ) *
    expand a₃ ha₃ (ramanujanPsi ℤ)) = (T a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge triGF triGF triGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `P`. -/
theorem coeff_P : coeff N (expand a₁ ha₁ (thetaXPS ℤ) * expand a₂ ha₂ (thetaXPS ℤ) *
    expand a₃ ha₃ (thetaXPS ℤ)) = (P a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge pentGF pentGF pentGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `G`. -/
theorem coeff_G : coeff N (expand a₁ ha₁ (thetaYPS ℤ) * expand a₂ ha₂ (thetaYPS ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (G a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge octGF octGF octGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `Rt`. -/
theorem coeff_Rt : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (ramanujanPhi ℤ) *
    expand a₃ ha₃ (ramanujanPsi ℤ)) = (Rt a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF sqGF triGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `Rp`. -/
theorem coeff_Rp : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (ramanujanPhi ℤ) *
    expand a₃ ha₃ (thetaXPS ℤ)) = (Rp a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF sqGF pentGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `Rg`. -/
theorem coeff_Rg : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (ramanujanPhi ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (Rg a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF sqGF octGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `Tp`. -/
theorem coeff_Tp : coeff N (expand a₁ ha₁ (ramanujanPsi ℤ) * expand a₂ ha₂ (ramanujanPsi ℤ) *
    expand a₃ ha₃ (thetaXPS ℤ)) = (Tp a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge triGF triGF pentGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `Tg`. -/
theorem coeff_Tg : coeff N (expand a₁ ha₁ (ramanujanPsi ℤ) * expand a₂ ha₂ (ramanujanPsi ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (Tg a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge triGF triGF octGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `rT`. -/
theorem coeff_rT : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (ramanujanPsi ℤ) *
    expand a₃ ha₃ (ramanujanPsi ℤ)) = (rT a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF triGF triGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `rP`. -/
theorem coeff_rP : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (thetaXPS ℤ) *
    expand a₃ ha₃ (thetaXPS ℤ)) = (rP a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF pentGF pentGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `rG`. -/
theorem coeff_rG : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (thetaYPS ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (rG a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF octGF octGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `pG`. -/
theorem coeff_pG : coeff N (expand a₁ ha₁ (thetaXPS ℤ) * expand a₂ ha₂ (thetaYPS ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (pG a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge pentGF octGF octGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `tP`. -/
theorem coeff_tP : coeff N (expand a₁ ha₁ (ramanujanPsi ℤ) * expand a₂ ha₂ (thetaXPS ℤ) *
    expand a₃ ha₃ (thetaXPS ℤ)) = (tP a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge triGF pentGF pentGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `tG`. -/
theorem coeff_tG : coeff N (expand a₁ ha₁ (ramanujanPsi ℤ) * expand a₂ ha₂ (thetaYPS ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (tG a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge triGF octGF octGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `Pg`. -/
theorem coeff_Pg : coeff N (expand a₁ ha₁ (thetaXPS ℤ) * expand a₂ ha₂ (thetaXPS ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (Pg a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge pentGF pentGF octGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `rtp`. -/
theorem coeff_rtp : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (ramanujanPsi ℤ) *
    expand a₃ ha₃ (thetaXPS ℤ)) = (rtp a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF triGF pentGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `rtg`. -/
theorem coeff_rtg : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (ramanujanPsi ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (rtg a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF triGF octGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `rpg`. -/
theorem coeff_rpg : coeff N (expand a₁ ha₁ (ramanujanPhi ℤ) * expand a₂ ha₂ (thetaXPS ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (rpg a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge sqGF pentGF octGF ha₁ ha₂ ha₃ N
/-- Generating-function coefficient identity for `tpg`. -/
theorem coeff_tpg : coeff N (expand a₁ ha₁ (ramanujanPsi ℤ) * expand a₂ ha₂ (thetaXPS ℤ) *
    expand a₃ ha₃ (thetaYPS ℤ)) = (tpg a₁ a₂ a₃ (N : ℤ) : ℤ) :=
  coeff_bridge triGF pentGF octGF ha₁ ha₂ ha₃ N

end GFBridges

/-- Vanishing of `coeff N (X ^ c * f)` when `N < c`. -/
theorem coeff_X_pow_mul_eq_zero_of_lt {R : Type*} [Semiring R] (f : R⟦X⟧) {c N : ℕ}
    (h : N < c) : coeff N (X ^ c * f) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le_of_lt h)]

/-- Cast-subtraction bridge for shifted generating-function coefficients. -/
theorem coeff_sub_cast_nat {F : ℤ⟦X⟧} {cnt : ℤ → ℕ}
    (hneg : ∀ k : ℤ, k < 0 → cnt k = 0) (hcoeff : ∀ n : ℕ, coeff n F = (cnt n : ℤ))
    (c N : ℕ) : (if c ≤ N then coeff (N - c) F else 0) = (cnt ((N : ℤ) - c) : ℤ) := by
  split_ifs with hc
  · rw [hcoeff (N - c), show ((N - c : ℕ) : ℤ) = (N : ℤ) - c by omega]
  · rw [hneg _ (by omega), Int.ofNat_zero]

/-- Shifted coefficient extraction `coeff N (X ^ c * F) = (cnt ((N : ℤ) - c) : ℤ)`. -/
theorem coeff_X_pow_mul_sub {F : ℤ⟦X⟧} {cnt : ℤ → ℕ}
    (hneg : ∀ k : ℤ, k < 0 → cnt k = 0) (hcoeff : ∀ n : ℕ, coeff n F = (cnt n : ℤ))
    (c N : ℕ) : coeff N (X ^ c * F) = (cnt ((N : ℤ) - c) : ℤ) := by
  rw [PowerSeries.coeff_X_pow_mul', coeff_sub_cast_nat hneg hcoeff c N]

/-! ### Open-Disc Evaluation and Modular Dissection Helpers -/

/-- `PowerSeries.expand` commutes with casting `ℤ⟦X⟧` coefficients to `ℂ⟦X⟧`. -/
theorem map_int_expand {m : ℕ} (hm : m ≠ 0) (f : ℤ⟦X⟧) :
    (expand m hm f).map (Int.castRingHom ℂ) = expand m hm (f.map (Int.castRingHom ℂ)) :=
  PowerSeries.map_expand m hm (Int.castRingHom ℂ) f

/-- Monomials `X ^ k : ℂ⟦X⟧` lie on the open unit disc. -/
theorem onOpenDisc_X_pow (k : ℕ) : (X ^ k : ℂ⟦X⟧).OnOpenDisc 1 := (onOpenDisc_X (R := ℂ)).pow k

/-- Evaluation of `X ^ k : ℂ⟦X⟧` at `q` equals `q ^ k`. -/
@[scoped simp] theorem evalAt_X_pow (k : ℕ) (q : ℂ) : (X ^ k : ℂ⟦X⟧).evalAt q = q ^ k := by
  simpa using evalAt_coe (Polynomial.X ^ k : Polynomial ℂ) q

/-- Scalar-series multiplication evaluates on the open unit disc as multiplication by `c`. -/
theorem evalAt_C_mul {f : ℂ⟦X⟧} (hf : f.OnOpenDisc 1) (c : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (C c * f).evalAt q = c * f.evalAt q := by
  rw [(onOpenDisc_C c).evalAt_mul hf hq, evalAt_C]; rfl

/-- Subtraction preserves `evalAt` on the open unit disc. -/
theorem onOpenDisc_evalAt_sub {f g : ℂ⟦X⟧} (hf : f.OnOpenDisc 1) (hg : g.OnOpenDisc 1) {q : ℂ}
    (hq : ‖q‖ < 1) : (f - g).evalAt q = f.evalAt q - g.evalAt q := by
  rw [sub_eq_add_neg, hf.evalAt_add hg.neg hq, evalAt_neg, sub_eq_add_neg]

/-- Powers preserve `evalAt` on the open unit disc. -/
theorem onOpenDisc_evalAt_pow {f : ℂ⟦X⟧} (hf : f.OnOpenDisc 1) (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (f ^ k).evalAt q = f.evalAt q ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, (hf.pow k).evalAt_mul hf hq, ih]

private lemma norm_pow_lt_one {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm

/-- `expand m hm (ramanujanPhi ℂ)` lies on the open unit disc. -/
theorem onOpenDisc_expand_ramanujanPhi {m : ℕ} (hm : m ≠ 0) :
    (expand m hm (ramanujanPhi ℂ)).OnOpenDisc 1 := onOpenDisc_expand hm onOpenDisc_ramanujanPhi
/-- `expand m hm (ramanujanPsi ℂ)` lies on the open unit disc. -/
theorem onOpenDisc_expand_ramanujanPsi {m : ℕ} (hm : m ≠ 0) :
    (expand m hm (ramanujanPsi ℂ)).OnOpenDisc 1 := onOpenDisc_expand hm onOpenDisc_ramanujanPsi
/-- `expand m hm (thetaXPS ℂ)` lies on the open unit disc. -/
theorem onOpenDisc_expand_thetaXPS {m : ℕ} (hm : m ≠ 0) :
    (expand m hm (thetaXPS ℂ)).OnOpenDisc 1 := onOpenDisc_expand hm onOpenDisc_thetaXPS
/-- `expand m hm (thetaYPS ℂ)` lies on the open unit disc. -/
theorem onOpenDisc_expand_thetaYPS {m : ℕ} (hm : m ≠ 0) :
    (expand m hm (thetaYPS ℂ)).OnOpenDisc 1 := onOpenDisc_expand hm onOpenDisc_thetaYPS

/-- Evaluating `expand m hm (ramanujanPhi ℂ)` at `q` gives `phiC (q ^ m)`. -/
theorem evalAt_expand_ramanujanPhi {m : ℕ} (hm : m ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    (expand m hm (ramanujanPhi ℂ)).evalAt q = phiC (q ^ m) := by
  rw [evalAt_expand hm onOpenDisc_ramanujanPhi hq, evalAt_ramanujanPhi (norm_pow_lt_one hq hm)]
/-- Evaluating `expand m hm (ramanujanPsi ℂ)` at `q` gives `psiC (q ^ m)`. -/
theorem evalAt_expand_ramanujanPsi {m : ℕ} (hm : m ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    (expand m hm (ramanujanPsi ℂ)).evalAt q = psiC (q ^ m) := by
  rw [evalAt_expand hm onOpenDisc_ramanujanPsi hq, evalAt_ramanujanPsi (norm_pow_lt_one hq hm)]
/-- Evaluating `expand m hm (thetaXPS ℂ)` at `q` gives `thetaXC (q ^ m)`. -/
theorem evalAt_expand_thetaXPS {m : ℕ} (hm : m ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    (expand m hm (thetaXPS ℂ)).evalAt q = thetaXC (q ^ m) := by
  rw [evalAt_expand hm onOpenDisc_thetaXPS hq, evalAt_thetaXPS (norm_pow_lt_one hq hm)]
/-- Evaluating `expand m hm (thetaYPS ℂ)` at `q` gives `thetaYC (q ^ m)`. -/
theorem evalAt_expand_thetaYPS {m : ℕ} (hm : m ≠ 0) {q : ℂ} (hq : ‖q‖ < 1) :
    (expand m hm (thetaYPS ℂ)).evalAt q = thetaYC (q ^ m) := by
  rw [evalAt_expand hm onOpenDisc_thetaYPS hq, evalAt_thetaYPS (norm_pow_lt_one hq hm)]

/-- General modular dissection coefficient extractor along `m * N + r`. -/
theorem coeff_dissect_add_mod {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) {f : R⟦X⟧}
    {g : ℕ → R⟦X⟧} (hf : f = ∑ r ∈ Finset.range m, X ^ r * expand m hm (g r))
    {r : ℕ} (hr : r < m) (N : ℕ) : coeff (m * N + r) f = coeff N (g r) := by
  rw [hf, map_sum, Finset.sum_eq_single r]
  · rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left r _) h,
      Nat.add_sub_cancel, coeff_expand_mul]
  · intro j hj hne; rw [Finset.mem_range] at hj; rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · refine coeff_expand_of_not_dvd m hm _ fun ⟨q, hq⟩ ↦ hne ?_
      have hmod := congrArg (· % m) (show m * N + r = m * q + j by omega)
      rwa [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hj,
        eq_comm] at hmod
    · rfl
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr hr) hnot

/-- Binary (`2`-dissection) coefficient extractor from `f = g₀(X^2) + X g₁(X^2)`. -/
theorem coeff_dissect_two {R : Type*} [CommRing R] {f g₀ g₁ : R⟦X⟧}
    (hf : f = expand 2 (NeZero.ne 2) g₀ + X * expand 2 (NeZero.ne 2) g₁) (N : ℕ) :
    coeff (2 * N) f = coeff N g₀ ∧ coeff (2 * N + 1) f = coeff N g₁ := by
  let g : ℕ → R⟦X⟧ := fun | 0 => g₀ | _ => g₁
  have hs : f = ∑ r ∈ Finset.range 2, X ^ r * expand 2 (NeZero.ne 2) (g r) := by
    simpa [Finset.sum_range_succ, g] using hf
  let c := @coeff_dissect_add_mod R _ 2 (NeZero.ne 2) f g hs
  exact ⟨by simpa [g] using c (by decide : 0 < 2) N, c (by decide : 1 < 2) N⟩

/-- Ternary (`3`-dissection) coefficient extractor. -/
theorem coeff_dissect_three {R : Type*} [CommRing R] {f g₀ g₁ g₂ : R⟦X⟧}
    (hf : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) (N : ℕ) :
    coeff (3 * N) f = coeff N g₀ ∧ coeff (3 * N + 1) f = coeff N g₁ ∧
      coeff (3 * N + 2) f = coeff N g₂ := by
  let g : ℕ → R⟦X⟧ := fun | 0 => g₀ | 1 => g₁ | _ => g₂
  have hs : f = ∑ r ∈ Finset.range 3, X ^ r * expand 3 (NeZero.ne 3) (g r) := by
    simpa [Finset.sum_range_succ, g, add_assoc] using hf
  let c := @coeff_dissect_add_mod R _ 3 (NeZero.ne 3) f g hs
  exact ⟨by simpa [g] using c (by decide : 0 < 3) N,
    c (by decide : 1 < 3) N, c (by decide : 2 < 3) N⟩

/-- Quaternary (`4`-dissection) coefficient extractor. -/
theorem coeff_dissect_four {R : Type*} [CommRing R] {f g₀ g₁ g₂ g₃ : R⟦X⟧}
    (hf : f = expand 4 (NeZero.ne 4) g₀ + X * expand 4 (NeZero.ne 4) g₁ +
      X ^ 2 * expand 4 (NeZero.ne 4) g₂ + X ^ 3 * expand 4 (NeZero.ne 4) g₃) (N : ℕ) :
    coeff (4 * N) f = coeff N g₀ ∧ coeff (4 * N + 1) f = coeff N g₁ ∧
      coeff (4 * N + 2) f = coeff N g₂ ∧ coeff (4 * N + 3) f = coeff N g₃ := by
  let g : ℕ → R⟦X⟧ := fun | 0 => g₀ | 1 => g₁ | 2 => g₂ | _ => g₃
  have hs : f = ∑ r ∈ Finset.range 4, X ^ r * expand 4 (NeZero.ne 4) (g r) := by
    simpa [Finset.sum_range_succ, g, add_assoc] using hf
  let c := @coeff_dissect_add_mod R _ 4 (NeZero.ne 4) f g hs
  exact ⟨by simpa [g] using c (by decide : 0 < 4) N, c (by decide : 1 < 4) N,
    c (by decide : 2 < 4) N, c (by decide : 3 < 4) N⟩

/-- Senary (`6`-dissection) coefficient extractor. -/
theorem coeff_dissect_six {R : Type*} [CommRing R] {f g₀ g₁ g₂ g₃ g₄ g₅ : R⟦X⟧}
    (hf : f = expand 6 (NeZero.ne 6) g₀ + X * expand 6 (NeZero.ne 6) g₁ +
      X ^ 2 * expand 6 (NeZero.ne 6) g₂ + X ^ 3 * expand 6 (NeZero.ne 6) g₃ +
      X ^ 4 * expand 6 (NeZero.ne 6) g₄ + X ^ 5 * expand 6 (NeZero.ne 6) g₅) (N : ℕ) :
    coeff (6 * N) f = coeff N g₀ ∧ coeff (6 * N + 1) f = coeff N g₁ ∧
      coeff (6 * N + 2) f = coeff N g₂ ∧ coeff (6 * N + 3) f = coeff N g₃ ∧
      coeff (6 * N + 4) f = coeff N g₄ ∧ coeff (6 * N + 5) f = coeff N g₅ := by
  let g : ℕ → R⟦X⟧ := fun | 0 => g₀ | 1 => g₁ | 2 => g₂ | 3 => g₃ | 4 => g₄ | _ => g₅
  have hs : f = ∑ r ∈ Finset.range 6, X ^ r * expand 6 (NeZero.ne 6) (g r) := by
    simpa [Finset.sum_range_succ, g, add_assoc] using hf
  let c := @coeff_dissect_add_mod R _ 6 (NeZero.ne 6) f g hs
  exact ⟨by simpa [g] using c (by decide : 0 < 6) N, c (by decide : 1 < 6) N,
    c (by decide : 2 < 6) N, c (by decide : 3 < 6) N,
    c (by decide : 4 < 6) N, c (by decide : 5 < 6) N⟩

/-! ### Classical Unconditional Representation Theorems via Gauss–Legendre -/

private lemma odd_sq_eq_eight_mul_triVal_add_one {x : ℤ} (hx : Odd x) :
    x ^ 2 = 8 * (triVal ((x.natAbs - 1) / 2) : ℤ) + 1 := by
  have hxodd : x.natAbs % 2 = 1 := by rcases Int.odd_iff.mp hx with h; omega
  set a : ℕ := (x.natAbs - 1) / 2; have ha : x.natAbs = 2 * a + 1 := by omega
  have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
  have hnat : x.natAbs ^ 2 = 8 * triVal a + 1 := by rw [triVal_eq, ha]; linarith
  rw [← show ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 by rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs],
    hnat]; push_cast; rfl

/-- **Gauss's Eureka Theorem**: every nonnegative integer is a sum of three triangular numbers. -/
theorem gauss_three_triangular (N : ℕ) : 0 < T 1 1 1 N := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := Nat.exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three N
  rw [odd_sq_eq_eight_mul_triVal_add_one hx, odd_sq_eq_eight_mul_triVal_add_one hy,
    odd_sq_eq_eight_mul_triVal_add_one hz] at hxyz
  exact (T_pos_iff one_pos one_pos one_pos N).mpr
    ⟨(x.natAbs - 1) / 2, (y.natAbs - 1) / 2, (z.natAbs - 1) / 2, by omega⟩

private lemma sq_emod_four (t : ℕ) : t ^ 2 % 4 = t % 2 := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring]; omega
  · rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega

/-- **Sun's Theorem**: every nonnegative integer is of the form $l^2 + t_m + t_n$. -/
theorem sun_sq_two_triangular (N : ℕ) : 0 < rT 1 1 1 N := by
  obtain ⟨a, b, c, habc⟩ :=
    Nat.isSumThreeSquares_of_mod_four_eq_one (show (4 * N + 1) % 4 = 1 by omega)
  have hsum4 : (a ^ 2 + b ^ 2 + c ^ 2) % 4 = 1 := by rw [habc]; omega
  rw [Nat.add_mod (a ^ 2 + b ^ 2), Nat.add_mod (a ^ 2),
    sq_emod_four, sq_emod_four, sq_emod_four] at hsum4
  have horder : ∃ x y z : ℕ, x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 1 ∧
      x ^ 2 + y ^ 2 + z ^ 2 = 4 * N + 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
      rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
      first | exact ⟨a, b, c, ha, hb, hc, habc⟩ | exact ⟨a, c, b, ha, hc, hb, by linarith⟩ |
        exact ⟨b, c, a, hb, hc, ha, by linarith⟩ | omega
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := horder
  set l : ℤ := (x : ℤ) / 2; set u : ℤ := ((z : ℤ) + y - 1) / 2
  set v : ℤ := ((z : ℤ) - y - 1) / 2
  have hl : 2 * l = x := by omega
  have huv1 : u + v + 1 = z := by dsimp only [u, v]; omega
  have huv2 : u - v = y := by dsimp only [u, v]; omega
  have h2t : ∀ w : ℤ, ∃ k : ℕ, 2 * (triVal k : ℤ) = w * (w + 1) := fun w ↦
    let ⟨k, hk⟩ := triVal_int w
    ⟨k, by rw [hk]; obtain ⟨t, _⟩ := (Int.even_mul_succ_self w).two_dvd; omega⟩
  obtain ⟨m, h2m⟩ := h2t u; obtain ⟨n, h2n⟩ := h2t v
  have hid : (2 * l) ^ 2 + (u - v) ^ 2 + (u + v + 1) ^ 2 =
      4 * (l ^ 2 + (triVal m : ℤ) + (triVal n : ℤ)) + 1 := by
    linear_combination -2 * h2m - 2 * h2n
  rw [hl, huv1, huv2, show (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 4 * (N : ℤ) + 1 by
    exact_mod_cast hxyz] at hid
  refine (rT_pos_iff one_pos one_pos one_pos N).mpr ⟨l, m, n, Int.natCast_inj.mp ?_⟩
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, coe_sqVal]; linarith

/-- Every integer $4N + 1$ is representable in the form $l^2 + m^2 + 4 t_n$. -/
theorem exists_sq_sq_four_tri_four_mul_add_one (N : ℕ) : 0 < Rt 1 1 4 (4 * N + 1) := by
  obtain ⟨x, y, z, hx, hy, hz, hxyz⟩ := Nat.exists_odd_sq_add_sq_add_sq_eq_eight_mul_add_three N
  set l : ℤ := (x + y) / 2; set m : ℤ := (x - y) / 2
  have hx2 : x % 2 = 1 := Int.odd_iff.mp hx; have hy2 : y % 2 = 1 := Int.odd_iff.mp hy
  have h2l : 2 * l = x + y := by dsimp only [l]; omega
  have h2m : 2 * m = x - y := by dsimp only [m]; omega
  have hid : 4 * (l ^ 2 + m ^ 2) = 2 * (x ^ 2 + y ^ 2) := by
    rw [show 4 * (l ^ 2 + m ^ 2) = (2 * l) ^ 2 + (2 * m) ^ 2 by ring, h2l, h2m]; ring
  rw [odd_sq_eq_eight_mul_triVal_add_one hz] at hxyz
  refine (Rt_pos_iff one_pos one_pos (by decide : 0 < 4) (4 * N + 1)).mpr
    ⟨l, m, (z.natAbs - 1) / 2, Int.natCast_inj.mp ?_⟩
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, coe_sqVal]; linarith

/-- Every odd positive integer $2N + 1$ is representable in the form $l^2 + 2 m^2 + 4 n^2$. -/
theorem exists_sq_two_sq_four_sq_two_mul_add_one (N : ℕ) : 0 < r 1 2 4 (2 * N + 1) := by
  obtain ⟨x, y, z, hxyz⟩ := Nat.exists_sq_add_sq_add_two_mul_sq_of_odd ⟨N, rfl⟩
  have hpar : (x ^ 2 + y ^ 2) % 2 = 1 := by omega
  have hev : ∃ u v : ℤ, u % 2 = 0 ∧ u ^ 2 + v ^ 2 + 2 * z ^ 2 = 2 * (N : ℤ) + 1 := by
    push_cast at hxyz
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · exact ⟨x, y, hx, hxyz⟩
    · rcases Int.emod_two_eq_zero_or_one y with hy | hy
      · exact ⟨y, x, hy, by linarith⟩
      · have hx2 : x ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hx]; norm_num
        have hy2 : y ^ 2 % 2 = 1 := by rw [sq, Int.mul_emod, hy]; norm_num
        omega
  obtain ⟨u, v, hu, huv⟩ := hev; set c : ℤ := u / 2; have hc : u = 2 * c := by omega
  refine (r_pos_iff one_pos (by decide : 0 < 2) (by decide : 0 < 4) (2 * N + 1)).mpr
    ⟨v, z, c, Int.natCast_inj.mp ?_⟩
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, coe_sqVal]
  linarith [huv, show u ^ 2 = 4 * c ^ 2 by rw [hc]; ring]

end Papers.arxiv_2410_13555
