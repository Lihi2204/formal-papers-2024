module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Kai Leung, Christian Táfula,
   "Multiplicative recurrence of Möbius transformations", arXiv:2409.12936,
   https://arxiv.org/abs/2409.12936. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Papers.arxiv_2409_12936.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Necessity for Simultaneous Diophantine Approximation of Möbius Shifts

This module formalizes Section 4 of *Multiplicative recurrence of Möbius transformations*
(`arXiv:2409.12936`), proving the necessity constructions for simultaneous Diophantine
approximation of completely multiplicative circle-valued functions along Möbius-related linear
forms, together with the `b = d` counterexample for `lem:dio_a=c`, in Lean under standard Lean
axioms.

## Main declarations

* `lowerAsymptoticDensity_eq_liminf_Icc_one_div`: equivalence between
  `ProbabilityTheory.lowerAsymptoticDensity` and the paper's `liminf_{N → ∞} |A ∩ {1, …, N}| / N`
  formula on `Set ℕ`.
* `diophDiff`: Euclidean circle distance `‖f(a * n + b) - f(c * n + d)‖` when both linear
  forms are positive.
* `exists_cmf_liminf_pos_of_ne`, `exists_cmf_liminf_pos_of_eq_of_eq_val`,
  `exists_cmf_liminf_pos_of_eq_of_ne_val`, and `exists_diophApproxSet_density_zero_of_not_dvd_lcm`:
  necessity constructions showing that failure of `a = c` or `a ∣ lcm(b, d)` (with `b ≠ d` when
  `a = c`) yields a completely multiplicative circle-valued function with positive `liminf`
  distance and a Diophantine approximation set of lower asymptotic density `0`.
* `lem_dio_2_1_2_1_counterexample`: genuine-carrier counterexample for `(a, b, d, p) = (2, 1, 1, 2)`
  showing why `b ≠ d` is required in `\label{lem:dio_a=c}`.

## Source correspondence

* Section 1 (`ultimate.tex`, Notation): `lowerAsymptoticDensity_eq_liminf_Icc_one_div`.
* Section 4 (`ultimate.tex`): the Archimedean necessity lemma (`a ≠ c`),
  `\label{lem:dio_a=c}` (repaired with `b ≠ d`), the unequal-valuation necessity lemma
  (`v_p(b) ≠ v_p(d)`), and `exists_diophApproxSet_density_zero_of_not_dvd_lcm`.

## Formalization Notes

* In `\label{lem:dio_a=c}` (`ultimate.tex:786-789`), the statement omits `b ≠ d`; for `a = 2`,
  `b = d = 1`, and `p = 2`, the valuation hypotheses `v_2(2) > max(v_2(1), v_2(1))` and
  `v_2(1) = v_2(1)` hold while `|f(2n + 1) - f(2n + 1)| = 0` for all `n` and all `f`
  (`lem_dio_2_1_2_1_counterexample`).
-/

public section

namespace Papers.arxiv_2409_12936

open Filter Function
open scoped Topology

/-! ### Lower asymptotic density formula and Diophantine difference -/

/-- For every subset `A ⊆ {n : ℕ | 0 < n}`, `ProbabilityTheory.lowerAsymptoticDensity A` coincides
term-by-term with `liminf_{N → ∞} |(Set.Icc 1 N ∩ A)| / N`. -/
theorem lowerAsymptoticDensity_eq_liminf_Icc_one_div {A : Set ℕ} (hA : ∀ n ∈ A, 0 < n) :
    ProbabilityTheory.lowerAsymptoticDensity A =
      Filter.liminf (fun N : ℕ ↦ ((Set.Icc 1 N ∩ A).ncard : ℝ) / (N : ℝ)) Filter.atTop := by
  rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div A]
  refine Filter.liminf_congr ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  have hset : Set.Iic N ∩ A = Set.Icc 1 N ∩ A := by
    ext m
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨hmN, hmA⟩
      exact ⟨⟨hA m hmA, hmN⟩, hmA⟩
    · rintro ⟨⟨_, hmN⟩, hmA⟩
      exact ⟨hmN, hmA⟩
  rw [hset]

/-- The Euclidean distance `‖(f(a * n + b) : ℂ) - (f(c * n + d) : ℂ)‖` when both `a * n + b`
and `c * n + d` are positive, and `0` otherwise. -/
noncomputable def diophDiff (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ)
    (f : ℕ+ →* Circle) (n : ℕ) : ℝ :=
  if h : 0 < (a : ℤ) * n + b ∧ 0 < (c : ℤ) * n + d then
    ‖((f ⟨((a : ℤ) * n + b).toNat, by omega⟩ : Circle) : ℂ) -
      ((f ⟨((c : ℤ) * n + d).toNat, by omega⟩ : Circle) : ℂ)‖
  else 0

lemma diophDiff_def (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ)
    (f : ℕ+ →* Circle) (n : ℕ) :
    diophDiff a b c d f n =
      if h : 0 < (a : ℤ) * n + b ∧ 0 < (c : ℤ) * n + d then
        ‖((f ⟨((a : ℤ) * n + b).toNat, by omega⟩ : Circle) : ℂ) -
          ((f ⟨((c : ℤ) * n + d).toNat, by omega⟩ : Circle) : ℂ)‖
      else 0 := by
  rfl

lemma diophDiff_of_pos (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ) (f : ℕ+ →* Circle) {n : ℕ}
    (h1 : 0 < (a : ℤ) * n + b) (h2 : 0 < (c : ℤ) * n + d) :
    diophDiff a b c d f n =
      ‖((f ⟨((a : ℤ) * n + b).toNat, by omega⟩ : Circle) : ℂ) -
        ((f ⟨((c : ℤ) * n + d).toNat, by omega⟩ : Circle) : ℂ)‖ := by
  simp [diophDiff_def, h1, h2]

lemma diophDiff_nonneg (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ)
    (f : ℕ+ →* Circle) (n : ℕ) : 0 ≤ diophDiff a b c d f n := by
  rw [diophDiff_def]
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

lemma diophDiff_le_two (a : ℕ+) (b : ℤ) (c : ℕ+) (d : ℤ)
    (f : ℕ+ →* Circle) (n : ℕ) : diophDiff a b c d f n ≤ 2 := by
  rw [diophDiff_def]
  split_ifs
  · calc
      ‖((f _ : Circle) : ℂ) - ((f _ : Circle) : ℂ)‖
          ≤ ‖((f _ : Circle) : ℂ)‖ + ‖((f _ : Circle) : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by simp [Circle.norm_coe]
      _ = 2 := by norm_num
  · norm_num

private lemma circle_norm_sub_eq_norm_div_sub_one (x y : Circle) :
    ‖(x : ℂ) - (y : ℂ)‖ = ‖((x / y : Circle) : ℂ) - 1‖ := by
  have heq : (x : ℂ) - (y : ℂ) = (y : ℂ) * (((x / y : Circle) : ℂ) - 1) := by
    rw [Circle.coe_div]
    field_simp [Circle.coe_ne_zero y]
  rw [heq, norm_mul, Circle.norm_coe, one_mul]

private lemma eventually_linear_pos (a c : ℕ+) (b d : ℤ) :
    ∀ᶠ n : ℕ in atTop, 0 < (a : ℤ) * n + b ∧ 0 < (c : ℤ) * n + d := by
  let N : ℕ := b.natAbs + d.natAbs + 1
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnZ : (N : ℤ) ≤ n := by exact_mod_cast hn
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast a.pos
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast c.pos
  have ha_mul : (n : ℤ) ≤ (a : ℤ) * n := le_mul_of_one_le_left (by positivity) ha1
  have hc_mul : (n : ℤ) ≤ (c : ℤ) * n := le_mul_of_one_le_left (by positivity) hc1
  dsimp [N] at hnZ
  exact ⟨by omega, by omega⟩

private lemma diophApproxSet_eq_zero_of_liminf_pos {a c : ℕ+} {b d : ℤ} {f : ℕ+ →* Circle}
    (hpos : 0 < Filter.liminf (diophDiff a b c d f) Filter.atTop) :
    ∃ ε > 0, ProbabilityTheory.lowerAsymptoticDensity
      (diophApproxSet a b c d (r := 1) (fun _ ↦ f) ε) = 0 := by
  let L : ℝ := Filter.liminf (diophDiff a b c d f) Filter.atTop
  let ε : ℝ := L / 2
  have hε_pos : 0 < ε := half_pos hpos
  have hε_lt : ε < L := half_lt_self hpos
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (diophDiff a b c d f) :=
    Filter.isBoundedUnder_of ⟨0, diophDiff_nonneg a b c d f⟩
  have hev : ∀ᶠ n in Filter.atTop, ε < diophDiff a b c d f n :=
    Filter.eventually_lt_of_lt_liminf hε_lt hbdd
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hfin : (diophApproxSet a b c d (r := 1) (fun _ ↦ f) ε).Finite := by
    refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hge
    rw [mem_diophApproxSet_iff] at hn
    rcases hn with ⟨_, h1, h2, hlt⟩
    have hlt0 := hlt 0
    have hdiff_lt : diophDiff a b c d f n < ε := by
      rw [diophDiff_of_pos a b c d f h1 h2]
      exact hlt0
    exact (hN n hge).not_gt hdiff_lt
  exact ⟨ε, hε_pos, hfin.hasAsymptoticDensity_zero.lowerAsymptoticDensity_eq⟩

/-! ### Archimedean and non-Archimedean necessity lemmas -/

/-- When `a ≠ c`, there exists a completely multiplicative function `f : ℕ+ →* Circle` such that
`liminf_{n → ∞} ‖f(a * n + b) - f(c * n + d)‖ > 0`. -/
theorem exists_cmf_liminf_pos_of_ne {a c : ℕ+} (b d : ℤ) (hac : a ≠ c) :
    ∃ f : ℕ+ →* Circle, 0 < Filter.liminf (diophDiff a b c d f) Filter.atTop := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast a.pos
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast c.pos
  have hdiv_pos : 0 < (a : ℝ) / c := div_pos ha_pos hc_pos
  have hdiv_ne : (a : ℝ) / c ≠ 1 := by
    intro h
    apply hac
    exact PNat.coe_injective (by exact_mod_cast (div_eq_one_iff_eq hc_pos.ne').mp h)
  have hlog_ne : Real.log ((a : ℝ) / c) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hdiv_pos hdiv_ne
  let t : ℝ := Real.pi / Real.log ((a : ℝ) / c)
  let f : ℕ+ →* Circle :=
    { toFun := fun n ↦ Circle.exp (t * Real.log (n : ℝ))
      map_one' := by simp
      map_mul' := fun m n ↦ by
        have hm : (m : ℝ) ≠ 0 := by exact_mod_cast m.ne_zero
        have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
        rw [PNat.mul_coe, Nat.cast_mul, Real.log_mul hm hn, mul_add, Circle.exp_add] }
  refine ⟨f, ?_⟩
  have hratio_tend : Tendsto (fun n : ℕ ↦ ((a : ℝ) * n + b) / ((c : ℝ) * n + d))
      atTop (𝓝 ((a : ℝ) / c)) := by
    have hnum : Tendsto (fun n : ℕ ↦ (a : ℝ) + (b : ℝ) / n) atTop (𝓝 (a : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (b : ℝ))
    have hden : Tendsto (fun n : ℕ ↦ (c : ℝ) + (d : ℝ) / n) atTop (𝓝 (c : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
    have hquot : Tendsto (fun n : ℕ ↦ ((a : ℝ) + (b : ℝ) / n) / ((c : ℝ) + (d : ℝ) / n))
        atTop (𝓝 ((a : ℝ) / c)) := hnum.div hden hc_pos.ne'
    refine hquot.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hnR]
  have hlog_tend :
      Tendsto (fun n : ℕ ↦ t * Real.log (((a : ℝ) * n + b) / ((c : ℝ) * n + d)))
        atTop (𝓝 Real.pi) := by
    have hcomp := (Real.continuousAt_log hdiv_pos.ne').tendsto.comp hratio_tend
    have hmul : Tendsto (fun n : ℕ ↦ t * Real.log (((a : ℝ) * n + b) / ((c : ℝ) * n + d)))
        atTop (𝓝 (t * Real.log ((a : ℝ) / c))) :=
      tendsto_const_nhds.mul hcomp
    rwa [show t * Real.log ((a : ℝ) / c) = Real.pi by dsimp [t]; field_simp [hlog_ne]] at hmul
  have hexp_tend :
      Tendsto (fun n : ℕ ↦
          ‖((Circle.exp (t * Real.log (((a : ℝ) * n + b) / ((c : ℝ) * n + d))) : Circle) : ℂ) -
            1‖)
        atTop (𝓝 2) := by
    have hcont : Continuous (fun θ : ℝ ↦ ‖((Circle.exp θ : Circle) : ℂ) - 1‖) :=
      (continuous_subtype_val.comp Circle.exp.continuous).sub continuous_const |>.norm
    have hlim :
        Tendsto (fun n : ℕ ↦
            ‖((Circle.exp (t * Real.log (((a : ℝ) * n + b) / ((c : ℝ) * n + d))) : Circle) : ℂ) -
              1‖)
          atTop (𝓝 ‖((Circle.exp Real.pi : Circle) : ℂ) - 1‖) :=
      (hcont.tendsto Real.pi).comp hlog_tend
    have hnorm_pi : ‖((Circle.exp Real.pi : Circle) : ℂ) - 1‖ = 2 := by
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
      norm_num
    rwa [hnorm_pi] at hlim
  have hdiff_tend : Tendsto (diophDiff a b c d f) atTop (𝓝 2) := by
    refine hexp_tend.congr' ?_
    filter_upwards [eventually_linear_pos a c b d] with n hpos_n
    rcases hpos_n with ⟨h1, h2⟩
    rw [diophDiff_of_pos a b c d f h1 h2, circle_norm_sub_eq_norm_div_sub_one]
    have hm_eq : ((((⟨((a : ℤ) * n + b).toNat, by omega⟩ : ℕ+) : ℕ) : ℝ)) =
        (a : ℝ) * n + b := by
      have hZ : (((((a : ℤ) * n + b).toNat : ℕ) : ℤ)) = (a : ℤ) * n + b :=
        Int.toNat_of_nonneg h1.le
      exact_mod_cast hZ
    have hk_eq : ((((⟨((c : ℤ) * n + d).toNat, by omega⟩ : ℕ+) : ℕ) : ℝ)) =
        (c : ℝ) * n + d := by
      have hZ : (((((c : ℤ) * n + d).toNat : ℕ) : ℤ)) = (c : ℤ) * n + d :=
        Int.toNat_of_nonneg h2.le
      exact_mod_cast hZ
    have hm_pos : (0 : ℝ) < (((⟨((a : ℤ) * n + b).toNat, by omega⟩ : ℕ+) : ℕ) : ℝ) := by
      rw [hm_eq]; exact_mod_cast h1
    have hk_pos : (0 : ℝ) < (((⟨((c : ℤ) * n + d).toNat, by omega⟩ : ℕ+) : ℕ) : ℝ) := by
      rw [hk_eq]; exact_mod_cast h2
    have hdiv : f ⟨((a : ℤ) * n + b).toNat, by omega⟩ / f ⟨((c : ℤ) * n + d).toNat, by omega⟩ =
        Circle.exp (t * Real.log (((a : ℝ) * n + b) / ((c : ℝ) * n + d))) := by
      dsimp [f]
      rw [← Circle.exp_sub, ← mul_sub, ← Real.log_div hm_pos.ne' hk_pos.ne', hm_eq, hk_eq]
    rw [hdiv]
  rw [hdiff_tend.liminf_eq]
  norm_num

/-- When `a ≠ c`, there exist `f : Fin (1 : ℕ+) → (ℕ+ →* Circle)` and `ε > 0` such that
`diophApproxSet a b c d f ε` has lower asymptotic density `0`. -/
theorem exists_diophApproxSet_density_zero_of_ne {a c : ℕ+} (b d : ℤ) (hac : a ≠ c) :
    ∃ (f : Fin (1 : ℕ+) → (ℕ+ →* Circle)) (ε : ℝ),
      0 < ε ∧
        ProbabilityTheory.lowerAsymptoticDensity (diophApproxSet a b c d (r := 1) f ε) = 0 := by
  obtain ⟨f, hf⟩ := exists_cmf_liminf_pos_of_ne b d hac
  obtain ⟨ε, hε, hdens⟩ := diophApproxSet_eq_zero_of_liminf_pos hf
  exact ⟨fun _ ↦ f, ε, hε, hdens⟩

private lemma exists_prime_decomp_int {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    ∃ A : ℤ, ¬(p : ℤ) ∣ A ∧ z = (p : ℤ) ^ (padicValInt p z) * A := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hA⟩ := padicValInt_dvd (p := p) z
  refine ⟨A, ?_, hA⟩
  intro hpdvd
  obtain ⟨B, rfl⟩ := hpdvd
  have hdvd_succ : (p : ℤ) ^ (padicValInt p z + 1) ∣ z := by
    refine ⟨B, ?_⟩
    nth_rw 1 [hA]
    rw [pow_succ]
    ring
  rcases (padicValInt_dvd_iff (p := p) (padicValInt p z + 1) z).mp hdvd_succ with hz0 | hle
  · exact hz hz0
  · omega

private lemma emultiplicity_int_lt_ne_zero {p : ℕ} {z : ℤ} {M : ℕ∞}
    (hlt : emultiplicity (p : ℤ) z < M) : z ≠ 0 := by
  intro hz
  subst hz
  simp at hlt

/-- When `v_p(a) > max(v_p(b), v_p(d))`, `v_p(b) = v_p(d)`, and `b ≠ d` for some prime `p`,
there exists a completely multiplicative function `f : ℕ+ →* Circle` such that
`liminf_{n → ∞} ‖f(a * n + b) - f(a * n + d)‖ > 0`. -/
theorem exists_cmf_liminf_pos_of_eq_of_eq_val {a : ℕ+} {b d : ℤ} {p : ℕ}
    (hp : p.Prime)
    (hlt : max (emultiplicity (p : ℤ) b) (emultiplicity (p : ℤ) d) <
      emultiplicity (p : ℤ) (a : ℤ))
    (heq : emultiplicity (p : ℤ) b = emultiplicity (p : ℤ) d) (hbd : b ≠ d) :
    ∃ f : ℕ+ →* Circle, 0 < Filter.liminf (diophDiff a b a d f) Filter.atTop := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_ne : b ≠ 0 := emultiplicity_int_lt_ne_zero (lt_of_le_of_lt (le_max_left _ _) hlt)
  have hd_ne : d ≠ 0 := emultiplicity_int_lt_ne_zero (lt_of_le_of_lt (le_max_right _ _) hlt)
  have ha_ne : (a : ℤ) ≠ 0 := by exact_mod_cast a.ne_zero
  let α : ℕ := padicValInt p a
  let β : ℕ := padicValInt p b
  let δ : ℕ := padicValInt p d
  have hβ_eq_δ : β = δ := by
    have hcoe : (β : ℕ∞) = (δ : ℕ∞) := by
      dsimp [β, δ]
      rw [← emultiplicity_int_of_ne_zero hp hb_ne, ← emultiplicity_int_of_ne_zero hp hd_ne, heq]
    exact Nat.cast_injective hcoe
  have hβ_lt_α : β < α := by
    have hcoe : (β : ℕ∞) < (α : ℕ∞) := by
      dsimp [α, β]
      rw [← emultiplicity_int_of_ne_zero hp hb_ne, ← emultiplicity_int_of_ne_zero hp ha_ne]
      exact lt_of_le_of_lt (le_max_left _ _) hlt
    exact Nat.cast_lt.mp hcoe
  obtain ⟨A, -, ha_decomp⟩ := exists_prime_decomp_int hp ha_ne
  obtain ⟨B, hBp, hb_decomp⟩ := exists_prime_decomp_int hp hb_ne
  obtain ⟨D, hDp, hd_decomp⟩ := exists_prime_decomp_int hp hd_ne
  have hd_decomp' : d = (p : ℤ) ^ β * D := by rw [hβ_eq_δ]; exact hd_decomp
  have hBD_ne : B - D ≠ 0 := by
    intro h0
    have hBD : B = D := sub_eq_zero.mp h0
    apply hbd
    rw [hb_decomp, hd_decomp', hBD]
  let k : ℕ := padicValInt p (B - D)
  let M : ℕ := p ^ (k + 1)
  have hM_ne : M ≠ 0 := pow_ne_zero _ hp.ne_zero
  have : NeZero M := ⟨hM_ne⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop_B : IsCoprime B (M : ℤ) := by
    have h1 : IsCoprime B (p : ℤ) := (hp_int.coprime_iff_not_dvd.mpr hBp).symm
    simpa [M] using h1.pow_right (n := k + 1)
  have hcop_D : IsCoprime D (M : ℤ) := by
    have h1 : IsCoprime D (p : ℤ) := (hp_int.coprime_iff_not_dvd.mpr hDp).symm
    simpa [M] using h1.pow_right (n := k + 1)
  have huB_unit : IsUnit (B : ZMod M) :=
    isUnit_iff_exists_inv.mpr ⟨(B : ZMod M)⁻¹, ZMod.intCast_mul_inv_eq_one hcop_B⟩
  have huD_unit : IsUnit (D : ZMod M) :=
    isUnit_iff_exists_inv.mpr ⟨(D : ZMod M)⁻¹, ZMod.intCast_mul_inv_eq_one hcop_D⟩
  let uB : (ZMod M)ˣ := huB_unit.unit
  let uD : (ZMod M)ˣ := huD_unit.unit
  have huB_ne_uD : uB ≠ uD := by
    intro heq_u
    have hcast_eq : (B : ZMod M) = (D : ZMod M) := by
      have h1 := congrArg (fun u : (ZMod M)ˣ ↦ (u : ZMod M)) heq_u
      simpa [uB, uD] using h1
    have hsub0 : ((B - D : ℤ) : ZMod M) = 0 := by push_cast; exact sub_eq_zero.mpr hcast_eq
    have hdvd_M : (M : ℤ) ∣ B - D := (ZMod.intCast_zmod_eq_zero_iff_dvd (B - D) M).mp hsub0
    have hdvd_pow : (p : ℤ) ^ (k + 1) ∣ B - D := by simpa [M] using hdvd_M
    rcases (padicValInt_dvd_iff (p := p) (k + 1) (B - D)).mp hdvd_pow with h0 | hle
    · exact hBD_ne h0
    · dsimp [k] at hle; omega
  have hquot_ne : uB * uD⁻¹ ≠ 1 := by
    intro h1
    exact huB_ne_uD (mul_inv_eq_one.mp h1)
  have : NeZero ((Monoid.exponent (ZMod M)ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hχ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod M)ˣ ℂ hquot_ne
  have hχ_norm : ∀ u : (ZMod M)ˣ, ‖((χ u : ℂˣ) : ℂ)‖ = 1 := by
    intro u
    have hord_pos : 0 < orderOf u := orderOf_pos u
    have hpow_u : u ^ orderOf u = 1 := pow_orderOf_eq_one u
    have hpow_c : ((χ u : ℂˣ) : ℂ) ^ orderOf u = 1 := by
      have h1 : χ (u ^ orderOf u) = 1 := by rw [hpow_u, map_one]
      rw [map_pow] at h1
      simpa using congrArg (fun z : ℂˣ ↦ (z : ℂ)) h1
    have hnorm_pow : ‖((χ u : ℂˣ) : ℂ)‖ ^ orderOf u = 1 := by
      rw [← norm_pow, hpow_c, norm_one]
    by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
    · have := pow_lt_one₀ (norm_nonneg _) hlt1 hord_pos.ne'
      linarith
    · have := one_lt_pow₀ hgt1 hord_pos.ne'
      linarith
  let χ₀ : (ZMod M)ˣ →* Circle :=
    { toFun := fun u ↦ ⟨((χ u : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.mpr (hχ_norm u)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun u v ↦ Subtype.ext (by
        change ((χ (u * v) : ℂˣ) : ℂ) = ((χ u : ℂˣ) : ℂ) * ((χ v : ℂˣ) : ℂ)
        rw [map_mul, Units.val_mul]) }
  have hχ₀_coe : ∀ u : (ZMod M)ˣ, ((χ₀ u : Circle) : ℂ) = ((χ u : ℂˣ) : ℂ) := fun _ ↦ rfl
  have hdivMaxPow_cop : ∀ n : ℕ+, Nat.Coprime ((n : ℕ).divMaxPow p) M := by
    intro n
    have hndvd : ¬p ∣ (n : ℕ).divMaxPow p := Nat.not_dvd_divMaxPow hp.one_lt n.ne_zero
    exact ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right (k + 1)
  have hdivMaxPow_mul : ∀ m n : ℕ+,
      ((m * n : ℕ+) : ℕ).divMaxPow p = (m : ℕ).divMaxPow p * (n : ℕ).divMaxPow p := by
    intro m n
    have hmul_eq : p ^ multiplicity p (m * n : ℕ) *
          ((m : ℕ).divMaxPow p * (n : ℕ).divMaxPow p) =
        p ^ multiplicity p (m * n : ℕ) * ((m * n : ℕ).divMaxPow p) := by
      rw [Nat.pow_multiplicity_mul_divMaxPow, Nat.multiplicity_mul m.ne_zero n.ne_zero, pow_add]
      calc p ^ multiplicity p (m : ℕ) * p ^ multiplicity p (n : ℕ) *
            ((m : ℕ).divMaxPow p * (n : ℕ).divMaxPow p)
          = (p ^ multiplicity p (m : ℕ) * (m : ℕ).divMaxPow p) *
              (p ^ multiplicity p (n : ℕ) * (n : ℕ).divMaxPow p) := by ring
        _ = (m : ℕ) * (n : ℕ) := by
            rw [Nat.pow_multiplicity_mul_divMaxPow, Nat.pow_multiplicity_mul_divMaxPow]
    exact (Nat.mul_left_cancel (pow_pos hp.pos _) hmul_eq).symm
  let red : ℕ+ →* (ZMod M)ˣ :=
    { toFun := fun n ↦ ZMod.unitOfCoprime ((n : ℕ).divMaxPow p) (hdivMaxPow_cop n)
      map_one' := Units.ext (by simp)
      map_mul' := fun m n ↦ Units.ext (by
        rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
          ZMod.coe_unitOfCoprime, hdivMaxPow_mul, Nat.cast_mul]) }
  let f : ℕ+ →* Circle := χ₀.comp red
  refine ⟨f, ?_⟩
  let c₀ : ℝ := ‖((χ₀ (uB * uD⁻¹) : Circle) : ℂ) - 1‖
  have hc₀_pos : 0 < c₀ := by
    rw [norm_pos_iff, sub_ne_zero]
    intro h1
    rw [hχ₀_coe] at h1
    apply hχ
    exact Units.ext h1
  have hdiff_tend : Tendsto (diophDiff a b a d f) atTop (𝓝 c₀) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_linear_pos a a b d] with n hpos_n
    rcases hpos_n with ⟨h1, h2⟩
    rw [diophDiff_of_pos a b a d f h1 h2, circle_norm_sub_eq_norm_div_sub_one]
    let u : ℤ := (p : ℤ) ^ (α - β) * A * n + B
    let v : ℤ := (p : ℤ) ^ (α - β) * A * n + D
    have ha_eq : (a : ℤ) = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hβ_lt_α.le]
      exact ha_decomp
    have hnum_fact : (a : ℤ) * n + b = (p : ℤ) ^ β * u := by
      dsimp [u]; rw [ha_eq, hb_decomp]; ring
    have hden_fact : (a : ℤ) * n + d = (p : ℤ) ^ β * v := by
      dsimp [v]; rw [ha_eq, hd_decomp']; ring
    have hpβ_pos : (0 : ℤ) < (p : ℤ) ^ β := pow_pos (by exact_mod_cast hp.pos) β
    have hu_pos : 0 < u := by nlinarith
    have hv_pos : 0 < v := by nlinarith
    let pPow : ℕ+ := ⟨p ^ β, pow_pos hp.pos β⟩
    let uPN : ℕ+ := ⟨u.toNat, by omega⟩
    let vPN : ℕ+ := ⟨v.toNat, by omega⟩
    have hnum_eq : (⟨((a : ℤ) * n + b).toNat, by omega⟩ : ℕ+) = pPow * uPN := by
      apply PNat.coe_injective
      have hZ : (((pPow * uPN : ℕ+) : ℕ) : ℤ) = (a : ℤ) * n + b := by
        change ((p ^ β * u.toNat : ℕ) : ℤ) = _
        rw [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hu_pos.le, ← hnum_fact]
      have hL : (((((a : ℤ) * n + b).toNat : ℕ) : ℤ)) = (a : ℤ) * n + b :=
        Int.toNat_of_nonneg h1.le
      exact_mod_cast hL.trans hZ.symm
    have hden_eq : (⟨((a : ℤ) * n + d).toNat, by omega⟩ : ℕ+) = pPow * vPN := by
      apply PNat.coe_injective
      have hZ : (((pPow * vPN : ℕ+) : ℕ) : ℤ) = (a : ℤ) * n + d := by
        change ((p ^ β * v.toNat : ℕ) : ℤ) = _
        rw [Nat.cast_mul, Nat.cast_pow, Int.toNat_of_nonneg hv_pos.le, ← hden_fact]
      have hL : (((((a : ℤ) * n + d).toNat : ℕ) : ℤ)) = (a : ℤ) * n + d :=
        Int.toNat_of_nonneg h2.le
      exact_mod_cast hL.trans hZ.symm
    have hu_pndvd : ¬p ∣ (uPN : ℕ) := by
      intro hdvd
      have hdvdZ : (p : ℤ) ∣ u := by
        have h1' : (p : ℤ) ∣ (uPN : ℕ) := Int.natCast_dvd_natCast.mpr hdvd
        simpa [uPN, Int.toNat_of_nonneg hu_pos.le] using h1'
      have hpdvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (α - β) * A * n := by
        have h1' : (p : ℤ) ∣ (p : ℤ) ^ (α - β) := dvd_pow_self _ (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1' A) n
      exact hBp ((Int.dvd_add_right hpdvd_pow).mp hdvdZ)
    have hv_pndvd : ¬p ∣ (vPN : ℕ) := by
      intro hdvd
      have hdvdZ : (p : ℤ) ∣ v := by
        have h1' : (p : ℤ) ∣ (vPN : ℕ) := Int.natCast_dvd_natCast.mpr hdvd
        simpa [vPN, Int.toNat_of_nonneg hv_pos.le] using h1'
      have hpdvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (α - β) * A * n := by
        have h1' : (p : ℤ) ∣ (p : ℤ) ^ (α - β) := dvd_pow_self _ (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1' A) n
      exact hDp ((Int.dvd_add_right hpdvd_pow).mp hdvdZ)
    have hu_divMax : (uPN : ℕ).divMaxPow p = (uPN : ℕ) := by
      have hmul := Nat.pow_multiplicity_mul_divMaxPow p (uPN : ℕ)
      rw [multiplicity_eq_zero_of_not_dvd hu_pndvd, pow_zero, one_mul] at hmul
      exact hmul
    have hv_divMax : (vPN : ℕ).divMaxPow p = (vPN : ℕ) := by
      have hmul := Nat.pow_multiplicity_mul_divMaxPow p (vPN : ℕ)
      rw [multiplicity_eq_zero_of_not_dvd hv_pndvd, pow_zero, one_mul] at hmul
      exact hmul
    have hred_eq : red uPN * (red vPN)⁻¹ = uB * uD⁻¹ := by
      apply eq_mul_inv_of_mul_eq
      rw [mul_assoc, mul_comm (red vPN)⁻¹ uD, ← mul_assoc]
      apply mul_inv_eq_of_eq_mul
      rw [mul_comm uB (red vPN)]
      apply Units.ext
      push_cast
      have hred_u : ((red uPN : (ZMod M)ˣ) : ZMod M) = (u : ZMod M) := by
        change ((ZMod.unitOfCoprime ((uPN : ℕ).divMaxPow p) (hdivMaxPow_cop uPN) : (ZMod M)ˣ) :
          ZMod M) = _
        rw [ZMod.coe_unitOfCoprime, hu_divMax]
        have huZ : ((uPN : ℕ) : ℤ) = u := by
          change (u.toNat : ℤ) = u
          exact Int.toNat_of_nonneg hu_pos.le
        rw [← Int.cast_natCast, huZ]
      have hred_v : ((red vPN : (ZMod M)ˣ) : ZMod M) = (v : ZMod M) := by
        change ((ZMod.unitOfCoprime ((vPN : ℕ).divMaxPow p) (hdivMaxPow_cop vPN) : (ZMod M)ˣ) :
          ZMod M) = _
        rw [ZMod.coe_unitOfCoprime, hv_divMax]
        have hvZ : ((vPN : ℕ) : ℤ) = v := by
          change (v.toNat : ℤ) = v
          exact Int.toNat_of_nonneg hv_pos.le
        rw [← Int.cast_natCast, hvZ]
      have huB_coe : ((uB : (ZMod M)ˣ) : ZMod M) = (B : ZMod M) := rfl
      have huD_coe : ((uD : (ZMod M)ˣ) : ZMod M) = (D : ZMod M) := rfl
      rw [hred_u, hred_v, huB_coe, huD_coe]
      have hdvd_diff : (M : ℤ) ∣ u * D - v * B := by
        have hdiff_eq : u * D - v * B = (p : ℤ) ^ (α - β) * A * n * (D - B) := by
          dsimp [u, v]; ring
        have hp_dvd : (p : ℤ) ∣ (p : ℤ) ^ (α - β) := dvd_pow_self _ (by omega)
        have hpk_dvd : (p : ℤ) ^ k ∣ D - B := by
          have := padicValInt_dvd (p := p) (B - D)
          simpa [k, neg_sub] using this.neg_right
        have hM_dvd : (M : ℤ) ∣ (p : ℤ) ^ (α - β) * (D - B) := by
          have hpow : (M : ℤ) = (p : ℤ) ^ k * (p : ℤ) := by
            dsimp [M]; rw [pow_succ]
          rw [hpow, mul_comm ((p : ℤ) ^ (α - β))]
          exact mul_dvd_mul hpk_dvd hp_dvd
        rw [hdiff_eq]
        calc (M : ℤ) ∣ (p : ℤ) ^ (α - β) * (D - B) := hM_dvd
          _ ∣ (p : ℤ) ^ (α - β) * (D - B) * (A * n) := dvd_mul_right _ _
          _ = (p : ℤ) ^ (α - β) * A * n * (D - B) := by ring
      have hcast0 : ((u * D - v * B : ℤ) : ZMod M) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr hdvd_diff
      push_cast at hcast0
      exact sub_eq_zero.mp hcast0
    have hdiv_eq : f ⟨((a : ℤ) * n + b).toNat, by omega⟩ /
        f ⟨((a : ℤ) * n + d).toNat, by omega⟩ = χ₀ (uB * uD⁻¹) := by
      rw [hnum_eq, hden_eq, map_mul, map_mul, mul_div_mul_left_eq_div]
      dsimp [f]
      rw [div_eq_mul_inv, ← map_inv, ← map_mul, hred_eq]
    rw [hdiv_eq]
  rw [hdiff_tend.liminf_eq]
  exact hc₀_pos

/-- When `v_p(a) > max(v_p(b), v_p(d))`, `v_p(b) = v_p(d)`, and `b ≠ d` for some prime `p`,
there exist `f : Fin (1 : ℕ+) → (ℕ+ →* Circle)` and `ε > 0` such that `diophApproxSet a b a d f ε`
has lower asymptotic density `0`. -/
theorem exists_diophApproxSet_density_zero_of_eq_of_eq_val {a : ℕ+} {b d : ℤ} {p : ℕ}
    (hp : p.Prime)
    (hlt : max (emultiplicity (p : ℤ) b) (emultiplicity (p : ℤ) d) <
      emultiplicity (p : ℤ) (a : ℤ))
    (heq : emultiplicity (p : ℤ) b = emultiplicity (p : ℤ) d) (hbd : b ≠ d) :
    ∃ (f : Fin (1 : ℕ+) → (ℕ+ →* Circle)) (ε : ℝ),
      0 < ε ∧
        ProbabilityTheory.lowerAsymptoticDensity (diophApproxSet a b a d (r := 1) f ε) = 0 := by
  obtain ⟨f, hf⟩ := exists_cmf_liminf_pos_of_eq_of_eq_val hp hlt heq hbd
  obtain ⟨ε, hε, hdens⟩ := diophApproxSet_eq_zero_of_liminf_pos hf
  exact ⟨fun _ ↦ f, ε, hε, hdens⟩

/-- When `v_p(a) > max(v_p(b), v_p(d))` and `v_p(b) ≠ v_p(d)` for some prime `p`, there exists
a completely multiplicative function `f : ℕ+ →* Circle` such that
`liminf_{n → ∞} ‖f(a * n + b) - f(a * n + d)‖ > 0`. -/
theorem exists_cmf_liminf_pos_of_eq_of_ne_val {a : ℕ+} {b d : ℤ} {p : ℕ}
    (hp : p.Prime)
    (hlt : max (emultiplicity (p : ℤ) b) (emultiplicity (p : ℤ) d) <
      emultiplicity (p : ℤ) (a : ℤ))
    (hne : emultiplicity (p : ℤ) b ≠ emultiplicity (p : ℤ) d) :
    ∃ f : ℕ+ →* Circle, 0 < Filter.liminf (diophDiff a b a d f) Filter.atTop := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_ne : b ≠ 0 := emultiplicity_int_lt_ne_zero (lt_of_le_of_lt (le_max_left _ _) hlt)
  have hd_ne : d ≠ 0 := emultiplicity_int_lt_ne_zero (lt_of_le_of_lt (le_max_right _ _) hlt)
  have ha_ne : (a : ℤ) ≠ 0 := by exact_mod_cast a.ne_zero
  let α : ℕ := padicValInt p a
  let β : ℕ := padicValInt p b
  let δ : ℕ := padicValInt p d
  have hβ_ne_δ : β ≠ δ := by
    intro h
    apply hne
    dsimp [β, δ] at h
    rw [emultiplicity_int_of_ne_zero hp hb_ne, emultiplicity_int_of_ne_zero hp hd_ne, h]
  have hβ_lt_α : β < α := by
    have hcoe : (β : ℕ∞) < (α : ℕ∞) := by
      dsimp [α, β]
      rw [← emultiplicity_int_of_ne_zero hp hb_ne, ← emultiplicity_int_of_ne_zero hp ha_ne]
      exact lt_of_le_of_lt (le_max_left _ _) hlt
    exact Nat.cast_lt.mp hcoe
  have hδ_lt_α : δ < α := by
    have hcoe : (δ : ℕ∞) < (α : ℕ∞) := by
      dsimp [α, δ]
      rw [← emultiplicity_int_of_ne_zero hp hd_ne, ← emultiplicity_int_of_ne_zero hp ha_ne]
      exact lt_of_le_of_lt (le_max_right _ _) hlt
    exact Nat.cast_lt.mp hcoe
  obtain ⟨A, -, ha_decomp⟩ := exists_prime_decomp_int hp ha_ne
  obtain ⟨B, hBp, hb_decomp⟩ := exists_prime_decomp_int hp hb_ne
  obtain ⟨D, hDp, hd_decomp⟩ := exists_prime_decomp_int hp hd_ne
  let k : ℕ := ((β : ℤ) - (δ : ℤ)).natAbs
  have hk_pos : 0 < k := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hβ_ne_δ))
  have hmult_pow : ∀ m : ℕ, multiplicity p (p ^ m) = m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Nat.multiplicity_mul hp.ne_zero (pow_ne_zero m hp.ne_zero),
        Nat.Prime.multiplicity_self, ih, add_comm]
  let f : ℕ+ →* Circle :=
    { toFun := fun n ↦ Circle.exp ((multiplicity p (n : ℕ) : ℝ) * (Real.pi / (k : ℝ)))
      map_one' := by simp
      map_mul' := fun m n ↦ by
        rw [PNat.mul_coe, Nat.multiplicity_mul m.ne_zero n.ne_zero, Nat.cast_add, add_mul,
          Circle.exp_add] }
  refine ⟨f, ?_⟩
  have hdiff_tend : Tendsto (diophDiff a b a d f) atTop (𝓝 2) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_linear_pos a a b d] with n hpos_n
    rcases hpos_n with ⟨h1, h2⟩
    rw [diophDiff_of_pos a b a d f h1 h2, circle_norm_sub_eq_norm_div_sub_one]
    let u : ℤ := (p : ℤ) ^ (α - β) * A * n + B
    let v : ℤ := (p : ℤ) ^ (α - δ) * A * n + D
    have ha_eq_β : (a : ℤ) = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hβ_lt_α.le]
      exact ha_decomp
    have ha_eq_δ : (a : ℤ) = (p : ℤ) ^ δ * ((p : ℤ) ^ (α - δ) * A) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hδ_lt_α.le]
      exact ha_decomp
    have hnum_fact : (a : ℤ) * n + b = (p : ℤ) ^ β * u := by
      dsimp [u]; rw [ha_eq_β, hb_decomp]; ring
    have hden_fact : (a : ℤ) * n + d = (p : ℤ) ^ δ * v := by
      dsimp [v]; rw [ha_eq_δ, hd_decomp]; ring
    have hpβ_pos : (0 : ℤ) < (p : ℤ) ^ β := pow_pos (by exact_mod_cast hp.pos) β
    have hpδ_pos : (0 : ℤ) < (p : ℤ) ^ δ := pow_pos (by exact_mod_cast hp.pos) δ
    have hu_pos : 0 < u := by nlinarith
    have hv_pos : 0 < v := by nlinarith
    have hu_pndvd : ¬p ∣ u.toNat := by
      intro hdvd
      have hdvdZ : (p : ℤ) ∣ u := by
        have h1' : (p : ℤ) ∣ (u.toNat : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
        simpa [Int.toNat_of_nonneg hu_pos.le] using h1'
      have hpdvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (α - β) * A * n := by
        have h1' : (p : ℤ) ∣ (p : ℤ) ^ (α - β) := dvd_pow_self _ (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1' A) n
      exact hBp ((Int.dvd_add_right hpdvd_pow).mp hdvdZ)
    have hv_pndvd : ¬p ∣ v.toNat := by
      intro hdvd
      have hdvdZ : (p : ℤ) ∣ v := by
        have h1' : (p : ℤ) ∣ (v.toNat : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
        simpa [Int.toNat_of_nonneg hv_pos.le] using h1'
      have hpdvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (α - δ) * A * n := by
        have h1' : (p : ℤ) ∣ (p : ℤ) ^ (α - δ) := dvd_pow_self _ (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1' A) n
      exact hDp ((Int.dvd_add_right hpdvd_pow).mp hdvdZ)
    have hmult_num : multiplicity p ((a : ℤ) * n + b).toNat = β := by
      have heqN : ((a : ℤ) * n + b).toNat = p ^ β * u.toNat := by
        have hZ : ((((a : ℤ) * n + b).toNat : ℕ) : ℤ) = ((p ^ β * u.toNat : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg h1.le, Nat.cast_mul, Nat.cast_pow,
            Int.toNat_of_nonneg hu_pos.le, hnum_fact]
        exact_mod_cast hZ
      rw [heqN, Nat.multiplicity_mul (pow_ne_zero β hp.ne_zero) (by omega),
        hmult_pow, multiplicity_eq_zero_of_not_dvd hu_pndvd, add_zero]
    have hmult_den : multiplicity p ((a : ℤ) * n + d).toNat = δ := by
      have heqN : ((a : ℤ) * n + d).toNat = p ^ δ * v.toNat := by
        have hZ : ((((a : ℤ) * n + d).toNat : ℕ) : ℤ) = ((p ^ δ * v.toNat : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg h2.le, Nat.cast_mul, Nat.cast_pow,
            Int.toNat_of_nonneg hv_pos.le, hden_fact]
        exact_mod_cast hZ
      rw [heqN, Nat.multiplicity_mul (pow_ne_zero δ hp.ne_zero) (by omega),
        hmult_pow, multiplicity_eq_zero_of_not_dvd hv_pndvd, add_zero]
    have hdiv_eq : f ⟨((a : ℤ) * n + b).toNat, by omega⟩ /
        f ⟨((a : ℤ) * n + d).toNat, by omega⟩ =
        Circle.exp (((β : ℝ) - δ) * (Real.pi / (k : ℝ))) := by
      dsimp [f]
      rw [hmult_num, hmult_den, ← Circle.exp_sub, sub_mul]
    rw [hdiv_eq]
    have hpi : Circle.exp (((β : ℝ) - δ) * (Real.pi / (k : ℝ))) = Circle.exp Real.pi := by
      rcases lt_or_gt_of_ne hβ_ne_δ with hlt_bd | hgt_bd
      · have hk_val : (k : ℝ) = (δ : ℝ) - β := by
          have hkZ : (k : ℤ) = (δ : ℤ) - β := by dsimp [k]; omega
          exact_mod_cast hkZ
        have hne_sub : (δ : ℝ) - β ≠ 0 := by
          exact_mod_cast (show (δ : ℤ) - β ≠ 0 by omega)
        have harg : ((β : ℝ) - δ) * (Real.pi / (k : ℝ)) = -Real.pi := by
          rw [hk_val]
          field_simp [hne_sub]
          ring
        rw [harg]
        apply Circle.ext
        rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_neg, neg_mul,
          Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      · have hk_val : (k : ℝ) = (β : ℝ) - δ := by
          have hkZ : (k : ℤ) = (β : ℤ) - δ := by dsimp [k]; omega
          exact_mod_cast hkZ
        have hne_sub : (β : ℝ) - δ ≠ 0 := by
          exact_mod_cast (show (β : ℤ) - δ ≠ 0 by omega)
        have harg : ((β : ℝ) - δ) * (Real.pi / (k : ℝ)) = Real.pi := by
          rw [hk_val]
          field_simp [hne_sub]
        rw [harg]
    rw [hpi, Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num
  rw [hdiff_tend.liminf_eq]
  norm_num

/-- Combined necessity corollary: if `a ≠ c`, or `a = c` with `b ≠ d` and `a ∤ lcm(b, d)`,
then there exist `f : Fin (1 : ℕ+) → (ℕ+ →* Circle)` and `ε > 0` such that
`diophApproxSet a b c d f ε` has lower asymptotic density `0`. -/
theorem exists_diophApproxSet_density_zero_of_not_dvd_lcm {a c : ℕ+} {b d : ℤ}
    (h : a ≠ c ∨ (a = c ∧ b ≠ d ∧ ¬((a : ℤ) ∣ (Int.lcm b d : ℤ)))) :
    ∃ (f : Fin (1 : ℕ+) → (ℕ+ →* Circle)) (ε : ℝ),
      0 < ε ∧
        ProbabilityTheory.lowerAsymptoticDensity (diophApproxSet a b c d (r := 1) f ε) = 0 := by
  rcases h with hac | ⟨rfl, hbd, hndvd⟩
  · exact exists_diophApproxSet_density_zero_of_ne b d hac
  · obtain ⟨p, hp, hlt⟩ := (not_dvd_int_lcm_iff_exists_prime_lt a b d).mp hndvd
    by_cases heq : emultiplicity (p : ℤ) b = emultiplicity (p : ℤ) d
    · exact exists_diophApproxSet_density_zero_of_eq_of_eq_val hp hlt heq hbd
    · obtain ⟨f, hf⟩ := exists_cmf_liminf_pos_of_eq_of_ne_val hp hlt heq
      obtain ⟨ε, hε, hdens⟩ := diophApproxSet_eq_zero_of_liminf_pos hf
      exact ⟨fun _ ↦ f, ε, hε, hdens⟩

/-- Counterexample showing that `b ≠ d` is necessary in `\label{lem:dio_a=c}`:
for `a = 2`, `b = d = 1`, and `p = 2`, all valuation hypotheses hold while `diophDiff 2 1 2 1 f`
has `liminf` equal to `0` for every `f : ℕ+ →* Circle`. -/
theorem lem_dio_2_1_2_1_counterexample :
    Nat.Prime 2 ∧
      max (emultiplicity (2 : ℤ) 1) (emultiplicity (2 : ℤ) 1) < emultiplicity (2 : ℤ) 2 ∧
      emultiplicity (2 : ℤ) 1 = emultiplicity (2 : ℤ) 1 ∧
      ∀ f : ℕ+ →* Circle, Filter.liminf (diophDiff 2 1 2 1 f) Filter.atTop = 0 := by
  refine ⟨Nat.prime_two, ?_, rfl, fun f ↦ ?_⟩
  · have h1 : emultiplicity (2 : ℤ) 1 = 0 := by
      have h1' := emultiplicity_int_of_ne_zero Nat.prime_two one_ne_zero
      rw [padicValInt.one, Nat.cast_zero] at h1'
      exact h1'
    have h2 : emultiplicity (2 : ℤ) 2 = 1 := by
      have h2' := emultiplicity_int_of_ne_zero Nat.prime_two (by decide : (2 : ℤ) ≠ 0)
      change emultiplicity (2 : ℤ) 2 = (padicValInt 2 (2 : ℕ) : ℕ∞) at h2'
      rw [h2', padicValInt.self Nat.one_lt_two, Nat.cast_one]
    rw [h1, h2]
    decide
  · have hzero : diophDiff 2 1 2 1 f = fun _ ↦ 0 := by
      ext n
      rw [diophDiff_def]
      split_ifs <;> simp
    rw [hzero, Filter.liminf_const]

end Papers.arxiv_2409_12936
