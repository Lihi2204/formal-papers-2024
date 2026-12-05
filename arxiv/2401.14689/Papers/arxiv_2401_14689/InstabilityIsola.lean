module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.InstabilityCriteria

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# First Degenerate Instability Case, Critical Curve `ν_Re`, and Hadamard Discriminant Expansion

Degenerate eigenvalue dichotomy (`\label{degenerateisola}`, `\label{eigs}`), critical real-part
curve `ν_Re(ε)` (`\label{numax}`), maximum real-part expansion (`\label{degenerateexpnuRe}`), and
three-step Hadamard discriminant decomposition (`\label{degenerateexpD}`) for Berti–Maspero–Ventura
(*"First isola of modulational instability of Stokes waves in deep water"*, `arXiv:2401.14689`,
`PD7.tex`, L1109–1190), proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Set
open scoped Topology

/-! ### 1. Analytic Remainder Combinators and Shifted Taylor Expansions -/

theorem hasDerivAt_fst_of_analyticAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : AnalyticAt ℝ f p) : HasDerivAt (fun x ↦ f (x, p.2)) (fderiv ℝ f p (1, 0)) p.1 :=
  hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

theorem hasDerivAt_snd_of_analyticAt {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : AnalyticAt ℝ f p) : HasDerivAt (fun y ↦ f (p.1, y)) (fderiv ℝ f p (0, 1)) p.2 :=
  hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

theorem analyticAt_sqrt_of_pos {x₀ : ℝ} (hx₀ : 0 < x₀) : AnalyticAt ℝ Real.sqrt x₀ := by
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 - x₀) (2 * Real.sqrt x₀) (Real.sqrt x₀) := by
    simpa using ((hasDerivAt_id (Real.sqrt x₀)).pow 2).sub_const x₀
  have hder : deriv (fun z : ℝ ↦ z ^ 2 - x₀) (Real.sqrt x₀) ≠ 0 := by
    rw [hd.deriv]; have := Real.sqrt_pos.2 hx₀; positivity
  obtain ⟨g, hga, _, _, hiff⟩ := AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
    (f := fun p : ℝ × ℝ ↦ p.2 ^ 2 - p.1) (u := (x₀, Real.sqrt x₀))
    ((analyticAt_snd.pow 2).sub analyticAt_fst) (sub_eq_zero.2 (Real.sq_sqrt hx₀.le)) hder
  refine hga.congr ?_
  filter_upwards [(continuousAt_id.prodMk Real.continuous_sqrt.continuousAt).tendsto.eventually
    hiff, Ioi_mem_nhds hx₀] with x hx hpos
  exact hx.1 (sub_eq_zero.2 (Real.sq_sqrt (mem_Ioi.1 hpos).le))

theorem isAnalyticBigO1_iff_exists_pow_mul {R : ℝ → ℝ} {m : ℕ} :
    IsAnalyticBigO1 R m ↔ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ R =ᶠ[𝓝 0] fun ε ↦ ε ^ m * g ε := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg, heq⟩ ↦ (IsAnalyticBigO1.of_pow_mul m hg).congr heq.symm⟩
  obtain ⟨g, hga, hgeq⟩ := h.analyticAt.exists_eventuallyEq_sum_add_pow_mul m
  refine ⟨g, hga, ?_⟩; filter_upwards [hgeq] with ε hε
  have hs : (∑ i ∈ Finset.range m, (ε ^ i / ↑i.factorial) • iteratedDeriv i R 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [h.iteratedDeriv_eq_zero (Finset.mem_range.1 hi)]
  rw [hε, hs, zero_add, smul_eq_mul]

private lemma list_sum_nonneg (M : List (ℕ × ℕ)) (x y : ℝ) :
    0 ≤ (M.map fun mn ↦ |x| ^ mn.1 * |y| ^ mn.2).sum :=
  List.sum_nonneg fun z hz ↦ by obtain ⟨mn, _, rfl⟩ := List.mem_map.1 hz; positivity

private lemma mem_list_monomial_le {M : List (ℕ × ℕ)} {mn : ℕ × ℕ} (hmn : mn ∈ M)
    (x y : ℝ) : |x| ^ mn.1 * |y| ^ mn.2 ≤ (M.map fun uv ↦ |x| ^ uv.1 * |y| ^ uv.2).sum := by
  induction M with | nil => cases hmn | cons hd tl ih =>
    simp only [List.mem_cons, List.map_cons, List.sum_cons] at hmn ⊢
    rcases hmn with rfl | htl
    · linarith [list_sum_nonneg tl x y]
    · have : 0 ≤ |x| ^ hd.1 * |y| ^ hd.2 := by positivity
      linarith [ih htl]

private lemma monomial_le_list_sum_of_dom {M : List (ℕ × ℕ)} {a b : ℕ}
    (hdom : ∃ mn ∈ M, mn.1 ≤ a ∧ mn.2 ≤ b) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x| ^ a * |y| ^ b ≤ (M.map fun uv ↦ |x| ^ uv.1 * |y| ^ uv.2).sum :=
  let ⟨mn, hmn, h1, h2⟩ := hdom
  (mul_le_mul (pow_le_pow_of_le_one (abs_nonneg x) hx h1)
    (pow_le_pow_of_le_one (abs_nonneg y) hy h2) (by positivity) (by positivity)).trans
    (mem_list_monomial_le hmn x y)

private lemma list_sum_le_of_dom {M₁ M₂ : List (ℕ × ℕ)}
    (hM : ∀ mn₁ ∈ M₁, ∃ mn₂ ∈ M₂, mn₂.1 ≤ mn₁.1 ∧ mn₂.2 ≤ mn₁.2) {x y : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : (M₁.map fun mn ↦ |x| ^ mn.1 * |y| ^ mn.2).sum ≤
      (M₁.length : ℝ) * (M₂.map fun mn ↦ |x| ^ mn.1 * |y| ^ mn.2).sum := by
  induction M₁ with | nil => simp | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm (tl.length : ℝ) 1, add_mul, one_mul]
    exact add_le_add (monomial_le_list_sum_of_dom (hM hd (by simp)) hx hy)
      (ih fun mn hmn ↦ hM mn (List.mem_cons_of_mem _ hmn))

private lemma list_mul_monomial_sum (M : List (ℕ × ℕ)) (a b : ℕ) (x y : ℝ) :
    |x| ^ a * |y| ^ b * (M.map fun mn ↦ |x| ^ mn.1 * |y| ^ mn.2).sum =
      ((M.map fun mn ↦ (mn.1 + a, mn.2 + b)).map fun uv ↦ |x| ^ uv.1 * |y| ^ uv.2).sum := by
  induction M with | nil => simp | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih, pow_add]; ring

private lemma list_prod_sum_le {M₁ M₂ M : List (ℕ × ℕ)}
    (hM : ∀ mn₁ ∈ M₁, ∀ mn₂ ∈ M₂, ∃ mn ∈ M, mn.1 ≤ mn₁.1 + mn₂.1 ∧ mn.2 ≤ mn₁.2 + mn₂.2)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (M₁.map fun mn ↦ |x| ^ mn.1 * |y| ^ mn.2).sum *
      (M₂.map fun mn ↦ |x| ^ mn.1 * |y| ^ mn.2).sum ≤
      ((M₁.length * M₂.length : ℕ) : ℝ) * (M.map fun mn ↦ |x| ^ mn.1 * |y| ^ mn.2).sum := by
  induction M₁ with | nil => simp | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, Nat.cast_mul,
      Nat.cast_add, one_mul]
    rw [add_comm ((tl.length : ℝ) * (M₂.length : ℝ) * _) _]
    refine add_le_add ?_ (by simpa [Nat.cast_mul, mul_assoc] using
      (ih fun u hu v hv ↦ hM u (List.mem_cons_of_mem _ hu) v hv))
    have hdom := list_sum_le_of_dom (M₁ := M₂.map fun mn ↦ (mn.1 + hd.1, mn.2 + hd.2)) (M₂ := M)
      (fun uv huv ↦ by
        obtain ⟨mn₂, hmn₂, rfl⟩ := List.mem_map.1 huv
        obtain ⟨mn, hmn, h1, h2⟩ := hM hd (by simp) mn₂ hmn₂
        exact ⟨mn, hmn, by omega, by omega⟩) hx hy
    rw [List.length_map] at hdom; exact (list_mul_monomial_sum M₂ hd.1 hd.2 x y).trans_le hdom

private lemma add_pow_le_two_pow_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a : ℕ) :
    (x + y) ^ a ≤ 2 ^ a * (x ^ a + y ^ a) := by
  have hxy : x + y ≤ 2 * max x y := by
    cases le_total x y <;> linarith [le_max_left x y, le_max_right x y]
  refine (pow_le_pow_left₀ (by positivity) hxy a).trans ((mul_pow 2 (max x y) a).trans_le ?_)
  cases le_total x y with
  | inl h =>
    rw [max_eq_right h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hx a)) (by positivity)
  | inr h =>
    rw [max_eq_left h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hy a)) (by positivity)

private lemma list_shift_sum_le {M₁ M₂ : List (ℕ × ℕ)} {d : ℕ} {K w x y : ℝ} (hK : 0 ≤ K)
    (hw : |w| ≤ K * |y| ^ d + |x|) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hM : ∀ mn ∈ M₁, (∃ mn₂ ∈ M₂, mn₂.1 = 0 ∧ mn₂.2 ≤ d * mn.1 + mn.2) ∧
      (∃ mn₂ ∈ M₂, mn₂.1 ≤ mn.1 ∧ mn₂.2 ≤ mn.2)) :
    (M₁.map fun mn ↦ |w| ^ mn.1 * |y| ^ mn.2).sum ≤
      (M₁.map fun mn ↦ (2 : ℝ) ^ mn.1 * (K ^ mn.1 + 1)).sum *
        (M₂.map fun mn ↦ |x| ^ mn.1 * |y| ^ mn.2).sum := by
  induction M₁ with | nil => simp | cons mn tl ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    refine add_le_add ?_ (ih fun m' hm' ↦ hM m' (List.mem_cons_of_mem _ hm'))
    obtain ⟨hdom1, hdom2⟩ := hM mn (by simp)
    have hpow : |w| ^ mn.1 * |y| ^ mn.2 ≤ (2 : ℝ) ^ mn.1 *
        (K ^ mn.1 * (|x| ^ 0 * |y| ^ (d * mn.1 + mn.2)) + |x| ^ mn.1 * |y| ^ mn.2) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw mn.1) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (add_pow_le_two_pow_mul (by positivity) (abs_nonneg _) _)
          (by positivity)).trans_eq (by
            rw [mul_pow, ← pow_mul, pow_zero, one_mul, mul_add, add_mul, mul_assoc, pow_add]; ring))
    have hd1 := monomial_le_list_sum_of_dom (a := 0) (b := d * mn.1 + mn.2)
      (let ⟨u, hu, hu1, hu2⟩ := hdom1; ⟨u, hu, by omega, hu2⟩) hx hy
    have hd2 := monomial_le_list_sum_of_dom hdom2 hx hy
    refine hpow.trans ?_
    rw [show (2 : ℝ) ^ mn.1 * (K ^ mn.1 + 1) * (M₂.map fun uv ↦ |x| ^ uv.1 * |y| ^ uv.2).sum =
      (2 : ℝ) ^ mn.1 * (K ^ mn.1 * (M₂.map fun uv ↦ |x| ^ uv.1 * |y| ^ uv.2).sum +
        (M₂.map fun uv ↦ |x| ^ uv.1 * |y| ^ uv.2).sum) by ring]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hd1 (pow_nonneg hK mn.1)) hd2) (by positivity)

private lemma bigO_const_mul {R : ℝ × ℝ → ℝ} {M : List (ℕ × ℕ)} (c : ℝ) (h : IsAnalyticBigO R M) :
    IsAnalyticBigO (fun p ↦ c * R p) M := by
  rcases (IsAnalyticBigO_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO_def _ _).2 ⟨analyticAt_const.mul ha, (|c| + 1) * C, by positivity, ?_⟩
  filter_upwards [hbd] with p hp; rw [Real.norm_eq_abs] at hp ⊢; rw [abs_mul, mul_assoc]
  exact mul_le_mul (by linarith [abs_nonneg c]) hp (abs_nonneg _) (by positivity)

private lemma bigO_neg {R : ℝ × ℝ → ℝ} {M : List (ℕ × ℕ)} (h : IsAnalyticBigO R M) :
    IsAnalyticBigO (fun p ↦ -R p) M :=
  (bigO_const_mul (-1) h).congr (.of_forall fun p ↦ by ring)

private lemma bigO_sub {R₁ R₂ : ℝ × ℝ → ℝ} {M : List (ℕ × ℕ)} (h₁ : IsAnalyticBigO R₁ M)
    (h₂ : IsAnalyticBigO R₂ M) : IsAnalyticBigO (fun p ↦ R₁ p - R₂ p) M :=
  (h₁.add (bigO_neg h₂)).congr (.of_forall fun p ↦ by ring)

private lemma bigO_of_monomial_analyticAt (a b : ℕ) {g : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    {M : List (ℕ × ℕ)} (hdom : ∃ mn ∈ M, mn.1 ≤ a ∧ mn.2 ≤ b) :
    IsAnalyticBigO (fun p ↦ p.1 ^ a * p.2 ^ b * g p) M := by
  refine (IsAnalyticBigO_def _ _).2
    ⟨((analyticAt_fst.pow a).mul (analyticAt_snd.pow b)).mul hg, |g 0| + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hg.continuousAt.tendsto 1 one_pos,
    Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with p hgp hp
  rw [Real.dist_eq] at hgp; rw [Metric.mem_ball, Prod.dist_eq] at hp
  have hg_le : |g p| ≤ |g 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (g p) (g 0)]
  have hx : |p.1| ≤ 1 := (by simpa [Real.dist_eq] using (max_lt_iff.1 hp).1 : |p.1| < 1).le
  have hy : |p.2| ≤ 1 := (by simpa [Real.dist_eq] using (max_lt_iff.1 hp).2 : |p.2| < 1).le
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, mul_comm (_ * _) |g p|]
  exact mul_le_mul hg_le (monomial_le_list_sum_of_dom hdom hx hy) (by positivity) (by positivity)

private lemma bigO_mono {R : ℝ × ℝ → ℝ} {M₁ M₂ : List (ℕ × ℕ)} (h : IsAnalyticBigO R M₁)
    (hM : ∀ mn₁ ∈ M₁, ∃ mn₂ ∈ M₂, mn₂.1 ≤ mn₁.1 ∧ mn₂.2 ≤ mn₁.2) : IsAnalyticBigO R M₂ := by
  rcases (IsAnalyticBigO_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO_def _ _).2 ⟨ha, C * ((M₁.length : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [hbd, Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with p hp hball
  rw [Metric.mem_ball, Prod.dist_eq] at hball
  have hx : |p.1| ≤ 1 := (by simpa [Real.dist_eq] using (max_lt_iff.1 hball).1 : |p.1| < 1).le
  have hy : |p.2| ≤ 1 := (by simpa [Real.dist_eq] using (max_lt_iff.1 hball).2 : |p.2| < 1).le
  have h1 := mul_le_mul_of_nonneg_left (list_sum_le_of_dom hM hx hy) hC.le
  exact hp.trans (h1.trans (by nlinarith [list_sum_nonneg M₂ p.1 p.2]))

private lemma bigO_mul_monomial (a b : ℕ) {R : ℝ × ℝ → ℝ} {M₁ M₂ : List (ℕ × ℕ)}
    (h : IsAnalyticBigO R M₁)
    (hM : ∀ mn ∈ M₁, ∃ mn₂ ∈ M₂, mn₂.1 ≤ mn.1 + a ∧ mn₂.2 ≤ mn.2 + b) :
    IsAnalyticBigO (fun p ↦ p.1 ^ a * p.2 ^ b * R p) M₂ := by
  rcases (IsAnalyticBigO_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine bigO_mono (M₁ := M₁.map fun mn ↦ (mn.1 + a, mn.2 + b))
    ((IsAnalyticBigO_def _ _).2 ⟨((analyticAt_fst.pow a).mul (analyticAt_snd.pow b)).mul ha,
      C, hC, ?_⟩) fun mn' hmn' ↦ by obtain ⟨mn, hmn, rfl⟩ := List.mem_map.1 hmn'; exact hM mn hmn
  filter_upwards [hbd] with p hp; rw [Real.norm_eq_abs] at hp ⊢
  rw [abs_mul, abs_mul, abs_pow, abs_pow]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ |p.1| ^ a * |p.2| ^ b)).trans_eq ?_
  rw [← mul_assoc, mul_comm (|p.1| ^ a * |p.2| ^ b) C, mul_assoc,
    list_mul_monomial_sum M₁ a b p.1 p.2]

private lemma bigO_mul {R₁ R₂ : ℝ × ℝ → ℝ} {M₁ M₂ M : List (ℕ × ℕ)}
    (h₁ : IsAnalyticBigO R₁ M₁) (h₂ : IsAnalyticBigO R₂ M₂)
    (hM : ∀ mn₁ ∈ M₁, ∀ mn₂ ∈ M₂, ∃ mn ∈ M, mn.1 ≤ mn₁.1 + mn₂.1 ∧ mn.2 ≤ mn₁.2 + mn₂.2) :
    IsAnalyticBigO (fun p ↦ R₁ p * R₂ p) M := by
  rcases (IsAnalyticBigO_def _ _).1 h₁ with ⟨ha₁, C₁, hC₁, hbd₁⟩
  rcases (IsAnalyticBigO_def _ _).1 h₂ with ⟨ha₂, C₂, hC₂, hbd₂⟩
  set N : ℝ := ((M₁.length * M₂.length : ℕ) : ℝ) + 1
  refine (IsAnalyticBigO_def _ _).2 ⟨ha₁.mul ha₂, C₁ * C₂ * N, by positivity, ?_⟩
  filter_upwards [hbd₁, hbd₂, Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with p hp₁ hp₂ hball
  rw [Real.norm_eq_abs] at hp₁ hp₂ ⊢; rw [Metric.mem_ball, Prod.dist_eq] at hball
  have hx : |p.1| ≤ 1 := (by simpa [Real.dist_eq] using (max_lt_iff.1 hball).1 : |p.1| < 1).le
  have hy : |p.2| ≤ 1 := (by simpa [Real.dist_eq] using (max_lt_iff.1 hball).2 : |p.2| < 1).le
  rw [abs_mul]
  have hm := mul_le_mul hp₁ hp₂ (abs_nonneg _) (mul_nonneg hC₁.le (list_sum_nonneg M₁ p.1 p.2))
  have hm' : C₁ * (M₁.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum *
      (C₂ * (M₂.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum) ≤
      C₁ * C₂ * (((M₁.length * M₂.length : ℕ) : ℝ) *
        (M.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum) := by
    rw [show C₁ * (M₁.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum *
        (C₂ * (M₂.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum) =
      C₁ * C₂ * ((M₁.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum *
        (M₂.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum) by ring]
    exact mul_le_mul_of_nonneg_left (list_prod_sum_le hM hx hy) (by positivity)
  refine hm.trans (hm'.trans ?_); simp only [N]; rw [mul_assoc (C₁ * C₂), add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (list_sum_nonneg M p.1 p.2))
    (by positivity)

private lemma bigO_shift_fst {R : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} {d : ℕ} {M₁ M₂ : List (ℕ × ℕ)}
    (hd : 1 ≤ d) (hR : IsAnalyticBigO R M₁) (hφ : IsAnalyticBigO1 φ d)
    (hM : ∀ mn ∈ M₁, (∃ mn₂ ∈ M₂, mn₂.1 = 0 ∧ mn₂.2 ≤ d * mn.1 + mn.2) ∧
      (∃ mn₂ ∈ M₂, mn₂.1 ≤ mn.1 ∧ mn₂.2 ≤ mn.2)) :
    IsAnalyticBigO (fun p ↦ R (φ p.2 + p.1, p.2)) M₂ := by
  have hφ0 := hφ.eq_zero_of_pos hd
  rcases (IsAnalyticBigO_def _ _).1 hR with ⟨haR, C, hC, hRbd⟩
  rcases (IsAnalyticBigO1_def _ _).1 hφ with ⟨haφ, K, hK, hφbd⟩
  let sh : ℝ × ℝ → ℝ × ℝ := fun p ↦ (φ p.2 + p.1, p.2)
  have hsha : AnalyticAt ℝ sh 0 :=
    ((haφ.comp_of_eq analyticAt_snd rfl).add analyticAt_fst).prod analyticAt_snd
  have hsh0 : sh 0 = 0 := Prod.ext (by simp [sh, hφ0]) rfl
  set W : ℝ := (M₁.map fun mn ↦ (2 : ℝ) ^ mn.1 * (K ^ mn.1 + 1)).sum + 1
  have hW0 : 0 < W := by
    have : 0 ≤ (M₁.map fun mn ↦ (2 : ℝ) ^ mn.1 * (K ^ mn.1 + 1)).sum :=
      List.sum_nonneg fun z hz ↦ by obtain ⟨mn, _, rfl⟩ := List.mem_map.1 hz; positivity
    linarith
  refine (IsAnalyticBigO_def _ _).2 ⟨haR.comp_of_eq hsha hsh0, C * W, mul_pos hC hW0, ?_⟩
  have htsh : Tendsto sh (𝓝 0) (𝓝 0) := by simpa [hsh0] using hsha.continuousAt.tendsto
  filter_upwards [htsh.eventually hRbd, continuous_snd.continuousAt.tendsto.eventually hφbd,
    Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with p hpR hpφ hball
  rw [Real.norm_eq_abs] at hpR hpφ ⊢; rw [Metric.mem_ball, Prod.dist_eq] at hball
  have hx : |p.1| ≤ 1 := (by simpa [Real.dist_eq] using (max_lt_iff.1 hball).1 : |p.1| < 1).le
  have hy : |p.2| ≤ 1 := (by simpa [Real.dist_eq] using (max_lt_iff.1 hball).2 : |p.2| < 1).le
  have habs : |φ p.2 + p.1| ≤ K * |p.2| ^ d + |p.1| :=
    (abs_add_le _ _).trans (add_le_add hpφ le_rfl)
  have h1 := mul_le_mul_of_nonneg_left (list_shift_sum_le hK.le habs hx hy hM) hC.le
  exact hpR.trans (h1.trans (by simp only [W]; nlinarith [list_sum_nonneg M₂ p.1 p.2]))

private lemma mu0_sub_muStar_bigO1_two (H : InstabilityAssumptionH) :
    IsAnalyticBigO1 (fun ε ↦ mu0Fun H ε - H.muStar) 2 :=
  (((mu0Fun_exp H).mono (by decide)).add
    ((pow_bigO1 2).const_mul (-(T₂ H / T₁ H)))).congr (.of_forall fun ε ↦ by ring)

private lemma fderiv_fst_shift_mu0 {H : InstabilityAssumptionH} {g : ℝ × ℝ → ℝ}
    (hg : AnalyticAt ℝ g (H.muStar, 0)) : ∀ᶠ ε : ℝ in 𝓝 0,
      fderiv ℝ (fun p : ℝ × ℝ ↦ g (mu0Fun H p.2 + p.1, p.2)) (0, ε) (1, 0) =
        deriv (fun μ : ℝ ↦ g (μ, ε)) (mu0Fun H ε) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ g (mu0Fun H p.2 + p.1, p.2)
  have hF : AnalyticAt ℝ F 0 := hg.comp_of_eq
    ((((analyticAt_mu0Fun H).comp_of_eq analyticAt_snd rfl).add analyticAt_fst).prod
      analyticAt_snd) (Prod.ext (by simp [mu0Fun_zero H]) rfl)
  have htend : Tendsto (fun ε : ℝ ↦ (mu0Fun H ε, ε)) (𝓝 0) (𝓝 (H.muStar, 0)) := by
    simpa [mu0Fun_zero H] using
      ((analyticAt_mu0Fun H).continuousAt.prodMk continuous_id.continuousAt).tendsto
  filter_upwards [htend.eventually hg.eventually_analyticAt,
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      hF.eventually_analyticAt] with ε h1 h2
  have hFc := h2.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun ν ↦ (ν, ε)) 0
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 ε))
  change HasDerivAt (fun ν ↦ F (ν, ε)) (fderiv ℝ F (0, ε) (1, 0)) 0 at hFc
  have h1' : AnalyticAt ℝ g (mu0Fun H ε + 0, ε) := by simpa using h1
  have hgc := h1'.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun ν ↦ (mu0Fun H ε + ν, ε)) 0
    (((hasDerivAt_id 0).const_add (mu0Fun H ε)).prodMk (hasDerivAt_const 0 ε))
  change HasDerivAt (fun ν ↦ g (mu0Fun H ε + ν, ε)) (fderiv ℝ g (mu0Fun H ε + 0, ε) (1, 0)) 0
    at hgc
  have hdg := h1.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun μ : ℝ ↦ (μ, ε))
    (mu0Fun H ε) ((hasDerivAt_id (mu0Fun H ε)).prodMk (hasDerivAt_const (mu0Fun H ε) ε))
  change HasDerivAt (fun μ ↦ g (μ, ε)) (fderiv ℝ g (mu0Fun H ε, ε) (1, 0)) (mu0Fun H ε) at hdg
  have h2d := hgc.deriv; simp only [add_zero] at h2d
  exact hFc.deriv.symm.trans (h2d.trans hdg.deriv.symm)

private lemma deriv_traceT_mu0_sub_T1 (H : InstabilityAssumptionH) :
    IsAnalyticBigO1 (fun ε ↦ deriv (fun μ ↦ traceT H μ ε) (mu0Fun H ε) - T₁ H) 2 := by
  let φ : ℝ → ℝ := fun ε ↦ mu0Fun H ε - H.muStar
  have hφa : AnalyticAt ℝ φ 0 := (analyticAt_mu0Fun H).sub analyticAt_const
  have hφ0 : φ 0 = 0 := by simp [φ, mu0Fun_zero H]
  have hφ2 : IsAnalyticBigO1 φ 2 := mu0_sub_muStar_bigO1_two H
  let R₀ : ℝ → ℝ := fun δ ↦ traceT H (H.muStar + δ) 0 - T₁ H * δ
  let RT : ℝ × ℝ → ℝ := fun p ↦
    traceT H (H.muStar + p.1) p.2 - (traceT H (H.muStar + p.1) 0 + T₂ H * p.2 ^ 2)
  have hR0 : IsAnalyticBigO1 R₀ 2 := expT_zero H
  have hRT : IsAnalyticBigO RT [(0, 3), (1, 2), (2, 1)] := expT H
  have hRT' := hRT.fderiv_fst_comp_curve (by decide) (by decide) hφ2
  have hdR0 : IsAnalyticBigO1 (fun ε ↦ deriv R₀ (φ ε)) 2 := by
    have hd0 : deriv R₀ 0 = 0 := by
      simpa [iteratedDeriv_one] using hR0.iteratedDeriv_eq_zero (k := 1) (by decide)
    simpa using (by simpa [Finset.sum_range_one, hd0] using
      IsAnalyticBigO1.of_analyticAt_sub_sum hR0.analyticAt.deriv 1 :
        IsAnalyticBigO1 (deriv R₀) 1).comp_isAnalyticBigO1 (by decide) hφ2
  have htend : Tendsto (fun ε : ℝ ↦ (φ ε, ε)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [hφ0] using (hφa.continuousAt.prodMk continuous_id.continuousAt).tendsto
  have htendφ : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [hφ0] using hφa.continuousAt.tendsto
  refine (hdR0.add hRT').congr ?_
  filter_upwards [htend.eventually hRT.analyticAt.eventually_analyticAt,
    htendφ.eventually hR0.analyticAt.eventually_analyticAt] with ε h3 h4
  have h1 : HasDerivAt (fun x : ℝ ↦ T₁ H * x + T₂ H * ε ^ 2) (T₁ H) (φ ε) := by
    simpa using ((hasDerivAt_id (φ ε)).const_mul (T₁ H)).add_const (T₂ H * ε ^ 2)
  have h3d := h3.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun x : ℝ ↦ (x, ε)) (φ ε) ((hasDerivAt_id (φ ε)).prodMk (hasDerivAt_const (φ ε) ε))
  change HasDerivAt (fun x : ℝ ↦ RT (x, ε)) (fderiv ℝ RT (φ ε, ε) (1, 0)) (φ ε) at h3d
  have htot := ((h1.fun_add h4.differentiableAt.hasDerivAt).fun_add h3d).deriv
  have hsh : deriv (fun x : ℝ ↦ traceT H (H.muStar + x) ε) (φ ε) =
      deriv (fun μ : ℝ ↦ traceT H μ ε) (mu0Fun H ε) := by
    have hcomp := deriv_comp_add_const (fun μ : ℝ ↦ traceT H μ ε) H.muStar (φ ε)
    rw [show φ ε + H.muStar = mu0Fun H ε by simp [φ]] at hcomp
    simpa [add_comm H.muStar] using hcomp
  rw [show (fun x : ℝ ↦ T₁ H * x + T₂ H * ε ^ 2 + R₀ x + RT (x, ε)) =
    fun x ↦ traceT H (H.muStar + x) ε from funext fun x ↦ by simp [RT, R₀]; ring] at htot
  rw [← hsh, htot]; ring

private lemma analyticAt_traceT (H : InstabilityAssumptionH) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ traceT H p.1 p.2) (H.muStar, 0) :=
  (H.analytic_α.fun_add H.analytic_γ).congr (.of_forall fun p ↦ (traceT_def H p.1 p.2).symm)

/-- Shifted trace expansion around `μ₀(ε)` (`\label{Tnuexp}`). -/
theorem traceT_nu_exp (H : InstabilityAssumptionH) :
    IsAnalyticBigO (fun p ↦ traceT H (mu0Fun H p.2 + p.1) p.2 - T₁ H * p.1)
      [(1, 2), (2, 0)] := by
  let f : ℝ × ℝ → ℝ := fun p ↦ traceT H (mu0Fun H p.2 + p.1) p.2
  have hfa : AnalyticAt ℝ f 0 := (analyticAt_traceT H).comp_of_eq (x := (0 : ℝ × ℝ))
    ((((analyticAt_mu0Fun H).comp_of_eq analyticAt_snd rfl).add analyticAt_fst).prod analyticAt_snd)
    (Prod.ext (by simp [mu0Fun_zero H]) rfl)
  obtain ⟨q₂, hq₂a, hq₂eq⟩ := hadamard_fst_twice hfa
  have hder : IsAnalyticBigO1 (fun ε ↦ fderiv ℝ f (0, ε) (1, 0) - T₁ H) 2 :=
    (deriv_traceT_mu0_sub_T1 H).congr <| by
      filter_upwards [fderiv_fst_shift_mu0 (analyticAt_traceT H)] with ε hε; rw [hε]
  obtain ⟨gd, hgda, hgdeq⟩ := isAnalyticBigO1_iff_exists_pow_mul.1 hder
  have ht1 : IsAnalyticBigO (fun p : ℝ × ℝ ↦ p.1 ^ 1 * p.2 ^ 2 * gd p.2) [(1, 2), (2, 0)] :=
    bigO_of_monomial_analyticAt 1 2 (hgda.comp_of_eq analyticAt_snd rfl)
      ⟨(1, 2), by simp, le_rfl, le_rfl⟩
  have ht2 : IsAnalyticBigO (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 0 * q₂ p) [(1, 2), (2, 0)] :=
    bigO_of_monomial_analyticAt 2 0 hq₂a ⟨(2, 0), by simp, le_rfl, le_rfl⟩
  refine (ht1.add ht2).congr ?_
  filter_upwards [hq₂eq,
    continuous_snd.continuousAt.tendsto.eventually (eventually_traceT_mu0Fun H),
    continuous_snd.continuousAt.tendsto.eventually hgdeq] with p e2 hT0 ed
  change p.1 ^ 1 * p.2 ^ 2 * gd p.2 + p.1 ^ 2 * p.2 ^ 0 * q₂ p = f p - T₁ H * p.1
  have h0 : f (0, p.2) = 0 := by simpa [f] using hT0
  have hed : fderiv ℝ f (0, p.2) (1, 0) - T₁ H = p.2 ^ 2 * gd p.2 := ed
  rw [e2, h0]; linear_combination -p.1 * hed

/-- Shifted off-diagonal expansion around `μ₀(ε)` when `β₁ = 0` (`\label{bnuexp}`). -/
theorem beta_nu_exp (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0) :
    IsAnalyticBigO (fun p ↦ H.β (mu0Fun H p.2 + p.1, p.2) -
        ((H.β₃ - H.β₂ * (T₂ H / T₁ H)) * p.2 ^ 4 + H.β₂ * p.1 * p.2 ^ 2))
      [(0, 5), (1, 3), (2, 2), (3, 1)] := by
  let φ : ℝ → ℝ := fun ε ↦ mu0Fun H ε - H.muStar
  have hφ2 : IsAnalyticBigO1 φ 2 := mu0_sub_muStar_bigO1_two H
  have hφ3 : IsAnalyticBigO1 (fun ε ↦ φ ε + (T₂ H / T₁ H) * ε ^ 2) 3 :=
    (mu0Fun_exp H).congr (.of_forall fun ε ↦ by simp [φ]; ring)
  obtain ⟨gφ, hgφa, hgφeq⟩ := isAnalyticBigO1_iff_exists_pow_mul.1 hφ3
  have hb_sh := bigO_shift_fst (M₂ := [(0, 5), (1, 3), (2, 2), (3, 1)]) (by decide) H.expb hφ2
    (by decide)
  have hb_lin : IsAnalyticBigO (fun p : ℝ × ℝ ↦ H.β₂ * (p.1 ^ 0 * p.2 ^ 5 * gφ p.2))
      [(0, 5), (1, 3), (2, 2), (3, 1)] :=
    bigO_const_mul H.β₂ (bigO_of_monomial_analyticAt 0 5 (hgφa.comp_of_eq analyticAt_snd rfl)
      ⟨(0, 5), by simp, le_rfl, le_rfl⟩)
  refine (hb_sh.add hb_lin).congr ?_
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hgφeq] with p hp
  have hp' : (mu0Fun H p.2 - H.muStar) + T₂ H / T₁ H * p.2 ^ 2 = p.2 ^ 3 * gφ p.2 := hp
  change H.β (H.muStar + ((mu0Fun H p.2 - H.muStar) + p.1), p.2) -
      (H.β₁ * p.2 ^ 2 + H.β₂ * ((mu0Fun H p.2 - H.muStar) + p.1) * p.2 ^ 2 + H.β₃ * p.2 ^ 4) +
      H.β₂ * (p.1 ^ 0 * p.2 ^ 5 * gφ p.2) =
    H.β (mu0Fun H p.2 + p.1, p.2) -
      ((H.β₃ - H.β₂ * (T₂ H / T₁ H)) * p.2 ^ 4 + H.β₂ * p.1 * p.2 ^ 2)
  rw [show H.muStar + ((mu0Fun H p.2 - H.muStar) + p.1) = mu0Fun H p.2 + p.1 by ring, hβ₁]
  linear_combination -H.β₂ * p.2 ^ 2 * hp'

/-- Shifted discriminant expansion in the first degenerate case (`\label{degenerateexpD}`). -/
theorem degenerate_expD (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0) :
    IsAnalyticBigO (fun p ↦ discrD H (mu0Fun H p.2 + p.1) p.2 -
        (4 * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) ^ 2 * p.2 ^ 8 - T₁ H ^ 2 * p.1 ^ 2 +
          8 * H.β₂ * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * p.1 * p.2 ^ 6))
      [(0, 9), (1, 7), (2, 2), (3, 0)] := by
  let κ : ℝ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  let M : List (ℕ × ℕ) := [(0, 9), (1, 7), (2, 2), (3, 0)]
  have hT := traceT_nu_exp H; have hb := beta_nu_exp H hβ₁
  have h1 : IsAnalyticBigO (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 4 * (4 * H.β₂ ^ 2)) M :=
    bigO_of_monomial_analyticAt 2 4 analyticAt_const ⟨(2, 2), by simp [M], by decide, by decide⟩
  have h2 := bigO_const_mul (8 * κ) (bigO_mul_monomial 0 4 (M₂ := M) hb (by decide))
  have h3 := bigO_const_mul (8 * H.β₂) (bigO_mul_monomial 1 2 (M₂ := M) hb (by decide))
  have h4 := bigO_const_mul 4 (bigO_mul (M := M) hb hb (by decide))
  have h5 := bigO_const_mul (-2 * T₁ H) (bigO_mul_monomial 1 0 (M₂ := M) hT (by decide))
  have h6 := bigO_neg (bigO_mul (M := M) hT hT (by decide))
  refine (((((h1.add h2).add h3).add h4).add h5).add h6).congr (.of_forall fun p ↦ ?_)
  simp only [discrD_def, κ]; ring

/-- Shifted imaginary-shift expansion around `μ₀(ε)` (`\label{degenerateexpS}`). -/
theorem degenerate_expS (H : InstabilityAssumptionH) :
    IsAnalyticBigO (fun p ↦ sumS H (mu0Fun H p.2 + p.1) p.2 -
        (2 * H.omegaStar + (H.γ₁ - H.α₁) * p.1 +
          (H.γ₂ - H.α₂ - (H.γ₁ - H.α₁) * (T₂ H / T₁ H)) * p.2 ^ 2))
      [(0, 3), (1, 2), (2, 0)] := by
  let φ : ℝ → ℝ := fun ε ↦ mu0Fun H ε - H.muStar
  have hφ2 : IsAnalyticBigO1 φ 2 := mu0_sub_muStar_bigO1_two H
  have hφ3 : IsAnalyticBigO1 (fun ε ↦ φ ε + (T₂ H / T₁ H) * ε ^ 2) 3 :=
    (mu0Fun_exp H).congr (.of_forall fun ε ↦ by simp [φ]; ring)
  obtain ⟨gφ, hgφa, hgφeq⟩ := isAnalyticBigO1_iff_exists_pow_mul.1 hφ3
  have hS0_1d : IsAnalyticBigO1
      (fun δ ↦ (H.γ₀ δ + H.α₀ δ) - (2 * H.omegaStar + (H.γ₁ - H.α₁) * δ)) 2 :=
    (H.γ₀_exp.add H.α₀_exp).congr (.of_forall fun δ ↦ by ring)
  obtain ⟨g0, hg0a, hg0eq⟩ := isAnalyticBigO1_iff_exists_pow_mul.1 hS0_1d
  have hS0_2d : IsAnalyticBigO
      (fun p : ℝ × ℝ ↦ (H.γ₀ p.1 + H.α₀ p.1) - (2 * H.omegaStar + (H.γ₁ - H.α₁) * p.1))
      [(2, 0)] := (bigO_of_monomial_analyticAt 2 0 (hg0a.comp_of_eq analyticAt_fst rfl)
    ⟨(2, 0), by simp, le_rfl, le_rfl⟩).congr <| by
      filter_upwards [continuous_fst.continuousAt.tendsto.eventually hg0eq] with p hp
      have hp' : H.γ₀ p.1 + H.α₀ p.1 - (2 * H.omegaStar + (H.γ₁ - H.α₁) * p.1) =
          p.1 ^ 2 * g0 p.1 := hp
      change p.1 ^ 2 * p.2 ^ 0 * g0 p.1 = _; rw [hp']; ring
  have h1 := bigO_shift_fst (M₂ := [(0, 3), (1, 2), (2, 0)]) (by decide) hS0_2d hφ2 (by decide)
  have h2 := bigO_shift_fst (M₂ := [(0, 3), (1, 2), (2, 0)]) (by decide)
    (bigO_sub H.expc H.expa) hφ2 (by decide)
  have h3 := bigO_const_mul (H.γ₁ - H.α₁) (bigO_of_monomial_analyticAt 0 3
    (M := [(0, 3), (1, 2), (2, 0)]) (hgφa.comp_of_eq analyticAt_snd rfl)
    ⟨(0, 3), by simp, le_rfl, le_rfl⟩)
  refine ((h1.add h2).add h3).congr ?_
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hgφeq] with p hp
  have hp' : (mu0Fun H p.2 - H.muStar) + T₂ H / T₁ H * p.2 ^ 2 = p.2 ^ 3 * gφ p.2 := hp
  change H.γ₀ ((mu0Fun H p.2 - H.muStar) + p.1) + H.α₀ ((mu0Fun H p.2 - H.muStar) + p.1) -
      (2 * H.omegaStar + (H.γ₁ - H.α₁) * ((mu0Fun H p.2 - H.muStar) + p.1)) +
      (H.γ (H.muStar + ((mu0Fun H p.2 - H.muStar) + p.1), p.2) -
        (H.γ₀ ((mu0Fun H p.2 - H.muStar) + p.1) + H.γ₂ * p.2 ^ 2) -
        (H.α (H.muStar + ((mu0Fun H p.2 - H.muStar) + p.1), p.2) -
          (-H.α₀ ((mu0Fun H p.2 - H.muStar) + p.1) + H.α₂ * p.2 ^ 2))) +
      (H.γ₁ - H.α₁) * (p.1 ^ 0 * p.2 ^ 3 * gφ p.2) = _
  rw [show H.muStar + ((mu0Fun H p.2 - H.muStar) + p.1) = mu0Fun H p.2 + p.1 by ring]
  simp only [sumS_def]; linear_combination -(H.γ₁ - H.α₁) * hp'

/-! ### 2. Eigenvalue Dichotomy and Maximum Real Part -/

private lemma bigO1_of_mul_pow {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) {k m : ℕ}
    (h : IsAnalyticBigO1 (fun ε ↦ ε ^ k * f ε) (k + m)) : IsAnalyticBigO1 f m := by
  obtain ⟨g, hga, hgeq⟩ := isAnalyticBigO1_iff_exists_pow_mul.1 h
  have hsub : AnalyticAt ℝ (fun ε ↦ f ε - ε ^ m * g ε) 0 := hf.sub ((analyticAt_id.pow m).mul hga)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hgeq.and hsub.eventually_analyticAt)
  refine isAnalyticBigO1_iff_exists_pow_mul.2 ⟨g, hga, ?_⟩
  have hne_eq : ∀ z ∈ Metric.ball (0 : ℝ) ρ, z ≠ 0 → f z - z ^ m * g z = 0 := fun z hz hzne ↦ by
    have hz_eq : z ^ k * f z = z ^ (k + m) * g z := (hball z hz).1
    exact (mul_eq_zero.1 (by rw [mul_sub, hz_eq, pow_add, mul_assoc, sub_self] :
      z ^ k * (f z - z ^ m * g z) = 0)).resolve_left (pow_ne_zero k hzne)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with ε hε
  by_cases h0 : ε = 0
  · subst h0
    have hc := (hball 0 (Metric.mem_ball_self hρ)).2.continuousAt
    have hlim : Tendsto (fun z ↦ f z - z ^ m * g z) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hρ),
          self_mem_nhdsWithin] with z hz hzne; exact (hne_eq z hz hzne).symm)
    exact sub_eq_zero.1 (tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim)
  · exact sub_eq_zero.1 (hne_eq ε hε h0)

/-- Three-step Hadamard factorization in the first variable for bivariate analytic maps at `0`. -/
theorem hadamard_fst_three {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ c₀ c₁ c₂ : ℝ → ℝ, ∃ q₃ : ℝ × ℝ → ℝ,
      AnalyticAt ℝ c₀ 0 ∧ AnalyticAt ℝ c₁ 0 ∧ AnalyticAt ℝ c₂ 0 ∧ AnalyticAt ℝ q₃ 0 ∧
      (∀ ε, c₀ ε = f (0, ε)) ∧ (∀ᶠ ε in 𝓝 0, c₁ ε = fderiv ℝ f (0, ε) (1, 0)) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 0,
        f p = c₀ p.2 + c₁ p.2 * p.1 + c₂ p.2 * p.1 ^ 2 + q₃ p * p.1 ^ 3 := by
  obtain ⟨q₁, hq₁a, hq₁0, hq₁eq⟩ := hadamard_fst hf
  obtain ⟨q₂, hq₂a, _, hq₂eq⟩ := hadamard_fst hq₁a
  obtain ⟨q₃, hq₃a, _, hq₃eq⟩ := hadamard_fst hq₂a
  refine ⟨fun ε ↦ f (0, ε), fun ε ↦ q₁ (0, ε), fun ε ↦ q₂ (0, ε), q₃,
    hf.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
    hq₁a.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,
    hq₂a.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl, hq₃a, fun _ ↦ rfl, hq₁0, ?_⟩
  filter_upwards [hq₁eq, hq₂eq, hq₃eq] with p e1 e2 e3; rw [e1, e2, e3]; ring

/-- Three-step Hadamard decomposition of `D(μ₀(ε) + ν, ε)` when `β₁ = 0`
(`\label{degenerateexpD}`). -/
theorem discrD_hadamard_three (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0) :
    ∃ d₀ d₁ d₂ : ℝ → ℝ, ∃ qD₃ : ℝ × ℝ → ℝ,
      AnalyticAt ℝ d₀ 0 ∧ AnalyticAt ℝ d₁ 0 ∧ AnalyticAt ℝ d₂ 0 ∧ AnalyticAt ℝ qD₃ 0 ∧
      (∀ᶠ ε in 𝓝 0, d₀ ε = 4 * H.β (mu0Fun H ε, ε) ^ 2) ∧
      IsAnalyticBigO1 (fun ε ↦ d₀ ε - 4 * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) ^ 2 * ε ^ 8) 9 ∧
      IsAnalyticBigO1 (fun ε ↦ d₁ ε - 8 * H.β₂ * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 6) 7 ∧
      IsAnalyticBigO1 (fun ε ↦ d₂ ε - (-T₁ H ^ 2)) 2 ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 0, discrD H (mu0Fun H p.2 + p.1) p.2 =
          d₀ p.2 + d₁ p.2 * p.1 + d₂ p.2 * p.1 ^ 2 + qD₃ p * p.1 ^ 3 := by
  let κ : ℝ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  let fT : ℝ × ℝ → ℝ := fun p ↦ traceT H (mu0Fun H p.2 + p.1) p.2
  have hfTa : AnalyticAt ℝ fT 0 := (analyticAt_traceT H).comp_of_eq (x := (0 : ℝ × ℝ))
    ((((analyticAt_mu0Fun H).comp_of_eq analyticAt_snd rfl).add analyticAt_fst).prod analyticAt_snd)
    (Prod.ext (by simp [mu0Fun_zero H]) rfl)
  obtain ⟨t₀, t₁, t₂, qT₃, _, ht₁a, ht₂a, hqT₃a, ht₀_eq, ht₁_eq, hfTeq⟩ := hadamard_fst_three hfTa
  have ht₁_exp : IsAnalyticBigO1 (fun ε ↦ t₁ ε - T₁ H) 2 := (deriv_traceT_mu0_sub_T1 H).congr <| by
    filter_upwards [ht₁_eq, fderiv_fst_shift_mu0 (analyticAt_traceT H)] with ε h1 h2; rw [h1, h2]
  let Rb : ℝ × ℝ → ℝ := fun p ↦ H.β (mu0Fun H p.2 + p.1, p.2) - (κ * p.2 ^ 4 + H.β₂ * p.1 * p.2 ^ 2)
  have hRb : IsAnalyticBigO Rb [(0, 5), (1, 3), (2, 2), (3, 1)] := beta_nu_exp H hβ₁
  obtain ⟨rb₀, rb₁, rb₂, qb₃, _, hrb₁a, hrb₂a, hqb₃a, hrb₀_eq, _, hRbeq⟩ :=
    hadamard_fst_three hRb.analyticAt
  have hrb₁_3 : IsAnalyticBigO1 rb₁ 3 := by
    have hp_pos := hRb.comp_pair (m := 5) (by decide) le_rfl (pow_bigO1 2)
      ((pow_bigO1 1).congr (.of_forall fun ε ↦ pow_one ε)) (by decide)
    have hp_neg := hRb.comp_pair (m := 5) (by decide) le_rfl (pow_bigO1 2).neg
      ((pow_bigO1 1).congr (.of_forall fun ε ↦ pow_one ε)) (by decide)
    have hrem6 : IsAnalyticBigO1 (fun ε ↦ ε ^ 6 * (qb₃ (ε ^ 2, ε) + qb₃ (-(ε ^ 2), ε))) 5 :=
      (IsAnalyticBigO1.of_pow_mul 6
        ((hqb₃a.comp_of_eq ((analyticAt_id.pow 2).prod analyticAt_id) (Prod.ext (by simp) rfl)).add
          (hqb₃a.comp_of_eq ((analyticAt_id.pow 2).neg.prod analyticAt_id)
            (Prod.ext (by simp) rfl)))).mono (by decide)
    have h2rb : IsAnalyticBigO1 (fun ε ↦ ε ^ 2 * (2 * rb₁ ε)) 5 := by
      refine ((hp_pos.sub hp_neg).sub hrem6).congr ?_
      have ht1 : Tendsto (fun ε : ℝ ↦ (ε ^ 2, ε)) (𝓝 0) (𝓝 (0, 0)) := by
        simpa using ((continuous_id.pow 2).prodMk continuous_id).continuousAt.tendsto (x := (0 : ℝ))
      have ht2 : Tendsto (fun ε : ℝ ↦ (-(ε ^ 2), ε)) (𝓝 0) (𝓝 (0, 0)) := by
        simpa using ((continuous_id.pow 2).neg.prodMk continuous_id).continuousAt.tendsto
          (x := (0 : ℝ))
      filter_upwards [ht1.eventually hRbeq, ht2.eventually hRbeq] with ε e1 e2
      have e1' : Rb (ε ^ 2, ε) = rb₀ ε + rb₁ ε * ε ^ 2 + rb₂ ε * (ε ^ 2) ^ 2 +
          qb₃ (ε ^ 2, ε) * (ε ^ 2) ^ 3 := e1
      have e2' : Rb (-(ε ^ 2), ε) = rb₀ ε + rb₁ ε * -(ε ^ 2) + rb₂ ε * (-(ε ^ 2)) ^ 2 +
          qb₃ (-(ε ^ 2), ε) * (-(ε ^ 2)) ^ 3 := e2
      change Rb (ε ^ 2, ε) - Rb (-(ε ^ 2), ε) - ε ^ 6 * (qb₃ (ε ^ 2, ε) + qb₃ (-(ε ^ 2), ε)) =
        ε ^ 2 * (2 * rb₁ ε); rw [e1', e2']; ring
    exact ((bigO1_of_mul_pow (k := 2) (m := 3) (analyticAt_const.fun_mul hrb₁a) h2rb).const_mul
      2⁻¹).congr (.of_forall fun ε ↦ by dsimp only; ring)
  let b₀ : ℝ → ℝ := fun ε ↦ H.β (mu0Fun H ε, ε)
  let b₁ : ℝ → ℝ := fun ε ↦ H.β₂ * ε ^ 2 + rb₁ ε
  have hb₀a : AnalyticAt ℝ b₀ 0 := H.analytic_β.comp_of_eq
    ((analyticAt_mu0Fun H).prod analyticAt_id) (Prod.ext (mu0Fun_zero H) rfl)
  have hb₁a : AnalyticAt ℝ b₁ 0 := (analyticAt_const.mul (analyticAt_id.pow 2)).add hrb₁a
  have hb₀_exp : IsAnalyticBigO1 (fun ε ↦ b₀ ε - κ * ε ^ 4) 5 := by
    simpa [b₀, κ, hβ₁] using beta_mu0_expansion H
  have hb₀_4 : IsAnalyticBigO1 b₀ 4 := ((hb₀_exp.mono (by decide)).add
    ((pow_bigO1 4).const_mul κ)).congr (.of_forall fun ε ↦ by ring)
  have hb₁_2 : IsAnalyticBigO1 b₁ 2 := ((pow_bigO1 2).const_mul H.β₂ |>.add
    (hrb₁_3.mono (by decide))).congr (.of_forall fun _ ↦ rfl)
  let d₀ : ℝ → ℝ := fun ε ↦ 4 * b₀ ε ^ 2
  let d₁ : ℝ → ℝ := fun ε ↦ 8 * b₀ ε * b₁ ε
  let d₂ : ℝ → ℝ := fun ε ↦ 4 * b₁ ε ^ 2 + 8 * b₀ ε * rb₂ ε - t₁ ε ^ 2
  let qD₃ : ℝ × ℝ → ℝ := fun p ↦
    let ε := p.2; let ν := p.1
    4 * (2 * b₀ ε * qb₃ p + 2 * b₁ ε * rb₂ ε + (2 * b₁ ε * qb₃ p + rb₂ ε ^ 2) * ν +
      2 * rb₂ ε * qb₃ p * ν ^ 2 + qb₃ p ^ 2 * ν ^ 3) -
      (2 * t₁ ε * t₂ ε + (2 * t₁ ε * qT₃ p + t₂ ε ^ 2) * ν +
        2 * t₂ ε * qT₃ p * ν ^ 2 + qT₃ p ^ 2 * ν ^ 3)
  have hcS {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ g p.2) 0 :=
    hg.comp_of_eq analyticAt_snd rfl
  have hqD₃a : AnalyticAt ℝ qD₃ 0 := by
    dsimp only [qD₃]
    exact (analyticAt_const.mul
      (((((analyticAt_const.mul (hcS hb₀a)).mul hqb₃a).add
          ((analyticAt_const.mul (hcS hb₁a)).mul (hcS hrb₂a))).add
        ((((analyticAt_const.mul (hcS hb₁a)).mul hqb₃a).add ((hcS hrb₂a).pow 2)).mul
          analyticAt_fst)).add
        (((analyticAt_const.mul (hcS hrb₂a)).mul hqb₃a).mul (analyticAt_fst.pow 2)) |>.add
        ((hqb₃a.pow 2).mul (analyticAt_fst.pow 3)))).sub
      (((((analyticAt_const.mul (hcS ht₁a)).mul (hcS ht₂a)).add
          ((((analyticAt_const.mul (hcS ht₁a)).mul hqT₃a).add ((hcS ht₂a).pow 2)).mul
            analyticAt_fst)).add
        (((analyticAt_const.mul (hcS ht₂a)).mul hqT₃a).mul (analyticAt_fst.pow 2))).add
        ((hqT₃a.pow 2).mul (analyticAt_fst.pow 3)))
  have hd₀_9 : IsAnalyticBigO1 (fun ε ↦ d₀ ε - 4 * κ ^ 2 * ε ^ 8) 9 :=
    ((((pow_bigO1 4).mul hb₀_exp).const_mul (8 * κ)).add
      (((hb₀_exp.mul hb₀_exp).mono (by decide : 9 ≤ 5 + 5)).const_mul 4)).congr
      (.of_forall fun ε ↦ by simp only [d₀]; ring)
  have hd₁_7 : IsAnalyticBigO1 (fun ε ↦ d₁ ε - 8 * H.β₂ * κ * ε ^ 6) 7 :=
    (((((pow_bigO1 4).mul hrb₁_3).const_mul (8 * κ)).add
      ((hb₀_exp.mul (pow_bigO1 2)).const_mul (8 * H.β₂))).add
      (((hb₀_exp.mul hrb₁_3).mono (by decide : 7 ≤ 5 + 3)).const_mul 8)).congr
      (.of_forall fun ε ↦ by simp only [d₁, b₁]; ring)
  have hd₂_2 : IsAnalyticBigO1 (fun ε ↦ d₂ ε - (-T₁ H ^ 2)) 2 :=
    (((((hb₁_2.mul hb₁_2).mono (by decide : 2 ≤ 2 + 2)).const_mul 4).add
      (((hb₀_4.mul_analyticAt hrb₂a).mono (by decide : 2 ≤ 4)).const_mul 8)).add
      ((ht₁_exp.const_mul (-2 * T₁ H)).sub
        ((ht₁_exp.mul ht₁_exp).mono (by decide : 2 ≤ 2 + 2)))).congr
      (.of_forall fun ε ↦ by simp only [d₂]; ring)
  refine ⟨d₀, d₁, d₂, qD₃, analyticAt_const.mul (hb₀a.pow 2), (analyticAt_const.mul hb₀a).mul hb₁a,
    ((analyticAt_const.mul (hb₁a.pow 2)).add ((analyticAt_const.mul hb₀a).mul hrb₂a)).sub
      (ht₁a.pow 2), hqD₃a, .of_forall fun _ ↦ rfl, hd₀_9, hd₁_7, hd₂_2, ?_⟩
  filter_upwards [hfTeq, hRbeq,
    continuous_snd.continuousAt.tendsto.eventually (eventually_traceT_mu0Fun H)] with p eT eb hT0
  have ht0_p : t₀ p.2 = 0 := by rw [ht₀_eq]; simpa [fT] using hT0
  have hrb0_p : b₀ p.2 = κ * p.2 ^ 4 + rb₀ p.2 := by
    have := hrb₀_eq p.2; simp only [Rb, add_zero, mul_zero, zero_mul] at this
    simp only [b₀]; linarith
  have hbeta_p : H.β (mu0Fun H p.2 + p.1, p.2) =
      b₀ p.2 + b₁ p.2 * p.1 + rb₂ p.2 * p.1 ^ 2 + qb₃ p * p.1 ^ 3 := by
    have := eb; simp only [Rb] at this; rw [hrb0_p]; simp only [b₁]; linarith
  have htr_p : traceT H (mu0Fun H p.2 + p.1) p.2 =
      t₁ p.2 * p.1 + t₂ p.2 * p.1 ^ 2 + qT₃ p * p.1 ^ 3 := by
    have := eT; simp only [fT] at this; rwa [ht0_p, zero_add] at this
  rw [discrD_def, hbeta_p, htr_p]; simp only [d₀, d₁, d₂, qD₃]; ring

private lemma muWedge_Vee_eq_near_zero (H : InstabilityAssumptionH) :
    ∀ᶠ ε in 𝓝 0, muWedge H ε = min (muPlusFun H ε) (muMinusFun H ε) ∧
      muVee H ε = max (muPlusFun H ε) (muMinusFun H ε) := by
  obtain ⟨δ₀, hδ₀, ε₁, hε₁, _, hbd, _, hmono⟩ := instability_box_exists H
  obtain ⟨δc, hδc, εc, hεc, _, hcrit⟩ := instability_criterion H
  obtain ⟨εa, hεa, halt⟩ := maxalternative H
  set δ := min δ₀ δc; have hδ : 0 < δ := lt_min hδ₀ hδc
  have hnear {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = H.muStar) :
      ∀ᶠ ε in 𝓝 (0 : ℝ), |g ε - H.muStar| < δ := by
    filter_upwards [((by simpa [hg0] using hg.continuousAt.tendsto :
      Tendsto g (𝓝 0) (𝓝 H.muStar))).eventually (Metric.ball_mem_nhds H.muStar hδ)] with ε hε
    simpa [Real.dist_eq] using hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min (lt_min hε₁ hεc) hεa),
    hnear (analyticAt_mu0Fun H) (mu0Fun_zero H),
    hnear (analyticAt_muPlusFun H) (muPlusFun_zero H),
    hnear (analyticAt_muMinusFun H) (muMinusFun_zero H)] with ε hball h0_bd hp_bd hm_bd
  have hε : |ε| < min (min ε₁ εc) εa := by simpa [Metric.mem_ball, dist_zero_right] using hball
  have hε1 : |ε| < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεc' : |ε| < εc := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεa' : |ε| < εa := hε.trans_le (min_le_right _ _)
  set m₁ := min (muPlusFun H ε) (muMinusFun H ε)
  set m₂ := max (muPlusFun H ε) (muMinusFun H ε)
  have hm₁_bd : |m₁ - H.muStar| < δ := by
    rcases min_choice (muPlusFun H ε) (muMinusFun H ε) with h | h <;> simp only [m₁, h] <;>
      assumption
  have hm₂_bd : |m₂ - H.muStar| < δ := by
    rcases max_choice (muPlusFun H ε) (muMinusFun H ε) with h | h <;> simp only [m₂, h] <;>
      assumption
  have hiff : ∀ μ, |μ - H.muStar| < δ →
      (muWedge H ε < μ ∧ μ < muVee H ε ↔ m₁ < μ ∧ μ < m₂) := fun μ hμ ↦ by
    have hc := (hcrit μ ε (hμ.trans_le (min_le_right _ _)) hεc').1
    have hm := hmono μ ε (hμ.trans_le (min_le_left _ _)) hε1
    rw [← hc, discrD_eq_neg_dPlus_mul_dMinus, neg_pos, mul_neg_iff, hm.1, hm.2.1, hm.2.2.1,
      hm.2.2.2]
    rcases le_total (muPlusFun H ε) (muMinusFun H ε) with hle | hle
    · simp only [m₁, m₂, min_eq_left hle, max_eq_right hle]
      exact ⟨fun h ↦ h.elim id fun ⟨a, b⟩ ↦ by linarith, Or.inl⟩
    · simp only [m₁, m₂, min_eq_right hle, max_eq_left hle]
      exact ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ by linarith) fun ⟨a, b⟩ ↦ ⟨b, a⟩,
        fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩⟩
  have ⟨w_le_0, v_ge_0⟩ := (halt ε hεa').2.2.2.1
  have hm_ord : m₁ ≤ mu0Fun H ε ∧ mu0Fun H ε ≤ m₂ := by
    rcases lt_trichotomy (H.β (mu0Fun H ε, ε)) 0 with h | h | h
    · have ⟨a, b⟩ := (halt ε hεa').2.1 h
      exact ⟨(min_le_right _ _).trans a.le, b.le.trans (le_max_left _ _)⟩
    · have ⟨a, b⟩ := (halt ε hεa').2.2.1 h
      simp [m₁, m₂, ← a, ← b]
    · have ⟨a, b⟩ := (halt ε hεa').1 h
      exact ⟨(min_le_left _ _).trans a.le, b.le.trans (le_max_right _ _)⟩
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · by_contra! hlt
    let μ := (m₁ + muWedge H ε) / 2
    have hμ_bd : |μ - H.muStar| < δ := abs_lt.2 ⟨by dsimp only [μ]; linarith [(abs_lt.1 hm₁_bd).1],
      by dsimp only [μ]; linarith [(abs_lt.1 hm₂_bd).2, w_le_0, hm_ord.2]⟩
    have := (hiff μ hμ_bd).2 ⟨by dsimp only [μ]; linarith,
      by dsimp only [μ]; linarith [w_le_0, hm_ord.2]⟩
    dsimp only [μ] at this; linarith
  · by_contra! hlt
    let μ := (max (H.muStar - δ) (muWedge H ε) + m₁) / 2
    have hmax : max (H.muStar - δ) (muWedge H ε) < m₁ :=
      max_lt (by linarith [(abs_lt.1 hm₁_bd).1]) hlt
    have hμ_bd : |μ - H.muStar| < δ := abs_lt.2 ⟨by
      dsimp only [μ]; linarith [le_max_left (H.muStar - δ) (muWedge H ε)],
      by dsimp only [μ]; linarith [(abs_lt.1 hm₁_bd).2]⟩
    have := (hiff μ hμ_bd).1 ⟨by
      dsimp only [μ]; linarith [le_max_right (H.muStar - δ) (muWedge H ε)],
      by dsimp only [μ]; linarith [hm_ord.1, v_ge_0]⟩
    dsimp only [μ] at this; linarith
  · by_contra! hlt
    let μ := (m₂ + min (H.muStar + δ) (muVee H ε)) / 2
    have hmin : m₂ < min (H.muStar + δ) (muVee H ε) :=
      lt_min (by linarith [(abs_lt.1 hm₂_bd).2]) hlt
    have hμ_bd : |μ - H.muStar| < δ := abs_lt.2 ⟨by dsimp only [μ]; linarith [(abs_lt.1 hm₂_bd).1],
      by dsimp only [μ]; linarith [min_le_left (H.muStar + δ) (muVee H ε)]⟩
    have := (hiff μ hμ_bd).1 ⟨by dsimp only [μ]; linarith [w_le_0, hm_ord.2],
      by dsimp only [μ]; linarith [min_le_right (H.muStar + δ) (muVee H ε)]⟩
    dsimp only [μ] at this; linarith
  · by_contra! hlt
    let μ := (muVee H ε + m₂) / 2
    have hμ_bd : |μ - H.muStar| < δ := abs_lt.2 ⟨by
      dsimp only [μ]; linarith [(abs_lt.1 hm₁_bd).1, hm_ord.1, v_ge_0],
      by dsimp only [μ]; linarith [(abs_lt.1 hm₂_bd).2]⟩
    have := (hiff μ hμ_bd).2 ⟨by dsimp only [μ]; linarith [hm_ord.1, v_ge_0],
      by dsimp only [μ]; linarith⟩
    dsimp only [μ] at this; linarith

/-- Near `ε = 0`, `nuWedge H ε = muWedge H ε - mu0Fun H ε` and
`nuVee H ε = muVee H ε - mu0Fun H ε`. -/
theorem nuWedge_eq_sub (H : InstabilityAssumptionH) :
    ∀ᶠ ε in 𝓝 0, nuWedge H ε = muWedge H ε - mu0Fun H ε ∧
      nuVee H ε = muVee H ε - mu0Fun H ε := by
  filter_upwards [muWedge_Vee_eq_near_zero H] with ε ⟨hw, hv⟩
  rw [hw, hv]; rcases le_total (muPlusFun H ε) (muMinusFun H ε) with h | h
  · simp [nuWedge_def, nuVee_def, nuPlusFun_def, nuMinusFun_def, min_eq_left h, max_eq_right h,
      min_eq_left (sub_le_sub_right h _), max_eq_right (sub_le_sub_right h _)]
  · simp [nuWedge_def, nuVee_def, nuPlusFun_def, nuMinusFun_def, min_eq_right h, max_eq_left h,
      min_eq_right (sub_le_sub_right h _), max_eq_left (sub_le_sub_right h _)]

/-- For any `δ > 0`, both endpoints `nuWedge H ε` and `nuVee H ε` stay within `δ` of `0` near
`ε = 0`. -/
theorem eventually_abs_nuWedge_nuVee_lt (H : InstabilityAssumptionH) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ ε in 𝓝 (0 : ℝ), |nuWedge H ε| < δ ∧ |nuVee H ε| < δ := by
  have hcP : ContinuousAt (fun ε ↦ muPlusFun H ε - mu0Fun H ε) 0 :=
    (analyticAt_muPlusFun H).continuousAt.sub (analyticAt_mu0Fun H).continuousAt
  have hcM : ContinuousAt (fun ε ↦ muMinusFun H ε - mu0Fun H ε) 0 :=
    (analyticAt_muMinusFun H).continuousAt.sub (analyticAt_mu0Fun H).continuousAt
  filter_upwards [((by simpa [muPlusFun_zero H, mu0Fun_zero H] using hcP.tendsto :
      Tendsto (fun ε ↦ muPlusFun H ε - mu0Fun H ε) (𝓝 0) (𝓝 0)).eventually
        (Metric.ball_mem_nhds (0 : ℝ) hδ)),
    ((by simpa [muMinusFun_zero H, mu0Fun_zero H] using hcM.tendsto :
      Tendsto (fun ε ↦ muMinusFun H ε - mu0Fun H ε) (𝓝 0) (𝓝 0)).eventually
        (Metric.ball_mem_nhds (0 : ℝ) hδ))] with ε hp hm
  have hp' : |muPlusFun H ε - mu0Fun H ε| < δ := by simpa [Real.dist_eq] using hp
  have hm' : |muMinusFun H ε - mu0Fun H ε| < δ := by simpa [Real.dist_eq] using hm
  refine ⟨?_, ?_⟩
  · simp only [nuWedge_def, nuPlusFun_def, nuMinusFun_def]
    rcases min_choice (muPlusFun H ε - mu0Fun H ε) (muMinusFun H ε - mu0Fun H ε) with h | h <;>
      rw [h] <;> assumption
  · simp only [nuVee_def, nuPlusFun_def, nuMinusFun_def]
    rcases max_choice (muPlusFun H ε - mu0Fun H ε) (muMinusFun H ε - mu0Fun H ε) with h | h <;>
      rw [h] <;> assumption

/-- Endpoint expansions for `μ_±(ε) - μ₀(ε)` when `β₁ = 0` (`\label{expnuends}`). -/
theorem expnuends_sub (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0) :
    IsAnalyticBigO1 (fun ε ↦ (muPlusFun H ε - mu0Fun H ε) -
        (-(2 / T₁ H) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4)) 5 ∧
      IsAnalyticBigO1 (fun ε ↦ (muMinusFun H ε - mu0Fun H ε) -
        ((2 / T₁ H) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4)) 5 := by
  let κ : ℝ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  let νP : ℝ → ℝ := fun ε ↦ muPlusFun H ε - mu0Fun H ε
  let νM : ℝ → ℝ := fun ε ↦ muMinusFun H ε - mu0Fun H ε
  have hνP3 : IsAnalyticBigO1 νP 3 :=
    ((muPlusFun_exp H).sub (mu0Fun_exp H)).congr (.of_forall fun ε ↦ by simp [νP, hβ₁])
  have hνM3 : IsAnalyticBigO1 νM 3 :=
    ((muMinusFun_exp H).sub (mu0Fun_exp H)).congr (.of_forall fun ε ↦ by simp [νM, hβ₁])
  have step_end (c : ℝ) (νf : ℝ → ℝ) (hν3 : IsAnalyticBigO1 νf 3)
      (heq : ∀ᶠ ε in 𝓝 0, traceT H (mu0Fun H ε + νf ε) ε + c * H.β (mu0Fun H ε + νf ε, ε) = 0) :
      IsAnalyticBigO1 (fun ε ↦ νf ε - (-(c / T₁ H) * κ * ε ^ 4)) 5 := by
    have hid := (pow_bigO1 1).congr (.of_forall fun ε ↦ pow_one ε)
    have hT := (traceT_nu_exp H).comp_pair (m := 5) (by decide) le_rfl hν3 hid (by decide)
    have hb := (beta_nu_exp H hβ₁).comp_pair (m := 5) (by decide) le_rfl hν3 hid (by decide)
    have hb_lin := ((hν3.mul (pow_bigO1 2)).const_mul (c * H.β₂)).mono (by decide : 5 ≤ 3 + 2)
    have hsum : IsAnalyticBigO1 (fun ε ↦ T₁ H * νf ε + c * κ * ε ^ 4) 5 :=
      ((hT.add (hb.const_mul c)).add hb_lin).neg.congr <| by
        filter_upwards [heq] with ε hε; simp only [κ] at *; linarith
    have hne : T₁ H ≠ 0 := (T₁_pos H).ne'
    exact (hsum.const_mul (T₁ H)⁻¹).congr (.of_forall fun ε ↦ by field_simp [hne]; ring)
  refine ⟨step_end 2 νP hνP3 ?_, (step_end (-2) νM hνM3 ?_).congr (.of_forall fun ε ↦ by ring)⟩
  · filter_upwards [eventually_dPlus_muPlusFun H] with ε hε
    simpa [dPlus_def, νP, add_sub_cancel] using hε
  · filter_upwards [eventually_dMinus_muMinusFun H] with ε hε
    simpa [dMinus_def, νM, add_sub_cancel, sub_eq_add_neg, neg_mul] using hε

/-- Eigenvalue dichotomy in the first degenerate case
(`\label{degenerateisola}`, `\label{eigs}`). -/
theorem degenerate_eigenvalues (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) :
    ∃ δ₀ > 0, ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ →
      (ε ≠ 0 → nuWedge H ε < 0 ∧ 0 < nuVee H ε) ∧
      (|nuWedge H ε| < δ₀ ∧ |nuVee H ε| < δ₀) ∧
      (∀ ν, nuWedge H ε < ν ∧ ν < nuVee H ε →
        0 < discrD H (mu0Fun H ε + ν) ε ∧
        0 < (eigPlus H (mu0Fun H ε + ν) ε).re ∧
        (eigMinus H (mu0Fun H ε + ν) ε).re < 0 ∧
        eigPlus H (mu0Fun H ε + ν) ε =
          (Complex.I / 2) * (sumS H (mu0Fun H ε + ν) ε : ℂ) +
            (1 / 2) * (Real.sqrt (discrD H (mu0Fun H ε + ν) ε) : ℂ) ∧
        eigMinus H (mu0Fun H ε + ν) ε =
          (Complex.I / 2) * (sumS H (mu0Fun H ε + ν) ε : ℂ) -
            (1 / 2) * (Real.sqrt (discrD H (mu0Fun H ε + ν) ε) : ℂ)) ∧
      (∀ ν, |ν| < δ₀ → (ν ≤ nuWedge H ε ∨ nuVee H ε ≤ ν) →
        discrD H (mu0Fun H ε + ν) ε ≤ 0 ∧
        (eigPlus H (mu0Fun H ε + ν) ε).re = 0 ∧
        (eigMinus H (mu0Fun H ε + ν) ε).re = 0 ∧
        eigPlus H (mu0Fun H ε + ν) ε =
          (Complex.I / 2) * (sumS H (mu0Fun H ε + ν) ε : ℂ) +
            (Complex.I / 2) * (Real.sqrt |discrD H (mu0Fun H ε + ν) ε| : ℂ) ∧
        eigMinus H (mu0Fun H ε + ν) ε =
          (Complex.I / 2) * (sumS H (mu0Fun H ε + ν) ε : ℂ) -
            (Complex.I / 2) * (Real.sqrt |discrD H (mu0Fun H ε + ν) ε| : ℂ)) := by
  obtain ⟨δ_box, hδ_box, ε_box, hε_box, _, hcrit⟩ := instability_criterion H
  obtain ⟨ε_alt, hε_alt, halt⟩ := maxalternative H
  set δ₀ : ℝ := δ_box / 2; have hδ₀ : 0 < δ₀ := half_pos hδ_box
  let κ : ℝ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  have hβ_exp : IsAnalyticBigO1 (fun ε ↦ H.β (mu0Fun H ε, ε) - κ * ε ^ 4) 5 := by
    simpa [κ, hβ₁] using beta_mu0_expansion H
  rcases (IsAnalyticBigO1_def _ _).1 hβ_exp with ⟨_, Cβ, hCβ, hβ_bd⟩
  have hβ_ne : ∀ᶠ ε : ℝ in 𝓝 0, ε ≠ 0 → H.β (mu0Fun H ε, ε) ≠ 0 := by
    filter_upwards [hβ_bd, Metric.ball_mem_nhds (0 : ℝ) (div_pos (abs_pos.2 hκ)
      (mul_pos two_pos hCβ))] with ε hbd hball hne
    rw [Real.norm_eq_abs] at hbd
    have h1 : Cβ * |ε| < |κ| / 2 := (lt_div_iff₀' hCβ).1 <| by
      rw [show |κ| / 2 / Cβ = |κ| / (2 * Cβ) by ring]
      simpa [Metric.mem_ball, dist_zero_right] using hball
    have hrem : |H.β (mu0Fun H ε, ε) - κ * ε ^ 4| < |κ * ε ^ 4| := calc
      |H.β (mu0Fun H ε, ε) - κ * ε ^ 4| ≤ (Cβ * |ε|) * |ε| ^ 4 := by linarith [hbd]
      _ < (|κ| / 2) * |ε| ^ 4 := mul_lt_mul_of_pos_right h1 (pow_pos (abs_pos.2 hne) 4)
      _ < |κ| * |ε| ^ 4 :=
        mul_lt_mul_of_pos_right (half_lt_self (abs_pos.2 hκ)) (pow_pos (abs_pos.2 hne) 4)
      _ = |κ * ε ^ 4| := by rw [abs_mul, abs_pow]
    intro h0; rw [h0, zero_sub, abs_neg] at hrem; exact lt_irrefl _ hrem
  have hc0 : ∀ᶠ ε in 𝓝 (0 : ℝ), |mu0Fun H ε - H.muStar| < δ₀ := by
    have hc : ContinuousAt (fun ε ↦ mu0Fun H ε - H.muStar) 0 :=
      (analyticAt_mu0Fun H).continuousAt.sub continuousAt_const
    filter_upwards [(by simpa [mu0Fun_zero H] using hc.tendsto :
      Tendsto (fun ε ↦ mu0Fun H ε - H.muStar) (𝓝 0) (𝓝 0)).eventually
      (Metric.ball_mem_nhds (0 : ℝ) hδ₀)] with ε hε; simpa [Real.dist_eq] using hε
  obtain ⟨ε_nb, hε_nb, hnb⟩ := Metric.eventually_nhds_iff_ball.1 <|
    (nuWedge_eq_sub H).and (hβ_ne.and (hc0.and (eventually_abs_nuWedge_nuVee_lt H hδ₀)))
  refine ⟨δ₀, hδ₀, min (min ε_box ε_alt) ε_nb, lt_min (lt_min hε_box hε_alt) hε_nb, fun ε hε ↦ ?_⟩
  have hε_b : |ε| < ε_box := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_a : |ε| < ε_alt := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_n : |ε| < ε_nb := hε.trans_le (min_le_right _ _)
  obtain ⟨⟨hw_eq, hv_eq⟩, hβ_nz, h0_bd, hw_bd, hv_bd⟩ :=
    hnb ε (by simpa [Metric.mem_ball, dist_zero_right] using hε_n)
  have hbox_ν {ν : ℝ} (hν : |ν| < δ₀) : |mu0Fun H ε + ν - H.muStar| < δ_box := by
    have := abs_add_le (mu0Fun H ε - H.muStar) ν
    rw [show mu0Fun H ε - H.muStar + ν = mu0Fun H ε + ν - H.muStar by ring] at this
    linarith [show δ₀ + δ₀ = δ_box by simp [δ₀]]
  refine ⟨fun hne ↦ ?_, ⟨hw_bd, hv_bd⟩, fun ν ⟨hlo, hhi⟩ ↦ ?_, fun ν hν hout ↦ ?_⟩
  · have ⟨hm1, hm2⟩ := (halt ε hε_a).2.2.2.2.2 (hβ_nz hne)
    rw [hw_eq, hv_eq]; exact ⟨by linarith, by linarith⟩
  · have hν_bd : |ν| < δ₀ := abs_lt.2 ⟨by linarith [(abs_lt.1 hw_bd).1],
      by linarith [(abs_lt.1 hv_bd).2]⟩
    have hc := hcrit (mu0Fun H ε + ν) ε (hbox_ν hν_bd) hε_b
    have hD : 0 < discrD H (mu0Fun H ε + ν) ε :=
      hc.1.2 ⟨by linarith [hw_eq], by linarith [hv_eq]⟩
    have hsqrt : 0 < Real.sqrt (discrD H (mu0Fun H ε + ν) ε) / 2 := half_pos (Real.sqrt_pos.2 hD)
    refine ⟨hD, ?_, ?_, ?_, ?_⟩
    · rw [eigPlus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD.le hn)]; simpa using hsqrt
    · rw [eigMinus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD.le hn)]
      simpa [neg_div] using neg_lt_zero.2 hsqrt
    · rw [eigPlus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD.le hn)]; push_cast; ring
    · rw [eigMinus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD.le hn)]; push_cast; ring
  · have hc := hcrit (mu0Fun H ε + ν) ε (hbox_ν hν) hε_b
    have hmu_out : mu0Fun H ε + ν ≤ muWedge H ε ∨ muVee H ε ≤ mu0Fun H ε + ν :=
      hout.elim (fun h ↦ Or.inl (by linarith [hw_eq])) (fun h ↦ Or.inr (by linarith [hv_eq]))
    have hnD : discrD H (mu0Fun H ε + ν) ε ≤ 0 := not_lt.1 fun hD ↦ by
      have ⟨a, b⟩ := hc.1.1 hD; rcases hmu_out with h | h <;> linarith
    have ⟨hreP, hreM⟩ := hc.2.2.2 hmu_out
    refine ⟨hnD, hreP, hreM, ?_, ?_⟩
    · by_cases hD0 : 0 ≤ discrD H (mu0Fun H ε + ν) ε
      · rw [eigPlus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD0 hn), le_antisymm hnD hD0]
        simp; ring
      · rw [eigPlus_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hD0),
          abs_of_neg (lt_of_not_ge hD0)]; push_cast; ring
    · by_cases hD0 : 0 ≤ discrD H (mu0Fun H ε + ν) ε
      · rw [eigMinus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD0 hn), le_antisymm hnD hD0]
        simp; ring
      · rw [eigMinus_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hD0),
          abs_of_neg (lt_of_not_ge hD0)]; push_cast; ring

/-- Analyticity of the discriminant `D(μ, ε)` at `(μ_*, 0)`. -/
theorem analyticAt_discrD (H : InstabilityAssumptionH) :
    AnalyticAt ℝ (fun p : ℝ × ℝ ↦ discrD H p.1 p.2) (H.muStar, 0) :=
  ((analyticAt_const.mul (H.analytic_β.pow 2)).sub ((analyticAt_traceT H).pow 2)).congr
    (.of_forall fun p ↦ (discrD_def H p.1 p.2).symm)

/-- Shifted discriminant `(ν, ε) ↦ D(μ₀(ε) + ν, ε)` around `μ₀(ε)`. -/
def shiftedDiscr (H : InstabilityAssumptionH) (p : ℝ × ℝ) : ℝ :=
  discrD H (mu0Fun H p.2 + p.1) p.2

theorem shiftedDiscr_def (H : InstabilityAssumptionH) (p : ℝ × ℝ) :
    shiftedDiscr H p = discrD H (mu0Fun H p.2 + p.1) p.2 := by rfl

/-- First `ν`-partial derivative `(∂_ν D)(μ₀(ε) + ν, ε)` of `shiftedDiscr`. -/
def shiftedDiscr1 (H : InstabilityAssumptionH) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (shiftedDiscr H) p (1, 0)

theorem shiftedDiscr1_def (H : InstabilityAssumptionH) (p : ℝ × ℝ) :
    shiftedDiscr1 H p = fderiv ℝ (shiftedDiscr H) p (1, 0) := by rfl

/-- Second `ν`-partial derivative `(∂_ν² D)(μ₀(ε) + ν, ε)` of `shiftedDiscr`. -/
def shiftedDiscr2 (H : InstabilityAssumptionH) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ (shiftedDiscr1 H) p (1, 0)

theorem shiftedDiscr2_def (H : InstabilityAssumptionH) (p : ℝ × ℝ) :
    shiftedDiscr2 H p = fderiv ℝ (shiftedDiscr1 H) p (1, 0) := by rfl

/-- Real-analyticity of `shiftedDiscr` at `(0, 0)`. -/
theorem analyticAt_shiftedDiscr (H : InstabilityAssumptionH) :
    AnalyticAt ℝ (shiftedDiscr H) 0 :=
  (analyticAt_discrD H).comp_of_eq (x := (0 : ℝ × ℝ))
    ((((analyticAt_mu0Fun H).comp_of_eq analyticAt_snd rfl).add analyticAt_fst).prod analyticAt_snd)
    (Prod.ext (by simp [mu0Fun_zero H]) rfl)

/-- Real-analyticity of `shiftedDiscr1` at `(0, 0)`. -/
theorem analyticAt_shiftedDiscr1 (H : InstabilityAssumptionH) :
    AnalyticAt ℝ (shiftedDiscr1 H) 0 :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp
    (analyticAt_shiftedDiscr H).fderiv

/-- Real-analyticity of `shiftedDiscr2` at `(0, 0)`. -/
theorem analyticAt_shiftedDiscr2 (H : InstabilityAssumptionH) :
    AnalyticAt ℝ (shiftedDiscr2 H) 0 :=
  ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp
    (analyticAt_shiftedDiscr1 H).fderiv

/-- Zero-order and second-order jet values of `shiftedDiscr` at `(0, 0)`. -/
theorem shiftedDiscr_jet_zero (H : InstabilityAssumptionH) :
    shiftedDiscr1 H 0 = 0 ∧ deriv (fun ν ↦ shiftedDiscr1 H (ν, 0)) 0 = -2 * T₁ H ^ 2 ∧
      shiftedDiscr2 H 0 = -2 * T₁ H ^ 2 := by
  let t0 : ℝ → ℝ := fun ν ↦ traceT H (H.muStar + ν) 0
  have ht0a : AnalyticAt ℝ t0 0 := (analyticAt_traceT H).comp_of_eq
    ((analyticAt_const.add analyticAt_id).prod analyticAt_const) (Prod.ext (by simp) rfl)
  have ht0_0 : t0 0 = 0 := by simp [t0, traceT_muStar_zero H]
  have ht0_der : deriv t0 0 = T₁ H := by
    simpa [t0, add_comm H.muStar, deriv_traceT_fst_muStar H] using
      deriv_comp_add_const (fun μ ↦ traceT H μ 0) H.muStar 0
  have heq0 : (fun ν ↦ shiftedDiscr H (ν, 0)) =ᶠ[𝓝 0] fun ν ↦ -(t0 ν ^ 2) := by
    have hc : ContinuousAt (fun ν : ℝ ↦ H.muStar + ν) 0 := continuousAt_const.add continuousAt_id
    filter_upwards [(by simpa using hc.tendsto :
      Tendsto (fun ν ↦ H.muStar + ν) (𝓝 0) (𝓝 H.muStar)).eventually
      (eventually_beta_snd_zero H)] with ν hβ0
    simp [shiftedDiscr_def, mu0Fun_zero H, discrD_def, hβ0, t0]
  have h1_eq : (fun ν ↦ shiftedDiscr1 H (ν, 0)) =ᶠ[𝓝 0] fun ν ↦ -2 * t0 ν * deriv t0 ν := by
    have ht_zero : Tendsto (fun ν : ℝ ↦ (ν, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto
    filter_upwards [ht_zero.eventually (analyticAt_shiftedDiscr H).eventually_analyticAt,
      heq0.eventually_nhds, ht0a.eventually_analyticAt] with ν hfa hfeq htν
    rw [shiftedDiscr1_def, ← (hasDerivAt_fst_of_analyticAt hfa).deriv,
      Filter.EventuallyEq.deriv_eq hfeq, (htν.differentiableAt.hasDerivAt.fun_pow 2).fun_neg.deriv]
    simp only [Nat.cast_ofNat]; ring
  have h1_0 : shiftedDiscr1 H (0, 0) = 0 := by simpa [ht0_0] using h1_eq.self_of_nhds
  have hder2 : deriv (fun ν ↦ shiftedDiscr1 H (ν, 0)) 0 = -2 * T₁ H ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq h1_eq, ((ht0a.differentiableAt.hasDerivAt.const_mul
      (-2)).fun_mul ht0a.deriv.differentiableAt.hasDerivAt).deriv, ht0_0, ht0_der]; ring
  exact ⟨h1_0, hder2, (hasDerivAt_fst_of_analyticAt (analyticAt_shiftedDiscr1 H)).deriv.symm.trans
    hder2⟩

/-- Analytic curve `ν_{\mathrm{Re}}(ε)` solving `(∂_μ D)(μ₀(ε) + ν, ε) = 0` near `0`
(`\label{numax}`). -/
def nuReFun (H : InstabilityAssumptionH) : ℝ → ℝ :=
  Classical.choose <| AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
    (f := fun p : ℝ × ℝ ↦ shiftedDiscr1 H (p.2, p.1)) (u := (0, 0))
    ((analyticAt_shiftedDiscr1 H).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl)
    (shiftedDiscr_jet_zero H).1
    (by simpa [(shiftedDiscr_jet_zero H).2.1] using
      mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) (pow_ne_zero 2 (T₁_pos H).ne'))

/-- Implicit-function specification for `nuReFun`. -/
theorem nuReFun_spec (H : InstabilityAssumptionH) :
    AnalyticAt ℝ (nuReFun H) 0 ∧ nuReFun H 0 = 0 ∧
      ∀ᶠ ε in 𝓝 0, shiftedDiscr1 H (nuReFun H ε, ε) = 0 :=
  let h := Classical.choose_spec <| AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
    (f := fun p : ℝ × ℝ ↦ shiftedDiscr1 H (p.2, p.1)) (u := (0, 0))
    ((analyticAt_shiftedDiscr1 H).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl)
    (shiftedDiscr_jet_zero H).1
    (by simpa [(shiftedDiscr_jet_zero H).2.1] using
      mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) (pow_ne_zero 2 (T₁_pos H).ne'))
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Real-analyticity of `ν_{\mathrm{Re}}(ε)` at `ε = 0`. -/
theorem analyticAt_nuReFun (H : InstabilityAssumptionH) : AnalyticAt ℝ (nuReFun H) 0 :=
  (nuReFun_spec H).1

/-- Base-point value `ν_{\mathrm{Re}}(0) = 0`. -/
theorem nuReFun_zero (H : InstabilityAssumptionH) : nuReFun H 0 = 0 :=
  (nuReFun_spec H).2.1

/-- Near `ε = 0`, `ν_{\mathrm{Re}}(ε)` is a critical point of `μ ↦ D(μ, ε)` at `μ₀(ε) + ν`. -/
theorem eventually_deriv_discrD_nuReFun (H : InstabilityAssumptionH) :
    ∀ᶠ ε in 𝓝 0, deriv (fun μ ↦ discrD H μ ε) (mu0Fun H ε + nuReFun H ε) = 0 := by
  have ht : Tendsto (fun ε : ℝ ↦ (nuReFun H ε, ε)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [nuReFun_zero H] using
      ((analyticAt_nuReFun H).continuousAt.prodMk continuous_id.continuousAt).tendsto
  filter_upwards [(nuReFun_spec H).2.2,
    ht.eventually (analyticAt_shiftedDiscr H).eventually_analyticAt] with ε h0 hana
  have hsh : deriv (fun x ↦ shiftedDiscr H (x, ε)) (nuReFun H ε) =
      deriv (fun μ ↦ discrD H μ ε) (mu0Fun H ε + nuReFun H ε) := by
    simpa [shiftedDiscr_def, add_comm (mu0Fun H ε)] using
      deriv_comp_add_const (fun μ ↦ discrD H μ ε) (mu0Fun H ε) (nuReFun H ε)
  rw [← hsh, (hasDerivAt_fst_of_analyticAt hana).deriv, ← shiftedDiscr1_def, h0]

/-- Sixth-order Taylor expansion of `ν_{\mathrm{Re}}(ε)` (`\label{numax}`). -/
theorem nuReFun_exp (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0) :
    IsAnalyticBigO1 (fun ε ↦ nuReFun H ε -
        4 * (H.β₂ / T₁ H ^ 2) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 6) 7 := by
  obtain ⟨d₀, d₁, d₂, qD₃, _, _, _, hqD₃a, _, _, hd₁_7, hd₂_2, hDeq⟩ :=
    discrD_hadamard_three H hβ₁
  let qD₃' : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ qD₃ p (1, 0)
  have hqD₃'a : AnalyticAt ℝ qD₃' 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp hqD₃a.fderiv
  let Qder : ℝ × ℝ → ℝ := fun p ↦ 3 * qD₃ p + qD₃' p * p.1
  have hQdera : AnalyticAt ℝ Qder 0 :=
    (analyticAt_const.mul hqD₃a).add (hqD₃'a.mul analyticAt_fst)
  have hder_eq : ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      shiftedDiscr1 H p = d₁ p.2 + 2 * d₂ p.2 * p.1 + Qder p * p.1 ^ 2 := by
    filter_upwards [(analyticAt_shiftedDiscr H).eventually_analyticAt, hDeq.eventually_nhds,
      hqD₃a.eventually_analyticAt] with p hfa hfeq hqa
    have hp0 := ((hasDerivAt_const p.1 (d₀ p.2)).fun_add
      ((hasDerivAt_id p.1).const_mul (d₁ p.2))).fun_add
      (((hasDerivAt_id p.1).fun_pow 2).const_mul (d₂ p.2))
    have hsum := (hp0.fun_add ((hasDerivAt_fst_of_analyticAt hqa).fun_mul
      ((hasDerivAt_id p.1).fun_pow 3))).deriv
    have hfeq1 : (fun x ↦ shiftedDiscr H (x, p.2)) =ᶠ[𝓝 p.1]
        fun x ↦ (d₀ p.2 + d₁ p.2 * x + d₂ p.2 * x ^ 2) + qD₃ (x, p.2) * x ^ 3 := by
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually hfeq] with x hx
      simpa [shiftedDiscr_def, add_assoc] using hx
    simp only [id_eq] at hsum
    rw [shiftedDiscr1_def, ← (hasDerivAt_fst_of_analyticAt hfa).deriv,
      Filter.EventuallyEq.deriv_eq hfeq1, hsum]
    simp only [Qder, qD₃', Nat.cast_ofNat]; ring
  let νr : ℝ → ℝ := nuReFun H
  have hνra : AnalyticAt ℝ νr 0 := analyticAt_nuReFun H
  have hνr0 : νr 0 = 0 := nuReFun_zero H
  have ht : Tendsto (fun ε : ℝ ↦ (νr ε, ε)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [hνr0] using (hνra.continuousAt.prodMk continuous_id.continuousAt).tendsto
  have hQa_comp : AnalyticAt ℝ (fun ε ↦ Qder (νr ε, ε)) 0 :=
    hQdera.comp_of_eq (hνra.prod analyticAt_id) (Prod.ext hνr0 rfl)
  have hd₁_6 : IsAnalyticBigO1 d₁ 6 := ((hd₁_7.mono (by decide)).add
    ((pow_bigO1 6).const_mul (8 * H.β₂ * (H.β₃ - H.β₂ * (T₂ H / T₁ H))))).congr
    (.of_forall fun ε ↦ by ring)
  have hrel : ∀ᶠ ε in 𝓝 0, 2 * T₁ H ^ 2 * νr ε =
      d₁ ε + 2 * (d₂ ε - (-T₁ H ^ 2)) * νr ε + Qder (νr ε, ε) * νr ε ^ 2 := by
    filter_upwards [(nuReFun_spec H).2.2, ht.eventually hder_eq] with ε h0 heq
    have heq' : shiftedDiscr1 H (νr ε, ε) = d₁ ε + 2 * d₂ ε * νr ε + Qder (νr ε, ε) * νr ε ^ 2 :=
      heq
    linarith
  have hne2T : 2 * T₁ H ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 (T₁_pos H).ne')
  have step (k : ℕ) (hk : IsAnalyticBigO1 νr k) :
      IsAnalyticBigO1 νr (min 6 (min (2 + k) (k + k))) := by
    have h1 := hd₁_6.mono (min_le_left 6 (min (2 + k) (k + k)))
    have h2 := ((hd₂_2.mul hk).const_mul 2).mono
      ((min_le_right 6 _).trans (min_le_left (2 + k) (k + k)))
    have h3 := ((hk.mul hk).analyticAt_mul hQa_comp).mono
      ((min_le_right 6 _).trans (min_le_right (2 + k) (k + k)))
    exact (((h1.add h2).add h3).const_mul (2 * T₁ H ^ 2)⁻¹).congr <| by
      filter_upwards [hrel] with ε hε
      rw [show d₁ ε + 2 * ((d₂ ε - -T₁ H ^ 2) * νr ε) + Qder (νr ε, ε) * (νr ε * νr ε) =
          2 * T₁ H ^ 2 * νr ε by linear_combination -hε,
        ← mul_assoc, inv_mul_cancel₀ hne2T, one_mul]
  have hν6 : IsAnalyticBigO1 νr 6 := step 4 (step 2 (step 1 (by
    simpa [Finset.sum_range_one, hνr0] using IsAnalyticBigO1.of_analyticAt_sub_sum hνra 1)))
  have hmain : IsAnalyticBigO1
      (fun ε ↦ 2 * T₁ H ^ 2 * νr ε - 8 * H.β₂ * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 6) 7 :=
    ((hd₁_7.add (((hd₂_2.mul hν6).const_mul 2).mono (by decide : 7 ≤ 2 + 6))).add
      (((hν6.mul hν6).analyticAt_mul hQa_comp).mono (by decide : 7 ≤ 6 + 6))).congr <| by
      filter_upwards [hrel] with ε hε; linear_combination -hε
  refine (hmain.const_mul (2 * T₁ H ^ 2)⁻¹).congr (.of_forall fun ε ↦ ?_)
  dsimp only [νr]; have hT1 := (T₁_pos H).ne'; field_simp [hT1]; ring

/-- Uniform concavity box for `ν ↦ shiftedDiscr H (ν, ε)` near `(0, 0)`. -/
theorem concavity_box_shiftedDiscr (H : InstabilityAssumptionH) :
    ∃ δ_c > 0, ∃ ε_c > 0, ∀ ε, |ε| < ε_c →
      AnalyticOnNhd ℝ (fun x ↦ shiftedDiscr H (x, ε)) (Ioo (-δ_c) δ_c) ∧
      (∀ ν, |ν| < δ_c →
        HasDerivAt (fun x ↦ shiftedDiscr H (x, ε)) (shiftedDiscr1 H (ν, ε)) ν ∧
        HasDerivAt (fun x ↦ shiftedDiscr1 H (x, ε)) (shiftedDiscr2 H (ν, ε)) ν ∧
        shiftedDiscr2 H (ν, ε) ≤ -T₁ H ^ 2) ∧
      StrictAntiOn (fun x ↦ shiftedDiscr1 H (x, ε)) (Ioo (-δ_c) δ_c) := by
  have h20 : shiftedDiscr2 H 0 < -T₁ H ^ 2 := by
    rw [(shiftedDiscr_jet_zero H).2.2]; linarith [sq_pos_of_pos (T₁_pos H)]
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 <|
    (analyticAt_shiftedDiscr H).eventually_analyticAt.and
      ((analyticAt_shiftedDiscr1 H).eventually_analyticAt.and
        ((analyticAt_shiftedDiscr2 H).continuousAt.eventually (Iio_mem_nhds h20)))
  refine ⟨ρ, hρ, ρ, hρ, fun ε hε ↦ ?_⟩
  have hpt : ∀ ν, |ν| < ρ → (ν, ε) ∈ Metric.ball (0 : ℝ × ℝ) ρ := fun ν hν ↦ by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (by simpa [Real.dist_eq] using hν) (by simpa [Real.dist_eq] using hε)
  have hana : AnalyticOnNhd ℝ (fun x ↦ shiftedDiscr H (x, ε)) (Ioo (-ρ) ρ) := fun ν hν ↦
    (hball (ν, ε) (hpt ν (abs_lt.2 hν))).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hder : ∀ ν, |ν| < ρ →
      HasDerivAt (fun x ↦ shiftedDiscr H (x, ε)) (shiftedDiscr1 H (ν, ε)) ν ∧
      HasDerivAt (fun x ↦ shiftedDiscr1 H (x, ε)) (shiftedDiscr2 H (ν, ε)) ν ∧
      shiftedDiscr2 H (ν, ε) ≤ -T₁ H ^ 2 := fun ν hν ↦
    let hb := hball (ν, ε) (hpt ν hν)
    ⟨hasDerivAt_fst_of_analyticAt hb.1, hasDerivAt_fst_of_analyticAt hb.2.1, (mem_Iio.1 hb.2.2).le⟩
  refine ⟨hana, hder, strictAntiOn_of_deriv_neg (convex_Ioo (-ρ) ρ)
    (fun ν hν ↦ (hder ν (abs_lt.2 hν)).2.1.continuousAt.continuousWithinAt) fun ν hν ↦ ?_⟩
  rw [interior_Ioo] at hν; rw [(hder ν (abs_lt.2 hν)).2.1.deriv]
  linarith [(hder ν (abs_lt.2 hν)).2.2, sq_pos_of_pos (T₁_pos H)]

/-- Maximum real part of the unstable eigenvalues in the first degenerate case
(`\label{degenerateexpnuRe}`). -/
theorem degenerate_max_re (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) :
    ∃ r_re : ℝ → ℝ, IsAnalyticBigO1 r_re 1 ∧
      ∀ᶠ ε in 𝓝 0, ε ≠ 0 →
        nuReFun H ε ∈ Set.Ioo (nuWedge H ε) (nuVee H ε) ∧
        (eigPlus H (mu0Fun H ε + nuReFun H ε) ε).re =
          |H.β₃ - H.β₂ * (T₂ H / T₁ H)| * ε ^ 4 * (1 + r_re ε) ∧
        (∀ ν ∈ Set.Icc (nuWedge H ε) (nuVee H ε),
          |(eigPlus H (mu0Fun H ε + ν) ε).re| ≤
            (eigPlus H (mu0Fun H ε + nuReFun H ε) ε).re) ∧
        sSup ((fun ν ↦ (eigPlus H (mu0Fun H ε + ν) ε).re) ''
            Set.Icc (nuWedge H ε) (nuVee H ε)) =
          |H.β₃ - H.β₂ * (T₂ H / T₁ H)| * ε ^ 4 * (1 + r_re ε) := by
  let κ : ℝ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  obtain ⟨d₀, d₁, d₂, qD₃, _, _, hd₂a, hqD₃a, _, hd₀_9, hd₁_7, _, hDeq⟩ :=
    discrD_hadamard_three H hβ₁
  let νr : ℝ → ℝ := nuReFun H
  have hνra : AnalyticAt ℝ νr 0 := analyticAt_nuReFun H
  have hνr0 : νr 0 = 0 := nuReFun_zero H
  have hνr6 : IsAnalyticBigO1 νr 6 :=
    (((nuReFun_exp H hβ₁).mono (by decide)).add
      ((pow_bigO1 6).const_mul (4 * (H.β₂ / T₁ H ^ 2) * κ))).congr (.of_forall fun ε ↦ by ring)
  have hd₁_6 : IsAnalyticBigO1 d₁ 6 := ((hd₁_7.mono (by decide)).add
    ((pow_bigO1 6).const_mul (8 * H.β₂ * κ))).congr (.of_forall fun ε ↦ by ring)
  have hD_at_νr : IsAnalyticBigO1 (fun ε ↦ shiftedDiscr H (νr ε, ε) - 4 * κ ^ 2 * ε ^ 8) 9 := by
    have h1 := (hd₁_6.mul hνr6).mono (by decide : 9 ≤ 6 + 6)
    have h2 := ((hνr6.mul hνr6).analyticAt_mul hd₂a).mono (by decide : 9 ≤ 6 + 6)
    have hqa_c : AnalyticAt ℝ (fun ε ↦ qD₃ (νr ε, ε)) 0 :=
      hqD₃a.comp_of_eq (hνra.prod analyticAt_id) (Prod.ext hνr0 rfl)
    have h3 := ((hνr6.mul (hνr6.mul hνr6)).analyticAt_mul hqa_c).mono
      (by decide : 9 ≤ 6 + (6 + 6))
    have ht : Tendsto (fun ε : ℝ ↦ (νr ε, ε)) (𝓝 0) (𝓝 (0, 0)) := by
      simpa [hνr0] using (hνra.continuousAt.prodMk continuous_id.continuousAt).tendsto
    refine (((hd₀_9.add h1).add h2).add h3).congr ?_
    filter_upwards [ht.eventually hDeq] with ε hε
    have hε' : discrD H (mu0Fun H ε + νr ε) ε =
        d₀ ε + d₁ ε * νr ε + d₂ ε * νr ε ^ 2 + qD₃ (νr ε, ε) * νr ε ^ 3 := hε
    change (d₀ ε - 4 * κ ^ 2 * ε ^ 8) + d₁ ε * νr ε + d₂ ε * (νr ε * νr ε) +
        qD₃ (νr ε, ε) * (νr ε * (νr ε * νr ε)) =
      discrD H (mu0Fun H ε + νr ε) ε - 4 * κ ^ 2 * ε ^ 8
    rw [hε']; ring
  obtain ⟨gD, hgDa, hgDeq⟩ := isAnalyticBigO1_iff_exists_pow_mul.1 hD_at_νr
  let rDmax : ℝ → ℝ := fun ε ↦ (4 * κ ^ 2)⁻¹ * (ε * gD ε)
  have hrDmax1 : IsAnalyticBigO1 rDmax 1 :=
    ((IsAnalyticBigO1.of_pow_mul 1 hgDa).const_mul (4 * κ ^ 2)⁻¹).congr
      (.of_forall fun ε ↦ by simp [rDmax, pow_one])
  have hrDmax0 : rDmax 0 = 0 := hrDmax1.eq_zero_of_pos (by decide)
  let r_re : ℝ → ℝ := fun ε ↦ Real.sqrt (1 + rDmax ε) - 1
  have hr_re_a : AnalyticAt ℝ r_re 0 :=
    ((analyticAt_sqrt_of_pos (by simp [hrDmax0])).comp_of_eq
      (analyticAt_const.add hrDmax1.analyticAt) rfl).sub analyticAt_const
  have hr_re1 : IsAnalyticBigO1 r_re 1 := by
    simpa [Finset.sum_range_one, r_re, hrDmax0] using
      IsAnalyticBigO1.of_analyticAt_sub_sum hr_re_a 1
  obtain ⟨δ_e, hδ_e, ε_e, hε_e, heig⟩ := degenerate_eigenvalues H hβ₁ hκ
  obtain ⟨δ_c, hδ_c, ε_c, hε_c, hconc⟩ := concavity_box_shiftedDiscr H
  have h_ends := expnuends_sub H hβ₁
  rcases (IsAnalyticBigO1_def _ _).1 h_ends.1 with ⟨_, Cp, _, hbd_p⟩
  rcases (IsAnalyticBigO1_def _ _).1 h_ends.2 with ⟨_, Cm, _, hbd_m⟩
  rcases (IsAnalyticBigO1_def _ _).1 hνr6 with ⟨_, Cr, _, hbd_r⟩
  set c_end : ℝ := |κ| / T₁ H
  have hc_end : 0 < c_end := div_pos (abs_pos.2 hκ) (T₁_pos H)
  have hhalf : 0 < c_end / 2 := half_pos hc_end
  have hsmall_ε : ∀ᶠ ε : ℝ in 𝓝 0,
      Cp * |ε| ≤ c_end / 2 ∧ Cm * |ε| ≤ c_end / 2 ∧ Cr * ε ^ 2 ≤ c_end / 2 := by
    filter_upwards [(continuousAt_const.mul continuous_abs.continuousAt).eventually
        (Iio_mem_nhds (show Cp * |(0 : ℝ)| < c_end / 2 by simp [hhalf])),
      (continuousAt_const.mul continuous_abs.continuousAt).eventually
        (Iio_mem_nhds (show Cm * |(0 : ℝ)| < c_end / 2 by simp [hhalf])),
      (continuousAt_const.mul (continuous_id.pow 2).continuousAt).eventually
        (Iio_mem_nhds (show Cr * (0 : ℝ) ^ 2 < c_end / 2 by simp [hhalf]))] with ε h1 h2 h3
    exact ⟨(mem_Iio.1 h1).le, (mem_Iio.1 h2).le, (mem_Iio.1 h3).le⟩
  have h1pos : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < 1 + rDmax ε :=
    (analyticAt_const.add hrDmax1.analyticAt).continuousAt.eventually
      (Ioi_mem_nhds (by simp [hrDmax0]))
  refine ⟨r_re, hr_re1, ?_⟩
  filter_upwards [hgDeq, h1pos, hbd_p, hbd_m, hbd_r, hsmall_ε,
    eventually_abs_nuWedge_nuVee_lt H (lt_min hδ_e hδ_c), (nuReFun_spec H).2.2,
    Metric.ball_mem_nhds (0 : ℝ) (lt_min hε_e hε_c)] with ε hDeq_ε h1p hbp hbm hbr hsm hwc
    hder0 hball hne
  have hε_lt_e : |ε| < ε_e := (by simpa [Metric.mem_ball, dist_zero_right] using hball :
    |ε| < min ε_e ε_c).trans_le (min_le_left _ _)
  have hε_lt_c : |ε| < ε_c := (by simpa [Metric.mem_ball, dist_zero_right] using hball :
    |ε| < min ε_e ε_c).trans_le (min_le_right _ _)
  rw [Real.norm_eq_abs] at hbp hbm hbr
  have hε4_pos : 0 < ε ^ 4 := by positivity
  have habs4 : |ε| ^ 4 = ε ^ 4 := by rw [← abs_pow]; exact abs_of_pos hε4_pos
  have habs6 : |ε| ^ 6 = ε ^ 2 * ε ^ 4 := by
    rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, habs4, sq_abs]
  have hνr_in : νr ε ∈ Set.Ioo (nuWedge H ε) (nuVee H ε) := by
    set E : ℝ := c_end * ε ^ 4
    have hE : 0 < E := mul_pos hc_end hε4_pos
    have hνr_le : |νr ε| ≤ E / 2 := calc
      |νr ε| ≤ (Cr * ε ^ 2) * ε ^ 4 := by rw [mul_assoc, ← habs6]; linarith [hbr]
      _ ≤ (c_end / 2) * ε ^ 4 := mul_le_mul_of_nonneg_right hsm.2.2 hε4_pos.le
      _ = E / 2 := by simp only [E]; ring
    have habs5_p : Cp * |ε| ^ 5 ≤ E / 2 := calc
      Cp * |ε| ^ 5 = (Cp * |ε|) * ε ^ 4 := by rw [← habs4]; ring
      _ ≤ E / 2 := by simp only [E]; linarith [mul_le_mul_of_nonneg_right hsm.1 hε4_pos.le]
    have habs5_m : Cm * |ε| ^ 5 ≤ E / 2 := calc
      Cm * |ε| ^ 5 = (Cm * |ε|) * ε ^ 4 := by rw [← habs4]; ring
      _ ≤ E / 2 := by simp only [E]; linarith [mul_le_mul_of_nonneg_right hsm.2.1 hε4_pos.le]
    obtain ⟨hr1, hr2⟩ := abs_le.1 hνr_le
    rcases lt_or_gt_of_ne hκ with hκ_neg | hκ_pos
    · have hc_val : c_end = -κ / T₁ H := by simp only [c_end]; rw [abs_of_neg hκ_neg]
      have hp_val : -(2 / T₁ H) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4 = 2 * E := by
        simp only [E, hc_val, κ]; ring
      have hm_val : (2 / T₁ H) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4 = -(2 * E) := by
        simp only [E, hc_val, κ]; ring
      have hp_lo : E ≤ muPlusFun H ε - mu0Fun H ε := by
        have h1 := (abs_le.1 (hbp.trans habs5_p)).1; rw [hp_val] at h1; linarith
      have hm_hi : muMinusFun H ε - mu0Fun H ε ≤ -E := by
        have h2 := (abs_le.1 (hbm.trans habs5_m)).2; rw [hm_val] at h2; linarith
      simp only [mem_Ioo, nuWedge_def, nuVee_def, nuPlusFun_def, nuMinusFun_def]
      have hmin := (min_le_right (muPlusFun H ε - mu0Fun H ε)
        (muMinusFun H ε - mu0Fun H ε)).trans hm_hi
      have hmax := hp_lo.trans (le_max_left (muPlusFun H ε - mu0Fun H ε)
        (muMinusFun H ε - mu0Fun H ε))
      exact ⟨by linarith, by linarith⟩
    · have hc_val : c_end = κ / T₁ H := by simp only [c_end]; rw [abs_of_pos hκ_pos]
      have hp_val : -(2 / T₁ H) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4 = -(2 * E) := by
        simp only [E, hc_val, κ]; ring
      have hm_val : (2 / T₁ H) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4 = 2 * E := by
        simp only [E, hc_val, κ]; ring
      have hp_hi : muPlusFun H ε - mu0Fun H ε ≤ -E := by
        have h2 := (abs_le.1 (hbp.trans habs5_p)).2; rw [hp_val] at h2; linarith
      have hm_lo : E ≤ muMinusFun H ε - mu0Fun H ε := by
        have h1 := (abs_le.1 (hbm.trans habs5_m)).1; rw [hm_val] at h1; linarith
      simp only [mem_Ioo, nuWedge_def, nuVee_def, nuPlusFun_def, nuMinusFun_def]
      have hmin := (min_le_left (muPlusFun H ε - mu0Fun H ε)
        (muMinusFun H ε - mu0Fun H ε)).trans hp_hi
      have hmax := hm_lo.trans (le_max_right (muPlusFun H ε - mu0Fun H ε)
        (muMinusFun H ε - mu0Fun H ε))
      exact ⟨by linarith, by linarith⟩
  have hD_val : shiftedDiscr H (νr ε, ε) = 4 * κ ^ 2 * ε ^ 8 * (1 + rDmax ε) := by
    have h4ne : 4 * κ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hκ)
    have hmul : 4 * κ ^ 2 * ε ^ 8 * (1 + rDmax ε) =
        4 * κ ^ 2 * ε ^ 8 + (4 * κ ^ 2 * (4 * κ ^ 2)⁻¹) * (ε ^ 8 * (ε * gD ε)) := by
      simp only [rDmax]; ring
    rw [hmul, mul_inv_cancel₀ h4ne, one_mul]; linear_combination hDeq_ε
  have hD_pos : 0 < discrD H (mu0Fun H ε + νr ε) ε :=
    (heig ε hε_lt_e).2.2.1 (νr ε) hνr_in |>.1
  have hre_val : (eigPlus H (mu0Fun H ε + νr ε) ε).re = |κ| * ε ^ 4 * (1 + r_re ε) := by
    rw [eigPlus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD_pos.le hn)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, Complex.ofReal_im, mul_zero, add_zero]
    change Real.sqrt (shiftedDiscr H (νr ε, ε)) / 2 = _
    have hsq : (2 * |κ| * ε ^ 4) ^ 2 = 4 * κ ^ 2 * ε ^ 8 := by rw [mul_pow, mul_pow, sq_abs]; ring
    rw [hD_val, ← hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    simp only [r_re]; ring
  have hmax_le : ∀ ν ∈ Set.Icc (nuWedge H ε) (nuVee H ε),
      |(eigPlus H (mu0Fun H ε + ν) ε).re| ≤ (eigPlus H (mu0Fun H ε + νr ε) ε).re := by
    intro ν hν
    have hν_abs_e : |ν| < δ_e := abs_lt.2 ⟨by
      linarith [(abs_lt.1 (hwc.1.trans_le (min_le_left _ _))).1, hν.1], by
      linarith [(abs_lt.1 (hwc.2.trans_le (min_le_left _ _))).2, hν.2]⟩
    have hν_Ioo_c : ν ∈ Ioo (-δ_c) δ_c := ⟨by
      linarith [(abs_lt.1 (hwc.1.trans_le (min_le_right _ _))).1, hν.1], by
      linarith [(abs_lt.1 (hwc.2.trans_le (min_le_right _ _))).2, hν.2]⟩
    have hνr_Ioo_c : νr ε ∈ Ioo (-δ_c) δ_c := ⟨by
      linarith [(abs_lt.1 (hwc.1.trans_le (min_le_right _ _))).1, hνr_in.1], by
      linarith [(abs_lt.1 (hwc.2.trans_le (min_le_right _ _))).2, hνr_in.2]⟩
    have hD_le : shiftedDiscr H (ν, ε) ≤ shiftedDiscr H (νr ε, ε) := by
      rcases lt_trichotomy ν (νr ε) with hlt | rfl | hgt
      · refine (strictMonoOn_of_deriv_pos (f := fun x ↦ shiftedDiscr H (x, ε))
          (convex_Icc ν (νr ε)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
          (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).le
        · exact ((hconc ε hε_lt_c).2.1 x (abs_lt.2 ⟨by linarith [hν_Ioo_c.1, hx.1],
            by linarith [hνr_Ioo_c.2, hx.2]⟩)).1.continuousAt.continuousWithinAt
        · rw [interior_Icc] at hx
          have hx_c : x ∈ Ioo (-δ_c) δ_c := ⟨by linarith [hν_Ioo_c.1, hx.1],
            by linarith [hνr_Ioo_c.2, hx.2]⟩
          rw [((hconc ε hε_lt_c).2.1 x (abs_lt.2 hx_c)).1.deriv]
          have := (hconc ε hε_lt_c).2.2 hx_c hνr_Ioo_c hx.2; dsimp only at this; rwa [hder0] at this
      · exact le_rfl
      · refine (strictAntiOn_of_deriv_neg (f := fun x ↦ shiftedDiscr H (x, ε))
          (convex_Icc (νr ε) ν) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
          (left_mem_Icc.2 hgt.le) (right_mem_Icc.2 hgt.le) hgt).le
        · exact ((hconc ε hε_lt_c).2.1 x (abs_lt.2 ⟨by linarith [hνr_Ioo_c.1, hx.1],
            by linarith [hν_Ioo_c.2, hx.2]⟩)).1.continuousAt.continuousWithinAt
        · rw [interior_Icc] at hx
          have hx_c : x ∈ Ioo (-δ_c) δ_c := ⟨by linarith [hνr_Ioo_c.1, hx.1],
            by linarith [hν_Ioo_c.2, hx.2]⟩
          rw [((hconc ε hε_lt_c).2.1 x (abs_lt.2 hx_c)).1.deriv]
          have := (hconc ε hε_lt_c).2.2 hνr_Ioo_c hx_c hx.1; dsimp only at this; rwa [hder0] at this
    by_cases h_end : ν = nuWedge H ε ∨ ν = nuVee H ε
    · rw [((heig ε hε_lt_e).2.2.2 ν hν_abs_e
        (h_end.elim (fun h ↦ Or.inl h.le) (fun h ↦ Or.inr h.ge))).2.1, abs_zero]
      exact ((heig ε hε_lt_e).2.2.1 (νr ε) hνr_in).2.1.le
    · push Not at h_end
      have hDν_pos := ((heig ε hε_lt_e).2.2.1 ν
        ⟨lt_of_le_of_ne hν.1 h_end.1.symm, lt_of_le_of_ne hν.2 h_end.2⟩).1
      have hre_ν : (eigPlus H (mu0Fun H ε + ν) ε).re = Real.sqrt (shiftedDiscr H (ν, ε)) / 2 := by
        rw [eigPlus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hDν_pos.le hn)]
        simp [shiftedDiscr_def]
      have hre_νr :
          (eigPlus H (mu0Fun H ε + νr ε) ε).re = Real.sqrt (shiftedDiscr H (νr ε, ε)) / 2 := by
        rw [eigPlus_def, ite_eq_left_iff.mpr (fun hn ↦ absurd hD_pos.le hn)]
        simp [shiftedDiscr_def]
      rw [hre_ν, hre_νr, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hD_le) (by norm_num)
  refine ⟨hνr_in, hre_val, hmax_le, ?_⟩
  rw [← hre_val]
  refine IsGreatest.csSup_eq ⟨⟨νr ε, Ioo_subset_Icc_self hνr_in, rfl⟩, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩; exact (le_abs_self _).trans (hmax_le ν hν)

end Papers.arxiv_2401_14689

end

