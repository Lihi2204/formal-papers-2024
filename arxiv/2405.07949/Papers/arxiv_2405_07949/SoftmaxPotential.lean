module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Softmax Potential, Claims 1 & 2, and Scaled-Instance Bound (Section 3)

This module formalizes the softmax potential `ψ(x) = (1 / a) ln ∑_i exp (a x_i)`, its gradient
`v = ∇ ψ(x)`, Claims 1 and 2 (`main.tex:293-333`), the random-order prefix-adapted inner-product
bound (`main.tex:341-346`), and the scaled-instance first-half makespan analysis
(`main.tex:337-356`) of `arXiv:2405.07949`.

## Main definitions

* `Papers.arxiv_2405_07949.softmaxPotential`, `softmaxGrad`: the softmax potential and its
  coordinate gradient (`main.tex:283, 291`).
* `Papers.arxiv_2405_07949.aParam`: parameter `a(m) = (ln ln m) / 6` for `m ≥ 3` (`main.tex:350`).
* `Papers.arxiv_2405_07949.singleLoad`: single-machine coordinate load vector.
* `Papers.arxiv_2405_07949.scaledLoadSeq`, `scaledStepMachine`, `scaledStepVec`: execution of the
  greedy softmax algorithm on scaled instances.

## Main results

* `Papers.arxiv_2405_07949.softmaxGrad_l1_norm` and `softmaxGrad_add_le`: Claim 1
  (`claim:deri-change`, `main.tex:293-296`).
* `Papers.arxiv_2405_07949.inner_softmaxGrad_greedy_le`: Claim 2 (`main.tex:319-333`).
* `Papers.arxiv_2405_07949.sum_perm_adapted_inner_le`: random-order prefix-adapted inner-product
  expectation inequality (`main.tex:341-343`).
* `Papers.arxiv_2405_07949.scaled_first_half_expected_makespan_le`: expected first-half makespan
  bound on scaled instances (`main.tex:344-355`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2405_07949

/-! ### Softmax potential and gradient -/

section Softmax

variable {M : Type*} [Fintype M]

/-- The softmax potential `ψ(x) = (1 / a) ln ∑_{i ∈ M} exp (a x_i)` (`main.tex:283`). -/
noncomputable def softmaxPotential (a : ℝ) (x : M → ℝ) : ℝ :=
  (1 / a) * Real.log (∑ i : M, Real.exp (a * x i))

/-- The gradient `(∇ ψ(x))_i = exp (a x_i) / ∑_{j ∈ M} exp (a x_j)` (`main.tex:291`). -/
noncomputable def softmaxGrad (a : ℝ) (x : M → ℝ) (i : M) : ℝ :=
  Real.exp (a * x i) / ∑ j : M, Real.exp (a * x j)

/-- Sum of exponentials is strictly positive on a nonempty finite machine set. -/
private theorem sum_exp_pos [Nonempty M] (a : ℝ) (x : M → ℝ) :
    0 < ∑ i : M, Real.exp (a * x i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Directional derivative of `softmaxPotential` equals the inner product with `softmaxGrad`
(`main.tex:291`). -/
theorem hasDerivAt_softmaxPotential [Nonempty M] {a : ℝ} (ha : a ≠ 0) (x w : M → ℝ) :
    HasDerivAt (fun t : ℝ => softmaxPotential a (fun i => x i + t * w i))
      (∑ i : M, softmaxGrad a x i * w i) 0 := by
  have hsum_pos : ∑ i : M, Real.exp (a * x i) ≠ 0 := (sum_exp_pos a x).ne'
  have hterm : ∀ i : M, HasDerivAt (fun t : ℝ => Real.exp (a * (x i + t * w i)))
      (Real.exp (a * x i) * (a * w i)) 0 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => x i + t * w i) (w i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (x i)
    have hlin : HasDerivAt (fun t : ℝ => a * (x i + t * w i)) (a * w i) 0 := h1.const_mul a
    simpa [mul_zero, add_zero] using hlin.exp
  have hsum : HasDerivAt (fun t : ℝ => ∑ i : M, Real.exp (a * (x i + t * w i)))
      (∑ i : M, Real.exp (a * x i) * (a * w i)) 0 :=
    HasDerivAt.fun_sum fun i _ => hterm i
  have hlog : HasDerivAt (fun t : ℝ => Real.log (∑ i : M, Real.exp (a * (x i + t * w i))))
      ((∑ i : M, Real.exp (a * x i) * (a * w i)) / ∑ i : M, Real.exp (a * x i)) 0 := by
    simpa [mul_zero, add_zero] using hsum.log (by simpa [mul_zero, add_zero] using hsum_pos)
  have hscaled := hlog.const_mul (1 / a)
  have hval : (1 / a) * ((∑ i : M, Real.exp (a * x i) * (a * w i)) /
      ∑ i : M, Real.exp (a * x i)) = ∑ i : M, softmaxGrad a x i * w i := by
    have hfactor : ∑ i : M, Real.exp (a * x i) * (a * w i) =
        a * ∑ i : M, Real.exp (a * x i) * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [softmaxGrad, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hfactor]
    field_simp [ha, hsum_pos]
  exact hval ▸ hscaled

/-- At the zero load vector, `ψ(0) = ln m / a` (`main.tex:308`). -/
theorem softmaxPotential_zero (a : ℝ) :
    softmaxPotential a (0 : M → ℝ) = Real.log (Fintype.card M) / a := by
  simp only [softmaxPotential, Pi.zero_apply, mul_zero, Real.exp_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, one_div_mul_eq_div]

/-- Every coordinate of `x` is bounded above by `ψ(x)` (`main.tex:308`). -/
theorem coord_le_softmaxPotential {a : ℝ} (ha : 0 < a) (x : M → ℝ) (i : M) :
    x i ≤ softmaxPotential a x := by
  have hle : Real.exp (a * x i) ≤ ∑ j : M, Real.exp (a * x j) :=
    Finset.single_le_sum (f := fun j => Real.exp (a * x j))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
  have hlog : a * x i ≤ Real.log (∑ j : M, Real.exp (a * x j)) := by
    have := Real.log_le_log (Real.exp_pos (a * x i)) hle
    simpa [Real.log_exp] using this
  unfold softmaxPotential
  rw [one_div_mul_eq_div, le_div_iff₀ ha, mul_comm]
  exact hlog

/-- Every coordinate of `softmaxGrad` is strictly positive. -/
theorem softmaxGrad_pos [Nonempty M] (a : ℝ) (x : M → ℝ) (i : M) :
    0 < softmaxGrad a x i :=
  div_pos (Real.exp_pos _) (sum_exp_pos a x)

/-- Every coordinate of `softmaxGrad` is nonnegative. -/
theorem softmaxGrad_nonneg [Nonempty M] (a : ℝ) (x : M → ℝ) (i : M) :
    0 ≤ softmaxGrad a x i :=
  (softmaxGrad_pos a x i).le

/-- The coordinates of `softmaxGrad` sum to `1`. -/
theorem sum_softmaxGrad [Nonempty M] (a : ℝ) (x : M → ℝ) :
    ∑ i : M, softmaxGrad a x i = 1 := by
  unfold softmaxGrad
  rw [← Finset.sum_div, div_self (sum_exp_pos a x).ne']

/-- **Claim 1, Part 1** (`claim:deri-change`, `main.tex:293-296`): `‖v^t‖₁ = 1`. -/
theorem softmaxGrad_l1_norm [Nonempty M] (a : ℝ) (x : M → ℝ) :
    ∑ i : M, |softmaxGrad a x i| = 1 := by
  have h : ∀ i : M, |softmaxGrad a x i| = softmaxGrad a x i :=
    fun i => abs_of_nonneg (softmaxGrad_nonneg a x i)
  simp_rw [h]
  exact sum_softmaxGrad a x

/-- **Claim 1, Part 2** (`claim:deri-change`, `main.tex:293-296`):
when `0 ≤ w_i ≤ 1` for all `i`, `∇ ψ(x + w) ≤ e^a ∇ ψ(x)` coordinatewise. -/
theorem softmaxGrad_add_le [Nonempty M] {a : ℝ} (ha : 0 < a) (x w : M → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (i : M) :
    softmaxGrad a (x + w) i ≤ Real.exp a * softmaxGrad a x i := by
  unfold softmaxGrad
  have hnum : Real.exp (a * (x i + w i)) ≤ Real.exp a * Real.exp (a * x i) := by
    rw [← Real.exp_add, mul_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hw1 i])
  have hden : ∑ j : M, Real.exp (a * x j) ≤ ∑ j : M, Real.exp (a * (x j + w j)) := by
    refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
    nlinarith [hw0 j]
  have hpos := sum_exp_pos a x
  have hpos' := sum_exp_pos a (x + w)
  calc Real.exp (a * (x + w) i) / ∑ j : M, Real.exp (a * (x + w) j)
      ≤ (Real.exp a * Real.exp (a * x i)) / ∑ j : M, Real.exp (a * (x + w) j) :=
        div_le_div_of_nonneg_right hnum hpos'.le
    _ ≤ (Real.exp a * Real.exp (a * x i)) / ∑ j : M, Real.exp (a * x j) :=
        div_le_div_of_nonneg_left (by positivity) hpos hden
    _ = Real.exp a * (Real.exp (a * x i) / ∑ j : M, Real.exp (a * x j)) :=
        mul_div_assoc _ _ _

/-- Lower first-order convexity bound for `ψ`: `⟨w, ∇ ψ(x)⟩ ≤ ψ(x + w) - ψ(x)` (`main.tex:326`). -/
theorem inner_softmaxGrad_le_sub [Nonempty M] {a : ℝ} (ha : 0 < a) (x w : M → ℝ) :
    ∑ i : M, w i * softmaxGrad a x i ≤ softmaxPotential a (x + w) - softmaxPotential a x := by
  have hden_pos := sum_exp_pos a x
  have hden_pos' := sum_exp_pos a (x + w)
  have hratio : ∑ i : M, softmaxGrad a x i * Real.exp (a * w i) =
      (∑ i : M, Real.exp (a * (x + w) i)) / ∑ j : M, Real.exp (a * x j) := by
    simp only [softmaxGrad, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_add]
    congr 1
    simp [Pi.add_apply, mul_add]
  have hjensen : Real.exp (∑ i : M, softmaxGrad a x i * (a * w i)) ≤
      ∑ i : M, softmaxGrad a x i * Real.exp (a * w i) := by
    simpa [smul_eq_mul] using convexOn_exp.map_sum_le (t := Finset.univ)
      (w := softmaxGrad a x) (p := fun i => a * w i)
      (fun i _ => softmaxGrad_nonneg a x i) (sum_softmaxGrad a x) (fun _ _ => Set.mem_univ _)
  have hlog_le : ∑ i : M, softmaxGrad a x i * (a * w i) ≤
      Real.log ((∑ i : M, Real.exp (a * (x + w) i)) / ∑ j : M, Real.exp (a * x j)) := by
    have := Real.log_le_log (Real.exp_pos _) (hjensen.trans_eq hratio)
    simpa [Real.log_exp] using this
  rw [Real.log_div hden_pos'.ne' hden_pos.ne'] at hlog_le
  have hmul : a * (∑ i : M, w i * softmaxGrad a x i) ≤
      Real.log (∑ i : M, Real.exp (a * (x + w) i)) - Real.log (∑ j : M, Real.exp (a * x j)) := by
    convert hlog_le using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  unfold softmaxPotential
  rw [← mul_sub, one_div_mul_eq_div, le_div_iff₀ ha, mul_comm]
  exact hmul

/-- Upper first-order convexity bound for `ψ`: `ψ(x + w) - ψ(x) ≤ ⟨w, ∇ ψ(x + w)⟩`
(`main.tex:300, 328`). -/
theorem sub_le_inner_softmaxGrad [Nonempty M] {a : ℝ} (ha : 0 < a) (x w : M → ℝ) :
    softmaxPotential a (x + w) - softmaxPotential a x ≤
      ∑ i : M, w i * softmaxGrad a (x + w) i := by
  have h := inner_softmaxGrad_le_sub ha (x + w) (-w)
  have hcancel : (x + w) + (-w) = x := add_neg_cancel_right x w
  rw [hcancel] at h
  have hneg : ∑ i : M, (-w) i * softmaxGrad a (x + w) i =
      -(∑ i : M, w i * softmaxGrad a (x + w) i) := by
    simp [Finset.sum_neg_distrib]
  linarith

/-- `ℓ_∞`-Lipschitz bound for `ψ`: if `w i ≤ c` for all `i`, then `ψ(x + w) ≤ ψ(x) + c`. -/
theorem softmaxPotential_add_le [Nonempty M] {a : ℝ} (ha : 0 < a) (x w : M → ℝ) {c : ℝ}
    (hw : ∀ i, w i ≤ c) :
    softmaxPotential a (x + w) ≤ softmaxPotential a x + c := by
  have hsum : ∑ i : M, Real.exp (a * (x + w) i) ≤
      Real.exp (a * c) * ∑ i : M, Real.exp (a * x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by simp only [Pi.add_apply]; nlinarith [hw i])
  have hlog : Real.log (∑ i : M, Real.exp (a * (x + w) i)) ≤
      a * c + Real.log (∑ i : M, Real.exp (a * x i)) := by
    have h1 := Real.log_le_log (sum_exp_pos a (x + w)) hsum
    rw [Real.log_mul (Real.exp_pos _).ne' (sum_exp_pos a x).ne', Real.log_exp] at h1
    exact h1
  unfold softmaxPotential
  have hdiv := div_le_div_of_nonneg_right hlog ha.le
  rw [one_div_mul_eq_div, one_div_mul_eq_div]
  calc Real.log (∑ i : M, Real.exp (a * (x + w) i)) / a
      ≤ (a * c + Real.log (∑ i : M, Real.exp (a * x i))) / a := hdiv
    _ = Real.log (∑ i : M, Real.exp (a * x i)) / a + c := by field_simp [ha.ne']; ring

/-- **Claim 2** (`main.tex:319-333`): if `w` achieves potential increase at most that of `o`
and `o ∈ [0, 1]^M`, then `⟨v, w⟩ ≤ e^a ⟨v, o⟩` where `v = ∇ ψ(x)`. -/
theorem inner_softmaxGrad_greedy_le [Nonempty M] {a : ℝ} (ha : 0 < a) (x w o : M → ℝ)
    (hgreedy : softmaxPotential a (x + w) - softmaxPotential a x ≤
      softmaxPotential a (x + o) - softmaxPotential a x)
    (ho0 : ∀ i, 0 ≤ o i) (ho1 : ∀ i, o i ≤ 1) :
    ∑ i : M, softmaxGrad a x i * w i ≤ Real.exp a * ∑ i : M, softmaxGrad a x i * o i := by
  calc ∑ i : M, softmaxGrad a x i * w i
      = ∑ i : M, w i * softmaxGrad a x i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ softmaxPotential a (x + w) - softmaxPotential a x := inner_softmaxGrad_le_sub ha x w
    _ ≤ softmaxPotential a (x + o) - softmaxPotential a x := hgreedy
    _ ≤ ∑ i : M, o i * softmaxGrad a (x + o) i := sub_le_inner_softmaxGrad ha x o
    _ ≤ ∑ i : M, o i * (Real.exp a * softmaxGrad a x i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (softmaxGrad_add_le ha x o ho0 ho1 i) (ho0 i)
    _ = Real.exp a * ∑ i : M, softmaxGrad a x i * o i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring

/-- Combined one-step potential increase bound (`main.tex:300, 338`):
when `w, o ∈ [0, 1]^M` and `w` is greedy with respect to `ψ`,
`ψ(x + w) - ψ(x) ≤ e^{2a} ⟨∇ ψ(x), o⟩`. -/
theorem softmaxPotential_step_le [Nonempty M] {a : ℝ} (ha : 0 < a) (x w o : M → ℝ)
    (hgreedy : softmaxPotential a (x + w) - softmaxPotential a x ≤
      softmaxPotential a (x + o) - softmaxPotential a x)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1)
    (ho0 : ∀ i, 0 ≤ o i) (ho1 : ∀ i, o i ≤ 1) :
    softmaxPotential a (x + w) - softmaxPotential a x ≤
      Real.exp (2 * a) * ∑ i : M, softmaxGrad a x i * o i := by
  calc softmaxPotential a (x + w) - softmaxPotential a x
      ≤ ∑ i : M, w i * softmaxGrad a (x + w) i := sub_le_inner_softmaxGrad ha x w
    _ ≤ ∑ i : M, w i * (Real.exp a * softmaxGrad a x i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (softmaxGrad_add_le ha x w hw0 hw1 i) (hw0 i)
    _ = Real.exp a * ∑ i : M, softmaxGrad a x i * w i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ Real.exp a * (Real.exp a * ∑ i : M, softmaxGrad a x i * o i) :=
        mul_le_mul_of_nonneg_left
          (inner_softmaxGrad_greedy_le ha x w o hgreedy ho0 ho1) (Real.exp_pos _).le
    _ = Real.exp (2 * a) * ∑ i : M, softmaxGrad a x i * o i := by
        rw [← mul_assoc, ← Real.exp_add, two_mul]

end Softmax

/-! ### Random-order prefix-adapted expectation and harmonic half-sum -/

/-- Exact random-order prefix-adapted inner-product bound (`main.tex:341-343`):
for any nonnegative load matrix `o` whose column totals satisfy `∑_j o j i ≤ B`,
any prefix-adapted weight `ind ≥ 0`, and any prefix-adapted probability-sub-normalized
vector `v ≥ 0` with `∑_i v i ≤ 1`,
`∑_π ind(π_{<t}) ⟨v(π_{<t}), o(π t)⟩ ≤ (B / (n - t)) * ∑_π ind(π_{<t})`. -/
theorem sum_perm_adapted_inner_le {M : Type*} [Fintype M] [Nonempty M] {n : ℕ} (t : Fin n)
    (o : Fin n → M → ℝ) (ho0 : ∀ j i, 0 ≤ o j i) {B : ℝ}
    (hoB : ∀ i, ∑ j : Fin n, o j i ≤ B)
    (ind : (Fin t.1 → Fin n) → ℝ) (hind : ∀ pref, 0 ≤ ind pref)
    (v : (Fin t.1 → Fin n) → M → ℝ) (hv0 : ∀ pref i, 0 ≤ v pref i)
    (hv1 : ∀ pref, ∑ i : M, v pref i ≤ 1) :
    let prefOf : Equiv.Perm (Fin n) → (Fin t.1 → Fin n) :=
      fun π r => π ⟨r.1, Nat.lt_trans r.2 t.2⟩
    (∑ π : Equiv.Perm (Fin n), ind (prefOf π) * ∑ i : M, v (prefOf π) i * o (π t) i) ≤
      (B / (n - t.1 : ℝ)) * ∑ π : Equiv.Perm (Fin n), ind (prefOf π) := by
  intro prefOf
  have hnt_pos : (0 : ℝ) < (n - t.1 : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr t.2)
  let S : Finset (Fin n) := Finset.univ.filter (fun s : Fin n => t.1 ≤ s.1)
  have hScard : (S.card : ℝ) = (n - t.1 : ℝ) := by
    have hnat : S.card = n - t.1 := by
      have hbij : S.card = (Finset.Ico t.1 n).card := by
        refine Finset.card_bij (fun s _ => s.1) ?_ ?_ ?_
        · intro s hs
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hs).2, s.2⟩
        · intro s₁ _ s₂ _ h
          exact Fin.ext h
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          exact ⟨⟨k, hk2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    rw [hnat, Nat.cast_sub t.2.le]
  have hswap : ∀ s ∈ S,
      (∑ π : Equiv.Perm (Fin n), ind (prefOf π) * ∑ i : M, v (prefOf π) i * o (π t) i) =
      (∑ π : Equiv.Perm (Fin n), ind (prefOf π) * ∑ i : M, v (prefOf π) i * o (π s) i) := by
    intro s hs
    have hts : t.1 ≤ s.1 := (Finset.mem_filter.mp hs).2
    refine (Equiv.sum_comp (Equiv.mulRight (Equiv.swap t s)) _).symm.trans ?_
    refine Finset.sum_congr rfl fun π _ => ?_
    have hpref : prefOf (π * Equiv.swap t s) = prefOf π := by
      funext r
      have hrt : (⟨r.1, Nat.lt_trans r.2 t.2⟩ : Fin n) ≠ t := by
        intro heq
        exact absurd (congrArg Fin.val heq) (Nat.ne_of_lt r.2)
      have hrs : (⟨r.1, Nat.lt_trans r.2 t.2⟩ : Fin n) ≠ s := by
        intro heq
        have : r.1 = s.1 := congrArg Fin.val heq
        omega
      simp [prefOf, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hrt hrs]
    have hpt : (π * Equiv.swap t s) t = π s := by
      simp [Equiv.Perm.mul_apply]
    change ind (prefOf (π * Equiv.swap t s)) *
        ∑ i : M, v (prefOf (π * Equiv.swap t s)) i * o ((π * Equiv.swap t s) t) i = _
    rw [hpref, hpt]
  have hB0 : 0 ≤ B := by
    obtain ⟨i₀⟩ := ‹Nonempty M›
    exact (Finset.sum_nonneg fun j _ => ho0 j i₀).trans (hoB i₀)
  have hmul : (n - t.1 : ℝ) *
      (∑ π : Equiv.Perm (Fin n), ind (prefOf π) * ∑ i : M, v (prefOf π) i * o (π t) i) ≤
      B * ∑ π : Equiv.Perm (Fin n), ind (prefOf π) := by
    calc (n - t.1 : ℝ) *
          (∑ π : Equiv.Perm (Fin n), ind (prefOf π) * ∑ i : M, v (prefOf π) i * o (π t) i)
        = ∑ s ∈ S, ∑ π : Equiv.Perm (Fin n),
            ind (prefOf π) * ∑ i : M, v (prefOf π) i * o (π t) i := by
          rw [Finset.sum_const, nsmul_eq_mul, hScard]
      _ = ∑ s ∈ S, ∑ π : Equiv.Perm (Fin n),
            ind (prefOf π) * ∑ i : M, v (prefOf π) i * o (π s) i :=
          Finset.sum_congr rfl fun s hs => hswap s hs
      _ = ∑ π : Equiv.Perm (Fin n), ind (prefOf π) *
            ∑ i : M, v (prefOf π) i * ∑ s ∈ S, o (π s) i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
      _ ≤ ∑ π : Equiv.Perm (Fin n), ind (prefOf π) * ∑ i : M, v (prefOf π) i * B := by
          refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (hind _)
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hv0 _ i)
          calc ∑ s ∈ S, o (π s) i
              ≤ ∑ s : Fin n, o (π s) i :=
                Finset.sum_le_univ_sum_of_nonneg fun s => ho0 (π s) i
            _ = ∑ j : Fin n, o j i := Equiv.sum_comp π (fun j => o j i)
            _ ≤ B := hoB i
      _ ≤ ∑ π : Equiv.Perm (Fin n), ind (prefOf π) * B := by
          refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_ (hind _)
          rw [← Finset.sum_mul]
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (hv1 _) hB0
      _ = B * ∑ π : Equiv.Perm (Fin n), ind (prefOf π) := by
          rw [← Finset.sum_mul, mul_comm]
  rw [div_mul_eq_mul_div, le_div_iff₀' hnt_pos]
  exact hmul

/-- Harmonic sum over at most `⌈n/2⌉` steps is at most `1` (`main.tex:344-345`). -/
theorem harmonic_half_sum_le {n K : ℕ} (hK : K ≤ (n + 1) / 2) :
    ∑ t : Fin K, (1 : ℝ) / (n - t.1 : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp
  have h2K : 2 * K ≤ n + 1 := by omega
  have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  calc ∑ t : Fin K, (1 : ℝ) / (n - t.1 : ℝ)
      ≤ ∑ _t : Fin K, (1 : ℝ) / (K : ℝ) := by
        refine Finset.sum_le_sum fun t _ => ?_
        have hden : (K : ℝ) ≤ (n - t.1 : ℝ) := by
          have : K + t.1 ≤ n := by omega
          have h1 : (K : ℝ) + (t.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        exact div_le_div_of_nonneg_left zero_le_one hKposR hden
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKposR.ne']

/-! ### Helper arithmetic for `a = (ln ln m) / 6` -/

/-- Parameter `a(m) = (ln ln m) / 6` for `m ≥ 3` (`main.tex:350`) and `1` for `m < 3`. -/
noncomputable def aParam (m : ℕ) : ℝ :=
  if 3 ≤ m then Real.log (Real.log m) / 6 else 1

/-- `aParam m > 0` for all `m : ℕ`. -/
theorem aParam_pos (m : ℕ) : 0 < aParam m := by
  unfold aParam
  split_ifs with hm
  · have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have he : Real.exp 1 < (m : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) h3
    have hlog1 : 1 < Real.log (m : ℝ) := by
      have := Real.log_lt_log (Real.exp_pos 1) he
      simpa [Real.log_exp] using this
    exact div_pos (Real.log_pos hlog1) (by norm_num)
  · norm_num

/-- Key comparison (`main.tex:355`, for `m ≥ 3` where `ln ln m > 0`):
`2 (ln m)^{1/3} < 6 ln m / ln ln m`. -/
theorem two_mul_log_rpow_lt_six_div_log_log {m : ℕ} (hm : 3 ≤ m) :
    2 * (Real.log m) ^ ((1 : ℝ) / 3) < 6 * Real.log m / Real.log (Real.log m) := by
  have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have he : Real.exp 1 < (m : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) h3
  have hu : 1 < Real.log (m : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) he
    simpa [Real.log_exp] using this
  have hlog_pos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos hu
  set u := Real.log (m : ℝ)
  have hu0 : 0 < u := by linarith
  have hlog_lt : Real.log u < 3 * u ^ ((2 : ℝ) / 3) := by
    have h1 : Real.log (u ^ ((1 : ℝ) / 3)) ≤ u ^ ((1 : ℝ) / 3) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 _)
    rw [Real.log_rpow hu0] at h1
    have h13_le_23 : u ^ ((1 : ℝ) / 3) ≤ u ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hu.le (by norm_num)
    linarith
  rw [lt_div_iff₀ hlog_pos]
  calc 2 * u ^ ((1 : ℝ) / 3) * Real.log u
      < 2 * u ^ ((1 : ℝ) / 3) * (3 * u ^ ((2 : ℝ) / 3)) :=
        mul_lt_mul_of_pos_left hlog_lt (by positivity)
    _ = 6 * (u ^ ((1 : ℝ) / 3) * u ^ ((2 : ℝ) / 3)) := by ring
    _ = 6 * u := by
        rw [← Real.rpow_add hu0]
        norm_num

/-- Bound on `1 + exp (2 a) + ln m / a` for `m ≥ 3`:
`1 + exp (2 aParam m) + ln m / aParam m ≤ 12 * ln m / ln ln m`. -/
theorem potential_ratio_le {m : ℕ} (hm : 3 ≤ m) :
    1 + Real.exp (2 * aParam m) + Real.log m / aParam m ≤
      12 * Real.log m / Real.log (Real.log m) := by
  have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have he : Real.exp 1 < (m : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) h3
  have hu : 1 < Real.log (m : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 1) he
    simpa [Real.log_exp] using this
  have hlog_pos : 0 < Real.log (Real.log (m : ℝ)) := Real.log_pos hu
  have ha_eq : aParam m = Real.log (Real.log (m : ℝ)) / 6 := ite_eq_left hm
  have hexp : Real.exp (2 * aParam m) = (Real.log (m : ℝ)) ^ ((1 : ℝ) / 3) := by
    rw [ha_eq, Real.rpow_def_of_pos (by linarith)]
    congr 1
    ring
  have hdiv : Real.log (m : ℝ) / aParam m = 6 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) := by
    rw [ha_eq]
    field_simp [hlog_pos.ne']
  have h1le : (1 : ℝ) ≤ (Real.log (m : ℝ)) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow hu.le (by norm_num)
  have hcmp := two_mul_log_rpow_lt_six_div_log_log hm
  have h12 : 12 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) =
      2 * (6 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) := by ring
  rw [hexp, hdiv, h12]
  linarith

/-! ### Single-machine coordinate load vector -/

/-- The coordinate load vector placing weight `w` on machine `i` and `0` elsewhere. -/
noncomputable def singleLoad {M : Type*} (i : M) (w : ℝ) : M → ℝ :=
  fun j => let _ := Classical.decEq M; if j = i then w else 0

/-- `singleLoad i w` is nonnegative when `0 ≤ w`. -/
theorem singleLoad_nonneg {M : Type*} (i : M) {w : ℝ} (hw : 0 ≤ w) (j : M) :
    0 ≤ singleLoad i w j := by
  unfold singleLoad
  split_ifs
  · exact hw
  · exact le_rfl

/-- `singleLoad i w` is bounded above by `c` when `w ≤ c` and `0 ≤ c`. -/
theorem singleLoad_le {M : Type*} (i : M) {w c : ℝ} (hw : w ≤ c) (hc : 0 ≤ c) (j : M) :
    singleLoad i w j ≤ c := by
  unfold singleLoad
  split_ifs
  · exact hw
  · exact hc

/-- Value of `singleLoad i w` at coordinate `j`. -/
theorem singleLoad_apply {M : Type*} [DecidableEq M] (i : M) (w : ℝ) (j : M) :
    singleLoad i w j = if j = i then w else 0 := by
  unfold singleLoad
  by_cases h : j = i
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-! ### Scaled-instance softmax algorithm and Section 3 bounds (`main.tex:293-358`) -/

section ScaledSoftmax

variable {M : Type*} [Fintype M] [Nonempty M]

/-- Choose a machine `i` with `col i ≤ 1` minimizing `ψ(s + singleLoad i (col i).toReal)`,
falling back to an arbitrary machine if no machine has `col i ≤ 1`. -/
noncomputable def scaledGreedyChoice (a : ℝ) (s : M → ℝ) (col : M → ℝ≥0∞) : M :=
  let _ := Classical.decPred (fun i : M => col i ≤ 1)
  if h : (Finset.univ.filter fun i : M => col i ≤ 1).Nonempty then
    (Finset.exists_min_image (Finset.univ.filter fun i : M => col i ≤ 1)
      (fun i => softmaxPotential a (s + singleLoad i (col i).toReal)) h).choose
  else
    Classical.arbitrary M

/-- Optimality and feasibility of `scaledGreedyChoice` whenever some machine has `col m₀ ≤ 1`. -/
private theorem scaledGreedyChoice_spec (a : ℝ) (s : M → ℝ) (col : M → ℝ≥0∞)
    {m₀ : M} (hm₀ : col m₀ ≤ 1) :
    let i := scaledGreedyChoice a s col
    col i ≤ 1 ∧
      softmaxPotential a (s + singleLoad i (col i).toReal) ≤
        softmaxPotential a (s + singleLoad m₀ (col m₀).toReal) := by
  let _ := Classical.decPred (fun i : M => col i ≤ 1)
  have hne : (Finset.univ.filter fun i : M => col i ≤ 1).Nonempty :=
    ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩⟩
  have hdef : scaledGreedyChoice a s col =
      (Finset.exists_min_image (Finset.univ.filter fun i : M => col i ≤ 1)
        (fun i => softmaxPotential a (s + singleLoad i (col i).toReal)) hne).choose := by
    unfold scaledGreedyChoice
    rw [dite_eq_left hne]
  have hspec := (Finset.exists_min_image (Finset.univ.filter fun i : M => col i ≤ 1)
    (fun i => softmaxPotential a (s + singleLoad i (col i).toReal)) hne).choose_spec
  rw [hdef]
  exact ⟨(Finset.mem_filter.mp hspec.1).2,
    hspec.2 m₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₀⟩)⟩

/-- Load vector sequence `s^t` for the scaled softmax algorithm on a sequence of job columns
`cols : Fin K → M → ℝ≥0∞` (`main.tex:278`). -/
noncomputable def scaledLoadSeq (a : ℝ) {K : ℕ} (cols : Fin K → M → ℝ≥0∞) :
    (t : ℕ) → M → ℝ
  | 0 => 0
  | t + 1 =>
    if h : t < K then
      let s := scaledLoadSeq a cols t
      let i := scaledGreedyChoice a s (cols ⟨t, h⟩)
      s + singleLoad i (cols ⟨t, h⟩ i).toReal
    else
      scaledLoadSeq a cols t

/-- Step choice `i^t` at step `t : Fin K`. -/
noncomputable def scaledStepMachine (a : ℝ) {K : ℕ} (cols : Fin K → M → ℝ≥0∞) (t : Fin K) : M :=
  scaledGreedyChoice a (scaledLoadSeq a cols t.1) (cols t)

/-- Step load vector `w^t` added at step `t : Fin K` (`main.tex:278`). -/
noncomputable def scaledStepVec (a : ℝ) {K : ℕ} (cols : Fin K → M → ℝ≥0∞) (t : Fin K) : M → ℝ :=
  singleLoad (scaledStepMachine a cols t) (cols t (scaledStepMachine a cols t)).toReal

/-- Deterministic potential-telescoping bound for scaled softmax (`sec:restart`, `main.tex:338`):
if every job `t : Fin K` has a feasible reference machine `ref t` with `cols t (ref t) ≤ 1`,
then `∀ i, s^K i ≤ e^{2a} ∑_{t : Fin K} ⟨v^t, o^t⟩ + ln m / a`. -/
theorem scaled_makespan_le_sum_inner {a : ℝ} (ha : 0 < a) {K : ℕ}
    (cols : Fin K → M → ℝ≥0∞) (ref : Fin K → M) (href : ∀ t, cols t (ref t) ≤ 1) (i : M) :
    scaledLoadSeq a cols K i ≤
      Real.exp (2 * a) * ∑ t : Fin K,
        ∑ j : M, softmaxGrad a (scaledLoadSeq a cols t.1) j *
          singleLoad (ref t) (cols t (ref t)).toReal j +
      Real.log (Fintype.card M) / a := by
  have hstep : ∀ t : Fin K,
      softmaxPotential a (scaledLoadSeq a cols (t.1 + 1)) -
        softmaxPotential a (scaledLoadSeq a cols t.1) ≤
      Real.exp (2 * a) * ∑ j : M, softmaxGrad a (scaledLoadSeq a cols t.1) j *
        singleLoad (ref t) (cols t (ref t)).toReal j := by
    intro t
    obtain ⟨hchosen_le1, hmin⟩ :=
      scaledGreedyChoice_spec a (scaledLoadSeq a cols t.1) (cols t) (href t)
    have hgreedy :
        softmaxPotential a (scaledLoadSeq a cols t.1 + scaledStepVec a cols t) -
          softmaxPotential a (scaledLoadSeq a cols t.1) ≤
        softmaxPotential a
            (scaledLoadSeq a cols t.1 + singleLoad (ref t) (cols t (ref t)).toReal) -
          softmaxPotential a (scaledLoadSeq a cols t.1) :=
      sub_le_sub_right hmin _
    have hw1 : (cols t (scaledStepMachine a cols t)).toReal ≤ 1 := by
      unfold scaledStepMachine
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hchosen_le1
    have ho1 : (cols t (ref t)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (href t)
    have hnext : scaledLoadSeq a cols (t.1 + 1) =
        scaledLoadSeq a cols t.1 + scaledStepVec a cols t := by
      simp only [scaledLoadSeq, t.2, ↓reduceDIte, scaledStepVec, scaledStepMachine]
    rw [hnext]
    exact softmaxPotential_step_le ha (scaledLoadSeq a cols t.1) (scaledStepVec a cols t)
      (singleLoad (ref t) (cols t (ref t)).toReal) hgreedy
      (singleLoad_nonneg _ ENNReal.toReal_nonneg)
      (singleLoad_le _ hw1 zero_le_one)
      (singleLoad_nonneg _ ENNReal.toReal_nonneg)
      (singleLoad_le _ ho1 zero_le_one)
  have htele : softmaxPotential a (scaledLoadSeq a cols K) -
      softmaxPotential a (scaledLoadSeq a cols 0) =
      ∑ t : Fin K, (softmaxPotential a (scaledLoadSeq a cols (t.1 + 1)) -
        softmaxPotential a (scaledLoadSeq a cols t.1)) := by
    rw [Fin.sum_univ_eq_sum_range (fun t =>
      softmaxPotential a (scaledLoadSeq a cols (t + 1)) -
        softmaxPotential a (scaledLoadSeq a cols t))]
    exact (Finset.sum_range_sub (fun t => softmaxPotential a (scaledLoadSeq a cols t)) K).symm
  have hpot_le : softmaxPotential a (scaledLoadSeq a cols K) ≤
      Real.exp (2 * a) * ∑ t : Fin K,
        ∑ j : M, softmaxGrad a (scaledLoadSeq a cols t.1) j *
          singleLoad (ref t) (cols t (ref t)).toReal j +
      Real.log (Fintype.card M) / a := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hstep t
    rw [← htele, ← Finset.mul_sum] at hsum
    have h0 : softmaxPotential a (scaledLoadSeq a cols 0) = Real.log (Fintype.card M) / a := by
      simpa [scaledLoadSeq] using softmaxPotential_zero (M := M) a
    linarith
  exact (coord_le_softmaxPotential ha (scaledLoadSeq a cols K) i).trans hpot_le

/-- Expected first-half makespan bound for scaled instances (`main.tex:344-355`):
if `I` has an assignment `σ` with `I.procTime (σ j) j ≤ 1` and finite makespan, then for any
`K ≤ (n + 1) / 2`, the average over `π : Equiv.Perm (Fin n)` of `max_i s^K_i` is at most
`e^{2a} * makespan(σ) + ln m / a` (which is `≤ 2 e^{2a} * makespan(σ) + ln m / a`). -/
theorem scaled_first_half_expected_makespan_le {a : ℝ} (ha : 0 < a) {n K : ℕ}
    (hK : K ≤ (n + 1) / 2) (I : UnrelatedInstance M (Fin n)) (σ : Fin n → M)
    (hσ1 : ∀ j, I.procTime (σ j) j ≤ 1) (hfin : I.makespan σ ≠ ⊤) :
    (∑ π : Equiv.Perm (Fin n),
        Finset.univ.sup' Finset.univ_nonempty
          (scaledLoadSeq a (fun t : Fin K =>
            fun i => I.procTime i (π ⟨t.1, Nat.lt_of_lt_of_le t.2 (by omega)⟩)) K)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      Real.exp (2 * a) * (I.makespan σ).toReal + Real.log (Fintype.card M) / a := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hKn : K ≤ n := by omega
  let colsOf : Equiv.Perm (Fin n) → Fin K → M → ℝ≥0∞ :=
    fun π t i => I.procTime i (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩)
  let o : Fin n → M → ℝ := fun j => singleLoad (σ j) (I.procTime (σ j) j).toReal
  have ho0 : ∀ j i, 0 ≤ o j i := fun j => singleLoad_nonneg (σ j) ENNReal.toReal_nonneg
  have hoB : ∀ i, ∑ j : Fin n, o j i ≤ (I.makespan σ).toReal := by
    intro i
    have hsum_eq : ∑ j : Fin n, o j i = (I.load σ i).toReal := by
      rw [I.load_eq_sum σ i, ENNReal.toReal_sum (fun j _ => by
        split_ifs with h
        · exact ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ hσ1 j)
        · exact ENNReal.zero_ne_top)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [o]
      rw [singleLoad_apply]
      by_cases h : σ j = i
      · subst h; simp
      · have h' : i ≠ σ j := Ne.symm h
        simp [h, h']
    rw [hsum_eq]
    exact ENNReal.toReal_mono hfin (I.load_le_makespan σ i)
  have hpt : ∀ π : Equiv.Perm (Fin n),
      Finset.univ.sup' Finset.univ_nonempty (scaledLoadSeq a (colsOf π) K) ≤
        Real.exp (2 * a) * ∑ t : Fin K,
          ∑ j : M, softmaxGrad a (scaledLoadSeq a (colsOf π) t.1) j *
            o (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩) j +
        Real.log (Fintype.card M) / a := by
    intro π
    rw [Finset.sup'_le_iff]
    intro i _
    exact scaled_makespan_le_sum_inner ha (colsOf π)
      (fun t => σ (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩))
      (fun t => hσ1 _) i
  have hseq_pref : ∀ (t : Fin K) (π₁ π₂ : Equiv.Perm (Fin n)),
      (∀ r : Fin t.1, π₁ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_of_lt_of_le t.2 hKn)⟩ =
        π₂ ⟨r.1, Nat.lt_trans r.2 (Nat.lt_of_lt_of_le t.2 hKn)⟩) →
      scaledLoadSeq a (colsOf π₁) t.1 = scaledLoadSeq a (colsOf π₂) t.1 := by
    intro t π₁ π₂
    have haux : ∀ k (hk : k ≤ K),
        (∀ r : Fin k, π₁ ⟨r.1, Nat.lt_of_lt_of_le r.2 (le_trans hk hKn)⟩ =
          π₂ ⟨r.1, Nat.lt_of_lt_of_le r.2 (le_trans hk hKn)⟩) →
        scaledLoadSeq a (colsOf π₁) k = scaledLoadSeq a (colsOf π₂) k := by
      intro k
      induction k with
      | zero => intros; rfl
      | succ k ih =>
        intro hk hpref
        have hklt : k < K := hk
        have hprev := ih (Nat.le_of_lt hklt) (fun r => hpref ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
        have hcol : colsOf π₁ ⟨k, hklt⟩ = colsOf π₂ ⟨k, hklt⟩ := by
          funext i
          simp only [colsOf]
          rw [hpref ⟨k, Nat.lt_succ_self k⟩]
        simp only [scaledLoadSeq, hklt, ↓reduceDIte, hprev, hcol]
    exact haux t.1 t.2.le
  have hstep_sum : ∀ t : Fin K,
      ∑ π : Equiv.Perm (Fin n),
        ∑ j : M, softmaxGrad a (scaledLoadSeq a (colsOf π) t.1) j *
          o (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩) j ≤
      ((I.makespan σ).toReal / (n - t.1 : ℝ)) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    intro t
    let tN : Fin n := ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩
    let v : (Fin tN.1 → Fin n) → M → ℝ := fun pref =>
      if h : ∃ π : Equiv.Perm (Fin n), ∀ r : Fin tN.1,
          π ⟨r.1, Nat.lt_trans r.2 tN.2⟩ = pref r then
        softmaxGrad a (scaledLoadSeq a (colsOf h.choose) t.1)
      else
        softmaxGrad a 0
    have hv_eq : ∀ π : Equiv.Perm (Fin n),
        v (fun r : Fin tN.1 => π ⟨r.1, Nat.lt_trans r.2 tN.2⟩) =
        softmaxGrad a (scaledLoadSeq a (colsOf π) t.1) := by
      intro π
      have hex : ∃ π' : Equiv.Perm (Fin n), ∀ r : Fin tN.1,
          π' ⟨r.1, Nat.lt_trans r.2 tN.2⟩ = π ⟨r.1, Nat.lt_trans r.2 tN.2⟩ := ⟨π, fun _ => rfl⟩
      simp only [v, hex, ↓reduceDIte]
      congr 1
      exact hseq_pref t hex.choose π hex.choose_spec
    have hv0 : ∀ pref j, 0 ≤ v pref j := by
      intro pref j; unfold v; split_ifs <;> exact softmaxGrad_nonneg a _ j
    have hv1 : ∀ pref, ∑ j : M, v pref j ≤ 1 := by
      intro pref; unfold v; split_ifs <;> exact (sum_softmaxGrad a _).le
    have hbound := sum_perm_adapted_inner_le tN o ho0 hoB
      (fun _ => (1 : ℝ)) (fun _ => zero_le_one) v hv0 hv1
    simp only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hbound
    convert hbound using 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [hv_eq π]
  rw [div_le_iff₀ hcard_pos]
  calc ∑ π : Equiv.Perm (Fin n),
        Finset.univ.sup' Finset.univ_nonempty (scaledLoadSeq a (colsOf π) K)
      ≤ ∑ π : Equiv.Perm (Fin n),
          (Real.exp (2 * a) * ∑ t : Fin K,
            ∑ j : M, softmaxGrad a (scaledLoadSeq a (colsOf π) t.1) j *
              o (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩) j +
          Real.log (Fintype.card M) / a) :=
        Finset.sum_le_sum fun π _ => hpt π
    _ = Real.exp (2 * a) * ∑ t : Fin K, ∑ π : Equiv.Perm (Fin n),
          ∑ j : M, softmaxGrad a (scaledLoadSeq a (colsOf π) t.1) j *
            o (π ⟨t.1, Nat.lt_of_lt_of_le t.2 hKn⟩) j +
        (Real.log (Fintype.card M) / a) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card _ : ℝ)]
    _ ≤ Real.exp (2 * a) * ∑ t : Fin K,
          ((I.makespan σ).toReal / (n - t.1 : ℝ)) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) +
        (Real.log (Fintype.card M) / a) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        gcongr with t _
        exact hstep_sum t
    _ = (Real.exp (2 * a) * ((I.makespan σ).toReal *
          ∑ t : Fin K, (1 : ℝ) / (n - t.1 : ℝ)) +
          Real.log (Fintype.card M) / a) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        have hfact : ∑ t : Fin K,
            ((I.makespan σ).toReal / (n - t.1 : ℝ)) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
            (I.makespan σ).toReal * (∑ t : Fin K, (1 : ℝ) / (n - t.1 : ℝ)) *
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun t _ => by ring
        rw [hfact]; ring
    _ ≤ (Real.exp (2 * a) * (I.makespan σ).toReal + Real.log (Fintype.card M) / a) *
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        have h1 : (I.makespan σ).toReal * ∑ t : Fin K, (1 : ℝ) / (n - t.1 : ℝ) ≤
            (I.makespan σ).toReal := by
          simpa using mul_le_mul_of_nonneg_left (harmonic_half_sum_le hK) ENNReal.toReal_nonneg
        have h2 : Real.exp (2 * a) *
              ((I.makespan σ).toReal * ∑ t : Fin K, (1 : ℝ) / (n - t.1 : ℝ)) ≤
            Real.exp (2 * a) * (I.makespan σ).toReal :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (by linarith) hcard_pos.le

end ScaledSoftmax

end Papers.arxiv_2405_07949
