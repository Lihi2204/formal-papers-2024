module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, Joseph Cooper, Kareem Jaber,
   Raul Marquez, Steven J. Miller, "Variants of Conway Checkers and k-nacci Jumping",
   arXiv:2408.08856, https://arxiv.org/abs/2408.08856. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.AntitonePoly
public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.Algebra.LinearRecurrence.WuZhang
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The $k$-nacci Sequence, $k$-nacci Constant, and Asymptotics

This module formalizes the $k$-nacci sequence and its characteristic polynomial and asymptotic
properties from Section 2 of Bruda, Cooper, Jaber, Marquez, and Miller, *Variants of Conway
Checkers and $k$-nacci Jumping* (`arXiv:2408.08856`):

* `knacci`: Definition 2.5, the $k$-nacci sequence $F_k(n)$ defined by
  $F_k(0) = \dots = F_k(k-2) = 0$, $F_k(k-1) = 1$, and
  $F_k(n + k) = F_k(n) + F_k(n + 1) + \dots + F_k(n + k - 1)$.
* `knacciCharPoly` and `knacciConstant`: Lemma 2.6, the characteristic
  polynomial $1 + x + \dots + x^{k-1} - x^k$ of the $k$-nacci sequence, its unique root
  $\phi_k \in (1, 2)$ with $|\phi_k| \ge 1$ (the $k$-nacci constant, equal to $\varphi$ when
  $k = 2$), and distinctness of all complex roots of the characteristic polynomial.
* `tendsto_knacciConstant_atTop`: Remark 2, $\phi_k \to 2$ as
  $k \to \infty$.
* `exists_pos_tendsto_knacci_div_pow`: Corollary 2.7,
  $F_k(n) \sim c \phi_k^n$ with $c \in \mathbb{R}$ and $c > 0$.
* `knacciPlusOneSeq`: Lemma 2.8, the unique solution
  $a_i = \sum_{j=0}^i F_k(k - 1 + j)$ to the inhomogeneous recurrence
  $a_{n+k} = a_n + \dots + a_{n+k-1} + 1$ with initial conditions
  $(a_0, a_1, \dots, a_{k-1}) = (1, 2, 4, \dots, 2^{k-1})$.
-/

public section

namespace Papers.arxiv_2408_08856

open Finset Filter Polynomial Topology

private lemma tendsto_sum_finset {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {ι : Type*} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j t hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Definition 2.5: The $k$-nacci sequence $F_k(n)$ -/

/-- **Definition 2.5**: The $k$-nacci sequence $F_k(n)$ defined by the
initial conditions $F_k(0) = F_k(1) = \dots = F_k(k - 2) = 0$, $F_k(k - 1) = 1$, and the
order-$k$ linear recurrence $F_k(n + k) = \sum_{j=0}^{k-1} F_k(n + j)$. -/
def knacci (k : ℕ) (n : ℕ) : ℕ :=
  if n < k - 1 then 0
  else if n = k - 1 then 1
  else ∑ j ∈ Finset.range (min k n), knacci k (n - 1 - j)
termination_by n
decreasing_by
  omega

@[simp]
theorem knacci_of_lt {k n : ℕ} (h : n < k - 1) : knacci k n = 0 := by
  rw [knacci, ite_eq_left h]

@[simp]
theorem knacci_sub_one {k : ℕ} : knacci k (k - 1) = 1 := by
  rw [knacci]
  have hnot : ¬ (k - 1 < k - 1) := Nat.lt_irrefl _
  rw [ite_eq_right hnot, ite_eq_left rfl]

/-- **Definition 2.5 (`\label{knaccidef}`, recurrence)**: For $k \ge 2$ and all $n \in \mathbb{N}$,
$F_k(n + k) = \sum_{j=0}^{k-1} F_k(n + j)$. -/
theorem knacci_add {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    knacci k (n + k) = ∑ j ∈ Finset.range k, knacci k (n + j) := by
  conv_lhs => rw [knacci]
  have h1 : ¬ (n + k < k - 1) := by omega
  have h2 : ¬ (n + k = k - 1) := by omega
  have hmin : min k (n + k) = k := Nat.min_eq_left (by omega)
  rw [ite_eq_right h1, ite_eq_right h2, hmin]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k := Finset.mem_range.mp hj
  congr 1
  omega

@[simp]
theorem knacci_self {k : ℕ} (hk : 2 ≤ k) : knacci k k = 1 := by
  have h := knacci_add hk 0
  simp only [zero_add] at h
  rw [h, Finset.sum_eq_single (k - 1)]
  · exact knacci_sub_one
  · intro j hj hne
    have hj' : j < k := Finset.mem_range.mp hj
    exact knacci_of_lt (by omega)
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (by omega)))

/-- For $k = 2$, the $k$-nacci sequence $F_2(n)$ coincides with the Fibonacci sequence
`Nat.fib n`. -/
theorem knacci_two_eq_fib (n : ℕ) : knacci 2 n = Nat.fib n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases m with _ | _ | m
    · exact knacci_of_lt (by decide)
    · exact knacci_sub_one
    · rw [knacci_add (by decide) m, Finset.sum_range_succ, Finset.sum_range_one,
        add_zero, ih m (by omega), ih (m + 1) (by omega), Nat.fib_add_two]

/-- For $k \ge 2$ and $1 \le j \le k - 1$, $F_k(k - 1 + j) = 2^{j - 1}$. -/
theorem knacci_add_sub_one_eq_two_pow {k : ℕ} (hk : 2 ≤ k) :
    ∀ j : ℕ, 1 ≤ j → j < k → knacci k (k - 1 + j) = 2 ^ (j - 1) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hmk
    have heq : k - 1 + m = (m - 1) + k := by omega
    rw [heq, knacci_add hk (m - 1)]
    have hsplit : Finset.range k =
        Finset.Ico 0 (k - m) ∪ Finset.Ico (k - m) k := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 0 (k - m)) (Finset.Ico (k - m) k) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ x ∈ Finset.Ico 0 (k - m), knacci k (m - 1 + x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_Ico] at hx
      exact knacci_of_lt (by omega)
    rw [hzero, zero_add]
    have hbij : ∑ x ∈ Finset.Ico (k - m) k, knacci k (m - 1 + x) =
        ∑ r ∈ Finset.range m, knacci k (k - 1 + r) := by
      refine Finset.sum_bij (fun x _ => x - (k - m))
        (fun x hx => by
          simp only [Finset.mem_Ico] at hx
          simp only [Finset.mem_range]
          omega)
        (fun x₁ hx₁ x₂ hx₂ h => by
          simp only [Finset.mem_Ico] at hx₁ hx₂
          omega)
        (fun r hr => ⟨r + (k - m), by
          simp only [Finset.mem_range] at hr
          simp only [Finset.mem_Ico]
          omega, by omega⟩)
        (fun x hx => by
          simp only [Finset.mem_Ico] at hx
          congr 1
          omega)
    rw [hbij]
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', add_zero, knacci_sub_one]
    have hpow : ∑ r ∈ Finset.range t, knacci k (k - 1 + (r + 1)) =
        ∑ r ∈ Finset.range t, 2 ^ r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' : r < t := Finset.mem_range.mp hr
      simpa using ih (r + 1) (by omega) (by omega) (by omega)
    rw [hpow, Nat.geomSum_eq (by decide), Nat.div_one, Nat.add_sub_cancel]
    have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    omega

/-- For $k \ge 2$ and all $n \ge k - 1$, $F_k(n) \ge 1$. -/
theorem knacci_pos {k : ℕ} (hk : 2 ≤ k) : ∀ n ≥ k - 1, 1 ≤ knacci k n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [knacci_sub_one]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + k := ⟨m - k, by omega⟩
      rw [knacci_add hk t]
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      refine le_trans (ih (t + (k - 1)) (by omega) (by omega)) ?_
      exact Finset.single_le_sum (f := fun j => knacci k (t + j))
        (fun _ _ => Nat.zero_le _) hmem

/-! ### 2. Lemma 2.6 & Remark 2: The $k$-nacci characteristic polynomial and constant $\phi_k$ -/

/-- The characteristic polynomial of the $k$-nacci sequence as written in Equation (2.4),
$P_k(x) = 1 + x + \dots + x^{k-1} - x^k$. -/
noncomputable def knacciCharPoly (k : ℕ) : ℝ[X] :=
  (∑ j ∈ Finset.range k, X ^ j) - X ^ k

theorem knacciCharPoly_def (k : ℕ) :
    knacciCharPoly k = (∑ j ∈ Finset.range k, X ^ j) - X ^ k := by rfl

/-- `knacciCharPoly k` is the negation of `Polynomial.antitoneRecurrencePoly k (fun _ => 1)`. -/
theorem knacciCharPoly_eq_neg_antitoneRecurrencePoly (k : ℕ) :
    knacciCharPoly k = -Polynomial.antitoneRecurrencePoly k (fun _ : Fin k => (1 : ℝ)) := by
  rw [knacciCharPoly_def, Polynomial.antitoneRecurrencePoly_def]
  simp only [map_one, one_mul, neg_sub]
  congr 1
  rw [← Finset.sum_attach (Finset.range k)]
  refine Finset.sum_bij (fun x _ => ⟨k - 1 - (x : ℕ), by have := Finset.mem_range.mp x.2; omega⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Subtype.ext (by
      have ha := Finset.mem_range.mp a.2
      have hb := Finset.mem_range.mp b.2
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega))
    (fun j _ => ⟨⟨k - 1 - (j : ℕ), Finset.mem_range.mpr (by have := j.isLt; omega)⟩,
      Finset.mem_attach _ _, Fin.ext (by
        have hj := j.isLt
        dsimp only
        omega)⟩)
    (fun x _ => by
      have hx := Finset.mem_range.mp x.2
      dsimp only
      congr 1
      omega)

/-- **Definition / Lemma 2.6**: The $k$-nacci constant $\phi_k$, defined
as the unique positive real dominant root of the $k$-nacci characteristic polynomial. -/
noncomputable def knacciConstant (k : ℕ) : ℝ :=
  Polynomial.antitoneDominantRoot k (fun _ : Fin k => (1 : ℝ))

theorem knacciConstant_def (k : ℕ) :
    knacciConstant k = Polynomial.antitoneDominantRoot k (fun _ : Fin k => (1 : ℝ)) := by rfl

private lemma knacci_wuZhang_hyps {k : ℕ} (hk : 2 ≤ k) :
    Antitone (fun _ : Fin k => (1 : ℝ)) ∧
      0 < (fun _ : Fin k => (1 : ℝ)) ⟨k - 1, by omega⟩ ∧
      1 < ∑ _ : Fin k, (1 : ℝ) := by
  refine ⟨fun _ _ _ => le_rfl, zero_lt_one, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact Nat.one_lt_cast.mpr (by omega)

/-- For $k \ge 2$, the $k$-nacci constant $\phi_k$ satisfies $1 < \phi_k$. -/
theorem one_lt_knacciConstant {k : ℕ} (hk : 2 ≤ k) : 1 < knacciConstant k := by
  obtain ⟨h1, h2, h3⟩ := knacci_wuZhang_hyps hk
  exact Polynomial.one_lt_antitoneDominantRoot hk h1 h2 h3

/-- For $k \ge 2$, the $k$-nacci constant $\phi_k$ satisfies $\phi_k < 2$. -/
theorem knacciConstant_lt_two {k : ℕ} (hk : 2 ≤ k) : knacciConstant k < 2 := by
  obtain ⟨h1, h2, h3⟩ := knacci_wuZhang_hyps hk
  have hlt := Polynomial.antitoneDominantRoot_lt_add_one hk h1 h2 h3
  rw [knacciConstant_def]
  linarith

/-- For $k \ge 2$, the $k$-nacci constant $\phi_k$ is strictly positive. -/
theorem knacciConstant_pos {k : ℕ} (hk : 2 ≤ k) : 0 < knacciConstant k :=
  lt_trans zero_lt_one (one_lt_knacciConstant hk)

/-- For $k \ge 2$, $\phi_k$ is a root of `knacciCharPoly k`. -/
theorem isRoot_knacciCharPoly_knacciConstant {k : ℕ} (hk : 2 ≤ k) :
    (knacciCharPoly k).IsRoot (knacciConstant k) := by
  obtain ⟨h1, h2, h3⟩ := knacci_wuZhang_hyps hk
  rw [knacciCharPoly_eq_neg_antitoneRecurrencePoly, IsRoot.def, eval_neg, neg_eq_zero]
  exact Polynomial.isRoot_antitoneDominantRoot hk h1 h2 h3

/-- For $k \ge 2$, $\phi_k^k = \sum_{j=0}^{k-1} \phi_k^j$. -/
theorem knacciConstant_pow_eq_sum {k : ℕ} (hk : 2 ≤ k) :
    knacciConstant k ^ k = ∑ j ∈ Finset.range k, knacciConstant k ^ j := by
  have h := isRoot_knacciCharPoly_knacciConstant hk
  rw [IsRoot.def, knacciCharPoly_def, eval_sub, eval_pow, eval_X, sub_eq_zero] at h
  rw [← h, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- For $k \ge 2$, $\sum_{j=1}^k \phi_k^{-j} = 1$, i.e. $1 - \alpha - \dots - \alpha^k = 0$ for
$\alpha = 1 / \phi_k$ (Equation 4.1). -/
theorem sum_inv_knacciConstant_pow {k : ℕ} (hk : 2 ≤ k) :
    ∑ j ∈ Finset.range k, (knacciConstant k)⁻¹ ^ (j + 1) = 1 := by
  have hpos := knacciConstant_pos hk
  have hne : knacciConstant k ≠ 0 := ne_of_gt hpos
  have hpow_ne : knacciConstant k ^ k ≠ 0 := pow_ne_zero k hne
  apply mul_right_cancel₀ hpow_ne
  rw [one_mul, Finset.sum_mul]
  conv_rhs => rw [knacciConstant_pow_eq_sum hk, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k := Finset.mem_range.mp hj
  have hpow : knacciConstant k ^ k =
      knacciConstant k ^ (j + 1) * knacciConstant k ^ (k - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]

/-- For $k \ge 2$, $\phi_k^{k+1} - 2 \phi_k^k + 1 = 0$, or equivalently
$2 - \phi_k = \phi_k^{-k}$. -/
theorem knacciConstant_mul_sub_two_add_one {k : ℕ} (hk : 2 ≤ k) :
    knacciConstant k ^ (k + 1) - 2 * knacciConstant k ^ k + 1 = 0 := by
  have h := knacciConstant_pow_eq_sum hk
  have hgeom := geom_sum_mul (knacciConstant k) k
  rw [← h] at hgeom
  rw [pow_succ]
  linarith

theorem two_sub_knacciConstant_eq_inv_pow {k : ℕ} (hk : 2 ≤ k) :
    2 - knacciConstant k = (knacciConstant k)⁻¹ ^ k := by
  have hpos := knacciConstant_pos hk
  have hne : knacciConstant k ≠ 0 := ne_of_gt hpos
  have hpow_ne : knacciConstant k ^ k ≠ 0 := pow_ne_zero k hne
  apply mul_right_cancel₀ hpow_ne
  rw [← mul_pow, inv_mul_cancel₀ hne, one_pow]
  have h := knacciConstant_mul_sub_two_add_one hk
  rw [pow_succ'] at h
  linarith

/-- For $k = 2$, the $k$-nacci constant $\phi_2$ equals the golden ratio
$\varphi = \frac{1+\sqrt{5}}{2}$. -/
theorem knacciConstant_two : knacciConstant 2 = Real.goldenRatio := by
  have h := Polynomial.antitoneDominantRoot_fib_eq_goldenRatio.1
  have hfun : (fun _ : Fin 2 => (1 : ℝ)) = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  rw [knacciConstant_def, hfun, h]

/-- Every complex root $z \ne \phi_k$ of `knacciCharPoly k` satisfies $\|z\| < 1$. -/
theorem norm_lt_one_of_isRoot_knacciCharPoly {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((knacciCharPoly k).map (algebraMap ℝ ℂ)).IsRoot z)
    (hne : z ≠ (knacciConstant k : ℂ)) :
    ‖z‖ < 1 := by
  obtain ⟨h1, h2, h3⟩ := knacci_wuZhang_hyps hk
  rw [knacciCharPoly_eq_neg_antitoneRecurrencePoly, Polynomial.map_neg,
    IsRoot.def, eval_neg, neg_eq_zero] at hz
  exact Polynomial.norm_lt_one_of_isRoot_antitoneRecurrencePoly hk h1 h2 h3 hz hne

/-- Every complex root of `knacciCharPoly k` is simple (`rootMultiplicity = 1`), so all $k$
complex roots of `knacciCharPoly k` are distinct. -/
theorem rootMultiplicity_knacciCharPoly_eq_one {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : ((knacciCharPoly k).map (algebraMap ℝ ℂ)).IsRoot z) :
    ((knacciCharPoly k).map (algebraMap ℝ ℂ)).rootMultiplicity z = 1 := by
  obtain ⟨h1, h2, h3⟩ := knacci_wuZhang_hyps hk
  let P : ℂ[X] := (Polynomial.antitoneRecurrencePoly k (fun _ : Fin k => (1 : ℝ))).map
    (algebraMap ℝ ℂ)
  have hmap_neg : (knacciCharPoly k).map (algebraMap ℝ ℂ) = -P := by
    rw [knacciCharPoly_eq_neg_antitoneRecurrencePoly, Polynomial.map_neg]
  rw [hmap_neg]
  have hrm_neg : (-P).rootMultiplicity z = P.rootMultiplicity z := by
    rw [show -P = C (-1 : ℂ) * P by simp, rootMultiplicity_C_mul (by norm_num)]
  rw [hrm_neg]
  rw [hmap_neg, IsRoot.def, eval_neg, neg_eq_zero] at hz
  by_cases hφ : z = (knacciConstant k : ℂ)
  · rw [hφ]
    exact Polynomial.rootMultiplicity_antitoneDominantRoot_eq_one hk h1 h2 h3
  · have hnorm : ‖z‖ < 1 :=
      Polynomial.norm_lt_one_of_isRoot_antitoneRecurrencePoly hk h1 h2 h3 hz hφ
    have hP_eq : P = Polynomial.antitoneRecurrencePoly k (fun _ : Fin k => (1 : ℂ)) := by
      dsimp only [P]
      rw [Polynomial.map_antitoneRecurrencePoly]
      rfl
    have hP_ne : P ≠ 0 := by
      rw [hP_eq]
      exact Polynomial.antitoneRecurrencePoly_ne_zero k _
    have hm_ge : 1 ≤ P.rootMultiplicity z := (rootMultiplicity_pos hP_ne).mpr hz
    have hnot_gt : ¬ 1 < P.rootMultiplicity z := by
      rw [one_lt_rootMultiplicity_iff_isRoot hP_ne]
      rintro ⟨_, hderiv⟩
      obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      have hmul := Polynomial.sub_one_mul_antitoneRecurrencePoly n (fun _ : Fin (n + 1) => (1 : ℂ))
      simp only [sub_self, map_zero, zero_mul, Finset.sum_const_zero, add_zero, map_one] at hmul
      rw [← hP_eq] at hmul
      have hd := congrArg (fun q : ℂ[X] => (derivative q).eval z) hmul
      have hdlhs : (derivative ((X - 1 : ℂ[X]) * P)).eval z = 0 := by
        rw [derivative_mul, eval_add, eval_mul, eval_mul, hz, hderiv.eq_zero,
          mul_zero, mul_zero, add_zero]
      have hdrhs : (derivative (X ^ (n + 2) - C (1 + 1) * X ^ (n + 1) + 1 : ℂ[X])).eval z =
          (n + 2 : ℂ) * z ^ (n + 1) - 2 * (n + 1 : ℂ) * z ^ n := by
        rw [derivative_add, derivative_one, add_zero, derivative_sub,
          derivative_X_pow, derivative_C_mul_X_pow]
        simp only [Nat.add_sub_cancel, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        push_cast
        ring
      rw [hdlhs, hdrhs] at hd
      have hz0 : z ≠ 0 := by
        rintro rfl
        have hev0 : P.eval 0 = -1 := by
          rw [hP_eq, Polynomial.eval_zero_antitoneRecurrencePoly (by omega)]
        rw [hev0] at hz
        exact neg_ne_zero.mpr one_ne_zero hz
      have hpow_eq : z ^ (n + 1) = z * z ^ n := pow_succ' z n
      have hfac : ((n + 2 : ℂ) * z - 2 * (n + 1 : ℂ)) * z ^ n = 0 := by
        linear_combination -hd + (n + 2 : ℂ) * hpow_eq
      rcases mul_eq_zero.mp hfac with hlin | hzn
      · have hzeq : (n + 2 : ℂ) * z = (2 * (n + 1) : ℂ) := by linear_combination hlin
        have hnorm_eq := congrArg norm hzeq
        have hn2 : ‖(n + 2 : ℂ)‖ = (n + 2 : ℝ) := by
          rw [show (n + 2 : ℂ) = ((n + 2 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
          push_cast; ring
        have hn1 : ‖(2 * (n + 1) : ℂ)‖ = 2 * (n + 1 : ℝ) := by
          rw [show (2 * (n + 1) : ℂ) = ((2 * (n + 1) : ℕ) : ℂ) by push_cast; ring,
            Complex.norm_natCast]
          push_cast; ring
        rw [norm_mul, hn2, hn1] at hnorm_eq
        have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
        nlinarith
      · exact pow_ne_zero n hz0 hzn
    omega

/-- **Lemma 2.6**: The characteristic polynomial
$1 + x + \dots + x^{k-1} - x^k$ of the $k$-nacci sequence ($k \ge 2$) has a unique complex root
with modulus $\ge 1$, namely the real $k$-nacci constant $\phi_k \in (1, 2)$; when $k = 2$,
$\phi_2 = \varphi$; and all complex roots of the characteristic polynomial are distinct. -/
theorem knacciCharPoly_root_properties {k : ℕ} (hk : 2 ≤ k) :
    (knacciCharPoly k).IsRoot (knacciConstant k) ∧
      1 < knacciConstant k ∧ knacciConstant k < 2 ∧
      (∀ z : ℂ, ((knacciCharPoly k).map (algebraMap ℝ ℂ)).IsRoot z →
        (1 ≤ ‖z‖ ↔ z = (knacciConstant k : ℂ))) ∧
      ((knacciCharPoly k).map (algebraMap ℝ ℂ)).roots.Nodup := by
  refine ⟨isRoot_knacciCharPoly_knacciConstant hk, one_lt_knacciConstant hk,
    knacciConstant_lt_two hk, ?_, ?_⟩
  · intro z hz
    constructor
    · intro hge
      by_contra hne
      have hlt := norm_lt_one_of_isRoot_knacciCharPoly hk hz hne
      linarith
    · rintro rfl
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (knacciConstant_pos hk)]
      exact le_of_lt (one_lt_knacciConstant hk)
  · rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_cases hz : ((knacciCharPoly k).map (algebraMap ℝ ℂ)).IsRoot z
    · rw [rootMultiplicity_knacciCharPoly_eq_one hk hz]
    · rw [rootMultiplicity_eq_zero hz]
      exact zero_le_one

/-- For $2 \le k$, $\phi_2 = \varphi \le \phi_k$. -/
theorem goldenRatio_le_knacciConstant {k : ℕ} (hk : 2 ≤ k) :
    Real.goldenRatio ≤ knacciConstant k := by
  rw [← knacciConstant_two]
  by_contra hlt
  push Not at hlt
  have hpos_k := knacciConstant_pos hk
  have hpos_2 := knacciConstant_pos (by decide : 2 ≤ 2)
  have hinv_gt : (knacciConstant 2)⁻¹ < (knacciConstant k)⁻¹ :=
    inv_strictAnti₀ hpos_k hlt
  have hsum_k := sum_inv_knacciConstant_pow hk
  have hsum_2 := sum_inv_knacciConstant_pow (by decide : 2 ≤ 2)
  have hsub : Finset.range 2 ⊆ Finset.range k := Finset.range_mono hk
  have hle1 : ∑ j ∈ Finset.range 2, (knacciConstant k)⁻¹ ^ (j + 1) ≤
      ∑ j ∈ Finset.range k, (knacciConstant k)⁻¹ ^ (j + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hlt2 : ∑ j ∈ Finset.range 2, (knacciConstant 2)⁻¹ ^ (j + 1) <
      ∑ j ∈ Finset.range 2, (knacciConstant k)⁻¹ ^ (j + 1) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by decide)⟩ fun j _ => ?_
    exact pow_lt_pow_left₀ hinv_gt (by positivity) (by omega)
  linarith

/-- **Remark 2**: $\phi_k \to 2$ as $k \to \infty$. -/
theorem tendsto_knacciConstant_atTop :
    Tendsto knacciConstant atTop (𝓝 2) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h0 : Tendsto (fun k : ℕ => 2 - knacciConstant k) atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_ge_atTop 2 |>.mono fun k hk => ?_)
      (eventually_ge_atTop 2 |>.mono fun k hk => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (le_of_lt hφ_pos))
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio))
    · linarith [knacciConstant_lt_two hk]
    · rw [two_sub_knacciConstant_eq_inv_pow hk]
      have hk_pos := knacciConstant_pos hk
      refine pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hk_pos)) ?_ k
      exact inv_anti₀ hφ_pos (goldenRatio_le_knacciConstant hk)
  have h1 := tendsto_const_nhds (x := (2 : ℝ)).sub h0
  simpa using h1

/-- For $k \ge 2$, the $k$-nacci constant $\phi_k$ is a Pisot number (`TauCeti.IsPisot`). -/
theorem isPisot_knacciConstant {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.IsPisot (knacciConstant k) := by
  have h := Polynomial.isPisot_antitoneDominantRoot_int hk
    (a := fun _ : Fin k => (1 : ℤ)) (fun _ _ _ => le_rfl) le_rfl
  simpa [knacciConstant_def] using h

/-- For $k \ge 2$, $\phi_k$ is irrational (in particular, $\frac{m}{\phi_k - 1}$ is never an
integer for any $m \ge 1$). -/
theorem knacciConstant_ne_rat {k : ℕ} (hk : 2 ≤ k) (q : ℚ) :
    knacciConstant k ≠ (q : ℝ) := by
  intro hEq
  have h1 := one_lt_knacciConstant hk
  have h2 := knacciConstant_lt_two hk
  have hmul := knacciConstant_mul_sub_two_add_one hk
  rw [hEq] at h1 h2 hmul
  have hq1 : (1 : ℚ) < q := by exact_mod_cast h1
  have hq2 : q < 2 := by exact_mod_cast h2
  have hq_eq : q ^ (k + 1) - 2 * q ^ k + 1 = 0 := by exact_mod_cast hmul
  have hdiv := Rat.num_div_den q
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hpow_ne : (q.den : ℚ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hden_ne
  have hclear : (q.num : ℚ) ^ (k + 1) - 2 * (q.num : ℚ) ^ k * (q.den : ℚ) +
      (q.den : ℚ) ^ (k + 1) = 0 := by
    have hq_sub : ((q.num : ℚ) / (q.den : ℚ)) ^ (k + 1) -
        2 * ((q.num : ℚ) / (q.den : ℚ)) ^ k + 1 = 0 := by
      rwa [hdiv]
    rw [div_pow, div_pow] at hq_sub
    have hpow_ne' : (q.den : ℚ) ^ k ≠ 0 := pow_ne_zero k hden_ne
    have hmul_den := congrArg (· * (q.den : ℚ) ^ (k + 1)) hq_sub
    rw [zero_mul, add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hpow_ne] at hmul_den
    have hmid : (2 * ((q.num : ℚ) ^ k / (q.den : ℚ) ^ k)) * (q.den : ℚ) ^ (k + 1) =
        2 * (q.num : ℚ) ^ k * (q.den : ℚ) := by
      rw [pow_succ]
      field_simp [hden_ne]
    linear_combination hmul_den + hmid
  have hZ : q.num ^ (k + 1) - 2 * q.num ^ k * (q.den : ℤ) + (q.den : ℤ) ^ (k + 1) = 0 := by
    exact_mod_cast hclear
  have hZ_dvd : (q.den : ℤ) ∣ q.num ^ (k + 1) := by
    refine ⟨2 * q.num ^ k - (q.den : ℤ) ^ k, ?_⟩
    rw [pow_succ' (q.den : ℤ) k] at hZ
    linarith
  have hdvd : q.den ∣ q.num.natAbs ^ (k + 1) := by
    have h := Int.natAbs_dvd_natAbs.mpr hZ_dvd
    simpa [Int.natAbs_pow] using h
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ (k + 1)) :=
    q.reduced.symm.pow_right (k + 1)
  have hden1 : q.den = 1 :=
    Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hden1, Nat.cast_one, div_one] at hdiv
  rw [← hdiv] at hq1 hq2
  norm_cast at hq1 hq2
  omega

/-- For $k \ge 2$ and $m \ge 1$, $\frac{m}{\phi_k - 1}$ is never an integer, so
$\left\lfloor \frac{m}{\phi_k - 1} \right\rfloor < \frac{m}{\phi_k - 1}$. -/
theorem floor_div_knacciConstant_sub_one_lt {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (⌊(m : ℝ) / (knacciConstant k - 1)⌋ : ℝ) < (m : ℝ) / (knacciConstant k - 1) := by
  refine lt_of_le_of_ne (Int.floor_le _) ?_
  intro hEq
  set M := ⌊(m : ℝ) / (knacciConstant k - 1)⌋
  have hsub_pos : 0 < knacciConstant k - 1 := sub_pos.mpr (one_lt_knacciConstant hk)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    rw [hEq]
    exact div_pos hm_pos hsub_pos
  have hM_neR : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hrat : knacciConstant k = (((m : ℚ) / (M : ℚ) + 1 : ℚ) : ℝ) := by
    push_cast
    have hmul : (M : ℝ) * (knacciConstant k - 1) = (m : ℝ) := by
      rw [hEq, div_mul_cancel₀ _ (ne_of_gt hsub_pos)]
    have hdiv : (M : ℝ) * ((m : ℝ) / (M : ℝ) + 1) = (m : ℝ) + (M : ℝ) := by
      rw [mul_add, mul_div_cancel₀ _ hM_neR, mul_one]
    apply mul_left_cancel₀ hM_neR
    linarith
  exact knacciConstant_ne_rat hk ((m : ℚ) / (M : ℚ) + 1) hrat

/-- For $k \ge 2$, $m > 1$, and $n \ge 1$, $\phi_k^{n-1}(\phi_k - 1) \ne m$. -/
theorem knacciConstant_pow_mul_sub_one_ne_nat {k m n : ℕ} (hk : 2 ≤ k) (hm : 1 < m)
    (hn : 1 ≤ n) :
    knacciConstant k ^ (n - 1) * (knacciConstant k - 1) ≠ (m : ℝ) := by
  intro hEq
  set φ := knacciConstant k
  let P : ℚ[X] := Polynomial.antitoneRecurrencePoly k (fun _ : Fin k => (1 : ℚ))
  have hP_monic : P.Monic := Polynomial.monic_antitoneRecurrencePoly k _
  have hmap_P : P.map (algebraMap ℚ ℂ) =
      (Polynomial.antitoneRecurrencePoly k (fun _ : Fin k => (1 : ℝ))).map (algebraMap ℝ ℂ) := by
    dsimp only [P]
    rw [Polynomial.map_antitoneRecurrencePoly, Polynomial.map_antitoneRecurrencePoly]
    refine congrArg (Polynomial.antitoneRecurrencePoly k) (funext fun _ => by simp)
  have hP_aeval : aeval (φ : ℂ) P = 0 := by
    have hr := isRoot_knacciCharPoly_knacciConstant hk
    rw [knacciCharPoly_eq_neg_antitoneRecurrencePoly, IsRoot.def, eval_neg, neg_eq_zero,
      Polynomial.eval_antitoneRecurrencePoly] at hr
    rw [aeval_def, ← eval_map, hmap_P, Polynomial.map_antitoneRecurrencePoly,
      Polynomial.eval_antitoneRecurrencePoly]
    have hrC := congrArg (algebraMap ℝ ℂ) hr
    simpa [φ] using hrC
  have hint : IsIntegral ℚ (φ : ℂ) := ⟨P, hP_monic, hP_aeval⟩
  set μ : ℚ[X] := minpoly ℚ (φ : ℂ)
  have hμ_monic : μ.Monic := minpoly.monic hint
  have hμ_irred : Irreducible μ := minpoly.irreducible hint
  have hμ_sep : μ.Separable := hμ_irred.separable
  have hμ_dvd_P : μ ∣ P := minpoly.dvd ℚ (φ : ℂ) hP_aeval
  let Q : ℚ[X] := X ^ n - X ^ (n - 1) - (m : ℚ[X])
  have hQ_aeval : aeval (φ : ℂ) Q = 0 := by
    simp only [Q, map_sub, map_pow, aeval_X, map_natCast]
    have hEqC : (φ : ℂ) ^ (n - 1) * ((φ : ℂ) - 1) = (m : ℂ) := by exact_mod_cast hEq
    have hpowC : (φ : ℂ) ^ n = (φ : ℂ) ^ (n - 1) * (φ : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpowC]
    linear_combination hEqC
  have hμ_dvd_Q : μ ∣ Q := minpoly.dvd ℚ (φ : ℂ) hQ_aeval
  set μℂ : ℂ[X] := μ.map (algebraMap ℚ ℂ)
  have hμℂ_monic : μℂ.Monic := hμ_monic.map (algebraMap ℚ ℂ)
  have hμℂ_sep : μℂ.Separable := hμ_sep.map
  have hμℂ_split : μℂ.Splits := IsAlgClosed.splits μℂ
  have hφ_mem : (φ : ℂ) ∈ μℂ.roots := by
    rw [mem_roots hμℂ_monic.ne_zero, IsRoot.def, eval_map, ← aeval_def]
    exact minpoly.aeval ℚ (φ : ℂ)
  have hex_conj : ∃ γ ∈ μℂ.roots, γ ≠ (φ : ℂ) := by
    by_contra hno
    push Not at hno
    have hnodup : μℂ.roots.Nodup := nodup_roots hμℂ_sep
    have hsub : μℂ.roots ≤ {(φ : ℂ)} := by
      rw [Multiset.le_iff_subset hnodup]
      intro w hw
      exact Multiset.mem_singleton.mpr (hno w hw)
    have hsup : {(φ : ℂ)} ≤ μℂ.roots := Multiset.singleton_le.mpr hφ_mem
    have hroots_eq : μℂ.roots = {(φ : ℂ)} := le_antisymm hsub hsup
    have hμ_deg : μ.natDegree = 1 := by
      have hcard : μℂ.natDegree = μℂ.roots.card := hμℂ_split.natDegree_eq_card_roots
      rw [hμ_monic.natDegree_map (algebraMap ℚ ℂ), hroots_eq, Multiset.card_singleton] at hcard
      exact hcard
    have hμ_eq : μ = X + C (μ.coeff 0) := by
      have hform := eq_X_add_C_of_natDegree_le_one (le_of_eq hμ_deg)
      have h1 : μ.coeff 1 = 1 := by rw [← hμ_deg]; exact hμ_monic.coeff_natDegree
      rw [h1, map_one, one_mul] at hform
      exact hform
    have h0 : μℂ.eval (φ : ℂ) = 0 := (mem_roots hμℂ_monic.ne_zero).mp hφ_mem
    have hμℂ_eq : μℂ = X + C ((μ.coeff 0 : ℚ) : ℂ) := by
      conv_lhs => dsimp only [μℂ]; rw [hμ_eq]
      rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eq_ratCast]
    rw [hμℂ_eq, eval_add, eval_X, eval_C] at h0
    have hC : (φ : ℂ) = (((-μ.coeff 0 : ℚ) : ℝ) : ℂ) := by
      simp only [Rat.cast_neg, Complex.ofReal_neg, Complex.ofReal_ratCast]
      exact eq_neg_of_add_eq_zero_left h0
    exact knacciConstant_ne_rat hk (-μ.coeff 0) (Complex.ofReal_injective hC)
  obtain ⟨γ, hγ_mem, hγ_ne⟩ := hex_conj
  have hγ_eval : μℂ.eval γ = 0 := (mem_roots hμℂ_monic.ne_zero).mp hγ_mem
  have hγ_P : ((knacciCharPoly k).map (algebraMap ℝ ℂ)).IsRoot γ := by
    obtain ⟨R, hPR⟩ := hμ_dvd_P
    rw [knacciCharPoly_eq_neg_antitoneRecurrencePoly, Polynomial.map_neg,
      IsRoot.def, eval_neg, neg_eq_zero, ← hmap_P, hPR, Polynomial.map_mul,
      eval_mul, hγ_eval, zero_mul]
  have hγ_lt : ‖γ‖ < 1 := norm_lt_one_of_isRoot_knacciCharPoly hk hγ_P hγ_ne
  have hγ_Q : (Q.map (algebraMap ℚ ℂ)).eval γ = 0 := by
    obtain ⟨R, hQR⟩ := hμ_dvd_Q
    rw [hQR, Polynomial.map_mul, eval_mul, hγ_eval, zero_mul]
  simp only [Q, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_natCast, eval_sub, eval_pow, eval_X, eval_natCast] at hγ_Q
  have hγ_eq : (m : ℂ) = γ ^ n - γ ^ (n - 1) := by linear_combination -hγ_Q
  have hnorm_m : (m : ℝ) = ‖γ ^ n - γ ^ (n - 1)‖ := by
    have := congrArg norm hγ_eq
    rwa [Complex.norm_natCast] at this
  have htri : ‖γ ^ n - γ ^ (n - 1)‖ ≤ ‖γ‖ ^ n + ‖γ‖ ^ (n - 1) := by
    simpa [norm_pow] using norm_sub_le (γ ^ n) (γ ^ (n - 1))
  have hpow1 : ‖γ‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg _) hγ_lt (by omega)
  have hpow2 : ‖γ‖ ^ (n - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (le_of_lt hγ_lt)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-! ### 3. Corollary 2.7: Asymptotic behavior $F_k(n) \sim c \phi_k^n$ -/

/-- The positive invariant weights $u_j = \sum_{r=1}^{j+1} \phi_k^{-r}$ for
$j = 0, \dots, k - 1$. -/
noncomputable def knacciInvariantWeight (k j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (j + 1), (knacciConstant k)⁻¹ ^ (r + 1)

theorem knacciInvariantWeight_pos {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    0 < knacciInvariantWeight k j := by
  unfold knacciInvariantWeight
  have hpos := knacciConstant_pos hk
  refine Finset.sum_pos (fun r _ => by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos j)⟩

theorem knacciInvariantWeight_sub_one {k : ℕ} (hk : 2 ≤ k) :
    knacciInvariantWeight k (k - 1) = 1 := by
  unfold knacciInvariantWeight
  rw [Nat.sub_add_cancel (by omega)]
  exact sum_inv_knacciConstant_pow hk

/-- Exact conservation law for the $k$-nacci sequence: for all $n \in \mathbb{N}$,
$\sum_{j=0}^{k-1} u_j F_k(n + j) = \phi_k^n$. -/
theorem sum_knacciInvariantWeight_mul_knacci {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∑ j ∈ Finset.range k, knacciInvariantWeight k j * (knacci k (n + j) : ℝ) =
      knacciConstant k ^ n := by
  have hpos := knacciConstant_pos hk
  have hne : knacciConstant k ≠ 0 := ne_of_gt hpos
  induction n with
  | zero =>
    simp only [zero_add, pow_zero]
    rw [Finset.sum_eq_single (k - 1)]
    · rw [knacciInvariantWeight_sub_one hk, knacci_sub_one, Nat.cast_one, mul_one]
    · intro j hj hne_j
      have hj' : j < k := Finset.mem_range.mp hj
      rw [knacci_of_lt (by omega), Nat.cast_zero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  | succ m ih =>
    rw [pow_succ', ← ih, Finset.mul_sum]
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ]
    have hrec : (knacci (t + 1) (m + 1 + t) : ℝ) =
        ∑ j ∈ Finset.range (t + 1), (knacci (t + 1) (m + j) : ℝ) := by
      rw [show m + 1 + t = m + (t + 1) by omega, knacci_add hk m]
      push_cast; rfl
    have hut : knacciInvariantWeight (t + 1) t = 1 := by
      simpa using knacciInvariantWeight_sub_one hk
    rw [hut, one_mul, hrec, Finset.sum_range_succ']
    have hhead : (knacci (t + 1) (m + 0) : ℝ) =
        knacciConstant (t + 1) *
          (knacciInvariantWeight (t + 1) 0 * (knacci (t + 1) (m + 0) : ℝ)) := by
      unfold knacciInvariantWeight
      rw [Finset.sum_range_one, pow_one, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have htail : ∑ j ∈ Finset.range t,
        knacciInvariantWeight (t + 1) j * (knacci (t + 1) (m + 1 + j) : ℝ) +
        ∑ i ∈ Finset.range t, (knacci (t + 1) (m + (i + 1)) : ℝ) =
        ∑ i ∈ Finset.range t,
          knacciConstant (t + 1) *
            (knacciInvariantWeight (t + 1) (i + 1) * (knacci (t + 1) (m + (i + 1)) : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show m + 1 + j = m + (j + 1) by omega]
      have hw : knacciConstant (t + 1) * knacciInvariantWeight (t + 1) (j + 1) =
          knacciInvariantWeight (t + 1) j + 1 := by
        unfold knacciInvariantWeight
        rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, zero_add, pow_one,
          mul_inv_cancel₀ hne]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      linear_combination (knacci (t + 1) (m + (j + 1)) : ℝ) * hw.symm
    have hgoal :
        (∑ j ∈ Finset.range t,
          knacciInvariantWeight (t + 1) j * (knacci (t + 1) (m + 1 + j) : ℝ)) +
          ((∑ i ∈ Finset.range t, (knacci (t + 1) (m + (i + 1)) : ℝ)) +
            (knacci (t + 1) (m + 0) : ℝ)) =
        (∑ i ∈ Finset.range t,
          knacciConstant (t + 1) *
            (knacciInvariantWeight (t + 1) (i + 1) * (knacci (t + 1) (m + (i + 1)) : ℝ))) +
          knacciConstant (t + 1) *
            (knacciInvariantWeight (t + 1) 0 * (knacci (t + 1) (m + 0) : ℝ)) := by
      linarith [htail, hhead]
    rw [hgoal, ← Finset.sum_range_succ'
      (fun i => knacciConstant (t + 1) *
        (knacciInvariantWeight (t + 1) i * (knacci (t + 1) (m + i) : ℝ))) t]

/-- `knacci k` as a complex-valued sequence is a solution of
`LinearRecurrence.antitoneRecurrence k (fun _ => 1)`. -/
theorem isSolution_antitoneRecurrence_knacci {k : ℕ} (hk : 2 ≤ k) :
    (LinearRecurrence.antitoneRecurrence k (fun _ : Fin k => (1 : ℂ))).IsSolution
      (fun n => (knacci k n : ℂ)) := by
  intro n
  change (knacci k (n + k) : ℂ) = ∑ i : Fin k, (1 : ℂ) * (knacci k (n + (i : ℕ)) : ℂ)
  rw [knacci_add hk n]
  push_cast
  simp only [one_mul]
  exact (Fin.sum_univ_eq_sum_range (fun j => (knacci k (n + j) : ℂ)) k).symm

/-- **Corollary 2.7**: We have $F_k(n) \sim c \phi_k^n$ as
$n \to \infty$, where $c$ is real and strictly positive, i.e.
$\lim_{n \to \infty} \frac{F_k(n)}{c \phi_k^n} = 1$. -/
theorem exists_pos_tendsto_knacci_div_pow {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => (knacci k n : ℝ) / (c * knacciConstant k ^ n)) atTop (𝓝 1) := by
  let E : LinearRecurrence ℂ := LinearRecurrence.antitoneRecurrence k (fun _ : Fin k => (1 : ℂ))
  have hchar : E.charPoly =
      (Polynomial.antitoneRecurrencePoly k (fun _ : Fin k => (1 : ℝ))).map (algebraMap ℝ ℂ) := by
    dsimp only [E]
    rw [LinearRecurrence.charPoly_antitoneRecurrence, Polynomial.map_antitoneRecurrencePoly]
    rfl
  have hsplit : E.charPoly.Splits := IsAlgClosed.splits E.charPoly
  have hsol := isSolution_antitoneRecurrence_knacci hk
  obtain ⟨P, hPdeg, hPeq⟩ :=
    (LinearRecurrence.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero
      E hsplit).mp hsol
  have hmult0 : E.charPoly.rootMultiplicity 0 = 0 := by
    apply rootMultiplicity_eq_zero
    rw [hchar, IsRoot.def, Polynomial.map_antitoneRecurrencePoly,
      Polynomial.eval_zero_antitoneRecurrencePoly (by omega)]
    simp
  have hmult1 : ∀ θ ∈ E.charPoly.roots, E.charPoly.rootMultiplicity θ = 1 := by
    intro θ hθ
    have hE_ne : E.charPoly ≠ 0 := E.charPoly_monic.ne_zero
    have hroot : E.charPoly.IsRoot θ := (mem_roots hE_ne).mp hθ
    have hroot' : ((knacciCharPoly k).map (algebraMap ℝ ℂ)).IsRoot θ := by
      rw [knacciCharPoly_eq_neg_antitoneRecurrencePoly, Polynomial.map_neg, ← hchar,
        IsRoot.def, eval_neg, neg_eq_zero]
      exact hroot
    have h1 := rootMultiplicity_knacciCharPoly_eq_one hk hroot'
    have hrm_neg : ((knacciCharPoly k).map (algebraMap ℝ ℂ)).rootMultiplicity θ =
        E.charPoly.rootMultiplicity θ := by
      rw [knacciCharPoly_eq_neg_antitoneRecurrencePoly, Polynomial.map_neg, ← hchar,
        show -E.charPoly = C (-1 : ℂ) * E.charPoly by simp,
        rootMultiplicity_C_mul (by norm_num)]
    rwa [hrm_neg] at h1
  have hP_const : ∀ θ ∈ E.charPoly.roots.toFinset.erase 0, ∀ n : ℕ,
      (P θ).eval (n : ℂ) = (P θ).coeff 0 := by
    intro θ hθ n
    obtain ⟨hθ0, hθr⟩ := Finset.mem_erase.mp hθ
    have hθ_mem : θ ∈ E.charPoly.roots := Multiset.mem_toFinset.mp hθr
    have hdeg := hPdeg θ hθ_mem hθ0
    rw [hmult1 θ hθ_mem, Nat.cast_one] at hdeg
    have hdeg0 : (P θ).degree ≤ 0 := by
      cases hd : (P θ).degree with
      | bot => exact bot_le
      | coe d =>
        rw [hd] at hdeg
        have hd' : d < 1 := WithBot.coe_lt_coe.mp hdeg
        have hd0 : d = 0 := by omega
        subst hd0
        exact le_rfl
    conv_lhs => rw [Polynomial.eq_C_of_degree_le_zero hdeg0]
    rw [eval_C]
  set φ := knacciConstant k
  have hφ_pos : 0 < φ := knacciConstant_pos hk
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hφC_ne : (φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hφ_pos)
  have hφ_mem : (φ : ℂ) ∈ E.charPoly.roots.toFinset.erase 0 := by
    rw [Finset.mem_erase, Multiset.mem_toFinset, mem_roots E.charPoly_monic.ne_zero]
    refine ⟨hφC_ne, ?_⟩
    have hr := isRoot_knacciCharPoly_knacciConstant hk
    rw [knacciCharPoly_eq_neg_antitoneRecurrencePoly, IsRoot.def, eval_neg, neg_eq_zero,
      Polynomial.eval_antitoneRecurrencePoly] at hr
    rw [hchar, IsRoot.def, Polynomial.map_antitoneRecurrencePoly,
      Polynomial.eval_antitoneRecurrencePoly]
    have hrC := congrArg (algebraMap ℝ ℂ) hr
    simpa [φ] using hrC
  let S := E.charPoly.roots.toFinset.erase 0
  have hC_lim : Tendsto (fun n : ℕ => (knacci k n : ℂ) / (φ : ℂ) ^ n) atTop
      (𝓝 ((P (φ : ℂ)).coeff 0)) := by
    have hfn : (fun n : ℕ => (knacci k n : ℂ) / (φ : ℂ) ^ n) =
        fun n : ℕ => ∑ θ ∈ S, (P θ).coeff 0 * (θ / (φ : ℂ)) ^ n := by
      ext n
      rw [hPeq n (by omega), Finset.sum_div]
      refine Finset.sum_congr rfl fun θ hθ => ?_
      rw [hP_const θ hθ n, div_pow, mul_div_assoc]
    rw [hfn]
    have hsum_lim :
        Tendsto (fun n : ℕ => ∑ θ ∈ S, (P θ).coeff 0 * (θ / (φ : ℂ)) ^ n) atTop
          (𝓝 (∑ θ ∈ S, if θ = (φ : ℂ) then (P θ).coeff 0 else 0)) := by
      refine tendsto_sum_finset S fun θ hθ => ?_
      by_cases hθφ : θ = (φ : ℂ)
      · subst hθφ
        simp only [↓reduceIte, div_self hφC_ne, one_pow, mul_one]
        exact tendsto_const_nhds
      · simp only [ite_eq_right hθφ]
        obtain ⟨_, hθr⟩ := Finset.mem_erase.mp hθ
        have hθ_root : ((knacciCharPoly k).map (algebraMap ℝ ℂ)).IsRoot θ := by
          have hr := (mem_roots E.charPoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hθr)
          rw [knacciCharPoly_eq_neg_antitoneRecurrencePoly, Polynomial.map_neg, ← hchar,
            IsRoot.def, eval_neg, neg_eq_zero]
          exact hr
        have hnorm_θ : ‖θ‖ < 1 := norm_lt_one_of_isRoot_knacciCharPoly hk hθ_root hθφ
        have hnorm_div : ‖θ / (φ : ℂ)‖ < 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφ_pos]
          exact div_lt_one hφ_pos |>.mpr (lt_trans hnorm_θ hφ_gt1)
        simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm_div).const_mul
          ((P θ).coeff 0)
    have hite_sum : (∑ θ ∈ S, if θ = (φ : ℂ) then (P θ).coeff 0 else 0) =
        (P (φ : ℂ)).coeff 0 := by
      rw [Finset.sum_ite_eq' S (φ : ℂ), ite_eq_left hφ_mem]
    rwa [hite_sum] at hsum_lim
  set c : ℝ := ((P (φ : ℂ)).coeff 0).re
  have hR_lim : Tendsto (fun n : ℕ => (knacci k n : ℝ) / φ ^ n) atTop (𝓝 c) := by
    have hre := (Complex.continuous_re.continuousAt.tendsto).comp hC_lim
    refine hre.congr fun n => ?_
    have hcast : (knacci k n : ℂ) / (φ : ℂ) ^ n = (((knacci k n : ℝ) / φ ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [Function.comp_apply, hcast, Complex.ofReal_re]
  have hinv_lim :
      Tendsto (fun n : ℕ =>
        (∑ j ∈ Finset.range k, knacciInvariantWeight k j * (knacci k (n + j) : ℝ)) / φ ^ n)
        atTop (𝓝 (c * ∑ j ∈ Finset.range k, knacciInvariantWeight k j * φ ^ j)) := by
    have h1 : (fun n : ℕ =>
        (∑ j ∈ Finset.range k, knacciInvariantWeight k j * (knacci k (n + j) : ℝ)) / φ ^ n) =
        fun n : ℕ => ∑ j ∈ Finset.range k,
          (knacciInvariantWeight k j * φ ^ j) * ((knacci k (n + j) : ℝ) / φ ^ (n + j)) := by
      ext n
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hφj : φ ^ j ≠ 0 := pow_ne_zero j (ne_of_gt hφ_pos)
      rw [pow_add]
      field_simp
    rw [h1, Finset.mul_sum]
    refine tendsto_sum_finset (Finset.range k) fun j _ => ?_
    have hshift : Tendsto (fun n : ℕ => (knacci k (n + j) : ℝ) / φ ^ (n + j)) atTop (𝓝 c) :=
      hR_lim.comp (tendsto_add_atTop_nat j)
    simpa [mul_comm c] using hshift.const_mul (knacciInvariantWeight k j * φ ^ j)
  have hinv_const :
      (fun n : ℕ =>
        (∑ j ∈ Finset.range k, knacciInvariantWeight k j * (knacci k (n + j) : ℝ)) / φ ^ n) =
        fun _ : ℕ => (1 : ℝ) := by
    ext n
    rw [sum_knacciInvariantWeight_mul_knacci hk n, div_self (pow_ne_zero n (ne_of_gt hφ_pos))]
  rw [hinv_const] at hinv_lim
  have hc_mul : c * ∑ j ∈ Finset.range k, knacciInvariantWeight k j * φ ^ j = 1 :=
    tendsto_nhds_unique hinv_lim tendsto_const_nhds
  have hsum_pos : 0 < ∑ j ∈ Finset.range k, knacciInvariantWeight k j * φ ^ j := by
    refine Finset.sum_pos (fun j _ => mul_pos (knacciInvariantWeight_pos hk j)
      (pow_pos hφ_pos j)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hc_pos : 0 < c := by
    by_contra hle
    push Not at hle
    have : c * ∑ j ∈ Finset.range k, knacciInvariantWeight k j * φ ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hsum_pos)
    linarith
  refine ⟨c, hc_pos, ?_⟩
  have hdiv : (fun n : ℕ => (knacci k n : ℝ) / (c * φ ^ n)) =
      fun n : ℕ => ((knacci k n : ℝ) / φ ^ n) / c := by
    ext n; rw [div_div, mul_comm c]
  rw [hdiv, ← div_self (ne_of_gt hc_pos)]
  exact hR_lim.div_const c

/-! ### 4. Lemma 2.8: Solution to $a_{n+k} = a_n + \dots + a_{n+k-1} + 1$ -/

/-- **Lemma 2.8**: The sequence
$a_i = \sum_{j=0}^i F_k(k - 1 + j)$ solving $a_{n+k} = a_n + \dots + a_{n+k-1} + 1$ with
initial conditions $(a_0, a_1, \dots, a_{k-1}) = (1, 2, 4, \dots, 2^{k-1})$. -/
def knacciPlusOneSeq (k : ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (i + 1), knacci k (k - 1 + j)

theorem knacciPlusOneSeq_def (k i : ℕ) :
    knacciPlusOneSeq k i = ∑ j ∈ Finset.range (i + 1), knacci k (k - 1 + j) := by rfl

@[simp]
theorem knacciPlusOneSeq_zero (k : ℕ) : knacciPlusOneSeq k 0 = 1 := by
  simp [knacciPlusOneSeq]

theorem knacciPlusOneSeq_succ {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    knacciPlusOneSeq k (i + 1) = knacciPlusOneSeq k i + knacci k (k + i) := by
  rw [knacciPlusOneSeq_def, Finset.sum_range_succ, ← knacciPlusOneSeq_def]
  congr 2
  omega

/-- Initial conditions of Lemma 2.8: for $0 \le i < k$, $a_i = 2^i$. -/
theorem knacciPlusOneSeq_of_lt {k : ℕ} (hk : 2 ≤ k) {i : ℕ} (hi : i < k) :
    knacciPlusOneSeq k i = 2 ^ i := by
  induction i with
  | zero => simp
  | succ m ih =>
    rw [knacciPlusOneSeq_succ hk, ih (by omega)]
    have h := knacci_add_sub_one_eq_two_pow hk (m + 1) (by omega) hi
    rw [show k - 1 + (m + 1) = k + m by omega, Nat.add_sub_cancel] at h
    rw [h]
    ring

/-- Recurrence of Lemma 2.8: for $k \ge 2$ and all $n \in \mathbb{N}$,
$a_{n+k} = \left(\sum_{j=0}^{k-1} a_{n+j}\right) + 1$. -/
theorem knacciPlusOneSeq_add {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    knacciPlusOneSeq k (n + k) = (∑ j ∈ Finset.range k, knacciPlusOneSeq k (n + j)) + 1 := by
  induction n with
  | zero =>
    simp only [zero_add]
    have hsum : ∑ j ∈ Finset.range k, knacciPlusOneSeq k j = 2 ^ k - 1 := by
      have h1 : ∑ j ∈ Finset.range k, knacciPlusOneSeq k j =
          ∑ j ∈ Finset.range k, 2 ^ j :=
        Finset.sum_congr rfl fun j hj => knacciPlusOneSeq_of_lt hk (Finset.mem_range.mp hj)
      rw [h1, Nat.geomSum_eq (by decide), Nat.div_one]
    have hk_eq : knacciPlusOneSeq k k = knacciPlusOneSeq k (k - 1) + knacci k (2 * k - 1) := by
      have h1 := knacciPlusOneSeq_succ hk (k - 1)
      rw [Nat.sub_add_cancel (by omega)] at h1
      rw [h1]
      congr 2
      omega
    have hfn : knacci k (2 * k - 1) = knacciPlusOneSeq k (k - 1) := by
      rw [show 2 * k - 1 = (k - 1) + k by omega, knacci_add hk (k - 1),
        knacciPlusOneSeq_def, show k - 1 + 1 = k by omega]
    rw [hk_eq, hfn, knacciPlusOneSeq_of_lt hk (by omega), hsum]
    have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    omega
  | succ m ih =>
    have h1 : knacciPlusOneSeq k (m + 1 + k) =
        knacciPlusOneSeq k (m + k) + knacci k (m + 2 * k) := by
      rw [show m + 1 + k = (m + k) + 1 by omega, knacciPlusOneSeq_succ hk]
      congr 2
      omega
    have h2 : ∑ j ∈ Finset.range k, knacciPlusOneSeq k (m + 1 + j) =
        (∑ j ∈ Finset.range k, knacciPlusOneSeq k (m + j)) + knacci k (m + 2 * k) := by
      have hstep : ∀ j, knacciPlusOneSeq k (m + 1 + j) =
          knacciPlusOneSeq k (m + j) + knacci k (m + j + k) := by
        intro j
        rw [show m + 1 + j = (m + j) + 1 by omega, knacciPlusOneSeq_succ hk]
        congr 2
        omega
      simp_rw [hstep, Finset.sum_add_distrib]
      congr 1
      rw [show m + 2 * k = (m + k) + k by omega, knacci_add hk (m + k)]
      refine Finset.sum_congr rfl fun j _ => by congr 1; omega
    omega

/-- **Lemma 2.8 (`\label{knacciplusone}`, uniqueness)**: Any sequence
$a : \mathbb{N} \to \mathbb{N}$ satisfying $a_i = 2^i$ for $0 \le i < k$ and
$a_{n+k} = \left(\sum_{j=0}^{k-1} a_{n+j}\right) + 1$ for all $n \in \mathbb{N}$ is equal to
$a_i = \sum_{j=0}^i F_k(k - 1 + j)$. -/
theorem eq_knacciPlusOneSeq_of_rec {k : ℕ} (hk : 2 ≤ k) {a : ℕ → ℕ}
    (hinit : ∀ i < k, a i = 2 ^ i)
    (hrec : ∀ n : ℕ, a (n + k) = (∑ j ∈ Finset.range k, a (n + j)) + 1) :
    ∀ i : ℕ, a i = knacciPlusOneSeq k i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : m < k
    · rw [hinit m hlt, knacciPlusOneSeq_of_lt hk hlt]
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + k := ⟨m - k, by omega⟩
      rw [hrec n, knacciPlusOneSeq_add hk n]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < k := Finset.mem_range.mp hj
      exact ih (n + j) (by omega)

/-- Exact linear combination identity for $(k - 1) a_i$ in terms of $k$ consecutive $k$-nacci
numbers: $(k - 1) a_i + 1 = F_k(i + k) + \sum_{s=0}^{k-2} (s + 1) F_k(i + 1 + s)$. -/
theorem mul_knacciPlusOneSeq_add_one {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    (k - 1) * knacciPlusOneSeq k i + 1 =
      knacci k (i + k) + ∑ s ∈ Finset.range (k - 1), (s + 1) * knacci k (i + 1 + s) := by
  induction i with
  | zero =>
    simp only [knacciPlusOneSeq_zero, mul_one, zero_add]
    rw [knacci_self hk]
    obtain ⟨t, ht⟩ : ∃ t, k - 1 = t + 1 := ⟨k - 2, by omega⟩
    rw [ht, Finset.sum_range_succ]
    have hzero : ∑ x ∈ Finset.range t, (x + 1) * knacci k (1 + x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx' : x < t := Finset.mem_range.mp hx
      rw [knacci_of_lt (by omega), mul_zero]
    rw [hzero, zero_add, show 1 + t = k - 1 by omega, knacci_sub_one, mul_one, ← ht]
    omega
  | succ m ih =>
    rw [knacciPlusOneSeq_succ hk, mul_add, add_right_comm, ih]
    have hrec : knacci k (m + 1 + k) = ∑ s ∈ Finset.range k, knacci k (m + 1 + s) := by
      simpa [add_assoc] using knacci_add hk (m + 1)
    obtain ⟨t, ht⟩ : ∃ t, k - 1 = t + 1 := ⟨k - 2, by omega⟩
    have hsum1 : ∑ s ∈ Finset.range (k - 1), (s + 1) * knacci k (m + 1 + 1 + s) =
        (∑ s ∈ Finset.range t, (s + 1) * knacci k (m + 1 + (s + 1))) +
          (k - 1) * knacci k (m + k) := by
      rw [ht, Finset.sum_range_succ, ← ht]
      congr 1
      · refine Finset.sum_congr rfl fun s _ => by congr 2; omega
      · congr 2; omega
    have hsum2 : ∑ s ∈ Finset.range (k - 1), (s + 1) * knacci k (m + 1 + s) =
        knacci k (m + 1) + ∑ s ∈ Finset.range t, (s + 2) * knacci k (m + 1 + (s + 1)) := by
      rw [ht, Finset.sum_range_succ']
      simp only [zero_add, one_mul]
      rw [add_comm]
    have hrec' : knacci k (m + 1 + k) =
        knacci k (m + 1) + (∑ s ∈ Finset.range t, knacci k (m + 1 + (s + 1))) +
          knacci k (m + k) := by
      have hk_range : Finset.range k = Finset.range (t + 1 + 1) := by congr 1; omega
      rw [hrec, hk_range, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [add_zero]
      have h1 : m + 1 + (t + 1) = m + k := by omega
      rw [add_comm (∑ i ∈ Finset.range t, _), h1]
    have hcomb :
        (∑ s ∈ Finset.range t, knacci k (m + 1 + (s + 1))) +
          (∑ s ∈ Finset.range t, (s + 1) * knacci k (m + 1 + (s + 1))) =
        ∑ s ∈ Finset.range t, (s + 2) * knacci k (m + 1 + (s + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [show k + m = m + k by omega, hrec', hsum1, hsum2]
    linarith

private lemma weighted_geom_sum_identity (φ : ℝ) (n : ℕ) :
    (φ - 1) * ∑ s ∈ Finset.range (n + 1), ((s : ℝ) + 1) * φ ^ (s + 1) =
      ((n + 1 : ℕ) : ℝ) * φ ^ (n + 2) - ∑ s ∈ Finset.range (n + 1), φ ^ (s + 1) := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.cast_zero, one_mul, pow_one, Nat.cast_one]
    ring
  | succ m ih =>
    conv_lhs => rw [Finset.sum_range_succ, mul_add, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    push_cast
    rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ, show m + 1 + 1 = m + 2 by omega]
    ring

/-- Polynomial evaluation identity:
$(\phi_k - 1)\left(\phi_k + \sum_{s=0}^{k-2} (s + 1)\phi_k^{s + 2 - k}\right) = (k - 1)\phi_k$. -/
private lemma knacciConstant_weighted_sum_identity {k : ℕ} (hk : 2 ≤ k) :
    let φ := knacciConstant k
    (φ - 1) * (φ + ∑ s ∈ Finset.range (k - 1), ((s : ℝ) + 1) * (φ⁻¹) ^ (k - 2 - s)) =
      ((k - 1 : ℕ) : ℝ) * φ := by
  intro φ
  have hpos : 0 < φ := knacciConstant_pos hk
  have hne : φ ≠ 0 := ne_of_gt hpos
  have hpow_ne : φ ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hne
  apply mul_right_cancel₀ hpow_ne
  rw [mul_assoc]
  have hterm : (φ + ∑ s ∈ Finset.range (k - 1), ((s : ℝ) + 1) * (φ⁻¹) ^ (k - 2 - s)) *
      φ ^ (k - 1) =
      φ ^ k + ∑ s ∈ Finset.range (k - 1), ((s : ℝ) + 1) * φ ^ (s + 1) := by
    rw [add_mul, Finset.sum_mul]
    congr 1
    · rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hs' : s < k - 1 := Finset.mem_range.mp hs
      rw [mul_assoc]
      congr 1
      have hsplit : k - 1 = (k - 2 - s) + (s + 1) := by omega
      rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]
  rw [hterm]
  obtain ⟨t, ht⟩ : ∃ t, k - 1 = t + 1 := ⟨k - 2, by omega⟩
  have hdiff :
      (φ - 1) * (∑ s ∈ Finset.range (k - 1), ((s : ℝ) + 1) * φ ^ (s + 1)) =
        ((k - 1 : ℕ) : ℝ) * φ ^ k - ∑ s ∈ Finset.range (k - 1), φ ^ (s + 1) := by
    have h1 := weighted_geom_sum_identity φ t
    rwa [← ht, show t + 2 = k by omega] at h1
  have hsum_pow : φ ^ k = 1 + ∑ s ∈ Finset.range (k - 1), φ ^ (s + 1) := by
    have h1 := knacciConstant_pow_eq_sum hk
    have hr : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
    rw [hr, Finset.sum_range_succ', pow_zero, add_comm] at h1
    exact h1
  have hfk : φ * φ ^ (k - 1) = φ ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hpol : φ * φ ^ k - 2 * φ ^ k + 1 = 0 := by
    have h := knacciConstant_mul_sub_two_add_one hk
    rw [pow_succ'] at h
    exact h
  rw [mul_add, hdiff, mul_assoc ((k - 1 : ℕ) : ℝ), hfk]
  linarith

/-- Asymptotics of $a_i = \sum_{j=0}^i F_k(k - 1 + j)$ from Corollary 2.7:
if $\lim_{n \to \infty} \frac{F_k(n)}{c \phi_k^n} = 1$, then
$\lim_{i \to \infty} \frac{a_i}{c \phi_k^{i + k - 1}} = \frac{\phi_k}{\phi_k - 1}$. -/
theorem tendsto_knacciPlusOneSeq_div_pow {k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc : 0 < c)
    (hlim : Tendsto (fun n : ℕ => (knacci k n : ℝ) / (c * knacciConstant k ^ n)) atTop (𝓝 1)) :
    Tendsto (fun i : ℕ => (knacciPlusOneSeq k i : ℝ) / (c * knacciConstant k ^ (i + k - 1)))
      atTop (𝓝 (knacciConstant k / (knacciConstant k - 1))) := by
  set φ := knacciConstant k
  have hφ_pos : 0 < φ := knacciConstant_pos hk
  have hφ_gt1 : 1 < φ := one_lt_knacciConstant hk
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  have hmul_lim :
      Tendsto (fun i : ℕ =>
        (((k - 1) * knacciPlusOneSeq k i + 1 : ℕ) : ℝ) / (c * φ ^ (i + k - 1))) atTop
        (𝓝 (φ + ∑ s ∈ Finset.range (k - 1), ((s : ℝ) + 1) * (φ⁻¹) ^ (k - 2 - s))) := by
    have hEq : (fun i : ℕ =>
        (((k - 1) * knacciPlusOneSeq k i + 1 : ℕ) : ℝ) / (c * φ ^ (i + k - 1))) =
        fun i : ℕ =>
          ((knacci k (i + k) : ℝ) / (c * φ ^ (i + k))) * φ +
            ∑ s ∈ Finset.range (k - 1),
              (((s : ℝ) + 1) * (φ⁻¹) ^ (k - 2 - s)) *
                ((knacci k (i + 1 + s) : ℝ) / (c * φ ^ (i + 1 + s))) := by
      ext i
      rw [mul_knacciPlusOneSeq_add_one hk i]
      push_cast
      rw [add_div, Finset.sum_div]
      congr 1
      · have hpow : φ ^ (i + k) = φ ^ (i + k - 1) * φ := by
          rw [← pow_succ, show i + k - 1 + 1 = i + k by omega]
        rw [hpow, ← mul_assoc, div_mul_eq_mul_div,
          mul_div_mul_right _ _ (ne_of_gt hφ_pos)]
      · refine Finset.sum_congr rfl fun s hs => ?_
        have hs' : s < k - 1 := Finset.mem_range.mp hs
        have hpow : φ ^ (i + k - 1) = φ ^ (i + 1 + s) * φ ^ (k - 2 - s) := by
          rw [← pow_add]
          congr 1; omega
        have hinv : (φ⁻¹) ^ (k - 2 - s) = (φ ^ (k - 2 - s))⁻¹ := inv_pow φ _
        rw [hpow, hinv]
        have hne1 : c * φ ^ (i + 1 + s) ≠ 0 := by positivity
        have hne2 : φ ^ (k - 2 - s) ≠ 0 := by positivity
        field_simp
    rw [hEq]
    refine Tendsto.add ?_ ?_
    · simpa using (hlim.comp (tendsto_add_atTop_nat k)).mul_const φ
    · refine tendsto_sum_finset (Finset.range (k - 1)) fun s _ => ?_
      have hs := (hlim.comp (tendsto_add_atTop_nat (1 + s))).const_mul
        (((s : ℝ) + 1) * (φ⁻¹) ^ (k - 2 - s))
      simpa [add_assoc] using hs
  have hone_lim :
      Tendsto (fun i : ℕ => (1 : ℝ) / (c * φ ^ (i + k - 1))) atTop (𝓝 0) := by
    have h1 : (fun i : ℕ => (1 : ℝ) / (c * φ ^ (i + k - 1))) =
        fun i : ℕ => (c⁻¹ * (φ⁻¹) ^ (k - 1)) * (φ⁻¹) ^ i := by
      ext i
      rw [show i + k - 1 = (k - 1) + i by omega, pow_add, one_div, mul_inv, mul_inv,
        ← inv_pow, ← inv_pow]
      ring
    rw [h1]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hφ_gt1)).const_mul (c⁻¹ * (φ⁻¹) ^ (k - 1))
  have hsub := hmul_lim.sub hone_lim
  have hsub_eq :
      (fun i : ℕ =>
        (((k - 1) * knacciPlusOneSeq k i + 1 : ℕ) : ℝ) / (c * φ ^ (i + k - 1)) -
          (1 : ℝ) / (c * φ ^ (i + k - 1))) =
      fun i : ℕ => (((k - 1 : ℕ) : ℝ) * (knacciPlusOneSeq k i : ℝ)) / (c * φ ^ (i + k - 1)) := by
    ext i
    push_cast
    ring
  rw [hsub_eq, sub_zero] at hsub
  have hdiv := hsub.div_const ((k - 1 : ℕ) : ℝ)
  have hdiv_eq :
      (fun i : ℕ =>
        ((((k - 1 : ℕ) : ℝ) * (knacciPlusOneSeq k i : ℝ)) / (c * φ ^ (i + k - 1))) /
          ((k - 1 : ℕ) : ℝ)) =
      fun i : ℕ => (knacciPlusOneSeq k i : ℝ) / (c * φ ^ (i + k - 1)) := by
    ext i
    rw [div_right_comm, mul_div_cancel_left₀ _ (ne_of_gt hkm1_pos)]
  have htarget_eq :
      (φ + ∑ s ∈ Finset.range (k - 1), ((s : ℝ) + 1) * (φ⁻¹) ^ (k - 2 - s)) /
        ((k - 1 : ℕ) : ℝ) = φ / (φ - 1) := by
    have hid := knacciConstant_weighted_sum_identity hk
    have hsub_ne : φ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hφ_gt1)
    have hkm1_ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hkm1_pos
    rw [div_eq_div_iff hkm1_ne hsub_ne]
    linarith
  rwa [hdiv_eq, htarget_eq] at hdiv

end Papers.arxiv_2408_08856
