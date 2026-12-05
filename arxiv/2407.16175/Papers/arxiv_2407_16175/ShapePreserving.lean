module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamshid Saeidian, Bahareh Nouri, "A new
   Representation of $\alpha$-Bernstein Operators", arXiv:2407.16175 (v1),
   https://arxiv.org/abs/2407.16175v1. Original paper copyright (c) 2024 Jamshid Saeidian,
   Bahareh Nouri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16175.RecursiveBasis
public import Mathlib.Analysis.Convex.Deriv

/-!
# Shape-Preserving Properties of $\alpha$-Bernstein Operators

Formalization of Section 4 (Subsections 4.1 and 4.2) of Saeidian and Nouri (`arXiv:2407.16175v1`),
establishing Abel-summation characterization of monotonicity-preserving systems, monotonicity
preservation of the recursive $\alpha$-Bernstein polynomials and operators for $\alpha \in [0, 1]$
(with sharpness outside $[-1, 1]$), and convexity preservation of the recursive $\alpha$-Bernstein
polynomials and operators for $\alpha \in [0, 1]$ (with sharpness for $\alpha < 0$).

## Main declarations
- `IsMonotonicityPreservingOn`, `tailBasisSum`, `abel_summation_tailBasisSum`,
  `isMonotonicityPreservingOn_iff_tailBasisSum`.
- `alphaRecBasis_isMonotonicityPreservingOn`, `alphaBernstein_isMonotonicityPreservingOn`,
  `not_isMonotonicityPreservingOn_alphaRecBasis_of_one_lt`,
  `not_isMonotonicityPreservingOn_alphaRecBasis_of_lt_neg_one`.
- `alphaBernsteinOperator_monotoneOn`.
- `IsConvexData`, `isConvexData_iff_diff_monotoneOn`, `alphaRecBasis_linearComb_convexOn`,
  `convexOn_grid_isConvexData`, `alphaBernsteinOperator_convexOn`,
  `not_alphaBernsteinOperator_convexOn_of_lt_zero`,
  `exists_nontrivial_alphaBernsteinOperator_shape_witness`.

## Source correspondence
- `EtaBasis19112023.tex` (`arXiv:2407.16175v1`):
  Definition 3, Proposition 1 (`\label{pro1}`, Carnicer–García-Esnaola–Peña 1996 Prop. 2.3),
  Proposition 2 (`\label{pro3.2}`, Eqs. `\label{11}`–`\label{12}`), Theorem 5, Theorem 6.

## Formalization Notes
None in Subsections 4.1–4.2.
-/

public section

namespace Papers.arxiv_2407_16175

noncomputable section

section MonotonicityPreservation

/-- **Definition 3**: A system of functions $\{h_0, \dots, h_n\}$ is monotonicity preserving on
`S` if for every monotone sequence $\nu_0 \le \nu_1 \le \dots \le \nu_n$, the linear combination
$\sum_{i=0}^n \nu_i h_i$ is monotone on `S`. -/
@[expose] def IsMonotonicityPreservingOn (n : ℕ) (h : ℕ → ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ν : ℕ → ℝ, MonotoneOn ν (Finset.range (n + 1)) →
    MonotoneOn (fun z ↦ ∑ i ∈ Finset.range (n + 1), ν i * h i z) S

/-- Definitional equation for `IsMonotonicityPreservingOn`. -/
lemma isMonotonicityPreservingOn_def (n : ℕ) (h : ℕ → ℝ → ℝ) (S : Set ℝ) :
    IsMonotonicityPreservingOn n h S ↔
      ∀ ν : ℕ → ℝ, MonotoneOn ν (Finset.range (n + 1)) →
        MonotoneOn (fun z ↦ ∑ i ∈ Finset.range (n + 1), ν i * h i z) S :=
  Iff.rfl

/-- Tail partial sums $k_i(z) = \sum_{j=i}^n h_j(z)$ for `0 ≤ i ≤ n` (Proposition 1). -/
@[expose] def tailBasisSum (n : ℕ) (h : ℕ → ℝ → ℝ) (i : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc i n, h j z

/-- Definitional equation for `tailBasisSum`. -/
lemma tailBasisSum_def (n : ℕ) (h : ℕ → ℝ → ℝ) (i : ℕ) (z : ℝ) :
    tailBasisSum n h i z = ∑ j ∈ Finset.Icc i n, h j z := rfl

private lemma tailBasisSum_zero_eq_sum_range (n : ℕ) (h : ℕ → ℝ → ℝ) (z : ℝ) :
    tailBasisSum n h 0 z = ∑ j ∈ Finset.range (n + 1), h j z := by
  rw [tailBasisSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_Icc, Finset.mem_range]
  omega

private lemma tailBasisSum_of_lt {n i : ℕ} (hi : n < i) (h : ℕ → ℝ → ℝ) (z : ℝ) :
    tailBasisSum n h i z = 0 := by
  rw [tailBasisSum_def, Finset.Icc_eq_empty_of_lt hi, Finset.sum_empty]

private lemma tailBasisSum_succ_of_le (n : ℕ) (h : ℕ → ℝ → ℝ) {i : ℕ} (hi : i ≤ n + 1) (z : ℝ) :
    tailBasisSum (n + 1) h i z = tailBasisSum n h i z + h (n + 1) z := by
  rw [tailBasisSum_def, tailBasisSum_def, Finset.sum_Icc_succ_top hi]

private lemma sum_Icc_diff_telescoping (n : ℕ) (ν : ℕ → ℝ) :
    ν 0 + ∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1)) = ν n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
    linarith

/-- Abel summation formula expressing $\sum_{j=0}^n \nu_j h_j(z)$ in terms of the tail sums
$k_i(z) = \sum_{j=i}^n h_j(z)$ (Proposition 1). -/
theorem abel_summation_tailBasisSum (n : ℕ) (h : ℕ → ℝ → ℝ) (ν : ℕ → ℝ) (z : ℝ) :
    ∑ j ∈ Finset.range (n + 1), ν j * h j z =
      ν 0 * tailBasisSum n h 0 z +
        ∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1)) * tailBasisSum n h i z := by
  induction n with
  | zero =>
    simp [tailBasisSum_def]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, tailBasisSum_succ_of_le n h (Nat.zero_le (n + 1)) z,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Nat.add_sub_cancel,
      tailBasisSum_def (n + 1) h (n + 1) z, Finset.Icc_self, Finset.sum_singleton]
    have hsplit :
        (∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1)) * tailBasisSum (n + 1) h i z) =
          (∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1)) * tailBasisSum n h i z) +
            (∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1))) * h (n + 1) z := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i ≤ n + 1 := by
        have := (Finset.mem_Icc.mp hi).2
        omega
      rw [tailBasisSum_succ_of_le n h hin z]
      ring
    rw [hsplit]
    have htel := sum_Icc_diff_telescoping n ν
    calc
      (ν 0 * tailBasisSum n h 0 z +
          ∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1)) * tailBasisSum n h i z) +
        ν (n + 1) * h (n + 1) z
        = ν 0 * tailBasisSum n h 0 z +
            ∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1)) * tailBasisSum n h i z +
            ((ν 0 + ∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1))) + (ν (n + 1) - ν n)) *
              h (n + 1) z := by
          rw [htel]
          ring
      _ = ν 0 * (tailBasisSum n h 0 z + h (n + 1) z) +
            ((∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1)) * tailBasisSum n h i z) +
              (∑ i ∈ Finset.Icc 1 n, (ν i - ν (i - 1))) * h (n + 1) z +
              (ν (n + 1) - ν n) * h (n + 1) z) := by
          ring

/-- **Proposition 1** (`\label{pro1}`, Carnicer–García-Esnaola–Peña 1996, Proposition 2.3):
A system $\{h_0, \dots, h_n\}$ is monotonicity preserving on `S` if and only if
$k_0 = \sum_{j=0}^n h_j$ is constant on `S` and $k_i = \sum_{j=i}^n h_j$ is monotone on `S`
for every $1 \le i \le n$. -/
theorem isMonotonicityPreservingOn_iff_tailBasisSum (n : ℕ) (h : ℕ → ℝ → ℝ) (S : Set ℝ) :
    IsMonotonicityPreservingOn n h S ↔
      (∃ c : ℝ, ∀ z ∈ S, tailBasisSum n h 0 z = c) ∧
        ∀ i ∈ Finset.Icc 1 n, MonotoneOn (tailBasisSum n h i) S := by
  constructor
  · intro hmp
    refine ⟨?_, ?_⟩
    · have hmono1 : MonotoneOn (tailBasisSum n h 0) S := by
        have h1 : MonotoneOn (fun _ : ℕ ↦ (1 : ℝ)) (Finset.range (n + 1)) := fun _ _ _ _ _ ↦ le_rfl
        have hsum1 :
            (fun z ↦ ∑ j ∈ Finset.range (n + 1), (1 : ℝ) * h j z) = tailBasisSum n h 0 := by
          ext z; simp [tailBasisSum_zero_eq_sum_range]
        rw [← hsum1]
        exact hmp (fun _ ↦ 1) h1
      have hmono2 : MonotoneOn (fun z ↦ -tailBasisSum n h 0 z) S := by
        have h2 : MonotoneOn (fun _ : ℕ ↦ (-1 : ℝ)) (Finset.range (n + 1)) :=
          fun _ _ _ _ _ ↦ le_rfl
        have hsum2 :
            (fun z ↦ ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) * h j z) =
              fun z ↦ -tailBasisSum n h 0 z := by
          ext z; simp [tailBasisSum_zero_eq_sum_range]
        rw [← hsum2]
        exact hmp (fun _ ↦ -1) h2
      rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
      · exact ⟨0, by simp⟩
      · refine ⟨tailBasisSum n h 0 z₀, fun z hz ↦ ?_⟩
        rcases le_total z z₀ with hle | hge
        · have hle1 := hmono1 hz hz₀ hle
          have hle2 := hmono2 hz hz₀ hle
          linarith
        · have hle1 := hmono1 hz₀ hz hge
          have hle2 := hmono2 hz₀ hz hge
          linarith
    · intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
      let ν : ℕ → ℝ := fun j ↦ if i ≤ j then 1 else 0
      have hν : MonotoneOn ν (Finset.range (n + 1)) := by
        intro a _ b _ hab
        dsimp [ν]
        split_ifs with ha hb hb
        · exact le_rfl
        · omega
        · exact zero_le_one
        · exact le_rfl
      have hsum : (fun z ↦ ∑ j ∈ Finset.range (n + 1), ν j * h j z) = tailBasisSum n h i := by
        ext z
        rw [tailBasisSum_def]
        have hrange : Finset.range (n + 1) = Finset.Icc 0 n := by
          ext j; simp only [Finset.mem_range, Finset.mem_Icc]; omega
        rw [hrange]
        have hite :
            ∑ j ∈ Finset.Icc 0 n, ν j * h j z =
              ∑ j ∈ Finset.Icc 0 n, if i ≤ j then h j z else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [ν]
          split_ifs <;> ring
        rw [hite, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        omega
      rw [← hsum]
      exact hmp ν hν
  · rintro ⟨⟨c, hc⟩, hk⟩ ν hν x hx y hy hxy
    dsimp only
    rw [abel_summation_tailBasisSum n h ν x, abel_summation_tailBasisSum n h ν y, hc x hx, hc y hy]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
    have hdiff : 0 ≤ ν i - ν (i - 1) := by
      have hm1 : i - 1 ∈ (Finset.range (n + 1) : Set ℕ) := by
        simp only [Finset.coe_range, Set.mem_Iio]; omega
      have hm2 : i ∈ (Finset.range (n + 1) : Set ℕ) := by
        simp only [Finset.coe_range, Set.mem_Iio]; omega
      exact sub_nonneg.mpr (hν hm1 hm2 (by omega))
    exact mul_le_mul_of_nonneg_left (hk i hi hx hy hxy) hdiff

private lemma differentiable_alphaRecBasis (α : ℝ) (n i : ℕ) :
    Differentiable ℝ (alphaRecBasis α n i) := by
  have hquad : Differentiable ℝ (fun z : ℝ ↦ z ^ 2 - z) := by
    have hmul : Differentiable ℝ (fun z : ℝ ↦ z * z - z) :=
      (differentiable_id.mul differentiable_id).sub differentiable_id
    convert hmul using 1
    ext z; ring
  induction n generalizing i with
  | zero =>
    have : alphaRecBasis α 0 i = fun _ ↦ 0 := rfl
    rw [this]; exact differentiable_const 0
  | succ n ih =>
    rcases n with _ | _ | m
    · have : alphaRecBasis α 1 i = fun _ ↦ 0 := rfl
      rw [this]; exact differentiable_const 0
    · rcases i with _ | _ | _ | k
      · have : alphaRecBasis α 2 0 = fun z ↦ 1 - z + α * (z ^ 2 - z) := by
          ext z; exact alphaStartingBasis_zero α z
        rw [this]
        exact ((differentiable_const 1).sub differentiable_id).add
          ((differentiable_const α).mul hquad)
      · have : alphaRecBasis α 2 1 = fun z ↦ -2 * α * (z ^ 2 - z) := by
          ext z; exact alphaStartingBasis_one α z
        rw [this]
        exact (differentiable_const (-2 * α)).mul hquad
      · have : alphaRecBasis α 2 2 = fun z ↦ z + α * (z ^ 2 - z) := by
          ext z; exact alphaStartingBasis_two α z
        rw [this]
        exact differentiable_id.add ((differentiable_const α).mul hquad)
      · have : alphaRecBasis α 2 (k + 3) = fun _ ↦ 0 := rfl
        rw [this]; exact differentiable_const 0
    · rcases i with _ | j
      · have : alphaRecBasis α (m + 3) 0 = fun z ↦ (1 - z) * alphaRecBasis α (m + 2) 0 z := rfl
        rw [this]
        exact ((differentiable_const 1).sub differentiable_id).mul (ih 0)
      · have : alphaRecBasis α (m + 3) (j + 1) =
            fun z ↦ (1 - z) * alphaRecBasis α (m + 2) (j + 1) z +
              z * alphaRecBasis α (m + 2) j z := rfl
        rw [this]
        exact (((differentiable_const 1).sub differentiable_id).mul (ih (j + 1))).add
          (differentiable_id.mul (ih j))

private lemma differentiable_tailBasisSum_alphaRecBasis (α : ℝ) (n i : ℕ) :
    Differentiable ℝ (tailBasisSum n (alphaRecBasis α n) i) := by
  have : tailBasisSum n (alphaRecBasis α n) i =
      fun z ↦ ∑ j ∈ Finset.Icc i n, alphaRecBasis α n j z := rfl
  rw [this]
  exact Differentiable.fun_sum fun j _ ↦ differentiable_alphaRecBasis α n j

private lemma deriv_alphaRecBasis_add_three_succ (α : ℝ) (n i : ℕ) (z : ℝ) :
    deriv (alphaRecBasis α (n + 3) (i + 1)) z =
      -alphaRecBasis α (n + 2) (i + 1) z +
        (1 - z) * deriv (alphaRecBasis α (n + 2) (i + 1)) z +
        alphaRecBasis α (n + 2) i z + z * deriv (alphaRecBasis α (n + 2) i) z := by
  have hfn : alphaRecBasis α (n + 3) (i + 1) =
      fun t ↦ (1 - t) * alphaRecBasis α (n + 2) (i + 1) t + t * alphaRecBasis α (n + 2) i t := rfl
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := (hasDerivAt_id z).const_sub 1
  have h2 : HasDerivAt (alphaRecBasis α (n + 2) (i + 1))
      (deriv (alphaRecBasis α (n + 2) (i + 1)) z) z :=
    (differentiable_alphaRecBasis α (n + 2) (i + 1) z).hasDerivAt
  have h3 : HasDerivAt (alphaRecBasis α (n + 2) i)
      (deriv (alphaRecBasis α (n + 2) i) z) z :=
    (differentiable_alphaRecBasis α (n + 2) i z).hasDerivAt
  have hsum : HasDerivAt
      (fun t ↦ (1 - t) * alphaRecBasis α (n + 2) (i + 1) t + t * alphaRecBasis α (n + 2) i t)
      ((-1) * alphaRecBasis α (n + 2) (i + 1) z +
        (1 - z) * deriv (alphaRecBasis α (n + 2) (i + 1)) z +
        (1 * alphaRecBasis α (n + 2) i z + z * deriv (alphaRecBasis α (n + 2) i) z)) z :=
    (h1.mul h2).add ((hasDerivAt_id z).mul h3)
  rw [hfn, hsum.deriv]
  ring

private lemma deriv_alphaRecBasis_add_three_zero (α : ℝ) (n : ℕ) (z : ℝ) :
    deriv (alphaRecBasis α (n + 3) 0) z =
      -alphaRecBasis α (n + 2) 0 z + (1 - z) * deriv (alphaRecBasis α (n + 2) 0) z := by
  have hfn : alphaRecBasis α (n + 3) 0 = fun t ↦ (1 - t) * alphaRecBasis α (n + 2) 0 t := rfl
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) z := (hasDerivAt_id z).const_sub 1
  have h2 : HasDerivAt (alphaRecBasis α (n + 2) 0)
      (deriv (alphaRecBasis α (n + 2) 0) z) z :=
    (differentiable_alphaRecBasis α (n + 2) 0 z).hasDerivAt
  have hmul : HasDerivAt (fun t ↦ (1 - t) * alphaRecBasis α (n + 2) 0 t)
      ((-1) * alphaRecBasis α (n + 2) 0 z + (1 - z) * deriv (alphaRecBasis α (n + 2) 0) z) z :=
    h1.mul h2
  rw [hfn, hmul.deriv]
  ring

private lemma deriv_tailBasisSum_eq_sum_deriv (α : ℝ) (n i : ℕ) (z : ℝ) :
    deriv (tailBasisSum n (alphaRecBasis α n) i) z =
      ∑ j ∈ Finset.Icc i n, deriv (alphaRecBasis α n j) z := by
  have hfn : tailBasisSum n (alphaRecBasis α n) i =
      fun t ↦ ∑ j ∈ Finset.Icc i n, alphaRecBasis α n j t := rfl
  rw [hfn, deriv_fun_sum fun j _ ↦ differentiable_alphaRecBasis α n j z]

private lemma sum_Icc_shift_down {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc a b, f (j - 1) = ∑ r ∈ Finset.Icc (a - 1) (b - 1), f r := by
  have himg : Finset.Icc a b = (Finset.Icc (a - 1) (b - 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨hax, hxb⟩
      exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨r, ⟨har, hrb⟩, rfl⟩
      omega
  rw [himg, Finset.sum_image (fun x _ y _ h ↦ Nat.add_right_cancel h)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

/-- Derivative recurrence Eq. `\label{11}` for the tail sums of $\alpha$-Bernstein polynomials. -/
private theorem deriv_tailBasisSum_alphaRecBasis_add_three (α : ℝ) (n i : ℕ) (hi1 : 1 ≤ i)
    (hin : i ≤ n + 3) (z : ℝ) :
    deriv (tailBasisSum (n + 3) (alphaRecBasis α (n + 3)) i) z =
      alphaRecBasis α (n + 2) (i - 1) z +
        (1 - z) * deriv (tailBasisSum (n + 2) (alphaRecBasis α (n + 2)) i) z +
        z * deriv (tailBasisSum (n + 2) (alphaRecBasis α (n + 2)) (i - 1)) z := by
  rw [deriv_tailBasisSum_eq_sum_deriv]
  have hterm :
      ∑ j ∈ Finset.Icc i (n + 3), deriv (alphaRecBasis α (n + 3) j) z =
        (-(∑ j ∈ Finset.Icc i (n + 3), alphaRecBasis α (n + 2) j z) +
          ∑ j ∈ Finset.Icc i (n + 3), alphaRecBasis α (n + 2) (j - 1) z) +
          (1 - z) * ∑ j ∈ Finset.Icc i (n + 3), deriv (alphaRecBasis α (n + 2) j) z +
          z * ∑ j ∈ Finset.Icc i (n + 3), deriv (alphaRecBasis α (n + 2) (j - 1)) z := by
    have hterm_j :
        ∀ j ∈ Finset.Icc i (n + 3),
          deriv (alphaRecBasis α (n + 3) j) z =
            -alphaRecBasis α (n + 2) j z +
              alphaRecBasis α (n + 2) (j - 1) z +
              (1 - z) * deriv (alphaRecBasis α (n + 2) j) z +
              z * deriv (alphaRecBasis α (n + 2) (j - 1)) z := by
      intro j hj
      have hj1 : 1 ≤ j := le_trans hi1 (Finset.mem_Icc.mp hj).1
      rcases j with _ | r
      · omega
      · rw [deriv_alphaRecBasis_add_three_succ, Nat.add_sub_cancel]
        ring
    rw [Finset.sum_congr rfl hterm_j, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hterm]
  have htop_zero : alphaRecBasis α (n + 2) (n + 3) = fun _ ↦ 0 := by
    ext t; exact alphaRecBasis_eq_zero_of_lt α (by omega) t
  have hsum1 :
      ∑ j ∈ Finset.Icc i (n + 3), alphaRecBasis α (n + 2) j z =
        ∑ j ∈ Finset.Icc i (n + 2), alphaRecBasis α (n + 2) j z := by
    rw [Finset.sum_Icc_succ_top hin, htop_zero]
    simp
  have hsum2 :
      ∑ j ∈ Finset.Icc i (n + 3), alphaRecBasis α (n + 2) (j - 1) z =
        alphaRecBasis α (n + 2) (i - 1) z +
          ∑ j ∈ Finset.Icc i (n + 2), alphaRecBasis α (n + 2) j z := by
    rw [sum_Icc_shift_down hi1 hin (fun r ↦ alphaRecBasis α (n + 2) r z),
      show n + 3 - 1 = n + 2 by omega]
    have hcons : Finset.Icc (i - 1) (n + 2) = insert (i - 1) (Finset.Icc i (n + 2)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : i - 1 ∉ Finset.Icc i (n + 2) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hcons, Finset.sum_insert hnotmem]
  have hdsum1 :
      ∑ j ∈ Finset.Icc i (n + 3), deriv (alphaRecBasis α (n + 2) j) z =
        deriv (tailBasisSum (n + 2) (alphaRecBasis α (n + 2)) i) z := by
    rw [Finset.sum_Icc_succ_top hin, htop_zero, deriv_const, add_zero,
      deriv_tailBasisSum_eq_sum_deriv]
  have hdsum2 :
      ∑ j ∈ Finset.Icc i (n + 3), deriv (alphaRecBasis α (n + 2) (j - 1)) z =
        deriv (tailBasisSum (n + 2) (alphaRecBasis α (n + 2)) (i - 1)) z := by
    rw [sum_Icc_shift_down hi1 hin (fun r ↦ deriv (alphaRecBasis α (n + 2) r) z),
      show n + 3 - 1 = n + 2 by omega, deriv_tailBasisSum_eq_sum_deriv]
  rw [hsum1, hsum2, hdsum1, hdsum2]
  ring

private lemma hasDerivAt_quad (z : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2 - t) (2 * z - 1) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * t) (1 * z + z * 1) z :=
    (hasDerivAt_id z).mul (hasDerivAt_id z)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z := by
    convert h1 using 1
    · ext t; ring
    · ring
  convert h2.sub (hasDerivAt_id z) using 1
  ext t; dsimp

private theorem deriv_tailBasisSum_alphaRecBasis_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (m i : ℕ) (_ : 1 ≤ i) (_ : i ≤ m + 2) {z : ℝ} (_ : 0 ≤ z) (_ : z ≤ 1),
      0 ≤ deriv (tailBasisSum (m + 2) (alphaRecBasis α (m + 2)) i) z
  | 0, i, hi1, hin, z, hz0, hz1 => by
    have hi_cases : i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl
    · have hk1 : tailBasisSum 2 (alphaRecBasis α 2) 1 = fun t ↦ t - α * (t ^ 2 - t) := by
        ext t
        rw [tailBasisSum_def]
        have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
        rw [hIcc, Finset.sum_pair (by decide), alphaRecBasis_two, alphaRecBasis_two,
          alphaStartingBasis_one, alphaStartingBasis_two]
        ring
      rw [hk1]
      have hd : HasDerivAt (fun t : ℝ ↦ t - α * (t ^ 2 - t)) (1 - α * (2 * z - 1)) z := by
        convert (hasDerivAt_id z).sub ((hasDerivAt_quad z).const_mul α) using 1
        ext t; dsimp
      rw [hd.deriv]
      nlinarith
    · have hk2 : tailBasisSum 2 (alphaRecBasis α 2) 2 = fun t ↦ t + α * (t ^ 2 - t) := by
        ext t
        rw [tailBasisSum_def, Finset.Icc_self, Finset.sum_singleton, alphaRecBasis_two,
          alphaStartingBasis_two]
      rw [hk2]
      have hd : HasDerivAt (fun t : ℝ ↦ t + α * (t ^ 2 - t)) (1 + α * (2 * z - 1)) z := by
        convert (hasDerivAt_id z).add ((hasDerivAt_quad z).const_mul α) using 1
        ext t; dsimp
      rw [hd.deriv]
      nlinarith
  | m + 1, i, hi1, hin, z, hz0, hz1 => by
    rw [deriv_tailBasisSum_alphaRecBasis_add_three α m i hi1 hin z]
    have hF : 0 ≤ alphaRecBasis α (m + 2) (i - 1) z :=
      alphaRecBasis_nonneg hα0 hα1 hz0 hz1 (by omega) (i - 1)
    have hd1 : 0 ≤ deriv (tailBasisSum (m + 2) (alphaRecBasis α (m + 2)) i) z := by
      by_cases hi_top : i = m + 3
      · subst hi_top
        have hzero : tailBasisSum (m + 2) (alphaRecBasis α (m + 2)) (m + 3) = fun _ ↦ 0 := by
          ext t; exact tailBasisSum_of_lt (by omega) _ t
        rw [hzero, deriv_const]
      · exact deriv_tailBasisSum_alphaRecBasis_nonneg hα0 hα1 m i hi1 (by omega) hz0 hz1
    have hd2 : 0 ≤ deriv (tailBasisSum (m + 2) (alphaRecBasis α (m + 2)) (i - 1)) z := by
      by_cases hi_one : i = 1
      · subst hi_one
        have hone : tailBasisSum (m + 2) (alphaRecBasis α (m + 2)) 0 = fun _ ↦ 1 := by
          ext t
          rw [tailBasisSum_zero_eq_sum_range]
          exact alphaRecBasis_sum_eq_one α (by omega) t
        rw [Nat.sub_self, hone, deriv_const]
      · exact deriv_tailBasisSum_alphaRecBasis_nonneg hα0 hα1 m (i - 1) (by omega) (by omega)
          hz0 hz1
    exact add_nonneg (add_nonneg hF (mul_nonneg (sub_nonneg.mpr hz1) hd1)) (mul_nonneg hz0 hd2)

/-- **Proposition 2**: For $\alpha \in [0, 1]$ and $n \ge 2$, the recursive
$\alpha$-Bernstein basis $\{F_{n,0}, \dots, F_{n,n}\}$ is monotonicity preserving on `[0, 1]`. -/
theorem alphaRecBasis_isMonotonicityPreservingOn {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) :
    IsMonotonicityPreservingOn n (alphaRecBasis α n) (Set.Icc 0 1) := by
  rw [isMonotonicityPreservingOn_iff_tailBasisSum]
  refine ⟨⟨1, fun z _ ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [tailBasisSum_zero_eq_sum_range]
    exact alphaRecBasis_sum_eq_one α hn z
  · rcases n with _ | _ | m
    · omega
    · omega
    · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hin : i ≤ m + 2 := (Finset.mem_Icc.mp hi).2
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (differentiable_tailBasisSum_alphaRecBasis α (m + 2) i).continuous.continuousOn
        (differentiable_tailBasisSum_alphaRecBasis α (m + 2) i).differentiableOn
        fun z hz ↦ ?_
      have hzIcc : z ∈ Set.Icc (0 : ℝ) 1 := interior_subset hz
      exact deriv_tailBasisSum_alphaRecBasis_nonneg hα0 hα1 m i hi1 hin hzIcc.1 hzIcc.2

/-- **Proposition 2** (Chen polynomial form): For $\alpha \in [0, 1]$ and every $n \ge 0$,
Chen's $\alpha$-Bernstein polynomials $\{B_{n,0}^{(\alpha)}, \dots, B_{n,n}^{(\alpha)}\}$ are
monotonicity preserving on `[0, 1]`. -/
theorem alphaBernstein_isMonotonicityPreservingOn {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    IsMonotonicityPreservingOn n (fun i z ↦ (alphaBernstein α n i).eval z) (Set.Icc 0 1) := by
  rcases n with _ | _ | m
  · rw [isMonotonicityPreservingOn_iff_tailBasisSum]
    refine ⟨⟨1, fun z _ ↦ ?_⟩, fun i hi ↦ ?_⟩
    · simp [tailBasisSum_def]
    · simp at hi
  · rw [isMonotonicityPreservingOn_iff_tailBasisSum]
    refine ⟨⟨1, fun z _ ↦ ?_⟩, fun i hi ↦ ?_⟩
    · rw [tailBasisSum_zero_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
      simp
    · have hi1 : i = 1 := by
        have := Finset.mem_Icc.mp hi
        omega
      subst hi1
      have hk1 : tailBasisSum 1 (fun i z ↦ (alphaBernstein α 1 i).eval z) 1 = id := by
        ext z
        simp [tailBasisSum_def]
      rw [hk1]
      exact monotoneOn_id
  · have hcongr :
        (fun i z ↦ (alphaBernstein α (m + 2) i).eval z) = alphaRecBasis α (m + 2) := by
      ext i z
      exact (alphaRecBasis_eq_alphaBernstein_eval α (by omega) i z).symm
    rw [hcongr]
    exact alphaRecBasis_isMonotonicityPreservingOn hα0 hα1 (by omega)

/-- Sharpness of Proposition 2 for `1 < α`: $\{F_{2,0}, F_{2,1}, F_{2,2}\}$ fails to be
monotonicity preserving on `[0, 1]`. -/
theorem not_isMonotonicityPreservingOn_alphaRecBasis_of_one_lt {α : ℝ} (hα : 1 < α) :
    ¬ IsMonotonicityPreservingOn 2 (alphaRecBasis α 2) (Set.Icc 0 1) := by
  rw [isMonotonicityPreservingOn_iff_tailBasisSum]
  rintro ⟨_, hk⟩
  have hm1 : MonotoneOn (tailBasisSum 2 (alphaRecBasis α 2) 1) (Set.Icc 0 1) :=
    hk 1 (by simp)
  have hα0 : 0 < α := zero_lt_one.trans hα
  let z₀ : ℝ := (1 + α) / (2 * α)
  have hz₀_mem : z₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hle := hm1 hz₀_mem h1_mem hz₀_mem.2
  have hk1_eval : ∀ z : ℝ, tailBasisSum 2 (alphaRecBasis α 2) 1 z = z - α * (z ^ 2 - z) := by
    intro z
    rw [tailBasisSum_def]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), alphaRecBasis_two, alphaRecBasis_two,
      alphaStartingBasis_one, alphaStartingBasis_two]
    ring
  rw [hk1_eval z₀, hk1_eval 1] at hle
  have hdiff : z₀ - α * (z₀ ^ 2 - z₀) - (1 - α * (1 ^ 2 - 1)) = (1 - α) ^ 2 / (4 * α) := by
    dsimp [z₀]
    field_simp
    ring
  have hpos : 0 < (1 - α) ^ 2 / (4 * α) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hα))) (by linarith)
  linarith

/-- Sharpness of Proposition 2 for `α < -1`: $\{F_{2,0}, F_{2,1}, F_{2,2}\}$ fails to be
monotonicity preserving on `[0, 1]`. -/
theorem not_isMonotonicityPreservingOn_alphaRecBasis_of_lt_neg_one {α : ℝ} (hα : α < -1) :
    ¬ IsMonotonicityPreservingOn 2 (alphaRecBasis α 2) (Set.Icc 0 1) := by
  rw [isMonotonicityPreservingOn_iff_tailBasisSum]
  rintro ⟨_, hk⟩
  have hm2 : MonotoneOn (tailBasisSum 2 (alphaRecBasis α 2) 2) (Set.Icc 0 1) :=
    hk 2 (by simp)
  let z₀ : ℝ := (1 - α) / (-2 * α)
  have hz₀_mem : z₀ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hle := hm2 hz₀_mem h1_mem hz₀_mem.2
  have hk2_eval : ∀ z : ℝ, tailBasisSum 2 (alphaRecBasis α 2) 2 z = z + α * (z ^ 2 - z) := by
    intro z
    rw [tailBasisSum_def, Finset.Icc_self, Finset.sum_singleton, alphaRecBasis_two,
      alphaStartingBasis_two]
  rw [hk2_eval z₀, hk2_eval 1] at hle
  have hα_ne : α ≠ 0 := by linarith
  have hz1 : z₀ - 1 = (1 + α) / (-2 * α) := by
    dsimp [z₀]
    rw [div_sub_one (by linarith)]
    ring
  have hz2 : 1 + α * z₀ = (1 + α) / 2 := by
    dsimp [z₀]
    have hmul : α * ((1 - α) / (-2 * α)) = -(1 - α) / 2 := by
      field_simp [hα_ne]
    linarith
  have hdiff : z₀ + α * (z₀ ^ 2 - z₀) - (1 + α * (1 ^ 2 - 1)) = (z₀ - 1) * (1 + α * z₀) := by
    ring
  have hneg1 : (1 + α) / (-2 * α) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hneg2 : (1 + α) / 2 < 0 := by linarith
  have hpos : 0 < (z₀ - 1) * (1 + α * z₀) := by
    rw [hz1, hz2]
    exact mul_pos_of_neg_of_neg hneg1 hneg2
  linarith

/-- **Theorem 5**: For $\alpha \in [0, 1]$ and any monotone function $q : [0, 1] \to \mathbb{R}$,
the $\alpha$-Bernstein operator $\mathcal{B}_n^\alpha(q; \cdot)$ is monotone on `[0, 1]`. -/
theorem alphaBernsteinOperator_monotoneOn {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ)
    {q : ℝ → ℝ} (hq : MonotoneOn q (Set.Icc 0 1)) :
    MonotoneOn (alphaBernsteinOperator α n q) (Set.Icc 0 1) := by
  by_cases hn : n = 0
  · subst hn
    have hconst : alphaBernsteinOperator α 0 q = fun _ ↦ q 0 := by
      ext z; exact alphaBernsteinOperator_zero α q z
    rw [hconst]
    exact monotoneOn_const
  · have hop :
        alphaBernsteinOperator α n q =
          fun z ↦ ∑ k ∈ Finset.range (n + 1),
            q ((k : ℝ) / (n : ℝ)) * (alphaBernstein α n k).eval z := by
      ext z
      rw [alphaBernsteinOperator_of_ne_zero α hn]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hop]
    refine alphaBernstein_isMonotonicityPreservingOn hα0 hα1 n (fun k ↦ q ((k : ℝ) / (n : ℝ))) ?_
    intro i hi j hj hij
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hxi : (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg i) hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi_le)⟩
    have hxj : (j : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg j) hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr hj_le)⟩
    exact hq hxi hxj (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hn_pos.le)

end MonotonicityPreservation

section ConvexityPreservation

/-- Discrete convexity condition $\eta_{i+1} - 2\eta_i + \eta_{i-1} \ge 0$ for `1 ≤ i ≤ n - 1`
(Theorem 6). -/
@[expose] def IsConvexData (n : ℕ) (η : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n → 0 ≤ η (i + 1) - 2 * η i + η (i - 1)

/-- Definitional equation for `IsConvexData`. -/
lemma isConvexData_def (n : ℕ) (η : ℕ → ℝ) :
    IsConvexData n η ↔ ∀ i : ℕ, 1 ≤ i → i + 1 ≤ n → 0 ≤ η (i + 1) - 2 * η i + η (i - 1) :=
  Iff.rfl

/-- A sequence $\eta_0, \dots, \eta_n$ is convex data if and only if its first forward
differences $\eta_{i+1} - \eta_i$ are monotone on $\{0, \dots, n - 1\}$. -/
theorem isConvexData_iff_diff_monotoneOn (n : ℕ) (η : ℕ → ℝ) :
    IsConvexData n η ↔ MonotoneOn (fun i ↦ η (i + 1) - η i) (Finset.range n) := by
  constructor
  · intro hη a ha b hb hab
    have hbn : b < n := Finset.mem_range.mp hb
    clear ha hb
    induction hab with
    | refl => exact le_rfl
    | @step m hm ih =>
      have hstep := hη (m + 1) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hstep
      linarith [ih (by omega)]
  · intro hm i hi1 hin
    have hm1 : i - 1 ∈ (Finset.range n : Set ℕ) := by
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    have hm2 : i ∈ (Finset.range n : Set ℕ) := by
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    have hle := hm hm1 hm2 (by omega)
    dsimp only at hle
    rw [Nat.sub_add_cancel hi1] at hle
    linarith

private lemma isConvexData_mono_order {n m : ℕ} (hmn : m ≤ n) {η : ℕ → ℝ} (hη : IsConvexData n η) :
    IsConvexData m η :=
  fun i hi1 him ↦ hη i hi1 (le_trans him hmn)

private lemma isConvexData_shift {n : ℕ} {η : ℕ → ℝ} (hη : IsConvexData (n + 1) η) :
    IsConvexData n (fun i ↦ η (i + 1)) := by
  intro i hi1 hin
  have h := hη (i + 1) (by omega) (by omega)
  have hsub : i + 1 - 1 = i - 1 + 1 := by omega
  rw [hsub] at h
  exact h

private lemma differentiable_alphaRecBasis_comb (α : ℝ) (n : ℕ) (c : ℕ → ℝ) :
    Differentiable ℝ (fun z ↦ ∑ i ∈ Finset.range (n + 1), c i * alphaRecBasis α n i z) :=
  Differentiable.fun_sum fun i _ ↦ (differentiable_alphaRecBasis α n i).const_mul (c i)

private lemma deriv_alphaRecBasis_comb_step (α : ℝ) (m : ℕ) (η : ℕ → ℝ) (z : ℝ) :
    deriv (fun t ↦ ∑ i ∈ Finset.range (m + 4), η i * alphaRecBasis α (m + 3) i t) z =
      (∑ i ∈ Finset.range (m + 3), (η (i + 1) - η i) * alphaRecBasis α (m + 2) i z) +
        (1 - z) *
          deriv (fun t ↦ ∑ i ∈ Finset.range (m + 3), η i * alphaRecBasis α (m + 2) i t) z +
        z *
          deriv
            (fun t ↦ ∑ i ∈ Finset.range (m + 3), η (i + 1) * alphaRecBasis α (m + 2) i t) z := by
  have hd_lhs :
      deriv (fun t ↦ ∑ i ∈ Finset.range (m + 4), η i * alphaRecBasis α (m + 3) i t) z =
        ∑ i ∈ Finset.range (m + 4), η i * deriv (alphaRecBasis α (m + 3) i) z := by
    rw [deriv_fun_sum fun i _ ↦ (differentiable_alphaRecBasis α (m + 3) i z).const_mul (η i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact deriv_const_mul (η i) (differentiable_alphaRecBasis α (m + 3) i z)
  have hd_p0 :
      deriv (fun t ↦ ∑ i ∈ Finset.range (m + 3), η i * alphaRecBasis α (m + 2) i t) z =
        ∑ i ∈ Finset.range (m + 3), η i * deriv (alphaRecBasis α (m + 2) i) z := by
    rw [deriv_fun_sum fun i _ ↦ (differentiable_alphaRecBasis α (m + 2) i z).const_mul (η i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact deriv_const_mul (η i) (differentiable_alphaRecBasis α (m + 2) i z)
  have hd_p1 :
      deriv (fun t ↦ ∑ i ∈ Finset.range (m + 3), η (i + 1) * alphaRecBasis α (m + 2) i t) z =
        ∑ i ∈ Finset.range (m + 3), η (i + 1) * deriv (alphaRecBasis α (m + 2) i) z := by
    rw [deriv_fun_sum fun i _ ↦ (differentiable_alphaRecBasis α (m + 2) i z).const_mul (η (i + 1))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact deriv_const_mul (η (i + 1)) (differentiable_alphaRecBasis α (m + 2) i z)
  rw [hd_lhs, hd_p0, hd_p1, Finset.sum_range_succ', deriv_alphaRecBasis_add_three_zero]
  have htop_zero : alphaRecBasis α (m + 2) (m + 3) = fun _ ↦ 0 := by
    ext t; exact alphaRecBasis_eq_zero_of_lt α (by omega) t
  have hsum_neg :
      (∑ i ∈ Finset.range (m + 4), η i * alphaRecBasis α (m + 2) i z) =
        ∑ i ∈ Finset.range (m + 3), η i * alphaRecBasis α (m + 2) i z := by
    rw [Finset.sum_range_succ, htop_zero]
    simp
  have hsum_d0 :
      (∑ i ∈ Finset.range (m + 4), η i * deriv (alphaRecBasis α (m + 2) i) z) =
        ∑ i ∈ Finset.range (m + 3), η i * deriv (alphaRecBasis α (m + 2) i) z := by
    rw [Finset.sum_range_succ, htop_zero, deriv_const]
    simp
  have hdecomp :
      (∑ r ∈ Finset.range (m + 3), η (r + 1) * deriv (alphaRecBasis α (m + 3) (r + 1)) z) +
        η 0 * (-alphaRecBasis α (m + 2) 0 z + (1 - z) * deriv (alphaRecBasis α (m + 2) 0) z) =
        -(∑ i ∈ Finset.range (m + 4), η i * alphaRecBasis α (m + 2) i z) +
          (∑ r ∈ Finset.range (m + 3), η (r + 1) * alphaRecBasis α (m + 2) r z) +
          (1 - z) * (∑ i ∈ Finset.range (m + 4), η i * deriv (alphaRecBasis α (m + 2) i) z) +
          z * (∑ r ∈ Finset.range (m + 3), η (r + 1) * deriv (alphaRecBasis α (m + 2) r) z) := by
    have h1 :
        (∑ r ∈ Finset.range (m + 3), η (r + 1) * deriv (alphaRecBasis α (m + 3) (r + 1)) z) =
          -(∑ r ∈ Finset.range (m + 3), η (r + 1) * alphaRecBasis α (m + 2) (r + 1) z) +
            (∑ r ∈ Finset.range (m + 3), η (r + 1) * alphaRecBasis α (m + 2) r z) +
            (1 - z) *
              (∑ r ∈ Finset.range (m + 3), η (r + 1) * deriv (alphaRecBasis α (m + 2) (r + 1)) z) +
            z *
              (∑ r ∈ Finset.range (m + 3), η (r + 1) * deriv (alphaRecBasis α (m + 2) r) z) := by
      have hterm_r :
          ∀ r ∈ Finset.range (m + 3),
            η (r + 1) * deriv (alphaRecBasis α (m + 3) (r + 1)) z =
              -(η (r + 1) * alphaRecBasis α (m + 2) (r + 1) z) +
                η (r + 1) * alphaRecBasis α (m + 2) r z +
                (1 - z) * (η (r + 1) * deriv (alphaRecBasis α (m + 2) (r + 1)) z) +
                z * (η (r + 1) * deriv (alphaRecBasis α (m + 2) r) z) := by
        intro r _
        rw [deriv_alphaRecBasis_add_three_succ]
        ring
      rw [Finset.sum_congr rfl hterm_r, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1]
    conv_rhs =>
      rw [Finset.sum_range_succ' (fun i ↦ η i * alphaRecBasis α (m + 2) i z) (m + 3),
        Finset.sum_range_succ' (fun i ↦ η i * deriv (alphaRecBasis α (m + 2) i) z) (m + 3)]
    ring
  rw [hdecomp, hsum_neg, hsum_d0]
  have hsub :
      -(∑ i ∈ Finset.range (m + 3), η i * alphaRecBasis α (m + 2) i z) +
        (∑ r ∈ Finset.range (m + 3), η (r + 1) * alphaRecBasis α (m + 2) r z) =
        ∑ i ∈ Finset.range (m + 3), (η (i + 1) - η i) * alphaRecBasis α (m + 2) i z := by
    rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hsub]

private theorem deriv_nonneg_of_monotoneOn_Ioo {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ deriv f x := by
  by_cases hdiff : DifferentiableAt ℝ f x
  · obtain ⟨hx0, hx1⟩ := hx
    have hlim := hdiff.hasDerivAt.tendsto_slope_zero
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ, 0 ≤ t⁻¹ • (f (x + t) - f x) := by
      have hnhds : Set.Ioo (-x) (1 - x) ∈ nhds (0 : ℝ) :=
        Ioo_mem_nhds (by linarith) (by linarith)
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t ht ht0
      obtain ⟨ht1, ht2⟩ := ht
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht0
      rw [smul_eq_mul, ← div_eq_inv_mul]
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
      have hxtIcc : x + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hf hxtIcc hxIcc (by linarith))) hlt.le
      · exact absurd rfl ht0
      · exact div_nonneg (sub_nonneg.mpr (hf hxIcc hxtIcc (by linarith))) hgt.le
    exact ge_of_tendsto hlim hev
  · rw [deriv_zero_of_not_differentiableAt hdiff]

private theorem alphaRecBasis_linearComb_convexOn_aux {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ (m : ℕ) {η : ℕ → ℝ} (_ : IsConvexData (m + 2) η),
      ConvexOn ℝ (Set.Icc 0 1)
        (fun z ↦ ∑ i ∈ Finset.range (m + 3), η i * alphaRecBasis α (m + 2) i z)
  | 0, η, hη => by
    have hG : (fun z ↦ ∑ i ∈ Finset.range 3, η i * alphaRecBasis α 2 i z) =
        fun z ↦ η 0 * (1 - z + α * (z ^ 2 - z)) + η 1 * (-2 * α * (z ^ 2 - z)) +
          η 2 * (z + α * (z ^ 2 - z)) := by
      ext z
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        alphaRecBasis_two, alphaStartingBasis_zero, alphaStartingBasis_one,
        alphaStartingBasis_two]
    rw [hG]
    have hd1 : ∀ z : ℝ,
        HasDerivAt (fun t : ℝ ↦ η 0 * (1 - t + α * (t ^ 2 - t)) + η 1 * (-2 * α * (t ^ 2 - t)) +
          η 2 * (t + α * (t ^ 2 - t)))
          ((η 2 - η 0) + α * (η 2 - 2 * η 1 + η 0) * (2 * z - 1)) z := by
      intro z
      have hp := hasDerivAt_quad z
      have h0 : HasDerivAt (fun t : ℝ ↦ 1 - t + α * (t ^ 2 - t)) (-1 + α * (2 * z - 1)) z := by
        convert ((hasDerivAt_id z).const_sub 1).add (hp.const_mul α) using 1
        ext t; dsimp
      have h1 : HasDerivAt (fun t : ℝ ↦ -2 * α * (t ^ 2 - t)) (-2 * α * (2 * z - 1)) z :=
        hp.const_mul (-2 * α)
      have h2 : HasDerivAt (fun t : ℝ ↦ t + α * (t ^ 2 - t)) (1 + α * (2 * z - 1)) z :=
        (hasDerivAt_id z).add (hp.const_mul α)
      convert ((h0.const_mul (η 0)).add (h1.const_mul (η 1))).add (h2.const_mul (η 2)) using 1
      ring
    have hd2 : ∀ z : ℝ,
        HasDerivAt (fun t : ℝ ↦ (η 2 - η 0) + α * (η 2 - 2 * η 1 + η 0) * (2 * t - 1))
          (2 * α * (η 2 - 2 * η 1 + η 0)) z := by
      intro z
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t - 1) 2 z := by
        simpa using ((hasDerivAt_id z).const_mul 2).sub_const 1
      convert (hlin.const_mul (α * (η 2 - 2 * η 1 + η 0))).const_add (η 2 - η 0) using 1
      ring
    have hderiv_eq : deriv (fun t : ℝ ↦ η 0 * (1 - t + α * (t ^ 2 - t)) +
        η 1 * (-2 * α * (t ^ 2 - t)) + η 2 * (t + α * (t ^ 2 - t))) =
        fun t : ℝ ↦ (η 2 - η 0) + α * (η 2 - 2 * η 1 + η 0) * (2 * t - 1) := by
      ext z; exact (hd1 z).deriv
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
      (fun z _ ↦ (hd1 z).differentiableAt.continuousAt.continuousWithinAt)
      (fun z _ ↦ (hd1 z).differentiableAt.differentiableWithinAt)
      ?_ ?_
    · rw [hderiv_eq]
      exact fun z _ ↦ (hd2 z).differentiableAt.differentiableWithinAt
    · intro z _
      rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hderiv_eq,
        (hd2 z).deriv]
      have hconv : 0 ≤ η 2 - 2 * η 1 + η 0 := hη 1 le_rfl le_rfl
      nlinarith
  | m + 1, η, hη => by
    let k := m + 2
    let G := fun z ↦ ∑ i ∈ Finset.range (k + 2), η i * alphaRecBasis α (k + 1) i z
    let A := fun z ↦ ∑ i ∈ Finset.range (k + 1), (η (i + 1) - η i) * alphaRecBasis α k i z
    let P₀ := fun z ↦ ∑ i ∈ Finset.range (k + 1), η i * alphaRecBasis α k i z
    let P₁ := fun z ↦ ∑ i ∈ Finset.range (k + 1), η (i + 1) * alphaRecBasis α k i z
    have hG_diff : Differentiable ℝ G := differentiable_alphaRecBasis_comb α (k + 1) η
    have hA_diff : Differentiable ℝ A :=
      differentiable_alphaRecBasis_comb α k (fun i ↦ η (i + 1) - η i)
    have hP₀_diff : Differentiable ℝ P₀ := differentiable_alphaRecBasis_comb α k η
    have hP₁_diff : Differentiable ℝ P₁ := differentiable_alphaRecBasis_comb α k (fun i ↦ η (i + 1))
    have hA_mono : MonotoneOn A (Set.Icc 0 1) :=
      alphaRecBasis_isMonotonicityPreservingOn hα0 hα1 (by omega : 2 ≤ k)
        (fun i ↦ η (i + 1) - η i) ((isConvexData_iff_diff_monotoneOn (k + 1) η).mp hη)
    have hP₀_conv : ConvexOn ℝ (Set.Icc 0 1) P₀ :=
      alphaRecBasis_linearComb_convexOn_aux hα0 hα1 m (isConvexData_mono_order (by omega) hη)
    have hP₁_conv : ConvexOn ℝ (Set.Icc 0 1) P₁ :=
      alphaRecBasis_linearComb_convexOn_aux hα0 hα1 m (isConvexData_shift hη)
    have hP₀'_mono : MonotoneOn (deriv P₀) (Set.Icc 0 1) :=
      hP₀_conv.monotoneOn_deriv fun z _ ↦ hP₀_diff z
    have hP₁'_mono : MonotoneOn (deriv P₁) (Set.Icc 0 1) :=
      hP₁_conv.monotoneOn_deriv fun z _ ↦ hP₁_diff z
    have hP_sub : P₁ - P₀ = A := by
      ext z
      dsimp [P₁, P₀, A]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hG_diff.continuous.continuousOn
      hG_diff.differentiableOn fun x hx y hy hxy ↦ ?_
    rw [interior_Icc] at hx hy
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
    have hdG : ∀ z, deriv G z = A z + (1 - z) * deriv P₀ z + z * deriv P₁ z :=
      deriv_alphaRecBasis_comb_step α m η
    rw [hdG x, hdG y]
    have hA_xy : A x ≤ A y := hA_mono hxIcc hyIcc hxy
    have hP₀'_xy : deriv P₀ x ≤ deriv P₀ y := hP₀'_mono hxIcc hyIcc hxy
    have hP₁'_xy : deriv P₁ x ≤ deriv P₁ y := hP₁'_mono hxIcc hyIcc hxy
    have hdA_nonneg : 0 ≤ deriv P₁ x - deriv P₀ x := by
      have hd_sub : deriv P₁ x - deriv P₀ x = deriv A x := by
        rw [← hP_sub]
        exact (deriv_sub (hP₁_diff x) (hP₀_diff x)).symm
      rw [hd_sub]
      exact deriv_nonneg_of_monotoneOn_Ioo hA_mono hx
    have hid :
        ((1 - y) * deriv P₀ y + y * deriv P₁ y) - ((1 - x) * deriv P₀ x + x * deriv P₁ x) =
          (1 - y) * (deriv P₀ y - deriv P₀ x) + y * (deriv P₁ y - deriv P₁ x) +
            (y - x) * (deriv P₁ x - deriv P₀ x) := by
      ring
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2.le
    have hy0 : 0 ≤ y := hy.1.le
    have hyx : 0 ≤ y - x := sub_nonneg.mpr hxy
    nlinarith

/-- **Theorem 6** (polynomial form): If $\{\eta_i\}_{i=0}^n$ is convex data and $\alpha \in [0, 1]$,
`n ≥ 2`, then $G(z) = \sum_{i=0}^n \eta_i F_{n,i}(z)$ is convex on `[0, 1]`. -/
theorem alphaRecBasis_linearComb_convexOn {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {η : ℕ → ℝ} (hη : IsConvexData n η) :
    ConvexOn ℝ (Set.Icc 0 1) (fun z ↦ ∑ i ∈ Finset.range (n + 1), η i * alphaRecBasis α n i z) := by
  rcases n with _ | _ | m
  · omega
  · omega
  · exact alphaRecBasis_linearComb_convexOn_aux hα0 hα1 m hη

/-- Evaluating a convex function `q` on `[0, 1]` at the uniform grid points $i / n$ yields
convex data. -/
theorem convexOn_grid_isConvexData {n : ℕ} (hn : 1 ≤ n) {q : ℝ → ℝ}
    (hq : ConvexOn ℝ (Set.Icc 0 1) q) :
    IsConvexData n (fun i ↦ q ((i : ℝ) / (n : ℝ))) := by
  intro i hi1 hin
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : ((i - 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))⟩
  have hy : ((i + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
      (div_le_one hn_pos).mpr (Nat.cast_le.mpr hin)⟩
  have hmid :
      (1 / 2 : ℝ) * (((i - 1 : ℕ) : ℝ) / (n : ℝ)) + (1 / 2 : ℝ) * (((i + 1 : ℕ) : ℝ) / (n : ℝ)) =
        (i : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hi1, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hconv := hq.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hconv
  rw [hmid] at hconv
  dsimp only
  linarith

/-- **Theorem 6**: For $\alpha \in [0, 1]$ and any convex function $q : [0, 1] \to \mathbb{R}$,
$\mathcal{B}_n^\alpha(q; \cdot)$ is convex on `[0, 1]`. -/
theorem alphaBernsteinOperator_convexOn {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ)
    {q : ℝ → ℝ} (hq : ConvexOn ℝ (Set.Icc 0 1) q) :
    ConvexOn ℝ (Set.Icc 0 1) (alphaBernsteinOperator α n q) := by
  rcases n with _ | _ | m
  · have hconst : alphaBernsteinOperator α 0 q = fun _ ↦ q 0 := by
      ext z; exact alphaBernsteinOperator_zero α q z
    rw [hconst]
    exact convexOn_const (q 0) (convex_Icc 0 1)
  · have haff : alphaBernsteinOperator α 1 q = fun z ↦ (1 - z) * q 0 + z * q 1 := by
      ext z
      rw [alphaBernsteinOperator_of_ne_zero α one_ne_zero, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp [mul_comm]
    rw [haff]
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hid :
        (1 - (a * x + b * y)) * q 0 + (a * x + b * y) * q 1 =
          a * ((1 - x) * q 0 + x * q 1) + b * ((1 - y) * q 0 + y * q 1) := by
      calc
        (1 - (a * x + b * y)) * q 0 + (a * x + b * y) * q 1
          = ((a + b) - (a * x + b * y)) * q 0 + (a * x + b * y) * q 1 := by rw [hab]
        _ = a * ((1 - x) * q 0 + x * q 1) + b * ((1 - y) * q 0 + y * q 1) := by ring
    exact le_of_eq hid
  · have hop :
        alphaBernsteinOperator α (m + 2) q =
          fun z ↦ ∑ k ∈ Finset.range (m + 3),
            q ((k : ℝ) / ((m + 2 : ℕ) : ℝ)) * alphaRecBasis α (m + 2) k z := by
      ext z
      rw [alphaBernsteinOperator_of_ne_zero α (by omega)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, alphaRecBasis_eq_alphaBernstein_eval α (by omega)]
    rw [hop]
    exact alphaRecBasis_linearComb_convexOn hα0 hα1 (by omega)
      (convexOn_grid_isConvexData (by omega) hq)

/-- Sharpness of Theorem 6 for `α < 0`: $\mathcal{B}_2^\alpha(t^2; \cdot)$ fails to be convex
on `[0, 1]`. -/
theorem not_alphaBernsteinOperator_convexOn_of_lt_zero {α : ℝ} (hα : α < 0) :
    ¬ ConvexOn ℝ (Set.Icc 0 1) (alphaBernsteinOperator α 2 (fun t ↦ t ^ 2)) := by
  intro hconv
  have hx : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hy : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmid := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hmid
  have heval : ∀ z : ℝ,
      alphaBernsteinOperator α 2 (fun t ↦ t ^ 2) z = z + (α / 2) * (z ^ 2 - z) := by
    intro z
    rw [alphaBernsteinOperator_of_ne_zero α (by decide)]
    have hsum :
        (∑ k ∈ Finset.range 3, (alphaBernstein α 2 k).eval z * ((k : ℝ) / (2 : ℕ)) ^ 2) =
          ∑ k ∈ Finset.range 3, alphaRecBasis α 2 k z * ((k : ℝ) / 2) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [alphaRecBasis_eq_alphaBernstein_eval α le_rfl, Nat.cast_ofNat]
    rw [hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty]
    simp only [zero_add, alphaRecBasis_two, alphaStartingBasis_zero, alphaStartingBasis_one,
      alphaStartingBasis_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [show (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 1 = 1 / 2 by ring, heval (1 / 2), heval 0,
    heval 1] at hmid
  linarith

/-- Non-vacuity witness showing that the hypotheses and conclusions of Theorems 5 and 6 are
simultaneously satisfied by a non-affine convex monotone function (`q(t) = t ^ 2`, `α = 1 / 2`,
`n = 3`). -/
theorem exists_nontrivial_alphaBernsteinOperator_shape_witness :
    ∃ (α : ℝ) (n : ℕ) (q : ℝ → ℝ),
      0 ≤ α ∧ α ≤ 1 ∧ 2 ≤ n ∧
        MonotoneOn q (Set.Icc 0 1) ∧ ConvexOn ℝ (Set.Icc 0 1) q ∧
        MonotoneOn (alphaBernsteinOperator α n q) (Set.Icc 0 1) ∧
        ConvexOn ℝ (Set.Icc 0 1) (alphaBernsteinOperator α n q) := by
  have hq_mono : MonotoneOn (fun t : ℝ ↦ t ^ 2) (Set.Icc 0 1) := by
    intro x hx y hy hxy
    dsimp only
    nlinarith [hx.1, hy.1]
  have hq_conv : ConvexOn ℝ (Set.Icc 0 1) (fun t : ℝ ↦ t ^ 2) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hid :
        a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 =
          (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) + a * b * (x - y) ^ 2 := by
      ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    have hsq : 0 ≤ a * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  exact ⟨1 / 2, 3, fun t ↦ t ^ 2, by norm_num, by norm_num, by decide, hq_mono, hq_conv,
    alphaBernsteinOperator_monotoneOn (by norm_num) (by norm_num) 3 hq_mono,
    alphaBernsteinOperator_convexOn (by norm_num) (by norm_num) 3 hq_conv⟩

end ConvexityPreservation

end

end Papers.arxiv_2407_16175
