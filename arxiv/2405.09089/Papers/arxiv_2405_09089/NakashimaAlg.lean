module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.Defs

/-!
# Nakashima's Combinatorial Degree Algorithm

This module formalizes the combinatorial algorithm of Nakashima (arXiv:2405.09089v1, Section 2,
Lemma 2.1 and Remark 2.2) computing the degree matrix `σ` and total degrees of the basic relative
invariants of a homogeneous cone from its structure constants `d_{kj} = dim V_{kj}` (`j < k`),
using standard Lean axioms only:

1. The iterative vectors `nakashimaL`, indicator entries `nakashimaEps`, elementary lower
   unitriangular matrices `nakashimaElemMat`, ordered product `nakashimaSigma`, and total degree
   vector `nakashimaDegrees`.
2. Algebraic characterization of `nakashimaSigma` via its lower-triangular recurrence relation.
3. Exact evaluation for the exponential structure constants `d_{kj} = 2^(k - j)` (Remark 2.2),
   yielding `σ_{jk} = 2^(j - k - 1)` for `k < j` and `deg Δ_r = 2^(r - 1)`.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

/-! ### Section 1: Structure-Constant Matrix of an Ishi System -/

namespace IshiSystem

/-- Structure-constant matrix `d_{kj} = dim V_{kj}` for `j < k` and `0` otherwise. -/
noncomputable def dimMat {r : ℕ} (S : IshiSystem r) (k j : Fin r) : ℕ :=
  if hjk : j < k then S.dim k j hjk else 0

/-- Unfolding lemma for `IshiSystem.dimMat`. -/
theorem dimMat_def {r : ℕ} (S : IshiSystem r) (k j : Fin r) :
    S.dimMat k j = if hjk : j < k then S.dim k j hjk else 0 := by
  rfl

/-- `S.dimMat k j = S.dim k j hjk` when `j < k`. -/
@[simp]
theorem dimMat_of_lt {r : ℕ} (S : IshiSystem r) {k j : Fin r} (hjk : j < k) :
    S.dimMat k j = S.dim k j hjk := by
  simp [dimMat, hjk]

/-- `S.dimMat k j = 0` when `k ≤ j`. -/
@[simp]
theorem dimMat_of_le {r : ℕ} (S : IshiSystem r) {k j : Fin r} (hkj : k ≤ j) :
    S.dimMat k j = 0 := by
  have hnot : ¬ j < k := not_lt.mpr hkj
  simp [dimMat, hnot]

end IshiSystem

/-! ### Section 2: Nakashima's Iterative Vectors and Indicator Matrix -/

section NakashimaAlgorithm

variable {r : ℕ}

/-- The iterative vector `l_i^{(step)}` in Nakashima's algorithm (Lemma 2.1).
For `step ≤ i`, it equals `d_i` (with entry `d m i` at `m > i` and `0` otherwise).
For `i < step < r`, if the `step`-th entry of the previous vector is strictly positive, it
subtracts `d_{step}`. -/
def nakashimaL (d : Fin r → Fin r → ℕ) (i : Fin r) : ℕ → Fin r → ℤ
  | 0 => fun m => if i < m then (d m i : ℤ) else 0
  | step + 1 =>
    let prev := nakashimaL d i step
    if h : i.1 < step + 1 ∧ step + 1 < r then
      if 0 < prev ⟨step + 1, h.2⟩ then
        fun m => prev m -
          (if (⟨step + 1, h.2⟩ : Fin r) < m then (d m ⟨step + 1, h.2⟩ : ℤ) else 0)
      else prev
    else prev

/-- Base value of `nakashimaL` at `step = 0`. -/
@[simp]
theorem nakashimaL_zero (d : Fin r → Fin r → ℕ) (i m : Fin r) :
    nakashimaL d i 0 m = if i < m then (d m i : ℤ) else 0 := by
  rfl

/-- Recursive step equation for `nakashimaL`. -/
theorem nakashimaL_succ (d : Fin r → Fin r → ℕ) (i : Fin r) (step : ℕ) (m : Fin r) :
    nakashimaL d i (step + 1) m =
      if h : i.1 < step + 1 ∧ step + 1 < r then
        if 0 < nakashimaL d i step ⟨step + 1, h.2⟩ then
          nakashimaL d i step m -
            (if (⟨step + 1, h.2⟩ : Fin r) < m then (d m ⟨step + 1, h.2⟩ : ℤ) else 0)
        else nakashimaL d i step m
      else nakashimaL d i step m := by
  dsimp only [nakashimaL]
  split_ifs <;> simp [*]

/-- For `step ≤ i.1`, `nakashimaL d i step` equals the initial column vector `d_i`. -/
theorem nakashimaL_eq_of_le (d : Fin r → Fin r → ℕ) (i : Fin r) {step : ℕ} (hstep : step ≤ i.1)
    (m : Fin r) :
    nakashimaL d i step m = if i < m then (d m i : ℤ) else 0 := by
  induction step with
  | zero => rfl
  | succ s ih =>
    rw [nakashimaL_succ]
    have hnot : ¬ (i.1 < s + 1 ∧ s + 1 < r) := fun h => by omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    exact ih (by omega)

/-- Active step formula for `nakashimaL` at index `k : Fin r` with `i < k`. -/
theorem nakashimaL_step (d : Fin r → Fin r → ℕ) {i k : Fin r} (hik : i < k) (m : Fin r) :
    nakashimaL d i k.1 m =
      if 0 < nakashimaL d i (k.1 - 1) k then
        nakashimaL d i (k.1 - 1) m - (if k < m then (d m k : ℤ) else 0)
      else nakashimaL d i (k.1 - 1) m := by
  have hkpos : 0 < k.1 := by omega
  have hkeq : (k.1 - 1) + 1 = k.1 := by omega
  have hfin : (⟨(k.1 - 1) + 1, by omega⟩ : Fin r) = k := Fin.ext hkeq
  conv_lhs => rw [← hkeq]
  rw [nakashimaL_succ]
  have hcond : i.1 < (k.1 - 1) + 1 ∧ (k.1 - 1) + 1 < r := ⟨by omega, by omega⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  simp only [hfin]

/-- Entry `m` of `nakashimaL d i step` is unchanged once `step ≥ m.1`. -/
theorem nakashimaL_succ_eq_of_le (d : Fin r → Fin r → ℕ) (i m : Fin r) {step : ℕ}
    (hm : m.1 ≤ step + 1) :
    nakashimaL d i (step + 1) m = nakashimaL d i step m := by
  rw [nakashimaL_succ]
  split_ifs with h1 h2 h3
  · exfalso
    have : step + 1 < m.1 := h3
    omega
  · simp
  · rfl
  · rfl

/-- Stability of `nakashimaL` at coordinate `m` for all `step ≥ m.1`. -/
theorem nakashimaL_eq_of_ge (d : Fin r → Fin r → ℕ) (i m : Fin r) {step : ℕ} (hstep : m.1 ≤ step) :
    nakashimaL d i step m = nakashimaL d i m.1 m := by
  induction step with
  | zero =>
    have hm0 : m.1 = 0 := by omega
    rw [hm0]
  | succ s ih =>
    by_cases hms : m.1 ≤ s
    · rw [nakashimaL_succ_eq_of_le d i m (by omega), ih hms]
    · have hmeq : m.1 = s + 1 := by omega
      rw [hmeq]

/-- Stability of `nakashimaL` at the final step `r - 1`. -/
theorem nakashimaL_final_eq_diag (d : Fin r → Fin r → ℕ) (i j : Fin r) :
    nakashimaL d i (r - 1) j = nakashimaL d i j.1 j := by
  exact nakashimaL_eq_of_ge d i j (by omega)

/-- For `i < j`, `nakashimaL d i (r - 1) j` already stabilizes at step `j.1 - 1`. -/
theorem nakashimaL_final_eq_pred (d : Fin r → Fin r → ℕ) {i j : Fin r} (hij : i < j) :
    nakashimaL d i (r - 1) j = nakashimaL d i (j.1 - 1) j := by
  rw [nakashimaL_final_eq_diag]
  have hjpos : 0 < j.1 := by omega
  have hjeq : (j.1 - 1) + 1 = j.1 := by omega
  conv_lhs => rw [← hjeq]
  exact nakashimaL_succ_eq_of_le d i j (by omega)

/-- For `m ≤ i`, `nakashimaL d i step m = 0` for all `step`. -/
theorem nakashimaL_eq_zero_of_le (d : Fin r → Fin r → ℕ) {i m : Fin r} (hmi : m ≤ i) (step : ℕ) :
    nakashimaL d i step m = 0 := by
  induction step with
  | zero =>
    have hnot : ¬ i < m := not_lt.mpr hmi
    simp [hnot]
  | succ s ih =>
    rw [nakashimaL_succ]
    split_ifs with h1 h2 h3
    · exfalso
      have : s + 1 < m.1 := h3
      have : m.1 ≤ i.1 := hmi
      omega
    · simpa using ih
    · exact ih
    · exact ih

/-- Indicator entries `ε_{j,i} ∈ {0, 1}` in Nakashima's algorithm (Lemma 2.1). -/
def nakashimaEps (d : Fin r → Fin r → ℕ) (j i : Fin r) : ℕ :=
  if i < j ∧ 0 < nakashimaL d i (r - 1) j then 1 else 0

/-- Unfolding lemma for `nakashimaEps`. -/
theorem nakashimaEps_def (d : Fin r → Fin r → ℕ) (j i : Fin r) :
    nakashimaEps d j i = if i < j ∧ 0 < nakashimaL d i (r - 1) j then 1 else 0 := by
  rfl

/-- `nakashimaEps d j i = 0` whenever `j ≤ i`. -/
@[simp]
theorem nakashimaEps_eq_zero_of_le (d : Fin r → Fin r → ℕ) {j i : Fin r} (hji : j ≤ i) :
    nakashimaEps d j i = 0 := by
  have hnot : ¬ i < j := not_lt.mpr hji
  simp [nakashimaEps, hnot]

/-- Characterization of when `nakashimaEps d j i = 1`. -/
theorem nakashimaEps_eq_one_iff (d : Fin r → Fin r → ℕ) (j i : Fin r) :
    nakashimaEps d j i = 1 ↔ i < j ∧ 0 < nakashimaL d i (r - 1) j := by
  unfold nakashimaEps
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `nakashimaEps d j i` is either `0` or `1`. -/
theorem nakashimaEps_le_one (d : Fin r → Fin r → ℕ) (j i : Fin r) :
    nakashimaEps d j i ≤ 1 := by
  unfold nakashimaEps
  split_ifs <;> omega

/-- Closed-form sum expansion of `nakashimaL d i step m` in terms of `nakashimaEps`. -/
theorem nakashimaL_eq_sub_sum (d : Fin r → Fin r → ℕ) {i m : Fin r} (him : i < m) (step : ℕ) :
    nakashimaL d i step m =
      (d m i : ℤ) - ∑ k ∈ Finset.univ.filter (fun k : Fin r => i < k ∧ k < m ∧ k.1 ≤ step),
        (nakashimaEps d k i : ℤ) * (d m k : ℤ) := by
  induction step with
  | zero =>
    have hempty : Finset.univ.filter (fun k : Fin r => i < k ∧ k < m ∧ k.1 ≤ 0) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hik, _, hk0⟩
      have : i.1 < k.1 := hik
      omega
    rw [nakashimaL_zero, ite_eq_left_iff.mpr (fun h => absurd him h), hempty, Finset.sum_empty,
      sub_zero]
  | succ s ih =>
    rw [nakashimaL_succ]
    by_cases hcond : i.1 < s + 1 ∧ s + 1 < r
    · let k : Fin r := ⟨s + 1, hcond.2⟩
      have hik : i < k := hcond.1
      have hstab : nakashimaL d i s k = nakashimaL d i (r - 1) k := by
        rw [nakashimaL_final_eq_pred d hik]
        simp [k]
      by_cases hkm : k < m
      · have hfilter :
            Finset.univ.filter (fun x : Fin r => i < x ∧ x < m ∧ x.1 ≤ s + 1) =
              insert k (Finset.univ.filter (fun x : Fin r => i < x ∧ x < m ∧ x.1 ≤ s)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hix, hxm, hxs⟩
            by_cases hx : x.1 = s + 1
            · exact Or.inl hx
            · exact Or.inr ⟨hix, hxm, by omega⟩
          · rintro (hx | ⟨hix, hxm, hxs⟩)
            · have hk1 : k.1 = s + 1 := rfl
              have hkm1 : k.1 < m.1 := hkm
              exact ⟨show i.1 < x.1 by omega, show x.1 < m.1 by omega, by omega⟩
            · exact ⟨hix, hxm, by omega⟩
        have hnotmem : k ∉ Finset.univ.filter (fun x : Fin r => i < x ∧ x < m ∧ x.1 ≤ s) := by
          simp [k]
        simp only [hcond]
        rw [hfilter, Finset.sum_insert hnotmem]
        change (if 0 < nakashimaL d i s k then
            nakashimaL d i s m - (if k < m then (d m k : ℤ) else 0)
          else nakashimaL d i s m) = _
        simp only [hkm, ↓reduceIte, hstab]
        split_ifs with hpos
        · have heps : nakashimaEps d k i = 1 :=
            (nakashimaEps_eq_one_iff d k i).mpr ⟨hik, hpos⟩
          rw [ih, heps]
          push_cast
          ring
        · have heps : nakashimaEps d k i = 0 := by
            unfold nakashimaEps
            simp [hik, hpos]
          rw [ih, heps]
          push_cast
          ring
      · have hfilter :
            Finset.univ.filter (fun x : Fin r => i < x ∧ x < m ∧ x.1 ≤ s + 1) =
              Finset.univ.filter (fun x : Fin r => i < x ∧ x < m ∧ x.1 ≤ s) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hix, hxm, hxs⟩
            refine ⟨hix, hxm, ?_⟩
            have hmk : m.1 ≤ s + 1 := not_lt.mp hkm
            have : x.1 < m.1 := hxm
            omega
          · rintro ⟨hix, hxm, hxs⟩
            exact ⟨hix, hxm, by omega⟩
        simp only [hcond]
        rw [hfilter]
        change (if 0 < nakashimaL d i s k then
            nakashimaL d i s m - (if k < m then (d m k : ℤ) else 0)
          else nakashimaL d i s m) = _
        simp only [hkm, ↓reduceIte, sub_zero, ite_self, ih]
    · have hfilter :
          Finset.univ.filter (fun x : Fin r => i < x ∧ x < m ∧ x.1 ≤ s + 1) =
            Finset.univ.filter (fun x : Fin r => i < x ∧ x < m ∧ x.1 ≤ s) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hix, hxm, hxs⟩
          have : i.1 < x.1 := hix
          have : x.1 < r := x.2
          have : x.1 ≠ s + 1 := by
            intro hEq
            exact hcond ⟨by omega, by omega⟩
          exact ⟨hix, hxm, by omega⟩
        · rintro ⟨hix, hxm, hxs⟩
          exact ⟨hix, hxm, by omega⟩
      simp only [hcond, ↓reduceDIte]
      rw [hfilter, ih]

/-- Final-step closed-form formula for `nakashimaL d i (r - 1) j` (`i < j`). -/
theorem nakashimaL_final_eq_sub_sum (d : Fin r → Fin r → ℕ) {i j : Fin r} (hij : i < j) :
    nakashimaL d i (r - 1) j =
      (d j i : ℤ) - ∑ k ∈ Finset.univ.filter (fun k : Fin r => i < k ∧ k < j),
        (nakashimaEps d k i : ℤ) * (d j k : ℤ) := by
  rw [nakashimaL_eq_sub_sum d hij (r - 1)]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, by omega⟩⟩

/-! ### Section 3: Elementary Matrices, Degree Matrix `σ`, and Recurrence -/

/-- Elementary lower unitriangular matrix `ℰ_i` in Nakashima's algorithm (Lemma 2.1). -/
def nakashimaElemMat (d : Fin r → Fin r → ℕ) (i : Fin r) : Matrix (Fin r) (Fin r) ℕ :=
  fun j k => if j = k then 1 else if k = i then nakashimaEps d j i else 0

/-- Entry formula for `nakashimaElemMat`. -/
@[simp]
theorem nakashimaElemMat_apply (d : Fin r → Fin r → ℕ) (i j k : Fin r) :
    nakashimaElemMat d i j k =
      if j = k then 1 else if k = i then nakashimaEps d j i else 0 := by
  rfl

/-- Left multiplication by `nakashimaElemMat d i` adds `ε_{j,i}` times row `i` to row `j`
for `i < j`, and leaves rows `j ≤ i` unchanged. -/
theorem nakashimaElemMat_mul_apply (d : Fin r → Fin r → ℕ) (i : Fin r)
    (M : Matrix (Fin r) (Fin r) ℕ) (j k : Fin r) :
    (nakashimaElemMat d i * M) j k =
      if i < j then M j k + nakashimaEps d j i * M i k else M j k := by
  rw [Matrix.mul_apply]
  by_cases hij : i < j
  · have hne : i ≠ j := ne_of_lt hij
    have hsum : ∑ m : Fin r, nakashimaElemMat d i j m * M m k =
        nakashimaElemMat d i j j * M j k + nakashimaElemMat d i j i * M i k := by
      rw [← Finset.sum_subset (s₁ := {j, i}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne.symm]
      · intro m _ hm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hjm : j ≠ m := Ne.symm hm.1
        have hmi : m ≠ i := hm.2
        simp [nakashimaElemMat_apply, hjm, hmi]
    simp only [hij, ↓reduceIte]
    rw [hsum]
    simp [nakashimaElemMat_apply, hne.symm]
  · simp only [hij, ↓reduceIte]
    have hji : j ≤ i := not_lt.mp hij
    have hsum : ∑ m : Fin r, nakashimaElemMat d i j m * M m k =
        nakashimaElemMat d i j j * M j k := by
      refine Finset.sum_eq_single j ?_ (by simp)
      intro m _ hmj
      have hjm : j ≠ m := Ne.symm hmj
      by_cases hmi : m = i
      · subst hmi
        simp [nakashimaElemMat_apply, hjm, nakashimaEps_eq_zero_of_le d hji]
      · simp [nakashimaElemMat_apply, hjm, hmi]
    rw [hsum]
    simp [nakashimaElemMat_apply]

/-- Partial left product `ℰ_{s-1} * ⋯ * ℰ_0` used to construct `nakashimaSigma`. -/
def nakashimaSigmaPrefix (d : Fin r → Fin r → ℕ) : ℕ → Matrix (Fin r) (Fin r) ℕ
  | 0 => 1
  | s + 1 =>
    if hs : s < r then
      nakashimaElemMat d ⟨s, hs⟩ * nakashimaSigmaPrefix d s
    else nakashimaSigmaPrefix d s

@[simp]
theorem nakashimaSigmaPrefix_zero (d : Fin r → Fin r → ℕ) :
    nakashimaSigmaPrefix d 0 = 1 := by
  rfl

theorem nakashimaSigmaPrefix_succ (d : Fin r → Fin r → ℕ) (s : ℕ) :
    nakashimaSigmaPrefix d (s + 1) =
      if hs : s < r then
        nakashimaElemMat d ⟨s, hs⟩ * nakashimaSigmaPrefix d s
      else nakashimaSigmaPrefix d s := by
  rfl

/-- Row `j` of `nakashimaSigmaPrefix d s` stabilizes for `j.1 ≤ s`. -/
theorem nakashimaSigmaPrefix_eq_of_le (d : Fin r → Fin r → ℕ) {j : Fin r} {s : ℕ}
    (hjs : j.1 ≤ s) (k : Fin r) :
    nakashimaSigmaPrefix d s j k = nakashimaSigmaPrefix d j.1 j k := by
  induction s with
  | zero =>
    have hj0 : j.1 = 0 := by omega
    rw [hj0]
  | succ t ih =>
    by_cases hjt : j.1 ≤ t
    · rw [nakashimaSigmaPrefix_succ]
      split_ifs with ht
      · rw [nakashimaElemMat_mul_apply]
        have hnot : ¬ (⟨t, ht⟩ : Fin r) < j := by
          change ¬ t < j.1
          omega
        simp only [hnot, ↓reduceIte]
        exact ih hjt
      · exact ih hjt
    · have hjeq : j.1 = t + 1 := by omega
      rw [hjeq]

/-- The degree matrix `σ = ℰ_{r-1} * ⋯ * ℰ_0` of Nakashima's algorithm (Lemma 2.1). -/
def nakashimaSigma (d : Fin r → Fin r → ℕ) : Matrix (Fin r) (Fin r) ℕ :=
  nakashimaSigmaPrefix d r

/-- Unfolding lemma for `nakashimaSigma`. -/
theorem nakashimaSigma_def (d : Fin r → Fin r → ℕ) :
    nakashimaSigma d = nakashimaSigmaPrefix d r := by
  rfl

/-- Row `j` of `nakashimaSigmaPrefix d s` equals row `j` of `nakashimaSigma d` once `j.1 ≤ s`. -/
theorem nakashimaSigmaPrefix_eq_sigma (d : Fin r → Fin r → ℕ) {j : Fin r} {s : ℕ}
    (hjs : j.1 ≤ s) (k : Fin r) :
    nakashimaSigmaPrefix d s j k = nakashimaSigma d j k := by
  rw [nakashimaSigma_def, nakashimaSigmaPrefix_eq_of_le d hjs,
    nakashimaSigmaPrefix_eq_of_le d (le_of_lt j.2)]

/-- `nakashimaSigmaPrefix d s` is strictly zero above the main diagonal. -/
theorem nakashimaSigmaPrefix_eq_zero_of_lt (d : Fin r → Fin r → ℕ) (s : ℕ) {j k : Fin r}
    (hjk : j < k) :
    nakashimaSigmaPrefix d s j k = 0 := by
  induction s generalizing j with
  | zero =>
    simp [ne_of_lt hjk]
  | succ t ih =>
    rw [nakashimaSigmaPrefix_succ]
    split_ifs with ht
    · rw [nakashimaElemMat_mul_apply]
      split_ifs with htj
      · have htk : (⟨t, ht⟩ : Fin r) < k := lt_trans htj hjk
        rw [ih hjk, ih htk, mul_zero, add_zero]
      · exact ih hjk
    · exact ih hjk

/-- `nakashimaSigma d` is lower triangular: `σ j k = 0` for `j < k`. -/
theorem nakashimaSigma_eq_zero_of_lt (d : Fin r → Fin r → ℕ) {j k : Fin r} (hjk : j < k) :
    nakashimaSigma d j k = 0 :=
  nakashimaSigmaPrefix_eq_zero_of_lt d r hjk

/-- `nakashimaSigmaPrefix d s` has ones on the main diagonal. -/
theorem nakashimaSigmaPrefix_diag (d : Fin r → Fin r → ℕ) (s : ℕ) (j : Fin r) :
    nakashimaSigmaPrefix d s j j = 1 := by
  induction s with
  | zero => simp
  | succ t ih =>
    rw [nakashimaSigmaPrefix_succ]
    split_ifs with ht
    · rw [nakashimaElemMat_mul_apply]
      split_ifs with htj
      · rw [ih, nakashimaSigmaPrefix_eq_zero_of_lt d t htj, mul_zero, add_zero]
      · exact ih
    · exact ih

/-- `nakashimaSigma d` has ones on the main diagonal: `σ j j = 1`. -/
@[simp]
theorem nakashimaSigma_diag (d : Fin r → Fin r → ℕ) (j : Fin r) :
    nakashimaSigma d j j = 1 :=
  nakashimaSigmaPrefix_diag d r j

/-- Step-by-step sum expansion for strictly lower-triangular entries of `nakashimaSigmaPrefix`. -/
private theorem nakashimaSigmaPrefix_lower_eq_sum (d : Fin r → Fin r → ℕ) (s : ℕ) {j k : Fin r}
    (hkj : k < j) :
    nakashimaSigmaPrefix d s j k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < s),
        nakashimaEps d j i * nakashimaSigma d i k := by
  induction s with
  | zero =>
    have hne : j ≠ k := ne_of_gt hkj
    simp [hne]
  | succ t ih =>
    rw [nakashimaSigmaPrefix_succ]
    by_cases ht : t < r
    · let p : Fin r := ⟨t, ht⟩
      simp only [ht, ↓reduceDIte]
      rw [nakashimaElemMat_mul_apply]
      by_cases hpj : p < j
      · by_cases hkp : k ≤ p
        · have hfilter :
              Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < t + 1) =
                insert p (Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < t)) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            constructor
            · rintro ⟨hki, hij, hit⟩
              by_cases h : i.1 = t
              · exact Or.inl h
              · exact Or.inr ⟨hki, hij, by omega⟩
            · rintro (h | ⟨hki, hij, hit⟩)
              · have hp1 : p.1 = t := rfl
                have hkp1 : k.1 ≤ p.1 := hkp
                have hpj1 : p.1 < j.1 := hpj
                exact ⟨show k.1 ≤ i.1 by omega, show i.1 < j.1 by omega, by omega⟩
              · exact ⟨hki, hij, by omega⟩
          have hnotmem : p ∉ Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < t) := by
            simp [p]
          change (if p < j then nakashimaSigmaPrefix d t j k +
              nakashimaEps d j p * nakashimaSigmaPrefix d t p k
            else nakashimaSigmaPrefix d t j k) = _
          simp only [hpj, ↓reduceIte]
          rw [ih, hfilter, Finset.sum_insert hnotmem,
            nakashimaSigmaPrefix_eq_sigma d (j := p) (s := t) (le_refl t), add_comm]
        · have hpk : p < k := lt_of_not_ge hkp
          have hfilter :
              Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < t + 1) =
                Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < t) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hki, hij, hit⟩
              have : t < k.1 := hpk
              have : k.1 ≤ i.1 := hki
              exact ⟨hki, hij, by omega⟩
            · rintro ⟨hki, hij, hit⟩
              exact ⟨hki, hij, by omega⟩
          change (if p < j then nakashimaSigmaPrefix d t j k +
              nakashimaEps d j p * nakashimaSigmaPrefix d t p k
            else nakashimaSigmaPrefix d t j k) = _
          simp only [hpj, ↓reduceIte]
          rw [nakashimaSigmaPrefix_eq_zero_of_lt d t hpk, mul_zero, add_zero, hfilter, ih]
      · have hfilter :
            Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < t + 1) =
              Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < t) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hki, hij, hit⟩
            have : j.1 ≤ t := not_lt.mp hpj
            have : i.1 < j.1 := hij
            exact ⟨hki, hij, by omega⟩
          · rintro ⟨hki, hij, hit⟩
            exact ⟨hki, hij, by omega⟩
        change (if p < j then nakashimaSigmaPrefix d t j k +
            nakashimaEps d j p * nakashimaSigmaPrefix d t p k
          else nakashimaSigmaPrefix d t j k) = _
        simp only [hpj, ↓reduceIte]
        rw [hfilter, ih]
    · have hfilter :
          Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < t + 1) =
            Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j ∧ i.1 < t) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by omega⟩⟩
      simp only [ht, ↓reduceDIte]
      rw [hfilter, ih]

/-- Key recurrence relation for strictly lower-triangular entries of `nakashimaSigma`:
for `k < j`, `σ j k = ∑_{k ≤ i < j} ε_{j,i} * σ i k`. -/
theorem nakashimaSigma_recurrence (d : Fin r → Fin r → ℕ) {j k : Fin r} (hkj : k < j) :
    nakashimaSigma d j k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j),
        nakashimaEps d j i * nakashimaSigma d i k := by
  rw [nakashimaSigma_def, nakashimaSigmaPrefix_lower_eq_sum d r hkj]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, i.2⟩⟩

/-- Uniqueness of a lower unitriangular matrix satisfying the linear recurrence determined by
`m`. -/
theorem lowerUnitriangular_eq_of_recurrence {σ₁ σ₂ : Matrix (Fin r) (Fin r) ℕ}
    {m : Fin r → Fin r → ℕ}
    (h1_diag : ∀ j, σ₁ j j = 1) (h1_upper : ∀ j k, j < k → σ₁ j k = 0)
    (h1_rec : ∀ j k, k < j →
      σ₁ j k = ∑ i ∈ Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j), m j i * σ₁ i k)
    (h2_diag : ∀ j, σ₂ j j = 1) (h2_upper : ∀ j k, j < k → σ₂ j k = 0)
    (h2_rec : ∀ j k, k < j →
      σ₂ j k = ∑ i ∈ Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j), m j i * σ₂ i k) :
    σ₁ = σ₂ := by
  have hrow : ∀ n (j : Fin r), j.1 = n → ∀ k, σ₁ j k = σ₂ j k := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j hjn k
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [h1_upper j k hjk, h2_upper j k hjk]
      · rw [h1_diag j, h2_diag j]
      · rw [h1_rec j k hkj, h2_rec j k hkj]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hij : i.1 < n := by
          have : i.1 < j.1 := hi.2
          omega
        rw [ih i.1 hij i rfl k]
  ext j k
  exact hrow j.1 j rfl k

/-- Characterization of `nakashimaSigma d`: any lower unitriangular matrix satisfying the
recurrence with coefficients `nakashimaEps d` equals `nakashimaSigma d`. -/
theorem nakashimaSigma_eq_of_recurrence (d : Fin r → Fin r → ℕ)
    {σ : Matrix (Fin r) (Fin r) ℕ}
    (hdiag : ∀ j, σ j j = 1) (hupper : ∀ j k, j < k → σ j k = 0)
    (hrec : ∀ j k, k < j →
      σ j k = ∑ i ∈ Finset.univ.filter (fun i : Fin r => k ≤ i ∧ i < j),
        nakashimaEps d j i * σ i k) :
    σ = nakashimaSigma d :=
  lowerUnitriangular_eq_of_recurrence hdiag hupper hrec
    (nakashimaSigma_diag d) (fun _ _ h => nakashimaSigma_eq_zero_of_lt d h)
    (fun _ _ h => nakashimaSigma_recurrence d h)

/-- Total degree vector `(deg Δ_1, ..., deg Δ_r)ᵀ = σ (1, ..., 1)ᵀ` (eq. (2.3)). -/
def nakashimaDegrees (d : Fin r → Fin r → ℕ) (j : Fin r) : ℕ :=
  ∑ k : Fin r, nakashimaSigma d j k

/-- Unfolding lemma for `nakashimaDegrees`. -/
theorem nakashimaDegrees_def (d : Fin r → Fin r → ℕ) (j : Fin r) :
    nakashimaDegrees d j = ∑ k : Fin r, nakashimaSigma d j k := by
  rfl

/-- Matrix-vector product form of `nakashimaDegrees`: `σ *ᵥ (fun _ => 1) = nakashimaDegrees d`. -/
theorem nakashimaSigma_mulVec_ones (d : Fin r → Fin r → ℕ) :
    nakashimaSigma d *ᵥ (fun _ => 1) = nakashimaDegrees d := by
  ext j
  simp [Matrix.mulVec, dotProduct, nakashimaDegrees]

/-! ### Section 4: Exponential Structure Constants (Remark 2.2) -/

/-- The exponential structure constants `d_{kj} = 2^(k - j)` for `j < k` (Remark 2.2). -/
def powTwoDimMat (r : ℕ) (k j : Fin r) : ℕ :=
  if j < k then 2 ^ (k.1 - j.1) else 0

/-- Unfolding lemma for `powTwoDimMat`. -/
theorem powTwoDimMat_def (r : ℕ) (k j : Fin r) :
    powTwoDimMat r k j = if j < k then 2 ^ (k.1 - j.1) else 0 := by
  rfl

@[simp]
theorem powTwoDimMat_of_lt {r : ℕ} {k j : Fin r} (hjk : j < k) :
    powTwoDimMat r k j = 2 ^ (k.1 - j.1) := by
  simp [powTwoDimMat, hjk]

@[simp]
theorem powTwoDimMat_of_le {r : ℕ} {k j : Fin r} (hkj : k ≤ j) :
    powTwoDimMat r k j = 0 := by
  have hnot : ¬ j < k := not_lt.mpr hkj
  simp [powTwoDimMat, hnot]

/-- Exact telescoping evaluation of `nakashimaL` for `powTwoDimMat`:
for `i.1 ≤ step < j.1`, `nakashimaL (powTwoDimMat r) i step j = 2^(j - step)`. -/
theorem nakashimaL_pow_two (r : ℕ) (i : Fin r) {step : ℕ} (hi : i.1 ≤ step) :
    ∀ j : Fin r, step < j.1 → nakashimaL (powTwoDimMat r) i step j = (2 : ℤ) ^ (j.1 - step) := by
  induction step with
  | zero =>
    intro j hj
    have hi0 : i.1 = 0 := by omega
    have hij : i < j := by change i.1 < j.1; omega
    simp only [nakashimaL_zero, hij, ↓reduceIte, powTwoDimMat_of_lt hij, hi0]
    norm_cast
  | succ s ih =>
    intro j hj
    by_cases his : i.1 ≤ s
    · have hs_lt_r : s + 1 < r := lt_trans hj j.2
      let k : Fin r := ⟨s + 1, hs_lt_r⟩
      have hprev_k : nakashimaL (powTwoDimMat r) i s k = (2 : ℤ) ^ (k.1 - s) :=
        ih his k (by simp [k])
      have hpos : 0 < nakashimaL (powTwoDimMat r) i s k := by
        rw [hprev_k]
        positivity
      have hprev_j : nakashimaL (powTwoDimMat r) i s j = (2 : ℤ) ^ (j.1 - s) :=
        ih his j (by omega)
      have hcond : i.1 < s + 1 ∧ s + 1 < r := ⟨by omega, hs_lt_r⟩
      have hkj : k < j := hj
      rw [nakashimaL_succ]
      simp only [hcond]
      change (if 0 < nakashimaL (powTwoDimMat r) i s k then
          nakashimaL (powTwoDimMat r) i s j -
            (if k < j then (powTwoDimMat r j k : ℤ) else 0)
        else nakashimaL (powTwoDimMat r) i s j) = _
      simp only [hpos, hkj, ↓reduceIte, hprev_j, powTwoDimMat_of_lt hkj]
      have hexp : j.1 - s = (j.1 - (s + 1)) + 1 := by omega
      have hkeq : k.1 = s + 1 := rfl
      rw [hkeq, hexp, pow_succ]
      push_cast
      ring
    · have hieq : i.1 = s + 1 := by omega
      have hij : i < j := by change i.1 < j.1; omega
      rw [nakashimaL_eq_of_le (powTwoDimMat r) i (by omega)]
      simp only [hij, ↓reduceIte, powTwoDimMat_of_lt hij, hieq]
      norm_cast

/-- For `d_{kj} = 2^(k - j)` (`j < k`), every subdiagonal indicator `ε_{ji}` equals `1`
(Remark 2.2). -/
theorem nakashimaEps_pow_two (r : ℕ) {i j : Fin r} (hij : i < j) :
    nakashimaEps (powTwoDimMat r) j i = 1 := by
  rw [nakashimaEps_eq_one_iff]
  refine ⟨hij, ?_⟩
  rw [nakashimaL_final_eq_pred (powTwoDimMat r) hij]
  have hval := nakashimaL_pow_two r i (step := j.1 - 1) (by omega) j (by omega)
  rw [hval]
  positivity

/-- Closed-form formula for the degree matrix `σ` when `d_{kj} = 2^(k - j)` (Remark 2.2):
`σ j k = 0` for `j < k`, `1` for `j = k`, and `2^(j - k - 1)` for `k < j`. -/
theorem nakashimaSigma_pow_two (r : ℕ) (j k : Fin r) :
    nakashimaSigma (powTwoDimMat r) j k =
      if j < k then 0 else if j = k then 1 else 2 ^ (j.1 - k.1 - 1) := by
  let σ : Matrix (Fin r) (Fin r) ℕ :=
    fun a b => if a < b then 0 else if a = b then 1 else 2 ^ (a.1 - b.1 - 1)
  have hEq : σ = nakashimaSigma (powTwoDimMat r) := by
    apply nakashimaSigma_eq_of_recurrence (powTwoDimMat r)
    · intro a; simp [σ]
    · intro a b hab; simp [σ, hab]
    · intro a b hba
      have hnotlt : ¬ a < b := not_lt.mpr (le_of_lt hba)
      have hne : a ≠ b := ne_of_gt hba
      simp only [σ, hnotlt, hne, ↓reduceIte]
      have hsum :
          ∑ i ∈ Finset.univ.filter (fun i : Fin r => b ≤ i ∧ i < a),
            nakashimaEps (powTwoDimMat r) a i * σ i b =
          ∑ m ∈ Finset.range (a.1 - b.1), if m = 0 then 1 else 2 ^ (m - 1) := by
        refine Finset.sum_nbij (fun i => i.1 - b.1) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_range]
          have : b.1 ≤ i.1 := hi.1
          have : i.1 < a.1 := hi.2
          omega
        · intro i₁ hi₁ i₂ hi₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          dsimp only at hEq
          ext
          have : b.1 ≤ i₁.1 := hi₁.1
          have : b.1 ≤ i₂.1 := hi₂.1
          omega
        · intro m hm
          simp only [Finset.mem_coe, Finset.mem_range] at hm
          have hlt : b.1 + m < r := lt_trans (by omega) a.2
          refine ⟨⟨b.1 + m, hlt⟩, ?_, by dsimp only; omega⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨show b.1 ≤ b.1 + m by omega, show b.1 + m < a.1 by omega⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [nakashimaEps_pow_two r hi.2, one_mul]
          have hnotlt' : ¬ i < b := not_lt.mpr hi.1
          simp only [σ, hnotlt', ↓reduceIte]
          by_cases hib : i = b
          · subst hib; simp
          · have hpos : i.1 - b.1 ≠ 0 := by
              have : b.1 ≤ i.1 := hi.1
              have : i.1 ≠ b.1 := fun h => hib (Fin.ext h)
              omega
            simp [hib, hpos]
      rw [hsum]
      have hgeom : ∀ n : ℕ, 0 < n →
          ∑ m ∈ Finset.range n, (if m = 0 then (1 : ℕ) else 2 ^ (m - 1)) = 2 ^ (n - 1) := by
        intro n hn
        induction n with
        | zero => omega
        | succ t ih =>
          cases t with
          | zero => simp
          | succ u =>
            rw [Finset.sum_range_succ, ih (by omega)]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have : 2 ^ u + 2 ^ u = 2 ^ (u + 1) := by ring
            exact this
      exact (hgeom (a.1 - b.1) (by have : b.1 < a.1 := hba; omega)).symm
  simpa [σ] using congrFun (congrFun hEq.symm j) k

/-- For `d_{kj} = 2^(k - j)`, the `j`-th basic relative invariant has degree `2^j` (0-indexed),
matching Remark 2.2 (`deg Δ_r = 2^(r - 1)` for `j = r - 1`). -/
theorem nakashimaDegrees_pow_two (r : ℕ) (j : Fin r) :
    nakashimaDegrees (powTwoDimMat r) j = 2 ^ j.1 := by
  rw [nakashimaDegrees_def]
  have hsum :
      ∑ k : Fin r, nakashimaSigma (powTwoDimMat r) j k =
        ∑ m ∈ Finset.range (j.1 + 1), if m = j.1 then 1 else 2 ^ (j.1 - m - 1) := by
    have hsub :
        ∑ k : Fin r, nakashimaSigma (powTwoDimMat r) j k =
          ∑ k ∈ Finset.univ.filter (fun k : Fin r => k ≤ j),
            nakashimaSigma (powTwoDimMat r) j k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k _ hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk
      exact nakashimaSigma_eq_zero_of_lt (powTwoDimMat r) hk
    rw [hsub]
    refine Finset.sum_nbij (fun k => k.1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      simp only [Finset.mem_range]
      have : k.1 ≤ j.1 := hk
      omega
    · intro k₁ _ k₂ _ hEq
      exact Fin.ext hEq
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨⟨m, lt_of_le_of_lt (by omega) j.2⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      change m ≤ j.1
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [nakashimaSigma_pow_two r j k]
      have hnotlt : ¬ j < k := not_lt.mpr hk
      simp only [hnotlt, ↓reduceIte]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : k.1 ≠ j.1 := fun h => hjk (Fin.ext h.symm)
        simp [hjk, hne]
  rw [hsum]
  have hpow : ∀ n : ℕ,
      ∑ m ∈ Finset.range (n + 1), (if m = n then (1 : ℕ) else 2 ^ (n - m - 1)) = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ t _ =>
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte]
      have hshift :
          ∑ m ∈ Finset.range (t + 1), (if m = t + 1 then (1 : ℕ) else 2 ^ (t + 1 - m - 1)) =
            ∑ m ∈ Finset.range (t + 1), 2 ^ (t - m) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_range] at hm
        have hne : m ≠ t + 1 := by omega
        simp only [hne, ↓reduceIte]
        congr 1
        omega
      rw [hshift]
      have hgeom : ∀ u : ℕ, ∑ m ∈ Finset.range (u + 1), 2 ^ (u - m) + 1 = 2 ^ (u + 1) := by
        intro u
        induction u with
        | zero => simp
        | succ v ihv =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
          have hstep : ∑ k ∈ Finset.range (v + 1), 2 ^ (v - k) + 2 ^ (v + 1) + 1 =
              (∑ k ∈ Finset.range (v + 1), 2 ^ (v - k) + 1) + 2 ^ (v + 1) := by ring
          rw [hstep, ihv]
          ring
      exact hgeom t
  exact hpow j.1

/-- Maximal degree `deg Δ_r = 2^(r - 1)` for `d_{kj} = 2^(k - j)` (Remark 2.2). -/
theorem nakashimaDegrees_pow_two_last {r : ℕ} (hr : 0 < r) :
    nakashimaDegrees (powTwoDimMat r) ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = 2 ^ (r - 1) :=
  nakashimaDegrees_pow_two r ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩

end NakashimaAlgorithm

end Papers.arxiv_2405_09089
