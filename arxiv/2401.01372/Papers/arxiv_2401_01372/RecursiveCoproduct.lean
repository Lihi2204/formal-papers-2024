module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import Papers.arxiv_2401_01372.ShuffleAlgebra
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recursive Coproduct and Shifted Coderivations on the MZV Shuffle Algebra

This module formalizes Section 2 of Li Guo, Wenchuan Hu, Hongyu Xiang, and Bin Zhang,
*Hopf algebras for the shuffle algebra and fractions from multiple zeta values*
(`arXiv:2401.01372`), under standard Lean axioms (excluding Theorem 2.5(ii), which is proved in
`DescentHopf.lean` once the Chen-fraction locality Hopf algebra descends):

## Main declarations

1. **Weight-increasing operators and non-derivation witness**: `incIndexAt`, `mzvDelta`, explicit
   evaluations on `[2, 1]`, and `mzvDelta_one_not_derivation`.
2. **Difference operators and commutation/generation properties**: `mzvP`, `mzvP_mzvVec_of_le`,
   `mzvP_mzvVec_succ_length`, `mzvP_mzvVec_eq_zero`, `mzvP_comm`, `mzvDelta_eq_sum_mzvP`,
   `mzvDelta_comm`, and `mzvVec_eq_prod_mzvP_replicate_one`.
3. **Shifted tensor and Koszul twist specialization**: `mzvShiftTensor`, `mzvCoprodStep`,
   `mzvShiftTensor_koszul_zero`, and `mzvCoprodStep_koszul_zero`.
4. **Recursive coproduct, shifted coderivation, well-definedness, and uniqueness**:
   `mzvCoprodStep_mzvP_comm`, `recCoprod`, `recCoprod_one`, `recCoprod_replicate_one`,
   `recCoprod_set_succ`, `recCoprod_comp_mzvP`, `recCoprod_comp_mzvDelta`, `recCoprod_unique`, and
   `recCoprod_eq_of_coderiv_delta` (`mzvCounit` and explicit Section 2 evaluations live in
   `DescentHopf.lean`).

## Source correspondence

- `Shuffle_Hopf_AlgebraMZV.tex` Section 2 (`L561–690, L731–779`): Equations `eq:deltadef`, `eq:pij`,
  `eq:ptos`, `eq:drecur`, `eq:ptos3`, `eq:pcomm`, `eq:dtop`, `eq:dcomm`, `eq:dalggen`,
  `eq:shiftten`, `eq:recop`, `eq:reccop3`, `eq:dalgrec`, `eq:dalgrec2`, Remark 2.1,
  Lemma `l:comm`, Definition `d:reccop`, Remark `rk:twist`, Theorem `thm:shuhopf`(`i:shuhopf1`),
  and Proposition `p:uniquecoproduct`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_01372

open scoped TensorProduct

/-! ### Part 1: Index Increment Helper and Weight-Increasing Linear Operators $\delta_i$ -/

/-- Increment the entry at position `r` of a positive index tuple `s` by `1`. -/
def incIndexAt (s : List ℕ+) (r : Fin s.length) : List ℕ+ :=
  s.set r.val (s[r] + 1)

theorem incIndexAt_def (s : List ℕ+) (r : Fin s.length) :
    incIndexAt s r = s.set r.val (s[r] + 1) := by rfl

@[simp, grind =] theorem length_incIndexAt (s : List ℕ+) (r : Fin s.length) :
    (incIndexAt s r).length = s.length := by
  simp [incIndexAt_def]

@[grind =] theorem indexDepth_eq_length (s : List ℕ+) :
    indexDepth s = s.length := by
  induction s with
  | nil => simp
  | cons a t ih => simp [ih]

@[grind =] theorem indexDepth_incIndexAt (s : List ℕ+) (r : Fin s.length) :
    indexDepth (incIndexAt s r) = indexDepth s := by
  simp [indexDepth_eq_length]

@[simp] theorem getElem_incIndexAt (s : List ℕ+) (r : Fin s.length) (j : ℕ)
    (hj : j < (incIndexAt s r).length) :
    (incIndexAt s r)[j] = if r.val = j then s[r] + 1 else s[j]'(by simpa using hj) := by
  simp [incIndexAt_def, List.getElem_set]

@[simp, grind =] theorem indexWeight_incIndexAt (s : List ℕ+) (r : Fin s.length) :
    indexWeight (incIndexAt s r) = indexWeight s + 1 := by
  rcases r with ⟨idx, hlt⟩
  induction s generalizing idx with
  | nil => nomatch hlt
  | cons a t ih =>
    cases idx with
    | zero =>
      simp only [incIndexAt_def, Fin.getElem_fin, List.getElem_cons_zero, List.set_cons_zero,
        indexWeight_cons, PNat.add_coe, PNat.val_ofNat]
      omega
    | succ k =>
      have hk : k < t.length := Nat.lt_of_succ_lt_succ hlt
      have hrec := ih k hk
      simp only [incIndexAt_def, Fin.getElem_fin, List.getElem_cons_succ, List.set_cons_succ,
        indexWeight_cons] at hrec ⊢
      omega

/-- Incrementing at two indices commutes regardless of whether the indices coincide or differ. -/
theorem incIndexAt_comm (s : List ℕ+) (r₁ r₂ : Fin s.length) :
    incIndexAt (incIndexAt s r₁) ⟨r₂.val, by simp⟩ =
      incIndexAt (incIndexAt s r₂) ⟨r₁.val, by simp⟩ := by
  apply List.ext_getElem (by simp)
  intro k hk₁ hk₂
  have hk : k < s.length := by simpa using hk₁
  by_cases h12 : r₁.val = r₂.val
  · have hr : r₁ = r₂ := Fin.ext h12
    subst hr; rfl
  · simp only [getElem_incIndexAt, Fin.getElem_fin]
    by_cases h1 : r₁.val = k
    · subst h1
      have h2 : r₂.val ≠ r₁.val := Ne.symm h12
      simp [h2]
    · by_cases h2 : r₂.val = k
      · subst h2
        simp [h1]
      · simp [h1, h2]

private noncomputable def mzvDeltaOnVec (i : ℤ) (s : List ℕ+) : MzvShuffleAlgebra :=
  if 1 ≤ i ∧ i ≤ (s.length : ℤ) then
    ∑ r : Fin s.length,
      if (r.val + 1 : ℤ) ≤ i then (s[r].val : ℚ) • mzvVec (incIndexAt s r) else 0
  else 0

/-- The weight-increasing linear operator $\delta_i : \mathcal{H}_{\mathbb{Z}_{\ge 1}} \to
\mathcal{H}_{\mathbb{Z}_{\ge 1}}$ (`i : ℤ`), vanishing for $i \le 0$, on $\mathbf{1}$, and when
$i > \mathrm{dep}(s)$, and sending $[s_1, \dots, s_k] \mapsto \sum_{j=1}^i s_j [s_1, \dots,
s_j + 1, \dots, s_k]$ for $1 \le i \le k$. -/
noncomputable def mzvDelta (i : ℤ) : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra :=
  mzvBasis.constr ℚ (mzvDeltaOnVec i)

theorem mzvDelta_def (i : ℤ) :
    mzvDelta i = mzvBasis.constr ℚ
      (fun s ↦ if 1 ≤ i ∧ i ≤ (s.length : ℤ) then
        ∑ r : Fin s.length,
          if (r.val + 1 : ℤ) ≤ i then (s[r].val : ℚ) • mzvVec (incIndexAt s r) else 0
      else 0) := by rfl

theorem mzvDelta_mzvVec (i : ℤ) (s : List ℕ+) :
    mzvDelta i (mzvVec s) =
      if 1 ≤ i ∧ i ≤ (s.length : ℤ) then
        ∑ r : Fin s.length,
          if (r.val + 1 : ℤ) ≤ i then (s[r].val : ℚ) • mzvVec (incIndexAt s r) else 0
      else 0 := by
  conv_lhs => rw [← mzvBasis_apply s, mzvDelta, Module.Basis.constr_basis, mzvDeltaOnVec]

@[simp, grind =] theorem mzvDelta_of_nonpos {i : ℤ} (hi : i ≤ 0) :
    mzvDelta i = 0 := by
  apply mzvBasis.ext; intro s
  rw [mzvBasis_apply, mzvDelta_mzvVec, LinearMap.zero_apply, ite_eq_right_iff]
  rintro ⟨h1, _⟩; omega

@[grind =] theorem mzvDelta_zero : mzvDelta 0 = 0 :=
  mzvDelta_of_nonpos le_rfl

@[simp, grind =] theorem mzvDelta_mzvVec_nil (i : ℤ) :
    mzvDelta i (mzvVec []) = 0 := by
  rw [mzvDelta_mzvVec, ite_eq_right_iff]
  rintro ⟨h1, h2⟩; simp at h2; omega

@[simp, grind =] theorem mzvDelta_one_elem (i : ℤ) :
    mzvDelta i (1 : MzvShuffleAlgebra) = 0 :=
  mzvDelta_mzvVec_nil i

theorem mzvDelta_mzvVec_of_le {i : ℤ} {s : List ℕ+} (h1 : 1 ≤ i) (h2 : i ≤ (s.length : ℤ)) :
    mzvDelta i (mzvVec s) =
      ∑ r : Fin s.length,
        if (r.val + 1 : ℤ) ≤ i then (s[r].val : ℚ) • mzvVec (incIndexAt s r) else 0 := by
  rw [mzvDelta_mzvVec, ite_eq_left ⟨h1, h2⟩]

theorem mzvDelta_mzvVec_of_gt_length {i : ℤ} {s : List ℕ+} (hi : (s.length : ℤ) < i) :
    mzvDelta i (mzvVec s) = 0 := by
  rw [mzvDelta_mzvVec, ite_eq_right_iff]
  rintro ⟨_, h2⟩; omega

/-- Explicit evaluation $\delta_1([2, 1]) = 2[3, 1]$. -/
theorem mzvDelta_one_two_one :
    mzvDelta 1 (mzvVec [2, 1]) = (2 : ℚ) • mzvVec [3, 1] := by
  rw [mzvDelta_mzvVec_of_le (by decide) (by decide)]
  change ∑ r : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, le_refl, ↓reduceIte, Fin.val_one,
    Nat.cast_one, show ¬ ((1 : ℤ) + 1 ≤ 1) by decide, add_zero]
  rfl

/-- Explicit evaluation $\delta_2([2, 1]) = 2[3, 1] + [2, 2]$. -/
theorem mzvDelta_two_two_one :
    mzvDelta 2 (mzvVec [2, 1]) = (2 : ℚ) • mzvVec [3, 1] + mzvVec [2, 2] := by
  rw [mzvDelta_mzvVec_of_le (by decide) (by decide)]
  change ∑ r : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, show (1 : ℤ) ≤ 2 by decide, ↓reduceIte,
    Fin.val_one, Nat.cast_one, show (1 : ℤ) + 1 ≤ 2 by decide]
  change (2 : ℚ) • mzvVec [3, 1] + (1 : ℚ) • mzvVec [2, 2] = _
  rw [one_smul]

/-- Explicit evaluation $\delta_3([2, 1]) = 0$. -/
theorem mzvDelta_three_two_one :
    mzvDelta 3 (mzvVec [2, 1]) = 0 :=
  mzvDelta_mzvVec_of_gt_length (by decide)

/-! ### Part 2: Non-Derivation Witness for $\delta_1$ -/

private lemma mzvDelta_one_singleton (a : ℕ+) :
    mzvDelta 1 (mzvVec [a]) = (a.val : ℚ) • mzvVec [a + 1] := by
  rw [mzvDelta_mzvVec_of_le le_rfl (by simp)]
  change ∑ r : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, le_refl, ↓reduceIte]
  rfl

private lemma mzvDelta_one_pair (a b : ℕ+) :
    mzvDelta 1 (mzvVec [a, b]) = (a.val : ℚ) • mzvVec [a + 1, b] := by
  rw [mzvDelta_mzvVec_of_le le_rfl (by simp)]
  change ∑ r : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add, le_refl, ↓reduceIte, Fin.val_one,
    Nat.cast_one, show ¬ ((1 : ℤ) + 1 ≤ 1) by decide, add_zero]
  rfl

/-- Evaluation $\delta_1([1] \overline{\sha} [1]) = 2[2, 1]$. -/
theorem mzvDelta_one_mul_one_one :
    mzvDelta 1 (mzvVec [1] * mzvVec [1]) = (2 : ℚ) • mzvVec [2, 1] := by
  rw [mzvVec_one_mul_one, map_smul, mzvDelta_one_pair]
  simp only [PNat.val_ofNat, Nat.cast_one, one_smul]
  rfl

/-- Evaluation $\delta_1([1]) \overline{\sha} [1] + [1] \overline{\sha} \delta_1([1])
= 4[2, 1] + 2[1, 2]$. -/
theorem mzvDelta_one_leibniz_rhs_one_one :
    mzvDelta 1 (mzvVec [1]) * mzvVec [1] + mzvVec [1] * mzvDelta 1 (mzvVec [1]) =
      (4 : ℚ) • mzvVec [2, 1] + (2 : ℚ) • mzvVec [1, 2] := by
  rw [mzvDelta_one_singleton, PNat.val_ofNat, Nat.cast_one, one_smul]
  change mzvVec [2] * mzvVec [1] + mzvVec [1] * mzvVec [2] = _
  rw [mul_comm (mzvVec [1]) (mzvVec [2]), mzvVec_two_mul_one]
  match_scalars <;> norm_num

/-- The operator $\delta_1$ is not a derivation on $(\mathcal{H}_{\mathbb{Z}_{\ge 1}},
\overline{\sha})$: $\delta_1([1] \overline{\sha} [1]) \ne \delta_1([1]) \overline{\sha} [1]
+ [1] \overline{\sha} \delta_1([1])$. -/
theorem mzvDelta_one_not_derivation :
    mzvDelta 1 (mzvVec [1] * mzvVec [1]) ≠
      mzvDelta 1 (mzvVec [1]) * mzvVec [1] + mzvVec [1] * mzvDelta 1 (mzvVec [1]) := by
  rw [mzvDelta_one_mul_one_one, mzvDelta_one_leibniz_rhs_one_one]
  intro h
  have hc := congrArg (fun x : MzvShuffleAlgebra ↦ x.toFinsupp [2, 1]) h
  simp only [MzvShuffleAlgebra.toFinsupp_add, MzvShuffleAlgebra.toFinsupp_smul, toFinsupp_mzvVec,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same] at hc
  rw [Finsupp.single_eq_of_ne (by decide : ([2, 1] : List ℕ+) ≠ [1, 2])] at hc
  norm_num at hc

/-! ### Part 3: Difference Operators $p_i = \delta_i - \delta_{i-1}$ and Commutation Properties -/

/-- The difference operator $p_i := \delta_i - \delta_{i - 1}$ (`i : ℤ`) on
`MzvShuffleAlgebra`. -/
noncomputable def mzvP (i : ℤ) : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra :=
  mzvDelta i - mzvDelta (i - 1)

theorem mzvP_def (i : ℤ) : mzvP i = mzvDelta i - mzvDelta (i - 1) := by rfl

@[simp] theorem mzvP_apply (i : ℤ) (x : MzvShuffleAlgebra) :
    mzvP i x = mzvDelta i x - mzvDelta (i - 1) x := by rfl

@[simp, grind =] theorem mzvP_of_nonpos {i : ℤ} (hi : i ≤ 0) :
    mzvP i = 0 := by
  rw [mzvP_def, mzvDelta_of_nonpos hi, mzvDelta_of_nonpos (by omega), sub_zero]

@[grind =] theorem mzvP_zero : mzvP 0 = 0 :=
  mzvP_of_nonpos le_rfl

@[grind =] theorem mzvP_mzvVec_nil (i : ℤ) :
    mzvP i (mzvVec []) = 0 := by
  simp

@[grind =] theorem mzvP_one_elem (i : ℤ) :
    mzvP i (1 : MzvShuffleAlgebra) = 0 := by
  simp

/-- For $1 \le i \le k$ (represented by `r : Fin s.length` with $i = r + 1$),
$p_{r + 1}([s_1, \dots, s_k]) = s_{r + 1} [s_1, \dots, s_{r + 1} + 1, \dots, s_k]$. -/
theorem mzvP_mzvVec_of_le (s : List ℕ+) (r : Fin s.length) :
    mzvP (r.val + 1 : ℤ) (mzvVec s) = (s[r].val : ℚ) • mzvVec (incIndexAt s r) := by
  rw [mzvP_apply, mzvDelta_mzvVec_of_le (by omega) (by have := r.isLt; omega), add_sub_cancel_right]
  rcases eq_or_lt_of_le (Nat.zero_le r.val) with hr0 | hrpos
  · rw [← hr0, CharP.cast_eq_zero, mzvDelta_zero, LinearMap.zero_apply, sub_zero,
      Finset.sum_eq_single r]
    · simp [← hr0]
    · intro j _ hj
      rw [ite_eq_right_iff]; intro hle
      have : j.val = 0 := by omega
      exact absurd (Fin.ext (this.trans hr0)) hj
    · intro hnot; exact absurd (Finset.mem_univ r) hnot
  · rw [mzvDelta_mzvVec_of_le (by omega) (by have := r.isLt; omega), ← Finset.sum_sub_distrib,
      Finset.sum_eq_single r]
    · have h2 : ¬ ((r.val + 1 : ℤ) ≤ (r.val : ℤ)) := by omega
      simp [h2]
    · intro j _ hj
      have hne : j.val ≠ r.val := fun h ↦ hj (Fin.ext h)
      have hiff : ((j.val + 1 : ℤ) ≤ (r.val + 1 : ℤ)) ↔ ((j.val + 1 : ℤ) ≤ (r.val : ℤ)) := by
        omega
      by_cases h : (j.val + 1 : ℤ) ≤ (r.val : ℤ)
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, sub_self]
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, sub_self]
    · intro hnot; exact absurd (Finset.mem_univ r) hnot

/-- At $i = k + 1$, $p_{k + 1}([s_1, \dots, s_k]) = -\sum_{j=1}^k s_j [s_1, \dots, s_j + 1,
\dots, s_k]$. -/
theorem mzvP_mzvVec_succ_length (s : List ℕ+) :
    mzvP (s.length + 1 : ℤ) (mzvVec s) =
      - ∑ r : Fin s.length, (s[r].val : ℚ) • mzvVec (incIndexAt s r) := by
  rw [mzvP_apply, mzvDelta_mzvVec_of_gt_length (by omega), zero_sub, add_sub_cancel_right]
  cases s with
  | nil => simp
  | cons a t =>
    rw [mzvDelta_mzvVec_of_le (by simp) le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ite_eq_left ?_
    have := r.isLt; omega

/-- Outside $1 \le i \le k + 1$ (namely $i \le 0$ or $i \ge k + 2$),
$p_i([s_1, \dots, s_k]) = 0$. -/
theorem mzvP_mzvVec_eq_zero {i : ℤ} {s : List ℕ+}
    (hi : i ≤ 0 ∨ (s.length + 2 : ℤ) ≤ i) :
    mzvP i (mzvVec s) = 0 := by
  rcases hi with hle | hge
  · rw [mzvP_of_nonpos hle, LinearMap.zero_apply]
  · rw [mzvP_apply, mzvDelta_mzvVec_of_gt_length (by omega),
      mzvDelta_mzvVec_of_gt_length (by omega), sub_self]

private def mzvPCoeff (k : ℕ) (i : ℤ) (r : Fin k) : ℚ :=
  if i = (r.val + 1 : ℤ) then 1 else if i = (k + 1 : ℤ) then -1 else 0

private lemma mzvP_mzvVec_eq_sum_coeff (i : ℤ) (s : List ℕ+) :
    mzvP i (mzvVec s) =
      ∑ r : Fin s.length,
        (mzvPCoeff s.length i r * (s[r].val : ℚ)) • mzvVec (incIndexAt s r) := by
  by_cases h1 : 1 ≤ i ∧ i ≤ (s.length : ℤ)
  · obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin s.length, i = (r₀.val + 1 : ℤ) :=
      ⟨⟨(i - 1).toNat, by omega⟩, by dsimp only; omega⟩
    rw [hr₀, mzvP_mzvVec_of_le, Finset.sum_eq_single r₀]
    · have : mzvPCoeff s.length (r₀.val + 1 : ℤ) r₀ = 1 := ite_eq_left rfl
      rw [this, one_mul]
    · intro r _ hr
      have hne1 : (r₀.val + 1 : ℤ) ≠ (r.val + 1 : ℤ) := by
        intro heq; apply hr; apply Fin.ext; omega
      have hne2 : (r₀.val + 1 : ℤ) ≠ (s.length + 1 : ℤ) := by have := r₀.isLt; omega
      simp [mzvPCoeff, hne1, hne2]
    · intro hnot; exact absurd (Finset.mem_univ r₀) hnot
  · by_cases h2 : i = (s.length + 1 : ℤ)
    · rw [h2, mzvP_mzvVec_succ_length, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hne : (s.length + 1 : ℤ) ≠ (r.val + 1 : ℤ) := by have := r.isLt; omega
      simp [mzvPCoeff, hne]
    · have hout : i ≤ 0 ∨ (s.length + 2 : ℤ) ≤ i := by omega
      rw [mzvP_mzvVec_eq_zero hout, eq_comm]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne1 : i ≠ (r.val + 1 : ℤ) := by have := r.isLt; omega
      simp [mzvPCoeff, hne1, h2]

/-- The operators $p_i$ and $p_j$ commute for all $i, j \in \mathbb{Z}$. -/
theorem mzvP_comm (i j : ℤ) :
    mzvP i ∘ₗ mzvP j = mzvP j ∘ₗ mzvP i := by
  apply mzvBasis.ext; intro s
  simp only [LinearMap.comp_apply, mzvBasis_apply]
  rw [mzvP_mzvVec_eq_sum_coeff j s, mzvP_mzvVec_eq_sum_coeff i s, map_sum, map_sum]
  have expand : ∀ (a b : ℤ) (r₁ : Fin s.length),
      mzvP a ((mzvPCoeff s.length b r₁ * (s[r₁].val : ℚ)) • mzvVec (incIndexAt s r₁)) =
        ∑ r₂ : Fin s.length,
          (mzvPCoeff s.length b r₁ * mzvPCoeff s.length a r₂ *
            ((s[r₁].val : ℚ) * (((incIndexAt s r₁)[r₂.val]'(by simp)).val : ℚ))) •
            mzvVec (incIndexAt (incIndexAt s r₁) ⟨r₂.val, by simp⟩) := by
    intro a b r₁
    rw [map_smul, mzvP_mzvVec_eq_sum_coeff a (incIndexAt s r₁), Finset.smul_sum]
    have hcongr := Fin.sum_congr'
      (fun r₂ : Fin (incIndexAt s r₁).length ↦
        (mzvPCoeff s.length b r₁ * (s[r₁].val : ℚ)) •
          ((mzvPCoeff (incIndexAt s r₁).length a r₂ * ((incIndexAt s r₁)[r₂].val : ℚ)) •
            mzvVec (incIndexAt (incIndexAt s r₁) r₂)))
      (length_incIndexAt s r₁).symm
    refine hcongr.symm.trans (Finset.sum_congr rfl fun r₂ _ ↦ ?_)
    have hc : mzvPCoeff (incIndexAt s r₁).length a (Fin.cast (length_incIndexAt s r₁).symm r₂) =
        mzvPCoeff s.length a r₂ := by
      simp only [mzvPCoeff, length_incIndexAt, Fin.val_cast]
    rw [smul_smul]
    congr 1
    rw [hc]
    simp only [Fin.getElem_fin, Fin.val_cast]
    ring
  simp only [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [incIndexAt_comm s r₂ r₁]
  congr 1
  have hprod : (s[r₂].val : ℚ) * (((incIndexAt s r₂)[r₁.val]'(by simp)).val : ℚ) =
      (s[r₁].val : ℚ) * (((incIndexAt s r₁)[r₂.val]'(by simp)).val : ℚ) := by
    simp only [getElem_incIndexAt]
    by_cases h : r₂.val = r₁.val
    · have hr : r₂ = r₁ := Fin.ext h
      subst hr; simp
    · have h' : r₁.val ≠ r₂.val := Ne.symm h
      simp [h, h', mul_comm]
  rw [hprod]; ring

/-- Pointwise commutation $p_i(p_j(x)) = p_j(p_i(x))$ for all $i, j \in \mathbb{Z}$. -/
theorem mzvP_comm_apply (i j : ℤ) (x : MzvShuffleAlgebra) :
    mzvP i (mzvP j x) = mzvP j (mzvP i x) :=
  DFunLike.congr_fun (mzvP_comm i j) x

/-- Telescoping recovery $\delta_i = \sum_{j=1}^i p_j$ for all $i \in \mathbb{Z}$ (with empty sum
when $i \le 0$, indexed over `Finset.Icc (1 : ℕ) i.toNat`). -/
theorem mzvDelta_eq_sum_mzvP (i : ℤ) :
    mzvDelta i = ∑ j ∈ Finset.Icc (1 : ℕ) i.toNat, mzvP (j : ℤ) := by
  rcases le_or_gt i 0 with hi | hi
  · have h0 : i.toNat = 0 := Int.toNat_of_nonpos hi
    rw [mzvDelta_of_nonpos hi, h0, Finset.Icc_eq_empty (by decide), Finset.sum_empty]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨i.toNat, by omega⟩
    rw [Int.toNat_natCast]
    induction n with
    | zero => omega
    | succ m ihm =>
      by_cases hm : m = 0
      · subst hm
        simp [mzvP_def]
      · have hpos : 0 < (m : ℤ) := by omega
        have hIcc : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ← ihm hpos, mzvP_def]
        have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [hsub, sub_add_cancel]

/-- The operators $\delta_i$ and $\delta_j$ commute for all $i, j \in \mathbb{Z}$. -/
theorem mzvDelta_comm (i j : ℤ) :
    mzvDelta i ∘ₗ mzvDelta j = mzvDelta j ∘ₗ mzvDelta i := by
  rw [mzvDelta_eq_sum_mzvP i, mzvDelta_eq_sum_mzvP j]
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  exact mzvP_comm_apply (a : ℤ) (b : ℤ) x

/-- Pointwise commutation $\delta_i(\delta_j(x)) = \delta_j(\delta_i(x))$. -/
theorem mzvDelta_comm_apply (i j : ℤ) (x : MzvShuffleAlgebra) :
    mzvDelta i (mzvDelta j x) = mzvDelta j (mzvDelta i x) :=
  DFunLike.congr_fun (mzvDelta_comm i j) x

private lemma mzvP_pow_mzvVec_of_eq_one (n : ℕ) :
    ∀ (s : List ℕ+) (r : Fin s.length), s[r] = 1 →
      ((mzvP (r.val + 1 : ℤ)) ^ n) (mzvVec s) =
        (n.factorial : ℚ) • mzvVec (s.set r.val (Nat.toPNat (n + 1) (Nat.succ_pos n))) := by
  induction n with
  | zero =>
    intro s r hr
    simp only [pow_zero, one_apply_eq_self, Nat.factorial_zero, Nat.cast_one, one_smul]
    have h1 : Nat.toPNat 1 (Nat.succ_pos 0) = s[r] := by rw [hr]; rfl
    rw [h1, Fin.getElem_fin, List.set_getElem_self]
  | succ m ihm =>
    intro s r hr
    rw [pow_succ', mul_apply_eq_comp, ihm s r hr, map_smul]
    let v : ℕ+ := Nat.toPNat (m + 1) (Nat.succ_pos m)
    let s' : List ℕ+ := s.set r.val v
    let r' : Fin s'.length := ⟨r.val, by simp [s']⟩
    have heq_idx : (r.val + 1 : ℤ) = (r'.val + 1 : ℤ) := rfl
    rw [heq_idx, mzvP_mzvVec_of_le s' r', smul_smul]
    have hget : s'[r'] = v := by
      change (s.set r.val v)[r.val]'(by simp) = v
      simp
    have hval : (s'[r'].val : ℚ) = ((m + 1 : ℕ) : ℚ) := by
      rw [hget]; rfl
    have hinc : incIndexAt s' r' = s.set r.val (Nat.toPNat (m + 1 + 1) (Nat.succ_pos (m + 1))) := by
      rw [incIndexAt_def, hget]
      change (s.set r.val v).set r.val (v + 1) = _
      rw [List.set_set]
      congr 2
    rw [hval, hinc, Nat.factorial_succ, Nat.cast_mul, mul_comm ((m.factorial : ℚ))]

/-- Generation of every basis element from $[1, \dots, 1]$ by powers of $p_1, \dots, p_k$:
$$[s_1, \dots, s_k] = \left(\prod_{r=1}^k (s_r - 1)!\right)^{-1}
  (p_1^{s_1 - 1} \cdots p_k^{s_k - 1})([1, \dots, 1]).$$ -/
theorem mzvVec_eq_prod_mzvP_replicate_one (s : List ℕ+) :
    mzvVec s =
      (∏ r : Fin s.length, ((s[r].val - 1).factorial : ℚ))⁻¹ •
        ((List.ofFn fun r : Fin s.length ↦ (mzvP (r.val + 1 : ℤ)) ^ (s[r].val - 1)).prod
          (mzvVec (List.replicate s.length 1))) := by
  suffices hprod :
      ((List.ofFn fun r : Fin s.length ↦ (mzvP (r.val + 1 : ℤ)) ^ (s[r].val - 1)).prod
        (mzvVec (List.replicate s.length 1))) =
        (∏ r : Fin s.length, ((s[r].val - 1).factorial : ℚ)) • mzvVec s by
    rw [hprod, smul_smul, inv_mul_cancel₀, one_smul]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hstep : ∀ (m : ℕ) (hm : m ≤ s.length),
      ((List.ofFn fun i : Fin m ↦
          (mzvP ((s.length - m + i.val : ℕ) + 1 : ℤ)) ^
            ((s[s.length - m + i.val]'(by omega)).val - 1)).prod
        (mzvVec (List.replicate s.length 1))) =
        (∏ i : Fin m, (((s[s.length - m + i.val]'(by omega)).val - 1).factorial : ℚ)) •
          mzvVec (List.replicate (s.length - m) 1 ++ s.drop (s.length - m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [List.drop_length]
    | succ m ih =>
      intro hm
      have hm_le : m ≤ s.length := Nat.le_of_succ_le hm
      rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
      have hshift : (List.ofFn fun i : Fin m ↦
          (mzvP ((s.length - (m + 1) + (i.succ : ℕ) : ℕ) + 1 : ℤ)) ^
            ((s[s.length - (m + 1) + (i.succ : ℕ)]'(by omega)).val - 1)) =
          (List.ofFn fun i : Fin m ↦
          (mzvP ((s.length - m + i.val : ℕ) + 1 : ℤ)) ^
            ((s[s.length - m + i.val]'(by omega)).val - 1)) := by
        congr 1; ext i
        have hidx : s.length - (m + 1) + (i.succ : ℕ) = s.length - m + i.val := by
          simp only [Fin.val_succ]; omega
        simp only [hidx]
      rw [hshift, ih hm_le, map_smul]
      let pos := s.length - (m + 1)
      let cur := List.replicate (s.length - m) (1 : ℕ+) ++ s.drop (s.length - m)
      have hcur_len : cur.length = s.length := by
        simp only [cur, List.length_append, List.length_replicate, List.length_drop]
        omega
      let rpos : Fin cur.length := ⟨pos, by omega⟩
      have hcur_one : cur[rpos] = 1 := by
        change cur[pos]'(by omega) = 1
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have hp := mzvP_pow_mzvVec_of_eq_one ((s[pos]'(by omega)).val - 1) cur rpos hcur_one
      have hhead :
          ((mzvP ((s.length - (m + 1) + (0 : Fin (m + 1)).val : ℕ) + 1 : ℤ)) ^
            ((s[s.length - (m + 1) + (0 : Fin (m + 1)).val]'(by omega)).val - 1)) (mzvVec cur) =
          ((mzvP (rpos.val + 1 : ℤ)) ^ ((s[pos]'(by omega)).val - 1)) (mzvVec cur) := by
        simp [pos, rpos]
      rw [hhead, hp, smul_smul, Fin.prod_univ_succ]
      congr 1
      · simp only [Fin.val_zero, Nat.add_zero]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hidx : s.length - (m + 1) + (i.succ : ℕ) = s.length - m + i.val := by
          simp only [Fin.val_succ]; omega
        simp only [hidx]
      · congr 1
        have htoPNat : Nat.toPNat ((s[pos]'(by omega)).val - 1 + 1) (Nat.succ_pos _) =
            s[pos]'(by omega) := by
          apply PNat.eq
          change (s[pos]'(by omega)).val - 1 + 1 = (s[pos]'(by omega)).val
          have := (s[pos]'(by omega)).pos; omega
        rw [htoPNat]
        apply List.ext_getElem
        · simp only [List.length_set, hcur_len, List.length_append, List.length_replicate,
            List.length_drop]
          omega
        · intro k hk₁ hk₂
          have hk : k < s.length := by
            rw [List.length_set, hcur_len] at hk₁; exact hk₁
          rw [List.getElem_set]
          by_cases heq : rpos.val = k
          · have hkp : k = pos := heq.symm
            subst hkp
            rw [ite_eq_left rfl, List.getElem_append_right (by dsimp only [pos]; simp)]
            simp only [List.length_replicate, List.getElem_drop]
            congr 1; dsimp only [pos]; omega
          · rw [ite_eq_right heq]
            have hk_ne : k ≠ pos := fun h ↦ heq h.symm
            by_cases hlt : k < pos
            · rw [List.getElem_append_left (by simp; dsimp only [pos] at hlt; omega),
                List.getElem_append_left (by simp; dsimp only [pos] at hlt; omega)]
              simp
            · have hgt : s.length - m ≤ k := by dsimp only [pos] at hlt hk_ne; omega
              rw [List.getElem_append_right (by simp; omega),
                List.getElem_append_right (by simp; omega)]
              simp only [List.length_replicate, List.getElem_drop]
              congr 1; omega
  have hfull := hstep s.length le_rfl
  simp only [Nat.sub_self, Nat.zero_add, List.replicate_zero, List.nil_append,
    List.drop_zero] at hfull
  exact hfull

/-! ### Part 4: Shifted Tensor $A \mathbin{\text{\textcircled{s}}} f_i$ and Koszul Twist -/

private noncomputable def mzvShiftTensorBilin
    (A : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra)
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ) :
    MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra →ₗ[ℚ]
      MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra :=
  mzvBasis.constr ℚ fun s ↦
    LinearMap.lTensor MzvShuffleAlgebra (f (i - (indexDepth s : ℤ))) ∘ₗ
      TensorProduct.mk ℚ MzvShuffleAlgebra MzvShuffleAlgebra (A (mzvVec s))

/-- The shifted tensor linear operator $A \mathbin{\text{\textcircled{s}}} f_i$ on
$\mathcal{H}_{\mathbb{Z}_{\ge 1}} \otimes_{\mathbb{Q}} \mathcal{H}_{\mathbb{Z}_{\ge 1}}$, sending
$[\vec{s}] \otimes [\vec{t}] \mapsto A([\vec{s}]) \otimes f_{i - \mathrm{dep}(\vec{s})}([\vec{t}])$.
-/
noncomputable def mzvShiftTensor
    (A : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra)
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ) :
    MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra →ₗ[ℚ]
      MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra :=
  TensorProduct.lift (mzvShiftTensorBilin A f i)

theorem mzvShiftTensor_def
    (A : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra)
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ) :
    mzvShiftTensor A f i =
      TensorProduct.lift (mzvBasis.constr ℚ fun s ↦
        LinearMap.lTensor MzvShuffleAlgebra (f (i - (indexDepth s : ℤ))) ∘ₗ
          TensorProduct.mk ℚ MzvShuffleAlgebra MzvShuffleAlgebra (A (mzvVec s))) := by rfl

@[simp, grind =] theorem mzvShiftTensor_tmul_mzvVec_left
    (A : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra)
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ)
    (s : List ℕ+) (y : MzvShuffleAlgebra) :
    mzvShiftTensor A f i (mzvVec s ⊗ₜ[ℚ] y) =
      A (mzvVec s) ⊗ₜ[ℚ] f (i - (indexDepth s : ℤ)) y := by
  rw [mzvShiftTensor, TensorProduct.lift.tmul, ← mzvBasis_apply s, mzvShiftTensorBilin,
    Module.Basis.constr_basis, mzvBasis_apply]
  rfl

theorem mzvShiftTensor_tmul_mzvVec
    (A : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra)
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ)
    (s t : List ℕ+) :
    mzvShiftTensor A f i (mzvVec s ⊗ₜ[ℚ] mzvVec t) =
      A (mzvVec s) ⊗ₜ[ℚ] f (i - (indexDepth s : ℤ)) (mzvVec t) :=
  mzvShiftTensor_tmul_mzvVec_left A f i s (mzvVec t)

@[simp, grind =] theorem mzvShiftTensor_tmul_one_left
    (A : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra)
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ)
    (y : MzvShuffleAlgebra) :
    mzvShiftTensor A f i ((1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] y) =
      A 1 ⊗ₜ[ℚ] f i y := by
  rw [mzvShuffle_one_def, mzvShiftTensor_tmul_mzvVec_left, indexDepth_nil,
    CharP.cast_eq_zero, sub_zero]

private lemma mzvTensor_ext {M : Type*} [AddCommGroup M] [Module ℚ M]
    {L₁ L₂ : MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra →ₗ[ℚ] M}
    (h : ∀ s t : List ℕ+, L₁ (mzvVec s ⊗ₜ[ℚ] mzvVec t) = L₂ (mzvVec s ⊗ₜ[ℚ] mzvVec t)) :
    L₁ = L₂ := by
  apply TensorProduct.ext
  apply mzvBasis.ext; intro s
  apply mzvBasis.ext; intro t
  rw [mzvBasis_apply, mzvBasis_apply]
  exact h s t

/-- The shifted coderivation operator $\mathrm{id} \mathbin{\text{\textcircled{s}}} f_i +
f_i \otimes \mathrm{id}$ on $\mathcal{H}_{\mathbb{Z}_{\ge 1}} \otimes_{\mathbb{Q}}
\mathcal{H}_{\mathbb{Z}_{\ge 1}}$. -/
noncomputable def mzvCoprodStep
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ) :
    MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra →ₗ[ℚ]
      MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra :=
  mzvShiftTensor LinearMap.id f i + LinearMap.rTensor MzvShuffleAlgebra (f i)

theorem mzvCoprodStep_def
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ) :
    mzvCoprodStep f i =
      mzvShiftTensor LinearMap.id f i + LinearMap.rTensor MzvShuffleAlgebra (f i) := by rfl

@[simp] theorem mzvCoprodStep_apply
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ)
    (z : MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra) :
    mzvCoprodStep f i z =
      mzvShiftTensor LinearMap.id f i z + LinearMap.rTensor MzvShuffleAlgebra (f i) z := by rfl

@[grind =] theorem mzvCoprodStep_tmul_mzvVec_left
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ)
    (s : List ℕ+) (y : MzvShuffleAlgebra) :
    mzvCoprodStep f i (mzvVec s ⊗ₜ[ℚ] y) =
      mzvVec s ⊗ₜ[ℚ] f (i - (indexDepth s : ℤ)) y + f i (mzvVec s) ⊗ₜ[ℚ] y := by
  simp [mzvCoprodStep_apply]

@[grind =] theorem mzvCoprodStep_tmul_one_left
    (f : ℤ → MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra) (i : ℤ)
    (y : MzvShuffleAlgebra) :
    mzvCoprodStep f i ((1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] y) =
      (1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] f i y + f i 1 ⊗ₜ[ℚ] y := by
  simp [mzvCoprodStep_apply]

/-- Specialization of $\mathrm{id} \mathbin{\text{\textcircled{s}}} f_0$ to the alternating
family $f_i = (-1)^i d$, recovering the Koszul-signed operator $\omega \otimes d$:
$(\mathrm{id} \mathbin{\text{\textcircled{s}}} f_0)([\vec{s}] \otimes y) =
(-1)^{\mathrm{dep}(\vec{s})} ([\vec{s}] \otimes d(y))$. -/
theorem mzvShiftTensor_koszul_zero
    (d : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra)
    (s : List ℕ+) (y : MzvShuffleAlgebra) :
    mzvShiftTensor LinearMap.id (fun i : ℤ ↦ ((-1 : ℚ) ^ i) • d) 0 (mzvVec s ⊗ₜ[ℚ] y) =
      ((-1 : ℚ) ^ indexDepth s) • (mzvVec s ⊗ₜ[ℚ] d y) := by
  rw [mzvShiftTensor_tmul_mzvVec_left, LinearMap.id_apply, zero_sub, LinearMap.smul_apply,
    TensorProduct.tmul_smul]
  congr 1
  rw [zpow_neg, zpow_natCast]
  rcases Nat.even_or_odd' (indexDepth s) with ⟨k, hk | hk⟩
  · rw [hk, pow_mul]; norm_num
  · rw [hk, pow_add, pow_mul]; norm_num

/-- Specialization of $\mathrm{id} \mathbin{\text{\textcircled{s}}} f_0 + f_0 \otimes \mathrm{id}$
to $f_i = (-1)^i d$, recovering the Koszul tensor product differential
$\bar{d} = \omega \otimes d + d \otimes \mathrm{id}$. -/
theorem mzvCoprodStep_koszul_zero
    (d : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra)
    (s : List ℕ+) (y : MzvShuffleAlgebra) :
    mzvCoprodStep (fun i : ℤ ↦ ((-1 : ℚ) ^ i) • d) 0 (mzvVec s ⊗ₜ[ℚ] y) =
      ((-1 : ℚ) ^ indexDepth s) • (mzvVec s ⊗ₜ[ℚ] d y) + d (mzvVec s) ⊗ₜ[ℚ] y := by
  rw [mzvCoprodStep_apply, mzvShiftTensor_koszul_zero, LinearMap.rTensor_tmul, zpow_zero,
    one_smul]

/-! ### Part 5: Recursive Coproduct $\Delta_{\ge 1}$, Shifted Coderivation, and Uniqueness -/

/-- Commutativity $(\mathrm{id} \mathbin{\text{\textcircled{s}}} p_i)
(\mathrm{id} \mathbin{\text{\textcircled{s}}} p_j) =
(\mathrm{id} \mathbin{\text{\textcircled{s}}} p_j)
(\mathrm{id} \mathbin{\text{\textcircled{s}}} p_i)$ for all $i, j \in \mathbb{Z}$. -/
theorem mzvShiftTensor_id_mzvP_comm (i j : ℤ) :
    mzvShiftTensor LinearMap.id mzvP i ∘ₗ mzvShiftTensor LinearMap.id mzvP j =
      mzvShiftTensor LinearMap.id mzvP j ∘ₗ mzvShiftTensor LinearMap.id mzvP i := by
  apply mzvTensor_ext; intro s t
  simp only [LinearMap.comp_apply, mzvShiftTensor_tmul_mzvVec_left, LinearMap.id_apply]
  rw [mzvP_comm_apply]

/-- Commutativity $(\mathrm{id} \mathbin{\text{\textcircled{s}}} p_i)(p_j \otimes \mathrm{id}) =
(p_j \otimes \mathrm{id})(\mathrm{id} \mathbin{\text{\textcircled{s}}} p_i)$ for all
$i, j \in \mathbb{Z}$, using depth invariance of $p_j$. -/
theorem mzvShiftTensor_id_comp_rTensor_mzvP (i j : ℤ) :
    mzvShiftTensor LinearMap.id mzvP i ∘ₗ LinearMap.rTensor MzvShuffleAlgebra (mzvP j) =
      LinearMap.rTensor MzvShuffleAlgebra (mzvP j) ∘ₗ mzvShiftTensor LinearMap.id mzvP i := by
  apply mzvTensor_ext; intro s t
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, mzvShiftTensor_tmul_mzvVec_left,
    LinearMap.id_apply]
  rw [mzvP_mzvVec_eq_sum_coeff j s, TensorProduct.sum_tmul, map_sum]
  conv_rhs => rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← TensorProduct.smul_tmul', map_smul, mzvShiftTensor_tmul_mzvVec_left, LinearMap.id_apply,
    indexDepth_incIndexAt, ← TensorProduct.smul_tmul']

/-- Commutativity $(p_i \otimes \mathrm{id})(p_j \otimes \mathrm{id}) =
(p_j \otimes \mathrm{id})(p_i \otimes \mathrm{id})$ for all $i, j \in \mathbb{Z}$. -/
theorem rTensor_mzvP_comm (i j : ℤ) :
    LinearMap.rTensor MzvShuffleAlgebra (mzvP i) ∘ₗ
        LinearMap.rTensor MzvShuffleAlgebra (mzvP j) =
      LinearMap.rTensor MzvShuffleAlgebra (mzvP j) ∘ₗ
        LinearMap.rTensor MzvShuffleAlgebra (mzvP i) := by
  apply mzvTensor_ext; intro s t
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul]
  rw [mzvP_comm_apply]

/-- The shifted coderivation step operators $\mathrm{id} \mathbin{\text{\textcircled{s}}} p_i +
p_i \otimes \mathrm{id}$ commute pairwise for all $i, j \in \mathbb{Z}$. -/
theorem mzvCoprodStep_mzvP_comm (i j : ℤ) :
    mzvCoprodStep mzvP i ∘ₗ mzvCoprodStep mzvP j =
      mzvCoprodStep mzvP j ∘ₗ mzvCoprodStep mzvP i := by
  simp only [mzvCoprodStep_def, LinearMap.add_comp, LinearMap.comp_add]
  rw [mzvShiftTensor_id_mzvP_comm i j, mzvShiftTensor_id_comp_rTensor_mzvP i j,
    ← mzvShiftTensor_id_comp_rTensor_mzvP j i, rTensor_mzvP_comm i j]
  abel

private lemma commute_mzvCoprodStep_mzvP (i j : ℤ) :
    Commute (mzvCoprodStep mzvP i) (mzvCoprodStep mzvP j) :=
  mzvCoprodStep_mzvP_comm i j

private lemma list_ofFn_pow_succ_at {M : Type*} [Monoid M] (n : ℕ)
    (T : Fin n → M) (hcomm : ∀ i j, Commute (T i) (T j))
    (e : Fin n → ℕ) (r₀ : Fin n) :
    (List.ofFn fun r : Fin n ↦ T r ^ (if r = r₀ then e r + 1 else e r)).prod =
      T r₀ * (List.ofFn fun r : Fin n ↦ T r ^ e r).prod := by
  induction n with
  | zero => exact r₀.elim0
  | succ m ihm =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    refine Fin.cases ?_ (fun r' ↦ ?_) r₀
    · simp only [↓reduceIte, Fin.succ_ne_zero]
      rw [pow_succ', mul_assoc]
    · have h0ne : (0 : Fin (m + 1)) ≠ r'.succ := (Fin.succ_ne_zero r').symm
      simp only [h0ne, ↓reduceIte, Fin.succ_inj]
      have hrec := ihm (fun i ↦ T i.succ) (fun i j ↦ hcomm i.succ j.succ)
        (fun i ↦ e i.succ) r'
      rw [hrec, ← mul_assoc, ((hcomm 0 r'.succ).pow_left (e 0)).eq, mul_assoc]

private noncomputable def recCoprodBase (k : ℕ) :
    MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra :=
  ∑ j ∈ Finset.range (k + 1),
    mzvVec (List.replicate j 1) ⊗ₜ[ℚ] mzvVec (List.replicate (k - j) 1)

/-- The recursive coproduct $\Delta_{\ge 1} : \mathcal{H}_{\mathbb{Z}_{\ge 1}} \to
\mathcal{H}_{\mathbb{Z}_{\ge 1}} \otimes_{\mathbb{Q}} \mathcal{H}_{\mathbb{Z}_{\ge 1}}$, defined
on the basis `mzvBasis` via the commuting shifted coderivation operators
$\mathrm{id} \mathbin{\text{\textcircled{s}}} p_r + p_r \otimes \mathrm{id}$ applied to the
deconcatenation of $[1, \dots, 1]$. -/
noncomputable def recCoprod :
    MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra :=
  mzvBasis.constr ℚ fun s ↦
    (∏ r : Fin s.length, ((s[r].val - 1).factorial : ℚ))⁻¹ •
      ((List.ofFn fun r : Fin s.length ↦
          (mzvCoprodStep mzvP (r.val + 1 : ℤ)) ^ (s[r].val - 1)).prod
        (recCoprodBase s.length))

theorem recCoprod_def :
    recCoprod = mzvBasis.constr ℚ fun s ↦
      (∏ r : Fin s.length, ((s[r].val - 1).factorial : ℚ))⁻¹ •
        ((List.ofFn fun r : Fin s.length ↦
            (mzvCoprodStep mzvP (r.val + 1 : ℤ)) ^ (s[r].val - 1)).prod
          (∑ j ∈ Finset.range (s.length + 1),
            mzvVec (List.replicate j 1) ⊗ₜ[ℚ] mzvVec (List.replicate (s.length - j) 1))) := by
  rfl

/-- Explicit closed-form action of `recCoprod` on a basis index `mzvVec s` via powers of
`mzvCoprodStep mzvP`. -/
theorem recCoprod_mzvVec_eq_prod (s : List ℕ+) :
    recCoprod (mzvVec s) =
      (∏ r : Fin s.length, ((s[r].val - 1).factorial : ℚ))⁻¹ •
        ((List.ofFn fun r : Fin s.length ↦
            (mzvCoprodStep mzvP (r.val + 1 : ℤ)) ^ (s[r].val - 1)).prod
          (∑ j ∈ Finset.range (s.length + 1),
            mzvVec (List.replicate j 1) ⊗ₜ[ℚ] mzvVec (List.replicate (s.length - j) 1))) := by
  conv_lhs => rw [← mzvBasis_apply s, recCoprod, Module.Basis.constr_basis, recCoprodBase]

@[simp, grind =] theorem recCoprod_mzvVec_nil :
    recCoprod (mzvVec []) = mzvVec [] ⊗ₜ[ℚ] mzvVec [] := by
  rw [recCoprod_mzvVec_eq_prod]
  simp

/-- Base clause $\Delta_{\ge 1}(\mathbf{1}) = \mathbf{1} \otimes \mathbf{1}$. -/
@[simp, grind =] theorem recCoprod_one :
    recCoprod 1 = 1 ⊗ₜ[ℚ] 1 :=
  recCoprod_mzvVec_nil

/-- Depth-base clause $\Delta_{\ge 1}([\{1\}^k]) = \sum_{j=0}^k [\{1\}^j] \otimes [\{1\}^{k-j}]$. -/
theorem recCoprod_replicate_one (k : ℕ) :
    recCoprod (mzvVec (List.replicate k 1)) =
      ∑ j ∈ Finset.range (k + 1),
        mzvVec (List.replicate j 1) ⊗ₜ[ℚ] mzvVec (List.replicate (k - j) 1) := by
  rw [recCoprod_mzvVec_eq_prod]
  have hlen : (List.replicate k (1 : ℕ+)).length = k := List.length_replicate
  have hfact : (∏ r : Fin (List.replicate k (1 : ℕ+)).length,
      (((List.replicate k (1 : ℕ+))[r].val - 1).factorial : ℚ)) = 1 := by
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simp
  have hlist : (List.ofFn fun r : Fin (List.replicate k (1 : ℕ+)).length ↦
      (mzvCoprodStep mzvP (r.val + 1 : ℤ)) ^
        ((List.replicate k (1 : ℕ+))[r].val - 1)).prod = 1 := by
    have hrep : (List.ofFn fun r : Fin (List.replicate k (1 : ℕ+)).length ↦
        (mzvCoprodStep mzvP (r.val + 1 : ℤ)) ^
          ((List.replicate k (1 : ℕ+))[r].val - 1)) =
        List.replicate (List.replicate k (1 : ℕ+)).length 1 := by
      apply List.ext_getElem (by simp)
      intro i hi₁ hi₂
      simp
    rw [hrep, List.prod_replicate, one_pow]
  rw [hfact, inv_one, one_smul, hlist, one_apply_eq_self, hlen]

/-- Recursive step clause: for any $s \in \mathbb{Z}_{\ge 1}^k$ and $r \in \{0, \dots, k - 1\}$,
$$\Delta_{\ge 1}([s_1, \dots, s_{r+1} + 1, \dots, s_k]) =
  \frac{1}{s_{r+1}} (\mathrm{id} \mathbin{\text{\textcircled{s}}} p_{r+1}
  + p_{r+1} \otimes \mathrm{id}) \Delta_{\ge 1}([s_1, \dots, s_k]).$$ -/
theorem recCoprod_set_succ (s : List ℕ+) (r₀ : Fin s.length) :
    recCoprod (mzvVec (incIndexAt s r₀)) =
      (s[r₀].val : ℚ)⁻¹ • mzvCoprodStep mzvP (r₀.val + 1 : ℤ) (recCoprod (mzvVec s)) := by
  rw [recCoprod_mzvVec_eq_prod, recCoprod_mzvVec_eq_prod, map_smul, smul_smul]
  have hlen : (incIndexAt s r₀).length = s.length := length_incIndexAt s r₀
  let castFin : Fin s.length ≃ Fin (incIndexAt s r₀).length := finCongr hlen.symm
  have hprod_eq : (∏ r : Fin (incIndexAt s r₀).length,
      (((incIndexAt s r₀)[r].val - 1).factorial : ℚ)) =
      (s[r₀].val : ℚ) * ∏ r : Fin s.length, ((s[r].val - 1).factorial : ℚ) := by
    rw [← Equiv.prod_comp castFin]
    have hsplit : ∀ r : Fin s.length,
        (((incIndexAt s r₀)[castFin r].val - 1).factorial : ℚ) =
          (if r = r₀ then (s[r₀].val : ℚ) else 1) * ((s[r].val - 1).factorial : ℚ) := by
      intro r
      have hget : (incIndexAt s r₀)[castFin r] =
          if r₀.val = r.val then s[r₀] + 1 else s[r] := by
        change (incIndexAt s r₀)[r.val]'(by simp) = _
        rw [getElem_incIndexAt]
        rfl
      rw [hget]
      by_cases hr : r = r₀
      · subst hr
        rw [ite_eq_left rfl, ite_eq_left rfl, PNat.add_coe, PNat.val_ofNat, Nat.add_sub_cancel]
        obtain ⟨m, hm⟩ : ∃ m, s[r].val = m + 1 := ⟨s[r].val - 1, (Nat.sub_add_cancel s[r].pos).symm⟩
        rw [hm, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      · have hval_ne : r₀.val ≠ r.val := fun h ↦ hr (Fin.ext h.symm)
        rw [ite_eq_right hval_ne, ite_eq_right hr, one_mul]
    simp only [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hop_eq :
      (List.ofFn fun r : Fin (incIndexAt s r₀).length ↦
        (mzvCoprodStep mzvP (r.val + 1 : ℤ)) ^ ((incIndexAt s r₀)[r].val - 1)) =
      (List.ofFn fun r : Fin s.length ↦
        (mzvCoprodStep mzvP (r.val + 1 : ℤ)) ^
          (if r = r₀ then (s[r].val - 1) + 1 else s[r].val - 1)) := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk₁ hk₂
    simp only [List.getElem_ofFn]
    congr 1
    change ((incIndexAt s r₀)[k]'(by simpa [hlen] using hk₂)).val - 1 = _
    rw [getElem_incIndexAt]
    by_cases hk : r₀.val = k
    · have hfin : (⟨k, by simpa using hk₂⟩ : Fin s.length) = r₀ := Fin.ext hk.symm
      rw [ite_eq_left hk, ite_eq_left hfin, hfin, PNat.add_coe, PNat.val_ofNat]
      have := s[r₀].pos; omega
    · have hfin : (⟨k, by simpa using hk₂⟩ : Fin s.length) ≠ r₀ :=
        fun h ↦ hk (congrArg Fin.val h.symm)
      rw [ite_eq_right hk, ite_eq_right hfin]; rfl
  rw [hprod_eq, mul_inv, mul_comm ((s[r₀].val : ℚ)⁻¹), hop_eq,
    list_ofFn_pow_succ_at s.length (fun r ↦ mzvCoprodStep mzvP (r.val + 1 : ℤ))
      (fun r₁ r₂ ↦ commute_mzvCoprodStep_mzvP _ _) (fun r ↦ s[r].val - 1) r₀,
    mul_apply_eq_comp]
  simp only [hlen]

private lemma mzvCoprodStep_mzvDelta_eq_sum_mzvP (i : ℤ) :
    mzvCoprodStep mzvDelta i =
      ∑ j ∈ Finset.Icc (1 : ℕ) i.toNat, mzvCoprodStep mzvP (j : ℤ) := by
  apply mzvTensor_ext; intro s t
  simp only [mzvCoprodStep_tmul_mzvVec_left, LinearMap.sum_apply, Finset.sum_add_distrib,
    ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
  congr 1
  · congr 1
    set d := indexDepth s
    rcases le_or_gt (i - (d : ℤ)) 0 with hle | hgt
    · rw [mzvDelta_of_nonpos hle, LinearMap.zero_apply, eq_comm]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hjd : (j : ℤ) - (d : ℤ) ≤ 0 := by omega
      rw [mzvP_of_nonpos hjd, LinearMap.zero_apply]
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨i.toNat, by omega⟩
      have hdn : d < n := by omega
      have hsub_toNat : ((n : ℤ) - (d : ℤ)).toNat = n - d := by omega
      rw [mzvDelta_eq_sum_mzvP, hsub_toNat, Int.toNat_natCast]
      have hsplit : Finset.Icc (1 : ℕ) n =
          Finset.Icc (1 : ℕ) d ∪ Finset.Icc (d + 1) n := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) d) (Finset.Icc (d + 1) n) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj, LinearMap.sum_apply]
      have hzero : ∑ x ∈ Finset.Icc (1 : ℕ) d, mzvP ((x : ℤ) - (d : ℤ)) (mzvVec t) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_Icc] at hx
        rw [mzvP_of_nonpos (by omega), LinearMap.zero_apply]
      rw [hzero, zero_add]
      have hbij : Finset.Icc (d + 1) n =
          (Finset.Icc (1 : ℕ) (n - d)).map ⟨(· + d), add_left_injective d⟩ := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_map]
        refine ⟨fun ⟨hx1, hx2⟩ ↦ ⟨x - d, ⟨by omega, by omega⟩, ?_⟩,
          fun ⟨u, ⟨hu1, hu2⟩, hux⟩ ↦ ?_⟩
        · change x - d + d = x; omega
        · change u + d = x at hux; exact ⟨by omega, by omega⟩
      rw [hbij, Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 2
      change (u : ℤ) = ((u + d : ℕ) : ℤ) - (d : ℤ)
      push_cast; ring
  · rw [mzvDelta_eq_sum_mzvP i, LinearMap.sum_apply]

private lemma mzvCoprodStep_mzvP_eq_sub_mzvDelta (i : ℤ) :
    mzvCoprodStep mzvP i = mzvCoprodStep mzvDelta i - mzvCoprodStep mzvDelta (i - 1) := by
  apply mzvTensor_ext; intro s t
  simp only [mzvCoprodStep_tmul_mzvVec_left, LinearMap.sub_apply, mzvP_apply,
    TensorProduct.tmul_sub, TensorProduct.sub_tmul]
  have hshift : i - (indexDepth s : ℤ) - 1 = i - 1 - (indexDepth s : ℤ) := by ring
  rw [hshift, sub_add_sub_comm]

private lemma recCoprod_mzvP_replicate_one (k : ℕ) (i : ℤ) :
    recCoprod (mzvP i (mzvVec (List.replicate k 1))) =
      mzvCoprodStep mzvP i (recCoprod (mzvVec (List.replicate k 1))) := by
  cases k with
  | zero =>
    simp [List.replicate_zero]
  | succ m =>
    set k := m + 1
    by_cases h1 : 1 ≤ i ∧ i ≤ (k : ℤ)
    · have hlen : (List.replicate k (1 : ℕ+)).length = k := List.length_replicate
      let r₀ : Fin (List.replicate k (1 : ℕ+)).length := ⟨(i - 1).toNat, by rw [hlen]; omega⟩
      have hi_eq : i = (r₀.val + 1 : ℤ) := by dsimp only [r₀]; omega
      have hs1 : ((List.replicate k (1 : ℕ+))[r₀].val : ℚ) = 1 := by simp [r₀]
      rw [hi_eq, mzvP_mzvVec_of_le, hs1, one_smul, recCoprod_set_succ, hs1, inv_one, one_smul]
    · by_cases h2 : i = (k + 1 : ℤ)
      · have hlen : (List.replicate k (1 : ℕ+)).length = k := List.length_replicate
        rw [h2]
        have hp_succ : mzvP ((k : ℤ) + 1) (mzvVec (List.replicate k 1)) =
            - ∑ r : Fin (List.replicate k (1 : ℕ+)).length,
                ((List.replicate k (1 : ℕ+))[r].val : ℚ) •
                  mzvVec (incIndexAt (List.replicate k 1) r) := by
          simpa [hlen] using mzvP_mzvVec_succ_length (List.replicate k (1 : ℕ+))
        rw [hp_succ, map_neg, map_sum]
        have hstep_each : ∀ r : Fin (List.replicate k (1 : ℕ+)).length,
            recCoprod (((List.replicate k (1 : ℕ+))[r].val : ℚ) •
              mzvVec (incIndexAt (List.replicate k 1) r)) =
              mzvCoprodStep mzvP (r.val + 1 : ℤ) (recCoprod (mzvVec (List.replicate k 1))) := by
          intro r
          have hs1 : ((List.replicate k (1 : ℕ+))[r].val : ℚ) = 1 := by simp
          rw [hs1, one_smul, recCoprod_set_succ, hs1, inv_one, one_smul]
        simp only [hstep_each]
        have hsum_cast :
            (∑ r : Fin (List.replicate k (1 : ℕ+)).length,
              mzvCoprodStep mzvP (r.val + 1 : ℤ) (recCoprod (mzvVec (List.replicate k 1)))) =
            ∑ r : Fin k,
              mzvCoprodStep mzvP (r.val + 1 : ℤ) (recCoprod (mzvVec (List.replicate k 1))) :=
          Fin.sum_congr' (fun r ↦ mzvCoprodStep mzvP (r.val + 1 : ℤ)
            (recCoprod (mzvVec (List.replicate k 1)))) hlen
        have hfin_eq_icc : (∑ r : Fin k, mzvCoprodStep mzvP (r.val + 1 : ℤ)
            (recCoprod (mzvVec (List.replicate k 1)))) =
            mzvCoprodStep mzvDelta (k : ℤ) (recCoprod (mzvVec (List.replicate k 1))) := by
          rw [mzvCoprodStep_mzvDelta_eq_sum_mzvP, Int.toNat_natCast, LinearMap.sum_apply,
            Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ mzvCoprodStep mzvP ((r : ℤ) + 1)
              (recCoprod (mzvVec (List.replicate k 1)))) k]
          have hbij : Finset.Icc (1 : ℕ) k =
              (Finset.range k).map ⟨(· + 1), add_left_injective 1⟩ := by
            ext u; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
            refine ⟨fun ⟨hu1, hu2⟩ ↦ ⟨u - 1, ⟨by omega, ?_⟩⟩, fun ⟨a, ha, hau⟩ ↦ ?_⟩
            · change u - 1 + 1 = u; omega
            · change a + 1 = u at hau; exact ⟨by omega, by omega⟩
          rw [hbij, Finset.sum_map]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          change mzvCoprodStep mzvP ((x : ℤ) + 1) _ =
            mzvCoprodStep mzvP (((x + 1 : ℕ) : ℤ)) _
          push_cast; rfl
        rw [hsum_cast, hfin_eq_icc, recCoprod_replicate_one, map_sum, map_sum,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        simp only [mzvCoprodStep_tmul_mzvVec_left, indexDepth_eq_length, List.length_replicate]
        have hp_right : mzvP ((k + 1 : ℤ) - (j : ℤ)) (mzvVec (List.replicate (k - j) 1)) =
            - mzvDelta ((k : ℤ) - (j : ℤ)) (mzvVec (List.replicate (k - j) 1)) := by
          have hsub : (k : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) := by omega
          have hsub1 : (k + 1 : ℤ) - (j : ℤ) = ((k - j : ℕ) : ℤ) + 1 := by omega
          rw [hsub, hsub1, mzvP_apply, add_sub_cancel_right,
            mzvDelta_mzvVec_of_gt_length (by simp), zero_sub]
        have hp_left : mzvP (k + 1 : ℤ) (mzvVec (List.replicate j 1)) =
            - mzvDelta (k : ℤ) (mzvVec (List.replicate j 1)) := by
          by_cases hjk : j = k
          · subst hjk
            rw [mzvP_apply, add_sub_cancel_right,
              mzvDelta_mzvVec_of_gt_length (by simp), zero_sub]
          · rw [mzvP_mzvVec_eq_zero (Or.inr (by simp; omega)),
              mzvDelta_mzvVec_of_gt_length (by simp; omega), neg_zero]
        rw [hp_right, hp_left, TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_add]
      · have hout : i ≤ 0 ∨ ((List.replicate k (1 : ℕ+)).length + 2 : ℤ) ≤ i := by
          rw [List.length_replicate]; omega
        rw [mzvP_mzvVec_eq_zero hout, map_zero, recCoprod_replicate_one, map_sum, eq_comm]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [mzvCoprodStep_tmul_mzvVec_left, indexDepth_eq_length, List.length_replicate]
        have h_right : mzvP (i - (j : ℤ)) (mzvVec (List.replicate (k - j) 1)) = 0 := by
          apply mzvP_mzvVec_eq_zero
          rw [List.length_replicate]
          rcases hout with hle | hge
          · exact Or.inl (by omega)
          · rw [List.length_replicate] at hge
            exact Or.inr (by omega)
        have h_left : mzvP i (mzvVec (List.replicate j 1)) = 0 := by
          apply mzvP_mzvVec_eq_zero
          rw [List.length_replicate]
          rcases hout with hle | hge
          · exact Or.inl hle
          · rw [List.length_replicate] at hge
            exact Or.inr (by omega)
        rw [h_right, h_left, TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]

private noncomputable def mzvDepthSubmodule (k : ℕ) : Submodule ℚ MzvShuffleAlgebra :=
  Submodule.span ℚ {x | ∃ t : List ℕ+, t.length = k ∧ x = mzvVec t}

private lemma mzvVec_mem_mzvDepthSubmodule (t : List ℕ+) :
    mzvVec t ∈ mzvDepthSubmodule t.length :=
  Submodule.subset_span ⟨t, rfl, rfl⟩

private lemma mzvP_mem_mzvDepthSubmodule (i : ℤ) {k : ℕ} {x : MzvShuffleAlgebra}
    (hx : x ∈ mzvDepthSubmodule k) : mzvP i x ∈ mzvDepthSubmodule k := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨t, rfl, rfl⟩
    rw [mzvP_mzvVec_eq_sum_coeff]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_
    simpa [length_incIndexAt] using mzvVec_mem_mzvDepthSubmodule (incIndexAt t r)
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro q a _ ha; rw [map_smul]; exact Submodule.smul_mem _ q ha

private lemma recCoprod_mzvP_of_mem_depth {k : ℕ} (r : Fin k) {x : MzvShuffleAlgebra}
    (hx : x ∈ mzvDepthSubmodule k) :
    recCoprod (mzvP (r.val + 1 : ℤ) x) = mzvCoprodStep mzvP (r.val + 1 : ℤ) (recCoprod x) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨t, ht, rfl⟩
    let r' : Fin t.length := ⟨r.val, ht ▸ r.isLt⟩
    have hr_eq : (r.val + 1 : ℤ) = (r'.val + 1 : ℤ) := rfl
    rw [hr_eq, mzvP_mzvVec_of_le t r', map_smul, recCoprod_set_succ t r', smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr t[r'].ne_zero), one_smul]
  · simp
  · intro a b _ _ ha hb; simp only [map_add, ha, hb]
  · intro q a _ ha; simp only [map_smul, ha]

private lemma recCoprod_pow_mzvP_of_mem_depth {k : ℕ} (r : Fin k) (e : ℕ)
    {x : MzvShuffleAlgebra} (hx : x ∈ mzvDepthSubmodule k) :
    recCoprod (((mzvP (r.val + 1 : ℤ)) ^ e) x) =
      ((mzvCoprodStep mzvP (r.val + 1 : ℤ)) ^ e) (recCoprod x) ∧
      ((mzvP (r.val + 1 : ℤ)) ^ e) x ∈ mzvDepthSubmodule k := by
  induction e with
  | zero => simp [hx]
  | succ m ihm =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      recCoprod_mzvP_of_mem_depth r ihm.2, ihm.1]
    exact ⟨rfl, mzvP_mem_mzvDepthSubmodule _ ihm.2⟩

private lemma list_prod_mzvP_mem_depth {k : ℕ} (L : List (Fin k × ℕ))
    {x : MzvShuffleAlgebra} (hx : x ∈ mzvDepthSubmodule k) :
    (L.map fun q ↦ (mzvP (q.1.val + 1 : ℤ)) ^ q.2).prod x ∈ mzvDepthSubmodule k := by
  induction L with
  | nil => simpa using hx
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    exact (recCoprod_pow_mzvP_of_mem_depth q.1 q.2 ih).2

private lemma recCoprod_list_prod_mzvP_of_mem_depth {k : ℕ} (L : List (Fin k × ℕ))
    {x : MzvShuffleAlgebra} (hx : x ∈ mzvDepthSubmodule k) :
    recCoprod ((L.map fun p ↦ (mzvP (p.1.val + 1 : ℤ)) ^ p.2).prod x) =
      (L.map fun p ↦ (mzvCoprodStep mzvP (p.1.val + 1 : ℤ)) ^ p.2).prod (recCoprod x) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    have hps_mem := list_prod_mzvP_mem_depth ps hx
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [(recCoprod_pow_mzvP_of_mem_depth p.1 p.2 hps_mem).1, ih]

/-- Shifted coderivation identity for $p_i$:
$\Delta_{\ge 1} \circ p_i = (\mathrm{id} \mathbin{\text{\textcircled{s}}} p_i +
p_i \otimes \mathrm{id}) \circ \Delta_{\ge 1}$ for all $i \in \mathbb{Z}$. -/
theorem recCoprod_comp_mzvP (i : ℤ) :
    recCoprod ∘ₗ mzvP i = mzvCoprodStep mzvP i ∘ₗ recCoprod := by
  apply mzvBasis.ext; intro s
  simp only [LinearMap.comp_apply, mzvBasis_apply]
  let k := s.length
  let L : List (Fin k × ℕ) := List.ofFn fun r : Fin k ↦ (r, s[r].val - 1)
  have hP_eq : (List.ofFn fun r : Fin s.length ↦ (mzvP (r.val + 1 : ℤ)) ^ (s[r].val - 1)) =
      L.map fun p ↦ (mzvP (p.1.val + 1 : ℤ)) ^ p.2 := by
    simp [L, k, List.map_ofFn, Function.comp_def]
  have hcomm_P : Commute (mzvP i)
      ((L.map fun p ↦ (mzvP (p.1.val + 1 : ℤ)) ^ p.2).prod) := by
    refine Commute.list_prod_right _ _ fun u hu ↦ ?_
    rcases List.mem_map.mp hu with ⟨p, _, rfl⟩
    exact Commute.pow_right (mzvP_comm i (p.1.val + 1 : ℤ)) p.2
  have hcomm_Step : Commute (mzvCoprodStep mzvP i)
      ((L.map fun p ↦ (mzvCoprodStep mzvP (p.1.val + 1 : ℤ)) ^ p.2).prod) := by
    refine Commute.list_prod_right _ _ fun u hu ↦ ?_
    rcases List.mem_map.mp hu with ⟨p, _, rfl⟩
    exact Commute.pow_right (commute_mzvCoprodStep_mzvP i (p.1.val + 1 : ℤ)) p.2
  conv_lhs => rw [mzvVec_eq_prod_mzvP_replicate_one s]
  conv_rhs => rw [mzvVec_eq_prod_mzvP_replicate_one s]
  rw [hP_eq, map_smul, map_smul, map_smul, map_smul]
  congr 1
  have h1 : mzvP i (((L.map fun p ↦ (mzvP (p.1.val + 1 : ℤ)) ^ p.2).prod)
      (mzvVec (List.replicate k 1))) =
      ((L.map fun p ↦ (mzvP (p.1.val + 1 : ℤ)) ^ p.2).prod)
        (mzvP i (mzvVec (List.replicate k 1))) := by
    rw [← mul_apply_eq_comp, hcomm_P.eq, mul_apply_eq_comp]
  have hmem_base : mzvVec (List.replicate k 1) ∈ mzvDepthSubmodule k := by
    simpa using mzvVec_mem_mzvDepthSubmodule (List.replicate k 1)
  rw [show s.length = k from rfl, h1,
    recCoprod_list_prod_mzvP_of_mem_depth L (mzvP_mem_mzvDepthSubmodule i hmem_base),
    recCoprod_mzvP_replicate_one k i,
    recCoprod_list_prod_mzvP_of_mem_depth L hmem_base,
    ← mul_apply_eq_comp, ← hcomm_Step.eq, mul_apply_eq_comp]

/-- Pointwise shifted coderivation identity for $p_i$. -/
theorem recCoprod_mzvP_apply (i : ℤ) (x : MzvShuffleAlgebra) :
    recCoprod (mzvP i x) = mzvCoprodStep mzvP i (recCoprod x) :=
  DFunLike.congr_fun (recCoprod_comp_mzvP i) x

/-- Shifted coderivation identity for $\delta_i$:
$\Delta_{\ge 1} \circ \delta_i = (\mathrm{id} \mathbin{\text{\textcircled{s}}} \delta_i +
\delta_i \otimes \mathrm{id}) \circ \Delta_{\ge 1}$ for all $i \in \mathbb{Z}$. -/
theorem recCoprod_comp_mzvDelta (i : ℤ) :
    recCoprod ∘ₗ mzvDelta i = mzvCoprodStep mzvDelta i ∘ₗ recCoprod := by
  rw [mzvDelta_eq_sum_mzvP i, mzvCoprodStep_mzvDelta_eq_sum_mzvP i]
  apply LinearMap.ext; intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, recCoprod_mzvP_apply]

/-- Pointwise shifted coderivation identity for $\delta_i$. -/
theorem recCoprod_mzvDelta_apply (i : ℤ) (x : MzvShuffleAlgebra) :
    recCoprod (mzvDelta i x) = mzvCoprodStep mzvDelta i (recCoprod x) :=
  DFunLike.congr_fun (recCoprod_comp_mzvDelta i) x

private lemma length_le_indexWeight (s : List ℕ+) : s.length ≤ indexWeight s := by
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, indexWeight_cons]
    have := a.pos; omega

private lemma eq_replicate_one_of_indexWeight_eq_length {s : List ℕ+}
    (h : indexWeight s = s.length) : s = List.replicate s.length 1 := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    simp only [indexWeight_cons, List.length_cons] at h
    have ht_le := length_le_indexWeight t
    have ha_val : a.val = 1 := by
      have ha_pos := a.pos
      omega
    have ha1 : a = 1 := PNat.eq ha_val
    have ht_eq : indexWeight t = t.length := by omega
    rw [ha1, List.length_cons, List.replicate_succ]
    exact congrArg (1 :: ·) (ih ht_eq)

private lemma indexWeight_le_length_of_forall_lt_two (s : List ℕ+)
    (h : ∀ r : Fin s.length, s[r].val < 2) : indexWeight s ≤ s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha : a.val ≤ 1 := by
      have h0 := h ⟨0, Nat.succ_pos _⟩
      change a.val < 2 at h0
      omega
    have ht : indexWeight t ≤ t.length := by
      refine ih fun r ↦ ?_
      have hsucc := h r.succ
      simpa using hsucc
    simp only [indexWeight_cons, List.length_cons]; omega

private lemma exists_gt_one_of_length_lt_indexWeight {s : List ℕ+}
    (h : s.length < indexWeight s) : ∃ r : Fin s.length, 2 ≤ s[r].val := by
  by_contra! hle
  have heq : indexWeight s = s.length :=
    le_antisymm (indexWeight_le_length_of_forall_lt_two s hle) (length_le_indexWeight s)
  omega

/-- Any linear map $D : \mathcal{H}_{\mathbb{Z}_{\ge 1}} \to \mathcal{H}_{\mathbb{Z}_{\ge 1}}
\otimes_{\mathbb{Q}} \mathcal{H}_{\mathbb{Z}_{\ge 1}}$ satisfying the depth-base deconcatenation
clause on $[\{1\}^k]$ and the recursion step for $p_{r+1}$ coincides with `recCoprod`. -/
theorem recCoprod_eq_of_recursion
    (D : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra)
    (hrep : ∀ k : ℕ, D (mzvVec (List.replicate k 1)) =
      ∑ j ∈ Finset.range (k + 1),
        mzvVec (List.replicate j 1) ⊗ₜ[ℚ] mzvVec (List.replicate (k - j) 1))
    (hstep : ∀ (s : List ℕ+) (r : Fin s.length),
      D (mzvVec (incIndexAt s r)) =
        (s[r].val : ℚ)⁻¹ • mzvCoprodStep mzvP (r.val + 1 : ℤ) (D (mzvVec s))) :
    D = recCoprod := by
  apply mzvBasis.ext; intro s
  rw [mzvBasis_apply]
  suffices h : ∀ n : ℕ, ∀ t : List ℕ+, indexWeight t - t.length = n →
      D (mzvVec t) = recCoprod (mzvVec t) from h (indexWeight s - s.length) s rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    have hle := length_le_indexWeight t
    have heq : t = List.replicate t.length 1 :=
      eq_replicate_one_of_indexWeight_eq_length (by omega)
    rw [heq, hrep, recCoprod_replicate_one]
  | succ m ihm =>
    intro t ht
    have hlt : t.length < indexWeight t := by omega
    obtain ⟨r, hr⟩ := exists_gt_one_of_length_lt_indexWeight hlt
    let prevVal : ℕ+ := Nat.toPNat (t[r].val - 1) (by omega)
    let t' : List ℕ+ := t.set r.val prevVal
    let r' : Fin t'.length := ⟨r.val, by simp [t']⟩
    have ht_inc : incIndexAt t' r' = t := by
      rw [incIndexAt_def]
      change (t.set r.val prevVal).set r.val (t'[r'] + 1) = t
      have hget : t'[r'] = prevVal := by
        change (t.set r.val prevVal)[r.val]'(by simp) = prevVal
        simp
      have hval : prevVal + 1 = t[r] := by
        apply PNat.eq
        change (t[r].val - 1) + 1 = t[r].val
        omega
      rw [hget, hval, List.set_set, Fin.getElem_fin, List.set_getElem_self]
    have hwt : indexWeight t' - t'.length = m := by
      have hw1 := indexWeight_incIndexAt t' r'
      rw [ht_inc] at hw1
      have hlen : t'.length = t.length := by simp [t']
      omega
    rw [← ht_inc, hstep t' r', recCoprod_set_succ t' r', ihm t' hwt]

/-- Existence and uniqueness of the recursive coproduct $\Delta_{\ge 1}$: `recCoprod` is the
unique $\mathbb{Q}$-linear map satisfying all three clauses (unit base, depth-base on
$[\{1\}^k]$, and shifted coderivation recursion step). -/
theorem recCoprod_unique :
    ∃! D : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra,
      D 1 = 1 ⊗ₜ[ℚ] 1 ∧
      (∀ k : ℕ, D (mzvVec (List.replicate k 1)) =
        ∑ j ∈ Finset.range (k + 1),
          mzvVec (List.replicate j 1) ⊗ₜ[ℚ] mzvVec (List.replicate (k - j) 1)) ∧
      (∀ (s : List ℕ+) (r : Fin s.length),
        D (mzvVec (incIndexAt s r)) =
          (s[r].val : ℚ)⁻¹ • mzvCoprodStep mzvP (r.val + 1 : ℤ) (D (mzvVec s))) :=
  ⟨recCoprod, ⟨recCoprod_one, recCoprod_replicate_one, recCoprod_set_succ⟩,
    fun D ⟨_, hrep, hstep⟩ ↦ recCoprod_eq_of_recursion D hrep hstep⟩

/-- Any $\mathbb{Q}$-linear map $D : \mathcal{H}_{\mathbb{Z}_{\ge 1}} \to
\mathcal{H}_{\mathbb{Z}_{\ge 1}} \otimes_{\mathbb{Q}} \mathcal{H}_{\mathbb{Z}_{\ge 1}}$ matching
`recCoprod` on $[\{1\}^k]$ for all $k \ge 0$ and satisfying the shifted coderivation identity
$D \circ \delta_i = (\mathrm{id} \mathbin{\text{\textcircled{s}}} \delta_i + \delta_i \otimes
\mathrm{id}) \circ D$ for all $i \ge 1$ equals `recCoprod`. -/
theorem recCoprod_eq_of_coderiv_delta
    (D : MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra)
    (hrep : ∀ k : ℕ, D (mzvVec (List.replicate k 1)) =
      ∑ j ∈ Finset.range (k + 1),
        mzvVec (List.replicate j 1) ⊗ₜ[ℚ] mzvVec (List.replicate (k - j) 1))
    (hdelta : ∀ i : ℕ, 1 ≤ i →
      D ∘ₗ mzvDelta (i : ℤ) = mzvCoprodStep mzvDelta (i : ℤ) ∘ₗ D) :
    D = recCoprod := by
  have hdelta_nat : ∀ m : ℕ, D ∘ₗ mzvDelta (m : ℤ) = mzvCoprodStep mzvDelta (m : ℤ) ∘ₗ D := by
    intro m
    cases m with
    | zero =>
      have hstep0 : mzvCoprodStep mzvDelta 0 = 0 := by
        rw [mzvCoprodStep_mzvDelta_eq_sum_mzvP]
        simp
      simp [hstep0]
    | succ n => exact hdelta (n + 1) (Nat.succ_pos n)
  refine recCoprod_eq_of_recursion D hrep fun s r ↦ ?_
  have hp : D (mzvP (r.val + 1 : ℤ) (mzvVec s)) =
      mzvCoprodStep mzvP (r.val + 1 : ℤ) (D (mzvVec s)) := by
    have hsub : (r.val + 1 : ℤ) - 1 = (r.val : ℤ) := add_sub_cancel_right _ _
    rw [mzvP_apply, map_sub, mzvCoprodStep_mzvP_eq_sub_mzvDelta, hsub, LinearMap.sub_apply]
    have h1 := DFunLike.congr_fun (hdelta_nat (r.val + 1)) (mzvVec s)
    have h2 := DFunLike.congr_fun (hdelta_nat r.val) (mzvVec s)
    simp only [LinearMap.comp_apply, Nat.cast_add, Nat.cast_one] at h1 h2
    rw [h1, h2]
  rw [mzvP_mzvVec_of_le, map_smul] at hp
  have hinv := congrArg ((s[r].val : ℚ)⁻¹ • ·) hp
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr s[r].ne_zero), one_smul] at hinv
  exact hinv

end Papers.arxiv_2401_01372

