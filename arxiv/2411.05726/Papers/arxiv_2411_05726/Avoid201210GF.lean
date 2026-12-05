module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.Avoid201210Tree
public import Papers.arxiv_2411_05726.SeriesKernel

import Mathlib.Tactic.Ring

/-!
# Algebraic Generating Function for `I(201, 210)` (Section 3, Theorem 5)

Formalization of the generating-function computation for $\mathcal{I}(201, 210)$ from Section 3 of
Benjamin Testart, *Generating trees growing on the left for pattern-avoiding inversion sequences*
(`arXiv:2411.05726`, DMTCS 27:1, 2025), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Label-refined counts (`aCount201_210`) and bivariate generating function (`gfA201_210`)**:
   We define $\mathfrak{a}_{n,k} = |\{\sigma \in \mathcal{I}_n(201,210) : s(\sigma) = k\}|$, link
   it to `levelMultiset omega201_210 n` via `isGeneratingTree_omega201_210`, and construct the
   bivariate series `gfA201_210 : (Polynomial ℚ)⟦X⟧` and the ordinary generating function
   `ogf201_210 : ℚ⟦X⟧`.
2. **Cleared functional equation (`gfA201_210_cleared_eq`)**:
   Using the child-multiplicity formula `count_omega201_210_children`, we derive
   $(2 - u + t u^2) A(t, u) = t u^2 A(t, 2) + (2 - u)(t u A(t, 1) + 1)$.
3. **Kernel method and closed form (`thmGF201_210`)**:
   Specializing $u \mapsto U(t) = (1 - \sqrt{1 - 8t}) / (2t)$ (`kernelU201_210`) and $u \mapsto 1$
   and applying `solve_201_210_kernel` proves Theorem 5:
   $(4t^2 - 4t + 2) A(t, 1) = 2 - t - t\sqrt{1 - 8t}$ and
   $A(t, 1) = (2 - t - t\sqrt{1 - 8t}) / (4t^2 - 4t + 2)$.

## Main declarations

- `Papers.arxiv_2411_05726.avoid201_210Finset`,
  `Papers.arxiv_2411_05726.aCount201_210`,
  `Papers.arxiv_2411_05726.aCount201_210_eq_count_levelMultiset`,
  `Papers.arxiv_2411_05726.gfA201_210`,
  `Papers.arxiv_2411_05726.ogf201_210`,
  `Papers.arxiv_2411_05726.evalPolySeries_one_gfA201_210`: label-refined counts and series.
- `Papers.arxiv_2411_05726.gfA201_210_cleared_eq`,
  `Papers.arxiv_2411_05726.gfA201_210_eval_two`,
  `Papers.arxiv_2411_05726.thmGF201_210`: functional equation, kernel relation, and Theorem 5.

## Source correspondence

Corresponds to `main.tex` (Section 3, lines 227–256):
- `\mathfrak a_{n,k}`, `A(t,u)`, `A(t,1)`: `aCount201_210`, `gfA201_210`, `ogf201_210`.
- Equation `\eqref{eqA}` (cleared of `2 - u`): `gfA201_210_cleared_eq`.
- Equation `\eqref{eqAkernel}`: `gfA201_210_eval_two`.
- Theorem 5 (`main.tex` lines 228–230): `thmGF201_210`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset
open scoped Polynomial PowerSeries
open PowerSeries

/-! ### 1. Label-refined counts and bivariate generating function -/

section GeneratingSeries

/-- The finset `I_n(201, 210)` of inversion sequences of size `n` avoiding `201` and `210`. -/
def avoid201_210Finset (n : ℕ) : Finset (InversionSeq n) :=
  avoidsFinset n {⟨3, pat201⟩, ⟨3, pat210⟩}

/-- Definitional unfolding of `avoid201_210Finset`. -/
theorem avoid201_210Finset_def (n : ℕ) :
    avoid201_210Finset n = avoidsFinset n {⟨3, pat201⟩, ⟨3, pat210⟩} := by rfl

/-- Membership characterization of `avoid201_210Finset`. -/
@[simp, grind =]
theorem mem_avoid201_210Finset {n : ℕ} {σ : InversionSeq n} :
    σ ∈ avoid201_210Finset n ↔ Avoids σ pat201 ∧ Avoids σ pat210 := by
  simp [avoid201_210Finset_def]

/-- Label-refined count `\mathfrak a_{n, k} = |{σ ∈ I_n(201, 210) : s(σ) = k}|`. -/
def aCount201_210 (n k : ℕ) : ℕ :=
  ((avoid201_210Finset n).filter fun σ ↦ label201_210 σ = k).card

/-- Definitional unfolding of `aCount201_210`. -/
theorem aCount201_210_def (n k : ℕ) :
    aCount201_210 n k = ((avoid201_210Finset n).filter fun σ ↦ label201_210 σ = k).card := by rfl

/-- `aCount201_210 n k` equals the multiplicity of `k` in `levelMultiset omega201_210 n`. -/
theorem aCount201_210_eq_count_levelMultiset (n k : ℕ) :
    aCount201_210 n k = (levelMultiset omega201_210 n).count k := by
  rw [aCount201_210_def, ← isGeneratingTree_card_label isGeneratingTree_omega201_210 n k]
  refine Finset.card_bij (fun σ _ ↦ ⟨σ, mem_avoid201_210Finset.mp (Finset.mem_filter.mp ‹_›).1⟩)
    (fun σ hσ ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun τ hτ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    exact ⟨τ.1, Finset.mem_filter.mpr ⟨mem_avoid201_210Finset.mpr τ.2, hτ⟩, rfl⟩

/-- `aCount201_210 n k = 0` whenever `n < k`. -/
theorem aCount201_210_eq_zero_of_lt {n k : ℕ} (hk : n < k) : aCount201_210 n k = 0 := by
  rw [aCount201_210_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  have hlab := (Finset.mem_filter.mp hσ).2
  have hle := label201_210_le σ
  omega

/-- Summing `aCount201_210 n k` over `k ∈ [0, n]` gives `|I_n(201, 210)|`. -/
theorem sum_aCount201_210 (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), aCount201_210 n k = (avoid201_210Finset n).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun σ : InversionSeq n ↦ label201_210 σ) (t := Finset.range (n + 1))
    (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (label201_210_le σ)))]
  rfl

private theorem aCount201_210_zero (k : ℕ) : aCount201_210 0 k = if k = 0 then 1 else 0 := by
  rw [aCount201_210_eq_count_levelMultiset, levelMultiset_zero, omega201_210_axiomLabel,
    Multiset.count_singleton]

private theorem multiset_sum_map_eq_sum_count {M : Multiset ℕ} {N : ℕ} (hM : ∀ s ∈ M, s < N)
    (g : ℕ → ℕ) :
    (M.map g).sum = ∑ s ∈ Finset.range N, M.count s * g s := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : a ∈ Finset.range N := Finset.mem_range.mpr (hM a (Multiset.mem_cons_self a M))
    have ih' := ih (fun s hs ↦ hM s (Multiset.mem_cons_of_mem hs))
    rw [Multiset.map_cons, Multiset.sum_cons, ih']
    have hcnt : ∀ s : ℕ, (a ::ₘ M).count s * g s =
        M.count s * g s + (if s = a then g a else 0) := fun s ↦ by
      rw [Multiset.count_cons]
      split_ifs with hsa
      · subst hsa; ring
      · simp
    rw [Finset.sum_congr rfl (fun s _ ↦ hcnt s), Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd ha h), add_comm]

private theorem aCount201_210_succ (n j : ℕ) :
    aCount201_210 (n + 1) j =
      ∑ s ∈ Finset.range (n + 1), aCount201_210 n s * (omega201_210.children s).count j := by
  rw [aCount201_210_eq_count_levelMultiset, levelMultiset_succ, Multiset.count_bind]
  have hlt : ∀ s ∈ levelMultiset omega201_210 n, s < n + 1 := fun s hs ↦ by
    by_contra hge
    have hpos : 0 < (levelMultiset omega201_210 n).count s := Multiset.count_pos.mpr hs
    rw [← aCount201_210_eq_count_levelMultiset, aCount201_210_eq_zero_of_lt (by omega)] at hpos
    omega
  rw [multiset_sum_map_eq_sum_count hlt]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [aCount201_210_eq_count_levelMultiset]

/-- Bivariate generating function `A(t, u) = ∑_{n, k ≥ 0} a_{n, k} t^n u^k` in
`(Polynomial ℚ)⟦X⟧`. -/
noncomputable def gfA201_210 : (Polynomial ℚ)⟦X⟧ :=
  mk fun n ↦ ∑ k ∈ Finset.range (n + 1), Polynomial.C (aCount201_210 n k : ℚ) * Polynomial.X ^ k

/-- Definitional unfolding of `gfA201_210`. -/
theorem gfA201_210_def :
    gfA201_210 =
      mk fun n ↦
        ∑ k ∈ Finset.range (n + 1), Polynomial.C (aCount201_210 n k : ℚ) * Polynomial.X ^ k := by
  rfl

/-- Ordinary generating function `A(t, 1) = ∑_{n ≥ 0} |I_n(201, 210)| t^n` in `ℚ⟦X⟧`. -/
noncomputable def ogf201_210 : ℚ⟦X⟧ :=
  mk fun n ↦ ((avoid201_210Finset n).card : ℚ)

/-- Definitional unfolding of `ogf201_210`. -/
theorem ogf201_210_def :
    ogf201_210 = mk fun n ↦ ((avoid201_210Finset n).card : ℚ) := by rfl

/-- Coefficient formula for `ogf201_210`. -/
@[simp]
theorem coeff_ogf201_210 (n : ℕ) :
    coeff n ogf201_210 = ((avoid201_210Finset n).card : ℚ) := by
  rw [ogf201_210_def, coeff_mk]

/-- Evaluating `u = 1` in `gfA201_210` recovers `ogf201_210`. -/
@[simp]
theorem evalPolySeries_one_gfA201_210 :
    evalPolySeries (1 : ℚ⟦X⟧) gfA201_210 = ogf201_210 := by
  ext n
  rw [show (1 : ℚ⟦X⟧) = C (1 : ℚ) from rfl, evalPolySeries_const, gfA201_210_def, coeff_mk,
    coeff_ogf201_210, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    one_pow, mul_one]
  norm_cast
  exact sum_aCount201_210 n

end GeneratingSeries

/-! ### 2. Cleared functional equation, kernel substitution, and Theorem 5 -/

section Theorem5

private theorem poly_sum_mul_geom (s : ℕ) :
    (2 - Polynomial.X : Polynomial ℚ) *
        ∑ j ∈ Finset.Icc 2 (s + 1), Polynomial.C ((2 : ℚ) ^ (s + 1 - j)) * Polynomial.X ^ j =
      Polynomial.X ^ 2 * (Polynomial.C ((2 : ℚ) ^ s) - Polynomial.X ^ s) := by
  induction s with
  | zero =>
    simp
  | succ s ih =>
    have hIcc : Finset.Icc 2 (s + 2) = insert (s + 2) (Finset.Icc 2 (s + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : s + 2 ∉ Finset.Icc 2 (s + 1) := by simp
    rw [hIcc, Finset.sum_insert hnot, Nat.sub_self, pow_zero, map_one, one_mul]
    have hcongr : ∑ j ∈ Finset.Icc 2 (s + 1),
          Polynomial.C ((2 : ℚ) ^ (s + 2 - j)) * Polynomial.X ^ j =
        2 * ∑ j ∈ Finset.Icc 2 (s + 1),
          Polynomial.C ((2 : ℚ) ^ (s + 1 - j)) * Polynomial.X ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle := (Finset.mem_Icc.mp hj).2
      have hpow : (2 : ℚ) ^ (s + 2 - j) = 2 * (2 : ℚ) ^ (s + 1 - j) := by
        rw [show s + 2 - j = (s + 1 - j) + 1 by omega, pow_succ']
      rw [hpow, map_mul, map_ofNat]; ring
    rw [hcongr, mul_add, mul_left_comm (2 - Polynomial.X : Polynomial ℚ) 2, ih,
      show (2 : ℚ) ^ (s + 1) = 2 * 2 ^ s by ring, map_mul, map_ofNat, pow_succ]
    ring

private theorem poly_children201_210_identity (n s : ℕ) (hs : s ≤ n) :
    (2 - Polynomial.X : Polynomial ℚ) *
        ∑ j ∈ Finset.range (n + 2),
          Polynomial.C ((omega201_210.children s).count j : ℚ) * Polynomial.X ^ j =
      (2 - Polynomial.X) * Polynomial.X +
        Polynomial.X ^ 2 * (Polynomial.C ((2 : ℚ) ^ s) - Polynomial.X ^ s) := by
  have hsum : ∑ j ∈ Finset.range (n + 2),
        Polynomial.C ((omega201_210.children s).count j : ℚ) * Polynomial.X ^ j =
      Polynomial.X +
        ∑ j ∈ Finset.Icc 2 (s + 1), Polynomial.C ((2 : ℚ) ^ (s + 1 - j)) * Polynomial.X ^ j := by
    have hsplit : ∑ j ∈ Finset.range (n + 2),
          Polynomial.C ((omega201_210.children s).count j : ℚ) * Polynomial.X ^ j =
        Polynomial.X + ∑ j ∈ Finset.Icc 2 (s + 1),
          Polynomial.C ((omega201_210.children s).count j : ℚ) * Polynomial.X ^ j := by
      have hpart : Finset.range (n + 2) =
          insert 0 (insert 1 (Finset.Icc 2 (s + 1) ∪
            (Finset.range (n + 2) \ insert 0 (insert 1 (Finset.Icc 2 (s + 1)))))) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_Icc]
        omega
      have hc0 : (omega201_210.children s).count 0 = 0 := by
        rw [count_omega201_210_children]; simp
      have hc1 : (omega201_210.children s).count 1 = 1 := by
        rw [count_omega201_210_children]; simp
      have hrest : ∑ j ∈ Finset.range (n + 2) \ insert 0 (insert 1 (Finset.Icc 2 (s + 1))),
          Polynomial.C ((omega201_210.children s).count j : ℚ) * Polynomial.X ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_Icc] at hj
        have hnot1 : j ≠ 1 := fun h ↦ hj.2 (Or.inr (Or.inl h))
        have hnot2 : ¬ (2 ≤ j ∧ j ≤ s + 1) := fun h ↦ hj.2 (Or.inr (Or.inr h))
        rw [count_omega201_210_children, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot2)]
        simp
      have hdisj : Disjoint (Finset.Icc 2 (s + 1))
          (Finset.range (n + 2) \ insert 0 (insert 1 (Finset.Icc 2 (s + 1)))) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          (Finset.mem_sdiff.mp hj2).2
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj1))
      have h0not : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (s + 1) ∪
          (Finset.range (n + 2) \ insert 0 (insert 1 (Finset.Icc 2 (s + 1))))) := by
        simp [Finset.mem_Icc]
      have h1not : (1 : ℕ) ∉ Finset.Icc 2 (s + 1) ∪
          (Finset.range (n + 2) \ insert 0 (insert 1 (Finset.Icc 2 (s + 1)))) := by
        simp [Finset.mem_Icc]
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert h0not, Finset.sum_insert h1not, Finset.sum_union hdisj, hrest,
        add_zero, hc0, hc1]
      simp
    rw [hsplit]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    rw [count_omega201_210_children, ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj' h)]
    push_cast; rfl
  rw [hsum, mul_add, poly_sum_mul_geom]

private theorem coeff_eval_two_gfA201_210 (n : ℕ) :
    coeff n (evalPolySeries (2 : ℚ⟦X⟧) gfA201_210) =
      ∑ k ∈ Finset.range (n + 1), (aCount201_210 n k : ℚ) * (2 : ℚ) ^ k := by
  rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from rfl, evalPolySeries_const, gfA201_210_def, coeff_mk,
    ← Polynomial.coe_evalRingHom, map_sum]
  simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

private theorem poly_eval_two_eq_sum (n : ℕ) :
    Polynomial.C (coeff n (evalPolySeries (2 : ℚ⟦X⟧) gfA201_210)) =
      ∑ s ∈ Finset.range (n + 1),
        Polynomial.C (aCount201_210 n s : ℚ) * Polynomial.C ((2 : ℚ) ^ s) := by
  rw [coeff_eval_two_gfA201_210, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by rw [map_mul]

/-- Cleared functional equation for `gfA201_210` in `(Polynomial ℚ)⟦X⟧`, corresponding to
`(2 - u + t u^2) A(t, u) = t u^2 A(t, 2) + (2 - u)(t u A(t, 1) + 1)` (`main.tex:242`). -/
theorem gfA201_210_cleared_eq :
    (C (2 - Polynomial.X) + X * C (Polynomial.X ^ 2)) * gfA201_210 =
      C (Polynomial.X ^ 2) * X * PowerSeries.map Polynomial.C (evalPolySeries 2 gfA201_210) +
        C (2 - Polynomial.X) *
          (X * C Polynomial.X * PowerSeries.map Polynomial.C ogf201_210 + 1) := by
  have h0 : coeff 0 gfA201_210 = 1 := by
    rw [gfA201_210_def, coeff_mk, Finset.range_one, Finset.sum_singleton, aCount201_210_zero]
    simp
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff]
    have hc0 : constantCoeff gfA201_210 = 1 := by
      rw [← coeff_zero_eq_constantCoeff, h0]
    simp [hc0]
  | succ n =>
    have hL : coeff (n + 1) ((C (2 - Polynomial.X) + X * C (Polynomial.X ^ 2)) * gfA201_210) =
        (2 - Polynomial.X) * coeff (n + 1) gfA201_210 +
          Polynomial.X ^ 2 * coeff n gfA201_210 := by
      rw [add_mul, LinearMap.map_add, coeff_C_mul, mul_comm X (C (Polynomial.X ^ 2)), mul_assoc,
        coeff_C_mul, coeff_succ_X_mul]
    have hR : coeff (n + 1)
        (C (Polynomial.X ^ 2) * X * PowerSeries.map Polynomial.C (evalPolySeries 2 gfA201_210) +
          C (2 - Polynomial.X) *
            (X * C Polynomial.X * PowerSeries.map Polynomial.C ogf201_210 + 1)) =
        Polynomial.X ^ 2 * Polynomial.C (coeff n (evalPolySeries (2 : ℚ⟦X⟧) gfA201_210)) +
          (2 - Polynomial.X) * (Polynomial.X * Polynomial.C (coeff n ogf201_210)) := by
      rw [LinearMap.map_add, mul_assoc (C (Polynomial.X ^ 2)), coeff_C_mul, coeff_succ_X_mul,
        coeff_map, coeff_C_mul, LinearMap.map_add, coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), add_zero,
        mul_comm X (C Polynomial.X), mul_assoc (C Polynomial.X), coeff_C_mul,
        coeff_succ_X_mul, coeff_map]
    rw [hL, hR]
    have hnext : coeff (n + 1) gfA201_210 =
        ∑ s ∈ Finset.range (n + 1), Polynomial.C (aCount201_210 n s : ℚ) *
          ∑ j ∈ Finset.range (n + 2),
            Polynomial.C ((omega201_210.children s).count j : ℚ) * Polynomial.X ^ j := by
      rw [gfA201_210_def, coeff_mk]
      simp_rw [aCount201_210_succ]
      push_cast
      have hswap : (∑ j ∈ Finset.range (n + 2),
            (∑ s ∈ Finset.range (n + 1),
              Polynomial.C (aCount201_210 n s : ℚ) *
                Polynomial.C ((omega201_210.children s).count j : ℚ)) * Polynomial.X ^ j) =
          ∑ s ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 2),
            Polynomial.C (aCount201_210 n s : ℚ) *
              (Polynomial.C ((omega201_210.children s).count j : ℚ) * Polynomial.X ^ j) := by
        simp_rw [Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      rw [show (∑ j ∈ Finset.range (n + 2),
            Polynomial.C (∑ s ∈ Finset.range (n + 1),
              (aCount201_210 n s : ℚ) * ((omega201_210.children s).count j : ℚ)) *
                Polynomial.X ^ j) =
          ∑ j ∈ Finset.range (n + 2),
            (∑ s ∈ Finset.range (n + 1),
              Polynomial.C (aCount201_210 n s : ℚ) *
                Polynomial.C ((omega201_210.children s).count j : ℚ)) * Polynomial.X ^ j by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ by rw [map_mul],
        hswap]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hnext, Finset.mul_sum]
    have hmul : ∑ s ∈ Finset.range (n + 1),
          (2 - Polynomial.X) * (Polynomial.C (aCount201_210 n s : ℚ) *
            ∑ j ∈ Finset.range (n + 2),
              Polynomial.C ((omega201_210.children s).count j : ℚ) * Polynomial.X ^ j) =
        ∑ s ∈ Finset.range (n + 1), Polynomial.C (aCount201_210 n s : ℚ) *
          ((2 - Polynomial.X) * Polynomial.X +
            Polynomial.X ^ 2 * (Polynomial.C ((2 : ℚ) ^ s) - Polynomial.X ^ s)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [mul_left_comm (2 - Polynomial.X),
        poly_children201_210_identity n s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
    rw [hmul]
    have hrewrite : ∀ s : ℕ,
        Polynomial.C (aCount201_210 n s : ℚ) *
          ((2 - Polynomial.X) * Polynomial.X +
            Polynomial.X ^ 2 * (Polynomial.C ((2 : ℚ) ^ s) - Polynomial.X ^ s)) =
        Polynomial.C (aCount201_210 n s : ℚ) * ((2 - Polynomial.X) * Polynomial.X) +
          Polynomial.X ^ 2 *
            (Polynomial.C (aCount201_210 n s : ℚ) * Polynomial.C ((2 : ℚ) ^ s)) -
          Polynomial.X ^ 2 * (Polynomial.C (aCount201_210 n s : ℚ) * Polynomial.X ^ s) := by
      intro s; ring
    simp_rw [hrewrite, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← poly_eval_two_eq_sum]
    have hogf : Polynomial.C (coeff n ogf201_210) =
        ∑ s ∈ Finset.range (n + 1), Polynomial.C (aCount201_210 n s : ℚ) := by
      rw [coeff_ogf201_210, ← sum_aCount201_210, Nat.cast_sum, map_sum]
    have hgf : coeff n gfA201_210 =
        ∑ s ∈ Finset.range (n + 1), Polynomial.C (aCount201_210 n s : ℚ) * Polynomial.X ^ s := by
      rw [gfA201_210_def, coeff_mk]
    rw [← hogf, ← hgf]
    ring

/-- Kernel equation `\eqref{eqAkernel}` (`main.tex:246`):
`A(t, 2) = t U(t) A(t, 1) + 1`. -/
theorem gfA201_210_eval_two :
    evalPolySeries 2 gfA201_210 = X * kernelU201_210 * ogf201_210 + 1 := by
  have hev := congrArg (evalPolySeries kernelU201_210) gfA201_210_cleared_eq
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evalPolySeries_C,
    evalPolySeries_X, evalPolySeries_C_coeff_eq, Polynomial.aeval_X] at hev
  have hker : 2 - kernelU201_210 + X * kernelU201_210 ^ 2 = 0 := by
    linear_combination kernelU201_210_quadratic
  rw [hker, zero_mul] at hev
  have hfac : (2 - kernelU201_210) *
      (evalPolySeries 2 gfA201_210 - (X * kernelU201_210 * ogf201_210 + 1)) = 0 := by
    calc
      (2 - kernelU201_210) *
          (evalPolySeries 2 gfA201_210 - (X * kernelU201_210 * ogf201_210 + 1))
          = -(kernelU201_210 ^ 2 * X * evalPolySeries 2 gfA201_210 +
              (2 - kernelU201_210) * (X * kernelU201_210 * ogf201_210 + 1)) +
              (2 - kernelU201_210 + X * kernelU201_210 ^ 2) * evalPolySeries 2 gfA201_210 := by
            ring
      _ = -(0 : ℚ⟦X⟧) + 0 := by rw [← hev, hker, zero_mul]
      _ = 0 := by ring
  have h2U_ne : (2 - kernelU201_210 : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have hXU : -(X * kernelU201_210 ^ 2 : ℚ⟦X⟧) = 0 := by
      calc
        -(X * kernelU201_210 ^ 2 : ℚ⟦X⟧) = 2 - kernelU201_210 := by
          linear_combination -kernelU201_210_quadratic
        _ = 0 := h0
    have h1 := congrArg (coeff 1) hXU
    rw [LinearMap.map_neg, coeff_succ_X_mul, coeff_zero_eq_constantCoeff, map_pow,
      constantCoeff_kernelU201_210] at h1
    norm_num at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h2U_ne)

/-- **Theorem 5 (`main.tex:228-230`)**: The generating function `A(t, 1)` of `I(201, 210)` satisfies
`(4 t^2 - 4 t + 2) A(t, 1) = 2 - t - t √(1 - 8 t)` and
`A(t, 1) = (2 - t - t √(1 - 8 t)) / (4 t^2 - 4 t + 2)`. -/
theorem thmGF201_210 :
    (4 * X ^ 2 - 4 * X + 2) * ogf201_210 = 2 - X - X * posSqrt (1 - 8 * X) ∧
      ogf201_210 = (2 - X - X * posSqrt (1 - 8 * X)) * (4 * X ^ 2 - 4 * X + 2)⁻¹ := by
  have hev1 := congrArg (evalPolySeries (1 : ℚ⟦X⟧)) gfA201_210_cleared_eq
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, evalPolySeries_C,
    evalPolySeries_X, evalPolySeries_C_coeff_eq, evalPolySeries_one_gfA201_210,
    Polynomial.aeval_X, one_pow, mul_one, one_mul] at hev1
  have h1 : ogf201_210 = X * evalPolySeries 2 gfA201_210 + 1 := by
    rw [show (2 : ℚ⟦X⟧) - 1 = 1 by norm_num] at hev1
    linear_combination hev1
  exact solve_201_210_kernel h1 gfA201_210_eval_two

end Theorem5

end Papers.arxiv_2411_05726
