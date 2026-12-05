module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Gong, "Minimizing Monochromatic
   Subgraphs of $K_{n,n}$", arXiv:2410.19076, https://arxiv.org/abs/2410.19076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2410_19076.ColoringProblem

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Equivalence, Rational LP Attainment, Unit-Square Bridge, and $g^*(t^2) = 2 / t$

Formalizes the rational linear-programming attainment theorem for the support-restricted coloring
LPs, Theorems 1–3 relating the finite extremal quantity $g(n, r)$ to the asymptotic constant
$g^*(r)$, the Section 4 continuum $[0, 1]^2$ Lebesgue coloring bridge, and Theorems 4–5
establishing $g^*(r) \ge 2 / \sqrt{r}$ and $g^*(t^2) = 2 / t$ (together with $g^*(1) = 2$,
$g^*(4) = 1$, and $g^*(9) = 2 / 3$).

## Main declarations

- **Rational LP attainment (Section 3)**: `isRationalPolyhedron_lpFeasibleSet`,
  `exists_rational_min_lpFeasibleSet`, `exists_rational_optimal_coloringSolution`.
- **Finite-to-asymptotic theorems (Section 3)**: `bipartiteMinMonoTouch_ge_asymptotic`
  (Theorem 1), `exists_period_bipartiteMinMonoTouch_eq` (Theorem 2),
  `exists_const_bipartiteMinMonoTouch_le` (Theorem 3).
- **Continuum $[0, 1]^2$ Lebesgue coloring bridge (Section 4)**: `unitSquareColColors`,
  `unitSquareRowColors`, `unitSquareColExactProp`, `unitSquareRowExactProp`,
  `exists_unitSquareColoring_of_isColoringSolution`,
  `isColoringSolution_of_unitSquareColoring`,
  `bipartiteAsymptoticMonoTouch_le_of_unitSquareColoring`.
- **Lower bound and perfect-square values (Section 4)**:
  `two_div_sqrt_le_bipartiteAsymptoticMonoTouch` (Theorem 4),
  `bipartiteAsymptoticMonoTouch_sq` (Theorem 5), `bipartiteAsymptoticMonoTouch_one`,
  `bipartiteAsymptoticMonoTouch_four`, `bipartiteAsymptoticMonoTouch_nine`.

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 3, Theorem 1 (lines 64–66, 336–350): `bipartiteMinMonoTouch_ge_asymptotic`.
- Section 3, Theorem 2 (lines 68–70, 354–382): `isRationalPolyhedron_lpFeasibleSet`,
  `exists_rational_min_lpFeasibleSet`, `exists_rational_optimal_coloringSolution`,
  `exists_period_bipartiteMinMonoTouch_eq`.
- Section 3, Theorem 3 (lines 72–74, 384–397): `exists_const_bipartiteMinMonoTouch_le`.
- Section 4, unit-square coloring bridge (lines 438–450): `unitSquareColColors`,
  `unitSquareRowColors`, `unitSquareColExactProp`, `unitSquareRowExactProp`,
  `exists_unitSquareColoring_of_isColoringSolution`, `isColoringSolution_of_unitSquareColoring`,
  `bipartiteAsymptoticMonoTouch_le_of_unitSquareColoring`.
- Section 4, Theorem 4 (lines 78–80, 524–528): `two_div_sqrt_le_bipartiteAsymptoticMonoTouch`.
- Section 4, Theorem 5 and Figure 4 (lines 85–87, 452–546): `bipartiteAsymptoticMonoTouch_sq`,
  `bipartiteAsymptoticMonoTouch_one`, `bipartiteAsymptoticMonoTouch_four`,
  `bipartiteAsymptoticMonoTouch_nine`.

## Formalization Notes

In Section 4, Theorem 5 (line 535), the column color-set formula writes
`j \cdot r + i` instead of `j \cdot t + i`, and line 543 writes `a_i = b_i = 2/t` instead of
`a_i = b_i = 1/t` (so that `a_i + b_i = 2/t`); these are routine typographical slips, and the
$t \times t$ grid construction in `bipartiteAsymptoticMonoTouch_sq` implements the intended column
sets with `a_i = b_i = 1/t`.
-/

public section

namespace Papers.arxiv_2410_19076

open MeasureTheory

/-! ### Section 3: Rational Linear Programming Attainment -/

private lemma isRationalPolyhedron_iInter_finset {n ι : Type*} [Finite n]
    (s : Finset ι) (P : ι → Set (n → ℝ))
    (hP : ∀ j ∈ s, TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt n) (P j)) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt n) (⋂ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⋂ j ∈ (∅ : Finset ι), P j) = Set.univ by simp]
    exact TauCeti.IsRationalPolyhedron.univ (Pi.isIntegralLatticeInt n)
  | @insert a s ha ih =>
    rw [show (⋂ j ∈ insert a s, P j) = P a ∩ ⋂ j ∈ s, P j by ext x; simp]
    exact (hP a (Finset.mem_insert_self a s)).inter
      (ih fun j hj ↦ hP j (Finset.mem_insert_of_mem hj))

private lemma dotProduct_lpIndex {r : ℕ} (c : LPIndex r → ℤ) (x : LPIndex r → ℝ) :
    (fun k ↦ (c k : ℝ)) ⬝ᵥ x =
      (∑ R : Finset (Fin r), (c (Sum.inl R) : ℝ) * lpA x R) +
      (∑ R : Finset (Fin r), (c (Sum.inr (Sum.inl R)) : ℝ) * lpB x R) +
      (c (Sum.inr (Sum.inr ())) : ℝ) * lpM x := by
  rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_unique (fun u : Unit ↦ (c (Sum.inr (Sum.inr u)) : ℝ) * x (Sum.inr (Sum.inr u)))]
  simp_rw [lpA_def, lpB_def, lpM_def]
  ring

/-- The support-restricted LP feasible polytope `lpFeasibleSet r P₁ P₂` is a rational polyhedron
with respect to the standard integer lattice on `LPIndex r → ℝ`. -/
theorem isRationalPolyhedron_lpFeasibleSet (r : ℕ) (P₁ P₂ : Finset (Finset (Fin r))) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (LPIndex r))
      (lpFeasibleSet r P₁ P₂) := by
  let ℓ : LPIndex r → ℤ := fun _ ↦ 0
  let u : LPIndex r → ℤ := fun k ↦ match k with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => 1
    | Sum.inr (Sum.inr ()) => 2
  let cSumA : LPIndex r → ℤ := fun k ↦ match k with | Sum.inl _ => 1 | _ => 0
  let cSumB : LPIndex r → ℤ := fun k ↦ match k with | Sum.inr (Sum.inl _) => 1 | _ => 0
  let cMarg : Fin r → LPIndex r → ℤ := fun i k ↦ match k with
    | Sum.inl R => if i ∈ R then 1 else 0
    | Sum.inr (Sum.inl R) => if i ∈ R then 1 else 0
    | Sum.inr (Sum.inr ()) => -1
  let cZeroA : Finset (Fin r) → LPIndex r → ℤ := fun R k ↦ match k with
    | Sum.inl T => if T = R then 1 else 0 | _ => 0
  let cZeroB : Finset (Fin r) → LPIndex r → ℤ := fun R k ↦ match k with
    | Sum.inr (Sum.inl T) => if T = R then 1 else 0 | _ => 0
  have hbox := isRationalPolyhedron_pi_Icc_int ℓ u
  have hsumA := isRationalPolyhedron_setOf_int_dotProduct_eq cSumA 1
  have hsumB := isRationalPolyhedron_setOf_int_dotProduct_eq cSumB 1
  have hmarg := isRationalPolyhedron_iInter_finset (Finset.univ : Finset (Fin r))
    (fun i ↦ {x : LPIndex r → ℝ | (fun k ↦ (cMarg i k : ℝ)) ⬝ᵥ x ≤ ((0 : ℤ) : ℝ)})
    fun i _ ↦ isRationalPolyhedron_setOf_int_dotProduct_le (cMarg i) 0
  have hsuppA := isRationalPolyhedron_iInter_finset
    (Finset.univ.filter fun R : Finset (Fin r) ↦ R ∉ P₁)
    (fun R ↦ {x : LPIndex r → ℝ | (fun k ↦ (cZeroA R k : ℝ)) ⬝ᵥ x = ((0 : ℤ) : ℝ)})
    fun R _ ↦ isRationalPolyhedron_setOf_int_dotProduct_eq (cZeroA R) 0
  have hsuppB := isRationalPolyhedron_iInter_finset
    (Finset.univ.filter fun R : Finset (Fin r) ↦ R ∉ P₂)
    (fun R ↦ {x : LPIndex r → ℝ | (fun k ↦ (cZeroB R k : ℝ)) ⬝ᵥ x = ((0 : ℤ) : ℝ)})
    fun R _ ↦ isRationalPolyhedron_setOf_int_dotProduct_eq (cZeroB R) 0
  have hdotSumA : ∀ x : LPIndex r → ℝ,
      (fun k ↦ (cSumA k : ℝ)) ⬝ᵥ x = ∑ R : Finset (Fin r), lpA x R := fun x ↦ by
    rw [dotProduct_lpIndex]; simp [cSumA]
  have hdotSumB : ∀ x : LPIndex r → ℝ,
      (fun k ↦ (cSumB k : ℝ)) ⬝ᵥ x = ∑ R : Finset (Fin r), lpB x R := fun x ↦ by
    rw [dotProduct_lpIndex]; simp [cSumB]
  have hdotMarg : ∀ (i : Fin r) (x : LPIndex r → ℝ),
      (fun k ↦ (cMarg i k : ℝ)) ⬝ᵥ x =
        colorMarginal (lpA x) i + colorMarginal (lpB x) i - lpM x := fun i x ↦ by
    rw [dotProduct_lpIndex, colorMarginal_eq_sum_ite, colorMarginal_eq_sum_ite]
    have hA : ∑ R : Finset (Fin r), (cMarg i (Sum.inl R) : ℝ) * lpA x R =
        ∑ R : Finset (Fin r), if i ∈ R then lpA x R else 0 :=
      Finset.sum_congr rfl fun R _ ↦ by dsimp only [cMarg]; split_ifs <;> simp
    have hB : ∑ R : Finset (Fin r), (cMarg i (Sum.inr (Sum.inl R)) : ℝ) * lpB x R =
        ∑ R : Finset (Fin r), if i ∈ R then lpB x R else 0 :=
      Finset.sum_congr rfl fun R _ ↦ by dsimp only [cMarg]; split_ifs <;> simp
    rw [hA, hB, show (cMarg i (Sum.inr (Sum.inr ())) : ℝ) = -1 by simp [cMarg]]; ring
  have hdotZeroA : ∀ (R : Finset (Fin r)) (x : LPIndex r → ℝ),
      (fun k ↦ (cZeroA R k : ℝ)) ⬝ᵥ x = lpA x R := fun R x ↦ by
    rw [dotProduct_lpIndex]
    have hA : ∑ T : Finset (Fin r), (cZeroA R (Sum.inl T) : ℝ) * lpA x T = lpA x R := by
      have ht : ∀ T : Finset (Fin r),
          (cZeroA R (Sum.inl T) : ℝ) * lpA x T = if T = R then lpA x R else 0 := fun T ↦ by
        dsimp only [cZeroA]; split_ifs with h <;> simp [h]
      simp [ht]
    rw [hA]; simp [cZeroA]
  have hdotZeroB : ∀ (R : Finset (Fin r)) (x : LPIndex r → ℝ),
      (fun k ↦ (cZeroB R k : ℝ)) ⬝ᵥ x = lpB x R := fun R x ↦ by
    rw [dotProduct_lpIndex]
    have hB : ∑ T : Finset (Fin r), (cZeroB R (Sum.inr (Sum.inl T)) : ℝ) * lpB x T = lpB x R := by
      have ht : ∀ T : Finset (Fin r),
          (cZeroB R (Sum.inr (Sum.inl T)) : ℝ) * lpB x T = if T = R then lpB x R else 0 :=
        fun T ↦ by dsimp only [cZeroB]; split_ifs with h <;> simp [h]
      simp [ht]
    rw [hB]; simp [cZeroB]
  have heq : lpFeasibleSet r P₁ P₂ =
      Set.Icc (fun k ↦ (ℓ k : ℝ)) (fun k ↦ (u k : ℝ)) ∩
      {x : LPIndex r → ℝ | (fun k ↦ (cSumA k : ℝ)) ⬝ᵥ x = ((1 : ℤ) : ℝ)} ∩
      {x : LPIndex r → ℝ | (fun k ↦ (cSumB k : ℝ)) ⬝ᵥ x = ((1 : ℤ) : ℝ)} ∩
      (⋂ i ∈ (Finset.univ : Finset (Fin r)),
        {x : LPIndex r → ℝ | (fun k ↦ (cMarg i k : ℝ)) ⬝ᵥ x ≤ ((0 : ℤ) : ℝ)}) ∩
      (⋂ R ∈ (Finset.univ.filter (fun R : Finset (Fin r) ↦ R ∉ P₁)),
        {x : LPIndex r → ℝ | (fun k ↦ (cZeroA R k : ℝ)) ⬝ᵥ x = ((0 : ℤ) : ℝ)}) ∩
      (⋂ R ∈ (Finset.univ.filter (fun R : Finset (Fin r) ↦ R ∉ P₂)),
        {x : LPIndex r → ℝ | (fun k ↦ (cZeroB R k : ℝ)) ⬝ᵥ x = ((0 : ℤ) : ℝ)}) := by
    ext x
    simp only [mem_lpFeasibleSet_iff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq,
      Set.mem_iInter, Finset.mem_univ, forall_true_left, Finset.mem_filter, true_and,
      hdotSumA, hdotSumB, hdotMarg, hdotZeroA, hdotZeroB, Int.cast_one, Int.cast_zero, sub_nonpos]
    constructor
    · rintro ⟨hA, hB, hM, hsA, hsB, hm, hzA, hzB⟩
      refine ⟨⟨⟨⟨⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, hsA⟩, hsB⟩, hm⟩, hzA⟩, hzB⟩
      · rcases k with R | R | ⟨⟩
        · simpa [ℓ, lpA_def] using (hA R).1
        · simpa [ℓ, lpB_def] using (hB R).1
        · simpa [ℓ, lpM_def] using hM.1
      · rcases k with R | R | ⟨⟩
        · simpa [u, lpA_def] using (hA R).2
        · simpa [u, lpB_def] using (hB R).2
        · simpa [u, lpM_def] using hM.2
    · rintro ⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hsA⟩, hsB⟩, hm⟩, hzA⟩, hzB⟩
      refine ⟨fun R ↦ ⟨?_, ?_⟩, fun R ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩, hsA, hsB, hm, hzA, hzB⟩
      · simpa [ℓ, lpA_def] using hlo (Sum.inl R)
      · simpa [u, lpA_def] using hhi (Sum.inl R)
      · simpa [ℓ, lpB_def] using hlo (Sum.inr (Sum.inl R))
      · simpa [u, lpB_def] using hhi (Sum.inr (Sum.inl R))
      · simpa [ℓ, lpM_def] using hlo (Sum.inr (Sum.inr ()))
      · simpa [u, lpM_def] using hhi (Sum.inr (Sum.inr ()))
  rw [heq]
  exact ((((hbox.inter hsumA).inter hsumB).inter hmarg).inter hsuppA).inter hsuppB

/-- For every nonempty pairwise-intersecting support pair `(P₁, P₂)`, `lpFeasibleSet r P₁ P₂`
admits a rational optimal point attaining `supportLPValue r P₁ P₂`. -/
theorem exists_rational_min_lpFeasibleSet {r : ℕ} {P₁ P₂ : Finset (Finset (Fin r))}
    (h₁ : P₁.Nonempty) (h₂ : P₂.Nonempty)
    (hnd : ∀ R₁ ∈ P₁, ∀ R₂ ∈ P₂, ¬ Disjoint R₁ R₂) :
    ∃ x ∈ lpFeasibleSet r P₁ P₂, x ∈ ratPoints (LPIndex r) ∧
      lpM x = supportLPValue r P₁ P₂ := by
  let w : LPIndex r → ℝ := -Pi.single (Sum.inr (Sum.inr ())) (1 : ℝ)
  obtain ⟨x, hx_ext, hx_rat, hmax⟩ := exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron
    (isRationalPolyhedron_lpFeasibleSet r P₁ P₂)
    (isCompact_lpFeasibleSet r P₁ P₂).isBounded (lpFeasibleSet_nonempty h₁ h₂) w
  have hdot : ∀ y : LPIndex r → ℝ, w ⬝ᵥ y = -lpM y := fun y ↦ by
    rw [lpM_def]; simp [w, dotProduct, Pi.single_apply]
  obtain ⟨y, hy_mem, hy_eq, hy_min⟩ := exists_min_lpFeasibleSet h₁ h₂ hnd
  have hle1 : lpM y ≤ lpM x := hy_min hx_ext.1
  have hwy : w ⬝ᵥ y ≤ w ⬝ᵥ x := hmax hy_mem
  rw [hdot y, hdot x] at hwy
  exact ⟨x, hx_ext.1, hx_rat, by linarith⟩

/-- Rationality of optimal LP solutions: for `0 < r`, there exists a rational optimal
coloring solution `(a, b, m)` over `ℚ` attaining `bipartiteAsymptoticMonoTouch r`. -/
theorem exists_rational_optimal_coloringSolution {r : ℕ} (hr : 0 < r) :
    ∃ (a b : Finset (Fin r) → ℚ) (m : ℚ),
      IsColoringSolution (fun R ↦ (a R : ℝ)) (fun R ↦ (b R : ℝ)) ∧
      (∀ i : Fin r,
        colorMarginal (fun R ↦ (a R : ℝ)) i + colorMarginal (fun R ↦ (b R : ℝ)) i ≤ (m : ℝ)) ∧
      (m : ℝ) = bipartiteAsymptoticMonoTouch r := by
  classical
  obtain ⟨P₁, P₂, hP⟩ := exists_supportLPValue_eq_bipartiteAsymptoticMonoTouch r
  by_cases hcond : P₁ = ∅ ∨ P₂ = ∅ ∨ ∃ R₁ ∈ P₁, ∃ R₂ ∈ P₂, Disjoint R₁ R₂
  · have hg2 : bipartiteAsymptoticMonoTouch r = 2 := by
      rw [← hP, supportLPValue_def, ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    let i0 : Fin r := ⟨0, hr⟩
    let a : Finset (Fin r) → ℚ := fun R ↦ if R = {i0} then 1 else 0
    have ha_sum : ∑ R : Finset (Fin r), (a R : ℝ) = 1 := by
      have ht : ∀ R : Finset (Fin r), (a R : ℝ) = if R = {i0} then 1 else 0 := fun R ↦ by
        dsimp only [a]; split_ifs <;> norm_num
      simp [ht]
    refine ⟨a, a, 2, ?_, ?_, by norm_num [hg2]⟩
    · refine isColoringSolution_of_nonneg
        (fun R ↦ by dsimp only [a]; split_ifs <;> norm_num)
        (fun R ↦ by dsimp only [a]; split_ifs <;> norm_num) ha_sum ha_sum ?_
      intro R₁ R₂ hdisj
      by_cases h1 : R₁ = {i0}
      · by_cases h2 : R₂ = {i0}
        · subst h1 h2
          exact False.elim (Finset.disjoint_left.mp hdisj
            (Finset.mem_singleton_self i0) (Finset.mem_singleton_self i0))
        · exact Or.inr (by simp [a, h2])
      · exact Or.inl (by simp [a, h1])
    · intro i
      have ha1 : colorMarginal (fun R ↦ (a R : ℝ)) i ≤ 1 := by
        rw [colorMarginal_def]
        exact (Finset.sum_le_univ_sum_of_nonneg fun R ↦ by
          dsimp only [a]; split_ifs <;> norm_num).trans ha_sum.le
      norm_num; linarith
  · push Not at hcond
    obtain ⟨h1, h2, hnd⟩ := hcond
    obtain ⟨x, hx_mem, hx_rat, hx_eq⟩ := exists_rational_min_lpFeasibleSet h1 h2 hnd
    rw [mem_ratPoints_iff] at hx_rat
    let a : Finset (Fin r) → ℚ := fun R ↦ (hx_rat (Sum.inl R)).choose
    let b : Finset (Fin r) → ℚ := fun R ↦ (hx_rat (Sum.inr (Sum.inl R))).choose
    let m : ℚ := (hx_rat (Sum.inr (Sum.inr ()))).choose
    have ha_eq : (fun R ↦ (a R : ℝ)) = lpA x := funext fun R ↦ by
      rw [lpA_def]; exact (hx_rat (Sum.inl R)).choose_spec
    have hb_eq : (fun R ↦ (b R : ℝ)) = lpB x := funext fun R ↦ by
      rw [lpB_def]; exact (hx_rat (Sum.inr (Sum.inl R))).choose_spec
    have hm_eq : (m : ℝ) = lpM x := by
      rw [lpM_def]; exact (hx_rat (Sum.inr (Sum.inr ()))).choose_spec
    refine ⟨a, b, m, ?_, fun i ↦ ?_, by rw [hm_eq, hx_eq, hP]⟩
    · rw [ha_eq, hb_eq]; exact isColoringSolution_of_mem_lpFeasibleSet hnd hx_mem
    · rw [ha_eq, hb_eq, hm_eq]; exact (mem_lpFeasibleSet_iff.mp hx_mem).2.2.2.2.2.1 i

/-! ### Section 3: Theorems 1, 2, and 3 -/

/-- Asymptotic lower bound on the finite extremal function: for all positive integers $n, r$,
$g(n, r) \ge g^*(r) \cdot n$. -/
theorem bipartiteMinMonoTouch_ge_asymptotic {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    bipartiteAsymptoticMonoTouch r * (n : ℝ) ≤ (bipartiteMinMonoTouch n r : ℝ) := by
  obtain ⟨f, hf⟩ := exists_coloring_maxTouchCount_eq (n := n) hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle := bipartiteAsymptoticMonoTouch_le_of_solution (isColoringSolution_exactProp hn f)
    fun i ↦ by
      rw [← colColorProp_eq_colorMarginal, ← rowColorProp_eq_colorMarginal, le_div_iff₀ hn_pos,
        ← touchCount_cast_eq_add_mul hn f i]
      exact Nat.cast_le.mpr (touchCount_le_maxTouchCount f i)
  rw [← hf]
  exact (le_div_iff₀ hn_pos).mp hle

private lemma exists_partition_of_card_sum {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (c : α → ℕ) (hsum : ∑ x : α, c x = n) :
    ∃ assign : Fin n → α,
      ∀ x : α, (Finset.univ.filter fun u : Fin n ↦ assign u = x).card = c x := by
  have hcard : Fintype.card (Σ x : α, Fin (c x)) = n := by
    rw [Fintype.card_sigma]; simpa [Fintype.card_fin] using hsum
  let e : Fin n ≃ Σ x : α, Fin (c x) := Fintype.equivOfCardEq (by simp [hcard])
  refine ⟨fun u ↦ (e u).1, fun x ↦ ?_⟩
  let g : Fin (c x) ↪ Fin n :=
    ⟨fun k ↦ e.symm ⟨x, k⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj (e.symm.injective h)).2⟩
  have hfilt : Finset.univ.filter (fun u : Fin n ↦ (e u).1 = x) = Finset.univ.map g := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      refine ⟨(hx ▸ (e u).2 : Fin (c x)), ?_⟩
      change e.symm ⟨x, (hx ▸ (e u).2 : Fin (c x))⟩ = u
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact Sigma.ext hx.symm (by subst hx; rfl)
    · rintro ⟨k, rfl⟩
      change (e (e.symm ⟨x, k⟩)).1 = x
      rw [Equiv.apply_symm_apply]
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma rat_scale_nat_cast {q : ℚ} {n : ℕ} (hq : 0 ≤ q) (hdvd : q.den ∣ n) :
    ((q.num.toNat * (n / q.den) : ℕ) : ℝ) = (q : ℝ) * (n : ℝ) := by
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hdiv : ((n / q.den : ℕ) : ℝ) = (n : ℝ) / (q.den : ℝ) := Nat.cast_div hdvd hden
  have htoNat : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  calc
    ((q.num.toNat * (n / q.den) : ℕ) : ℝ) =
        ((q.num.toNat : ℕ) : ℝ) * ((n / q.den : ℕ) : ℝ) := by simp
    _ = (q.num : ℝ) * ((n : ℝ) / (q.den : ℝ)) := by rw [htoNat, hdiv]
    _ = ((q.num : ℝ) / (q.den : ℝ)) * (n : ℝ) := by ring
    _ = (q : ℝ) * (n : ℝ) := by rw [← Rat.cast_def]

private lemma card_filter_le_marginal_mul {r n : ℕ} (a : Finset (Fin r) → ℚ)
    (ca : Finset (Fin r) → ℕ) (hca : ∀ R, (ca R : ℝ) = (a R : ℝ) * (n : ℝ))
    (assign : Fin n → Finset (Fin r))
    (hassign : ∀ R, (Finset.univ.filter fun u : Fin n ↦ assign u = R).card = ca R)
    (S : Finset (Fin n)) (i : Fin r) (hsub : ∀ u ∈ S, i ∈ assign u) :
    (S.card : ℝ) ≤ colorMarginal (fun R ↦ (a R : ℝ)) i * (n : ℝ) := by
  have hbi : S ⊆ (Finset.univ.filter fun R : Finset (Fin r) ↦ i ∈ R).biUnion
      (fun R ↦ Finset.univ.filter fun u : Fin n ↦ assign u = R) := fun u hu ↦
    Finset.mem_biUnion.mpr ⟨assign u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub u hu⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hle_nat : S.card ≤
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), ca R := by
    calc
      S.card ≤ ((Finset.univ.filter fun R : Finset (Fin r) ↦ i ∈ R).biUnion
          (fun R ↦ Finset.univ.filter fun u : Fin n ↦ assign u = R)).card :=
        Finset.card_le_card hbi
      _ = ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R),
            (Finset.univ.filter fun u : Fin n ↦ assign u = R).card := by
        rw [Finset.card_biUnion]
        intro R₁ _ R₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ,
          true_and]
        intro u h1 h2; exact hne (h1.symm.trans h2)
      _ = ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), ca R :=
        Finset.sum_congr rfl fun R _ ↦ hassign R
  have hcast : (S.card : ℝ) ≤
      ((∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), ca R : ℕ) : ℝ) :=
    Nat.cast_le.mpr hle_nat
  rw [Nat.cast_sum] at hcast
  simp_rw [hca] at hcast
  rwa [← Finset.sum_mul, ← colorMarginal_def] at hcast

private lemma exists_coloring_of_rational_solution {r : ℕ}
    {a b : Finset (Fin r) → ℚ} {m : ℚ}
    (hsol : IsColoringSolution (fun R ↦ (a R : ℝ)) (fun R ↦ (b R : ℝ)))
    (hm : ∀ i : Fin r,
      colorMarginal (fun R ↦ (a R : ℝ)) i + colorMarginal (fun R ↦ (b R : ℝ)) i ≤ (m : ℝ)) :
    ∃ N : ℕ, 0 < N ∧ ∀ t : ℕ, 0 < t →
      ∃ f : (completeBipartiteGraph (Fin (t * N)) (Fin (t * N))).EdgeLabeling (Fin r),
        ∀ i : Fin r, (touchCount f i : ℝ) ≤ (m : ℝ) * ((t * N : ℕ) : ℝ) := by
  classical
  let Na : ℕ := Finset.univ.lcm fun R : Finset (Fin r) ↦ (a R).den
  let Nb : ℕ := Finset.univ.lcm fun R : Finset (Fin r) ↦ (b R).den
  let N : ℕ := Na * Nb
  have hNa_pos : 0 < Na := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨R, -, hR⟩ := Finset.lcm_eq_zero_iff.mp h0; exact (a R).den_nz hR
  have hNb_pos : 0 < Nb := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨R, -, hR⟩ := Finset.lcm_eq_zero_iff.mp h0; exact (b R).den_nz hR
  rw [isColoringSolution_iff] at hsol
  refine ⟨N, Nat.mul_pos hNa_pos hNb_pos, fun t _ ↦ ?_⟩
  let n : ℕ := t * N
  let ca : Finset (Fin r) → ℕ := fun R ↦ (a R).num.toNat * (n / (a R).den)
  let cb : Finset (Fin r) → ℕ := fun R ↦ (b R).num.toNat * (n / (b R).den)
  have hca_cast : ∀ R, (ca R : ℝ) = (a R : ℝ) * (n : ℝ) := fun R ↦
    rat_scale_nat_cast (by exact_mod_cast (hsol.1 R).1)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Finset.dvd_lcm (Finset.mem_univ R)) Nb) t)
  have hcb_cast : ∀ R, (cb R : ℝ) = (b R : ℝ) * (n : ℝ) := fun R ↦
    rat_scale_nat_cast (by exact_mod_cast (hsol.2.1 R).1)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Finset.dvd_lcm (Finset.mem_univ R)) Na) t)
  have hca_sum : ∑ R : Finset (Fin r), ca R = n := by
    have hreal : ((∑ R : Finset (Fin r), ca R : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sum]; simp_rw [hca_cast]; rw [← Finset.sum_mul, hsol.2.2.1, one_mul]
    exact_mod_cast hreal
  have hcb_sum : ∑ R : Finset (Fin r), cb R = n := by
    have hreal : ((∑ R : Finset (Fin r), cb R : ℕ) : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sum]; simp_rw [hcb_cast]; rw [← Finset.sum_mul, hsol.2.2.2.1, one_mul]
    exact_mod_cast hreal
  obtain ⟨assignA, hassignA⟩ := exists_partition_of_card_sum ca hca_sum
  obtain ⟨assignB, hassignB⟩ := exists_partition_of_card_sum cb hcb_sum
  have hpair_ne : ∀ u v : Fin n, (assignA u ∩ assignB v).Nonempty := fun u v ↦ by
    have hca_pos : 0 < ca (assignA u) := by
      rw [← hassignA (assignA u)]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
    have hcb_pos : 0 < cb (assignB v) := by
      rw [← hassignB (assignB v)]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    have ha_ne : (a (assignA u) : ℝ) ≠ 0 := fun h0 ↦ by
      have h1 := hca_cast (assignA u); rw [h0, zero_mul] at h1
      have : ca (assignA u) = 0 := by exact_mod_cast h1
      omega
    have hb_ne : (b (assignB v) : ℝ) ≠ 0 := fun h0 ↦ by
      have h1 := hcb_cast (assignB v); rw [h0, zero_mul] at h1
      have : cb (assignB v) = 0 := by exact_mod_cast h1
      omega
    obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp fun hdisj ↦ by
      rcases hsol.2.2.2.2 (assignA u) (assignB v) hdisj with h0 | h0
      · exact ha_ne h0
      · exact hb_ne h0
    exact ⟨i, Finset.mem_inter.mpr ⟨hi1, hi2⟩⟩
  let f := ofColoringSquare (fun p : Fin n × Fin n ↦ (hpair_ne p.1 p.2).choose)
  refine ⟨f, fun i ↦ ?_⟩
  have hcol := card_filter_le_marginal_mul a ca hca_cast assignA hassignA
    (Finset.univ.filter fun u : Fin n ↦ i ∈ columnColorSet f u) i fun u hu ↦ by
      rw [Finset.mem_filter, mem_columnColorSet_iff] at hu
      obtain ⟨v, hv⟩ := hu.2
      rw [coloringSquare_ofColoringSquare] at hv
      exact (Finset.mem_inter.mp (hv ▸ (hpair_ne u v).choose_spec)).1
  have hrow := card_filter_le_marginal_mul b cb hcb_cast assignB hassignB
    (Finset.univ.filter fun v : Fin n ↦ i ∈ rowColorSet f v) i fun v hv ↦ by
      rw [Finset.mem_filter, mem_rowColorSet_iff] at hv
      obtain ⟨u, hu⟩ := hv.2
      rw [coloringSquare_ofColoringSquare] at hu
      exact (Finset.mem_inter.mp (hu ▸ (hpair_ne u v).choose_spec)).2
  rw [touchCount_eq_card_col_add_card_row, Nat.cast_add]
  calc
    ((Finset.univ.filter fun u : Fin n ↦ i ∈ columnColorSet f u).card : ℝ) +
        ((Finset.univ.filter fun v : Fin n ↦ i ∈ rowColorSet f v).card : ℝ) ≤
        colorMarginal (fun R ↦ (a R : ℝ)) i * (n : ℝ) +
          colorMarginal (fun R ↦ (b R : ℝ)) i * (n : ℝ) := add_le_add hcol hrow
    _ = (colorMarginal (fun R ↦ (a R : ℝ)) i + colorMarginal (fun R ↦ (b R : ℝ)) i) * (n : ℝ) :=
      (add_mul ..).symm
    _ ≤ (m : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (hm i) (Nat.cast_nonneg n)

/-- Periodic exact attainment: for every positive integer $r$, there exists a positive integer
$N$ such that $g(tN, r) = g^*(r) \cdot tN$ for all positive integers $t$. -/
theorem exists_period_bipartiteMinMonoTouch_eq {r : ℕ} (hr : 0 < r) :
    ∃ N : ℕ, 0 < N ∧ ∀ t : ℕ, 0 < t →
      (bipartiteMinMonoTouch (t * N) r : ℝ) =
        bipartiteAsymptoticMonoTouch r * ((t * N : ℕ) : ℝ) := by
  obtain ⟨a, b, m, hsol, hm, hm_eq⟩ := exists_rational_optimal_coloringSolution hr
  obtain ⟨N, hN_pos, hconstr⟩ := exists_coloring_of_rational_solution hsol hm
  refine ⟨N, hN_pos, fun t ht ↦ ?_⟩
  have hge := bipartiteMinMonoTouch_ge_asymptotic (Nat.mul_pos ht hN_pos) hr
  obtain ⟨f, hf⟩ := hconstr t ht
  obtain ⟨i, hi⟩ := exists_touchCount_eq_maxTouchCount hr f
  have hle : (bipartiteMinMonoTouch (t * N) r : ℝ) ≤
      bipartiteAsymptoticMonoTouch r * ((t * N : ℕ) : ℝ) := by
    calc
      (bipartiteMinMonoTouch (t * N) r : ℝ) ≤ (maxTouchCount f : ℝ) :=
        Nat.cast_le.mpr (bipartiteMinMonoTouch_le_maxTouchCount f)
      _ = (touchCount f i : ℝ) := by rw [hi]
      _ ≤ (m : ℝ) * ((t * N : ℕ) : ℝ) := hf i
      _ = bipartiteAsymptoticMonoTouch r * ((t * N : ℕ) : ℝ) := by rw [hm_eq]
  exact le_antisymm hle hge

private lemma card_filter_le_add_tail {n k : ℕ} (hk_le : k ≤ n) (p : Fin n → Prop)
    [DecidablePred p] (q : Fin k → Prop) [DecidablePred q]
    (himp : ∀ (u : Fin n) (hu : u.1 < k), p u → q ⟨u.1, hu⟩) :
    (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card + (n - k) := by
  let S_lo := Finset.univ.filter fun u : Fin n ↦ u.1 < k ∧ p u
  let S_hi := Finset.univ.filter fun u : Fin n ↦ k ≤ u.1
  have hsub : Finset.univ.filter p ⊆ S_lo ∪ S_hi := fun u hu ↦ by
    rw [Finset.mem_filter] at hu; rw [Finset.mem_union]
    by_cases h : u.1 < k
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h, hu.2⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, Nat.le_of_not_lt h⟩)
  have hlo : S_lo.card ≤ (Finset.univ.filter q).card := by
    let emb : Fin k ↪ Fin n :=
      ⟨fun u ↦ ⟨u.1, lt_of_lt_of_le u.2 hk_le⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hlo_sub : S_lo ⊆ (Finset.univ.filter q).map emb := fun u hu ↦ by
      rw [Finset.mem_filter] at hu; rw [Finset.mem_map]
      exact ⟨⟨u.1, hu.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp u hu.2.1 hu.2.2⟩,
        Fin.ext rfl⟩
    exact (Finset.card_le_card hlo_sub).trans (by rw [Finset.card_map])
  have hhi : S_hi.card ≤ n - k := by
    let emb : Fin (n - k) ↪ Fin n :=
      ⟨fun j ↦ ⟨k + j.1, by omega⟩, fun a b h ↦ by
        have hv : k + a.1 = k + b.1 := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega)⟩
    have hhi_sub : S_hi ⊆ Finset.univ.map emb := fun u hu ↦ by
      rw [Finset.mem_filter] at hu; rw [Finset.mem_map]
      refine ⟨⟨u.1 - k, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      change k + (u.1 - k) = u.1; omega
    exact (Finset.card_le_card hhi_sub).trans (by simp)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S_lo S_hi).trans
    (Nat.add_le_add hlo hhi))

/-- Additive-constant asymptotic upper bound: for every positive integer $r$, there exists a
constant $C_r$ depending only on $r$ such that $g(n, r) \le g^*(r) \cdot n + C_r$ for all
positive integers $n$. -/
theorem exists_const_bipartiteMinMonoTouch_le {r : ℕ} (hr : 0 < r) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      (bipartiteMinMonoTouch n r : ℝ) ≤ bipartiteAsymptoticMonoTouch r * (n : ℝ) + C := by
  obtain ⟨a, b, m, hsol, hm, hm_eq⟩ := exists_rational_optimal_coloringSolution hr
  obtain ⟨N, hN_pos, hconstr⟩ := exists_coloring_of_rational_solution hsol hm
  refine ⟨((2 * (N - 1) : ℕ) : ℝ), fun n _ ↦ ?_⟩
  have hg_nonneg : 0 ≤ bipartiteAsymptoticMonoTouch r :=
    (bipartiteAsymptoticMonoTouch_mem_Icc r).1
  by_cases hlt : n < N
  · let f := ofColoringSquare (fun _ : Fin n × Fin n ↦ (⟨0, hr⟩ : Fin r))
    obtain ⟨i, hi⟩ := exists_touchCount_eq_maxTouchCount hr f
    have hnat : bipartiteMinMonoTouch n r ≤ 2 * (N - 1) := by
      have h1 : bipartiteMinMonoTouch n r ≤ 2 * n :=
        (bipartiteMinMonoTouch_le_maxTouchCount f).trans (hi ▸ touchCount_le_two_mul f i)
      omega
    have hcast : (bipartiteMinMonoTouch n r : ℝ) ≤ ((2 * (N - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    linarith [mul_nonneg hg_nonneg (Nat.cast_nonneg n)]
  · push Not at hlt
    let t : ℕ := n / N
    have ht_pos : 0 < t := Nat.div_pos hlt hN_pos
    let k : ℕ := t * N
    have hk_pos : 0 < k := Nat.mul_pos ht_pos hN_pos
    have hk_le : k ≤ n := Nat.div_mul_le_self n N
    have hrem : n - k ≤ N - 1 := by
      have hmod : n % N < N := Nat.mod_lt n hN_pos
      have hdiv : n = k + n % N := by have := Nat.div_add_mod n N; dsimp only [k, t]; linarith
      omega
    obtain ⟨f, hf⟩ := hconstr t ht_pos
    let clamp : Fin n → Fin k := fun u ↦
      if hu : u.1 < k then ⟨u.1, hu⟩ else ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
    let F' : Fin n × Fin n → Fin r := fun p ↦ coloringSquare f (clamp p.1, clamp p.2)
    let f' := ofColoringSquare F'
    have hclamp_lt : ∀ u : Fin n, (hu : u.1 < k) → clamp u = ⟨u.1, hu⟩ := fun u hu ↦ by
      simp [clamp, hu]
    obtain ⟨i, hi⟩ := exists_touchCount_eq_maxTouchCount hr f'
    have hcol := card_filter_le_add_tail hk_le (fun u : Fin n ↦ i ∈ columnColorSet f' u)
      (fun u : Fin k ↦ i ∈ columnColorSet f u) fun u hu hmem ↦ by
        rw [mem_columnColorSet_iff] at hmem ⊢
        obtain ⟨v, hv⟩ := hmem; rw [coloringSquare_ofColoringSquare] at hv
        exact ⟨clamp v, by simpa [F', hclamp_lt u hu] using hv⟩
    have hrow := card_filter_le_add_tail hk_le (fun v : Fin n ↦ i ∈ rowColorSet f' v)
      (fun v : Fin k ↦ i ∈ rowColorSet f v) fun v hv hmem ↦ by
        rw [mem_rowColorSet_iff] at hmem ⊢
        obtain ⟨u, hu⟩ := hmem; rw [coloringSquare_ofColoringSquare] at hu
        exact ⟨clamp u, by simpa [F', hclamp_lt v hv] using hu⟩
    have htouch : touchCount f' i ≤ touchCount f i + 2 * (N - 1) := by
      rw [touchCount_eq_card_col_add_card_row, touchCount_eq_card_col_add_card_row]
      change (Finset.univ.filter fun u : Fin n ↦ i ∈ columnColorSet f' u).card +
          (Finset.univ.filter fun v : Fin n ↦ i ∈ rowColorSet f' v).card ≤
          (Finset.univ.filter fun u : Fin k ↦ i ∈ columnColorSet f u).card +
          (Finset.univ.filter fun v : Fin k ↦ i ∈ rowColorSet f v).card + 2 * (N - 1)
      omega
    have hcast_touch :
        (touchCount f' i : ℝ) ≤ (touchCount f i : ℝ) + ((2 * (N - 1) : ℕ) : ℝ) := by
      simpa [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr htouch
    calc
      (bipartiteMinMonoTouch n r : ℝ) ≤ (maxTouchCount f' : ℝ) :=
        Nat.cast_le.mpr (bipartiteMinMonoTouch_le_maxTouchCount f')
      _ = (touchCount f' i : ℝ) := by rw [hi]
      _ ≤ (touchCount f i : ℝ) + ((2 * (N - 1) : ℕ) : ℝ) := hcast_touch
      _ ≤ (m : ℝ) * (k : ℝ) + ((2 * (N - 1) : ℕ) : ℝ) := by linarith [hf i]
      _ = bipartiteAsymptoticMonoTouch r * (k : ℝ) + ((2 * (N - 1) : ℕ) : ℝ) := by rw [hm_eq]
      _ ≤ bipartiteAsymptoticMonoTouch r * (n : ℝ) + ((2 * (N - 1) : ℕ) : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk_le) hg_nonneg]

/-! ### Section 4: Continuum $[0, 1]^2$ Lebesgue Coloring Bridge -/

/-- Exact set of colors appearing in the vertical fiber `{x} × [0, 1]` of a unit-square
coloring `χ : [0, 1]^2 → Fin r`. -/
noncomputable def unitSquareColColors {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r) (x : Set.Icc (0 : ℝ) 1) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i : Fin r ↦ ∃ y : Set.Icc (0 : ℝ) 1, χ (x, y) = i

/-- Unfolding identity for `unitSquareColColors`. -/
theorem unitSquareColColors_def {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r) (x : Set.Icc (0 : ℝ) 1) :
    unitSquareColColors χ x =
      @Finset.filter (Fin r) (fun i ↦ ∃ y : Set.Icc (0 : ℝ) 1, χ (x, y) = i)
        (Classical.decPred _) Finset.univ := by
  unfold unitSquareColColors
  rfl

/-- Membership in `unitSquareColColors χ x` means some point `(x, y)` has color `i`. -/
@[simp, grind =]
theorem mem_unitSquareColColors_iff {r : ℕ}
    {χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r} {x : Set.Icc (0 : ℝ) 1} {i : Fin r} :
    i ∈ unitSquareColColors χ x ↔ ∃ y : Set.Icc (0 : ℝ) 1, χ (x, y) = i := by
  classical
  rw [unitSquareColColors_def]
  simp

/-- Exact set of colors appearing in the horizontal fiber `[0, 1] × {y}` of a unit-square
coloring `χ : [0, 1]^2 → Fin r`. -/
noncomputable def unitSquareRowColors {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r) (y : Set.Icc (0 : ℝ) 1) :
    Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun i : Fin r ↦ ∃ x : Set.Icc (0 : ℝ) 1, χ (x, y) = i

/-- Unfolding identity for `unitSquareRowColors`. -/
theorem unitSquareRowColors_def {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r) (y : Set.Icc (0 : ℝ) 1) :
    unitSquareRowColors χ y =
      @Finset.filter (Fin r) (fun i ↦ ∃ x : Set.Icc (0 : ℝ) 1, χ (x, y) = i)
        (Classical.decPred _) Finset.univ := by
  unfold unitSquareRowColors
  rfl

/-- Membership in `unitSquareRowColors χ y` means some point `(x, y)` has color `i`. -/
@[simp, grind =]
theorem mem_unitSquareRowColors_iff {r : ℕ}
    {χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r} {y : Set.Icc (0 : ℝ) 1} {i : Fin r} :
    i ∈ unitSquareRowColors χ y ↔ ∃ x : Set.Icc (0 : ℝ) 1, χ (x, y) = i := by
  classical
  rw [unitSquareRowColors_def]
  simp

/-- Lebesgue measure $a(R) = \mu(\{x \in [0, 1] : \chi(\{x\} \times [0, 1]) = R\})$ of the exact
column color-set fiber `R`. -/
noncomputable def unitSquareColExactProp {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r) (R : Finset (Fin r)) : ℝ :=
  (volume
    {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, unitSquareColColors χ ⟨x, hx⟩ = R}).toReal

/-- Unfolding identity for `unitSquareColExactProp`. -/
theorem unitSquareColExactProp_def {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r) (R : Finset (Fin r)) :
    unitSquareColExactProp χ R =
      (volume
        {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, unitSquareColColors χ ⟨x, hx⟩ = R}).toReal := by
  unfold unitSquareColExactProp
  rfl

/-- Lebesgue measure $b(R) = \mu(\{y \in [0, 1] : \chi([0, 1] \times \{y\}) = R\})$ of the exact
row color-set fiber `R`. -/
noncomputable def unitSquareRowExactProp {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r) (R : Finset (Fin r)) : ℝ :=
  (volume
    {y : ℝ | ∃ hy : y ∈ Set.Icc (0 : ℝ) 1, unitSquareRowColors χ ⟨y, hy⟩ = R}).toReal

/-- Unfolding identity for `unitSquareRowExactProp`. -/
theorem unitSquareRowExactProp_def {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r) (R : Finset (Fin r)) :
    unitSquareRowExactProp χ R =
      (volume
        {y : ℝ | ∃ hy : y ∈ Set.Icc (0 : ℝ) 1, unitSquareRowColors χ ⟨y, hy⟩ = R}).toReal := by
  unfold unitSquareRowExactProp
  rfl

private lemma exists_interval_partition_of_sum_one {α : Type*} [Fintype α]
    {w : α → ℝ} (hw0 : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    ∃ A : α → Set ℝ,
      (∀ x, Set.OrdConnected (A x)) ∧
      (∀ x, MeasurableSet (A x)) ∧
      Pairwise (fun x y ↦ Disjoint (A x) (A y)) ∧
      (⋃ x, A x) = Set.Icc (0 : ℝ) 1 ∧
      (∀ x, (volume (A x)).toReal = w x) ∧
      (∀ x, w x = 0 → A x = ∅) := by
  classical
  have hne : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ∑ x : α, w x = 0 := Finset.sum_eq_zero fun x _ ↦ False.elim (IsEmpty.false x)
    linarith
  let N := Fintype.card α
  let e : Fin N ≃ α := (Fintype.equivFin α).symm
  let p : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < k), w (e j)
  have hp0 : p 0 = 0 := by simp [p]
  have hpN : p N = 1 := by
    have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.1 < N) = Finset.univ := by ext j; simp
    rw [show p N = ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < N), w (e j) from rfl, hfilt]
    exact (Equiv.sum_comp e w).trans hsum
  have hp_succ : ∀ j : Fin N, p (j.1 + 1) = p j.1 + w (e j) := fun j ↦ by
    have hfilt : Finset.univ.filter (fun k : Fin N ↦ k.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun k : Fin N ↦ k.1 < j.1)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    change ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < j.1 + 1), w (e k) = _
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have hp_mono : Monotone p := fun a b hab ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, lt_of_lt_of_le hj.2 hab⟩)
      (fun _ _ _ ↦ hw0 _)
  have hpos_exists : ∃ j : Fin N, 0 < w (e j) := by
    by_contra hall
    push Not at hall
    have h0 : ∑ j : Fin N, w (e j) = 0 := Finset.sum_eq_zero fun j _ ↦
      le_antisymm (hall j) (hw0 (e j))
    linarith [(Equiv.sum_comp e w).symm.trans h0]
  let posSet : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ 0 < w (e j)
  have hposSet : posSet.Nonempty :=
    let ⟨j, hj⟩ := hpos_exists; ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let lastPos : Fin N := posSet.max' hposSet
  have hlast_pos : 0 < w (e lastPos) := (Finset.mem_filter.mp (Finset.max'_mem posSet hposSet)).2
  have hlast_after : ∀ j : Fin N, lastPos < j → w (e j) = 0 := fun j hgt ↦ by
    by_contra hne0
    exact not_lt_of_ge (Finset.le_max' posSet j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne (hw0 _) (Ne.symm hne0)⟩)) hgt
  have hp_last : p (lastPos.1 + 1) = 1 := by
    rw [← hpN]
    refine le_antisymm (hp_mono (Nat.succ_le_of_lt lastPos.2)) ?_
    have hsum_eq :
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < N), w (e k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k.1 < lastPos.1 + 1), w (e k) :=
      (Finset.sum_subset (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, k.2⟩)
        fun k _ hnot ↦ hlast_after k (show lastPos.1 < k.1 by
          rw [Finset.mem_filter] at hnot
          by_contra hle; exact hnot ⟨Finset.mem_univ k, by omega⟩)).symm
    exact hsum_eq.le
  let B : Fin N → Set ℝ := fun j ↦
    if j = lastPos then Set.Icc (p j.1) (p (j.1 + 1)) else Set.Ico (p j.1) (p (j.1 + 1))
  let A : α → Set ℝ := fun x ↦ B (e.symm x)
  have hB_zero : ∀ j, w (e j) = 0 → B j = ∅ := fun j hj ↦ by
    have hne_last : j ≠ lastPos := fun heq ↦ by subst heq; linarith
    simp [B, hne_last, hp_succ j, hj]
  have hB_disj : Pairwise fun j₁ j₂ ↦ Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : p (j₁.1 + 1) ≤ p j₂.1 := hp_mono (Nat.succ_le_of_lt hlt)
      by_cases hj₁ : j₁ = lastPos
      · subst hj₁; rw [hB_zero j₂ (hlast_after j₂ hlt)] at hx₂; exact hx₂
      · simp only [B, hj₁, ↓reduceIte] at hx₁
        have hx₂_lo : p j₂.1 ≤ x := by dsimp only [B] at hx₂; split_ifs at hx₂ <;> exact hx₂.1
        linarith [hx₁.2]
    · have hle : p (j₂.1 + 1) ≤ p j₁.1 := hp_mono (Nat.succ_le_of_lt hgt)
      by_cases hj₂ : j₂ = lastPos
      · subst hj₂; rw [hB_zero j₁ (hlast_after j₁ hgt)] at hx₁; exact hx₁
      · simp only [B, hj₂, ↓reduceIte] at hx₂
        have hx₁_lo : p j₁.1 ≤ x := by dsimp only [B] at hx₁; split_ifs at hx₁ <;> exact hx₁.1
        linarith [hx₂.2]
  have hB_union : (⋃ j : Fin N, B j) = Set.Icc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc]
    constructor
    · rintro ⟨j, hj⟩
      have h0 : 0 ≤ p j.1 := by rw [← hp0]; exact hp_mono (Nat.zero_le _)
      have h1 : p (j.1 + 1) ≤ 1 := by rw [← hpN]; exact hp_mono (Nat.succ_le_of_lt j.2)
      dsimp only [B] at hj; split_ifs at hj
      · exact ⟨h0.trans hj.1, hj.2.trans h1⟩
      · exact ⟨h0.trans hj.1, hj.2.le.trans h1⟩
    · rintro ⟨hx0, hx1⟩
      by_cases hxeq1 : x = 1
      · subst hxeq1
        refine ⟨lastPos, ?_⟩
        simp only [B, ↓reduceIte, Set.mem_Icc]
        exact ⟨by rw [← hpN]; exact hp_mono (Nat.le_of_lt lastPos.2), hp_last.ge⟩
      · have hxlt1 : x < 1 := lt_of_le_of_ne hx1 hxeq1
        let S := Finset.univ.filter fun j : Fin N ↦ x < p (j.1 + 1)
        have hSne : S.Nonempty :=
          ⟨lastPos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hp_last]; exact hxlt1⟩⟩
        let j₀ := S.min' hSne
        have hj₀_lt : x < p (j₀.1 + 1) := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
        have hj₀_lo : p j₀.1 ≤ x := by
          rcases Nat.eq_zero_or_pos j₀.1 with h0 | hpos
          · rw [h0, hp0]; exact hx0
          · let jprev : Fin N := ⟨j₀.1 - 1, lt_trans (Nat.sub_lt hpos Nat.one_pos) j₀.2⟩
            by_contra hgt; push Not at hgt
            exact not_lt_of_ge (Finset.min'_le S jprev (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by rwa [Nat.sub_add_cancel hpos]⟩))
              (Nat.sub_lt hpos Nat.one_pos)
        refine ⟨j₀, ?_⟩
        dsimp only [B]; split_ifs
        · exact ⟨hj₀_lo, hj₀_lt.le⟩
        · exact ⟨hj₀_lo, hj₀_lt⟩
  refine ⟨A,
    fun x ↦ by dsimp only [A, B]; split_ifs; exacts [Set.ordConnected_Icc, Set.ordConnected_Ico],
    fun x ↦ by dsimp only [A, B]; split_ifs; exacts [measurableSet_Icc, measurableSet_Ico],
    fun _ _ hne ↦ hB_disj (e.symm.injective.ne hne), ?_,
    fun x ↦ by
      dsimp only [A, B]; split_ifs
      · rw [Real.volume_Icc, hp_succ _, add_sub_cancel_left, ENNReal.toReal_ofReal (hw0 _)]
        simp
      · rw [Real.volume_Ico, hp_succ _, add_sub_cancel_left, ENNReal.toReal_ofReal (hw0 _)]
        simp,
    fun x hx ↦ hB_zero (e.symm x) (by simpa)⟩
  rw [← hB_union]; ext t; simp only [A, Set.mem_iUnion]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e.symm x, hx⟩, fun ⟨j, hj⟩ ↦ ⟨e j, by simpa using hj⟩⟩

/-- Forward continuum bridge: from any valid `IsColoringSolution a b`, there exist interval
partitions `A, B` of `[0, 1]` of Lebesgue measures `a(R), b(R)` and a unit-square coloring
`χ : [0, 1]^2 → Fin r` assigning every `(x, y) ∈ A R₁ × B R₂` a color in `R₁ ∩ R₂`. -/
theorem exists_unitSquareColoring_of_isColoringSolution {r : ℕ}
    {a b : Finset (Fin r) → ℝ} (hsol : IsColoringSolution a b) :
    ∃ (A B : Finset (Fin r) → Set ℝ) (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r),
      (∀ R, Set.OrdConnected (A R) ∧ MeasurableSet (A R) ∧ (volume (A R)).toReal = a R) ∧
      (∀ R, Set.OrdConnected (B R) ∧ MeasurableSet (B R) ∧ (volume (B R)).toReal = b R) ∧
      Pairwise (fun R₁ R₂ ↦ Disjoint (A R₁) (A R₂)) ∧
      Pairwise (fun R₁ R₂ ↦ Disjoint (B R₁) (B R₂)) ∧
      (⋃ R, A R) = Set.Icc (0 : ℝ) 1 ∧
      (⋃ R, B R) = Set.Icc (0 : ℝ) 1 ∧
      (∀ (R₁ R₂ : Finset (Fin r)) (x y : Set.Icc (0 : ℝ) 1),
        (x : ℝ) ∈ A R₁ → (y : ℝ) ∈ B R₂ → χ (x, y) ∈ R₁ ∩ R₂) := by
  classical
  rw [isColoringSolution_iff] at hsol
  obtain ⟨A, hAord, hAmeas, hAdisj, hAun, hAvol, hAz⟩ :=
    exists_interval_partition_of_sum_one (fun R ↦ (hsol.1 R).1) hsol.2.2.1
  obtain ⟨B, hBord, hBmeas, hBdisj, hBun, hBvol, hBz⟩ :=
    exists_interval_partition_of_sum_one (fun R ↦ (hsol.2.1 R).1) hsol.2.2.2.1
  have hlocA : ∀ x : Set.Icc (0 : ℝ) 1, ∃ R : Finset (Fin r), (x : ℝ) ∈ A R := fun x ↦
    Set.mem_iUnion.mp (by rw [hAun]; exact x.2)
  have hlocB : ∀ y : Set.Icc (0 : ℝ) 1, ∃ R : Finset (Fin r), (y : ℝ) ∈ B R := fun y ↦
    Set.mem_iUnion.mp (by rw [hBun]; exact y.2)
  have hpair_ne : ∀ (x y : Set.Icc (0 : ℝ) 1),
      ((hlocA x).choose ∩ (hlocB y).choose).Nonempty := fun x y ↦ by
    set R₁ := (hlocA x).choose
    set R₂ := (hlocB y).choose
    have ha_ne : a R₁ ≠ 0 := fun h0 ↦ by
      have hx := (hlocA x).choose_spec; rw [hAz R₁ h0] at hx; exact hx
    have hb_ne : b R₂ ≠ 0 := fun h0 ↦ by
      have hy := (hlocB y).choose_spec; rw [hBz R₂ h0] at hy; exact hy
    obtain ⟨i, hi1, hi2⟩ := Finset.not_disjoint_iff.mp fun hdisj ↦ by
      rcases hsol.2.2.2.2 R₁ R₂ hdisj with h0 | h0
      · exact ha_ne h0
      · exact hb_ne h0
    exact ⟨i, Finset.mem_inter.mpr ⟨hi1, hi2⟩⟩
  let χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r := fun p ↦ (hpair_ne p.1 p.2).choose
  refine ⟨A, B, χ, fun R ↦ ⟨hAord R, hAmeas R, hAvol R⟩, fun R ↦ ⟨hBord R, hBmeas R, hBvol R⟩,
    hAdisj, hBdisj, hAun, hBun, fun R₁ R₂ x y hx hy ↦ ?_⟩
  have hR₁ : (hlocA x).choose = R₁ := by
    by_contra hne; exact Set.disjoint_left.mp (hAdisj hne) (hlocA x).choose_spec hx
  have hR₂ : (hlocB y).choose = R₂ := by
    by_contra hne; exact Set.disjoint_left.mp (hBdisj hne) (hlocB y).choose_spec hy
  rw [← hR₁, ← hR₂]
  exact (hpair_ne x y).choose_spec

private lemma sum_fiber_volume_toReal {α : Type*}
    (g : Set.Icc (0 : ℝ) 1 → α) (s : Finset α)
    (hmeas : ∀ a ∈ s, MeasurableSet {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, g ⟨x, hx⟩ = a}) :
    ∑ a ∈ s, (volume {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, g ⟨x, hx⟩ = a}).toReal =
      (volume {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, g ⟨x, hx⟩ ∈ s}).toReal := by
  let S : α → Set ℝ := fun a ↦ {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, g ⟨x, hx⟩ = a}
  have hdisj : Set.PairwiseDisjoint (s : Set α) S := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
  have hfin : ∀ a ∈ s, volume (S a) ≠ ⊤ := fun a _ ↦
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun x ⟨hx, _⟩ ↦ hx)
  have hun : (⋃ a ∈ s, S a) = {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, g ⟨x, hx⟩ ∈ s} := by
    ext x
    simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ha, hx, hgx⟩ ↦ ⟨hx, hgx.symm ▸ ha⟩, fun ⟨hx, hg⟩ ↦ ⟨g ⟨x, hx⟩, hg, hx, rfl⟩⟩
  rw [← ENNReal.toReal_sum hfin, ← measure_biUnion_finset hdisj hmeas, hun]

/-- Reverse continuum bridge: any coloring `χ : [0, 1]^2 → Fin r` whose exact column and row
color-set fibers are Lebesgue measurable yields a valid `IsColoringSolution` via
`unitSquareColExactProp χ` and `unitSquareRowExactProp χ`. -/
theorem isColoringSolution_of_unitSquareColoring {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r)
    (hmeasCol : ∀ R : Finset (Fin r),
      MeasurableSet {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, unitSquareColColors χ ⟨x, hx⟩ = R})
    (hmeasRow : ∀ R : Finset (Fin r),
      MeasurableSet {y : ℝ | ∃ hy : y ∈ Set.Icc (0 : ℝ) 1, unitSquareRowColors χ ⟨y, hy⟩ = R}) :
    IsColoringSolution (unitSquareColExactProp χ) (unitSquareRowExactProp χ) := by
  refine isColoringSolution_of_nonneg
    (fun R ↦ by rw [unitSquareColExactProp_def]; exact ENNReal.toReal_nonneg)
    (fun R ↦ by rw [unitSquareRowExactProp_def]; exact ENNReal.toReal_nonneg) ?_ ?_ ?_
  · simp_rw [unitSquareColExactProp_def]
    rw [sum_fiber_volume_toReal (unitSquareColColors χ) Finset.univ (fun R _ ↦ hmeasCol R)]
    have heq : {x : ℝ | ∃ _ : x ∈ Set.Icc (0 : ℝ) 1,
        unitSquareColColors χ ⟨x, ‹_›⟩ ∈ Finset.univ} = Set.Icc (0 : ℝ) 1 := by
      ext x; simp
    rw [heq, Real.volume_Icc]; norm_num
  · simp_rw [unitSquareRowExactProp_def]
    rw [sum_fiber_volume_toReal (unitSquareRowColors χ) Finset.univ (fun R _ ↦ hmeasRow R)]
    have heq : {y : ℝ | ∃ _ : y ∈ Set.Icc (0 : ℝ) 1,
        unitSquareRowColors χ ⟨y, ‹_›⟩ ∈ Finset.univ} = Set.Icc (0 : ℝ) 1 := by
      ext y; simp
    rw [heq, Real.volume_Icc]; norm_num
  · intro R₁ R₂ hdisj
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hne1 :
        {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, unitSquareColColors χ ⟨x, hx⟩ = R₁}.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp; apply h1; rw [unitSquareColExactProp_def, hemp]; simp
    have hne2 :
        {y : ℝ | ∃ hy : y ∈ Set.Icc (0 : ℝ) 1, unitSquareRowColors χ ⟨y, hy⟩ = R₂}.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp; apply h2; rw [unitSquareRowExactProp_def, hemp]; simp
    obtain ⟨x, hx, hxR₁⟩ := hne1
    obtain ⟨y, hy, hyR₂⟩ := hne2
    exact Finset.disjoint_left.mp hdisj
      (by rw [← hxR₁, mem_unitSquareColColors_iff]; exact ⟨⟨y, hy⟩, rfl⟩)
      (by rw [← hyR₂, mem_unitSquareRowColors_iff]; exact ⟨⟨x, hx⟩, rfl⟩)

/-- Upper-bound helper for continuum colorings: any measurable unit-square coloring
`χ : [0, 1]^2 → Fin r` whose color-wise vertical and horizontal projection measures sum to at
most `m` yields `bipartiteAsymptoticMonoTouch r ≤ m`. -/
theorem bipartiteAsymptoticMonoTouch_le_of_unitSquareColoring {r : ℕ}
    (χ : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → Fin r) {m : ℝ}
    (hmeasCol : ∀ R : Finset (Fin r),
      MeasurableSet {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, unitSquareColColors χ ⟨x, hx⟩ = R})
    (hmeasRow : ∀ R : Finset (Fin r),
      MeasurableSet {y : ℝ | ∃ hy : y ∈ Set.Icc (0 : ℝ) 1, unitSquareRowColors χ ⟨y, hy⟩ = R})
    (hm : ∀ i : Fin r,
      (volume {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, i ∈ unitSquareColColors χ ⟨x, hx⟩}).toReal +
      (volume {y : ℝ | ∃ hy : y ∈ Set.Icc (0 : ℝ) 1, i ∈ unitSquareRowColors χ ⟨y, hy⟩}).toReal ≤
        m) :
    bipartiteAsymptoticMonoTouch r ≤ m := by
  refine bipartiteAsymptoticMonoTouch_le_of_solution
    (isColoringSolution_of_unitSquareColoring χ hmeasCol hmeasRow) fun i ↦ ?_
  have hA : colorMarginal (unitSquareColExactProp χ) i = (volume
      {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1, i ∈ unitSquareColColors χ ⟨x, hx⟩}).toReal := by
    rw [colorMarginal_def]; simp_rw [unitSquareColExactProp_def]
    rw [sum_fiber_volume_toReal (unitSquareColColors χ) _ (fun R _ ↦ hmeasCol R)]
    congr 2; ext x; simp
  have hB : colorMarginal (unitSquareRowExactProp χ) i = (volume
      {y : ℝ | ∃ hy : y ∈ Set.Icc (0 : ℝ) 1, i ∈ unitSquareRowColors χ ⟨y, hy⟩}).toReal := by
    rw [colorMarginal_def]; simp_rw [unitSquareRowExactProp_def]
    rw [sum_fiber_volume_toReal (unitSquareRowColors χ) _ (fun R _ ↦ hmeasRow R)]
    congr 2; ext y; simp
  rw [hA, hB]
  exact hm i

/-! ### Section 4: Theorems 4 and 5 -/

/-- General AM-GM lower bound: for every positive integer $r$,
$g^*(r) \ge \frac{2}{\sqrt{r}}$. -/
theorem two_div_sqrt_le_bipartiteAsymptoticMonoTouch {r : ℕ} (hr : 0 < r) :
    2 / Real.sqrt (r : ℝ) ≤ bipartiteAsymptoticMonoTouch r := by
  refine le_bipartiteAsymptoticMonoTouch_of_forall hr fun a b hsol ↦ ?_
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsum := hsol.one_le_sum_mul_colorMarginal
  have hex : ∃ i : Fin r, 1 / (r : ℝ) ≤ colorMarginal a i * colorMarginal b i := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin r, colorMarginal a i * colorMarginal b i <
        ∑ _i : Fin r, (1 / (r : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ ↦ hall i
    have hconst : ∑ _i : Fin r, (1 / (r : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_self hr_pos.ne']
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  have ha0 : 0 ≤ colorMarginal a i := hsol.colorMarginal_nonneg_left i
  have hb0 : 0 ≤ colorMarginal b i := hsol.colorMarginal_nonneg_right i
  have hsqrt_pos : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
  have hsq : (2 / Real.sqrt (r : ℝ)) ^ 2 ≤ (colorMarginal a i + colorMarginal b i) ^ 2 := by
    have h4 : (2 / Real.sqrt (r : ℝ)) ^ 2 = 4 / (r : ℝ) := by
      rw [div_pow, Real.sq_sqrt hr_pos.le]; norm_num
    have hamgm : 4 * (colorMarginal a i * colorMarginal b i) ≤
        (colorMarginal a i + colorMarginal b i) ^ 2 := by
      nlinarith [sq_nonneg (colorMarginal a i - colorMarginal b i)]
    have h4div : 4 / (r : ℝ) = 4 * (1 / (r : ℝ)) := by ring
    linarith
  nlinarith [sq_nonneg (colorMarginal a i + colorMarginal b i - 2 / Real.sqrt (r : ℝ)),
    div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsqrt_pos.le]

/-- Exact asymptotic value at perfect squares: for every positive integer $t$,
$g^*(t^2) = \frac{2}{t}$. -/
theorem bipartiteAsymptoticMonoTouch_sq {t : ℕ} (ht : 0 < t) :
    bipartiteAsymptoticMonoTouch (t ^ 2) = 2 / (t : ℝ) := by
  classical
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlb : 2 / (t : ℝ) ≤ bipartiteAsymptoticMonoTouch (t ^ 2) := by
    have h4 := two_div_sqrt_le_bipartiteAsymptoticMonoTouch (Nat.pow_pos (n := 2) ht)
    have hsqrt : Real.sqrt ((t ^ 2 : ℕ) : ℝ) = (t : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq ht_pos.le]
    rwa [hsqrt] at h4
  have hub : bipartiteAsymptoticMonoTouch (t ^ 2) ≤ 2 / (t : ℝ) := by
    let e : Fin t × Fin t ≃ Fin (t ^ 2) := finProdFinEquiv.trans (finCongr (sq t).symm)
    let colSet : Fin t → Finset (Fin (t ^ 2)) := fun c ↦
      Finset.univ.image fun j : Fin t ↦ e (c, j)
    let rowSet : Fin t → Finset (Fin (t ^ 2)) := fun j ↦
      Finset.univ.image fun c : Fin t ↦ e (c, j)
    have hcol_inj : Function.Injective colSet := fun c₁ c₂ heq ↦ by
      have hmem : e (c₁, ⟨0, ht⟩) ∈ colSet c₂ := by
        rw [← heq]; exact Finset.mem_image.mpr ⟨⟨0, ht⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      exact (Prod.mk.inj (e.injective hj)).1.symm
    have hrow_inj : Function.Injective rowSet := fun j₁ j₂ heq ↦ by
      have hmem : e (⟨0, ht⟩, j₁) ∈ rowSet j₂ := by
        rw [← heq]; exact Finset.mem_image.mpr ⟨⟨0, ht⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hmem
      exact (Prod.mk.inj (e.injective hc)).2.symm
    let colIm : Finset (Finset (Fin (t ^ 2))) := Finset.univ.image colSet
    let rowIm : Finset (Finset (Fin (t ^ 2))) := Finset.univ.image rowSet
    let a : Finset (Fin (t ^ 2)) → ℝ := fun R ↦ if R ∈ colIm then 1 / (t : ℝ) else 0
    let b : Finset (Fin (t ^ 2)) → ℝ := fun R ↦ if R ∈ rowIm then 1 / (t : ℝ) else 0
    have hsol : IsColoringSolution a b := by
      refine isColoringSolution_of_nonneg
        (fun R ↦ by dsimp only [a]; split_ifs <;> positivity)
        (fun R ↦ by dsimp only [b]; split_ifs <;> positivity) ?_ ?_ ?_
      · change ∑ R : Finset (Fin (t ^ 2)), (if R ∈ colIm then (1 / (t : ℝ)) else 0) = 1
        rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ colIm) = colIm by ext R; simp,
          Finset.sum_const, Finset.card_image_of_injective _ hcol_inj, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self ht_pos.ne']
      · change ∑ R : Finset (Fin (t ^ 2)), (if R ∈ rowIm then (1 / (t : ℝ)) else 0) = 1
        rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ rowIm) = rowIm by ext R; simp,
          Finset.sum_const, Finset.card_image_of_injective _ hrow_inj, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_self ht_pos.ne']
      · intro R₁ R₂ hdisj
        by_cases h1 : R₁ ∈ colIm
        · by_cases h2 : R₂ ∈ rowIm
          · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h2
            exact False.elim (Finset.disjoint_left.mp hdisj
              (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
              (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩))
          · exact Or.inr (ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h))
        · exact Or.inl (ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h))
    refine bipartiteAsymptoticMonoTouch_le_of_solution hsol fun i ↦ ?_
    let p := e.symm i
    have hi_eq : e p = i := e.apply_symm_apply i
    have ha_i : colorMarginal a i = 1 / (t : ℝ) := by
      rw [colorMarginal_eq_sum_ite]
      have ht_eq : ∀ R : Finset (Fin (t ^ 2)),
          (if i ∈ R then a R else 0) = if R = colSet p.1 then 1 / (t : ℝ) else 0 := fun R ↦ by
        by_cases hR : R = colSet p.1
        · subst hR
          have him : i ∈ colSet p.1 := by
            rw [← hi_eq]; exact Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩
          have hmem_im : colSet p.1 ∈ colIm := Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩
          simp only [him, ↓reduceIte, a, hmem_im]
        · by_cases hmem : R ∈ colIm
          · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hmem
            have hnot : i ∉ colSet c := fun hi_in ↦ by
              obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi_in
              exact hR (congrArg colSet (congrArg Prod.fst (e.injective (hj.trans hi_eq.symm))))
            simp only [hnot, hR, ↓reduceIte]
          · have ha0 : a R = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h)
            simp only [ha0, hR, ↓reduceIte, ite_self]
      simp [ht_eq]
    have hb_i : colorMarginal b i = 1 / (t : ℝ) := by
      rw [colorMarginal_eq_sum_ite]
      have ht_eq : ∀ R : Finset (Fin (t ^ 2)),
          (if i ∈ R then b R else 0) = if R = rowSet p.2 then 1 / (t : ℝ) else 0 := fun R ↦ by
        by_cases hR : R = rowSet p.2
        · subst hR
          have him : i ∈ rowSet p.2 := by
            rw [← hi_eq]; exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, rfl⟩
          have hmem_im : rowSet p.2 ∈ rowIm := Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, rfl⟩
          simp only [him, ↓reduceIte, b, hmem_im]
        · by_cases hmem : R ∈ rowIm
          · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hmem
            have hnot : i ∉ rowSet j := fun hi_in ↦ by
              obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hi_in
              exact hR (congrArg rowSet (congrArg Prod.snd (e.injective (hc.trans hi_eq.symm))))
            simp only [hnot, hR, ↓reduceIte]
          · have hb0 : b R = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hmem h)
            simp only [hb0, hR, ↓reduceIte, ite_self]
      simp [ht_eq]
    rw [ha_i, hb_i]
    exact (show 1 / (t : ℝ) + 1 / (t : ℝ) = 2 / (t : ℝ) by ring).le
  exact le_antisymm hub hlb

/-- Perfect-square specialization at $r = 1$: $g^*(1) = 2$. -/
theorem bipartiteAsymptoticMonoTouch_one : bipartiteAsymptoticMonoTouch 1 = 2 := by
  simpa using bipartiteAsymptoticMonoTouch_sq (t := 1) Nat.one_pos

/-- Perfect-square specialization at $r = 4$: $g^*(4) = 1$. -/
theorem bipartiteAsymptoticMonoTouch_four : bipartiteAsymptoticMonoTouch 4 = 1 := by
  have h := bipartiteAsymptoticMonoTouch_sq (t := 2) (by norm_num)
  norm_num at h
  exact h

/-- Perfect-square specialization at $r = 9$: $g^*(9) = \frac{2}{3}$. -/
theorem bipartiteAsymptoticMonoTouch_nine : bipartiteAsymptoticMonoTouch 9 = 2 / 3 := by
  have h := bipartiteAsymptoticMonoTouch_sq (t := 3) (by norm_num)
  norm_num at h
  exact h

end Papers.arxiv_2410_19076

end
