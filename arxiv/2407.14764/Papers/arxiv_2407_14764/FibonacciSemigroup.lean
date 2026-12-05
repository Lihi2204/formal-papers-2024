module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Gouveia, Amy Wiebe, "A Yannakakis-type
   theorem for lifts of affine semigroups", arXiv:2407.14764, https://arxiv.org/abs/2407.14764,
   DOI: https://doi.org/10.1137/24m1683470. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2407_14764.FibonacciMatrix
public import Papers.arxiv_2407_14764.SlackMatrix
public import Papers.arxiv_2407_14764.Yannakakis

import PaperLib.Data.Nat.Zeckendorf
import Mathlib.Tactic.Positivity

/-!
# Fibonacci Affine Semigroups, Duality, Minimal Generators, and Unbounded Lifts

The Fibonacci family of planar positive normal affine semigroups `\Gamma_n^{\mathrm{Fib}}`
(`1 ≤ n`), their monotonicity and golden-ratio intersection limit, their dual semigroups, explicit
primal and dual Hilbert bases, identification of `fibSlackMatrix n` as a slack matrix of
`fibSemigroup n`, and arbitrarily large minimal lift sizes for 2-dimensional affine semigroups
under standard Lean axioms:
- `fibSemigroup n`: `ℤ² ∩ {(x, y) ∈ ℝ² | 0 ≤ F_{2n} y ≤ F_{2n + 2} x}`, together with lattice,
  cone, dimension-`2`, positivity, and normality properties for `1 ≤ n`;
- Lemma 5.3 (`\label{lem:fibsemigroupprop}`): strict anti-monotonicity `fibSemigroup (k + 1) <
  fibSemigroup k`, limit intersection `⋂_{n ≥ 1} \Gamma_n^{\mathrm{Fib}} = ℤ² ∩ {(x, y) |
  0 ≤ y ≤ \phi^2 x}`, and explicit description of `dualSemigroup (fibSemigroup n)`;
- Lemma 5.4: explicit minimal generating families `fibPrimalGen n` and `fibDualGen n`, minimal
  generating sets `minGenSet (fibSemigroup n)` and `minGenSet (dualSemigroup (fibSemigroup n))`,
  and `IsSlackMatrixOf (fibSemigroup n) (fibSlackMatrix n)`;
- Corollary 5.8 (`\label{cor:semilift}`): 2-dimensional positive normal affine semigroups with
  minimal lifts of arbitrarily large size (`exists_dim_two_minLiftSize_ge`,
  `minLiftSize_fibSemigroup_eq`).

## Main declarations

- `Papers.«arxiv-2407.14764».fibSemigroup`,
  `Papers.«arxiv-2407.14764».diffLattice_fibSemigroup`,
  `Papers.«arxiv-2407.14764».realCone_fibSemigroup`,
  `Papers.«arxiv-2407.14764».isPositiveAffineSemigroup_fibSemigroup`,
  `Papers.«arxiv-2407.14764».isNormalSemigroup_fibSemigroup`,
  `Papers.«arxiv-2407.14764».finrank_latticeSpan_fibSemigroup`
- `Papers.«arxiv-2407.14764».fibSemigroup_strictAnti`,
  `Papers.«arxiv-2407.14764».iInter_fibSemigroup_eq`,
  `Papers.«arxiv-2407.14764».dualSemigroup_fibSemigroup`,
  `Papers.«arxiv-2407.14764».mem_dualSemigroup_fibSemigroup_iff`
- `Papers.«arxiv-2407.14764».fibPrimalGen`,
  `Papers.«arxiv-2407.14764».fibDualGen`,
  `Papers.«arxiv-2407.14764».fibPrimalGenFinset`,
  `Papers.«arxiv-2407.14764».fibDualGenFinset`,
  `Papers.«arxiv-2407.14764».closure_fibPrimalGen`,
  `Papers.«arxiv-2407.14764».closure_fibDualGen`,
  `Papers.«arxiv-2407.14764».isMinimalGeneratingFamily_fibPrimalGen`,
  `Papers.«arxiv-2407.14764».isMinimalGeneratingFamily_fibDualGen`,
  `Papers.«arxiv-2407.14764».minGenSet_fibSemigroup`,
  `Papers.«arxiv-2407.14764».minGenSet_dualSemigroup_fibSemigroup`,
  `Papers.«arxiv-2407.14764».isSlackMatrixOf_fibSemigroup`
- `Papers.«arxiv-2407.14764».minLiftSize_fibSemigroup_eq`,
  `Papers.«arxiv-2407.14764».exists_dim_two_minLiftSize_ge`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- Section 5.1 (`\label{sec:fib}`, lines 618–622): `fibSemigroup`, `diffLattice_fibSemigroup`,
  `realCone_fibSemigroup`, `isPositiveAffineSemigroup_fibSemigroup`,
  `isNormalSemigroup_fibSemigroup`, `finrank_latticeSpan_fibSemigroup`.
- Lemma 5.3 (`\label{lem:fibsemigroupprop}`, lines 624–641): `fibSemigroup_strictAnti`,
  `iInter_fibSemigroup_eq`, `dualSemigroup_fibSemigroup`, `mem_dualSemigroup_fibSemigroup_iff`.
- Lemma 5.4 (lines 645–676): `fibPrimalGen`, `fibDualGen`, `fibPrimalGenFinset`,
  `fibDualGenFinset`, `closure_fibPrimalGen`, `closure_fibDualGen`,
  `isMinimalGeneratingFamily_fibPrimalGen`, `isMinimalGeneratingFamily_fibDualGen`,
  `minGenSet_fibSemigroup`, `minGenSet_dualSemigroup_fibSemigroup`,
  `isSlackMatrixOf_fibSemigroup`.
- Corollary 5.8 (`\label{cor:semilift}`, lines 758–761): `minLiftSize_fibSemigroup_eq`,
  `exists_dim_two_minLiftSize_ge`.
-/

public section

namespace Papers.arxiv_2407_14764

open Function Matrix
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ

/-! ### 1. Fibonacci Semigroups: Definition, Cone, Lattice, and Basic Properties -/

section FibSemigroupDef

/-- The `n`-th Fibonacci semigroup
`\Gamma_n^{\mathrm{Fib}} = \mathbb{Z}^2 \cap \{(x, y) \in \mathbb{R}^2 \mid
0 \le F_{2n} y \le F_{2n + 2} x\}`. -/
noncomputable def fibSemigroup (n : ℕ) : AddSubmonoid (E (Fin 2)) where
  carrier := {v | v ∈ stdLattice 2 ∧ 0 ≤ (Nat.fib (2 * n) : ℝ) * v 1 ∧
    (Nat.fib (2 * n) : ℝ) * v 1 ≤ (Nat.fib (2 * n + 2) : ℝ) * v 0}
  zero_mem' := ⟨zero_mem _, by simp, by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1,
    by simp only [PiLp.add_apply, mul_add]; exact add_nonneg ha.2.1 hb.2.1,
    by simp only [PiLp.add_apply, mul_add]; linarith [ha.2.2, hb.2.2]⟩

theorem fibSemigroup_def (n : ℕ) :
    (fibSemigroup n : Set (E (Fin 2))) =
      {v | v ∈ stdLattice 2 ∧ 0 ≤ (Nat.fib (2 * n) : ℝ) * v 1 ∧
        (Nat.fib (2 * n) : ℝ) * v 1 ≤ (Nat.fib (2 * n + 2) : ℝ) * v 0} := by
  ext v; rfl

@[simp, grind =]
theorem mem_fibSemigroup_iff {n : ℕ} {v : E (Fin 2)} :
    v ∈ fibSemigroup n ↔ v ∈ stdLattice 2 ∧ 0 ≤ (Nat.fib (2 * n) : ℝ) * v 1 ∧
      (Nat.fib (2 * n) : ℝ) * v 1 ≤ (Nat.fib (2 * n + 2) : ℝ) * v 0 := by
  rw [← SetLike.mem_coe, fibSemigroup_def, Set.mem_ofPred_eq]

private lemma fib_two_mul_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Nat.fib (2 * n) :=
  Nat.fib_pos.mpr (by omega)

private lemma fib_two_mul_add_two_pos (n : ℕ) : 0 < Nat.fib (2 * n + 2) :=
  Nat.fib_pos.mpr (by omega)

private lemma mem_fibSemigroup_iff_int {n : ℕ} (hn : 1 ≤ n) {v : E (Fin 2)} :
    v ∈ fibSemigroup n ↔ ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧
      0 ≤ z 1 ∧ (Nat.fib (2 * n) : ℤ) * z 1 ≤ (Nat.fib (2 * n + 2) : ℤ) * z 0 := by
  rw [mem_fibSemigroup_iff, mem_stdLattice_iff]
  refine ⟨fun ⟨⟨z, hz⟩, h0, h1⟩ ↦ ⟨z, hz, ?_, ?_⟩, fun ⟨z, hz, h0, h1⟩ ↦ ⟨⟨z, hz⟩, ?_, ?_⟩⟩
  · subst hz; simp only [intVecToEuclidean_apply] at h0
    exact_mod_cast nonneg_of_mul_nonneg_right h0 (by exact_mod_cast fib_two_mul_pos hn)
  · subst hz; simp only [intVecToEuclidean_apply] at h1; exact_mod_cast h1
  · subst hz; simp only [intVecToEuclidean_apply]
    exact mul_nonneg (Nat.cast_nonneg _) (Int.cast_nonneg_iff.mpr h0)
  · subst hz; simp only [intVecToEuclidean_apply]; exact_mod_cast h1

private lemma one_zero_mem_fibSemigroup (n : ℕ) :
    intVecToEuclidean ![1, 0] ∈ fibSemigroup n := by
  rw [mem_fibSemigroup_iff]; refine ⟨⟨![1, 0], rfl⟩, by simp, ?_⟩
  simp only [intVecToEuclidean_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Int.cast_zero, Int.cast_one, mul_zero, mul_one]
  exact Nat.cast_nonneg _

private lemma one_one_mem_fibSemigroup (n : ℕ) :
    intVecToEuclidean ![1, 1] ∈ fibSemigroup n := by
  rw [mem_fibSemigroup_iff]; refine ⟨⟨![1, 1], rfl⟩, by simp, ?_⟩
  simp only [intVecToEuclidean_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one,
    mul_one, Matrix.cons_val_zero]
  exact_mod_cast Nat.fib_mono (by omega : 2 * n ≤ 2 * n + 2)

private lemma extremum_mem_fibSemigroup (n : ℕ) :
    intVecToEuclidean ![(Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 2) : ℤ)] ∈
      fibSemigroup n := by
  rw [mem_fibSemigroup_iff]
  refine ⟨⟨![(Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 2) : ℤ)], rfl⟩, ?_, ?_⟩
  · simp only [intVecToEuclidean_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_natCast]; positivity
  · simp only [intVecToEuclidean_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_natCast, Matrix.cons_val_zero]; rw [mul_comm]

private lemma coords_nonneg_of_mem_fibSemigroup {n : ℕ} (hn : 1 ≤ n) {v : E (Fin 2)}
    (hv : v ∈ fibSemigroup n) : 0 ≤ v 0 ∧ 0 ≤ v 1 := by
  obtain ⟨z, rfl, hz1, hzle⟩ := (mem_fibSemigroup_iff_int hn).mp hv
  have hf2n : 0 < (Nat.fib (2 * n) : ℤ) := Int.natCast_pos.mpr (fib_two_mul_pos hn)
  have hf2n2 : 0 < (Nat.fib (2 * n + 2) : ℤ) := Int.natCast_pos.mpr (fib_two_mul_add_two_pos n)
  have hz0 : 0 ≤ z 0 := nonneg_of_mul_nonneg_right (le_trans (mul_nonneg hf2n.le hz1) hzle) hf2n2
  exact ⟨by simp only [intVecToEuclidean_apply]; exact_mod_cast hz0,
    by simp only [intVecToEuclidean_apply]; exact_mod_cast hz1⟩

/-- For every `n : ℕ`, the difference lattice of `fibSemigroup n` is the full lattice
`stdLattice 2`. -/
theorem diffLattice_fibSemigroup (n : ℕ) :
    diffLattice (fibSemigroup n) = stdLattice 2 := by
  refine le_antisymm ((AddSubgroup.closure_le (stdLattice 2)).mpr fun _ hx ↦ hx.1) ?_
  rintro v ⟨z, rfl⟩
  have h10 : intVecToEuclidean ![1, 0] ∈ diffLattice (fibSemigroup n) :=
    AddSubgroup.subset_closure (one_zero_mem_fibSemigroup n)
  have h01 : intVecToEuclidean ![0, 1] ∈ diffLattice (fibSemigroup n) := by
    have hsub : intVecToEuclidean ![1, 1] - intVecToEuclidean ![1, 0] =
        intVecToEuclidean ![0, 1] := by ext i; fin_cases i <;> simp
    rw [← hsub]; exact sub_mem (AddSubgroup.subset_closure (one_one_mem_fibSemigroup n)) h10
  rw [show intVecToEuclidean z = z 0 • intVecToEuclidean ![1, 0] +
    z 1 • intVecToEuclidean ![0, 1] by ext i; fin_cases i <;> simp]
  exact add_mem (zsmul_mem h10 (z 0)) (zsmul_mem h01 (z 1))

/-- For `1 ≤ n`, the real cone of `fibSemigroup n` is generated by `(1, 0)` and
`(F_{2n}, F_{2n + 2})`. -/
theorem realCone_fibSemigroup {n : ℕ} (hn : 1 ≤ n) :
    realCone (fibSemigroup n) =
      PointedCone.hull ℝ
        {intVecToEuclidean ![1, 0],
          intVecToEuclidean ![(Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 2) : ℤ)]} := by
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · have hfg : (0 : ℝ) < Nat.fib (2 * n) := by exact_mod_cast fib_two_mul_pos hn
    have hfg2 : (0 : ℝ) < Nat.fib (2 * n + 2) := by exact_mod_cast fib_two_mul_add_two_pos n
    obtain ⟨_, h0, h1⟩ := mem_fibSemigroup_iff.mp hv
    have hc1 : 0 ≤ v 0 - (Nat.fib (2 * n) : ℝ) / (Nat.fib (2 * n + 2) : ℝ) * v 1 := by
      have hdiv : (Nat.fib (2 * n) : ℝ) * v 1 / (Nat.fib (2 * n + 2) : ℝ) ≤ v 0 :=
        (div_le_iff₀ hfg2).mpr (by linarith)
      have heq : (Nat.fib (2 * n) : ℝ) / (Nat.fib (2 * n + 2) : ℝ) * v 1 =
          (Nat.fib (2 * n) : ℝ) * v 1 / (Nat.fib (2 * n + 2) : ℝ) := by ring
      linarith
    have hc2 : 0 ≤ v 1 / (Nat.fib (2 * n + 2) : ℝ) :=
      div_nonneg (nonneg_of_mul_nonneg_right h0 hfg) hfg2.le
    have hsum :
        (v 0 - (Nat.fib (2 * n) : ℝ) / (Nat.fib (2 * n + 2) : ℝ) * v 1) •
            intVecToEuclidean ![1, 0] +
          (v 1 / (Nat.fib (2 * n + 2) : ℝ)) •
            intVecToEuclidean ![(Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 2) : ℤ)] = v := by
      ext i; fin_cases i <;> simp [field]
    rw [← hsum]
    exact add_mem
      (PointedCone.smul_mem _ hc1 (PointedCone.subset_hull (Set.mem_insert _ _)))
      (PointedCone.smul_mem _ hc2
        (PointedCone.subset_hull (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · rintro v (rfl | rfl)
    · exact PointedCone.subset_hull (one_zero_mem_fibSemigroup n)
    · exact PointedCone.subset_hull (extremum_mem_fibSemigroup n)

/-- For `1 ≤ n`, `fibSemigroup n` is a normal affine semigroup (`Γ_n^{\mathrm{Fib}} = Λ ∩ K`). -/
theorem isNormalSemigroup_fibSemigroup {n : ℕ} (hn : 1 ≤ n) :
    IsNormalSemigroup (fibSemigroup n) := by
  refine le_antisymm (le_semigroupNormalization (fibSemigroup n)) fun v hv ↦ ?_
  rw [mem_semigroupNormalization_iff, diffLattice_fibSemigroup n, realCone_fibSemigroup hn] at hv
  have hmem : ∀ x ∈ PointedCone.hull ℝ
      ({intVecToEuclidean ![1, 0],
        intVecToEuclidean ![(Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 2) : ℤ)]} :
        Set (E (Fin 2))),
      0 ≤ (Nat.fib (2 * n) : ℝ) * x 1 ∧
        (Nat.fib (2 * n) : ℝ) * x 1 ≤ (Nat.fib (2 * n + 2) : ℝ) * x 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ⟨by simp, by simp⟩
      (fun _ _ _ _ ha hb ↦ ⟨by simp; linarith, by simp; linarith⟩)
      (fun c a _ ha ↦ ⟨by have hc : 0 ≤ (c : ℝ) := c.2; change 0 ≤ (Nat.fib (2 * n) : ℝ) *
          ((c : ℝ) * a 1); nlinarith [ha.1],
        by have hc : 0 ≤ (c : ℝ) := c.2; change (Nat.fib (2 * n) : ℝ) * ((c : ℝ) * a 1) ≤
          (Nat.fib (2 * n + 2) : ℝ) * ((c : ℝ) * a 0); nlinarith [ha.2]⟩) hx
    rintro y (rfl | rfl)
    · simp
    · simp only [intVecToEuclidean_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Int.cast_natCast, Matrix.cons_val_zero]
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), le_of_eq (mul_comm _ _)⟩
  obtain ⟨h0, h1⟩ := hmem v hv.2
  exact mem_fibSemigroup_iff.mpr ⟨hv.1, h0, h1⟩

/-- For every `n : ℕ`, `latticeSpan (diffLattice (fibSemigroup n))` has real dimension `2`. -/
theorem finrank_latticeSpan_fibSemigroup (n : ℕ) :
    Module.finrank ℝ (latticeSpan (diffLattice (fibSemigroup n))) = 2 := by
  rw [diffLattice_fibSemigroup n]
  have htop : latticeSpan (stdLattice 2) = ⊤ := by
    refine top_unique fun v _ ↦ ?_
    rw [show v = v 0 • intVecToEuclidean ![1, 0] + v 1 • intVecToEuclidean ![0, 1] by
      ext i; fin_cases i <;> simp]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨![1, 0], rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨![0, 1], rfl⟩))
  rw [htop, finrank_top, finrank_euclideanSpace_fin]

end FibSemigroupDef

/-! ### 2. Lemma 5.3: Strict Anti-Monotonicity, Golden Ratio Limit, and Dual Semigroup -/

section Lemma53

/-- Strict anti-monotonicity of the Fibonacci semigroups: `fibSemigroup (k + 1) < fibSemigroup k`
for all `1 ≤ k`. -/
theorem fibSemigroup_strictAnti {k : ℕ} (hk : 1 ≤ k) :
    fibSemigroup (k + 1) < fibSemigroup k := by
  have hcat := fib_two_mul_add_two_mul_fib_two_mul_sub_two (n := k + 1) (by omega)
  rw [show 2 * (k + 1) - 2 = 2 * k by omega, show 2 * (k + 1) = 2 * k + 2 by ring,
    show 2 * k + 2 + 2 = 2 * k + 4 by ring] at hcat
  have hle : fibSemigroup (k + 1) ≤ fibSemigroup k := by
    intro v hv
    obtain ⟨z, rfl, hz1, hzle⟩ := (mem_fibSemigroup_iff_int (by omega : 1 ≤ k + 1)).mp hv
    refine (mem_fibSemigroup_iff_int hk).mpr ⟨z, rfl, hz1, ?_⟩
    have hf2k2 : 0 < (Nat.fib (2 * k + 2) : ℤ) := Int.natCast_pos.mpr (fib_two_mul_add_two_pos k)
    have hpos_big : 0 < (Nat.fib (2 * k + 4) : ℤ) :=
      Int.natCast_pos.mpr (Nat.fib_pos.mpr (by omega))
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 + 2 = 2 * k + 4 by ring] at hzle
    have hstep : (Nat.fib (2 * k + 4) : ℤ) * (Nat.fib (2 * k) : ℤ) ≤
        (Nat.fib (2 * k + 2) : ℤ) ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hstep hz1
    have h2 := mul_le_mul_of_nonneg_left hzle hf2k2.le
    exact le_of_mul_le_mul_left (by nlinarith :
      (Nat.fib (2 * k + 4) : ℤ) * ((Nat.fib (2 * k) : ℤ) * z 1) ≤
        (Nat.fib (2 * k + 4) : ℤ) * ((Nat.fib (2 * k + 2) : ℤ) * z 0)) hpos_big
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem : intVecToEuclidean ![(Nat.fib (2 * k) : ℤ), (Nat.fib (2 * k + 2) : ℤ)] ∈
      fibSemigroup (k + 1) := heq ▸ extremum_mem_fibSemigroup k
  obtain ⟨_, _, hcontra⟩ := mem_fibSemigroup_iff.mp hmem
  simp only [intVecToEuclidean_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Int.cast_natCast, Matrix.cons_val_zero] at hcontra
  have hcontraZ : (Nat.fib (2 * (k + 1)) : ℤ) * Nat.fib (2 * k + 2) ≤
      (Nat.fib (2 * (k + 1) + 2) : ℤ) * Nat.fib (2 * k) := by exact_mod_cast hcontra
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, show 2 * k + 2 + 2 = 2 * k + 4 by ring] at hcontraZ
  linarith

private lemma fib_two_mul_add_two_sub_goldenRatio_sq_mul_fib_two_mul (n : ℕ) :
    (Nat.fib (2 * n + 2) : ℝ) - Real.goldenRatio ^ 2 * Nat.fib (2 * n) =
      Real.goldenConj ^ (2 * n) := by
  have h1 := Real.fib_succ_sub_goldenRatio_mul_fib (2 * n)
  have h2 := Real.fib_succ_sub_goldenRatio_mul_fib (2 * n + 1)
  have hcalc : (Nat.fib (2 * n + 2) : ℝ) - Real.goldenRatio ^ 2 * Nat.fib (2 * n) =
      (Nat.fib (2 * n + 2) - Real.goldenRatio * Nat.fib (2 * n + 1)) +
        Real.goldenRatio * (Nat.fib (2 * n + 1) - Real.goldenRatio * Nat.fib (2 * n)) := by ring
  rw [hcalc, h2, h1, show Real.goldenConj ^ (2 * n + 1) =
    Real.goldenConj ^ (2 * n) * Real.goldenConj by ring]
  have hmul : Real.goldenConj + Real.goldenRatio = 1 := by
    linarith [Real.goldenRatio_add_goldenConj]
  calc
    Real.goldenConj ^ (2 * n) * Real.goldenConj + Real.goldenRatio * Real.goldenConj ^ (2 * n)
        = Real.goldenConj ^ (2 * n) * (Real.goldenConj + Real.goldenRatio) := by ring
    _ = Real.goldenConj ^ (2 * n) := by rw [hmul, mul_one]

/-- Intersection limit of the Fibonacci semigroup family:
`⋂_{n ≥ 1} \Gamma_n^{\mathrm{Fib}} = \mathbb{Z}^2 \cap \{(x, y) \in \mathbb{R}^2 \mid
0 \le y \le \phi^2 x\}`. -/
theorem iInter_fibSemigroup_eq :
    ⋂ n : {n : ℕ // 1 ≤ n}, (fibSemigroup n.1 : Set (E (Fin 2))) =
      {v | v ∈ stdLattice 2 ∧ 0 ≤ v 1 ∧ v 1 ≤ Real.goldenRatio ^ 2 * v 0} := by
  ext v
  simp only [Set.mem_iInter, SetLike.mem_coe, Subtype.forall, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨hv_lat, hv1, hv_slope⟩ n hn ↦ ?_⟩
  · have hv1_mem := h 1 le_rfl
    refine ⟨(mem_fibSemigroup_iff.mp hv1_mem).1,
      (coords_nonneg_of_mem_fibSemigroup le_rfl hv1_mem).2, ?_⟩
    by_contra! hgt
    let ε := v 1 - Real.goldenRatio ^ 2 * v 0
    have hε : 0 < ε := sub_pos.mpr hgt
    have hpsi_lt : Real.goldenConj ^ 2 < 1 := by
      have := Real.neg_one_lt_goldenConj; have := Real.goldenConj_neg; nlinarith
    have hv0_nonneg : 0 ≤ v 0 := (coords_nonneg_of_mem_fibSemigroup le_rfl hv1_mem).1
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (x := ε / (v 0 + 1))
      (div_pos hε (by linarith)) hpsi_lt
    let N := m + 1
    have hvN := (mem_fibSemigroup_iff.mp (h N (by omega))).2.2
    have hdiff := fib_two_mul_add_two_sub_goldenRatio_sq_mul_fib_two_mul N
    have hpow_le : Real.goldenConj ^ (2 * N) ≤ (Real.goldenConj ^ 2) ^ m := by
      rw [pow_mul]; exact pow_le_pow_of_le_one (sq_nonneg _) hpsi_lt.le (by omega)
    have hpow0 : 0 ≤ Real.goldenConj ^ (2 * N) := by rw [pow_mul]; positivity
    have h2 : Real.goldenConj ^ (2 * N) * (v 0 + 1) < ε :=
      (lt_div_iff₀ (by linarith)).mp (hpow_le.trans_lt hm)
    have hpow_lt' : Real.goldenConj ^ (2 * N) * v 0 < ε := by nlinarith
    have hineq : (Nat.fib (2 * N + 2) : ℝ) * v 0 -
        Real.goldenRatio ^ 2 * (Nat.fib (2 * N) : ℝ) * v 0 = Real.goldenConj ^ (2 * N) * v 0 := by
      rw [← hdiff]; ring
    have h1le : (1 : ℝ) ≤ Nat.fib (2 * N) := by exact_mod_cast fib_two_mul_pos (by omega : 1 ≤ N)
    have hmul : ε ≤ (Nat.fib (2 * N) : ℝ) * ε := by nlinarith
    dsimp [ε] at hmul hpow_lt'; linarith
  · refine mem_fibSemigroup_iff.mpr ⟨hv_lat, mul_nonneg (Nat.cast_nonneg _) hv1, ?_⟩
    have hdiff := fib_two_mul_add_two_sub_goldenRatio_sq_mul_fib_two_mul n
    have hpow_pos : (0 : ℝ) < Real.goldenConj ^ (2 * n) := by
      rw [pow_mul]; exact pow_pos (sq_pos_of_neg Real.goldenConj_neg) n
    have hv0_nonneg : 0 ≤ v 0 := by have := sq_pos_of_pos Real.goldenRatio_pos; nlinarith
    have hslope : Real.goldenRatio ^ 2 * (Nat.fib (2 * n) : ℝ) < Nat.fib (2 * n + 2) := by
      linarith
    calc
      (Nat.fib (2 * n) : ℝ) * v 1 ≤ (Nat.fib (2 * n) : ℝ) * (Real.goldenRatio ^ 2 * v 0) :=
        mul_le_mul_of_nonneg_left hv_slope (Nat.cast_nonneg _)
      _ ≤ (Nat.fib (2 * n + 2) : ℝ) * v 0 := by
        linarith [mul_le_mul_of_nonneg_right hslope.le hv0_nonneg]

/-- Explicit characterization of the dual Fibonacci semigroup
`(\Gamma_n^{\mathrm{Fib}})^* = \mathbb{Z}^2 \cap \{(x, y) \in \mathbb{R}^2 \mid
0 \le x, \, F_{2n + 2} y \ge -F_{2n} x\}`. -/
theorem dualSemigroup_fibSemigroup {n : ℕ} (hn : 1 ≤ n) :
    (dualSemigroup (fibSemigroup n) : Set (E (Fin 2))) =
      {v | ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 0 ≤ z 0 ∧
        -((Nat.fib (2 * n) : ℤ) * z 0) ≤ (Nat.fib (2 * n + 2) : ℤ) * z 1} := by
  ext v
  simp only [SetLike.mem_coe, mem_dualSemigroup_iff, diffLattice_fibSemigroup n,
    dualLattice_stdLattice, mem_stdLattice_iff, realCone_fibSemigroup hn,
    mem_ambientDualCone_hull_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨z, hz⟩, hcone⟩ ↦ ⟨z, hz, ?_, ?_⟩, fun ⟨z, hz, hz0, hz1⟩ ↦ ⟨⟨z, hz⟩, ?_⟩⟩
  · have h10 := hcone (intVecToEuclidean ![1, 0]) (Set.mem_insert _ _)
    rw [← hz, inner_intVecToEuclidean] at h10
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, one_mul,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero] at h10
    exact_mod_cast h10
  · have hext := hcone (intVecToEuclidean ![(Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 2) : ℤ)])
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [← hz, inner_intVecToEuclidean] at hext
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hext
    have hextZ : (0 : ℤ) ≤ (Nat.fib (2 * n) : ℤ) * z 0 + (Nat.fib (2 * n + 2) : ℤ) * z 1 := by
      exact_mod_cast hext
    linarith
  · rintro x (rfl | rfl)
    · rw [← hz, inner_intVecToEuclidean]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, one_mul,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]; exact_mod_cast hz0
    · rw [← hz, inner_intVecToEuclidean]
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact_mod_cast (by linarith :
        (0 : ℤ) ≤ (Nat.fib (2 * n) : ℤ) * z 0 + (Nat.fib (2 * n + 2) : ℤ) * z 1)

@[simp, grind =]
theorem mem_dualSemigroup_fibSemigroup_iff {n : ℕ} (hn : 1 ≤ n) {v : E (Fin 2)} :
    v ∈ dualSemigroup (fibSemigroup n) ↔
      ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 0 ≤ z 0 ∧
        -((Nat.fib (2 * n) : ℤ) * z 0) ≤ (Nat.fib (2 * n + 2) : ℤ) * z 1 :=
  Set.ext_iff.mp (dualSemigroup_fibSemigroup hn) v

end Lemma53

/-! ### 3. Lemma 5.4: Minimal Generating Sets and Fibonacci Slack Matrix -/

section Lemma54

/-- Ordered primal generator family `(a_0, ..., a_{n + 2})` in `ℝ²` of `fibSemigroup n`. -/
noncomputable def fibPrimalGen (n : ℕ) (i : Fin (n + 3)) : E (Fin 2) :=
  intVecToEuclidean (fibPrimalVec n i)

theorem fibPrimalGen_def (n : ℕ) (i : Fin (n + 3)) :
    fibPrimalGen n i = intVecToEuclidean (fibPrimalVec n i) := by
  ext k; rfl

@[simp, grind =]
theorem fibPrimalGen_apply (n : ℕ) (i : Fin (n + 3)) (k : Fin 2) :
    fibPrimalGen n i k = (fibPrimalVec n i k : ℝ) := by
  rw [fibPrimalGen]; exact intVecToEuclidean_apply _ k

/-- Ordered dual generator family `(b_0, ..., b_{n + 1})` in `ℝ²` of
`dualSemigroup (fibSemigroup n)`. -/
noncomputable def fibDualGen (n : ℕ) (j : Fin (n + 2)) : E (Fin 2) :=
  intVecToEuclidean (fibDualVec n j)

theorem fibDualGen_def (n : ℕ) (j : Fin (n + 2)) :
    fibDualGen n j = intVecToEuclidean (fibDualVec n j) := by
  ext k; rfl

@[simp, grind =]
theorem fibDualGen_apply (n : ℕ) (j : Fin (n + 2)) (k : Fin 2) :
    fibDualGen n j k = (fibDualVec n j k : ℝ) := by
  rw [fibDualGen]; exact intVecToEuclidean_apply _ k

/-- The finite set of primal generators of `fibSemigroup n`. -/
noncomputable def fibPrimalGenFinset (n : ℕ) : Finset (E (Fin 2)) :=
  Finset.univ.image (fibPrimalGen n)

/-- The finite set of dual generators of `dualSemigroup (fibSemigroup n)`. -/
noncomputable def fibDualGenFinset (n : ℕ) : Finset (E (Fin 2)) :=
  Finset.univ.image (fibDualGen n)

private lemma unimodular_sector_decomp {x y u₀ u₁ w₀ w₁ : ℤ} (hdet : u₀ * w₁ - u₁ * w₀ = -1)
    (hupper : u₀ * y ≤ u₁ * x) (hlower : w₁ * x ≤ w₀ * y) :
    ∃ a b : ℕ, (x : ℤ) = (a : ℤ) * u₀ + (b : ℤ) * w₀ ∧
      (y : ℤ) = (a : ℤ) * u₁ + (b : ℤ) * w₁ := by
  have ha : 0 ≤ w₀ * y - w₁ * x := by omega
  have hb : 0 ≤ u₁ * x - u₀ * y := by omega
  refine ⟨(w₀ * y - w₁ * x).toNat, (u₁ * x - u₀ * y).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
    have hx : x = -(u₀ * w₁ - u₁ * w₀) * x := by rw [hdet]; ring
    linarith
  · rw [Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb]
    have hy : y = -(u₀ * w₁ - u₁ * w₀) * y := by rw [hdet]; ring
    linarith

private lemma fibPrimalGen_mem_fibSemigroup (n : ℕ) (i : Fin (n + 3)) :
    fibPrimalGen n i ∈ fibSemigroup n := by
  rcases i with ⟨_ | _ | _ | k, hi⟩
  · simpa [fibPrimalGen_def, fibPrimalVec_zero] using extremum_mem_fibSemigroup n
  · rw [show (⟨1, hi⟩ : Fin (n + 3)) = 1 from Fin.ext (Fin.val_one (n + 1)).symm]
    simp only [fibPrimalGen_def, fibPrimalVec_one]; exact one_zero_mem_fibSemigroup n
  · simpa [fibPrimalGen_def, fibPrimalVec_mk_two] using one_one_mem_fibSemigroup n
  · rw [fibPrimalGen_def, fibPrimalVec_mk_add_three, mem_fibSemigroup_iff]
    refine ⟨⟨![(Nat.fib (2 * k + 1) : ℤ), (Nat.fib (2 * k + 3) : ℤ)], rfl⟩,
      mul_nonneg (Nat.cast_nonneg _) (by simp), ?_⟩
    simp only [intVecToEuclidean_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Int.cast_natCast, Matrix.cons_val_zero]
    have hk_le : k ≤ n - 1 := by omega
    have hdoc := Nat.fib_mul_fib_succ_sub (m := 2 * n) (n := 2 * k + 1) (by omega)
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
    have hn2 : (Nat.fib (2 * n + 2) : ℤ) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * n)
    have hk3 : (Nat.fib (2 * k + 3) : ℤ) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * k + 1)
    have hpos : (0 : ℤ) ≤ Nat.fib (2 * n - (2 * k + 1)) := Int.natCast_nonneg _
    rw [hpow] at hdoc
    exact_mod_cast (by rw [hn2, hk3]; linarith :
      (Nat.fib (2 * n) : ℤ) * Nat.fib (2 * k + 3) ≤
        (Nat.fib (2 * n + 2) : ℤ) * Nat.fib (2 * k + 1))

private lemma intVec_odd_cone_decomp :
    ∀ k : ℕ, ∀ x y : ℤ, 0 ≤ y → (Nat.fib (2 * k + 1) : ℤ) * y ≤ (Nat.fib (2 * k + 3) : ℤ) * x →
      intVecToEuclidean ![x, y] ∈
        AddSubmonoid.closure
          ({intVecToEuclidean ![1, 0], intVecToEuclidean ![1, 1]} ∪
            {v : E (Fin 2) | ∃ r ≤ k, v = intVecToEuclidean ![(Nat.fib (2 * r + 1) : ℤ),
              (Nat.fib (2 * r + 3) : ℤ)]})
  | 0, x, y, hy, hxy => by
    simp only [mul_zero, zero_add, Nat.fib_one, Nat.cast_one, one_mul,
      show Nat.fib 3 = 2 from rfl, Nat.cast_ofNat] at hxy
    by_cases hyx : y ≤ x
    · obtain ⟨a, b, hx, hy'⟩ := unimodular_sector_decomp (x := x) (y := y)
        (u₀ := 1) (u₁ := 1) (w₀ := 1) (w₁ := 0) (by ring) (by omega) (by omega)
      rw [show intVecToEuclidean ![x, y] = a • intVecToEuclidean ![1, 1] +
        b • intVecToEuclidean ![1, 0] by ext i; fin_cases i <;> simp [hx, hy']]
      exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inl (Or.inr rfl))) a)
        (nsmul_mem (AddSubmonoid.subset_closure (Or.inl (Or.inl rfl))) b)
    · obtain ⟨a, b, hx, hy'⟩ := unimodular_sector_decomp (x := x) (y := y)
        (u₀ := 1) (u₁ := 2) (w₀ := 1) (w₁ := 1) (by ring) (by omega) (by omega)
      rw [show intVecToEuclidean ![x, y] = a • intVecToEuclidean ![(Nat.fib 1 : ℤ),
        (Nat.fib 3 : ℤ)] + b • intVecToEuclidean ![1, 1] by
        ext i; fin_cases i <;> simp [hx, hy', show Nat.fib 3 = 2 from rfl]]
      exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inr ⟨0, le_rfl, rfl⟩)) a)
        (nsmul_mem (AddSubmonoid.subset_closure (Or.inl (Or.inr rfl))) b)
  | k + 1, x, y, hy, hxy => by
    by_cases hprev : (Nat.fib (2 * k + 1) : ℤ) * y ≤ (Nat.fib (2 * k + 3) : ℤ) * x
    · exact AddSubmonoid.closure_mono (Set.union_subset_union_right _ fun v hv ↦ by
        rcases hv with ⟨r, hr, rfl⟩; exact ⟨r, by omega, rfl⟩)
        (intVec_odd_cone_decomp k x y hy hprev)
    · have hdet : (Nat.fib (2 * (k + 1) + 1) : ℤ) * Nat.fib (2 * k + 3) -
          (Nat.fib (2 * (k + 1) + 3) : ℤ) * Nat.fib (2 * k + 1) = -1 := by
        have hid := fib_two_mul_add_one_mul_fib_two_mul_add_five_sub_sq k
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring,
          show 2 * (k + 1) + 3 = 2 * k + 5 by ring]; linarith
      obtain ⟨a, b, hx, hy'⟩ := unimodular_sector_decomp (x := x) (y := y)
        (u₀ := (Nat.fib (2 * (k + 1) + 1) : ℤ)) (u₁ := (Nat.fib (2 * (k + 1) + 3) : ℤ))
        (w₀ := (Nat.fib (2 * k + 1) : ℤ)) (w₁ := (Nat.fib (2 * k + 3) : ℤ))
        hdet hxy (by linarith)
      rw [show intVecToEuclidean ![x, y] = a • intVecToEuclidean
        ![(Nat.fib (2 * (k + 1) + 1) : ℤ), (Nat.fib (2 * (k + 1) + 3) : ℤ)] +
        b • intVecToEuclidean ![(Nat.fib (2 * k + 1) : ℤ), (Nat.fib (2 * k + 3) : ℤ)] by
        ext i; fin_cases i <;> simp [hx, hy']]
      exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inr ⟨k + 1, le_rfl, rfl⟩)) a)
        (nsmul_mem (AddSubmonoid.subset_closure (Or.inr ⟨k, by omega, rfl⟩)) b)

/-- For `1 ≤ n`, `fibPrimalGen n` generates `fibSemigroup n`. -/
theorem closure_fibPrimalGen {n : ℕ} (hn : 1 ≤ n) :
    AddSubmonoid.closure (Set.range (fibPrimalGen n)) = fibSemigroup n := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ fibPrimalGen_mem_fibSemigroup n i) fun v hv ↦ ?_
  obtain ⟨z, rfl, hz1, hzle⟩ := (mem_fibSemigroup_iff_int hn).mp hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hodd_sub :
      ({intVecToEuclidean ![1, 0], intVecToEuclidean ![1, 1]} ∪
        {v : E (Fin 2) | ∃ r ≤ m, v = intVecToEuclidean ![(Nat.fib (2 * r + 1) : ℤ),
          (Nat.fib (2 * r + 3) : ℤ)]}) ⊆ Set.range (fibPrimalGen (m + 1)) := by
    rintro w ((rfl | rfl) | ⟨r, hr, rfl⟩)
    · exact ⟨1, by simp [fibPrimalGen_def, fibPrimalVec_one]⟩
    · exact ⟨⟨2, by omega⟩, by simp [fibPrimalGen_def, fibPrimalVec_mk_two]⟩
    · exact ⟨⟨r + 3, by omega⟩, by simp [fibPrimalGen_def, fibPrimalVec_mk_add_three]⟩
  have hzeq : intVecToEuclidean z = intVecToEuclidean ![z 0, z 1] := by
    ext i; fin_cases i <;> rfl
  by_cases hprev : (Nat.fib (2 * m + 1) : ℤ) * z 1 ≤ (Nat.fib (2 * m + 3) : ℤ) * z 0
  · rw [hzeq]
    exact AddSubmonoid.closure_mono hodd_sub (intVec_odd_cone_decomp m (z 0) (z 1) hz1 hprev)
  · have hdet : (Nat.fib (2 * (m + 1)) : ℤ) * Nat.fib (2 * m + 3) -
        (Nat.fib (2 * (m + 1) + 2) : ℤ) * Nat.fib (2 * m + 1) = -1 := by
      have hcass := fib_sub_one_mul_fib_add_one_sub_sq (m := 2 * m + 2) (by omega)
      have hpow : (-1 : ℤ) ^ (2 * m + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
      have hfib : (Nat.fib (2 * m + 4) : ℤ) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := by
        exact_mod_cast Nat.fib_add_two (n := 2 * m + 2)
      have hfib2 : (Nat.fib (2 * m + 3) : ℤ) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
        exact_mod_cast Nat.fib_add_two (n := 2 * m + 1)
      rw [show 2 * m + 2 - 1 = 2 * m + 1 by omega, show 2 * m + 2 + 1 = 2 * m + 3 by omega,
        hpow] at hcass
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, show 2 * m + 2 + 2 = 2 * m + 4 by ring, hfib]
      calc
        (Nat.fib (2 * m + 2) : ℤ) * Nat.fib (2 * m + 3) -
            ((Nat.fib (2 * m + 2) : ℤ) + Nat.fib (2 * m + 3)) * Nat.fib (2 * m + 1)
            = (Nat.fib (2 * m + 2) : ℤ) * (Nat.fib (2 * m + 3) - Nat.fib (2 * m + 1)) -
                Nat.fib (2 * m + 1) * Nat.fib (2 * m + 3) := by ring
        _ = (Nat.fib (2 * m + 2) : ℤ) ^ 2 - Nat.fib (2 * m + 1) * Nat.fib (2 * m + 3) := by
            rw [hfib2]; ring
        _ = -1 := by linarith [hcass]
    obtain ⟨a, b, hx, hy⟩ := unimodular_sector_decomp (x := z 0) (y := z 1)
      (u₀ := (Nat.fib (2 * (m + 1)) : ℤ)) (u₁ := (Nat.fib (2 * (m + 1) + 2) : ℤ))
      (w₀ := (Nat.fib (2 * m + 1) : ℤ)) (w₁ := (Nat.fib (2 * m + 3) : ℤ))
      hdet hzle (by linarith)
    rw [show intVecToEuclidean z = a • fibPrimalGen (m + 1) 0 +
      b • fibPrimalGen (m + 1) ⟨m + 3, by omega⟩ by ext i; fin_cases i <;>
        simp [fibPrimalGen_apply, fibPrimalVec_zero, fibPrimalVec_mk_add_three, hx, hy]]
    exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self 0)) a)
      (nsmul_mem (AddSubmonoid.subset_closure
        (Set.mem_range_self (⟨m + 3, by omega⟩ : Fin (m + 1 + 3)))) b)

/-- For `1 ≤ n`, `fibSemigroup n` is a positive affine semigroup. -/
theorem isPositiveAffineSemigroup_fibSemigroup {n : ℕ} (hn : 1 ≤ n) :
    IsPositiveAffineSemigroup (fibSemigroup n) := by
  have hpos : IsPositiveSemigroup (fibSemigroup n) := fun v hv hnv ↦ by
    obtain ⟨_, _⟩ := coords_nonneg_of_mem_fibSemigroup hn hv
    obtain ⟨hnx0, hny0⟩ := coords_nonneg_of_mem_fibSemigroup hn hnv
    simp only [PiLp.neg_apply] at hnx0 hny0; ext i; fin_cases i <;> simp <;> linarith
  have hlat : IsEuclideanLattice (diffLattice (fibSemigroup n)) := by
    rw [diffLattice_fibSemigroup n]; exact isEuclideanLattice_stdLattice 2
  have hfg : (fibSemigroup n).FG := by
    classical rw [← closure_fibPrimalGen hn]
    exact AddSubmonoid.isAddFG_iff.mpr ⟨Finset.univ.image (fibPrimalGen n), by simp⟩
  exact ⟨⟨hfg, hlat⟩, hpos⟩

private lemma fibDualGen_mem_dualSemigroup {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 2)) :
    fibDualGen n j ∈ dualSemigroup (fibSemigroup n) := by
  rw [mem_dualSemigroup_fibSemigroup_iff hn]
  rcases j with ⟨_ | l, hj⟩
  · exact ⟨![0, 1], by rw [fibDualGen_def]; congr 1; exact (fibDualVec_zero n).symm,
      le_rfl, by simp⟩
  · refine ⟨![(Nat.fib (2 * l + 2) : ℤ), -(Nat.fib (2 * l) : ℤ)],
      by rw [fibDualGen_def, fibDualVec_mk_add_one], Int.natCast_nonneg _, ?_⟩
    have hl : l ≤ n := by omega
    have hdoc := Nat.fib_mul_fib_succ_sub (m := 2 * n) (n := 2 * l) (by omega)
    have hpow : (-1 : ℤ) ^ (2 * l) = 1 := by rw [pow_mul]; norm_num
    have hl2 : (Nat.fib (2 * l + 2) : ℤ) = Nat.fib (2 * l) + Nat.fib (2 * l + 1) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * l)
    have hn2 : (Nat.fib (2 * n + 2) : ℤ) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := by
      exact_mod_cast Nat.fib_add_two (n := 2 * n)
    have hpos : (0 : ℤ) ≤ Nat.fib (2 * n - 2 * l) := Int.natCast_nonneg _
    rw [hpow] at hdoc
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero]
    rw [hl2, hn2]; linarith

private lemma intVec_dual_cone_decomp :
    ∀ l : ℕ, ∀ x y : ℤ, 0 ≤ x → -((Nat.fib (2 * l) : ℤ) * x) ≤ (Nat.fib (2 * l + 2) : ℤ) * y →
      intVecToEuclidean ![x, y] ∈
        AddSubmonoid.closure
          ({intVecToEuclidean ![0, 1]} ∪
            {v : E (Fin 2) | ∃ r ≤ l, v = intVecToEuclidean ![(Nat.fib (2 * r + 2) : ℤ),
              -(Nat.fib (2 * r) : ℤ)]})
  | 0, x, y, hx, hxy => by
    simp only [mul_zero, Nat.fib_zero, Nat.cast_zero, zero_mul, neg_zero, zero_add,
      Nat.fib_two, Nat.cast_one, one_mul] at hxy
    have hxn : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx
    have hyn : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hxy
    rw [show intVecToEuclidean ![x, y] = x.toNat • intVecToEuclidean ![(Nat.fib 2 : ℤ),
      -(Nat.fib 0 : ℤ)] + y.toNat • intVecToEuclidean ![0, 1] by
      ext i; fin_cases i <;> simp [hxn, hyn]]
    exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inr ⟨0, le_rfl, rfl⟩)) x.toNat)
      (nsmul_mem (AddSubmonoid.subset_closure (Or.inl rfl)) y.toNat)
  | l + 1, x, y, hx, hxy => by
    by_cases hprev : -((Nat.fib (2 * l) : ℤ) * x) ≤ (Nat.fib (2 * l + 2) : ℤ) * y
    · exact AddSubmonoid.closure_mono (Set.union_subset_union_right _ fun v hv ↦ by
        rcases hv with ⟨r, hr, rfl⟩; exact ⟨r, by omega, rfl⟩)
        (intVec_dual_cone_decomp l x y hx hprev)
    · have hdet : (Nat.fib (2 * l + 2) : ℤ) * (-(Nat.fib (2 * (l + 1)) : ℤ)) -
          (-(Nat.fib (2 * l) : ℤ)) * (Nat.fib (2 * (l + 1) + 2) : ℤ) = -1 := by
        have hcat := fib_two_mul_add_two_mul_fib_two_mul_sub_two (n := l + 1) (by omega)
        rw [show 2 * (l + 1) - 2 = 2 * l by omega, show 2 * (l + 1) = 2 * l + 2 by ring,
          show 2 * l + 2 + 2 = 2 * l + 4 by ring] at hcat
        rw [show 2 * (l + 1) = 2 * l + 2 by ring, show 2 * l + 2 + 2 = 2 * l + 4 by ring]
        linarith
      obtain ⟨a, b, hx', hy'⟩ := unimodular_sector_decomp (x := x) (y := y)
        (u₀ := (Nat.fib (2 * l + 2) : ℤ)) (u₁ := -(Nat.fib (2 * l) : ℤ))
        (w₀ := (Nat.fib (2 * (l + 1) + 2) : ℤ)) (w₁ := -(Nat.fib (2 * (l + 1)) : ℤ))
        hdet (by linarith) (by linarith)
      rw [show intVecToEuclidean ![x, y] = a • intVecToEuclidean
        ![(Nat.fib (2 * l + 2) : ℤ), -(Nat.fib (2 * l) : ℤ)] +
        b • intVecToEuclidean ![(Nat.fib (2 * (l + 1) + 2) : ℤ),
          -(Nat.fib (2 * (l + 1)) : ℤ)] by ext i; fin_cases i <;> simp [hx', hy']]
      exact add_mem (nsmul_mem (AddSubmonoid.subset_closure (Or.inr ⟨l, by omega, rfl⟩)) a)
        (nsmul_mem (AddSubmonoid.subset_closure (Or.inr ⟨l + 1, le_rfl, rfl⟩)) b)

/-- For `1 ≤ n`, `fibDualGen n` generates `dualSemigroup (fibSemigroup n)`. -/
theorem closure_fibDualGen {n : ℕ} (hn : 1 ≤ n) :
    AddSubmonoid.closure (Set.range (fibDualGen n)) = dualSemigroup (fibSemigroup n) := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun _ ⟨j, hj⟩ ↦
      hj ▸ fibDualGen_mem_dualSemigroup hn j) fun v hv ↦ ?_
  obtain ⟨z, rfl, hz0, hz1⟩ := (mem_dualSemigroup_fibSemigroup_iff hn).mp hv
  have hsub : ({intVecToEuclidean ![0, 1]} ∪ {v : E (Fin 2) | ∃ r ≤ n,
      v = intVecToEuclidean ![(Nat.fib (2 * r + 2) : ℤ), -(Nat.fib (2 * r) : ℤ)]}) ⊆
      Set.range (fibDualGen n) := by
    rintro w (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨0, by simp [fibDualGen_def, fibDualVec_zero]⟩
    · exact ⟨⟨r + 1, by omega⟩, by simp [fibDualGen_def, fibDualVec_mk_add_one]⟩
  rw [show intVecToEuclidean z = intVecToEuclidean ![z 0, z 1] by ext i; fin_cases i <;> rfl]
  exact AddSubmonoid.closure_mono hsub (intVec_dual_cone_decomp n (z 0) (z 1) hz0 hz1)

private lemma exists_nsmul_of_mem_closure_image {m : ℕ} (v : Fin m → E (Fin 2)) (i : Fin m)
    {u : E (Fin 2)} (hu : u ∈ AddSubmonoid.closure (v '' {j : Fin m | j ≠ i})) :
    ∃ c : Fin m → ℕ, c i = 0 ∧ u = ∑ j, c j • v j := by
  refine AddSubmonoid.closure_induction
    (motive := fun w _ ↦ ∃ c : Fin m → ℕ, c i = 0 ∧ w = ∑ j, c j • v j)
    (by
      rintro _ ⟨j, hj, rfl⟩
      have hne : j ≠ i := hj
      exact ⟨Pi.single j 1, by simp [hne.symm], by simp [Pi.single_apply]⟩)
    ⟨0, by simp, by simp⟩ (fun _ _ _ _ ⟨c₁, h₁0, h₁⟩ ⟨c₂, h₂0, h₂⟩ ↦
      ⟨c₁ + c₂, by simp [h₁0, h₂0], by
        rw [h₁, h₂, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (add_nsmul _ _ _).symm⟩) hu

private lemma fibPrimalGen_coord_nonneg (n : ℕ) (j : Fin (n + 3)) (k : Fin 2) :
    0 ≤ fibPrimalGen n j k := by
  fin_cases k <;>
    rcases j with ⟨_ | _ | _ | r, hj⟩ <;>
    simp [fibPrimalGen_apply, fibPrimalVec_zero, fibPrimalVec_one, fibPrimalVec_mk_two,
      fibPrimalVec_mk_add_three]

private lemma fibPrimalGen_inner_fibDualGen (n : ℕ) (i : Fin (n + 3)) (j : Fin (n + 2)) :
    ⟪fibPrimalGen n i, fibDualGen n j⟫_ℝ = ((fibSlackMatrix n i j : ℕ) : ℝ) := by
  rw [fibPrimalGen_def, fibDualGen_def, inner_intVecToEuclidean]
  exact_mod_cast (fibSlackMatrix_coe_int_eq_dotProduct n i j).symm

private lemma fibDualGen_coord_zero_nonneg (n : ℕ) (j : Fin (n + 2)) :
    0 ≤ fibDualGen n j 0 := by
  rcases j with ⟨_ | l, hj⟩ <;>
    simp [fibDualGen_apply, fibDualVec_zero, fibDualVec_mk_add_one]

/-- For `1 ≤ n`, `fibPrimalGen n` is a minimal generating family of `fibSemigroup n`. -/
theorem isMinimalGeneratingFamily_fibPrimalGen {n : ℕ} (hn : 1 ≤ n) :
    IsMinimalGeneratingFamily (fibSemigroup n) (fibPrimalGen n) := by
  refine ⟨closure_fibPrimalGen hn, fun i hmem ↦ ?_⟩
  obtain ⟨c, hci, hc⟩ := exists_nsmul_of_mem_closure_image (fibPrimalGen n) i hmem
  have hcoord : ∀ k : Fin 2, fibPrimalGen n i k = ∑ j, (c j : ℝ) * fibPrimalGen n j k := by
    intro k
    have hk := congrArg (fun v : E (Fin 2) ↦ v k) hc
    simpa [PiLp.add_apply] using hk
  have hterm_le : ∀ j (k : Fin 2), (c j : ℝ) * fibPrimalGen n j k ≤ fibPrimalGen n i k := by
    intro j k
    rw [hcoord k]
    exact Finset.single_le_sum
      (f := fun r ↦ (c r : ℝ) * fibPrimalGen n r k)
      (fun r _ ↦ mul_nonneg (Nat.cast_nonneg _) (fibPrimalGen_coord_nonneg n r k))
      (Finset.mem_univ j)
  have hinner : ∀ l : Fin (n + 2),
      fibSlackMatrix n i l = ∑ j, c j * fibSlackMatrix n j l := fun l ↦ by
    apply Nat.cast_injective (R := ℝ)
    rw [← fibPrimalGen_inner_fibDualGen n i l, hc, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, inner_smul_left, fibPrimalGen_inner_fibDualGen,
      RCLike.conj_to_real]
  rcases i with ⟨_ | _ | _ | k, hi⟩
  · have h0 := hinner ⟨n + 1, by omega⟩
    have hlhs : fibSlackMatrix n ⟨0, hi⟩ ⟨n + 1, by omega⟩ = 0 := by
      simp [fibSlackMatrix_zero_mk_add_one]
    rw [hlhs] at h0
    have hall : ∀ j : Fin (n + 3), j ≠ ⟨0, hi⟩ → c j = 0 := fun j hj ↦ by
      have hj_pos : 0 < fibSlackMatrix n j ⟨n + 1, by omega⟩ := by
        rcases j with ⟨_ | _ | _ | r, hj'⟩
        · exact absurd rfl hj
        · rw [show (⟨1, hj'⟩ : Fin (n + 3)) = 1 from Fin.ext (Fin.val_one (n + 1)).symm,
            fibSlackMatrix_one_mk_add_one]; exact fib_two_mul_add_two_pos n
        · rw [fibSlackMatrix_mk_two_mk_add_one]; exact Nat.fib_pos.mpr (by omega)
        · rw [fibSlackMatrix_mk_add_three_mk_add_one]; exact Nat.fib_pos.mpr (by omega)
      have hle : c j * fibSlackMatrix n j ⟨n + 1, by omega⟩ ≤
          ∑ r, c r * fibSlackMatrix n r ⟨n + 1, by omega⟩ :=
        Finset.single_le_sum (f := fun r ↦ c r * fibSlackMatrix n r ⟨n + 1, by omega⟩)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      exact (mul_eq_zero.mp (by omega)).resolve_right hj_pos.ne'
    have hzero := hinner 0
    have hsum0 : ∑ j, c j * fibSlackMatrix n j 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j = ⟨0, hi⟩
      · subst hj; rw [hci, zero_mul]
      · simp [hall j hj]
    rw [hsum0, show (⟨0, hi⟩ : Fin (n + 3)) = 0 from rfl, fibSlackMatrix_zero_zero] at hzero
    exact (fib_two_mul_add_two_pos n).ne' hzero
  · have h1_eq : (⟨1, hi⟩ : Fin (n + 3)) = 1 := Fin.ext (Fin.val_one (n + 1)).symm
    have h1_val : fibPrimalGen n ⟨1, hi⟩ 0 = 1 := by
      rw [h1_eq]; simp [fibPrimalGen_apply, fibPrimalVec_one]
    have h1_y : fibPrimalGen n ⟨1, hi⟩ 1 = 0 := by
      rw [h1_eq]; simp [fibPrimalGen_apply, fibPrimalVec_one]
    have hc_other_y : ∀ j : Fin (n + 3), j ≠ ⟨1, hi⟩ → c j = 0 := fun j hj ↦ by
      have hj_y : (1 : ℝ) ≤ fibPrimalGen n j 1 := by
        rcases j with ⟨_ | _ | _ | r, hj'⟩
        · simp only [show (⟨0, hj'⟩ : Fin (n + 3)) = 0 from rfl, fibPrimalGen_apply,
            fibPrimalVec_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact_mod_cast fib_two_mul_add_two_pos n
        · exact absurd rfl hj
        · simp [fibPrimalGen_apply, fibPrimalVec_mk_two]
        · simp only [fibPrimalGen_apply, fibPrimalVec_mk_add_three, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < 2 * r + 3)
      have hle := hterm_le j 1; rw [h1_y] at hle
      exact_mod_cast le_antisymm (by nlinarith : (c j : ℝ) ≤ 0) (Nat.cast_nonneg _)
    have hzero : fibPrimalGen n ⟨1, hi⟩ 0 = 0 := by
      rw [hcoord 0]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = ⟨1, hi⟩
      · subst hj; rw [hci, Nat.cast_zero, zero_mul]
      · simp [hc_other_y j hj]
    linarith
  · have h2_y : fibPrimalGen n ⟨2, hi⟩ 1 = 1 := by simp [fibPrimalGen_apply, fibPrimalVec_mk_two]
    have hall : ∀ j : Fin (n + 3), j ≠ 1 → c j = 0 := fun j hj1 ↦ by
      by_cases hj2 : j = ⟨2, hi⟩
      · exact hj2 ▸ hci
      · have hj_y : (2 : ℝ) ≤ fibPrimalGen n j 1 := by
          rcases j with ⟨_ | _ | _ | r, hj'⟩
          · simp only [show (⟨0, hj'⟩ : Fin (n + 3)) = 0 from rfl, fibPrimalGen_apply,
              fibPrimalVec_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            exact_mod_cast (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega : 3 ≤ 2 * n + 2)
          · exact absurd (Fin.ext (Fin.val_one (n + 1)).symm) hj1
          · exact absurd rfl hj2
          · simp only [fibPrimalGen_apply, fibPrimalVec_mk_add_three, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            exact_mod_cast (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega : 3 ≤ 2 * r + 3)
        have hle := hterm_le j 1; rw [h2_y] at hle
        by_contra hcnz
        have hc1 : (1 : ℝ) ≤ c j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hcnz
        nlinarith
    have hzero : fibPrimalGen n ⟨2, hi⟩ 1 = 0 := by
      rw [hcoord 1]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = 1
      · subst hj; simp [fibPrimalGen_apply, fibPrimalVec_one]
      · simp [hall j hj]
    linarith
  · have hk_lt : k + 2 < n + 2 := by omega
    have hinner_k := hinner ⟨k + 2, hk_lt⟩
    rw [fibSlackMatrix_mk_add_three_mk_add_one] at hinner_k
    have hidx1 : (2 * ((k : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)) - 1).natAbs = 1 := by omega
    rw [hidx1, Nat.fib_one] at hinner_k
    have hk_x : fibPrimalGen n ⟨k + 3, hi⟩ 0 = Nat.fib (2 * k + 1) := by
      simp [fibPrimalGen_apply, fibPrimalVec_mk_add_three]
    have hk_lt_n : k < n := by omega
    have kill_ge2 : ∀ j : Fin (n + 3), 2 ≤ fibSlackMatrix n j ⟨k + 2, hk_lt⟩ → c j = 0 :=
      fun j hge2 ↦ by
        have hle : c j * fibSlackMatrix n j ⟨k + 2, hk_lt⟩ ≤
            ∑ r, c r * fibSlackMatrix n r ⟨k + 2, hk_lt⟩ :=
          Finset.single_le_sum (f := fun r ↦ c r * fibSlackMatrix n r ⟨k + 2, hk_lt⟩)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        rw [← hinner_k] at hle
        by_contra hcnz
        have hc1 : 1 ≤ c j := Nat.one_le_iff_ne_zero.mpr hcnz
        nlinarith
    have kill_coord : ∀ j (p : Fin 2),
        fibPrimalGen n ⟨k + 3, hi⟩ p < fibPrimalGen n j p → c j = 0 := fun j p hlt ↦ by
      have hle := hterm_le j p
      by_contra hcnz
      have hc1 : (1 : ℝ) ≤ c j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hcnz
      have hnonneg := fibPrimalGen_coord_nonneg n j p
      nlinarith
    have hc_kill : ∀ j : Fin (n + 3), c j = 0 := fun j ↦ by
      by_cases hji : j = ⟨k + 3, hi⟩
      · exact hji ▸ hci
      · rcases j with ⟨_ | _ | _ | m, hj'⟩
        · refine kill_coord ⟨0, hj'⟩ 1 ?_
          rw [show (⟨0, hj'⟩ : Fin (n + 3)) = 0 from rfl]
          simp only [fibPrimalGen_apply, fibPrimalVec_zero, fibPrimalVec_mk_add_three,
            Matrix.cons_val_one, Matrix.cons_val_fin_one]
          exact_mod_cast (Nat.fib_lt_fib (by omega : 2 ≤ 2 * k + 3)).mpr (by linarith [hk_lt_n])
        · refine kill_ge2 ⟨1, hj'⟩ ?_
          rw [show (⟨1, hj'⟩ : Fin (n + 3)) = 1 from Fin.ext (Fin.val_one (n + 1)).symm,
            fibSlackMatrix_one_mk_add_one]
          exact (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega : 3 ≤ 2 * (k + 1) + 2)
        · refine kill_ge2 ⟨2, hj'⟩ ?_
          rw [fibSlackMatrix_mk_two_mk_add_one]
          exact (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega : 3 ≤ 2 * (k + 1) + 1)
        · rcases lt_trichotomy m k with hlt | rfl | hgt
          · refine kill_ge2 ⟨m + 3, hj'⟩ ?_
            rw [fibSlackMatrix_mk_add_three_mk_add_one]
            have hidx : 3 ≤ (2 * ((m : ℤ) + 1 - ((k + 1 : ℕ) : ℤ)) - 1).natAbs := by omega
            exact (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono hidx
          · exact absurd rfl hji
          · refine kill_coord ⟨m + 3, hj'⟩ 0 ?_
            rw [hk_x, fibPrimalGen_apply, fibPrimalVec_mk_add_three, Matrix.cons_val_zero]
            have hlt' : Nat.fib (2 * k + 1) < Nat.fib (2 * m + 1) :=
              lt_of_le_of_lt Nat.fib_le_fib_succ
                ((Nat.fib_lt_fib (by omega : 2 ≤ 2 * k + 2)).mpr (by omega))
            exact_mod_cast hlt'
    have hzero : 1 = 0 := by rw [hinner_k]; exact Finset.sum_eq_zero fun j _ ↦ by simp [hc_kill j]
    omega

/-- For `1 ≤ n`, `fibDualGen n` is a minimal generating family of
`dualSemigroup (fibSemigroup n)`. -/
theorem isMinimalGeneratingFamily_fibDualGen {n : ℕ} (hn : 1 ≤ n) :
    IsMinimalGeneratingFamily (dualSemigroup (fibSemigroup n)) (fibDualGen n) := by
  refine ⟨closure_fibDualGen hn, fun j hmem ↦ ?_⟩
  obtain ⟨c, hcj, hc⟩ := exists_nsmul_of_mem_closure_image (fibDualGen n) j hmem
  have hcoord0 : fibDualGen n j 0 = ∑ r, (c r : ℝ) * fibDualGen n r 0 := by
    have h0 := congrArg (fun v : E (Fin 2) ↦ v 0) hc
    simpa [PiLp.add_apply] using h0
  have hterm_le : ∀ r, (c r : ℝ) * fibDualGen n r 0 ≤ fibDualGen n j 0 := fun r ↦ by
    rw [hcoord0]
    exact Finset.single_le_sum
      (f := fun s ↦ (c s : ℝ) * fibDualGen n s 0)
      (fun s _ ↦ mul_nonneg (Nat.cast_nonneg _) (fibDualGen_coord_zero_nonneg n s))
      (Finset.mem_univ r)
  have hinner : ∀ i : Fin (n + 3),
      fibSlackMatrix n i j = ∑ r, c r * fibSlackMatrix n i r := fun i ↦ by
    apply Nat.cast_injective (R := ℝ)
    rw [← fibPrimalGen_inner_fibDualGen n i j, hc, inner_sum]
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, inner_smul_right, fibPrimalGen_inner_fibDualGen]
  rcases j with ⟨_ | l, hj⟩
  · have hc_zero : ∀ r : Fin (n + 2), c r = 0 := fun r ↦ by
      rcases r with ⟨_ | s, hr⟩
      · exact hcj
      · have hs_pos : (1 : ℝ) ≤ fibDualGen n ⟨s + 1, hr⟩ 0 := by
          simpa [fibDualGen_apply, fibDualVec_mk_add_one] using
            (show (1 : ℝ) ≤ Nat.fib (2 * s + 2) from
              Nat.one_le_cast.mpr (fib_two_mul_add_two_pos s))
        have hle := hterm_le ⟨s + 1, hr⟩
        have hj0 : fibDualGen n ⟨0, hj⟩ 0 = 0 := by simp [fibDualGen_apply, fibDualVec_zero]
        rw [hj0] at hle
        exact_mod_cast le_antisymm (by nlinarith : (c ⟨s + 1, hr⟩ : ℝ) ≤ 0) (Nat.cast_nonneg _)
    have hsum1 : fibDualGen n ⟨0, hj⟩ 1 = ∑ r, (c r : ℝ) * fibDualGen n r 1 := by
      simpa [PiLp.add_apply] using congrArg (fun v : E (Fin 2) ↦ v 1) hc
    have hzero : fibDualGen n ⟨0, hj⟩ 1 = 0 := by
      rw [hsum1]; exact Finset.sum_eq_zero fun r _ ↦ by simp [hc_zero r]
    have hone : fibDualGen n ⟨0, hj⟩ 1 = 1 := by simp [fibDualGen_apply, fibDualVec_zero]
    linarith
  · by_cases hln : l = n
    · subst hln
      have h0 := hinner 0
      rw [fibSlackMatrix_zero_mk_add_one, Nat.sub_self, Nat.fib_zero] at h0
      have kill0 : ∀ r : Fin (l + 2), 0 < fibSlackMatrix l 0 r → c r = 0 := fun r hpos ↦ by
        have hle : c r * fibSlackMatrix l 0 r ≤ ∑ s, c s * fibSlackMatrix l 0 s :=
          Finset.single_le_sum (f := fun s ↦ c s * fibSlackMatrix l 0 s)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
        exact (mul_eq_zero.mp (by omega)).resolve_right hpos.ne'
      have hc_zero : ∀ r : Fin (l + 2), c r = 0 := fun r ↦ by
        rcases r with ⟨_ | m, hr⟩
        · exact kill0 ⟨0, hr⟩ (by rw [show (⟨0, hr⟩ : Fin (l + 2)) = 0 from rfl,
            fibSlackMatrix_zero_zero]; exact fib_two_mul_add_two_pos l)
        · by_cases hmn : m = l
          · subst hmn; exact hcj
          · exact kill0 ⟨m + 1, hr⟩
              (by rw [fibSlackMatrix_zero_mk_add_one]; exact Nat.fib_pos.mpr (by omega))
      have hzero : fibDualGen l ⟨l + 1, hj⟩ 0 = 0 := by
        rw [hcoord0]; exact Finset.sum_eq_zero fun r _ ↦ by simp [hc_zero r]
      have hpos : 0 < fibDualGen l ⟨l + 1, hj⟩ 0 := by
        simp only [fibDualGen_apply, fibDualVec_mk_add_one, Matrix.cons_val_zero,
          Int.cast_natCast]
        exact_mod_cast fib_two_mul_add_two_pos l
      linarith
    · have hl_lt : l < n := by omega
      have hinner_l := hinner ⟨l + 3, by omega⟩
      rw [fibSlackMatrix_mk_add_three_mk_add_one] at hinner_l
      have hidx1 : (2 * ((l : ℤ) + 1 - (l : ℤ)) - 1).natAbs = 1 := by omega
      rw [hidx1, Nat.fib_one] at hinner_l
      have kill_ge2 : ∀ r : Fin (n + 2), 2 ≤ fibSlackMatrix n ⟨l + 3, by omega⟩ r → c r = 0 :=
        fun r hge2 ↦ by
          have hle : c r * fibSlackMatrix n ⟨l + 3, by omega⟩ r ≤
              ∑ s, c s * fibSlackMatrix n ⟨l + 3, by omega⟩ s :=
            Finset.single_le_sum (f := fun s ↦ c s * fibSlackMatrix n ⟨l + 3, by omega⟩ s)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
          rw [← hinner_l] at hle
          by_contra hcnz
          have hc1 : 1 ≤ c r := Nat.one_le_iff_ne_zero.mpr hcnz
          nlinarith
      have hc_zero : ∀ r : Fin (n + 2), c r = 0 := fun r ↦ by
        rcases r with ⟨_ | m, hr⟩
        · refine kill_ge2 ⟨0, hr⟩ ?_
          rw [show (⟨0, hr⟩ : Fin (n + 2)) = 0 from rfl, fibSlackMatrix_mk_add_three_zero]
          exact (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono (by omega : 3 ≤ 2 * l + 3)
        · rcases lt_trichotomy m l with hlt | rfl | hgt
          · refine kill_ge2 ⟨m + 1, hr⟩ ?_
            rw [fibSlackMatrix_mk_add_three_mk_add_one]
            have hidx : 3 ≤ (2 * ((l : ℤ) + 1 - (m : ℤ)) - 1).natAbs := by omega
            exact (show 2 = Nat.fib 3 from rfl) ▸ Nat.fib_mono hidx
          · exact hcj
          · have hx_lt : fibDualGen n ⟨l + 1, hj⟩ 0 < fibDualGen n ⟨m + 1, hr⟩ 0 := by
              simp only [fibDualGen_apply, fibDualVec_mk_add_one, Matrix.cons_val_zero,
                Int.cast_natCast]
              exact_mod_cast (Nat.fib_lt_fib (by omega : 2 ≤ 2 * l + 2)).mpr (by omega)
            have hle := hterm_le ⟨m + 1, hr⟩
            by_contra hcnz
            have hc1 : (1 : ℝ) ≤ c ⟨m + 1, hr⟩ := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hcnz
            have hnonneg := fibDualGen_coord_zero_nonneg n ⟨m + 1, hr⟩
            nlinarith
      have hzero : 1 = 0 := by
        rw [hinner_l]; exact Finset.sum_eq_zero fun r _ ↦ by simp [hc_zero r]
      omega

/-- Primal minimal generating set of `fibSemigroup n` for `1 ≤ n`:
`minGenSet (fibSemigroup n) = fibPrimalGenFinset n`. -/
theorem minGenSet_fibSemigroup {n : ℕ} (hn : 1 ≤ n) :
    minGenSet (fibSemigroup n) = fibPrimalGenFinset n := by
  have hrange : (minGenSet (fibSemigroup n) : Set (E (Fin 2))) = Set.range (fibPrimalGen n) :=
    ((isMinimalGeneratingFamily_iff (isPositiveAffineSemigroup_fibSemigroup hn)).mp
      (isMinimalGeneratingFamily_fibPrimalGen hn)).2.symm
  ext x
  rw [← Finset.mem_coe, hrange, fibPrimalGenFinset, Finset.mem_image]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ _, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩

/-- Dual minimal generating set of `fibSemigroup n` for `1 ≤ n`:
`minGenSet (dualSemigroup (fibSemigroup n)) = fibDualGenFinset n`. -/
theorem minGenSet_dualSemigroup_fibSemigroup {n : ℕ} (hn : 1 ≤ n) :
    minGenSet (dualSemigroup (fibSemigroup n)) = fibDualGenFinset n := by
  have hrange : (minGenSet (dualSemigroup (fibSemigroup n)) : Set (E (Fin 2))) =
      Set.range (fibDualGen n) :=
    ((isMinimalGeneratingFamily_iff
        (isPositiveAffineSemigroup_fibSemigroup hn).dualSemigroup).mp
      (isMinimalGeneratingFamily_fibDualGen hn)).2.symm
  ext x
  rw [← Finset.mem_coe, hrange, fibDualGenFinset, Finset.mem_image]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Finset.mem_univ _, hj⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩

/-- For `1 ≤ n`, `fibSlackMatrix n` is a slack matrix of `fibSemigroup n`. -/
theorem isSlackMatrixOf_fibSemigroup {n : ℕ} (hn : 1 ≤ n) :
    IsSlackMatrixOf (fibSemigroup n) (fibSlackMatrix n) :=
  (isSlackMatrixOf_iff).mpr
    ⟨fibPrimalGen n, fibDualGen n, isMinimalGeneratingFamily_fibPrimalGen hn,
      isMinimalGeneratingFamily_fibDualGen hn,
      fun i j ↦ (fibPrimalGen_inner_fibDualGen n i j).symm⟩

end Lemma54

/-! ### 4. Corollary 5.8: 2-Dimensional Affine Semigroups with Arbitrarily Large Minimal Lifts -/

section Corollary58

/-- For `1 ≤ n`, the minimal lift size of `fibSemigroup n` equals the nonnegative integer rank of
`fibSlackMatrix n`. -/
theorem minLiftSize_fibSemigroup_eq {n : ℕ} (hn : 1 ≤ n) :
    minLiftSize (fibSemigroup n) = (fibSlackMatrix n).nonnegIntRank :=
  minLiftSize_eq_nonnegIntRank (isPositiveAffineSemigroup_fibSemigroup hn)
    (isSlackMatrixOf_fibSemigroup hn)

/-- There exist 2-dimensional positive normal affine semigroups (in fact, members `fibSemigroup n`
of the Fibonacci family) with minimal lifts of arbitrarily large size. -/
theorem exists_dim_two_minLiftSize_ge (N : ℕ) :
    ∃ Γ : AddSubmonoid (E (Fin 2)),
      IsPositiveAffineSemigroup Γ ∧
      IsNormalSemigroup Γ ∧
      Module.finrank ℝ (latticeSpan (diffLattice Γ)) = 2 ∧
      N ≤ minLiftSize Γ := by
  obtain ⟨n, hn, hN⟩ := exists_le_nonnegIntRank_fibSlackMatrix N
  exact ⟨fibSemigroup n, isPositiveAffineSemigroup_fibSemigroup hn,
    isNormalSemigroup_fibSemigroup hn, finrank_latticeSpan_fibSemigroup n,
    (minLiftSize_fibSemigroup_eq hn).symm ▸ hN⟩

end Corollary58

end Papers.arxiv_2407_14764
