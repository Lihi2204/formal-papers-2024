module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively
   sigma-Levi sets of operators", arXiv:2408.03686 (v1, 2024-08-07),
   https://arxiv.org/abs/2408.03686v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import Papers.arxiv_2408_03686.CollectiveSigmaLevi

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Operator-Family Counterexamples, Non-Additivity, and Intended-Domain Witnesses

This module formalizes the remaining operator counterexamples and concrete infinite-dimensional
non-vacuity witnesses for Emelyanov's paper *On collectively $\sigma$-Levi sets of operators*
(`arXiv:2408.03686`):

1. **Failure of collective extensions of Lemma 1 `ii)` and `iii)` (Section 3, lines 521–531)**:
   - Coordinate functionals `T_k := ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ`.
   - Each `T_k` has norm `1` (`norm_evalCLM_c0`), is positive (`isPositiveCLM_evalCLM_c0`), has
     finite rank (`isFiniteRank_evalCLM_c0`), and is $\sigma$-Levi (`isSigmaLevi_evalCLM_c0`).
   - The family `Set.range (fun k : ℕ ↦ ZeroAtInftyContinuousMap.evalCLM ℝ k)` is collectively
     compact (`isCollectivelyCompact_range_evalCLM_c0`), yet is NOT collectively
     quasi-$\sigma$-Levi (`not_isCollQuasiSigmaLevi_range_evalCLM_c0`), since along
     `c0PrefixSum` we have `|T_n (c0PrefixSum n) - T_n (c0PrefixSum (n + 1))| = 1` for every `n`.
2. **Non-vector-space remark for $\mathrm{L}^\sigma_{\mathrm{Levi}}(E, F)$ (Section 1,
   lines 246–247, `[E2024, Example 8]`)**:
   - On $\ell^\infty(\mathbb{N}) = \mathrm{lp}\ (\lambda \_ : \mathbb{N} \mapsto \mathbb{R})\
     \infty$, construct Banach limits via Hahn–Banach (`IsBanachLimitLInfty`,
     `exists_isBanachLimitLInfty`), the dyadic partial-sum operator `dyadicSumLInfty`, and the
     Banach-limit rank-one operator `banachLimitRankOneLInfty`.
   - Prove `IsSigmaLevi dyadicSumLInfty`, `IsSigmaLevi (banachLimitRankOneLInfty f)`, and
     `¬ IsSigmaLevi (dyadicSumLInfty + banachLimitRankOneLInfty f)`, yielding
     `exists_isSigmaLevi_not_isSigmaLevi_add`.
3. **Joint intended-domain non-vacuity witnesses on infinite-dimensional Banach lattices**:
   - For the geometric-weighted family
     `geomEvalFamily := Set.range (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) • evalCLM ℝ k)` in
     `C₀(ℕ, ℝ) →L[ℝ] ℝ`, prove it is infinite, norm-bounded, collectively
     quasi-$\mathrm{c}$-$\sigma$-Levi (hence collectively quasi-$\sigma$-Levi), and collectively
     dominated by `{geomSumC0CLM}`, witnessing joint non-vacuity of Proposition 3, Theorem 2,
     Corollary 1, and Theorem 3 on infinite-dimensional Banach lattices.

## Main declarations

- `Papers.arxiv_2408_03686.norm_evalCLM_c0`, `Papers.arxiv_2408_03686.isPositiveCLM_evalCLM_c0`,
  `Papers.arxiv_2408_03686.isFiniteRank_evalCLM_c0`,
  `Papers.arxiv_2408_03686.isCollectivelyCompact_range_evalCLM_c0`,
  `Papers.arxiv_2408_03686.not_isCollQuasiSigmaLevi_range_evalCLM_c0`,
  `Papers.arxiv_2408_03686.exists_isCollectivelyCompact_finiteRank_not_isCollQuasiSigmaLevi`
- `Papers.arxiv_2408_03686.LInftyNat`, `Papers.arxiv_2408_03686.IsBanachLimitLInfty`,
  `Papers.arxiv_2408_03686.exists_isBanachLimitLInfty`,
  `Papers.arxiv_2408_03686.dyadicSumLInfty`,
  `Papers.arxiv_2408_03686.isSigmaLevi_dyadicSumLInfty`,
  `Papers.arxiv_2408_03686.banachLimitRankOneLInfty`,
  `Papers.arxiv_2408_03686.isSigmaLevi_banachLimitRankOneLInfty`,
  `Papers.arxiv_2408_03686.not_isSigmaLevi_add_banachLimitRankOneLInfty`,
  `Papers.arxiv_2408_03686.exists_isSigmaLevi_not_isSigmaLevi_add`
- `Papers.arxiv_2408_03686.geomEvalCLM`, `Papers.arxiv_2408_03686.geomEvalFamily`,
  `Papers.arxiv_2408_03686.infinite_geomEvalFamily`,
  `Papers.arxiv_2408_03686.isBounded_geomEvalFamily`,
  `Papers.arxiv_2408_03686.isCollQuasiCSigmaLevi_geomEvalFamily`,
  `Papers.arxiv_2408_03686.geomSumC0CLM`,
  `Papers.arxiv_2408_03686.isCollectivelyDominated_geomEvalFamily`,
  `Papers.arxiv_2408_03686.intendedDomain_series_and_domination_witness`

## Source correspondence

- `main.tex`:
  - Section 1, non-subspace remark (`lines 246--247`, `\cite[Example 8]{E2024}`):
    `Papers.arxiv_2408_03686.isSigmaLevi_dyadicSumLInfty`,
    `Papers.arxiv_2408_03686.isSigmaLevi_banachLimitRankOneLInfty`,
    `Papers.arxiv_2408_03686.not_isSigmaLevi_add_banachLimitRankOneLInfty`,
    `Papers.arxiv_2408_03686.exists_isSigmaLevi_not_isSigmaLevi_add`.
  - Section 3, coordinate-functional counterexample (`lines 521--531`):
    `Papers.arxiv_2408_03686.norm_evalCLM_c0`,
    `Papers.arxiv_2408_03686.isPositiveCLM_evalCLM_c0`,
    `Papers.arxiv_2408_03686.isFiniteRank_evalCLM_c0`,
    `Papers.arxiv_2408_03686.isCollectivelyCompact_range_evalCLM_c0`,
    `Papers.arxiv_2408_03686.not_isCollQuasiSigmaLevi_range_evalCLM_c0`,
    `Papers.arxiv_2408_03686.exists_isCollectivelyCompact_finiteRank_not_isCollQuasiSigmaLevi`.
  - Section 3, intended-domain non-vacuity for Theorems `\label{prop2iii-CLS}` and
    `\label{col-do-qLevi}`:
    `Papers.arxiv_2408_03686.intendedDomain_series_and_domination_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_03686

open Filter Set Topology VectorLattice
open scoped Papers.arxiv_2408_03686 ENNReal ZeroAtInfty

/-! ### Collectively Compact Positive Finite-Rank Functionals on $c_0$ -/

section EvalC0Counterexample

/-- Every coordinate functional `evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ` has operator norm `1`. -/
@[simp]
theorem norm_evalCLM_c0 (k : ℕ) :
    ‖(ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    rw [one_mul, ZeroAtInftyContinuousMap.evalCLM_apply]
    exact ZeroAtInftyContinuousMap.norm_coe_le_norm f k
  · have h := (ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ).le_opNorm
      (ZeroAtInftyContinuousMap.single k (1 : ℝ))
    have h1 : ‖ZeroAtInftyContinuousMap.single k (1 : ℝ)‖ ≤ 1 := by
      refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun j ↦ ?_
      rw [ZeroAtInftyContinuousMap.single_apply]
      split_ifs <;> simp
    have hev : (ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ)
        (ZeroAtInftyContinuousMap.single k (1 : ℝ)) = 1 := by
      simp [ZeroAtInftyContinuousMap.single_apply]
    rw [hev, norm_one] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) h1)

/-- Every coordinate functional `evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ` is positive (`IsPositiveCLM`). -/
theorem isPositiveCLM_evalCLM_c0 (k : ℕ) :
    IsPositiveCLM (ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ) := by
  rw [isPositiveCLM_iff]
  intro f hf
  simpa using ZeroAtInftyContinuousMap.le_def.mp hf k

/-- Every coordinate functional `evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ` has finite rank
(`IsFiniteRank`). -/
theorem isFiniteRank_evalCLM_c0 (k : ℕ) :
    ((ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ) :
      C₀(ℕ, ℝ) →ₗ[ℝ] ℝ).IsFiniteRank :=
  LinearMap.IsFiniteRank.of_finite_rng

/-- The family `{evalCLM ℝ k : k ∈ ℕ}` of coordinate functionals on `C₀(ℕ, ℝ)` is collectively
compact (`ContinuousLinearMap.IsCollectivelyCompact`). -/
theorem isCollectivelyCompact_range_evalCLM_c0 :
    ContinuousLinearMap.IsCollectivelyCompact
      (Set.range fun k : ℕ ↦ (ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ)) := by
  rw [ContinuousLinearMap.isCollectivelyCompact_iff]
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).totallyBounded.subset fun y hy ↦ ?_
  rw [Set.mem_iUnion₂] at hy
  rcases hy with ⟨_, ⟨k, rfl⟩, f, hf, rfl⟩
  dsimp only
  rw [ZeroAtInftyContinuousMap.evalCLM_apply]
  have hfnorm : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
  have hfk : |f k| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (ZeroAtInftyContinuousMap.norm_coe_le_norm f k).trans hfnorm
  exact abs_le.mp hfk

/-- At the `n`-th coordinate functional `evalCLM ℝ n`, the consecutive prefix sums `c0PrefixSum n`
and `c0PrefixSum (n + 1)` differ by `1` in absolute value (`|T_n(x_n) - T_n(x_{n+1})| = 1`). -/
theorem abs_evalCLM_c0PrefixSum_sub_succ (n : ℕ) :
    |(ZeroAtInftyContinuousMap.evalCLM ℝ n : C₀(ℕ, ℝ) →L[ℝ] ℝ) (c0PrefixSum n) -
      (ZeroAtInftyContinuousMap.evalCLM ℝ n : C₀(ℕ, ℝ) →L[ℝ] ℝ) (c0PrefixSum (n + 1))| = 1 := by
  simp [c0PrefixSum_apply]

/-- The family `{evalCLM ℝ k : k ∈ ℕ}` on `C₀(ℕ, ℝ)` is NOT collectively quasi-$\sigma$-Levi
(`¬ IsCollQuasiSigmaLevi`). -/
theorem not_isCollQuasiSigmaLevi_range_evalCLM_c0 :
    ¬ IsCollQuasiSigmaLevi
      (Set.range fun k : ℕ ↦ (ZeroAtInftyContinuousMap.evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ)) := by
  rw [isCollQuasiSigmaLevi_iff]
  intro h
  obtain ⟨p, hp_down, hbound⟩ :=
    h c0PrefixSum monotone_c0PrefixSum c0PrefixSum_mem_posUnitBall
  have h1_le : ∀ n : ℕ, (1 : ℝ) ≤ p n := fun n ↦ by
    have hb := hbound (ZeroAtInftyContinuousMap.evalCLM ℝ n) ⟨n, rfl⟩
      n n (n + 1) le_rfl (Nat.le_succ n)
    rwa [abs_evalCLM_c0PrefixSum_sub_succ] at hb
  have h10 : (1 : ℝ) ≤ 0 := hp_down.isGLB.2 (by rintro _ ⟨n, rfl⟩; exact h1_le n)
  linarith

/-- `{evalCLM ℝ k : k ∈ ℕ}` is a collectively compact subset of `L_+(c_0, ℝ)` consisting of
norm-`1` finite-rank $\sigma$-Levi operators that is not even collectively quasi-$\sigma$-Levi. -/
theorem exists_isCollectivelyCompact_finiteRank_not_isCollQuasiSigmaLevi :
    let A : Set (C₀(ℕ, ℝ) →L[ℝ] ℝ) :=
      Set.range fun k : ℕ ↦ ZeroAtInftyContinuousMap.evalCLM ℝ k
    ContinuousLinearMap.IsCollectivelyCompact A ∧
      (∀ T ∈ A, ‖T‖ = 1 ∧ IsPositiveCLM T ∧
        (T : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ).IsFiniteRank ∧ IsSigmaLevi T) ∧
      ¬ IsCollQuasiSigmaLevi A := by
  intro A
  refine ⟨isCollectivelyCompact_range_evalCLM_c0, ?_, not_isCollQuasiSigmaLevi_range_evalCLM_c0⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨norm_evalCLM_c0 k, isPositiveCLM_evalCLM_c0 k,
    isFiniteRank_evalCLM_c0 k, isSigmaLevi_evalCLM_c0 k⟩

end EvalC0Counterexample

/-! ### Non-Additivity of $\mathrm{L}^\sigma_{\mathrm{Levi}}(\ell^\infty)$ -/

section SigmaLeviNotSubspace

/-- The Banach lattice $\ell^\infty(\mathbb{N}) = \mathrm{lp}\ (\lambda \_ : \mathbb{N} \mapsto
\mathbb{R})\ \infty$. -/
abbrev LInftyNat : Type :=
  lp (fun _ : ℕ ↦ ℝ) ∞

/-- The constant-one sequence $\mathbf{1} \in \ell^\infty(\mathbb{N})$. -/
def lInftyOnes : LInftyNat :=
  ⟨fun _ ↦ 1, memℓp_infty_iff.mpr ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩

@[simp]
theorem lInftyOnes_apply (n : ℕ) : (lInftyOnes : ℕ → ℝ) n = 1 :=
  rfl

/-- `lInftyOnes` has $\ell^\infty$-norm `1`. -/
@[simp]
theorem norm_lInftyOnes : ‖lInftyOnes‖ = 1 := by
  refine le_antisymm (lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp) ?_
  simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero lInftyOnes 0

/-- Left-shift continuous linear operator on $\ell^\infty(\mathbb{N})$ sending `(x_n)_n` to
`(x_{n+1})_n`. -/
noncomputable def lInftyShiftCLM : LInftyNat →L[ℝ] LInftyNat :=
  LinearMap.mkContinuous
    { toFun x := ⟨fun n ↦ x (n + 1), memℓp_infty_iff.mpr ⟨‖x‖, by
        rintro _ ⟨n, rfl⟩
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1)⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero x (n + 1)

@[simp]
theorem lInftyShiftCLM_apply (x : LInftyNat) (n : ℕ) :
    (lInftyShiftCLM x : ℕ → ℝ) n = x (n + 1) :=
  rfl

/-- Banach-limit predicate on $\ell^\infty(\mathbb{N})'$. -/
def IsBanachLimitLInfty (f : LInftyNat →L[ℝ] ℝ) : Prop :=
  IsPositiveCLM f ∧ f lInftyOnes = 1 ∧ ∀ x : LInftyNat, f (lInftyShiftCLM x) = f x

/-- Definitional unfolding of `Papers.arxiv_2408_03686.IsBanachLimitLInfty`. -/
theorem isBanachLimitLInfty_def (f : LInftyNat →L[ℝ] ℝ) :
    IsBanachLimitLInfty f =
      (IsPositiveCLM f ∧ f lInftyOnes = 1 ∧ ∀ x : LInftyNat, f (lInftyShiftCLM x) = f x) :=
  rfl

private noncomputable def shiftSubLM : (ℝ × LInftyNat) →ₗ[ℝ] LInftyNat where
  toFun p := p.1 • lInftyOnes + (lInftyShiftCLM p.2 - p.2)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, map_smul,
      RingHom.id_apply, smul_add, smul_sub]

private lemma abs_le_norm_shiftSubLM (c : ℝ) (x : LInftyNat) :
    |c| ≤ ‖shiftSubLM (c, x)‖ := by
  have hmul : ∀ N : ℕ, (N : ℝ) * |c| ≤ (N : ℝ) * ‖shiftSubLM (c, x)‖ + 2 * ‖x‖ := fun N ↦ by
    let z := shiftSubLM (c, x)
    have hcoord : ∀ k : ℕ, (z : ℕ → ℝ) k = c + (x (k + 1) - x k) := fun k ↦ by
      simp only [z, shiftSubLM, LinearMap.coe_mk, AddHom.coe_mk, lp.coeFn_add, lp.coeFn_smul,
        lp.coeFn_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, lInftyOnes_apply,
        lInftyShiftCLM_apply, smul_eq_mul, mul_one]
    have hsum : ∑ k ∈ Finset.range N, (z : ℕ → ℝ) k = (N : ℝ) * c + (x N - x 0) := by
      simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Finset.sum_range_sub (fun k ↦ (x : ℕ → ℝ) k) N]
    have h1 : |(N : ℝ) * c| ≤ |∑ k ∈ Finset.range N, (z : ℕ → ℝ) k| + |x N - x 0| := by
      have hrewrite : (N : ℝ) * c = (∑ k ∈ Finset.range N, (z : ℕ → ℝ) k) - (x N - x 0) := by
        linarith
      rw [hrewrite]
      exact abs_sub _ _
    have h2 : |∑ k ∈ Finset.range N, (z : ℕ → ℝ) k| ≤ (N : ℝ) * ‖z‖ := by
      calc |∑ k ∈ Finset.range N, (z : ℕ → ℝ) k|
          ≤ ∑ k ∈ Finset.range N, |(z : ℕ → ℝ) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range N, ‖z‖ := Finset.sum_le_sum fun k _ ↦ by
            rw [← Real.norm_eq_abs]
            exact lp.norm_apply_le_norm ENNReal.top_ne_zero z k
        _ = (N : ℝ) * ‖z‖ := by simp
    have h3 : |x N - x 0| ≤ 2 * ‖x‖ := by
      have hxN : |x N| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero x N
      have hx0 : |x 0| ≤ ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero x 0
      calc |x N - x 0| ≤ |x N| + |x 0| := abs_sub _ _
        _ ≤ ‖x‖ + ‖x‖ := add_le_add hxN hx0
        _ = 2 * ‖x‖ := by ring
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)] at h1
    linarith
  by_contra hlt
  push Not at hlt
  have hpos : 0 < |c| - ‖shiftSubLM (c, x)‖ := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * ‖x‖) / (|c| - ‖shiftSubLM (c, x)‖))
  have hgt : 2 * ‖x‖ < (N : ℝ) * (|c| - ‖shiftSubLM (c, x)‖) := (div_lt_iff₀ hpos).mp hN
  linarith [hmul N]

private lemma shiftSubRange_fst_eq {y : LinearMap.range shiftSubLM} {c : ℝ} {x : LInftyNat}
    (h : shiftSubLM (c, x) = y.1) : y.2.choose.1 = c := by
  have hdiff : shiftSubLM (y.2.choose.1 - c, y.2.choose.2 - x) = 0 := by
    change shiftSubLM (y.2.choose - (c, x)) = 0
    rw [map_sub, y.2.choose_spec, h, sub_self]
  have habs := abs_le_norm_shiftSubLM (y.2.choose.1 - c) (y.2.choose.2 - x)
  rw [hdiff, norm_zero, abs_nonpos_iff, sub_eq_zero] at habs
  exact habs

/-- Existence of a Banach limit on $\ell^\infty(\mathbb{N})$ via Hahn–Banach. -/
theorem exists_isBanachLimitLInfty : ∃ f : LInftyNat →L[ℝ] ℝ, IsBanachLimitLInfty f := by
  let φ₀ : LinearMap.range shiftSubLM →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun y := y.2.choose.1
        map_add' y₁ y₂ := shiftSubRange_fst_eq
          (c := y₁.2.choose.1 + y₂.2.choose.1) (x := y₁.2.choose.2 + y₂.2.choose.2)
          (by
            change shiftSubLM (y₁.2.choose + y₂.2.choose) = y₁.1 + y₂.1
            rw [map_add, y₁.2.choose_spec, y₂.2.choose_spec])
        map_smul' r y := shiftSubRange_fst_eq
          (c := r * y.2.choose.1) (x := r • y.2.choose.2)
          (by
            change shiftSubLM (r • y.2.choose) = r • y.1
            rw [map_smul, y.2.choose_spec]) }
      1 fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul]
        have h := abs_le_norm_shiftSubLM y.2.choose.1 y.2.choose.2
        rwa [y.2.choose_spec] at h
  obtain ⟨f, hf_ext, hf_norm⟩ := exists_extension_norm_eq (LinearMap.range shiftSubLM) φ₀
  have hnorm_le : ‖f‖ ≤ 1 := by
    rw [hf_norm]
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hones_mem : lInftyOnes ∈ LinearMap.range shiftSubLM := ⟨(1, 0), by simp [shiftSubLM]⟩
  have hones : f lInftyOnes = 1 := by
    rw [hf_ext ⟨lInftyOnes, hones_mem⟩]
    exact shiftSubRange_fst_eq (c := 1) (x := 0) (by simp [shiftSubLM])
  have hshift : ∀ x : LInftyNat, f (lInftyShiftCLM x) = f x := fun x ↦ by
    have hmem : lInftyShiftCLM x - x ∈ LinearMap.range shiftSubLM :=
      ⟨(0, x), by simp [shiftSubLM]⟩
    have hzero : f (lInftyShiftCLM x - x) = 0 := by
      rw [hf_ext ⟨lInftyShiftCLM x - x, hmem⟩]
      exact shiftSubRange_fst_eq (c := 0) (x := x) (by simp [shiftSubLM])
    linarith [map_sub f (lInftyShiftCLM x) x]
  have hpos : IsPositiveCLM f := by
    rw [isPositiveCLM_iff]
    intro x hx
    have hsub_norm : ‖‖x‖ • lInftyOnes - x‖ ≤ ‖x‖ := by
      refine lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦ ?_
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lInftyOnes_apply,
        smul_eq_mul, mul_one, Real.norm_eq_abs]
      have hx0 : 0 ≤ x n := lp_nonneg_iff.mp hx n
      have hx1 : x n ≤ ‖x‖ :=
        (le_abs_self (x n)).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x n)
      rw [abs_of_nonneg (sub_nonneg.mpr hx1)]
      linarith
    have hbound : f (‖x‖ • lInftyOnes - x) ≤ ‖x‖ := by
      calc f (‖x‖ • lInftyOnes - x) ≤ ‖f (‖x‖ • lInftyOnes - x)‖ := le_abs_self _
        _ ≤ ‖f‖ * ‖‖x‖ • lInftyOnes - x‖ := f.le_opNorm _
        _ ≤ 1 * ‖x‖ := mul_le_mul hnorm_le hsub_norm (norm_nonneg _) zero_le_one
        _ = ‖x‖ := one_mul ‖x‖
    have hlin : f (‖x‖ • lInftyOnes - x) = ‖x‖ - f x := by
      rw [map_sub, map_smul, hones, smul_eq_mul, mul_one]
    linarith
  exact ⟨f, hpos, hones, hshift⟩

/-- Every Banach limit vanishes on `lp.single ∞ k 1`. -/
theorem IsBanachLimitLInfty.apply_single {f : LInftyNat →L[ℝ] ℝ} (hf : IsBanachLimitLInfty f)
    (k : ℕ) : f (lp.single ∞ k 1) = 0 := by
  have hshift_iter : ∀ m : ℕ, ∀ x : LInftyNat, f (lInftyShiftCLM^[m] x) = f x := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih => intro x; rw [Function.iterate_succ_apply', hf.2.2, ih]
  have hzero_shift : lInftyShiftCLM^[k + 1] (lp.single ∞ k (1 : ℝ)) = 0 := by
    ext n
    have hiter : ∀ j : ℕ, ∀ x : LInftyNat, ∀ m : ℕ,
        (lInftyShiftCLM^[j] x : ℕ → ℝ) m = x (m + j) := fun j ↦ by
      induction j with
      | zero => intro _ _; simp
      | succ j ih =>
        intro x m
        rw [Function.iterate_succ_apply, ih, lInftyShiftCLM_apply, Nat.add_assoc]
    rw [hiter]
    have hne : n + (k + 1) ≠ k := by omega
    simp [lp.single_apply, hne]
  rw [← hshift_iter (k + 1), hzero_shift, map_zero]

private lemma sum_range_half_pow_succ_eq (m : ℕ) :
    (∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1)) = 1 - (2⁻¹ : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_Ico_half_pow_succ_le_pow (N m : ℕ) :
    (∑ k ∈ Finset.Ico N m, (2⁻¹ : ℝ) ^ (k + 1)) ≤ (2⁻¹ : ℝ) ^ N := by
  rcases le_or_gt N m with hNm | hNm
  · rw [Finset.sum_Ico_eq_sub (fun k ↦ (2⁻¹ : ℝ) ^ (k + 1)) hNm,
      sum_range_half_pow_succ_eq, sum_range_half_pow_succ_eq]
    linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) m]
  · rw [Finset.Ico_eq_empty_of_le hNm.le, Finset.sum_empty]
    positivity

private lemma norm_dyadic_partial_le (a : LInftyNat) (m : ℕ) :
    ‖∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1) * a k‖ ≤ ‖a‖ := by
  calc ‖∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1) * a k‖
      ≤ ∑ k ∈ Finset.range m, ‖(2⁻¹ : ℝ) ^ (k + 1) * a k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1) * ‖a‖ := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (lp.norm_apply_le_norm ENNReal.top_ne_zero a k) (by positivity)
    _ = (∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1)) * ‖a‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right
        (by simpa using sum_Ico_half_pow_succ_le_pow 0 m) (norm_nonneg a)
    _ = ‖a‖ := one_mul ‖a‖

/-- Dyadic partial-sum operator `dyadicSumLInfty : LInftyNat →L[ℝ] LInftyNat` defined by
`(S a)_m = ∑ k < m, 2^{-(k+1)} a_k`. -/
noncomputable def dyadicSumLInfty : LInftyNat →L[ℝ] LInftyNat :=
  LinearMap.mkContinuous
    { toFun a := ⟨fun m ↦ ∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1) * a k,
        memℓp_infty_iff.mpr ⟨‖a‖, by rintro _ ⟨m, rfl⟩; exact norm_dyadic_partial_le a m⟩⟩
      map_add' a b := by
        ext m
        simp only [lp.coeFn_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' c a := by
        ext m
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm _ c, Finset.mul_sum] }
    1 fun a ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg a) (norm_dyadic_partial_le a)

@[simp]
theorem dyadicSumLInfty_apply (a : LInftyNat) (m : ℕ) :
    (dyadicSumLInfty a : ℕ → ℝ) m = ∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1) * a k :=
  rfl

/-- `dyadicSumLInfty` is injective on `LInftyNat`. -/
theorem injective_dyadicSumLInfty : Function.Injective dyadicSumLInfty := by
  intro a b h
  ext n
  have hdiff : (dyadicSumLInfty a : ℕ → ℝ) (n + 1) - (dyadicSumLInfty a : ℕ → ℝ) n =
      (dyadicSumLInfty b : ℕ → ℝ) (n + 1) - (dyadicSumLInfty b : ℕ → ℝ) n := by rw [h]
  simp only [dyadicSumLInfty_apply, Finset.sum_range_succ, add_sub_cancel_left] at hdiff
  exact mul_left_cancel₀ (by positivity) hdiff

/-- `dyadicSumLInfty` is a positive operator on `LInftyNat`. -/
theorem isPositiveCLM_dyadicSumLInfty : IsPositiveCLM dyadicSumLInfty := by
  rw [isPositiveCLM_iff]
  intro a ha
  refine lp_nonneg_iff.mpr fun m ↦ ?_
  rw [dyadicSumLInfty_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (lp_nonneg_iff.mp ha k)

/-- `dyadicSumLInfty` is a $\sigma$-Levi operator on `LInftyNat`: for every monotone sequence
`(x_n)` in `(B_{\ell^\infty})_+`, `dyadicSumLInfty (x_n)` converges in norm (and hence sequentially
in order) to `dyadicSumLInfty a`, where `a_k = ⨆ n, x_n k ∈ [0, 1]`. -/
theorem isSigmaLevi_dyadicSumLInfty : IsSigmaLevi dyadicSumLInfty := by
  rw [isSigmaLevi_iff]
  intro x hx hx_ball
  have hb : ∀ k : ℕ, BddAbove (Set.range fun n : ℕ ↦ (x n : ℕ → ℝ) k) := fun k ↦
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact (le_abs_self _).trans ((lp.norm_apply_le_norm ENNReal.top_ne_zero (x n) k).trans
        (norm_le_one_of_mem_posUnitBall (hx_ball n)))⟩
  let a : LInftyNat := ⟨fun k ↦ ⨆ n : ℕ, (x n : ℕ → ℝ) k, memℓp_infty_iff.mpr ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    have h0 : 0 ≤ ⨆ n : ℕ, (x n : ℕ → ℝ) k :=
      (lp_nonneg_iff.mp (nonneg_of_mem_posUnitBall (hx_ball 0)) k).trans (le_ciSup (hb k) 0)
    rw [Real.norm_of_nonneg h0]
    exact ciSup_le fun n ↦ (le_abs_self _).trans
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero (x n) k).trans
        (norm_le_one_of_mem_posUnitBall (hx_ball n)))⟩⟩
  have ha_apply : ∀ k : ℕ, (a : ℕ → ℝ) k = ⨆ n : ℕ, (x n : ℕ → ℝ) k := fun _ ↦ rfl
  have hx_le_a : ∀ n k : ℕ, (x n : ℕ → ℝ) k ≤ a k := fun n k ↦ le_ciSup (hb k) n
  have ha_le_one : ∀ k : ℕ, (a : ℕ → ℝ) k ≤ 1 := fun k ↦
    ciSup_le fun n ↦ (le_abs_self _).trans
      ((lp.norm_apply_le_norm ENNReal.top_ne_zero (x n) k).trans
        (norm_le_one_of_mem_posUnitBall (hx_ball n)))
  have htend : Tendsto (fun n ↦ dyadicSumLInfty (x n)) atTop (𝓝 (dyadicSumLInfty a)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow0 : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow0 (ε / 2) (half_pos hε)
    have hsum0 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range N, ((a : ℕ → ℝ) k - x n k))
        atTop (𝓝 0) := by
      have hterm0 : ∀ k ∈ Finset.range N,
          Tendsto (fun n : ℕ ↦ (a : ℕ → ℝ) k - x n k) atTop (𝓝 0) := fun k _ ↦ by
        rw [ha_apply k]
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ⨆ n : ℕ, (x n : ℕ → ℝ) k)).sub
            (tendsto_atTop_ciSup (fun _ _ h ↦ lp_le_iff.mp (hx h) k) (hb k))
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range N) hterm0
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsum0 (ε / 2) (half_pos hε)
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hbound : ‖dyadicSumLInfty a - dyadicSumLInfty (x n)‖ ≤
        (∑ k ∈ Finset.range N, ((a : ℕ → ℝ) k - x n k)) + (2⁻¹ : ℝ) ^ N := by
      have hd0 : ∀ k : ℕ, 0 ≤ (a : ℕ → ℝ) k - x n k := fun k ↦ sub_nonneg.mpr (hx_le_a n k)
      have hd1 : ∀ k : ℕ, (a : ℕ → ℝ) k - x n k ≤ 1 := fun k ↦ by
        linarith [ha_le_one k, lp_nonneg_iff.mp (nonneg_of_mem_posUnitBall (hx_ball n)) k]
      refine lp.norm_le_of_forall_le
        (add_nonneg (Finset.sum_nonneg fun k _ ↦ hd0 k) (by positivity)) fun m ↦ ?_
      simp only [lp.coeFn_sub, Pi.sub_apply, dyadicSumLInfty_apply,
        ← Finset.sum_sub_distrib, ← mul_sub]
      rw [Real.norm_of_nonneg
        (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (hd0 k))]
      calc (∑ k ∈ Finset.range m, (2⁻¹ : ℝ) ^ (k + 1) * ((a : ℕ → ℝ) k - x n k))
          ≤ ∑ k ∈ Finset.range (N + m), (2⁻¹ : ℝ) ^ (k + 1) * ((a : ℕ → ℝ) k - x n k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left m N))
              fun k _ _ ↦ mul_nonneg (by positivity) (hd0 k)
        _ = (∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1) * ((a : ℕ → ℝ) k - x n k)) +
              ∑ k ∈ Finset.Ico N (N + m), (2⁻¹ : ℝ) ^ (k + 1) * ((a : ℕ → ℝ) k - x n k) := by
            rw [Finset.sum_range_add_sum_Ico _ (Nat.le_add_right N m)]
        _ ≤ (∑ k ∈ Finset.range N, ((a : ℕ → ℝ) k - x n k)) +
              ∑ k ∈ Finset.Ico N (N + m), (2⁻¹ : ℝ) ^ (k + 1) := by
            refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_le_sum fun k _ ↦ ?_)
            · exact mul_le_of_le_one_left (hd0 k) (pow_le_one₀ (by positivity) (by norm_num))
            · exact mul_le_of_le_one_right (by positivity) (hd1 k)
        _ ≤ (∑ k ∈ Finset.range N, ((a : ℕ → ℝ) k - x n k)) + (2⁻¹ : ℝ) ^ N :=
            add_le_add le_rfl (sum_Ico_half_pow_succ_le_pow N (N + m))
    have h1 : ∑ k ∈ Finset.range N, ((a : ℕ → ℝ) k - x n k) < ε / 2 := by
      have hdist := hM n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hx_le_a n k))] at hdist
      exact hdist
    have h2 : (2⁻¹ : ℝ) ^ N < ε / 2 := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist
    exact hbound.trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))
  have hmono : Monotone (fun n ↦ dyadicSumLInfty (x n)) := fun m n hmn ↦ by
    have hpos := isPositiveCLM_iff.mp isPositiveCLM_dyadicSumLInfty
      (sub_nonneg.mpr (hx hmn))
    rwa [map_sub, sub_nonneg] at hpos
  exact ⟨a, seqOrderConverges_of_monotone_tendsto hmono htend⟩

/-- Rank-one operator `banachLimitRankOneLInfty f : LInftyNat →L[ℝ] LInftyNat` sending
`a ↦ f(a) • e_0`. -/
noncomputable def banachLimitRankOneLInfty (f : LInftyNat →L[ℝ] ℝ) :
    LInftyNat →L[ℝ] LInftyNat :=
  f.smulRight (lp.single ∞ 0 1)

/-- Evaluation formula for `Papers.arxiv_2408_03686.banachLimitRankOneLInfty`. -/
@[simp]
theorem banachLimitRankOneLInfty_apply (f : LInftyNat →L[ℝ] ℝ) (a : LInftyNat) :
    banachLimitRankOneLInfty f a = f a • lp.single ∞ 0 1 :=
  rfl

/-- For every `f : LInftyNat →L[ℝ] ℝ`, `banachLimitRankOneLInfty f` has finite rank and is a
$\sigma$-Levi operator. -/
theorem isSigmaLevi_banachLimitRankOneLInfty (f : LInftyNat →L[ℝ] ℝ) :
    IsSigmaLevi (banachLimitRankOneLInfty f) := by
  refine isSigmaLevi_of_isFiniteRank ?_
  rw [LinearMap.isFiniteRank_iff]
  refine ⟨Submodule.span ℝ ({lp.single ∞ 0 (1 : ℝ)} : Set LInftyNat),
    Submodule.fg_span_singleton _, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact Submodule.smul_mem _ (f a) (Submodule.subset_span (Set.mem_singleton _))

/-- For every Banach limit `f`, the sum `dyadicSumLInfty + banachLimitRankOneLInfty f` is NOT a
$\sigma$-Levi operator on `LInftyNat`. -/
theorem not_isSigmaLevi_add_banachLimitRankOneLInfty {f : LInftyNat →L[ℝ] ℝ}
    (hf : IsBanachLimitLInfty f) :
    ¬ IsSigmaLevi (dyadicSumLInfty + banachLimitRankOneLInfty f) := by
  rw [isSigmaLevi_iff]
  intro hLevi
  let b : ℕ → LInftyNat := fun n ↦
    (1 / 2 : ℝ) • lInftyOnes + (1 / 2 : ℝ) • ∑ k ∈ Finset.range n, lp.single ∞ k (1 : ℝ)
  have hb_apply : ∀ n k : ℕ, (b n : ℕ → ℝ) k = if k < n then 1 else 1 / 2 := fun n k ↦ by
    simp only [b, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum,
      Finset.sum_apply, lInftyOnes_apply, lp.single_apply, Pi.single_apply, smul_eq_mul, mul_one]
    split_ifs with hkn
    · rw [Finset.sum_eq_single k]
      · norm_num
      · intro j _ hjk; simp [hjk.symm]
      · intro hmem; exact (hmem (Finset.mem_range.mpr hkn)).elim
    · rw [Finset.sum_eq_zero]
      · norm_num
      · intro j hj
        have hkj : k ≠ j := by have := Finset.mem_range.mp hj; omega
        simp [hkj]
  have hb_mono : Monotone b := fun m n hmn ↦ lp_le_iff.mpr fun k ↦ by
    rw [hb_apply, hb_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  have hb_ball : ∀ n : ℕ, b n ∈ posUnitBall LInftyNat := fun n ↦ by
    refine mem_posUnitBall_iff.mpr ⟨lp_nonneg_iff.mpr fun k ↦ ?_,
      lp.norm_le_of_forall_le zero_le_one fun k ↦ ?_⟩
    · rw [hb_apply]; split_ifs <;> positivity
    · rw [hb_apply]; split_ifs <;> norm_num
  have hfb : ∀ n : ℕ, f (b n) = 1 / 2 := fun n ↦ by
    simp [b, map_add, map_smul, map_sum, hf.2.1, hf.apply_single]
  let u : LInftyNat := dyadicSumLInfty lInftyOnes
  let v : LInftyNat := u + (1 / 2 : ℝ) • lp.single ∞ 0 (1 : ℝ)
  have htend_S : Tendsto (fun n ↦ dyadicSumLInfty (b n)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (2⁻¹ : ℝ) < 1))
    refine lp.norm_le_of_forall_le (by positivity) fun m ↦ ?_
    simp only [u, lp.coeFn_sub, Pi.sub_apply, dyadicSumLInfty_apply, lInftyOnes_apply, mul_one,
      ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range m, ((2⁻¹ : ℝ) ^ (k + 1) * (b n : ℕ → ℝ) k - (2⁻¹ : ℝ) ^ (k + 1))‖
        ≤ ∑ k ∈ Finset.range m, ‖(2⁻¹ : ℝ) ^ (k + 1) * ((b n : ℕ → ℝ) k - 1)‖ := by
          simpa only [mul_sub, mul_one] using
            norm_sum_le (Finset.range m) fun k ↦ (2⁻¹ : ℝ) ^ (k + 1) * ((b n : ℕ → ℝ) k - 1)
      _ ≤ ∑ k ∈ Finset.Ico n m, (2⁻¹ : ℝ) ^ (k + 1) := by
          rcases le_or_gt n m with hnm | hnm
          · rw [← Finset.sum_range_add_sum_Ico _ hnm]
            have hleft : ∑ k ∈ Finset.range n,
                ‖(2⁻¹ : ℝ) ^ (k + 1) * ((b n : ℕ → ℝ) k - 1)‖ = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by simp [hb_apply, Finset.mem_range.mp hk]
            rw [hleft, zero_add]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkn : ¬ k < n := not_lt.mpr (Finset.mem_Ico.mp hk).1
            have hbk : (b n : ℕ → ℝ) k = 1 / 2 := by simp [hb_apply, hkn]
            rw [hbk, norm_mul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_of_le_one_right (by positivity) (by norm_num)
          · have hleft : ∑ k ∈ Finset.range m,
                ‖(2⁻¹ : ℝ) ^ (k + 1) * ((b n : ℕ → ℝ) k - 1)‖ = 0 :=
              Finset.sum_eq_zero fun k hk ↦ by
                have hkn : k < n := (Finset.mem_range.mp hk).trans hnm
                simp [hb_apply, hkn]
            rw [hleft, Finset.Ico_eq_empty_of_le hnm.le, Finset.sum_empty]
      _ ≤ (2⁻¹ : ℝ) ^ n := sum_Ico_half_pow_succ_le_pow n m
  have hmono_S : Monotone (fun n ↦ dyadicSumLInfty (b n)) := fun m n hmn ↦ by
    have hpos := isPositiveCLM_iff.mp isPositiveCLM_dyadicSumLInfty
      (sub_nonneg.mpr (hb_mono hmn))
    rwa [map_sub, sub_nonneg] at hpos
  have horder_S : SeqOrderConverges (fun n ↦ dyadicSumLInfty (b n)) u :=
    seqOrderConverges_of_monotone_tendsto hmono_S htend_S
  have horder_sum : SeqOrderConverges
      (fun n ↦ (dyadicSumLInfty + banachLimitRankOneLInfty f) (b n)) v := by
    have heq : (fun n ↦ (dyadicSumLInfty + banachLimitRankOneLInfty f) (b n)) =
        fun n ↦ dyadicSumLInfty (b n) + (1 / 2 : ℝ) • lp.single ∞ 0 (1 : ℝ) := by
      ext n k
      simp [hfb n]
    rw [heq]
    exact horder_S.add (seqOrderConverges_const _)
  obtain ⟨a, ha⟩ := hLevi b hb_mono hb_ball
  have hav : (dyadicSumLInfty + banachLimitRankOneLInfty f) a = v := ha.unique horder_sum
  have hfa : f a = 1 / 2 := by
    have h0 := congrArg (fun x : LInftyNat ↦ (x : ℕ → ℝ) 0) hav
    simp only [u, v, add_apply, banachLimitRankOneLInfty_apply,
      lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, dyadicSumLInfty_apply,
      Finset.range_zero, Finset.sum_empty, zero_add, lp.single_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one] at h0
    linarith
  have hSa : dyadicSumLInfty a = dyadicSumLInfty lInftyOnes := by
    ext m
    cases m with
    | zero => simp
    | succ n =>
      have hn := congrArg (fun x : LInftyNat ↦ (x : ℕ → ℝ) (n + 1)) hav
      simp only [u, v, add_apply, banachLimitRankOneLInfty_apply,
        lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, lp.single_apply,
        Pi.single_eq_of_ne (Nat.succ_ne_zero n), smul_eq_mul, mul_zero, add_zero] at hn
      exact hn
  rw [injective_dyadicSumLInfty hSa, hf.2.1] at hfa
  norm_num at hfa

/-- On the Banach lattice $E = \ell^\infty(\mathbb{N})$, there exist two positive $\sigma$-Levi
operators `S, T : LInftyNat →L[ℝ] LInftyNat` whose sum `S + T` is NOT $\sigma$-Levi, showing that
$\mathrm{L}^\sigma_{\mathrm{Levi}}(E, E)$ is not a vector subspace of $\mathrm{L}(E, E)$. -/
theorem exists_isSigmaLevi_not_isSigmaLevi_add :
    ∃ S T : LInftyNat →L[ℝ] LInftyNat,
      IsPositiveCLM S ∧ IsPositiveCLM T ∧
        IsSigmaLevi S ∧ IsSigmaLevi T ∧ ¬ IsSigmaLevi (S + T) := by
  obtain ⟨f, hf⟩ := exists_isBanachLimitLInfty
  refine ⟨dyadicSumLInfty, banachLimitRankOneLInfty f,
    isPositiveCLM_dyadicSumLInfty, ?_,
    isSigmaLevi_dyadicSumLInfty, isSigmaLevi_banachLimitRankOneLInfty f,
    not_isSigmaLevi_add_banachLimitRankOneLInfty hf⟩
  rw [isPositiveCLM_iff]
  intro x hx
  exact smul_nonneg (isPositiveCLM_iff.mp hf.1 hx)
    (lp_single_nonneg (p := ∞) (i := 0) (zero_le_one' ℝ))

end SigmaLeviNotSubspace

/-! ### Joint Intended-Domain Non-Vacuity Witnesses on $C_0(\mathbb{N}, \mathbb{R})$ -/

section IntendedDomainWitnesses

/-- The `k`-th geometrically weighted coordinate functional
`2^{-(k+1)} • evalCLM ℝ k : C₀(ℕ, ℝ) →L[ℝ] ℝ`. -/
noncomputable def geomEvalCLM (k : ℕ) : C₀(ℕ, ℝ) →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) ^ (k + 1) • ZeroAtInftyContinuousMap.evalCLM ℝ k

@[simp]
theorem geomEvalCLM_apply (k : ℕ) (f : C₀(ℕ, ℝ)) :
    geomEvalCLM k f = (2⁻¹ : ℝ) ^ (k + 1) * f k := by
  simp [geomEvalCLM]

/-- The infinite family `{geomEvalCLM k : k ∈ ℕ}` of positive operators `C₀(ℕ, ℝ) →L[ℝ] ℝ`. -/
noncomputable def geomEvalFamily : Set (C₀(ℕ, ℝ) →L[ℝ] ℝ) :=
  Set.range geomEvalCLM

/-- `geomEvalCLM` is injective in the index `k : ℕ`. -/
theorem geomEvalCLM_injective : Function.Injective geomEvalCLM := by
  intro i j hij
  by_contra hne
  have hji : j ≠ i := Ne.symm hne
  have happ := DFunLike.congr_fun hij (ZeroAtInftyContinuousMap.single i (1 : ℝ))
  simp only [geomEvalCLM_apply, ZeroAtInftyContinuousMap.single_apply, ↓reduceIte,
    mul_one, hji, mul_zero] at happ
  have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (i + 1) := by positivity
  linarith

/-- `geomEvalFamily` is infinite (hence not a finite or singleton toy). -/
theorem infinite_geomEvalFamily : geomEvalFamily.Infinite :=
  Set.infinite_range_of_injective geomEvalCLM_injective

/-- `geomEvalFamily` is norm-bounded in `C₀(ℕ, ℝ) →L[ℝ] ℝ` (`∀ T ∈ geomEvalFamily, ‖T‖ ≤ 1`). -/
theorem isBounded_geomEvalFamily : Bornology.IsBounded geomEvalFamily := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
  rintro _ ⟨k, rfl⟩
  rw [geomEvalCLM, norm_smul, norm_evalCLM_c0, mul_one, Real.norm_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) (by norm_num)

/-- Every member of `geomEvalFamily` is positive (`IsPositiveCLM`). -/
theorem isPositiveCLM_mem_geomEvalFamily {T : C₀(ℕ, ℝ) →L[ℝ] ℝ} (hT : T ∈ geomEvalFamily) :
    IsPositiveCLM T := by
  rcases hT with ⟨k, rfl⟩
  rw [isPositiveCLM_iff]
  intro f hf
  rw [geomEvalCLM_apply]
  have hfk : 0 ≤ f k := by simpa using ZeroAtInftyContinuousMap.le_def.mp hf k
  exact mul_nonneg (by positivity) hfk

/-- `geomEvalFamily` is collectively quasi-$\mathrm{c}$-$\sigma$-Levi (`IsCollQuasiCSigmaLevi`). -/
theorem isCollQuasiCSigmaLevi_geomEvalFamily : IsCollQuasiCSigmaLevi geomEvalFamily := by
  rw [isCollQuasiCSigmaLevi_iff]
  intro x hx hx_ball
  have hx_nonneg : ∀ n k : ℕ, 0 ≤ x n k := fun n k ↦ by
    simpa using ZeroAtInftyContinuousMap.le_def.mp (nonneg_of_mem_posUnitBall (hx_ball n)) k
  have hb : ∀ k : ℕ, BddAbove (Set.range fun n : ℕ ↦ x n k) := fun k ↦
    ⟨1, by
      rintro _ ⟨n, rfl⟩
      exact (le_abs_self _).trans ((ZeroAtInftyContinuousMap.norm_coe_le_norm (x n) k).trans
        (norm_le_one_of_mem_posUnitBall (hx_ball n)))⟩
  let s : ℕ → ℝ := fun k ↦ ⨆ n : ℕ, x n k
  have hs_apply : ∀ k : ℕ, s k = ⨆ n : ℕ, x n k := fun _ ↦ rfl
  have hs_le_one : ∀ k : ℕ, s k ≤ 1 := fun k ↦
    ciSup_le fun n ↦ (le_abs_self _).trans
      ((ZeroAtInftyContinuousMap.norm_coe_le_norm (x n) k).trans
        (norm_le_one_of_mem_posUnitBall (hx_ball n)))
  have hx_le_s : ∀ n k : ℕ, x n k ≤ s k := fun n k ↦ le_ciSup (hb k) n
  let term : ℕ → ℕ → ℝ := fun n k ↦ (2⁻¹ : ℝ) ^ (k + 1) * (s k - x n k)
  have hterm_bdd : ∀ n : ℕ, BddAbove (Set.range (term n)) := fun n ↦
    ⟨1, by
      rintro _ ⟨k, rfl⟩
      dsimp only [term]
      have hd1 : s k - x n k ≤ 1 := by linarith [hs_le_one k, hx_nonneg n k]
      exact (mul_le_of_le_one_right (by positivity) hd1).trans
        (pow_le_one₀ (by positivity) (by norm_num))⟩
  let p : ℕ → ℝ := fun n ↦ ⨆ k : ℕ, term n k
  have hp_nonneg : ∀ n : ℕ, 0 ≤ p n := fun n ↦
    (mul_nonneg (by positivity) (sub_nonneg.mpr (hx_le_s n 0))).trans
      (le_ciSup (hterm_bdd n) 0)
  have hp_anti : Antitone p := fun m n hmn ↦
    ciSup_le fun k ↦ (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (ZeroAtInftyContinuousMap.le_def.mp (hx hmn) k) (s k))
      (by positivity)).trans (le_ciSup (hterm_bdd m) k)
  have hp_tend : Tendsto p atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow0 : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpow0 (ε / 2) (half_pos hε)
    have hfin0 : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range N, (s k - x n k)) atTop (𝓝 0) := by
      have hterm0 : ∀ k ∈ Finset.range N,
          Tendsto (fun n : ℕ ↦ s k - x n k) atTop (𝓝 0) := fun k _ ↦ by
        rw [hs_apply k]
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ⨆ n : ℕ, x n k)).sub
            (tendsto_atTop_ciSup
              (fun _ _ h ↦ ZeroAtInftyContinuousMap.le_def.mp (hx h) k) (hb k))
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.range N) hterm0
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hfin0 (ε / 2) (half_pos hε)
    refine ⟨M, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp_nonneg n)]
    have hle : p n ≤ ε / 2 := by
      refine ciSup_le fun k ↦ ?_
      by_cases hkN : k < N
      · have hle_sum : term n k ≤ ∑ j ∈ Finset.range N, (s j - x n j) := by
          calc term n k ≤ 1 * (s k - x n k) :=
                mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num))
                  (sub_nonneg.mpr (hx_le_s n k))
            _ = s k - x n k := one_mul _
            _ ≤ ∑ j ∈ Finset.range N, (s j - x n j) :=
                Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hx_le_s n j))
                  (Finset.mem_range.mpr hkN)
        have hlt := hM n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hx_le_s n j))] at hlt
        exact hle_sum.trans hlt.le
      · have hd1 : s k - x n k ≤ 1 := by linarith [hs_le_one k, hx_nonneg n k]
        have hlt := hN (k + 1) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
        exact (mul_le_of_le_one_right (by positivity) hd1).trans hlt.le
    exact hle.trans_lt (half_lt_self hε)
  classical
  let y : (C₀(ℕ, ℝ) →L[ℝ] ℝ) → ℝ := fun T ↦
    if hT : ∃ k : ℕ, geomEvalCLM k = T then (2⁻¹ : ℝ) ^ (hT.choose + 1) * s hT.choose else 0
  refine ⟨y, p, tendstoDown_of_antitone_tendsto_zero hp_anti hp_nonneg hp_tend, ?_⟩
  rintro _ ⟨k, rfl⟩ n
  have hyk : y (geomEvalCLM k) = (2⁻¹ : ℝ) ^ (k + 1) * s k := by
    have hex : ∃ j : ℕ, geomEvalCLM j = geomEvalCLM k := ⟨k, rfl⟩
    have hdef : y (geomEvalCLM k) = (2⁻¹ : ℝ) ^ (hex.choose + 1) * s hex.choose := by
      simp [y, hex]
    rw [hdef, geomEvalCLM_injective hex.choose_spec]
  rw [hyk, geomEvalCLM_apply, abs_sub_comm, ← mul_sub,
    abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (hx_le_s n k)))]
  exact le_ciSup (hterm_bdd n) k

private lemma summable_half_pow_succ : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) := by
  simp only [pow_succ]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right (2⁻¹ : ℝ)

private lemma summable_geom_mul_c0 (f : C₀(ℕ, ℝ)) :
    Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * f k := by
  refine Summable.of_norm_bounded (summable_half_pow_succ.mul_right ‖f‖) fun k ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (ZeroAtInftyContinuousMap.norm_coe_le_norm f k) (by positivity)

/-- Dominating rank-one geometric-series functional `f ↦ ∑' k, 2^{-(k+1)} f_k` on `C₀(ℕ, ℝ)`. -/
noncomputable def geomSumC0CLM : C₀(ℕ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun f := ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * f k
      map_add' f g := by
        have h : (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * (f + g) k) =
            fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * f k + (2⁻¹ : ℝ) ^ (k + 1) * g k := by
          ext k; simp [mul_add]
        rw [h]
        exact (summable_geom_mul_c0 f).tsum_add (summable_geom_mul_c0 g)
      map_smul' c f := by
        have h : (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * (c • f) k) =
            fun k : ℕ ↦ c * ((2⁻¹ : ℝ) ^ (k + 1) * f k) := by
          ext k; simp [mul_left_comm]
        simp only [RingHom.id_apply, smul_eq_mul, h, tsum_mul_left] }
    1 fun f ↦ by
      rw [one_mul]
      have hnorm : Summable fun k : ℕ ↦ ‖(2⁻¹ : ℝ) ^ (k + 1) * f k‖ :=
        (summable_geom_mul_c0 f).norm
      calc ‖∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * f k‖
          ≤ ∑' k : ℕ, ‖(2⁻¹ : ℝ) ^ (k + 1) * f k‖ := norm_tsum_le_tsum_norm hnorm
        _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * ‖f‖ :=
            hnorm.tsum_le_tsum
              (fun k ↦ by
                rw [norm_mul, Real.norm_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left
                  (ZeroAtInftyContinuousMap.norm_coe_le_norm f k) (by positivity))
              (summable_half_pow_succ.mul_right ‖f‖)
        _ = ‖f‖ := by
            simp only [tsum_mul_right, pow_succ,
              tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)]
            norm_num

@[simp]
theorem geomSumC0CLM_apply (f : C₀(ℕ, ℝ)) :
    geomSumC0CLM f = ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * f k :=
  rfl

/-- `geomEvalFamily` is collectively dominated by `{geomSumC0CLM}`. -/
theorem isCollectivelyDominated_geomEvalFamily :
    IsCollectivelyDominated geomEvalFamily {geomSumC0CLM} := by
  rintro _ ⟨k, rfl⟩
  refine ⟨geomSumC0CLM, rfl, operatorLe_iff.mpr fun f hf ↦ ?_⟩
  rw [geomEvalCLM_apply, geomSumC0CLM_apply]
  refine (summable_geom_mul_c0 f).le_tsum k fun j _ ↦ ?_
  have hfj : 0 ≤ f j := by simpa using ZeroAtInftyContinuousMap.le_def.mp hf j
  exact mul_nonneg (by positivity) hfj

/-- Joint intended-domain non-vacuity witness on the infinite-dimensional Banach lattice
`E = C₀(ℕ, ℝ)` into the Dedekind $\sigma$-complete Banach lattice `F = ℝ`: `geomEvalFamily` is an
infinite, norm-bounded, collectively quasi-$\mathrm{c}$-$\sigma$-Levi (and collectively
quasi-$\sigma$-Levi) family of positive operators dominated by `{geomSumC0CLM}`, simultaneously
inhabiting the hypotheses of the operator-norm $\ell^1$-series closure theorems and the collective
domination theorem. -/
theorem intendedDomain_series_and_domination_witness :
    geomEvalFamily.Infinite ∧
      Bornology.IsBounded geomEvalFamily ∧
      IsCollQuasiCSigmaLevi geomEvalFamily ∧
      IsCollQuasiSigmaLevi geomEvalFamily ∧
      (∀ S ∈ geomEvalFamily, IsPositiveCLM S) ∧
      IsCollectivelyDominated geomEvalFamily {geomSumC0CLM} ∧
      IsCollQuasiSigmaLevi {geomSumC0CLM} ∧
      IsCollQuasiCSigmaLevi
        {R : C₀(ℕ, ℝ) →L[ℝ] ℝ | ∃ (T : ℕ → C₀(ℕ, ℝ) →L[ℝ] ℝ) (α : ℕ → ℝ),
          (∀ i, T i ∈ geomEvalFamily) ∧ Summable (fun i ↦ |α i|) ∧ (∑' i, |α i|) ≤ 1 ∧
            R = ∑' i, α i • T i} := by
  have hsingle : IsCollQuasiSigmaLevi ({geomSumC0CLM} : Set (C₀(ℕ, ℝ) →L[ℝ] ℝ)) := by
    refine isQuasiSigmaLevi_iff_isCollQuasiSigmaLevi_singleton.mp ?_
    exact (isSigmaLevi_of_isFiniteRank LinearMap.IsFiniteRank.of_finite_rng).isQuasiCSigmaLevi
      |>.isQuasiSigmaLevi
  exact ⟨infinite_geomEvalFamily, isBounded_geomEvalFamily,
    isCollQuasiCSigmaLevi_geomEvalFamily,
    isCollQuasiCSigmaLevi_geomEvalFamily.isCollQuasiSigmaLevi,
    fun _ hS ↦ isPositiveCLM_mem_geomEvalFamily hS,
    isCollectivelyDominated_geomEvalFamily,
    hsingle,
    isCollQuasiCSigmaLevi_geomEvalFamily.tsum_smul_le_one isBounded_geomEvalFamily⟩

end IntendedDomainWitnesses

end Papers.arxiv_2408_03686
