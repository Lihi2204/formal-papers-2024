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

public import Papers.arxiv_2408_03686.BanachLatticeSeries
public import Papers.arxiv_2408_03686.SigmaLeviOperators

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2408.03686v1`

This module provides compiling Lean 4 counterexamples on genuine Banach-lattice and vector-lattice
carriers for the two statement discrepancies documented in `README.md#formalization-notes`
(whose sharp repaired theorems are proved in `SigmaLeviOperators.lean` and
`BanachLatticeSeries.lean`):

1. **Section 1, Lemma 1 `ii)` (`\label{prop2}`, lines 146, 152, 164–188)**:
   - *Discontinuous rank-one counterexample on `C₀(ℕ, ℝ) → ℝ`*:
     `discontinuousRankOneC0` extends the coordinate-sum functional sending every basis vector
     `ZeroAtInftyContinuousMap.single k 1` to `1` on the Banach lattice $E = c_0 = C_0(\mathbb{N},
     \mathbb{R})$ into the Banach lattice $F = \mathbb{R}$. It has finite rank (`IsFiniteRank`), yet
     maps `c0PrefixSum n ∈ posUnitBall C₀(ℕ, ℝ)` to `(n : ℝ)`, which is unbounded and therefore not
     sequentially order-Cauchy (`¬ IsQuasiSigmaLeviLM discontinuousRankOneC0` and
     `¬ IsSigmaLeviLM discontinuousRankOneC0`).
   - *Continuous rank-one counterexample into the non-Archimedean vector lattice `ℝ ×ₗ ℝ`*:
     `lexRankOneLM : ℝ →ₗ[ℝ] (ℝ ×ₗ ℝ)` defined by `r ↦ r • toLex (1, 0)` has finite rank and is a
     single scalar functional tensor vector `id ⊗ (1, 0)` from the Banach lattice $E = \mathbb{R}$
     into the real vector lattice $F = \mathbb{R} \times_{\mathrm{lex}} \mathbb{R}$, yet along the
     monotone sequence `x_n = 1 - (n + 1 : ℝ)⁻¹ ∈ posUnitBall ℝ` its image sequence is not
     sequentially order-Cauchy (`¬ IsQuasiSigmaLeviLM lexRankOneLM` and
     `¬ IsSigmaLeviLM lexRankOneLM`).
2. **Section 2, Theorem 1, Part 1 (`\label{elem BL prop}`, lines 335–345)**:
   - On the Banach lattice $E = \mathbb{R}$, `varyingWeightRegulator i n := if n ≤ i then 1 else 0`
     satisfies `‖varyingWeightRegulator i n‖ ≤ 1` and `TendstoDown (varyingWeightRegulator i) 0`
     for every `i : ℕ`, and `varyingWeightSingletonFamily i := {varyingWeightRegulator i}` satisfies
     every hypothesis of Theorem 1, yet the varying-weight $\ell^1$-series set
     `varyingWeightSeriesSet` is neither collectively order-null nor collectively order convergent
     (`not_collOrderNull_varyingWeightSeriesSet`,
     `not_collOrderConvergent_varyingWeightSeriesSet`).

## Main declarations

- `Papers.arxiv_2408_03686.discontinuousRankOneC0`,
  `Papers.arxiv_2408_03686.isFiniteRank_discontinuousRankOneC0`,
  `Papers.arxiv_2408_03686.discontinuousRankOneC0_c0PrefixSum`,
  `Papers.arxiv_2408_03686.not_isQuasiSigmaLeviLM_discontinuousRankOneC0`,
  `Papers.arxiv_2408_03686.not_isSigmaLeviLM_discontinuousRankOneC0`
- `Papers.arxiv_2408_03686.lexRankOneLM`, `Papers.arxiv_2408_03686.isFiniteRank_lexRankOneLM`,
  `Papers.arxiv_2408_03686.not_isQuasiSigmaLeviLM_lexRankOneLM`,
  `Papers.arxiv_2408_03686.not_isSigmaLeviLM_lexRankOneLM`
- `Papers.arxiv_2408_03686.varyingWeightRegulator`,
  `Papers.arxiv_2408_03686.norm_varyingWeightRegulator_le_one`,
  `Papers.arxiv_2408_03686.tendstoDown_varyingWeightRegulator`,
  `Papers.arxiv_2408_03686.varyingWeightSingletonFamily`,
  `Papers.arxiv_2408_03686.varyingWeightSeriesSet`,
  `Papers.arxiv_2408_03686.not_collOrderNull_varyingWeightSeriesSet`,
  `Papers.arxiv_2408_03686.not_collOrderConvergent_varyingWeightSeriesSet`

## Source correspondence

- `main.tex`:
  - Section 1, Lemma `\label{prop2}` `ii)` (`lines 146, 152, 164--188`):
    `Papers.arxiv_2408_03686.not_isSigmaLeviLM_discontinuousRankOneC0`,
    `Papers.arxiv_2408_03686.not_isSigmaLeviLM_lexRankOneLM`.
  - Section 2, Theorem `\label{elem BL prop}` (`lines 335--345`):
    `Papers.arxiv_2408_03686.not_collOrderNull_varyingWeightSeriesSet`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical discussion of both items.
-/

@[expose] public section

namespace Papers.arxiv_2408_03686

open Filter Topology VectorLattice
open scoped Papers.arxiv_2408_03686 ZeroAtInfty

/-! ### Counterexamples for Section 1, Lemma 1 `ii)` -/

section FiniteRankCounterexamples

/-- Algebraic rank-one linear functional on `C₀(ℕ, ℝ)` taking the value `1` on every coordinate
unit vector `ZeroAtInftyContinuousMap.single k 1` (constructed by extending the linearly independent
coordinate basis to a Hamel basis of `C₀(ℕ, ℝ)`). -/
noncomputable def discontinuousRankOneC0 : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ := by
  let S := Submodule.span ℝ
    (Set.range fun k : ℕ ↦ ZeroAtInftyContinuousMap.single k (1 : ℝ))
  let bS : Module.Basis ℕ ℝ S :=
    Module.Basis.span (ZeroAtInftyContinuousMap.linearIndependent_single_one (I := ℕ) (R := ℝ))
  let φS : S →ₗ[ℝ] ℝ := bS.constr ℝ fun _ : ℕ ↦ (1 : ℝ)
  exact φS.exists_extend.choose

/-- `discontinuousRankOneC0` evaluates to `1` on every coordinate unit vector `single k 1`. -/
theorem discontinuousRankOneC0_single_one (k : ℕ) :
    discontinuousRankOneC0 (ZeroAtInftyContinuousMap.single k (1 : ℝ)) = 1 := by
  let S := Submodule.span ℝ
    (Set.range fun j : ℕ ↦ ZeroAtInftyContinuousMap.single j (1 : ℝ))
  let bS : Module.Basis ℕ ℝ S :=
    Module.Basis.span (ZeroAtInftyContinuousMap.linearIndependent_single_one (I := ℕ) (R := ℝ))
  let φS : S →ₗ[ℝ] ℝ := bS.constr ℝ fun _ : ℕ ↦ (1 : ℝ)
  have hext : discontinuousRankOneC0.comp S.subtype = φS :=
    φS.exists_extend.choose_spec
  have hbk : (bS k : C₀(ℕ, ℝ)) = ZeroAtInftyContinuousMap.single k (1 : ℝ) :=
    Module.Basis.coe_span_apply _ k
  have happ := DFunLike.congr_fun hext (bS k)
  simpa only [LinearMap.comp_apply, Submodule.coe_subtype, hbk, φS, Module.Basis.constr_basis]
    using happ

/-- `discontinuousRankOneC0 : C₀(ℕ, ℝ) →ₗ[ℝ] ℝ` has finite rank (`IsFiniteRank`). -/
theorem isFiniteRank_discontinuousRankOneC0 : discontinuousRankOneC0.IsFiniteRank :=
  LinearMap.IsFiniteRank.of_finite_rng

/-- On the `n`-th prefix sum `c0PrefixSum n ∈ posUnitBall C₀(ℕ, ℝ)`, `discontinuousRankOneC0`
evaluates to `(n : ℝ)`. -/
@[simp]
theorem discontinuousRankOneC0_c0PrefixSum (n : ℕ) :
    discontinuousRankOneC0 (c0PrefixSum n) = n := by
  rw [c0PrefixSum_def, map_sum]
  simp [discontinuousRankOneC0_single_one]

/-- `discontinuousRankOneC0` is not even quasi-$\sigma$-Levi (`¬ IsQuasiSigmaLeviLM`). -/
theorem not_isQuasiSigmaLeviLM_discontinuousRankOneC0 :
    ¬ IsQuasiSigmaLeviLM discontinuousRankOneC0 := by
  rw [isQuasiSigmaLeviLM_iff]
  intro h
  have hcauchy := h c0PrefixSum monotone_c0PrefixSum c0PrefixSum_mem_posUnitBall
  obtain ⟨p, _, hbound⟩ := isSeqOrderCauchy_iff.mp hcauchy
  obtain ⟨m, hm⟩ := exists_nat_gt (p 0)
  have hle : |(m : ℝ)| ≤ p 0 := by
    simpa [discontinuousRankOneC0_c0PrefixSum] using hbound 0 m 0 (Nat.zero_le m) le_rfl
  have hm_le : (m : ℝ) ≤ p 0 := (le_abs_self (m : ℝ)).trans hle
  linarith

/-- Discontinuous algebraic rank-one counterexample on Banach lattices `C₀(ℕ, ℝ) → ℝ`:
`discontinuousRankOneC0` has finite rank (`IsFiniteRank`), yet is not $\sigma$-Levi
(`¬ IsSigmaLeviLM`). -/
theorem not_isSigmaLeviLM_discontinuousRankOneC0 :
    ¬ IsSigmaLeviLM discontinuousRankOneC0 := fun h ↦
  not_isQuasiSigmaLeviLM_discontinuousRankOneC0 h.isQuasiCSigmaLeviLM.isQuasiSigmaLeviLM

/-- Rank-one linear operator `ℝ →ₗ[ℝ] (ℝ ×ₗ ℝ)` sending `r ↦ r • toLex (1, 0) = (id ⊗ (1, 0)) r`
from the normed lattice `ℝ` into the non-Archimedean real vector lattice `ℝ ×ₗ ℝ`. -/
def lexRankOneLM : ℝ →ₗ[ℝ] ℝ ×ₗ ℝ :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (toLex (1, 0))

/-- Evaluation formula for `Papers.arxiv_2408_03686.lexRankOneLM`. -/
@[simp]
theorem lexRankOneLM_apply (r : ℝ) : lexRankOneLM r = r • toLex ((1 : ℝ), (0 : ℝ)) :=
  rfl

/-- `lexRankOneLM` has finite rank (`IsFiniteRank`), with range spanned by `toLex (1, 0)`. -/
theorem isFiniteRank_lexRankOneLM : lexRankOneLM.IsFiniteRank := by
  rw [LinearMap.isFiniteRank_iff]
  refine ⟨Submodule.span ℝ {toLex ((1 : ℝ), (0 : ℝ))}, Submodule.fg_span_singleton _, ?_⟩
  rintro _ ⟨r, rfl⟩
  exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))

/-- `lexRankOneLM` is representable as a single continuous dual functional tensor a vector in its
range (`f_0 = ContinuousLinearMap.id ℝ ℝ ∈ ℝ'`, `y_0 = toLex (1, 0) ∈ range lexRankOneLM`), yet is
not quasi-$\sigma$-Levi because `ℝ ×ₗ ℝ` is non-Archimedean. -/
theorem not_isQuasiSigmaLeviLM_lexRankOneLM : ¬ IsQuasiSigmaLeviLM lexRankOneLM := by
  rw [isQuasiSigmaLeviLM_iff]
  intro h
  let x : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 1)⁻¹
  have hx_mono : Monotone x := fun m n hmn ↦ by
    dsimp only [x]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact sub_le_sub_left (inv_anti₀ hm1 hle) 1
  have hx_ball : ∀ n : ℕ, x n ∈ posUnitBall ℝ := fun n ↦ by
    dsimp only [x]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    have hinv_pos : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    refine mem_posUnitBall_iff.mpr ⟨sub_nonneg.mpr hinv_le, ?_⟩
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hinv_le)]
    linarith
  obtain ⟨p, hp_down, hbound⟩ := isSeqOrderCauchy_iff.mp (h x hx_mono hx_ball)
  -- For every `n`, taking `m₁ = 2 * n + 1 ≥ n` and `m₂ = n` forces `(ofLex (p n)).1 > 0`,
  -- hence `toLex (0, 1) ≤ p n` for all `n`, contradicting `p ↓ 0` in `ℝ ×ₗ ℝ`:
  have hpos_le : ∀ n : ℕ, toLex ((0 : ℝ), (1 : ℝ)) ≤ p n := fun n ↦ by
    have hmn : n ≤ 2 * n + 1 := by omega
    have hb := hbound n (2 * n + 1) n hmn le_rfl
    have hdiff : x (2 * n + 1) - x n = ((n : ℝ) + 1)⁻¹ - ((2 * (n : ℝ) + 1) + 1)⁻¹ := by
      dsimp only [x]
      push_cast
      ring
    have hdiff_pos : 0 < x (2 * n + 1) - x n := by
      rw [hdiff, sub_pos]
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlt : (n : ℝ) + 1 < (2 * (n : ℝ) + 1) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact inv_strictAnti₀ hn1 hlt
    have hlex : toLex ((0 : ℝ), (1 : ℝ)) ≤
        |lexRankOneLM (x (2 * n + 1)) - lexRankOneLM (x n)| := by
      rw [← map_sub, lexRankOneLM_apply, VectorLattice.abs_smul, abs_of_pos hdiff_pos]
      have h10_nonneg : (0 : ℝ ×ₗ ℝ) ≤ toLex (1, 0) :=
        Prod.Lex.toLex_le_toLex.mpr (Or.inl zero_lt_one)
      rw [abs_of_nonneg h10_nonneg]
      change toLex ((0 : ℝ), (1 : ℝ)) ≤ toLex ((x (2 * n + 1) - x n) * 1, (x (2 * n + 1) - x n) * 0)
      rw [mul_one, mul_zero, Prod.Lex.toLex_le_toLex]
      exact Or.inl hdiff_pos
    exact hlex.trans hb
  have hcontr : toLex ((0 : ℝ), (1 : ℝ)) ≤ (0 : ℝ ×ₗ ℝ) :=
    hp_down.isGLB.2 (by rintro _ ⟨n, rfl⟩; exact hpos_le n)
  rw [ show (0 : ℝ ×ₗ ℝ) = toLex (0, 0) from rfl, Prod.Lex.toLex_le_toLex] at hcontr
  rcases hcontr with hlt | ⟨_, hle⟩ <;> linarith

/-- Continuous rank-one counterexample into the non-Archimedean vector lattice `ℝ ×ₗ ℝ`:
`lexRankOneLM` has finite rank, yet is not $\sigma$-Levi (`¬ IsSigmaLeviLM`). -/
theorem not_isSigmaLeviLM_lexRankOneLM : ¬ IsSigmaLeviLM lexRankOneLM := fun h ↦
  not_isQuasiSigmaLeviLM_lexRankOneLM h.isQuasiCSigmaLeviLM.isQuasiSigmaLeviLM

end FiniteRankCounterexamples

/-! ### Counterexample for Section 2, Theorem 1, Part 1 -/

section VaryingWeightSeriesCounterexample

/-- The `i`-th indicator-tail regulator `p_{i, n} = 1` for `n ≤ i` and `0` for `n > i` in the
closed unit ball of `E = ℝ`. -/
def varyingWeightRegulator (i n : ℕ) : ℝ :=
  if n ≤ i then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2408_03686.varyingWeightRegulator`. -/
theorem varyingWeightRegulator_def (i n : ℕ) :
    varyingWeightRegulator i n = if n ≤ i then 1 else 0 :=
  rfl

/-- Every term `varyingWeightRegulator i n` lies in the closed unit ball `B_ℝ`
(`‖p_{i, n}‖ ≤ 1`). -/
theorem norm_varyingWeightRegulator_le_one (i n : ℕ) :
    ‖varyingWeightRegulator i n‖ ≤ 1 := by
  rw [varyingWeightRegulator_def]
  split_ifs <;> simp

/-- For each `i : ℕ`, `n ↦ varyingWeightRegulator i n` decreases to `0` in `ℝ` (`p_{i, n} ↓ 0`). -/
theorem tendstoDown_varyingWeightRegulator (i : ℕ) :
    TendstoDown (varyingWeightRegulator i) 0 := by
  refine ⟨fun m n hmn ↦ ?_, ?_, ?_⟩
  · simp only [varyingWeightRegulator_def]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · norm_num
    · exact le_rfl
  · rintro _ ⟨n, rfl⟩
    rw [varyingWeightRegulator_def]
    split_ifs <;> norm_num
  · intro w hw
    have hwi : w ≤ varyingWeightRegulator i (i + 1) := hw ⟨i + 1, rfl⟩
    simpa [varyingWeightRegulator_def] using hwi

/-- Singleton family `A_i := {varyingWeightRegulator i}` in `ℝ^ℕ`. -/
def varyingWeightSingletonFamily (i : ℕ) : Set (ℕ → ℝ) :=
  {varyingWeightRegulator i}

/-- Each `varyingWeightSingletonFamily i` is nonempty and regulated by
`varyingWeightRegulator i`. -/
theorem varyingWeightSingletonFamily_nonempty_and_bounded (i : ℕ) :
    (varyingWeightSingletonFamily i).Nonempty ∧
      ∀ a ∈ varyingWeightSingletonFamily i, ∀ n : ℕ, |a n| ≤ varyingWeightRegulator i n := by
  refine ⟨⟨varyingWeightRegulator i, rfl⟩, fun a ha n ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp ha, varyingWeightRegulator_def]
  split_ifs <;> simp

/-- The varying-weight $\ell^1$-series set
`{(∑' i, α_i • a_{i, n})_n : a_i ∈ A_i, Summable |α|, ∑' i, |α_i| ≤ 1}` associated to
`varyingWeightSingletonFamily` on `E = ℝ`. -/
def varyingWeightSeriesSet : Set (ℕ → ℝ) :=
  {x : ℕ → ℝ | ∃ (a : ℕ → ℕ → ℝ) (α : ℕ → ℝ),
    (∀ i, a i ∈ varyingWeightSingletonFamily i) ∧
      Summable (fun i ↦ |α i|) ∧ (∑' i, |α i|) ≤ 1 ∧
      x = fun n ↦ ∑' i, α i • a i n}

/-- On the Banach lattice `E = ℝ`, `varyingWeightRegulator` and `varyingWeightSingletonFamily`
satisfy `‖varyingWeightRegulator i n‖ ≤ 1`, `TendstoDown (varyingWeightRegulator i) 0`, and
`|a n| ≤ varyingWeightRegulator i n` for all `i, n ∈ ℕ` and `a ∈ varyingWeightSingletonFamily i`,
yet `varyingWeightSeriesSet` is NOT collectively order-null (choosing `α = kroneckerSeq k` produces
`varyingWeightRegulator k ∈ varyingWeightSeriesSet`, whose `k`-th term equals `1`). -/
theorem not_collOrderNull_varyingWeightSeriesSet :
    ¬ CollOrderNull varyingWeightSeriesSet := by
  rw [collOrderNull_iff]
  rintro ⟨q, hq_down, hbound⟩
  have h1_le : ∀ k : ℕ, (1 : ℝ) ≤ q k := fun k ↦ by
    have hmem : varyingWeightRegulator k ∈ varyingWeightSeriesSet := by
      refine ⟨varyingWeightRegulator, kroneckerSeq k, fun _ ↦ rfl, ?_, ?_, ?_⟩
      · refine summable_of_ne_finset_zero (s := {k}) fun i hi ↦ ?_
        rw [Finset.mem_singleton] at hi
        simp [kroneckerSeq_of_ne hi]
      · rw [tsum_eq_single k]
        · simp
        · intro i hi
          simp [kroneckerSeq_of_ne hi]
      · ext n
        symm
        rw [tsum_eq_single k]
        · simp
        · intro i hi
          simp [kroneckerSeq_of_ne hi]
    have hqk := hbound (varyingWeightRegulator k) hmem k
    simpa [varyingWeightRegulator_def] using hqk
  have h10 : (1 : ℝ) ≤ 0 := hq_down.isGLB.2 (by rintro _ ⟨k, rfl⟩; exact h1_le k)
  linarith

/-- `varyingWeightSeriesSet` is not even collectively order convergent in `ℝ^ℕ`. -/
theorem not_collOrderConvergent_varyingWeightSeriesSet :
    ¬ CollOrderConvergent varyingWeightSeriesSet := by
  rintro ⟨c, hc⟩
  refine not_collOrderNull_varyingWeightSeriesSet (hc.congr_on fun x hx ↦ ?_)
  rcases hx with ⟨a, α, ha, hα_sum, hα_le, rfl⟩
  have ha_eq : a = varyingWeightRegulator := by
    ext i n
    exact congrFun (Set.mem_singleton_iff.mp (ha i)) n
  subst ha_eq
  have hfixed := collOrderNull_tsum_fixed_weights
    norm_varyingWeightRegulator_le_one tendstoDown_varyingWeightRegulator
    (fun i b hb n ↦ (varyingWeightSingletonFamily_nonempty_and_bounded i).2 b hb n) hα_sum
  have hmem_fixed : (fun n ↦ ∑' i, α i • varyingWeightRegulator i n) ∈
      {y : ℕ → ℝ | ∃ b : ℕ → ℕ → ℝ,
        (∀ i, b i ∈ varyingWeightSingletonFamily i) ∧
          y = fun n ↦ ∑' i, α i • b i n} :=
    ⟨varyingWeightRegulator, fun _ ↦ rfl, rfl⟩
  exact (hc.seqOrderConverges ⟨varyingWeightRegulator, α, fun _ ↦ rfl, hα_sum,
    hα_le, rfl⟩).unique (hfixed.seqOrderConverges hmem_fixed)

end VaryingWeightSeriesCounterexample

end Papers.arxiv_2408_03686
