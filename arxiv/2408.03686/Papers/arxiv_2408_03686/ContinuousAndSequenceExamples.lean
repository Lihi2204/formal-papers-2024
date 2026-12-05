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

public import Papers.arxiv_2408_03686.CollectiveSigmaLevi
public import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

/-!
# Properness, Non-Closedness, and Domination Counterexamples on Function and Sequence Lattices

This module formalizes Examples 1, 2, and 3 of Emelyanov's paper *On collectively $\sigma$-Levi
sets of operators* (`arXiv:2408.03686`):

1. **Example 1 (`\label{quasi KB yet not KB}`, lines 115–140)** — properness of both inclusions in
   $\mathrm{L}^\sigma_{\mathrm{Levi}}(E, F) \subseteq \mathrm{L}^\sigma_{\mathrm{qcLevi}}(E, F)
   \subseteq \mathrm{L}^\sigma_{\mathrm{qLevi}}(E, F)$:
   - *First inclusion on $E = C([0, 1], \mathbb{R}) \oplus L^1([0, 1])$*:
     `continuousToL1ProdCLM` ($(\phi, \psi) \mapsto (0, \phi)$) is positive and
     `IsQuasiCSigmaLevi` (via `MeasureTheory.Lp.isKBSpace` and
     `seqOrderConverges_of_monotone_tendsto`), yet along the piecewise-linear ramp sequence
     `rampProdSeq` its images converge in norm and sequentially in order to
     `(0, halfIndicatorL1) ∉ range continuousToL1ProdCLM`, proving
     `¬ IsSigmaLevi continuousToL1ProdCLM`.
   - *Second inclusion on $c = \mathrm{ConvergentSeq}\ \mathbb{R}$*:
     Every increasing sequence in `(B_c)_+` is sequentially order-Cauchy
     (`isSeqOrderCauchy_of_monotone_posUnitBall_convergentSeq`), so `id : c →L[ℝ] c` satisfies
     `IsQuasiSigmaLevi`, whereas the odd-coordinate partial sums `cOddCumSum` do not sequentially
     order-converge in `c`, proving
     `¬ IsQuasiCSigmaLevi (ContinuousLinearMap.id ℝ (ConvergentSeq ℝ))`.
2. **Example 2 (`\label{Example1 c_0}`, lines 208–244)** — properness among positive compact
   operators and non-closedness of $\mathrm{L}^\sigma_{\mathrm{Levi}}(c, c_0)$:
   - For any $\alpha \in C_0(\mathbb{N}, \mathbb{R})$, define `diagCToC0 α : c →L[ℝ] C₀(ℕ, ℝ)` and
     its finite-rank truncations `diagTruncCToC0 α i`.
   - Prove `Tendsto (diagTruncCToC0 α) atTop (𝓝 (diagCToC0 α))`, `IsSigmaLevi (diagTruncCToC0 α i)`,
     and `IsCompactOperator (diagCToC0 α)`.
   - When `∀ n, 0 < α n`, prove `IsPositiveCLM (diagCToC0 α)`, `IsQuasiCSigmaLevi (diagCToC0 α)`,
     and `¬ IsSigmaLevi (diagCToC0 α)` (via `cEvenPrefixSum`), together with weak compactness
     (`(diagCToC0 α).IsWeaklyCompact`) into `C₀(ℕ, ℝ)` (which has order-continuous norm by
     `ZeroAtInftyContinuousMap.hasOrderContinuousNorm_nat`, refuting `[AlEG2022, Prop. 3.5]`) and
     non-closedness `¬ IsClosed {T : c →L[ℝ] C₀(ℕ, ℝ) | IsSigmaLevi T}` in the operator norm.
3. **Example 3 (`\label{domination for sigma Levi fails}`, lines 603–615)** — failure of
   domination for $\sigma$-Levi operators on $c$:
   - Define the geometric weight sequence `geomC0 ∈ C₀(ℕ, ℝ)` (`geomC0 n = 2^{-(n+1)} > 0`), the
     geometric diagonal operator `geomDiagCLM : c →L[ℝ] c`, and the rank-one dominating operator
     `geomRankOneCLM : c →L[ℝ] c`.
   - Prove `0 ≤ geomDiagCLM ≤ geomRankOneCLM` (`IsPositiveCLM geomDiagCLM`,
     `OperatorLe geomDiagCLM geomRankOneCLM`), `IsSigmaLevi geomRankOneCLM` (via finite rank), and
     `¬ IsSigmaLevi geomDiagCLM`.

## Main declarations

- `Papers.arxiv_2408_03686.isPositiveCLM_continuousToL1ProdCLM`,
  `Papers.arxiv_2408_03686.isQuasiCSigmaLevi_continuousToL1ProdCLM`,
  `Papers.arxiv_2408_03686.rampMap`, `Papers.arxiv_2408_03686.rampProdSeq`,
  `Papers.arxiv_2408_03686.halfIndicatorL1`,
  `Papers.arxiv_2408_03686.seqOrderConverges_continuousToL1ProdCLM_rampProdSeq`,
  `Papers.arxiv_2408_03686.not_isSigmaLevi_continuousToL1ProdCLM`,
  `Papers.arxiv_2408_03686.exists_isPositiveCLM_isQuasiCSigmaLevi_not_isSigmaLevi`
- `Papers.arxiv_2408_03686.isSeqOrderCauchy_of_monotone_posUnitBall_convergentSeq`,
  `Papers.arxiv_2408_03686.isQuasiSigmaLevi_id_convergentSeq`,
  `Papers.arxiv_2408_03686.not_seqOrderConverges_cOddCumSum`,
  `Papers.arxiv_2408_03686.not_isQuasiCSigmaLevi_id_convergentSeq`,
  `Papers.arxiv_2408_03686.exists_isQuasiSigmaLevi_not_isQuasiCSigmaLevi`
- `Papers.arxiv_2408_03686.diagCToC0`, `Papers.arxiv_2408_03686.diagTruncCToC0`,
  `Papers.arxiv_2408_03686.tendsto_diagTruncCToC0`,
  `Papers.arxiv_2408_03686.isSigmaLevi_diagTruncCToC0`,
  `Papers.arxiv_2408_03686.isCompactOperator_diagCToC0`,
  `Papers.arxiv_2408_03686.isQuasiCSigmaLevi_diagCToC0`,
  `Papers.arxiv_2408_03686.not_isSigmaLevi_diagCToC0`,
  `Papers.arxiv_2408_03686.exists_isWeaklyCompact_hasOrderContinuousNorm_not_isSigmaLevi`,
  `Papers.arxiv_2408_03686.not_isClosed_setOf_isSigmaLevi_c_to_c0`
- `Papers.arxiv_2408_03686.geomC0`, `Papers.arxiv_2408_03686.geomDiagCLM`,
  `Papers.arxiv_2408_03686.geomRankOneCLM`, `Papers.arxiv_2408_03686.isPositiveCLM_geomDiagCLM`,
  `Papers.arxiv_2408_03686.operatorLe_geomDiagCLM_geomRankOneCLM`,
  `Papers.arxiv_2408_03686.isSigmaLevi_geomRankOneCLM`,
  `Papers.arxiv_2408_03686.not_isSigmaLevi_geomDiagCLM`,
  `Papers.arxiv_2408_03686.exists_operatorLe_isSigmaLevi_not_isSigmaLevi`

## Source correspondence

- `main.tex`:
  - Section 1, Example `\label{quasi KB yet not KB}` (`lines 115--140`):
    `Papers.arxiv_2408_03686.isQuasiCSigmaLevi_continuousToL1ProdCLM`,
    `Papers.arxiv_2408_03686.seqOrderConverges_continuousToL1ProdCLM_rampProdSeq`,
    `Papers.arxiv_2408_03686.not_isSigmaLevi_continuousToL1ProdCLM`,
    `Papers.arxiv_2408_03686.isQuasiSigmaLevi_id_convergentSeq`,
    `Papers.arxiv_2408_03686.not_isQuasiCSigmaLevi_id_convergentSeq`.
  - Section 1, Example `\label{Example1 c_0}` (`lines 208--244`):
    `Papers.arxiv_2408_03686.diagCToC0`, `Papers.arxiv_2408_03686.diagTruncCToC0`,
    `Papers.arxiv_2408_03686.isCompactOperator_diagCToC0`,
    `Papers.arxiv_2408_03686.isQuasiCSigmaLevi_diagCToC0`,
    `Papers.arxiv_2408_03686.not_isSigmaLevi_diagCToC0`,
    `Papers.arxiv_2408_03686.exists_isWeaklyCompact_hasOrderContinuousNorm_not_isSigmaLevi`,
    `Papers.arxiv_2408_03686.tendsto_diagTruncCToC0`,
    `Papers.arxiv_2408_03686.isSigmaLevi_diagTruncCToC0`,
    `Papers.arxiv_2408_03686.not_isClosed_setOf_isSigmaLevi_c_to_c0`.
  - Section 3, Example `\label{domination for sigma Levi fails}` (`lines 603--615`):
    `Papers.arxiv_2408_03686.geomDiagCLM`, `Papers.arxiv_2408_03686.geomRankOneCLM`,
    `Papers.arxiv_2408_03686.isPositiveCLM_geomDiagCLM`,
    `Papers.arxiv_2408_03686.operatorLe_geomDiagCLM_geomRankOneCLM`,
    `Papers.arxiv_2408_03686.isSigmaLevi_geomRankOneCLM`,
    `Papers.arxiv_2408_03686.not_isSigmaLevi_geomDiagCLM`,
    `Papers.arxiv_2408_03686.exists_operatorLe_isSigmaLevi_not_isSigmaLevi`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_03686

open Filter MeasureTheory SequenceSpace Set Topology VectorLattice
open scoped Papers.arxiv_2408_03686 ENNReal ZeroAtInfty unitInterval

/-! ### Example 1(a): $T(\phi, \psi) = (0, \phi)$ on $C([0, 1], \mathbb{R}) \oplus L^1([0, 1])$ -/

section ContinuousPlusL1Example

/-- `continuousToL1ProdCLM` is a positive continuous linear operator on `ContinuousPlusL1`. -/
theorem isPositiveCLM_continuousToL1ProdCLM : IsPositiveCLM continuousToL1ProdCLM :=
  fun p hp ↦ ⟨le_rfl, isPositive_toL1UnitInterval p.1 hp.1⟩

/-- `continuousToL1ProdCLM` is quasi-$\mathrm{c}$-$\sigma$-Levi (`IsQuasiCSigmaLevi`). -/
theorem isQuasiCSigmaLevi_continuousToL1ProdCLM : IsQuasiCSigmaLevi continuousToL1ProdCLM := by
  rw [isQuasiCSigmaLevi_iff]
  intro x hx hx_ball
  have hmono₁ : Monotone (fun n : ℕ ↦ toL1UnitInterval (x n).1) := fun m n hmn ↦ by
    have hdiff : 0 ≤ (x n).1 - (x m).1 := sub_nonneg.mpr (hx hmn).1
    simpa only [map_sub, sub_nonneg] using isPositive_toL1UnitInterval _ hdiff
  have hbdd₁ : Bornology.IsBounded (Set.range fun n : ℕ ↦ toL1UnitInterval (x n).1) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hxn := mem_posUnitBall_iff.mp (hx_ball n)
    exact (norm_toL1UnitInterval_le (x n).1).trans
      ((le_max_left ‖(x n).1‖ ‖(x n).2‖).trans hxn.2)
  have : IsKBSpace (Lp ℝ 1 (volume : Measure unitInterval)) :=
    MeasureTheory.Lp.isKBSpace ENNReal.one_ne_top
  obtain ⟨g, hg⟩ := tendsto_of_monotone_norm_bdd_of_isKBSpace hmono₁ hbdd₁
  have hmono_prod : Monotone (fun n : ℕ ↦ continuousToL1ProdCLM (x n)) := fun m n hmn ↦
    ⟨le_rfl, hmono₁ hmn⟩
  have htend_prod : Tendsto (fun n : ℕ ↦ continuousToL1ProdCLM (x n)) atTop (𝓝 (0, g)) := by
    have heq : (fun n : ℕ ↦ continuousToL1ProdCLM (x n)) =
        fun n : ℕ ↦ ((0 : C(unitInterval, ℝ)), toL1UnitInterval (x n).1) := rfl
    rw [heq]
    exact tendsto_const_nhds.prodMk_nhds hg
  exact ⟨(0, g), seqOrderConverges_of_monotone_tendsto hmono_prod htend_prod⟩

private noncomputable def halfUnit : unitInterval :=
  ⟨1 / 2, by norm_num, by norm_num⟩

private lemma coe_halfUnit : (halfUnit : ℝ) = 1 / 2 :=
  rfl

/-- Piecewise-linear continuous function $\phi_{n+1} \in C([0, 1], \mathbb{R})$ equal to $1$ on
$[0, \frac{1}{2} - \frac{1}{2^{n+1}}]$, equal to $0$ on $[\frac{1}{2}, 1]$, and affine-linear on
$[\frac{1}{2} - \frac{1}{2^{n+1}}, \frac{1}{2}]$. -/
noncomputable def rampMap (n : ℕ) : C(unitInterval, ℝ) where
  toFun t := min 1 (max 0 ((2 : ℝ) ^ (n + 1) * (1 / 2 - (t : ℝ))))
  continuous_toFun := by fun_prop

@[simp]
theorem rampMap_apply (n : ℕ) (t : unitInterval) :
    rampMap n t = min 1 (max 0 ((2 : ℝ) ^ (n + 1) * (1 / 2 - (t : ℝ)))) :=
  rfl

private lemma rampMap_apply_nonneg (n : ℕ) (t : unitInterval) : 0 ≤ rampMap n t :=
  le_min zero_le_one (le_max_left 0 _)

private lemma rampMap_le_one (n : ℕ) (t : unitInterval) : rampMap n t ≤ 1 :=
  min_le_left 1 _

private lemma norm_rampMap_le_one (n : ℕ) : ‖rampMap n‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ ?_
  rw [Real.norm_of_nonneg (rampMap_apply_nonneg n t)]
  exact rampMap_le_one n t

private lemma rampMap_eq_zero_of_ge_half {n : ℕ} {t : unitInterval} (ht : (1 / 2 : ℝ) ≤ t) :
    rampMap n t = 0 := by
  rw [rampMap_apply]
  have hle : (2 : ℝ) ^ (n + 1) * (1 / 2 - (t : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
  rw [max_eq_left hle, min_eq_right zero_le_one]

private lemma rampMap_eq_one_of_le {n : ℕ} {t : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 2 - (1 / 2 : ℝ) ^ (n + 1)) :
    rampMap n t = 1 := by
  rw [rampMap_apply]
  have hdiff : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 - (t : ℝ) := le_sub_comm.mp ht
  have hge1 : 1 ≤ (2 : ℝ) ^ (n + 1) * (1 / 2 - (t : ℝ)) := by
    calc (1 : ℝ) = (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) := by
          rw [one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
      _ ≤ (2 : ℝ) ^ (n + 1) * (1 / 2 - (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
  rw [max_eq_right (zero_le_one.trans hge1), min_eq_left hge1]

private lemma monotone_rampMap : Monotone rampMap := by
  intro m n hmn t
  change rampMap m t ≤ rampMap n t
  rw [rampMap_apply, rampMap_apply]
  rcases le_or_gt (1 / 2 : ℝ) (t : ℝ) with ht | ht
  · have hm0 : (2 : ℝ) ^ (m + 1) * (1 / 2 - (t : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
    have hn0 : (2 : ℝ) ^ (n + 1) * (1 / 2 - (t : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr ht)
    rw [max_eq_left hm0, max_eq_left hn0]
  · have hpow : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hmn 1)
    have hmul : (2 : ℝ) ^ (m + 1) * (1 / 2 - (t : ℝ)) ≤
        (2 : ℝ) ^ (n + 1) * (1 / 2 - (t : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow (sub_nonneg.mpr ht.le)
    exact min_le_min_left 1 (max_le_max_left 0 hmul)

/-- The test sequence $f_n = (\phi_{n+1}, 0)$ in `ContinuousPlusL1`. -/
noncomputable def rampProdSeq (n : ℕ) : ContinuousPlusL1 :=
  (rampMap n, 0)

@[simp]
theorem rampProdSeq_apply (n : ℕ) : rampProdSeq n = (rampMap n, 0) :=
  rfl

/-- `rampProdSeq` is monotone in `ContinuousPlusL1`. -/
theorem monotone_rampProdSeq : Monotone rampProdSeq :=
  fun _ _ hmn ↦ ⟨monotone_rampMap hmn, le_rfl⟩

/-- Every term `rampProdSeq n` lies in `posUnitBall ContinuousPlusL1`. -/
theorem rampProdSeq_mem_posUnitBall (n : ℕ) : rampProdSeq n ∈ posUnitBall ContinuousPlusL1 := by
  refine mem_posUnitBall_iff.mpr ⟨⟨fun t ↦ rampMap_apply_nonneg n t, le_rfl⟩, ?_⟩
  change max ‖rampMap n‖ ‖(0 : Lp ℝ 1 (volume : Measure unitInterval))‖ ≤ 1
  rw [norm_zero]
  exact max_le (norm_rampMap_le_one n) zero_le_one

private noncomputable def halfIndicatorFn : unitInterval → ℝ :=
  Set.indicator (Set.Iic halfUnit) (fun _ ↦ (1 : ℝ))

/-- The indicator function $\mathbf{1}_{[0, 1/2]} \in L^1([0, 1])$. -/
noncomputable def halfIndicatorL1 : Lp ℝ 1 (volume : Measure unitInterval) :=
  (MemLp.indicator
    (s := Set.Iic (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))
    (measurableSet_Iic (α := unitInterval)).nullMeasurableSet
    (memLp_const (1 : ℝ))).toLp _

/-- `halfIndicatorL1` agrees almost everywhere with $\mathbf{1}_{[0, 1/2]}$. -/
theorem coeFn_halfIndicatorL1 :
    (halfIndicatorL1 : unitInterval → ℝ) =ᵐ[volume]
      Set.indicator (Set.Iic (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))
        (fun _ ↦ (1 : ℝ)) :=
  MemLp.coeFn_toLp _

private noncomputable def rampLeftEndpoint (n : ℕ) : unitInterval :=
  ⟨1 / 2 - (1 / 2 : ℝ) ^ (n + 1),
    by
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)
      linarith,
    by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (n + 1)]⟩

private lemma rampLeftEndpoint_le_halfUnit (n : ℕ) : rampLeftEndpoint n ≤ halfUnit :=
  Subtype.mk_le_mk.mpr (sub_le_self (1 / 2) (by positivity))

private lemma norm_rampMap_sub_halfIndicatorFn_le (n : ℕ) (t : unitInterval) :
    ‖rampMap n t - halfIndicatorFn t‖ ≤
      Set.indicator (Set.Icc (rampLeftEndpoint n) halfUnit) (fun _ ↦ (1 : ℝ)) t := by
  by_cases ht_half : t ≤ halfUnit
  · have h_ind : halfIndicatorFn t = 1 := Set.indicator_of_mem (Set.mem_Iic.mpr ht_half) _
    by_cases ht_left : rampLeftEndpoint n ≤ t
    · have hmem : t ∈ Set.Icc (rampLeftEndpoint n) halfUnit := ⟨ht_left, ht_half⟩
      rw [h_ind, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (rampMap_le_one n t))]
      linarith [rampMap_apply_nonneg n t]
    · have hnotMem : t ∉ Set.Icc (rampLeftEndpoint n) halfUnit := fun h ↦ ht_left h.1
      have hle_sub : (t : ℝ) ≤ 1 / 2 - (1 / 2 : ℝ) ^ (n + 1) := (not_le.mp ht_left).le
      rw [h_ind, rampMap_eq_one_of_le hle_sub, sub_self, norm_zero,
        Set.indicator_of_notMem hnotMem]
  · have hgt : (1 / 2 : ℝ) ≤ t := (not_le.mp ht_half).le
    have hnotMem : t ∉ Set.Icc (rampLeftEndpoint n) halfUnit := fun h ↦ ht_half h.2
    have h_ind0 : halfIndicatorFn t = 0 :=
      Set.indicator_of_notMem (Set.mem_Iic.not.mpr ht_half) _
    rw [Set.indicator_of_notMem hnotMem, h_ind0, rampMap_eq_zero_of_ge_half hgt, sub_self,
      norm_zero]

private lemma dist_toL1UnitInterval_rampMap_halfIndicatorL1_le (n : ℕ) :
    dist (toL1UnitInterval (rampMap n)) halfIndicatorL1 ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  let indFn : unitInterval → ℝ :=
    Set.indicator (Set.Icc (rampLeftEndpoint n) halfUnit) (fun _ ↦ (1 : ℝ))
  have hind_int : Integrable indFn (volume : Measure unitInterval) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hae_le : ∀ᵐ t ∂(volume : Measure unitInterval),
      ‖(toL1UnitInterval (rampMap n) - halfIndicatorL1) t‖ ≤ indFn t := by
    filter_upwards [Lp.coeFn_sub (toL1UnitInterval (rampMap n)) halfIndicatorL1,
      coeFn_toL1UnitInterval (rampMap n), coeFn_halfIndicatorL1] with t hsub hφ hg
    rw [hsub, Pi.sub_apply, hφ, hg]
    exact norm_rampMap_sub_halfIndicatorFn_le n t
  have hint_le : ∫ t, ‖(toL1UnitInterval (rampMap n) - halfIndicatorL1) t‖ ∂volume ≤
      ∫ t, indFn t ∂volume :=
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hind_int hae_le
  have hint_eq : ∫ t, indFn t ∂volume = (1 / 2 : ℝ) ^ (n + 1) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
      unitInterval.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (rampLeftEndpoint_le_halfUnit n)),
      smul_eq_mul, mul_one]
    change 1 / 2 - (1 / 2 - (1 / 2 : ℝ) ^ (n + 1)) = (1 / 2 : ℝ) ^ (n + 1)
    ring
  exact hint_le.trans_eq hint_eq

/-- `continuousToL1ProdCLM (rampProdSeq n)` converges in norm to `(0, halfIndicatorL1)`. -/
theorem tendsto_continuousToL1ProdCLM_rampProdSeq :
    Tendsto (fun n ↦ continuousToL1ProdCLM (rampProdSeq n)) atTop (𝓝 (0, halfIndicatorL1)) := by
  refine tendsto_const_nhds.prodMk_nhds ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) dist_toL1UnitInterval_rampMap_halfIndicatorL1_le ?_
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

/-- `continuousToL1ProdCLM (rampProdSeq n)` sequentially order-converges in `ContinuousPlusL1` to
`(0, halfIndicatorL1)`. -/
theorem seqOrderConverges_continuousToL1ProdCLM_rampProdSeq :
    SeqOrderConverges (fun n ↦ continuousToL1ProdCLM (rampProdSeq n)) (0, halfIndicatorL1) := by
  have hmono : Monotone (fun n ↦ continuousToL1ProdCLM (rampProdSeq n)) := fun m n hmn ↦ by
    have hpos := isPositiveCLM_iff.mp isPositiveCLM_continuousToL1ProdCLM
      (sub_nonneg.mpr (monotone_rampProdSeq hmn))
    rwa [map_sub, sub_nonneg] at hpos
  exact seqOrderConverges_of_monotone_tendsto hmono tendsto_continuousToL1ProdCLM_rampProdSeq

private lemma exists_mem_Ioo_ae_eq {φ : C(unitInterval, ℝ)}
    (hφ : (φ : unitInterval → ℝ) =ᵐ[volume] halfIndicatorFn)
    {a b : unitInterval} (hab : (a : ℝ) < b) :
    ∃ t ∈ Set.Ioo a b, φ t = halfIndicatorFn t := by
  by_contra hnone
  push Not at hnone
  have hsub : Set.Ioo a b ⊆ {t : unitInterval | φ t ≠ halfIndicatorFn t} := fun t ht ↦ hnone t ht
  have hvol : volume (Set.Ioo a b) = 0 := measure_mono_null hsub hφ
  rw [unitInterval.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
  linarith

/-- `(0, halfIndicatorL1)` is not in the range of `continuousToL1ProdCLM`. -/
theorem continuousToL1ProdCLM_ne_zero_halfIndicatorL1 (f : ContinuousPlusL1) :
    continuousToL1ProdCLM f ≠ (0, halfIndicatorL1) := by
  intro h
  have h1 : toL1UnitInterval f.1 = halfIndicatorL1 := (Prod.ext_iff.mp h).2
  have hae : (f.1 : unitInterval → ℝ) =ᵐ[volume] halfIndicatorFn :=
    (coeFn_toL1UnitInterval f.1).symm.trans (h1 ▸ coeFn_halfIndicatorL1)
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (f.1.continuous.continuousAt (x := halfUnit)) (1 / 2) (by norm_num)
  let r : ℝ := min (1 / 4) (δ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
  have hr_le : r ≤ 1 / 4 := min_le_left _ _
  have hr_lt : r < δ := (min_le_right (1 / 4) (δ / 2)).trans_lt (half_lt_self hδ)
  let a : unitInterval := ⟨1 / 2 - r, by linarith, by linarith⟩
  let b : unitInterval := ⟨1 / 2 + r, by linarith, by linarith⟩
  obtain ⟨t₁, ht₁, ht₁_eq⟩ := exists_mem_Ioo_ae_eq hae (a := a) (b := halfUnit) (by
    change 1 / 2 - r < 1 / 2; linarith)
  obtain ⟨t₂, ht₂, ht₂_eq⟩ := exists_mem_Ioo_ae_eq hae (a := halfUnit) (b := b) (by
    change 1 / 2 < 1 / 2 + r; linarith)
  have ht₁_val : f.1 t₁ = 1 :=
    ht₁_eq.trans (Set.indicator_of_mem (Set.mem_Iic.mpr ht₁.2.le) _)
  have ht₂_val : f.1 t₂ = 0 :=
    ht₂_eq.trans (Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr ht₂.1)) _)
  have hd₁ : dist t₁ halfUnit < δ := by
    have hlo : (1 / 2 : ℝ) - r < (t₁ : ℝ) := ht₁.1
    have hhi : (t₁ : ℝ) < 1 / 2 := ht₁.2
    rw [Subtype.dist_eq, Real.dist_eq, coe_halfUnit, abs_of_neg (by linarith)]
    linarith
  have hd₂ : dist t₂ halfUnit < δ := by
    have hlo : (1 / 2 : ℝ) < (t₂ : ℝ) := ht₂.1
    have hhi : (t₂ : ℝ) < 1 / 2 + r := ht₂.2
    rw [Subtype.dist_eq, Real.dist_eq, coe_halfUnit, abs_of_pos (by linarith)]
    linarith
  have hc₁ : |1 - f.1 halfUnit| < 1 / 2 := by
    simpa only [Real.dist_eq, ht₁_val] using hcont hd₁
  have hc₂ : |0 - f.1 halfUnit| < 1 / 2 := by
    simpa only [Real.dist_eq, ht₂_val] using hcont hd₂
  rw [abs_lt] at hc₁ hc₂
  linarith

/-- `continuousToL1ProdCLM` is not $\sigma$-Levi (`¬ IsSigmaLevi`). -/
theorem not_isSigmaLevi_continuousToL1ProdCLM : ¬ IsSigmaLevi continuousToL1ProdCLM := by
  rw [isSigmaLevi_iff]
  intro h
  obtain ⟨f, hf⟩ := h rampProdSeq monotone_rampProdSeq rampProdSeq_mem_posUnitBall
  exact continuousToL1ProdCLM_ne_zero_halfIndicatorL1 f
    (hf.unique seqOrderConverges_continuousToL1ProdCLM_rampProdSeq)

/-- Properness of $\mathrm{L}^\sigma_{\mathrm{Levi}}(E) \subseteq
\mathrm{L}^\sigma_{\mathrm{qcLevi}}(E)$ on $E = C([0, 1], \mathbb{R}) \oplus L^1([0, 1])$. -/
theorem exists_isPositiveCLM_isQuasiCSigmaLevi_not_isSigmaLevi :
    ∃ T : ContinuousPlusL1 →L[ℝ] ContinuousPlusL1,
      IsPositiveCLM T ∧ IsQuasiCSigmaLevi T ∧ ¬ IsSigmaLevi T :=
  ⟨continuousToL1ProdCLM, isPositiveCLM_continuousToL1ProdCLM,
    isQuasiCSigmaLevi_continuousToL1ProdCLM, not_isSigmaLevi_continuousToL1ProdCLM⟩

end ContinuousPlusL1Example

/-! ### Example 1(b): Identity Operator on `ConvergentSeq ℝ` -/

section ConvergentSeqIdExample

/-- Every monotone sequence in the positive unit ball of `ConvergentSeq ℝ` is sequentially
order-Cauchy in `ConvergentSeq ℝ`. -/
theorem isSeqOrderCauchy_of_monotone_posUnitBall_convergentSeq
    {x : ℕ → ConvergentSeq ℝ} (hx : Monotone x)
    (hx_ball : ∀ n, x n ∈ posUnitBall (ConvergentSeq ℝ)) :
    IsSeqOrderCauchy x := by
  have hb_coord : ∀ k : ℕ, BddAbove (Set.range fun m : ℕ ↦ (x m).1 k) := fun k ↦
    ⟨1, by
      rintro _ ⟨m, rfl⟩
      exact (convergentSeq_le_iff.mp (le_cConstOne_of_mem_posUnitBall (hx_ball m)) k).trans_eq
        (cConstOne_apply ℝ k)⟩
  let s : ℕ → ℝ := fun k ↦ ⨆ m : ℕ, (x m).1 k
  have hs_le_one : ∀ k : ℕ, s k ≤ 1 := fun k ↦
    ciSup_le fun m ↦
      (convergentSeq_le_iff.mp (le_cConstOne_of_mem_posUnitBall (hx_ball m)) k).trans_eq
        (cConstOne_apply ℝ k)
  have hx_le_s : ∀ m k : ℕ, (x m).1 k ≤ s k := fun m k ↦ le_ciSup (hb_coord k) m
  let pf : ℕ → ℕ → ℝ := fun n k ↦ if k < n then s k - (x n).1 k else 1 - (x n).1 k
  have hpf_mem_lp : ∀ n : ℕ, Memℓp (pf n) ∞ := fun n ↦ by
    rw [memℓp_infty_iff]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only [pf]
    have hx1 : (x n).1 k ≤ 1 :=
      (convergentSeq_le_iff.mp (le_cConstOne_of_mem_posUnitBall (hx_ball n)) k).trans_eq
        (cConstOne_apply ℝ k)
    have hx0 : 0 ≤ (x n).1 k :=
      convergentSeq_nonneg_iff.mp (nonneg_of_mem_posUnitBall (hx_ball n)) k
    split_ifs with hk
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr (hx_le_s n k))]
      linarith [hs_le_one k]
    · rw [Real.norm_of_nonneg (sub_nonneg.mpr hx1)]
      linarith
  have hpf_mem_c : ∀ n : ℕ,
      (⟨pf n, hpf_mem_lp n⟩ : lp (fun _ : ℕ ↦ ℝ) ∞) ∈ ConvergentSeq ℝ := fun n ↦ by
    rw [mem_convergentSeq_iff, memConvergentSeq_def]
    refine ⟨1 - cLimCLM ℝ (x n), ?_⟩
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cLimCLM ℝ (x n))).congr' ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    change (1 : ℝ) - (x n).1 k = pf n k
    simp [pf, Nat.not_lt.mpr hk]
  let p : ℕ → ConvergentSeq ℝ := fun n ↦ ⟨⟨pf n, hpf_mem_lp n⟩, hpf_mem_c n⟩
  have hp_anti : Antitone p := by
    refine antitone_nat_of_succ_le fun n ↦ convergentSeq_le_iff.mpr fun k ↦ ?_
    change pf (n + 1) k ≤ pf n k
    dsimp only [pf]
    have hmono_k : (x n).1 k ≤ (x (n + 1)).1 k :=
      convergentSeq_le_iff.mp (hx (Nat.le_succ n)) k
    by_cases hk : k < n
    · have hk1 : k < n + 1 := Nat.lt_succ_of_lt hk
      simp only [hk, hk1, ↓reduceIte]
      linarith
    · by_cases hkn : k = n
      · subst hkn
        simp only [Nat.lt_succ_self k, Nat.lt_irrefl k, ↓reduceIte]
        linarith [hs_le_one k]
      · have hk1 : ¬ k < n + 1 := by omega
        simp only [hk, hk1, ↓reduceIte]
        linarith
  have hp_nonneg : ∀ n : ℕ, 0 ≤ p n := fun n ↦
    convergentSeq_nonneg_iff.mpr fun k ↦ by
      change 0 ≤ pf n k
      dsimp only [pf]
      split_ifs
      · exact sub_nonneg.mpr (hx_le_s n k)
      · have hx1 : (x n).1 k ≤ 1 :=
          (convergentSeq_le_iff.mp (le_cConstOne_of_mem_posUnitBall (hx_ball n)) k).trans_eq
            (cConstOne_apply ℝ k)
        exact sub_nonneg.mpr hx1
  have hp_glb : IsGLB (Set.range p) 0 := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact hp_nonneg n, fun w hw ↦ ?_⟩
    refine convergentSeq_le_iff.mpr fun k ↦ ?_
    change w.1 k ≤ 0
    have hwk : ∀ n : ℕ, w.1 k ≤ s k - (x (n + k + 1)).1 k := fun n ↦ by
      have hle := convergentSeq_le_iff.mp (hw ⟨n + k + 1, rfl⟩) k
      have hklt : k < n + k + 1 := by omega
      simpa [p, pf, hklt] using hle
    have htend_x : Tendsto (fun m : ℕ ↦ (x m).1 k) atTop (𝓝 (s k)) :=
      tendsto_atTop_ciSup (fun m₁ m₂ hm ↦ convergentSeq_le_iff.mp (hx hm) k) (hb_coord k)
    have htend_shift : Tendsto (fun n : ℕ ↦ s k - (x (n + k + 1)).1 k) atTop (𝓝 0) := by
      have hsh : Tendsto (fun n : ℕ ↦ (x (n + (k + 1))).1 k) atTop (𝓝 (s k)) :=
        htend_x.comp (tendsto_add_atTop_nat (k + 1))
      simpa only [sub_self, Nat.add_assoc] using (tendsto_const_nhds (x := s k)).sub hsh
    exact ge_of_tendsto' htend_shift hwk
  refine isSeqOrderCauchy_iff.mpr ⟨p, ⟨hp_anti, hp_glb⟩, fun n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  refine convergentSeq_le_iff.mpr fun k ↦ ?_
  rw [convergentSeq_abs_apply]
  change |(x m₁).1 k - (x m₂).1 k| ≤ pf n k
  have h1 : (x n).1 k ≤ (x m₁).1 k := convergentSeq_le_iff.mp (hx hm₁) k
  have h2 : (x n).1 k ≤ (x m₂).1 k := convergentSeq_le_iff.mp (hx hm₂) k
  have hs1 : (x m₁).1 k ≤ s k := hx_le_s m₁ k
  have hs2 : (x m₂).1 k ≤ s k := hx_le_s m₂ k
  have habs_le : |(x m₁).1 k - (x m₂).1 k| ≤ s k - (x n).1 k := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  dsimp only [pf]
  split_ifs
  · exact habs_le
  · exact habs_le.trans (sub_le_sub_right (hs_le_one k) _)

/-- The identity operator $I_c$ on `ConvergentSeq ℝ` is quasi-$\sigma$-Levi (`IsQuasiSigmaLevi`). -/
theorem isQuasiSigmaLevi_id_convergentSeq :
    IsQuasiSigmaLevi (ContinuousLinearMap.id ℝ (ConvergentSeq ℝ)) := by
  rw [isQuasiSigmaLevi_iff]
  intro x hx hx_ball
  exact isSeqOrderCauchy_of_monotone_posUnitBall_convergentSeq hx hx_ball

/-- The odd-coordinate cumulative sum sequence `cOddCumSum` does not sequentially order-converge to
any element `y` of `ConvergentSeq ℝ`. -/
theorem not_seqOrderConverges_cOddCumSum (y : ConvergentSeq ℝ) :
    ¬ SeqOrderConverges cOddCumSum y := by
  intro hy
  obtain ⟨p, hp_down, hbound⟩ := seqOrderConverges_iff.mp hy
  have hp_coord_zero : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (p n).1 k) atTop (𝓝 0) := fun k ↦ by
    have hanti_k : Antitone (fun n : ℕ ↦ (p n).1 k) :=
      fun m n hmn ↦ convergentSeq_le_iff.mp (hp_down.antitone hmn) k
    have hb_k : BddBelow (Set.range fun n : ℕ ↦ (p n).1 k) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact convergentSeq_nonneg_iff.mp (hp_down.nonneg n) k⟩
    let r : ℝ := ⨅ n : ℕ, (p n).1 k
    have hr_le : ∀ n : ℕ, r • cSingle ℝ k 1 ≤ p n := fun n ↦ by
      refine convergentSeq_le_iff.mpr fun m ↦ ?_
      change r * (cSingle ℝ k 1).1 m ≤ (p n).1 m
      rw [cSingle_apply]
      split_ifs with hmk
      · subst hmk
        rw [mul_one]
        exact ciInf_le hb_k n
      · rw [mul_zero]
        exact convergentSeq_nonneg_iff.mp (hp_down.nonneg n) m
    have hr_nonpos : r ≤ 0 := by
      have hglb := hp_down.isGLB.2 (by rintro _ ⟨n, rfl⟩; exact hr_le n)
      have hk := convergentSeq_le_iff.mp hglb k
      simpa [cSingle_apply] using hk
    have hr_nonneg : 0 ≤ r :=
      le_ciInf fun n ↦ convergentSeq_nonneg_iff.mp (hp_down.nonneg n) k
    have hr0 : r = 0 := le_antisymm hr_nonpos hr_nonneg
    exact hr0 ▸ tendsto_atTop_ciInf hanti_k hb_k
  have hy_coord : ∀ k : ℕ, Tendsto (fun n : ℕ ↦ (cOddCumSum n).1 k) atTop (𝓝 (y.1 k)) := fun k ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hp_coord_zero k)
    rw [Real.norm_eq_abs]
    have hle := convergentSeq_le_iff.mp (hbound n) k
    rwa [convergentSeq_abs_apply] at hle
  have hy_even : ∀ j : ℕ, y.1 (2 * j) = 0 := fun j ↦ by
    have h1 := hy_coord (2 * j)
    simp only [cOddCumSum_apply_even] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hy_odd : ∀ j : ℕ, y.1 (2 * j + 1) = 1 := fun j ↦ by
    have h1 := hy_coord (2 * j + 1)
    have hconst : Tendsto (fun n : ℕ ↦ (cOddCumSum n).1 (2 * j + 1)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop j] with n hn
      simp [cOddCumSum_apply_odd, hn]
    exact tendsto_nhds_unique h1 hconst
  linarith [eq_of_even_odd_apply hy_even hy_odd]

/-- The identity operator $I_c$ on `ConvergentSeq ℝ` is not quasi-$\mathrm{c}$-$\sigma$-Levi
(`¬ IsQuasiCSigmaLevi`). -/
theorem not_isQuasiCSigmaLevi_id_convergentSeq :
    ¬ IsQuasiCSigmaLevi (ContinuousLinearMap.id ℝ (ConvergentSeq ℝ)) := by
  rw [isQuasiCSigmaLevi_iff]
  rintro h
  obtain ⟨y, hy⟩ := h cOddCumSum monotone_cOddCumSum cOddCumSum_mem_posUnitBall
  exact not_seqOrderConverges_cOddCumSum y hy

/-- Properness of $\mathrm{L}^\sigma_{\mathrm{qcLevi}}(c) \subseteq
\mathrm{L}^\sigma_{\mathrm{qLevi}}(c)$ on $c = \mathrm{ConvergentSeq}\ \mathbb{R}$. -/
theorem exists_isQuasiSigmaLevi_not_isQuasiCSigmaLevi :
    ∃ T : ConvergentSeq ℝ →L[ℝ] ConvergentSeq ℝ,
      IsQuasiSigmaLevi T ∧ ¬ IsQuasiCSigmaLevi T :=
  ⟨ContinuousLinearMap.id ℝ (ConvergentSeq ℝ),
    isQuasiSigmaLevi_id_convergentSeq, not_isQuasiCSigmaLevi_id_convergentSeq⟩

end ConvergentSeqIdExample

/-! ### Example 2: Diagonal Operators $c \to_L c_0$, Compactness, and Non-Closedness -/

section DiagonalCToC0Example

/-- Coordinate evaluation functional `x ↦ x.1 n` on `ConvergentSeq ℝ`. -/
noncomputable def cCoordCLM (n : ℕ) : ConvergentSeq ℝ →L[ℝ] ℝ :=
  (cSchauderBasis ℝ).coord (n + 1) + cLimCLM ℝ

@[simp]
theorem cCoordCLM_apply (n : ℕ) (x : ConvergentSeq ℝ) : cCoordCLM n x = x.1 n := by
  simp [cCoordCLM, cSchauderBasis_coord_succ]

/-- Diagonal multiplication operator `diagCToC0 α : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ)` sending
`(a_n)_n` to `(α_n a_n)_n` for any null weight sequence `α : C₀(ℕ, ℝ)`. -/
noncomputable def diagCToC0 (α : C₀(ℕ, ℝ)) : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ) :=
  LinearMap.mkContinuous
    { toFun x := ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ α n * x.1 n) <| by
        rw [Nat.cofinite_eq_atTop]
        have hα0 : Tendsto α atTop (𝓝 0) := by
          simpa only [Nat.cofinite_eq_atTop] using α.tendsto_cofinite
        simpa only [zero_mul] using hα0.mul (tendsto_cLimCLM ℝ x)
      map_add' x y := by
        ext n
        simp [mul_add]
      map_smul' c x := by
        ext n
        simp [mul_left_comm] }
    ‖α‖ fun x ↦ by
      refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun n ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.coe_mkOfDiscrete,
        norm_mul]
      exact mul_le_mul (ZeroAtInftyContinuousMap.norm_coe_le_norm α n)
        (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 n) (norm_nonneg _) (norm_nonneg _)

/-- Coordinate evaluation of `Papers.arxiv_2408_03686.diagCToC0`. -/
@[simp]
theorem diagCToC0_apply (α : C₀(ℕ, ℝ)) (x : ConvergentSeq ℝ) (n : ℕ) :
    diagCToC0 α x n = α n * x.1 n := by
  simp [diagCToC0]

/-- Finite-rank coordinate truncation `diagTruncCToC0 α i : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ)` sending
`x` to `∑ n < i, (α n * x_n) • single n 1`. -/
noncomputable def diagTruncCToC0 (α : C₀(ℕ, ℝ)) (i : ℕ) : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ) :=
  ∑ n ∈ Finset.range i,
    (α n • cCoordCLM n).smulRight (ZeroAtInftyContinuousMap.single n (1 : ℝ))

private lemma diagTruncCToC0_eq_sum (α : C₀(ℕ, ℝ)) (i : ℕ) (x : ConvergentSeq ℝ) :
    diagTruncCToC0 α i x =
      ∑ n ∈ Finset.range i, (α n * x.1 n) • ZeroAtInftyContinuousMap.single n (1 : ℝ) := by
  rw [diagTruncCToC0]
  have hmap := map_sum (ContinuousLinearMap.apply ℝ C₀(ℕ, ℝ) x)
    (fun n : ℕ ↦ (α n • cCoordCLM n).smulRight (ZeroAtInftyContinuousMap.single n (1 : ℝ)))
    (Finset.range i)
  simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    cCoordCLM_apply, smul_eq_mul] using hmap

/-- Coordinate evaluation of `diagTruncCToC0 α i`. -/
@[simp]
theorem diagTruncCToC0_apply (α : C₀(ℕ, ℝ)) (i : ℕ) (x : ConvergentSeq ℝ) (k : ℕ) :
    diagTruncCToC0 α i x k = if k < i then α k * x.1 k else 0 := by
  have hsum : (∑ n ∈ Finset.range i,
      (α n * x.1 n) • ZeroAtInftyContinuousMap.single n (1 : ℝ)) =
      ∑ n ∈ Finset.range i, ZeroAtInftyContinuousMap.single n (α n * x.1 n) :=
    Finset.sum_congr rfl fun n _ ↦ ZeroAtInftyContinuousMap.smul_single_one n _
  rw [diagTruncCToC0_eq_sum, hsum, ZeroAtInftyContinuousMap.sum_single_apply]
  simp only [Finset.mem_range]

/-- Each truncation `diagTruncCToC0 α i` has finite rank (`IsFiniteRank`). -/
theorem isFiniteRank_diagTruncCToC0 (α : C₀(ℕ, ℝ)) (i : ℕ) :
    (diagTruncCToC0 α i : ConvergentSeq ℝ →ₗ[ℝ] C₀(ℕ, ℝ)).IsFiniteRank := by
  let S : Set C₀(ℕ, ℝ) :=
    (fun n : ℕ ↦ ZeroAtInftyContinuousMap.single n (1 : ℝ)) '' (Finset.range i : Set ℕ)
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ S) :=
    FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet (Finset.range i)).image _)
  refine LinearMap.isFiniteRank_iff.mpr
    ⟨Submodule.span ℝ S, Module.Finite.iff_fg.mp hfin, ?_⟩
  rintro _ ⟨x, rfl⟩
  change diagTruncCToC0 α i x ∈ Submodule.span ℝ S
  rw [diagTruncCToC0_eq_sum]
  exact Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨n, Finset.mem_coe.mpr hn, rfl⟩)

/-- Every truncation `diagTruncCToC0 α i` has finitely generated range (`HasFiniteRange`). -/
theorem hasFiniteRange_diagTruncCToC0 (α : C₀(ℕ, ℝ)) (i : ℕ) :
    (diagTruncCToC0 α i : ConvergentSeq ℝ →ₗ[ℝ] C₀(ℕ, ℝ)).HasFiniteRange :=
  (isFiniteRank_diagTruncCToC0 α i).hasFiniteRange

/-- Every truncation `diagTruncCToC0 α i` is a $\sigma$-Levi operator. -/
theorem isSigmaLevi_diagTruncCToC0 (α : C₀(ℕ, ℝ)) (i : ℕ) :
    IsSigmaLevi (diagTruncCToC0 α i) :=
  isSigmaLevi_of_isFiniteRank (isFiniteRank_diagTruncCToC0 α i)

/-- `diagTruncCToC0 α i` converges in the operator norm to `diagCToC0 α` as `i → ∞`. -/
theorem tendsto_diagTruncCToC0 (α : C₀(ℕ, ℝ)) :
    Tendsto (diagTruncCToC0 α) atTop (𝓝 (diagCToC0 α)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hα0 : Tendsto α atTop (𝓝 0) := by
    simpa only [Nat.cofinite_eq_atTop] using α.tendsto_cofinite
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hα0 (ε / 2) (half_pos hε)
  refine ⟨N, fun i hi ↦ ?_⟩
  rw [dist_eq_norm]
  have hop : ‖diagTruncCToC0 α i - diagCToC0 α‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_
    refine (ZeroAtInftyContinuousMap.norm_le (mul_nonneg (half_pos hε).le (norm_nonneg x))).mpr
      fun k ↦ ?_
    simp only [sub_apply, diagTruncCToC0_apply, diagCToC0_apply]
    split_ifs with hki
    · simp only [sub_self, norm_zero]
      exact mul_nonneg (half_pos hε).le (norm_nonneg x)
    · rw [zero_sub, norm_neg, norm_mul]
      have hαk : ‖α k‖ ≤ ε / 2 := by
        have hkN : N ≤ k := hi.trans (Nat.not_lt.mp hki)
        have hlt := hN k hkN
        rw [dist_zero_right] at hlt
        exact hlt.le
      exact mul_le_mul hαk (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k)
        (norm_nonneg _) (half_pos hε).le
  exact hop.trans_lt (half_lt_self hε)

/-- For every `α : C₀(ℕ, ℝ)`, `diagCToC0 α` is a compact operator (`IsCompactOperator`). -/
theorem isCompactOperator_diagCToC0 (α : C₀(ℕ, ℝ)) : IsCompactOperator (diagCToC0 α) :=
  isCompactOperator_of_tendsto (tendsto_diagTruncCToC0 α)
    (Eventually.of_forall fun i ↦ (hasFiniteRange_diagTruncCToC0 α i).isCompactOperator)

/-- For every `α : C₀(ℕ, ℝ)`, `diagCToC0 α` is weakly compact (`IsWeaklyCompact`). -/
theorem isWeaklyCompact_diagCToC0 (α : C₀(ℕ, ℝ)) : (diagCToC0 α).IsWeaklyCompact :=
  (isCompactOperator_diagCToC0 α).isWeaklyCompact

/-- If `0 ≤ α`, then `diagCToC0 α` is a positive operator (`IsPositiveCLM`). -/
theorem isPositiveCLM_diagCToC0 {α : C₀(ℕ, ℝ)} (hα : 0 ≤ α) :
    IsPositiveCLM (diagCToC0 α) := by
  rw [isPositiveCLM_iff]
  intro x hx
  refine ZeroAtInftyContinuousMap.le_def.mpr fun n ↦ ?_
  simp only [FunLike.coe_zero, Pi.zero_apply, diagCToC0_apply]
  exact mul_nonneg (ZeroAtInftyContinuousMap.le_def.mp hα n)
    (convergentSeq_nonneg_iff.mp hx n)

/-- If `0 ≤ α`, then `diagCToC0 α` is quasi-$\mathrm{c}$-$\sigma$-Levi (`IsQuasiCSigmaLevi`). -/
theorem isQuasiCSigmaLevi_diagCToC0 {α : C₀(ℕ, ℝ)} (hα : 0 ≤ α) :
    IsQuasiCSigmaLevi (diagCToC0 α) :=
  isQuasiCSigmaLevi_of_isCompactOperator_of_nonneg
    (isCompactOperator_diagCToC0 α) (isPositiveCLM_iff.mp (isPositiveCLM_diagCToC0 hα))

/-- Even-coordinate mask `(n ↦ if n % 2 = 0 then α n else 0)` in `C₀(ℕ, ℝ)`. -/
noncomputable def evenMaskC0 (α : C₀(ℕ, ℝ)) : C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ if n % 2 = 0 then α n else 0) <| by
    rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
    have hα0 : Tendsto (fun n ↦ ‖α n‖) atTop (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero, ← Nat.cofinite_eq_atTop]
      exact α.tendsto_cofinite
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hα0
    split_ifs <;> simp

@[simp]
theorem evenMaskC0_apply (α : C₀(ℕ, ℝ)) (n : ℕ) :
    evenMaskC0 α n = if n % 2 = 0 then α n else 0 := by
  simp [evenMaskC0]

/-- `diagCToC0 α (cEvenPrefixSum n)` converges in norm in `C₀(ℕ, ℝ)` to `evenMaskC0 α`. -/
theorem tendsto_diagCToC0_cEvenPrefixSum (α : C₀(ℕ, ℝ)) :
    Tendsto (fun n ↦ diagCToC0 α (cEvenPrefixSum n)) atTop (𝓝 (evenMaskC0 α)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hα0 : Tendsto α atTop (𝓝 0) := by
    simpa only [Nat.cofinite_eq_atTop] using α.tendsto_cofinite
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hα0 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖diagCToC0 α (cEvenPrefixSum n) - evenMaskC0 α‖ ≤ ε / 2 := by
    refine (ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun j ↦ ?_
    simp only [FunLike.coe_sub, Pi.sub_apply, diagCToC0_apply,
      cEvenPrefixSum_apply, evenMaskC0_apply]
    by_cases hmod : j % 2 = 0
    · by_cases hj : j / 2 < n
      · simp [hmod, hj, (half_pos hε).le]
      · simp only [hmod, hj, and_false, ↓reduceIte, mul_zero, zero_sub, norm_neg]
        have hjN : N ≤ j := by omega
        have hlt := hN j hjN
        rw [dist_zero_right] at hlt
        exact hlt.le
    · simp [hmod, (half_pos hε).le]
  exact hle.trans_lt (half_lt_self hε)

/-- When `0 ≤ α`, `diagCToC0 α (cEvenPrefixSum n)` sequentially order-converges in `C₀(ℕ, ℝ)` to
`evenMaskC0 α`. -/
theorem seqOrderConverges_diagCToC0_cEvenPrefixSum {α : C₀(ℕ, ℝ)} (hα : 0 ≤ α) :
    SeqOrderConverges (fun n ↦ diagCToC0 α (cEvenPrefixSum n)) (evenMaskC0 α) := by
  have hmono : Monotone (fun n ↦ diagCToC0 α (cEvenPrefixSum n)) := fun m n hmn ↦ by
    have hpos := isPositiveCLM_iff.mp (isPositiveCLM_diagCToC0 hα)
      (sub_nonneg.mpr (monotone_cEvenPrefixSum hmn))
    rwa [map_sub, sub_nonneg] at hpos
  exact seqOrderConverges_of_monotone_tendsto hmono (tendsto_diagCToC0_cEvenPrefixSum α)

/-- When `∀ n, α n ≠ 0`, `evenMaskC0 α` is not in the range of `diagCToC0 α`. -/
theorem evenMaskC0_notMem_range_diagCToC0 {α : C₀(ℕ, ℝ)} (hα : ∀ n, α n ≠ 0) :
    evenMaskC0 α ∉ Set.range (diagCToC0 α) := by
  rintro ⟨x, hx⟩
  have heven : ∀ k : ℕ, x.1 (2 * k) = 1 := fun k ↦ by
    have hk := DFunLike.congr_fun hx (2 * k)
    simp only [diagCToC0_apply, evenMaskC0_apply, Nat.mul_mod_right, ↓reduceIte] at hk
    exact mul_left_cancel₀ (hα (2 * k)) (by simpa only [mul_one] using hk)
  have hodd : ∀ k : ℕ, x.1 (2 * k + 1) = 0 := fun k ↦ by
    have hk := DFunLike.congr_fun hx (2 * k + 1)
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [diagCToC0_apply, evenMaskC0_apply, hmod, ↓reduceIte] at hk
    exact (mul_eq_zero.mp hk).resolve_left (hα (2 * k + 1))
  linarith [eq_of_even_odd_apply heven hodd]

/-- For every null sequence `α : C₀(ℕ, ℝ)` with strictly positive coordinates (`∀ n, 0 < α n`),
`diagCToC0 α` is a positive compact quasi-$\mathrm{c}$-$\sigma$-Levi operator that is NOT
$\sigma$-Levi. -/
theorem not_isSigmaLevi_diagCToC0 {α : C₀(ℕ, ℝ)} (hα : ∀ n, 0 < α n) :
    ¬ IsSigmaLevi (diagCToC0 α) := by
  have hα_nonneg : 0 ≤ α := ZeroAtInftyContinuousMap.le_def.mpr fun n ↦ (hα n).le
  rw [isSigmaLevi_iff]
  intro h
  obtain ⟨x, hx⟩ := h cEvenPrefixSum monotone_cEvenPrefixSum cEvenPrefixSum_mem_posUnitBall
  exact evenMaskC0_notMem_range_diagCToC0 (fun n ↦ (hα n).ne')
    ⟨x, hx.unique (seqOrderConverges_diagCToC0_cEvenPrefixSum hα_nonneg)⟩

/-- Geometric null sequence `n ↦ 2^{-(n+1)}` in `C₀(ℕ, ℝ)`. -/
noncomputable def geomC0 : C₀(ℕ, ℝ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun n ↦ (2⁻¹ : ℝ) ^ (n + 1)) <| by
    rw [Nat.cofinite_eq_atTop]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)

@[simp]
theorem geomC0_apply (n : ℕ) : geomC0 n = (2⁻¹ : ℝ) ^ (n + 1) := by
  simp [geomC0]

/-- Every coordinate of `geomC0` is strictly positive. -/
theorem geomC0_pos (n : ℕ) : 0 < geomC0 n := by
  rw [geomC0_apply]
  positivity

/-- Separating witness showing that a positive compact (hence weakly compact) operator into a
Banach lattice with order-continuous norm need not be $\sigma$-Levi: `C₀(ℕ, ℝ)` has
order-continuous norm (`HasOrderContinuousNorm C₀(ℕ, ℝ)`), and `diagCToC0 geomC0` is a positive
compact (and weakly compact) operator `c →L[ℝ] C₀(ℕ, ℝ)` that is quasi-$\mathrm{c}$-$\sigma$-Levi
yet not $\sigma$-Levi. -/
theorem exists_isWeaklyCompact_hasOrderContinuousNorm_not_isSigmaLevi :
    HasOrderContinuousNorm C₀(ℕ, ℝ) ∧
      ∃ S : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ),
        IsPositiveCLM S ∧ IsCompactOperator S ∧ S.IsWeaklyCompact ∧
          IsQuasiCSigmaLevi S ∧ ¬ IsSigmaLevi S := by
  have hgeom_nonneg : 0 ≤ geomC0 := ZeroAtInftyContinuousMap.le_def.mpr fun n ↦ (geomC0_pos n).le
  exact ⟨ZeroAtInftyContinuousMap.hasOrderContinuousNorm_nat, diagCToC0 geomC0,
    isPositiveCLM_diagCToC0 hgeom_nonneg, isCompactOperator_diagCToC0 geomC0,
    isWeaklyCompact_diagCToC0 geomC0, isQuasiCSigmaLevi_diagCToC0 hgeom_nonneg,
    not_isSigmaLevi_diagCToC0 geomC0_pos⟩

/-- The set `{T : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ) | IsSigmaLevi T}` of $\sigma$-Levi operators from
$c$ to $c_0$ is NOT closed in the operator norm topology. -/
theorem not_isClosed_setOf_isSigmaLevi_c_to_c0 :
    ¬ IsClosed {T : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ) | IsSigmaLevi T} := by
  intro hclosed
  have hmem : diagCToC0 geomC0 ∈ {T : ConvergentSeq ℝ →L[ℝ] C₀(ℕ, ℝ) | IsSigmaLevi T} :=
    hclosed.mem_of_tendsto (tendsto_diagTruncCToC0 geomC0)
      (Eventually.of_forall fun i ↦ isSigmaLevi_diagTruncCToC0 geomC0 i)
  exact not_isSigmaLevi_diagCToC0 geomC0_pos hmem

end DiagonalCToC0Example

/-! ### Example 3: Failure of Domination for $\sigma$-Levi Operators on $c$ -/

section DominationFailureExample

/-- The geometric diagonal operator $S : c \to_L c$ defined by $(S a)_n = 2^{-(n+1)} a_n$. -/
noncomputable def geomDiagCLM : ConvergentSeq ℝ →L[ℝ] ConvergentSeq ℝ :=
  (c0ToConvergentSeqLI ℝ).toContinuousLinearMap.comp (diagCToC0 geomC0)

@[simp]
theorem geomDiagCLM_apply (x : ConvergentSeq ℝ) (n : ℕ) :
    (geomDiagCLM x).1 n = (2⁻¹ : ℝ) ^ (n + 1) * x.1 n := by
  simp [geomDiagCLM]

private lemma summable_half_pow_succ : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) := by
  simp only [pow_succ]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_right (2⁻¹ : ℝ)

private lemma summable_geom_mul_convergentSeq (x : ConvergentSeq ℝ) :
    Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * x.1 k := by
  refine Summable.of_norm_bounded (summable_half_pow_succ.mul_right ‖x‖) fun k ↦ ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k) (by positivity)

/-- The geometric-series continuous linear functional $x \mapsto \sum_{k=0}^\infty 2^{-(k+1)} x_k$
on `ConvergentSeq ℝ`. -/
noncomputable def geomSumCLM : ConvergentSeq ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun x := ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * x.1 k
      map_add' x y := by
        have h : (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * (x + y).1 k) =
            fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * x.1 k + (2⁻¹ : ℝ) ^ (k + 1) * y.1 k := by
          ext k
          change (2⁻¹ : ℝ) ^ (k + 1) * (x.1 k + y.1 k) = _
          ring
        rw [h]
        exact (summable_geom_mul_convergentSeq x).tsum_add (summable_geom_mul_convergentSeq y)
      map_smul' c x := by
        have h : (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1) * (c • x).1 k) =
            fun k : ℕ ↦ c * ((2⁻¹ : ℝ) ^ (k + 1) * x.1 k) := by
          ext k
          change (2⁻¹ : ℝ) ^ (k + 1) * (c * x.1 k) = _
          ring
        simp only [RingHom.id_apply, smul_eq_mul, h, tsum_mul_left] }
    1 fun x ↦ by
      rw [one_mul]
      have hnorm_sum : Summable fun k : ℕ ↦ ‖(2⁻¹ : ℝ) ^ (k + 1) * x.1 k‖ :=
        (summable_geom_mul_convergentSeq x).norm
      calc ‖∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * x.1 k‖
          ≤ ∑' k : ℕ, ‖(2⁻¹ : ℝ) ^ (k + 1) * x.1 k‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * ‖x‖ :=
            hnorm_sum.tsum_le_tsum
              (fun k ↦ by
                rw [norm_mul, Real.norm_of_nonneg (by positivity)]
                exact mul_le_mul_of_nonneg_left
                  (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k) (by positivity))
              (summable_half_pow_succ.mul_right ‖x‖)
        _ = ‖x‖ := by
            simp only [tsum_mul_right, pow_succ,
              tsum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)]
            norm_num

@[simp]
theorem geomSumCLM_apply (x : ConvergentSeq ℝ) :
    geomSumCLM x = ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * x.1 k :=
  rfl

/-- The rank-one dominating operator $T : c \to_L c$ defined by
$T(a) = \left(\sum_{k=0}^\infty 2^{-(k+1)} a_k\right) \mathbf{1}$. -/
noncomputable def geomRankOneCLM : ConvergentSeq ℝ →L[ℝ] ConvergentSeq ℝ :=
  geomSumCLM.smulRight (cConstOne ℝ)

@[simp]
theorem geomRankOneCLM_apply (x : ConvergentSeq ℝ) (n : ℕ) :
    (geomRankOneCLM x).1 n = ∑' k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) * x.1 k := by
  simp [geomRankOneCLM]

/-- `geomDiagCLM` is a positive operator on `ConvergentSeq ℝ` (`0 ≤ S`). -/
theorem isPositiveCLM_geomDiagCLM : IsPositiveCLM geomDiagCLM := by
  rw [isPositiveCLM_iff]
  intro x hx
  refine convergentSeq_nonneg_iff.mpr fun n ↦ ?_
  rw [geomDiagCLM_apply]
  exact mul_nonneg (by positivity) (convergentSeq_nonneg_iff.mp hx n)

/-- `geomDiagCLM` is dominated by `geomRankOneCLM` on `ConvergentSeq ℝ` (`S ≤ T`). -/
theorem operatorLe_geomDiagCLM_geomRankOneCLM : OperatorLe geomDiagCLM geomRankOneCLM := by
  rw [operatorLe_iff]
  intro x hx
  refine convergentSeq_le_iff.mpr fun n ↦ ?_
  rw [geomDiagCLM_apply, geomRankOneCLM_apply]
  exact (summable_geom_mul_convergentSeq x).le_tsum n fun k _ ↦
    mul_nonneg (by positivity) (convergentSeq_nonneg_iff.mp hx k)

/-- `geomRankOneCLM` has finite rank (`IsFiniteRank`). -/
theorem isFiniteRank_geomRankOneCLM :
    (geomRankOneCLM : ConvergentSeq ℝ →ₗ[ℝ] ConvergentSeq ℝ).IsFiniteRank := by
  rw [LinearMap.isFiniteRank_iff]
  refine ⟨Submodule.span ℝ ({cConstOne ℝ} : Set (ConvergentSeq ℝ)),
    Submodule.fg_span_singleton _, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact Submodule.smul_mem _ (geomSumCLM x) (Submodule.subset_span (Set.mem_singleton _))

/-- `geomRankOneCLM` is a $\sigma$-Levi operator on `ConvergentSeq ℝ`. -/
theorem isSigmaLevi_geomRankOneCLM : IsSigmaLevi geomRankOneCLM :=
  isSigmaLevi_of_isFiniteRank isFiniteRank_geomRankOneCLM

/-- `geomDiagCLM` is NOT a $\sigma$-Levi operator on `ConvergentSeq ℝ`. -/
theorem not_isSigmaLevi_geomDiagCLM : ¬ IsSigmaLevi geomDiagCLM := by
  rw [isSigmaLevi_iff]
  intro h
  obtain ⟨x, hx⟩ := h cEvenPrefixSum monotone_cEvenPrefixSum cEvenPrefixSum_mem_posUnitBall
  let y : ConvergentSeq ℝ := c0ToConvergentSeqLI ℝ (evenMaskC0 geomC0)
  have htend : Tendsto (fun n ↦ geomDiagCLM (cEvenPrefixSum n)) atTop (𝓝 y) :=
    ((c0ToConvergentSeqLI ℝ).continuous.tendsto _).comp
      (tendsto_diagCToC0_cEvenPrefixSum geomC0)
  have hmono : Monotone (fun n ↦ geomDiagCLM (cEvenPrefixSum n)) := fun m n hmn ↦ by
    have hpos := isPositiveCLM_iff.mp isPositiveCLM_geomDiagCLM
      (sub_nonneg.mpr (monotone_cEvenPrefixSum hmn))
    rwa [map_sub, sub_nonneg] at hpos
  have hy_order : SeqOrderConverges (fun n ↦ geomDiagCLM (cEvenPrefixSum n)) y :=
    seqOrderConverges_of_monotone_tendsto hmono htend
  have hxy : geomDiagCLM x = y := hx.unique hy_order
  have hrange : evenMaskC0 geomC0 ∈ Set.range (diagCToC0 geomC0) := by
    refine ⟨x, ?_⟩
    ext n
    simpa [geomDiagCLM, y] using congrArg (fun z : ConvergentSeq ℝ ↦ z.1 n) hxy
  exact evenMaskC0_notMem_range_diagCToC0 (fun n ↦ (geomC0_pos n).ne') hrange

/-- Domination fails for $\sigma$-Levi operators on $c = \mathrm{ConvergentSeq}\ \mathbb{R}$:
there exist operators `S, T : c →L[ℝ] c` with `0 ≤ S ≤ T` such that `T` has rank one and is
$\sigma$-Levi, while `S` is not $\sigma$-Levi. -/
theorem exists_operatorLe_isSigmaLevi_not_isSigmaLevi :
    ∃ S T : ConvergentSeq ℝ →L[ℝ] ConvergentSeq ℝ,
      IsPositiveCLM S ∧ OperatorLe S T ∧ (T : ConvergentSeq ℝ →ₗ[ℝ] ConvergentSeq ℝ).IsFiniteRank ∧
        IsSigmaLevi T ∧ ¬ IsSigmaLevi S :=
  ⟨geomDiagCLM, geomRankOneCLM, isPositiveCLM_geomDiagCLM, operatorLe_geomDiagCLM_geomRankOneCLM,
    isFiniteRank_geomRankOneCLM, isSigmaLevi_geomRankOneCLM, not_isSigmaLevi_geomDiagCLM⟩

end DominationFailureExample

end Papers.arxiv_2408_03686
