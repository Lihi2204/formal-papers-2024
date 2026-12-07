module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Van Dessel, François Glineur,
   "Global minimization of a minimum of a finite collection of functions", arXiv:2412.04625,
   https://arxiv.org/abs/2412.04625v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04625.Examples

/-!
# Visual Iteration Trace and `POPLP` Benchmark Family for `(MS)`

This module formalizes the two-iteration Tikhonov piecewise-linear visual benchmark (`d = 2,
n = 6, m = 6`) and the parametric Pessimistic-Optimistic Piecewise-Linear Programming (`POPLP`)
investment benchmark family from Sections 3.2 and 4.1 of Guillaume Van Dessel and François Glineur,
*"Global minimization of a minimum of a finite collection of functions"* (`arXiv:2412.04625v1`),
proved under standard Lean axioms.

## Main declarations

- **Tikhonov piecewise-linear benchmark (`d = 2, n = 6, m = 6`)**: `illus32Beta1`,
  `illus32Gamma1`, `illus32Beta2`, `illus32Gamma2`, `illus32RawObj`, `illus32MSProblem`,
  `hasConvexContinuousPieces_illus32MSProblem`, `illus32_exists_subproblem_min`, `illus32Oracle`,
  `illus32MSProblem_optVal_eq_raw`, `illus32XBar1`, `illus32XBar2`, `illus32XCheck1`, `illus32H1`,
  `illus32S1`, `illus32H2`, `illus32S2`, `illus32Oracle_pieceOpt_and_optReal`,
  `illus32_iter1_summary`, `illus32_iter2_global_certificate`.
- **Pessimistic-Optimistic Piecewise-Linear Programming (`POPLP`) & trace aggregation**:
  `investSimplex`, `investSimplex_one_eq_simplexSet`, `mem_investSimplex_iff_smul_mem_simplexSet`,
  `poplp_nonempty_investSimplex`, `poplp_convex_investSimplex`, `poplp_isCompact_investSimplex`,
  `poplpPair`, `poplpMaxObj`, `poplpMSProblem`, `poplpMSProblem_minPiece_eq_neg_poplpMaxObj`,
  `poplpMSProblem_optVal_eq_neg_iSup`, `poplpMSProblem_omega_one_convex`,
  `poplpMSProblem_optVal_mono_omega`, `poplpMSProblem_optVal_zero_le_half`,
  `hasConvexContinuousPieces_poplpMSProblem`, `nonempty_fullSubproblemOracle_poplpMSProblem`,
  `activeRepsAt`, `aggUpperBoundAt`, `aggUpperBoundAt_antitone_of_all_active`,
  `exists_aggUpperBoundAt_deterioration_early_timestamp`.

## Source correspondence

- Section 3.2:
  `illus32RawObj`, `illus32MSProblem`, `illus32Oracle`, `illus32MSProblem_optVal_eq_raw`,
  `illus32Oracle_pieceOpt_and_optReal`, `illus32_iter1_summary`,
  `illus32_iter2_global_certificate`.
- Section 4.1 (`(POPLP)`, `interacttfssample.tex:961–991`,
  Remark 8): `investSimplex`, `poplpMaxObj`, `poplpMSProblem`,
  `poplpMSProblem_minPiece_eq_neg_poplpMaxObj`, `poplpMSProblem_optVal_eq_neg_iSup`,
  `poplpMSProblem_omega_one_convex`, `poplpMSProblem_optVal_mono_omega`,
  `hasConvexContinuousPieces_poplpMSProblem`, `nonempty_fullSubproblemOracle_poplpMSProblem`,
  `aggUpperBoundAt_antitone_of_all_active`, `exists_aggUpperBoundAt_deterioration_early_timestamp`.

## Formalization Notes

None for this module.
-/

public section

open Filter Set Function
open scoped Topology NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2412_04625

/-! ### Internal Continuity and Convexity Helpers -/

private noncomputable def benchHeadLM (p : ℕ) :
    EuclideanSpace ℝ (Fin (p + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun x := WithLp.toLp 2 (fun l ↦ x l.castSucc)
  map_add' _ _ := by ext l; rfl
  map_smul' _ _ := by ext l; rfl

private noncomputable def benchHeadCLM (p : ℕ) :
    EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  (benchHeadLM p).toContinuousLinearMap

private lemma bench_continuous_finset_sup' {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {φ : ι → X → ℝ} (hc : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hc a (Finset.mem_singleton_self a)
    · have hfn : (fun x ↦ (insert a t).sup' (Finset.insert_nonempty a t) fun i ↦ φ i x) =
          fun x ↦ φ a x ⊔ t.sup' ht fun i ↦ φ i x := by
        ext x; exact Finset.sup'_insert ht (fun i ↦ φ i x)
      rw [hfn]
      exact (hc a (Finset.mem_insert_self a t)).sup
        (ih ht fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

private lemma bench_continuous_finset_inf' {ι X : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {φ : ι → X → ℝ} (hc : ∀ i ∈ s, Continuous (φ i)) :
    Continuous (fun x ↦ s.inf' hs fun i ↦ φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hc a (Finset.mem_singleton_self a)
    · have hfn : (fun x ↦ (insert a t).inf' (Finset.insert_nonempty a t) fun i ↦ φ i x) =
          fun x ↦ φ a x ⊓ t.inf' ht fun i ↦ φ i x := by
        ext x; exact Finset.inf'_insert ht (fun i ↦ φ i x)
      rw [hfn]
      exact (hc a (Finset.mem_insert_self a t)).inf
        (ih ht fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

private lemma bench_convexOn_finset_sup' {ι : Type*} {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {s : Finset ι} (hs : s.Nonempty) {φ : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hcvx : ∀ i ∈ s, ConvexOn ℝ D (φ i)) :
    ConvexOn ℝ D (fun x ↦ s.sup' hs fun i ↦ φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hcvx a (Finset.mem_singleton_self a)
    · have hfn : (fun x ↦ (insert a t).sup' (Finset.insert_nonempty a t) fun i ↦ φ i x) =
          fun x ↦ φ a x ⊔ t.sup' ht fun i ↦ φ i x := by
        ext x; exact Finset.sup'_insert ht (fun i ↦ φ i x)
      rw [hfn]
      exact (hcvx a (Finset.mem_insert_self a t)).sup
        (ih ht fun i hi ↦ hcvx i (Finset.mem_insert_of_mem hi))

private lemma bench_convexOn_univ_affine {d : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ L x + c) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  have hL : L (a • x + b • y) = a * L x + b * L y := by simp [map_add, map_smul]
  change L (a • x + b • y) + c ≤ a * (L x + c) + b * (L y + c)
  rw [hL]
  have hc : c = (a + b) * c := by rw [hab, one_mul]
  linarith

private lemma bench_finset_sup'_neg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ) :
    (s.sup' hs fun i ↦ -g i) = -s.inf' hs g := by
  refine le_antisymm (Finset.sup'_le hs _ fun i hi ↦ neg_le_neg (Finset.inf'_le g hi)) ?_
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs g
  rw [heq]
  exact Finset.le_sup' (fun i ↦ -g i) hi₀

/-! ### 1. Tikhonov Piecewise-Linear Visual Benchmark (`illus32`, `d = 2, n = 6, m = 6`) -/

/-- Constraint slope vector $\beta_1 = (1/4, -1/2, 1/3, 2, 0, 3)$ for the 6-piece Tikhonov PL
benchmark. -/
noncomputable def illus32Beta1 (j : Fin 6) : ℝ := match j with
  | ⟨0, _⟩ => 1 / 4
  | ⟨1, _⟩ => -1 / 2
  | ⟨2, _⟩ => 1 / 3
  | ⟨3, _⟩ => 2
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 3

/-- Constraint intercept vector $\gamma_1 = (-2, -1, 0, -2, -1/4, -4)$ for the 6-piece Tikhonov PL
benchmark. -/
noncomputable def illus32Gamma1 (j : Fin 6) : ℝ := match j with
  | ⟨0, _⟩ => -2
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => -2
  | ⟨4, _⟩ => -1 / 4
  | ⟨5, _⟩ => -4

/-- Objective slope vector $\beta_2 = (3/2, 1, -1, 4, -2, 0)$ for the 6-piece Tikhonov PL
benchmark. -/
noncomputable def illus32Beta2 (i : Fin 6) : ℝ := match i with
  | ⟨0, _⟩ => 3 / 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => -2
  | ⟨5, _⟩ => 0

/-- Objective intercept vector $\gamma_2 = (0, 2, 1, -1, 1, 2)$ for the 6-piece Tikhonov PL
benchmark. -/
noncomputable def illus32Gamma2 (i : Fin 6) : ℝ := match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2

/-- Raw 1D Tikhonov-regularized piecewise-linear objective
$u \mapsto \frac{u^2}{2} + \max_{j \in [6]} (\beta_1^{(j)} u + \gamma_1^{(j)}) -
\max_{i \in [6]} (\beta_2^{(i)} u + \gamma_2^{(i)})$. -/
noncomputable def illus32RawObj (u : ℝ) : ℝ :=
  u ^ 2 / 2 +
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ illus32Beta1 j * u + illus32Gamma1 j) -
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ illus32Beta2 i * u + illus32Gamma2 i)

/-- Definitional unfolding of `illus32RawObj`. -/
theorem illus32RawObj_def (u : ℝ) :
    illus32RawObj u = u ^ 2 / 2 +
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ illus32Beta1 j * u + illus32Gamma1 j) -
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ illus32Beta2 i * u + illus32Gamma2 i) := by
  rfl

/-- Minimum-structured `(MS)` instance `MSProblem 2 6 6` on $\mathcal{X} = \{(u, \eta) \in
\mathbb{R}^2 \mid |u| \le 5\}$ translating the Tikhonov-regularized piecewise-linear program. -/
@[expose]
noncomputable def illus32MSProblem : MSProblem 2 6 6 where
  baseSet := {x | |x 0| ≤ 5}
  piece i x := (x 0) ^ 2 / 2 + x 1 - illus32Beta2 i * x 0 - illus32Gamma2 i
  constraint j x := illus32Beta1 j * x 0 + illus32Gamma1 j - x 1

/-- Base set of `illus32MSProblem`. -/
theorem illus32MSProblem_baseSet : illus32MSProblem.baseSet = {x | |x 0| ≤ 5} := by rfl

/-- Piece evaluation of `illus32MSProblem`. -/
theorem illus32MSProblem_piece (i : Fin 6) (x : EuclideanSpace ℝ (Fin 2)) :
    illus32MSProblem.piece i x = (x 0) ^ 2 / 2 + x 1 - illus32Beta2 i * x 0 - illus32Gamma2 i := by
  rfl

/-- Constraint evaluation of `illus32MSProblem`. -/
theorem illus32MSProblem_constraint (j : Fin 6) (x : EuclideanSpace ℝ (Fin 2)) :
    illus32MSProblem.constraint j x = illus32Beta1 j * x 0 + illus32Gamma1 j - x 1 := by rfl

/-- Every objective piece of `illus32MSProblem` is continuous and convex on $\mathbb{R}^2$. -/
theorem hasConvexContinuousPieces_illus32MSProblem :
    HasConvexContinuousPieces illus32MSProblem := by
  rw [hasConvexContinuousPieces_iff]
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsq : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x 0) ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : (a * x 0 + b * y 0) ^ 2 =
        (a + b) * (a * (x 0) ^ 2 + b * (y 0) ^ 2) - a * b * (x 0 - y 0) ^ 2 := by ring
    rw [hab, one_mul] at hid
    linarith
  intro i
  let Li : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := proj1 - illus32Beta2 i • proj0
  have heq : illus32MSProblem.piece i =
      fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + (Li x + (-illus32Gamma2 i)) := by
    have hLi : ∀ x, Li x = x 1 - illus32Beta2 i * x 0 := fun _ ↦ rfl
    ext x; rw [hLi]; dsimp [illus32MSProblem]; ring
  refine ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩
  · dsimp [illus32MSProblem]
    exact (((((proj0.continuous.pow 2).div_const 2).add proj1.continuous).sub
      (continuous_const.mul proj0.continuous)).sub continuous_const).continuousOn
  · rw [heq]
    exact hsq.add (bench_convexOn_univ_affine Li (-illus32Gamma2 i))

private noncomputable def illus32EtaS (S : Finset (Fin 6)) (hS : S.Nonempty) (u : ℝ) : ℝ :=
  S.sup' hS fun j ↦ illus32Beta1 j * u + illus32Gamma1 j

private lemma illus32Pair_mem_feasibleSet {S : Finset (Fin 6)} (hS : S.Nonempty) {u : ℝ}
    (hu : u ∈ Set.Icc (-5 : ℝ) 5) :
    !₂[u, illus32EtaS S hS u] ∈ illus32MSProblem.feasibleSet S := by
  rw [MSProblem.mem_feasibleSet_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · change |u| ≤ 5
    exact abs_le.mpr hu
  · change illus32Beta1 j * u + illus32Gamma1 j - illus32EtaS S hS u ≤ 0
    dsimp [illus32EtaS]
    linarith [Finset.le_sup' (fun k ↦ illus32Beta1 k * u + illus32Gamma1 k) hj]

/-- Existence of a global subproblem minimizer for `illus32MSProblem` on every nonempty piece
subset $H$ and nonempty constraint subset $S$. -/
theorem illus32_exists_subproblem_min {H : Finset (Fin 6)} (hH : H.Nonempty)
    {S : Finset (Fin 6)} (hS : S.Nonempty) :
    ∃ xStar ∈ illus32MSProblem.feasibleSet S,
      ∀ x ∈ illus32MSProblem.feasibleSet S,
        (H.inf' hH fun i ↦ illus32MSProblem.piece i xStar) ≤
          H.inf' hH fun i ↦ illus32MSProblem.piece i x := by
  let φ : ℝ → ℝ := fun u ↦ H.inf' hH fun i ↦
    u ^ 2 / 2 + illus32EtaS S hS u - illus32Beta2 i * u - illus32Gamma2 i
  have hcont_eta : Continuous (illus32EtaS S hS) :=
    bench_continuous_finset_sup' hS fun j _ ↦
      (continuous_const.mul continuous_id).add continuous_const
  have hcont_φ : Continuous φ :=
    bench_continuous_finset_inf' hH fun i _ ↦
      ((((continuous_id.pow 2).div_const 2).add hcont_eta).sub
        (continuous_const.mul continuous_id)).sub continuous_const
  have hne : (Set.Icc (-5 : ℝ) 5).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨uStar, huStar, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont_φ.continuousOn
  refine ⟨!₂[uStar, illus32EtaS S hS uStar], illus32Pair_mem_feasibleSet hS huStar, fun x hx ↦ ?_⟩
  rw [MSProblem.mem_feasibleSet_iff] at hx
  obtain ⟨hu_abs, hc⟩ := hx
  have hx_icc : x 0 ∈ Set.Icc (-5 : ℝ) 5 := abs_le.mp hu_abs
  have hη_le : illus32EtaS S hS (x 0) ≤ x 1 := Finset.sup'_le hS _ fun j hj ↦ by
    have hjc : illus32Beta1 j * x 0 + illus32Gamma1 j - x 1 ≤ 0 := hc j hj
    linarith
  have hφ_le : φ uStar ≤ φ (x 0) := hmin hx_icc
  calc (H.inf' hH fun i ↦ illus32MSProblem.piece i !₂[uStar, illus32EtaS S hS uStar])
      = φ uStar := rfl
    _ ≤ φ (x 0) := hφ_le
    _ ≤ H.inf' hH fun i ↦ illus32MSProblem.piece i x := by
        refine Finset.le_inf' hH _ fun i hi ↦ ?_
        have hi_le := Finset.inf'_le
          (fun k ↦ (x 0) ^ 2 / 2 + illus32EtaS S hS (x 0) - illus32Beta2 k * x 0 - illus32Gamma2 k)
          hi
        dsimp only [φ, illus32MSProblem] at hi_le ⊢
        linarith

/-- Concrete deterministic global `SubproblemOracle` for `illus32MSProblem`, constructed by exact
reduction along $\eta = \max_{j \in S} (\beta_1^{(j)} u + \gamma_1^{(j)})$ to continuous
minimization over $[-5, 5]$. -/
noncomputable def illus32Oracle : SubproblemOracle illus32MSProblem where
  minimizer H S := by
    classical
    exact if h : H.Nonempty ∧ S.Nonempty then
      (illus32_exists_subproblem_min h.1 h.2).choose
    else 0
  minimizer_mem {H} hH {S} hS := by
    classical
    have hSne : S.Nonempty := hS.resolve_left (by decide)
    have hcond : H.Nonempty ∧ S.Nonempty := ⟨hH, hSne⟩
    split_ifs
    exact (illus32_exists_subproblem_min hH hSne).choose_spec.1
  minimizer_le {H} hH {S} hS x hx := by
    classical
    have hSne : S.Nonempty := hS.resolve_left (by decide)
    have hcond : H.Nonempty ∧ S.Nonempty := ⟨hH, hSne⟩
    split_ifs
    exact (illus32_exists_subproblem_min hH hSne).choose_spec.2 x hx

/-- **Optimal-value equivalence with the raw 1D Tikhonov PL program**:
`illus32MSProblem.optVal = ⨅ u ∈ Set.Icc (-5 : ℝ) 5, (illus32RawObj u : EReal)`. -/
theorem illus32MSProblem_optVal_eq_raw :
    illus32MSProblem.optVal = ⨅ u ∈ Set.Icc (-5 : ℝ) 5, (illus32RawObj u : EReal) := by
  rw [illus32MSProblem.optVal_eq_iInf_fullFeasible]
  refine le_antisymm (le_iInf₂ fun u hu ↦ ?_) (le_iInf₂ fun x hx ↦ ?_)
  · let x := !₂[u, illus32EtaS Finset.univ Finset.univ_nonempty u]
    have hxFeas : x ∈ illus32MSProblem.fullFeasible := by
      rw [MSProblem.fullFeasible_def]
      exact illus32Pair_mem_feasibleSet Finset.univ_nonempty hu
    have hle : illus32MSProblem.minPiece x ≤ illus32RawObj u := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun i ↦ illus32Beta2 i * u + illus32Gamma2 i)
      calc illus32MSProblem.minPiece x ≤ illus32MSProblem.piece i₀ x :=
            illus32MSProblem.minPiece_le_piece i₀ x
        _ = u ^ 2 / 2 + illus32EtaS Finset.univ Finset.univ_nonempty u -
              illus32Beta2 i₀ * u - illus32Gamma2 i₀ := rfl
        _ = illus32RawObj u := by dsimp [illus32RawObj, illus32EtaS]; linarith
    exact (iInf₂_le x hxFeas).trans (EReal.coe_le_coe_iff.mpr hle)
  · rw [MSProblem.mem_fullFeasible_iff] at hx
    obtain ⟨hu_abs, hc⟩ := hx
    have hu_icc : x 0 ∈ Set.Icc (-5 : ℝ) 5 := abs_le.mp hu_abs
    have hη : (Finset.univ.sup' Finset.univ_nonempty
        fun j ↦ illus32Beta1 j * x 0 + illus32Gamma1 j) ≤ x 1 :=
      Finset.sup'_le _ _ fun j _ ↦ by
        have hj : illus32Beta1 j * x 0 + illus32Gamma1 j - x 1 ≤ 0 := hc j
        linarith
    have hle : illus32RawObj (x 0) ≤ illus32MSProblem.minPiece x := by
      rw [MSProblem.le_minPiece_iff]
      intro i
      have hi := Finset.le_sup' (fun k ↦ illus32Beta2 k * x 0 + illus32Gamma2 k)
        (Finset.mem_univ i)
      dsimp only [illus32RawObj, illus32MSProblem]
      linarith
    exact (iInf₂_le (x 0) hu_icc).trans (EReal.coe_le_coe_iff.mpr hle)

/-- Iteration-1 suboptimal local-minimum candidate $\bar{x}_1 = (2, 2)$. -/
noncomputable def illus32XBar1 : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]

/-- Iteration-2 global-minimum candidate $\bar{x}_2 = (-3 / 2, -1 / 4)$. -/
noncomputable def illus32XBar2 : EuclideanSpace ℝ (Fin 2) := !₂[-3 / 2, -1 / 4]

/-- Iteration-1 Phase-(b) lower-model minimizer $\check{x}_1 = (-4, -10)$. -/
noncomputable def illus32XCheck1 : EuclideanSpace ℝ (Fin 2) := !₂[-4, -10]

/-- Iteration-1 visited piece subset $H_1 = \{0, 3\}$ (1-indexed $\{1, 4\}$). -/
def illus32H1 : Finset (Fin 6) := {0, 3}

/-- Iteration-1 active-constraint subset $S_1 = \{3, 5\}$ (1-indexed $\{4, 6\}$). -/
def illus32S1 : Finset (Fin 6) := {3, 5}

/-- Iteration-2 visited piece subset $H_2 = \{0, 3, 4\}$ (1-indexed $\{1, 4, 5\}$). -/
def illus32H2 : Finset (Fin 6) := {0, 3, 4}

/-- Iteration-2 active-constraint subset $S_2 = \{1, 3, 4, 5\}$ (1-indexed $\{2, 4, 5, 6\}$). -/
def illus32S2 : Finset (Fin 6) := {1, 3, 4, 5}

private lemma mem_fullFeasible_illus32_of_coords {u η : ℝ} (hu : |u| ≤ 5)
    (h1 : (-1 / 2 : ℝ) * u - 1 ≤ η) (h2 : (1 / 3 : ℝ) * u ≤ η)
    (h3 : 2 * u - 2 ≤ η) (h4 : (-1 / 4 : ℝ) ≤ η) (h5 : 3 * u - 4 ≤ η) :
    !₂[u, η] ∈ illus32MSProblem.fullFeasible := by
  rw [MSProblem.mem_fullFeasible_iff]
  refine ⟨hu, fun j ↦ ?_⟩
  fin_cases j <;> dsimp [illus32MSProblem, illus32Beta1, illus32Gamma1] <;> linarith

private lemma illus32_pieceOpt_zero : illus32Oracle.pieceOpt 0 = -49 / 72 := by
  refine le_antisymm ?_ ?_
  · have hfeas : !₂[(7 / 6 : ℝ), 7 / 18] ∈ illus32MSProblem.fullFeasible :=
      mem_fullFeasible_illus32_of_coords (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    calc illus32Oracle.pieceOpt 0 ≤ illus32MSProblem.piece 0 !₂[(7 / 6 : ℝ), 7 / 18] :=
          illus32Oracle.pieceOpt_le 0 hfeas
      _ = -49 / 72 := by dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2]; norm_num
  · have hmem := illus32Oracle.pieceMin_mem 0
    rw [MSProblem.mem_fullFeasible_iff] at hmem
    let z := illus32Oracle.pieceMin 0
    have hc2 : (1 / 3 : ℝ) * z 0 - z 1 ≤ 0 := by
      simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using hmem.2 2
    have hd : illus32Oracle.pieceOpt 0 = (z 0) ^ 2 / 2 + z 1 - (3 / 2 : ℝ) * z 0 - 0 := rfl
    nlinarith [sq_nonneg (z 0 - 7 / 6)]

private lemma illus32_pieceOpt_one : illus32Oracle.pieceOpt 1 = -20 / 9 := by
  refine le_antisymm ?_ ?_
  · have hfeas : !₂[(2 / 3 : ℝ), 2 / 9] ∈ illus32MSProblem.fullFeasible :=
      mem_fullFeasible_illus32_of_coords (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    calc illus32Oracle.pieceOpt 1 ≤ illus32MSProblem.piece 1 !₂[(2 / 3 : ℝ), 2 / 9] :=
          illus32Oracle.pieceOpt_le 1 hfeas
      _ = -20 / 9 := by dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2]; norm_num
  · have hmem := illus32Oracle.pieceMin_mem 1
    rw [MSProblem.mem_fullFeasible_iff] at hmem
    let z := illus32Oracle.pieceMin 1
    have hc2 : (1 / 3 : ℝ) * z 0 - z 1 ≤ 0 := by
      simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using hmem.2 2
    have hd : illus32Oracle.pieceOpt 1 = (z 0) ^ 2 / 2 + z 1 - 1 * z 0 - 2 := rfl
    nlinarith [sq_nonneg (z 0 - 2 / 3)]

private lemma illus32_pieceOpt_two : illus32Oracle.pieceOpt 2 = -7 / 4 := by
  refine le_antisymm ?_ ?_
  · have hfeas : !₂[(-1 : ℝ), -1 / 4] ∈ illus32MSProblem.fullFeasible :=
      mem_fullFeasible_illus32_of_coords (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    calc illus32Oracle.pieceOpt 2 ≤ illus32MSProblem.piece 2 !₂[(-1 : ℝ), -1 / 4] :=
          illus32Oracle.pieceOpt_le 2 hfeas
      _ = -7 / 4 := by dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2]; norm_num
  · have hmem := illus32Oracle.pieceMin_mem 2
    rw [MSProblem.mem_fullFeasible_iff] at hmem
    let z := illus32Oracle.pieceMin 2
    have hc4 : (-1 / 4 : ℝ) - z 1 ≤ 0 := by
      simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using hmem.2 4
    have hd : illus32Oracle.pieceOpt 2 = (z 0) ^ 2 / 2 + z 1 - (-1) * z 0 - 1 := rfl
    nlinarith [sq_nonneg (z 0 + 1)]

private lemma illus32_pieceOpt_five : illus32Oracle.pieceOpt 5 = -37 / 18 := by
  refine le_antisymm ?_ ?_
  · have hfeas : !₂[(-1 / 3 : ℝ), -1 / 9] ∈ illus32MSProblem.fullFeasible :=
      mem_fullFeasible_illus32_of_coords (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    calc illus32Oracle.pieceOpt 5 ≤ illus32MSProblem.piece 5 !₂[(-1 / 3 : ℝ), -1 / 9] :=
          illus32Oracle.pieceOpt_le 5 hfeas
      _ = -37 / 18 := by dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2]; norm_num
  · have hmem := illus32Oracle.pieceMin_mem 5
    rw [MSProblem.mem_fullFeasible_iff] at hmem
    let z := illus32Oracle.pieceMin 5
    have hc2 : (1 / 3 : ℝ) * z 0 - z 1 ≤ 0 := by
      simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using hmem.2 2
    have hd : illus32Oracle.pieceOpt 5 = (z 0) ^ 2 / 2 + z 1 - 0 * z 0 - 2 := rfl
    nlinarith [sq_nonneg (z 0 + 1 / 3)]

/-- **Exact piece optima and global optimal value for `illus32MSProblem`**:
`illus32Oracle.pieceOpt 3 = -3` uniquely attained at $\bar{x}_1 = (2, 2)$,
`illus32Oracle.pieceOpt 4 = -25 / 8` uniquely attained at $\bar{x}_2 = (-3/2, -1/4)$, and
`illus32Oracle.optReal = -25 / 8` (`illus32MSProblem.optVal = ((-25 / 8 : ℝ) : EReal)`). -/
theorem illus32Oracle_pieceOpt_and_optReal :
    illus32Oracle.pieceMin 3 = illus32XBar1 ∧
      illus32Oracle.pieceOpt 3 = -3 ∧
      illus32Oracle.pieceMin 4 = illus32XBar2 ∧
      illus32Oracle.pieceOpt 4 = -25 / 8 ∧
      illus32Oracle.optReal = -25 / 8 ∧
      illus32MSProblem.optVal = ((-25 / 8 : ℝ) : EReal) := by
  have hx1_feas : illus32XBar1 ∈ illus32MSProblem.fullFeasible :=
    mem_fullFeasible_illus32_of_coords (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hx2_feas : illus32XBar2 ∈ illus32MSProblem.fullFeasible :=
    mem_fullFeasible_illus32_of_coords (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have hle3 : illus32Oracle.pieceOpt 3 ≤ -3 := by
    calc illus32Oracle.pieceOpt 3 ≤ illus32MSProblem.piece 3 illus32XBar1 :=
          illus32Oracle.pieceOpt_le 3 hx1_feas
      _ = -3 := by dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar1]; norm_num
  have hmem3 := illus32Oracle.pieceMin_mem 3
  rw [MSProblem.mem_fullFeasible_iff] at hmem3
  have hc3_3 : 2 * (illus32Oracle.pieceMin 3) 0 - 2 - (illus32Oracle.pieceMin 3) 1 ≤ 0 := by
    simpa [illus32MSProblem, illus32Beta1, illus32Gamma1] using hmem3.2 3
  have hopt3_def : illus32Oracle.pieceOpt 3 =
      ((illus32Oracle.pieceMin 3) 0) ^ 2 / 2 + (illus32Oracle.pieceMin 3) 1 -
        4 * (illus32Oracle.pieceMin 3) 0 - (-1) := rfl
  have hge3 : -3 ≤ illus32Oracle.pieceOpt 3 := by
    nlinarith [sq_nonneg ((illus32Oracle.pieceMin 3) 0 - 2)]
  have hopt3 : illus32Oracle.pieceOpt 3 = -3 := le_antisymm hle3 hge3
  have hmin3 : illus32Oracle.pieceMin 3 = illus32XBar1 := by
    have hsq0 : ((illus32Oracle.pieceMin 3) 0 - 2) ^ 2 ≤ 0 := by nlinarith
    have hu : (illus32Oracle.pieceMin 3) 0 = 2 := by
      nlinarith [sq_nonneg ((illus32Oracle.pieceMin 3) 0 - 2)]
    have hη : (illus32Oracle.pieceMin 3) 1 = 2 := by nlinarith
    ext k; fin_cases k <;> simp [illus32XBar1, hu, hη]
  have hle4 : illus32Oracle.pieceOpt 4 ≤ -25 / 8 := by
    calc illus32Oracle.pieceOpt 4 ≤ illus32MSProblem.piece 4 illus32XBar2 :=
          illus32Oracle.pieceOpt_le 4 hx2_feas
      _ = -25 / 8 := by
          dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar2]; norm_num
  have hmem4 := illus32Oracle.pieceMin_mem 4
  rw [MSProblem.mem_fullFeasible_iff] at hmem4
  have hc4_1 : (-1 / 2 : ℝ) * (illus32Oracle.pieceMin 4) 0 - 1 -
      (illus32Oracle.pieceMin 4) 1 ≤ 0 := by
    simpa [illus32MSProblem, illus32Beta1, illus32Gamma1] using hmem4.2 1
  have hopt4_def : illus32Oracle.pieceOpt 4 =
      ((illus32Oracle.pieceMin 4) 0) ^ 2 / 2 + (illus32Oracle.pieceMin 4) 1 -
        (-2) * (illus32Oracle.pieceMin 4) 0 - 1 := rfl
  have hge4 : -25 / 8 ≤ illus32Oracle.pieceOpt 4 := by
    nlinarith [sq_nonneg ((illus32Oracle.pieceMin 4) 0 + 3 / 2)]
  have hopt4 : illus32Oracle.pieceOpt 4 = -25 / 8 := le_antisymm hle4 hge4
  have hmin4 : illus32Oracle.pieceMin 4 = illus32XBar2 := by
    have hu : (illus32Oracle.pieceMin 4) 0 = -3 / 2 := by
      nlinarith [sq_nonneg ((illus32Oracle.pieceMin 4) 0 + 3 / 2)]
    have hη : (illus32Oracle.pieceMin 4) 1 = -1 / 4 := by nlinarith
    ext k; fin_cases k <;> simp [illus32XBar2, hu, hη]
  have hoptReal : illus32Oracle.optReal = -25 / 8 := by
    refine le_antisymm ?_ ?_
    · calc illus32Oracle.optReal ≤ illus32Oracle.pieceOpt 4 :=
            Finset.inf'_le illus32Oracle.pieceOpt (Finset.mem_univ 4)
        _ = -25 / 8 := hopt4
    · refine Finset.le_inf' _ _ fun i _ ↦ ?_
      fin_cases i
      · change -25 / 8 ≤ illus32Oracle.pieceOpt 0; rw [illus32_pieceOpt_zero]; norm_num
      · change -25 / 8 ≤ illus32Oracle.pieceOpt 1; rw [illus32_pieceOpt_one]; norm_num
      · change -25 / 8 ≤ illus32Oracle.pieceOpt 2; rw [illus32_pieceOpt_two]; norm_num
      · change -25 / 8 ≤ illus32Oracle.pieceOpt 3; rw [hopt3]; norm_num
      · change -25 / 8 ≤ illus32Oracle.pieceOpt 4; rw [hopt4]
      · change -25 / 8 ≤ illus32Oracle.pieceOpt 5; rw [illus32_pieceOpt_five]; norm_num
  have hoptVal : illus32MSProblem.optVal = ((-25 / 8 : ℝ) : EReal) := by
    rw [← illus32Oracle.coe_optReal, hoptReal]
  exact ⟨hmin3, hopt3, hmin4, hopt4, hoptReal, hoptVal⟩

/-- **Iteration 1 benchmark certificate (`H₁ = {0, 3}`, `S₁ = {3, 5}`)**:
$\bar{x}_1 = (2, 2)$ is a strictly suboptimal local minimum with objective value $-3$,
`illus32MSProblem.upperBoundVal illus32H1 = -3`, and on $S_1 = \{3, 5\}$ piece `4` attains $-11$ at
$\check{x}_1 = (-4, -10)$, yielding lower bound $\check{F}_1 = -11$. -/
theorem illus32_iter1_summary :
    illus32MSProblem.IsLocalMin illus32XBar1 ∧
      illus32MSProblem.minPiece illus32XBar1 = -3 ∧
      (-25 / 8 : ℝ) < -3 ∧
      illus32MSProblem.upperBoundVal illus32H1 = ((-3 : ℝ) : EReal) ∧
      illus32Oracle.minimizer {4} illus32S1 = illus32XCheck1 ∧
      illus32Oracle.singleSubOpt 4 illus32S1 = -11 ∧
      illus32MSProblem.lowerBoundVal illus32S1 = ((-11 : ℝ) : EReal) := by
  obtain ⟨hmin3, hopt3, _, _, _, _⟩ := illus32Oracle_pieceOpt_and_optReal
  have hval_bar1 : illus32MSProblem.minPiece illus32XBar1 = -3 := by
    refine le_antisymm ?_ ?_
    · calc illus32MSProblem.minPiece illus32XBar1 ≤ illus32MSProblem.piece 3 illus32XBar1 :=
            illus32MSProblem.minPiece_le_piece 3 illus32XBar1
        _ = -3 := by dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar1]; norm_num
    · rw [MSProblem.le_minPiece_iff]
      intro i; fin_cases i <;>
        dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar1] <;> norm_num
  have hloc : illus32MSProblem.IsLocalMin illus32XBar1 := by
    rw [← hmin3]
    refine (illus32Oracle.isLocalMin_pieceMin_of_forall_activeSet_pieceOpt_ge
      (fun i ↦ hasConvexContinuousPieces_illus32MSProblem.continuousOn_baseSet i) le_rfl
      fun i hi ↦ ?_).1
    rw [hmin3, MSProblem.mem_activeSet_iff, hval_bar1, add_zero] at hi
    fin_cases i
    · dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar1] at hi; norm_num at hi
    · dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar1] at hi; norm_num at hi
    · dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar1] at hi; norm_num at hi
    · exact le_rfl
    · dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar1] at hi; norm_num at hi
    · dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar1] at hi; norm_num at hi
  have hupper1 : illus32MSProblem.upperBoundVal illus32H1 = ((-3 : ℝ) : EReal) := by
    rw [illus32MSProblem.upperBoundVal_eq_iInf_pieceVal]
    refine le_antisymm ?_ (le_iInf₂ fun i hi ↦ ?_)
    · rw [← hopt3, illus32Oracle.coe_pieceOpt 3]
      exact iInf₂_le 3 (by simp [illus32H1])
    · rw [← illus32Oracle.coe_pieceOpt i, EReal.coe_le_coe_iff]
      simp only [illus32H1, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · rw [illus32_pieceOpt_zero]; norm_num
      · rw [hopt3]
  have hS1_cond : 6 = 0 ∨ illus32S1.Nonempty := Or.inr ⟨3, by simp [illus32S1]⟩
  have hxCheck_feas : illus32XCheck1 ∈ illus32MSProblem.feasibleSet illus32S1 := by
    rw [MSProblem.mem_feasibleSet_iff]
    refine ⟨by dsimp [illus32MSProblem, illus32XCheck1]; norm_num, fun j hj ↦ ?_⟩
    simp only [illus32S1, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;>
      (dsimp [illus32MSProblem, illus32Beta1, illus32Gamma1, illus32XCheck1]; norm_num)
  have hle_sub4 : illus32Oracle.singleSubOpt 4 illus32S1 ≤ -11 := by
    have h := illus32Oracle.minimizer_le (Finset.singleton_nonempty 4) hS1_cond
      illus32XCheck1 hxCheck_feas
    simp only [Finset.inf'_singleton] at h
    calc illus32Oracle.singleSubOpt 4 illus32S1
        ≤ illus32MSProblem.piece 4 illus32XCheck1 := h
      _ = -11 := by
          dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XCheck1]; norm_num
  have hmem_sub4 := illus32Oracle.minimizer_mem (Finset.singleton_nonempty 4) hS1_cond
  rw [MSProblem.mem_feasibleSet_iff] at hmem_sub4
  let z4 := illus32Oracle.minimizer {4} illus32S1
  have hc_z4 : 2 * z4 0 - 2 - z4 1 ≤ 0 := by
    simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z4] using
      hmem_sub4.2 3 (by simp [illus32S1])
  have hsub4_def : illus32Oracle.singleSubOpt 4 illus32S1 =
      (z4 0) ^ 2 / 2 + z4 1 - (-2) * z4 0 - 1 := rfl
  have hge_sub4 : -11 ≤ illus32Oracle.singleSubOpt 4 illus32S1 := by
    nlinarith [sq_nonneg (z4 0 + 4)]
  have hsub4 : illus32Oracle.singleSubOpt 4 illus32S1 = -11 := le_antisymm hle_sub4 hge_sub4
  have hz4_eq : illus32Oracle.minimizer {4} illus32S1 = illus32XCheck1 := by
    have hu : z4 0 = -4 := by nlinarith [sq_nonneg (z4 0 + 4)]
    have hη : z4 1 = -10 := by nlinarith
    ext k; fin_cases k <;> simp [z4, illus32XCheck1, hu, hη]
  have hlower1 : illus32MSProblem.lowerBoundVal illus32S1 = ((-11 : ℝ) : EReal) := by
    rw [MSProblem.lowerBoundVal_def, illus32MSProblem.oracleVal_eq_iInf_singleton]
    refine le_antisymm ?_ (le_iInf₂ fun i _ ↦ ?_)
    · rw [← hsub4, illus32Oracle.coe_singleSubOpt 4 hS1_cond]
      exact iInf₂_le 4 (Finset.mem_univ 4)
    · rw [illus32MSProblem.oracleVal_singleton_eq_iInf_feasibleSet]
      refine le_iInf₂ fun x hx ↦ ?_
      rw [EReal.coe_le_coe_iff]
      rw [MSProblem.mem_feasibleSet_iff] at hx
      have hc3 : 2 * x 0 - 2 - x 1 ≤ 0 := by
        simpa [illus32MSProblem, illus32Beta1, illus32Gamma1] using hx.2 3 (by simp [illus32S1])
      fin_cases i <;> dsimp only [illus32MSProblem, illus32Beta2, illus32Gamma2]
      · nlinarith [sq_nonneg (x 0 + 1 / 2)]
      · nlinarith [sq_nonneg (x 0 + 1)]
      · nlinarith [sq_nonneg (x 0 + 3)]
      · nlinarith [sq_nonneg (x 0 - 2)]
      · nlinarith [sq_nonneg (x 0 + 4)]
      · nlinarith [sq_nonneg (x 0 + 2)]
  exact ⟨hloc, hval_bar1, by norm_num, hupper1, hz4_eq, hsub4, hlower1⟩

/-- **Iteration 2 global optimality certificate (`H₂ = {0, 3, 4}`, `S₂ = {1, 3, 4, 5}`)**:
$\bar{x}_2 = (-3/2, -1/4)$ achieves $\hat{F}_2 = -25 / 8$, the unvisited pieces $i \in \{1, 2, 5\}$
have exact `S₂`-relaxed values $-351 / 128$, $-7 / 4$, and $-9 / 4$ (all $> -25 / 8$), and
`illus32MSProblem.lowerBoundVal illus32S2 = -25 / 8 = illus32MSProblem.upperBoundVal illus32H2`,
certifying exact global optimality of $\bar{x}_2$ with zero optimality gap. -/
theorem illus32_iter2_global_certificate :
    illus32MSProblem.minPiece illus32XBar2 = -25 / 8 ∧
      IsMinOn illus32MSProblem.minPiece illus32MSProblem.fullFeasible illus32XBar2 ∧
      illus32MSProblem.upperBoundVal illus32H2 = ((-25 / 8 : ℝ) : EReal) ∧
      illus32Oracle.singleSubOpt 1 illus32S2 = -351 / 128 ∧
      illus32Oracle.singleSubOpt 2 illus32S2 = -7 / 4 ∧
      illus32Oracle.singleSubOpt 5 illus32S2 = -9 / 4 ∧
      (∀ i ∉ illus32H2, -25 / 8 ≤ illus32Oracle.singleSubOpt i illus32S2) ∧
      illus32MSProblem.lowerBoundVal illus32S2 = ((-25 / 8 : ℝ) : EReal) := by
  obtain ⟨_, _, _, hopt4, hoptReal, hoptVal⟩ := illus32Oracle_pieceOpt_and_optReal
  have hval_bar2 : illus32MSProblem.minPiece illus32XBar2 = -25 / 8 := by
    refine le_antisymm ?_ ?_
    · calc illus32MSProblem.minPiece illus32XBar2 ≤ illus32MSProblem.piece 4 illus32XBar2 :=
            illus32MSProblem.minPiece_le_piece 4 illus32XBar2
        _ = -25 / 8 := by
            dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar2]; norm_num
    · rw [MSProblem.le_minPiece_iff]
      intro i; fin_cases i <;>
        dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2, illus32XBar2] <;> norm_num
  have hgmin : IsMinOn illus32MSProblem.minPiece illus32MSProblem.fullFeasible illus32XBar2 := by
    intro x hx
    change illus32MSProblem.minPiece illus32XBar2 ≤ illus32MSProblem.minPiece x
    rw [hval_bar2, ← hoptReal]
    obtain ⟨i₀, hi₀⟩ := illus32MSProblem.exists_piece_eq_minPiece x
    rw [← hi₀]
    exact (Finset.inf'_le illus32Oracle.pieceOpt (Finset.mem_univ i₀)).trans
      (illus32Oracle.pieceOpt_le i₀ hx)
  have hupper2 : illus32MSProblem.upperBoundVal illus32H2 = ((-25 / 8 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [illus32MSProblem.upperBoundVal_eq_iInf_pieceVal, ← hopt4, illus32Oracle.coe_pieceOpt 4]
      exact iInf₂_le 4 (by simp [illus32H2])
    · rw [← hoptVal]
      exact illus32MSProblem.optVal_le_upperBoundVal illus32H2
  have hS2_cond : 6 = 0 ∨ illus32S2.Nonempty := Or.inr ⟨1, by simp [illus32S2]⟩
  have hmem_S2_iff : ∀ u η : ℝ, |u| ≤ 5 →
      (-1 / 2 : ℝ) * u - 1 ≤ η → 2 * u - 2 ≤ η → (-1 / 4 : ℝ) ≤ η → 3 * u - 4 ≤ η →
      !₂[u, η] ∈ illus32MSProblem.feasibleSet illus32S2 := fun u η hu h1 h3 h4 h5 ↦ by
    rw [MSProblem.mem_feasibleSet_iff]
    refine ⟨hu, fun j hj ↦ ?_⟩
    simp only [illus32S2, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;>
      (dsimp [illus32MSProblem, illus32Beta1, illus32Gamma1]; linarith)
  have hsub1 : illus32Oracle.singleSubOpt 1 illus32S2 = -351 / 128 := by
    refine le_antisymm ?_ ?_
    · have hf := hmem_S2_iff (7 / 8) (-1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h := illus32Oracle.minimizer_le (Finset.singleton_nonempty 1) hS2_cond _ hf
      simp only [Finset.inf'_singleton] at h
      calc illus32Oracle.singleSubOpt 1 illus32S2 ≤ illus32MSProblem.piece 1 !₂[7 / 8, -1 / 4] := h
        _ = -351 / 128 := by dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2]; norm_num
    · have hm := illus32Oracle.minimizer_mem (Finset.singleton_nonempty 1) hS2_cond
      rw [MSProblem.mem_feasibleSet_iff] at hm
      let z := illus32Oracle.minimizer {1} illus32S2
      have hc3 : 2 * z 0 - 2 - z 1 ≤ 0 := by
        simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using hm.2 3 (by simp [illus32S2])
      have hc4 : (-1 / 4 : ℝ) - z 1 ≤ 0 := by
        simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using hm.2 4 (by simp [illus32S2])
      have hd : illus32Oracle.singleSubOpt 1 illus32S2 =
          (z 0) ^ 2 / 2 + z 1 - 1 * z 0 - 2 := rfl
      nlinarith [sq_nonneg (z 0 - 7 / 8)]
  have hsub2 : illus32Oracle.singleSubOpt 2 illus32S2 = -7 / 4 := by
    refine le_antisymm (illus32Oracle.singleSubOpt_le_pieceOpt 2 hS2_cond |>.trans_eq
      illus32_pieceOpt_two) ?_
    have hm := illus32Oracle.minimizer_mem (Finset.singleton_nonempty 2) hS2_cond
    rw [MSProblem.mem_feasibleSet_iff] at hm
    let z := illus32Oracle.minimizer {2} illus32S2
    have hc4 : (-1 / 4 : ℝ) - z 1 ≤ 0 := by
      simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using hm.2 4 (by simp [illus32S2])
    have hd : illus32Oracle.singleSubOpt 2 illus32S2 =
        (z 0) ^ 2 / 2 + z 1 - (-1) * z 0 - 1 := rfl
    nlinarith [sq_nonneg (z 0 + 1)]
  have hsub5 : illus32Oracle.singleSubOpt 5 illus32S2 = -9 / 4 := by
    refine le_antisymm ?_ ?_
    · have hf := hmem_S2_iff 0 (-1 / 4) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have h := illus32Oracle.minimizer_le (Finset.singleton_nonempty 5) hS2_cond _ hf
      simp only [Finset.inf'_singleton] at h
      calc illus32Oracle.singleSubOpt 5 illus32S2 ≤ illus32MSProblem.piece 5 !₂[0, -1 / 4] := h
        _ = -9 / 4 := by dsimp [illus32MSProblem, illus32Beta2, illus32Gamma2]; norm_num
    · have hm := illus32Oracle.minimizer_mem (Finset.singleton_nonempty 5) hS2_cond
      rw [MSProblem.mem_feasibleSet_iff] at hm
      let z := illus32Oracle.minimizer {5} illus32S2
      have hc4 : (-1 / 4 : ℝ) - z 1 ≤ 0 := by
        simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using hm.2 4 (by simp [illus32S2])
      have hd : illus32Oracle.singleSubOpt 5 illus32S2 =
          (z 0) ^ 2 / 2 + z 1 - 0 * z 0 - 2 := rfl
      nlinarith [sq_nonneg (z 0)]
  have hge_compl : ∀ i ∉ illus32H2, -25 / 8 ≤ illus32Oracle.singleSubOpt i illus32S2 := by
    intro i hi
    fin_cases i
    · exact absurd (by simp [illus32H2]) hi
    · change -25 / 8 ≤ illus32Oracle.singleSubOpt 1 illus32S2; rw [hsub1]; norm_num
    · change -25 / 8 ≤ illus32Oracle.singleSubOpt 2 illus32S2; rw [hsub2]; norm_num
    · exact absurd (by simp [illus32H2]) hi
    · exact absurd (by simp [illus32H2]) hi
    · change -25 / 8 ≤ illus32Oracle.singleSubOpt 5 illus32S2; rw [hsub5]; norm_num
  have hlower2 : illus32MSProblem.lowerBoundVal illus32S2 = ((-25 / 8 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [← hoptVal]; exact illus32MSProblem.lowerBoundVal_le_optVal illus32S2
    · rw [MSProblem.lowerBoundVal_def, illus32MSProblem.oracleVal_eq_iInf_singleton]
      refine le_iInf₂ fun i _ ↦ ?_
      rw [← illus32Oracle.coe_singleSubOpt i hS2_cond, EReal.coe_le_coe_iff]
      by_cases hi : i ∉ illus32H2
      · exact hge_compl i hi
      · push Not at hi
        simp only [illus32H2, Finset.mem_insert, Finset.mem_singleton] at hi
        have hm := illus32Oracle.minimizer_mem (Finset.singleton_nonempty i) hS2_cond
        rw [MSProblem.mem_feasibleSet_iff] at hm
        let z := illus32Oracle.minimizer {i} illus32S2
        rcases hi with rfl | rfl | rfl
        · have hc3 : 2 * z 0 - 2 - z 1 ≤ 0 := by
            simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using
              hm.2 3 (by simp [illus32S2])
          have hd : illus32Oracle.singleSubOpt 0 illus32S2 =
              (z 0) ^ 2 / 2 + z 1 - (3 / 2 : ℝ) * z 0 - 0 := rfl
          nlinarith [sq_nonneg (z 0 + 1 / 2)]
        · have hc3 : 2 * z 0 - 2 - z 1 ≤ 0 := by
            simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using
              hm.2 3 (by simp [illus32S2])
          have hd : illus32Oracle.singleSubOpt 3 illus32S2 =
              (z 0) ^ 2 / 2 + z 1 - 4 * z 0 - (-1) := rfl
          nlinarith [sq_nonneg (z 0 - 2)]
        · have hc1 : (-1 / 2 : ℝ) * z 0 - 1 - z 1 ≤ 0 := by
            simpa [illus32MSProblem, illus32Beta1, illus32Gamma1, z] using
              hm.2 1 (by simp [illus32S2])
          have hd : illus32Oracle.singleSubOpt 4 illus32S2 =
              (z 0) ^ 2 / 2 + z 1 - (-2) * z 0 - 1 := rfl
          nlinarith [sq_nonneg (z 0 + 3 / 2)]
  exact ⟨hval_bar2, hgmin, hupper2, hsub1, hsub2, hsub5, hge_compl, hlower2⟩

/-! ### 2. Pessimistic-Optimistic Piecewise-Linear Programming (`POPLP`, Section 4.1) -/

/-- Radius-$R$ investment simplex $\mathcal{U} = \{u \in \mathbb{R}^p \mid
\langle \mathbf{1}_p, u \rangle = R,\, u \ge \mathbf{0}_p\}$. -/
def investSimplex (p : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {u | ⟪onesVec p, u⟫_ℝ = R ∧ ∀ l : Fin p, 0 ≤ u l}

/-- Definitional unfolding of `investSimplex`. -/
theorem investSimplex_def (p : ℕ) (R : ℝ) :
    investSimplex p R = {u | ⟪onesVec p, u⟫_ℝ = R ∧ ∀ l : Fin p, 0 ≤ u l} := by rfl

/-- Membership characterization for `investSimplex`. -/
@[simp, grind =]
theorem mem_investSimplex_iff {p : ℕ} {R : ℝ} {u : EuclideanSpace ℝ (Fin p)} :
    u ∈ investSimplex p R ↔ ⟪onesVec p, u⟫_ℝ = R ∧ ∀ l : Fin p, 0 ≤ u l := by rfl

/-- At unit radius $R = 1$, `investSimplex p 1` coincides with `simplexSet p`. -/
@[simp]
theorem investSimplex_one_eq_simplexSet (p : ℕ) : investSimplex p 1 = simplexSet p := by rfl

/-- For $R > 0$, $u \in \mathrm{investSimplex}\,p\,R$ iff $R⁻¹ • u \in \mathrm{simplexSet}\,p$. -/
theorem mem_investSimplex_iff_smul_mem_simplexSet {p : ℕ} {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin p)} :
    u ∈ investSimplex p R ↔ R⁻¹ • u ∈ simplexSet p := by
  rw [mem_investSimplex_iff, mem_simplexSet_iff, real_inner_smul_right]
  refine ⟨fun ⟨hsum, hnn⟩ ↦ ⟨by rw [hsum, inv_mul_cancel₀ hR.ne'], fun l ↦ ?_⟩,
    fun ⟨hsum, hnn⟩ ↦ ⟨by have := congrArg (R * ·) hsum; field_simp [hR.ne'] at this; linarith,
      fun l ↦ ?_⟩⟩
  · simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.mpr hR.le) (hnn l)
  · have hl := hnn l; simp only [PiLp.smul_apply, smul_eq_mul] at hl
    exact nonneg_of_mul_nonneg_right hl (inv_pos.mpr hR)

/-- For $p \ge 1$ and $R \ge 0$, `investSimplex p R` is nonempty. -/
theorem poplp_nonempty_investSimplex (p : ℕ) [NeZero p] {R : ℝ} (hR : 0 ≤ R) :
    (investSimplex p R).Nonempty := by
  let l₀ : Fin p := ⟨0, NeZero.pos p⟩
  refine ⟨WithLp.toLp 2 (fun l ↦ if l = l₀ then R else 0), ?_⟩
  rw [mem_investSimplex_iff, inner_onesVec_left]
  refine ⟨?_, fun l ↦ ?_⟩
  · simp
  · by_cases hl : l = l₀ <;> simp [hl, hR]

/-- `investSimplex p R` is convex for every $p$ and $R$. -/
theorem poplp_convex_investSimplex (p : ℕ) (R : ℝ) : Convex ℝ (investSimplex p R) := by
  intro x hx y hy a b ha hb hab
  rw [mem_investSimplex_iff] at hx hy ⊢
  refine ⟨?_, fun l ↦ ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx.1, hy.1, ← add_mul,
      hab, one_mul]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.2 l)) (mul_nonneg hb (hy.2 l))

/-- For $R \ge 0$, `investSimplex p R` is compact in $\mathbb{R}^p$. -/
theorem poplp_isCompact_investSimplex (p : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IsCompact (investSimplex p R) := by
  have heq : investSimplex p R =
      {u | ⟪onesVec p, u⟫_ℝ = R} ∩ ⋂ l : Fin p, {u | 0 ≤ u l} := by
    ext u; simp [mem_investSimplex_iff]
  have hclosed : IsClosed (investSimplex p R) := by
    rw [heq]
    exact (isClosed_eq ((innerSL ℝ (onesVec p)).continuous) continuous_const).inter
      (isClosed_iInter fun l ↦ isClosed_le continuous_const (EuclideanSpace.proj l).continuous)
  have hsub : investSimplex p R ⊆ Metric.closedBall 0 (Real.sqrt p * R) := fun u hu ↦ by
    rw [mem_investSimplex_iff, inner_onesVec_left] at hu
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hcoord_le : ∀ l : Fin p, u l ≤ R := fun l ↦ by
      rw [← hu.1]
      exact Finset.single_le_sum (fun k _ ↦ hu.2 k) (Finset.mem_univ l)
    have hsum_le : (∑ l : Fin p, ‖u l‖ ^ 2) ≤ (p : ℝ) * R ^ 2 := by
      calc (∑ l : Fin p, ‖u l‖ ^ 2) ≤ ∑ _ : Fin p, R ^ 2 := Finset.sum_le_sum fun l _ ↦ by
            rw [Real.norm_of_nonneg (hu.2 l)]
            nlinarith [hu.2 l, hcoord_le l]
        _ = (p : ℝ) * R ^ 2 := by simp
    calc Real.sqrt (∑ l : Fin p, ‖u l‖ ^ 2)
        ≤ Real.sqrt ((p : ℝ) * R ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt p * R := by rw [Real.sqrt_mul (Nat.cast_nonneg p), Real.sqrt_sq hR]
  exact (isCompact_closedBall 0 (Real.sqrt p * R)).of_isClosed_subset hclosed hsub

/-- Coordinate pair embedding $(u, \eta) \mapsto (u_0, \dots, u_{p - 1}, \eta) \in
\mathbb{R}^{p + 1}$. -/
noncomputable def poplpPair {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (η : ℝ) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 (Fin.snoc u.ofLp η)

/-- Definitional unfolding of `poplpPair`. -/
theorem poplpPair_def {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (η : ℝ) :
    poplpPair u η = WithLp.toLp 2 (Fin.snoc u.ofLp η) := by rfl

/-- Head-coordinate evaluation of `poplpPair`. -/
@[simp, grind =]
theorem poplpPair_castSucc {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (η : ℝ) (l : Fin p) :
    poplpPair u η l.castSucc = u l := by
  simp [poplpPair]

/-- Last-coordinate evaluation of `poplpPair`. -/
@[simp, grind =]
theorem poplpPair_last {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (η : ℝ) :
    poplpPair u η (Fin.last p) = η := by
  simp [poplpPair]

private lemma headProj_poplpPair {p : ℕ} (u : EuclideanSpace ℝ (Fin p)) (η : ℝ) :
    WithLp.toLp 2 (fun l : Fin p ↦ poplpPair u η l.castSucc) = u := by
  ext l; simp

/-- Maximization objective of `(POPLP)`:
$-C_{\mathrm{pen}} \eta + \omega \min_{\tilde{i} \in [n]} (\langle \beta^{(\tilde{i})}, u \rangle -
\gamma^{(\tilde{i})}) + (1 - \omega) \max_{i \in [n]} (\langle \beta^{(i)}, u \rangle -
\gamma^{(i)})$. -/
noncomputable def poplpMaxObj {p n : ℕ} [NeZero n] (Cpen ω : ℝ)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin (p + 1))) : ℝ :=
  -Cpen * x (Fin.last p) +
    ω * (Finset.univ.inf' Finset.univ_nonempty
      fun i ↦ ⟪β i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ - γ i) +
    (1 - ω) * (Finset.univ.sup' Finset.univ_nonempty
      fun i ↦ ⟪β i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ - γ i)

/-- Definitional unfolding of `poplpMaxObj`. -/
theorem poplpMaxObj_def {p n : ℕ} [NeZero n] (Cpen ω : ℝ)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin (p + 1))) :
    poplpMaxObj Cpen ω β γ x = -Cpen * x (Fin.last p) +
      ω * (Finset.univ.inf' Finset.univ_nonempty
        fun i ↦ ⟪β i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ - γ i) +
      (1 - ω) * (Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ ⟪β i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ - γ i) := by rfl

/-- Minimum-structured `(MS)` translation of `(POPLP)` on $\mathcal{U} \times \mathbb{R}_+
\subseteq \mathbb{R}^{p + 1}$. -/
@[expose]
noncomputable def poplpMSProblem {p n m : ℕ} [NeZero n] (R Cpen ω : ℝ)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) : MSProblem (p + 1) n m where
  baseSet := {x | (WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc) ∈ investSimplex p R ∧
    0 ≤ x (Fin.last p)}
  piece i x := Cpen * x (Fin.last p) +
    ω * (Finset.univ.sup' Finset.univ_nonempty
      fun i' ↦ γ i' - ⟪β i', WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ) +
    (1 - ω) * (γ i - ⟪β i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ)
  constraint j x := ⟪v j, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ - W j - x (Fin.last p)

/-- Base set of `poplpMSProblem`. -/
theorem poplpMSProblem_baseSet {p n m : ℕ} [NeZero n] (R Cpen ω : ℝ)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) :
    (poplpMSProblem R Cpen ω β γ v W).baseSet =
      {x | (WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc) ∈ investSimplex p R ∧
        0 ≤ x (Fin.last p)} := by rfl

/-- Piece evaluation of `poplpMSProblem`. -/
theorem poplpMSProblem_piece {p n m : ℕ} [NeZero n] (R Cpen ω : ℝ)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin (p + 1))) :
    (poplpMSProblem R Cpen ω β γ v W).piece i x =
      Cpen * x (Fin.last p) +
        ω * (Finset.univ.sup' Finset.univ_nonempty
          fun i' ↦ γ i' - ⟪β i', WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ) +
        (1 - ω) * (γ i - ⟪β i, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ) := by rfl

/-- Constraint evaluation of `poplpMSProblem`. -/
theorem poplpMSProblem_constraint {p n m : ℕ} [NeZero n] (R Cpen ω : ℝ)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin (p + 1))) :
    (poplpMSProblem R Cpen ω β γ v W).constraint j x =
      ⟪v j, WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc⟫_ℝ - W j - x (Fin.last p) := by rfl

/-- **Pointwise `(POPLP)`–`(MS)` equivalence**: for $\omega \in [0, 1]$ and any
$x \in \mathbb{R}^{p + 1}$ (including every feasible `poplpPair u η`),
`(poplpMSProblem R Cpen ω β γ v W).minPiece x = -poplpMaxObj Cpen ω β γ x`. -/
theorem poplpMSProblem_minPiece_eq_neg_poplpMaxObj {p n m : ℕ} [NeZero n] (R Cpen : ℝ)
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin (p + 1))) :
    (poplpMSProblem R Cpen ω β γ v W).minPiece x = -poplpMaxObj Cpen ω β γ x := by
  let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc
  have hsup_eq : (Finset.univ.sup' Finset.univ_nonempty fun i' ↦ γ i' - ⟪β i', u⟫_ℝ) =
      -Finset.univ.inf' Finset.univ_nonempty (fun i' ↦ ⟪β i', u⟫_ℝ - γ i') := by
    have hneg : (fun i' ↦ γ i' - ⟪β i', u⟫_ℝ) = fun i' ↦ -(⟪β i', u⟫_ℝ - γ i') := by ext i'; ring
    rw [hneg, bench_finset_sup'_neg]
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i ↦ ⟪β i, u⟫_ℝ - γ i)
    calc (poplpMSProblem R Cpen ω β γ v W).minPiece x
        ≤ (poplpMSProblem R Cpen ω β γ v W).piece i₀ x :=
          (poplpMSProblem R Cpen ω β γ v W).minPiece_le_piece i₀ x
      _ = -poplpMaxObj Cpen ω β γ x := by
          dsimp [poplpMSProblem, poplpMaxObj]
          change Cpen * x (Fin.last p) +
              ω * (Finset.univ.sup' Finset.univ_nonempty fun i' ↦ γ i' - ⟪β i', u⟫_ℝ) +
              (1 - ω) * (γ i₀ - ⟪β i₀, u⟫_ℝ) =
            -(-Cpen * x (Fin.last p) +
              ω * (Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⟪β i, u⟫_ℝ - γ i) +
              (1 - ω) * (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪β i, u⟫_ℝ - γ i))
          rw [hsup_eq, hi₀]; ring
  · rw [MSProblem.le_minPiece_iff]
    intro i
    have hi_le : γ i - ⟪β i, u⟫_ℝ ≥
        -(Finset.univ.sup' Finset.univ_nonempty fun k ↦ ⟪β k, u⟫_ℝ - γ k) := by
      linarith [Finset.le_sup' (fun k ↦ ⟪β k, u⟫_ℝ - γ k) (Finset.mem_univ i)]
    have hmul := mul_le_mul_of_nonneg_left hi_le h1ω
    dsimp [poplpMSProblem, poplpMaxObj]
    change -(-Cpen * x (Fin.last p) +
        ω * (Finset.univ.inf' Finset.univ_nonempty fun k ↦ ⟪β k, u⟫_ℝ - γ k) +
        (1 - ω) * (Finset.univ.sup' Finset.univ_nonempty fun k ↦ ⟪β k, u⟫_ℝ - γ k)) ≤
      Cpen * x (Fin.last p) +
        ω * (Finset.univ.sup' Finset.univ_nonempty fun i' ↦ γ i' - ⟪β i', u⟫_ℝ) +
        (1 - ω) * (γ i - ⟪β i, u⟫_ℝ)
    rw [hsup_eq]; linarith

/-- **Optimal-value maximization equivalence for `(POPLP)`**: for $\omega \in [0, 1]$, minimizing
`poplpMSProblem` equals negating the global supremum of `poplpMaxObj` over `fullFeasible`. -/
theorem poplpMSProblem_optVal_eq_neg_iSup {p n m : ℕ} [NeZero n] (R Cpen : ℝ)
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) :
    (poplpMSProblem R Cpen ω β γ v W).optVal =
      -⨆ x ∈ (poplpMSProblem R Cpen ω β γ v W).fullFeasible,
        (poplpMaxObj Cpen ω β γ x : EReal) := by
  let P := poplpMSProblem R Cpen ω β γ v W
  rw [P.optVal_eq_iInf_fullFeasible]
  refine le_antisymm ?_ (le_iInf₂ fun x hx ↦ ?_)
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    refine iSup₂_le fun x hx ↦ ?_
    rw [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg,
      ← poplpMSProblem_minPiece_eq_neg_poplpMaxObj R Cpen hω β γ v W x]
    exact iInf₂_le x hx
  · rw [poplpMSProblem_minPiece_eq_neg_poplpMaxObj R Cpen hω β γ v W x, EReal.coe_neg,
      EReal.neg_le_neg_iff]
    exact le_iSup₂ (f := fun y (_ : y ∈ P.fullFeasible) ↦ (poplpMaxObj Cpen ω β γ y : EReal)) x hx

/-- For $\omega \in [0, 1]$, `poplpMSProblem R Cpen ω β γ v W` satisfies
`HasConvexContinuousPieces`. -/
theorem hasConvexContinuousPieces_poplpMSProblem {p n m : ℕ} [NeZero n] (R Cpen : ℝ)
    {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) :
    HasConvexContinuousPieces (poplpMSProblem R Cpen ω β γ v W) := by
  rw [hasConvexContinuousPieces_iff]
  let lastCLM : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last p)
  let affPiece : Fin n → EuclideanSpace ℝ (Fin (p + 1)) → ℝ :=
    fun k x ↦ (-((innerSL ℝ (β k)).comp (benchHeadCLM p))) x + γ k
  have haff_cont : ∀ k, Continuous (affPiece k) := fun k ↦
    ((-(innerSL ℝ (β k)).comp (benchHeadCLM p)).continuous).add continuous_const
  have haff_cvx : ∀ k, ConvexOn ℝ Set.univ (affPiece k) := fun k ↦
    bench_convexOn_univ_affine (-((innerSL ℝ (β k)).comp (benchHeadCLM p))) (γ k)
  have hsup_cont : Continuous (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
      fun k ↦ affPiece k x) :=
    bench_continuous_finset_sup' Finset.univ_nonempty fun k _ ↦ haff_cont k
  have hsup_cvx : ConvexOn ℝ Set.univ (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
      fun k ↦ affPiece k x) :=
    bench_convexOn_finset_sup' Finset.univ_nonempty fun k _ ↦ haff_cvx k
  intro i
  let Li : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ :=
    Cpen • lastCLM - (1 - ω) • ((innerSL ℝ (β i)).comp (benchHeadCLM p))
  have heq : (poplpMSProblem R Cpen ω β γ v W).piece i =
      fun x ↦ (Li x + (1 - ω) * γ i) +
        ω * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ affPiece k x) := by
    have hLi : ∀ x, Li x =
        Cpen * x (Fin.last p) - (1 - ω) * ⟪β i, WithLp.toLp 2 (fun l ↦ x l.castSucc)⟫_ℝ :=
      fun _ ↦ rfl
    have haff : ∀ k y, affPiece k y =
        γ k - ⟪β k, WithLp.toLp 2 (fun l ↦ y l.castSucc)⟫_ℝ := fun k y ↦ by
      change -⟪β k, WithLp.toLp 2 (fun l ↦ y l.castSucc)⟫_ℝ + γ k = _; ring
    ext x; rw [hLi]; dsimp [poplpMSProblem]
    simp_rw [haff]; ring
  refine ⟨Set.univ, Set.subset_univ _, convex_univ, ?_, ?_⟩
  · rw [heq]
    exact ((Li.continuous.add continuous_const).add
      (continuous_const.mul hsup_cont)).continuousOn
  · rw [heq]
    exact (bench_convexOn_univ_affine Li ((1 - ω) * γ i)).add (hsup_cvx.smul hω.1)

/-- **Convexity collapse at $\omega = 1$**: when $\omega = 1$, all $n$ pieces of `poplpMSProblem`
coincide with a single convex function on $\mathbb{R}^{p + 1}$, and `poplpMaxObj` is concave on
$\mathcal{U} \times \mathbb{R}_+$. -/
theorem poplpMSProblem_omega_one_convex {p n m : ℕ} [NeZero n] (R Cpen : ℝ)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) :
    (∀ i i' : Fin n, (poplpMSProblem R Cpen 1 β γ v W).piece i =
        (poplpMSProblem R Cpen 1 β γ v W).piece i') ∧
      ConvexOn ℝ Set.univ (poplpMSProblem R Cpen 1 β γ v W).minPiece ∧
      ConcaveOn ℝ (poplpMSProblem R Cpen 1 β γ v W).baseSet (poplpMaxObj Cpen 1 β γ) := by
  let P := poplpMSProblem R Cpen 1 β γ v W
  have hsame : ∀ i i' : Fin n, P.piece i = P.piece i' := fun i i' ↦ by
    ext x; simp [P, poplpMSProblem]
  have i₀ : Fin n := ⟨0, NeZero.pos n⟩
  have hmin_eq : P.minPiece = P.piece i₀ := by
    ext x
    refine le_antisymm (P.minPiece_le_piece i₀ x) ?_
    rw [MSProblem.le_minPiece_iff]
    intro i; rw [hsame i i₀]
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hcvxP := hasConvexContinuousPieces_poplpMSProblem R Cpen h1 β γ v W
  have hcvx_base : Convex ℝ P.baseSet := by
    intro x hx y hy a b ha hb hab
    refine ⟨poplp_convex_investSimplex p R hx.1 hy.1 ha hb hab, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  refine ⟨hsame, ?_, ?_⟩
  · rw [hmin_eq]
    let lastCLM : EuclideanSpace ℝ (Fin (p + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last p)
    let affPiece : Fin n → EuclideanSpace ℝ (Fin (p + 1)) → ℝ :=
      fun k x ↦ (-((innerSL ℝ (β k)).comp (benchHeadCLM p))) x + γ k
    have hsup_cvx : ConvexOn ℝ Set.univ (fun x ↦ Finset.univ.sup' Finset.univ_nonempty
        fun k ↦ affPiece k x) :=
      bench_convexOn_finset_sup' Finset.univ_nonempty fun k _ ↦
        bench_convexOn_univ_affine (-((innerSL ℝ (β k)).comp (benchHeadCLM p))) (γ k)
    have heq0 : P.piece i₀ = fun x ↦ (Cpen • lastCLM) x + 0 +
        Finset.univ.sup' Finset.univ_nonempty (fun k ↦ affPiece k x) := by
      have haff : ∀ k y, affPiece k y =
          γ k - ⟪β k, WithLp.toLp 2 (fun l ↦ y l.castSucc)⟫_ℝ := fun k y ↦ by
        change -⟪β k, WithLp.toLp 2 (fun l ↦ y l.castSucc)⟫_ℝ + γ k = _; ring
      ext x
      have hL : (Cpen • lastCLM) x = Cpen * x (Fin.last p) := rfl
      rw [hL]; dsimp [P, poplpMSProblem]; simp_rw [haff]; ring
    rw [heq0]
    exact (bench_convexOn_univ_affine (Cpen • lastCLM) 0).add hsup_cvx
  · have hmax_eq : poplpMaxObj Cpen 1 β γ = fun x ↦ -P.minPiece x := by
      ext x
      rw [poplpMSProblem_minPiece_eq_neg_poplpMaxObj R Cpen h1 β γ v W x, neg_neg]
    have hcvx_min_base : ConvexOn ℝ P.baseSet P.minPiece := by
      rw [hmin_eq]
      exact hcvxP.convexOn_baseSet hcvx_base i₀
    rw [hmax_eq]
    exact hcvx_min_base.neg

/-- **Monotonicity of `(POPLP)` optimal value in the trade-off parameter $\omega$**: for fixed
problem parameters and $\omega_1 \le \omega_2$,
`(poplpMSProblem R Cpen ω₁ β γ v W).optVal ≤ (poplpMSProblem R Cpen ω₂ β γ v W).optVal`. -/
theorem poplpMSProblem_optVal_mono_omega {p n m : ℕ} [NeZero n] (R Cpen : ℝ)
    {ω₁ ω₂ : ℝ} (hω : ω₁ ≤ ω₂)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) :
    (poplpMSProblem R Cpen ω₁ β γ v W).optVal ≤
      (poplpMSProblem R Cpen ω₂ β γ v W).optVal := by
  let P₁ := poplpMSProblem R Cpen ω₁ β γ v W
  let P₂ := poplpMSProblem R Cpen ω₂ β γ v W
  have hfeas_eq : P₁.fullFeasible = P₂.fullFeasible := rfl
  rw [P₁.optVal_eq_iInf_fullFeasible, P₂.optVal_eq_iInf_fullFeasible, hfeas_eq]
  refine iInf₂_mono fun x _ ↦ EReal.coe_le_coe_iff.mpr ?_
  rw [MSProblem.le_minPiece_iff]
  intro i
  calc P₁.minPiece x ≤ P₁.piece i x := P₁.minPiece_le_piece i x
    _ ≤ P₂.piece i x := by
        let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc
        let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i' ↦ γ i' - ⟪β i', u⟫_ℝ
        have hM : γ i - ⟪β i, u⟫_ℝ ≤ M :=
          Finset.le_sup' (fun i' ↦ γ i' - ⟪β i', u⟫_ℝ) (Finset.mem_univ i)
        have hdiff : 0 ≤ (ω₂ - ω₁) * (M - (γ i - ⟪β i, u⟫_ℝ)) :=
          mul_nonneg (sub_nonneg.mpr hω) (sub_nonneg.mpr hM)
        dsimp [P₁, P₂, poplpMSProblem]
        change Cpen * x (Fin.last p) + ω₁ * M + (1 - ω₁) * (γ i - ⟪β i, u⟫_ℝ) ≤
          Cpen * x (Fin.last p) + ω₂ * M + (1 - ω₂) * (γ i - ⟪β i, u⟫_ℝ)
        linarith

/-- Specialization of `poplpMSProblem_optVal_mono_omega` comparing the optimistic setting
($\omega = 0$) and the equal-weight setting ($\omega = 1 / 2$). -/
theorem poplpMSProblem_optVal_zero_le_half {p n m : ℕ} [NeZero n] (R Cpen : ℝ)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) :
    (poplpMSProblem R Cpen 0 β γ v W).optVal ≤
      (poplpMSProblem R Cpen (1 / 2) β γ v W).optVal :=
  poplpMSProblem_optVal_mono_omega R Cpen (by norm_num) β γ v W

/-- **Unconditional existence of a `FullSubproblemOracle` for `(POPLP)`**: whenever $p, n \ge 1$,
$R > 0$, and $C_{\mathrm{pen}} > 0$, compactness of `investSimplex p R` and strict monotonicity of
every piece in $\eta \ge 0$ guarantee `Nonempty (FullSubproblemOracle (poplpMSProblem ...))`. -/
theorem nonempty_fullSubproblemOracle_poplpMSProblem {p n m : ℕ} [NeZero p] [NeZero n]
    {R Cpen : ℝ} (hR : 0 < R) (hC : 0 < Cpen) (ω : ℝ)
    (β : Fin n → EuclideanSpace ℝ (Fin p)) (γ : Fin n → ℝ)
    (v : Fin m → EuclideanSpace ℝ (Fin p)) (W : Fin m → ℝ) :
    Nonempty (FullSubproblemOracle (poplpMSProblem R Cpen ω β γ v W)) := by
  classical
  let P := poplpMSProblem R Cpen ω β γ v W
  let ηEnv : Finset (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ := fun S u ↦
    if hS : S.Nonempty then max 0 (S.sup' hS fun j ↦ ⟪v j, u⟫_ℝ - W j) else 0
  have hη_cont : ∀ S : Finset (Fin m), Continuous (ηEnv S) := fun S ↦ by
    dsimp [ηEnv]
    split_ifs with hS
    · exact continuous_const.max (bench_continuous_finset_sup' hS fun j _ ↦
        ((innerSL ℝ (v j)).continuous).sub continuous_const)
    · exact continuous_const
  have hpair_feas : ∀ (S : Finset (Fin m)) {u : EuclideanSpace ℝ (Fin p)},
      u ∈ investSimplex p R → poplpPair u (ηEnv S u) ∈ P.feasibleSet S := fun S {u} hu ↦ by
    rw [MSProblem.mem_feasibleSet_iff]
    refine ⟨⟨by simpa [P, poplpMSProblem] using hu, ?_⟩, fun j hj ↦ ?_⟩
    · dsimp [P, poplpMSProblem, ηEnv]
      split_ifs
      · simp only [poplpPair_last]; exact le_max_left 0 _
      · simp
    · have hSne : S.Nonempty := ⟨j, hj⟩
      simp only [P, poplpMSProblem, headProj_poplpPair, poplpPair_last, ηEnv, hSne, ↓reduceDIte]
      have hj_le := Finset.le_sup' (fun k ↦ ⟪v k, u⟫_ℝ - W k) hj
      linarith [le_max_right 0 (S.sup' hSne fun k ↦ ⟪v k, u⟫_ℝ - W k)]
  have hη_le_of_mem : ∀ {S : Finset (Fin m)} {x : EuclideanSpace ℝ (Fin (p + 1))},
      x ∈ P.feasibleSet S →
        ηEnv S (WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc) ≤ x (Fin.last p) :=
    fun {S x} hx ↦ by
      rw [MSProblem.mem_feasibleSet_iff] at hx
      dsimp [ηEnv]
      split_ifs with hS
      · refine max_le hx.1.2 (Finset.sup'_le hS _ fun j hj ↦ ?_)
        have hjc := hx.2 j hj
        dsimp [P, poplpMSProblem] at hjc
        linarith
      · exact hx.1.2
  have hex : ∀ (H : Finset (Fin n)) (hH : H.Nonempty) (S : Finset (Fin m)),
      ∃ xStar ∈ P.feasibleSet S,
        ∀ x ∈ P.feasibleSet S,
          (H.inf' hH fun i ↦ P.piece i xStar) ≤ H.inf' hH fun i ↦ P.piece i x := fun H hH S ↦ by
    let ψ : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦
      H.inf' hH fun i ↦ P.piece i (poplpPair u (ηEnv S u))
    have hcont_piece : ∀ i : Fin n,
        Continuous (fun u : EuclideanSpace ℝ (Fin p) ↦ P.piece i (poplpPair u (ηEnv S u))) :=
      fun i ↦ by
        have hfn : (fun u : EuclideanSpace ℝ (Fin p) ↦ P.piece i (poplpPair u (ηEnv S u))) =
            fun u ↦ Cpen * ηEnv S u +
              ω * (Finset.univ.sup' Finset.univ_nonempty fun i' ↦ γ i' - ⟪β i', u⟫_ℝ) +
              (1 - ω) * (γ i - ⟪β i, u⟫_ℝ) := by
          ext u; simp [P, poplpMSProblem]
        rw [hfn]
        exact ((continuous_const.mul (hη_cont S)).add
          (continuous_const.mul (bench_continuous_finset_sup' Finset.univ_nonempty fun i' _ ↦
            continuous_const.sub (innerSL ℝ (β i')).continuous))).add
          (continuous_const.mul (continuous_const.sub (innerSL ℝ (β i)).continuous))
    have hcont_ψ : Continuous ψ := bench_continuous_finset_inf' hH fun i _ ↦ hcont_piece i
    obtain ⟨uStar, huStar, hmin⟩ := (poplp_isCompact_investSimplex p hR.le).exists_isMinOn
      (poplp_nonempty_investSimplex p hR.le) hcont_ψ.continuousOn
    refine ⟨poplpPair uStar (ηEnv S uStar), hpair_feas S huStar, fun x hx ↦ ?_⟩
    let u : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun l : Fin p ↦ x l.castSucc
    have hu_mem : u ∈ investSimplex p R := (P.mem_feasibleSet_iff.mp hx).1.1
    have hη_le := hη_le_of_mem hx
    calc (H.inf' hH fun i ↦ P.piece i (poplpPair uStar (ηEnv S uStar)))
        ≤ ψ u := hmin hu_mem
      _ ≤ H.inf' hH fun i ↦ P.piece i x := by
          refine Finset.le_inf' hH _ fun i hi ↦ ?_
          have hi_le := Finset.inf'_le (fun k ↦ P.piece k (poplpPair u (ηEnv S u))) hi
          have hmon : P.piece i (poplpPair u (ηEnv S u)) ≤ P.piece i x := by
            have hdiff : P.piece i x - P.piece i (poplpPair u (ηEnv S u)) =
                Cpen * (x (Fin.last p) - ηEnv S u) := by
              simp only [P, poplpMSProblem, headProj_poplpPair, poplpPair_last]
              ring
            have hpos : 0 ≤ Cpen * (x (Fin.last p) - ηEnv S u) :=
              mul_nonneg hC.le (sub_nonneg.mpr hη_le)
            linarith
          exact hi_le.trans hmon
  obtain ⟨u₀, _⟩ := poplp_nonempty_investSimplex p hR.le
  let minMap : Finset (Fin n) → Finset (Fin m) → EuclideanSpace ℝ (Fin (p + 1)) := fun H S ↦
    if hH : H.Nonempty then (hex H hH S).choose else poplpPair u₀ (ηEnv S u₀)
  refine ⟨⟨minMap, fun {H} hH S ↦ ?_, fun {H} hH S x hx ↦ ?_⟩⟩
  · dsimp [minMap]; split_ifs; exact (hex H hH S).choose_spec.1
  · dsimp [minMap]; split_ifs; exact (hex H hH S).choose_spec.2 x hx

/-! ### 3. Timestamp-Aligned Trace Aggregation and Early-Timestamp Phenomenon -/

/-- Subset of repetitions $r \in [N_{\mathrm{rep}}]$ that have recorded at least one tuple on or
before timestamp $\tau$ (`tFirst r ≤ τ`). -/
noncomputable def activeRepsAt {Nrep : ℕ} (tFirst : Fin Nrep → ℝ) (τ : ℝ) : Finset (Fin Nrep) :=
  @Finset.filter (Fin Nrep) (fun r ↦ tFirst r ≤ τ) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `activeRepsAt`. -/
theorem activeRepsAt_def {Nrep : ℕ} (tFirst : Fin Nrep → ℝ) (τ : ℝ) :
    activeRepsAt tFirst τ =
      @Finset.filter (Fin Nrep) (fun r ↦ tFirst r ≤ τ) (Classical.decPred _) Finset.univ := by
  rfl

/-- Membership characterization for `activeRepsAt`. -/
@[simp, grind =]
theorem mem_activeRepsAt_iff {Nrep : ℕ} {tFirst : Fin Nrep → ℝ} {τ : ℝ} {r : Fin Nrep} :
    r ∈ activeRepsAt tFirst τ ↔ tFirst r ≤ τ := by simp [activeRepsAt]

/-- Sample mean of the latest recorded primal upper bounds $\hat{F}_r(\tau)$ across all repetitions
that have recorded at least one tuple by timestamp $\tau$. -/
noncomputable def aggUpperBoundAt {Nrep : ℕ} (tFirst : Fin Nrep → ℝ)
    (fHatTrace : Fin Nrep → ℝ → ℝ) (τ : ℝ) : ℝ :=
  ((activeRepsAt tFirst τ).card : ℝ)⁻¹ * ∑ r ∈ activeRepsAt tFirst τ, fHatTrace r τ

/-- Definitional unfolding of `aggUpperBoundAt`. -/
theorem aggUpperBoundAt_def {Nrep : ℕ} (tFirst : Fin Nrep → ℝ)
    (fHatTrace : Fin Nrep → ℝ → ℝ) (τ : ℝ) :
    aggUpperBoundAt tFirst fHatTrace τ =
      ((activeRepsAt tFirst τ).card : ℝ)⁻¹ * ∑ r ∈ activeRepsAt tFirst τ, fHatTrace r τ := by
  rfl

/-- Once all $N_{\mathrm{rep}}$ repetitions have recorded by $\tau_1$ (`∀ r, tFirst r ≤ τ₁`), if
each repetition's upper-bound trace is nonincreasing on $[t_{\mathrm{first}}(r), \infty)$, then the
aggregated mean upper bound cannot deteriorate at any later timestamp $\tau_2 \ge \tau_1$. -/
theorem aggUpperBoundAt_antitone_of_all_active {Nrep : ℕ} {tFirst : Fin Nrep → ℝ}
    {fHatTrace : Fin Nrep → ℝ → ℝ}
    (hanti : ∀ r, AntitoneOn (fHatTrace r) (Set.Ici (tFirst r)))
    {τ₁ τ₂ : ℝ} (hall : ∀ r : Fin Nrep, tFirst r ≤ τ₁) (hle : τ₁ ≤ τ₂) :
    aggUpperBoundAt tFirst fHatTrace τ₂ ≤ aggUpperBoundAt tFirst fHatTrace τ₁ := by
  have hact₁ : activeRepsAt tFirst τ₁ = Finset.univ := by ext r; simp [hall r]
  have hact₂ : activeRepsAt tFirst τ₂ = Finset.univ := by ext r; simp [(hall r).trans hle]
  rw [aggUpperBoundAt_def, aggUpperBoundAt_def, hact₁, hact₂]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) (by positivity)
  exact hanti r (hall r) ((hall r).trans hle) hle

/-- **Early-timestamp deterioration phenomenon**: there exist $N_{\mathrm{rep}} = 2$ repetitions
whose individual primal upper-bound traces are monotonically nonincreasing after their first
recorded times $0 < t_{\mathrm{first}}(0) \le \tau_1 < t_{\mathrm{first}}(1) \le \tau_2$, yet
because repetition `1` has not recorded at $\tau_1$ and enters at $\tau_2$ with a worse primal
value, the active-repetition sample mean strictly deteriorates ($\hat{F}_{\mathrm{avg}}(\tau_1) <
\hat{F}_{\mathrm{avg}}(\tau_2)$). -/
theorem exists_aggUpperBoundAt_deterioration_early_timestamp :
    ∃ (tFirst : Fin 2 → ℝ) (fHatTrace : Fin 2 → ℝ → ℝ) (τ₁ τ₂ : ℝ),
      0 < τ₁ ∧ τ₁ < τ₂ ∧
      (∀ r, AntitoneOn (fHatTrace r) (Set.Ici (tFirst r))) ∧
      (activeRepsAt tFirst τ₁).Nonempty ∧ (activeRepsAt tFirst τ₁).card < 2 ∧
      aggUpperBoundAt tFirst fHatTrace τ₁ < aggUpperBoundAt tFirst fHatTrace τ₂ := by
  let tFirst : Fin 2 → ℝ := fun r ↦ if r = 0 then 1 else 2
  let fHatTrace : Fin 2 → ℝ → ℝ := fun r _ ↦ if r = 0 then 1 else 5
  refine ⟨tFirst, fHatTrace, 1, 2, zero_lt_one, one_lt_two,
    fun r _ _ _ _ _ ↦ le_rfl, ?_, ?_, ?_⟩
  · exact ⟨0, by simp [tFirst]⟩
  · have hact1 : activeRepsAt tFirst 1 = {0} := by
      ext r; fin_cases r <;> simp [tFirst]
    rw [hact1]; simp
  · have hact1 : activeRepsAt tFirst 1 = {0} := by
      ext r; fin_cases r <;> simp [tFirst]
    have hact2 : activeRepsAt tFirst 2 = {0, 1} := by
      ext r; fin_cases r <;> simp [tFirst]
    rw [aggUpperBoundAt_def, aggUpperBoundAt_def, hact1, hact2]
    norm_num [fHatTrace]

end Papers.arxiv_2412_04625
