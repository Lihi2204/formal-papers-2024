module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2406_00458.IntegratedSemigroup
public import Papers.arxiv_2406_00458.GlobalMildApriori

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Global Mild Solutions for the Pancreatic Advection--Diffusion PDE System (Theorem 2.1)

Formalizes global `[0, ∞)` existence and uniqueness of mild solutions for Theorem 2.1
(`PancModel_v04-2019.tex:307`) on the concrete advection--diffusion operators constructed in
`AdvDiffResolvent.lean`, `AdvDiffSemigroup.lean`, and `IntegratedSemigroup.lean`.

## Main declarations

* `Papers.arxiv_2406_00458.reactionMap_mem_spaceYBC_of_periodic`,
  `Papers.arxiv_2406_00458.advDiffSemigroup_eq_decoupled`,
  `Papers.arxiv_2406_00458.existsUnique_global_mildSolution_periodic`: exact periodic
  (`α₁ = α₂ = 1`) global `[0, ∞)` mild solution theory on `SpaceYBC p`.
* `Papers.arxiv_2406_00458.reactionMap_not_invariant_spaceYBC`: counterexample showing
  `SpaceYBC tableOneParams` is not invariant under `reactionMap tableOneParams` when `α₂ > 1`.
* `Papers.arxiv_2406_00458.IsAdvDiffDuhamelMildSol`,
  `Papers.arxiv_2406_00458.IsAdvDiffIntegratedMildSol`,
  `Papers.arxiv_2406_00458.isAdvDiffDuhamelMildSol_implies_integrated`,
  `Papers.arxiv_2406_00458.isAdvDiffDuhamelMildSol_iff_semilinear_of_periodic`,
  `Papers.arxiv_2406_00458.unique_advDiffDuhamelMildSol`,
  `Papers.arxiv_2406_00458.existsUnique_global_advDiffDuhamelMildSol`,
  `Papers.arxiv_2406_00458.integratedMildSol_init_mem_spaceYBC`: general `[0, ∞)` mild
  well-posedness and classical integrated PDE characterization for all `p : Params` (`α₁, α₂ ≥ 1`)
  and arbitrary `u₀ : SpaceYBC p` without sign restrictions.
* `Papers.arxiv_2406_00458.tableOne_global_mildSolution_nonvacuous`,
  `Papers.arxiv_2406_00458.tableOne_global_mildSolution_negative_init_witness`,
  `Papers.arxiv_2406_00458.periodic_global_mildSolution_witness`: concrete global `[0, ∞)`
  witnesses for Table 1 parameters (positive and negative initial data) and periodic parameters.

## Axioms

Standard Lean axioms only.
-/

public section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

/-! ### 1. Exact periodic global mild solution (`α₁ = 1 ∧ α₂ = 1`) -/

private lemma spaceYBCIncl_eq_toLp (p : Params) (u : SpaceYBC p) :
    spaceYBCIncl p u = WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1) :=
  WithLp.ofLp_injective 2 (Prod.ext (spaceYBCIncl_apply_fst p u) (spaceYBCIncl_apply_snd p u))

/-- When `α₁ = 1` and `α₂ = 1`, the Nemytskii reaction map `reactionMap p` maps every
boundary-compatible pair `u : SpaceYBC p` back into `SpaceYBC p`. -/
theorem reactionMap_mem_spaceYBC_of_periodic (p : Params) (hper : p.α₁ = 1 ∧ p.α₂ = 1)
    (u : SpaceYBC p) :
    (reactionMap p (spaceYBCIncl p u)).ofLp.1 ∈ spaceXBCSubmodule p.L p.α₁ p.hL ∧
    (reactionMap p (spaceYBCIncl p u)).ofLp.2 ∈ spaceXBCSubmodule p.L p.α₂ p.hL := by
  let x₀ : Domain p.L := ⟨0, left_mem_Icc.mpr p.hL.le⟩
  let xL : Domain p.L := ⟨p.L, right_mem_Icc.mpr p.hL.le⟩
  have hu1 : u.ofLp.1.1 xL = u.ofLp.1.1 x₀ := by
    have h := (mem_spaceXBCSubmodule_iff.mp u.ofLp.1.2)
    simpa only [x₀, xL, hper.1, one_mul] using h
  have hu2 : u.ofLp.2.1 xL = u.ofLp.2.1 x₀ := by
    have h := (mem_spaceXBCSubmodule_iff.mp u.ofLp.2.2)
    simpa only [x₀, xL, hper.2, one_mul] using h
  rw [mem_spaceXBCSubmodule_iff, mem_spaceXBCSubmodule_iff]
  refine ⟨?_, ?_⟩
  · change p.gIn - p.a * (spaceYBCIncl p u).ofLp.1 xL * (spaceYBCIncl p u).ofLp.2 xL =
      p.α₁ * (p.gIn - p.a * (spaceYBCIncl p u).ofLp.1 x₀ * (spaceYBCIncl p u).ofLp.2 x₀)
    simp only [spaceYBCIncl_apply_fst, spaceYBCIncl_apply_snd, hu1, hu2, hper.1, one_mul]
  · change hillSecretion p ((spaceYBCIncl p u).ofLp.1 xL) -
        p.dI * (spaceYBCIncl p u).ofLp.2 xL =
      p.α₂ * (hillSecretion p ((spaceYBCIncl p u).ofLp.1 x₀) -
        p.dI * (spaceYBCIncl p u).ofLp.2 x₀)
    simp only [spaceYBCIncl_apply_fst, spaceYBCIncl_apply_snd, hu1, hu2, hper.2, one_mul]

/-- `advDiffSemigroup p hε` coincides definitionally and extensionally with the decoupled product
semigroup of the two scalar advection--diffusion semigroups. -/
theorem advDiffSemigroup_eq_decoupled (p : Params) {ε : ℝ} (hε : 0 < ε) :
    advDiffSemigroup p hε = decoupledSemigroup
      (advDiffScalarSemigroup hε p.hc p.hL p.hα₁)
      (advDiffScalarSemigroup hε p.hc p.hL p.hα₂) := by
  ext t u : 2
  exact WithLp.ofLp_injective 2 <| Prod.ext
    (by rw [advDiffSemigroup_apply_fst, decoupledSemigroup_apply_fst])
    (by rw [advDiffSemigroup_apply_snd, decoupledSemigroup_apply_snd])

/-- Product-pair form of `reactionMap_mem_spaceYBC_of_periodic` matching `reactionMapSubspace`. -/
lemma reactionMap_mem_spaceYBC_of_periodic_toLp (p : Params) (hper : p.α₁ = 1 ∧ p.α₂ = 1)
    (u : SpaceYBC p) :
    (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.1 ∈
        spaceXBCSubmodule p.L p.α₁ p.hL ∧
      (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.2 ∈
        spaceXBCSubmodule p.L p.α₂ p.hL := by
  have h := reactionMap_mem_spaceYBC_of_periodic p hper u
  rwa [← spaceYBCIncl_eq_toLp p u]

/-- **Exact periodic global mild solution (`α₁ = 1 ∧ α₂ = 1`)**: for any periodic parameter set
`p` (`p.α₁ = 1 ∧ p.α₂ = 1`), any `ε > 0`, and any initial state `u₀ : SpaceYBC p` (without sign
restrictions), there exists a unique global semilinear mild solution `u : ℝ → SpaceYBC p` on
`[0, ∞)` driven by `advDiffSemigroup p hε`. -/
theorem existsUnique_global_mildSolution_periodic (p : Params) (hper : p.α₁ = 1 ∧ p.α₂ = 1)
    {ε : ℝ} (hε : 0 < ε) (u₀ : SpaceYBC p) :
    ∃ u : ℝ → SpaceYBC p,
      (∀ T : ℝ, 0 ≤ T →
        FractionalEvolution.IsSemilinearMildSolutionOn (advDiffSemigroup p hε)
          (reactionMapSubspace p (reactionMap_mem_spaceYBC_of_periodic_toLp p hper)) u₀ T u) ∧
      ∀ T : ℝ, 0 ≤ T → ∀ v : ℝ → SpaceYBC p,
        FractionalEvolution.IsSemilinearMildSolutionOn (advDiffSemigroup p hε)
          (reactionMapSubspace p (reactionMap_mem_spaceYBC_of_periodic_toLp p hper)) u₀ T v →
            Set.EqOn v u (Set.Icc 0 T) := by
  let : CompleteSpace (SpaceXBC p.L p.α₁ p.hL) := instCompleteSpaceSpaceXBC p.L p.α₁ p.hL
  let : CompleteSpace (SpaceXBC p.L p.α₂ p.hL) := instCompleteSpaceSpaceXBC p.L p.α₂ p.hL
  rw [advDiffSemigroup_eq_decoupled p hε]
  exact existsUnique_global_mildSolution_of_decoupled_subspace p
    (reactionMap_mem_spaceYBC_of_periodic_toLp p hper)
    (advDiffScalarSemigroup hε p.hc p.hL p.hα₁)
    (advDiffScalarSemigroup hε p.hc p.hL p.hα₂) u₀

/-! ### 2. Non-invariance of `SpaceYBC` when `α₂ > 1` -/

/-- **Non-invariance of `SpaceYBC` for `α₂ > 1`**: for `tableOneParams` (`α₁ = 1`, `α₂ = 2`), the
constant pair `G ≡ 1, I ≡ 0` belongs to `SpaceYBC tableOneParams`, yet its reaction image
`(reactionMap tableOneParams (spaceYBCIncl tableOneParams u₀)).ofLp.2` takes equal nonzero values
`15 / 82` at `x = 0` and `x = L`, violating `I_react(L) = 2 I_react(0)`. -/
theorem reactionMap_not_invariant_spaceYBC :
    ∃ u₀ : SpaceYBC tableOneParams,
      (reactionMap tableOneParams (spaceYBCIncl tableOneParams u₀)).ofLp.2 ∉
        spaceXBCSubmodule tableOneParams.L tableOneParams.α₂ tableOneParams.hL := by
  let g₀ : SpaceXBC tableOneParams.L tableOneParams.α₁ tableOneParams.hL :=
    ⟨BoundedContinuousFunction.const (Domain tableOneParams.L) 1, by
      rw [mem_spaceXBCSubmodule_iff]
      have h1 : tableOneParams.α₁ = 1 := rfl
      simp [h1]⟩
  let i₀ : SpaceXBC tableOneParams.L tableOneParams.α₂ tableOneParams.hL :=
    ⟨BoundedContinuousFunction.const (Domain tableOneParams.L) 0, by
      rw [mem_spaceXBCSubmodule_iff]
      simp⟩
  let u₀ : SpaceYBC tableOneParams := WithLp.toLp 2 (g₀, i₀)
  refine ⟨u₀, fun hmem ↦ ?_⟩
  rw [mem_spaceXBCSubmodule_iff] at hmem
  have hval : ∀ x : Domain tableOneParams.L,
      (reactionMap tableOneParams (spaceYBCIncl tableOneParams u₀)).ofLp.2 x =
        hillSecretion tableOneParams 1 - tableOneParams.dI * 0 := fun x ↦ by
    change hillSecretion tableOneParams ((spaceYBCIncl tableOneParams u₀).ofLp.1 x) -
      tableOneParams.dI * ((spaceYBCIncl tableOneParams u₀).ofLp.2 x) = _
    simp only [spaceYBCIncl_apply_fst, spaceYBCIncl_apply_snd]
    rfl
  rw [hval, hval] at hmem
  have hhill_pos : 0 < hillSecretion tableOneParams 1 := by
    rw [hillSecretion_def]
    have hσ : (0 : ℝ) < tableOneParams.σ := tableOneParams.hσ
    have hb : (0 : ℝ) < tableOneParams.b := tableOneParams.hb
    positivity
  have hα₂ : tableOneParams.α₂ = 2 := rfl
  rw [hα₂] at hmem
  linarith

/-! ### 3. General global `[0, ∞)` mild solution for all `p : Params` -/

/-- Integrated-semigroup Duhamel mild solution predicate on `[0, T]` for the non-densely defined
pancreatic advection--diffusion PDE system on `SpaceYBC p`:
`u` is continuous on `[0, T]` and satisfies
`u(t) = S(t) u₀ + (W *' (f ∘ ι ∘ u))(t)` for all `t ∈ [0, T]`. -/
def IsAdvDiffDuhamelMildSol (p : Params) {ε : ℝ} (hε : 0 < ε) (u₀ : SpaceYBC p)
    (T : ℝ) (u : ℝ → SpaceYBC p) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      u t = (advDiffSemigroup p hε).realOperator t u₀ +
        advDiffIntegratedConv p hε (fun τ ↦ reactionMap p (spaceYBCIncl p (u τ))) t

/-- Equational unfolding of `IsAdvDiffDuhamelMildSol`. -/
theorem isAdvDiffDuhamelMildSol_def (p : Params) {ε : ℝ} (hε : 0 < ε) (u₀ : SpaceYBC p)
    (T : ℝ) (u : ℝ → SpaceYBC p) :
    IsAdvDiffDuhamelMildSol p hε u₀ T u =
      (ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          u t = (advDiffSemigroup p hε).realOperator t u₀ +
            advDiffIntegratedConv p hε (fun τ ↦ reactionMap p (spaceYBCIncl p (u τ))) t) := by
  rw [IsAdvDiffDuhamelMildSol]

/-- Logical unfolding of `IsAdvDiffDuhamelMildSol`. -/
@[simp, grind =]
theorem isAdvDiffDuhamelMildSol_iff {p : Params} {ε : ℝ} {hε : 0 < ε} {u₀ : SpaceYBC p}
    {T : ℝ} {u : ℝ → SpaceYBC p} :
    IsAdvDiffDuhamelMildSol p hε u₀ T u ↔
      ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          u t = (advDiffSemigroup p hε).realOperator t u₀ +
            advDiffIntegratedConv p hε (fun τ ↦ reactionMap p (spaceYBCIncl p (u τ))) t :=
  Iff.rfl

/-- Classical integrated PDE mild solution predicate on `[0, T]`: `u` is continuous on `[0, T]`
and for every `t ∈ [0, T]`, the time integral `U(t) = ∫₀ᵗ u(s) ds` is twice differentiable on
`[0, L]` in each component, satisfies `U₁(L) = α₁ U₁(0)`, `U₁'(L) = U₁'(0)`,
`U₂(L) = α₂ U₂(0)`, `U₂'(L) = U₂'(0)`, and satisfies the integrated PDE
`u(t) = u₀ + (ε ∂_{xx} - c ∂_x) U(t) + ∫₀ᵗ f(u(τ)) dτ`. -/
def IsAdvDiffIntegratedMildSol (p : Params) {ε : ℝ} (_hε : 0 < ε) (u₀ : SpaceYBC p)
    (T : ℝ) (u : ℝ → SpaceYBC p) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      let U := ∫ s in (0 : ℝ)..t, u s
      let R := ∫ τ in (0 : ℝ)..t, reactionMap p (spaceYBCIncl p (u τ))
      (∃ U₁ U₁' U₁'' : ℝ → ℝ, (∀ x : Domain p.L, U₁ x.1 = U.ofLp.1.1 x) ∧
        (∀ x ∈ Icc 0 p.L, HasDerivAt U₁ (U₁' x) x ∧ HasDerivAt U₁' (U₁'' x) x) ∧
        U₁ p.L = p.α₁ * U₁ 0 ∧ U₁' p.L = U₁' 0 ∧
        ∀ x : Domain p.L, (u t).ofLp.1.1 x = u₀.ofLp.1.1 x + (ε * U₁'' x.1 - p.c * U₁' x.1) +
          R.ofLp.1 x) ∧
      (∃ U₂ U₂' U₂'' : ℝ → ℝ, (∀ x : Domain p.L, U₂ x.1 = U.ofLp.2.1 x) ∧
        (∀ x ∈ Icc 0 p.L, HasDerivAt U₂ (U₂' x) x ∧ HasDerivAt U₂' (U₂'' x) x) ∧
        U₂ p.L = p.α₂ * U₂ 0 ∧ U₂' p.L = U₂' 0 ∧
        ∀ x : Domain p.L, (u t).ofLp.2.1 x = u₀.ofLp.2.1 x + (ε * U₂'' x.1 - p.c * U₂' x.1) +
          R.ofLp.2 x)

/-- Equational unfolding of `IsAdvDiffIntegratedMildSol`. -/
theorem isAdvDiffIntegratedMildSol_def (p : Params) {ε : ℝ} (hε : 0 < ε) (u₀ : SpaceYBC p)
    (T : ℝ) (u : ℝ → SpaceYBC p) :
    IsAdvDiffIntegratedMildSol p hε u₀ T u =
      (ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          let U := ∫ s in (0 : ℝ)..t, u s
          let R := ∫ τ in (0 : ℝ)..t, reactionMap p (spaceYBCIncl p (u τ))
          (∃ U₁ U₁' U₁'' : ℝ → ℝ, (∀ x : Domain p.L, U₁ x.1 = U.ofLp.1.1 x) ∧
            (∀ x ∈ Icc 0 p.L, HasDerivAt U₁ (U₁' x) x ∧ HasDerivAt U₁' (U₁'' x) x) ∧
            U₁ p.L = p.α₁ * U₁ 0 ∧ U₁' p.L = U₁' 0 ∧
            ∀ x : Domain p.L, (u t).ofLp.1.1 x = u₀.ofLp.1.1 x + (ε * U₁'' x.1 - p.c * U₁' x.1) +
              R.ofLp.1 x) ∧
          (∃ U₂ U₂' U₂'' : ℝ → ℝ, (∀ x : Domain p.L, U₂ x.1 = U.ofLp.2.1 x) ∧
            (∀ x ∈ Icc 0 p.L, HasDerivAt U₂ (U₂' x) x ∧ HasDerivAt U₂' (U₂'' x) x) ∧
            U₂ p.L = p.α₂ * U₂ 0 ∧ U₂' p.L = U₂' 0 ∧
            ∀ x : Domain p.L, (u t).ofLp.2.1 x = u₀.ofLp.2.1 x + (ε * U₂'' x.1 - p.c * U₂' x.1) +
              R.ofLp.2 x)) := by
  rw [IsAdvDiffIntegratedMildSol]

private lemma continuous_reactionMap (p : Params) : Continuous (reactionMap p) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let r : ℝ := ‖u₀‖ + 1
  have hr : 0 ≤ r := by positivity
  let L : ℝ := 2 * p.a * r + p.σ / p.b + p.dI
  have hL : 0 ≤ L := by
    have ha := p.ha.le
    have hσ := p.hσ.le
    have hb := p.hb.le
    have hd := p.hdI.le
    positivity
  rw [Metric.continuousAt_iff]
  intro δ hδ
  refine ⟨min 1 (δ / (L + 1)), lt_min one_pos (div_pos hδ (by positivity)), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu₀_le : ‖u₀‖ ≤ r := by dsimp [r]; linarith
  have hu_le : ‖u‖ ≤ r := by
    have htri : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := norm_le_insert' u u₀
    linarith [hu.trans_le (min_le_left _ _)]
  calc ‖reactionMap p u - reactionMap p u₀‖
      ≤ L * ‖u - u₀‖ := reactionMap_lipschitzOn_closedBall p hr u u₀ hu_le hu₀_le
    _ ≤ (L + 1) * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (L + 1) * (δ / (L + 1)) :=
        mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) (by positivity)
    _ = δ := mul_div_cancel₀ δ (by positivity)

private lemma continuousOn_reactionMap_comp (p : Params) {s : Set ℝ} {u : ℝ → SpaceYBC p}
    (hu : ContinuousOn u s) :
    ContinuousOn (fun τ ↦ reactionMap p (spaceYBCIncl p (u τ))) s :=
  (continuous_reactionMap p).continuousOn.comp
    ((spaceYBCIncl p).continuous.comp_continuousOn hu) (fun _ _ ↦ mem_univ _)

/-- Every integrated-semigroup Duhamel mild solution `IsAdvDiffDuhamelMildSol` satisfies the
classical integrated PDE formulation `IsAdvDiffIntegratedMildSol`. -/
theorem isAdvDiffDuhamelMildSol_implies_integrated (p : Params) {ε : ℝ} (hε : 0 < ε)
    {u₀ : SpaceYBC p} {T : ℝ} {u : ℝ → SpaceYBC p}
    (hu : IsAdvDiffDuhamelMildSol p hε u₀ T u) :
    IsAdvDiffIntegratedMildSol p hε u₀ T u := by
  refine ⟨hu.1, fun t ht ↦ ?_⟩
  let g : ℝ → SpaceY p.L := fun τ ↦ reactionMap p (spaceYBCIncl p (u τ))
  have hg : ContinuousOn g (Icc 0 T) := continuousOn_reactionMap_comp p hu.1
  have hpde := integral_advDiffIntegratedMild_pde_eq p hε u₀ hg t ht
  let v : ℝ → SpaceYBC p := fun s ↦
    (advDiffSemigroup p hε).realOperator s u₀ + advDiffIntegratedConv p hε g s
  have huv_eq : ∀ s ∈ Icc 0 t, u s = v s := fun s hs ↦
    hu.2 s ⟨hs.1, hs.2.trans ht.2⟩
  have hut : u t = v t := huv_eq t ⟨ht.1, le_rfl⟩
  have hUint : ∫ s in (0 : ℝ)..t, u s = ∫ s in (0 : ℝ)..t, v s :=
    intervalIntegral.integral_congr fun s hs ↦ huv_eq s (uIcc_of_le ht.1 ▸ hs)
  rw [hUint, hut]
  exact ⟨hpde.2.1, hpde.2.2⟩

private lemma continuousOn_reactionMapSubspace (p : Params)
    {hinv : ∀ u : SpaceYBC p,
      (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.1 ∈
        spaceXBCSubmodule p.L p.α₁ p.hL ∧
      (reactionMap p (WithLp.toLp 2 (u.ofLp.1.1, u.ofLp.2.1))).ofLp.2 ∈
        spaceXBCSubmodule p.L p.α₂ p.hL}
    {s : Set ℝ} {u : ℝ → SpaceYBC p} (hu : ContinuousOn u s) :
    ContinuousOn (fun τ ↦ reactionMapSubspace p hinv (u τ)) s := by
  let F := reactionMapSubspace p hinv
  have hcomp : ContinuousOn (fun τ ↦ spaceYBCIncl p (F (u τ))) s := by
    refine (continuousOn_reactionMap_comp p hu).congr fun τ _ ↦ ?_
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · rw [spaceYBCIncl_apply_fst, reactionMapSubspace_apply_fst]
      dsimp only
      rw [spaceYBCIncl_eq_toLp p (u τ)]
    · rw [spaceYBCIncl_apply_snd, reactionMapSubspace_apply_snd]
      dsimp only
      rw [spaceYBCIncl_eq_toLp p (u τ)]
  have h1 : ContinuousOn (fun τ ↦ (F (u τ)).ofLp.1) s := by
    rw [Metric.continuousOn_iff]
    intro τ₀ hτ₀ δ hδ
    obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hcomp τ₀ hτ₀ δ hδ
    refine ⟨η, hη, fun τ hτ hdist ↦ ?_⟩
    have hlt := hball τ hτ hdist
    rw [dist_eq_norm] at hlt
    change dist ((F (u τ)).ofLp.1 : SpaceX p.L) ((F (u τ₀)).ofLp.1 : SpaceX p.L) < δ
    rw [dist_eq_norm]
    calc ‖((F (u τ) - F (u τ₀)).ofLp.1 : SpaceX p.L)‖
        = ‖(spaceYBCIncl p (F (u τ) - F (u τ₀))).ofLp.1‖ := by rw [spaceYBCIncl_apply_fst]
      _ ≤ ‖spaceYBCIncl p (F (u τ) - F (u τ₀))‖ := norm_spaceY_fst_le _
      _ = ‖spaceYBCIncl p (F (u τ)) - spaceYBCIncl p (F (u τ₀))‖ := by rw [map_sub]
      _ < δ := hlt
  have h2 : ContinuousOn (fun τ ↦ (F (u τ)).ofLp.2) s := by
    rw [Metric.continuousOn_iff]
    intro τ₀ hτ₀ δ hδ
    obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hcomp τ₀ hτ₀ δ hδ
    refine ⟨η, hη, fun τ hτ hdist ↦ ?_⟩
    have hlt := hball τ hτ hdist
    rw [dist_eq_norm] at hlt
    change dist ((F (u τ)).ofLp.2 : SpaceX p.L) ((F (u τ₀)).ofLp.2 : SpaceX p.L) < δ
    rw [dist_eq_norm]
    calc ‖((F (u τ) - F (u τ₀)).ofLp.2 : SpaceX p.L)‖
        = ‖(spaceYBCIncl p (F (u τ) - F (u τ₀))).ofLp.2‖ := by rw [spaceYBCIncl_apply_snd]
      _ ≤ ‖spaceYBCIncl p (F (u τ) - F (u τ₀))‖ := norm_spaceY_snd_le _
      _ = ‖spaceYBCIncl p (F (u τ)) - spaceYBCIncl p (F (u τ₀))‖ := by rw [map_sub]
      _ < δ := hlt
  exact (WithLp.prod_continuous_toLp 2 (SpaceXBC p.L p.α₁ p.hL)
    (SpaceXBC p.L p.α₂ p.hL)).continuousOn.comp (h1.prodMk h2) (fun _ _ ↦ mem_univ _)

/-- In the periodic case `α₁ = 1 ∧ α₂ = 1`, integrated-semigroup Duhamel mild solutions coincide
with classical semilinear mild solutions `IsSemilinearMildSolutionOn`. -/
theorem isAdvDiffDuhamelMildSol_iff_semilinear_of_periodic (p : Params)
    (hper : p.α₁ = 1 ∧ p.α₂ = 1) {ε : ℝ} (hε : 0 < ε) (u₀ : SpaceYBC p)
    (T : ℝ) (u : ℝ → SpaceYBC p) :
    IsAdvDiffDuhamelMildSol p hε u₀ T u ↔
      FractionalEvolution.IsSemilinearMildSolutionOn (advDiffSemigroup p hε)
        (reactionMapSubspace p (reactionMap_mem_spaceYBC_of_periodic_toLp p hper)) u₀ T u := by
  let F := reactionMapSubspace p (reactionMap_mem_spaceYBC_of_periodic_toLp p hper)
  rw [isAdvDiffDuhamelMildSol_iff, FractionalEvolution.isSemilinearMildSolutionOn_iff]
  refine and_congr_right fun hu_cont ↦ forall₂_congr fun t ht ↦ ?_
  have hF_cont : ContinuousOn (fun τ ↦ F (u τ)) (Icc 0 T) :=
    continuousOn_reactionMapSubspace p hu_cont
  have hconv := advDiffIntegratedConv_eq_duhamel_of_mem p hε
    (g := fun τ ↦ reactionMap p (spaceYBCIncl p (u τ))) hF_cont (fun τ _ ↦ by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · rw [spaceYBCIncl_apply_fst, reactionMapSubspace_apply_fst]
        rw [spaceYBCIncl_eq_toLp p (u τ)]
      · rw [spaceYBCIncl_apply_snd, reactionMapSubspace_apply_snd]
        rw [spaceYBCIncl_eq_toLp p (u τ)]) ht
  rw [hconv]

/-- Uniqueness of integrated-semigroup Duhamel mild solutions on `[0, T]` (`T ≥ 0`) via
`norm_advDiffIntegratedConv_sub_le`, `reactionMap_lipschitzOn_closedBall`, and
`integral_gronwall_Icc`. -/
theorem unique_advDiffDuhamelMildSol (p : Params) {ε : ℝ} (hε : 0 < ε) (u₀ : SpaceYBC p)
    {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → SpaceYBC p}
    (hu : IsAdvDiffDuhamelMildSol p hε u₀ T u)
    (hv : IsAdvDiffDuhamelMildSol p hε u₀ T v) :
    Set.EqOn u v (Icc 0 T) := by
  have hu_cont : ContinuousOn u (Icc 0 T) := hu.1
  have hv_cont : ContinuousOn v (Icc 0 T) := hv.1
  obtain ⟨r₁, hr₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  obtain ⟨r₂, hr₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  let r : ℝ := max (max r₁ r₂) 0
  have hr_nn : 0 ≤ r := le_max_right _ _
  have hu_le : ∀ τ ∈ Icc 0 T, ‖u τ‖ ≤ r := fun τ hτ ↦
    (hr₁ τ hτ).trans ((le_max_left r₁ r₂).trans (le_max_left _ _))
  have hv_le : ∀ τ ∈ Icc 0 T, ‖v τ‖ ≤ r := fun τ hτ ↦
    (hr₂ τ hτ).trans ((le_max_right r₁ r₂).trans (le_max_left _ _))
  let L_f : ℝ := 2 * p.a * r + p.σ / p.b + p.dI
  have hLf_nn : 0 ≤ L_f := by
    have ha := p.ha.le
    have hσ := p.hσ.le
    have hb := p.hb.le
    have hd := p.hdI.le
    positivity
  let M : ℝ := max p.α₁ p.α₂
  have hM_nn : 0 ≤ M := zero_le_one.trans (le_trans p.hα₁ (le_max_left _ _))
  let g₁ : ℝ → SpaceY p.L := fun τ ↦ reactionMap p (spaceYBCIncl p (u τ))
  let g₂ : ℝ → SpaceY p.L := fun τ ↦ reactionMap p (spaceYBCIncl p (v τ))
  have hg₁ : ContinuousOn g₁ (Icc 0 T) := continuousOn_reactionMap_comp p hu.1
  have hg₂ : ContinuousOn g₂ (Icc 0 T) := continuousOn_reactionMap_comp p hv.1
  let φ : ℝ → ℝ := fun τ ↦ ‖u τ - v τ‖
  have hφ_cont : ContinuousOn φ (Icc 0 T) := (hu_cont.sub hv_cont).norm
  have hineq : ∀ t ∈ Icc 0 T, φ t ≤ 0 + (M ^ 2 * L_f) * ∫ τ in (0 : ℝ)..t, φ τ := by
    intro t ht
    rw [zero_add]
    have hsub : u t - v t = advDiffIntegratedConv p hε g₁ t - advDiffIntegratedConv p hε g₂ t := by
      rw [hu.2 t ht, hv.2 t ht, add_sub_add_left_eq_sub]
    have hconv := norm_advDiffIntegratedConv_sub_le p hε hg₁ hg₂ ht
    have hsubI : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hint_l : IntervalIntegrable (fun τ ↦ ‖g₁ τ - g₂ τ‖) volume 0 t :=
      (uIcc_of_le ht.1 ▸ (hg₁.sub hg₂).norm.mono hsubI).intervalIntegrable
    have hint_r : IntervalIntegrable (fun τ ↦ L_f * φ τ) volume 0 t :=
      (uIcc_of_le ht.1 ▸ (continuousOn_const.mul (hφ_cont.mono hsubI))).intervalIntegrable
    have hmono : ∫ τ in (0 : ℝ)..t, ‖g₁ τ - g₂ τ‖ ≤ L_f * ∫ τ in (0 : ℝ)..t, φ τ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1 hint_l hint_r fun τ hτ ↦ ?_
      have hτT := hsubI hτ
      have hinc1 : ‖spaceYBCIncl p (u τ)‖ ≤ r := by
        rw [norm_spaceYBCIncl_apply]; exact hu_le τ hτT
      have hinc2 : ‖spaceYBCIncl p (v τ)‖ ≤ r := by
        rw [norm_spaceYBCIncl_apply]; exact hv_le τ hτT
      have hlip := reactionMap_lipschitzOn_closedBall p hr_nn
        (spaceYBCIncl p (u τ)) (spaceYBCIncl p (v τ)) hinc1 hinc2
      rwa [← map_sub, norm_spaceYBCIncl_apply] at hlip
    calc φ t = ‖advDiffIntegratedConv p hε g₁ t - advDiffIntegratedConv p hε g₂ t‖ := by
          dsimp only [φ]; rw [hsub]
      _ ≤ M ^ 2 * ∫ τ in (0 : ℝ)..t, ‖g₁ τ - g₂ τ‖ := hconv
      _ ≤ M ^ 2 * (L_f * ∫ τ in (0 : ℝ)..t, φ τ) :=
          mul_le_mul_of_nonneg_left hmono (sq_nonneg M)
      _ = (M ^ 2 * L_f) * ∫ τ in (0 : ℝ)..t, φ τ := by ring
  have hgron := integral_gronwall_Icc hT le_rfl (mul_nonneg (sq_nonneg M) hLf_nn)
    hφ_cont (fun _ _ ↦ norm_nonneg _) hineq
  intro t ht
  have hle := hgron t ht
  rw [zero_mul] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-! #### Coordinatewise convolution bounds and truncated global existence -/

private lemma continuousOn_spaceY_fst {L : ℝ} {s : Set ℝ} {g : ℝ → SpaceY L}
    (hg : ContinuousOn g s) : ContinuousOn (fun τ ↦ (g τ).ofLp.1) s := by
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ δ hδ
  obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hg τ₀ hτ₀ δ hδ
  refine ⟨η, hη, fun τ hτ hdist ↦ ?_⟩
  have hlt : ‖g τ - g τ₀‖ < δ := by simpa only [dist_eq_norm] using hball τ hτ hdist
  rw [dist_eq_norm]
  exact (norm_spaceY_fst_le (g τ - g τ₀)).trans_lt hlt

private lemma continuousOn_spaceY_snd {L : ℝ} {s : Set ℝ} {g : ℝ → SpaceY L}
    (hg : ContinuousOn g s) : ContinuousOn (fun τ ↦ (g τ).ofLp.2) s := by
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ δ hδ
  obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hg τ₀ hτ₀ δ hδ
  refine ⟨η, hη, fun τ hτ hdist ↦ ?_⟩
  have hlt : ‖g τ - g τ₀‖ < δ := by simpa only [dist_eq_norm] using hball τ hτ hdist
  rw [dist_eq_norm]
  exact (norm_spaceY_snd_le (g τ - g τ₀)).trans_lt hlt

private lemma continuousOn_spaceYBC_fst (p : Params) {s : Set ℝ} {u : ℝ → SpaceYBC p}
    (hu : ContinuousOn u s) : ContinuousOn (fun τ ↦ (u τ).ofLp.1) s := by
  let π₁ : SpaceYBC p →L[ℝ] SpaceXBC p.L p.α₁ p.hL :=
    (ContinuousLinearMap.fst ℝ (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)).toContinuousLinearMap
  exact π₁.continuous.comp_continuousOn hu

private lemma continuousOn_spaceYBC_snd (p : Params) {s : Set ℝ} {u : ℝ → SpaceYBC p}
    (hu : ContinuousOn u s) : ContinuousOn (fun τ ↦ (u τ).ofLp.2) s := by
  let π₂ : SpaceYBC p →L[ℝ] SpaceXBC p.L p.α₂ p.hL :=
    (ContinuousLinearMap.snd ℝ (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)).toContinuousLinearMap
  exact π₂.continuous.comp_continuousOn hu

private lemma advDiffIntegratedConv_congr_Icc (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g₁ g₂ : ℝ → SpaceY p.L} {t : ℝ} (ht : 0 ≤ t)
    (hg₁ : ContinuousOn g₁ (Icc 0 t)) (hg₂ : ContinuousOn g₂ (Icc 0 t))
    (heq : EqOn g₁ g₂ (Icc 0 t)) :
    advDiffIntegratedConv p hε g₁ t = advDiffIntegratedConv p hε g₂ t := by
  have hsub := norm_advDiffIntegratedConv_sub_le p hε hg₁ hg₂ (right_mem_Icc.mpr ht)
  have hint : ∫ τ in (0 : ℝ)..t, ‖g₁ τ - g₂ τ‖ = ∫ _τ in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [heq (uIcc_of_le ht ▸ hτ), sub_self, norm_zero]
  rw [hint, intervalIntegral.integral_zero, mul_zero] at hsub
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm hsub (norm_nonneg (advDiffIntegratedConv p hε g₁ t -
      advDiffIntegratedConv p hε g₂ t))))

private lemma fst_advDiffIntegratedSemigroup_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    (r : ℝ) {y₁ y₂ : SpaceY p.L} (hy : y₁.ofLp.1 = y₂.ofLp.1) :
    ((advDiffIntegratedSemigroup p hε r y₁).ofLp.1 : SpaceX p.L) =
      (advDiffIntegratedSemigroup p hε r y₂).ofLp.1 := by
  let q₁ : SpaceYBC p →L[ℝ] SpaceXBC p.L p.α₁ p.hL :=
    (ContinuousLinearMap.fst ℝ (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)).toContinuousLinearMap
  have hq₁_apply : ∀ z : SpaceYBC p, q₁ z = z.ofLp.1 := fun _ ↦ rfl
  have hq₁ : ∀ y : SpaceY p.L, q₁ (advDiffIntegratedSemigroup p hε r y) =
      advDiffResolventCLM hε p.hc p.hL p.hα₁ zero_lt_one y.ofLp.1 -
      (advDiffScalarSemigroup hε p.hc p.hL p.hα₁).realOperator r
        (advDiffResolventCLM hε p.hc p.hL p.hα₁ zero_lt_one y.ofLp.1) +
      ∫ s in (0 : ℝ)..(max r 0), (advDiffScalarSemigroup hε p.hc p.hL p.hα₁).realOperator s
        (advDiffResolventCLM hε p.hc p.hL p.hα₁ zero_lt_one y.ofLp.1) := by
    intro y
    rw [advDiffIntegratedSemigroup_apply, map_add, map_sub]
    have hint_int : IntervalIntegrable (fun s ↦ (advDiffSemigroup p hε).realOperator s
        (advDiffYResolventCLM p hε zero_lt_one y)) volume 0 (max r 0) :=
      ((advDiffSemigroup p hε).continuous_realOperator_apply _).intervalIntegrable 0 _
    have hint : q₁ (∫ s in (0 : ℝ)..(max r 0), (advDiffSemigroup p hε).realOperator s
          (advDiffYResolventCLM p hε zero_lt_one y)) =
        ∫ s in (0 : ℝ)..(max r 0), q₁ ((advDiffSemigroup p hε).realOperator s
          (advDiffYResolventCLM p hε zero_lt_one y)) :=
      (q₁.intervalIntegral_comp_comm hint_int).symm
    rw [hint]
    simp only [hq₁_apply, advDiffYResolventCLM_apply_fst, advDiffSemigroup_realOperator_fst]
  have hsub : q₁ (advDiffIntegratedSemigroup p hε r y₁) =
      q₁ (advDiffIntegratedSemigroup p hε r y₂) := by
    rw [hq₁ y₁, hq₁ y₂, hy]
  exact congrArg Subtype.val hsub

private lemma snd_advDiffIntegratedSemigroup_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    (r : ℝ) {y₁ y₂ : SpaceY p.L} (hy : y₁.ofLp.2 = y₂.ofLp.2) :
    ((advDiffIntegratedSemigroup p hε r y₁).ofLp.2 : SpaceX p.L) =
      (advDiffIntegratedSemigroup p hε r y₂).ofLp.2 := by
  let q₂ : SpaceYBC p →L[ℝ] SpaceXBC p.L p.α₂ p.hL :=
    (ContinuousLinearMap.snd ℝ (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (SpaceXBC p.L p.α₁ p.hL) (SpaceXBC p.L p.α₂ p.hL)).toContinuousLinearMap
  have hq₂_apply : ∀ z : SpaceYBC p, q₂ z = z.ofLp.2 := fun _ ↦ rfl
  have hq₂ : ∀ y : SpaceY p.L, q₂ (advDiffIntegratedSemigroup p hε r y) =
      advDiffResolventCLM hε p.hc p.hL p.hα₂ zero_lt_one y.ofLp.2 -
      (advDiffScalarSemigroup hε p.hc p.hL p.hα₂).realOperator r
        (advDiffResolventCLM hε p.hc p.hL p.hα₂ zero_lt_one y.ofLp.2) +
      ∫ s in (0 : ℝ)..(max r 0), (advDiffScalarSemigroup hε p.hc p.hL p.hα₂).realOperator s
        (advDiffResolventCLM hε p.hc p.hL p.hα₂ zero_lt_one y.ofLp.2) := by
    intro y
    rw [advDiffIntegratedSemigroup_apply, map_add, map_sub]
    have hint_int : IntervalIntegrable (fun s ↦ (advDiffSemigroup p hε).realOperator s
        (advDiffYResolventCLM p hε zero_lt_one y)) volume 0 (max r 0) :=
      ((advDiffSemigroup p hε).continuous_realOperator_apply _).intervalIntegrable 0 _
    have hint : q₂ (∫ s in (0 : ℝ)..(max r 0), (advDiffSemigroup p hε).realOperator s
          (advDiffYResolventCLM p hε zero_lt_one y)) =
        ∫ s in (0 : ℝ)..(max r 0), q₂ ((advDiffSemigroup p hε).realOperator s
          (advDiffYResolventCLM p hε zero_lt_one y)) :=
      (q₂.intervalIntegral_comp_comm hint_int).symm
    rw [hint]
    simp only [hq₂_apply, advDiffYResolventCLM_apply_snd, advDiffSemigroup_realOperator_snd]
  have hsub : q₂ (advDiffIntegratedSemigroup p hε r y₁) =
      q₂ (advDiffIntegratedSemigroup p hε r y₂) := by
    rw [hq₂ y₁, hq₂ y₂, hy]
  exact congrArg Subtype.val hsub

private lemma continuous_advDiffIntegratedSemigroup' (p : Params) {ε : ℝ} (hε : 0 < ε) :
    Continuous (advDiffIntegratedSemigroup p hε) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hneg : ContinuousOn (advDiffIntegratedSemigroup p hε) (Iic 0) :=
    continuousOn_const.congr fun s hs ↦ advDiffIntegratedSemigroup_of_nonpos p hε hs
  have hpos : ContinuousOn (advDiffIntegratedSemigroup p hε) (Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro s hs δ hδ
    have hM : 0 ≤ max p.α₁ p.α₂ := zero_le_one.trans (le_trans p.hα₁ (le_max_left _ _))
    have hM2 : 0 < (max p.α₁ p.α₂) ^ 2 + 1 := by positivity
    refine ⟨δ / ((max p.α₁ p.α₂) ^ 2 + 1), div_pos hδ hM2, fun r hr hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    rw [dist_eq_norm]
    have hlip : ‖advDiffIntegratedSemigroup p hε r - advDiffIntegratedSemigroup p hε s‖ ≤
        (max p.α₁ p.α₂) ^ 2 * |r - s| :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦
        norm_advDiffIntegratedSemigroup_sub_le p hε hs hr y
    exact (hlip.trans (by nlinarith [abs_nonneg (r - s)])).trans_lt
      ((mul_lt_mul_of_pos_left hdist hM2).trans_eq (mul_div_cancel₀ δ hM2.ne'))
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (hneg t ht.le).continuousAt (Iic_mem_nhds ht)
  · rw [Metric.continuousAt_iff]
    intro δ hδ
    have hM : 0 ≤ max p.α₁ p.α₂ := zero_le_one.trans (le_trans p.hα₁ (le_max_left _ _))
    have hM2 : 0 < (max p.α₁ p.α₂) ^ 2 + 1 := by positivity
    refine ⟨δ / ((max p.α₁ p.α₂) ^ 2 + 1), div_pos hδ hM2, fun r hr ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hr
    rw [dist_eq_norm, advDiffIntegratedSemigroup_zero]
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [advDiffIntegratedSemigroup_of_nonpos p hε hr0, sub_zero, norm_zero]
      exact hδ
    · have hlip : ‖advDiffIntegratedSemigroup p hε r - 0‖ ≤ (max p.α₁ p.α₂) ^ 2 * r := by
        rw [sub_zero]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        have hsub := norm_advDiffIntegratedSemigroup_sub_le p hε le_rfl hr0.le y
        rwa [advDiffIntegratedSemigroup_zero,
          show (0 : SpaceY p.L →L[ℝ] SpaceYBC p) y = 0 from rfl,
          sub_zero, sub_zero, abs_of_pos hr0] at hsub
      have habs : r ≤ |r| := le_abs_self r
      exact (hlip.trans (by nlinarith [abs_nonneg r])).trans_lt
        ((mul_lt_mul_of_pos_left hr hM2).trans_eq (mul_div_cancel₀ δ hM2.ne'))
  · exact (hpos t ht.le).continuousAt (Ici_mem_nhds ht)

private lemma proj_advDiffIntegratedConv_eq (p : Params) {ε : ℝ} (hε : 0 < ε)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (π : SpaceYBC p →L[ℝ] E) {g₁ g₂ : ℝ → SpaceY p.L} {T : ℝ}
    (hg₁ : ContinuousOn g₁ (Icc 0 T)) (hg₂ : ContinuousOn g₂ (Icc 0 T))
    (hsem : ∀ (r : ℝ) (τ : ℝ),
      π (advDiffIntegratedSemigroup p hε r (g₁ τ)) =
        π (advDiffIntegratedSemigroup p hε r (g₂ τ)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    π (advDiffIntegratedConv p hε g₁ t) = π (advDiffIntegratedConv p hε g₂ t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [advDiffIntegratedConv_of_nonpos p hε g₁ le_rfl,
      advDiffIntegratedConv_of_nonpos p hε g₂ le_rfl]
  have hT_pos : 0 < T := lt_of_lt_of_le ht_pos ht.2
  let g₁Ext : ℝ → SpaceY p.L := fun τ ↦ g₁ (min τ T)
  let g₂Ext : ℝ → SpaceY p.L := fun τ ↦ g₂ (min τ T)
  have hmin_mem : ∀ τ ∈ Icc 0 (T + 1), min τ T ∈ Icc 0 T := fun τ hτ ↦
    ⟨le_min hτ.1 hT_pos.le, min_le_right _ _⟩
  have hg₁Ext : ContinuousOn g₁Ext (Icc 0 (T + 1)) :=
    hg₁.comp (continuous_id.min continuous_const).continuousOn hmin_mem
  have hg₂Ext : ContinuousOn g₂Ext (Icc 0 (T + 1)) :=
    hg₂.comp (continuous_id.min continuous_const).continuousOn hmin_mem
  have hconv₁ : advDiffIntegratedConv p hε g₁ t = advDiffIntegratedConv p hε g₁Ext t :=
    advDiffIntegratedConv_congr_Icc p hε ht.1 (hg₁.mono (Icc_subset_Icc_right ht.2))
      (hg₁Ext.mono (Icc_subset_Icc_right (by linarith [ht.2])))
      fun τ hτ ↦ by dsimp [g₁Ext]; rw [min_eq_left (hτ.2.trans ht.2)]
  have hconv₂ : advDiffIntegratedConv p hε g₂ t = advDiffIntegratedConv p hε g₂Ext t :=
    advDiffIntegratedConv_congr_Icc p hε ht.1 (hg₂.mono (Icc_subset_Icc_right ht.2))
      (hg₂Ext.mono (Icc_subset_Icc_right (by linarith [ht.2])))
      fun τ hτ ↦ by dsimp [g₂Ext]; rw [min_eq_left (hτ.2.trans ht.2)]
  rw [hconv₁, hconv₂]
  let F₁ : ℝ → E := fun s ↦ ∫ r in (0 : ℝ)..s, π (advDiffIntegratedConv p hε g₁Ext r)
  let F₂ : ℝ → E := fun s ↦ ∫ r in (0 : ℝ)..s, π (advDiffIntegratedConv p hε g₂Ext r)
  have hc_g₁Ext : ContinuousOn (advDiffIntegratedConv p hε g₁Ext) (Icc 0 (T + 1)) :=
    continuousOn_advDiffIntegratedConv p hε hg₁Ext
  have hc_g₂Ext : ContinuousOn (advDiffIntegratedConv p hε g₂Ext) (Icc 0 (T + 1)) :=
    continuousOn_advDiffIntegratedConv p hε hg₂Ext
  have hF_eq : ∀ s ∈ Icc 0 (T + 1), F₁ s = F₂ s := by
    intro s hs
    have hint₁ : IntervalIntegrable (advDiffIntegratedConv p hε g₁Ext) volume 0 s :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hs.1]
        exact hc_g₁Ext.mono (Icc_subset_Icc_right hs.2))
    have hint₂ : IntervalIntegrable (advDiffIntegratedConv p hε g₂Ext) volume 0 s :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hs.1]
        exact hc_g₂Ext.mono (Icc_subset_Icc_right hs.2))
    have hintW₁ : IntervalIntegrable
        (fun τ ↦ advDiffIntegratedSemigroup p hε (s - τ) (g₁Ext τ)) volume 0 s :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hs.1]
        exact ((continuous_advDiffIntegratedSemigroup' p hε).comp
          (continuous_const.sub continuous_id)).continuousOn.clm_apply
          (hg₁Ext.mono (Icc_subset_Icc_right hs.2)))
    have hintW₂ : IntervalIntegrable
        (fun τ ↦ advDiffIntegratedSemigroup p hε (s - τ) (g₂Ext τ)) volume 0 s :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hs.1]
        exact ((continuous_advDiffIntegratedSemigroup' p hε).comp
          (continuous_const.sub continuous_id)).continuousOn.clm_apply
          (hg₂Ext.mono (Icc_subset_Icc_right hs.2)))
    dsimp only [F₁, F₂]
    rw [π.intervalIntegral_comp_comm hint₁, π.intervalIntegral_comp_comm hint₂,
      integral_advDiffIntegratedConv_eq p hε hg₁Ext hs,
      integral_advDiffIntegratedConv_eq p hε hg₂Ext hs,
      ← π.intervalIntegral_comp_comm hintW₁, ← π.intervalIntegral_comp_comm hintW₂]
    exact intervalIntegral.integral_congr fun τ _ ↦ hsem (s - τ) (min τ T)
  have ht_Ioo : t ∈ Ioo 0 (T + 1) := ⟨ht_pos, by linarith [ht.2]⟩
  have hnhds : Icc 0 (T + 1) ∈ 𝓝 t := Icc_mem_nhds ht_Ioo.1 ht_Ioo.2
  have hF_ev : F₁ =ᶠ[𝓝 t] F₂ := Filter.eventually_of_mem hnhds hF_eq
  have hc₁ : ContinuousOn (fun r ↦ π (advDiffIntegratedConv p hε g₁Ext r)) (Icc 0 (T + 1)) :=
    π.continuous.comp_continuousOn hc_g₁Ext
  have hc₂ : ContinuousOn (fun r ↦ π (advDiffIntegratedConv p hε g₂Ext r)) (Icc 0 (T + 1)) :=
    π.continuous.comp_continuousOn hc_g₂Ext
  have hint_t1 : IntervalIntegrable (fun r ↦ π (advDiffIntegratedConv p hε g₁Ext r)) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht.1]
      exact hc₁.mono (Icc_subset_Icc_right (by linarith [ht.2])))
  have hint_t2 : IntervalIntegrable (fun r ↦ π (advDiffIntegratedConv p hε g₂Ext r)) volume 0 t :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht.1]
      exact hc₂.mono (Icc_subset_Icc_right (by linarith [ht.2])))
  have hd₁ : HasDerivAt F₁ (π (advDiffIntegratedConv p hε g₁Ext t)) t :=
    intervalIntegral.integral_hasDerivAt_right hint_t1
      ((hc₁.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_Ioo)
      ((hc₁ t ⟨ht.1, by linarith [ht.2]⟩).continuousAt hnhds)
  have hd₂ : HasDerivAt F₂ (π (advDiffIntegratedConv p hε g₂Ext t)) t :=
    intervalIntegral.integral_hasDerivAt_right hint_t2
      ((hc₂.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht_Ioo)
      ((hc₂ t ⟨ht.1, by linarith [ht.2]⟩).continuousAt hnhds)
  exact (hd₁.congr_of_eventuallyEq hF_ev.symm).unique hd₂

private lemma norm_advDiffIntegratedConv_fst_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(advDiffIntegratedConv p hε g t).ofLp.1‖ ≤
      (max p.α₁ p.α₂) ^ 2 * ∫ τ in (0 : ℝ)..t, ‖(g τ).ofLp.1‖ := by
  let g₁ : ℝ → SpaceY p.L := fun τ ↦ WithLp.toLp 2 ((g τ).ofLp.1, 0)
  have hg₁_cont : ContinuousOn g₁ (Icc 0 T) :=
    (WithLp.prod_continuous_toLp 2 (SpaceX p.L) (SpaceX p.L)).continuousOn.comp
      ((continuousOn_spaceY_fst hg).prodMk continuousOn_const) (fun _ _ ↦ mem_univ _)
  have hg₁_norm : ∀ τ, ‖g₁ τ‖ = ‖(g τ).ofLp.1‖ := fun τ ↦ by
    have hsq : ‖g₁ τ‖ ^ 2 = ‖(g τ).ofLp.1‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(g τ).ofLp.1‖ ^ 2 + ‖(0 : SpaceX p.L)‖ ^ 2 = ‖(g τ).ofLp.1‖ ^ 2
      simp
    nlinarith [norm_nonneg (g₁ τ), norm_nonneg (g τ).ofLp.1]
  let π₁ : SpaceYBC p →L[ℝ] SpaceX p.L :=
    (ContinuousLinearMap.fst ℝ (SpaceX p.L) (SpaceX p.L)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceX p.L) (SpaceX p.L)).toContinuousLinearMap.comp
        (spaceYBCIncl p))
  have hπ₁_apply : ∀ z : SpaceYBC p, π₁ z = z.ofLp.1.1 := fun z ↦ by
    dsimp only [π₁, ContinuousLinearMap.comp_apply]
    exact spaceYBCIncl_apply_fst p z
  have hfst_eq : ((advDiffIntegratedConv p hε g t).ofLp.1 : SpaceX p.L) =
      (advDiffIntegratedConv p hε g₁ t).ofLp.1 := by
    have heq := proj_advDiffIntegratedConv_eq p hε π₁ hg hg₁_cont (fun r τ ↦ by
      simp only [hπ₁_apply]
      exact fst_advDiffIntegratedSemigroup_eq p hε r rfl) ht
    rwa [hπ₁_apply, hπ₁_apply] at heq
  change ‖((advDiffIntegratedConv p hε g t).ofLp.1 : SpaceX p.L)‖ ≤ _
  rw [hfst_eq]
  calc ‖((advDiffIntegratedConv p hε g₁ t).ofLp.1 : SpaceX p.L)‖
      = ‖(spaceYBCIncl p (advDiffIntegratedConv p hε g₁ t)).ofLp.1‖ := by
        rw [spaceYBCIncl_apply_fst]
    _ ≤ ‖spaceYBCIncl p (advDiffIntegratedConv p hε g₁ t)‖ := norm_spaceY_fst_le _
    _ = ‖advDiffIntegratedConv p hε g₁ t‖ := norm_spaceYBCIncl_apply p _
    _ ≤ (max p.α₁ p.α₂) ^ 2 * ∫ τ in (0 : ℝ)..t, ‖g₁ τ‖ :=
        norm_advDiffIntegratedConv_le p hε hg₁_cont ht
    _ = (max p.α₁ p.α₂) ^ 2 * ∫ τ in (0 : ℝ)..t, ‖(g τ).ofLp.1‖ := by
        simp only [hg₁_norm]

private lemma norm_advDiffIntegratedConv_snd_le (p : Params) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → SpaceY p.L} {T : ℝ} (hg : ContinuousOn g (Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(advDiffIntegratedConv p hε g t).ofLp.2‖ ≤
      (max p.α₁ p.α₂) ^ 2 * ∫ τ in (0 : ℝ)..t, ‖(g τ).ofLp.2‖ := by
  let g₂ : ℝ → SpaceY p.L := fun τ ↦ WithLp.toLp 2 (0, (g τ).ofLp.2)
  have hg₂_cont : ContinuousOn g₂ (Icc 0 T) :=
    (WithLp.prod_continuous_toLp 2 (SpaceX p.L) (SpaceX p.L)).continuousOn.comp
      (continuousOn_const.prodMk (continuousOn_spaceY_snd hg)) (fun _ _ ↦ mem_univ _)
  have hg₂_norm : ∀ τ, ‖g₂ τ‖ = ‖(g τ).ofLp.2‖ := fun τ ↦ by
    have hsq : ‖g₂ τ‖ ^ 2 = ‖(g τ).ofLp.2‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : SpaceX p.L)‖ ^ 2 + ‖(g τ).ofLp.2‖ ^ 2 = ‖(g τ).ofLp.2‖ ^ 2
      simp
    nlinarith [norm_nonneg (g₂ τ), norm_nonneg (g τ).ofLp.2]
  let π₂ : SpaceYBC p →L[ℝ] SpaceX p.L :=
    (ContinuousLinearMap.snd ℝ (SpaceX p.L) (SpaceX p.L)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (SpaceX p.L) (SpaceX p.L)).toContinuousLinearMap.comp
        (spaceYBCIncl p))
  have hπ₂_apply : ∀ z : SpaceYBC p, π₂ z = z.ofLp.2.1 := fun z ↦ by
    dsimp only [π₂, ContinuousLinearMap.comp_apply]
    exact spaceYBCIncl_apply_snd p z
  have hsnd_eq : ((advDiffIntegratedConv p hε g t).ofLp.2 : SpaceX p.L) =
      (advDiffIntegratedConv p hε g₂ t).ofLp.2 := by
    have heq := proj_advDiffIntegratedConv_eq p hε π₂ hg hg₂_cont (fun r τ ↦ by
      simp only [hπ₂_apply]
      exact snd_advDiffIntegratedSemigroup_eq p hε r rfl) ht
    rwa [hπ₂_apply, hπ₂_apply] at heq
  change ‖((advDiffIntegratedConv p hε g t).ofLp.2 : SpaceX p.L)‖ ≤ _
  rw [hsnd_eq]
  calc ‖((advDiffIntegratedConv p hε g₂ t).ofLp.2 : SpaceX p.L)‖
      = ‖(spaceYBCIncl p (advDiffIntegratedConv p hε g₂ t)).ofLp.2‖ := by
        rw [spaceYBCIncl_apply_snd]
    _ ≤ ‖spaceYBCIncl p (advDiffIntegratedConv p hε g₂ t)‖ := norm_spaceY_snd_le _
    _ = ‖advDiffIntegratedConv p hε g₂ t‖ := norm_spaceYBCIncl_apply p _
    _ ≤ (max p.α₁ p.α₂) ^ 2 * ∫ τ in (0 : ℝ)..t, ‖g₂ τ‖ :=
        norm_advDiffIntegratedConv_le p hε hg₂_cont ht
    _ = (max p.α₁ p.α₂) ^ 2 * ∫ τ in (0 : ℝ)..t, ‖(g τ).ofLp.2‖ := by
        simp only [hg₂_norm]

private noncomputable def truncReaction (p : Params) (R : ℝ) (z : SpaceYBC p) : SpaceY p.L :=
  reactionMap p (spaceYBCIncl p (TauCeti.Semigroups.radialRetract R z))

private lemma truncReaction_lipschitz_nonneg (p : Params) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ 2 * (2 * p.a * R + p.σ / p.b + p.dI) := by
  have ha := p.ha.le
  have hσ := p.hσ.le
  have hb := p.hb.le
  have hd := p.hdI.le
  positivity

private lemma truncReaction_lipschitz (p : Params) {R : ℝ} (hR : 0 ≤ R) (z₁ z₂ : SpaceYBC p) :
    ‖truncReaction p R z₁ - truncReaction p R z₂‖ ≤
      2 * (2 * p.a * R + p.σ / p.b + p.dI) * ‖z₁ - z₂‖ := by
  let L₀ : ℝ := 2 * p.a * R + p.σ / p.b + p.dI
  have hL₀ : 0 ≤ L₀ := by
    have ha := p.ha.le
    have hσ := p.hσ.le
    have hb := p.hb.le
    have hd := p.hdI.le
    positivity
  have hz₁ : ‖spaceYBCIncl p (TauCeti.Semigroups.radialRetract R z₁)‖ ≤ R := by
    rw [norm_spaceYBCIncl_apply]
    exact TauCeti.Semigroups.norm_radialRetract_le hR z₁
  have hz₂ : ‖spaceYBCIncl p (TauCeti.Semigroups.radialRetract R z₂)‖ ≤ R := by
    rw [norm_spaceYBCIncl_apply]
    exact TauCeti.Semigroups.norm_radialRetract_le hR z₂
  have hlip := reactionMap_lipschitzOn_closedBall p hR _ _ hz₁ hz₂
  rw [← map_sub, norm_spaceYBCIncl_apply] at hlip
  have hret := TauCeti.Semigroups.norm_radialRetract_sub_le hR z₁ z₂
  calc ‖truncReaction p R z₁ - truncReaction p R z₂‖
      ≤ L₀ * ‖TauCeti.Semigroups.radialRetract R z₁ - TauCeti.Semigroups.radialRetract R z₂‖ := hlip
    _ ≤ L₀ * (2 * ‖z₁ - z₂‖) := mul_le_mul_of_nonneg_left hret hL₀
    _ = 2 * (2 * p.a * R + p.σ / p.b + p.dI) * ‖z₁ - z₂‖ := by dsimp only [L₀]; ring

private lemma continuous_truncReaction (p : Params) {R : ℝ} (hR : 0 ≤ R) :
    Continuous (truncReaction p R) := by
  let K : ℝ≥0 := ⟨2 * (2 * p.a * R + p.σ / p.b + p.dI), truncReaction_lipschitz_nonneg p hR⟩
  have hK : LipschitzWith K (truncReaction p R) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      exact truncReaction_lipschitz p hR x y
  exact hK.continuous

private lemma exists_short_truncDuhamelSol (p : Params) {ε : ℝ} (hε : 0 < ε)
    {R : ℝ} (hR : 0 ≤ R) (u₀ : SpaceYBC p) :
    let M : ℝ := max p.α₁ p.α₂
    let L_R : ℝ := 2 * (2 * p.a * R + p.σ / p.b + p.dI)
    let δ : ℝ := 1 / (2 * M ^ 2 * L_R + 1)
    0 < δ ∧ ∃ u : ℝ → SpaceYBC p, ContinuousOn u (Icc 0 δ) ∧
      ∀ t ∈ Icc 0 δ,
        u t = (advDiffSemigroup p hε).realOperator t u₀ +
          advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (u τ)) t := by
  let M : ℝ := max p.α₁ p.α₂
  have hM_ge : 1 ≤ M := le_trans p.hα₁ (le_max_left _ _)
  have hM_nn : 0 ≤ M := zero_le_one.trans hM_ge
  let L_R : ℝ := 2 * (2 * p.a * R + p.σ / p.b + p.dI)
  have hLR_nn : 0 ≤ L_R := truncReaction_lipschitz_nonneg p hR
  have hLR_lip := truncReaction_lipschitz p hR
  let D : ℝ := 2 * M ^ 2 * L_R + 1
  have hD_pos : 0 < D := by positivity
  let δ : ℝ := 1 / D
  have hδ_pos : 0 < δ := one_div_pos.mpr hD_pos
  have hδ_nn : 0 ≤ δ := hδ_pos.le
  refine ⟨hδ_pos, ?_⟩
  let clamp : ℝ → Icc (0 : ℝ) δ := fun s ↦
    ⟨min (max s 0) δ, ⟨le_min (le_max_right s 0) hδ_nn, min_le_right _ _⟩⟩
  have hclamp_cont : Continuous clamp :=
    ((continuous_id.max continuous_const).min continuous_const).subtype_mk _
  let : CompleteSpace (SpaceXBC p.L p.α₁ p.hL) := instCompleteSpaceSpaceXBC p.L p.α₁ p.hL
  let : CompleteSpace (SpaceXBC p.L p.α₂ p.hL) := instCompleteSpaceSpaceXBC p.L p.α₂ p.hL
  let Φ : BoundedContinuousFunction (Icc (0 : ℝ) δ) (SpaceYBC p) →
      BoundedContinuousFunction (Icc (0 : ℝ) δ) (SpaceYBC p) := fun f ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t ↦ (advDiffSemigroup p hε).realOperator t.1 u₀ +
          advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (f (clamp τ))) t.1, by
        have hS_cont : ContinuousOn (fun t : ℝ ↦ (advDiffSemigroup p hε).realOperator t u₀)
            (Icc 0 δ) :=
          ((advDiffSemigroup p hε).continuous_realOperator_apply u₀).continuousOn
        have hg_cont : ContinuousOn (fun τ ↦ truncReaction p R (f (clamp τ))) (Icc 0 δ) :=
          ((continuous_truncReaction p hR).comp (f.continuous.comp hclamp_cont)).continuousOn
        have hconv_cont : ContinuousOn
            (advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (f (clamp τ)))) (Icc 0 δ) :=
          continuousOn_advDiffIntegratedConv p hε hg_cont
        exact (hS_cont.add hconv_cont).comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have hΦ_apply : ∀ (f : BoundedContinuousFunction (Icc (0 : ℝ) δ) (SpaceYBC p))
    (t : Icc (0 : ℝ) δ),
      Φ f t = (advDiffSemigroup p hε).realOperator t.1 u₀ +
        advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (f (clamp τ))) t.1 :=
    fun _ _ ↦ rfl
  have hK_le : M ^ 2 * L_R * δ ≤ 1 / 2 := by
    dsimp only [δ]
    rw [mul_one_div, div_le_div_iff₀ hD_pos two_pos]
    dsimp only [D]
    linarith
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ ?_⟩
    change dist (Φ f₁) (Φ f₂) ≤ (1 / 2 : ℝ) * dist f₁ f₂
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro t
    have hdiff : Φ f₁ t - Φ f₂ t =
        advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (f₁ (clamp τ))) t.1 -
          advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (f₂ (clamp τ))) t.1 := by
      rw [hΦ_apply f₁ t, hΦ_apply f₂ t, add_sub_add_left_eq_sub]
    rw [dist_eq_norm, hdiff]
    have hg₁ : ContinuousOn (fun τ ↦ truncReaction p R (f₁ (clamp τ))) (Icc 0 δ) :=
      ((continuous_truncReaction p hR).comp (f₁.continuous.comp hclamp_cont)).continuousOn
    have hg₂ : ContinuousOn (fun τ ↦ truncReaction p R (f₂ (clamp τ))) (Icc 0 δ) :=
      ((continuous_truncReaction p hR).comp (f₂.continuous.comp hclamp_cont)).continuousOn
    have hconv := norm_advDiffIntegratedConv_sub_le p hε hg₁ hg₂ t.2
    have hmono : ∫ τ in (0 : ℝ)..t.1,
          ‖truncReaction p R (f₁ (clamp τ)) - truncReaction p R (f₂ (clamp τ))‖ ≤
        L_R * dist f₁ f₂ * t.1 := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1)
        (C := L_R * dist f₁ f₂)
        (f := fun τ ↦ ‖truncReaction p R (f₁ (clamp τ)) - truncReaction p R (f₂ (clamp τ))‖)
        fun τ _ ↦ by
          rw [Real.norm_eq_abs, abs_norm]
          have hd : ‖f₁ (clamp τ) - f₂ (clamp τ)‖ ≤ dist f₁ f₂ := by
            rw [← dist_eq_norm]
            exact BoundedContinuousFunction.dist_coe_le_dist (clamp τ)
          exact (hLR_lip _ _).trans (mul_le_mul_of_nonneg_left hd hLR_nn)
      rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg t.2.1
        fun _ _ ↦ norm_nonneg _), sub_zero, abs_of_nonneg t.2.1] at hb
      exact hb
    calc ‖advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (f₁ (clamp τ))) t.1 -
            advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (f₂ (clamp τ))) t.1‖
        ≤ M ^ 2 * ∫ τ in (0 : ℝ)..t.1,
            ‖truncReaction p R (f₁ (clamp τ)) - truncReaction p R (f₂ (clamp τ))‖ := hconv
      _ ≤ M ^ 2 * (L_R * dist f₁ f₂ * t.1) :=
          mul_le_mul_of_nonneg_left hmono (sq_nonneg M)
      _ = M ^ 2 * L_R * t.1 * dist f₁ f₂ := by ring
      _ ≤ M ^ 2 * L_R * δ * dist f₁ f₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left t.2.2 (mul_nonneg (sq_nonneg M) hLR_nn)) dist_nonneg
      _ ≤ (1 / 2 : ℝ) * dist f₁ f₂ := mul_le_mul_of_nonneg_right hK_le dist_nonneg
  let f₀ : BoundedContinuousFunction (Icc (0 : ℝ) δ) (SpaceYBC p) :=
    BoundedContinuousFunction.const _ u₀
  obtain ⟨f_fix, hf_fix, -, -⟩ := hcontr.exists_fixedPoint f₀ (edist_ne_top f₀ (Φ f₀))
  refine ⟨fun s ↦ f_fix (clamp s), (f_fix.continuous.comp hclamp_cont).continuousOn, fun t ht ↦ ?_⟩
  have ht1 : 0 ≤ t := ht.1
  have ht2 : t ≤ δ := ht.2
  have hcl : clamp t = ⟨t, ht⟩ := Subtype.ext
    (by simp only [clamp, max_eq_left ht1, min_eq_left ht2])
  have hpt : f_fix ⟨t, ht⟩ = Φ f_fix ⟨t, ht⟩ := by rw [hf_fix.eq]
  dsimp only
  rw [hcl, hpt, hΦ_apply f_fix ⟨t, ht⟩]

private lemma exists_truncDuhamelSol_on (p : Params) {ε : ℝ} (hε : 0 < ε)
    {R : ℝ} (hR : 0 ≤ R) (u₀ : SpaceYBC p) {T : ℝ} (_hT : 0 ≤ T) :
    ∃ u : ℝ → SpaceYBC p, ContinuousOn u (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        u t = (advDiffSemigroup p hε).realOperator t u₀ +
          advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (u τ)) t := by
  let M : ℝ := max p.α₁ p.α₂
  let L_R : ℝ := 2 * (2 * p.a * R + p.σ / p.b + p.dI)
  let δ : ℝ := 1 / (2 * M ^ 2 * L_R + 1)
  have hδ_pos : 0 < δ := (exists_short_truncDuhamelSol p hε hR u₀).1
  have hstep : ∀ (n : ℕ), ∃ u : ℝ → SpaceYBC p, ContinuousOn u (Icc 0 ((n : ℝ) * δ)) ∧
      ∀ t ∈ Icc 0 ((n : ℝ) * δ),
        u t = (advDiffSemigroup p hε).realOperator t u₀ +
          advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (u τ)) t := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ ↦ u₀, continuousOn_const, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht
      subst ht
      rw [(advDiffSemigroup p hε).realOperator_zero_apply,
        advDiffIntegratedConv_of_nonpos p hε _ le_rfl, add_zero]
    | succ k ih =>
      obtain ⟨u_k, huk_cont, huk_eq⟩ := ih
      let s₀ : ℝ := (k : ℝ) * δ
      have hs₀_nn : 0 ≤ s₀ := mul_nonneg (Nat.cast_nonneg k) hδ_pos.le
      have huk_cont' : ContinuousOn u_k (Icc 0 s₀) := huk_cont
      have huk_eq' : ∀ t ∈ Icc 0 s₀, u_k t = (advDiffSemigroup p hε).realOperator t u₀ +
        advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (u_k τ)) t := huk_eq
      obtain ⟨_, v, hv_cont, hv_eq⟩ := exists_short_truncDuhamelSol p hε hR (u_k s₀)
      have hv_cont' : ContinuousOn v (Icc 0 δ) := hv_cont
      have hv_eq' : ∀ t ∈ Icc 0 δ, v t = (advDiffSemigroup p hε).realOperator t (u_k s₀) +
        advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (v τ)) t := hv_eq
      let u : ℝ → SpaceYBC p := fun t ↦ if t ≤ s₀ then u_k t else v (t - s₀)
      have hu_left : EqOn u u_k (Icc 0 s₀) := fun t ht ↦ by simp [u, ht.2]
      have hu_right : EqOn u (fun t ↦ v (t - s₀)) (Icc s₀ (s₀ + δ)) := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · have hv0 : v 0 = u_k s₀ := by
            have h0 := hv_eq' 0 ⟨le_rfl, hδ_pos.le⟩
            rwa [(advDiffSemigroup p hε).realOperator_zero_apply,
              advDiffIntegratedConv_of_nonpos p hε _ le_rfl, add_zero] at h0
          simp [u, hv0]
        · simp [u, not_le.mpr hgt]
      have hsucc_eq : ((k + 1 : ℕ) : ℝ) * δ = s₀ + δ := by push_cast; ring
      have hu_cont : ContinuousOn u (Icc 0 (s₀ + δ)) := by
        rw [← Icc_union_Icc_eq_Icc hs₀_nn (by linarith)]
        have hshift_cont : ContinuousOn (fun t : ℝ ↦ v (t - s₀)) (Icc s₀ (s₀ + δ)) :=
          hv_cont'.comp (continuous_id.sub continuous_const).continuousOn
            (fun t (ht : t ∈ Icc s₀ (s₀ + δ)) ↦ ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩)
        exact (huk_cont'.congr hu_left).union_of_isClosed
          (hshift_cont.congr hu_right) isClosed_Icc isClosed_Icc
      have hu_cont' : ContinuousOn u (Icc 0 ((k + 1 : ℕ) * δ)) := by
        rw [hsucc_eq]; exact hu_cont
      refine ⟨u, hu_cont', fun t ht ↦ ?_⟩
      rw [hsucc_eq] at ht
      have hg_cont : ContinuousOn (fun τ ↦ truncReaction p R (u τ)) (Icc 0 (s₀ + δ)) :=
        (continuous_truncReaction p hR).continuousOn.comp hu_cont (fun _ _ ↦ mem_univ _)
      rcases le_or_gt t s₀ with hts | hts
      · have ht_k : t ∈ Icc 0 s₀ := ⟨ht.1, hts⟩
        rw [hu_left ht_k, huk_eq' t ht_k]
        congr 1
        have huk_comp : ContinuousOn (fun τ ↦ truncReaction p R (u_k τ)) (Icc 0 t) :=
          (continuous_truncReaction p hR).continuousOn.comp
            (huk_cont'.mono (Icc_subset_Icc_right hts)) (fun _ _ ↦ mem_univ _)
        exact advDiffIntegratedConv_congr_Icc p hε ht.1 huk_comp
          (hg_cont.mono (Icc_subset_Icc_right ht.2))
          fun τ hτ ↦ congrArg (truncReaction p R) (hu_left ⟨hτ.1, hτ.2.trans hts⟩).symm
      · have htr_mem : t - s₀ ∈ Icc 0 δ := ⟨sub_nonneg.mpr hts.le, by linarith [ht.2]⟩
        have hts_eq : s₀ + (t - s₀) = t := by ring
        rw [hu_right ⟨hts.le, ht.2⟩]
        dsimp only
        rw [hv_eq' (t - s₀) htr_mem, huk_eq' s₀ ⟨hs₀_nn, le_rfl⟩]
        have hg_sub : ContinuousOn (fun τ ↦ truncReaction p R (u τ)) (Icc 0 (s₀ + (t - s₀))) :=
          hg_cont.mono (Icc_subset_Icc_right (by linarith [ht.2]))
        have hconv_add := advDiffIntegratedConv_add p hε hs₀_nn htr_mem.1 hg_sub
        rw [hts_eq] at hconv_add
        have hS_add : (advDiffSemigroup p hε).realOperator t u₀ =
            (advDiffSemigroup p hε).realOperator (t - s₀)
              ((advDiffSemigroup p hε).realOperator s₀ u₀) := by
          rw [← (advDiffSemigroup p hε).realOperator_add_apply (t - s₀) s₀ htr_mem.1 hs₀_nn,
            sub_add_cancel]
        have hconv_prefix : advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (u_k τ)) s₀ =
            advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (u τ)) s₀ :=
          advDiffIntegratedConv_congr_Icc p hε hs₀_nn
            ((continuous_truncReaction p hR).continuousOn.comp huk_cont' (fun _ _ ↦ mem_univ _))
            (hg_cont.mono (Icc_subset_Icc_right (by linarith)))
            fun τ hτ ↦ congrArg (truncReaction p R) (hu_left hτ).symm
        have hconv_tail : advDiffIntegratedConv p hε (fun r ↦ truncReaction p R (v r)) (t - s₀) =
            advDiffIntegratedConv p hε (fun r ↦ truncReaction p R (u (s₀ + r))) (t - s₀) :=
          advDiffIntegratedConv_congr_Icc p hε htr_mem.1
            ((continuous_truncReaction p hR).continuousOn.comp
              (hv_cont'.mono (Icc_subset_Icc_right htr_mem.2)) (fun _ _ ↦ mem_univ _))
            (hg_cont.comp (continuous_const.add continuous_id).continuousOn
              fun r hr ↦ ⟨add_nonneg hs₀_nn hr.1, by linarith [hr.2, ht.2]⟩)
            fun r hr ↦ by
              have hsr : s₀ + r ∈ Icc s₀ (s₀ + δ) :=
                ⟨le_add_of_nonneg_right hr.1, by linarith [hr.2, htr_mem.2]⟩
              have hur := hu_right hsr
              dsimp only at hur
              rw [hur, add_sub_cancel_left]
        rw [hconv_add, hS_add, map_add, hconv_prefix, hconv_tail]
        abel
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hTN : T ≤ (N : ℝ) * δ := ((div_lt_iff₀ hδ_pos).mp hN).le
  obtain ⟨u, hu_cont, hu_eq⟩ := hstep N
  exact ⟨u, hu_cont.mono (Icc_subset_Icc_right hTN),
    fun t ht ↦ hu_eq t (Icc_subset_Icc_right hTN ht)⟩

private lemma truncDuhamelSol_apriori_bound (p : Params) {ε : ℝ} (hε : 0 < ε)
    (u₀ : SpaceYBC p) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) {u : ℝ → SpaceYBC p}
    (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_eq : ∀ t ∈ Icc 0 T,
      u t = (advDiffSemigroup p hε).realOperator t u₀ +
        advDiffIntegratedConv p hε (fun τ ↦ truncReaction p R (u τ)) t) :
    let M_eff : ℝ := (max p.α₁ p.α₂) ^ 2
    let B_I : ℝ := (M_eff * ‖u₀.ofLp.2‖ + M_eff * p.σ * T) * Real.exp ((0 + M_eff * p.dI) * T)
    let B_G : ℝ := (M_eff * ‖u₀.ofLp.1‖ + M_eff * p.gIn * T) *
      Real.exp ((0 + M_eff * p.a * B_I) * T)
    ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B_G + B_I := by
  let M : ℝ := max p.α₁ p.α₂
  have hM_ge : 1 ≤ M := le_trans p.hα₁ (le_max_left _ _)
  have hM_nn : 0 ≤ M := zero_le_one.trans hM_ge
  let M_eff : ℝ := M ^ 2
  have hMeff_nn : 0 ≤ M_eff := sq_nonneg M
  have hM_le_eff : M ≤ M_eff := by
    dsimp only [M_eff]
    nlinarith
  let g : ℝ → SpaceY p.L := fun τ ↦ truncReaction p R (u τ)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (continuous_truncReaction p hR).continuousOn.comp hu_cont (fun _ _ ↦ mem_univ _)
  let gNorm : ℝ → ℝ := fun t ↦ ‖(u t).ofLp.1‖
  let iNorm : ℝ → ℝ := fun t ↦ ‖(u t).ofLp.2‖
  have hg_norm_cont : ContinuousOn gNorm (Icc 0 T) :=
    (continuousOn_spaceYBC_fst p hu_cont).norm
  have hi_norm_cont : ContinuousOn iNorm (Icc 0 T) :=
    (continuousOn_spaceYBC_snd p hu_cont).norm
  have hret_fst : ∀ z : SpaceYBC p,
      ‖(spaceYBCIncl p (TauCeti.Semigroups.radialRetract R z)).ofLp.1‖ ≤ ‖z.ofLp.1‖ := by
    intro z
    rw [spaceYBCIncl_apply_fst, TauCeti.Semigroups.radialRetract_def]
    split_ifs with hz
    · exact le_rfl
    · have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR (lt_of_not_ge hz)
      change ‖((R / ‖z‖) • z).ofLp.1‖ ≤ ‖z.ofLp.1‖
      rw [WithLp.ofLp_smul, Prod.smul_fst, norm_smul, Real.norm_of_nonneg (div_nonneg hR hz_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hz_pos).mpr (le_of_not_ge hz))
  have hret_snd : ∀ z : SpaceYBC p,
      ‖(spaceYBCIncl p (TauCeti.Semigroups.radialRetract R z)).ofLp.2‖ ≤ ‖z.ofLp.2‖ := by
    intro z
    rw [spaceYBCIncl_apply_snd, TauCeti.Semigroups.radialRetract_def]
    split_ifs with hz
    · exact le_rfl
    · have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt hR (lt_of_not_ge hz)
      change ‖((R / ‖z‖) • z).ofLp.2‖ ≤ ‖z.ofLp.2‖
      rw [WithLp.ofLp_smul, Prod.smul_snd, norm_smul, Real.norm_of_nonneg (div_nonneg hR hz_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hz_pos).mpr (le_of_not_ge hz))
  have hi_ineq : ∀ t ∈ Icc 0 T, iNorm t ≤ M_eff * Real.exp (0 * t) * ‖u₀.ofLp.2‖ +
      ∫ τ in (0 : ℝ)..t, M_eff * Real.exp (0 * (t - τ)) * (p.σ + p.dI * iNorm τ) := by
    intro t ht
    rw [zero_mul, Real.exp_zero, mul_one]
    have hsplit : (u t).ofLp.2 =
        ((advDiffSemigroup p hε).realOperator t u₀).ofLp.2 +
          (advDiffIntegratedConv p hε g t).ofLp.2 := by
      rw [hu_eq t ht, WithLp.ofLp_add, Prod.snd_add]
    have hS₂ : ‖((advDiffSemigroup p hε).realOperator t u₀).ofLp.2‖ ≤
        M_eff * ‖u₀.ofLp.2‖ := by
      rw [advDiffSemigroup_realOperator_snd]
      have h1 := ((advDiffScalarSemigroup hε p.hc p.hL p.hα₂).realOperator t).le_opNorm u₀.ofLp.2
      have h2 := (norm_advDiffScalarSemigroup_le hε p.hc p.hL p.hα₂ ht.1).trans
        ((le_max_right p.α₁ p.α₂).trans hM_le_eff)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hW₂ := norm_advDiffIntegratedConv_snd_le p hε hg_cont ht
    have hint_l : IntervalIntegrable (fun τ ↦ ‖(g τ).ofLp.2‖) volume 0 t := by
      have hc : ContinuousOn (fun τ ↦ ‖(g τ).ofLp.2‖) (Icc 0 t) := by
        rw [Metric.continuousOn_iff]
        intro τ₀ hτ₀ δ hδ
        obtain ⟨η, hη, hball⟩ :=
          Metric.continuousOn_iff.mp hg_cont τ₀ ⟨hτ₀.1, hτ₀.2.trans ht.2⟩ δ hδ
        refine ⟨η, hη, fun τ hτ hdist ↦ ?_⟩
        have hlt : ‖g τ - g τ₀‖ < δ := by
          simpa only [dist_eq_norm] using hball τ ⟨hτ.1, hτ.2.trans ht.2⟩ hdist
        rw [Real.dist_eq]
        exact (abs_norm_sub_norm_le _ _).trans_lt ((norm_spaceY_snd_le (g τ - g τ₀)).trans_lt hlt)
      exact (uIcc_of_le ht.1 ▸ hc).intervalIntegrable
    have hint_r : IntervalIntegrable (fun τ ↦ p.σ + p.dI * iNorm τ) volume 0 t :=
      (uIcc_of_le ht.1 ▸ (continuousOn_const.add
        (continuousOn_const.mul
          (hi_norm_cont.mono (Icc_subset_Icc_right ht.2))))).intervalIntegrable
    have hmono : ∫ τ in (0 : ℝ)..t, ‖(g τ).ofLp.2‖ ≤ ∫ τ in (0 : ℝ)..t, (p.σ + p.dI * iNorm τ) := by
      refine intervalIntegral.integral_mono_on ht.1 hint_l hint_r fun τ _ ↦ ?_
      let zτ : SpaceY p.L := spaceYBCIncl p (TauCeti.Semigroups.radialRetract R (u τ))
      have hgτ : ‖(g τ).ofLp.2‖ ≤ p.σ + p.dI * ‖zτ.ofLp.2‖ := by
        rw [BoundedContinuousFunction.norm_le
          (add_nonneg p.hσ.le (mul_nonneg p.hdI.le (norm_nonneg _)))]
        intro x
        rw [Real.norm_eq_abs]
        change |hillSecretion p (zτ.ofLp.1 x) - p.dI * zτ.ofLp.2 x| ≤ _
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (hillSecretion_nonneg p _), abs_mul, abs_of_pos p.hdI]
        exact add_le_add (hillSecretion_lt_sigma p _).le
          (mul_le_mul_of_nonneg_left (zτ.ofLp.2.norm_coe_le_norm x) p.hdI.le)
      exact hgτ.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hret_snd (u τ)) p.hdI.le))
    have hint_eq : ∫ τ in (0 : ℝ)..t, M_eff * Real.exp (0 * (t - τ)) * (p.σ + p.dI * iNorm τ) =
        M_eff * ∫ τ in (0 : ℝ)..t, (p.σ + p.dI * iNorm τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [zero_mul, Real.exp_zero, mul_one]
    rw [hint_eq]
    calc iNorm t = ‖((advDiffSemigroup p hε).realOperator t u₀).ofLp.2 +
            (advDiffIntegratedConv p hε g t).ofLp.2‖ := by
          dsimp only [iNorm]; rw [hsplit]
      _ ≤ ‖((advDiffSemigroup p hε).realOperator t u₀).ofLp.2‖ +
            ‖(advDiffIntegratedConv p hε g t).ofLp.2‖ := norm_add_le _ _
      _ ≤ M_eff * ‖u₀.ofLp.2‖ + M_eff * ∫ τ in (0 : ℝ)..t, ‖(g τ).ofLp.2‖ :=
          add_le_add hS₂ hW₂
      _ ≤ M_eff * ‖u₀.ofLp.2‖ + M_eff * ∫ τ in (0 : ℝ)..t, (p.σ + p.dI * iNorm τ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono hMeff_nn)
  have hg_ineq : ∀ t ∈ Icc 0 T, gNorm t ≤ M_eff * Real.exp (0 * t) * ‖u₀.ofLp.1‖ +
      ∫ τ in (0 : ℝ)..t, M_eff * Real.exp (0 * (t - τ)) * (p.gIn + p.a * gNorm τ * iNorm τ) := by
    intro t ht
    rw [zero_mul, Real.exp_zero, mul_one]
    have hsplit : (u t).ofLp.1 =
        ((advDiffSemigroup p hε).realOperator t u₀).ofLp.1 +
          (advDiffIntegratedConv p hε g t).ofLp.1 := by
      rw [hu_eq t ht, WithLp.ofLp_add, Prod.fst_add]
    have hS₁ : ‖((advDiffSemigroup p hε).realOperator t u₀).ofLp.1‖ ≤
        M_eff * ‖u₀.ofLp.1‖ := by
      rw [advDiffSemigroup_realOperator_fst]
      have h1 := ((advDiffScalarSemigroup hε p.hc p.hL p.hα₁).realOperator t).le_opNorm u₀.ofLp.1
      have h2 := (norm_advDiffScalarSemigroup_le hε p.hc p.hL p.hα₁ ht.1).trans
        ((le_max_left p.α₁ p.α₂).trans hM_le_eff)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hW₁ := norm_advDiffIntegratedConv_fst_le p hε hg_cont ht
    have hint_l : IntervalIntegrable (fun τ ↦ ‖(g τ).ofLp.1‖) volume 0 t := by
      have hc : ContinuousOn (fun τ ↦ ‖(g τ).ofLp.1‖) (Icc 0 t) := by
        rw [Metric.continuousOn_iff]
        intro τ₀ hτ₀ δ hδ
        obtain ⟨η, hη, hball⟩ :=
          Metric.continuousOn_iff.mp hg_cont τ₀ ⟨hτ₀.1, hτ₀.2.trans ht.2⟩ δ hδ
        refine ⟨η, hη, fun τ hτ hdist ↦ ?_⟩
        have hlt : ‖g τ - g τ₀‖ < δ := by
          simpa only [dist_eq_norm] using hball τ ⟨hτ.1, hτ.2.trans ht.2⟩ hdist
        rw [Real.dist_eq]
        exact (abs_norm_sub_norm_le _ _).trans_lt ((norm_spaceY_fst_le (g τ - g τ₀)).trans_lt hlt)
      exact (uIcc_of_le ht.1 ▸ hc).intervalIntegrable
    have hint_r : IntervalIntegrable (fun τ ↦ p.gIn + p.a * gNorm τ * iNorm τ) volume 0 t :=
      (uIcc_of_le ht.1 ▸ (continuousOn_const.add
        ((continuousOn_const.mul (hg_norm_cont.mono (Icc_subset_Icc_right ht.2))).mul
          (hi_norm_cont.mono (Icc_subset_Icc_right ht.2))))).intervalIntegrable
    have hmono : ∫ τ in (0 : ℝ)..t, ‖(g τ).ofLp.1‖ ≤
        ∫ τ in (0 : ℝ)..t, (p.gIn + p.a * gNorm τ * iNorm τ) := by
      refine intervalIntegral.integral_mono_on ht.1 hint_l hint_r fun τ _ ↦ ?_
      let zτ : SpaceY p.L := spaceYBCIncl p (TauCeti.Semigroups.radialRetract R (u τ))
      have hgτ : ‖(g τ).ofLp.1‖ ≤ p.gIn + p.a * ‖zτ.ofLp.1‖ * ‖zτ.ofLp.2‖ := by
        rw [BoundedContinuousFunction.norm_le
          (add_nonneg p.hgIn.le (mul_nonneg (mul_nonneg p.ha.le (norm_nonneg _)) (norm_nonneg _)))]
        intro x
        rw [Real.norm_eq_abs]
        change |p.gIn - p.a * zτ.ofLp.1 x * zτ.ofLp.2 x| ≤ _
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos p.hgIn, abs_mul, abs_mul, abs_of_pos p.ha]
        exact add_le_add le_rfl <| mul_le_mul
          (mul_le_mul_of_nonneg_left (zτ.ofLp.1.norm_coe_le_norm x) p.ha.le)
          (zτ.ofLp.2.norm_coe_le_norm x) (abs_nonneg _)
          (mul_nonneg p.ha.le (norm_nonneg _))
      exact hgτ.trans (add_le_add le_rfl (mul_le_mul
        (mul_le_mul_of_nonneg_left (hret_fst (u τ)) p.ha.le)
        (hret_snd (u τ)) (norm_nonneg _) (mul_nonneg p.ha.le (norm_nonneg _))))
    have hint_eq : ∫ τ in (0 : ℝ)..t, M_eff * Real.exp (0 * (t - τ)) * (p.gIn +
      p.a * gNorm τ * iNorm τ) =
        M_eff * ∫ τ in (0 : ℝ)..t, (p.gIn + p.a * gNorm τ * iNorm τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [zero_mul, Real.exp_zero, mul_one]
    rw [hint_eq]
    calc gNorm t = ‖((advDiffSemigroup p hε).realOperator t u₀).ofLp.1 +
            (advDiffIntegratedConv p hε g t).ofLp.1‖ := by
          dsimp only [gNorm]; rw [hsplit]
      _ ≤ ‖((advDiffSemigroup p hε).realOperator t u₀).ofLp.1‖ +
            ‖(advDiffIntegratedConv p hε g t).ofLp.1‖ := norm_add_le _ _
      _ ≤ M_eff * ‖u₀.ofLp.1‖ + M_eff * ∫ τ in (0 : ℝ)..t, ‖(g τ).ofLp.1‖ :=
          add_le_add hS₁ hW₁
      _ ≤ M_eff * ‖u₀.ofLp.1‖ + M_eff * ∫ τ in (0 : ℝ)..t, (p.gIn + p.a * gNorm τ * iNorm τ) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono hMeff_nn)
  dsimp only
  intro t ht
  obtain ⟨hi_bd, hg_bd⟩ := two_stage_gronwall_bound p hT hMeff_nn le_rfl
    (norm_nonneg u₀.ofLp.1) (norm_nonneg u₀.ofLp.2) hg_norm_cont hi_norm_cont
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _) hi_ineq hg_ineq t ht
  have hsq : ‖u t‖ ^ 2 ≤ (gNorm t + iNorm t) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change gNorm t ^ 2 + iNorm t ^ 2 ≤ (gNorm t + iNorm t) ^ 2
    nlinarith [norm_nonneg (u t).ofLp.1, norm_nonneg (u t).ofLp.2]
  have hadd : ‖u t‖ ≤ gNorm t + iNorm t :=
    by nlinarith [norm_nonneg (u t), norm_nonneg (u t).ofLp.1, norm_nonneg (u t).ofLp.2]
  exact hadd.trans (add_le_add hg_bd hi_bd)

private lemma exists_advDiffDuhamelMildSol_on (p : Params) {ε : ℝ} (hε : 0 < ε)
    (u₀ : SpaceYBC p) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u : ℝ → SpaceYBC p, IsAdvDiffDuhamelMildSol p hε u₀ T u := by
  let M_eff : ℝ := (max p.α₁ p.α₂) ^ 2
  let B_I : ℝ := (M_eff * ‖u₀.ofLp.2‖ + M_eff * p.σ * T) * Real.exp ((0 + M_eff * p.dI) * T)
  let B_G : ℝ := (M_eff * ‖u₀.ofLp.1‖ + M_eff * p.gIn * T) *
    Real.exp ((0 + M_eff * p.a * B_I) * T)
  let R : ℝ := B_G + B_I + 1
  have hR_nn : 0 ≤ R := by
    have hMeff : 0 ≤ M_eff := sq_nonneg _
    have hBI : 0 ≤ B_I := mul_nonneg (add_nonneg (mul_nonneg hMeff (norm_nonneg u₀.ofLp.2))
      (mul_nonneg (mul_nonneg hMeff p.hσ.le) hT)) (Real.exp_nonneg _)
    have hBG : 0 ≤ B_G := mul_nonneg (add_nonneg (mul_nonneg hMeff (norm_nonneg u₀.ofLp.1))
      (mul_nonneg (mul_nonneg hMeff p.hgIn.le) hT)) (Real.exp_nonneg _)
    dsimp only [R]; linarith
  obtain ⟨u, hu_cont, hu_eq⟩ := exists_truncDuhamelSol_on p hε hR_nn u₀ hT
  have hbd := truncDuhamelSol_apriori_bound p hε u₀ hT hR_nn hu_cont hu_eq
  refine ⟨u, hu_cont, fun t ht ↦ ?_⟩
  rw [hu_eq t ht]
  congr 1
  exact advDiffIntegratedConv_congr_Icc p hε ht.1
    ((continuous_truncReaction p hR_nn).continuousOn.comp
      (hu_cont.mono (Icc_subset_Icc_right ht.2)) (fun _ _ ↦ mem_univ _))
    ((continuousOn_reactionMap_comp p hu_cont).mono (Icc_subset_Icc_right ht.2))
    fun τ hτ ↦ by
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
      have hnorm : ‖u τ‖ ≤ R := (hbd τ hτT).trans (by dsimp only [R]; linarith)
      dsimp only [truncReaction]
      rw [TauCeti.Semigroups.radialRetract_of_norm_le hnorm]

private lemma isAdvDiffDuhamelMildSol_mono (p : Params) {ε : ℝ} (hε : 0 < ε)
    {u₀ : SpaceYBC p} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {u : ℝ → SpaceYBC p}
    (hu : IsAdvDiffDuhamelMildSol p hε u₀ T₂ u) :
    IsAdvDiffDuhamelMildSol p hε u₀ T₁ u :=
  ⟨hu.1.mono (Icc_subset_Icc_right hT), fun t ht ↦ hu.2 t (Icc_subset_Icc_right hT ht)⟩

/-- **Main Theorem 2.1 (Global `[0, ∞)` existence and uniqueness for the pancreatic
advection--diffusion PDE system)**: for EVERY parameter set `p : Params` (`α₁, α₂ ≥ 1`, including
`tableOneParams` with `α₂ = 2 > 1`), EVERY diffusion rate `ε > 0`, and EVERY initial datum
`u₀ : SpaceYBC p` (with no positivity or sign assumptions!), there exists a global trajectory
`u : ℝ → SpaceYBC p` that, on every interval `[0, T]` (`T ≥ 0`):
1. solves the integrated-semigroup Duhamel equation `IsAdvDiffDuhamelMildSol p hε u₀ T u`,
2. solves the classical integrated PDE `IsAdvDiffIntegratedMildSol p hε u₀ T u`,
3. coincides with the exact semilinear semigroup mild solution when `α₁ = α₂ = 1`, and
4. is unique among all `IsAdvDiffDuhamelMildSol p hε u₀ T` trajectories. -/
theorem existsUnique_global_advDiffDuhamelMildSol (p : Params) {ε : ℝ} (hε : 0 < ε)
    (u₀ : SpaceYBC p) :
    ∃ u : ℝ → SpaceYBC p,
      (∀ T : ℝ, 0 ≤ T → IsAdvDiffDuhamelMildSol p hε u₀ T u) ∧
      (∀ T : ℝ, 0 ≤ T → IsAdvDiffIntegratedMildSol p hε u₀ T u) ∧
      (∀ (hper : p.α₁ = 1 ∧ p.α₂ = 1) (T : ℝ), 0 ≤ T →
        FractionalEvolution.IsSemilinearMildSolutionOn (advDiffSemigroup p hε)
          (reactionMapSubspace p (reactionMap_mem_spaceYBC_of_periodic_toLp p hper)) u₀ T u) ∧
      (∀ T : ℝ, 0 ≤ T → ∀ v : ℝ → SpaceYBC p,
        IsAdvDiffDuhamelMildSol p hε u₀ T v → Set.EqOn v u (Icc 0 T)) := by
  have hex : ∀ n : ℕ, ∃ u_n : ℝ → SpaceYBC p, IsAdvDiffDuhamelMildSol p hε u₀ n u_n :=
    fun n ↦ exists_advDiffDuhamelMildSol_on p hε u₀ (Nat.cast_nonneg n)
  choose u_seq hu_seq using hex
  let u : ℝ → SpaceYBC p := fun t ↦ u_seq (Nat.ceil t) t
  have hagree : ∀ (m n : ℕ), m ≤ n → Set.EqOn (u_seq m) (u_seq n) (Icc 0 m) := by
    intro m n hmn
    exact unique_advDiffDuhamelMildSol p hε u₀ (Nat.cast_nonneg m) (hu_seq m)
      (isAdvDiffDuhamelMildSol_mono p hε (Nat.cast_le.mpr hmn) (hu_seq n))
  have hu_sol : ∀ T : ℝ, 0 ≤ T → IsAdvDiffDuhamelMildSol p hε u₀ T u := by
    intro T hT
    obtain ⟨N, hN⟩ := exists_nat_gt T
    have huN := isAdvDiffDuhamelMildSol_mono p hε hN.le (hu_seq N)
    have heq_N : Set.EqOn u (u_seq N) (Icc 0 T) := by
      intro t ht
      dsimp only [u]
      have hceil_le : Nat.ceil t ≤ N := Nat.ceil_le.mpr (ht.2.trans hN.le)
      exact hagree (Nat.ceil t) N hceil_le ⟨ht.1, Nat.le_ceil t⟩
    refine ⟨huN.1.congr heq_N, fun t ht ↦ ?_⟩
    rw [heq_N ht, huN.2 t ht]
    congr 1
    exact advDiffIntegratedConv_congr_Icc p hε ht.1
      ((continuousOn_reactionMap_comp p (huN.1.mono (Icc_subset_Icc_right ht.2))))
      ((continuousOn_reactionMap_comp p ((huN.1.congr heq_N).mono (Icc_subset_Icc_right ht.2))))
      fun τ hτ ↦ congrArg (fun z ↦ reactionMap p (spaceYBCIncl p z))
        (heq_N ⟨hτ.1, hτ.2.trans ht.2⟩).symm
  refine ⟨u, hu_sol,
    fun T hT ↦ isAdvDiffDuhamelMildSol_implies_integrated p hε (hu_sol T hT),
    fun hper T hT ↦ (isAdvDiffDuhamelMildSol_iff_semilinear_of_periodic p hper hε u₀ T u).mp
      (hu_sol T hT),
    fun T hT v hv ↦ unique_advDiffDuhamelMildSol p hε u₀ hT hv (hu_sol T hT)⟩

/-- Boundary compatibility at `t = 0` from continuity on `[0, ∞)` and positive-time membership:
if `v : ℝ → SpaceY p.L` is continuous on `Ici 0` and satisfies the boundary conditions
`G(L) = α₁ G(0)` and `I(L) = α₂ I(0)` for all `t > 0`, then `v 0` also belongs to the
boundary-compatible subspace. -/
theorem integratedMildSol_init_mem_spaceYBC (p : Params) {v : ℝ → SpaceY p.L}
    (hv_cont : ContinuousOn v (Ici 0))
    (hv_pos : ∀ t : ℝ, 0 < t →
      (v t).ofLp.1 ∈ spaceXBCSubmodule p.L p.α₁ p.hL ∧
      (v t).ofLp.2 ∈ spaceXBCSubmodule p.L p.α₂ p.hL) :
    (v 0).ofLp.1 ∈ spaceXBCSubmodule p.L p.α₁ p.hL ∧
    (v 0).ofLp.2 ∈ spaceXBCSubmodule p.L p.α₂ p.hL := by
  let S₁ := (spaceXBCSubmodule p.L p.α₁ p.hL : Set (SpaceX p.L))
  let S₂ := (spaceXBCSubmodule p.L p.α₂ p.hL : Set (SpaceX p.L))
  have hS₁ : IsClosed S₁ := isClosed_spaceXBCSubmodule p.L p.α₁ p.hL
  have hS₂ : IsClosed S₂ := isClosed_spaceXBCSubmodule p.L p.α₂ p.hL
  have hv₁_cont : ContinuousOn (fun t ↦ (v t).ofLp.1) (Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ δ hδ
    obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hv_cont t₀ ht₀ δ hδ
    refine ⟨η, hη, fun t ht hdist ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_spaceY_fst_le (v t -
      v t₀)).trans_lt (by simpa [dist_eq_norm] using hball t ht hdist)
  have hv₂_cont : ContinuousOn (fun t ↦ (v t).ofLp.2) (Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ δ hδ
    obtain ⟨η, hη, hball⟩ := Metric.continuousOn_iff.mp hv_cont t₀ ht₀ δ hδ
    refine ⟨η, hη, fun t ht hdist ↦ ?_⟩
    rw [dist_eq_norm]
    exact (norm_spaceY_snd_le (v t -
      v t₀)).trans_lt (by simpa [dist_eq_norm] using hball t ht hdist)
  have htend_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[Ici 0] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ div_nonneg zero_le_one (by positivity)⟩
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [one_div] using h0
  have ht₁ : Tendsto (fun n : ℕ ↦ (v ((1 : ℝ) / ((n : ℝ) + 1))).ofLp.1)
      atTop (𝓝 (v 0).ofLp.1) :=
    (hv₁_cont 0 (mem_Ici.mpr le_rfl)).tendsto.comp htend_seq
  have ht₂ : Tendsto (fun n : ℕ ↦ (v ((1 : ℝ) / ((n : ℝ) + 1))).ofLp.2)
      atTop (𝓝 (v 0).ofLp.2) :=
    (hv₂_cont 0 (mem_Ici.mpr le_rfl)).tendsto.comp htend_seq
  exact ⟨hS₁.mem_of_tendsto ht₁ (Eventually.of_forall fun n ↦ (hv_pos _ (by positivity)).1),
    hS₂.mem_of_tendsto ht₂ (Eventually.of_forall fun n ↦ (hv_pos _ (by positivity)).2)⟩

/-! ### 4. Concrete witnesses -/

/-- **Concrete Table 1 positive-initial-datum witness**: for `tableOneParams` (`α₁ = 1, α₂ = 2`)
and diffusion rate `ε = 1 / 100`, the positive boundary-compatible initial datum
`G₀(x) = 1`, `I₀(x) = 1 + x / 15` admits a unique global `[0, ∞)` mild solution satisfying both
`IsAdvDiffDuhamelMildSol` and `IsAdvDiffIntegratedMildSol`. -/
theorem tableOne_global_mildSolution_nonvacuous :
    ∃ (u₀ : SpaceYBC tableOneParams) (u : ℝ → SpaceYBC tableOneParams),
      (∀ x : Domain tableOneParams.L, 0 < u₀.ofLp.1.1 x ∧ 0 < u₀.ofLp.2.1 x) ∧
      (∀ T : ℝ, 0 ≤ T →
        IsAdvDiffDuhamelMildSol tableOneParams (by norm_num : (0 : ℝ) < 1 / 100) u₀ T u) ∧
      (∀ T : ℝ, 0 ≤ T →
        IsAdvDiffIntegratedMildSol tableOneParams (by norm_num : (0 : ℝ) < 1 / 100) u₀ T u) := by
  let g₀ : SpaceXBC tableOneParams.L tableOneParams.α₁ tableOneParams.hL :=
    ⟨BoundedContinuousFunction.const (Domain tableOneParams.L) 1, by
      rw [mem_spaceXBCSubmodule_iff]
      have h1 : tableOneParams.α₁ = 1 := rfl
      simp [h1]⟩
  let i₀ : SpaceXBC tableOneParams.L tableOneParams.α₂ tableOneParams.hL :=
    ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Domain tableOneParams.L ↦ 1 + x.1 / 15,
        continuous_const.add (continuous_subtype_val.div_const 15)⟩, by
      rw [mem_spaceXBCSubmodule_iff]
      have hL : tableOneParams.L = 15 := rfl
      have h2 : tableOneParams.α₂ = 2 := rfl
      change 1 + tableOneParams.L / 15 = tableOneParams.α₂ * (1 + 0 / 15)
      rw [hL, h2]
      norm_num⟩
  let u₀ : SpaceYBC tableOneParams := WithLp.toLp 2 (g₀, i₀)
  obtain ⟨u, hduh, hint, -, -⟩ :=
    existsUnique_global_advDiffDuhamelMildSol tableOneParams (by norm_num : (0 : ℝ) < 1 / 100) u₀
  refine ⟨u₀, u, fun x ↦ ⟨?_, ?_⟩, hduh, hint⟩
  · change (0 : ℝ) < 1; norm_num
  · change (0 : ℝ) < 1 + x.1 / 15
    have hx0 : 0 ≤ x.1 := x.2.1
    linarith

/-- **Concrete Table 1 negative-initial-datum witness**: for `tableOneParams` (`α₁ = 1, α₂ = 2`)
and diffusion rate `ε = 1 / 100`, the strictly negative boundary-compatible initial datum
`G₀(x) = -1`, `I₀(x) = -(1 + x / 15)` (satisfying `G₀(x) < 0` and `I₀(x) < 0` everywhere on
`[0, 15]`) admits a unique global `[0, ∞)` mild solution, demonstrating that positivity of `u₀`
is not required. -/
theorem tableOne_global_mildSolution_negative_init_witness :
    ∃ (u₀ : SpaceYBC tableOneParams) (u : ℝ → SpaceYBC tableOneParams),
      (∀ x : Domain tableOneParams.L, u₀.ofLp.1.1 x < 0 ∧ u₀.ofLp.2.1 x < 0) ∧
      (∀ T : ℝ, 0 ≤ T →
        IsAdvDiffDuhamelMildSol tableOneParams (by norm_num : (0 : ℝ) < 1 / 100) u₀ T u) ∧
      (∀ T : ℝ, 0 ≤ T →
        IsAdvDiffIntegratedMildSol tableOneParams (by norm_num : (0 : ℝ) < 1 / 100) u₀ T u) := by
  let g₀ : SpaceXBC tableOneParams.L tableOneParams.α₁ tableOneParams.hL :=
    ⟨BoundedContinuousFunction.const (Domain tableOneParams.L) (-1), by
      rw [mem_spaceXBCSubmodule_iff]
      have h1 : tableOneParams.α₁ = 1 := rfl
      simp [h1]⟩
  let i₀ : SpaceXBC tableOneParams.L tableOneParams.α₂ tableOneParams.hL :=
    ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun x : Domain tableOneParams.L ↦ -(1 + x.1 / 15),
        (continuous_const.add (continuous_subtype_val.div_const 15)).neg⟩, by
      rw [mem_spaceXBCSubmodule_iff]
      have hL : tableOneParams.L = 15 := rfl
      have h2 : tableOneParams.α₂ = 2 := rfl
      change -(1 + tableOneParams.L / 15) = tableOneParams.α₂ * -(1 + 0 / 15)
      rw [hL, h2]
      norm_num⟩
  let u₀ : SpaceYBC tableOneParams := WithLp.toLp 2 (g₀, i₀)
  obtain ⟨u, hduh, hint, -, -⟩ :=
    existsUnique_global_advDiffDuhamelMildSol tableOneParams (by norm_num : (0 : ℝ) < 1 / 100) u₀
  refine ⟨u₀, u, fun x ↦ ⟨?_, ?_⟩, hduh, hint⟩
  · change (-1 : ℝ) < 0; norm_num
  · change -(1 + x.1 / 15) < 0
    have hx0 : 0 ≤ x.1 := x.2.1
    linarith

/-- **Concrete periodic global mild solution witness**: for periodic parameters
(`α₁ = 1, α₂ = 1`) and `ε = 1 / 100`, there exists an explicit global `[0, ∞)` trajectory
satisfying `FractionalEvolution.IsSemilinearMildSolutionOn` on every `[0, T]` (`T ≥ 0`). -/
theorem periodic_global_mildSolution_witness :
    ∃ (p : Params) (hper : p.α₁ = 1 ∧ p.α₂ = 1) (u₀ : SpaceYBC p) (u : ℝ → SpaceYBC p),
      ∀ T : ℝ, 0 ≤ T →
        FractionalEvolution.IsSemilinearMildSolutionOn
          (advDiffSemigroup p (by norm_num : (0 : ℝ) < 1 / 100))
          (reactionMapSubspace p (reactionMap_mem_spaceYBC_of_periodic_toLp p hper)) u₀ T u := by
  let p : Params :=
    { L := 1, c := 1, gIn := 1, a := 1, b := 1, dI := 1, σ := 1, α₁ := 1, α₂ := 1,
      hL := zero_lt_one, hc := zero_lt_one, hgIn := zero_lt_one, ha := zero_lt_one,
      hb := zero_lt_one, hdI := zero_lt_one, hσ := zero_lt_one, hα₁ := le_rfl, hα₂ := le_rfl }
  have hper : p.α₁ = 1 ∧ p.α₂ = 1 := ⟨rfl, rfl⟩
  let g₀ : SpaceXBC p.L p.α₁ p.hL :=
    ⟨BoundedContinuousFunction.const (Domain p.L) 1, by
      rw [mem_spaceXBCSubmodule_iff]
      simp [p]⟩
  let i₀ : SpaceXBC p.L p.α₂ p.hL :=
    ⟨BoundedContinuousFunction.const (Domain p.L) 1, by
      rw [mem_spaceXBCSubmodule_iff]
      simp [p]⟩
  let u₀ : SpaceYBC p := WithLp.toLp 2 (g₀, i₀)
  obtain ⟨u, hsol, -⟩ :=
    existsUnique_global_mildSolution_periodic p hper (by norm_num : (0 : ℝ) < 1 / 100) u₀
  exact ⟨p, hper, u₀, u, hsol⟩

end Papers.arxiv_2406_00458
