module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobrick, Florian G. Martin,
   "Well-posedness and long-term behaviour of buffered flows in infinite networks",
   arXiv:2404.14090, https://arxiv.org/abs/2404.14090. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14090.LongTermBehaviour

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Semigroups.Resolvent.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Compact Resolvent and Unperturbed Exponential Decay on Finite Networks

This module formalizes the finite-network spectral and semigroup decay ingredients for Section 5
of Alexander Dobrick and Florian G. Martin,
*Well-posedness and long-term behaviour of buffered flows in infinite networks*
(`arXiv:2404.14090`):

1. **Compact resolvent of `A` on finite networks (`Lemma 5.9`)**: when `V` is finite, `net.Edge`
   and `net.Buf` are finite, so the graph-norm inclusion
   `GraphDomain (flowGenerator net) →L[ℝ] StateSpace net` is compact by the one-dimensional
   Rellich--Kondrachov embedding `W^{1,1}((0, 1)) ↪ L¹((0, 1))`
   (`isCompactOperator_unitIntervalValueL`), and therefore `(flowGenerator net).resolvent μ` is a
   compact operator for every `μ ∈ (flowGenerator net).resolventSet`
   (`isCompactOperator_resolvent_flowGenerator`).
2. **Hille--Yosida resolvent approximation (`strong_approx_by_resolvent`)**: for any strongly
   continuous semigroup `S` with growth bound `(0, M)`,
   `((n + 1 : ℝ)) • S.resolvent hb (n + 1 : ℝ) _ x → x` strongly as `n → ∞`.
3. **Existence of a `1`-eigenvector of `𝔹` on finite networks
   (`exists_oneEigenvalue_adjOp_of_finite`)**:
   Cesàro averages of `(net.adjOp ^ j) (lp.single 1 e₀ 1)` in the compact unit ball of the
   finite-dimensional space `net.EdgeL1` extract a nonzero fixed vector `w = net.adjOp w`.
4. **Exponential decay of the unperturbed semigroup `S₀(t)` on finite strongly connected
   networks (`exists_exp_decay_unperturbedSemigroup_of_finite`)**: using a distance-to-buffer vertex
   weight `γ : V → ℝ` and an integrating-factor Lyapunov functional
   `W_e(x) = γ(head e) exp(-α ∫_x^1 c_e(y)⁻¹ dy)` on `[0, 1]`, we prove exponential decay
   `‖(unperturbedSemigroup net).realOperator t‖ ≤ 8 * Real.exp (-α₀ * t)` for all `t ≥ 0`.

## Main declarations

* `Papers.«arxiv-2404.14090».isCompactOperator_graphInclusion_flowGenerator`,
  `Papers.«arxiv-2404.14090».isCompactOperator_resolvent_flowGenerator` (`Lemma 5.9`)
* `Papers.«arxiv-2404.14090».strong_approx_by_resolvent`
* `Papers.«arxiv-2404.14090».exists_oneEigenvalue_adjOp_of_finite`
* `Papers.«arxiv-2404.14090».exists_exp_decay_unperturbedSemigroup_of_finite`

## Source correspondence

* Section 5 (`\label{section:long-term-behaviour-of-the-flow}`, `arXiv:2404.14090`):
  - Lemma 5.9 (`\label{lemma:generator-compact-resolvent}`, lines 834–840):
    `isCompactOperator_graphInclusion_flowGenerator`,
    `isCompactOperator_resolvent_flowGenerator`.
  - Supporting finite-network ingredients for Theorem 5.8
    (`\label{theorem:norm-convergence-of-the-flow}`, lines 828–846):
    `exists_oneEigenvalue_adjOp_of_finite`,
    `exists_exp_decay_unperturbedSemigroup_of_finite`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Relation Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_14090

open TauCeti.Semigroups

private lemma lp_add_apply'' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x y : lp E p) (i : ι) : (x + y) i = x i + y i := rfl

private lemma lp_smul_apply'' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {p : ℝ≥0∞} (c : ℝ) (x : lp E p) (i : ι) :
    (c • x) i = c • (x i) := rfl

private lemma norm_lp_one_eq_tsum'' {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 1) :
    ‖x‖ = ∑' i : ι, ‖x i‖ := by
  simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).tsum_eq.symm

private lemma finiteDimensional_lp_one_of_finite' {ι : Type*} [Finite ι] :
    FiniteDimensional ℝ (lp (fun _ : ι ↦ ℝ) 1) := by
  cases nonempty_fintype ι
  let equiv : lp (fun _ : ι ↦ ℝ) 1 ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x ↦ (x : ι → ℝ)
      invFun := fun f ↦ ⟨f, by
        change Memℓp f 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
        exact (hasSum_fintype _).summable⟩
      map_add' := fun x y ↦ funext fun i ↦ lp_add_apply'' x y i
      map_smul' := fun c x ↦ funext fun i ↦ lp_smul_apply'' c x i
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  exact equiv.symm.finiteDimensional

/-! ### Section 1: Compact Resolvent on Finite Networks (`Lemma 5.9`) -/

section CompactResolvent

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

private def graphToW11AndBuf [Fintype net.Edge] :
    GraphDomain (flowGenerator net) →L[ℝ] (net.Edge → UnitIntervalW11) × net.BufL1 :=
  let toLin : GraphDomain (flowGenerator net) →ₗ[ℝ] (net.Edge → UnitIntervalW11) × net.BufL1 :=
    { toFun := fun x ↦
        (fun e ↦ edgeW11 net ⟨x.val.1, (flowGenerator_domain net) ▸ x.val.2⟩ e, x.val.1.ofLp.2)
      map_add' := fun x y ↦ by
        refine Prod.ext (funext fun e ↦ ?_) rfl
        have hsum : (⟨(x + y).val.1, (flowGenerator_domain net) ▸ (x + y).val.2⟩ : flowDomain net) =
            ⟨x.val.1, (flowGenerator_domain net) ▸ x.val.2⟩ +
              ⟨y.val.1, (flowGenerator_domain net) ▸ y.val.2⟩ := rfl
        change edgeW11 net ⟨(x + y).val.1, (flowGenerator_domain net) ▸ (x + y).val.2⟩ e =
          edgeW11 net ⟨x.val.1, (flowGenerator_domain net) ▸ x.val.2⟩ e +
            edgeW11 net ⟨y.val.1, (flowGenerator_domain net) ▸ y.val.2⟩ e
        rw [hsum, (edgeW11 net).map_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        refine Prod.ext (funext fun e ↦ ?_) rfl
        have hsm : (⟨(c • x).val.1, (flowGenerator_domain net) ▸ (c • x).val.2⟩ : flowDomain net) =
            c • ⟨x.val.1, (flowGenerator_domain net) ▸ x.val.2⟩ := rfl
        change edgeW11 net ⟨(c • x).val.1, (flowGenerator_domain net) ▸ (c • x).val.2⟩ e =
          (RingHom.id ℝ c) • edgeW11 net ⟨x.val.1, (flowGenerator_domain net) ▸ x.val.2⟩ e
        rw [hsm, (edgeW11 net).map_smul, Pi.smul_apply, RingHom.id_apply] }
  toLin.mkContinuous (max (edgeGraphEquivConst net * 2) 1) fun x ↦ by
    change ‖toLin x‖ ≤ max (edgeGraphEquivConst net * 2) 1 * ‖x‖
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro e
      let f : flowDomain net := ⟨x.val.1, (flowGenerator_domain net) ▸ x.val.2⟩
      have hval : ‖TauCeti.W1p.value (edgeW11 net f e)‖ ≤ ‖x‖ := by
        rw [value_edgeW11 net f e]
        calc ‖(f : StateSpace net).ofLp.1 e‖
            ≤ ‖(f : StateSpace net).ofLp.1‖ :=
              lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) _ e
          _ ≤ ‖(f : StateSpace net)‖ := by
              simp only [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
                ENNReal.toReal_one, Real.rpow_one, one_div_one]
              exact le_add_of_nonneg_right (norm_nonneg _)
          _ ≤ ‖x‖ := x.norm_coe_le
      have hgrad : ‖TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e))‖ ≤ ‖x‖ := by
        rw [← edgeDerivL1_apply net f e]
        have hgen_eq : (flowGenerator net f).ofLp.1 e = edgeDerivL1 net f e := rfl
        rw [← hgen_eq]
        calc ‖(flowGenerator net f).ofLp.1 e‖
            ≤ ‖(flowGenerator net f).ofLp.1‖ :=
              lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) _ e
          _ ≤ ‖flowGenerator net f‖ := by
              simp only [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
                ENNReal.toReal_one, Real.rpow_one, one_div_one]
              exact le_add_of_nonneg_right (norm_nonneg _)
          _ ≤ ‖x‖ := x.norm_apply_le
      calc ‖edgeW11 net f e‖
          ≤ edgeGraphEquivConst net *
              (‖TauCeti.W1p.value (edgeW11 net f e)‖ +
                ‖TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e))‖) :=
            norm_w11_le_edgeGraphEquivConst net e (edgeW11 net f e)
        _ ≤ edgeGraphEquivConst net * (2 * ‖x‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (edgeGraphEquivConst_pos net).le
        _ = edgeGraphEquivConst net * 2 * ‖x‖ := by ring
        _ ≤ max (edgeGraphEquivConst net * 2) 1 * ‖x‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
    · calc ‖x.val.1.ofLp.2‖
          ≤ ‖x.val.1‖ := by
            simp only [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
              ENNReal.toReal_one, Real.rpow_one, one_div_one]
            exact le_add_of_nonneg_left (norm_nonneg _)
        _ ≤ ‖x‖ := x.norm_coe_le
        _ = 1 * ‖x‖ := (one_mul _).symm
        _ ≤ max (edgeGraphEquivConst net * 2) 1 * ‖x‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x)

private def edgeL1SingleCLM [DecidableEq net.Edge] (e : net.Edge) :
    EdgeFuncSpace →L[ℝ] lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 :=
  let toLin : EdgeFuncSpace →ₗ[ℝ] lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 :=
    { toFun := fun h ↦ lp.single (E := fun _ : net.Edge ↦ EdgeFuncSpace) 1 e h
      map_add' := fun h₁ h₂ ↦ lp.single_add (E := fun _ : net.Edge ↦ EdgeFuncSpace) 1 e h₁ h₂
      map_smul' := fun c h ↦ by
        rw [RingHom.id_apply, lp.single_smul (E := fun _ : net.Edge ↦ EdgeFuncSpace)] }
  toLin.mkContinuous 1 fun h ↦ by
    change ‖lp.single (E := fun _ : net.Edge ↦ EdgeFuncSpace) 1 e h‖ ≤ 1 * ‖h‖
    rw [one_mul, lp.norm_single (E := fun _ : net.Edge ↦ EdgeFuncSpace) (by simp)]

private def w11FamilyToEdgeL1 [DecidableEq net.Edge] [Fintype net.Edge] :
    (net.Edge → UnitIntervalW11) →L[ℝ] lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 :=
  ∑ e : net.Edge,
    (edgeL1SingleCLM net e).comp
      (TauCeti.W1p.valueL.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : net.Edge ↦ UnitIntervalW11) e))

private lemma isCompactOperator_w11FamilyToEdgeL1 [DecidableEq net.Edge] [Fintype net.Edge] :
    IsCompactOperator (w11FamilyToEdgeL1 net) := by
  dsimp only [w11FamilyToEdgeL1]
  refine Finset.sum_induction
    (fun e : net.Edge ↦ (edgeL1SingleCLM net e).comp
      (TauCeti.W1p.valueL.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : net.Edge ↦ UnitIntervalW11) e)))
    (fun Op ↦ IsCompactOperator (Op : (net.Edge → UnitIntervalW11) →
      lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1))
    (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    (isCompactOperator_zero :
      IsCompactOperator (0 : (net.Edge → UnitIntervalW11) →
        lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1))
    fun e _ ↦ ?_
  exact (isCompactOperator_unitIntervalValueL.comp_clm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : net.Edge ↦ UnitIntervalW11) e)).clm_comp
    (edgeL1SingleCLM net e)

private def stateSpaceOfProdCLM :
    lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 × net.BufL1 →L[ℝ] StateSpace net :=
  let toLin : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 × net.BufL1 →ₗ[ℝ] StateSpace net :=
    { toFun := fun p ↦ WithLp.toLp 1 p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  toLin.mkContinuous 2 fun p ↦ by
    change ‖WithLp.toLp 1 p‖ ≤ 2 * ‖p‖
    simp only [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
      ENNReal.toReal_one, Real.rpow_one, one_div_one, Prod.norm_def]
    have h1 : (WithLp.toLp 1 p).fst = p.1 := rfl
    have h2 : (WithLp.toLp 1 p).snd = p.2 := rfl
    rw [h1, h2]
    linarith [le_max_left ‖p.1‖ ‖p.2‖, le_max_right ‖p.1‖ ‖p.2‖]

private def w11AndBufToStateSpace [DecidableEq net.Edge] [Fintype net.Edge] :
    (net.Edge → UnitIntervalW11) × net.BufL1 →L[ℝ] StateSpace net :=
  (stateSpaceOfProdCLM net).comp
    ((ContinuousLinearMap.inl ℝ (lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1) net.BufL1).comp
      ((w11FamilyToEdgeL1 net).comp
        (ContinuousLinearMap.fst ℝ (net.Edge → UnitIntervalW11) net.BufL1)) +
    (ContinuousLinearMap.inr ℝ (lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1) net.BufL1).comp
      ((ContinuousLinearMap.id ℝ net.BufL1).comp
        (ContinuousLinearMap.snd ℝ (net.Edge → UnitIntervalW11) net.BufL1)))

private lemma isCompactOperator_w11AndBufToStateSpace [DecidableEq net.Edge] [Fintype net.Edge]
    [Finite net.Buf] :
    IsCompactOperator (w11AndBufToStateSpace net) := by
  have h1 : IsCompactOperator ((w11FamilyToEdgeL1 net).comp
      (ContinuousLinearMap.fst ℝ (net.Edge → UnitIntervalW11) net.BufL1)) :=
    (isCompactOperator_w11FamilyToEdgeL1 net).comp_clm _
  have hfd : FiniteDimensional ℝ net.BufL1 := finiteDimensional_lp_one_of_finite'
  have hid : IsCompactOperator (_root_.id : net.BufL1 → net.BufL1) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := net.BufL1)).mpr hfd
  have h2 : IsCompactOperator ((ContinuousLinearMap.id ℝ net.BufL1).comp
      (ContinuousLinearMap.snd ℝ (net.Edge → UnitIntervalW11) net.BufL1)) :=
    hid.comp_clm (ContinuousLinearMap.snd ℝ (net.Edge → UnitIntervalW11) net.BufL1)
  have h1' : IsCompactOperator
      ((ContinuousLinearMap.inl ℝ (lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1) net.BufL1).comp
        ((w11FamilyToEdgeL1 net).comp
          (ContinuousLinearMap.fst ℝ (net.Edge → UnitIntervalW11) net.BufL1))) :=
    h1.clm_comp (ContinuousLinearMap.inl ℝ (lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1) net.BufL1)
  have h2' : IsCompactOperator
      ((ContinuousLinearMap.inr ℝ (lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1) net.BufL1).comp
        ((ContinuousLinearMap.id ℝ net.BufL1).comp
          (ContinuousLinearMap.snd ℝ (net.Edge → UnitIntervalW11) net.BufL1))) :=
    h2.clm_comp (ContinuousLinearMap.inr ℝ (lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1) net.BufL1)
  dsimp only [w11AndBufToStateSpace]
  exact (h1'.add h2').clm_comp (stateSpaceOfProdCLM net)

private lemma w11AndBufToStateSpace_apply_fst [DecidableEq net.Edge] [Fintype net.Edge]
    (u : net.Edge → UnitIntervalW11) (b : net.BufL1) (e : net.Edge) :
    (w11AndBufToStateSpace net (u, b)).ofLp.1 e = TauCeti.W1p.value (u e) := by
  simp only [w11AndBufToStateSpace, stateSpaceOfProdCLM, w11FamilyToEdgeL1,
    edgeL1SingleCLM, ContinuousLinearMap.comp_apply, add_apply, sum_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.id_apply, LinearMap.mkContinuous_apply]
  change ((∑ k : net.Edge,
      lp.single (E := fun _ : net.Edge ↦ EdgeFuncSpace) 1 k (TauCeti.W1p.valueL (u k))) +
    (0 : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1)) e = TauCeti.W1p.value (u e)
  rw [add_zero, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single e]
  · simp only [TopologicalSpace.Opens.coe_mk, lp.single_apply, Pi.single_eq_same]
    exact TauCeti.W1p.valueL_apply (u e)
  · intro k _ hke
    simp [lp.single_apply, hke]
  · intro he
    exact (he (Finset.mem_univ e)).elim

private lemma w11AndBufToStateSpace_apply_snd [DecidableEq net.Edge] [Fintype net.Edge]
    (u : net.Edge → UnitIntervalW11) (b : net.BufL1) :
    (w11AndBufToStateSpace net (u, b)).ofLp.2 = b := by
  simp only [w11AndBufToStateSpace, stateSpaceOfProdCLM,
    ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.id_apply, LinearMap.mkContinuous_apply]
  exact zero_add b

/-- **Compact graph inclusion on finite networks**: when `V` is finite, the canonical embedding
`graphInclusion (flowGenerator net) : GraphDomain (flowGenerator net) →L[ℝ] StateSpace net` is a
compact operator. -/
theorem isCompactOperator_graphInclusion_flowGenerator [Finite V] :
    IsCompactOperator (graphInclusion (flowGenerator net)) := by
  classical
  have : Finite net.Edge := by change Finite ↥net.graph.arcSet; infer_instance
  have : Finite net.Buf := by change Finite ↥net.buffered; infer_instance
  let : Fintype net.Edge := Fintype.ofFinite net.Edge
  have hfac : graphInclusion (flowGenerator net) =
      (w11AndBufToStateSpace net).comp (graphToW11AndBuf net) := by
    ext x
    refine WithLp.ofLp_injective 1 (Prod.ext ?_ ?_)
    · refine lp.ext (funext fun e ↦ ?_)
      change (x : StateSpace net).ofLp.1 e =
        (w11AndBufToStateSpace net (graphToW11AndBuf net x)).ofLp.1 e
      rw [w11AndBufToStateSpace_apply_fst]
      exact (value_edgeW11 net ⟨x.val.1, (flowGenerator_domain net) ▸ x.val.2⟩ e).symm
    · change (x : StateSpace net).ofLp.2 =
        (w11AndBufToStateSpace net (graphToW11AndBuf net x)).ofLp.2
      exact (w11AndBufToStateSpace_apply_snd net _ _).symm
  rw [hfac]
  exact (isCompactOperator_w11AndBufToStateSpace net).comp_clm _

/-- **Compact resolvent of the buffered flow generator (`Lemma 5.9`)**: when `V` is finite,
`(flowGenerator net).resolvent μ` is a compact operator on `StateSpace net` for every
`μ ∈ (flowGenerator net).resolventSet` (and in particular for every `μ > 0`). -/
theorem isCompactOperator_resolvent_flowGenerator [Finite V] {μ : ℝ}
    (hμ : μ ∈ (flowGenerator net).resolventSet) :
    IsCompactOperator ((flowGenerator net).resolvent μ) := by
  have hfac : (flowGenerator net).resolvent μ =
      (graphInclusion (flowGenerator net)).comp (resolventToGraph (flowGenerator net) μ hμ) := by
    ext x
    rfl
  rw [hfac]
  exact (isCompactOperator_graphInclusion_flowGenerator net).comp_clm _

end CompactResolvent

/-! ### Section 2: Resolvent Approximation and Finite-Network Decay of `S₀(t)` -/

section FiniteDecay

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- Strong Hille--Yosida resolvent approximation: for any strongly continuous semigroup `S` on
`StateSpace net` with growth bound `(0, M)`, `((n + 1 : ℝ)) • S.resolvent hb (n + 1 : ℝ) _ x → x`
in `StateSpace net` as `n → ∞`. -/
theorem strong_approx_by_resolvent (S : StronglyContinuousSemigroup (StateSpace net))
    {M : ℝ} (hb : S.HasGrowthBound 0 M) (x : StateSpace net) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)) • S.resolvent hb (n + 1 : ℝ) (by positivity) x)
      atTop (𝓝 x) := by
  have hlim_zero :
      Tendsto (fun n : ℕ ↦
        ‖((n + 1 : ℝ)) • S.resolvent hb (n + 1 : ℝ) (by positivity) x - x‖)
        atTop (𝓝 0) := by
    have hdom : Integrable (fun u : ℝ ↦ Real.exp (-u) * ((M + 1) * ‖x‖))
        (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_neg_Ioi 0).mul_const ((M + 1) * ‖x‖)
    have hae : ∀ᵐ u ∂(volume.restrict (Ioi 0)),
        Tendsto (fun n : ℕ ↦
          Real.exp (-u) • (S.realOperator (u / (n + 1 : ℝ)) x - x)) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hdiv : Tendsto (fun n : ℕ ↦ u / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      have hcont : ContinuousWithinAt (fun t : ℝ ↦ S.realOperator t x) (Ici 0) 0 :=
        (S.realOperator_continuousOn_Ici x) 0 le_rfl
      have hconv : Tendsto (fun n : ℕ ↦ S.realOperator (u / (n + 1 : ℝ)) x - x) atTop (𝓝 0) := by
        have h1 := hcont.tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdiv
            (Eventually.of_forall fun n ↦ div_nonneg (le_of_lt hu) (by positivity)))
        simpa [S.realOperator_zero_apply] using h1.sub_const x
      simpa using (tendsto_const_nhds (x := Real.exp (-u))).smul hconv
    have hbound : ∀ n : ℕ, ∀ᵐ u ∂(volume.restrict (Ioi 0)),
        ‖Real.exp (-u) • (S.realOperator (u / (n + 1 : ℝ)) x - x)‖ ≤
          Real.exp (-u) * ((M + 1) * ‖x‖) := by
      intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hu_nn : 0 ≤ u / (n + 1 : ℝ) := div_nonneg (le_of_lt hu) (by positivity)
      have hb_u : ‖S.realOperator (u / (n + 1 : ℝ)) x‖ ≤ M * ‖x‖ := by
        calc ‖S.realOperator (u / (n + 1 : ℝ)) x‖
            ≤ ‖S.realOperator (u / (n + 1 : ℝ))‖ * ‖x‖ := (S.realOperator _).le_opNorm x
          _ ≤ M * Real.exp (0 * (u / (n + 1 : ℝ))) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (hb.bound _ hu_nn) (norm_nonneg x)
          _ = M * ‖x‖ := by simp
      calc ‖S.realOperator (u / (n + 1 : ℝ)) x - x‖
          ≤ ‖S.realOperator (u / (n + 1 : ℝ)) x‖ + ‖x‖ := norm_sub_le _ _
        _ ≤ M * ‖x‖ + ‖x‖ := by linarith
        _ = (M + 1) * ‖x‖ := by ring
    have hmeas : ∀ n : ℕ, AEStronglyMeasurable
        (fun u : ℝ ↦ Real.exp (-u) • (S.realOperator (u / (n + 1 : ℝ)) x - x))
        (volume.restrict (Ioi 0)) := by
      intro n
      refine (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.smul ?_
      have hsub : ContinuousOn (fun u : ℝ ↦ S.realOperator (u / (n + 1 : ℝ)) x) (Ioi 0) :=
        (S.realOperator_continuousOn_Ici x).comp
          (continuous_id.div_const _).continuousOn fun u hu ↦
            div_nonneg (le_of_lt hu) (by positivity)
      exact (hsub.aestronglyMeasurable measurableSet_Ioi).sub aestronglyMeasurable_const
    have hint := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun u : ℝ ↦ Real.exp (-u) * ((M + 1) * ‖x‖)) hmeas hdom hbound hae
    simp only [integral_zero] at hint
    have hint_norm : Tendsto (fun n : ℕ ↦
        ‖∫ u in Ioi (0 : ℝ), Real.exp (-u) • (S.realOperator (u / (n + 1 : ℝ)) x - x)‖)
        atTop (𝓝 0) := by
      simpa only [norm_zero] using hint.norm
    refine hint_norm.congr fun n ↦ ?_
    have hlam : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hne : (n + 1 : ℝ) ≠ 0 := hlam.ne'
    have hsub_var :
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) • S.realOperator (u / (n + 1 : ℝ)) x =
        (n + 1 : ℝ) • S.resolvent hb (n + 1 : ℝ) hlam x := by
      have hsc := MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ Real.exp (-u) • S.realOperator (u / (n + 1 : ℝ)) x)
        (0 : ℝ) hlam
      simp only [mul_zero] at hsc
      have hsm : (n + 1 : ℝ) •
          (∫ t in Ioi (0 : ℝ),
            Real.exp (-((n + 1 : ℝ) * t)) • S.realOperator (((n + 1 : ℝ) * t) / (n + 1 : ℝ)) x) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-u) • S.realOperator (u / (n + 1 : ℝ)) x := by
        rw [hsc, smul_smul, mul_inv_cancel₀ hne, one_smul]
      rw [← hsm, S.resolvent_apply hb (n + 1 : ℝ) hlam x]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [mul_div_cancel_left₀ t hne]
    have hx_eq : x = ∫ u in Ioi (0 : ℝ), Real.exp (-u) • x := by
      rw [integral_smul_const, integral_exp_neg_Ioi_zero, one_smul]
    rw [← hsub_var]
    have hrhs :
        (∫ u in Ioi (0 : ℝ), Real.exp (-u) • S.realOperator (u / (n + 1 : ℝ)) x) - x =
        (∫ u in Ioi (0 : ℝ), Real.exp (-u) • S.realOperator (u / (n + 1 : ℝ)) x) -
          ∫ u in Ioi (0 : ℝ), Real.exp (-u) • x := by
      conv_lhs => rhs; rw [hx_eq]
    rw [hrhs]
    have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) • S.realOperator (u / (n + 1 : ℝ)) x)
        (Ioi 0) volume := by
      have h1 : Integrable (fun u : ℝ ↦ Real.exp (-u) •
          (S.realOperator (u / (n + 1 : ℝ)) x - x)) (volume.restrict (Ioi 0)) :=
        Integrable.mono' hdom (hmeas n) (hbound n)
      have h2 : Integrable (fun u : ℝ ↦ Real.exp (-u) • x) (volume.restrict (Ioi 0)) :=
        (integrableOn_exp_neg_Ioi 0).smul_const x
      exact (h1.add h2).congr (Eventually.of_forall fun u ↦ by
        simp only [Pi.add_apply, smul_sub, sub_add_cancel])
    have hint2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) • x) (Ioi 0) volume :=
      (integrableOn_exp_neg_Ioi 0).smul_const x
    rw [← integral_sub hint1 hint2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [smul_sub]
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim_zero

private lemma norm_edgeL1_add_of_nonneg {x y : net.EdgeL1} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ‖x + y‖ = ‖x‖ + ‖y‖ := by
  rw [norm_lp_one_eq_tsum'', norm_lp_one_eq_tsum'', norm_lp_one_eq_tsum'']
  have hcongr : (fun e : net.Edge ↦ ‖(x + y) e‖) = fun e : net.Edge ↦ ‖x e‖ + ‖y e‖ := by
    ext e
    change |x e + y e| = |x e| + |y e|
    rw [abs_of_nonneg (add_nonneg (hx e) (hy e)), abs_of_nonneg (hx e), abs_of_nonneg (hy e)]
  rw [hcongr]
  have hsx : Summable (fun e : net.Edge ↦ ‖x e‖) := by
    simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).summable
  have hsy : Summable (fun e : net.Edge ↦ ‖y e‖) := by
    simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) y).summable
  exact hsx.tsum_add hsy

/-- When `V` is finite, `1 ∈ σ_p(𝔹)`: the column-stochastic operator `net.adjOp` on `ℓ¹(E)` has a
nonnegative unit-norm fixed vector. -/
theorem exists_oneEigenvalue_adjOp_of_finite [Finite V] :
    ∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w := by
  classical
  have : FiniteDimensional ℝ net.EdgeL1 := finiteDimensional_lp_one_of_finite'
  let e₀ : net.Edge := Classical.arbitrary net.Edge
  let w₀ : net.EdgeL1 := lp.single (E := fun _ : net.Edge ↦ ℝ) 1 e₀ 1
  have hw₀_nn : 0 ≤ w₀ := fun e ↦ by
    by_cases he : e = e₀
    · subst he; simp [w₀]
    · simp [w₀, lp.single_apply, he]
  have hw₀_norm : ‖w₀‖ = 1 := by simp [w₀, lp.norm_single]
  let B : net.EdgeL1 →L[ℝ] net.EdgeL1 := net.adjOp
  have hpow : ∀ j : ℕ, 0 ≤ (B ^ j) w₀ ∧ ‖(B ^ j) w₀‖ = 1 := by
    intro j
    induction j with
    | zero => exact ⟨hw₀_nn, hw₀_norm⟩
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact ⟨net.adjOp_nonneg ih.1, (net.norm_adjOp_eq_of_nonneg ih.1).trans ih.2⟩
  let s : ℕ → net.EdgeL1 := fun N ↦ ((N + 1 : ℝ)⁻¹) • ∑ j ∈ Finset.range (N + 1), (B ^ j) w₀
  have hs_mem : ∀ N : ℕ, s N ∈ Metric.closedBall (0 : net.EdgeL1) 1 := by
    intro N
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [s]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ((N + 1 : ℝ)⁻¹) * ‖∑ j ∈ Finset.range (N + 1), (B ^ j) w₀‖
        ≤ ((N + 1 : ℝ)⁻¹) * ∑ j ∈ Finset.range (N + 1), ‖(B ^ j) w₀‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ((N + 1 : ℝ)⁻¹) * ((N + 1 : ℝ) * 1) := by simp [fun j ↦ (hpow j).2]
      _ = 1 := by field_simp
  have hdiff_lim : Tendsto (fun N : ℕ ↦ ‖B (s N) - s N‖) atTop (𝓝 0) := by
    have htele : ∀ N : ℕ,
        B (s N) - s N = ((N + 1 : ℝ)⁻¹) • ((B ^ (N + 1)) w₀ - w₀) := by
      intro N
      dsimp only [s]
      rw [map_smul, ← smul_sub, map_sum]
      have hshift : (∑ j ∈ Finset.range (N + 1), B ((B ^ j) w₀)) -
          ∑ j ∈ Finset.range (N + 1), (B ^ j) w₀ = (B ^ (N + 1)) w₀ - w₀ := by
        have hstep : ∀ j : ℕ, B ((B ^ j) w₀) = (B ^ (j + 1)) w₀ := fun j ↦ by
          rw [pow_succ', mul_apply_eq_comp]
        simp_rw [hstep]
        rw [← Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ (B ^ j) w₀) (N + 1),
          pow_zero, one_apply_eq_self]
      rw [hshift]
    have hbound : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ)⁻¹) * 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)).mul_const 2
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hbound
    rw [htele N, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (norm_sub_le _ _).trans (by linarith [(hpow (N + 1)).2, hw₀_norm])
  obtain ⟨w, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : net.EdgeL1) 1).tendsto_subseq hs_mem
  have hw_fix : B w = w := by
    have h1 : Tendsto (fun k : ℕ ↦ B (s (φ k)) - s (φ k)) atTop (𝓝 (B w - w)) :=
      ((B.continuous.tendsto w).comp hφ_lim).sub hφ_lim
    have h2 : Tendsto (fun k : ℕ ↦ B (s (φ k)) - s (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hdiff_lim.comp hφ_mono.tendsto_atTop)
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hw_norm : ‖w‖ = 1 := by
    have hs_norm : ∀ N : ℕ, ‖s N‖ = 1 := by
      intro N
      dsimp only [s]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hnorm_sum : ‖∑ j ∈ Finset.range (N + 1), (B ^ j) w₀‖ =
          ∑ j ∈ Finset.range (N + 1), ‖(B ^ j) w₀‖ := by
        induction Finset.range (N + 1) using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha,
            norm_edgeL1_add_of_nonneg net (hpow a).1 (Finset.sum_nonneg fun j _ ↦ (hpow j).1), ih]
      rw [hnorm_sum]
      simp only [(hpow _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      field_simp
    have hlim_norm : Tendsto (fun k : ℕ ↦ ‖s (φ k)‖) atTop (𝓝 ‖w‖) := hφ_lim.norm
    have hconst : (fun k : ℕ ↦ ‖s (φ k)‖) = fun _ ↦ 1 := funext fun k ↦ hs_norm (φ k)
    rw [hconst] at hlim_norm
    exact tendsto_nhds_unique hlim_norm tendsto_const_nhds
  exact ⟨w, norm_ne_zero_iff.mp (by linarith), hw_fix⟩

private def CanReachBuf : ℕ → V → Prop
  | 0, v => v ∈ net.buffered
  | n + 1, v => v ∈ net.buffered ∨ ∃ w : V, net.graph.Adj v w ∧ CanReachBuf n w

private lemma exists_canReachBuf (hconn : net.graph.IsStronglyConnected) (v : V) :
    ∃ n : ℕ, CanReachBuf net n v := by
  obtain ⟨vB, hvB⟩ := net.buffered_nonempty
  have hreach : ReflTransGen net.graph.Adj v vB := hconn v vB
  refine ReflTransGen.head_induction_on hreach ⟨0, hvB⟩ ?_
  rintro a b hadj _ ⟨n, hn⟩
  exact ⟨n + 1, Or.inr ⟨b, hadj, hn⟩⟩

private def distToBuf (hconn : net.graph.IsStronglyConnected) (v : V) : ℕ := by
  classical
  exact Nat.find (exists_canReachBuf net hconn v)

private lemma exists_adj_distToBuf_lt (hconn : net.graph.IsStronglyConnected) {v : V}
    (hv : v ∉ net.buffered) :
    ∃ w : V, net.graph.Adj v w ∧ distToBuf net hconn w + 1 ≤ distToBuf net hconn v := by
  classical
  have hspec : CanReachBuf net (distToBuf net hconn v) v :=
    Nat.find_spec (exists_canReachBuf net hconn v)
  cases hd : distToBuf net hconn v with
  | zero =>
    rw [hd] at hspec
    exact (hv hspec).elim
  | succ m =>
    rw [hd] at hspec
    rcases hspec with hv' | ⟨w, hadj, hw⟩
    · exact (hv hv').elim
    · exact ⟨w, hadj, Nat.succ_le_succ (Nat.find_min' _ hw)⟩

private lemma exists_vertexWeight_of_stronglyConnected [Finite V]
    (hconn : net.graph.IsStronglyConnected) :
    ∃ (γ : V → ℝ) (δ : ℝ),
      0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ v : V, 1 / 2 ≤ γ v ∧ γ v ≤ 1) ∧
      (∀ v : net.Unbuf,
        (∑' e : net.Edge, net.weight v.1 e * γ (net.head e)) + δ ≤ γ v.1) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype net.Edge := Fintype.ofFinite net.Edge
  let wSet : Finset ℝ := Finset.univ.image (fun e : net.Edge ↦ net.weight (net.tail e) e)
  have hwSet : wSet.Nonempty := Finset.univ_nonempty.image _
  let wMin : ℝ := wSet.min' hwSet
  have hwMin_pos : 0 < wMin := by
    rw [Finset.lt_min'_iff]
    rintro y hy
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hy
    exact net.weight_pos_of_eq_tail e
  have hwMin_le : ∀ e : net.Edge, wMin ≤ net.weight (net.tail e) e := fun e ↦
    Finset.min'_le wSet _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  let r : ℝ := min (1 / 2) (wMin / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_lt_one : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_le_half_wMin : 2 * r ≤ wMin := by linarith [min_le_right (1 / 2) (wMin / 2)]
  let dMax : ℕ := Finset.univ.sup (distToBuf net hconn)
  have hdMax_ge : ∀ v : V, distToBuf net hconn v ≤ dMax := fun v ↦
    Finset.le_sup (Finset.mem_univ v)
  let γ : V → ℝ := fun v ↦ 1 - (1 / 2) * r ^ (distToBuf net hconn v)
  let δ : ℝ := (1 / 2) * r ^ dMax
  refine ⟨γ, δ, by positivity, ?_, fun v ↦ ⟨?_, ?_⟩, fun v ↦ ?_⟩
  · have hp : r ^ dMax ≤ 1 := pow_le_one₀ hr_pos.le hr_lt_one.le
    dsimp only [δ]; linarith
  · have hp : r ^ (distToBuf net hconn v) ≤ 1 := pow_le_one₀ hr_pos.le hr_lt_one.le
    dsimp only [γ]; linarith
  · have hp : 0 ≤ (1 / 2) * r ^ (distToBuf net hconn v) := by positivity
    dsimp only [γ]; linarith
  · rw [tsum_fintype]
    obtain ⟨w₀, hadj₀, hd₀⟩ := exists_adj_distToBuf_lt net hconn v.2
    let e₀ : net.Edge := ⟨(v.1, w₀), hadj₀⟩
    have hsplit : (∑ e : net.Edge, net.weight v.1 e * γ (net.head e)) =
        1 - (1 / 2) *
          ∑ e : net.Edge, net.weight v.1 e * r ^ (distToBuf net hconn (net.head e)) := by
      dsimp only [γ]
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_assoc]
      have htsum : (∑ e : net.Edge, net.weight v.1 e) = 1 := by
        simpa [tsum_fintype] using net.tsum_weight_eq_one v.1
      rw [htsum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    have hterm_ge : δ + (1 / 2) * r ^ (distToBuf net hconn v.1) ≤
        (1 / 2) * ∑ e : net.Edge, net.weight v.1 e * r ^ (distToBuf net hconn (net.head e)) := by
      have hsingle : net.weight v.1 e₀ * r ^ (distToBuf net hconn (net.head e₀)) ≤
          ∑ e : net.Edge, net.weight v.1 e * r ^ (distToBuf net hconn (net.head e)) :=
        Finset.single_le_sum
          (f := fun e : net.Edge ↦ net.weight v.1 e * r ^ (distToBuf net hconn (net.head e)))
          (fun e _ ↦ mul_nonneg (net.weight_nonneg v.1 e) (by positivity))
          (Finset.mem_univ e₀)
      have hhead_e₀ : net.head e₀ = w₀ := rfl
      have hpow_ge :
          r ^ (distToBuf net hconn v.1 - 1) ≤ r ^ (distToBuf net hconn (net.head e₀)) := by
        rw [hhead_e₀]
        exact pow_le_pow_of_le_one hr_pos.le hr_lt_one.le (by omega)
      have hw₀_ge : wMin ≤ net.weight v.1 e₀ := hwMin_le e₀
      have hpow_dMax : r ^ dMax ≤ r ^ (distToBuf net hconn v.1) :=
        pow_le_pow_of_le_one hr_pos.le hr_lt_one.le (hdMax_ge v.1)
      have hd_pos : 1 ≤ distToBuf net hconn v.1 := by omega
      have hpow_succ : r * r ^ (distToBuf net hconn v.1 - 1) = r ^ (distToBuf net hconn v.1) := by
        conv_rhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
      dsimp only [δ]
      calc (1 / 2) * r ^ dMax + (1 / 2) * r ^ (distToBuf net hconn v.1)
          ≤ (1 / 2) * r ^ (distToBuf net hconn v.1) + (1 / 2) * r ^ (distToBuf net hconn v.1) := by
            linarith
        _ = (1 / 2) * (2 * r * r ^ (distToBuf net hconn v.1 - 1)) := by
            rw [mul_assoc (2 : ℝ) r, hpow_succ]; ring
        _ ≤ (1 / 2) * (wMin * r ^ (distToBuf net hconn (net.head e₀))) := by
            gcongr
        _ ≤ (1 / 2) * (net.weight v.1 e₀ * r ^ (distToBuf net hconn (net.head e₀))) := by
            gcongr
        _ ≤ (1 / 2) *
              ∑ e : net.Edge, net.weight v.1 e * r ^ (distToBuf net hconn (net.head e)) := by
            gcongr
    dsimp only [γ]
    linarith

private lemma exists_edgeLyapunovW11 (e : net.Edge) (γ₁ α : ℝ) (hγ₁ : 0 < γ₁) (hα : 0 < α) :
    ∃ W : UnitIntervalW11,
      evalOneL W = γ₁ ∧
      γ₁ * Real.exp (-α / net.cMin) ≤ evalZeroL W ∧
      (∀ x : Icc (0 : ℝ) 1, 0 < w11Rep W x ∧ w11Rep W x ≤ γ₁) ∧
      TauCeti.W1p.gradient W =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ α * (w11Rep (net.vel e) (Set.projIcc 0 1 zero_le_one x))⁻¹ *
          w11Rep W (Set.projIcc 0 1 zero_le_one x) := by
  let Fc : ℝ → ℝ := fun y ↦ w11Rep (net.vel e) (Set.projIcc 0 1 zero_le_one y)
  have hFc_cont : Continuous Fc := (w11Rep (net.vel e)).continuous.comp continuous_projIcc
  have hFc_pos : ∀ y : ℝ, 0 < Fc y := fun y ↦ vel_w11Rep_pos net e _
  let q : ℝ → ℝ := fun y ↦ α * (Fc y)⁻¹
  have hq_cont : Continuous q := continuous_const.mul (hFc_cont.inv₀ fun y ↦ (hFc_pos y).ne')
  let φ : ℝ → ℝ := fun x ↦ γ₁ * Real.exp (∫ y in (1 : ℝ)..x, q y)
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (q x * φ x) x := by
    intro x
    have hI : HasDerivAt (fun t ↦ ∫ y in (1 : ℝ)..t, q y) (q x) x :=
      intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 1 x)
        (hq_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hq_cont.continuousAt
    have hexp : HasDerivAt (fun t ↦ Real.exp (∫ y in (1 : ℝ)..t, q y))
        (Real.exp (∫ y in (1 : ℝ)..x, q y) * q x) x := Real.hasDerivAt_exp _ |>.comp x hI
    simpa [φ, mul_comm, mul_left_comm, mul_assoc] using hexp.const_mul γ₁
  have hφ_cont : Continuous φ :=
    continuous_const.mul (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hq_cont.intervalIntegrable a b) 1))
  have hcont_rhs : Continuous (fun t ↦ q t * φ t) := hq_cont.mul hφ_cont
  have hφ_ac : AbsolutelyContinuousOnInterval φ 0 1 := by
    have hint_ac : AbsolutelyContinuousOnInterval (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, q t * φ t) 0 1 :=
      (hcont_rhs.intervalIntegrable 0 1).absolutelyContinuousOnInterval_intervalIntegral'
        left_mem_uIcc
    have hconst_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ φ 0) 0 1 :=
      (LipschitzWith.const (φ 0)).comp_absolutelyContinuousOnInterval hint_ac
    refine (hint_ac.fun_add hconst_ac).congr fun x _ ↦ ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hφ_deriv t) (hcont_rhs.intervalIntegrable 0 x)
    dsimp only [Pi.add_apply]
    linarith
  have hqφ_int : IntegrableOn (fun x ↦ q x * φ x) (Ioo (0 : ℝ) 1) volume :=
    hcont_rhs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hderiv_ae : deriv φ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ q x * φ x := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun x _ ↦ (hφ_deriv x).deriv
  obtain ⟨W, hW_val, hW_grad⟩ := hφ_ac.exists_w1p_value_gradient_ae_eq
    ((memLp_one_iff_integrable.2 hqφ_int).ae_eq hderiv_ae.symm)
  let wMap : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ φ x.1, hφ_cont.continuousOn.domRestrict⟩
  have hwMap_apply : ∀ y : Icc (0 : ℝ) 1, wMap y = φ y.1 := fun _ ↦ rfl
  have hrep : w11Rep W = wMap := by
    apply (w11Rep_eq_iff W wMap).2
    filter_upwards [hW_val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmem)]
    exact ht
  refine ⟨W, ?_, ?_, fun x ↦ ?_, ?_⟩
  · rw [evalOneL_apply, hrep, hwMap_apply]
    dsimp only [φ]
    simp
  · rw [evalZeroL_apply, hrep, hwMap_apply]
    dsimp only [φ]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hγ₁.le
    rw [intervalIntegral.integral_symm 0 1, neg_div, neg_le_neg_iff]
    have hq_le : ∀ y ∈ Icc (0 : ℝ) 1, q y ≤ α / net.cMin := by
      intro y hy
      dsimp only [q, Fc]
      rw [Set.projIcc_of_mem zero_le_one hy, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ net.cMin_pos ?_) hα.le
      rw [w11Rep_def]
      exact net.cMin_le_vel e ⟨y, hy⟩
    calc (∫ y in (0 : ℝ)..1, q y)
        ≤ ∫ _y in (0 : ℝ)..1, α / net.cMin :=
          intervalIntegral.integral_mono_on zero_le_one
            (hq_cont.intervalIntegrable 0 1) intervalIntegrable_const hq_le
      _ = α / net.cMin := by simp
  · rw [hrep, hwMap_apply]
    dsimp only [φ]
    refine ⟨mul_pos hγ₁ (Real.exp_pos _), ?_⟩
    have hint_nn : 0 ≤ ∫ y in x.1..1, q y :=
      intervalIntegral.integral_nonneg x.2.2 fun y _ ↦
        mul_nonneg hα.le (inv_nonneg.mpr (hFc_pos y).le)
    rw [intervalIntegral.integral_symm x.1 1]
    calc γ₁ * Real.exp (-∫ y in x.1..1, q y)
        ≤ γ₁ * 1 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn)) hγ₁.le
      _ = γ₁ := mul_one γ₁
  · filter_upwards [hW_grad, ae_restrict_mem measurableSet_Ioo] with x hx hxmem
    rw [hx, hrep, hwMap_apply]
    refine (hφ_deriv x).deriv.trans ?_
    dsimp only [q, Fc]
    rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxmem)]

private lemma integrableOn_mul_w11Rep_Ioo (u : EdgeFuncSpace) (W : UnitIntervalW11) :
    IntegrableOn (fun x : ℝ ↦ (u : ℝ → ℝ) x * w11Rep W (Set.projIcc 0 1 zero_le_one x))
      (Ioo (0 : ℝ) 1) volume := by
  rw [IntegrableOn]
  have h := (MeasureTheory.L1.integrable_coeFn u).bdd_mul
    (f := fun x : ℝ ↦ w11Rep W (Set.projIcc 0 1 zero_le_one x))
    ((w11Rep W).continuous.comp continuous_projIcc).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (w11Rep W).norm_coe_le_norm _)
  exact h.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)

private def lyapunovFunctional [Fintype net.Edge] [Fintype net.Buf]
    (W : net.Edge → UnitIntervalW11) : StateSpace net →L[ℝ] ℝ :=
  let edgeTerm : net.Edge → StateSpace net →L[ℝ] ℝ := fun e ↦
    let g : ℝ → ℝ := fun x ↦ w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)
    let toLin : StateSpace net →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∫ x in Ioo (0 : ℝ) 1, (f.ofLp.1 e : ℝ → ℝ) x * g x
        map_add' := fun f₁ f₂ ↦ by
          have hae : (fun x : ℝ ↦ (f₁.ofLp.1 e + f₂.ofLp.1 e : EdgeFuncSpace) x * g x) =ᵐ[
              volume.restrict (Ioo (0 : ℝ) 1)]
              fun x : ℝ ↦ (f₁.ofLp.1 e : ℝ → ℝ) x * g x + (f₂.ofLp.1 e : ℝ → ℝ) x * g x := by
            filter_upwards [Lp.coeFn_add (f₁.ofLp.1 e) (f₂.ofLp.1 e)] with x hx
            rw [hx, Pi.add_apply, add_mul]
          exact (integral_congr_ae hae).trans
            (integral_add (integrableOn_mul_w11Rep_Ioo (f₁.ofLp.1 e) (W e))
              (integrableOn_mul_w11Rep_Ioo (f₂.ofLp.1 e) (W e)))
        map_smul' := fun c f ↦ by
          have hae : (fun x : ℝ ↦ (c • f.ofLp.1 e : EdgeFuncSpace) x * g x) =ᵐ[
              volume.restrict (Ioo (0 : ℝ) 1)]
              fun x : ℝ ↦ c * ((f.ofLp.1 e : ℝ → ℝ) x * g x) := by
            filter_upwards [Lp.coeFn_smul c (f.ofLp.1 e)] with x hx
            rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [RingHom.id_apply]
          exact (integral_congr_ae hae).trans (integral_const_mul c _) }
    toLin.mkContinuous (‖w11Rep (W e)‖) fun f ↦ by
      change ‖∫ x in Ioo (0 : ℝ) 1, (f.ofLp.1 e : ℝ → ℝ) x * g x‖ ≤ ‖w11Rep (W e)‖ * ‖f‖
      have hf_int := integrableOn_mul_w11Rep_Ioo (f.ofLp.1 e) (W e)
      calc ‖∫ x in Ioo (0 : ℝ) 1, (f.ofLp.1 e : ℝ → ℝ) x * g x‖
          ≤ ∫ x in Ioo (0 : ℝ) 1, ‖(f.ofLp.1 e : ℝ → ℝ) x * g x‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ioo (0 : ℝ) 1, ‖w11Rep (W e)‖ * ‖(f.ofLp.1 e : ℝ → ℝ) x‖ := by
            refine integral_mono_ae hf_int.norm
              ((MeasureTheory.L1.integrable_coeFn (f.ofLp.1 e)).norm.const_mul _)
              (Eventually.of_forall fun x ↦ ?_)
            change ‖(f.ofLp.1 e : ℝ → ℝ) x * g x‖ ≤ ‖w11Rep (W e)‖ * ‖(f.ofLp.1 e : ℝ → ℝ) x‖
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right ((w11Rep (W e)).norm_coe_le_norm _) (norm_nonneg _)
        _ = ‖w11Rep (W e)‖ * ‖f.ofLp.1 e‖ := by
            rw [integral_const_mul, L1.norm_eq_integral_norm]
        _ ≤ ‖w11Rep (W e)‖ * ‖f‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc ‖f.ofLp.1 e‖
                ≤ ‖f.ofLp.1‖ :=
                  lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) _ e
              _ ≤ ‖f‖ := by
                  simp only [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
                    ENNReal.toReal_one, Real.rpow_one, one_div_one]
                  exact le_add_of_nonneg_right (norm_nonneg _)
  let bufTerm : net.Buf → StateSpace net →L[ℝ] ℝ := fun v ↦
    let toLin : StateSpace net →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ 2 * f.ofLp.2 v
        map_add' := fun f₁ f₂ ↦ by
          change 2 * (f₁.ofLp.2 v + f₂.ofLp.2 v) = 2 * f₁.ofLp.2 v + 2 * f₂.ofLp.2 v
          ring
        map_smul' := fun c f ↦ by
          change 2 * (c * f.ofLp.2 v) = (RingHom.id ℝ c) • (2 * f.ofLp.2 v)
          rw [RingHom.id_apply, smul_eq_mul]
          ring }
    toLin.mkContinuous 2 fun f ↦ by
      change |2 * f.ofLp.2 v| ≤ 2 * ‖f‖
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc |f.ofLp.2 v|
          = ‖f.ofLp.2 v‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f.ofLp.2‖ := lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) _ v
        _ ≤ ‖f‖ := by
            simp only [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
              ENNReal.toReal_one, Real.rpow_one, one_div_one]
            exact le_add_of_nonneg_left (norm_nonneg _)
  (∑ e : net.Edge, edgeTerm e) + ∑ v : net.Buf, bufTerm v

private lemma lyapunovFunctional_apply [Fintype net.Edge] [Fintype net.Buf]
    (W : net.Edge → UnitIntervalW11) (f : StateSpace net) :
    lyapunovFunctional net W f =
      (∑ e : net.Edge, ∫ x in Ioo (0 : ℝ) 1,
        (f.ofLp.1 e : ℝ → ℝ) x * w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)) +
        ∑ v : net.Buf, 2 * f.ofLp.2 v := by
  dsimp only [lyapunovFunctional]
  simp only [add_apply, sum_apply]
  rfl

private lemma ae_nonneg_of_edgeFuncSpace_nonneg {u : EdgeFuncSpace} (hu : (0 : EdgeFuncSpace) ≤ u) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ (u : ℝ → ℝ) x :=
  (Lp.coeFn_nonneg u).2 hu

private lemma exists_lyapunovFunctional_dissipative [Finite V]
    (hconn : net.graph.IsStronglyConnected) :
    ∃ (L : StateSpace net →L[ℝ] ℝ) (α₀ : ℝ),
      0 < α₀ ∧
      (∀ f : StateSpace net, 0 ≤ f → (1 / 4) * ‖f‖ ≤ L f ∧ L f ≤ 2 * ‖f‖) ∧
      (∀ f : flowDomain net, 0 ≤ (f : StateSpace net) →
        L (unperturbedGenerator net f) ≤ -α₀ * L (f : StateSpace net)) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype net.Edge := Fintype.ofFinite net.Edge
  let : Fintype net.Buf := Fintype.ofFinite net.Buf
  have : Nonempty net.Buf :=
    ⟨⟨net.buffered_nonempty.some, net.buffered_nonempty.choose_spec⟩⟩
  obtain ⟨γ, δ, hδ_pos, hδ_le, hγ_bounds, hγ_unbuf⟩ :=
    exists_vertexWeight_of_stronglyConnected net hconn
  let α : ℝ := min 1 (net.cMin * (δ / 2))
  have hα_pos : 0 < α := lt_min zero_lt_one (mul_pos net.cMin_pos (by positivity))
  have hα_le : α / net.cMin ≤ δ / 2 :=
    (div_le_iff₀ net.cMin_pos).mpr (by linarith [min_le_right 1 (net.cMin * (δ / 2))])
  have hexp_ge : 1 - δ / 2 ≤ Real.exp (-α / net.cMin) := by
    have h1 : (-α / net.cMin) + 1 ≤ Real.exp (-α / net.cMin) :=
      Real.add_one_le_exp (-α / net.cMin)
    have h2 : -α / net.cMin = -(α / net.cMin) := neg_div _ _
    linarith
  have hW_ex : ∀ e : net.Edge, ∃ W : UnitIntervalW11,
      evalOneL W = γ (net.head e) ∧
      γ (net.head e) * Real.exp (-α / net.cMin) ≤ evalZeroL W ∧
      (∀ x : Icc (0 : ℝ) 1, 0 < w11Rep W x ∧ w11Rep W x ≤ γ (net.head e)) ∧
      TauCeti.W1p.gradient W =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ α * (w11Rep (net.vel e) (Set.projIcc 0 1 zero_le_one x))⁻¹ *
          w11Rep W (Set.projIcc 0 1 zero_le_one x) := fun e ↦
    exists_edgeLyapunovW11 net e (γ (net.head e)) α
      (by linarith [(hγ_bounds (net.head e)).1]) hα_pos
  choose W hW_one hW_zero hW_bounds hW_grad using hW_ex
  have hW_ge_quarter : ∀ (e : net.Edge) (x : Icc (0 : ℝ) 1), 1 / 4 ≤ w11Rep (W e) x := by
    intro e x
    have h0_ge : 1 / 4 ≤ evalZeroL (W e) := by
      have h1 : γ (net.head e) * (1 - δ / 2) ≤ evalZeroL (W e) :=
        (mul_le_mul_of_nonneg_left hexp_ge (by linarith [(hγ_bounds (net.head e)).1])).trans
          (hW_zero e)
      nlinarith [(hγ_bounds (net.head e)).1]
    have hmono : evalZeroL (W e) ≤ w11Rep (W e) x := by
      rw [evalZeroL_apply, ← sub_nonneg]
      have hsub := integral_gradient_eq_w11Rep_sub (W e)
        ⟨0, Set.left_mem_Icc.2 zero_le_one⟩ x
      rw [← hsub, intervalIntegral.integral_of_le x.2.1, integral_Ioc_eq_integral_Ioo]
      refine integral_nonneg_of_ae ?_
      have hres : volume.restrict (Ioo (0 : ℝ) x.1) ≤ volume.restrict (Ioo (0 : ℝ) 1) :=
        Measure.restrict_mono (Ioo_subset_Ioo_right x.2.2) le_rfl
      filter_upwards [ae_mono hres (hW_grad e)] with r hr
      rw [hr]
      exact mul_nonneg (mul_nonneg hα_pos.le
        (inv_nonneg.mpr (vel_w11Rep_pos net e _).le)) (hW_bounds e _).1.le
    linarith
  have hW_le_one : ∀ (e : net.Edge) (x : Icc (0 : ℝ) 1), w11Rep (W e) x ≤ 1 := fun e x ↦
    (hW_bounds e x).2.trans (hγ_bounds (net.head e)).2
  obtain ⟨L, hL_def⟩ : ∃ L : StateSpace net →L[ℝ] ℝ, L = lyapunovFunctional net W := ⟨_, rfl⟩
  have hL_equiv : ∀ f : StateSpace net, 0 ≤ f → (1 / 4) * ‖f‖ ≤ L f ∧ L f ≤ 2 * ‖f‖ := by
    intro f hf
    rw [hL_def, norm_stateSpace_eq, tsum_fintype, tsum_fintype, lyapunovFunctional_apply]
    have hedge_bounds : ∀ e : net.Edge,
        (1 / 4) * ‖f.ofLp.1 e‖ ≤
          (∫ x in Ioo (0 : ℝ) 1,
            (f.ofLp.1 e : ℝ → ℝ) x * w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)) ∧
        (∫ x in Ioo (0 : ℝ) 1,
            (f.ofLp.1 e : ℝ → ℝ) x * w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)) ≤
          2 * ‖f.ofLp.1 e‖ := by
      intro e
      have hae_nn : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ (f.ofLp.1 e : ℝ → ℝ) x :=
        ae_nonneg_of_edgeFuncSpace_nonneg (hf.1 e)
      have hnorm_e : ‖f.ofLp.1 e‖ = ∫ x in Ioo (0 : ℝ) 1, (f.ofLp.1 e : ℝ → ℝ) x := by
        rw [L1.norm_eq_integral_norm]
        refine integral_congr_ae ?_
        filter_upwards [hae_nn] with x hx
        rw [Real.norm_of_nonneg hx]
      rw [hnorm_e, ← integral_const_mul, ← integral_const_mul]
      refine ⟨integral_mono_ae ((MeasureTheory.L1.integrable_coeFn (f.ofLp.1 e)).const_mul _)
          (integrableOn_mul_w11Rep_Ioo (f.ofLp.1 e) (W e)) ?_,
        integral_mono_ae (integrableOn_mul_w11Rep_Ioo (f.ofLp.1 e) (W e))
          ((MeasureTheory.L1.integrable_coeFn (f.ofLp.1 e)).const_mul _) ?_⟩
      · filter_upwards [hae_nn] with x hx
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hW_ge_quarter e _) hx
      · filter_upwards [hae_nn] with x hx
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right
          ((hW_le_one e _).trans (by norm_num : (1 : ℝ) ≤ 2)) hx
    have hbuf_bounds : ∀ v : net.Buf,
        (1 / 4) * ‖f.ofLp.2 v‖ ≤ 2 * f.ofLp.2 v ∧ 2 * f.ofLp.2 v ≤ 2 * ‖f.ofLp.2 v‖ := by
      intro v
      have hbv : 0 ≤ f.ofLp.2 v := hf.2 v
      rw [Real.norm_of_nonneg hbv]
      constructor <;> linarith
    refine ⟨?_, ?_⟩
    · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      exact add_le_add
        (Finset.sum_le_sum fun e _ ↦ (hedge_bounds e).1)
        (Finset.sum_le_sum fun v _ ↦ (hbuf_bounds v).1)
    · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      exact add_le_add
        (Finset.sum_le_sum fun e _ ↦ (hedge_bounds e).2)
        (Finset.sum_le_sum fun v _ ↦ (hbuf_bounds v).2)
  let kSet : Finset ℝ := Finset.univ.image net.rate
  have hkSet : kSet.Nonempty := Finset.univ_nonempty.image net.rate
  let kMin : ℝ := kSet.min' hkSet
  have hkMin_pos : 0 < kMin := by
    rw [Finset.lt_min'_iff]
    rintro y hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    exact net.rate_pos v
  have hkMin_le : ∀ v : net.Buf, kMin ≤ net.rate v := fun v ↦
    Finset.min'_le kSet _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  let α₀ : ℝ := min α (kMin / 2)
  have hα₀_pos : 0 < α₀ := lt_min hα_pos (by positivity)
  refine ⟨L, α₀, hα₀_pos, hL_equiv, fun f hf ↦ ?_⟩
  rw [hL_def, lyapunovFunctional_apply, lyapunovFunctional_apply, unperturbedGenerator_apply]
  have hibp : ∀ e : net.Edge,
      (∫ x in Ioo (0 : ℝ) 1,
        (edgeDerivL1 net f e : ℝ → ℝ) x * w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)) =
      (net.velOne e * evalOneL (edgeW11 net f e)) * γ (net.head e) -
        (net.velZero e * evalZeroL (edgeW11 net f e)) * evalZeroL (W e) -
        α * ∫ x in Ioo (0 : ℝ) 1,
          ((f : StateSpace net).ofLp.1 e : ℝ → ℝ) x *
            w11Rep (W e) (Set.projIcc 0 1 zero_le_one x) := by
    intro e
    let cu : UnitIntervalW11 := w11Mul (net.vel e) (edgeW11 net f e)
    have hftc := integral_gradient_eq_evalOne_sub_evalZero (w11Mul cu (W e))
    have hgrad_split :
        (∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.gradient (w11Mul cu (W e)) x) =
        (∫ x in Ioo (0 : ℝ) 1,
          (edgeDerivL1 net f e : ℝ → ℝ) x * w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)) +
        α * ∫ x in Ioo (0 : ℝ) 1,
          ((f : StateSpace net).ofLp.1 e : ℝ → ℝ) x *
            w11Rep (W e) (Set.projIcc 0 1 zero_le_one x) := by
      rw [← integral_const_mul,
        ← integral_add (integrableOn_mul_w11Rep_Ioo (edgeDerivL1 net f e) (W e))
          ((integrableOn_mul_w11Rep_Ioo ((f : StateSpace net).ofLp.1 e) (W e)).const_mul α)]
      refine integral_congr_ae ?_
      filter_upwards [gradient_w11Mul_ae cu (W e), value_ae_eq_w11Rep (W e),
        value_w11Mul_ae (net.vel e) (edgeW11 net f e),
        value_ae_eq_w11Rep (net.vel e), value_ae_eq_w11Rep (edgeW11 net f e),
        hW_grad e, ae_restrict_mem measurableSet_Ioo] with x hg hw_val hcu hc_val hu_val hwg hxmem
      have hfe_val : ((f : StateSpace net).ofLp.1 e : ℝ → ℝ) x =
          w11Rep (edgeW11 net f e) (Set.projIcc 0 1 zero_le_one x) := by
        rw [← value_edgeW11 net f e, hu_val]
      have hderiv_val : (edgeDerivL1 net f e : ℝ → ℝ) x = TauCeti.W1p.gradient cu x := rfl
      rw [hg, hderiv_val, hw_val, hcu, hc_val, hu_val, hwg, hfe_val]
      have hc_ne : w11Rep (net.vel e) (Set.projIcc 0 1 zero_le_one x) ≠ 0 :=
        (vel_w11Rep_pos net e _).ne'
      field_simp
    have hend : evalOneL (w11Mul cu (W e)) - evalZeroL (w11Mul cu (W e)) =
        (net.velOne e * evalOneL (edgeW11 net f e)) * γ (net.head e) -
          (net.velZero e * evalZeroL (edgeW11 net f e)) * evalZeroL (W e) := by
      dsimp only [cu]
      rw [evalOneL_w11Mul, evalOneL_w11Mul, evalOneL_vel, hW_one e,
        evalZeroL_w11Mul, evalZeroL_w11Mul, evalZeroL_vel]
    linarith
  simp_rw [hibp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hbuf_bc := satisfiesBufferBC_edgeW11 net f
  have hunbuf_bc := satisfiesUnbufBC_edgeW11 net f
  have hsplit_V : ∀ g : V → ℝ,
      (∑ v : V, g v) = (∑ v : net.Buf, g v.1) + ∑ v : net.Unbuf, g v.1 := by
    intro g
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ net.buffered)) (by simp) g,
      ← Finset.sum_subtype (Finset.univ.filter (· ∉ net.buffered)) (by simp) g,
      Finset.sum_filter_add_sum_filter_not]
  have hhead_nonneg : ∀ e : net.Edge, 0 ≤ net.velZero e * evalZeroL (edgeW11 net f e) := by
    intro e
    refine mul_nonneg (net.velZero_pos e).le ?_
    rw [evalZeroL_apply]
    refine nonneg_w11Rep_of_value_nonneg ?_ _
    rw [value_edgeW11]
    exact hf.1 e
  have htail_sum :
      (∑ e : net.Edge, (net.velOne e * evalOneL (edgeW11 net f e)) * γ (net.head e)) =
      (∑ v : net.Buf, ∑ e : net.Edge,
        net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (edgeW11 net f e)) *
          γ (net.head e)) +
      ∑ v : net.Unbuf, ∑ e : net.Edge,
        net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (edgeW11 net f e)) *
          γ (net.head e) := by
    have heach : ∀ e : net.Edge,
        (net.velOne e * evalOneL (edgeW11 net f e)) * γ (net.head e) =
        ∑ v : V, net.outgoingIncidence v e *
          (net.velOne e * evalOneL (edgeW11 net f e)) * γ (net.head e) := fun e ↦ by
      have h1 : (∑ v : V, net.outgoingIncidence v e) = 1 := by
        simpa [tsum_fintype] using net.tsum_outgoingIncidence_eq_one e
      simp_rw [mul_assoc, ← Finset.sum_mul, h1, one_mul]
    simp_rw [heach]
    rw [Finset.sum_comm, hsplit_V]
  have hbuf_tail_le :
      (∑ v : net.Buf, ∑ e : net.Edge,
        net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (edgeW11 net f e)) *
          γ (net.head e)) ≤
      ∑ v : net.Buf, net.rate v * (f : StateSpace net).ofLp.2 v := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    calc (∑ e : net.Edge,
          net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (edgeW11 net f e)) *
            γ (net.head e))
        = ∑ e : net.Edge,
            net.weight v.1 e * (net.rate v * (f : StateSpace net).ofLp.2 v) * γ (net.head e) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [hbuf_bc v e]
      _ ≤ ∑ e : net.Edge,
            net.weight v.1 e * (net.rate v * (f : StateSpace net).ofLp.2 v) * 1 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hγ_bounds (net.head e)).2
            (mul_nonneg (net.weight_nonneg v.1 e)
              (mul_nonneg (net.rate_pos v).le (hf.2 v)))
      _ = net.rate v * (f : StateSpace net).ofLp.2 v := by
          simp_rw [mul_one, ← Finset.sum_mul]
          have hw1 : (∑ e : net.Edge, net.weight v.1 e) = 1 := by
            simpa [tsum_fintype] using net.tsum_weight_eq_one v.1
          rw [hw1, one_mul]
  have hunbuf_tail_le :
      (∑ v : net.Unbuf, ∑ e : net.Edge,
        net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (edgeW11 net f e)) *
          γ (net.head e)) ≤
      ∑ k : net.Edge, (net.velZero k * evalZeroL (edgeW11 net f k)) * evalZeroL (W k) := by
    have hhead_split :
        (∑ k : net.Edge, (net.velZero k * evalZeroL (edgeW11 net f k)) * evalZeroL (W k)) =
        (∑ v : net.Buf, ∑ k : net.Edge,
          net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (edgeW11 net f k)) *
            evalZeroL (W k)) +
        ∑ v : net.Unbuf, ∑ k : net.Edge,
          net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (edgeW11 net f k)) *
            evalZeroL (W k) := by
      have heach : ∀ k : net.Edge,
          (net.velZero k * evalZeroL (edgeW11 net f k)) * evalZeroL (W k) =
          ∑ v : V, net.incomingIncidence v k *
            (net.velZero k * evalZeroL (edgeW11 net f k)) * evalZeroL (W k) := fun k ↦ by
        have h1 : (∑ v : V, net.incomingIncidence v k) = 1 := by
          simpa [tsum_fintype] using net.tsum_incomingIncidence_eq_one k
        simp_rw [mul_assoc, ← Finset.sum_mul, h1, one_mul]
      simp_rw [heach]
      rw [Finset.sum_comm, hsplit_V]
    have hbuf_in_nn : 0 ≤ ∑ v : net.Buf, ∑ k : net.Edge,
        net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (edgeW11 net f k)) *
          evalZeroL (W k) :=
      Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (mul_nonneg (net.incomingIncidence_nonneg v.1 k) (hhead_nonneg k))
          (by linarith [(hW_bounds k ⟨0, Set.left_mem_Icc.2 zero_le_one⟩).1,
            evalZeroL_apply (W k)])
    rw [hhead_split]
    refine le_add_of_nonneg_of_le hbuf_in_nn (Finset.sum_le_sum fun v _ ↦ ?_)
    have hlhs_v :
        (∑ e : net.Edge,
          net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (edgeW11 net f e)) *
            γ (net.head e)) =
        (∑ e : net.Edge, net.weight v.1 e * γ (net.head e)) *
          ∑ k : net.Edge, net.incomingIncidence v.1 k *
            (net.velZero k * evalZeroL (edgeW11 net f k)) := by
      have h1 : (∑ e : net.Edge,
            net.outgoingIncidence v.1 e * (net.velOne e * evalOneL (edgeW11 net f e)) *
              γ (net.head e)) =
          ∑ e : net.Edge, (net.weight v.1 e * γ (net.head e)) *
            ∑ k : net.Edge, net.incomingIncidence v.1 k *
              (net.velZero k * evalZeroL (edgeW11 net f k)) := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [hunbuf_bc v e, tsum_fintype]
        ring
      rw [h1, ← Finset.sum_mul]
    have hrhs_v :
        (∑ e : net.Edge, net.weight v.1 e * γ (net.head e)) *
          (∑ k : net.Edge, net.incomingIncidence v.1 k *
            (net.velZero k * evalZeroL (edgeW11 net f k))) ≤
        ∑ k : net.Edge,
          net.incomingIncidence v.1 k * (net.velZero k * evalZeroL (edgeW11 net f k)) *
            evalZeroL (W k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : v.1 = net.head k
      · have hinc : net.incomingIncidence v.1 k = 1 := net.incomingIncidence_of_eq hk
        have hW0_ge : ∑ e : net.Edge, net.weight v.1 e * γ (net.head e) ≤ evalZeroL (W k) := by
          have h1 : γ (net.head k) * (1 - δ / 2) ≤ evalZeroL (W k) :=
            (mul_le_mul_of_nonneg_left hexp_ge (by linarith [(hγ_bounds (net.head k)).1])).trans
              (hW_zero k)
          have h2 : γ v.1 - δ / 2 ≤ γ v.1 * (1 - δ / 2) := by
            nlinarith [(hγ_bounds v.1).2]
          have hunbuf_v := hγ_unbuf v
          rw [tsum_fintype] at hunbuf_v
          rw [← hk] at h1
          linarith
        rw [hinc, one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left hW0_ge (hhead_nonneg k)
      · have hinc : net.incomingIncidence v.1 k = 0 := net.incomingIncidence_of_ne hk
        simp [hinc]
    linarith
  have hbuf_decay :
      (∑ v : net.Buf, 2 * (-rateBuf net f v)) +
        ∑ v : net.Buf, net.rate v * (f : StateSpace net).ofLp.2 v ≤
      -(kMin / 2) * ∑ v : net.Buf, 2 * (f : StateSpace net).ofLp.2 v := by
    have h1 : (∑ v : net.Buf, 2 * (-rateBuf net f v)) +
        ∑ v : net.Buf, net.rate v * (f : StateSpace net).ofLp.2 v =
        -∑ v : net.Buf, net.rate v * (f : StateSpace net).ofLp.2 v := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [rateBuf_apply]
      ring
    have h2 : (∑ v : net.Buf, (kMin / 2) * (2 * (f : StateSpace net).ofLp.2 v)) ≤
        ∑ v : net.Buf, net.rate v * (f : StateSpace net).ofLp.2 v := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hrv := hkMin_le v
      have hbv : (0 : ℝ) ≤ (f : StateSpace net).ofLp.2 v := hf.2 v
      nlinarith
    rw [h1, Finset.mul_sum]
    have h3 : (∑ v : net.Buf, -(kMin / 2) * (2 * (f : StateSpace net).ofLp.2 v)) =
        -∑ v : net.Buf, (kMin / 2) * (2 * (f : StateSpace net).ofLp.2 v) := by
      simp_rw [neg_mul]
      rw [Finset.sum_neg_distrib]
    rw [h3]
    exact neg_le_neg h2
  have hα_edge : α₀ * (∑ e : net.Edge, ∫ x in Ioo (0 : ℝ) 1,
      ((f : StateSpace net).ofLp.1 e : ℝ → ℝ) x *
        w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)) ≤
      α * (∑ e : net.Edge, ∫ x in Ioo (0 : ℝ) 1,
        ((f : StateSpace net).ofLp.1 e : ℝ → ℝ) x *
          w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)) := by
    refine mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun e _ ↦ ?_)
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_nonneg_of_edgeFuncSpace_nonneg (hf.1 e)] with x hx
    exact mul_nonneg hx (hW_bounds e _).1.le
  have hα_buf : α₀ * (∑ v : net.Buf, 2 * (f : StateSpace net).ofLp.2 v) ≤
      (kMin / 2) * (∑ v : net.Buf, 2 * (f : StateSpace net).ofLp.2 v) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Finset.sum_nonneg fun v _ ↦ mul_nonneg (by norm_num) (hf.2 v))
  have hbuf_neg : (2 * ∑ v : net.Buf, (-rateBuf net f) v) =
      ∑ v : net.Buf, 2 * (-rateBuf net f v) := Finset.mul_sum _ _ _
  rw [hbuf_neg]
  have hdist : -α₀ * ((∑ e : net.Edge, ∫ x in Ioo (0 : ℝ) 1,
        ((f : StateSpace net).ofLp.1 e : ℝ → ℝ) x *
          w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)) +
        2 * ∑ v : net.Buf, (f : StateSpace net).ofLp.2 v) =
      -(α₀ * ∑ e : net.Edge, ∫ x in Ioo (0 : ℝ) 1,
        ((f : StateSpace net).ofLp.1 e : ℝ → ℝ) x *
          w11Rep (W e) (Set.projIcc 0 1 zero_le_one x)) +
        -(α₀ * ∑ v : net.Buf, 2 * (f : StateSpace net).ofLp.2 v) := by
    rw [Finset.mul_sum]
    ring
  linarith

/-- **Exponential decay of the unperturbed semigroup `S₀(t)` on finite strongly connected
networks**: when `V` is finite and `net.graph.IsStronglyConnected`, there exist `C ≥ 1` and
`α₀ > 0` such that `‖(unperturbedSemigroup net).realOperator t‖ ≤ C * Real.exp (-α₀ * t)` for all
`t ≥ 0`. -/
theorem exists_exp_decay_unperturbedSemigroup_of_finite [Finite V]
    (hconn : net.graph.IsStronglyConnected) :
    ∃ (C α₀ : ℝ), 1 ≤ C ∧ 0 < α₀ ∧
      ∀ t : ℝ, 0 ≤ t →
        ‖(unperturbedSemigroup net).toStronglyContinuousSemigroup.realOperator t‖ ≤
          C * Real.exp (-α₀ * t) := by
  obtain ⟨L, α₀, hα₀_pos, hL_equiv, hL_diss⟩ :=
    exists_lyapunovFunctional_dissipative net hconn
  obtain ⟨S₀, hS₀_def⟩ :
      ∃ S₀ : StronglyContinuousSemigroup (StateSpace net),
        S₀ = (unperturbedSemigroup net).toStronglyContinuousSemigroup := ⟨_, rfl⟩
  have hS₀_gen : S₀.generator = unperturbedGenerator net :=
    hS₀_def ▸ unperturbedSemigroup_generator net
  have hS₀_pos : IsPositiveSemigroup S₀ :=
    hS₀_def ▸ isPositiveSemigroup_unperturbedSemigroup net
  have hgen_apply : ∀ (u : StateSpace net) (hu1 : u ∈ S₀.generator.domain)
      (hu2 : u ∈ (unperturbedGenerator net).domain),
      S₀.generator ⟨u, hu1⟩ = unperturbedGenerator net ⟨u, hu2⟩ := by
    rw [hS₀_gen]; intro _ _ _; rfl
  have hL_decay_dom : ∀ (f : flowDomain net) (t : ℝ),
      0 ≤ (f : StateSpace net) → 0 ≤ t →
      L (S₀.realOperator t f) ≤ Real.exp (-α₀ * t) * L (f : StateSpace net) := by
    intro f t hf ht
    let φ : ℝ → ℝ := fun s ↦ Real.exp (α₀ * s) * L (S₀.realOperator s f)
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (L.continuous.comp (S₀.continuous_realOperator_apply f))).continuousOn
    have hφ_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivAt φ
        (Real.exp (α₀ * s) *
          (α₀ * L (S₀.realOperator s f) +
            L (S₀.realOperator s (unperturbedGenerator net f)))) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hfS : (f : StateSpace net) ∈ S₀.domain := by
        rw [← S₀.generator_domain, hS₀_gen]; exact f.2
      have horb := (S₀.realOperator_hasDerivWithinAt_Ici ⟨f, hfS⟩ hs.1.le).hasDerivAt
        (Ici_mem_nhds hs.1)
      have horb' : HasDerivAt (fun u : ℝ ↦ S₀.realOperator u f)
          (S₀.realOperator s (unperturbedGenerator net f)) s := by
        rw [S₀.realOperator_generator_map ⟨f, hfS⟩, hgen_apply (f : StateSpace net) _ f.2] at horb
        exact horb
      have hL_orb : HasDerivAt (fun u : ℝ ↦ L (S₀.realOperator u f))
          (L (S₀.realOperator s (unperturbedGenerator net f))) s :=
        L.hasFDerivAt.comp_hasDerivAt s horb'
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (α₀ * u)) (Real.exp (α₀ * s) * α₀) s := by
        have hlin : HasDerivAt (fun u : ℝ ↦ α₀ * u) α₀ s := by
          simpa using (hasDerivAt_id s).const_mul α₀
        exact (Real.hasDerivAt_exp (α₀ * s)).comp s hlin
      change HasDerivAt (fun u : ℝ ↦ Real.exp (α₀ * u) * L (S₀.realOperator u f)) _ s
      exact (hexp.mul hL_orb).congr_deriv (by ring)
    have hφ_anti : AntitoneOn φ (Icc 0 t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hφ_cont
        (fun s hs ↦ (hφ_deriv s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
      rw [(hφ_deriv s hs).deriv]
      rw [interior_Icc] at hs
      have hfS : (f : StateSpace net) ∈ S₀.domain := by
        rw [← S₀.generator_domain, hS₀_gen]; exact f.2
      have hsf_mem : S₀.realOperator s f ∈ flowDomain net := by
        change S₀.realOperator s f ∈ (unperturbedGenerator net).domain
        rw [← hS₀_gen, S₀.generator_domain]
        exact S₀.realOperator_mem_domain hfS
      have hsf_nn : 0 ≤ S₀.realOperator s f := by
        rw [S₀.realOperator_def]
        exact hS₀_pos s.toNNReal hf
      have hcomm : S₀.realOperator s (unperturbedGenerator net f) =
          unperturbedGenerator net ⟨S₀.realOperator s f, hsf_mem⟩ := by
        have h1 := S₀.realOperator_generator_map (s := s) ⟨f, hfS⟩
        rw [hgen_apply (f : StateSpace net) _ f.2, hgen_apply (S₀.realOperator s f) _ hsf_mem] at h1
        exact h1.symm
      rw [hcomm]
      have hdiss := hL_diss ⟨S₀.realOperator s f, hsf_mem⟩ hsf_nn
      dsimp only at hdiss
      rw [neg_mul] at hdiss
      have hsum_nonpos :
          α₀ * L (S₀.realOperator s f) +
            L (unperturbedGenerator net ⟨S₀.realOperator s f, hsf_mem⟩) ≤ 0 :=
        (add_le_add_right hdiss (α₀ * L (S₀.realOperator s f))).trans_eq (add_neg_cancel _)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum_nonpos
    have h0t := hφ_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    dsimp only [φ] at h0t
    rw [mul_zero, Real.exp_zero, one_mul, S₀.realOperator_zero_apply] at h0t
    have hmul := mul_le_mul_of_nonneg_left h0t (Real.exp_pos (-α₀ * t)).le
    rw [← mul_assoc, ← Real.exp_add, show -α₀ * t + α₀ * t = 0 by ring, Real.exp_zero, one_mul]
      at hmul
    exact hmul
  have hS₀_gb : S₀.HasGrowthBound 0 1 :=
    S₀.hasGrowthBound_of_bound le_rfl fun t _ ↦ by
      rw [zero_mul, Real.exp_zero, mul_one, hS₀_def]
      exact (unperturbedSemigroup net).contracting_real t
  have hL_decay_pos : ∀ (x : StateSpace net) (t : ℝ),
      0 ≤ x → 0 ≤ t → L (S₀.realOperator t x) ≤ Real.exp (-α₀ * t) * L x := by
    intro x t hx ht
    let xn : ℕ → StateSpace net :=
      fun n ↦ ((n + 1 : ℝ)) • S₀.resolvent hS₀_gb (n + 1 : ℝ) (by positivity) x
    have hxn_dom : ∀ n : ℕ, xn n ∈ flowDomain net := fun n ↦ by
      change xn n ∈ (unperturbedGenerator net).domain
      rw [← hS₀_gen, S₀.generator_domain]
      exact S₀.domain.smul_mem _ (S₀.resolvent_mem_domain hS₀_gb _ _ x)
    have hxn_nn : ∀ n : ℕ, 0 ≤ xn n := fun n ↦ by
      refine smul_nonneg (by positivity) ?_
      rw [← S₀.generator_resolvent_eq hS₀_gb (by positivity : (0 : ℝ) < n + 1)]
      exact hS₀_pos.isPositiveOperator_generator_resolvent hS₀_gb
        (by positivity : (0 : ℝ) < n + 1) hx
    have hxn_lim : Tendsto xn atTop (𝓝 x) := strong_approx_by_resolvent net S₀ hS₀_gb x
    have h1 : Tendsto (fun n : ℕ ↦ L (S₀.realOperator t (xn n))) atTop
        (𝓝 (L (S₀.realOperator t x))) :=
      (L.continuous.comp (S₀.realOperator t).continuous).tendsto x |>.comp hxn_lim
    have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-α₀ * t) * L (xn n)) atTop
        (𝓝 (Real.exp (-α₀ * t) * L x)) :=
      (continuous_const.mul L.continuous).tendsto x |>.comp hxn_lim
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun n ↦ hL_decay_dom ⟨xn n, hxn_dom n⟩ t (hxn_nn n) ht)
  refine ⟨8, α₀, by norm_num, hα₀_pos, fun t ht ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have habs_le : |S₀.realOperator t x| ≤ S₀.realOperator t |x| :=
    sup_le ((hS₀_pos.realOperator t).monotone (le_abs_self x))
      (map_neg (S₀.realOperator t) x ▸ (hS₀_pos.realOperator t).monotone (neg_le_abs x))
  have hL_mono : L |S₀.realOperator t x| ≤ L (S₀.realOperator t |x|) := by
    have hdiff_nn : 0 ≤ S₀.realOperator t |x| - |S₀.realOperator t x| := sub_nonneg.mpr habs_le
    have hnn : 0 ≤ L (S₀.realOperator t |x| - |S₀.realOperator t x|) :=
      le_trans (by positivity) (hL_equiv _ hdiff_nn).1
    rw [map_sub] at hnn
    linarith
  have h1 := (hL_equiv |S₀.realOperator t x| (abs_nonneg _)).1
  have h2 := hL_decay_pos |x| t (abs_nonneg x) ht
  have h3 := (hL_equiv |x| (abs_nonneg x)).2
  rw [norm_abs_eq_norm] at h1 h3
  rw [← hS₀_def]
  change ‖S₀.realOperator t x‖ ≤ 8 * Real.exp (-α₀ * t) * ‖x‖
  nlinarith [Real.exp_pos (-α₀ * t)]

end FiniteDecay

end Papers.arxiv_2404_14090

end
