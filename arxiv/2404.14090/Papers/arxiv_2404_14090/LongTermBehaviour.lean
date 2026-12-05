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

public import Papers.arxiv_2404_14090.ErgodicSemigroup
public import Papers.arxiv_2404_14090.WellPosedness

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Long-Term Behaviour and Strong Convergence of Buffered Network Flows

This module formalizes the spectral correspondence, equilibrium fixed space, semigroup
irreducibility, and strong convergence to equilibrium for buffered network flows in Lean with
standard axioms, covering Section 5 (`\label{section:long-term-behaviour-of-the-flow}`) of
Alexander Dobrick and Florian G. Martin,
*Well-posedness and long-term behaviour of buffered flows in infinite networks*
(`arXiv:2404.14090`):

1. **Characteristic equation (`Lemma 5.3`)**:
   - Unconditional injective linear embedding `ker_flowGenerator_to_fix_adjOp` mapping
     `f ∈ ker A` to `headFlux net f ∈ fix 𝔹`, establishing `0 ∈ σ_p(A) → 1 ∈ σ_p(𝔹)`
     (`eigenvector_adjOp_of_ker_flowGenerator`) and `finrank (ker A) ≤ finrank (fix 𝔹)`
     (`finrank_ker_flowGenerator_le_finrank_fix_adjOp`).
   - Explicit steady-state lift `steadyStateOfAdjFix` and equivalence
     `hasZeroEigenvalue_flowGenerator_iff_hasOneEigenvalue_adjOp` under a uniform positive lower
     bound `∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v` (automatic when `[Finite net.Buf]`,
     `hasZeroEigenvalue_flowGenerator_iff_hasOneEigenvalue_adjOp_of_finite_buffered`).
   - Counterexample `not_hasZeroEigenvalue_flowGenerator_recurrentRay_decayRate` on
     `recurrentRayBufferedNetwork (fun n ↦ (1 / 3 : ℝ) ^ n)` showing that when `B` is infinite and
     `inf_{v ∈ B} k_v = 0`, `1 ∈ σ_p(𝔹)` can hold while `ker A = ⊥` (`0 ∉ σ_p(A)`).
2. **One-dimensional fixed space and semigroup irreducibility (`Proposition 5.4`,
   `Proposition 5.5`)**:
   - `exists_quasiInterior_fixedPoint_flowSemigroup`: on a strongly connected network with
     `1 ∈ σ_p(𝔹)` and `inf_{v ∈ B} k_v > 0`, `ker A` is one-dimensional and spanned by a
     unit-norm quasi-interior fixed point `fStar` of `flowSemigroup net`.
   - `isIrreducibleSemigroup_flowSemigroup`: `(flowSemigroup net).toStronglyContinuousSemigroup`
     is irreducible on `StateSpace net`.
3. **Strong convergence to equilibrium (`Theorem 5.2`, `Lemma 5.7` instantiation)**:
   - Explicit buffer atom `atomState net` and evaluation functional `atomDual net` giving rank-one
     order domination `atomDual net x • atomState net ≤ x` on the positive cone of
     `StateSpace net`, together with `exists_compactOperator_le_flowSemigroup`.
   - `hasOneEigenvalue_adjOp_of_tendsto_strong_flowSemigroup` (`(i) → (ii)`),
     `tendsto_strong_flowSemigroup_of_hasOneEigenvalue_adjOp` (`(ii) → (i)`), and the full
     equivalence `tendsto_strong_flowSemigroup_iff_hasOneEigenvalue_adjOp` (plus its
     `[Finite net.Buf]` specialization).

## Main declarations

- `Papers.«arxiv-2404.14090».ker_flowGenerator_to_fix_adjOp`,
  `Papers.«arxiv-2404.14090».ker_flowGenerator_to_fix_adjOp_injective`,
  `Papers.«arxiv-2404.14090».eigenvector_adjOp_of_ker_flowGenerator`,
  `Papers.«arxiv-2404.14090».finrank_ker_flowGenerator_le_finrank_fix_adjOp`,
  `Papers.«arxiv-2404.14090».steadyStateOfAdjFix`,
  `Papers.«arxiv-2404.14090».hasZeroEigenvalue_flowGenerator_iff_hasOneEigenvalue_adjOp`,
  `Papers.«arxiv-2404.14090».not_hasZeroEigenvalue_flowGenerator_recurrentRay_decayRate`
- `Papers.«arxiv-2404.14090».isQuasiInteriorPoint_stateSpace_of_pos`,
  `Papers.«arxiv-2404.14090».exists_quasiInterior_fixedPoint_flowSemigroup`,
  `Papers.«arxiv-2404.14090».isIrreducibleSemigroup_flowSemigroup`
- `Papers.«arxiv-2404.14090».atomState`, `Papers.«arxiv-2404.14090».atomDual`,
  `Papers.«arxiv-2404.14090».exists_compactOperator_le_flowSemigroup`,
  `Papers.«arxiv-2404.14090».hasOneEigenvalue_adjOp_of_tendsto_strong_flowSemigroup`,
  `Papers.«arxiv-2404.14090».tendsto_strong_flowSemigroup_of_hasOneEigenvalue_adjOp`,
  `Papers.«arxiv-2404.14090».tendsto_strong_flowSemigroup_iff_hasOneEigenvalue_adjOp`

## Source correspondence

- Section 5 (`\label{section:long-term-behaviour-of-the-flow}`, `arXiv:2404.14090`):
  - Lemma 5.3 (`\label{lemma:characteristic-equation}`, lines 742–756):
    `ker_flowGenerator_to_fix_adjOp`, `ker_flowGenerator_to_fix_adjOp_injective`,
    `eigenvector_adjOp_of_ker_flowGenerator`, `finrank_ker_flowGenerator_le_finrank_fix_adjOp`,
    `steadyStateOfAdjFix`, `hasZeroEigenvalue_flowGenerator_iff_hasOneEigenvalue_adjOp`,
    `not_hasZeroEigenvalue_flowGenerator_recurrentRay_decayRate`.
  - Proposition 5.4 (`\label{proposition:fixed-space-of-flow}`, lines 760–772):
    `exists_quasiInterior_fixedPoint_flowSemigroup`.
  - Proposition 5.5 (`\label{proposition:irreducibility-of-flow}`, lines 776–804):
    `isIrreducibleSemigroup_flowSemigroup`.
  - Theorem 5.2 (`\label{theorem:strong-convergence-of-the-flow}`, lines 728–734, 818–824):
    `atomState`, `atomDual`, `exists_compactOperator_le_flowSemigroup`,
    `hasOneEigenvalue_adjOp_of_tendsto_strong_flowSemigroup`,
    `tendsto_strong_flowSemigroup_of_hasOneEigenvalue_adjOp`,
    `tendsto_strong_flowSemigroup_iff_hasOneEigenvalue_adjOp`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open scoped Papers.arxiv_2404_14090

namespace Papers.arxiv_2404_14090

open TauCeti.Semigroups

private lemma lp_zero_apply' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (i : ι) : (0 : lp E p) i = 0 := rfl

private lemma lp_add_apply' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x y : lp E p) (i : ι) : (x + y) i = x i + y i := rfl

private lemma lp_sub_apply' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x y : lp E p) (i : ι) : (x - y) i = x i - y i := rfl

private lemma lp_smul_apply' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {p : ℝ≥0∞} (c : ℝ) (x : lp E p) (i : ι) :
    (c • x) i = c • (x i) := rfl

private lemma summable_norm_lp_one' {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 1) :
    Summable (fun i : ι ↦ ‖x i‖) := by
  simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).summable

private lemma norm_lp_one_eq_tsum' {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 1) :
    ‖x‖ = ∑' i : ι, ‖x i‖ := by
  simpa using (lp.hasSum_norm (by simp : 0 < (1 : ℝ≥0∞).toReal) x).tsum_eq.symm

/-! ### Section 1: Characteristic Equation (`Lemma 5.3`) -/

section CharacteristicEquation

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- If `f : flowDomain net` belongs to `ker (flowGenerator net)`, then `c_e u_e` has vanishing weak
derivative on every edge `e`, so `headFlux net f = tailFlux net f`,
`b_v = k_v⁻¹ (inflowOpB (headFlux net f) v)`, and `net.adjOp (headFlux net f) = headFlux net f`. -/
theorem ker_flowGenerator_identities {f : flowDomain net} (hf : flowGenerator net f = 0) :
    (∀ e : net.Edge,
      w11Mul (net.vel e) (edgeW11 net f e) = TauCeti.W1p.const (headFlux net f e)) ∧
    tailFlux net f = headFlux net f ∧
    (∀ v : net.Buf,
      (f : StateSpace net).ofLp.2 v = (net.rate v)⁻¹ * net.inflowOpB (headFlux net f) v) ∧
    net.adjOp (headFlux net f) = headFlux net f := by
  have hf_edge : edgeDerivL1 net f = 0 := by
    have h1 := congrArg (fun x : StateSpace net ↦ x.ofLp.1) hf
    rw [flowGenerator_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero] at h1
    exact h1
  have hf_buf : -rateBuf net f + net.inflowOpB (headFlux net f) = 0 := by
    have h2 := congrArg (fun x : StateSpace net ↦ x.ofLp.2) hf
    rw [flowGenerator_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero] at h2
    exact h2
  have hprod : ∀ e : net.Edge,
      w11Mul (net.vel e) (edgeW11 net f e) = TauCeti.W1p.const (headFlux net f e) := by
    intro e
    have hgrad : TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e)) = 0 := by
      have he := congrArg (fun x : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 ↦ x e) hf_edge
      rwa [edgeDerivL1_apply, lp_zero_apply'] at he
    apply w11Rep_injective
    ext x
    have hftc_x := integral_gradient_eq_w11Rep_sub (w11Mul (net.vel e) (edgeW11 net f e))
      ⟨0, left_mem_Icc.2 zero_le_one⟩ x
    have h0 : ∫ r in (0 : ℝ)..x.val,
        (TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e)) : ℝ → ℝ) r = 0 := by
      rw [intervalIntegral.integral_of_le x.2.1, integral_Ioc_eq_integral_Ioo]
      have hgrad_ae :
          (TauCeti.W1p.gradient (w11Mul (net.vel e) (edgeW11 net f e)) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo (0 : ℝ) x.val)] 0 := by
        rw [hgrad]
        have hmu : volume.restrict (Ioo (0 : ℝ) x.val) ≤ volume.restrict (Ioo (0 : ℝ) 1) :=
          Measure.restrict_mono (Set.Ioo_subset_Ioo_right x.2.2) le_rfl
        exact MeasureTheory.QuasiMeasurePreserving.ae
          ⟨measurable_id.aemeasurable,
            by simpa [Measure.map_id] using Measure.absolutelyContinuous_of_le hmu⟩
          (Lp.coeFn_zero ℝ 1 (volume.restrict (Ioo (0 : ℝ) 1)))
      rw [integral_congr_ae hgrad_ae]
      simp
    rw [h0] at hftc_x
    have hrep_x : w11Rep (w11Mul (net.vel e) (edgeW11 net f e)) x =
        w11Rep (w11Mul (net.vel e) (edgeW11 net f e)) ⟨0, left_mem_Icc.2 zero_le_one⟩ :=
      sub_eq_zero.mp hftc_x.symm
    rw [hrep_x, ← evalZeroL_apply, evalZeroL_w11Mul, evalZeroL_vel, headFlux_apply,
      w11Rep_def, TauCeti.W1p.intervalRepresentativeL_const]
    rfl
  have htail : tailFlux net f = headFlux net f := by
    ext e
    rw [tailFlux_apply, ← evalOneL_vel, ← evalOneL_w11Mul, hprod e,
      evalOneL_apply, w11Rep_def, TauCeti.W1p.intervalRepresentativeL_const]
    rfl
  have hbuf : ∀ v : net.Buf,
      (f : StateSpace net).ofLp.2 v = (net.rate v)⁻¹ * net.inflowOpB (headFlux net f) v := by
    intro v
    have hv := congrArg (fun x : net.BufL1 ↦ x v) hf_buf
    rw [lp_add_apply', lp.coeFn_neg, Pi.neg_apply, rateBuf_apply, lp_zero_apply',
      neg_add_eq_zero] at hv
    have hpos : net.rate v ≠ 0 := (net.rate_pos v).ne'
    calc (f : StateSpace net).ofLp.2 v
        = (net.rate v)⁻¹ * (net.rate v * (f : StateSpace net).ofLp.2 v) := by
            rw [inv_mul_cancel_left₀ hpos]
      _ = (net.rate v)⁻¹ * net.inflowOpB (headFlux net f) v := by rw [hv]
  have hrate : rateBuf net f = net.inflowOpB (headFlux net f) := by
    ext v
    rw [rateBuf_apply, hbuf v, mul_inv_cancel_left₀ (net.rate_pos v).ne']
  have hadj : net.adjOp (headFlux net f) = headFlux net f := by
    rw [net.adjOp_eq_add_comp, add_apply, ContinuousLinearMap.comp_apply,
      ← hrate, ← tailFlux_eq net f, htail]
  exact ⟨hprod, htail, hbuf, hadj⟩

/-- The fixed-point submodule `ker (𝔹 - id) ⊆ ℓ¹(E)` of the transposed weighted adjacency operator.
-/
abbrev fixAdjOpSubmodule : Submodule ℝ net.EdgeL1 :=
  LinearMap.ker ((net.adjOp - ContinuousLinearMap.id ℝ net.EdgeL1 :
    net.EdgeL1 →L[ℝ] net.EdgeL1) : net.EdgeL1 →ₗ[ℝ] net.EdgeL1)

/-- Canonical linear map from `ker (flowGenerator net)` into the fixed space
`fixAdjOpSubmodule net` of `𝔹` on `ℓ¹(E)`, sending `f ↦ headFlux net f`. -/
def ker_flowGenerator_to_fix_adjOp :
    LinearMap.ker (flowGenerator net).toFun →ₗ[ℝ] fixAdjOpSubmodule net where
  toFun f :=
    let fd : flowDomain net := ⟨(f.1 : StateSpace net), f.1.2⟩
    ⟨headFlux net fd, by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
        ContinuousLinearMap.id_apply, sub_eq_zero]
      exact (ker_flowGenerator_identities net (LinearMap.mem_ker.mp f.2)).2.2.2⟩
  map_add' f g := by
    let fd : flowDomain net := ⟨(f.1 : StateSpace net), f.1.2⟩
    let gd : flowDomain net := ⟨(g.1 : StateSpace net), g.1.2⟩
    ext e
    change headFlux net (fd + gd) e = headFlux net fd e + headFlux net gd e
    rw [(headFlux net).map_add fd gd, lp_add_apply']
  map_smul' c f := by
    let fd : flowDomain net := ⟨(f.1 : StateSpace net), f.1.2⟩
    ext e
    change headFlux net (c • fd) e = c * headFlux net fd e
    rw [(headFlux net).map_smul c fd, lp_smul_apply', smul_eq_mul]

/-- The characteristic flux map `ker_flowGenerator_to_fix_adjOp` is injective for every buffered
network `net`. -/
theorem ker_flowGenerator_to_fix_adjOp_injective :
    Function.Injective (ker_flowGenerator_to_fix_adjOp net) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨f, hfker⟩ hflux0
  let fd : flowDomain net := ⟨(f : StateSpace net), f.2⟩
  have hf0 : flowGenerator net fd = 0 := LinearMap.mem_ker.mp hfker
  have hh0 : headFlux net fd = 0 := congrArg Subtype.val hflux0
  obtain ⟨hprod, _, hbuf, _⟩ := ker_flowGenerator_identities net hf0
  have hfd_zero : (fd : StateSpace net) = 0 := by
    have hprod_eq : (fd : StateSpace net).ofLp = (0 : StateSpace net).ofLp := by
      refine Prod.ext ?_ ?_
      · refine Subtype.ext (funext fun e ↦ ?_)
        have hedge0 : edgeW11 net fd e = 0 := by
          apply w11Rep_injective
          ext x
          have hmul : w11Rep (net.vel e) x * w11Rep (edgeW11 net fd e) x = 0 := by
            simpa [hh0] using
              congrArg (fun g : C(Icc (0 : ℝ) 1, ℝ) ↦ g x) (congrArg w11Rep (hprod e))
          rw [map_zero, ContinuousMap.zero_apply]
          exact (mul_eq_zero.mp hmul).resolve_left (vel_w11Rep_pos net e x).ne'
        rw [← value_edgeW11 net fd e, hedge0, ← TauCeti.W1p.valueL_apply, map_zero,
          WithLp.ofLp_zero, Prod.fst_zero, lp_zero_apply']
      · ext v
        rw [hbuf v, hh0, map_zero, lp_zero_apply', mul_zero, WithLp.ofLp_zero, Prod.snd_zero,
          lp_zero_apply']
    exact congrArg (WithLp.toLp 1) hprod_eq
  exact Subtype.ext (Subtype.ext hfd_zero)

/-- Forward direction of Lemma 5.3: if `0 ∈ σ_p(A)` (there exists `0 ≠ f ∈ D(A)` with `A f = 0`),
then `headFlux net f` is a nonzero fixed point of `𝔹`, so `1 ∈ σ_p(𝔹)`. -/
theorem eigenvector_adjOp_of_ker_flowGenerator {f : flowDomain net}
    (hf : flowGenerator net f = 0) (hfne : f ≠ 0) :
    headFlux net f ≠ 0 ∧ net.adjOp (headFlux net f) = headFlux net f := by
  refine ⟨fun hh0 ↦ hfne ?_, (ker_flowGenerator_identities net hf).2.2.2⟩
  have h1 : ker_flowGenerator_to_fix_adjOp net ⟨f, LinearMap.mem_ker.mpr hf⟩ = 0 :=
    Subtype.ext hh0
  have h2 := ker_flowGenerator_to_fix_adjOp_injective net
    (h1.trans (map_zero (ker_flowGenerator_to_fix_adjOp net)).symm)
  exact congrArg Subtype.val h2

/-- Dimension inequality of Lemma 5.3: `finrank (ker A) ≤ finrank (fix 𝔹)` holds whenever
`fix 𝔹` is finite-dimensional. -/
theorem finrank_ker_flowGenerator_le_finrank_fix_adjOp
    [Module.Finite ℝ (fixAdjOpSubmodule net)] :
    Module.finrank ℝ (LinearMap.ker (flowGenerator net).toFun) ≤
      Module.finrank ℝ (fixAdjOpSubmodule net) :=
  LinearMap.finrank_le_finrank_of_injective (ker_flowGenerator_to_fix_adjOp_injective net)

private lemma w11Mul_vel_w11Inv_vel (e : net.Edge) :
    w11Mul (net.vel e) (w11Inv (net.vel e) (vel_w11Rep_pos net e)) = TauCeti.W1p.const 1 := by
  apply w11Rep_injective
  ext x
  have hne := (vel_w11Rep_pos net e x).ne'
  simp

private lemma norm_w11Inv_vel_le (e : net.Edge) :
    ‖w11Inv (net.vel e) (vel_w11Rep_pos net e)‖ ≤
      edgeGraphEquivConst net * (net.cMin⁻¹ + 0) := by
  have h1 := norm_w11_le_edgeGraphEquivConst net e (w11Inv (net.vel e) (vel_w11Rep_pos net e))
  rw [w11Mul_vel_w11Inv_vel, TauCeti.W1p.gradient_const, norm_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (edgeGraphEquivConst_pos net).le)
  have hval_le : ‖TauCeti.W1p.value (w11Inv (net.vel e) (vel_w11Rep_pos net e))‖ ≤ net.cMin⁻¹ := by
    rw [L1.norm_eq_integral_norm]
    have hint : IntegrableOn (fun _ : ℝ ↦ net.cMin⁻¹) (Ioo (0 : ℝ) 1) volume :=
      integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)
    refine (integral_mono_ae
      ((Lp.memLp (TauCeti.W1p.value (w11Inv (net.vel e) (vel_w11Rep_pos net e)))).integrable
        le_rfl).norm
      hint ?_).trans_eq (by simp)
    filter_upwards [value_w11Inv_ae (net.vel e) (vel_w11Rep_pos net e),
      value_ae_eq_w11Rep (net.vel e), ae_restrict_mem measurableSet_Ioo] with x hinv hc hxmem
    change ‖(TauCeti.W1p.value (w11Inv (net.vel e) (vel_w11Rep_pos net e)) : ℝ → ℝ) x‖ ≤ net.cMin⁻¹
    rw [hinv, hc, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxmem),
      Real.norm_of_nonneg (inv_nonneg.mpr (vel_w11Rep_pos net e ⟨x, Ioo_subset_Icc_self hxmem⟩).le)]
    exact inv_anti₀ net.cMin_pos (by
      rw [w11Rep_def]; exact net.cMin_le_vel e ⟨x, Ioo_subset_Icc_self hxmem⟩)
  linarith

/-- Summability of the `W^{1,1}` norms of `w_e • c_e⁻¹` across all edges `e ∈ E`. -/
theorem summable_steadyState_edge (w : net.EdgeL1) :
    Summable (fun e : net.Edge ↦ ‖w e • w11Inv (net.vel e) (vel_w11Rep_pos net e)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun e ↦ ?_)
    ((summable_norm_lp_one' w).mul_right (edgeGraphEquivConst net * net.cMin⁻¹))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left
    ((norm_w11Inv_vel_le net e).trans_eq (by ring)) (norm_nonneg (w e))

/-- Summability of `(k_v⁻¹ (inflowOpB w v))_{v ∈ B}` when `inf_{v ∈ B} k_v ≥ kMin > 0`. -/
theorem summable_steadyState_buf {kMin : ℝ} (hkMin : 0 < kMin)
    (hrate : ∀ v : net.Buf, kMin ≤ net.rate v) (w : net.EdgeL1) :
    Summable (fun v : net.Buf ↦ ‖(net.rate v)⁻¹ * net.inflowOpB w v‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
    ((summable_norm_lp_one' (net.inflowOpB w)).mul_left kMin⁻¹)
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (net.rate_pos v).le)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hkMin (hrate v)) (norm_nonneg _)

/-- Explicit steady-state lift
`((w_e / c_e)_{e ∈ E}, (k_v⁻¹ ∑_e φ^+_{ve} w_e)_{v ∈ B}) ∈ flowDomain net` of a fixed vector
`w ∈ ℓ¹(E)` of `net.adjOp`, defined whenever `inf_{v ∈ B} k_v ≥ kMin > 0`. -/
def steadyStateOfAdjFix {kMin : ℝ} (hkMin : 0 < kMin)
    (hrate : ∀ v : net.Buf, kMin ≤ net.rate v) (w : net.EdgeL1) (hw : net.adjOp w = w) :
    flowDomain net :=
  let u : net.Edge → UnitIntervalW11 :=
    fun e ↦ w e • w11Inv (net.vel e) (vel_w11Rep_pos net e)
  let hu : Summable (fun e : net.Edge ↦ ‖u e‖) := summable_steadyState_edge net w
  let uLp : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 :=
    ⟨fun e ↦ TauCeti.W1p.value (u e), by
      change Memℓp (fun e ↦ TauCeti.W1p.value (u e)) 1
      rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun e ↦ ?_) hu
      simpa using TauCeti.W1p.norm_value_le (u e)⟩
  let bLp : net.BufL1 :=
    ⟨fun v ↦ (net.rate v)⁻¹ * net.inflowOpB w v, by
      change Memℓp (fun v ↦ (net.rate v)⁻¹ * net.inflowOpB w v) 1
      rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
      simpa using summable_steadyState_buf net hkMin hrate w⟩
  let f₀ : StateSpace net := WithLp.toLp 1 (uLp, bLp)
  have hf₀_mem : f₀ ∈ flowDomain net := by
    rw [mem_flowDomain_iff_exists_rateBuf net (u := u) (fun _ ↦ rfl) hu]
    refine ⟨net.inflowOpB w, fun v ↦ ?_, ?_⟩
    · change net.inflowOpB w v = net.rate v * ((net.rate v)⁻¹ * net.inflowOpB w v)
      rw [mul_inv_cancel_left₀ (net.rate_pos v).ne']
    · have hhead : headFluxOfW11 net u hu = w := by
        ext e
        rw [headFluxOfW11_apply]
        dsimp only [u]
        rw [map_smul, smul_eq_mul, evalZeroL_w11Inv, evalZeroL_vel,
          mul_left_comm, mul_inv_cancel₀ (net.velZero_pos e).ne', mul_one]
      have htail : tailFluxOfW11 net u hu = w := by
        ext e
        rw [tailFluxOfW11_apply]
        dsimp only [u]
        rw [map_smul, smul_eq_mul, evalOneL_w11Inv, evalOneL_vel,
          mul_left_comm, mul_inv_cancel₀ (net.velOne_pos e).ne', mul_one]
      rw [hhead, htail, ← ContinuousLinearMap.comp_apply, ← add_apply,
        ← net.adjOp_eq_add_comp, hw]
  ⟨f₀, hf₀_mem⟩

theorem steadyStateOfAdjFix_edgeW11 {kMin : ℝ} (hkMin : 0 < kMin)
    (hrate : ∀ v : net.Buf, kMin ≤ net.rate v) (w : net.EdgeL1) (hw : net.adjOp w = w)
    (e : net.Edge) :
    edgeW11 net (steadyStateOfAdjFix net hkMin hrate w hw) e =
      w e • w11Inv (net.vel e) (vel_w11Rep_pos net e) :=
  congrFun (edgeW11_eq_of_value_eq net (steadyStateOfAdjFix net hkMin hrate w hw) fun _ ↦ rfl) e

theorem steadyStateOfAdjFix_buf {kMin : ℝ} (hkMin : 0 < kMin)
    (hrate : ∀ v : net.Buf, kMin ≤ net.rate v) (w : net.EdgeL1) (hw : net.adjOp w = w)
    (v : net.Buf) :
    ((steadyStateOfAdjFix net hkMin hrate w hw : flowDomain net) : StateSpace net).ofLp.2 v =
      (net.rate v)⁻¹ * net.inflowOpB w v := rfl

@[simp]
theorem headFlux_steadyStateOfAdjFix {kMin : ℝ} (hkMin : 0 < kMin)
    (hrate : ∀ v : net.Buf, kMin ≤ net.rate v) (w : net.EdgeL1) (hw : net.adjOp w = w) :
    headFlux net (steadyStateOfAdjFix net hkMin hrate w hw) = w := by
  ext e
  rw [headFlux_apply, steadyStateOfAdjFix_edgeW11, map_smul, smul_eq_mul, evalZeroL_w11Inv,
    evalZeroL_vel, mul_left_comm, mul_inv_cancel₀ (net.velZero_pos e).ne', mul_one]

theorem flowGenerator_steadyStateOfAdjFix {kMin : ℝ} (hkMin : 0 < kMin)
    (hrate : ∀ v : net.Buf, kMin ≤ net.rate v) (w : net.EdgeL1) (hw : net.adjOp w = w) :
    flowGenerator net (steadyStateOfAdjFix net hkMin hrate w hw) = 0 := by
  rw [flowGenerator_apply]
  refine congrArg (WithLp.toLp 1) (Prod.ext ?_ ?_)
  · refine Subtype.ext (funext fun e ↦ ?_)
    change edgeDerivL1 net (steadyStateOfAdjFix net hkMin hrate w hw) e = 0
    rw [edgeDerivL1_apply, steadyStateOfAdjFix_edgeW11, w11Mul_smul, w11Mul_vel_w11Inv_vel,
      ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.gradient_const, smul_zero]
  · ext v
    change -(rateBuf net (steadyStateOfAdjFix net hkMin hrate w hw) v) +
      net.inflowOpB (headFlux net (steadyStateOfAdjFix net hkMin hrate w hw)) v = 0
    rw [rateBuf_apply, steadyStateOfAdjFix_buf, headFlux_steadyStateOfAdjFix,
      mul_inv_cancel_left₀ (net.rate_pos v).ne', neg_add_cancel]

/-- **Characteristic equation (`Lemma 5.3`)**: under a uniform positive lower bound on buffer
release rates `∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v`, `0 ∈ σ_p(A)` if and only if
`1 ∈ σ_p(𝔹)`. -/
theorem hasZeroEigenvalue_flowGenerator_iff_hasOneEigenvalue_adjOp
    (hkMin : ∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v) :
    (∃ f : flowDomain net, f ≠ 0 ∧ flowGenerator net f = 0) ↔
      (∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w) := by
  refine ⟨fun ⟨f, hfne, hf0⟩ ↦
      ⟨headFlux net f, eigenvector_adjOp_of_ker_flowGenerator net hf0 hfne⟩,
    fun ⟨w, hwne, hw⟩ ↦ ?_⟩
  obtain ⟨kMin, hkMin_pos, hrate⟩ := hkMin
  refine ⟨steadyStateOfAdjFix net hkMin_pos hrate w hw, fun h0 ↦ hwne ?_,
    flowGenerator_steadyStateOfAdjFix net hkMin_pos hrate w hw⟩
  rw [← headFlux_steadyStateOfAdjFix net hkMin_pos hrate w hw, h0, map_zero]

/-- For every network with finitely many buffered vertices (`[Finite net.Buf]`), the uniform
positive lower bound `inf_{v ∈ B} k_v > 0` holds automatically, so `0 ∈ σ_p(A) ↔ 1 ∈ σ_p(𝔹)`. -/
theorem hasZeroEigenvalue_flowGenerator_iff_hasOneEigenvalue_adjOp_of_finite_buffered
    [Finite net.Buf] :
    (∃ f : flowDomain net, f ≠ 0 ∧ flowGenerator net f = 0) ↔
      (∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w) := by
  apply hasZeroEigenvalue_flowGenerator_iff_hasOneEigenvalue_adjOp net
  classical
  have : Fintype net.Buf := Fintype.ofFinite net.Buf
  have : Nonempty net.Buf :=
    ⟨⟨net.buffered_nonempty.some, net.buffered_nonempty.choose_spec⟩⟩
  let s : Finset ℝ := Finset.univ.image net.rate
  have hs : s.Nonempty := Finset.univ_nonempty.image net.rate
  refine ⟨s.min' hs, ?_, fun v ↦ Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩
  rw [gt_iff_lt, Finset.lt_min'_iff]
  rintro y hy
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  exact net.rate_pos v

end CharacteristicEquation

/-! ### Counterexample to Lemma 5.3 / Proposition 5.4 / Theorem 5.2 without `inf k_v > 0` -/

section DecayRateCounterexample

/-- Geometric sequence `k_n = 3^{-n}` witnessing `inf_{n ∈ ℕ} k_n = 0`. -/
def decayRateSeq (n : ℕ) : ℝ := (1 / 3 : ℝ) ^ n

theorem decayRateSeq_pos (n : ℕ) : 0 < decayRateSeq n := by
  dsimp [decayRateSeq]; positivity

private def recurrentRayEdgeSucc (m : ℕ) :
    (recurrentRayBufferedNetwork decayRateSeq decayRateSeq_pos).Edge :=
  ⟨(m, m + 1), (recurrentRayBufferedNetwork_adj decayRateSeq decayRateSeq_pos m (m + 1)).mpr
    (by
      rcases eq_or_ne m 0 with rfl | hm
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hm, Or.inr rfl⟩)⟩

/-- **Sharpness counterexample for infinite buffer sets**: on the strongly connected infinite
network `net := recurrentRayBufferedNetwork (fun n ↦ (1 / 3 : ℝ) ^ n)` (`V = B = ℕ`), we have
`1 ∈ σ_p(𝔹)` (`exists_fixedPoint_recurrentRayBufferedNetwork`), yet `ker A = ⊥` (`0 ∉ σ_p(A)`):
every candidate steady state has constant buffer fill `b_n = 3 c` for `n ≥ 1`, which is not
summable in `ℓ¹(ℕ)` unless `c = 0`. -/
theorem not_hasZeroEigenvalue_flowGenerator_recurrentRay_decayRate :
    let net := recurrentRayBufferedNetwork decayRateSeq decayRateSeq_pos
    (∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w) ∧
      ¬ (∃ f : flowDomain net, f ≠ 0 ∧ flowGenerator net f = 0) := by
  let net := recurrentRayBufferedNetwork decayRateSeq decayRateSeq_pos
  have hbuf_mem : ∀ n : ℕ, n ∈ net.buffered := fun n ↦ by
    change n ∈ (recurrentRayBufferedNetwork decayRateSeq decayRateSeq_pos).buffered
    rw [recurrentRayBufferedNetwork_buffered]
    trivial
  refine ⟨exists_fixedPoint_recurrentRayBufferedNetwork decayRateSeq decayRateSeq_pos, ?_⟩
  rintro ⟨f, hfne, hf0⟩
  obtain ⟨w₀, hw₀_pos, _, _, hw₀_span⟩ :=
    exists_unique_pos_fixedPoint_recurrentRayBufferedNetwork decayRateSeq decayRateSeq_pos
  have hflux_fix : net.adjOp (headFlux net f) = headFlux net f :=
    (ker_flowGenerator_identities net hf0).2.2.2
  obtain ⟨c, hc⟩ := (hw₀_span (headFlux net f)).mp hflux_fix
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    apply (eigenvector_adjOp_of_ker_flowGenerator net hf0 hfne).1
    rw [hc, hc0, zero_smul]
  have hbuf_eq := (ker_flowGenerator_identities net hf0).2.2.1
  have hsum_buf : Summable (fun v : net.Buf ↦ ‖(f : StateSpace net).ofLp.2 v‖) :=
    summable_norm_lp_one' (f : StateSpace net).ofLp.2
  have hsum_nat : Summable (fun n : ℕ ↦ ‖(f : StateSpace net).ofLp.2 ⟨n, hbuf_mem n⟩‖) :=
    hsum_buf.comp_injective fun m n hmn ↦ congrArg Subtype.val hmn
  have hinflow_pos : ∀ m : ℕ,
      (f : StateSpace net).ofLp.2 ⟨m + 1, hbuf_mem (m + 1)⟩ =
        c * (3 ^ (m + 1) * w₀ (recurrentRayEdgeSucc m)) := fun m ↦ by
    rw [hbuf_eq ⟨m + 1, hbuf_mem (m + 1)⟩, net.inflowOpB_apply,
      tsum_eq_single (recurrentRayEdgeSucc m)]
    · have hinc : net.incomingIncidence (⟨m + 1, hbuf_mem (m + 1)⟩ : net.Buf).1
          (recurrentRayEdgeSucc m) = 1 :=
        net.incomingIncidence_of_eq (rfl : (⟨m + 1, hbuf_mem (m + 1)⟩ : net.Buf).1 =
          net.head (recurrentRayEdgeSucc m))
      rw [hinc, one_mul, hc, lp_smul_apply', smul_eq_mul, recurrentRayBufferedNetwork_rate]
      dsimp [decayRateSeq]
      rw [one_div, inv_pow, inv_inv]
      ring
    · rintro ⟨⟨a, b⟩, hab⟩ hne
      by_cases hb : m + 1 = b
      · subst hb
        have hab' :=
          (recurrentRayBufferedNetwork_adj decayRateSeq decayRateSeq_pos a (m + 1)).mp hab
        rcases hab' with ⟨rfl, hb1⟩ | ⟨_, h0 | hab_eq⟩
        · have hm0 : m = 0 := Nat.succ.inj hb1
          subst hm0
          exact (hne rfl).elim
        · exact (Nat.succ_ne_zero m h0).elim
        · have ham : a = m := (Nat.succ.inj hab_eq).symm
          subst ham
          exact (hne rfl).elim
      · rw [net.incomingIncidence_of_ne hb, zero_mul]
  let e01 : net.Edge := recurrentRayEdgeSucc 0
  have hconst_prod : ∀ m : ℕ,
      (3 : ℝ) ^ (m + 1) * w₀ (recurrentRayEdgeSucc m) = 3 * w₀ e01 := fun m ↦ by
    induction m with
    | zero =>
      change (3 : ℝ) ^ 1 * w₀ e01 = 3 * w₀ e01
      ring
    | succ m ih =>
      let em : net.Edge := recurrentRayEdgeSucc m
      let em1 : net.Edge := recurrentRayEdgeSucc (m + 1)
      have hrow := congrArg (fun x : net.EdgeL1 ↦ x em1)
        ((hw₀_span w₀).mpr ⟨1, (one_smul ℝ w₀).symm⟩)
      rw [net.adjOp_apply, tsum_eq_single em] at hrow
      · have hw : net.adjMatrix em1 em = 1 / 3 := by
          rw [net.adjMatrix_eq_weight_head, recurrentRayBufferedNetwork_weight]
          dsimp [em1, em, recurrentRayEdgeSucc]
          simp
        rw [hw] at hrow
        have h3 : 3 * w₀ em1 = w₀ em := by linarith
        calc (3 : ℝ) ^ (m + 2) * w₀ em1
            = (3 : ℝ) ^ (m + 1) * (3 * w₀ em1) := by rw [pow_succ]; ring
          _ = (3 : ℝ) ^ (m + 1) * w₀ em := by rw [h3]
          _ = 3 * w₀ e01 := ih
      · rintro ⟨⟨a, b⟩, hab⟩ hne
        rw [net.adjMatrix_eq_weight_head]
        refine mul_eq_zero_of_left
          (net.weight_eq_zero_of_ne_tail b em1 fun (hb : b = m + 1) ↦ ?_) _
        subst hb
        have hab' :=
          (recurrentRayBufferedNetwork_adj decayRateSeq decayRateSeq_pos a (m + 1)).mp hab
        rcases hab' with ⟨rfl, hb1⟩ | ⟨_, h0 | hab_eq⟩
        · have hm0 : m = 0 := Nat.succ.inj hb1
          subst hm0
          exact hne rfl
        · exact (Nat.succ_ne_zero m h0).elim
        · have ham : a = m := (Nat.succ.inj hab_eq).symm
          subst ham
          exact hne rfl
  have hnorm_const : ∀ m : ℕ,
      ‖(f : StateSpace net).ofLp.2 ⟨m + 1, hbuf_mem (m + 1)⟩‖ = |c * (3 * w₀ e01)| := fun m ↦ by
    rw [hinflow_pos m, hconst_prod m, Real.norm_eq_abs]
  have hpos_const : 0 < |c * (3 * w₀ e01)| :=
    abs_pos.mpr (mul_ne_zero hc_ne (mul_ne_zero (by norm_num) (hw₀_pos e01).ne'))
  have htend : Tendsto (fun _ : ℕ ↦ |c * (3 * w₀ e01)|) atTop (𝓝 0) :=
    ((hsum_nat.comp_injective Nat.succ_injective).tendsto_atTop_zero).congr fun m ↦ hnorm_const m
  exact hpos_const.ne' (tendsto_nhds_unique tendsto_const_nhds htend)

end DecayRateCounterexample

/-! ### Section 2: One-Dimensional Fixed Space (`Proposition 5.4`) and
Irreducibility (`Proposition 5.5`) -/

section FixedSpaceAndIrreducibility

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

private lemma exists_nat_ge_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∃ N : ℕ, ∀ i ∈ s, f i ≤ (N : ℝ) := by
  by_cases hs : s.Nonempty
  · obtain ⟨N, hN⟩ := exists_nat_ge (s.sup' hs f)
    exact ⟨N, fun i hi ↦ (Finset.le_sup' f hi).trans hN⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    exact ⟨0, by simp⟩

private def constEdgeFunc (c : ℝ) : EdgeFuncSpace :=
  TauCeti.W1p.value (TauCeti.W1p.const c : UnitIntervalW11)

private lemma constEdgeFunc_ae (c : ℝ) :
    (constEdgeFunc c : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ c := by
  dsimp [constEdgeFunc]
  rw [TauCeti.W1p.value_const]
  exact MeasureTheory.Lp.coeFn_const (1 : ℝ≥0∞) (volume.restrict (Ioo (0 : ℝ) 1)) c

private def truncateEdgeFunc (h : EdgeFuncSpace) (M : ℝ) : EdgeFuncSpace :=
  (h ⊓ constEdgeFunc M) ⊔ constEdgeFunc (-M)

private lemma tendsto_truncateEdgeFunc (h : EdgeFuncSpace) :
    Tendsto (fun M : ℕ ↦ ‖h - truncateEdgeFunc h (M : ℝ)‖) atTop (𝓝 0) := by
  have hdom : Integrable (fun x : ℝ ↦ 3 * |(h : ℝ → ℝ) x|) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa only [Real.norm_eq_abs] using (MeasureTheory.L1.integrable_coeFn h).norm.const_mul 3
  have htrunc_ae : ∀ M : ℕ, (truncateEdgeFunc h (M : ℝ) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)] fun x ↦ max (min ((h : ℝ → ℝ) x) (M : ℝ)) (-(M : ℝ)) := by
    intro M
    dsimp only [truncateEdgeFunc]
    filter_upwards [Lp.coeFn_sup (h ⊓ constEdgeFunc (M : ℝ)) (constEdgeFunc (-(M : ℝ))),
      Lp.coeFn_inf h (constEdgeFunc (M : ℝ)),
      constEdgeFunc_ae (M : ℝ), constEdgeFunc_ae (-(M : ℝ))] with x hsup hinf hp hn
    rw [hsup, Pi.sup_apply, hinf, Pi.inf_apply, hp, hn]
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun M : ℕ ↦ ‖(h : ℝ → ℝ) x - (truncateEdgeFunc h (M : ℝ) : ℝ → ℝ) x‖)
        atTop (𝓝 0) := by
    have hall : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ∀ M : ℕ, (truncateEdgeFunc h (M : ℝ) : ℝ → ℝ) x =
          max (min ((h : ℝ → ℝ) x) (M : ℝ)) (-(M : ℝ)) :=
      ae_all_iff.mpr htrunc_ae
    filter_upwards [hall] with x hx
    obtain ⟨N, hN⟩ := exists_nat_ge |(h : ℝ → ℝ) x|
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM ↦ ?_
    rw [hx M]
    have hM' : |(h : ℝ → ℝ) x| ≤ (M : ℝ) := hN.trans (Nat.cast_le.mpr hM)
    rw [min_eq_left (le_of_abs_le hM'), max_eq_left (neg_le_of_abs_le hM'), sub_self, norm_zero]
  have hbound : ∀ M : ℕ, ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ‖‖(h : ℝ → ℝ) x - (truncateEdgeFunc h (M : ℝ) : ℝ → ℝ) x‖‖ ≤ 3 * |(h : ℝ → ℝ) x| := by
    intro M
    filter_upwards [htrunc_ae M] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _), hx, Real.norm_eq_abs]
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have htrunc_le : |max (min ((h : ℝ → ℝ) x) (M : ℝ)) (-(M : ℝ))| ≤ 2 * |(h : ℝ → ℝ) x| := by
      rcases le_total ((h : ℝ → ℝ) x) (-(M : ℝ)) with h1 | h1
      · have hle : -(M : ℝ) ≤ (M : ℝ) := by linarith
        rw [min_eq_left (h1.trans hle), max_eq_right h1, abs_neg, abs_of_nonneg hM0]
        have habs : (M : ℝ) ≤ |(h : ℝ → ℝ) x| := by
          rw [abs_of_nonpos (h1.trans (by linarith))]; linarith
        linarith
      · rcases le_total ((h : ℝ → ℝ) x) (M : ℝ) with h2 | h2
        · rw [min_eq_left h2, max_eq_left h1]; linarith [abs_nonneg ((h : ℝ → ℝ) x)]
        · rw [min_eq_right h2, max_eq_left (by linarith), abs_of_nonneg hM0]
          have habs : (M : ℝ) ≤ |(h : ℝ → ℝ) x| := by
            rw [abs_of_nonneg (hM0.trans h2)]; exact h2
          linarith
    calc |(h : ℝ → ℝ) x - max (min ((h : ℝ → ℝ) x) (M : ℝ)) (-(M : ℝ))|
        ≤ |(h : ℝ → ℝ) x| + |max (min ((h : ℝ → ℝ) x) (M : ℝ)) (-(M : ℝ))| := abs_sub _ _
      _ ≤ 3 * |(h : ℝ → ℝ) x| := by linarith
  have hmeas : ∀ M : ℕ, AEStronglyMeasurable
      (fun x : ℝ ↦ ‖(h : ℝ → ℝ) x - (truncateEdgeFunc h (M : ℝ) : ℝ → ℝ) x‖)
      (volume.restrict (Ioo (0 : ℝ) 1)) := fun M ↦
    ((MeasureTheory.Lp.aestronglyMeasurable h).sub
      (MeasureTheory.Lp.aestronglyMeasurable (truncateEdgeFunc h (M : ℝ)))).norm
  have hL1 := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun x : ℝ ↦ 3 * |(h : ℝ → ℝ) x|) hmeas hdom hbound hae
  simp only [integral_zero] at hL1
  refine hL1.congr fun M ↦ ?_
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub h (truncateEdgeFunc h (M : ℝ))] with x hx
  rw [hx, Pi.sub_apply]

private lemma truncateEdgeFunc_between (h : EdgeFuncSpace) {M : ℝ} (hM : 0 ≤ M) :
    constEdgeFunc (-M) ≤ truncateEdgeFunc h M ∧ truncateEdgeFunc h M ≤ constEdgeFunc M := by
  dsimp only [truncateEdgeFunc]
  refine ⟨le_sup_right, sup_le inf_le_right ?_⟩
  rw [← Lp.coeFn_le]
  filter_upwards [constEdgeFunc_ae (-M), constEdgeFunc_ae M] with x hn hp
  rw [hn, hp]
  linarith

/-- Any element `f : StateSpace net` whose edge components are represented by continuous functions
strictly positive everywhere on `[0, 1]` and whose buffer coordinates are strictly positive is a
quasi-interior point of `StateSpace net`. -/
theorem isQuasiInteriorPoint_stateSpace_of_pos (f : StateSpace net)
    (u : net.Edge → UnitIntervalW11)
    (hval : ∀ e : net.Edge, TauCeti.W1p.value (u e) = f.ofLp.1 e)
    (hu_pos : ∀ (e : net.Edge) (x : Icc (0 : ℝ) 1), 0 < w11Rep (u e) x)
    (hb_pos : ∀ v : net.Buf, 0 < f.ofLp.2 v) :
    IsQuasiInteriorPoint f := by
  classical
  have hf_nonneg : 0 ≤ f := by
    refine ⟨fun e ↦ ?_, fun v ↦ (hb_pos v).le⟩
    change (0 : EdgeFuncSpace) ≤ f.ofLp.1 e
    rw [← hval e, ← Lp.coeFn_nonneg]
    filter_upwards [value_ae_eq_w11Rep (u e), ae_restrict_mem measurableSet_Ioo] with x hx hxmem
    change 0 ≤ (TauCeti.W1p.value (u e) : ℝ → ℝ) x
    rw [hx, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxmem)]
    exact (hu_pos e ⟨x, Ioo_subset_Icc_self hxmem⟩).le
  refine ⟨hf_nonneg, Metric.dense_iff.mpr fun g ε hε ↦ ?_⟩
  have hsum_e : Summable (fun e : net.Edge ↦ ‖g.ofLp.1 e‖) :=
    summable_norm_lp_one' g.ofLp.1
  have hsum_b : Summable (fun v : net.Buf ↦ ‖g.ofLp.2 v‖) :=
    summable_norm_lp_one' g.ofLp.2
  obtain ⟨FE, hFE_all⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hsum_e.hasSum (ε / 3) (by positivity))
  obtain ⟨FB, hFB_all⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp hsum_b.hasSum (ε / 3) (by positivity))
  have hFE : dist (∑ e ∈ FE, ‖g.ofLp.1 e‖) (∑' e : net.Edge, ‖g.ofLp.1 e‖) < ε / 3 :=
    hFE_all FE le_rfl
  have hFB : dist (∑ v ∈ FB, ‖g.ofLp.2 v‖) (∑' v : net.Buf, ‖g.ofLp.2 v‖) < ε / 3 :=
    hFB_all FB le_rfl
  have hM_exists : ∃ M : ℕ, ∀ e ∈ FE,
      ‖g.ofLp.1 e - truncateEdgeFunc (g.ofLp.1 e) (M : ℝ)‖ < ε / (3 * ((FE.card : ℝ) + 1)) := by
    have hev : ∀ᶠ M : ℕ in atTop, ∀ e ∈ FE,
        ‖g.ofLp.1 e - truncateEdgeFunc (g.ofLp.1 e) (M : ℝ)‖ < ε / (3 * ((FE.card : ℝ) + 1)) :=
      (FE.eventually_all).mpr fun e _ ↦
        (tendsto_truncateEdgeFunc (g.ofLp.1 e)) (Iio_mem_nhds (by positivity))
    exact (Filter.eventually_atTop.mp hev).imp fun M hM ↦ hM M le_rfl
  obtain ⟨M, hM⟩ := hM_exists
  let yE : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 :=
    ⟨fun e ↦ if e ∈ FE then truncateEdgeFunc (g.ofLp.1 e) (M : ℝ) else 0, by
      change Memℓp (fun e ↦ if e ∈ FE then truncateEdgeFunc (g.ofLp.1 e) (M : ℝ) else 0) 1
      rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
      refine summable_of_ne_finset_zero (s := FE) fun e he ↦ ?_
      simp [he]⟩
  let yB : net.BufL1 :=
    ⟨fun v ↦ if v ∈ FB then g.ofLp.2 v else 0, by
      change Memℓp (fun v ↦ if v ∈ FB then g.ofLp.2 v else 0) 1
      rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
      refine summable_of_ne_finset_zero (s := FB) fun v hv ↦ ?_
      simp [hv]⟩
  let y : StateSpace net := WithLp.toLp 1 (yE, yB)
  have hdist_lt : dist y g < ε := by
    rw [dist_eq_norm, WithLp.prod_norm_eq_of_L1]
    have hnormE : ‖(y - g).fst‖ < 2 * (ε / 3) := by
      rw [norm_lp_one_eq_tsum']
      have htsum_split := (summable_norm_lp_one' (y - g).ofLp.1).sum_add_tsum_compl (s := FE)
      have h1 : (∑ e ∈ FE, ‖(y - g).ofLp.1 e‖) < ε / 3 := by
        calc (∑ e ∈ FE, ‖(y - g).ofLp.1 e‖)
            ≤ ∑ _e ∈ FE, ε / (3 * ((FE.card : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun e he ↦ ?_
              have heq : (y - g).ofLp.1 e =
                  -(g.ofLp.1 e - truncateEdgeFunc (g.ofLp.1 e) (M : ℝ)) := by
                change (if e ∈ FE then truncateEdgeFunc (g.ofLp.1 e) (M : ℝ) else 0) -
                  g.ofLp.1 e = _
                simp [he]
              rw [heq, norm_neg]
              exact (hM e he).le
          _ = (FE.card : ℝ) * (ε / (3 * ((FE.card : ℝ) + 1))) := by simp
          _ < ε / 3 := by
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
      have h2 : (∑' x : ↑(FE : Set net.Edge)ᶜ, ‖(y - g).ofLp.1 x.1‖) < ε / 3 := by
        have hcongr : (fun x : ↑(FE : Set net.Edge)ᶜ ↦ ‖(y - g).ofLp.1 x.1‖) =
            fun x : ↑(FE : Set net.Edge)ᶜ ↦ ‖g.ofLp.1 x.1‖ := by
          ext x
          have hx : (x : net.Edge) ∉ FE := x.2
          have heq : (y - g).ofLp.1 x.1 = -g.ofLp.1 x.1 := by
            change (if (x : net.Edge) ∈ FE then truncateEdgeFunc (g.ofLp.1 x.1) (M : ℝ) else 0) -
              g.ofLp.1 x.1 = -g.ofLp.1 x.1
            simp [hx]
          rw [heq, norm_neg]
        rw [hcongr]
        have hFE_tail : (∑' x : ↑(FE : Set net.Edge)ᶜ, ‖g.ofLp.1 x.1‖) =
            (∑' e : net.Edge, ‖g.ofLp.1 e‖) - ∑ e ∈ FE, ‖g.ofLp.1 e‖ :=
          eq_sub_of_add_eq' (hsum_e.sum_add_tsum_compl (s := FE))
        rw [Real.dist_eq, abs_sub_comm] at hFE
        have hFE' : (∑' e : net.Edge, ‖g.ofLp.1 e‖) - ∑ e ∈ FE, ‖g.ofLp.1 e‖ < ε / 3 :=
          (le_abs_self _).trans_lt hFE
        linarith
      have hsum_eq : (∑' i : net.Edge, ‖(y - g).ofLp.1 i‖) =
          (∑ e ∈ FE, ‖(y - g).ofLp.1 e‖) +
            ∑' x : ↑(FE : Set net.Edge)ᶜ, ‖(y - g).ofLp.1 x.1‖ := by
        simpa using htsum_split.symm
      change (∑' i : net.Edge, ‖(y - g).ofLp.1 i‖) < 2 * (ε / 3)
      linarith
    have hnormB : ‖(y - g).snd‖ < ε / 3 := by
      rw [norm_lp_one_eq_tsum']
      have htsum_split := (summable_norm_lp_one' (y - g).ofLp.2).sum_add_tsum_compl (s := FB)
      have h1 : (∑ v ∈ FB, ‖(y - g).ofLp.2 v‖) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have heq : (y - g).ofLp.2 v = 0 := by
            change (if v ∈ FB then g.ofLp.2 v else 0) - g.ofLp.2 v = 0
            simp [hv]
          rw [heq, norm_zero]
      have h2 : (∑' x : ↑(FB : Set net.Buf)ᶜ, ‖(y - g).ofLp.2 x.1‖) < ε / 3 := by
        have hcongr : (fun x : ↑(FB : Set net.Buf)ᶜ ↦ ‖(y - g).ofLp.2 x.1‖) =
            fun x : ↑(FB : Set net.Buf)ᶜ ↦ ‖g.ofLp.2 x.1‖ := by
          ext x
          have hx : (x : net.Buf) ∉ FB := x.2
          have heq : (y - g).ofLp.2 x.1 = -g.ofLp.2 x.1 := by
            change (if (x : net.Buf) ∈ FB then g.ofLp.2 x.1 else 0) - g.ofLp.2 x.1 = -g.ofLp.2 x.1
            simp [hx]
          rw [heq, norm_neg]
        rw [hcongr]
        have hFB_tail : (∑' x : ↑(FB : Set net.Buf)ᶜ, ‖g.ofLp.2 x.1‖) =
            (∑' v : net.Buf, ‖g.ofLp.2 v‖) - ∑ v ∈ FB, ‖g.ofLp.2 v‖ :=
          eq_sub_of_add_eq' (hsum_b.sum_add_tsum_compl (s := FB))
        rw [Real.dist_eq, abs_sub_comm] at hFB
        have hFB' : (∑' v : net.Buf, ‖g.ofLp.2 v‖) - ∑ v ∈ FB, ‖g.ofLp.2 v‖ < ε / 3 :=
          (le_abs_self _).trans_lt hFB
        linarith
      have hsum_eq : (∑' i : net.Buf, ‖(y - g).ofLp.2 i‖) =
          (∑ v ∈ FB, ‖(y - g).ofLp.2 v‖) +
            ∑' x : ↑(FB : Set net.Buf)ᶜ, ‖(y - g).ofLp.2 x.1‖ := by
        simpa using htsum_split.symm
      change (∑' i : net.Buf, ‖(y - g).ofLp.2 i‖) < ε / 3
      linarith
    linarith
  have hmin_e : ∀ e : net.Edge, ∃ c > 0, ∀ x : Icc (0 : ℝ) 1, c ≤ w11Rep (u e) x := by
    intro e
    have hcont : Continuous (w11Rep (u e)) := (w11Rep (u e)).continuous
    have hne : (Set.univ : Set (Icc (0 : ℝ) 1)).Nonempty :=
      ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, trivial⟩
    obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn hne hcont.continuousOn
    exact ⟨w11Rep (u e) xmin, hu_pos e xmin, fun x ↦ hxmin trivial⟩
  choose cE hcE_pos hcE_le using hmin_e
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge_finset FE (fun e ↦ (M : ℝ) / cE e)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge_finset FB (fun v ↦ |g.ofLp.2 v| / f.ofLp.2 v)
  let N : ℕ := max N₁ N₂
  have hNE : ∀ e ∈ FE, (M : ℝ) ≤ (N : ℝ) * cE e := fun e he ↦
    ((div_le_iff₀ (hcE_pos e)).mp (hN₁ e he)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left N₁ N₂)) (hcE_pos e).le)
  have hNB : ∀ v ∈ FB, |g.ofLp.2 v| ≤ (N : ℝ) * f.ofLp.2 v := fun v hv ↦
    ((div_le_iff₀ (hb_pos v)).mp (hN₂ v hv)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right N₁ N₂)) (hb_pos v).le)
  have hconst_pos_le : ∀ e ∈ FE, constEdgeFunc (M : ℝ) ≤ (N : ℝ) • TauCeti.W1p.value (u e) := by
    intro e he
    rw [← Lp.coeFn_le]
    filter_upwards [constEdgeFunc_ae (M : ℝ), Lp.coeFn_smul (N : ℝ) (TauCeti.W1p.value (u e)),
      value_ae_eq_w11Rep (u e), ae_restrict_mem measurableSet_Ioo] with x hc hsm hu hxmem
    rw [hc, hsm, Pi.smul_apply, smul_eq_mul, hu,
      Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxmem)]
    exact (hNE e he).trans (mul_le_mul_of_nonneg_left
      (hcE_le e ⟨x, Ioo_subset_Icc_self hxmem⟩) (Nat.cast_nonneg N))
  have hconst_neg_ge : ∀ e ∈ FE,
      (-(N : ℝ)) • TauCeti.W1p.value (u e) ≤ constEdgeFunc (-(M : ℝ)) := by
    intro e he
    rw [← Lp.coeFn_le]
    filter_upwards [constEdgeFunc_ae (-(M : ℝ)),
      Lp.coeFn_smul (-(N : ℝ)) (TauCeti.W1p.value (u e)),
      value_ae_eq_w11Rep (u e), ae_restrict_mem measurableSet_Ioo] with x hc hsm hu hxmem
    rw [hc, hsm, Pi.smul_apply, smul_eq_mul, hu,
      Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxmem)]
    have hbound := (hNE e he).trans (mul_le_mul_of_nonneg_left
      (hcE_le e ⟨x, Ioo_subset_Icc_self hxmem⟩) (Nat.cast_nonneg N))
    linarith
  have hzero_le : ∀ e : net.Edge, (0 : EdgeFuncSpace) ≤ (N : ℝ) • TauCeti.W1p.value (u e) := by
    intro e
    have h0e : (0 : EdgeFuncSpace) ≤ TauCeti.W1p.value (u e) := by
      rw [hval e]; exact hf_nonneg.1 e
    exact smul_nonneg (Nat.cast_nonneg N) h0e
  refine ⟨y, hdist_lt, Set.mem_iUnion.mpr ⟨N, ?_, ?_⟩⟩
  · refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
    · change (-(N : ℝ)) • f.ofLp.1 e ≤ yE e
      rw [← hval e]
      by_cases he : e ∈ FE
      · have hyE : yE e = truncateEdgeFunc (g.ofLp.1 e) (M : ℝ) := by
          change (if e ∈ FE then truncateEdgeFunc (g.ofLp.1 e) (M : ℝ) else 0) = _
          simp [he]
        rw [hyE]
        exact (hconst_neg_ge e he).trans
          (truncateEdgeFunc_between (g.ofLp.1 e) (Nat.cast_nonneg M)).1
      · have hyE : yE e = 0 := by
          change (if e ∈ FE then truncateEdgeFunc (g.ofLp.1 e) (M : ℝ) else 0) = 0
          simp [he]
        rw [hyE, neg_smul, neg_nonpos]
        exact hzero_le e
    · change -(N : ℝ) * f.ofLp.2 v ≤ if v ∈ FB then g.ofLp.2 v else 0
      by_cases hv : v ∈ FB
      · simp only [hv, ↓reduceIte]
        linarith [neg_abs_le (g.ofLp.2 v), hNB v hv]
      · simp only [hv, ↓reduceIte]
        nlinarith [Nat.cast_nonneg (α := ℝ) N, (hb_pos v).le]
  · refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
    · change yE e ≤ (N : ℝ) • f.ofLp.1 e
      rw [← hval e]
      by_cases he : e ∈ FE
      · have hyE : yE e = truncateEdgeFunc (g.ofLp.1 e) (M : ℝ) := by
          change (if e ∈ FE then truncateEdgeFunc (g.ofLp.1 e) (M : ℝ) else 0) = _
          simp [he]
        rw [hyE]
        exact (truncateEdgeFunc_between (g.ofLp.1 e) (Nat.cast_nonneg M)).2.trans
          (hconst_pos_le e he)
      · have hyE : yE e = 0 := by
          change (if e ∈ FE then truncateEdgeFunc (g.ofLp.1 e) (M : ℝ) else 0) = 0
          simp [he]
        rw [hyE]
        exact hzero_le e
    · change (if v ∈ FB then g.ofLp.2 v else 0) ≤ (N : ℝ) * f.ofLp.2 v
      by_cases hv : v ∈ FB
      · simp only [hv, ↓reduceIte]
        exact (le_abs_self (g.ofLp.2 v)).trans (hNB v hv)
      · simp only [hv, ↓reduceIte]
        exact mul_nonneg (Nat.cast_nonneg N) (hb_pos v).le

/-- **One-dimensional fixed space (`Proposition 5.4`)**: let `net` be strongly connected with
`1 ∈ σ_p(𝔹)` and a uniform positive lower bound `inf_{v ∈ B} k_v ≥ kMin > 0`. Then `ker A` is
one-dimensional and spanned by a unit-norm quasi-interior fixed point `fStar` of
`flowSemigroup net`. -/
theorem exists_quasiInterior_fixedPoint_flowSemigroup
    (hconn : net.graph.IsStronglyConnected)
    (hex : ∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w)
    (hkMin : ∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v) :
    ∃ fStar : StateSpace net,
      IsQuasiInteriorPoint fStar ∧
      ‖fStar‖ = 1 ∧
      (∃ hf : fStar ∈ (flowGenerator net).domain, (flowGenerator net) ⟨fStar, hf⟩ = 0) ∧
      (∀ t : ℝ≥0, (flowSemigroup net) t fStar = fStar) ∧
      (∀ y : (flowGenerator net).domain,
        flowGenerator net y = 0 → ∃ c : ℝ, (y : StateSpace net) = c • fStar) := by
  obtain ⟨kMin, hkMin_pos, hrate⟩ := hkMin
  obtain ⟨w₀, hw₀_pos, _, hw₀_fix, hw₀_span⟩ := net.fixedSpace_adjOp_dim_one_and_pos hconn hex
  let f₀ : flowDomain net := steadyStateOfAdjFix net hkMin_pos hrate w₀ hw₀_fix
  have hf₀_qi : IsQuasiInteriorPoint (f₀ : StateSpace net) := by
    refine isQuasiInteriorPoint_stateSpace_of_pos net (f₀ : StateSpace net) (edgeW11 net f₀)
      (value_edgeW11 net f₀) (fun e x ↦ ?_) (fun v ↦ ?_)
    · rw [steadyStateOfAdjFix_edgeW11 net hkMin_pos hrate w₀ hw₀_fix, map_smul,
        ContinuousMap.smul_apply, smul_eq_mul, w11Rep_w11Inv_apply]
      exact mul_pos (hw₀_pos e) (inv_pos.mpr (vel_w11Rep_pos net e x))
    · rw [steadyStateOfAdjFix_buf net hkMin_pos hrate w₀ hw₀_fix, net.inflowOpB_apply]
      refine mul_pos (inv_pos.mpr (net.rate_pos v)) ?_
      obtain ⟨u_in, hu_in⟩ := net.hasIncoming v.1
      let e_in : net.Edge := ⟨(u_in, v.1), hu_in⟩
      have hterm_pos : 0 < net.incomingIncidence v.1 e_in * w₀ e_in := by
        rw [net.incomingIncidence_of_eq (rfl : v.1 = net.head e_in), one_mul]
        exact hw₀_pos e_in
      exact hterm_pos.trans_le
        ((net.summable_incomingIncidence_mul w₀ v.1).le_tsum e_in fun e _ ↦
          mul_nonneg (net.incomingIncidence_nonneg v.1 e) (hw₀_pos e).le)
  have hf₀_ne : (f₀ : StateSpace net) ≠ 0 := fun h0 ↦ by
    have hf₀_zero : f₀ = 0 := Subtype.ext h0
    have hw₀0 : w₀ = 0 := by
      rw [← headFlux_steadyStateOfAdjFix net hkMin_pos hrate w₀ hw₀_fix]
      change headFlux net f₀ = 0
      rw [hf₀_zero, map_zero]
    obtain ⟨e₀⟩ := (inferInstance : Nonempty net.Edge)
    have hval0 : w₀ e₀ = 0 := by rw [hw₀0]; rfl
    linarith [hw₀_pos e₀]
  have hnorm_pos : 0 < ‖(f₀ : StateSpace net)‖ := norm_pos_iff.mpr hf₀_ne
  let c₀ : ℝ := ‖(f₀ : StateSpace net)‖⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hnorm_pos
  let fStar : StateSpace net := c₀ • (f₀ : StateSpace net)
  have hfStar_qi : IsQuasiInteriorPoint fStar := by
    refine ⟨smul_nonneg hc₀_pos.le hf₀_qi.1, ?_⟩
    let φ : StateSpace net ≃ₜ StateSpace net := Homeomorph.smulOfNeZero c₀ hc₀_pos.ne'
    have hcont : Continuous φ := φ.continuous
    have himg : φ '' (⋃ n : ℕ, Set.Icc (-(n : ℝ) • (f₀ : StateSpace net))
        ((n : ℝ) • (f₀ : StateSpace net))) ⊆
        ⋃ n : ℕ, Set.Icc (-(n : ℝ) • fStar) ((n : ℝ) • fStar) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨n, hlo, hhi⟩ := Set.mem_iUnion.mp hz
      refine Set.mem_iUnion.mpr ⟨n, ?_, ?_⟩
      · have h1 : c₀ • (-(n : ℝ) • (f₀ : StateSpace net)) ≤ c₀ • z :=
          smul_le_smul_of_nonneg_left hlo hc₀_pos.le
        have heq : c₀ • (-(n : ℝ) • (f₀ : StateSpace net)) =
            -(n : ℝ) • (c₀ • (f₀ : StateSpace net)) := by
          rw [neg_smul, neg_smul, smul_neg, smul_comm c₀]
        exact heq ▸ h1
      · have h2 : c₀ • z ≤ c₀ • ((n : ℝ) • (f₀ : StateSpace net)) :=
          smul_le_smul_of_nonneg_left hhi hc₀_pos.le
        have heq : c₀ • ((n : ℝ) • (f₀ : StateSpace net)) =
            (n : ℝ) • (c₀ • (f₀ : StateSpace net)) := smul_comm c₀ (n : ℝ) (f₀ : StateSpace net)
        exact heq ▸ h2
    refine dense_iff_closure_eq.mpr
      (Set.Subset.antisymm (Set.subset_univ _) fun y _ ↦ ?_)
    have hy_pre : φ.symm y ∈ closure (⋃ n : ℕ,
        Set.Icc (-(n : ℝ) • (f₀ : StateSpace net)) ((n : ℝ) • (f₀ : StateSpace net))) :=
      hf₀_qi.2 (φ.symm y)
    have hmap := image_closure_subset_closure_image hcont ⟨φ.symm y, hy_pre, φ.apply_symm_apply y⟩
    exact closure_mono himg hmap
  have hfStar_norm : ‖fStar‖ = 1 := by
    dsimp [fStar, c₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hfStar_dom : fStar ∈ (flowGenerator net).domain :=
    (flowGenerator net).domain.smul_mem c₀ f₀.2
  have hfStar_ker : (flowGenerator net) ⟨fStar, hfStar_dom⟩ = 0 := by
    let f₀Dom : (flowGenerator net).domain := ⟨(f₀ : StateSpace net), f₀.2⟩
    have h1 : (⟨fStar, hfStar_dom⟩ : (flowGenerator net).domain) = c₀ • f₀Dom := rfl
    have h2 : (flowGenerator net) f₀Dom = flowGenerator net f₀ := rfl
    rw [h1, (flowGenerator net).map_smul c₀ f₀Dom, h2, flowGenerator_steadyStateOfAdjFix, smul_zero]
  have hfStar_fix : ∀ t : ℝ≥0, (flowSemigroup net) t fStar = fStar := by
    let S := (flowSemigroup net).toStronglyContinuousSemigroup
    have hgen : S.generator = flowGenerator net := flowSemigroup_generator net
    have hdomS : fStar ∈ S.generator.domain := by rw [hgen]; exact hfStar_dom
    have hgenS : S.generator ⟨fStar, hdomS⟩ = 0 := by
      rw [LinearPMap.congr_fun hgen hdomS hfStar_dom, hfStar_ker]
    exact (forall_map_eq_self_iff_generator_eq_zero S fStar).mpr ⟨hdomS, hgenS⟩
  refine ⟨fStar, hfStar_qi, hfStar_norm, ⟨hfStar_dom, hfStar_ker⟩, hfStar_fix, fun y hy ↦ ?_⟩
  let yd : flowDomain net := ⟨(y : StateSpace net), y.2⟩
  have hflux_fix : net.adjOp (headFlux net yd) = headFlux net yd :=
    (ker_flowGenerator_identities net hy).2.2.2
  obtain ⟨c, hc⟩ := (hw₀_span (headFlux net yd)).mp hflux_fix
  let rhs : (flowGenerator net).domain := (c * ‖(f₀ : StateSpace net)‖) • ⟨fStar, hfStar_dom⟩
  have hy_eq : y = rhs := by
    have hinj := ker_flowGenerator_to_fix_adjOp_injective net
      (a₁ := ⟨y, LinearMap.mem_ker.mpr hy⟩)
      (a₂ := ⟨rhs, LinearMap.mem_ker.mpr (by
        change (flowGenerator net) ((c * ‖(f₀ : StateSpace net)‖) • ⟨fStar, hfStar_dom⟩) = 0
        rw [(flowGenerator net).map_smul, hfStar_ker, smul_zero])⟩)
      (by
        ext e
        change headFlux net yd e =
          headFlux net ((c * ‖(f₀ : StateSpace net)‖) • (c₀ • f₀)) e
        rw [(headFlux net).map_smul, (headFlux net).map_smul, headFlux_steadyStateOfAdjFix,
          lp_smul_apply', lp_smul_apply', smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_assoc c,
          mul_inv_cancel₀ hnorm_pos.ne', mul_one, ← smul_eq_mul, ← lp_smul_apply', ← hc])
    exact congrArg Subtype.val hinj
  exact ⟨c * ‖(f₀ : StateSpace net)‖, congrArg Subtype.val hy_eq⟩

/-- **Irreducibility of the buffered network flow semigroup (`Proposition 5.5`)**: when `net` is
strongly connected with `1 ∈ σ_p(𝔹)` and `inf_{v ∈ B} k_v > 0`, the generated stochastic
`C₀`-semigroup `(flowSemigroup net).toStronglyContinuousSemigroup` is irreducible on
`StateSpace net`. -/
theorem isIrreducibleSemigroup_flowSemigroup
    (hconn : net.graph.IsStronglyConnected)
    (hex : ∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w)
    (hkMin : ∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v) :
    IsIrreducibleSemigroup (flowSemigroup net).toStronglyContinuousSemigroup := by
  obtain ⟨fStar, hfStar_qi, _, ⟨hfStar_dom, hfStar_ker⟩, _, hspan⟩ :=
    exists_quasiInterior_fixedPoint_flowSemigroup net hconn hex hkMin
  let S := (flowSemigroup net).toStronglyContinuousSemigroup
  have hgen : S.generator = flowGenerator net := flowSemigroup_generator net
  have hdomS : fStar ∈ S.generator.domain := by rw [hgen]; exact hfStar_dom
  have hkerS : S.generator ⟨fStar, hdomS⟩ = 0 := by
    rw [LinearPMap.congr_fun hgen hdomS hfStar_dom, hfStar_ker]
  refine isIrreducibleSemigroup_of_isStochasticSemigroup_ker_span
    (isStochasticSemigroup_flowSemigroup net) hfStar_qi ⟨hdomS, hkerS⟩ fun y hy ↦ ?_
  have hyA : y.1 ∈ (flowGenerator net).domain := by rw [← hgen]; exact y.2
  have hyA0 : flowGenerator net ⟨y.1, hyA⟩ = 0 := by
    rw [← LinearPMap.congr_fun hgen y.2 hyA, hy]
  exact hspan ⟨y.1, hyA⟩ hyA0

end FixedSpaceAndIrreducibility

/-! ### Section 3: Atom Domination and Strong Convergence to Equilibrium (`Theorem 5.2`) -/

section StrongConvergence

variable {V : Type*} [Nonempty V] [Countable V] (net : BufferedNetwork V)

/-- Canonical chosen buffered vertex `v₀ ∈ B` guaranteed by `net.buffered_nonempty`. -/
def defaultBuf : net.Buf :=
  ⟨net.buffered_nonempty.some, net.buffered_nonempty.choose_spec⟩

/-- Canonical buffer atom vector `a = (0, δ_{v₀}) ∈ StateSpace net` supported at `defaultBuf net`.
-/
def atomState : StateSpace net := by
  classical
  exact WithLp.toLp 1 (0, lp.single (E := fun _ : net.Buf ↦ ℝ) 1 (defaultBuf net) (1 : ℝ))

/-- Continuous coordinate evaluation functional `ψ₀(f) = b_{v₀}` on `StateSpace net` dual to
`atomState net`. -/
def atomDual : StrongDual ℝ (StateSpace net) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp.2 (defaultBuf net)
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      calc |x.ofLp.2 (defaultBuf net)|
          ≤ ‖x.ofLp.2‖ := by
            simpa [Real.norm_eq_abs] using
              lp.norm_apply_le_norm (E := fun _ : net.Buf ↦ ℝ) (p := 1) (by simp)
                x.ofLp.2 (defaultBuf net)
        _ ≤ ‖x.ofLp.1‖ + ‖x.ofLp.2‖ := le_add_of_nonneg_left (norm_nonneg _)
        _ = ‖x‖ := (WithLp.prod_norm_eq_of_L1 x).symm)

@[simp]
theorem atomDual_apply (x : StateSpace net) : atomDual net x = x.ofLp.2 (defaultBuf net) := rfl

theorem atomState_nonneg : 0 ≤ atomState net := by
  classical
  refine ⟨le_rfl, ?_⟩
  change 0 ≤ lp.single (E := fun _ : net.Buf ↦ ℝ) 1 (defaultBuf net) (1 : ℝ)
  exact (lp.single_nonneg_iff (E := fun _ : net.Buf ↦ ℝ)).mpr zero_le_one

theorem atomDual_nonneg {x : StateSpace net} (hx : 0 ≤ x) : 0 ≤ atomDual net x :=
  hx.2 (defaultBuf net)

theorem atomDual_atomState : atomDual net (atomState net) = 1 := by
  classical
  rw [atomDual_apply]
  change (lp.single (E := fun _ : net.Buf ↦ ℝ) 1 (defaultBuf net) (1 : ℝ)) (defaultBuf net) = 1
  simp

theorem atomDual_smul_atomState_le {x : StateSpace net} (hx : 0 ≤ x) :
    atomDual net x • atomState net ≤ x := by
  classical
  refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
  · change (atomDual net x • (0 : lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1)) e ≤ x.ofLp.1 e
    rw [smul_zero, lp_zero_apply']
    exact hx.1 e
  · change atomDual net x *
      (lp.single (E := fun _ : net.Buf ↦ ℝ) 1 (defaultBuf net) (1 : ℝ)) v ≤ x.ofLp.2 v
    rcases eq_or_ne v (defaultBuf net) with rfl | hv
    · simp [atomDual_apply]
    · rw [lp.single_apply_ne (E := fun _ : net.Buf ↦ ℝ) 1 (defaultBuf net) (1 : ℝ) hv, mul_zero]
      exact hx.2 v

/-- Rank-one compact domination for the buffered flow semigroup (`Lemma 5.7` instantiation on
`StateSpace net`): under strong connectivity, `1 ∈ σ_p(𝔹)`, and `inf_{v ∈ B} k_v > 0`, there exist
`t₀ > 0` and a nonzero positive compact operator `K` on `StateSpace net` with `0 ≤ K ≤ T(t₀)`. -/
theorem exists_compactOperator_le_flowSemigroup
    (hconn : net.graph.IsStronglyConnected)
    (hex : ∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w)
    (hkMin : ∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∃ K : StateSpace net →L[ℝ] StateSpace net,
      IsCompactOperator K ∧ K ≠ 0 ∧ IsPositiveOperator K ∧
        ∀ ⦃f : StateSpace net⦄, 0 ≤ f → K f ≤ (flowSemigroup net) t₀ f := by
  classical
  have hirr := isIrreducibleSemigroup_flowSemigroup net hconn hex hkMin
  let S := (flowSemigroup net).toStronglyContinuousSemigroup
  let a := atomState net
  let ψ₀ := atomDual net
  have ha_ne : a ≠ 0 := fun h0 ↦ by simpa [a, ψ₀, h0] using (atomDual_atomState net).symm
  let P : StateSpace net →L[ℝ] StateSpace net := ψ₀.smulRight a
  have hP_compact : IsCompactOperator P := by
    have heq : (P : StateSpace net → StateSpace net) =
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) ∘ ψ₀ := by
      ext x; simp [P, ContinuousLinearMap.smulRight_apply]
    rw [heq]
    exact (isCompactOperator_of_locallyCompactSpace_dom ψ₀).clm_comp
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a)
  have hP_pos : IsPositiveOperator P := fun f hf ↦
    smul_nonneg (atomDual_nonneg net hf) (atomState_nonneg net)
  let Bperp : Submodule ℝ (StateSpace net) := LinearMap.ker ψ₀.toLinearMap
  have hB_closed : IsClosed (Bperp : Set (StateSpace net)) :=
    isClosed_eq ψ₀.continuous continuous_const
  have hB_ideal : IsLatticeIdeal Bperp := by
    rw [isLatticeIdeal_iff]
    intro x y hy hxy
    change ψ₀ y = 0 at hy
    change ψ₀ x = 0
    have hpos0 : ψ₀ y⁺ = 0 := by
      have hsub : ψ₀ y⁺ - ψ₀ y⁻ = 0 := by rw [← map_sub, posPart_sub_negPart, hy]
      have hmin : min (ψ₀ y⁺) (ψ₀ y⁻) • a ≤ 0 :=
        (le_inf ((smul_le_smul_of_nonneg_right (min_le_left _ _) (atomState_nonneg net)).trans
          (atomDual_smul_atomState_le net (posPart_nonneg y)))
          ((smul_le_smul_of_nonneg_right (min_le_right _ _) (atomState_nonneg net)).trans
          (atomDual_smul_atomState_le net (negPart_nonneg y)))).trans_eq
          (posPart_inf_negPart_eq_zero y)
      have hc0 : min (ψ₀ y⁺) (ψ₀ y⁻) ≤ 0 := by
        have hle := IsPositiveOperator.monotone (fun _ hf ↦ atomDual_nonneg net hf) hmin
        rw [map_smul, smul_eq_mul] at hle
        change min (ψ₀ y⁺) (ψ₀ y⁻) * atomDual net (atomState net) ≤ atomDual net 0 at hle
        rw [atomDual_atomState, map_zero, mul_one] at hle
        exact hle
      have hc_eq : min (ψ₀ y⁺) (ψ₀ y⁻) = 0 := le_antisymm hc0
        (le_min (atomDual_nonneg net (posPart_nonneg y)) (atomDual_nonneg net (negPart_nonneg y)))
      simpa [show ψ₀ y⁺ = ψ₀ y⁻ by linarith] using hc_eq
    have habs_y0 : ψ₀ |y| = 0 := by
      rw [← posPart_add_negPart y, map_add, hpos0, zero_add]
      have hsub : ψ₀ y⁺ - ψ₀ y⁻ = 0 := by rw [← map_sub, posPart_sub_negPart, hy]
      linarith
    have hmono := IsPositiveOperator.monotone (fun _ hf ↦ atomDual_nonneg net hf)
    have habs_x0 : ψ₀ |x| = 0 :=
      le_antisymm ((hmono hxy).trans_eq habs_y0) (atomDual_nonneg net (abs_nonneg x))
    have h1 : ψ₀ x ≤ ψ₀ |x| := hmono (le_abs_self x)
    have h2 : -ψ₀ x ≤ ψ₀ |x| := by rw [← map_neg]; exact hmono (neg_le_abs x)
    linarith
  have hB_ne_bot : Bperp ≠ ⊥ := fun hbot ↦ by
    obtain ⟨e₀⟩ := (inferInstance : Nonempty net.Edge)
    let c1 : EdgeFuncSpace :=
      TauCeti.W1p.value (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 1)
        (TauCeti.W1p.const (1 : ℝ))
    let g : StateSpace net := WithLp.toLp 1 (lp.single 1 e₀ c1, 0)
    have hg_mem : g ∈ Bperp := rfl
    rw [hbot, Submodule.mem_bot] at hg_mem
    have h1 := congrArg (fun x : StateSpace net ↦ x.ofLp.1 e₀) hg_mem
    change (lp.single (E := fun _ : net.Edge ↦ EdgeFuncSpace) 1 e₀ c1) e₀ = 0 at h1
    rw [lp.single_apply_self] at h1
    have hc0 : TauCeti.W1p.const (1 : ℝ) = 0 := unitIntervalW11_value_injective
      (h1.trans (by rw [← TauCeti.W1p.valueL_apply, map_zero]))
    have hrep0 : w11Rep (TauCeti.W1p.const (1 : ℝ)) ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
      rw [hc0, map_zero, ContinuousMap.zero_apply]
    rw [w11Rep_def, TauCeti.W1p.intervalRepresentativeL_const] at hrep0
    exact one_ne_zero hrep0
  have hB_ne_top : Bperp ≠ ⊤ := fun htop ↦ by
    have hmem : a ∈ Bperp := by rw [htop]; trivial
    exact one_ne_zero ((atomDual_atomState net).symm.trans hmem)
  have hnot_inv : ¬ ∀ (t : ℝ≥0) (x : StateSpace net), x ∈ Bperp → S t x ∈ Bperp := fun hinv ↦
    (hirr.2 Bperp hB_closed hB_ideal hinv).elim hB_ne_bot hB_ne_top
  push Not at hnot_inv
  obtain ⟨t₀, x, hxB, hSx_not⟩ := hnot_inv
  have ht₀_pos : 0 < t₀ := pos_iff_ne_zero.mpr fun ht0 ↦
    hSx_not (by rw [ht0, S.map_zero_apply]; exact hxB)
  let K : StateSpace net →L[ℝ] StateSpace net := P ∘L S t₀
  refine ⟨t₀, ht₀_pos, K, hP_compact.comp_clm (S t₀), ?_, hP_pos.comp (hirr.1 t₀),
    fun f hf ↦ atomDual_smul_atomState_le net (hirr.1 t₀ hf)⟩
  intro hK0
  have hKx : K x = 0 := by simp [hK0]
  change ψ₀ (S t₀ x) • a = 0 at hKx
  exact (smul_eq_zero.mp hKx).elim hSx_not ha_ne

/-- **Forward direction of Theorem 5.2 (`(i) → (ii)`)**: if the buffered flow semigroup `T(t)`
converges strongly as `t → ∞` (even without strong connectivity or uniform rate lower bounds),
then `1 ∈ σ_p(𝔹)`. -/
theorem hasOneEigenvalue_adjOp_of_tendsto_strong_flowSemigroup
    (hstrong : ∀ x : StateSpace net,
      ∃ y : StateSpace net,
        Tendsto (fun t : ℝ ↦ (flowSemigroup net).toStronglyContinuousSemigroup.realOperator t x)
          atTop (𝓝 y)) :
    ∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w := by
  classical
  let S := (flowSemigroup net).toStronglyContinuousSemigroup
  have hstoch : IsStochasticSemigroup S := isStochasticSemigroup_flowSemigroup net
  let a := atomState net
  have ha0 : 0 ≤ a := atomState_nonneg net
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_stateSpace_eq]
    have hE : (∑' e : net.Edge, ‖a.ofLp.1 e‖) = 0 := by simp [a, atomState]
    have hB : (∑' v : net.Buf, |a.ofLp.2 v|) = 1 := by
      rw [tsum_eq_single (defaultBuf net)]
      · have h1 : a.ofLp.2 (defaultBuf net) = 1 := atomDual_atomState net
        rw [h1, abs_one]
      · intro v hv
        have h0 : a.ofLp.2 v = 0 := by
          change (lp.single (E := fun _ : net.Buf ↦ ℝ) 1 (defaultBuf net) (1 : ℝ)) v = 0
          rw [lp.single_apply_ne (E := fun _ : net.Buf ↦ ℝ) 1 (defaultBuf net) (1 : ℝ) hv]
        rw [h0, abs_zero]
    rw [hE, hB, zero_add]
  obtain ⟨y₀, hy₀⟩ := hstrong a
  have hy₀_norm : ‖y₀‖ = 1 := by
    have heq : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[atTop] fun t : ℝ ↦ ‖S.realOperator t a‖ := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
      rw [S.realOperator_def, (hstoch t.toNNReal).2 ha0, ha_norm]
    exact tendsto_nhds_unique hy₀.norm (tendsto_const_nhds.congr' heq)
  have hy₀_ne : y₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hy₀_fix : ∀ s : ℝ≥0, S s y₀ = y₀ := by
    intro s
    have h1 : Tendsto (fun t : ℝ ↦ S s (S.realOperator t a)) atTop (𝓝 (S s y₀)) :=
      ((S s).continuous.tendsto y₀).comp hy₀
    have h2 : Tendsto (fun t : ℝ ↦ S.realOperator (t + (s : ℝ)) a) atTop (𝓝 y₀) :=
      hy₀.comp (tendsto_atTop_add_const_right atTop (s : ℝ) tendsto_id)
    have hev : (fun t : ℝ ↦ S.realOperator (t + (s : ℝ)) a) =ᶠ[atTop]
        fun t : ℝ ↦ S s (S.realOperator t a) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [add_comm, S.realOperator_add_apply (s : ℝ) t s.coe_nonneg ht, S.realOperator_def,
        Real.toNNReal_coe]
    exact tendsto_nhds_unique h1 (h2.congr' hev)
  obtain ⟨hy₀_domS, hy₀_genS⟩ := (forall_map_eq_self_iff_generator_eq_zero S y₀).mp hy₀_fix
  have hgen : S.generator = flowGenerator net := flowSemigroup_generator net
  have hy₀_domA : y₀ ∈ flowDomain net := by
    rw [← flowGenerator_domain, ← hgen]; exact hy₀_domS
  have hy₀_genA : flowGenerator net ⟨y₀, hy₀_domA⟩ = 0 := by
    rw [← LinearPMap.congr_fun hgen hy₀_domS hy₀_domA, hy₀_genS]
  exact ⟨headFlux net ⟨y₀, hy₀_domA⟩,
    eigenvector_adjOp_of_ker_flowGenerator net hy₀_genA (fun h0 ↦ hy₀_ne (congrArg Subtype.val h0))⟩

/-- **Backward direction of Theorem 5.2 (`(ii) → (i)`)**: if `net` is strongly connected,
`1 ∈ σ_p(𝔹)`, and `inf_{v ∈ B} k_v > 0`, then `(flowSemigroup net)` converges strongly as
`t → ∞` to the rank-one equilibrium projection `y ↦ alNormFunctional y • fStar`. -/
theorem tendsto_strong_flowSemigroup_of_hasOneEigenvalue_adjOp
    (hconn : net.graph.IsStronglyConnected)
    (hex : ∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w)
    (hkMin : ∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v) :
    ∃ fStar : StateSpace net,
      IsQuasiInteriorPoint fStar ∧
      ‖fStar‖ = 1 ∧
      (∀ t : ℝ≥0, (flowSemigroup net) t fStar = fStar) ∧
      ∀ y : StateSpace net,
        Tendsto (fun t : ℝ ↦ (flowSemigroup net).toStronglyContinuousSemigroup.realOperator t y)
          atTop (𝓝 (NormedSpace.alNormFunctional y • fStar)) := by
  obtain ⟨fStar, hfStar_qi, hfStar_norm, _, hfStar_fix, _⟩ :=
    exists_quasiInterior_fixedPoint_flowSemigroup net hconn hex hkMin
  have hirr := isIrreducibleSemigroup_flowSemigroup net hconn hex hkMin
  refine ⟨fStar, hfStar_qi, hfStar_norm, hfStar_fix, ?_⟩
  exact tendsto_strong_of_isIrreducible_of_atomProj_hasALNorm
    (isStochasticSemigroup_flowSemigroup net) hirr hfStar_qi hfStar_norm hfStar_fix
    (atomState_nonneg net) (fun _ hf ↦ atomDual_nonneg net hf) (atomDual_atomState net)
    (fun _ hf ↦ atomDual_smul_atomState_le net hf)

/-- **Strong convergence of the buffered network flow (`Theorem 5.2`)**: let `net` be strongly
connected with a uniform positive lower bound `inf_{v ∈ B} k_v > 0`. Then `T(t)` converges
strongly as `t → ∞` if and only if `1 ∈ σ_p(𝔹)`. -/
theorem tendsto_strong_flowSemigroup_iff_hasOneEigenvalue_adjOp
    (hconn : net.graph.IsStronglyConnected)
    (hkMin : ∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v) :
    (∀ y : StateSpace net,
      ∃ z : StateSpace net,
        Tendsto (fun t : ℝ ↦ (flowSemigroup net).toStronglyContinuousSemigroup.realOperator t y)
          atTop (𝓝 z)) ↔
      (∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w) := by
  refine ⟨hasOneEigenvalue_adjOp_of_tendsto_strong_flowSemigroup net, fun hex ↦ ?_⟩
  obtain ⟨fStar, _, _, _, hlim⟩ :=
    tendsto_strong_flowSemigroup_of_hasOneEigenvalue_adjOp net hconn hex hkMin
  exact fun y ↦ ⟨NormedSpace.alNormFunctional y • fStar, hlim y⟩

/-- Specialization of `tendsto_strong_flowSemigroup_iff_hasOneEigenvalue_adjOp` to networks with
finitely many buffered vertices (`[Finite net.Buf]`), where `inf_{v ∈ B} k_v > 0` holds
automatically. -/
theorem tendsto_strong_flowSemigroup_iff_hasOneEigenvalue_adjOp_of_finite_buffered
    [Finite net.Buf] (hconn : net.graph.IsStronglyConnected) :
    (∀ y : StateSpace net,
      ∃ z : StateSpace net,
        Tendsto (fun t : ℝ ↦ (flowSemigroup net).toStronglyContinuousSemigroup.realOperator t y)
          atTop (𝓝 z)) ↔
      (∃ w : net.EdgeL1, w ≠ 0 ∧ net.adjOp w = w) := by
  apply tendsto_strong_flowSemigroup_iff_hasOneEigenvalue_adjOp net hconn
  classical
  have : Fintype net.Buf := Fintype.ofFinite net.Buf
  have : Nonempty net.Buf :=
    ⟨⟨net.buffered_nonempty.some, net.buffered_nonempty.choose_spec⟩⟩
  let s : Finset ℝ := Finset.univ.image net.rate
  have hs : s.Nonempty := Finset.univ_nonempty.image net.rate
  refine ⟨s.min' hs, ?_, fun v ↦ Finset.min'_le s _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩
  rw [gt_iff_lt, Finset.lt_min'_iff]
  rintro y hy
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  exact net.rate_pos v

end StrongConvergence

end Papers.arxiv_2404_14090

end
