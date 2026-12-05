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

public import Papers.arxiv_2404_14090.ConcreteNetworks
public import Papers.arxiv_2404_14090.FiniteNetworkDecay

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Semigroups.Generator.Uniqueness

/-!
# Operator-Norm Convergence on Finite Networks (`Theorem 5.8`) and Benchmarks

This module completes the formalization of Section 5 of Alexander Dobrick and Florian G. Martin,
*Well-posedness and long-term behaviour of buffered flows in infinite networks*
(`arXiv:2404.14090`):

1. **Quasi-compactness via Duhamel's formula (`exists_quasiCompact_flowSemigroup_of_finite`)**:
   choosing `t₁ > 0` large enough that `‖S₀(t₁)‖ ≤ 1 / 4` (via
   `exists_exp_decay_unperturbedSemigroup_of_finite`), combining Duhamel's formula
   `T(t₁) - S₀(t₁) = ∫_0^{t₁} T(t₁ - s) B S₀(s) ds` with the mass-loss bound
   `∫_0^{t₁} ‖B S₀(s) f‖ ds ≤ ‖f‖` (`alNormFunctional_flowGenerator_eq_zero`) and finite
   dimensionality of `{0} × net.BufL1`, we construct a finite-rank (hence compact) operator `K`
   with `‖(flowSemigroup net) t₁ - K‖ < 1`.
2. **Operator-norm convergence (`Theorem 5.8`, `tendsto_opNorm_flowSemigroup_of_finite`,
   `tendsto_realOperator_flowSemigroup_of_finite`)**: combining strong convergence
   (`tendsto_strong_flowSemigroup_of_hasOneEigenvalue_adjOp`), `1 ∈ σ_p(𝔹)`
   (`exists_oneEigenvalue_adjOp_of_finite`), quasi-compactness
   (`exists_quasiCompact_flowSemigroup_of_finite`), and the Yosida--Kakutani upgrade
   (`tendsto_opNorm_of_tendsto_strong_of_eventually_quasiCompact`), we obtain convergence of
   `(flowSemigroup net).realOperator t` to the rank-one equilibrium projection `P` in the
   operator-norm topology as `t → ∞`.
3. **Concrete non-vacuity benchmarks**:
   - `twoVertexBufferedNetwork_tendsto_realOperator`: operator-norm convergence on the finite
     strongly connected 2-cycle `twoVertexBufferedNetwork`.
   - `recurrentRayBufferedNetwork_tendsto_strong`: strong convergence on the infinite strongly
     connected `recurrentRayBufferedNetwork` (`V = B = ℕ`, `k_n = 1`).

## Main declarations

* `Papers.«arxiv-2404.14090».exists_quasiCompact_flowSemigroup_of_finite`
* `Papers.«arxiv-2404.14090».tendsto_opNorm_flowSemigroup_of_finite`,
  `Papers.«arxiv-2404.14090».tendsto_realOperator_flowSemigroup_of_finite` (`Theorem 5.8`)
* `Papers.«arxiv-2404.14090».twoVertexBufferedNetwork_tendsto_realOperator`
* `Papers.«arxiv-2404.14090».recurrentRayBufferedNetwork_tendsto_strong`

## Source correspondence

* Section 5 (`\label{section:long-term-behaviour-of-the-flow}`, `arXiv:2404.14090`):
  - Theorem 5.8 (`\label{theorem:norm-convergence-of-the-flow}`, lines 828–846):
    `exists_quasiCompact_flowSemigroup_of_finite`,
    `tendsto_opNorm_flowSemigroup_of_finite`, `tendsto_realOperator_flowSemigroup_of_finite`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_14090

open TauCeti.Semigroups

private lemma lp_add_apply''' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {p : ℝ≥0∞} (x y : lp E p) (i : ι) : (x + y) i = x i + y i := rfl

private lemma lp_smul_apply''' {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] {p : ℝ≥0∞} (c : ℝ) (x : lp E p) (i : ι) :
    (c • x) i = c • (x i) := rfl

private lemma finiteDimensional_lp_one_of_finite'' {ι : Type*} [Finite ι] :
    FiniteDimensional ℝ (lp (fun _ : ι ↦ ℝ) 1) := by
  cases nonempty_fintype ι
  let equiv : lp (fun _ : ι ↦ ℝ) 1 ≃ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun x ↦ (x : ι → ℝ)
      invFun := fun f ↦ ⟨f, by
        change Memℓp f 1
        rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
        exact (hasSum_fintype _).summable⟩
      map_add' := fun x y ↦ funext fun i ↦ lp_add_apply''' x y i
      map_smul' := fun c x ↦ funext fun i ↦ lp_smul_apply''' c x i
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl }
  exact equiv.symm.finiteDimensional

/-! ### Section 1: Quasi-Compactness via Duhamel's Formula and Operator-Norm Convergence -/

section NormConvergence

variable {V : Type*} [Nonempty V] [Countable V] [Finite V] (net : BufferedNetwork V)

private instance instFiniteBufOfFinite' : Finite net.Buf := by
  change Finite ↥net.buffered
  infer_instance

private def bufRangeSubmodule : Submodule ℝ (StateSpace net) where
  carrier := {y : StateSpace net | y.ofLp.1 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change (a + b).ofLp.1 = 0
    rw [WithLp.ofLp_add, Prod.fst_add, ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change c • a.ofLp.1 = 0
    rw [ha, smul_zero]

private instance instFiniteDimensionalBufRange : FiniteDimensional ℝ (bufRangeSubmodule net) := by
  have : FiniteDimensional ℝ net.BufL1 := finiteDimensional_lp_one_of_finite''
  let φ : bufRangeSubmodule net ≃ₗ[ℝ] net.BufL1 :=
    { toFun := fun y ↦ y.1.ofLp.2
      invFun := fun b ↦ ⟨WithLp.toLp 1 (0, b), rfl⟩
      left_inv := fun y ↦ Subtype.ext (congrArg (WithLp.toLp 1) (Prod.ext y.2.symm rfl))
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact φ.symm.finiteDimensional

private def integralS₀ToGraph (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    StateSpace net →L[ℝ] GraphDomain (unperturbedGenerator net) :=
  let S₀ := (unperturbedSemigroup net).toStronglyContinuousSemigroup
  have hgen := unperturbedSemigroup_generator net
  have hgen_apply : ∀ (u : StateSpace net) (hu1 : u ∈ S₀.generator.domain)
      (hu2 : u ∈ (unperturbedGenerator net).domain),
      S₀.generator ⟨u, hu1⟩ = unperturbedGenerator net ⟨u, hu2⟩ := by
    rw [hgen]; intro _ _ _; rfl
  let toLin : StateSpace net →ₗ[ℝ] GraphDomain (unperturbedGenerator net) :=
    { toFun := fun x ↦
        ⟨⟨∫ s in a..b, S₀.realOperator s x, by
          rw [← hgen, S₀.generator_domain]
          have hsub := S₀.integral_orbit_mem_domain x a
          have htot := S₀.integral_orbit_mem_domain x b
          have hint_b : IntegrableOn (fun s : ℝ ↦ S₀.realOperator s x) (Ioc 0 b) volume :=
            ((S₀.continuous_realOperator_apply x).integrableOn_Icc).mono_set Ioc_subset_Icc_self
          have hdiff : Ioc (0 : ℝ) b \ Ioc 0 a = Ioc a b := by
            ext t
            simp only [Set.mem_sdiff, mem_Ioc, not_and_or, not_lt, not_le]
            constructor
            · rintro ⟨⟨_, htb⟩, hlt | hgt⟩
              · linarith
              · exact ⟨hgt, htb⟩
            · rintro ⟨hta, htb⟩
              exact ⟨⟨ha.trans_lt hta, htb⟩, Or.inr hta⟩
          have heq : (∫ s in a..b, S₀.realOperator s x) =
              (∫ s in Ioc 0 b, S₀.realOperator s x) - ∫ s in Ioc 0 a, S₀.realOperator s x := by
            rw [intervalIntegral.integral_of_le hab,
              ← setIntegral_sdiff measurableSet_Ioc hint_b (Ioc_subset_Ioc_right hab), hdiff]
          rw [heq]
          exact S₀.domain.sub_mem htot hsub⟩⟩
      map_add' := fun x y ↦ GraphDomain.ext (by
        simp only [GraphDomain.coe_add, map_add]
        exact intervalIntegral.integral_add
          ((S₀.continuous_realOperator_apply x).intervalIntegrable a b)
          ((S₀.continuous_realOperator_apply y).intervalIntegrable a b))
      map_smul' := fun c x ↦ GraphDomain.ext (by
        simp only [GraphDomain.coe_smul, RingHom.id_apply, map_smul]
        exact intervalIntegral.integral_smul c _) }
  toLin.mkContinuous ((b - a) + 2) fun x ↦ by
    rw [GraphDomain.norm_def, GraphDomain.coe_mk]
    have hval_bound : ‖∫ s in a..b, S₀.realOperator s x‖ ≤ (b - a) * ‖x‖ := by
      calc ‖∫ s in a..b, S₀.realOperator s x‖
          ≤ ‖x‖ * |b - a| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
              ((S₀.realOperator s).le_opNorm x).trans
                ((mul_le_mul_of_nonneg_right ((unperturbedSemigroup net).contracting_real s)
                  (norm_nonneg x)).trans_eq (one_mul _))
        _ = (b - a) * ‖x‖ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm]
    have hint_b : IntegrableOn (fun s : ℝ ↦ S₀.realOperator s x) (Ioc 0 b) volume :=
      ((S₀.continuous_realOperator_apply x).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hdiff : Ioc (0 : ℝ) b \ Ioc 0 a = Ioc a b := by
      ext t
      simp only [Set.mem_sdiff, mem_Ioc, not_and_or, not_lt, not_le]
      constructor
      · rintro ⟨⟨_, htb⟩, hlt | hgt⟩
        · linarith
        · exact ⟨hgt, htb⟩
      · rintro ⟨hta, htb⟩
        exact ⟨⟨ha.trans_lt hta, htb⟩, Or.inr hta⟩
    have heq : (∫ s in a..b, S₀.realOperator s x) =
        (∫ s in Ioc 0 b, S₀.realOperator s x) - ∫ s in Ioc 0 a, S₀.realOperator s x := by
      rw [intervalIntegral.integral_of_le hab,
        ← setIntegral_sdiff measurableSet_Ioc hint_b (Ioc_subset_Ioc_right hab), hdiff]
    have hgen_eq : (unperturbedGenerator net)
        ⟨∫ s in a..b, S₀.realOperator s x, by
          rw [← hgen, S₀.generator_domain, heq]
          exact S₀.domain.sub_mem (S₀.integral_orbit_mem_domain x b)
            (S₀.integral_orbit_mem_domain x a)⟩ =
        S₀.realOperator b x - S₀.realOperator a x := by
      have h1 := S₀.generator_integral_orbit x b
      have h2 := S₀.generator_integral_orbit x a
      have hg1 : (unperturbedGenerator net)
          ⟨∫ s in Ioc 0 b, S₀.realOperator s x,
            by rw [← hgen, S₀.generator_domain]; exact S₀.integral_orbit_mem_domain x b⟩ =
          S₀.realOperator b x - x :=
        (hgen_apply _ _ _).symm.trans h1
      have hg2 : (unperturbedGenerator net)
          ⟨∫ s in Ioc 0 a, S₀.realOperator s x,
            by rw [← hgen, S₀.generator_domain]; exact S₀.integral_orbit_mem_domain x a⟩ =
          S₀.realOperator a x - x :=
        (hgen_apply _ _ _).symm.trans h2
      have hsub_dom : (⟨∫ s in a..b, S₀.realOperator s x, by
          rw [← hgen, S₀.generator_domain, heq]
          exact S₀.domain.sub_mem (S₀.integral_orbit_mem_domain x b)
            (S₀.integral_orbit_mem_domain x a)⟩ : (unperturbedGenerator net).domain) =
          ⟨∫ s in Ioc 0 b, S₀.realOperator s x,
            by rw [← hgen, S₀.generator_domain]; exact S₀.integral_orbit_mem_domain x b⟩ -
          ⟨∫ s in Ioc 0 a, S₀.realOperator s x,
            by rw [← hgen, S₀.generator_domain]; exact S₀.integral_orbit_mem_domain x a⟩ :=
        Subtype.ext heq
      rw [hsub_dom, (unperturbedGenerator net).map_sub, hg1, hg2]
      abel
    have hgen_bound : ‖S₀.realOperator b x - S₀.realOperator a x‖ ≤ 2 * ‖x‖ := by
      have hb_x : ‖S₀.realOperator b x‖ ≤ ‖x‖ :=
        ((S₀.realOperator b).le_opNorm x).trans
          ((mul_le_mul_of_nonneg_right ((unperturbedSemigroup net).contracting_real b)
            (norm_nonneg x)).trans_eq (one_mul _))
      have ha_x : ‖S₀.realOperator a x‖ ≤ ‖x‖ :=
        ((S₀.realOperator a).le_opNorm x).trans
          ((mul_le_mul_of_nonneg_right ((unperturbedSemigroup net).contracting_real a)
            (norm_nonneg x)).trans_eq (one_mul _))
      calc ‖S₀.realOperator b x - S₀.realOperator a x‖
          ≤ ‖S₀.realOperator b x‖ + ‖S₀.realOperator a x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ + ‖x‖ := add_le_add hb_x ha_x
        _ = 2 * ‖x‖ := by ring
    dsimp only [toLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hgen_eq]
    linarith

private lemma continuous_realOperator_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (T : ContractionSemigroup X) (t₁ : ℝ) {f : ℝ → X} (hf : Continuous f) :
    Continuous (fun s : ℝ ↦ T.realOperator (t₁ - s) (f s)) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
    ((T.continuous_realOperator_apply (f s₀)).continuousAt (x := t₁ - s₀)) (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
    (hf.continuousAt (x := s₀)) (ε / 2) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs ↦ ?_⟩
  rw [dist_eq_norm]
  have hsp : T.realOperator (t₁ - s) (f s) - T.realOperator (t₁ - s₀) (f s₀) =
      T.realOperator (t₁ - s) (f s - f s₀) +
        (T.realOperator (t₁ - s) (f s₀) - T.realOperator (t₁ - s₀) (f s₀)) := by
    rw [map_sub]; abel
  have h1 : ‖T.realOperator (t₁ - s) (f s - f s₀)‖ < ε / 2 := by
    calc ‖T.realOperator (t₁ - s) (f s - f s₀)‖
        ≤ ‖T.realOperator (t₁ - s)‖ * ‖f s - f s₀‖ := (T.realOperator _).le_opNorm _
      _ ≤ 1 * ‖f s - f s₀‖ :=
          mul_le_mul_of_nonneg_right (T.contracting_real _) (norm_nonneg _)
      _ = dist (f s) (f s₀) := by rw [one_mul, dist_eq_norm]
      _ < ε / 2 := hδ₂ (hs.trans_le (min_le_right _ _))
  have h2 : ‖T.realOperator (t₁ - s) (f s₀) - T.realOperator (t₁ - s₀) (f s₀)‖ < ε / 2 := by
    rw [← dist_eq_norm]
    refine hδ₁ (x := t₁ - s) ?_
    rw [Real.dist_eq, show t₁ - s - (t₁ - s₀) = -(s - s₀) by ring, abs_neg]
    exact hs.trans_le (min_le_left _ _)
  rw [hsp]
  exact (norm_add_le _ _).trans_lt (by linarith)

omit [Finite V] in
private lemma unperturbedOrbit_mem_domain (s : ℝ) (x : flowDomain net) :
    (unperturbedSemigroup net).realOperator s x ∈ (unperturbedGenerator net).domain := by
  let S₀ := (unperturbedSemigroup net).toStronglyContinuousSemigroup
  have hfS : (x : StateSpace net) ∈ S₀.domain := by
    rw [← S₀.generator_domain, unperturbedSemigroup_generator]; exact x.2
  change S₀.realOperator s x ∈ (unperturbedGenerator net).domain
  rw [← unperturbedSemigroup_generator net, S₀.generator_domain]
  exact S₀.realOperator_mem_domain hfS

private def unperturbedOrbitGraph (x : flowDomain net) (s : ℝ) :
    GraphDomain (unperturbedGenerator net) :=
  ⟨⟨(unperturbedSemigroup net).realOperator s x, unperturbedOrbit_mem_domain net s x⟩⟩

omit [Finite V] in
private lemma continuous_unperturbedOrbitGraph (x : flowDomain net) :
    Continuous (unperturbedOrbitGraph net x) := by
  let S₀ := (unperturbedSemigroup net).toStronglyContinuousSemigroup
  have hS₀_gen : S₀.generator = unperturbedGenerator net := unperturbedSemigroup_generator net
  have hS₀_gen_apply : ∀ (u : StateSpace net) (hu1 : u ∈ S₀.generator.domain)
      (hu2 : u ∈ (unperturbedGenerator net).domain),
      S₀.generator ⟨u, hu1⟩ = unperturbedGenerator net ⟨u, hu2⟩ := by
    rw [hS₀_gen]; intro _ _ _; rfl
  rw [continuous_iff_continuousAt]
  intro s₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hfS : (x : StateSpace net) ∈ S₀.domain := by
    rw [← S₀.generator_domain, hS₀_gen]; exact x.2
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.continuousAt_iff.mp
    ((S₀.continuous_realOperator_apply x).continuousAt (x := s₀)) (ε / 2) (by positivity)
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.continuousAt_iff.mp
    ((S₀.continuous_realOperator_apply (unperturbedGenerator net x)).continuousAt (x := s₀))
    (ε / 2) (by positivity)
  refine ⟨min d₁ d₂, lt_min hd₁_pos hd₂_pos, fun s hs ↦ ?_⟩
  rw [dist_eq_norm, GraphDomain.norm_def, GraphDomain.coe_sub]
  have hcomm : ∀ r : ℝ,
      (unperturbedGenerator net) ⟨S₀.realOperator r x, unperturbedOrbit_mem_domain net r x⟩ =
        S₀.realOperator r (unperturbedGenerator net x) := by
    intro r
    have hc := S₀.realOperator_generator_map (s := r) ⟨x, hfS⟩
    rw [hS₀_gen_apply (x : StateSpace net) _ x.2,
      hS₀_gen_apply (S₀.realOperator r x) _ (unperturbedOrbit_mem_domain net r x)] at hc
    exact hc
  have hval_sub :
      (unperturbedGenerator net)
        (unperturbedOrbitGraph net x s - unperturbedOrbitGraph net x s₀).val =
        S₀.realOperator s (unperturbedGenerator net x) -
          S₀.realOperator s₀ (unperturbedGenerator net x) := by
    rw [GraphDomain.val_sub, (unperturbedGenerator net).map_sub]
    dsimp only [unperturbedOrbitGraph]
    rw [hcomm s, hcomm s₀]
  rw [hval_sub]
  have hd_s := hd₁ (hs.trans_le (min_le_left d₁ d₂))
  have hd_g := hd₂ (hs.trans_le (min_le_right d₁ d₂))
  rw [dist_eq_norm] at hd_s hd_g
  dsimp only [unperturbedOrbitGraph]
  linarith

omit [Finite V] in
private lemma duhamel_flowSemigroup_sub_unperturbed {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (x : flowDomain net) :
    (flowSemigroup net).realOperator t₁ x - (unperturbedSemigroup net).realOperator t₁ x =
      ∫ s in (0 : ℝ)..t₁,
        (flowSemigroup net).realOperator (t₁ - s)
          (bufferInflowGraphCLM net (unperturbedOrbitGraph net x s)) := by
  let T := (flowSemigroup net).toStronglyContinuousSemigroup
  let S₀ := (unperturbedSemigroup net).toStronglyContinuousSemigroup
  have hT_gen : T.generator = flowGenerator net := flowSemigroup_generator net
  have hS₀_gen : S₀.generator = unperturbedGenerator net := unperturbedSemigroup_generator net
  have hT_gen_apply : ∀ (u : StateSpace net) (hu1 : u ∈ T.generator.domain)
      (hu2 : u ∈ (flowGenerator net).domain),
      T.generator ⟨u, hu1⟩ = flowGenerator net ⟨u, hu2⟩ := by
    rw [hT_gen]; intro _ _ _; rfl
  have hS₀_gen_apply : ∀ (u : StateSpace net) (hu1 : u ∈ S₀.generator.domain)
      (hu2 : u ∈ (unperturbedGenerator net).domain),
      S₀.generator ⟨u, hu1⟩ = unperturbedGenerator net ⟨u, hu2⟩ := by
    rw [hS₀_gen]; intro _ _ _; rfl
  let g : ℝ → StateSpace net := fun s ↦ T.realOperator (t₁ - s) (S₀.realOperator s x)
  let dg : ℝ → StateSpace net := fun s ↦
    -(T.realOperator (t₁ - s) (bufferInflowGraphCLM net (unperturbedOrbitGraph net x s)))
  have hg_cont : ContinuousOn g (Icc 0 t₁) :=
    (continuous_realOperator_comp (flowSemigroup net) t₁
      (S₀.continuous_realOperator_apply x)).continuousOn
  have hdg_cont : ContinuousOn dg (Icc 0 t₁) :=
    ((continuous_realOperator_comp (flowSemigroup net) t₁
      ((bufferInflowGraphCLM net).continuous.comp
        (continuous_unperturbedOrbitGraph net x))).neg).continuousOn
  have hg_deriv : ∀ s ∈ Ioo (0 : ℝ) t₁, HasDerivWithinAt g (dg s) (Set.Ioi s) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hst : 0 < t₁ - s := sub_pos.mpr hs.2
    let y : StateSpace net := S₀.realOperator s x
    have hy_dom : y ∈ flowDomain net := unperturbedOrbit_mem_domain net s x
    have hyT : y ∈ T.domain := by
      rw [← T.generator_domain, hT_gen, flowGenerator_domain]; exact hy_dom
    have hpsi : HasDerivAt (fun u : ℝ ↦ T.realOperator u y)
        (T.realOperator (t₁ - s) (flowGenerator net ⟨y, hy_dom⟩)) (t₁ - s) := by
      have h1 := T.realOperator_hasDerivWithinAt_Ici ⟨y, hyT⟩ hst.le
      rw [T.realOperator_generator_map ⟨y, hyT⟩, hT_gen_apply y _ hy_dom] at h1
      exact h1.hasDerivAt (Ici_mem_nhds hst)
    have houter : HasDerivAt (fun u : ℝ ↦ T.realOperator (t₁ - u) y)
        (-(T.realOperator (t₁ - s) (flowGenerator net ⟨y, hy_dom⟩))) s := by
      have hlin : HasDerivAt (fun u : ℝ ↦ t₁ - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub t₁
      have hcomp := HasDerivAt.scomp (𝕜 := ℝ) s hpsi hlin
      simpa only [Function.comp_def, neg_smul, one_smul] using hcomp
    have hquot : Tendsto (fun u : ℝ ↦
        (u - s)⁻¹ • (S₀.realOperator (u - s) y - y))
        (𝓝[>] s) (𝓝 (unperturbedGenerator net ⟨y, hy_dom⟩)) := by
      have hyS₀ : y ∈ S₀.domain := by
        rw [← S₀.generator_domain, hS₀_gen]; exact hy_dom
      have hq := S₀.generator_tendsto_comp_sub_const ⟨y, hyS₀⟩ s
      have hge : S₀.generator ⟨y, by rw [S₀.generator_domain]; exact hyS₀⟩ =
          unperturbedGenerator net ⟨y, hy_dom⟩ := hS₀_gen_apply y _ hy_dom
      rwa [hge] at hq
    have hquot_push : Tendsto (fun u : ℝ ↦
        T.realOperator (t₁ - u) ((u - s)⁻¹ • (S₀.realOperator (u - s) y - y)))
        (𝓝[>] s) (𝓝 (T.realOperator (t₁ - s) (unperturbedGenerator net ⟨y, hy_dom⟩))) := by
      let z₀ : StateSpace net := unperturbedGenerator net ⟨y, hy_dom⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
        ((T.continuous_realOperator_apply z₀).continuousAt (x := t₁ - s)) (ε / 2) (by positivity)
      have hq_ev := (Metric.tendsto_nhds.mp hquot) (ε / 2) (by positivity)
      have ht_ev : ∀ᶠ u : ℝ in 𝓝[>] s, dist (t₁ - u) (t₁ - s) < δ₁ := by
        have hcont_t : Tendsto (fun u : ℝ ↦ t₁ - u) (𝓝[>] s) (𝓝 (t₁ - s)) :=
          ((continuous_sub_left t₁).tendsto s).mono_left nhdsWithin_le_nhds
        exact (Metric.tendsto_nhds.mp hcont_t) δ₁ hδ₁_pos
      filter_upwards [hq_ev, ht_ev] with u huq hut
      rw [dist_eq_norm]
      have hsp :
          T.realOperator (t₁ - u) ((u - s)⁻¹ • (S₀.realOperator (u - s) y - y)) -
            T.realOperator (t₁ - s) z₀ =
          T.realOperator (t₁ - u) ((u - s)⁻¹ • (S₀.realOperator (u - s) y - y) - z₀) +
            (T.realOperator (t₁ - u) z₀ - T.realOperator (t₁ - s) z₀) := by
        rw [map_sub]; abel
      have h1 : ‖T.realOperator (t₁ - u) ((u - s)⁻¹ • (S₀.realOperator (u - s) y - y) - z₀)‖ <
          ε / 2 := by
        calc ‖T.realOperator (t₁ - u) ((u - s)⁻¹ • (S₀.realOperator (u - s) y - y) - z₀)‖
            ≤ ‖T.realOperator (t₁ - u)‖ *
              ‖(u - s)⁻¹ • (S₀.realOperator (u - s) y - y) - z₀‖ :=
              (T.realOperator _).le_opNorm _
          _ ≤ 1 * ‖(u - s)⁻¹ • (S₀.realOperator (u - s) y - y) - z₀‖ :=
              mul_le_mul_of_nonneg_right ((flowSemigroup net).contracting_real _) (norm_nonneg _)
          _ = dist ((u - s)⁻¹ • (S₀.realOperator (u - s) y - y)) z₀ := by
              rw [one_mul, dist_eq_norm]
          _ < ε / 2 := huq
      have h2 : ‖T.realOperator (t₁ - u) z₀ - T.realOperator (t₁ - s) z₀‖ < ε / 2 := by
        rw [← dist_eq_norm]; exact hδ₁ (x := t₁ - u) hut
      rw [hsp]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hwithin := S₀.hasDerivWithinAt_apply_realOperator_of_tendsto
      (fun u ↦ T.realOperator (t₁ - u)) (x : StateSpace net) hs0 hquot_push
      (houter.hasDerivWithinAt (s := Set.Ici s))
    have hdg_eq : T.realOperator (t₁ - s) (unperturbedGenerator net ⟨y, hy_dom⟩) +
        -(T.realOperator (t₁ - s) (flowGenerator net ⟨y, hy_dom⟩)) = dg s := by
      rw [← map_neg, ← map_add]
      change T.realOperator (t₁ - s)
          (unperturbedGenerator net (unperturbedOrbitGraph net x s).val +
            -(flowGenerator net (unperturbedOrbitGraph net x s).val)) =
        -(T.realOperator (t₁ - s) (bufferInflowGraphCLM net (unperturbedOrbitGraph net x s)))
      rw [← map_neg]
      congr 1
      have hsplit := flowGenerator_apply_eq_add net (unperturbedOrbitGraph net x s).val
      have hB : bufferInflowGraphCLM net (unperturbedOrbitGraph net x s) =
          bufferInflowPerturbation net (unperturbedOrbitGraph net x s).val := rfl
      rw [hB, hsplit, neg_add, ← add_assoc, add_neg_cancel, zero_add]
    rw [hdg_eq] at hwithin
    exact hwithin.mono Set.Ioi_subset_Ici_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₁
    hg_cont hg_deriv (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht₁]))
  dsimp only [g, dg] at hftc
  rw [intervalIntegral.integral_neg, sub_self, sub_zero,
    T.realOperator_zero_apply, S₀.realOperator_zero_apply] at hftc
  dsimp only [T, S₀] at hftc
  exact ((neg_eq_iff_eq_neg.mp hftc).trans (neg_sub _ _)).symm

omit [Finite V] in
private lemma integral_norm_bufferInflow_le_norm {t₁ : ℝ} (ht₁ : 0 ≤ t₁)
    (f : flowDomain net) (hf : 0 ≤ (f : StateSpace net)) :
    (∫ s in (0 : ℝ)..t₁,
      ‖bufferInflowGraphCLM net (unperturbedOrbitGraph net f s)‖) ≤ ‖(f : StateSpace net)‖ := by
  let S₀ := (unperturbedSemigroup net).toStronglyContinuousSemigroup
  have hS₀_gen : S₀.generator = unperturbedGenerator net := unperturbedSemigroup_generator net
  have hS₀_gen_apply : ∀ (u : StateSpace net) (hu1 : u ∈ S₀.generator.domain)
      (hu2 : u ∈ (unperturbedGenerator net).domain),
      S₀.generator ⟨u, hu1⟩ = unperturbedGenerator net ⟨u, hu2⟩ := by
    rw [hS₀_gen]; intro _ _ _; rfl
  let ψ : ℝ → ℝ := fun s ↦ NormedSpace.alNormFunctional (S₀.realOperator s f)
  have hψ_cont : ContinuousOn ψ (Icc 0 t₁) :=
    ((NormedSpace.alNormFunctional : StateSpace net →L[ℝ] ℝ).continuous.comp
      (S₀.continuous_realOperator_apply f)).continuousOn
  have hψ_deriv : ∀ s ∈ Ioo (0 : ℝ) t₁,
      HasDerivAt ψ (-‖bufferInflowGraphCLM net (unperturbedOrbitGraph net f s)‖) s := by
    intro s hs
    have hfS₀ : (f : StateSpace net) ∈ S₀.domain := by
      rw [← S₀.generator_domain, hS₀_gen]; exact f.2
    have horb : HasDerivAt (fun r : ℝ ↦ S₀.realOperator r f)
        (S₀.generator ⟨S₀.realOperator s f, by
          rw [S₀.generator_domain]; exact S₀.realOperator_mem_domain hfS₀⟩) s :=
      (S₀.realOperator_hasDerivWithinAt_Ici ⟨f, hfS₀⟩ hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    have h1 : HasDerivAt ψ
        ((NormedSpace.alNormFunctional : StateSpace net →L[ℝ] ℝ)
          (S₀.generator ⟨S₀.realOperator s f, by
            rw [S₀.generator_domain]; exact S₀.realOperator_mem_domain hfS₀⟩)) s :=
      (NormedSpace.alNormFunctional : StateSpace net →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s horb
    have hdom_s : S₀.realOperator s f ∈ flowDomain net := unperturbedOrbit_mem_domain net s f
    have horb_eq : ⟨S₀.realOperator s f, hdom_s⟩ = (unperturbedOrbitGraph net f s).val := rfl
    rw [hS₀_gen_apply (S₀.realOperator s f) _ hdom_s, horb_eq] at h1
    have h0 := alNormFunctional_flowGenerator_eq_zero net (unperturbedOrbitGraph net f s).val
    rw [flowGenerator_apply_eq_add net (unperturbedOrbitGraph net f s).val, map_add] at h0
    have hB_nn : 0 ≤ bufferInflowGraphCLM net (unperturbedOrbitGraph net f s) :=
      isPositive_bufferInflowGraphCLM net (unperturbedOrbitGraph net f s)
        (by
          change 0 ≤ (unperturbedSemigroup net).realOperator s f
          rw [S₀.realOperator_def]
          exact (isPositiveSemigroup_unperturbedSemigroup net) s.toNNReal hf)
    have hB_norm : NormedSpace.alNormFunctional
        (bufferInflowGraphCLM net (unperturbedOrbitGraph net f s)) =
        ‖bufferInflowGraphCLM net (unperturbedOrbitGraph net f s)‖ :=
      NormedSpace.alNormFunctional_apply_of_nonneg hB_nn
    have hB_eq : NormedSpace.alNormFunctional
        (unperturbedGenerator net (unperturbedOrbitGraph net f s).val) =
        -‖bufferInflowGraphCLM net (unperturbedOrbitGraph net f s)‖ := by
      have hB' : bufferInflowGraphCLM net (unperturbedOrbitGraph net f s) =
          bufferInflowPerturbation net (unperturbedOrbitGraph net f s).val := rfl
      rw [← hB'] at h0
      linarith
    rwa [hB_eq] at h1
  have hnorm_cont : ContinuousOn (fun s : ℝ ↦
      -‖bufferInflowGraphCLM net (unperturbedOrbitGraph net f s)‖) (Icc 0 t₁) :=
    (((bufferInflowGraphCLM net).continuous.comp
      (continuous_unperturbedOrbitGraph net f)).norm.neg).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₁
    hψ_cont hψ_deriv (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le ht₁]))
  rw [intervalIntegral.integral_neg] at hftc
  dsimp only [ψ] at hftc
  rw [S₀.realOperator_zero_apply, NormedSpace.alNormFunctional_apply_of_nonneg hf] at hftc
  have h_end_nn : 0 ≤ NormedSpace.alNormFunctional (S₀.realOperator t₁ f) := by
    rw [NormedSpace.alNormFunctional_apply_of_nonneg]
    · exact norm_nonneg _
    · rw [S₀.realOperator_def]
      exact (isPositiveSemigroup_unperturbedSemigroup net) t₁.toNNReal hf
  linarith

/-- **Quasi-compactness of the buffered flow semigroup on finite strongly connected networks**:
when `V` is finite and `net.graph.IsStronglyConnected`, there exist `t₁ > 0` and a compact
(in fact finite-rank) operator `K` on `StateSpace net` such that
`‖(flowSemigroup net) t₁ - K‖ < 1`. -/
theorem exists_quasiCompact_flowSemigroup_of_finite
    (hconn : net.graph.IsStronglyConnected) :
    ∃ t₁ : ℝ≥0, 0 < t₁ ∧
      ∃ K : StateSpace net →L[ℝ] StateSpace net,
        IsCompactOperator K ∧ ‖(flowSemigroup net) t₁ - K‖ < 1 := by
  obtain ⟨C, α₀, hC_ge1, hα₀_pos, hS₀_decay⟩ :=
    exists_exp_decay_unperturbedSemigroup_of_finite net hconn
  let t₁Real : ℝ := (Real.log (16 * C) + 1) / α₀
  have ht₁_pos : 0 < t₁Real := by
    have hlog : 0 < Real.log (16 * C) := Real.log_pos (by linarith)
    positivity
  let t₁ : ℝ≥0 := ⟨t₁Real, ht₁_pos.le⟩
  have hS₀_t₁ :
      ‖(unperturbedSemigroup net).toStronglyContinuousSemigroup.realOperator t₁Real‖ ≤ 1 / 4 := by
    have h1 := hS₀_decay t₁Real ht₁_pos.le
    have harg : -α₀ * t₁Real = -(Real.log (16 * C) + 1) := by
      dsimp only [t₁Real]
      field_simp
    have hexp_le : Real.exp (-α₀ * t₁Real) ≤ (16 * C)⁻¹ := by
      rw [harg, Real.exp_neg, Real.exp_add]
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hpos : 0 < 16 * C := by linarith
      rw [Real.exp_log hpos]
      exact inv_anti₀ hpos (by nlinarith)
    calc ‖(unperturbedSemigroup net).toStronglyContinuousSemigroup.realOperator t₁Real‖
        ≤ C * Real.exp (-α₀ * t₁Real) := h1
      _ ≤ C * (16 * C)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (by linarith)
      _ = 1 / 16 := by field_simp
      _ ≤ 1 / 4 := by norm_num
  let T := (flowSemigroup net).toStronglyContinuousSemigroup
  let S₀ := (unperturbedSemigroup net).toStronglyContinuousSemigroup
  have hcomp_prod :
      IsCompact (Icc (0 : ℝ) t₁Real ×ˢ Metric.closedBall (0 : bufRangeSubmodule net) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  let evMap : ℝ × bufRangeSubmodule net → StateSpace net := fun p ↦ T.realOperator p.1 p.2.1
  have hev_cont : ContinuousOn evMap
      (Icc (0 : ℝ) t₁Real ×ˢ Metric.closedBall (0 : bufRangeSubmodule net) 1) := by
    rw [Metric.continuousOn_iff]
    intro p _ ε hε
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp
      ((T.continuous_realOperator_apply p.2.1).continuousAt (x := p.1)) (ε / 2) (by positivity)
    refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (by positivity), fun q _ hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    rw [dist_eq_norm]
    have hsplit : evMap q - evMap p =
        T.realOperator q.1 (q.2.1 - p.2.1) +
          (T.realOperator q.1 p.2.1 - T.realOperator p.1 p.2.1) := by
      dsimp only [evMap]; rw [map_sub]; abel
    have h1 : ‖T.realOperator q.1 (q.2.1 - p.2.1)‖ ≤ dist q.2 p.2 := by
      calc ‖T.realOperator q.1 (q.2.1 - p.2.1)‖
          ≤ ‖T.realOperator q.1‖ * ‖q.2.1 - p.2.1‖ := (T.realOperator _).le_opNorm _
        _ ≤ 1 * ‖q.2.1 - p.2.1‖ :=
            mul_le_mul_of_nonneg_right ((flowSemigroup net).contracting_real q.1) (norm_nonneg _)
        _ = dist q.2 p.2 := by rw [one_mul, ← dist_eq_norm, Subtype.dist_eq]
    have h2 : dist (T.realOperator q.1 p.2.1) (T.realOperator p.1 p.2.1) < ε / 2 :=
      hδ₁ (hq.1.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at h2
    rw [hsplit]
    have hq2 : dist q.2 p.2 < ε / 2 := hq.2.trans_le (min_le_right _ _)
    linarith [norm_add_le (T.realOperator q.1 (q.2.1 - p.2.1))
      (T.realOperator q.1 p.2.1 - T.realOperator p.1 p.2.1)]
  have hunif := hcomp_prod.uniformContinuousOn_of_continuous hev_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δu, hδu_pos, hδu⟩ := hunif (1 / 16) (by norm_num)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t₁Real / δu)
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let h : ℝ := t₁Real / (N : ℝ)
  have hh_pos : 0 < h := div_pos ht₁_pos hN_pos
  have hh_lt_δu : h < δu := by
    rw [div_lt_iff₀ hN_pos]
    have hlt : t₁Real < (N₀ : ℝ) * δu := (div_lt_iff₀ hδu_pos).mp hN₀
    have hle : (N₀ : ℝ) * δu ≤ (N : ℝ) * δu :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left N₀ 1)) hδu_pos.le
    linarith
  let B_graph : GraphDomain (unperturbedGenerator net) →L[ℝ] bufRangeSubmodule net :=
    let toLin : GraphDomain (unperturbedGenerator net) →ₗ[ℝ] bufRangeSubmodule net :=
      { toFun := fun g ↦ ⟨bufferInflowGraphCLM net g, rfl⟩
        map_add' := fun g₁ g₂ ↦ Subtype.ext (map_add (bufferInflowGraphCLM net) g₁ g₂)
        map_smul' := fun c g ↦ Subtype.ext (map_smul (bufferInflowGraphCLM net) c g) }
    toLin.mkContinuous ‖bufferInflowGraphCLM net‖ fun g ↦ (bufferInflowGraphCLM net).le_opNorm g
  let incBuf : bufRangeSubmodule net →L[ℝ] StateSpace net :=
    (bufRangeSubmodule net).subtypeL
  let K_term : ℕ → StateSpace net →L[ℝ] StateSpace net := fun j ↦
    (T.realOperator (t₁Real - (j : ℝ) * h)).comp
      (incBuf.comp (B_graph.comp
        (integralS₀ToGraph net ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)
          (by positivity) (by gcongr; norm_num))))
  let K : StateSpace net →L[ℝ] StateSpace net := ∑ j ∈ Finset.range N, K_term j
  have hK_compact : IsCompactOperator K := by
    dsimp only [K]
    refine Finset.sum_induction (fun j : ℕ ↦ K_term j)
      (fun Op ↦ IsCompactOperator (Op : StateSpace net → StateSpace net))
      (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      (isCompactOperator_zero : IsCompactOperator (0 : StateSpace net → StateSpace net))
      fun j _ ↦ ?_
    have hid : IsCompactOperator (_root_.id : bufRangeSubmodule net → bufRangeSubmodule net) :=
      (isCompactOperator_id_iff_finiteDimensional
        (𝕜 := ℝ) (E := bufRangeSubmodule net)).mpr inferInstance
    have hB_comp : IsCompactOperator B_graph := hid.comp_clm B_graph
    exact ((hB_comp.comp_clm _).clm_comp incBuf).clm_comp _
  have hrem_dom : ∀ f : flowDomain net, 0 ≤ (f : StateSpace net) →
      ‖(T.realOperator t₁Real - S₀.realOperator t₁Real - K) f‖ ≤
        (1 / 16) * ‖(f : StateSpace net)‖ := by
    intro f hf
    let B_val : ℝ → StateSpace net :=
      fun s ↦ bufferInflowGraphCLM net (unperturbedOrbitGraph net f s)
    have hB_cont : Continuous B_val :=
      (bufferInflowGraphCLM net).continuous.comp (continuous_unperturbedOrbitGraph net f)
    have hK_eq : K f = ∑ j ∈ Finset.range N,
        ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
          T.realOperator (t₁Real - (j : ℝ) * h) (B_val s) := by
      dsimp only [K, K_term]
      rw [sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      have ha_le : (j : ℝ) * h ≤ (((j + 1 : ℕ) : ℝ) * h) := by gcongr; norm_num
      have hcomm1 : B_graph (integralS₀ToGraph net ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)
          (by positivity) ha_le f) =
          ⟨∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), B_val s, by
            change (∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), B_val s).ofLp.1 = 0
            let fstCLM : StateSpace net →L[ℝ] lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 :=
              let toLin : StateSpace net →ₗ[ℝ] lp (fun _ : net.Edge ↦ EdgeFuncSpace) 1 :=
                { toFun := fun z ↦ z.ofLp.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
              toLin.mkContinuous 1 fun z ↦ by
                change ‖z.ofLp.1‖ ≤ 1 * ‖z‖
                rw [one_mul]
                simp only [WithLp.prod_norm_eq_add (by norm_num : 0 < (1 : ℝ≥0∞).toReal),
                  ENNReal.toReal_one, Real.rpow_one, one_div_one]
                exact le_add_of_nonneg_right (norm_nonneg _)
            have h1 := fstCLM.intervalIntegral_comp_comm
              (μ := volume) (a := (j : ℝ) * h) (b := ((j + 1 : ℕ) : ℝ) * h)
              (hB_cont.intervalIntegrable ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h))
            change fstCLM (∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), B_val s) = 0
            rw [← h1]
            have hzero : (fun s : ℝ ↦ fstCLM (B_val s)) = fun _ ↦ 0 := funext fun _ ↦ rfl
            rw [hzero, intervalIntegral.integral_zero]⟩ := by
        have : CompleteSpace (GraphDomain (unperturbedGenerator net)) :=
          GraphDomain.completeSpace (isClosed_of_resolventSet_nonempty
            ⟨1, (mem_resolventSet_and_isPositive_resolvent_unperturbedGenerator net zero_lt_one).1⟩)
        have hint_eq :
            integralS₀ToGraph net ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)
              (by positivity) ha_le f =
            ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), unperturbedOrbitGraph net f s := by
          apply GraphDomain.ext
          change ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
              graphInclusion (unperturbedGenerator net) (unperturbedOrbitGraph net f s) =
            graphInclusion (unperturbedGenerator net)
              (∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), unperturbedOrbitGraph net f s)
          exact (graphInclusion (unperturbedGenerator net)).intervalIntegral_comp_comm
            (μ := volume) (a := (j : ℝ) * h) (b := ((j + 1 : ℕ) : ℝ) * h)
            ((continuous_unperturbedOrbitGraph net f).intervalIntegrable
              ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h))
        apply Subtype.ext
        change bufferInflowGraphCLM net (integralS₀ToGraph net ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)
          (by positivity) ha_le f) = ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), B_val s
        rw [hint_eq]
        exact ((bufferInflowGraphCLM net).intervalIntegral_comp_comm
          (μ := volume) (a := (j : ℝ) * h) (b := ((j + 1 : ℕ) : ℝ) * h)
          ((continuous_unperturbedOrbitGraph net f).intervalIntegrable
            ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h))).symm
      rw [hcomm1]
      exact ((T.realOperator (t₁Real - (j : ℝ) * h)).intervalIntegral_comp_comm
        (μ := volume) (a := (j : ℝ) * h) (b := ((j + 1 : ℕ) : ℝ) * h)
        (hB_cont.intervalIntegrable ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h))).symm
    have hc_prod : Continuous (fun s : ℝ ↦ T.realOperator (t₁Real - s) (B_val s)) :=
      continuous_realOperator_comp (flowSemigroup net) t₁Real hB_cont
    have hsplit_int :
        (∫ s in (0 : ℝ)..t₁Real, T.realOperator (t₁Real - s) (B_val s)) =
        ∑ j ∈ Finset.range N,
          ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), T.realOperator (t₁Real - s) (B_val s) := by
      have h0 : ((0 : ℕ) : ℝ) * h = 0 := by simp
      have hN_eq : (N : ℝ) * h = t₁Real := by dsimp only [h]; field_simp
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (μ := volume) (f := fun s : ℝ ↦ T.realOperator (t₁Real - s) (B_val s))
        (a := fun j : ℕ ↦ (j : ℝ) * h) (n := N) fun j _ ↦ hc_prod.intervalIntegrable _ _
      rw [h0, hN_eq] at hadj
      exact hadj.symm
    have hsub_eq :
        (T.realOperator t₁Real - S₀.realOperator t₁Real - K) f =
        ∑ j ∈ Finset.range N,
          ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
            (T.realOperator (t₁Real - s) (B_val s) -
              T.realOperator (t₁Real - (j : ℝ) * h) (B_val s)) := by
      simp only [sub_apply]
      rw [duhamel_flowSemigroup_sub_unperturbed net ht₁_pos.le f,
        hsplit_int, hK_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc2 : Continuous (fun s : ℝ ↦ T.realOperator (t₁Real - (j : ℝ) * h) (B_val s)) :=
        (T.realOperator (t₁Real - (j : ℝ) * h)).continuous.comp hB_cont
      exact (intervalIntegral.integral_sub
        (hc_prod.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)).symm
    rw [hsub_eq]
    have hterm_le : ∀ j ∈ Finset.range N,
        ‖∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
          (T.realOperator (t₁Real - s) (B_val s) -
            T.realOperator (t₁Real - (j : ℝ) * h) (B_val s))‖ ≤
        ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), (1 / 16 : ℝ) * ‖B_val s‖ := by
      intro j hj
      have hj_lt : j < N := Finset.mem_range.mp hj
      have ha_le : (j : ℝ) * h ≤ (((j + 1 : ℕ) : ℝ) * h) := by gcongr; norm_num
      have hb_le_t₁ : (((j + 1 : ℕ) : ℝ) * h) ≤ t₁Real := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hj_lt)
        calc (((j + 1 : ℕ) : ℝ) * h) ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
          _ = t₁Real := by dsimp only [h]; field_simp
      refine intervalIntegral.norm_integral_le_of_norm_le ha_le ?_
        ((hB_cont.norm.const_mul (1 / 16 : ℝ)).intervalIntegrable _ _)
      refine Eventually.of_forall fun s hs ↦ ?_
      by_cases hB0 : ‖B_val s‖ = 0
      · have hBz : B_val s = 0 := norm_eq_zero.mp hB0
        simp [hBz]
      · have hB_pos : 0 < ‖B_val s‖ := (norm_nonneg _).lt_of_ne' hB0
        let y₁ : bufRangeSubmodule net :=
          ⟨‖B_val s‖⁻¹ • B_val s, (bufRangeSubmodule net).smul_mem _ (rfl : (B_val s).ofLp.1 = 0)⟩
        have hy₁_mem : y₁ ∈ Metric.closedBall (0 : bufRangeSubmodule net) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          change ‖‖B_val s‖⁻¹ • B_val s‖ ≤ 1
          rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hB0]
        have hs_le_t₁ : s ≤ t₁Real := hs.2.trans hb_le_t₁
        have hp₁ : (t₁Real - s, y₁) ∈
            Icc (0 : ℝ) t₁Real ×ˢ Metric.closedBall (0 : bufRangeSubmodule net) 1 :=
          ⟨⟨by linarith, by linarith [hs.1, show (0 : ℝ) ≤ (j : ℝ) * h by positivity]⟩, hy₁_mem⟩
        have hp₂ : (t₁Real - (j : ℝ) * h, y₁) ∈
            Icc (0 : ℝ) t₁Real ×ˢ Metric.closedBall (0 : bufRangeSubmodule net) 1 :=
          ⟨⟨by linarith [hb_le_t₁, ha_le], by linarith [show (0 : ℝ) ≤ (j : ℝ) * h by positivity]⟩,
            hy₁_mem⟩
        have hdist_lt : dist (t₁Real - s, y₁) (t₁Real - (j : ℝ) * h, y₁) < δu := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          have habs : |(t₁Real - s) - (t₁Real - (j : ℝ) * h)| = s - (j : ℝ) * h := by
            rw [show (t₁Real - s) - (t₁Real - (j : ℝ) * h) = -(s - (j : ℝ) * h) by ring,
              abs_neg, abs_of_pos (sub_pos.mpr hs.1)]
          rw [habs]
          have hsub_le : s - (j : ℝ) * h ≤ h := by
            have h1 : (((j + 1 : ℕ) : ℝ) * h) = (j : ℝ) * h + h := by push_cast; ring
            linarith [hs.2]
          exact hsub_le.trans_lt hh_lt_δu
        have hclose := hδu (t₁Real - s, y₁) hp₁ (t₁Real - (j : ℝ) * h, y₁) hp₂ hdist_lt
        rw [dist_eq_norm] at hclose
        have hscale :
            T.realOperator (t₁Real - s) (B_val s) -
              T.realOperator (t₁Real - (j : ℝ) * h) (B_val s) =
            ‖B_val s‖ • (evMap (t₁Real - s, y₁) - evMap (t₁Real - (j : ℝ) * h, y₁)) := by
          dsimp only [evMap, y₁]
          rw [smul_sub]
          congr 1 <;> rw [← map_smul, smul_inv_smul₀ hB0]
        rw [hscale, norm_smul, Real.norm_of_nonneg hB_pos.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hclose.le hB_pos.le
    calc ‖∑ j ∈ Finset.range N,
          ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
            (T.realOperator (t₁Real - s) (B_val s) -
              T.realOperator (t₁Real - (j : ℝ) * h) (B_val s))‖
        ≤ ∑ j ∈ Finset.range N,
            ‖∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h),
              (T.realOperator (t₁Real - s) (B_val s) -
                T.realOperator (t₁Real - (j : ℝ) * h) (B_val s))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range N,
            ∫ s in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), (1 / 16 : ℝ) * ‖B_val s‖ :=
          Finset.sum_le_sum hterm_le
      _ = ∫ s in (0 : ℝ)..t₁Real, (1 / 16 : ℝ) * ‖B_val s‖ := by
          have h0 : ((0 : ℕ) : ℝ) * h = 0 := by simp
          have hN_eq : (N : ℝ) * h = t₁Real := by dsimp only [h]; field_simp
          have hadj := intervalIntegral.sum_integral_adjacent_intervals
            (μ := volume) (f := fun s : ℝ ↦ (1 / 16 : ℝ) * ‖B_val s‖)
            (a := fun j : ℕ ↦ (j : ℝ) * h) (n := N) fun j _ ↦
              (hB_cont.norm.const_mul (1 / 16 : ℝ)).intervalIntegrable _ _
          rw [h0, hN_eq] at hadj
          exact hadj
      _ = (1 / 16 : ℝ) * ∫ s in (0 : ℝ)..t₁Real, ‖B_val s‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (1 / 16 : ℝ) * ‖(f : StateSpace net)‖ :=
          mul_le_mul_of_nonneg_left
            (integral_norm_bufferInflow_le_norm net ht₁_pos.le f hf) (by norm_num)
  let Rem : StateSpace net →L[ℝ] StateSpace net :=
    T.realOperator t₁Real - S₀.realOperator t₁Real - K
  have hS₀_gb : S₀.HasGrowthBound 0 1 :=
    S₀.hasGrowthBound_of_bound le_rfl fun t _ ↦ by
      rw [zero_mul, Real.exp_zero, mul_one]
      exact (unperturbedSemigroup net).contracting_real t
  have hS₀_pos : IsPositiveSemigroup S₀ := isPositiveSemigroup_unperturbedSemigroup net
  have hS₀_gen : S₀.generator = unperturbedGenerator net := unperturbedSemigroup_generator net
  have hrem_pos : ∀ x : StateSpace net, 0 ≤ x → ‖Rem x‖ ≤ (1 / 16) * ‖x‖ := by
    intro x hx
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
    exact le_of_tendsto_of_tendsto
      (Rem.continuous.norm.tendsto x |>.comp hxn_lim)
      ((continuous_const.mul continuous_norm).tendsto x |>.comp hxn_lim)
      (Eventually.of_forall fun n ↦ hrem_dom ⟨xn n, hxn_dom n⟩ (hxn_nn n))
  have hrem_norm : ‖Rem‖ ≤ 1 / 16 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    have hdecomp : x = x⁺ - x⁻ := (posPart_sub_negPart x).symm
    have habs_eq : |x| = x⁺ + x⁻ := (posPart_add_negPart x).symm
    have hnorm_sum : ‖x⁺‖ + ‖x⁻‖ = ‖x‖ := by
      have h1 : ‖x⁺ + x⁻‖ = ‖x⁺‖ + ‖x⁻‖ :=
        HasALNorm.norm_add_eq_add (posPart_nonneg x) (negPart_nonneg x)
      rw [← h1, ← habs_eq, norm_abs_eq_norm]
    calc ‖Rem x‖ = ‖Rem (x⁺ - x⁻)‖ := by conv_lhs => rw [hdecomp]
      _ = ‖Rem x⁺ - Rem x⁻‖ := by rw [map_sub]
      _ ≤ ‖Rem x⁺‖ + ‖Rem x⁻‖ := norm_sub_le _ _
      _ ≤ (1 / 16) * ‖x⁺‖ + (1 / 16) * ‖x⁻‖ :=
          add_le_add (hrem_pos x⁺ (posPart_nonneg x)) (hrem_pos x⁻ (negPart_nonneg x))
      _ = (1 / 16) * (‖x⁺‖ + ‖x⁻‖) := by ring
      _ = (1 / 16) * ‖x‖ := by rw [hnorm_sum]
  refine ⟨t₁, ht₁_pos, K, hK_compact, ?_⟩
  have heq_op : (flowSemigroup net) t₁ - K = Rem + S₀.realOperator t₁Real := by
    ext z
    dsimp only [Rem, t₁, T, S₀]
    rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.realOperator_def]
    have hnn : t₁Real.toNNReal = ⟨t₁Real, ht₁_pos.le⟩ := Real.toNNReal_of_nonneg ht₁_pos.le
    rw [hnn]
    change (flowSemigroup net) ⟨t₁Real, ht₁_pos.le⟩ z - K z =
      ((flowSemigroup net) ⟨t₁Real, ht₁_pos.le⟩ z -
        (unperturbedSemigroup net) ⟨t₁Real, ht₁_pos.le⟩ z - K z) +
        (unperturbedSemigroup net) ⟨t₁Real, ht₁_pos.le⟩ z
    abel
  rw [heq_op]
  calc ‖Rem + S₀.realOperator t₁Real‖
      ≤ ‖Rem‖ + ‖S₀.realOperator t₁Real‖ := norm_add_le _ _
    _ ≤ 1 / 16 + 1 / 4 := add_le_add hrem_norm hS₀_t₁
    _ < 1 := by norm_num

/-- **Operator-norm convergence of the buffered network flow (`Theorem 5.8`)**: when `V` is finite
and `net.graph.IsStronglyConnected`, there exists a unit-norm quasi-interior fixed point `fStar` of
`flowSemigroup net` such that
`‖(flowSemigroup net).realOperator t - P‖ → 0` as `t → ∞`, where `P y = alNormFunctional y • fStar`
is the rank-one equilibrium projection. -/
theorem tendsto_opNorm_flowSemigroup_of_finite
    (hconn : net.graph.IsStronglyConnected) :
    ∃ (fStar : StateSpace net) (P : StateSpace net →L[ℝ] StateSpace net),
      IsQuasiInteriorPoint fStar ∧
      ‖fStar‖ = 1 ∧
      (∀ t : ℝ≥0, (flowSemigroup net) t fStar = fStar) ∧
      (∀ y : StateSpace net, P y = NormedSpace.alNormFunctional y • fStar) ∧
      Tendsto (fun t : ℝ ↦
        ‖(flowSemigroup net).toStronglyContinuousSemigroup.realOperator t - P‖) atTop (𝓝 0) := by
  classical
  let : Fintype net.Buf := Fintype.ofFinite net.Buf
  have : Nonempty net.Buf :=
    ⟨⟨net.buffered_nonempty.some, net.buffered_nonempty.choose_spec⟩⟩
  let kSet : Finset ℝ := Finset.univ.image net.rate
  have hkSet : kSet.Nonempty := Finset.univ_nonempty.image net.rate
  have hkMin : ∃ kMin > 0, ∀ v : net.Buf, kMin ≤ net.rate v := by
    refine ⟨kSet.min' hkSet, ?_,
      fun v ↦ Finset.min'_le kSet _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))⟩
    rw [gt_iff_lt, Finset.lt_min'_iff]
    rintro y hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    exact net.rate_pos v
  obtain ⟨fStar, hfStar_qi, hfStar_norm, hfStar_fix, hstrong⟩ :=
    tendsto_strong_flowSemigroup_of_hasOneEigenvalue_adjOp net hconn
      (exists_oneEigenvalue_adjOp_of_finite net) hkMin
  let P : StateSpace net →L[ℝ] StateSpace net :=
    (NormedSpace.alNormFunctional : StateSpace net →L[ℝ] ℝ).smulRight fStar
  have hP_apply : ∀ y : StateSpace net, P y = NormedSpace.alNormFunctional y • fStar :=
    fun _ ↦ ContinuousLinearMap.smulRight_apply
  have hid : IsCompactOperator (_root_.id : ℝ → ℝ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := ℝ)).mpr inferInstance
  have hP_compact : IsCompactOperator P :=
    (hid.comp_clm (NormedSpace.alNormFunctional : StateSpace net →L[ℝ] ℝ)).clm_comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight fStar)
  have hstoch := isStochasticSemigroup_flowSemigroup net
  have hPS : ∀ t : ℝ≥0,
      P ∘L (flowSemigroup net).toStronglyContinuousSemigroup t = P ∧
      (flowSemigroup net).toStronglyContinuousSemigroup t ∘L P = P := by
    intro t
    refine ⟨?_, ?_⟩
    · ext y
      change NormedSpace.alNormFunctional ((flowSemigroup net) t y) • fStar =
        NormedSpace.alNormFunctional y • fStar
      have hfix := DFunLike.congr_fun
        ((isStochasticOperator_iff_alNormFunctional ((flowSemigroup net) t)).mp (hstoch t)).2 y
      rw [ContinuousLinearMap.comp_apply] at hfix
      rw [hfix]
    · ext y
      change (flowSemigroup net) t (NormedSpace.alNormFunctional y • fStar) =
        NormedSpace.alNormFunctional y • fStar
      rw [map_smul, hfStar_fix t]
  have hqc := exists_quasiCompact_flowSemigroup_of_finite net hconn
  refine ⟨fStar, P, hfStar_qi, hfStar_norm, hfStar_fix, hP_apply, ?_⟩
  exact tendsto_opNorm_of_tendsto_strong_of_eventually_quasiCompact
    (fun t ↦ (flowSemigroup net).contracting t) hP_compact hPS hstrong hqc

/-- Operator-topology form of **Theorem 5.8**: `(flowSemigroup net).realOperator t → P` in
`StateSpace net →L[ℝ] StateSpace net` as `t → ∞`. -/
theorem tendsto_realOperator_flowSemigroup_of_finite
    (hconn : net.graph.IsStronglyConnected) :
    ∃ P : StateSpace net →L[ℝ] StateSpace net,
      Tendsto (fun t : ℝ ↦ (flowSemigroup net).toStronglyContinuousSemigroup.realOperator t)
        atTop (𝓝 P) := by
  obtain ⟨_, P, _, _, _, _, hlim⟩ := tendsto_opNorm_flowSemigroup_of_finite net hconn
  exact ⟨P, tendsto_iff_norm_sub_tendsto_zero.mpr hlim⟩

end NormConvergence

/-! ### Section 2: Non-Vacuity Benchmarks on Finite and Infinite Networks -/

section ConcreteConvergenceBenchmarks

/-- **Finite network benchmark for Theorem 5.8**: on `twoVertexBufferedNetwork`, the buffered
flow semigroup converges in operator norm as `t → ∞` to a rank-one equilibrium projection. -/
theorem twoVertexBufferedNetwork_tendsto_realOperator :
    ∃ P : StateSpace twoVertexBufferedNetwork →L[ℝ] StateSpace twoVertexBufferedNetwork,
      Tendsto (fun t : ℝ ↦
        (flowSemigroup twoVertexBufferedNetwork).toStronglyContinuousSemigroup.realOperator t)
        atTop (𝓝 P) :=
  tendsto_realOperator_flowSemigroup_of_finite twoVertexBufferedNetwork
    isStronglyConnected_twoVertexBufferedNetwork

/-- **Infinite network benchmark for Theorem 5.2**: on `recurrentRayBufferedNetwork (fun _ ↦ 1) _`
(`V = B = ℕ`, `k_n = 1`), the buffered flow semigroup converges strongly as `t → ∞`. -/
theorem recurrentRayBufferedNetwork_tendsto_strong :
    let net := recurrentRayBufferedNetwork (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    ∀ y : StateSpace net,
      ∃ z : StateSpace net,
        Tendsto (fun t : ℝ ↦ (flowSemigroup net).toStronglyContinuousSemigroup.realOperator t y)
          atTop (𝓝 z) := by
  let net := recurrentRayBufferedNetwork (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  refine (tendsto_strong_flowSemigroup_iff_hasOneEigenvalue_adjOp net
    (isStronglyConnected_recurrentRayBufferedNetwork _ _)
    ⟨(1 : ℝ), zero_lt_one, ?_⟩).mpr
    (exists_fixedPoint_recurrentRayBufferedNetwork _ _)
  intro v
  simp [net]

end ConcreteConvergenceBenchmarks

end Papers.arxiv_2404_14090

end
