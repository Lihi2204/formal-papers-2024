module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Richard Heusdens, Jun Pang,
   Qiongxiu Li, "Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss",
   arXiv:2409.10226 (v1), https://arxiv.org/abs/2409.10226. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2409_10226.Dynamics

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Information-Theoretic Privacy Guarantee (Theorem 1)

This module formalizes Section III.B and Appendix A (`\label{thm.1}`, `\label{pf.thm1}`) of Yu,
Heusdens, Pang, and Li, *Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss*
(`arXiv:2409.10226v1`).

Specifically, under mutual independence of the initial secrets and dual variables and the
no-exchange condition (`\eqref{eq:cond}`) across all honest nodes $j \in \mathcal{V}_h$, we prove:
1. Exact mutual-information reduction (`theorem_1_mutualInfo_eq`):
   $$I_P\bigl(S_i;\, \mathcal{O}\bigr) = I_P\Bigl(S_i;\, Z_{i|i'}^{(0)} + \frac{1}{2} c S_i\Bigr).$$
2. Non-asymptotic Gaussian upper bound (`mutualInfoRV_add_scaled_gaussianReal_le`) and asymptotic
   vanishing (`theorem_1_tendsto_zero`, `theorem_1_toReal_tendsto_zero`) as the dummy dual noise
   standard deviation $\sigma_z \to \infty$ whenever $S_i \in L^2(P)$ and $c \ne 0$:
   $$\lim_{\sigma_z \to \infty} I_P\bigl(S_i;\, \mathcal{O}(\sigma_z)\bigr) = 0.$$

## Main declarations

* `Papers.«arxiv-2409.10226».initDualState`: constructs `DualState V` from edge-indexed initial
  regular duals and vertex-indexed initial dummy duals.
* `Papers.«arxiv-2409.10226».mutualInfoRV_eq_of_indepFun_rest`: mutual-information invariance
  $I_P(X; (M, R)) = I_P(X; M)$ when $(X, M) \perp\!\!\!\perp_P R$.
* `Papers.«arxiv-2409.10226».iIndepFun.indepFun_subtypes`: disjoint index blocks of a mutually
  independent finite family are independent.
* `Papers.«arxiv-2409.10226».theorem_1_mutualInfo_eq`: exact identity
  $I_P(S_i; \mathcal{O}) = I_P(S_i; Z_{i|i'}^{(0)} + \frac{1}{2} c S_i)$.
* `Papers.«arxiv-2409.10226».mutualInfoRV_add_scaled_gaussianReal_le`: non-asymptotic Gaussian
  mutual-information bound
  $I_P(S_i; Z_{i|i'}^{(0)} + \frac{1}{2} c S_i) \le \frac{1}{2}\log(1 + \mathrm{Var}_P[S_i] /
  (2\sigma_z / c)^2)$.
* `Papers.«arxiv-2409.10226».theorem_1_tendsto_zero`,
  `Papers.«arxiv-2409.10226».theorem_1_toReal_tendsto_zero`: asymptotic vanishing
  $\lim_{\sigma_z \to \infty} I_P(S_i; \mathcal{O}(\sigma_z)) = 0$.

## Source correspondence

* Section III.B & Appendix A (Theorem 1): `theorem_1_mutualInfo_eq`,
  `mutualInfoRV_add_scaled_gaussianReal_le`, `theorem_1_tendsto_zero`,
  `theorem_1_toReal_tendsto_zero`. Note that `theorem_1_mutualInfo_eq` and
  `theorem_1_tendsto_zero` quantify `noExchangeCond` (Eq. (11)) over all honest nodes
  `j : isCorrupt j = false` (as required by Appendix A, step `(c)`), and `theorem_1_tendsto_zero`
  adds `MemLp (S i) 2 P` and the Gaussian law `hlaw_i` (from Section IV) so the AWGN upper bound
  is finite and vanishes as $\sigma_z \to \infty$.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set SimpleGraph
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_10226

/-! ### Auxiliary Information-Theoretic and Independence Lemmas -/

section AuxLemmas

/-- Adjoining an auxiliary random variable `R` independent of `(X, M)` leaves the mutual
information between `X` and `M` unchanged: $I_P(X; (M, R)) = I_P(X; M)$. -/
theorem mutualInfoRV_eq_of_indepFun_rest {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {M : Ω → β} {R : Ω → γ}
    (hX : Measurable X) (hM : Measurable M) (hR : Measurable R)
    (hindep : (fun ω ↦ (X ω, M ω)) ⟂ᵢ[P] R) :
    mutualInfoRV X (fun ω ↦ (M ω, R ω)) P = mutualInfoRV X M P := by
  refine le_antisymm ?_ ?_
  · let e : (α × β) × γ ≃ᵐ α × (β × γ) := MeasurableEquiv.prodAssoc
    have hjoint : P.map (fun ω ↦ (X ω, (M ω, R ω))) =
        ((P.map (fun ω ↦ (X ω, M ω))).prod (P.map R)).map e := by
      have hind := (indepFun_iff_map_prod_eq_prod_map_map
        (hX.prodMk hM).aemeasurable hR.aemeasurable).mp hindep
      rw [← hind, Measure.map_map e.measurable ((hX.prodMk hM).prodMk hR)]
      rfl
    have hfst : (P.map (fun ω ↦ (X ω, (M ω, R ω)))).fst = P.map X :=
      Measure.fst_map_prodMk hX (hM.prodMk hR)
    have hsnd : (P.map (fun ω ↦ (X ω, (M ω, R ω)))).snd = (P.map M).prod (P.map R) := by
      rw [Measure.snd_map_prodMk hX (hM.prodMk hR),
        (indepFun_iff_map_prod_eq_prod_map_map hM.aemeasurable hR.aemeasurable).mp
          (hindep.comp measurable_snd measurable_id)]
    have hprod : ((P.map X).prod (P.map M)).prod (P.map R) =
        ((P.map X).prod ((P.map M).prod (P.map R))).map e.symm := by
      refine Measure.ext_prod fun {s t} hs ht ↦ ?_
      rw [Measure.map_apply e.symm.measurable (hs.prod ht), Measure.prod_prod,
        Measure.prod_apply (e.symm.measurable (hs.prod ht))]
      have hsec : ∀ a : α,
          ((P.map M).prod (P.map R)) (Prod.mk a ⁻¹' (⇑e.symm ⁻¹' (s ×ˢ t))) =
            (P.map M) (Prod.mk a ⁻¹' s) * (P.map R) t := fun a ↦ by
        have hpre : Prod.mk a ⁻¹' (⇑e.symm ⁻¹' (s ×ˢ t)) = (Prod.mk a ⁻¹' s) ×ˢ t := by
          ext ⟨b, c⟩
          simp [e, MeasurableEquiv.prodAssoc]
        rw [hpre, Measure.prod_prod]
      simp_rw [hsec]
      rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs),
        ← Measure.prod_apply hs, mul_comm]
    have hprod' : (P.map X).prod ((P.map M).prod (P.map R)) =
        (((P.map X).prod (P.map M)).prod (P.map R)).map e := by
      rw [hprod]
      exact e.symm.map_symm_map.symm
    rw [mutualInfoRV_def, mutualInfo_def, mutualInfoRV_def, mutualInfo_def,
      hfst, hsnd, hjoint, hprod']
    refine (klDiv_map_le _ _ e.measurable).trans_eq ?_
    rw [klDiv_prod_eq_mutualInfo_add, mutualInfo_prod, zero_add,
      Measure.fst_prod, Measure.snd_prod, klDiv_self, add_zero,
      Measure.fst_map_prodMk hX hM, Measure.snd_map_prodMk hX hM]
  · have hle := mutualInfoRV_comp_le (P := P) hX.aemeasurable (hM.prodMk hR).aemeasurable
      measurable_id measurable_fst
    have hid : (id ∘ X) = X := rfl
    have hfst_id : (Prod.fst ∘ fun ω ↦ (M ω, R ω)) = M := rfl
    rwa [hid, hfst_id] at hle

/-- Any two disjoint coordinate blocks of a mutually independent finite family of measurable
random variables are independent. -/
theorem iIndepFun.indepFun_subtypes {ι Ω α : Type*} [Finite ι]
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    {X : ι → Ω → α} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    {S T : Set ι} (hdisj : Disjoint S T) :
    (fun ω (i : S) ↦ X i.1 ω) ⟂ᵢ[P] (fun ω (j : T) ↦ X j.1 ω) := by
  classical
  have := Fintype.ofFinite ι
  have hfin := hindep.indepFun_finset S.toFinset T.toFinset (Set.disjoint_toFinset.mpr hdisj) hX
  exact hfin.comp
    (measurable_pi_iff.mpr fun i : S ↦
      measurable_pi_apply (⟨i.1, Set.mem_toFinset.mpr i.2⟩ : S.toFinset))
    (measurable_pi_iff.mpr fun j : T ↦
      measurable_pi_apply (⟨j.1, Set.mem_toFinset.mpr j.2⟩ : T.toFinset))

end AuxLemmas

/-! ### Exact Mutual Information Reduction (`\label{thm.1}` Part I) -/

section ExactReduction

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Assemble a `DualState V` from edge-indexed initial regular duals and vertex-indexed initial
dummy duals. -/
@[expose] def initDualState (G : SimpleGraph V) [DecidableRel G.Adj]
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → ℝ)
    (z₀_regDum z₀_dumReg : V → ℝ) : DualState V where
  zReg u v := if h : G.Adj u v then z₀_reg ⟨(u, v), h⟩ else 0
  zRegDum := z₀_regDum
  zDumReg := z₀_dumReg

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma initDualState_zReg (G : SimpleGraph V) [DecidableRel G.Adj]
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → ℝ)
    (z₀_regDum z₀_dumReg : V → ℝ) {u v : V} (h : G.Adj u v) :
    (initDualState G z₀_reg z₀_regDum z₀_dumReg).zReg u v = z₀_reg ⟨(u, v), h⟩ := by
  simp [initDualState, h]

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma initDualState_zRegDum (G : SimpleGraph V) [DecidableRel G.Adj]
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → ℝ)
    (z₀_regDum z₀_dumReg : V → ℝ) :
    (initDualState G z₀_reg z₀_regDum z₀_dumReg).zRegDum = z₀_regDum :=
  rfl

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma initDualState_zDumReg (G : SimpleGraph V) [DecidableRel G.Adj]
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → ℝ)
    (z₀_regDum z₀_dumReg : V → ℝ) :
    (initDualState G z₀_reg z₀_regDum z₀_dumReg).zDumReg = z₀_dumReg :=
  rfl

/-- Index type for all initial random variables `(S_j)_{j ∈ V}`, `(Z_{j|j'}^{(0)})_{j ∈ V}`,
`(Z_{j'|j}^{(0)})_{j ∈ V}`, and `(Z_{u|v}^{(0)})_{(u,v) ∈ E}`. -/
abbrev InitVarIndex (V : Type*) (G : SimpleGraph V) : Type _ :=
  V ⊕ V ⊕ V ⊕ {e : V × V // G.Adj e.1 e.2}

/-- Pack all initial secrets and dual variables into a single indexed family on
`InitVarIndex V G`. -/
@[expose] def packInitVars (G : SimpleGraph V)
    (S : V → ℝ) (z₀_regDum z₀_dumReg : V → ℝ)
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → ℝ) :
    InitVarIndex V G → ℝ
  | Sum.inl j => S j
  | Sum.inr (Sum.inl j) => z₀_regDum j
  | Sum.inr (Sum.inr (Sum.inl j)) => z₀_dumReg j
  | Sum.inr (Sum.inr (Sum.inr e)) => z₀_reg e

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma packInitVars_inl (G : SimpleGraph V) (S : V → ℝ) (z₀_regDum z₀_dumReg : V → ℝ)
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → ℝ) (j : V) :
    packInitVars G S z₀_regDum z₀_dumReg z₀_reg (Sum.inl j) = S j :=
  rfl

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma packInitVars_inr_inl (G : SimpleGraph V) (S : V → ℝ) (z₀_regDum z₀_dumReg : V → ℝ)
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → ℝ) (j : V) :
    packInitVars G S z₀_regDum z₀_dumReg z₀_reg (Sum.inr (Sum.inl j)) = z₀_regDum j :=
  rfl

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma packInitVars_inr_inr_inl (G : SimpleGraph V) (S : V → ℝ) (z₀_regDum z₀_dumReg : V → ℝ)
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → ℝ) (j : V) :
    packInitVars G S z₀_regDum z₀_dumReg z₀_reg (Sum.inr (Sum.inr (Sum.inl j))) = z₀_dumReg j :=
  rfl

omit [Fintype V] [LinearOrder V] in
@[simp]
lemma packInitVars_inr_inr_inr (G : SimpleGraph V) (S : V → ℝ) (z₀_regDum z₀_dumReg : V → ℝ)
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → ℝ) (e : {e : V × V // G.Adj e.1 e.2}) :
    packInitVars G S z₀_regDum z₀_dumReg z₀_reg (Sum.inr (Sum.inr (Sum.inr e))) = z₀_reg e :=
  rfl

private def splitHonest (isCorrupt : V → Bool) (i : V) (hi : isCorrupt i = false) :
    ({j : V // isCorrupt j = false} → ℝ) ≃ᵐ
      ℝ × ({j : {j : V // isCorrupt j = false} // j.1 ≠ i} → ℝ) where
  toEquiv :=
    { toFun := fun f ↦ (f ⟨i, hi⟩, fun j ↦ f j.1)
      invFun := fun p j ↦ if h : j.1 = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun f ↦ by
        ext j
        by_cases h : j.1 = i
        · have hj : j = ⟨i, hi⟩ := Subtype.ext h
          subst hj
          simp
        · simp [h]
      right_inv := fun p ↦ by
        ext
        · simp
        · rename_i j
          simp [j.2] }
  measurable_toFun :=
    (measurable_pi_apply (⟨i, hi⟩ : {j : V // isCorrupt j = false})).prodMk
      (measurable_pi_iff.mpr fun j : {j : {j : V // isCorrupt j = false} // j.1 ≠ i} ↦
        measurable_pi_apply j.1)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    change Measurable fun p : ℝ × ({j : {j : V // isCorrupt j = false} // j.1 ≠ i} → ℝ) ↦
      if h : j.1 = i then p.1 else p.2 ⟨j, h⟩
    by_cases h : j.1 = i
    · simp only [dite_eq_left h]
      exact measurable_fst
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply (⟨j, h⟩ : {j : {j : V // isCorrupt j = false} // j.1 ≠ i})).comp
        measurable_snd

/-- **Theorem 1 (Part I — Exact Mutual Information Reduction, `\label{thm.1}`)**:
Suppose `c ≠ 0`, all initial secrets and dual variables are mutually independent (`iIndepFun`), and
the no-exchange condition (`\eqref{eq:cond}`) holds at every honest node $j \in \mathcal{V}_h$
throughout iterations $0 \le t \le t_{\max}$. Then for every honest node $i \in \mathcal{V}_h$,
$$I_P\bigl(S_i;\, \mathcal{O}\bigr) = I_P\Bigl(S_i;\, Z_{i|i'}^{(0)} + \frac{1}{2} c S_i\Bigr).$$ -/
theorem theorem_1_mutualInfo_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph V) [DecidableRel G.Adj] (isCorrupt : V → Bool)
    {c : ℝ} (hc : c ≠ 0) (tMax : ℕ) {i : V} (hi : isCorrupt i = false)
    (S : V → Ω → ℝ) (z₀_regDum z₀_dumReg : V → Ω → ℝ)
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → Ω → ℝ)
    (hS : ∀ j, Measurable (S j))
    (hRegDum : ∀ j, Measurable (z₀_regDum j))
    (hDumReg : ∀ j, Measurable (z₀_dumReg j))
    (hReg : ∀ e, Measurable (z₀_reg e))
    (hindep : iIndepFun (fun idx ω ↦
      packInitVars G (fun j ↦ S j ω) (fun j ↦ z₀_regDum j ω) (fun j ↦ z₀_dumReg j ω)
        (fun e ↦ z₀_reg e ω) idx) P)
    (hhonest : ∀ ω : Ω, ∀ j : V, isCorrupt j = false → ∀ t ≤ tMax,
      noExchangeCond G c (fun v ↦ S v ω)
        (dualIter G c (fun v ↦ S v ω)
          (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω)
            (fun v ↦ z₀_dumReg v ω)) t) j) :
    mutualInfoRV (S i)
      (fun ω ↦ adversaryObs G isCorrupt c tMax (fun v ↦ S v ω)
        (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω)
          (fun v ↦ z₀_dumReg v ω))) P =
      mutualInfoRV (S i) (fun ω ↦ z₀_regDum i ω + (1 / 2 : ℝ) * c * S i ω) P := by
  let obs : Ω → AdversaryObs V G isCorrupt tMax := fun ω ↦
    adversaryObs G isCorrupt c tMax (fun v ↦ S v ω)
      (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω) (fun v ↦ z₀_dumReg v ω))
  let suff : Ω → SufficientStatistic V G isCorrupt := fun ω ↦
    sufficientStatistic G isCorrupt c (fun v ↦ S v ω)
      (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω) (fun v ↦ z₀_dumReg v ω))
  let masked : Ω → ℝ := fun ω ↦ z₀_regDum i ω + (1 / 2 : ℝ) * c * S i ω
  have hsuff_meas : Measurable suff := by
    dsimp only [suff]
    simp only [sufficientStatistic_def, initDualState_zRegDum, initDualState_zDumReg]
    refine Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ hS j.1)
      (Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ (hRegDum j.1).prodMk (hDumReg j.1))
        (Measurable.prodMk (measurable_pi_iff.mpr fun e ↦ ?_)
          (measurable_pi_iff.mpr fun j ↦ ?_)))
    · simp only [initDualState_zReg _ _ _ _ e.2]
      exact hReg e
    · exact (hRegDum j.1).add (measurable_const.mul (hS j.1))
  have hobs_eq : obs = reconstructObs G isCorrupt c tMax ∘ suff := by
    funext ω
    exact (reconstructObs_eq_adversaryObs G isCorrupt hc tMax (fun v ↦ S v ω)
      (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω) (fun v ↦ z₀_dumReg v ω))
      (hhonest ω)).symm
  have hmasked_eq : masked = extractMaskedSecret G isCorrupt c tMax i ∘ obs := by
    funext ω
    exact (extractMaskedSecret_eq G isCorrupt hc tMax i (fun v ↦ S v ω)
      (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω)
        (fun v ↦ z₀_dumReg v ω))).symm
  have hobs_meas : Measurable obs := by
    rw [hobs_eq]
    exact (measurable_reconstructObs G isCorrupt c tMax).comp hsuff_meas
  have h1 : mutualInfoRV (S i) masked P ≤ mutualInfoRV (S i) obs P := by
    rw [hmasked_eq]
    have hle := mutualInfoRV_comp_le (P := P) (hS i).aemeasurable hobs_meas.aemeasurable
      measurable_id (measurable_extractMaskedSecret G isCorrupt c tMax i)
    simpa [Function.comp_def] using hle
  have h2 : mutualInfoRV (S i) obs P ≤ mutualInfoRV (S i) suff P := by
    rw [hobs_eq]
    have hle := mutualInfoRV_comp_le (P := P) (hS i).aemeasurable hsuff_meas.aemeasurable
      measurable_id (measurable_reconstructObs G isCorrupt c tMax)
    simpa [Function.comp_def] using hle
  -- Decompose `suff` measurably into `(masked, rest)` and use independence from `rest`.
  let restType :=
    ({j : V // isCorrupt j = true} → ℝ) ×
    ({j : V // isCorrupt j = true} → ℝ × ℝ) ×
    ({e : V × V // G.Adj e.1 e.2} → ℝ) ×
    ({j : {j : V // isCorrupt j = false} // j.1 ≠ i} → ℝ)
  let eSuff : SufficientStatistic V G isCorrupt ≃ᵐ ℝ × restType :=
    { toEquiv :=
        { toFun := fun w ↦
            ((splitHonest isCorrupt i hi w.2.2.2).1,
             (w.1, w.2.1, w.2.2.1, (splitHonest isCorrupt i hi w.2.2.2).2))
          invFun := fun p ↦
            (p.2.1, p.2.2.1, p.2.2.2.1, (splitHonest isCorrupt i hi).symm (p.1, p.2.2.2.2))
          left_inv := fun ⟨a, b, d, f⟩ ↦ by simp
          right_inv := fun p ↦ by ext <;> simp }
      measurable_toFun :=
        ((splitHonest isCorrupt i hi).measurable.comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))).fst.prodMk
          (measurable_fst.prodMk
            (measurable_snd.fst.prodMk
              (measurable_snd.snd.fst.prodMk
                ((splitHonest isCorrupt i hi).measurable.comp
                  (measurable_snd.comp (measurable_snd.comp measurable_snd))).snd)))
      measurable_invFun :=
        measurable_snd.fst.prodMk
          (measurable_snd.snd.fst.prodMk
            (measurable_snd.snd.snd.fst.prodMk
              ((splitHonest isCorrupt i hi).symm.measurable.comp
                (measurable_fst.prodMk measurable_snd.snd.snd.snd)))) }
  let rest : Ω → restType := fun ω ↦ (eSuff (suff ω)).2
  have hsuff_split : (fun ω ↦ (masked ω, rest ω)) = eSuff ∘ suff := by
    funext ω
    dsimp only [masked, rest, eSuff, suff, splitHonest,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply]
    rw [sufficientStatistic_def]
    rfl
  have h3 : mutualInfoRV (S i) suff P = mutualInfoRV (S i) (fun ω ↦ (masked ω, rest ω)) P := by
    refine le_antisymm ?_ ?_
    · have hle := mutualInfoRV_comp_le (P := P) (hS i).aemeasurable
        (eSuff.measurable.comp hsuff_meas).aemeasurable measurable_id eSuff.symm.measurable
      simpa [hsuff_split, Function.comp_def] using hle
    · rw [hsuff_split]
      have hle := mutualInfoRV_comp_le (P := P) (hS i).aemeasurable hsuff_meas.aemeasurable
        measurable_id eSuff.measurable
      simpa [Function.comp_def] using hle
  -- Establish `(S i, masked) ⟂ᵢ[P] rest` from `hindep` via disjoint index blocks.
  let idxLeft : Set (InitVarIndex V G) := {Sum.inl i, Sum.inr (Sum.inl i)}
  let idxRight : Set (InitVarIndex V G) :=
    {idx | ∃ j : V, isCorrupt j = true ∧
      (idx = Sum.inl j ∨ idx = Sum.inr (Sum.inl j) ∨ idx = Sum.inr (Sum.inr (Sum.inl j)))} ∪
    {idx | ∃ e : {e : V × V // G.Adj e.1 e.2}, idx = Sum.inr (Sum.inr (Sum.inr e))} ∪
    {idx | ∃ j : V, isCorrupt j = false ∧ j ≠ i ∧
      (idx = Sum.inl j ∨ idx = Sum.inr (Sum.inl j))}
  have hdisj : Disjoint idxLeft idxRight := by
    rw [Set.disjoint_left]
    intro x hxL hxR
    simp only [idxLeft, Set.mem_insert_iff, Set.mem_singleton_iff] at hxL
    rcases hxL with rfl | rfl
    · rcases hxR with (⟨j, hj, h | h | h⟩ | ⟨e, h⟩) | ⟨j, _, hjne, h | h⟩
      · cases h; simp [hi] at hj
      · cases h
      · cases h
      · cases h
      · cases h; exact hjne rfl
      · cases h
    · rcases hxR with (⟨j, hj, h | h | h⟩ | ⟨e, h⟩) | ⟨j, _, hjne, h | h⟩
      · cases h
      · cases h; simp [hi] at hj
      · cases h
      · cases h
      · cases h
      · cases h; exact hjne rfl
  have hpack_meas : ∀ idx, Measurable (fun ω ↦
      packInitVars G (fun j ↦ S j ω) (fun j ↦ z₀_regDum j ω) (fun j ↦ z₀_dumReg j ω)
        (fun e ↦ z₀_reg e ω) idx) := by
    rintro (j | j | j | e)
    · exact hS j
    · exact hRegDum j
    · exact hDumReg j
    · exact hReg e
  have hindep_blocks := iIndepFun.indepFun_subtypes hpack_meas hindep hdisj
  have hmemL1 : Sum.inl i ∈ idxLeft := by simp [idxLeft]
  have hmemL2 : Sum.inr (Sum.inl i) ∈ idxLeft := by simp [idxLeft]
  let fLeft : (idxLeft → ℝ) → ℝ × ℝ := fun block ↦
    (block ⟨Sum.inl i, hmemL1⟩,
     block ⟨Sum.inr (Sum.inl i), hmemL2⟩ + (1 / 2 : ℝ) * c * block ⟨Sum.inl i, hmemL1⟩)
  have hfLeft : Measurable fLeft :=
    (measurable_pi_apply _).prodMk
      ((measurable_pi_apply _).add (measurable_const.mul (measurable_pi_apply _)))
  let fRight : (idxRight → ℝ) → restType := fun block ↦
    (fun j : {j : V // isCorrupt j = true} ↦
       block ⟨Sum.inl j.1, Or.inl (Or.inl ⟨j.1, j.2, Or.inl rfl⟩)⟩,
     fun j : {j : V // isCorrupt j = true} ↦
       (block ⟨Sum.inr (Sum.inl j.1), Or.inl (Or.inl ⟨j.1, j.2, Or.inr (Or.inl rfl)⟩)⟩,
        block ⟨Sum.inr (Sum.inr (Sum.inl j.1)),
          Or.inl (Or.inl ⟨j.1, j.2, Or.inr (Or.inr rfl)⟩)⟩),
     fun e : {e : V × V // G.Adj e.1 e.2} ↦
       block ⟨Sum.inr (Sum.inr (Sum.inr e)), Or.inl (Or.inr ⟨e, rfl⟩)⟩,
     fun j : {j : {j : V // isCorrupt j = false} // j.1 ≠ i} ↦
       block ⟨Sum.inr (Sum.inl j.1.1), Or.inr ⟨j.1.1, j.1.2, j.2, Or.inr rfl⟩⟩ +
         (1 / 2 : ℝ) * c *
           block ⟨Sum.inl j.1.1, Or.inr ⟨j.1.1, j.1.2, j.2, Or.inl rfl⟩⟩)
  have hfRight : Measurable fRight := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
      (Measurable.prodMk
        (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).prodMk (measurable_pi_apply _))
        (Measurable.prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
          (measurable_pi_iff.mpr fun _ ↦
            (measurable_pi_apply _).add (measurable_const.mul (measurable_pi_apply _)))))
  have hindep_pair : (fun ω ↦ (S i ω, masked ω)) ⟂ᵢ[P] rest := by
    have hcomp := hindep_blocks.comp hfLeft hfRight
    have hL : (fLeft ∘ fun ω (k : idxLeft) ↦
        packInitVars G (fun j ↦ S j ω) (fun j ↦ z₀_regDum j ω) (fun j ↦ z₀_dumReg j ω)
          (fun e ↦ z₀_reg e ω) k.1) = fun ω ↦ (S i ω, masked ω) := rfl
    have hR : (fRight ∘ fun ω (k : idxRight) ↦
        packInitVars G (fun j ↦ S j ω) (fun j ↦ z₀_regDum j ω) (fun j ↦ z₀_dumReg j ω)
          (fun e ↦ z₀_reg e ω) k.1) = rest := by
      funext ω
      dsimp only [fRight, rest, eSuff, suff, splitHonest,
        MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply]
      simp only [sufficientStatistic_def, packInitVars_inl, packInitVars_inr_inl,
        packInitVars_inr_inr_inl, packInitVars_inr_inr_inr, initDualState_zRegDum,
        initDualState_zDumReg]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun e ↦ ?_) rfl))
      change z₀_reg e ω = (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum v ω)
        (fun v ↦ z₀_dumReg v ω)).zReg e.1.1 e.1.2
      rw [initDualState_zReg _ _ _ _ e.2]
    rwa [hL, hR] at hcomp
  have hrest_meas : Measurable rest :=
    eSuff.measurable.snd.comp hsuff_meas
  have h4 : mutualInfoRV (S i) (fun ω ↦ (masked ω, rest ω)) P = mutualInfoRV (S i) masked P :=
    mutualInfoRV_eq_of_indepFun_rest (hS i) ((hRegDum i).add (measurable_const.mul (hS i)))
      hrest_meas hindep_pair
  exact le_antisymm (h2.trans (le_of_eq (h3.trans h4))) h1

end ExactReduction

/-! ### Gaussian Noise Bound and Asymptotic Perfect Privacy (`\label{thm.1}` Part II) -/

section GaussianPrivacy

private noncomputable def gaussianVar (σ : ℝ) : ℝ≥0 :=
  Real.toNNReal (σ ^ 2)

/-- **Non-asymptotic Gaussian mutual-information bound**: if `c ≠ 0`, `σ_z > 0`, `S_i ∈ L^2(P)`,
and $Z_{i|i'}^{(0)} \sim \mathcal{N}(\mu_z, \sigma_z^2)$ is independent of $S_i$, then
$$I_P\Bigl(S_i;\, Z_{i|i'}^{(0)} + \frac{1}{2} c S_i\Bigr) \le
  \mathrm{ENNReal.ofReal}\!\left(\frac{1}{2} \log\!\left(1 +
  \frac{\mathrm{Var}_P[S_i]}{(2 \sigma_z / c)^2}\right)\right).$$ -/
theorem mutualInfoRV_add_scaled_gaussianReal_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S_i Z₀_i : Ω → ℝ} (hS : Measurable S_i) (hZ : Measurable Z₀_i)
    (hmem : MemLp S_i 2 P) (hindep : S_i ⟂ᵢ[P] Z₀_i)
    {c μ_z σ_z : ℝ} (hc : c ≠ 0) (hσ : 0 < σ_z)
    (hlaw : P.map Z₀_i = gaussianReal μ_z (Real.toNNReal (σ_z ^ 2))) :
    mutualInfoRV S_i (fun ω ↦ Z₀_i ω + (1 / 2 : ℝ) * c * S_i ω) P ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Var[S_i; P] / (2 * σ_z / c) ^ 2)) := by
  let scale : ℝ := 2 / c
  let W : Ω → ℝ := fun ω ↦ scale * (Z₀_i ω - μ_z)
  have hW_meas : Measurable W := measurable_const.mul (hZ.sub measurable_const)
  let v : ℝ≥0 := gaussianVar (2 * σ_z / c)
  have hv_coe : (v : ℝ) = (2 * σ_z / c) ^ 2 := by
    simp [v, gaussianVar, Real.coe_toNNReal _ (sq_nonneg _)]
  have hv_ne : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv_coe]
    positivity
  have hW_law : P.map W = gaussianReal 0 v := by
    have hsub : P.map (fun ω ↦ Z₀_i ω - μ_z) = gaussianReal 0 (Real.toNNReal (σ_z ^ 2)) := by
      have hmap : P.map (fun ω ↦ Z₀_i ω - μ_z) =
          (P.map Z₀_i).map (fun x : ℝ ↦ x - μ_z) := by
        exact (Measure.map_map (measurable_id.sub measurable_const) hZ).symm
      rw [hmap, hlaw, gaussianReal_map_sub_const, sub_self]
    have hmap2 : P.map W =
        (P.map (fun ω ↦ Z₀_i ω - μ_z)).map (fun x : ℝ ↦ scale * x) := by
      exact (Measure.map_map (measurable_const.mul measurable_id) (hZ.sub measurable_const)).symm
    rw [hmap2, hsub, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp only [NNReal.coe_mul, NNReal.coe_mk, hv_coe, Real.coe_toNNReal _ (sq_nonneg σ_z), scale]
    ring
  have hindep_SW : S_i ⟂ᵢ[P] W :=
    hindep.comp measurable_id (measurable_const.mul (measurable_id.sub measurable_const))
  -- Rescale `Z₀_i + (1/2) c S_i` affinely to `S_i + W` without changing mutual information.
  let aff : ℝ → ℝ := fun y ↦ scale * (y - μ_z)
  let affInv : ℝ → ℝ := fun u ↦ μ_z + (c / 2) * u
  have haff_meas : Measurable aff := measurable_const.mul (measurable_id.sub measurable_const)
  have haffInv_meas : Measurable affInv := measurable_const.add (measurable_const.mul measurable_id)
  have haff_comp : aff ∘ (fun ω ↦ Z₀_i ω + (1 / 2 : ℝ) * c * S_i ω) =
      fun ω ↦ S_i ω + W ω := by
    ext ω
    simp only [Function.comp_apply, aff, W, scale]
    field_simp [hc]
    ring
  have haffInv_comp : affInv ∘ (fun ω ↦ S_i ω + W ω) =
      fun ω ↦ Z₀_i ω + (1 / 2 : ℝ) * c * S_i ω := by
    ext ω
    simp only [Function.comp_apply, affInv, W, scale]
    field_simp [hc]
    ring
  have hmi_eq : mutualInfoRV S_i (fun ω ↦ Z₀_i ω + (1 / 2 : ℝ) * c * S_i ω) P =
      mutualInfoRV S_i (fun ω ↦ S_i ω + W ω) P := by
    refine le_antisymm ?_ ?_
    · rw [← haffInv_comp]
      exact mutualInfoRV_comp_le (P := P) hS.aemeasurable (hS.add hW_meas).aemeasurable
        measurable_id haffInv_meas
    · rw [← haff_comp]
      exact mutualInfoRV_comp_le (P := P) hS.aemeasurable
        (hZ.add (measurable_const.mul hS)).aemeasurable measurable_id haff_meas
  -- Identify the joint law of `(S_i, S_i + W)` as the `Unit`-projection of
  -- `μPi ⊗ₘ awgnKernel Unit v`.
  let μPi : Measure (Unit → ℝ) := P.map (fun ω (_ : Unit) ↦ S_i ω)
  have hμPi_prob : IsProbabilityMeasure μPi :=
    ⟨by rw [Measure.map_apply (measurable_pi_iff.mpr fun _ ↦ hS) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hjoint_eq : P.map (fun ω ↦ (S_i ω, S_i ω + W ω)) =
      (μPi ⊗ₘ awgnKernel Unit v).map (fun p : (Unit → ℝ) × (Unit → ℝ) ↦ (p.1 (), p.2 ())) := by
    have hprod_SW : P.map (fun ω ↦ (S_i ω, W ω)) = (P.map S_i).prod (gaussianReal 0 v) := by
      rw [← hW_law]
      exact (indepFun_iff_map_prod_eq_prod_map_map hS.aemeasurable hW_meas.aemeasurable).mp
        hindep_SW
    have hadd_SW : P.map (fun ω ↦ (S_i ω, S_i ω + W ω)) =
        ((P.map S_i).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) := by
      rw [← hprod_SW]
      exact (Measure.map_map (measurable_fst.prodMk (measurable_fst.add measurable_snd))
        (hS.prodMk hW_meas)).symm
    rw [hadd_SW]
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    have hproj_meas : Measurable (fun p : (Unit → ℝ) × (Unit → ℝ) ↦ (p.1 (), p.2 ())) :=
      ((measurable_pi_apply ()).comp measurable_fst).prodMk
        ((measurable_pi_apply ()).comp measurable_snd)
    have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) :=
      measurable_fst.prodMk (measurable_fst.add measurable_snd)
    rw [Measure.map_apply hproj_meas (hs.prod ht), Measure.map_apply hadd_meas (hs.prod ht)]
    have hpre1 : (fun p : (Unit → ℝ) × (Unit → ℝ) ↦ (p.1 (), p.2 ())) ⁻¹' (s ×ˢ t) =
        {u : Unit → ℝ | u () ∈ s} ×ˢ {y : Unit → ℝ | y () ∈ t} := by
      ext p; rfl
    have hs_pi : MeasurableSet {u : Unit → ℝ | u () ∈ s} := (measurable_pi_apply ()) hs
    have ht_pi : MeasurableSet {y : Unit → ℝ | y () ∈ t} := (measurable_pi_apply ()) ht
    rw [hpre1, Measure.compProd_apply_prod hs_pi ht_pi]
    have hawgn : ∀ u : Unit → ℝ, (awgnKernel Unit v u) {y : Unit → ℝ | y () ∈ t} =
        gaussianReal (u ()) v t := fun u ↦ by
      have hset : {y : Unit → ℝ | y () ∈ t} = Set.univ.pi (fun _ : Unit ↦ t) := by
        ext y
        simp [Unique.forall_iff]
      change (Measure.pi fun i : Unit ↦ gaussianReal (u i) v) {y : Unit → ℝ | y () ∈ t} = _
      rw [hset, Measure.pi_pi]
      simp
    simp_rw [hawgn]
    have hmap_eval : μPi.map (fun u : Unit → ℝ ↦ u ()) = P.map S_i := by
      dsimp only [μPi]
      exact Measure.map_map (measurable_pi_apply ()) (measurable_pi_iff.mpr fun _ ↦ hS)
    have hmeas_g : Measurable fun x : ℝ ↦ gaussianReal x v t :=
      (Measure.measurable_coe ht).comp
        (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))
    change ((P.map S_i).prod (gaussianReal 0 v))
        ((fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' (s ×ˢ t)) =
      ∫⁻ u in (fun f : Unit → ℝ ↦ f ()) ⁻¹' s, gaussianReal (u ()) v t ∂μPi
    rw [← setLIntegral_map hs hmeas_g (measurable_pi_apply ()), hmap_eval,
      Measure.prod_apply (hadd_meas (hs.prod ht))]
    have hsec : ∀ x : ℝ,
        (gaussianReal 0 v) (Prod.mk x ⁻¹'
          ((fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' (s ×ˢ t))) =
          s.indicator (fun x ↦ gaussianReal x v t) x := fun x ↦ by
      by_cases hx : x ∈ s
      · have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' (s ×ˢ t)) =
            (fun w ↦ x + w) ⁻¹' t := by
          ext w; simp [hx]
        have haddx : Measurable (fun w : ℝ ↦ x + w) := measurable_const.add measurable_id
        rw [Set.indicator_of_mem hx, hpre, ← Measure.map_apply haddx ht,
          gaussianReal_map_const_add, zero_add]
      · have hpre : Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) ⁻¹' (s ×ˢ t)) = ∅ := by
          ext w; simp [hx]
        rw [Set.indicator_of_notMem hx, hpre, measure_empty]
    simp_rw [hsec]
    rw [lintegral_indicator hs]
  have hmem_pi : ∀ u : Unit, MemLp (fun x : Unit → ℝ ↦ x u) 2 μPi := fun () ↦ by
    rw [memLp_map_measure_iff (measurable_pi_apply ()).aestronglyMeasurable
      (measurable_pi_iff.mpr fun _ ↦ hS).aemeasurable]
    exact hmem
  have hvar_pi : ∀ u : Unit, Var[fun x : Unit → ℝ ↦ x u; μPi] ≤ Var[S_i; P] := fun () ↦ by
    have hint_eq : ∫ x : Unit → ℝ, x () ∂μPi = ∫ ω, S_i ω ∂P := by
      dsimp only [μPi]
      exact integral_map (measurable_pi_iff.mpr fun _ ↦ hS).aemeasurable
        (measurable_pi_apply ()).aestronglyMeasurable
    rw [variance_eq_integral (measurable_pi_apply ()).aemeasurable,
      variance_eq_integral hS.aemeasurable, hint_eq]
    dsimp only [μPi]
    exact (integral_map (measurable_pi_iff.mpr fun _ ↦ hS).aemeasurable
      (((measurable_pi_apply ()).sub measurable_const).pow_const 2).aestronglyMeasurable).le
  rw [hmi_eq, mutualInfoRV_def, hjoint_eq]
  have hdpi := mutualInfo_map_prodMap_le (μPi ⊗ₘ awgnKernel Unit v)
    (measurable_pi_apply ()) (measurable_pi_apply ())
  have hawgn_le := channelMutualInfo_pi_gaussianReal_le μPi hv_ne
    (variance_nonneg S_i P) hmem_pi hvar_pi
  rw [channelMutualInfo_def, Fintype.card_unit, Nat.cast_one, hv_coe] at hawgn_le
  exact hdpi.trans hawgn_le

/-- **Theorem 1 (Part II — Asymptotic Perfect Privacy in `ℝ≥0∞`, `\label{thm.1}`)**:
When $Z_{i|i'}^{(0)}(\sigma_z) \sim \mathcal{N}(\mu_z, \sigma_z^2)$ is independent of the remaining
initial variables, $S_i \in L^2(P)$, $c \ne 0$, and the honest-node no-exchange condition
(`\eqref{eq:cond}`) holds for every $\sigma_z > 0$, the adversary's mutual information about $S_i$
converges to $0$ as $\sigma_z \to \infty$:
$$\lim_{\sigma_z \to \infty} I_P\bigl(S_i;\, \mathcal{O}(\sigma_z)\bigr) = 0.$$ -/
theorem theorem_1_tendsto_zero {V : Type*} [Fintype V] [LinearOrder V]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph V) [DecidableRel G.Adj] (isCorrupt : V → Bool)
    {c : ℝ} (hc : c ≠ 0) (tMax : ℕ) {i : V} (hi : isCorrupt i = false)
    (S : V → Ω → ℝ) (z₀_regDum : ℝ → V → Ω → ℝ) (z₀_dumReg : V → Ω → ℝ)
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → Ω → ℝ)
    (hS : ∀ j, Measurable (S j))
    (hmem_i : MemLp (S i) 2 P)
    (hRegDum : ∀ σ_z j, Measurable (z₀_regDum σ_z j))
    (hDumReg : ∀ j, Measurable (z₀_dumReg j))
    (hReg : ∀ e, Measurable (z₀_reg e))
    (μ_z : ℝ)
    (hlaw_i : ∀ σ_z : ℝ, 0 < σ_z →
      P.map (z₀_regDum σ_z i) = gaussianReal μ_z (Real.toNNReal (σ_z ^ 2)))
    (hindep : ∀ σ_z : ℝ, 0 < σ_z → iIndepFun (fun idx ω ↦
      packInitVars G (fun j ↦ S j ω) (fun j ↦ z₀_regDum σ_z j ω) (fun j ↦ z₀_dumReg j ω)
        (fun e ↦ z₀_reg e ω) idx) P)
    (hhonest : ∀ σ_z : ℝ, 0 < σ_z → ∀ ω : Ω, ∀ j : V, isCorrupt j = false → ∀ t ≤ tMax,
      noExchangeCond G c (fun v ↦ S v ω)
        (dualIter G c (fun v ↦ S v ω)
          (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum σ_z v ω)
            (fun v ↦ z₀_dumReg v ω)) t) j) :
    Tendsto (fun σ_z : ℝ ↦
      mutualInfoRV (S i)
        (fun ω ↦ adversaryObs G isCorrupt c tMax (fun v ↦ S v ω)
          (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum σ_z v ω)
            (fun v ↦ z₀_dumReg v ω))) P)
      atTop (nhds 0) := by
  let upper : ℝ → ℝ≥0∞ := fun σ_z ↦
    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log (1 + Var[S i; P] / (2 * σ_z / c) ^ 2))
  have hupper_tendsto : Tendsto upper atTop (nhds 0) := by
    have hsq_eq : (fun σ_z : ℝ ↦ (2 * σ_z / c) ^ 2) = fun σ_z : ℝ ↦ (4 / c ^ 2) * σ_z ^ 2 := by
      ext σ_z
      ring
    have hc4 : 0 < 4 / c ^ 2 := by positivity
    have hsq : Tendsto (fun σ_z : ℝ ↦ (2 * σ_z / c) ^ 2) atTop atTop := by
      rw [hsq_eq]
      exact (tendsto_pow_atTop two_ne_zero).const_mul_atTop hc4
    have hquot : Tendsto (fun σ_z : ℝ ↦ Var[S i; P] / (2 * σ_z / c) ^ 2) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsq
    have h1 : Tendsto (fun σ_z : ℝ ↦ 1 + Var[S i; P] / (2 * σ_z / c) ^ 2) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hquot
    have hlog1 : Tendsto (fun σ_z : ℝ ↦ Real.log (1 + Var[S i; P] / (2 * σ_z / c) ^ 2))
        atTop (nhds 0) := by
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    have hlog : Tendsto (fun σ_z : ℝ ↦
        (1 / 2 : ℝ) * Real.log (1 + Var[S i; P] / (2 * σ_z / c) ^ 2)) atTop (nhds 0) := by
      simpa using hlog1.const_mul (1 / 2 : ℝ)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ_z hσ
  rw [theorem_1_mutualInfo_eq G isCorrupt hc tMax hi S (z₀_regDum σ_z) z₀_dumReg z₀_reg
    hS (hRegDum σ_z) hDumReg hReg (hindep σ_z hσ) (hhonest σ_z hσ)]
  have hindep_SZ : S i ⟂ᵢ[P] z₀_regDum σ_z i :=
    (hindep σ_z hσ).indepFun (i := Sum.inl i) (j := Sum.inr (Sum.inl i)) (by simp)
  exact mutualInfoRV_add_scaled_gaussianReal_le (hS i) (hRegDum σ_z i) hmem_i hindep_SZ
    hc hσ (hlaw_i σ_z hσ)

/-- Real-valued version of `theorem_1_tendsto_zero`:
$$\lim_{\sigma_z \to \infty} \bigl(I_P(S_i;\, \mathcal{O}(\sigma_z))\bigr)_{\mathbb{R}} = 0.$$ -/
theorem theorem_1_toReal_tendsto_zero {V : Type*} [Fintype V] [LinearOrder V]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph V) [DecidableRel G.Adj] (isCorrupt : V → Bool)
    {c : ℝ} (hc : c ≠ 0) (tMax : ℕ) {i : V} (hi : isCorrupt i = false)
    (S : V → Ω → ℝ) (z₀_regDum : ℝ → V → Ω → ℝ) (z₀_dumReg : V → Ω → ℝ)
    (z₀_reg : {e : V × V // G.Adj e.1 e.2} → Ω → ℝ)
    (hS : ∀ j, Measurable (S j))
    (hmem_i : MemLp (S i) 2 P)
    (hRegDum : ∀ σ_z j, Measurable (z₀_regDum σ_z j))
    (hDumReg : ∀ j, Measurable (z₀_dumReg j))
    (hReg : ∀ e, Measurable (z₀_reg e))
    (μ_z : ℝ)
    (hlaw_i : ∀ σ_z : ℝ, 0 < σ_z →
      P.map (z₀_regDum σ_z i) = gaussianReal μ_z (Real.toNNReal (σ_z ^ 2)))
    (hindep : ∀ σ_z : ℝ, 0 < σ_z → iIndepFun (fun idx ω ↦
      packInitVars G (fun j ↦ S j ω) (fun j ↦ z₀_regDum σ_z j ω) (fun j ↦ z₀_dumReg j ω)
        (fun e ↦ z₀_reg e ω) idx) P)
    (hhonest : ∀ σ_z : ℝ, 0 < σ_z → ∀ ω : Ω, ∀ j : V, isCorrupt j = false → ∀ t ≤ tMax,
      noExchangeCond G c (fun v ↦ S v ω)
        (dualIter G c (fun v ↦ S v ω)
          (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum σ_z v ω)
            (fun v ↦ z₀_dumReg v ω)) t) j) :
    Tendsto (fun σ_z : ℝ ↦
      (mutualInfoRV (S i)
        (fun ω ↦ adversaryObs G isCorrupt c tMax (fun v ↦ S v ω)
          (initDualState G (fun e ↦ z₀_reg e ω) (fun v ↦ z₀_regDum σ_z v ω)
            (fun v ↦ z₀_dumReg v ω))) P).toReal)
      atTop (nhds 0) := by
  have h := theorem_1_tendsto_zero G isCorrupt hc tMax hi S z₀_regDum z₀_dumReg z₀_reg
    hS hmem_i hRegDum hDumReg hReg μ_z hlaw_i hindep hhonest
  rw [← ENNReal.toReal_zero]
  exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h

end GaussianPrivacy

end Papers.arxiv_2409_10226
