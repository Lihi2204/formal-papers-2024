module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kořenek, Pavel Sanda, Jaroslav
   Hlinka, "Higher order definition of causality by optimally conditioned transfer entropy",
   arXiv:2409.08295 (v2), https://arxiv.org/abs/2409.08295v2, DOI:
   https://doi.org/10.1103/PhysRevE.111.L042302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2409_08295.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Binary XOR, $k$-ary Parity, and Asymmetric Bernoulli XOR Systems

Formalization of the binary exclusive-OR (`XOR`), $k$-ary parity (`m`-source modulo-2 sum), and
asymmetric Bernoulli `XOR` benchmark calculations from Kořenek, Sanda, and Hlinka, *Higher order
definition of causality by optimally conditioned transfer entropy* (`arXiv:2409.08295v2`,
`Phys. Rev. E` 111, L042302, 2025).

## Main declarations

- `Papers.arxiv_2409_08295.parityMeasure`, `Papers.arxiv_2409_08295.paritySource`,
  `Papers.arxiv_2409_08295.parityTarget`: Independent uniform Boolean product measure on
  `Fin m → Bool`, coordinate projections, and the parity target
  `(List.ofFn ω).foldr Bool.xor false`.
- `Papers.arxiv_2409_08295.parity_indep_proper_subset`,
  `Papers.arxiv_2409_08295.parity_mutualInfo_proper_subset`,
  `Papers.arxiv_2409_08295.parity_octe_proper_subset`,
  `Papers.arxiv_2409_08295.parity_not_hasCausalEffect_proper_subset`: For `2 ≤ m`, every proper
  source subset `I ⊂ Finset.univ` is independent of `parityTarget`, has zero mutual information,
  zero OCTE, and no causal effect.
- `Papers.arxiv_2409_08295.parity_pairwiseTE_eq`,
  `Papers.arxiv_2409_08295.parity_octe_univ_eq`,
  `Papers.arxiv_2409_08295.parity_isMinimalCausalSet_univ`: For `2 ≤ m`, classical pairwise
  transfer entropy equals `log 2` for every source, `octe` on `Finset.univ` equals `log 2`, and
  `Finset.univ` is a minimal causal set.
- `Papers.arxiv_2409_08295.binary_xor_chain_rule`: Specialization to `m = 2` establishing the
  chain-rule identity `I(X_1, Y | X_2) = I({X_1, X_2}, Y) - I(X_2, Y) = log 2`.
- `Papers.arxiv_2409_08295.bernoulliPMF`, `Papers.arxiv_2409_08295.asymmXorMeasure`,
  `Papers.arxiv_2409_08295.xorSrc`, `Papers.arxiv_2409_08295.xorOut`: Independent asymmetric
  Bernoulli inputs `X_1 ~ Be(q₁)`, `X_2 ~ Be(q₂)` coupled by `Y = XOR(X_1, X_2)`.
- `Papers.arxiv_2409_08295.asymmXor_mutualInfo_X1_Y`,
  `Papers.arxiv_2409_08295.asymmXor_mutualInfo_X2_Y`,
  `Papers.arxiv_2409_08295.asymmXor_condMutualInfo_X1_Y_X2`,
  `Papers.arxiv_2409_08295.asymmXor_condMutualInfo_X2_Y_X1`,
  `Papers.arxiv_2409_08295.asymmXor_mutualInfo_pair_Y`: Exact closed-form formulas in terms of
  `Real.binEntropy`.
- `Papers.arxiv_2409_08295.xor_table_caseA`, `Papers.arxiv_2409_08295.xor_table_caseB`,
  `Papers.arxiv_2409_08295.xor_table_caseC`: Exact joint probabilities, bit values, rational
  bounds, causal-effect statuses, and OCTE comparisons for all three distributions of Table I.

## Source correspondence

- Binary XOR motivation and hypergraph edge: `main.tex` lines 103–108.
- Binary XOR system and chain rule: `main.tex` lines 140–155.
- $k$-variable parity generalization: `main.tex` line 156.
- Asymmetric Bernoulli XOR distributions and Table I: `main.tex` lines 216–276.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2409_08295

section FiniteDiscreteBridges

private lemma aemeas_disc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] (f : α → β) (P : Measure α) : AEMeasurable f P :=
  Measurable.of_discrete.aemeasurable

private lemma toReal_condMutualInfoRV_eq_condMutualInfoRVReal
    {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [StandardBorelSpace X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [StandardBorelSpace Y] [Nonempty Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] [StandardBorelSpace Z] [Nonempty Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    (condMutualInfoRV U V W P).toReal = condMutualInfoRVReal U V W P := by
  have hchain := mutualInfoRV_prod_right_eq_add
    hU.aemeasurable hV.aemeasurable hW.aemeasurable (P := P)
  have hfin1 : mutualInfoRV U (fun ω ↦ (V ω, W ω)) P ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype _ _ _
  have hfin2 : mutualInfoRV U W P ≠ ∞ := mutualInfoRV_ne_top_of_fintype _ _ _
  have hfin3 : condMutualInfoRV U V W P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_le_ofReal_shannonEntropyRVReal
        hU.aemeasurable hV.aemeasurable hW.aemeasurable)
  have htoReal := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_add hfin2 hfin3,
    toReal_mutualInfoRV_eq_add_sub_joint hU.aemeasurable (hV.prodMk hW).aemeasurable,
    toReal_mutualInfoRV_eq_add_sub_joint hU.aemeasurable hW.aemeasurable] at htoReal
  have hassoc : shannonEntropyRVReal (fun ω ↦ (U ω, (V ω, W ω))) P =
      shannonEntropyRVReal (fun ω ↦ ((U ω, V ω), W ω)) P :=
    shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodAssoc
      ((hU.prodMk hV).prodMk hW).aemeasurable
  rw [condMutualInfoRVReal_eq_joint hU.aemeasurable hV.aemeasurable hW.aemeasurable]
  linarith

private lemma condMutualInfoRV_eq_ofReal_condMutualInfoRVReal
    {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [StandardBorelSpace X] [Nonempty X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [StandardBorelSpace Y] [Nonempty Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] [StandardBorelSpace Z] [Nonempty Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRV U V W P = ENNReal.ofReal (condMutualInfoRVReal U V W P) := by
  have hfin : condMutualInfoRV U V W P ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (condMutualInfoRV_le_ofReal_shannonEntropyRVReal
        hU.aemeasurable hV.aemeasurable hW.aemeasurable)
  rw [← toReal_condMutualInfoRV_eq_condMutualInfoRVReal hU hV hW, ENNReal.ofReal_toReal hfin]

private lemma condMutualInfoRVReal_comp_equiv_left
    {Ω X X' Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X]
    [Fintype X'] [MeasurableSpace X'] [MeasurableSingletonClass X']
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (e : X ≃ᵐ X') {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRVReal (e ∘ U) V W P = condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_comp_equiv_left e hU.aemeasurable hW.aemeasurable]
  have hpair : condEntropyRVReal (fun ω ↦ ((e ∘ U) ω, V ω)) W P =
      condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P := by
    change condEntropyRVReal ((e.prodCongr (MeasurableEquiv.refl Y)) ∘
      fun ω ↦ (U ω, V ω)) W P = _
    exact condEntropyRVReal_comp_equiv_left (e.prodCongr (MeasurableEquiv.refl Y))
      (hU.prodMk hV).aemeasurable hW.aemeasurable
  rw [hpair]

private lemma condMutualInfoRVReal_comp_equiv_cond
    {Ω X Y Z Z' : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z]
    [Fintype Z'] [MeasurableSpace Z'] [MeasurableSingletonClass Z']
    (e : Z ≃ᵐ Z') {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω}
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRVReal U V (e ∘ W) P = condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_comp_equiv_right e hU.aemeasurable hW.aemeasurable,
    condEntropyRVReal_comp_equiv_right e hV.aemeasurable hW.aemeasurable,
    condEntropyRVReal_comp_equiv_right e (hU.prodMk hV).aemeasurable hW.aemeasurable]

private lemma condMutualInfoRV_comp_equiv_left
    {Ω X X' Y Z : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [StandardBorelSpace X] [Nonempty X]
    [Finite X'] [MeasurableSpace X'] [MeasurableSingletonClass X']
    [StandardBorelSpace X'] [Nonempty X']
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [StandardBorelSpace Y] [Nonempty Y]
    [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] [StandardBorelSpace Z] [Nonempty Z]
    (e : X ≃ᵐ X') {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRV (e ∘ U) V W P = condMutualInfoRV U V W P := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite X'
  have := Fintype.ofFinite Y; have := Fintype.ofFinite Z
  rw [condMutualInfoRV_eq_ofReal_condMutualInfoRVReal (e.measurable.comp hU) hV hW,
    condMutualInfoRV_eq_ofReal_condMutualInfoRVReal hU hV hW,
    condMutualInfoRVReal_comp_equiv_left e hU hV hW]

private lemma condMutualInfoRV_comp_equiv_cond
    {Ω X Y Z Z' : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [StandardBorelSpace X] [Nonempty X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [StandardBorelSpace Y] [Nonempty Y]
    [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] [StandardBorelSpace Z] [Nonempty Z]
    [Finite Z'] [MeasurableSpace Z'] [MeasurableSingletonClass Z']
    [StandardBorelSpace Z'] [Nonempty Z']
    (e : Z ≃ᵐ Z') {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) :
    condMutualInfoRV U V (e ∘ W) P = condMutualInfoRV U V W P := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z; have := Fintype.ofFinite Z'
  rw [condMutualInfoRV_eq_ofReal_condMutualInfoRVReal hU hV (e.measurable.comp hW),
    condMutualInfoRV_eq_ofReal_condMutualInfoRVReal hU hV hW,
    condMutualInfoRVReal_comp_equiv_cond e hU hV hW]

private lemma condMutualInfoRV_const_cond
    {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X] [StandardBorelSpace X] [Nonempty X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [StandardBorelSpace Y] [Nonempty Y]
    [Finite Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W) (c : Z) (hWc : W = fun _ ↦ c) :
    condMutualInfoRV U V W P = mutualInfoRV U V P := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite Y; have := Fintype.ofFinite Z
  subst hWc
  have hchain := mutualInfoRV_prod_right_eq_add
    hU.aemeasurable hV.aemeasurable (aemeasurable_const (b := c)) (P := P)
  have h0 : mutualInfoRV U (fun _ : Ω ↦ c) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hU.aemeasurable (aemeasurable_const (b := c))).2
      (indepFun_const_right U c)
  rw [h0, zero_add] at hchain
  rw [← hchain]
  have hfin1 : mutualInfoRV U (fun ω ↦ (V ω, c)) P ≠ ∞ := mutualInfoRV_ne_top_of_fintype _ _ _
  have hfin2 : mutualInfoRV U V P ≠ ∞ := mutualInfoRV_ne_top_of_fintype _ _ _
  have hcond_eq : condEntropyRVReal U (fun ω ↦ (V ω, c)) P = condEntropyRVReal U V P := by
    let constC : Ω → Z := fun _ ↦ c
    have hconstC : Measurable constC := measurable_const
    have h1 := shannonEntropyRVReal_prod_eq_right
      hU.aemeasurable (hV.prodMk hconstC).aemeasurable (P := P)
    have h2 := shannonEntropyRVReal_prod_eq_left hV.aemeasurable hconstC.aemeasurable (P := P)
    have h3 := shannonEntropyRVReal_prod_eq_left
      (hU.prodMk hV).aemeasurable hconstC.aemeasurable (P := P)
    have h4 := shannonEntropyRVReal_prod_eq_right hU.aemeasurable hV.aemeasurable (P := P)
    have h2' : condEntropyRVReal constC V P = 0 :=
      condEntropyRVReal_const_left c (V := V) hV.aemeasurable
    have h3' : condEntropyRVReal constC (fun ω ↦ (U ω, V ω)) P = 0 :=
      condEntropyRVReal_const_left c (V := fun ω ↦ (U ω, V ω)) (hU.prodMk hV).aemeasurable
    have hassoc : shannonEntropyRVReal (fun ω ↦ (U ω, (V ω, constC ω))) P =
        shannonEntropyRVReal (fun ω ↦ ((U ω, V ω), constC ω)) P :=
      shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodAssoc
        ((hU.prodMk hV).prodMk hconstC).aemeasurable (P := P)
    linarith
  rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal
      hU.aemeasurable (hV.prodMk (measurable_const : Measurable fun _ : Ω ↦ c)).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU.aemeasurable hV.aemeasurable, hcond_eq]

private lemma mutualInfoRV_comp_equiv_left
    {Ω X X' Y : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite X'] [MeasurableSpace X'] [MeasurableSingletonClass X']
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (e : X ≃ᵐ X') {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) :
    (mutualInfoRV (e ∘ U) V P).toReal = (mutualInfoRV U V P).toReal := by
  have := Fintype.ofFinite X; have := Fintype.ofFinite X'; have := Fintype.ofFinite Y
  rw [mutualInfoRV_comm (e.measurable.comp hU).aemeasurable hV.aemeasurable,
    mutualInfoRV_comm hU.aemeasurable hV.aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV.aemeasurable
      (e.measurable.comp hU).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hV.aemeasurable hU.aemeasurable,
    condEntropyRVReal_comp_equiv_right e hV.aemeasurable hU.aemeasurable]

private lemma mutualInfoRV_of_det_uniformBool
    {Ω X : Type*} [MeasurableSpace Ω]
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {U : Ω → X} {g : X → Bool} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hg : Measurable g)
    (hmap : P.map (g ∘ U) = InformationTheory.uniformBoolMeasure) :
    mutualInfoRV U (g ∘ U) P = ENNReal.ofReal (Real.log 2) := by
  have := Fintype.ofFinite X
  have hgU : Measurable (g ∘ U) := hg.comp hU
  have hfin : mutualInfoRV U (g ∘ U) P ≠ ∞ := mutualInfoRV_ne_top_of_fintype _ _ _
  have hent : shannonEntropyRVReal (g ∘ U) P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_def, Fintype.sum_bool]
    simp [Measure.real, Real.negMulLog]
    ring
  rw [← ENNReal.ofReal_toReal hfin, mutualInfoRV_comm hU.aemeasurable hgU.aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hgU.aemeasurable hU.aemeasurable,
    condEntropyRVReal_comp_self hg hU.aemeasurable, hent, sub_zero]

private def singletonFinsetBoolEquiv {ι : Type*} (S : Finset ι) (i : ι) (hi : i ∈ S)
    (huniq : ∀ j ∈ S, j = i) : Bool ≃ᵐ (↥S → Bool) where
  toEquiv :=
    { toFun := fun b _ ↦ b
      invFun := fun f ↦ f ⟨i, hi⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ by
        ext ⟨j, hj⟩
        obtain rfl := huniq j hj
        rfl }
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

end FiniteDiscreteBridges

section ParitySystem

/-- The uniform independent product probability measure on `Fin m → Bool`. -/
@[expose] def parityMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  Measure.pi fun _ : Fin m ↦ InformationTheory.uniformBoolMeasure

/-- Definitional unfolding of `parityMeasure`. -/
lemma parityMeasure_def (m : ℕ) :
    parityMeasure m = Measure.pi fun _ : Fin m ↦ InformationTheory.uniformBoolMeasure := rfl

instance instIsProbabilityMeasureParityMeasure (m : ℕ) :
    IsProbabilityMeasure (parityMeasure m) := by
  rw [parityMeasure_def]
  infer_instance

/-- The `i`-th candidate Boolean source variable in the `m`-ary parity system. -/
@[expose] def paritySource {m : ℕ} (i : Fin m) (ω : Fin m → Bool) : Bool := ω i

/-- Definitional unfolding of `paritySource`. -/
lemma paritySource_def {m : ℕ} (i : Fin m) :
    paritySource (m := m) i = fun ω ↦ ω i := rfl

/-- Pointwise evaluation of `paritySource`. -/
@[simp, grind =]
lemma paritySource_apply {m : ℕ} (i : Fin m) (ω : Fin m → Bool) :
    paritySource i ω = ω i := rfl

/-- The parity (modulo-2 sum) target variable on `Fin m → Bool`. -/
@[expose] def parityTarget {m : ℕ} (ω : Fin m → Bool) : Bool :=
  (List.ofFn ω).foldr Bool.xor false

/-- Definitional unfolding of `parityTarget`. -/
lemma parityTarget_def (m : ℕ) :
    parityTarget (m := m) = fun ω ↦ (List.ofFn ω).foldr Bool.xor false := rfl

/-- Pointwise evaluation of `parityTarget`. -/
@[simp, grind =]
lemma parityTarget_apply {m : ℕ} (ω : Fin m → Bool) :
    parityTarget ω = (List.ofFn ω).foldr Bool.xor false := rfl

private def flipCoord {m : ℕ} (j : Fin m) (ω : Fin m → Bool) : Fin m → Bool :=
  Function.update ω j (!(ω j))

private lemma parityTarget_flipCoord {m : ℕ} (j : Fin m) (ω : Fin m → Bool) :
    parityTarget (flipCoord j ω) = !(parityTarget ω) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [parityTarget_apply, parityTarget_apply, List.ofFn_succ, List.ofFn_succ,
      List.foldr_cons, List.foldr_cons]
    refine Fin.cases ?_ ?_ j
    · have htail : (fun k : Fin n ↦ flipCoord (0 : Fin (n + 1)) ω k.succ) =
          fun k : Fin n ↦ ω k.succ := by
        ext k
        simp [flipCoord]
      rw [htail]
      simp only [flipCoord, Function.update_self]
      cases ω 0 <;> cases (List.ofFn fun k : Fin n ↦ ω k.succ).foldr Bool.xor false <;> rfl
    · intro k
      have hhead : flipCoord k.succ ω 0 = ω 0 := by
        simp [flipCoord, (Fin.succ_ne_zero k).symm]
      have htail : (fun i : Fin n ↦ flipCoord k.succ ω i.succ) =
          flipCoord k (fun i : Fin n ↦ ω i.succ) := by
        ext i
        by_cases hik : i = k
        · subst hik
          simp [flipCoord]
        · simp [flipCoord, hik]
      rw [hhead, htail]
      have hih := ih k (fun i : Fin n ↦ ω i.succ)
      rw [parityTarget_apply, parityTarget_apply] at hih
      rw [hih]
      cases ω 0 <;> cases (List.ofFn fun i : Fin n ↦ ω i.succ).foldr Bool.xor false <;> rfl

private lemma uniformBoolMeasure_preimage_not (s : Set Bool) :
    InformationTheory.uniformBoolMeasure (Bool.not ⁻¹' s) =
      InformationTheory.uniformBoolMeasure s := by
  by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s
  · have hs : s = Set.univ := by ext x; cases x <;> simp [h0, h1]
    rw [hs, Set.preimage_univ]
  · have hs : s = {false} := by ext x; cases x <;> simp [h0, h1]
    have hpre : Bool.not ⁻¹' ({false} : Set Bool) = {true} := by ext x; cases x <;> simp
    rw [hs, hpre, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  · have hs : s = {true} := by ext x; cases x <;> simp [h0, h1]
    have hpre : Bool.not ⁻¹' ({true} : Set Bool) = {false} := by ext x; cases x <;> simp
    rw [hs, hpre, uniformBoolMeasure_singleton, uniformBoolMeasure_singleton]
  · have hs : s = ∅ := by ext x; cases x <;> simp [h0, h1]
    rw [hs, Set.preimage_empty]

private lemma map_flipCoord_parityMeasure {m : ℕ} (j : Fin m) :
    (parityMeasure m).map (flipCoord j) = parityMeasure m := by
  rw [parityMeasure_def]
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [Measure.map_apply Measurable.of_discrete
    (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
  have hpre : flipCoord j ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i ↦ if i = j then Bool.not ⁻¹' s i else s i := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, flipCoord]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · split_ifs with hij
      · subst hij; simpa using h i
      · simpa [hij] using h i
    · have hi := h i
      split_ifs at hi with hij
      · subst hij; simpa using hi
      · simpa [hij] using hi
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs with hij
  · subst hij; exact uniformBoolMeasure_preimage_not (s i)
  · rfl

private lemma map_parityTarget_parityMeasure {m : ℕ} (hm : 0 < m) :
    (parityMeasure m).map (parityTarget (m := m)) = InformationTheory.uniformBoolMeasure := by
  let j : Fin m := ⟨0, hm⟩
  let μY := (parityMeasure m).map (parityTarget (m := m))
  have hsymm : μY {true} = μY {false} := by
    calc μY {true} = (parityMeasure m) (parityTarget (m := m) ⁻¹' {true}) :=
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton true)
      _ = ((parityMeasure m).map (flipCoord j)) (parityTarget (m := m) ⁻¹' {true}) := by
          rw [map_flipCoord_parityMeasure]
      _ = (parityMeasure m) (flipCoord j ⁻¹' (parityTarget (m := m) ⁻¹' {true})) :=
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete
      _ = (parityMeasure m) (parityTarget (m := m) ⁻¹' {false}) := by
          refine congrArg (parityMeasure m) ?_
          ext ω
          change parityTarget (flipCoord j ω) = true ↔ parityTarget ω = false
          rw [parityTarget_flipCoord]
          cases parityTarget ω <;> decide
      _ = μY {false} :=
          (Measure.map_apply Measurable.of_discrete (measurableSet_singleton false)).symm
  have hsum : μY {false} + μY {true} = 1 := by
    have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by
      ext b
      cases b <;> simp
    rw [← measure_union (by simp) (measurableSet_singleton true), ← huniv, measure_univ]
  have hfalse : μY {false} = (2 : ℝ≥0∞)⁻¹ := by
    rw [hsymm, ← two_mul] at hsum
    have hmul := congrArg (fun x ↦ (2 : ℝ≥0∞)⁻¹ * x) hsum
    simpa [← mul_assoc, ENNReal.inv_mul_cancel] using hmul
  have htrue : μY {true} = (2 : ℝ≥0∞)⁻¹ := hsymm.trans hfalse
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  change μY {b} = InformationTheory.uniformBoolMeasure {b}
  cases b <;> simp [hfalse, htrue]

/-- For `2 ≤ m` and any proper source subset `I ⊂ Finset.univ`, the sub-family
`subFamily paritySource I` is independent of `parityTarget` under `parityMeasure m`. -/
theorem parity_indep_proper_subset {m : ℕ} (hm : 2 ≤ m) {I : Finset (Fin m)}
    (hI : I ⊂ Finset.univ) :
    (subFamily (paritySource (m := m)) I) ⟂ᵢ[parityMeasure m] parityTarget := by
  obtain ⟨j, _, hjI⟩ := Finset.exists_of_ssubset hI
  let X_I := subFamily (paritySource (m := m)) I
  let Y := parityTarget (m := m)
  let P := parityMeasure m
  have hm0 : 0 < m := by omega
  have hjoint_eq : (P.map fun ω ↦ (X_I ω, Y ω)) = (P.map X_I).prod (P.map Y) := by
    refine Measure.ext_iff_singleton.mpr fun ⟨x, b⟩ ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (x, b)),
      ← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton x),
      map_parityTarget_parityMeasure hm0, uniformBoolMeasure_singleton]
    let E : Bool → Set (Fin m → Bool) := fun c ↦ {ω | X_I ω = x ∧ Y ω = c}
    have hpre_true : flipCoord j ⁻¹' E true = E false := by
      ext ω
      simp only [E, Set.mem_preimage, Set.mem_ofPred_eq]
      have hXI : X_I (flipCoord j ω) = X_I ω := by
        ext ⟨i, hi⟩
        have hij : i ≠ j := fun h ↦ hjI (h ▸ hi)
        simp [X_I, flipCoord, hij]
      dsimp only [Y]
      rw [hXI, parityTarget_flipCoord, Bool.not_eq_true']
    have hEq : P (E true) = P (E false) := by
      calc P (E true) = (P.map (flipCoord j)) (E true) := by
            dsimp only [P]; rw [map_flipCoord_parityMeasure]
        _ = P (flipCoord j ⁻¹' E true) :=
            Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete
        _ = P (E false) := by rw [hpre_true]
    have hunion : E false ∪ E true = X_I ⁻¹' {x} := by
      ext ω
      simp only [E, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      cases Y ω <;> simp
    have hdisj : Disjoint (E false) (E true) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        dsimp only [E, Set.mem_ofPred_eq] at h1 h2
        rw [h1.2] at h2
        cases h2.2
    have hsum : P (E false) + P (E true) = P (X_I ⁻¹' {x}) := by
      rw [← hunion, measure_union hdisj
        ((Measurable.of_discrete (measurableSet_singleton x)).inter
          (Measurable.of_discrete (measurableSet_singleton true)))]
    rw [hEq, ← two_mul] at hsum
    have hEfalse : P (E false) = P (X_I ⁻¹' {x}) * (2 : ℝ≥0∞)⁻¹ := by
      have hmul := congrArg (fun z ↦ (2 : ℝ≥0∞)⁻¹ * z) hsum
      simp only [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞), one_mul] at hmul
      rw [mul_comm]
      exact hmul
    have hpre_pair : (fun ω ↦ (X_I ω, Y ω)) ⁻¹' ({x} ×ˢ {b}) = E b := by
      ext ω
      simp [E]
    rw [hpre_pair]
    cases b
    · exact hEfalse
    · exact hEq.trans hEfalse
  exact (indepFun_iff_map_prod_eq_prod_map_map
    (aemeas_disc _ _) (aemeas_disc _ _)).mpr hjoint_eq

/-- For `2 ≤ m` and `I ⊂ Finset.univ`, `mutualInfoRV (subFamily paritySource I) parityTarget = 0`.
-/
theorem parity_mutualInfo_proper_subset {m : ℕ} (hm : 2 ≤ m) {I : Finset (Fin m)}
    (hI : I ⊂ Finset.univ) :
    mutualInfoRV (subFamily (paritySource (m := m)) I) parityTarget (parityMeasure m) = 0 :=
  (mutualInfoRV_eq_zero_iff_indepFun
    (aemeas_disc _ _) (aemeas_disc _ _)).mpr (parity_indep_proper_subset hm hI)

/-- For `2 ≤ m` and `I ⊂ Finset.univ`, `octe paritySource parityTarget (parityMeasure m) I = 0`.
-/
theorem parity_octe_proper_subset {m : ℕ} (hm : 2 ≤ m) {I : Finset (Fin m)}
    (hI : I ⊂ Finset.univ) :
    octe (paritySource (m := m)) parityTarget (parityMeasure m) I = 0 := by
  rw [octe_def]
  refine le_antisymm ?_ bot_le
  have hempty_mem : (∅ : Finset (Fin m)) ∈ (Finset.univ \ I).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  refine (iInf₂_le (∅ : Finset (Fin m)) hempty_mem).trans_eq ?_
  have hconst : subFamily (paritySource (m := m)) (∅ : Finset (Fin m)) = fun _ ↦ default := by
    ext ω ⟨i, hi⟩
    exact False.elim (Finset.notMem_empty i hi)
  rw [condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete default hconst]
  exact parity_mutualInfo_proper_subset hm hI

/-- For `2 ≤ m` and `I ⊂ Finset.univ`, `I` has no causal effect on `parityTarget`. -/
theorem parity_not_hasCausalEffect_proper_subset {m : ℕ} (hm : 2 ≤ m) {I : Finset (Fin m)}
    (hI : I ⊂ Finset.univ) :
    ¬ HasCausalEffect (paritySource (m := m)) parityTarget (parityMeasure m) I := by
  rw [hasCausalEffect_iff]
  intro h
  have h0 := h ∅ (Finset.empty_subset _)
  have hconst : subFamily (paritySource (m := m)) (∅ : Finset (Fin m)) = fun _ ↦ default := by
    ext ω ⟨i, hi⟩
    exact False.elim (Finset.notMem_empty i hi)
  rw [condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete default hconst, parity_mutualInfo_proper_subset hm hI] at h0
  exact lt_irrefl 0 h0

private lemma parity_mutualInfo_univ_eq {m : ℕ} (hm : 0 < m) :
    mutualInfoRV (subFamily (paritySource (m := m)) Finset.univ) parityTarget (parityMeasure m) =
      ENNReal.ofReal (Real.log 2) := by
  let g : (↥(Finset.univ : Finset (Fin m)) → Bool) → Bool :=
    fun f ↦ parityTarget (fun i ↦ f ⟨i, Finset.mem_univ i⟩)
  have hcomp : parityTarget (m := m) = g ∘ subFamily (paritySource (m := m)) Finset.univ := by
    ext ω
    rfl
  rw [hcomp]
  refine mutualInfoRV_of_det_uniformBool Measurable.of_discrete Measurable.of_discrete ?_
  rw [← hcomp]
  exact map_parityTarget_parityMeasure hm

/-- For `2 ≤ m` and every source `i : Fin m`, classical pairwise transfer entropy equals
`ENNReal.ofReal (Real.log 2)`. -/
theorem parity_pairwiseTE_eq {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    pairwiseTE (paritySource (m := m)) parityTarget (parityMeasure m) i =
      ENNReal.ofReal (Real.log 2) := by
  rw [pairwiseTE_def, multivariateTE_def]
  have hm0 : 0 < m := by omega
  have hrest_ssub : (Finset.univ \ {i} : Finset (Fin m)) ⊂ Finset.univ := by
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro hsub
    have hmem : i ∈ (Finset.univ \ {i} : Finset (Fin m)) := hsub (Finset.mem_univ i)
    simp at hmem
  let U := subFamily (paritySource (m := m)) {i}
  let W := subFamily (paritySource (m := m)) (Finset.univ \ {i})
  let Y := parityTarget (m := m)
  let P := parityMeasure m
  have hchain := mutualInfoRV_prod_left_eq_add
    (X := U) (Y := Y) (Z := W) (P := P)
    (aemeas_disc _ _) (aemeas_disc _ _) (aemeas_disc _ _)
  rw [parity_mutualInfo_proper_subset hm hrest_ssub, zero_add] at hchain
  let e : (↥({i} : Finset (Fin m)) → Bool) × (↥(Finset.univ \ {i} : Finset (Fin m)) → Bool) ≃ᵐ
      (↥(Finset.univ : Finset (Fin m)) → Bool) :=
    { toEquiv :=
        { toFun := fun p k ↦
            if hk : k.1 = i then p.1 ⟨k.1, Finset.mem_singleton.mpr hk⟩
            else p.2 ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, Finset.notMem_singleton.mpr hk⟩⟩
          invFun := fun f ↦ (fun k ↦ f ⟨k.1, Finset.mem_univ k.1⟩,
            fun k ↦ f ⟨k.1, Finset.mem_univ k.1⟩)
          left_inv := fun ⟨p1, p2⟩ ↦ by
            ext k
            · obtain ⟨j, hj⟩ := k
              obtain rfl := Finset.mem_singleton.mp hj
              simp
            · obtain ⟨j, hj⟩ := k
              have hij : j ≠ i := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hj).2
              simp [hij]
          right_inv := fun f ↦ by
            ext ⟨j, hj⟩
            by_cases hij : j = i <;> simp [hij] }
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have he_comp : e ∘ (fun ω ↦ (U ω, W ω)) = subFamily (paritySource (m := m)) Finset.univ := by
    ext ω ⟨j, hj⟩
    by_cases hij : j = i <;> simp [e, U, W, hij]
  have hpair_mi : mutualInfoRV (fun ω ↦ (U ω, W ω)) Y P = ENNReal.ofReal (Real.log 2) := by
    have hfin1 : mutualInfoRV (e ∘ fun ω ↦ (U ω, W ω)) Y P ≠ ∞ :=
      mutualInfoRV_ne_top_of_fintype _ _ _
    have hfin2 : mutualInfoRV (fun ω ↦ (U ω, W ω)) Y P ≠ ∞ :=
      mutualInfoRV_ne_top_of_fintype _ _ _
    have hinv : mutualInfoRV (e ∘ fun ω ↦ (U ω, W ω)) Y P =
        mutualInfoRV (fun ω ↦ (U ω, W ω)) Y P := by
      rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2,
        mutualInfoRV_comp_equiv_left e Measurable.of_discrete Measurable.of_discrete]
    rw [← hinv, he_comp]
    exact parity_mutualInfo_univ_eq hm0
  rw [← hchain, hpair_mi]

/-- For `2 ≤ m`, `octe` of the full source set `Finset.univ` on `parityTarget` equals
`ENNReal.ofReal (Real.log 2)`. -/
theorem parity_octe_univ_eq {m : ℕ} (hm : 2 ≤ m) :
    octe (paritySource (m := m)) parityTarget (parityMeasure m) Finset.univ =
      ENNReal.ofReal (Real.log 2) := by
  have hm0 : 0 < m := by omega
  rw [octe_def, Finset.sdiff_self, Finset.powerset_empty]
  have hconst : subFamily (paritySource (m := m)) (∅ : Finset (Fin m)) = fun _ ↦ default := by
    ext ω ⟨i, hi⟩
    exact False.elim (Finset.notMem_empty i hi)
  simp only [Finset.mem_singleton, iInf_iInf_eq_left]
  rw [condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete default hconst]
  exact parity_mutualInfo_univ_eq hm0

/-- For `2 ≤ m`, the full source set `Finset.univ` is a minimal causal set for `parityTarget`. -/
theorem parity_isMinimalCausalSet_univ {m : ℕ} (hm : 2 ≤ m) :
    IsMinimalCausalSet (paritySource (m := m)) parityTarget (parityMeasure m) Finset.univ := by
  rw [isMinimalCausalSet_iff]
  refine ⟨?_, fun J hJ ↦ parity_not_hasCausalEffect_proper_subset hm hJ⟩
  rw [hasCausalEffect_iff]
  intro S hS
  rw [Finset.sdiff_self, Finset.subset_empty] at hS
  subst hS
  have hconst : subFamily (paritySource (m := m)) (∅ : Finset (Fin m)) = fun _ ↦ default := by
    ext ω ⟨i, hi⟩
    exact False.elim (Finset.notMem_empty i hi)
  rw [condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete default hconst, parity_mutualInfo_univ_eq (by omega)]
  exact ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))

/-- Specialization to the binary XOR system (`m = 2`): each individual input has zero mutual
information with `Y = XOR(X_1, X_2)`, while the conditional mutual informations and joint mutual
information equal `log 2` (`1` bit). -/
theorem binary_xor_chain_rule :
    mutualInfoRV (paritySource (m := 2) 0) parityTarget (parityMeasure 2) = 0 ∧
      mutualInfoRV (paritySource (m := 2) 1) parityTarget (parityMeasure 2) = 0 ∧
      condMutualInfoRV (paritySource (m := 2) 0) parityTarget
        (paritySource (m := 2) 1) (parityMeasure 2) = ENNReal.ofReal (Real.log 2) ∧
      condMutualInfoRV (paritySource (m := 2) 1) parityTarget
        (paritySource (m := 2) 0) (parityMeasure 2) = ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV (subFamily (paritySource (m := 2)) Finset.univ)
        parityTarget (parityMeasure 2) = ENNReal.ofReal (Real.log 2) := by
  let e0 := singletonFinsetBoolEquiv ({0} : Finset (Fin 2)) 0 (by decide) (by decide)
  let e1 := singletonFinsetBoolEquiv ({1} : Finset (Fin 2)) 1 (by decide) (by decide)
  let e0c := singletonFinsetBoolEquiv (Finset.univ \ {0} : Finset (Fin 2)) 1 (by decide) (by decide)
  let e1c := singletonFinsetBoolEquiv (Finset.univ \ {1} : Finset (Fin 2)) 0 (by decide) (by decide)
  have hcomp0 : e0 ∘ paritySource (m := 2) 0 = subFamily (paritySource (m := 2)) {0} := by
    ext ω ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    rfl
  have hcomp1 : e1 ∘ paritySource (m := 2) 1 = subFamily (paritySource (m := 2)) {1} := by
    ext ω ⟨j, hj⟩
    obtain rfl := Finset.mem_singleton.mp hj
    rfl
  have hcomp0c : e0c ∘ paritySource (m := 2) 1 =
      subFamily (paritySource (m := 2)) (Finset.univ \ {0}) := by
    ext ω ⟨j, hj⟩
    have hj1 : j = 1 := by revert j hj; decide
    subst hj1
    rfl
  have hcomp1c : e1c ∘ paritySource (m := 2) 0 =
      subFamily (paritySource (m := 2)) (Finset.univ \ {1}) := by
    ext ω ⟨j, hj⟩
    have hj0 : j = 0 := by revert j hj; decide
    subst hj0
    rfl
  have hmi0 : mutualInfoRV (paritySource (m := 2) 0) parityTarget (parityMeasure 2) = 0 := by
    have h := parity_mutualInfo_proper_subset (m := 2) le_rfl
      (by decide : ({0} : Finset (Fin 2)) ⊂ _)
    rw [← hcomp0, mutualInfoRV_eq_zero_iff_indepFun (aemeas_disc _ _) (aemeas_disc _ _)] at h
    rw [mutualInfoRV_eq_zero_iff_indepFun (aemeas_disc _ _) (aemeas_disc _ _)]
    have h' := h.comp e0.symm.measurable measurable_id
    rwa [show e0.symm ∘ (e0 ∘ paritySource (m := 2) 0) = paritySource (m := 2) 0 from
      funext fun ω ↦ e0.symm_apply_apply _, Function.id_comp] at h'
  have hmi1 : mutualInfoRV (paritySource (m := 2) 1) parityTarget (parityMeasure 2) = 0 := by
    have h := parity_mutualInfo_proper_subset (m := 2) le_rfl
      (by decide : ({1} : Finset (Fin 2)) ⊂ _)
    rw [← hcomp1, mutualInfoRV_eq_zero_iff_indepFun (aemeas_disc _ _) (aemeas_disc _ _)] at h
    rw [mutualInfoRV_eq_zero_iff_indepFun (aemeas_disc _ _) (aemeas_disc _ _)]
    have h' := h.comp e1.symm.measurable measurable_id
    rwa [show e1.symm ∘ (e1 ∘ paritySource (m := 2) 1) = paritySource (m := 2) 1 from
      funext fun ω ↦ e1.symm_apply_apply _, Function.id_comp] at h'
  have hcmi01 : condMutualInfoRV (paritySource (m := 2) 0) parityTarget
      (paritySource (m := 2) 1) (parityMeasure 2) = ENNReal.ofReal (Real.log 2) := by
    have h := parity_pairwiseTE_eq (m := 2) le_rfl 0
    rw [pairwiseTE_def, multivariateTE_def, ← hcomp0, ← hcomp0c,
      condMutualInfoRV_comp_equiv_left e0 Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRV_comp_equiv_cond e0c Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete] at h
    exact h
  have hcmi10 : condMutualInfoRV (paritySource (m := 2) 1) parityTarget
      (paritySource (m := 2) 0) (parityMeasure 2) = ENNReal.ofReal (Real.log 2) := by
    have h := parity_pairwiseTE_eq (m := 2) le_rfl 1
    rw [pairwiseTE_def, multivariateTE_def, ← hcomp1, ← hcomp1c,
      condMutualInfoRV_comp_equiv_left e1 Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRV_comp_equiv_cond e1c Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete] at h
    exact h
  exact ⟨hmi0, hmi1, hcmi01, hcmi10, parity_mutualInfo_univ_eq (by omega)⟩

end ParitySystem

section AsymmetricBernoulliXOR

/-- Bernoulli probability mass function on `Bool` assigning mass `q` to `true` (`1`) and `1 - q` to
`false` (`0`). -/
@[expose] def bernoulliPMF (q : ℝ≥0) (hq : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ cond b (q : ℝ≥0∞) (1 - (q : ℝ≥0∞))) (by
    rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_comm]
    exact tsub_add_cancel_of_le (ENNReal.coe_le_coe.mpr hq))

/-- Definitional unfolding of `bernoulliPMF`. -/
lemma bernoulliPMF_def (q : ℝ≥0) (hq : q ≤ 1) :
    bernoulliPMF q hq = PMF.ofFintype (fun b ↦ cond b (q : ℝ≥0∞) (1 - (q : ℝ≥0∞))) (by
      rw [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_comm]
      exact tsub_add_cancel_of_le (ENNReal.coe_le_coe.mpr hq)) := rfl

/-- Pointwise evaluation of `bernoulliPMF`. -/
@[simp, grind =]
lemma bernoulliPMF_apply (q : ℝ≥0) (hq : q ≤ 1) (b : Bool) :
    bernoulliPMF q hq b = cond b (q : ℝ≥0∞) (1 - (q : ℝ≥0∞)) := rfl

/-- Joint product distribution of independent inputs `X_1 ~ Be(q₁)` and `X_2 ~ Be(q₂)`. -/
@[expose] def asymmXorMeasure (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    Measure (Bool × Bool) :=
  (bernoulliPMF q₁ hq₁).toMeasure.prod (bernoulliPMF q₂ hq₂).toMeasure

/-- Definitional unfolding of `asymmXorMeasure`. -/
lemma asymmXorMeasure_def (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    asymmXorMeasure q₁ q₂ hq₁ hq₂ =
      (bernoulliPMF q₁ hq₁).toMeasure.prod (bernoulliPMF q₂ hq₂).toMeasure := rfl

instance instIsProbabilityMeasureAsymmXorMeasure
    (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    IsProbabilityMeasure (asymmXorMeasure q₁ q₂ hq₁ hq₂) := by
  rw [asymmXorMeasure_def]
  infer_instance

/-- Candidate source random variables `(X_1, X_2)` on `Bool × Bool`. -/
@[expose] def xorSrc (i : Fin 2) (p : Bool × Bool) : Bool :=
  Fin.cases p.1 (fun _ ↦ p.2) i

/-- Definitional unfolding of `xorSrc`. -/
lemma xorSrc_def (i : Fin 2) :
    xorSrc i = fun p ↦ Fin.cases p.1 (fun _ ↦ p.2) i := rfl

/-- Pointwise evaluation of `xorSrc`. -/
@[simp, grind =]
lemma xorSrc_apply (i : Fin 2) (p : Bool × Bool) :
    xorSrc i p = Fin.cases p.1 (fun _ ↦ p.2) i := rfl

@[simp] private lemma fin_cases_two_one (a b : Bool) : Fin.cases a (fun _ ↦ b) (1 : Fin 2) = b := by
  change Fin.cases a (fun _ ↦ b) (Fin.succ 0) = b
  exact Fin.cases_succ (0 : Fin 1)
@[simp] private lemma xorSrc_zero (p : Bool × Bool) : xorSrc 0 p = p.1 := rfl
private lemma xorSrc_one (p : Bool × Bool) : xorSrc 1 p = p.2 := fin_cases_two_one p.1 p.2
/-- Logical exclusive-OR output `Y = XOR(X_1, X_2)` on `Bool × Bool`. -/
@[expose] def xorOut (p : Bool × Bool) : Bool := Bool.xor p.1 p.2
/-- Definitional unfolding of `xorOut`. -/
lemma xorOut_def : xorOut = fun p ↦ Bool.xor p.1 p.2 := rfl
/-- Pointwise evaluation of `xorOut`. -/
@[simp, grind =]
lemma xorOut_apply (p : Bool × Bool) : xorOut p = Bool.xor p.1 p.2 := rfl
private lemma bernoulliPMF_toMeasure_real (q : ℝ≥0) (hq : q ≤ 1) (b : Bool) :
    (bernoulliPMF q hq).toMeasure.real {b} = if b then (q : ℝ) else 1 - (q : ℝ) := by
  rw [Measure.real, (bernoulliPMF q hq).toMeasure_apply_singleton b (measurableSet_singleton b),
    bernoulliPMF_apply]
  cases b
  · rw [Bool.cond_false, ite_eq_right_iff.mpr (by intro h; cases h),
      ENNReal.toReal_sub_of_le (by exact_mod_cast hq : (q : ℝ≥0∞) ≤ 1) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.coe_toReal]
  · simp
private lemma asymmXorMeasure_real_singleton (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1)
    (b₁ b₂ : Bool) :
    (asymmXorMeasure q₁ q₂ hq₁ hq₂).real {(b₁, b₂)} =
      (if b₁ then (q₁ : ℝ) else 1 - (q₁ : ℝ)) * (if b₂ then (q₂ : ℝ) else 1 - (q₂ : ℝ)) := by
  rw [asymmXorMeasure_def, Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
    bernoulliPMF_toMeasure_real, bernoulliPMF_toMeasure_real]

private lemma shannonEntropyRVReal_xorOut (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    shannonEntropyRVReal xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂) =
      Real.binEntropy ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have htrue_set : xorOut ⁻¹' {true} = {(false, true)} ∪ {(true, false)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have hfalse_set : xorOut ⁻¹' {false} = {(false, false)} ∪ {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have htrue : (μ.map xorOut).real {true} = (q₁ : ℝ) + q₂ - 2 * q₁ * q₂ := by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
      htrue_set, measure_union (by simp) (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← Measure.real, ← Measure.real,
      asymmXorMeasure_real_singleton, asymmXorMeasure_real_singleton]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  have hfalse : (μ.map xorOut).real {false} = 1 - ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) := by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton false),
      hfalse_set, measure_union (by simp) (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ← Measure.real, ← Measure.real,
      asymmXorMeasure_real_singleton, asymmXorMeasure_real_singleton]
    simp only [Bool.false_eq_true, ↓reduceIte]
    ring
  rw [htrue, hfalse, add_comm]

/-- Conditional mutual information `I(X_1; Y | X_2)` equals `H_b(q₁)` for `X_1 ~ Be(q₁)`,
`X_2 ~ Be(q₂)`, and `Y = XOR(X_1, X_2)`. -/
theorem asymmXor_condMutualInfo_X1_Y_X2 (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) (asymmXorMeasure q₁ q₂ hq₁ hq₂) =
      Real.binEntropy q₁ := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [condMutualInfoRVReal_comm (aemeas_disc _ _) (aemeas_disc _ _) (aemeas_disc _ _),
    condMutualInfoRVReal_eq_cond_sub (aemeas_disc _ _) (aemeas_disc _ _) (aemeas_disc _ _)]
  have hdet : condEntropyRVReal xorOut (fun p ↦ (xorSrc 0 p, xorSrc 1 p)) μ = 0 := by
    have heq : (fun p : Bool × Bool ↦ (xorSrc 0 p, xorSrc 1 p)) = id := by
      ext ⟨a, b⟩ <;> simp
    rw [heq]
    exact condEntropyRVReal_comp_self (g := xorOut) Measurable.of_discrete aemeasurable_id
  rw [hdet, sub_zero, condEntropyRVReal_def, condEntropyReal_def,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  let ρ := μ.map fun p ↦ (xorOut p, xorSrc 1 p)
  have hsnd : ρ.snd = (bernoulliPMF q₂ hq₂).toMeasure := by
    dsimp only [ρ]
    rw [Measure.snd_map_prodMk Measurable.of_discrete Measurable.of_discrete]
    dsimp only [μ]
    rw [asymmXorMeasure_def, show xorSrc 1 = Prod.snd from funext xorSrc_one,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hcell : ∀ a b : Bool, ρ.real {(a, b)} = μ.real {(Bool.xor a b, b)} := fun a b ↦ by
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton (a, b)),
      Measure.real]
    congr 2
    ext ⟨x, y⟩
    cases x <;> cases y <;> cases a <;> cases b <;> simp
  change (ρ.real {(true, true)} * Real.log (ρ.snd.real {true} / ρ.real {(true, true)}) +
      ρ.real {(false, true)} * Real.log (ρ.snd.real {true} / ρ.real {(false, true)})) +
    (ρ.real {(true, false)} * Real.log (ρ.snd.real {false} / ρ.real {(true, false)}) +
      ρ.real {(false, false)} * Real.log (ρ.snd.real {false} / ρ.real {(false, false)})) = _
  rw [hsnd, bernoulliPMF_toMeasure_real, bernoulliPMF_toMeasure_real,
    hcell, hcell, hcell, hcell,
    asymmXorMeasure_real_singleton, asymmXorMeasure_real_singleton,
    asymmXorMeasure_real_singleton, asymmXorMeasure_real_singleton]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true]
  have h1 : ((1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ))) *
      Real.log ((1 - (q₂ : ℝ)) / ((1 - (q₁ : ℝ)) * (1 - (q₂ : ℝ)))) +
      ((q₁ : ℝ) * (1 - (q₂ : ℝ))) *
      Real.log ((1 - (q₂ : ℝ)) / ((q₁ : ℝ) * (1 - (q₂ : ℝ)))) =
      (1 - (q₂ : ℝ)) * Real.binEntropy q₁ := by
    by_cases hq2_one : (q₂ : ℝ) = 1
    · simp [hq2_one]
    · have h1q2 : 1 - (q₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq2_one)
      rw [mul_comm (1 - (q₁ : ℝ)) (1 - (q₂ : ℝ)), mul_comm (q₁ : ℝ) (1 - (q₂ : ℝ)),
        div_mul_eq_div_div, div_self h1q2, one_div, div_mul_eq_div_div, div_self h1q2, one_div,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        Real.log_inv, Real.log_inv]
      ring
  have h2 : ((q₁ : ℝ) * (q₂ : ℝ)) *
      Real.log ((q₂ : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ))) +
      ((1 - (q₁ : ℝ)) * (q₂ : ℝ)) *
      Real.log ((q₂ : ℝ) / ((1 - (q₁ : ℝ)) * (q₂ : ℝ))) =
      (q₂ : ℝ) * Real.binEntropy q₁ := by
    by_cases hq2_zero : (q₂ : ℝ) = 0
    · simp [hq2_zero]
    · rw [mul_comm (q₁ : ℝ) (q₂ : ℝ), mul_comm (1 - (q₁ : ℝ)) (q₂ : ℝ),
        div_mul_eq_div_div, div_self hq2_zero, one_div, div_mul_eq_div_div, div_self hq2_zero,
        one_div, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
        Real.log_inv, Real.log_inv]
      ring
  have hsum : (1 - (q₂ : ℝ)) * Real.binEntropy q₁ + (q₂ : ℝ) * Real.binEntropy q₁ =
      Real.binEntropy q₁ := by ring
  linarith [h1, h2, hsum]

/-- Conditional mutual information `I(X_2; Y | X_1)` equals `H_b(q₂)` for `X_1 ~ Be(q₁)`,
`X_2 ~ Be(q₂)`, and `Y = XOR(X_1, X_2)`. -/
theorem asymmXor_condMutualInfo_X2_Y_X1 (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) (asymmXorMeasure q₁ q₂ hq₁ hq₂) =
      Real.binEntropy q₂ := by
  have hswap_meas : (asymmXorMeasure q₁ q₂ hq₁ hq₂).map Prod.swap =
      asymmXorMeasure q₂ q₁ hq₂ hq₁ := by
    rw [asymmXorMeasure_def, asymmXorMeasure_def, Measure.prod_swap]
  have hswap_ent : condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0)
      (asymmXorMeasure q₁ q₂ hq₁ hq₂) =
      condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1)
        ((asymmXorMeasure q₁ q₂ hq₁ hq₂).map Prod.swap) := by
    rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def, condEntropyRVReal_def,
      condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
      condEntropyRVReal_def, condEntropyRVReal_def,
      Measure.map_map Measurable.of_discrete measurable_swap,
      Measure.map_map Measurable.of_discrete measurable_swap,
      Measure.map_map Measurable.of_discrete measurable_swap]
    have hc1 : ((fun p : Bool × Bool ↦ (xorSrc 0 p, xorSrc 1 p)) ∘ Prod.swap) =
        fun p : Bool × Bool ↦ (xorSrc 1 p, xorSrc 0 p) := by
      ext ⟨a, b⟩ <;> rfl
    have hc2 : ((fun p : Bool × Bool ↦ (xorOut p, xorSrc 1 p)) ∘ Prod.swap) =
        fun p : Bool × Bool ↦ (xorOut p, xorSrc 0 p) := by
      ext ⟨a, b⟩ <;> simp [Bool.xor_comm]
    have hc3 : ((fun p : Bool × Bool ↦ ((xorSrc 0 p, xorOut p), xorSrc 1 p)) ∘ Prod.swap) =
        fun p : Bool × Bool ↦ ((xorSrc 1 p, xorOut p), xorSrc 0 p) := by
      ext ⟨a, b⟩ <;> simp [Bool.xor_comm]
    rw [hc1, hc2, hc3]
  rw [hswap_ent, hswap_meas, asymmXor_condMutualInfo_X1_Y_X2]

/-- Mutual information `I(X_1; Y)` in nats for `X_1 ~ Be(q₁)`, `X_2 ~ Be(q₂)`,
`Y = XOR(X_1, X_2)`. -/
theorem asymmXor_mutualInfo_X1_Y (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    (mutualInfoRV (xorSrc 0) xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂)).toReal =
      Real.binEntropy ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) - Real.binEntropy q₂ := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [mutualInfoRV_comm (aemeas_disc _ _) (aemeas_disc _ _),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (aemeas_disc _ _) (aemeas_disc _ _),
    shannonEntropyRVReal_xorOut]
  have hcond : condEntropyRVReal xorOut (xorSrc 0) μ = Real.binEntropy q₂ := by
    have h1 := asymmXor_condMutualInfo_X2_Y_X1 q₁ q₂ hq₁ hq₂
    rw [condMutualInfoRVReal_comm (aemeas_disc _ _) (aemeas_disc _ _) (aemeas_disc _ _),
      condMutualInfoRVReal_eq_cond_sub (aemeas_disc _ _) (aemeas_disc _ _)
        (aemeas_disc _ _)] at h1
    have hdet : condEntropyRVReal xorOut (fun p ↦ (xorSrc 1 p, xorSrc 0 p)) μ = 0 := by
      let g : Bool × Bool → Bool := fun p ↦ Bool.xor p.2 p.1
      have heq : xorOut = g ∘ fun p ↦ (xorSrc 1 p, xorSrc 0 p) := by
        ext ⟨a, b⟩
        cases a <;> cases b <;> simp [g]
      rw [heq]
      exact condEntropyRVReal_comp_self (g := g) Measurable.of_discrete (aemeas_disc _ _)
    rw [hdet, sub_zero] at h1
    exact h1
  rw [hcond]

/-- Mutual information `I(X_2; Y)` in nats for `X_1 ~ Be(q₁)`, `X_2 ~ Be(q₂)`,
`Y = XOR(X_1, X_2)`. -/
theorem asymmXor_mutualInfo_X2_Y (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    (mutualInfoRV (xorSrc 1) xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂)).toReal =
      Real.binEntropy ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) - Real.binEntropy q₁ := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [mutualInfoRV_comm (aemeas_disc _ _) (aemeas_disc _ _),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (aemeas_disc _ _) (aemeas_disc _ _),
    shannonEntropyRVReal_xorOut]
  have hcond : condEntropyRVReal xorOut (xorSrc 1) μ = Real.binEntropy q₁ := by
    have h1 := asymmXor_condMutualInfo_X1_Y_X2 q₁ q₂ hq₁ hq₂
    rw [condMutualInfoRVReal_comm (aemeas_disc _ _) (aemeas_disc _ _) (aemeas_disc _ _),
      condMutualInfoRVReal_eq_cond_sub (aemeas_disc _ _) (aemeas_disc _ _)
        (aemeas_disc _ _)] at h1
    have hdet : condEntropyRVReal xorOut (fun p ↦ (xorSrc 0 p, xorSrc 1 p)) μ = 0 := by
      have heq : (fun p : Bool × Bool ↦ (xorSrc 0 p, xorSrc 1 p)) = id := by
        ext ⟨a, b⟩ <;> rfl
      rw [heq]
      exact condEntropyRVReal_comp_self (g := xorOut) Measurable.of_discrete aemeasurable_id
    rw [hdet, sub_zero] at h1
    exact h1
  rw [hcond]

/-- Joint mutual information `I({X_1, X_2}; Y)` in nats for `X_1 ~ Be(q₁)`, `X_2 ~ Be(q₂)`,
`Y = XOR(X_1, X_2)`. -/
theorem asymmXor_mutualInfo_pair_Y (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂)).toReal =
      Real.binEntropy ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [mutualInfoRV_comm (aemeas_disc _ _) (aemeas_disc _ _),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (aemeas_disc _ _) (aemeas_disc _ _),
    shannonEntropyRVReal_xorOut]
  let g : (↥(Finset.univ : Finset (Fin 2)) → Bool) → Bool :=
    fun f ↦ xorOut (f ⟨0, Finset.mem_univ 0⟩, f ⟨1, Finset.mem_univ 1⟩)
  have heq : xorOut = g ∘ subFamily xorSrc Finset.univ := by
    ext ⟨a, b⟩; rfl
  rw [heq, condEntropyRVReal_comp_self (g := g) Measurable.of_discrete (aemeas_disc _ _),
    sub_zero]

private lemma xorSrc_comp_zero :
    singletonFinsetBoolEquiv ({0} : Finset (Fin 2)) 0 (by decide) (by decide) ∘ xorSrc 0 =
      subFamily xorSrc {0} := by
  ext ⟨a, b⟩ ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
private lemma xorSrc_comp_one :
    singletonFinsetBoolEquiv ({1} : Finset (Fin 2)) 1 (by decide) (by decide) ∘ xorSrc 1 =
      subFamily xorSrc {1} := by
  ext ⟨a, b⟩ ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl
private lemma xorSrc_subFamily_empty :
    subFamily xorSrc (∅ : Finset (Fin 2)) = fun _ ↦ default := by
  ext ⟨a, b⟩ ⟨j, hj⟩; exact False.elim (Finset.notMem_empty j hj)
private lemma asymmXor_octeReal_zero (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    octeReal xorSrc xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂) {0} =
      min (Real.binEntropy ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) - Real.binEntropy q₂)
        (Real.binEntropy q₁) := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [octeReal_def, show (Finset.univ \ {0} : Finset (Fin 2)).powerset = {∅, {1}} by decide]
  have himg : ((fun S ↦ condMutualInfoRVReal (subFamily xorSrc {0}) xorOut
      (subFamily xorSrc S) μ) ''
      (({∅, {1}} : Finset (Finset (Fin 2))) : Set (Finset (Fin 2)))) =
      {condMutualInfoRVReal (subFamily xorSrc {0}) xorOut (subFamily xorSrc ∅) μ,
       condMutualInfoRVReal (subFamily xorSrc {0}) xorOut (subFamily xorSrc {1}) μ} := by
    ext r; simp
  rw [himg, csInf_pair]
  have h_empty : condMutualInfoRVReal (subFamily xorSrc {0}) xorOut (subFamily xorSrc ∅) μ =
      Real.binEntropy ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) - Real.binEntropy q₂ := by
    rw [← toReal_condMutualInfoRV_eq_condMutualInfoRVReal
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
      condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete default xorSrc_subFamily_empty,
      ← xorSrc_comp_zero,
      mutualInfoRV_comp_equiv_left _ Measurable.of_discrete Measurable.of_discrete,
      asymmXor_mutualInfo_X1_Y]
  have h_one : condMutualInfoRVReal (subFamily xorSrc {0}) xorOut (subFamily xorSrc {1}) μ =
      Real.binEntropy q₁ := by
    rw [← xorSrc_comp_zero, ← xorSrc_comp_one,
      condMutualInfoRVReal_comp_equiv_left _ Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRVReal_comp_equiv_cond _ Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      asymmXor_condMutualInfo_X1_Y_X2]
  rw [h_empty, h_one]
private lemma asymmXor_octeReal_one (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    octeReal xorSrc xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂) {1} =
      min (Real.binEntropy ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) - Real.binEntropy q₁)
        (Real.binEntropy q₂) := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [octeReal_def, show (Finset.univ \ {1} : Finset (Fin 2)).powerset = {∅, {0}} by decide]
  have himg : ((fun S ↦ condMutualInfoRVReal (subFamily xorSrc {1}) xorOut
      (subFamily xorSrc S) μ) ''
      (({∅, {0}} : Finset (Finset (Fin 2))) : Set (Finset (Fin 2)))) =
      {condMutualInfoRVReal (subFamily xorSrc {1}) xorOut (subFamily xorSrc ∅) μ,
       condMutualInfoRVReal (subFamily xorSrc {1}) xorOut (subFamily xorSrc {0}) μ} := by
    ext r; simp
  rw [himg, csInf_pair]
  have h_empty : condMutualInfoRVReal (subFamily xorSrc {1}) xorOut (subFamily xorSrc ∅) μ =
      Real.binEntropy ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) - Real.binEntropy q₁ := by
    rw [← toReal_condMutualInfoRV_eq_condMutualInfoRVReal
        Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
      condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete default xorSrc_subFamily_empty,
      ← xorSrc_comp_one,
      mutualInfoRV_comp_equiv_left _ Measurable.of_discrete Measurable.of_discrete,
      asymmXor_mutualInfo_X2_Y]
  have h_zero : condMutualInfoRVReal (subFamily xorSrc {1}) xorOut (subFamily xorSrc {0}) μ =
      Real.binEntropy q₂ := by
    rw [← xorSrc_comp_one, ← xorSrc_comp_zero,
      condMutualInfoRVReal_comp_equiv_left _ Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRVReal_comp_equiv_cond _ Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      asymmXor_condMutualInfo_X2_Y_X1]
  rw [h_empty, h_zero]
private lemma asymmXor_octeReal_univ (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    octeReal xorSrc xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂) Finset.univ =
      Real.binEntropy ((q₁ : ℝ) + q₂ - 2 * q₁ * q₂) := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [octeReal_def, Finset.sdiff_self, Finset.powerset_empty]
  have himg : ((fun S ↦ condMutualInfoRVReal (subFamily xorSrc Finset.univ) xorOut
      (subFamily xorSrc S) μ) '' (({∅} : Finset (Finset (Fin 2))) : Set (Finset (Fin 2)))) =
      {condMutualInfoRVReal (subFamily xorSrc Finset.univ) xorOut (subFamily xorSrc ∅) μ} := by
    ext r; simp
  rw [himg, csInf_singleton,
    ← toReal_condMutualInfoRV_eq_condMutualInfoRVReal
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
    condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete default xorSrc_subFamily_empty,
    asymmXor_mutualInfo_pair_Y]

private lemma asymmXor_hasCausalEffect_zero_iff (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    HasCausalEffect xorSrc xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂) {0} ↔
      0 < (mutualInfoRV (xorSrc 0) xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂)).toReal ∧
        0 < condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1)
          (asymmXorMeasure q₁ q₂ hq₁ hq₂) := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [hasCausalEffect_iff]
  have h0_eq : condMutualInfoRV (subFamily xorSrc {0}) xorOut (subFamily xorSrc ∅) μ =
      ENNReal.ofReal (mutualInfoRV (xorSrc 0) xorOut μ).toReal := by
    rw [condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete default xorSrc_subFamily_empty,
      ← xorSrc_comp_zero,
      ← ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype _ _ _),
      mutualInfoRV_comp_equiv_left _ Measurable.of_discrete Measurable.of_discrete]
  have h1_eq : condMutualInfoRV (subFamily xorSrc {0}) xorOut (subFamily xorSrc {1}) μ =
      ENNReal.ofReal (condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μ) := by
    rw [← xorSrc_comp_zero, ← xorSrc_comp_one,
      condMutualInfoRV_comp_equiv_left _ Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRV_comp_equiv_cond _ Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRV_eq_ofReal_condMutualInfoRVReal Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hmi, hcmi⟩ S hS ↦ ?_⟩
  · have h' := h ∅ (by decide)
    rwa [h0_eq, ENNReal.ofReal_pos] at h'
  · have h' := h {1} (by decide)
    rwa [h1_eq, ENNReal.ofReal_pos] at h'
  · have hS' : S ⊆ ({1} : Finset (Fin 2)) := by
      have hsdiff : (Finset.univ \ {0} : Finset (Fin 2)) = {1} := by decide
      rwa [hsdiff] at hS
    rcases Finset.subset_singleton_iff.mp hS' with rfl | rfl
    · rw [h0_eq]; exact ENNReal.ofReal_pos.mpr hmi
    · rw [h1_eq]; exact ENNReal.ofReal_pos.mpr hcmi

private lemma asymmXor_hasCausalEffect_one_iff (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1) :
    HasCausalEffect xorSrc xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂) {1} ↔
      0 < (mutualInfoRV (xorSrc 1) xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂)).toReal ∧
        0 < condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0)
          (asymmXorMeasure q₁ q₂ hq₁ hq₂) := by
  let μ := asymmXorMeasure q₁ q₂ hq₁ hq₂
  rw [hasCausalEffect_iff]
  have h0_eq : condMutualInfoRV (subFamily xorSrc {1}) xorOut (subFamily xorSrc ∅) μ =
      ENNReal.ofReal (mutualInfoRV (xorSrc 1) xorOut μ).toReal := by
    rw [condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete default xorSrc_subFamily_empty,
      ← xorSrc_comp_one,
      ← ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype _ _ _),
      mutualInfoRV_comp_equiv_left _ Measurable.of_discrete Measurable.of_discrete]
  have h1_eq : condMutualInfoRV (subFamily xorSrc {1}) xorOut (subFamily xorSrc {0}) μ =
      ENNReal.ofReal (condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μ) := by
    rw [← xorSrc_comp_one, ← xorSrc_comp_zero,
      condMutualInfoRV_comp_equiv_left _ Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRV_comp_equiv_cond _ Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete,
      condMutualInfoRV_eq_ofReal_condMutualInfoRVReal Measurable.of_discrete Measurable.of_discrete
        Measurable.of_discrete]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hmi, hcmi⟩ S hS ↦ ?_⟩
  · have h' := h ∅ (by decide)
    rwa [h0_eq, ENNReal.ofReal_pos] at h'
  · have h' := h {0} (by decide)
    rwa [h1_eq, ENNReal.ofReal_pos] at h'
  · have hS' : S ⊆ ({0} : Finset (Fin 2)) := by
      have hsdiff : (Finset.univ \ {1} : Finset (Fin 2)) = {0} := by decide
      rwa [hsdiff] at hS
    rcases Finset.subset_singleton_iff.mp hS' with rfl | rfl
    · rw [h0_eq]; exact ENNReal.ofReal_pos.mpr hmi
    · rw [h1_eq]; exact ENNReal.ofReal_pos.mpr hcmi

private lemma asymmXor_hasCausalEffect_univ (q₁ q₂ : ℝ≥0) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ ≤ 1)
    (hpos : 0 < (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut
      (asymmXorMeasure q₁ q₂ hq₁ hq₂)).toReal) :
    HasCausalEffect xorSrc xorOut (asymmXorMeasure q₁ q₂ hq₁ hq₂) {0, 1} := by
  have huniv01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [huniv01, hasCausalEffect_iff]
  intro S hS
  rw [Finset.sdiff_self, Finset.subset_empty] at hS
  subst hS
  rw [condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete default xorSrc_subFamily_empty,
    ← ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype _ _ _)]
  exact ENNReal.ofReal_pos.mpr hpos

section NumericalBounds

private lemma log_seven_bounds : (1.9459 : ℝ) < Real.log 7 ∧ Real.log 7 < (1.9460 : ℝ) := by
  have z := Real.abs_log_sub_add_sum_range_le (x := (1 : ℝ) / 8) (by norm_num) 8
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at z
  norm_num [Finset.sum_range_succ] at z
  rw [Real.log_div (by norm_num) (by norm_num),
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at z
  have h2 := Real.log_two_gt_d9; have h2' := Real.log_two_lt_d9
  obtain ⟨hz1, hz2⟩ := abs_le.mp z
  exact ⟨by linarith, by linarith⟩
private lemma log_nineteen_bounds : (2.9444 : ℝ) < Real.log 19 ∧ Real.log 19 < (2.9445 : ℝ) := by
  have z := Real.abs_log_sub_add_sum_range_le (x := (1 : ℝ) / 20) (by norm_num) 5
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)] at z
  norm_num [Finset.sum_range_succ] at z
  rw [Real.log_div (by norm_num) (by norm_num),
    show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow] at z
  have h2 := Real.log_two_gt_d9; have h2' := Real.log_two_lt_d9
  have h5 := Real.log_five_gt_d9; have h5' := Real.log_five_lt_d9
  obtain ⟨hz1, hz2⟩ := abs_le.mp z
  exact ⟨by linarith, by linarith⟩
private lemma log_thirtyone_bounds : (3.4339 : ℝ) < Real.log 31 ∧ Real.log 31 < (3.4340 : ℝ) := by
  have z := Real.abs_log_sub_add_sum_range_le (x := (1 : ℝ) / 32) (by norm_num) 4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 32)] at z
  norm_num [Finset.sum_range_succ] at z
  rw [Real.log_div (by norm_num) (by norm_num),
    show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at z
  have h2 := Real.log_two_gt_d9; have h2' := Real.log_two_lt_d9
  obtain ⟨hz1, hz2⟩ := abs_le.mp z
  exact ⟨by linarith, by linarith⟩
private lemma binEntropy_four_fifths_bits_bounds :
    (720 / 1000 : ℝ) < Real.binEntropy (4 / 5) / Real.log 2 ∧
      Real.binEntropy (4 / 5) / Real.log 2 < (725 / 1000 : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have heq : Real.binEntropy (4 / 5) = Real.log 5 - (8 / 5) * Real.log 2 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      show (1 - (4 : ℝ) / 5) = 1 / 5 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  rw [heq, lt_div_iff₀ hlog2, div_lt_iff₀ hlog2]
  have h2 := Real.log_two_gt_d9; have h2' := Real.log_two_lt_d9
  have h5 := Real.log_five_gt_d9; have h5' := Real.log_five_lt_d9
  constructor <;> linarith
private lemma binEntropy_seven_tenths_bits_bounds :
    (880 / 1000 : ℝ) < Real.binEntropy (7 / 10) / Real.log 2 ∧
      Real.binEntropy (7 / 10) / Real.log 2 < (885 / 1000 : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have heq : Real.binEntropy (7 / 10) =
      Real.log 2 + Real.log 5 - (7 / 10) * Real.log 7 - (3 / 10) * Real.log 3 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      show (1 - (7 : ℝ) / 10) = 3 / 10 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [heq, lt_div_iff₀ hlog2, div_lt_iff₀ hlog2]
  have h2 := Real.log_two_gt_d9; have h2' := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9; have h3' := Real.log_three_lt_d9
  have h5 := Real.log_five_gt_d9; have h5' := Real.log_five_lt_d9
  obtain ⟨h7, h7'⟩ := log_seven_bounds
  constructor <;> linarith
private lemma binEntropy_nineteen_fiftieths_bits_bounds :
    (956 / 1000 : ℝ) < Real.binEntropy (19 / 50) / Real.log 2 ∧
      Real.binEntropy (19 / 50) / Real.log 2 < (964 / 1000 : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have heq : Real.binEntropy (19 / 50) =
      Real.log 2 + 2 * Real.log 5 - (19 / 50) * Real.log 19 - (31 / 50) * Real.log 31 := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      show (1 - (19 : ℝ) / 50) = 31 / 50 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (50 : ℝ) = 2 * 5 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    ring
  rw [heq, lt_div_iff₀ hlog2, div_lt_iff₀ hlog2]
  have h2 := Real.log_two_gt_d9; have h2' := Real.log_two_lt_d9
  have h5 := Real.log_five_gt_d9; have h5' := Real.log_five_lt_d9
  obtain ⟨h19, h19'⟩ := log_nineteen_bounds
  obtain ⟨h31, h31'⟩ := log_thirtyone_bounds
  constructor <;> linarith

end NumericalBounds

/-- Table I, Case A (`q₁ = 1/2, q₂ = 1/2`): uniform joint cell probabilities `(1/4, 1/4, 1/4, 1/4)`,
exact bit values `(0, 0, 1, 1, 1)`, `octeBits` values `(0, 0, 1)`, and `HasCausalEffect` holding
if and only if `I = Finset.univ`. -/
theorem xor_table_caseA :
    let q₁ : ℝ≥0 := 1 / 2
    let q₂ : ℝ≥0 := 1 / 2
    let hq₁ : q₁ ≤ 1 := by norm_num
    let hq₂ : q₂ ≤ 1 := by norm_num
    let μA := asymmXorMeasure q₁ q₂ hq₁ hq₂
    (μA.real {(false, false)} = 1 / 4 ∧ μA.real {(false, true)} = 1 / 4 ∧
      μA.real {(true, false)} = 1 / 4 ∧ μA.real {(true, true)} = 1 / 4) ∧
    ((mutualInfoRV (xorSrc 0) xorOut μA).toReal / Real.log 2 = 0 ∧
      (mutualInfoRV (xorSrc 1) xorOut μA).toReal / Real.log 2 = 0 ∧
      condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μA / Real.log 2 = 1 ∧
      condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μA / Real.log 2 = 1 ∧
      (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μA).toReal / Real.log 2 = 1) ∧
    (octeBits xorSrc xorOut μA {0} = 0 ∧
      octeBits xorSrc xorOut μA {1} = 0 ∧
      octeBits xorSrc xorOut μA {0, 1} = 1) ∧
    (∀ I : Finset (Fin 2), HasCausalEffect xorSrc xorOut μA I ↔ I = Finset.univ) := by
  intro q₁ q₂ hq₁ hq₂ μA
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsum_q : (q₁ : ℝ) + q₂ - 2 * q₁ * q₂ = 2⁻¹ := by dsimp [q₁, q₂]; norm_num
  have hq1_val : (q₁ : ℝ) = 2⁻¹ := by dsimp [q₁]; norm_num
  have hq2_val : (q₂ : ℝ) = 2⁻¹ := by dsimp [q₂]; norm_num
  have hcells : μA.real {(false, false)} = 1 / 4 ∧ μA.real {(false, true)} = 1 / 4 ∧
      μA.real {(true, false)} = 1 / 4 ∧ μA.real {(true, true)} = 1 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [asymmXorMeasure_real_singleton]; dsimp [q₁, q₂]; norm_num
  have hmi1 : (mutualInfoRV (xorSrc 0) xorOut μA).toReal = 0 := by
    rw [asymmXor_mutualInfo_X1_Y, hsum_q, hq2_val, sub_self]
  have hmi2 : (mutualInfoRV (xorSrc 1) xorOut μA).toReal = 0 := by
    rw [asymmXor_mutualInfo_X2_Y, hsum_q, hq1_val, sub_self]
  have hcmi1 : condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μA = Real.log 2 := by
    rw [asymmXor_condMutualInfo_X1_Y_X2, hq1_val, Real.binEntropy_two_inv]
  have hcmi2 : condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μA = Real.log 2 := by
    rw [asymmXor_condMutualInfo_X2_Y_X1, hq2_val, Real.binEntropy_two_inv]
  have hmipair : (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μA).toReal = Real.log 2 := by
    rw [asymmXor_mutualInfo_pair_Y, hsum_q, Real.binEntropy_two_inv]
  have hbits : (mutualInfoRV (xorSrc 0) xorOut μA).toReal / Real.log 2 = 0 ∧
      (mutualInfoRV (xorSrc 1) xorOut μA).toReal / Real.log 2 = 0 ∧
      condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μA / Real.log 2 = 1 ∧
      condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μA / Real.log 2 = 1 ∧
      (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μA).toReal / Real.log 2 = 1 :=
    ⟨by simp [hmi1], by simp [hmi2], by rw [hcmi1, div_self hlog2],
      by rw [hcmi2, div_self hlog2], by rw [hmipair, div_self hlog2]⟩
  have huniv01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have hocte : octeBits xorSrc xorOut μA {0} = 0 ∧
      octeBits xorSrc xorOut μA {1} = 0 ∧
      octeBits xorSrc xorOut μA {0, 1} = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [octeBits_def, asymmXor_octeReal_zero, hsum_q, hq1_val,
        Real.binEntropy_two_inv, sub_self, min_eq_left (Real.log_nonneg (by norm_num)), zero_div]
    · rw [octeBits_def, asymmXor_octeReal_one, hsum_q, hq1_val,
        Real.binEntropy_two_inv, sub_self, min_eq_left (Real.log_nonneg (by norm_num)), zero_div]
    · rw [huniv01, octeBits_def, asymmXor_octeReal_univ, hsum_q, Real.binEntropy_two_inv,
        div_self hlog2]
  have hcausal : ∀ I : Finset (Fin 2), HasCausalEffect xorSrc xorOut μA I ↔ I = Finset.univ := by
    intro I
    refine ⟨fun h ↦ ?_, fun hI ↦ ?_⟩
    · by_contra hne
      have hsub : I = ∅ ∨ I = {0} ∨ I = {1} := by clear h; revert I; decide
      rcases hsub with rfl | rfl | rfl
      · have h0 := h ∅ (Finset.empty_subset _)
        rw [condMutualInfoRV_const_cond Measurable.of_discrete Measurable.of_discrete
            Measurable.of_discrete default xorSrc_subFamily_empty,
          (mutualInfoRV_eq_zero_iff_indepFun (aemeas_disc _ _) (aemeas_disc _ _)).mpr
            (xorSrc_subFamily_empty ▸
              indepFun_const_left (X := xorOut) (default : ↥(∅ : Finset (Fin 2)) → Bool))] at h0
        exact lt_irrefl 0 h0
      · rw [asymmXor_hasCausalEffect_zero_iff, hmi1] at h; exact lt_irrefl 0 h.1
      · rw [asymmXor_hasCausalEffect_one_iff, hmi2] at h; exact lt_irrefl 0 h.1
    · rw [hI, ← huniv01]
      exact asymmXor_hasCausalEffect_univ q₁ q₂ hq₁ hq₂ (hmipair ▸ Real.log_pos (by norm_num))
  exact ⟨hcells, hbits, hocte, hcausal⟩

/-- Table I, Case B (`q₁ = 1/2, q₂ = 4/5`): joint cell probabilities `(1/10, 2/5, 1/10, 2/5)`,
exact bit values `I(X_2, Y) = 0`, `I(X_1, Y | X_2) / log 2 = 1`, `I({X_1, X_2}, Y) / log 2 = 1`,
tight rational bounds on `I(X_1, Y)` and `I(X_2, Y | X_1)`, `HasCausalEffect` holding for `{0}`
and `{0, 1}` while failing for `{1}`, and `octeBits {0} < octeBits {0, 1}`. -/
theorem xor_table_caseB :
    let q₁ : ℝ≥0 := 1 / 2
    let q₂ : ℝ≥0 := 4 / 5
    let hq₁ : q₁ ≤ 1 := by norm_num
    let hq₂ : q₂ ≤ 1 := NNReal.coe_le_coe.mp (by dsimp [q₂]; norm_num)
    let μB := asymmXorMeasure q₁ q₂ hq₁ hq₂
    (μB.real {(false, false)} = 1 / 10 ∧ μB.real {(false, true)} = 2 / 5 ∧
      μB.real {(true, false)} = 1 / 10 ∧ μB.real {(true, true)} = 2 / 5) ∧
    ((mutualInfoRV (xorSrc 1) xorOut μB).toReal / Real.log 2 = 0 ∧
      condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μB / Real.log 2 = 1 ∧
      (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μB).toReal / Real.log 2 = 1 ∧
      (27 / 100 : ℝ) < (mutualInfoRV (xorSrc 0) xorOut μB).toReal / Real.log 2 ∧
      (mutualInfoRV (xorSrc 0) xorOut μB).toReal / Real.log 2 < (29 / 100 : ℝ) ∧
      (71 / 100 : ℝ) < condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μB / Real.log 2 ∧
      condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μB / Real.log 2 < (73 / 100 : ℝ)) ∧
    (HasCausalEffect xorSrc xorOut μB {0} ∧
      ¬ HasCausalEffect xorSrc xorOut μB {1} ∧
      HasCausalEffect xorSrc xorOut μB {0, 1}) ∧
    octeBits xorSrc xorOut μB {0} < octeBits xorSrc xorOut μB {0, 1} := by
  intro q₁ q₂ hq₁ hq₂ μB
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hsum_q : (q₁ : ℝ) + q₂ - 2 * q₁ * q₂ = 2⁻¹ := by dsimp [q₁, q₂]; norm_num
  have hq1_val : (q₁ : ℝ) = 2⁻¹ := by dsimp [q₁]; norm_num
  have hq2_val : (q₂ : ℝ) = 4 / 5 := by dsimp [q₂]
  have hcells : μB.real {(false, false)} = 1 / 10 ∧ μB.real {(false, true)} = 2 / 5 ∧
      μB.real {(true, false)} = 1 / 10 ∧ μB.real {(true, true)} = 2 / 5 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [asymmXorMeasure_real_singleton]; dsimp [q₁, q₂]; norm_num
  have hmi2 : (mutualInfoRV (xorSrc 1) xorOut μB).toReal = 0 := by
    rw [asymmXor_mutualInfo_X2_Y, hsum_q, hq1_val, sub_self]
  have hcmi1 : condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μB = Real.log 2 := by
    rw [asymmXor_condMutualInfo_X1_Y_X2, hq1_val, Real.binEntropy_two_inv]
  have hmipair : (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μB).toReal = Real.log 2 := by
    rw [asymmXor_mutualInfo_pair_Y, hsum_q, Real.binEntropy_two_inv]
  have hmi1_bits : (mutualInfoRV (xorSrc 0) xorOut μB).toReal / Real.log 2 =
      1 - Real.binEntropy (4 / 5) / Real.log 2 := by
    rw [asymmXor_mutualInfo_X1_Y, hsum_q, hq2_val, Real.binEntropy_two_inv, sub_div, div_self hlog2]
  have hcmi2_bits : condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μB / Real.log 2 =
      Real.binEntropy (4 / 5) / Real.log 2 := by
    rw [asymmXor_condMutualInfo_X2_Y_X1, hq2_val]
  obtain ⟨hb45_lo, hb45_hi⟩ := binEntropy_four_fifths_bits_bounds
  have hbits : (mutualInfoRV (xorSrc 1) xorOut μB).toReal / Real.log 2 = 0 ∧
      condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μB / Real.log 2 = 1 ∧
      (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μB).toReal / Real.log 2 = 1 ∧
      (27 / 100 : ℝ) < (mutualInfoRV (xorSrc 0) xorOut μB).toReal / Real.log 2 ∧
      (mutualInfoRV (xorSrc 0) xorOut μB).toReal / Real.log 2 < (29 / 100 : ℝ) ∧
      (71 / 100 : ℝ) < condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μB / Real.log 2 ∧
      condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μB / Real.log 2 < (73 / 100 : ℝ) := by
    rw [hmi1_bits, hcmi2_bits]
    refine ⟨by simp [hmi2], by rw [hcmi1, div_self hlog2], by rw [hmipair, div_self hlog2],
      ?_, ?_, ?_, ?_⟩ <;> linarith
  have hmi1_pos : 0 < (mutualInfoRV (xorSrc 0) xorOut μB).toReal :=
    (div_pos_iff_of_pos_right hlog2_pos).mp (lt_trans (by norm_num) hbits.2.2.2.1)
  have hce0 : HasCausalEffect xorSrc xorOut μB {0} :=
    (asymmXor_hasCausalEffect_zero_iff q₁ q₂ hq₁ hq₂).mpr ⟨hmi1_pos, hcmi1 ▸ hlog2_pos⟩
  have hnce1 : ¬ HasCausalEffect xorSrc xorOut μB {1} := by
    rw [asymmXor_hasCausalEffect_one_iff, hmi2]
    exact fun h ↦ lt_irrefl 0 h.1
  have hce01 : HasCausalEffect xorSrc xorOut μB {0, 1} :=
    asymmXor_hasCausalEffect_univ q₁ q₂ hq₁ hq₂ (hmipair ▸ hlog2_pos)
  have huniv01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have hocte_lt : octeBits xorSrc xorOut μB {0} < octeBits xorSrc xorOut μB {0, 1} := by
    rw [huniv01, octeBits_def, octeBits_def, asymmXor_octeReal_zero, asymmXor_octeReal_univ,
      hsum_q, hq2_val, hq1_val, Real.binEntropy_two_inv, div_self hlog2]
    have hdiv_le : min (Real.log 2 - Real.binEntropy (4 / 5)) (Real.log 2) / Real.log 2 ≤
        (Real.log 2 - Real.binEntropy (4 / 5)) / Real.log 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlog2_pos.le
    rw [sub_div, div_self hlog2] at hdiv_le
    linarith
  exact ⟨hcells, hbits, ⟨hce0, hnce1, hce01⟩, hocte_lt⟩

/-- Table I, Case C (`q₁ = 7/10, q₂ = 4/5`): joint cell probabilities `(3/50, 6/25, 7/50, 14/25)`,
tight rational bounds on all five bit values, `HasCausalEffect` holding for `{0}`, `{1}`, and
`{0, 1}`, and `octeBits {0} < octeBits {0, 1}` and `octeBits {1} < octeBits {0, 1}`. -/
theorem xor_table_caseC :
    let q₁ : ℝ≥0 := 7 / 10
    let q₂ : ℝ≥0 := 4 / 5
    let hq₁ : q₁ ≤ 1 := NNReal.coe_le_coe.mp (by dsimp [q₁]; norm_num)
    let hq₂ : q₂ ≤ 1 := NNReal.coe_le_coe.mp (by dsimp [q₂]; norm_num)
    let μC := asymmXorMeasure q₁ q₂ hq₁ hq₂
    (μC.real {(false, false)} = 3 / 50 ∧ μC.real {(false, true)} = 6 / 25 ∧
      μC.real {(true, false)} = 7 / 50 ∧ μC.real {(true, true)} = 14 / 25) ∧
    ((23 / 100 : ℝ) < (mutualInfoRV (xorSrc 0) xorOut μC).toReal / Real.log 2 ∧
      (mutualInfoRV (xorSrc 0) xorOut μC).toReal / Real.log 2 < (25 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < (mutualInfoRV (xorSrc 1) xorOut μC).toReal / Real.log 2 ∧
      (mutualInfoRV (xorSrc 1) xorOut μC).toReal / Real.log 2 < (9 / 100 : ℝ) ∧
      (87 / 100 : ℝ) < condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μC / Real.log 2 ∧
      condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μC / Real.log 2 < (89 / 100 : ℝ) ∧
      (71 / 100 : ℝ) < condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μC / Real.log 2 ∧
      condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μC / Real.log 2 < (73 / 100 : ℝ) ∧
      (95 / 100 : ℝ) < (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μC).toReal / Real.log 2 ∧
      (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μC).toReal / Real.log 2 <
        (97 / 100 : ℝ)) ∧
    (HasCausalEffect xorSrc xorOut μC {0} ∧
      HasCausalEffect xorSrc xorOut μC {1} ∧
      HasCausalEffect xorSrc xorOut μC {0, 1}) ∧
    (octeBits xorSrc xorOut μC {0} < octeBits xorSrc xorOut μC {0, 1} ∧
      octeBits xorSrc xorOut μC {1} < octeBits xorSrc xorOut μC {0, 1}) := by
  intro q₁ q₂ hq₁ hq₂ μC
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_q : (q₁ : ℝ) + q₂ - 2 * q₁ * q₂ = 19 / 50 := by dsimp [q₁, q₂]; norm_num
  have hq1_val : (q₁ : ℝ) = 7 / 10 := by dsimp [q₁]
  have hq2_val : (q₂ : ℝ) = 4 / 5 := by dsimp [q₂]
  have hcells : μC.real {(false, false)} = 3 / 50 ∧ μC.real {(false, true)} = 6 / 25 ∧
      μC.real {(true, false)} = 7 / 50 ∧ μC.real {(true, true)} = 14 / 25 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [asymmXorMeasure_real_singleton]; dsimp [q₁, q₂]; norm_num
  obtain ⟨hb45_lo, hb45_hi⟩ := binEntropy_four_fifths_bits_bounds
  obtain ⟨hb710_lo, hb710_hi⟩ := binEntropy_seven_tenths_bits_bounds
  obtain ⟨hb1950_lo, hb1950_hi⟩ := binEntropy_nineteen_fiftieths_bits_bounds
  have hmi1_bits : (mutualInfoRV (xorSrc 0) xorOut μC).toReal / Real.log 2 =
      Real.binEntropy (19 / 50) / Real.log 2 - Real.binEntropy (4 / 5) / Real.log 2 := by
    rw [asymmXor_mutualInfo_X1_Y, hsum_q, hq2_val, sub_div]
  have hmi2_bits : (mutualInfoRV (xorSrc 1) xorOut μC).toReal / Real.log 2 =
      Real.binEntropy (19 / 50) / Real.log 2 - Real.binEntropy (7 / 10) / Real.log 2 := by
    rw [asymmXor_mutualInfo_X2_Y, hsum_q, hq1_val, sub_div]
  have hcmi1_bits : condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μC / Real.log 2 =
      Real.binEntropy (7 / 10) / Real.log 2 := by
    rw [asymmXor_condMutualInfo_X1_Y_X2, hq1_val]
  have hcmi2_bits : condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μC / Real.log 2 =
      Real.binEntropy (4 / 5) / Real.log 2 := by
    rw [asymmXor_condMutualInfo_X2_Y_X1, hq2_val]
  have hmipair_bits : (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μC).toReal / Real.log 2 =
      Real.binEntropy (19 / 50) / Real.log 2 := by
    rw [asymmXor_mutualInfo_pair_Y, hsum_q]
  have hbits : (23 / 100 : ℝ) < (mutualInfoRV (xorSrc 0) xorOut μC).toReal / Real.log 2 ∧
      (mutualInfoRV (xorSrc 0) xorOut μC).toReal / Real.log 2 < (25 / 100 : ℝ) ∧
      (7 / 100 : ℝ) < (mutualInfoRV (xorSrc 1) xorOut μC).toReal / Real.log 2 ∧
      (mutualInfoRV (xorSrc 1) xorOut μC).toReal / Real.log 2 < (9 / 100 : ℝ) ∧
      (87 / 100 : ℝ) < condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μC / Real.log 2 ∧
      condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μC / Real.log 2 < (89 / 100 : ℝ) ∧
      (71 / 100 : ℝ) < condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μC / Real.log 2 ∧
      condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μC / Real.log 2 < (73 / 100 : ℝ) ∧
      (95 / 100 : ℝ) < (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μC).toReal / Real.log 2 ∧
      (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μC).toReal / Real.log 2 <
        (97 / 100 : ℝ) := by
    rw [hmi1_bits, hmi2_bits, hcmi1_bits, hcmi2_bits, hmipair_bits]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hmi1_pos : 0 < (mutualInfoRV (xorSrc 0) xorOut μC).toReal :=
    (div_pos_iff_of_pos_right hlog2_pos).mp (lt_trans (by norm_num) hbits.1)
  have hmi2_pos : 0 < (mutualInfoRV (xorSrc 1) xorOut μC).toReal :=
    (div_pos_iff_of_pos_right hlog2_pos).mp (lt_trans (by norm_num) hbits.2.2.1)
  have hcmi1_pos : 0 < condMutualInfoRVReal (xorSrc 0) xorOut (xorSrc 1) μC :=
    (div_pos_iff_of_pos_right hlog2_pos).mp (lt_trans (by norm_num) hbits.2.2.2.2.1)
  have hcmi2_pos : 0 < condMutualInfoRVReal (xorSrc 1) xorOut (xorSrc 0) μC :=
    (div_pos_iff_of_pos_right hlog2_pos).mp (lt_trans (by norm_num) hbits.2.2.2.2.2.2.1)
  have hmipair_pos : 0 < (mutualInfoRV (subFamily xorSrc Finset.univ) xorOut μC).toReal :=
    (div_pos_iff_of_pos_right hlog2_pos).mp (lt_trans (by norm_num) hbits.2.2.2.2.2.2.2.2.1)
  have hce0 : HasCausalEffect xorSrc xorOut μC {0} :=
    (asymmXor_hasCausalEffect_zero_iff q₁ q₂ hq₁ hq₂).mpr ⟨hmi1_pos, hcmi1_pos⟩
  have hce1 : HasCausalEffect xorSrc xorOut μC {1} :=
    (asymmXor_hasCausalEffect_one_iff q₁ q₂ hq₁ hq₂).mpr ⟨hmi2_pos, hcmi2_pos⟩
  have hce01 : HasCausalEffect xorSrc xorOut μC {0, 1} :=
    asymmXor_hasCausalEffect_univ q₁ q₂ hq₁ hq₂ hmipair_pos
  have huniv01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  have hocte0_lt : octeBits xorSrc xorOut μC {0} < octeBits xorSrc xorOut μC {0, 1} := by
    rw [huniv01, octeBits_def, octeBits_def, asymmXor_octeReal_zero, asymmXor_octeReal_univ,
      hsum_q, hq2_val, hq1_val]
    have hdiv_le : min (Real.binEntropy (19 / 50) - Real.binEntropy (4 / 5))
        (Real.binEntropy (7 / 10)) / Real.log 2 ≤
        (Real.binEntropy (19 / 50) - Real.binEntropy (4 / 5)) / Real.log 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlog2_pos.le
    rw [sub_div] at hdiv_le
    linarith
  have hocte1_lt : octeBits xorSrc xorOut μC {1} < octeBits xorSrc xorOut μC {0, 1} := by
    rw [huniv01, octeBits_def, octeBits_def, asymmXor_octeReal_one, asymmXor_octeReal_univ,
      hsum_q, hq1_val, hq2_val]
    have hdiv_le : min (Real.binEntropy (19 / 50) - Real.binEntropy (7 / 10))
        (Real.binEntropy (4 / 5)) / Real.log 2 ≤
        (Real.binEntropy (19 / 50) - Real.binEntropy (7 / 10)) / Real.log 2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) hlog2_pos.le
    rw [sub_div] at hdiv_le
    linarith
  exact ⟨hcells, hbits, ⟨hce0, hce1, hce01⟩, ⟨hocte0_lt, hocte1_lt⟩⟩

end AsymmetricBernoulliXOR
end Papers.arxiv_2409_08295
