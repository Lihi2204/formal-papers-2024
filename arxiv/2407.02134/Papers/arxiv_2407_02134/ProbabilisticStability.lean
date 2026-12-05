module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Lang, Clélia de Mulatier, Rick Quax,
   Patrick Forré, "Abstract Markov Random Fields", arXiv:2407.02134 (v1),
   https://arxiv.org/abs/2407.02134v1, DOI: https://doi.org/10.46298/compositionality-8-1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Submonoid.Basic
public import Papers.arxiv_2407_02134.FIndepAndDual
public import Papers.arxiv_2407_02134.HuTheorem
public import Papers.arxiv_2407_02134.ProbabilisticIndep
public import Papers.arxiv_2407_02134.RandomVariables
public import Papers.arxiv_2407_02134.Separoids

import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Information Functions on AC Tuples and Restriction to Stable Probability Sets

Formalization of Sections 5.2 and 5.3 (`eq:absolutely_continuous_restriction` through
`thm:get_mrf_for_free_with_restriction`) of Leon Lang, Clélia de Mulatier, Rick Quax, and
Patrick Forré, *Abstract Markov Random Fields* (`arXiv:2407.02134v1`,
DOI `10.46298/compositionality-8-1`).

## Main declarations & source correspondence

From `markov_random_fields.tex` (`arXiv:2407.02134v1`):
- `eq:absolutely_continuous_restriction`, `eq:my_ab_group`: `PMFTuple`, `pmfTupleMeasurableSpace`,
  `acSet`, `measurableSet_acSet`, `condTuple`, `MeasACFun`.
- `eq:general_conditioning_formula`, `eq:monoid_action_KL`: `acKernelAction`,
  `MultiplicativeKernel`, `MultiplicativeKernel.avg`, `kernelAction`, `kernelDistribMulAction`,
  `instDistribMulActionMeasACFun`.
- `eq:entropy_definition`, `eq:kl_divergence`, `eq:cross_entropy`: `shannonTupleFun`, `klFun`,
  `crossEntropyFun`, compatibility (`klFun_eq_discreteKLDiv`, `crossEntropyFun_eq_pmfCrossEntropy`),
  nonnegativity (`klFun_nonneg`), decomposition (`crossEntropyFun_eq_shannon_add_klFun`), and
  chain rules (`klFun_chainRule`, `crossEntropyFun_chainRule`, `shannonTupleFun_chainRule`).
- `eq:cluster_entropy`, `eq:formula_from_old_paper`: `clusterFormula`,
  `finsetIterCR_eq_sum_powerset`, `finsetIterCR_eq_clusterFormula` and specializations.
- `def:stable`, `eq:new_group_definition`, `eq:new_action`: `rvSubmonoid`,
  `mem_rvSubmonoid_iff_exists_finsetProd`, `isIdempotentElem_rvSubmonoid`, `IsStableProp`,
  `RestrictedPMFFun`, `extendByZero`.
- `lem:well-defined_additive_action`: `restrictedKernelAction_eq_of_extension`,
  `restrictedKernelDistribMulAction`, `restrictedDistribMulAction`.
- `eq:new_F_def`, `pro:property_restriction_chain_rule`: `restrictFun`,
  `restrictFun_kernel_isChainRule`, `restrictFun_isChainRule`.
- `eq:mrf_property_yeah`, `thm:get_mrf_for_free_with_restriction`: `mrfProp`,
  `isStableProp_mrfProp`, `isFMRF_restrictFun_of_implies_mrfProp`, `isFMRF_restrictFun_klFun`,
  `isFMRF_restrictFun_crossEntropyFun`, `isFMRF_restrictFun_shannonTupleFun`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section PMFTupleAndACSet

/-- Tuple `(P ‖ Q₁, ..., Qᵣ)` of probability mass functions in `Δ(Ω)^{r+1}`. -/
abbrev PMFTuple (Ω : Type*) (r : ℕ) : Type _ :=
  PMF Ω × (Fin r → PMF Ω)

/-- Product measurable space on `PMFTuple Ω r` induced by `pmfMeasurableSpace Ω`. -/
@[instance_reducible]
def pmfTupleMeasurableSpace (Ω : Type*) (r : ℕ) : MeasurableSpace (PMFTuple Ω r) :=
  @MeasurableSpace.prod (PMF Ω) (Fin r → PMF Ω) (pmfMeasurableSpace Ω)
    (@MeasurableSpace.pi (Fin r) (fun _ ↦ PMF Ω) fun _ ↦ pmfMeasurableSpace Ω)

/-- First projection `PMFTuple Ω r → PMF Ω` is measurable. -/
theorem measurable_pmfTuple_fst (Ω : Type*) (r : ℕ) :
    @Measurable _ _ (pmfTupleMeasurableSpace Ω r) (pmfMeasurableSpace Ω)
      (fun t : PMFTuple Ω r ↦ t.1) :=
  let _ := pmfMeasurableSpace Ω; measurable_fst

/-- Coordinate projection `t ↦ t.2 i` on `PMFTuple Ω r` is measurable. -/
theorem measurable_pmfTuple_snd (Ω : Type*) {r : ℕ} (i : Fin r) :
    @Measurable _ _ (pmfTupleMeasurableSpace Ω r) (pmfMeasurableSpace Ω)
      (fun t : PMFTuple Ω r ↦ t.2 i) :=
  let _ := pmfMeasurableSpace Ω; (measurable_pi_apply i).comp measurable_snd

/-- Set of tuples `(P ‖ Q₁, ..., Qᵣ)` with `P ≪ Qᵢ` for all `i : Fin r`
(`eq:absolutely_continuous_restriction`). -/
def acSet (Ω : Type*) (r : ℕ) : Set (PMFTuple Ω r) :=
  { t | ∀ i : Fin r, IsACPMF t.1 (t.2 i) }

/-- Definitional unfolding of `acSet`. -/
lemma acSet_def (Ω : Type*) (r : ℕ) :
    acSet Ω r = { t | ∀ i : Fin r, IsACPMF t.1 (t.2 i) } := rfl

@[simp, grind =] lemma mem_acSet_iff {Ω : Type*} {r : ℕ} {t : PMFTuple Ω r} :
    t ∈ acSet Ω r ↔ ∀ i : Fin r, IsACPMF t.1 (t.2 i) := Iff.rfl

/-- On a countable sample space, `acSet Ω r` is measurable wrt `pmfTupleMeasurableSpace Ω r`. -/
theorem measurableSet_acSet (Ω : Type*) [Countable Ω] (r : ℕ) :
    @MeasurableSet _ (pmfTupleMeasurableSpace Ω r) (acSet Ω r) := by
  let _ := pmfTupleMeasurableSpace Ω r
  have h_eq : acSet Ω r = ⋂ i : Fin r, ⋂ ω : Ω,
      ({ t : PMFTuple Ω r | (t.2 i ω).toReal = 0 }ᶜ ∪
        { t : PMFTuple Ω r | (t.1 ω).toReal = 0 }) := by
    ext t
    simp only [mem_acSet_iff, Set.mem_iInter, Set.mem_union, Set.mem_compl_iff,
      Set.mem_ofPred_eq, isACPMF_iff]
    refine forall_congr' fun i ↦ forall_congr' fun ω ↦ ?_
    simp only [ENNReal.toReal_eq_zero_iff, (t.1).apply_ne_top ω, (t.2 i).apply_ne_top ω,
      or_false, imp_iff_not_or]
  rw [h_eq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun ω ↦ ?_
  exact (((measurable_pmf_eval Ω ω).comp (measurable_pmfTuple_snd Ω i))
      (measurableSet_singleton (0 : ℝ))).compl.union
    (((measurable_pmf_eval Ω ω).comp (measurable_pmfTuple_fst Ω r))
      (measurableSet_singleton (0 : ℝ)))

/-- Induced subtype measurable space on `{ t : PMFTuple Ω r // t ∈ acSet Ω r }`. -/
abbrev acSetMeasurableSpace (Ω : Type*) (r : ℕ) :
    MeasurableSpace { t : PMFTuple Ω r // t ∈ acSet Ω r } :=
  let _ := pmfTupleMeasurableSpace Ω r; Subtype.instMeasurableSpace

private lemma measurable_ac_fst_map {Ω E : Type*} [Countable Ω] {r : ℕ} (X : Ω → E) (a : E) :
    @Measurable _ _ (acSetMeasurableSpace Ω r) inferInstance
      (fun t : { t : PMFTuple Ω r // t ∈ acSet Ω r } ↦ (t.1.1.map X a).toReal) := by
  let _ := pmfTupleMeasurableSpace Ω r
  exact (measurable_pmf_map_eval X a).comp
    ((measurable_pmfTuple_fst Ω r).comp measurable_subtype_coe)

private lemma measurable_ac_snd_map {Ω E : Type*} [Countable Ω] {r : ℕ} (X : Ω → E) (a : E)
    (i : Fin r) :
    @Measurable _ _ (acSetMeasurableSpace Ω r) inferInstance
      (fun t : { t : PMFTuple Ω r // t ∈ acSet Ω r } ↦ ((t.1.2 i).map X a).toReal) := by
  let _ := pmfTupleMeasurableSpace Ω r
  exact (measurable_pmf_map_eval X a).comp
    ((measurable_pmfTuple_snd Ω i).comp measurable_subtype_coe)

/-- Fiber-conditioned tuple `(P|_{X=a} ‖ Q₁|_{X=a}, ..., Qᵣ|_{X=a})` in `acSet Ω r`. -/
noncomputable def condTuple {Ω E : Type*} {r : ℕ}
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) (X : Ω → E) (a : E)
    (ha : t.1.1.map X a ≠ 0) : { t : PMFTuple Ω r // t ∈ acSet Ω r } :=
  ⟨(t.1.1.fiberCond X a ha,
      fun i ↦ (t.1.2 i).fiberCond X a ((t.2 i).map_ne_zero X a ha)),
    fun i ↦ (t.2 i).fiberCond X a ha ((t.2 i).map_ne_zero X a ha)⟩

@[simp] lemma condTuple_fst {Ω E : Type*} {r : ℕ} (t : { t : PMFTuple Ω r // t ∈ acSet Ω r })
    (X : Ω → E) (a : E) (ha : t.1.1.map X a ≠ 0) :
    (condTuple t X a ha).1.1 = t.1.1.fiberCond X a ha := rfl

@[simp] lemma condTuple_snd {Ω E : Type*} {r : ℕ} (t : { t : PMFTuple Ω r // t ∈ acSet Ω r })
    (X : Ω → E) (a : E) (ha : t.1.1.map X a ≠ 0) (i : Fin r) :
    (condTuple t X a ha).1.2 i = (t.1.2 i).fiberCond X a ((t.2 i).map_ne_zero X a ha) := rfl

/-- Totalized fiber-conditioned tuple returning `t` when `t.1.1.map X a = 0`. -/
noncomputable def condTupleACOrSelf {Ω E : Type*} {r : ℕ}
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) (X : Ω → E) (a : E) :
    { t : PMFTuple Ω r // t ∈ acSet Ω r } :=
  if ha : t.1.1.map X a ≠ 0 then condTuple t X a ha else t

lemma condTupleACOrSelf_of_ne_zero {Ω E : Type*} {r : ℕ}
    {t : { t : PMFTuple Ω r // t ∈ acSet Ω r }} (X : Ω → E) (a : E)
    (ha : t.1.1.map X a ≠ 0) : condTupleACOrSelf t X a = condTuple t X a ha := dite_eq_left ha

@[simp] lemma condTupleACOrSelf_of_eq_zero {Ω E : Type*} {r : ℕ}
    {t : { t : PMFTuple Ω r // t ∈ acSet Ω r }} (X : Ω → E) (a : E)
    (ha : t.1.1.map X a = 0) : condTupleACOrSelf t X a = t := dite_eq_right (not_not.2 ha)

/-- On a countable sample space, `t ↦ condTupleACOrSelf t X a` is measurable. -/
theorem measurable_condTupleACOrSelf {Ω E : Type*} [Countable Ω] {r : ℕ}
    (X : Ω → E) (a : E) :
    @Measurable _ _ (acSetMeasurableSpace Ω r) (acSetMeasurableSpace Ω r)
      (fun t : { t : PMFTuple Ω r // t ∈ acSet Ω r } ↦ condTupleACOrSelf t X a) := by
  let _ := pmfMeasurableSpace Ω; let _ := pmfTupleMeasurableSpace Ω r
  refine Measurable.subtype_mk (f := fun t ↦ (condTupleACOrSelf t X a).1) ?_
  have h_eq : (fun t : { t : PMFTuple Ω r // t ∈ acSet Ω r } ↦ (condTupleACOrSelf t X a).1) =
      fun t ↦ if (t.1.1.map X a).toReal = 0 then t.1
        else (fiberCondOrSelf t.1.1 X a, fun i ↦ fiberCondOrSelf (t.1.2 i) X a) := by
    funext t
    by_cases ha : t.1.1.map X a = 0
    · rw [condTupleACOrSelf_of_eq_zero X a ha, ite_eq_left (by rw [ha, ENNReal.toReal_zero])]
    · rw [condTupleACOrSelf_of_ne_zero X a ha,
        ite_eq_right (ENNReal.toReal_pos ha ((t.1.1.map X).apply_ne_top a)).ne']
      exact Prod.ext (fiberCondOrSelf_of_ne_zero X a ha).symm
        (funext fun i ↦ (fiberCondOrSelf_of_ne_zero X a ((t.2 i).map_ne_zero X a ha)).symm)
  rw [h_eq]
  exact Measurable.ite ((measurable_ac_fst_map X a) (measurableSet_singleton (0 : ℝ)))
    measurable_subtype_coe (Measurable.prodMk
      ((measurable_fiberCondOrSelf X a).comp
        ((measurable_pmfTuple_fst Ω r).comp measurable_subtype_coe))
      (Measurable.of_eval fun i ↦ (measurable_fiberCondOrSelf X a).comp
        ((measurable_pmfTuple_snd Ω i).comp measurable_subtype_coe)))

/-- Abelian group of measurable real-valued functionals on `{ t : PMFTuple Ω r // t ∈ acSet Ω r }`
(`eq:my_ab_group`). -/
@[ext] structure MeasACFun (Ω : Type*) (r : ℕ) where
  /-- Underlying function on `acSet Ω r`. -/
  toFun : { t : PMFTuple Ω r // t ∈ acSet Ω r } → ℝ
  /-- Measurability wrt `acSetMeasurableSpace Ω r`. -/
  measurable_toFun : @Measurable _ _ (acSetMeasurableSpace Ω r) inferInstance toFun

instance {Ω : Type*} {r : ℕ} :
    CoeFun (MeasACFun Ω r) (fun _ ↦ { t : PMFTuple Ω r // t ∈ acSet Ω r } → ℝ) :=
  ⟨MeasACFun.toFun⟩

@[simp] lemma measACFun_coe_mk {Ω : Type*} {r : ℕ}
    (f : { t : PMFTuple Ω r // t ∈ acSet Ω r } → ℝ)
    (hf : @Measurable _ _ (acSetMeasurableSpace Ω r) inferInstance f)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) : (MeasACFun.mk f hf) t = f t := rfl

/-- Pointwise abelian group structure on `MeasACFun Ω r`. -/
instance {Ω : Type*} {r : ℕ} : AddCommGroup (MeasACFun Ω r) where
  add f g := ⟨fun t ↦ f t + g t, f.measurable_toFun.add g.measurable_toFun⟩
  add_assoc f g h := by ext t; exact add_assoc (f t) (g t) (h t)
  zero := ⟨fun _ ↦ 0, measurable_const⟩
  zero_add f := by ext t; exact zero_add (f t)
  add_zero f := by ext t; exact add_zero (f t)
  nsmul n f := ⟨fun t ↦ (n : ℝ) * f t, f.measurable_toFun.const_mul (n : ℝ)⟩
  nsmul_zero f := by ext t; change ((0 : ℕ) : ℝ) * f t = 0; simp
  nsmul_succ n f := by
    ext t; change ((n + 1 : ℕ) : ℝ) * f t = (n : ℝ) * f t + f t; push_cast; ring
  neg f := ⟨fun t ↦ -(f t), f.measurable_toFun.neg⟩
  sub f g := ⟨fun t ↦ f t - g t, f.measurable_toFun.sub g.measurable_toFun⟩
  sub_eq_add_neg f g := by ext t; exact sub_eq_add_neg (f t) (g t)
  zsmul k f := ⟨fun t ↦ (k : ℝ) * f t, f.measurable_toFun.const_mul (k : ℝ)⟩
  zsmul_zero' f := by ext t; change ((0 : ℤ) : ℝ) * f t = 0; simp
  zsmul_succ' n f := by
    ext t; change ((Int.ofNat n.succ : ℤ) : ℝ) * f t = ((n : ℕ) : ℝ) * f t + f t
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n f := by
    ext t; change ((Int.negSucc n : ℤ) : ℝ) * f t = -(((n + 1 : ℕ) : ℝ) * f t); push_cast; ring
  neg_add_cancel f := by ext t; exact neg_add_cancel (f t)
  add_comm f g := by ext t; exact add_comm (f t) (g t)

@[simp] lemma measACFun_zero_apply {Ω : Type*} {r : ℕ} (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) :
    (0 : MeasACFun Ω r) t = 0 := rfl

@[simp] lemma measACFun_add_apply {Ω : Type*} {r : ℕ} (f g : MeasACFun Ω r)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) : (f + g) t = f t + g t := rfl

@[simp] lemma measACFun_neg_apply {Ω : Type*} {r : ℕ} (f : MeasACFun Ω r)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) : (-f) t = -(f t) := rfl

@[simp] lemma measACFun_sub_apply {Ω : Type*} {r : ℕ} (f g : MeasACFun Ω r)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) : (f - g) t = f t - g t := rfl

@[simp] lemma measACFun_zsmul_apply {Ω : Type*} {r : ℕ} (k : ℤ) (f : MeasACFun Ω r)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) : (k • f) t = (k : ℝ) * f t := rfl

@[simp] lemma measACFun_sum_apply {Ω ι : Type*} {r : ℕ} (s : Finset ι)
    (f : ι → MeasACFun Ω r) (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) :
    (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Lift `MeasurablePMFFun Ω` to `MeasACFun Ω r` via the first coordinate `t.1.1`. -/
def liftFstMeasAC {Ω : Type*} (r : ℕ) (f : MeasurablePMFFun Ω) : MeasACFun Ω r where
  toFun t := f t.1.1
  measurable_toFun := by
    let _ := pmfMeasurableSpace Ω; let _ := pmfTupleMeasurableSpace Ω r
    exact f.measurable_toFun.comp ((measurable_pmfTuple_fst Ω r).comp measurable_subtype_coe)

@[simp] lemma liftFstMeasAC_apply {Ω : Type*} (r : ℕ) (f : MeasurablePMFFun Ω)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) : liftFstMeasAC r f t = f t.1.1 := rfl

lemma liftFstMeasAC_add {Ω : Type*} (r : ℕ) (f g : MeasurablePMFFun Ω) :
    liftFstMeasAC r (f + g) = liftFstMeasAC r f + liftFstMeasAC r g := by ext t; simp

end PMFTupleAndACSet

section KernelAction

private lemma tuple_map_eq_of_preimage {Ω α β : Type*} (P : PMF Ω) {f : Ω → α} {g : Ω → β}
    {a : α} {b : β} (hiff : ∀ ω, f ω = a ↔ g ω = b) : P.map f a = P.map g b := by
  classical
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hf : f ω = a
  · simp [hf, (hiff ω).mp hf]
  · simp [Ne.symm hf, Ne.symm (fun h ↦ hf ((hiff ω).mpr h))]

private lemma tuple_fiberCond_eq_of_preimage {Ω α β : Type*} (P : PMF Ω)
    {f : Ω → α} {g : Ω → β} {a : α} {b : β} (hiff : ∀ ω, f ω = a ↔ g ω = b)
    (ha : P.map f a ≠ 0) (hb : P.map g b ≠ 0) : P.fiberCond f a ha = P.fiberCond g b hb := by
  ext ω
  have hpre : f ⁻¹' {a} = g ⁻¹' {b} := Set.ext hiff
  rw [PMF.fiberCond_apply, PMF.fiberCond_apply, hpre, tuple_map_eq_of_preimage P hiff]

private lemma tuple_map_eq_zero_of_not_mem {Ω E : Type*} (P : PMF Ω) (f : Ω → E) {a : E}
    (h : ¬∃ ω, f ω = a) : P.map f a = 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_zero_iff]
  exact fun ω ↦ by simp [show a ≠ f ω from fun heq ↦ h ⟨ω, heq.symm⟩]

private lemma tuple_map_pair_fst_zero {Ω E₁ E₂ : Type*} (p : PMF Ω) (X : Ω → E₁)
    (Y : Ω → E₂) {a : E₁} (ha : p.map X a = 0) (b : E₂) :
    p.map (fun ω ↦ (X ω, Y ω)) (a, b) = 0 := by
  classical
  rw [PMF.map_apply, tsum_eq_zero_iff] at ha ⊢
  intro ω
  by_cases hX : a = X ω
  · have hω := ha ω; simp [hX] at hω; simp [hω]
  · simp [show (a, b) ≠ (X ω, Y ω) from fun h ↦ hX (congrArg Prod.fst h)]

private lemma tuple_map_toReal_mem_Icc {Ω E : Type*} (p : PMF Ω) (X : Ω → E) (a : E) :
    (p.map X a).toReal ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top ((p.map X).coe_le_one a)⟩

private lemma tuple_map_pair_toReal_eq {Ω E₁ E₂ : Type*} (p : PMF Ω) (X : Ω → E₁) (Y : Ω → E₂)
    (a : E₁) (b : E₂) (ha : p.map X a ≠ 0) :
    (p.map (fun ω ↦ (X ω, Y ω)) (a, b)).toReal =
      (p.map X a).toReal * ((p.fiberCond X a ha).map Y b).toReal := by
  rw [fiberCond_map_apply p X Y a ha b, ENNReal.div_eq_inv_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (ENNReal.toReal_pos ha (PMF.apply_ne_top _ a)).ne', one_mul]

private lemma tuple_sum_map_toReal_eq_one {Ω E : Type*} [Fintype E] (p : PMF Ω) (X : Ω → E) :
    ∑ a : E, (p.map X a).toReal = 1 := by
  have hts : ∑ a : E, p.map X a = 1 := (tsum_fintype _).symm.trans (p.map X).tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ (p.map X).apply_ne_top a), hts, ENNReal.toReal_one]

private def ofFunLift {Ω E : Type*} [Finite E] (X : Ω → E) :
    Quotient (RVClass.ofFun X).rel → E :=
  Quotient.lift X fun _ _ h ↦ by
    change (RVClass.ofFun X).rel _ _ at h; rwa [RVClass.ofFun_rel] at h

private lemma ofFunLift_injective {Ω E : Type*} [Finite E] (X : Ω → E) :
    Function.Injective (ofFunLift X) :=
  Quotient.ind₂ fun _ _ h ↦ Quotient.sound <| by
    change (RVClass.ofFun X).rel _ _; rw [RVClass.ofFun_rel]; exact h

private lemma ofFunLift_proj {Ω E : Type*} [Finite E] (X : Ω → E) (ω : Ω) :
    ofFunLift X ((RVClass.ofFun X).proj ω) = X ω := rfl

private lemma sum_ofFun_lift_eq {Ω E : Type*} [Fintype E] (P : PMF Ω) (X : Ω → E)
    (Φ : E → ℝ) (hΦ0 : ∀ a, P.map X a = 0 → Φ a = 0)
    (Ψ : Quotient (RVClass.ofFun X).rel → ℝ) (hΨ : ∀ q, Φ (ofFunLift X q) = Ψ q)
    [Fintype (Quotient (RVClass.ofFun X).rel)] :
    ∑ q : Quotient (RVClass.ofFun X).rel, Ψ q = ∑ a : E, Φ a := by
  classical
  calc (∑ q : Quotient (RVClass.ofFun X).rel, Ψ q)
      = ∑ q : Quotient (RVClass.ofFun X).rel, Φ (ofFunLift X q) :=
          Finset.sum_congr rfl fun q _ ↦ (hΨ q).symm
    _ = ∑ a ∈ Finset.image (ofFunLift X) Finset.univ, Φ a :=
          (Finset.sum_image fun _ _ _ _ h ↦ ofFunLift_injective X h).symm
    _ = ∑ a : E, Φ a := Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦
          hΦ0 a (tuple_map_eq_zero_of_not_mem P X fun ⟨ω, hω⟩ ↦
            ha (Finset.mem_image.2 ⟨(RVClass.ofFun X).proj ω, Finset.mem_univ _, hω⟩))

private lemma sum_ofFun_eq_proj {Ω E : Type*} [Fintype E] {r : ℕ} (X : Ω → E)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r })
    (F : ℝ → (Fin r → ℝ) → ℝ) (hF0 : ∀ q, F 0 q = 0)
    [Fintype (Quotient (RVClass.ofFun X).rel)] :
    (∑ a : Quotient (RVClass.ofFun X).rel,
      F (t.1.1.map (RVClass.ofFun X).proj a).toReal
        (fun i ↦ ((t.1.2 i).map (RVClass.ofFun X).proj a).toReal)) =
    ∑ a : E, F (t.1.1.map X a).toReal (fun i ↦ ((t.1.2 i).map X a).toReal) := by
  have hmap : ∀ (R : PMF Ω) (q : Quotient (RVClass.ofFun X).rel),
      R.map X (ofFunLift X q) = R.map (RVClass.ofFun X).proj q := fun R q ↦
    tuple_map_eq_of_preimage R fun ω ↦ by rw [← ofFunLift_proj X ω, (ofFunLift_injective X).eq_iff]
  exact sum_ofFun_lift_eq t.1.1 X _ (fun a ha ↦ by rw [ha, ENNReal.toReal_zero, hF0]) _
    fun q ↦ by rw [hmap t.1.1 q]; simp_rw [fun i ↦ hmap (t.1.2 i) q]

/-- Kernel-weighted conditioning action (`eq:general_conditioning_formula`) of `x : RVClass Ω` on
`f : MeasACFun Ω r` for any measurable kernel `g : ℝ → (Fin r → ℝ) → ℝ` with `g 0 _ = 0`. -/
noncomputable def acKernelAction {Ω : Type*} [Countable Ω] {r : ℕ}
    (g : ℝ → (Fin r → ℝ) → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_zero : ∀ q, g 0 q = 0) (x : RVClass Ω) (f : MeasACFun Ω r) : MeasACFun Ω r where
  toFun t :=
    let _ := x.fintypeQuot
    ∑ y : Quotient x.rel,
      if hy : t.1.1.map x.proj y ≠ 0 then
        g (t.1.1.map x.proj y).toReal (fun i ↦ ((t.1.2 i).map x.proj y).toReal) *
          f (condTuple t x.proj y hy)
      else 0
  measurable_toFun := by
    let _ := x.fintypeQuot; let _ := pmfTupleMeasurableSpace Ω r
    have h_eq : (fun t : { t : PMFTuple Ω r // t ∈ acSet Ω r } ↦ ∑ y : Quotient x.rel,
        if hy : t.1.1.map x.proj y ≠ 0 then
          g (t.1.1.map x.proj y).toReal (fun i ↦ ((t.1.2 i).map x.proj y).toReal) *
            f (condTuple t x.proj y hy) else 0) =
        fun t ↦ ∑ y : Quotient x.rel,
          g (t.1.1.map x.proj y).toReal (fun i ↦ ((t.1.2 i).map x.proj y).toReal) *
            f (condTupleACOrSelf t x.proj y) := by
      funext t; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : t.1.1.map x.proj y = 0
      · rw [dite_eq_right (not_not.2 hy), hy, ENNReal.toReal_zero, hg_zero, zero_mul]
      · rw [dite_eq_left hy, condTupleACOrSelf_of_ne_zero x.proj y hy]
    rw [h_eq]
    refine Finset.measurable_sum _ fun y _ ↦ Measurable.mul
      (hg_meas.comp ((measurable_ac_fst_map x.proj y).prodMk
        (Measurable.of_eval fun i ↦ measurable_ac_snd_map x.proj y i)))
      (f.measurable_toFun.comp (measurable_condTupleACOrSelf x.proj y))

lemma acKernelAction_def {Ω : Type*} [Countable Ω] {r : ℕ}
    (g : ℝ → (Fin r → ℝ) → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_zero : ∀ q, g 0 q = 0) (x : RVClass Ω) (f : MeasACFun Ω r)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) :
    acKernelAction g hg_meas hg_zero x f t =
      let _ := x.fintypeQuot
      ∑ y : Quotient x.rel,
        if hy : t.1.1.map x.proj y ≠ 0 then
          g (t.1.1.map x.proj y).toReal (fun i ↦ ((t.1.2 i).map x.proj y).toReal) *
            f (condTuple t x.proj y hy) else 0 := rfl

/-- Representative evaluation of `acKernelAction` on `RVClass.ofFun X`. -/
theorem acKernelAction_ofFun {Ω E : Type*} [Countable Ω] [Fintype E] {r : ℕ}
    (g : ℝ → (Fin r → ℝ) → ℝ) (hg_meas : Measurable (Function.uncurry g))
    (hg_zero : ∀ q, g 0 q = 0) (X : Ω → E) (f : MeasACFun Ω r)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) :
    acKernelAction g hg_meas hg_zero (RVClass.ofFun X) f t =
      ∑ y : E, if hy : t.1.1.map X y ≠ 0 then
        g (t.1.1.map X y).toReal (fun i ↦ ((t.1.2 i).map X y).toReal) *
          f (condTuple t X y hy) else 0 := by
  rw [acKernelAction_def]
  let u := RVClass.ofFun X; let _ := u.fintypeQuot
  have hiff : ∀ (q : Quotient u.rel) ω, X ω = ofFunLift X q ↔ u.proj ω = q := fun q ω ↦ by
    rw [← ofFunLift_proj X ω, (ofFunLift_injective X).eq_iff]
  have hmap : ∀ (p : PMF Ω) (q : Quotient u.rel), p.map X (ofFunLift X q) = p.map u.proj q :=
    fun p q ↦ tuple_map_eq_of_preimage p (hiff q)
  refine sum_ofFun_lift_eq t.1.1 X _ (fun _ ha ↦ dite_eq_right (not_not.2 ha)) _ fun q ↦ ?_
  by_cases hq : t.1.1.map u.proj q = 0
  · rw [dite_eq_right (not_not.2 ((hmap t.1.1 q).trans hq)), dite_eq_right (not_not.2 hq)]
  · have hx : t.1.1.map X (ofFunLift X q) ≠ 0 := by rwa [hmap t.1.1 q]
    have hcond : condTuple t X (ofFunLift X q) hx = condTuple t u.proj q hq :=
      Subtype.ext (Prod.ext (tuple_fiberCond_eq_of_preimage t.1.1 (hiff q) hx hq)
        (funext fun i ↦ tuple_fiberCond_eq_of_preimage (t.1.2 i) (hiff q)
          ((t.2 i).map_ne_zero X _ hx) ((t.2 i).map_ne_zero u.proj q hq)))
    rw [dite_eq_left hx, dite_eq_left hq, hmap t.1.1 q, hcond]
    simp_rw [fun i ↦ hmap (t.1.2 i) q]; rfl

/-- Multiplicative measurable kernel `g : ℝ → (Fin r → ℝ) → ℝ` inducing an additive monoid
action on `MeasACFun Ω r` (`eq:general_conditioning_formula`). -/
structure MultiplicativeKernel (r : ℕ) where
  /-- Underlying kernel `(p, q₁, ..., qᵣ) ↦ g p q`. -/
  toFun : ℝ → (Fin r → ℝ) → ℝ
  /-- Measurability on `ℝ × (Fin r → ℝ)`. -/
  measurable_toFun : Measurable (Function.uncurry toFun)
  /-- Vanishing when the first coordinate is `0`. -/
  map_zero : ∀ q, toFun 0 q = 0
  /-- Normalization at `(1, 1, ..., 1)`. -/
  map_one : toFun 1 (fun _ ↦ 1) = 1
  /-- Multiplicativity on `[0, 1] × [0, 1]ʳ`. -/
  map_mul : ∀ {a b : ℝ} {v w : Fin r → ℝ},
    a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → (∀ i, v i ∈ Set.Icc 0 1) → (∀ i, w i ∈ Set.Icc 0 1) →
    toFun (a * b) (fun i ↦ v i * w i) = toFun a v * toFun b w

/-- Canonical averaged-conditioning kernel `g p _ = p`. -/
def MultiplicativeKernel.avg (r : ℕ) : MultiplicativeKernel r where
  toFun p _ := p; measurable_toFun := measurable_fst
  map_zero _ := rfl; map_one := rfl; map_mul _ _ _ _ := rfl

@[simp] lemma MultiplicativeKernel.avg_apply (r : ℕ) (p : ℝ) (q : Fin r → ℝ) :
    (MultiplicativeKernel.avg r).toFun p q = p := rfl

/-- Conditioning action of `RVClass Ω` on `MeasACFun Ω r` associated to `κ`. -/
noncomputable def kernelAction {Ω : Type*} [Countable Ω] {r : ℕ}
    (κ : MultiplicativeKernel r) (x : RVClass Ω) (f : MeasACFun Ω r) : MeasACFun Ω r :=
  acKernelAction κ.toFun κ.measurable_toFun κ.map_zero x f

lemma kernelAction_apply {Ω : Type*} [Countable Ω] {r : ℕ}
    (κ : MultiplicativeKernel r) (x : RVClass Ω) (f : MeasACFun Ω r)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) :
    kernelAction κ x f t =
      let _ := x.fintypeQuot
      ∑ y : Quotient x.rel,
        if hy : t.1.1.map x.proj y ≠ 0 then
          κ.toFun (t.1.1.map x.proj y).toReal (fun i ↦ ((t.1.2 i).map x.proj y).toReal) *
            f (condTuple t x.proj y hy) else 0 := rfl

/-- Representative evaluation of `kernelAction κ (RVClass.ofFun X) f t`. -/
theorem kernelAction_ofFun {Ω E : Type*} [Countable Ω] [Fintype E] {r : ℕ}
    (κ : MultiplicativeKernel r) (X : Ω → E) (f : MeasACFun Ω r)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) :
    kernelAction κ (RVClass.ofFun X) f t =
      ∑ y : E, if hy : t.1.1.map X y ≠ 0 then
        κ.toFun (t.1.1.map X y).toReal (fun i ↦ ((t.1.2 i).map X y).toReal) *
          f (condTuple t X y hy) else 0 :=
  acKernelAction_ofFun κ.toFun κ.measurable_toFun κ.map_zero X f t

theorem kernelAction_one {Ω : Type*} [Countable Ω] {r : ℕ}
    (κ : MultiplicativeKernel r) (f : MeasACFun Ω r) : kernelAction κ 1 f = f := by
  ext t; rw [← ofFun_const (Ω := Ω) (), kernelAction_ofFun, Fintype.sum_unique]
  have hmap : ∀ p : PMF Ω, p.map (fun _ : Ω ↦ ()) () = 1 := fun p ↦ by
    rw [show (fun _ : Ω ↦ ()) = Function.const Ω () from rfl, PMF.map_const, PMF.pure_apply_self]
  have hc : t.1.1.map (fun _ : Ω ↦ ()) () ≠ 0 := by rw [hmap]; exact one_ne_zero
  rw [dite_eq_left hc, show condTuple t (fun _ : Ω ↦ ()) () hc = t from Subtype.ext (Prod.ext
    (fiberCond_const _ () hc) (funext fun i ↦ fiberCond_const _ () ((t.2 i).map_ne_zero _ () hc)))]
  simp only [hmap, ENNReal.toReal_one, κ.map_one, one_mul]

theorem kernelAction_mul {Ω : Type*} [Countable Ω] {r : ℕ}
    (κ : MultiplicativeKernel r) (x y : RVClass Ω) (f : MeasACFun Ω r) :
    kernelAction κ (x * y) f = kernelAction κ x (kernelAction κ y f) := by
  ext t; let _ := x.fintypeQuot; let _ := y.fintypeQuot
  rw [show x * y = RVClass.ofFun (fun ω ↦ (x.proj ω, y.proj ω)) by
      rw [ofFun_prodMk, RVClass.ofFun_proj, RVClass.ofFun_proj],
    kernelAction_ofFun, Fintype.sum_prod_type, kernelAction_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : t.1.1.map x.proj a = 0
  · rw [dite_eq_right (not_not.2 ha)]
    exact Finset.sum_eq_zero fun b _ ↦
      dite_eq_right (not_not.2 (tuple_map_pair_fst_zero t.1.1 x.proj y.proj ha b))
  · rw [dite_eq_left ha, kernelAction_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : t.1.1.map (fun ω ↦ (x.proj ω, y.proj ω)) (a, b) = 0
    · have hb : ((condTuple t x.proj a ha).1.1.map y.proj) b = 0 :=
        not_not.1 ((fiberCond_map_ne_zero_iff t.1.1 x.proj y.proj a ha b).not.2 (not_not.2 hab))
      rw [dite_eq_right (not_not.2 hab), dite_eq_right (not_not.2 hb), mul_zero]
    · have hb : ((condTuple t x.proj a ha).1.1.map y.proj) b ≠ 0 :=
        (fiberCond_map_ne_zero_iff t.1.1 x.proj y.proj a ha b).2 hab
      have hcond : condTuple (condTuple t x.proj a ha) y.proj b hb =
          condTuple t (fun ω ↦ (x.proj ω, y.proj ω)) (a, b) hab :=
        Subtype.ext (Prod.ext (fiberCond_fiberCond t.1.1 x.proj y.proj a b ha hb hab)
          (funext fun i ↦ fiberCond_fiberCond (t.1.2 i) x.proj y.proj a b
            ((t.2 i).map_ne_zero x.proj a ha)
            ((fiberCond_map_ne_zero_iff (t.1.2 i) x.proj y.proj a _ b).2
              ((t.2 i).map_ne_zero _ (a, b) hab))
            ((t.2 i).map_ne_zero _ (a, b) hab)))
      rw [dite_eq_left hab, dite_eq_left hb, hcond,
        tuple_map_pair_toReal_eq t.1.1 x.proj y.proj a b ha]
      simp_rw [fun i ↦ tuple_map_pair_toReal_eq (t.1.2 i) x.proj y.proj a b
        ((t.2 i).map_ne_zero x.proj a ha)]
      rw [κ.map_mul (tuple_map_toReal_mem_Icc _ _ _) (tuple_map_toReal_mem_Icc _ _ _)
        (fun i ↦ tuple_map_toReal_mem_Icc _ _ _) (fun i ↦ tuple_map_toReal_mem_Icc _ _ _),
        mul_assoc]; rfl

theorem kernelAction_zero {Ω : Type*} [Countable Ω] {r : ℕ}
    (κ : MultiplicativeKernel r) (x : RVClass Ω) :
    kernelAction κ x (0 : MeasACFun Ω r) = 0 := by
  ext t; let _ := x.fintypeQuot; rw [kernelAction_apply, measACFun_zero_apply]
  exact Finset.sum_eq_zero fun y _ ↦ by
    by_cases hy : t.1.1.map x.proj y = 0
    · rw [dite_eq_right (not_not.2 hy)]
    · rw [dite_eq_left hy, measACFun_zero_apply, mul_zero]

theorem kernelAction_add {Ω : Type*} [Countable Ω] {r : ℕ}
    (κ : MultiplicativeKernel r) (x : RVClass Ω) (f g : MeasACFun Ω r) :
    kernelAction κ x (f + g) = kernelAction κ x f + kernelAction κ x g := by
  ext t; let _ := x.fintypeQuot
  rw [measACFun_add_apply, kernelAction_apply, kernelAction_apply, kernelAction_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : t.1.1.map x.proj y = 0
  · simp only [dite_eq_right (not_not.2 hy), add_zero]
  · simp only [dite_eq_left hy, measACFun_add_apply, mul_add]

/-- Distributive monoid action of `RVClass Ω` on `MeasACFun Ω r` induced by `κ`. -/
@[instance_reducible]
noncomputable def kernelDistribMulAction {Ω : Type*} [Countable Ω] {r : ℕ}
    (κ : MultiplicativeKernel r) : DistribMulAction (RVClass Ω) (MeasACFun Ω r) where
  smul := kernelAction κ; one_smul := kernelAction_one κ; mul_smul := kernelAction_mul κ
  smul_zero := kernelAction_zero κ; smul_add := kernelAction_add κ

/-- Canonical averaged-conditioning `DistribMulAction` of `RVClass Ω` on `MeasACFun Ω r`. -/
noncomputable instance instDistribMulActionMeasACFun {Ω : Type*} [Countable Ω] {r : ℕ} :
    DistribMulAction (RVClass Ω) (MeasACFun Ω r) :=
  kernelDistribMulAction (MultiplicativeKernel.avg r)

@[simp] lemma measACFun_smul_apply {Ω : Type*} [Countable Ω] {r : ℕ}
    (x : RVClass Ω) (f : MeasACFun Ω r) (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) :
    (x • f) t = let _ := x.fintypeQuot
      ∑ y : Quotient x.rel, if hy : t.1.1.map x.proj y ≠ 0 then
        (t.1.1.map x.proj y).toReal * f (condTuple t x.proj y hy) else 0 := rfl

theorem measACFun_smul_ofFun_apply {Ω E : Type*} [Countable Ω] [Fintype E] {r : ℕ}
    (X : Ω → E) (f : MeasACFun Ω r) (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }) :
    (RVClass.ofFun X • f) t = ∑ y : E, if hy : t.1.1.map X y ≠ 0 then
      (t.1.1.map X y).toReal * f (condTuple t X y hy) else 0 :=
  kernelAction_ofFun (MultiplicativeKernel.avg r) X f t

theorem liftFstMeasAC_smul {Ω : Type*} [Countable Ω] (r : ℕ) (x : RVClass Ω)
    (f : MeasurablePMFFun Ω) : liftFstMeasAC r (x • f) = x • liftFstMeasAC r f := by
  ext t; let _ := x.fintypeQuot
  rw [liftFstMeasAC_apply, smul_apply, rvAveragedCond_apply, measACFun_smul_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : t.1.1.map x.proj y = 0
  · simp only [dite_eq_right (not_not.2 hy)]
  · simp only [dite_eq_left hy, liftFstMeasAC_apply, condTuple_fst]

end KernelAction

section InformationFunctions

/-- Kullback–Leibler divergence functional `KL : RVClass Ω → MeasACFun Ω 1`
(`eq:kl_divergence`). -/
noncomputable def klFun {Ω : Type*} [Countable Ω] (x : RVClass Ω) : MeasACFun Ω 1 where
  toFun t := let _ := x.fintypeQuot
    InformationTheory.discreteKLDiv
      (fun a ↦ (t.1.1.map x.proj a).toReal) (fun a ↦ ((t.1.2 0).map x.proj a).toReal)
  measurable_toFun := by
    let _ := x.fintypeQuot; let _ := pmfTupleMeasurableSpace Ω 1
    simp_rw [InformationTheory.discreteKLDiv_eq_sum]
    exact Finset.measurable_sum _ fun a _ ↦ (measurable_ac_fst_map x.proj a).mul
      (Real.measurable_log.comp
        ((measurable_ac_fst_map x.proj a).div (measurable_ac_snd_map x.proj a 0)))

lemma klFun_def {Ω : Type*} [Countable Ω] (x : RVClass Ω)
    (t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }) :
    klFun x t = let _ := x.fintypeQuot; InformationTheory.discreteKLDiv
      (fun a ↦ (t.1.1.map x.proj a).toReal) (fun a ↦ ((t.1.2 0).map x.proj a).toReal) := rfl

@[simp] lemma klFun_apply {Ω : Type*} [Countable Ω] (x : RVClass Ω)
    (t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }) :
    klFun x t = let _ := x.fintypeQuot; InformationTheory.discreteKLDiv
      (fun a ↦ (t.1.1.map x.proj a).toReal) (fun a ↦ ((t.1.2 0).map x.proj a).toReal) := rfl

/-- Representative-level formula for `klFun (RVClass.ofFun X) t` via `discreteKLDiv`. -/
theorem klFun_eq_discreteKLDiv {Ω E : Type*} [Countable Ω] [Fintype E]
    (X : Ω → E) (t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }) :
    klFun (RVClass.ofFun X) t = InformationTheory.discreteKLDiv
      (fun a ↦ (t.1.1.map X a).toReal) (fun a ↦ ((t.1.2 0).map X a).toReal) := by
  let _ := (RVClass.ofFun X).fintypeQuot
  rw [klFun_apply, InformationTheory.discreteKLDiv_eq_sum, InformationTheory.discreteKLDiv_eq_sum]
  exact sum_ofFun_eq_proj X t (fun p q ↦ p * Real.log (p / q 0)) (fun _ ↦ zero_mul _)

/-- Nonnegativity of Kullback–Leibler divergence on `acSet Ω 1`. -/
theorem klFun_nonneg {Ω : Type*} [Countable Ω] (x : RVClass Ω)
    (t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }) : 0 ≤ klFun x t := by
  let _ := x.fintypeQuot; rw [klFun_apply]
  refine InformationTheory.discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg) (tuple_sum_map_toReal_eq_one _ _)
    (tuple_sum_map_toReal_eq_one _ _) fun a ha ↦ ?_
  have ha0 : (t.1.2 0).map x.proj a = 0 := ((ENNReal.toReal_eq_zero_iff
    ((t.1.2 0).map x.proj a)).1 ha).resolve_right (((t.1.2 0).map x.proj).apply_ne_top a)
  rw [(t.2 0).map x.proj a ha0, ENNReal.toReal_zero]

/-- Cross-entropy functional `CE : RVClass Ω → MeasACFun Ω 1` (`eq:cross_entropy`). -/
noncomputable def crossEntropyFun {Ω : Type*} [Countable Ω] (x : RVClass Ω) : MeasACFun Ω 1 where
  toFun t := let _ := x.fintypeQuot
    ∑ a : Quotient x.rel, (t.1.1.map x.proj a).toReal * (-Real.log ((t.1.2 0).map x.proj a).toReal)
  measurable_toFun := by
    let _ := x.fintypeQuot; let _ := pmfTupleMeasurableSpace Ω 1
    exact Finset.measurable_sum _ fun a _ ↦ (measurable_ac_fst_map x.proj a).mul
      (Real.measurable_log.comp (measurable_ac_snd_map x.proj a 0)).neg

lemma crossEntropyFun_def {Ω : Type*} [Countable Ω] (x : RVClass Ω)
    (t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }) :
    crossEntropyFun x t = let _ := x.fintypeQuot; ∑ a : Quotient x.rel,
      (t.1.1.map x.proj a).toReal * (-Real.log ((t.1.2 0).map x.proj a).toReal) := rfl

@[simp] lemma crossEntropyFun_apply {Ω : Type*} [Countable Ω] (x : RVClass Ω)
    (t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }) :
    crossEntropyFun x t = let _ := x.fintypeQuot; ∑ a : Quotient x.rel,
      (t.1.1.map x.proj a).toReal * (-Real.log ((t.1.2 0).map x.proj a).toReal) := rfl

private lemma pmfCrossEntropy_toReal_eq {E : Type*} [Fintype E] {p q : PMF E}
    (hpq : IsACPMF p q) :
    (InformationTheory.pmfCrossEntropy p q).toReal =
      ∑ a : E, (p a).toReal * (-Real.log (q a).toReal) := by
  rw [InformationTheory.pmfCrossEntropy_fintype (isACPMF_iff_support_subset.mp hpq),
    show (∑ a : E, -(p a).toReal * Real.log (q a).toReal) =
      ∑ a : E, (p a).toReal * (-Real.log (q a).toReal) from Finset.sum_congr rfl fun _ _ ↦ by ring,
    ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (neg_nonneg.2 (Real.log_nonpos ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one a))))

/-- Compatibility of `crossEntropyFun` with `InformationTheory.pmfCrossEntropy`. -/
theorem crossEntropyFun_eq_pmfCrossEntropy {Ω : Type*} [Countable Ω] (x : RVClass Ω)
    (t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }) :
    crossEntropyFun x t =
      (InformationTheory.pmfCrossEntropy (t.1.1.map x.proj) ((t.1.2 0).map x.proj)).toReal := by
  let _ := x.fintypeQuot; exact (pmfCrossEntropy_toReal_eq ((t.2 0).map x.proj)).symm

/-- Representative-level compatibility of `crossEntropyFun` with `pmfCrossEntropy`. -/
theorem crossEntropyFun_ofFun_eq_pmfCrossEntropy {Ω E : Type*} [Countable Ω] [Finite E]
    (X : Ω → E) (t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }) :
    crossEntropyFun (RVClass.ofFun X) t =
      (InformationTheory.pmfCrossEntropy (t.1.1.map X) ((t.1.2 0).map X)).toReal := by
  let _ := Fintype.ofFinite E; let _ := (RVClass.ofFun X).fintypeQuot
  rw [crossEntropyFun_apply, sum_ofFun_eq_proj X t (fun p q ↦ p * (-Real.log (q 0)))
    (fun _ ↦ zero_mul _), pmfCrossEntropy_toReal_eq ((t.2 0).map X)]

/-- Cross-entropy decomposition `CE(x) = I(x) + KL(x)` in `MeasACFun Ω 1`. -/
theorem crossEntropyFun_eq_shannon_add_klFun {Ω : Type*} [Countable Ω] (x : RVClass Ω) :
    crossEntropyFun x = liftFstMeasAC 1 (shannonEntropyFun x) + klFun x := by
  ext t; let _ := x.fintypeQuot
  rw [measACFun_add_apply, liftFstMeasAC_apply, crossEntropyFun_apply, klFun_apply,
    shannonEntropyFun_apply, rvShannonEntropy_def, InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hp : t.1.1.map x.proj a = 0
  · simp [hp, Real.negMulLog]
  · have hq : (t.1.2 0).map x.proj a ≠ 0 := (t.2 0).map_ne_zero x.proj a hp
    rw [Real.negMulLog, Real.log_div (ENNReal.toReal_pos hp ((t.1.1.map x.proj).apply_ne_top a)).ne'
      (ENNReal.toReal_pos hq (((t.1.2 0).map x.proj).apply_ne_top a)).ne']; ring

theorem crossEntropyFun_apply_eq_shannon_add_klFun {Ω : Type*} [Countable Ω]
    (x : RVClass Ω) (t : { t : PMFTuple Ω 1 // t ∈ acSet Ω 1 }) :
    crossEntropyFun x t = shannonEntropyFun x t.1.1 + klFun x t := by
  simpa only [measACFun_add_apply, liftFstMeasAC_apply] using
    congrArg (fun f : MeasACFun Ω 1 ↦ f t) (crossEntropyFun_eq_shannon_add_klFun x)

/-- **Chain rule for cross-entropy**: `CE(x * y) = CE(x) + x • CE(y)` in `MeasACFun Ω 1`. -/
theorem crossEntropyFun_chainRule {Ω : Type*} [Countable Ω] :
    IsChainRule (crossEntropyFun (Ω := Ω)) := by
  intro x y; ext t
  let _ := x.fintypeQuot; let _ := y.fintypeQuot
  let _ := (RVClass.ofFun (fun ω ↦ (x.proj ω, y.proj ω))).fintypeQuot
  rw [measACFun_add_apply, measACFun_smul_apply,
    show x * y = RVClass.ofFun (fun ω ↦ (x.proj ω, y.proj ω)) by
      rw [ofFun_prodMk, RVClass.ofFun_proj, RVClass.ofFun_proj],
    crossEntropyFun_apply, sum_ofFun_eq_proj (fun ω ↦ (x.proj ω, y.proj ω)) t
      (fun p q ↦ p * (-Real.log (q 0))) (fun _ ↦ zero_mul _),
    Fintype.sum_prod_type, crossEntropyFun_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : t.1.1.map x.proj a = 0
  · rw [dite_eq_right (not_not.2 ha), add_zero, ha, ENNReal.toReal_zero, zero_mul]
    exact Finset.sum_eq_zero fun b _ ↦ by
      rw [tuple_map_pair_fst_zero t.1.1 x.proj y.proj ha b, ENNReal.toReal_zero, zero_mul]
  · rw [dite_eq_left ha, crossEntropyFun_apply, condTuple_fst, Finset.mul_sum]
    have haq : (t.1.2 0).map x.proj a ≠ 0 := (t.2 0).map_ne_zero x.proj a ha
    have haq_pos : ((t.1.2 0).map x.proj a).toReal ≠ 0 :=
      (ENNReal.toReal_pos haq (PMF.apply_ne_top _ a)).ne'
    have hsplit : ∀ b : Quotient y.rel,
        (t.1.1.map (fun ω ↦ (x.proj ω, y.proj ω)) (a, b)).toReal *
            (-Real.log ((t.1.2 0).map (fun ω ↦ (x.proj ω, y.proj ω)) (a, b)).toReal) =
          (t.1.1.map x.proj a).toReal * ((t.1.1.fiberCond x.proj a ha).map y.proj b).toReal *
              (-Real.log ((t.1.2 0).map x.proj a).toReal) +
            (t.1.1.map x.proj a).toReal *
              (((t.1.1.fiberCond x.proj a ha).map y.proj b).toReal *
                (-Real.log (((t.1.2 0).fiberCond x.proj a haq).map y.proj b).toReal)) := by
      intro b
      by_cases hpb : (t.1.1.fiberCond x.proj a ha).map y.proj b = 0
      · rw [tuple_map_pair_toReal_eq t.1.1 x.proj y.proj a b ha, hpb, ENNReal.toReal_zero]; ring
      · have hqb : ((t.1.2 0).fiberCond x.proj a haq).map y.proj b ≠ 0 :=
          ((t.2 0).fiberCond x.proj a ha haq).map_ne_zero y.proj b hpb
        rw [tuple_map_pair_toReal_eq t.1.1 x.proj y.proj a b ha,
          tuple_map_pair_toReal_eq (t.1.2 0) x.proj y.proj a b haq,
          Real.log_mul haq_pos (ENNReal.toReal_pos hqb (PMF.apply_ne_top _ b)).ne']; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum, tuple_sum_map_toReal_eq_one, mul_one]

/-- **Chain rule for Kullback–Leibler divergence**: `KL(x * y) = KL(x) + x • KL(y)`. -/
theorem klFun_chainRule {Ω : Type*} [Countable Ω] : IsChainRule (klFun (Ω := Ω)) := by
  have hsh : IsChainRule (fun x : RVClass Ω ↦ liftFstMeasAC 1 (shannonEntropyFun x)) :=
    fun x y ↦ by dsimp only; rw [shannonEntropyFun_chainRule, liftFstMeasAC_add, liftFstMeasAC_smul]
  rw [show (klFun (Ω := Ω)) = fun x ↦ crossEntropyFun x - liftFstMeasAC 1 (shannonEntropyFun x)
    from funext fun x ↦ by rw [crossEntropyFun_eq_shannon_add_klFun x, add_sub_cancel_left]]
  exact crossEntropyFun_chainRule.sub hsh

/-- Shannon entropy lifted to `MeasACFun Ω 0` (`eq:entropy_definition`). -/
noncomputable def shannonTupleFun {Ω : Type*} [Countable Ω] (x : RVClass Ω) : MeasACFun Ω 0 :=
  liftFstMeasAC 0 (shannonEntropyFun x)

lemma shannonTupleFun_def {Ω : Type*} [Countable Ω] (x : RVClass Ω) :
    shannonTupleFun x = liftFstMeasAC 0 (shannonEntropyFun x) := rfl

@[simp] lemma shannonTupleFun_apply_eq {Ω : Type*} [Countable Ω] (x : RVClass Ω)
    (t : { t : PMFTuple Ω 0 // t ∈ acSet Ω 0 }) :
    shannonTupleFun x t = shannonEntropyFun x t.1.1 := rfl

/-- Single-term sum form of `shannonTupleFun` matching `eq:F_stronger_assumption`. -/
lemma shannonTupleFun_apply_sum {Ω : Type*} [Countable Ω] (x : RVClass Ω)
    (t : { t : PMFTuple Ω 0 // t ∈ acSet Ω 0 }) :
    shannonTupleFun x t = let _ := x.fintypeQuot; ∑ a : Quotient x.rel,
      (t.1.1.map x.proj a).toReal * (-Real.log (t.1.1.map x.proj a).toReal) := by
  let _ := x.fintypeQuot
  rw [shannonTupleFun_apply_eq, shannonEntropyFun_apply, rvShannonEntropy_def,
    InformationTheory.pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.negMulLog]; ring

/-- **Chain rule for Shannon entropy** on `MeasACFun Ω 0`. -/
theorem shannonTupleFun_chainRule {Ω : Type*} [Countable Ω] :
    IsChainRule (shannonTupleFun (Ω := Ω)) := fun x y ↦ by
  rw [shannonTupleFun_def, shannonTupleFun_def, shannonTupleFun_def,
    shannonEntropyFun_chainRule, liftFstMeasAC_add, liftFstMeasAC_smul]

end InformationFunctions

section ClusterEntropy

section AbstractCluster

variable {M G : Type*} [CommMonoid M] [AddCommGroup G] [DistribMulAction M G]

private lemma neg_one_pow_mul_self (a : ℕ) : (-1 : ℤ) ^ a * (-1 : ℤ) ^ a = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma neg_one_pow_compl_eq {α : Type*} [DecidableEq α] {K U : Finset α} (hKU : K ⊆ U) :
    (-1 : ℤ) ^ K.card * (-1 : ℤ) ^ U.card = (-1 : ℤ) ^ (U \ K).card := by
  have hcard : (U \ K).card + K.card = U.card := by
    have := Finset.card_sdiff_add_card_eq_card hKU; omega
  rw [← hcard, pow_add]; calc
    (-1 : ℤ) ^ K.card * ((-1 : ℤ) ^ (U \ K).card * (-1 : ℤ) ^ K.card) =
        (-1 : ℤ) ^ (U \ K).card * ((-1 : ℤ) ^ K.card * (-1 : ℤ) ^ K.card) := by ring
    _ = (-1 : ℤ) ^ (U \ K).card := by rw [neg_one_pow_mul_self, mul_one]

private lemma sum_zsmul_eq_cluster {ι : Type*} (s : Finset ι) (c : ι → ℤ) (g : G) :
    ∑ i ∈ s, c i • g = (∑ i ∈ s, c i) • g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih, add_zsmul]

private lemma neg_one_pow_sub_eq {a b : ℕ} (hab : a ≤ b) :
    (-1 : ℤ) ^ (b - a) = (-1 : ℤ) ^ b * (-1 : ℤ) ^ a := by
  calc (-1 : ℤ) ^ (b - a)
      = (-1 : ℤ) ^ (b - a) * ((-1 : ℤ) ^ a * (-1 : ℤ) ^ a) := by rw [neg_one_pow_mul_self, mul_one]
    _ = (-1 : ℤ) ^ ((b - a) + a) * (-1 : ℤ) ^ a := by rw [pow_add]; ring
    _ = (-1 : ℤ) ^ b * (-1 : ℤ) ^ a := by rw [Nat.sub_add_cancel hab]

/-- Inclusion–exclusion expansion of `finsetIterCR` (`eq:formula_from_old_paper`):
`finsetIterCR F X J hJ = ∑ K ∈ J.powerset, (-1 : ℤ) ^ (K.card + 1) • F (finsetProd X K)`. -/
theorem finsetIterCR_eq_sum_powerset {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M)
    (J : Finset (Fin n)) (hJ : J.Nonempty) :
    finsetIterCR F X J hJ =
      ∑ K ∈ J.powerset, (-1 : ℤ) ^ (K.card + 1) • F (finsetProd X K) := by
  let L : Fin ((J.card - 1) + 1) → Finset (Fin n) :=
    fun k ↦ {(J.orderIsoOfFin (Nat.sub_add_cancel hJ.card_pos).symm k).1}
  have hinter : (⋂ k, unionDisk (L k)) = ⋂ i ∈ J, disk i := by
    let he := J.orderIsoOfFin (Nat.sub_add_cancel hJ.card_pos).symm
    ext p; simp only [L, unionDisk_singleton, Set.mem_iInter, mem_disk_iff]
    exact ⟨fun h i hi ↦ by have hp := h (he.symm ⟨i, hi⟩); rwa [he.apply_symm_apply] at hp,
      fun h k ↦ h _ (he k).2⟩
  have hhu := huMeasure_eq_iterCR hF hidem X ∅ L
  rw [unionDisk_empty, Set.sdiff_empty, finsetProd_empty, one_smul,
    show (fun k ↦ finsetProd X (L k)) =
      fun k ↦ X (J.orderIsoOfFin (Nat.sub_add_cancel hJ.card_pos).symm k) from
      funext fun k ↦ finsetProd_singleton X _, ← finsetIterCR_def F X J hJ] at hhu
  let A : Set (Atom n) := ⋂ i ∈ J, disk i
  let g : Finset (Fin n) → G := fun K ↦
    F (finsetProd X Finset.univ) - F (finsetProd X (Finset.univ \ K))
  let Fset : Finset (Finset (Fin n)) := Finset.univ.powerset.filter (J ⊆ ·)
  have hsupp : (Set.toFinite A).toFinset.image Atom.supp = Fset := by
    ext I; simp only [A, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_iInter, mem_disk_iff,
      Fset, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨fun ⟨_, hp, h⟩ ↦ h ▸ hp, fun hJI ↦ ⟨⟨I, hJ.mono hJI⟩, hJI, rfl⟩⟩
  have hsum_A : huMeasure F X A = ∑ I ∈ Fset, huAtomVal F X I := by
    rw [huMeasure_def, ← hsupp, Finset.sum_image (fun p _ q _ h ↦ Atom.ext h)]
  have hswap : (∑ I ∈ Fset, huAtomVal F X I) = ∑ K ∈ Finset.univ.powerset,
      (∑ I ∈ Fset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card)) • g K := by
    have hsplit : ∀ I ∈ Fset, huAtomVal F X I = ∑ K ∈ Finset.univ.powerset,
        if K ⊆ I then (-1 : ℤ) ^ (I.card - K.card) • g K else 0 := fun I _ ↦ by
      rw [huAtomVal_def, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext K; simp) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    exact Finset.sum_congr rfl fun K _ ↦ by rw [← Finset.sum_filter, sum_zsmul_eq_cluster]
  have hcoeff : ∀ K ∈ (Finset.univ : Finset (Fin n)).powerset,
      ∑ I ∈ Fset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card) =
        if Finset.univ \ J ⊆ K then (-1 : ℤ) ^ (Finset.univ \ K).card else 0 := by
    intro K _
    have hfilt : Fset.filter (K ⊆ ·) =
        (Finset.univ : Finset (Fin n)).powerset.filter ((J ∪ K) ⊆ ·) := by
      ext I; simp [Fset, Finset.union_subset_iff]
    have hcongr : (∑ I ∈ Fset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card)) = (-1 : ℤ) ^ K.card *
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter ((J ∪ K) ⊆ ·),
          (-1 : ℤ) ^ I.card := by
      rw [hfilt, Finset.mul_sum]; refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [neg_one_pow_sub_eq
        (Finset.card_le_card (Finset.subset_union_right.trans (Finset.mem_filter.mp hI).2)),
        mul_comm]
    rw [hcongr, sum_neg_one_pow_card_Icc (Finset.subset_univ (J ∪ K))]
    have heq_u : Finset.univ = J ∪ K ↔ Finset.univ \ J ⊆ K := by
      simp only [Finset.ext_iff, Finset.subset_iff, Finset.mem_univ, Finset.mem_union,
        Finset.mem_sdiff, true_and, true_iff]; exact forall_congr' fun _ ↦ or_iff_not_imp_left
    by_cases hJK : Finset.univ \ J ⊆ K
    · rw [ite_eq_left (heq_u.mpr hJK), ite_eq_left hJK, ← heq_u.mpr hJK,
        neg_one_pow_compl_eq (Finset.subset_univ K)]
    · rw [ite_eq_right (mt heq_u.mp hJK), ite_eq_right hJK, mul_zero]
  have hcollapse :
      ∑ K ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∑ I ∈ Fset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card)) • g K =
        ∑ K' ∈ J.powerset, (-1 : ℤ) ^ K'.card • g (Finset.univ \ K') := by
    have hrew : ∀ K ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∑ I ∈ Fset.filter (K ⊆ ·), (-1 : ℤ) ^ (I.card - K.card)) • g K =
          if Finset.univ \ J ⊆ K then (-1 : ℤ) ^ (Finset.univ \ K).card • g K else 0 :=
      fun K hK ↦ by rw [hcoeff K hK]; split_ifs <;> simp only [zero_zsmul]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter]
    refine Finset.sum_bij (fun K _ ↦ Finset.univ \ K)
      (fun K hK ↦ Finset.mem_powerset.mpr fun i hi ↦ by
        by_contra hiJ
        exact (Finset.mem_sdiff.mp hi).2
          ((Finset.mem_filter.mp hK).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiJ⟩)))
      (fun _ _ _ _ hEq ↦ by
        simpa only [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using
          congrArg (Finset.univ \ ·) hEq)
      (fun K' hK' ↦ ⟨Finset.univ \ K', Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), fun i hi ↦
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hiK' ↦
              (Finset.mem_sdiff.mp hi).2 (Finset.mem_powerset.mp hK' hiK')⟩⟩,
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)⟩)
      fun K _ ↦ by rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  rw [← hhu, hinter]; change huMeasure F X A = _; rw [hsum_A, hswap, hcollapse]
  rw [Finset.sum_congr rfl (fun K' _ ↦ show (-1 : ℤ) ^ K'.card • g (Finset.univ \ K') =
      (-1 : ℤ) ^ K'.card • F (finsetProd X Finset.univ) -
        (-1 : ℤ) ^ K'.card • F (finsetProd X K') by
      simp only [g, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _), smul_sub]),
    Finset.sum_sub_distrib, sum_zsmul_eq_cluster, Finset.sum_powerset_neg_one_pow_card,
    ite_eq_right hJ.ne_empty, zero_zsmul, zero_sub, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun K _ ↦ by rw [← neg_zsmul, pow_succ', neg_one_mul]

/-- Cluster cross-entropy / Möbius-alternating sum formula (`eq:cluster_entropy`). -/
def clusterFormula {n : ℕ} (F : M → G) (X : Fin n → M) (J : Finset (Fin n)) : G :=
  ∑ K ∈ J.powerset, (-1 : ℤ) ^ (J.card - K.card) • F (finsetProd X K)

omit [DistribMulAction M G] in
lemma clusterFormula_def {n : ℕ} (F : M → G) (X : Fin n → M) (J : Finset (Fin n)) :
    clusterFormula F X J =
      ∑ K ∈ J.powerset, (-1 : ℤ) ^ (J.card - K.card) • F (finsetProd X K) := rfl

/-- Sign-twist equivalence between `finsetIterCR` and `clusterFormula`
(`eq:cluster_entropy`–`eq:formula_from_old_paper`):
`finsetIterCR F X J hJ = (-1 : ℤ) ^ (J.card + 1) • clusterFormula F X J`. -/
theorem finsetIterCR_eq_clusterFormula {n : ℕ} {F : M → G} (hF : IsChainRule F)
    (hidem : ∀ m : M, IsIdempotentElem m) (X : Fin n → M)
    (J : Finset (Fin n)) (hJ : J.Nonempty) :
    finsetIterCR F X J hJ = (-1 : ℤ) ^ (J.card + 1) • clusterFormula F X J := by
  rw [finsetIterCR_eq_sum_powerset hF hidem X J hJ, clusterFormula_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [smul_smul, neg_one_pow_sub_eq (Finset.card_le_card (Finset.mem_powerset.mp hK))]
  congr 1
  calc (-1 : ℤ) ^ (K.card + 1)
      = ((-1 : ℤ) ^ J.card * (-1 : ℤ) ^ J.card) * ((-1 : ℤ) * (-1 : ℤ) ^ K.card) := by
          rw [neg_one_pow_mul_self, one_mul, ← pow_succ']
    _ = (-1 : ℤ) ^ (J.card + 1) * ((-1 : ℤ) ^ J.card * (-1 : ℤ) ^ K.card) := by
          rw [pow_succ']; ring

theorem iterCR_sub (F₁ F₂ : M → G) :
    ∀ {q : ℕ} (Y : Fin (q + 1) → M), iterCR (F₁ - F₂) Y = iterCR F₁ Y - iterCR F₂ Y
  | 0, _ => rfl
  | _ + 1, Y => by
    rw [iterCR_succ, iterCR_succ, iterCR_succ, iterCR_sub F₁ F₂ (Fin.init Y), smul_sub]; abel

theorem finsetIterCR_sub {n : ℕ} (F₁ F₂ : M → G) (X : Fin n → M)
    (J : Finset (Fin n)) (hJ : J.Nonempty) :
    finsetIterCR (F₁ - F₂) X J hJ = finsetIterCR F₁ X J hJ - finsetIterCR F₂ X J hJ :=
  iterCR_sub F₁ F₂ _

end AbstractCluster

section Specializations

/-- Inclusion–exclusion formula for higher-order cross-entropy. -/
theorem crossEntropyFun_finsetIterCR_eq_sum_powerset {Ω : Type*} [Countable Ω] {n : ℕ}
    (X : Fin n → RVClass Ω) (J : Finset (Fin n)) (hJ : J.Nonempty) :
    finsetIterCR (crossEntropyFun (Ω := Ω)) X J hJ =
      ∑ K ∈ J.powerset, (-1 : ℤ) ^ (K.card + 1) • crossEntropyFun (finsetProd X K) :=
  finsetIterCR_eq_sum_powerset crossEntropyFun_chainRule isIdempotentElem_rvClass X J hJ

/-- Sign-twist identity relating higher-order cross-entropy and cluster cross-entropy. -/
theorem crossEntropyFun_finsetIterCR_eq_clusterFormula {Ω : Type*} [Countable Ω] {n : ℕ}
    (X : Fin n → RVClass Ω) (J : Finset (Fin n)) (hJ : J.Nonempty) :
    finsetIterCR (crossEntropyFun (Ω := Ω)) X J hJ =
      (-1 : ℤ) ^ (J.card + 1) • clusterFormula (crossEntropyFun (Ω := Ω)) X J :=
  finsetIterCR_eq_clusterFormula crossEntropyFun_chainRule isIdempotentElem_rvClass X J hJ

/-- Inclusion–exclusion formula for higher-order Kullback–Leibler divergence. -/
theorem klFun_finsetIterCR_eq_sum_powerset {Ω : Type*} [Countable Ω] {n : ℕ}
    (X : Fin n → RVClass Ω) (J : Finset (Fin n)) (hJ : J.Nonempty) :
    finsetIterCR (klFun (Ω := Ω)) X J hJ =
      ∑ K ∈ J.powerset, (-1 : ℤ) ^ (K.card + 1) • klFun (finsetProd X K) :=
  finsetIterCR_eq_sum_powerset klFun_chainRule isIdempotentElem_rvClass X J hJ

/-- Higher-order Kullback–Leibler divergence as cross-entropy minus lifted interaction info. -/
theorem klFun_finsetIterCR_eq_crossEntropy_sub_shannon {Ω : Type*} [Countable Ω] {n : ℕ}
    (X : Fin n → RVClass Ω) (J : Finset (Fin n)) (hJ : J.Nonempty) :
    finsetIterCR (klFun (Ω := Ω)) X J hJ =
      finsetIterCR (crossEntropyFun (Ω := Ω)) X J hJ -
        finsetIterCR (fun y : RVClass Ω ↦ liftFstMeasAC 1 (shannonEntropyFun y)) X J hJ := by
  have hfun : (klFun (Ω := Ω)) =
      crossEntropyFun - fun y : RVClass Ω ↦ liftFstMeasAC 1 (shannonEntropyFun y) :=
    funext fun y ↦ by rw [Pi.sub_apply, crossEntropyFun_eq_shannon_add_klFun y, add_sub_cancel_left]
  rw [hfun, finsetIterCR_sub]

end Specializations

end ClusterEntropy

section StableRestrictions

/-- Submonoid of `RVClass Ω` generated by `x : Fin n → RVClass Ω` (`def:stable`). -/
def rvSubmonoid {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) : Submonoid (RVClass Ω) :=
  Submonoid.closure (Set.range x)

lemma rvSubmonoid_def {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) :
    rvSubmonoid x = Submonoid.closure (Set.range x) := rfl

/-- Generator `x i` viewed in `rvSubmonoid x`. -/
def rvSubmonoid_gen {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) (i : Fin n) : rvSubmonoid x :=
  ⟨x i, Submonoid.subset_closure ⟨i, rfl⟩⟩

@[simp] lemma rvSubmonoid_gen_coe {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) (i : Fin n) :
    ((rvSubmonoid_gen x i : rvSubmonoid x) : RVClass Ω) = x i := rfl

/-- Characterization of `rvSubmonoid x` as finite products `finsetProd x I`. -/
theorem mem_rvSubmonoid_iff_exists_finsetProd {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω)
    {y : RVClass Ω} :
    y ∈ rvSubmonoid x ↔ ∃ I : Finset (Fin n), y = finsetProd x I := by
  constructor
  · intro hy
    induction hy using Submonoid.closure_induction with
    | mem _ h => rcases h with ⟨i, rfl⟩; exact ⟨{i}, (finsetProd_singleton x i).symm⟩
    | one => exact ⟨∅, (finsetProd_empty x).symm⟩
    | mul _ _ _ _ ha hb =>
      rcases ha with ⟨I, rfl⟩; rcases hb with ⟨J, rfl⟩
      exact ⟨I ∪ J, (finsetProd_union isIdempotentElem_rvClass x I J).symm⟩
  · rintro ⟨I, rfl⟩
    rw [finsetProd_def]
    exact Submonoid.prod_mem (rvSubmonoid x) fun i _ ↦ Submonoid.subset_closure ⟨i, rfl⟩

/-- Every element of `rvSubmonoid x` is idempotent. -/
theorem isIdempotentElem_rvSubmonoid {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω)
    (m : rvSubmonoid x) : IsIdempotentElem m :=
  Subtype.ext (isIdempotentElem_rvClass m.1)

/-- Stable property of probability tuples wrt `x : Fin n → RVClass Ω` (`def:stable`). -/
def IsStableProp {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) (r : ℕ)
    (R : PMFTuple Ω r → Prop) : Prop :=
  @MeasurableSet _ (pmfTupleMeasurableSpace Ω r) { t | R t } ∧
  ∀ (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }), R t.1 →
    ∀ (I : Finset (Fin n)) (q : Quotient (finsetProd x I).rel)
      (hq : t.1.1.map (finsetProd x I).proj q ≠ 0),
      R (condTuple t (finsetProd x I).proj q hq).1

lemma isStableProp_def {Ω : Type*} {n : ℕ} (x : Fin n → RVClass Ω) (r : ℕ)
    (R : PMFTuple Ω r → Prop) : IsStableProp x r R =
      (@MeasurableSet _ (pmfTupleMeasurableSpace Ω r) { t | R t } ∧
      ∀ (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }), R t.1 →
        ∀ (I : Finset (Fin n)) (q : Quotient (finsetProd x I).rel)
          (hq : t.1.1.map (finsetProd x I).proj q ≠ 0),
          R (condTuple t (finsetProd x I).proj q hq).1) := rfl

@[simp, grind =] lemma isStableProp_iff {Ω : Type*} {n : ℕ} {x : Fin n → RVClass Ω} {r : ℕ}
    {R : PMFTuple Ω r → Prop} : IsStableProp x r R ↔
      (@MeasurableSet _ (pmfTupleMeasurableSpace Ω r) { t | R t } ∧
      ∀ (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }), R t.1 →
        ∀ (I : Finset (Fin n)) (q : Quotient (finsetProd x I).rel)
          (hq : t.1.1.map (finsetProd x I).proj q ≠ 0),
          R (condTuple t (finsetProd x I).proj q hq).1) := Iff.rfl

lemma IsStableProp.measurableSet {Ω : Type*} {n : ℕ} {x : Fin n → RVClass Ω} {r : ℕ}
    {R : PMFTuple Ω r → Prop} (hR : IsStableProp x r R) :
    @MeasurableSet _ (pmfTupleMeasurableSpace Ω r) { t | R t } := hR.1

theorem IsStableProp.cond_mem_rvSubmonoid {Ω : Type*} {n : ℕ} {x : Fin n → RVClass Ω}
    {r : ℕ} {R : PMFTuple Ω r → Prop} (hR : IsStableProp x r R)
    {t : { t : PMFTuple Ω r // t ∈ acSet Ω r }} (ht : R t.1)
    {y : RVClass Ω} (hy : y ∈ rvSubmonoid x) {q : Quotient y.rel}
    (hq : t.1.1.map y.proj q ≠ 0) : R (condTuple t y.proj q hq).1 := by
  obtain ⟨I, rfl⟩ := (mem_rvSubmonoid_iff_exists_finsetProd x).mp hy; exact hR.2 t ht I q hq

/-- Representative well-definedness of `IsStableProp`. -/
theorem isStableProp_congr {Ω : Type*} {n : ℕ} {x y : Fin n → RVClass Ω} {r : ℕ}
    {R : PMFTuple Ω r → Prop} (h : ∀ i, x i = y i) : IsStableProp x r R ↔ IsStableProp y r R := by
  have hxy : x = y := funext h; rw [hxy]

/-- Subtype measurable space on `{ t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }`. -/
abbrev restrictedTupleMeasurableSpace (Ω : Type*) (r : ℕ) (R : PMFTuple Ω r → Prop) :
    MeasurableSpace { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t } :=
  let _ := pmfTupleMeasurableSpace Ω r; Subtype.instMeasurableSpace

/-- Abelian group of measurable real-valued functionals on `{ t // t ∈ acSet Ω r ∧ R t }`
(`eq:new_group_definition`). -/
@[ext] structure RestrictedPMFFun (Ω : Type*) (r : ℕ) (R : PMFTuple Ω r → Prop) where
  /-- Underlying function on `{ t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }`. -/
  toFun : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t } → ℝ
  /-- Measurability wrt `restrictedTupleMeasurableSpace Ω r R`. -/
  measurable_toFun :
    @Measurable _ _ (restrictedTupleMeasurableSpace Ω r R) inferInstance toFun

instance {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop} :
    CoeFun (RestrictedPMFFun Ω r R)
      (fun _ ↦ { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t } → ℝ) := ⟨RestrictedPMFFun.toFun⟩

@[simp] lemma restrictedPMFFun_coe_mk {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    (f : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t } → ℝ)
    (hf : @Measurable _ _ (restrictedTupleMeasurableSpace Ω r R) inferInstance f) (t) :
    (RestrictedPMFFun.mk f hf) t = f t := rfl

/-- Pointwise abelian group structure on `RestrictedPMFFun Ω r R`. -/
instance {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop} :
    AddCommGroup (RestrictedPMFFun Ω r R) where
  add f g := ⟨fun t ↦ f t + g t, f.measurable_toFun.add g.measurable_toFun⟩
  add_assoc f g h := by ext t; exact add_assoc (f t) (g t) (h t)
  zero := ⟨fun _ ↦ 0, measurable_const⟩
  zero_add f := by ext t; exact zero_add (f t)
  add_zero f := by ext t; exact add_zero (f t)
  nsmul n f := ⟨fun t ↦ (n : ℝ) * f t, f.measurable_toFun.const_mul _⟩
  nsmul_zero f := by ext t; change ((0 : ℕ) : ℝ) * f t = 0; simp
  nsmul_succ n f := by
    ext t; change ((n + 1 : ℕ) : ℝ) * f t = (n : ℝ) * f t + f t; push_cast; ring
  neg f := ⟨fun t ↦ -(f t), f.measurable_toFun.neg⟩
  sub f g := ⟨fun t ↦ f t - g t, f.measurable_toFun.sub g.measurable_toFun⟩
  sub_eq_add_neg f g := by ext t; exact sub_eq_add_neg (f t) (g t)
  zsmul k f := ⟨fun t ↦ (k : ℝ) * f t, f.measurable_toFun.const_mul _⟩
  zsmul_zero' f := by ext t; change ((0 : ℤ) : ℝ) * f t = 0; simp
  zsmul_succ' n f := by
    ext t; change ((Int.ofNat n.succ : ℤ) : ℝ) * f t = ((n : ℕ) : ℝ) * f t + f t
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n f := by
    ext t; change ((Int.negSucc n : ℤ) : ℝ) * f t = -(((n + 1 : ℕ) : ℝ) * f t); push_cast; ring
  neg_add_cancel f := by ext t; exact neg_add_cancel (f t)
  add_comm f g := by ext t; exact add_comm (f t) (g t)

@[simp] lemma restrictedPMFFun_zero_apply {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }) : (0 : RestrictedPMFFun Ω r R) t = 0 := rfl

@[simp] lemma restrictedPMFFun_add_apply {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    (f g : RestrictedPMFFun Ω r R) (t : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }) :
    (f + g) t = f t + g t := rfl

/-- Restrict a `MeasACFun Ω r` to `{ t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }`. -/
def restrictMeasACFun {Ω : Type*} {r : ℕ} (R : PMFTuple Ω r → Prop)
    (f : MeasACFun Ω r) : RestrictedPMFFun Ω r R where
  toFun t := f ⟨t.1, t.2.1⟩
  measurable_toFun := by
    let _ := pmfTupleMeasurableSpace Ω r
    exact f.measurable_toFun.comp (Measurable.subtype_mk measurable_subtype_coe)

@[simp] lemma restrictMeasACFun_apply {Ω : Type*} {r : ℕ} (R : PMFTuple Ω r → Prop)
    (f : MeasACFun Ω r) (t : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }) :
    restrictMeasACFun R f t = f ⟨t.1, t.2.1⟩ := rfl

lemma restrictMeasACFun_add {Ω : Type*} {r : ℕ} (R : PMFTuple Ω r → Prop) (f g : MeasACFun Ω r) :
    restrictMeasACFun R (f + g) = restrictMeasACFun R f + restrictMeasACFun R g := rfl

/-- Extend `f : RestrictedPMFFun Ω r R` by `0` outside `{ t | R t }` on `acSet Ω r`. -/
noncomputable def extendByZero {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    (hR_meas : @MeasurableSet _ (pmfTupleMeasurableSpace Ω r) { t | R t })
    (f : RestrictedPMFFun Ω r R) : MeasACFun Ω r where
  toFun t := @dite ℝ (t ∈ Subtype.val ⁻¹' { u : PMFTuple Ω r | R u })
    (Classical.propDecidable _) (fun h ↦ f ⟨t.1, t.2, h⟩) (fun _ ↦ 0)
  measurable_toFun := by
    let _ := pmfTupleMeasurableSpace Ω r
    classical
    have hf_sub : @Measurable { u : { t : PMFTuple Ω r // t ∈ acSet Ω r } //
        u ∈ Subtype.val ⁻¹' { u : PMFTuple Ω r | R u } } ℝ Subtype.instMeasurableSpace
        inferInstance (fun u ↦ f ⟨u.1.1, u.1.2, u.2⟩) :=
      f.measurable_toFun.comp (Measurable.subtype_mk
        (measurable_subtype_coe.comp measurable_subtype_coe))
    exact Measurable.dite hf_sub (measurable_const (a := (0 : ℝ)))
      (hR_meas.preimage measurable_subtype_coe)

lemma extendByZero_apply_of_mem {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    (hR_meas : @MeasurableSet _ (pmfTupleMeasurableSpace Ω r) { t | R t })
    (f : RestrictedPMFFun Ω r R) {t : { t : PMFTuple Ω r // t ∈ acSet Ω r }} (ht : R t.1) :
    extendByZero hR_meas f t = f ⟨t.1, t.2, ht⟩ := by
  dsimp only [extendByZero]; split_ifs with h
  · rfl
  · exact absurd ht h

lemma restrictMeasACFun_extendByZero {Ω : Type*} {r : ℕ} {R : PMFTuple Ω r → Prop}
    (hR_meas : @MeasurableSet _ (pmfTupleMeasurableSpace Ω r) { t | R t })
    (f : RestrictedPMFFun Ω r R) : restrictMeasACFun R (extendByZero hR_meas f) = f := by
  ext t; exact extendByZero_apply_of_mem hR_meas f t.2.2

/-- Restricted kernel action (`eq:new_action`) of `rvSubmonoid x` on `RestrictedPMFFun Ω r R`. -/
noncomputable def restrictedKernelAction {Ω : Type*} [Countable Ω] {n r : ℕ}
    {x : Fin n → RVClass Ω} {R : PMFTuple Ω r → Prop} (hR : IsStableProp x r R)
    (κ : MultiplicativeKernel r) (y : rvSubmonoid x) (f : RestrictedPMFFun Ω r R) :
    RestrictedPMFFun Ω r R :=
  restrictMeasACFun R (kernelAction κ y.1 (extendByZero hR.measurableSet f))

/-- Extension independence of the restricted action (`lem:well-defined_additive_action`). -/
theorem restrictedKernelAction_eq_of_extension {Ω : Type*} [Countable Ω] {n r : ℕ}
    {x : Fin n → RVClass Ω} {R : PMFTuple Ω r → Prop} (hR : IsStableProp x r R)
    (κ : MultiplicativeKernel r) (y : rvSubmonoid x) (f : RestrictedPMFFun Ω r R)
    (f_ext : MeasACFun Ω r) (hf_ext : restrictMeasACFun R f_ext = f)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }) :
    restrictedKernelAction hR κ y f t = kernelAction κ y.1 f_ext ⟨t.1, t.2.1⟩ := by
  let _ := y.1.fintypeQuot
  rw [restrictedKernelAction, restrictMeasACFun_apply, kernelAction_apply, kernelAction_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : t.1.1.map y.1.proj q = 0
  · simp only [dite_eq_right (not_not.2 hq)]
  · have hcondR : R (condTuple ⟨t.1, t.2.1⟩ y.1.proj q hq).1 :=
      hR.cond_mem_rvSubmonoid t.2.2 y.2 hq
    have hf2 := congrArg (fun g : RestrictedPMFFun Ω r R ↦
      g ⟨(condTuple ⟨t.1, t.2.1⟩ y.1.proj q hq).1,
        (condTuple ⟨t.1, t.2.1⟩ y.1.proj q hq).2, hcondR⟩) hf_ext
    rw [restrictMeasACFun_apply] at hf2
    simp only [dite_eq_left hq, extendByZero_apply_of_mem hR.measurableSet f hcondR]; rw [← hf2]

/-- Restricted distributive monoid action for any multiplicative kernel
(`lem:well-defined_additive_action`). -/
@[instance_reducible]
noncomputable def restrictedKernelDistribMulAction {Ω : Type*} [Countable Ω] {n r : ℕ}
    {x : Fin n → RVClass Ω} {R : PMFTuple Ω r → Prop} (hR : IsStableProp x r R)
    (κ : MultiplicativeKernel r) : DistribMulAction (rvSubmonoid x) (RestrictedPMFFun Ω r R) where
  smul := restrictedKernelAction hR κ
  one_smul f := by
    ext t; change restrictedKernelAction hR κ 1 f t = f t
    rw [restrictedKernelAction, restrictMeasACFun_apply, OneMemClass.coe_one, kernelAction_one]
    exact extendByZero_apply_of_mem hR.measurableSet f t.2.2
  mul_smul y z f := by
    ext t; change restrictedKernelAction hR κ (y * z) f t =
      restrictedKernelAction hR κ y (restrictedKernelAction hR κ z f) t
    rw [restrictedKernelAction_eq_of_extension hR κ (y * z) f _
        (restrictMeasACFun_extendByZero hR.measurableSet f) t, Submonoid.coe_mul, kernelAction_mul,
      restrictedKernelAction_eq_of_extension hR κ y (restrictedKernelAction hR κ z f) _ rfl t]
  smul_zero y := by
    ext t; change restrictedKernelAction hR κ y 0 t = (0 : RestrictedPMFFun Ω r R) t
    rw [restrictedKernelAction_eq_of_extension hR κ y 0 0 rfl t, kernelAction_zero]; rfl
  smul_add y f g := by
    ext t; change restrictedKernelAction hR κ y (f + g) t =
      restrictedKernelAction hR κ y f t + restrictedKernelAction hR κ y g t
    have h_ext : restrictMeasACFun R
        (extendByZero hR.measurableSet f + extendByZero hR.measurableSet g) = f + g := by
      ext u; simp only [restrictMeasACFun_apply, measACFun_add_apply, restrictedPMFFun_add_apply,
        extendByZero_apply_of_mem hR.measurableSet f (t := ⟨u.1, u.2.1⟩) u.2.2,
        extendByZero_apply_of_mem hR.measurableSet g (t := ⟨u.1, u.2.1⟩) u.2.2]
    rw [restrictedKernelAction_eq_of_extension hR κ y (f + g) _ h_ext t, kernelAction_add,
      measACFun_add_apply, ← restrictedKernelAction_eq_of_extension hR κ y f _
        (restrictMeasACFun_extendByZero hR.measurableSet f) t,
      ← restrictedKernelAction_eq_of_extension hR κ y g _
        (restrictMeasACFun_extendByZero hR.measurableSet g) t]

/-- Canonical restricted averaged-conditioning `DistribMulAction` of `rvSubmonoid x` on
`RestrictedPMFFun Ω r R` (`lem:well-defined_additive_action`). -/
@[instance_reducible]
noncomputable def restrictedDistribMulAction {Ω : Type*} [Countable Ω] {n r : ℕ}
    {x : Fin n → RVClass Ω} {R : PMFTuple Ω r → Prop} (hR : IsStableProp x r R) :
    DistribMulAction (rvSubmonoid x) (RestrictedPMFFun Ω r R) :=
  restrictedKernelDistribMulAction hR (MultiplicativeKernel.avg r)

/-- Restriction of `F : RVClass Ω → MeasACFun Ω r` to `rvSubmonoid x` (`eq:new_F_def`). -/
noncomputable def restrictFun {Ω : Type*} {n r : ℕ} {x : Fin n → RVClass Ω}
    (R : PMFTuple Ω r → Prop) (F : RVClass Ω → MeasACFun Ω r) :
    rvSubmonoid x → RestrictedPMFFun Ω r R :=
  fun y ↦ restrictMeasACFun R (F y.1)

lemma restrictFun_apply {Ω : Type*} {n r : ℕ} {x : Fin n → RVClass Ω}
    (R : PMFTuple Ω r → Prop) (F : RVClass Ω → MeasACFun Ω r) (y : rvSubmonoid x)
    (t : { t : PMFTuple Ω r // t ∈ acSet Ω r ∧ R t }) : restrictFun R F y t = F y.1 ⟨t.1, t.2.1⟩ :=
  rfl

/-- Restriction of a chain-rule functional preserves `IsChainRule` for any `MultiplicativeKernel`
(`pro:property_restriction_chain_rule`). -/
theorem restrictFun_kernel_isChainRule {Ω : Type*} [Countable Ω] {n r : ℕ}
    {x : Fin n → RVClass Ω} {R : PMFTuple Ω r → Prop} (hR : IsStableProp x r R)
    (κ : MultiplicativeKernel r) {F : RVClass Ω → MeasACFun Ω r}
    (hF : @IsChainRule (RVClass Ω) (MeasACFun Ω r) _ _ (kernelDistribMulAction κ) F) :
    let _ := restrictedKernelDistribMulAction hR κ
    IsChainRule (restrictFun (x := x) R F) := by
  dsimp only; let _ := restrictedKernelDistribMulAction hR κ
  intro y z; ext t
  have hxy : F (y.1 * z.1) = F y.1 + kernelAction κ y.1 (F z.1) := hF y.1 z.1
  have hact := restrictedKernelAction_eq_of_extension hR κ y (restrictFun R F z) (F z.1) rfl t
  change restrictMeasACFun R (F (y.1 * z.1)) t =
    restrictMeasACFun R (F y.1) t + restrictedKernelAction hR κ y (restrictFun R F z) t
  rw [hxy, restrictMeasACFun_add, restrictedPMFFun_add_apply, hact]
  simp only [restrictMeasACFun_apply]

/-- Canonical averaged-conditioning chain rule for `restrictFun R F`
(`pro:property_restriction_chain_rule`). -/
theorem restrictFun_isChainRule {Ω : Type*} [Countable Ω] {n r : ℕ}
    {x : Fin n → RVClass Ω} {R : PMFTuple Ω r → Prop} (hR : IsStableProp x r R)
    {F : RVClass Ω → MeasACFun Ω r} (hF : IsChainRule F) :
    let _ := restrictedDistribMulAction hR
    IsChainRule (restrictFun (x := x) R F) :=
  restrictFun_kernel_isChainRule hR (MultiplicativeKernel.avg r) hF

/-- The MRF property `MRF(G; x₁, ..., xₙ)` on `PMFTuple Ω r` (`eq:mrf_property_yeah`). -/
noncomputable def mrfProp {Ω : Type*} {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → RVClass Ω) (r : ℕ) (t : PMFTuple Ω r) : Prop :=
  IsPMRF t.1 G x ∧ ∀ i : Fin r, IsPMRF (t.2 i) G x

lemma mrfProp_def {Ω : Type*} {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → RVClass Ω)
    (r : ℕ) (t : PMFTuple Ω r) :
    mrfProp G x r t = (IsPMRF t.1 G x ∧ ∀ i : Fin r, IsPMRF (t.2 i) G x) := rfl

@[simp, grind =] lemma mrfProp_iff {Ω : Type*} {n : ℕ} {G : SimpleGraph (Fin n)}
    {x : Fin n → RVClass Ω} {r : ℕ} {t : PMFTuple Ω r} :
    mrfProp G x r t ↔ IsPMRF t.1 G x ∧ ∀ i : Fin r, IsPMRF (t.2 i) G x := Iff.rfl

private lemma measurableSet_pIndep {Ω : Type*} [Countable Ω] (u v w : RVClass Ω) :
    @MeasurableSet _ (pmfMeasurableSpace Ω) { P : PMF Ω | PIndep P u v w } := by
  let _ := pmfMeasurableSpace Ω
  let _ := u.fintypeQuot; let _ := v.fintypeQuot; let _ := w.fintypeQuot
  have h_eq : { P : PMF Ω | PIndep P u v w } =
      ⋂ (a : Quotient u.rel) (b : Quotient v.rel) (c : Quotient w.rel),
        { P : PMF Ω | (P.map (fun ω ↦ ((u.proj ω, v.proj ω), w.proj ω)) ((a, b), c)).toReal *
            (P.map w.proj c).toReal - (P.map (fun ω ↦ (u.proj ω, w.proj ω)) (a, c)).toReal *
            (P.map (fun ω ↦ (v.proj ω, w.proj ω)) (b, c)).toReal = 0 } := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_iInter, pIndep_iff, pIndepFun_iff, sub_eq_zero]
    refine forall₃_congr fun a b c ↦ ?_
    rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul, ENNReal.toReal_eq_toReal_iff'
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  rw [h_eq]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun c ↦ ?_
  exact (((measurable_pmf_map_eval _ ((a, b), c)).mul (measurable_pmf_map_eval _ c)).sub
    ((measurable_pmf_map_eval _ (a, c)).mul (measurable_pmf_map_eval _ (b, c))))
    (measurableSet_singleton (0 : ℝ))

private lemma measurableSet_isPMRF {Ω : Type*} [Countable Ω] {n : ℕ}
    (G : SimpleGraph (Fin n)) (x : Fin n → RVClass Ω) :
    @MeasurableSet _ (pmfMeasurableSpace Ω) { P : PMF Ω | IsPMRF P G x } := by
  classical
  let _ := pmfMeasurableSpace Ω
  have h_eq : { P : PMF Ω | IsPMRF P G x } =
      ⋂ (A : Finset (Fin n)) (B : Finset (Fin n)) (C : Finset (Fin n)),
        if Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
            G.SetSeparates (A : Set (Fin n)) (B : Set (Fin n)) (C : Set (Fin n)) then
          { P : PMF Ω | PIndep P (finsetProd x A) (finsetProd x B) (finsetProd x C) }
        else Set.univ := by
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_iInter, isPMRF_iff, isSeparoidMRF_iff_finset]
    refine forall₃_congr fun A B C ↦ ?_
    by_cases h : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
        G.SetSeparates (A : Set (Fin n)) (B : Set (Fin n)) (C : Set (Fin n))
    · rw [ite_eq_left h]; exact ⟨fun f ↦ f h.1 h.2.1 h.2.2.1 h.2.2.2, fun f _ _ _ _ ↦ f⟩
    · rw [ite_eq_right h]; simp only [Set.mem_univ, iff_true]
      exact fun h1 h2 h3 h4 ↦ absurd ⟨h1, h2, h3, h4⟩ h
  rw [h_eq]
  refine MeasurableSet.iInter fun A ↦ MeasurableSet.iInter fun B ↦ MeasurableSet.iInter fun C ↦ ?_
  split_ifs; exacts [measurableSet_pIndep _ _ _, MeasurableSet.univ]

/-- `mrfProp G x r` is a stable property (`cor:mrf_stable_conditioning`, `eq:mrf_property_yeah`). -/
theorem isStableProp_mrfProp {Ω : Type*} [Countable Ω] {n : ℕ}
    (G : SimpleGraph (Fin n)) (x : Fin n → RVClass Ω) (r : ℕ) :
    IsStableProp x r (mrfProp G x r) := by
  let _ := pmfTupleMeasurableSpace Ω r
  refine ⟨?_, fun t ht I q hq ↦ ⟨ht.1.fiberCond I hq,
    fun i ↦ (ht.2 i).fiberCond I ((t.2 i).map_ne_zero _ q hq)⟩⟩
  have h_eq : { t : PMFTuple Ω r | mrfProp G x r t } =
      ((fun t : PMFTuple Ω r ↦ t.1) ⁻¹' { P : PMF Ω | IsPMRF P G x }) ∩
        ⋂ i : Fin r, (fun t : PMFTuple Ω r ↦ t.2 i) ⁻¹' { Q : PMF Ω | IsPMRF Q G x } := by
    ext t
    simp only [mrfProp_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h_eq]
  exact ((measurableSet_isPMRF G x).preimage (measurable_pmfTuple_fst Ω r)).inter
    (MeasurableSet.iInter fun i ↦ (measurableSet_isPMRF G x).preimage (measurable_pmfTuple_snd Ω i))

private lemma pmf_map_triple_sum_mid {Ω α β γ : Type*} [Fintype β] (p : PMF Ω)
    (f₁ : Ω → α) (f₂ : Ω → β) (f₃ : Ω → γ) (c : α) (a : γ) :
    ∑ b : β, p.map (fun ω ↦ ((f₁ ω, f₂ ω), f₃ ω)) ((c, b), a) =
      p.map (fun ω ↦ (f₁ ω, f₃ ω)) (c, a) := by
  classical
  simp_rw [PMF.map_apply]
  rw [← Summable.tsum_finsetSum fun (_ : β) _ ↦ CompleteLattice.summable]
  refine tsum_congr fun ω ↦ ?_
  by_cases hca : (c, a) = (f₁ ω, f₃ ω)
  · rcases Prod.ext_iff.mp hca with ⟨hc, ha⟩; dsimp only at hc ha; rw [ite_eq_left hca]
    refine (Finset.sum_congr rfl fun b _ ↦ ?_).trans
      ((Finset.sum_ite_eq Finset.univ (f₂ ω) (fun _ ↦ p ω)).trans (ite_eq_left (Finset.mem_univ _)))
    by_cases hb : b = f₂ ω
    · simp [hc, ha, hb]
    · simp [hb, Ne.symm hb]
  · rw [ite_eq_right hca]; exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦
      hca (congrArg (fun z : (α × β) × γ ↦ (z.1.1, z.2)) h)

/-- **MRF Restriction Theorem** (`thm:get_mrf_for_free_with_restriction`):
if `F : RVClass Ω → MeasACFun Ω r` has the single-term form `eq:F_stronger_assumption` and satisfies
the chain rule wrt averaged conditioning, and `R` is a stable property implying `mrfProp G x r` on
`acSet Ω r`, then `x` forms a restricted `F`-Markov random field wrt `G`. -/
theorem isFMRF_restrictFun_of_implies_mrfProp {Ω : Type*} [Countable Ω] {n r : ℕ}
    (G : SimpleGraph (Fin n)) (x : Fin n → RVClass Ω)
    {R : PMFTuple Ω r → Prop} (hR : IsStableProp x r R)
    (hR_mrf : ∀ t ∈ acSet Ω r, R t → mrfProp G x r t)
    {F : RVClass Ω → MeasACFun Ω r} (hF : IsChainRule F) (h : ℝ → (Fin r → ℝ) → ℝ)
    (hF_eq : ∀ (y : RVClass Ω) (t : { t : PMFTuple Ω r // t ∈ acSet Ω r }),
      let _ := y.fintypeQuot
      F y t = ∑ a : Quotient y.rel, (t.1.1.map y.proj a).toReal *
        h (t.1.1.map y.proj a).toReal (fun i ↦ ((t.1.2 i).map y.proj a).toReal)) :
    let _ := restrictedDistribMulAction hR
    IsSeparoidMRF G (fIndep (restrictFun (x := x) R F)) (fun i ↦ rvSubmonoid_gen x i) := by
  let _ := restrictedDistribMulAction hR; rw [isSeparoidMRF_iff_finset]
  intro A B C hAB hAC hBC hsep
  let xA : rvSubmonoid x := finsetProd (fun i ↦ rvSubmonoid_gen x i) A
  let xB : rvSubmonoid x := finsetProd (fun i ↦ rvSubmonoid_gen x i) B
  let xC : rvSubmonoid x := finsetProd (fun i ↦ rvSubmonoid_gen x i) C
  let yA := finsetProd x A; let yB := finsetProd x B; let yC := finsetProd x C
  have hcoe : ∀ S : Finset (Fin n),
      (finsetProd (fun i ↦ rvSubmonoid_gen x i) S).1 = finsetProd x S := fun S ↦ by
    simp [finsetProd_def]
  refine ((tfae_fIndep (restrictFun_isChainRule hR hF) (isIdempotentElem_rvSubmonoid x)
    xA xB xC).out 1 4).mpr ?_
  ext t; let tAC : { t : PMFTuple Ω r // t ∈ acSet Ω r } := ⟨t.1, t.2.1⟩
  change restrictedKernelAction hR (MultiplicativeKernel.avg r) xC (restrictFun R F xA) t =
    restrictedKernelAction hR (MultiplicativeKernel.avg r) (xC * xB) (restrictFun R F xA) t
  rw [restrictedKernelAction_eq_of_extension hR (MultiplicativeKernel.avg r) xC
      (restrictFun R F xA) (F xA.1) rfl t,
    restrictedKernelAction_eq_of_extension hR (MultiplicativeKernel.avg r) (xC * xB)
      (restrictFun R F xA) (F xA.1) rfl t,
    Submonoid.coe_mul, hcoe A, hcoe B, hcoe C]; symm
  let _ := yA.fintypeQuot; let _ := yB.fintypeQuot; let _ := yC.fintypeQuot
  have hmrf := hR_mrf t.1 t.2.1 t.2.2
  have hp1 : PIndep t.1.1 yA yB yC := (isSeparoidMRF_iff_finset G _ x).mp hmrf.1 hAB hAC hBC hsep
  have hp2 : ∀ i, PIndep (t.1.2 i) yA yB yC := fun i ↦
    (isSeparoidMRF_iff_finset G _ x).mp (hmrf.2 i) hAB hAC hBC hsep
  have hfib_eq : ∀ {p : PMF Ω} (hp : PIndep p yA yB yC) (c : Quotient yC.rel)
      (b : Quotient yB.rel) (hpC : p.map yC.proj c ≠ 0)
      (hpCB : p.map (fun ω ↦ (yC.proj ω, yB.proj ω)) (c, b) ≠ 0) (a : Quotient yA.rel),
      (p.fiberCond (fun ω ↦ (yC.proj ω, yB.proj ω)) (c, b) hpCB).map yA.proj a =
        (p.fiberCond yC.proj c hpC).map yA.proj a := by
    intro p hp c b hpC hpCB a
    have hiff : ∀ ω, (yC.proj ω, yB.proj ω) = (c, b) ↔ (yB.proj ω, yC.proj ω) = (b, c) :=
      fun ω ↦ by simp only [Prod.ext_iff, and_comm]
    have hpBC : p.map (fun ω ↦ (yB.proj ω, yC.proj ω)) (b, c) ≠ 0 := by
      rwa [← tuple_map_eq_of_preimage p hiff]
    rw [tuple_fiberCond_eq_of_preimage p hiff hpCB hpBC]
    exact (pIndepFun_iff_fiberCond_eq p yA.proj yB.proj yC.proj).mp hp b c hpBC hpC a
  change ((yC * yB) • F yA) tAC = (yC • F yA) tAC
  rw [show yC * yB = RVClass.ofFun (fun ω ↦ (yC.proj ω, yB.proj ω)) by
      rw [ofFun_prodMk, RVClass.ofFun_proj, RVClass.ofFun_proj],
    measACFun_smul_ofFun_apply, Fintype.sum_prod_type, measACFun_smul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : t.1.1.map yC.proj c = 0
  · rw [dite_eq_right (not_not.2 hc)]
    exact Finset.sum_eq_zero fun b _ ↦
      dite_eq_right (not_not.2 (tuple_map_pair_fst_zero t.1.1 yC.proj yB.proj hc b))
  · have hb_eq : ∀ b : Quotient yB.rel,
        (if hcb : tAC.1.1.map (fun ω ↦ (yC.proj ω, yB.proj ω)) (c, b) ≠ 0 then
          (tAC.1.1.map (fun ω ↦ (yC.proj ω, yB.proj ω)) (c, b)).toReal *
            F yA (condTuple tAC (fun ω ↦ (yC.proj ω, yB.proj ω)) (c, b) hcb) else 0) =
        ∑ a : Quotient yA.rel,
          (t.1.1.map (fun ω ↦ ((yC.proj ω, yB.proj ω), yA.proj ω)) ((c, b), a)).toReal *
            h ((condTuple tAC yC.proj c hc).1.1.map yA.proj a).toReal
              (fun i ↦ (((condTuple tAC yC.proj c hc).1.2 i).map yA.proj a).toReal) := by
      intro b
      by_cases hcb : tAC.1.1.map (fun ω ↦ (yC.proj ω, yB.proj ω)) (c, b) = 0
      · rw [dite_eq_right (not_not.2 hcb)]
        exact (Finset.sum_eq_zero fun a _ ↦ by
          rw [tuple_map_pair_fst_zero t.1.1 (fun ω ↦ (yC.proj ω, yB.proj ω)) yA.proj hcb a,
            ENNReal.toReal_zero, zero_mul]).symm
      · rw [dite_eq_left hcb, hF_eq yA (condTuple tAC _ (c, b) hcb), Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [condTuple_fst, ← mul_assoc, ← tuple_map_pair_toReal_eq t.1.1
          (fun ω ↦ (yC.proj ω, yB.proj ω)) yA.proj (c, b) a hcb, condTuple_fst,
          hfib_eq hp1 c b hc hcb a]
        congr 2; ext i
        rw [condTuple_snd, condTuple_snd, hfib_eq (hp2 i) c b
          ((tAC.2 i).map_ne_zero yC.proj c hc) ((tAC.2 i).map_ne_zero _ (c, b) hcb) a]
    simp_rw [hb_eq]; rw [Finset.sum_comm]
    have ha_eq : ∀ a : Quotient yA.rel, (∑ b : Quotient yB.rel,
          (t.1.1.map (fun ω ↦ ((yC.proj ω, yB.proj ω), yA.proj ω)) ((c, b), a)).toReal *
            h ((condTuple tAC yC.proj c hc).1.1.map yA.proj a).toReal
              (fun i ↦ (((condTuple tAC yC.proj c hc).1.2 i).map yA.proj a).toReal)) =
        (t.1.1.map yC.proj c).toReal *
          (((condTuple tAC yC.proj c hc).1.1.map yA.proj a).toReal *
            h ((condTuple tAC yC.proj c hc).1.1.map yA.proj a).toReal
              (fun i ↦ (((condTuple tAC yC.proj c hc).1.2 i).map yA.proj a).toReal)) := fun a ↦ by
      rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun b _ ↦ PMF.apply_ne_top _ _),
        pmf_map_triple_sum_mid, tuple_map_pair_toReal_eq t.1.1 yC.proj yA.proj c a hc, mul_assoc,
        ← condTuple_fst tAC yC.proj c hc]
    simp_rw [ha_eq]
    rw [← Finset.mul_sum, ← hF_eq yA (condTuple tAC yC.proj c hc), dite_eq_left hc]

/-- Restricted `KL`-MRF theorem (`thm:get_mrf_for_free_with_restriction` for `klFun`). -/
theorem isFMRF_restrictFun_klFun {Ω : Type*} [Countable Ω] {n : ℕ} (G : SimpleGraph (Fin n))
    (x : Fin n → RVClass Ω) {R : PMFTuple Ω 1 → Prop} (hR : IsStableProp x 1 R)
    (hR_mrf : ∀ t ∈ acSet Ω 1, R t → mrfProp G x 1 t) :
    let _ := restrictedDistribMulAction hR
    IsSeparoidMRF G (fIndep (restrictFun (x := x) R klFun)) (fun i ↦ rvSubmonoid_gen x i) :=
  isFMRF_restrictFun_of_implies_mrfProp G x hR hR_mrf klFun_chainRule
    (fun p q ↦ Real.log (p / q 0)) fun y t ↦ by
      let _ := y.fintypeQuot; rw [klFun_apply, InformationTheory.discreteKLDiv_eq_sum]

/-- Restricted cross-entropy MRF theorem (`thm:get_mrf_for_free_with_restriction` for
`crossEntropyFun`). -/
theorem isFMRF_restrictFun_crossEntropyFun {Ω : Type*} [Countable Ω] {n : ℕ}
    (G : SimpleGraph (Fin n)) (x : Fin n → RVClass Ω) {R : PMFTuple Ω 1 → Prop}
    (hR : IsStableProp x 1 R) (hR_mrf : ∀ t ∈ acSet Ω 1, R t → mrfProp G x 1 t) :
    let _ := restrictedDistribMulAction hR
    IsSeparoidMRF G (fIndep (restrictFun (x := x) R crossEntropyFun))
      (fun i ↦ rvSubmonoid_gen x i) :=
  isFMRF_restrictFun_of_implies_mrfProp G x hR hR_mrf crossEntropyFun_chainRule
    (fun _ q ↦ -Real.log (q 0)) fun _ _ ↦ rfl

/-- Restricted Shannon-entropy MRF theorem (`thm:get_mrf_for_free_with_restriction` for
`shannonTupleFun`). -/
theorem isFMRF_restrictFun_shannonTupleFun {Ω : Type*} [Countable Ω] {n : ℕ}
    (G : SimpleGraph (Fin n)) (x : Fin n → RVClass Ω) {R : PMFTuple Ω 0 → Prop}
    (hR : IsStableProp x 0 R) (hR_mrf : ∀ t ∈ acSet Ω 0, R t → mrfProp G x 0 t) :
    let _ := restrictedDistribMulAction hR
    IsSeparoidMRF G (fIndep (restrictFun (x := x) R shannonTupleFun))
      (fun i ↦ rvSubmonoid_gen x i) :=
  isFMRF_restrictFun_of_implies_mrfProp G x hR hR_mrf shannonTupleFun_chainRule
    (fun p _ ↦ -Real.log p) fun y t ↦ shannonTupleFun_apply_sum y t

end StableRestrictions

end Papers.arxiv_2407_02134
