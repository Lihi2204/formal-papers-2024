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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Random Variables Monoid, Giry Measurability, and Shannon Entropy

Formalization of Section 2.1 of *Abstract Markov Random Fields* (`arXiv:2407.02134v1`):
the Giry measurable structure on probability mass functions $\Delta(\Omega)$, the commutative
idempotent monoid of equivalence classes of finite-valued random variables, the abelian group
of measurable real-valued functionals on $\Delta(\Omega)$, Shannon entropy, the averaged
conditioning monoid action, the chain rule, and higher-order interaction information.

## Main declarations

- `pmfMeasurableSpace`, `pmfMeasurableSpace_eq_comap_toMeasure`,
  `pmfMeasurableSpace_eq_comap_borel`, `measurable_pmf_eval`, `measurable_pmf_map_eval`,
  `fiberCondOrSelf`, `measurable_fiberCondOrSelf`, `fiberCond_map_apply`, `fiberCond_fiberCond`.
- `RVClass`, `RVClass.proj`, `RVClass.fintypeQuot`, `RVClass.ofFun`, `isIdempotentElem_rvClass`,
  `rvLE`, `rvLE_iff_rel_le`, `ofFun_prodMk`, `ofFun_const`, `ofFun_factorsThrough_iff`,
  `ofFun_eq_iff`, `exists_of_rvClass`.
- `MeasurablePMFFun`, `rvShannonEntropy`, `rvShannonEntropy_congr`,
  `rvShannonEntropy_eq_shannonEntropyRVReal`, `shannonEntropyFun`, `shannonEntropyFun_ofFun`.
- `rvAveragedCond`, `rvAveragedCond_ofFun`, `shannonEntropyFun_chainRule`,
  `rvShannonEntropy_prod_eq`, `interactionInfo`, `condInteractionInfo`,
  `interactionInfo_two_eq_mutualInfoRV`, `condInteractionInfo_two_eq_condMutualInfoRVReal`.

## Source correspondence

In `markov_random_fields.tex` (`arXiv:2407.02134v1`, Sec. 2.1):
- Lines 177–186: `pmfMeasurableSpace`, `pmfMeasurableSpace_eq_comap_borel`,
  `pmfMeasurableSpace_eq_comap_toMeasure`, `measurable_pmf_eval`, `measurable_pmf_map_eval`,
  `fiberCondOrSelf`, `measurable_fiberCondOrSelf`.
- `pro:monoid_of_rvs` (L218–239): `RVClass`, `CommMonoid (RVClass Ω)`,
  `isIdempotentElem_rvClass`, `rvLE`, `RVClass.ofFun`, `ofFun_factorsThrough_iff`, `ofFun_eq_iff`,
  `exists_of_rvClass`.
- Line 241: `MeasurablePMFFun`, `AddCommGroup (MeasurablePMFFun Ω)`.
- `def:shannon_entropy` (L245–258): `rvShannonEntropy`, `shannonEntropyFun`,
  `rvShannonEntropy_congr`, `rvShannonEntropy_eq_shannonEntropyRVReal`.
- `def:averaged_conditioning`, `pro:monoid_action` (L261–282): `rvAveragedCond`,
  `rvAveragedCond_ofFun`, `DistribMulAction (RVClass Ω) (MeasurablePMFFun Ω)`.
- `cor:cocycle_condition_entropy` (L287–294): `shannonEntropyFun_chainRule`,
  `rvShannonEntropy_prod_eq`.
- `def:interaction_information` (L300–311): `interactionInfo`, `condInteractionInfo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_02134

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

section MeasurablePMFSpace

variable {Ω : Type*}

/-- The smallest $\sigma$-algebra on `PMF Ω` making every evaluation `p ↦ (p ω).toReal`
measurable. -/
@[instance_reducible]
def pmfMeasurableSpace (Ω : Type*) : MeasurableSpace (PMF Ω) :=
  ⨆ ω : Ω, MeasurableSpace.comap (fun p : PMF Ω ↦ (p ω).toReal) inferInstance

/-- Definitional unfolding of `pmfMeasurableSpace`. -/
lemma pmfMeasurableSpace_def (Ω : Type*) :
    pmfMeasurableSpace Ω =
      ⨆ ω : Ω, MeasurableSpace.comap (fun p : PMF Ω ↦ (p ω).toReal) inferInstance := rfl

/-- Pointwise evaluation `p ↦ (p ω).toReal` is measurable wrt `pmfMeasurableSpace Ω`. -/
theorem measurable_pmf_eval (Ω : Type*) (ω : Ω) :
    @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance (fun p : PMF Ω ↦ (p ω).toReal) :=
  Measurable.of_comap_le (le_iSup
    (fun ω' : Ω ↦ MeasurableSpace.comap (fun p : PMF Ω ↦ (p ω').toReal) inferInstance) ω)

/-- Pointwise mass `p ↦ p ω` is measurable wrt `pmfMeasurableSpace Ω`. -/
theorem measurable_pmf_apply (Ω : Type*) (ω : Ω) :
    @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance (fun p : PMF Ω ↦ p ω) := by
  have h_eq : (fun p : PMF Ω ↦ p ω) = fun p : PMF Ω ↦ ENNReal.ofReal (p ω).toReal :=
    funext fun p ↦ (ENNReal.ofReal_toReal (p.apply_ne_top ω)).symm
  exact h_eq ▸ ENNReal.measurable_ofReal.comp (measurable_pmf_eval Ω ω)

private lemma measurable_pmf_tsum [Countable Ω] {f : Ω → PMF Ω → ℝ≥0∞}
    (hf : ∀ ω, @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance (f ω)) :
    @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance (fun p : PMF Ω ↦ ∑' ω : Ω, f ω p) := by
  let _ := pmfMeasurableSpace Ω
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s ↦ s.measurable_fun_sum fun ω _ ↦ hf ω

/-- `pmfMeasurableSpace Ω` equals the comap of the evaluation embedding `PMF Ω → Ω → ℝ`. -/
theorem pmfMeasurableSpace_eq_comap_evals (Ω : Type*) :
    pmfMeasurableSpace Ω =
      MeasurableSpace.comap (fun p : PMF Ω ↦ fun ω ↦ (p ω).toReal) inferInstance := by
  rw [pmfMeasurableSpace_def]
  change (⨆ ω : Ω, MeasurableSpace.comap (fun p : PMF Ω ↦ (p ω).toReal) inferInstance) =
    MeasurableSpace.comap (fun p : PMF Ω ↦ fun ω ↦ (p ω).toReal)
      (⨆ ω : Ω, MeasurableSpace.comap (fun f : Ω → ℝ ↦ f ω) inferInstance)
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun ω ↦ ?_
  rw [MeasurableSpace.comap_comp]
  rfl

/-- On a finite sample space, `pmfMeasurableSpace Ω` equals the pullback of the Borel
$\sigma$-algebra on `Ω → ℝ`. -/
theorem pmfMeasurableSpace_eq_comap_borel [Finite Ω] :
    pmfMeasurableSpace Ω =
      MeasurableSpace.comap (fun p : PMF Ω ↦ fun ω ↦ (p ω).toReal) (borel (Ω → ℝ)) := by
  rw [pmfMeasurableSpace_eq_comap_evals]
  exact congrArg _ BorelSpace.measurable_eq

/-- On a countable sample space, `pmfMeasurableSpace Ω` equals the pullback of the Giry monad
measurable structure along `@PMF.toMeasure Ω ⊤`. -/
theorem pmfMeasurableSpace_eq_comap_toMeasure [Countable Ω] :
    pmfMeasurableSpace Ω = MeasurableSpace.comap (@PMF.toMeasure Ω ⊤) inferInstance := by
  let _ : MeasurableSpace Ω := ⊤
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ω ↦ MeasurableSpace.comap_le_iff_le_map.2 ?_
    let m2 := MeasurableSpace.comap (@PMF.toMeasure Ω ⊤) inferInstance
    have h_toMeas : @Measurable (PMF Ω) (Measure Ω) m2 inferInstance (@PMF.toMeasure Ω ⊤) :=
      Measurable.of_comap_le le_rfl
    have h_coe : Measurable (fun μ : Measure Ω ↦ μ {ω}) := Measure.measurable_coe trivial
    have h_eq : (fun p : PMF Ω ↦ (p ω).toReal) =
        fun p : PMF Ω ↦ ((@PMF.toMeasure Ω ⊤ p) {ω}).toReal :=
      funext fun p ↦ by rw [@PMF.toMeasure_apply_singleton Ω ⊤ p ω trivial]
    exact h_eq ▸ @Measurable.comp (PMF Ω) ℝ≥0∞ ℝ m2 inferInstance inferInstance
      ENNReal.toReal _ ENNReal.measurable_toReal (h_coe.comp h_toMeas)
  · refine MeasurableSpace.comap_le_iff_le_map.2 ?_
    let _ := pmfMeasurableSpace Ω
    refine Measure.measurable_of_measurable_coe (@PMF.toMeasure Ω ⊤) fun s _ ↦ ?_
    have h_eq : (fun p : PMF Ω ↦ (@PMF.toMeasure Ω ⊤ p) s) =
        fun p : PMF Ω ↦ ∑' ω : Ω, s.indicator p ω :=
      funext fun p ↦ @PMF.toMeasure_apply Ω ⊤ p s trivial
    rw [h_eq]
    refine measurable_pmf_tsum fun ω ↦ ?_
    classical
    by_cases hω : ω ∈ s
    · simpa [Set.indicator_of_mem hω] using measurable_pmf_apply Ω ω
    · simp [Set.indicator_of_notMem hω]

/-- On a countable sample space, `@PMF.toMeasure Ω ⊤` is measurable wrt `pmfMeasurableSpace Ω`. -/
theorem measurable_pmf_toMeasure [Countable Ω] :
    @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance (@PMF.toMeasure Ω ⊤) :=
  Measurable.of_comap_le (le_of_eq pmfMeasurableSpace_eq_comap_toMeasure.symm)

/-- On a countable sample space, `p ↦ p.map X x` is measurable wrt `pmfMeasurableSpace Ω`. -/
theorem measurable_pmf_map_apply [Countable Ω] {E : Type*} (X : Ω → E) (x : E) :
    @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance (fun p : PMF Ω ↦ p.map X x) := by
  classical
  have h_eq : (fun p : PMF Ω ↦ p.map X x) =
      fun p : PMF Ω ↦ ∑' ω : Ω, if x = X ω then p ω else 0 := funext fun p ↦ p.map_apply X x
  rw [h_eq]
  refine measurable_pmf_tsum fun ω ↦ ?_
  by_cases hω : x = X ω
  · simpa [hω] using measurable_pmf_apply Ω ω
  · let _ := pmfMeasurableSpace Ω; simp [hω]

/-- On a countable sample space, `p ↦ (p.map X x).toReal` is measurable wrt
`pmfMeasurableSpace Ω`. -/
theorem measurable_pmf_map_eval [Countable Ω] {E : Type*} (X : Ω → E) (x : E) :
    @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance (fun p : PMF Ω ↦ (p.map X x).toReal) :=
  ENNReal.measurable_toReal.comp (measurable_pmf_map_apply X x)

/-- Totalized fiber-conditioned PMF returning `p.fiberCond X x hx` when `p.map X x ≠ 0` and
defaulting to `p` on zero-mass fibers. -/
noncomputable def fiberCondOrSelf (p : PMF Ω) {E : Type*} (X : Ω → E) (x : E) : PMF Ω :=
  if hx : p.map X x ≠ 0 then p.fiberCond X x hx else p

/-- Definitional unfolding of `fiberCondOrSelf`. -/
lemma fiberCondOrSelf_def (p : PMF Ω) {E : Type*} (X : Ω → E) (x : E) :
    fiberCondOrSelf p X x = if hx : p.map X x ≠ 0 then p.fiberCond X x hx else p := rfl

lemma fiberCondOrSelf_of_ne_zero {p : PMF Ω} {E : Type*} (X : Ω → E) (x : E)
    (hx : p.map X x ≠ 0) : fiberCondOrSelf p X x = p.fiberCond X x hx := dite_eq_left hx

@[simp] lemma fiberCondOrSelf_of_eq_zero {p : PMF Ω} {E : Type*} (X : Ω → E) (x : E)
    (hx : p.map X x = 0) : fiberCondOrSelf p X x = p := dite_eq_right (not_not.2 hx)

/-- Pointwise evaluation of `fiberCondOrSelf`. -/
lemma fiberCondOrSelf_apply (p : PMF Ω) {E : Type*} (X : Ω → E) (x : E) (ω : Ω) :
    fiberCondOrSelf p X x ω =
      if hx : p.map X x ≠ 0 then p.fiberCond X x hx ω else p ω := by
  rw [fiberCondOrSelf_def]; split_ifs <;> rfl

/-- On a countable sample space, `p ↦ fiberCondOrSelf p X x` is measurable wrt
`pmfMeasurableSpace Ω`. -/
theorem measurable_fiberCondOrSelf [Countable Ω] {E : Type*} (X : Ω → E) (x : E) :
    @Measurable _ _ (pmfMeasurableSpace Ω) (pmfMeasurableSpace Ω)
      (fun p : PMF Ω ↦ fiberCondOrSelf p X x) := by
  classical
  rw [pmfMeasurableSpace_def]
  refine @Measurable.of_le_map _ _ (pmfMeasurableSpace Ω) _ _ <| iSup_le fun ω ↦ ?_
  rw [MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.map_comp]
  change @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance
    (fun p : PMF Ω ↦ (fiberCondOrSelf p X x ω).toReal)
  have h_eq : (fun p : PMF Ω ↦ (fiberCondOrSelf p X x ω).toReal) =
      fun p : PMF Ω ↦ if (p.map X x).toReal = 0 then (p ω).toReal
        else (if X ω = x then (p ω).toReal / (p.map X x).toReal else 0) := by
    funext p
    by_cases hx : p.map X x = 0
    · simp [hx]
    · have hx_real : (p.map X x).toReal ≠ 0 :=
        (ENNReal.toReal_pos hx ((p.map X).apply_ne_top x)).ne'
      rw [fiberCondOrSelf_of_ne_zero X x hx, ite_eq_right hx_real, PMF.fiberCond_apply]
      by_cases hX : X ω = x
      · simp [hX, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
      · simp [hX]
  rw [h_eq]
  have h_set : @MeasurableSet (PMF Ω) (pmfMeasurableSpace Ω)
      {p : PMF Ω | (p.map X x).toReal = 0} :=
    (measurable_pmf_map_eval X x) (measurableSet_singleton (0 : ℝ))
  let _ := pmfMeasurableSpace Ω
  refine Measurable.ite h_set (measurable_pmf_eval Ω ω) ?_
  by_cases hX : X ω = x
  · simp only [hX, ↓reduceIte]; exact (measurable_pmf_eval Ω ω).div (measurable_pmf_map_eval X x)
  · simp [hX]

end MeasurablePMFSpace

section FiberConditioning

variable {Ω E₁ E₂ : Type*}

/-- Pushing `p.fiberCond X a ha` forward along `Y` gives
`p.map (fun ω ↦ (X ω, Y ω)) (a, b) / p.map X a`. -/
theorem fiberCond_map_apply (p : PMF Ω) (X : Ω → E₁) (Y : Ω → E₂) (a : E₁)
    (ha : p.map X a ≠ 0) (b : E₂) :
    (p.fiberCond X a ha).map Y b = p.map (fun ω ↦ (X ω, Y ω)) (a, b) / p.map X a := by
  classical
  rw [PMF.map_apply, PMF.map_apply, ENNReal.div_eq_inv_mul, mul_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun ω ↦ ?_
  rw [PMF.fiberCond_apply]
  by_cases hX : X ω = a <;> by_cases hY : Y ω = b
  · simp [hX, hY]
  · simp [hX, Ne.symm hY, Prod.ext_iff]
  · simp [hX, Ne.symm hX, Prod.ext_iff]
  · simp [hX, Ne.symm hX, Prod.ext_iff]

/-- `(p.fiberCond X a ha).map Y b ≠ 0` iff `p.map (fun ω ↦ (X ω, Y ω)) (a, b) ≠ 0`. -/
theorem fiberCond_map_ne_zero_iff (p : PMF Ω) (X : Ω → E₁) (Y : Ω → E₂) (a : E₁)
    (ha : p.map X a ≠ 0) (b : E₂) :
    (p.fiberCond X a ha).map Y b ≠ 0 ↔ p.map (fun ω ↦ (X ω, Y ω)) (a, b) ≠ 0 := by
  rw [fiberCond_map_apply p X Y a ha b, ENNReal.div_eq_inv_mul, ne_eq, mul_eq_zero,
    ENNReal.inv_eq_zero, or_iff_right ((p.map X).apply_ne_top a)]

/-- Double conditioning: `(p.fiberCond X a ha).fiberCond Y b hb` equals
`p.fiberCond (fun ω ↦ (X ω, Y ω)) (a, b) hab`. -/
theorem fiberCond_fiberCond (p : PMF Ω) (X : Ω → E₁) (Y : Ω → E₂) (a : E₁) (b : E₂)
    (ha : p.map X a ≠ 0) (hb : (p.fiberCond X a ha).map Y b ≠ 0)
    (hab : p.map (fun ω ↦ (X ω, Y ω)) (a, b) ≠ 0) :
    (p.fiberCond X a ha).fiberCond Y b hb = p.fiberCond (fun ω ↦ (X ω, Y ω)) (a, b) hab := by
  ext ω
  rw [PMF.fiberCond_apply, PMF.fiberCond_apply]
  by_cases hXY : X ω = a ∧ Y ω = b
  · have h1 : (Y ⁻¹' {b}).indicator (p.fiberCond X a ha) ω = p ω * (p.map X a)⁻¹ := by
      rw [Set.indicator_of_mem hXY.2, PMF.fiberCond_apply, Set.indicator_of_mem hXY.1]
    rw [h1, Set.indicator_of_mem (show ω ∈ (fun ω' ↦ (X ω', Y ω')) ⁻¹' {(a, b)} from
      by simp [hXY]), fiberCond_map_apply p X Y a ha b, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inr ((p.map (fun ω' ↦ (X ω', Y ω'))).apply_ne_top (a, b)))
        (Or.inl (ENNReal.inv_ne_top.2 ha)), inv_inv, mul_assoc, ← mul_assoc (p.map X a)⁻¹,
      ENNReal.inv_mul_cancel ha ((p.map X).apply_ne_top a), one_mul]
  · have h_lhs : (Y ⁻¹' {b}).indicator (p.fiberCond X a ha) ω = 0 := by
      by_cases hY : Y ω = b
      · have hX : X ω ≠ a := fun h ↦ hXY ⟨h, hY⟩
        rw [Set.indicator_of_mem hY, PMF.fiberCond_apply, Set.indicator_of_notMem hX, zero_mul]
      · exact Set.indicator_of_notMem hY _
    rw [h_lhs, Set.indicator_of_notMem (by simp [Prod.ext_iff, hXY]) _, zero_mul, zero_mul]

/-- Conditioning on a constant function leaves `p` unchanged. -/
theorem fiberCond_const (p : PMF Ω) {E : Type*} (c : E) (hc : p.map (fun _ : Ω ↦ c) c ≠ 0) :
    p.fiberCond (fun _ : Ω ↦ c) c hc = p := by
  ext ω
  rw [PMF.fiberCond_apply, Set.indicator_of_mem (by simp),
    show (fun _ : Ω ↦ c) = Function.const Ω c from rfl, PMF.map_const, PMF.pure_apply_self,
    inv_one, mul_one]

end FiberConditioning

section RVClassMonoid

/-- Equivalence class of finite-valued random variables on `Ω`, represented by its kernel
equivalence relation `rel : Setoid Ω` with finite quotient. -/
@[ext] structure RVClass (Ω : Type*) where
  /-- Kernel equivalence relation induced by a random variable. -/
  rel : Setoid Ω
  /-- Finiteness of the set of equivalence classes. -/
  finite_quot : Finite (Quotient rel)

/-- Canonical quotient projection representing an equivalence class `x : RVClass Ω`. -/
def RVClass.proj {Ω : Type*} (x : RVClass Ω) : Ω → Quotient x.rel := Quotient.mk x.rel

/-- Definitional unfolding of `RVClass.proj`. -/
lemma RVClass.proj_def {Ω : Type*} (x : RVClass Ω) : x.proj = Quotient.mk x.rel := rfl

/-- Canonical `Fintype` instance on `Quotient x.rel` from `x.finite_quot`. -/
@[instance_reducible]
noncomputable def RVClass.fintypeQuot {Ω : Type*} (x : RVClass Ω) : Fintype (Quotient x.rel) :=
  @Fintype.ofFinite _ x.finite_quot

/-- Commutative monoid structure on `RVClass Ω` (`pro:monoid_of_rvs`) with `(x * y).rel =
x.rel ⊓ y.rel` and neutral element `(1 : RVClass Ω).rel = ⊤`. -/
instance instCommMonoidRVClass {Ω : Type*} : CommMonoid (RVClass Ω) where
  mul x y :=
    { rel := x.rel ⊓ y.rel
      finite_quot := by
        let f : Quotient (x.rel ⊓ y.rel) → Quotient x.rel × Quotient y.rel :=
          Quotient.lift (fun ω ↦ (Quotient.mk x.rel ω, Quotient.mk y.rel ω)) fun _ _ h ↦
            Prod.ext (Quotient.sound h.1) (Quotient.sound h.2)
        have hf : Function.Injective f := Quotient.ind₂ fun _ _ h ↦ Quotient.sound
          ⟨Quotient.exact (congrArg Prod.fst h), Quotient.exact (congrArg Prod.snd h)⟩
        have _ := x.finite_quot
        have _ := y.finite_quot
        exact Finite.of_injective f hf }
  mul_assoc x y z := RVClass.ext (inf_assoc x.rel y.rel z.rel)
  one :=
    { rel := ⊤
      finite_quot := by
        have _ : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
          ⟨Quotient.ind₂ fun _ _ ↦ Quotient.sound trivial⟩
        exact Finite.of_subsingleton }
  one_mul x := RVClass.ext (top_inf_eq x.rel)
  mul_one x := RVClass.ext (inf_top_eq x.rel)
  mul_comm x y := RVClass.ext (inf_comm x.rel y.rel)

@[simp] lemma rvClass_rel_one (Ω : Type*) : (1 : RVClass Ω).rel = ⊤ := rfl

@[simp] lemma rvClass_rel_mul {Ω : Type*} (x y : RVClass Ω) :
    (x * y).rel = x.rel ⊓ y.rel := rfl

/-- Definitional unfolding of `1 : RVClass Ω`. -/
lemma rvClass_one_def (Ω : Type*) : (1 : RVClass Ω).rel = ⊤ := rfl

/-- Definitional unfolding of `x * y` on `RVClass Ω`. -/
lemma rvClass_mul_def {Ω : Type*} (x y : RVClass Ω) : (x * y).rel = x.rel ⊓ y.rel := rfl

/-- Every element of `RVClass Ω` is idempotent. -/
theorem isIdempotentElem_rvClass {Ω : Type*} (x : RVClass Ω) : IsIdempotentElem x :=
  RVClass.ext (inf_idem x.rel)

@[simp] theorem rvClass_mul_self {Ω : Type*} (x : RVClass Ω) : x * x = x :=
  isIdempotentElem_rvClass x

/-- Information refinement order `x ≼ y` (`x * y = y`) on `RVClass Ω`. -/
def rvLE {Ω : Type*} (x y : RVClass Ω) : Prop := x * y = y

/-- Definitional unfolding of `rvLE`. -/
lemma rvLE_def {Ω : Type*} (x y : RVClass Ω) : rvLE x y ↔ x * y = y := Iff.rfl

@[simp] theorem rvLE_iff_rel_le {Ω : Type*} {x y : RVClass Ω} :
    rvLE x y ↔ y.rel ≤ x.rel := by
  rw [rvLE_def, RVClass.ext_iff, rvClass_rel_mul, inf_eq_right]

theorem rvLE_refl {Ω : Type*} (x : RVClass Ω) : rvLE x x := by simp

theorem rvLE_trans {Ω : Type*} {x y z : RVClass Ω} (hxy : rvLE x y) (hyz : rvLE y z) :
    rvLE x z := rvLE_iff_rel_le.2 ((rvLE_iff_rel_le.1 hyz).trans (rvLE_iff_rel_le.1 hxy))

theorem rvLE_antisymm {Ω : Type*} {x y : RVClass Ω} (hxy : rvLE x y) (hyx : rvLE y x) :
    x = y := RVClass.ext (le_antisymm (rvLE_iff_rel_le.1 hyx) (rvLE_iff_rel_le.1 hxy))

theorem one_rvLE {Ω : Type*} (x : RVClass Ω) : rvLE 1 x := by simp

theorem rvLE_mul_left {Ω : Type*} (x y : RVClass Ω) : rvLE x (x * y) := by simp

theorem rvLE_mul_right {Ω : Type*} (x y : RVClass Ω) : rvLE y (x * y) := by simp

/-- Equivalence class of a finite-valued random variable `X : Ω → E`. -/
def RVClass.ofFun {Ω E : Type*} [Finite E] (X : Ω → E) : RVClass Ω where
  rel := Setoid.ker X
  finite_quot := by
    let f : Quotient (Setoid.ker X) → E := Quotient.lift X fun _ _ h ↦ h
    exact Finite.of_injective f (Quotient.ind₂ fun _ _ h ↦ Quotient.sound h)

@[simp] lemma RVClass.ofFun_rel {Ω E : Type*} [Finite E] (X : Ω → E) :
    (RVClass.ofFun X).rel = Setoid.ker X := rfl

/-- Definitional unfolding of `RVClass.ofFun X`. -/
lemma RVClass.ofFun_def {Ω E : Type*} [Finite E] (X : Ω → E) :
    (RVClass.ofFun X).rel = Setoid.ker X := rfl

@[simp] theorem RVClass.ofFun_proj {Ω : Type*} (x : RVClass Ω) :
    @RVClass.ofFun Ω (Quotient x.rel) x.finite_quot x.proj = x := by
  ext a b; exact Quotient.eq

/-- Equivalence class of `ω ↦ (X ω, Y ω)` is `ofFun X * ofFun Y`. -/
theorem ofFun_prodMk {Ω E F : Type*} [Finite E] [Finite F] (X : Ω → E) (Y : Ω → F) :
    RVClass.ofFun (fun ω ↦ (X ω, Y ω)) = RVClass.ofFun X * RVClass.ofFun Y := by
  ext a b; exact Prod.ext_iff

/-- A constant random variable represents the monoid identity `1 : RVClass Ω`. -/
theorem ofFun_const {Ω E : Type*} [Finite E] (c : E) :
    RVClass.ofFun (fun _ : Ω ↦ c) = 1 := by
  ext a b; exact iff_true_intro rfl

/-- On a nonempty sample space, `X` is a deterministic function of `Y` iff
`RVClass.ofFun X * RVClass.ofFun Y = RVClass.ofFun Y`. -/
theorem ofFun_factorsThrough_iff {Ω E F : Type*} [Nonempty Ω] [Finite E] [Finite F]
    {X : Ω → E} {Y : Ω → F} :
    (∃ f : F → E, X = f ∘ Y) ↔ RVClass.ofFun X * RVClass.ofFun Y = RVClass.ofFun Y := by
  rw [← rvLE_def, rvLE_iff_rel_le, RVClass.ofFun_rel, RVClass.ofFun_rel]
  constructor
  · rintro ⟨f, rfl⟩ a b hab; exact congrArg f hab
  · intro h
    classical
    obtain ⟨ω₀⟩ := ‹Nonempty Ω›
    refine ⟨fun y ↦ if hy : ∃ ω, Y ω = y then X hy.choose else X ω₀, funext fun ω ↦ ?_⟩
    have hex : ∃ ω', Y ω' = Y ω := ⟨ω, rfl⟩
    simp only [Function.comp_apply, dite_eq_left hex]
    exact h (show (Setoid.ker Y) ω hex.choose from hex.choose_spec.symm)

/-- On a nonempty sample space, `RVClass.ofFun X = RVClass.ofFun Y` iff `X` and `Y` factor
through each other. -/
theorem ofFun_eq_iff {Ω E F : Type*} [Nonempty Ω] [Finite E] [Finite F]
    {X : Ω → E} {Y : Ω → F} :
    ((∃ f : F → E, X = f ∘ Y) ∧ (∃ g : E → F, Y = g ∘ X)) ↔
      RVClass.ofFun X = RVClass.ofFun Y := by
  rw [ofFun_factorsThrough_iff, ofFun_factorsThrough_iff]
  constructor
  · rintro ⟨h1, h2⟩
    calc RVClass.ofFun X = RVClass.ofFun Y * RVClass.ofFun X := h2.symm
      _ = RVClass.ofFun X * RVClass.ofFun Y := mul_comm _ _
      _ = RVClass.ofFun Y := h1
  · intro h; rw [h]; exact ⟨rvClass_mul_self _, rvClass_mul_self _⟩

section
universe u
/-- Every equivalence class in `RVClass Ω` is represented by a random variable into a finite
type. -/
theorem exists_of_rvClass {Ω : Type u} (x : RVClass Ω) :
    ∃ (E : Type u) (_ : Fintype E) (X : Ω → E),
      @RVClass.ofFun Ω E inferInstance X = x := by
  let _ := x.fintypeQuot
  exact ⟨Quotient x.rel, x.fintypeQuot, x.proj, RVClass.ofFun_proj x⟩
end

end RVClassMonoid

section MeasurablePMFFunGroup

/-- Abelian group of measurable real-valued functions on `PMF Ω` wrt `pmfMeasurableSpace Ω`. -/
@[ext] structure MeasurablePMFFun (Ω : Type*) where
  /-- Underlying function `PMF Ω → ℝ`. -/
  toFun : PMF Ω → ℝ
  /-- Measurability with respect to `pmfMeasurableSpace Ω`. -/
  measurable_toFun : @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance toFun

instance {Ω : Type*} : CoeFun (MeasurablePMFFun Ω) (fun _ ↦ PMF Ω → ℝ) :=
  ⟨MeasurablePMFFun.toFun⟩

@[simp] lemma measurablePMFFun_coe_mk {Ω : Type*} (f : PMF Ω → ℝ)
    (hf : @Measurable _ _ (pmfMeasurableSpace Ω) inferInstance f) (p : PMF Ω) :
    (MeasurablePMFFun.mk f hf) p = f p := rfl

/-- Pointwise abelian group structure on `MeasurablePMFFun Ω`. -/
instance {Ω : Type*} : AddCommGroup (MeasurablePMFFun Ω) where
  add F G := ⟨fun p ↦ F p + G p, F.measurable_toFun.add G.measurable_toFun⟩
  add_assoc F G H := by ext p; exact add_assoc (F p) (G p) (H p)
  zero := ⟨fun _ ↦ 0, measurable_const⟩
  zero_add F := by ext p; exact zero_add (F p)
  add_zero F := by ext p; exact add_zero (F p)
  nsmul n F := ⟨fun p ↦ (n : ℝ) * F p, F.measurable_toFun.const_mul (n : ℝ)⟩
  nsmul_zero F := by ext p; change ((0 : ℕ) : ℝ) * F p = 0; simp
  nsmul_succ n F := by ext p; change ((n + 1 : ℕ) : ℝ) * F p = (n : ℝ) * F p + F p; push_cast; ring
  neg F := ⟨fun p ↦ -(F p), F.measurable_toFun.neg⟩
  sub F G := ⟨fun p ↦ F p - G p, F.measurable_toFun.sub G.measurable_toFun⟩
  sub_eq_add_neg F G := by ext p; exact sub_eq_add_neg (F p) (G p)
  zsmul k F := ⟨fun p ↦ (k : ℝ) * F p, F.measurable_toFun.const_mul (k : ℝ)⟩
  zsmul_zero' F := by ext p; change ((0 : ℤ) : ℝ) * F p = 0; simp
  zsmul_succ' n F := by
    ext p; change ((Int.ofNat n.succ : ℤ) : ℝ) * F p = ((n : ℕ) : ℝ) * F p + F p
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n F := by
    ext p; change ((Int.negSucc n : ℤ) : ℝ) * F p = -(((n + 1 : ℕ) : ℝ) * F p); push_cast; ring
  neg_add_cancel F := by ext p; exact neg_add_cancel (F p)
  add_comm F G := by ext p; exact add_comm (F p) (G p)

@[simp] lemma zero_apply {Ω : Type*} (p : PMF Ω) : (0 : MeasurablePMFFun Ω) p = 0 := rfl

@[simp] lemma add_apply {Ω : Type*} (F G : MeasurablePMFFun Ω) (p : PMF Ω) :
    (F + G) p = F p + G p := rfl

@[simp] lemma neg_apply {Ω : Type*} (F : MeasurablePMFFun Ω) (p : PMF Ω) :
    (-F) p = -(F p) := rfl

@[simp] lemma sub_apply {Ω : Type*} (F G : MeasurablePMFFun Ω) (p : PMF Ω) :
    (F - G) p = F p - G p := rfl

@[simp] lemma sum_apply {Ω ι : Type*} (s : Finset ι) (F : ι → MeasurablePMFFun Ω) (p : PMF Ω) :
    (∑ i ∈ s, F i) p = ∑ i ∈ s, F i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

end MeasurablePMFFunGroup

section ShannonEntropy

/-- Shannon entropy $I(X; p) = H_{\mathbb{R}}(p_X)$ of a finite-valued random variable
`X : Ω → E` with respect to `p : PMF Ω`. -/
noncomputable def rvShannonEntropy {Ω E : Type*} [Fintype E] (X : Ω → E) (p : PMF Ω) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (p.map X)

/-- Definitional unfolding of `rvShannonEntropy`. -/
lemma rvShannonEntropy_def {Ω E : Type*} [Fintype E] (X : Ω → E) (p : PMF Ω) :
    rvShannonEntropy X p = InformationTheory.pmfShannonEntropyReal (p.map X) := rfl

/-- Shannon entropy of a finite-valued random variable is nonnegative. -/
theorem rvShannonEntropy_nonneg {Ω E : Type*} [Fintype E] (X : Ω → E) (p : PMF Ω) :
    0 ≤ rvShannonEntropy X p := InformationTheory.pmfShannonEntropyReal_nonneg (p.map X)

/-- Shannon entropy of a constant random variable vanishes. -/
@[simp] theorem rvShannonEntropy_const {Ω E : Type*} [Fintype E] (c : E) (p : PMF Ω) :
    rvShannonEntropy (fun _ : Ω ↦ c) p = 0 := by
  rw [rvShannonEntropy_def, show (fun _ : Ω ↦ c) = Function.const Ω c from rfl, PMF.map_const,
    InformationTheory.pmfShannonEntropyReal_pure]

private lemma rvShannonEntropy_eq_proj {Ω E : Type*} [Fintype E] (X : Ω → E) (p : PMF Ω)
    [Fintype (Quotient (RVClass.ofFun X).rel)] :
    rvShannonEntropy X p = rvShannonEntropy (RVClass.ofFun X).proj p := by
  let liftFun : Quotient (RVClass.ofFun X).rel → E := Quotient.lift X fun _ _ h ↦ h
  have hlift_inj : Function.Injective liftFun := Quotient.ind₂ fun _ _ h ↦ Quotient.sound h
  have hmap : p.map X = (p.map (RVClass.ofFun X).proj).map liftFun := by rw [PMF.map_comp]; rfl
  rw [rvShannonEntropy_def, rvShannonEntropy_def, hmap,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ hlift_inj]

/-- Shannon entropy depends only on the equivalence class `RVClass.ofFun X`. -/
theorem rvShannonEntropy_congr {Ω E F : Type*} [Fintype E] [Fintype F]
    {X : Ω → E} {Y : Ω → F} (h : RVClass.ofFun X = RVClass.ofFun Y) (p : PMF Ω) :
    rvShannonEntropy X p = rvShannonEntropy Y p := by
  have hrel : (RVClass.ofFun X).rel = (RVClass.ofFun Y).rel := congrArg RVClass.rel h
  let _ := (RVClass.ofFun X).fintypeQuot
  let _ := (RVClass.ofFun Y).fintypeQuot
  let e : Quotient (RVClass.ofFun X).rel ≃ Quotient (RVClass.ofFun Y).rel :=
    Quotient.congr (Equiv.refl Ω) fun _ _ ↦ by rw [hrel]; exact Iff.rfl
  have hmap : (p.map (RVClass.ofFun X).proj).map e = p.map (RVClass.ofFun Y).proj := by
    rw [PMF.map_comp]; rfl
  rw [rvShannonEntropy_eq_proj X p, rvShannonEntropy_eq_proj Y p, rvShannonEntropy_def,
    rvShannonEntropy_def, ← hmap,
    InformationTheory.pmfShannonEntropyReal_map_of_injective _ e.injective]

/-- Bridge to `InformationTheory.shannonEntropyRVReal`: for measurable `X : Ω → E` into a finite
measurable singleton space `E`, `rvShannonEntropy X p = shannonEntropyRVReal X p.toMeasure`. -/
theorem rvShannonEntropy_eq_shannonEntropyRVReal {Ω E : Type*} [MeasurableSpace Ω]
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {X : Ω → E} (hX : Measurable X) (p : PMF Ω) :
    rvShannonEntropy X p = InformationTheory.shannonEntropyRVReal X p.toMeasure := by
  rw [rvShannonEntropy_def, InformationTheory.shannonEntropyRVReal_def,
    PMF.toMeasure_map X p hX, InformationTheory.shannonEntropyReal_toMeasure]

/-- Shannon entropy function $I(x) \in \mathrm{Meas}(\Delta(\Omega), \mathbb{R})$ of an
equivalence class `x : RVClass Ω`. -/
noncomputable def shannonEntropyFun {Ω : Type*} [Countable Ω] (x : RVClass Ω) :
    MeasurablePMFFun Ω where
  toFun p := let _ := x.fintypeQuot; rvShannonEntropy x.proj p
  measurable_toFun := by
    let _ := x.fintypeQuot
    simp_rw [rvShannonEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
    exact Finset.measurable_sum _ fun y _ ↦
      Real.continuous_negMulLog.measurable.comp (measurable_pmf_map_eval x.proj y)

/-- Definitional unfolding of `shannonEntropyFun`. -/
lemma shannonEntropyFun_def {Ω : Type*} [Countable Ω] (x : RVClass Ω) (p : PMF Ω) :
    shannonEntropyFun x p = let _ := x.fintypeQuot; rvShannonEntropy x.proj p := rfl

@[simp] lemma shannonEntropyFun_apply {Ω : Type*} [Countable Ω] (x : RVClass Ω) (p : PMF Ω) :
    shannonEntropyFun x p = let _ := x.fintypeQuot; rvShannonEntropy x.proj p := rfl

/-- Evaluating `shannonEntropyFun (RVClass.ofFun X)` at `p` equals `rvShannonEntropy X p`. -/
theorem shannonEntropyFun_ofFun {Ω E : Type*} [Countable Ω] [Fintype E]
    (X : Ω → E) (p : PMF Ω) :
    shannonEntropyFun (RVClass.ofFun X) p = rvShannonEntropy X p := by
  rw [shannonEntropyFun_apply]
  let _ := (RVClass.ofFun X).fintypeQuot
  exact (rvShannonEntropy_eq_proj X p).symm

/-- `shannonEntropyFun x` is nonnegative everywhere. -/
theorem shannonEntropyFun_nonneg {Ω : Type*} [Countable Ω] (x : RVClass Ω) (p : PMF Ω) :
    0 ≤ shannonEntropyFun x p := by
  let _ := x.fintypeQuot; exact rvShannonEntropy_nonneg x.proj p

/-- Shannon entropy of the monoid identity `1 : RVClass Ω` is `0`. -/
@[simp] theorem shannonEntropyFun_one {Ω : Type*} [Countable Ω] :
    (shannonEntropyFun (1 : RVClass Ω)) = 0 := by
  ext p; rw [← ofFun_const (Ω := Ω) (), shannonEntropyFun_ofFun, rvShannonEntropy_const, zero_apply]

end ShannonEntropy

section AveragedConditioning

private lemma rvAveragedCond_sum_eq_proj {Ω E : Type*} [Fintype E]
    (X : Ω → E) (F : MeasurablePMFFun Ω) (p : PMF Ω)
    [Fintype (Quotient (RVClass.ofFun X).rel)] :
    (∑ y : Quotient (RVClass.ofFun X).rel,
      if hy : p.map (RVClass.ofFun X).proj y ≠ 0 then
        (p.map (RVClass.ofFun X).proj y).toReal * F (p.fiberCond (RVClass.ofFun X).proj y hy)
      else 0) =
    (∑ y : E,
      if hy : p.map X y ≠ 0 then (p.map X y).toReal * F (p.fiberCond X y hy) else 0) := by
  classical
  let r := RVClass.ofFun X
  let liftFun : Quotient r.rel → E := Quotient.lift X fun _ _ h ↦ h
  have hlift_inj : Function.Injective liftFun := Quotient.ind₂ fun _ _ h ↦ Quotient.sound h
  have hmap_lift : ∀ q : Quotient r.rel, p.map X (liftFun q) = p.map r.proj q := fun q ↦ by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    have heq : (liftFun q = X ω) = (q = r.proj ω) := propext (by
      change (liftFun q = liftFun (r.proj ω)) ↔ q = r.proj ω; exact hlift_inj.eq_iff)
    simp [heq]
  have hfib_lift : ∀ (q : Quotient r.rel) (hq : p.map r.proj q ≠ 0)
      (hx : p.map X (liftFun q) ≠ 0),
      p.fiberCond X (liftFun q) hx = p.fiberCond r.proj q hq := fun q hq hx ↦ by
    ext ω
    rw [PMF.fiberCond_apply, PMF.fiberCond_apply, hmap_lift q]
    have hpre : X ⁻¹' {liftFun q} = r.proj ⁻¹' {q} := by
      ext ω'; change liftFun (r.proj ω') = liftFun q ↔ r.proj ω' = q; exact hlift_inj.eq_iff
    rw [hpre]
  have hzero_off : ∀ y : E, y ∉ Set.range liftFun → p.map X y = 0 := fun y hy ↦ by
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.2 fun ω ↦ ?_
    have hne : y ≠ X ω := fun h ↦ hy ⟨r.proj ω, h.symm⟩
    simp [hne]
  symm
  calc
    (∑ y : E, if hy : p.map X y ≠ 0 then (p.map X y).toReal * F (p.fiberCond X y hy) else 0)
      = ∑ y ∈ Finset.image liftFun Finset.univ,
          if hy : p.map X y ≠ 0 then (p.map X y).toReal * F (p.fiberCond X y hy) else 0 := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy_not ↦ ?_).symm
        have hy_range : y ∉ Set.range liftFun := by
          rintro ⟨q, rfl⟩; exact hy_not (Finset.mem_image_of_mem _ (Finset.mem_univ q))
        simp [hzero_off y hy_range]
    _ = ∑ q : Quotient r.rel,
          if hy : p.map X (liftFun q) ≠ 0 then
            (p.map X (liftFun q)).toReal * F (p.fiberCond X (liftFun q) hy)
          else 0 := Finset.sum_image fun _ _ _ _ hab ↦ hlift_inj hab
    _ = ∑ q : Quotient r.rel,
          if hq : p.map r.proj q ≠ 0 then
            (p.map r.proj q).toReal * F (p.fiberCond r.proj q hq)
          else 0 := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        by_cases hq : p.map r.proj q = 0
        · have hx : p.map X (liftFun q) = 0 := (hmap_lift q).trans hq; simp [hq, hx]
        · have hx : p.map X (liftFun q) ≠ 0 := by rwa [hmap_lift q]
          rw [dite_eq_left hx, dite_eq_left hq, hmap_lift q, hfib_lift q hq hx]

/-- Averaged conditioning $(x . F)(p) = \sum_{y} p_x(y)\, F(p|_{x = y})$ of a measurable
functional `F : MeasurablePMFFun Ω` by an equivalence class `x : RVClass Ω`. -/
noncomputable def rvAveragedCond {Ω : Type*} [Countable Ω]
    (x : RVClass Ω) (F : MeasurablePMFFun Ω) : MeasurablePMFFun Ω where
  toFun p :=
    let _ := x.fintypeQuot
    ∑ y : Quotient x.rel,
      if hy : p.map x.proj y ≠ 0 then (p.map x.proj y).toReal * F (p.fiberCond x.proj y hy) else 0
  measurable_toFun := by
    let _ := x.fintypeQuot
    have h_eq : (fun p : PMF Ω ↦ ∑ y : Quotient x.rel,
        if hy : p.map x.proj y ≠ 0 then
          (p.map x.proj y).toReal * F (p.fiberCond x.proj y hy) else 0) =
        fun p : PMF Ω ↦ ∑ y : Quotient x.rel,
          (p.map x.proj y).toReal * F (fiberCondOrSelf p x.proj y) := by
      funext p
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : p.map x.proj y = 0
      · rw [dite_eq_right (not_not.2 hy), hy, ENNReal.toReal_zero, zero_mul]
      · rw [dite_eq_left hy, fiberCondOrSelf_of_ne_zero x.proj y hy]
    rw [h_eq]
    exact Finset.measurable_sum _ fun y _ ↦ (measurable_pmf_map_eval x.proj y).mul
      (F.measurable_toFun.comp (measurable_fiberCondOrSelf x.proj y))

/-- Definitional unfolding of `rvAveragedCond`. -/
lemma rvAveragedCond_def {Ω : Type*} [Countable Ω]
    (x : RVClass Ω) (F : MeasurablePMFFun Ω) (p : PMF Ω) :
    rvAveragedCond x F p =
      let _ := x.fintypeQuot
      ∑ y : Quotient x.rel, if hy : p.map x.proj y ≠ 0 then
        (p.map x.proj y).toReal * F (p.fiberCond x.proj y hy) else 0 := rfl

@[simp] lemma rvAveragedCond_apply {Ω : Type*} [Countable Ω]
    (x : RVClass Ω) (F : MeasurablePMFFun Ω) (p : PMF Ω) :
    rvAveragedCond x F p =
      let _ := x.fintypeQuot
      ∑ y : Quotient x.rel, if hy : p.map x.proj y ≠ 0 then
        (p.map x.proj y).toReal * F (p.fiberCond x.proj y hy) else 0 := rfl

/-- Totalized-fiber form of `rvAveragedCond` using `fiberCondOrSelf`. -/
lemma rvAveragedCond_eq_sum_fiberCondOrSelf {Ω : Type*} [Countable Ω]
    (x : RVClass Ω) (F : MeasurablePMFFun Ω) (p : PMF Ω) :
    rvAveragedCond x F p =
      let _ := x.fintypeQuot
      ∑ y : Quotient x.rel, (p.map x.proj y).toReal * F (fiberCondOrSelf p x.proj y) := by
  let _ := x.fintypeQuot
  rw [rvAveragedCond_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : p.map x.proj y = 0
  · rw [dite_eq_right (not_not.2 hy), hy, ENNReal.toReal_zero, zero_mul]
  · rw [dite_eq_left hy, fiberCondOrSelf_of_ne_zero x.proj y hy]

/-- Representative independence: evaluating `rvAveragedCond (RVClass.ofFun X) F p` sums over any
finite codomain `E` of `X : Ω → E`. -/
theorem rvAveragedCond_ofFun {Ω E : Type*} [Countable Ω] [Fintype E]
    (X : Ω → E) (F : MeasurablePMFFun Ω) (p : PMF Ω) :
    rvAveragedCond (RVClass.ofFun X) F p =
      ∑ y : E, if hy : p.map X y ≠ 0 then (p.map X y).toReal * F (p.fiberCond X y hy) else 0 := by
  rw [rvAveragedCond_apply]
  let _ := (RVClass.ofFun X).fintypeQuot
  exact rvAveragedCond_sum_eq_proj X F p

private lemma map_prod_fst_eq_zero_of_eq_zero {Ω E₁ E₂ : Type*}
    (p : PMF Ω) (X : Ω → E₁) (Y : Ω → E₂) {a : E₁} (ha : p.map X a = 0) (b : E₂) :
    p.map (fun ω ↦ (X ω, Y ω)) (a, b) = 0 := by
  classical
  rw [PMF.map_apply] at ha ⊢
  rw [tsum_eq_zero_iff] at ha
  refine tsum_eq_zero_iff.2 fun ω ↦ ?_
  have hω := ha ω
  by_cases hX : a = X ω
  · simp [hX] at hω; simp [hω]
  · have hne : (a, b) ≠ (X ω, Y ω) := fun h ↦ hX (congrArg Prod.fst h); simp [hne]

/-- Distributive monoid action of `RVClass Ω` on `MeasurablePMFFun Ω` by averaged conditioning
(Proposition `pro:monoid_action`). -/
noncomputable instance {Ω : Type*} [Countable Ω] :
    DistribMulAction (RVClass Ω) (MeasurablePMFFun Ω) where
  smul := rvAveragedCond
  one_smul F := by
    ext p
    change rvAveragedCond 1 F p = F p
    rw [← ofFun_const (Ω := Ω) (), rvAveragedCond_ofFun, Fintype.sum_unique]
    have hc : p.map (fun _ : Ω ↦ ()) () ≠ 0 := by
      rw [show (fun _ : Ω ↦ ()) = Function.const Ω () from rfl, PMF.map_const,
        PMF.pure_apply_self]
      exact one_ne_zero
    rw [dite_eq_left hc, fiberCond_const,
      show (fun _ : Ω ↦ ()) = Function.const Ω () from rfl, PMF.map_const,
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  mul_smul x y F := by
    ext p
    change rvAveragedCond (x * y) F p = rvAveragedCond x (rvAveragedCond y F) p
    let _ := x.fintypeQuot
    let _ := y.fintypeQuot
    have hxy : x * y = RVClass.ofFun (fun ω ↦ (x.proj ω, y.proj ω)) := by
      rw [ofFun_prodMk, RVClass.ofFun_proj, RVClass.ofFun_proj]
    rw [hxy, rvAveragedCond_ofFun, Fintype.sum_prod_type, rvAveragedCond_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : p.map x.proj a = 0
    · rw [dite_eq_right (not_not.2 ha)]
      exact Finset.sum_eq_zero fun b _ ↦
        dite_eq_right (not_not.2 (map_prod_fst_eq_zero_of_eq_zero p x.proj y.proj ha b))
    · rw [dite_eq_left ha, rvAveragedCond_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hab : p.map (fun ω ↦ (x.proj ω, y.proj ω)) (a, b) = 0
      · have hb : (p.fiberCond x.proj a ha).map y.proj b = 0 :=
          not_not.1 ((fiberCond_map_ne_zero_iff p x.proj y.proj a ha b).not.2 (not_not.2 hab))
        simp [hab, hb]
      · have hb : (p.fiberCond x.proj a ha).map y.proj b ≠ 0 :=
          (fiberCond_map_ne_zero_iff p x.proj y.proj a ha b).2 hab
        rw [dite_eq_left hab, dite_eq_left hb,
          fiberCond_fiberCond p x.proj y.proj a b ha hb hab,
          fiberCond_map_apply p x.proj y.proj a ha b, ENNReal.div_eq_inv_mul,
          ENNReal.toReal_mul, ENNReal.toReal_inv]
        have ha_pos : (p.map x.proj a).toReal ≠ 0 :=
          (ENNReal.toReal_pos ha ((p.map x.proj).apply_ne_top a)).ne'
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ha_pos, one_mul]
  smul_zero x := by
    ext p
    change rvAveragedCond x 0 p = (0 : MeasurablePMFFun Ω) p
    let _ := x.fintypeQuot
    rw [rvAveragedCond_apply, zero_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : p.map x.proj y = 0
    · rw [dite_eq_right (not_not.2 hy)]
    · rw [dite_eq_left hy, zero_apply, mul_zero]
  smul_add x F G := by
    ext p
    change rvAveragedCond x (F + G) p = (rvAveragedCond x F + rvAveragedCond x G) p
    let _ := x.fintypeQuot
    rw [add_apply, rvAveragedCond_apply, rvAveragedCond_apply, rvAveragedCond_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : p.map x.proj y = 0
    · simp [hy]
    · rw [dite_eq_left hy, dite_eq_left hy, dite_eq_left hy, add_apply, mul_add]

@[simp] lemma smul_apply {Ω : Type*} [Countable Ω]
    (x : RVClass Ω) (F : MeasurablePMFFun Ω) (p : PMF Ω) :
    (x • F) p = rvAveragedCond x F p := rfl

/-- Evaluating `(RVClass.ofFun X • F) p` using a representative `X : Ω → E`. -/
theorem smul_ofFun_apply {Ω E : Type*} [Countable Ω] [Fintype E]
    (X : Ω → E) (F : MeasurablePMFFun Ω) (p : PMF Ω) :
    (RVClass.ofFun X • F) p =
      ∑ y : E, if hy : p.map X y ≠ 0 then (p.map X y).toReal * F (p.fiberCond X y hy) else 0 :=
  rvAveragedCond_ofFun X F p

end AveragedConditioning

section ChainRuleAndInteractionInfo

private lemma map_prod_fiberCond_fst {Ω E₁ E₂ : Type*} (p : PMF Ω) (X : Ω → E₁) (Y : Ω → E₂)
    (a : E₁) (ha : p.map X a ≠ 0)
    (ha' : ((p.map fun ω ↦ (X ω, Y ω)).map Prod.fst) a ≠ 0) :
    (p.map fun ω ↦ (X ω, Y ω)).fiberCond Prod.fst a ha' =
      ((p.fiberCond X a ha).map Y).map (fun b ↦ (a, b)) := by
  classical
  have hfst : (p.map fun ω ↦ (X ω, Y ω)).map Prod.fst = p.map X := by rw [PMF.map_comp]; rfl
  ext ⟨a', b⟩
  rw [PMF.fiberCond_apply, hfst]
  nth_rw 2 [PMF.map_apply]
  by_cases haa : a' = a
  · subst haa
    rw [Set.indicator_of_mem rfl,
      tsum_eq_single b fun b' hb' ↦ by simp [Ne.symm hb'],
      ite_eq_left rfl, fiberCond_map_apply p X Y a' ha b, ENNReal.div_eq_inv_mul,
      mul_comm (p.map X a')⁻¹]
  · rw [Set.indicator_of_notMem (by simp [haa]), zero_mul]
    symm
    exact tsum_eq_zero_iff.2 fun b' ↦ by
      have hne : (a', b) ≠ (a, b') := fun h ↦ haa (congrArg Prod.fst h); simp [hne]

/-- **Chain rule for Shannon entropy** (Proposition `cor:cocycle_condition_entropy`):
$I(XY) = I(X) + X . I(Y)$ in `MeasurablePMFFun Ω`. -/
theorem shannonEntropyFun_chainRule {Ω : Type*} [Countable Ω] (x y : RVClass Ω) :
    shannonEntropyFun (x * y) = shannonEntropyFun x + x • shannonEntropyFun y := by
  ext p
  let _ := x.fintypeQuot
  let _ := y.fintypeQuot
  have hxy : x * y = RVClass.ofFun (fun ω ↦ (x.proj ω, y.proj ω)) := by
    rw [ofFun_prodMk, RVClass.ofFun_proj, RVClass.ofFun_proj]
  have hfst : (p.map fun ω ↦ (x.proj ω, y.proj ω)).map Prod.fst = p.map x.proj := by
    rw [PMF.map_comp]; rfl
  rw [add_apply, smul_apply, hxy, shannonEntropyFun_ofFun, rvShannonEntropy_def,
    InformationTheory.pmfShannonEntropyReal_grouping
      (p.map fun ω ↦ (x.proj ω, y.proj ω)) Prod.fst,
    shannonEntropyFun_apply, rvShannonEntropy_def, rvAveragedCond_apply]
  refine congrArg₂ (· + ·) (by rw [hfst]) (Finset.sum_congr rfl fun a _ ↦ ?_)
  by_cases ha : p.map x.proj a = 0
  · have ha' : ((p.map fun ω ↦ (x.proj ω, y.proj ω)).map Prod.fst) a = 0 := by rw [hfst, ha]
    rw [dite_eq_right (not_not.2 ha'), dite_eq_right (not_not.2 ha)]
  · have ha' : ((p.map fun ω ↦ (x.proj ω, y.proj ω)).map Prod.fst) a ≠ 0 := by rwa [hfst]
    rw [dite_eq_left ha', dite_eq_left ha, hfst, shannonEntropyFun_apply, rvShannonEntropy_def]
    congr 1
    rw [map_prod_fiberCond_fst p x.proj y.proj a ha ha']
    exact InformationTheory.pmfShannonEntropyReal_map_of_injective _ fun _ _ h ↦
      congrArg Prod.snd h

/-- Representative-level chain rule for Shannon entropy of finite-valued random variables `X, Y`. -/
theorem rvShannonEntropy_prod_eq {Ω E F : Type*} [Countable Ω] [Fintype E] [Fintype F]
    (X : Ω → E) (Y : Ω → F) (p : PMF Ω) :
    rvShannonEntropy (fun ω ↦ (X ω, Y ω)) p =
      rvShannonEntropy X p +
        ∑ x : E, if hx : p.map X x ≠ 0 then
          (p.map X x).toReal * rvShannonEntropy Y (p.fiberCond X x hx) else 0 := by
  have h := congrArg (fun f : MeasurablePMFFun Ω ↦ f p)
    (shannonEntropyFun_chainRule (RVClass.ofFun X) (RVClass.ofFun Y))
  rw [← ofFun_prodMk, shannonEntropyFun_ofFun, add_apply, shannonEntropyFun_ofFun,
    smul_apply, rvAveragedCond_ofFun] at h
  refine h.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p.map X x = 0
  · rw [dite_eq_right (not_not.2 hx), dite_eq_right (not_not.2 hx)]
  · rw [dite_eq_left hx, dite_eq_left hx, shannonEntropyFun_ofFun]

/-- Higher-order interaction information $I_{q+1}(Y_0; \dots; Y_q)$ in `MeasurablePMFFun Ω`,
defined recursively by $I_1(Y_0) = I(Y_0)$ and
$I_{q+1}(Y_0; \dots; Y_q) = I_q(Y_0; \dots; Y_{q-1}) - Y_q . I_q(Y_0; \dots; Y_{q-1})$
(Definition `def:interaction_information`). -/
noncomputable def interactionInfo {Ω : Type*} [Countable Ω] :
    ∀ {q : ℕ}, (Fin (q + 1) → RVClass Ω) → MeasurablePMFFun Ω
  | 0, Y => shannonEntropyFun (Y 0)
  | q + 1, Y =>
      interactionInfo (Fin.init Y) - Y (Fin.last (q + 1)) • interactionInfo (Fin.init Y)

@[simp] lemma interactionInfo_zero {Ω : Type*} [Countable Ω] (Y : Fin 1 → RVClass Ω) :
    interactionInfo Y = shannonEntropyFun (Y 0) := rfl

@[simp] lemma interactionInfo_succ {Ω : Type*} [Countable Ω] {q : ℕ}
    (Y : Fin (q + 2) → RVClass Ω) :
    interactionInfo Y =
      interactionInfo (Fin.init Y) - Y (Fin.last (q + 1)) • interactionInfo (Fin.init Y) := rfl

/-- Degree-1 interaction information equals Shannon entropy. -/
lemma interactionInfo_one {Ω : Type*} [Countable Ω] (x : RVClass Ω) :
    interactionInfo ![x] = shannonEntropyFun x := rfl

/-- Degree-2 interaction information (mutual information) formula $I_2(x; y) = I(x) - y . I(x)$. -/
lemma interactionInfo_two {Ω : Type*} [Countable Ω] (x y : RVClass Ω) :
    interactionInfo ![x, y] = shannonEntropyFun x - y • shannonEntropyFun x := by
  rw [interactionInfo_succ]; rfl

/-- Symmetric joint-entropy formula for mutual information:
$I_2(x; y) = I(x) + I(y) - I(x \cdot y)$. -/
theorem interactionInfo_two_eq_add_sub {Ω : Type*} [Countable Ω] (x y : RVClass Ω) :
    interactionInfo ![x, y] =
      shannonEntropyFun x + shannonEntropyFun y - shannonEntropyFun (x * y) := by
  rw [interactionInfo_two, mul_comm x y, shannonEntropyFun_chainRule y x]; abel

/-- Symmetry of mutual information: $I_2(x; y) = I_2(y; x)$. -/
theorem interactionInfo_two_comm {Ω : Type*} [Countable Ω] (x y : RVClass Ω) :
    interactionInfo ![x, y] = interactionInfo ![y, x] := by
  rw [interactionInfo_two_eq_add_sub, interactionInfo_two_eq_add_sub,
    add_comm (shannonEntropyFun x), mul_comm x y]

/-- Recursion step of `interactionInfo` expressed with `Fin.snoc`. -/
theorem interactionInfo_snoc {Ω : Type*} [Countable Ω] {q : ℕ}
    (Y : Fin (q + 1) → RVClass Ω) (z : RVClass Ω) :
    interactionInfo (Fin.snoc Y z) = interactionInfo Y - z • interactionInfo Y := by
  rw [interactionInfo_succ, Fin.init_snoc, Fin.snoc_last]

/-- Conditional interaction information $x . I_{q+1}(Y_0; \dots; Y_q)$ in `MeasurablePMFFun Ω`. -/
noncomputable def condInteractionInfo {Ω : Type*} [Countable Ω] {q : ℕ}
    (x : RVClass Ω) (Y : Fin (q + 1) → RVClass Ω) : MeasurablePMFFun Ω :=
  x • interactionInfo Y

/-- Definitional unfolding of `condInteractionInfo`. -/
lemma condInteractionInfo_def {Ω : Type*} [Countable Ω] {q : ℕ}
    (x : RVClass Ω) (Y : Fin (q + 1) → RVClass Ω) :
    condInteractionInfo x Y = x • interactionInfo Y := rfl

@[simp] lemma condInteractionInfo_apply {Ω : Type*} [Countable Ω] {q : ℕ}
    (x : RVClass Ω) (Y : Fin (q + 1) → RVClass Ω) (p : PMF Ω) :
    condInteractionInfo x Y p = (x • interactionInfo Y) p := rfl

/-- Degree-2 `interactionInfo` agrees with `(InformationTheory.mutualInfoRV X Y p.toMeasure).toReal`
for measurable finite-valued random variables. -/
theorem interactionInfo_two_eq_mutualInfoRV {Ω E₁ E₂ : Type*} [Countable Ω]
    [MeasurableSpace Ω] [Finite E₁] [Finite E₂] [MeasurableSpace E₁] [MeasurableSpace E₂]
    [MeasurableSingletonClass E₁] [MeasurableSingletonClass E₂]
    {X : Ω → E₁} {Y : Ω → E₂} (hX : Measurable X) (hY : Measurable Y) (p : PMF Ω) :
    interactionInfo ![RVClass.ofFun X, RVClass.ofFun Y] p =
      (InformationTheory.mutualInfoRV X Y p.toMeasure).toReal := by
  let _ := Fintype.ofFinite E₁
  let _ := Fintype.ofFinite E₂
  rw [interactionInfo_two_eq_add_sub, sub_apply, add_apply, ← ofFun_prodMk,
    shannonEntropyFun_ofFun, shannonEntropyFun_ofFun, shannonEntropyFun_ofFun,
    rvShannonEntropy_eq_shannonEntropyRVReal hX p,
    rvShannonEntropy_eq_shannonEntropyRVReal hY p,
    rvShannonEntropy_eq_shannonEntropyRVReal (hX.prodMk hY) p,
    InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint hX.aemeasurable hY.aemeasurable]

/-- Conditional degree-2 interaction information agrees with
`InformationTheory.condMutualInfoRVReal X Y Z p.toMeasure` for measurable finite-valued random
variables. -/
theorem condInteractionInfo_two_eq_condMutualInfoRVReal {Ω E₁ E₂ E₃ : Type*} [Countable Ω]
    [MeasurableSpace Ω] [Fintype E₁] [Fintype E₂] [Fintype E₃]
    [MeasurableSpace E₁] [MeasurableSpace E₂] [MeasurableSpace E₃]
    [MeasurableSingletonClass E₁] [MeasurableSingletonClass E₂] [MeasurableSingletonClass E₃]
    {X : Ω → E₁} {Y : Ω → E₂} {Z : Ω → E₃}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (p : PMF Ω) :
    condInteractionInfo (RVClass.ofFun Z) ![RVClass.ofFun X, RVClass.ofFun Y] p =
      InformationTheory.condMutualInfoRVReal X Y Z p.toMeasure := by
  let x := RVClass.ofFun X; let y := RVClass.ofFun Y; let z := RVClass.ofFun Z
  have h1 : z • shannonEntropyFun x = shannonEntropyFun (x * z) - shannonEntropyFun z := by
    rw [mul_comm x z, shannonEntropyFun_chainRule z x]; abel
  have h2 : (z * y) • shannonEntropyFun x =
      shannonEntropyFun ((x * y) * z) - shannonEntropyFun (y * z) := by
    rw [show (x * y) * z = (z * y) * x by ac_rfl, mul_comm y z,
      shannonEntropyFun_chainRule (z * y) x]; abel
  have h_eq : condInteractionInfo z ![x, y] =
      shannonEntropyFun (x * z) + shannonEntropyFun (y * z) -
        shannonEntropyFun ((x * y) * z) - shannonEntropyFun z := by
    rw [condInteractionInfo_def, interactionInfo_two, smul_sub, ← mul_smul, h1, h2]; abel
  rw [h_eq, sub_apply, sub_apply, add_apply, ← ofFun_prodMk X Z, ← ofFun_prodMk Y Z,
    ← ofFun_prodMk X Y, ← ofFun_prodMk (fun ω ↦ (X ω, Y ω)) Z, shannonEntropyFun_ofFun,
    shannonEntropyFun_ofFun, shannonEntropyFun_ofFun, shannonEntropyFun_ofFun,
    rvShannonEntropy_eq_shannonEntropyRVReal (hX.prodMk hZ) p,
    rvShannonEntropy_eq_shannonEntropyRVReal (hY.prodMk hZ) p,
    rvShannonEntropy_eq_shannonEntropyRVReal ((hX.prodMk hY).prodMk hZ) p,
    rvShannonEntropy_eq_shannonEntropyRVReal hZ p,
    InformationTheory.condMutualInfoRVReal_eq_joint
      hX.aemeasurable hY.aemeasurable hZ.aemeasurable]

end ChainRuleAndInteractionInfo

end Papers.arxiv_2407_02134
