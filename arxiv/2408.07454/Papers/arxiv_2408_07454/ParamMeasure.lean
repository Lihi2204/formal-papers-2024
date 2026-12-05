module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Conley, Colin Jahel, Aristotelis
   Panagiotopoulos, "QUASI-INVARIANT MEASURES CONCENTRATING ON COUNTABLE STRUCTURES",
   arXiv:2408.07454, https://arxiv.org/abs/2408.07454, DOI:
   https://doi.org/10.1017/jsl.2025.10133. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07454.ParameterizedSpace
public import PaperLib.ModelTheory.Encoding.LogicAction.AckermanFreerPatel

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Quasi-Invariant Bundle Measure and Radon–Nikodym Formula (Section 4b)

Formalizes the `Equiv.Perm ℕ`-quasi-invariant Borel probability measure $\lambda$ on
`paramOrbit M b` and proves its explicit Radon–Nikodym pushforward formula under inverse group
translations (`arXiv:2408.07454`, Section 4).

## Main declarations

- `Papers.arxiv_2408_07454.geomNNWeight`, `Papers.arxiv_2408_07454.tupleWeight`,
  `Papers.arxiv_2408_07454.injTupleNorm`: normalized geometric weights on `ℕ` and `Fin ℓ → ℕ`.
- `Papers.arxiv_2408_07454.baseComplMeasure`, `Papers.arxiv_2408_07454.paramFiberMeasure`:
  invariant measure on the complementary structure space and its pushforward to each fiber.
- `Papers.arxiv_2408_07454.paramBundleMeasure`, `Papers.arxiv_2408_07454.bundleRatio`,
  `Papers.arxiv_2408_07454.map_inv_smul_paramBundleMeasure`: weighted sum measure on
  `ParamBundle L ℓ` concentrated on `paramOrbit M b` with explicit Radon–Nikodym density.
- `Papers.arxiv_2408_07454.paramOrbitMeasure`,
  `Papers.arxiv_2408_07454.map_inv_smul_paramOrbitMeasure`,
  `Papers.arxiv_2408_07454.isSMulQuasiInvariant_paramOrbitMeasure`: restricted Borel probability
  measure $\lambda$ on `paramOrbit M b`, its Radon–Nikodym density, and quasi-invariance.

## Source correspondence (`main.tex`, `arXiv:2408.07454`)

- Section 4 (`main.tex:494-513`, `Claim`): `geomNNWeight`, `tupleWeight`, `injTupleNorm`,
  `baseComplMeasure`, `paramFiberMeasure`, `paramBundleMeasure`, `paramOrbitMeasure`,
  `isSMulQuasiInvariant_paramOrbitMeasure`
- Explicit Radon–Nikodym density for `Theorem \label{T:main2}`: `bundleRatio`,
  `map_inv_smul_paramBundleMeasure`, `map_inv_smul_paramOrbitMeasure`,
  `smulRNCocycle_paramOrbitMeasure_ae_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07454

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language MeasureTheory Set Topology
open scoped ENNReal NNReal

universe u v

/-! ### 1. Normalized Geometric Weights on `ℕ` and Injective Tuples -/

section GeometricTupleWeights

/-- Normalized geometric probability weight `2⁻¹ ^ (n + 1)` on `ℕ`. -/
noncomputable def geomNNWeight (n : ℕ) : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ (n + 1)
theorem geomNNWeight_def : geomNNWeight = fun n : ℕ ↦ (2⁻¹ : ℝ≥0) ^ (n + 1) := by rfl
theorem geomNNWeight_apply (n : ℕ) : geomNNWeight n = (2⁻¹ : ℝ≥0) ^ (n + 1) := by rfl
theorem geomNNWeight_pos (n : ℕ) : 0 < geomNNWeight n := by rw [geomNNWeight_apply]; positivity
theorem geomNNWeight_ne_zero (n : ℕ) : geomNNWeight n ≠ 0 := (geomNNWeight_pos n).ne'

/-- The normalized geometric weights sum to `1` over `ℕ`. -/
theorem tsum_geomNNWeight : (∑' n : ℕ, (geomNNWeight n : ℝ≥0∞)) = 1 := by
  have hterm : ∀ n : ℕ, (geomNNWeight n : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := fun n ↦ by
    rw [geomNNWeight_apply, ENNReal.coe_pow, pow_succ', ENNReal.coe_inv two_ne_zero,
      ENNReal.coe_ofNat]
  simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- Product geometric weight on `Fin ℓ → ℕ`. -/
noncomputable def tupleWeight {ℓ : ℕ} (c : Fin ℓ → ℕ) : ℝ≥0 := ∏ i : Fin ℓ, geomNNWeight (c i)
theorem tupleWeight_def (ℓ : ℕ) :
    (tupleWeight (ℓ := ℓ)) = fun c ↦ ∏ i : Fin ℓ, geomNNWeight (c i) := by rfl
theorem tupleWeight_apply {ℓ : ℕ} (c : Fin ℓ → ℕ) :
    tupleWeight c = ∏ i : Fin ℓ, geomNNWeight (c i) := by rfl
theorem tupleWeight_pos {ℓ : ℕ} (c : Fin ℓ → ℕ) : 0 < tupleWeight c := by
  rw [tupleWeight_apply]; exact Finset.prod_pos fun i _ ↦ geomNNWeight_pos (c i)
theorem tupleWeight_ne_zero {ℓ : ℕ} (c : Fin ℓ → ℕ) : tupleWeight c ≠ 0 := (tupleWeight_pos c).ne'
theorem coe_tupleWeight_pos {ℓ : ℕ} (c : Fin ℓ → ℕ) : (0 : ℝ≥0∞) < tupleWeight c :=
  ENNReal.coe_pos.mpr (tupleWeight_pos c)
theorem coe_tupleWeight_ne_zero {ℓ : ℕ} (c : Fin ℓ → ℕ) : (tupleWeight c : ℝ≥0∞) ≠ 0 :=
  (coe_tupleWeight_pos c).ne'
theorem coe_tupleWeight_ne_top {ℓ : ℕ} (c : Fin ℓ → ℕ) : (tupleWeight c : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.coe_ne_top

/-- The product geometric weights sum to `1` over `Fin ℓ → ℕ`. -/
theorem tsum_tupleWeight (ℓ : ℕ) : (∑' c : Fin ℓ → ℕ, (tupleWeight c : ℝ≥0∞)) = 1 := by
  induction ℓ with
  | zero => rw [tsum_fintype, Fintype.sum_unique]; simp [tupleWeight_apply]
  | succ ℓ ih =>
    let e : ℕ × (Fin ℓ → ℕ) ≃ (Fin (ℓ + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun c ↦ (c 0, Fin.tail c)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext i; simp)
        right_inv := fun c ↦ Fin.cons_self_tail c }
    rw [← e.tsum_eq, tsum_prod']
    have hprod : ∀ (a : ℕ) (c : Fin ℓ → ℕ),
        (tupleWeight (e (a, c)) : ℝ≥0∞) = (geomNNWeight a : ℝ≥0∞) * (tupleWeight c : ℝ≥0∞) :=
      fun a c ↦ by simp [e, tupleWeight_apply, Fin.prod_univ_succ, ENNReal.coe_mul]
    simp_rw [hprod, ENNReal.tsum_mul_left, ih, mul_one, tsum_geomNNWeight]

/-- Normalization factor making the geometric tuple weights sum to `1` over injective tuples. -/
noncomputable def injTupleNorm (ℓ : ℕ) : ℝ≥0∞ :=
  (∑' c : {c : Fin ℓ → ℕ // Function.Injective c}, (tupleWeight c.1 : ℝ≥0∞))⁻¹
theorem injTupleNorm_def : injTupleNorm = fun ℓ : ℕ ↦
    (∑' c : {c : Fin ℓ → ℕ // Function.Injective c}, (tupleWeight c.1 : ℝ≥0∞))⁻¹ := by rfl
theorem injTupleNorm_apply (ℓ : ℕ) : injTupleNorm ℓ =
    (∑' c : {c : Fin ℓ → ℕ // Function.Injective c}, (tupleWeight c.1 : ℝ≥0∞))⁻¹ := by rfl

private def permInjTupleEquiv (g : Equiv.Perm ℕ) (ℓ : ℕ) :
    {c : Fin ℓ → ℕ // Function.Injective c} ≃ {c : Fin ℓ → ℕ // Function.Injective c} where
  toFun c := ⟨g ∘ c.1, g.injective.comp c.2⟩
  invFun c := ⟨g.symm ∘ c.1, g.symm.injective.comp c.2⟩
  left_inv c := Subtype.ext (funext fun i ↦ g.symm_apply_apply (c.1 i))
  right_inv c := Subtype.ext (funext fun i ↦ g.apply_symm_apply (c.1 i))

theorem tsum_injTupleWeight_pos (ℓ : ℕ) :
    0 < ∑' c : {c : Fin ℓ → ℕ // Function.Injective c}, (tupleWeight c.1 : ℝ≥0∞) :=
  (coe_tupleWeight_pos Fin.val).trans_le
    (le_tsum (fun c : {c : Fin ℓ → ℕ // Function.Injective c} ↦ (tupleWeight c.1 : ℝ≥0∞))
      ⟨Fin.val, Fin.val_injective⟩)
theorem tsum_injTupleWeight_le_one (ℓ : ℕ) :
    (∑' c : {c : Fin ℓ → ℕ // Function.Injective c}, (tupleWeight c.1 : ℝ≥0∞)) ≤ 1 :=
  (tsum_comp_le_tsum_of_injective Subtype.coe_injective
    (fun c ↦ (tupleWeight c : ℝ≥0∞))).trans_eq (tsum_tupleWeight ℓ)
theorem tsum_injTupleWeight_comp (g : Equiv.Perm ℕ) (ℓ : ℕ) :
    (∑' c : {c : Fin ℓ → ℕ // Function.Injective c}, (tupleWeight (g ∘ c.1) : ℝ≥0∞)) =
      ∑' c : {c : Fin ℓ → ℕ // Function.Injective c}, (tupleWeight c.1 : ℝ≥0∞) :=
  (permInjTupleEquiv g ℓ).tsum_eq (fun c ↦ (tupleWeight c.1 : ℝ≥0∞))
theorem injTupleNorm_pos (ℓ : ℕ) : 0 < injTupleNorm ℓ := by
  rw [injTupleNorm_apply, ENNReal.inv_pos]
  exact ((tsum_injTupleWeight_le_one ℓ).trans_lt ENNReal.one_lt_top).ne
theorem injTupleNorm_ne_zero (ℓ : ℕ) : injTupleNorm ℓ ≠ 0 := (injTupleNorm_pos ℓ).ne'
theorem injTupleNorm_lt_top (ℓ : ℕ) : injTupleNorm ℓ < ⊤ := by
  rw [injTupleNorm_apply, ENNReal.inv_lt_top]; exact tsum_injTupleWeight_pos ℓ
theorem injTupleNorm_ne_top (ℓ : ℕ) : injTupleNorm ℓ ≠ ⊤ := (injTupleNorm_lt_top ℓ).ne
theorem injTupleNorm_mul_tsum_injTupleWeight (ℓ : ℕ) :
    injTupleNorm ℓ *
      (∑' c : {c : Fin ℓ → ℕ // Function.Injective c}, (tupleWeight c.1 : ℝ≥0∞)) = 1 := by
  rw [injTupleNorm_apply]
  exact ENNReal.inv_mul_cancel (tsum_injTupleWeight_pos ℓ).ne'
    ((tsum_injTupleWeight_le_one ℓ).trans_lt ENNReal.one_lt_top).ne
theorem injTupleNorm_eq_inv_tsum_comp (g : Equiv.Perm ℕ) (ℓ : ℕ) :
    (∑' c : {c : Fin ℓ → ℕ // Function.Injective c}, (tupleWeight (g ∘ c.1) : ℝ≥0∞))⁻¹ =
      injTupleNorm ℓ := by
  rw [tsum_injTupleWeight_comp, injTupleNorm_apply]

end GeometricTupleWeights

/-! ### 2. Invariant Fiber Measure and Bundle Lift -/

section FiberMeasure

variable {L : Language.{u, v}}

private lemma exists_baseComplMeasure [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    ∃ μ : Measure (StructureSpace (ParamLanguage L b) (ComplCarrier b)),
      IsProbabilityMeasure μ ∧ SMulInvariantMeasure (Equiv.Perm (ComplCarrier b))
        (StructureSpace (ParamLanguage L b) (ComplCarrier b)) μ ∧
        μ (paramStructure M b).isoClass = 1 := by
  let _ := instInfiniteComplCarrier b
  exact exists_smulInvariantMeasure_isoClass_of_hasNoAlgebraicity
    (paramStructure M b) (hasNoAlgebraicity_paramStructure hb_acl)

/-- An `Equiv.Perm (ComplCarrier b)`-invariant Borel probability measure on
`StructureSpace (ParamLanguage L b) (ComplCarrier b)` concentrated on
`(paramStructure M b).isoClass`. -/
noncomputable def baseComplMeasure [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    Measure (StructureSpace (ParamLanguage L b) (ComplCarrier b)) :=
  Classical.choose (exists_baseComplMeasure M b hb_acl)
instance isProbabilityMeasure_baseComplMeasure [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    IsProbabilityMeasure (baseComplMeasure M b hb_acl) :=
  (Classical.choose_spec (exists_baseComplMeasure M b hb_acl)).1
instance smulInvariantMeasure_baseComplMeasure [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    SMulInvariantMeasure (Equiv.Perm (ComplCarrier b))
      (StructureSpace (ParamLanguage L b) (ComplCarrier b)) (baseComplMeasure M b hb_acl) :=
  (Classical.choose_spec (exists_baseComplMeasure M b hb_acl)).2.1
theorem baseComplMeasure_isoClass [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    baseComplMeasure M b hb_acl (paramStructure M b).isoClass = 1 :=
  (Classical.choose_spec (exists_baseComplMeasure M b hb_acl)).2.2

private lemma ae_mem_of_measure_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) (hμs : μ s = 1) :
    ∀ᵐ x ∂μ, x ∈ s := by
  rw [ae_iff]; change μ sᶜ = 0
  rw [measure_compl hs (measure_ne_top _ _), hμs, measure_univ, tsub_self]

private def restrictCompl {ℓ : ℕ} (b : Fin ℓ → ℕ) (k : Equiv.Perm ℕ)
    (hk : (k : ℕ → ℕ) ∘ b = b) : Equiv.Perm (ComplCarrier b) where
  toFun x := ⟨k x.1, fun ⟨i, hi⟩ ↦ x.2 ⟨i, k.injective ((congr_fun hk i).trans hi)⟩⟩
  invFun x := ⟨k.symm x.1, fun ⟨i, hi⟩ ↦ x.2 ⟨i,
    ((congr_fun hk i).symm.trans (congrArg k hi)).trans (k.apply_symm_apply x.1)⟩⟩
  left_inv x := Subtype.ext (k.symm_apply_apply x.1)
  right_inv x := Subtype.ext (k.apply_symm_apply x.1)

private noncomputable def extPerm {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (σ : Equiv.Perm (ComplCarrier b)) : Equiv.Perm ℕ := by
  classical exact
    { toFun := fun x ↦ if hx : x ∈ Set.range b then x else (σ ⟨x, hx⟩).1
      invFun := fun x ↦ if hx : x ∈ Set.range b then x else (σ.symm ⟨x, hx⟩).1
      left_inv := fun x ↦ if hx : x ∈ Set.range b then by simp [hx] else by simp [hx, (σ _).2]
      right_inv := fun x ↦
        if hx : x ∈ Set.range b then by simp [hx] else by simp [hx, (σ.symm _).2] }
private lemma extPerm_comp {ℓ : ℕ} (b : Fin ℓ → ℕ) (σ : Equiv.Perm (ComplCarrier b)) :
    (extPerm b σ : ℕ → ℕ) ∘ b = b := by
  classical ext i
  change (if hx : b i ∈ Set.range b then b i else (σ ⟨b i, hx⟩).1) = b i
  have hmem : b i ∈ Set.range b := ⟨i, rfl⟩; simp only [hmem, ↓reduceDIte]
private lemma restrictCompl_extPerm {ℓ : ℕ} (b : Fin ℓ → ℕ) (σ : Equiv.Perm (ComplCarrier b)) :
    restrictCompl b (extPerm b σ) (extPerm_comp b σ) = σ := by
  classical ext x
  change (if hx : x.1 ∈ Set.range b then x.1 else (σ ⟨x.1, hx⟩).1) = (σ x).1
  simp only [x.2, ↓reduceDIte]

private lemma perm_symm_comp_spliceTuple_of_comp_eq {ℓ n k : ℕ} {b : Fin ℓ → ℕ}
    {m : Equiv.Perm ℕ} (hm : (m : ℕ → ℕ) ∘ b = b)
    (f : Fin n → Option {v : ℕ // v ∈ Set.range b}) (hk : (freePositions f).card = k)
    (a : Fin k → ComplCarrier b) :
    m.symm ∘ spliceTuple b f hk a =
      spliceTuple b f hk ((restrictCompl b m hm).symm ∘ a) := by
  funext i; rcases hfi : f i with _ | v
  · simp [spliceTuple_def, hfi]; rfl
  · rw [Function.comp_apply, spliceTuple_apply_some b f hk a hfi,
      spliceTuple_apply_some b f hk _ hfi]
    rcases v.2 with ⟨j, hj⟩; rw [← hj]
    exact m.symm_apply_eq.mpr (congr_fun hm j).symm

private lemma paramBundle_eq_of_reassemble_eq [L.IsRelational] {ℓ : ℕ} {b : Fin ℓ → ℕ}
    {p q : ParamBundle L ℓ} (hp : p.1 = b) (hq : q.1 = b)
    (hrea : reassemble L p = reassemble L q) : p = q := by
  rcases p with ⟨c₁, N₁⟩; rcases q with ⟨c₂, N₂⟩; dsimp at hp hq; subst c₁ c₂
  congr 1; rw [← paramStructure_reassemble b N₁, ← paramStructure_reassemble b N₂, hrea]

private lemma smul_paramBundle_mk_of_comp_eq [L.IsRelational] {ℓ : ℕ} {b : Fin ℓ → ℕ}
    {k : Equiv.Perm ℕ} (hk : (k : ℕ → ℕ) ∘ b = b)
    (N' : StructureSpace (ParamLanguage L b) (ComplCarrier b)) :
    k • (⟨b, N'⟩ : ParamBundle L ℓ) = ⟨b, restrictCompl b k hk • N'⟩ := by
  refine paramBundle_eq_of_reassemble_eq hk rfl ?_
  rw [reassemble_smul]; ext n R x
  · rw [StructureSpace.relEval_smul]
    conv_lhs =>
      rw [← spliceTuple_patternOf_outsideTuple b x,
        perm_symm_comp_spliceTuple_of_comp_eq hk, relEval_reassemble_spliceTuple]
    rw [relEval_reassemble_mk, StructureSpace.relEval_smul]
  · exact isEmptyElim R

private lemma exists_measurable_lift_paramBundle_mk [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (g : Equiv.Perm ℕ) :
    ∃ Φ' : StructureSpace (ParamLanguage L b) (ComplCarrier b) → ParamBundle L ℓ,
      Measurable Φ' ∧
      Φ' =ᵐ[baseComplMeasure M b hb_acl] fun N' ↦ g • (⟨b, N'⟩ : ParamBundle L ℓ) := by
  classical
  let Φ : StructureSpace (ParamLanguage L b) (ComplCarrier b) → ParamBundle L ℓ :=
    fun N' ↦ g • ⟨b, N'⟩
  let S₀ := (paramStructure M b).isoClass
  have hS₀_meas : MeasurableSet S₀ := StructureSpace.measurableSet_isoClass (paramStructure M b)
  let K : Set (Equiv.Perm ℕ) := (fixingSubgroup (Equiv.Perm ℕ) (Set.range b) : Set (Equiv.Perm ℕ))
  have _ : PolishSpace ↥K := (Equiv.Perm.isClosed_fixingSubgroup (Set.range b)).polishSpace
  let _ : MeasurableSpace ↥K := borel ↥K
  have _ : BorelSpace ↥K := ⟨rfl⟩
  let β₁ : ↥K → ParamBundle L ℓ := fun k ↦ (g * k.1) • ⟨b, paramStructure M b⟩
  have hβ₁_cont : Continuous β₁ :=
    continuous_smul.comp ((continuous_const.mul continuous_subtype_val).prodMk continuous_const)
  let β₂ := fun k : ↥K ↦ paramStructure (k.1 • M) b
  have hβ₂_cont : Continuous β₂ := (continuous_paramStructure L b).comp
    (continuous_smul.comp (continuous_subtype_val.prodMk continuous_const))
  have hk_comp : ∀ k : ↥K, (k.1 : ℕ → ℕ) ∘ b = b := fun k ↦
    funext fun i ↦ (mem_fixingSubgroup_iff _).mp k.2 (b i) ⟨i, rfl⟩
  have hmk : ∀ k : ↥K,
      (⟨b, β₂ k⟩ : ParamBundle L ℓ) = k.1 • (⟨b, paramStructure M b⟩ : ParamBundle L ℓ) :=
    fun k ↦ paramBundle_eq_of_reassemble_eq rfl (hk_comp k) (by
      rw [reassemble_paramStructure, reassemble_smul, reassemble_paramStructure])
  have hβ₂_eq : ∀ k : ↥K, β₂ k = restrictCompl b k.1 (hk_comp k) • paramStructure M b := by
    intro k; have h1 := hmk k; rw [smul_paramBundle_mk_of_comp_eq (hk_comp k)] at h1
    exact eq_of_heq (ParamBundle.mk.inj h1).2
  have hβ_eq : ∀ k : ↥K, Φ (β₂ k) = β₁ k := fun k ↦ by
    change g • (⟨b, β₂ k⟩ : ParamBundle L ℓ) = (g * k.1) • ⟨b, paramStructure M b⟩
    rw [hmk k, mul_smul]
  have hS₀_mem : ∀ N' ∈ S₀, ∃ k : ↥K, β₂ k = N' := by
    intro N' hN'; dsimp only [S₀] at hN'
    rw [StructureSpace.isoClass_eq_orbit, MulAction.mem_orbit_iff] at hN'
    obtain ⟨σ, rfl⟩ := hN'
    exact ⟨⟨extPerm b σ, (mem_fixingSubgroup_iff _).mpr fun x ⟨i, hi⟩ ↦
      hi ▸ congr_fun (extPerm_comp b σ) i⟩, by rw [hβ₂_eq, restrictCompl_extPerm]⟩
  have hpre_meas : ∀ U : Set (ParamBundle L ℓ), MeasurableSet U →
      MeasurableSet (Φ ⁻¹' U ∩ S₀) := fun U hU ↦ by
    have himg : ∀ V : Set (ParamBundle L ℓ), Φ ⁻¹' V ∩ S₀ = β₂ '' (β₁ ⁻¹' V) := fun V ↦ by
      ext N'; refine ⟨fun ⟨hV, hS⟩ ↦ ?_, fun ⟨k, hkV, hk_eq⟩ ↦ hk_eq ▸ ⟨?_, ?_⟩⟩
      · obtain ⟨k, rfl⟩ := hS₀_mem N' hS
        exact ⟨k, by change β₁ k ∈ V; rw [← hβ_eq k]; exact hV, rfl⟩
      · change Φ (β₂ k) ∈ V; rw [hβ_eq k]; exact hkV
      · dsimp only [S₀]; rw [hβ₂_eq k, StructureSpace.isoClass_eq_orbit]
        exact MulAction.mem_orbit _ _
    have hcompl : (Φ ⁻¹' U ∩ S₀)ᶜ = (Φ ⁻¹' Uᶜ ∩ S₀) ∪ S₀ᶜ := by
      ext N'; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union]
      tauto
    exact (himg U ▸ ((hU.preimage hβ₁_cont.measurable).analyticSet).image_of_continuous
      hβ₂_cont).measurableSet_of_compl (hcompl ▸ (himg Uᶜ ▸
        ((hU.compl.preimage hβ₁_cont.measurable).analyticSet).image_of_continuous hβ₂_cont).union
        hS₀_meas.compl.analyticSet)
  let p₀ : ParamBundle L ℓ := ⟨b, paramStructure M b⟩
  let Φ' := fun N' ↦ if N' ∈ S₀ then Φ N' else p₀
  refine ⟨Φ', fun U hU ↦ ?_, ?_⟩
  · have hpre : Φ' ⁻¹' U = (Φ ⁻¹' U ∩ S₀) ∪ (if p₀ ∈ U then S₀ᶜ else ∅) := by
      ext N'; simp only [Φ', Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
      split_ifs <;> simp_all
    exact hpre ▸ (hpre_meas U hU).union
      (by split_ifs; exacts [hS₀_meas.compl, MeasurableSet.empty])
  · filter_upwards [ae_mem_of_measure_eq_one hS₀_meas (baseComplMeasure_isoClass M b hb_acl)]
      with N' hN'
    simp only [Φ']; split_ifs; rfl

/-- Fiber measure on `ParamBundle L ℓ` supported on the fiber over an injective tuple `c`. -/
noncomputable def paramFiberMeasure [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (c : {c : Fin ℓ → ℕ // Function.Injective c}) : Measure (ParamBundle L ℓ) :=
  let g := Classical.choose (exists_perm_comp_eq_of_injective hb_inj c.2)
  (baseComplMeasure M b hb_acl).map fun N' ↦ g • (⟨b, N'⟩ : ParamBundle L ℓ)

/-- Independence of `paramFiberMeasure` from the permutation sending `b` to `c.1`. -/
theorem paramFiberMeasure_eq_map_of_comp [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (c : {c : Fin ℓ → ℕ // Function.Injective c}) {g : Equiv.Perm ℕ}
    (hg : (g : ℕ → ℕ) ∘ b = c.1) :
    paramFiberMeasure M b hb_inj hb_acl c =
      (baseComplMeasure M b hb_acl).map fun N' ↦ g • (⟨b, N'⟩ : ParamBundle L ℓ) := by
  let g₀ := Classical.choose (exists_perm_comp_eq_of_injective hb_inj c.2)
  have hg₀ : (g₀ : ℕ → ℕ) ∘ b = c.1 :=
    Classical.choose_spec (exists_perm_comp_eq_of_injective hb_inj c.2)
  let k : Equiv.Perm ℕ := g₀⁻¹ * g
  have hk : (k : ℕ → ℕ) ∘ b = b := by
    ext i; change g₀⁻¹ (g (b i)) = b i
    rw [show g (b i) = g₀ (b i) from (congr_fun hg i).trans (congr_fun hg₀ i).symm]
    exact g₀.symm_apply_apply (b i)
  let σ := restrictCompl b k hk
  obtain ⟨Φ'₀, hΦ'₀_meas, hΦ'₀_ae⟩ := exists_measurable_lift_paramBundle_mk M b hb_acl g₀
  have hcomp : (fun N' : StructureSpace (ParamLanguage L b) (ComplCarrier b) ↦
        g • (⟨b, N'⟩ : ParamBundle L ℓ)) =
      (fun N' ↦ g₀ • (⟨b, N'⟩ : ParamBundle L ℓ)) ∘ (σ • ·) := by
    funext N'; have hgk : g = g₀ * k := by simp [k]
    rw [hgk, mul_smul, smul_paramBundle_mk_of_comp_eq hk N']; rfl
  have hcomp_ae : (fun N' : StructureSpace (ParamLanguage L b) (ComplCarrier b) ↦
        g • (⟨b, N'⟩ : ParamBundle L ℓ)) =ᵐ[baseComplMeasure M b hb_acl] Φ'₀ ∘ (σ • ·) := by
    rw [hcomp]; exact (hΦ'₀_ae.comp_tendsto (IsSMulQuasiInvariant.tendsto_smul_ae σ)).symm
  have hinv : (baseComplMeasure M b hb_acl).map (σ • ·) = baseComplMeasure M b hb_acl := by
    ext s hs; rw [Measure.map_apply (measurable_const_smul σ) hs]
    exact SMulInvariantMeasure.measure_preimage_smul σ hs
  change (baseComplMeasure M b hb_acl).map (fun N' ↦ g₀ • (⟨b, N'⟩ : ParamBundle L ℓ)) = _
  rw [← Measure.map_congr hΦ'₀_ae, Measure.map_congr hcomp_ae,
    ← Measure.map_map hΦ'₀_meas (measurable_const_smul σ), hinv]

/-- Equivariance of `paramFiberMeasure` under the `Equiv.Perm ℕ`-action on `ParamBundle L ℓ`. -/
theorem paramFiberMeasure_map_smul [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (h : Equiv.Perm ℕ) (c : {c : Fin ℓ → ℕ // Function.Injective c}) :
    (paramFiberMeasure M b hb_inj hb_acl c).map (h • ·) =
      paramFiberMeasure M b hb_inj hb_acl ⟨h ∘ c.1, h.injective.comp c.2⟩ := by
  let g₀ := Classical.choose (exists_perm_comp_eq_of_injective hb_inj c.2)
  have hg₀ : (g₀ : ℕ → ℕ) ∘ b = c.1 :=
    Classical.choose_spec (exists_perm_comp_eq_of_injective hb_inj c.2)
  have hcomp : ((h * g₀ : Equiv.Perm ℕ) : ℕ → ℕ) ∘ b = h ∘ c.1 := by rw [← hg₀]; rfl
  obtain ⟨Φ'₀, hΦ'₀_meas, hΦ'₀_ae⟩ := exists_measurable_lift_paramBundle_mk M b hb_acl g₀
  have hfn_ae : (h • ·) ∘ Φ'₀ =ᵐ[baseComplMeasure M b hb_acl]
      fun N' ↦ (h * g₀) • (⟨b, N'⟩ : ParamBundle L ℓ) := by
    filter_upwards [hΦ'₀_ae] with N' hN'
    change h • Φ'₀ N' = (h * g₀) • (⟨b, N'⟩ : ParamBundle L ℓ); rw [hN', mul_smul]
  rw [paramFiberMeasure, ← Measure.map_congr hΦ'₀_ae,
    Measure.map_map (measurable_const_smul h) hΦ'₀_meas, Measure.map_congr hfn_ae,
    ← paramFiberMeasure_eq_map_of_comp M b hb_inj hb_acl ⟨h ∘ c.1, h.injective.comp c.2⟩ hcomp]

instance isProbabilityMeasure_paramFiberMeasure [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (c : {c : Fin ℓ → ℕ // Function.Injective c}) :
    IsProbabilityMeasure (paramFiberMeasure M b hb_inj hb_acl c) := by
  let g₀ := Classical.choose (exists_perm_comp_eq_of_injective hb_inj c.2)
  obtain ⟨Φ', hΦ'_meas, hΦ'_ae⟩ := exists_measurable_lift_paramBundle_mk M b hb_acl g₀
  exact (Measure.isProbabilityMeasure_map_iff (hΦ'_meas.aemeasurable.congr hΦ'_ae)).mpr
    inferInstance

private lemma measurableSet_paramOrbit_inter_tuple [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b c : Fin ℓ → ℕ) :
    MeasurableSet {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ p.1 = c} := by
  let _ : MeasurableSpace (Equiv.Perm ℕ) := borel (Equiv.Perm ℕ)
  have _ : BorelSpace (Equiv.Perm ℕ) := ⟨rfl⟩
  let α : Equiv.Perm ℕ → ParamBundle L ℓ := fun h ↦ h • ⟨b, paramStructure M b⟩
  have hα_cont : Continuous α := continuous_smul.comp (continuous_id.prodMk continuous_const)
  let K : Set (Equiv.Perm ℕ) := {h : Equiv.Perm ℕ | (h : ℕ → ℕ) ∘ b = c}
  have hK_eq : K = ⋂ i : Fin ℓ, (fun h : Equiv.Perm ℕ ↦ h (b i)) ⁻¹' {c i} := by
    ext h; simp [K, funext_iff]
  have hK_closed : IsClosed K :=
    hK_eq ▸ isClosed_iInter fun i ↦
      isClosed_singleton.preimage (Equiv.Perm.continuous_apply (b i))
  have himg (P : (Fin ℓ → ℕ) → Prop) : α '' {h : Equiv.Perm ℕ | P (h ∘ b)} =
      {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ P p.1} := by
    ext p
    refine ⟨fun ⟨h, hh, hp⟩ ↦ hp ▸ ⟨mem_paramOrbit_iff.mpr ⟨h, rfl⟩, hh⟩, fun ⟨ho, hP⟩ ↦ ?_⟩
    obtain ⟨h, rfl⟩ := mem_paramOrbit_iff.mp ho; exact ⟨h, hP, rfl⟩
  have hcompl_eq : {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ p.1 = c}ᶜ =
      {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ p.1 ≠ c} ∪ (paramOrbit M b)ᶜ := by
    ext p; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]; tauto
  have hA₁ : AnalyticSet {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ p.1 = c} :=
    himg (· = c) ▸ hK_closed.analyticSet.image_of_continuous hα_cont
  have hA₂ : AnalyticSet {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ p.1 ≠ c} :=
    himg (· ≠ c) ▸ hK_closed.measurableSet.compl.analyticSet.image_of_continuous hα_cont
  exact hA₁.measurableSet_of_compl
    (hcompl_eq ▸ hA₂.union (measurableSet_paramOrbit M b).compl.analyticSet)

private lemma paramFiberMeasure_orbit_inter_tuple [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (c : {c : Fin ℓ → ℕ // Function.Injective c}) :
    paramFiberMeasure M b hb_inj hb_acl c
      {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ p.1 = c.1} = 1 := by
  let g₀ := Classical.choose (exists_perm_comp_eq_of_injective hb_inj c.2)
  have hg₀ : (g₀ : ℕ → ℕ) ∘ b = c.1 :=
    Classical.choose_spec (exists_perm_comp_eq_of_injective hb_inj c.2)
  obtain ⟨Φ', hΦ'_meas, hΦ'_ae⟩ := exists_measurable_lift_paramBundle_mk M b hb_acl g₀
  let E := {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ p.1 = c.1}
  have hE_meas : MeasurableSet E := measurableSet_paramOrbit_inter_tuple M b c.1
  have hae_iso := ae_mem_of_measure_eq_one (StructureSpace.measurableSet_isoClass _)
    (baseComplMeasure_isoClass M b hb_acl)
  have hE_pre : ∀ᵐ N' ∂(baseComplMeasure M b hb_acl), N' ∈ Φ' ⁻¹' E := by
    filter_upwards [hae_iso, hΦ'_ae] with N' hN' hΦ'eq
    change Φ' N' ∈ E; rw [hΦ'eq]
    rw [StructureSpace.isoClass_eq_orbit, MulAction.mem_orbit_iff] at hN'
    obtain ⟨σ, rfl⟩ := hN'
    refine ⟨mem_paramOrbit_iff.mpr ⟨g₀ * extPerm b σ, ?_⟩, hg₀⟩
    rw [mul_smul, smul_paramBundle_mk_of_comp_eq (extPerm_comp b σ) (paramStructure M b),
      restrictCompl_extPerm]
  rw [paramFiberMeasure, ← Measure.map_congr hΦ'_ae, Measure.map_apply hΦ'_meas hE_meas]
  have hzero : baseComplMeasure M b hb_acl (Φ' ⁻¹' E)ᶜ = 0 := ae_iff.mp hE_pre
  have hadd := measure_add_measure_compl (hE_meas.preimage hΦ'_meas)
    (μ := baseComplMeasure M b hb_acl)
  rw [hzero, add_zero, measure_univ] at hadd; exact hadd

/-- Every fiber measure concentrates full probability `1` on `paramOrbit M b`. -/
theorem paramFiberMeasure_paramOrbit [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (c : {c : Fin ℓ → ℕ // Function.Injective c}) :
    paramFiberMeasure M b hb_inj hb_acl c (paramOrbit M b) = 1 :=
  le_antisymm prob_le_one
    ((paramFiberMeasure_orbit_inter_tuple M b hb_inj hb_acl c).symm.trans_le
      (measure_mono fun _ hp ↦ hp.1))
theorem ae_tuple_eq_of_paramFiberMeasure [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (c : {c : Fin ℓ → ℕ // Function.Injective c}) :
    ∀ᵐ p ∂(paramFiberMeasure M b hb_inj hb_acl c), p.1 = c.1 := by
  have hae := ae_mem_of_measure_eq_one (measurableSet_paramOrbit_inter_tuple M b c.1)
    (paramFiberMeasure_orbit_inter_tuple M b hb_inj hb_acl c)
  filter_upwards [hae] with p hp; exact hp.2

end FiberMeasure

/-! ### 3. Weighted Bundle Measure, Orbit Restriction, and Radon–Nikodym Formula -/

section BundleAndOrbitMeasure

variable {L : Language.{u, v}}

/-- Weighted Borel probability measure on `ParamBundle L ℓ` supported on `paramOrbit M b`. -/
noncomputable def paramBundleMeasure [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    Measure (ParamBundle L ℓ) :=
  Measure.sum fun c : {c : Fin ℓ → ℕ // Function.Injective c} ↦
    (injTupleNorm ℓ * (tupleWeight c.1 : ℝ≥0∞)) • paramFiberMeasure M b hb_inj hb_acl c
theorem paramBundleMeasure_def [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    paramBundleMeasure M b hb_inj hb_acl =
      Measure.sum fun c : {c : Fin ℓ → ℕ // Function.Injective c} ↦
        (injTupleNorm ℓ * (tupleWeight c.1 : ℝ≥0∞)) • paramFiberMeasure M b hb_inj hb_acl c := by
  rfl
instance isProbabilityMeasure_paramBundleMeasure [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    IsProbabilityMeasure (paramBundleMeasure M b hb_inj hb_acl) := by
  refine ⟨?_⟩; rw [paramBundleMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one,
    ENNReal.tsum_mul_left]
  exact injTupleNorm_mul_tsum_injTupleWeight ℓ

/-- `paramBundleMeasure` assigns measure `1` to `paramOrbit M b`. -/
theorem paramBundleMeasure_paramOrbit [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    paramBundleMeasure M b hb_inj hb_acl (paramOrbit M b) = 1 := by
  rw [paramBundleMeasure_def, Measure.sum_apply _ (measurableSet_paramOrbit M b)]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    paramFiberMeasure_paramOrbit, mul_one, ENNReal.tsum_mul_left]
  exact injTupleNorm_mul_tsum_injTupleWeight ℓ

/-- Explicit Radon–Nikodym weight ratio on `ParamBundle L ℓ` for `g : Equiv.Perm ℕ`. -/
noncomputable def bundleRatio {ℓ : ℕ} (g : Equiv.Perm ℕ) (p : ParamBundle L ℓ) : ℝ≥0∞ :=
  ∏ i : Fin ℓ, ((geomNNWeight (g (p.1 i)) : ℝ≥0∞) / (geomNNWeight (p.1 i) : ℝ≥0∞))
theorem bundleRatio_def {ℓ : ℕ} : (bundleRatio (L := L) (ℓ := ℓ)) = fun g p ↦
    ∏ i : Fin ℓ, ((geomNNWeight (g (p.1 i)) : ℝ≥0∞) / (geomNNWeight (p.1 i) : ℝ≥0∞)) := by rfl
theorem bundleRatio_apply {ℓ : ℕ} (g : Equiv.Perm ℕ) (p : ParamBundle L ℓ) :
    bundleRatio g p =
      ∏ i : Fin ℓ, ((geomNNWeight (g (p.1 i)) : ℝ≥0∞) / (geomNNWeight (p.1 i) : ℝ≥0∞)) := by rfl
theorem bundleRatio_eq_div_tupleWeight {ℓ : ℕ} (g : Equiv.Perm ℕ) (p : ParamBundle L ℓ) :
    bundleRatio g p = (tupleWeight (g ∘ p.1) : ℝ≥0∞) / (tupleWeight p.1 : ℝ≥0∞) := by
  have hcoe : (∏ i : Fin ℓ,
        ((geomNNWeight (g (p.1 i)) : ℝ≥0∞) / (geomNNWeight (p.1 i) : ℝ≥0∞))) =
      ((∏ i : Fin ℓ, geomNNWeight (g (p.1 i)) / geomNNWeight (p.1 i) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofNNReal_finsetProd]
    exact Finset.prod_congr rfl fun i _ ↦ (ENNReal.coe_div (geomNNWeight_ne_zero (p.1 i))).symm
  rw [bundleRatio_apply, hcoe, Finset.prod_div_distrib, tupleWeight_apply, tupleWeight_apply,
    ENNReal.coe_div (by simpa [tupleWeight_apply] using tupleWeight_ne_zero p.1)]; rfl
theorem bundleRatio_one {ℓ : ℕ} (p : ParamBundle L ℓ) : bundleRatio 1 p = 1 := by
  rw [bundleRatio_eq_div_tupleWeight]
  exact ENNReal.div_self (coe_tupleWeight_ne_zero p.1) (coe_tupleWeight_ne_top p.1)
theorem bundleRatio_mul {ℓ : ℕ} (g h : Equiv.Perm ℕ) (p : ParamBundle L ℓ) :
    bundleRatio (g * h) p = bundleRatio g (h • p) * bundleRatio h p := by
  rw [bundleRatio_eq_div_tupleWeight, bundleRatio_eq_div_tupleWeight,
    bundleRatio_eq_div_tupleWeight]
  exact (ENNReal.div_mul_div_cancel (coe_tupleWeight_ne_zero (h ∘ p.1))
    (coe_tupleWeight_ne_top (h ∘ p.1))).symm
theorem bundleRatio_pos {ℓ : ℕ} (g : Equiv.Perm ℕ) (p : ParamBundle L ℓ) : 0 < bundleRatio g p :=
  (bundleRatio_eq_div_tupleWeight g p).symm ▸
    ENNReal.div_pos (coe_tupleWeight_ne_zero _) (coe_tupleWeight_ne_top _)
theorem bundleRatio_ne_zero {ℓ : ℕ} (g : Equiv.Perm ℕ) (p : ParamBundle L ℓ) :
    bundleRatio g p ≠ 0 := (bundleRatio_pos g p).ne'
theorem bundleRatio_lt_top {ℓ : ℕ} (g : Equiv.Perm ℕ) (p : ParamBundle L ℓ) :
    bundleRatio g p < ⊤ :=
  (bundleRatio_eq_div_tupleWeight g p).symm ▸
    ENNReal.div_lt_top (coe_tupleWeight_ne_top _) (coe_tupleWeight_ne_zero _)
theorem bundleRatio_ne_top {ℓ : ℕ} (g : Equiv.Perm ℕ) (p : ParamBundle L ℓ) :
    bundleRatio g p ≠ ⊤ := (bundleRatio_lt_top g p).ne
theorem continuous_bundleRatio_left {ℓ : ℕ} (p : ParamBundle L ℓ) :
    Continuous (fun g : Equiv.Perm ℕ ↦ bundleRatio g p) := by
  rw [show (fun g : Equiv.Perm ℕ ↦ bundleRatio g p) =
      (fun c : Fin ℓ → ℕ ↦ (tupleWeight c : ℝ≥0∞) / (tupleWeight p.1 : ℝ≥0∞)) ∘
        fun g : Equiv.Perm ℕ ↦ fun i : Fin ℓ ↦ g (p.1 i) from
      funext fun g ↦ bundleRatio_eq_div_tupleWeight g p]
  exact continuous_of_discreteTopology.comp
    (continuous_pi fun i ↦ Equiv.Perm.continuous_apply (p.1 i))

/-- Measurability of the parameter tuple projection on `paramOrbit M b`. -/
theorem measurable_tuple_paramOrbit [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) :
    Measurable (fun y : paramOrbit M b ↦ y.1.1) := by
  intro s _
  have hpre : (fun y : paramOrbit M b ↦ y.1.1) ⁻¹' s =
      ⋃ c ∈ s, Subtype.val ⁻¹' {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ p.1 = c} := by
    ext y; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun h ↦ ⟨y.1.1, h, y.2, rfl⟩, fun ⟨_, hc, _, heq⟩ ↦ heq ▸ hc⟩
  exact hpre ▸ MeasurableSet.biUnion s.to_countable fun c _ ↦
    (measurableSet_paramOrbit_inter_tuple M b c).preimage measurable_subtype_coe

/-- Measurability of `fun y ↦ bundleRatio g y.1` on `paramOrbit M b`. -/
theorem measurable_bundleRatio_paramOrbit [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (g : Equiv.Perm ℕ) :
    Measurable (fun y : paramOrbit M b ↦ bundleRatio g y.1) := by
  rw [show (fun y : paramOrbit M b ↦ bundleRatio g y.1) =
      (fun c : Fin ℓ → ℕ ↦ (tupleWeight (g ∘ c) : ℝ≥0∞) / (tupleWeight c : ℝ≥0∞)) ∘
        fun y : paramOrbit M b ↦ y.1.1 from funext fun y ↦ bundleRatio_eq_div_tupleWeight g y.1]
  exact Measurable.of_discrete.comp (measurable_tuple_paramOrbit M b)

private noncomputable def bundleRatioOnOrbit (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (g : Equiv.Perm ℕ) (p : ParamBundle L ℓ) : ℝ≥0∞ := by
  classical exact if p ∈ paramOrbit M b then bundleRatio g p else 0
private lemma bundleRatioOnOrbit_of_mem (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (g : Equiv.Perm ℕ) {p : ParamBundle L ℓ} (hp : p ∈ paramOrbit M b) :
    bundleRatioOnOrbit M b g p = bundleRatio g p := by
  rw [bundleRatioOnOrbit]; split_ifs; rfl
private lemma bundleRatioOnOrbit_of_notMem (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (g : Equiv.Perm ℕ) {p : ParamBundle L ℓ} (hp : p ∉ paramOrbit M b) :
    bundleRatioOnOrbit M b g p = 0 := by
  rw [bundleRatioOnOrbit]; split_ifs; rfl

private lemma measurable_bundleRatioOnOrbit [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (g : Equiv.Perm ℕ) :
    Measurable (bundleRatioOnOrbit M b g) := by
  classical
  intro t _
  let U : Set (ParamBundle L ℓ) := ⋃ c ∈ {c : Fin ℓ → ℕ |
      (tupleWeight (g ∘ c) : ℝ≥0∞) / (tupleWeight c : ℝ≥0∞) ∈ t},
    {p : ParamBundle L ℓ | p ∈ paramOrbit M b ∧ p.1 = c}
  let V : Set (ParamBundle L ℓ) := if (0 : ℝ≥0∞) ∈ t then (paramOrbit M b)ᶜ else ∅
  have hU_meas : MeasurableSet U := MeasurableSet.biUnion (Set.to_countable _) fun c _ ↦
    measurableSet_paramOrbit_inter_tuple M b c
  have hV_meas : MeasurableSet V := by
    dsimp [V]; split_ifs; exacts [(measurableSet_paramOrbit M b).compl, MeasurableSet.empty]
  have hpre : bundleRatioOnOrbit M b g ⁻¹' t = U ∪ V := by
    ext p; rw [Set.mem_preimage]
    by_cases hp : p ∈ paramOrbit M b
    · rw [bundleRatioOnOrbit_of_mem M b g hp]
      have hpV : p ∉ V := by dsimp [V]; split_ifs <;> simp [hp]
      simp only [Set.mem_union, hpV, or_false, U, Set.mem_iUnion, Set.mem_ofPred_eq,
        exists_prop, bundleRatio_eq_div_tupleWeight]
      exact ⟨fun h ↦ ⟨p.1, h, hp, rfl⟩, fun ⟨_, hc, _, heq⟩ ↦ heq ▸ hc⟩
    · rw [bundleRatioOnOrbit_of_notMem M b g hp]
      have hpU : p ∉ U := by
        simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq]; rintro ⟨_, _, h, _⟩; exact hp h
      simp only [Set.mem_union, hpU, false_or, V]; split_ifs <;> simp [*]
  exact hpre ▸ hU_meas.union hV_meas

/-- Exact Radon–Nikodym density formula for `paramBundleMeasure` under `(g⁻¹ • ·)`. -/
theorem map_inv_smul_paramBundleMeasure [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (g : Equiv.Perm ℕ) :
    (paramBundleMeasure M b hb_inj hb_acl).map (g⁻¹ • ·) =
      (paramBundleMeasure M b hb_inj hb_acl).withDensity (bundleRatio g) := by
  have hlhs : (paramBundleMeasure M b hb_inj hb_acl).map (g⁻¹ • ·) =
      Measure.sum fun c : {c : Fin ℓ → ℕ // Function.Injective c} ↦
        (injTupleNorm ℓ * (tupleWeight (g ∘ c.1) : ℝ≥0∞)) •
          paramFiberMeasure M b hb_inj hb_acl c := by
    rw [paramBundleMeasure_def, Measure.map_sum (measurable_const_smul g⁻¹).aemeasurable]
    ext s hs
    rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs, ← (permInjTupleEquiv g ℓ).tsum_eq]
    refine tsum_congr fun c ↦ ?_
    rw [Measure.map_smul (injTupleNorm ℓ * (tupleWeight ((permInjTupleEquiv g ℓ c).1) : ℝ≥0∞))
      (measurable_const_smul g⁻¹).aemeasurable, paramFiberMeasure_map_smul]
    have hcomp : (⟨(g⁻¹ : Equiv.Perm ℕ) ∘ (permInjTupleEquiv g ℓ c).1,
        (g⁻¹ : Equiv.Perm ℕ).injective.comp (permInjTupleEquiv g ℓ c).2⟩ :
        {c : Fin ℓ → ℕ // Function.Injective c}) = c :=
      Subtype.ext (funext fun i ↦ g.symm_apply_apply _)
    rw [hcomp]; rfl
  have hrhs : (paramBundleMeasure M b hb_inj hb_acl).withDensity (bundleRatio g) =
      Measure.sum fun c : {c : Fin ℓ → ℕ // Function.Injective c} ↦
        (injTupleNorm ℓ * (tupleWeight (g ∘ c.1) : ℝ≥0∞)) •
          paramFiberMeasure M b hb_inj hb_acl c := by
    rw [paramBundleMeasure_def, withDensity_sum]; congr 1; funext c; rw [withDensity_smul_measure]
    have hae : bundleRatio g =ᵐ[paramFiberMeasure M b hb_inj hb_acl c]
        fun _ ↦ (tupleWeight (g ∘ c.1) : ℝ≥0∞) / (tupleWeight c.1 : ℝ≥0∞) := by
      filter_upwards [ae_tuple_eq_of_paramFiberMeasure M b hb_inj hb_acl c] with p hp
      rw [bundleRatio_eq_div_tupleWeight, hp]
    rw [withDensity_congr_ae hae, withDensity_const, smul_smul, mul_assoc,
      ENNReal.mul_div_cancel (coe_tupleWeight_ne_zero c.1) (coe_tupleWeight_ne_top c.1)]
  exact hlhs.trans hrhs.symm

/-- Quasi-invariant Borel probability measure $\lambda$ on `paramOrbit M b`. -/
noncomputable def paramOrbitMeasure [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    Measure (paramOrbit M b) :=
  (paramBundleMeasure M b hb_inj hb_acl).comap Subtype.val
theorem paramOrbitMeasure_def [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    paramOrbitMeasure M b hb_inj hb_acl =
      (paramBundleMeasure M b hb_inj hb_acl).comap Subtype.val := by rfl

/-- Pushing forward `paramOrbitMeasure` along `Subtype.val` recovers `paramBundleMeasure`. -/
theorem map_coe_paramOrbitMeasure [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    (paramOrbitMeasure M b hb_inj hb_acl).map Subtype.val =
      paramBundleMeasure M b hb_inj hb_acl := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_paramOrbit M b)
  rw [paramOrbitMeasure_def, hemb.map_comap, Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem (ae_mem_of_measure_eq_one
    (measurableSet_paramOrbit M b) (paramBundleMeasure_paramOrbit M b hb_inj hb_acl))
instance isProbabilityMeasure_paramOrbitMeasure [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    IsProbabilityMeasure (paramOrbitMeasure M b hb_inj hb_acl) := by
  refine ⟨?_⟩
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_paramOrbit M b)
  rw [paramOrbitMeasure_def, hemb.comap_apply, Set.image_univ, Subtype.range_coe,
    paramBundleMeasure_paramOrbit]

private lemma measure_eq_of_map_subtype_eq {α : Type*} [MeasurableSpace α] {s : Set α}
    (hs : MeasurableSet s) {μ ν : Measure s} (h : μ.map Subtype.val = ν.map Subtype.val) :
    μ = ν := by
  have hemb := MeasurableEmbedding.subtype_coe hs; ext t _
  simpa only [hemb.map_apply, Set.preimage_image_eq _ Subtype.coe_injective] using
    congrArg (fun m : Measure α ↦ m (Subtype.val '' t)) h
private lemma map_subtype_withDensity_comp {α : Type*} [MeasurableSpace α] {s : Set α}
    {μ : Measure s} {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ Subtype.val)).map Subtype.val = (μ.map Subtype.val).withDensity f := by
  ext t ht
  rw [Measure.map_apply measurable_subtype_coe ht,
    withDensity_apply _ (ht.preimage measurable_subtype_coe),
    withDensity_apply _ ht, setLIntegral_map ht hf measurable_subtype_coe]; rfl

/-- Exact Radon–Nikodym pushforward formula for `paramOrbitMeasure` under `(g⁻¹ • ·)`. -/
theorem map_inv_smul_paramOrbitMeasure [L.IsRelational] [∀ n, Countable (L.Relations n)]
    (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ) (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (g : Equiv.Perm ℕ) :
    (paramOrbitMeasure M b hb_inj hb_acl).map (g⁻¹ • ·) =
      (paramOrbitMeasure M b hb_inj hb_acl).withDensity (fun y ↦ bundleRatio g y.1) := by
  refine measure_eq_of_map_subtype_eq (measurableSet_paramOrbit M b) ?_
  have hlhs : ((paramOrbitMeasure M b hb_inj hb_acl).map (g⁻¹ • ·)).map Subtype.val =
      (paramBundleMeasure M b hb_inj hb_acl).map (g⁻¹ • ·) := by
    rw [Measure.map_map measurable_subtype_coe (measurable_const_smul g⁻¹)]
    have hcomm : (Subtype.val : paramOrbit M b → ParamBundle L ℓ) ∘ (g⁻¹ • ·) =
        (g⁻¹ • ·) ∘ Subtype.val := funext fun y ↦ coe_smul_paramOrbit M b g⁻¹ y
    rw [hcomm, ← Measure.map_map (measurable_const_smul g⁻¹) measurable_subtype_coe,
      map_coe_paramOrbitMeasure]
  have hrhs : ((paramOrbitMeasure M b hb_inj hb_acl).withDensity
        (fun y ↦ bundleRatio g y.1)).map Subtype.val =
      (paramBundleMeasure M b hb_inj hb_acl).withDensity (bundleRatio g) := by
    have hae : bundleRatioOnOrbit M b g =ᵐ[paramBundleMeasure M b hb_inj hb_acl]
        bundleRatio g := by
      filter_upwards [ae_mem_of_measure_eq_one (measurableSet_paramOrbit M b)
        (paramBundleMeasure_paramOrbit M b hb_inj hb_acl)] with p hp
      exact bundleRatioOnOrbit_of_mem M b g hp
    rw [show (fun y : paramOrbit M b ↦ bundleRatio g y.1) = bundleRatioOnOrbit M b g ∘ Subtype.val
        from funext fun y ↦ (bundleRatioOnOrbit_of_mem M b g y.2).symm,
      map_subtype_withDensity_comp (measurable_bundleRatioOnOrbit M b g),
      map_coe_paramOrbitMeasure, withDensity_congr_ae hae]
  rw [hlhs, hrhs, map_inv_smul_paramBundleMeasure]

/-- `paramOrbitMeasure` is `Equiv.Perm ℕ`-quasi-invariant on `paramOrbit M b`. -/
instance isSMulQuasiInvariant_paramOrbitMeasure [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b) :
    IsSMulQuasiInvariant (Equiv.Perm ℕ) (paramOrbit M b)
      (paramOrbitMeasure M b hb_inj hb_acl) := by
  rw [isSMulQuasiInvariant_iff_forall_map_smul_absolutelyContinuous]; intro g
  have hmap : (paramOrbitMeasure M b hb_inj hb_acl).map (g • ·) =
      (paramOrbitMeasure M b hb_inj hb_acl).withDensity (fun y ↦ bundleRatio g⁻¹ y.1) := by
    simpa only [inv_inv] using map_inv_smul_paramOrbitMeasure M b hb_inj hb_acl g⁻¹
  exact hmap ▸ withDensity_absolutelyContinuous _ _

/-- Almost-everywhere identification of `smulRNCocycle` for `paramOrbitMeasure` with
`bundleRatio`. -/
theorem smulRNCocycle_paramOrbitMeasure_ae_eq [L.IsRelational]
    [∀ n, Countable (L.Relations n)] (M : StructureSpace L ℕ) {ℓ : ℕ} (b : Fin ℓ → ℕ)
    (hb_inj : Function.Injective b)
    (hb_acl : ∀ {n : ℕ} (a : Fin n → ℕ),
      @tupleAutAcl L ℕ M.toStructure n a ⊆ Set.range a ∪ Set.range b)
    (g : Equiv.Perm ℕ) :
    smulRNCocycle (paramOrbitMeasure M b hb_inj hb_acl) g =ᵐ[paramOrbitMeasure M b hb_inj hb_acl]
      fun y ↦ bundleRatio g y.1 := by
  rw [smulRNCocycle_def, map_inv_smul_paramOrbitMeasure]
  exact Measure.rnDeriv_withDensity (paramOrbitMeasure M b hb_inj hb_acl)
    (measurable_bundleRatio_paramOrbit M b g)

end BundleAndOrbitMeasure

end Papers.arxiv_2408_07454
