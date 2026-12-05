module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15107.Defs

/-!
# Black-Box Tests with Black-Box Models under Training and Evaluation Budgets

Formalization of Appendix A (`\label{def:black-box-test-black-box-model}`, Figure 2) of Yuetian
Luo and Rina Foygel Barber, *Is Algorithmic Stability Testable? A Unified Framework under
Computational Constraints* (`arXiv:2405.15107v1`):
1. `ModelQueryLog`, `ModelStepRule`, `ModelDecideRule`, and `modelStepTrace`: adaptive query
   transcripts and stagewise execution under both training budget $B_{\mathrm{train}}$ and
   model-evaluation budget $B_{\mathrm{eval}}$.
2. `BlackBoxModelTest`: measurable adaptive black-box tests that access fitted models only via
   pointwise evaluations $\hat{f}^{(r)}(\mathcal{X}^{(r)})$, together with budget conservation
   and pointwise evaluation congruence (`output_congr_of_agree`).
3. `BlackBoxModelTest.toBlackBoxTest`, `modelTestPower`, `IsModelAssumpFreeValid`, and
   `eventAvoidXEval`: canonical embedding into transparent-model black-box tests preserving round
   counts, training queries, outputs, and rejection probabilities.

## Main declarations

- `ModelQueryLog`, `ModelStepRule`, `ModelDecideRule`, `modelStepTrace`,
  `modelStepTrace_budgets_le`.
- `BlackBoxModelTest`, `BlackBoxModelTest.roundCount`, `BlackBoxModelTest.queryAt`,
  `BlackBoxModelTest.evalQueryAt`, `BlackBoxModelTest.output`,
  `BlackBoxModelTest.sum_train_and_eval_size_le_budget`,
  `BlackBoxModelTest.output_congr_of_agree`.
- `BlackBoxModelTest.toBlackBoxTest`, `modelTestPower`, `IsModelAssumpFreeValid`,
  `IsModelAssumpFreeValid.toBlackBoxTest`, `eventAvoidXEval`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Appendix A (`\label{def:black-box-test-black-box-model}`, Figure 2, lines 561–598, 613–639):
  `ModelQueryLog`, `modelStepTrace`, `BlackBoxModelTest`, `BlackBoxModelTest.toBlackBoxTest`,
  `modelTestPower`, `IsModelAssumpFreeValid`.
- Appendix G (line 895): `eventAvoidXEval`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2405_15107
private lemma probMeasure_measureReal_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ
private theorem measurable_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hf : Measurable f) (h : ∀ x, f x = g x) : Measurable g :=
  (funext h : f = g) ▸ hf
private lemma sum_le_of_lt_bound {R : ℕ} {f : ℕ → ℝ} (g : Fin R → ℝ)
    (hf : ∀ r, 0 ≤ f r) (hfg : ∀ j : Fin R, f j.1 = g j)
    {S : Finset ℕ} (hS : ∀ r ∈ S, r < R) : ∑ r ∈ S, f r ≤ ∑ j : Fin R, g j := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ Finset.mem_range.mpr (hS r hr))
    fun r _ _ ↦ hf r).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]; exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ hfg j)

private theorem trace_one_le_find {α : ℕ → Type*} {tr : (r : ℕ) → α r ⊕ Bool}
    (h0 : ∃ x, tr 0 = Sum.inl x) (h : ∃ r, (tr r).isRight) : 1 ≤ Nat.find h := by
  by_contra hlt; have heq : Nat.find h = 0 := by omega
  rcases h0 with ⟨x, hx⟩; have hspec := Nat.find_spec h; rw [heq, hx] at hspec; cases hspec
private theorem trace_roundCount_add_one {α : ℕ → Type*} {tr : (r : ℕ) → α r ⊕ Bool}
    (h0 : ∃ x, tr 0 = Sum.inl x) (h : ∃ r, (tr r).isRight) :
    (Nat.find h - 1) + 1 = Nat.find h := by have := trace_one_le_find h0 h; omega
private theorem trace_eq_inl_of_lt_find {α : ℕ → Type*} {tr : (r : ℕ) → α r ⊕ Bool}
    (h : ∃ r, (tr r).isRight) {k : ℕ} (hk : k < Nat.find h) : ∃ x, tr k = Sum.inl x := by
  cases htr : tr k with
  | inl x => exact ⟨x, rfl⟩ | inr b => exact False.elim (Nat.find_min h hk (by rw [htr]; rfl))
private theorem trace_lt_roundCount_of_inl {α : ℕ → Type*} {tr : (r : ℕ) → α r ⊕ Bool}
    (h : ∃ r, (tr r).isRight) {m : ℕ} (x : α (m + 1)) (hm : m < Nat.find h)
    (hsucc : tr (m + 1) = Sum.inl x) : m < Nat.find h - 1 := by
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hm) with hlt | heq
  · exact Nat.lt_sub_iff_add_lt.mpr hlt
  · have hspec := Nat.find_spec h; rw [← heq, hsucc] at hspec; cases hspec
private theorem trace_find_congr {α₁ α₂ : ℕ → Type*} {tr₁ : (r : ℕ) → α₁ r ⊕ Bool}
    {tr₂ : (r : ℕ) → α₂ r ⊕ Bool} (h₁ : ∃ r, (tr₁ r).isRight) (h₂ : ∃ r, (tr₂ r).isRight)
    (hisR : ∀ m ≤ Nat.find h₁, (tr₂ m).isRight = (tr₁ m).isRight) :
    Nat.find h₂ = Nat.find h₁ := by
  refine le_antisymm
    (Nat.find_le (by rw [hisR (Nat.find h₁) le_rfl]; exact Nat.find_spec h₁)) ?_
  by_contra hlt; have hlt' : Nat.find h₂ < Nat.find h₁ := not_le.mp hlt
  have hnot := Nat.find_min h₁ hlt'; rw [← hisR _ hlt'.le] at hnot; exact hnot (Nat.find_spec h₂)
private theorem trace_congr_summary {α : ℕ → Type*} {tr₁ tr₂ : (r : ℕ) → α r ⊕ Bool}
    (h₁ : ∃ r, (tr₁ r).isRight) (h₂ : ∃ r, (tr₂ r).isRight) (h0 : ∃ x, tr₁ 0 = Sum.inl x)
    (htrace : ∀ m ≤ Nat.find h₁, tr₂ m = tr₁ m) :
    (Nat.find h₂ - 1 = Nat.find h₁ - 1) ∧ (∀ r < Nat.find h₁ - 1, tr₂ (r + 1) = tr₁ (r + 1)) ∧
      (sumBool (tr₂ (Nat.find h₂)) = sumBool (tr₁ (Nat.find h₁))) := by
  have hfind := trace_find_congr h₁ h₂ fun m hm ↦ congrArg Sum.isRight (htrace m hm)
  have h1 := trace_roundCount_add_one h0 h₁
  exact ⟨by rw [hfind], fun r hr ↦ htrace (r + 1) (by omega), by rw [hfind, htrace _ le_rfl]⟩

section BlackBoxModelTests

/-- Finite-dimensional transcript of the first `r` completed rounds of a black-box test with
black-box models. -/
structure ModelQueryLog (X Y : Type*) (r : ℕ) where
  /-- Labeled training datasets queried in the first `r` rounds. -/
  data : Fin r → LabeledDataset X Y
  /-- Unlabeled evaluation datasets queried in the first `r` rounds. -/
  evalSet : Fin r → UnlabeledDataset X
  /-- Pointwise model evaluation vectors returned in the first `r` rounds. -/
  evalOut : Fin r → Σ k : ℕ, Fin k → ℝ
  /-- Algorithm random seeds supplied in the first `r` rounds. -/
  seed : Fin r → Set.Icc (0 : ℝ) 1

namespace ModelQueryLog

variable {X Y : Type*}

/-- Empty model query log prior to round `0`. -/
def empty : ModelQueryLog X Y 0 where
  data := Fin.elim0; evalSet := Fin.elim0; evalOut := Fin.elim0; seed := Fin.elim0

/-- Append one completed round `(D, U, y, ξ)` to a model query log of length `r`. -/
def snoc {r : ℕ} (log : ModelQueryLog X Y r) (D : LabeledDataset X Y)
    (U : UnlabeledDataset X) (y : Σ k : ℕ, Fin k → ℝ) (ξ : Set.Icc (0 : ℝ) 1) :
    ModelQueryLog X Y (r + 1) where
  data := Fin.snoc log.data D; evalSet := Fin.snoc log.evalSet U
  evalOut := Fin.snoc log.evalOut y; seed := Fin.snoc log.seed ξ

/-- Total labeled training points queried across the first `r` rounds. -/
def trainBudgetUsed {r : ℕ} (log : ModelQueryLog X Y r) : ℕ := ∑ s : Fin r, (log.data s).1

/-- Total unlabeled evaluation points queried across the first `r` rounds. -/
def evalBudgetUsed {r : ℕ} (log : ModelQueryLog X Y r) : ℕ := ∑ s : Fin r, (log.evalSet s).1

section Simp
variable {r : ℕ} (log : ModelQueryLog X Y r) (D : LabeledDataset X Y)
  (U : UnlabeledDataset X) (y : Σ k : ℕ, Fin k → ℝ) (ξ : Set.Icc (0 : ℝ) 1) (i : Fin r)
@[simp] theorem trainBudgetUsed_empty : (empty (X := X) (Y := Y)).trainBudgetUsed = 0 := by
  simp [trainBudgetUsed]
@[simp] theorem trainBudgetUsed_snoc :
    (log.snoc D U y ξ).trainBudgetUsed = log.trainBudgetUsed + D.1 := by
  simp [trainBudgetUsed, snoc, Fin.sum_univ_castSucc]
@[simp] theorem evalBudgetUsed_empty : (empty (X := X) (Y := Y)).evalBudgetUsed = 0 := by
  simp [evalBudgetUsed]
@[simp] theorem evalBudgetUsed_snoc :
    (log.snoc D U y ξ).evalBudgetUsed = log.evalBudgetUsed + U.1 := by
  simp [evalBudgetUsed, snoc, Fin.sum_univ_castSucc]
@[simp] theorem snoc_data_castSucc : (log.snoc D U y ξ).data i.castSucc = log.data i := by
  simp [snoc]
@[simp] theorem snoc_data_last : (log.snoc D U y ξ).data (Fin.last r) = D := by simp [snoc]
@[simp] theorem snoc_evalSet_castSucc : (log.snoc D U y ξ).evalSet i.castSucc = log.evalSet i := by
  simp [snoc]
@[simp] theorem snoc_evalSet_last : (log.snoc D U y ξ).evalSet (Fin.last r) = U := by simp [snoc]
@[simp] theorem snoc_evalOut_castSucc : (log.snoc D U y ξ).evalOut i.castSucc = log.evalOut i := by
  simp [snoc]
@[simp] theorem snoc_evalOut_last : (log.snoc D U y ξ).evalOut (Fin.last r) = y := by simp [snoc]
@[simp] theorem snoc_seed_castSucc : (log.snoc D U y ξ).seed i.castSucc = log.seed i := by
  simp [snoc]
@[simp] theorem snoc_seed_last : (log.snoc D U y ξ).seed (Fin.last r) = ξ := by simp [snoc]
end Simp

/-- Tuple projection of a `ModelQueryLog` inducing its canonical product measurable space. -/
def toTuple {r : ℕ} (log : ModelQueryLog X Y r) :
    (Fin r → LabeledDataset X Y) × (Fin r → UnlabeledDataset X) ×
      (Fin r → Σ k : ℕ, Fin k → ℝ) × (Fin r → Set.Icc (0 : ℝ) 1) :=
  (log.data, log.evalSet, log.evalOut, log.seed)
end ModelQueryLog
instance instMeasurableSpaceModelQueryLog {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (r : ℕ) : MeasurableSpace (ModelQueryLog X Y r) :=
  MeasurableSpace.comap ModelQueryLog.toTuple inferInstance

/-- Stagewise query rule for a black-box test with black-box models. -/
abbrev ModelStepRule (X Y : Type*) :=
  ∀ {N_ℓ N_u : ℕ} (r : ℕ), TestSample X Y N_ℓ N_u → ModelQueryLog X Y r →
    Option (LabeledDataset X Y × UnlabeledDataset X × Set.Icc (0 : ℝ) 1)

/-- Stopping decision rule for a black-box test with black-box models. -/
abbrev ModelDecideRule (X Y : Type*) :=
  ∀ {N_ℓ N_u : ℕ} (r : ℕ), TestSample X Y N_ℓ N_u → ModelQueryLog X Y r → Bool

/-- Primitive-recursive execution trace of a black-box test with black-box models up to stage
`r`. -/
noncomputable def modelStepTrace {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (B_train B_eval : ℝ) (step : ModelStepRule X Y) (decide : ModelDecideRule X Y)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    (r : ℕ) → ModelQueryLog X Y r ⊕ Bool
  | 0 => Sum.inl ModelQueryLog.empty
  | r + 1 => match modelStepTrace B_train B_eval step decide A ω r with
    | Sum.inr b => Sum.inr b
    | Sum.inl log => match step r ω log with
      | some (D, U, ξ) => if (log.trainBudgetUsed + D.1 : ℝ) ≤ B_train ∧
            (log.evalBudgetUsed + U.1 : ℝ) ≤ B_eval then
          Sum.inl (log.snoc D U ⟨U.1, fun j ↦ A.run D.1 D.2 ξ (U.2 j)⟩ ξ)
        else Sum.inr (decide r ω log)
      | none => Sum.inr (decide r ω log)
@[simp] theorem modelStepTrace_zero {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (B_train B_eval : ℝ) (step : ModelStepRule X Y) (decide : ModelDecideRule X Y)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    modelStepTrace B_train B_eval step decide A ω 0 = Sum.inl ModelQueryLog.empty := rfl
theorem modelStepTrace_succ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (B_train B_eval : ℝ) (step : ModelStepRule X Y) (decide : ModelDecideRule X Y)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (r : ℕ) :
    modelStepTrace B_train B_eval step decide A ω (r + 1) =
      match modelStepTrace B_train B_eval step decide A ω r with
      | Sum.inr b => Sum.inr b
      | Sum.inl log => match step r ω log with
        | some (D, U, ξ) => if (log.trainBudgetUsed + D.1 : ℝ) ≤ B_train ∧
              (log.evalBudgetUsed + U.1 : ℝ) ≤ B_eval then
            Sum.inl (log.snoc D U ⟨U.1, fun j ↦ A.run D.1 D.2 ξ (U.2 j)⟩ ξ)
          else Sum.inr (decide r ω log)
        | none => Sum.inr (decide r ω log) := rfl
private theorem modelStepTrace_inr_of_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} {step : ModelStepRule X Y} {decide : ModelDecideRule X Y}
    {A : Algorithm X Y} {N_ℓ N_u : ℕ} {ω : TestSample X Y N_ℓ N_u} {m k : ℕ} {b : Bool}
    (hmk : m ≤ k) (h : modelStepTrace B_train B_eval step decide A ω m = Sum.inr b) :
    modelStepTrace B_train B_eval step decide A ω k = Sum.inr b := by
  induction hmk with | refl => exact h | step _ ih => rw [modelStepTrace_succ, ih]

/-- Active model query logs along `modelStepTrace` satisfy both training and evaluation budgets. -/
theorem modelStepTrace_budgets_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval)
    {step : ModelStepRule X Y} {decide : ModelDecideRule X Y}
    {A : Algorithm X Y} {N_ℓ N_u : ℕ} {ω : TestSample X Y N_ℓ N_u} {r : ℕ}
    {log : ModelQueryLog X Y r}
    (h : modelStepTrace B_train B_eval step decide A ω r = Sum.inl log) :
    (log.trainBudgetUsed : ℝ) ≤ B_train ∧ (log.evalBudgetUsed : ℝ) ≤ B_eval := by
  induction r with
  | zero => rw [modelStepTrace_zero] at h; cases h; simpa using ⟨hBt, hBe⟩
  | succ r ih =>
    rw [modelStepTrace_succ] at h
    cases hprev : modelStepTrace B_train B_eval step decide A ω r with
    | inr _ => simp [hprev] at h
    | inl log' =>
      simp only [hprev] at h; cases hstep : step r ω log' with
      | none => simp [hstep] at h
      | some p =>
        rcases p with ⟨D, U, ξ⟩; simp only [hstep] at h; split_ifs at h with hle; cases h
        simpa [ModelQueryLog.trainBudgetUsed_snoc, ModelQueryLog.evalBudgetUsed_snoc] using hle

/-- A black-box test with black-box models, constrained by training budget $B_{\mathrm{train}}$
and pointwise model-evaluation budget $B_{\mathrm{eval}}$. -/
structure BlackBoxModelTest (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y]
    (B_train B_eval : ℝ) where
  /-- Stagewise rule proposing a training dataset, evaluation dataset, and seed, or stopping. -/
  step : ModelStepRule X Y
  /-- Stopping decision rule returning the binary test output from the accumulated transcript. -/
  decide : ModelDecideRule X Y
  /-- Finite-round termination guarantee for every algorithm and test sample. -/
  terminates : ∀ {N_ℓ N_u : ℕ} (A : Algorithm X Y) (ω : TestSample X Y N_ℓ N_u),
    ∃ r : ℕ, (modelStepTrace B_train B_eval step decide A ω r).isRight
  /-- Joint measurability of `step r` in the test sample and `r`-round model query log. -/
  measurable_step : ∀ {N_ℓ N_u : ℕ} (r : ℕ),
    Measurable (fun p : TestSample X Y N_ℓ N_u × ModelQueryLog X Y r ↦ step r p.1 p.2)
  /-- Joint measurability of `decide r` in the test sample and `r`-round model query log. -/
  measurable_decide : ∀ {N_ℓ N_u : ℕ} (r : ℕ),
    Measurable (fun p : TestSample X Y N_ℓ N_u × ModelQueryLog X Y r ↦ decide r p.1 p.2)
private theorem measurable_sigmaMk {α : Type*} {γ : α → Type*} [∀ a, MeasurableSpace (γ a)]
    {a : α} : Measurable (Sigma.mk a : γ a → Σ a, γ a) :=
  fun _ hs ↦ by rw [MeasurableSpace.measurableSet_iInf] at hs; exact hs a
private theorem measurable_from_sigma {α γ : Type*} {δ : α → Type*} [∀ a, MeasurableSpace (δ a)]
    [MeasurableSpace γ] {f : (Σ a, δ a) → γ}
    (hf : ∀ a, Measurable (fun x : δ a ↦ f ⟨a, x⟩)) : Measurable f :=
  fun _ hs ↦ by rw [MeasurableSpace.measurableSet_iInf]; intro a; exact hf a hs
private theorem measurableEmbedding_sigmaMk {α : Type*} {γ : α → Type*}
    [∀ a, MeasurableSpace (γ a)] {a : α} : MeasurableEmbedding (Sigma.mk a : γ a → Σ a, γ a) :=
  ⟨sigma_mk_injective, measurable_sigmaMk, fun s hs ↦ by
    rw [MeasurableSpace.measurableSet_iInf]; intro b
    change MeasurableSet ((Sigma.mk b : γ b → Σ a, γ a) ⁻¹' (Sigma.mk a '' s))
    by_cases hba : b = a
    · subst b
      rw [show (Sigma.mk a : γ a → Σ a, γ a) ⁻¹' (Sigma.mk a '' s) = s by ext x; simp]; exact hs
    · rw [show (Sigma.mk b : γ b → Σ a, γ a) ⁻¹' (Sigma.mk a '' s) = ∅ by
        ext x; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
        rintro ⟨y, _, hy⟩; exact hba (Sigma.mk.inj_iff.mp hy).1.symm]
      exact MeasurableSet.empty⟩
private def measurableEquivProdSigma {α β : Type*} [Countable α] {γ : α → Type*}
    [MeasurableSpace β] [∀ a, MeasurableSpace (γ a)] : (β × Σ a, γ a) ≃ᵐ Σ a, β × γ a where
  toFun p := ⟨p.2.1, p.1, p.2.2⟩
  invFun s := (s.2.1, ⟨s.1, s.2.2⟩)
  left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl
  measurable_toFun := fun S hS ↦ by
    change MeasurableSet ((fun p : β × Σ a, γ a ↦ (⟨p.2.1, p.1, p.2.2⟩ : Σ a, β × γ a)) ⁻¹' S)
    rw [show (fun p : β × Σ a, γ a ↦ (⟨p.2.1, p.1, p.2.2⟩ : Σ a, β × γ a)) ⁻¹' S =
        ⋃ a : α, (Prod.map id (@Sigma.mk α γ a)) '' ((@Sigma.mk α (fun a ↦ β × γ a) a) ⁻¹' S) by
      ext ⟨b, a, c⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Prod.exists,
        Prod.map_apply, id_eq]
      exact ⟨fun h ↦ ⟨a, b, c, h, rfl⟩, by rintro ⟨a', b', c', h, h2⟩; cases h2; exact h⟩]
    exact MeasurableSet.iUnion fun a ↦
      (MeasurableEmbedding.id.prodMap measurableEmbedding_sigmaMk).measurableSet_image'
        (by rw [MeasurableSpace.measurableSet_iInf] at hS; exact hS a)
  measurable_invFun :=
    measurable_from_sigma fun _ ↦ measurable_fst.prodMk (measurable_sigmaMk.comp measurable_snd)
private theorem measurable_sigma_prod {α γ β : Type*} [Countable α] {δ : α → Type*}
    [∀ a, MeasurableSpace (δ a)] [MeasurableSpace γ] [MeasurableSpace β]
    {f : (Σ a, δ a) × γ → β} (hf : ∀ a, Measurable (fun p : δ a × γ ↦ f (⟨a, p.1⟩, p.2))) :
    Measurable f := by
  have h1 : Measurable (fun s : Σ a, γ × δ a ↦ f (⟨s.1, s.2.2⟩, s.2.1)) :=
    measurable_from_sigma fun a ↦ (hf a).comp measurable_swap
  exact (measurable_of_eq (h1.comp measurableEquivProdSigma.measurable)
    fun q : γ × Σ a, δ a ↦ by rcases q with ⟨c, ⟨a, d⟩⟩; rfl).comp measurable_swap
private theorem measurable_prod_option {P Q R : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    [MeasurableSpace R] {f : P × Q → R} {g : P → R} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : P × Option Q ↦ match z.2 with | some q => f (z.1, q) | none => g z.1) := by
  intro S hS
  rw [show (fun z : P × Option Q ↦ match z.2 with
      | some q => f (z.1, q) | none => g z.1) ⁻¹' S =
      ((Prod.map id some) '' (f ⁻¹' S)) ∪ ((g ⁻¹' S) ×ˢ {none}) by
    ext ⟨p, o⟩; cases o <;> simp [Prod.map]]
  exact ((MeasurableEmbedding.id.prodMap Option.measurableEmbedding_some).measurableSet_image'
    (hf hS)).union ((hg hS).prod Option.measurableSet_none)
private theorem measurable_prod_sum {P A B R : Type*} [MeasurableSpace P] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace R] {f : P × A → R} {g : P × B → R}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : P × (A ⊕ B) ↦
      match z.2 with | Sum.inl a => f (z.1, a) | Sum.inr b => g (z.1, b)) :=
  (MeasurableEquiv.prodSumDistrib P A B).symm.measurable_comp_iff.mp (measurable_fun_sum hf hg)
private theorem measurable_fin_snoc {α : Type*} [MeasurableSpace α] (r : ℕ) :
    Measurable (fun p : (Fin r → α) × α ↦ Fin.snoc (α := fun _ ↦ α) p.1 p.2) := by
  refine Measurable.of_eval fun i ↦ Fin.lastCases ?_ ?_ i
  · exact measurable_of_eq measurable_snd fun p ↦ by simp
  · intro j; exact measurable_of_eq ((measurable_pi_apply j).comp measurable_fst) fun p ↦ by simp
private theorem measurable_modelQueryLog_toTuple {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (r : ℕ) :
    Measurable (ModelQueryLog.toTuple (X := X) (Y := Y) (r := r)) := comap_measurable _
private theorem measurable_modelQueryLog_snoc {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (r : ℕ) :
    Measurable (fun p : ModelQueryLog X Y r × LabeledDataset X Y × UnlabeledDataset X ×
      (Σ k : ℕ, Fin k → ℝ) × Set.Icc (0 : ℝ) 1 ↦ p.1.snoc p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  rw [measurable_iff_comap_le]; rintro _ ⟨t, ⟨s, hs, rfl⟩, rfl⟩
  let R := LabeledDataset X Y × UnlabeledDataset X × (Σ k : ℕ, Fin k → ℝ) × Set.Icc (0 : ℝ) 1
  have ht : Measurable (fun p : ModelQueryLog X Y r × R ↦ p.1.toTuple) :=
    (measurable_modelQueryLog_toTuple r).comp (measurable_fst (β := R))
  exact (((measurable_fin_snoc r).comp ((measurable_fst.comp ht).prodMk
      (measurable_fst.comp measurable_snd))).prodMk
    (((measurable_fin_snoc r).comp ((measurable_fst.comp (measurable_snd.comp ht)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))).prodMk
    (((measurable_fin_snoc r).comp
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp ht))).prodMk
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))).prodMk
    ((measurable_fin_snoc r).comp
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp ht))).prodMk
        (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))))) hs
private theorem measurable_modelQueryLog_trainBudgetUsed {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (r : ℕ) :
    Measurable (fun log : ModelQueryLog X Y r ↦ log.trainBudgetUsed) :=
  Finset.measurable_sum _ fun s _ ↦ (measurable_from_sigma fun _ ↦ measurable_const).comp
    ((measurable_pi_apply s).comp (measurable_fst.comp (measurable_modelQueryLog_toTuple r)))
private theorem measurable_modelQueryLog_evalBudgetUsed {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (r : ℕ) :
    Measurable (fun log : ModelQueryLog X Y r ↦ log.evalBudgetUsed) :=
  Finset.measurable_sum _ fun s _ ↦ (measurable_from_sigma fun _ ↦ measurable_const).comp
    ((measurable_pi_apply s).comp
      ((measurable_fst.comp measurable_snd).comp (measurable_modelQueryLog_toTuple r)))
private abbrev StepLeafDom (X Y : Type*) (N_ℓ N_u r m k : ℕ) :=
  (Fin k → X) × (Fin m → X × Y) ×
    (TestSample X Y N_ℓ N_u × ModelQueryLog X Y r) × Set.Icc (0 : ℝ) 1
namespace BlackBoxModelTest
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {B_train B_eval : ℝ}

/-- Total number of completed rounds $\hat{r}$ executed before stopping. -/
noncomputable def roundCount (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) : ℕ := Nat.find (T.terminates A ω) - 1
theorem roundCount_def (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.roundCount A ω = Nat.find (T.terminates A ω) - 1 := rfl

/-- Labeled training dataset and seed queried in round `r` (0-indexed), or `none` if stopped. -/
noncomputable def queryAt (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    (r : ℕ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    Option (LabeledDataset X Y × Set.Icc (0 : ℝ) 1) :=
  match modelStepTrace B_train B_eval T.step T.decide A ω (r + 1) with
  | Sum.inl log => some (log.data (Fin.last r), log.seed (Fin.last r))
  | Sum.inr _ => none
theorem queryAt_def (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    (r : ℕ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.queryAt A r ω = match modelStepTrace B_train B_eval T.step T.decide A ω (r + 1) with
      | Sum.inl log => some (log.data (Fin.last r), log.seed (Fin.last r))
      | Sum.inr _ => none := rfl

/-- Unlabeled evaluation dataset $\mathcal{X}^{(r)}$ queried in round `r`, or `none` if stopped. -/
noncomputable def evalQueryAt (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    (r : ℕ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) : Option (UnlabeledDataset X) :=
  match modelStepTrace B_train B_eval T.step T.decide A ω (r + 1) with
  | Sum.inl log => some (log.evalSet (Fin.last r))
  | Sum.inr _ => none
theorem evalQueryAt_def (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    (r : ℕ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.evalQueryAt A r ω = match modelStepTrace B_train B_eval T.step T.decide A ω (r + 1) with
      | Sum.inl log => some (log.evalSet (Fin.last r))
      | Sum.inr _ => none := rfl

/-- Final binary decision returned upon termination. -/
noncomputable def output (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) : Bool :=
  sumBool (modelStepTrace B_train B_eval T.step T.decide A ω (Nat.find (T.terminates A ω)))
theorem output_def (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.output A ω =
      sumBool (modelStepTrace B_train B_eval T.step T.decide A ω (Nat.find (T.terminates A ω))) :=
  rfl
private noncomputable def stepBranchSome (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (r : ℕ)
    (z : (TestSample X Y N_ℓ N_u × ModelQueryLog X Y r) ×
      LabeledDataset X Y × UnlabeledDataset X × Set.Icc (0 : ℝ) 1) :
    ModelQueryLog X Y (r + 1) ⊕ Bool :=
  if (z.1.2.trainBudgetUsed + z.2.1.1 : ℝ) ≤ B_train ∧
      (z.1.2.evalBudgetUsed + z.2.2.1.1 : ℝ) ≤ B_eval then
    Sum.inl (z.1.2.snoc z.2.1 z.2.2.1
      ⟨z.2.2.1.1, fun j ↦ A.run z.2.1.1 z.2.1.2 z.2.2.2 (z.2.2.1.2 j)⟩ z.2.2.2)
  else Sum.inr (T.decide r z.1.1 z.1.2)

attribute [local irreducible] stepBranchSome
private theorem measurable_stepBranchSome_leaf (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (r m k : ℕ) :
    Measurable (fun w : StepLeafDom X Y N_ℓ N_u r m k ↦
      T.stepBranchSome A r (w.2.2.1, ⟨m, w.2.1⟩, ⟨k, w.1⟩, w.2.2.2)) := by
  unfold stepBranchSome
  let D := StepLeafDom X Y N_ℓ N_u r m k
  have hu : Measurable (fun w : D ↦ w.1) := measurable_fst
  have hd : Measurable (fun w : D ↦ w.2.1) := measurable_fst.comp measurable_snd
  have hp : Measurable (fun w : D ↦ w.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hξ : Measurable (fun w : D ↦ w.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hlog := measurable_snd.comp hp
  have hy : Measurable (fun w : D ↦
      (⟨k, fun j ↦ A.run m w.2.1 w.2.2.2 (w.1 j)⟩ : Σ k' : ℕ, Fin k' → ℝ)) :=
    measurable_sigmaMk.comp (Measurable.of_eval fun j : Fin k ↦
      (A.measurable_run m).comp (hd.prodMk (hξ.prodMk ((measurable_pi_apply j).comp hu))))
  have htb : Measurable (fun w : D ↦ (w.2.2.1.2.trainBudgetUsed : ℝ)) :=
    measurable_from_top.comp ((measurable_modelQueryLog_trainBudgetUsed r).comp hlog)
  have heb : Measurable (fun w : D ↦ (w.2.2.1.2.evalBudgetUsed : ℝ)) :=
    measurable_from_top.comp ((measurable_modelQueryLog_evalBudgetUsed r).comp hlog)
  have hcond : MeasurableSet {w : D |
      ((w.2.2.1.2.trainBudgetUsed : ℝ) + (m : ℝ) ≤ B_train) ∧
      ((w.2.2.1.2.evalBudgetUsed : ℝ) + (k : ℝ) ≤ B_eval)} :=
    (measurableSet_le (htb.add measurable_const) measurable_const).inter
      (measurableSet_le (heb.add measurable_const) measurable_const)
  exact Measurable.ite hcond
    (measurable_inl.comp ((measurable_modelQueryLog_snoc r).comp
      (hlog.prodMk ((measurable_sigmaMk.comp hd).prodMk
        ((measurable_sigmaMk.comp hu).prodMk (hy.prodMk hξ))))))
    (measurable_inr.comp ((T.measurable_decide r).comp hp))
private theorem measurable_stepBranchSome (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (r : ℕ) :
    Measurable (T.stepBranchSome A (N_ℓ := N_ℓ) (N_u := N_u) r) := by
  have h1 : Measurable (fun a : LabeledDataset X Y ×
      (TestSample X Y N_ℓ N_u × ModelQueryLog X Y r) ×
      UnlabeledDataset X × Set.Icc (0 : ℝ) 1 ↦ T.stepBranchSome A r (a.2.1, a.1, a.2.2)) :=
    measurable_sigma_prod fun m ↦
      (measurable_sigma_prod (f := fun b : UnlabeledDataset X × (Fin m → X × Y) ×
          (TestSample X Y N_ℓ N_u × ModelQueryLog X Y r) × Set.Icc (0 : ℝ) 1 ↦
          T.stepBranchSome A r (b.2.2.1, ⟨m, b.2.1⟩, b.1, b.2.2.2))
        fun k ↦ T.measurable_stepBranchSome_leaf A r m k).comp
        (by fun_prop : Measurable fun a : (Fin m → X × Y) ×
          (TestSample X Y N_ℓ N_u × ModelQueryLog X Y r) ×
          UnlabeledDataset X × Set.Icc (0 : ℝ) 1 ↦ (a.2.2.1, a.1, a.2.1, a.2.2.2))
  exact h1.comp (by fun_prop : Measurable fun z : (TestSample X Y N_ℓ N_u × ModelQueryLog X Y r) ×
    LabeledDataset X Y × UnlabeledDataset X × Set.Icc (0 : ℝ) 1 ↦ (z.2.1, z.1, z.2.2))
private theorem modelStepTrace_succ_eq (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (r : ℕ) (ω : TestSample X Y N_ℓ N_u) :
    modelStepTrace B_train B_eval T.step T.decide A ω (r + 1) =
      match modelStepTrace B_train B_eval T.step T.decide A ω r with
      | Sum.inl log => match T.step r ω log with
        | some q => T.stepBranchSome A r ((ω, log), q) | none => Sum.inr (T.decide r ω log)
      | Sum.inr b => Sum.inr b := by
  rw [modelStepTrace_succ]; cases modelStepTrace B_train B_eval T.step T.decide A ω r with
  | inr b => rfl
  | inl log => dsimp only; cases T.step r ω log with
    | none => rfl | some p => rcases p with ⟨D, U, ξ⟩; dsimp only; unfold stepBranchSome; rfl
private theorem measurable_modelStepTrace (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (r : ℕ) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦
      modelStepTrace B_train B_eval T.step T.decide A ω r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
    have hdec : Measurable (fun p : TestSample X Y N_ℓ N_u × ModelQueryLog X Y r ↦
        (Sum.inr (T.decide r p.1 p.2) : ModelQueryLog X Y (r + 1) ⊕ Bool)) :=
      measurable_inr.comp (T.measurable_decide r)
    have hstepAll := measurable_prod_sum ((measurable_prod_option (T.measurable_stepBranchSome A r)
      hdec).comp (measurable_id.prodMk (T.measurable_step r))) (measurable_inr.comp measurable_snd)
    refine measurable_of_eq (hstepAll.comp (measurable_id.prodMk ih)) fun ω ↦ ?_
    dsimp only [Function.comp_apply, id_eq]; rw [T.modelStepTrace_succ_eq A r ω]
    cases modelStepTrace B_train B_eval T.step T.decide A ω r with
    | inr b => rfl | inl log => dsimp only; cases T.step r ω log <;> rfl

/-- Measurability of `T.roundCount A` in `ω`. -/
theorem measurable_roundCount (T : BlackBoxModelTest X Y B_train B_eval) {N_ℓ N_u : ℕ}
    (A : Algorithm X Y) : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ T.roundCount A ω) := by
  have hle : ∀ k : ℕ, MeasurableSet
      {ω : TestSample X Y N_ℓ N_u | Nat.find (T.terminates A ω) ≤ k} := fun k ↦ by
    rw [show {ω : TestSample X Y N_ℓ N_u | Nat.find (T.terminates A ω) ≤ k} =
        (fun ω ↦ modelStepTrace B_train B_eval T.step T.decide A ω k) ⁻¹' Set.range Sum.inr by
      ext ω; simp only [Set.mem_ofPred_eq, Nat.find_le_iff, Set.mem_preimage, Set.mem_range]
      refine ⟨fun ⟨m, hmk, hm⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨k, le_rfl, by rw [← hb]; simp⟩⟩
      cases htr : modelStepTrace B_train B_eval T.step T.decide A ω m with
      | inl _ => rw [htr] at hm; simp at hm
      | inr b => exact ⟨b, (modelStepTrace_inr_of_le hmk htr).symm⟩]
    exact (T.measurable_modelStepTrace A k) measurableSet_range_inr
  have hfind : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ Nat.find (T.terminates A ω)) := by
    refine measurable_to_nat fun ω₀ ↦ ?_
    let k := Nat.find (T.terminates A ω₀)
    rw [show (fun ω : TestSample X Y N_ℓ N_u ↦ Nat.find (T.terminates A ω)) ⁻¹' {k} =
        {ω : TestSample X Y N_ℓ N_u | Nat.find (T.terminates A ω) ≤ k} \
          ⋃ j : Fin k, {ω : TestSample X Y N_ℓ N_u | Nat.find (T.terminates A ω) ≤ j.1} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
        Set.mem_iUnion, not_exists, not_le]
      refine ⟨fun hk ↦ ⟨hk.le, fun j ↦ by have := j.2; omega⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      by_contra hne; exact (lt_irrefl _ (h2 ⟨Nat.find (T.terminates A ω), by omega⟩)).elim]
    exact (hle k).diff (MeasurableSet.iUnion fun j ↦ hle j.1)
  exact (measurable_from_top : Measurable (fun n : ℕ ↦ n - 1)).comp hfind
private theorem measurable_modelStepTrace_option (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (r : ℕ) {β : Type*} [MeasurableSpace β]
    {g : ModelQueryLog X Y (r + 1) → β} (hg : Measurable g) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦
      match modelStepTrace B_train B_eval T.step T.decide A ω (r + 1) with
      | Sum.inl log => some (g log) | Sum.inr _ => none) := by
  refine measurable_of_eq (((Option.measurable_some.comp hg).sumElim
    (measurable_const (a := (none : Option β)))).comp
    (T.measurable_modelStepTrace A (r + 1))) fun ω ↦ ?_
  dsimp only [Function.comp_apply]
  cases modelStepTrace B_train B_eval T.step T.decide A ω (r + 1) <;> rfl

/-- Measurability of `T.queryAt A r` in `ω`. -/
theorem measurable_queryAt (T : BlackBoxModelTest X Y B_train B_eval) {N_ℓ N_u : ℕ}
    (A : Algorithm X Y) (r : ℕ) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ T.queryAt A r ω) := by
  have htup := measurable_modelQueryLog_toTuple (X := X) (Y := Y) (r := r + 1)
  exact T.measurable_modelStepTrace_option A r
    (((measurable_pi_apply (Fin.last r)).comp (measurable_fst.comp htup)).prodMk
      ((measurable_pi_apply (Fin.last r)).comp
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).comp htup)))

/-- Measurability of `T.evalQueryAt A r` in `ω`. -/
theorem measurable_evalQueryAt (T : BlackBoxModelTest X Y B_train B_eval) {N_ℓ N_u : ℕ}
    (A : Algorithm X Y) (r : ℕ) :
    Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ T.evalQueryAt A r ω) := by
  have htup := measurable_modelQueryLog_toTuple (X := X) (Y := Y) (r := r + 1)
  exact T.measurable_modelStepTrace_option A r
    ((measurable_pi_apply (Fin.last r)).comp ((measurable_fst.comp measurable_snd).comp htup))

/-- Measurability of `T.output A` in `ω`. -/
theorem measurable_output (T : BlackBoxModelTest X Y B_train B_eval) {N_ℓ N_u : ℕ}
    (A : Algorithm X Y) : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ T.output A ω) := by
  refine measurable_to_bool ?_
  rw [show (fun ω : TestSample X Y N_ℓ N_u ↦ T.output A ω) ⁻¹' {true} =
      ⋃ r : ℕ, (fun ω ↦ modelStepTrace B_train B_eval T.step T.decide A ω r) ⁻¹'
        (Sum.inr '' {true}) by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, output_def, Set.mem_iUnion,
      Set.mem_image, exists_eq_left]
    refine ⟨fun h ↦ ⟨Nat.find (T.terminates A ω), ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    · cases htr : modelStepTrace B_train B_eval T.step T.decide A ω (Nat.find (T.terminates A ω))
      · rw [htr] at h; simp at h
      · rw [htr] at h; exact congrArg Sum.inr h.symm
    · have hle : Nat.find (T.terminates A ω) ≤ r := Nat.find_le (by rw [← hr]; simp)
      cases htr : modelStepTrace B_train B_eval T.step T.decide A ω
          (Nat.find (T.terminates A ω)) with
      | inl _ => have hspec := Nat.find_spec (T.terminates A ω); rw [htr] at hspec; simp at hspec
      | inr b =>
        have hprop := modelStepTrace_inr_of_le hle htr; rw [← hr] at hprop; cases hprop; rfl]
  exact MeasurableSet.iUnion fun r ↦
    (T.measurable_modelStepTrace A r) (MeasurableSet.inr_image (measurableSet_singleton true))
private theorem roundCount_add_one (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.roundCount A ω + 1 = Nat.find (T.terminates A ω) :=
  trace_roundCount_add_one ⟨ModelQueryLog.empty, rfl⟩ (T.terminates A ω)
private theorem modelStepTrace_eq_inl_of_le_roundCount
    (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) {k : ℕ} (hk : k ≤ T.roundCount A ω) :
    ∃ log : ModelQueryLog X Y k,
      modelStepTrace B_train B_eval T.step T.decide A ω k = Sum.inl log :=
  trace_eq_inl_of_lt_find (T.terminates A ω) (by have := T.roundCount_add_one A ω; omega)

/-- Every round `r < T.roundCount A ω` executes an active training query `some (D, ξ)`. -/
theorem queryAt_eq_some_of_lt_roundCount (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) {r : ℕ}
    (hr : r < T.roundCount A ω) : ∃ D ξ, T.queryAt A r ω = some (D, ξ) :=
  let ⟨log, hlog⟩ := T.modelStepTrace_eq_inl_of_le_roundCount A ω (Nat.succ_le_of_lt hr)
  ⟨log.data (Fin.last r), log.seed (Fin.last r), by rw [queryAt_def, hlog]⟩

/-- Every round `r < T.roundCount A ω` executes an active evaluation query `some U`. -/
theorem evalQueryAt_eq_some_of_lt_roundCount (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) {r : ℕ}
    (hr : r < T.roundCount A ω) : ∃ U, T.evalQueryAt A r ω = some U :=
  let ⟨log, hlog⟩ := T.modelStepTrace_eq_inl_of_le_roundCount A ω (Nat.succ_le_of_lt hr)
  ⟨log.evalSet (Fin.last r), by rw [evalQueryAt_def, hlog]⟩
private theorem queries_eq_of_modelStepTrace_inl (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) {k : ℕ}
    (hk : k ≤ T.roundCount A ω) {log : ModelQueryLog X Y k}
    (hlog : modelStepTrace B_train B_eval T.step T.decide A ω k = Sum.inl log) (j : Fin k) :
    T.queryAt A j.1 ω = some (log.data j, log.seed j) ∧
      T.evalQueryAt A j.1 ω = some (log.evalSet j) := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    rw [modelStepTrace_succ] at hlog
    cases hprev : modelStepTrace B_train B_eval T.step T.decide A ω k with
    | inr _ => simp [hprev] at hlog
    | inl log' =>
      simp only [hprev] at hlog; cases hstep : T.step k ω log' with
      | none => simp [hstep] at hlog
      | some p =>
        rcases p with ⟨D, U, ξ⟩; simp only [hstep] at hlog; split_ifs at hlog with hle; cases hlog
        refine Fin.lastCases ?_ (fun i ↦ by simpa using ih (Nat.le_of_succ_le hk) hprev i) j
        simp [queryAt_def, evalQueryAt_def, modelStepTrace_succ, hprev, hstep, ite_eq_left hle]

/-- Training queries over any subset of active rounds have total size at most `B_train`. -/
theorem sum_query_size_le_budget (T : BlackBoxModelTest X Y B_train B_eval) (hBt : 0 ≤ B_train)
    (hBe : 0 ≤ B_eval) (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u)
    (S : Finset ℕ) (hS : ∀ r ∈ S, r < T.roundCount A ω) :
    ∑ r ∈ S, (match T.queryAt A r ω with | some (D, _) => (D.1 : ℝ) | none => 0) ≤ B_train := by
  obtain ⟨log, hlog⟩ := T.modelStepTrace_eq_inl_of_le_roundCount A ω le_rfl
  refine (sum_le_of_lt_bound (fun j ↦ ((log.data j).1 : ℝ)) (fun r ↦ ?_) (fun j ↦ ?_) hS).trans ?_
  · cases T.queryAt A r ω with | none => exact le_rfl | some p => exact Nat.cast_nonneg p.1.1
  · rw [(T.queries_eq_of_modelStepTrace_inl A ω le_rfl hlog j).1]
  · rw [← Nat.cast_sum]; exact (modelStepTrace_budgets_le hBt hBe hlog).1

/-- Evaluation queries over any subset of active rounds have total size at most `B_eval`. -/
theorem sum_evalQuery_size_le_budget (T : BlackBoxModelTest X Y B_train B_eval)
    (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval) (A : Algorithm X Y) {N_ℓ N_u : ℕ}
    (ω : TestSample X Y N_ℓ N_u) (S : Finset ℕ) (hS : ∀ r ∈ S, r < T.roundCount A ω) :
    ∑ r ∈ S, (match T.evalQueryAt A r ω with | some U => (U.1 : ℝ) | none => 0) ≤ B_eval := by
  obtain ⟨log, hlog⟩ := T.modelStepTrace_eq_inl_of_le_roundCount A ω le_rfl
  refine (sum_le_of_lt_bound (fun j ↦ ((log.evalSet j).1 : ℝ))
    (fun r ↦ ?_) (fun j ↦ ?_) hS).trans ?_
  · cases T.evalQueryAt A r ω with | none => exact le_rfl | some U => exact Nat.cast_nonneg U.1
  · rw [(T.queries_eq_of_modelStepTrace_inl A ω le_rfl hlog j).2]
  · rw [← Nat.cast_sum]; exact (modelStepTrace_budgets_le hBt hBe hlog).2

/-- Combined training and evaluation queries over active rounds have size `≤ B_train + B_eval`. -/
theorem sum_train_and_eval_size_le_budget (T : BlackBoxModelTest X Y B_train B_eval)
    (hBt : 0 ≤ B_train) (hBe : 0 ≤ B_eval) (A : Algorithm X Y) {N_ℓ N_u : ℕ}
    (ω : TestSample X Y N_ℓ N_u) (S : Finset ℕ) (hS : ∀ r ∈ S, r < T.roundCount A ω) :
    ∑ r ∈ S, ((match T.queryAt A r ω with | some (D, _) => (D.1 : ℝ) | none => 0) +
       (match T.evalQueryAt A r ω with | some U => (U.1 : ℝ) | none => 0)) ≤
      B_train + B_eval := by
  rw [Finset.sum_add_distrib]; exact add_le_add
    (T.sum_query_size_le_budget hBt hBe A ω S hS) (T.sum_evalQuery_size_le_budget hBt hBe A ω S hS)

/-- Pointwise agreement of `A'` with `A` on all queried evaluation sets preserves round count,
queries, and binary output of `T`. -/
theorem output_congr_of_agree (T : BlackBoxModelTest X Y B_train B_eval)
    {A A' : Algorithm X Y} {N_ℓ N_u : ℕ} {ω : TestSample X Y N_ℓ N_u}
    (hagree : ∀ r < T.roundCount A ω, ∀ D U ξ,
      T.queryAt A r ω = some (D, ξ) → T.evalQueryAt A r ω = some U →
      (D.1 : ℝ) ≤ B_train → (U.1 : ℝ) ≤ B_eval →
      ∀ j : Fin U.1, A'.run D.1 D.2 ξ (U.2 j) = A.run D.1 D.2 ξ (U.2 j)) :
    T.roundCount A' ω = T.roundCount A ω ∧
      (∀ r < T.roundCount A ω, T.queryAt A' r ω = T.queryAt A r ω) ∧
      (∀ r < T.roundCount A ω, T.evalQueryAt A' r ω = T.evalQueryAt A r ω) ∧
      T.output A' ω = T.output A ω := by
  have htrace : ∀ m ≤ Nat.find (T.terminates A ω),
      modelStepTrace B_train B_eval T.step T.decide A' ω m =
        modelStepTrace B_train B_eval T.step T.decide A ω m := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih =>
      rw [modelStepTrace_succ, modelStepTrace_succ, ih (Nat.le_of_succ_le hm)]
      cases hprev : modelStepTrace B_train B_eval T.step T.decide A ω m with
      | inr b => rfl
      | inl log =>
        dsimp only; cases hstep : T.step m ω log with
        | none => rfl
        | some p =>
          rcases p with ⟨D, U, ξ⟩; dsimp only; split_ifs with hle
          · have hstep_eq : modelStepTrace B_train B_eval T.step T.decide A ω (m + 1) =
                Sum.inl (log.snoc D U ⟨U.1, fun j ↦ A.run D.1 D.2 ξ (U.2 j)⟩ ξ) := by
              rw [modelStepTrace_succ, hprev]; simp [hstep, ite_eq_left hle]
            have hm_lt : m < T.roundCount A ω := by
              rw [roundCount_def]; exact trace_lt_roundCount_of_inl (T.terminates A ω) _
                (Nat.lt_of_succ_le hm) hstep_eq
            have hD : (D.1 : ℝ) ≤ B_train := by
              linarith [hle.1, (Nat.cast_nonneg log.trainBudgetUsed : (0 : ℝ) ≤ _)]
            have hU : (U.1 : ℝ) ≤ B_eval := by
              linarith [hle.2, (Nat.cast_nonneg log.evalBudgetUsed : (0 : ℝ) ≤ _)]
            rw [show (fun j : Fin U.1 ↦ A'.run D.1 D.2 ξ (U.2 j)) =
              fun j : Fin U.1 ↦ A.run D.1 D.2 ξ (U.2 j) from funext fun j ↦ hagree m hm_lt D U ξ
                (by rw [queryAt_def, hstep_eq]; simp) (by rw [evalQueryAt_def, hstep_eq]; simp)
                hD hU j]
          · rfl
  obtain ⟨hrc, hq, hout⟩ :=
    trace_congr_summary (T.terminates A ω) (T.terminates A' ω) ⟨ModelQueryLog.empty, rfl⟩ htrace
  exact ⟨hrc, fun r hr ↦ by rw [queryAt_def, queryAt_def, hq r hr],
    fun r hr ↦ by rw [evalQueryAt_def, evalQueryAt_def, hq r hr], hout⟩

/-- Reconstructs the `r`-round `ModelQueryLog` from a transparent `QueryLog`. -/
def reconstructModelLog (step : ModelStepRule X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    {r : ℕ} → QueryLog X Y r → Option (ModelQueryLog X Y r)
  | 0, _ => some ModelQueryLog.empty
  | r + 1, log => match reconstructModelLog step ω ⟨fun i ↦ log.data i.castSucc,
      fun i ↦ log.model i.castSucc, fun i ↦ log.seed i.castSucc⟩ with
    | none => none
    | some mlog => match step r ω mlog with
      | none => none
      | some (D, U, ξ) => some (mlog.snoc D U ⟨U.1, fun j ↦ log.model (Fin.last r) (U.2 j)⟩ ξ)

/-- Stagewise query rule induced by a `BlackBoxModelTest` for embedding into `BlackBoxTest`. -/
noncomputable def toBlackBoxTestStep (step : ModelStepRule X Y) {N_ℓ N_u : ℕ} (r : ℕ)
    (ω : TestSample X Y N_ℓ N_u) (log : QueryLog X Y r) :
    Option (LabeledDataset X Y × Set.Icc (0 : ℝ) 1) :=
  match reconstructModelLog step ω log with
  | none => none
  | some mlog => match step r ω mlog with
    | none => none
    | some (D, U, ξ) => if (mlog.trainBudgetUsed + D.1 : ℝ) ≤ B_train ∧
        (mlog.evalBudgetUsed + U.1 : ℝ) ≤ B_eval then some (D, ξ) else none

/-- Final decision rule induced by a `BlackBoxModelTest` for embedding into `BlackBoxTest`. -/
def toBlackBoxTestDecide (step : ModelStepRule X Y) (decide : ModelDecideRule X Y)
    {N_ℓ N_u : ℕ} (r : ℕ) (ω : TestSample X Y N_ℓ N_u) (log : QueryLog X Y r) : Bool :=
  match reconstructModelLog step ω log with | none => false | some mlog => decide r ω mlog
private noncomputable abbrev embTrace (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (r : ℕ) :=
  stepTrace B_train (toBlackBoxTestStep (B_train := B_train) (B_eval := B_eval) T.step)
    (toBlackBoxTestDecide T.step T.decide) A ω r
private theorem stepTrace_toBlackBoxTest_eq (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (r : ℕ) :
    match modelStepTrace B_train B_eval T.step T.decide A ω r with
    | Sum.inl mlog => ∃ log : QueryLog X Y r, T.embTrace A ω r = Sum.inl log ∧
        reconstructModelLog T.step ω log = some mlog ∧ log.budgetUsed = mlog.trainBudgetUsed ∧
        (∀ i : Fin r, log.data i = mlog.data i ∧ log.seed i = mlog.seed i)
    | Sum.inr b => T.embTrace A ω r = Sum.inr b := by
  induction r with
  | zero => refine ⟨QueryLog.empty, rfl, rfl, rfl, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    rw [modelStepTrace_succ, embTrace, stepTrace_succ]
    cases hm : modelStepTrace B_train B_eval T.step T.decide A ω r with
    | inr _ => simp only [hm, embTrace] at ih; simp only [ih]
    | inl mlog =>
      simp only [hm] at ih; rcases ih with ⟨log, htr, hrec, hbud, hent⟩
      simp only [embTrace] at htr; simp only [htr, toBlackBoxTestStep, toBlackBoxTestDecide, hrec]
      cases hstep : T.step r ω mlog with
      | none => simp
      | some p =>
        rcases p with ⟨D, U, ξ⟩; dsimp only; split_ifs with hle
        · have hle_train : (log.budgetUsed + D.1 : ℝ) ≤ B_train := by rw [hbud]; exact hle.1
          simp only [ite_eq_left hle_train]; let log' := log.snoc D (A.run D.1 D.2 ξ) ξ
          refine ⟨log', rfl, ?_, by simp [log', hbud], fun i ↦ Fin.lastCases
            (by simp [log']) (fun j ↦ by simpa [log'] using hent j) i⟩
          simp [reconstructModelLog, hrec, hstep, log']
        · dsimp only

/-- Termination of `T.toBlackBoxTest` inherited from `T.terminates`. -/
theorem toBlackBoxTest_terminates (T : BlackBoxModelTest X Y B_train B_eval)
    {N_ℓ N_u : ℕ} (A : Algorithm X Y) (ω : TestSample X Y N_ℓ N_u) :
    ∃ r : ℕ, (stepTrace B_train
      (toBlackBoxTestStep (B_train := B_train) (B_eval := B_eval) T.step)
      (toBlackBoxTestDecide T.step T.decide) A ω r).isRight := by
  obtain ⟨r, hr⟩ := T.terminates A ω; refine ⟨r, ?_⟩
  have hsim := T.stepTrace_toBlackBoxTest_eq A ω r
  cases hm : modelStepTrace B_train B_eval T.step T.decide A ω r with
  | inl _ => rw [hm] at hr; simp at hr | inr _ => simp only [hm, embTrace] at hsim; rw [hsim]; simp
private theorem toBlackBoxTest_find_eq (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    Nat.find (T.toBlackBoxTest_terminates A ω) = Nat.find (T.terminates A ω) := by
  refine trace_find_congr (T.terminates A ω) (T.toBlackBoxTest_terminates A ω) fun m _ ↦ ?_
  have hsim := T.stepTrace_toBlackBoxTest_eq A ω m
  cases hm : modelStepTrace B_train B_eval T.step T.decide A ω m with
  | inl _ => simp only [hm, embTrace] at hsim; rcases hsim with ⟨_, htr, _⟩; rw [htr]; rfl
  | inr _ => simp only [hm, embTrace] at hsim; rw [hsim]; rfl
private theorem toBlackBoxTest_queryAt_aux (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) (r : ℕ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    (match T.embTrace A ω (r + 1) with
    | Sum.inl log => some (log.data (Fin.last r), log.seed (Fin.last r))
    | Sum.inr _ => none) = T.queryAt A r ω := by
  rw [queryAt_def]; have hsim := T.stepTrace_toBlackBoxTest_eq A ω (r + 1)
  cases hm : modelStepTrace B_train B_eval T.step T.decide A ω (r + 1) with
  | inr _ => simp only [hm] at hsim; rw [hsim]
  | inl _ => simp only [hm] at hsim; rcases hsim with ⟨_, htr, _, _, hent⟩
             rw [htr]; exact congrArg some (Prod.ext (hent (Fin.last r)).1 (hent (Fin.last r)).2)
private theorem toBlackBoxTest_output_aux (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    sumBool (T.embTrace A ω (Nat.find (T.toBlackBoxTest_terminates A ω))) = T.output A ω := by
  rw [output_def, T.toBlackBoxTest_find_eq A ω]
  have hsim := T.stepTrace_toBlackBoxTest_eq A ω (Nat.find (T.terminates A ω))
  have hspec := Nat.find_spec (T.terminates A ω)
  cases hm : modelStepTrace B_train B_eval T.step T.decide A ω (Nat.find (T.terminates A ω)) with
  | inl _ => rw [hm] at hspec; simp at hspec | inr _ => simp only [hm] at hsim; rw [hsim]; rfl

/-- Canonical embedding of `T` into a transparent-model black-box test with budget `B_train`. -/
noncomputable def toBlackBoxTest (T : BlackBoxModelTest X Y B_train B_eval) :
    BlackBoxTest X Y B_train where
  step := toBlackBoxTestStep (B_train := B_train) (B_eval := B_eval) T.step
  decide := toBlackBoxTestDecide T.step T.decide
  terminates := T.toBlackBoxTest_terminates
  measurable_roundCount := by
    intro _ _ A; exact measurable_of_eq (T.measurable_roundCount A) fun ω ↦
      by rw [roundCount_def, T.toBlackBoxTest_find_eq A ω]
  measurable_queryAt := by
    intro _ _ A r; exact measurable_of_eq (T.measurable_queryAt A r) fun ω ↦
      (T.toBlackBoxTest_queryAt_aux A r ω).symm
  measurable_output := by
    intro _ _ A; exact measurable_of_eq (T.measurable_output A) fun ω ↦
      (T.toBlackBoxTest_output_aux A ω).symm

/-- `T.toBlackBoxTest` has the same round count as `T`. -/
theorem toBlackBoxTest_roundCount (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.toBlackBoxTest.roundCount A ω = T.roundCount A ω :=
  congrArg (· - 1) (T.toBlackBoxTest_find_eq A ω)

/-- `T.toBlackBoxTest` issues the same training queries as `T`. -/
theorem toBlackBoxTest_queryAt (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) (r : ℕ) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.toBlackBoxTest.queryAt A r ω = T.queryAt A r ω := T.toBlackBoxTest_queryAt_aux A r ω

/-- `T.toBlackBoxTest` produces the exact same binary output as `T`. -/
theorem toBlackBoxTest_output (T : BlackBoxModelTest X Y B_train B_eval)
    (A : Algorithm X Y) {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) :
    T.toBlackBoxTest.output A ω = T.output A ω := T.toBlackBoxTest_output_aux A ω
end BlackBoxModelTest
end BlackBoxModelTests

/-- Rejection probability
$\mathbb{P}_P\{\hat{T}(\mathcal{A}, \mathcal{D}_\ell, \mathcal{D}_u) = 1\}$ of a black-box test
with black-box models. -/
noncomputable def modelTestPower {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    (P : Measure (X × Y)) (N_ℓ N_u : ℕ) : ℝ :=
  (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true}

theorem modelTestPower_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    (P : Measure (X × Y)) (N_ℓ N_u : ℕ) :
    modelTestPower T A P N_ℓ N_u = (testMeasure P N_ℓ N_u).real {ω | T.output A ω = true} := by rfl

@[simp] theorem toBlackBoxTest_testPower_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    (P : Measure (X × Y)) (N_ℓ N_u : ℕ) :
    testPower T.toBlackBoxTest A P N_ℓ N_u = modelTestPower T A P N_ℓ N_u := by
  simp only [testPower_def, modelTestPower_def, T.toBlackBoxTest_output]

/-- Assumption-free validity at level $\alpha$ for a black-box test with black-box models. -/
def IsModelAssumpFreeValid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} (T : BlackBoxModelTest X Y B_train B_eval) (n : ℕ) (hn : 1 ≤ n)
    (ε δ α : ℝ) : Prop :=
  ∀ (P : Measure (X × Y)) [IsProbabilityMeasure P] (A : Algorithm X Y),
    A.IsSymmetric → ¬ IsAlgStable A P hn ε δ → ∀ N_ℓ N_u : ℕ, modelTestPower T A P N_ℓ N_u ≤ α

theorem isModelAssumpFreeValid_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} (T : BlackBoxModelTest X Y B_train B_eval) (n : ℕ) (hn : 1 ≤ n)
    (ε δ α : ℝ) :
    IsModelAssumpFreeValid T n hn ε δ α =
      (∀ (P : Measure (X × Y)) [IsProbabilityMeasure P] (A : Algorithm X Y),
        A.IsSymmetric → ¬ IsAlgStable A P hn ε δ →
        ∀ N_ℓ N_u : ℕ, modelTestPower T A P N_ℓ N_u ≤ α) := by rfl

@[simp, grind =] theorem isModelAssumpFreeValid_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {B_train B_eval : ℝ} (T : BlackBoxModelTest X Y B_train B_eval)
    (n : ℕ) (hn : 1 ≤ n) (ε δ α : ℝ) :
    IsModelAssumpFreeValid T n hn ε δ α ↔
      ∀ (P : Measure (X × Y)) [IsProbabilityMeasure P] (A : Algorithm X Y),
        A.IsSymmetric → ¬ IsAlgStable A P hn ε δ →
        ∀ N_ℓ N_u : ℕ, modelTestPower T A P N_ℓ N_u ≤ α := by rfl

/-- Assumption-free validity of `T` transfers directly to `T.toBlackBoxTest`. -/
theorem IsModelAssumpFreeValid.toBlackBoxTest {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} {T : BlackBoxModelTest X Y B_train B_eval} {n : ℕ} {hn : 1 ≤ n}
    {ε δ α : ℝ} (hT : IsModelAssumpFreeValid T n hn ε δ α) :
    IsAssumpFreeValid T.toBlackBoxTest n hn ε δ α := by
  rw [isAssumpFreeValid_iff]
  intro P _ A hsym huns N_ℓ N_u
  rw [toBlackBoxTest_testPower_eq]
  exact hT P A hsym huns N_ℓ N_u

/-- Training-and-evaluation feature-avoiding event $\widetilde{\mathcal{E}}_x$: across all active
rounds of `T`, feature $x \in \mathcal{X}$ appears neither in any training dataset
$\mathcal{D}^{(r)}_\ell$ nor in any evaluation set $\mathcal{X}^{(r)}$. -/
def eventAvoidXEval {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (x : X) : Prop :=
  (∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) → ∀ i : Fin D.1, (D.2 i).1 ≠ x) ∧
    ∀ r < T.roundCount A ω, ∀ U, T.evalQueryAt A r ω = some U → ∀ j : Fin U.1, U.2 j ≠ x

theorem eventAvoidXEval_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (x : X) :
    eventAvoidXEval T A ω x =
      ((∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
          ∀ i : Fin D.1, (D.2 i).1 ≠ x) ∧
        ∀ r < T.roundCount A ω, ∀ U, T.evalQueryAt A r ω = some U →
          ∀ j : Fin U.1, U.2 j ≠ x) := by rfl

@[simp, grind =] theorem eventAvoidXEval_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B_train B_eval : ℝ} (T : BlackBoxModelTest X Y B_train B_eval) (A : Algorithm X Y)
    {N_ℓ N_u : ℕ} (ω : TestSample X Y N_ℓ N_u) (x : X) :
    eventAvoidXEval T A ω x ↔
      (∀ r < T.roundCount A ω, ∀ D ξ, T.queryAt A r ω = some (D, ξ) →
          ∀ i : Fin D.1, (D.2 i).1 ≠ x) ∧
        ∀ r < T.roundCount A ω, ∀ U, T.evalQueryAt A r ω = some U →
          ∀ j : Fin U.1, U.2 j ≠ x := by rfl

end Papers.arxiv_2405_15107
