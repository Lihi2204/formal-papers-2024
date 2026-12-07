module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Bounding the Optimal Number
   of Policies for Robust K-Adaptability", arXiv:2409.12630, https://arxiv.org/abs/2409.12630v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12630.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.ZeroOneILP
public import Mathlib.Basic.Real.Basic

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Implicit 0--1 ILP Finite Uncertainty Representation and $\mathrm{coNP}$-Hardness

Formalizes the `README.md#formalization-notes` counter-complexity result for `main.tex:840` of
Jannis Kurtz, *"Bounding the Optimal Number of Policies for Robust K-Adaptability"*,
`arXiv:2409.12630v3`: when the second-stage feasible set
`Y = {y ∈ {0, 1}^d | A y ≤ b}` is specified implicitly by a 0--1 integer linear program rather than
an explicit finite table, deciding `k`-equivalence (`twoStageImplicitVal = kAdaptImplicitVal`) is
$\mathrm{coNP}$-hard via a polynomial-time many-one reduction from `zeroOneILPLanguageᶜ`.

## Main declarations

- **Implicit carrier, embedding, & encoding**: `ImplicitILPKROInstance`, `implicitCell`,
  `twoStageImplicitVal`, `kAdaptImplicitVal`, `kEquivImplicitLanguage`, `unconstrainedSys`,
  `twoStageConstrOptVal_implicitILP`, `kAdaptConstrOptVal_implicitILP`, `encodeImplicitILPKRO`,
  `encodeImplicitILPKRODecision`.
- **$\mathrm{coNP}$-hardness reduction (`README.md#formalization-notes`)**:
  `zeroOneILPComplToImplicitKRO`,
  `zeroOneILPComplToImplicitKRO_mem_iff`, `computableInPolyTime_zeroOneILPComplToImplicitKRO`,
  `polyTimeManyOneReducible_zeroOneILPCompl_kEquivImplicit`,
  `forall_compl_inNP_reducible_kEquivImplicit`, `inNP_compl_zeroOneILP_of_inNP_kEquivImplicit`,
  `inP_zeroOneILP_of_inP_kEquivImplicit`.

## Source correspondence

- Section 5.1 (Theorem 29, `main.tex:816-845`) and
  `README.md#formalization-notes`.

## Formalization Notes

- `main.tex:840` (Theorem 29): implicit 0--1 ILP representation makes `k`-equivalence
  $\mathrm{coNP}$-hard (`forall_compl_inNP_reducible_kEquivImplicit`); `InNP` requires explicit
  finite `X, Y, U` tables (`Papers.arxiv_2409_12630.FiniteUncertainty`).
-/

public section

namespace Papers.arxiv_2409_12630

open scoped BigOperators Finset Matrix RealInnerProductSpace
open Computability

/-! ### Helper Lemmas -/

section Helpers

private lemma prodList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have hL : ea a₁ = ea a₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getLeft?) h
  have hR : eb b₁ = eb b₂ := by
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]
      using congrArg (List.filterMap Sum.getRight?) h
  exact Prod.ext (ha hL) (hb hR)

private lemma unaryUnit_inj : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa [length_unaryUnit] using congrArg List.length h

private lemma getElem?_flatMap_const_fu {α β : Type*} (xs : List α) (f : α → List β) (k : ℕ)
    (hlen : ∀ x ∈ xs, (f x).length = k) {i j : ℕ} (hi : i < xs.length) (hj : j < k) :
    (xs.flatMap f)[i * k + j]? = (f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : (f x).length = k := hlen x List.mem_cons_self
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      exact List.getElem?_append_left (hx ▸ hj)
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show (i' + 1) * k + j = (f x).length + (i' * k + j) by rw [hx, Nat.succ_mul]; omega,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun y hy ↦ hlen y (List.mem_cons_of_mem x hy)) hi'

private lemma of_encode_eq_fu {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g) (heq : ∀ x, eb (f x) = g x) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section PolyComb
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end PolyComb

end Helpers

/-! ### Implicit 0--1 ILP Representation and `coNP`-Hardness (`README.md#formalization-notes`) -/

section ImplicitILPCoNP

/-- Implicit `(2RO)`/`(k-ARO)` instance where `X = {0}`, `Y = {y ∈ {0, 1}^d | A y ≤ b}` is
specified implicitly by `ilp : ZeroOneILPInstance`, `U` is a finite list of integer scenarios
`scenarios : Fin numScenarios → Fin ilp.d → ℤ`, and `g(y, ξ) = -⟪y, ξ⟫`. -/
structure ImplicitILPKROInstance where
  /-- Implicit 0--1 ILP feasible set `Y = {y ∈ {0, 1}^d | A y ≤ b}`. -/
  ilp : ZeroOneILPInstance
  /-- Number of uncertainty scenarios. -/
  numScenarios : ℕ
  /-- Integer scenario vectors `ξ^1, ..., ξ^t ∈ ℤ^d`. -/
  scenarios : Fin numScenarios → Fin ilp.d → ℤ

/-- Extensionality for `ImplicitILPKROInstance`. -/
@[ext] theorem ImplicitILPKROInstance.ext {I₁ I₂ : ImplicitILPKROInstance}
    (hilp : I₁.ilp = I₂.ilp) (hn : I₁.numScenarios = I₂.numScenarios)
    (hs : HEq I₁.scenarios I₂.scenarios) : I₁ = I₂ := by
  cases I₁; cases I₂; simp only at hilp hn hs; subst hilp; subst hn; cases hs; rfl

/-- Decision carrier `(inst, k)` for implicit 0--1 ILP `k`-equivalence. -/
abbrev ImplicitILPKRODecisionInstance : Type := ImplicitILPKROInstance × ℕ

/-- Extended-real objective `-⟪y, ξ⟫` for an `ImplicitILPKROInstance`. -/
noncomputable def implicitCell (inst : ImplicitILPKROInstance)
    (y : Fin inst.ilp.d → ℤ) (iξ : Fin inst.numScenarios) : EReal :=
  ((-∑ j : Fin inst.ilp.d, (y j : ℝ) * (inst.scenarios iξ j : ℝ)) : EReal)

lemma implicitCell_def (inst : ImplicitILPKROInstance)
    (y : Fin inst.ilp.d → ℤ) (iξ : Fin inst.numScenarios) :
    implicitCell inst y iξ =
      ((-∑ j : Fin inst.ilp.d, (y j : ℝ) * (inst.scenarios iξ j : ℝ)) : EReal) := by
  let _ := inst.ilp
  simp only [implicitCell]

/-- Two-stage value `sup_{iξ} inf_{y ∈ Y} -⟪y, ξ_{iξ}⟫` for `ImplicitILPKROInstance`. -/
noncomputable def twoStageImplicitVal (inst : ImplicitILPKROInstance) : EReal :=
  ⨆ iξ : Fin inst.numScenarios,
    ⨅ (y : Fin inst.ilp.d → ℤ) (_ : IsZeroOneILPSolution inst.ilp y), implicitCell inst y iξ

/-- `k`-adaptability value `inf_{y^1,...,y^k ∈ Y} sup_{iξ} inf_i -⟪y^i, ξ_{iξ}⟫`. -/
noncomputable def kAdaptImplicitVal (inst : ImplicitILPKROInstance) (k : ℕ) : EReal :=
  ⨅ (ys : Fin k → (Fin inst.ilp.d → ℤ)) (_ : ∀ i, IsZeroOneILPSolution inst.ilp (ys i)),
    ⨆ iξ : Fin inst.numScenarios, ⨅ i : Fin k, implicitCell inst (ys i) iξ

/-- Two-stage value never exceeds `k`-adaptability value on `ImplicitILPKROInstance`. -/
theorem twoStageImplicitVal_le_kAdaptImplicitVal (inst : ImplicitILPKROInstance) (k : ℕ) :
    twoStageImplicitVal inst ≤ kAdaptImplicitVal inst k := by
  let _ := inst.ilp
  exact le_iInf fun ys ↦ le_iInf fun hys ↦ iSup_mono fun _ ↦
    le_iInf fun i ↦ (iInf_le _ (ys i)).trans (iInf_le _ (hys i))

/-- Decision language for `k`-equivalence on implicit 0--1 ILP instances. -/
def kEquivImplicitLanguage : Set ImplicitILPKRODecisionInstance :=
  {I | twoStageImplicitVal I.1 = kAdaptImplicitVal I.1 I.2}

lemma kEquivImplicitLanguage_def :
    kEquivImplicitLanguage = {I : ImplicitILPKRODecisionInstance |
      twoStageImplicitVal I.1 = kAdaptImplicitVal I.1 I.2} := by
  simp only [kEquivImplicitLanguage]

@[simp]
lemma mem_kEquivImplicitLanguage_iff {I : ImplicitILPKRODecisionInstance} :
    I ∈ kEquivImplicitLanguage ↔ twoStageImplicitVal I.1 = kAdaptImplicitVal I.1 I.2 :=
  kEquivImplicitLanguage_def ▸ Iff.rfl

/-- Canonical vacuous `AffineConstrSystem` (`m = 0`) on `Fin 1 × (Fin d → ℤ) × EuclidVec d`. -/
noncomputable def unconstrainedSys (d : ℕ) : AffineConstrSystem 1 d d 0 :=
  ⟨0, fun _ ↦ 0, 0, fun _ ↦ 0, Fin.elim0, 0⟩

lemma unconstrainedSys_def (d : ℕ) :
    unconstrainedSys d = ⟨0, fun _ ↦ 0, 0, fun _ ↦ 0, Fin.elim0, 0⟩ := by
  simp only [unconstrainedSys]

private lemma constrObj_unconstrainedSys (inst : ImplicitILPKROInstance)
    (y : Fin inst.ilp.d → ℤ) (iξ : Fin inst.numScenarios) :
    constrObj (fun _ y ξ ↦ -⟪intToEuclid y, ξ⟫) (unconstrainedSys inst.ilp.d)
      (0 : EuclidVec 1) y (intToEuclid (inst.scenarios iξ)) = implicitCell inst y iξ := by
  have hfeas : (unconstrainedSys inst.ilp.d).IsFeasible 0 y (intToEuclid (inst.scenarios iξ)) := by
    rw [AffineConstrSystem.isFeasible_iff]
    intro l; exact Fin.elim0 l
  rw [constrObj_of_isFeasible hfeas, implicitCell_def]
  congr 1; rw [PiLp.inner_apply, neg_inj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, intToEuclid_apply, mul_comm]

/-- Equivalence between `twoStageImplicitVal` and `twoStageConstrOptVal` over
`Y = {y | IsZeroOneILPSolution inst.ilp y}`. -/
theorem twoStageConstrOptVal_implicitILP (inst : ImplicitILPKROInstance) :
    twoStageConstrOptVal {(0 : EuclidVec 1)}
      (Set.range fun iξ ↦ intToEuclid (inst.scenarios iξ))
      (fun _ ↦ {y | IsZeroOneILPSolution inst.ilp y})
      (constrObj (fun _ y ξ ↦ -⟪intToEuclid y, ξ⟫) (unconstrainedSys inst.ilp.d)) =
      twoStageImplicitVal inst := by
  rw [twoStageConstrOptVal_def, iInf_singleton,
    twoStageConstrInnerVal_def, iSup_range, twoStageImplicitVal]
  refine iSup_congr fun iξ ↦ iInf_congr fun y ↦ iInf_congr fun _ ↦ ?_
  exact constrObj_unconstrainedSys inst y iξ

/-- Equivalence between `kAdaptImplicitVal` and `kAdaptConstrOptVal` over
`Y = {y | IsZeroOneILPSolution inst.ilp y}`. -/
theorem kAdaptConstrOptVal_implicitILP (inst : ImplicitILPKROInstance) (k : ℕ) :
    kAdaptConstrOptVal {(0 : EuclidVec 1)}
      (Set.range fun iξ ↦ intToEuclid (inst.scenarios iξ))
      (fun _ ↦ {y | IsZeroOneILPSolution inst.ilp y})
      (constrObj (fun _ y ξ ↦ -⟪intToEuclid y, ξ⟫) (unconstrainedSys inst.ilp.d)) k =
      kAdaptImplicitVal inst k := by
  rw [kAdaptConstrOptVal_def, iInf_singleton,
    kAdaptConstrInnerVal_def, kAdaptImplicitVal]
  refine iInf_congr fun ys ↦ iInf_congr fun _ ↦ ?_
  rw [iSup_range]
  exact iSup_congr fun iξ ↦ iInf_congr fun i ↦ constrObj_unconstrainedSys inst (ys i) iξ

namespace ImplicitILPKROInstance

/-- Row-major integer entries of `inst.scenarios` of length `inst.numScenarios * inst.ilp.d`. -/
def scenarioEntries (inst : ImplicitILPKROInstance) : List ℤ :=
  (List.finRange inst.numScenarios).flatMap fun iξ ↦
    (List.finRange inst.ilp.d).map fun j ↦ inst.scenarios iξ j

lemma scenarioEntries_def (inst : ImplicitILPKROInstance) :
    inst.scenarioEntries = (List.finRange inst.numScenarios).flatMap fun iξ ↦
      (List.finRange inst.ilp.d).map fun j ↦ inst.scenarios iξ j := by
  let _ := inst.numScenarios
  simp only [scenarioEntries]

@[simp] lemma length_scenarioEntries (inst : ImplicitILPKROInstance) :
    inst.scenarioEntries.length = inst.numScenarios * inst.ilp.d := by
  let _ := inst.numScenarios
  simp [scenarioEntries_def, List.length_flatMap, List.map_const']

/-- Sign bits of `inst.scenarioEntries`. -/
def scenarioSigns (inst : ImplicitILPKROInstance) : List Bool :=
  inst.scenarioEntries.map fun z ↦ decide (z < 0)

lemma scenarioSigns_def (inst : ImplicitILPKROInstance) :
    inst.scenarioSigns = inst.scenarioEntries.map fun z ↦ decide (z < 0) := by
  let _ := inst.numScenarios
  simp only [scenarioSigns]

@[simp] lemma length_scenarioSigns (inst : ImplicitILPKROInstance) :
    inst.scenarioSigns.length = inst.numScenarios * inst.ilp.d := by
  let _ := inst.numScenarios; simp [scenarioSigns_def]

/-- Natural-number magnitudes of `inst.scenarioEntries`. -/
def scenarioMags (inst : ImplicitILPKROInstance) : List ℕ := inst.scenarioEntries.map Int.natAbs

lemma scenarioMags_def (inst : ImplicitILPKROInstance) :
    inst.scenarioMags = inst.scenarioEntries.map Int.natAbs := by
  let _ := inst.numScenarios
  simp only [scenarioMags]

@[simp] lemma length_scenarioMags (inst : ImplicitILPKROInstance) :
    inst.scenarioMags.length = inst.numScenarios * inst.ilp.d := by
  let _ := inst.numScenarios; simp [scenarioMags_def]

end ImplicitILPKROInstance

/-- Finite alphabet for `encodeImplicitILPKRO`. -/
abbrev ImplicitILPKROAlphabet : Type := (ZeroOneILPAlphabet ⊕ Unit) ⊕ (Bool ⊕ Bool)

/-- Canonical encoding of `ImplicitILPKROInstance`. -/
def encodeImplicitILPKRO (inst : ImplicitILPKROInstance) : List ImplicitILPKROAlphabet :=
  encodeProdList (encodeProdList encodeZeroOneILP unaryUnit)
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    ((inst.ilp, inst.numScenarios), (inst.scenarioSigns, inst.scenarioMags.flatMap encodeUnaryNat))

lemma encodeImplicitILPKRO_def (inst : ImplicitILPKROInstance) :
    encodeImplicitILPKRO inst =
      encodeProdList (encodeProdList encodeZeroOneILP unaryUnit)
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
        ((inst.ilp, inst.numScenarios),
          (inst.scenarioSigns, inst.scenarioMags.flatMap encodeUnaryNat)) := by
  let _ := inst.ilp
  simp only [encodeImplicitILPKRO]

/-- `encodeImplicitILPKRO` is injective on `ImplicitILPKROInstance`. -/
theorem encodeImplicitILPKRO_injective : Function.Injective encodeImplicitILPKRO := by
  intro I₁ I₂ h
  have hinj := prodList_inj (prodList_inj encodeZeroOneILP_injective unaryUnit_inj)
    (prodList_inj Function.injective_id Function.injective_id) h
  rcases I₁ with ⟨ilp₁, nu₁, s₁⟩; rcases I₂ with ⟨ilp₂, nu₂, s₂⟩
  simp only [Prod.mk.injEq] at hinj
  rcases hinj with ⟨⟨hilp, rfl⟩, ⟨hsigns, hmagBits⟩⟩
  subst hilp
  have hent : (ImplicitILPKROInstance.mk ilp₁ nu₁ s₁).scenarioEntries =
      (ImplicitILPKROInstance.mk ilp₁ nu₁ s₂).scenarioEntries := by
    refine List.ext_getElem (by simp) fun idx hk₁ hk₂ ↦ ?_
    have hs := congrArg (fun L : List Bool ↦ L[idx]?) hsigns
    have hm := congrArg (fun L : List Bool ↦ nthUnaryToken L idx) hmagBits
    rw [nthUnaryToken_flatMap_encodeUnaryNat, nthUnaryToken_flatMap_encodeUnaryNat] at hm
    simp only [ImplicitILPKROInstance.scenarioSigns_def, ImplicitILPKROInstance.scenarioMags_def,
      List.getElem?_map, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂,
      Option.map_some, Option.some.injEq, List.getD_eq_getElem?_getD, Option.getD_some] at hs hm
    by_cases hneg : (ImplicitILPKROInstance.mk ilp₁ nu₁ s₁).scenarioEntries[idx] < 0
    · have : (ImplicitILPKROInstance.mk ilp₁ nu₁ s₂).scenarioEntries[idx] < 0 := by
        simpa [hneg] using hs
      omega
    · have : ¬ (ImplicitILPKROInstance.mk ilp₁ nu₁ s₂).scenarioEntries[idx] < 0 := by
        simpa [hneg] using hs
      omega
  congr 1; funext iξ j
  have h1 := getElem?_flatMap_const_fu (List.finRange nu₁)
    (fun a ↦ (List.finRange ilp₁.d).map fun b ↦ s₁ a b) ilp₁.d (by simp)
    (i := iξ.1) (j := j.1) (by simp) j.2
  have h2 := getElem?_flatMap_const_fu (List.finRange nu₁)
    (fun a ↦ (List.finRange ilp₁.d).map fun b ↦ s₂ a b) ilp₁.d (by simp)
    (i := iξ.1) (j := j.1) (by simp) j.2
  have hget := congrArg (fun L : List ℤ ↦ L[iξ.1 * ilp₁.d + j.1]?) hent
  rw [ImplicitILPKROInstance.scenarioEntries_def, ImplicitILPKROInstance.scenarioEntries_def,
    h1, h2] at hget
  simpa [iξ.2, j.2] using hget

/-- Canonical encoding of `ImplicitILPKRODecisionInstance`. -/
def encodeImplicitILPKRODecision :
    ImplicitILPKRODecisionInstance → List (ImplicitILPKROAlphabet ⊕ Unit) :=
  encodeProdList encodeImplicitILPKRO unaryUnit

lemma encodeImplicitILPKRODecision_def (I : ImplicitILPKRODecisionInstance) :
    encodeImplicitILPKRODecision I = encodeProdList encodeImplicitILPKRO unaryUnit I := by
  simp only [encodeImplicitILPKRODecision]

/-- `encodeImplicitILPKRODecision` is injective. -/
theorem encodeImplicitILPKRODecision_injective :
    Function.Injective encodeImplicitILPKRODecision :=
  prodList_inj encodeImplicitILPKRO_injective unaryUnit_inj

/-- Polynomial-time reduction from `zeroOneILPLanguageᶜ` (`coNP`-complete) to
`kEquivImplicitLanguage`: adds `z₀ + z₁ ≤ 1` and `A y + M z₀ + M z₁ ≤ b + M` with
`M_i = (I.b i).natAbs`, `U = {e_d, e_{d+1}}`, `k = 1`. -/
def zeroOneILPComplToImplicitKRO (I : ZeroOneILPInstance) : ImplicitILPKRODecisionInstance :=
  let ilp' : ZeroOneILPInstance :=
    { m := I.m + 1
      d := I.d + 2
      A := Matrix.of fun i j ↦
        if hi : i.1 < I.m then
          if hj : j.1 < I.d then I.A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else (I.b ⟨i.1, hi⟩).natAbs
        else
          if j.1 < I.d then 0 else 1
      b := fun i ↦
        if hi : i.1 < I.m then I.b ⟨i.1, hi⟩ + (I.b ⟨i.1, hi⟩).natAbs else 1 }
  ({ ilp := ilp'
     numScenarios := 2
     scenarios := fun iξ j ↦
       if (iξ.1 = 0 ∧ j.1 = I.d) ∨ (iξ.1 = 1 ∧ j.1 = I.d + 1) then 1 else 0 }, 1)

theorem zeroOneILPComplToImplicitKRO_mem_iff (I : ZeroOneILPInstance) :
    zeroOneILPComplToImplicitKRO I ∈ kEquivImplicitLanguage ↔ I ∈ zeroOneILPLanguageᶜ := by
  let ilp' : ZeroOneILPInstance :=
    { m := I.m + 1
      d := I.d + 2
      A := Matrix.of fun i j ↦
        if hi : i.1 < I.m then
          if hj : j.1 < I.d then I.A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else (I.b ⟨i.1, hi⟩).natAbs
        else
          if j.1 < I.d then 0 else 1
      b := fun i ↦
        if hi : i.1 < I.m then I.b ⟨i.1, hi⟩ + (I.b ⟨i.1, hi⟩).natAbs else 1 }
  let inst : ImplicitILPKROInstance :=
    { ilp := ilp'
      numScenarios := 2
      scenarios := fun iξ j ↦
        if (iξ.1 = 0 ∧ j.1 = I.d) ∨ (iξ.1 = 1 ∧ j.1 = I.d + 1) then 1 else 0 }
  have hpair : zeroOneILPComplToImplicitKRO I = (inst, 1) := by
    simp only [zeroOneILPComplToImplicitKRO, ilp', inst]
  rw [hpair, mem_kEquivImplicitLanguage_iff, Set.mem_compl_iff, mem_zeroOneILPLanguage_iff]
  have hcell (w : Fin (I.d + 2) → ℤ) (iξ : Fin 2) :
      implicitCell inst w iξ =
        ((-((if iξ.1 = 0 then w ⟨I.d, by omega⟩ else w ⟨I.d + 1, by omega⟩) : ℤ) : ℝ) : EReal) := by
    rw [implicitCell_def]; dsimp only [inst, ilp']
    fin_cases iξ
    · rw [Finset.sum_eq_single ⟨I.d, by omega⟩]
      · simp
      · intro j _ hj; have : j.1 ≠ I.d := fun h ↦ hj (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single ⟨I.d + 1, by omega⟩]
      · simp
      · intro j _ hj; have : j.1 ≠ I.d + 1 := fun h ↦ hj (Fin.ext h); simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hrow_iff (w : Fin (I.d + 2) → ℤ) :
      IsZeroOneILPSolution ilp' w ↔
        (∀ j, w j = 0 ∨ w j = 1) ∧
        w ⟨I.d, by omega⟩ + w ⟨I.d + 1, by omega⟩ ≤ 1 ∧
        ∀ i : Fin I.m,
          (∑ j : Fin I.d, I.A i j * w ⟨j.1, by omega⟩) +
            ((I.b i).natAbs : ℤ) * (w ⟨I.d, by omega⟩ + w ⟨I.d + 1, by omega⟩) ≤
            I.b i + ((I.b i).natAbs : ℤ) := by
    rw [isZeroOneILPSolution_iff]; refine and_congr_right fun _ ↦ ?_
    have hsplit (f : Fin (I.d + 2) → ℤ) :
        (∑ j : Fin (I.d + 2), f j) =
          (∑ j : Fin I.d, f ⟨j.1, by omega⟩) + f ⟨I.d, by omega⟩ + f ⟨I.d + 1, by omega⟩ := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; rfl
    constructor
    · intro hle
      have hm := hle ⟨I.m, Nat.lt_succ_self I.m⟩
      dsimp only [ilp'] at hm; rw [hsplit] at hm
      have hd0 : ¬ I.d < I.d := Nat.lt_irrefl _
      have hd1 : ¬ I.d + 1 < I.d := by omega
      simp only [Matrix.of_apply, Nat.lt_irrefl, ↓reduceDIte, hd0, hd1, ↓reduceIte,
        one_mul] at hm
      have hz : (∑ j : Fin I.d, (if j.1 < I.d then (0 : ℤ) else 1) * w ⟨j.1, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [j.2]
      rw [hz, zero_add] at hm
      refine ⟨hm, fun i ↦ ?_⟩
      have hi := hle ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      dsimp only [ilp'] at hi; rw [hsplit] at hi
      simp only [Matrix.of_apply, i.2, ↓reduceDIte, hd0, hd1, Fin.is_lt, Fin.eta,
        show Fin.mk i.1 i.2 = i from rfl] at hi
      linarith
    · rintro ⟨h1, hrows⟩ i
      dsimp only [ilp']; rw [hsplit]
      have hd0 : ¬ I.d < I.d := Nat.lt_irrefl _
      have hd1 : ¬ I.d + 1 < I.d := by omega
      by_cases hi : i.1 < I.m
      · simp only [Matrix.of_apply, hi, ↓reduceDIte, hd0, hd1, Fin.is_lt, Fin.eta]
        have := hrows ⟨i.1, hi⟩; linarith
      · have hm_eq : ilp'.m = I.m + 1 := rfl
        have hi_eq : i.1 = I.m := by have : i.1 < I.m + 1 := hm_eq ▸ i.2; omega
        simp only [Matrix.of_apply, hi, ↓reduceDIte, hd0, hd1, ↓reduceIte, one_mul]
        have hz : (∑ j : Fin I.d, (if j.1 < I.d then (0 : ℤ) else 1) * w ⟨j.1, by omega⟩) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by simp [j.2]
        rw [hz, zero_add]; exact h1
  have h0_feas : IsZeroOneILPSolution ilp' (fun _ ↦ 0) :=
    (hrow_iff _).mpr ⟨fun _ ↦ Or.inl rfl, by norm_num, fun i ↦ by
      simp only [mul_zero, Finset.sum_const_zero, add_zero]; omega⟩
  have hk1 : kAdaptImplicitVal inst 1 = (0 : EReal) := by
    refine le_antisymm ((iInf_le _ (fun _ _ ↦ 0)).trans ((iInf_le _ (fun _ ↦ h0_feas)).trans
        (iSup_le fun iξ ↦ (iInf_le _ 0).trans ?_)))
      (le_iInf fun ys ↦ le_iInf fun hys ↦ ?_)
    · change implicitCell inst (fun _ ↦ 0) iξ ≤ 0
      rw [hcell _ iξ]; split_ifs <;> simp
    · have hys0 : IsZeroOneILPSolution ilp' (ys 0) := hys 0
      obtain ⟨hbin, hz1, _⟩ := (hrow_iff (ys 0)).mp hys0
      rcases hbin ⟨I.d, by omega⟩ with hd0 | hd0 <;>
        rcases hbin ⟨I.d + 1, by omega⟩ with hd1 | hd1
      · refine (le_iSup _ (0 : Fin 2)).trans' (le_iInf fun i ↦ ?_)
        fin_cases i; change 0 ≤ implicitCell inst (ys 0) 0; rw [hcell]; simp [hd0]
      · refine (le_iSup _ (0 : Fin 2)).trans' (le_iInf fun i ↦ ?_)
        fin_cases i; change 0 ≤ implicitCell inst (ys 0) 0; rw [hcell]; simp [hd0]
      · refine (le_iSup _ (1 : Fin 2)).trans' (le_iInf fun i ↦ ?_)
        fin_cases i; change 0 ≤ implicitCell inst (ys 0) 1; rw [hcell]; simp [hd1]
      · omega
  rw [hk1]
  by_cases hI : ∃ y : Fin I.d → ℤ, IsZeroOneILPSolution I y
  · have hI_ex : ∃ y : Fin I.d → ℤ, IsZeroOneILPSolution I y := hI
    obtain ⟨y, hybin, hyle⟩ := hI
    let w₀ : Fin (I.d + 2) → ℤ := fun j ↦
      if hj : j.1 < I.d then y ⟨j.1, hj⟩ else if j.1 = I.d then 1 else 0
    let w₁ : Fin (I.d + 2) → ℤ := fun j ↦
      if hj : j.1 < I.d then y ⟨j.1, hj⟩ else if j.1 = I.d then 0 else 1
    have hw0 : IsZeroOneILPSolution ilp' w₀ := (hrow_iff w₀).mpr
      ⟨fun j ↦ by
         dsimp [w₀]; split_ifs with h1 h2 <;> [exact hybin _; exact Or.inr rfl; exact Or.inl rfl],
       by simp [w₀], fun i ↦ by
         have hs : (∑ j : Fin I.d, I.A i j * w₀ ⟨j.1, by omega⟩) =
             ∑ j : Fin I.d, I.A i j * y j :=
           Finset.sum_congr rfl fun j _ ↦ by simp [w₀, j.2]
         rw [hs]
         have hd0 : w₀ ⟨I.d, by omega⟩ = 1 := by simp [w₀]
         have hd1 : w₀ ⟨I.d + 1, by omega⟩ = 0 := by simp [w₀, show ¬ I.d + 1 < I.d by omega]
         rw [hd0, hd1, add_zero, mul_one]; linarith [hyle i]⟩
    have hw1 : IsZeroOneILPSolution ilp' w₁ := (hrow_iff w₁).mpr
      ⟨fun j ↦ by
         dsimp [w₁]; split_ifs with h1 h2 <;> [exact hybin _; exact Or.inl rfl; exact Or.inr rfl],
       by simp [w₁], fun i ↦ by
         have hs : (∑ j : Fin I.d, I.A i j * w₁ ⟨j.1, by omega⟩) =
             ∑ j : Fin I.d, I.A i j * y j :=
           Finset.sum_congr rfl fun j _ ↦ by simp [w₁, j.2]
         rw [hs]
         have hd0 : w₁ ⟨I.d, by omega⟩ = 0 := by simp [w₁]
         have hd1 : w₁ ⟨I.d + 1, by omega⟩ = 1 := by simp [w₁, show ¬ I.d + 1 < I.d by omega]
         rw [hd0, hd1, zero_add, mul_one]; linarith [hyle i]⟩
    have h2 : twoStageImplicitVal inst = ((-1 : ℝ) : EReal) := by
      refine le_antisymm (iSup_le fun iξ ↦ ?_) ((le_iSup _ (0 : Fin 2)).trans' (le_iInf fun w ↦
          le_iInf fun hw ↦ ?_))
      · fin_cases iξ
        · exact (iInf_le _ w₀).trans ((iInf_le _ hw0).trans (by rw [hcell]; simp [w₀]))
        · exact (iInf_le _ w₁).trans ((iInf_le _ hw1).trans (by rw [hcell]; simp [w₁]))
      · have hw' : IsZeroOneILPSolution ilp' w := hw
        obtain ⟨hbin, _, _⟩ := (hrow_iff w).mp hw'
        rw [hcell, EReal.coe_le_coe_iff]
        rcases hbin ⟨I.d, by omega⟩ with h | h <;> simp [h]
    rw [h2]; simp only [hI_ex, not_true_eq_false, iff_false]
    intro h; have : (-1 : ℝ) = 0 := EReal.coe_eq_coe_iff.mp h; norm_num at this
  · have h2 : twoStageImplicitVal inst = (0 : EReal) := by
      refine le_antisymm (iSup_le fun iξ ↦ (iInf_le _ (fun _ ↦ 0)).trans
          ((iInf_le _ h0_feas).trans (by rw [hcell]; split_ifs <;> simp)))
        ((le_iSup _ (0 : Fin 2)).trans' (le_iInf fun w ↦ le_iInf fun hw ↦ ?_))
      have hsub (w : Fin (I.d + 2) → ℤ) (hw : IsZeroOneILPSolution ilp' w) :
          (0 : EReal) ≤ implicitCell inst w 0 := by
        obtain ⟨hbin, hz1, hrows⟩ := (hrow_iff w).mp hw
        have hzd : w ⟨I.d, by omega⟩ = 0 := by
          by_contra hne
          have hd1 : w ⟨I.d, by omega⟩ = 1 := (hbin ⟨I.d, by omega⟩).resolve_left hne
          have hd2 : w ⟨I.d + 1, by omega⟩ = 0 := by
            rcases hbin ⟨I.d + 1, by omega⟩ with h | h <;> [exact h; omega]
          refine hI ⟨fun j ↦ w ⟨j.1, by omega⟩, fun j ↦ hbin ⟨j.1, by omega⟩, fun i ↦ ?_⟩
          have := hrows i; rw [hd1, hd2, add_zero, mul_one] at this; linarith
        rw [hcell]; simp [hzd]
      exact hsub w hw
    rw [h2]; simp only [true_iff]; exact hI

private lemma poly_ilp_tuple :
    ComputableInPolyTime encodeZeroOneILP
      (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit)
        (id : List Bool → List Bool)) (id : List Bool → List Bool))
      (fun I ↦ (((I.m, I.d), I.rowSigns), I.rowMags.flatMap encodeUnaryNat)) :=
  (computableInPolyTime_id (id : List ZeroOneILPAlphabet → List ZeroOneILPAlphabet)).reencode
    fun _ ↦ rfl
private lemma poly_ilp_m : ComputableInPolyTime encodeZeroOneILP unaryUnit ZeroOneILPInstance.m :=
  (((poly_ilp_tuple.comp pfst).comp pfst).comp pfst).of_eq fun _ ↦ rfl
private lemma poly_ilp_d : ComputableInPolyTime encodeZeroOneILP unaryUnit ZeroOneILPInstance.d :=
  (((poly_ilp_tuple.comp pfst).comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma poly_ilp_signs :
    ComputableInPolyTime encodeZeroOneILP (id : List Bool → List Bool)
      ZeroOneILPInstance.rowSigns :=
  ((poly_ilp_tuple.comp pfst).comp psnd).of_eq fun _ ↦ rfl
private lemma poly_ilp_magBits :
    ComputableInPolyTime encodeZeroOneILP (id : List Bool → List Bool)
      (fun I ↦ I.rowMags.flatMap encodeUnaryNat) :=
  (poly_ilp_tuple.comp psnd).of_eq fun _ ↦ rfl

private lemma ilp_rowEntries_getElem? (I : ZeroOneILPInstance) {i c : ℕ}
    (hi : i < I.m) (hc : c < I.d + 1) :
    I.rowEntries[i * (I.d + 1) + c]? =
      some (if h : c < I.d then I.A ⟨i, hi⟩ ⟨c, h⟩ else I.b ⟨i, hi⟩) := by
  rw [ZeroOneILPInstance.rowEntries_def,
    getElem?_flatMap_const_fu (List.finRange I.m) _ (I.d + 1) (by simp) (by simpa using hi) hc]
  simp only [List.getElem_finRange]
  by_cases h : c < I.d
  · rw [List.getElem?_append_left (by simp [h])]; simp [h]
  · have : c = I.d := by omega
    rw [this, List.getElem?_append_right (by simp)]; simp

/-- `zeroOneILPComplToImplicitKRO` is computable in polynomial time. -/
theorem computableInPolyTime_zeroOneILPComplToImplicitKRO :
    ComputableInPolyTime encodeZeroOneILP encodeImplicitILPKRODecision
      zeroOneILPComplToImplicitKRO := by
  let enc1 := encodeProdList encodeZeroOneILP unaryUnit
  have hm := poly_ilp_m; have hd := poly_ilp_d
  have hm' := padd hm (pconst 1); have hd' := padd hd (pconst 2)
  have hcol := padd hd (pconst 3)
  have hTot := pmul hm' hcol
  have hI1 : ComputableInPolyTime enc1 encodeZeroOneILP Prod.fst := pfst
  have hidx1 : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
  have hm1 := hI1.comp hm; have hd1 := hI1.comp hd; have hcol1 := padd hd1 (pconst 3)
  have hr := pdiv hidx1 hcol1; have hc := pmod hidx1 hcol1
  have hBIdx := padd (pmul hr (padd hd1 (pconst 1))) hd1
  have hAIdx := padd (pmul hr (padd hd1 (pconst 1))) hc
  have hSignA := pgetD (hI1.comp poly_ilp_signs) hAIdx
  have hSignB := pgetD (hI1.comp poly_ilp_signs) hBIdx
  have hMagA := ((hI1.comp poly_ilp_magBits).prodMk hAIdx).comp computableInPolyTime_nthUnaryToken
  have hMagB := ((hI1.comp poly_ilp_magBits).prodMk hBIdx).comp computableInPolyTime_nthUnaryToken
  have hrLtM := plt hr hm1; have hcLtD := plt hc hd1; have hcEqRhs := peq hc (padd hd1 (pconst 2))
  have hNewSign := ComputableInPolyTime.ite (hrLtM.and hcLtD) hSignA (pconst false)
  have hNewMag := ComputableInPolyTime.ite hrLtM
    (ComputableInPolyTime.ite hcLtD hMagA
      (ComputableInPolyTime.ite hcEqRhs
        (ComputableInPolyTime.ite hSignB (pconst 0) (padd hMagB hMagB))
        hMagB))
    (ComputableInPolyTime.ite hcLtD (pconst 0) (pconst 1))
  have hIlpSigns := hTot.build_bool_list hNewSign
  have hIlpMags := hTot.build_flatMap_bool (hNewMag.comp computableInPolyTime_encodeUnaryNat)
  have hIlpPoly : ComputableInPolyTime encodeZeroOneILP encodeZeroOneILP
      (fun I ↦ (zeroOneILPComplToImplicitKRO I).1.ilp) := by
    refine of_encode_eq_fu
      ((((hm'.prodMk hd').prodMk hIlpSigns).prodMk hIlpMags).comp
        ((computableInPolyTime_id
          (id : List ZeroOneILPAlphabet → List ZeroOneILPAlphabet)).reencode
          (ea := encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit)
            (id : List Bool → List Bool)) (id : List Bool → List Bool))
          (eb := id) fun _ ↦ rfl))
      fun I ↦ ?_
    let ilp' : ZeroOneILPInstance :=
      { m := I.m + 1
        d := I.d + 2
        A := Matrix.of fun i j ↦
          if hi : i.1 < I.m then
            if hj : j.1 < I.d then I.A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else (I.b ⟨i.1, hi⟩).natAbs
          else
            if j.1 < I.d then 0 else 1
        b := fun i ↦
          if hi : i.1 < I.m then I.b ⟨i.1, hi⟩ + (I.b ⟨i.1, hi⟩).natAbs else 1 }
    have hilp_eq : (zeroOneILPComplToImplicitKRO I).1.ilp = ilp' := by
      simp only [zeroOneILPComplToImplicitKRO, ilp']
    have hEntry (idx : ℕ) (hidx : idx < (I.m + 1) * (I.d + 3)) :
        ilp'.rowEntries[idx]'(by simpa [ilp'] using hidx) =
          let r := idx / (I.d + 3); let c := idx % (I.d + 3)
          if hrm : r < I.m then
            if hcd : c < I.d then I.A ⟨r, hrm⟩ ⟨c, hcd⟩
            else if c = I.d + 2 then I.b ⟨r, hrm⟩ + (I.b ⟨r, hrm⟩).natAbs
            else ((I.b ⟨r, hrm⟩).natAbs : ℤ)
          else if c < I.d then 0 else 1 := by
      let r := idx / (I.d + 3); let c := idx % (I.d + 3)
      have hr : r < I.m + 1 := Nat.div_lt_of_lt_mul (by linarith)
      have hc : c < I.d + 3 := Nat.mod_lt _ (by omega)
      have hrc : r * (I.d + 3) + c = idx := by
        dsimp [r, c]; rw [mul_comm]; exact Nat.div_add_mod _ _
      have hget := ilp_rowEntries_getElem? ilp' hr hc
      change ilp'.rowEntries[r * (I.d + 2 + 1) + c]? = _ at hget
      rw [show I.d + 2 + 1 = I.d + 3 by omega, hrc,
        List.getElem?_eq_getElem (by simpa [ilp'] using hidx)] at hget
      rw [Option.some.inj hget]
      dsimp only [ilp', Matrix.of_apply]
      by_cases hrm : r < I.m <;> by_cases hcd : c < I.d
      · simp [r, c, hrm, hcd, show c < I.d + 2 by omega]
      · by_cases hcd2 : c = I.d + 2
        · simp [r, c, hrm, hcd2]
        · simp [r, c, hrm, hcd, hcd2, show c < I.d + 2 by omega]
      · simp [r, c, hrm, hcd, show c < I.d + 2 by omega]
      · by_cases hcd2 : c < I.d + 2
        · simp [r, c, hrm, hcd, hcd2]
        · simp [r, c, hrm, hcd, hcd2]
    have hA_spec (r c : ℕ) (hr : r < I.m) (hc : c < I.d) :
        I.rowSigns.getD (r * (I.d + 1) + c) false = decide (I.A ⟨r, hr⟩ ⟨c, hc⟩ < 0) ∧
        nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (r * (I.d + 1) + c) =
          (I.A ⟨r, hr⟩ ⟨c, hc⟩).natAbs := by
      have h := ilp_rowEntries_getElem? I hr (by omega : c < I.d + 1)
      rw [nthUnaryToken_flatMap_encodeUnaryNat, ZeroOneILPInstance.rowSigns_def,
        ZeroOneILPInstance.rowMags_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_map, h]
      simp [hc]
    have hb_spec (r : ℕ) (hr : r < I.m) :
        I.rowSigns.getD (r * (I.d + 1) + I.d) false = decide (I.b ⟨r, hr⟩ < 0) ∧
        nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (r * (I.d + 1) + I.d) =
          (I.b ⟨r, hr⟩).natAbs := by
      have h := ilp_rowEntries_getElem? I hr (Nat.lt_succ_self I.d)
      rw [nthUnaryToken_flatMap_encodeUnaryNat, ZeroOneILPInstance.rowSigns_def,
        ZeroOneILPInstance.rowMags_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_map, h]
      simp
    have hadd_nonneg (z : ℤ) : (0 : ℤ) ≤ z + z.natAbs := by
      rcases Int.natAbs_eq z with h | h <;> linarith
    have hadd_neg {z : ℤ} (h : z < 0) : (z + z.natAbs).natAbs = 0 := by
      rcases Int.natAbs_eq z with hz | hz
      · linarith
      · have hsum : z + z.natAbs = 0 := by
          have := congrArg (· + (z.natAbs : ℤ)) hz; linarith
        rw [hsum]; rfl
    have hadd_nonneg_abs {z : ℤ} (h : ¬ z < 0) : (z + z.natAbs).natAbs = z.natAbs + z.natAbs := by
      have hz : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (le_of_not_gt h)
      have hsum : z + z.natAbs = ((z.natAbs + z.natAbs : ℕ) : ℤ) :=
        (congrArg (· + (z.natAbs : ℤ)) hz.symm).trans (Nat.cast_add _ _).symm
      rw [hsum, Int.natAbs_natCast]
    have hSigns_eq : ilp'.rowSigns = (List.range ((I.m + 1) * (I.d + 3))).map fun idx ↦
        if decide (idx / (I.d + 3) < I.m) && decide (idx % (I.d + 3) < I.d) then
          I.rowSigns.getD (idx / (I.d + 3) * (I.d + 1) + idx % (I.d + 3)) false
        else false := by
      refine List.ext_getElem (by simp [ilp']) fun idx h1 _ ↦ ?_
      have hidx : idx < (I.m + 1) * (I.d + 3) := by simpa [ilp'] using h1
      have hlhs : ilp'.rowSigns[idx] =
          decide ((ilp'.rowEntries[idx]'(by simpa [ilp'] using hidx)) < 0) := by
        simp [ZeroOneILPInstance.rowSigns_def]
      simp only [List.getElem_map, List.getElem_range]
      rw [hlhs, hEntry idx hidx]; dsimp only
      by_cases hrm : idx / (I.d + 3) < I.m <;> by_cases hcd : idx % (I.d + 3) < I.d
      · simp only [hrm, hcd, ↓reduceDIte, ↓reduceIte, decide_true, Bool.true_and]
        exact (hA_spec _ _ hrm hcd).1.symm
      · by_cases hcd2 : idx % (I.d + 3) = I.d + 2
        · have hlt : ¬ I.d + 2 < I.d := by omega
          simp only [hrm, hcd2, hlt, decide_false, Bool.and_false, Bool.false_eq_true,
            ↓reduceDIte, ↓reduceIte, decide_eq_false_iff_not, not_lt]
          exact hadd_nonneg _
        · simp [hrm, hcd, hcd2]
      · simp [hrm, hcd]
      · simp [hrm, hcd]
    have hMags_eq : ilp'.rowMags = (List.range ((I.m + 1) * (I.d + 3))).map fun idx ↦
        let r := idx / (I.d + 3); let c := idx % (I.d + 3)
        if decide (r < I.m) then
          if decide (c < I.d) then
            nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (r * (I.d + 1) + c)
          else if decide (c = I.d + 2) then
            if I.rowSigns.getD (r * (I.d + 1) + I.d) false then 0 else
              nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (r * (I.d + 1) + I.d) +
                nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (r * (I.d + 1) + I.d)
          else nthUnaryToken (I.rowMags.flatMap encodeUnaryNat) (r * (I.d + 1) + I.d)
        else if decide (c < I.d) then 0 else 1 := by
      refine List.ext_getElem (by simp [ilp']) fun idx h1 _ ↦ ?_
      have hidx : idx < (I.m + 1) * (I.d + 3) := by simpa [ilp'] using h1
      have hlhs : ilp'.rowMags[idx] =
          (ilp'.rowEntries[idx]'(by simpa [ilp'] using hidx)).natAbs := by
        simp [ZeroOneILPInstance.rowMags_def]
      simp only [List.getElem_map, List.getElem_range]
      rw [hlhs, hEntry idx hidx]; dsimp only
      by_cases hrm : idx / (I.d + 3) < I.m <;> by_cases hcd : idx % (I.d + 3) < I.d
      · simp only [hrm, hcd, ↓reduceDIte, ↓reduceIte, decide_true]
        exact (hA_spec _ _ hrm hcd).2.symm
      · by_cases hcd2 : idx % (I.d + 3) = I.d + 2
        · have hlt : ¬ I.d + 2 < I.d := by omega
          simp only [hrm, hcd2, hlt, decide_false, decide_true, Bool.false_eq_true,
            ↓reduceDIte, ↓reduceIte]
          rw [(hb_spec _ hrm).1, (hb_spec _ hrm).2]
          by_cases hneg : I.b ⟨idx / (I.d + 3), hrm⟩ < 0
          · simp only [hneg, decide_true, ↓reduceIte]; exact hadd_neg hneg
          · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact hadd_nonneg_abs hneg
        · simp only [hrm, hcd, hcd2, ↓reduceDIte, ↓reduceIte, decide_true, decide_false,
            Bool.false_eq_true]
          rw [(hb_spec _ hrm).2]; simp only [Int.natAbs_natCast]
      · simp [hrm, hcd]
      · simp [hrm, hcd]
    dsimp only [Function.comp_apply, id_eq]
    rw [hilp_eq, encodeZeroOneILP_def, hSigns_eq, hMags_eq, List.flatMap_map]
  have hScenSize := pmul (pconst 2) hd'
  have hScenSigns := (hScenSize.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have hScenMags := hScenSize.build_flatMap_bool
    ((ComputableInPolyTime.ite
      ((peq hidx1 hd1).or (peq hidx1 (padd (pmul (pconst 2) hd1) (pconst 3))))
      (pconst 1) (pconst 0)).comp computableInPolyTime_encodeUnaryNat)
  have hInstPoly : ComputableInPolyTime encodeZeroOneILP encodeImplicitILPKRO
      (fun I ↦ (zeroOneILPComplToImplicitKRO I).1) := by
    refine of_encode_eq_fu
      (((hIlpPoly.prodMk (pconst 2)).prodMk (hScenSigns.prodMk hScenMags)).comp
        ((computableInPolyTime_id
          (id : List ImplicitILPKROAlphabet → List ImplicitILPKROAlphabet)).reencode
          (ea := encodeProdList (encodeProdList encodeZeroOneILP unaryUnit)
            (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)))
          (eb := id) fun _ ↦ rfl))
      fun I ↦ ?_
    let inst : ImplicitILPKROInstance :=
      { ilp := (zeroOneILPComplToImplicitKRO I).1.ilp
        numScenarios := 2
        scenarios := fun iξ j ↦
          if (iξ.1 = 0 ∧ j.1 = I.d) ∨ (iξ.1 = 1 ∧ j.1 = I.d + 1) then 1 else 0 }
    have hd_eq : inst.ilp.d = I.d + 2 := by simp [inst, zeroOneILPComplToImplicitKRO]
    have hinst_eq : (zeroOneILPComplToImplicitKRO I).1 = inst := by
      refine ImplicitILPKROInstance.ext rfl (by simp [zeroOneILPComplToImplicitKRO, inst]) ?_
      refine heq_of_eqRec_eq (by simp [zeroOneILPComplToImplicitKRO, inst]) ?_
      funext iξ j; simp [zeroOneILPComplToImplicitKRO, inst]
    have hScenGet (idx : ℕ) (hidx : idx < 2 * (I.d + 2)) :
        inst.scenarioEntries[idx]'(by
          rw [ImplicitILPKROInstance.length_scenarioEntries, hd_eq]; exact hidx) =
          if idx = I.d ∨ idx = 2 * I.d + 3 then 1 else 0 := by
      let iξ := idx / (I.d + 2); let j := idx % (I.d + 2)
      have hiξ : iξ < 2 := Nat.div_lt_of_lt_mul (by linarith)
      have hj : j < I.d + 2 := Nat.mod_lt _ (by omega)
      have hrc : iξ * (I.d + 2) + j = idx := by
        dsimp [iξ, j]; rw [mul_comm]; exact Nat.div_add_mod _ _
      have hrc' : iξ * inst.ilp.d + j = idx := by rw [hd_eq]; exact hrc
      have hse : inst.scenarioEntries = (List.finRange 2).flatMap
          (fun a ↦ (List.finRange inst.ilp.d).map fun b ↦ inst.scenarios a b) := by
        rw [ImplicitILPKROInstance.scenarioEntries_def]
      have hget := getElem?_flatMap_const_fu (List.finRange 2)
        (fun a ↦ (List.finRange inst.ilp.d).map fun b ↦ inst.scenarios a b) inst.ilp.d
        (fun _ ↦ by simp) (i := iξ) (j := j) (by simpa [inst] using hiξ) (by omega)
      rw [hrc', ← hse,
        List.getElem?_eq_getElem (by
          rw [ImplicitILPKROInstance.length_scenarioEntries, hd_eq]; exact hidx),
        List.getElem?_eq_getElem (by simp [hd_eq, hj])] at hget
      simp only [List.getElem_map, List.getElem_finRange, Option.some.injEq] at hget
      rw [hget]; dsimp only [inst]
      simp only [Fin.val_cast]
      by_cases hz : iξ = 0
      · have hj_eq : idx = j := by rw [← hrc, hz, zero_mul, zero_add]
        simp only [hz, hj_eq, zero_ne_one, false_and, true_and, or_false]
        by_cases hjd : j = I.d
        · simp [hjd]
        · have hjd2 : j ≠ 2 * I.d + 3 := by omega
          simp [hjd, hjd2]
      · have h1 : iξ = 1 := Nat.eq_of_le_of_lt_succ (Nat.pos_of_ne_zero hz) hiξ
        have hj_eq : idx = I.d + 2 + j := by rw [← hrc, h1, one_mul]
        simp only [h1, hj_eq, one_ne_zero, false_and, true_and, false_or]
        by_cases hjd : j = I.d + 1
        · simp [hjd]; omega
        · have hj1 : I.d + 2 + j ≠ I.d := by omega
          have hj2 : I.d + 2 + j ≠ 2 * I.d + 3 := by omega
          simp [hjd, hj1, hj2]
    have hlen_ss : inst.scenarioSigns.length = 2 * (I.d + 2) := by
      rw [ImplicitILPKROInstance.length_scenarioSigns, hd_eq]
    have hlen_sm : inst.scenarioMags.length = 2 * (I.d + 2) := by
      rw [ImplicitILPKROInstance.length_scenarioMags, hd_eq]
    have hSS : inst.scenarioSigns = List.replicate (2 * (I.d + 2)) false := by
      refine List.ext_getElem (by simp [hlen_ss]) fun idx h1 _ ↦ ?_
      have hidx : idx < 2 * (I.d + 2) := hlen_ss ▸ h1
      simp only [ImplicitILPKROInstance.scenarioSigns_def, List.getElem_map, List.getElem_replicate]
      rw [hScenGet idx hidx]; split_ifs <;> decide
    have hSM : inst.scenarioMags = (List.range (2 * (I.d + 2))).map
        (fun idx ↦ if decide (idx = I.d) || decide (idx = 2 * I.d + 3) then 1 else 0) := by
      refine List.ext_getElem (by simp [hlen_sm]) fun idx h1 _ ↦ ?_
      have hidx : idx < 2 * (I.d + 2) := hlen_sm ▸ h1
      simp only [ImplicitILPKROInstance.scenarioMags_def, List.getElem_map, List.getElem_range]
      rw [hScenGet idx hidx]
      by_cases h1 : idx = I.d <;> by_cases h2 : idx = 2 * I.d + 3 <;> simp [h1, h2]
    dsimp only [Function.comp_apply, id_eq]
    rw [hinst_eq, encodeImplicitILPKRO_def, hSS, hSM, List.flatMap_map]
  exact (hInstPoly.prodMk (pconst 1)).of_eq fun I ↦ by
    simp only [zeroOneILPComplToImplicitKRO]

/-- Polynomial-time many-one reduction from `zeroOneILPLanguageᶜ` to `kEquivImplicitLanguage`. -/
theorem polyTimeManyOneReducible_zeroOneILPCompl_kEquivImplicit :
    PolyTimeManyOneReducible encodeZeroOneILP encodeImplicitILPKRODecision
      zeroOneILPLanguageᶜ kEquivImplicitLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨zeroOneILPComplToImplicitKRO, computableInPolyTime_zeroOneILPComplToImplicitKRO,
      fun I ↦ (zeroOneILPComplToImplicitKRO_mem_iff I).symm⟩

/-- **`coNP`-hardness erratum (`README.md#formalization-notes`)**: every `coNP` language `Lᶜ` (with
`L ∈ InNP`) over
`ZeroOneILPInstance` reduces in polynomial time to `kEquivImplicitLanguage`. -/
theorem forall_compl_inNP_reducible_kEquivImplicit (L : Set ZeroOneILPInstance)
    (hL : InNP encodeZeroOneILP L) :
    PolyTimeManyOneReducible encodeZeroOneILP encodeImplicitILPKRODecision
      Lᶜ kEquivImplicitLanguage := by
  obtain ⟨f, hfP, hfL⟩ := polyTimeManyOneReducible_iff.mp
    (isNPHard_iff.mp (isNPComplete_iff.mp isNPComplete_zeroOneILPLanguage).2 L hL)
  exact (polyTimeManyOneReducible_iff.mpr ⟨f, hfP, fun x ↦ not_congr (hfL x)⟩).trans
    polyTimeManyOneReducible_zeroOneILPCompl_kEquivImplicit

/-- If `kEquivImplicitLanguage ∈ NP`, then `NP` is closed under complement on
`ZeroOneILPInstance`. -/
theorem inNP_compl_zeroOneILP_of_inNP_kEquivImplicit
    (hNP : InNP encodeImplicitILPKRODecision kEquivImplicitLanguage)
    (L : Set ZeroOneILPInstance) (hL : InNP encodeZeroOneILP L) :
    InNP encodeZeroOneILP Lᶜ :=
  InNP.of_manyOneReducible (forall_compl_inNP_reducible_kEquivImplicit L hL) hNP

/-- If `kEquivImplicitLanguage ∈ P`, then `zeroOneILPLanguage ∈ P` (so `P = NP`). -/
theorem inP_zeroOneILP_of_inP_kEquivImplicit
    (hP : InP encodeImplicitILPKRODecision kEquivImplicitLanguage) :
    InP encodeZeroOneILP zeroOneILPLanguage := by
  have hcc : InP encodeZeroOneILP (zeroOneILPLanguageᶜ)ᶜ :=
    (InP.of_manyOneReducible polyTimeManyOneReducible_zeroOneILPCompl_kEquivImplicit hP).compl
  rwa [compl_compl] at hcc

end ImplicitILPCoNP

end Papers.arxiv_2409_12630
