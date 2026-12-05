module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Drago Plecko, "Interaction Testing in
   Variation Analysis", arXiv:2411.08861 (v1), https://arxiv.org/abs/2411.08861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08861.Prelims
public import PaperLib.Statistics.Causal.PotentialOutcome

/-!
# Confounded SCM, Standard Fairness Model, and `x`-Specific Measures

This module formalizes the Confounded SCM (Fig. 1(b)), the Standard Fairness Model (Fig. 2(b)),
their canonical bridges to `StructuralCausalModel` (`confoundedDigraph`, `sfmDigraph`,
`bidirectedGraph`, `submodel`, `potentialResponse`), Markovian exogenous independence
(`IsMarkovian`), counterfactual risk primitives (`outcomeRisk`, `poRisk`, `poRiskNested`),
Definition 8, and Definition 10 from Drago Plečko,
*Interaction Testing in Variation Analysis* (`arXiv:2411.08861v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08861.ConfoundedSCM`: confounded SCM, `toStructuralCausalModel`,
  `submodelDoX`, `IsMarkovian`, `outcomeRisk`, `StrTESEZero`, `tv`, `xTE`, `xSE`, `xTESE`.
* `Papers.arxiv_2411_08861.StandardFairnessModel`: SFM, `toStructuralCausalModel`, `submodelDoX`,
  `submodelDoXW`, `IsMarkovian`, `toConfoundedSCM`, `obsY_eq_realizedOutcome`,
  `te_eq_avgTreatmentEffect`, `outcomeRisk`, `poRisk`, `poRiskNested`, `StrTESEZero`,
  `StrDEIEZero`, `poExp`, `tv`, `te`, `ett`, `xSEReverse`, `nde`, `nie`, `pie`, `deieMarginal`,
  `xTE`, `xDE`, `xIE`, `xSE`, `xDEIE`, `xTESE`.
-/

@[expose] public section

namespace Papers.arxiv_2411_08861

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Confounded Structural Causal Model (Fig. 1b) -/

/-- Value-space family over `ConfoundedVar` lifting `(ZVal, XVal, ℝ)` to a common universe. -/
def ConfoundedVal.{u₁, u₂} (ZVal : Type u₁) (XVal : Type u₂) : ConfoundedVar → Type (max u₁ u₂)
  | .Z => ULift.{u₂} ZVal
  | .X => ULift.{u₁} XVal
  | .Y => ULift.{max u₁ u₂} ℝ

/-- Confounded SCM over sample space `Ω` with confounder `Z`, treatment `X`, outcome `Y`, and
exogenous background variables `(uZ, uX, uY)`. -/
@[ext]
structure ConfoundedSCM (Ω ZVal XVal UZ UX UY : Type*) where
  /-- Exogenous background variable $U_Z$. -/
  uZ : Ω → UZ
  /-- Exogenous background variable $U_X$. -/
  uX : Ω → UX
  /-- Exogenous background variable $U_Y$. -/
  uY : Ω → UY
  /-- Mechanism $f_Z(U_Z)$ for confounder $Z$. -/
  fZ : UZ → ZVal
  /-- Mechanism $f_X(Z, U_X)$ for treatment $X$. -/
  fX : ZVal → UX → XVal
  /-- Mechanism $f_Y(X, Z, U_Y)$ for outcome $Y$. -/
  fY : XVal → ZVal → UY → ℝ

namespace ConfoundedSCM

variable {Ω ZVal XVal UZ UX UY : Type*} (M : ConfoundedSCM Ω ZVal XVal UZ UX UY)

/-- Observed confounder $Z(\omega) := f_Z(U_Z(\omega))$. -/
def obsZ (ω : Ω) : ZVal := M.fZ (M.uZ ω)
/-- Observed treatment $X(\omega) := f_X(Z(\omega), U_X(\omega))$. -/
def obsX (ω : Ω) : XVal := M.fX (M.obsZ ω) (M.uX ω)
/-- Observed outcome $Y(\omega) := f_Y(X(\omega), Z(\omega), U_Y(\omega))$. -/
def obsY (ω : Ω) : ℝ := M.fY (M.obsX ω) (M.obsZ ω) (M.uY ω)
/-- Potential outcome $Y_x(\omega) := f_Y(x, Z(\omega), U_Y(\omega))$ under $X \gets x$. -/
def poY (x : XVal) (ω : Ω) : ℝ := M.fY x (M.obsZ ω) (M.uY ω)

theorem obsZ_apply (ω : Ω) : M.obsZ ω = M.fZ (M.uZ ω) := rfl
theorem obsX_apply (ω : Ω) : M.obsX ω = M.fX (M.obsZ ω) (M.uX ω) := rfl
theorem obsY_apply (ω : Ω) : M.obsY ω = M.fY (M.obsX ω) (M.obsZ ω) (M.uY ω) := rfl
theorem poY_apply (x : XVal) (ω : Ω) : M.poY x ω = M.fY x (M.obsZ ω) (M.uY ω) := rfl

/-- Observational treatment event $\{X = x\}$. -/
def eventX (x : XVal) : Set Ω := {ω | M.obsX ω = x}
/-- Observational confounder event $\{Z = z\}$. -/
def eventZ (z : ZVal) : Set Ω := {ω | M.obsZ ω = z}
/-- Joint observational event $\{X = x, Z = z\}$. -/
def eventXZ (x : XVal) (z : ZVal) : Set Ω := {ω | M.obsX ω = x ∧ M.obsZ ω = z}

theorem eventX_def (x : XVal) : M.eventX x = {ω | M.obsX ω = x} := rfl
theorem eventZ_def (z : ZVal) : M.eventZ z = {ω | M.obsZ ω = z} := rfl
theorem eventXZ_def (x : XVal) (z : ZVal) :
    M.eventXZ x z = {ω | M.obsX ω = x ∧ M.obsZ ω = z} := rfl

@[simp] theorem mem_eventX (x : XVal) (ω : Ω) : ω ∈ M.eventX x ↔ M.obsX ω = x := Iff.rfl
@[simp] theorem mem_eventZ (z : ZVal) (ω : Ω) : ω ∈ M.eventZ z ↔ M.obsZ ω = z := Iff.rfl
@[simp] theorem mem_eventXZ (x : XVal) (z : ZVal) (ω : Ω) :
    ω ∈ M.eventXZ x z ↔ M.obsX ω = x ∧ M.obsZ ω = z := Iff.rfl
@[simp] theorem poY_obs (ω : Ω) : M.poY (M.obsX ω) ω = M.obsY ω := rfl

/-- Condition (i) of Definition 8: $f_Y(x, z, u_Y) =
f_Y^{(1)}(x, u_Y) + f_Y^{(2)}(z, u_Y)$. -/
def NoFXZInteraction : Prop :=
  ∃ (fY1 : XVal → UY → ℝ) (fY2 : ZVal → UY → ℝ), ∀ x z uY, M.fY x z uY = fY1 x uY + fY2 z uY

/-- Condition (ii) of Definition 8: $Z$ is not an input to $f_X$. -/
def FXIndepZ : Prop :=
  ∃ gX : UX → XVal, ∀ z uX, M.fX z uX = gX uX

/-- **Definition 8 (TE-SE part)**: absence of structural interaction between
total and spurious effects (`Str-TE-SE = 0`). -/
def StrTESEZero : Prop := M.NoFXZInteraction ∨ M.FXIndepZ

theorem noFXZInteraction_def : M.NoFXZInteraction =
    (∃ (fY1 : XVal → UY → ℝ) (fY2 : ZVal → UY → ℝ),
      ∀ x z uY, M.fY x z uY = fY1 x uY + fY2 z uY) := rfl
theorem fXIndepZ_def : M.FXIndepZ = (∃ gX : UX → XVal, ∀ z uX, M.fX z uX = gX uX) := rfl
theorem strTESEZero_def : M.StrTESEZero = (M.NoFXZInteraction ∨ M.FXIndepZ) := rfl

/-- Additive separability `NoFXZInteraction` is equivalent (on nonempty domains) to vanishing of
all $(X, Z)$ cross-differences of $f_Y$. -/
theorem noFXZInteraction_iff_crossDiff_eq_zero [Nonempty XVal] [Nonempty ZVal] :
    M.NoFXZInteraction ↔
      ∀ x0 x1 z0 z1 uY, M.fY x1 z1 uY - M.fY x0 z1 uY = M.fY x1 z0 uY - M.fY x0 z0 uY := by
  refine ⟨fun ⟨f1, f2, hf⟩ x0 x1 z0 z1 uY ↦ by simp only [hf]; ring, fun h ↦ ?_⟩
  obtain ⟨x0⟩ := ‹Nonempty XVal›; obtain ⟨z0⟩ := ‹Nonempty ZVal›
  refine ⟨fun x uY ↦ M.fY x z0 uY, fun z uY ↦ M.fY x0 z uY - M.fY x0 z0 uY, fun x z uY ↦ ?_⟩
  dsimp only
  linarith [h x0 x z0 z uY]

/-- Exogenous sub-$\sigma$-algebras $(\sigma(U_Z), \sigma(U_X), \sigma(U_Y))$. -/
@[instance_reducible]
def exogMeasurableSpace [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UY] :
    Fin 3 → MeasurableSpace Ω
  | 0 => MeasurableSpace.comap M.uZ inferInstance
  | 1 => MeasurableSpace.comap M.uX inferInstance
  | 2 => MeasurableSpace.comap M.uY inferInstance

/-- Canonical embedding of a `ConfoundedSCM` as a general `StructuralCausalModel` over vertex set
`ConfoundedVar` (linking Definitions 1--6 of Section 2 to Fig. 1(b)). -/
def toStructuralCausalModel [MeasurableSpace Ω] [MeasurableSpace UZ] [MeasurableSpace UX]
    [MeasurableSpace UY] (μ : Measure Ω) :
    StructuralCausalModel ConfoundedVar (ConfoundedVal ZVal XVal) (Fin 3) Ω where
  pa
    | .Z => ∅
    | .X => {.Z}
    | .Y => {.X, .Z}
  irrefl_pa i := by cases i <;> simp
  exogVars
    | .Z => {0}
    | .X => {1}
    | .Y => {2}
  exogMeas := M.exogMeasurableSpace
  mech
    | .Z, _, ω => .up (M.fZ (M.uZ ω))
    | .X, v, ω => .up (M.fX (v .Z).down (M.uX ω))
    | .Y, v, ω => .up (M.fY (v .X).down (v .Z).down (M.uY ω))
  mech_congr i v₁ v₂ ω h := by
    cases i with
    | Z => rfl
    | X => dsimp only; rw [h .Z rfl]
    | Y => dsimp only; rw [h .X (Or.inl rfl), h .Z (Or.inr rfl)]
  sol ω
    | .Z => .up (M.obsZ ω)
    | .X => .up (M.obsX ω)
    | .Y => .up (M.obsY ω)
  sol_spec ω i := by cases i <;> rfl
  exogDist := μ

@[simp]
theorem toStructuralCausalModel_causalDigraph [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UY] (μ : Measure Ω) :
    (M.toStructuralCausalModel μ).causalDigraph = confoundedDigraph := by
  ext i j
  cases i <;> cases j <;> simp [toStructuralCausalModel]

@[simp]
theorem toStructuralCausalModel_sol_Z [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UY] (μ : Measure Ω) (ω : Ω) :
    ((M.toStructuralCausalModel μ).sol ω .Z).down = M.obsZ ω := rfl

@[simp]
theorem toStructuralCausalModel_sol_X [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UY] (μ : Measure Ω) (ω : Ω) :
    ((M.toStructuralCausalModel μ).sol ω .X).down = M.obsX ω := rfl

@[simp]
theorem toStructuralCausalModel_sol_Y [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UY] (μ : Measure Ω) (ω : Ω) :
    ((M.toStructuralCausalModel μ).sol ω .Y).down = M.obsY ω := rfl

/-- Interventional submodel $\mathcal{M}_x$ clamping `{.X}` to `x` in `toStructuralCausalModel`. -/
def submodelDoX [MeasurableSpace Ω] [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UY]
    (μ : Measure Ω) (x : XVal) :
    StructuralCausalModel ConfoundedVar (ConfoundedVal ZVal XVal) (Fin 3) Ω :=
  (M.toStructuralCausalModel μ).submodel ({.X} : Set ConfoundedVar)
    (fun i hi ↦ by cases i <;> first | exact .up x | cases hi)
    (fun ω ↦ fun | .Z => .up (M.obsZ ω) | .X => .up x | .Y => .up (M.poY x ω))
    (fun ω i ↦ by cases i <;> rfl)

@[simp]
theorem submodelDoX_potentialResponse_Y [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UY] (μ : Measure Ω) (x : XVal) (ω : Ω) :
    ((M.submodelDoX μ x).potentialResponse ω .Y).down = M.poY x ω := rfl

theorem submodelDoX_causalDigraph [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UY] (μ : Measure Ω) (x : XVal) :
    (M.submodelDoX μ x).causalDigraph = confoundedDigraph.deleteInEdges {.X} := by
  rw [submodelDoX, StructuralCausalModel.submodel_causalDigraph_eq_deleteInEdges,
    toStructuralCausalModel_causalDigraph]

/-- **Markovianity** of `M` under measure `μ`: measurable, mutually independent exogenous
variables `(uZ, uX, uY)` and jointly measurable mechanisms `(fZ, fX, fY)`. -/
structure IsMarkovian [mΩ : MeasurableSpace Ω] [MeasurableSpace ZVal] [MeasurableSpace XVal]
    [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UY] (μ : Measure Ω) : Prop where
  measurable_uZ : Measurable M.uZ
  measurable_uX : Measurable M.uX
  measurable_uY : Measurable M.uY
  measurable_fZ : Measurable M.fZ
  measurable_fX : Measurable (Function.uncurry M.fX)
  measurable_fY : Measurable (fun p : XVal × ZVal × UY ↦ M.fY p.1 p.2.1 p.2.2)
  indep_exog : iIndep M.exogMeasurableSpace μ

section MarkovianHelpers

variable {M} [mΩ : MeasurableSpace Ω] [MeasurableSpace ZVal] [MeasurableSpace XVal]
  [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UY] {μ : Measure Ω}

theorem IsMarkovian.exog_le (hM : M.IsMarkovian μ) (i : Fin 3) :
    M.exogMeasurableSpace i ≤ mΩ := by
  fin_cases i
  exacts [hM.measurable_uZ.comap_le, hM.measurable_uX.comap_le, hM.measurable_uY.comap_le]

/-- Under `IsMarkovian`, the bidirected confounding graph of `toStructuralCausalModel` is empty. -/
theorem IsMarkovian.toStructuralCausalModel_bidirectedGraph_eq_bot (hM : M.IsMarkovian μ) :
    (M.toStructuralCausalModel μ).bidirectedGraph = ⊥ := by
  refine (M.toStructuralCausalModel μ).bidirectedGraph_eq_bot_of_iIndep ?_ hM.exog_le hM.indep_exog
  intro i j hne
  cases i <;> cases j <;> simp_all [toStructuralCausalModel]

theorem IsMarkovian.indep_biSup_disjoint (hM : M.IsMarkovian μ) {S T : Set (Fin 3)}
    (hST : Disjoint S T) :
    Indep (⨆ i ∈ S, M.exogMeasurableSpace i) (⨆ i ∈ T, M.exogMeasurableSpace i) μ :=
  indep_iSup_of_disjoint hM.exog_le hM.indep_exog hST

theorem IsMarkovian.biSup_le (hM : M.IsMarkovian μ) (S : Set (Fin 3)) :
    (⨆ i ∈ S, M.exogMeasurableSpace i) ≤ mΩ :=
  iSup₂_le fun i _ ↦ hM.exog_le i

theorem IsMarkovian.measurable_uZ_biSup (_hM : M.IsMarkovian μ) {S : Set (Fin 3)} (h0 : 0 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.uZ := by
  let mS : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  have hle : MeasurableSpace.comap M.uZ inferInstance ≤ mS := le_biSup M.exogMeasurableSpace h0
  let : MeasurableSpace Ω := mS
  exact Measurable.of_comap_le hle

theorem IsMarkovian.measurable_uX_biSup (_hM : M.IsMarkovian μ) {S : Set (Fin 3)} (h1 : 1 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.uX := by
  let mS : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  have hle : MeasurableSpace.comap M.uX inferInstance ≤ mS := le_biSup M.exogMeasurableSpace h1
  let : MeasurableSpace Ω := mS
  exact Measurable.of_comap_le hle

theorem IsMarkovian.measurable_uY_biSup (_hM : M.IsMarkovian μ) {S : Set (Fin 3)} (h2 : 2 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.uY := by
  let mS : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  have hle : MeasurableSpace.comap M.uY inferInstance ≤ mS := le_biSup M.exogMeasurableSpace h2
  let : MeasurableSpace Ω := mS
  exact Measurable.of_comap_le hle

theorem IsMarkovian.measurable_obsZ_biSup (hM : M.IsMarkovian μ) {S : Set (Fin 3)} (h0 : 0 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.obsZ := by
  have hfZ := hM.measurable_fZ
  have huZ := hM.measurable_uZ_biSup h0
  let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  exact hfZ.comp huZ

theorem IsMarkovian.measurable_obsX_biSup (hM : M.IsMarkovian μ) {S : Set (Fin 3)}
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.obsX := by
  have hfX := hM.measurable_fX
  have hZ := hM.measurable_obsZ_biSup h0
  have huX := hM.measurable_uX_biSup h1
  let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  exact hfX.comp (hZ.prodMk huX)

theorem IsMarkovian.measurable_obsZ (hM : M.IsMarkovian μ) : Measurable M.obsZ :=
  hM.measurable_fZ.comp hM.measurable_uZ

theorem IsMarkovian.measurable_obsX (hM : M.IsMarkovian μ) : Measurable M.obsX :=
  hM.measurable_fX.comp (hM.measurable_obsZ.prodMk hM.measurable_uX)

theorem IsMarkovian.measurable_poY (hM : M.IsMarkovian μ) (x : XVal) : Measurable (M.poY x) :=
  hM.measurable_fY.comp (measurable_const.prodMk (hM.measurable_obsZ.prodMk hM.measurable_uY))

end MarkovianHelpers

section Measures

variable [MeasurableSpace Ω] (μ : Measure Ω)

/-- Counterfactual outcome risk / mean $p_y(x, z) := \mathbb{E}_\mu[f_Y(x, z, U_Y)]$ on a
`ConfoundedSCM`. -/
noncomputable def outcomeRisk (x : XVal) (z : ZVal) : ℝ :=
  ∫ ω, M.fY x z (M.uY ω) ∂μ

theorem outcomeRisk_def (x : XVal) (z : ZVal) :
    M.outcomeRisk μ x z = ∫ ω, M.fY x z (M.uY ω) ∂μ := rfl

/-- Unit-level potential risk $P_x(\omega) := p_y(x, Z(\omega))$ on a `ConfoundedSCM`. -/
noncomputable def poRisk (x : XVal) (ω : Ω) : ℝ := M.outcomeRisk μ x (M.obsZ ω)

theorem poRisk_def (x : XVal) (ω : Ω) : M.poRisk μ x ω = M.outcomeRisk μ x (M.obsZ ω) := rfl

/-- Under `IsMarkovian`, conditioning `poY x` on any $\sigma(U_Z, U_X)$-measurable event equals
conditioning `poRisk μ x`. -/
theorem IsMarkovian.condExpEvent_poY_eq_condExpEvent_poRisk {M : ConfoundedSCM Ω ZVal XVal UZ UX UY}
    [MeasurableSpace ZVal] [MeasurableSpace XVal] [MeasurableSpace UZ] [MeasurableSpace UX]
    [MeasurableSpace UY] {μ : Measure Ω} [IsFiniteMeasure μ] (hM : M.IsMarkovian μ)
    {x : XVal} {E : Set Ω}
    (hE : MeasurableSet[⨆ i ∈ ({0, 1} : Set (Fin 3)), M.exogMeasurableSpace i] E)
    (hInt : Integrable (M.poY x) μ) :
    condExpEvent μ (M.poY x) E = condExpEvent μ (M.poRisk μ x) E := by
  let S : Set (Fin 3) := {0, 1}
  let T : Set (Fin 3) := {2}
  have hST : Disjoint S T := by rw [Set.disjoint_left]; rintro i hi hT; simp [S, T] at hi hT; omega
  have hZ := hM.measurable_obsZ_biSup (S := S) (by simp [S])
  have huY := hM.measurable_uY_biSup (S := T) (by simp [T])
  have hF : Measurable (Function.uncurry fun z uY ↦ M.fY x z uY) :=
    hM.measurable_fY.comp (measurable_const.prodMk measurable_id)
  exact condExpEvent_comp_eq_condExpEvent_integral_of_indep
    (hM.biSup_le S) (hM.biSup_le T) (hM.indep_biSup_disjoint hST) hZ huY hE hF hInt

/-- Total variation $\mathrm{TV}_{x_0, x_1}(y)$ on a `ConfoundedSCM`. -/
noncomputable def tv (x0 x1 : XVal) : ℝ :=
  condExpEvent μ M.obsY (M.eventX x1) - condExpEvent μ M.obsY (M.eventX x0)

theorem tv_def (x0 x1 : XVal) :
    M.tv μ x0 x1 = condExpEvent μ M.obsY (M.eventX x1) - condExpEvent μ M.obsY (M.eventX x0) := rfl

/-- $x$-specific total effect $x\text{-TE}_{x_0, x_1}(y \mid x)$ on a `ConfoundedSCM`. -/
noncomputable def xTE (x0 x1 x : XVal) : ℝ :=
  condExpEvent μ (M.poY x1) (M.eventX x) - condExpEvent μ (M.poY x0) (M.eventX x)

theorem xTE_def (x0 x1 x : XVal) :
    M.xTE μ x0 x1 x =
      condExpEvent μ (M.poY x1) (M.eventX x) - condExpEvent μ (M.poY x0) (M.eventX x) := rfl

/-- $x$-specific spurious effect $x\text{-SE}_{x_0, x_1}(y)$ on a `ConfoundedSCM`. -/
noncomputable def xSE (x0 x1 : XVal) : ℝ :=
  condExpEvent μ (M.poY x0) (M.eventX x1) - condExpEvent μ (M.poY x0) (M.eventX x0)

theorem xSE_def (x0 x1 : XVal) :
    M.xSE μ x0 x1 =
      condExpEvent μ (M.poY x0) (M.eventX x1) - condExpEvent μ (M.poY x0) (M.eventX x0) := rfl

/-- $x$-specific total-spurious interaction $x\text{-TE-SE}_{x_0, x_1}(y)$ on a `ConfoundedSCM`. -/
noncomputable def xTESE (x0 x1 : XVal) : ℝ :=
  (condExpEvent μ (M.poY x1) (M.eventX x1) - condExpEvent μ (M.poY x0) (M.eventX x1)) -
    (condExpEvent μ (M.poY x1) (M.eventX x0) - condExpEvent μ (M.poY x0) (M.eventX x0))

theorem xTESE_def (x0 x1 : XVal) :
    M.xTESE μ x0 x1 =
      (condExpEvent μ (M.poY x1) (M.eventX x1) - condExpEvent μ (M.poY x0) (M.eventX x1)) -
        (condExpEvent μ (M.poY x1) (M.eventX x0) - condExpEvent μ (M.poY x0) (M.eventX x0)) := rfl

end Measures

end ConfoundedSCM

/-! ### Standard Fairness Model (Fig. 2b) -/

/-- Value-space family over `SFMVar` lifting `(ZVal, XVal, WVal, ℝ)` to a common universe. -/
def SFMVal.{u₁, u₂, u₃} (ZVal : Type u₁) (XVal : Type u₂) (WVal : Type u₃) :
    SFMVar → Type (max u₁ (max u₂ u₃))
  | .Z => ULift.{max u₂ u₃} ZVal
  | .X => ULift.{max u₁ u₃} XVal
  | .W => ULift.{max u₁ u₂} WVal
  | .Y => ULift.{max u₁ (max u₂ u₃)} ℝ

/-- The **Standard Fairness Model (SFM)** over sample space `Ω` with confounder `Z`, treatment
`X`, mediator `W`, outcome `Y`, and exogenous background variables `(uZ, uX, uW, uY)`
(Fig. 2(b)). -/
@[ext]
structure StandardFairnessModel (Ω ZVal XVal WVal UZ UX UW UY : Type*) where
  /-- Exogenous background variable $U_Z$. -/
  uZ : Ω → UZ
  /-- Exogenous background variable $U_X$. -/
  uX : Ω → UX
  /-- Exogenous background variable $U_W$. -/
  uW : Ω → UW
  /-- Exogenous background variable $U_Y$. -/
  uY : Ω → UY
  /-- Mechanism $f_Z(U_Z)$ for confounder $Z$. -/
  fZ : UZ → ZVal
  /-- Mechanism $f_X(Z, U_X)$ for treatment $X$. -/
  fX : ZVal → UX → XVal
  /-- Mechanism $f_W(X, Z, U_W)$ for mediator $W$. -/
  fW : XVal → ZVal → UW → WVal
  /-- Mechanism $f_Y(X, Z, W, U_Y)$ for outcome $Y$. -/
  fY : XVal → ZVal → WVal → UY → ℝ

namespace StandardFairnessModel

variable {Ω ZVal XVal WVal UZ UX UW UY : Type*}
  (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY)

/-- Observed confounder $Z(\omega) := f_Z(U_Z(\omega))$. -/
def obsZ (ω : Ω) : ZVal := M.fZ (M.uZ ω)
/-- Observed treatment $X(\omega) := f_X(Z(\omega), U_X(\omega))$. -/
def obsX (ω : Ω) : XVal := M.fX (M.obsZ ω) (M.uX ω)
/-- Observed mediator $W(\omega) := f_W(X(\omega), Z(\omega), U_W(\omega))$. -/
def obsW (ω : Ω) : WVal := M.fW (M.obsX ω) (M.obsZ ω) (M.uW ω)
/-- Observed outcome $Y(\omega) := f_Y(X(\omega), Z(\omega), W(\omega), U_Y(\omega))$. -/
def obsY (ω : Ω) : ℝ := M.fY (M.obsX ω) (M.obsZ ω) (M.obsW ω) (M.uY ω)

theorem obsZ_apply (ω : Ω) : M.obsZ ω = M.fZ (M.uZ ω) := rfl
theorem obsX_apply (ω : Ω) : M.obsX ω = M.fX (M.obsZ ω) (M.uX ω) := rfl
theorem obsW_apply (ω : Ω) : M.obsW ω = M.fW (M.obsX ω) (M.obsZ ω) (M.uW ω) := rfl
theorem obsY_apply (ω : Ω) : M.obsY ω = M.fY (M.obsX ω) (M.obsZ ω) (M.obsW ω) (M.uY ω) := rfl

/-- Potential mediator $W_x(\omega) := f_W(x, Z(\omega), U_W(\omega))$. -/
def poW (x : XVal) (ω : Ω) : WVal := M.fW x (M.obsZ ω) (M.uW ω)
/-- Controlled potential mediator $W_{x, z}(\omega) := f_W(x, z, U_W(\omega))$. -/
def poWXZ (x : XVal) (z : ZVal) (ω : Ω) : WVal := M.fW x z (M.uW ω)
/-- Potential outcome $Y_x(\omega) := f_Y(x, Z(\omega), W_x(\omega), U_Y(\omega))$. -/
def poY (x : XVal) (ω : Ω) : ℝ := M.fY x (M.obsZ ω) (M.poW x ω) (M.uY ω)
/-- Controlled-$(x, w)$ potential outcome
$Y_{x, w}(\omega) := f_Y(x, Z(\omega), w, U_Y(\omega))$. -/
def poYXW (x : XVal) (w : WVal) (ω : Ω) : ℝ := M.fY x (M.obsZ ω) w (M.uY ω)
/-- Fully controlled potential outcome $Y_{x, z, w}(\omega) := f_Y(x, z, w, U_Y(\omega))$. -/
def poYXZW (x : XVal) (z : ZVal) (w : WVal) (ω : Ω) : ℝ := M.fY x z w (M.uY ω)
/-- Nested potential outcome
$Y_{x_y, W_{x_w}}(\omega) := f_Y(x_y, Z(\omega), W_{x_w}(\omega), U_Y(\omega))$. -/
def poYNested (x_y x_w : XVal) (ω : Ω) : ℝ := M.fY x_y (M.obsZ ω) (M.poW x_w ω) (M.uY ω)
/-- Controlled-$z$ nested potential outcome $f_Y(x_y, z, W_{x_w, z}(\omega), U_Y(\omega))$. -/
def poYNestedZ (x_y x_w : XVal) (z : ZVal) (ω : Ω) : ℝ := M.fY x_y z (M.poWXZ x_w z ω) (M.uY ω)

theorem poW_apply (x : XVal) (ω : Ω) : M.poW x ω = M.fW x (M.obsZ ω) (M.uW ω) := rfl
theorem poWXZ_apply (x : XVal) (z : ZVal) (ω : Ω) : M.poWXZ x z ω = M.fW x z (M.uW ω) := rfl
theorem poY_apply (x : XVal) (ω : Ω) : M.poY x ω = M.fY x (M.obsZ ω) (M.poW x ω) (M.uY ω) := rfl
theorem poYXW_apply (x : XVal) (w : WVal) (ω : Ω) :
    M.poYXW x w ω = M.fY x (M.obsZ ω) w (M.uY ω) := rfl
theorem poYXZW_apply (x : XVal) (z : ZVal) (w : WVal) (ω : Ω) :
    M.poYXZW x z w ω = M.fY x z w (M.uY ω) := rfl
theorem poYNested_apply (x_y x_w : XVal) (ω : Ω) :
    M.poYNested x_y x_w ω = M.fY x_y (M.obsZ ω) (M.poW x_w ω) (M.uY ω) := rfl
theorem poYNestedZ_apply (x_y x_w : XVal) (z : ZVal) (ω : Ω) :
    M.poYNestedZ x_y x_w z ω = M.fY x_y z (M.poWXZ x_w z ω) (M.uY ω) := rfl

/-- Observational treatment event $\{X = x\}$. -/
def eventX (x : XVal) : Set Ω := {ω | M.obsX ω = x}
/-- Observational confounder event $\{Z = z\}$. -/
def eventZ (z : ZVal) : Set Ω := {ω | M.obsZ ω = z}
/-- Joint observational event $\{X = x, Z = z\}$. -/
def eventXZ (x : XVal) (z : ZVal) : Set Ω := {ω | M.obsX ω = x ∧ M.obsZ ω = z}
/-- Joint observational cell event $\{X = x, Z = z, W = w\}$. -/
def eventXZW (x : XVal) (z : ZVal) (w : WVal) : Set Ω :=
  {ω | M.obsX ω = x ∧ M.obsZ ω = z ∧ M.obsW ω = w}

theorem eventX_def (x : XVal) : M.eventX x = {ω | M.obsX ω = x} := rfl
theorem eventZ_def (z : ZVal) : M.eventZ z = {ω | M.obsZ ω = z} := rfl
theorem eventXZ_def (x : XVal) (z : ZVal) :
    M.eventXZ x z = {ω | M.obsX ω = x ∧ M.obsZ ω = z} := rfl
theorem eventXZW_def (x : XVal) (z : ZVal) (w : WVal) :
    M.eventXZW x z w = {ω | M.obsX ω = x ∧ M.obsZ ω = z ∧ M.obsW ω = w} := rfl

@[simp] theorem mem_eventX (x : XVal) (ω : Ω) : ω ∈ M.eventX x ↔ M.obsX ω = x := Iff.rfl
@[simp] theorem mem_eventZ (z : ZVal) (ω : Ω) : ω ∈ M.eventZ z ↔ M.obsZ ω = z := Iff.rfl
@[simp] theorem mem_eventXZ (x : XVal) (z : ZVal) (ω : Ω) :
    ω ∈ M.eventXZ x z ↔ M.obsX ω = x ∧ M.obsZ ω = z := Iff.rfl
@[simp] theorem mem_eventXZW (x : XVal) (z : ZVal) (w : WVal) (ω : Ω) :
    ω ∈ M.eventXZW x z w ↔ M.obsX ω = x ∧ M.obsZ ω = z ∧ M.obsW ω = w := Iff.rfl

@[simp] theorem poYNested_self (x : XVal) : M.poYNested x x = M.poY x := rfl
@[simp] theorem poYNested_self_apply (x : XVal) (ω : Ω) : M.poYNested x x ω = M.poY x ω := rfl
@[simp] theorem poW_obs (ω : Ω) : M.poW (M.obsX ω) ω = M.obsW ω := rfl
@[simp] theorem poY_obs (ω : Ω) : M.poY (M.obsX ω) ω = M.obsY ω := rfl
@[simp] theorem poYNested_obs (ω : Ω) : M.poYNested (M.obsX ω) (M.obsX ω) ω = M.obsY ω := rfl
@[simp] theorem poWXZ_obsZ (x : XVal) (ω : Ω) : M.poWXZ x (M.obsZ ω) ω = M.poW x ω := rfl
@[simp] theorem poYNestedZ_obsZ (x_y x_w : XVal) (ω : Ω) :
    M.poYNestedZ x_y x_w (M.obsZ ω) ω = M.poYNested x_y x_w ω := rfl

/-- Bridge to canonical `ProbabilityTheory.realizedOutcome` for binary treatments. -/
theorem obsY_eq_realizedOutcome {M : StandardFairnessModel Ω ZVal Bool WVal UZ UX UW UY} :
    M.obsY = ProbabilityTheory.realizedOutcome M.obsX M.poY := by
  ext ω; rw [ProbabilityTheory.realizedOutcome_apply, M.poY_obs]

/-- Reduction of an SFM to a `ConfoundedSCM` by absorbing the mediator mechanism into
$f_Y^{\mathrm{red}}(x, z, (u_W, u_Y)) = f_Y(x, z, f_W(x, z, u_W), u_Y)$. -/
def toConfoundedSCM : ConfoundedSCM Ω ZVal XVal UZ UX (UW × UY) where
  uZ := M.uZ
  uX := M.uX
  uY ω := (M.uW ω, M.uY ω)
  fZ := M.fZ
  fX := M.fX
  fY x z p := M.fY x z (M.fW x z p.1) p.2

@[simp] theorem toConfoundedSCM_obsZ : M.toConfoundedSCM.obsZ = M.obsZ := rfl
@[simp] theorem toConfoundedSCM_obsX : M.toConfoundedSCM.obsX = M.obsX := rfl
@[simp] theorem toConfoundedSCM_obsY : M.toConfoundedSCM.obsY = M.obsY := rfl
@[simp] theorem toConfoundedSCM_poY (x : XVal) : M.toConfoundedSCM.poY x = M.poY x := rfl
@[simp] theorem toConfoundedSCM_eventX (x : XVal) : M.toConfoundedSCM.eventX x = M.eventX x := rfl

/-- Exogenous sub-$\sigma$-algebras $(\sigma(U_Z), \sigma(U_X), \sigma(U_W), \sigma(U_Y))$. -/
@[instance_reducible]
def exogMeasurableSpace [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW]
    [MeasurableSpace UY] : Fin 4 → MeasurableSpace Ω
  | 0 => MeasurableSpace.comap M.uZ inferInstance
  | 1 => MeasurableSpace.comap M.uX inferInstance
  | 2 => MeasurableSpace.comap M.uW inferInstance
  | 3 => MeasurableSpace.comap M.uY inferInstance

/-- Canonical embedding of a `StandardFairnessModel` as a general `StructuralCausalModel` over
vertex set `SFMVar` (linking Definitions 1--6 of Section 2 to Fig. 2(b)). -/
def toStructuralCausalModel [MeasurableSpace Ω] [MeasurableSpace UZ] [MeasurableSpace UX]
    [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) :
    StructuralCausalModel SFMVar (SFMVal ZVal XVal WVal) (Fin 4) Ω where
  pa
    | .Z => ∅
    | .X => {.Z}
    | .W => {.X, .Z}
    | .Y => {.X, .Z, .W}
  irrefl_pa i := by cases i <;> simp
  exogVars
    | .Z => {0}
    | .X => {1}
    | .W => {2}
    | .Y => {3}
  exogMeas := M.exogMeasurableSpace
  mech
    | .Z, _, ω => .up (M.fZ (M.uZ ω))
    | .X, v, ω => .up (M.fX (v .Z).down (M.uX ω))
    | .W, v, ω => .up (M.fW (v .X).down (v .Z).down (M.uW ω))
    | .Y, v, ω => .up (M.fY (v .X).down (v .Z).down (v .W).down (M.uY ω))
  mech_congr i v₁ v₂ ω h := by
    cases i with
    | Z => rfl
    | X => dsimp only; rw [h .Z rfl]
    | W => dsimp only; rw [h .X (Or.inl rfl), h .Z (Or.inr rfl)]
    | Y => dsimp only; rw [h .X (Or.inl rfl), h .Z (Or.inr (Or.inl rfl)),
        h .W (Or.inr (Or.inr rfl))]
  sol ω
    | .Z => .up (M.obsZ ω)
    | .X => .up (M.obsX ω)
    | .W => .up (M.obsW ω)
    | .Y => .up (M.obsY ω)
  sol_spec ω i := by cases i <;> rfl
  exogDist := μ

@[simp]
theorem toStructuralCausalModel_causalDigraph [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) :
    (M.toStructuralCausalModel μ).causalDigraph = sfmDigraph := by
  ext i j
  cases i <;> cases j <;> simp [toStructuralCausalModel]

@[simp]
theorem toStructuralCausalModel_sol_Z [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) (ω : Ω) :
    ((M.toStructuralCausalModel μ).sol ω .Z).down = M.obsZ ω := rfl

@[simp]
theorem toStructuralCausalModel_sol_X [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) (ω : Ω) :
    ((M.toStructuralCausalModel μ).sol ω .X).down = M.obsX ω := rfl

@[simp]
theorem toStructuralCausalModel_sol_W [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) (ω : Ω) :
    ((M.toStructuralCausalModel μ).sol ω .W).down = M.obsW ω := rfl

@[simp]
theorem toStructuralCausalModel_sol_Y [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) (ω : Ω) :
    ((M.toStructuralCausalModel μ).sol ω .Y).down = M.obsY ω := rfl

/-- Interventional submodel $\mathcal{M}_x$ clamping `{.X}` to `x` in `toStructuralCausalModel`. -/
def submodelDoX [MeasurableSpace Ω] [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW]
    [MeasurableSpace UY] (μ : Measure Ω) (x : XVal) :
    StructuralCausalModel SFMVar (SFMVal ZVal XVal WVal) (Fin 4) Ω :=
  (M.toStructuralCausalModel μ).submodel ({.X} : Set SFMVar)
    (fun i hi ↦ by cases i <;> first | exact .up x | cases hi)
    (fun ω ↦ fun
      | .Z => .up (M.obsZ ω) | .X => .up x | .W => .up (M.poW x ω) | .Y => .up (M.poY x ω))
    (fun ω i ↦ by cases i <;> rfl)

@[simp]
theorem submodelDoX_potentialResponse_W [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) (x : XVal)
    (ω : Ω) : ((M.submodelDoX μ x).potentialResponse ω .W).down = M.poW x ω := rfl

@[simp]
theorem submodelDoX_potentialResponse_Y [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) (x : XVal)
    (ω : Ω) : ((M.submodelDoX μ x).potentialResponse ω .Y).down = M.poY x ω := rfl

theorem submodelDoX_causalDigraph [MeasurableSpace Ω] [MeasurableSpace UZ] [MeasurableSpace UX]
    [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) (x : XVal) :
    (M.submodelDoX μ x).causalDigraph = sfmDigraph.deleteInEdges {.X} := by
  rw [submodelDoX, StructuralCausalModel.submodel_causalDigraph_eq_deleteInEdges,
    toStructuralCausalModel_causalDigraph]

/-- Interventional submodel $\mathcal{M}_{x, w}$ clamping `{.X, .W}` to `(x, w)`. -/
def submodelDoXW [MeasurableSpace Ω] [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW]
    [MeasurableSpace UY] (μ : Measure Ω) (x : XVal) (w : WVal) :
    StructuralCausalModel SFMVar (SFMVal ZVal XVal WVal) (Fin 4) Ω :=
  (M.toStructuralCausalModel μ).submodel ({.X, .W} : Set SFMVar)
    (fun i hi ↦ by
      cases i with
      | X => exact .up x
      | W => exact .up w
      | Z => simp at hi
      | Y => simp at hi)
    (fun ω ↦ fun
      | .Z => .up (M.obsZ ω) | .X => .up x | .W => .up w | .Y => .up (M.poYXW x w ω))
    (fun ω i ↦ by cases i <;> rfl)

@[simp]
theorem submodelDoXW_potentialResponse_Y [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω) (x : XVal)
    (w : WVal) (ω : Ω) :
    ((M.submodelDoXW μ x w).potentialResponse ω .Y).down = M.poYXW x w ω := rfl

theorem poYNested_eq_submodel_potentialResponse [MeasurableSpace Ω] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] (μ : Measure Ω)
    (x_y x_w : XVal) (ω : Ω) :
    M.poYNested x_y x_w ω =
      ((M.submodelDoXW μ x_y ((M.submodelDoX μ x_w).potentialResponse ω .W).down).potentialResponse
        ω .Y).down := rfl

/-- **Markovianity** of `M` under measure `μ`: measurable, mutually independent exogenous
variables `(uZ, uX, uW, uY)` and jointly measurable mechanisms `(fZ, fX, fW, fY)`. -/
structure IsMarkovian [mΩ : MeasurableSpace Ω] [MeasurableSpace ZVal] [MeasurableSpace XVal]
    [MeasurableSpace WVal] [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW]
    [MeasurableSpace UY] (μ : Measure Ω) : Prop where
  measurable_uZ : Measurable M.uZ
  measurable_uX : Measurable M.uX
  measurable_uW : Measurable M.uW
  measurable_uY : Measurable M.uY
  measurable_fZ : Measurable M.fZ
  measurable_fX : Measurable (Function.uncurry M.fX)
  measurable_fW : Measurable (fun p : XVal × ZVal × UW ↦ M.fW p.1 p.2.1 p.2.2)
  measurable_fY : Measurable (fun p : XVal × ZVal × WVal × UY ↦ M.fY p.1 p.2.1 p.2.2.1 p.2.2.2)
  indep_exog : iIndep M.exogMeasurableSpace μ

section MarkovianHelpers

variable {M} [mΩ : MeasurableSpace Ω] [MeasurableSpace ZVal] [MeasurableSpace XVal]
  [MeasurableSpace WVal] [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW]
  [MeasurableSpace UY] {μ : Measure Ω}

theorem IsMarkovian.exog_le (hM : M.IsMarkovian μ) (i : Fin 4) :
    M.exogMeasurableSpace i ≤ mΩ := by
  fin_cases i
  exacts [hM.measurable_uZ.comap_le, hM.measurable_uX.comap_le, hM.measurable_uW.comap_le,
    hM.measurable_uY.comap_le]

/-- Under `IsMarkovian`, the bidirected confounding graph of `toStructuralCausalModel` is empty. -/
theorem IsMarkovian.toStructuralCausalModel_bidirectedGraph_eq_bot (hM : M.IsMarkovian μ) :
    (M.toStructuralCausalModel μ).bidirectedGraph = ⊥ := by
  refine (M.toStructuralCausalModel μ).bidirectedGraph_eq_bot_of_iIndep ?_ hM.exog_le hM.indep_exog
  intro i j hne
  cases i <;> cases j <;> simp_all [toStructuralCausalModel]

theorem IsMarkovian.indep_biSup_disjoint (hM : M.IsMarkovian μ) {S T : Set (Fin 4)}
    (hST : Disjoint S T) :
    Indep (⨆ i ∈ S, M.exogMeasurableSpace i) (⨆ i ∈ T, M.exogMeasurableSpace i) μ :=
  indep_iSup_of_disjoint hM.exog_le hM.indep_exog hST

theorem IsMarkovian.biSup_le (hM : M.IsMarkovian μ) (S : Set (Fin 4)) :
    (⨆ i ∈ S, M.exogMeasurableSpace i) ≤ mΩ :=
  iSup₂_le fun i _ ↦ hM.exog_le i

theorem IsMarkovian.measurable_uZ_biSup (_hM : M.IsMarkovian μ) {S : Set (Fin 4)} (h0 : 0 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.uZ := by
  let mS : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  have hle : MeasurableSpace.comap M.uZ inferInstance ≤ mS := le_biSup M.exogMeasurableSpace h0
  let : MeasurableSpace Ω := mS
  exact Measurable.of_comap_le hle

theorem IsMarkovian.measurable_uX_biSup (_hM : M.IsMarkovian μ) {S : Set (Fin 4)} (h1 : 1 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.uX := by
  let mS : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  have hle : MeasurableSpace.comap M.uX inferInstance ≤ mS := le_biSup M.exogMeasurableSpace h1
  let : MeasurableSpace Ω := mS
  exact Measurable.of_comap_le hle

theorem IsMarkovian.measurable_uW_biSup (_hM : M.IsMarkovian μ) {S : Set (Fin 4)} (h2 : 2 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.uW := by
  let mS : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  have hle : MeasurableSpace.comap M.uW inferInstance ≤ mS := le_biSup M.exogMeasurableSpace h2
  let : MeasurableSpace Ω := mS
  exact Measurable.of_comap_le hle

theorem IsMarkovian.measurable_uY_biSup (_hM : M.IsMarkovian μ) {S : Set (Fin 4)} (h3 : 3 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.uY := by
  let mS : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  have hle : MeasurableSpace.comap M.uY inferInstance ≤ mS := le_biSup M.exogMeasurableSpace h3
  let : MeasurableSpace Ω := mS
  exact Measurable.of_comap_le hle

theorem IsMarkovian.measurable_obsZ_biSup (hM : M.IsMarkovian μ) {S : Set (Fin 4)} (h0 : 0 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.obsZ := by
  have hfZ := hM.measurable_fZ
  have huZ := hM.measurable_uZ_biSup h0
  let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  exact hfZ.comp huZ

theorem IsMarkovian.measurable_obsX_biSup (hM : M.IsMarkovian μ) {S : Set (Fin 4)}
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.obsX := by
  have hfX := hM.measurable_fX
  have hZ := hM.measurable_obsZ_biSup h0
  have huX := hM.measurable_uX_biSup h1
  let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  exact hfX.comp (hZ.prodMk huX)

theorem IsMarkovian.measurable_obsW_biSup (hM : M.IsMarkovian μ) {S : Set (Fin 4)}
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (h2 : 2 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] M.obsW := by
  have hfW := hM.measurable_fW
  have hX := hM.measurable_obsX_biSup h0 h1
  have hZ := hM.measurable_obsZ_biSup h0
  have huW := hM.measurable_uW_biSup h2
  let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  exact hfW.comp (hX.prodMk (hZ.prodMk huW))

theorem IsMarkovian.measurable_poW_biSup (hM : M.IsMarkovian μ) (x : XVal) {S : Set (Fin 4)}
    (h0 : 0 ∈ S) (h2 : 2 ∈ S) :
    Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] (M.poW x) := by
  have hfW := hM.measurable_fW
  have hZ := hM.measurable_obsZ_biSup h0
  have huW := hM.measurable_uW_biSup h2
  let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
  exact hfW.comp (measurable_const.prodMk (hZ.prodMk huW))

theorem IsMarkovian.measurable_obsZ (hM : M.IsMarkovian μ) : Measurable M.obsZ :=
  hM.measurable_fZ.comp hM.measurable_uZ

theorem IsMarkovian.measurable_obsX (hM : M.IsMarkovian μ) : Measurable M.obsX :=
  hM.measurable_fX.comp (hM.measurable_obsZ.prodMk hM.measurable_uX)

theorem IsMarkovian.measurable_obsW (hM : M.IsMarkovian μ) : Measurable M.obsW :=
  hM.measurable_fW.comp (hM.measurable_obsX.prodMk (hM.measurable_obsZ.prodMk hM.measurable_uW))

theorem IsMarkovian.measurable_obsY (hM : M.IsMarkovian μ) : Measurable M.obsY :=
  hM.measurable_fY.comp (hM.measurable_obsX.prodMk
    (hM.measurable_obsZ.prodMk (hM.measurable_obsW.prodMk hM.measurable_uY)))

theorem IsMarkovian.measurable_poW (hM : M.IsMarkovian μ) (x : XVal) : Measurable (M.poW x) :=
  hM.measurable_fW.comp (measurable_const.prodMk (hM.measurable_obsZ.prodMk hM.measurable_uW))

theorem IsMarkovian.measurable_poYNested (hM : M.IsMarkovian μ) (x_y x_w : XVal) :
    Measurable (M.poYNested x_y x_w) :=
  hM.measurable_fY.comp (measurable_const.prodMk
    (hM.measurable_obsZ.prodMk ((hM.measurable_poW x_w).prodMk hM.measurable_uY)))

end MarkovianHelpers

/-! ### Structural Interaction Criteria (Def. 8) and Canonical `x`-Specific Measures (Def. 10) -/

/-- Second-order structural cross-difference of $f_Y$ in $(X, W)$. -/
def strDEIEDiff (x0 x1 : XVal) (z : ZVal) (w0 w1 : WVal) (uY : UY) : ℝ :=
  M.fY x1 z w1 uY - M.fY x0 z w1 uY - (M.fY x1 z w0 uY - M.fY x0 z w0 uY)

theorem strDEIEDiff_def (x0 x1 : XVal) (z : ZVal) (w0 w1 : WVal) (uY : UY) :
    M.strDEIEDiff x0 x1 z w0 w1 uY =
      M.fY x1 z w1 uY - M.fY x0 z w1 uY - (M.fY x1 z w0 uY - M.fY x0 z w0 uY) := rfl

theorem strDEIEDiff_poYNested (x0 x1 : XVal) (ω : Ω) :
    M.strDEIEDiff x0 x1 (M.obsZ ω) (M.poW x0 ω) (M.poW x1 ω) (M.uY ω) =
      M.poY x1 ω - M.poYNested x0 x1 ω - (M.poYNested x1 x0 ω - M.poY x0 ω) := rfl

/-- Condition (iii) of Definition 8: $f_Y(x, z, w, u_Y) =
f_Y^{(1)}(x, z, u_Y) + f_Y^{(2)}(z, w, u_Y)$. -/
def NoFXWInteraction : Prop :=
  ∃ (fY1 : XVal → ZVal → UY → ℝ) (fY2 : ZVal → WVal → UY → ℝ),
    ∀ x z w uY, M.fY x z w uY = fY1 x z uY + fY2 z w uY

/-- Condition (iv) of Definition 8: $X$ is not an input to $f_W$. -/
def FWIndepX : Prop :=
  ∃ gW : ZVal → UW → WVal, ∀ x z uW, M.fW x z uW = gW z uW

/-- Condition that $Z$ is not an input to $f_X$. -/
def FXIndepZ : Prop :=
  ∃ gX : UX → XVal, ∀ z uX, M.fX z uX = gX uX

/-- **Definition 8 (TE-SE part on SFM)**: `Str-TE-SE = 0` via the reduced
confounded mechanism `M.toConfoundedSCM`. -/
def StrTESEZero : Prop := M.toConfoundedSCM.StrTESEZero

/-- **Definition 8 (DE-IE part)**: `Str-DE-IE = 0` holds iff either
`NoFXWInteraction` (iii) or `FWIndepX` (iv) holds. -/
def StrDEIEZero : Prop := M.NoFXWInteraction ∨ M.FWIndepX

theorem noFXWInteraction_def : M.NoFXWInteraction =
    (∃ (fY1 : XVal → ZVal → UY → ℝ) (fY2 : ZVal → WVal → UY → ℝ),
      ∀ x z w uY, M.fY x z w uY = fY1 x z uY + fY2 z w uY) := rfl
theorem fWIndepX_def : M.FWIndepX = (∃ gW : ZVal → UW → WVal, ∀ x z uW, M.fW x z uW = gW z uW) :=
  rfl
theorem fXIndepZ_def : M.FXIndepZ = (∃ gX : UX → XVal, ∀ z uX, M.fX z uX = gX uX) := rfl
theorem strTESEZero_def : M.StrTESEZero = M.toConfoundedSCM.StrTESEZero := rfl
theorem strDEIEZero_def : M.StrDEIEZero = (M.NoFXWInteraction ∨ M.FWIndepX) := rfl

/-- Additive separability `NoFXWInteraction` is equivalent (on nonempty `XVal`, `WVal`) to
vanishing of `strDEIEDiff` everywhere. -/
theorem noFXWInteraction_iff_strDEIEDiff_eq_zero [Nonempty XVal] [Nonempty WVal] :
    M.NoFXWInteraction ↔ ∀ x0 x1 z w0 w1 uY, M.strDEIEDiff x0 x1 z w0 w1 uY = 0 := by
  refine ⟨fun ⟨f1, f2, hf⟩ x0 x1 z w0 w1 uY ↦ by simp only [strDEIEDiff, hf]; ring, fun h ↦ ?_⟩
  obtain ⟨x0⟩ := ‹Nonempty XVal›; obtain ⟨w0⟩ := ‹Nonempty WVal›
  refine ⟨fun x z uY ↦ M.fY x z w0 uY, fun z w uY ↦ M.fY x0 z w uY - M.fY x0 z w0 uY,
    fun x z w uY ↦ ?_⟩
  dsimp only
  have h0 := h x0 x z w0 w uY
  unfold strDEIEDiff at h0
  linarith

section Expectations

variable [MeasurableSpace Ω]

/-- Counterfactual outcome risk $p_y(x, z, w) := \mathbb{E}_\mu[Y_{x, z, w}]$. -/
noncomputable def outcomeRisk (μ : Measure Ω) (x : XVal) (z : ZVal) (w : WVal) : ℝ :=
  ∫ ω, M.poYXZW x z w ω ∂μ

/-- Unit-level potential risk $P_x(\omega) := p_y(x, Z(\omega), W_x(\omega))$. -/
noncomputable def poRisk (μ : Measure Ω) (x : XVal) (ω : Ω) : ℝ :=
  M.outcomeRisk μ x (M.obsZ ω) (M.poW x ω)

/-- Unit-level nested potential risk $P_{x_y, W_{x_w}}(\omega)$. -/
noncomputable def poRiskNested (μ : Measure Ω) (x_y x_w : XVal) (ω : Ω) : ℝ :=
  M.outcomeRisk μ x_y (M.obsZ ω) (M.poW x_w ω)

/-- Controlled-$z$ nested potential risk $p_y(x_y, z, W_{x_w, z}(\omega))$. -/
noncomputable def poRiskNestedZ (μ : Measure Ω) (x_y x_w : XVal) (z : ZVal) (ω : Ω) : ℝ :=
  M.outcomeRisk μ x_y z (M.poWXZ x_w z ω)

theorem outcomeRisk_def (μ : Measure Ω) (x : XVal) (z : ZVal) (w : WVal) :
    M.outcomeRisk μ x z w = ∫ ω, M.poYXZW x z w ω ∂μ := rfl
theorem poRisk_def (μ : Measure Ω) (x : XVal) (ω : Ω) :
    M.poRisk μ x ω = M.outcomeRisk μ x (M.obsZ ω) (M.poW x ω) := rfl
theorem poRiskNested_def (μ : Measure Ω) (x_y x_w : XVal) (ω : Ω) :
    M.poRiskNested μ x_y x_w ω = M.outcomeRisk μ x_y (M.obsZ ω) (M.poW x_w ω) := rfl
theorem poRiskNestedZ_def (μ : Measure Ω) (x_y x_w : XVal) (z : ZVal) (ω : Ω) :
    M.poRiskNestedZ μ x_y x_w z ω = M.outcomeRisk μ x_y z (M.poWXZ x_w z ω) := rfl
@[simp] theorem poRiskNested_self (μ : Measure Ω) (x : XVal) :
    M.poRiskNested μ x x = M.poRisk μ x := rfl
@[simp] theorem poRiskNestedZ_obsZ (μ : Measure Ω) (x_y x_w : XVal) (ω : Ω) :
    M.poRiskNestedZ μ x_y x_w (M.obsZ ω) ω = M.poRiskNested μ x_y x_w ω := rfl
@[simp] theorem poRisk_obs (μ : Measure Ω) (ω : Ω) :
    M.poRisk μ (M.obsX ω) ω = M.outcomeRisk μ (M.obsX ω) (M.obsZ ω) (M.obsW ω) := rfl

/-- Under `IsMarkovian`, conditioning `poYNested x_y x_w` on any $\sigma(U_Z, U_X, U_W)$-measurable
event equals conditioning `poRiskNested μ x_y x_w`. -/
theorem IsMarkovian.condExpEvent_poYNested_eq_condExpEvent_poRiskNested
    {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    [MeasurableSpace ZVal] [MeasurableSpace XVal] [MeasurableSpace WVal]
    [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hM : M.IsMarkovian μ) {x_y x_w : XVal} {E : Set Ω}
    (hE : MeasurableSet[⨆ i ∈ ({0, 1, 2} : Set (Fin 4)), M.exogMeasurableSpace i] E)
    (hInt : Integrable (M.poYNested x_y x_w) μ) :
    condExpEvent μ (M.poYNested x_y x_w) E = condExpEvent μ (M.poRiskNested μ x_y x_w) E := by
  let S : Set (Fin 4) := {0, 1, 2}
  let T : Set (Fin 4) := {3}
  have hST : Disjoint S T := by rw [Set.disjoint_left]; rintro i hi hT; simp [S, T] at hi hT; omega
  have hZW : Measurable[⨆ i ∈ S, M.exogMeasurableSpace i]
      (fun ω ↦ (M.obsZ ω, M.poW x_w ω)) := by
    have hZ := hM.measurable_obsZ_biSup (S := S) (by simp [S])
    have hW := hM.measurable_poW_biSup x_w (S := S) (by simp [S]) (by simp [S])
    let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i
    exact hZ.prodMk hW
  have huY := hM.measurable_uY_biSup (S := T) (by simp [T])
  have hF : Measurable (Function.uncurry fun (zw : ZVal × WVal) uY ↦ M.fY x_y zw.1 zw.2 uY) :=
    hM.measurable_fY.comp (measurable_const.prodMk
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact condExpEvent_comp_eq_condExpEvent_integral_of_indep
    (hM.biSup_le S) (hM.biSup_le T) (hM.indep_biSup_disjoint hST) hZW huY hE hF hInt

/-- Conditional nested counterfactual expectation $\mathrm{PO}(x_y, x_w, x_z) :=
\mathbb{E}_\mu[Y_{x_y, W_{x_w}} \mid X = x_z]$. -/
noncomputable def poExp (μ : Measure Ω) (x_y x_w x_z : XVal) : ℝ :=
  condExpEvent μ (M.poYNested x_y x_w) (M.eventX x_z)

theorem poExp_def (μ : Measure Ω) (x_y x_w x_z : XVal) :
    M.poExp μ x_y x_w x_z = condExpEvent μ (M.poYNested x_y x_w) (M.eventX x_z) := rfl

/-- Marginal nested counterfactual expectation $\mathbb{E}_\mu[Y_{x_y, W_{x_w}}]$. -/
noncomputable def poExpMarginal (μ : Measure Ω) (x_y x_w : XVal) : ℝ :=
  condExpEvent μ (M.poYNested x_y x_w) Set.univ

theorem poExpMarginal_def (μ : Measure Ω) (x_y x_w : XVal) :
    M.poExpMarginal μ x_y x_w = condExpEvent μ (M.poYNested x_y x_w) Set.univ := rfl

@[simp]
theorem condExpEvent_obsY_eventX (μ : Measure Ω) (x : XVal) :
    condExpEvent μ M.obsY (M.eventX x) = M.poExp μ x x x :=
  condExpEvent_congr fun ω hω ↦ by rw [mem_eventX] at hω; rw [← M.poYNested_obs ω, hω]

@[simp]
theorem condExpEvent_poY_eventX (μ : Measure Ω) (x x_z : XVal) :
    condExpEvent μ (M.poY x) (M.eventX x_z) = M.poExp μ x x x_z := rfl

/-- Total variation $\mathrm{TV}_{x_0, x_1}(y) = \mathbb{E}[Y \mid X = x_1] -
\mathbb{E}[Y \mid X = x_0]$. -/
noncomputable def tv (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  condExpEvent μ M.obsY (M.eventX x1) - condExpEvent μ M.obsY (M.eventX x0)

theorem tv_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.tv μ x0 x1 =
      condExpEvent μ M.obsY (M.eventX x1) - condExpEvent μ M.obsY (M.eventX x0) := rfl

theorem tv_eq_poExp_sub (μ : Measure Ω) (x0 x1 : XVal) :
    M.tv μ x0 x1 = M.poExp μ x1 x1 x1 - M.poExp μ x0 x0 x0 := by simp [tv]

/-- Average treatment effect / total effect $\mathrm{TE}_{x_0, x_1}(y) =
\mathbb{E}[Y_{x_1}] - \mathbb{E}[Y_{x_0}]$. -/
noncomputable def te (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  condExpEvent μ (M.poY x1) Set.univ - condExpEvent μ (M.poY x0) Set.univ

theorem te_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.te μ x0 x1 = condExpEvent μ (M.poY x1) Set.univ - condExpEvent μ (M.poY x0) Set.univ := rfl

/-- Effect of treatment on the treated $\mathrm{ETT}_{x_0, x_1}(y) =
\mathbb{E}[Y_{x_1} \mid x_0] - \mathbb{E}[Y_{x_0} \mid x_0]$. -/
noncomputable def ett (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  M.poExp μ x1 x1 x0 - M.poExp μ x0 x0 x0

theorem ett_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.ett μ x0 x1 = M.poExp μ x1 x1 x0 - M.poExp μ x0 x0 x0 := rfl

/-- Reverse-transition spurious contrast $\mathbb{E}[Y_{x_1} \mid x_0] - \mathbb{E}[Y_{x_1} \mid
x_1]$ appearing in the confounded decomposition of Example 1 (`sections/1Intro.tex`, line 82). -/
noncomputable def xSEReverse (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  M.poExp μ x1 x1 x0 - M.poExp μ x1 x1 x1

theorem xSEReverse_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.xSEReverse μ x0 x1 = M.poExp μ x1 x1 x0 - M.poExp μ x1 x1 x1 := rfl

/-- Natural direct effect $\mathrm{NDE}_{x_0, x_1}(y) = \mathbb{E}[Y_{x_1, W_{x_0}}] -
\mathbb{E}[Y_{x_0}]$. -/
noncomputable def nde (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  M.poExpMarginal μ x1 x0 - M.poExpMarginal μ x0 x0

theorem nde_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.nde μ x0 x1 = M.poExpMarginal μ x1 x0 - M.poExpMarginal μ x0 x0 := rfl

/-- Reverse-transition natural indirect effect $\mathrm{NIE}_{x_1, x_0}(y) =
\mathbb{E}[Y_{x_1, W_{x_0}}] - \mathbb{E}[Y_{x_1}]$. -/
noncomputable def nie (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  M.poExpMarginal μ x1 x0 - M.poExpMarginal μ x1 x1

theorem nie_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.nie μ x0 x1 = M.poExpMarginal μ x1 x0 - M.poExpMarginal μ x1 x1 := rfl

/-- Forward-transition pure indirect effect $\mathbb{E}[Y_{x_0, W_{x_1}}] - \mathbb{E}[Y_{x_0}]$
appearing in VanderWeele's decomposition. -/
noncomputable def pie (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  M.poExpMarginal μ x0 x1 - M.poExpMarginal μ x0 x0

theorem pie_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.pie μ x0 x1 = M.poExpMarginal μ x0 x1 - M.poExpMarginal μ x0 x0 := rfl

/-- Marginal mediated interaction $\mathbb{E}[Y_{x_1, W_{x_1}} - Y_{x_0, W_{x_1}}] -
\mathbb{E}[Y_{x_1, W_{x_0}} - Y_{x_0, W_{x_0}}]$. -/
noncomputable def deieMarginal (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  (M.poExpMarginal μ x1 x1 - M.poExpMarginal μ x0 x1) -
    (M.poExpMarginal μ x1 x0 - M.poExpMarginal μ x0 x0)

theorem deieMarginal_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.deieMarginal μ x0 x1 =
      (M.poExpMarginal μ x1 x1 - M.poExpMarginal μ x0 x1) -
        (M.poExpMarginal μ x1 x0 - M.poExpMarginal μ x0 x0) := rfl

/-- **Definition 10**: $x$-specific total effect
$x\text{-TE}_{x_0, x_1}(y \mid x) = \mathbb{E}(Y_{x_1} \mid x) - \mathbb{E}(Y_{x_0} \mid x)$. -/
noncomputable def xTE (μ : Measure Ω) (x0 x1 x : XVal) : ℝ :=
  M.poExp μ x1 x1 x - M.poExp μ x0 x0 x

theorem xTE_def (μ : Measure Ω) (x0 x1 x : XVal) :
    M.xTE μ x0 x1 x = M.poExp μ x1 x1 x - M.poExp μ x0 x0 x := rfl

/-- **Definition 10**: $x$-specific direct effect
$x\text{-DE}_{x_0, x_1}(y \mid x) = \mathbb{E}(Y_{x_1, W_{x_0}} \mid x) -
\mathbb{E}(Y_{x_0} \mid x)$. -/
noncomputable def xDE (μ : Measure Ω) (x0 x1 x : XVal) : ℝ :=
  M.poExp μ x1 x0 x - M.poExp μ x0 x0 x

theorem xDE_def (μ : Measure Ω) (x0 x1 x : XVal) :
    M.xDE μ x0 x1 x = M.poExp μ x1 x0 x - M.poExp μ x0 x0 x := rfl

/-- **Definition 10**: $x$-specific indirect effect
$x\text{-IE}_{x_0, x_1}(y \mid x) = \mathbb{E}(Y_{x_0, W_{x_1}} \mid x) -
\mathbb{E}(Y_{x_0} \mid x)$. -/
noncomputable def xIE (μ : Measure Ω) (x0 x1 x : XVal) : ℝ :=
  M.poExp μ x0 x1 x - M.poExp μ x0 x0 x

theorem xIE_def (μ : Measure Ω) (x0 x1 x : XVal) :
    M.xIE μ x0 x1 x = M.poExp μ x0 x1 x - M.poExp μ x0 x0 x := rfl

/-- **Definition 10**: $x$-specific spurious effect
$x\text{-SE}_{x_0, x_1}(y) = \mathbb{E}(Y_{x_0} \mid x_1) - \mathbb{E}(Y_{x_0} \mid x_0)$. -/
noncomputable def xSE (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  M.poExp μ x0 x0 x1 - M.poExp μ x0 x0 x0

theorem xSE_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.xSE μ x0 x1 = M.poExp μ x0 x0 x1 - M.poExp μ x0 x0 x0 := rfl

/-- **Definition 10**: $x$-specific direct-indirect interaction
$x\text{-DE-IE}_{x_0, x_1}(y \mid x) = [\mathbb{E}(Y_{x_1, W_{x_1}} \mid x) -
\mathbb{E}(Y_{x_0, W_{x_1}} \mid x)] - [\mathbb{E}(Y_{x_1, W_{x_0}} \mid x) -
\mathbb{E}(Y_{x_0, W_{x_0}} \mid x)]$. -/
noncomputable def xDEIE (μ : Measure Ω) (x0 x1 x : XVal) : ℝ :=
  (M.poExp μ x1 x1 x - M.poExp μ x0 x1 x) - (M.poExp μ x1 x0 x - M.poExp μ x0 x0 x)

theorem xDEIE_def (μ : Measure Ω) (x0 x1 x : XVal) :
    M.xDEIE μ x0 x1 x =
      (M.poExp μ x1 x1 x - M.poExp μ x0 x1 x) - (M.poExp μ x1 x0 x - M.poExp μ x0 x0 x) := rfl

/-- **Definition 10**: $x$-specific total-spurious interaction
$x\text{-TE-SE}_{x_0, x_1}(y) = [\mathbb{E}(Y_{x_1} \mid x_1) - \mathbb{E}(Y_{x_0} \mid x_1)] -
[\mathbb{E}(Y_{x_1} \mid x_0) - \mathbb{E}(Y_{x_0} \mid x_0)]$. -/
noncomputable def xTESE (μ : Measure Ω) (x0 x1 : XVal) : ℝ :=
  (M.poExp μ x1 x1 x1 - M.poExp μ x0 x0 x1) - (M.poExp μ x1 x1 x0 - M.poExp μ x0 x0 x0)

theorem xTESE_def (μ : Measure Ω) (x0 x1 : XVal) :
    M.xTESE μ x0 x1 =
      (M.poExp μ x1 x1 x1 - M.poExp μ x0 x0 x1) - (M.poExp μ x1 x1 x0 - M.poExp μ x0 x0 x0) := rfl

/-- Bridge to canonical `ProbabilityTheory.avgTreatmentEffect` for binary treatments. -/
theorem te_eq_avgTreatmentEffect {M : StandardFairnessModel Ω ZVal Bool WVal UZ UX UW UY}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h0 : Integrable (M.poY false) μ)
    (h1 : Integrable (M.poY true) μ) :
    M.te μ false true = ProbabilityTheory.avgTreatmentEffect M.poY μ := by
  rw [te, condExpEvent_univ, condExpEvent_univ, ProbabilityTheory.avgTreatmentEffect_def,
    integral_sub h1 h0]

end Expectations

end StandardFairnessModel

end Papers.arxiv_2411_08861
