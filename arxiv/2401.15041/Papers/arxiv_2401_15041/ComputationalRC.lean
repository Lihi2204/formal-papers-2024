module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Künnemann, Marco Patrignani, Ethan
   Cecchetti, "Computationally Bounded Robust Compilation and Universally Composable Security",
   arXiv:2401.15041v1, https://arxiv.org/abs/2401.15041, DOI:
   https://doi.org/10.1109/CSF61375.2024.00024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2401_15041.Indistinguishability
public import Papers.arxiv_2401_15041.RobustCompilation

/-!
# Computational Robust Hyperproperty Preservation (`CRHC`, `CH`, and `≅`)

Formalizes Sections 3.1–3.3 and the computational and statistical instantiations of Section 4 of
Künnemann, Patrignani, and Cecchetti, *Computationally Bounded Robust Compilation and Universally
Composable Security* (`arXiv:2401.15041v1`):

* Security-parameterized traces `ParamTrace Act = (μ, ρ, n)` and slices `Behav_n(W)`
  (`main.tex:548-557`).
* Definition 5 (`def:prgm-comp-ind`): Computational Indistinguishability `≊` on trace sets and
  whole programs (`compInd`, `progCompInd`), restricted to non-probabilistic PPT environments so
  `traceBitWeight` aligns with `Axiom 2` (`ax:canon-env`).
* Definition 6 (`defn:comprhc`): Computationally-Robust Hyperproperty-Preserving Compilation
  (`CRHC`).
* The hyperproperty class `CH(F)` and `CH` (`compHyperOf`, `compHyper`, `main.tex:656-669`).
* Proposition 2 (`prop:comprhc-is-predrhc`): `PRHC(≊, poly_T, poly_S) ↔ CRHC`.
* Theorem 1 (`thm:comprhc-ch`, `compRHCisRHPX`): `CRHC ↔ PRHP(CH, poly_T, poly_S)`.
* Section 4.1 statistical indistinguishability `≅` (`statInd`, `main.tex:909`) and its
  hyperproperty-preservation theorem.
-/

public section

namespace Papers.arxiv_2401_15041

open scoped ENNReal NNReal

/-- A security-parameterized program execution trace `m = (μ, ρ, n)` (`main.tex:548-557`,
`main.tex:704`), consisting of a finite action sequence `actions`, its nonnegative probability
weight `prob`, and the security parameter `secParam`. -/
@[ext]
structure ParamTrace (Act : Type*) where
  /-- Finite sequence of actions `μ` (`main.tex:704`). -/
  actions : List Act
  /-- Execution probability weight `ρ` (`main.tex:548`). -/
  prob : ℝ≥0
  /-- Security parameter `n` (`main.tex:548`). -/
  secParam : ℕ

/-- The `n`-indexed behavior slice `Behav_n(W) = { (μ, ρ) | W ⇝ (μ, ρ, n) }`
(`main.tex:554`). -/
def behavAt {Prog Ctx Whole Act : Type*}
    (L : TraceSemantics Prog Ctx Whole (ParamTrace Act)) (n : ℕ) (W : Whole) :
    Set (List Act × ℝ≥0) :=
  { p | (W, ⟨p.1, p.2, n⟩) ∈ L.sem }

/-- Membership in `behavAt L n W`. -/
@[simp]
theorem mem_behavAt {Prog Ctx Whole Act : Type*}
    (L : TraceSemantics Prog Ctx Whole (ParamTrace Act)) {n : ℕ} {W : Whole}
    {p : List Act × ℝ≥0} :
    p ∈ behavAt L n W ↔ (W, ⟨p.1, p.2, n⟩) ∈ L.sem := by rfl

/-- The total weight assigned by a trace set `T : Set (ParamTrace Act)` to final bit `b` at
security parameter `n` when restricted to traces consistent with environment `Z`
(`T|_Z`, `main.tex:514-516`, `main.tex:556`). -/
noncomputable def traceBitWeight {Act Env : Type*}
    (consistent : Env → ℕ → List Act → Prop)
    (finalBit : List Act → Option Bool)
    (T : Set (ParamTrace Act)) (Z : Env) (n : ℕ) (b : Bool) : ℝ≥0∞ :=
  ∑' p : { p : List Act × ℝ≥0 //
      (⟨p.1, p.2, n⟩ : ParamTrace Act) ∈ T ∧ consistent Z n p.1 ∧ finalBit p.1 = some b },
    (p.1.2 : ℝ≥0∞)

/-- Series representation of `traceBitWeight`. -/
theorem traceBitWeight_eq_tsum {Act Env : Type*}
    (consistent : Env → ℕ → List Act → Prop)
    (finalBit : List Act → Option Bool)
    (T : Set (ParamTrace Act)) (Z : Env) (n : ℕ) (b : Bool) :
    traceBitWeight consistent finalBit T Z n b =
      ∑' p : { p : List Act × ℝ≥0 //
        (⟨p.1, p.2, n⟩ : ParamTrace Act) ∈ T ∧ consistent Z n p.1 ∧ finalBit p.1 = some b },
      (p.1.2 : ℝ≥0∞) := by
  rfl

section IndistRelations

variable {Act Env : Type*}
variable (consistent : Env → ℕ → List Act → Prop)
variable (finalBit : List Act → Option Bool)
variable (isPPT isNonProb : Env → Prop)

/-- **Definition 5** (`def:prgm-comp-ind`, `main.tex:566-572`, trace-set form): Two sets of
parameterized traces `T₁, T₂` are computationally indistinguishable (`T₁ ≊ T₂`) if for every
non-probabilistic PPT environment `Z`, their restricted output-bit weight ensembles are
indistinguishable (`WeightIndist`). The `isNonProb Z` restriction is required under `Axiom 2`
(`main.tex:711-716`) for subset restriction `traceBitWeight`; see `README.md`. -/
def compInd (T₁ T₂ : Set (ParamTrace Act)) : Prop :=
  ∀ Z, isPPT Z → isNonProb Z →
    WeightIndist (fun n ↦ traceBitWeight consistent finalBit T₁ Z n true)
      (fun n ↦ traceBitWeight consistent finalBit T₂ Z n true)

/-- Semantic characterization of `compInd`. -/
theorem compInd_iff {T₁ T₂ : Set (ParamTrace Act)} :
    compInd consistent finalBit isPPT isNonProb T₁ T₂ ↔
      ∀ Z, isPPT Z → isNonProb Z →
        WeightIndist (fun n ↦ traceBitWeight consistent finalBit T₁ Z n true)
          (fun n ↦ traceBitWeight consistent finalBit T₂ Z n true) :=
  Iff.rfl

/-- **Definition 5** (`def:prgm-comp-ind`, `main.tex:566-572`, whole-program form): Whole programs
`W₁` and `W₂` have computationally indistinguishable behavior (`W₁ ≊ W₂`) if their behaviors
satisfy `compInd`. -/
def progCompInd {Prog₁ Ctx₁ Whole₁ Prog₂ Ctx₂ Whole₂ : Type*}
    (L₁ : TraceSemantics Prog₁ Ctx₁ Whole₁ (ParamTrace Act))
    (L₂ : TraceSemantics Prog₂ Ctx₂ Whole₂ (ParamTrace Act))
    (W₁ : Whole₁) (W₂ : Whole₂) : Prop :=
  compInd consistent finalBit isPPT isNonProb (L₁.behav W₁) (L₂.behav W₂)

/-- `compInd` is reflexive. -/
theorem compInd_refl (T : Set (ParamTrace Act)) :
    compInd consistent finalBit isPPT isNonProb T T :=
  fun _ _ _ ↦ weightIndist_refl _

/-- `compInd` is symmetric. -/
theorem compInd_symm {T₁ T₂ : Set (ParamTrace Act)}
    (h : compInd consistent finalBit isPPT isNonProb T₁ T₂) :
    compInd consistent finalBit isPPT isNonProb T₂ T₁ :=
  fun Z hZ hnp ↦ weightIndist_symm (h Z hZ hnp)

/-- `compInd` is transitive. -/
theorem compInd_trans {T₁ T₂ T₃ : Set (ParamTrace Act)}
    (h₁₂ : compInd consistent finalBit isPPT isNonProb T₁ T₂)
    (h₂₃ : compInd consistent finalBit isPPT isNonProb T₂ T₃) :
    compInd consistent finalBit isPPT isNonProb T₁ T₃ :=
  fun Z hZ hnp ↦ weightIndist_trans (h₁₂ Z hZ hnp) (h₂₃ Z hZ hnp)

/-- **Section 4.1** (`main.tex:909`): Statistical indistinguishability `T₁ ≅ T₂` leaves
environments computationally unbounded while restricting to non-probabilistic environments
(`isNonProb Z`) so `traceBitWeight` aligns with `Axiom 2` (`main.tex:711-716`); see `README.md`. -/
def statInd (T₁ T₂ : Set (ParamTrace Act)) : Prop :=
  ∀ Z, isNonProb Z →
    WeightIndist (fun n ↦ traceBitWeight consistent finalBit T₁ Z n true)
      (fun n ↦ traceBitWeight consistent finalBit T₂ Z n true)

/-- Semantic characterization of `statInd`. -/
theorem statInd_iff {T₁ T₂ : Set (ParamTrace Act)} :
    statInd consistent finalBit isNonProb T₁ T₂ ↔
      ∀ Z, isNonProb Z →
        WeightIndist (fun n ↦ traceBitWeight consistent finalBit T₁ Z n true)
          (fun n ↦ traceBitWeight consistent finalBit T₂ Z n true) :=
  Iff.rfl

/-- `statInd` is reflexive. -/
theorem statInd_refl (T : Set (ParamTrace Act)) :
    statInd consistent finalBit isNonProb T T :=
  fun _ _ ↦ weightIndist_refl _

/-- `statInd` is symmetric. -/
theorem statInd_symm {T₁ T₂ : Set (ParamTrace Act)}
    (h : statInd consistent finalBit isNonProb T₁ T₂) :
    statInd consistent finalBit isNonProb T₂ T₁ :=
  fun Z hnp ↦ weightIndist_symm (h Z hnp)

/-- `statInd` is transitive. -/
theorem statInd_trans {T₁ T₂ T₃ : Set (ParamTrace Act)}
    (h₁₂ : statInd consistent finalBit isNonProb T₁ T₂)
    (h₂₃ : statInd consistent finalBit isNonProb T₂ T₃) :
    statInd consistent finalBit isNonProb T₁ T₃ :=
  fun Z hnp ↦ weightIndist_trans (h₁₂ Z hnp) (h₂₃ Z hnp)

/-- Statistical indistinguishability implies computational indistinguishability. -/
theorem statInd_imp_compInd {T₁ T₂ : Set (ParamTrace Act)}
    (h : statInd consistent finalBit isNonProb T₁ T₂) :
    compInd consistent finalBit isPPT isNonProb T₁ T₂ :=
  fun Z _ hnp ↦ h Z hnp

end IndistRelations

section CompRC

variable {SrcProg SrcCtx SrcWhole TrgProg TrgCtx TrgWhole Act Env : Type*}
variable (L_S : TraceSemantics SrcProg SrcCtx SrcWhole (ParamTrace Act))
variable (L_T : TraceSemantics TrgProg TrgCtx TrgWhole (ParamTrace Act))
variable (consistent : Env → ℕ → List Act → Prop)
variable (finalBit : List Act → Option Bool)
variable (isPPT isNonProb : Env → Prop)
variable (polyT : TrgWhole → Prop) (polyS : SrcWhole → Prop)

/-- **Definition 6** (`defn:comprhc`, `main.tex:598-603`): Computationally-Robust
Hyperproperty-Preserving Compiler (`⊢ ⟦·⟧ : CRHC`). -/
def CRHC (comp : SrcProg → TrgProg) : Prop :=
  ∀ P A_T, polyT (L_T.link A_T (comp P)) →
    ∃ A_S, polyS (L_S.link A_S P) ∧
      progCompInd consistent finalBit isPPT isNonProb L_T L_S
        (L_T.link A_T (comp P)) (L_S.link A_S P)

/-- **Proposition 2** (`prop:comprhc-is-predrhc`, `main.tex:814-816`):
`PRHC(≊, poly_T, poly_S)` expresses `CRHC`. -/
theorem prhc_compInd_iff_crhc (comp : SrcProg → TrgProg) :
    PRHC L_S L_T (compInd consistent finalBit isPPT isNonProb) polyT polyS comp ↔
      CRHC L_S L_T consistent finalBit isPPT isNonProb polyT polyS comp := by
  rw [prhc_iff]
  rfl

/-- The hyperproperty `CH(F)` (`main.tex:656-659`): trace sets computationally indistinguishable
(over non-probabilistic PPT environments, matching `compInd` and `Axiom 2`) from `Behav(S ⋈ F)`
for some polynomial-time source context `S`; see `README.md`. -/
def compHyperOf (F : SrcProg) : Set (Set (ParamTrace Act)) :=
  { T | ∃ S, polyS (L_S.link S F) ∧
    ∀ Z, isPPT Z → isNonProb Z →
      WeightIndist (fun n ↦ traceBitWeight consistent finalBit T Z n true)
        (fun n ↦ traceBitWeight consistent finalBit (L_S.behav (L_S.link S F)) Z n true) }

/-- The hyperproperty class `CH = { H | ∃ F, H = CH(F) }` (`main.tex:669`). -/
def compHyper : Set (Set (Set (ParamTrace Act))) :=
  { H | ∃ F, H = compHyperOf L_S consistent finalBit isPPT isNonProb polyS F }

/-- **Section 4** (`main.tex:878`): `CH(F) = Hyp_{≊, poly_S}(F)`. -/
theorem compHyperOf_eq_hypEq (F : SrcProg) :
    compHyperOf L_S consistent finalBit isPPT isNonProb polyS F =
      hypEq L_S (compInd consistent finalBit isPPT isNonProb) polyS F := by
  ext T
  rw [mem_hypEq_iff]
  rfl

/-- **Section 4** (`main.tex:879`): `CH = HypCls_{≊, poly_S}`. -/
theorem compHyper_eq_hypEqCls :
    compHyper L_S consistent finalBit isPPT isNonProb polyS =
      hypEqCls L_S (compInd consistent finalBit isPPT isNonProb) polyS := by
  ext H
  rw [mem_hypEqCls_iff]
  simp only [compHyper, Set.mem_ofPred_eq, compHyperOf_eq_hypEq]

/-- **Theorem 1** (`thm:comprhc-ch`, `main.tex:671-679`, Isabelle `compRHCisRHPX`):
A compiler satisfies `CRHC` if and only if it computationally preserves the hyperproperty class
`CH`, obtained as a specialization of Theorem 3 (`prhc_iff_prhp_hypEqCls`) via Proposition 2
(`prhc_compInd_iff_crhc`), matching `main.tex:878-881`. -/
theorem crhc_iff_prhp_compHyper (comp : SrcProg → TrgProg) :
    CRHC L_S L_T consistent finalBit isPPT isNonProb polyT polyS comp ↔
      PRHP L_S L_T (compHyper L_S consistent finalBit isPPT isNonProb polyS)
        polyT polyS comp := by
  rw [← prhc_compInd_iff_crhc, compHyper_eq_hypEqCls]
  exact prhc_iff_prhp_hypEqCls L_S L_T
    (compInd_refl consistent finalBit isPPT isNonProb)
    (fun _ _ _ h₁ h₂ ↦ compInd_trans consistent finalBit isPPT isNonProb h₁ h₂)
    polyT polyS comp

/-- Expanded form of **Theorem 1** (`thm:comprhc-ch`, `main.tex:674-678`). -/
theorem crhc_iff_forall_compHyper (comp : SrcProg → TrgProg) :
    CRHC L_S L_T consistent finalBit isPPT isNonProb polyT polyS comp ↔
      ∀ H ∈ compHyper L_S consistent finalBit isPPT isNonProb polyS, ∀ P,
        (∀ A_S, polyS (L_S.link A_S P) → L_S.behav (L_S.link A_S P) ∈ H) →
        (∀ A_T, polyT (L_T.link A_T (comp P)) → L_T.behav (L_T.link A_T (comp P)) ∈ H) := by
  rw [crhc_iff_prhp_compHyper, prhp_iff]

/-- **Section 4.1** (`main.tex:906-914`): Specialization of Theorem 3 to statistical
indistinguishability `≅` with trivial predicates `True`. -/
theorem prhc_statInd_iff_prhp (comp : SrcProg → TrgProg) :
    PRHC L_S L_T (statInd consistent finalBit isNonProb) (fun _ ↦ True) (fun _ ↦ True) comp ↔
      PRHP L_S L_T
        (hypEqCls L_S (statInd consistent finalBit isNonProb) (fun _ ↦ True))
        (fun _ ↦ True) (fun _ ↦ True) comp :=
  prhc_iff_prhp_hypEqCls L_S L_T
    (statInd_refl consistent finalBit isNonProb)
    (fun _ _ _ h₁ h₂ ↦ statInd_trans consistent finalBit isNonProb h₁ h₂)
    (fun _ ↦ True) (fun _ ↦ True) comp

end CompRC

end Papers.arxiv_2401_15041
