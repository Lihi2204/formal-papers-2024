module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Wang, Kaiwen Hu, Sharut Gupta, Ziyu
   Ye, Yisen Wang, Stefanie Jegelka, "Understanding the Role of Equivariance in Self-supervised
   Learning", arXiv:2411.06508 (v1), https://arxiv.org/abs/2411.06508. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Additive Equivariant SSL Data Generation Model (`arXiv:2411.06508v1`)

Formalization of Section 4.3 (`\label{sec:toy-model}`, Eq. (3) `\label{eq:sum-transform}`) and
Section 4.3 Theorem 2 (`\label{thm:additive-problem}`, Appendix A.4) of Wang et al.,
*"Understanding the Role of Equivariance in Self-supervised Learning"* (`arXiv:2411.06508v1`,
<https://arxiv.org/abs/2411.06508>).

All declarations are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2411.06508».additiveProbMeasure`, `Papers.«arxiv-2411.06508».additiveSupport`,
  `Papers.«arxiv-2411.06508».additiveMixRV`, `Papers.«arxiv-2411.06508».additiveLowerBound`
- `Papers.«arxiv-2411.06508».condMutualInfoRVReal_additiveMix_eq`
- `Papers.«arxiv-2411.06508».condMutualInfoRVReal_additiveMix_le_one`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_additiveMix_eq_one_iff`
- `Papers.«arxiv-2411.06508».additiveLowerBound_le_condMutualInfoRVReal`,
  `Papers.«arxiv-2411.06508».additiveLowerBound_strictMono_left`,
  `Papers.«arxiv-2411.06508».tendsto_additiveLowerBound_atTop`,
  `Papers.«arxiv-2411.06508».tendsto_condMutualInfoRVReal_additiveMix_one_atTop`

## Source correspondence

- Section 4.3, Eq. (3) (`\label{eq:sum-transform}`, `\label{sec:toy-model}`):
  `additiveProbMeasure`, `additiveSupport`, `additiveMixRV`, `condMutualInfoRVReal_additiveMix_eq`
- Section 4.3, Theorem 2 (`\label{thm:additive-problem}`, Part 1):
  `condMutualInfoRVReal_additiveMix_le_one`, `condMutualInfoRVReal_additiveMix_eq_one_iff`
- Section 4.3, Theorem 2 (`\label{thm:additive-problem}`, Part 2): `additiveLowerBound`,
  `additiveLowerBound_le_condMutualInfoRVReal`, `additiveLowerBound_strictMono_left`,
  `tendsto_additiveLowerBound_atTop`, `tendsto_condMutualInfoRVReal_additiveMix_one_atTop`
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_06508

section Setup

/-- Joint probability measure of independent uniform categorical variables
$A \sim \mathrm{Cat}(N_A)$ and $C \sim \mathrm{Cat}(N_C)$ on `Fin N_A × Fin N_C`. -/
def additiveProbMeasure (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C] :
    Measure (Fin N_A × Fin N_C) :=
  (PMF.uniformFintype (Fin N_A)).toMeasure.prod (PMF.uniformFintype (Fin N_C)).toMeasure

lemma additiveProbMeasure_def (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C] :
    additiveProbMeasure N_A N_C =
      (PMF.uniformFintype (Fin N_A)).toMeasure.prod
        (PMF.uniformFintype (Fin N_C)).toMeasure := rfl

/-- `additiveProbMeasure N_A N_C` is a probability measure whenever `N_A` and `N_C` are nonzero. -/
instance instIsProbabilityMeasureAdditiveProbMeasure (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C] :
    IsProbabilityMeasure (additiveProbMeasure N_A N_C) := by
  rw [additiveProbMeasure_def]; infer_instance

/-- Real value $(a : \mathbb{R}) + \lambda (c : \mathbb{R})$ in the additive model
$X = A + \lambda C$. -/
def additiveMixVal (N_A N_C : ℕ) (lam : ℝ) (p : Fin N_A × Fin N_C) : ℝ :=
  (p.1 : ℝ) + lam * (p.2 : ℝ)

@[simp] lemma additiveMixVal_apply (N_A N_C : ℕ) (lam : ℝ) (p : Fin N_A × Fin N_C) :
    additiveMixVal N_A N_C lam p = (p.1 : ℝ) + lam * (p.2 : ℝ) := rfl

/-- Finite support `Finset ℝ` of values taken by $X = A + \lambda C$ on `Fin N_A × Fin N_C`. -/
def additiveSupport (N_A N_C : ℕ) (lam : ℝ) : Finset ℝ :=
  Finset.univ.image (additiveMixVal N_A N_C lam)

lemma additiveSupport_def (N_A N_C : ℕ) (lam : ℝ) :
    additiveSupport N_A N_C lam = Finset.univ.image (additiveMixVal N_A N_C lam) := rfl

/-- The random variable $X = A + \lambda C$ valued in its finite support subtype
`{x : ℝ // x ∈ additiveSupport N_A N_C lam}`. -/
def additiveMixRV (N_A N_C : ℕ) (lam : ℝ) (p : Fin N_A × Fin N_C) :
    {x : ℝ // x ∈ additiveSupport N_A N_C lam} :=
  ⟨additiveMixVal N_A N_C lam p,
    Finset.mem_image.2 ⟨p, Finset.mem_univ p, rfl⟩⟩

@[simp] lemma additiveMixRV_coe (N_A N_C : ℕ) (lam : ℝ) (p : Fin N_A × Fin N_C) :
    ((additiveMixRV N_A N_C lam p : {x : ℝ // x ∈ additiveSupport N_A N_C lam}) : ℝ) =
      (p.1 : ℝ) + lam * (p.2 : ℝ) := rfl

lemma additiveMixRV_eq_iff (N_A N_C : ℕ) (lam : ℝ) (p q : Fin N_A × Fin N_C) :
    additiveMixRV N_A N_C lam p = additiveMixRV N_A N_C lam q ↔
      (p.1 : ℝ) + lam * (p.2 : ℝ) = (q.1 : ℝ) + lam * (q.2 : ℝ) := by
  simp [Subtype.ext_iff, additiveMixRV]

/-- Analytical lower bound on the balanced additive conditional mutual information
$I(A; C \mid A + C)$:
$\ln N_C - \frac{1}{N_A}\bigl[(N_C - 1)\ln N_C - \frac{(N_C - 1)^2}{N_C}\ln(N_C - 1) +
\frac{N_C - 2}{2}\bigr]$. -/
def additiveLowerBound (N_A N_C : ℕ) : ℝ :=
  Real.log N_C - (1 / (N_A : ℝ)) *
    ((N_C - 1 : ℝ) * Real.log N_C -
      ((N_C - 1 : ℝ) ^ 2 / (N_C : ℝ)) * Real.log (N_C - 1) +
      ((N_C : ℝ) - 2) / 2)

lemma additiveLowerBound_def (N_A N_C : ℕ) :
    additiveLowerBound N_A N_C = Real.log N_C - (1 / (N_A : ℝ)) *
      ((N_C - 1 : ℝ) * Real.log N_C -
        ((N_C - 1 : ℝ) ^ 2 / (N_C : ℝ)) * Real.log (N_C - 1) +
        ((N_C : ℝ) - 2) / 2) := rfl

end Setup

section EntropyAndDecomposition

private lemma shannonEntropyRVReal_comp_injective {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → α} {f : α → β}
    (hU : AEMeasurable U P) (hf : Function.Injective f) :
    shannonEntropyRVReal (f ∘ U) P = shannonEntropyRVReal U P := by
  set μ : Measure α := P.map U
  have hmap : P.map (f ∘ U) = (μ.toPMF.map f).toMeasure := by
    rw [← AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable hU]
    change Measure.map f μ = (μ.toPMF.map f).toMeasure
    conv_lhs => rw [← μ.toPMF_toMeasure]
    exact PMF.toMeasure_map f μ.toPMF Measurable.of_discrete
  rw [shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_map_of_injective _ hf, ← shannonEntropyReal_toMeasure,
    μ.toPMF_toMeasure, ← shannonEntropyRVReal_def]

/-- Shannon entropy of the uniform variable $A$ on `Fin N_A` is $\ln N_A$. -/
lemma shannonEntropyRVReal_fst_additiveProbMeasure (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C] :
    shannonEntropyRVReal (Prod.fst : Fin N_A × Fin N_C → Fin N_A)
      (additiveProbMeasure N_A N_C) = Real.log N_A := by
  rw [shannonEntropyRVReal_def, additiveProbMeasure_def, ← Measure.fst, Measure.fst_prod,
    shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_fin]

/-- Shannon entropy of the uniform variable $C$ on `Fin N_C` is $\ln N_C$. -/
lemma shannonEntropyRVReal_snd_additiveProbMeasure (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C] :
    shannonEntropyRVReal (Prod.snd : Fin N_A × Fin N_C → Fin N_C)
      (additiveProbMeasure N_A N_C) = Real.log N_C := by
  rw [shannonEntropyRVReal_def, additiveProbMeasure_def, ← Measure.snd, Measure.snd_prod,
    shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_fin]

/-- Joint Shannon entropy of $(A, C)$ under `additiveProbMeasure` is $\ln N_A + \ln N_C$. -/
lemma shannonEntropyRVReal_id_additiveProbMeasure (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C] :
    shannonEntropyRVReal (fun p : Fin N_A × Fin N_C ↦ p) (additiveProbMeasure N_A N_C) =
      Real.log N_A + Real.log N_C := by
  rw [shannonEntropyRVReal_prod_eq_right measurable_fst.aemeasurable measurable_snd.aemeasurable,
    shannonEntropyRVReal_snd_additiveProbMeasure, condEntropyRVReal_def,
    show (additiveProbMeasure N_A N_C).map (fun p : Fin N_A × Fin N_C ↦ (p.1, p.2)) =
      additiveProbMeasure N_A N_C from Measure.map_id,
    additiveProbMeasure_def, condEntropyReal_prod, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl, Fintype.card_fin, add_comm]

private lemma shannonEntropyRVReal_pair_snd_additiveMix (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C]
    (lam : ℝ) :
    shannonEntropyRVReal (fun p : Fin N_A × Fin N_C ↦ (p.2, additiveMixRV N_A N_C lam p))
      (additiveProbMeasure N_A N_C) = Real.log N_A + Real.log N_C := by
  have hinj : Function.Injective
      (fun p : Fin N_A × Fin N_C ↦ (p.2, additiveMixRV N_A N_C lam p)) := by
    intro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    have hc : c₁ = c₂ := congrArg Prod.fst h
    have hx := congrArg (fun z ↦ (z.2 : ℝ)) h
    simp only [additiveMixRV_coe] at hx
    rw [hc] at hx
    have ha_real : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
    exact Prod.ext (Fin.ext (Nat.cast_injective ha_real)) hc
  have hcomp := shannonEntropyRVReal_comp_injective (additiveProbMeasure N_A N_C)
    (U := id) aemeasurable_id hinj
  exact hcomp.trans (shannonEntropyRVReal_id_additiveProbMeasure N_A N_C)

private lemma shannonEntropyRVReal_pair_fst_additiveMix {N_A N_C : ℕ} [NeZero N_A] [NeZero N_C]
    {lam : ℝ} (hlam : lam ≠ 0) :
    shannonEntropyRVReal (fun p : Fin N_A × Fin N_C ↦ (p.1, additiveMixRV N_A N_C lam p))
      (additiveProbMeasure N_A N_C) = Real.log N_A + Real.log N_C := by
  have hinj : Function.Injective
      (fun p : Fin N_A × Fin N_C ↦ (p.1, additiveMixRV N_A N_C lam p)) := by
    intro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h
    have ha : a₁ = a₂ := congrArg Prod.fst h
    have hx := congrArg (fun z ↦ (z.2 : ℝ)) h
    simp only [additiveMixRV_coe] at hx
    rw [ha] at hx
    have hc_real : (c₁ : ℝ) = (c₂ : ℝ) := mul_left_cancel₀ hlam (by linarith)
    exact Prod.ext ha (Fin.ext (Nat.cast_injective hc_real))
  have hcomp := shannonEntropyRVReal_comp_injective (additiveProbMeasure N_A N_C)
    (U := id) aemeasurable_id hinj
  exact hcomp.trans (shannonEntropyRVReal_id_additiveProbMeasure N_A N_C)

private lemma shannonEntropyRVReal_triple_additiveMix (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C]
    (lam : ℝ) :
    shannonEntropyRVReal
      (fun p : Fin N_A × Fin N_C ↦ ((p.1, p.2), additiveMixRV N_A N_C lam p))
      (additiveProbMeasure N_A N_C) = Real.log N_A + Real.log N_C := by
  have hinj : Function.Injective
      (fun p : Fin N_A × Fin N_C ↦ ((p.1, p.2), additiveMixRV N_A N_C lam p)) :=
    fun _ _ h ↦ congrArg Prod.fst h
  have hcomp := shannonEntropyRVReal_comp_injective (additiveProbMeasure N_A N_C)
    (U := id) aemeasurable_id hinj
  exact hcomp.trans (shannonEntropyRVReal_id_additiveProbMeasure N_A N_C)

/-- **Mutual information decomposition** in the additive model $X = A + \lambda C$:
when $\lambda \ne 0$, $I(A; C \mid A + \lambda C) = \ln N_A + \ln N_C - H(A + \lambda C)$,
and when $\lambda = 0$, $I(A; C \mid A) = 0$. -/
theorem condMutualInfoRVReal_additiveMix_eq (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C] (lam : ℝ) :
    condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C lam)
        (additiveProbMeasure N_A N_C) =
      if lam = 0 then 0
      else Real.log N_A + Real.log N_C -
        shannonEntropyRVReal (additiveMixRV N_A N_C lam) (additiveProbMeasure N_A N_C) := by
  have hA : AEMeasurable (Prod.fst : Fin N_A × Fin N_C → Fin N_A)
      (additiveProbMeasure N_A N_C) := measurable_fst.aemeasurable
  have hC : AEMeasurable (Prod.snd : Fin N_A × Fin N_C → Fin N_C)
      (additiveProbMeasure N_A N_C) := measurable_snd.aemeasurable
  have hX : AEMeasurable (additiveMixRV N_A N_C lam)
      (additiveProbMeasure N_A N_C) := Measurable.of_discrete.aemeasurable
  split_ifs with h0
  · subst h0
    let emb : Fin N_A → {x : ℝ // x ∈ additiveSupport N_A N_C 0} := fun a ↦
      ⟨(a : ℝ), Finset.mem_image.2 ⟨(a, 0), Finset.mem_univ _, by simp⟩⟩
    have hemb_inj : Function.Injective emb := fun a₁ a₂ h ↦ by
      have hr : (a₁ : ℝ) = (a₂ : ℝ) := congrArg Subtype.val h
      exact Fin.ext (Nat.cast_injective hr)
    have hX_eq : additiveMixRV N_A N_C 0 = emb ∘ Prod.fst := by
      ext p; simp [emb]
    have hX_ent : shannonEntropyRVReal (additiveMixRV N_A N_C 0) (additiveProbMeasure N_A N_C) =
        Real.log N_A := by
      rw [hX_eq, shannonEntropyRVReal_comp_injective _ hA hemb_inj]
      exact shannonEntropyRVReal_fst_additiveProbMeasure N_A N_C
    have hAX_ent :
        shannonEntropyRVReal (fun p : Fin N_A × Fin N_C ↦ (p.1, additiveMixRV N_A N_C 0 p))
          (additiveProbMeasure N_A N_C) = Real.log N_A := by
      let g : Fin N_A → Fin N_A × {x : ℝ // x ∈ additiveSupport N_A N_C 0} := fun a ↦ (a, emb a)
      have hg_inj : Function.Injective g := fun _ _ h ↦ congrArg Prod.fst h
      have hpair_eq : (fun p : Fin N_A × Fin N_C ↦ (p.1, additiveMixRV N_A N_C 0 p)) =
          g ∘ Prod.fst := by ext p <;> simp [g, emb]
      rw [hpair_eq, shannonEntropyRVReal_comp_injective _ hA hg_inj]
      exact shannonEntropyRVReal_fst_additiveProbMeasure N_A N_C
    have hCX_ent :
        shannonEntropyRVReal (fun p : Fin N_A × Fin N_C ↦ (p.2, additiveMixRV N_A N_C 0 p))
          (additiveProbMeasure N_A N_C) = Real.log N_A + Real.log N_C := by
      exact shannonEntropyRVReal_pair_snd_additiveMix N_A N_C 0
    rw [condMutualInfoRVReal_eq_joint hA hC hX, shannonEntropyRVReal_triple_additiveMix,
      hX_ent, hAX_ent, hCX_ent]
    ring
  · rw [condMutualInfoRVReal_eq_joint hA hC hX, shannonEntropyRVReal_triple_additiveMix,
      shannonEntropyRVReal_pair_fst_additiveMix h0,
      shannonEntropyRVReal_pair_snd_additiveMix N_A N_C lam]
    ring

end EntropyAndDecomposition

section BalancedMixingOptimality

private def mixFiber (N_A N_C : ℕ) (lam : ℝ) (p : Fin N_A × Fin N_C) :
    Finset (Fin N_A × Fin N_C) :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  Finset.univ.filter fun q ↦ additiveMixRV N_A N_C lam q = additiveMixRV N_A N_C lam p

private lemma mem_mixFiber_self {N_A N_C : ℕ} (lam : ℝ) (p : Fin N_A × Fin N_C) :
    p ∈ mixFiber N_A N_C lam p := by
  classical
  simp [mixFiber]

private lemma mixFiber_card_pos {N_A N_C : ℕ} (lam : ℝ) (p : Fin N_A × Fin N_C) :
    0 < (mixFiber N_A N_C lam p).card :=
  Finset.card_pos.2 ⟨p, mem_mixFiber_self lam p⟩

private lemma mixFiber_card_le_min {N_A N_C : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (p : Fin N_A × Fin N_C) :
    (mixFiber N_A N_C lam p).card ≤ min N_A N_C := by
  classical
  refine le_min ?_ ?_
  · have hinj : Set.InjOn Prod.fst (mixFiber N_A N_C lam p : Set (Fin N_A × Fin N_C)) := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ (ha : a₁ = a₂)
      simp only [Finset.mem_coe, mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        additiveMixRV_eq_iff] at h₁ h₂
      have heq : (a₁ : ℝ) + lam * (c₁ : ℝ) = (a₂ : ℝ) + lam * (c₂ : ℝ) := h₁.trans h₂.symm
      rw [ha] at heq
      have hc : (c₁ : ℝ) = (c₂ : ℝ) := mul_left_cancel₀ hlam (by linarith)
      exact Prod.ext ha (Fin.ext (Nat.cast_injective hc))
    simpa [Fintype.card_fin] using
      Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) hinj
  · have hinj : Set.InjOn Prod.snd (mixFiber N_A N_C lam p : Set (Fin N_A × Fin N_C)) := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ (hc : c₁ = c₂)
      simp only [Finset.mem_coe, mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        additiveMixRV_eq_iff] at h₁ h₂
      have heq : (a₁ : ℝ) + lam * (c₁ : ℝ) = (a₂ : ℝ) + lam * (c₂ : ℝ) := h₁.trans h₂.symm
      rw [hc] at heq
      have ha : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
      exact Prod.ext (Fin.ext (Nat.cast_injective ha)) hc
    simpa [Fintype.card_fin] using
      Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _) hinj

private def weightTerm (N_A N_C k : ℕ) : ℝ :=
  (1 / ((N_A : ℝ) * (N_C : ℝ))) * Real.log (((N_A : ℝ) * (N_C : ℝ)) / (k : ℝ))

private lemma weightTerm_strictAnti {N_A N_C j k : ℕ} [NeZero N_A] [NeZero N_C]
    (hj : 1 ≤ j) (hjk : j < k) :
    weightTerm N_A N_C k < weightTerm N_A N_C j := by
  have hNA : (0 : ℝ) < N_A := Nat.cast_pos.2 (NeZero.pos N_A)
  have hNC : (0 : ℝ) < N_C := Nat.cast_pos.2 (NeZero.pos N_C)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hjk_r : (j : ℝ) < (k : ℝ) := Nat.cast_lt.2 hjk
  dsimp only [weightTerm]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact Real.log_lt_log (by positivity) (div_lt_div_of_pos_left (by positivity) hj_pos hjk_r)

private lemma additiveProbMeasure_singleton {N_A N_C : ℕ} [NeZero N_A] [NeZero N_C]
    (p : Fin N_A × Fin N_C) :
    additiveProbMeasure N_A N_C {p} = ((N_A * N_C : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [additiveProbMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul, ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 (NeZero.ne N_A)))
      (Or.inl (ENNReal.natCast_ne_top N_A))]

private lemma shannonEntropyRVReal_additiveMix_eq_sum_weightTerm (N_A N_C : ℕ)
    [NeZero N_A] [NeZero N_C] (lam : ℝ) :
    shannonEntropyRVReal (additiveMixRV N_A N_C lam) (additiveProbMeasure N_A N_C) =
      ∑ p : Fin N_A × Fin N_C, weightTerm N_A N_C (mixFiber N_A N_C lam p).card := by
  classical
  let P := additiveProbMeasure N_A N_C
  let X := additiveMixRV N_A N_C lam
  have hX_meas : AEMeasurable X P := Measurable.of_discrete.aemeasurable
  have hNA : (0 : ℝ) < N_A := Nat.cast_pos.2 (NeZero.pos N_A)
  have hNC : (0 : ℝ) < N_C := Nat.cast_pos.2 (NeZero.pos N_C)
  have hN_pos : (0 : ℝ) < (N_A : ℝ) * (N_C : ℝ) := mul_pos hNA hNC
  have hsing : ∀ x : {x : ℝ // x ∈ additiveSupport N_A N_C lam},
      (P.map X).real {x} =
        ((Finset.univ.filter fun p ↦ X p = x).card : ℝ) / ((N_A : ℝ) * (N_C : ℝ)) := by
    intro x
    rw [Measure.real, Measure.map_apply_of_aemeasurable hX_meas (measurableSet_singleton x)]
    have hpre : X ⁻¹' ({x} : Set {x : ℝ // x ∈ additiveSupport N_A N_C lam}) =
        ((Finset.univ.filter fun p ↦ X p = x : Finset (Fin N_A × Fin N_C)) :
          Set (Fin N_A × Fin N_C)) := by ext p; simp
    rw [hpre, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    have hpt : ∀ p : Fin N_A × Fin N_C, (P {p}).toReal = 1 / ((N_A : ℝ) * (N_C : ℝ)) := by
      intro p
      rw [show P {p} = ((N_A * N_C : ℕ) : ℝ≥0∞)⁻¹ from additiveProbMeasure_singleton p,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul, one_div]
    simp_rw [hpt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
  have hterm_x : ∀ x : {x : ℝ // x ∈ additiveSupport N_A N_C lam},
      Real.negMulLog ((P.map X).real {x}) =
        ∑ p ∈ Finset.univ.filter (fun p ↦ X p = x),
          weightTerm N_A N_C (mixFiber N_A N_C lam p).card := by
    intro x
    let fib := Finset.univ.filter (fun p ↦ X p = x)
    have hfib_eq : ∀ p ∈ fib, mixFiber N_A N_C lam p = fib := by
      intro p hp
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      ext q; simp [mixFiber, fib, X, hp]
    have hsum_fib : (∑ p ∈ fib, weightTerm N_A N_C (mixFiber N_A N_C lam p).card) =
        (fib.card : ℝ) * weightTerm N_A N_C fib.card := by
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [hfib_eq p hp], Finset.sum_const, nsmul_eq_mul]
    rw [hsum_fib, hsing x]
    by_cases h0 : fib.card = 0
    · simp only [fib] at h0; rw [h0]; simp [Real.negMulLog]
    · have hk_pos : (0 : ℝ) < (fib.card : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
      rw [Real.negMulLog, weightTerm, Real.log_div hk_pos.ne' hN_pos.ne',
        Real.log_div hN_pos.ne' hk_pos.ne']
      field_simp [hN_pos.ne', hk_pos.ne']; ring
  calc
    ∑ x : {x : ℝ // x ∈ additiveSupport N_A N_C lam}, Real.negMulLog ((P.map X).real {x})
      = ∑ x : {x : ℝ // x ∈ additiveSupport N_A N_C lam},
          ∑ p ∈ Finset.univ.filter (fun p ↦ X p = x),
            weightTerm N_A N_C (mixFiber N_A N_C lam p).card :=
        Finset.sum_congr rfl fun x _ ↦ hterm_x x
    _ = ∑ p : Fin N_A × Fin N_C, weightTerm N_A N_C (mixFiber N_A N_C lam p).card := by
        simpa [X] using (Finset.sum_fiberwise (Finset.univ : Finset (Fin N_A × Fin N_C)) X
          (fun p ↦ weightTerm N_A N_C (mixFiber N_A N_C lam p).card))

private lemma sum_Ico_telescope_sub (f : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) :
    ∑ t ∈ Finset.Ico k m, (f t - f (t + 1)) = f k - f m := by
  induction m with
  | zero => have hk : k = 0 := Nat.le_zero.1 hkm; subst hk; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega), ih (Nat.le_of_lt_succ hlt)]; ring

private lemma weightTerm_eq_sum_Ico {N_A N_C k m : ℕ} (hkm : k ≤ m) :
    weightTerm N_A N_C k = weightTerm N_A N_C m +
      ∑ t ∈ Finset.Ico k m, (weightTerm N_A N_C t - weightTerm N_A N_C (t + 1)) := by
  rw [sum_Ico_telescope_sub _ hkm]; ring

private lemma shannonEntropyRVReal_additiveMix_abel {N_A N_C : ℕ} [NeZero N_A] [NeZero N_C]
    {lam : ℝ} (hlam : lam ≠ 0) :
    shannonEntropyRVReal (additiveMixRV N_A N_C lam) (additiveProbMeasure N_A N_C) =
      ((N_A * N_C : ℕ) : ℝ) * weightTerm N_A N_C (min N_A N_C) +
        ∑ t ∈ Finset.Ico 1 (min N_A N_C),
          (weightTerm N_A N_C t - weightTerm N_A N_C (t + 1)) *
            ((Finset.univ.filter fun p : Fin N_A × Fin N_C ↦
              (mixFiber N_A N_C lam p).card ≤ t).card : ℝ) := by
  classical
  set m := min N_A N_C
  rw [shannonEntropyRVReal_additiveMix_eq_sum_weightTerm]
  have hpt : ∀ p : Fin N_A × Fin N_C,
      weightTerm N_A N_C (mixFiber N_A N_C lam p).card = weightTerm N_A N_C m +
        ∑ t ∈ Finset.Ico 1 m, if (mixFiber N_A N_C lam p).card ≤ t then
          weightTerm N_A N_C t - weightTerm N_A N_C (t + 1) else 0 := by
    intro p
    have hpos := mixFiber_card_pos lam p
    rw [weightTerm_eq_sum_Ico (mixFiber_card_le_min hlam p)]
    congr 1; rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext t; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma mixFiber_card_le_add_of_pos {N_A N_C : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (a : Fin N_A) (c : Fin N_C) :
    (mixFiber N_A N_C lam (a, c)).card ≤ a.val + c.val + 1 := by
  classical
  let F := mixFiber N_A N_C lam (a, c)
  let F₁ := F.filter fun q ↦ q.1.val ≤ a.val
  let F₂ := F.filter fun q ↦ a.val < q.1.val
  have hsplit : F.card = F₁.card + F₂.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := F) (p := fun q ↦ q.1.val ≤ a.val)]
    congr 2
    ext q
    simp only [F₂, Finset.mem_filter, not_le]
  have h1 : F₁.card ≤ a.val + 1 := by
    have hinj :
        Set.InjOn (fun q : Fin N_A × Fin N_C ↦ q.1.val) (F₁ : Set (Fin N_A × Fin N_C)) := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ (ha : a₁.val = a₂.val)
      simp only [Finset.mem_coe, F₁, F, mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        additiveMixRV_eq_iff] at h₁ h₂
      have heq : (a₁ : ℝ) + lam * (c₁ : ℝ) = (a₂ : ℝ) + lam * (c₂ : ℝ) := h₁.1.trans h₂.1.symm
      rw [Fin.ext ha] at heq ⊢
      have hc : (c₁ : ℝ) = (c₂ : ℝ) := mul_left_cancel₀ hlam.ne' (by linarith)
      exact Prod.ext rfl (Fin.ext (Nat.cast_injective hc))
    have hmap : ∀ q ∈ F₁, q.1.val ∈ Finset.range (a.val + 1) := by
      intro q hq
      simp only [F₁, Finset.mem_filter] at hq
      exact Finset.mem_range.2 (Nat.lt_succ_of_le hq.2)
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn
      (fun q : Fin N_A × Fin N_C ↦ q.1.val) hmap hinj
  have h2 : F₂.card ≤ c.val := by
    have hinj :
        Set.InjOn (fun q : Fin N_A × Fin N_C ↦ q.2.val) (F₂ : Set (Fin N_A × Fin N_C)) := by
      rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ (hc : c₁.val = c₂.val)
      simp only [Finset.mem_coe, F₂, F, mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        additiveMixRV_eq_iff] at h₁ h₂
      have heq : (a₁ : ℝ) + lam * (c₁ : ℝ) = (a₂ : ℝ) + lam * (c₂ : ℝ) := h₁.1.trans h₂.1.symm
      rw [Fin.ext hc] at heq ⊢
      have ha : (a₁ : ℝ) = (a₂ : ℝ) := by linarith
      exact Prod.ext (Fin.ext (Nat.cast_injective ha)) rfl
    have hmap : ∀ q ∈ F₂, q.2.val ∈ Finset.range c.val := by
      intro q hq
      simp only [F₂, F, mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        additiveMixRV_eq_iff] at hq
      have hq1 : (a : ℝ) < (q.1 : ℝ) := Nat.cast_lt.2 hq.2
      have hql : lam * (q.2 : ℝ) < lam * (c : ℝ) := by linarith [hq.1]
      have hqc_r : (q.2 : ℝ) < (c : ℝ) := (mul_lt_mul_iff_right₀ hlam).1 hql
      exact Finset.mem_range.2 (Nat.cast_lt.1 hqc_r)
    simpa [Finset.card_range] using Finset.card_le_card_of_injOn
      (fun q : Fin N_A × Fin N_C ↦ q.2.val) hmap hinj
  have hF : (mixFiber N_A N_C lam (a, c)).card = F.card := rfl
  omega

private lemma fin_rev_real {N : ℕ} (x : Fin N) :
    ((x.rev : Fin N) : ℝ) = (N : ℝ) - 1 - (x : ℝ) := by
  have hx := x.isLt
  rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

private lemma mixFiber_card_rev {N_A N_C : ℕ} (lam : ℝ) (a : Fin N_A) (c : Fin N_C) :
    (mixFiber N_A N_C lam (a.rev, c.rev)).card = (mixFiber N_A N_C lam (a, c)).card := by
  classical
  refine Finset.card_bij' (fun q _ ↦ (q.1.rev, q.2.rev)) (fun q _ ↦ (q.1.rev, q.2.rev))
    ?_ ?_ (fun ⟨_, _⟩ _ ↦ by ext <;> simp) (fun ⟨_, _⟩ _ ↦ by ext <;> simp)
  · intro ⟨a', c'⟩ hq
    simp only [mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      additiveMixRV_eq_iff, fin_rev_real] at hq ⊢
    linarith
  · intro ⟨a', c'⟩ hq
    simp only [mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      additiveMixRV_eq_iff, fin_rev_real] at hq ⊢
    linarith

private lemma lowerTriangle_card {N_A N_C t : ℕ} (htA : t ≤ N_A) (htC : t ≤ N_C) :
    (Finset.univ.filter fun p : Fin N_A × Fin N_C ↦ p.1.val + p.2.val < t).card =
      t * (t + 1) / 2 := by
  let S := Finset.univ.filter fun p : Fin N_A × Fin N_C ↦ p.1.val + p.2.val < t
  let T := (Finset.range t).sigma fun i ↦ Finset.range (t - i)
  have hbij : S.card = T.card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1.val, p.2.val⟩) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [T, Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ h
      have h1 : a₁.val = a₂.val := congrArg Sigma.fst h
      have h2 : c₁.val = c₂.val := eq_of_heq (Sigma.ext_iff.1 h).2
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · rintro ⟨i, j⟩ hij
      simp only [T, Finset.mem_sigma, Finset.mem_range] at hij
      refine ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_sigma]
  simp only [Finset.card_range]
  clear hbij S T htA htC
  induction t with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ i ∈ Finset.range (n + 1), (n + 1 - i) =
        (n + 1) + ∑ i ∈ Finset.range n, (n - i) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [hsplit, ih]
    have heven : 2 ∣ n * (n + 1) := (Nat.even_mul_succ_self n).two_dvd
    have hdiv : 2 * (n * (n + 1) / 2) = n * (n + 1) := Nat.mul_div_cancel' heven
    have hmul : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

private lemma triangleUnion_card {N_A N_C t : ℕ} (ht : t < min N_A N_C) :
    (Finset.univ.filter fun p : Fin N_A × Fin N_C ↦
      p.1.val + p.2.val < t ∨ p.1.rev.val + p.2.rev.val < t).card = t * (t + 1) := by
  let L := Finset.univ.filter fun p : Fin N_A × Fin N_C ↦ p.1.val + p.2.val < t
  let R := Finset.univ.filter fun p : Fin N_A × Fin N_C ↦ p.1.rev.val + p.2.rev.val < t
  have hLR_union : Finset.univ.filter (fun p : Fin N_A × Fin N_C ↦
      p.1.val + p.2.val < t ∨ p.1.rev.val + p.2.rev.val < t) = L ∪ R := by
    ext p; simp [L, R]
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro ⟨a, c⟩ hL hR
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev] at hL hR
    omega
  have hR_card : R.card = L.card := by
    refine Finset.card_bij' (fun p _ ↦ (p.1.rev, p.2.rev)) (fun p _ ↦ (p.1.rev, p.2.rev))
      ?_ ?_ (fun ⟨_, _⟩ _ ↦ by ext <;> simp) (fun ⟨_, _⟩ _ ↦ by ext <;> simp)
    · intro p hp
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p hp
      simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev] at hp ⊢
      exact hp
  have hL_card : L.card = t * (t + 1) / 2 :=
    lowerTriangle_card (le_trans ht.le (min_le_left _ _)) (le_trans ht.le (min_le_right _ _))
  rw [hLR_union, Finset.card_union_of_disjoint hdisj, hR_card, hL_card]
  have heven : 2 ∣ t * (t + 1) := (Nat.even_mul_succ_self t).two_dvd
  omega

private lemma triangle_subset_fiberLe_of_pos {N_A N_C t : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    (Finset.univ.filter fun p : Fin N_A × Fin N_C ↦
      p.1.val + p.2.val < t ∨ p.1.rev.val + p.2.rev.val < t) ⊆
    (Finset.univ.filter fun p : Fin N_A × Fin N_C ↦
      (mixFiber N_A N_C lam p).card ≤ t) := by
  rintro ⟨a, c⟩ hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rcases hp with hL | hR
  · exact le_trans (mixFiber_card_le_add_of_pos hlam a c) hL
  · rw [← mixFiber_card_rev lam a c]
    exact le_trans (mixFiber_card_le_add_of_pos hlam a.rev c.rev) hR

private lemma one_mixFiber_card_eq {N_A N_C : ℕ} (a : Fin N_A) (c : Fin N_C) :
    (mixFiber N_A N_C 1 (a, c)).card =
      min (N_A - 1) (a.val + c.val) + 1 - (a.val + c.val + 1 - N_C) := by
  classical
  set s := a.val + c.val
  let F := mixFiber N_A N_C 1 (a, c)
  let lo := s + 1 - N_C
  let hi := min (N_A - 1) s
  have hbij : F.card = (Finset.Icc lo hi).card := by
    refine Finset.card_bij (fun q _ ↦ q.1.val) ?_ ?_ ?_
    · intro ⟨a', c'⟩ hq
      simp only [F, mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        additiveMixRV_eq_iff, one_mul] at hq
      have hsum_r : ((a'.val + c'.val : ℕ) : ℝ) = ((s : ℕ) : ℝ) := by
        dsimp only [s]; push_cast; linarith
      have hsum : a'.val + c'.val = s := Nat.cast_injective hsum_r
      have ha' := a'.isLt; have hc' := c'.isLt
      simp only [Finset.mem_Icc, lo, hi]
      omega
    · rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ (ha : a₁.val = a₂.val)
      simp only [F, mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        additiveMixRV_eq_iff, one_mul] at h₁ h₂
      have heq : (a₁ : ℝ) + (c₁ : ℝ) = (a₂ : ℝ) + (c₂ : ℝ) := h₁.trans h₂.symm
      rw [Fin.ext ha] at heq ⊢
      have hc : (c₁ : ℝ) = (c₂ : ℝ) := by linarith
      exact Prod.ext rfl (Fin.ext (Nat.cast_injective hc))
    · intro x hx
      simp only [Finset.mem_Icc, lo, hi] at hx
      have ha := a.isLt; have hc := c.isLt
      refine ⟨(⟨x, by omega⟩, ⟨s - x, by omega⟩), ?_, rfl⟩
      simp only [F, mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        additiveMixRV_eq_iff, one_mul]
      have hle : x ≤ a.val + c.val := by omega
      dsimp only [s]
      rw [Nat.cast_sub hle, Nat.cast_add]
      ring
  rw [hbij, Nat.card_Icc]

private lemma fiberLe_eq_triangleUnion_at_one {N_A N_C t : ℕ} (ht : t < min N_A N_C) :
    (Finset.univ.filter fun p : Fin N_A × Fin N_C ↦ (mixFiber N_A N_C 1 p).card ≤ t) =
      Finset.univ.filter fun p : Fin N_A × Fin N_C ↦
        p.1.val + p.2.val < t ∨ p.1.rev.val + p.2.rev.val < t := by
  ext ⟨a, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mixFiber_card_eq, Fin.val_rev]
  have ha := a.isLt; have hc := c.isLt
  omega

private lemma shannonEntropyRVReal_additiveMix_one_abel (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C] :
    shannonEntropyRVReal (additiveMixRV N_A N_C 1) (additiveProbMeasure N_A N_C) =
      ((N_A * N_C : ℕ) : ℝ) * weightTerm N_A N_C (min N_A N_C) +
        ∑ t ∈ Finset.Ico 1 (min N_A N_C),
          (weightTerm N_A N_C t - weightTerm N_A N_C (t + 1)) * ((t * (t + 1) : ℕ) : ℝ) := by
  rw [shannonEntropyRVReal_additiveMix_abel one_ne_zero]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htm : t < min N_A N_C := (Finset.mem_Ico.1 ht).2
  rw [fiberLe_eq_triangleUnion_at_one htm, triangleUnion_card htm]

private lemma shannonEntropyRVReal_additiveMix_le_of_pos {N_A N_C : ℕ} [NeZero N_A] [NeZero N_C]
    {lam : ℝ} (hlam : 0 < lam) :
    shannonEntropyRVReal (additiveMixRV N_A N_C 1) (additiveProbMeasure N_A N_C) ≤
      shannonEntropyRVReal (additiveMixRV N_A N_C lam) (additiveProbMeasure N_A N_C) := by
  rw [shannonEntropyRVReal_additiveMix_one_abel, shannonEntropyRVReal_additiveMix_abel hlam.ne']
  gcongr with t ht
  · have ht1 : 1 ≤ t := (Finset.mem_Ico.1 ht).1
    exact sub_nonneg.2 (weightTerm_strictAnti ht1 (Nat.lt_succ_self t)).le
  · have htm : t < min N_A N_C := (Finset.mem_Ico.1 ht).2
    rw [← triangleUnion_card htm]
    exact Finset.card_le_card (triangle_subset_fiberLe_of_pos hlam)

private lemma shannonEntropyRVReal_additiveMix_eq_of_equiv {N_A N_C M_A M_C : ℕ}
    [NeZero N_A] [NeZero N_C] [NeZero M_A] [NeZero M_C] {lam₁ lam₂ : ℝ}
    (e : Fin N_A × Fin N_C ≃ Fin M_A × Fin M_C)
    (g : {x : ℝ // x ∈ additiveSupport N_A N_C lam₁} →
      {x : ℝ // x ∈ additiveSupport M_A M_C lam₂})
    (hg : Function.Injective g)
    (hcomp : ∀ p, additiveMixRV M_A M_C lam₂ (e p) = g (additiveMixRV N_A N_C lam₁ p)) :
    shannonEntropyRVReal (additiveMixRV M_A M_C lam₂) (additiveProbMeasure M_A M_C) =
      shannonEntropyRVReal (additiveMixRV N_A N_C lam₁) (additiveProbMeasure N_A N_C) := by
  let P := additiveProbMeasure N_A N_C
  let Q := additiveProbMeasure M_A M_C
  let τ : Fin N_A × Fin N_C ≃ᵐ Fin M_A × Fin M_C :=
    ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  have hcard : N_A * N_C = M_A * M_C := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr e
  have hpmf : (P.map τ).toPMF = Q.toPMF := by
    refine PMF.ext fun q ↦ ?_
    rw [Measure.toPMF_apply, Measure.toPMF_apply,
      Measure.map_apply τ.measurable (measurableSet_singleton _)]
    have hpre : τ ⁻¹' ({q} : Set (Fin M_A × Fin M_C)) = {e.symm q} := by
      ext p; simp [τ, eq_comm, Equiv.eq_symm_apply]
    rw [hpre]
    dsimp only [P, Q]
    rw [additiveProbMeasure_singleton, additiveProbMeasure_singleton, hcard]
  have hPQ : P.map τ = Q :=
    (P.map τ).toPMF_toMeasure.symm.trans ((congrArg PMF.toMeasure hpmf).trans Q.toPMF_toMeasure)
  have hX_comp : additiveMixRV M_A M_C lam₂ ∘ τ = g ∘ additiveMixRV N_A N_C lam₁ :=
    funext hcomp
  calc
    shannonEntropyRVReal (additiveMixRV M_A M_C lam₂) Q
      = shannonEntropyRVReal (additiveMixRV M_A M_C lam₂ ∘ τ) P := by
        rw [shannonEntropyRVReal_def, shannonEntropyRVReal_def,
          ← AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
            τ.measurable.aemeasurable, hPQ]
    _ = shannonEntropyRVReal (g ∘ additiveMixRV N_A N_C lam₁) P := by rw [hX_comp]
    _ = shannonEntropyRVReal (additiveMixRV N_A N_C lam₁) P :=
        shannonEntropyRVReal_comp_injective P Measurable.of_discrete.aemeasurable hg

private lemma shannonEntropyRVReal_additiveMix_neg (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C]
    (lam : ℝ) :
    shannonEntropyRVReal (additiveMixRV N_A N_C (-lam)) (additiveProbMeasure N_A N_C) =
      shannonEntropyRVReal (additiveMixRV N_A N_C lam) (additiveProbMeasure N_A N_C) := by
  let e : Fin N_A × Fin N_C ≃ Fin N_A × Fin N_C :=
    ⟨fun p ↦ (p.1, p.2.rev), fun p ↦ (p.1, p.2.rev),
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  let g : {x : ℝ // x ∈ additiveSupport N_A N_C (-lam)} →
      {x : ℝ // x ∈ additiveSupport N_A N_C lam} := fun y ↦
    ⟨(y : ℝ) + lam * ((N_C : ℝ) - 1), by
      obtain ⟨p, _, hp⟩ := Finset.mem_image.1 y.2
      refine Finset.mem_image.2 ⟨(p.1, p.2.rev), Finset.mem_univ _, ?_⟩
      dsimp only [additiveMixVal] at hp ⊢
      rw [← hp, fin_rev_real p.2]; ring⟩
  refine (shannonEntropyRVReal_additiveMix_eq_of_equiv e g (fun y₁ y₂ h ↦ Subtype.ext (by
    have hval : (y₁ : ℝ) + lam * ((N_C : ℝ) - 1) = (y₂ : ℝ) + lam * ((N_C : ℝ) - 1) :=
      congrArg Subtype.val h
    linarith)) fun ⟨a, c⟩ ↦ ?_).symm
  simp only [e, g, Equiv.coe_fn_mk, Subtype.ext_iff, additiveMixRV_coe, fin_rev_real]
  ring

/-- **Optimality of balanced additive mixing**: for all $N_A, N_C \ge 1$ and all
$\lambda \in \mathbb{R}$, $I(A; C \mid A + \lambda C) \le I(A; C \mid A + C)$. -/
theorem condMutualInfoRVReal_additiveMix_le_one (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C]
    (lam : ℝ) :
    condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C lam)
        (additiveProbMeasure N_A N_C) ≤
      condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C 1)
        (additiveProbMeasure N_A N_C) := by
  have hA : AEMeasurable (Prod.fst : Fin N_A × Fin N_C → Fin N_A)
      (additiveProbMeasure N_A N_C) := measurable_fst.aemeasurable
  have hC : AEMeasurable (Prod.snd : Fin N_A × Fin N_C → Fin N_C)
      (additiveProbMeasure N_A N_C) := measurable_snd.aemeasurable
  have hX1 : AEMeasurable (additiveMixRV N_A N_C 1)
      (additiveProbMeasure N_A N_C) := Measurable.of_discrete.aemeasurable
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · rw [condMutualInfoRVReal_additiveMix_eq, condMutualInfoRVReal_additiveMix_eq,
      ite_eq_right_iff.2 fun h ↦ absurd h hneg.ne,
      ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero]
    have hH := shannonEntropyRVReal_additiveMix_le_of_pos (N_A := N_A) (N_C := N_C)
      (neg_pos.2 hneg)
    rw [shannonEntropyRVReal_additiveMix_neg] at hH
    linarith
  · rw [condMutualInfoRVReal_additiveMix_eq, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)]
    exact condMutualInfoRVReal_nonneg hA hC hX1
  · rw [condMutualInfoRVReal_additiveMix_eq, condMutualInfoRVReal_additiveMix_eq,
      ite_eq_right_iff.2 fun h ↦ absurd h hpos.ne',
      ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero]
    linarith [shannonEntropyRVReal_additiveMix_le_of_pos (N_A := N_A) (N_C := N_C) hpos]

private lemma shannonEntropyRVReal_additiveMix_lt_of_pos_ne_one {N_A N_C : ℕ}
    [NeZero N_A] [NeZero N_C] (hNA : 2 ≤ N_A) (hNC : 2 ≤ N_C) {lam : ℝ}
    (hpos : 0 < lam) (hne : lam ≠ 1) :
    shannonEntropyRVReal (additiveMixRV N_A N_C 1) (additiveProbMeasure N_A N_C) <
      shannonEntropyRVReal (additiveMixRV N_A N_C lam) (additiveProbMeasure N_A N_C) := by
  classical
  rw [shannonEntropyRVReal_additiveMix_one_abel, shannonEntropyRVReal_additiveMix_abel hpos.ne']
  have hm : 2 ≤ min N_A N_C := le_min hNA hNC
  rw [add_lt_add_iff_left]
  refine Finset.sum_lt_sum ?_ ⟨1, Finset.mem_Ico.2 ⟨le_rfl, hm⟩, ?_⟩
  · intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Ico.1 ht).1
    have htm : t < min N_A N_C := (Finset.mem_Ico.1 ht).2
    refine mul_le_mul_of_nonneg_left ?_
      (sub_nonneg.2 (weightTerm_strictAnti ht1 (Nat.lt_succ_self t)).le)
    rw [← triangleUnion_card htm]
    exact Nat.cast_le.2 (Finset.card_le_card (triangle_subset_fiberLe_of_pos hpos))
  · refine mul_lt_mul_of_pos_left ?_ (sub_pos.2 (weightTerm_strictAnti le_rfl Nat.one_lt_two))
    rw [← triangleUnion_card (N_A := N_A) (N_C := N_C) (t := 1) hm]
    refine Nat.cast_lt.2 (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨triangle_subset_fiberLe_of_pos hpos, fun hEq ↦ ?_⟩))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let p₀ : Fin N_A × Fin N_C := (⟨0, by omega⟩, ⟨1, by omega⟩)
      have hp₀_in : p₀ ∈ Finset.univ.filter fun p : Fin N_A × Fin N_C ↦
          (mixFiber N_A N_C lam p).card ≤ 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : mixFiber N_A N_C lam p₀ ⊆ {p₀} := by
          rintro ⟨a, c⟩ hq
          simp only [mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
            additiveMixRV_eq_iff, p₀, Nat.cast_zero, zero_add, Nat.cast_one, mul_one] at hq
          have ha0 : a.val = 0 := by
            by_contra ha_ne
            have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero ha_ne)
            have hc0 : (0 : ℝ) ≤ lam * (c : ℝ) := mul_nonneg hpos.le (Nat.cast_nonneg _)
            linarith
          rw [ha0, Nat.cast_zero, zero_add] at hq
          have hc1_r : (c : ℝ) = 1 := by nlinarith [hpos]
          have hc1 : c.val = 1 := Nat.cast_injective (hc1_r.trans Nat.cast_one.symm)
          simp [p₀, Fin.ext_iff, ha0, hc1]
        exact (Finset.card_le_card hsub).trans (by simp)
      rw [← hEq] at hp₀_in
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₀, Fin.val_rev] at hp₀_in
      omega
    · let p₁ : Fin N_A × Fin N_C := (⟨1, by omega⟩, ⟨0, by omega⟩)
      have hp₁_in : p₁ ∈ Finset.univ.filter fun p : Fin N_A × Fin N_C ↦
          (mixFiber N_A N_C lam p).card ≤ 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub : mixFiber N_A N_C lam p₁ ⊆ {p₁} := by
          rintro ⟨a, c⟩ hq
          simp only [mixFiber, Finset.mem_filter, Finset.mem_univ, true_and,
            additiveMixRV_eq_iff, p₁, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero] at hq
          have hc0 : c.val = 0 := by
            by_contra hc_ne
            have hc1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hc_ne)
            have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
            nlinarith
          rw [hc0, Nat.cast_zero, mul_zero, add_zero] at hq
          have ha1 : a.val = 1 := Nat.cast_injective (hq.trans Nat.cast_one.symm)
          simp [p₁, Fin.ext_iff, ha1, hc0]
        exact (Finset.card_le_card hsub).trans (by simp)
      rw [← hEq] at hp₁_in
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, p₁, Fin.val_rev] at hp₁_in
      omega

/-- **Strict uniqueness of balanced additive mixing**: when $N_A \ge 2$ and $N_C \ge 2$,
$I(A; C \mid A + \lambda C) = I(A; C \mid A + C)$ if and only if $|\lambda| = 1$. -/
theorem condMutualInfoRVReal_additiveMix_eq_one_iff (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C]
    (hNA : 2 ≤ N_A) (hNC : 2 ≤ N_C) (lam : ℝ) :
    condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C lam)
        (additiveProbMeasure N_A N_C) =
      condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C 1)
        (additiveProbMeasure N_A N_C) ↔ |lam| = 1 := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_trichotomy lam 0 with hneg | rfl | hpos
    · have hlam_ne : -lam ≠ 1 := fun h ↦ hne (by rw [abs_of_neg hneg]; exact h)
      have hlt := shannonEntropyRVReal_additiveMix_lt_of_pos_ne_one hNA hNC (neg_pos.2 hneg)
        hlam_ne
      rw [shannonEntropyRVReal_additiveMix_neg] at hlt
      rw [condMutualInfoRVReal_additiveMix_eq, condMutualInfoRVReal_additiveMix_eq,
        ite_eq_right_iff.2 fun h ↦ absurd h hneg.ne,
        ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero] at heq
      linarith
    · have hlt := shannonEntropyRVReal_additiveMix_lt_of_pos_ne_one (N_A := N_A) (N_C := N_C)
        hNA hNC (by norm_num : (0 : ℝ) < 2) (by norm_num)
      have hmi := condMutualInfoRVReal_nonneg measurable_fst.aemeasurable
        measurable_snd.aemeasurable (Measurable.of_discrete.aemeasurable :
          AEMeasurable (additiveMixRV N_A N_C 2) (additiveProbMeasure N_A N_C))
      rw [condMutualInfoRVReal_additiveMix_eq, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim),
        condMutualInfoRVReal_additiveMix_eq, ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero]
        at heq
      rw [condMutualInfoRVReal_additiveMix_eq, ite_eq_right_iff.2 fun h ↦ absurd h (by norm_num)]
        at hmi
      linarith
    · have hlam_ne : lam ≠ 1 := fun h ↦ hne (by rw [abs_of_pos hpos]; exact h)
      have hlt := shannonEntropyRVReal_additiveMix_lt_of_pos_ne_one hNA hNC hpos hlam_ne
      rw [condMutualInfoRVReal_additiveMix_eq, condMutualInfoRVReal_additiveMix_eq,
        ite_eq_right_iff.2 fun h ↦ absurd h hpos.ne',
        ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero] at heq
      linarith
  · intro habs
    rcases abs_eq zero_le_one |>.1 habs with rfl | rfl
    · rfl
    · rw [condMutualInfoRVReal_additiveMix_eq, condMutualInfoRVReal_additiveMix_eq,
        ite_eq_right_iff.2 fun h ↦ absurd h (by norm_num),
        ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero,
        shannonEntropyRVReal_additiveMix_neg]

end BalancedMixingOptimality

section LargeActionSpace

private lemma sum_Ico_weight_diff (f : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ t ∈ Finset.Ico 1 m, (f t - f (t + 1)) * ((t * (t + 1) : ℕ) : ℝ) =
      2 * (∑ t ∈ Finset.Ico 1 m, (t : ℝ) * f t) - ((m * (m - 1) : ℕ) : ℝ) * f m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk, ih]
    have hmul1 : ((k * (k + 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by push_cast; ring
    have hmul2 : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
    have hmul3 : (((k + 1) * (k + 1 - 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * (k : ℝ) := by
      simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [hmul1, hmul2, hmul3]
    ring

private lemma sum_Ico_cast_eq (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Finset.Ico 1 m, (t : ℝ) = ((m : ℝ) * ((m : ℝ) - 1)) / 2 := by
  have h0 : ∑ t ∈ Finset.Ico 1 m, t = ∑ t ∈ Finset.range m, t := by
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hm]
    simp
  have hid : ∑ t ∈ Finset.range m, t = m * (m - 1) / 2 := Finset.sum_range_id m
  have heven : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r * (m - 1), ?_⟩; subst hr; ring
    · refine ⟨m * r, ?_⟩; have : m - 1 = 2 * r := by omega
      rw [this]; ring
  have hcast : ((∑ t ∈ Finset.Ico 1 m, t : ℕ) : ℝ) = ((m * (m - 1) / 2 : ℕ) : ℝ) := by
    rw [h0, hid]
  push_cast at hcast
  rw [hcast]
  have hdiv : ((m * (m - 1) / 2 : ℕ) : ℝ) * 2 = ((m * (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_mul_cancel heven)
  rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] at hdiv
  linarith

private lemma condMutualInfoRVReal_additiveMix_one_of_le {N_A N_C : ℕ}
    [NeZero N_A] [NeZero N_C] (hle : N_C ≤ N_A) :
    condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C 1)
        (additiveProbMeasure N_A N_C) =
      (((N_A : ℝ) - (N_C : ℝ) + 1) / (N_A : ℝ)) * Real.log N_C +
        (2 / ((N_A : ℝ) * (N_C : ℝ))) * ∑ i ∈ Finset.Ico 1 N_C, (i : ℝ) * Real.log i := by
  have hNA : (0 : ℝ) < N_A := Nat.cast_pos.2 (NeZero.pos N_A)
  have hNC : (0 : ℝ) < N_C := Nat.cast_pos.2 (NeZero.pos N_C)
  have hm_eq : min N_A N_C = N_C := min_eq_right hle
  have hNC1 : 1 ≤ N_C := NeZero.pos N_C
  rw [condMutualInfoRVReal_additiveMix_eq, ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero,
    shannonEntropyRVReal_additiveMix_one_abel, hm_eq,
    sum_Ico_weight_diff (weightTerm N_A N_C) hNC1]
  have hwt : ∀ t ∈ Finset.Ico 1 N_C, (t : ℝ) * weightTerm N_A N_C t =
      ((Real.log N_A + Real.log N_C) / ((N_A : ℝ) * (N_C : ℝ))) * (t : ℝ) -
        (1 / ((N_A : ℝ) * (N_C : ℝ))) * ((t : ℝ) * Real.log t) := by
    intro t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.2 (Finset.mem_Ico.1 ht).1
    dsimp only [weightTerm]
    rw [Real.log_div (by positivity) ht_pos.ne', Real.log_mul hNA.ne' hNC.ne']
    ring
  have hsum_wt : ∑ t ∈ Finset.Ico 1 N_C, (t : ℝ) * weightTerm N_A N_C t =
      ((Real.log N_A + Real.log N_C) / ((N_A : ℝ) * (N_C : ℝ))) *
          (((N_C : ℝ) * ((N_C : ℝ) - 1)) / 2) -
        (1 / ((N_A : ℝ) * (N_C : ℝ))) *
          ∑ t ∈ Finset.Ico 1 N_C, (t : ℝ) * Real.log t := by
    rw [Finset.sum_congr rfl hwt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_Ico_cast_eq N_C hNC1]
  rw [hsum_wt]
  have hwt_m : weightTerm N_A N_C N_C = Real.log N_A / ((N_A : ℝ) * (N_C : ℝ)) := by
    dsimp only [weightTerm]
    have hdiv : ((N_A : ℝ) * (N_C : ℝ)) / (N_C : ℝ) = (N_A : ℝ) := by field_simp [hNC.ne']
    rw [hdiv]
    ring
  rw [hwt_m]
  have hcast1 : ((N_A * N_C : ℕ) : ℝ) = (N_A : ℝ) * (N_C : ℝ) := by push_cast; ring
  have hcast2 : ((N_C * (N_C - 1) : ℕ) : ℝ) = (N_C : ℝ) * ((N_C : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hNC1, Nat.cast_one]
  rw [hcast1, hcast2]
  field_simp [hNA.ne', hNC.ne']
  ring

private lemma sum_Ico_mul_log_ge_integral {N_C : ℕ} (hNC : 2 ≤ N_C) :
    (((N_C : ℝ) - 1) ^ 2 * Real.log ((N_C : ℝ) - 1)) / 2 -
        (((N_C : ℝ) - 1) ^ 2 - 1) / 4 ≤
      ∑ i ∈ Finset.Ico 1 N_C, (i : ℝ) * Real.log i := by
  let f : ℝ → ℝ := fun x ↦ x * Real.log x
  have hmono : MonotoneOn f (Set.Icc ((1 : ℕ) : ℝ) ((N_C - 1 : ℕ) : ℝ)) := by
    intro a ha b hb hab
    simp only [Set.mem_Icc, Nat.cast_one] at ha hb
    exact mul_le_mul hab (Real.log_le_log (by linarith [ha.1]) hab)
      (Real.log_nonneg ha.1) (by linarith [hb.1])
  have hint_le := hmono.integral_le_sum_Ico (Nat.le_sub_one_of_lt (by omega : 1 < N_C))
  have hsum_eq : ∑ i ∈ Finset.Ico 1 (N_C - 1), f ((i + 1 : ℕ) : ℝ) =
      ∑ j ∈ Finset.Ico 1 N_C, (j : ℝ) * Real.log j := by
    have hshift : ∑ i ∈ Finset.Ico 1 (N_C - 1), f ((i + 1 : ℕ) : ℝ) =
        ∑ j ∈ Finset.Ico 2 N_C, (j : ℝ) * Real.log j := by
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Ico] at hi ⊢
        omega
      · intro _ _ _ _ h; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        refine ⟨j - 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    have hsplit : ∑ j ∈ Finset.Ico 1 N_C, (j : ℝ) * Real.log j =
        ((1 : ℕ) : ℝ) * Real.log ((1 : ℕ) : ℝ) +
          ∑ j ∈ Finset.Ico 2 N_C, (j : ℝ) * Real.log j := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < N_C)]
    rw [hshift, hsplit]
    simp
  have hderiv : ∀ x ∈ Set.uIcc ((1 : ℕ) : ℝ) ((N_C - 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.log x / 2 - x ^ 2 / 4) (f x) x := by
    intro x hx
    have hle1 : ((1 : ℕ) : ℝ) ≤ ((N_C - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ N_C - 1)
    rw [Set.uIcc_of_le hle1, Nat.cast_one] at hx
    have hx_ne : x ≠ 0 := by linarith [hx.1]
    have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_ne
    have hprod := hx2.mul hlog
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 * Real.log x / 2)
        ((2 * x * Real.log x + x ^ 2 * x⁻¹) / 2) x := hprod.div_const 2
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) ((2 * x) / 4) x := hx2.div_const 4
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [f]
    field_simp [hx_ne]
    ring
  have hint_ib : IntervalIntegrable f volume ((1 : ℕ) : ℝ) ((N_C - 1 : ℕ) : ℝ) :=
    (Real.continuous_mul_log).intervalIntegrable _ _
  have hint_eq : ∫ x in ((1 : ℕ) : ℝ)..((N_C - 1 : ℕ) : ℝ), f x =
      (((N_C : ℝ) - 1) ^ 2 * Real.log ((N_C : ℝ) - 1)) / 2 -
        (((N_C : ℝ) - 1) ^ 2 - 1) / 4 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ib]
    have hsub_c : ((N_C - 1 : ℕ) : ℝ) = (N_C : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ N_C), Nat.cast_one]
    rw [hsub_c, Nat.cast_one, Real.log_one]
    ring
  rw [hint_eq, hsum_eq] at hint_le
  exact hint_le

private lemma additiveLowerBound_le_of_le {N_A N_C : ℕ} [NeZero N_A] [NeZero N_C]
    (hNC : 2 ≤ N_C) (hle : N_C ≤ N_A) :
    additiveLowerBound N_A N_C ≤
      condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C 1)
        (additiveProbMeasure N_A N_C) := by
  rw [condMutualInfoRVReal_additiveMix_one_of_le hle, additiveLowerBound_def]
  have hNA : (0 : ℝ) < N_A := Nat.cast_pos.2 (NeZero.pos N_A)
  have hNC_pos : (0 : ℝ) < N_C := Nat.cast_pos.2 (NeZero.pos N_C)
  have hint := sum_Ico_mul_log_ge_integral hNC
  have h2 : (0 : ℝ) ≤ 2 / ((N_A : ℝ) * (N_C : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hint h2
  have hid : ((N_A : ℝ) - (N_C : ℝ) + 1) / (N_A : ℝ) * Real.log N_C +
      (2 / ((N_A : ℝ) * (N_C : ℝ))) *
        ((((N_C : ℝ) - 1) ^ 2 * Real.log ((N_C : ℝ) - 1)) / 2 -
          (((N_C : ℝ) - 1) ^ 2 - 1) / 4) =
      Real.log N_C - (1 / (N_A : ℝ)) *
        ((N_C - 1 : ℝ) * Real.log N_C -
          ((N_C - 1 : ℝ) ^ 2 / (N_C : ℝ)) * Real.log (N_C - 1) +
          ((N_C : ℝ) - 2) / 2) := by
    field_simp [hNA.ne', hNC_pos.ne']
    ring
  linarith

private lemma condMutualInfoRVReal_additiveMix_one_symm (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C] :
    condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C 1)
        (additiveProbMeasure N_A N_C) =
      condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_C N_A 1)
        (additiveProbMeasure N_C N_A) := by
  have hsupp : additiveSupport N_A N_C 1 = additiveSupport N_C N_A 1 := by
    ext x
    simp only [additiveSupport, Finset.mem_image, Finset.mem_univ, true_and,
      additiveMixVal, one_mul]
    constructor <;> rintro ⟨⟨u, v⟩, rfl⟩ <;> exact ⟨(v, u), add_comm _ _⟩
  let ι : {x : ℝ // x ∈ additiveSupport N_A N_C 1} →
      {x : ℝ // x ∈ additiveSupport N_C N_A 1} := fun y ↦ ⟨y.1, hsupp ▸ y.2⟩
  have hH_eq :
      shannonEntropyRVReal (additiveMixRV N_C N_A 1) (additiveProbMeasure N_C N_A) =
        shannonEntropyRVReal (additiveMixRV N_A N_C 1) (additiveProbMeasure N_A N_C) := by
    refine shannonEntropyRVReal_additiveMix_eq_of_equiv (Equiv.prodComm (Fin N_A) (Fin N_C)) ι
      (fun _ _ h ↦ Subtype.ext (by simpa [ι] using congrArg Subtype.val h)) fun ⟨a, c⟩ ↦ ?_
    simp only [Equiv.prodComm_apply, ι, Subtype.ext_iff, additiveMixRV_coe, one_mul, Prod.swap]
    ring
  rw [condMutualInfoRVReal_additiveMix_eq, condMutualInfoRVReal_additiveMix_eq,
    ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero,
    ite_eq_right_iff.2 fun h ↦ absurd h one_ne_zero, hH_eq]
  ring

private def gapB (x : ℝ) : ℝ :=
  (x - 1) * Real.log x - ((x - 1) ^ 2 / x) * Real.log (x - 1) + (x - 2) / 2

private lemma hasDerivAt_quad_mul_log (a b c d t : ℝ) (ht : t - c ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (a * u ^ 2 + b * u + d) * Real.log (u - c))
      ((2 * a * t + b) * Real.log (t - c) + (a * t ^ 2 + b * t + d) / (t - c)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ a * u ^ 2 + b * u + d) (2 * a * t + b) t := by
    have hp : HasDerivAt (fun u : ℝ ↦ a * u ^ 2) (2 * a * t) t := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using ((hasDerivAt_pow 2 t).const_mul a)
    exact (hp.add (by simpa using (hasDerivAt_id t).const_mul b)).add_const d
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (u - c)) (t - c)⁻¹ t := by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - c) 1 t := by
      simpa using (hasDerivAt_id t).sub_const c
    exact ((Real.hasDerivAt_log ht).comp t hsub).congr_deriv (mul_one _)
  exact (h1.mul h2).congr_deriv (by rw [div_eq_mul_inv])

private lemma hasDerivAt_linear_mul_log (a b c t : ℝ) (ht : t - c ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ (a * u + b) * Real.log (u - c))
      (a * Real.log (t - c) + (a * t + b) / (t - c)) t := by
  simpa using hasDerivAt_quad_mul_log 0 a c b t ht

private lemma hasDerivAt_half_quad (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u ^ 2 - 2 * u) / 2) (t - 1) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
  exact ((h1.sub h2).div_const 2).congr_deriv (by ring)

private lemma monotoneOn_Ici_of_hasDerivAt {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ici a, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Set.Ioi a, 0 ≤ f' t) :
    MonotoneOn f (Set.Ici a) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact hf' t ht)

private lemma strictMonoOn_Ici_of_hasDerivAt {a : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ici a, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Set.Ioi a, 0 < f' t) :
    StrictMonoOn f (Set.Ici a) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici a)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ by rw [interior_Ici] at ht; exact hf' t ht)

private lemma gapB_ge_log {x : ℝ} (hx : 2 ≤ x) : Real.log x ≤ gapB x := by
  let h : ℝ → ℝ := fun t ↦
    (1 * t ^ 2 + (-2) * t + 0) * Real.log (t - 0) -
      (1 * t ^ 2 + (-2) * t + 1) * Real.log (t - 1) + (t ^ 2 - 2 * t) / 2
  let h' : ℝ → ℝ := fun t ↦ 2 * (t - 1) * (Real.log t - Real.log (t - 1)) + (t - 2)
  have hderiv : ∀ t ∈ Set.Ici (2 : ℝ), HasDerivAt h (h' t) t := by
    intro t ht
    have ht2 : 2 ≤ t := ht
    have hd1 := hasDerivAt_quad_mul_log 1 (-2) 0 0 t (by linarith)
    have hd2 := hasDerivAt_quad_mul_log 1 (-2) 1 1 t (by linarith)
    refine ((hd1.sub hd2).add (hasDerivAt_half_quad t)).congr_deriv ?_
    dsimp only [h']; simp only [sub_zero]
    field_simp [show t ≠ 0 by linarith, show t - 1 ≠ 0 by linarith]; ring
  have hmono : MonotoneOn h (Set.Ici 2) := by
    refine monotoneOn_Ici_of_hasDerivAt hderiv fun t ht ↦ ?_
    have ht2 : 2 < t := ht
    have hlog : Real.log (t - 1) ≤ Real.log t := Real.log_le_log (by linarith) (by linarith)
    dsimp only [h']; nlinarith
  have hh2 : h 2 = 0 := by dsimp only [h]; norm_num
  have hhx : 0 ≤ h x := by have := hmono (by simp) (by simpa using hx) hx; linarith
  have hx_pos : 0 < x := by linarith
  have hid : gapB x - Real.log x = h x / x := by
    dsimp only [gapB, h]; simp only [sub_zero]; field_simp [hx_pos.ne']; ring
  linarith [div_nonneg hhx hx_pos.le]

private lemma two_mul_log_div_sub_inv_pos {x : ℝ} (hx : 2 ≤ x) :
    0 < 2 * Real.log (x / (x - 1)) - 1 / x := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x - 1 := by linarith
  have h1 : 1 - (x / (x - 1))⁻¹ ≤ Real.log (x / (x - 1)) :=
    Real.one_sub_inv_le_log_of_pos (div_pos hx_pos hx1_pos)
  have hsimp : 1 - (x / (x - 1))⁻¹ = 1 / x := by field_simp [hx_pos.ne', hx1_pos.ne']; ring
  linarith [one_div_pos.2 hx_pos]

private lemma deriv_at_diag_pos {x : ℝ} (hx : 2 ≤ x) :
    0 < (2 * x - 1) * Real.log x - 2 * (x - 1) * Real.log (x - 1) - 1 := by
  let ψ : ℝ → ℝ := fun t ↦
    (2 * t + (-1)) * Real.log (t - 0) - (2 * t + (-2)) * Real.log (t - 1) - 1
  have hderiv : ∀ t ∈ Set.Ici (2 : ℝ),
      HasDerivAt ψ (2 * Real.log (t / (t - 1)) - 1 / t) t := by
    intro t ht
    have ht2 : 2 ≤ t := ht
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    have hd1 := hasDerivAt_linear_mul_log 2 (-1) 0 t (by linarith)
    have hd2 := hasDerivAt_linear_mul_log 2 (-2) 1 t (by linarith)
    refine ((hd1.sub hd2).sub_const 1).congr_deriv ?_
    simp only [sub_zero]; rw [Real.log_div ht_pos.ne' ht1_pos.ne']
    field_simp [ht_pos.ne', ht1_pos.ne']; ring
  have hmono : StrictMonoOn ψ (Set.Ici 2) :=
    strictMonoOn_Ici_of_hasDerivAt hderiv fun t ht ↦ two_mul_log_div_sub_inv_pos (le_of_lt ht)
  have hψ2 : 0 < ψ 2 := by
    dsimp only [ψ]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    norm_num; linarith
  have hψx : 0 < ψ x := by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact hψ2
    · exact lt_trans hψ2 (hmono (by simp) (by simpa using hx) hlt)
  convert hψx using 1
  dsimp only [ψ]; simp only [sub_zero]; ring

private lemma additiveLowerBound_symm_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.log y - (1 / x) * gapB y ≤ Real.log x - (1 / y) * gapB x := by
  let φ : ℝ → ℝ := fun t ↦
    (1 * t ^ 2 + (-1) * t + 0) * Real.log (t - 0) -
      (1 * t ^ 2 + (-2) * t + 1) * Real.log (t - 1) + (t ^ 2 - 2 * t) / 2 -
      x * gapB x - (x * t + 0) * Real.log (t - 0) + (x * Real.log x) * t
  let φ' : ℝ → ℝ := fun t ↦
    (2 * t + (-1)) * Real.log (t - 0) - (2 * t + (-2)) * Real.log (t - 1) + t - 1 -
      x + x * Real.log x - x * Real.log (t - 0)
  have hφ_deriv : ∀ t ∈ Set.Ici x, HasDerivAt φ (φ' t) t := by
    intro t ht
    have hxt : x ≤ t := ht
    have hd1 := hasDerivAt_quad_mul_log 1 (-1) 0 0 t (by linarith)
    have hd2 := hasDerivAt_quad_mul_log 1 (-2) 1 1 t (by linarith)
    have hd4 := hasDerivAt_linear_mul_log x 0 0 t (by linarith)
    have hd5 : HasDerivAt (fun u : ℝ ↦ (x * Real.log x) * u) (x * Real.log x) t := by
      simpa using (hasDerivAt_id t).const_mul (x * Real.log x)
    refine (((((hd1.sub hd2).add (hasDerivAt_half_quad t)).sub_const
      (x * gapB x)).sub hd4).add hd5).congr_deriv ?_
    dsimp only [φ']; simp only [sub_zero]
    field_simp [show t ≠ 0 by linarith, show t - 1 ≠ 0 by linarith]; ring
  have hφ'_deriv : ∀ t ∈ Set.Ici x,
      HasDerivAt φ' (2 * Real.log (t / (t - 1)) + 1 - (x + 1) / t) t := by
    intro t ht
    have hxt : x ≤ t := ht
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    have hd1 := hasDerivAt_linear_mul_log 2 (-1) 0 t (by linarith)
    have hd2 := hasDerivAt_linear_mul_log 2 (-2) 1 t ht1_pos.ne'
    have hd4 : HasDerivAt (fun u : ℝ ↦ x * Real.log (u - 0)) (x / (t - 0)) t := by
      simpa [zero_mul, zero_add] using hasDerivAt_linear_mul_log 0 x 0 t (by linarith)
    refine ((((((hd1.sub hd2).add (hasDerivAt_id t)).sub_const 1).sub_const x).add_const
      (x * Real.log x)).sub hd4).congr_deriv ?_
    simp only [sub_zero]; rw [Real.log_div ht_pos.ne' ht1_pos.ne']
    field_simp [ht_pos.ne', ht1_pos.ne']; ring
  have hφ'_mono : StrictMonoOn φ' (Set.Ici x) := by
    refine strictMonoOn_Ici_of_hasDerivAt hφ'_deriv fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [show x < t from ht]
    have h2l := two_mul_log_div_sub_inv_pos (by linarith [hx, show x < t from ht])
    have hdiff : 0 ≤ 1 - x / t := by rw [sub_nonneg, div_le_one ht_pos]; exact le_of_lt ht
    linarith [show 2 * Real.log (t / (t - 1)) + 1 - (x + 1) / t =
      (2 * Real.log (t / (t - 1)) - 1 / t) + (1 - x / t) by ring]
  have hφ'_pos : ∀ t ∈ Set.Ioi x, 0 < φ' t := by
    intro t ht
    have hx_val : φ' x = (2 * x - 1) * Real.log x - 2 * (x - 1) * Real.log (x - 1) - 1 := by
      dsimp only [φ']; simp only [sub_zero]; ring
    linarith [hφ'_mono (by simp) (by simpa using ht.le) ht, deriv_at_diag_pos hx]
  have hφ_mono : MonotoneOn φ (Set.Ici x) :=
    monotoneOn_Ici_of_hasDerivAt hφ_deriv fun t ht ↦ (hφ'_pos t ht).le
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hφx : φ x = 0 := by
    dsimp only [φ, gapB]; simp only [sub_zero]; field_simp [hx_pos.ne']; ring
  have hφy : 0 ≤ φ y := by have := hφ_mono (by simp) (by simpa using hxy) hxy; linarith
  have hid : (Real.log x - (1 / y) * gapB x) - (Real.log y - (1 / x) * gapB y) =
      φ y / (x * y) := by
    dsimp only [φ, gapB]; simp only [sub_zero]; field_simp [hx_pos.ne', hy_pos.ne']; ring
  rw [← sub_nonneg, hid]
  exact div_nonneg hφy (mul_pos hx_pos hy_pos).le

/-- **Analytical lower bound under balanced additive mixing**: for all $N_A \ge 1$ and $N_C \ge 2$,
`additiveLowerBound N_A N_C ≤ I(A; C | A + C)`. -/
theorem additiveLowerBound_le_condMutualInfoRVReal (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C]
    (hNC : 2 ≤ N_C) :
    additiveLowerBound N_A N_C ≤
      condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C 1)
        (additiveProbMeasure N_A N_C) := by
  by_cases hle : N_C ≤ N_A
  · exact additiveLowerBound_le_of_le hNC hle
  · have hlt : N_A < N_C := Nat.lt_of_not_le hle
    have hmi_pos : 0 ≤ condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C 1)
        (additiveProbMeasure N_A N_C) :=
      condMutualInfoRVReal_nonneg measurable_fst.aemeasurable measurable_snd.aemeasurable
        Measurable.of_discrete.aemeasurable
    rcases Nat.eq_or_lt_of_le (NeZero.pos N_A) with hNA1 | hNA2
    · have hB := gapB_ge_log (show (2 : ℝ) ≤ (N_C : ℝ) by exact_mod_cast hNC)
      have hNA_r : (N_A : ℝ) = 1 := by exact_mod_cast hNA1.symm
      have hlb_nonpos : additiveLowerBound N_A N_C ≤ 0 := by
        rw [additiveLowerBound_def]
        change Real.log N_C - (1 / (N_A : ℝ)) * gapB N_C ≤ 0
        rw [hNA_r, div_one, one_mul]; linarith
      exact hlb_nonpos.trans hmi_pos
    · have hsymm := condMutualInfoRVReal_additiveMix_one_symm N_A N_C
      have hother := additiveLowerBound_le_of_le hNA2 (le_of_lt hlt)
      have hlb_le : additiveLowerBound N_A N_C ≤ additiveLowerBound N_C N_A := by
        rw [additiveLowerBound_def, additiveLowerBound_def]
        exact additiveLowerBound_symm_le (show (2 : ℝ) ≤ (N_A : ℝ) by exact_mod_cast hNA2)
          (show (N_A : ℝ) ≤ (N_C : ℝ) by exact_mod_cast hlt.le)
      linarith

/-- **Strict monotonicity in the action-space cardinality $N_A$**: for any fixed $N_C \ge 2$,
$N_A \mapsto \mathrm{additiveLowerBound}(N_A, N_C)$ is strictly increasing on
$\{N_A \mid 1 \le N_A\}$. -/
theorem additiveLowerBound_strictMono_left {N_C : ℕ} (hNC : 2 ≤ N_C) :
    StrictMonoOn (fun n : ℕ ↦ additiveLowerBound n N_C) {n : ℕ | 1 ≤ n} := by
  intro n₁ hn₁ n₂ hn₂ hlt
  have hlog2 : (0 : ℝ) < Real.log N_C :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N_C))
  have hB_pos : 0 < gapB N_C := lt_of_lt_of_le hlog2 (gapB_ge_log (by exact_mod_cast hNC))
  have hn1_pos : (0 : ℝ) < n₁ := by exact_mod_cast (by simp at hn₁; omega : 0 < n₁)
  have hinv : (1 : ℝ) / n₂ < 1 / n₁ := one_div_lt_one_div_of_lt hn1_pos (Nat.cast_lt.2 hlt)
  dsimp only; rw [additiveLowerBound_def, additiveLowerBound_def]
  change Real.log N_C - (1 / (n₁ : ℝ)) * gapB N_C < Real.log N_C - (1 / (n₂ : ℝ)) * gapB N_C
  nlinarith

/-- **Asymptotic limit of `additiveLowerBound`**: as $N_A \to \infty$, `additiveLowerBound N_A N_C`
converges to $\ln N_C$. -/
theorem tendsto_additiveLowerBound_atTop (N_C : ℕ) :
    Tendsto (fun n : ℕ ↦ additiveLowerBound n N_C) atTop (𝓝 (Real.log N_C)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa [additiveLowerBound_def, gapB] using
    (tendsto_const_nhds.sub (hinv.mul_const (gapB N_C)) :
      Tendsto (fun n : ℕ ↦ Real.log N_C - ((1 : ℝ) / (n : ℝ)) * gapB N_C) atTop
        (𝓝 (Real.log N_C - 0 * gapB N_C)))

private lemma condMutualInfoRVReal_additiveMix_le_log_snd (N_A N_C : ℕ) [NeZero N_A] [NeZero N_C]
    {lam : ℝ} (hlam : lam ≠ 0) :
    condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV N_A N_C lam)
        (additiveProbMeasure N_A N_C) ≤ Real.log N_C := by
  have hNA : (0 : ℝ) < N_A := Nat.cast_pos.2 (NeZero.pos N_A)
  have hNC : (0 : ℝ) < N_C := Nat.cast_pos.2 (NeZero.pos N_C)
  have hH_ge : Real.log N_A ≤
      shannonEntropyRVReal (additiveMixRV N_A N_C lam) (additiveProbMeasure N_A N_C) := by
    rw [shannonEntropyRVReal_additiveMix_eq_sum_weightTerm]
    have hsum : ∑ _p : Fin N_A × Fin N_C, weightTerm N_A N_C N_C ≤
        ∑ p : Fin N_A × Fin N_C, weightTerm N_A N_C (mixFiber N_A N_C lam p).card := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hle := (mixFiber_card_le_min hlam p).trans (min_le_right _ _)
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq]
      · exact (weightTerm_strictAnti (mixFiber_card_pos lam p) hlt).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, weightTerm] at hsum
    have hconst : ((N_A * N_C : ℕ) : ℝ) *
        (1 / ((N_A : ℝ) * (N_C : ℝ)) * Real.log (((N_A : ℝ) * (N_C : ℝ)) / (N_C : ℝ))) =
        Real.log N_A := by
      have hcast : ((N_A * N_C : ℕ) : ℝ) = (N_A : ℝ) * (N_C : ℝ) := by push_cast; ring
      have hdiv : ((N_A : ℝ) * (N_C : ℝ)) / (N_C : ℝ) = (N_A : ℝ) := by field_simp [hNC.ne']
      rw [hcast, hdiv]; field_simp [hNA.ne', hNC.ne']
    linarith
  rw [condMutualInfoRVReal_additiveMix_eq, ite_eq_right_iff.2 fun h ↦ absurd h hlam]
  linarith

/-- As $N_A \to \infty$ with fixed $N_C \ge 2$, the conditional mutual information
$I(A; C \mid A + C)$ converges to $\ln N_C$. -/
theorem tendsto_condMutualInfoRVReal_additiveMix_one_atTop (N_C : ℕ) [NeZero N_C]
    (hNC : 2 ≤ N_C) :
    Tendsto (fun n : ℕ ↦
        condMutualInfoRVReal Prod.fst Prod.snd (additiveMixRV (n + 1) N_C 1)
          (additiveProbMeasure (n + 1) N_C))
      atTop (𝓝 (Real.log N_C)) := by
  have h_lower := (tendsto_additiveLowerBound_atTop N_C).comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lower tendsto_const_nhds
    (fun n ↦ additiveLowerBound_le_condMutualInfoRVReal (n + 1) N_C hNC)
    (fun n ↦ condMutualInfoRVReal_additiveMix_le_log_snd (n + 1) N_C one_ne_zero)

end LargeActionSpace

end Papers.arxiv_2411_06508

end
