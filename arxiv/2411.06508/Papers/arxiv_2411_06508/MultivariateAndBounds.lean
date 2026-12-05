module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Wang, Kaiwen Hu, Sharut Gupta, Ziyu
   Ye, Yisen Wang, Stefanie Jegelka, "Understanding the Role of Equivariance in Self-supervised
   Learning", arXiv:2411.06508 (v1), https://arxiv.org/abs/2411.06508. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.PredictiveInformation
public import Mathlib.Probability.Independence.Conditional

/-!
# Multivariate Equivariance, Generalization Bounds, and $\mathcal{V}$-Information
(`arXiv:2411.06508v1`)

Formalization of Section 5.2 Theorem 3 (`\label{thm:multivariate-equivariance}`), Section 5.3
Theorem 4 (`\label{thm:lower-bound}`, Eq. (4), its accompanying remark, and Appendix A.5), and
Appendix C (`\label{app:v-information}`, Definitions 1–3, Lemma 3 `\label{lemma:independence-v}`,
and Theorem 6 `\label{thm:representation-mi-inequality-v}`) of Wang et al., *"Understanding the
Role of Equivariance in Self-supervised Learning"* (`arXiv:2411.06508v1`,
<https://arxiv.org/abs/2411.06508>).

All declarations are proved under standard Lean axioms.

## Main declarations

- Multivariate equivariance:
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_pair_eq_add_left`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_pair_eq_add_right`,
  `Papers.«arxiv-2411.06508».max_condMutualInfoRVReal_le_pair`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_pair_sub_max`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_pair_sub_min`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_coord_le_pi`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_pi_fin`,
  `Papers.«arxiv-2411.06508».exists_multivariate_gain_sub_max_ne_max`
- Co-information, conditional DPI, and downstream generalization bound:
  `Papers.«arxiv-2411.06508».shannonCoInfoRVReal`,
  `Papers.«arxiv-2411.06508».shannonCoInfoRVReal_le_mutualInfoRV`,
  `Papers.«arxiv-2411.06508».shannonCoInfoRVReal_sub_mutualInfoRV_eq`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_comp_fst_le`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_le_of_condMutualInfoRVReal_eq_zero`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_eq_zero_of_condIndepFun`,
  `Papers.«arxiv-2411.06508».mutualInfoRV_det_le_class_add`,
  `Papers.«arxiv-2411.06508».mutualInfoRV_markov_le_class_add`,
  `Papers.«arxiv-2411.06508».mutualInfoRV_condIndepFun_le_class_add`,
  `Papers.«arxiv-2411.06508».exists_counterexample_thm_lower_bound_published`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_eq_sub_condEntropyRVReal`,
  `Papers.«arxiv-2411.06508».condMutualInfoRVReal_swap_le_of_indepFun`,
  `Papers.«arxiv-2411.06508».exists_condMutualInfoRVReal_symm_eq`
- $\mathcal{V}$-information extensions:
  `Papers.«arxiv-2411.06508».vInfo_eq_zero_of_indepFun`,
  `Papers.«arxiv-2411.06508».vInfo_univ_eq_zero_iff_indepFun`,
  `Papers.«arxiv-2411.06508».exists_counterexample_vInfo_indep_converse`,
  `Papers.«arxiv-2411.06508».marginalPredictiveEntropy_ignoreFstFamily`,
  `Papers.«arxiv-2411.06508».class_features_improve_vInfo`,
  `Papers.«arxiv-2411.06508».class_features_improve_vInfo_univ`

## Source correspondence

- Section 5.2, Theorem 3 (`\label{thm:multivariate-equivariance}`):
  `condMutualInfoRVReal_pair_eq_add_left`, `condMutualInfoRVReal_pair_eq_add_right`,
  `max_condMutualInfoRVReal_le_pair`, `condMutualInfoRVReal_pair_sub_max`,
  `condMutualInfoRVReal_pair_sub_min`, `condMutualInfoRVReal_coord_le_pi`,
  `condMutualInfoRVReal_pi_fin`, `exists_multivariate_gain_sub_max_ne_max`
- Section 5.3, Theorem 4 (`\label{thm:lower-bound}`, Eq. (4), Remark, and Appendix A.5):
  `shannonCoInfoRVReal`, `shannonCoInfoRVReal_le_mutualInfoRV`,
  `shannonCoInfoRVReal_sub_mutualInfoRV_eq`, `condMutualInfoRVReal_comp_fst_le`,
  `condMutualInfoRVReal_le_of_condMutualInfoRVReal_eq_zero`,
  `condMutualInfoRVReal_eq_zero_of_condIndepFun`, `mutualInfoRV_det_le_class_add`,
  `mutualInfoRV_markov_le_class_add`, `mutualInfoRV_condIndepFun_le_class_add`,
  `exists_counterexample_thm_lower_bound_published`,
  `condMutualInfoRVReal_eq_sub_condEntropyRVReal`,
  `condMutualInfoRVReal_swap_le_of_indepFun`, `exists_condMutualInfoRVReal_symm_eq`
- Appendix C.1, Definitions 1–3 and Lemma 3 (`\label{app:v-information}`,
  `\label{lemma:independence-v}`):
  `vInfo_eq_zero_of_indepFun`, `vInfo_univ_eq_zero_iff_indepFun`,
  `exists_counterexample_vInfo_indep_converse`
- Appendix C.2, Theorem 6 (`\label{thm:representation-mi-inequality-v}`):
  `marginalPredictiveEntropy_ignoreFstFamily`, `class_features_improve_vInfo`,
  `class_features_improve_vInfo_univ`
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2411_06508

section EquivHelpers

private lemma condMutualInfoRVReal_comp_equiv_left
    {Ω α α' β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype α'] [Fintype β] [Fintype γ]
    [MeasurableSpace α]
    [MeasurableSpace α'] [MeasurableSingletonClass α']
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (e : α ≃ᵐ α') {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal (e ∘ U) V W P = condMutualInfoRVReal U V W P := by
  have he : condEntropyRVReal (fun ω ↦ ((e ∘ U) ω, V ω)) W P =
      condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P := by
    change condEntropyRVReal
        ((e.prodCongr (MeasurableEquiv.refl β)) ∘ fun ω ↦ (U ω, V ω)) W P = _
    exact condEntropyRVReal_comp_equiv_left (e.prodCongr (MeasurableEquiv.refl β))
      (hU.prodMk hV) hW
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_comp_equiv_left e hU hW, he]

private lemma condMutualInfoRVReal_comp_equiv_right
    {Ω α β γ γ' : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype γ']
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ]
    [MeasurableSpace γ'] [MeasurableSingletonClass γ']
    (e : γ ≃ᵐ γ') {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V (e ∘ W) P = condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def,
    condEntropyRVReal_comp_equiv_right e hU hW,
    condEntropyRVReal_comp_equiv_right e hV hW,
    condEntropyRVReal_comp_equiv_right e (hU.prodMk hV) hW]

private def prodAssocSwapMeasEquiv (α₁ α₂ ζ : Type*) [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace ζ] [MeasurableSingletonClass α₁] [MeasurableSingletonClass α₂]
    [MeasurableSingletonClass ζ] [Finite α₁] [Finite α₂] [Finite ζ] :
    (α₁ × α₂) × ζ ≃ᵐ α₂ × (ζ × α₁) where
  toFun p := (p.1.2, (p.2, p.1.1))
  invFun q := ((q.2.2, q.1), q.2.1)
  left_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl
  right_inv q := by rcases q with ⟨_, ⟨_, _⟩⟩; rfl
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

end EquivHelpers

section MultivariateEquivariance

variable {Ω α₁ α₂ γ ζ : Type*} [MeasurableSpace Ω]
  [Fintype α₁] [Fintype α₂] [Fintype γ] [Fintype ζ]
  [MeasurableSpace α₁] [MeasurableSingletonClass α₁]
  [MeasurableSpace α₂] [MeasurableSingletonClass α₂]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]
  [MeasurableSpace ζ] [MeasurableSingletonClass ζ]

/-- Left chain rule for conditional mutual information of a pair of equivariant variables:
$I(A_1, A_2; C \mid Z) = I(A_1; C \mid Z) + I(A_2; C \mid Z, A_1)$. -/
theorem condMutualInfoRVReal_pair_eq_add_left {A₁ : Ω → α₁} {A₂ : Ω → α₂}
    {C : Ω → γ} {Z : Ω → ζ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA₁ : AEMeasurable A₁ P) (hA₂ : AEMeasurable A₂ P)
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal (fun ω ↦ (A₁ ω, A₂ ω)) C Z P =
      condMutualInfoRVReal A₁ C Z P +
        condMutualInfoRVReal A₂ C (fun ω ↦ (Z ω, A₁ ω)) P := by
  have hcomm1 : condMutualInfoRVReal (fun ω ↦ (A₁ ω, A₂ ω)) C Z P =
      condMutualInfoRVReal C (fun ω ↦ (A₁ ω, A₂ ω)) Z P :=
    condMutualInfoRVReal_comm (hA₁.prodMk hA₂) hC hZ
  have hcomm2 : condMutualInfoRVReal A₁ C Z P = condMutualInfoRVReal C A₁ Z P :=
    condMutualInfoRVReal_comm hA₁ hC hZ
  have hcomm3 : condMutualInfoRVReal A₂ C (fun ω ↦ (Z ω, A₁ ω)) P =
      condMutualInfoRVReal C A₂ (fun ω ↦ (Z ω, A₁ ω)) P :=
    condMutualInfoRVReal_comm hA₂ hC (hZ.prodMk hA₁)
  have he1 : condEntropyRVReal C (fun ω ↦ (Z ω, A₁ ω)) P =
      condEntropyRVReal C (fun ω ↦ (A₁ ω, Z ω)) P := by
    change condEntropyRVReal C (MeasurableEquiv.prodComm ∘ fun ω ↦ (A₁ ω, Z ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hC (hA₁.prodMk hZ)
  have he2 : condEntropyRVReal C (fun ω ↦ (A₂ ω, (Z ω, A₁ ω))) P =
      condEntropyRVReal C (fun ω ↦ ((A₁ ω, A₂ ω), Z ω)) P := by
    change condEntropyRVReal C
        (prodAssocSwapMeasEquiv α₁ α₂ ζ ∘ fun ω ↦ ((A₁ ω, A₂ ω), Z ω)) P = _
    exact condEntropyRVReal_comp_equiv_right (prodAssocSwapMeasEquiv α₁ α₂ ζ) hC
      ((hA₁.prodMk hA₂).prodMk hZ)
  rw [hcomm1, hcomm2, hcomm3, condMutualInfoRVReal_eq_cond_sub hC (hA₁.prodMk hA₂) hZ,
    condMutualInfoRVReal_eq_cond_sub hC hA₁ hZ,
    condMutualInfoRVReal_eq_cond_sub hC hA₂ (hZ.prodMk hA₁), he1, he2]
  ring

/-- Symmetric right chain rule for conditional mutual information of a pair of equivariant
variables: $I(A_1, A_2; C \mid Z) = I(A_2; C \mid Z) + I(A_1; C \mid Z, A_2)$. -/
theorem condMutualInfoRVReal_pair_eq_add_right {A₁ : Ω → α₁} {A₂ : Ω → α₂}
    {C : Ω → γ} {Z : Ω → ζ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA₁ : AEMeasurable A₁ P) (hA₂ : AEMeasurable A₂ P)
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal (fun ω ↦ (A₁ ω, A₂ ω)) C Z P =
      condMutualInfoRVReal A₂ C Z P +
        condMutualInfoRVReal A₁ C (fun ω ↦ (Z ω, A₂ ω)) P := by
  have hswap : condMutualInfoRVReal (fun ω ↦ (A₁ ω, A₂ ω)) C Z P =
      condMutualInfoRVReal (fun ω ↦ (A₂ ω, A₁ ω)) C Z P := by
    change condMutualInfoRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (A₂ ω, A₁ ω)) C Z P = _
    exact condMutualInfoRVReal_comp_equiv_left MeasurableEquiv.prodComm (hA₂.prodMk hA₁) hC hZ
  exact hswap.trans (condMutualInfoRVReal_pair_eq_add_left hA₂ hA₁ hC hZ)

/-- Monotonicity of multivariate equivariance:
$\max\{I(A_1; C \mid Z), I(A_2; C \mid Z)\} \le I(A_1, A_2; C \mid Z)$. -/
theorem max_condMutualInfoRVReal_le_pair {A₁ : Ω → α₁} {A₂ : Ω → α₂}
    {C : Ω → γ} {Z : Ω → ζ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA₁ : AEMeasurable A₁ P) (hA₂ : AEMeasurable A₂ P)
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P) :
    max (condMutualInfoRVReal A₁ C Z P) (condMutualInfoRVReal A₂ C Z P) ≤
      condMutualInfoRVReal (fun ω ↦ (A₁ ω, A₂ ω)) C Z P := by
  refine max_le ?_ ?_
  · linarith [condMutualInfoRVReal_pair_eq_add_left hA₁ hA₂ hC hZ,
      condMutualInfoRVReal_nonneg hA₂ hC (hZ.prodMk hA₁)]
  · linarith [condMutualInfoRVReal_pair_eq_add_right hA₁ hA₂ hC hZ,
      condMutualInfoRVReal_nonneg hA₁ hC (hZ.prodMk hA₂)]

/-- Exact gain over the maximum single-variable synergy:
$I(A_1, A_2; C \mid Z) - \max\{I(A_1; C \mid Z), I(A_2; C \mid Z)\} =
\min\{I(A_2; C \mid Z, A_1), I(A_1; C \mid Z, A_2)\}$. -/
theorem condMutualInfoRVReal_pair_sub_max {A₁ : Ω → α₁} {A₂ : Ω → α₂}
    {C : Ω → γ} {Z : Ω → ζ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA₁ : AEMeasurable A₁ P) (hA₂ : AEMeasurable A₂ P)
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal (fun ω ↦ (A₁ ω, A₂ ω)) C Z P -
        max (condMutualInfoRVReal A₁ C Z P) (condMutualInfoRVReal A₂ C Z P) =
      min (condMutualInfoRVReal A₂ C (fun ω ↦ (Z ω, A₁ ω)) P)
        (condMutualInfoRVReal A₁ C (fun ω ↦ (Z ω, A₂ ω)) P) := by
  have h1 := condMutualInfoRVReal_pair_eq_add_left hA₁ hA₂ hC hZ
  have h2 := condMutualInfoRVReal_pair_eq_add_right hA₁ hA₂ hC hZ
  rcases le_total (condMutualInfoRVReal A₁ C Z P) (condMutualInfoRVReal A₂ C Z P) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; linarith
  · rw [max_eq_left h, min_eq_left (by linarith)]; linarith

/-- Exact gain over the minimum single-variable synergy:
$I(A_1, A_2; C \mid Z) - \min\{I(A_1; C \mid Z), I(A_2; C \mid Z)\} =
\max\{I(A_2; C \mid Z, A_1), I(A_1; C \mid Z, A_2)\}$. -/
theorem condMutualInfoRVReal_pair_sub_min {A₁ : Ω → α₁} {A₂ : Ω → α₂}
    {C : Ω → γ} {Z : Ω → ζ} {P : Measure Ω} [IsFiniteMeasure P]
    (hA₁ : AEMeasurable A₁ P) (hA₂ : AEMeasurable A₂ P)
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal (fun ω ↦ (A₁ ω, A₂ ω)) C Z P -
        min (condMutualInfoRVReal A₁ C Z P) (condMutualInfoRVReal A₂ C Z P) =
      max (condMutualInfoRVReal A₂ C (fun ω ↦ (Z ω, A₁ ω)) P)
        (condMutualInfoRVReal A₁ C (fun ω ↦ (Z ω, A₂ ω)) P) := by
  have h1 := condMutualInfoRVReal_pair_eq_add_left hA₁ hA₂ hC hZ
  have h2 := condMutualInfoRVReal_pair_eq_add_right hA₁ hA₂ hC hZ
  rcases le_total (condMutualInfoRVReal A₁ C Z P) (condMutualInfoRVReal A₂ C Z P) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]; linarith
  · rw [min_eq_right h, max_eq_right (by linarith)]; linarith

/-- Finite-tuple multivariate monotonicity: for any `n`-tuple $(A_k)_{k < n}$ of equivariant
targets, each coordinate synergy $I(A_k; C \mid Z)$ is bounded by the joint synergy
$I((A_i)_{i < n}; C \mid Z)$. -/
theorem condMutualInfoRVReal_coord_le_pi {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {A : ∀ k : Fin n, Ω → α k} {C : Ω → γ} {Z : Ω → ζ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : ∀ k, AEMeasurable (A k) P)
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P) (k : Fin n) :
    condMutualInfoRVReal (A k) C Z P ≤ condMutualInfoRVReal (fun ω i ↦ A i ω) C Z P := by
  let hproj : (∀ i : Fin n, α i) × ζ → α k × ζ := Prod.map (Function.eval k) id
  have hproj_meas : Measurable hproj := (measurable_pi_apply k).prodMap measurable_id
  have hcomp : (fun ω ↦ (A k ω, Z ω)) = hproj ∘ (fun ω ↦ (fun i ↦ A i ω, Z ω)) := rfl
  have hdpi := condEntropyRVReal_le_comp_right hC
    ((AEMeasurable.of_eval hA).prodMk hZ) hproj_meas
  rw [← hcomp] at hdpi
  rw [condMutualInfoRVReal_comm (hA k) hC hZ,
    condMutualInfoRVReal_comm (AEMeasurable.of_eval hA) hC hZ,
    condMutualInfoRVReal_eq_cond_sub hC (hA k) hZ,
    condMutualInfoRVReal_eq_cond_sub hC (AEMeasurable.of_eval hA) hZ]
  linarith

/-- $n$-tuple additive chain rule for conditional mutual information:
$I(A_0, \dots, A_{n-1}; C \mid Z) = \sum_{k=0}^{n-1} I(A_k; C \mid Z, A_0, \dots, A_{k-1})$. -/
theorem condMutualInfoRVReal_pi_fin {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    {A : ∀ k : Fin n, Ω → α k} {C : Ω → γ} {Z : Ω → ζ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : ∀ k, AEMeasurable (A k) P)
    (hC : AEMeasurable C P) (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal (fun ω (k : Fin n) ↦ A k ω) C Z P = ∑ k : Fin n,
      condMutualInfoRVReal (A k) C
        (fun ω ↦ (Z ω, fun j : Fin k.val ↦ A ⟨j.val, j.isLt.trans k.isLt⟩ ω)) P := by
  induction n with
  | zero =>
    have huniq : Unique (∀ k : Fin 0, α k) := inferInstance
    have hA0 : (fun ω (k : Fin 0) ↦ A k ω) = fun _ ↦ (default : ∀ k : Fin 0, α k) := by
      funext ω; exact huniq.eq_default _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, condMutualInfoRVReal_def, hA0,
      condEntropyRVReal_const_left default hZ]
    have heq : condEntropyRVReal (fun ω ↦ ((default : ∀ k : Fin 0, α k), C ω)) Z P =
        condEntropyRVReal C Z P := by
      let e : (∀ k : Fin 0, α k) × γ ≃ᵐ γ :=
        ⟨Equiv.uniqueProd γ _, Measurable.of_discrete, Measurable.of_discrete⟩
      change condEntropyRVReal (e.symm ∘ C) Z P = _
      exact condEntropyRVReal_comp_equiv_left e.symm hC hZ
    rw [heq]
    ring
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃ᵐ α (Fin.last m) × (∀ j : Fin m, α j.castSucc) :=
      ⟨(Fin.snocEquiv α).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hpack : condMutualInfoRVReal (fun ω (k : Fin (m + 1)) ↦ A k ω) C Z P =
        condMutualInfoRVReal
          (fun ω ↦ (A (Fin.last m) ω, fun j : Fin m ↦ A j.castSucc ω)) C Z P := by
      have hfn : (fun ω ↦ (A (Fin.last m) ω, fun j : Fin m ↦ A j.castSucc ω)) =
          e ∘ fun ω (k : Fin (m + 1)) ↦ A k ω := by
        funext ω; ext1 <;> [rfl; (funext j; rfl)]
      rw [hfn]
      exact (condMutualInfoRVReal_comp_equiv_left e (AEMeasurable.of_eval hA) hC hZ).symm
    have hprefix : condMutualInfoRVReal (A (Fin.last m)) C
        (fun ω ↦ (Z ω, fun j : Fin m ↦ A j.castSucc ω)) P =
        condMutualInfoRVReal (A (Fin.last m)) C
          (fun ω ↦ (Z ω, fun j : Fin (Fin.last m).val ↦
            A ⟨j.val, j.isLt.trans (Fin.last m).isLt⟩ ω)) P := rfl
    rw [hpack, condMutualInfoRVReal_pair_eq_add_right (hA (Fin.last m))
      (AEMeasurable.of_eval fun j : Fin m ↦ hA j.castSucc) hC hZ,
      ih (fun j ↦ hA j.castSucc), hprefix, Fin.sum_univ_castSucc]
    rfl

end MultivariateEquivariance

section BoolProductHelpers

private def unifBoolProd : Measure (Bool × Bool) :=
  (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure

private instance instIsProbabilityMeasureUnifBoolProd : IsProbabilityMeasure unifBoolProd := by
  dsimp [unifBoolProd]; infer_instance

private lemma unifBoolProd_singleton (a b : Bool) : unifBoolProd.real {(a, b)} = 4⁻¹ := by
  rw [unifBoolProd, Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool]
  norm_num

private lemma shannonEntropyRVReal_fst_unifBoolProd :
    shannonEntropyRVReal (Prod.fst : Bool × Bool → Bool) unifBoolProd = Real.log 2 := by
  rw [shannonEntropyRVReal_def, unifBoolProd, ← Measure.fst, Measure.fst_prod,
    shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_bool]
  norm_num

private lemma shannonEntropyRVReal_snd_unifBoolProd :
    shannonEntropyRVReal (Prod.snd : Bool × Bool → Bool) unifBoolProd = Real.log 2 := by
  rw [shannonEntropyRVReal_def, unifBoolProd, ← Measure.snd, Measure.snd_prod,
    shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_bool]
  norm_num

private lemma shannonEntropyRVReal_id_unifBoolProd :
    shannonEntropyRVReal (id : Bool × Bool → Bool × Bool) unifBoolProd = 2 * Real.log 2 := by
  rw [shannonEntropyRVReal_def, Measure.map_id, unifBoolProd,
    shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_prod, condEntropyReal_prod,
    shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_bool]
  norm_num; ring

private lemma indepFun_fst_snd_unifBoolProd :
    (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[unifBoolProd] (Prod.snd : Bool × Bool → Bool) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable]
  rw [show unifBoolProd.map (fun z : Bool × Bool ↦ (z.1, z.2)) = unifBoolProd from
      Measure.map_id,
    ← Measure.fst, ← Measure.snd]
  dsimp [unifBoolProd]
  rw [Measure.fst_prod, Measure.snd_prod]

private lemma shannonEntropyRVReal_bne_unifBoolProd :
    shannonEntropyRVReal (fun z : Bool × Bool ↦ bne z.1 z.2) unifBoolProd = Real.log 2 := by
  have hunif : ∀ b : Bool, (unifBoolProd.map (fun z : Bool × Bool ↦ bne z.1 z.2)) {b} =
      (Fintype.card Bool : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
    have hsum : unifBoolProd ((fun z : Bool × Bool ↦ bne z.1 z.2) ⁻¹' {b}) =
        (ENNReal.ofReal (4⁻¹) + ENNReal.ofReal (4⁻¹)) := by
      have hset : ((fun z : Bool × Bool ↦ bne z.1 z.2) ⁻¹' {b}) =
          ({(false, b)} : Set (Bool × Bool)) ∪ {(true, !b)} := by
        ext ⟨x, y⟩; cases x <;> cases y <;> cases b <;> simp
      rw [hset, measure_union (Set.disjoint_singleton.2 (by simp)) (measurableSet_singleton _)]
      have hm : ∀ p : Bool × Bool, unifBoolProd {p} = ENNReal.ofReal (4⁻¹) := fun ⟨x, y⟩ ↦ by
        rw [← unifBoolProd_singleton x y, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top unifBoolProd _)]
      rw [hm (false, b), hm (true, !b)]
    rw [hsum, ← ENNReal.ofReal_add (by positivity) (by positivity), Fintype.card_bool]
    rw [show (4⁻¹ : ℝ) + 4⁻¹ = ((2 : ℕ) : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [shannonEntropyRVReal_def,
    (shannonEntropyReal_eq_log_card_iff
      (unifBoolProd.map (fun z : Bool × Bool ↦ bne z.1 z.2))).2 hunif,
    Fintype.card_bool]
  norm_num

private lemma condMutualInfoRVReal_id_snd_fst_unifBoolProd :
    condMutualInfoRVReal (id : Bool × Bool → Bool × Bool) Prod.snd Prod.fst unifBoolProd =
      Real.log 2 := by
  have h1 : condEntropyRVReal (Prod.snd : Bool × Bool → Bool) Prod.fst unifBoolProd =
      Real.log 2 := by
    rw [(condEntropyRVReal_eq_shannonEntropyRVReal_iff measurable_snd.aemeasurable
        measurable_fst.aemeasurable).2 indepFun_fst_snd_unifBoolProd.symm,
      shannonEntropyRVReal_snd_unifBoolProd]
  have h2 : condEntropyRVReal (Prod.snd : Bool × Bool → Bool)
      (fun ω : Bool × Bool ↦ (id ω, ω.1)) unifBoolProd = 0 := by
    change condEntropyRVReal ((Prod.snd ∘ Prod.fst) ∘ fun ω : Bool × Bool ↦ (id ω, ω.1))
        (fun ω : Bool × Bool ↦ (id ω, ω.1)) unifBoolProd = 0
    exact condEntropyRVReal_comp_self (measurable_snd.comp measurable_fst)
      (measurable_id.prodMk measurable_fst).aemeasurable
  rw [condMutualInfoRVReal_comm measurable_id.aemeasurable measurable_snd.aemeasurable
      measurable_fst.aemeasurable,
    condMutualInfoRVReal_eq_cond_sub measurable_snd.aemeasurable measurable_id.aemeasurable
      measurable_fst.aemeasurable,
    h1, h2, sub_zero]

private lemma condMutualInfoRVReal_eq_zero_of_indepFun_prod
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hind : U ⟂ᵢ[P] (fun ω ↦ (V ω, W ω))) :
    condMutualInfoRVReal U V W P = 0 := by
  rw [condMutualInfoRVReal_eq_zero_iff hU.aemeasurable hV.aemeasurable hW.aemeasurable]
  have hindW : U ⟂ᵢ[P] W := hind.comp measurable_id measurable_snd
  intro u v w
  have h1 : P.real (U ⁻¹' {u} ∩ (V ⁻¹' {v} ∩ W ⁻¹' {w})) =
      P.real (U ⁻¹' {u}) * P.real (V ⁻¹' {v} ∩ W ⁻¹' {w}) := by
    have hpre : (fun ω ↦ (V ω, W ω)) ⁻¹' {(v, w)} = V ⁻¹' {v} ∩ W ⁻¹' {w} := by
      ext ω; simp
    have hprob := congrArg ENNReal.toReal
      (hind.measure_inter_preimage_eq_mul {u} {(v, w)}
        (measurableSet_singleton u) (measurableSet_singleton (v, w)))
    simp only [Measure.real, ENNReal.toReal_mul] at hprob ⊢
    rwa [hpre] at hprob
  have h2 : P.real (U ⁻¹' {u} ∩ W ⁻¹' {w}) = P.real (U ⁻¹' {u}) * P.real (W ⁻¹' {w}) := by
    have hprob := congrArg ENNReal.toReal
      (hindW.measure_inter_preimage_eq_mul {u} {w}
        (measurableSet_singleton u) (measurableSet_singleton w))
    simpa only [Measure.real, ENNReal.toReal_mul] using hprob
  rw [h1, h2]
  ring

/-- Strict separation between the gain over $\max\{I(A_1; C \mid Z), I(A_2; C \mid Z)\}$ and
$\max\{I(A_2; C \mid Z, A_1), I(A_1; C \mid Z, A_2)\}$: on independent uniform `C, A₁, A₂ : Bool`
with `Z = C ⊕ A₁`,
$I(A_1, A_2; C \mid Z) - \max\{I(A_1; C \mid Z), I(A_2; C \mid Z)\} = 0 < \ln 2 =
\max\{I(A_2; C \mid Z, A_1), I(A_1; C \mid Z, A_2)\}$. -/
theorem exists_multivariate_gain_sub_max_ne_max :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (A₁ A₂ C Z : Ω → Bool),
      Measurable A₁ ∧ Measurable A₂ ∧ Measurable C ∧ Measurable Z ∧
      A₁ ⟂ᵢ[P] C ∧ A₂ ⟂ᵢ[P] C ∧ A₁ ⟂ᵢ[P] A₂ ∧
      condMutualInfoRVReal (fun ω ↦ (A₁ ω, A₂ ω)) C Z P -
          max (condMutualInfoRVReal A₁ C Z P) (condMutualInfoRVReal A₂ C Z P) <
        max (condMutualInfoRVReal A₂ C (fun ω ↦ (Z ω, A₁ ω)) P)
          (condMutualInfoRVReal A₁ C (fun ω ↦ (Z ω, A₂ ω)) P) := by
  let P : Measure ((Bool × Bool) × Bool) := unifBoolProd.prod (PMF.uniformFintype Bool).toMeasure
  let A₁ : (Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.2
  let A₂ : (Bool × Bool) × Bool → Bool := fun ω ↦ ω.2
  let C : (Bool × Bool) × Bool → Bool := fun ω ↦ ω.1.1
  let Z : (Bool × Bool) × Bool → Bool := fun ω ↦ bne ω.1.1 ω.1.2
  have _ : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have hpf1 : P.map Prod.fst = unifBoolProd := by
    dsimp [P]; rw [← Measure.fst, Measure.fst_prod]
  have hpf2 : P.map Prod.snd = (PMF.uniformFintype Bool).toMeasure := by
    dsimp [P]; rw [← Measure.snd, Measure.snd_prod]
  have hind_snd_fst :
      (Prod.snd : (Bool × Bool) × Bool → Bool) ⟂ᵢ[P]
        (Prod.fst : (Bool × Bool) × Bool → Bool × Bool) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable]
    change P.map Prod.swap = (P.map Prod.snd).prod (P.map Prod.fst)
    rw [hpf1, hpf2]
    exact Measure.prod_swap
  refine ⟨(Bool × Bool) × Bool, inferInstance, P, inferInstance, A₁, A₂, C, Z,
    Measurable.of_discrete, Measurable.of_discrete, Measurable.of_discrete,
    Measurable.of_discrete, ?_, ?_, ?_, ?_⟩
  · rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable]
    have hcomp1 : P.map (fun ω : (Bool × Bool) × Bool ↦ (A₁ ω, C ω)) =
        unifBoolProd.map (fun u : Bool × Bool ↦ (u.2, u.1)) := by
      change P.map ((fun u : Bool × Bool ↦ (u.2, u.1)) ∘ Prod.fst) = _
      rw [← Measure.map_map Measurable.of_discrete measurable_fst, hpf1]
    have hcomp2 : P.map A₁ = unifBoolProd.map Prod.snd := by
      change P.map (Prod.snd ∘ Prod.fst) = _
      rw [← Measure.map_map measurable_snd measurable_fst, hpf1]
    have hcomp3 : P.map C = unifBoolProd.map Prod.fst := by
      change P.map (Prod.fst ∘ Prod.fst) = _
      rw [← Measure.map_map measurable_fst measurable_fst, hpf1]
    rw [hcomp1, hcomp2, hcomp3]
    exact (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
      measurable_fst.aemeasurable).1 indepFun_fst_snd_unifBoolProd.symm
  · exact hind_snd_fst.comp measurable_id measurable_fst
  · exact hind_snd_fst.symm.comp measurable_snd measurable_id
  · have hcmi_a2_cz : condMutualInfoRVReal A₂ C (fun ω ↦ (Z ω, A₁ ω)) P = 0 := by
      have hind1 : A₂ ⟂ᵢ[P] (fun ω ↦ (C ω, (Z ω, A₁ ω))) := by
        change A₂ ⟂ᵢ[P] ((fun u : Bool × Bool ↦ (u.1, (bne u.1 u.2, u.2))) ∘ Prod.fst)
        exact hind_snd_fst.comp measurable_id Measurable.of_discrete
      exact condMutualInfoRVReal_eq_zero_of_indepFun_prod Measurable.of_discrete
        Measurable.of_discrete Measurable.of_discrete hind1
    have hcmi_a2_z : condMutualInfoRVReal A₂ C Z P = 0 := by
      have hind2 : A₂ ⟂ᵢ[P] (fun ω ↦ (C ω, Z ω)) := by
        change A₂ ⟂ᵢ[P] ((fun u : Bool × Bool ↦ (u.1, bne u.1 u.2)) ∘ Prod.fst)
        exact hind_snd_fst.comp measurable_id Measurable.of_discrete
      exact condMutualInfoRVReal_eq_zero_of_indepFun_prod Measurable.of_discrete
        Measurable.of_discrete Measurable.of_discrete hind2
    have hcmi_a1_z : condMutualInfoRVReal A₁ C Z P = Real.log 2 := by
      have hent_push : ∀ {α β : Type} [Fintype α] [Fintype β]
          [MeasurableSpace α] [MeasurableSpace β]
          (f : Bool × Bool → α) (g : Bool × Bool → β),
          condEntropyRVReal (f ∘ Prod.fst) (g ∘ Prod.fst) P =
            condEntropyRVReal f g unifBoolProd := fun f g ↦ by
        rw [condEntropyRVReal_def, condEntropyRVReal_def]
        change condEntropyReal (P.map ((fun u ↦ (f u, g u)) ∘ Prod.fst)) = _
        rw [← Measure.map_map Measurable.of_discrete measurable_fst, hpf1]
      have hcmi_map : condMutualInfoRVReal A₁ C Z P =
          condMutualInfoRVReal (Prod.snd : Bool × Bool → Bool) Prod.fst
            (fun u : Bool × Bool ↦ bne u.1 u.2) unifBoolProd := by
        rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def]
        have h1 : condEntropyRVReal A₁ Z P =
            condEntropyRVReal (Prod.snd : Bool × Bool → Bool)
              (fun u : Bool × Bool ↦ bne u.1 u.2) unifBoolProd :=
          hent_push Prod.snd (fun u : Bool × Bool ↦ bne u.1 u.2)
        have h2 : condEntropyRVReal C Z P =
            condEntropyRVReal (Prod.fst : Bool × Bool → Bool)
              (fun u : Bool × Bool ↦ bne u.1 u.2) unifBoolProd :=
          hent_push Prod.fst (fun u : Bool × Bool ↦ bne u.1 u.2)
        have h3 : condEntropyRVReal (fun ω ↦ (A₁ ω, C ω)) Z P =
            condEntropyRVReal (fun u : Bool × Bool ↦ (u.2, u.1))
              (fun u : Bool × Bool ↦ bne u.1 u.2) unifBoolProd :=
          hent_push (fun u : Bool × Bool ↦ (u.2, u.1)) (fun u : Bool × Bool ↦ bne u.1 u.2)
        rw [h1, h2, h3]
      rw [hcmi_map, condMutualInfoRVReal_comm measurable_snd.aemeasurable
        measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable,
        condMutualInfoRVReal_eq_cond_sub measurable_fst.aemeasurable measurable_snd.aemeasurable
          Measurable.of_discrete.aemeasurable]
      have he_cz : condEntropyRVReal (Prod.fst : Bool × Bool → Bool)
          (fun u : Bool × Bool ↦ bne u.1 u.2) unifBoolProd = Real.log 2 := by
        let e : Bool × Bool ≃ᵐ Bool × Bool :=
          ⟨⟨fun u ↦ (u.1, bne u.1 u.2), fun v ↦ (v.1, bne v.1 v.2),
            fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl,
            fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl⟩,
            Measurable.of_discrete, Measurable.of_discrete⟩
        have hjoint : shannonEntropyRVReal (fun u : Bool × Bool ↦ (u.1, bne u.1 u.2))
            unifBoolProd = 2 * Real.log 2 := by
          change shannonEntropyRVReal (e ∘ id) unifBoolProd = _
          rw [shannonEntropyRVReal_comp_equiv e measurable_id.aemeasurable,
            shannonEntropyRVReal_id_unifBoolProd]
        linarith [shannonEntropyRVReal_prod_eq_right (U := Prod.fst)
          (V := fun u : Bool × Bool ↦ bne u.1 u.2) (P := unifBoolProd)
          measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable,
          shannonEntropyRVReal_bne_unifBoolProd]
      have he_c_az : condEntropyRVReal (Prod.fst : Bool × Bool → Bool)
          (fun u : Bool × Bool ↦ (u.2, bne u.1 u.2)) unifBoolProd = 0 := by
        have hdet : (Prod.fst : Bool × Bool → Bool) =
            (fun p : Bool × Bool ↦ bne p.1 p.2) ∘ (fun u : Bool × Bool ↦ (u.2, bne u.1 u.2)) := by
          funext ⟨a, b⟩; cases a <;> cases b <;> rfl
        calc condEntropyRVReal (Prod.fst : Bool × Bool → Bool)
              (fun u : Bool × Bool ↦ (u.2, bne u.1 u.2)) unifBoolProd
          _ = condEntropyRVReal
                ((fun p : Bool × Bool ↦ bne p.1 p.2) ∘
                  (fun u : Bool × Bool ↦ (u.2, bne u.1 u.2)))
                (fun u : Bool × Bool ↦ (u.2, bne u.1 u.2)) unifBoolProd := by
              congr 1
          _ = 0 :=
              condEntropyRVReal_comp_self (g := fun p : Bool × Bool ↦ bne p.1 p.2)
                Measurable.of_discrete Measurable.of_discrete.aemeasurable
      rw [he_cz, he_c_az, sub_zero]
    have hpair1 := condMutualInfoRVReal_pair_eq_add_left Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable (P := P) (A₁ := A₁) (A₂ := A₂) (C := C) (Z := Z)
    have hpair2 := condMutualInfoRVReal_pair_eq_add_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable (P := P) (A₁ := A₁) (A₂ := A₂) (C := C) (Z := Z)
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have h_a1_za2 : condMutualInfoRVReal A₁ C (fun ω ↦ (Z ω, A₂ ω)) P = Real.log 2 := by linarith
    have hsub : condMutualInfoRVReal (fun ω ↦ (A₁ ω, A₂ ω)) C Z P -
        max (condMutualInfoRVReal A₁ C Z P) (condMutualInfoRVReal A₂ C Z P) = 0 := by
      rw [condMutualInfoRVReal_pair_sub_max Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable, hcmi_a2_cz, h_a1_za2]
      exact min_eq_left hlog2_pos.le
    have hmax : max (condMutualInfoRVReal A₂ C (fun ω ↦ (Z ω, A₁ ω)) P)
        (condMutualInfoRVReal A₁ C (fun ω ↦ (Z ω, A₂ ω)) P) = Real.log 2 := by
      rw [hcmi_a2_cz, h_a1_za2]
      exact max_eq_right hlog2_pos.le
    linarith

end BoolProductHelpers

section CoInfoDef

variable {Ω αZ αC αA : Type*} [MeasurableSpace Ω]
  [Fintype αZ] [Fintype αC] [Fintype αA]
  [MeasurableSpace αZ] [MeasurableSpace αC] [MeasurableSpace αA]

/-- Shannon co-information (3-way multivariate mutual information)
$I(Z; C; A) = I(Z; C) - I(Z; C \mid A)$. -/
def shannonCoInfoRVReal (Z : Ω → αZ) (C : Ω → αC) (A : Ω → αA) (P : Measure Ω) : ℝ :=
  (mutualInfoRV Z C P).toReal - condMutualInfoRVReal Z C A P

/-- Definitional unfolding of `shannonCoInfoRVReal`. -/
lemma shannonCoInfoRVReal_def (Z : Ω → αZ) (C : Ω → αC) (A : Ω → αA) (P : Measure Ω) :
    shannonCoInfoRVReal Z C A P =
      (mutualInfoRV Z C P).toReal - condMutualInfoRVReal Z C A P := rfl

end CoInfoDef

section GeneralizationLowerBound

variable {Ω αZ αC αA αX : Type*} [MeasurableSpace Ω]
  [Fintype αZ] [Fintype αC] [Fintype αA] [Fintype αX]
  [MeasurableSpace αZ] [MeasurableSingletonClass αZ]
  [MeasurableSpace αC] [MeasurableSingletonClass αC]
  [MeasurableSpace αA] [MeasurableSingletonClass αA]
  [MeasurableSpace αX] [MeasurableSingletonClass αX]

/-- Co-information upper bound: $I(Z; C; A) \le I(Z; C)$. -/
theorem shannonCoInfoRVReal_le_mutualInfoRV (Z : Ω → αZ) (C : Ω → αC) (A : Ω → αA)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hC : AEMeasurable C P) (hA : AEMeasurable A P) :
    shannonCoInfoRVReal Z C A P ≤ (mutualInfoRV Z C P).toReal := by
  rw [shannonCoInfoRVReal_def]
  linarith [condMutualInfoRVReal_nonneg hZ hC hA]

/-- Co-information symmetry difference identity:
$I(Z; C; A) - I(Z; A) = -I(Z; A \mid C)$. -/
theorem shannonCoInfoRVReal_sub_mutualInfoRV_eq {Z : Ω → αZ} {C : Ω → αC} {A : Ω → αA}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hC : AEMeasurable C P) (hA : AEMeasurable A P) :
    shannonCoInfoRVReal Z C A P - (mutualInfoRV Z A P).toReal =
      -condMutualInfoRVReal Z A C P := by
  have hcomm_pair : condEntropyRVReal Z (fun ω ↦ (C ω, A ω)) P =
      condEntropyRVReal Z (fun ω ↦ (A ω, C ω)) P := by
    change condEntropyRVReal Z (MeasurableEquiv.prodComm ∘ fun ω ↦ (A ω, C ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hZ (hA.prodMk hC)
  rw [shannonCoInfoRVReal_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hC,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hZ hA,
    condMutualInfoRVReal_eq_cond_sub hZ hC hA,
    condMutualInfoRVReal_eq_cond_sub hZ hA hC, hcomm_pair]
  ring

/-- Co-information is symmetric in its second and third arguments. -/
theorem shannonCoInfoRVReal_comm_right {Z : Ω → αZ} {C : Ω → αC} {A : Ω → αA}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hC : AEMeasurable C P) (hA : AEMeasurable A P) :
    shannonCoInfoRVReal Z C A P = shannonCoInfoRVReal Z A C P := by
  linarith [shannonCoInfoRVReal_sub_mutualInfoRV_eq hZ hC hA,
    shannonCoInfoRVReal_sub_mutualInfoRV_eq hZ hA hC,
    shannonCoInfoRVReal_def Z A C P]

/-- **Conditional data-processing inequality** for deterministic post-processing:
$I(F(X); A \mid C) \le I(X; A \mid C)$. -/
theorem condMutualInfoRVReal_comp_fst_le {F : αX → αZ} (hF : Measurable F)
    {X : Ω → αX} {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hA : AEMeasurable A P) (hC : AEMeasurable C P) :
    condMutualInfoRVReal (F ∘ X) A C P ≤ condMutualInfoRVReal X A C P := by
  have hmap_le : condEntropyRVReal A (fun ω ↦ (X ω, C ω)) P ≤
      condEntropyRVReal A (fun ω ↦ ((F ∘ X) ω, C ω)) P := by
    have hcomp : (fun ω ↦ ((F ∘ X) ω, C ω)) = (Prod.map F id) ∘ (fun ω ↦ (X ω, C ω)) := rfl
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right hA (hX.prodMk hC) (hF.prodMap measurable_id)
  rw [condMutualInfoRVReal_comm (hF.comp_aemeasurable hX) hA hC,
    condMutualInfoRVReal_comm hX hA hC,
    condMutualInfoRVReal_eq_cond_sub hA (hF.comp_aemeasurable hX) hC,
    condMutualInfoRVReal_eq_cond_sub hA hX hC]
  linarith

/-- **Conditional data-processing inequality** from conditional independence of $Z$ and $A$
given $(X, C)$: if $I(Z; A \mid X, C) = 0$, then $I(Z; A \mid C) \le I(X; A \mid C)$. -/
theorem condMutualInfoRVReal_le_of_condMutualInfoRVReal_eq_zero {Z : Ω → αZ} {X : Ω → αX}
    {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hX : AEMeasurable X P)
    (hA : AEMeasurable A P) (hC : AEMeasurable C P)
    (hind : condMutualInfoRVReal Z A (fun ω ↦ (X ω, C ω)) P = 0) :
    condMutualInfoRVReal Z A C P ≤ condMutualInfoRVReal X A C P := by
  have h1 := condMutualInfoRVReal_pair_eq_add_left hX hZ hA hC (P := P)
  have h2 := condMutualInfoRVReal_pair_eq_add_right hX hZ hA hC (P := P)
  have hswap : condMutualInfoRVReal Z A (fun ω ↦ (C ω, X ω)) P =
      condMutualInfoRVReal Z A (fun ω ↦ (X ω, C ω)) P := by
    change condMutualInfoRVReal Z A (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, C ω)) P = _
    exact condMutualInfoRVReal_comp_equiv_right MeasurableEquiv.prodComm hZ hA (hX.prodMk hC)
  have hnn : 0 ≤ condMutualInfoRVReal X A (fun ω ↦ (C ω, Z ω)) P :=
    condMutualInfoRVReal_nonneg hX hA (hC.prodMk hZ)
  linarith

/-- If $Z \perp (A, C) \mid X$ in the sense $I(Z; (A, C) \mid X) = 0$, then
$I(Z; A \mid X, C) = 0$. -/
theorem condMutualInfoRVReal_cond_pair_eq_zero_of_markov {Z : Ω → αZ} {X : Ω → αX}
    {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hX : AEMeasurable X P)
    (hA : AEMeasurable A P) (hC : AEMeasurable C P)
    (hmarkov : condMutualInfoRVReal Z (fun ω ↦ (A ω, C ω)) X P = 0) :
    condMutualInfoRVReal Z A (fun ω ↦ (X ω, C ω)) P = 0 := by
  have hcomm : condMutualInfoRVReal (fun ω ↦ (C ω, A ω)) Z X P =
      condMutualInfoRVReal Z (fun ω ↦ (A ω, C ω)) X P := by
    have hs : condMutualInfoRVReal (fun ω ↦ (C ω, A ω)) Z X P =
        condMutualInfoRVReal (fun ω ↦ (A ω, C ω)) Z X P := by
      change condMutualInfoRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (A ω, C ω)) Z X P = _
      exact condMutualInfoRVReal_comp_equiv_left MeasurableEquiv.prodComm (hA.prodMk hC) hZ hX
    exact hs.trans (condMutualInfoRVReal_comm (hA.prodMk hC) hZ hX)
  have hchain := condMutualInfoRVReal_pair_eq_add_left hC hA hZ hX (P := P)
  have hnn1 : 0 ≤ condMutualInfoRVReal C Z X P := condMutualInfoRVReal_nonneg hC hZ hX
  have hnn2 : 0 ≤ condMutualInfoRVReal A Z (fun ω ↦ (X ω, C ω)) P :=
    condMutualInfoRVReal_nonneg hA hZ (hX.prodMk hC)
  rw [condMutualInfoRVReal_comm hZ hA (hX.prodMk hC)]
  linarith

/-- **Conditional data-processing inequality** for any Markov chain $(A, C) \to X \to Z$
expressed via $I(Z; (A, C) \mid X) = 0$. -/
theorem condMutualInfoRVReal_le_of_markov {Z : Ω → αZ} {X : Ω → αX}
    {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hX : AEMeasurable X P)
    (hA : AEMeasurable A P) (hC : AEMeasurable C P)
    (hmarkov : condMutualInfoRVReal Z (fun ω ↦ (A ω, C ω)) X P = 0) :
    condMutualInfoRVReal Z A C P ≤ condMutualInfoRVReal X A C P :=
  condMutualInfoRVReal_le_of_condMutualInfoRVReal_eq_zero hZ hX hA hC
    (condMutualInfoRVReal_cond_pair_eq_zero_of_markov hZ hX hA hC hmarkov)

end GeneralizationLowerBound

/-- Bridge from Mathlib's `ProbabilityTheory.CondIndepFun` to vanishing conditional mutual
information on finite singleton alphabets. -/
theorem condMutualInfoRVReal_eq_zero_of_condIndepFun {Ω αA αZ αC : Type*}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Fintype αA] [Fintype αZ] [Fintype αC]
    [MeasurableSpace αA] [MeasurableSingletonClass αA]
    [MeasurableSpace αZ] [MeasurableSingletonClass αZ]
    [MeasurableSpace αC] [MeasurableSingletonClass αC]
    {U : Ω → αA} {V : Ω → αZ} {W : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hW : Measurable W)
    (hind : U ⟂ᵢ[W, hW; P] V) :
    condMutualInfoRVReal U V W P = 0 := by
  classical
  rw [condMutualInfoRVReal_eq_zero_iff hU.aemeasurable hV.aemeasurable hW.aemeasurable]
  let mW : MeasurableSpace Ω := MeasurableSpace.comap W inferInstance
  have hmW : mW ≤ mΩ := hW.comap_le
  have hce := (condIndepFun_iff_condExp_inter_preimage_eq_mul hU hV).1 hind
  intro x y w
  by_cases hne : (W ⁻¹' {w}).Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne
    have hconst : ∀ {f : Ω → ℝ}, @Measurable Ω ℝ mW inferInstance f →
        ∀ ω ∈ W ⁻¹' {w}, f ω = f ω₀ := by
      intro f hf ω hω
      have hset : MeasurableSet[mW] (f ⁻¹' {f ω₀}) := hf (measurableSet_singleton (f ω₀))
      obtain ⟨T, _, hT⟩ := hset
      have hmem₀ : w ∈ T := by
        have : ω₀ ∈ f ⁻¹' {f ω₀} := rfl
        rw [← hT, Set.mem_preimage, hω₀] at this
        exact this
      have hmem : ω ∈ f ⁻¹' {f ω₀} := by
        rw [← hT, Set.mem_preimage, hω]
        exact hmem₀
      exact hmem
    have hw_mW : MeasurableSet[mW] (W ⁻¹' {w}) := ⟨{w}, measurableSet_singleton w, rfl⟩
    have hw_meas : MeasurableSet[mΩ] (W ⁻¹' {w}) := hmW _ hw_mW
    have hU_meas : MeasurableSet[mΩ] (U ⁻¹' {x}) := hU (measurableSet_singleton x)
    have hV_meas : MeasurableSet[mΩ] (V ⁻¹' {y}) := hV (measurableSet_singleton y)
    have hce_xy := hce {x} {y} (measurableSet_singleton x) (measurableSet_singleton y)
    have hreal_eq : ∀ {s : Set Ω} (hs : MeasurableSet[mΩ] s),
        P.real (s ∩ W ⁻¹' {w}) = (P⟦s | mW⟧) ω₀ * P.real (W ⁻¹' {w}) := fun {s} hs ↦ by
      have hint : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator hs
      have hset_int := setIntegral_condExp hmW hint hw_mW
      have hLHS : (∫ ω in W ⁻¹' {w}, (s.indicator (fun _ ↦ (1 : ℝ))) ω ∂P) =
          P.real (s ∩ W ⁻¹' {w}) := by
        rw [← integral_indicator hw_meas]
        have hind_eq : (W ⁻¹' {w}).indicator (s.indicator (fun _ ↦ (1 : ℝ))) =
            (s ∩ W ⁻¹' {w}).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ W ⁻¹' {w} <;> simp [h1, h2]
        rw [hind_eq, integral_indicator (hs.inter hw_meas), setIntegral_const, smul_eq_mul,
          mul_one]
      have hRHS : (∫ ω in W ⁻¹' {w}, (P⟦s | mW⟧) ω ∂P) =
          (P⟦s | mW⟧) ω₀ * P.real (W ⁻¹' {w}) := by
        have heq_on : Set.EqOn (P⟦s | mW⟧) (fun _ ↦ (P⟦s | mW⟧) ω₀) (W ⁻¹' {w}) := fun ω hω ↦
          hconst (stronglyMeasurable_condExp (m := mW)).measurable ω hω
        rw [setIntegral_congr_fun hw_meas heq_on, setIntegral_const, smul_eq_mul, mul_comm]
      linarith
    have hLHS_xy : P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w})) =
        (P⟦U ⁻¹' {x} | mW⟧) ω₀ * (P⟦V ⁻¹' {y} | mW⟧) ω₀ * P.real (W ⁻¹' {w}) := by
      have hint_xy : Integrable ((U ⁻¹' {x} ∩ V ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (hU_meas.inter hV_meas)
      have hset_int := setIntegral_condExp hmW hint_xy hw_mW
      have hL : (∫ ω in W ⁻¹' {w},
            ((U ⁻¹' {x} ∩ V ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) ω ∂P) =
          P.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w})) := by
        rw [← integral_indicator hw_meas]
        have hind_eq : (W ⁻¹' {w}).indicator
            ((U ⁻¹' {x} ∩ V ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ))) =
            (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w})).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω
          by_cases h1 : ω ∈ U ⁻¹' {x} <;> by_cases h2 : ω ∈ V ⁻¹' {y} <;>
            by_cases h3 : ω ∈ W ⁻¹' {w} <;> simp [h1, h2, h3]
        rw [hind_eq, integral_indicator (hU_meas.inter (hV_meas.inter hw_meas)),
          setIntegral_const, smul_eq_mul, mul_one]
      have hae_restr : (P⟦U ⁻¹' {x} ∩ V ⁻¹' {y} | mW⟧) =ᵐ[P.restrict (W ⁻¹' {w})]
          fun ω ↦ (P⟦U ⁻¹' {x} | mW⟧) ω * (P⟦V ⁻¹' {y} | mW⟧) ω :=
        ae_restrict_of_ae hce_xy
      have hR1 : (∫ ω in W ⁻¹' {w}, (P⟦U ⁻¹' {x} ∩ V ⁻¹' {y} | mW⟧) ω ∂P) =
          ∫ ω in W ⁻¹' {w}, (P⟦U ⁻¹' {x} | mW⟧) ω * (P⟦V ⁻¹' {y} | mW⟧) ω ∂P :=
        integral_congr_ae hae_restr
      have heq_mul : Set.EqOn (fun ω ↦ (P⟦U ⁻¹' {x} | mW⟧) ω * (P⟦V ⁻¹' {y} | mW⟧) ω)
          (fun _ ↦ (P⟦U ⁻¹' {x} | mW⟧) ω₀ * (P⟦V ⁻¹' {y} | mW⟧) ω₀) (W ⁻¹' {w}) := by
        intro ω hω
        dsimp only
        rw [hconst (stronglyMeasurable_condExp (m := mW)).measurable ω hω,
          hconst (stronglyMeasurable_condExp (m := mW)).measurable ω hω]
      have hR2 : (∫ ω in W ⁻¹' {w}, (P⟦U ⁻¹' {x} | mW⟧) ω * (P⟦V ⁻¹' {y} | mW⟧) ω ∂P) =
          (P⟦U ⁻¹' {x} | mW⟧) ω₀ * (P⟦V ⁻¹' {y} | mW⟧) ω₀ * P.real (W ⁻¹' {w}) := by
        rw [setIntegral_congr_fun hw_meas heq_mul, setIntegral_const, smul_eq_mul, mul_comm]
      linarith
    rw [hLHS_xy, hreal_eq hU_meas, hreal_eq hV_meas]
    ring
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {w}) = ∅ := by
      rw [hne, Set.inter_empty, Set.inter_empty]
    have h2 : U ⁻¹' {x} ∩ W ⁻¹' {w} = ∅ := by rw [hne, Set.inter_empty]
    rw [h1, h2, hne, measureReal_empty, mul_zero, zero_mul]

section GeneralizationLowerBound

variable {Ω αZ αC αA αX : Type*} [MeasurableSpace Ω]
  [Fintype αC] [Fintype αA] [Fintype αX]
  [MeasurableSpace αZ] [MeasurableSingletonClass αZ]
  [MeasurableSpace αC] [MeasurableSingletonClass αC]
  [MeasurableSpace αA] [MeasurableSingletonClass αA]
  [MeasurableSpace αX] [MeasurableSingletonClass αX]

section DeterministicBounds

/-- **Generalization mutual-information bound for deterministic encoders**: for any measurable
representation $Z = F(X)$, $I(Z; A) \le I(Z; C) + I(X; A \mid C)$. -/
theorem mutualInfoRV_det_le_class_add [Finite αZ] {F : αX → αZ} (hF : Measurable F)
    {X : Ω → αX} {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hA : AEMeasurable A P) (hC : AEMeasurable C P) :
    (mutualInfoRV (F ∘ X) A P).toReal ≤
      (mutualInfoRV (F ∘ X) C P).toReal + condMutualInfoRVReal X A C P := by
  let _ : Fintype αZ := Fintype.ofFinite αZ
  have hZ := hF.comp_aemeasurable hX
  have hco := shannonCoInfoRVReal_le_mutualInfoRV (F ∘ X) C A P hZ hC hA
  have hsub := shannonCoInfoRVReal_sub_mutualInfoRV_eq hZ hC hA
  have hdpi := condMutualInfoRVReal_comp_fst_le hF hX hA hC
  linarith

private lemma mutualInfoRV_det_sub_condMutualInfo_le [Finite αZ] {F : αX → αZ} (hF : Measurable F)
    {X : Ω → αX} {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hA : AEMeasurable A P) (hC : AEMeasurable C P) :
    (mutualInfoRV (F ∘ X) A P).toReal - condMutualInfoRVReal X A C P ≤
      (mutualInfoRV (F ∘ X) C P).toReal := by
  linarith [mutualInfoRV_det_le_class_add hF hX hA hC]

private lemma neg_condMutualInfoRVReal_le_mutualInfoRV_sub_det [Finite αZ] {F : αX → αZ}
    (hF : Measurable F) {X : Ω → αX} {A : Ω → αA} {C : Ω → αC} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hA : AEMeasurable A P)
    (hC : AEMeasurable C P) :
    -condMutualInfoRVReal X A C P ≤
      (mutualInfoRV (F ∘ X) C P).toReal - (mutualInfoRV (F ∘ X) A P).toReal := by
  linarith [mutualInfoRV_det_le_class_add hF hX hA hC]

end DeterministicBounds

/-- **Generalization mutual-information bound for Markov encoders**: whenever
$I(Z; A \mid X, C) = 0$ (in particular when $(A, C) \to X \to Z$ is a Markov chain),
$I(Z; A) \le I(Z; C) + I(X; A \mid C)$. -/
theorem mutualInfoRV_markov_le_class_add [Fintype αZ] {Z : Ω → αZ} {X : Ω → αX}
    {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) (hX : AEMeasurable X P)
    (hA : AEMeasurable A P) (hC : AEMeasurable C P)
    (hind : condMutualInfoRVReal Z A (fun ω ↦ (X ω, C ω)) P = 0) :
    (mutualInfoRV Z A P).toReal ≤
      (mutualInfoRV Z C P).toReal + condMutualInfoRVReal X A C P := by
  have hco := shannonCoInfoRVReal_le_mutualInfoRV Z C A P hZ hC hA
  have hsub := shannonCoInfoRVReal_sub_mutualInfoRV_eq hZ hC hA
  have hdpi := condMutualInfoRVReal_le_of_condMutualInfoRVReal_eq_zero hZ hX hA hC hind
  linarith

/-- **Generalization mutual-information bound under `CondIndepFun`**: whenever
`Z ⟂ᵢ[X, hX; P] (fun ω ↦ (A ω, C ω))`, $I(Z; A) \le I(Z; C) + I(X; A \mid C)$. -/
theorem mutualInfoRV_condIndepFun_le_class_add [Finite αZ] [StandardBorelSpace Ω]
    {Z : Ω → αZ} {X : Ω → αX} {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : Measurable Z) (hX : Measurable X) (hA : Measurable A) (hC : Measurable C)
    (hmarkov : Z ⟂ᵢ[X, hX; P] (fun ω ↦ (A ω, C ω))) :
    (mutualInfoRV Z A P).toReal ≤
      (mutualInfoRV Z C P).toReal + condMutualInfoRVReal X A C P := by
  let _ : Fintype αZ := Fintype.ofFinite αZ
  exact mutualInfoRV_markov_le_class_add hZ.aemeasurable hX.aemeasurable hA.aemeasurable
    hC.aemeasurable
    (condMutualInfoRVReal_cond_pair_eq_zero_of_markov hZ.aemeasurable hX.aemeasurable
      hA.aemeasurable hC.aemeasurable
      (condMutualInfoRVReal_eq_zero_of_condIndepFun hZ (hA.prodMk hC) hX hmarkov))

/-- Witness refuting the subtracted-gap inequality $I(Z; A) \le I(Z; C) - I(X; A \mid C)$ for a
constant encoder $Z \equiv \mathrm{false}$, the projection encoder $Z = A$, and the lossless
encoder $Z = X$ on independent uniform $(C, A) \in \mathrm{Bool}^2$ with $X = (C, A)$. -/
theorem exists_counterexample_thm_lower_bound_published :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X : Bool × Bool → Bool × Bool) (C A Z₁ Z₂ : Bool × Bool → Bool)
      (Z_id : Bool × Bool → Bool × Bool),
      C ⟂ᵢ[P] A ∧ X = id ∧
      Z₁ = (fun _ ↦ false) ∘ X ∧ Z₂ = Prod.snd ∘ X ∧ Z_id = id ∘ X ∧
      (mutualInfoRV Z₁ C P).toReal - condMutualInfoRVReal X A C P <
        (mutualInfoRV Z₁ A P).toReal ∧
      (mutualInfoRV Z₂ C P).toReal - condMutualInfoRVReal X A C P <
        (mutualInfoRV Z₂ A P).toReal ∧
      (mutualInfoRV Z_id C P).toReal - condMutualInfoRVReal X A C P <
        (mutualInfoRV Z_id A P).toReal := by
  refine ⟨unifBoolProd, inferInstance, id, Prod.fst, Prod.snd,
    fun _ ↦ false, Prod.snd, id, indepFun_fst_snd_unifBoolProd, rfl, rfl, rfl, rfl, ?_⟩
  have hcmi : condMutualInfoRVReal (id : Bool × Bool → Bool × Bool) Prod.snd Prod.fst
      unifBoolProd = Real.log 2 := condMutualInfoRVReal_id_snd_fst_unifBoolProd
  have hmi_c_const : (mutualInfoRV (fun _ : Bool × Bool ↦ false) Prod.fst unifBoolProd).toReal =
      0 := by
    rw [(mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable
      measurable_fst.aemeasurable).2 (indepFun_const_left false Prod.fst), ENNReal.toReal_zero]
  have hmi_a_const : (mutualInfoRV (fun _ : Bool × Bool ↦ false) Prod.snd unifBoolProd).toReal =
      0 := by
    rw [(mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable
      measurable_snd.aemeasurable).2 (indepFun_const_left false Prod.snd), ENNReal.toReal_zero]
  have hmi_a_c : (mutualInfoRV (Prod.snd : Bool × Bool → Bool) Prod.fst unifBoolProd).toReal =
      0 := by
    rw [(mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
      measurable_fst.aemeasurable).2 indepFun_fst_snd_unifBoolProd.symm, ENNReal.toReal_zero]
  have hmi_a_a : (mutualInfoRV (Prod.snd : Bool × Bool → Bool) Prod.snd unifBoolProd).toReal =
      Real.log 2 := by
    have hself : condEntropyRVReal (Prod.snd : Bool × Bool → Bool) Prod.snd unifBoolProd = 0 := by
      change condEntropyRVReal (id ∘ Prod.snd) Prod.snd unifBoolProd = 0
      exact condEntropyRVReal_comp_self measurable_id measurable_snd.aemeasurable
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_snd.aemeasurable
        measurable_snd.aemeasurable, hself, sub_zero, shannonEntropyRVReal_snd_unifBoolProd]
  have hmi_id_c : (mutualInfoRV (id : Bool × Bool → Bool × Bool) Prod.fst unifBoolProd).toReal =
      Real.log 2 := by
    have hself : condEntropyRVReal (Prod.fst : Bool × Bool → Bool)
        (id : Bool × Bool → Bool × Bool) unifBoolProd = 0 := by
      change condEntropyRVReal (Prod.fst ∘ id) id unifBoolProd = 0
      exact condEntropyRVReal_comp_self measurable_fst measurable_id.aemeasurable
    rw [mutualInfoRV_comm measurable_id.aemeasurable measurable_fst.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_fst.aemeasurable
        measurable_id.aemeasurable, hself, sub_zero, shannonEntropyRVReal_fst_unifBoolProd]
  have hmi_id_a : (mutualInfoRV (id : Bool × Bool → Bool × Bool) Prod.snd unifBoolProd).toReal =
      Real.log 2 := by
    have hself : condEntropyRVReal (Prod.snd : Bool × Bool → Bool)
        (id : Bool × Bool → Bool × Bool) unifBoolProd = 0 := by
      change condEntropyRVReal (Prod.snd ∘ id) id unifBoolProd = 0
      exact condEntropyRVReal_comp_self measurable_snd measurable_id.aemeasurable
    rw [mutualInfoRV_comm measurable_id.aemeasurable measurable_snd.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_snd.aemeasurable
        measurable_id.aemeasurable, hself, sub_zero, shannonEntropyRVReal_snd_unifBoolProd]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Conditional-entropy decomposition $I(X; A \mid C) = H(A \mid C) - H(A \mid X, C)$. -/
theorem condMutualInfoRVReal_eq_sub_condEntropyRVReal
    {X : Ω → αX} {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hA : AEMeasurable A P) (hC : AEMeasurable C P) :
    condMutualInfoRVReal X A C P =
      condEntropyRVReal A C P - condEntropyRVReal A (fun ω ↦ (X ω, C ω)) P := by
  rw [condMutualInfoRVReal_comm hX hA hC, condMutualInfoRVReal_eq_cond_sub hA hX hC]

/-- Exact relationship between $I(A; C \mid X)$ and $I(X; A \mid C)$ when $A \perp C$:
$I(A; C \mid X) + I(X; A) = I(X; A \mid C)$. -/
theorem condMutualInfoRVReal_swap_add_mutualInfo_eq_of_indepFun
    {X : Ω → αX} {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hA : AEMeasurable A P) (hC : AEMeasurable C P)
    (hind : A ⟂ᵢ[P] C) :
    condMutualInfoRVReal A C X P + (mutualInfoRV X A P).toReal =
      condMutualInfoRVReal X A C P := by
  have hAC : condEntropyRVReal A C P = shannonEntropyRVReal A P :=
    (condEntropyRVReal_eq_shannonEntropyRVReal_iff hA hC).2 hind
  have hcomm : condEntropyRVReal A (fun ω ↦ (C ω, X ω)) P =
      condEntropyRVReal A (fun ω ↦ (X ω, C ω)) P := by
    change condEntropyRVReal A (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, C ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hA (hX.prodMk hC)
  rw [condMutualInfoRVReal_eq_cond_sub hA hC hX,
    condMutualInfoRVReal_eq_sub_condEntropyRVReal hX hA hC,
    mutualInfoRV_comm hX hA, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hA hX, hAC, hcomm]
  ring

/-- Monotonicity comparison under $A \perp C$: $I(A; C \mid X) \le I(X; A \mid C)$. -/
theorem condMutualInfoRVReal_swap_le_of_indepFun
    {X : Ω → αX} {A : Ω → αA} {C : Ω → αC} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hA : AEMeasurable A P) (hC : AEMeasurable C P)
    (hind : A ⟂ᵢ[P] C) :
    condMutualInfoRVReal A C X P ≤ condMutualInfoRVReal X A C P := by
  linarith [condMutualInfoRVReal_swap_add_mutualInfo_eq_of_indepFun hX hA hC hind,
    ENNReal.toReal_nonneg (a := mutualInfoRV X A P)]

/-- Strict separation witness under $A \perp C$: on independent uniform $(C, A) \in \mathrm{Bool}^2$
with $X = (C, A)$, $A \perp C$ holds while $I(X; A \mid C) = \ln 2 \ne 0 = H(A \mid X, C)$ and
$I(A; C \mid X) = 0 < \ln 2 = I(X; A \mid C)$. -/
theorem exists_condMutualInfoRVReal_symm_eq :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X : Bool × Bool → Bool × Bool) (A C : Bool × Bool → Bool),
      A ⟂ᵢ[P] C ∧
      condMutualInfoRVReal X A C P ≠ condEntropyRVReal A (fun ω ↦ (X ω, C ω)) P ∧
      condMutualInfoRVReal A C X P < condMutualInfoRVReal X A C P := by
  refine ⟨unifBoolProd, inferInstance, id, Prod.snd, Prod.fst,
    indepFun_fst_snd_unifBoolProd.symm, ?_⟩
  have h1 : condMutualInfoRVReal (id : Bool × Bool → Bool × Bool) Prod.snd Prod.fst
      unifBoolProd = Real.log 2 := condMutualInfoRVReal_id_snd_fst_unifBoolProd
  have h2 : condEntropyRVReal (Prod.snd : Bool × Bool → Bool)
      (fun ω : Bool × Bool ↦ (id ω, ω.1)) unifBoolProd = 0 := by
    change condEntropyRVReal ((Prod.snd ∘ Prod.fst) ∘ fun ω : Bool × Bool ↦ (id ω, ω.1))
        (fun ω : Bool × Bool ↦ (id ω, ω.1)) unifBoolProd = 0
    exact condEntropyRVReal_comp_self (measurable_snd.comp measurable_fst)
      (measurable_id.prodMk measurable_fst).aemeasurable
  have h3 : condMutualInfoRVReal (Prod.snd : Bool × Bool → Bool) Prod.fst
      (id : Bool × Bool → Bool × Bool) unifBoolProd = 0 := by
    have ha : condEntropyRVReal (Prod.snd : Bool × Bool → Bool)
        (id : Bool × Bool → Bool × Bool) unifBoolProd = 0 := by
      change condEntropyRVReal (Prod.snd ∘ id) id unifBoolProd = 0
      exact condEntropyRVReal_comp_self measurable_snd measurable_id.aemeasurable
    have hca : condEntropyRVReal (Prod.snd : Bool × Bool → Bool)
        (fun ω : Bool × Bool ↦ (ω.1, id ω)) unifBoolProd = 0 := by
      change condEntropyRVReal ((Prod.snd ∘ Prod.snd) ∘ fun ω : Bool × Bool ↦ (ω.1, id ω))
          (fun ω : Bool × Bool ↦ (ω.1, id ω)) unifBoolProd = 0
      exact condEntropyRVReal_comp_self (measurable_snd.comp measurable_snd)
        (measurable_fst.prodMk measurable_id).aemeasurable
    rw [condMutualInfoRVReal_eq_cond_sub measurable_snd.aemeasurable measurable_fst.aemeasurable
      measurable_id.aemeasurable, ha, hca, sub_zero]
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨by rw [h1, h2]; exact hlog2.ne', by rw [h1, h3]; exact hlog2⟩

end GeneralizationLowerBound

section VInformationExtensions

/-- Independence implies vanishing predictive $\mathcal{V}$-information: if $A \perp_P B$, then
$I_{\mathcal{V}}(A \to B) = 0$ for every predictive family $\mathcal{V}$. -/
theorem vInfo_eq_zero_of_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {V : Set (Option α → PMF β)} (hV : IsPredictiveFamily V)
    {A : Ω → α} {B : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] B) :
    predictiveInfo V A B P = 0 ∧ predictiveInfoReal V A B P = 0 :=
  ⟨predictiveInfo_eq_zero_of_indepFun hV hA hB hind,
    predictiveInfoReal_eq_zero_of_indepFun hV hA hB hind⟩

/-- Universal-family independence characterization: for the universal predictive family
$\Omega = \mathrm{Set.univ}$ on finite alphabets, $I_{\Omega}(A \to B) = 0 \iff A \perp_P B$. -/
theorem vInfo_univ_eq_zero_iff_indepFun
    {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {A : Ω → α} {B : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    (predictiveInfo (Set.univ : Set (Option α → PMF β)) A B P = 0 ↔ A ⟂ᵢ[P] B) ∧
    (predictiveInfoReal (Set.univ : Set (Option α → PMF β)) A B P = 0 ↔ A ⟂ᵢ[P] B) :=
  ⟨predictiveInfo_univ_eq_zero_iff_indepFun hA hB,
    predictiveInfoReal_univ_eq_zero_iff_indepFun hA hB⟩

/-- Counterexample to the unrestricted converse of independence vanishing: under
`constPredictiveFamily`, predictive information vanishes on strongly dependent Boolean variables. -/
theorem exists_counterexample_vInfo_indep_converse :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (A B : Bool × Bool → Bool) (V : Set (Option Bool → PMF Bool)),
      Measurable A ∧ Measurable B ∧ IsPredictiveFamily V ∧ V.Nonempty ∧
      marginalPredictiveEntropy V B P ≠ ∞ ∧
      predictiveInfo V A B P = 0 ∧ predictiveInfoReal V A B P = 0 ∧ ¬ A ⟂ᵢ[P] B := by
  obtain ⟨P, A, B, hP, hA, hB, hV, hne, hfin, hv0, hvr0, hni⟩ :=
    exists_constPredictiveFamily_predictiveInfo_zero_not_indepFun
  exact ⟨P, hP, A, B, constPredictiveFamily, hA, hB, hV, hne, hfin, hv0, hvr0, hni⟩

/-- For every predictive family $\mathcal{V}$, marginal predictive entropy is invariant under
restricting to `ignoreFstFamily V`. -/
theorem marginalPredictiveEntropy_ignoreFstFamily
    {Ω αC αI αA : Type*} [MeasurableSpace Ω]
    {V : Set (Option (αC × αI) → PMF αA)} (hV : IsPredictiveFamily V)
    (A : Ω → αA) (P : Measure Ω) :
    marginalPredictiveEntropy (ignoreFstFamily V) A P = marginalPredictiveEntropy V A P := by
  refine le_antisymm ?_ ?_
  · rw [marginalPredictiveEntropy_def V A P]
    refine le_iInf₂ fun f hf ↦ ?_
    let g₀ : Option αI → PMF αA := fun _ ↦ f none
    have hg₀ : g₀ ∈ ignoreFstFamily V := by
      rw [mem_ignoreFstFamily_iff]
      have hconst : liftSndPredictor g₀ = (fun _ : Option (αC × αI) ↦ f none) := by
        funext o
        cases o with
        | none => exact liftSndPredictor_none g₀
        | some p => exact liftSndPredictor_some g₀ p
      rw [hconst]
      exact hV.const_mem_of_mem hf none
    exact (marginalPredictiveEntropy_le_lintegral hg₀ A P).trans_eq rfl
  · rw [marginalPredictiveEntropy_def (ignoreFstFamily V) A P]
    refine le_iInf₂ fun g hg ↦ ?_
    exact (marginalPredictiveEntropy_le_lintegral
      ((mem_ignoreFstFamily_iff V g).1 hg) A P).trans_eq
      (by simp only [liftSndPredictor_none])

/-- Real-valued marginal predictive entropy is invariant under restricting a predictive family
$\mathcal{V}$ to `ignoreFstFamily V`. -/
theorem marginalPredictiveEntropyReal_ignoreFstFamily
    {Ω αC αI αA : Type*} [MeasurableSpace Ω]
    {V : Set (Option (αC × αI) → PMF αA)} (hV : IsPredictiveFamily V)
    (A : Ω → αA) (P : Measure Ω) :
    marginalPredictiveEntropyReal (ignoreFstFamily V) A P =
      marginalPredictiveEntropyReal V A P := by
  rw [marginalPredictiveEntropyReal_def, marginalPredictiveEntropyReal_def,
    marginalPredictiveEntropy_ignoreFstFamily hV]

/-- **Class features strictly improve predictive $\mathcal{V}$-information**: for any predictive
family $\mathcal{V}$, combining class-irrelevant features $Z_I$ with an invertible class encoding
$Z_C = \varphi(C)$ strictly improves predictive $\mathcal{V}$-information whenever
$I_{\mathcal{V}}(C \to A \mid Z_I) > 0$ and marginal predictive entropy is finite. -/
theorem class_features_improve_vInfo
    {Ω αI αC αZC αA : Type*} [MeasurableSpace Ω]
    {V : Set (Option (αC × αI) → PMF αA)} (hV : IsPredictiveFamily V)
    {Z_I : Ω → αI} {C : Ω → αC} {A : Ω → αA} (φ : αC ≃ αZC)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hmarg : marginalPredictiveEntropy V A P ≠ ∞)
    (hsyn : 0 < condPredictiveInfoReal V C A Z_I P) :
    let Z : Ω → αI × αZC := fun ω ↦ (Z_I ω, φ (C ω))
    let V_I : Set (Option αI → PMF αA) := ignoreFstFamily V
    let e : αI × αZC ≃ αC × αI :=
      (Equiv.prodCongr (Equiv.refl αI) φ.symm).trans (Equiv.prodComm αI αC)
    let V_Z : Set (Option (αI × αZC) → PMF αA) := comapEquivPredictiveFamily e V
    predictiveInfoReal V_I Z_I A P < predictiveInfoReal V_Z Z A P ∧
    predictiveInfo V_I Z_I A P < predictiveInfo V_Z Z A P := by
  intro Z V_I e V_Z
  have _ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have _ : Nonempty αC := ⟨C (Classical.arbitrary Ω)⟩
  have hVI_fam : IsPredictiveFamily V_I := hV.ignoreFstFamily
  have hVZ_fam : IsPredictiveFamily V_Z := hV.comapEquiv e
  have hmarg_I : marginalPredictiveEntropy V_I A P = marginalPredictiveEntropy V A P :=
    marginalPredictiveEntropy_ignoreFstFamily hV A P
  have hmarg_Z : marginalPredictiveEntropy V_Z A P = marginalPredictiveEntropy V A P :=
    marginalPredictiveEntropy_comapEquiv e V A P
  have heZ : e ∘ Z = fun ω ↦ (C ω, Z_I ω) := by
    funext ω; simp [e, Z]
  have hcond_Z : condPredictiveEntropy V_Z A Z P = condPredictiveEntropyGiven V A C Z_I P := by
    rw [condPredictiveEntropy_comapEquiv e V A Z P, heZ, condPredictiveEntropyGiven_def]
  have hcond_lt_real : condPredictiveEntropyReal V_Z A Z P <
      condPredictiveEntropyReal V_I A Z_I P := by
    rw [condPredictiveEntropyReal_def, hcond_Z, ← condPredictiveEntropyGivenReal_def]
    rw [condPredictiveInfoReal_def] at hsyn
    linarith
  have hreal_lt : predictiveInfoReal V_I Z_I A P < predictiveInfoReal V_Z Z A P := by
    rw [predictiveInfoReal_def, predictiveInfoReal_def, marginalPredictiveEntropyReal_def,
      marginalPredictiveEntropyReal_def, hmarg_I, hmarg_Z]
    linarith
  have henn_lt : predictiveInfo V_I Z_I A P < predictiveInfo V_Z Z A P := by
    have hmarg_I_ne : marginalPredictiveEntropy V_I A P ≠ ∞ := hmarg_I ▸ hmarg
    have hmarg_Z_ne : marginalPredictiveEntropy V_Z A P ≠ ∞ := hmarg_Z ▸ hmarg
    have hfin_I : predictiveInfo V_I Z_I A P ≠ ∞ := ne_top_of_le_ne_top hmarg_I_ne <| by
      rw [predictiveInfo_def]; exact tsub_le_self
    have hfin_Z : predictiveInfo V_Z Z A P ≠ ∞ := ne_top_of_le_ne_top hmarg_Z_ne <| by
      rw [predictiveInfo_def]; exact tsub_le_self
    rw [← ENNReal.toReal_lt_toReal hfin_I hfin_Z,
      toReal_predictiveInfo_eq hVI_fam Z_I A P hmarg_I_ne,
      toReal_predictiveInfo_eq hVZ_fam Z A P hmarg_Z_ne]
    exact hreal_lt
  exact ⟨hreal_lt, henn_lt⟩

/-- **Universal-family predictive information gain from class features**: over `Set.univ` on finite
alphabets, $I(C; A \mid Z_I) > 0$ implies $I_{\Omega}(Z_I \to A) < I_{\Omega}(Z \to A)$ for
$Z = (Z_I, \varphi(C))$. -/
theorem class_features_improve_vInfo_univ
    {Ω αI αC αZC αA : Type*} [MeasurableSpace Ω]
    [Fintype αI] [Fintype αC] [Fintype αA]
    [MeasurableSpace αI] [MeasurableSingletonClass αI]
    [MeasurableSpace αC] [MeasurableSingletonClass αC]
    [MeasurableSpace αA] [MeasurableSingletonClass αA]
    {Z_I : Ω → αI} {C : Ω → αC} {A : Ω → αA} (φ : αC ≃ αZC)
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hZI : AEMeasurable Z_I P) (hC : AEMeasurable C P) (hA : AEMeasurable A P)
    (hsyn : 0 < condMutualInfoRVReal C A Z_I P) :
    let Z : Ω → αI × αZC := fun ω ↦ (Z_I ω, φ (C ω))
    predictiveInfoReal (Set.univ : Set (Option αI → PMF αA)) Z_I A P <
      predictiveInfoReal (Set.univ : Set (Option (αI × αZC) → PMF αA)) Z A P ∧
    predictiveInfo (Set.univ : Set (Option αI → PMF αA)) Z_I A P <
      predictiveInfo (Set.univ : Set (Option (αI × αZC) → PMF αA)) Z A P := by
  intro Z
  have hmarg : marginalPredictiveEntropy (Set.univ : Set (Option (αC × αI) → PMF αA)) A P ≠ ∞ :=
    by rw [marginalPredictiveEntropy_univ_eq_shannonEntropyRVReal hA]; exact ENNReal.ofReal_ne_top
  have hsyn' : 0 < condPredictiveInfoReal
      (Set.univ : Set (Option (αC × αI) → PMF αA)) C A Z_I P := by
    rwa [condPredictiveInfoReal_univ_eq_condMutualInfoRVReal hC hA hZI]
  have himp := class_features_improve_vInfo (isPredictiveFamily_univ (α := αC × αI) (β := αA))
    φ hmarg hsyn'
  have he_univ : comapEquivPredictiveFamily
      ((Equiv.prodCongr (Equiv.refl αI) φ.symm).trans (Equiv.prodComm αI αC))
      (Set.univ : Set (Option (αC × αI) → PMF αA)) = Set.univ := by
    ext f; simp
  simpa [ignoreFstFamily_univ, he_univ] using himp

/-- Non-vacuity witness for `class_features_improve_vInfo_univ`: on independent uniform
$(C, A) \in \mathrm{Bool}^2$ with $Z_I = C \oplus A$ and $Z = (Z_I, C)$,
$I(C; A \mid Z_I) = \ln 2 > 0$ and $I_{\Omega}(Z_I \to A) = 0 < \ln 2 = I_{\Omega}(Z \to A)$. -/
theorem exists_bool_class_features_improve_vInfo :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (Z_I C A : Bool × Bool → Bool) (φ : Bool ≃ Bool),
      0 < condMutualInfoRVReal C A Z_I P ∧
      predictiveInfoReal (Set.univ : Set (Option Bool → PMF Bool)) Z_I A P <
        predictiveInfoReal (Set.univ : Set (Option (Bool × Bool) → PMF Bool))
          (fun ω ↦ (Z_I ω, φ (C ω))) A P := by
  let Z_I : Bool × Bool → Bool := fun ω ↦ bne ω.1 ω.2
  have hcmi : 0 < condMutualInfoRVReal Prod.fst Prod.snd Z_I unifBoolProd := by
    have h1 : condEntropyRVReal (Prod.snd : Bool × Bool → Bool) Z_I unifBoolProd = Real.log 2 := by
      let e : Bool × Bool ≃ᵐ Bool × Bool :=
        ⟨⟨fun u ↦ (u.2, bne u.1 u.2), fun v ↦ (bne v.1 v.2, v.1),
          fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl,
          fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl⟩,
          Measurable.of_discrete, Measurable.of_discrete⟩
      have hjoint : shannonEntropyRVReal (fun u : Bool × Bool ↦ (u.2, bne u.1 u.2))
          unifBoolProd = 2 * Real.log 2 := by
        change shannonEntropyRVReal (e ∘ id) unifBoolProd = _
        rw [shannonEntropyRVReal_comp_equiv e measurable_id.aemeasurable,
          shannonEntropyRVReal_id_unifBoolProd]
      linarith [shannonEntropyRVReal_prod_eq_right (U := Prod.snd) (V := Z_I) (P := unifBoolProd)
        measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable,
        shannonEntropyRVReal_bne_unifBoolProd]
    have h2 : condEntropyRVReal (Prod.snd : Bool × Bool → Bool)
        (fun ω : Bool × Bool ↦ (ω.1, Z_I ω)) unifBoolProd = 0 := by
      let dec : Bool × Bool → Bool := fun p ↦ bne p.1 p.2
      have hdet : (Prod.snd : Bool × Bool → Bool) = dec ∘ (fun ω : Bool × Bool ↦ (ω.1, Z_I ω)) :=
        by funext ⟨a, b⟩; cases a <;> cases b <;> rfl
      rw [hdet]
      exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable
    rw [condMutualInfoRVReal_comm measurable_fst.aemeasurable measurable_snd.aemeasurable
        Measurable.of_discrete.aemeasurable,
      condMutualInfoRVReal_eq_cond_sub measurable_snd.aemeasurable measurable_fst.aemeasurable
        Measurable.of_discrete.aemeasurable, h1, h2, sub_zero]
    exact Real.log_pos one_lt_two
  exact ⟨unifBoolProd, inferInstance, Z_I, Prod.fst, Prod.snd, Equiv.refl Bool, hcmi,
    (class_features_improve_vInfo_univ (Equiv.refl Bool) Measurable.of_discrete.aemeasurable
      measurable_fst.aemeasurable measurable_snd.aemeasurable hcmi).1⟩

end VInformationExtensions

end Papers.arxiv_2411_06508

end
