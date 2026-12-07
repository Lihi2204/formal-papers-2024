module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrishabh Patil, Kara Hoppe, Yonatan Mintz,
   "Applications of 0-1 Neural Networks in Prescription and Prediction", arXiv:2402.18851 (v1),
   https://arxiv.org/abs/2402.18851, DOI: https://doi.org/10.1007/s10729-025-09751-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Semicontinuity.BergeMaximum
public import Papers.arxiv_2402_18851.NetworkMIP
public import Papers.arxiv_2402_18851.UnitFeasibility

import Papers.arxiv_2402_18851.CausalPrescription
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric SOS1-MIP Unit Loss and Lower Semicontinuity (Proposition 4)

This module formalizes the parametric single-sample mixed-integer linear reformulation value
function and its lower semicontinuity theorem (Proposition 4, Section 3.3, `lines 416–419`, and
Appendix B.4) from Vrishabh Patil, Kara Hoppe, and Yonatan Mintz, *"Applications of 0-1 Neural
Networks in Prescription and Prediction"* (`arXiv:2402.18851v1`), under standard Lean axioms:

1. **Parametric MIP loss (`mipUnitLoss`, `forwardUnitLoss`) and stability**: proves lower
   boundedness (`bddBelow_mipUnitLoss_image`), witness upper bounds (`mipUnitLoss_le_of_feasible`),
   uniform magnitude bounds (`abs_mipUnitLoss_le`), and score-perturbation Lipschitz stability
   (`abs_mipUnitLoss_sub_le`).
2. **Proposition 4 (`prop_lsc_mipUnitLoss`) and counterexamples**: derives lower semicontinuity of
   `mipUnitLoss` on any feasible parameter-observation domain `Θ₀ ×ˢ Z₀` via Berge's
   `lowerSemicontinuousOn_correspondenceInf`, establishes exact equivalence with `forwardUnitLoss`
   away from threshold hyperplanes (`mipUnitLoss_eq_forwardUnitLoss_of_ne_zero`), proves
   counterexamples showing `forwardUnitLoss` fails lower semicontinuity even under Assumption 3
   and one-hot forward outputs (`exists_not_lowerSemicontinuousOn_forwardUnitLoss`), `mipUnitLoss`
   fails lower semicontinuity if score continuity on `Z₀` is omitted
   (`exists_not_lowerSemicontinuousOn_mipUnitLoss_of_discontinuous_score`), and `unitFeasibleSet`
   can be empty on unconstrained `paramBox` even at `ε = 0`
   (`exists_mem_paramBox_unitFeasibleSet_empty`, contra Appendix B.5, `line 823`).

## Main declarations

- `Papers.arxiv_2402_18851.mipUnitLoss`, `Papers.arxiv_2402_18851.forwardUnitLoss`,
  `Papers.arxiv_2402_18851.bddBelow_mipUnitLoss_image`,
  `Papers.arxiv_2402_18851.mipUnitLoss_le_of_feasible`,
  `Papers.arxiv_2402_18851.abs_mipUnitLoss_le`,
  `Papers.arxiv_2402_18851.abs_mipUnitLoss_sub_le`,
  `Papers.arxiv_2402_18851.prop_lsc_mipUnitLoss`,
  `Papers.arxiv_2402_18851.mipUnitLoss_eq_forwardUnitLoss_of_ne_zero`,
  `Papers.arxiv_2402_18851.exists_not_lowerSemicontinuousOn_forwardUnitLoss`,
  `Papers.arxiv_2402_18851.exists_not_lowerSemicontinuousOn_mipUnitLoss_of_discontinuous_score`,
  `Papers.arxiv_2402_18851.exists_mem_paramBox_unitFeasibleSet_empty`

## Source correspondence

- Section 3.3 (`lines 414–419`) and Appendix B.4 (`lines 791–820`):
  `mipUnitLoss`, `prop_lsc_mipUnitLoss`.

## Formalization Notes

- Section 3.3 (`lines 414–419`) and Appendix B.4–B.5 (`lines 791–823`): in `arXiv:2402.18851v1`,
  direct forward evaluation `forwardUnitLoss` ($\theta \mapsto -\sum_t \mathbb{1}\{s(X,\theta)=t\}
  \psi_t(Z)$) fails lower semicontinuity even under Assumption 3 with one-hot forward outputs
  (`exists_not_lowerSemicontinuousOn_forwardUnitLoss`), whereas its tolerance-0 MIP relaxation
  `mipUnitLoss` is lower semicontinuous. Moreover, Proposition 4 omits continuity of the score
  family $\psi$ (and $\hat{\psi}_n$) on $\mathcal{Z}$, which is implicitly invoked in Appendix B.4
  (`line 819`); without score continuity, `mipUnitLoss` fails joint lower semicontinuity even on a
  compact feasible singleton-parameter set
  (`exists_not_lowerSemicontinuousOn_mipUnitLoss_of_discontinuous_score`). Finally, with the
  simplex output constraint $\sum_{t \in \mathcal{T}} h_{t,L} = 1$, unconstrained `paramBox`
  includes parameters where `unitFeasibleSet` is empty even at $\varepsilon = 0$
  (`exists_mem_paramBox_unitFeasibleSet_empty`), so feasibility must be restricted
  (`feasibleParamBox`) when invoking Berge's theorem.
-/

public section

namespace Papers.arxiv_2402_18851

open Filter Topology

/-! ### Parametric MIP Loss, Proposition 4, and Counterexamples -/

section LossAndProp4

variable {F T : Type*} {K m : ℕ}

/-- Single-sample parametric SOS1-MIP prescription loss
$\varphi(\theta, z) = \inf_{v \in \mathrm{unitFeasibleSet}(A, M, \varepsilon, \theta, z_X)}
\bigl(-\sum_{t \in \mathcal{T}} h_{t,L}(v) \psi_t(z)\bigr)$. -/
noncomputable def mipUnitLoss [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ)
    (ψ : (F → ℝ) × T × ℝ → T → ℝ) (θ : NetworkParams F T K m) (z : (F → ℝ) × T × ℝ) : ℝ :=
  correspondenceInf (fun p ↦ unitFeasibleSet A M ε p.1 p.2.1)
    (fun p v ↦ - ∑ t : T, unitHOut v t * ψ p.2 t) (θ, z)

/-- Direct forward-evaluation loss $-\sum_{t \in \mathcal{T}} h_{t,L}(\theta, z_X) \psi_t(z)$
computed with discontinuous binary threshold activations. -/
noncomputable def forwardUnitLoss [Fintype F] [Fintype T] (θ : NetworkParams F T K m)
    (ψ : (F → ℝ) × T × ℝ → T → ℝ) (z : (F → ℝ) × T × ℝ) : ℝ :=
  - ∑ t : T, outputStepEval θ z.1 t * ψ z t

theorem mipUnitLoss_def [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ)
    (ψ : (F → ℝ) × T × ℝ → T → ℝ) (θ : NetworkParams F T K m) (z : (F → ℝ) × T × ℝ) :
    mipUnitLoss A M ε ψ θ z =
      correspondenceInf (fun p ↦ unitFeasibleSet A M ε p.1 p.2.1)
        (fun p v ↦ - ∑ t : T, unitHOut v t * ψ p.2 t) (θ, z) := by rfl

theorem forwardUnitLoss_def [Fintype F] [Fintype T] (θ : NetworkParams F T K m)
    (ψ : (F → ℝ) × T × ℝ → T → ℝ) (z : (F → ℝ) × T × ℝ) :
    forwardUnitLoss θ ψ z = - ∑ t : T, outputStepEval θ z.1 t * ψ z t := by rfl

private lemma abs_neg_sum_hOut_le [Fintype T] {hOut : T → ℝ}
    (hsos : Optimization.IsSos1 hOut) {g : T → ℝ} {B : ℝ} (hg : ∀ t, |g t| ≤ B) :
    |- ∑ t : T, hOut t * g t| ≤ B := by
  have hbin : ∀ t, 0 ≤ hOut t := fun t ↦ ((Optimization.isSos1_iff hOut).mp hsos).1 t |>.nonneg
  have hsum : ∑ t : T, hOut t = 1 := ((Optimization.isSos1_iff hOut).mp hsos).2
  calc |- ∑ t : T, hOut t * g t|
      = |∑ t : T, hOut t * g t| := abs_neg _
    _ ≤ ∑ t : T, |hOut t * g t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : T, hOut t * |g t| := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hbin t)]
    _ ≤ ∑ t : T, hOut t * B :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hg t) (hbin t)
    _ = B := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Lower boundedness of feasible objective values in `mipUnitLoss` whenever `∀ t, |ψ z t| ≤ B`. -/
theorem bddBelow_mipUnitLoss_image [Fintype F] [Fintype T] (A : Finset ℝ) (M ε : ℝ)
    (ψ : (F → ℝ) × T × ℝ → T → ℝ) (θ : NetworkParams F T K m) (z : (F → ℝ) × T × ℝ)
    {B : ℝ} (hB : ∀ t, |ψ z t| ≤ B) :
    BddBelow ((fun v ↦ - ∑ t : T, unitHOut v t * ψ z t) '' unitFeasibleSet A M ε θ z.1) := by
  refine ⟨-B, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  have hOutSos : Optimization.IsSos1 (unitHOut v) :=
    (mem_unitFeasibleSet_iff.mp hv).isSos1_unitHOut
  exact (abs_le.mp (abs_neg_sum_hOut_le hOutSos hB)).1

/-- Any feasible witness `v ∈ unitFeasibleSet A M ε θ z.1` upper bounds `mipUnitLoss A M ε ψ θ z`
whenever scores `ψ z t` are uniformly bounded. -/
theorem mipUnitLoss_le_of_feasible [Fintype F] [Fintype T] {A : Finset ℝ} {M ε : ℝ}
    {ψ : (F → ℝ) × T × ℝ → T → ℝ} {θ : NetworkParams F T K m} {z : (F → ℝ) × T × ℝ}
    {v : MIPUnitWitness F T K m A} (hv : v ∈ unitFeasibleSet A M ε θ z.1) :
    mipUnitLoss A M ε ψ θ z ≤ - ∑ t : T, unitHOut v t * ψ z t := by
  have hB : ∀ t, |ψ z t| ≤ ∑ t' : T, |ψ z t'| := fun t ↦
    Finset.single_le_sum (f := fun t' ↦ |ψ z t'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
  exact csInf_le (bddBelow_mipUnitLoss_image A M ε ψ θ z hB) (Set.mem_image_of_mem _ hv)

/-- Magnitude bound `|mipUnitLoss A M ε ψ θ z| ≤ B` whenever `unitFeasibleSet A M ε θ z.1` is
nonempty and `∀ t, |ψ z t| ≤ B`. -/
theorem abs_mipUnitLoss_le [Fintype F] [Fintype T] {A : Finset ℝ} {M ε : ℝ}
    {ψ : (F → ℝ) × T × ℝ → T → ℝ} {θ : NetworkParams F T K m} {z : (F → ℝ) × T × ℝ}
    (hne : (unitFeasibleSet A M ε θ z.1).Nonempty) {B : ℝ} (hB : ∀ t, |ψ z t| ≤ B) :
    |mipUnitLoss A M ε ψ θ z| ≤ B := by
  rw [mipUnitLoss_def, correspondenceInf_def]
  have hlo : -B ≤ sInf ((fun v ↦ - ∑ t : T, unitHOut v t * ψ z t) ''
      unitFeasibleSet A M ε θ z.1) := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (abs_le.mp (abs_neg_sum_hOut_le
      (mem_unitFeasibleSet_iff.mp hv).isSos1_unitHOut hB)).1
  have hhi : sInf ((fun v ↦ - ∑ t : T, unitHOut v t * ψ z t) ''
      unitFeasibleSet A M ε θ z.1) ≤ B := by
    rcases hne with ⟨v, hv⟩
    exact (csInf_le (bddBelow_mipUnitLoss_image A M ε ψ θ z hB)
      (Set.mem_image_of_mem _ hv)).trans
      (abs_le.mp (abs_neg_sum_hOut_le (mem_unitFeasibleSet_iff.mp hv).isSos1_unitHOut hB)).2
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Stability of `mipUnitLoss` under score perturbations: on any feasible `(θ, z)`,
`|mipUnitLoss A M ε ψ₁ θ z - mipUnitLoss A M ε ψ₂ θ z| ≤ c` whenever `∀ t, |ψ₁ z t - ψ₂ z t| ≤ c`.
-/
theorem abs_mipUnitLoss_sub_le [Fintype F] [Fintype T] {A : Finset ℝ} {M ε : ℝ}
    {ψ₁ ψ₂ : (F → ℝ) × T × ℝ → T → ℝ} {θ : NetworkParams F T K m} {z : (F → ℝ) × T × ℝ}
    (hne : (unitFeasibleSet A M ε θ z.1).Nonempty) {c : ℝ}
    (hc : ∀ t, |ψ₁ z t - ψ₂ z t| ≤ c) :
    |mipUnitLoss A M ε ψ₁ θ z - mipUnitLoss A M ε ψ₂ θ z| ≤ c := by
  have hc0 : 0 ≤ c := by
    by_cases hT : Nonempty T
    · obtain ⟨t⟩ := hT; exact (abs_nonneg _).trans (hc t)
    · have : IsEmpty T := not_nonempty_iff.mp hT
      rcases hne with ⟨v, hv⟩
      have h1 : (1 : ℝ) = 0 := by
        simpa using ((Optimization.isSos1_iff (unitHOut v)).mp
          (mem_unitFeasibleSet_iff.mp hv).isSos1_unitHOut).2.symm
      exact (one_ne_zero h1).elim
  have hdiff_obj : ∀ v ∈ unitFeasibleSet A M ε θ z.1,
      |(- ∑ t : T, unitHOut v t * ψ₁ z t) - (- ∑ t : T, unitHOut v t * ψ₂ z t)| ≤ c := by
    intro v hv
    have heq : (- ∑ t : T, unitHOut v t * ψ₁ z t) - (- ∑ t : T, unitHOut v t * ψ₂ z t) =
        - ∑ t : T, unitHOut v t * (ψ₁ z t - ψ₂ z t) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [heq]
    exact abs_neg_sum_hOut_le (mem_unitFeasibleSet_iff.mp hv).isSos1_unitHOut hc
  have hle1 : mipUnitLoss A M ε ψ₁ θ z ≤ mipUnitLoss A M ε ψ₂ θ z + c := by
    have hs : mipUnitLoss A M ε ψ₁ θ z - c ≤ mipUnitLoss A M ε ψ₂ θ z := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv1 := mipUnitLoss_le_of_feasible (ψ := ψ₁) hv
      have hd := (abs_le.mp (hdiff_obj v hv)).2
      linarith
    linarith
  have hle2 : mipUnitLoss A M ε ψ₂ θ z ≤ mipUnitLoss A M ε ψ₁ θ z + c := by
    have hs : mipUnitLoss A M ε ψ₂ θ z - c ≤ mipUnitLoss A M ε ψ₁ θ z := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      have hv2 := mipUnitLoss_le_of_feasible (ψ := ψ₂) hv
      have hd := (abs_le.mp (hdiff_obj v hv)).1
      linarith
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma continuousOn_finsetSum' {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (f : α → X → ℝ) (S : Set X) (hf : ∀ a ∈ s, ContinuousOn (f a) S) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, f a x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Proposition 4**: for any `0 ≤ M`, any parameter-observation set
`Θ₀ ×ˢ Z₀` on which `unitFeasibleSet A M ε θ z.1` is nonempty, and any score family `ψ` continuous
on `Z₀`, the parametric SOS1-MIP value function `(θ, z) ↦ mipUnitLoss A M ε ψ θ z` is lower
semicontinuous on `Θ₀ ×ˢ Z₀`. -/
theorem prop_lsc_mipUnitLoss [Fintype F] [Fintype T] [TopologicalSpace T] {A : Finset ℝ}
    {M ε : ℝ} (hM : 0 ≤ M)
    {Θ₀ : Set (NetworkParams F T K m)} {Z₀ : Set ((F → ℝ) × T × ℝ)}
    {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hψ : ∀ t : T, ContinuousOn (fun z ↦ ψ z t) Z₀)
    (hne : ∀ θ ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M ε θ z.1).Nonempty) :
    LowerSemicontinuousOn (fun p ↦ mipUnitLoss A M ε ψ p.1 p.2) (Θ₀ ×ˢ Z₀) := by
  let Γ : NetworkParams F T K m × ((F → ℝ) × T × ℝ) → Set (MIPUnitWitness F T K m A) :=
    fun p ↦ unitFeasibleSet A M ε p.1 p.2.1
  let obj : NetworkParams F T K m × ((F → ℝ) × T × ℝ) → MIPUnitWitness F T K m A → ℝ :=
    fun p v ↦ - ∑ t : T, unitHOut v t * ψ p.2 t
  have hclosed_graph : IsClosed {q : (Θ₀ ×ˢ Z₀) × unitWitnessBox (F := F) (T := T) (K := K)
      (m := m) A M | (q.2 : MIPUnitWitness F T K m A) ∈ Γ (q.1 : _)} := by
    let proj : (Θ₀ ×ˢ Z₀) × unitWitnessBox (F := F) (T := T) (K := K) (m := m) A M →
        (NetworkParams F T K m × (F → ℝ)) × MIPUnitWitness F T K m A :=
      fun q ↦ ((q.1.1.1, q.1.1.2.1), q.2.1)
    have hproj1 : Continuous (fun q : (Θ₀ ×ˢ Z₀) × unitWitnessBox (F := F) (T := T) (K := K)
        (m := m) A M ↦ (q.1.1.1, q.1.1.2.1)) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_fst.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
    have hproj_cont : Continuous proj :=
      hproj1.prodMk (continuous_subtype_val.comp continuous_snd)
    have hset : {q : (Θ₀ ×ˢ Z₀) × unitWitnessBox (F := F) (T := T) (K := K) (m := m) A M |
          (q.2 : MIPUnitWitness F T K m A) ∈ Γ (q.1 : _)} =
        proj ⁻¹' {q : (NetworkParams F T K m × (F → ℝ)) × MIPUnitWitness F T K m A |
          IsUnitFeasible A M ε q.1.1 q.1.2 q.2} := by
      ext q
      simp [Γ, proj]
    rw [hset]
    exact (isClosed_isUnitFeasible_prod A M ε).preimage hproj_cont
  have hTu : UpperHemicontinuousOn Γ (Θ₀ ×ˢ Z₀) :=
    upperHemicontinuousOn_of_isCompact_of_isClosed_graph (isCompact_unitWitnessBox A M)
      (fun _ _ _ hv ↦ (mem_unitFeasibleSet_iff.mp hv).mem_unitWitnessBox hM) hclosed_graph
  have hobj_cont : ContinuousOn (Function.uncurry obj)
      ((Θ₀ ×ˢ Z₀) ×ˢ unitWitnessBox (F := F) (T := T) (K := K) (m := m) A M) := by
    refine ContinuousOn.neg (continuousOn_finsetSum' Finset.univ _ _ fun t _ ↦ ?_)
    have h1 : ContinuousOn
        (fun q : (NetworkParams F T K m × ((F → ℝ) × T × ℝ)) × MIPUnitWitness F T K m A ↦
          unitHOut q.2 t)
        ((Θ₀ ×ˢ Z₀) ×ˢ unitWitnessBox (F := F) (T := T) (K := K) (m := m) A M) :=
      ((continuous_unitHOut_apply t).comp continuous_snd).continuousOn
    have h2 : ContinuousOn
        (fun q : (NetworkParams F T K m × ((F → ℝ) × T × ℝ)) × MIPUnitWitness F T K m A ↦
          ψ q.1.2 t)
        ((Θ₀ ×ˢ Z₀) ×ˢ unitWitnessBox (F := F) (T := T) (K := K) (m := m) A M) :=
      (hψ t).comp (continuous_snd.comp continuous_fst).continuousOn fun q hq ↦ hq.1.2
    exact h1.mul h2
  exact lowerSemicontinuousOn_correspondenceInf (T := Γ) (f := obj) hTu
    (fun p _ ↦ isCompact_unitFeasibleSet hM p.1 p.2.1)
    (fun p hp ↦ hne p.1 hp.1 p.2 hp.2)
    (fun _ _ _ hv ↦ (mem_unitFeasibleSet_iff.mp hv).mem_unitWitnessBox hM)
    hobj_cont.lowerSemicontinuousOn

/-- Away from threshold hyperplanes (`pre ≠ 0`), when `0 ≤ M`, `0 ≤ ε`, input products and
weights are bounded by `M`, `HasFiniteInputAlphabet A θ`, and `Optimization.IsSos1
(outputStepEval θ z.1)` holds, `mipUnitLoss` agrees identically with `forwardUnitLoss`. -/
theorem mipUnitLoss_eq_forwardUnitLoss_of_ne_zero [Fintype F] [Fintype T]
    {A : Finset ℝ} {M ε : ℝ} (hε : 0 ≤ ε)
    {θ : NetworkParams F T K m} {z : (F → ℝ) × T × ℝ}
    {ψ : (F → ℝ) × T × ℝ → T → ℝ}
    (hwA : HasFiniteInputAlphabet A θ) (hBound : ∀ d : F, ∀ a ∈ A, |a * z.1 d| ≤ M)
    (hwH : ∀ ℓ k k', |hiddenWeights θ ℓ k k'| ≤ M)
    (hwOut : ∀ t k', |outputWeights θ t k'| ≤ M)
    (hb0 : ∀ k, |inputPreactivation θ z.1 k| ≤ M)
    (hbH : ∀ ℓ k, |hiddenPreactivation θ z.1 ℓ k| ≤ M)
    (hbOut : ∀ t, |outputPreactivation θ z.1 t| ≤ M)
    (hz0 : ∀ k, inputPreactivation θ z.1 k ≠ 0)
    (hzH : ∀ ℓ k, hiddenPreactivation θ z.1 ℓ k ≠ 0)
    (hzOut : ∀ t, outputPreactivation θ z.1 t ≠ 0)
    (hsosOut : Optimization.IsSos1 (outputStepEval θ z.1))
    (hSep : ε = 0 ∨
      ((∀ k, inputPreactivation θ z.1 k < 0 ∨ ε ≤ inputPreactivation θ z.1 k) ∧
      (∀ ℓ k, hiddenPreactivation θ z.1 ℓ k < 0 ∨ ε ≤ hiddenPreactivation θ z.1 ℓ k) ∧
      (∀ t, outputPreactivation θ z.1 t < 0 ∨ ε ≤ outputPreactivation θ z.1 t))) :
    mipUnitLoss A M ε ψ θ z = forwardUnitLoss θ ψ z := by
  classical
  have hStepNe : ∀ (a h : ℝ), a ≠ 0 → Optimization.IsBinary h → IsStepMIP M ε a h →
      h = NeuralNetwork.heaviside a := by
    intro a h ha0 hbin hstep
    rw [isStepMIP_iff] at hstep
    rcases hstep with ⟨hle, hge⟩
    by_cases ha : 0 ≤ a
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      rcases hbin with rfl | rfl
      · linarith
      · exact (NeuralNetwork.heaviside_of_nonneg ha).symm
    · have haneg : a < 0 := not_le.mp ha
      rcases hbin with rfl | rfl
      · exact (NeuralNetwork.heaviside_of_neg haneg).symm
      · linarith
  have h_uniq : ∀ v : MIPUnitWitness F T K m A, IsUnitFeasible A M ε θ z.1 v →
      unitHOut v = outputStepEval θ z.1 := by
    intro v hv_feas
    rcases (isUnitFeasible_iff _ _ _ _ _ _).mp hv_feas with
      ⟨hIn, hhSBin, hhSStep, hzHBilin, hOutSos, hOutStep, hzOutBilin⟩
    rcases (isInputLayerSOS1_iff _ _ _ _ _ _ _ _ _).mp hIn with
      ⟨hh0Bin, hh0Step, hz0Bilin, hNuSos, hz0Sum, hNuW⟩
    have hhBinAll : ∀ (ℓ : Fin (m + 1)) (k' : Fin K), Optimization.IsBinary (unitHHid v ℓ k') :=
      fun ℓ k' ↦ Fin.cases (hh0Bin k') (fun ℓ' ↦ hhSBin ℓ' k') ℓ
    have hz0Eq : ∀ d k, unitZ0 v d k = inputWeights θ k d * z.1 d := fun d k ↦ by
      rw [← hz0Sum d k, ← hNuW d k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hbin := ((Optimization.isSos1_iff (unitNu v d k)).mp (hNuSos d k)).1 a
      rw [(isBilinearMIP_iff_eq_mul (hBound d a.1 a.2) hbin).mp (hz0Bilin d k a)]
      ring
    have hhEq : ∀ (ℓ : Fin (m + 1)) (k : Fin K), unitHHid v ℓ k = hiddenEval θ z.1 ℓ k := by
      intro ⟨j, hj⟩ k
      induction j generalizing k with
      | zero =>
        change unitHHid v 0 k = hiddenEval θ z.1 0 k
        rw [hiddenEval_zero]
        have hpre : (∑ d : F, unitZ0 v d k) + inputBias θ k = inputPreactivation θ z.1 k := by
          rw [inputPreactivation_def]; congr 1; exact Finset.sum_congr rfl fun d _ ↦ hz0Eq d k
        exact hStepNe _ _ (hz0 k) (hh0Bin k) (hpre ▸ hh0Step k)
      | succ j ih =>
        have hjm : j < m := Nat.lt_of_succ_lt_succ hj
        let ℓ : Fin m := ⟨j, hjm⟩
        have hzH_eq : ∀ k', unitZH v ℓ k k' =
            hiddenWeights θ ℓ k k' * hiddenEval θ z.1 ℓ.castSucc k' := fun k' ↦ by
          have ih' : unitHHid v ℓ.castSucc k' = hiddenEval θ z.1 ℓ.castSucc k' :=
            ih (Nat.lt_trans hjm (Nat.lt_succ_self m)) k'
          rw [(isBilinearMIP_iff_eq_mul (hwH ℓ k k')
            (hhBinAll ℓ.castSucc k')).mp (hzHBilin ℓ k k'), ih']
        have hpre : (∑ k' : Fin K, unitZH v ℓ k k') + hiddenBias θ ℓ k =
            hiddenPreactivation θ z.1 ℓ k := by
          rw [hiddenPreactivation_def]
          congr 1
          exact Finset.sum_congr rfl fun k' _ ↦ hzH_eq k'
        change unitHHid v ℓ.succ k = hiddenEval θ z.1 ℓ.succ k
        rw [hiddenEval_succ]
        exact hStepNe _ _ (hzH ℓ k) (hhSBin ℓ k) (hpre ▸ hhSStep ℓ k)
    ext t
    have hzOutEq : ∀ k', unitZOut v t k' =
        outputWeights θ t k' * hiddenEval θ z.1 ⟨m, Nat.lt_succ_self m⟩ k' := fun k' ↦ by
      rw [(isBilinearMIP_iff_eq_mul (hwOut t k')
        (hhBinAll ⟨m, Nat.lt_succ_self m⟩ k')).mp (hzOutBilin t k'),
        hhEq ⟨m, Nat.lt_succ_self m⟩ k']
    have hpre : (∑ k' : Fin K, unitZOut v t k') + outputBias θ t =
        outputPreactivation θ z.1 t := by
      rw [outputPreactivation_def]; congr 1; exact Finset.sum_congr rfl fun k' _ ↦ hzOutEq k'
    have hOutBin : Optimization.IsBinary (unitHOut v t) :=
      ((Optimization.isSos1_iff (unitHOut v)).mp hOutSos).1 t
    rw [outputStepEval_apply]
    exact hStepNe _ _ (hzOut t) hOutBin (hpre ▸ hOutStep t)
  have hne : (unitFeasibleSet A M ε θ z.1).Nonempty := by
    have hOutBin : ∀ t, Optimization.IsBinary (outputStepEval θ z.1 t) :=
      ((Optimization.isSos1_iff (outputStepEval θ z.1)).mp hsosOut).1
    have hOutSum : ∑ t : T, outputStepEval θ z.1 t = 1 :=
      ((Optimization.isSos1_iff (outputStepEval θ z.1)).mp hsosOut).2
    have ht₀_ex : ∃ t₀ : T, outputStepEval θ z.1 t₀ = 1 := by
      by_contra! hnone
      have h0 : ∀ t, outputStepEval θ z.1 t = 0 := fun t ↦ (hOutBin t).resolve_right (hnone t)
      have hsum0 : ∑ t : T, outputStepEval θ z.1 t = 0 := Finset.sum_eq_zero fun t _ ↦ h0 t
      linarith
    obtain ⟨t₀, ht₀1⟩ := ht₀_ex
    have ht₀_ge0 : 0 ≤ outputPreactivation θ z.1 t₀ := by
      by_contra hlt
      have hneg := not_le.mp hlt
      have h0 : outputStepEval θ z.1 t₀ = 0 := by
        rw [outputStepEval_apply, NeuralNetwork.heaviside_of_neg hneg]
      linarith
    have hOther_le0 : ∀ t ≠ t₀, outputPreactivation θ z.1 t ≤ 0 := by
      intro t ht
      have h0 : outputStepEval θ z.1 t = 0 := by
        by_contra hne0
        have ht1 : outputStepEval θ z.1 t = 1 := (hOutBin t).resolve_left hne0
        have hle : outputStepEval θ z.1 t₀ + outputStepEval θ z.1 t ≤
            ∑ s : T, outputStepEval θ z.1 s :=
          Finset.add_le_sum (fun _ _ ↦ (hOutBin _).nonneg) (Finset.mem_univ t₀)
            (Finset.mem_univ t) ht.symm
        linarith
      by_contra hlt
      have hpos := not_le.mp hlt
      have h1 : outputStepEval θ z.1 t = 1 := by
        rw [outputStepEval_apply, NeuralNetwork.heaviside_of_nonneg hpos.le]
      linarith
    rcases hSep with rfl | ⟨hs0, hsH, hsOut⟩
    · exact exists_isUnitFeasible_zero_eps hwA hBound hwH hwOut hb0 hbH hbOut t₀ ht₀_ge0 hOther_le0
    · by_cases hε0 : ε = 0
      · subst hε0
        exact exists_isUnitFeasible_zero_eps hwA hBound hwH hwOut hb0 hbH hbOut t₀
          ht₀_ge0 hOther_le0
      · have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
        have ht₀_eps : ε ≤ outputPreactivation θ z.1 t₀ := by
          rcases hsOut t₀ with hlt | hge
          · linarith
          · exact hge
        exact exists_isUnitFeasible_pos hε_pos hwA hBound hwH hwOut
          (fun k ↦ ⟨hb0 k, hs0 k⟩) (fun ℓ k ↦ ⟨hbH ℓ k, hsH ℓ k⟩)
          hbOut t₀ ht₀_eps hOther_le0
  have himg : ((fun v ↦ - ∑ t : T, unitHOut v t * ψ z t) '' unitFeasibleSet A M ε θ z.1) =
      {forwardUnitLoss θ ψ z} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff, forwardUnitLoss_def]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [h_uniq v (mem_unitFeasibleSet_iff.mp hv)]
    · rintro rfl
      rcases hne with ⟨v, hv⟩
      exact ⟨v, hv, by rw [h_uniq v (mem_unitFeasibleSet_iff.mp hv)]⟩
  rw [mipUnitLoss_def, correspondenceInf_def, himg, csInf_singleton]

/-- Counterexample demonstrating that direct forward evaluation `forwardUnitLoss` fails lower
semicontinuity even under Assumption 3 (`HasFiniteInputAlphabet {0}`), bounded parameters in
`paramBox`, and strictly one-hot forward outputs `Optimization.IsSos1 (outputStepEval θ x)` at
every parameter, whereas `mipUnitLoss` at `ε = 0` is lower semicontinuous. -/
theorem exists_not_lowerSemicontinuousOn_forwardUnitLoss :
    let A : Finset ℝ := {0}
    let M : ℝ := 2
    let Θ₀ : Set (NetworkParams (Fin 1) Bool 1 0) :=
      {θ ∈ paramBox A (-1) 1 (-1) 1 |
        outputWeights θ true 0 = 1 ∧ outputBias θ true = -(1 / 2) ∧
        outputWeights θ false 0 = -1 ∧ outputBias θ false = 1 / 2}
    let z : (Fin 1 → ℝ) × Bool × ℝ := (fun _ ↦ 0, true, 0)
    let ψ : (Fin 1 → ℝ) × Bool × ℝ → Bool → ℝ := fun _ t ↦ if t then 0 else 1
    (∀ θ ∈ Θ₀, (unitFeasibleSet A M 0 θ z.1).Nonempty ∧
      Optimization.IsSos1 (outputStepEval θ z.1)) ∧
    LowerSemicontinuousOn (fun θ ↦ mipUnitLoss A M 0 ψ θ z) Θ₀ ∧
    ¬ LowerSemicontinuousOn (fun θ ↦ forwardUnitLoss θ ψ z) Θ₀ := by
  intro A M Θ₀ z ψ
  have hθ_feas : ∀ θ ∈ Θ₀, (unitFeasibleSet A M 0 θ z.1).Nonempty ∧
      Optimization.IsSos1 (outputStepEval θ z.1) := by
    rintro θ ⟨hBox, hwT, hbT, hwF, hbF⟩
    have hwA : HasFiniteInputAlphabet A θ := hasFiniteInputAlphabet_of_mem_paramBox hBox
    have hBound : ∀ d : Fin 1, ∀ a ∈ A, |a * z.1 d| ≤ M := by
      intro _ a ha; simp only [A, Finset.mem_singleton] at ha; subst ha; norm_num [M]
    have hb0 : ∀ k, |inputPreactivation θ z.1 k| ≤ M := by
      intro k
      have hw0 : inputWeights θ k 0 = 0 := by simpa [A] using (mem_paramBox_iff.mp hBox).1 k 0
      have hb0_bd : inputBias θ k ∈ Set.Icc (-1 : ℝ) 1 := (mem_paramBox_iff.mp hBox).2.1 k
      rw [inputPreactivation_def, Fin.sum_univ_one, hw0, zero_mul, zero_add]
      exact abs_le.mpr ⟨by linarith [hb0_bd.1], by linarith [hb0_bd.2]⟩
    have hOut_abs : ∀ t, |outputPreactivation θ z.1 t| ≤ M := by
      intro t
      have hbin := isBinary_hiddenEval θ z.1 ⟨0, Nat.lt_succ_self 0⟩ 0
      rw [outputPreactivation_def, Fin.sum_univ_one]
      cases t <;> [rw [hwF, hbF]; rw [hwT, hbT]] <;>
        rcases hbin with h0 | h1 <;> [rw [h0]; rw [h1]; rw [h0]; rw [h1]] <;> norm_num [M]
    have hsos : Optimization.IsSos1 (outputStepEval θ z.1) := by
      have hbin := isBinary_hiddenEval θ z.1 ⟨0, Nat.lt_succ_self 0⟩ 0
      rcases hbin with h0 | h1
      · have hF1 : outputStepEval θ z.1 false = 1 := by
          rw [outputStepEval_apply, outputPreactivation_def, Fin.sum_univ_one, hwF, hbF, h0]
          norm_num
        have hT0 : outputStepEval θ z.1 true = 0 := by
          rw [outputStepEval_apply, outputPreactivation_def, Fin.sum_univ_one, hwT, hbT, h0]
          norm_num
        rw [Optimization.isSos1_iff]
        refine ⟨fun _ ↦ isBinary_outputStepEval _ _ _, ?_⟩
        rw [Fintype.sum_bool, hF1, hT0]; norm_num
      · have hF0 : outputStepEval θ z.1 false = 0 := by
          rw [outputStepEval_apply, outputPreactivation_def, Fin.sum_univ_one, hwF, hbF, h1]
          norm_num
        have hT1 : outputStepEval θ z.1 true = 1 := by
          rw [outputStepEval_apply, outputPreactivation_def, Fin.sum_univ_one, hwT, hbT, h1]
          norm_num
        rw [Optimization.isSos1_iff]
        refine ⟨fun _ ↦ isBinary_outputStepEval _ _ _, ?_⟩
        rw [Fintype.sum_bool, hF0, hT1]; norm_num
    refine ⟨?_, hsos⟩
    have hbin := isBinary_hiddenEval θ z.1 ⟨0, Nat.lt_succ_self 0⟩ 0
    have hwOut_bd : ∀ t k', |outputWeights θ t k'| ≤ M := fun t k' ↦ by
      have hk := Fin.eq_zero k'; subst hk
      cases t <;> [rw [hwF]; rw [hwT]] <;> norm_num [M]
    rcases hbin with h0 | h1
    · refine exists_isUnitFeasible_zero_eps hwA hBound (fun ℓ ↦ ℓ.elim0) hwOut_bd hb0
        (fun ℓ ↦ ℓ.elim0) hOut_abs false ?_ ?_
      · rw [outputPreactivation_def, Fin.sum_univ_one, hwF, hbF, h0]; norm_num
      · intro t ht; cases t; · exact (ht rfl).elim
        rw [outputPreactivation_def, Fin.sum_univ_one, hwT, hbT, h0]; norm_num
    · refine exists_isUnitFeasible_zero_eps hwA hBound (fun ℓ ↦ ℓ.elim0) hwOut_bd hb0
        (fun ℓ ↦ ℓ.elim0) hOut_abs true ?_ ?_
      · rw [outputPreactivation_def, Fin.sum_univ_one, hwT, hbT, h1]; norm_num
      · intro t ht; cases t; swap; · exact (ht rfl).elim
        rw [outputPreactivation_def, Fin.sum_univ_one, hwF, hbF, h1]; norm_num
  have hlsc_mip : LowerSemicontinuousOn (fun θ ↦ mipUnitLoss A M 0 ψ θ z) Θ₀ := by
    have h2 : LowerSemicontinuousOn
        (fun p : NetworkParams (Fin 1) Bool 1 0 × ((Fin 1 → ℝ) × Bool × ℝ) ↦
          mipUnitLoss A M 0 ψ p.1 p.2)
        (Θ₀ ×ˢ ({z} : Set ((Fin 1 → ℝ) × Bool × ℝ))) :=
      prop_lsc_mipUnitLoss (by norm_num [M]) (fun _ ↦ continuousOn_const)
        fun θ hθ z' hz' ↦ by rw [Set.mem_singleton_iff.mp hz']; exact (hθ_feas θ hθ).1
    exact h2.comp (Continuous.prodMk_left z).continuousOn fun θ hθ ↦ ⟨hθ, Set.mem_singleton z⟩
  refine ⟨hθ_feas, hlsc_mip, fun hlsc_fwd ↦ ?_⟩
  let θStar : NetworkParams (Fin 1) Bool 1 0 :=
    mkNetworkParams (fun _ _ ↦ 0) (fun _ ↦ 0) Fin.elim0 Fin.elim0
      (fun t _ ↦ if t then 1 else -1) (fun t ↦ if t then -(1 / 2) else 1 / 2)
  have hθStar_mem : θStar ∈ Θ₀ := by
    refine ⟨?_, by simp [θStar], by simp [θStar], by simp [θStar], by simp [θStar]⟩
    rw [mem_paramBox_iff]
    refine ⟨fun _ _ ↦ by simp [A, θStar], fun _ ↦ by norm_num [θStar], fun ℓ ↦ ℓ.elim0,
      fun ℓ ↦ ℓ.elim0, fun t _ ↦ by cases t <;> norm_num [θStar],
      fun t ↦ by cases t <;> norm_num [θStar]⟩
  have hStar_val : forwardUnitLoss θStar ψ z = 0 := by
    rw [forwardUnitLoss_def, Fintype.sum_bool]
    have hh0 : hiddenEval θStar z.1 0 0 = 1 := by
      rw [hiddenEval_zero, inputPreactivation_def, Fin.sum_univ_one]
      simp [θStar]
    have hT : outputStepEval θStar z.1 true = 1 := by
      rw [outputStepEval_apply, outputPreactivation_def, Fin.sum_univ_one]
      have hh0' : hiddenEval θStar z.1 ⟨0, Nat.lt_succ_self 0⟩ 0 = 1 := hh0
      rw [hh0']; simp [θStar]; norm_num
    have hF : outputStepEval θStar z.1 false = 0 := by
      rw [outputStepEval_apply, outputPreactivation_def, Fin.sum_univ_one]
      have hh0' : hiddenEval θStar z.1 ⟨0, Nat.lt_succ_self 0⟩ 0 = 1 := hh0
      rw [hh0']; simp [θStar]; norm_num
    rw [hT, hF]
    simp [ψ]
  let θSeq : ℕ → NetworkParams (Fin 1) Bool 1 0 := fun k ↦
    mkNetworkParams (fun _ _ ↦ 0) (fun _ ↦ -1 / ((k : ℝ) + 1)) Fin.elim0 Fin.elim0
      (fun t _ ↦ if t then 1 else -1) (fun t ↦ if t then -(1 / 2) else 1 / 2)
  have hSeq_mem : ∀ k, θSeq k ∈ Θ₀ := fun k ↦ by
    refine ⟨?_, by simp [θSeq], by simp [θSeq], by simp [θSeq], by simp [θSeq]⟩
    rw [mem_paramBox_iff]
    have h1 : (-1 : ℝ) ≤ -1 / ((k : ℝ) + 1) := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : -1 / ((k : ℝ) + 1) ≤ (0 : ℝ) := by
      rw [neg_div, neg_nonpos]; positivity
    refine ⟨fun _ _ ↦ by simp [A, θSeq],
      fun _ ↦ by simp only [θSeq, inputBias_mkNetworkParams]; exact ⟨h1, by linarith⟩,
      fun ℓ ↦ ℓ.elim0, fun ℓ ↦ ℓ.elim0, fun t _ ↦ by cases t <;> norm_num [θSeq],
      fun t ↦ by cases t <;> norm_num [θSeq]⟩
  have hSeq_val : ∀ k, forwardUnitLoss (θSeq k) ψ z = -1 := fun k ↦ by
    rw [forwardUnitLoss_def, Fintype.sum_bool]
    have hk_neg : inputPreactivation (θSeq k) z.1 0 < 0 := by
      rw [inputPreactivation_def, Fin.sum_univ_one]
      simp only [θSeq, inputWeights_mkNetworkParams, inputBias_mkNetworkParams, zero_mul, zero_add]
      rw [neg_div, neg_lt_zero]
      positivity
    have hh0 : hiddenEval (θSeq k) z.1 ⟨0, Nat.lt_succ_self 0⟩ 0 = 0 := by
      change hiddenEval (θSeq k) z.1 0 0 = 0
      rw [hiddenEval_zero, NeuralNetwork.heaviside_of_neg hk_neg]
    have hT : outputStepEval (θSeq k) z.1 true = 0 := by
      rw [outputStepEval_apply, outputPreactivation_def, Fin.sum_univ_one, hh0]
      simp [θSeq]
    have hF : outputStepEval (θSeq k) z.1 false = 1 := by
      rw [outputStepEval_apply, outputPreactivation_def, Fin.sum_univ_one, hh0]
      simp [θSeq]
    rw [hT, hF]
    simp [ψ]
  have hSeq_tendsto : Tendsto θSeq atTop (𝓝 θStar) := by
    have hbias : Tendsto (fun k : ℕ ↦ (fun _ : Fin 1 ↦ -1 / ((k : ℝ) + 1))) atTop
        (𝓝 (fun _ : Fin 1 ↦ (0 : ℝ))) := by
      rw [tendsto_pi_nhds]
      intro _
      simpa only [neg_div, neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    simp only [θSeq, θStar, mkNetworkParams_def, nhds_prod_eq]
    exact tendsto_const_nhds.prodMk (hbias.prodMk
      (tendsto_const_nhds.prodMk (tendsto_const_nhds.prodMk
        (tendsto_const_nhds.prodMk tendsto_const_nhds))))
  have hev : ∀ᶠ θ in 𝓝[Θ₀] θStar, -(1 / 2 : ℝ) < forwardUnitLoss θ ψ z :=
    hlsc_fwd θStar hθStar_mem (-(1 / 2)) (by linarith [hStar_val])
  have hev_seq : ∀ᶠ k in atTop, -(1 / 2 : ℝ) < forwardUnitLoss (θSeq k) ψ z :=
    hev.filter_mono (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hSeq_tendsto
      (Eventually.of_forall hSeq_mem))
  rcases eventually_atTop.mp hev_seq with ⟨k, hk⟩
  linarith [hk k le_rfl, hSeq_val k]

/-- Counterexample refuting the universal feasibility claim on unconstrained `paramBox`
(Appendix B.5, `line 823`): even at `ε = 0` with `A = {0}` and `M = 2`, there exists `θ ∈ paramBox`
with all weights, biases, and preactivations in `[-1, 1] ⊆ [-M, M]` whose `unitFeasibleSet` is
empty because all output preactivations are strictly negative, contradicting $\sum_t h_{t,L} = 1$.
-/
theorem exists_mem_paramBox_unitFeasibleSet_empty :
    let A : Finset ℝ := {0}
    let M : ℝ := 2
    let x : Fin 1 → ℝ := fun _ ↦ 0
    ∃ θ : NetworkParams (Fin 1) Bool 1 0,
      θ ∈ paramBox A (-1) 1 (-1) 1 ∧
      (∀ k, |inputPreactivation θ x k| ≤ M) ∧
      (∀ t, |outputPreactivation θ x t| ≤ M) ∧
      unitFeasibleSet A M 0 θ x = ∅ := by
  intro A M x
  let θ : NetworkParams (Fin 1) Bool 1 0 :=
    mkNetworkParams (fun _ _ ↦ 0) (fun _ ↦ 0) Fin.elim0 Fin.elim0 (fun _ _ ↦ 0) (fun _ ↦ -1)
  refine ⟨θ, ?_, ?_, ?_, ?_⟩
  · rw [mem_paramBox_iff]
    refine ⟨fun _ _ ↦ by simp [A, θ], fun _ ↦ by norm_num [θ], fun ℓ ↦ ℓ.elim0,
      fun ℓ ↦ ℓ.elim0, fun _ _ ↦ by norm_num [θ], fun _ ↦ by norm_num [θ]⟩
  · intro _; simp [θ, inputPreactivation_def, M]
  · intro _; simp [θ, outputPreactivation_def, M]
  · ext v
    simp only [mem_unitFeasibleSet_iff, Set.mem_empty_iff_false, iff_false]
    intro hv_feas
    rcases (isUnitFeasible_iff _ _ _ _ _ _).mp hv_feas with
      ⟨hIn, _, _, _, hOutSos, hOutStep, hzOutBilin⟩
    rcases (isInputLayerSOS1_iff _ _ _ _ _ _ _ _ _).mp hIn with ⟨hh0Bin, _, _, _, _, _⟩
    have hOut0 : ∀ t : Bool, unitHOut v t = 0 := fun t ↦ by
      have hz0 : unitZOut v t 0 = 0 := by
        have hw0 : |outputWeights θ t 0| ≤ M := by simp [θ, M]
        have hhBin0 : Optimization.IsBinary (unitHHid v ⟨0, Nat.lt_succ_self 0⟩ 0) := hh0Bin 0
        have hm := (isBilinearMIP_iff_eq_mul hw0 hhBin0).mp (hzOutBilin t 0)
        simpa [θ] using hm
      have hstep : IsStepMIP M 0 (-1) (unitHOut v t) := by
        have hs := hOutStep t
        rw [Fin.sum_univ_one] at hs
        simpa [θ, hz0] using hs
      have hbin : Optimization.IsBinary (unitHOut v t) :=
        ((Optimization.isSos1_iff (unitHOut v)).mp hOutSos).1 t
      rcases hbin with h0 | h1
      · exact h0
      · have hge := ((isStepMIP_iff _ _ _ _).mp hstep).2
        rw [h1] at hge
        linarith
    have hsum : ∑ t : Bool, unitHOut v t = 1 :=
      ((Optimization.isSos1_iff (unitHOut v)).mp hOutSos).2
    simp [hOut0] at hsum

/-- Counterexample showing Proposition 4 fails on compact feasible
parameters and compact observations if score continuity in `z` is omitted: even at `ε = 0` with
`A = {0}`, `M = 2`, singleton feasible parameter `Θ₀ = {θ₀}`, compact observation set
`Z₀ = {(0, true, y) | y ∈ [0, 1]}`, and bounded scores `|ψ z t| ≤ 1`, a jump discontinuity of `ψ`
at `0` causes `(θ, z) ↦ mipUnitLoss A M 0 ψ θ z` to fail `LowerSemicontinuousOn` on `Θ₀ ×ˢ Z₀`.
-/
theorem exists_not_lowerSemicontinuousOn_mipUnitLoss_of_discontinuous_score :
    let A : Finset ℝ := {0}
    let M : ℝ := 2
    let θ₀ : NetworkParams (Fin 1) Bool 1 0 :=
      mkNetworkParams (fun _ _ ↦ 0) (fun _ ↦ 1) Fin.elim0 Fin.elim0
        (fun _ _ ↦ 0) (fun t ↦ if t then 1 else -1)
    let Θ₀ : Set (NetworkParams (Fin 1) Bool 1 0) := {θ₀}
    let Z₀ : Set ((Fin 1 → ℝ) × Bool × ℝ) :=
      (fun y : ℝ ↦ ((fun _ : Fin 1 ↦ (0 : ℝ)), true, y)) '' Set.Icc (0 : ℝ) 1
    let ψ : (Fin 1 → ℝ) × Bool × ℝ → Bool → ℝ := fun z t ↦
      if t then (if z.2.2 = 0 then 0 else 1) else 0
    IsCompact Θ₀ ∧ Θ₀.Nonempty ∧ IsCompact Z₀ ∧
    (∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ 1) ∧
    (∀ θ ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M 0 θ z.1).Nonempty) ∧
    ¬ LowerSemicontinuousOn (fun p ↦ mipUnitLoss A M 0 ψ p.1 p.2) (Θ₀ ×ˢ Z₀) := by
  intro A M θ₀ Θ₀ Z₀ ψ
  have hZ₀_comp : IsCompact Z₀ :=
    isCompact_Icc.image (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hψ_bd : ∀ z ∈ Z₀, ∀ t, |ψ z t| ≤ 1 := fun z _ t ↦ by
    cases t
    · simp [ψ]
    · dsimp only [ψ]; split_ifs <;> norm_num
  have hEval : ∀ y : ℝ,
      let z : (Fin 1 → ℝ) × Bool × ℝ := (fun _ ↦ 0, true, y)
      mipUnitLoss A M 0 ψ θ₀ z = forwardUnitLoss θ₀ ψ z ∧
      (unitFeasibleSet A M 0 θ₀ z.1).Nonempty := by
    intro y z
    have heq : mipUnitLoss A M 0 ψ θ₀ z = forwardUnitLoss θ₀ ψ z := by
      refine mipUnitLoss_eq_forwardUnitLoss_of_ne_zero le_rfl
        (hwA := (hasFiniteInputAlphabet_iff A θ₀).mpr fun _ _ ↦ by simp [A, θ₀])
        (hBound := fun _ a ha ↦ by
          simp only [A, Finset.mem_singleton] at ha; subst ha; norm_num [M])
        (hwH := fun ℓ ↦ ℓ.elim0) (hwOut := fun _ _ ↦ by norm_num [θ₀, M])
        (hb0 := fun _ ↦ by norm_num [θ₀, inputPreactivation_def, M])
        (hbH := fun ℓ ↦ ℓ.elim0)
        (hbOut := fun t ↦ by cases t <;> norm_num [θ₀, outputPreactivation_def, M])
        (hz0 := fun _ ↦ by norm_num [θ₀, inputPreactivation_def])
        (hzH := fun ℓ ↦ ℓ.elim0)
        (hzOut := fun t ↦ by cases t <;> simp [θ₀, outputPreactivation_def])
        (hsosOut := by
          rw [Optimization.isSos1_iff]
          refine ⟨fun _ ↦ isBinary_outputStepEval _ _ _, ?_⟩
          rw [Fintype.sum_bool]
          simp [θ₀, outputStepEval_apply, outputPreactivation_def])
        (hSep := Or.inl rfl)
    refine ⟨heq, ?_⟩
    exact exists_isUnitFeasible_zero_eps
      ((hasFiniteInputAlphabet_iff A θ₀).mpr fun _ _ ↦ by simp [A, θ₀])
      (fun _ a ha ↦ by simp only [A, Finset.mem_singleton] at ha; subst ha; norm_num [M])
      (fun ℓ ↦ ℓ.elim0) (fun _ _ ↦ by norm_num [θ₀, M])
      (fun _ ↦ by norm_num [θ₀, inputPreactivation_def, M]) (fun ℓ ↦ ℓ.elim0)
      (fun t ↦ by cases t <;> norm_num [θ₀, outputPreactivation_def, M])
      true (by norm_num [θ₀, outputPreactivation_def])
      (fun t ht ↦ by cases t <;> [norm_num [θ₀, outputPreactivation_def]; exact (ht rfl).elim])
  have hfeas : ∀ θ ∈ Θ₀, ∀ z ∈ Z₀, (unitFeasibleSet A M 0 θ z.1).Nonempty := by
    rintro θ rfl z ⟨y, _, rfl⟩
    exact (hEval y).2
  refine ⟨isCompact_singleton, Set.singleton_nonempty θ₀, hZ₀_comp, hψ_bd, hfeas, fun hlsc ↦ ?_⟩
  have hT : outputStepEval θ₀ (fun _ ↦ 0) true = 1 := by
    simp [θ₀, outputStepEval_apply, outputPreactivation_def]
  have hF : outputStepEval θ₀ (fun _ ↦ 0) false = 0 := by
    simp [θ₀, outputStepEval_apply, outputPreactivation_def]
  let z₀ : (Fin 1 → ℝ) × Bool × ℝ := (fun _ ↦ 0, true, 0)
  have hz₀_mem : z₀ ∈ Z₀ := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hval₀ : mipUnitLoss A M 0 ψ θ₀ z₀ = 0 := by
    rw [(hEval 0).1, forwardUnitLoss_def, Fintype.sum_bool]
    have hz₀_eq : z₀.1 = fun _ ↦ 0 := rfl
    have hψ₀ : ψ z₀ true = 0 := by simp [ψ, z₀]
    rw [hz₀_eq, hT, hF, hψ₀]
    norm_num
  let zSeq : ℕ → (Fin 1 → ℝ) × Bool × ℝ := fun k ↦ (fun _ ↦ 0, true, 1 / ((k : ℝ) + 1))
  have hzSeq_mem : ∀ k, zSeq k ∈ Z₀ := fun k ↦
    ⟨1 / ((k : ℝ) + 1), ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩, rfl⟩
  have hval_seq : ∀ k, mipUnitLoss A M 0 ψ θ₀ (zSeq k) = -1 := fun k ↦ by
    have hk_ne : (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
    rw [(hEval (1 / ((k : ℝ) + 1))).1, forwardUnitLoss_def, Fintype.sum_bool]
    have hψT : ψ (zSeq k) true = 1 := by
      dsimp only [ψ, zSeq]
      simp only [↓reduceIte, ite_eq_right_iff]
      exact fun h ↦ absurd h hk_ne
    have hz_eq : (zSeq k).1 = fun _ ↦ 0 := rfl
    rw [hz_eq, hT, hF, hψT]
    norm_num
  have hzSeq_tendsto : Tendsto zSeq atTop (𝓝 z₀) := by
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    change Tendsto (fun k : ℕ ↦ ((fun _ : Fin 1 ↦ (0 : ℝ)), true, 1 / ((k : ℝ) + 1))) atTop
      (𝓝 ((fun _ : Fin 1 ↦ (0 : ℝ)), true, (0 : ℝ)))
    rw [nhds_prod_eq, nhds_prod_eq]
    exact tendsto_const_nhds.prodMk (tendsto_const_nhds.prodMk hinv)
  have hev : ∀ᶠ p : NetworkParams (Fin 1) Bool 1 0 × ((Fin 1 → ℝ) × Bool × ℝ) in
      𝓝[Θ₀ ×ˢ Z₀] (θ₀, z₀), -(1 / 2 : ℝ) < mipUnitLoss A M 0 ψ p.1 p.2 :=
    hlsc (θ₀, z₀) ⟨rfl, hz₀_mem⟩ (-(1 / 2)) (by linarith)
  have hpair : Tendsto (fun k : ℕ ↦ (θ₀, zSeq k)) atTop (𝓝[Θ₀ ×ˢ Z₀] (θ₀, z₀)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ⟨rfl, hzSeq_mem k⟩⟩
    rw [nhds_prod_eq]
    exact tendsto_const_nhds.prodMk hzSeq_tendsto
  have hev_seq : ∀ᶠ k in atTop, -(1 / 2 : ℝ) < mipUnitLoss A M 0 ψ θ₀ (zSeq k) :=
    hpair.eventually hev
  rcases eventually_atTop.mp hev_seq with ⟨k, hk⟩
  linarith [hk k le_rfl, hval_seq k]

end LossAndProp4

end Papers.arxiv_2402_18851

end
