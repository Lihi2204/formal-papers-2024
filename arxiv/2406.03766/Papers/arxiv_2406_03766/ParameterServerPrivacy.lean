module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajarshi Saha, Mohamed Seif, Michal Yemini,
   Andrea J. Goldsmith, H. Vincent Poor, "Privacy Preserving Semi-Decentralized Mean Estimation
   over Intermittently-Connected Networks", arXiv:2406.03766 (v1),
   https://arxiv.org/abs/2406.03766. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03766.RelayPrivacy
public import PaperLib.InformationTheory.DifferentialPrivacy.ApproxComposition

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Central Privacy Guarantees at the Parameter Server for PriCER

This module formalizes Subsection IV-C and Appendix D (Theorem 4.5) of `arXiv:2406.03766v1`
under standard Lean axioms:

1. **Relay output and parameter-server channel laws**: `relayOutputLaw` ($\tilde{x}_j =
   \underline{\tilde{x}}_j + \alpha_{jj} x_j + n_{jj}$), `relayOutputWithoutLaw`
   ($\tilde{x}_j^{(-i)}$), single-relay PS reception `psSingleLaw` ($y_j = \tau_j \tilde{x}_j$)
   and `psSingleWithoutLaw` ($y_j^{(-i)}$), and multi-relay joint product laws `psJointLaw` and
   `psJointWithoutLaw`.
2. **Node-identity protection at the PS (Theorem 4.5, amended)**:
   `psIdentityEpsilon`, amended `psIdentityEpsilonRepaired`,
   `measureReal_psSingleWithoutLaw_le_repaired`, and multi-relay composition
   `measureReal_psJointWithoutLaw_le_repaired`.
3. **Local-data protection at the PS (Theorem 4.5)**:
   `psDataEpsilon`, `isApproxIndistinguishable_psSingle_data`, and multi-relay composition
   `isApproxIndistinguishable_psJoint_data`.

## Main declarations

- `Papers.arxiv_2406_03766.relayOutputLaw`
- `Papers.arxiv_2406_03766.relayOutputWithoutLaw`
- `Papers.arxiv_2406_03766.psSingleLaw`
- `Papers.arxiv_2406_03766.psSingleWithoutLaw`
- `Papers.arxiv_2406_03766.psJointLaw`
- `Papers.arxiv_2406_03766.psJointWithoutLaw`
- `Papers.arxiv_2406_03766.psIdentityEpsilon`
- `Papers.arxiv_2406_03766.psIdentityEpsilonRepaired`
- `Papers.arxiv_2406_03766.measureReal_psSingleWithoutLaw_le_repaired`
- `Papers.arxiv_2406_03766.measureReal_psJointWithoutLaw_le_repaired`
- `Papers.arxiv_2406_03766.psDataEpsilon`
- `Papers.arxiv_2406_03766.isApproxIndistinguishable_psSingle_data`
- `Papers.arxiv_2406_03766.isApproxIndistinguishable_psJoint_data`

## Source correspondence

From `main.tex` (`arXiv:2406.03766v1`):
- Subsection IV-C, Theorem 4.5 (Equations (13)–(14)), Appendix D: `relayOutputLaw`, `psSingleLaw`,
  `psJointLaw`, `measureReal_psJointWithoutLaw_le_repaired`,
  `isApproxIndistinguishable_psJoint_data`.

## Formalization notes

Because Theorem 4.5 invokes Theorem 4.2 at each relay $j$, the node-identity leakage parameter
$\tilde{\epsilon}_{ij}^{(p)}$ incorporates the variance-inflation term
$\frac{d}{2}\log\frac{\zeta_j^\circ + \sigma_{jj}^2 - r_j}
{\zeta_j^\circ + \sigma_{jj}^2 - r_j - \sigma_{ij}^2}$ whenever $\sigma_{ij} > 0$
(`psIdentityEpsilonRepaired`). In addition, `measureReal_psSingleWithoutLaw_le_repaired` and
`measureReal_psJointWithoutLaw_le_repaired` align with Appendix D's inequality direction
($\Pr(y^{(-i)} \in E) \le \exp(\tilde{\epsilon}_p) \Pr(y \in E) + \tilde{\delta}_p$) rather than
Equation (13)'s reversed sides, and restrict the observed relay set to $J \subseteq [n] \setminus
\{i\}$ with $p_{ij} > 0$.
-/

public section

namespace Papers.arxiv_2406_03766

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators NNReal ENNReal

/-! ### Relay output and parameter-server reception channel laws -/

/-- Distribution of the signal $\tilde{x}_j = \underline{\tilde{x}}_j + \alpha_{jj} x_j + n_{jj}$
transmitted by relay $j$ toward the parameter server. -/
@[expose] noncomputable def relayOutputLaw {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ s ∈ (Finset.univ.erase j).powerset,
    ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
      gaussianIso (A j j • x j + ∑ k ∈ s, A k j • x k)
        (Real.sqrt (σ j j ^ 2 + ∑ k ∈ s, σ k j ^ 2))

theorem relayOutputLaw_apply {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    relayOutputLaw p A σ x j =
      ∑ s ∈ (Finset.univ.erase j).powerset,
        ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
          gaussianIso (A j j • x j + ∑ k ∈ s, A k j • x k)
            (Real.sqrt (σ j j ^ 2 + ∑ k ∈ s, σ k j ^ 2)) :=
  rfl

/-- Distribution of the counterfactual relay output $\tilde{x}_j^{(-i)}$ when node $i \ne j$ is
removed from the local aggregation at relay $j$. -/
@[expose] noncomputable def relayOutputWithoutLaw {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ s ∈ (Finset.univ.erase j).powerset,
    ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
      gaussianIso (A j j • x j + ∑ k ∈ s.erase i, A k j • x k)
        (Real.sqrt (σ j j ^ 2 + ∑ k ∈ s.erase i, σ k j ^ 2))

theorem relayOutputWithoutLaw_apply {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    relayOutputWithoutLaw p A σ x j i =
      ∑ s ∈ (Finset.univ.erase j).powerset,
        ENNReal.ofReal (subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) •
          gaussianIso (A j j • x j + ∑ k ∈ s.erase i, A k j • x k)
            (Real.sqrt (σ j j ^ 2 + ∑ k ∈ s.erase i, σ k j ^ 2)) :=
  rfl

/-- Distribution of the signal $y_j = \tau_j \tilde{x}_j$ received at the PS from relay $j$, where
$\tau_j \sim \mathrm{Ber}(p_j)$ is the relay-to-PS link indicator. -/
@[expose] noncomputable def psSingleLaw {n d : ℕ} (p_node : Fin n → ℝ)
    (p A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (1 - p_node j) • Measure.dirac 0 +
    ENNReal.ofReal (p_node j) • relayOutputLaw p A σ x j

theorem psSingleLaw_apply {n d : ℕ} (p_node : Fin n → ℝ)
    (p A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    psSingleLaw p_node p A σ x j =
      ENNReal.ofReal (1 - p_node j) • Measure.dirac 0 +
        ENNReal.ofReal (p_node j) • relayOutputLaw p A σ x j :=
  rfl

/-- Distribution of the counterfactual PS signal $y_j^{(-i)} = \tau_j \tilde{x}_j^{(-i)}$. -/
@[expose] noncomputable def psSingleWithoutLaw {n d : ℕ} (p_node : Fin n → ℝ)
    (p A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ENNReal.ofReal (1 - p_node j) • Measure.dirac 0 +
    ENNReal.ofReal (p_node j) • relayOutputWithoutLaw p A σ x j i

theorem psSingleWithoutLaw_apply {n d : ℕ} (p_node : Fin n → ℝ)
    (p A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    psSingleWithoutLaw p_node p A σ x j i =
      ENNReal.ofReal (1 - p_node j) • Measure.dirac 0 +
        ENNReal.ofReal (p_node j) • relayOutputWithoutLaw p A σ x j i :=
  rfl

/-- Joint product distribution of $\{y_j\}_{j \in J}$ observed at the parameter server across
independent relays $j \in J$. -/
@[expose] noncomputable def psJointLaw {n d : ℕ} (J : Finset (Fin n)) (p_node : Fin n → ℝ)
    (p A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Measure (J → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun j : J ↦ psSingleLaw p_node p A σ x j.1

theorem psJointLaw_apply {n d : ℕ} (J : Finset (Fin n)) (p_node : Fin n → ℝ)
    (p A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    psJointLaw J p_node p A σ x =
      Measure.pi fun j : J ↦ psSingleLaw p_node p A σ x j.1 :=
  rfl

/-- Joint product distribution of $\{y_j^{(-i)}\}_{j \in J}$ at the parameter server when node $i$
is removed. -/
@[expose] noncomputable def psJointWithoutLaw {n d : ℕ} (J : Finset (Fin n)) (p_node : Fin n → ℝ)
    (p A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    Measure (J → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun j : J ↦ psSingleWithoutLaw p_node p A σ x j.1 i

theorem psJointWithoutLaw_apply {n d : ℕ} (J : Finset (Fin n)) (p_node : Fin n → ℝ)
    (p A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    psJointWithoutLaw J p_node p A σ x i =
      Measure.pi fun j : J ↦ psSingleWithoutLaw p_node p A σ x j.1 i :=
  rfl

/-! ### Probability measure instances and virtual self-node reduction -/

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace α]
    (T : Finset β) (μ : β → Measure α) (E : Set α) :
    (∑ b ∈ T, μ b) E = ∑ b ∈ T, μ b E := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, add_apply, ih]

private lemma isProbabilityMeasure_finset_mixture {α β : Type*} [MeasurableSpace α]
    (T : Finset β) (w : β → ℝ) (hw0 : ∀ b ∈ T, 0 ≤ w b)
    (hw1 : ∑ b ∈ T, w b = 1) (μ : β → Measure α) (hμ : ∀ b ∈ T, IsProbabilityMeasure (μ b)) :
    IsProbabilityMeasure (∑ b ∈ T, ENNReal.ofReal (w b) • μ b) := by
  refine ⟨?_⟩
  rw [measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul]
  have hsum1 : ∑ b ∈ T, ENNReal.ofReal (w b) * μ b Set.univ = ∑ b ∈ T, ENNReal.ofReal (w b) :=
    Finset.sum_congr rfl fun b hb ↦ by have := hμ b hb; simp
  rw [hsum1, ← ENNReal.ofReal_sum_of_nonneg hw0, hw1, ENNReal.ofReal_one]

/-- `relayOutputLaw` is a probability measure whenever $p_{kj} \in [0, 1]$ for all $k \ne j$. -/
theorem isProbabilityMeasure_relayOutputLaw {n d : ℕ} {p : Fin n → Fin n → ℝ} {j : Fin n}
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (relayOutputLaw p A σ x j) := by
  rw [relayOutputLaw_apply]
  exact isProbabilityMeasure_finset_mixture _ _
    (fun s hs ↦ subsetProb_nonneg hp0 hp1 (Finset.mem_powerset.mp hs))
    (sum_powerset_subsetProb _ _) _ (fun _ _ ↦ inferInstance)

/-- `relayOutputWithoutLaw` is a probability measure whenever $p_{kj} \in [0, 1]$ for $k \ne j$. -/
theorem isProbabilityMeasure_relayOutputWithoutLaw {n d : ℕ} {p : Fin n → Fin n → ℝ} {j : Fin n}
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    IsProbabilityMeasure (relayOutputWithoutLaw p A σ x j i) := by
  rw [relayOutputWithoutLaw_apply]
  exact isProbabilityMeasure_finset_mixture _ _
    (fun s hs ↦ subsetProb_nonneg hp0 hp1 (Finset.mem_powerset.mp hs))
    (sum_powerset_subsetProb _ _) _ (fun _ _ ↦ inferInstance)

/-- `psSingleLaw` is a probability measure whenever $p_j \in [0, 1]$ and $p_{kj} \in [0, 1]$. -/
theorem isProbabilityMeasure_psSingleLaw {n d : ℕ} {p_node : Fin n → ℝ}
    {p : Fin n → Fin n → ℝ} {j : Fin n} (hpj0 : 0 ≤ p_node j) (hpj1 : p_node j ≤ 1)
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (psSingleLaw p_node p A σ x j) := by
  have _ := isProbabilityMeasure_relayOutputLaw hp0 hp1 A σ x
  rw [psSingleLaw_apply, add_comm]
  exact isProbabilityMeasure_bernoulliMix (Measure.dirac 0) (relayOutputLaw p A σ x j) hpj0 hpj1

/-- `psSingleWithoutLaw` is a probability measure whenever $p_j \in [0, 1]$ and
$p_{kj} \in [0, 1]$. -/
theorem isProbabilityMeasure_psSingleWithoutLaw {n d : ℕ} {p_node : Fin n → ℝ}
    {p : Fin n → Fin n → ℝ} {j : Fin n} (hpj0 : 0 ≤ p_node j) (hpj1 : p_node j ≤ 1)
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (A σ : Fin n → Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    IsProbabilityMeasure (psSingleWithoutLaw p_node p A σ x j i) := by
  have _ := isProbabilityMeasure_relayOutputWithoutLaw hp0 hp1 A σ x i
  rw [psSingleWithoutLaw_apply, add_comm]
  exact isProbabilityMeasure_bernoulliMix (Measure.dirac 0)
    (relayOutputWithoutLaw p A σ x j i) hpj0 hpj1

private def pLift {n : ℕ} (p : Fin n → Fin n → ℝ) (j : Fin n) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  Fin.lastCases (fun _ ↦ 1) (fun k _ ↦ p k j)

private def aLift {n : ℕ} (A : Fin n → Fin n → ℝ) (j : Fin n) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  Fin.lastCases (fun _ ↦ A j j) (fun k _ ↦ A k j)

private def xLift {n d : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    Fin (n + 1) → EuclideanSpace ℝ (Fin d) :=
  Fin.lastCases (x j) x

private lemma erase_castSucc_eq {n : ℕ} (j : Fin n) :
    Finset.univ.erase j.castSucc =
      insert (Fin.last n) ((Finset.univ.erase j).map Fin.castSuccEmb) := by
  ext k'
  refine Fin.lastCases ?_ ?_ k'
  · simp [(Fin.castSucc_ne_last j).symm]
  · intro k
    simp [Fin.castSucc_inj]

private lemma subsetProb_lift_of_notMem {n : ℕ} (p : Fin n → Fin n → ℝ) (j : Fin n)
    {T : Finset (Fin (n + 1))} (_hT : T ⊆ Finset.univ.erase j.castSucc) (hlast : Fin.last n ∉ T) :
    subsetProb (Finset.univ.erase j.castSucc) (fun k' ↦ pLift p j k' j.castSucc) T = 0 := by
  have hmem : Fin.last n ∈ Finset.univ.erase j.castSucc \ T :=
    Finset.mem_sdiff.mpr ⟨by simp [(Fin.castSucc_ne_last j).symm], hlast⟩
  rw [subsetProb_apply, Finset.prod_eq_zero hmem (by simp [pLift]), mul_zero]

private lemma subsetProb_lift_insert {n : ℕ} (p : Fin n → Fin n → ℝ) (j : Fin n)
    (s : Finset (Fin n)) :
    subsetProb (Finset.univ.erase j.castSucc) (fun k' ↦ pLift p j k' j.castSucc)
      (insert (Fin.last n) (s.map Fin.castSuccEmb)) =
      subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s := by
  have hnot : Fin.last n ∉ s.map Fin.castSuccEmb := by simp
  have hsdiff :
      Finset.univ.erase j.castSucc \ insert (Fin.last n) (s.map Fin.castSuccEmb) =
        (Finset.univ.erase j \ s).map Fin.castSuccEmb := by
    rw [erase_castSucc_eq]
    ext k'
    refine Fin.lastCases ?_ ?_ k'
    · simp
    · intro k
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_ne_last, false_or, Fin.castSucc_inj, exists_eq_right]
  rw [subsetProb_apply, subsetProb_apply, Finset.prod_insert hnot, hsdiff,
    Finset.prod_map, Finset.prod_map]
  simp [pLift]

private lemma relayAggregateLaw_lift_eq {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    relayAggregateLaw (pLift p j) (aLift A j) (aLift σ j) (xLift x j) j.castSucc =
      relayOutputLaw p A σ x j := by
  rw [relayAggregateLaw_apply, relayOutputLaw_apply, erase_castSucc_eq, Finset.powerset_insert,
    Finset.sum_union]
  · have hzero :
        ∑ T ∈ ((Finset.univ.erase j).map Fin.castSuccEmb).powerset,
          ENNReal.ofReal (subsetProb (insert (Fin.last n)
            ((Finset.univ.erase j).map Fin.castSuccEmb))
            (fun k' ↦ pLift p j k' j.castSucc) T) •
          gaussianIso (∑ k' ∈ T, aLift A j k' j.castSucc • xLift x j k')
            (Real.sqrt (∑ k' ∈ T, aLift σ j k' j.castSucc ^ 2)) =
          (0 : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hTsub : T ⊆ Finset.univ.erase j.castSucc := by
        rw [erase_castSucc_eq]
        exact (Finset.mem_powerset.mp hT).trans (Finset.subset_insert _ _)
      have hnot : Fin.last n ∉ T := by
        intro hmem
        have := Finset.mem_powerset.mp hT hmem
        simp at this
      rw [← erase_castSucc_eq, subsetProb_lift_of_notMem p j hTsub hnot, ENNReal.ofReal_zero,
        zero_smul]
    rw [hzero, zero_add]
    symm
    refine Finset.sum_nbij
      (fun s : Finset (Fin n) ↦
        (insert (Fin.last n) (s.map (@Fin.castSuccEmb n)) : Finset (Fin (n + 1))))
      ?_ ?_ ?_ ?_
    · intro s hs
      refine Finset.mem_image.mpr ⟨s.map (@Fin.castSuccEmb n), ?_, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hs))
    · intro s₁ _ s₂ _ hEq
      have her := congrArg (fun T ↦ T.erase (Fin.last n)) hEq
      have h1 : Fin.last n ∉ s₁.map (@Fin.castSuccEmb n) := by simp
      have h2 : Fin.last n ∉ s₂.map (@Fin.castSuccEmb n) := by simp
      rw [Finset.erase_insert h1, Finset.erase_insert h2] at her
      exact Finset.map_injective (@Fin.castSuccEmb n) her
    · intro T hT
      rcases Finset.mem_image.mp hT with ⟨U, hU, rfl⟩
      refine ⟨U.preimage Fin.castSucc (@Fin.castSuccEmb n).injective.injOn, ?_, ?_⟩
      · refine Finset.mem_powerset.mpr fun k hk ↦ ?_
        have hmem := Finset.mem_powerset.mp hU (Finset.mem_preimage.mp hk)
        rcases Finset.mem_map.mp hmem with ⟨k₀, hk₀, hkeq⟩
        exact Fin.castSucc_inj.mp hkeq ▸ hk₀
      · refine congrArg (insert (Fin.last n)) ?_
        ext k'
        simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact Finset.mem_preimage.mp hk
        · intro hk'
          rcases Finset.mem_map.mp (Finset.mem_powerset.mp hU hk') with ⟨k, _, rfl⟩
          exact ⟨k, Finset.mem_preimage.mpr hk', rfl⟩
    · intro s _
      rw [← erase_castSucc_eq, subsetProb_lift_insert p j s]
      have hnot : Fin.last n ∉ s.map (@Fin.castSuccEmb n) := by simp
      have hmean :
          ∑ k' ∈ insert (Fin.last n) (s.map (@Fin.castSuccEmb n)),
            aLift A j k' j.castSucc • xLift x j k' =
          A j j • x j + ∑ k ∈ s, A k j • x k := by
        rw [Finset.sum_insert hnot, Finset.sum_map]
        simp [aLift, xLift]
      have hvar :
          ∑ k' ∈ insert (Fin.last n) (s.map (@Fin.castSuccEmb n)),
            aLift σ j k' j.castSucc ^ 2 =
          σ j j ^ 2 + ∑ k ∈ s, σ k j ^ 2 := by
        rw [Finset.sum_insert hnot, Finset.sum_map]
        simp [aLift]
      rw [hmean, hvar]
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨s, _, rfl⟩
    have := Finset.mem_powerset.mp hT1 (Finset.mem_insert_self (Fin.last n) _)
    simp at this

private lemma relayAggregateWithoutLaw_lift_eq {n d : ℕ} (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (j i : Fin n) :
    relayAggregateWithoutLaw (pLift p j) (aLift A j) (aLift σ j) (xLift x j)
        j.castSucc i.castSucc =
      relayOutputWithoutLaw p A σ x j i := by
  rw [relayAggregateWithoutLaw_apply, relayOutputWithoutLaw_apply, erase_castSucc_eq,
    Finset.powerset_insert, Finset.sum_union]
  · have hzero :
        ∑ T ∈ ((Finset.univ.erase j).map Fin.castSuccEmb).powerset,
          ENNReal.ofReal (subsetProb (insert (Fin.last n)
            ((Finset.univ.erase j).map Fin.castSuccEmb))
            (fun k' ↦ pLift p j k' j.castSucc) T) •
          gaussianIso (∑ k' ∈ T.erase i.castSucc, aLift A j k' j.castSucc • xLift x j k')
            (Real.sqrt (∑ k' ∈ T.erase i.castSucc, aLift σ j k' j.castSucc ^ 2)) =
          (0 : Measure (EuclideanSpace ℝ (Fin d))) := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hTsub : T ⊆ Finset.univ.erase j.castSucc := by
        rw [erase_castSucc_eq]
        exact (Finset.mem_powerset.mp hT).trans (Finset.subset_insert _ _)
      have hnot : Fin.last n ∉ T := by
        intro hmem
        have := Finset.mem_powerset.mp hT hmem
        simp at this
      rw [← erase_castSucc_eq, subsetProb_lift_of_notMem p j hTsub hnot, ENNReal.ofReal_zero,
        zero_smul]
    rw [hzero, zero_add]
    symm
    refine Finset.sum_nbij
      (fun s : Finset (Fin n) ↦
        (insert (Fin.last n) (s.map (@Fin.castSuccEmb n)) : Finset (Fin (n + 1))))
      ?_ ?_ ?_ ?_
    · intro s hs
      refine Finset.mem_image.mpr ⟨s.map (@Fin.castSuccEmb n), ?_, rfl⟩
      exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hs))
    · intro s₁ _ s₂ _ hEq
      have her := congrArg (fun T ↦ T.erase (Fin.last n)) hEq
      have h1 : Fin.last n ∉ s₁.map (@Fin.castSuccEmb n) := by simp
      have h2 : Fin.last n ∉ s₂.map (@Fin.castSuccEmb n) := by simp
      rw [Finset.erase_insert h1, Finset.erase_insert h2] at her
      exact Finset.map_injective (@Fin.castSuccEmb n) her
    · intro T hT
      rcases Finset.mem_image.mp hT with ⟨U, hU, rfl⟩
      refine ⟨U.preimage Fin.castSucc (@Fin.castSuccEmb n).injective.injOn, ?_, ?_⟩
      · refine Finset.mem_powerset.mpr fun k hk ↦ ?_
        have hmem := Finset.mem_powerset.mp hU (Finset.mem_preimage.mp hk)
        rcases Finset.mem_map.mp hmem with ⟨k₀, hk₀, hkeq⟩
        exact Fin.castSucc_inj.mp hkeq ▸ hk₀
      · refine congrArg (insert (Fin.last n)) ?_
        ext k'
        simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact Finset.mem_preimage.mp hk
        · intro hk'
          rcases Finset.mem_map.mp (Finset.mem_powerset.mp hU hk') with ⟨k, _, rfl⟩
          exact ⟨k, Finset.mem_preimage.mpr hk', rfl⟩
    · intro s _
      rw [← erase_castSucc_eq, subsetProb_lift_insert p j s]
      have herase :
          (insert (Fin.last n) (s.map (@Fin.castSuccEmb n))).erase i.castSucc =
            insert (Fin.last n) ((s.erase i).map (@Fin.castSuccEmb n)) := by
        ext k'
        refine Fin.lastCases ?_ ?_ k'
        · simp [(Fin.castSucc_ne_last i).symm]
        · intro k
          simp [Fin.castSucc_inj]
      have hnot : Fin.last n ∉ (s.erase i).map (@Fin.castSuccEmb n) := by simp
      rw [herase]
      have hmean :
          ∑ k' ∈ insert (Fin.last n) ((s.erase i).map (@Fin.castSuccEmb n)),
            aLift A j k' j.castSucc • xLift x j k' =
          A j j • x j + ∑ k ∈ s.erase i, A k j • x k := by
        rw [Finset.sum_insert hnot, Finset.sum_map]
        simp [aLift, xLift]
      have hvar :
          ∑ k' ∈ insert (Fin.last n) ((s.erase i).map (@Fin.castSuccEmb n)),
            aLift σ j k' j.castSucc ^ 2 =
          σ j j ^ 2 + ∑ k ∈ s.erase i, σ k j ^ 2 := by
        rw [Finset.sum_insert hnot, Finset.sum_map]
        simp [aLift]
      rw [hmean, hvar]
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨s, _, rfl⟩
    have := Finset.mem_powerset.mp hT1 (Finset.mem_insert_self (Fin.last n) _)
    simp at this

private lemma zeta0_lift_eq {n : ℕ} (p σ : Fin n → Fin n → ℝ) (j : Fin n) :
    (∑ k' ∈ Finset.univ.erase j.castSucc,
      pLift p j k' j.castSucc * aLift σ j k' j.castSucc ^ 2) =
      (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) + σ j j ^ 2 := by
  rw [erase_castSucc_eq, Finset.sum_insert (by simp), Finset.sum_map]
  simp [pLift, aLift, add_comm]

private lemma bad_sum_lift_eq {n : ℕ} (p σ : Fin n → Fin n → ℝ) (i j : Fin n)
    (r : ℝ) :
    (∑ T ∈ (Finset.univ.erase j.castSucc).powerset with
        i.castSucc ∈ T ∧ r < |(∑ k' ∈ T, aLift σ j k' j.castSucc ^ 2) -
          (∑ k' ∈ Finset.univ.erase j.castSucc,
            pLift p j k' j.castSucc * aLift σ j k' j.castSucc ^ 2)|,
      subsetProb (Finset.univ.erase j.castSucc) (fun k' ↦ pLift p j k' j.castSucc) T) =
    (∑ s ∈ (Finset.univ.erase j).powerset with
        i ∈ s ∧ r < |(∑ k ∈ s, σ k j ^ 2) -
          (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2)|,
      subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) := by
  rw [zeta0_lift_eq, erase_castSucc_eq, Finset.powerset_insert, Finset.filter_union,
    Finset.sum_union]
  · have hzero :
        ∑ T ∈ ((Finset.univ.erase j).map Fin.castSuccEmb).powerset.filter (fun T ↦
            i.castSucc ∈ T ∧ r < |(∑ k' ∈ T, aLift σ j k' j.castSucc ^ 2) -
              ((∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) + σ j j ^ 2)|),
          subsetProb (insert (Fin.last n) ((Finset.univ.erase j).map Fin.castSuccEmb))
            (fun k' ↦ pLift p j k' j.castSucc) T = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hTmem := (Finset.mem_filter.mp hT).1
      have hTsub : T ⊆ Finset.univ.erase j.castSucc := by
        rw [erase_castSucc_eq]
        exact (Finset.mem_powerset.mp hTmem).trans (Finset.subset_insert _ _)
      have hnot : Fin.last n ∉ T := by
        intro hmem
        have := Finset.mem_powerset.mp hTmem hmem
        simp at this
      rw [← erase_castSucc_eq, subsetProb_lift_of_notMem p j hTsub hnot]
    rw [hzero, zero_add]
    symm
    refine Finset.sum_nbij
      (fun s : Finset (Fin n) ↦
        (insert (Fin.last n) (s.map (@Fin.castSuccEmb n)) : Finset (Fin (n + 1))))
      ?_ ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs_pow, his, hbad⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨s.map (@Fin.castSuccEmb n),
          Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hs_pow)), rfl⟩,
        ?_, ?_⟩
      · simp [his]
      · have hnot : Fin.last n ∉ s.map (@Fin.castSuccEmb n) := by simp
        rw [Finset.sum_insert hnot, Finset.sum_map]
        simp only [aLift, Fin.lastCases_last, Fin.castSuccEmb_apply, Fin.lastCases_castSucc]
        have hdiff :
            (σ j j ^ 2 + ∑ k ∈ s, σ k j ^ 2) -
              ((∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) + σ j j ^ 2) =
            (∑ k ∈ s, σ k j ^ 2) - (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) := by ring
        rwa [hdiff]
    · intro s₁ _ s₂ _ hEq
      have her := congrArg (fun T ↦ T.erase (Fin.last n)) hEq
      have h1 : Fin.last n ∉ s₁.map (@Fin.castSuccEmb n) := by simp
      have h2 : Fin.last n ∉ s₂.map (@Fin.castSuccEmb n) := by simp
      simp only [Finset.erase_insert h1, Finset.erase_insert h2] at her
      ext k
      have hk := Finset.ext_iff.mp her k.castSucc
      simpa using hk
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hT_img, hiT, hbad⟩
      rcases Finset.mem_image.mp hT_img with ⟨U, hU, rfl⟩
      have hU_eq :
          (U.preimage Fin.castSucc (@Fin.castSuccEmb n).injective.injOn).map
            (@Fin.castSuccEmb n) = U := by
        ext k'
        simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact Finset.mem_preimage.mp hk
        · intro hk'
          rcases Finset.mem_map.mp (Finset.mem_powerset.mp hU hk') with ⟨k, _, rfl⟩
          exact ⟨k, Finset.mem_preimage.mpr hk', rfl⟩
      refine ⟨U.preimage Fin.castSucc (@Fin.castSuccEmb n).injective.injOn, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · refine Finset.mem_powerset.mpr fun k hk ↦ ?_
          have hmem := Finset.mem_powerset.mp hU (Finset.mem_preimage.mp hk)
          rcases Finset.mem_map.mp hmem with ⟨k₀, hk₀, hkeq⟩
          exact Fin.castSucc_inj.mp hkeq ▸ hk₀
        · simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or] at hiT
          exact Finset.mem_preimage.mpr hiT
        · rw [← hU_eq] at hbad
          have hnot :
              Fin.last n ∉ (U.preimage Fin.castSucc (@Fin.castSuccEmb n).injective.injOn).map
                (@Fin.castSuccEmb n) := by simp
          rw [Finset.sum_insert hnot, Finset.sum_map] at hbad
          simp only [aLift, Fin.lastCases_last, Fin.castSuccEmb_apply,
            Fin.lastCases_castSucc] at hbad
          have hdiff :
              (σ j j ^ 2 + ∑ k ∈ U.preimage Fin.castSucc
                  (@Fin.castSuccEmb n).injective.injOn, σ k j ^ 2) -
                ((∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) + σ j j ^ 2) =
              (∑ k ∈ U.preimage Fin.castSucc
                  (@Fin.castSuccEmb n).injective.injOn, σ k j ^ 2) -
                (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) := by ring
          rwa [hdiff] at hbad
      · exact congrArg (insert (Fin.last n)) hU_eq
    · intro s _
      rw [← erase_castSucc_eq, subsetProb_lift_insert p j s]
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hT2).1 with ⟨s, _, rfl⟩
    have := Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1
      (Finset.mem_insert_self (Fin.last n) _)
    simp at this

/-! ### Central privacy at the parameter server (`thm:central_privacy_at_PS`) -/

/-- Node-identity privacy leakage parameter $\tilde{\epsilon}_{ij}^{(p)}$ at the parameter server
from Theorem 4.5 (Equation (13)). -/
@[expose] noncomputable def psIdentityEpsilon (R p_ij α_ij zeta0 σ_jj r_j δ_j' δ : ℝ) : ℝ :=
  if 0 < p_ij then
    Real.sqrt (2 * Real.log (1.25 * p_ij / (δ - p_ij * δ_j'))) *
      (α_ij * R / Real.sqrt (zeta0 + σ_jj ^ 2 - r_j))
  else 0

theorem psIdentityEpsilon_apply (R p_ij α_ij zeta0 σ_jj r_j δ_j' δ : ℝ) :
    psIdentityEpsilon R p_ij α_ij zeta0 σ_jj r_j δ_j' δ =
      if 0 < p_ij then
        Real.sqrt (2 * Real.log (1.25 * p_ij / (δ - p_ij * δ_j'))) *
          (α_ij * R / Real.sqrt (zeta0 + σ_jj ^ 2 - r_j))
      else 0 :=
  rfl

/-- Repaired node-identity privacy leakage parameter $\tilde{\epsilon}_{ij}^{(p,\mathrm{rep})}$ at
the parameter server, incorporating the variance-inflation term
$\frac{d}{2}\log\frac{\zeta_j^\circ + \sigma_{jj}^2 - r_j}
{\zeta_j^\circ + \sigma_{jj}^2 - r_j - \sigma_{ij}^2}$ when $\sigma_{ij} > 0$. -/
@[expose] noncomputable def psIdentityEpsilonRepaired (d : ℕ)
    (R p_ij α_ij σ_ij zeta0 σ_jj r_j δ_j' δ : ℝ) : ℝ :=
  if 0 < p_ij then
    psIdentityEpsilon R p_ij α_ij zeta0 σ_jj r_j δ_j' δ +
      ((d : ℝ) / 2) *
        Real.log ((zeta0 + σ_jj ^ 2 - r_j) / (zeta0 + σ_jj ^ 2 - r_j - σ_ij ^ 2))
  else 0

theorem psIdentityEpsilonRepaired_apply (d : ℕ)
    (R p_ij α_ij σ_ij zeta0 σ_jj r_j δ_j' δ : ℝ) :
    psIdentityEpsilonRepaired d R p_ij α_ij σ_ij zeta0 σ_jj r_j δ_j' δ =
      if 0 < p_ij then
        psIdentityEpsilon R p_ij α_ij zeta0 σ_jj r_j δ_j' δ +
          ((d : ℝ) / 2) *
            Real.log ((zeta0 + σ_jj ^ 2 - r_j) / (zeta0 + σ_jj ^ 2 - r_j - σ_ij ^ 2))
      else 0 :=
  rfl

/-- Local-data privacy leakage parameter $\tilde{\epsilon}_{ij}^{(d)}$ at the parameter server
from Theorem 4.5 (Equation (14)). -/
@[expose] noncomputable def psDataEpsilon (R p_ij α_ij zeta0 σ_jj r_j δ_j' δ : ℝ) : ℝ :=
  if 0 < p_ij then
    2 * Real.sqrt (2 * Real.log (1.25 * p_ij / (δ - p_ij * δ_j'))) *
      (α_ij * R / Real.sqrt (zeta0 + σ_jj ^ 2 - r_j))
  else 0

theorem psDataEpsilon_apply (R p_ij α_ij zeta0 σ_jj r_j δ_j' δ : ℝ) :
    psDataEpsilon R p_ij α_ij zeta0 σ_jj r_j δ_j' δ =
      if 0 < p_ij then
        2 * Real.sqrt (2 * Real.log (1.25 * p_ij / (δ - p_ij * δ_j'))) *
          (α_ij * R / Real.sqrt (zeta0 + σ_jj ^ 2 - r_j))
      else 0 :=
  rfl

private lemma psIdentityEpsilonRepaired_nonneg (d : ℕ)
    {R p_ij α_ij σ_ij zeta0 σ_jj r_j δ_j' δ : ℝ}
    (hR : 0 < R) (hα : 0 ≤ α_ij) (hres : σ_ij ^ 2 < zeta0 + σ_jj ^ 2 - r_j) :
    0 ≤ psIdentityEpsilonRepaired d R p_ij α_ij σ_ij zeta0 σ_jj r_j δ_j' δ := by
  rw [psIdentityEpsilonRepaired_apply]
  split_ifs with hp
  · have hv_rem : 0 < zeta0 + σ_jj ^ 2 - r_j - σ_ij ^ 2 := sub_pos.mpr hres
    have hrat : 1 ≤ (zeta0 + σ_jj ^ 2 - r_j) / (zeta0 + σ_jj ^ 2 - r_j - σ_ij ^ 2) :=
      (one_le_div hv_rem).mpr (by linarith [sq_nonneg σ_ij])
    have h1 : 0 ≤ psIdentityEpsilon R p_ij α_ij zeta0 σ_jj r_j δ_j' δ := by
      rw [psIdentityEpsilon_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hp)]
      exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (by positivity) (Real.sqrt_nonneg _))
    have h2 : 0 ≤ ((d : ℝ) / 2) *
        Real.log ((zeta0 + σ_jj ^ 2 - r_j) / (zeta0 + σ_jj ^ 2 - r_j - σ_ij ^ 2)) :=
      mul_nonneg (by positivity) (Real.log_nonneg hrat)
    linarith
  · exact le_rfl

private lemma psDataEpsilon_nonneg {R p_ij α_ij zeta0 σ_jj r_j δ_j' δ : ℝ}
    (hR : 0 < R) (hα : 0 ≤ α_ij) :
    0 ≤ psDataEpsilon R p_ij α_ij zeta0 σ_jj r_j δ_j' δ := by
  rw [psDataEpsilon_apply]
  split_ifs with hp
  · exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (div_nonneg (by positivity) (Real.sqrt_nonneg _))
  · exact le_rfl

private lemma measureReal_bernoulliMix_apply {α : Type*} [MeasurableSpace α]
    (P₀ P₁ : Measure α) [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : Set α) :
    (ENNReal.ofReal (1 - p) • P₀ + ENNReal.ofReal p • P₁).real E =
      (1 - p) * P₀.real E + p * P₁.real E := by
  have h0 : ENNReal.ofReal (1 - p) * P₀ E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₀ E)
  have h1 : ENNReal.ofReal p * P₁ E ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P₁ E)
  rw [measureReal_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add h0 h1, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp,
    measureReal_def, measureReal_def]

private lemma integrableOn_Ioc_measureReal_ge {Θ : Type*} [MeasurableSpace Θ]
    (P : Measure Θ) [IsProbabilityMeasure P] (u : Θ → ℝ) :
    IntegrableOn (fun t : ℝ ↦ P.real {x | t ≤ u x}) (Set.Ioc 0 1) := by
  have hant : Antitone (fun t : ℝ ↦ P.real {x | t ≤ u x}) := fun s t hst ↦
    measureReal_mono fun _ hx ↦ le_trans hst hx
  have hIoc_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩; simp [Real.volume_Ioc]
  exact Integrable.of_bound hant.measurable.aemeasurable.aestronglyMeasurable 1
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

private lemma measureReal_prod_le_of_forall {Θ₁ Θ₂ : Type*}
    [MeasurableSpace Θ₁] [MeasurableSpace Θ₂] {α₁ β₁ α₂ β₂ : ℝ}
    {P₁ Q₁ : Measure Θ₁} {P₂ Q₂ : Measure Θ₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    (hβ₂ : 0 ≤ β₂)
    (h₁ : ∀ {E : Set Θ₁}, MeasurableSet E → P₁.real E ≤ Real.exp α₁ * Q₁.real E + β₁)
    (h₂ : ∀ {E : Set Θ₂}, MeasurableSet E → P₂.real E ≤ Real.exp α₂ * Q₂.real E + β₂)
    {E : Set (Θ₁ × Θ₂)} (hE : MeasurableSet E) :
    (P₁.prod P₂).real E ≤ Real.exp (α₁ + α₂) * (Q₁.prod Q₂).real E + (β₁ + β₂) := by
  let a : Θ₁ → ℝ := fun x ↦ P₂.real (Prod.mk x ⁻¹' E)
  let b : Θ₁ → ℝ := fun x ↦ Q₂.real (Prod.mk x ⁻¹' E)
  let u : Θ₁ → ℝ := fun x ↦ min (Real.exp α₂ * b x) 1
  have ha_m : Measurable a := (measurable_measure_prodMk_left hE).ennreal_toReal
  have hb_m : Measurable b := (measurable_measure_prodMk_left hE).ennreal_toReal
  have hu_m : Measurable u := (hb_m.const_mul (Real.exp α₂)).min measurable_const
  have ha_le1 : ∀ x, a x ≤ 1 := fun _ ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hb_le1 : ∀ x, b x ≤ 1 := fun _ ↦
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hu_nn : ∀ x, 0 ≤ u x := fun _ ↦
    le_min (mul_nonneg (Real.exp_nonneg α₂) measureReal_nonneg) zero_le_one
  have hu_le1 : ∀ x, u x ≤ 1 := fun _ ↦ min_le_right _ _
  have ha_int : Integrable a P₁ :=
    Integrable.of_bound ha_m.aestronglyMeasurable 1
      (ae_of_all P₁ fun x ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact ha_le1 x)
  have hb_int : Integrable b Q₁ :=
    Integrable.of_bound hb_m.aestronglyMeasurable 1
      (ae_of_all Q₁ fun x ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact hb_le1 x)
  have hu_int_P : Integrable u P₁ :=
    Integrable.of_bound hu_m.aestronglyMeasurable 1
      (ae_of_all P₁ fun x ↦ by rw [Real.norm_of_nonneg (hu_nn x)]; exact hu_le1 x)
  have hu_int_Q : Integrable u Q₁ :=
    Integrable.of_bound hu_m.aestronglyMeasurable 1
      (ae_of_all Q₁ fun x ↦ by rw [Real.norm_of_nonneg (hu_nn x)]; exact hu_le1 x)
  have hprodP : (P₁.prod P₂).real E = ∫ x, a x ∂P₁ := by
    rw [measureReal_def, Measure.prod_apply hE,
      ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
        (ae_of_all P₁ fun _ ↦ measure_lt_top P₂ _)]
    rfl
  have hprodQ : (Q₁.prod Q₂).real E = ∫ x, b x ∂Q₁ := by
    rw [measureReal_def, Measure.prod_apply hE,
      ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
        (ae_of_all Q₁ fun _ ↦ measure_lt_top Q₂ _)]
    rfl
  have hau : ∀ x, a x ≤ u x + β₂ := fun x ↦ by
    dsimp only [u]
    rw [min_add]
    exact le_min (h₂ (measurable_prodMk_left hE))
      ((ha_le1 x).trans (le_add_of_nonneg_right hβ₂))
  have hvol_Ioc : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [measureReal_def, Real.volume_Ioc]
  have hIoc_fin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    refine ⟨?_⟩; simp [Real.volume_Ioc]
  have hSlice :
      ∫ t in Set.Ioc (0 : ℝ) 1, P₁.real {x | t ≤ u x} ≤
        Real.exp α₁ * (∫ t in Set.Ioc (0 : ℝ) 1, Q₁.real {x | t ≤ u x}) + β₁ := by
    calc
      ∫ t in Set.Ioc (0 : ℝ) 1, P₁.real {x | t ≤ u x}
          ≤ ∫ t in Set.Ioc (0 : ℝ) 1, (Real.exp α₁ * Q₁.real {x | t ≤ u x} + β₁) :=
        integral_mono (integrableOn_Ioc_measureReal_ge P₁ u)
          (((integrableOn_Ioc_measureReal_ge Q₁ u).const_mul (Real.exp α₁)).add
            (integrable_const β₁))
          fun t ↦ h₁ (measurableSet_le measurable_const hu_m)
      _ = Real.exp α₁ * (∫ t in Set.Ioc (0 : ℝ) 1, Q₁.real {x | t ≤ u x}) + β₁ := by
        rw [integral_add ((integrableOn_Ioc_measureReal_ge Q₁ u).const_mul (Real.exp α₁))
          (integrable_const β₁), integral_const_mul, integral_const β₁, smul_eq_mul,
          hvol_Ioc, one_mul]
  rw [hprodP, hprodQ]
  calc
    ∫ x, a x ∂P₁ ≤ ∫ x, (u x + β₂) ∂P₁ :=
      integral_mono ha_int (hu_int_P.add (integrable_const β₂)) hau
    _ = (∫ x, u x ∂P₁) + β₂ := by
      rw [integral_add hu_int_P (integrable_const β₂), integral_const β₂, smul_eq_mul,
        probReal_univ, one_mul]
    _ = (∫ t in Set.Ioc (0 : ℝ) 1, P₁.real {x | t ≤ u x}) + β₂ := by
      rw [hu_int_P.integral_eq_integral_Ioc_meas_le (ae_of_all P₁ hu_nn) (ae_of_all P₁ hu_le1)]
    _ ≤ (Real.exp α₁ * (∫ t in Set.Ioc (0 : ℝ) 1, Q₁.real {x | t ≤ u x}) + β₁) + β₂ := by
      linarith [hSlice]
    _ = Real.exp α₁ * (∫ x, u x ∂Q₁) + (β₁ + β₂) := by
      rw [← hu_int_Q.integral_eq_integral_Ioc_meas_le (ae_of_all Q₁ hu_nn) (ae_of_all Q₁ hu_le1)]
      ring
    _ ≤ Real.exp α₁ * (Real.exp α₂ * ∫ x, b x ∂Q₁) + (β₁ + β₂) := by
      have hmul := mul_le_mul_of_nonneg_left
        (integral_mono hu_int_Q (hb_int.const_mul (Real.exp α₂)) fun x ↦ min_le_left _ _)
        (Real.exp_nonneg α₁)
      rw [integral_const_mul] at hmul
      linarith
    _ = Real.exp (α₁ + α₂) * (∫ x, b x ∂Q₁) + (β₁ + β₂) := by
      rw [← mul_assoc, ← Real.exp_add]

private lemma measureReal_pi_le_of_forall {n : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (μ ν : Fin n → Measure Θ) (ε δ : Fin n → ℝ) (J : Finset (Fin n))
    (hP : ∀ j, IsProbabilityMeasure (μ j))
    (hQ : ∀ j, IsProbabilityMeasure (ν j))
    (hδ : ∀ j ∈ J, 0 ≤ δ j)
    (h : ∀ j ∈ J, ∀ {E : Set Θ}, MeasurableSet E →
      (μ j).real E ≤ Real.exp (ε j) * (ν j).real E + δ j)
    {E : Set (J → Θ)} (hE : MeasurableSet E) :
    (Measure.pi fun j : J ↦ μ j.1).real E ≤
      Real.exp (∑ j ∈ J, ε j) * (Measure.pi fun j : J ↦ ν j.1).real E + ∑ j ∈ J, δ j := by
  induction J using Finset.induction_on with
  | empty =>
    let x₀ : (∅ : Finset (Fin n)) → Θ := isEmptyElim
    rw [Measure.pi_of_empty _ x₀, Measure.pi_of_empty _ x₀, Finset.sum_empty, Finset.sum_empty,
      Real.exp_zero, one_mul, add_zero]
  | @insert a s ha ih =>
    have hdisj : Disjoint ({a} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr ha
    have hPs : ∀ j : s, IsProbabilityMeasure (μ j.1) := fun j ↦ hP j.1
    have hQs : ∀ j : s, IsProbabilityMeasure (ν j.1) := fun j ↦ hQ j.1
    have hP1 : ∀ j : ({a} : Finset (Fin n)), IsProbabilityMeasure (μ j.1) := fun j ↦ hP j.1
    have hQ1 : ∀ j : ({a} : Finset (Fin n)), IsProbabilityMeasure (ν j.1) := fun j ↦ hQ j.1
    let e₁ : (∀ j : ({a} : Finset (Fin n)), Θ) ≃ᵐ Θ :=
      MeasurableEquiv.piUnique (fun _ : ({a} : Finset (Fin n)) ↦ Θ)
    let e₂ :
        ((∀ j : ({a} : Finset (Fin n)), Θ) × (∀ j : s, Θ)) ≃ᵐ
          (∀ j : ↥(({a} : Finset (Fin n)) ∪ s), Θ) :=
      MeasurableEquiv.piFinsetUnion (fun _ : Fin n ↦ Θ) hdisj
    have hmpP₂ : MeasurePreserving e₂
        ((Measure.pi fun j : ({a} : Finset (Fin n)) ↦ μ j.1).prod
          (Measure.pi fun j : s ↦ μ j.1))
        (Measure.pi fun j : ↥(({a} : Finset (Fin n)) ∪ s) ↦ μ j.1) :=
      measurePreserving_piFinsetUnion hdisj (fun j ↦ μ j)
    have hmpQ₂ : MeasurePreserving e₂
        ((Measure.pi fun j : ({a} : Finset (Fin n)) ↦ ν j.1).prod
          (Measure.pi fun j : s ↦ ν j.1))
        (Measure.pi fun j : ↥(({a} : Finset (Fin n)) ∪ s) ↦ ν j.1) :=
      measurePreserving_piFinsetUnion hdisj (fun j ↦ ν j)
    have hmpP₁ : MeasurePreserving e₁
        (Measure.pi fun j : ({a} : Finset (Fin n)) ↦ μ j.1)
        (μ (default : ({a} : Finset (Fin n))).1) :=
      measurePreserving_piUnique (fun j : ({a} : Finset (Fin n)) ↦ μ j.1)
    have hmpQ₁ : MeasurePreserving e₁
        (Measure.pi fun j : ({a} : Finset (Fin n)) ↦ ν j.1)
        (ν (default : ({a} : Finset (Fin n))).1) :=
      measurePreserving_piUnique (fun j : ({a} : Finset (Fin n)) ↦ ν j.1)
    have h1_bound :
        ∀ {A : Set (∀ j : ({a} : Finset (Fin n)), Θ)}, MeasurableSet A →
          (Measure.pi fun j : ({a} : Finset (Fin n)) ↦ μ j.1).real A ≤
            Real.exp (ε a) *
              (Measure.pi fun j : ({a} : Finset (Fin n)) ↦ ν j.1).real A + δ a := by
      intro A hA
      have hA' : MeasurableSet (e₁.symm ⁻¹' A) := e₁.symm.measurable hA
      have hmapP :
          (Measure.pi fun j : ({a} : Finset (Fin n)) ↦ μ j.1).real A =
            (μ a).real (e₁.symm ⁻¹' A) := by
        have heq : (μ (default : ({a} : Finset (Fin n))).1) = μ a := rfl
        rw [measureReal_def, measureReal_def, ← heq, ← hmpP₁.map_eq,
          Measure.map_apply e₁.measurable hA']
        congr 2; ext y; simp [MeasurableEquiv.symm_apply_apply]
      have hmapQ :
          (Measure.pi fun j : ({a} : Finset (Fin n)) ↦ ν j.1).real A =
            (ν a).real (e₁.symm ⁻¹' A) := by
        have heq : (ν (default : ({a} : Finset (Fin n))).1) = ν a := rfl
        rw [measureReal_def, measureReal_def, ← heq, ← hmpQ₁.map_eq,
          Measure.map_apply e₁.measurable hA']
        congr 2; ext y; simp [MeasurableEquiv.symm_apply_apply]
      rw [hmapP, hmapQ]
      exact h a (Finset.mem_insert_self a s) hA'
    have hsum_s_nn : 0 ≤ ∑ j ∈ s, δ j :=
      Finset.sum_nonneg fun j hj ↦ hδ j (Finset.mem_insert_of_mem hj)
    have hunion_eq : insert a s = ({a} : Finset (Fin n)) ∪ s := (Finset.singleton_union a s).symm
    revert E hE
    rw [hunion_eq]
    intro E hE
    have hprod_bound := measureReal_prod_le_of_forall hsum_s_nn h1_bound
      (fun {B} hB ↦ ih (fun j hj ↦ hδ j (Finset.mem_insert_of_mem hj))
        (fun j hj {F} hF ↦ h j (Finset.mem_insert_of_mem hj) hF) hB)
      (e₂.measurable hE)
    have hleft :
        (Measure.pi fun j : ↥(({a} : Finset (Fin n)) ∪ s) ↦ μ j.1).real E =
          ((Measure.pi fun j : ({a} : Finset (Fin n)) ↦ μ j.1).prod
            (Measure.pi fun j : s ↦ μ j.1)).real (e₂ ⁻¹' E) := by
      rw [measureReal_def, measureReal_def, ← hmpP₂.map_eq, Measure.map_apply e₂.measurable hE]
    have hright :
        ((Measure.pi fun j : ({a} : Finset (Fin n)) ↦ ν j.1).prod
          (Measure.pi fun j : s ↦ ν j.1)).real (e₂ ⁻¹' E) =
          (Measure.pi fun j : ↥(({a} : Finset (Fin n)) ∪ s) ↦ ν j.1).real E := by
      rw [measureReal_def, measureReal_def, ← hmpQ₂.map_eq, Measure.map_apply e₂.measurable hE]
    rw [hleft, ← hright, Finset.sum_union hdisj, Finset.sum_singleton,
      Finset.sum_union hdisj, Finset.sum_singleton]
    exact hprod_bound

/-- Single-relay parameter-server node-identity protection (repaired): for relay $j \ne i$,
conditioning on relay $j$'s transmission ($p_j \in [0, 1]$), the PS output
$y_j = \tau_j \tilde{x}_j$ satisfies the $(\tilde{\epsilon}_{ij}^{(p,\mathrm{rep})}, p_j \delta)$
privacy bound against removing node $i$. -/
theorem measureReal_psSingleWithoutLaw_le_repaired {n d : ℕ} {i j : Fin n} (hij : i ≠ j)
    {R : ℝ} (hR : 0 < R) (p_node : Fin n → ℝ) (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hxi : ‖x i‖ ≤ R)
    (hpj0 : 0 ≤ p_node j) (hpj1 : p_node j ≤ 1)
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (hAij : 0 ≤ A i j) {r_j δ_j' δ : ℝ}
    (hres : σ i j ^ 2 < (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) + σ j j ^ 2 - r_j)
    (hδj'0 : 0 ≤ δ_j') (hδ0 : 0 < δ)
    (hδ_lower : p i j * δ_j' < δ) (hδ_upper : δ ≤ p i j)
    (hconc : (∑ s ∈ (Finset.univ.erase j).powerset with
        i ∈ s ∧ r_j < |(∑ k ∈ s, σ k j ^ 2) - (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2)|,
      subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) ≤ p i j * δ_j')
    (hε1 : psIdentityEpsilon R (p i j) (A i j)
      (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) r_j δ_j' δ ≤ 1)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    (psSingleWithoutLaw p_node p A σ x j i).real E ≤
      Real.exp (psIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j)
        (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) r_j δ_j' δ) *
        (psSingleLaw p_node p A σ x j).real E + p_node j * δ := by
  have _ := isProbabilityMeasure_relayOutputWithoutLaw hp0 hp1 A σ x i
  have _ := isProbabilityMeasure_relayOutputLaw hp0 hp1 A σ x
  have hiS : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  set zeta0 : ℝ := ∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2
  rcases eq_or_lt_of_le (hp0 i hiS) with hp_zero | hp_pos
  · linarith [mul_nonneg hp_zero.le hδj'0]
  · set δ_p : ℝ := δ / p i j - δ_j'
    have hδp0 : 0 < δ_p := by
      have : δ_j' < δ / p i j := (lt_div_iff₀ hp_pos).mpr (by linarith)
      linarith
    have hδp1 : δ_p ≤ 1 := by
      have : δ / p i j ≤ 1 := (div_le_one hp_pos).mpr hδ_upper
      linarith
    have hratio_eq : 1.25 / δ_p = 1.25 * p i j / (δ - p i j * δ_j') := by
      simp only [δ_p]; field_simp [hp_pos.ne']
    have heps0_eq :
        relayIdentityEpsilon R (p i j) (A i j) (zeta0 + σ j j ^ 2) r_j δ_p =
          psIdentityEpsilon R (p i j) (A i j) zeta0 (σ j j) r_j δ_j' δ := by
      rw [relayIdentityEpsilon_apply, psIdentityEpsilon_apply,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos), hratio_eq]
    have hepsRep_eq :
        relayIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j) (zeta0 + σ j j ^ 2) r_j δ_p =
          psIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j) zeta0 (σ j j) r_j δ_j' δ := by
      rw [relayIdentityEpsilonRepaired_apply, psIdentityEpsilonRepaired_apply,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos), heps0_eq]
    have hlift_p0 : ∀ k' ∈ Finset.univ.erase j.castSucc,
        0 ≤ pLift p j k' j.castSucc := by
      intro k' hk'
      induction k' using Fin.lastCases with
      | last => simp [pLift]
      | cast k =>
        have hkj : k ≠ j := by
          intro heq; subst heq; simp at hk'
        simp only [pLift, Fin.lastCases_castSucc]
        exact hp0 k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    have hlift_p1 : ∀ k' ∈ Finset.univ.erase j.castSucc,
        pLift p j k' j.castSucc ≤ 1 := by
      intro k' hk'
      induction k' using Fin.lastCases with
      | last => simp [pLift]
      | cast k =>
        have hkj : k ≠ j := by
          intro heq; subst heq; simp at hk'
        simp only [pLift, Fin.lastCases_castSucc]
        exact hp1 k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    have hxi' : ‖xLift x j i.castSucc‖ ≤ R := by
      simp only [xLift, Fin.lastCases_castSucc]; exact hxi
    have hres' :
        aLift σ j i.castSucc j.castSucc ^ 2 <
          (∑ k' ∈ Finset.univ.erase j.castSucc,
            pLift p j k' j.castSucc * aLift σ j k' j.castSucc ^ 2) - r_j := by
      rw [zeta0_lift_eq]; simp only [aLift, Fin.lastCases_castSucc]; exact hres
    have hconc' :
        (∑ T ∈ (Finset.univ.erase j.castSucc).powerset with
            i.castSucc ∈ T ∧ r_j < |(∑ k' ∈ T, aLift σ j k' j.castSucc ^ 2) -
              (∑ k' ∈ Finset.univ.erase j.castSucc,
                pLift p j k' j.castSucc * aLift σ j k' j.castSucc ^ 2)|,
          subsetProb (Finset.univ.erase j.castSucc) (fun k' ↦ pLift p j k' j.castSucc) T) ≤
          p i j * δ_j' := by
      rw [bad_sum_lift_eq p σ i j r_j]
      exact hconc
    have hε1' :
        relayIdentityEpsilon R (pLift p j i.castSucc j.castSucc)
          (aLift A j i.castSucc j.castSucc)
          (∑ k' ∈ Finset.univ.erase j.castSucc,
            pLift p j k' j.castSucc * aLift σ j k' j.castSucc ^ 2) r_j δ_p ≤ 1 := by
      rw [zeta0_lift_eq]
      simp only [pLift, aLift, Fin.lastCases_castSucc]
      rw [heps0_eq]
      exact hε1
    have hout_bound :
        (relayOutputWithoutLaw p A σ x j i).real E ≤
          Real.exp (psIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j)
            zeta0 (σ j j) r_j δ_j' δ) *
            (relayOutputLaw p A σ x j).real E + δ := by
      have hAij' : 0 ≤ aLift A j i.castSucc j.castSucc := by
        simp only [aLift, Fin.lastCases_castSucc]; exact hAij
      have hmain := measureReal_relayAggregateWithoutLaw_le_repaired
        (i := i.castSucc) (j := j.castSucc) (Fin.castSucc_inj.ne.mpr hij) hR
        (pLift p j) (aLift A j) (aLift σ j) (xLift x j) hxi' hlift_p0 hlift_p1
        hAij' hres' hδp0 hδp1 (mul_nonneg hp_pos.le hδj'0)
        hconc' hε1' hE
      rw [relayAggregateWithoutLaw_lift_eq p A σ x j i,
        relayAggregateLaw_lift_eq p A σ x j, zeta0_lift_eq] at hmain
      simp only [pLift, aLift, Fin.lastCases_castSucc] at hmain
      rw [hepsRep_eq] at hmain
      have hslack : p i j * δ_p + p i j * δ_j' = δ := by
        simp only [δ_p]; field_simp [hp_pos.ne']; ring
      linarith
    have hheps_nn :
        0 ≤ psIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j)
          zeta0 (σ j j) r_j δ_j' δ :=
      psIdentityEpsilonRepaired_nonneg d hR hAij hres
    have hexp_ge1 : 1 ≤ Real.exp (psIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j)
        zeta0 (σ j j) r_j δ_j' δ) := Real.one_le_exp hheps_nn
    rw [psSingleWithoutLaw_apply, psSingleLaw_apply,
      measureReal_bernoulliMix_apply _ _ hpj0 hpj1,
      measureReal_bernoulliMix_apply _ _ hpj0 hpj1]
    have hdirac_nn : 0 ≤ (1 - p_node j) * (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).real E :=
      mul_nonneg (sub_nonneg.mpr hpj1) measureReal_nonneg
    nlinarith

/-- **Theorem 4.5 (node-identity protection, amended)**:
across any finite family $J \subseteq [n] \setminus \{i\}$ of independent relays observed by the
parameter server, the joint output $\{y_j\}_{j \in J}$ satisfies
$\Pr(\{y_j^{(-i)}\}_{j \in J} \in E) \le
\exp(\sum_{j \in J} \tilde{\epsilon}_{ij}^{(p,\mathrm{rep})}) \Pr(\{y_j\}_{j \in J} \in E) +
\delta \sum_{j \in J} p_j$. -/
theorem measureReal_psJointWithoutLaw_le_repaired {n d : ℕ} {i : Fin n}
    (J : Finset (Fin n)) (hJ : ∀ j ∈ J, i ≠ j)
    {R : ℝ} (hR : 0 < R) (p_node : Fin n → ℝ) (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hxi : ‖x i‖ ≤ R)
    (hpj0 : ∀ j ∈ J, 0 ≤ p_node j) (hpj1 : ∀ j ∈ J, p_node j ≤ 1)
    (hp0 : ∀ j ∈ J, ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ j ∈ J, ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (hAij : ∀ j ∈ J, 0 ≤ A i j)
    (r δ' : Fin n → ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hres : ∀ j ∈ J,
      σ i j ^ 2 < (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) + σ j j ^ 2 - r j)
    (hδ'0 : ∀ j ∈ J, 0 ≤ δ' j)
    (hδ_lower : ∀ j ∈ J, p i j * δ' j < δ)
    (hδ_upper : ∀ j ∈ J, δ ≤ p i j)
    (hconc : ∀ j ∈ J,
      (∑ s ∈ (Finset.univ.erase j).powerset with
          i ∈ s ∧ r j < |(∑ k ∈ s, σ k j ^ 2) -
            (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2)|,
        subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) ≤ p i j * δ' j)
    (hε1 : ∀ j ∈ J,
      psIdentityEpsilon R (p i j) (A i j)
        (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) (r j) (δ' j) δ ≤ 1)
    {E : Set (J → EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    (psJointWithoutLaw J p_node p A σ x i).real E ≤
      Real.exp (∑ j ∈ J, psIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j)
        (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) (r j) (δ' j) δ) *
        (psJointLaw J p_node p A σ x).real E + δ * ∑ j ∈ J, p_node j := by
  rw [psJointWithoutLaw_apply, psJointLaw_apply]
  classical
  let μ : Fin n → Measure (EuclideanSpace ℝ (Fin d)) := fun j ↦
    if hj : j ∈ J then psSingleWithoutLaw p_node p A σ x j i else Measure.dirac 0
  let ν : Fin n → Measure (EuclideanSpace ℝ (Fin d)) := fun j ↦
    if hj : j ∈ J then psSingleLaw p_node p A σ x j else Measure.dirac 0
  have hpi_μ :
      (Measure.pi fun j : J ↦ psSingleWithoutLaw p_node p A σ x j.1 i) =
        Measure.pi fun j : J ↦ μ j.1 := by
    congr 1; ext j; simp [μ, j.2]
  have hpi_ν :
      (Measure.pi fun j : J ↦ psSingleLaw p_node p A σ x j.1) =
        Measure.pi fun j : J ↦ ν j.1 := by
    congr 1; ext j; simp [ν, j.2]
  rw [hpi_μ, hpi_ν]
  have hcomp := measureReal_pi_le_of_forall μ ν
    (fun j ↦ psIdentityEpsilonRepaired d R (p i j) (A i j) (σ i j)
      (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) (r j) (δ' j) δ)
    (fun j ↦ p_node j * δ) J
    (fun j ↦ by
      dsimp only [μ]; split_ifs with hj
      · exact isProbabilityMeasure_psSingleWithoutLaw (hpj0 j hj) (hpj1 j hj)
          (hp0 j hj) (hp1 j hj) A σ x i
      · infer_instance)
    (fun j ↦ by
      dsimp only [ν]; split_ifs with hj
      · exact isProbabilityMeasure_psSingleLaw (hpj0 j hj) (hpj1 j hj)
          (hp0 j hj) (hp1 j hj) A σ x
      · infer_instance)
    (fun j hj ↦ mul_nonneg (hpj0 j hj) hδ0.le)
    (fun j hj {F} hF ↦ by
      simp only [μ, ν, hj, ↓reduceDIte]
      exact measureReal_psSingleWithoutLaw_le_repaired (hJ j hj) hR p_node p A σ x
        hxi (hpj0 j hj) (hpj1 j hj) (hp0 j hj) (hp1 j hj) (hAij j hj)
        (hres j hj) (hδ'0 j hj) hδ0 (hδ_lower j hj) (hδ_upper j hj)
        (hconc j hj) (hε1 j hj) hF)
    hE
  have hsum_del : (∑ j ∈ J, p_node j * δ) = δ * ∑ j ∈ J, p_node j := by
    rw [← Finset.sum_mul, mul_comm]
  rwa [hsum_del] at hcomp

/-- Single-relay parameter-server local-data protection: perturbing node $i$'s local vector from
$u \in \mathbb{B}_d(R)$ to $u' \in \mathbb{B}_d(R)$ leaves $y_j$
$(\tilde{\epsilon}_{ij}^{(d)}, p_j \delta)$-approximately indistinguishable. -/
theorem isApproxIndistinguishable_psSingle_data {n d : ℕ} {i j : Fin n} (hij : i ≠ j)
    {R : ℝ} (hR : 0 < R) (p_node : Fin n → ℝ) (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {u u' : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ R) (hu' : ‖u'‖ ≤ R)
    (hpj0 : 0 ≤ p_node j) (hpj1 : p_node j ≤ 1)
    (hp0 : ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (hAij : 0 ≤ A i j) {r_j δ_j' δ : ℝ}
    (hres : 0 < (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) + σ j j ^ 2 - r_j)
    (hδj'0 : 0 ≤ δ_j') (hδ0 : 0 < δ)
    (hδ_lower : p i j * δ_j' < δ) (hδ_upper : δ ≤ p i j)
    (hconc : (∑ s ∈ (Finset.univ.erase j).powerset with
        i ∈ s ∧ r_j < |(∑ k ∈ s, σ k j ^ 2) - (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2)|,
      subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) ≤ p i j * δ_j')
    (hε1 : psDataEpsilon R (p i j) (A i j)
      (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) r_j δ_j' δ ≤ 1) :
    IsApproxIndistinguishable
      (psDataEpsilon R (p i j) (A i j)
        (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) r_j δ_j' δ)
      (p_node j * δ)
      (psSingleLaw p_node p A σ (Function.update x i u) j)
      (psSingleLaw p_node p A σ (Function.update x i u') j) := by
  have _ := isProbabilityMeasure_relayOutputLaw hp0 hp1 A σ (Function.update x i u)
  have _ := isProbabilityMeasure_relayOutputLaw hp0 hp1 A σ (Function.update x i u')
  have hiS : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  set zeta0 : ℝ := ∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2
  rcases eq_or_lt_of_le (hp0 i hiS) with hp_zero | hp_pos
  · linarith [mul_nonneg hp_zero.le hδj'0]
  · set δ_d : ℝ := δ / p i j - δ_j'
    have hδd0 : 0 < δ_d := by
      have : δ_j' < δ / p i j := (lt_div_iff₀ hp_pos).mpr (by linarith)
      linarith
    have hδd1 : δ_d ≤ 1 := by
      have : δ / p i j ≤ 1 := (div_le_one hp_pos).mpr hδ_upper
      linarith
    have hratio_eq : 1.25 / δ_d = 1.25 * p i j / (δ - p i j * δ_j') := by
      simp only [δ_d]; field_simp [hp_pos.ne']
    have hepsD_eq :
        relayDataEpsilon R (p i j) (A i j) (zeta0 + σ j j ^ 2) r_j δ_d =
          psDataEpsilon R (p i j) (A i j) zeta0 (σ j j) r_j δ_j' δ := by
      rw [relayDataEpsilon_apply, psDataEpsilon_apply,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hp_pos), hratio_eq]
    have hlift_p0 : ∀ k' ∈ Finset.univ.erase j.castSucc,
        0 ≤ pLift p j k' j.castSucc := by
      intro k' hk'
      induction k' using Fin.lastCases with
      | last => simp [pLift]
      | cast k =>
        have hkj : k ≠ j := by
          intro heq; subst heq; simp at hk'
        simp only [pLift, Fin.lastCases_castSucc]
        exact hp0 k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    have hlift_p1 : ∀ k' ∈ Finset.univ.erase j.castSucc,
        pLift p j k' j.castSucc ≤ 1 := by
      intro k' hk'
      induction k' using Fin.lastCases with
      | last => simp [pLift]
      | cast k =>
        have hkj : k ≠ j := by
          intro heq; subst heq; simp at hk'
        simp only [pLift, Fin.lastCases_castSucc]
        exact hp1 k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
    have hupd_eq : ∀ v : EuclideanSpace ℝ (Fin d),
        Function.update (xLift x j) i.castSucc v = xLift (Function.update x i v) j := by
      intro v
      funext k'
      induction k' using Fin.lastCases with
      | last =>
        rw [Function.update_of_ne (Fin.castSucc_ne_last i).symm]
        simp [xLift, Function.update_of_ne hij.symm]
      | cast k =>
        by_cases hki : k = i
        · subst hki; simp [xLift]
        · simp [xLift, Fin.castSucc_inj, hki]
    have hres' :
        0 < (∑ k' ∈ Finset.univ.erase j.castSucc,
          pLift p j k' j.castSucc * aLift σ j k' j.castSucc ^ 2) - r_j := by
      rw [zeta0_lift_eq]; exact hres
    have hconc' :
        (∑ T ∈ (Finset.univ.erase j.castSucc).powerset with
            i.castSucc ∈ T ∧ r_j < |(∑ k' ∈ T, aLift σ j k' j.castSucc ^ 2) -
              (∑ k' ∈ Finset.univ.erase j.castSucc,
                pLift p j k' j.castSucc * aLift σ j k' j.castSucc ^ 2)|,
          subsetProb (Finset.univ.erase j.castSucc) (fun k' ↦ pLift p j k' j.castSucc) T) ≤
          p i j * δ_j' := by
      rw [bad_sum_lift_eq p σ i j r_j]
      exact hconc
    have hε1' :
        relayDataEpsilon R (pLift p j i.castSucc j.castSucc)
          (aLift A j i.castSucc j.castSucc)
          (∑ k' ∈ Finset.univ.erase j.castSucc,
            pLift p j k' j.castSucc * aLift σ j k' j.castSucc ^ 2) r_j δ_d ≤ 1 := by
      rw [zeta0_lift_eq]
      simp only [pLift, aLift, Fin.lastCases_castSucc]
      rw [hepsD_eq]
      exact hε1
    have hout_bound :
        ∀ {w w' : EuclideanSpace ℝ (Fin d)}, ‖w‖ ≤ R → ‖w'‖ ≤ R →
          ∀ {E : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet E →
            (relayOutputLaw p A σ (Function.update x i w) j).real E ≤
              Real.exp (psDataEpsilon R (p i j) (A i j) zeta0 (σ j j) r_j δ_j' δ) *
                (relayOutputLaw p A σ (Function.update x i w') j).real E + δ := by
      intro w w' hw hw' E hE
      have hAij' : 0 ≤ aLift A j i.castSucc j.castSucc := by
        simp only [aLift, Fin.lastCases_castSucc]; exact hAij
      have hmain := isApproxIndistinguishable_relayData
        (i := i.castSucc) (j := j.castSucc) (Fin.castSucc_inj.ne.mpr hij) hR
        (pLift p j) (aLift A j) (aLift σ j) (xLift x j) hw hw' hlift_p0 hlift_p1
        hAij' hres' hδd0 hδd1 (mul_nonneg hp_pos.le hδj'0)
        hconc' hε1' hE
      rw [hupd_eq w, hupd_eq w', relayAggregateLaw_lift_eq, relayAggregateLaw_lift_eq,
        zeta0_lift_eq] at hmain
      simp only [pLift, aLift, Fin.lastCases_castSucc] at hmain
      rw [hepsD_eq] at hmain
      have hslack : p i j * δ_d + p i j * δ_j' = δ := by
        simp only [δ_d]; field_simp [hp_pos.ne']; ring
      linarith
    have heps_nn : 0 ≤ psDataEpsilon R (p i j) (A i j) zeta0 (σ j j) r_j δ_j' δ :=
      psDataEpsilon_nonneg hR hAij
    rw [psSingleLaw_apply, psSingleLaw_apply]
    conv_lhs => rw [add_comm]
    conv_rhs => rw [add_comm]
    refine isApproxIndistinguishable_bernoulliMix rfl hpj0 hpj1 heps_nn ?_
    rw [isApproxIndistinguishable_iff_forall]
    intro E hE
    exact ⟨hout_bound hu hu' hE, hout_bound hu' hu hE⟩

/-- **Theorem 4.5 (local-data protection)**:
across any finite family $J \subseteq [n] \setminus \{i\}$ of independent relays observed by the
parameter server, perturbing node $i$'s local vector from $u \in \mathbb{B}_d(R)$ to
$u' \in \mathbb{B}_d(R)$ leaves $\{y_j\}_{j \in J}$
$(\sum_{j \in J} \tilde{\epsilon}_{ij}^{(d)},\, \delta \sum_{j \in J} p_j)$-approximately
indistinguishable. -/
theorem isApproxIndistinguishable_psJoint_data {n d : ℕ} {i : Fin n}
    (J : Finset (Fin n)) (hJ : ∀ j ∈ J, i ≠ j)
    {R : ℝ} (hR : 0 < R) (p_node : Fin n → ℝ) (p A σ : Fin n → Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    {u u' : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ R) (hu' : ‖u'‖ ≤ R)
    (hpj0 : ∀ j ∈ J, 0 ≤ p_node j) (hpj1 : ∀ j ∈ J, p_node j ≤ 1)
    (hp0 : ∀ j ∈ J, ∀ k ∈ Finset.univ.erase j, 0 ≤ p k j)
    (hp1 : ∀ j ∈ J, ∀ k ∈ Finset.univ.erase j, p k j ≤ 1)
    (hAij : ∀ j ∈ J, 0 ≤ A i j)
    (r δ' : Fin n → ℝ) {δ : ℝ} (hδ0 : 0 < δ)
    (hres : ∀ j ∈ J,
      0 < (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) + σ j j ^ 2 - r j)
    (hδ'0 : ∀ j ∈ J, 0 ≤ δ' j)
    (hδ_lower : ∀ j ∈ J, p i j * δ' j < δ)
    (hδ_upper : ∀ j ∈ J, δ ≤ p i j)
    (hconc : ∀ j ∈ J,
      (∑ s ∈ (Finset.univ.erase j).powerset with
          i ∈ s ∧ r j < |(∑ k ∈ s, σ k j ^ 2) -
            (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2)|,
        subsetProb (Finset.univ.erase j) (fun k ↦ p k j) s) ≤ p i j * δ' j)
    (hε1 : ∀ j ∈ J,
      psDataEpsilon R (p i j) (A i j)
        (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) (r j) (δ' j) δ ≤ 1) :
    IsApproxIndistinguishable
      (∑ j ∈ J, psDataEpsilon R (p i j) (A i j)
        (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) (r j) (δ' j) δ)
      (δ * ∑ j ∈ J, p_node j)
      (psJointLaw J p_node p A σ (Function.update x i u))
      (psJointLaw J p_node p A σ (Function.update x i u')) := by
  have hProbU : ∀ j : J,
      IsProbabilityMeasure (psSingleLaw p_node p A σ (Function.update x i u) j.1) :=
    fun j ↦ isProbabilityMeasure_psSingleLaw (hpj0 j.1 j.2) (hpj1 j.1 j.2)
      (hp0 j.1 j.2) (hp1 j.1 j.2) A σ (Function.update x i u)
  have hProbU' : ∀ j : J,
      IsProbabilityMeasure (psSingleLaw p_node p A σ (Function.update x i u') j.1) :=
    fun j ↦ isProbabilityMeasure_psSingleLaw (hpj0 j.1 j.2) (hpj1 j.1 j.2)
      (hp0 j.1 j.2) (hp1 j.1 j.2) A σ (Function.update x i u')
  have hcomp := IsApproxIndistinguishable.pi_of_isProbabilityMeasure hProbU hProbU'
    fun j : J ↦ isApproxIndistinguishable_psSingle_data (hJ j.1 j.2) hR p_node p A σ x
      hu hu' (hpj0 j.1 j.2) (hpj1 j.1 j.2) (hp0 j.1 j.2) (hp1 j.1 j.2) (hAij j.1 j.2)
      (hres j.1 j.2) (hδ'0 j.1 j.2) hδ0 (hδ_lower j.1 j.2) (hδ_upper j.1 j.2)
      (hconc j.1 j.2) (hε1 j.1 j.2)
  rw [psJointLaw_apply, psJointLaw_apply]
  have hsum_eps :
      (∑ j : J, psDataEpsilon R (p i j.1) (A i j.1)
        (∑ k ∈ Finset.univ.erase j.1, p k j.1 * σ k j.1 ^ 2) (σ j.1 j.1) (r j.1) (δ' j.1) δ) =
      ∑ j ∈ J, psDataEpsilon R (p i j) (A i j)
        (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) (r j) (δ' j) δ :=
    Finset.sum_coe_sort J (fun j ↦ psDataEpsilon R (p i j) (A i j)
      (∑ k ∈ Finset.univ.erase j, p k j * σ k j ^ 2) (σ j j) (r j) (δ' j) δ)
  have hsum_del : (∑ j : J, p_node j.1 * δ) = δ * ∑ j ∈ J, p_node j := by
    rw [Finset.sum_coe_sort J (fun j ↦ p_node j * δ), ← Finset.sum_mul, mul_comm]
  rwa [hsum_eps, hsum_del] at hcomp

end Papers.arxiv_2406_03766
