module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Pollyceno, Anubhav Chaturvedi,
   Chithra Raj, Pedro R. Dieguez, Marcin Pawłowski, "Security of device-independent quantum key
   distribution via monogamy relations from multipartite information causality",
   arXiv:2405.20115 (v1), https://arxiv.org/abs/2405.20115, DOI:
   https://doi.org/10.1103/jnng-m87v. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.InformationTheory.Entropy.SourceCoding

/-!
# Generalized Bipartite and Multipartite Information Causality Criteria

Base-$2$ mutual information and conditional mutual information calculus on finite discrete random
variables, proof of the repaired generalized bipartite $\mathcal{IC}$ criterion for arbitrary
input length alongside its heterogeneous $n = 2$ specialization, counterexample to the published
typo missing $H(X_1)$ under all standing $(2 \mapsto 1)$ RAC hypotheses, inductive proof of the
subadditivity chain-rule lower bound, proof of the per-sender and summed multipartite
$\mathcal{IC}$ criteria from data processing, no-signaling/input independence, and channel Markov
shielding, counterexample to the unsummed-$k$ typo on the right-hand side of the printed
multipartite criterion, and counterexample showing sharpness of cross-sender input independence.
All results use standard Lean axioms.

## Main declarations

- `shannonEntropyBits`, `condEntropyBits`, `mutualInfoBits`, `condMutualInfoBits`,
  `condEntropyBits_pi_fin_chain`, `condMutualInfoBits_comp_self_left`.
- `repaired_recentIC`, `repaired_recentIC_n2`, `published_recentIC_counterexample`.
- `subadditivity_chain_lower_bound`, `multipartiteIC_perSender`, `multipartiteIC_summed`,
  `published_multipartiteIC_unsummed_k_counterexample`,
  `multipartiteIC_without_input_indep_counterexample`.

## Source correspondence

From `main.tex` (`arXiv:2405.20115v1`):
- `\label{eq:recentIC}` (L176–179): `repaired_recentIC`, `repaired_recentIC_n2`,
  `published_recentIC_counterexample`.
- `\label{eq:multipartite_IC}` (L188–191) and Supplementary Material `\label{chain}`,
  `\label{eq:dataprocessing}`, `\label{ap1:one}`–`\label{ap1:seven}` (L455–519):
  `subadditivity_chain_lower_bound`, `multipartiteIC_perSender`, `multipartiteIC_summed`,
  `published_multipartiteIC_unsummed_k_counterexample`,
  `multipartiteIC_without_input_indep_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2405_20115

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory InformationTheory

/-! ### Base-2 information-theoretic calculus on finite random variables -/

section Entropies

variable {Ω α β γ : Type*} [MeasurableSpace Ω]

/-- Base-$2$ Shannon entropy $H_2(U) = H_{\mathbb{R}}(U) / \log 2$ of a discrete random
variable. -/
noncomputable def shannonEntropyBits [Fintype α] [MeasurableSpace α] (U : Ω → α)
    (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log 2

/-- Definitional unfolding of `shannonEntropyBits`. -/
lemma shannonEntropyBits_def [Fintype α] [MeasurableSpace α] (U : Ω → α) (P : Measure Ω) :
    shannonEntropyBits U P = shannonEntropyRVReal U P / Real.log 2 := rfl

/-- Base-$2$ conditional Shannon entropy $H_2(U \mid V) = H_{\mathbb{R}}(U \mid V) / \log 2$. -/
noncomputable def condEntropyBits [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

/-- Definitional unfolding of `condEntropyBits`. -/
lemma condEntropyBits_def [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    (U : Ω → α) (V : Ω → β) (P : Measure Ω) :
    condEntropyBits U V P = condEntropyRVReal U V P / Real.log 2 := rfl

/-- Base-$2$ mutual information $I_2(U : V) = I_P(U; V)_{\mathbb{R}} / \log 2$. -/
noncomputable def mutualInfoBits [MeasurableSpace α] [MeasurableSpace β] (U : Ω → α) (V : Ω → β)
    (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal / Real.log 2

/-- Definitional unfolding of `mutualInfoBits`. -/
lemma mutualInfoBits_def [MeasurableSpace α] [MeasurableSpace β] (U : Ω → α) (V : Ω → β)
    (P : Measure Ω) :
    mutualInfoBits U V P = (mutualInfoRV U V P).toReal / Real.log 2 := rfl

/-- Base-$2$ conditional mutual information
$I_2(U : V \mid W) = I_{P,\mathbb{R}}(U; V \mid W) / \log 2$. -/
noncomputable def condMutualInfoBits [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [Fintype γ] [MeasurableSpace γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log 2

/-- Definitional unfolding of `condMutualInfoBits`. -/
lemma condMutualInfoBits_def [Fintype α] [MeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [Fintype γ] [MeasurableSpace γ] (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) :
    condMutualInfoBits U V W P = condMutualInfoRVReal U V W P / Real.log 2 := rfl

end Entropies

section Base2Calculus

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- Base-$2$ mutual information is nonnegative. -/
theorem mutualInfoBits_nonneg {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (U : Ω → α) (V : Ω → β) (P : Measure Ω) :
    0 ≤ mutualInfoBits U V P :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Base-$2$ mutual information is symmetric in its two random variables. -/
theorem mutualInfoBits_comm {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoBits U V P = mutualInfoBits V U P := by
  rw [mutualInfoBits_def, mutualInfoBits_def, mutualInfoRV_comm hU hV]

/-- Data processing inequality in bits for local deterministic transformations on both sides. -/
theorem mutualInfoBits_comp_le {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → γ} {g : β → δ} (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hf : Measurable f) (hg : Measurable g) :
    mutualInfoBits (f ∘ U) (g ∘ V) P ≤ mutualInfoBits U V P := by
  rw [mutualInfoBits_def, mutualInfoBits_def]
  refine div_le_div_of_nonneg_right ?_ log_two_pos.le
  exact ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype U V P)
    (mutualInfoRV_comp_le hU hV hf hg)

/-- Data processing inequality in bits on the second argument. -/
theorem mutualInfoBits_comp_right {Ω α β δ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace δ] {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : β → δ} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hg : Measurable g) :
    mutualInfoBits U (g ∘ V) P ≤ mutualInfoBits U V P :=
  mutualInfoBits_comp_le (f := id) (g := g) hU hV measurable_id hg

/-- Data processing inequality in bits on the first argument. -/
theorem mutualInfoBits_comp_left {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → γ} (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hf : Measurable f) :
    mutualInfoBits (f ∘ U) V P ≤ mutualInfoBits U V P :=
  mutualInfoBits_comp_le (f := f) (g := id) hU hV hf measurable_id

/-- Mutual information in bits vanishes when the random variables are independent. -/
theorem mutualInfoBits_eq_zero_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hind : U ⟂ᵢ[P] V) : mutualInfoBits U V P = 0 := by
  rw [mutualInfoBits_def, (mutualInfoRV_eq_zero_iff_indepFun hU hV).mpr hind, ENNReal.toReal_zero,
    zero_div]

/-- Mutual information with a constant random variable vanishes. -/
theorem mutualInfoBits_const_left {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (a₀ : α) {V : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    mutualInfoBits (fun _ ↦ a₀) V P = 0 :=
  mutualInfoBits_eq_zero_of_indepFun aemeasurable_const hV (indepFun_const_left a₀ V)

section FintypeIdentities

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- Mutual information in bits equals $H_2(U) + H_2(V) - H_2(U, V)$. -/
theorem mutualInfoBits_eq_add_sub_joint {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoBits U V P =
      shannonEntropyBits U P + shannonEntropyBits V P -
        shannonEntropyBits (fun ω ↦ (U ω, V ω)) P := by
  simp only [mutualInfoBits_def, shannonEntropyBits_def,
    toReal_mutualInfoRV_eq_add_sub_joint hU hV]
  ring

/-- Mutual information in bits equals $H_2(U) - H_2(U \mid V)$. -/
theorem mutualInfoBits_eq_sub_cond {U : Ω → α} {V : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    mutualInfoBits U V P = shannonEntropyBits U P - condEntropyBits U V P := by
  simp only [mutualInfoBits_def, shannonEntropyBits_def, condEntropyBits_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV]
  ring

/-- Chain rule for base-$2$ conditional Shannon entropy of a finite tuple conditioned on $W$:
$$H_2(X_0, \dots, X_{m-1} \mid W) = \sum_{i=0}^{m-1} H_2(X_i \mid X_{< i}, W).$$ -/
theorem condEntropyBits_pi_fin_chain (m : ℕ) {X : Fin m → Ω → α} {W : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hW : AEMeasurable W P) :
    ∑ i : Fin m,
        condEntropyBits (X i) (fun ω ↦ ((fun k : Fin i.val ↦ X ⟨k.val, by omega⟩ ω), W ω)) P =
      condEntropyBits (fun ω i ↦ X i ω) W P := by
  revert X
  induction m with
  | zero =>
    intro X _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have huniv : (fun ω (i : Fin 0) ↦ X i ω) = fun _ ↦ default := by
      funext ω i; exact Fin.elim0 i
    rw [condEntropyBits_def, huniv, condEntropyRVReal_const_left default hW, zero_div]
  | succ m ih =>
    intro X hX
    let Xinit : Fin m → Ω → α := fun j ↦ X j.castSucc
    have hXinit : ∀ j, AEMeasurable (Xinit j) P := fun j ↦ hX j.castSucc
    let e : (Fin (m + 1) → α) ≃ᵐ α × (Fin m → α) :=
      ⟨(Fin.snocEquiv (fun _ ↦ α)).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hsplit : condEntropyRVReal (fun ω i ↦ X i ω) W P =
        condEntropyRVReal (fun ω ↦ (X (Fin.last m) ω, fun j : Fin m ↦ Xinit j ω)) W P := by
      have he : (fun ω ↦ (X (Fin.last m) ω, fun j : Fin m ↦ Xinit j ω)) =
          e ∘ fun ω i ↦ X i ω := by
        funext ω; ext1 <;> [rfl; (funext j; rfl)]
      rw [he]
      exact (condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hX) hW).symm
    rw [Fin.sum_univ_castSucc]
    have h_ih : ∑ j : Fin m,
        condEntropyBits (X j.castSucc)
          (fun ω ↦ ((fun k : Fin j.castSucc.val ↦ X ⟨k.val, by omega⟩ ω), W ω)) P =
        condEntropyBits (fun ω j ↦ Xinit j ω) W P := ih hXinit
    rw [h_ih, condEntropyBits_def, condEntropyBits_def, condEntropyBits_def, hsplit,
      condEntropyRVReal_prod_left (hX (Fin.last m)) (AEMeasurable.of_eval hXinit) hW, add_div]
    rfl

variable [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- Base-$2$ conditional mutual information is nonnegative (strong subadditivity). -/
theorem condMutualInfoBits_nonneg {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) : 0 ≤ condMutualInfoBits U V W P :=
  div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) log_two_pos.le

/-- Base-$2$ conditional mutual information is symmetric in its first two arguments. -/
theorem condMutualInfoBits_comm {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoBits U V W P = condMutualInfoBits V U W P := by
  rw [condMutualInfoBits_def, condMutualInfoBits_def, condMutualInfoRVReal_comm hU hV hW]

/-- Chain rule for mutual information:
$I_2(A : B \mid C) = I_2(A : B, C) - I_2(A : C)$. -/
theorem condMutualInfoBits_chain {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) :
    condMutualInfoBits A B C P =
      mutualInfoBits A (fun ω ↦ (B ω, C ω)) P - mutualInfoBits A C P := by
  rw [condMutualInfoBits_def, condMutualInfoRVReal_eq_cond_sub hA hB hC,
    mutualInfoBits_eq_sub_cond hA (hB.prodMk hC), mutualInfoBits_eq_sub_cond hA hC,
    condEntropyBits_def, condEntropyBits_def]
  ring

/-- Conditional mutual information $I_2(f(W) : V \mid W)$ vanishes whenever the first variable
is a measurable function of the conditioning variable. -/
theorem condMutualInfoBits_comp_self_left {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (f : γ → α) (hf : Measurable f)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoBits (f ∘ W) V W P = 0 := by
  have h1 : condEntropyRVReal (f ∘ W) W P = 0 := condEntropyRVReal_comp_self hf hW
  have h2 : condEntropyRVReal (f ∘ W) (fun ω ↦ (V ω, W ω)) P = 0 := by
    change condEntropyRVReal ((f ∘ Prod.snd) ∘ fun ω ↦ (V ω, W ω)) (fun ω ↦ (V ω, W ω)) P = 0
    exact condEntropyRVReal_comp_self (hf.comp measurable_snd) (hV.prodMk hW)
  rw [condMutualInfoBits_def, condMutualInfoRVReal_eq_cond_sub (hf.comp_aemeasurable hW) hV hW,
    h1, h2, sub_self, zero_div]

end FintypeIdentities

private noncomputable abbrev unifBoolPair : Measure (Bool × Bool) :=
  (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure

private lemma shannonEntropyBits_unifBool_map {f : Bool × Bool → Bool}
    (hmap : unifBoolPair.map f = (PMF.uniformFintype Bool).toMeasure) :
    shannonEntropyBits f unifBoolPair = 1 := by
  let pU : PMF Bool := PMF.uniformFintype Bool
  have hentU : shannonEntropyReal pU.toMeasure = Real.log (Fintype.card Bool) :=
    (shannonEntropyReal_eq_log_card_iff pU.toMeasure).mpr fun b ↦ by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
        PMF.uniformFintype_apply]
  rw [shannonEntropyBits_def, shannonEntropyRVReal_def, hmap, hentU, Fintype.card_bool,
    Nat.cast_ofNat, div_self log_two_pos.ne']

end Base2Calculus

/-! ### Generalized bipartite IC criterion (`eq:recentIC`) -/

section GeneralizedBipartiteIC

/-- **Repaired generalized bipartite $\mathcal{IC}$ criterion** for arbitrary input length
$n + 1$ (restoring the omitted $H_2(X_1)$ term in Eq. `(7)`): when Bob's guesses
$G_i = d_i(M', c)$ are locally computed from received message $M'$ and local resource $c$, and
$I_2((X_0, \dots, X_n) : (M', c)) \le C_{\mathrm{ch}}$, then
$$\sum_{i=0}^{n} I_2(X_i : G_i, M') + \sum_{i=1}^{n} I_2(X_0 : X_i \mid G_i, M')
  \le C_{\mathrm{ch}} + \sum_{i=0}^{n} H_2(X_i) - H_2(X_0, \dots, X_n).$$ -/
theorem repaired_recentIC (n : ℕ) {Ω α M' C B : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype M'] [MeasurableSpace M'] [MeasurableSingletonClass M']
    [Finite C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin (n + 1) → Ω → α} {m' : Ω → M'} {c : Ω → C}
    (hX : ∀ i, AEMeasurable (X i) P) (hm' : AEMeasurable m' P)
    (hc : AEMeasurable c P) (d : Fin (n + 1) → M' × C → B) (Cch : ℝ)
    (hIC : mutualInfoBits (fun ω i ↦ X i ω) (fun ω ↦ (m' ω, c ω)) P ≤ Cch) :
    let G (i : Fin (n + 1)) : Ω → B := fun ω ↦ d i (m' ω, c ω)
    ∑ i : Fin (n + 1), mutualInfoBits (X i) (fun ω ↦ (G i ω, m' ω)) P +
      ∑ i : Fin n, condMutualInfoBits (X 0) (X i.succ) (fun ω ↦ (G i.succ ω, m' ω)) P ≤
      Cch + ∑ i : Fin (n + 1), shannonEntropyBits (X i) P -
        shannonEntropyBits (fun ω i ↦ X i ω) P := by
  intro G
  let _ : Fintype C := Fintype.ofFinite C
  let Z (i : Fin (n + 1)) : Ω → (Fin i.val → α) × M' × C :=
    fun ω ↦ ((fun k : Fin i.val ↦ X ⟨k.val, by omega⟩ ω), m' ω, c ω)
  have hZ : ∀ i, AEMeasurable (Z i) P := fun i ↦
    (AEMeasurable.of_eval fun k : Fin i.val ↦ hX ⟨k.val, by omega⟩).prodMk (hm'.prodMk hc)
  have hG : ∀ i, AEMeasurable (G i) P := fun i ↦
    (Measurable.of_discrete (f := d i)).comp_aemeasurable (hm'.prodMk hc)
  have hdp₀ : mutualInfoBits (X 0) (fun ω ↦ (G 0 ω, m' ω)) P ≤
      mutualInfoBits (X 0) (Z 0) P := by
    let φ₀ : (Fin (0 : Fin (n + 1)).val → α) × M' × C → B × M' := fun z ↦ (d 0 z.2, z.2.1)
    exact mutualInfoBits_comp_right (hX 0) (hZ 0) (Measurable.of_discrete (f := φ₀))
  have hstep_succ : ∀ j : Fin n,
      mutualInfoBits (X j.succ) (fun ω ↦ (G j.succ ω, m' ω)) P +
        condMutualInfoBits (X 0) (X j.succ) (fun ω ↦ (G j.succ ω, m' ω)) P ≤
      mutualInfoBits (X j.succ) (Z j.succ) P := fun j ↦ by
    have hch : mutualInfoBits (X j.succ) (fun ω ↦ (G j.succ ω, m' ω)) P +
        condMutualInfoBits (X 0) (X j.succ) (fun ω ↦ (G j.succ ω, m' ω)) P =
        mutualInfoBits (X j.succ) (fun ω ↦ (X 0 ω, G j.succ ω, m' ω)) P := by
      rw [condMutualInfoBits_comm (hX 0) (hX j.succ) ((hG j.succ).prodMk hm'),
        condMutualInfoBits_chain (hX j.succ) (hX 0) ((hG j.succ).prodMk hm')]
      ring
    let φ : (Fin j.succ.val → α) × M' × C → α × B × M' :=
      fun z ↦ (z.1 ⟨0, j.val.succ_pos⟩, d j.succ z.2, z.2.1)
    have hproj : (fun ω ↦ (X 0 ω, G j.succ ω, m' ω)) = φ ∘ Z j.succ := by
      funext ω
      exact congrArg (fun idx ↦ (X idx ω, G j.succ ω, m' ω)) (Fin.ext (by simp))
    rw [hch, hproj]
    exact mutualInfoBits_comp_right (hX j.succ) (hZ j.succ) (Measurable.of_discrete (f := φ))
  have hsum_le :
      ∑ i : Fin (n + 1), mutualInfoBits (X i) (fun ω ↦ (G i ω, m' ω)) P +
        ∑ j : Fin n, condMutualInfoBits (X 0) (X j.succ) (fun ω ↦ (G j.succ ω, m' ω)) P ≤
      ∑ i : Fin (n + 1), mutualInfoBits (X i) (Z i) P := by
    rw [Fin.sum_univ_succ, add_assoc, ← Finset.sum_add_distrib, Fin.sum_univ_succ]
    exact add_le_add hdp₀ (Finset.sum_le_sum fun j _ ↦ hstep_succ j)
  have hsum_eq : ∑ i : Fin (n + 1), mutualInfoBits (X i) (Z i) P =
      ∑ i : Fin (n + 1), shannonEntropyBits (X i) P -
        condEntropyBits (fun ω i ↦ X i ω) (fun ω ↦ (m' ω, c ω)) P := by
    have hsub : ∑ i : Fin (n + 1), mutualInfoBits (X i) (Z i) P =
        ∑ i : Fin (n + 1), (shannonEntropyBits (X i) P - condEntropyBits (X i) (Z i) P) :=
      Finset.sum_congr rfl fun i _ ↦ mutualInfoBits_eq_sub_cond (hX i) (hZ i)
    rw [hsub, Finset.sum_sub_distrib,
      condEntropyBits_pi_fin_chain (n + 1) hX (hm'.prodMk hc)]
  have hjoint := mutualInfoBits_eq_sub_cond (AEMeasurable.of_eval hX) (hm'.prodMk hc)
  linarith

variable {Ω A₁ A₂ M' C B₁ B₂ : Type*} [MeasurableSpace Ω]
  [Fintype A₁] [MeasurableSpace A₁] [MeasurableSingletonClass A₁]
  [Fintype A₂] [MeasurableSpace A₂] [MeasurableSingletonClass A₂]
  [Fintype M'] [MeasurableSpace M'] [MeasurableSingletonClass M']
  [Finite C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableSpace B₁]
  [Fintype B₂] [MeasurableSpace B₂] [MeasurableSingletonClass B₂]

/-- **Repaired generalized bipartite $\mathcal{IC}$ criterion** for $n = 2$ (restoring the omitted
$H_2(X_1)$ term in Eq. (7)): when Bob's guesses $G_i = d_i(M', c)$ are locally computed from
received message $M'$ and local resource $c$, and $I_2((X_1, X_2) : (M', c)) \le C_{\mathrm{ch}}$,
then
$$I_2(X_1 : G_1, M') + I_2(X_2 : G_2, M') + I_2(X_1 : X_2 \mid G_2, M')
  \le C_{\mathrm{ch}} + H_2(X_1) + H_2(X_2) - H_2(X_1, X_2).$$ -/
theorem repaired_recentIC_n2 {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ : Ω → A₁} {X₂ : Ω → A₂} {m' : Ω → M'} {c : Ω → C}
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hm' : AEMeasurable m' P)
    (hc : AEMeasurable c P) (d₁ : M' × C → B₁) (d₂ : M' × C → B₂)
    (Cch : ℝ) (hIC : mutualInfoBits (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (m' ω, c ω)) P ≤ Cch) :
    let G₁ : Ω → B₁ := fun ω ↦ d₁ (m' ω, c ω)
    let G₂ : Ω → B₂ := fun ω ↦ d₂ (m' ω, c ω)
    mutualInfoBits X₁ (fun ω ↦ (G₁ ω, m' ω)) P +
      mutualInfoBits X₂ (fun ω ↦ (G₂ ω, m' ω)) P +
      condMutualInfoBits X₁ X₂ (fun ω ↦ (G₂ ω, m' ω)) P ≤
      Cch + shannonEntropyBits X₁ P + shannonEntropyBits X₂ P -
        shannonEntropyBits (fun ω ↦ (X₁ ω, X₂ ω)) P := by
  intro G₁ G₂
  let _ : Fintype C := Fintype.ofFinite C
  have hG₂ : AEMeasurable G₂ P :=
    (Measurable.of_discrete (f := d₂)).comp_aemeasurable (hm'.prodMk hc)
  have hdp₁ : mutualInfoBits X₁ (fun ω ↦ (G₁ ω, m' ω)) P ≤
      mutualInfoBits X₁ (fun ω ↦ (m' ω, c ω)) P := by
    let φ₁ : M' × C → B₁ × M' := fun z ↦ (d₁ z, z.1)
    exact mutualInfoBits_comp_right hX₁ (hm'.prodMk hc) (Measurable.of_discrete (f := φ₁))
  have hchain₂ : mutualInfoBits X₂ (fun ω ↦ (G₂ ω, m' ω)) P +
      condMutualInfoBits X₁ X₂ (fun ω ↦ (G₂ ω, m' ω)) P =
      mutualInfoBits X₂ (fun ω ↦ (X₁ ω, (G₂ ω, m' ω))) P := by
    rw [condMutualInfoBits_comm hX₁ hX₂ (hG₂.prodMk hm'),
      condMutualInfoBits_chain hX₂ hX₁ (hG₂.prodMk hm')]; ring
  have hdp₂ : mutualInfoBits X₂ (fun ω ↦ (X₁ ω, (G₂ ω, m' ω))) P ≤
      mutualInfoBits X₂ (fun ω ↦ (X₁ ω, (m' ω, c ω))) P := by
    let φ₂ : A₁ × (M' × C) → A₁ × (B₂ × M') := fun z ↦ (z.1, (d₂ z.2, z.2.1))
    exact mutualInfoBits_comp_right hX₂ (hX₁.prodMk (hm'.prodMk hc))
      (Measurable.of_discrete (f := φ₂))
  have hid : mutualInfoBits X₁ (fun ω ↦ (m' ω, c ω)) P +
      mutualInfoBits X₂ (fun ω ↦ (X₁ ω, (m' ω, c ω))) P =
      mutualInfoBits (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (m' ω, c ω)) P +
        shannonEntropyBits X₁ P + shannonEntropyBits X₂ P -
        shannonEntropyBits (fun ω ↦ (X₁ ω, X₂ ω)) P := by
    have h1 := mutualInfoBits_eq_sub_cond hX₁ (hm'.prodMk hc)
    have h2 := mutualInfoBits_eq_sub_cond hX₂ (hX₁.prodMk (hm'.prodMk hc))
    have h3 := mutualInfoBits_eq_sub_cond (hX₁.prodMk hX₂) (hm'.prodMk hc)
    have hcr : condEntropyBits (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (m' ω, c ω)) P =
        condEntropyBits X₁ (fun ω ↦ (m' ω, c ω)) P +
          condEntropyBits X₂ (fun ω ↦ (X₁ ω, (m' ω, c ω))) P := by
      rw [condEntropyBits_def, condEntropyBits_def, condEntropyBits_def]
      have hswap : condEntropyRVReal (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (m' ω, c ω)) P =
          condEntropyRVReal (fun ω ↦ (X₂ ω, X₁ ω)) (fun ω ↦ (m' ω, c ω)) P := by
        change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (X₂ ω, X₁ ω))
          (fun ω ↦ (m' ω, c ω)) P = _
        exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hX₂.prodMk hX₁)
          (hm'.prodMk hc)
      rw [hswap, condEntropyRVReal_prod_left hX₂ hX₁ (hm'.prodMk hc)]; ring
    linarith
  linarith

/-- **Counterexample to the literal Eq. (7) right-hand side** (`\sum_{i=2}^n H(X_i)` instead of
`\sum_{i=1}^n H(X_i)`): under all standing $(2 \mapsto 1)$ RAC hypotheses — independent uniform
coins $(X_1, X_2)$, noiseless $1$-bit message $M' = X_1$, trivial local resource $c$, local
decoders $G_i = d_i(M', c)$, and channel bound $I_2((X_1, X_2) : (M', c)) \le 1$ — the LHS equals
$1$ whereas the literal printed RHS $1 + H_2(X_2) - H_2(X_1, X_2)$ equals $0$. -/
theorem published_recentIC_counterexample :
    ∃ (P : Measure (Bool × Bool)) (X₁ X₂ m' : Bool × Bool → Bool)
      (c : Bool × Bool → Unit) (d₁ d₂ : Bool × Unit → Bool),
      IsProbabilityMeasure P ∧
      AEMeasurable X₁ P ∧ AEMeasurable X₂ P ∧ AEMeasurable m' P ∧ AEMeasurable c P ∧
      mutualInfoBits (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (m' ω, c ω)) P ≤ 1 ∧
      (let G₁ := fun ω ↦ d₁ (m' ω, c ω)
       let G₂ := fun ω ↦ d₂ (m' ω, c ω)
       mutualInfoBits X₁ (fun ω ↦ (G₁ ω, m' ω)) P +
         mutualInfoBits X₂ (fun ω ↦ (G₂ ω, m' ω)) P +
         condMutualInfoBits X₁ X₂ (fun ω ↦ (G₂ ω, m' ω)) P >
       1 + shannonEntropyBits X₂ P - shannonEntropyBits (fun ω ↦ (X₁ ω, X₂ ω)) P) := by
  let P : Measure (Bool × Bool) := unifBoolPair
  let X₁ : Bool × Bool → Bool := Prod.fst
  let X₂ : Bool × Bool → Bool := Prod.snd
  let m' : Bool × Bool → Bool := Prod.fst
  let c : Bool × Bool → Unit := fun _ ↦ ()
  let d₁ : Bool × Unit → Bool := Prod.fst
  let d₂ : Bool × Unit → Bool := fun _ ↦ false
  have hP : IsProbabilityMeasure P := inferInstance
  have hX₁ : AEMeasurable X₁ P := measurable_fst.aemeasurable
  have hX₂ : AEMeasurable X₂ P := measurable_snd.aemeasurable
  have hc : AEMeasurable c P := aemeasurable_const
  have hH₁ : shannonEntropyBits X₁ P = 1 := shannonEntropyBits_unifBool_map Measure.fst_prod
  have hH₂ : shannonEntropyBits X₂ P = 1 := shannonEntropyBits_unifBool_map Measure.snd_prod
  have hind : X₁ ⟂ᵢ[P] X₂ := indepFun_prod measurable_id measurable_id
  have hHjoint : shannonEntropyBits (fun ω ↦ (X₁ ω, X₂ ω)) P = 2 := by
    have heq := (shannonEntropyRVReal_prod_eq_add_iff hX₁ hX₂).2 hind
    have hd : shannonEntropyBits (fun ω ↦ (X₁ ω, X₂ ω)) P =
        shannonEntropyBits X₁ P + shannonEntropyBits X₂ P := by
      simp only [shannonEntropyBits_def, heq]; ring
    rw [hd, hH₁, hH₂]; norm_num
  have hIC : mutualInfoBits (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (m' ω, c ω)) P ≤ 1 := by
    have hle : mutualInfoBits (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (m' ω, c ω)) P ≤
        mutualInfoBits (fun ω ↦ (X₁ ω, X₂ ω)) X₁ P :=
      mutualInfoBits_comp_right (g := fun b : Bool ↦ (b, ())) (hX₁.prodMk hX₂) hX₁
        Measurable.of_discrete
    rw [mutualInfoBits_comm (hX₁.prodMk hX₂) hX₁,
      mutualInfoBits_eq_sub_cond hX₁ (hX₁.prodMk hX₂), hH₁] at hle
    have hce_nn : 0 ≤ condEntropyBits X₁ (fun ω ↦ (X₁ ω, X₂ ω)) P :=
      div_nonneg (condEntropyRVReal_nonneg _ _ _) log_two_pos.le
    linarith
  let G₁ : Bool × Bool → Bool := fun ω ↦ d₁ (m' ω, c ω)
  let G₂ : Bool × Bool → Bool := fun ω ↦ d₂ (m' ω, c ω)
  have hG₂ : AEMeasurable G₂ P := aemeasurable_const
  have hce0 : condEntropyRVReal X₁ (fun ω ↦ (G₁ ω, m' ω)) P = 0 := by
    change condEntropyRVReal (Prod.fst ∘ fun ω ↦ (G₁ ω, m' ω)) (fun ω ↦ (G₁ ω, m' ω)) P = 0
    exact condEntropyRVReal_comp_self measurable_fst (hX₁.prodMk hX₁)
  have hmi₁ : mutualInfoBits X₁ (fun ω ↦ (G₁ ω, m' ω)) P = 1 := by
    rw [mutualInfoBits_eq_sub_cond hX₁ (hX₁.prodMk hX₁), hH₁, condEntropyBits_def, hce0, zero_div,
      sub_zero]
  have hmi₂ : 0 ≤ mutualInfoBits X₂ (fun ω ↦ (G₂ ω, m' ω)) P := mutualInfoBits_nonneg _ _ _
  have hcmi : 0 ≤ condMutualInfoBits X₁ X₂ (fun ω ↦ (G₂ ω, m' ω)) P :=
    condMutualInfoBits_nonneg hX₁ hX₂ (hG₂.prodMk hX₁)
  refine ⟨P, X₁, X₂, m', c, d₁, d₂, hP, hX₁, hX₂, hX₁, hc, hIC, ?_⟩
  dsimp only
  linarith

end GeneralizedBipartiteIC

/-! ### Multipartite IC criterion (`eq:multipartite_IC`, `ap1:one`–`ap1:seven`) -/

section MultipartiteICDerivations

private lemma mutualInfoBits_fin_cast_left {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {Ω W α : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace α]
    {P : Measure Ω} {X₁ : Ω → Fin m₁ → α} {X₂ : Ω → Fin m₂ → α} {Y : Ω → W}
    (heq : ∀ ω (k : ℕ) (hk : k < m₁), X₁ ω ⟨k, hk⟩ = X₂ ω ⟨k, hm ▸ hk⟩) :
    mutualInfoBits X₁ Y P = mutualInfoBits X₂ Y P := by
  subst hm
  have hfun : X₁ = X₂ := by
    funext ω ⟨k, hk⟩; exact heq ω k hk
  rw [hfun]

/-- Inductive chain-rule and strong-subadditivity lower bound (Eq. `(B8)` of the prior
multipartite paper, invoked at Supplementary Material `ap1:one`):
$$I_2(X : W) \ge \sum_{i=0}^{n-1} I_2(X_i : W)
  - \sum_{i=0}^{n-1} I_2\bigl((X_{j})_{j > i} : X_i\bigr).$$ -/
theorem subadditivity_chain_lower_bound :
    ∀ (n : ℕ) {Ω W α : Type*} [MeasurableSpace Ω] [Finite W] [MeasurableSpace W]
      [MeasurableSingletonClass W] [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
      {P : Measure Ω} [IsProbabilityMeasure P] (X : Fin n → Ω → α) (Y : Ω → W)
      (_ : ∀ i, AEMeasurable (X i) P) (_ : AEMeasurable Y P),
      mutualInfoBits (fun ω i ↦ X i ω) Y P ≥
        ∑ i : Fin n, mutualInfoBits (X i) Y P -
          ∑ i : Fin n, mutualInfoBits (fun ω (j : Fin (n - 1 - i.val)) ↦
            X ⟨i.val + 1 + j.val, by omega⟩ ω) (X i) P := by
  intro n
  induction n with
  | zero =>
    intro Ω W α _ _ _ _ _ _ _ P _ X Y _ hY
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, ge_iff_le]
    have huniv : (fun ω (i : Fin 0) ↦ X i ω) = fun _ ↦ default := by
      funext ω i; exact Fin.elim0 i
    rw [huniv, mutualInfoBits_const_left default hY]
  | succ n ih =>
    intro Ω W α _ _ _ _ _ _ _ P _ X Y hX hY
    let _ : Fintype W := Fintype.ofFinite W
    let _ : Fintype α := Fintype.ofFinite α
    let X₀ : Ω → α := fun ω ↦ X 0 ω
    let Xtail : Ω → (Fin n → α) := fun ω (j : Fin n) ↦ X j.succ ω
    have hX₀ : AEMeasurable X₀ P := hX 0
    have hXtail : AEMeasurable Xtail P := AEMeasurable.of_eval fun j ↦ hX j.succ
    have hsplit_eq : mutualInfoBits (fun ω i ↦ X i ω) Y P =
        mutualInfoBits (fun ω ↦ (X₀ ω, Xtail ω)) Y P := by
      let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) := (Fin.consEquiv (fun _ ↦ α)).symm
      have he1 : (fun ω ↦ (X₀ ω, Xtail ω)) = e ∘ (fun ω i ↦ X i ω) := by
        funext ω; ext1 <;> [rfl; (funext j; rfl)]
      have he2 : (fun ω i ↦ X i ω) = e.symm ∘ (fun ω ↦ (X₀ ω, Xtail ω)) := by
        funext ω; exact (e.symm_apply_apply _).symm
      exact le_antisymm
        (by conv_lhs => rw [he2]
            exact mutualInfoBits_comp_left (hX₀.prodMk hXtail) hY Measurable.of_discrete)
        (by conv_lhs => rw [he1]
            exact mutualInfoBits_comp_left (AEMeasurable.of_eval hX) hY Measurable.of_discrete)
    have hchain1 : mutualInfoBits (fun ω ↦ (X₀ ω, Xtail ω)) Y P =
        mutualInfoBits X₀ Y P + condMutualInfoBits Xtail Y X₀ P := by
      rw [condMutualInfoBits_comm hXtail hY hX₀, condMutualInfoBits_chain hY hXtail hX₀,
        mutualInfoBits_comm hY (hXtail.prodMk hX₀), mutualInfoBits_comm hY hX₀]
      have hswap : mutualInfoBits (fun ω ↦ (Xtail ω, X₀ ω)) Y P =
          mutualInfoBits (fun ω ↦ (X₀ ω, Xtail ω)) Y P := by
        have h1 : (fun ω ↦ (Xtail ω, X₀ ω)) = Prod.swap ∘ (fun ω ↦ (X₀ ω, Xtail ω)) := rfl
        have h2 : (fun ω ↦ (X₀ ω, Xtail ω)) = Prod.swap ∘ (fun ω ↦ (Xtail ω, X₀ ω)) := rfl
        exact le_antisymm
          (by rw [h1]; exact mutualInfoBits_comp_left (hX₀.prodMk hXtail) hY measurable_swap)
          (by rw [h2]; exact mutualInfoBits_comp_left (hXtail.prodMk hX₀) hY measurable_swap)
      linarith
    have hssa : condMutualInfoBits Xtail Y X₀ P ≥
        mutualInfoBits Xtail Y P - mutualInfoBits Xtail X₀ P := by
      have hcomm1 : mutualInfoBits Xtail (fun ω ↦ (Y ω, X₀ ω)) P =
          mutualInfoBits Xtail X₀ P + condMutualInfoBits Xtail Y X₀ P := by
        rw [condMutualInfoBits_chain hXtail hY hX₀]; ring
      have hcomm2 : mutualInfoBits Xtail (fun ω ↦ (Y ω, X₀ ω)) P =
          mutualInfoBits Xtail Y P + condMutualInfoBits Xtail X₀ Y P := by
        have hsw : mutualInfoBits Xtail (fun ω ↦ (Y ω, X₀ ω)) P =
            mutualInfoBits Xtail (fun ω ↦ (X₀ ω, Y ω)) P :=
          le_antisymm
            (mutualInfoBits_comp_right (g := Prod.swap) hXtail (hX₀.prodMk hY) measurable_swap)
            (mutualInfoBits_comp_right (g := Prod.swap) hXtail (hY.prodMk hX₀) measurable_swap)
        rw [hsw, condMutualInfoBits_chain hXtail hX₀ hY]; ring
      have hnn := condMutualInfoBits_nonneg hXtail hX₀ hY
      linarith
    have h_ih := ih (fun j ω ↦ X j.succ ω) Y (fun j ↦ hX j.succ) hY
    have hsum1 : ∑ i : Fin (n + 1), mutualInfoBits (X i) Y P =
        mutualInfoBits X₀ Y P + ∑ j : Fin n, mutualInfoBits (X j.succ) Y P :=
      Fin.sum_univ_succ _
    have hsum2 : ∑ i : Fin (n + 1), mutualInfoBits
        (fun ω (j : Fin (n + 1 - 1 - i.val)) ↦ X ⟨i.val + 1 + j.val, by omega⟩ ω) (X i) P =
        mutualInfoBits Xtail X₀ P + ∑ j : Fin n, mutualInfoBits
          (fun ω (l : Fin (n - 1 - j.val)) ↦
            X (⟨j.val + 1 + l.val, by omega⟩ : Fin n).succ ω) (X j.succ) P := by
      rw [Fin.sum_univ_succ]
      congr 1
      · exact mutualInfoBits_fin_cast_left (by simp)
          (fun ω k hk ↦ congrArg (fun idx ↦ X idx ω) (Fin.ext (by dsimp; omega)))
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact mutualInfoBits_fin_cast_left (by simp; omega)
          (fun ω k hk ↦ congrArg (fun idx ↦ X idx ω) (Fin.ext (by dsimp; omega)))
    rw [hsplit_eq, hchain1, hsum1, hsum2]
    linarith

/-- **Per-sender multipartite $\mathcal{IC}$ inequality** (Supplementary Material `ap1:two` +
`ap1:six`, L482–508): for each sender $k$, under local decoding $G_i = g_i(\mathbf{M'}, c)$,
causal/no-signaling input independence $\mathbf{x}^k \perp (\mathbf{x}^{-k}, \mathbf{M'}_{-k}, c)$,
Markov shielding of the noisy channel $M_k \to M'_k$ ($I_2(M'_k : \mathbf{x}, \mathbf{M'}_{-k}, c
\mid M_k) = 0$), and channel capacity $I_2(M'_k : M_k) \le C_k$,
$$\sum_{i=0}^{n-1} I_2(X_i^k : X_i^{-k}, \mathbf{M'}, G_i) \le
  C_k + \sum_{i=0}^{n-1} I_2\bigl((X^k_{j})_{j > i} : X_i^k\bigr).$$ -/
theorem multipartiteIC_perSender {N_senders n : ℕ} (k : Fin N_senders)
    {Ω Msg MOut LocRes Guess α : Type*} [MeasurableSpace Ω]
    [Fintype Msg] [MeasurableSpace Msg] [MeasurableSingletonClass Msg]
    [Fintype MOut] [MeasurableSpace MOut] [MeasurableSingletonClass MOut]
    [Fintype LocRes] [MeasurableSpace LocRes] [MeasurableSingletonClass LocRes]
    [MeasurableSpace Guess]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N_senders → Fin n → Ω → α)
    (M : Fin N_senders → Ω → Msg) (M' : Fin N_senders → Ω → MOut)
    (c : Ω → LocRes) (g : Fin n → (Fin N_senders → MOut) × LocRes → Guess)
    (hX : ∀ s i, AEMeasurable (X s i) P) (hM : ∀ s, AEMeasurable (M s) P)
    (hM' : ∀ s, AEMeasurable (M' s) P) (hc : AEMeasurable c P)
    (hind : (fun ω i ↦ X k i ω) ⟂ᵢ[P]
      (fun ω ↦ ((fun s : {s // s ≠ k} ↦ fun i ↦ X s.1 i ω),
        (fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω)))
    (hshield : condMutualInfoBits (M' k)
      (fun ω ↦ ((fun s i ↦ X s i ω), (fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω)) (M k) P = 0)
    (Ck : ℝ) (hcap : mutualInfoBits (M' k) (M k) P ≤ Ck) :
    let Mvec : Ω → (Fin N_senders → MOut) := fun ω s ↦ M' s ω
    let Xother_i (i : Fin n) : Ω → ({s // s ≠ k} → α) := fun ω s ↦ X s.1 i ω
    let G (i : Fin n) : Ω → Guess := fun ω ↦ g i (Mvec ω, c ω)
    ∑ i : Fin n, mutualInfoBits (X k i) (fun ω ↦ (Xother_i i ω, Mvec ω, G i ω)) P ≤
      Ck + ∑ i : Fin n, mutualInfoBits
        (fun ω (j : Fin (n - 1 - i.val)) ↦ X k ⟨i.val + 1 + j.val, by omega⟩ ω) (X k i) P := by
  intro Mvec Xother_i G
  let Xk : Ω → (Fin n → α) := fun ω i ↦ X k i ω
  let Xother : Ω → ({s // s ≠ k} → Fin n → α) := fun ω s i ↦ X s.1 i ω
  let M'other : Ω → ({s // s ≠ k} → MOut) := fun ω s ↦ M' s.1 ω
  let W : Ω → ({s // s ≠ k} → Fin n → α) × (Fin N_senders → MOut) × LocRes :=
    fun ω ↦ (Xother ω, Mvec ω, c ω)
  have hXk : AEMeasurable Xk P := AEMeasurable.of_eval fun i ↦ hX k i
  have hXother : AEMeasurable Xother P :=
    AEMeasurable.of_eval fun s ↦ AEMeasurable.of_eval fun i ↦ hX s.1 i
  have hMvec : AEMeasurable Mvec P := AEMeasurable.of_eval fun s ↦ hM' s
  have hM'other : AEMeasurable M'other P := AEMeasurable.of_eval fun s ↦ hM' s.1
  have hW : AEMeasurable W P := hXother.prodMk (hMvec.prodMk hc)
  have hdp_sum : ∑ i : Fin n, mutualInfoBits (X k i) (fun ω ↦ (Xother_i i ω, Mvec ω, G i ω)) P ≤
      ∑ i : Fin n, mutualInfoBits (X k i) W P := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let φ : ({s // s ≠ k} → Fin n → α) × (Fin N_senders → MOut) × LocRes →
        ({s // s ≠ k} → α) × (Fin N_senders → MOut) × Guess :=
      fun w ↦ (fun s ↦ w.1 s i, w.2.1, g i (w.2.1, w.2.2))
    exact mutualInfoBits_comp_right (hX k i) hW (Measurable.of_discrete (f := φ))
  have hsub := subadditivity_chain_lower_bound n (X k) W (hX k) hW
  let Wrest : Ω → ({s // s ≠ k} → Fin n → α) × ({s // s ≠ k} → MOut) × LocRes :=
    fun ω ↦ (Xother ω, M'other ω, c ω)
  have hWrest : AEMeasurable Wrest P := hXother.prodMk (hM'other.prodMk hc)
  have hW_eq : mutualInfoBits Xk W P =
      mutualInfoBits Xk (fun ω ↦ (M' k ω, Wrest ω)) P := by
    let e : ({s // s ≠ k} → Fin n → α) × (Fin N_senders → MOut) × LocRes →
        MOut × ({s // s ≠ k} → Fin n → α) × ({s // s ≠ k} → MOut) × LocRes :=
      fun w ↦ (w.2.1 k, w.1, fun s ↦ w.2.1 s.1, w.2.2)
    let e_inv : MOut × ({s // s ≠ k} → Fin n → α) × ({s // s ≠ k} → MOut) × LocRes →
        ({s // s ≠ k} → Fin n → α) × (Fin N_senders → MOut) × LocRes :=
      fun z ↦ (z.2.1, (fun s ↦ if hs : s = k then z.1 else z.2.2.1 ⟨s, hs⟩), z.2.2.2)
    have h1 : (fun ω ↦ (M' k ω, Wrest ω)) = e ∘ W := rfl
    have h2 : W = e_inv ∘ (fun ω ↦ (M' k ω, Wrest ω)) := by
      funext ω; ext1
      · rfl
      · ext1 <;> [funext s; rfl]
        dsimp [W, Mvec, e_inv, Wrest, M'other]; split_ifs with hs <;> [subst hs; rfl]; rfl
    exact le_antisymm
      (by conv_lhs => rw [h2]
          exact mutualInfoBits_comp_right hXk ((hM' k).prodMk hWrest)
            (Measurable.of_discrete (f := e_inv)))
      (by conv_lhs => rw [h1]
          exact mutualInfoBits_comp_right hXk hW (Measurable.of_discrete (f := e)))
  have hchain_W : mutualInfoBits Xk (fun ω ↦ (M' k ω, Wrest ω)) P =
      condMutualInfoBits Xk (M' k) Wrest P + mutualInfoBits Xk Wrest P := by
    rw [condMutualInfoBits_chain hXk (hM' k) hWrest]; ring
  have hzero : mutualInfoBits Xk Wrest P = 0 := mutualInfoBits_eq_zero_of_indepFun hXk hWrest hind
  have hstep4 : condMutualInfoBits Xk (M' k) Wrest P ≤
      mutualInfoBits (M' k) (fun ω ↦ (Xk ω, Wrest ω)) P := by
    rw [condMutualInfoBits_comm hXk (hM' k) hWrest,
      condMutualInfoBits_chain (hM' k) hXk hWrest]
    linarith [mutualInfoBits_nonneg (M' k) Wrest P]
  have hstep5 : mutualInfoBits (M' k) (fun ω ↦ (Xk ω, Wrest ω)) P ≤
      mutualInfoBits (M' k) (fun ω ↦ (M k ω, (fun s i ↦ X s i ω), M'other ω, c ω)) P := by
    let ψ : Msg × (Fin N_senders → Fin n → α) × ({s // s ≠ k} → MOut) × LocRes →
        (Fin n → α) × ({s // s ≠ k} → Fin n → α) × ({s // s ≠ k} → MOut) × LocRes :=
      fun z ↦ (z.2.1 k, (fun s i ↦ z.2.1 s.1 i), z.2.2.1, z.2.2.2)
    have hproj : (fun ω ↦ (Xk ω, Wrest ω)) =
        ψ ∘ (fun ω ↦ (M k ω, (fun s i ↦ X s i ω), M'other ω, c ω)) := rfl
    rw [hproj]
    exact mutualInfoBits_comp_right (hM' k)
      ((hM k).prodMk ((AEMeasurable.of_eval fun s ↦ AEMeasurable.of_eval fun i ↦ hX s i).prodMk
        (hM'other.prodMk hc))) (Measurable.of_discrete (f := ψ))
  have hstep6 : mutualInfoBits (M' k)
      (fun ω ↦ (M k ω, (fun s i ↦ X s i ω), M'other ω, c ω)) P = mutualInfoBits (M' k) (M k) P := by
    have hXall : AEMeasurable (fun ω s i ↦ X s i ω) P :=
      AEMeasurable.of_eval fun s ↦ AEMeasurable.of_eval fun i ↦ hX s i
    let e_sw : ((Fin N_senders → Fin n → α) × ({s // s ≠ k} → MOut) × LocRes) × Msg →
        Msg × (Fin N_senders → Fin n → α) × ({s // s ≠ k} → MOut) × LocRes :=
      fun z ↦ (z.2, z.1)
    let e_sw_inv : Msg × (Fin N_senders → Fin n → α) × ({s // s ≠ k} → MOut) × LocRes →
        ((Fin N_senders → Fin n → α) × ({s // s ≠ k} → MOut) × LocRes) × Msg :=
      fun z ↦ (z.2, z.1)
    have hswap : mutualInfoBits (M' k)
        (fun ω ↦ (M k ω, (fun s i ↦ X s i ω), M'other ω, c ω)) P =
        mutualInfoBits (M' k)
          (fun ω ↦ (((fun s i ↦ X s i ω), M'other ω, c ω), M k ω)) P :=
      le_antisymm
        (mutualInfoBits_comp_right (hM' k) ((hXall.prodMk (hM'other.prodMk hc)).prodMk (hM k))
          (Measurable.of_discrete (f := e_sw)))
        (mutualInfoBits_comp_right (hM' k) ((hM k).prodMk (hXall.prodMk (hM'other.prodMk hc)))
          (Measurable.of_discrete (f := e_sw_inv)))
    rw [hswap]
    have hch := condMutualInfoBits_chain (hM' k) (hXall.prodMk (hM'other.prodMk hc)) (hM k)
    have hcmi0 : condMutualInfoBits (M' k)
        (fun ω ↦ ((fun s i ↦ X s i ω), M'other ω, c ω)) (M k) P = 0 := hshield
    linarith
  linarith

/-- **Summed multipartite $\mathcal{IC}$ inequality** (Eq. `(8)` / `ap1:seven`, L515, with the
sum $\sum_{k=1}^{N-1}$ on the right-hand side restored). -/
theorem multipartiteIC_summed {N_senders n : ℕ}
    {Ω Msg MOut LocRes Guess α : Type*} [MeasurableSpace Ω]
    [Fintype Msg] [MeasurableSpace Msg] [MeasurableSingletonClass Msg]
    [Fintype MOut] [MeasurableSpace MOut] [MeasurableSingletonClass MOut]
    [Fintype LocRes] [MeasurableSpace LocRes] [MeasurableSingletonClass LocRes]
    [MeasurableSpace Guess]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N_senders → Fin n → Ω → α)
    (M : Fin N_senders → Ω → Msg) (M' : Fin N_senders → Ω → MOut)
    (c : Ω → LocRes) (g : Fin n → (Fin N_senders → MOut) × LocRes → Guess)
    (hX : ∀ s i, AEMeasurable (X s i) P) (hM : ∀ s, AEMeasurable (M s) P)
    (hM' : ∀ s, AEMeasurable (M' s) P) (hc : AEMeasurable c P)
    (hind : ∀ k : Fin N_senders, (fun ω i ↦ X k i ω) ⟂ᵢ[P]
      (fun ω ↦ ((fun s : {s // s ≠ k} ↦ fun i ↦ X s.1 i ω),
        (fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω)))
    (hshield : ∀ k : Fin N_senders, condMutualInfoBits (M' k)
      (fun ω ↦ ((fun s i ↦ X s i ω), (fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω)) (M k) P = 0)
    (C : Fin N_senders → ℝ) (hcap : ∀ k : Fin N_senders, mutualInfoBits (M' k) (M k) P ≤ C k) :
    let Mvec : Ω → (Fin N_senders → MOut) := fun ω s ↦ M' s ω
    let Xother_i (k : Fin N_senders) (i : Fin n) : Ω → ({s // s ≠ k} → α) := fun ω s ↦ X s.1 i ω
    let G (i : Fin n) : Ω → Guess := fun ω ↦ g i (Mvec ω, c ω)
    ∑ k : Fin N_senders, ∑ i : Fin n,
        mutualInfoBits (X k i) (fun ω ↦ (Xother_i k i ω, Mvec ω, G i ω)) P ≤
      ∑ k : Fin N_senders, C k + ∑ k : Fin N_senders, ∑ i : Fin n,
        mutualInfoBits
          (fun ω (j : Fin (n - 1 - i.val)) ↦ X k ⟨i.val + 1 + j.val, by omega⟩ ω) (X k i) P := by
  intro Mvec Xother_i G
  have hper := fun k : Fin N_senders ↦ multipartiteIC_perSender k X M M' c g hX hM hM' hc
    (hind k) (hshield k) (C k) (hcap k)
  calc ∑ k : Fin N_senders, ∑ i : Fin n,
        mutualInfoBits (X k i) (fun ω ↦ (Xother_i k i ω, Mvec ω, G i ω)) P
      ≤ ∑ k : Fin N_senders, (C k + ∑ i : Fin n, mutualInfoBits
          (fun ω (j : Fin (n - 1 - i.val)) ↦ X k ⟨i.val + 1 + j.val, by omega⟩ ω) (X k i) P) :=
        Finset.sum_le_sum fun k _ ↦ hper k
    _ = ∑ k : Fin N_senders, C k + ∑ k : Fin N_senders, ∑ i : Fin n, mutualInfoBits
          (fun ω (j : Fin (n - 1 - i.val)) ↦ X k ⟨i.val + 1 + j.val, by omega⟩ ω) (X k i) P :=
        Finset.sum_add_distrib

private lemma mutualInfoBits_fin_zero_left {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    (U : Ω → Fin 0 → α) {V : Ω → β} (hV : AEMeasurable V P) :
    mutualInfoBits U V P = 0 := by
  rw [show U = fun _ ↦ default by funext ω j; exact Fin.elim0 j,
    mutualInfoBits_const_left default hV]

/-- **Counterexample to the unsummed-$k$ right-hand side of Eq. `(8)`** (`main.tex` L190 vs
Supplementary Material `ap1:seven`, L515): for $N = 3$ ($2$ senders) and $n = 2$, let $(U, V)$ be
independent uniform bits, set $X_0^0 = X_1^0 = U$, $X_0^1 = X_1^1 = V$, noiseless messages
$M_0' = M_0 = U$ and $M_1' = M_1 = V$ with $C_0 = C_1 = 1$, trivial local resource $c$, and
constant decoder $g$. All hypotheses of `multipartiteIC_summed` hold, yet for every fixed sender
$k_0$, the LHS equals $4$ while the unsummed RHS equals $2 + 1 = 3$. -/
theorem published_multipartiteIC_unsummed_k_counterexample :
    ∃ (P : Measure (Bool × Bool)) (X : Fin 2 → Fin 2 → Bool × Bool → Bool)
      (M M' : Fin 2 → Bool × Bool → Bool) (c : Bool × Bool → Unit)
      (g : Fin 2 → (Fin 2 → Bool) × Unit → Bool) (C : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧ (∀ s i, AEMeasurable (X s i) P) ∧
      (∀ s, AEMeasurable (M s) P) ∧ (∀ s, AEMeasurable (M' s) P) ∧ AEMeasurable c P ∧
      (∀ k : Fin 2, (fun ω i ↦ X k i ω) ⟂ᵢ[P]
        (fun ω ↦ ((fun s : {s // s ≠ k} ↦ fun i ↦ X s.1 i ω),
          (fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω))) ∧
      (∀ k : Fin 2, condMutualInfoBits (M' k)
        (fun ω ↦ ((fun s i ↦ X s i ω), (fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω)) (M k) P = 0) ∧
      (∀ k : Fin 2, mutualInfoBits (M' k) (M k) P ≤ C k) ∧
      (∀ k₀ : Fin 2,
        ∑ k : Fin 2, ∑ i : Fin 2, mutualInfoBits (X k i)
            (fun ω ↦ ((fun s : {s : Fin 2 // s ≠ k} ↦ X s.1 i ω),
              (fun s ↦ M' s ω), g i ((fun s ↦ M' s ω), c ω))) P >
        ∑ k : Fin 2, C k + ∑ i : Fin 2, mutualInfoBits
            (fun ω (j : Fin (2 - 1 - i.val)) ↦ X k₀ ⟨i.val + 1 + j.val, by omega⟩ ω)
            (X k₀ i) P) := by
  let P : Measure (Bool × Bool) := unifBoolPair
  let M : Fin 2 → Bool × Bool → Bool := fun k ω ↦ if k = 0 then ω.1 else ω.2
  let X : Fin 2 → Fin 2 → Bool × Bool → Bool := fun k _ ↦ M k
  let c : Bool × Bool → Unit := fun _ ↦ ()
  let g : Fin 2 → (Fin 2 → Bool) × Unit → Bool := fun _ _ ↦ false
  let C : Fin 2 → ℝ := fun _ ↦ 1
  have hM : ∀ s, AEMeasurable (M s) P := fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX : ∀ s i, AEMeasurable (X s i) P := fun s _ ↦ hM s
  have hc : AEMeasurable c P := aemeasurable_const
  have hHM : ∀ k : Fin 2, shannonEntropyBits (M k) P = 1 := fun k ↦ by
    fin_cases k <;> [exact shannonEntropyBits_unifBool_map Measure.fst_prod;
      exact shannonEntropyBits_unifBool_map Measure.snd_prod]
  have hind : ∀ k : Fin 2, (fun ω i ↦ X k i ω) ⟂ᵢ[P]
      (fun ω ↦ ((fun s : {s // s ≠ k} ↦ fun i ↦ X s.1 i ω),
        (fun s : {s // s ≠ k} ↦ M s.1 ω), c ω)) := fun k ↦ by
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · have hr : (fun ω : Bool × Bool ↦ ((fun s : {s : Fin 2 // s ≠ 0} ↦ fun i ↦ X s.1 i ω),
          (fun s : {s : Fin 2 // s ≠ 0} ↦ M s.1 ω), c ω)) =
          fun ω ↦ (fun _ _ ↦ ω.2, fun _ ↦ ω.2, ()) := by
        funext ω; ext1 <;> [(funext ⟨s, hs⟩ _; fin_cases s <;> [exact absurd rfl hs; rfl]);
          (ext1 <;> [(funext ⟨s, hs⟩; fin_cases s <;> [exact absurd rfl hs; rfl]); rfl])]
      rw [hr]
      exact indepFun_prod (X := fun b _ ↦ b) (Y := fun b ↦ (fun _ _ ↦ b, fun _ ↦ b, ()))
        Measurable.of_discrete Measurable.of_discrete
    · have hr : (fun ω : Bool × Bool ↦ ((fun s : {s : Fin 2 // s ≠ 1} ↦ fun i ↦ X s.1 i ω),
          (fun s : {s : Fin 2 // s ≠ 1} ↦ M s.1 ω), c ω)) =
          fun ω ↦ (fun _ _ ↦ ω.1, fun _ ↦ ω.1, ()) := by
        funext ω; ext1 <;> [(funext ⟨s, hs⟩ _; fin_cases s <;> [rfl; exact absurd rfl hs]);
          (ext1 <;> [(funext ⟨s, hs⟩; fin_cases s <;> [rfl; exact absurd rfl hs]); rfl])]
      rw [hr]
      exact (indepFun_prod (X := fun b ↦ (fun _ _ ↦ b, fun _ ↦ b, ())) (Y := fun b _ ↦ b)
        Measurable.of_discrete Measurable.of_discrete).symm
  have hshield : ∀ k : Fin 2, condMutualInfoBits (M k)
      (fun ω ↦ ((fun s i ↦ X s i ω), (fun s : {s // s ≠ k} ↦ M s.1 ω), c ω)) (M k) P = 0 :=
    fun k ↦ condMutualInfoBits_comp_self_left id measurable_id
      Measurable.of_discrete.aemeasurable (hM k)
  have hcap : ∀ k : Fin 2, mutualInfoBits (M k) (M k) P ≤ C k := fun k ↦ by
    rw [mutualInfoBits_eq_sub_cond (hM k) (hM k), hHM k, condEntropyBits_def]
    linarith [div_nonneg (condEntropyRVReal_nonneg (M k) (M k) P) log_two_pos.le,
      show C k = 1 from rfl]
  have hlhs : ∀ k i : Fin 2, mutualInfoBits (X k i)
      (fun ω ↦ ((fun s : {s : Fin 2 // s ≠ k} ↦ X s.1 i ω),
        (fun s ↦ M s ω), g i ((fun s ↦ M s ω), c ω))) P = 1 := fun k i ↦ by
    let Z : Bool × Bool → ({s : Fin 2 // s ≠ k} → Bool) × (Fin 2 → Bool) × Bool :=
      fun ω ↦ ((fun s ↦ X s.1 i ω), (fun s ↦ M s ω), g i ((fun s ↦ M s ω), c ω))
    have hZ : AEMeasurable Z P := Measurable.of_discrete.aemeasurable
    have hce0 : condEntropyRVReal (X k i) Z P = 0 := by
      change condEntropyRVReal ((fun z : _ × (Fin 2 → Bool) × Bool ↦ z.2.1 k) ∘ Z) Z P = 0
      exact condEntropyRVReal_comp_self Measurable.of_discrete hZ
    rw [mutualInfoBits_eq_sub_cond (hX k i) hZ, condEntropyBits_def, hce0, zero_div, sub_zero]
    exact hHM k
  refine ⟨P, X, M, M, c, g, C, inferInstance, hX, hM, hM, hc, hind, hshield, hcap, fun k₀ ↦ ?_⟩
  let U₀ : Bool × Bool → Fin (2 - 1 - (0 : Fin 2).val) → Bool :=
    fun ω j ↦ X k₀ ⟨(0 : Fin 2).val + 1 + j.val, by omega⟩ ω
  have hrhs0 : mutualInfoBits U₀ (X k₀ 0) P ≤ 1 := by
    have hU : AEMeasurable U₀ P := Measurable.of_discrete.aemeasurable
    rw [mutualInfoBits_comm hU (hX k₀ 0), mutualInfoBits_eq_sub_cond (hX k₀ 0) hU,
      condEntropyBits_def]
    linarith [div_nonneg (condEntropyRVReal_nonneg (X k₀ 0) U₀ P) log_two_pos.le, hHM k₀]
  have hrhs1 : mutualInfoBits (fun ω (j : Fin (2 - 1 - (1 : Fin 2).val)) ↦
      X k₀ ⟨(1 : Fin 2).val + 1 + j.val, by omega⟩ ω) (X k₀ 1) P = 0 :=
    mutualInfoBits_fin_zero_left _ (hX k₀ 1)
  simp only [Fin.sum_univ_two, hlhs, hrhs1, add_zero]
  linarith [show C 0 = 1 from rfl, show C 1 = 1 from rfl]

/-- **Sharpness of cross-sender input independence** (`hind` in `multipartiteIC_summed`,
`ap1:three` $\to$ `ap1:four`, L492): for $N = 3$ ($2$ senders) and $n = 2$, let $(U, V)$ be
independent uniform bits and give both senders identical inputs $(X_0^k, X_1^k) = (U, V)$ with
zero-capacity constant messages $M_k' = M_k = \mathrm{false}$ ($C_k = 0$), trivial local resource
$c$, and constant decoder $g$. Markov shielding, channel bounds, individual sender-to-receiver
independence $\mathbf{x}^k \perp (\mathbf{M'}_{-k}, c)$, and intra-sender input independence
$\sum_i I_2(X_{> i}^k : X_i^k) = 0$ all hold, yet the LHS of `multipartiteIC_summed` equals
$4 > 0$. -/
theorem multipartiteIC_without_input_indep_counterexample :
    ∃ (P : Measure (Bool × Bool)) (X : Fin 2 → Fin 2 → Bool × Bool → Bool)
      (M M' : Fin 2 → Bool × Bool → Bool) (c : Bool × Bool → Unit)
      (g : Fin 2 → (Fin 2 → Bool) × Unit → Bool) (C : Fin 2 → ℝ),
      IsProbabilityMeasure P ∧ (∀ s i, AEMeasurable (X s i) P) ∧
      (∀ s, AEMeasurable (M s) P) ∧ (∀ s, AEMeasurable (M' s) P) ∧ AEMeasurable c P ∧
      (∀ k : Fin 2, condMutualInfoBits (M' k)
        (fun ω ↦ ((fun s i ↦ X s i ω), (fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω)) (M k) P = 0) ∧
      (∀ k : Fin 2, mutualInfoBits (M' k) (M k) P ≤ C k) ∧
      (∀ k : Fin 2, (fun ω i ↦ X k i ω) ⟂ᵢ[P]
        (fun ω ↦ ((fun s : {s // s ≠ k} ↦ M' s.1 ω), c ω))) ∧
      (∀ k : Fin 2, ∑ i : Fin 2, mutualInfoBits
        (fun ω (j : Fin (2 - 1 - i.val)) ↦ X k ⟨i.val + 1 + j.val, by omega⟩ ω) (X k i) P = 0) ∧
      (∑ k : Fin 2, ∑ i : Fin 2, mutualInfoBits (X k i)
          (fun ω ↦ ((fun s : {s : Fin 2 // s ≠ k} ↦ X s.1 i ω),
            (fun s ↦ M' s ω), g i ((fun s ↦ M' s ω), c ω))) P >
        ∑ k : Fin 2, C k + ∑ k : Fin 2, ∑ i : Fin 2, mutualInfoBits
          (fun ω (j : Fin (2 - 1 - i.val)) ↦ X k ⟨i.val + 1 + j.val, by omega⟩ ω) (X k i) P) := by
  let P : Measure (Bool × Bool) := unifBoolPair
  let X : Fin 2 → Fin 2 → Bool × Bool → Bool := fun _ i ω ↦ if i = 0 then ω.1 else ω.2
  let M : Fin 2 → Bool × Bool → Bool := fun _ _ ↦ false
  let c : Bool × Bool → Unit := fun _ ↦ ()
  let g : Fin 2 → (Fin 2 → Bool) × Unit → Bool := fun _ _ ↦ false
  let C : Fin 2 → ℝ := fun _ ↦ 0
  have hX : ∀ s i, AEMeasurable (X s i) P := fun _ _ ↦ Measurable.of_discrete.aemeasurable
  have hM : ∀ s, AEMeasurable (M s) P := fun _ ↦ aemeasurable_const
  have hc : AEMeasurable c P := aemeasurable_const
  have hHX : ∀ k i : Fin 2, shannonEntropyBits (X k i) P = 1 := fun _ i ↦ by
    fin_cases i <;> [exact shannonEntropyBits_unifBool_map Measure.fst_prod;
      exact shannonEntropyBits_unifBool_map Measure.snd_prod]
  have hshield : ∀ k : Fin 2, condMutualInfoBits (M k)
      (fun ω ↦ ((fun s i ↦ X s i ω), (fun s : {s // s ≠ k} ↦ M s.1 ω), c ω)) (M k) P = 0 :=
    fun k ↦ condMutualInfoBits_comp_self_left id measurable_id
      Measurable.of_discrete.aemeasurable (hM k)
  have hcap : ∀ k : Fin 2, mutualInfoBits (M k) (M k) P ≤ C k := fun k ↦ by
    rw [show M k = fun _ ↦ false from rfl, mutualInfoBits_const_left false aemeasurable_const]
  have hind_sr : ∀ k : Fin 2, (fun ω i ↦ X k i ω) ⟂ᵢ[P]
      (fun ω ↦ ((fun s : {s // s ≠ k} ↦ M s.1 ω), c ω)) := fun k ↦
    indepFun_const_right (fun ω i ↦ X k i ω) (fun _ ↦ false, ())
  have hintra : ∀ k : Fin 2, ∑ i : Fin 2, mutualInfoBits
      (fun ω (j : Fin (2 - 1 - i.val)) ↦ X k ⟨i.val + 1 + j.val, by omega⟩ ω)
      (X k i) P = 0 := fun k ↦ by
    rw [Fin.sum_univ_two]
    have hi0 : mutualInfoBits (fun ω (j : Fin (2 - 1 - (0 : Fin 2).val)) ↦
        X k ⟨(0 : Fin 2).val + 1 + j.val, by omega⟩ ω) (X k 0) P = 0 := by
      let ψ : Bool → Fin (2 - 1 - (0 : Fin 2).val) → Bool := fun b _ ↦ b
      have hl : (fun ω (j : Fin (2 - 1 - (0 : Fin 2).val)) ↦
          X k ⟨(0 : Fin 2).val + 1 + j.val, by omega⟩ ω) = fun ω ↦ ψ ω.2 := by
        funext ω j; fin_cases j; rfl
      rw [hl]
      exact mutualInfoBits_eq_zero_of_indepFun Measurable.of_discrete.aemeasurable (hX k 0)
        (indepFun_prod measurable_id (Measurable.of_discrete (f := ψ))).symm
    rw [hi0, mutualInfoBits_fin_zero_left _ (hX k 1), add_zero]
  have hlhs : ∀ k i : Fin 2, mutualInfoBits (X k i)
      (fun ω ↦ ((fun s : {s : Fin 2 // s ≠ k} ↦ X s.1 i ω),
        (fun s ↦ M s ω), g i ((fun s ↦ M s ω), c ω))) P = 1 := fun k i ↦ by
    have hsne : ∃ s : {s : Fin 2 // s ≠ k}, True := by
      fin_cases k <;> [exact ⟨⟨1, by decide⟩, trivial⟩; exact ⟨⟨0, by decide⟩, trivial⟩]
    obtain ⟨s₀, _⟩ := hsne
    let Z : Bool × Bool → ({s : Fin 2 // s ≠ k} → Bool) × (Fin 2 → Bool) × Bool :=
      fun ω ↦ ((fun s ↦ X s.1 i ω), (fun s ↦ M s ω), g i ((fun s ↦ M s ω), c ω))
    have hZ : AEMeasurable Z P := Measurable.of_discrete.aemeasurable
    have hce0 : condEntropyRVReal (X k i) Z P = 0 := by
      change condEntropyRVReal
        ((fun z : ({s : Fin 2 // s ≠ k} → Bool) × _ ↦ z.1 s₀) ∘ Z) Z P = 0
      exact condEntropyRVReal_comp_self Measurable.of_discrete hZ
    rw [mutualInfoBits_eq_sub_cond (hX k i) hZ, condEntropyBits_def, hce0, zero_div, sub_zero]
    exact hHX k i
  refine ⟨P, X, M, M, c, g, C, inferInstance, hX, hM, hM, hc, hshield, hcap, hind_sr, hintra, ?_⟩
  simp only [hintra, Finset.sum_const_zero, add_zero, Fin.sum_univ_two, hlhs]
  linarith [show C 0 = 0 from rfl, show C 1 = 0 from rfl]

end MultipartiteICDerivations

end Papers.arxiv_2405_20115

end
