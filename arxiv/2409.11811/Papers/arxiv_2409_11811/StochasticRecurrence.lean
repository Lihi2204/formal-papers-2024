module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Thomas Selig and Haoyue Zhu,
"Abelian and stochastic sandpile models on complete bipartite graphs",
arXiv:2409.11811 (v1), https://arxiv.org/abs/2409.11811.
Original paper copyright (c) 2024 Thomas Selig and Haoyue Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2409_11811/README.md.
-/

public import PaperLib.Combinatorics.Sandpile.Orientation
public import Papers.arxiv_2409_11811.DeterministicRecurrence

/-!
# Stochastically Recurrent Configurations and Stochastic Burning Algorithm

Characterisation of stochastically recurrent sandpile configurations on $K_{m, n}^0$, concrete
stochastic stabilisation traces, separation of deterministic and stochastic recurrence, and the
linear-time stochastic burning algorithm.

## Main declarations

- `fig2Step1Config`, `fig2Step2Config`, `fig2FinalConfig`, `fig2Stack`,
  `fig2_reflTransGen_stoStackStep`, `stoStab_fig1InitConfig_fig2FinalConfig_pos`,
  `stoStab_fig1InitConfig_fig1FinalConfig_pos`: explicit 3-step stochastic stabilisation trace of
  $(2, 1; 0, 2)$ to $(1, 0; 1, 2)$ on $K_{2, 2}^0$ and positive `stoStab` support on both
  $(1, 0; 1, 2)$ and $(1, 0; 2, 1)$.
- `IsStoRecBipartite`, `isStoRecBipartite_iff_isStoRecurrent`,
  `isStoRecBipartite_iff_ae_infinite_visits`, `IsForbiddenSubconfig`,
  `isForbiddenSubconfig_zero_univ`, `zeroStableBipartiteConfig`, `not_isStoRecBipartite_zero`,
  `isStoRecurrent_completeBipartite_iff_forall_subsets`, `isStoRecBipartite_iff_forall_subsets`,
  `isStoRecBipartite_iff_not_exists_isForbiddenSubconfig`, `IsDetRecBipartite.isStoRecBipartite`,
  `isStoRecBipartite_perm_iff`, `isStoRecBipartite_sort_iff`, `StoSortedRec`,
  `level_nonneg_of_isStoRecBipartite`, `level_bounds_of_isStoRecBipartite`: stochastic recurrence
  on $K_{m, n}^0$, parameter independence across $p \in (0, 1)$, forbidden-subconfiguration
  characterisation, coordinate-permutation and sorting invariance, sorted stochastically recurrent
  configurations $\mathrm{StoSortedRec}_{m, n}$, and sharp level bounds
  $0 \le \mathrm{level}(c) \le m(n - 1)$.
- `isStoRecurrent_completeBipartite_iff_forall_prefix_le`,
  `isStoRecBipartite_iff_forall_prefix_le`, `isStoRecBipartite_iff_forall_prefix_le_of_isSorted`,
  `sum_thresholdCount_le_sum_bot_of_isStoRecBipartite`,
  `level_eq_natCast_sub_of_isStoRecBipartite`, `ex23Config`, `ex23Config_properties`: linear
  prefix-sum characterisation $\sum_{r \le j} k_r \le \sum_{r \le j} \tilde{c}^b_r$ of stochastic
  recurrence, exact `ℕ` level difference formula, and concrete witness
  $(3, 1, 3, 2, 3; 2, 0, 4, 3) \in \mathrm{StoRec}_{5, 4} \setminus \mathrm{DetRec}_{5, 4}$.
- `checkPrefixSumsAux`, `stoBurningAlgoRun`, `stoBurningAlgo`, `stoBurningAlgoSteps`,
  `stoBurningAlgo_eq_true_iff_isStoRecBipartite`, `stoBurningAlgoSteps_le`,
  `exists_linear_bound_stoBurningAlgoSteps`: linear-time $O(m + n)$ stochastic burning algorithm
  for $\mathrm{Stable}_{m, n}$.

## Source correspondence

- `SSM_CompBip_ArXiv.tex` (`arXiv:2409.11811v1`):
  - `\label{fig:Stostab}` (stochastic stabilisation trace on $K_{2, 2}^0$): `fig2Step1Config`,
    `fig2Step2Config`, `fig2FinalConfig`, `fig2Stack`, `fig2_stoStackStep_one`,
    `fig2_stoStackStep_two`, `fig2_stoStackStep_three`, `fig2_reflTransGen_stoStackStep`,
    `stoStab_fig1InitConfig_fig2FinalConfig_pos`, `stoStab_fig1InitConfig_fig1FinalConfig_pos`.
  - `\label{sec:intro}`, `\label{eq:def_level}` ($\mathrm{StoRec}_{m, n}$,
    $\mathrm{StoSortedRec}_{m, n}$, level bounds): `IsStoRecBipartite`,
    `isStoRecBipartite_iff_isStoRecurrent`, `IsDetRecBipartite.isStoRecBipartite`, `StoSortedRec`,
    `level_nonneg_of_isStoRecBipartite`, `level_bounds_of_isStoRecBipartite`.
  - `\label{thm:charac_forbidden_subconfig}`, `\label{eq:forbidden_subconfig}` (forbidden
    subconfiguration characterisation): `IsForbiddenSubconfig`,
    `isStoRecurrent_completeBipartite_iff_forall_subsets`, `isStoRecBipartite_iff_forall_subsets`,
    `isStoRecBipartite_iff_not_exists_isForbiddenSubconfig`.
  - `\label{thm:charac}`, `\label{ex:SR_config}` (prefix-sum characterisation,
    level formula, and concrete $K_{5, 4}^0$ example):
    `isStoRecurrent_completeBipartite_iff_forall_prefix_le`,
    `isStoRecBipartite_iff_forall_prefix_le`,
    `isStoRecBipartite_iff_forall_prefix_le_of_isSorted`,
    `sum_thresholdCount_le_sum_bot_of_isStoRecBipartite`,
    `level_eq_natCast_sub_of_isStoRecBipartite`, `ex23Config`, `ex23Config_properties`.
  - `\label{subsec:burning_SSM}`,
    `\label{thm:burning}` (linear-time stochastic burning algorithm): `checkPrefixSumsAux`,
    `stoBurningAlgoRun`, `stoBurningAlgo`, `stoBurningAlgoSteps`,
    `stoBurningAlgo_eq_true_iff_isStoRecBipartite`, `stoBurningAlgoSteps_le`,
    `exists_linear_bound_stoBurningAlgoSteps`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11811

/-! ### 1. Concrete stochastic stabilisation trace on `K_{2, 2}^0` -/

section ConcreteStoTrace

private theorem fig1InitConfig_eq : fig1InitConfig = ⟨![2, 1], ![0, 2]⟩ := rfl

/-- Configuration $(1, 1; 0, 3) \in \mathrm{Config}_{2, 2}$ obtained from $(2, 1; 0, 2)$ after top
vertex $v^t_1$ retains the grain toward $v^b_1$ and sends one grain to $v^b_2$. -/
def fig2Step1Config : BipartiteConfig 2 2 := ⟨![1, 1], ![0, 3]⟩

/-- Configuration $(1, 2; 0, 1) \in \mathrm{Config}_{2, 2}$ obtained from $(1, 1; 0, 3)$ after
bottom vertex $v^b_2$ sends one grain to the sink $v^t_0$, retains the grain toward $v^t_1$, and
sends one grain to $v^t_2$. -/
def fig2Step2Config : BipartiteConfig 2 2 := ⟨![1, 2], ![0, 1]⟩

/-- Terminal stable configuration $(1, 0; 1, 2) \in \mathrm{Stable}_{2, 2}$ obtained after top
vertex $v^t_2$ sends one grain to each of $v^b_1$ and $v^b_2$. -/
def fig2FinalConfig : StableBipartiteConfig 2 2 :=
  ⟨⟨![1, 0], ![1, 2]⟩, ⟨by decide, by decide⟩⟩

/-- Odometer after the first stochastic toppling step at `.inl 0`. -/
def fig2Odometer1 : Fin 2 ⊕ Fin 2 → ℕ := Pi.single (.inl 0) 1

/-- Odometer after toppling `.inl 0` followed by `.inr 1`. -/
def fig2Odometer2 : Fin 2 ⊕ Fin 2 → ℕ := fig2Odometer1 + Pi.single (.inr 1) 1

/-- Terminal odometer after toppling `.inl 0`, `.inr 1`, and `.inl 1`. -/
def fig2FinalOdometer : Fin 2 ⊕ Fin 2 → ℕ := fig2Odometer2 + Pi.single (.inl 1) 1

/-- Concrete instruction stack on $K_{2, 2}^0$ realising the stochastic toppling trajectory
$(2, 1; 0, 2) \to (1, 1; 0, 3) \to (1, 2; 0, 1) \to (1, 0; 1, 2)$. -/
def fig2Stack : (completeBipartiteSinkGraph 2 2).InstructionStack := fun q x ↦
  match q.1, q.2, x.1 with
  | .inl 0, 0, some (.inr 1) => true
  | .inl 0, 0, _ => false
  | .inr 1, 0, none => true
  | .inr 1, 0, some (.inl 1) => true
  | .inr 1, 0, _ => false
  | .inl 1, 0, _ => true
  | _, _, _ => true

/-- First stochastic stack step on $K_{2, 2}^0$: `(2, 1; 0, 2) → (1, 1; 0, 3)` at `.inl 0`. -/
theorem fig2_stoStackStep_one :
    (completeBipartiteSinkGraph 2 2).StoStackStep fig2Stack
      (fig1InitConfig.toVertexFun, 0) (fig2Step1Config.toVertexFun, fig2Odometer1) := by
  rw [SimpleGraph.stoStackStep_iff]
  refine ⟨.inl 0, ?_, ?_, ?_⟩
  · rw [fig1InitConfig_eq, degree_top]
    decide
  · rw [fig1InitConfig_eq]
    funext u
    rcases u with i | j
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  · simp [fig2Odometer1]

/-- Second stochastic stack step on $K_{2, 2}^0$: `(1, 1; 0, 3) → (1, 2; 0, 1)` at `.inr 1`. -/
theorem fig2_stoStackStep_two :
    (completeBipartiteSinkGraph 2 2).StoStackStep fig2Stack
      (fig2Step1Config.toVertexFun, fig2Odometer1)
      (fig2Step2Config.toVertexFun, fig2Odometer2) := by
  rw [SimpleGraph.stoStackStep_iff]
  refine ⟨.inr 1, ?_, ?_, rfl⟩
  · rw [degree_bot]
    decide
  · funext u
    rcases u with i | j
    · fin_cases i <;> decide
    · fin_cases j <;> decide

/-- Third stochastic stack step on $K_{2, 2}^0$: `(1, 2; 0, 1) → (1, 0; 1, 2)` at `.inl 1`. -/
theorem fig2_stoStackStep_three :
    (completeBipartiteSinkGraph 2 2).StoStackStep fig2Stack
      (fig2Step2Config.toVertexFun, fig2Odometer2)
      (fig2FinalConfig.1.toVertexFun, fig2FinalOdometer) := by
  rw [SimpleGraph.stoStackStep_iff]
  refine ⟨.inl 1, ?_, ?_, rfl⟩
  · rw [degree_top]
    decide
  · funext u
    rcases u with i | j
    · fin_cases i <;> decide
    · fin_cases j <;> decide

/-- Three-step instruction-stack reduction on $K_{2, 2}^0$ from `(fig1InitConfig, 0)` to
`(fig2FinalConfig, fig2FinalOdometer)` under `fig2Stack`. -/
theorem fig2_reflTransGen_stoStackStep :
    Relation.ReflTransGen ((completeBipartiteSinkGraph 2 2).StoStackStep fig2Stack)
      (fig1InitConfig.toVertexFun, 0) (fig2FinalConfig.1.toVertexFun, fig2FinalOdometer) :=
  .head fig2_stoStackStep_one (.head fig2_stoStackStep_two (.single fig2_stoStackStep_three))

/-- For every coin bias `p ∈ (0, 1)`, stochastic stabilisation of `(2, 1; 0, 2)` on $K_{2, 2}^0$
assigns strictly positive probability to `(1, 0; 1, 2)` (`fig2FinalConfig`). -/
theorem stoStab_fig1InitConfig_fig2FinalConfig_pos (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    0 < (completeBipartiteSinkGraph 2 2).stoStab (connected_completeBipartiteSinkGraph 2 2)
      p hp fig1InitConfig.toVertexFun (stableBipartiteEquiv 2 2 fig2FinalConfig) :=
  ((completeBipartiteSinkGraph 2 2).stoStab_pos_iff_exists_stoStackStep
    (connected_completeBipartiteSinkGraph 2 2) p hp fig1InitConfig.toVertexFun
    (stableBipartiteEquiv 2 2 fig2FinalConfig)).mpr
      ⟨fig2Stack, fig2FinalOdometer, fig2_reflTransGen_stoStackStep⟩

/-- For every coin bias `p ∈ (0, 1)`, stochastic stabilisation of `(2, 1; 0, 2)` on $K_{2, 2}^0$
also assigns strictly positive probability to the deterministic outcome `(1, 0; 2, 1)`
(`fig1FinalConfig`), which is distinct from `fig2FinalConfig`. -/
theorem stoStab_fig1InitConfig_fig1FinalConfig_pos (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    fig1FinalConfig ≠ fig2FinalConfig ∧
    0 < (completeBipartiteSinkGraph 2 2).stoStab (connected_completeBipartiteSinkGraph 2 2)
      p hp fig1InitConfig.toVertexFun (stableBipartiteEquiv 2 2 fig1FinalConfig) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨τ, hτ⟩ :=
    (completeBipartiteSinkGraph 2 2).exists_reflTransGen_stoStackStep_allTrueStack
      fig1_reflTransGen_detToppleStep 0
  exact ((completeBipartiteSinkGraph 2 2).stoStab_pos_iff_exists_stoStackStep
    (connected_completeBipartiteSinkGraph 2 2) p hp fig1InitConfig.toVertexFun
    (stableBipartiteEquiv 2 2 fig1FinalConfig)).mpr
      ⟨(completeBipartiteSinkGraph 2 2).allTrueStack, τ, hτ⟩

end ConcreteStoTrace

/-! ### 2. Stochastic recurrence and forbidden subconfigurations on `K_{m, n}^0` -/

section StoRec

/-- A stable configuration $c \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$ (`n ≥ 1`) is
**stochastically recurrent** ($c \in \mathrm{StoRec}_{m, n}$) if its image under
`stableBipartiteEquiv m n` is stochastically recurrent for the SSM Markov chain on
`completeBipartiteSinkGraph m n` for every parameter $p \in (0, 1)$. -/
def IsStoRecBipartite {m n : ℕ} [NeZero n] (c : StableBipartiteConfig m n) : Prop :=
  ∀ (p : ℝ) (hp : p ∈ Set.Ioo 0 1),
    (completeBipartiteSinkGraph m n).IsStoRecurrent
      (connected_completeBipartiteSinkGraph m n) p hp (stableBipartiteEquiv m n c)

theorem isStoRecBipartite_def {m n : ℕ} [NeZero n] (c : StableBipartiteConfig m n) :
    IsStoRecBipartite c =
      ∀ (p : ℝ) (hp : p ∈ Set.Ioo 0 1),
        (completeBipartiteSinkGraph m n).IsStoRecurrent
          (connected_completeBipartiteSinkGraph m n) p hp (stableBipartiteEquiv m n c) := rfl

/-- By parameter independence of SSM recurrence on `(0, 1)`, `IsStoRecBipartite c` coincides with
`(completeBipartiteSinkGraph m n).IsStoRecurrent _ p hp (stableBipartiteEquiv m n c)` at any single
coin bias `p ∈ (0, 1)`. -/
theorem isStoRecBipartite_iff_isStoRecurrent {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    IsStoRecBipartite c ↔
      (completeBipartiteSinkGraph m n).IsStoRecurrent
        (connected_completeBipartiteSinkGraph m n) p hp (stableBipartiteEquiv m n c) :=
  ⟨fun h ↦ h p hp, fun h p' hp' ↦
    ((completeBipartiteSinkGraph m n).isStoRecurrent_iff_of_mem_Ioo (p₁ := p) (p₂ := p')
      (connected_completeBipartiteSinkGraph m n) hp hp' (stableBipartiteEquiv m n c)).mp h⟩

@[grind =] theorem isStoRecurrent_stableBipartiteEquiv_iff {m n : ℕ} [NeZero n]
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (c : StableBipartiteConfig m n) :
    (completeBipartiteSinkGraph m n).IsStoRecurrent
        (connected_completeBipartiteSinkGraph m n) p hp (stableBipartiteEquiv m n c) ↔
      IsStoRecBipartite c :=
  (isStoRecBipartite_iff_isStoRecurrent p hp).symm

/-- **Infinite-visit characterisation of `IsStoRecBipartite`**: for every coin bias `p ∈ (0, 1)`, a
stable configuration $c \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$ (`n ≥ 1`) is stochastically
recurrent if and only if, from every initial probability measure $\nu$ on `StableSandpile`, almost
every trajectory of the SSM Markov chain visits `stableBipartiteEquiv m n c` infinitely often. -/
theorem isStoRecBipartite_iff_ae_infinite_visits {m n : ℕ} [NeZero n]
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (c : StableBipartiteConfig m n) :
    IsStoRecBipartite c ↔
      ∀ (ν : MeasureTheory.Measure (completeBipartiteSinkGraph m n).StableSandpile)
        [MeasureTheory.IsProbabilityMeasure ν],
        ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw ν
          ((completeBipartiteSinkGraph m n).ssmKernel
            (connected_completeBipartiteSinkGraph m n) p hp),
          {t : ℕ | ω t = stableBipartiteEquiv m n c}.Infinite := by
  have : Nonempty (Fin m ⊕ Fin n) := ⟨.inr ⟨0, NeZero.pos n⟩⟩
  rw [isStoRecBipartite_iff_isStoRecurrent p hp]
  exact (completeBipartiteSinkGraph m n).isStoRecurrent_iff_ae_infinite_visits
    (connected_completeBipartiteSinkGraph m n) p hp (stableBipartiteEquiv m n c)

/-- A pair of subsets $(A, B) \subseteq [m] \times [n]$ is a **forbidden subconfiguration** for
$c \in \mathrm{Config}_{m, n}$ if $\sum_{i \in A} c^t_i + \sum_{j \in B} c^b_j < |A| \cdot |B|$. -/
def IsForbiddenSubconfig {m n : ℕ} (c : BipartiteConfig m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) : Prop :=
  (∑ i ∈ A, c.top i) + (∑ j ∈ B, c.bot j) < A.card * B.card

theorem isForbiddenSubconfig_def {m n : ℕ} (c : BipartiteConfig m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) :
    IsForbiddenSubconfig c A B =
      ((∑ i ∈ A, c.top i) + (∑ j ∈ B, c.bot j) < A.card * B.card) := rfl

@[simp, grind =] theorem isForbiddenSubconfig_iff {m n : ℕ} {c : BipartiteConfig m n}
    {A : Finset (Fin m)} {B : Finset (Fin n)} :
    IsForbiddenSubconfig c A B ↔
      (∑ i ∈ A, c.top i) + (∑ j ∈ B, c.bot j) < A.card * B.card := Iff.rfl

/-- Computable decidability of `IsForbiddenSubconfig c A B`. -/
instance instDecidableIsForbiddenSubconfig {m n : ℕ} (c : BipartiteConfig m n)
    (A : Finset (Fin m)) (B : Finset (Fin n)) : Decidable (IsForbiddenSubconfig c A B) :=
  decidable_of_iff ((∑ i ∈ A, c.top i) + (∑ j ∈ B, c.bot j) < A.card * B.card)
    isForbiddenSubconfig_iff.symm

/-- **Forbidden-subconfiguration characterisation of stochastic recurrence on $K_{m, n}^0$** at an
explicit parameter `p ∈ (0, 1)`: `c` is stochastically recurrent if and only if
$|A| \cdot |B| \le \sum_{i \in A} c^t_i + \sum_{j \in B} c^b_j$ for all subsets
$A \subseteq [m]$ and $B \subseteq [n]$. -/
theorem isStoRecurrent_completeBipartite_iff_forall_subsets {m n : ℕ} [NeZero n]
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (c : StableBipartiteConfig m n) :
    (completeBipartiteSinkGraph m n).IsStoRecurrent
        (connected_completeBipartiteSinkGraph m n) p hp (stableBipartiteEquiv m n c) ↔
      ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
        A.card * B.card ≤ (∑ i ∈ A, c.1.top i) + (∑ j ∈ B, c.1.bot j) := by
  rw [(completeBipartiteSinkGraph m n).isStoRecurrent_iff_forall_subset_edge_le_sum
    (connected_completeBipartiteSinkGraph m n) p hp (stableBipartiteEquiv m n c)]
  constructor
  · intro hall A B
    have hU := hall (bipartiteSubset A B)
    rw [card_edgeFinset_comap_induce, topSubset_bipartiteSubset, botSubset_bipartiteSubset] at hU
    simpa only [stableBipartiteEquiv_apply_coe, BipartiteConfig.sum_bipartiteSubset_toVertexFun]
      using hU
  · intro hAB U
    rw [card_edgeFinset_comap_induce]
    have hsum : ∑ u ∈ U, (stableBipartiteEquiv m n c : Fin m ⊕ Fin n → ℕ) u =
        (∑ i ∈ topSubset U, c.1.top i) + (∑ j ∈ botSubset U, c.1.bot j) := by
      rw [stableBipartiteEquiv_apply_coe]
      exact BipartiteConfig.sum_subset_toVertexFun c.1 U
    rw [hsum]
    exact hAB (topSubset U) (botSubset U)

/-- **Forbidden-subconfiguration characterisation of `IsStoRecBipartite`**: a stable configuration
$c = (c^t; c^b) \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$ (`n ≥ 1`) is stochastically recurrent
if and only if $|A| \cdot |B| \le \sum_{i \in A} c^t_i + \sum_{j \in B} c^b_j$ for all subsets
$A \subseteq [m]$ and $B \subseteq [n]$. -/
theorem isStoRecBipartite_iff_forall_subsets {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsStoRecBipartite c ↔
      ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
        A.card * B.card ≤ (∑ i ∈ A, c.1.top i) + (∑ j ∈ B, c.1.bot j) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  rw [isStoRecBipartite_iff_isStoRecurrent (1 / 2) hp,
    isStoRecurrent_completeBipartite_iff_forall_subsets (1 / 2) hp c]

/-- Negated forbidden-subconfiguration form: `c` is stochastically recurrent on $K_{m, n}^0$ if and
only if `c.1` contains no forbidden subconfiguration `(A, B)`. -/
theorem isStoRecBipartite_iff_not_exists_isForbiddenSubconfig {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsStoRecBipartite c ↔
      ¬ ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), IsForbiddenSubconfig c.1 A B := by
  rw [isStoRecBipartite_iff_forall_subsets]
  simp [isForbiddenSubconfig_iff]

/-- The all-zero configuration on $K_{m, n}^0$ (`m, n ≥ 1`) has `(Finset.univ, Finset.univ)` as a
forbidden subconfiguration. -/
theorem isForbiddenSubconfig_zero_univ (m n : ℕ) [NeZero m] [NeZero n] :
    IsForbiddenSubconfig (0 : BipartiteConfig m n) Finset.univ Finset.univ := by
  rw [isForbiddenSubconfig_iff]
  simp only [BipartiteConfig.zero_top, BipartiteConfig.zero_bot, Pi.zero_apply,
    Finset.sum_const_zero, add_zero, Finset.card_univ, Fintype.card_fin]
  exact Nat.mul_pos (NeZero.pos m) (NeZero.pos n)

/-- The all-zero stable configuration $(0, \dots, 0; 0, \dots, 0) \in \mathrm{Stable}_{m, n}$ on
$K_{m, n}^0$ (`n ≥ 1`). -/
def zeroStableBipartiteConfig (m n : ℕ) [NeZero n] : StableBipartiteConfig m n :=
  ⟨0, ⟨fun _ ↦ NeZero.pos n, fun _ ↦ Nat.succ_pos m⟩⟩

/-- When `m, n ≥ 1`, the all-zero stable configuration on $K_{m, n}^0$ is not stochastically
recurrent (and hence not deterministically recurrent). -/
theorem not_isStoRecBipartite_zero (m n : ℕ) [NeZero m] [NeZero n] :
    ¬ IsStoRecBipartite (zeroStableBipartiteConfig m n) := by
  rw [isStoRecBipartite_iff_not_exists_isForbiddenSubconfig, not_not]
  exact ⟨Finset.univ, Finset.univ, isForbiddenSubconfig_zero_univ m n⟩

/-- Computable decidability of `IsStoRecBipartite`. -/
instance instDecidablePredIsStoRecBipartite (m n : ℕ) [NeZero n] :
    DecidablePred (IsStoRecBipartite (m := m) (n := n)) :=
  fun c ↦ decidable_of_iff
    (∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
      A.card * B.card ≤ (∑ i ∈ A, c.1.top i) + (∑ j ∈ B, c.1.bot j))
    (isStoRecBipartite_iff_forall_subsets c).symm

/-- Every deterministically recurrent configuration on $K_{m, n}^0$ is stochastically recurrent
($\mathrm{DetRec}_{m, n} \subseteq \mathrm{StoRec}_{m, n}$). -/
theorem IsDetRecBipartite.isStoRecBipartite {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsDetRecBipartite c) :
    IsStoRecBipartite c :=
  fun p hp ↦ (isDetRecBipartite_iff.mp hc).isStoRecurrent p hp

/-- The maximal stable configuration $c^{\max}$ on $K_{m, n}^0$ is stochastically recurrent. -/
theorem isStoRecBipartite_maxStableBipartiteConfig (m n : ℕ) [NeZero n] :
    IsStoRecBipartite (maxStableBipartiteConfig m n) :=
  (isDetRecBipartite_maxStableBipartiteConfig m n).isStoRecBipartite

/-- Permuting the top and bottom coordinates of a stable configuration `c` independently preserves
`IsBipartiteStable`. -/
theorem isBipartiteStable_perm_iff {m n : ℕ} (c : BipartiteConfig m n)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    IsBipartiteStable ⟨c.top ∘ σ, c.bot ∘ τ⟩ ↔ IsBipartiteStable c := by
  rw [isBipartiteStable_iff, isBipartiteStable_iff]
  exact ⟨fun ⟨ht, hb⟩ ↦ ⟨fun i ↦ by simpa using ht (σ.symm i),
      fun j ↦ by simpa using hb (τ.symm j)⟩,
    fun ⟨ht, hb⟩ ↦ ⟨fun i ↦ ht (σ i), fun j ↦ hb (τ j)⟩⟩

/-- Independent permutation of top and bottom coordinates on `StableBipartiteConfig m n`. -/
def StableBipartiteConfig.perm {m n : ℕ} (c : StableBipartiteConfig m n)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) : StableBipartiteConfig m n :=
  ⟨⟨c.1.top ∘ σ, c.1.bot ∘ τ⟩, (isBipartiteStable_perm_iff c.1 σ τ).mpr c.2⟩

@[simp, grind =] theorem StableBipartiteConfig.perm_top {m n : ℕ} (c : StableBipartiteConfig m n)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (c.perm σ τ).1.top = c.1.top ∘ σ := rfl

@[simp, grind =] theorem StableBipartiteConfig.perm_bot {m n : ℕ} (c : StableBipartiteConfig m n)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (c.perm σ τ).1.bot = c.1.bot ∘ τ := rfl

/-- Permuting the top and bottom coordinates of a stable configuration independently preserves
`IsStoRecBipartite`. -/
theorem isStoRecBipartite_perm_iff {m n : ℕ} [NeZero n] (c : StableBipartiteConfig m n)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    IsStoRecBipartite (c.perm σ τ) ↔ IsStoRecBipartite c := by
  rw [isStoRecBipartite_iff_forall_subsets, isStoRecBipartite_iff_forall_subsets]
  constructor
  · intro h A B
    have hAB := h (A.map σ.symm.toEmbedding) (B.map τ.symm.toEmbedding)
    simpa [Finset.sum_map] using hAB
  · intro h A B
    have hAB := h (A.map σ.toEmbedding) (B.map τ.toEmbedding)
    simpa [Finset.sum_map] using hAB

/-- Componentwise sorting preserves stochastic recurrence on $K_{m, n}^0$. -/
@[simp, grind =] theorem isStoRecBipartite_sort_iff {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsStoRecBipartite c.sort ↔ IsStoRecBipartite c := by
  have heq : c.sort = c.perm (Tuple.sort c.1.top) (Tuple.sort c.1.bot) := by
    apply StableBipartiteConfig.ext
    rw [StableBipartiteConfig.sort_val, BipartiteConfig.sort_def, inc_def, inc_def]
    rfl
  rw [heq]
  exact isStoRecBipartite_perm_iff c (Tuple.sort c.1.top) (Tuple.sort c.1.bot)

/-- The finite type $\mathrm{StoSortedRec}_{m, n}$ of sorted stochastically recurrent
configurations on $K_{m, n}^0$ (`n ≥ 1`). -/
def StoSortedRec (m n : ℕ) [NeZero n] : Type :=
  {c : StableBipartiteConfig m n // IsSorted c.1 ∧ IsStoRecBipartite c}
  deriving DecidableEq

/-- Constructor for `StoSortedRec m n`. -/
def StoSortedRec.mk {m n : ℕ} [NeZero n] (c : BipartiteConfig m n) (hstab : IsBipartiteStable c)
    (hsort : IsSorted c) (hrec : IsStoRecBipartite ⟨c, hstab⟩) : StoSortedRec m n :=
  ⟨⟨c, hstab⟩, hsort, hrec⟩

@[simp, grind =] theorem StoSortedRec.mk_top {m n : ℕ} [NeZero n] (c : BipartiteConfig m n)
    (hstab : IsBipartiteStable c) (hsort : IsSorted c) (hrec : IsStoRecBipartite ⟨c, hstab⟩) :
    (StoSortedRec.mk c hstab hsort hrec).1.1.top = c.top := rfl

@[simp, grind =] theorem StoSortedRec.mk_bot {m n : ℕ} [NeZero n] (c : BipartiteConfig m n)
    (hstab : IsBipartiteStable c) (hsort : IsSorted c) (hrec : IsStoRecBipartite ⟨c, hstab⟩) :
    (StoSortedRec.mk c hstab hsort hrec).1.1.bot = c.bot := rfl

@[ext] theorem StoSortedRec.ext {m n : ℕ} [NeZero n] {c₁ c₂ : StoSortedRec m n}
    (h : c₁.1.1 = c₂.1.1) : c₁ = c₂ :=
  Subtype.ext (StableBipartiteConfig.ext h)

/-- Computable `Fintype` instance on `StoSortedRec m n`. -/
instance instFintypeStoSortedRec (m n : ℕ) [NeZero n] : Fintype (StoSortedRec m n) :=
  Subtype.fintype fun c : StableBipartiteConfig m n ↦ IsSorted c.1 ∧ IsStoRecBipartite c

/-- Every `c : StoSortedRec m n` is sorted. -/
theorem StoSortedRec.isSorted {m n : ℕ} [NeZero n] (c : StoSortedRec m n) :
    IsSorted c.1.1 := c.2.1

/-- Every `c : StoSortedRec m n` is stochastically recurrent. -/
theorem StoSortedRec.isStoRecBipartite {m n : ℕ} [NeZero n] (c : StoSortedRec m n) :
    IsStoRecBipartite c.1 := c.2.2

/-- Canonical inclusion $\mathrm{DetSortedRec}_{m, n} \hookrightarrow \mathrm{StoSortedRec}_{m, n}$.
-/
def DetSortedRec.toStoSortedRec {m n : ℕ} [NeZero n] (c : DetSortedRec m n) : StoSortedRec m n :=
  ⟨c.1, c.isSorted, c.isDetRecBipartite.isStoRecBipartite⟩

/-- `DetSortedRec.toStoSortedRec` is injective. -/
theorem DetSortedRec.toStoSortedRec_injective (m n : ℕ) [NeZero n] :
    Function.Injective (DetSortedRec.toStoSortedRec (m := m) (n := n)) :=
  fun _ _ h ↦ DetSortedRec.ext (congrArg (fun x ↦ x.1.1) h)

/-- Every stochastically recurrent configuration $c$ on $K_{m, n}^0$ has non-negative level
$0 \le \mathrm{level}(c)$. -/
theorem level_nonneg_of_isStoRecBipartite {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsStoRecBipartite c) :
    0 ≤ level c.1 := by
  have huniv := (isStoRecBipartite_iff_forall_subsets c).mp hc Finset.univ Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at huniv
  have hcast : ((m * n : ℕ) : ℤ) ≤
      (((∑ i : Fin m, c.1.top i) + (∑ j : Fin n, c.1.bot j) : ℕ) : ℤ) :=
    Nat.cast_le.mpr huniv
  push_cast at hcast
  rw [level_def]
  omega

/-- Every stochastically recurrent configuration $c$ on $K_{m, n}^0$ satisfies
$0 \le \mathrm{level}(c) \le m(n - 1)$. -/
theorem level_bounds_of_isStoRecBipartite {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsStoRecBipartite c) :
    0 ≤ level c.1 ∧ level c.1 ≤ (m : ℤ) * ((n : ℤ) - 1) :=
  ⟨level_nonneg_of_isStoRecBipartite hc, level_le_mul_sub_one_of_stable c.2⟩

end StoRec

/-! ### 3. Linear prefix-sum characterisation and concrete `K_{5, 4}^0` separation witness -/

section PrefixCharac

private theorem prefix_top_sum_ineq_of_monotone {m n : ℕ} {ct : Fin m → ℕ}
    (hct : Monotone ct) (q : Fin n) {p : ℕ} (hp_le : p ≤ m) :
    let kq := thresholdCount ct n q
    p * (q.1 + 1) + (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < kq), ct i) ≤
      kq * (q.1 + 1) + (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < p), ct i) := by
  set kq := thresholdCount ct n q
  have hkq_le : kq ≤ m := thresholdCount_le ct n q
  let pref (b : ℕ) : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < b)
  change p * (q.1 + 1) + (∑ i ∈ pref kq, ct i) ≤ kq * (q.1 + 1) + (∑ i ∈ pref p, ct i)
  rcases le_or_gt kq p with hle | hlt
  · let mid : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ kq ≤ i.1 ∧ i.1 < p)
    have hdisj : Disjoint (pref kq) mid := Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
      have := (Finset.mem_filter.mp h₁).2
      have := (Finset.mem_filter.mp h₂).2.1
      omega
    have hunion : pref kq ∪ mid = pref p := by
      ext i
      simp only [pref, mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard_mid : mid.card = p - kq := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, card_fin_filter_lt hp_le, card_fin_filter_lt hkq_le] at hc
      omega
    have hmid_ge : (p - kq) * (q.1 + 1) ≤ ∑ i ∈ mid, ct i := by
      rw [← hcard_mid, ← smul_eq_mul]
      refine Finset.card_nsmul_le_sum mid ct (q.1 + 1) fun i hi ↦ ?_
      have hi_ge : ¬ (i.1 < kq) := not_lt.mpr (Finset.mem_filter.mp hi).2.1
      have hnot_lt : ¬ (ct i < q.1 + 1) :=
        fun h ↦ hi_ge ((apply_lt_succ_iff_lt_thresholdCount hct i q).mp h)
      omega
    have hsum_split : ∑ i ∈ pref p, ct i = (∑ i ∈ pref kq, ct i) + (∑ i ∈ mid, ct i) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hmul : kq * (q.1 + 1) + (p - kq) * (q.1 + 1) = p * (q.1 + 1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hle]
    omega
  · let mid : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ p ≤ i.1 ∧ i.1 < kq)
    have hdisj : Disjoint (pref p) mid := Finset.disjoint_left.mpr fun i h₁ h₂ ↦ by
      have := (Finset.mem_filter.mp h₁).2
      have := (Finset.mem_filter.mp h₂).2.1
      omega
    have hunion : pref p ∪ mid = pref kq := by
      ext i
      simp only [pref, mid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hcard_mid : mid.card = kq - p := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, card_fin_filter_lt hkq_le, card_fin_filter_lt hp_le] at hc
      omega
    have hmid_le : ∑ i ∈ mid, ct i ≤ (kq - p) * (q.1 + 1) := by
      rw [← hcard_mid, ← smul_eq_mul]
      refine Finset.sum_le_card_nsmul mid ct (q.1 + 1) fun i hi ↦ ?_
      have hi_lt : ct i < q.1 + 1 :=
        (apply_lt_succ_iff_lt_thresholdCount hct i q).mpr (Finset.mem_filter.mp hi).2.2
      omega
    have hsum_split : ∑ i ∈ pref kq, ct i = (∑ i ∈ pref p, ct i) + (∑ i ∈ mid, ct i) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hmul : p * (q.1 + 1) + (kq - p) * (q.1 + 1) = kq * (q.1 + 1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hlt.le]
    omega

/-- **Sorted prefix-sum characterisation of stochastic recurrence**: for a sorted stable
configuration $c \in \mathrm{Stable}_{m, n}$ on $K_{m, n}^0$ (`n ≥ 1`), `IsStoRecBipartite c` holds
if and only if $\sum_{r \le j} k_r \le \sum_{r \le j} c^b_r$ for every `j : Fin n`. -/
theorem isStoRecBipartite_iff_forall_prefix_le_of_isSorted {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsSorted c.1) :
    IsStoRecBipartite c ↔
      ∀ j : Fin n,
        (∑ r ∈ Finset.univ.filter (· ≤ j), thresholdCount c.1.top n r) ≤
          (∑ r ∈ Finset.univ.filter (· ≤ j), c.1.bot r) := by
  rw [isSorted_iff] at hc
  rw [isStoRecBipartite_iff_forall_subsets]
  constructor
  · intro hall j
    let A : Finset (Fin m) :=
      Finset.univ.filter (fun i : Fin m ↦ i.1 < thresholdCount c.1.top n j)
    let B : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r ≤ j)
    have hAB := hall A B
    have hA_card : A.card = thresholdCount c.1.top n j :=
      card_fin_filter_lt (thresholdCount_le c.1.top n j)
    have hB_card : B.card = j.1 + 1 := card_fin_filter_le j
    rw [hA_card, hB_card, mul_comm] at hAB
    have htop_id := sum_prefix_add_sum_thresholdCount_of_monotone hc.1 j
    dsimp only [A, B] at hAB
    omega
  · intro hpref A B
    rcases Nat.eq_zero_or_pos B.card with hB0 | hBpos
    · rw [hB0, mul_zero]
      exact Nat.zero_le _
    · have hB_le_n : B.card ≤ n := by simpa only [Fintype.card_fin] using B.card_le_univ
      have hA_le_m : A.card ≤ m := by simpa only [Fintype.card_fin] using A.card_le_univ
      let q : Fin n := ⟨B.card - 1, by omega⟩
      have hq_succ : q.1 + 1 = B.card := by
        dsimp [q]
        omega
      have hB_filt : Finset.univ.filter (fun r : Fin n ↦ r ≤ q) =
          Finset.univ.filter (fun r : Fin n ↦ r.1 < B.card) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hr ↦ ?_, fun hr ↦ Fin.mk_le_of_le_val ?_⟩
        · have hrv : r.1 ≤ B.card - 1 := hr
          omega
        · dsimp [q]
          omega
      have hbot_pref : ∑ r ∈ Finset.univ.filter (· ≤ q), c.1.bot r ≤ ∑ r ∈ B, c.1.bot r := by
        have hinc := sum_prefix_inc_le_sum c.1.bot B
        rwa [inc_eq_self_of_monotone hc.2, ← hB_filt] at hinc
      have htop_pref :
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < A.card), c.1.top i ≤
            ∑ i ∈ A, c.1.top i := by
        have hinc := sum_prefix_inc_le_sum c.1.top A
        rwa [inc_eq_self_of_monotone hc.1] at hinc
      have hkq_id := sum_prefix_add_sum_thresholdCount_of_monotone hc.1 q
      have hkq_le := hpref q
      have hcmp := prefix_top_sum_ineq_of_monotone hc.1 q hA_le_m
      rw [← hq_succ]
      have hmul_comm : (q.1 + 1) * thresholdCount c.1.top n q =
          thresholdCount c.1.top n q * (q.1 + 1) := mul_comm _ _
      omega

/-- **Linear prefix-sum characterisation of stochastic recurrence on $K_{m, n}^0$**: a stable
configuration $c = (c^t; c^b) \in \mathrm{Stable}_{m, n}$ (`n ≥ 1`) is stochastically recurrent if
and only if $\sum_{r \le j} k_r \le \sum_{r \le j} \tilde{c}^b_r$ for every `j : Fin n`, where
$\mathrm{inc}(c^b) = (\tilde{c}^b_1, \dots, \tilde{c}^b_n)$ and
$k_r = |\{i \in [m] : c^t_i < r\}|$. -/
theorem isStoRecBipartite_iff_forall_prefix_le {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    IsStoRecBipartite c ↔
      ∀ j : Fin n,
        (∑ r ∈ Finset.univ.filter (· ≤ j), thresholdCount c.1.top n r) ≤
          (∑ r ∈ Finset.univ.filter (· ≤ j), inc c.1.bot r) := by
  rw [← isStoRecBipartite_sort_iff,
    isStoRecBipartite_iff_forall_prefix_le_of_isSorted (isSorted_sort c.1)]
  simp only [StableBipartiteConfig.sort_val, BipartiteConfig.sort_top, BipartiteConfig.sort_bot,
    thresholdCount_inc]

/-- Explicit parameter-$p$ version of `isStoRecBipartite_iff_forall_prefix_le` for any
`p ∈ (0, 1)`. -/
theorem isStoRecurrent_completeBipartite_iff_forall_prefix_le {m n : ℕ} [NeZero n]
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) (c : StableBipartiteConfig m n) :
    (completeBipartiteSinkGraph m n).IsStoRecurrent
        (connected_completeBipartiteSinkGraph m n) p hp (stableBipartiteEquiv m n c) ↔
      ∀ j : Fin n,
        (∑ r ∈ Finset.univ.filter (· ≤ j), thresholdCount c.1.top n r) ≤
          (∑ r ∈ Finset.univ.filter (· ≤ j), inc c.1.bot r) :=
  (isStoRecBipartite_iff_isStoRecurrent p hp).symm.trans
    (isStoRecBipartite_iff_forall_prefix_le c)

/-- Every `c : StoSortedRec m n` satisfies the prefix-sum inequality
$\sum_{r \le j} k_r \le \sum_{r \le j} c^b_r$ for all `j : Fin n`. -/
theorem StoSortedRec.sum_thresholdCount_le_sum_bot {m n : ℕ} [NeZero n] (c : StoSortedRec m n)
    (j : Fin n) :
    (∑ r ∈ Finset.univ.filter (· ≤ j), thresholdCount c.1.1.top n r) ≤
      (∑ r ∈ Finset.univ.filter (· ≤ j), c.1.1.bot r) :=
  (isStoRecBipartite_iff_forall_prefix_le_of_isSorted c.isSorted).mp c.isStoRecBipartite j

/-- For any stochastically recurrent configuration $c$ on $K_{m, n}^0$, the total threshold sum
$\sum_{j=1}^n k_j$ is at most $\sum_{j=1}^n c^b_j$. -/
theorem sum_thresholdCount_le_sum_bot_of_isStoRecBipartite {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsStoRecBipartite c) :
    ∑ j : Fin n, thresholdCount c.1.top n j ≤ ∑ j : Fin n, c.1.bot j := by
  let j_last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
  have hlast := (isStoRecBipartite_iff_forall_prefix_le c).mp hc j_last
  have hall : Finset.univ.filter (fun r : Fin n ↦ r ≤ j_last) = Finset.univ := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Fin.mk_le_of_le_val (Nat.le_sub_one_of_lt r.2)
  rwa [hall, sum_inc] at hlast

/-- Exact non-negative `ℕ`-difference formula for the level of any stochastically recurrent
configuration $c$ on $K_{m, n}^0$:
$\mathrm{level}(c) = \big(\sum_{j=1}^n c^b_j - \sum_{j=1}^n k_j\big)$. -/
theorem level_eq_natCast_sub_of_isStoRecBipartite {m n : ℕ} [NeZero n]
    {c : StableBipartiteConfig m n} (hc : IsStoRecBipartite c) :
    level c.1 =
      (((∑ j : Fin n, c.1.bot j) - (∑ j : Fin n, thresholdCount c.1.top n j) : ℕ) : ℤ) := by
  rw [level_eq_sum_bot_sub_sum_thresholdCount c.2,
    Nat.cast_sub (sum_thresholdCount_le_sum_bot_of_isStoRecBipartite hc)]
  simp

/-- Concrete configuration $c = (3, 1, 3, 2, 3; 2, 0, 4, 3) \in \mathrm{Stable}_{5, 4}$ on
$K_{5, 4}^0$. -/
def ex23Config : StableBipartiteConfig 5 4 :=
  ⟨⟨![3, 1, 3, 2, 3], ![2, 0, 4, 3]⟩, ⟨by decide, by decide⟩⟩

/-- Verification on $c = (3, 1, 3, 2, 3; 2, 0, 4, 3) \in \mathrm{Stable}_{5, 4}$:
$\mathrm{inc}(c^b) = (0, 2, 3, 4)$, $k = (0, 1, 2, 5)$, `c` is stochastically recurrent with
$\mathrm{level}(c) = 1$, and `c` is not deterministically recurrent (since $\tilde{c}^b_4 = 4 < 5 =
k_4$). -/
theorem ex23Config_properties :
    inc ex23Config.1.bot = ![0, 2, 3, 4] ∧
    thresholdCount ex23Config.1.top 4 = ![0, 1, 2, 5] ∧
    IsStoRecBipartite ex23Config ∧
    ¬ IsDetRecBipartite ex23Config ∧
    level ex23Config.1 = 1 := by
  have hinc : inc ex23Config.1.bot = ![0, 2, 3, 4] := by
    have hcs := countSort_eq_ofFn_inc (M := 5) (a := ex23Config.1.bot) (by decide)
    have heval : countSort 5 ex23Config.1.bot = [0, 2, 3, 4] := by decide
    rw [heval] at hcs
    exact List.ofFn_injective (hcs.symm.trans (by decide))
  have hk : thresholdCount ex23Config.1.top 4 = ![0, 1, 2, 5] := by
    funext j
    fin_cases j <;> decide
  have hsto : IsStoRecBipartite ex23Config := by
    rw [isStoRecBipartite_iff_forall_prefix_le, hinc, hk]
    decide
  have hndet : ¬ IsDetRecBipartite ex23Config := by
    rw [isDetRecBipartite_iff_forall_thresholdCount_le, hinc, hk]
    decide
  refine ⟨hinc, hk, hsto, hndet, by decide⟩

end PrefixCharac

/-! ### 4. Linear-time stochastic burning algorithm on `K_{m, n}^0` -/

section StoBurningAlgo

/-- Single-pass prefix-sum comparison loop accumulating `sumK` and `sumC` across `ks` and `bs` and
returning `false` as soon as `sumC < sumK`, paired with its elementary step count. -/
def checkPrefixSumsAux : List ℕ → List ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | [], [], _, _, steps => (true, steps)
  | k :: ks, b :: bs, sumK, sumC, steps =>
      let sumK' := sumK + k
      let sumC' := sumC + b
      if sumC' < sumK' then (false, steps + 1)
      else checkPrefixSumsAux ks bs sumK' sumC' (steps + 1)
  | _, _, _, _, steps => (false, steps + 1)

private theorem checkPrefixSumsAux_eq_true (ks bs : List ℕ) (sumK sumC steps : ℕ)
    (hlen : ks.length = bs.length) :
    (checkPrefixSumsAux ks bs sumK sumC steps).1 = true ↔
      ∀ r : Fin ks.length,
        sumK + (ks.take (r.1 + 1)).sum ≤ sumC + (bs.take (r.1 + 1)).sum := by
  induction ks generalizing bs sumK sumC steps with
  | nil =>
    cases bs with
    | nil => simp [checkPrefixSumsAux]
    | cons _ _ => cases hlen
  | cons k ks ih =>
    cases bs with
    | nil => cases hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hlen' : ks.length = bs.length := Nat.succ.inj hlen
      simp only [checkPrefixSumsAux]
      by_cases hlt : sumC + b < sumK + k
      · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
        refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
        simp
        omega
      · simp only [hlt, ↓reduceIte, ih bs (sumK + k) (sumC + b) (steps + 1) hlen']
        constructor
        · intro htail r
          refine Fin.cases ?_ (fun r' ↦ ?_) r
          · simp
            omega
          · simpa [List.take_succ_cons, add_assoc] using htail r'
        · intro hall r'
          simpa [List.take_succ_cons, add_assoc] using hall r'.succ

private theorem checkPrefixSumsAux_steps_le (ks bs : List ℕ) (sumK sumC steps : ℕ)
    (hlen : ks.length = bs.length) :
    (checkPrefixSumsAux ks bs sumK sumC steps).2 ≤ steps + ks.length := by
  induction ks generalizing bs sumK sumC steps with
  | nil =>
    cases bs with
    | nil => simp [checkPrefixSumsAux]
    | cons _ _ => cases hlen
  | cons k ks ih =>
    cases bs with
    | nil => cases hlen
    | cons b bs =>
      simp only [checkPrefixSumsAux, List.length_cons] at hlen ⊢
      by_cases hlt : sumC + b < sumK + k
      · simp only [hlt, ↓reduceIte]
        omega
      · simp only [hlt, ↓reduceIte]
        have hrec := ih bs (sumK + k) (sumC + b) (steps + 1) (Nat.succ.inj hlen)
        omega

private theorem list_take_ofFn_sum_eq_filter_le {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    ((List.ofFn f).take (j.1 + 1)).sum = ∑ r ∈ Finset.univ.filter (· ≤ j), f r := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · have h0 : Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ 0) = {0} := by
        ext r
        simp
      rw [h0, Finset.sum_singleton]
      simp
    · rw [Fin.val_succ, List.take_succ_cons, List.sum_cons, ih (fun i ↦ f i.succ) j']
      have hfilt : Finset.univ.filter (fun r : Fin (n + 1) ↦ r ≤ j'.succ) =
          insert 0 ((Finset.univ.filter fun r : Fin n ↦ r ≤ j').map (Fin.succEmb n)) := by
        ext r
        refine Fin.cases ?_ (fun r' ↦ ?_) r
        · simp
        · simp [Fin.succ_le_succ_iff]
      rw [hfilt, Finset.sum_insert (by simp), Finset.sum_map]
      rfl

/-- Linear-time execution of the stochastic burning algorithm on $c \in \mathrm{Stable}_{m, n}$:
sorts $c^b$ via `countSort`, computes $k = (k_1, \dots, k_n)$ via `algoK`, and checks all prefix
sums $\sum_{r \le j} k_r \le \sum_{r \le j} \tilde{c}^b_r$ in a single pass, paired with its
elementary step count. -/
def stoBurningAlgoRun {m n : ℕ} (c : StableBipartiteConfig m n) : Bool × ℕ :=
  let cbList := countSort m c.1.bot
  let cbSteps := countSortSteps m c.1.bot
  let kVec := algoK n c.1.top
  let kSteps := algoKSteps n c.1.top
  checkPrefixSumsAux kVec.toList cbList 0 0 (cbSteps + kSteps)

/-- **Linear-time stochastic burning algorithm** on $\mathrm{Stable}_{m, n}$. -/
def stoBurningAlgo {m n : ℕ} (c : StableBipartiteConfig m n) : Bool :=
  (stoBurningAlgoRun c).1

theorem stoBurningAlgo_def {m n : ℕ} (c : StableBipartiteConfig m n) :
    stoBurningAlgo c = (stoBurningAlgoRun c).1 := rfl

/-- Elementary step count of `stoBurningAlgo c`. -/
def stoBurningAlgoSteps {m n : ℕ} (c : StableBipartiteConfig m n) : ℕ :=
  (stoBurningAlgoRun c).2

theorem stoBurningAlgoSteps_def {m n : ℕ} (c : StableBipartiteConfig m n) :
    stoBurningAlgoSteps c = (stoBurningAlgoRun c).2 := rfl

/-- **Correctness of the stochastic burning algorithm**: on $K_{m, n}^0$ (`n ≥ 1`),
`stoBurningAlgo c = true` holds if and only if `c` is stochastically recurrent. -/
theorem stoBurningAlgo_eq_true_iff_isStoRecBipartite {m n : ℕ} [NeZero n]
    (c : StableBipartiteConfig m n) :
    stoBurningAlgo c = true ↔ IsStoRecBipartite c := by
  simp only [stoBurningAlgo, stoBurningAlgoRun]
  have hb_le : ∀ j : Fin n, c.1.bot j ≤ m := fun j ↦ by
    have := c.bot_lt j
    omega
  have hb_list : countSort m c.1.bot = List.ofFn (inc c.1.bot) := countSort_eq_ofFn_inc hb_le
  have hk_list : (algoK n c.1.top).toList = List.ofFn (thresholdCount c.1.top n) := by
    apply List.ext_getElem
    · simp
    · intro r hr₁ hr₂
      rw [List.getElem_ofFn]
      simpa using algoK_getElem_eq_thresholdCount c.1.top ⟨r, by simpa using hr₂⟩
  rw [hb_list, hk_list, checkPrefixSumsAux_eq_true _ _ _ _ _ (by simp),
    isStoRecBipartite_iff_forall_prefix_le]
  constructor
  · intro h j
    have hj := h ⟨j.1, by simp [j.2]⟩
    simpa only [zero_add, list_take_ofFn_sum_eq_filter_le] using hj
  · intro h r
    let j : Fin n := ⟨r.1, by simpa using r.2⟩
    have hj := h j
    rw [← list_take_ofFn_sum_eq_filter_le (thresholdCount c.1.top n) j,
      ← list_take_ofFn_sum_eq_filter_le (inc c.1.bot) j] at hj
    simpa only [zero_add] using hj

/-- **Linear $O(m + n)$ step bound for `stoBurningAlgo`**: for every stable configuration
$c \in \mathrm{Stable}_{m, n}$, `stoBurningAlgoSteps c ≤ 2 * m + 4 * n + 1`. -/
theorem stoBurningAlgoSteps_le {m n : ℕ} (c : StableBipartiteConfig m n) :
    stoBurningAlgoSteps c ≤ 2 * m + 4 * n + 1 := by
  simp only [stoBurningAlgoSteps, stoBurningAlgoRun]
  have hb_le : ∀ j : Fin n, c.1.bot j ≤ m := fun j ↦ by
    have := c.bot_lt j
    omega
  have hcs_steps : countSortSteps m c.1.bot = 2 * n + m + 1 := countSortSteps_eq hb_le
  have hk_steps : algoKSteps n c.1.top = m + n := algoKSteps_eq n c.1.top
  have hb_len : (countSort m c.1.bot).length = n := by
    rw [countSort_eq_ofFn_inc hb_le, List.length_ofFn]
  have hk_len : (algoK n c.1.top).toList.length = n := by simp
  have hloop := checkPrefixSumsAux_steps_le (algoK n c.1.top).toList (countSort m c.1.bot) 0 0
    (countSortSteps m c.1.bot + algoKSteps n c.1.top) (hk_len.trans hb_len.symm)
  omega

/-- Uniform linear-time bound $O(m + n)$ for `stoBurningAlgoSteps` across all dimensions $m, n$ and
inputs $c \in \mathrm{Stable}_{m, n}$. -/
theorem exists_linear_bound_stoBurningAlgoSteps :
    ∃ C₁ C₀ : ℕ, ∀ (m n : ℕ) (c : StableBipartiteConfig m n),
      stoBurningAlgoSteps c ≤ C₁ * (m + n) + C₀ :=
  ⟨4, 1, fun _ _ c ↦ (stoBurningAlgoSteps_le c).trans (by omega)⟩

end StoBurningAlgo

end Papers.arxiv_2409_11811
