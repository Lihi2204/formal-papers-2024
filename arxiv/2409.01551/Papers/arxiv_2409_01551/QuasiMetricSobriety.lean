module

public import PaperLib.Topology.DomainTopology.OmegaWellFiltered
public import PaperLib.Topology.DomainTopology.Skula
public import PaperLib.Topology.MetricSpace.QuasiMetric.Wilson
public import Papers.arxiv_2409_01551.ForbiddenSubspaces

/-!
# Sobriety and Second-Countable Quasi-Metric Spaces (Section 6)

This module formalizes Section 6 (Definition 6.1, Lemma 6.2, Theorem 6.3, Theorem 6.4,
Theorem 6.5, and Corollary 6.6) of Hualin Miao, Xiaodong Jia, Ao Shen, and Qingguo Li,
*$\omega$-well-filtered spaces, revisited* (`arXiv:2409.01551`).

In a $T_0$ space $X$, a subset $S \subseteq X$ is a *$\Pi^0_2$-Cauchy subset*
(`Papers.arxiv_2409_01551.IsPi0TwoCauchy`) if it is countable, belongs to
$\boldsymbol{\Pi}^0_2(X)$, and admits an enumeration as a forward Cauchy sequence with respect to
some compatible $T_0$-quasi-metric on $X$; we also record the relative version
`Papers.arxiv_2409_01551.IsPi0TwoCauchyRel d` for a fixed compatible $T_0$-quasi-metric $d$.

For every second-countable $T_0$ space $X$ and compatible $T_0$-quasi-metric $d$ on $X$:
- Every non-point-closure irreducible closed subset $A$ is the closure of a $\Pi^0_2$-Cauchy
  subspace $B \subseteq A$ homeomorphic to $S_D$ (`Topology.WithScott ℕ`) or $S_1$
  (`CofiniteTopology ℕ`), enumerated by a $d$-Cauchy sequence $a$ satisfying
  $a_{n+1} \in \bigcap_{i \le n} B^+_d(a_i, \frac{1}{n+2})$ (Lemma 6.2).
- The standard sobrification $X^s$, well-filterification $X^w$, and $\omega$-well-filterification
  $X^{\omega-w}$ all coincide and consist precisely of closures of singleton $\Pi^0_2$-Cauchy sets
  and closures of $\Pi^0_2$-Cauchy copies of $S_D$ and $S_1$ (Theorem 6.3, both in existential and
  fixed-$d$ forms).
- For the standard $D$-completion $X^d$, the inclusion
  $\{\overline{\{x\}} \mid x \in X\} \cup \{\overline{S} \mid S \in \Pi^0_2(CX),\, S \cong S_D\}
  \subseteq X^d$ holds (Theorem 6.4, valid direction), whereas the reverse inclusion fails on a
  second-countable $T_0$ space with a compatible $T_0$-quasi-metric (recorded in
  `Papers.arxiv_2409_01551.exists_secondCountable_not_theorem_6_4`).
- $X$ is sober (`QuasiSober X`) if and only if every forward $d$-Cauchy sequence whose range is
  homeomorphic to $S_D$ or $S_1$ converges in the symmetrized metric carrier `Metric.Symmetrized d`
  (Theorem 6.5).
- Every quasi-Polish space (second-countable and completely quasi-metrizable) is sober
  (Corollary 6.6).

## Main declarations

- `Papers.arxiv_2409_01551.IsPi0TwoCauchyRel`, `Papers.arxiv_2409_01551.isPi0TwoCauchyRel_def`,
  `Papers.arxiv_2409_01551.isPi0TwoCauchyRel_iff`, `Papers.arxiv_2409_01551.IsPi0TwoCauchy`,
  `Papers.arxiv_2409_01551.isPi0TwoCauchy_def`, `Papers.arxiv_2409_01551.isPi0TwoCauchy_iff`,
  `Papers.arxiv_2409_01551.isPi0TwoCauchyRel_singleton`,
  `Papers.arxiv_2409_01551.isPi0TwoCauchy_singleton`: $\Pi^0_2$-Cauchy subsets (Definition 6.1).
- `Papers.arxiv_2409_01551.exists_pi0Two_cauchy_subspace_of_isIrreducible`:
  Lemma 6.2, including the rapid-Cauchy bound
  $\forall n, \forall i \le n,\, a_{n+1} \in B^+_d(a_i, \frac{1}{n+2})$.
- `Papers.arxiv_2409_01551.closedIrreducible_eq_pi0TwoCauchyRel_closures`,
  `Papers.arxiv_2409_01551.closedIrreducible_eq_pi0TwoCauchy_closures`,
  `Papers.arxiv_2409_01551.completions_eq_pi0TwoCauchy_closures`:
  Theorem 6.3 characterizing $X^s = X^w = X^{\omega-w}$ via closures of $\Pi^0_2$-Cauchy copies of
  singletons, $S_D$, and $S_1$.
- `Papers.arxiv_2409_01551.isTapered_of_homeomorph_withScott_nat`,
  `Papers.arxiv_2409_01551.pi0TwoCauchy_withScott_closures_subset_dCompletion`,
  `Papers.arxiv_2409_01551.directed_closures_eq_pi0TwoCauchy_withScott_closures`,
  `Papers.arxiv_2409_01551.directed_closures_eq_pi0TwoCauchy_withScott_closures_exists`,
  `Papers.arxiv_2409_01551.exists_secondCountable_not_theorem_6_4`:
  the valid `⊇` inclusion of Theorem 6.4, the sharp identification of the right-hand side with the
  family of closures of directed subsets (in both fixed-$d$ and existential-$d$ forms), and the
  second-countable $T_0$ counterexample refuting the converse inclusion into $X^d$.
- `Papers.arxiv_2409_01551.quasiSober_iff_forall_isCauchySeq_tendsto_symm`:
  Theorem 6.5 characterizing sobriety of second-countable quasi-metric spaces via
  `Metric.Symmetrized d`-convergence of forward Cauchy sequences with range homeomorphic to $S_D$
  or $S_1$.
- `Papers.arxiv_2409_01551.quasiSober_of_secondCountable_isCompletelyQuasiMetrizable`:
  Corollary 6.6 (every quasi-Polish space is sober).

## Source correspondence

- `w-well-filtered-spaces,_revisited.tex`:
  - Section 6, Definition 6.1 (lines 639–641): `IsPi0TwoCauchyRel`, `IsPi0TwoCauchy`.
  - Section 6, Lemma 6.2 (, lines 642–671):
    `exists_pi0Two_cauchy_subspace_of_isIrreducible`.
  - Section 6, Theorem 6.3 (lines 677–679):
    `closedIrreducible_eq_pi0TwoCauchyRel_closures`,
    `closedIrreducible_eq_pi0TwoCauchy_closures`, `completions_eq_pi0TwoCauchy_closures`.
  - Section 6, Theorem 6.4 (lines 682–684):
    `pi0TwoCauchy_withScott_closures_subset_dCompletion`,
    `directed_closures_eq_pi0TwoCauchy_withScott_closures`,
    `directed_closures_eq_pi0TwoCauchy_withScott_closures_exists`,
    `exists_secondCountable_not_theorem_6_4`.
  - Section 6, Theorem 6.5 (lines 686–700):
    `quasiSober_iff_forall_isCauchySeq_tendsto_symm`.
  - Section 6, Corollary 6.6 (lines 705–707):
    `quasiSober_of_secondCountable_isCompletelyQuasiMetrizable`.

## Formalization Notes

- **Statement discrepancy in Theorem 6.4 (lines 682–684)**: Theorem 6.4 asserts that for every
  second-countable $T_0$ space $X$, the standard $D$-completion $X^d$ (closed tapered subsets)
  equals $\{\overline{\{x\}} \mid x \in X\} \cup \{\overline{S} \mid S \in \Pi^0_2(CX),\, S \cong
  S_D\}$. The inclusion `⊇` holds (`pi0TwoCauchy_withScott_closures_subset_dCompletion`), but the
  reverse inclusion fails: on `DoubleColumnSpace` ($\mathbb{N} \times \mathbb{N}$ endowed with the
  countable basis $B(m_0, n_1, n_0) = \{(m, n) \mid (m = m_0 \land n_1 \le n) \lor (m_0 < m \land
  n_0 \le n)\}$, the countable analogue of Example 4.1), the space is second-countable and $T_0$
  (hence admits a compatible $T_0$-quasi-metric), `Set.univ` is closed and tapered
  (`IsTapered Set.univ`) with no generic point, yet the specialization order is
  $(m_1, n_1) \le (m_2, n_2) \iff m_1 = m_2 \land n_1 \le n_2$, so every subspace homeomorphic to
  $S_D$ (`Topology.WithScott ℕ`) lies inside a single column $\{m\} \times \mathbb{N}$ and is
  therefore contained in the proper closed set $\{p \mid p.1 \le m\} \neq \mathrm{Set.univ}$. See
  `Papers.arxiv_2409_01551.exists_secondCountable_not_theorem_6_4`. Moreover,
  `Papers.arxiv_2409_01551.directed_closures_eq_pi0TwoCauchy_withScott_closures` and
  `Papers.arxiv_2409_01551.directed_closures_eq_pi0TwoCauchy_withScott_closures_exists` show that
  the right-hand side of Theorem 6.4 coincides precisely with the family of closures of directed
  subsets of $X$ (the first step of the iterated closure generating $X^d$).
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace Metric
open PaperLib.Metric PaperLib.TopologicalSpace
open scoped Papers.arxiv_2409_01551

universe u

namespace Papers.arxiv_2409_01551

/-! ### Definition 6.1: $\Pi^0_2$-Cauchy subsets -/

section Pi0TwoCauchy

variable {X : Type*} [TopologicalSpace X]

/-- A subset $S \subseteq X$ is *$\Pi^0_2$-Cauchy with respect to a $T_0$-quasi-metric `d`* if $S$
is countable, belongs to $\boldsymbol{\Pi}^0_2(X)$, and is the range of a forward $d$-Cauchy
sequence. -/
def IsPi0TwoCauchyRel (d : X → X → ℝ) (S : Set X) : Prop :=
  S.Countable ∧ IsPi0Two S ∧ ∃ a : ℕ → X, Set.range a = S ∧ IsForwardCauchySeq d a

/-- Definitional unfolding of `Papers.arxiv_2409_01551.IsPi0TwoCauchyRel`. -/
theorem isPi0TwoCauchyRel_def (d : X → X → ℝ) (S : Set X) :
    IsPi0TwoCauchyRel d S =
      (S.Countable ∧ IsPi0Two S ∧ ∃ a : ℕ → X, Set.range a = S ∧ IsForwardCauchySeq d a) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2409_01551.IsPi0TwoCauchyRel`. -/
@[simp, grind =]
theorem isPi0TwoCauchyRel_iff {d : X → X → ℝ} {S : Set X} :
    IsPi0TwoCauchyRel d S ↔
      S.Countable ∧ IsPi0Two S ∧ ∃ a : ℕ → X, Set.range a = S ∧ IsForwardCauchySeq d a :=
  Iff.rfl

/-- A subset $S \subseteq X$ is a *$\Pi^0_2$-Cauchy subset* ($S \in \Pi^0_2(CX)$) if $S$ is
countable, $S \in \boldsymbol{\Pi}^0_2(X)$, and the points of $S$ form a forward Cauchy sequence
with respect to some compatible $T_0$-quasi-metric on $X$. -/
def IsPi0TwoCauchy (S : Set X) : Prop :=
  S.Countable ∧ IsPi0Two S ∧
    ∃ (d : X → X → ℝ), IsT0QuasiMetric d ∧ IsCompatibleQuasiMetric d ∧
      ∃ a : ℕ → X, Set.range a = S ∧ IsForwardCauchySeq d a

/-- Definitional unfolding of `Papers.arxiv_2409_01551.IsPi0TwoCauchy`. -/
theorem isPi0TwoCauchy_def (S : Set X) :
    IsPi0TwoCauchy S =
      (S.Countable ∧ IsPi0Two S ∧
        ∃ (d : X → X → ℝ), IsT0QuasiMetric d ∧ IsCompatibleQuasiMetric d ∧
          ∃ a : ℕ → X, Set.range a = S ∧ IsForwardCauchySeq d a) :=
  rfl

/-- Unfolding equivalence for `Papers.arxiv_2409_01551.IsPi0TwoCauchy`. -/
@[simp, grind =]
theorem isPi0TwoCauchy_iff {S : Set X} :
    IsPi0TwoCauchy S ↔
      S.Countable ∧ IsPi0Two S ∧
        ∃ (d : X → X → ℝ), IsT0QuasiMetric d ∧ IsCompatibleQuasiMetric d ∧
          ∃ a : ℕ → X, Set.range a = S ∧ IsForwardCauchySeq d a :=
  Iff.rfl

/-- Every subset that is $\Pi^0_2$-Cauchy with respect to a compatible $T_0$-quasi-metric `d` is a
$\Pi^0_2$-Cauchy subset. -/
theorem IsPi0TwoCauchyRel.isPi0TwoCauchy {d : X → X → ℝ} [IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) {S : Set X} (hS : IsPi0TwoCauchyRel d S) :
    IsPi0TwoCauchy S :=
  ⟨hS.1, hS.2.1, d, inferInstance, hd, hS.2.2⟩

/-- In a space with a compatible $T_0$-quasi-metric `d`, every singleton `{x}` is $\Pi^0_2$-Cauchy
with respect to `d`. -/
theorem isPi0TwoCauchyRel_singleton {d : X → X → ℝ} [IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) (x : X) :
    IsPi0TwoCauchyRel d ({x} : Set X) := by
  have _ : T0Space X := hd.t0Space
  have _ : FirstCountableTopology X := hd.firstCountableTopology
  exact ⟨countable_singleton x, isPi0Two_singleton x, fun _ ↦ x, range_const,
    isForwardCauchySeq_const d x⟩

/-- In any second-countable $T_0$ space, every singleton `{x}` is a $\Pi^0_2$-Cauchy subset. -/
theorem isPi0TwoCauchy_singleton [T0Space X] [SecondCountableTopology X] (x : X) :
    IsPi0TwoCauchy ({x} : Set X) := by
  obtain ⟨d, _, hd⟩ := exists_isT0QuasiMetric_isCompatibleQuasiMetric (X := X)
  exact (isPi0TwoCauchyRel_singleton hd x).isPi0TwoCauchy hd

end Pi0TwoCauchy

/-! ### Helper lemmas for irreducible subsets and canonical homeomorphs -/

section Helpers

private lemma isIrreducible_not_subset_biUnion_isClosed {X ι : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsIrreducible A) (s : Finset ι) (f : ι → Set X)
    (hf : ∀ i ∈ s, IsClosed (f i)) (hnot : ∀ i ∈ s, ¬ A ⊆ f i) :
    ¬ A ⊆ ⋃ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro hsub
    obtain ⟨a, ha⟩ := hA.nonempty
    simpa using hsub ha
  | insert j s hj ih =>
    intro hsub
    rw [Finset.set_biUnion_insert] at hsub
    have hfj : IsClosed (f j) := hf j (Finset.mem_insert_self j s)
    have hfs : IsClosed (⋃ i ∈ s, f i) :=
      s.finite_toSet.isClosed_biUnion fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hA.isPreirreducible
        (f j) (⋃ i ∈ s, f i) hfj hfs hsub with h1 | h2
    · exact hnot j (Finset.mem_insert_self j s) h1
    · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hnot i (Finset.mem_insert_of_mem hi)) h2

private lemma isOpen_inter_finset_nonempty_of_isIrreducible {X ι : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsIrreducible A) (s : Finset ι) (U : ι → Set X)
    (hU : ∀ i ∈ s, IsOpen (U i)) (hne : ∀ i ∈ s, (A ∩ U i).Nonempty) :
    (A ∩ ⋂ i ∈ s, U i).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hA.nonempty
  | insert j s hj ih =>
    have hUj : IsOpen (U j) := hU j (Finset.mem_insert_self j s)
    have hUs : IsOpen (⋂ i ∈ s, U i) :=
      isOpen_biInter_finset fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
    have hne_j : (A ∩ U j).Nonempty := hne j (Finset.mem_insert_self j s)
    have hne_s : (A ∩ ⋂ i ∈ s, U i).Nonempty :=
      ih (fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi))
    obtain ⟨x, hxA, hxUj, hxUs⟩ := hA.isPreirreducible _ _ hUj hUs hne_j hne_s
    refine ⟨x, hxA, mem_iInter₂.mpr fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hxUj
    · exact (mem_iInter₂.mp hxUs) i his

private lemma isIrreducible_of_homeomorph_withScott {X : Type*} [TopologicalSpace X] {S : Set X}
    (e : S ≃ₜ Topology.WithScott ℕ) : IsIrreducible S := by
  let g : Topology.WithScott ℕ → X := fun t ↦ (e.symm t).1
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have h1 : IsIrreducible (g '' Set.univ) := isIrreducible_withScott_nat.image g hg.continuousOn
  have himg : g '' Set.univ = S := by
    ext x
    simp only [g, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (e.symm t).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  exact himg ▸ h1

private lemma isIrreducible_of_homeomorph_cofinite {X : Type*} [TopologicalSpace X] {S : Set X}
    (e : S ≃ₜ CofiniteTopology ℕ) : IsIrreducible S := by
  let g : CofiniteTopology ℕ → X := fun t ↦ (e.symm t).1
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have h1 : IsIrreducible (g '' Set.univ) := isIrreducible_cofinite_nat.image g hg.continuousOn
  have himg : g '' Set.univ = S := by
    ext x
    simp only [g, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (e.symm t).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  exact himg ▸ h1

end Helpers

/-! ### Lemma 6.2 -/

section LemmaCauchy

private structure CauchyState (X : Type*) (n : ℕ) where
  pts : Fin (n + 1) → X
  openSet : Set X

/-- Let $X$ be a second-countable $T_0$ space and $d$ a compatible $T_0$-quasi-metric on $X$. For
every closed irreducible subset $A \subseteq X$ that is not the closure of a single point, there
exists a $\Pi^0_2$-Cauchy subset $B \subseteq A$ with respect to $d$, enumerated by an injective
forward $d$-Cauchy sequence $a : \mathbb{N} \to X$, such that:
- $B = \mathrm{range}(a) \subseteq A$ and $\overline{B} = A$,
- $B$ is homeomorphic to `Topology.WithScott ℕ` ($S_D$) or `CofiniteTopology ℕ` ($S_1$), and
- for every $n \in \mathbb{N}$ and $i \le n$, $a_{n+1} \in B^+_d(a_i, \frac{1}{n+2})$. -/
theorem exists_pi0Two_cauchy_subspace_of_isIrreducible {X : Type u} [TopologicalSpace X]
    [T0Space X] [SecondCountableTopology X] {d : X → X → ℝ} [IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) {A : Set X} (hA_irr : IsIrreducible A) (hA_cl : IsClosed A)
    (hA_nogen : ∀ x : X, A ≠ closure ({x} : Set X)) :
    ∃ (B : Set X) (a : ℕ → X),
      B ⊆ A ∧ Set.range a = B ∧ Function.Injective a ∧
      IsPi0TwoCauchyRel d B ∧
      IsForwardCauchySeq d a ∧
      (∀ n : ℕ, ∀ i ≤ n, a (n + 1) ∈ QuasiUniformity.forwardOpenBall d (a i) (1 / (n + 2 : ℝ))) ∧
      (Nonempty (B ≃ₜ Topology.WithScott ℕ) ∨ Nonempty (B ≃ₜ CofiniteTopology ℕ)) ∧
      closure B = A := by
  classical
  let Z := SubsetSelection.irreducible.Completion X
  have hZ_sc : SecondCountableTopology Z :=
    SubsetSelection.Completion.secondCountableTopology SubsetSelection.isIrreducible_irreducible
  let A_pt : Z := ⟨A, hA_cl, SubsetSelection.IsHDetermined.of_mem_sets hA_irr⟩
  obtain ⟨𝒰, h𝒰_bas, h𝒰_ant⟩ := (𝓝 A_pt).exists_antitone_basis
  have h𝒰_hit : ∀ n : ℕ, ∃ a ∈ A, SubsetSelection.Completion.unit SubsetSelection.irreducible a ∈
      𝒰 n := fun n ↦ by
    have hcl_unit : A_pt ∈ closure (SubsetSelection.Completion.unit SubsetSelection.irreducible ''
        A) := by
      rw [SubsetSelection.Completion.closure_image_unit_carrier
        SubsetSelection.isIrreducible_irreducible A_pt]
      exact subset_closure (mem_singleton A_pt)
    obtain ⟨_, hmem_𝒰, a, haA, rfl⟩ :=
      (mem_closure_iff_nhds.mp hcl_unit) (𝒰 n) (h𝒰_bas.mem_of_mem trivial)
    exact ⟨a, haA, hmem_𝒰⟩
  choose a₀ ha₀A ha₀𝒰 using h𝒰_hit
  let H : Set X := Set.range a₀
  have hH_sub : H ⊆ A := range_subset_iff.mpr ha₀A
  have hcl_inf_H : ∀ E ⊆ H, E.Infinite → closure E = A := fun E hEH hEinf ↦ by
    refine Subset.antisymm (closure_minimal (hEH.trans hH_sub) hA_cl) fun a haA ↦ ?_
    rw [_root_.mem_closure_iff]
    intro U hU haU
    have hA_diam : A_pt ∈ SubsetSelection.Completion.diamond SubsetSelection.irreducible U :=
      ⟨a, haA, haU⟩
    obtain ⟨N, -, hN⟩ := h𝒰_bas.mem_iff.mp
      ((SubsetSelection.Completion.isOpen_diamond hU).mem_nhds hA_diam)
    obtain ⟨y, hyE, hynot⟩ := (hEinf.sdiff ((finite_lt_nat N).image a₀)).nonempty
    obtain ⟨m, rfl⟩ := hEH hyE
    have hNm : N ≤ m := Nat.le_of_not_lt fun hlt ↦ hynot ⟨m, hlt, rfl⟩
    have hm_diam : SubsetSelection.Completion.unit SubsetSelection.irreducible (a₀ m) ∈
        SubsetSelection.Completion.diamond SubsetSelection.irreducible U :=
      hN (h𝒰_ant hNm (ha₀𝒰 m))
    have hmU : a₀ m ∈ U := by
      rwa [← SubsetSelection.Completion.preimage_unit_diamond hU]
    exact ⟨a₀ m, hmU, hyE⟩
  have hH_inf : H.Infinite := by
    intro hHfin
    have hclH : closure H = A := by
      refine Subset.antisymm (closure_minimal hH_sub hA_cl) fun a haA ↦ ?_
      rw [_root_.mem_closure_iff]
      intro U hU haU
      obtain ⟨N, -, hN⟩ := h𝒰_bas.mem_iff.mp
        ((SubsetSelection.Completion.isOpen_diamond hU).mem_nhds ⟨a, haA, haU⟩)
      have hNU : a₀ N ∈ U := by
        have hmem : SubsetSelection.Completion.unit SubsetSelection.irreducible (a₀ N) ∈
            SubsetSelection.Completion.diamond SubsetSelection.irreducible U := hN (ha₀𝒰 N)
        rwa [← SubsetSelection.Completion.preimage_unit_diamond hU]
      exact ⟨a₀ N, hNU, mem_range_self N⟩
    have hcov : A ⊆ ⋃ y ∈ hHfin.toFinset, closure ({y} : Set X) := by
      rw [← hclH]
      refine closure_minimal (fun y hy ↦ ?_)
        (hHfin.toFinset.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
      exact mem_biUnion (hHfin.mem_toFinset.mpr hy) (subset_closure (mem_singleton y))
    exact isIrreducible_not_subset_biUnion_isClosed hA_irr hHfin.toFinset
      (fun y ↦ closure ({y} : Set X)) (fun _ _ ↦ isClosed_closure)
      (fun y hy hsub ↦ hA_nogen y (Subset.antisymm hsub
        (closure_minimal (singleton_subset_iff.mpr (hH_sub (hHfin.mem_toFinset.mp hy))) hA_cl)))
      hcov
  have hclH : closure H = A := hcl_inf_H H Subset.rfl hH_inf
  have hH_irr : IsIrreducible H := isIrreducible_iff_closure.mp (hclH.symm ▸ hA_irr)
  -- Inductive step on strongly-typed `Fin (n + 1) → X` states
  let ValidState (n : ℕ) :=
    {st : CauchyState X n // IsOpen st.openSet ∧ (st.openSet ∩ H).Nonempty ∧ ∀ i, st.pts i ∈ H}
  have hstep : ∀ (n : ℕ) (st : ValidState n),
      {st' : ValidState (n + 1) //
        (∀ i : Fin (n + 1), st'.1.pts i.castSucc = st.1.pts i) ∧
        st'.1.openSet = (st.1.openSet \ ⋃ i : Fin (n + 1), closure ({st.1.pts i} : Set X)) ∩
          ⋂ i : Fin (n + 1), QuasiUniformity.forwardOpenBall d (st.1.pts i) (1 / (n + 2 : ℝ)) ∧
        st'.1.pts (Fin.last (n + 1)) ∈ st'.1.openSet} := fun n st ↦ by
    rcases st with ⟨⟨xs, V⟩, hVopen, hVne, hxsH⟩
    let U' : Set X := V \ ⋃ i : Fin (n + 1), closure ({xs i} : Set X)
    have hU'open : IsOpen U' :=
      hVopen.sdiff (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
    have hU'ne : (U' ∩ H).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hH_sub_union : H ⊆ Vᶜ ∪ ⋃ i : Fin (n + 1), closure ({xs i} : Set X) := by
        intro y hyH
        by_cases hyV : y ∈ V
        · right
          by_contra hnot
          have hmem : y ∈ U' ∩ H := ⟨⟨hyV, hnot⟩, hyH⟩
          rw [hempty] at hmem
          exact hmem
        · exact Or.inl hyV
      have hA_sub_union : A ⊆ Vᶜ ∪ ⋃ i : Fin (n + 1), closure ({xs i} : Set X) :=
        hclH ▸ closure_minimal hH_sub_union
          (hVopen.isClosed_compl.union (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hA_irr.isPreirreducible
          Vᶜ (⋃ i : Fin (n + 1), closure ({xs i} : Set X))
          hVopen.isClosed_compl (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure)
          hA_sub_union with hVc | hcl_fin
      · obtain ⟨y, hyV, hyH⟩ := hVne
        exact hVc (hH_sub hyH) hyV
      · have hbi : (⋃ i : Fin (n + 1), closure ({xs i} : Set X)) =
            ⋃ i ∈ (Finset.univ : Finset (Fin (n + 1))), closure ({xs i} : Set X) := by
          ext y; simp
        rw [hbi] at hcl_fin
        exact isIrreducible_not_subset_biUnion_isClosed hA_irr Finset.univ
          (fun i ↦ closure ({xs i} : Set X)) (fun _ _ ↦ isClosed_closure)
          (fun i _ hsub ↦ hA_nogen (xs i) (Subset.antisymm hsub
            (closure_minimal (singleton_subset_iff.mpr (hH_sub (hxsH i))) hA_cl)))
          hcl_fin
    let V' : Set X :=
      U' ∩ ⋂ i : Fin (n + 1), QuasiUniformity.forwardOpenBall d (xs i) (1 / (n + 2 : ℝ))
    have hV'open : IsOpen V' :=
      hU'open.inter
        (isOpen_iInter_of_finite fun i ↦ hd.isOpen_forwardOpenBall (xs i) (1 / (n + 2 : ℝ)))
    have hV'ne : (V' ∩ H).Nonempty := by
      have hballs_ne : (H ∩ ⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))),
          QuasiUniformity.forwardOpenBall d (xs i) (1 / (n + 2 : ℝ))).Nonempty :=
        isOpen_inter_finset_nonempty_of_isIrreducible hH_irr Finset.univ
          (fun i ↦ QuasiUniformity.forwardOpenBall d (xs i) (1 / (n + 2 : ℝ)))
          (fun i _ ↦ hd.isOpen_forwardOpenBall _ _)
          (fun i _ ↦ ⟨xs i, hxsH i,
            QuasiUniformity.mem_forwardOpenBall.mpr
              (by
                simpa [IsT0QuasiMetric.self d] using (by positivity : (0 : ℝ) < 1 / (n + 2 : ℝ)))⟩)
      have hballs_eq :
          (⋂ i : Fin (n + 1), QuasiUniformity.forwardOpenBall d (xs i) (1 / (n + 2 : ℝ))) =
          ⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))),
            QuasiUniformity.forwardOpenBall d (xs i) (1 / (n + 2 : ℝ)) := by
        ext y; simp
      have hballs_open : IsOpen
          (⋂ i : Fin (n + 1), QuasiUniformity.forwardOpenBall d (xs i) (1 / (n + 2 : ℝ))) :=
        isOpen_iInter_of_finite fun i ↦ hd.isOpen_forwardOpenBall _ _
      obtain ⟨y, hyH, hyU', hyB⟩ := hH_irr.isPreirreducible U'
        (⋂ i : Fin (n + 1), QuasiUniformity.forwardOpenBall d (xs i) (1 / (n + 2 : ℝ)))
        hU'open hballs_open (by rwa [Set.inter_comm]) (hballs_eq ▸ hballs_ne)
      exact ⟨y, ⟨hyU', hyB⟩, hyH⟩
    let y : X := hV'ne.choose
    have hyV' : y ∈ V' := hV'ne.choose_spec.1
    have hyH : y ∈ H := hV'ne.choose_spec.2
    let xs' : Fin (n + 2) → X := Fin.snoc xs y
    have hxs'H : ∀ i : Fin (n + 2), xs' i ∈ H :=
      Fin.lastCases (by simpa [xs'] using hyH) (fun i ↦ by simpa [xs'] using hxsH i)
    refine ⟨⟨⟨xs', V'⟩, hV'open, hV'ne, hxs'H⟩, fun i ↦ by simp [xs'],
      rfl, by simpa [xs'] using hyV'⟩
  let st₀ : ValidState 0 :=
    ⟨⟨fun _ ↦ a₀ 0, QuasiUniformity.forwardOpenBall d (a₀ 0) 1⟩,
      hd.isOpen_forwardOpenBall (a₀ 0) 1,
      ⟨a₀ 0, QuasiUniformity.mem_forwardOpenBall.mpr
        (by simp [IsT0QuasiMetric.self d]), mem_range_self 0⟩,
      fun _ ↦ mem_range_self 0⟩
  let states : ∀ n : ℕ, ValidState n := Nat.rec st₀ fun n prev ↦ (hstep n prev).1
  let x : ℕ → X := fun n ↦ (states n).1.pts (Fin.last n)
  let V : ℕ → Set X := fun n ↦ (states n).1.openSet
  have hstates_eq : ∀ (n : ℕ) (i : Fin (n + 1)), (states n).1.pts i = x i.1 := fun n ↦ by
    induction n with
    | zero =>
      intro i
      have hi0 : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      rw [hi0]
      rfl
    | succ n ih =>
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rfl
      · exact ((hstep n (states n)).2.1 j).trans (ih j)
  have hxH : ∀ n, x n ∈ H := fun n ↦ (states n).2.2.2 (Fin.last n)
  have hV_open : ∀ n, IsOpen (V n) := fun n ↦ (states n).2.1
  have hV_succ : ∀ n, V (n + 1) = (V n \ ⋃ i : Fin (n + 1), closure ({x i.1} : Set X)) ∩
      ⋂ i : Fin (n + 1),
        QuasiUniformity.forwardOpenBall d (x i.1) (1 / (n + 2 : ℝ)) := fun n ↦ by
    have hspec := (hstep n (states n)).2.2.1
    change (states (n + 1)).1.openSet = _
    rw [hspec]
    congr 1
    · congr 1
      ext y
      simp only [mem_iUnion]
      exact exists_congr fun i ↦ by rw [hstates_eq n i]
    · ext y
      simp only [mem_iInter]
      exact forall_congr' fun i ↦ by rw [hstates_eq n i]
  have hx_mem_V : ∀ n, x n ∈ V n := fun n ↦ by
    cases n with
    | zero =>
      refine QuasiUniformity.mem_forwardOpenBall.mpr ?_
      change d (a₀ 0) (a₀ 0) < 1
      rw [IsT0QuasiMetric.self d]
      exact zero_lt_one
    | succ n => exact (hstep n (states n)).2.2.2
  have hV_ant : Antitone V := antitone_nat_of_succ_le fun n ↦ by
    rw [hV_succ n]
    exact inter_subset_left.trans sdiff_subset
  have hx_ball : ∀ n : ℕ, ∀ i ≤ n,
      x (n + 1) ∈ QuasiUniformity.forwardOpenBall d (x i) (1 / (n + 2 : ℝ)) := fun n i hin ↦ by
    have hmem : x (n + 1) ∈ V (n + 1) := hx_mem_V (n + 1)
    rw [hV_succ n] at hmem
    exact mem_iInter.mp hmem.2 ⟨i, Nat.lt_succ_of_le hin⟩
  have hx_not_cl : ∀ n : ℕ, ∀ i ≤ n, x (n + 1) ∉ closure ({x i} : Set X) := fun n i hin ↦ by
    have hmem : x (n + 1) ∈ V (n + 1) := hx_mem_V (n + 1)
    rw [hV_succ n] at hmem
    intro hcl
    exact hmem.1.2 (mem_iUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hin⟩, hcl⟩)
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hj_ne : j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.zero_le i |>.trans_lt hlt)
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_ne
      exact False.elim (hx_not_cl n i (Nat.lt_succ_iff.mp hlt)
        (hij ▸ subset_closure (mem_singleton (x i))))
    · rfl
    · have hi_ne : i ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.zero_le j |>.trans_lt hgt)
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_ne
      exact False.elim (hx_not_cl n j (Nat.lt_succ_iff.mp hgt)
        (hij.symm ▸ subset_closure (mem_singleton (x j))))
  have hx_cauchy : IsForwardCauchySeq d x := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun m n hNm hmn ↦ ?_⟩
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · simpa [IsT0QuasiMetric.self d] using hε
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have h1 : d (x m) (x (r + 1)) < 1 / (r + 2 : ℝ) :=
        hx_ball r m (Nat.lt_succ_iff.mp hlt)
      have h2 : (1 : ℝ) / (r + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ r + 2))
      exact (h1.trans_le h2).trans hN
  let S : Set X := Set.range x
  have hS_sub_H : S ⊆ H := range_subset_iff.mpr hxH
  have hS_inf : S.Infinite := infinite_range_of_injective hx_inj
  have hclS : closure S = A := hcl_inf_H S hS_sub_H hS_inf
  have _ : FirstCountableTopology X := hd.firstCountableTopology
  -- Step 4 of Lemma 6.2: S ∈ Π^0_2(X)
  have hS_pi02 : IsPi0Two S := by
    let Sn : ℕ → Set X := fun n ↦ (⋃ i ∈ Finset.range (n + 1), ({x i} : Set X)) ∪ V n
    have hSn_pi02 : ∀ n, IsPi0Two (Sn n) := fun n ↦
      (IsPi0Two.biUnion_finset (Finset.range (n + 1)) fun i _ ↦ isPi0Two_singleton (x i)).union
        (hV_open n).isPi0Two
    have hS_eq : S = (⋂ n : ℕ, Sn n) ∩ closure S := by
      refine Subset.antisymm (fun y hy ↦ ⟨mem_iInter.mpr fun n ↦ ?_, subset_closure hy⟩)
        fun y ⟨hySn, hycl⟩ ↦ ?_
      · obtain ⟨m, rfl⟩ := hy
        by_cases hm : m < n + 1
        · exact Or.inl (mem_biUnion (Finset.mem_range.mpr hm) (mem_singleton _))
        · exact Or.inr (hV_ant (Nat.le_of_not_lt (by omega : ¬ m < n)) (hx_mem_V m))
      · by_contra hyS
        have hyV : ∀ n : ℕ, y ∈ V n := fun n ↦ by
          rcases mem_iInter.mp hySn n with hyfin | hyVn
          · obtain ⟨i, -, hyxi⟩ := mem_iUnion₂.mp hyfin
            exact False.elim (hyS ⟨i, (mem_singleton_iff.mp hyxi).symm⟩)
          · exact hyVn
        have hS_sub_cl_y : S ⊆ closure ({y} : Set X) := by
          rintro _ ⟨i, rfl⟩
          rw [← specializes_iff_mem_closure, hd.specializes_iff_eq_zero]
          refine le_antisymm ?_ (IsT0QuasiMetric.nonneg d (x i) y)
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
          let M := max i N
          have hyM : y ∈ V (M + 1) := hyV (M + 1)
          rw [hV_succ M] at hyM
          have hyB : d (x i) y < 1 / (M + 2 : ℝ) :=
            mem_iInter.mp hyM.2 ⟨i, Nat.lt_succ_of_le (le_max_left i N)⟩
          have hMle : (1 : ℝ) / (M + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
            one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast (by have := le_max_right i N; omega : N + 1 ≤ M + 2))
          simpa only [zero_add] using ((hyB.trans_le hMle).trans hN).le
        have hA_eq : A = closure ({y} : Set X) :=
          Subset.antisymm (hclS ▸ closure_minimal hS_sub_cl_y isClosed_closure)
            (closure_minimal (singleton_subset_iff.mpr (hclS ▸ hycl)) hA_cl)
        exact hA_nogen y hA_eq
    rw [hS_eq]
    exact (IsPi0Two.iInter_nat hSn_pi02).inter isClosed_closure.isPi0Two
  -- Show S is cofinite-open and T_D, then apply the order-topological dichotomy
  have hcof_S : ∀ U : Set X, IsOpen U → (U ∩ S).Nonempty → (S \ U).Finite := by
    rintro U hU ⟨_, hyU, i, rfl⟩
    obtain ⟨ε, hε, hball_sub⟩ := hd.mem_nhds_iff.mp (hU.mem_nhds hyU)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let M := max i N
    have htail : ∀ n ≥ M + 1, x n ∈ U := fun n hn ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hir : i ≤ r := (le_max_left i N).trans (by omega)
      have h1 : d (x i) (x (r + 1)) < 1 / (r + 2 : ℝ) := hx_ball r i hir
      have h2 : (1 : ℝ) / (r + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by have := le_max_right i N; omega : N + 1 ≤ r + 2))
      exact hball_sub ((h1.trans_le h2).trans hN)
    refine ((finite_lt_nat (M + 1)).image x).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hnU⟩
    exact ⟨n, Nat.lt_of_not_ge fun hge ↦ hnU (htail n hge), rfl⟩
  have hTD_S : ∀ y : S, IsLocallyClosed ({y} : Set S) := fun y ↦ by
    obtain ⟨_, i, hi⟩ := y
    have hy_eq : (⟨_, ⟨i, hi⟩⟩ : S) = ⟨x i, i, rfl⟩ := Subtype.ext hi.symm
    suffices h : IsLocallyClosed ({(⟨x i, i, rfl⟩ : S)} : Set S) by
      exact hy_eq ▸ h
    have hfin : (closure ({(⟨x i, i, rfl⟩ : S)} : Set S) \ {⟨x i, i, rfl⟩}).Finite := by
      have hdiff_sub : closure ({(⟨x i, i, rfl⟩ : S)} : Set S) \ {⟨x i, i, rfl⟩} ⊆
          (fun k : Fin i ↦ (⟨x k.1, k.1, rfl⟩ : S)) '' Set.univ := by
        rintro z ⟨hjcl, hjne⟩
        obtain ⟨_, j, hj⟩ := z
        have hz_eq : (⟨_, ⟨j, hj⟩⟩ : S) = ⟨x j, j, rfl⟩ := Subtype.ext hj.symm
        rw [hz_eq] at hjcl hjne
        have hsp : x i ⤳ x j :=
          IsInducing.subtypeVal.specializes_iff.mpr (specializes_iff_mem_closure.mpr hjcl)
        have hji : j < i := by
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact hjne rfl
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
            exact hx_not_cl r i (Nat.lt_succ_iff.mp hlt) (specializes_iff_mem_closure.mp hsp)
        exact ⟨⟨j, hji⟩, mem_univ _, hz_eq.symm⟩
      exact (Set.finite_univ.image _).subset hdiff_sub
    have hclosed_diff : IsClosed (closure ({(⟨x i, i, rfl⟩ : S)} : Set S) \ {⟨x i, i, rfl⟩}) := by
      have hsub_eq : closure ({(⟨x i, i, rfl⟩ : S)} : Set S) \ {⟨x i, i, rfl⟩} =
          ⋃ z ∈ hfin.toFinset, closure ({z} : Set S) := by
        refine Subset.antisymm (fun z hz ↦ mem_biUnion (hfin.mem_toFinset.mpr hz)
          (subset_closure (mem_singleton z))) ?_
        refine iUnion₂_subset fun z hz ↦ ?_
        have hz' := hfin.mem_toFinset.mp hz
        have hcl_sub : closure ({z} : Set S) ⊆ closure ({(⟨x i, i, rfl⟩ : S)} : Set S) :=
          closure_minimal (singleton_subset_iff.mpr hz'.1) isClosed_closure
        intro w hw
        refine ⟨hcl_sub hw, fun hw_eq ↦ ?_⟩
        rw [hw_eq] at hw
        have hsp1 : (⟨x i, i, rfl⟩ : S) ⤳ z := specializes_iff_mem_closure.mpr hz'.1
        have hsp2 : z ⤳ (⟨x i, i, rfl⟩ : S) := specializes_iff_mem_closure.mpr hw
        exact hz'.2 (hsp2.antisymm hsp1).eq
      rw [hsub_eq]
      exact hfin.toFinset.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    rw [isLocallyClosed_iff_isOpen_coborder, coborder, isOpen_compl_iff]
    exact hclosed_diff
  obtain ⟨k, hk_strict, hB_pi02, hB_hom⟩ :=
    exists_strictMono_subseq_isPi0Two_homeomorph_cofinite_or_withScott hx_inj hS_pi02 hTD_S hcof_S
  let a : ℕ → X := x ∘ k
  let B : Set X := Set.range a
  have ha_inj : Function.Injective a := hx_inj.comp hk_strict.injective
  have ha_cauchy : IsForwardCauchySeq d a := hx_cauchy.comp_strictMono hk_strict
  have hB_sub_H : B ⊆ H := (range_comp_subset_range k x).trans hS_sub_H
  have hB_sub_A : B ⊆ A := hB_sub_H.trans hH_sub
  have hclB : closure B = A := hcl_inf_H B hB_sub_H (infinite_range_of_injective ha_inj)
  have ha_ball : ∀ n : ℕ, ∀ i ≤ n,
      a (n + 1) ∈ QuasiUniformity.forwardOpenBall d (a i) (1 / (n + 2 : ℝ)) := fun n i hin ↦ by
    have hki_lt : k i < k (n + 1) := hk_strict (Nat.lt_succ_of_le hin)
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k (n + 1) ≠ 0)
    have h1 : d (x (k i)) (x (r + 1)) < 1 / (r + 2 : ℝ) :=
      hx_ball r (k i) (by omega)
    have hn_le : n + 1 ≤ k (n + 1) := hk_strict.id_le (n + 1)
    have h2 : (1 : ℝ) / (r + 2 : ℝ) ≤ 1 / (n + 2 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ r + 2))
    change d (x (k i)) (x (k (n + 1))) < 1 / (n + 2 : ℝ)
    rw [hr]
    exact h1.trans_le h2
  exact ⟨B, a, hB_sub_A, rfl, ha_inj, ⟨countable_range a, hB_pi02, a, rfl, ha_cauchy⟩,
    ha_cauchy, ha_ball, hB_hom.symm, hclB⟩

end LemmaCauchy

/-! ### Theorem 6.3: Quasi-metric characterization of $X^s = X^w = X^{\omega-w}$ -/

section Theorem63

variable {X : Type u} [TopologicalSpace X] [T0Space X] [SecondCountableTopology X]

/-- For a second-countable $T_0$ space $X$ and a compatible $T_0$-quasi-metric $d$ on $X$, the
closed irreducible subsets of $X$ are precisely the closures of singleton $\Pi^0_2$-Cauchy sets
and the closures of $\Pi^0_2$-Cauchy copies of $S_D$ or $S_1$ with respect to $d$. -/
theorem closedIrreducible_eq_pi0TwoCauchyRel_closures {d : X → X → ℝ} [IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) :
    {A : Set X | IsClosed A ∧ IsIrreducible A} =
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchyRel d S ∧ (∃ x : X, S = {x}) ∧ A = closure S} ∪
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchyRel d S ∧
        Nonempty (S ≃ₜ Topology.WithScott ℕ) ∧ A = closure S} ∪
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchyRel d S ∧
        Nonempty (S ≃ₜ CofiniteTopology ℕ) ∧ A = closure S} := by
  ext A
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hAcl, hAirr⟩
    by_cases hgen : ∃ x : X, A = closure ({x} : Set X)
    · obtain ⟨x, rfl⟩ := hgen
      exact Or.inl (Or.inl ⟨{x}, isPi0TwoCauchyRel_singleton hd x, ⟨x, rfl⟩, rfl⟩)
    · push Not at hgen
      obtain ⟨B, _, _, _, _, hBpi, _, _, hBhom, hBcl⟩ :=
        exists_pi0Two_cauchy_subspace_of_isIrreducible hd hAirr hAcl hgen
      rcases hBhom with hSD | hS1
      · exact Or.inl (Or.inr ⟨B, hBpi, hSD, hBcl.symm⟩)
      · exact Or.inr ⟨B, hBpi, hS1, hBcl.symm⟩
  · rintro ((⟨S, _, ⟨x, rfl⟩, rfl⟩ | ⟨S, _, ⟨e⟩, rfl⟩) | ⟨S, _, ⟨e⟩, rfl⟩)
    · exact ⟨isClosed_closure, isIrreducible_singleton.closure⟩
    · exact ⟨isClosed_closure, (isIrreducible_of_homeomorph_withScott e).closure⟩
    · exact ⟨isClosed_closure, (isIrreducible_of_homeomorph_cofinite e).closure⟩

/-- For every second-countable $T_0$ space $X$, the closed irreducible subsets of $X$ coincide
with the closures of singleton $\Pi^0_2$-Cauchy subsets and the closures of $\Pi^0_2$-Cauchy copies
of $S_D$ or $S_1$. -/
theorem closedIrreducible_eq_pi0TwoCauchy_closures :
    {A : Set X | IsClosed A ∧ IsIrreducible A} =
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧ (∃ x : X, S = {x}) ∧ A = closure S} ∪
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧
        Nonempty (S ≃ₜ Topology.WithScott ℕ) ∧ A = closure S} ∪
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧
        Nonempty (S ≃ₜ CofiniteTopology ℕ) ∧ A = closure S} := by
  obtain ⟨d, _, hd⟩ := exists_isT0QuasiMetric_isCompatibleQuasiMetric (X := X)
  refine Subset.antisymm ?_ ?_
  · rw [closedIrreducible_eq_pi0TwoCauchyRel_closures hd]
    rintro A ((⟨S, hS, hx, rfl⟩ | ⟨S, hS, hSD, rfl⟩) | ⟨S, hS, hS1, rfl⟩)
    · exact Or.inl (Or.inl ⟨S, hS.isPi0TwoCauchy hd, hx, rfl⟩)
    · exact Or.inl (Or.inr ⟨S, hS.isPi0TwoCauchy hd, hSD, rfl⟩)
    · exact Or.inr ⟨S, hS.isPi0TwoCauchy hd, hS1, rfl⟩
  · rintro A ((⟨S, _, ⟨x, rfl⟩, rfl⟩ | ⟨S, _, ⟨e⟩, rfl⟩) | ⟨S, _, ⟨e⟩, rfl⟩)
    · exact ⟨isClosed_closure, isIrreducible_singleton.closure⟩
    · exact ⟨isClosed_closure, (isIrreducible_of_homeomorph_withScott e).closure⟩
    · exact ⟨isClosed_closure, (isIrreducible_of_homeomorph_cofinite e).closure⟩

/-- On every second-countable $T_0$ space $X$, the underlying sets of $X^s$, $X^w$, and
$X^{\omega-w}$ all coincide with the closures of singleton $\Pi^0_2$-Cauchy sets and
$\Pi^0_2$-Cauchy copies of $S_D$ and $S_1$. -/
theorem completions_eq_pi0TwoCauchy_closures :
    {A : Set X | IsClosed A ∧ SubsetSelection.irreducible.IsHDetermined A} =
      {A : Set X | IsClosed A ∧ SubsetSelection.kf.IsHDetermined A} ∧
    {A : Set X | IsClosed A ∧ SubsetSelection.kf.IsHDetermined A} =
      {A : Set X | IsClosed A ∧ SubsetSelection.kfOmega.IsHDetermined A} ∧
    {A : Set X | IsClosed A ∧ SubsetSelection.kfOmega.IsHDetermined A} =
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧ (∃ x : X, S = {x}) ∧ A = closure S} ∪
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧
        Nonempty (S ≃ₜ Topology.WithScott ℕ) ∧ A = closure S} ∪
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧
        Nonempty (S ≃ₜ CofiniteTopology ℕ) ∧ A = closure S} := by
  have h1 : {A : Set X | IsClosed A ∧ SubsetSelection.irreducible.IsHDetermined A} =
      {A : Set X | IsClosed A ∧ IsIrreducible A} := by
    ext A; simp only [mem_ofPred_eq]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ h.isIrreducible SubsetSelection.isIrreducible_irreducible,
        fun hA ↦ SubsetSelection.IsHDetermined.of_mem_sets hA⟩
  have h2 : {A : Set X | IsClosed A ∧ SubsetSelection.kf.IsHDetermined A} =
      {A : Set X | IsClosed A ∧ IsIrreducible A} := by
    ext A; simp only [mem_ofPred_eq, isHDetermined_kf_iff_isIrreducible]
  have h3 : {A : Set X | IsClosed A ∧ SubsetSelection.kfOmega.IsHDetermined A} =
      {A : Set X | IsClosed A ∧ IsIrreducible A} := by
    ext A; simp only [mem_ofPred_eq, isHDetermined_kfOmega_iff_isIrreducible]
  exact ⟨h1.trans h2.symm, h2.trans h3.symm, h3.trans closedIrreducible_eq_pi0TwoCauchy_closures⟩

end Theorem63

/-! ### Theorem 6.4: Valid inclusion and second-countable $T_0$ counterexample -/

section Theorem64

/-- Every subspace homeomorphic to `Topology.WithScott ℕ` ($S_D$) is directed and hence tapered
in any topological space. -/
theorem isTapered_of_homeomorph_withScott_nat {X : Type u} [TopologicalSpace X] {S : Set X}
    (e : S ≃ₜ Topology.WithScott ℕ) : IsTapered S := by
  rw [isTapered_iff_isHDetermined_directed]
  intro Y _ _ hY f hf
  have hD_univ : IsDirectedSet (Set.univ : Set (Topology.WithScott ℕ)) := by
    refine ⟨⟨Topology.WithScott.toScott 0, mem_univ _⟩, fun a _ b _ ↦ ?_⟩
    refine ⟨Topology.WithScott.toScott (max (Topology.WithScott.ofScott a)
      (Topology.WithScott.ofScott b)), mem_univ _, ?_, ?_⟩
    · change Topology.WithScott.toScott (max (Topology.WithScott.ofScott a)
        (Topology.WithScott.ofScott b)) ⤳ a
      rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
      exact le_max_left (Topology.WithScott.ofScott a) (Topology.WithScott.ofScott b)
    · change Topology.WithScott.toScott (max (Topology.WithScott.ofScott a)
        (Topology.WithScott.ofScott b)) ⤳ b
      rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
      exact le_max_right (Topology.WithScott.ofScott a) (Topology.WithScott.ofScott b)
  let g : Topology.WithScott ℕ → Y := fun t ↦ f (e.symm t).1
  have hcont : Continuous g := hf.comp (continuous_subtype_val.comp e.symm.continuous)
  have hD_img : IsDirectedSet (g '' Set.univ) := hD_univ.image hcont
  have himg_eq : g '' Set.univ = f '' S := by
    ext y
    simp only [g, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(e.symm t).1, (e.symm t).2, rfl⟩
    · rintro ⟨x, hxS, rfl⟩
      exact ⟨e ⟨x, hxS⟩, by simp⟩
  exact hY (himg_eq ▸ hD_img)

/-- In any topological space $X$, every closure of a singleton or of a $\Pi^0_2$-Cauchy copy of
$S_D$ is a closed tapered subset. -/
theorem pi0TwoCauchy_withScott_closures_subset_dCompletion {X : Type u} [TopologicalSpace X] :
    {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧ (∃ x : X, S = {x}) ∧ A = closure S} ∪
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧
        Nonempty (S ≃ₜ Topology.WithScott ℕ) ∧ A = closure S} ⊆
      {A : Set X | IsClosed A ∧ IsTapered A} := by
  rintro A (⟨S, _, ⟨x, rfl⟩, rfl⟩ | ⟨S, _, ⟨e⟩, rfl⟩)
  · refine ⟨isClosed_closure, ?_⟩
    rw [isTapered_iff_isHDetermined_directed, SubsetSelection.isHDetermined_closure_iff,
      ← isTapered_iff_isHDetermined_directed]
    exact isTapered_singleton x
  · refine ⟨isClosed_closure, ?_⟩
    rw [isTapered_iff_isHDetermined_directed, SubsetSelection.isHDetermined_closure_iff,
      ← isTapered_iff_isHDetermined_directed]
    exact isTapered_of_homeomorph_withScott_nat e

private lemma isDirectedSet_of_homeomorph_withScott_nat {X : Type u} [TopologicalSpace X]
    {S : Set X} (e : S ≃ₜ Topology.WithScott ℕ) : IsDirectedSet S := by
  have hD_univ : IsDirectedSet (Set.univ : Set (Topology.WithScott ℕ)) := by
    refine ⟨⟨Topology.WithScott.toScott 0, mem_univ _⟩, fun a _ b _ ↦ ?_⟩
    refine ⟨Topology.WithScott.toScott (max (Topology.WithScott.ofScott a)
      (Topology.WithScott.ofScott b)), mem_univ _, ?_, ?_⟩
    · change Topology.WithScott.toScott (max (Topology.WithScott.ofScott a)
        (Topology.WithScott.ofScott b)) ⤳ a
      rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
      exact le_max_left (Topology.WithScott.ofScott a) (Topology.WithScott.ofScott b)
    · change Topology.WithScott.toScott (max (Topology.WithScott.ofScott a)
        (Topology.WithScott.ofScott b)) ⤳ b
      rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
      exact le_max_right (Topology.WithScott.ofScott a) (Topology.WithScott.ofScott b)
  let g : Topology.WithScott ℕ → X := fun t ↦ (e.symm t).1
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have himg : g '' Set.univ = S := by
    ext x
    simp only [g, mem_image, mem_univ, true_and]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ (e.symm t).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
  exact himg ▸ hD_univ.image hg

/-- In any second-countable $T_0$ space $X$ with a compatible $T_0$-quasi-metric $d$, the family of
closures of directed subsets of $X$ coincides precisely with the closures of singleton
$\Pi^0_2$-Cauchy subsets and $\Pi^0_2$-Cauchy subspaces homeomorphic to `Topology.WithScott ℕ`
with respect to $d$. -/
theorem directed_closures_eq_pi0TwoCauchy_withScott_closures {X : Type u} [TopologicalSpace X]
    [T0Space X] [SecondCountableTopology X] {d : X → X → ℝ} [IsT0QuasiMetric d]
    (hd : IsCompatibleQuasiMetric d) :
    {A : Set X | ∃ D : Set X, IsDirectedSet D ∧ A = closure D} =
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchyRel d S ∧ (∃ x : X, S = {x}) ∧ A = closure S} ∪
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchyRel d S ∧
        Nonempty (S ≃ₜ Topology.WithScott ℕ) ∧ A = closure S} := by
  classical
  ext A
  simp only [mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨D, hD, rfl⟩
    by_cases hgen : ∃ x : X, closure D = closure ({x} : Set X)
    · obtain ⟨x, hx⟩ := hgen
      exact Or.inl ⟨{x}, isPi0TwoCauchyRel_singleton hd x, ⟨x, rfl⟩, hx⟩
    · push Not at hgen
      right
      obtain ⟨ℬ, hℬ_cnt, -, hℬ_bas⟩ := exists_countable_basis X
      let ℬD : Set (Set X) := {W ∈ ℬ | (W ∩ D).Nonempty}
      have hℬD_cnt : ℬD.Countable := hℬ_cnt.mono fun _ hW ↦ hW.1
      have hℬD_ne : ℬD.Nonempty := by
        obtain ⟨x₀, hx₀D⟩ := hD.nonempty
        obtain ⟨W, hWℬ, hx₀W, -⟩ := hℬ_bas.mem_nhds_iff.mp (isOpen_univ.mem_nhds (mem_univ x₀))
        exact ⟨W, hWℬ, ⟨x₀, hx₀W, hx₀D⟩⟩
      obtain ⟨W, hW_range⟩ := hℬD_cnt.exists_eq_range hℬD_ne
      have hW_mem : ∀ n : ℕ, W n ∈ ℬD := fun n ↦ hW_range ▸ mem_range_self n
      have hstep : ∀ (n : ℕ) (x : {p : X // p ∈ D}),
          {y : {p : X // p ∈ D} //
            y.1 ⤳ x.1 ∧ ¬ x.1 ⤳ y.1 ∧ ∃ w ∈ W (n + 1) ∩ D, y.1 ⤳ w} := fun n x ↦ by
        have hex : ∃ y ∈ D, y ⤳ x.1 ∧ ¬ x.1 ⤳ y ∧ ∃ w ∈ W (n + 1) ∩ D, y ⤳ w := by
          have hnot_sub : ¬ D ⊆ closure ({x.1} : Set X) := fun hsub ↦ by
            have h1 : closure D ⊆ closure ({x.1} : Set X) := closure_minimal hsub isClosed_closure
            have h2 : closure ({x.1} : Set X) ⊆ closure D :=
              closure_minimal (singleton_subset_iff.mpr (subset_closure x.2)) isClosed_closure
            exact hgen x.1 (Subset.antisymm h1 h2)
          rw [not_subset] at hnot_sub
          obtain ⟨y₀, hy₀D, hy₀_not⟩ := hnot_sub
          obtain ⟨w, hwW, hwD⟩ := (hW_mem (n + 1)).2
          obtain ⟨z₁, hz₁D, hz₁x, hz₁y₀⟩ := hD.directedOn x.1 x.2 y₀ hy₀D
          obtain ⟨z₂, hz₂D, hz₂z₁, hz₂w⟩ := hD.directedOn z₁ hz₁D w hwD
          have hz₂x : z₂ ⤳ x.1 := hz₂z₁.trans hz₁x
          have hnot_xz₂ : ¬ x.1 ⤳ z₂ := fun hxz₂ ↦
            hy₀_not (specializes_iff_mem_closure.mp ((hxz₂.trans hz₂z₁).trans hz₁y₀))
          exact ⟨z₂, hz₂D, hz₂x, hnot_xz₂, ⟨w, ⟨hwW, hwD⟩, hz₂w⟩⟩
        exact ⟨⟨hex.choose, hex.choose_spec.1⟩, hex.choose_spec.2⟩
      let a₀_val : X := (hW_mem 0).2.choose
      have ha₀W : a₀_val ∈ W 0 := (hW_mem 0).2.choose_spec.1
      have ha₀D : a₀_val ∈ D := (hW_mem 0).2.choose_spec.2
      let seq : ℕ → {p : X // p ∈ D} := Nat.rec ⟨a₀_val, ha₀D⟩ fun n prev ↦ (hstep n prev).1
      let a : ℕ → X := fun n ↦ (seq n).1
      have haD : ∀ n, a n ∈ D := fun n ↦ (seq n).2
      have ha_succ : ∀ n, a (n + 1) ⤳ a n ∧ ¬ a n ⤳ a (n + 1) := fun n ↦
        ⟨(hstep n (seq n)).2.1, (hstep n (seq n)).2.2.1⟩
      have ha_le : ∀ m n, m ≤ n → a n ⤳ a m := fun m n hmn ↦ by
        induction hmn with
        | refl => exact specializes_rfl
        | step _ ih => exact (ha_succ _).1.trans ih
      have ha_strict : ∀ i j : ℕ, i < j → a j ⤳ a i ∧ ¬ a i ⤳ a j := fun i j hij ↦ by
        refine ⟨ha_le i j hij.le, fun hsp ↦ ?_⟩
        exact (ha_succ i).2 (hsp.trans (ha_le (i + 1) j hij))
      have ha_dist_zero : ∀ m n, m ≤ n → d (a m) (a n) = 0 := fun m n hmn ↦
        hd.specializes_iff_eq_zero.mp (ha_le m n hmn)
      have ha_cauchy : IsForwardCauchySeq d a := fun ε hε ↦
        ⟨0, fun m n _ hmn ↦ by rw [ha_dist_zero m n hmn]; exact hε⟩
      have hcl_eq : closure (Set.range a) = closure D := by
        refine Subset.antisymm (closure_mono (range_subset_iff.mpr haD)) ?_
        refine closure_minimal (fun x hxD ↦ mem_closure_iff.mpr fun U hU hxU ↦ ?_) isClosed_closure
        obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬ_bas.mem_nhds_iff.mp (hU.mem_nhds hxU)
        have hB_mem : B ∈ ℬD := ⟨hBℬ, ⟨x, hxB, hxD⟩⟩
        rw [hW_range] at hB_mem
        obtain ⟨n, rfl⟩ := hB_mem
        cases n with
        | zero => exact ⟨a 0, hBU ha₀W, mem_range_self 0⟩
        | succ k =>
          obtain ⟨w, ⟨hwW, -⟩, hsp⟩ := (hstep k (seq k)).2.2.2
          exact ⟨a (k + 1), hsp.mem_open hU (hBU hwW), mem_range_self (k + 1)⟩
      have _ : FirstCountableTopology X := hd.firstCountableTopology
      have hpi02 : IsPi0Two (Set.range a) := by
        let V : ℕ → Set X := fun n ↦
          (⋃ i ∈ Finset.range (n + 1), closure ({a i} : Set X))ᶜ ∩
            ⋂ i ∈ Finset.range (n + 1),
              QuasiUniformity.forwardOpenBall d (a i) (1 / (n + 2 : ℝ))
        have hV_open : ∀ n, IsOpen (V n) := fun n ↦
          (isClosed_biUnion_finset fun _ _ ↦ isClosed_closure).isOpen_compl.inter
            (isOpen_biInter_finset fun i _ ↦
              hd.isOpen_forwardOpenBall (a i) (1 / (n + 2 : ℝ)))
        let Sn : ℕ → Set X := fun n ↦ (⋃ i ∈ Finset.range (n + 1), ({a i} : Set X)) ∪ V n
        have hSn_pi02 : ∀ n, IsPi0Two (Sn n) := fun n ↦
          (IsPi0Two.biUnion_finset (Finset.range (n + 1)) fun i _ ↦ isPi0Two_singleton (a i)).union
            (hV_open n).isPi0Two
        have hrange_eq : Set.range a = (⋂ n : ℕ, Sn n) ∩ closure (Set.range a) := by
          refine Subset.antisymm (fun y hy ↦ ⟨mem_iInter.mpr fun n ↦ ?_, subset_closure hy⟩)
            fun y ⟨hySn, hycl⟩ ↦ ?_
          · obtain ⟨m, rfl⟩ := hy
            by_cases hm : m < n + 1
            · exact Or.inl (mem_biUnion (Finset.mem_range.mpr hm) (mem_singleton _))
            · right
              refine ⟨?_, mem_iInter₂.mpr fun i hi ↦ ?_⟩
              · intro hmem
                obtain ⟨i, hi, hcl⟩ := mem_iUnion₂.mp hmem
                have him : i < m := (Finset.mem_range.mp hi).trans_le (Nat.le_of_not_lt hm)
                exact (ha_strict i m him).2 (specializes_iff_mem_closure.mpr hcl)
              · have him : i ≤ m :=
                  (Finset.mem_range.mp hi).le.trans (Nat.le_of_not_lt hm)
                rw [QuasiUniformity.mem_forwardOpenBall, ha_dist_zero i m him]
                positivity
          · by_contra hy_not
            have hyV : ∀ n : ℕ, y ∈ V n := fun n ↦ by
              rcases mem_iInter.mp hySn n with hyfin | hyVn
              · obtain ⟨i, -, hyai⟩ := mem_iUnion₂.mp hyfin
                exact False.elim (hy_not ⟨i, (mem_singleton_iff.mp hyai).symm⟩)
              · exact hyVn
            have hsub_cly : Set.range a ⊆ closure ({y} : Set X) := by
              rintro _ ⟨i, rfl⟩
              rw [← specializes_iff_mem_closure, hd.specializes_iff_eq_zero]
              refine le_antisymm ?_ (IsT0QuasiMetric.nonneg d (a i) y)
              refine le_of_forall_pos_le_add fun ε hε ↦ ?_
              obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
              let M := max i N
              have hyB : d (a i) y < 1 / (M + 2 : ℝ) :=
                mem_iInter₂.mp (hyV M).2 i
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left i N)))
              have hMle : (1 : ℝ) / (M + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
                one_div_le_one_div_of_le (by positivity)
                  (by exact_mod_cast (by have := le_max_right i N; omega : N + 1 ≤ M + 2))
              simpa only [zero_add] using ((hyB.trans_le hMle).trans hN).le
            have hcl_eq_y : closure D = closure ({y} : Set X) :=
              Subset.antisymm (hcl_eq ▸ closure_minimal hsub_cly isClosed_closure)
                (closure_minimal (singleton_subset_iff.mpr (hcl_eq ▸ hycl)) isClosed_closure)
            exact hgen y hcl_eq_y
        rw [hrange_eq]
        exact (IsPi0Two.iInter_nat hSn_pi02).inter isClosed_closure.isPi0Two
      exact ⟨Set.range a, ⟨countable_range a, hpi02, a, rfl, ha_cauchy⟩,
        nonempty_homeomorph_withScott_of_strictMono ha_strict, hcl_eq.symm⟩
  · rintro (⟨S, _, ⟨x, rfl⟩, rfl⟩ | ⟨S, _, ⟨e⟩, rfl⟩)
    · exact ⟨{x}, isDirectedSet_singleton x, rfl⟩
    · exact ⟨S, isDirectedSet_of_homeomorph_withScott_nat e, rfl⟩

/-- In any second-countable $T_0$ space $X$, the family of closures of directed subsets of $X$
coincides precisely with the closures of singleton $\Pi^0_2$-Cauchy subsets and $\Pi^0_2$-Cauchy
subspaces homeomorphic to `Topology.WithScott ℕ`. -/
theorem directed_closures_eq_pi0TwoCauchy_withScott_closures_exists {X : Type u}
    [TopologicalSpace X] [T0Space X] [SecondCountableTopology X] :
    {A : Set X | ∃ D : Set X, IsDirectedSet D ∧ A = closure D} =
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧ (∃ x : X, S = {x}) ∧ A = closure S} ∪
      {A : Set X | ∃ S : Set X, IsPi0TwoCauchy S ∧
        Nonempty (S ≃ₜ Topology.WithScott ℕ) ∧ A = closure S} := by
  obtain ⟨d, _, hd⟩ := exists_isT0QuasiMetric_isCompatibleQuasiMetric (X := X)
  refine Subset.antisymm ?_ ?_
  · rw [directed_closures_eq_pi0TwoCauchy_withScott_closures hd]
    rintro A (⟨S, hS, hx, rfl⟩ | ⟨S, hS, hSD, rfl⟩)
    · exact Or.inl ⟨S, hS.isPi0TwoCauchy hd, hx, rfl⟩
    · exact Or.inr ⟨S, hS.isPi0TwoCauchy hd, hSD, rfl⟩
  · rintro A (⟨S, _, ⟨x, rfl⟩, rfl⟩ | ⟨S, _, ⟨e⟩, rfl⟩)
    · exact ⟨{x}, isDirectedSet_singleton x, rfl⟩
    · exact ⟨S, isDirectedSet_of_homeomorph_withScott_nat e, rfl⟩

/-- There exists a second-countable $T_0$ space $X$ with a compatible $T_0$-quasi-metric $d$ and
a closed tapered subset $A \in X^d$ (namely $A = \mathrm{Set.univ}$) that is neither a point
closure nor the closure of any subspace homeomorphic to $S_D$ (`Topology.WithScott ℕ`). -/
theorem exists_secondCountable_not_theorem_6_4 :
    ∃ (X : Type) (tX : TopologicalSpace X) (_ : @T0Space X tX) (_ : @SecondCountableTopology X tX)
      (d : X → X → ℝ),
      IsT0QuasiMetric d ∧ @IsCompatibleQuasiMetric X tX d ∧
      ∃ A : Set X, @IsClosed X tX A ∧ @IsTapered X tX A ∧
        (∀ x : X, A ≠ @closure X tX {x}) ∧
        (∀ S : Set X, Nonempty (@Homeomorph S (Topology.WithScott ℕ)
          (@instTopologicalSpaceSubtype X (· ∈ S) tX) _) → @closure X tX S ≠ A) := by
  obtain ⟨X, tX, hT0, hSC, A, hAcl, hAtap, hnot_pt, hnot_sD⟩ := corollary_3_7_counterexample
  let _ : TopologicalSpace X := tX
  obtain ⟨d, hd0, hd⟩ := exists_isT0QuasiMetric_isCompatibleQuasiMetric (X := X)
  exact ⟨X, tX, hT0, hSC, d, hd0, hd, A, hAcl, hAtap, hnot_pt,
    fun S hS hcl ↦ hnot_sD ⟨S, hcl.symm, hS⟩⟩

end Theorem64

/-! ### Theorem 6.5 and Corollary 6.6 -/

section Theorem65AndCorollary66

variable {X : Type u} [TopologicalSpace X]

private lemma cofinite_open_of_homeomorph_withScott_or_cofinite {S : Set X}
    (hS : Nonempty (S ≃ₜ Topology.WithScott ℕ) ∨ Nonempty (S ≃ₜ CofiniteTopology ℕ))
    {U : Set X} (hU : IsOpen U) (hne : (U ∩ S).Nonempty) : (S \ U).Finite := by
  rcases hS with hSD | hS1
  · obtain ⟨e⟩ := hSD
    let W : Set (Topology.WithScott ℕ) := e.symm ⁻¹' ((Subtype.val : S → X) ⁻¹' U)
    have hWopen : IsOpen W := (hU.preimage continuous_subtype_val).preimage e.symm.continuous
    have hWne : W.Nonempty := by
      obtain ⟨y, hyU, hyS⟩ := hne
      refine ⟨e ⟨y, hyS⟩, ?_⟩
      change (e.symm (e ⟨y, hyS⟩)).1 ∈ U
      simpa using hyU
    rcases Topology.WithScott.isOpen_iff_nat.mp hWopen with hWe | ⟨k, hWk⟩
    · exact False.elim (not_nonempty_empty (hWe ▸ hWne))
    · have hWc_fin : Wᶜ.Finite := by
        rw [hWk]
        refine ((finite_lt_nat k).preimage Topology.WithScott.ofScott.injective.injOn).subset ?_
        intro z hz
        exact Nat.lt_of_not_ge hz
      have hsub : S \ U ⊆ (fun t ↦ (e.symm t).1) '' Wᶜ := by
        intro y ⟨hyS, hyU⟩
        refine ⟨e ⟨y, hyS⟩, ?_, by simp⟩
        change (e.symm (e ⟨y, hyS⟩)).1 ∉ U
        simpa using hyU
      exact (hWc_fin.image _).subset hsub
  · obtain ⟨e⟩ := hS1
    let W : Set (CofiniteTopology ℕ) := e.symm ⁻¹' ((Subtype.val : S → X) ⁻¹' U)
    have hWopen : IsOpen W := (hU.preimage continuous_subtype_val).preimage e.symm.continuous
    have hWne : W.Nonempty := by
      obtain ⟨y, hyU, hyS⟩ := hne
      refine ⟨e ⟨y, hyS⟩, ?_⟩
      change (e.symm (e ⟨y, hyS⟩)).1 ∈ U
      simpa using hyU
    have hWc_fin : Wᶜ.Finite := CofiniteTopology.isOpen_iff.mp hWopen hWne
    have hsub : S \ U ⊆ (fun t ↦ (e.symm t).1) '' Wᶜ := by
      intro y ⟨hyS, hyU⟩
      refine ⟨e ⟨y, hyS⟩, ?_, by simp⟩
      change (e.symm (e ⟨y, hyS⟩)).1 ∉ U
      simpa using hyU
    exact (hWc_fin.image _).subset hsub

private lemma infinite_of_homeomorph_withScott_or_cofinite {S : Set X}
    (hS : Nonempty (S ≃ₜ Topology.WithScott ℕ) ∨ Nonempty (S ≃ₜ CofiniteTopology ℕ)) :
    S.Infinite := by
  rw [← Set.infinite_coe_iff]
  rcases hS with hSD | hS1
  · obtain ⟨e⟩ := hSD
    have : Infinite (Topology.WithScott ℕ) := infinite_withScott_nat
    exact (Equiv.infinite_iff e.toEquiv).mpr inferInstance
  · obtain ⟨e⟩ := hS1
    have : Infinite (CofiniteTopology ℕ) := infinite_cofinite_nat
    exact (Equiv.infinite_iff e.toEquiv).mpr inferInstance

private lemma isIrreducible_of_homeomorph_withScott_or_cofinite {S : Set X}
    (hS : Nonempty (S ≃ₜ Topology.WithScott ℕ) ∨ Nonempty (S ≃ₜ CofiniteTopology ℕ)) :
    IsIrreducible S := by
  rcases hS with hSD | hS1
  · obtain ⟨e⟩ := hSD
    exact isIrreducible_of_homeomorph_withScott e
  · obtain ⟨e⟩ := hS1
    exact isIrreducible_of_homeomorph_cofinite e

/-- Let $X$ be a second-countable $T_0$ space and $d$ a compatible $T_0$-quasi-metric on $X$. Then
$X$ is sober (`QuasiSober X`) if and only if every forward $d$-Cauchy sequence
$(a_n)_{n \in \mathbb{N}}$ whose range $\{a_n \mid n \in \mathbb{N}\}$ is homeomorphic to $S_D$ or
$S_1$ converges in the symmetrized metric carrier `Metric.Symmetrized d`. -/
theorem quasiSober_iff_forall_isCauchySeq_tendsto_symm [T0Space X] [SecondCountableTopology X]
    {d : X → X → ℝ} [IsT0QuasiMetric d] (hd : IsCompatibleQuasiMetric d) :
    QuasiSober X ↔
      ∀ a : ℕ → X, IsForwardCauchySeq d a →
        (Nonempty ((Set.range a) ≃ₜ Topology.WithScott ℕ) ∨
          Nonempty ((Set.range a) ≃ₜ CofiniteTopology ℕ)) →
        ∃ x : X, Tendsto (fun n ↦ toSymm d (a n)) atTop (nhds (toSymm d x)) := by
  constructor
  · intro hSober a ha_cauchy hS_hom
    let S : Set X := Set.range a
    have hS_irr : IsIrreducible S := isIrreducible_of_homeomorph_withScott_or_cofinite hS_hom
    obtain ⟨x₀, hx₀⟩ := hSober.sober hS_irr.closure isClosed_closure
    refine ⟨x₀, tendsto_symmetrized_iff.mpr fun ε hε ↦ ?_⟩
    have hball_ne : (QuasiUniformity.forwardOpenBall d x₀ ε ∩ S).Nonempty := by
      have hx₀_cl : x₀ ∈ closure S := hx₀.def ▸ hx₀.mem
      rw [_root_.mem_closure_iff] at hx₀_cl
      obtain ⟨y, hyB, hyS⟩ := hx₀_cl (QuasiUniformity.forwardOpenBall d x₀ ε)
        (hd.isOpen_forwardOpenBall x₀ ε)
        (QuasiUniformity.mem_forwardOpenBall.mpr (by simpa [IsT0QuasiMetric.self d] using hε))
      exact ⟨y, hyB, hyS⟩
    have hdiff_fin : (S \ QuasiUniformity.forwardOpenBall d x₀ ε).Finite :=
      cofinite_open_of_homeomorph_withScott_or_cofinite hS_hom
        (hd.isOpen_forwardOpenBall x₀ ε) hball_ne
    have hpre_fin : ∀ s ∈ S \ QuasiUniformity.forwardOpenBall d x₀ ε,
        {n : ℕ | a n = s}.Finite := fun s hs ↦ by
      by_contra hinf
      have hinf_set : ({n : ℕ | a n = s}).Infinite := hinf
      have hdist_zero : d x₀ s = 0 := by
        refine le_antisymm ?_ (IsT0QuasiMetric.nonneg d x₀ s)
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨N₀, hN₀⟩ := ha_cauchy (δ / 2) (half_pos hδ)
        have hhalf_ne : (QuasiUniformity.forwardOpenBall d x₀ (δ / 2) ∩ S).Nonempty := by
          have hx₀_cl : x₀ ∈ closure S := hx₀.def ▸ hx₀.mem
          rw [_root_.mem_closure_iff] at hx₀_cl
          obtain ⟨y, hyB, hyS⟩ := hx₀_cl (QuasiUniformity.forwardOpenBall d x₀ (δ / 2))
            (hd.isOpen_forwardOpenBall x₀ (δ / 2))
            (QuasiUniformity.mem_forwardOpenBall.mpr
              (by simpa [IsT0QuasiMetric.self d] using half_pos hδ))
          exact ⟨y, hyB, hyS⟩
        have hhalf_diff_fin : (S \ QuasiUniformity.forwardOpenBall d x₀ (δ / 2)).Finite :=
          cofinite_open_of_homeomorph_withScott_or_cofinite hS_hom
            (hd.isOpen_forwardOpenBall x₀ (δ / 2)) hhalf_ne
        have hS_inf : S.Infinite := infinite_of_homeomorph_withScott_or_cofinite hS_hom
        have hB_inf : (S ∩ QuasiUniformity.forwardOpenBall d x₀ (δ / 2)).Infinite := by
          intro hfin
          have hcov : S ⊆ (S ∩ QuasiUniformity.forwardOpenBall d x₀ (δ / 2)) ∪
              (S \ QuasiUniformity.forwardOpenBall d x₀ (δ / 2)) := fun y hyS ↦ by
            by_cases hyB : y ∈ QuasiUniformity.forwardOpenBall d x₀ (δ / 2)
            · exact Or.inl ⟨hyS, hyB⟩
            · exact Or.inr ⟨hyS, hyB⟩
          exact hS_inf ((hfin.union hhalf_diff_fin).subset hcov)
        obtain ⟨y, ⟨⟨m, rfl⟩, hyB⟩, hynot⟩ :=
          (hB_inf.sdiff ((finite_lt_nat N₀).image a)).nonempty
        have hN₀m : N₀ ≤ m := Nat.le_of_not_lt fun hlt ↦ hynot ⟨m, hlt, rfl⟩
        obtain ⟨n₁, hn₁_eq, hn₁_not⟩ := (hinf_set.sdiff (finite_lt_nat m)).nonempty
        have hmn₁ : m ≤ n₁ := Nat.le_of_not_lt fun hlt ↦ hn₁_not hlt
        have hdist_ms : d (a m) s < δ / 2 := hn₁_eq ▸ hN₀ m n₁ hN₀m hmn₁
        have htri : d x₀ s < δ := calc
          d x₀ s ≤ d x₀ (a m) + d (a m) s := IsT0QuasiMetric.triangle d x₀ (a m) s
          _ < δ / 2 + δ / 2 := add_lt_add hyB hdist_ms
          _ = δ := add_halves δ
        simpa only [zero_add] using htri.le
      have hs_in_ball : s ∈ QuasiUniformity.forwardOpenBall d x₀ ε := by
        rw [QuasiUniformity.mem_forwardOpenBall, hdist_zero]
        exact hε
      exact hs.2 hs_in_ball
    have hbad_fin : {n : ℕ | a n ∉ QuasiUniformity.forwardOpenBall d x₀ ε}.Finite := by
      have hbad_eq : {n : ℕ | a n ∉ QuasiUniformity.forwardOpenBall d x₀ ε} =
          ⋃ s ∈ S \ QuasiUniformity.forwardOpenBall d x₀ ε, {n : ℕ | a n = s} := by
        ext n
        simp only [mem_ofPred_eq, mem_iUnion, Set.mem_sdiff, exists_prop]
        exact ⟨fun hn ↦ ⟨a n, ⟨mem_range_self n, hn⟩, rfl⟩, fun ⟨s, ⟨_, hs⟩, hns⟩ ↦ hns ▸ hs⟩
      rw [hbad_eq]
      exact hdiff_fin.biUnion hpre_fin
    classical
    let N : ℕ := hbad_fin.toFinset.sup id + 1
    refine ⟨N, fun n hn ↦ ⟨?_, ?_⟩⟩
    · by_contra hnot
      have hmem : n ∈ hbad_fin.toFinset := hbad_fin.mem_toFinset.mpr hnot
      have hle : n ≤ hbad_fin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
    · have hsp : x₀ ⤳ a n := hx₀.specializes (subset_closure (mem_range_self n))
      rw [hd.specializes_iff_eq_zero.mp hsp]
      exact hε
  · intro hconv
    refine ⟨fun {A} hA_irr hA_cl ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hA_nogen : ∀ x : X, A ≠ closure ({x} : Set X) := fun x hx ↦
      hno x (isGenericPoint_def.mpr hx.symm)
    obtain ⟨B, a, _, ha_range, _, _, ha_cauchy, ha_ball, hB_hom, hB_cl⟩ :=
      exists_pi0Two_cauchy_subspace_of_isIrreducible hd hA_irr hA_cl hA_nogen
    have hrange_hom : Nonempty ((Set.range a) ≃ₜ Topology.WithScott ℕ) ∨
        Nonempty ((Set.range a) ≃ₜ CofiniteTopology ℕ) := ha_range.symm ▸ hB_hom
    obtain ⟨x, hx_tend⟩ := hconv a ha_cauchy hrange_hom
    have ha_le_x : ∀ i : ℕ, a i ∈ closure ({x} : Set X) := fun i ↦ by
      rw [← specializes_iff_mem_closure, hd.specializes_iff_eq_zero]
      refine le_antisymm ?_ (IsT0QuasiMetric.nonneg d (a i) x)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := tendsto_symmetrized_iff.mp hx_tend (ε / 2) (half_pos hε)
      let N := max (max i N₁) N₂
      have h1 : d (a i) (a (N + 1)) < 1 / (N + 2 : ℝ) :=
        ha_ball N i ((le_max_left i N₁).trans (le_max_left _ N₂))
      have h2 : (1 : ℝ) / (N + 2 : ℝ) ≤ 1 / (N₁ + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (by
            have hle1 : N₁ ≤ N := (le_max_right i N₁).trans (le_max_left _ N₂)
            omega : N₁ + 1 ≤ N + 2))
      have h3 : d (a (N + 1)) x < ε / 2 :=
        (hN₂ (N + 1) ((le_max_right _ N₂).trans (Nat.le_succ N))).2
      have htri : d (a i) x < ε := calc
        d (a i) x ≤ d (a i) (a (N + 1)) + d (a (N + 1)) x :=
          IsT0QuasiMetric.triangle d (a i) (a (N + 1)) x
        _ < ε / 2 + ε / 2 := add_lt_add ((h1.trans_le h2).trans hN₁) h3
        _ = ε := add_halves ε
      simpa only [zero_add] using htri.le
    have hA_sub_clx : A ⊆ closure ({x} : Set X) := by
      rw [← hB_cl, ← ha_range]
      exact closure_minimal (range_subset_iff.mpr ha_le_x) isClosed_closure
    have hxA : x ∈ A := hB_cl ▸ ha_range ▸ hd.mem_closure_of_tendsto_symm hx_tend
    have hclx_sub_A : closure ({x} : Set X) ⊆ A :=
      closure_minimal (singleton_subset_iff.mpr hxA) hA_cl
    exact hA_nogen x (Subset.antisymm hA_sub_clx hclx_sub_A)

/-- Every quasi-Polish space (second-countable and completely quasi-metrizable) is sober
(`QuasiSober X`). -/
theorem quasiSober_of_secondCountable_isCompletelyQuasiMetrizable
    [SecondCountableTopology X] [IsCompletelyQuasiMetrizable X] : QuasiSober X := by
  obtain ⟨d, _, hd, hcomp⟩ := (isCompletelyQuasiMetrizable_iff X).mp inferInstance
  have _ : T0Space X := hd.t0Space
  exact (quasiSober_iff_forall_isCauchySeq_tendsto_symm hd).mpr
    fun a ha _ ↦ (isSmythComplete_iff.mp hcomp) a ha

end Theorem65AndCorollary66

end Papers.arxiv_2409_01551
