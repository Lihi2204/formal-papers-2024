module

public import PaperLib.Topology.DomainTopology.OmegaWellFiltered
public import PaperLib.Topology.DomainTopology.Skula
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Preliminaries, Standard Completions, and Canonical Non-$\omega$-Well-Filtered Spaces

This module establishes the foundational definitions, transfinite Borel hierarchy, standard
completions, canonical non-sober spaces, and subset-determination hierarchy for Sections 1–2 and
Example 3.1 of Hualin Miao, Xiaodong Jia, Ao Shen, and Qingguo Li, *$\omega$-well-filtered spaces,
revisited* (`arXiv:2409.01551`).

## Main declarations

- `Papers.arxiv_2409_01551.borelSigma`, `Papers.arxiv_2409_01551.borelPi`,
  `Papers.arxiv_2409_01551.borelDelta`, `Papers.arxiv_2409_01551.borelSigma_one`,
  `Papers.arxiv_2409_01551.mem_borelSigma_one_iff`,
  `Papers.arxiv_2409_01551.mem_borelSigma_of_one_lt`, `Papers.arxiv_2409_01551.mem_borelPi_iff`,
  `Papers.arxiv_2409_01551.mem_borelDelta_iff`,
  `Papers.arxiv_2409_01551.mem_borelPi_two_iff_isPi0Two`,
  `Papers.arxiv_2409_01551.isSkulaClosed_of_mem_borelPi_two`: the transfinite Borel hierarchy
  $\Sigma^0_\alpha(X), \Pi^0_\alpha(X), \Delta^0_\alpha(X)$ on an arbitrary topological space $X$,
  the identification $\Pi^0_2(X) = \mathrm{IsPi0Two}$, and Skula-closedness of $\Pi^0_2$ sets.
- `Papers.arxiv_2409_01551.SOne`, `Papers.arxiv_2409_01551.SD`: the canonical countable $T_0$
  spaces $S_1 = \mathrm{CofiniteTopology}\ \mathbb{N}$ and
  $S_D = \mathrm{Topology.WithScott}\ \mathbb{N}$, together with their descending compact-saturated
  tail sequences (`sOneTail`, `sDTail`), second countability of $S_1$
  (`secondCountableTopology_sOne`), and direct proofs that neither $S_1$ nor $S_D$ is
  $\omega$-well-filtered (`not_isOmegaWellFilteredSpace_sOne`, `not_isOmegaWellFilteredSpace_sD`).
- `Papers.arxiv_2409_01551.sobrification`, `Papers.arxiv_2409_01551.wellFilterification`,
  `Papers.arxiv_2409_01551.omegaWellFilterification`, `Papers.arxiv_2409_01551.dCompletion`:
  the standard lower-Vietoris completions $X^s$, $X^w$, $X^{\omega-w}$, and $X^d$ of a $T_0$ space
  $X$, together with their canonical topological embeddings (`sobrificationUnit`,
  `wellFilterificationUnit`, `omegaWellFilterificationUnit`, `dCompletionUnit`), universal lifting
  properties, and $d$-density of $\eta_X^d(X)$ inside $X^d$ (`dCompletion_dDense`).
- `Papers.arxiv_2409_01551.IsTapered.isHDetermined_kf`,
  `Papers.arxiv_2409_01551.isHDetermined_kfOmega_implies_isHDetermined_kf`,
  `Papers.arxiv_2409_01551.isHDetermined_kf_implies_isIrreducible`,
  `Papers.arxiv_2409_01551.isHDetermined_kfOmega_iff_isHDetermined_kf_of_secondCountable`: the
  valid implications among tapered sets, $\mathrm{WD}$-sets, $\mathrm{WD}_\omega$-sets, and
  irreducible sets, together with the second-countable collapse
  $\mathrm{WD}_\omega \leftrightarrow \mathrm{WD} \leftrightarrow \text{irreducible}$.
- `Papers.arxiv_2409_01551.OmegaOneScottSpace`,
  `Papers.arxiv_2409_01551.remark_2_3_wd_not_wdOmega_counterexample`,
  `Papers.arxiv_2409_01551.remark_2_3_secondCountable_irreducible_not_tapered_counterexample`:
  concrete counterexamples on $[0, \omega_1)$ with the Scott topology and on $S_1$ refuting the two
  overstated claims in Remark 2.3.

## Source correspondence

- Subsection 2.1 (`w-well-filtered-spaces,_revisited.tex`, lines 121–139): bridged directly to
  `TopologicalSpace.IsCompactSaturated`, `TopologicalSpace.skulaTopology`,
  `TopologicalSpace.IsSkulaClosed`, `Topology.WithScott`, and `TopologicalSpace.IsDSpace`.
- Subsection 2.2, Definition 2.1 (`w-well-filtered-spaces,_revisited.tex`, lines 141–160):
  $T_0$-quasi-metrics, symmetrization, forward Cauchy sequences, Smyth completeness, and countably
  based completely quasi-metrizable spaces (`SecondCountableTopology` and
  `IsCompletelyQuasiMetrizable`) are formalized in `PaperLib.Topology.QuasiMetric.Wilson` and
  applied in `QuasiMetricSobriety.lean`.
- Subsection 2.2, Definition 2.2 (`w-well-filtered-spaces,_revisited.tex`, lines 162–172):
  `borelSigma`, `borelPi`, `borelDelta`, `borelSigma_one`, `mem_borelSigma_one_iff`,
  `mem_borelSigma_of_one_lt`, `mem_borelPi_iff`, `mem_borelDelta_iff`,
  `mem_borelPi_two_iff_isPi0Two`, `isSkulaClosed_of_mem_borelPi_two`.
- Subsection 2.3 (`w-well-filtered-spaces,_revisited.tex`, lines 175–182):
  `sobrification`, `sobrificationUnit`, `instQuasiSoberSobrification`,
  `existsUnique_sobrification_lift`.
- Subsection 2.4 (`w-well-filtered-spaces,_revisited.tex`, lines 185–194):
  `isHDetermined_kf_iff_forall_isWellFilteredSpace`,
  `isHDetermined_kfOmega_iff_forall_isOmegaWellFilteredSpace`, `wellFilterification`,
  `wellFilterificationUnit`, `instIsWellFilteredSpaceWellFilterification`,
  `existsUnique_wellFilterification_lift`, `omegaWellFilterification`,
  `omegaWellFilterificationUnit`, `instIsOmegaWellFilteredSpaceOmegaWellFilterification`,
  `existsUnique_omegaWellFilterification_lift`.
- Subsection 2.5 (`w-well-filtered-spaces,_revisited.tex`, lines 195–205):
  `dCompletion`, `dCompletionUnit`, `instIsDSpaceDCompletion`, `existsUnique_dCompletion_lift`,
  `dCompletion_dDense`, `IsTapered.isHDetermined_kf`,
  `isHDetermined_kfOmega_implies_isHDetermined_kf`, `isHDetermined_kf_implies_isIrreducible`,
  `isHDetermined_kfOmega_iff_isHDetermined_kf_of_secondCountable`.
- Subsection 2.6 (`w-well-filtered-spaces,_revisited.tex`, lines 212–215): bridged directly to
  `TopologicalSpace.IsKFSet`, `TopologicalSpace.IsKFOmegaSet`, and `TopologicalSpace.IsRudinSpace`.
- Example 3.1 (`w-well-filtered-spaces,_revisited.tex`, lines 225–257):
  `SOne`, `SD`, `sOneTail`, `sDTail`, `not_isOmegaWellFilteredSpace_sOne`,
  `not_isOmegaWellFilteredSpace_sD`.

## Formalization Notes

- Remark 2.3 (`w-well-filtered-spaces,_revisited.tex`, lines 203–205, `arXiv:2409.01551`):
  1. The remark states that $\mathrm{WD}$-sets are $\mathrm{WD}_\omega$-sets. Since every
     well-filtered space is $\omega$-well-filtered, the inclusion of determined subset classes goes
     in the opposite direction: every $\mathrm{WD}_\omega$-set is a $\mathrm{WD}$-set
     (`isHDetermined_kfOmega_implies_isHDetermined_kf`), whereas in $[0, \omega_1)$ equipped with
     the Scott topology (`OmegaOneScottSpace`), `Set.univ` is closed, tapered, and a
     $\mathrm{WD}$-set, yet not a $\mathrm{WD}_\omega$-set
     (`remark_2_3_wd_not_wdOmega_counterexample`).
  2. The remark states that if $X$ is second-countable, all four classes (tapered, $\mathrm{WD}$,
     $\mathrm{WD}_\omega$, and irreducible) coincide. While $\mathrm{WD}$, $\mathrm{WD}_\omega$,
     and irreducible subsets coincide in second-countable $T_0$ spaces, tapered subsets do not:
     in $S_1 = \mathrm{CofiniteTopology}\ \mathbb{N}$, `Set.univ` is closed, irreducible,
     $\mathrm{WD}_\omega$, and $\mathrm{WD}$, yet not tapered
     (`remark_2_3_secondCountable_irreducible_not_tapered_counterexample`, consistent with line 331
     of the source).
-/

@[expose] public section

open Filter Function Order Set Topology

universe u

namespace Papers.arxiv_2409_01551

open TopologicalSpace

/-! ### 1. Transfinite Borel Hierarchy ($\Sigma^0_\alpha$, $\Pi^0_\alpha$, $\Delta^0_\alpha$) -/

section BorelHierarchy

variable {X : Type u} [TopologicalSpace X]

/-- The additive Borel class $\Sigma^0_\alpha(X)$ on a topological space `X`, defined by
well-founded ordinal recursion: for $\alpha \le 1$, $\Sigma^0_\alpha(X)$ is the family of open
subsets of `X`; for $\alpha > 1$, $\Sigma^0_\alpha(X)$ consists of all countable unions
$\bigcup_{i \in \mathbb{N}} (B_i \setminus B'_i)$ with $B_i, B'_i \in \Sigma^0_{\beta_i}(X)$ for
some $1 \le \beta_i < \alpha$. -/
noncomputable def borelSigma (α : Ordinal.{0}) : Set (Set X) :=
  WellFounded.fix wellFounded_lt
    (fun γ rec ↦
      if γ ≤ 1 then {U : Set X | IsOpen U}
      else
        {A : Set X |
          ∃ (B B' : ℕ → Set X),
            (∀ i, ∃ β, ∃ hβ : β < γ, 1 ≤ β ∧ B i ∈ rec β hβ ∧ B' i ∈ rec β hβ) ∧
            A = ⋃ i, (B i \ B' i)})
    α

/-- For every ordinal $\alpha \le 1$, `borelSigma α` equals the family of open subsets of `X`. -/
theorem borelSigma_of_le_one {α : Ordinal.{0}} (hα : α ≤ 1) :
    borelSigma (X := X) α = {U : Set X | IsOpen U} := by
  unfold borelSigma
  rw [WellFounded.fix_eq, ite_eq_left hα]

/-- Base level of the Borel hierarchy: $\Sigma^0_1(X)$ is the family of open subsets of `X`. -/
theorem borelSigma_one :
    borelSigma (X := X) (1 : Ordinal.{0}) = {U : Set X | IsOpen U} :=
  borelSigma_of_le_one le_rfl

/-- Membership characterization for $\Sigma^0_1(X)$: a subset belongs to `borelSigma 1` if and only
if it is open. -/
@[simp, grind =]
theorem mem_borelSigma_one_iff {A : Set X} :
    A ∈ borelSigma (1 : Ordinal.{0}) ↔ IsOpen A := by
  rw [borelSigma_one]
  rfl

/-- Recursive characterization of $\Sigma^0_\alpha(X)$ for $\alpha > 1$. -/
theorem borelSigma_of_one_lt {α : Ordinal.{0}} (hα : 1 < α) :
    borelSigma (X := X) α =
      {A : Set X |
        ∃ (B B' : ℕ → Set X),
          (∀ i, ∃ β < α, 1 ≤ β ∧ B i ∈ borelSigma β ∧ B' i ∈ borelSigma β) ∧
          A = ⋃ i, (B i \ B' i)} := by
  conv_lhs => unfold borelSigma
  rw [WellFounded.fix_eq, ite_eq_right (not_le.mpr hα)]
  ext A
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨B, B', hBB', rfl⟩
    exact ⟨B, B', fun i ↦ by
      obtain ⟨β, hβ, h1β, hB, hB'⟩ := hBB' i
      exact ⟨β, hβ, h1β, hB, hB'⟩, rfl⟩
  · rintro ⟨B, B', hBB', rfl⟩
    exact ⟨B, B', fun i ↦ by
      obtain ⟨β, hβ, h1β, hB, hB'⟩ := hBB' i
      exact ⟨β, hβ, h1β, hB, hB'⟩, rfl⟩

/-- Membership characterization for $\Sigma^0_\alpha(X)$ when $\alpha > 1$: a subset belongs to
`borelSigma α` if and only if it is a countable union $\bigcup_i (B_i \setminus B'_i)$ with each
pair $B_i, B'_i$ in `borelSigma β` for some $1 \le \beta < \alpha$. -/
theorem mem_borelSigma_of_one_lt {α : Ordinal.{0}} (hα : 1 < α) {A : Set X} :
    A ∈ borelSigma α ↔
      ∃ (B B' : ℕ → Set X),
        (∀ i, ∃ β < α, 1 ≤ β ∧ B i ∈ borelSigma β ∧ B' i ∈ borelSigma β) ∧
        A = ⋃ i, (B i \ B' i) := by
  rw [borelSigma_of_one_lt hα]
  rfl

/-- The multiplicative Borel class $\Pi^0_\alpha(X) = \{A \subseteq X \mid A^c \in
\Sigma^0_\alpha(X)\}$ on a topological space `X`. -/
def borelPi (α : Ordinal.{0}) : Set (Set X) :=
  {A : Set X | Aᶜ ∈ borelSigma α}

/-- Explicit definition of `TopologicalSpace.borelPi`. -/
theorem borelPi_def (α : Ordinal.{0}) :
    borelPi (X := X) α = {A : Set X | Aᶜ ∈ borelSigma α} :=
  rfl

/-- Membership characterization for $\Pi^0_\alpha(X)$. -/
@[simp, grind =]
theorem mem_borelPi_iff {α : Ordinal.{0}} {A : Set X} :
    A ∈ borelPi α ↔ Aᶜ ∈ borelSigma α :=
  Iff.rfl

/-- The ambiguous Borel class $\Delta^0_\alpha(X) = \Sigma^0_\alpha(X) \cap \Pi^0_\alpha(X)$ on a
topological space `X`. -/
noncomputable def borelDelta (α : Ordinal.{0}) : Set (Set X) :=
  borelSigma α ∩ borelPi α

/-- Explicit definition of `TopologicalSpace.borelDelta`. -/
theorem borelDelta_def (α : Ordinal.{0}) :
    borelDelta (X := X) α = borelSigma α ∩ borelPi α :=
  rfl

/-- Membership characterization for $\Delta^0_\alpha(X)$. -/
@[simp, grind =]
theorem mem_borelDelta_iff {α : Ordinal.{0}} {A : Set X} :
    A ∈ borelDelta α ↔ A ∈ borelSigma α ∧ A ∈ borelPi α :=
  Iff.rfl

private lemma eq_one_of_lt_two_of_one_le {β : Ordinal.{0}} (hβ2 : β < 2) (h1β : 1 ≤ β) :
    β = 1 := by
  have hle : β ≤ 1 := by
    have h2 : (2 : Ordinal.{0}) = Order.succ (1 : Ordinal.{0}) := by
      rw [Order.succ_eq_add_one]
      norm_num
    rw [h2, Order.lt_succ_iff] at hβ2
    exact hβ2
  exact le_antisymm hle h1β

/-- A subset $S \subseteq X$ belongs to the second multiplicative Borel class $\Pi^0_2(X)$ if and
only if it satisfies `IsPi0Two S` (equivalently, $S = \bigcap_{n \in \mathbb{N}} (F_n \cup U_n)$
with each $F_n$ closed and each $U_n$ open). -/
theorem mem_borelPi_two_iff_isPi0Two {S : Set X} :
    S ∈ borelPi (2 : Ordinal.{0}) ↔ IsPi0Two S := by
  have h12 : (1 : Ordinal.{0}) < 2 := by norm_num
  rw [mem_borelPi_iff, mem_borelSigma_of_one_lt h12, isPi0Two_iff_exists_isClosed_union_isOpen]
  constructor
  · rintro ⟨B, B', hBB', hcompl⟩
    have hopen : ∀ i, IsOpen (B i) ∧ IsOpen (B' i) := fun i ↦ by
      obtain ⟨β, hβ2, h1β, hB, hB'⟩ := hBB' i
      have hβ1 : β = 1 := eq_one_of_lt_two_of_one_le hβ2 h1β
      subst hβ1
      exact ⟨mem_borelSigma_one_iff.mp hB, mem_borelSigma_one_iff.mp hB'⟩
    refine ⟨fun i ↦ (B i)ᶜ, B', fun i ↦ (hopen i).1.isClosed_compl, fun i ↦ (hopen i).2, ?_⟩
    have hS : S = (⋃ i, (B i \ B' i))ᶜ := by rw [← hcompl, compl_compl]
    rw [hS]
    ext x
    simp [imp_iff_not_or]
  · rintro ⟨F, U, hFc, hUo, rfl⟩
    refine ⟨fun i ↦ (F i)ᶜ, U, fun i ↦
      ⟨1, h12, le_rfl, mem_borelSigma_one_iff.mpr (hFc i).isOpen_compl,
        mem_borelSigma_one_iff.mpr (hUo i)⟩, ?_⟩
    ext x
    simp

/-- Every $\Pi^0_2$ subset of a topological space $X$ is closed in the Skula (strong) topology. -/
theorem isSkulaClosed_of_mem_borelPi_two {S : Set X} (hS : S ∈ borelPi (2 : Ordinal.{0})) :
    IsSkulaClosed S :=
  (mem_borelPi_two_iff_isPi0Two.mp hS).isSkulaClosed

end BorelHierarchy

/-! ### 2. Canonical Non-$\omega$-Well-Filtered Spaces $S_1$ and $S_D$ -/

section CanonicalSpaces

/-- The canonical $T_1$ space $S_1$: the natural numbers equipped with the cofinite topology. -/
abbrev SOne : Type := CofiniteTopology ℕ

/-- The canonical $T_0$ space $S_D$: the natural numbers equipped with the Scott topology of the
usual order. -/
abbrev SD : Type := Topology.WithScott ℕ

/-- `SOne` (`CofiniteTopology ℕ`) is second-countable, as its open sets are $\emptyset$ and the
complements of finite subsets of $\mathbb{N}$. -/
scoped instance secondCountableTopology_sOne : SecondCountableTopology SOne := by
  let ℬ : Set (Set SOne) :=
    insert ∅ (Set.range fun s : Finset ℕ ↦ (CofiniteTopology.of '' (s : Set ℕ))ᶜ)
  have hℬcnt : ℬ.Countable := (countable_range _).insert ∅
  have hℬopen : ∀ U : Set SOne, IsOpen U ↔ U ∈ ℬ := fun U ↦ by
    rw [CofiniteTopology.isOpen_iff']
    constructor
    · rintro (rfl | hfin)
      · exact mem_insert ∅ _
      · refine Or.inr ⟨(hfin.preimage CofiniteTopology.of.injective.injOn).toFinset, ?_⟩
        ext x
        simp
    · rintro (rfl | ⟨s, rfl⟩)
      · exact Or.inl rfl
      · right
        rw [compl_compl]
        exact s.finite_toSet.image CofiniteTopology.of
  refine ⟨⟨ℬ, hℬcnt, le_antisymm ?_ ?_⟩⟩
  · rw [le_generateFrom_iff_subset_isOpen]
    intro U hU
    exact (hℬopen U).mpr hU
  · intro U hU
    exact @isOpen_generateFrom_of_mem SOne ℬ U ((hℬopen U).mp hU)

/-- The $n$-th tail $K_n = \{m \in \mathbb{N} \mid n \le m\}$ inside `SOne`. -/
def sOneTail (n : ℕ) : Set SOne :=
  CofiniteTopology.of '' {m : ℕ | n ≤ m}

/-- Explicit definition of `TopologicalSpace.sOneTail`. -/
theorem sOneTail_def (n : ℕ) :
    sOneTail n = CofiniteTopology.of '' {m : ℕ | n ≤ m} :=
  rfl

@[simp, grind =]
theorem mem_sOneTail_iff {n : ℕ} {x : SOne} :
    x ∈ sOneTail n ↔ n ≤ CofiniteTopology.of.symm x := by
  rw [sOneTail_def]
  exact ⟨fun ⟨m, hnm, hmx⟩ ↦ by simpa [← hmx] using hnm,
    fun h ↦ ⟨CofiniteTopology.of.symm x, h, CofiniteTopology.of.apply_symm_apply x⟩⟩

/-- Every tail `sOneTail n` in `SOne` is nonempty. -/
theorem nonempty_sOneTail (n : ℕ) : (sOneTail n).Nonempty :=
  ⟨CofiniteTopology.of n, mem_sOneTail_iff.mpr (by simp)⟩

/-- The sequence `sOneTail` is antitone. -/
theorem antitone_sOneTail : Antitone sOneTail :=
  fun _ _ hmn _ hx ↦ mem_sOneTail_iff.mpr (hmn.trans (mem_sOneTail_iff.mp hx))

/-- Every tail `sOneTail n` is compact saturated in `SOne`. -/
theorem isCompactSaturated_sOneTail (n : ℕ) : IsCompactSaturated (sOneTail n) :=
  isCompactSaturated_iff_isCompact.mpr (isCompact_cofinite_nat (sOneTail n))

/-- The intersection of all tails `sOneTail n` ($n \in \mathbb{N}$) in `SOne` is empty. -/
theorem iInter_sOneTail_eq_empty : (⋂ n : ℕ, sOneTail n) = ∅ := by
  ext x
  simp only [mem_iInter, mem_sOneTail_iff, mem_empty_iff_false, iff_false, not_forall, not_le]
  exact ⟨CofiniteTopology.of.symm x + 1, Nat.lt_succ_self _⟩

/-- Direct tail-intersection proof that $S_1$ (`CofiniteTopology ℕ`) is not $\omega$-well-filtered:
the nonempty compact saturated sets `sOneTail n` have empty intersection. -/
theorem not_isOmegaWellFilteredSpace_sOne : ¬ IsOmegaWellFilteredSpace SOne := by
  intro hOWF
  have hsub : (⋂ n : ℕ, sOneTail n) ⊆ (∅ : Set SOne) := by simp [iInter_sOneTail_eq_empty]
  obtain ⟨n, hn⟩ := (isOmegaWellFilteredSpace_iff_antitone.mp hOWF)
    antitone_sOneTail isCompactSaturated_sOneTail isOpen_empty hsub
  exact Set.not_nonempty_empty ((nonempty_sOneTail n).mono hn)

/-- The $n$-th tail $K_n = \{m \in \mathbb{N} \mid n \le m\}$ inside `SD`. -/
def sDTail (n : ℕ) : Set SD :=
  Set.Ici (Topology.WithScott.toScott n)

/-- Explicit definition of `TopologicalSpace.sDTail`. -/
theorem sDTail_def (n : ℕ) :
    sDTail n = Set.Ici (Topology.WithScott.toScott n) :=
  rfl

@[simp, grind =]
theorem mem_sDTail_iff {n : ℕ} {x : SD} :
    x ∈ sDTail n ↔ n ≤ Topology.WithScott.ofScott x :=
  Iff.rfl

/-- Every tail `sDTail n` in `SD` is nonempty. -/
theorem nonempty_sDTail (n : ℕ) : (sDTail n).Nonempty :=
  ⟨Topology.WithScott.toScott n, mem_sDTail_iff.mpr le_rfl⟩

/-- The sequence `sDTail` is antitone. -/
theorem antitone_sDTail : Antitone sDTail :=
  fun _ _ hmn _ hx ↦ hmn.trans hx

/-- Every tail `sDTail n` is compact saturated in `SD`. -/
theorem isCompactSaturated_sDTail (n : ℕ) : IsCompactSaturated (sDTail n) :=
  isCompactSaturated_Ici_withScott_nat n

/-- The intersection of all tails `sDTail n` ($n \in \mathbb{N}$) in `SD` is empty. -/
theorem iInter_sDTail_eq_empty : (⋂ n : ℕ, sDTail n) = ∅ := by
  ext x
  simp only [mem_iInter, mem_sDTail_iff, mem_empty_iff_false, iff_false, not_forall, not_le]
  exact ⟨Topology.WithScott.ofScott x + 1, Nat.lt_succ_self _⟩

/-- Direct tail-intersection proof that $S_D$ (`Topology.WithScott ℕ`) is not
$\omega$-well-filtered: the nonempty compact saturated sets `sDTail n` have empty intersection. -/
theorem not_isOmegaWellFilteredSpace_sD : ¬ IsOmegaWellFilteredSpace SD := by
  intro hOWF
  have hsub : (⋂ n : ℕ, sDTail n) ⊆ (∅ : Set SD) := by simp [iInter_sDTail_eq_empty]
  obtain ⟨n, hn⟩ := (isOmegaWellFilteredSpace_iff_antitone.mp hOWF)
    antitone_sDTail isCompactSaturated_sDTail isOpen_empty hsub
  exact Set.not_nonempty_empty ((nonempty_sDTail n).mono hn)

/-- `Set.univ` is a $\mathrm{KF}_\omega$-set in `SOne` (`CofiniteTopology ℕ`). -/
theorem isKFOmegaSet_univ_sOne : IsKFOmegaSet (Set.univ : Set SOne) := by
  rw [isKFOmegaSet_iff_exists_antitone, closure_univ]
  refine ⟨univ_nonempty, sOneTail, antitone_sOneTail, isCompactSaturated_sOneTail,
    ⟨isClosed_univ, by
      rintro S ⟨n, rfl⟩
      simpa using nonempty_sOneTail n⟩, fun D hD _ ↦ ?_⟩
  rcases CofiniteTopology.isClosed_iff.mp hD.1 with hU | hfin
  · exact hU.symm.subset
  · classical
    let N : ℕ := (hfin.preimage CofiniteTopology.of.injective.injOn).toFinset.sup id + 1
    obtain ⟨x, hxD, hxT⟩ := hD.2 (sOneTail N) (mem_range_self N)
    have hmem : CofiniteTopology.of.symm x ∈
        (hfin.preimage CofiniteTopology.of.injective.injOn).toFinset :=
      Finite.mem_toFinset _ |>.mpr (by simpa using hxD)
    have hle := Finset.le_sup (f := id) hmem
    have hge : N ≤ CofiniteTopology.of.symm x := mem_sOneTail_iff.mp hxT
    dsimp [N, id] at hle hge
    omega

/-- `Set.univ` is a $\mathrm{KF}_\omega$-set in `SD` (`Topology.WithScott ℕ`). -/
theorem isKFOmegaSet_univ_sD : IsKFOmegaSet (Set.univ : Set SD) := by
  rw [isKFOmegaSet_iff_exists_antitone, closure_univ]
  refine ⟨univ_nonempty, sDTail, antitone_sDTail, isCompactSaturated_sDTail,
    ⟨isClosed_univ, by
      rintro S ⟨n, rfl⟩
      simpa using nonempty_sDTail n⟩, fun D hD _ ↦ ?_⟩
  intro x _
  by_contra hxD
  rcases Topology.WithScott.isOpen_iff_nat.mp hD.1.isOpen_compl with hemp | ⟨k, hkc⟩
  · exact Set.notMem_empty x (hemp ▸ hxD)
  · obtain ⟨y, hyD, hyT⟩ := hD.2 (sDTail k) (mem_range_self k)
    have hyc : y ∈ Dᶜ := hkc.symm ▸ hyT
    exact hyc hyD

end CanonicalSpaces

/-! ### 3. Standard Lower-Vietoris Completions ($X^s$, $X^w$, $X^{\omega-w}$, $X^d$) -/

section StandardCompletions

/-- Characterization of $\mathrm{WD}$-sets (`SubsetSelection.kf.IsHDetermined`): a subset
$A \subseteq X$ is $\mathcal{KF}$-determined if and only if for every well-filtered $T_0$ space $Y$
and continuous $f : X \to Y$, there is a unique $y \in Y$ with
$\overline{f(A)} = \overline{\{y\}}$. -/
theorem isHDetermined_kf_iff_forall_isWellFilteredSpace {X : Type u} [TopologicalSpace X]
    {A : Set X} :
    SubsetSelection.kf.IsHDetermined A ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [IsWellFilteredSpace Y] (f : X → Y),
        Continuous f → ∃! y : Y, IsGenericPoint y (closure (f '' A)) := by
  rw [SubsetSelection.isHDetermined_iff_existsUnique]
  refine ⟨fun h Y _ _ _ f hf ↦ h Y (SubsetSelection.isHSober_kf_iff_isWellFilteredSpace.mpr ‹_›)
    f hf, fun h Y _ _ hY f hf ↦ ?_⟩
  have hWF : IsWellFilteredSpace Y := SubsetSelection.isHSober_kf_iff_isWellFilteredSpace.mp hY
  exact h Y f hf

/-- Characterization of $\mathrm{WD}_\omega$-sets (`SubsetSelection.kfOmega.IsHDetermined`): a
subset $A \subseteq X$ is $\mathcal{KF}_\omega$-determined if and only if for every
$\omega$-well-filtered $T_0$ space $Y$ and continuous $f : X \to Y$, there is a unique $y \in Y$
with $\overline{f(A)} = \overline{\{y\}}$. -/
theorem isHDetermined_kfOmega_iff_forall_isOmegaWellFilteredSpace {X : Type u} [TopologicalSpace X]
    {A : Set X} :
    SubsetSelection.kfOmega.IsHDetermined A ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [T0Space Y] [IsOmegaWellFilteredSpace Y]
        (f : X → Y), Continuous f → ∃! y : Y, IsGenericPoint y (closure (f '' A)) := by
  rw [SubsetSelection.isHDetermined_iff_existsUnique]
  refine ⟨fun h Y _ _ _ f hf ↦
    h Y (SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mpr ‹_›) f hf,
    fun h Y _ _ hY f hf ↦ ?_⟩
  have hOWF : IsOmegaWellFilteredSpace Y :=
    SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mp hY
  exact h Y f hf

/-- The standard sobrification $X^s$ of a $T_0$ space $X$, consisting of all closed irreducible
subsets of $X$ endowed with the lower Vietoris topology. -/
abbrev sobrification (X : Type u) [TopologicalSpace X] [T0Space X] : Type u :=
  SubsetSelection.irreducible.Completion X

/-- The canonical unit embedding $\eta_X^s : X \to X^s$, $x \mapsto \overline{\{x\}}$. -/
abbrev sobrificationUnit {X : Type u} [TopologicalSpace X] [T0Space X] : X → sobrification X :=
  SubsetSelection.Completion.unit SubsetSelection.irreducible

/-- The standard sobrification $X^s$ is sober (`QuasiSober` and `T0Space`). -/
scoped instance instQuasiSoberSobrification (X : Type u) [TopologicalSpace X] [T0Space X] :
    QuasiSober (sobrification X) :=
  SubsetSelection.isHSober_irreducible_iff_quasiSober.mp
    (SubsetSelection.isHSober_completion SubsetSelection.irreducible
      SubsetSelection.isIrreducible_irreducible X)

/-- Universal property of the standard sobrification $X^s$. -/
theorem existsUnique_sobrification_lift {X Z : Type u} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Z] [T0Space Z] [QuasiSober Z] (f : X → Z) (hf : Continuous f) :
    ∃! g : C(sobrification X, Z), ∀ x : X, g (sobrificationUnit x) = f x :=
  SubsetSelection.Completion.existsUnique_lift SubsetSelection.isIrreducible_irreducible
    (SubsetSelection.isHSober_irreducible_iff_quasiSober.mpr ‹_›) f hf

/-- The standard well-filterification $X^w$ of a $T_0$ space $X$, consisting of all closed
$\mathrm{WD}$-subsets of $X$ endowed with the lower Vietoris topology. -/
abbrev wellFilterification (X : Type u) [TopologicalSpace X] [T0Space X] : Type u :=
  SubsetSelection.kf.Completion X

/-- The canonical unit embedding $\eta_X^w : X \to X^w$, $x \mapsto \overline{\{x\}}$. -/
abbrev wellFilterificationUnit {X : Type u} [TopologicalSpace X] [T0Space X] :
    X → wellFilterification X :=
  SubsetSelection.Completion.unit SubsetSelection.kf

/-- The standard well-filterification $X^w$ is well-filtered. -/
scoped instance instIsWellFilteredSpaceWellFilterification (X : Type u) [TopologicalSpace X]
    [T0Space X] : IsWellFilteredSpace (wellFilterification X) :=
  SubsetSelection.isHSober_kf_iff_isWellFilteredSpace.mp
    (SubsetSelection.isHSober_completion SubsetSelection.kf SubsetSelection.isIrreducible_kf X)

/-- Universal property of the standard well-filterification $X^w$. -/
theorem existsUnique_wellFilterification_lift {X Z : Type u} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Z] [T0Space Z] [IsWellFilteredSpace Z] (f : X → Z) (hf : Continuous f) :
    ∃! g : C(wellFilterification X, Z), ∀ x : X, g (wellFilterificationUnit x) = f x :=
  SubsetSelection.Completion.existsUnique_lift SubsetSelection.isIrreducible_kf
    (SubsetSelection.isHSober_kf_iff_isWellFilteredSpace.mpr ‹_›) f hf

/-- The standard $\omega$-well-filterification $X^{\omega-w}$ of a $T_0$ space $X$, consisting of
all closed $\mathrm{WD}_\omega$-subsets of $X$ endowed with the lower Vietoris topology. -/
abbrev omegaWellFilterification (X : Type u) [TopologicalSpace X] [T0Space X] : Type u :=
  SubsetSelection.kfOmega.Completion X

/-- The canonical unit embedding $\eta_X^{\omega-w} : X \to X^{\omega-w}$,
$x \mapsto \overline{\{x\}}$. -/
abbrev omegaWellFilterificationUnit {X : Type u} [TopologicalSpace X] [T0Space X] :
    X → omegaWellFilterification X :=
  SubsetSelection.Completion.unit SubsetSelection.kfOmega

/-- The standard $\omega$-well-filterification $X^{\omega-w}$ is $\omega$-well-filtered. -/
scoped instance instIsOmegaWellFilteredSpaceOmegaWellFilterification (X : Type u)
    [TopologicalSpace X] [T0Space X] : IsOmegaWellFilteredSpace (omegaWellFilterification X) :=
  SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mp
    (SubsetSelection.isHSober_completion SubsetSelection.kfOmega
      SubsetSelection.isIrreducible_kfOmega X)

/-- Universal property of the standard $\omega$-well-filterification $X^{\omega-w}$. -/
theorem existsUnique_omegaWellFilterification_lift {X Z : Type u} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Z] [T0Space Z] [IsOmegaWellFilteredSpace Z] (f : X → Z) (hf : Continuous f) :
    ∃! g : C(omegaWellFilterification X, Z), ∀ x : X, g (omegaWellFilterificationUnit x) = f x :=
  SubsetSelection.Completion.existsUnique_lift SubsetSelection.isIrreducible_kfOmega
    (SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mpr ‹_›) f hf

/-- The standard $D$-completion $X^d$ of a $T_0$ space $X$, consisting of all closed tapered
subsets of $X$ endowed with the lower Vietoris topology. -/
abbrev dCompletion (X : Type u) [TopologicalSpace X] [T0Space X] : Type u :=
  SubsetSelection.directed.Completion X

/-- The canonical unit embedding $\eta_X^d : X \to X^d$, $x \mapsto \overline{\{x\}}$. -/
abbrev dCompletionUnit {X : Type u} [TopologicalSpace X] [T0Space X] : X → dCompletion X :=
  SubsetSelection.Completion.unit SubsetSelection.directed

/-- The standard $D$-completion $X^d$ is a $d$-space (monotone convergence space). -/
scoped instance instIsDSpaceDCompletion (X : Type u) [TopologicalSpace X] [T0Space X] :
    IsDSpace (dCompletion X) :=
  SubsetSelection.isHSober_directed_iff_isDSpace.mp
    (SubsetSelection.isHSober_completion SubsetSelection.directed
      SubsetSelection.isIrreducible_directed X)

/-- Universal property of the standard $D$-completion $X^d$. -/
theorem existsUnique_dCompletion_lift {X Z : Type u} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace Z] [T0Space Z] [IsDSpace Z] (f : X → Z) (hf : Continuous f) :
    ∃! g : C(dCompletion X, Z), ∀ x : X, g (dCompletionUnit x) = f x :=
  SubsetSelection.Completion.existsUnique_lift SubsetSelection.isIrreducible_directed
    (SubsetSelection.isHSober_directed_iff_isDSpace.mpr ‹_›) f hf

/-- **$d$-density of the standard $D$-completion**: any sub-dcpo `C` of `dCompletion X` containing
`Set.range dCompletionUnit` equals the entire space `dCompletion X`. -/
theorem dCompletion_dDense {X : Type u} [TopologicalSpace X] [T0Space X] {C : Set (dCompletion X)}
    (hrange : Set.range (dCompletionUnit (X := X)) ⊆ C)
    (hsup : ∀ ⦃D : Set (dCompletion X)⦄, D ⊆ C → IsDirectedSet D →
      ∀ ⦃B : dCompletion X⦄, IsGenericPoint B (closure D) → B ∈ C) :
    C = Set.univ := by
  have hC_dspace : IsDSpace C := ⟨fun D₀ hD₀ ↦ by
    obtain ⟨B, hB⟩ := (hD₀.image continuous_subtype_val).exists_isGenericPoint_closure
    have hBC : B ∈ C := hsup (Subtype.coe_image_subset C D₀)
      (hD₀.image continuous_subtype_val) hB
    refine ⟨⟨B, hBC⟩, ?_⟩
    rw [isGenericPoint_def, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.image_singleton,
      hB.def]⟩
  have hC_hsober : SubsetSelection.directed.IsHSober C :=
    SubsetSelection.isHSober_directed_iff_isDSpace.mpr hC_dspace
  let j : X → C := fun x ↦ ⟨dCompletionUnit x, hrange ⟨x, rfl⟩⟩
  have hj : Continuous j :=
    (SubsetSelection.Completion.continuous_unit SubsetSelection.directed).subtype_mk _
  refine eq_univ_of_forall fun A ↦ ?_
  obtain ⟨c, hc⟩ := A.isHDetermined C hC_hsober j hj
  have hAc : A = c.1 := by
    ext x
    constructor
    · intro hxA
      have hjx : j x ∈ closure ({c} : Set C) := hc.def ▸ subset_closure ⟨x, hxA, rfl⟩
      have hux : dCompletionUnit x ∈ closure ({c.1} : Set (dCompletion X)) := by
        have himg : Subtype.val '' closure ({c} : Set C) ⊆
            closure ({c.1} : Set (dCompletion X)) := by
          simpa using image_closure_subset_closure_image
            (f := (Subtype.val : C → dCompletion X)) continuous_subtype_val (s := ({c} : Set C))
        exact himg ⟨j x, hjx, rfl⟩
      rw [SubsetSelection.Completion.closure_singleton_eq_subset] at hux
      exact hux (subset_closure (mem_singleton x))
    · intro hxc
      have hcmem : c ∈ closure (j '' A.carrier) := hc.def ▸ hc.mem
      have hc1mem : c.1 ∈ closure (dCompletionUnit '' A.carrier) := by
        have himg : (Subtype.val : C → dCompletion X) '' closure (j '' A.carrier) ⊆
            closure ((Subtype.val : C → dCompletion X) '' (j '' A.carrier)) :=
          image_closure_subset_closure_image continuous_subtype_val
        have heq : (Subtype.val : C → dCompletion X) '' (j '' A.carrier) =
            dCompletionUnit '' A.carrier := by
          ext B; simp [j]
        exact (heq ▸ himg) ⟨c, hcmem, rfl⟩
      rw [SubsetSelection.Completion.closure_image_unit_eq_subset
        SubsetSelection.isIrreducible_directed A.isClosed] at hc1mem
      exact hc1mem hxc
  exact hAc ▸ c.2

end StandardCompletions

/-! ### 4. Hierarchy of Determined Subsets and Counterexamples for Remark 2.3 -/

section HierarchyAndCounterexamples

/-- Every tapered subset of a topological space $X$ is a $\mathrm{WD}$-set
(`SubsetSelection.kf.IsHDetermined`). -/
theorem IsTapered.isHDetermined_kf {X : Type u} [TopologicalSpace X] {A : Set X}
    (hA : IsTapered A) : SubsetSelection.kf.IsHDetermined A :=
  (isTapered_iff_isHDetermined_directed.mp hA).mono SubsetSelection.directed_le_kf

/-- Every $\mathrm{WD}_\omega$-set (`SubsetSelection.kfOmega.IsHDetermined`) is a
$\mathrm{WD}$-set (`SubsetSelection.kf.IsHDetermined`). -/
theorem isHDetermined_kfOmega_implies_isHDetermined_kf {X : Type u} [TopologicalSpace X]
    {A : Set X} (hA : SubsetSelection.kfOmega.IsHDetermined A) :
    SubsetSelection.kf.IsHDetermined A :=
  hA.mono SubsetSelection.kfOmega_le_kf

/-- Every $\mathrm{WD}$-set (`SubsetSelection.kf.IsHDetermined`) is topologically irreducible. -/
theorem isHDetermined_kf_implies_isIrreducible {X : Type u} [TopologicalSpace X] {A : Set X}
    (hA : SubsetSelection.kf.IsHDetermined A) : IsIrreducible A :=
  hA.isIrreducible SubsetSelection.isIrreducible_kf

/-- Every $\mathrm{WD}_\omega$-set (`SubsetSelection.kfOmega.IsHDetermined`) is topologically
irreducible. -/
theorem isHDetermined_kfOmega_implies_isIrreducible {X : Type u} [TopologicalSpace X] {A : Set X}
    (hA : SubsetSelection.kfOmega.IsHDetermined A) : IsIrreducible A :=
  hA.isIrreducible SubsetSelection.isIrreducible_kfOmega

/-- Every tapered subset of a topological space is topologically irreducible. -/
theorem IsTapered.isIrreducible {X : Type u} [TopologicalSpace X] {A : Set X} (hA : IsTapered A) :
    IsIrreducible A :=
  (IsTapered.isHDetermined_kf hA).isIrreducible SubsetSelection.isIrreducible_kf

/-- In any second-countable $T_0$ space, $\mathrm{WD}_\omega$-sets coincide with irreducible
sets. -/
theorem isHDetermined_kfOmega_iff_isIrreducible {X : Type u} [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] {A : Set X} :
    SubsetSelection.kfOmega.IsHDetermined A ↔ IsIrreducible A :=
  ⟨isHDetermined_kfOmega_implies_isIrreducible,
    fun hA ↦ SubsetSelection.IsHDetermined.of_mem_sets
      (isKFOmegaSet_of_isIrreducible_of_secondCountableTopology hA)⟩

/-- In any second-countable $T_0$ space, $\mathrm{WD}$-sets coincide with irreducible sets. -/
theorem isHDetermined_kf_iff_isIrreducible {X : Type u} [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] {A : Set X} :
    SubsetSelection.kf.IsHDetermined A ↔ IsIrreducible A :=
  ⟨isHDetermined_kf_implies_isIrreducible,
    fun hA ↦ isHDetermined_kfOmega_implies_isHDetermined_kf
      (isHDetermined_kfOmega_iff_isIrreducible.mpr hA)⟩

/-- In any second-countable $T_0$ space, $\mathrm{WD}_\omega$-sets coincide with
$\mathrm{WD}$-sets. -/
theorem isHDetermined_kfOmega_iff_isHDetermined_kf_of_secondCountable {X : Type u}
    [TopologicalSpace X] [T0Space X] [SecondCountableTopology X] {A : Set X} :
    SubsetSelection.kfOmega.IsHDetermined A ↔ SubsetSelection.kf.IsHDetermined A :=
  isHDetermined_kfOmega_iff_isIrreducible.trans isHDetermined_kf_iff_isIrreducible.symm

/-- The countable ordinals $[0, \omega_1)$ (realized in `Type` as
`(Ordinal.omega (1 : Ordinal.{0})).ToType`) equipped with the Scott topology. -/
abbrev OmegaOneScottSpace : Type :=
  Topology.WithScott (Ordinal.omega (1 : Ordinal.{0})).ToType

private lemma eq_Ici_of_nonempty_stableUnderGeneralization_omegaOneScott
    {K : Set OmegaOneScottSpace} (hne : K.Nonempty) (hsat : StableUnderGeneralization K) :
    ∃ a : (Ordinal.omega (1 : Ordinal.{0})).ToType,
      K = Set.Ici (Topology.WithScott.toScott a) := by
  let S : Set (Ordinal.omega (1 : Ordinal.{0})).ToType := Topology.WithScott.ofScott '' K
  have hSne : S.Nonempty := hne.image _
  let a := wellFounded_lt.min S hSne
  have haS : a ∈ S := wellFounded_lt.min_mem S hSne
  obtain ⟨x₀, hx₀K, hx₀a⟩ := haS
  have hx₀ : x₀ = Topology.WithScott.toScott a :=
    congrArg Topology.WithScott.toScott hx₀a
  refine ⟨a, Subset.antisymm ?_ ?_⟩
  · intro x hxK
    have hxS : Topology.WithScott.ofScott x ∈ S := ⟨x, hxK, rfl⟩
    exact not_lt.mp (wellFounded_lt.not_lt_min S hxS)
  · intro x hax
    have hsp : x ⤳ Topology.WithScott.toScott a := by
      rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
      exact hax
    exact hsat hsp (hx₀ ▸ hx₀K)

/-- `OmegaOneScottSpace` ($[0, \omega_1)$ with the Scott topology) is $\omega$-well-filtered,
because every countable supremum of countable ordinals is strictly below $\omega_1$. -/
theorem isOmegaWellFilteredSpace_omegaOneScottSpace :
    IsOmegaWellFilteredSpace OmegaOneScottSpace := by
  rw [isOmegaWellFilteredSpace_iff_antitone]
  intro K hKant hKsat U hU hsub
  by_cases hempty : ∃ n : ℕ, K n = ∅
  · obtain ⟨n, hn⟩ := hempty
    exact ⟨n, hn ▸ empty_subset U⟩
  · push Not at hempty
    choose a ha using fun n : ℕ ↦
      eq_Ici_of_nonempty_stableUnderGeneralization_omegaOneScott
        (hempty n) (hKsat n).stableUnderGeneralization
    have ha_mono : Monotone a := fun m n hmn ↦ by
      have hsub_mn : Set.Ici (Topology.WithScott.toScott (a n)) ⊆
          Set.Ici (Topology.WithScott.toScott (a m)) := ha m ▸ ha n ▸ hKant hmn
      exact hsub_mn (mem_Ici.mpr le_rfl)
    have hord_lt : ∀ n : ℕ, ((a n).toOrd : Ordinal.{0}) < Ordinal.omega 1 :=
      fun n ↦ (a n).toOrd.2
    have hsup_lt : (⨆ n : ℕ, ((a n).toOrd : Ordinal.{0})) < Ordinal.omega 1 :=
      Ordinal.iSup_lt_omega_one hord_lt
    let s : (Ordinal.omega (1 : Ordinal.{0})).ToType :=
      Ordinal.ToType.mk ⟨⨆ n : ℕ, ((a n).toOrd : Ordinal.{0}), hsup_lt⟩
    have hs_bdd : BddAbove (Set.range fun n : ℕ ↦ ((a n).toOrd : Ordinal.{0})) :=
      ⟨Ordinal.omega 1, by rintro _ ⟨n, rfl⟩; exact (hord_lt n).le⟩
    have hs_lub : IsLUB (Set.range fun n : ℕ ↦ Topology.WithScott.toScott (a n))
        (Topology.WithScott.toScott s) := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        change a n ≤ s
        rw [← Ordinal.ToType.mk.symm.le_iff_le, ← Subtype.coe_le_coe]
        simpa [s] using le_ciSup hs_bdd n
      · intro b hb
        change s ≤ Topology.WithScott.ofScott b
        rw [← Ordinal.ToType.mk.symm.le_iff_le]
        have hs_val : ((Ordinal.ToType.mk.symm s : Set.Iio (Ordinal.omega 1)) : Ordinal.{0}) =
            ⨆ m : ℕ, ((a m).toOrd : Ordinal.{0}) := by
          simp [s]
        change (Ordinal.ToType.mk.symm s : Set.Iio (Ordinal.omega 1)) ≤
          Ordinal.ToType.mk.symm (Topology.WithScott.ofScott b)
        rw [← Subtype.coe_le_coe, hs_val]
        refine ciSup_le fun n ↦ ?_
        have han_le : a n ≤ Topology.WithScott.ofScott b := hb ⟨n, rfl⟩
        exact Ordinal.ToType.mk.symm.le_iff_le.mpr han_le
    have hs_mem_inter : Topology.WithScott.toScott s ∈ ⋂ n : ℕ, K n := by
      rw [mem_iInter]
      intro n
      rw [ha n]
      exact hs_lub.1 ⟨n, rfl⟩
    have hs_U : Topology.WithScott.toScott s ∈ U := hsub hs_mem_inter
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ),
      dirSupInaccOn_univ] at hU
    have hdir : DirectedOn (· ≤ ·)
        (Set.range fun n : ℕ ↦ Topology.WithScott.toScott (a n)) := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨Topology.WithScott.toScott (a (max i j)), ⟨max i j, rfl⟩,
        ha_mono (le_max_left i j), ha_mono (le_max_right i j)⟩
    have hne_range : (Set.range fun n : ℕ ↦ Topology.WithScott.toScott (a n)).Nonempty :=
      ⟨Topology.WithScott.toScott (a 0), 0, rfl⟩
    obtain ⟨_, ⟨n, rfl⟩, hanU⟩ := hU.2 hne_range hdir hs_lub hs_U
    exact ⟨n, ha n ▸ hU.1.Ici_subset hanU⟩

/-- In `OmegaOneScottSpace`, `Set.univ` is a directed subset in the specialization order. -/
theorem isDirectedSet_univ_omegaOneScottSpace :
    IsDirectedSet (Set.univ : Set OmegaOneScottSpace) := by
  let zeroPt : OmegaOneScottSpace :=
    Topology.WithScott.toScott (Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩)
  refine ⟨⟨zeroPt, mem_univ _⟩, fun x _ y _ ↦ ?_⟩
  let ox : (Ordinal.omega (1 : Ordinal.{0})).ToType := Topology.WithScott.ofScott x
  let oy : (Ordinal.omega (1 : Ordinal.{0})).ToType := Topology.WithScott.ofScott y
  let z : OmegaOneScottSpace := Topology.WithScott.toScott (max ox oy)
  have hzx : z ⤳ x := by
    rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
    exact le_max_left ox oy
  have hzy : z ⤳ y := by
    rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]
    exact le_max_right ox oy
  exact ⟨z, mem_univ _, hzx, hzy⟩

/-- In `OmegaOneScottSpace`, `Set.univ` is tapered. -/
theorem isTapered_univ_omegaOneScottSpace :
    IsTapered (Set.univ : Set OmegaOneScottSpace) :=
  isTapered_iff_isHDetermined_directed.mpr
    (SubsetSelection.IsHDetermined.of_mem_sets isDirectedSet_univ_omegaOneScottSpace)

/-- In `OmegaOneScottSpace`, `Set.univ` is a $\mathrm{WD}$-set
(`SubsetSelection.kf.IsHDetermined`). -/
theorem isHDetermined_kf_univ_omegaOneScottSpace :
    SubsetSelection.kf.IsHDetermined (Set.univ : Set OmegaOneScottSpace) :=
  IsTapered.isHDetermined_kf isTapered_univ_omegaOneScottSpace

/-- In `OmegaOneScottSpace`, `Set.univ` is *not* a $\mathrm{WD}_\omega$-set
(`SubsetSelection.kfOmega.IsHDetermined`), because `OmegaOneScottSpace` is itself
$\omega$-well-filtered and has no top element. -/
theorem not_isHDetermined_kfOmega_univ_omegaOneScottSpace :
    ¬ SubsetSelection.kfOmega.IsHDetermined (Set.univ : Set OmegaOneScottSpace) := by
  intro hdet
  have hOWF : SubsetSelection.kfOmega.IsHSober OmegaOneScottSpace :=
    SubsetSelection.isHSober_kfOmega_iff_isOmegaWellFilteredSpace.mpr
      isOmegaWellFilteredSpace_omegaOneScottSpace
  obtain ⟨y, hy⟩ := hdet OmegaOneScottSpace hOWF id continuous_id
  have hy_eq : closure ({y} : Set OmegaOneScottSpace) = Set.univ := by
    simpa [image_id, closure_univ] using hy.def
  rw [Topology.IsScott.closure_singleton] at hy_eq
  let yOrd : Ordinal.{0} := ((Topology.WithScott.ofScott y).toOrd : Ordinal.{0})
  have hy_lt : yOrd < Ordinal.omega 1 := (Topology.WithScott.ofScott y).toOrd.2
  have hlim : Order.IsSuccLimit (Ordinal.omega (1 : Ordinal.{0})) := by
    rw [← Cardinal.ord_aleph 1]
    exact Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)
  have hsucc_lt : Order.succ yOrd < Ordinal.omega 1 := hlim.succ_lt hy_lt
  let z : OmegaOneScottSpace :=
    Topology.WithScott.toScott (Ordinal.ToType.mk ⟨Order.succ yOrd, hsucc_lt⟩)
  have hz_le : z ≤ y := by
    have hz_mem : z ∈ Set.Iic y := hy_eq.symm ▸ mem_univ z
    exact hz_mem
  have hord_le : Order.succ yOrd ≤ yOrd := by
    have hmk_le : Ordinal.ToType.mk ⟨Order.succ yOrd, hsucc_lt⟩ ≤
        Topology.WithScott.ofScott y := hz_le
    have hsub_le := Ordinal.ToType.mk.symm.le_iff_le.mpr hmk_le
    have hcoe_le : ((⟨Order.succ yOrd, hsucc_lt⟩ : Set.Iio (Ordinal.omega 1)) : Ordinal.{0}) ≤
        ((Ordinal.ToType.mk.symm (Topology.WithScott.ofScott y) :
          Set.Iio (Ordinal.omega 1)) : Ordinal.{0}) := by
      simpa using Subtype.coe_le_coe.mpr hsub_le
    exact hcoe_le
  exact (Order.lt_succ_of_not_isMax (not_isMax_of_lt hy_lt)).not_ge hord_le

/-- Separating witness showing that $\mathrm{WD}$-sets (and even tapered closed sets) need not be
$\mathrm{WD}_\omega$-sets: in `OmegaOneScottSpace`, `Set.univ` is closed, tapered, and a
$\mathrm{WD}$-set, yet is not a $\mathrm{WD}_\omega$-set. -/
theorem remark_2_3_wd_not_wdOmega_counterexample :
    ∃ (X : Type) (tX : TopologicalSpace X) (_ : @T0Space X tX) (A : Set X),
      @IsClosed X tX A ∧ @IsTapered X tX A ∧
        @SubsetSelection.IsHDetermined.{0} X tX SubsetSelection.kf A ∧
        ¬ @SubsetSelection.IsHDetermined.{0} X tX SubsetSelection.kfOmega A :=
  ⟨OmegaOneScottSpace, inferInstance, inferInstance, Set.univ, isClosed_univ,
    isTapered_univ_omegaOneScottSpace, isHDetermined_kf_univ_omegaOneScottSpace,
    not_isHDetermined_kfOmega_univ_omegaOneScottSpace⟩

/-- In `SOne` (`CofiniteTopology ℕ`), `Set.univ` is not tapered (since `SOne` is a $T_0$ $d$-space
whose specialization order is discrete). -/
theorem not_isTapered_univ_cofinite_nat : ¬ IsTapered (Set.univ : Set SOne) := by
  intro htap
  have : IsDSpace (CofiniteTopology ℕ) := isDSpace_cofinite_nat
  obtain ⟨x, hx⟩ := htap (CofiniteTopology ℕ) id continuous_id
  have h0 : x ⤳ CofiniteTopology.of 0 :=
    hx.1 ⟨CofiniteTopology.of 0, ⟨CofiniteTopology.of 0, mem_univ _, rfl⟩, rfl⟩
  have h1 : x ⤳ CofiniteTopology.of 1 :=
    hx.1 ⟨CofiniteTopology.of 1, ⟨CofiniteTopology.of 1, mem_univ _, rfl⟩, rfl⟩
  exact Nat.zero_ne_one (CofiniteTopology.of.injective (h0.eq.symm.trans h1.eq))

/-- Separating witness showing that even in a second-countable $T_0$ space, irreducible (hence
$\mathrm{WD}_\omega$ and $\mathrm{WD}$) closed subsets need not be tapered: in `SOne`, `Set.univ`
is closed, irreducible, $\mathrm{WD}_\omega$, and $\mathrm{WD}$, yet is not tapered. -/
theorem remark_2_3_secondCountable_irreducible_not_tapered_counterexample :
    ∃ (X : Type) (tX : TopologicalSpace X) (_ : @T0Space X tX)
      (_ : @SecondCountableTopology X tX) (A : Set X),
      @IsClosed X tX A ∧ @IsIrreducible X tX A ∧
        @SubsetSelection.IsHDetermined.{0} X tX SubsetSelection.kfOmega A ∧
        @SubsetSelection.IsHDetermined.{0} X tX SubsetSelection.kf A ∧
        ¬ @IsTapered X tX A :=
  ⟨SOne, inferInstance, inferInstance, secondCountableTopology_sOne, Set.univ, isClosed_univ,
    isIrreducible_cofinite_nat,
    isHDetermined_kfOmega_iff_isIrreducible.mpr isIrreducible_cofinite_nat,
    isHDetermined_kf_iff_isIrreducible.mpr isIrreducible_cofinite_nat,
    not_isTapered_univ_cofinite_nat⟩

end HierarchyAndCounterexamples

end Papers.arxiv_2409_01551
