module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Moeckel, "Partially rigid motions
   in the n-body problem", arXiv:2407.17812 (v1), https://arxiv.org/abs/2407.17812. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.Homothetic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Definitions for Partially Rigid Motions in the $n$-Body Problem

Core definitions, open conjecture, celestial rigidity problem, and symmetry lemmas for partially
rigid and hinged motions in the Newtonian $n$-body problem, built directly on
`Dynamics.IsNewtonianSolutionOn` and `Dynamics.IsCollisionFree` from
`PaperLib.Dynamics.NBody.Homothetic`.

## Main declarations

- `Papers.arxiv_2407_17812.HasConstantDistanceOn`: constancy of a pairwise distance
  $\|q_i(t) - q_j(t)\|$ along a subset $I \subseteq \mathbb{R}$.
- `Papers.arxiv_2407_17812.IsRelativeEquilibriumDistOn`: mutual-distance relative equilibrium
  (all pairwise distances remain constant on $I$).
- `Papers.arxiv_2407_17812.IsHingedOn`,
  `Papers.arxiv_2407_17812.IsHingedSolutionOn`: hinged motions and hinged Newtonian solutions
  (all but one mutual distance constant, and the remaining distance non-constant).
- `Papers.arxiv_2407_17812.IsPartiallyRigidOn`,
  `Papers.arxiv_2407_17812.IsPartiallyRigidSolutionOn`: partially rigid motions and solutions
  (at least one, but not all, mutual distance constant).
- `Papers.arxiv_2407_17812.PartiallyRigidThreeBodyConjectureIn`,
  `Papers.arxiv_2407_17812.PartiallyRigidThreeBodyConjecture`: Moeckel's open conjecture that no
  partially rigid three-body solutions exist with positive masses.
- `Papers.arxiv_2407_17812.pairFinset`, `Papers.arxiv_2407_17812.FixesKDistancesForceRelEq`,
  `Papers.arxiv_2407_17812.celestialRigidityNumber`: the celestial rigidity number $\rho(n, d)$.
- Permutation, linear-isometry, and spatio-temporal-mass scaling invariance lemmas for
  `Dynamics.IsNewtonianSolutionOn`, `HasConstantDistanceOn`, `IsRelativeEquilibriumDistOn`, and
  `IsHingedOn`.

## Source correspondence

From `Unhinged8.tex` (`arXiv:2407.17812v1`):
- Abstract (`Unhinged8.tex:227`) & Main Theorem (`Unhinged8.tex:245-247`):
  `IsRelativeEquilibriumDistOn`.
- Definition 1 (`Unhinged8.tex:240-242`): `IsHingedOn`, `IsHingedSolutionOn`,
  `isHingedOn_threeBody_iff`.
- Definition 2 (`Unhinged8.tex:267-269`): `IsPartiallyRigidOn`, `IsPartiallyRigidSolutionOn`.
- Conjecture (`Unhinged8.tex:270-272`): `PartiallyRigidThreeBodyConjectureIn`,
  `PartiallyRigidThreeBodyConjecture`, `fixesKDistancesForceRelEq_one_of_conjecture`,
  `celestialRigidityNumber_three_le_one_of_conjecture`.
- Problem (`Unhinged8.tex:279-281`): `FixesKDistancesForceRelEq`, `celestialRigidityNumber`.
- Scaling normalization (`Unhinged8.tex:439`): `isNewtonianSolutionOn_rescale`.
-/

public section

namespace Papers.arxiv_2407_17812

open Dynamics

/-! ### Constant mutual distances, relative equilibria, hinged, and partially rigid motions -/

section MotionPredicates

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

/-- A curve of configurations $q : \mathbb{R} \to \mathrm{Fin}\, n \to E$ has constant mutual
distance between bodies $i$ and $j$ on $I \subseteq \mathbb{R}$ if $\|q_i(s) - q_j(s)\| =
\|q_i(t) - q_j(t)\|$ for all $s, t \in I$. -/
def HasConstantDistanceOn (q : ℝ → Fin n → E) (I : Set ℝ) (i j : Fin n) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, ‖q s i - q s j‖ = ‖q t i - q t j‖

lemma hasConstantDistanceOn_def (q : ℝ → Fin n → E) (I : Set ℝ) (i j : Fin n) :
    HasConstantDistanceOn q I i j =
      (∀ s ∈ I, ∀ t ∈ I, ‖q s i - q s j‖ = ‖q t i - q t j‖) := by rfl

@[simp, grind =]
lemma hasConstantDistanceOn_iff {q : ℝ → Fin n → E} {I : Set ℝ} {i j : Fin n} :
    HasConstantDistanceOn q I i j ↔
      ∀ s ∈ I, ∀ t ∈ I, ‖q s i - q s j‖ = ‖q t i - q t j‖ := by rfl

lemma hasConstantDistanceOn_self (q : ℝ → Fin n → E) (I : Set ℝ) (i : Fin n) :
    HasConstantDistanceOn q I i i := by
  intro s _ t _; simp

lemma hasConstantDistanceOn_comm {q : ℝ → Fin n → E} {I : Set ℝ} {i j : Fin n} :
    HasConstantDistanceOn q I i j ↔ HasConstantDistanceOn q I j i := by
  simp only [hasConstantDistanceOn_iff, norm_sub_rev]

lemma HasConstantDistanceOn.symm {q : ℝ → Fin n → E} {I : Set ℝ} {i j : Fin n}
    (h : HasConstantDistanceOn q I i j) : HasConstantDistanceOn q I j i :=
  hasConstantDistanceOn_comm.mp h

/-- Equivalence between `HasConstantDistanceOn` and existence of a constant value when $I$ is
nonempty. -/
lemma hasConstantDistanceOn_iff_exists {q : ℝ → Fin n → E} {I : Set ℝ} (hI : I.Nonempty)
    {i j : Fin n} :
    HasConstantDistanceOn q I i j ↔ ∃ r : ℝ, ∀ t ∈ I, ‖q t i - q t j‖ = r := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ s hs t ht ↦ (hr s hs).trans (hr t ht).symm⟩
  obtain ⟨t₀, ht₀⟩ := hI
  exact ⟨‖q t₀ i - q t₀ j‖, fun t ht ↦ h t ht t₀ ht₀⟩

/-- A curve of configurations $q$ is a **relative equilibrium** (rigid mutual-distance motion) on
$I$ if every pairwise distance $\|q_i(t) - q_j(t)\|$ remains constant on $I$. -/
def IsRelativeEquilibriumDistOn (q : ℝ → Fin n → E) (I : Set ℝ) : Prop :=
  ∀ i j : Fin n, HasConstantDistanceOn q I i j

lemma isRelativeEquilibriumDistOn_def (q : ℝ → Fin n → E) (I : Set ℝ) :
    IsRelativeEquilibriumDistOn q I = ∀ i j : Fin n, HasConstantDistanceOn q I i j := by rfl

@[simp, grind =]
lemma isRelativeEquilibriumDistOn_iff {q : ℝ → Fin n → E} {I : Set ℝ} :
    IsRelativeEquilibriumDistOn q I ↔ ∀ i j : Fin n, HasConstantDistanceOn q I i j := by rfl

/-- A curve of configurations $q$ is **hinged** on $I$ if there is a pair of distinct bodies
$(i_0, j_0)$ whose mutual distance is not constant on $I$, while every other unordered pair of
bodies has constant mutual distance on $I$. -/
def IsHingedOn (q : ℝ → Fin n → E) (I : Set ℝ) : Prop :=
  ∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧ ¬ HasConstantDistanceOn q I i₀ j₀ ∧
    ∀ i j : Fin n, ¬ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) →
      HasConstantDistanceOn q I i j

lemma isHingedOn_def (q : ℝ → Fin n → E) (I : Set ℝ) :
    IsHingedOn q I =
      (∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧ ¬ HasConstantDistanceOn q I i₀ j₀ ∧
        ∀ i j : Fin n, ¬ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) →
          HasConstantDistanceOn q I i j) := by rfl

@[simp, grind =]
lemma isHingedOn_iff {q : ℝ → Fin n → E} {I : Set ℝ} :
    IsHingedOn q I ↔
      ∃ i₀ j₀ : Fin n, i₀ ≠ j₀ ∧ ¬ HasConstantDistanceOn q I i₀ j₀ ∧
        ∀ i j : Fin n, ¬ ((i = i₀ ∧ j = j₀) ∨ (i = j₀ ∧ j = i₀)) →
          HasConstantDistanceOn q I i j := by rfl

/-- For three bodies, a motion is hinged if and only if exactly two of the three mutual distances
$(0, 1)$, $(0, 2)$, $(1, 2)$ remain constant and the third does not. -/
theorem isHingedOn_threeBody_iff {q : ℝ → Fin 3 → E} {I : Set ℝ} :
    IsHingedOn q I ↔
      (HasConstantDistanceOn q I 0 1 ∧ HasConstantDistanceOn q I 0 2 ∧
        ¬ HasConstantDistanceOn q I 1 2) ∨
      (HasConstantDistanceOn q I 0 1 ∧ HasConstantDistanceOn q I 1 2 ∧
        ¬ HasConstantDistanceOn q I 0 2) ∨
      (HasConstantDistanceOn q I 0 2 ∧ HasConstantDistanceOn q I 1 2 ∧
        ¬ HasConstantDistanceOn q I 0 1) := by
  constructor
  · rintro ⟨i₀, j₀, hne, hnot, hrest⟩
    fin_cases i₀ <;> fin_cases j₀
    · contradiction
    · exact Or.inr (Or.inr ⟨hrest 0 2 (by decide), hrest 1 2 (by decide), hnot⟩)
    · exact Or.inr (Or.inl ⟨hrest 0 1 (by decide), hrest 1 2 (by decide), hnot⟩)
    · exact Or.inr (Or.inr ⟨hrest 0 2 (by decide), hrest 1 2 (by decide),
        fun h ↦ hnot h.symm⟩)
    · contradiction
    · exact Or.inl ⟨hrest 0 1 (by decide), hrest 0 2 (by decide), hnot⟩
    · exact Or.inr (Or.inl ⟨hrest 0 1 (by decide), hrest 1 2 (by decide),
        fun h ↦ hnot h.symm⟩)
    · exact Or.inl ⟨hrest 0 1 (by decide), hrest 0 2 (by decide), fun h ↦ hnot h.symm⟩
    · contradiction
  · rintro (⟨h01, h02, h12⟩ | ⟨h01, h12, h02⟩ | ⟨h02, h12, h01⟩)
    · refine ⟨1, 2, by decide, h12, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd (by decide : ( _ = (1 : Fin 3) ∧ _ = (2 : Fin 3)) ∨
            (_ = (2 : Fin 3) ∧ _ = (1 : Fin 3))) hij
        | exact hasConstantDistanceOn_self _ _ _
        | exact h01 | exact h01.symm | exact h02 | exact h02.symm
    · refine ⟨0, 2, by decide, h02, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd (by decide : (_ = (0 : Fin 3) ∧ _ = (2 : Fin 3)) ∨
            (_ = (2 : Fin 3) ∧ _ = (0 : Fin 3))) hij
        | exact hasConstantDistanceOn_self _ _ _
        | exact h01 | exact h01.symm | exact h12 | exact h12.symm
    · refine ⟨0, 1, by decide, h01, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd (by decide : (_ = (0 : Fin 3) ∧ _ = (1 : Fin 3)) ∨
            (_ = (1 : Fin 3) ∧ _ = (0 : Fin 3))) hij
        | exact hasConstantDistanceOn_self _ _ _
        | exact h02 | exact h02.symm | exact h12 | exact h12.symm

/-- A Newtonian $n$-body solution on $I$ is **hinged** if it satisfies `IsNewtonianSolutionOn`
and `IsHingedOn`. -/
def IsHingedSolutionOn [NormedSpace ℝ E] (m : Fin n → ℝ) (q : ℝ → Fin n → E) (I : Set ℝ) :
    Prop :=
  IsNewtonianSolutionOn m q I ∧ IsHingedOn q I

lemma isHingedSolutionOn_def [NormedSpace ℝ E] (m : Fin n → ℝ) (q : ℝ → Fin n → E) (I : Set ℝ) :
    IsHingedSolutionOn m q I = (IsNewtonianSolutionOn m q I ∧ IsHingedOn q I) := by rfl

@[simp, grind =]
lemma isHingedSolutionOn_iff [NormedSpace ℝ E] {m : Fin n → ℝ} {q : ℝ → Fin n → E}
    {I : Set ℝ} :
    IsHingedSolutionOn m q I ↔ IsNewtonianSolutionOn m q I ∧ IsHingedOn q I := by rfl

/-- A curve of configurations $q$ is **partially rigid** on $I$ if at least one mutual distance
between distinct bodies remains constant on $I$, while not all mutual distances remain constant on
$I$. -/
def IsPartiallyRigidOn (q : ℝ → Fin n → E) (I : Set ℝ) : Prop :=
  (∃ i j : Fin n, i ≠ j ∧ HasConstantDistanceOn q I i j) ∧
    ¬ IsRelativeEquilibriumDistOn q I

lemma isPartiallyRigidOn_def (q : ℝ → Fin n → E) (I : Set ℝ) :
    IsPartiallyRigidOn q I =
      ((∃ i j : Fin n, i ≠ j ∧ HasConstantDistanceOn q I i j) ∧
        ¬ IsRelativeEquilibriumDistOn q I) := by rfl

@[simp, grind =]
lemma isPartiallyRigidOn_iff {q : ℝ → Fin n → E} {I : Set ℝ} :
    IsPartiallyRigidOn q I ↔
      (∃ i j : Fin n, i ≠ j ∧ HasConstantDistanceOn q I i j) ∧
        ¬ IsRelativeEquilibriumDistOn q I := by rfl

/-- A Newtonian $n$-body solution on $I$ is **partially rigid** if it satisfies
`IsNewtonianSolutionOn` and `IsPartiallyRigidOn`. -/
def IsPartiallyRigidSolutionOn [NormedSpace ℝ E] (m : Fin n → ℝ) (q : ℝ → Fin n → E)
    (I : Set ℝ) : Prop :=
  IsNewtonianSolutionOn m q I ∧ IsPartiallyRigidOn q I

lemma isPartiallyRigidSolutionOn_def [NormedSpace ℝ E] (m : Fin n → ℝ) (q : ℝ → Fin n → E)
    (I : Set ℝ) :
    IsPartiallyRigidSolutionOn m q I =
      (IsNewtonianSolutionOn m q I ∧ IsPartiallyRigidOn q I) := by rfl

@[simp, grind =]
lemma isPartiallyRigidSolutionOn_iff [NormedSpace ℝ E] {m : Fin n → ℝ} {q : ℝ → Fin n → E}
    {I : Set ℝ} :
    IsPartiallyRigidSolutionOn m q I ↔
      IsNewtonianSolutionOn m q I ∧ IsPartiallyRigidOn q I := by rfl

/-- Every hinged motion with at least three bodies is partially rigid. -/
lemma IsHingedOn.isPartiallyRigidOn (hn : 3 ≤ n) {q : ℝ → Fin n → E} {I : Set ℝ}
    (hq : IsHingedOn q I) : IsPartiallyRigidOn q I := by
  obtain ⟨i₀, j₀, hne, hnot, hrest⟩ := hq
  refine ⟨?_, fun hrel ↦ hnot (hrel i₀ j₀)⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ i₀ ∧ k ≠ j₀ := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i₀, j₀} := fun x _ ↦ by
      by_cases hx : x = i₀
      · simp [hx]
      · simp [h x hx]
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have h2 : ({i₀, j₀} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    omega
  refine ⟨i₀, k, hk.1.symm, hrest i₀ k ?_⟩
  rintro (⟨_, rfl⟩ | ⟨_, rfl⟩)
  · exact hk.2 rfl
  · exact hk.1 rfl

end MotionPredicates

/-! ### Open conjecture and celestial rigidity number -/

section ConjectureAndRigidityNumber

/-- Moeckel's open conjecture in dimension $d$: there are no partially rigid solutions of the
three-body problem in $\mathbb{R}^d$ with strictly positive masses on any nonempty connected open
interval. -/
def PartiallyRigidThreeBodyConjectureIn (d : ℕ) : Prop :=
  ∀ (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin d)) (I : Set ℝ),
    I.Nonempty → IsOpen I → IsPreconnected I → (∀ i, 0 < m i) →
      ¬ IsPartiallyRigidSolutionOn m q I

lemma partiallyRigidThreeBodyConjectureIn_def (d : ℕ) :
    PartiallyRigidThreeBodyConjectureIn d =
      (∀ (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin d)) (I : Set ℝ),
        I.Nonempty → IsOpen I → IsPreconnected I → (∀ i, 0 < m i) →
          ¬ IsPartiallyRigidSolutionOn m q I) := by rfl

@[simp, grind =]
lemma partiallyRigidThreeBodyConjectureIn_iff {d : ℕ} :
    PartiallyRigidThreeBodyConjectureIn d ↔
      ∀ (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin d)) (I : Set ℝ),
        I.Nonempty → IsOpen I → IsPreconnected I → (∀ i, 0 < m i) →
          ¬ IsPartiallyRigidSolutionOn m q I := by rfl

/-- Moeckel's open conjecture across all ambient dimensions $d$: no positive-mass Newtonian
three-body solution in $\mathbb{R}^d$ is partially rigid. -/
def PartiallyRigidThreeBodyConjecture : Prop :=
  ∀ d : ℕ, PartiallyRigidThreeBodyConjectureIn d

lemma partiallyRigidThreeBodyConjecture_def :
    PartiallyRigidThreeBodyConjecture = ∀ d : ℕ, PartiallyRigidThreeBodyConjectureIn d := by rfl

@[simp, grind =]
lemma partiallyRigidThreeBodyConjecture_iff :
    PartiallyRigidThreeBodyConjecture ↔ ∀ d : ℕ, PartiallyRigidThreeBodyConjectureIn d := by rfl

lemma partiallyRigidThreeBodyConjectureIn_iff_relEq (d : ℕ) :
    PartiallyRigidThreeBodyConjectureIn d ↔
      ∀ (m : Fin 3 → ℝ) (q : ℝ → Fin 3 → EuclideanSpace ℝ (Fin d)) (I : Set ℝ),
        I.Nonempty → IsOpen I → IsPreconnected I → (∀ i, 0 < m i) →
          IsNewtonianSolutionOn m q I →
            (∃ i j : Fin 3, i ≠ j ∧ HasConstantDistanceOn q I i j) →
              IsRelativeEquilibriumDistOn q I := by
  constructor
  · intro h m q I hIne hIo hIc hm hsol hpair
    by_contra hrel
    exact h m q I hIne hIo hIc hm ⟨hsol, hpair, hrel⟩
  · intro h m q I hIne hIo hIc hm ⟨hsol, hpair, hrel⟩
    exact hrel (h m q I hIne hIo hIc hm hsol hpair)

/-- Canonical `Finset` of ordered pairs $(i, j)$ with $i < j$ indexing the $\binom{n}{2}$ mutual
distances of an $n$-body system. -/
def pairFinset (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

lemma pairFinset_def (n : ℕ) :
    pairFinset n = Finset.univ.filter fun p ↦ p.1 < p.2 := by rfl

lemma card_pairFinset (n : ℕ) : (pairFinset n).card = n.choose 2 := by
  rw [pairFinset_def]
  have h1 : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).card =
      ∑ j : Fin n, (Finset.univ.filter (fun i : Fin n ↦ i < j)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact hp
    · intro p q _ _ hpq
      exact Prod.ext (congrArg Sigma.snd hpq) (congrArg Sigma.fst hpq)
    · rintro ⟨j, i⟩ hij
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hij
      exact ⟨(i, j), by simp [hij], rfl⟩
  rw [h1]
  have hsum : ∀ m : ℕ, (∑ j : Fin m, (Finset.univ.filter (fun i : Fin m ↦ i < j)).card) =
      m.choose 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hcast : ∀ j : Fin m,
          (Finset.univ.filter (fun i : Fin (m + 1) ↦ i < j.castSucc)).card =
          (Finset.univ.filter (fun i : Fin m ↦ i < j)).card := by
        intro j
        refine Finset.card_bij (fun i hi ↦ ⟨i.1, lt_trans (by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi) j.isLt⟩)
          ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi
        · intro i₁ i₂ _ _ h
          exact Fin.ext (Fin.mk.inj h)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨i.castSucc, by simp [hi], by ext; rfl⟩
      have hlast :
          (Finset.univ.filter (fun i : Fin (m + 1) ↦ i < Fin.last m)).card = m := by
        have : Finset.univ.filter (fun i : Fin (m + 1) ↦ i < Fin.last m) =
            Finset.univ.image (Fin.castSucc : Fin m → Fin (m + 1)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi
            exact ⟨⟨i.1, hi⟩, by ext; rfl⟩
          · rintro ⟨j, rfl⟩
            exact j.isLt
        rw [this, Finset.card_image_of_injective _ (Fin.castSucc_injective (n := m)),
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl (fun j _ ↦ hcast j), ih, hlast, Nat.choose_succ_succ,
        Nat.choose_one_right, add_comm]
  exact hsum n

/-- Predicate asserting that fixing any $k$ mutual distances of a positive-mass Newtonian
$n$-body solution in $\mathbb{R}^d$ forces all mutual distances to remain constant. -/
def FixesKDistancesForceRelEq (n d k : ℕ) : Prop :=
  ∀ (m : Fin n → ℝ) (q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)) (I : Set ℝ),
    I.Nonempty → IsOpen I → IsPreconnected I → (∀ i, 0 < m i) →
      IsNewtonianSolutionOn m q I →
        (∃ S ⊆ pairFinset n, S.card = k ∧ ∀ p ∈ S, HasConstantDistanceOn q I p.1 p.2) →
          IsRelativeEquilibriumDistOn q I

lemma fixesKDistancesForceRelEq_def (n d k : ℕ) :
    FixesKDistancesForceRelEq n d k =
      (∀ (m : Fin n → ℝ) (q : ℝ → Fin n → EuclideanSpace ℝ (Fin d)) (I : Set ℝ),
        I.Nonempty → IsOpen I → IsPreconnected I → (∀ i, 0 < m i) →
          IsNewtonianSolutionOn m q I →
            (∃ S ⊆ pairFinset n, S.card = k ∧
              ∀ p ∈ S, HasConstantDistanceOn q I p.1 p.2) →
              IsRelativeEquilibriumDistOn q I) := by rfl

lemma fixesKDistancesForceRelEq_choose (n d : ℕ) :
    FixesKDistancesForceRelEq n d (n.choose 2) := by
  intro m q I _ _ _ _ _ ⟨S, hSsub, hScard, hSconst⟩ i j
  have hSeq : S = pairFinset n :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [card_pairFinset, hScard])
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hSconst (i, j) (hSeq ▸ by simp [pairFinset_def, hij])
  · exact hasConstantDistanceOn_self q I i
  · exact (hSconst (j, i) (hSeq ▸ by simp [pairFinset_def, hij])).symm

/-- The **celestial rigidity number** $\rho(n, d)$: the smallest number $k$ of mutual distances
whose constancy guarantees that a positive-mass $n$-body solution in $\mathbb{R}^d$ is a relative
equilibrium. -/
noncomputable def celestialRigidityNumber (n d : ℕ) : ℕ :=
  sInf { k : ℕ | k ≤ n.choose 2 ∧ FixesKDistancesForceRelEq n d k }

lemma celestialRigidityNumber_def (n d : ℕ) :
    celestialRigidityNumber n d =
      sInf { k : ℕ | k ≤ n.choose 2 ∧ FixesKDistancesForceRelEq n d k } := by rfl

/-- Any $k \le \binom{n}{2}$ such that fixing $k$ mutual distances forces a relative equilibrium
provides an upper bound $\rho(n, d) \le k$ for the celestial rigidity number. -/
theorem celestialRigidityNumber_le_of_fixes {n d k : ℕ} (hk : k ≤ n.choose 2)
    (hfix : FixesKDistancesForceRelEq n d k) :
    celestialRigidityNumber n d ≤ k :=
  Nat.sInf_le ⟨hk, hfix⟩

/-- Fixing $\rho(n, d)$ mutual distances forces every positive-mass Newtonian $n$-body solution in
$\mathbb{R}^d$ to have constant mutual distances. -/
theorem fixesKDistancesForceRelEq_celestialRigidityNumber (n d : ℕ) :
    FixesKDistancesForceRelEq n d (celestialRigidityNumber n d) := by
  have hne : { k : ℕ | k ≤ n.choose 2 ∧ FixesKDistancesForceRelEq n d k }.Nonempty :=
    ⟨n.choose 2, le_rfl, fixesKDistancesForceRelEq_choose n d⟩
  exact (Nat.sInf_mem hne).2

/-- Conditional corollary of Moeckel's conjecture: if `PartiallyRigidThreeBodyConjectureIn d`
holds, fixing a single mutual distance forces every positive-mass three-body solution in
$\mathbb{R}^d$ to be a relative equilibrium. -/
theorem fixesKDistancesForceRelEq_one_of_conjecture {d : ℕ}
    (h : PartiallyRigidThreeBodyConjectureIn d) :
    FixesKDistancesForceRelEq 3 d 1 := by
  intro m q I hIne hIo hIc hm hsol ⟨S, hSsub, hScard, hSconst⟩
  obtain ⟨⟨i, j⟩, hmem⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hij_lt : i < j := by
    have hp := hSsub hmem
    simp only [pairFinset_def, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp
  exact (partiallyRigidThreeBodyConjectureIn_iff_relEq d).mp h m q I hIne hIo hIc hm hsol
    ⟨i, j, ne_of_lt hij_lt, hSconst (i, j) hmem⟩

/-- Conditional corollary of Moeckel's conjecture: if `PartiallyRigidThreeBodyConjectureIn d`
holds, then $\rho(3, d) \le 1$. -/
theorem celestialRigidityNumber_three_le_one_of_conjecture {d : ℕ}
    (h : PartiallyRigidThreeBodyConjectureIn d) :
    celestialRigidityNumber 3 d ≤ 1 :=
  celestialRigidityNumber_le_of_fixes (by decide) (fixesKDistancesForceRelEq_one_of_conjecture h)

end ConjectureAndRigidityNumber

/-! ### Symmetry lemmas (permutations, linear isometries, and scaling) -/

section Symmetries

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

lemma hasConstantDistanceOn_comp_equiv (σ : Fin n ≃ Fin n) {q : ℝ → Fin n → E} {I : Set ℝ}
    {i j : Fin n} :
    HasConstantDistanceOn (fun t ↦ q t ∘ σ) I i j ↔ HasConstantDistanceOn q I (σ i) (σ j) := by
  simp [HasConstantDistanceOn]

lemma isRelativeEquilibriumDistOn_comp_equiv (σ : Fin n ≃ Fin n) {q : ℝ → Fin n → E}
    {I : Set ℝ} :
    IsRelativeEquilibriumDistOn (fun t ↦ q t ∘ σ) I ↔ IsRelativeEquilibriumDistOn q I := by
  simp only [isRelativeEquilibriumDistOn_iff, hasConstantDistanceOn_comp_equiv]
  exact σ.forall_congr fun _ ↦ σ.forall_congr fun _ ↦ Iff.rfl

lemma hasConstantDistanceOn_comp_linearIsometry [NormedSpace ℝ E] [NormedSpace ℝ F]
    (ι : F →ₗᵢ[ℝ] E) {q : ℝ → Fin n → F} {I : Set ℝ} {i j : Fin n} :
    HasConstantDistanceOn (fun t ↦ ι ∘ q t) I i j ↔ HasConstantDistanceOn q I i j := by
  simp only [hasConstantDistanceOn_iff, Function.comp_apply, ← map_sub, ι.norm_map]

lemma isRelativeEquilibriumDistOn_comp_linearIsometry [NormedSpace ℝ E] [NormedSpace ℝ F]
    (ι : F →ₗᵢ[ℝ] E) {q : ℝ → Fin n → F} {I : Set ℝ} :
    IsRelativeEquilibriumDistOn (fun t ↦ ι ∘ q t) I ↔ IsRelativeEquilibriumDistOn q I := by
  simp only [isRelativeEquilibriumDistOn_iff, hasConstantDistanceOn_comp_linearIsometry]

/-- Permutation invariance of `Dynamics.IsNewtonianSolutionOn`. -/
theorem isNewtonianSolutionOn_comp_equiv [NormedSpace ℝ E] (σ : Fin n ≃ Fin n)
    {m : Fin n → ℝ} {q : ℝ → Fin n → E} {I : Set ℝ} :
    IsNewtonianSolutionOn (m ∘ σ) (fun t ↦ q t ∘ σ) I ↔ IsNewtonianSolutionOn m q I := by
  simp only [isNewtonianSolutionOn_iff, isCollisionFree_comp_equiv_iff]
  refine forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ ?_
  refine σ.forall_congr fun k ↦ ?_
  simp only [Function.comp_apply, newtonianGrad_comp_equiv]

/-- Isometry invariance of `Dynamics.IsNewtonianSolutionOn` on an open set `I` under linear
isometries. -/
theorem isNewtonianSolutionOn_comp_linearIsometry [NormedSpace ℝ E] [NormedSpace ℝ F]
    (ι : F →ₗᵢ[ℝ] E) {m : Fin n → ℝ} {q : ℝ → Fin n → F} {I : Set ℝ} (hopen : IsOpen I)
    (hsol : IsNewtonianSolutionOn m q I) :
    IsNewtonianSolutionOn m (fun t ↦ ι ∘ q t) I := by
  rw [isNewtonianSolutionOn_iff]
  intro t ht
  refine ⟨(isCollisionFree_comp_linearIsometry_iff ι).mpr (hsol.isCollisionFree ht), fun k ↦ ?_⟩
  have h1 := hsol.differentiableAt ht k
  have h2 := hsol.hasDerivAt_deriv ht k
  have hdiff : DifferentiableAt ℝ (fun s ↦ ι (q s k)) t :=
    (HasFDerivAt.comp_hasDerivAt t ι.toContinuousLinearMap.hasFDerivAt
      h1.hasDerivAt).differentiableAt
  refine ⟨hdiff, ?_⟩
  have h2' : HasDerivAt (fun s ↦ ι (deriv (fun u ↦ q u k) s))
      (ι (newtonianGrad m (q t) k)) t :=
    HasFDerivAt.comp_hasDerivAt t ι.toContinuousLinearMap.hasFDerivAt h2
  have hev : (fun s ↦ deriv (fun u ↦ ι (q u k)) s) =ᶠ[nhds t]
      (fun s ↦ ι (deriv (fun u ↦ q u k) s)) := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    have hds := hsol.differentiableAt hs k
    exact (HasFDerivAt.comp_hasDerivAt s ι.toContinuousLinearMap.hasFDerivAt
      hds.hasDerivAt).deriv
  rw [show newtonianGrad m (ι ∘ q t) k = ι (newtonianGrad m (q t) k) from by
    rw [newtonianGrad_comp_linearIsometry, Function.comp_apply]]
  exact h2'.congr_of_eventuallyEq hev

/-- Spatio-temporal-mass scaling invariance of `Dynamics.IsNewtonianSolutionOn`: if $q$ solves
Newton's equations on an open set $I$ for masses $m$, and $\alpha > 0$, $\beta \in \mathbb{R}$,
$\mu = \alpha^3 \beta^2$, then $s \mapsto \alpha \cdot q(\beta s)$ solves Newton's equations on
$\{s \mid \beta s \in I\}$ for masses $\mu \cdot m$. -/
theorem isNewtonianSolutionOn_rescale [NormedSpace ℝ E] {m : Fin n → ℝ}
    {q : ℝ → Fin n → E} {I : Set ℝ} (hopen : IsOpen I)
    {α β μ : ℝ} (hα : 0 < α) (hμ : μ = α ^ 3 * β ^ 2)
    (hsol : IsNewtonianSolutionOn m q I) :
    IsNewtonianSolutionOn (μ • m) (fun s ↦ α • q (β * s)) ((fun s ↦ β * s) ⁻¹' I) := by
  rw [isNewtonianSolutionOn_iff]
  intro s hs
  have hmem : β * s ∈ I := hs
  have hcf : IsCollisionFree (α • q (β * s)) := (hsol.isCollisionFree hmem).smul hα.ne'
  refine ⟨hcf, fun k ↦ ?_⟩
  have hd_inner : ∀ u, β * u ∈ I →
      HasDerivAt (fun w ↦ α • q (β * w) k) ((α * β) • deriv (fun w ↦ q w k) (β * u)) u := by
    intro u hu
    have hlin : HasDerivAt (fun w : ℝ ↦ β * w) β u := by
      simpa using (hasDerivAt_id u).const_mul β
    have hcomp : HasDerivAt (fun w ↦ q (β * w) k) (β • deriv (fun w ↦ q w k) (β * u)) u :=
      HasDerivAt.scomp u (hsol.differentiableAt hu k).hasDerivAt hlin
    simpa only [Pi.smul_def, smul_smul, mul_comm] using hcomp.const_smul α
  refine ⟨(hd_inner s hmem).differentiableAt, ?_⟩
  have hlin_s : HasDerivAt (fun w : ℝ ↦ β * w) β s := by
    simpa using (hasDerivAt_id s).const_mul β
  have h2_comp : HasDerivAt (fun w ↦ (α * β) • deriv (fun u ↦ q u k) (β * w))
      ((α * β ^ 2) • newtonianGrad m (q (β * s)) k) s := by
    have hc : HasDerivAt (fun w ↦ deriv (fun u ↦ q u k) (β * w))
        (β • newtonianGrad m (q (β * s)) k) s :=
      HasDerivAt.scomp s (hsol.hasDerivAt_deriv hmem k) hlin_s
    simpa only [Pi.smul_def, smul_smul, sq, mul_assoc] using hc.const_smul (α * β)
  have hev : (fun w ↦ deriv (fun u ↦ α • q (β * u) k) w) =ᶠ[nhds s]
      (fun w ↦ (α * β) • deriv (fun u ↦ q u k) (β * w)) := by
    have hopen_pre : IsOpen ((fun w : ℝ ↦ β * w) ⁻¹' I) :=
      hopen.preimage (continuous_const.mul continuous_id)
    filter_upwards [hopen_pre.mem_nhds hs] with w hw
    exact (hd_inner w hw).deriv
  have hgrad : newtonianGrad (μ • m) (α • q (β * s)) k =
      (α * β ^ 2) • newtonianGrad m (q (β * s)) k := by
    rw [newtonianGrad_smul_mass, newtonianGrad_smul_ne_zero hα.ne', Pi.smul_apply, Pi.smul_apply,
      abs_of_pos hα, smul_smul, hμ]
    congr 1
    have hα3 : α ^ 3 ≠ 0 := pow_ne_zero 3 hα.ne'
    field_simp
  rw [hgrad]
  exact h2_comp.congr_of_eventuallyEq hev

lemma hasConstantDistanceOn_rescale_iff [NormedSpace ℝ E] {q : ℝ → Fin n → E} {I : Set ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) {i j : Fin n} :
    HasConstantDistanceOn (fun s ↦ α • q (β * s)) ((fun s ↦ β * s) ⁻¹' I) i j ↔
      HasConstantDistanceOn q I i j := by
  constructor
  · intro h s hs t ht
    have hs' : β⁻¹ * s ∈ (fun w ↦ β * w) ⁻¹' I := by
      change β * (β⁻¹ * s) ∈ I
      rwa [mul_inv_cancel_left₀ hβ]
    have ht' : β⁻¹ * t ∈ (fun w ↦ β * w) ⁻¹' I := by
      change β * (β⁻¹ * t) ∈ I
      rwa [mul_inv_cancel_left₀ hβ]
    have heq := h (β⁻¹ * s) hs' (β⁻¹ * t) ht'
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hα.le,
      mul_inv_cancel_left₀ hβ] at heq
    exact mul_left_cancel₀ hα.ne' heq
  · intro h s hs t ht
    simp only [Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hα.le]
    exact congrArg (α * ·) (h (β * s) hs (β * t) ht)

lemma isRelativeEquilibriumDistOn_rescale_iff [NormedSpace ℝ E] {q : ℝ → Fin n → E} {I : Set ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : β ≠ 0) :
    IsRelativeEquilibriumDistOn (fun s ↦ α • q (β * s)) ((fun s ↦ β * s) ⁻¹' I) ↔
      IsRelativeEquilibriumDistOn q I := by
  simp only [isRelativeEquilibriumDistOn_iff, hasConstantDistanceOn_rescale_iff hα hβ]

/-- Any pair of distinct indices $(i_0, j_0)$ in `Fin 3` can be sent from $(1, 2)$ by a permutation
$\sigma : \mathrm{Fin}\, 3 \simeq \mathrm{Fin}\, 3$. -/
lemma exists_perm_fin3_send_pair {i₀ j₀ : Fin 3} (hne : i₀ ≠ j₀) :
    ∃ σ : Fin 3 ≃ Fin 3, σ 1 = i₀ ∧ σ 2 = j₀ := by
  fin_cases i₀ <;> fin_cases j₀
  · contradiction
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · contradiction
  · exact ⟨Equiv.refl _, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · contradiction

/-- Any pair of distinct indices $(i_0, j_0)$ in `Fin 4` can be sent from $(2, 3)$ by a permutation
$\sigma : \mathrm{Fin}\, 4 \simeq \mathrm{Fin}\, 4$. -/
lemma exists_perm_fin4_send_pair {i₀ j₀ : Fin 4} (hne : i₀ ≠ j₀) :
    ∃ σ : Fin 4 ≃ Fin 4, σ 2 = i₀ ∧ σ 3 = j₀ := by
  fin_cases i₀ <;> fin_cases j₀
  · contradiction
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 0 3, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide, by decide⟩
  · contradiction
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 1 3, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 3, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 3, by decide, by decide⟩
  · contradiction
  · exact ⟨Equiv.refl _, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 2 3, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by decide, by decide⟩
  · exact ⟨Equiv.swap 2 3, by decide, by decide⟩
  · contradiction

end Symmetries

end Papers.arxiv_2407_17812
