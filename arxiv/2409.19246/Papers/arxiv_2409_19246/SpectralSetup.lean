module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Fernandez, Francesco Manzo, Matteo
   Quattropani, Elisabetta Scoppola, "Quasi-stationary distributions of non-absorbing Markov
   chains", arXiv:2409.19246, https://arxiv.org/abs/2409.19246. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19246.Defs

/-!
# Spectral Yaglom Limit Setup for Non-Absorbing Reversible Markov Chains

Spectral decomposition quantities for the Yaglom limit in Roberto Fernandez, Francesco Manzo,
Matteo Quattropani, and Elisabetta Scoppola, *Quasi-stationary distributions of non-absorbing
Markov chains* (`arXiv:2409.19246v1`, <https://arxiv.org/abs/2409.19246>): active mean-zero
modes, dominant eigenvalue $\lambda^\alpha$, dominant mode set $\mathcal{I}^\alpha$, dominant left
eigenvector $v^\alpha$, normalization constant $\ell^\alpha$, and the spectral Yaglom limit vector
$\varphi_\star^\alpha = \frac{1}{\ell^\alpha} v^\alpha + \pi$.

## Main declarations

* `Papers.arxiv_2409_19246.activeIndices`: mean-zero eigenbasis indices with nonzero
  $\alpha$-coordinate.
* `Papers.arxiv_2409_19246.dominantLambda`: largest active eigenvalue $\lambda^\alpha \in (0, 1)$.
* `Papers.arxiv_2409_19246.dominantIndices`: active indices $\mathcal{I}^\alpha$ attaining
  $\lambda^\alpha$.
* `Papers.arxiv_2409_19246.dominantVector`: dominant left eigenvector component $v^\alpha$.
* `Papers.arxiv_2409_19246.ellAlpha`: normalization scale
  $\ell^\alpha = \max_y (-v^\alpha(y)/\pi(y)) > 0$.
* `Papers.arxiv_2409_19246.yaglomLimitVec`: explicit spectral Yaglom limit $\varphi_\star^\alpha$,
  together with `isProbDist_yaglomLimitVec` and `exists_yaglomLimitVec_eq_zero`.

## Source correspondence

`yaglom_arXiv_sep2024.tex` (`arXiv:2409.19246v1`):
* Section 3 (`\label{eq:def-cI-alpha}`, `\label{eq:ell-alpha}`,
  `\label{eq:varphistar_general}`): `activeIndices`, `dominantLambda`, `dominantIndices`,
  `dominantVector`, `ellAlpha`, `yaglomLimitVec`, `dominantLambda_pos`, `dominantLambda_lt_one`,
  `dominantVector_vecMul`, `ellAlpha_pos`, `isProbDist_yaglomLimitVec`,
  `exists_yaglomLimitVec_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2409_19246

open ProbabilityTheory MeasureTheory Matrix Filter Finset
open scoped BigOperators Matrix ENNReal Topology

/-! ### Spectral Yaglom limit quantities -/

section SpectralYaglom

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Active mean-zero eigenbasis indices for $\alpha$:
$\{j \mid \alpha \cdot \psi_j \ne 0\}$. -/
noncomputable def activeIndices {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ) :
    Finset (Fin (Module.finrank ℝ (meanZeroSubmodule π))) := by
  classical
  exact Finset.univ.filter (fun j ↦ α ⬝ᵥ rightEigenvec hP hrev hπ j ≠ 0)

/-- Unfolding formula for `activeIndices`. -/
lemma activeIndices_def {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ)
    [DecidablePred (fun j ↦ α ⬝ᵥ rightEigenvec hP hrev hπ j ≠ 0)] :
    activeIndices hP hrev hπ α =
      Finset.univ.filter (fun j ↦ α ⬝ᵥ rightEigenvec hP hrev hπ j ≠ 0) := by
  classical
  ext j
  simp [activeIndices]

/-- Membership characterization for `activeIndices`. -/
@[simp, grind =]
lemma mem_activeIndices_iff {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    j ∈ activeIndices hP hrev hπ α ↔ α ⬝ᵥ rightEigenvec hP hrev hπ j ≠ 0 := by
  classical
  simp [activeIndices]

/-- Dominant nontrivial eigenvalue $\lambda^\alpha = \max \{\lambda_j \mid \alpha \cdot \psi_j
\ne 0\}$ (defaulting to $0$ if `activeIndices` is empty). -/
noncomputable def dominantLambda {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ) : ℝ :=
  if h : (activeIndices hP hrev hπ α).Nonempty then
    (activeIndices hP hrev hπ α).sup' h (fun j ↦ meanZeroEigenvalues hP hrev hπ j)
  else 0

/-- Unfolding formula for `dominantLambda`. -/
lemma dominantLambda_def {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ) :
    dominantLambda hP hrev hπ α =
      if h : (activeIndices hP hrev hπ α).Nonempty then
        (activeIndices hP hrev hπ α).sup' h (fun j ↦ meanZeroEigenvalues hP hrev hπ j)
      else 0 :=
  rfl

/-- Evaluation of `dominantLambda` as a `Finset.sup'` when `activeIndices` is nonempty. -/
lemma dominantLambda_eq_sup' {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) {α : S → ℝ}
    (hact : (activeIndices hP hrev hπ α).Nonempty) :
    dominantLambda hP hrev hπ α =
      (activeIndices hP hrev hπ α).sup' hact (fun j ↦ meanZeroEigenvalues hP hrev hπ j) := by
  rw [dominantLambda_def, dite_eq_left hact]

/-- Every active index has eigenvalue at most `dominantLambda`. -/
lemma le_dominantLambda_of_mem {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) {α : S → ℝ}
    {j : Fin (Module.finrank ℝ (meanZeroSubmodule π))}
    (hj : j ∈ activeIndices hP hrev hπ α) :
    meanZeroEigenvalues hP hrev hπ j ≤ dominantLambda hP hrev hπ α := by
  rw [dominantLambda_eq_sup' hP hrev hπ ⟨j, hj⟩]
  exact Finset.le_sup' (fun i ↦ meanZeroEigenvalues hP hrev hπ i) hj

/-- Dominant active eigenbasis indices $\mathcal{I}^\alpha = \{j \in \text{active} \mid
\lambda_j = \lambda^\alpha\}$. -/
noncomputable def dominantIndices {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ) :
    Finset (Fin (Module.finrank ℝ (meanZeroSubmodule π))) := by
  classical
  exact (activeIndices hP hrev hπ α).filter
    (fun j ↦ meanZeroEigenvalues hP hrev hπ j = dominantLambda hP hrev hπ α)

/-- Unfolding formula for `dominantIndices`. -/
lemma dominantIndices_def {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ)
    [DecidablePred (fun j ↦ meanZeroEigenvalues hP hrev hπ j = dominantLambda hP hrev hπ α)] :
    dominantIndices hP hrev hπ α =
      (activeIndices hP hrev hπ α).filter
        (fun j ↦ meanZeroEigenvalues hP hrev hπ j = dominantLambda hP hrev hπ α) := by
  classical
  ext j
  simp [dominantIndices]

/-- Membership characterization for `dominantIndices`. -/
@[simp, grind =]
lemma mem_dominantIndices_iff {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    j ∈ dominantIndices hP hrev hπ α ↔
      α ⬝ᵥ rightEigenvec hP hrev hπ j ≠ 0 ∧
        meanZeroEigenvalues hP hrev hπ j = dominantLambda hP hrev hπ α := by
  classical
  simp [dominantIndices]

/-- Inclusion `dominantIndices ⊆ activeIndices`. -/
lemma dominantIndices_subset_activeIndices {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) :
    dominantIndices hP hrev hπ α ⊆ activeIndices hP hrev hπ α := by
  intro j hj
  rw [mem_dominantIndices_iff] at hj
  exact (mem_activeIndices_iff hP hrev hπ α j).mpr hj.1

/-- Dominant left eigenvector component $v^\alpha = \sum_{j \in \mathcal{I}^\alpha}
(\alpha \cdot \psi_j)\,\varphi_j$. -/
noncomputable def dominantVector {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ) : S → ℝ :=
  ∑ j ∈ dominantIndices hP hrev hπ α,
    (α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j

/-- Unfolding formula for `dominantVector`. -/
lemma dominantVector_def {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ) :
    dominantVector hP hrev hπ α =
      ∑ j ∈ dominantIndices hP hrev hπ α,
        (α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j :=
  rfl

/-- Pointwise evaluation of `dominantVector`. -/
lemma dominantVector_apply {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (α : S → ℝ) (y : S) :
    dominantVector hP hrev hπ α y =
      ∑ j ∈ dominantIndices hP hrev hπ α,
        (α ⬝ᵥ rightEigenvec hP hrev hπ j) * leftEigenvec hP hrev hπ j y := by
  rw [dominantVector_def]
  simp [Finset.sum_apply]

/-- Normalization scale $\ell^\alpha = \max_{y \in S} \bigl(-v^\alpha(y) / \pi(y)\bigr)$. -/
noncomputable def ellAlpha [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -(dominantVector hP hrev hπ α y / π y))

/-- Unfolding formula for `ellAlpha`. -/
lemma ellAlpha_def [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) :
    ellAlpha hP hrev hπ α =
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -(dominantVector hP hrev hπ α y / π y)) :=
  rfl

/-- Coordinatewise bound `-(dominantVector hP hrev hπ α y / π y) ≤ ellAlpha hP hrev hπ α`. -/
lemma neg_div_le_ellAlpha [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) (y : S) :
    -(dominantVector hP hrev hπ α y / π y) ≤ ellAlpha hP hrev hπ α := by
  rw [ellAlpha_def]
  exact Finset.le_sup' (fun z ↦ -(dominantVector hP hrev hπ α z / π z)) (Finset.mem_univ y)

/-- Existence of a state attaining `ellAlpha`. -/
lemma exists_ellAlpha_eq [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) :
    ∃ y : S, -(dominantVector hP hrev hπ α y / π y) = ellAlpha hP hrev hπ α := by
  rw [ellAlpha_def]
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun z : S ↦ -(dominantVector hP hrev hπ α z / π z))
  exact ⟨y, hy.symm⟩

/-- Spectral Yaglom limit vector $\varphi_\star^\alpha = \frac{1}{\ell^\alpha} v^\alpha + \pi$. -/
noncomputable def yaglomLimitVec [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) : S → ℝ :=
  (1 / ellAlpha hP hrev hπ α) • dominantVector hP hrev hπ α + π

/-- Unfolding formula for `yaglomLimitVec`. -/
lemma yaglomLimitVec_def [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) :
    yaglomLimitVec hP hrev hπ α =
      (1 / ellAlpha hP hrev hπ α) • dominantVector hP hrev hπ α + π :=
  rfl

/-- Pointwise evaluation of `yaglomLimitVec`. -/
lemma yaglomLimitVec_apply [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) (y : S) :
    yaglomLimitVec hP hrev hπ α y =
      (1 / ellAlpha hP hrev hπ α) * dominantVector hP hrev hπ α y + π y :=
  rfl

/-- For probability distributions $\alpha \ne \pi$ with $\pi > 0$, `activeIndices hP hrev hπ α` is
nonempty. -/
theorem activeIndices_nonempty {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : S → ℝ} (hα : IsProbDist α) (hne : α ≠ π) :
    (activeIndices hP hrev hπ α).Nonempty := by
  by_contra hno
  rw [Finset.not_nonempty_iff_eq_empty] at hno
  have hzero : ∀ j, α ⬝ᵥ rightEigenvec hP hrev hπ j = 0 := by
    intro j
    by_contra hj
    have hmem : j ∈ activeIndices hP hrev hπ α :=
      (mem_activeIndices_iff hP hrev hπ α j).mpr hj
    rw [hno] at hmem
    exact Finset.notMem_empty j hmem
  have hexp := spectral_expansion_vec hP hrev hπ_prob hπ α
  have hdot : α ⬝ᵥ (fun _ ↦ 1) = 1 := by
    simpa [dotProduct] using hα.sum_eq_one
  rw [hdot, one_smul] at hexp
  have hsum : ∑ j, (α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, zero_smul]
  rw [hsum, add_zero] at hexp
  exact hne hexp

/-- Whenever `activeIndices` is nonempty and $P$ has strictly positive real spectrum,
`dominantLambda` is strictly positive. -/
theorem dominantLambda_pos_of_active {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    {α : S → ℝ} (hact : (activeIndices hP hrev hπ α).Nonempty)
    (hspec : ∀ r ∈ spectrum ℝ P, 0 < r) :
    0 < dominantLambda hP hrev hπ α := by
  obtain ⟨j₀, hj₀⟩ := hact
  have hj_pos : 0 < meanZeroEigenvalues hP hrev hπ j₀ :=
    meanZeroEigenvalues_pos_of_spectrum_pos hP hrev hπ hspec j₀
  exact hj_pos.trans_le (le_dominantLambda_of_mem hP hrev hπ hj₀)

/-- Whenever $\alpha \ne \pi$ are probability distributions ($\pi > 0$) and $P$ has strictly
positive real spectrum, `dominantLambda` is strictly positive. -/
theorem dominantLambda_pos {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : S → ℝ} (hα : IsProbDist α) (hne : α ≠ π)
    (hspec : ∀ r ∈ spectrum ℝ P, 0 < r) :
    0 < dominantLambda hP hrev hπ α :=
  dominantLambda_pos_of_active hP hrev hπ (activeIndices_nonempty hP hrev hπ_prob hπ hα hne) hspec

/-- For an irreducible reversible stochastic matrix with strictly positive real spectrum and
stationary distribution $\pi > 0$, `dominantLambda hP hrev hπ α < 1`. -/
theorem dominantLambda_lt_one {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (α : S → ℝ) :
    dominantLambda hP hrev hπ α < 1 := by
  have hPrim : P.IsPrimitive :=
    isPrimitive_of_isIrreducible_of_isReversible_of_spectrum_pos hP hIrr hrev hπ_prob hspec
  have hlt : P.secondEigenvalueAbs < 1 := secondEigenvalueAbs_lt_one_of_isPrimitive hP hPrim
  by_cases hact : (activeIndices hP hrev hπ α).Nonempty
  · rw [dominantLambda_eq_sup' hP hrev hπ hact]
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hact (fun i ↦ meanZeroEigenvalues hP hrev hπ i)
    rw [hj]
    exact (le_abs_self _).trans_lt
      ((abs_meanZeroEigenvalues_le_secondEigenvalueAbs hP hrev hπ_prob hπ j).trans_lt hlt)
  · rw [dominantLambda_def, dite_eq_right hact]
    exact zero_lt_one

/-- Whenever `activeIndices` is nonempty, `dominantIndices` is nonempty. -/
theorem dominantIndices_nonempty_of_active {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    {α : S → ℝ} (hact : (activeIndices hP hrev hπ α).Nonempty) :
    (dominantIndices hP hrev hπ α).Nonempty := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hact (fun i ↦ meanZeroEigenvalues hP hrev hπ i)
  refine ⟨j, (mem_dominantIndices_iff hP hrev hπ α j).mpr ⟨?_, ?_⟩⟩
  · exact (mem_activeIndices_iff hP hrev hπ α j).mp hj
  · rw [dominantLambda_eq_sup' hP hrev hπ hact, hjeq]

/-- For probability distributions $\alpha \ne \pi$ with $\pi > 0$, `dominantIndices hP hrev hπ α`
is nonempty. -/
theorem dominantIndices_nonempty {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : S → ℝ} (hα : IsProbDist α) (hne : α ≠ π) :
    (dominantIndices hP hrev hπ α).Nonempty :=
  dominantIndices_nonempty_of_active hP hrev hπ (activeIndices_nonempty hP hrev hπ_prob hπ hα hne)

/-- Whenever `activeIndices` is nonempty, `dominantVector` is nonzero. -/
theorem dominantVector_ne_zero_of_active {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    {α : S → ℝ} (hact : (activeIndices hP hrev hπ α).Nonempty) :
    dominantVector hP hrev hπ α ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := dominantIndices_nonempty_of_active hP hrev hπ hact
  intro hv0
  have hdot : dominantVector hP hrev hπ α ⬝ᵥ rightEigenvec hP hrev hπ j₀ = 0 := by
    rw [hv0, zero_dotProduct]
  have hcalc : dominantVector hP hrev hπ α ⬝ᵥ rightEigenvec hP hrev hπ j₀ =
      α ⬝ᵥ rightEigenvec hP hrev hπ j₀ := by
    rw [dominantVector_def, sum_dotProduct]
    have hterm : ∀ j ∈ dominantIndices hP hrev hπ α,
        ((α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j) ⬝ᵥ
          rightEigenvec hP hrev hπ j₀ =
          if j = j₀ then α ⬝ᵥ rightEigenvec hP hrev hπ j₀ else 0 := by
      intro j _
      rw [smul_dotProduct, leftEigenvec_dotProduct_rightEigenvec, smul_eq_mul]
      rcases eq_or_ne j j₀ with rfl | hne
      · simp
      · simp [hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hj₀]
  rw [hcalc] at hdot
  exact ((mem_dominantIndices_iff hP hrev hπ α j₀).mp hj₀).1 hdot

/-- For probability distributions $\alpha \ne \pi$ with $\pi > 0$, `dominantVector` is nonzero. -/
theorem dominantVector_ne_zero {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : S → ℝ} (hα : IsProbDist α) (hne : α ≠ π) :
    dominantVector hP hrev hπ α ≠ 0 :=
  dominantVector_ne_zero_of_active hP hrev hπ (activeIndices_nonempty hP hrev hπ_prob hπ hα hne)

/-- Every `dominantVector` has zero coordinate sum: $v^\alpha \cdot \mathbf{1} = 0$. -/
theorem dominantVector_dotProduct_one {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) :
    dominantVector hP hrev hπ α ⬝ᵥ (fun _ ↦ 1) = 0 := by
  rw [dominantVector_def, sum_dotProduct]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [smul_dotProduct, leftEigenvec_dotProduct_one, smul_zero]

/-- `dominantVector` is a left eigenvector (or $0$) of $P$ with eigenvalue `dominantLambda`:
$v^\alpha P = \lambda^\alpha v^\alpha$. -/
theorem dominantVector_vecMul {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (α : S → ℝ) :
    dominantVector hP hrev hπ α ᵥ* P =
      dominantLambda hP hrev hπ α • dominantVector hP hrev hπ α := by
  rw [dominantVector_def, sum_vecMul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lam : meanZeroEigenvalues hP hrev hπ j = dominantLambda hP hrev hπ α :=
    ((mem_dominantIndices_iff hP hrev hπ α j).mp hj).2
  rw [smul_vecMul, leftEigenvec_vecMul, hj_lam, smul_comm]

/-- Whenever `activeIndices` is nonempty, `ellAlpha` is strictly positive. -/
theorem ellAlpha_pos_of_active [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    {α : S → ℝ} (hact : (activeIndices hP hrev hπ α).Nonempty) :
    0 < ellAlpha hP hrev hπ α := by
  have hne : dominantVector hP hrev hπ α ≠ 0 :=
    dominantVector_ne_zero_of_active hP hrev hπ hact
  have hsum : ∑ y : S, dominantVector hP hrev hπ α y = 0 := by
    simpa [dotProduct] using dominantVector_dotProduct_one hP hrev hπ α
  have hex : ∃ y : S, dominantVector hP hrev hπ α y < 0 := by
    by_contra hno
    push Not at hno
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hno y).mp hsum
    exact hne (funext fun y ↦ hz y (Finset.mem_univ y))
  obtain ⟨y, hy⟩ := hex
  have hpos : 0 < -(dominantVector hP hrev hπ α y / π y) :=
    neg_pos.mpr (div_neg_of_neg_of_pos hy (hπ y))
  exact hpos.trans_le (neg_div_le_ellAlpha hP hrev hπ α y)

/-- For probability distributions $\alpha \ne \pi$ with $\pi > 0$, `ellAlpha hP hrev hπ α > 0`. -/
theorem ellAlpha_pos [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : S → ℝ} (hα : IsProbDist α) (hne : α ≠ π) :
    0 < ellAlpha hP hrev hπ α :=
  ellAlpha_pos_of_active hP hrev hπ (activeIndices_nonempty hP hrev hπ_prob hπ hα hne)

/-- Whenever `activeIndices` is nonempty and $\pi$ is a strictly positive probability distribution,
`yaglomLimitVec` is a probability distribution on $S$. -/
theorem isProbDist_yaglomLimitVec_of_active [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : S → ℝ} (hact : (activeIndices hP hrev hπ α).Nonempty) :
    IsProbDist (yaglomLimitVec hP hrev hπ α) := by
  have hell : 0 < ellAlpha hP hrev hπ α := ellAlpha_pos_of_active hP hrev hπ hact
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · have hdiv : (-dominantVector hP hrev hπ α y) / π y ≤ ellAlpha hP hrev hπ α := by
      rw [neg_div]
      exact neg_div_le_ellAlpha hP hrev hπ α y
    have hmul : -dominantVector hP hrev hπ α y ≤ ellAlpha hP hrev hπ α * π y :=
      (div_le_iff₀ (hπ y)).mp hdiv
    rw [yaglomLimitVec_apply]
    have hrew : (1 / ellAlpha hP hrev hπ α) * dominantVector hP hrev hπ α y + π y =
        (dominantVector hP hrev hπ α y + ellAlpha hP hrev hπ α * π y) /
          ellAlpha hP hrev hπ α := by
      field_simp [hell.ne']
    rw [hrew]
    exact div_nonneg (by linarith) hell.le
  · have hsum_v : ∑ y : S, dominantVector hP hrev hπ α y = 0 := by
      simpa [dotProduct] using dominantVector_dotProduct_one hP hrev hπ α
    simp_rw [yaglomLimitVec_apply]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_v, mul_zero, zero_add, hπ_prob.sum_eq_one]

/-- For probability distributions $\alpha \ne \pi$ with $\pi > 0$, `yaglomLimitVec hP hrev hπ α` is
a probability distribution on $S$. -/
theorem isProbDist_yaglomLimitVec [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : S → ℝ} (hα : IsProbDist α) (hne : α ≠ π) :
    IsProbDist (yaglomLimitVec hP hrev hπ α) :=
  isProbDist_yaglomLimitVec_of_active hP hrev hπ_prob hπ
    (activeIndices_nonempty hP hrev hπ_prob hπ hα hne)

/-- Whenever `activeIndices` is nonempty, `yaglomLimitVec` vanishes at at least one halting state
$y \in S$. -/
theorem exists_yaglomLimitVec_eq_zero_of_active [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    {α : S → ℝ} (hact : (activeIndices hP hrev hπ α).Nonempty) :
    ∃ y : S, yaglomLimitVec hP hrev hπ α y = 0 := by
  have hell : 0 < ellAlpha hP hrev hπ α := ellAlpha_pos_of_active hP hrev hπ hact
  obtain ⟨y, hy⟩ := exists_ellAlpha_eq hP hrev hπ α
  refine ⟨y, ?_⟩
  rw [yaglomLimitVec_apply]
  have hvy : dominantVector hP hrev hπ α y = -(ellAlpha hP hrev hπ α * π y) := by
    have hdiv : dominantVector hP hrev hπ α y / π y = -ellAlpha hP hrev hπ α := by linarith
    exact (div_eq_iff (hπ y).ne').mp hdiv |>.trans (by ring)
  rw [hvy]
  field_simp [hell.ne']
  ring

/-- For probability distributions $\alpha \ne \pi$ with $\pi > 0$, `yaglomLimitVec hP hrev hπ α`
vanishes at at least one halting state $y \in S$. -/
theorem exists_yaglomLimitVec_eq_zero [Nonempty S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {α : S → ℝ} (hα : IsProbDist α) (hne : α ≠ π) :
    ∃ y : S, yaglomLimitVec hP hrev hπ α y = 0 :=
  exists_yaglomLimitVec_eq_zero_of_active hP hrev hπ
    (activeIndices_nonempty hP hrev hπ_prob hπ hα hne)

end SpectralYaglom

end Papers.arxiv_2409_19246
