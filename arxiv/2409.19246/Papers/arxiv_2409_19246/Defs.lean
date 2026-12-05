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

public import PaperLib.Probability.MarkovChain.ReversibleSpectral
public import PaperLib.Probability.MarkovProcess.DiaconisFillDuality

/-!
# Core Definitions for Quasi-Stationary Distributions of Non-Absorbing Markov Chains

Foundational definitions and structural lemmas for time-$t$ distributions, discrete separation
distance, conditional survival laws, the greedy simplex projection, and the Diaconis–Fill
pure-birth killed dual chain in Roberto Fernandez, Francesco Manzo, Matteo Quattropani, and
Elisabetta Scoppola, *Quasi-stationary distributions of non-absorbing Markov chains*
(`arXiv:2409.19246v1`, <https://arxiv.org/abs/2409.19246>).

## Main declarations

* **Time-$t$ laws, separation distance, and conditional survival laws**:
  `Papers.arxiv_2409_19246.muTime`, `Papers.arxiv_2409_19246.sepDistAt`,
  `Papers.arxiv_2409_19246.condPhi`, `Papers.arxiv_2409_19246.phiAffine`,
  `Papers.arxiv_2409_19246.isProbDist_muTime`, `Papers.arxiv_2409_19246.sepDistAt_antitone`,
  `Papers.arxiv_2409_19246.sepDistAt_pos_of_isUnit`,
  `Papers.arxiv_2409_19246.condPhi_eq_phiAffine`.
* **Greedy choice on the probability simplex**:
  `Papers.arxiv_2409_19246.IsConvexRep`, `Papers.arxiv_2409_19246.greedyPhi`,
  `Papers.arxiv_2409_19246.isProbDist_greedyPhi`,
  `Papers.arxiv_2409_19246.isConvexRep_greedyPhi`,
  `Papers.arxiv_2409_19246.discreteSepDist_le_of_isConvexRep`,
  `Papers.arxiv_2409_19246.greedyPhi_unique_of_pos`,
  `Papers.arxiv_2409_19246.exists_greedyPhi_eq_zero`,
  `Papers.arxiv_2409_19246.condPhi_eq_greedyPhi`.
* **Diaconis–Fill pure-birth killed dual chain**:
  `Papers.arxiv_2409_19246.dualMarkovPMF`, `Papers.arxiv_2409_19246.dualMarkovKernel`,
  `Papers.arxiv_2409_19246.dualInit`, `Papers.arxiv_2409_19246.intertwiningKernel`,
  `Papers.arxiv_2409_19246.dualPathMeasure`, together with evaluation lemmas.

## Source correspondence

`yaglom_arXiv_sep2024.tex` (`arXiv:2409.19246v1`):
* Section 2 (`\label{eq:cond-distr}` and pure-birth dual chain): `muTime`, `sepDistAt`, `condPhi`,
  `phiAffine`, `dualMarkovPMF`, `dualMarkovKernel`, `dualInit`, `intertwiningKernel`,
  `dualPathMeasure`.
* Section 2.1 (`\label{eq:convex}`): `IsConvexRep`, `greedyPhi`, `isConvexRep_greedyPhi`,
  `discreteSepDist_le_of_isConvexRep`, `greedyPhi_unique_of_pos`, `exists_greedyPhi_eq_zero`,
  `condPhi_eq_greedyPhi`.
-/

@[expose] public section

namespace Papers.arxiv_2409_19246

open ProbabilityTheory MeasureTheory Matrix Filter Finset
open scoped BigOperators Matrix ENNReal Topology

/-! ### 1. Time-t distributions, separation, and conditional laws -/

section TimeDistributions

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Time-$t$ distribution $\mu_t^\alpha = \alpha P^t$ starting from $\alpha$. -/
noncomputable def muTime (P : Matrix S S ℝ) (α : S → ℝ) (t : ℕ) : S → ℝ :=
  α ᵥ* P ^ t

/-- Unfolding formula for `muTime`. -/
lemma muTime_def (P : Matrix S S ℝ) (α : S → ℝ) (t : ℕ) :
    muTime P α t = α ᵥ* P ^ t :=
  rfl

/-- Pointwise evaluation of `muTime`. -/
@[simp, grind =]
lemma muTime_apply (P : Matrix S S ℝ) (α : S → ℝ) (t : ℕ) (y : S) :
    muTime P α t y = (α ᵥ* P ^ t) y :=
  rfl

/-- If $P$ is row-stochastic and $\alpha$ is a probability distribution, then `muTime P α t` is a
probability distribution for every $t \in \mathbb{N}$. -/
theorem isProbDist_muTime {P : Matrix S S ℝ} {α : S → ℝ}
    (hP : IsStochasticMatrix P) (hα : IsProbDist α) (t : ℕ) :
    IsProbDist (muTime P α t) := by
  rw [muTime_def]
  exact (hP.pow t).vecMul_isProbDist hα

/-- At time $0$, `muTime P α 0` equals $\alpha$. -/
lemma muTime_zero (P : Matrix S S ℝ) (α : S → ℝ) : muTime P α 0 = α := by
  rw [muTime_def, pow_zero, Matrix.vecMul_one]

/-- One-step pushforward identity for `muTime`: `muTime P α (t + 1) = muTime P α t ᵥ* P`. -/
lemma muTime_succ (P : Matrix S S ℝ) (α : S → ℝ) (t : ℕ) :
    muTime P α (t + 1) = muTime P α t ᵥ* P := by
  rw [muTime_def, muTime_def, pow_succ, ← Matrix.vecMul_vecMul]

section SeparationAt

variable [Nonempty S]

/-- Discrete separation distance at time $t$ from $\mu_t^\alpha = \alpha P^t$ to $\pi$:
$s_t^\alpha = s(\alpha P^t, \pi)$. -/
noncomputable def sepDistAt (P : Matrix S S ℝ) (π α : S → ℝ) (t : ℕ) : ℝ :=
  discreteSepDist (muTime P α t) π

/-- Unfolding formula for `sepDistAt`. -/
lemma sepDistAt_def (P : Matrix S S ℝ) (π α : S → ℝ) (t : ℕ) :
    sepDistAt P π α t = discreteSepDist (muTime P α t) π :=
  rfl

/-- Pointwise evaluation of `sepDistAt`. -/
@[simp, grind =]
lemma sepDistAt_apply (P : Matrix S S ℝ) (π α : S → ℝ) (t : ℕ) :
    sepDistAt P π α t =
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ 1 - (α ᵥ* P ^ t) y / π y) :=
  rfl

/-- At time $0$, `sepDistAt P π α 0` equals `discreteSepDist α π`. -/
lemma sepDistAt_zero (P : Matrix S S ℝ) (π α : S → ℝ) :
    sepDistAt P π α 0 = discreteSepDist α π := by
  rw [sepDistAt_def, muTime_zero]

/-- Nonnegativity of `sepDistAt` when $\alpha, \pi$ are probability distributions and $\pi > 0$. -/
theorem sepDistAt_nonneg {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) (t : ℕ) :
    0 ≤ sepDistAt P π α t := by
  rw [sepDistAt_def]
  exact discreteSepDist_nonneg (isProbDist_muTime hP hα t) hπ hπ_pos

/-- Upper bound `sepDistAt P π α t ≤ 1` when $P$ is stochastic, $\alpha$ is a probability
distribution, and $\pi > 0$. -/
theorem sepDistAt_le_one {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hα : IsProbDist α) (hπ_pos : ∀ y, 0 < π y) (t : ℕ) :
    sepDistAt P π α t ≤ 1 := by
  rw [sepDistAt_def]
  exact discreteSepDist_le_one (isProbDist_muTime hP hα t).nonneg hπ_pos

/-- Time antitonicity of separation distance: $t \mapsto s_t^\alpha$ is antitone when $P$ is
row-stochastic with strictly positive stationary distribution $\pi$. -/
theorem sepDistAt_antitone {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) :
    Antitone (sepDistAt P π α) := by
  change Antitone (fun t ↦ discreteSepDist (α ᵥ* P ^ t) π)
  exact discreteSepDist_vecMul_pow_antitone hP hstat hα hπ hπ_pos

/-- Whenever $P$ is invertible (`IsUnit P`) with stationary distribution $\pi > 0$ and initial
distribution $\alpha \ne \pi$, separation distance remains strictly positive for all $t \in
\mathbb{N}$. -/
theorem sepDistAt_pos_of_isUnit {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (hunit : IsUnit P) (hne : α ≠ π) (t : ℕ) :
    0 < sepDistAt P π α t := by
  rw [sepDistAt_def, discreteSepDist_pos_iff (isProbDist_muTime hP hα t) hπ hπ_pos, muTime_def]
  exact vecMul_pow_ne_of_ne hstat hunit hne t

end SeparationAt

end TimeDistributions

section ConditionalLaw

/-- Conditional survival law $\varphi_t(y) = Q_{\mathbb{R}}(X_t = y \land \tau > t) /
Q_{\mathbb{R}}(\tau > t)$ for a random time $\tau$. -/
noncomputable def condPhi {Ω S : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (X : ℕ → Ω → S) (τ : Ω → WithTop ℕ) (t : ℕ) : S → ℝ :=
  condGivenSurv Q X τ t

/-- Unfolding formula for `condPhi`. -/
lemma condPhi_def {Ω S : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (X : ℕ → Ω → S) (τ : Ω → WithTop ℕ) (t : ℕ) :
    condPhi Q X τ t = condGivenSurv Q X τ t :=
  rfl

/-- Pointwise evaluation of `condPhi`. -/
@[simp, grind =]
lemma condPhi_apply {Ω S : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (X : ℕ → Ω → S) (τ : Ω → WithTop ℕ) (t : ℕ) (y : S) :
    condPhi Q X τ t y =
      Q.real {ω | X t ω = y ∧ (t : WithTop ℕ) < τ ω} / Q.real {ω | (t : WithTop ℕ) < τ ω} :=
  rfl

variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

/-- Affine formula for the time-$t$ conditional survival distribution:
$\frac{1}{s_t^\alpha}(\mu_t^\alpha - \pi) + \pi$ when $s_t^\alpha > 0$, and $\pi$ otherwise. -/
noncomputable def phiAffine (P : Matrix S S ℝ) (π α : S → ℝ) (t : ℕ) : S → ℝ :=
  if 0 < sepDistAt P π α t then (1 / sepDistAt P π α t) • (muTime P α t - π) + π else π

/-- Unfolding formula for `phiAffine`. -/
lemma phiAffine_def (P : Matrix S S ℝ) (π α : S → ℝ) (t : ℕ) :
    phiAffine P π α t =
      if 0 < sepDistAt P π α t then (1 / sepDistAt P π α t) • (muTime P α t - π) + π else π :=
  rfl

/-- Explicit affine formula for `phiAffine` when `0 < sepDistAt P π α t`. -/
lemma phiAffine_eq_of_pos {P : Matrix S S ℝ} {π α : S → ℝ} {t : ℕ}
    (hs : 0 < sepDistAt P π α t) :
    phiAffine P π α t = (1 / sepDistAt P π α t) • (muTime P α t - π) + π := by
  rw [phiAffine_def, ite_eq_left hs]

/-- For any inclusive sharp strong stationary time $\tau$, when $s_t^\alpha > 0$, the conditional
survival law `condPhi` equals `phiAffine`. -/
theorem condPhi_eq_phiAffine {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)
    {t : ℕ} (hs : 0 < sepDistAt P π α t) :
    condPhi Q X τ t = phiAffine P π α t := by
  rw [condPhi_def, phiAffine_eq_of_pos hs, sepDistAt_def, muTime_def]
  exact condGivenSurv_eq_add_pi Q hP hα hπ hπ_pos hτ hX_law hs

end ConditionalLaw

/-! ### 2. Greedy choice on the probability simplex -/

section GreedyChoice

/-- Convex representation $\mu = (1 - s)\pi + s\varphi$ with $s \in [0, 1]$ and $\varphi$ a
probability distribution on $S$. -/
def IsConvexRep {S : Type*} [Fintype S] (μ π φ : S → ℝ) (s : ℝ) : Prop :=
  s ∈ Set.Icc 0 1 ∧ IsProbDist φ ∧ μ = (1 - s) • π + s • φ

/-- Unfolding formula for `IsConvexRep`. -/
lemma isConvexRep_def {S : Type*} [Fintype S] (μ π φ : S → ℝ) (s : ℝ) :
    IsConvexRep μ π φ s = (s ∈ Set.Icc 0 1 ∧ IsProbDist φ ∧ μ = (1 - s) • π + s • φ) :=
  rfl

/-- Characterization of `IsConvexRep`. -/
lemma isConvexRep_iff {S : Type*} [Fintype S] (μ π φ : S → ℝ) (s : ℝ) :
    IsConvexRep μ π φ s ↔ s ∈ Set.Icc 0 1 ∧ IsProbDist φ ∧ μ = (1 - s) • π + s • φ :=
  Iff.rfl

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Greedy choice $\phi_\star$ for a distribution $\mu$ relative to $\pi$:
$\frac{1}{s(\mu, \pi)}(\mu - \pi) + \pi$ when $s(\mu, \pi) > 0$, and $\pi$ otherwise. -/
noncomputable def greedyPhi (μ π : S → ℝ) : S → ℝ :=
  if 0 < discreteSepDist μ π then (1 / discreteSepDist μ π) • (μ - π) + π else π

/-- Unfolding formula for `greedyPhi`. -/
lemma greedyPhi_def (μ π : S → ℝ) :
    greedyPhi μ π =
      if 0 < discreteSepDist μ π then (1 / discreteSepDist μ π) • (μ - π) + π else π :=
  rfl

/-- `phiAffine P π α t` coincides with `greedyPhi (muTime P α t) π`. -/
lemma phiAffine_eq_greedyPhi [DecidableEq S] (P : Matrix S S ℝ) (π α : S → ℝ) (t : ℕ) :
    phiAffine P π α t = greedyPhi (muTime P α t) π :=
  rfl

/-- The greedy choice `greedyPhi μ π` is a probability distribution whenever $\mu, \pi$ are
probability distributions with $\pi > 0$. -/
theorem isProbDist_greedyPhi {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) : IsProbDist (greedyPhi μ π) := by
  rw [greedyPhi_def]
  split_ifs with hs
  · rw [isProbDist_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · have hlow := one_sub_discreteSepDist_mul_le μ π (hπ_pos y)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [show (1 / discreteSepDist μ π) * (μ y - π y) + π y =
          (μ y - (1 - discreteSepDist μ π) * π y) / discreteSepDist μ π by
        field_simp [hs.ne']; ring]
      exact div_nonneg (sub_nonneg.mpr hlow) hs.le
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, hμ.sum_eq_one, hπ.sum_eq_one, sub_self, mul_zero,
        zero_add]
  · exact hπ

/-- The pair `(discreteSepDist μ π, greedyPhi μ π)` gives a valid convex representation of $\mu$. -/
theorem isConvexRep_greedyPhi {μ π : S → ℝ} (hμ : IsProbDist μ) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) : IsConvexRep μ π (greedyPhi μ π) (discreteSepDist μ π) := by
  have hs_nn : 0 ≤ discreteSepDist μ π := discreteSepDist_nonneg hμ hπ hπ_pos
  have hs_le : discreteSepDist μ π ≤ 1 := discreteSepDist_le_one hμ.nonneg hπ_pos
  refine ⟨⟨hs_nn, hs_le⟩, isProbDist_greedyPhi hμ hπ hπ_pos, ?_⟩
  rw [greedyPhi_def]
  split_ifs with hs
  · ext y
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hs.ne']
    ring
  · have hs0 : discreteSepDist μ π = 0 := le_antisymm (not_lt.mp hs) hs_nn
    have hμ_eq : μ = π := (discreteSepDist_eq_zero_iff hμ hπ hπ_pos).mp hs0
    rw [hs0, hμ_eq, sub_zero, one_smul, zero_smul, add_zero]

/-- Minimality of separation distance among convex representations: for any convex representation
$\mu = (1 - s)\pi + s\varphi$ with $\pi > 0$, $s(\mu, \pi) \le s$. -/
theorem discreteSepDist_le_of_isConvexRep {μ π φ : S → ℝ} {s : ℝ}
    (hrep : IsConvexRep μ π φ s) (hπ_pos : ∀ y, 0 < π y) :
    discreteSepDist μ π ≤ s := by
  rw [isConvexRep_iff] at hrep
  obtain ⟨⟨hs0, _⟩, hφ, hμ_eq⟩ := hrep
  rw [discreteSepDist_le_iff]
  intro y
  have hy : μ y = (1 - s) * π y + s * φ y := by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hμ_eq y
  have hle : (1 - s) * π y ≤ μ y := by
    linarith [mul_nonneg hs0 (hφ.nonneg y)]
  linarith [(le_div_iff₀ (hπ_pos y)).mpr hle]

/-- Uniqueness of the greedy choice when $s = s(\mu, \pi) > 0$. -/
theorem greedyPhi_unique_of_pos {μ π φ : S → ℝ} {s : ℝ} (hrep : IsConvexRep μ π φ s)
    (hs_eq : s = discreteSepDist μ π) (hs_pos : 0 < s) : φ = greedyPhi μ π := by
  rw [isConvexRep_iff] at hrep
  obtain ⟨_, _, hμ_eq⟩ := hrep
  have hsep_pos : 0 < discreteSepDist μ π := hs_eq ▸ hs_pos
  rw [greedyPhi_def, ite_eq_left hsep_pos, ← hs_eq, hμ_eq]
  ext y
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hs_pos.ne']
  ring

/-- Whenever $s(\mu, \pi) > 0$ and $\pi > 0$, `greedyPhi μ π` lies on the boundary of the simplex,
i.e. vanishes at some state $y \in S$. -/
theorem exists_greedyPhi_eq_zero {μ π : S → ℝ} (hπ_pos : ∀ y, 0 < π y)
    (hs : 0 < discreteSepDist μ π) : ∃ y : S, greedyPhi μ π y = 0 := by
  obtain ⟨y, hy⟩ := exists_discreteSepDist_eq μ π
  refine ⟨y, ?_⟩
  rw [greedyPhi_def, ite_eq_left hs]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hμy : μ y = (1 - discreteSepDist μ π) * π y :=
    (div_eq_iff (hπ_pos y).ne').mp (by linarith)
  rw [hμy]
  field_simp [hs.ne']
  ring

/-- When $s_t^\alpha > 0$, the conditional survival distribution `condPhi` equals the greedy choice
`greedyPhi (muTime P α t) π`. -/
theorem condPhi_eq_greedyPhi {Ω : Type*} [MeasurableSpace Ω] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)
    {t : ℕ} (hs : 0 < sepDistAt P π α t) :
    condPhi Q X τ t = greedyPhi (muTime P α t) π := by
  rw [condPhi_eq_phiAffine Q hP hα hπ hπ_pos hτ hX_law hs, phiAffine_eq_greedyPhi]

end GreedyChoice

/-! ### 3. Dual pure-birth killed chain -/

section DualChain

variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

/-- One-step transition PMF $\widehat{P}_\alpha$ of the pure-birth killed dual chain on
`Option ℕ`, with transition probabilities determined by `sepDistAt P π α`. -/
noncomputable def dualMarkovPMF (P : Matrix S S ℝ) (π α : S → ℝ) :
    Option ℕ → PMF (Option ℕ) :=
  pureBirthKilledPMF (sepDistAt P π α)

/-- Unfolding formula for `dualMarkovPMF`. -/
lemma dualMarkovPMF_def (P : Matrix S S ℝ) (π α : S → ℝ) :
    dualMarkovPMF P π α = pureBirthKilledPMF (sepDistAt P π α) :=
  rfl

/-- From the cemetery state `none`, `dualMarkovPMF` stays at `none` with probability $1$. -/
@[simp, grind =]
lemma dualMarkovPMF_none (P : Matrix S S ℝ) (π α : S → ℝ) :
    dualMarkovPMF P π α none = PMF.pure none :=
  rfl

/-- Pointwise evaluation of `dualMarkovPMF` from an alive state `some t`. -/
lemma dualMarkovPMF_some_apply (P : Matrix S S ℝ) (π α : S → ℝ) (t : ℕ) (v : Option ℕ) :
    dualMarkovPMF P π α (some t) v =
      if v = some (t + 1) then
        ENNReal.ofReal (if 0 < sepDistAt P π α t then
          min 1 (max 0 (sepDistAt P π α (t + 1) / sepDistAt P π α t)) else 0)
      else if v = none then
        ENNReal.ofReal (1 - (if 0 < sepDistAt P π α t then
          min 1 (max 0 (sepDistAt P π α (t + 1) / sepDistAt P π α t)) else 0))
      else 0 :=
  pureBirthKilledPMF_some_apply (sepDistAt P π α) t v

/-- Birth transition probability of `dualMarkovPMF` from `some t` to `some (t + 1)` when
`0 < sepDistAt P π α t`: $\widehat{P}_\alpha(t, t + 1) = s_{t+1}^\alpha / s_t^\alpha$. -/
lemma dualMarkovPMF_some_succ {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hα : IsProbDist α)
    (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) {t : ℕ} (hs : 0 < sepDistAt P π α t) :
    dualMarkovPMF P π α (some t) (some (t + 1)) =
      ENNReal.ofReal (sepDistAt P π α (t + 1) / sepDistAt P π α t) := by
  have hnn : 0 ≤ sepDistAt P π α (t + 1) := sepDistAt_nonneg hP hα hπ hπ_pos (t + 1)
  have hle : sepDistAt P π α (t + 1) ≤ sepDistAt P π α t :=
    sepDistAt_antitone hP hstat hα hπ hπ_pos (Nat.le_succ t)
  have hdiv_nn : 0 ≤ sepDistAt P π α (t + 1) / sepDistAt P π α t := div_nonneg hnn hs.le
  have hdiv_le : sepDistAt P π α (t + 1) / sepDistAt P π α t ≤ 1 := (div_le_one hs).mpr hle
  rw [dualMarkovPMF_some_apply, ite_eq_left rfl, ite_eq_left hs,
    max_eq_right hdiv_nn, min_eq_right hdiv_le]

/-- Killing probability of `dualMarkovPMF` from `some t` to `none` when
`0 < sepDistAt P π α t`: $\widehat{P}_\alpha(t, \dagger) = 1 - s_{t+1}^\alpha / s_t^\alpha$. -/
lemma dualMarkovPMF_some_none {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π) (hα : IsProbDist α)
    (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) {t : ℕ} (hs : 0 < sepDistAt P π α t) :
    dualMarkovPMF P π α (some t) none =
      ENNReal.ofReal (1 - sepDistAt P π α (t + 1) / sepDistAt P π α t) := by
  have hnn : 0 ≤ sepDistAt P π α (t + 1) := sepDistAt_nonneg hP hα hπ hπ_pos (t + 1)
  have hle : sepDistAt P π α (t + 1) ≤ sepDistAt P π α t :=
    sepDistAt_antitone hP hstat hα hπ hπ_pos (Nat.le_succ t)
  have hdiv_nn : 0 ≤ sepDistAt P π α (t + 1) / sepDistAt P π α t := div_nonneg hnn hs.le
  have hdiv_le : sepDistAt P π α (t + 1) / sepDistAt P π α t ≤ 1 := (div_le_one hs).mpr hle
  rw [dualMarkovPMF_some_apply, ite_eq_right (Option.some_ne_none (t + 1)).symm,
    ite_eq_left rfl, ite_eq_left hs, max_eq_right hdiv_nn, min_eq_right hdiv_le]

/-- Markov transition kernel on `Option ℕ` associated to `dualMarkovPMF`. -/
noncomputable def dualMarkovKernel (P : Matrix S S ℝ) (π α : S → ℝ) :
    Kernel (Option ℕ) (Option ℕ) :=
  pureBirthKilledKernel (sepDistAt P π α)

/-- Unfolding formula for `dualMarkovKernel`. -/
lemma dualMarkovKernel_def (P : Matrix S S ℝ) (π α : S → ℝ) :
    dualMarkovKernel P π α = pureBirthKilledKernel (sepDistAt P π α) :=
  rfl

/-- Row evaluation of `dualMarkovKernel`. -/
@[simp, grind =]
lemma dualMarkovKernel_apply (P : Matrix S S ℝ) (π α : S → ℝ) (u : Option ℕ) :
    dualMarkovKernel P π α u = (dualMarkovPMF P π α u).toMeasure :=
  pureBirthKilledKernel_apply (sepDistAt P π α) u

/-- Markov kernel instance for `dualMarkovKernel`. -/
instance instIsMarkovKernelDualMarkovKernel (P : Matrix S S ℝ) (π α : S → ℝ) :
    IsMarkovKernel (dualMarkovKernel P π α) :=
  ⟨fun u ↦ by rw [dualMarkovKernel_apply]; infer_instance⟩

/-- Initial distribution $\hat{\alpha} = s_0^\alpha \delta_0 + (1 - s_0^\alpha) \delta_\dagger$ on
`Option ℕ` for the dual pure-birth killed chain. -/
noncomputable def dualInit (P : Matrix S S ℝ) (π α : S → ℝ) : PMF (Option ℕ) :=
  dualInitPMF (sepDistAt P π α 0)

/-- Unfolding formula for `dualInit`. -/
lemma dualInit_def (P : Matrix S S ℝ) (π α : S → ℝ) :
    dualInit P π α = dualInitPMF (sepDistAt P π α 0) :=
  rfl

/-- Pointwise evaluation of `dualInit`. -/
lemma dualInit_apply (P : Matrix S S ℝ) (π α : S → ℝ) (v : Option ℕ) :
    dualInit P π α v =
      if v = some 0 then ENNReal.ofReal (min 1 (max 0 (sepDistAt P π α 0)))
      else if v = none then ENNReal.ofReal (1 - min 1 (max 0 (sepDistAt P π α 0))) else 0 :=
  dualInitPMF_apply (sepDistAt P π α 0) v

/-- Mass assigned by `dualInit` to `some 0` when $\alpha, \pi$ are probability distributions with
$\pi > 0$. -/
lemma dualInit_some_zero {P : Matrix S S ℝ} {π α : S → ℝ}
    (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) :
    dualInit P π α (some 0) = ENNReal.ofReal (sepDistAt P π α 0) := by
  have hnn : 0 ≤ sepDistAt P π α 0 :=
    (sepDistAt_zero P π α).symm ▸ discreteSepDist_nonneg hα hπ hπ_pos
  have hle : sepDistAt P π α 0 ≤ 1 :=
    (sepDistAt_zero P π α).symm ▸ discreteSepDist_le_one hα.nonneg hπ_pos
  rw [dualInit_apply, ite_eq_left rfl, max_eq_right hnn, min_eq_right hle]

/-- Mass assigned by `dualInit` to `none` when $\alpha, \pi$ are probability distributions with
$\pi > 0$. -/
lemma dualInit_none {P : Matrix S S ℝ} {π α : S → ℝ}
    (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) :
    dualInit P π α none = ENNReal.ofReal (1 - sepDistAt P π α 0) := by
  have hnn : 0 ≤ sepDistAt P π α 0 :=
    (sepDistAt_zero P π α).symm ▸ discreteSepDist_nonneg hα hπ hπ_pos
  have hle : sepDistAt P π α 0 ≤ 1 :=
    (sepDistAt_zero P π α).symm ▸ discreteSepDist_le_one hα.nonneg hπ_pos
  rw [dualInit_apply, ite_eq_right (Option.some_ne_none 0).symm, ite_eq_left rfl,
    max_eq_right hnn, min_eq_right hle]

/-- Intertwining link map $\Lambda_\alpha : \mathrm{Option}\,\mathbb{N} \to S \to \mathbb{R}$
sending `none` to $\pi$ and `some t` to `phiAffine P π α t`. -/
noncomputable def intertwiningKernel (P : Matrix S S ℝ) (π α : S → ℝ) :
    Option ℕ → S → ℝ :=
  intertwineMap P π α

/-- Unfolding formula for `intertwiningKernel`. -/
lemma intertwiningKernel_def (P : Matrix S S ℝ) (π α : S → ℝ) :
    intertwiningKernel P π α = intertwineMap P π α :=
  rfl

/-- Evaluation of `intertwiningKernel` at the cemetery state `none`. -/
@[simp, grind =]
lemma intertwiningKernel_none (P : Matrix S S ℝ) (π α : S → ℝ) :
    intertwiningKernel P π α none = π :=
  rfl

/-- Evaluation of `intertwiningKernel` at an alive state `some t`. -/
@[simp, grind =]
lemma intertwiningKernel_some (P : Matrix S S ℝ) (π α : S → ℝ) (t : ℕ) :
    intertwiningKernel P π α (some t) = phiAffine P π α t :=
  rfl

/-- Every row of `intertwiningKernel P π α` is a probability distribution on $S$. -/
theorem intertwiningKernel_isProbDist {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (u : Option ℕ) :
    IsProbDist (intertwiningKernel P π α u) := by
  rw [intertwiningKernel_def]
  exact intertwineMap_isProbDist hP hα hπ hπ_pos u

/-- Path measure of the Diaconis–Fill pure-birth killed dual chain on `ℕ → Option ℕ` started from
`dualInit P π α` with transition kernel `dualMarkovKernel P π α`. -/
noncomputable def dualPathMeasure (P : Matrix S S ℝ) (π α : S → ℝ) :
    Measure (ℕ → Option ℕ) :=
  TauCeti.Probability.markovChainLaw (dualInit P π α).toMeasure (dualMarkovKernel P π α)

/-- Unfolding formula for `dualPathMeasure`. -/
lemma dualPathMeasure_def (P : Matrix S S ℝ) (π α : S → ℝ) :
    dualPathMeasure P π α =
      TauCeti.Probability.markovChainLaw (dualInit P π α).toMeasure (dualMarkovKernel P π α) :=
  rfl

/-- Probability measure instance for `dualPathMeasure`. -/
instance instIsProbabilityMeasureDualPathMeasure (P : Matrix S S ℝ) (π α : S → ℝ) :
    IsProbabilityMeasure (dualPathMeasure P π α) := by
  rw [dualPathMeasure_def]
  infer_instance

end DualChain

end Papers.arxiv_2409_19246
