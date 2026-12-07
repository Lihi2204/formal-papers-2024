module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v3, https://arxiv.org/abs/2411.08295v3, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.GibbsAveraging
public import PaperLib.Probability.MarkovChain.PermutedMixtureCutoff
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Core Definitions, Isometric Involutions, and Frobenius Projection

Shared definitions and foundational characterizations for Choi–Hird–Wang (`arXiv:2411.08295`),
built on canonical finite-state Markov chain and information-theoretic carriers:
* $\mathcal{P}(\mathcal{X})$ (`FullSupportProbDist`), $\mathcal{I}(\pi)$
  (`IsIsometricInvolution`), $\mathcal{L}(\pi, Q)$ (`IsPiQSelfAdjoint`), and $\Psi(\pi)$
  (`IsEquiProbInvolution`);
* the $\pi$-weighted KL divergence `weightedKLDiv` via Mathlib's `InformationTheory.klDiv` on the
  edge measure $\mu_{\pi, P}(x, y) = \pi(x) P(x, y)$, its left- and right-deformed variants
  `leftDeformedKLDiv` and `rightDeformedKLDiv`, and the KL-divergence Dobrushin coefficient
  `klDobrushinCoeff`;
* the mixtures $\overline{P}_\alpha(Q)$ (`piQMix`), the Frobenius subspace $\mathcal{M}(\pi, Q)$
  (`frobSubspace`) and orthogonal projection $\overline{M}(Q)$ (`frobProj`), and the alternating
  projection sequence $R_n$ (`altProjSeq`).

## Main declarations

* `Papers.arxiv_2411_08295.permMatrix_apply_eq`: entry evaluation
  $Q_\psi(x, y) = \delta_{y = \psi(x)}$ for Mathlib's `Equiv.Perm.permMatrix ℝ`.
* `Papers.arxiv_2411_08295.isIsometricInvolution_and_stochastic_iff_permMatrix`:
  Proposition 2.1 (`prop:characterizIpi`).
* `Papers.arxiv_2411_08295.frobProj_pythagorean`:
  Proposition 2.4 (`prop:projectFrob`).

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Section 2 (`sec:basicdef`, lines 134–187): `FullSupportProbDist`, `IsIsometricInvolution`,
  `IsPiQSelfAdjoint`, `IsEquiProbInvolution`, `weightedKLDiv`, `leftDeformedKLDiv`,
  `rightDeformedKLDiv`.
* Proposition 2.1 (`prop:characterizIpi`, lines 154–162):
  `isIsometricInvolution_and_stochastic_iff_permMatrix`.
* Section 2.1 (`subsec:projectfrob`, lines 256–294) & Proposition 2.4 (`prop:projectFrob`):
  `frobSubspace`, `frobProj`, `frobProj_pythagorean`, `frobProj_unique_minimizer`.
* Definition 3.1 (`def:KLDobrushin`, lines 307–312): `klDobrushinCoeff`.
* Equation (9) (`eq:PbaralphaQ`, lines 379–386): `piQMix`.
* Equation (15) (`eq:Rndef`, lines 606–631): `altProjSeq`, `commonPiQSelfAdjoint`.
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix ENNReal
open Finset Matrix MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory

section CorePredicates

/-- Equi-probability involutive permutation with respect to $\pi$: $\psi \in \Psi(\pi)$, meaning
$\psi(\psi(x)) = x$ and $\pi(x) = \pi(\psi(x))$ for all $x \in S$. -/
def IsEquiProbInvolution {S : Type*} (π : S → ℝ) (ψ : Equiv.Perm S) : Prop :=
  (∀ x : S, ψ (ψ x) = x) ∧ ∀ x : S, π x = π (ψ x)

@[simp]
lemma isEquiProbInvolution_iff {S : Type*} (π : S → ℝ) (ψ : Equiv.Perm S) :
    IsEquiProbInvolution π ψ ↔ (∀ x : S, ψ (ψ x) = x) ∧ ∀ x : S, π x = π (ψ x) := by rfl

/-- Entry formula for Mathlib's permutation matrix `ψ.permMatrix ℝ`:
$Q_\psi(x, y) = \delta_{y = \psi(x)}$. -/
lemma permMatrix_apply_eq {S : Type*} [DecidableEq S] (ψ : Equiv.Perm S) (x y : S) :
    ψ.permMatrix ℝ x y = if y = ψ x then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- The $\ell^2(\pi)$-adjoint of a permutation matrix $Q_\psi$ preserving $\pi$ is
$Q_{\psi^{-1}}$. -/
theorem weightedAdjoint_permMatrix_of_preserves {S : Type*} [DecidableEq S]
    {π : S → ℝ} {ψ : Equiv.Perm S} (hπpos : ∀ x, 0 < π x) (hπ : ∀ x, π x = π (ψ x)) :
    weightedAdjoint π (ψ.permMatrix ℝ) = (ψ⁻¹).permMatrix ℝ := by
  ext x y
  rw [weightedAdjoint_apply, permMatrix_apply_eq, permMatrix_apply_eq]
  split_ifs with h1 h2 h3
  · rw [mul_one, h1, ← hπ y, div_self (hπpos y).ne']
  · exact absurd (by rw [h1]; exact (Equiv.symm_apply_apply ψ y).symm) h2
  · exact absurd (by rw [h3]; exact (Equiv.apply_symm_apply ψ x).symm) h1
  · simp

variable {S : Type*} [Fintype S]

/-- Probability distribution with full support on a finite state space: $\pi \in \mathcal{P}(S)$,
i.e. $\pi$ is a probability distribution with $\pi(x) > 0$ for every $x \in S$. -/
def FullSupportProbDist (π : S → ℝ) : Prop :=
  IsProbDist π ∧ ∀ x : S, 0 < π x

lemma fullSupportProbDist_def (π : S → ℝ) :
    FullSupportProbDist π ↔ IsProbDist π ∧ ∀ x : S, 0 < π x := by rfl

lemma FullSupportProbDist.isProbDist {π : S → ℝ} (hπ : FullSupportProbDist π) :
    IsProbDist π := hπ.1

lemma FullSupportProbDist.pos {π : S → ℝ} (hπ : FullSupportProbDist π) (x : S) :
    0 < π x := hπ.2 x

lemma FullSupportProbDist.nonneg {π : S → ℝ} (hπ : FullSupportProbDist π) (x : S) :
    0 ≤ π x := (hπ.2 x).le

lemma FullSupportProbDist.ne_zero {π : S → ℝ} (hπ : FullSupportProbDist π) (x : S) :
    π x ≠ 0 := (hπ.2 x).ne'

lemma FullSupportProbDist.sum_eq_one {π : S → ℝ} (hπ : FullSupportProbDist π) :
    ∑ x : S, π x = 1 := hπ.1.sum_eq_one

/-- $(\pi, Q)$-self-adjoint transition matrix: $L \in \mathcal{L}(\pi, Q)$, meaning
$L \in \mathcal{S}(\pi)$ and $L^* = Q L Q$. -/
def IsPiQSelfAdjoint (π : S → ℝ) (Q L : Matrix S S ℝ) : Prop :=
  IsStochasticMatrix L ∧ IsStationaryMeasure L π ∧ weightedAdjoint π L = Q * L * Q

@[simp]
lemma isPiQSelfAdjoint_iff (π : S → ℝ) (Q L : Matrix S S ℝ) :
    IsPiQSelfAdjoint π Q L ↔
      IsStochasticMatrix L ∧ IsStationaryMeasure L π ∧ weightedAdjoint π L = Q * L * Q := by
  rfl

variable [DecidableEq S]

/-- Isometric involution matrix with respect to $\pi$: $Q \in \mathcal{I}(\pi)$, meaning
$Q^2 = I$ and $Q^* = Q$ in $\ell^2(\pi)$. -/
def IsIsometricInvolution (π : S → ℝ) (Q : Matrix S S ℝ) : Prop :=
  Q * Q = 1 ∧ weightedAdjoint π Q = Q

@[simp]
lemma isIsometricInvolution_iff (π : S → ℝ) (Q : Matrix S S ℝ) :
    IsIsometricInvolution π Q ↔ Q * Q = 1 ∧ weightedAdjoint π Q = Q := by rfl

/-- Every permutation matrix is row-stochastic. -/
theorem isStochasticMatrix_permMatrix (ψ : Equiv.Perm S) :
    IsStochasticMatrix (ψ.permMatrix ℝ) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [permMatrix_apply_eq]; split_ifs <;> norm_num
  · simp_rw [permMatrix_apply_eq]; simp

/-- A permutation matrix $Q_\psi$ preserves $\pi$ as a stationary distribution whenever
$\pi \circ \psi = \pi$. -/
theorem isStationaryMeasure_permMatrix_of_preserves {π : S → ℝ} {ψ : Equiv.Perm S}
    (hπ : ∀ x : S, π x = π (ψ x)) :
    IsStationaryMeasure (ψ.permMatrix ℝ) π := by
  rw [isStationaryMeasure_iff]
  ext y
  rw [Matrix.vecMul_permMatrix, Function.comp_apply]
  have := hπ (ψ.symm y)
  simpa using this

/-- Left multiplication by $Q_\psi$ permutes rows by $\psi$: $(Q_\psi M)(x, y) = M(\psi(x), y)$. -/
@[simp]
lemma permMatrix_mul_apply (ψ : Equiv.Perm S) (M : Matrix S S ℝ) (x y : S) :
    (ψ.permMatrix ℝ * M) x y = M (ψ x) y := by
  rw [Matrix.mul_apply]
  simp_rw [permMatrix_apply_eq]
  simp

/-- Right multiplication by $Q_\psi$ permutes columns by $\psi^{-1}$:
$(M Q_\psi)(x, y) = M(x, \psi^{-1}(y))$. -/
@[simp]
lemma mul_permMatrix_apply (ψ : Equiv.Perm S) (M : Matrix S S ℝ) (x y : S) :
    (M * ψ.permMatrix ℝ) x y = M x (ψ.symm y) := by
  rw [Matrix.mul_apply]
  simp_rw [permMatrix_apply_eq]
  have hcond : ∀ z : S, (if y = ψ z then (1 : ℝ) else 0) = if z = ψ.symm y then 1 else 0 := by
    intro z; congr 1; exact propext (eq_comm.trans (Equiv.eq_symm_apply ψ).symm)
  simp_rw [hcond]
  simp

/-- Proposition 2.1 (`prop:characterizIpi`): an isometric involution transition matrix with respect
to $\pi \in \mathcal{P}(\mathcal{X})$ is precisely a permutation matrix $Q_\psi$ for an
equi-probability involution $\psi \in \Psi(\pi)$. -/
theorem isIsometricInvolution_and_stochastic_iff_permMatrix {π : S → ℝ}
    (hπ : FullSupportProbDist π) (Q : Matrix S S ℝ) :
    (IsIsometricInvolution π Q ∧ IsStochasticMatrix Q) ↔
      ∃ ψ : Equiv.Perm S, IsEquiProbInvolution π ψ ∧ Q = ψ.permMatrix ℝ := by
  constructor
  · rintro ⟨⟨hQ2, hQadj⟩, hQst⟩
    have hQrev : IsReversibleMeasure Q π :=
      (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos Q).mpr hQadj
    have hEntry : ∀ x y : S, 0 < Q x y → Q y x = 1 ∧ ∀ z : S, z ≠ x → Q y z = 0 := by
      intro x y hxy
      have hzero : ∀ z : S, z ≠ x → Q y z = 0 := by
        intro z hzx
        have hmul : (Q * Q) x z = 0 := by rw [hQ2, Matrix.one_apply_ne (Ne.symm hzx)]
        rw [Matrix.mul_apply] at hmul
        have hle : Q x y * Q y z ≤ ∑ w : S, Q x w * Q w z :=
          single_le_sum (fun w _ ↦ mul_nonneg (hQst.nonneg x w) (hQst.nonneg w z)) (mem_univ y)
        have hnonneg : 0 ≤ Q x y * Q y z := mul_nonneg hxy.le (hQst.nonneg y z)
        have hprod : Q x y * Q y z = 0 := le_antisymm (hle.trans_eq hmul) hnonneg
        exact (mul_eq_zero.mp hprod).resolve_left hxy.ne'
      have hyx : Q y x = 1 := by
        have hsum := hQst.row_sum y
        rw [← add_sum_erase _ _ (mem_univ x)] at hsum
        have hrest : ∑ z ∈ univ.erase x, Q y z = 0 :=
          sum_eq_zero fun z hz ↦ hzero z (mem_erase.mp hz).1
        linarith
      exact ⟨hyx, hzero⟩
    have hex : ∀ x : S, ∃! y : S, Q x y = 1 := by
      intro x
      have hpos_ex : ∃ y : S, 0 < Q x y := by
        by_contra hall
        push Not at hall
        have hsum : ∑ y : S, Q x y = 0 :=
          sum_eq_zero fun y _ ↦ le_antisymm (hall y) (hQst.nonneg x y)
        linarith [hQst.row_sum x]
      obtain ⟨y, hy⟩ := hpos_ex
      have hy1 : Q y x = 1 := (hEntry x y hy).1
      have hxy1 : Q x y = 1 := (hEntry y x (by linarith)).1
      refine ⟨y, hxy1, fun z hz ↦ ?_⟩
      by_contra hzy
      have := (hEntry y x (by linarith)).2 z hzy
      linarith
    choose f hf1 hfunq using hex
    have hfinv : ∀ x : S, f (f x) = x := fun x ↦ by
      have h1 : Q (f x) x = 1 := (hEntry x (f x) (by linarith [hf1 x])).1
      exact (hfunq (f x) x h1).symm
    let ψ : Equiv.Perm S :=
      { toFun := f
        invFun := f
        left_inv := hfinv
        right_inv := hfinv }
    have hQeq : Q = ψ.permMatrix ℝ := by
      ext x y
      rw [permMatrix_apply_eq]
      by_cases hy : y = ψ x
      · subst hy; simpa [ψ] using hf1 x
      · simp only [hy, ↓reduceIte]
        have h1 : Q (f x) x = 1 := (hEntry x (f x) (by linarith [hf1 x])).1
        exact (hEntry (f x) x (by linarith)).2 y (by simpa [ψ] using hy)
    have hπeq : ∀ x : S, π x = π (ψ x) := fun x ↦ by
      have hdb := hQrev x (ψ x)
      have h1 : Q x (ψ x) = 1 := hf1 x
      have h2 : Q (ψ x) x = 1 := (hEntry x (ψ x) (by linarith)).1
      rw [h1, h2, mul_one, mul_one] at hdb
      exact hdb
    exact ⟨ψ, ⟨hfinv, hπeq⟩, hQeq⟩
  · rintro ⟨ψ, ⟨hinv, hπeq⟩, rfl⟩
    have hψinv : ψ⁻¹ = ψ := by
      ext x
      have h1 := hinv (ψ⁻¹ x)
      simpa using h1.symm
    refine ⟨⟨?_, ?_⟩, isStochasticMatrix_permMatrix ψ⟩
    · rw [← Matrix.permMatrix_mul]
      have hmul : ψ * ψ = 1 := by ext x; exact hinv x
      rw [hmul, Matrix.permMatrix_one]
    · rw [weightedAdjoint_permMatrix_of_preserves hπ.pos hπeq, hψinv]

/-- The identity matrix belongs to $\mathcal{I}(\pi) \cap \mathcal{L}$, so this set is nonempty. -/
theorem isIsometricInvolution_one {π : S → ℝ} (hπ : FullSupportProbDist π) :
    IsIsometricInvolution π (1 : Matrix S S ℝ) ∧ IsStochasticMatrix (1 : Matrix S S ℝ) :=
  (isIsometricInvolution_and_stochastic_iff_permMatrix hπ 1).mpr
    ⟨1, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, Matrix.permMatrix_one.symm⟩

/-- The stationary matrix $\Pi$ belongs to $\mathcal{L}(\pi, Q)$ for every
$Q \in \mathcal{I}(\pi) \cap \mathcal{L}$. -/
theorem isPiQSelfAdjoint_stationaryProj {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    IsPiQSelfAdjoint π Q (stationaryProj π) := by
  have hQrev : IsReversibleMeasure Q π :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos Q).mpr hQ.2
  have hQstat : IsStationaryMeasure Q π := hQrev.isStationaryMeasure hQst
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun _ y ↦ hπ.nonneg y, fun _ ↦ by simpa [stationaryProj_apply] using hπ.sum_eq_one⟩
  · rw [isStationaryMeasure_iff]
    ext y
    simp only [Matrix.vecMul, dotProduct, stationaryProj_apply, ← sum_mul, hπ.sum_eq_one, one_mul]
  · rw [weightedAdjoint_stationaryProj hπ.ne_zero]
    ext x y
    have h1 : Q * stationaryProj π = stationaryProj π := by
      ext a b
      simp only [Matrix.mul_apply, stationaryProj_apply, ← sum_mul, hQst.row_sum a, one_mul]
    rw [h1]
    simp only [Matrix.mul_apply, stationaryProj_apply]
    rw [isStationaryMeasure_iff] at hQstat
    simpa [Matrix.vecMul, dotProduct] using (congrFun hQstat y).symm

/-- For $P \in \mathcal{S}(\pi)$ and $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$, the projection
$\overline{P}(Q) = \frac{1}{2}(P + Q P^* Q)$ lies in $\mathcal{L}(\pi, Q)$. -/
theorem isPiQSelfAdjoint_permutedMixture {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P π)
    (hQ : IsIsometricInvolution π Q) (hQst : IsStochasticMatrix Q) :
    IsPiQSelfAdjoint π Q (permutedMixture π Q P) := by
  have hQrev : IsReversibleMeasure Q π :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos Q).mpr hQ.2
  have hQstat : IsStationaryMeasure Q π := hQrev.isStationaryMeasure hQst
  refine ⟨isStochasticMatrix_permutedMixture hπ.pos hP hPstat hQst,
    isStationaryMeasure_permutedMixture hπ.pos hP hPstat hQstat, ?_⟩
  rw [permutedMixture_def]
  have hlin : ∀ (c : ℝ) (A B : Matrix S S ℝ),
      weightedAdjoint π (c • (A + B)) = c • (weightedAdjoint π A + weightedAdjoint π B) := by
    intro c A B; ext x y; simp [weightedAdjoint_apply]; ring
  rw [hlin, weightedAdjoint_mul hπ.ne_zero, weightedAdjoint_mul hπ.ne_zero,
    weightedAdjoint_involutive hπ.ne_zero, hQ.2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hQ2 : Q * Q = 1 := hQ.1
  calc (1 / 2 : ℝ) • (weightedAdjoint π P + Q * (P * Q))
      = (1 / 2 : ℝ) • (Q * (P * Q) + weightedAdjoint π P) := by rw [add_comm]
    _ = (1 / 2 : ℝ) • (Q * (P * Q) + Q * (Q * (weightedAdjoint π P * (Q * Q)))) := by
          simp [hQ2, ← Matrix.mul_assoc]

end CorePredicates

section MixturesAndFrobenius

variable {S : Type*} [Fintype S]

/-- Mixture transition matrix $\overline{P}_\alpha(Q) = \alpha P + (1 - \alpha) Q P Q$ for
$\alpha \in [0, 1]$ (Equation \eqref{eq:PbaralphaQ}). -/
noncomputable def piQMix (α : ℝ) (Q P : Matrix S S ℝ) : Matrix S S ℝ :=
  α • P + (1 - α) • (Q * P * Q)

lemma piQMix_def (α : ℝ) (Q P : Matrix S S ℝ) :
    piQMix α Q P = α • P + (1 - α) • (Q * P * Q) := by rfl

@[simp]
lemma piQMix_apply (α : ℝ) (Q P : Matrix S S ℝ) (x y : S) :
    piQMix α Q P x y = α * P x y + (1 - α) * (Q * P * Q) x y := by
  simp [piQMix_def]

/-- When $P$ is $\pi$-reversible, $\overline{P}_{1/2}(Q) = \overline{P}(Q)$. -/
theorem piQMix_half_eq_permutedMixture {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : ∀ x, 0 < π x) (hrev : IsReversibleMeasure P π) :
    piQMix (1 / 2 : ℝ) Q P = permutedMixture π Q P := by
  rw [piQMix_def, permutedMixture_def,
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ P).mp hrev, smul_add]
  norm_num

/-- The subspace $\mathcal{M}(\pi, Q) = \{M \in \mathcal{M} \mid M = Q M Q\}$ of matrices
invariant under conjugation by $Q$. -/
def frobSubspace (Q : Matrix S S ℝ) : Submodule ℝ (Matrix S S ℝ) where
  carrier := {M : Matrix S S ℝ | M = Q * M * Q}
  add_mem' {A B} hA hB := by
    change A + B = Q * (A + B) * Q
    rw [Matrix.mul_add, Matrix.add_mul, ← hA, ← hB]
  zero_mem' := by change (0 : Matrix S S ℝ) = Q * 0 * Q; simp
  smul_mem' c A hA := by
    change c • A = Q * (c • A) * Q
    rw [Matrix.mul_smul, Matrix.smul_mul, ← hA]

@[simp]
lemma mem_frobSubspace_iff (Q M : Matrix S S ℝ) :
    M ∈ frobSubspace Q ↔ M = Q * M * Q := by rfl

/-- The Frobenius orthogonal projection $\overline{M}(Q) = \frac{1}{2}(M + Q M Q)$ onto
$\mathcal{M}(\pi, Q)$. -/
noncomputable def frobProj (Q M : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 / 2 : ℝ) • (M + Q * M * Q)

lemma frobProj_def (Q M : Matrix S S ℝ) :
    frobProj Q M = (1 / 2 : ℝ) • (M + Q * M * Q) := by rfl

@[simp]
lemma frobProj_apply (Q M : Matrix S S ℝ) (x y : S) :
    frobProj Q M x y = (1 / 2 : ℝ) * (M x y + (Q * M * Q) x y) := by
  simp [frobProj_def]

variable [DecidableEq S]

/-- Equation \eqref{eq:Pbarbar}: for $P \in \mathcal{L}(\pi)$ and $Q \in \mathcal{I}(\pi)$,
$\overline{\overline{P}_\alpha(Q)}(Q) = \overline{P}(Q)$. -/
theorem permutedMixture_piQMix {π : S → ℝ} {Q P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hrev : IsReversibleMeasure P π)
    (hQ : IsIsometricInvolution π Q) (α : ℝ) :
    permutedMixture π Q (piQMix α Q P) = permutedMixture π Q P := by
  have hPadj : weightedAdjoint π P = P :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos P).mp hrev
  have hQPQadj : weightedAdjoint π (Q * P * Q) = Q * P * Q := by
    rw [weightedAdjoint_mul hπ.ne_zero, weightedAdjoint_mul hπ.ne_zero, hPadj, hQ.2,
      Matrix.mul_assoc]
  have hMixAdj : weightedAdjoint π (piQMix α Q P) = piQMix α Q P := by
    ext x y
    simp only [piQMix_def, weightedAdjoint_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 := congrFun (congrFun hPadj x) y
    have h2 := congrFun (congrFun hQPQadj x) y
    simp only [weightedAdjoint_apply] at h1 h2
    calc π y / π x * (α * P y x + (1 - α) * (Q * P * Q) y x)
        = α * (π y / π x * P y x) + (1 - α) * (π y / π x * (Q * P * Q) y x) := by ring
      _ = α * P x y + (1 - α) * (Q * P * Q) x y := by rw [h1, h2]
  have hQ2 : Q * (Q * P * Q) * Q = P := by
    calc Q * (Q * P * Q) * Q = (Q * Q) * P * (Q * Q) := by simp [Matrix.mul_assoc]
      _ = P := by rw [hQ.1, Matrix.one_mul, Matrix.mul_one]
  rw [permutedMixture_def, hMixAdj, permutedMixture_def, hPadj, piQMix_def]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, hQ2]
  ext x y
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- For $Q^2 = I$, $\overline{M}(Q) \in \mathcal{M}(\pi, Q)$. -/
theorem frobProj_mem_frobSubspace {Q : Matrix S S ℝ} (hQ2 : Q * Q = 1) (M : Matrix S S ℝ) :
    frobProj Q M ∈ frobSubspace Q := by
  rw [mem_frobSubspace_iff, frobProj_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.add_mul]
  have h : Q * (Q * M * Q) * Q = M := by
    calc Q * (Q * M * Q) * Q = (Q * Q) * M * (Q * Q) := by simp [Matrix.mul_assoc]
      _ = M := by rw [hQ2, Matrix.one_mul, Matrix.mul_one]
  rw [h, add_comm]

/-- Idempotence of the Frobenius projection: $\overline{\overline{M}(Q)}(Q) = \overline{M}(Q)$. -/
theorem frobProj_idem {Q : Matrix S S ℝ} (hQ2 : Q * Q = 1) (M : Matrix S S ℝ) :
    frobProj Q (frobProj Q M) = frobProj Q M := by
  have hmem := (mem_frobSubspace_iff Q _).mp (frobProj_mem_frobSubspace hQ2 M)
  rw [frobProj_def, ← hmem]
  ext x y; simp; ring

/-- Self-adjointness of `frobProj Q` with respect to `weightedFrobeniusInner π`. -/
theorem weightedFrobeniusInner_frobProj_left {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q) (M N : Matrix S S ℝ) :
    weightedFrobeniusInner π (frobProj Q M) N = weightedFrobeniusInner π M (frobProj Q N) := by
  rw [frobProj_def, frobProj_def, weightedFrobeniusInner_smul_left,
    weightedFrobeniusInner_add_left, weightedFrobeniusInner_smul_right,
    weightedFrobeniusInner_add_right]
  congr 1; congr 1
  rw [weightedFrobeniusInner_eq_trace_weightedAdjoint_mul,
    weightedFrobeniusInner_eq_trace_weightedAdjoint_mul,
    weightedAdjoint_mul hπ.ne_zero, weightedAdjoint_mul hπ.ne_zero, hQ.2]
  calc (Q * (weightedAdjoint π M * Q) * N).trace
      = (Q * (weightedAdjoint π M * Q * N)).trace := by simp [Matrix.mul_assoc]
    _ = (weightedAdjoint π M * Q * N * Q).trace := Matrix.trace_mul_comm _ _
    _ = (weightedAdjoint π M * (Q * N * Q)).trace := by simp [Matrix.mul_assoc]

/-- Proposition 2.4 (`prop:projectFrob`): Pythagorean identity under the $\pi$-weighted
squared-Frobenius norm for $M \in \mathcal{M}$, $Q \in \mathcal{I}(\pi)$, and
$N \in \mathcal{M}(\pi, Q)$. -/
theorem frobProj_pythagorean {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (M : Matrix S S ℝ) {N : Matrix S S ℝ} (hN : N ∈ frobSubspace Q) :
    weightedFrobeniusNormSq π (M - N) =
      weightedFrobeniusNormSq π (M - frobProj Q M) +
      weightedFrobeniusNormSq π (frobProj Q M - N) := by
  set A := M - frobProj Q M
  set B := frobProj Q M - N
  have hMN : M - N = A + B := by simp [A, B]
  have horth : weightedFrobeniusInner π A B = 0 := by
    have hBmem : B ∈ frobSubspace Q :=
      Submodule.sub_mem _ (frobProj_mem_frobSubspace hQ.1 M) hN
    have hBf : frobProj Q B = B := by
      rw [frobProj_def, ← (mem_frobSubspace_iff Q B).mp hBmem]
      ext x y; simp; ring
    have hA_eq : weightedFrobeniusInner π A B =
        weightedFrobeniusInner π M B - weightedFrobeniusInner π (frobProj Q M) B := by
      have hsub : A = M + (-1 : ℝ) • frobProj Q M := by
        simp [A, sub_eq_add_neg]
      rw [hsub, weightedFrobeniusInner_add_left, weightedFrobeniusInner_smul_left]
      ring
    rw [hA_eq, weightedFrobeniusInner_frobProj_left hπ hQ M B, hBf, sub_self]
  rw [hMN, weightedFrobeniusNormSq_def, weightedFrobeniusInner_add_left,
    weightedFrobeniusInner_add_right, weightedFrobeniusInner_add_right,
    weightedFrobeniusInner_comm π B A, horth,
    ← weightedFrobeniusNormSq_def, ← weightedFrobeniusNormSq_def]
  ring

/-- Uniqueness of the squared-Frobenius projection onto $\mathcal{M}(\pi, Q)$
(Proposition 2.4, `prop:projectFrob`). -/
theorem frobProj_unique_minimizer {π : S → ℝ} {Q : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hQ : IsIsometricInvolution π Q)
    (M : Matrix S S ℝ) {N : Matrix S S ℝ} (hN : N ∈ frobSubspace Q) :
    weightedFrobeniusNormSq π (M - frobProj Q M) ≤ weightedFrobeniusNormSq π (M - N) ∧
      (weightedFrobeniusNormSq π (M - frobProj Q M) = weightedFrobeniusNormSq π (M - N) ↔
        N = frobProj Q M) := by
  have hpyth := frobProj_pythagorean hπ hQ M hN
  have hnn : 0 ≤ weightedFrobeniusNormSq π (frobProj Q M - N) :=
    weightedFrobeniusNormSq_nonneg hπ.pos _
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : weightedFrobeniusNormSq π (frobProj Q M - N) = 0 := by linarith
    have hsub : frobProj Q M - N = 0 :=
      (weightedFrobeniusNormSq_eq_zero_iff hπ.pos _).mp h0
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl; rfl

end MixturesAndFrobenius

section WeightedKLDiv

/-- Discrete edge measure $\mu_{\pi, P}(x, y) = \pi(x) P(x, y)$ on `S × S` equipped with the
discrete measurable space `⊤`. -/
noncomputable def edgeMeasure {S : Type*} (π : S → ℝ) (P : Matrix S S ℝ) : @Measure (S × S) ⊤ :=
  let _ : MeasurableSpace (S × S) := ⊤
  Measure.count.withDensity fun p : S × S ↦ ENNReal.ofReal (π p.1 * P p.1 p.2)

/-- The $\pi$-weighted Kullback–Leibler divergence $D^\pi_{KL}(P \| L)$ defined via Mathlib's
`InformationTheory.klDiv` on the edge measures $\mu_{\pi, P}$ and $\mu_{\pi, L}$ on $S \times S$. -/
noncomputable def weightedKLDiv {S : Type*} (π : S → ℝ) (P L : Matrix S S ℝ) : ℝ≥0∞ :=
  let _ : MeasurableSpace (S × S) := ⊤
  InformationTheory.klDiv (edgeMeasure π P) (edgeMeasure π L)

lemma weightedKLDiv_def {S : Type*} (π : S → ℝ) (P L : Matrix S S ℝ) :
    weightedKLDiv π P L =
      @InformationTheory.klDiv (S × S) ⊤ (edgeMeasure π P) (edgeMeasure π L) := by rfl

lemma edgeMeasure_apply_singleton {S : Type*} (π : S → ℝ) (P : Matrix S S ℝ) (p : S × S) :
    edgeMeasure π P {p} = ENNReal.ofReal (π p.1 * P p.1 p.2) := by
  let _ : MeasurableSpace (S × S) := ⊤
  have _ : MeasurableSingletonClass (S × S) := ⟨fun _ ↦ trivial⟩
  have hm : @MeasurableSet (S × S) ⊤ {p} := trivial
  rw [edgeMeasure, withDensity_apply _ hm, Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac, Measure.count_singleton', smul_eq_mul, one_mul]
  exact hm

variable {S : Type*} [Fintype S]

/-- When $\pi \in \mathcal{P}(S)$ and $P \in \mathcal{L}$, `edgeMeasure π P` is a probability
measure on $S \times S$. -/
theorem isProbabilityMeasure_edgeMeasure {π : S → ℝ} {P : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) :
    @IsProbabilityMeasure (S × S) ⊤ (edgeMeasure π P) := by
  let _ : MeasurableSpace (S × S) := ⊤
  have _ : MeasurableSingletonClass (S × S) := ⟨fun _ ↦ trivial⟩
  refine ⟨?_⟩
  rw [edgeMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_count, tsum_fintype]
  have hsum : ∑ p : S × S, ENNReal.ofReal (π p.1 * P p.1 p.2) =
      ENNReal.ofReal (∑ p : S × S, π p.1 * P p.1 p.2) :=
    (ENNReal.ofReal_sum_of_nonneg fun p _ ↦ mul_nonneg (hπ.nonneg p.1) (hP.nonneg p.1 p.2)).symm
  rw [hsum, Fintype.sum_prod_type]
  have hval : ∑ x : S, ∑ y : S, π x * P x y = 1 := by
    simp_rw [← mul_sum, hP.row_sum, mul_one]
    exact hπ.sum_eq_one
  rw [hval, ENNReal.ofReal_one]

/-- Support characterization of absolute continuity for edge measures. -/
theorem edgeMeasure_absolutelyContinuous_iff {π : S → ℝ} {P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L) :
    @Measure.AbsolutelyContinuous (S × S) ⊤ (edgeMeasure π P) (edgeMeasure π L) ↔
      ∀ x y : S, L x y = 0 → P x y = 0 := by
  let _ : MeasurableSpace (S × S) := ⊤
  have _ : MeasurableSingletonClass (S × S) := ⟨fun _ ↦ trivial⟩
  constructor
  · intro hac x y hLxy
    have hL0 : edgeMeasure π L {(x, y)} = 0 := by
      rw [edgeMeasure_apply_singleton, hLxy, mul_zero, ENNReal.ofReal_zero]
    have hP0 : edgeMeasure π P {(x, y)} = 0 := hac hL0
    rw [edgeMeasure_apply_singleton, ENNReal.ofReal_eq_zero] at hP0
    have hnn : 0 ≤ π x * P x y := mul_nonneg (hπ.nonneg x) (hP.nonneg x y)
    have h0 : π x * P x y = 0 := le_antisymm hP0 hnn
    exact (mul_eq_zero.mp h0).resolve_left (hπ.ne_zero x)
  · intro hsupp s hsL
    have hzero : ∀ p ∈ s, edgeMeasure π P {p} = 0 := by
      intro p hp
      have hLp : edgeMeasure π L {p} = 0 :=
        le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr hp)).trans_eq hsL)
          (bot_le)
      rw [edgeMeasure_apply_singleton, ENNReal.ofReal_eq_zero] at hLp
      have hLnn : 0 ≤ π p.1 * L p.1 p.2 := mul_nonneg (hπ.nonneg p.1) (hL.nonneg p.1 p.2)
      have hL0 : L p.1 p.2 = 0 :=
        (mul_eq_zero.mp (le_antisymm hLp hLnn)).resolve_left (hπ.ne_zero p.1)
      rw [edgeMeasure_apply_singleton, hsupp p.1 p.2 hL0, mul_zero, ENNReal.ofReal_zero]
    have hm : @MeasurableSet (S × S) ⊤ s := trivial
    rw [← Measure.sum_smul_dirac (edgeMeasure π P), Measure.sum_apply _ hm, tsum_eq_zero_iff]
    intro p
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm]
    by_cases hp : p ∈ s
    · simp [hzero p hp]
    · simp [Set.indicator_of_notMem hp]

/-- Explicit finite-sum formula for `weightedKLDiv` under absolute continuity ($P \ll L$). -/
theorem weightedKLDiv_eq_ofReal_sum {π : S → ℝ} {P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L)
    (hsupp : ∀ x y : S, L x y = 0 → P x y = 0) :
    weightedKLDiv π P L =
      ENNReal.ofReal (∑ x : S, π x * ∑ y : S, P x y * Real.log (P x y / L x y)) := by
  let _ : MeasurableSpace (S × S) := ⊤
  have _ : MeasurableSingletonClass (S × S) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (edgeMeasure π P) := isProbabilityMeasure_edgeMeasure hπ hP
  have _ : IsProbabilityMeasure (edgeMeasure π L) := isProbabilityMeasure_edgeMeasure hπ hL
  have hac : edgeMeasure π P ≪ edgeMeasure π L :=
    (edgeMeasure_absolutelyContinuous_iff hπ hP hL).mpr hsupp
  rw [weightedKLDiv_def, InformationTheory.klDiv_of_ac_of_integrable hac
    (Integrable.of_finite)]
  have huniv : (edgeMeasure π L).real Set.univ = 1 ∧ (edgeMeasure π P).real Set.univ = 1 := by
    simp [Measure.real]
  rw [huniv.1, huniv.2, add_sub_cancel_right]
  congr 1
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, edgeMeasure_apply_singleton,
    ENNReal.toReal_ofReal (mul_nonneg (hπ.nonneg x) (hP.nonneg x y)), smul_eq_mul]
  by_cases hPxy : P x y = 0
  · simp [hPxy]
  · have hLxy : L x y ≠ 0 := fun h ↦ hPxy (hsupp x y h)
    have hLpos : 0 < L x y := lt_of_le_of_ne (hL.nonneg x y) (Ne.symm hLxy)
    have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hPxy)
    have hrn : (edgeMeasure π P).rnDeriv (edgeMeasure π L) (x, y) =
        ENNReal.ofReal (P x y / L x y) := by
      have hmul := Measure.setLIntegral_rnDeriv hac (s := {(x, y)})
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
        edgeMeasure_apply_singleton, edgeMeasure_apply_singleton, smul_eq_mul] at hmul
      have hne0 : ENNReal.ofReal (π x * L x y) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (mul_pos (hπ.pos x) hLpos)).ne'
      have hnetop : ENNReal.ofReal (π x * L x y) ≠ ⊤ := ENNReal.ofReal_ne_top
      have heq : ENNReal.ofReal (π x * L x y) *
          (edgeMeasure π P).rnDeriv (edgeMeasure π L) (x, y) =
          ENNReal.ofReal (π x * L x y) * ENNReal.ofReal (P x y / L x y) := by
        rw [hmul, ← ENNReal.ofReal_mul (mul_nonneg (hπ.nonneg x) hLpos.le)]
        congr 1; field_simp [hLxy]
      exact (ENNReal.mul_right_inj hne0 hnetop).mp heq
    rw [MeasureTheory.llr_def]
    dsimp only
    rw [hrn, ENNReal.toReal_ofReal (div_nonneg hPpos.le hLpos.le)]
    ring

/-- If $L(x, y) = 0$ and $P(x, y) \ne 0$, then $D^\pi_{KL}(P \| L) = \infty$. -/
theorem weightedKLDiv_eq_top_of_not_supp {π : S → ℝ} {P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L)
    (hnsupp : ¬ ∀ x y : S, L x y = 0 → P x y = 0) :
    weightedKLDiv π P L = ⊤ := by
  let _ : MeasurableSpace (S × S) := ⊤
  rw [weightedKLDiv_def, InformationTheory.klDiv_of_not_ac]
  rwa [edgeMeasure_absolutelyContinuous_iff hπ hP hL]

/-- $D^\pi_{KL}(P \| L) = 0$ if and only if $P = L$ for $P, L \in \mathcal{L}$ and
$\pi \in \mathcal{P}(S)$. -/
theorem weightedKLDiv_eq_zero_iff {π : S → ℝ} {P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L) :
    weightedKLDiv π P L = 0 ↔ P = L := by
  let _ : MeasurableSpace (S × S) := ⊤
  have _ : IsProbabilityMeasure (edgeMeasure π P) := isProbabilityMeasure_edgeMeasure hπ hP
  have _ : IsProbabilityMeasure (edgeMeasure π L) := isProbabilityMeasure_edgeMeasure hπ hL
  rw [weightedKLDiv_def, InformationTheory.klDiv_eq_zero_iff]
  constructor
  · intro h
    ext x y
    have hxy := congrArg (fun μ : Measure (S × S) ↦ μ {(x, y)}) h
    rw [edgeMeasure_apply_singleton, edgeMeasure_apply_singleton,
      ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (hπ.nonneg x) (hP.nonneg x y))
        (mul_nonneg (hπ.nonneg x) (hL.nonneg x y))] at hxy
    exact mul_left_cancel₀ (hπ.ne_zero x) hxy
  · rintro rfl; rfl

/-- $Q$-left-deformed KL divergence ${}^Q D_{KL}(P \| L) := D^\pi_{KL}(QP \| QL)$
(Definition 2.1). -/
noncomputable def leftDeformedKLDiv (π : S → ℝ) (Q P L : Matrix S S ℝ) : ℝ≥0∞ :=
  weightedKLDiv π (Q * P) (Q * L)

lemma leftDeformedKLDiv_def (π : S → ℝ) (Q P L : Matrix S S ℝ) :
    leftDeformedKLDiv π Q P L = weightedKLDiv π (Q * P) (Q * L) := by rfl

/-- $Q$-right-deformed KL divergence $D^Q_{KL}(P \| L) := D^\pi_{KL}(PQ \| LQ)$
(Definition 2.1). -/
noncomputable def rightDeformedKLDiv (π : S → ℝ) (Q P L : Matrix S S ℝ) : ℝ≥0∞ :=
  weightedKLDiv π (P * Q) (L * Q)

lemma rightDeformedKLDiv_def (π : S → ℝ) (Q P L : Matrix S S ℝ) :
    rightDeformedKLDiv π Q P L = weightedKLDiv π (P * Q) (L * Q) := by rfl

/-- Definition 3.1 (`def:KLDobrushin`): the KL-divergence Dobrushin coefficient
$c_{KL}(P) = \sup \{ D^\pi_{KL}(MP \| NP) / D^\pi_{KL}(M \| N) \mid M, N \in \mathcal{S}(\pi),
M \ne N, D^\pi_{KL}(M \| N) < \infty \}$. -/
noncomputable def klDobrushinCoeff (π : S → ℝ) (P : Matrix S S ℝ) : ℝ :=
  sSup {r : ℝ | ∃ M N : Matrix S S ℝ,
    IsStochasticMatrix M ∧ IsStationaryMeasure M π ∧
    IsStochasticMatrix N ∧ IsStationaryMeasure N π ∧
    M ≠ N ∧ weightedKLDiv π M N ≠ ⊤ ∧
    r = (weightedKLDiv π (M * P) (N * P) / weightedKLDiv π M N).toReal}

lemma klDobrushinCoeff_def (π : S → ℝ) (P : Matrix S S ℝ) :
    klDobrushinCoeff π P =
      sSup {r : ℝ | ∃ M N : Matrix S S ℝ,
        IsStochasticMatrix M ∧ IsStationaryMeasure M π ∧
        IsStochasticMatrix N ∧ IsStationaryMeasure N π ∧
        M ≠ N ∧ weightedKLDiv π M N ≠ ⊤ ∧
        r = (weightedKLDiv π (M * P) (N * P) / weightedKLDiv π M N).toReal} := by rfl

end WeightedKLDiv

section AlternatingProjectionsDef

variable {S : Type*} [Fintype S]

/-- Cyclic alternating projection sequence $(R_n)_{n \ge 0}$ defined in Equation \eqref{eq:Rndef}:
$R_0 = P$ and $R_{n+1} = \overline{R_n}(Q_{n \bmod m})$. -/
noncomputable def altProjSeq (π : S → ℝ) {m : ℕ} (hm : 0 < m)
    (Qs : Fin m → Matrix S S ℝ) (P : Matrix S S ℝ) : ℕ → Matrix S S ℝ
  | 0 => P
  | n + 1 => permutedMixture π (Qs ⟨n % m, Nat.mod_lt n hm⟩) (altProjSeq π hm Qs P n)

@[simp]
lemma altProjSeq_zero (π : S → ℝ) {m : ℕ} (hm : 0 < m)
    (Qs : Fin m → Matrix S S ℝ) (P : Matrix S S ℝ) :
    altProjSeq π hm Qs P 0 = P := by rfl

@[simp]
lemma altProjSeq_succ (π : S → ℝ) {m : ℕ} (hm : 0 < m)
    (Qs : Fin m → Matrix S S ℝ) (P : Matrix S S ℝ) (n : ℕ) :
    altProjSeq π hm Qs P (n + 1) =
      permutedMixture π (Qs ⟨n % m, Nat.mod_lt n hm⟩) (altProjSeq π hm Qs P n) := by rfl

/-- Intersection $\mathcal{E} = \bigcap_{k=0}^{m-1} \mathcal{L}(\pi, Q_k)$ of the
$(\pi, Q_k)$-self-adjoint transition matrix sets. -/
def commonPiQSelfAdjoint (π : S → ℝ) {m : ℕ} (Qs : Fin m → Matrix S S ℝ) :
    Set (Matrix S S ℝ) :=
  {E : Matrix S S ℝ | ∀ k : Fin m, IsPiQSelfAdjoint π (Qs k) E}

@[simp]
lemma mem_commonPiQSelfAdjoint_iff (π : S → ℝ) {m : ℕ} (Qs : Fin m → Matrix S S ℝ)
    (E : Matrix S S ℝ) :
    E ∈ commonPiQSelfAdjoint π Qs ↔ ∀ k : Fin m, IsPiQSelfAdjoint π (Qs k) E := by rfl

end AlternatingProjectionsDef

end Papers.arxiv_2411_08295
