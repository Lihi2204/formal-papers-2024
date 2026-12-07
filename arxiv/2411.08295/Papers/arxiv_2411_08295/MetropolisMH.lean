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

public import Papers.arxiv_2411_08295.Defs
public import PaperLib.Probability.MarkovChain.DisjointDecomposition
public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Application to Metropolis–Hastings and Critical Height

Formalization of Section 7 (`sec:MH`) of Choi–Hird–Wang (`arXiv:2411.08295`), proved under
standard Lean axioms:
* Gibbs distributions $\pi_\beta$, Metropolis–Hastings transition matrices $P_\beta(N, H)$,
  and the modified-proposal mixture identity (Equation (19));
* proposal paths, path elevation, minimax elevation, and critical height $h(P_\beta)$;
* a direct proof of the Holley–Stroock spectral gap bounds [HS88, Lemmas 2.3 and 2.7] and the
  logarithmic asymptotics $-\lim_{\beta \to \infty} \beta^{-1} \ln \gamma(P_\beta) = h(P_\beta)$;
* Proposition 7.1 (`prop:criticalh`) on similarity invariance and optimality of $\alpha = 1/2$
  for critical height.

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Section 6.2 (lines 1119–1123): `gibbsDist`, `fullSupportProbDist_gibbsDist`.
* Section 7 (`sec:MH`, lines 1149–1185): `mhMatrix`, `piQMix_mhMatrix_eq` (Equation (19)),
  `IsProposalPath`, `pathElev`, `minimaxElev`, `criticalHeight`,
  `holley_stroock_spectralGap_bounds`, `tendsto_neg_div_log_spectralGap_mhMatrix`.
* Proposition 7.1 (`prop:criticalh`, lines 1188–1204, proof lines 1779–1811):
  `criticalHeight_conj_eq`, `criticalHeight_piQMix_le`, `isLeast_criticalHeight_piQMix`.
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix Topology
open Filter Finset Matrix ProbabilityTheory PaperLib.ProbabilityTheory

section GibbsAndMH

private lemma exp_mul_min_one_exp {S : Type*} (H : S → ℝ) (β : ℝ) (x y : S) :
    Real.exp (-β * H x) * min 1 (Real.exp (β * (H x - H y))) =
      min (Real.exp (-β * H x)) (Real.exp (-β * H y)) := by
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, ← Real.exp_add]; congr 2; ring

variable {S : Type*} [Fintype S]

/-- The Gibbs distribution $\pi_\beta(x) = e^{-\beta H(x)} / \sum_z e^{-\beta H(z)}$ associated
with Hamiltonian $H : S \to \mathbb{R}$ at inverse temperature $\beta \in \mathbb{R}$. -/
noncomputable def gibbsDist (H : S → ℝ) (β : ℝ) (x : S) : ℝ :=
  Real.exp (-β * H x) / ∑ z : S, Real.exp (-β * H z)

lemma gibbsDist_def (H : S → ℝ) (β : ℝ) :
    gibbsDist H β = fun x ↦ Real.exp (-β * H x) / ∑ z : S, Real.exp (-β * H z) := by rfl

@[simp]
lemma gibbsDist_apply (H : S → ℝ) (β : ℝ) (x : S) :
    gibbsDist H β x = Real.exp (-β * H x) / ∑ z : S, Real.exp (-β * H z) := by rfl

private lemma gibbsPartition_pos [Nonempty S] (H : S → ℝ) (β : ℝ) :
    0 < ∑ z : S, Real.exp (-β * H z) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- The Gibbs distribution has strictly positive probability at every state. -/
theorem gibbsDist_pos [Nonempty S] (H : S → ℝ) (β : ℝ) (x : S) : 0 < gibbsDist H β x :=
  div_pos (Real.exp_pos _) (gibbsPartition_pos H β)

/-- The Gibbs distribution $\pi_\beta$ belongs to $\mathcal{P}(S)$ on any nonempty finite state
space. -/
theorem fullSupportProbDist_gibbsDist [Nonempty S] (H : S → ℝ) (β : ℝ) :
    FullSupportProbDist (gibbsDist H β) := by
  rw [fullSupportProbDist_def]
  refine ⟨⟨fun x ↦ (gibbsDist_pos H β x).le, ?_⟩, gibbsDist_pos H β⟩
  simp_rw [gibbsDist_apply, ← Finset.sum_div]; exact div_self (gibbsPartition_pos H β).ne'

/-- At positive inverse temperature $\beta > 0$, $\pi_\beta(x) = \pi_\beta(y)$ if and only if
$H(x) = H(y)$. -/
theorem gibbsDist_eq_iff [Nonempty S] {H : S → ℝ} {β : ℝ} (hβ : 0 < β) (x y : S) :
    gibbsDist H β x = gibbsDist H β y ↔ H x = H y := by
  simp only [gibbsDist_apply, div_left_inj₀ (gibbsPartition_pos H β).ne', Real.exp_eq_exp]
  exact ⟨fun h ↦ mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne') h, fun h ↦ by rw [h]⟩

/-- Any involutive permutation preserving $H$ is an equi-probability involution for $\pi_\beta$ at
every inverse temperature $\beta$. -/
theorem isEquiProbInvolution_gibbsDist_of_eq {H : S → ℝ} {ψ : Equiv.Perm S}
    (hinv : ∀ x : S, ψ (ψ x) = x) (hH : ∀ x : S, H (ψ x) = H x) (β : ℝ) :
    IsEquiProbInvolution (gibbsDist H β) ψ :=
  (isEquiProbInvolution_iff _ _).mpr ⟨hinv, fun x ↦ by simp [gibbsDist_apply, hH x]⟩

/-- For $\beta > 0$, $\psi \in \Psi(\pi_\beta)$ if and only if $\psi$ is an involution preserving
the Hamiltonian $H$. -/
theorem isEquiProbInvolution_gibbsDist_iff [Nonempty S] {H : S → ℝ} {β : ℝ} (hβ : 0 < β)
    (ψ : Equiv.Perm S) :
    IsEquiProbInvolution (gibbsDist H β) ψ ↔
      (∀ x : S, ψ (ψ x) = x) ∧ ∀ x : S, H (ψ x) = H x := by
  rw [isEquiProbInvolution_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x ↦ ((gibbsDist_eq_iff hβ x (ψ x)).mp (h2 x)).symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun x ↦ (gibbsDist_eq_iff hβ x (ψ x)).mpr (h2 x).symm⟩⟩

variable [DecidableEq S]

private lemma perm_of_isIsometricInvolution_gibbs [Nonempty S] {H : S → ℝ} {β : ℝ} (hβ : 0 < β)
    {Q : Matrix S S ℝ} (hQ : IsIsometricInvolution (gibbsDist H β) Q)
    (hQst : IsStochasticMatrix Q) :
    ∃ ψ : Equiv.Perm S, Q = ψ.permMatrix ℝ ∧ (∀ x, ψ (ψ x) = x) ∧ ∀ x, H (ψ x) = H x := by
  obtain ⟨ψ, hψ, rfl⟩ := (isIsometricInvolution_and_stochastic_iff_permMatrix
    (fullSupportProbDist_gibbsDist H β) Q).mp ⟨hQ, hQst⟩
  obtain ⟨hinv, hH⟩ := (isEquiProbInvolution_gibbsDist_iff hβ ψ).mp hψ
  exact ⟨ψ, rfl, hinv, hH⟩

/-- The Metropolis–Hastings transition matrix $P_\beta(N, H)$ with proposal $N$, Hamiltonian $H$,
and inverse temperature $\beta$. -/
noncomputable def mhMatrix (N : Matrix S S ℝ) (H : S → ℝ) (β : ℝ) : Matrix S S ℝ :=
  Matrix.of fun x y ↦
    if x = y then 1 - ∑ z ∈ univ.erase x, N x z * min 1 (Real.exp (β * (H x - H z)))
    else N x y * min 1 (Real.exp (β * (H x - H y)))

lemma mhMatrix_def (N : Matrix S S ℝ) (H : S → ℝ) (β : ℝ) :
    mhMatrix N H β = Matrix.of fun x y ↦
      if x = y then 1 - ∑ z ∈ univ.erase x, N x z * min 1 (Real.exp (β * (H x - H z)))
      else N x y * min 1 (Real.exp (β * (H x - H y))) := by rfl

@[simp]
lemma mhMatrix_apply (N : Matrix S S ℝ) (H : S → ℝ) (β : ℝ) (x y : S) :
    mhMatrix N H β x y =
      if x = y then 1 - ∑ z ∈ univ.erase x, N x z * min 1 (Real.exp (β * (H x - H z)))
      else N x y * min 1 (Real.exp (β * (H x - H y))) := by rfl

lemma mhMatrix_apply_of_ne (N : Matrix S S ℝ) (H : S → ℝ) (β : ℝ) {x y : S} (hxy : x ≠ y) :
    mhMatrix N H β x y = N x y * min 1 (Real.exp (β * (H x - H y))) := by
  simp [mhMatrix_apply, hxy]

lemma mhMatrix_apply_self (N : Matrix S S ℝ) (H : S → ℝ) (β : ℝ) (x : S) :
    mhMatrix N H β x x = 1 - ∑ z ∈ univ.erase x, N x z * min 1 (Real.exp (β * (H x - H z))) := by
  simp [mhMatrix_apply]

/-- For $\beta \ge 0$ and $x \ne y$, the off-diagonal Metropolis–Hastings entry equals
$N(x, y) e^{-\beta (H(y) - H(x))_+}$. -/
theorem mhMatrix_apply_of_ne_eq_exp_max (N : Matrix S S ℝ) (H : S → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {x y : S} (hxy : x ≠ y) :
    mhMatrix N H β x y = N x y * Real.exp (-β * max 0 (H y - H x)) := by
  rw [mhMatrix_apply_of_ne N H β hxy]; congr 1
  rcases le_or_gt (H y) (H x) with h | h
  · rw [max_eq_left (by linarith), mul_zero, Real.exp_zero,
      min_eq_left (Real.one_le_exp (mul_nonneg hβ (by linarith)))]
  · rw [max_eq_right (by linarith),
      min_eq_right (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)))]
    congr 1; ring

/-- The Metropolis–Hastings matrix $P_\beta(N, H)$ is row-stochastic whenever $N$ is. -/
theorem isStochasticMatrix_mhMatrix {N : Matrix S S ℝ} (hN : IsStochasticMatrix N)
    (H : S → ℝ) (β : ℝ) : IsStochasticMatrix (mhMatrix N H β) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; rw [mhMatrix_apply_self]
      have hle : ∑ z ∈ univ.erase x, N x z * min 1 (Real.exp (β * (H x - H z))) ≤
          ∑ z ∈ univ.erase x, N x z := Finset.sum_le_sum fun z _ ↦
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (hN.nonneg x z)).trans_eq (mul_one _)
      have hrow := hN.row_sum x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hrow; linarith [hN.nonneg x x]
    · rw [mhMatrix_apply_of_ne N H β hxy]
      exact mul_nonneg (hN.nonneg x y) (le_min zero_le_one (Real.exp_pos _).le)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), mhMatrix_apply_self,
      Finset.sum_congr rfl fun z hz ↦ mhMatrix_apply_of_ne N H β (Finset.mem_erase.mp hz).1.symm,
      sub_add_cancel]

private lemma gibbsDist_mul_mhMatrix_of_ne (N : Matrix S S ℝ) (H : S → ℝ) (β : ℝ)
    {x y : S} (hxy : x ≠ y) :
    gibbsDist H β x * mhMatrix N H β x y =
      N x y * min (Real.exp (-β * H x)) (Real.exp (-β * H y)) /
        ∑ z : S, Real.exp (-β * H z) := by
  rw [gibbsDist_apply, mhMatrix_apply_of_ne N H β hxy, ← exp_mul_min_one_exp H β x y]; ring

/-- The Metropolis–Hastings matrix $P_\beta(N, H)$ is reversible with respect to $\pi_\beta$
whenever the proposal $N$ is symmetric. -/
theorem isReversibleMeasure_mhMatrix {N : Matrix S S ℝ} (hNsymm : N.IsSymm)
    (H : S → ℝ) (β : ℝ) : IsReversibleMeasure (mhMatrix N H β) (gibbsDist H β) := by
  rw [isReversibleMeasure_iff]; intro x y
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [gibbsDist_mul_mhMatrix_of_ne N H β hxy, gibbsDist_mul_mhMatrix_of_ne N H β (Ne.symm hxy),
      show N x y = N y x by simpa [Matrix.transpose_apply] using congrFun (congrFun hNsymm y) x,
      min_comm]

/-- The Metropolis–Hastings matrix $P_\beta(N, H)$ has $\pi_\beta$ as a stationary distribution
whenever $N$ is symmetric and stochastic. -/
theorem isStationaryMeasure_mhMatrix {N : Matrix S S ℝ} (hN : IsStochasticMatrix N)
    (hNsymm : N.IsSymm) (H : S → ℝ) (β : ℝ) :
    IsStationaryMeasure (mhMatrix N H β) (gibbsDist H β) :=
  (isReversibleMeasure_mhMatrix hNsymm H β).isStationaryMeasure (isStochasticMatrix_mhMatrix hN H β)

/-- Conjugating a matrix by an involutive permutation matrix $Q_\psi$ acts on entries by
$(Q_\psi M Q_\psi)(x, y) = M(\psi(x), \psi(y))$. -/
lemma permMatrix_mul_mul_permMatrix_apply {ψ : Equiv.Perm S} (hinv : ∀ x : S, ψ (ψ x) = x)
    (M : Matrix S S ℝ) (x y : S) :
    (ψ.permMatrix ℝ * M * ψ.permMatrix ℝ) x y = M (ψ x) (ψ y) := by
  rw [mul_permMatrix_apply, permMatrix_mul_apply,
    show ψ.symm y = ψ y from ψ.injective (by rw [Equiv.apply_symm_apply, hinv])]

/-- Equation (19) (`eq:Pbetaalpha`): mixing a Metropolis–Hastings chain with its $Q_\psi$-conjugate
equals the Metropolis–Hastings chain for $\alpha N + (1 - \alpha) Q_\psi N Q_\psi$. -/
theorem piQMix_mhMatrix_eq (N : Matrix S S ℝ) (H : S → ℝ) {ψ : Equiv.Perm S}
    (hinv : ∀ x : S, ψ (ψ x) = x) (hH : ∀ x : S, H (ψ x) = H x) (α β : ℝ) :
    piQMix α (ψ.permMatrix ℝ) (mhMatrix N H β) =
      mhMatrix (piQMix α (ψ.permMatrix ℝ) N) H β := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [piQMix_apply, permMatrix_mul_mul_permMatrix_apply hinv, mhMatrix_apply_self,
      mhMatrix_apply_self, mhMatrix_apply_self]
    have hreidx : ∑ z ∈ univ.erase (ψ x), N (ψ x) z * min 1 (Real.exp (β * (H (ψ x) - H z))) =
        ∑ z ∈ univ.erase x, N (ψ x) (ψ z) * min 1 (Real.exp (β * (H x - H z))) :=
      Finset.sum_bij (fun z _ ↦ ψ z)
        (fun z hz ↦ Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hz).1
          (by have := congrArg ψ heq; rwa [hinv] at this), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ ψ.injective h)
        (fun w hw ↦ ⟨ψ w, Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hw).1
          (by have := congrArg ψ heq; rwa [hinv, hinv] at this), Finset.mem_univ _⟩, hinv w⟩)
        (fun z _ ↦ by rw [hH x, hH z, hinv z])
    have hmix : ∑ z ∈ univ.erase x, piQMix α (ψ.permMatrix ℝ) N x z *
          min 1 (Real.exp (β * (H x - H z))) =
        α * ∑ z ∈ univ.erase x, N x z * min 1 (Real.exp (β * (H x - H z))) +
        (1 - α) * ∑ z ∈ univ.erase x, N (ψ x) (ψ z) * min 1 (Real.exp (β * (H x - H z))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [piQMix_apply, permMatrix_mul_mul_permMatrix_apply hinv]; ring
    rw [hreidx, hmix]; ring
  · have hψne : ψ x ≠ ψ y := fun h ↦ hxy (ψ.injective h)
    rw [piQMix_apply, permMatrix_mul_mul_permMatrix_apply hinv, mhMatrix_apply_of_ne N H β hxy,
      mhMatrix_apply_of_ne N H β hψne, mhMatrix_apply_of_ne _ H β hxy, piQMix_apply,
      permMatrix_mul_mul_permMatrix_apply hinv, hH x, hH y]; ring

/-- Matrix form of Equation (19) for $Q \in \mathcal{I}(\pi_\beta) \cap \mathcal{L}$ at
$\beta > 0$. -/
theorem piQMix_mhMatrix_eq_of_isIsometricInvolution [Nonempty S] (N : Matrix S S ℝ) (H : S → ℝ)
    {β : ℝ} (hβ : 0 < β) {Q : Matrix S S ℝ} (hQ : IsIsometricInvolution (gibbsDist H β) Q)
    (hQst : IsStochasticMatrix Q) (α : ℝ) :
    piQMix α Q (mhMatrix N H β) = mhMatrix (piQMix α Q N) H β := by
  obtain ⟨ψ, rfl, hinv, hH⟩ := perm_of_isIsometricInvolution_gibbs hβ hQ hQst
  exact piQMix_mhMatrix_eq N H hinv hH α β

end GibbsAndMH

section PathsAndCriticalHeight

/-- A valid proposal path in $N$: a nonempty finite sequence of states with strictly positive
proposal weight $N(x_{i-1}, x_i) > 0$ at every step. -/
def IsProposalPath {S : Type*} (N : Matrix S S ℝ) (γ : List S) : Prop :=
  γ ≠ [] ∧ γ.IsChain (fun u v ↦ 0 < N u v)

@[simp]
lemma isProposalPath_iff {S : Type*} (N : Matrix S S ℝ) (γ : List S) :
    IsProposalPath N γ ↔ γ ≠ [] ∧ γ.IsChain (fun u v ↦ 0 < N u v) := by rfl

/-- The highest elevation $\mathrm{Elev}(\gamma) = \max \{H(z) \mid z \in \gamma\}$ along a
nonempty path $\gamma$ (totalized to $0$ on the empty list). -/
def pathElev {S : Type*} (H : S → ℝ) : List S → ℝ
  | [] => 0
  | x :: xs => xs.foldl (fun m z ↦ max m (H z)) (H x)

@[simp] lemma pathElev_nil {S : Type*} (H : S → ℝ) : pathElev H [] = 0 := by rfl
@[simp] lemma pathElev_singleton {S : Type*} (H : S → ℝ) (x : S) : pathElev H [x] = H x := by rfl

private lemma foldl_max_init {S : Type*} (H : S → ℝ) (a b : ℝ) (l : List S) :
    l.foldl (fun m z ↦ max m (H z)) (max a b) = max a (l.foldl (fun m z ↦ max m (H z)) b) := by
  induction l generalizing a b with
  | nil => rfl
  | cons _ _ ih => simp [List.foldl_cons, max_assoc, ih]

@[simp]
lemma pathElev_cons_cons {S : Type*} (H : S → ℝ) (x y : S) (xs : List S) :
    pathElev H (x :: y :: xs) = max (H x) (pathElev H (y :: xs)) := by
  simp only [pathElev, List.foldl_cons]; exact foldl_max_init H (H x) (H y) xs

lemma le_pathElev_of_mem {S : Type*} {H : S → ℝ} {γ : List S} {z : S} (hz : z ∈ γ) :
    H z ≤ pathElev H γ := by
  induction γ with
  | nil => cases hz
  | cons a l ih => cases l with
    | nil => simp only [List.mem_singleton] at hz; subst hz; simp
    | cons _ _ =>
      rw [pathElev_cons_cons]
      exact (List.mem_cons.mp hz).elim (fun h ↦ h ▸ le_max_left _ _)
        fun h ↦ (ih h).trans (le_max_right _ _)

lemma pathElev_le_iff {S : Type*} {H : S → ℝ} {γ : List S} (hγ : γ ≠ []) {M : ℝ} :
    pathElev H γ ≤ M ↔ ∀ z ∈ γ, H z ≤ M := by
  refine ⟨fun h z hz ↦ (le_pathElev_of_mem hz).trans h, fun h ↦ ?_⟩
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a l ih => cases l with
    | nil => simpa using h a List.mem_cons_self
    | cons _ _ =>
      rw [pathElev_cons_cons, max_le_iff]
      exact ⟨h a List.mem_cons_self,
        ih (List.cons_ne_nil _ _) fun z hz ↦ h z (List.mem_cons_of_mem a hz)⟩

lemma exists_mem_pathElev_eq {S : Type*} {H : S → ℝ} {γ : List S} (hγ : γ ≠ []) :
    ∃ z ∈ γ, pathElev H γ = H z := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a l ih => cases l with
    | nil => exact ⟨a, List.mem_cons_self, rfl⟩
    | cons _ _ =>
      obtain ⟨z, hz, hzeq⟩ := ih (List.cons_ne_nil _ _)
      rw [pathElev_cons_cons, hzeq]
      exact (le_total (H a) (H z)).elim (fun h ↦ ⟨z, List.mem_cons_of_mem a hz, max_eq_right h⟩)
        fun h ↦ ⟨a, List.mem_cons_self, max_eq_left h⟩

lemma pathElev_map {S T : Type*} (H : T → ℝ) (f : S → T) (γ : List S) :
    pathElev H (γ.map f) = pathElev (H ∘ f) γ := by
  induction γ with
  | nil => rfl
  | cons _ l ih => cases l with
    | nil => rfl
    | cons _ _ =>
      simp only [List.map_cons, pathElev_cons_cons, Function.comp_apply] at ih ⊢; rw [ih]

/-- The minimax elevation $\mathbf{H}(x, y) = \min \{\mathrm{Elev}(\gamma) \mid \gamma \in
\Gamma^{x, y}(N)\}$ between states $x$ and $y$. -/
noncomputable def minimaxElev {S : Type*} (N : Matrix S S ℝ) (H : S → ℝ) (x y : S) : ℝ :=
  sInf {r : ℝ | ∃ γ : List S,
    IsProposalPath N γ ∧ γ.head? = some x ∧ γ.getLast? = some y ∧ r = pathElev H γ}

lemma minimaxElev_def {S : Type*} (N : Matrix S S ℝ) (H : S → ℝ) (x y : S) :
    minimaxElev N H x y = sInf {r : ℝ | ∃ γ : List S,
      IsProposalPath N γ ∧ γ.head? = some x ∧ γ.getLast? = some y ∧ r = pathElev H γ} := by rfl

/-- The critical height (hill-climbing constant)
$h(P_\beta) = \max_{x, y} \{\mathbf{H}(x, y) - H(x) - H(y)\} + \min_z H(z)$
(Equation (20), `eq:cm1`). -/
noncomputable def criticalHeight {S : Type*} [Fintype S] [Nonempty S]
    (N : Matrix S S ℝ) (H : S → ℝ) : ℝ :=
  (univ.sup' univ_nonempty fun p : S × S ↦ minimaxElev N H p.1 p.2 - H p.1 - H p.2) +
    univ.inf' univ_nonempty H

lemma criticalHeight_def {S : Type*} [Fintype S] [Nonempty S]
    (N : Matrix S S ℝ) (H : S → ℝ) :
    criticalHeight N H =
      (univ.sup' univ_nonempty fun p : S × S ↦ minimaxElev N H p.1 p.2 - H p.1 - H p.2) +
        univ.inf' univ_nonempty H := by rfl

/-- Concatenating two proposal paths whose shared endpoint matches yields a proposal path with
preserved start and end states. -/
lemma isProposalPath_append_of_getLast?_eq_head? {S : Type*} {N : Matrix S S ℝ}
    {γ₁ γ₂ : List S} (h₁ : IsProposalPath N γ₁) (h₂ : IsProposalPath N γ₂)
    {a : S} (hl₁ : γ₁.getLast? = some a) (hh₂ : γ₂.head? = some a) :
    IsProposalPath N (γ₁ ++ γ₂.tail) ∧
      (γ₁ ++ γ₂.tail).head? = γ₁.head? ∧ (γ₁ ++ γ₂.tail).getLast? = γ₂.getLast? := by
  cases γ₂ with
  | nil => exact absurd rfl h₂.1
  | cons b bs =>
    simp only [List.head?_cons, Option.some.injEq] at hh₂; subst hh₂; simp only [List.tail_cons]
    refine ⟨⟨List.append_ne_nil_of_left_ne_nil h₁.1 bs, List.isChain_append.mpr
      ⟨h₁.2, h₂.2.tail, fun x hx y hy ↦ ?_⟩⟩, List.head?_append_of_ne_nil _ h₁.1, ?_⟩
    · simp only [hl₁, Option.mem_def, Option.some.injEq] at hx; subst hx
      cases bs with
      | nil => simp at hy
      | cons _ _ =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy; subst hy
        exact (List.isChain_cons_cons.mp h₂.2).1
    · cases bs with
      | nil => simpa using hl₁
      | cons c cs => rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c cs)]; rfl

private lemma exists_proposalPath_of_quiverPath {S : Type*} {N : Matrix S S ℝ}
    {x y : S} (p : @Quiver.Path S (Matrix.toQuiver N) x y) :
    ∃ γ : List S, IsProposalPath N γ ∧ γ.head? = some x ∧ γ.getLast? = some y := by
  induction p with
  | nil => exact ⟨[x], ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩, rfl, rfl⟩
  | @cons b c _ e ih =>
    obtain ⟨γ, hγ, hhead, hlast⟩ := ih
    have hstep : IsProposalPath N [b, c] :=
      ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨e.down, List.isChain_singleton _⟩⟩
    have hcat := isProposalPath_append_of_getLast?_eq_head? hγ hstep hlast rfl
    exact ⟨γ ++ [c], hcat.1, by simp [hhead], by simp⟩

/-- On an irreducible matrix $N$, every pair of states $(x, y)$ is connected by a proposal path. -/
theorem exists_proposalPath_of_isIrreducible {S : Type*} {N : Matrix S S ℝ}
    (hIrr : N.IsIrreducible) (x y : S) :
    ∃ γ : List S, IsProposalPath N γ ∧ γ.head? = some x ∧ γ.getLast? = some y :=
  let ⟨p, _⟩ := hIrr.connected x y; exists_proposalPath_of_quiverPath p

private lemma exists_nodup_proposalPath_le {S : Type*} {N : Matrix S S ℝ} {H : S → ℝ}
    {x y : S} {γ : List S} (hγ : IsProposalPath N γ)
    (hh : γ.head? = some x) (hl : γ.getLast? = some y) :
    ∃ γ' : List S, γ'.Nodup ∧ IsProposalPath N γ' ∧
      γ'.head? = some x ∧ γ'.getLast? = some y ∧ pathElev H γ' ≤ pathElev H γ := by
  suffices h : ∀ n (γ : List S), γ.length ≤ n → IsProposalPath N γ →
      γ.head? = some x → γ.getLast? = some y →
      ∃ γ' : List S, γ'.Nodup ∧ IsProposalPath N γ' ∧
        γ'.head? = some x ∧ γ'.getLast? = some y ∧ pathElev H γ' ≤ pathElev H γ from
    h γ.length γ le_rfl hγ hh hl
  intro n; induction n with
  | zero =>
    intro γ h0 hγ
    exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h0)) hγ.1
  | succ m ih =>
    intro γ hlen hγ hh hl
    by_cases hnd : γ.Nodup
    · exact ⟨γ, hnd, hγ, hh, hl, le_rfl⟩
    · rw [List.nodup_iff_injective_get] at hnd; unfold Function.Injective at hnd; push Not at hnd
      obtain ⟨i, j, hij, hne⟩ := hnd
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm hne.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
      set a := γ.get i; set γ₁ := γ.take (i.val + 1); set γ₂ := γ.drop j.val
      have hγ₁_ne : γ₁ ≠ [] := by simp [γ₁, List.take_eq_nil_iff, hγ.1]
      have hγ₂_ne : γ₂ ≠ [] := by simp [γ₂, List.drop_eq_nil_iff, j.isLt]
      have hγ₁_head : γ₁.head? = some x := by
        cases γ with | nil => exact absurd rfl hγ.1 | cons _ _ => simpa [γ₁] using hh
      have hlen₁ : γ₁.length = i.val + 1 := List.length_take_of_le (Nat.succ_le_of_lt i.isLt)
      have hγ₁_last : γ₁.getLast? = some a := by
        rw [List.getLast?_eq_getElem?, hlen₁, Nat.add_sub_cancel,
          List.getElem?_take_of_lt (Nat.lt_succ_self i.val)]; simp [a]
      have hγ₂_head : γ₂.head? = some a := by
        rw [List.head?_drop, List.getElem?_eq_getElem j.isLt]
        exact congrArg some (by simpa [a] using hij.symm)
      have hγ₂_last : γ₂.getLast? = some y := by
        rwa [← List.take_append_drop j.val γ, List.getLast?_append_of_ne_nil _ hγ₂_ne] at hl
      have hcat := isProposalPath_append_of_getLast?_eq_head?
        ⟨hγ₁_ne, hγ.2.take _⟩ ⟨hγ₂_ne, hγ.2.drop _⟩ hγ₁_last hγ₂_head
      have hlen₀ : (γ₁ ++ γ₂.tail).length ≤ m := by
        have h2 : γ₂.tail.length = γ.length - j.val - 1 := by simp [γ₂, List.length_drop]; omega
        have : i.val < j.val := hlt; have : j.val < γ.length := j.isLt
        rw [List.length_append]; omega
      have helev₀ : pathElev H (γ₁ ++ γ₂.tail) ≤ pathElev H γ :=
        (pathElev_le_iff hcat.1.1).mpr fun z hz ↦ (List.mem_append.mp hz).elim
          (fun h ↦ le_pathElev_of_mem (List.mem_of_mem_take h))
          fun h ↦ le_pathElev_of_mem (List.mem_of_mem_drop (List.mem_of_mem_tail h))
      obtain ⟨γ', hnd', hp', hh', hl', he'⟩ :=
        ih (γ₁ ++ γ₂.tail) hlen₀ hcat.1 (hcat.2.1.trans hγ₁_head) (hcat.2.2.trans hγ₂_last)
      exact ⟨γ', hnd', hp', hh', hl', he'.trans helev₀⟩

private lemma bddBelow_pathElevSet {S : Type*} (N : Matrix S S ℝ) (H : S → ℝ) (x y : S) :
    BddBelow {r : ℝ | ∃ γ : List S,
      IsProposalPath N γ ∧ γ.head? = some x ∧ γ.getLast? = some y ∧ r = pathElev H γ} :=
  ⟨H x, fun _ ⟨_, _, hh, _, h⟩ ↦ h ▸ le_pathElev_of_mem (List.mem_of_head? hh)⟩

/-- Every proposal path from $x$ to $y$ has elevation at least $\mathbf{H}(x, y)$. -/
theorem minimaxElev_le_pathElev {S : Type*} {N : Matrix S S ℝ} {H : S → ℝ}
    {x y : S} {γ : List S} (hγ : IsProposalPath N γ)
    (hh : γ.head? = some x) (hl : γ.getLast? = some y) :
    minimaxElev N H x y ≤ pathElev H γ :=
  csInf_le (bddBelow_pathElevSet N H x y) ⟨γ, hγ, hh, hl, rfl⟩

/-- If every proposal path from $x$ to $y$ has elevation at least $r$, then
$r \le \mathbf{H}(x, y)$ (for irreducible $N$). -/
theorem le_minimaxElev_of_forall {S : Type*} {N : Matrix S S ℝ}
    (hIrr : N.IsIrreducible) {H : S → ℝ} {x y : S} {r : ℝ}
    (hr : ∀ γ : List S, IsProposalPath N γ → γ.head? = some x → γ.getLast? = some y →
      r ≤ pathElev H γ) : r ≤ minimaxElev N H x y := by
  obtain ⟨γ₀, hγ₀, hh₀, hl₀⟩ := exists_proposalPath_of_isIrreducible hIrr x y
  exact le_csInf ⟨pathElev H γ₀, γ₀, hγ₀, hh₀, hl₀, rfl⟩
    fun _ ⟨γ, hγ, hh, hl, h⟩ ↦ h ▸ hr γ hγ hh hl

/-- On a finite state space with irreducible proposal $N$, $\mathbf{H}(x, y)$ is attained by a
duplicate-free proposal path from $x$ to $y$. -/
theorem exists_nodup_proposalPath_eq_minimaxElev {S : Type*} [Finite S] {N : Matrix S S ℝ}
    (hIrr : N.IsIrreducible) (H : S → ℝ) (x y : S) :
    ∃ γ : List S, γ.Nodup ∧ IsProposalPath N γ ∧
      γ.head? = some x ∧ γ.getLast? = some y ∧ pathElev H γ = minimaxElev N H x y := by
  let _ : Fintype S := Fintype.ofFinite S
  set E := {r : ℝ | ∃ γ : List S,
    IsProposalPath N γ ∧ γ.head? = some x ∧ γ.getLast? = some y ∧ r = pathElev H γ}
  obtain ⟨γ₀, hγ₀, hh₀, hl₀⟩ := exists_proposalPath_of_isIrreducible hIrr x y
  have hE_fin : E.Finite :=
    (Finset.image H Finset.univ).finite_toSet.subset fun r ⟨γ, hγ, _, _, h⟩ ↦ by
      obtain ⟨z, _, hzeq⟩ := exists_mem_pathElev_eq hγ.1
      exact Finset.mem_coe.mpr (h ▸ hzeq ▸ Finset.mem_image_of_mem H (Finset.mem_univ z))
  obtain ⟨γ, hγ, hh, hl, heq⟩ :=
    hE_fin.isClosed.csInf_mem ⟨pathElev H γ₀, γ₀, hγ₀, hh₀, hl₀, rfl⟩ (bddBelow_pathElevSet N H x y)
  obtain ⟨γ', hnd', hpath', hh', hl', hle'⟩ := exists_nodup_proposalPath_le (H := H) hγ hh hl
  refine ⟨γ', hnd', hpath', hh', hl', le_antisymm ?_ (minimaxElev_le_pathElev hpath' hh' hl')⟩
  rw [minimaxElev_def]; change pathElev H γ' ≤ sInf E; rw [heq]; exact hle'

/-- $\mathbf{H}(x, x) = H(x)$ for every state $x$. -/
theorem minimaxElev_self {S : Type*} (N : Matrix S S ℝ) (H : S → ℝ) (x : S) :
    minimaxElev N H x x = H x :=
  le_antisymm
    ((minimaxElev_le_pathElev ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩ rfl rfl).trans_eq
      (pathElev_singleton H x))
    (le_csInf ⟨H x, [x], ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩, rfl, rfl, rfl⟩
      fun _ ⟨_, _, hh, _, h⟩ ↦ h ▸ le_pathElev_of_mem (List.mem_of_head? hh))

/-- Step extension bound: if $N(u, v) > 0$, then
$\mathbf{H}(x, v) \le \max(\mathbf{H}(x, u), H(v))$. -/
theorem minimaxElev_step_le {S : Type*} [Finite S] {N : Matrix S S ℝ}
    (hIrr : N.IsIrreducible) (H : S → ℝ) {x u v : S} (huv : 0 < N u v) :
    minimaxElev N H x v ≤ max (minimaxElev N H x u) (H v) := by
  obtain ⟨γ, _, hγ, hh, hl, heq⟩ := exists_nodup_proposalPath_eq_minimaxElev hIrr H x u
  have hcat := isProposalPath_append_of_getLast?_eq_head? hγ
    ⟨List.cons_ne_nil _ _, List.isChain_cons_cons.mpr ⟨huv, List.isChain_singleton _⟩⟩ hl rfl
  refine (minimaxElev_le_pathElev (H := H) hcat.1 (hcat.2.1.trans hh) hcat.2.2).trans ?_
  rw [List.tail_cons] at hcat ⊢
  exact (pathElev_le_iff hcat.1.1).mpr fun z hz ↦ (List.mem_append.mp hz).elim
    (fun h ↦ ((le_pathElev_of_mem h).trans_eq heq).trans (le_max_left _ _))
    fun h ↦ (List.mem_singleton.mp h) ▸ le_max_right _ _

/-- The critical height is always nonnegative on a finite state space. -/
theorem criticalHeight_nonneg {S : Type*} [Fintype S] [Nonempty S]
    (N : Matrix S S ℝ) (H : S → ℝ) : 0 ≤ criticalHeight N H := by
  obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty H
  have hle := Finset.le_sup' (f := fun p : S × S ↦ minimaxElev N H p.1 p.2 - H p.1 - H p.2)
    (Finset.mem_univ (z₀, z₀))
  rw [criticalHeight_def, hz₀]; rw [minimaxElev_self] at hle; linarith

end PathsAndCriticalHeight

section HolleyStroock

/-- The list of directed consecutive edges `(x₀, x₁), (x₁, x₂), ...` along a vertex path `γ`. -/
def pathEdges {S : Type*} (γ : List S) : List (S × S) := γ.zip γ.tail

lemma pathEdges_def {S : Type*} (γ : List S) : pathEdges γ = γ.zip γ.tail := by rfl

@[simp] lemma pathEdges_nil {S : Type*} : pathEdges ([] : List S) = [] := by rfl

@[simp] lemma pathEdges_singleton {S : Type*} (a : S) : pathEdges [a] = [] := by rfl

@[simp] lemma pathEdges_cons_cons {S : Type*} (a b : S) (bs : List S) :
    pathEdges (a :: b :: bs) = (a, b) :: pathEdges (b :: bs) := by
  simp [pathEdges]

@[simp] lemma length_pathEdges {S : Type*} (γ : List S) :
    (pathEdges γ).length = γ.length - 1 := by
  simp [pathEdges]

private lemma list_sum_map_le {α : Type*} {f g : α → ℝ} {l : List α}
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun b hb ↦ h b (List.mem_cons_of_mem a hb))

private lemma mul_list_sum (c : ℝ) (l : List ℝ) : c * l.sum = (l.map (c * ·)).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [mul_add, ih]

/-- Telescoping sum of increments `f e.2 - f e.1` along the edges of a path from `x` to `y`. -/
lemma sum_pathEdges_sub {S : Type*} (f : S → ℝ) {γ : List S} {x y : S}
    (hh : γ.head? = some x) (hl : γ.getLast? = some y) :
    ((pathEdges γ).map fun e ↦ f e.2 - f e.1).sum = f y - f x := by
  induction γ generalizing x with
  | nil => simp at hh
  | cons a l ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; simp
    | cons _ _ =>
      rw [pathEdges_cons_cons, List.map_cons, List.sum_cons, ih rfl (by simpa using hl)]; ring

private lemma mem_pathEdges_props {S : Type*} {N : Matrix S S ℝ} {γ : List S}
    (hγ : IsProposalPath N γ) {e : S × S} (he : e ∈ pathEdges γ) :
    e.1 ∈ γ ∧ e.2 ∈ γ ∧ 0 < N e.1 e.2 := by
  induction γ with
  | nil => exact absurd rfl hγ.1
  | cons a l ih => cases l with
    | nil => simp at he
    | cons _ _ =>
      rw [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | hm
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self,
          (List.isChain_cons_cons.mp hγ.2).1⟩
      · obtain ⟨h1, h2, h3⟩ := ih ⟨List.cons_ne_nil _ _, (List.isChain_cons_cons.mp hγ.2).2⟩ hm
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2, h3⟩

/-- A duplicate-free vertex path has duplicate-free directed edges and no self-loops. -/
lemma nodup_pathEdges_of_nodup {S : Type*} {γ : List S} (hnd : γ.Nodup) :
    (pathEdges γ).Nodup ∧ ∀ e ∈ pathEdges γ, e.1 ≠ e.2 := by
  induction γ with
  | nil => simp
  | cons a l ih => cases l with
    | nil => simp
    | cons _ _ =>
      obtain ⟨ha, htl⟩ := List.nodup_cons.mp hnd; obtain ⟨hnd_e, hne_e⟩ := ih htl
      rw [pathEdges_cons_cons]
      refine ⟨List.nodup_cons.mpr ⟨fun h ↦ ha (List.of_mem_zip h).1, hnd_e⟩, fun e he ↦ ?_⟩
      rcases List.mem_cons.mp he with rfl | hm
      · exact fun h ↦ ha (by dsimp only at h; rw [h]; exact List.mem_cons_self)
      · exact hne_e e hm

private lemma sq_list_sum_le_length_mul_sum_sq (l : List ℝ) :
    l.sum ^ 2 ≤ (l.length : ℝ) * (l.map fun t ↦ t ^ 2).sum := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    have hcs : 2 * a * xs.sum ≤ (xs.length : ℝ) * a ^ 2 + (xs.map fun t ↦ t ^ 2).sum := by
      clear ih; induction xs with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
        nlinarith [sq_nonneg (a - b)]
    nlinarith

/-- Cauchy–Schwarz bound along a path from `x` to `y` of edge length at most `L`. -/
lemma sq_sub_le_of_pathEdges {S : Type*} (f : S → ℝ) {γ : List S} {x y : S} {L : ℝ}
    (hh : γ.head? = some x) (hl : γ.getLast? = some y) (hlen : ((pathEdges γ).length : ℝ) ≤ L) :
    (f x - f y) ^ 2 ≤ L * ((pathEdges γ).map fun e ↦ (f e.2 - f e.1) ^ 2).sum := by
  rw [show (f x - f y) ^ 2 = (((pathEdges γ).map fun e ↦ f e.2 - f e.1).sum) ^ 2 by
    rw [sum_pathEdges_sub f hh hl]; ring]
  have h1 := sq_list_sum_le_length_mul_sum_sq ((pathEdges γ).map fun e ↦ f e.2 - f e.1)
  simp only [List.length_map, List.map_map] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hlen (List.sum_nonneg fun t ht ↦ by
    rcases List.mem_map.mp ht with ⟨_, _, rfl⟩; exact sq_nonneg _))

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
private lemma l2Var_eq_half_sum_sq_sub {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    l2Var π f = (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2 := by
  have hsum : ∑ x : S, π x = 1 := hπ.sum_eq_one
  have hexp : ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2 =
      2 * (∑ x : S, π x * (f x * f x)) - 2 * (∑ x : S, π x * (f x * 1)) ^ 2 := by
    simp_rw [show ∀ x y : S, π x * π y * (f x - f y) ^ 2 =
      π y * (π x * (f x * f x)) + π x * (π y * (f y * f y)) -
        2 * ((π x * f x) * (π y * f y)) from fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA : ∑ x : S, ∑ y : S, π y * (π x * (f x * f x)) = ∑ x : S, π x * (f x * f x) := by
      simp_rw [← Finset.sum_mul, hsum, one_mul]
    have hB : ∑ x : S, ∑ y : S, π x * (π y * (f y * f y)) = ∑ y : S, π y * (f y * f y) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
    have hC : ∑ x : S, ∑ y : S, 2 * ((π x * f x) * (π y * f y)) =
        2 * (∑ x : S, π x * (f x * 1)) ^ 2 := by
      simp_rw [← Finset.mul_sum, mul_one, sq, Finset.sum_mul]
    rw [hA, hB, hC]; ring
  rw [l2Var_def, l2Inner_def, l2Inner_def, hexp]; ring

private lemma holley_stroock_lower [Nontrivial S] {N : Matrix S S ℝ}
    (hN : IsStochasticMatrix N) (hNsymm : N.IsSymm) (hIrr : N.IsIrreducible) (H : S → ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ β : ℝ, 0 ≤ β →
      c * Real.exp (-β * criticalHeight N H) ≤ (mhMatrix N H β).spectralGap := by
  classical
  set posEdges : Finset (S × S) := Finset.univ.filter fun p : S × S ↦ 0 < N p.1 p.2
  have hpos_ne : posEdges.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty S); obtain ⟨y, hy⟩ := hIrr.exists_pos x
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
  set Nmin : ℝ := posEdges.inf' hpos_ne fun p ↦ N p.1 p.2
  have hNmin_pos : 0 < Nmin := by
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hpos_ne fun p ↦ N p.1 p.2
    dsimp only [Nmin]; rw [hpeq]; exact (Finset.mem_filter.mp hp).2
  have hNmin_le : ∀ u v : S, 0 < N u v → Nmin ≤ N u v := fun u v huv ↦
    Finset.inf'_le (f := fun p : S × S ↦ N p.1 p.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), huv⟩)
  have hNmin_le_one : Nmin ≤ 1 := by
    obtain ⟨p, _, hpeq⟩ := Finset.exists_mem_eq_inf' hpos_ne fun p ↦ N p.1 p.2
    dsimp only [Nmin]; rw [hpeq]
    linarith [Finset.single_le_sum (fun z _ ↦ hN.nonneg p.1 z) (Finset.mem_univ p.2),
      hN.row_sum p.1]
  have hcard2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
  have hcard_pos : (0 : ℝ) < Fintype.card S := by linarith
  have hcard3 : (8 : ℝ) ≤ (Fintype.card S : ℝ) ^ 3 :=
    (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hcard2 3)
  refine ⟨Nmin / (Fintype.card S : ℝ) ^ 3, by positivity,
    (div_le_one (by positivity)).mpr (by linarith), fun β hβ ↦ ?_⟩
  set P := mhMatrix N H β; set π := gibbsDist H β; set Z := ∑ z : S, Real.exp (-β * H z)
  have hPst := isStochasticMatrix_mhMatrix hN H β
  have hPrev := isReversibleMeasure_mhMatrix hNsymm H β
  have hPstat := hPrev.isStationaryMeasure hPst
  have hπfull := fullSupportProbDist_gibbsDist H β
  have hZ_pos : 0 < Z := gibbsPartition_pos H β
  set Hmin := Finset.univ.inf' Finset.univ_nonempty H
  have hZ_ge : Real.exp (-β * Hmin) ≤ Z := by
    obtain ⟨z₀, _, hz₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty H
    dsimp only [Hmin, Z]; rw [hz₀]
    exact Finset.single_le_sum (f := fun z ↦ Real.exp (-β * H z))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ z₀)
  rw [Matrix.le_spectralGap_iff_forall_mul_l2Var_le hPst hPrev hπfull.isProbDist hπfull.pos]
  intro f
  have hpair : ∀ x y : S, π x * π y * (f x - f y) ^ 2 ≤
      ((Fintype.card S : ℝ) / Nmin) * Real.exp (β * criticalHeight N H) *
        (2 * P.dirichletEnergy π f) := by
    intro x y
    obtain ⟨γ, hnd, hγ, hh, hl, helev⟩ := exists_nodup_proposalPath_eq_minimaxElev hIrr H x y
    obtain ⟨hnd_e, hne_e⟩ := nodup_pathEdges_of_nodup hnd
    have hcs := sq_sub_le_of_pathEdges f hh hl (L := (Fintype.card S : ℝ)) (by
      exact_mod_cast (show (pathEdges γ).length ≤ γ.length by
        rw [length_pathEdges]; omega).trans hnd.length_le_card)
    have hedge : ∀ e ∈ pathEdges γ,
        π x * π y ≤ (1 / Nmin) * Real.exp (β * criticalHeight N H) * (π e.1 * P e.1 e.2) := by
      intro e he; obtain ⟨he1, he2, hNe⟩ := mem_pathEdges_props hγ he
      have hHu : H e.1 ≤ minimaxElev N H x y := helev ▸ le_pathElev_of_mem he1
      have hHv : H e.2 ≤ minimaxElev N H x y := helev ▸ le_pathElev_of_mem he2
      have hPe_ge : Nmin * Real.exp (-β * minimaxElev N H x y) / Z ≤ π e.1 * P e.1 e.2 := by
        rw [show π e.1 * P e.1 e.2 = N e.1 e.2 *
            min (Real.exp (-β * H e.1)) (Real.exp (-β * H e.2)) / Z from
          gibbsDist_mul_mhMatrix_of_ne N H β (hne_e e he)]
        gcongr
        · exact hNmin_le e.1 e.2 hNe
        · exact le_min (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_le_exp.mpr (by nlinarith))
      have hh_ge : minimaxElev N H x y - H x - H y + Hmin ≤ criticalHeight N H := by
        rw [criticalHeight_def]
        linarith [Finset.le_sup' (f := fun p : S × S ↦ minimaxElev N H p.1 p.2 - H p.1 - H p.2)
          (Finset.mem_univ (x, y))]
      have hZ_inv : 1 / Z ≤ Real.exp (β * Hmin) := (div_le_iff₀ hZ_pos).mpr <|
        (by rw [← Real.exp_add]; simp :
            (1 : ℝ) = Real.exp (β * Hmin) * Real.exp (-β * Hmin)).trans_le
          (mul_le_mul_of_nonneg_left hZ_ge (Real.exp_pos _).le)
      have hprod_le : π x * π y ≤ Real.exp (-β * (H x + H y)) * Real.exp (β * Hmin) / Z := by
        rw [show π x * π y = (Real.exp (-β * (H x + H y)) / Z) * (1 / Z) by
          dsimp only [π, Z]; rw [gibbsDist_apply, gibbsDist_apply, div_mul_div_comm, ← Real.exp_add,
            show -β * H x + -β * H y = -β * (H x + H y) by ring]; ring]
        exact (mul_le_mul_of_nonneg_left hZ_inv (div_nonneg (Real.exp_pos _).le hZ_pos.le)).trans_eq
          (by ring)
      calc π x * π y ≤ Real.exp (-β * (H x + H y)) * Real.exp (β * Hmin) / Z := hprod_le
        _ = (1 / Nmin) * Real.exp (β * (minimaxElev N H x y - H x - H y + Hmin)) *
              (Nmin * Real.exp (-β * minimaxElev N H x y) / Z) := by
            rw [show Real.exp (-β * (H x + H y)) * Real.exp (β * Hmin) =
              Real.exp (β * (minimaxElev N H x y - H x - H y + Hmin)) *
                Real.exp (-β * minimaxElev N H x y) by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring]
            field_simp [hNmin_pos.ne']
        _ ≤ (1 / Nmin) * Real.exp (β * criticalHeight N H) * (π e.1 * P e.1 e.2) := by gcongr
    have hlist_le : π x * π y * ((pathEdges γ).map fun e ↦ (f e.2 - f e.1) ^ 2).sum ≤
        (1 / Nmin) * Real.exp (β * criticalHeight N H) *
          ((pathEdges γ).map fun e ↦ π e.1 * P e.1 e.2 * (f e.1 - f e.2) ^ 2).sum := by
      rw [mul_list_sum, mul_list_sum, List.map_map, List.map_map]
      exact list_sum_map_le fun e he ↦ by
        dsimp only [Function.comp_apply]
        rw [show (f e.2 - f e.1) ^ 2 = (f e.1 - f e.2) ^ 2 by ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hedge e he) (sq_nonneg _)
    have hsum_dir : ((pathEdges γ).map fun e ↦ π e.1 * P e.1 e.2 * (f e.1 - f e.2) ^ 2).sum ≤
        2 * P.dirichletEnergy π f := by
      rw [← List.sum_toFinset _ hnd_e]
      have h1 := Finset.sum_le_univ_sum_of_nonneg (s := (pathEdges γ).toFinset)
        (f := fun e : S × S ↦ π e.1 * P e.1 e.2 * (f e.1 - f e.2) ^ 2)
        (fun e ↦ mul_nonneg (mul_nonneg (hπfull.nonneg e.1) (hPst.nonneg e.1 e.2)) (sq_nonneg _))
      rw [Fintype.sum_prod_type] at h1
      rw [Matrix.dirichletEnergy_eq_half_sum_sq_sub hPst hPstat f]; linarith
    have h1 := mul_le_mul_of_nonneg_left hcs (mul_nonneg (hπfull.nonneg x) (hπfull.nonneg y))
    have h2 := mul_le_mul_of_nonneg_left
      (hlist_le.trans (mul_le_mul_of_nonneg_left hsum_dir (by positivity))) hcard_pos.le
    linarith [show (Fintype.card S : ℝ) * ((1 / Nmin) * Real.exp (β * criticalHeight N H) *
      (2 * P.dirichletEnergy π f)) = ((Fintype.card S : ℝ) / Nmin) *
        Real.exp (β * criticalHeight N H) * (2 * P.dirichletEnergy π f) by ring]
  have hvar : l2Var π f ≤ ((Fintype.card S : ℝ) ^ 3 / Nmin) *
      Real.exp (β * criticalHeight N H) * P.dirichletEnergy π f := by
    rw [l2Var_eq_half_sum_sq_sub hπfull.isProbDist f]
    have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) ↦
      Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpair x y
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
    linarith [show (1 / 2 : ℝ) * ((Fintype.card S : ℝ) * ((Fintype.card S : ℝ) *
      ((Fintype.card S : ℝ) / Nmin * Real.exp (β * criticalHeight N H) *
        (2 * P.dirichletEnergy π f)))) = (Fintype.card S : ℝ) ^ 3 / Nmin *
        Real.exp (β * criticalHeight N H) * P.dirichletEnergy π f by ring]
  have h1 := mul_le_mul_of_nonneg_left hvar (show 0 ≤ Nmin / (Fintype.card S : ℝ) ^ 3 *
    Real.exp (-β * criticalHeight N H) by positivity)
  have hexp : Real.exp (-β * criticalHeight N H) * Real.exp (β * criticalHeight N H) = 1 := by
    rw [← Real.exp_add]; simp
  refine h1.trans_eq ?_
  calc Nmin / (Fintype.card S : ℝ) ^ 3 * Real.exp (-β * criticalHeight N H) *
        ((Fintype.card S : ℝ) ^ 3 / Nmin * Real.exp (β * criticalHeight N H) *
          P.dirichletEnergy π f)
      = (Nmin / (Fintype.card S : ℝ) ^ 3 * ((Fintype.card S : ℝ) ^ 3 / Nmin)) *
          (Real.exp (-β * criticalHeight N H) * Real.exp (β * criticalHeight N H)) *
          P.dirichletEnergy π f := by ring
    _ = P.dirichletEnergy π f := by rw [hexp]; field_simp [hNmin_pos.ne', hcard_pos.ne']

private lemma holley_stroock_upper [Nontrivial S] {N : Matrix S S ℝ}
    (hN : IsStochasticMatrix N) (hNsymm : N.IsSymm) (hIrr : N.IsIrreducible) (H : S → ℝ) :
    ∀ β : ℝ, 0 ≤ β →
      (mhMatrix N H β).spectralGap ≤
        (Fintype.card S : ℝ) ^ 3 * Real.exp (-β * criticalHeight N H) := by
  classical
  intro β hβ
  set P := mhMatrix N H β; set π := gibbsDist H β; set Z := ∑ z : S, Real.exp (-β * H z)
  have hPst := isStochasticMatrix_mhMatrix hN H β
  have hPrev := isReversibleMeasure_mhMatrix hNsymm H β
  have hπfull := fullSupportProbDist_gibbsDist H β; have hZ_pos : 0 < Z := gibbsPartition_pos H β
  have hcard2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
  have hcard3 : (8 : ℝ) ≤ (Fintype.card S : ℝ) ^ 3 :=
    (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hcard2 3)
  by_cases hh0 : criticalHeight N H = 0
  · rw [hh0, mul_zero, Real.exp_zero, mul_one]
    linarith [Matrix.spectralGap_le_two hPst hPrev hπfull.isProbDist hπfull.pos]
  · have hh_pos : 0 < criticalHeight N H := lt_of_le_of_ne (criticalHeight_nonneg N H) (Ne.symm hh0)
    set Hmin := Finset.univ.inf' Finset.univ_nonempty H
    obtain ⟨⟨x, y⟩, _, hp_eq⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (S × S)).Nonempty)
      (fun q : S × S ↦ minimaxElev N H q.1 q.2 - H q.1 - H q.2)
    set E := minimaxElev N H x y
    have hh_eq : criticalHeight N H = E - H x - H y + Hmin := by rw [criticalHeight_def, hp_eq]
    have hHmin_le : ∀ z : S, Hmin ≤ H z := fun z ↦ Finset.inf'_le (f := H) (Finset.mem_univ z)
    set A : Finset S := Finset.univ.filter fun z : S ↦ minimaxElev N H x z < E
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by
      rw [minimaxElev_self]; linarith [hHmin_le y]⟩
    have hyA : y ∉ A := by simp [A, E]
    set f : S → ℝ := Set.indicator (A : Set S) 1
    have hray := Matrix.spectralGap_mul_l2Var_le_dirichletEnergy hPst hPrev
      hπfull.isProbDist hπfull.pos f
    have hvar_lb : Real.exp (-β * (H x + H y)) / Z ^ 2 ≤ l2Var π f := by
      rw [l2Var_indicator_finset π A, show 1 - ∑ z ∈ A, π z = ∑ z ∈ Aᶜ, π z by
        linarith [Finset.sum_add_sum_compl A π, hπfull.sum_eq_one],
        show Real.exp (-β * (H x + H y)) / Z ^ 2 = π x * π y by
          dsimp only [π, Z]; rw [gibbsDist_apply, gibbsDist_apply, div_mul_div_comm, ← Real.exp_add,
            sq, show -β * H x + -β * H y = -β * (H x + H y) by ring]]
      exact mul_le_mul (Finset.single_le_sum (fun z _ ↦ hπfull.nonneg z) hxA)
        (Finset.single_le_sum (fun z _ ↦ hπfull.nonneg z) (Finset.mem_compl.mpr hyA))
        (hπfull.nonneg y) (Finset.sum_nonneg fun z _ ↦ hπfull.nonneg z)
    have hdir_ub : P.dirichletEnergy π f ≤ (Fintype.card S : ℝ) ^ 2 * Real.exp (-β * E) / Z := by
      rw [Matrix.dirichletEnergy_indicator hPst hPrev (A : Set S)]
      have hterm : ∀ u v : S,
          (if u ∈ (A : Set S) ∧ v ∉ (A : Set S) then π u * P u v else 0) ≤
            Real.exp (-β * E) / Z := fun u v ↦ by
        split_ifs with huv
        · rcases huv with ⟨huA, hvA⟩; rw [Finset.mem_coe] at huA hvA
          have hne : u ≠ v := fun h ↦ hvA (h ▸ huA)
          by_cases hNuv : N u v = 0
          · rw [show P u v = 0 by change mhMatrix N H β u v = 0; rw [mhMatrix_apply_of_ne N H β hne,
              hNuv, zero_mul], mul_zero]; exact div_nonneg (Real.exp_pos _).le hZ_pos.le
          · have hNpos : 0 < N u v := lt_of_le_of_ne (hN.nonneg u v) (Ne.symm hNuv)
            have hNle1 : N u v ≤ 1 := by
              linarith [Finset.single_le_sum (fun z _ ↦ hN.nonneg u z) (Finset.mem_univ v),
                hN.row_sum u]
            have hEu : minimaxElev N H x u < E := (Finset.mem_filter.mp huA).2
            have hEv : E ≤ minimaxElev N H x v := by simpa [A] using hvA
            have hstep := minimaxElev_step_le hIrr H (x := x) hNpos
            have hHv_ge : E ≤ H v := by
              rcases le_total (minimaxElev N H x u) (H v) with hle | hle
              · rw [max_eq_right hle] at hstep; linarith
              · rw [max_eq_left hle] at hstep; linarith
            rw [show π u * P u v = N u v * min (Real.exp (-β * H u)) (Real.exp (-β * H v)) / Z from
              gibbsDist_mul_mhMatrix_of_ne N H β hne]
            have hmin_le : min (Real.exp (-β * H u)) (Real.exp (-β * H v)) ≤ Real.exp (-β * E) :=
              (min_le_right _ _).trans (Real.exp_le_exp.mpr (by nlinarith))
            exact (div_le_div_of_nonneg_right
              (mul_le_mul hNle1 hmin_le
                (le_min (Real.exp_pos _).le (Real.exp_pos _).le) zero_le_one)
              hZ_pos.le).trans_eq (by rw [one_mul])
        · exact div_nonneg (Real.exp_pos _).le hZ_pos.le
      have hsum_le := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
        Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hterm u v
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
      linarith [show (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) * (Real.exp (-β * E) / Z)) =
        (Fintype.card S : ℝ) ^ 2 * Real.exp (-β * E) / Z by ring]
    have hZ_ub : Z ≤ (Fintype.card S : ℝ) * Real.exp (-β * Hmin) := by
      have := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦
        Real.exp_le_exp.mpr (show -β * H z ≤ -β * Hmin by nlinarith [hHmin_le z])
      simpa [Z] using this
    have hdiv : P.spectralGap ≤ ((Fintype.card S : ℝ) ^ 2 * Real.exp (-β * E) / Z) /
        (Real.exp (-β * (H x + H y)) / Z ^ 2) :=
      (le_div_iff₀ (div_pos (Real.exp_pos _) (sq_pos_of_pos hZ_pos))).mpr
        ((mul_le_mul_of_nonneg_left hvar_lb (Matrix.spectralGap_nonneg hPst)).trans
          (hray.trans hdir_ub))
    calc P.spectralGap
        ≤ ((Fintype.card S : ℝ) ^ 2 * Real.exp (-β * E) / Z) /
            (Real.exp (-β * (H x + H y)) / Z ^ 2) := hdiv
      _ = (Fintype.card S : ℝ) ^ 2 * Z * Real.exp (-β * (E - H x - H y)) := by
          rw [show Real.exp (-β * (E - H x - H y)) = Real.exp (-β * E) / Real.exp (-β * (H x + H y))
            by rw [← Real.exp_sub]; congr 1; ring]
          field_simp [hZ_pos.ne', (Real.exp_pos _).ne']
      _ ≤ (Fintype.card S : ℝ) ^ 2 * ((Fintype.card S : ℝ) * Real.exp (-β * Hmin)) *
            Real.exp (-β * (E - H x - H y)) := by gcongr
      _ = (Fintype.card S : ℝ) ^ 3 * Real.exp (-β * criticalHeight N H) := by
          rw [hh_eq, show Real.exp (-β * (E - H x - H y + Hmin)) =
            Real.exp (-β * Hmin) * Real.exp (-β * (E - H x - H y)) by
            rw [← Real.exp_add]; congr 1; ring]; ring

/-- Holley–Stroock spectral gap bounds [HS88, Lemmas 2.3 and 2.7] (Equation (21),
`eq:HSspectral`): for an irreducible symmetric stochastic proposal $N$ on a nontrivial finite
state space, there exist constants $0 < c \le C$ independent of $\beta$ such that
$c e^{-\beta h(P_\beta)} \le \gamma(P_\beta) \le C e^{-\beta h(P_\beta)}$ for all $\beta \ge 0$. -/
theorem holley_stroock_spectralGap_bounds [Nontrivial S] {N : Matrix S S ℝ}
    (hN : IsStochasticMatrix N) (hNsymm : N.IsSymm) (hIrr : N.IsIrreducible) (H : S → ℝ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ β : ℝ, 0 ≤ β →
      c * Real.exp (-β * criticalHeight N H) ≤ (mhMatrix N H β).spectralGap ∧
      (mhMatrix N H β).spectralGap ≤ C * Real.exp (-β * criticalHeight N H) := by
  obtain ⟨c, hc_pos, hc_le1, hlb⟩ := holley_stroock_lower hN hNsymm hIrr H
  have hcard2 : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.one_lt_card
  have hcard3 : (1 : ℝ) ≤ (Fintype.card S : ℝ) ^ 3 :=
    (by norm_num : (1 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hcard2 3)
  exact ⟨c, (Fintype.card S : ℝ) ^ 3, hc_pos, hc_le1.trans hcard3,
    fun β hβ ↦ ⟨hlb β hβ, holley_stroock_upper hN hNsymm hIrr H β hβ⟩⟩

/-- Logarithmic spectral gap asymptotics from Holley–Stroock:
$-\lim_{\beta \to \infty} \beta^{-1} \ln \gamma(P_\beta) = h(P_\beta)$. -/
theorem tendsto_neg_div_log_spectralGap_mhMatrix [Nontrivial S] {N : Matrix S S ℝ}
    (hN : IsStochasticMatrix N) (hNsymm : N.IsSymm) (hIrr : N.IsIrreducible) (H : S → ℝ) :
    Tendsto (fun β : ℝ ↦ -(1 / β) * Real.log (mhMatrix N H β).spectralGap)
      atTop (𝓝 (criticalHeight N H)) := by
  obtain ⟨c, C, hc_pos, hcC, hbounds⟩ := holley_stroock_spectralGap_bounds hN hNsymm hIrr H
  have hC_pos : 0 < C := lt_of_lt_of_le hc_pos hcC; set h := criticalHeight N H
  have htend : ∀ a : ℝ, Tendsto (fun β : ℝ ↦ h - a / β) atTop (𝓝 h) := fun a ↦ by
    simpa using tendsto_const_nhds.sub
      (Filter.Tendsto.div_atTop (tendsto_const_nhds (x := a)) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (htend (Real.log C)) (htend (Real.log c)) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    obtain ⟨hlb, hub⟩ := hbounds β hβ.le
    have h1 := Real.log_le_log (lt_of_lt_of_le (mul_pos hc_pos (Real.exp_pos _)) hlb) hub
    rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hdiv := div_le_div_of_nonneg_right (show Real.log (mhMatrix N H β).spectralGap ≤
      Real.log C - β * h by linarith) hβ.le
    rw [show (Real.log C - β * h) / β = Real.log C / β - h by field_simp [hβ.ne']] at hdiv
    linarith [show -(1 / β) * Real.log (mhMatrix N H β).spectralGap =
      -(Real.log (mhMatrix N H β).spectralGap / β) by ring]
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
    have h1 := Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) (hbounds β hβ.le).1
    rw [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    have hdiv := div_le_div_of_nonneg_right (show Real.log c - β * h ≤
      Real.log (mhMatrix N H β).spectralGap by linarith) hβ.le
    rw [show (Real.log c - β * h) / β = Real.log c / β - h by field_simp [hβ.ne']] at hdiv
    linarith [show -(1 / β) * Real.log (mhMatrix N H β).spectralGap =
      -(Real.log (mhMatrix N H β).spectralGap / β) by ring]

/-- Relaxation-time form of the Holley–Stroock logarithmic limit:
$\lim_{\beta \to \infty} \beta^{-1} \ln (1 / \gamma(P_\beta)) = h(P_\beta)$. -/
theorem tendsto_div_log_inv_spectralGap_mhMatrix [Nontrivial S] {N : Matrix S S ℝ}
    (hN : IsStochasticMatrix N) (hNsymm : N.IsSymm) (hIrr : N.IsIrreducible) (H : S → ℝ) :
    Tendsto (fun β : ℝ ↦ (1 / β) * Real.log (1 / (mhMatrix N H β).spectralGap))
      atTop (𝓝 (criticalHeight N H)) :=
  (tendsto_neg_div_log_spectralGap_mhMatrix hN hNsymm hIrr H).congr fun β ↦ by
    rw [one_div, one_div, Real.log_inv]; ring

end HolleyStroock

section Proposition61

variable {S : Type*} [Fintype S]

/-- A convex mixture `piQMix α Q N` of stochastic matrices is stochastic for $\alpha \in [0, 1]$. -/
theorem isStochasticMatrix_piQMix_mem_Icc {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {Q N : Matrix S S ℝ} (hQ : IsStochasticMatrix Q) (hN : IsStochasticMatrix N) :
    IsStochasticMatrix (piQMix α Q N) := by
  rw [piQMix_def]
  exact isStochasticMatrix_convex hα.1 hα.2 hN
    (IsStochasticMatrix.mul (IsStochasticMatrix.mul hQ hN) hQ)

variable [DecidableEq S]

/-- Mixing a symmetric matrix with its involutive permutation conjugate preserves symmetry. -/
theorem isSymm_piQMix_perm {N : Matrix S S ℝ} (hNsymm : N.IsSymm) {ψ : Equiv.Perm S}
    (hinv : ∀ x : S, ψ (ψ x) = x) (α : ℝ) : (piQMix α (ψ.permMatrix ℝ) N).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, piQMix_apply, permMatrix_mul_mul_permMatrix_apply hinv]
  rw [show N y x = N x y by simpa [Matrix.transpose_apply] using congrFun (congrFun hNsymm x) y,
    show N (ψ y) (ψ x) = N (ψ x) (ψ y) by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hNsymm (ψ x)) (ψ y)]

omit [Fintype S] [DecidableEq S] in
private lemma quiverPath_of_entrywise_imp {A B : Matrix S S ℝ}
    (hAB : ∀ u v : S, 0 < A u v → 0 < B u v) {x y : S}
    (p : @Quiver.Path S (Matrix.toQuiver A) x y) :
    ∃ q : @Quiver.Path S (Matrix.toQuiver B) x y,
      @Quiver.Path.length S (Matrix.toQuiver B) x y q =
        @Quiver.Path.length S (Matrix.toQuiver A) x y p := by
  induction p with
  | nil => exact ⟨@Quiver.Path.nil S (Matrix.toQuiver B) x, rfl⟩
  | @cons b c _ e ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨@Quiver.Path.cons S (Matrix.toQuiver B) x b c q (PLift.up (hAB b c e.down)),
      by simp [Quiver.Path.length, hq]⟩

/-- Conjugating an irreducible matrix by an involutive permutation matrix preserves
irreducibility. -/
theorem isIrreducible_conj_permMatrix {N : Matrix S S ℝ} (hIrr : N.IsIrreducible)
    {ψ : Equiv.Perm S} (hinv : ∀ x : S, ψ (ψ x) = x) :
    (ψ.permMatrix ℝ * N * ψ.permMatrix ℝ).IsIrreducible := by
  let _ : Quiver S := Matrix.toQuiver (ψ.permMatrix ℝ * N * ψ.permMatrix ℝ)
  refine ⟨fun x y ↦ by rw [permMatrix_mul_mul_permMatrix_apply hinv]; exact hIrr.nonneg _ _,
    fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := hIrr.connected (ψ x) (ψ y)
  have hmap : ∀ {u v : S} (q : @Quiver.Path S (Matrix.toQuiver N) u v),
      ∃ r : Quiver.Path (ψ u) (ψ v),
        r.length = @Quiver.Path.length S (Matrix.toQuiver N) u v q := by
    intro u v q; induction q with
    | nil => exact ⟨Quiver.Path.nil, rfl⟩
    | @cons b c _ e ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨r.cons (PLift.up (by
        rw [permMatrix_mul_mul_permMatrix_apply hinv, hinv, hinv]; exact e.down)),
        by simp [Quiver.Path.length, hr]⟩
  have hcast : ∀ {a a' b b' : S}, a = a' → b = b' → (r : Quiver.Path a b) →
      ∃ r' : Quiver.Path a' b', r'.length = r.length := by
    rintro _ _ _ _ rfl rfl r; exact ⟨r, rfl⟩
  obtain ⟨r, hr⟩ := hmap p; obtain ⟨r', hr'⟩ := hcast (hinv x) (hinv y) r; exact ⟨r', by omega⟩

/-- The mixture $\alpha N + (1 - \alpha) Q_\psi N Q_\psi$ is irreducible whenever $N$ is
irreducible and $\alpha \in [0, 1]$. -/
theorem isIrreducible_piQMix_perm {N : Matrix S S ℝ} (hIrr : N.IsIrreducible)
    {ψ : Equiv.Perm S} (hinv : ∀ x : S, ψ (ψ x) = x) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (piQMix α (ψ.permMatrix ℝ) N).IsIrreducible := by
  by_cases hα0 : α = 0
  · subst hα0
    rw [show piQMix 0 (ψ.permMatrix ℝ) N = ψ.permMatrix ℝ * N * ψ.permMatrix ℝ by
      ext x y; simp [piQMix_apply]]
    exact isIrreducible_conj_permMatrix hIrr hinv
  · have hαpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα0)
    refine ⟨fun u v ↦ by
      rw [piQMix_apply, permMatrix_mul_mul_permMatrix_apply hinv]
      exact add_nonneg (mul_nonneg hα.1 (hIrr.nonneg u v))
        (mul_nonneg (by linarith [hα.2]) (hIrr.nonneg (ψ u) (ψ v))), fun x y ↦ ?_⟩
    obtain ⟨p, hp⟩ := hIrr.connected x y
    obtain ⟨q, hq⟩ := quiverPath_of_entrywise_imp (B := piQMix α (ψ.permMatrix ℝ) N)
      (fun u v huv ↦ by
        rw [piQMix_apply, permMatrix_mul_mul_permMatrix_apply hinv]
        linarith [mul_pos hαpos huv, mul_nonneg (show 0 ≤ 1 - α by linarith [hα.2])
          (hIrr.nonneg (ψ u) (ψ v))]) p
    exact ⟨q, by omega⟩

private lemma isProposalPath_map_perm {N : Matrix S S ℝ} {ψ : Equiv.Perm S}
    (hinv : ∀ x : S, ψ (ψ x) = x) {γ : List S} :
    IsProposalPath (ψ.permMatrix ℝ * N * ψ.permMatrix ℝ) γ ↔ IsProposalPath N (γ.map ψ) := by
  simp only [isProposalPath_iff, ne_eq, List.map_eq_nil_iff, List.isChain_map,
    permMatrix_mul_mul_permMatrix_apply hinv]

/-- Proposition 7.1 (part 1, permutation form): similarity by an $H$-preserving involution
preserves the critical height, $h(P_\beta) = h(Q_\psi P_\beta Q_\psi)$. -/
theorem criticalHeight_conj_eq_perm [Nonempty S] (N : Matrix S S ℝ) (H : S → ℝ)
    {ψ : Equiv.Perm S} (hinv : ∀ x : S, ψ (ψ x) = x) (hH : ∀ x : S, H (ψ x) = H x) :
    criticalHeight N H = criticalHeight (ψ.permMatrix ℝ * N * ψ.permMatrix ℝ) H := by
  have hme : ∀ x y : S, minimaxElev (ψ.permMatrix ℝ * N * ψ.permMatrix ℝ) H x y =
      minimaxElev N H (ψ x) (ψ y) := fun x y ↦ by
    rw [minimaxElev_def, minimaxElev_def]; congr 1; ext r; constructor
    · rintro ⟨γ, hγ, hh, hl, rfl⟩
      exact ⟨γ.map ψ, (isProposalPath_map_perm hinv).mp hγ, by simp [List.head?_map, hh],
        by simp [List.getLast?_map, hl], by rw [pathElev_map]; congr 1; ext z; exact (hH z).symm⟩
    · rintro ⟨γ, hγ, hh, hl, rfl⟩
      exact ⟨γ.map ψ, (isProposalPath_map_perm hinv).mpr (by
        rwa [show (γ.map ψ).map ψ = γ by simp [List.map_map, Function.comp_def, hinv]]),
        by simp [List.head?_map, hh, hinv], by simp [List.getLast?_map, hl, hinv],
        by rw [pathElev_map]; congr 1; ext z; exact (hH z).symm⟩
  rw [criticalHeight_def, criticalHeight_def]; congr 1; apply le_antisymm
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hle := Finset.le_sup' (f := fun q : S × S ↦
      minimaxElev (ψ.permMatrix ℝ * N * ψ.permMatrix ℝ) H q.1 q.2 - H q.1 - H q.2)
      (Finset.mem_univ (ψ p.1, ψ p.2))
    rwa [hme, hinv, hinv, hH p.1, hH p.2] at hle
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hle := Finset.le_sup' (f := fun q : S × S ↦ minimaxElev N H q.1 q.2 - H q.1 - H q.2)
      (Finset.mem_univ (ψ p.1, ψ p.2))
    dsimp only at hle ⊢; rw [hme, ← hH p.1, ← hH p.2]; exact hle

/-- Proposition 7.1 (part 2a, permutation form): for all $\alpha \in [0, 1]$,
$h(\overline{(P_\beta)}_\alpha(Q_\psi)) \le h(P_\beta)$. -/
theorem criticalHeight_piQMix_le_perm [Nonempty S] {N : Matrix S S ℝ} (hIrr : N.IsIrreducible)
    (H : S → ℝ) {ψ : Equiv.Perm S} (hinv : ∀ x : S, ψ (ψ x) = x) (hH : ∀ x : S, H (ψ x) = H x)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    criticalHeight (piQMix α (ψ.permMatrix ℝ) N) H ≤ criticalHeight N H := by
  by_cases hα0 : α = 0
  · subst hα0
    rw [show piQMix 0 (ψ.permMatrix ℝ) N = ψ.permMatrix ℝ * N * ψ.permMatrix ℝ by
      ext x y; simp [piQMix_apply], ← criticalHeight_conj_eq_perm N H hinv hH]
  · have hαpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα0)
    have hme_le : ∀ x y : S, minimaxElev (piQMix α (ψ.permMatrix ℝ) N) H x y ≤
        minimaxElev N H x y := fun x y ↦ by
      obtain ⟨γ, _, hγ, hh, hl, heq⟩ := exists_nodup_proposalPath_eq_minimaxElev hIrr H x y
      rw [← heq]
      refine minimaxElev_le_pathElev ⟨hγ.1, hγ.2.imp fun {u v} huv ↦ ?_⟩ hh hl
      rw [piQMix_apply, permMatrix_mul_mul_permMatrix_apply hinv]
      linarith [mul_pos hαpos huv, mul_nonneg (show 0 ≤ 1 - α by linarith [hα.2])
        (hIrr.nonneg (ψ u) (ψ v))]
    rw [criticalHeight_def, criticalHeight_def]
    exact add_le_add_left (Finset.sup'_le _ _ fun p _ ↦
      (sub_le_sub_right (sub_le_sub_right (hme_le p.1 p.2) (H p.1)) (H p.2)).trans
        (Finset.le_sup' (f := fun q : S × S ↦ minimaxElev N H q.1 q.2 - H q.1 - H q.2)
          (Finset.mem_univ p))) _

/-- Proposition 7.1 (part 2b, permutation form): $\alpha = 1/2$ minimizes the critical height
over $\alpha \in [0, 1]$. -/
theorem isLeast_criticalHeight_piQMix_perm [Nonempty S] {N : Matrix S S ℝ}
    (hIrr : N.IsIrreducible) (H : S → ℝ) {ψ : Equiv.Perm S} (hinv : ∀ x : S, ψ (ψ x) = x)
    (hH : ∀ x : S, H (ψ x) = H x) :
    IsLeast ((fun α ↦ criticalHeight (piQMix α (ψ.permMatrix ℝ) N) H) '' Set.Icc (0 : ℝ) 1)
      (criticalHeight (piQMix (1 / 2 : ℝ) (ψ.permMatrix ℝ) N) H) := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  rw [show piQMix (1 / 2 : ℝ) (ψ.permMatrix ℝ) N =
      piQMix (1 / 2 : ℝ) (ψ.permMatrix ℝ) (piQMix α (ψ.permMatrix ℝ) N) by
    ext x y; simp only [piQMix_apply, permMatrix_mul_mul_permMatrix_apply hinv, hinv]; ring]
  exact criticalHeight_piQMix_le_perm (isIrreducible_piQMix_perm hIrr hinv hα) H hinv hH
    ⟨by norm_num, by norm_num⟩

/-- Proposition 7.1 (`prop:criticalh`, item 1): for $Q \in \mathcal{I}(\pi_\beta) \cap \mathcal{L}$
at $\beta > 0$, similarity preserves critical height: $h(P_\beta) = h(Q P_\beta Q)$. -/
theorem criticalHeight_conj_eq [Nonempty S] (N : Matrix S S ℝ) (H : S → ℝ) {β : ℝ} (hβ : 0 < β)
    {Q : Matrix S S ℝ} (hQ : IsIsometricInvolution (gibbsDist H β) Q)
    (hQst : IsStochasticMatrix Q) :
    criticalHeight N H = criticalHeight (Q * N * Q) H := by
  obtain ⟨_, rfl, hinv, hH⟩ := perm_of_isIsometricInvolution_gibbs hβ hQ hQst
  exact criticalHeight_conj_eq_perm N H hinv hH

/-- Proposition 7.1 (`prop:criticalh`, item 2a): for $Q \in \mathcal{I}(\pi_\beta) \cap \mathcal{L}$
at $\beta > 0$ and $\alpha \in [0, 1]$, $h(\overline{(P_\beta)}_\alpha(Q)) \le h(P_\beta)$. -/
theorem criticalHeight_piQMix_le [Nonempty S] {N : Matrix S S ℝ} (hIrr : N.IsIrreducible)
    (H : S → ℝ) {β : ℝ} (hβ : 0 < β) {Q : Matrix S S ℝ}
    (hQ : IsIsometricInvolution (gibbsDist H β) Q) (hQst : IsStochasticMatrix Q)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    criticalHeight (piQMix α Q N) H ≤ criticalHeight N H := by
  obtain ⟨_, rfl, hinv, hH⟩ := perm_of_isIsometricInvolution_gibbs hβ hQ hQst
  exact criticalHeight_piQMix_le_perm hIrr H hinv hH hα

/-- Proposition 7.1 (`prop:criticalh`, item 2b): for $Q \in \mathcal{I}(\pi_\beta) \cap \mathcal{L}$
at $\beta > 0$, $\alpha = 1/2$ minimizes $h(\overline{(P_\beta)}_\alpha(Q))$ over $[0, 1]$. -/
theorem isLeast_criticalHeight_piQMix [Nonempty S] {N : Matrix S S ℝ} (hIrr : N.IsIrreducible)
    (H : S → ℝ) {β : ℝ} (hβ : 0 < β) {Q : Matrix S S ℝ}
    (hQ : IsIsometricInvolution (gibbsDist H β) Q) (hQst : IsStochasticMatrix Q) :
    IsLeast ((fun α ↦ criticalHeight (piQMix α Q N) H) '' Set.Icc (0 : ℝ) 1)
      (criticalHeight (piQMix (1 / 2 : ℝ) Q N) H) := by
  obtain ⟨_, rfl, hinv, hH⟩ := perm_of_isIsometricInvolution_gibbs hβ hQ hQst
  exact isLeast_criticalHeight_piQMix_perm hIrr H hinv hH

end Proposition61

end Papers.arxiv_2411_08295
